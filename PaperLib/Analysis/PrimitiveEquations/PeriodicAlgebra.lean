module

public import PaperLib.Analysis.PrimitiveEquations.PeriodicHilbert

import Mathlib.Analysis.PSeries

/-!
# Periodic Fourier–Sobolev Algebra, Convolution Bounds, and Modal Skew-Symmetry

Summability of the 3D Sobolev weight $w_2(k)^{-1} = (1 + |\omega(k)|^2)^{-2}$, the elementary
AM-GM convolution kernel bound $\sum_l (w_1(l) w_1(k - l))^{-1} \le C_{\mathrm{sob}}^2$,
continuous bilinear Fourier multiplication operators `mulH2L2` ($H^2 \times L^2 \to L^2$),
`mulH1H1` ($H^1 \times H^1 \to L^2$), and `mulH2H1` ($H^2 \times H^1 \to H^1$), modal Leibniz
rules, self-adjointness, vertical parity products, and divergence-free modal skew-symmetry.
-/

@[expose] public section

noncomputable section

namespace TauCeti.PDE

open Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal RealInnerProductSpace

/-! ### 1. Elementary $\ell^2$ Cauchy–Schwarz and 3D Sobolev weight summability -/

section SobolevSummability

/-- Elementary Cauchy–Schwarz inequality for nonnegative square-summable sequences. -/
theorem tsum_mul_le_sqrt_mul_sqrt {ι : Type*} {a b : ι → ℝ}
    (ha0 : ∀ i, 0 ≤ a i) (hb0 : ∀ i, 0 ≤ b i)
    (ha : Summable fun i ↦ a i ^ 2) (hb : Summable fun i ↦ b i ^ 2) :
    Summable (fun i ↦ a i * b i) ∧
      (∑' i, a i * b i) ^ 2 ≤ (∑' i, a i ^ 2) * (∑' i, b i ^ 2) := by
  have hab : Summable fun i ↦ a i * b i :=
    ((ha.add hb).div_const 2).of_nonneg_of_le (fun i ↦ mul_nonneg (ha0 i) (hb0 i))
      fun i ↦ by nlinarith [sq_nonneg (a i - b i)]
  refine ⟨hab, ?_⟩
  set A : ℝ := ∑' i, a i ^ 2
  set B : ℝ := ∑' i, a i * b i
  set C : ℝ := ∑' i, b i ^ 2
  have hA0 : 0 ≤ A := tsum_nonneg fun i ↦ sq_nonneg (a i)
  have hC0 : 0 ≤ C := tsum_nonneg fun i ↦ sq_nonneg (b i)
  have hquad (t : ℝ) : 0 ≤ t ^ 2 * A + 2 * t * B + C := by
    have hsum : Summable fun i ↦ (t * a i + b i) ^ 2 := by
      have heq : (fun i ↦ (t * a i + b i) ^ 2) = fun i ↦
          t ^ 2 * a i ^ 2 + (2 * t) * (a i * b i) + b i ^ 2 := by ext i; ring
      rw [heq]
      exact ((ha.mul_left (t ^ 2)).add (hab.mul_left (2 * t))).add hb
    have hnn : 0 ≤ ∑' i, (t * a i + b i) ^ 2 := tsum_nonneg fun i ↦ sq_nonneg _
    have hexp : ∑' i, (t * a i + b i) ^ 2 = t ^ 2 * A + 2 * t * B + C := by
      have heq : (fun i ↦ (t * a i + b i) ^ 2) = fun i ↦
          t ^ 2 * a i ^ 2 + (2 * t) * (a i * b i) + b i ^ 2 := by ext i; ring
      rw [heq, ((ha.mul_left (t ^ 2)).add (hab.mul_left (2 * t))).tsum_add hb,
        (ha.mul_left (t ^ 2)).tsum_add (hab.mul_left (2 * t)), tsum_mul_left, tsum_mul_left]
    linarith
  by_cases hA : A = 0
  · have ha_zero : ∀ i, a i = 0 := fun i ↦ by
      have h0 : a i ^ 2 = 0 :=
        le_antisymm ((ha.le_tsum i fun _ _ ↦ sq_nonneg _).trans_eq hA) (sq_nonneg _)
      exact sq_eq_zero_iff.mp h0
    have hB : B = 0 := by simp [B, ha_zero]
    rw [hA, hB]; norm_num
  · have hApos : 0 < A := lt_of_le_of_ne hA0 (Ne.symm hA)
    have hq := hquad (-B / A)
    have halg : (-B / A) ^ 2 * A + 2 * (-B / A) * B + C = (A * C - B ^ 2) / A := by
      field_simp [hApos.ne']
      ring
    rw [halg] at hq
    have hnum : 0 ≤ A * C - B ^ 2 := by
      have := mul_nonneg hq hApos.le
      rwa [div_mul_cancel₀ _ hApos.ne'] at this
    linarith

private lemma summable_one_add_sq_rpow_neg_two_thirds_nat :
    Summable fun n : ℕ ↦ ((1 + (n : ℝ) ^ 2) ^ (-(2 / 3 : ℝ))) := by
  have hp : Summable fun n : ℕ ↦ ((n : ℝ) ^ (4 / 3 : ℝ))⁻¹ :=
    Real.summable_nat_rpow_inv.mpr (by norm_num)
  refine (summable_nat_add_iff 1).mp ?_
  refine (hp.comp_injective (add_left_injective 1)).of_nonneg_of_le
    (fun n ↦ Real.rpow_nonneg (by positivity) _) fun n ↦ ?_
  have hn : (0 : ℝ) < (n + 1 : ℕ) := by positivity
  have hle : ((n + 1 : ℕ) : ℝ) ^ 2 ≤ 1 + ((n + 1 : ℕ) : ℝ) ^ 2 := by linarith
  have h1 : (1 + ((n + 1 : ℕ) : ℝ) ^ 2) ^ (-(2 / 3 : ℝ)) ≤
      (((n + 1 : ℕ) : ℝ) ^ 2) ^ (-(2 / 3 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) hle (by norm_num)
  have h2 : (((n + 1 : ℕ) : ℝ) ^ 2) ^ (-(2 / 3 : ℝ)) =
      (((n + 1 : ℕ) : ℝ) ^ (4 / 3 : ℝ))⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn.le, ← Real.rpow_neg hn.le]
    congr 1; norm_num
  simpa only [Function.comp_apply, h2] using h1

private lemma summable_one_add_sq_rpow_neg_two_thirds_int :
    Summable fun z : ℤ ↦ ((1 + (z : ℝ) ^ 2) ^ (-(2 / 3 : ℝ))) := by
  let f : ℕ → ℝ := fun n ↦ (1 + (n : ℝ) ^ 2) ^ (-(2 / 3 : ℝ))
  have hf : Summable f := summable_one_add_sq_rpow_neg_two_thirds_nat
  have hf_nn : ∀ n, 0 ≤ f n := fun n ↦ Real.rpow_nonneg (by positivity) _
  have hval (z : ℤ) : (1 + (z : ℝ) ^ 2) ^ (-(2 / 3 : ℝ)) = f z.natAbs := by
    simp only [f]
    congr 2
    have hsq : ((z.natAbs : ℕ) : ℝ) ^ 2 = (z : ℝ) ^ 2 := by
      rw [Nat.cast_natAbs, Int.cast_abs, sq_abs]
    rw [hsq]
  refine summable_of_sum_le (fun z ↦ Real.rpow_nonneg (by positivity) _)
    (c := 2 * ∑' n, f n) fun S ↦ ?_
  let Spos : Finset ℤ := S.filter fun z ↦ 0 ≤ z
  let Sneg : Finset ℤ := S.filter fun z ↦ ¬ (0 ≤ z)
  have hsplit : ∑ z ∈ S, (1 + (z : ℝ) ^ 2) ^ (-(2 / 3 : ℝ)) =
      (∑ z ∈ Spos, f z.natAbs) + ∑ z ∈ Sneg, f z.natAbs := by
    simp_rw [hval]
    exact (Finset.sum_filter_add_sum_filter_not S (fun z : ℤ ↦ 0 ≤ z) (fun z ↦ f z.natAbs)).symm
  have hpos_le : ∑ z ∈ Spos, f z.natAbs ≤ ∑' n, f n := by
    have hinj : Set.InjOn Int.natAbs (Spos : Set ℤ) := by
      intro a ha b hb hab
      have ha0 : 0 ≤ a := (Finset.mem_filter.mp ha).2
      have hb0 : 0 ≤ b := (Finset.mem_filter.mp hb).2
      omega
    rw [← Finset.sum_image hinj]
    exact hf.sum_le_tsum _ fun _ _ ↦ hf_nn _
  have hneg_le : ∑ z ∈ Sneg, f z.natAbs ≤ ∑' n, f n := by
    have hinj : Set.InjOn Int.natAbs (Sneg : Set ℤ) := by
      intro a ha b hb hab
      have ha0 : ¬ (0 ≤ a) := (Finset.mem_filter.mp ha).2
      have hb0 : ¬ (0 ≤ b) := (Finset.mem_filter.mp hb).2
      omega
    rw [← Finset.sum_image hinj]
    exact hf.sum_le_tsum _ fun _ _ ↦ hf_nn _
  linarith

private def freqMinScale (L₁ L₂ h : ℝ) : ℝ :=
  min (2 * Real.pi / L₁) (min (2 * Real.pi / L₂) (Real.pi / h))

private lemma freqMinScale_pos {L₁ L₂ h : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h) :
    0 < freqMinScale L₁ L₂ h := by
  simp only [freqMinScale, lt_min_iff]
  exact ⟨by positivity, by positivity, by positivity⟩

private lemma freqMinScale_sq_mul_le_freqVec_sq {L₁ L₂ h : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h) (k : Fin 3 → ℤ) (j : Fin 3) :
    freqMinScale L₁ L₂ h ^ 2 * (k j : ℝ) ^ 2 ≤ freqVec L₁ L₂ h k j ^ 2 := by
  have hpos := freqMinScale_pos hL₁ hL₂ hh
  have hle : freqMinScale L₁ L₂ h ≤ 2 * Real.pi / perBoxPeriod L₁ L₂ h j := by
    fin_cases j
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · have hper : 2 * Real.pi / perBoxPeriod L₁ L₂ h 2 = Real.pi / h := by
        change 2 * Real.pi / (2 * h) = Real.pi / h
        field_simp [hh.ne']
      change freqMinScale L₁ L₂ h ≤ 2 * Real.pi / perBoxPeriod L₁ L₂ h 2
      rw [hper]
      exact (min_le_right _ _).trans (min_le_right _ _)
  have hsq : freqMinScale L₁ L₂ h ^ 2 ≤ (2 * Real.pi / perBoxPeriod L₁ L₂ h j) ^ 2 :=
    sq_le_sq' (by linarith) hle
  have hfv : freqVec L₁ L₂ h k j ^ 2 =
      (2 * Real.pi / perBoxPeriod L₁ L₂ h j) ^ 2 * (k j : ℝ) ^ 2 := by
    simp only [freqVec_def]; ring
  rw [hfv]
  exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)

/-- In 3D, $w_2(k)^{-1} = (1 + |\omega(k)|^2)^{-2}$ is summable over $\mathbb{Z}^3$. -/
theorem summable_inv_sobolevWeight_two {L₁ L₂ h : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h) :
    Summable fun k : Fin 3 → ℤ ↦ (sobolevWeight L₁ L₂ h 2 k)⁻¹ := by
  let c : ℝ := min 1 (freqMinScale L₁ L₂ h ^ 2)
  have hc : 0 < c := lt_min zero_lt_one (sq_pos_of_pos (freqMinScale_pos hL₁ hL₂ hh))
  let g : ℤ → ℝ := fun z ↦ (1 + (z : ℝ) ^ 2) ^ (-(2 / 3 : ℝ))
  have hg_pos (z : ℤ) : 0 ≤ g z := Real.rpow_nonneg (by positivity) _
  have hg_sum : Summable g := summable_one_add_sq_rpow_neg_two_thirds_int
  have hprod_sum : Summable fun k : Fin 3 → ℤ ↦ g (k 0) * g (k 1) * g (k 2) := by
    refine summable_of_sum_le (fun k ↦ by positivity) (c := (∑' z : ℤ, g z) ^ 3) fun S ↦ ?_
    let N : ℕ := S.sup fun k ↦ max (k 0).natAbs (max (k 1).natAbs (k 2).natAbs)
    have hsub : S ⊆ symBox N := by
      intro k hk
      rw [mem_symBox_iff]
      have hle : max (k 0).natAbs (max (k 1).natAbs (k 2).natAbs) ≤ N :=
        Finset.le_sup (f := fun k : Fin 3 → ℤ ↦
          max (k 0).natAbs (max (k 1).natAbs (k 2).natAbs)) hk
      intro j
      have hj : (k j).natAbs ≤ N := by
        fin_cases j
        · exact (le_max_left _ _).trans hle
        · exact ((le_max_left _ _).trans (le_max_right _ _)).trans hle
        · exact ((le_max_right _ _).trans (le_max_right _ _)).trans hle
      have habs : |k j| ≤ (N : ℤ) := by
        rw [← Int.natCast_natAbs]
        exact Int.ofNat_le.mpr hj
      exact abs_le.mp habs
    have hS_le : ∑ k ∈ S, g (k 0) * g (k 1) * g (k 2) ≤
        ∑ k ∈ symBox N, g (k 0) * g (k 1) * g (k 2) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
    have hbox : ∑ k ∈ symBox N, g (k 0) * g (k 1) * g (k 2) =
        (∑ z ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), g z) ^ 3 := by
      let I : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)
      have hbij : ∑ k ∈ symBox N, g (k 0) * g (k 1) * g (k 2) =
          ∑ p ∈ I ×ˢ (I ×ˢ I), g p.1 * g p.2.1 * g p.2.2 := by
        refine Finset.sum_bij (fun k _ ↦ (k 0, (k 1, k 2))) ?_ ?_ ?_ ?_
        · intro k hk
          rw [mem_symBox_iff] at hk
          exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr (hk 0),
            Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr (hk 1), Finset.mem_Icc.mpr (hk 2)⟩⟩
        · intro k₁ _ k₂ _ heq
          ext j
          fin_cases j
          · exact congrArg Prod.fst heq
          · exact congrArg (fun p ↦ p.2.1) heq
          · exact congrArg (fun p ↦ p.2.2) heq
        · intro ⟨a, ⟨b, c⟩⟩ hp
          rcases Finset.mem_product.mp hp with ⟨ha, hbc⟩
          rcases Finset.mem_product.mp hbc with ⟨hb, hc⟩
          refine ⟨![a, b, c], ?_, rfl⟩
          rw [mem_symBox_iff]
          intro j
          fin_cases j
          · exact Finset.mem_Icc.mp ha
          · exact Finset.mem_Icc.mp hb
          · exact Finset.mem_Icc.mp hc
        · intro k _; rfl
      rw [hbij, Finset.sum_product]
      simp_rw [Finset.sum_product, mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
      ring
    have h1d : ∑ z ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), g z ≤ ∑' z : ℤ, g z :=
      hg_sum.sum_le_tsum _ fun _ _ ↦ hg_pos _
    have h1d_nn : 0 ≤ ∑ z ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), g z :=
      Finset.sum_nonneg fun _ _ ↦ hg_pos _
    exact hS_le.trans (hbox.le.trans (pow_le_pow_left₀ h1d_nn h1d 3))
  refine (hprod_sum.mul_left (9 / c ^ 2)).of_nonneg_of_le
    (fun k ↦ inv_nonneg.mpr (sobolevWeight_pos L₁ L₂ h 2 k).le) fun k ↦ ?_
  have hw1 : c * (1 + (k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2 + (k 2 : ℝ) ^ 2) ≤
      sobolevWeight L₁ L₂ h 1 k := by
    have h0 := freqMinScale_sq_mul_le_freqVec_sq hL₁ hL₂ hh k 0
    have h1 := freqMinScale_sq_mul_le_freqVec_sq hL₁ hL₂ hh k 1
    have h2 := freqMinScale_sq_mul_le_freqVec_sq hL₁ hL₂ hh k 2
    have hc1 : c ≤ 1 := min_le_left _ _
    have hcsq : c ≤ freqMinScale L₁ L₂ h ^ 2 := min_le_right _ _
    have hfsq : freqSq L₁ L₂ h k =
        freqVec L₁ L₂ h k 0 ^ 2 + freqVec L₁ L₂ h k 1 ^ 2 + freqVec L₁ L₂ h k 2 ^ 2 := by
      simp [freqSq_def, Fin.sum_univ_three]
    rw [sobolevWeight_def, pow_one, hfsq]
    nlinarith [sq_nonneg (k 0 : ℝ), sq_nonneg (k 1 : ℝ), sq_nonneg (k 2 : ℝ)]
  set A : ℝ := 1 + (k 0 : ℝ) ^ 2
  set B : ℝ := 1 + (k 1 : ℝ) ^ 2
  set C : ℝ := 1 + (k 2 : ℝ) ^ 2
  set S3 : ℝ := 1 + (k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2 + (k 2 : ℝ) ^ 2
  have hA : 0 < A := by positivity
  have hB : 0 < B := by positivity
  have hC : 0 < C := by positivity
  have hS3 : 0 < S3 := by positivity
  have hABC_le : A * B * C ≤ (3 * S3) ^ 3 := by
    have h1 : A ≤ 3 * S3 := by
      dsimp only [A, S3]; nlinarith [sq_nonneg (k 1 : ℝ), sq_nonneg (k 2 : ℝ)]
    have h2 : B ≤ 3 * S3 := by
      dsimp only [B, S3]; nlinarith [sq_nonneg (k 0 : ℝ), sq_nonneg (k 2 : ℝ)]
    have h3 : C ≤ 3 * S3 := by
      dsimp only [C, S3]; nlinarith [sq_nonneg (k 0 : ℝ), sq_nonneg (k 1 : ℝ)]
    calc A * B * C ≤ (3 * S3) * (3 * S3) * (3 * S3) :=
          mul_le_mul (mul_le_mul h1 h2 hB.le (by positivity)) h3 hC.le (by positivity)
      _ = (3 * S3) ^ 3 := by ring
  have hrpow : (A * B * C) ^ (2 / 3 : ℝ) ≤ 9 * S3 ^ 2 := by
    have h1 : (A * B * C) ^ (2 / 3 : ℝ) ≤ ((3 * S3) ^ 3) ^ (2 / 3 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hABC_le (by norm_num)
    have h2 : ((3 * S3) ^ 3) ^ (2 / 3 : ℝ) = (3 * S3) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    linarith [h1, show (3 * S3) ^ 2 = 9 * S3 ^ 2 by ring]
  have hw2_ge : c ^ 2 * S3 ^ 2 ≤ sobolevWeight L₁ L₂ h 2 k := by
    have hsq : (c * S3) ^ 2 ≤ sobolevWeight L₁ L₂ h 1 k ^ 2 :=
      pow_le_pow_left₀ (by positivity) hw1 2
    have heq : sobolevWeight L₁ L₂ h 1 k ^ 2 = sobolevWeight L₁ L₂ h 2 k := by
      simp only [sobolevWeight_def, pow_one]
    linarith [hsq, show (c * S3) ^ 2 = c ^ 2 * S3 ^ 2 by ring]
  have hprod_eq : g (k 0) * g (k 1) * g (k 2) = ((A * B * C) ^ (2 / 3 : ℝ))⁻¹ := by
    simp only [g, A, B, C]
    rw [Real.rpow_neg hA.le, Real.rpow_neg hB.le, Real.rpow_neg hC.le,
      Real.mul_rpow (by positivity) hC.le, Real.mul_rpow hA.le hB.le]
    ring
  rw [hprod_eq]
  have hmain : (A * B * C) ^ (2 / 3 : ℝ) ≤ (9 / c ^ 2) * sobolevWeight L₁ L₂ h 2 k := by
    have hmul : (9 / c ^ 2) * (c ^ 2 * S3 ^ 2) = 9 * S3 ^ 2 := by field_simp [hc.ne']
    calc (A * B * C) ^ (2 / 3 : ℝ) ≤ 9 * S3 ^ 2 := hrpow
      _ = (9 / c ^ 2) * (c ^ 2 * S3 ^ 2) := hmul.symm
      _ ≤ (9 / c ^ 2) * sobolevWeight L₁ L₂ h 2 k :=
          mul_le_mul_of_nonneg_left hw2_ge (by positivity)
  have hw2_pos := sobolevWeight_pos L₁ L₂ h 2 k
  have hABC_pos : 0 < (A * B * C) ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos (by positivity) _
  rw [inv_le_iff_one_le_mul₀' hw2_pos]
  have hdiv : 1 ≤ ((9 / c ^ 2) * ((A * B * C) ^ (2 / 3 : ℝ))⁻¹) * sobolevWeight L₁ L₂ h 2 k := by
    have heq : ((9 / c ^ 2) * ((A * B * C) ^ (2 / 3 : ℝ))⁻¹) * sobolevWeight L₁ L₂ h 2 k =
        ((9 / c ^ 2) * sobolevWeight L₁ L₂ h 2 k) / (A * B * C) ^ (2 / 3 : ℝ) := by ring
    rw [heq, one_le_div hABC_pos]
    exact hmain
  linarith

/-- The 3D periodic $H^2 \hookrightarrow \ell^1(\widehat{\mathbb{Z}^3})$ Sobolev constant
$C_{\mathrm{sob}} = \sqrt{\sum_k w_2(k)^{-1}}$. -/
def perSobolevConst (L₁ L₂ h : ℝ) : ℝ :=
  Real.sqrt (∑' k : Fin 3 → ℤ, (sobolevWeight L₁ L₂ h 2 k)⁻¹)

theorem sobolevConst_sq (L₁ L₂ h : ℝ) :
    perSobolevConst L₁ L₂ h ^ 2 = ∑' k : Fin 3 → ℤ, (sobolevWeight L₁ L₂ h 2 k)⁻¹ :=
  Real.sq_sqrt (tsum_nonneg fun k ↦ inv_nonneg.mpr (sobolevWeight_pos L₁ L₂ h 2 k).le)

theorem perSobolevConst_pos {L₁ L₂ h : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h) :
    0 < perSobolevConst L₁ L₂ h := by
  refine Real.sqrt_pos.mpr ?_
  have h0 : 0 < (sobolevWeight L₁ L₂ h 2 0)⁻¹ := inv_pos.mpr (sobolevWeight_pos L₁ L₂ h 2 0)
  exact h0.trans_le ((summable_inv_sobolevWeight_two hL₁ hL₂ hh).le_tsum 0
    fun k _ ↦ inv_nonneg.mpr (sobolevWeight_pos L₁ L₂ h 2 k).le)

/-- Every `u : PerH` at Sobolev order 2 has absolutely summable Fourier coefficients, with
$\sum_k |\hat u(k)| \le C_{\mathrm{sob}} \|u\|_{H^2}$. -/
theorem summable_and_tsum_norm_modeCoeff_two_le {L₁ L₂ h : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h) (u : PerH) :
    Summable (fun k ↦ ‖modeCoeff L₁ L₂ h 2 u k‖) ∧
      ∑' k, ‖modeCoeff L₁ L₂ h 2 u k‖ ≤ perSobolevConst L₁ L₂ h * ‖u‖ := by
  have ha : Summable fun k ↦ ((Real.sqrt (sobolevWeight L₁ L₂ h 2 k))⁻¹) ^ 2 := by
    simpa [inv_pow, Real.sq_sqrt (sobolevWeight_pos L₁ L₂ h 2 _).le] using
      summable_inv_sobolevWeight_two hL₁ hL₂ hh
  have hb : Summable fun k ↦ ‖u.1 k‖ ^ 2 := (hasSum_norm_sq_L2Freq u.1).summable
  have hcs := tsum_mul_le_sqrt_mul_sqrt
    (fun k ↦ inv_nonneg.mpr (Real.sqrt_nonneg _)) (fun k ↦ norm_nonneg _) ha hb
  have heq : (fun k ↦ (Real.sqrt (sobolevWeight L₁ L₂ h 2 k))⁻¹ * ‖u.1 k‖) =
      fun k ↦ ‖modeCoeff L₁ L₂ h 2 u k‖ := by
    ext k
    simp only [modeCoeff_def, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.sqrt_pos.mpr (sobolevWeight_pos L₁ L₂ h 2 k))]
  rw [heq] at hcs
  refine ⟨hcs.1, ?_⟩
  have hA : ∑' k, ((Real.sqrt (sobolevWeight L₁ L₂ h 2 k))⁻¹) ^ 2 =
      perSobolevConst L₁ L₂ h ^ 2 := by
    rw [sobolevConst_sq]
    refine tsum_congr fun k ↦ ?_
    rw [inv_pow, Real.sq_sqrt (sobolevWeight_pos L₁ L₂ h 2 k).le]
  have hB : ∑' k, ‖u.1 k‖ ^ 2 = ‖u‖ ^ 2 := (norm_sq_PerH u).symm
  have hsq : (∑' k, ‖modeCoeff L₁ L₂ h 2 u k‖) ^ 2 ≤ (perSobolevConst L₁ L₂ h * ‖u‖) ^ 2 := by
    have h2 := hcs.2
    rw [hA, hB] at h2
    have hring : (perSobolevConst L₁ L₂ h * ‖u‖) ^ 2 =
        perSobolevConst L₁ L₂ h ^ 2 * ‖u‖ ^ 2 := by ring
    linarith [h2, hring]
  exact le_of_sq_le_sq hsq (mul_nonneg (perSobolevConst_pos hL₁ hL₂ hh).le (norm_nonneg u))

/-- Elementary 3-line AM-GM bound on the 3D $H^1$ convolution kernel:
$\sum_l (w_1(l) w_1(k - l))^{-1} \le C_{\mathrm{sob}}^2$ uniformly in $k \in \mathbb{Z}^3$. -/
theorem summable_and_tsum_inv_sobolevWeight_one_mul_le {L₁ L₂ h : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h) (k : Fin 3 → ℤ) :
    Summable (fun l ↦ (sobolevWeight L₁ L₂ h 1 l * sobolevWeight L₁ L₂ h 1 (k - l))⁻¹) ∧
      ∑' l, (sobolevWeight L₁ L₂ h 1 l * sobolevWeight L₁ L₂ h 1 (k - l))⁻¹ ≤
        perSobolevConst L₁ L₂ h ^ 2 := by
  have hw2 := summable_inv_sobolevWeight_two hL₁ hL₂ hh
  have hw2_shift : Summable fun l ↦ (sobolevWeight L₁ L₂ h 2 (k - l))⁻¹ :=
    (Equiv.subLeft k).summable_iff.mpr hw2
  have hpw (l : Fin 3 → ℤ) :
      (sobolevWeight L₁ L₂ h 1 l * sobolevWeight L₁ L₂ h 1 (k - l))⁻¹ ≤
        (1 / 2 : ℝ) * (sobolevWeight L₁ L₂ h 2 l)⁻¹ +
          (1 / 2 : ℝ) * (sobolevWeight L₁ L₂ h 2 (k - l))⁻¹ := by
    set a : ℝ := (sobolevWeight L₁ L₂ h 1 l)⁻¹
    set b : ℝ := (sobolevWeight L₁ L₂ h 1 (k - l))⁻¹
    have h1 : (sobolevWeight L₁ L₂ h 1 l * sobolevWeight L₁ L₂ h 1 (k - l))⁻¹ = a * b :=
      mul_inv _ _
    have h2 : (sobolevWeight L₁ L₂ h 2 l)⁻¹ = a ^ 2 := by
      simp only [a, sobolevWeight_def, pow_one, inv_pow]
    have h3 : (sobolevWeight L₁ L₂ h 2 (k - l))⁻¹ = b ^ 2 := by
      simp only [b, sobolevWeight_def, pow_one, inv_pow]
    rw [h1, h2, h3]
    nlinarith [sq_nonneg (a - b)]
  have hsum : Summable fun l ↦ (sobolevWeight L₁ L₂ h 1 l * sobolevWeight L₁ L₂ h 1 (k - l))⁻¹ :=
    ((hw2.mul_left (1 / 2)).add (hw2_shift.mul_left (1 / 2))).of_nonneg_of_le
      (fun l ↦ inv_nonneg.mpr (mul_nonneg (sobolevWeight_pos L₁ L₂ h 1 l).le
        (sobolevWeight_pos L₁ L₂ h 1 (k - l)).le)) hpw
  refine ⟨hsum, ?_⟩
  have hle := hsum.tsum_le_tsum hpw ((hw2.mul_left (1 / 2)).add (hw2_shift.mul_left (1 / 2)))
  have hshift_eq : ∑' l, (sobolevWeight L₁ L₂ h 2 (k - l))⁻¹ =
      ∑' l, (sobolevWeight L₁ L₂ h 2 l)⁻¹ :=
    Equiv.tsum_eq (Equiv.subLeft k) fun l ↦ (sobolevWeight L₁ L₂ h 2 l)⁻¹
  rw [(hw2.mul_left (1 / 2)).tsum_add (hw2_shift.mul_left (1 / 2)),
    tsum_mul_left, tsum_mul_left, hshift_eq, ← sobolevConst_sq] at hle
  linarith

end SobolevSummability

/-! ### 2. Fourier convolution and continuous Sobolev multiplication operators -/

section FourierConvolution

/-- Discrete Fourier convolution $(a * b)(k) = \sum_{l \in \mathbb{Z}^3} a(l) b(k - l)$. -/
def perFourierConv (a b : (Fin 3 → ℤ) → ℂ) (k : Fin 3 → ℤ) : ℂ :=
  ∑' l, a l * b (k - l)

theorem perFourierConv_def (a b : (Fin 3 → ℤ) → ℂ) (k : Fin 3 → ℤ) :
    perFourierConv a b k = ∑' l, a l * b (k - l) := rfl

theorem perFourierConv_comm (a b : (Fin 3 → ℤ) → ℂ) (k : Fin 3 → ℤ) :
    perFourierConv a b k = perFourierConv b a k := by
  simp only [perFourierConv]
  rw [← Equiv.tsum_eq (Equiv.subLeft k) fun l ↦ a l * b (k - l)]
  refine tsum_congr fun l ↦ ?_
  simp only [Equiv.subLeft_apply, sub_sub_cancel, mul_comm]

theorem fourierConv_neg {a b : (Fin 3 → ℤ) → ℂ}
    (ha : ∀ l, a (-l) = starRingEnd ℂ (a l)) (hb : ∀ l, b (-l) = starRingEnd ℂ (b l))
    (k : Fin 3 → ℤ) :
    perFourierConv a b (-k) = starRingEnd ℂ (perFourierConv a b k) := by
  simp only [perFourierConv]
  rw [← Equiv.tsum_eq (Equiv.neg (Fin 3 → ℤ)) fun l ↦ a l * b (-k - l)]
  rw [Complex.conj_tsum]
  refine tsum_congr fun l ↦ ?_
  have hsub : -k - -l = -(k - l) := by abel
  simp only [Equiv.neg_apply, hsub, ha l, hb (k - l), map_mul]

private def flipZEquiv : (Fin 3 → ℤ) ≃ (Fin 3 → ℤ) where
  toFun := flipZ
  invFun := flipZ
  left_inv := fun k ↦ by ext j; fin_cases j <;> simp [flipZ_def]
  right_inv := fun k ↦ by ext j; fin_cases j <;> simp [flipZ_def]

theorem fourierConv_flipZ {a b : (Fin 3 → ℤ) → ℂ} {s₁ s₂ : ℂ}
    (ha : ∀ l, a (flipZ l) = s₁ * a l) (hb : ∀ l, b (flipZ l) = s₂ * b l)
    (k : Fin 3 → ℤ) :
    perFourierConv a b (flipZ k) = (s₁ * s₂) * perFourierConv a b k := by
  simp only [perFourierConv]
  rw [← Equiv.tsum_eq flipZEquiv fun l ↦ a l * b (flipZ k - l), ← tsum_mul_left]
  refine tsum_congr fun l ↦ ?_
  change a (flipZ l) * b (flipZ k - flipZ l) = (s₁ * s₂) * (a l * b (k - l))
  have hfz : flipZ k - flipZ l = flipZ (k - l) := (flipZ_sub k l).symm
  rw [hfz, ha l, hb (k - l)]
  ring

/-- Helper bound for $H^2 \times L^2 \to L^2$ convolution. -/
theorem mulH2L2_summable_and_bound {L₁ L₂ h : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h) (u v : PerH) :
    (∀ k, Summable fun l ↦ modeCoeff L₁ L₂ h 2 u l * v.1 (k - l)) ∧
      Summable (fun k ↦ ‖perFourierConv (modeCoeff L₁ L₂ h 2 u) v.1 k‖ ^ 2) ∧
      ∑' k, ‖perFourierConv (modeCoeff L₁ L₂ h 2 u) v.1 k‖ ^ 2 ≤
        (perSobolevConst L₁ L₂ h * ‖u‖ * ‖v‖) ^ 2 := by
  obtain ⟨ha1, ha1_le⟩ := summable_and_tsum_norm_modeCoeff_two_le hL₁ hL₂ hh u
  have hv2 : Summable fun l ↦ ‖v.1 l‖ ^ 2 := (hasSum_norm_sq_L2Freq v.1).summable
  have hpt (k : Fin 3 → ℤ) :
      Summable (fun l ↦ modeCoeff L₁ L₂ h 2 u l * v.1 (k - l)) ∧
        ‖perFourierConv (modeCoeff L₁ L₂ h 2 u) v.1 k‖ ^ 2 ≤
          (∑' l, ‖modeCoeff L₁ L₂ h 2 u l‖) *
            ∑' l, ‖modeCoeff L₁ L₂ h 2 u l‖ * ‖v.1 (k - l)‖ ^ 2 := by
    have hshift : Summable fun l ↦ ‖v.1 (k - l)‖ ^ 2 := (Equiv.subLeft k).summable_iff.mpr hv2
    have hmul_sum : Summable fun l ↦ ‖modeCoeff L₁ L₂ h 2 u l‖ * ‖v.1 (k - l)‖ ^ 2 :=
      (hshift.mul_left (∑' m, ‖modeCoeff L₁ L₂ h 2 u m‖)).of_nonneg_of_le
        (fun l ↦ mul_nonneg (norm_nonneg _) (sq_nonneg _)) fun l ↦
        mul_le_mul_of_nonneg_right (ha1.le_tsum l fun _ _ ↦ norm_nonneg _) (sq_nonneg _)
    have hcs := tsum_mul_le_sqrt_mul_sqrt
      (a := fun l ↦ Real.sqrt ‖modeCoeff L₁ L₂ h 2 u l‖)
      (b := fun l ↦ Real.sqrt ‖modeCoeff L₁ L₂ h 2 u l‖ * ‖v.1 (k - l)‖)
      (fun _ ↦ Real.sqrt_nonneg _)
      (fun _ ↦ mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
      (by simpa [Real.sq_sqrt (norm_nonneg _)] using ha1)
      (by simpa [mul_pow, Real.sq_sqrt (norm_nonneg _)] using hmul_sum)
    have hterm : (fun l ↦ Real.sqrt ‖modeCoeff L₁ L₂ h 2 u l‖ *
        (Real.sqrt ‖modeCoeff L₁ L₂ h 2 u l‖ * ‖v.1 (k - l)‖)) =
        fun l ↦ ‖modeCoeff L₁ L₂ h 2 u l * v.1 (k - l)‖ := by
      ext l
      rw [← mul_assoc, Real.mul_self_sqrt (norm_nonneg _), norm_mul]
    rw [hterm] at hcs
    have hsum_k : Summable fun l ↦ modeCoeff L₁ L₂ h 2 u l * v.1 (k - l) := hcs.1.of_norm
    refine ⟨hsum_k, ?_⟩
    have hnorm : ‖perFourierConv (modeCoeff L₁ L₂ h 2 u) v.1 k‖ ≤
        ∑' l, ‖modeCoeff L₁ L₂ h 2 u l * v.1 (k - l)‖ :=
      norm_tsum_le_tsum_norm hcs.1
    have hsq1 : ‖perFourierConv (modeCoeff L₁ L₂ h 2 u) v.1 k‖ ^ 2 ≤
        (∑' l, ‖modeCoeff L₁ L₂ h 2 u l * v.1 (k - l)‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    have hsq2 : (∑' l, ‖modeCoeff L₁ L₂ h 2 u l * v.1 (k - l)‖) ^ 2 ≤
        (∑' l, ‖modeCoeff L₁ L₂ h 2 u l‖) *
          ∑' l, ‖modeCoeff L₁ L₂ h 2 u l‖ * ‖v.1 (k - l)‖ ^ 2 := by
      simpa [mul_pow, Real.sq_sqrt (norm_nonneg _)] using hcs.2
    exact hsq1.trans hsq2
  have hfin (S : Finset (Fin 3 → ℤ)) :
      ∑ k ∈ S, ‖perFourierConv (modeCoeff L₁ L₂ h 2 u) v.1 k‖ ^ 2 ≤
        (perSobolevConst L₁ L₂ h * ‖u‖ * ‖v‖) ^ 2 := by
    have hterm_sum (k : Fin 3 → ℤ) :
        Summable fun l ↦ ‖modeCoeff L₁ L₂ h 2 u l‖ * ‖v.1 (k - l)‖ ^ 2 := by
      have hshift : Summable fun l ↦ ‖v.1 (k - l)‖ ^ 2 := (Equiv.subLeft k).summable_iff.mpr hv2
      exact (hshift.mul_left (∑' m, ‖modeCoeff L₁ L₂ h 2 u m‖)).of_nonneg_of_le
        (fun l ↦ mul_nonneg (norm_nonneg _) (sq_nonneg _)) fun l ↦
        mul_le_mul_of_nonneg_right (ha1.le_tsum l fun _ _ ↦ norm_nonneg _) (sq_nonneg _)
    calc ∑ k ∈ S, ‖perFourierConv (modeCoeff L₁ L₂ h 2 u) v.1 k‖ ^ 2
      _ ≤ ∑ k ∈ S, (∑' l, ‖modeCoeff L₁ L₂ h 2 u l‖) *
            ∑' l, ‖modeCoeff L₁ L₂ h 2 u l‖ * ‖v.1 (k - l)‖ ^ 2 :=
          Finset.sum_le_sum fun k _ ↦ (hpt k).2
      _ = (∑' l, ‖modeCoeff L₁ L₂ h 2 u l‖) *
            ∑' l, ∑ k ∈ S, ‖modeCoeff L₁ L₂ h 2 u l‖ * ‖v.1 (k - l)‖ ^ 2 := by
          rw [← Finset.mul_sum, Summable.tsum_finsetSum fun k _ ↦ hterm_sum k]
      _ ≤ (∑' l, ‖modeCoeff L₁ L₂ h 2 u l‖) *
            ∑' l, ‖modeCoeff L₁ L₂ h 2 u l‖ * ‖v‖ ^ 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (tsum_nonneg fun _ ↦ norm_nonneg _)
          refine Summable.tsum_le_tsum (fun l ↦ ?_)
            (summable_sum fun k _ ↦ hterm_sum k) (ha1.mul_right (‖v‖ ^ 2))
          rw [← Finset.mul_sum]
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          have hsub : ∑ k ∈ S, ‖v.1 (k - l)‖ ^ 2 ≤ ∑' k, ‖v.1 (k - l)‖ ^ 2 :=
            ((Equiv.subRight l).summable_iff.mpr hv2).sum_le_tsum S fun _ _ ↦ sq_nonneg _
          have heq : ∑' k, ‖v.1 (k - l)‖ ^ 2 = ∑' m, ‖v.1 m‖ ^ 2 :=
            Equiv.tsum_eq (Equiv.subRight l) fun m ↦ ‖v.1 m‖ ^ 2
          rw [heq, ← norm_sq_PerH] at hsub
          exact hsub
      _ = (∑' l, ‖modeCoeff L₁ L₂ h 2 u l‖) ^ 2 * ‖v‖ ^ 2 := by
          rw [tsum_mul_right]; ring
      _ ≤ (perSobolevConst L₁ L₂ h * ‖u‖) ^ 2 * ‖v‖ ^ 2 := by
          exact mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (tsum_nonneg fun _ ↦ norm_nonneg _) ha1_le 2) (sq_nonneg _)
      _ = (perSobolevConst L₁ L₂ h * ‖u‖ * ‖v‖) ^ 2 := by ring
  have hsum_all : Summable fun k ↦ ‖perFourierConv (modeCoeff L₁ L₂ h 2 u) v.1 k‖ ^ 2 :=
    summable_of_sum_le (fun _ ↦ sq_nonneg _) hfin
  exact ⟨fun k ↦ (hpt k).1, hsum_all, hsum_all.tsum_le_of_sum_le hfin⟩

/-- Continuous bilinear Sobolev multiplication $H^2 \times L^2 \to L^2$ in Fourier coordinates. -/
def mulH2L2 (L₁ L₂ h : ℝ) (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h) :
    PerH →L[ℝ] PerH →L[ℝ] PerH :=
  LinearMap.mkContinuous₂
    { toFun := fun u ↦
        { toFun := fun v ↦
            PerH.ofSummable (perFourierConv (modeCoeff L₁ L₂ h 2 u) v.1)
              (mulH2L2_summable_and_bound hL₁ hL₂ hh u v).2.1
              (fourierConv_neg (modeCoeff_neg L₁ L₂ h 2 u) v.2)
          map_add' := fun v₁ v₂ ↦ by
            ext k
            simp only [PerH.ofSummable_apply, Submodule.coe_add, lp.coeFn_add, Pi.add_apply,
              perFourierConv, mul_add]
            exact (mulH2L2_summable_and_bound hL₁ hL₂ hh u v₁).1 k |>.tsum_add
              ((mulH2L2_summable_and_bound hL₁ hL₂ hh u v₂).1 k)
          map_smul' := fun c v ↦ by
            ext k
            simp only [PerH.ofSummable_apply, Submodule.coe_smul_of_tower, lp.coeFn_smul,
              Pi.smul_apply, Complex.real_smul, RingHom.id_apply, perFourierConv]
            rw [← tsum_mul_left]
            exact tsum_congr fun l ↦ by ring }
      map_add' := fun u₁ u₂ ↦ by
        ext v k
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, PerH.ofSummable_apply,
          Submodule.coe_add, lp.coeFn_add, Pi.add_apply, perFourierConv, modeCoeff_add, add_mul]
        exact (mulH2L2_summable_and_bound hL₁ hL₂ hh u₁ v).1 k |>.tsum_add
          ((mulH2L2_summable_and_bound hL₁ hL₂ hh u₂ v).1 k)
      map_smul' := fun c u ↦ by
        ext v k
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, PerH.ofSummable_apply,
          Submodule.coe_smul_of_tower, lp.coeFn_smul, Pi.smul_apply, Complex.real_smul,
          RingHom.id_apply, perFourierConv, modeCoeff_smul]
        rw [← tsum_mul_left]
        exact tsum_congr fun l ↦ by ring }
    (perSobolevConst L₁ L₂ h) fun u v ↦ by
      have hrhs : 0 ≤ perSobolevConst L₁ L₂ h * ‖u‖ * ‖v‖ :=
        mul_nonneg (mul_nonneg (perSobolevConst_pos hL₁ hL₂ hh).le (norm_nonneg u)) (norm_nonneg v)
      refine le_of_sq_le_sq ?_ hrhs
      simp only [LinearMap.coe_mk, AddHom.coe_mk, norm_sq_PerH, PerH.ofSummable_apply]
      exact (mulH2L2_summable_and_bound hL₁ hL₂ hh u v).2.2

theorem modeCoeff_mulH2L2 {L₁ L₂ h : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    (u v : PerH) (k : Fin 3 → ℤ) :
    modeCoeff L₁ L₂ h 0 (mulH2L2 L₁ L₂ h hL₁ hL₂ hh u v) k =
      perFourierConv (modeCoeff L₁ L₂ h 2 u) (modeCoeff L₁ L₂ h 0 v) k := by
  simp only [modeCoeff_zero, perFourierConv, mulH2L2, LinearMap.mkContinuous₂_apply,
    LinearMap.coe_mk, AddHom.coe_mk, PerH.ofSummable_apply]

theorem norm_mulH2L2_le {L₁ L₂ h : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    (u v : PerH) :
    ‖mulH2L2 L₁ L₂ h hL₁ hL₂ hh u v‖ ≤ perSobolevConst L₁ L₂ h * ‖u‖ * ‖v‖ := by
  have hop : ‖mulH2L2 L₁ L₂ h hL₁ hL₂ hh‖ ≤ perSobolevConst L₁ L₂ h :=
    LinearMap.mkContinuous₂_norm_le _ (perSobolevConst_pos hL₁ hL₂ hh).le _
  exact ((mulH2L2 L₁ L₂ h hL₁ hL₂ hh).le_opNorm₂ u v).trans (by gcongr)

/-- Multiplication by a real Hermitian $H^2$ field is self-adjoint on $L^2$:
$\langle u f, g \rangle_{L^2} = \langle f, u g \rangle_{L^2}$. -/
theorem inner_mulH2L2_left {L₁ L₂ h : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    (u f g : PerH) :
    ⟪mulH2L2 L₁ L₂ h hL₁ hL₂ hh u f, g⟫ = ⟪f, mulH2L2 L₁ L₂ h hL₁ hL₂ hh u g⟫ := by
  let a : (Fin 3 → ℤ) → ℂ := modeCoeff L₁ L₂ h 2 u
  obtain ⟨ha1, _⟩ := summable_and_tsum_norm_modeCoeff_two_le hL₁ hL₂ hh u
  have hf2 : Summable fun m ↦ ‖f.1 m‖ ^ 2 := (hasSum_norm_sq_L2Freq f.1).summable
  have hg2 : Summable fun m ↦ ‖g.1 m‖ ^ 2 := (hasSum_norm_sq_L2Freq g.1).summable
  have hprod_sum : Summable fun p : (Fin 3 → ℤ) × (Fin 3 → ℤ) ↦
      (starRingEnd ℂ (a p.2) * starRingEnd ℂ (f.1 (p.1 - p.2)) * g.1 p.1).re := by
    refine Summable.of_norm ?_
    refine summable_of_sum_le (fun _ ↦ norm_nonneg _)
      (c := (∑' l, ‖a l‖) * ((‖f‖ ^ 2 + ‖g‖ ^ 2) / 2)) fun S ↦ ?_
    let S₁ : Finset (Fin 3 → ℤ) := S.image Prod.fst
    let S₂ : Finset (Fin 3 → ℤ) := S.image Prod.snd
    have hsub : S ⊆ S₁ ×ˢ S₂ := fun p hp ↦
      Finset.mem_product.mpr ⟨Finset.mem_image_of_mem Prod.fst hp,
        Finset.mem_image_of_mem Prod.snd hp⟩
    have hpt (p : (Fin 3 → ℤ) × (Fin 3 → ℤ)) :
        ‖(starRingEnd ℂ (a p.2) * starRingEnd ℂ (f.1 (p.1 - p.2)) * g.1 p.1).re‖ ≤
          ‖a p.2‖ * ((‖f.1 (p.1 - p.2)‖ ^ 2 + ‖g.1 p.1‖ ^ 2) / 2) := by
      have hre : ‖(starRingEnd ℂ (a p.2) * starRingEnd ℂ (f.1 (p.1 - p.2)) * g.1 p.1).re‖ ≤
          ‖starRingEnd ℂ (a p.2) * starRingEnd ℂ (f.1 (p.1 - p.2)) * g.1 p.1‖ := by
        simpa only [Real.norm_eq_abs] using Complex.abs_re_le_norm _
      have hnm : ‖starRingEnd ℂ (a p.2) * starRingEnd ℂ (f.1 (p.1 - p.2)) * g.1 p.1‖ =
          ‖a p.2‖ * (‖f.1 (p.1 - p.2)‖ * ‖g.1 p.1‖) := by
        simp only [norm_mul, starRingEnd_apply, norm_star, mul_assoc]
      have hamgm : ‖f.1 (p.1 - p.2)‖ * ‖g.1 p.1‖ ≤
          (‖f.1 (p.1 - p.2)‖ ^ 2 + ‖g.1 p.1‖ ^ 2) / 2 := by
        nlinarith [sq_nonneg (‖f.1 (p.1 - p.2)‖ - ‖g.1 p.1‖)]
      exact hre.trans (hnm.le.trans (mul_le_mul_of_nonneg_left hamgm (norm_nonneg _)))
    calc ∑ p ∈ S, ‖(starRingEnd ℂ (a p.2) * starRingEnd ℂ (f.1 (p.1 - p.2)) * g.1 p.1).re‖
      _ ≤ ∑ p ∈ S₁ ×ˢ S₂, ‖a p.2‖ * ((‖f.1 (p.1 - p.2)‖ ^ 2 + ‖g.1 p.1‖ ^ 2) / 2) :=
          (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ norm_nonneg _).trans
            (Finset.sum_le_sum fun p _ ↦ hpt p)
      _ = ∑ l ∈ S₂, ‖a l‖ * ∑ k ∈ S₁, (‖f.1 (k - l)‖ ^ 2 + ‖g.1 k‖ ^ 2) / 2 := by
          rw [Finset.sum_product_right]
          exact Finset.sum_congr rfl fun l _ ↦ by dsimp only; rw [← Finset.mul_sum]
      _ ≤ ∑ l ∈ S₂, ‖a l‖ * ((‖f‖ ^ 2 + ‖g‖ ^ 2) / 2) := by
          refine Finset.sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          rw [← Finset.sum_div, Finset.sum_add_distrib]
          have hfS : ∑ k ∈ S₁, ‖f.1 (k - l)‖ ^ 2 ≤ ‖f‖ ^ 2 := by
            have h1 := ((Equiv.subRight l).summable_iff.mpr hf2).sum_le_tsum S₁
              fun _ _ ↦ sq_nonneg _
            rwa [Equiv.tsum_eq (Equiv.subRight l) fun m ↦ ‖f.1 m‖ ^ 2, ← norm_sq_PerH] at h1
          have hgS : ∑ k ∈ S₁, ‖g.1 k‖ ^ 2 ≤ ‖g‖ ^ 2 := by
            have h1 := hg2.sum_le_tsum S₁ fun _ _ ↦ sq_nonneg _
            rwa [← norm_sq_PerH] at h1
          linarith
      _ = (∑ l ∈ S₂, ‖a l‖) * ((‖f‖ ^ 2 + ‖g‖ ^ 2) / 2) := (Finset.sum_mul _ _ _).symm
      _ ≤ (∑' l, ‖a l‖) * ((‖f‖ ^ 2 + ‖g‖ ^ 2) / 2) :=
          mul_le_mul_of_nonneg_right (ha1.sum_le_tsum S₂ fun _ _ ↦ norm_nonneg _) (by positivity)
  have hlhs_inner (k : Fin 3 → ℤ) :
      (starRingEnd ℂ (perFourierConv a f.1 k) * g.1 k).re =
        ∑' l, (starRingEnd ℂ (a l) * starRingEnd ℂ (f.1 (k - l)) * g.1 k).re := by
    have hs := (mulH2L2_summable_and_bound hL₁ hL₂ hh u f).1 k
    have hs' : Summable fun l ↦ starRingEnd ℂ (a l) * starRingEnd ℂ (f.1 (k - l)) * g.1 k := by
      have heq : (fun l ↦ starRingEnd ℂ (a l) * starRingEnd ℂ (f.1 (k - l)) * g.1 k) =
          fun l ↦ starRingEnd ℂ (a l * f.1 (k - l)) * g.1 k := by
        ext l; rw [map_mul]
      rw [heq]
      exact (Complex.conjCLE.summable.mpr hs).mul_right (g.1 k)
    have hre := Complex.reCLM.map_tsum hs'
    simp only [Complex.reCLM_apply] at hre
    rw [← hre]
    congr 1
    simp only [perFourierConv]
    rw [Complex.conj_tsum, ← tsum_mul_right]
    refine tsum_congr fun l ↦ ?_
    rw [map_mul]
  have hrhs_inner (m : Fin 3 → ℤ) :
      (starRingEnd ℂ (f.1 m) * perFourierConv a g.1 m).re =
        ∑' l, (starRingEnd ℂ (f.1 m) * (a l * g.1 (m - l))).re := by
    have hs := (mulH2L2_summable_and_bound hL₁ hL₂ hh u g).1 m
    have hs' : Summable fun l ↦ starRingEnd ℂ (f.1 m) * (a l * g.1 (m - l)) :=
      hs.mul_left (starRingEnd ℂ (f.1 m))
    have hre := Complex.reCLM.map_tsum hs'
    simp only [Complex.reCLM_apply] at hre
    rw [← hre]
    congr 1
    simp only [perFourierConv, ← tsum_mul_left]
  rw [inner_PerH, inner_PerH]
  change ∑' k, (starRingEnd ℂ (perFourierConv a f.1 k) * g.1 k).re =
    ∑' m, (starRingEnd ℂ (f.1 m) * perFourierConv a g.1 m).re
  simp_rw [hlhs_inner, hrhs_inner]
  have hcomm1 :
      ∑' k, ∑' l, (starRingEnd ℂ (a l) * starRingEnd ℂ (f.1 (k - l)) * g.1 k).re =
        ∑' l, ∑' k, (starRingEnd ℂ (a l) * starRingEnd ℂ (f.1 (k - l)) * g.1 k).re :=
    Summable.tsum_comm ((Equiv.prodComm _ _).summable_iff.mpr hprod_sum)
  rw [hcomm1]
  rw [← Equiv.tsum_eq (Equiv.neg (Fin 3 → ℤ))]
  simp only [Equiv.neg_apply]
  have hstep : ∑' l, ∑' k, (starRingEnd ℂ (a (-l)) * starRingEnd ℂ (f.1 (k - -l)) * g.1 k).re =
      ∑' l, ∑' m, (starRingEnd ℂ (f.1 m) * (a l * g.1 (m - l))).re := by
    refine tsum_congr fun l ↦ ?_
    rw [← Equiv.tsum_eq (Equiv.subRight l)]
    refine tsum_congr fun m ↦ ?_
    have ha_neg : starRingEnd ℂ (a (-l)) = a l := by
      simp [a, modeCoeff_neg]
    have hml : m - l - -l = m := by abel
    simp only [Equiv.subRight_apply, ha_neg, hml]
    congr 1; ring
  rw [hstep]
  have hprod_sum2 : Summable fun p : (Fin 3 → ℤ) × (Fin 3 → ℤ) ↦
      (starRingEnd ℂ (f.1 p.2) * (a p.1 * g.1 (p.2 - p.1))).re := by
    let e : (Fin 3 → ℤ) × (Fin 3 → ℤ) ≃ (Fin 3 → ℤ) × (Fin 3 → ℤ) :=
      { toFun := fun p ↦ (p.2 - p.1, -p.1)
        invFun := fun q ↦ (-q.2, q.1 - q.2)
        left_inv := fun ⟨l, m⟩ ↦ Prod.ext (neg_neg l) (by ext j; simp)
        right_inv := fun ⟨k, l⟩ ↦ Prod.ext (by ext j; simp) (neg_neg l) }
    have hcomp := e.summable_iff.mpr hprod_sum
    refine hcomp.congr fun ⟨l, m⟩ ↦ ?_
    have ha_neg : starRingEnd ℂ (a (-l)) = a l := by simp [a, modeCoeff_neg]
    have hml : m - l - -l = m := by abel
    simp only [Function.comp_apply, e, Equiv.coe_fn_mk, ha_neg, hml]
    congr 1; ring
  exact Summable.tsum_comm ((Equiv.prodComm _ _).summable_iff.mpr hprod_sum2)

/-- Helper bound for $H^1 \times H^1 \to L^2$ convolution via the 3-line AM-GM kernel bound. -/
theorem mulH1H1_summable_and_bound {L₁ L₂ h : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h) (u v : PerH) :
    (∀ k, Summable fun l ↦ modeCoeff L₁ L₂ h 1 u l * modeCoeff L₁ L₂ h 1 v (k - l)) ∧
      Summable (fun k ↦ ‖perFourierConv (modeCoeff L₁ L₂ h 1 u) (modeCoeff L₁ L₂ h 1 v) k‖ ^ 2) ∧
      ∑' k, ‖perFourierConv (modeCoeff L₁ L₂ h 1 u) (modeCoeff L₁ L₂ h 1 v) k‖ ^ 2 ≤
        (perSobolevConst L₁ L₂ h * ‖u‖ * ‖v‖) ^ 2 := by
  have hu2 : Summable fun l ↦ ‖u.1 l‖ ^ 2 := (hasSum_norm_sq_L2Freq u.1).summable
  have hv2 : Summable fun l ↦ ‖v.1 l‖ ^ 2 := (hasSum_norm_sq_L2Freq v.1).summable
  have hmul_sum (k : Fin 3 → ℤ) : Summable fun l ↦ ‖u.1 l‖ ^ 2 * ‖v.1 (k - l)‖ ^ 2 := by
    have hshift : Summable fun l ↦ ‖v.1 (k - l)‖ ^ 2 := (Equiv.subLeft k).summable_iff.mpr hv2
    exact (hshift.mul_left (‖u‖ ^ 2)).of_nonneg_of_le
      (fun l ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)) fun l ↦ by
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        rw [norm_sq_PerH]
        exact hu2.le_tsum l fun _ _ ↦ sq_nonneg _
  have hpt (k : Fin 3 → ℤ) :
      Summable (fun l ↦ modeCoeff L₁ L₂ h 1 u l * modeCoeff L₁ L₂ h 1 v (k - l)) ∧
        ‖perFourierConv (modeCoeff L₁ L₂ h 1 u) (modeCoeff L₁ L₂ h 1 v) k‖ ^ 2 ≤
          perSobolevConst L₁ L₂ h ^ 2 * ∑' l, ‖u.1 l‖ ^ 2 * ‖v.1 (k - l)‖ ^ 2 := by
    obtain ⟨hker_sum, hker_le⟩ := summable_and_tsum_inv_sobolevWeight_one_mul_le hL₁ hL₂ hh k
    have ha_sum : Summable fun l ↦
        ((Real.sqrt (sobolevWeight L₁ L₂ h 1 l) *
          Real.sqrt (sobolevWeight L₁ L₂ h 1 (k - l)))⁻¹) ^ 2 := by
      refine hker_sum.congr fun l ↦ ?_
      rw [inv_pow, mul_pow, Real.sq_sqrt (sobolevWeight_pos L₁ L₂ h 1 l).le,
        Real.sq_sqrt (sobolevWeight_pos L₁ L₂ h 1 (k - l)).le]
    have hb_sum : Summable fun l ↦ (‖u.1 l‖ * ‖v.1 (k - l)‖) ^ 2 := by
      simpa [mul_pow] using hmul_sum k
    have hcs := tsum_mul_le_sqrt_mul_sqrt
      (fun l ↦ inv_nonneg.mpr (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
      (fun l ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)) ha_sum hb_sum
    have hterm : (fun l ↦ (Real.sqrt (sobolevWeight L₁ L₂ h 1 l) *
          Real.sqrt (sobolevWeight L₁ L₂ h 1 (k - l)))⁻¹ * (‖u.1 l‖ * ‖v.1 (k - l)‖)) =
        fun l ↦ ‖modeCoeff L₁ L₂ h 1 u l * modeCoeff L₁ L₂ h 1 v (k - l)‖ := by
      ext l
      simp only [modeCoeff_def, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.sqrt_pos.mpr (sobolevWeight_pos L₁ L₂ h 1 _)), mul_inv]
      ring
    rw [hterm] at hcs
    refine ⟨hcs.1.of_norm, ?_⟩
    have hnorm : ‖perFourierConv (modeCoeff L₁ L₂ h 1 u) (modeCoeff L₁ L₂ h 1 v) k‖ ≤
        ∑' l, ‖modeCoeff L₁ L₂ h 1 u l * modeCoeff L₁ L₂ h 1 v (k - l)‖ :=
      norm_tsum_le_tsum_norm hcs.1
    have hA_eq : ∑' l, ((Real.sqrt (sobolevWeight L₁ L₂ h 1 l) *
        Real.sqrt (sobolevWeight L₁ L₂ h 1 (k - l)))⁻¹) ^ 2 =
        ∑' l, (sobolevWeight L₁ L₂ h 1 l * sobolevWeight L₁ L₂ h 1 (k - l))⁻¹ := by
      refine tsum_congr fun l ↦ ?_
      rw [inv_pow, mul_pow, Real.sq_sqrt (sobolevWeight_pos L₁ L₂ h 1 l).le,
        Real.sq_sqrt (sobolevWeight_pos L₁ L₂ h 1 (k - l)).le]
    have hB_eq : ∑' l, (‖u.1 l‖ * ‖v.1 (k - l)‖) ^ 2 = ∑' l, ‖u.1 l‖ ^ 2 * ‖v.1 (k - l)‖ ^ 2 :=
      tsum_congr fun l ↦ mul_pow _ _ 2
    have hcs2 := hcs.2
    rw [hA_eq, hB_eq] at hcs2
    calc ‖perFourierConv (modeCoeff L₁ L₂ h 1 u) (modeCoeff L₁ L₂ h 1 v) k‖ ^ 2
      _ ≤ (∑' l, ‖modeCoeff L₁ L₂ h 1 u l * modeCoeff L₁ L₂ h 1 v (k - l)‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      _ ≤ (∑' l, (sobolevWeight L₁ L₂ h 1 l * sobolevWeight L₁ L₂ h 1 (k - l))⁻¹) *
            ∑' l, ‖u.1 l‖ ^ 2 * ‖v.1 (k - l)‖ ^ 2 := hcs2
      _ ≤ perSobolevConst L₁ L₂ h ^ 2 * ∑' l, ‖u.1 l‖ ^ 2 * ‖v.1 (k - l)‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hker_le (tsum_nonneg fun _ ↦ by positivity)
  have hfin (S : Finset (Fin 3 → ℤ)) :
      ∑ k ∈ S, ‖perFourierConv (modeCoeff L₁ L₂ h 1 u) (modeCoeff L₁ L₂ h 1 v) k‖ ^ 2 ≤
        (perSobolevConst L₁ L₂ h * ‖u‖ * ‖v‖) ^ 2 := by
    calc ∑ k ∈ S, ‖perFourierConv (modeCoeff L₁ L₂ h 1 u) (modeCoeff L₁ L₂ h 1 v) k‖ ^ 2
      _ ≤ ∑ k ∈ S, perSobolevConst L₁ L₂ h ^ 2 * ∑' l, ‖u.1 l‖ ^ 2 * ‖v.1 (k - l)‖ ^ 2 :=
          Finset.sum_le_sum fun k _ ↦ (hpt k).2
      _ = perSobolevConst L₁ L₂ h ^ 2 * ∑' l, ∑ k ∈ S, ‖u.1 l‖ ^ 2 * ‖v.1 (k - l)‖ ^ 2 := by
          rw [← Finset.mul_sum, Summable.tsum_finsetSum fun k _ ↦ hmul_sum k]
      _ ≤ perSobolevConst L₁ L₂ h ^ 2 * ∑' l, ‖u.1 l‖ ^ 2 * ‖v‖ ^ 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          refine Summable.tsum_le_tsum (fun l ↦ ?_)
            (summable_sum fun k _ ↦ hmul_sum k) (hu2.mul_right (‖v‖ ^ 2))
          rw [← Finset.mul_sum]
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          have hsub : ∑ k ∈ S, ‖v.1 (k - l)‖ ^ 2 ≤ ∑' k, ‖v.1 (k - l)‖ ^ 2 :=
            ((Equiv.subRight l).summable_iff.mpr hv2).sum_le_tsum S fun _ _ ↦ sq_nonneg _
          have heq : ∑' k, ‖v.1 (k - l)‖ ^ 2 = ∑' m, ‖v.1 m‖ ^ 2 :=
            Equiv.tsum_eq (Equiv.subRight l) fun m ↦ ‖v.1 m‖ ^ 2
          rw [heq, ← norm_sq_PerH] at hsub
          exact hsub
      _ = (perSobolevConst L₁ L₂ h * ‖u‖ * ‖v‖) ^ 2 := by
          rw [tsum_mul_right, ← norm_sq_PerH]; ring
  have hsum_all :
      Summable fun k ↦ ‖perFourierConv (modeCoeff L₁ L₂ h 1 u) (modeCoeff L₁ L₂ h 1 v) k‖ ^ 2 :=
    summable_of_sum_le (fun _ ↦ sq_nonneg _) hfin
  exact ⟨fun k ↦ (hpt k).1, hsum_all, hsum_all.tsum_le_of_sum_le hfin⟩

/-- Continuous bilinear Sobolev multiplication $H^1 \times H^1 \to L^2$ in Fourier coordinates. -/
def mulH1H1 (L₁ L₂ h : ℝ) (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h) :
    PerH →L[ℝ] PerH →L[ℝ] PerH :=
  LinearMap.mkContinuous₂
    { toFun := fun u ↦
        { toFun := fun v ↦
            PerH.ofSummable (perFourierConv (modeCoeff L₁ L₂ h 1 u) (modeCoeff L₁ L₂ h 1 v))
              (mulH1H1_summable_and_bound hL₁ hL₂ hh u v).2.1
              (fourierConv_neg (modeCoeff_neg L₁ L₂ h 1 u) (modeCoeff_neg L₁ L₂ h 1 v))
          map_add' := fun v₁ v₂ ↦ by
            ext k
            simp only [PerH.ofSummable_apply, Submodule.coe_add, lp.coeFn_add, Pi.add_apply,
              perFourierConv, modeCoeff_add, mul_add]
            exact (mulH1H1_summable_and_bound hL₁ hL₂ hh u v₁).1 k |>.tsum_add
              ((mulH1H1_summable_and_bound hL₁ hL₂ hh u v₂).1 k)
          map_smul' := fun c v ↦ by
            ext k
            simp only [PerH.ofSummable_apply, Submodule.coe_smul_of_tower, lp.coeFn_smul,
              Pi.smul_apply, Complex.real_smul, RingHom.id_apply, perFourierConv, modeCoeff_smul]
            rw [← tsum_mul_left]
            exact tsum_congr fun l ↦ by ring }
      map_add' := fun u₁ u₂ ↦ by
        ext v k
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, PerH.ofSummable_apply,
          Submodule.coe_add, lp.coeFn_add, Pi.add_apply, perFourierConv, modeCoeff_add, add_mul]
        exact (mulH1H1_summable_and_bound hL₁ hL₂ hh u₁ v).1 k |>.tsum_add
          ((mulH1H1_summable_and_bound hL₁ hL₂ hh u₂ v).1 k)
      map_smul' := fun c u ↦ by
        ext v k
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, PerH.ofSummable_apply,
          Submodule.coe_smul_of_tower, lp.coeFn_smul, Pi.smul_apply, Complex.real_smul,
          RingHom.id_apply, perFourierConv, modeCoeff_smul]
        rw [← tsum_mul_left]
        exact tsum_congr fun l ↦ by ring }
    (perSobolevConst L₁ L₂ h) fun u v ↦ by
      have hrhs : 0 ≤ perSobolevConst L₁ L₂ h * ‖u‖ * ‖v‖ :=
        mul_nonneg (mul_nonneg (perSobolevConst_pos hL₁ hL₂ hh).le (norm_nonneg u)) (norm_nonneg v)
      refine le_of_sq_le_sq ?_ hrhs
      simp only [LinearMap.coe_mk, AddHom.coe_mk, norm_sq_PerH, PerH.ofSummable_apply]
      exact (mulH1H1_summable_and_bound hL₁ hL₂ hh u v).2.2

theorem modeCoeff_mulH1H1 {L₁ L₂ h : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    (u v : PerH) (k : Fin 3 → ℤ) :
    modeCoeff L₁ L₂ h 0 (mulH1H1 L₁ L₂ h hL₁ hL₂ hh u v) k =
      perFourierConv (modeCoeff L₁ L₂ h 1 u) (modeCoeff L₁ L₂ h 1 v) k := by
  simp only [modeCoeff_zero, mulH1H1, LinearMap.mkContinuous₂_apply, LinearMap.coe_mk,
    AddHom.coe_mk, PerH.ofSummable_apply]

theorem norm_mulH1H1_le {L₁ L₂ h : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    (u v : PerH) :
    ‖mulH1H1 L₁ L₂ h hL₁ hL₂ hh u v‖ ≤ perSobolevConst L₁ L₂ h * ‖u‖ * ‖v‖ := by
  have hop : ‖mulH1H1 L₁ L₂ h hL₁ hL₂ hh‖ ≤ perSobolevConst L₁ L₂ h :=
    LinearMap.mkContinuous₂_norm_le _ (perSobolevConst_pos hL₁ hL₂ hh).le _
  exact ((mulH1H1 L₁ L₂ h hL₁ hL₂ hh).le_opNorm₂ u v).trans (by gcongr)

theorem mulH1H1_comm {L₁ L₂ h : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h) (u v : PerH) :
    mulH1H1 L₁ L₂ h hL₁ hL₂ hh u v = mulH1H1 L₁ L₂ h hL₁ hL₂ hh v u := by
  ext k
  simpa only [modeCoeff_zero] using
    (modeCoeff_mulH1H1 hL₁ hL₂ hh u v k).trans
      ((perFourierConv_comm _ _ k).trans (modeCoeff_mulH1H1 hL₁ hL₂ hh v u k).symm)

theorem mulH2L2_embedPerH {L₁ L₂ h : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    (u v : PerH) :
    mulH2L2 L₁ L₂ h hL₁ hL₂ hh u (embedPerH L₁ L₂ h (Nat.zero_le 1) v) =
      mulH1H1 L₁ L₂ h hL₁ hL₂ hh (embedPerH L₁ L₂ h (show 1 ≤ 2 by omega) u) v := by
  ext k
  have h1 := modeCoeff_mulH2L2 hL₁ hL₂ hh u (embedPerH L₁ L₂ h (Nat.zero_le 1) v) k
  have h2 := modeCoeff_mulH1H1 hL₁ hL₂ hh (embedPerH L₁ L₂ h (show 1 ≤ 2 by omega) u) v k
  simp only [modeCoeff_zero, perFourierConv, modeCoeff_embedPerH] at h1 h2
  exact h1.trans h2.symm

/-- Modewise Leibniz identity for $u \in H^2$, $v \in H^1$:
$i \omega_j(k) (\hat u * \hat v)(k) = (\widehat{\partial_j u} * \hat v)(k) +
(\hat u * \widehat{\partial_j v})(k)$. -/
theorem freqVec_mul_fourierConv_H2H1 {L₁ L₂ h : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    (j : Fin 3) (u v : PerH) (k : Fin 3 → ℤ) :
    (Complex.I * (freqVec L₁ L₂ h k j : ℂ)) *
        perFourierConv (modeCoeff L₁ L₂ h 2 u) (modeCoeff L₁ L₂ h 1 v) k =
      modeCoeff L₁ L₂ h 0 (mulH1H1 L₁ L₂ h hL₁ hL₂ hh (derivMode L₁ L₂ h j u) v +
        mulH2L2 L₁ L₂ h hL₁ hL₂ hh u (derivMode L₁ L₂ h j v)) k := by
  rw [modeCoeff_add, modeCoeff_mulH1H1, modeCoeff_mulH2L2]
  have hs1 := (mulH1H1_summable_and_bound hL₁ hL₂ hh (derivMode L₁ L₂ h j u) v).1 k
  have hs2 := (mulH2L2_summable_and_bound hL₁ hL₂ hh u (derivMode L₁ L₂ h j v)).1 k
  have hadd := hs1.tsum_add hs2
  simp only [perFourierConv, ← tsum_mul_left] at hadd ⊢
  have hadd' :
      ∑' l, (modeCoeff L₁ L₂ h 1 (derivMode L₁ L₂ h j u) l * modeCoeff L₁ L₂ h 1 v (k - l) +
        modeCoeff L₁ L₂ h 2 u l * modeCoeff L₁ L₂ h 0 (derivMode L₁ L₂ h j v) (k - l)) =
      (∑' l, modeCoeff L₁ L₂ h 1 (derivMode L₁ L₂ h j u) l * modeCoeff L₁ L₂ h 1 v (k - l)) +
        ∑' l, modeCoeff L₁ L₂ h 2 u l * modeCoeff L₁ L₂ h 0 (derivMode L₁ L₂ h j v) (k - l) := by
    simpa only [modeCoeff_zero] using hadd
  rw [← hadd']
  refine tsum_congr fun l ↦ ?_
  rw [modeCoeff_derivMode L₁ L₂ h j 1 u l, modeCoeff_derivMode L₁ L₂ h j 0 v (k - l)]
  have hfreq : freqVec L₁ L₂ h k j = freqVec L₁ L₂ h l j + freqVec L₁ L₂ h (k - l) j := by
    simp only [freqVec_def, Pi.sub_apply, Int.cast_sub]
    ring
  rw [hfreq, Complex.ofReal_add]
  ring

/-- Helper bound for $H^2 \times H^1 \to H^1$ convolution. -/
theorem mulH2H1_summable_and_bound {L₁ L₂ h : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h) (u v : PerH) :
    Summable (fun k ↦ ‖((Real.sqrt (sobolevWeight L₁ L₂ h 1 k) : ℝ) : ℂ) *
        perFourierConv (modeCoeff L₁ L₂ h 2 u) (modeCoeff L₁ L₂ h 1 v) k‖ ^ 2) ∧
      ∑' k, ‖((Real.sqrt (sobolevWeight L₁ L₂ h 1 k) : ℝ) : ℂ) *
        perFourierConv (modeCoeff L₁ L₂ h 2 u) (modeCoeff L₁ L₂ h 1 v) k‖ ^ 2 ≤
        (4 * perSobolevConst L₁ L₂ h * ‖u‖ * ‖v‖) ^ 2 := by
  let f0 : PerH := mulH2L2 L₁ L₂ h hL₁ hL₂ hh u (embedPerH L₁ L₂ h (Nat.zero_le 1) v)
  let fj : Fin 3 → PerH := fun j ↦
    mulH1H1 L₁ L₂ h hL₁ hL₂ hh (derivMode L₁ L₂ h j u) v +
      mulH2L2 L₁ L₂ h hL₁ hL₂ hh u (derivMode L₁ L₂ h j v)
  have hterm (k : Fin 3 → ℤ) :
      ‖((Real.sqrt (sobolevWeight L₁ L₂ h 1 k) : ℝ) : ℂ) *
          perFourierConv (modeCoeff L₁ L₂ h 2 u) (modeCoeff L₁ L₂ h 1 v) k‖ ^ 2 =
        ‖f0.1 k‖ ^ 2 + ∑ j : Fin 3, ‖(fj j).1 k‖ ^ 2 := by
    have h0 : f0.1 k = perFourierConv (modeCoeff L₁ L₂ h 2 u) (modeCoeff L₁ L₂ h 1 v) k := by
      have hm := modeCoeff_mulH2L2 hL₁ hL₂ hh u (embedPerH L₁ L₂ h (Nat.zero_le 1) v) k
      simpa only [f0, modeCoeff_zero, perFourierConv, modeCoeff_embedPerH] using hm
    have hj (j : Fin 3) : ‖(fj j).1 k‖ ^ 2 =
        freqVec L₁ L₂ h k j ^ 2 *
          ‖perFourierConv (modeCoeff L₁ L₂ h 2 u) (modeCoeff L₁ L₂ h 1 v) k‖ ^ 2 := by
      have hm := freqVec_mul_fourierConv_H2H1 hL₁ hL₂ hh j u v k
      rw [modeCoeff_zero] at hm
      rw [← hm, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
        mul_pow, sq_abs]
    simp_rw [hj, ← Finset.sum_mul]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.sqrt_pos.mpr (sobolevWeight_pos L₁ L₂ h 1 k)), mul_pow,
      Real.sq_sqrt (sobolevWeight_pos L₁ L₂ h 1 k).le, sobolevWeight_def, pow_one, h0]
    change (1 + freqSq L₁ L₂ h k) * _ = _ + freqSq L₁ L₂ h k * _
    ring
  have hsum_rhs : Summable fun k ↦ ‖f0.1 k‖ ^ 2 + ∑ j : Fin 3, ‖(fj j).1 k‖ ^ 2 :=
    (hasSum_norm_sq_L2Freq f0.1).summable.add
      (summable_sum fun j _ ↦ (hasSum_norm_sq_L2Freq (fj j).1).summable)
  refine ⟨hsum_rhs.congr fun k ↦ (hterm k).symm, ?_⟩
  rw [tsum_congr hterm, (hasSum_norm_sq_L2Freq f0.1).summable.tsum_add
    (summable_sum fun j _ ↦ (hasSum_norm_sq_L2Freq (fj j).1).summable),
    Summable.tsum_finsetSum fun j _ ↦ (hasSum_norm_sq_L2Freq (fj j).1).summable]
  simp_rw [← norm_sq_PerH]
  have hf0 : ‖f0‖ ≤ perSobolevConst L₁ L₂ h * ‖u‖ * ‖v‖ := by
    calc ‖f0‖ ≤ perSobolevConst L₁ L₂ h * ‖u‖ * ‖embedPerH L₁ L₂ h (Nat.zero_le 1) v‖ :=
          norm_mulH2L2_le hL₁ hL₂ hh u _
      _ ≤ perSobolevConst L₁ L₂ h * ‖u‖ * ‖v‖ :=
          mul_le_mul_of_nonneg_left (norm_embedPerH_le L₁ L₂ h (Nat.zero_le 1) v)
            (mul_nonneg (perSobolevConst_pos hL₁ hL₂ hh).le (norm_nonneg u))
  have hfj (j : Fin 3) : ‖fj j‖ ≤ 2 * perSobolevConst L₁ L₂ h * ‖u‖ * ‖v‖ := by
    have h1 : ‖mulH1H1 L₁ L₂ h hL₁ hL₂ hh (derivMode L₁ L₂ h j u) v‖ ≤
        perSobolevConst L₁ L₂ h * ‖u‖ * ‖v‖ := by
      calc ‖mulH1H1 L₁ L₂ h hL₁ hL₂ hh (derivMode L₁ L₂ h j u) v‖
        _ ≤ perSobolevConst L₁ L₂ h * ‖derivMode L₁ L₂ h j u‖ * ‖v‖ :=
            norm_mulH1H1_le hL₁ hL₂ hh _ v
        _ ≤ perSobolevConst L₁ L₂ h * ‖u‖ * ‖v‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (norm_derivMode_le L₁ L₂ h j u)
                (perSobolevConst_pos hL₁ hL₂ hh).le) (norm_nonneg v)
    have h2 : ‖mulH2L2 L₁ L₂ h hL₁ hL₂ hh u (derivMode L₁ L₂ h j v)‖ ≤
        perSobolevConst L₁ L₂ h * ‖u‖ * ‖v‖ := by
      calc ‖mulH2L2 L₁ L₂ h hL₁ hL₂ hh u (derivMode L₁ L₂ h j v)‖
        _ ≤ perSobolevConst L₁ L₂ h * ‖u‖ * ‖derivMode L₁ L₂ h j v‖ :=
            norm_mulH2L2_le hL₁ hL₂ hh u _
        _ ≤ perSobolevConst L₁ L₂ h * ‖u‖ * ‖v‖ :=
            mul_le_mul_of_nonneg_left (norm_derivMode_le L₁ L₂ h j v)
              (mul_nonneg (perSobolevConst_pos hL₁ hL₂ hh).le (norm_nonneg u))
    calc ‖fj j‖ ≤ ‖mulH1H1 L₁ L₂ h hL₁ hL₂ hh (derivMode L₁ L₂ h j u) v‖ +
          ‖mulH2L2 L₁ L₂ h hL₁ hL₂ hh u (derivMode L₁ L₂ h j v)‖ := norm_add_le _ _
      _ ≤ 2 * perSobolevConst L₁ L₂ h * ‖u‖ * ‖v‖ := by linarith
  set M : ℝ := perSobolevConst L₁ L₂ h * ‖u‖ * ‖v‖
  have hM : 0 ≤ M := mul_nonneg (mul_nonneg (perSobolevConst_pos hL₁ hL₂ hh).le (norm_nonneg u))
    (norm_nonneg v)
  have hf0_sq : ‖f0‖ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hf0 2
  have hfj_sq (j : Fin 3) : ‖fj j‖ ^ 2 ≤ (2 * M) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (by simpa [M, mul_assoc] using hfj j) 2
  have hsum_fj : ∑ j : Fin 3, ‖fj j‖ ^ 2 ≤ 3 * (2 * M) ^ 2 := by
    calc ∑ j : Fin 3, ‖fj j‖ ^ 2 ≤ ∑ _j : Fin 3, (2 * M) ^ 2 := Finset.sum_le_sum fun j _ ↦ hfj_sq j
      _ = 3 * (2 * M) ^ 2 := by simp
  have h13 : M ^ 2 + 3 * (2 * M) ^ 2 ≤ (4 * M) ^ 2 := by nlinarith
  have h4eq : (4 * perSobolevConst L₁ L₂ h * ‖u‖ * ‖v‖) ^ 2 = (4 * M) ^ 2 := by ring
  linarith

/-- Continuous bilinear Sobolev multiplication $H^2 \times H^1 \to H^1$ in Fourier coordinates. -/
def mulH2H1 (L₁ L₂ h : ℝ) (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h) :
    PerH →L[ℝ] PerH →L[ℝ] PerH :=
  LinearMap.mkContinuous₂
    { toFun := fun u ↦
        { toFun := fun v ↦
            PerH.ofSummable
              (fun k ↦ ((Real.sqrt (sobolevWeight L₁ L₂ h 1 k) : ℝ) : ℂ) *
                perFourierConv (modeCoeff L₁ L₂ h 2 u) (modeCoeff L₁ L₂ h 1 v) k)
              (mulH2H1_summable_and_bound hL₁ hL₂ hh u v).1
              (fun k ↦ by
                rw [sobolevWeight_neg, fourierConv_neg (modeCoeff_neg L₁ L₂ h 2 u)
                  (modeCoeff_neg L₁ L₂ h 1 v), map_mul, Complex.conj_ofReal])
          map_add' := fun v₁ v₂ ↦ by
            ext k
            simp only [PerH.ofSummable_apply, Submodule.coe_add, lp.coeFn_add, Pi.add_apply]
            have h1 := (mulH1H1_summable_and_bound hL₁ hL₂ hh
              (embedPerH L₁ L₂ h (show 1 ≤ 2 by omega) u) v₁).1 k
            have h2 := (mulH1H1_summable_and_bound hL₁ hL₂ hh
              (embedPerH L₁ L₂ h (show 1 ≤ 2 by omega) u) v₂).1 k
            simp only [modeCoeff_embedPerH] at h1 h2
            rw [← mul_add]; congr 1
            simp only [perFourierConv, modeCoeff_add, mul_add]
            exact h1.tsum_add h2
          map_smul' := fun c v ↦ by
            ext k
            simp only [PerH.ofSummable_apply, Submodule.coe_smul_of_tower, lp.coeFn_smul,
              Pi.smul_apply, Complex.real_smul, RingHom.id_apply, perFourierConv, modeCoeff_smul]
            rw [← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left]
            exact tsum_congr fun l ↦ by ring }
      map_add' := fun u₁ u₂ ↦ by
        ext v k
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, PerH.ofSummable_apply,
          Submodule.coe_add, lp.coeFn_add, Pi.add_apply]
        have h1 := (mulH1H1_summable_and_bound hL₁ hL₂ hh
          (embedPerH L₁ L₂ h (show 1 ≤ 2 by omega) u₁) v).1 k
        have h2 := (mulH1H1_summable_and_bound hL₁ hL₂ hh
          (embedPerH L₁ L₂ h (show 1 ≤ 2 by omega) u₂) v).1 k
        simp only [modeCoeff_embedPerH] at h1 h2
        rw [← mul_add]; congr 1
        simp only [perFourierConv, modeCoeff_add, add_mul]
        exact h1.tsum_add h2
      map_smul' := fun c u ↦ by
        ext v k
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, PerH.ofSummable_apply,
          Submodule.coe_smul_of_tower, lp.coeFn_smul, Pi.smul_apply, Complex.real_smul,
          RingHom.id_apply, perFourierConv, modeCoeff_smul]
        rw [← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left]
        exact tsum_congr fun l ↦ by ring }
    (4 * perSobolevConst L₁ L₂ h) fun u v ↦ by
      have hrhs : 0 ≤ 4 * perSobolevConst L₁ L₂ h * ‖u‖ * ‖v‖ := by
        have := perSobolevConst_pos hL₁ hL₂ hh; positivity
      refine le_of_sq_le_sq ?_ hrhs
      simp only [LinearMap.coe_mk, AddHom.coe_mk, norm_sq_PerH, PerH.ofSummable_apply]
      exact (mulH2H1_summable_and_bound hL₁ hL₂ hh u v).2

@[simp] theorem modeCoeff_mulH2H1 {L₁ L₂ h : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    (u v : PerH) (k : Fin 3 → ℤ) :
    modeCoeff L₁ L₂ h 1 (mulH2H1 L₁ L₂ h hL₁ hL₂ hh u v) k =
      perFourierConv (modeCoeff L₁ L₂ h 2 u) (modeCoeff L₁ L₂ h 1 v) k := by
  simp only [modeCoeff_def, mulH2H1, LinearMap.mkContinuous₂_apply, LinearMap.coe_mk, AddHom.coe_mk,
    PerH.ofSummable_apply]
  rw [← mul_assoc, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr
    (Real.sqrt_pos.mpr (sobolevWeight_pos L₁ L₂ h 1 k)).ne'), one_mul]

theorem norm_mulH2H1_le {L₁ L₂ h : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    (u v : PerH) :
    ‖mulH2H1 L₁ L₂ h hL₁ hL₂ hh u v‖ ≤ 4 * perSobolevConst L₁ L₂ h * ‖u‖ * ‖v‖ := by
  have hop : ‖mulH2H1 L₁ L₂ h hL₁ hL₂ hh‖ ≤ 4 * perSobolevConst L₁ L₂ h :=
    LinearMap.mkContinuous₂_norm_le _ (by have := perSobolevConst_pos hL₁ hL₂ hh; positivity) _
  exact ((mulH2H1 L₁ L₂ h hL₁ hL₂ hh).le_opNorm₂ u v).trans (by gcongr)

theorem embedPerH_mulH2H1 {L₁ L₂ h : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    (u v : PerH) :
    embedPerH L₁ L₂ h (Nat.zero_le 1) (mulH2H1 L₁ L₂ h hL₁ hL₂ hh u v) =
      mulH2L2 L₁ L₂ h hL₁ hL₂ hh u (embedPerH L₁ L₂ h (Nat.zero_le 1) v) := by
  ext k
  have h1 := modeCoeff_embedPerH L₁ L₂ h (Nat.zero_le 1) (mulH2H1 L₁ L₂ h hL₁ hL₂ hh u v) k
  rw [modeCoeff_zero, modeCoeff_mulH2H1] at h1
  have h2 := modeCoeff_mulH2L2 hL₁ hL₂ hh u (embedPerH L₁ L₂ h (Nat.zero_le 1) v) k
  simp only [modeCoeff_zero, perFourierConv, modeCoeff_embedPerH] at h2
  exact h1.trans h2.symm

/-- Exact modal Leibniz rule for `mulH2H1`:
$\partial_j(u v) = (\partial_j u) v + u (\partial_j v)$ in $L^2$. -/
theorem derivMode_mulH2H1 {L₁ L₂ h : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    (j : Fin 3) (u v : PerH) :
    derivMode L₁ L₂ h j (mulH2H1 L₁ L₂ h hL₁ hL₂ hh u v) =
      mulH1H1 L₁ L₂ h hL₁ hL₂ hh (derivMode L₁ L₂ h j u) v +
        mulH2L2 L₁ L₂ h hL₁ hL₂ hh u (derivMode L₁ L₂ h j v) := by
  ext k
  have h1 := modeCoeff_derivMode L₁ L₂ h j 0 (mulH2H1 L₁ L₂ h hL₁ hL₂ hh u v) k
  rw [modeCoeff_zero, modeCoeff_mulH2H1] at h1
  have h2 := freqVec_mul_fourierConv_H2H1 hL₁ hL₂ hh j u v k
  rw [modeCoeff_zero] at h2
  exact h1.trans h2

/-- Parity preservation: product of vertically even and vertically odd sequences is odd. -/
theorem mulH2L2_mem_perOdd_of_even_odd {L₁ L₂ h : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    (u : PerEvenH) (v : PerOddH) :
    (mulH2L2 L₁ L₂ h hL₁ hL₂ hh (perEvenToPerH u) (perOddToPerH v)).1 ∈ perOddHSubmodule := by
  refine ⟨(mulH2L2 L₁ L₂ h hL₁ hL₂ hh (perEvenToPerH u) (perOddToPerH v)).2, fun k ↦ ?_⟩
  have hm := modeCoeff_mulH2L2 hL₁ hL₂ hh (perEvenToPerH u) (perOddToPerH v)
  simp only [modeCoeff_zero] at hm
  rw [hm (flipZ k), hm k]
  have hfz := fourierConv_flipZ (s₁ := 1) (s₂ := -1)
    (fun l ↦ by simpa using modeCoeff_flipZ_of_even L₁ L₂ h 2 u l)
    (fun l ↦ by simpa using modeCoeff_flipZ_of_odd L₁ L₂ h 0 v l) k
  simpa using hfz

/-- Parity preservation: product of vertically odd and vertically even sequences is odd. -/
theorem mulH2L2_mem_perOdd_of_odd_even {L₁ L₂ h : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    (u : PerOddH) (v : PerEvenH) :
    (mulH2L2 L₁ L₂ h hL₁ hL₂ hh (perOddToPerH u) (perEvenToPerH v)).1 ∈ perOddHSubmodule := by
  refine ⟨(mulH2L2 L₁ L₂ h hL₁ hL₂ hh (perOddToPerH u) (perEvenToPerH v)).2, fun k ↦ ?_⟩
  have hm := modeCoeff_mulH2L2 hL₁ hL₂ hh (perOddToPerH u) (perEvenToPerH v)
  simp only [modeCoeff_zero] at hm
  rw [hm (flipZ k), hm k]
  have hfz := fourierConv_flipZ (s₁ := -1) (s₂ := 1)
    (fun l ↦ by simpa using modeCoeff_flipZ_of_odd L₁ L₂ h 2 u l)
    (fun l ↦ by simpa using modeCoeff_flipZ_of_even L₁ L₂ h 0 v l) k
  simpa using hfz

end FourierConvolution

/-! ### 3. Modal divergence-free skew-symmetry -/

section ModalSkewSymmetry

/-- Modal divergence-free skew-symmetry in $L^2$: if $u = (u_0, u_1, u_2) \in H^2$ satisfies
$\sum_{j=0}^2 i\omega_j(k) \widehat{u_j}(k) = 0$ for all $k$, then for all $v, w \in H^1$,
$\sum_j \langle u_j \partial_j v, w \rangle_{L^2}
  = -\sum_j \langle v, u_j \partial_j w \rangle_{L^2}$. -/
theorem sum_inner_mulH2L2_derivMode_skew {L₁ L₂ h : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    (u : Fin 3 → PerH)
    (hdiv : ∀ k : Fin 3 → ℤ,
      ∑ j : Fin 3, (Complex.I * (freqVec L₁ L₂ h k j : ℂ)) * modeCoeff L₁ L₂ h 2 (u j) k = 0)
    (v w : PerH) :
    ∑ j : Fin 3,
        ⟪mulH2L2 L₁ L₂ h hL₁ hL₂ hh (u j) (derivMode L₁ L₂ h j v),
          embedPerH L₁ L₂ h (Nat.zero_le 1) w⟫ =
      -∑ j : Fin 3,
        ⟪embedPerH L₁ L₂ h (Nat.zero_le 1) v,
          mulH2L2 L₁ L₂ h hL₁ hL₂ hh (u j) (derivMode L₁ L₂ h j w)⟫ := by
  have hdiv_zero : ∑ j : Fin 3, mulH1H1 L₁ L₂ h hL₁ hL₂ hh (derivMode L₁ L₂ h j (u j)) v = 0 := by
    ext k
    have hsum_coeff :
        (∑ j : Fin 3, mulH1H1 L₁ L₂ h hL₁ hL₂ hh (derivMode L₁ L₂ h j (u j)) v).1 k =
          ∑ j : Fin 3,
            (mulH1H1 L₁ L₂ h hL₁ hL₂ hh (derivMode L₁ L₂ h j (u j)) v).1 k := by
      let ev : PerH →ₗ[ℝ] ℂ :=
        { toFun := fun x ↦ x.1 k
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      exact map_sum ev (fun j : Fin 3 ↦
        mulH1H1 L₁ L₂ h hL₁ hL₂ hh (derivMode L₁ L₂ h j (u j)) v) (Finset.univ : Finset (Fin 3))
    rw [hsum_coeff]
    have hterms (j : Fin 3) :
        (mulH1H1 L₁ L₂ h hL₁ hL₂ hh (derivMode L₁ L₂ h j (u j)) v).1 k =
          ∑' l, modeCoeff L₁ L₂ h 1 (derivMode L₁ L₂ h j (u j)) l *
            modeCoeff L₁ L₂ h 1 v (k - l) := by
      simpa only [modeCoeff_zero, perFourierConv] using
        modeCoeff_mulH1H1 hL₁ hL₂ hh (derivMode L₁ L₂ h j (u j)) v k
    simp_rw [hterms]
    rw [← Summable.tsum_finsetSum fun j _ ↦
      (mulH1H1_summable_and_bound hL₁ hL₂ hh (derivMode L₁ L₂ h j (u j)) v).1 k]
    have hzero : ∀ l : Fin 3 → ℤ,
        ∑ j : Fin 3, modeCoeff L₁ L₂ h 1 (derivMode L₁ L₂ h j (u j)) l *
          modeCoeff L₁ L₂ h 1 v (k - l) = 0 := fun l ↦ by
      simp_rw [modeCoeff_derivMode, ← Finset.sum_mul, hdiv l, zero_mul]
    simp [hzero]
  have hconv_eq :
      ∑ j : Fin 3, mulH2L2 L₁ L₂ h hL₁ hL₂ hh (u j) (derivMode L₁ L₂ h j v) =
        ∑ j : Fin 3, derivMode L₁ L₂ h j (mulH2H1 L₁ L₂ h hL₁ hL₂ hh (u j) v) := by
    simp_rw [derivMode_mulH2H1 hL₁ hL₂ hh, Finset.sum_add_distrib, hdiv_zero, zero_add]
  calc ∑ j : Fin 3,
        ⟪mulH2L2 L₁ L₂ h hL₁ hL₂ hh (u j) (derivMode L₁ L₂ h j v),
          embedPerH L₁ L₂ h (Nat.zero_le 1) w⟫
    _ = ⟪∑ j : Fin 3, mulH2L2 L₁ L₂ h hL₁ hL₂ hh (u j) (derivMode L₁ L₂ h j v),
          embedPerH L₁ L₂ h (Nat.zero_le 1) w⟫ := (sum_inner _ _ _).symm
    _ = ⟪∑ j : Fin 3, derivMode L₁ L₂ h j (mulH2H1 L₁ L₂ h hL₁ hL₂ hh (u j) v),
          embedPerH L₁ L₂ h (Nat.zero_le 1) w⟫ := by rw [hconv_eq]
    _ = ∑ j : Fin 3,
          ⟪derivMode L₁ L₂ h j (mulH2H1 L₁ L₂ h hL₁ hL₂ hh (u j) v),
            embedPerH L₁ L₂ h (Nat.zero_le 1) w⟫ := sum_inner _ _ _
    _ = ∑ j : Fin 3,
          -⟪embedPerH L₁ L₂ h (Nat.zero_le 1) (mulH2H1 L₁ L₂ h hL₁ hL₂ hh (u j) v),
            derivMode L₁ L₂ h j w⟫ := by
        refine Finset.sum_congr rfl fun j _ ↦ inner_derivMode_embedPerH L₁ L₂ h j 0 _ w
    _ = -∑ j : Fin 3,
          ⟪mulH2L2 L₁ L₂ h hL₁ hL₂ hh (u j) (embedPerH L₁ L₂ h (Nat.zero_le 1) v),
            derivMode L₁ L₂ h j w⟫ := by
        rw [Finset.sum_neg_distrib]
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ by rw [embedPerH_mulH2H1 hL₁ hL₂ hh]
    _ = -∑ j : Fin 3,
          ⟪embedPerH L₁ L₂ h (Nat.zero_le 1) v,
            mulH2L2 L₁ L₂ h hL₁ hL₂ hh (u j) (derivMode L₁ L₂ h j w)⟫ := by
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ inner_mulH2L2_left hL₁ hL₂ hh (u j) _ _

/-- Vanishing of the divergence-free convection diagonal
$\sum_j \langle u_j \partial_j v, v \rangle_{L^2} = 0$. -/
theorem sum_inner_mulH2L2_derivMode_self_eq_zero {L₁ L₂ h : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    (u : Fin 3 → PerH)
    (hdiv : ∀ k : Fin 3 → ℤ,
      ∑ j : Fin 3, (Complex.I * (freqVec L₁ L₂ h k j : ℂ)) * modeCoeff L₁ L₂ h 2 (u j) k = 0)
    (v : PerH) :
    ∑ j : Fin 3,
        ⟪mulH2L2 L₁ L₂ h hL₁ hL₂ hh (u j) (derivMode L₁ L₂ h j v),
          embedPerH L₁ L₂ h (Nat.zero_le 1) v⟫ = 0 := by
  have hskew := sum_inner_mulH2L2_derivMode_skew hL₁ hL₂ hh u hdiv v v
  have hsym : ∑ j : Fin 3,
      ⟪embedPerH L₁ L₂ h (Nat.zero_le 1) v,
        mulH2L2 L₁ L₂ h hL₁ hL₂ hh (u j) (derivMode L₁ L₂ h j v)⟫ =
      ∑ j : Fin 3,
        ⟪mulH2L2 L₁ L₂ h hL₁ hL₂ hh (u j) (derivMode L₁ L₂ h j v),
          embedPerH L₁ L₂ h (Nat.zero_le 1) v⟫ :=
    Finset.sum_congr rfl fun j _ ↦ real_inner_comm _ _
  linarith

end ModalSkewSymmetry

end TauCeti.PDE
