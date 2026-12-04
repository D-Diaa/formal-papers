module

public import PaperLib.Analysis.HarmonicIdempotentConcentration.RelativeChang

import PaperLib.Analysis.BanachLocalTheory.Khintchine
import PaperLib.Analysis.Fourier.CyclicPlancherel
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.MeanInequalities

/-!
# Pointwise Almost-Periodicity of Three-Set Convolutions on Regular Bohr Sets

This module combines Croot--Sisask empirical `L^{2p}` sampling (via Rademacher symmetrization and
scalar even-moment Khintchine inequalities), Wiener `ℓ¹` Fourier algebra bounds via discrete
Plancherel and Cauchy--Schwarz, Bourgain Bohr-set regularity, and relative Chang decomposition to
prove pointwise `L^∞` almost-periodicity of normalized three-set convolutions on `ZMod q`:

1. **Normalized three-set convolution (`ZMod.threeSetConv`)**: basic bounds, translation-fiber
   averaging (`ZMod.avg_threeSetConv_le_exists_translate`), and Fourier `ℓ¹` control
   `ZMod.sum_norm_invDFTReal_threeSetConv_le`.
2. **Croot--Sisask `L^{2p}` almost-periodicity on `ZMod q`**: empirical `L^{2p}` concentration on
   dense slices of Bohr sets and fiber pigeonholing onto dense subsets `X₀ ⊆ B₂`.
3. **Regular Bohr-set `L^∞` almost-periodicity
   (`ZMod.exists_regular_bohrSet_threeSetConv_sub_le`)**: constructs a regular refined Bohr set
   `bohrSet q Γ' ρ'` with polylogarithmic rank increase and radius loss on which
   `threeSetConv B V₁ S U` varies by at most `α / 16` from its value at `0`.

## Main declarations

* `ZMod.threeSetConv`: normalized three-set convolution on `ZMod q`.
* `ZMod.avg_threeSetConv_le_exists_translate`: averaging `threeSetConv` over a finset `B'` yields a
  translate `t + B'` with large intersection against `U`.
* `ZMod.sum_norm_invDFTReal_threeSetConv_le`: Wiener `ℓ¹` Fourier norm bound
  `∑ r, ‖invDFTReal (threeSetConv B V₁ S U) r‖ ≤ √(|S| * |U|) / |B|`.
* `ZMod.exists_regular_bohrSet_threeSetConv_sub_le`: pointwise `L^∞` almost-periodicity of
  `threeSetConv` on a regular refined Bohr set `bohrSet q Γ' ρ'`.
-/

@[expose] public section

open scoped BigOperators

namespace ZMod

section ThreeSetConv

/-- Normalized three-set convolution on `ZMod q`:
`(|V₁| * |B|)⁻¹ * ∑ v₁ ∈ V₁, ∑ z ∈ S, 1_U(z - v₁ + x)`. -/
noncomputable def threeSetConv {q : ℕ} (B V₁ S U : Finset (ZMod q)) (x : ZMod q) : ℝ :=
  (V₁.card : ℝ)⁻¹ * (B.card : ℝ)⁻¹ *
    ∑ v₁ ∈ V₁, ∑ z ∈ S, if z - v₁ + x ∈ U then (1 : ℝ) else 0

@[simp]
lemma threeSetConv_apply {q : ℕ} (B V₁ S U : Finset (ZMod q)) (x : ZMod q) :
    threeSetConv B V₁ S U x =
      (V₁.card : ℝ)⁻¹ * (B.card : ℝ)⁻¹ *
        ∑ v₁ ∈ V₁, ∑ z ∈ S, if z - v₁ + x ∈ U then (1 : ℝ) else 0 := rfl

/-- Vanishing of `ZMod.threeSetConv` when the middle set `S` is empty. -/
lemma threeSetConv_empty_mid {q : ℕ} (B V₁ U : Finset (ZMod q)) (x : ZMod q) :
    threeSetConv B V₁ ∅ U x = 0 := by
  simp [threeSetConv]

/-- Vanishing of `ZMod.threeSetConv` when the right set `U` is empty. -/
lemma threeSetConv_empty_right {q : ℕ} (B V₁ S : Finset (ZMod q)) (x : ZMod q) :
    threeSetConv B V₁ S ∅ x = 0 := by
  simp [threeSetConv]

/-- Nonnegativity of `ZMod.threeSetConv`. -/
theorem threeSetConv_nonneg {q : ℕ} (B V₁ S U : Finset (ZMod q)) (x : ZMod q) :
    0 ≤ threeSetConv B V₁ S U x := by
  rw [threeSetConv_apply]
  refine mul_nonneg (mul_nonneg (by positivity) (by positivity)) ?_
  refine Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ ?_
  split_ifs <;> norm_num

/-- Trivial upper bound `threeSetConv B V₁ S U x ≤ |S| / |B|`. -/
theorem threeSetConv_le_div {q : ℕ} (B V₁ S U : Finset (ZMod q)) (x : ZMod q) :
    threeSetConv B V₁ S U x ≤ (S.card : ℝ) / (B.card : ℝ) := by
  rcases V₁.eq_empty_or_nonempty with rfl | hV₁
  · rw [threeSetConv_apply, Finset.sum_empty, mul_zero]
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hV₁pos : (0 : ℝ) < (V₁.card : ℝ) := Nat.cast_pos.mpr hV₁.card_pos
  have hsum : (∑ v₁ ∈ V₁, ∑ z ∈ S, if z - v₁ + x ∈ U then (1 : ℝ) else 0) ≤
      (V₁.card : ℝ) * (S.card : ℝ) := by
    calc (∑ v₁ ∈ V₁, ∑ z ∈ S, if z - v₁ + x ∈ U then (1 : ℝ) else 0)
        ≤ ∑ _v₁ ∈ V₁, ∑ _z ∈ S, (1 : ℝ) :=
          Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> norm_num
      _ = (V₁.card : ℝ) * (S.card : ℝ) := by simp
  rw [threeSetConv_apply]
  calc (V₁.card : ℝ)⁻¹ * (B.card : ℝ)⁻¹ *
          (∑ v₁ ∈ V₁, ∑ z ∈ S, if z - v₁ + x ∈ U then (1 : ℝ) else 0)
      ≤ (V₁.card : ℝ)⁻¹ * (B.card : ℝ)⁻¹ * ((V₁.card : ℝ) * (S.card : ℝ)) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = (S.card : ℝ) / (B.card : ℝ) := by rw [div_eq_mul_inv]; field_simp [hV₁pos.ne']

/-- Dual summation identity expressing `threeSetConv B V₁ S U x` as a sum over `u ∈ U` of the
slice average `|V₁|⁻¹ ∑ v₁ ∈ V₁, 1_S(u - x + v₁)`. -/
private lemma threeSetConv_eq_sum_U {q : ℕ}
    (B V₁ S U : Finset (ZMod q)) (x : ZMod q) :
    threeSetConv B V₁ S U x =
      (B.card : ℝ)⁻¹ *
        ∑ u ∈ U, ((V₁.card : ℝ)⁻¹ * ∑ v₁ ∈ V₁, if u - x + v₁ ∈ S then (1 : ℝ) else 0) := by
  have hinner : ∀ v₁ : ZMod q,
      (∑ z ∈ S, if z - v₁ + x ∈ U then (1 : ℝ) else 0) =
        ∑ u ∈ U, if u - x + v₁ ∈ S then (1 : ℝ) else 0 := fun v₁ ↦ by
    simp only [Finset.sum_boole]
    congr 1
    refine Finset.card_bij' (fun z _ ↦ z - v₁ + x) (fun u _ ↦ u - x + v₁) ?_ ?_
      (fun _ _ ↦ by ring) (fun _ _ ↦ by ring)
    · intro z hz; rw [Finset.mem_filter] at hz ⊢; exact ⟨hz.2, by ring_nf; exact hz.1⟩
    · intro u hu; rw [Finset.mem_filter] at hu ⊢; exact ⟨hu.2, by ring_nf; exact hu.1⟩
  rw [threeSetConv_apply]
  simp_rw [hinner]
  rw [Finset.sum_comm, mul_comm (V₁.card : ℝ)⁻¹ (B.card : ℝ)⁻¹, mul_assoc, Finset.mul_sum]

/-- Averaging `threeSetConv B V₁ S U` over a finset `B'` yields a translate `t + B'`
meeting `U` with relative density bounded below in terms of the `B'`-average. -/
theorem avg_threeSetConv_le_exists_translate {q : ℕ}
    {B V₁ S U B' : Finset (ZMod q)} (hV₁ : V₁.Nonempty) (hS : S.Nonempty) :
    ∃ t : ZMod q,
      (B'.card : ℝ)⁻¹ * (∑ x ∈ B', threeSetConv B V₁ S U x) ≤
        ((S.card : ℝ) / (B.card : ℝ)) *
          (((U ∩ B'.image (t + ·)).card : ℝ) / (B'.card : ℝ)) := by
  classical
  have hV₁pos : (0 : ℝ) < (V₁.card : ℝ) := Nat.cast_pos.mpr hV₁.card_pos
  let dens : ZMod q → ℝ := fun t ↦ ((U ∩ B'.image (t + ·)).card : ℝ) / (B'.card : ℝ)
  obtain ⟨p₀, _, hp₀_max⟩ :=
    Finset.exists_max_image (V₁ ×ˢ S) (fun p : ZMod q × ZMod q ↦ dens (p.2 - p.1))
      (hV₁.product hS)
  refine ⟨p₀.2 - p₀.1, ?_⟩
  have hfiber : ∀ t : ZMod q,
      (B'.card : ℝ)⁻¹ * (∑ x ∈ B', if t + x ∈ U then (1 : ℝ) else 0) = dens t := fun t ↦ by
    have hsum : (∑ x ∈ B', if t + x ∈ U then (1 : ℝ) else 0) =
        ((B'.filter fun x ↦ t + x ∈ U).card : ℝ) := by simp [Finset.sum_boole]
    have hcard : (B'.filter fun x ↦ t + x ∈ U).card = (U ∩ B'.image (t + ·)).card := by
      have himg : (B'.filter fun x ↦ t + x ∈ U).image (t + ·) = U ∩ B'.image (t + ·) := by
        ext y
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_inter]
        exact ⟨fun ⟨x, ⟨hxB', hxU⟩, hy⟩ ↦ ⟨hy ▸ hxU, ⟨x, hxB', hy⟩⟩,
          fun ⟨hyU, ⟨x, hxB', hy⟩⟩ ↦ ⟨x, ⟨hxB', hy.symm ▸ hyU⟩, hy⟩⟩
      rw [← himg, Finset.card_image_of_injective _ (add_right_injective t)]
    rw [hsum, hcard]; dsimp only [dens]; ring
  have hswap : (B'.card : ℝ)⁻¹ * (∑ x ∈ B', threeSetConv B V₁ S U x) =
      (V₁.card : ℝ)⁻¹ * (B.card : ℝ)⁻¹ * ∑ v₁ ∈ V₁, ∑ z ∈ S, dens (z - v₁) := by
    simp_rw [threeSetConv_apply, ← Finset.mul_sum]
    rw [← mul_assoc, mul_comm (B'.card : ℝ)⁻¹ ((V₁.card : ℝ)⁻¹ * (B.card : ℝ)⁻¹), mul_assoc]
    congr 1
    rw [Finset.sum_comm]; simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v₁ _ ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun z _ ↦ by rw [← Finset.mul_sum, hfiber (z - v₁)]
  rw [hswap]
  have hsum_le : (∑ v₁ ∈ V₁, ∑ z ∈ S, dens (z - v₁)) ≤
      (V₁.card : ℝ) * (S.card : ℝ) * dens (p₀.2 - p₀.1) := by
    calc (∑ v₁ ∈ V₁, ∑ z ∈ S, dens (z - v₁))
        ≤ ∑ _v₁ ∈ V₁, ∑ _z ∈ S, dens (p₀.2 - p₀.1) :=
          Finset.sum_le_sum fun v₁ hv₁ ↦ Finset.sum_le_sum fun z hz ↦
            hp₀_max (v₁, z) (Finset.mem_product.mpr ⟨hv₁, hz⟩)
      _ = (V₁.card : ℝ) * (S.card : ℝ) * dens (p₀.2 - p₀.1) := by
          simp only [Finset.sum_const, nsmul_eq_mul]; ring
  calc (V₁.card : ℝ)⁻¹ * (B.card : ℝ)⁻¹ * ∑ v₁ ∈ V₁, ∑ z ∈ S, dens (z - v₁)
      ≤ (V₁.card : ℝ)⁻¹ * (B.card : ℝ)⁻¹ *
          ((V₁.card : ℝ) * (S.card : ℝ) * dens (p₀.2 - p₀.1)) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = ((S.card : ℝ) / (B.card : ℝ)) * dens (p₀.2 - p₀.1) := by
        rw [div_eq_mul_inv]; field_simp [hV₁pos.ne']

/-- **Wiener `ℓ¹` Fourier norm bound for `ZMod.threeSetConv`**: for all finite subsets
`B, V₁, S, U ⊆ ZMod q`,
`∑ r : ZMod q, ‖invDFTReal (threeSetConv B V₁ S U) r‖ ≤ √(|S| * |U|) / |B|`. -/
theorem sum_norm_invDFTReal_threeSetConv_le {q : ℕ} [NeZero q]
    (B V₁ S U : Finset (ZMod q)) :
    (∑ r : ZMod q, ‖invDFTReal (threeSetConv B V₁ S U) r‖) ≤
      Real.sqrt ((S.card : ℝ) * (U.card : ℝ)) / (B.card : ℝ) := by
  classical
  rcases V₁.eq_empty_or_nonempty with rfl | hV₁
  · have hzero : invDFTReal (threeSetConv B ∅ S U) = 0 := by
      ext r; rw [invDFTReal_apply]; simp [threeSetConv]
    rw [hzero]; simp only [Pi.zero_apply, norm_zero, Finset.sum_const_zero]
    exact div_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg _)
  rcases B.eq_empty_or_nonempty with rfl | hB
  · have hzero : invDFTReal (threeSetConv ∅ V₁ S U) = 0 := by
      ext r; rw [invDFTReal_apply]; simp [threeSetConv]
    rw [hzero]; simp
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  have hV₁pos : (0 : ℝ) < (V₁.card : ℝ) := Nat.cast_pos.mpr hV₁.card_pos
  let indC : Finset (ZMod q) → ZMod q → ℂ := fun A j ↦ if j ∈ A then 1 else 0
  have hdft_eq : ∀ (A : Finset (ZMod q)) (k : ZMod q),
      ZMod.dft (indC A) k = ∑ j ∈ A, ZMod.stdAddChar (-(j * k)) := fun A k ↦ by
    rw [ZMod.dft_apply]
    simp only [indC, smul_eq_mul, mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
    congr 1; ext j; simp
  have hcoeff : ∀ r : ZMod q,
      invDFTReal (threeSetConv B V₁ S U) r =
        (q : ℂ)⁻¹ * (V₁.card : ℂ)⁻¹ * (B.card : ℂ)⁻¹ *
          (∑ v₁ ∈ V₁, ZMod.stdAddChar (v₁ * r)) *
          ZMod.dft (indC S) r * ZMod.dft (indC U) (-r) := fun r ↦ by
    have hinner : ∀ v₁ : ZMod q,
        (∑ x : ZMod q, ∑ z ∈ S,
          ((if z - v₁ + x ∈ U then (1 : ℝ) else 0 : ℝ) : ℂ) * ZMod.stdAddChar (x * r)) =
        ZMod.stdAddChar (v₁ * r) * ZMod.dft (indC S) r * ZMod.dft (indC U) (-r) := fun v₁ ↦ by
      rw [Finset.sum_comm]
      have hz_eq : ∀ z : ZMod q,
          (∑ x : ZMod q,
            ((if z - v₁ + x ∈ U then (1 : ℝ) else 0 : ℝ) : ℂ) * ZMod.stdAddChar (x * r)) =
          ZMod.stdAddChar (v₁ * r) * ZMod.stdAddChar (-(z * r)) *
            ZMod.dft (indC U) (-r) := fun z ↦ by
        rw [Fintype.sum_equiv (Equiv.addLeft (z - v₁))
          (fun x ↦ ((if z - v₁ + x ∈ U then (1 : ℝ) else 0 : ℝ) : ℂ) * ZMod.stdAddChar (x * r))
          (fun u ↦ (indC U u) * ZMod.stdAddChar ((u + v₁ - z) * r))
          (fun x ↦ by
            change ((if z - v₁ + x ∈ U then (1 : ℝ) else 0 : ℝ) : ℂ) * ZMod.stdAddChar (x * r) =
              (if z - v₁ + x ∈ U then (1 : ℂ) else 0) *
                ZMod.stdAddChar (((z - v₁ + x) + v₁ - z) * r)
            have hx : (z - v₁ + x) + v₁ - z = x := by ring
            rw [hx]; split_ifs <;> simp)]
        rw [hdft_eq U (-r)]
        have hsum_u :
            (∑ u : ZMod q, indC U u * ZMod.stdAddChar ((u + v₁ - z) * r)) =
            ∑ u ∈ U, ZMod.stdAddChar ((u + v₁ - z) * r) := by
          simp only [indC, ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
          congr 1; ext u; simp
        rw [hsum_u, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        have harg : (u + v₁ - z) * r = (v₁ * r + -(z * r)) + -(u * (-r)) := by ring
        rw [harg, ZMod.stdAddChar.map_add_eq_mul, ZMod.stdAddChar.map_add_eq_mul]
      simp_rw [hz_eq]
      rw [hdft_eq S r, Finset.mul_sum, Finset.sum_mul]
    have hsum_x :
        (∑ x : ZMod q, (threeSetConv B V₁ S U x : ℂ) * ZMod.stdAddChar (x * r)) =
          (V₁.card : ℂ)⁻¹ * ((B.card : ℂ)⁻¹ *
            ((∑ v₁ ∈ V₁, ZMod.stdAddChar (v₁ * r)) *
              (ZMod.dft (indC S) r * ZMod.dft (indC U) (-r)))) := by
      simp_rw [threeSetConv_apply, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast,
        Complex.ofReal_sum, mul_assoc, ← Finset.mul_sum]
      congr 2
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      simp_rw [hinner, mul_assoc]
    rw [invDFTReal_apply, hsum_x]
    ring
  have hpt : ∀ r : ZMod q,
      ‖invDFTReal (threeSetConv B V₁ S U) r‖ ≤
        (q : ℝ)⁻¹ * (B.card : ℝ)⁻¹ *
          (‖ZMod.dft (indC S) r‖ * ‖ZMod.dft (indC U) (-r)‖) := fun r ↦ by
    rw [hcoeff r, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul,
      norm_inv, norm_inv, norm_inv,
      Complex.norm_natCast, Complex.norm_natCast, Complex.norm_natCast]
    have hv₁_le : ‖∑ v₁ ∈ V₁, ZMod.stdAddChar (v₁ * r)‖ ≤ (V₁.card : ℝ) :=
      (norm_sum_le _ _).trans_eq (by simp [ZMod.stdAddChar_apply])
    calc (q : ℝ)⁻¹ * (V₁.card : ℝ)⁻¹ * (B.card : ℝ)⁻¹ *
            ‖∑ v₁ ∈ V₁, ZMod.stdAddChar (v₁ * r)‖ *
            ‖ZMod.dft (indC S) r‖ * ‖ZMod.dft (indC U) (-r)‖
        ≤ (q : ℝ)⁻¹ * (V₁.card : ℝ)⁻¹ * (B.card : ℝ)⁻¹ *
            (V₁.card : ℝ) * ‖ZMod.dft (indC S) r‖ * ‖ZMod.dft (indC U) (-r)‖ := by gcongr
      _ = (q : ℝ)⁻¹ * (B.card : ℝ)⁻¹ *
            (‖ZMod.dft (indC S) r‖ * ‖ZMod.dft (indC U) (-r)‖) := by field_simp [hV₁pos.ne']
  have hplanch : ∀ A : Finset (ZMod q),
      (∑ r : ZMod q, ‖ZMod.dft (indC A) r‖ ^ 2) = (q : ℝ) * (A.card : ℝ) := fun A ↦ by
    rw [ZMod.sum_norm_dft_sq_eq]; congr 1
    have hsq : ∀ j : ZMod q, ‖indC A j‖ ^ 2 = if j ∈ A then (1 : ℝ) else 0 := fun j ↦ by
      dsimp only [indC]; split_ifs <;> simp
    simp_rw [hsq]; simp
  have hplanch_neg :
      (∑ r : ZMod q, ‖ZMod.dft (indC U) (-r)‖ ^ 2) = (q : ℝ) * (U.card : ℝ) := by
    rw [Fintype.sum_equiv (Equiv.neg (ZMod q)) (fun r ↦ ‖ZMod.dft (indC U) (-r)‖ ^ 2)
      (fun r ↦ ‖ZMod.dft (indC U) r‖ ^ 2) (fun _ ↦ rfl)]
    exact hplanch U
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
    (fun r : ZMod q ↦ ‖ZMod.dft (indC S) r‖) (fun r : ZMod q ↦ ‖ZMod.dft (indC U) (-r)‖)
  rw [hplanch S, hplanch_neg] at hcs
  have hsqrt : Real.sqrt ((q : ℝ) * (S.card : ℝ)) * Real.sqrt ((q : ℝ) * (U.card : ℝ)) =
      (q : ℝ) * Real.sqrt ((S.card : ℝ) * (U.card : ℝ)) := by
    rw [Real.sqrt_mul hqpos.le, Real.sqrt_mul hqpos.le,
      show Real.sqrt (q : ℝ) * Real.sqrt (S.card : ℝ) *
        (Real.sqrt (q : ℝ) * Real.sqrt (U.card : ℝ)) =
        (Real.sqrt (q : ℝ) * Real.sqrt (q : ℝ)) *
          (Real.sqrt (S.card : ℝ) * Real.sqrt (U.card : ℝ)) by ring,
      Real.mul_self_sqrt hqpos.le, ← Real.sqrt_mul (Nat.cast_nonneg _)]
  rw [hsqrt] at hcs
  calc (∑ r : ZMod q, ‖invDFTReal (threeSetConv B V₁ S U) r‖)
      ≤ ∑ r : ZMod q, (q : ℝ)⁻¹ * (B.card : ℝ)⁻¹ *
          (‖ZMod.dft (indC S) r‖ * ‖ZMod.dft (indC U) (-r)‖) := Finset.sum_le_sum fun r _ ↦ hpt r
    _ = (q : ℝ)⁻¹ * (B.card : ℝ)⁻¹ *
          ∑ r : ZMod q, ‖ZMod.dft (indC S) r‖ * ‖ZMod.dft (indC U) (-r)‖ := by rw [← Finset.mul_sum]
    _ ≤ (q : ℝ)⁻¹ * (B.card : ℝ)⁻¹ * ((q : ℝ) * Real.sqrt ((S.card : ℝ) * (U.card : ℝ))) :=
        mul_le_mul_of_nonneg_left hcs (by positivity)
    _ = Real.sqrt ((S.card : ℝ) * (U.card : ℝ)) / (B.card : ℝ) := by
        rw [div_eq_mul_inv]; field_simp [hqpos.ne']

end ThreeSetConv

section CrootSisaskSampling

private lemma oddDoubleFactorial_le_two_mul_pow (p : ℕ) :
    TauCeti.oddDoubleFactorial p ≤ (2 * (p : ℝ)) ^ p := by
  induction p with
  | zero => simp [TauCeti.oddDoubleFactorial_zero]
  | succ k ih =>
    rw [TauCeti.oddDoubleFactorial_succ]
    have h2 : (2 * (k : ℝ)) ^ k ≤ (2 * ((k + 1 : ℕ) : ℝ)) ^ k :=
      pow_le_pow_left₀ (by positivity) (by push_cast; linarith) k
    calc TauCeti.oddDoubleFactorial k * (2 * (k : ℝ) + 1)
        ≤ (2 * (k : ℝ)) ^ k * (2 * ((k + 1 : ℕ) : ℝ)) :=
          mul_le_mul ih (by push_cast; linarith) (by positivity) (by positivity)
      _ ≤ (2 * ((k + 1 : ℕ) : ℝ)) ^ k * (2 * ((k + 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = (2 * ((k + 1 : ℕ) : ℝ)) ^ (k + 1) := (pow_succ _ k).symm

private lemma expect_pi_apply {α : Type*} [Fintype α] [Nonempty α]
    {d : ℕ} (i : Fin d) (g : α → ℝ) :
    (𝔼 a : Fin d → α, g (a i)) = 𝔼 s : α, g s := by
  classical
  let e : (Fin d → α) ≃ α × ({ j : Fin d // j ≠ i } → α) :=
    Equiv.piSplitAt i (fun _ : Fin d ↦ α)
  rw [Fintype.expect_equiv e (fun a ↦ g (a i)) (fun p ↦ g p.1) (fun _ ↦ rfl),
    ← Finset.univ_product_univ, Finset.expect_product]
  exact Finset.expect_congr rfl fun s _ ↦ by simp

private lemma rademacher_symmetrization_pow_two_mul {α : Type*} [Fintype α] [Nonempty α]
    {d p : ℕ} (hp : 1 ≤ p) (g : α → ℝ) :
    (𝔼 a : Fin d → α, |∑ i : Fin d, (g (a i) - 𝔼 s : α, g s)| ^ (2 * p)) ≤
      𝔼 a : Fin d → α, 𝔼 a' : Fin d → α,
        𝔼 ε : Fin d → ℤˣ, |∑ i : Fin d, ε i • (g (a i) - g (a' i))| ^ (2 * p) := by
  classical
  have h2p_ge1 : (1 : ℝ) ≤ (2 * p : ℕ) := by exact_mod_cast (by omega : 1 ≤ 2 * p)
  have hcard_pos : (0 : ℝ) < (Fintype.card (Fin d → α) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hjensen : ∀ a : Fin d → α,
      |∑ i : Fin d, (g (a i) - 𝔼 s : α, g s)| ^ (2 * p) ≤
        𝔼 a' : Fin d → α, |∑ i : Fin d, (g (a i) - g (a' i))| ^ (2 * p) := by
    intro a
    have hmean : ∑ i : Fin d, (g (a i) - 𝔼 s : α, g s) =
        𝔼 a' : Fin d → α, ∑ i : Fin d, (g (a i) - g (a' i)) := by
      rw [Finset.expect_sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [Finset.expect_sub_distrib, Finset.expect_const Finset.univ_nonempty,
          expect_pi_apply i g]
    rw [hmean, Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card,
      abs_div, abs_of_pos hcard_pos, div_pow, div_le_div_iff₀ (pow_pos hcard_pos _) hcard_pos]
    have hrpow := Real.rpow_sum_le_const_mul_sum_rpow (s := (Finset.univ : Finset (Fin d → α)))
      (f := fun a' ↦ ∑ i : Fin d, (g (a i) - g (a' i))) h2p_ge1
    simp only [Real.rpow_natCast, Finset.card_univ] at hrpow
    have hexp : ((2 * p : ℕ) : ℝ) - 1 = ((2 * p - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [hexp, Real.rpow_natCast] at hrpow
    have hps : (Fintype.card (Fin d → α) : ℝ) ^ (2 * p - 1) * (Fintype.card (Fin d → α) : ℝ) =
        (Fintype.card (Fin d → α) : ℝ) ^ (2 * p) := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    calc |∑ a' : Fin d → α, ∑ i : Fin d, (g (a i) - g (a' i))| ^ (2 * p) *
            (Fintype.card (Fin d → α) : ℝ)
        ≤ (∑ a' : Fin d → α, |∑ i : Fin d, (g (a i) - g (a' i))|) ^ (2 * p) *
            (Fintype.card (Fin d → α) : ℝ) :=
          mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (abs_nonneg _) (Finset.abs_sum_le_sum_abs _ _) _) hcard_pos.le
      _ ≤ ((Fintype.card (Fin d → α) : ℝ) ^ (2 * p - 1) *
            ∑ a' : Fin d → α, |∑ i : Fin d, (g (a i) - g (a' i))| ^ (2 * p)) *
            (Fintype.card (Fin d → α) : ℝ) := mul_le_mul_of_nonneg_right hrpow hcard_pos.le
      _ = (∑ a' : Fin d → α, |∑ i : Fin d, (g (a i) - g (a' i))| ^ (2 * p)) *
            (Fintype.card (Fin d → α) : ℝ) ^ (2 * p) := by rw [← hps]; ring
  have hsign : ∀ ε : Fin d → ℤˣ,
      (𝔼 a : Fin d → α, 𝔼 a' : Fin d → α, |∑ i : Fin d, (g (a i) - g (a' i))| ^ (2 * p)) =
        𝔼 a : Fin d → α, 𝔼 a' : Fin d → α,
          |∑ i : Fin d, ε i • (g (a i) - g (a' i))| ^ (2 * p) := fun ε ↦ by
    let sw : (Fin d → α) × (Fin d → α) → (Fin d → α) × (Fin d → α) := fun q ↦
      (fun i ↦ if ε i = 1 then q.1 i else q.2 i, fun i ↦ if ε i = 1 then q.2 i else q.1 i)
    have hsw : Function.Involutive sw := fun q ↦ by
      ext i <;> simp only [sw] <;> split_ifs <;> rfl
    have hp_eq : ∀ Φ : (Fin d → α) × (Fin d → α) → ℝ,
        (𝔼 a, 𝔼 a', Φ (a, a')) = 𝔼 q, Φ q := fun _ ↦ by
      rw [← Finset.expect_product, Finset.univ_product_univ]
    rw [hp_eq (fun q ↦ |∑ i, (g (q.1 i) - g (q.2 i))| ^ (2 * p)),
      hp_eq (fun q ↦ |∑ i, ε i • (g (q.1 i) - g (q.2 i))| ^ (2 * p))]
    refine Fintype.expect_equiv hsw.toPerm _ _ fun q ↦ ?_
    congr 2
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases Int.units_eq_one_or (ε i) with h1 | hm1
    · simp [Function.Involutive.toPerm, sw, h1]
    · simp [Function.Involutive.toPerm, sw, hm1]
  calc (𝔼 a : Fin d → α, |∑ i : Fin d, (g (a i) - 𝔼 s : α, g s)| ^ (2 * p))
      ≤ 𝔼 a : Fin d → α, 𝔼 a' : Fin d → α, |∑ i : Fin d, (g (a i) - g (a' i))| ^ (2 * p) :=
        Finset.expect_le_expect fun a _ ↦ hjensen a
    _ = 𝔼 _ε : Fin d → ℤˣ,
          𝔼 a : Fin d → α, 𝔼 a' : Fin d → α, |∑ i : Fin d, (g (a i) - g (a' i))| ^ (2 * p) :=
        (Finset.expect_const Finset.univ_nonempty _).symm
    _ = 𝔼 ε : Fin d → ℤˣ, 𝔼 a : Fin d → α, 𝔼 a' : Fin d → α,
          |∑ i : Fin d, ε i • (g (a i) - g (a' i))| ^ (2 * p) :=
        Finset.expect_congr rfl fun ε _ ↦ hsign ε
    _ = 𝔼 a : Fin d → α, 𝔼 a' : Fin d → α, 𝔼 ε : Fin d → ℤˣ,
          |∑ i : Fin d, ε i • (g (a i) - g (a' i))| ^ (2 * p) := by
        rw [Finset.expect_comm]
        exact Finset.expect_congr rfl fun _ _ ↦ by rw [Finset.expect_comm]

private lemma expect_indicator_empirical_sub_avg_le {α : Type*} [Fintype α] [Nonempty α]
    {d p : ℕ} (hd : 1 ≤ d) (hp : 1 ≤ p) (g : α → ℝ) (hg01 : ∀ s, g s = 0 ∨ g s = 1) :
    (𝔼 a : Fin d → α, |(1 / (d : ℝ)) * ∑ i : Fin d, g (a i) - 𝔼 s : α, g s| ^ (2 * p)) ≤
      2 * ((2 * (p : ℝ)) / (d : ℝ)) ^ p * (𝔼 s : α, g s) := by
  classical
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hrew : ∀ a : Fin d → α,
      |(1 / (d : ℝ)) * ∑ i : Fin d, g (a i) - 𝔼 s : α, g s| ^ (2 * p) =
        (1 / (d : ℝ)) ^ (2 * p) * |∑ i : Fin d, (g (a i) - 𝔼 s : α, g s)| ^ (2 * p) := fun a ↦ by
    have hsub : (1 / (d : ℝ)) * ∑ i : Fin d, g (a i) - 𝔼 s : α, g s =
        (1 / (d : ℝ)) * ∑ i : Fin d, (g (a i) - 𝔼 s : α, g s) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_sub]
      field_simp [hd_pos.ne']
    rw [hsub, abs_mul, abs_of_pos (one_div_pos.mpr hd_pos), mul_pow]
  simp_rw [hrew, ← Finset.mul_expect]
  have hkhin : ∀ a a' : Fin d → α,
      (𝔼 ε : Fin d → ℤˣ, |∑ i : Fin d, ε i • (g (a i) - g (a' i))| ^ (2 * p)) ≤
        TauCeti.oddDoubleFactorial p * (d : ℝ) ^ (p - 1) * ∑ i : Fin d, (g (a i) + g (a' i)) := by
    intro a a'
    have hk := TauCeti.expect_abs_sum_units_smul_pow_two_mul_le p (fun i ↦ g (a i) - g (a' i))
    have hnorm2 : ‖WithLp.toLp 2 (fun i : Fin d ↦ g (a i) - g (a' i))‖ ^ (2 * p) =
        (∑ i : Fin d, (g (a i) - g (a' i)) ^ 2) ^ p := by
      rw [pow_mul]
      simpa [Real.norm_eq_abs, sq_abs] using congrArg (· ^ p)
        (PiLp.norm_sq_eq_of_L2 (fun _ : Fin d ↦ ℝ)
          (WithLp.toLp 2 (fun i : Fin d ↦ g (a i) - g (a' i))))
    rw [hnorm2] at hk
    have hpm := Real.rpow_sum_le_const_mul_sum_rpow (s := (Finset.univ : Finset (Fin d)))
      (f := fun i ↦ (g (a i) - g (a' i)) ^ 2) (by exact_mod_cast hp : (1 : ℝ) ≤ (p : ℕ))
    simp only [Real.rpow_natCast, Finset.card_univ, Fintype.card_fin] at hpm
    rw [show ((p : ℕ) : ℝ) - 1 = ((p - 1 : ℕ) : ℝ) from by rw [Nat.cast_sub hp]; push_cast; ring,
      Real.rpow_natCast] at hpm
    have habs : ∀ i : Fin d, |(g (a i) - g (a' i)) ^ 2| = (g (a i) - g (a' i)) ^ 2 := fun _ ↦
      abs_of_nonneg (sq_nonneg _)
    simp_rw [habs] at hpm
    have hterm : ∀ i : Fin d, ((g (a i) - g (a' i)) ^ 2) ^ p ≤ g (a i) + g (a' i) := fun i ↦ by
      rcases hg01 (a i) with h1 | h1 <;> rcases hg01 (a' i) with h2 | h2 <;>
        simp [h1, h2, zero_pow (by omega : p ≠ 0)]
    calc _ ≤ TauCeti.oddDoubleFactorial p * (∑ i : Fin d, (g (a i) - g (a' i)) ^ 2) ^ p := hk
      _ ≤ TauCeti.oddDoubleFactorial p *
            ((d : ℝ) ^ (p - 1) * ∑ i : Fin d, ((g (a i) - g (a' i)) ^ 2) ^ p) :=
          mul_le_mul_of_nonneg_left hpm (TauCeti.oddDoubleFactorial_pos p).le
      _ ≤ TauCeti.oddDoubleFactorial p *
            ((d : ℝ) ^ (p - 1) * ∑ i : Fin d, (g (a i) + g (a' i))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hterm i) (by positivity))
            (TauCeti.oddDoubleFactorial_pos p).le
      _ = TauCeti.oddDoubleFactorial p * (d : ℝ) ^ (p - 1) *
            ∑ i : Fin d, (g (a i) + g (a' i)) := by ring
  have hsum_exp :
      (𝔼 a : Fin d → α, 𝔼 a' : Fin d → α, ∑ i : Fin d, (g (a i) + g (a' i))) =
        2 * (d : ℝ) * (𝔼 s : α, g s) := by
    simp_rw [Finset.expect_sum_comm, Finset.expect_add_distrib,
      Finset.expect_const Finset.univ_nonempty, expect_pi_apply,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hbound :
      (𝔼 a : Fin d → α, 𝔼 a' : Fin d → α,
          𝔼 ε : Fin d → ℤˣ, |∑ i : Fin d, ε i • (g (a i) - g (a' i))| ^ (2 * p)) ≤
        TauCeti.oddDoubleFactorial p * (d : ℝ) ^ (p - 1) * (2 * (d : ℝ) * 𝔼 s : α, g s) := by
    refine (Finset.expect_le_expect fun a _ ↦
      Finset.expect_le_expect fun a' _ ↦ hkhin a a').trans_eq ?_
    simp_rw [← Finset.mul_expect]; rw [hsum_exp]
  have hg_nn : 0 ≤ 𝔼 s : α, g s := Finset.expect_nonneg fun s _ ↦ by
    rcases hg01 s with h | h <;> simp [h]
  have hd_pow : (d : ℝ) ^ (p - 1) * (d : ℝ) = (d : ℝ) ^ p := by
    rw [← pow_succ, Nat.sub_add_cancel hp]
  have hcancel : (1 / (d : ℝ)) ^ (2 * p) * (d : ℝ) ^ p = (1 / (d : ℝ)) ^ p := by
    rw [two_mul, pow_add, mul_assoc, one_div, inv_pow,
      inv_mul_cancel₀ (pow_ne_zero p hd_pos.ne'), mul_one]
  calc (1 / (d : ℝ)) ^ (2 * p) *
          𝔼 a : Fin d → α, |∑ i : Fin d, (g (a i) - 𝔼 s : α, g s)| ^ (2 * p)
      ≤ (1 / (d : ℝ)) ^ (2 * p) *
          (TauCeti.oddDoubleFactorial p * (d : ℝ) ^ (p - 1) * (2 * (d : ℝ) * 𝔼 s : α, g s)) :=
        mul_le_mul_of_nonneg_left ((rademacher_symmetrization_pow_two_mul hp g).trans hbound)
          (by positivity)
    _ = 2 * (TauCeti.oddDoubleFactorial p * (1 / (d : ℝ)) ^ p) * (𝔼 s : α, g s) := by
        have h1 : (1 / (d : ℝ)) ^ (2 * p) * ((d : ℝ) ^ (p - 1) * (d : ℝ)) = (1 / (d : ℝ)) ^ p := by
          rw [hd_pow, hcancel]
        calc _ = 2 * TauCeti.oddDoubleFactorial p *
              ((1 / (d : ℝ)) ^ (2 * p) * ((d : ℝ) ^ (p - 1) * (d : ℝ))) * (𝔼 s : α, g s) := by ring
          _ = _ := by rw [h1]; ring
    _ ≤ 2 * ((2 * (p : ℝ)) ^ p * (1 / (d : ℝ)) ^ p) * (𝔼 s : α, g s) := by
        gcongr; exact oddDoubleFactorial_le_two_mul_pow p
    _ = 2 * ((2 * (p : ℝ)) / (d : ℝ)) ^ p * (𝔼 s : α, g s) := by rw [← mul_pow, mul_one_div]

private lemma crootSisask_good_tuples {G α : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    [Fintype α] [Nonempty α] {S : Finset G} (hS_ne : S.Nonempty) (ι : α → G)
    {p K d : ℕ} (hp1 : 1 ≤ p) (hK : 1 ≤ K) (hd : d = 512 * p * K ^ 2) :
    let indS : G → ℝ := fun z ↦ if z ∈ S then 1 else 0
    let μ : G → ℝ := fun y ↦ 𝔼 s : α, indS (y + ι s)
    let emp : (Fin d → α) → G → ℝ :=
      fun a y ↦ (1 / (d : ℝ)) * ∑ i : Fin d, indS (y + ι (a i))
    ∃ Ω : Finset (Fin d → α),
      ((Fintype.card α : ℝ) ^ d) / 2 ≤ (Ω.card : ℝ) ∧
      ∀ a ∈ Ω, (∑ y : G, |emp a y - μ y| ^ (2 * p : ℝ)) ^ (1 / (2 * p : ℝ)) ≤
        (1 / (8 * (K : ℝ))) * (S.card : ℝ) ^ (1 / (2 * p : ℝ)) := by
  intro indS μ emp
  have hd1 : 1 ≤ d := by have : 1 ≤ K ^ 2 := one_le_pow₀ hK; rw [hd]; nlinarith
  have hS_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS_ne.card_pos
  have hsum_μ : ∑ y : G, μ y = (S.card : ℝ) := by
    dsimp [μ]; rw [← Finset.expect_sum_comm]
    have hinner : ∀ s : α, ∑ y : G, indS (y + ι s) = (S.card : ℝ) := fun s ↦ by
      rw [Fintype.sum_equiv (Equiv.addRight (ι s)) (fun y ↦ indS (y + ι s)) indS fun _ ↦ rfl]
      simp only [indS, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
    exact (Finset.expect_congr rfl fun s _ ↦ hinner s).trans
      (Finset.expect_const Finset.univ_nonempty _)
  let R : ℝ := ((2 * (p : ℝ)) / (d : ℝ)) ^ p * (S.card : ℝ)
  have hR_pos : 0 < R := by dsimp [R]; positivity
  have hE_tot : (𝔼 a : Fin d → α, ∑ y : G, |emp a y - μ y| ^ (2 * p)) ≤ 2 * R := by
    rw [Finset.expect_sum_comm]
    calc ∑ y : G, 𝔼 a : Fin d → α, |emp a y - μ y| ^ (2 * p)
        ≤ ∑ y : G, 2 * ((2 * (p : ℝ)) / (d : ℝ)) ^ p * μ y := Finset.sum_le_sum fun y _ ↦
          expect_indicator_empirical_sub_avg_le hd1 hp1 (fun s : α ↦ indS (y + ι s))
            (fun _ ↦ by dsimp [indS]; split_ifs <;> simp)
      _ = 2 * R := by rw [← Finset.mul_sum, hsum_μ]; dsimp [R]; ring
  classical
  let Ω : Finset (Fin d → α) :=
    Finset.univ.filter (fun a ↦ ∑ y : G, |emp a y - μ y| ^ (2 * p) ≤ 4 * R)
  refine ⟨Ω, ?_, ?_⟩
  · have hcard_pi : (Fintype.card (Fin d → α) : ℝ) = (Fintype.card α : ℝ) ^ d := by simp
    have hsub : ((Finset.univ \ Ω).card : ℝ) = (Fintype.card (Fin d → α) : ℝ) - (Ω.card : ℝ) := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ Ω), Finset.card_univ,
        Nat.cast_sub (Finset.card_le_univ Ω)]
    have hbad : (4 * R) * ((Fintype.card (Fin d → α) : ℝ) - (Ω.card : ℝ)) ≤
        ∑ a : Fin d → α, ∑ y : G, |emp a y - μ y| ^ (2 * p) := by
      rw [← hsub, mul_comm, ← nsmul_eq_mul, ← Finset.sum_const]
      refine (Finset.sum_le_sum fun a ha ↦ ?_).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity))
      rw [Finset.mem_sdiff, Finset.mem_filter] at ha
      push Not at ha
      exact (ha.2 (Finset.mem_univ a)).le
    have htot : (∑ a : Fin d → α, ∑ y : G, |emp a y - μ y| ^ (2 * p)) ≤
        (2 * R) * (Fintype.card (Fin d → α) : ℝ) := by
      rwa [Fintype.expect_eq_sum_div_card,
        div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)] at hE_tot
    rw [hcard_pi] at hbad htot; nlinarith
  · intro a ha
    have h4R_le : 4 * R ≤ (1 / (8 * (K : ℝ))) ^ (2 * p) * (S.card : ℝ) := by
      have h2p_ge2 : (4 : ℝ) ≤ (2 : ℝ) ^ (2 * p) :=
        (by norm_num : (4 : ℝ) = 2 ^ 2).trans_le (pow_le_pow_right₀ (by norm_num) (by omega))
      have hratio : (2 * (p : ℝ)) / (d : ℝ) = (1 / (16 * (K : ℝ))) ^ 2 := by
        rw [hd]; push_cast
        field_simp [(Nat.cast_pos.mpr hp1).ne', (Nat.cast_pos.mpr hK).ne']; ring
      dsimp [R]; rw [hratio, ← pow_mul]
      calc 4 * ((1 / (16 * (K : ℝ))) ^ (2 * p) * (S.card : ℝ))
          ≤ (2 : ℝ) ^ (2 * p) * ((1 / (16 * (K : ℝ))) ^ (2 * p) * (S.card : ℝ)) :=
            mul_le_mul_of_nonneg_right h2p_ge2 (by positivity)
        _ = (1 / (8 * (K : ℝ))) ^ (2 * p) * (S.card : ℝ) := by
            rw [← mul_assoc, ← mul_pow]; congr 2; ring
    have hsum_le : ∑ y : G, |emp a y - μ y| ^ (2 * p : ℝ) ≤
        (1 / (8 * (K : ℝ))) ^ (2 * p : ℝ) * (S.card : ℝ) := by
      rw [show (2 * p : ℝ) = ((2 * p : ℕ) : ℝ) by push_cast; rfl]
      simp_rw [Real.rpow_natCast]
      exact (Finset.mem_filter.mp ha).2.trans h4R_le
    calc (∑ y : G, |emp a y - μ y| ^ (2 * p : ℝ)) ^ (1 / (2 * p : ℝ))
        ≤ ((1 / (8 * (K : ℝ))) ^ (2 * p : ℝ) * (S.card : ℝ)) ^ (1 / (2 * p : ℝ)) :=
          Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ by positivity) hsum_le (by positivity)
      _ = (1 / (8 * (K : ℝ))) * (S.card : ℝ) ^ (1 / (2 * p : ℝ)) := by
          rw [Real.mul_rpow (by positivity) hS_pos.le, ← Real.rpow_mul (by positivity),
            mul_one_div_cancel (by positivity : (2 * p : ℝ) ≠ 0), Real.rpow_one]

private lemma lp_sub_tuple_sum_le {G : Type*} [AddCommGroup G] [Fintype G]
    {μ : G → ℝ} {X₀ : Finset G} {r δ : ℝ} (hr : 1 ≤ r)
    (hX₀ : ∀ u ∈ X₀, ∀ v ∈ X₀, (∑ w : G, |μ (w - (u - v)) - μ w| ^ r) ^ (1 / r) ≤ δ) :
    ∀ (m : ℕ) (u v : Fin m → ↥X₀),
      (∑ w : G, |μ (w - (∑ j : Fin m, (u j).1 - ∑ j : Fin m, (v j).1)) - μ w| ^ r) ^ (1 / r) ≤
        (m : ℝ) * δ
  | 0, u, v => by
      simp only [Finset.univ_eq_empty, Finset.sum_empty, sub_self, sub_zero, abs_zero,
        Nat.cast_zero, zero_mul]
      rw [Real.zero_rpow (by linarith), Finset.sum_const_zero, Real.zero_rpow (by positivity)]
  | m + 1, u, v => by
      set d₀ : G := (u 0).1 - (v 0).1
      set d_tail : G := ∑ j : Fin m, (u j.succ).1 - ∑ j : Fin m, (v j.succ).1
      have hsum_eq : (∑ j : Fin (m + 1), (u j).1 - ∑ j : Fin (m + 1), (v j).1) = d₀ + d_tail := by
        rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
        dsimp only [d₀, d_tail]
        abel
      rw [hsum_eq]
      have hsplit : ∀ w : G, μ (w - (d₀ + d_tail)) - μ w =
          (μ ((w - d_tail) - d₀) - μ (w - d_tail)) + (μ (w - d_tail) - μ w) := fun w ↦ by
        have hw : w - (d₀ + d_tail) = (w - d_tail) - d₀ := by abel
        rw [hw]
        ring
      simp_rw [hsplit]
      have htri := Real.Lp_add_le (s := (Finset.univ : Finset G))
        (f := fun w ↦ μ ((w - d_tail) - d₀) - μ (w - d_tail))
        (g := fun w ↦ μ (w - d_tail) - μ w) hr
      rw [Fintype.sum_equiv (Equiv.subRight d_tail)
        (fun w ↦ |μ ((w - d_tail) - d₀) - μ (w - d_tail)| ^ r)
        (fun z ↦ |μ (z - d₀) - μ z| ^ r)
        (fun _ ↦ rfl)] at htri
      have hhead := hX₀ (u 0).1 (u 0).2 (v 0).1 (v 0).2
      have htail := lp_sub_tuple_sum_le hr hX₀ m (fun j ↦ u j.succ) (fun j ↦ v j.succ)
      calc _ ≤ (∑ z : G, |μ (z - d₀) - μ z| ^ r) ^ (1 / r) +
                (∑ w : G, |μ (w - d_tail) - μ w| ^ r) ^ (1 / r) := htri
        _ ≤ δ + (m : ℝ) * δ := add_le_add hhead htail
        _ = ((m + 1 : ℕ) : ℝ) * δ := by push_cast; ring

/-- Fiber pigeonholing of Croot--Sisask good tuples onto `B₂`, yielding a dense subset `X₀ ⊆ B₂`
whose `m`-fold difference set preserves `threeSetConv B V₁ S U` in `L^∞` up to `α / 64`. -/
private lemma exists_dense_almostPeriod_subset {q : ℕ} [NeZero q]
    (Γ : Finset (ZMod q)) {ρ ρ₁ ρ₂ κ₁ α : ℝ}
    (hρ : 0 < ρ) (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂)
    (hα0 : 0 < α) (hρ₂_le : ρ₂ ≤ κ₁ * ρ₁)
    {V₁ S U : Finset (ZMod q)}
    (hS_ne : S.Nonempty) (hU_ne : U.Nonempty)
    (hV₁_sub : V₁ ⊆ bohrSet q Γ ((1 - κ₁) * ρ₁))
    (hV₁_card : (α / 2) * ((bohrSet q Γ ρ₁).card : ℝ) ≤ (V₁.card : ℝ))
    (hS_card : (S.card : ℝ) ≤ ((bohrSet q Γ ρ).card : ℝ))
    (hU_card : (U.card : ℝ) ≤ 2 * α * ((bohrSet q Γ ρ).card : ℝ))
    {m : ℕ} (hm : 1 ≤ m) :
    let p₀ : ℕ := max 1 ⌈Real.log (1 / α)⌉₊
    let K : ℕ := 64 * m
    let k : ℕ := 512 * p₀ * K ^ 2
    let B₂ := bohrSet q Γ ρ₂
    ∃ X₀ : Finset (ZMod q),
      X₀ ⊆ B₂ ∧ X₀.Nonempty ∧
      (B₂.card : ℝ) / (4 * ((2 / α) ^ k / 2)) ≤ (X₀.card : ℝ) ∧
      ∀ (u v : Fin m → ↥X₀) (z : ZMod q),
        |threeSetConv (bohrSet q Γ ρ) V₁ S U
            (z + ∑ j : Fin m, (u j).1 - ∑ j : Fin m, (v j).1) -
          threeSetConv (bohrSet q Γ ρ) V₁ S U z| ≤ α / 64 := by
  classical
  intro p₀ K k B₂
  set B := bohrSet q Γ ρ
  set B₁ := bohrSet q Γ ρ₁
  have hB_pos : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr (bohrSet_nonempty Γ hρ.le).card_pos
  have hB₁_pos : (0 : ℝ) < (B₁.card : ℝ) := Nat.cast_pos.mpr (bohrSet_nonempty Γ hρ₁.le).card_pos
  have hB₂_pos : (0 : ℝ) < (B₂.card : ℝ) := Nat.cast_pos.mpr (bohrSet_nonempty Γ hρ₂.le).card_pos
  have hV₁_pos : (0 : ℝ) < (V₁.card : ℝ) := lt_of_lt_of_le (by positivity) hV₁_card
  have hV₁_ne : V₁.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp hV₁_pos)
  let _ : Nonempty ↥V₁ := hV₁_ne.to_subtype
  have hp1 : 1 ≤ p₀ := le_max_left 1 _
  have hK1 : 1 ≤ K := by dsimp only [K]; omega
  obtain ⟨Ω, hΩ_card, hΩ_lp⟩ :=
    crootSisask_good_tuples hS_ne (fun s : ↥V₁ ↦ s.1) hp1 hK1 (rfl : k = 512 * p₀ * K ^ 2)
  set indS : ZMod q → ℝ := fun z ↦ if z ∈ S then 1 else 0
  set μ : ZMod q → ℝ := fun y ↦ 𝔼 s : ↥V₁, indS (y + s.1)
  set emp : (Fin k → ↥V₁) → ZMod q → ℝ :=
    fun a y ↦ (1 / (k : ℝ)) * ∑ i : Fin k, indS (y + (a i).1)
  let T_cod : Finset (Fin k → ZMod q) := Fintype.piFinset fun _ : Fin k ↦ B₁
  let φ : (Fin k → ↥V₁) × ZMod q → (Fin k → ZMod q) := fun p i ↦ (p.1 i).1 - p.2
  have hφ_maps : ∀ p ∈ Ω ×ˢ B₂, φ p ∈ T_cod := by
    intro p hp
    rw [Fintype.mem_piFinset]
    intro i
    have hv₁ := hV₁_sub (p.1 i).2
    have ht := neg_mem_bohrSet (Finset.mem_product.mp hp).2
    have hsum := add_mem_bohrSet hv₁ ht
    rw [← sub_eq_add_neg] at hsum
    exact bohrSet_mono subset_rfl (by linarith) hsum
  have hT_ne : T_cod.Nonempty :=
    ⟨fun _ ↦ 0, Fintype.mem_piFinset.mpr fun _ ↦ zero_mem_bohrSet Γ hρ₁.le⟩
  have hT_card : (T_cod.card : ℝ) = (B₁.card : ℝ) ^ k := by
    dsimp only [T_cod]
    rw [Fintype.card_piFinset]
    simp
  have hpart : ((Ω ×ˢ B₂).card : ℝ) =
      ∑ w ∈ T_cod, (((Ω ×ˢ B₂).filter fun p ↦ φ p = w).card : ℝ) := by
    exact_mod_cast Finset.card_eq_sum_card_fiberwise hφ_maps
  obtain ⟨w₀, hw₀_mem, hw₀_ge⟩ :
      ∃ w₀ ∈ T_cod,
        ((Ω ×ˢ B₂).card : ℝ) / (T_cod.card : ℝ) ≤
          (((Ω ×ˢ B₂).filter fun p ↦ φ p = w₀).card : ℝ) := by
    have hT_pos : (0 : ℝ) < (T_cod.card : ℝ) := Nat.cast_pos.mpr hT_ne.card_pos
    have hsum_ge :
        (∑ _w ∈ T_cod, ((Ω ×ˢ B₂).card : ℝ) / (T_cod.card : ℝ)) ≤
          ∑ w ∈ T_cod, (((Ω ×ˢ B₂).filter fun p ↦ φ p = w).card : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hT_pos.ne', hpart]
    exact Finset.exists_le_of_sum_le hT_ne hsum_ge
  let F₀ := (Ω ×ˢ B₂).filter fun p ↦ φ p = w₀
  let X₀ := F₀.image Prod.snd
  have hX₀_sub : X₀ ⊆ B₂ := by
    intro t ht
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ht
    exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2
  have hX₀_card_eq : X₀.card = F₀.card := by
    refine Finset.card_image_of_injOn fun p₁ hp₁ p₂ hp₂ hsnd ↦ ?_
    simp only [Finset.mem_coe, Finset.mem_filter, F₀] at hp₁ hp₂
    apply Prod.ext
    · ext i
      have hi1 := congr_fun hp₁.2 i
      have hi2 := congr_fun hp₂.2 i
      dsimp only [φ] at hi1 hi2
      rw [hsnd] at hi1
      exact sub_left_injective (hi1.trans hi2.symm)
    · exact hsnd
  have hX₀_card : (B₂.card : ℝ) / (4 * ((2 / α) ^ k / 2)) ≤ (X₀.card : ℝ) := by
    have hΩ_lo : ((α / 2) ^ k * (B₁.card : ℝ) ^ k) / 2 ≤ (Ω.card : ℝ) := by
      have h1 : ((α / 2) * (B₁.card : ℝ)) ^ k ≤ (Fintype.card ↥V₁ : ℝ) ^ k := by
        rw [Fintype.card_coe]
        exact pow_le_pow_left₀ (by positivity) hV₁_card k
      rw [mul_pow] at h1
      linarith
    have hprod_card : ((Ω ×ˢ B₂).card : ℝ) = (Ω.card : ℝ) * (B₂.card : ℝ) := by simp
    have hB₁k_pos : (0 : ℝ) < (B₁.card : ℝ) ^ k := pow_pos hB₁_pos k
    have hdiv : ((α / 2) ^ k / 2) * (B₂.card : ℝ) ≤ ((Ω ×ˢ B₂).card : ℝ) / (T_cod.card : ℝ) := by
      rw [hprod_card, hT_card, le_div_iff₀ hB₁k_pos]
      have hmul := mul_le_mul_of_nonneg_right hΩ_lo hB₂_pos.le
      linarith
    have heq_lhs : (B₂.card : ℝ) / (4 * ((2 / α) ^ k / 2)) =
        ((α / 2) ^ k / 2) * (B₂.card : ℝ) := by
      have hpow_inv : ((2 / α) ^ k)⁻¹ = (α / 2) ^ k := by
        rw [← inv_pow, inv_div]
      calc (B₂.card : ℝ) / (4 * ((2 / α) ^ k / 2))
          = (B₂.card : ℝ) * (2 * (2 / α) ^ k)⁻¹ := by
              rw [div_eq_mul_inv]; congr 2; ring
        _ = ((α / 2) ^ k / 2) * (B₂.card : ℝ) := by
              rw [mul_inv, hpow_inv]; ring
    rw [hX₀_card_eq, heq_lhs]
    exact hdiv.trans hw₀_ge
  have hX₀_ne : X₀.Nonempty := by
    have hpos : (0 : ℝ) < (X₀.card : ℝ) := lt_of_lt_of_le (by positivity) hX₀_card
    exact Finset.card_pos.mp (Nat.cast_pos.mp hpos)
  refine ⟨X₀, hX₀_sub, hX₀_ne, hX₀_card, fun u v z ↦ ?_⟩
  set r : ℝ := (2 * p₀ : ℝ)
  have hr_ge2 : (2 : ℝ) ≤ r := by
    dsimp only [r]
    have : (1 : ℝ) ≤ (p₀ : ℝ) := Nat.one_le_cast.mpr hp1
    linarith
  have hr_ge1 : (1 : ℝ) ≤ r := by linarith
  have hr_pos : 0 < r := by linarith
  set δ₁ : ℝ := (1 / (4 * (K : ℝ))) * (S.card : ℝ) ^ (1 / r)
  have hpair_lp : ∀ x ∈ X₀, ∀ y ∈ X₀,
      (∑ w : ZMod q, |μ (w - (x - y)) - μ w| ^ r) ^ (1 / r) ≤ δ₁ := by
    intro x hx y hy
    obtain ⟨px, hpx, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨py, hpy, rfl⟩ := Finset.mem_image.mp hy
    have hpxF := Finset.mem_filter.mp hpx
    have hpyF := Finset.mem_filter.mp hpy
    have hpxΩ : px.1 ∈ Ω := (Finset.mem_product.mp hpxF.1).1
    have hpyΩ : py.1 ∈ Ω := (Finset.mem_product.mp hpyF.1).1
    have hemp_shift : ∀ w : ZMod q, emp px.1 (w - (px.2 - py.2)) = emp py.1 w := fun w ↦ by
      dsimp only [emp]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi1 := congr_fun hpxF.2 i
      have hi2 := congr_fun hpyF.2 i
      dsimp only [φ] at hi1 hi2
      have harg : w - (px.2 - py.2) + (px.1 i).1 = w + (py.1 i).1 := by
        have hsub : (px.1 i).1 - px.2 = (py.1 i).1 - py.2 := hi1.trans hi2.symm
        calc w - (px.2 - py.2) + (px.1 i).1
            = w + ((px.1 i).1 - px.2 + py.2) := by abel
          _ = w + ((py.1 i).1 - py.2 + py.2) := by rw [hsub]
          _ = w + (py.1 i).1 := by abel
      rw [harg]
    have hsplit : ∀ w : ZMod q, μ (w - (px.2 - py.2)) - μ w =
        (μ (w - (px.2 - py.2)) - emp px.1 (w - (px.2 - py.2))) + (emp py.1 w - μ w) := fun w ↦ by
      rw [hemp_shift w]; ring
    simp_rw [hsplit]
    have htri := Real.Lp_add_le (s := (Finset.univ : Finset (ZMod q)))
      (f := fun w ↦ μ (w - (px.2 - py.2)) - emp px.1 (w - (px.2 - py.2)))
      (g := fun w ↦ emp py.1 w - μ w) hr_ge1
    rw [Fintype.sum_equiv (Equiv.subRight (px.2 - py.2))
      (fun w ↦ |μ (w - (px.2 - py.2)) - emp px.1 (w - (px.2 - py.2))| ^ r)
      (fun w' ↦ |emp px.1 w' - μ w'| ^ r)
      (fun w ↦ by rw [Equiv.subRight_apply, abs_sub_comm])] at htri
    have hb1 := hΩ_lp px.1 hpxΩ
    have hb2 := hΩ_lp py.1 hpyΩ
    calc _ ≤ (∑ w' : ZMod q, |emp px.1 w' - μ w'| ^ r) ^ (1 / r) +
              (∑ w : ZMod q, |emp py.1 w - μ w| ^ r) ^ (1 / r) := htri
      _ ≤ (1 / (8 * (K : ℝ))) * (S.card : ℝ) ^ (1 / r) +
            (1 / (8 * (K : ℝ))) * (S.card : ℝ) ^ (1 / r) := add_le_add hb1 hb2
      _ = δ₁ := by dsimp only [δ₁]; ring
  set Δ : ZMod q := ∑ j : Fin m, (u j).1 - ∑ j : Fin m, (v j).1
  have htuple_lp := lp_sub_tuple_sum_le hr_ge1 hpair_lp m u v
  have hμ_eq : ∀ y : ZMod q,
      (V₁.card : ℝ)⁻¹ * (∑ v₁ ∈ V₁, if y + v₁ ∈ S then (1 : ℝ) else 0) = μ y := fun y ↦ by
    dsimp only [μ, indS]
    rw [Fintype.expect_eq_sum_div_card, Fintype.card_coe, div_eq_inv_mul, ← Finset.sum_coe_sort]
  have hconv_diff :
      |threeSetConv B V₁ S U (z + Δ) - threeSetConv B V₁ S U z| ≤
        (B.card : ℝ)⁻¹ * ∑ u₀ ∈ U, |μ ((u₀ - z) - Δ) - μ (u₀ - z)| := by
    rw [threeSetConv_eq_sum_U, threeSetConv_eq_sum_U]
    simp_rw [hμ_eq]
    rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (inv_pos.mpr hB_pos)]
    refine mul_le_mul_of_nonneg_left ?_ (inv_pos.mpr hB_pos).le
    refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
    refine Finset.sum_congr rfl fun u₀ _ ↦ ?_
    have harg : u₀ - (z + Δ) = (u₀ - z) - Δ := by abel
    rw [harg]
  have hU_pos : (0 : ℝ) < (U.card : ℝ) := Nat.cast_pos.mpr hU_ne.card_pos
  have hholder :
      (∑ u₀ ∈ U, |μ ((u₀ - z) - Δ) - μ (u₀ - z)|) ≤
        (U.card : ℝ) ^ ((r - 1) / r) *
          (∑ w : ZMod q, |μ (w - Δ) - μ w| ^ r) ^ (1 / r) := by
    have h1 := Real.rpow_sum_le_const_mul_sum_rpow (s := U)
      (f := fun u₀ ↦ |μ ((u₀ - z) - Δ) - μ (u₀ - z)|) hr_ge1
    simp only [abs_abs] at h1
    have hsub_sum :
        (∑ u₀ ∈ U, |μ ((u₀ - z) - Δ) - μ (u₀ - z)| ^ r) ≤
          ∑ w : ZMod q, |μ (w - Δ) - μ w| ^ r := by
      have hinj : (∑ u₀ ∈ U, |μ ((u₀ - z) - Δ) - μ (u₀ - z)| ^ r) =
          ∑ w ∈ U.image (· - z), |μ (w - Δ) - μ w| ^ r := by
        rw [Finset.sum_image fun _ _ _ _ h ↦ sub_left_injective h]
      rw [hinj]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun _ _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
    have h2 :
        (∑ u₀ ∈ U, |μ ((u₀ - z) - Δ) - μ (u₀ - z)|) ^ r ≤
          (U.card : ℝ) ^ (r - 1) * ∑ w : ZMod q, |μ (w - Δ) - μ w| ^ r :=
      h1.trans (mul_le_mul_of_nonneg_left hsub_sum (by positivity))
    have hsum_nn : 0 ≤ ∑ u₀ ∈ U, |μ ((u₀ - z) - Δ) - μ (u₀ - z)| :=
      Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have h3 := Real.rpow_le_rpow (Real.rpow_nonneg hsum_nn r) h2 (by positivity : 0 ≤ 1 / r)
    rw [← Real.rpow_mul hsum_nn, mul_one_div_cancel hr_pos.ne', Real.rpow_one,
      Real.mul_rpow (by positivity) (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
      ← Real.rpow_mul hU_pos.le, show (r - 1) * (1 / r) = (r - 1) / r by ring] at h3
    exact h3
  have hUS_prod :
      (U.card : ℝ) ^ ((r - 1) / r) * (S.card : ℝ) ^ (1 / r) ≤ 4 * α * (B.card : ℝ) := by
    have hU_rpow : (U.card : ℝ) ^ ((r - 1) / r) ≤ (2 * α * (B.card : ℝ)) ^ ((r - 1) / r) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) hU_card (by positivity)
    have hS_rpow : (S.card : ℝ) ^ (1 / r) ≤ (B.card : ℝ) ^ (1 / r) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) hS_card (by positivity)
    have hB_comb : (B.card : ℝ) ^ ((r - 1) / r) * (B.card : ℝ) ^ (1 / r) = (B.card : ℝ) := by
      rw [← Real.rpow_add hB_pos, show (r - 1) / r + 1 / r = 1 by field_simp [hr_pos.ne']; ring,
        Real.rpow_one]
    have h2α_le : (2 * α) ^ ((r - 1) / r) ≤ 4 * α := by
      have hsplit2 : (2 * α) ^ ((r - 1) / r) =
          (2 : ℝ) ^ ((r - 1) / r) * α ^ (1 - 1 / r) := by
        rw [Real.mul_rpow zero_le_two hα0.le, show (r - 1) / r = 1 - 1 / r by
          field_simp [hr_pos.ne']]
      have h2pow : (2 : ℝ) ^ ((r - 1) / r) ≤ 2 := by
        calc (2 : ℝ) ^ ((r - 1) / r)
            ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two
                (by rw [div_le_one hr_pos]; linarith)
          _ = 2 := Real.rpow_one 2
      have hα_pow : α ^ (1 - 1 / r) = α * (1 / α) ^ (1 / r) := by
        rw [sub_eq_add_neg, Real.rpow_add hα0, Real.rpow_one, Real.rpow_neg hα0.le,
          ← Real.inv_rpow hα0.le, inv_eq_one_div α]
      have hinv_le : (1 / α) ^ (1 / r) ≤ 2 := by
        have hp_log : Real.log (1 / α) ≤ (p₀ : ℝ) :=
          (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _))
        have hexp_le : (1 / α) ^ (1 / r) ≤ Real.exp (1 / 2) := by
          rw [Real.rpow_def_of_pos (one_div_pos.mpr hα0)]
          refine Real.exp_le_exp.mpr ?_
          dsimp only [r]
          rw [mul_one_div, div_le_iff₀ (by positivity : (0 : ℝ) < 2 * p₀)]
          linarith
        have hexp_half_le : Real.exp (1 / 2 : ℝ) ≤ 2 := by
          have h := exp_le_one_add_two_mul (x := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
          norm_num at h; exact h
        exact hexp_le.trans hexp_half_le
      rw [hsplit2, hα_pow]
      have hmul_inv : α * (1 / α) ^ (1 / r) ≤ 2 * α := by nlinarith
      calc (2 : ℝ) ^ ((r - 1) / r) * (α * (1 / α) ^ (1 / r))
          ≤ 2 * (2 * α) := mul_le_mul h2pow hmul_inv (by positivity) zero_le_two
        _ = 4 * α := by ring
    calc (U.card : ℝ) ^ ((r - 1) / r) * (S.card : ℝ) ^ (1 / r)
        ≤ (2 * α * (B.card : ℝ)) ^ ((r - 1) / r) * (B.card : ℝ) ^ (1 / r) :=
          mul_le_mul hU_rpow hS_rpow (by positivity) (by positivity)
      _ = (2 * α) ^ ((r - 1) / r) *
            ((B.card : ℝ) ^ ((r - 1) / r) * (B.card : ℝ) ^ (1 / r)) := by
          rw [Real.mul_rpow (by positivity) hB_pos.le]; ring
      _ = (2 * α) ^ ((r - 1) / r) * (B.card : ℝ) := by rw [hB_comb]
      _ ≤ (4 * α) * (B.card : ℝ) := mul_le_mul_of_nonneg_right h2α_le hB_pos.le
      _ = 4 * α * (B.card : ℝ) := by ring
  have hmK : (m : ℝ) * (1 / (4 * (K : ℝ))) = 1 / 256 := by
    dsimp only [K]
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast; field_simp [hm_ne]; ring
  rw [add_sub_assoc]
  calc |threeSetConv B V₁ S U (z + Δ) - threeSetConv B V₁ S U z|
      ≤ (B.card : ℝ)⁻¹ * ∑ u₀ ∈ U, |μ ((u₀ - z) - Δ) - μ (u₀ - z)| := hconv_diff
    _ ≤ (B.card : ℝ)⁻¹ * ((U.card : ℝ) ^ ((r - 1) / r) * ((m : ℝ) * δ₁)) :=
        mul_le_mul_of_nonneg_left
          (hholder.trans (mul_le_mul_of_nonneg_left htuple_lp (by positivity)))
          (inv_pos.mpr hB_pos).le
    _ = (B.card : ℝ)⁻¹ * (((m : ℝ) * (1 / (4 * (K : ℝ)))) *
          ((U.card : ℝ) ^ ((r - 1) / r) * (S.card : ℝ) ^ (1 / r))) := by dsimp only [δ₁]; ring
    _ ≤ (B.card : ℝ)⁻¹ * ((1 / 256) * (4 * α * (B.card : ℝ))) := by
        rw [hmK]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hUS_prod (by norm_num)) (inv_pos.mpr hB_pos).le
    _ = α / 64 := by field_simp [hB_pos.ne']; ring

end CrootSisaskSampling

section IteratedFourierSmoothing

/-- Fourier expansion of the symmetric `2m`-fold expectation
`𝔼 u, 𝔼 v : Fin m → ↥X₀, ψ (z + ∑ u_j - ∑ v_j)` in terms of `invDFTReal ψ` and
`‖charAvg X₀ r‖ ^ (2 * m)`. -/
private lemma ofReal_expect_symm_shift_eq_sum {q : ℕ} [NeZero q]
    {X₀ : Finset (ZMod q)} (hX₀ : X₀.Nonempty) (m : ℕ) (ψ : ZMod q → ℝ) (z : ZMod q) :
    let _ : Nonempty ↥X₀ := hX₀.to_subtype
    (((𝔼 u : Fin m → ↥X₀, 𝔼 v : Fin m → ↥X₀,
        ψ (z + ∑ j : Fin m, (u j).1 - ∑ j : Fin m, (v j).1)) : ℝ) : ℂ) =
      ∑ r : ZMod q,
        invDFTReal ψ r * ((‖charAvg X₀ r‖ ^ (2 * m) : ℝ) : ℂ) *
          ZMod.stdAddChar (-(r * z)) := by
  classical
  let _ : Nonempty ↥X₀ := hX₀.to_subtype
  have hcard_pi : (Fintype.card (Fin m → ↥X₀) : ℂ) = (X₀.card : ℂ) ^ m := by
    simp [Fintype.card_coe]
  have hprod_pos : ∀ r : ZMod q,
      ((Fintype.card (Fin m → ↥X₀) : ℂ)⁻¹ *
        ∑ u : Fin m → ↥X₀, ZMod.stdAddChar (-(r * ∑ j : Fin m, (u j).1))) =
      (charAvg X₀ r) ^ m := fun r ↦ by
    have hterm : ∀ u : Fin m → ↥X₀,
        ZMod.stdAddChar (-(r * ∑ j : Fin m, (u j).1)) =
          ∏ j : Fin m, ZMod.stdAddChar (-(r * (u j).1)) := fun u ↦ by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib, stdAddChar_sum_eq_prod]
    simp_rw [hterm]
    rw [← Fintype.prod_sum (fun (_ : Fin m) (x : ↥X₀) ↦ ZMod.stdAddChar (-(r * x.1)))]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [Finset.sum_coe_sort X₀ (fun y ↦ ZMod.stdAddChar (-(r * y))), hcard_pi, charAvg_apply,
      mul_pow, inv_pow]
  have hprod_neg : ∀ r : ZMod q,
      ((Fintype.card (Fin m → ↥X₀) : ℂ)⁻¹ *
        ∑ v : Fin m → ↥X₀, ZMod.stdAddChar (r * ∑ j : Fin m, (v j).1)) =
      (starRingEnd ℂ (charAvg X₀ r)) ^ m := fun r ↦ by
    have hterm : ∀ v : Fin m → ↥X₀,
        ZMod.stdAddChar (r * ∑ j : Fin m, (v j).1) =
          ∏ j : Fin m, ZMod.stdAddChar (r * (v j).1) := fun v ↦ by
      rw [Finset.mul_sum, stdAddChar_sum_eq_prod]
    simp_rw [hterm]
    rw [← Fintype.prod_sum (fun (_ : Fin m) (x : ↥X₀) ↦ ZMod.stdAddChar (r * x.1))]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hconj_sum : (∑ x ∈ X₀, ZMod.stdAddChar (r * x)) =
        starRingEnd ℂ (∑ x ∈ X₀, ZMod.stdAddChar (-(r * x))) := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun x _ ↦ by rw [← stdAddChar_neg_eq_conj, neg_neg]
    rw [Finset.sum_coe_sort X₀ (fun y ↦ ZMod.stdAddChar (r * y)), hcard_pi, hconj_sum,
      charAvg_apply, map_mul, map_inv₀, map_natCast, mul_pow, inv_pow]
  simp only [Fintype.expect_eq_sum_div_card]
  push_cast
  simp only [div_eq_inv_mul]
  simp_rw [ofReal_eq_sum_invDFTReal]
  have hswap1 : ∀ u : Fin m → ↥X₀,
      (Fintype.card (Fin m → ↥X₀) : ℂ)⁻¹ *
        (∑ v : Fin m → ↥X₀, ∑ r : ZMod q,
          invDFTReal ψ r *
            ZMod.stdAddChar (-(r * (z + ∑ j : Fin m, (u j).1 - ∑ j : Fin m, (v j).1)))) =
      ∑ r : ZMod q,
        invDFTReal ψ r * ZMod.stdAddChar (-(r * z)) *
          ZMod.stdAddChar (-(r * ∑ j : Fin m, (u j).1)) *
          (starRingEnd ℂ (charAvg X₀ r)) ^ m := fun u ↦ by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← hprod_neg r]
    have hexp_v : ∀ v : Fin m → ↥X₀,
        ZMod.stdAddChar (-(r * (z + ∑ j : Fin m, (u j).1 - ∑ j : Fin m, (v j).1))) =
          ZMod.stdAddChar (-(r * z)) * ZMod.stdAddChar (-(r * ∑ j : Fin m, (u j).1)) *
            ZMod.stdAddChar (r * ∑ j : Fin m, (v j).1) := fun v ↦ by
      have harg : -(r * (z + ∑ j : Fin m, (u j).1 - ∑ j : Fin m, (v j).1)) =
          (-(r * z) + -(r * ∑ j : Fin m, (u j).1)) + r * ∑ j : Fin m, (v j).1 := by ring
      rw [harg, ZMod.stdAddChar.map_add_eq_mul, ZMod.stdAddChar.map_add_eq_mul]
    simp_rw [hexp_v, mul_assoc]
    rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    ring
  simp_rw [hswap1]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hnorm_pow :
      (charAvg X₀ r) ^ m * (starRingEnd ℂ (charAvg X₀ r)) ^ m =
        (‖charAvg X₀ r‖ : ℂ) ^ (2 * m) := by
    rw [← mul_pow, Complex.mul_conj', ← pow_mul]
  have hpull_u :
      (Fintype.card (Fin m → ↥X₀) : ℂ)⁻¹ *
        (∑ u : Fin m → ↥X₀,
          invDFTReal ψ r * ZMod.stdAddChar (-(r * z)) *
            ZMod.stdAddChar (-(r * ∑ j : Fin m, (u j).1)) *
            (starRingEnd ℂ (charAvg X₀ r)) ^ m) =
      invDFTReal ψ r * ZMod.stdAddChar (-(r * z)) *
        ((Fintype.card (Fin m → ↥X₀) : ℂ)⁻¹ *
          ∑ u : Fin m → ↥X₀, ZMod.stdAddChar (-(r * ∑ j : Fin m, (u j).1))) *
        (starRingEnd ℂ (charAvg X₀ r)) ^ m := by
    simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  rw [hpull_u, hprod_pos r]
  calc invDFTReal ψ r * ZMod.stdAddChar (-(r * z)) *
          (charAvg X₀ r) ^ m * (starRingEnd ℂ (charAvg X₀ r)) ^ m
      = invDFTReal ψ r * ((charAvg X₀ r) ^ m * (starRingEnd ℂ (charAvg X₀ r)) ^ m) *
          ZMod.stdAddChar (-(r * z)) := by ring
    _ = invDFTReal ψ r * (‖charAvg X₀ r‖ : ℂ) ^ (2 * m) *
          ZMod.stdAddChar (-(r * z)) := by rw [hnorm_pow]

private lemma one_lt_log_four_div {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    1 < Real.log (4 / α) := by
  have h4 : (4 : ℝ) ≤ 4 / α := (le_div_iff₀ hα0).mpr (by linarith)
  have hlog2 : (0.693 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
  linarith [Real.log_le_log (by norm_num) h4]

private lemma half_le_min_of_two_mul_le {a b c : ℝ} (hc : 2 * c ≤ b) :
    min (a / 2) c ≤ min a b / 2 := by
  rcases le_total a b with hab | hba
  · rw [min_eq_left hab]; exact min_le_left _ _
  · rw [min_eq_right hba]; exact (min_le_right _ _).trans (by linarith)

private lemma exists_regular_bohrSet_of_zero_conv {q : ℕ} [NeZero q]
    (Γ : Finset (ZMod q)) {ρ ρ₂ α ρ_cap : ℝ}
    (hρ₂ : 0 < ρ₂) (hα0 : 0 < α) (hρ_cap : 0 < ρ_cap) {V₁ S U : Finset (ZMod q)}
    (hzero : ∀ x : ZMod q, threeSetConv (bohrSet q Γ ρ) V₁ S U x = 0) :
    let L₀ := Real.log (4 / α)
    ∃ (Γ' : Finset (ZMod q)) (ρ' : ℝ),
      Γ ⊆ Γ' ∧ 0 < ρ' ∧ ρ' ≤ ρ_cap ∧
      (∀ κ : ℝ, 0 < κ → κ ≤ (1000 * ((Γ'.card : ℝ) + 1))⁻¹ →
        ((bohrSet q Γ' (ρ' * (1 + κ)) \ bohrSet q Γ' (ρ' * (1 - κ))).card : ℝ) ≤
          600 * (Γ'.card : ℝ) * κ * ((bohrSet q Γ' ρ').card : ℝ)) ∧
      (Γ'.card : ℝ) ≤ (Γ.card : ℝ) + 2 * 10 ^ 12 * L₀ ^ 4 ∧
      min (ρ_cap / 2) (Real.exp (-10 ^ 11 * L₀ ^ 4) * ρ₂ / ((Γ.card : ℝ) + 1)) ≤ ρ' ∧
      ∀ x ∈ bohrSet q Γ' ρ',
        |threeSetConv (bohrSet q Γ ρ) V₁ S U x -
          threeSetConv (bohrSet q Γ ρ) V₁ S U 0| ≤ α / 16 := by
  intro L₀
  let ρ'_init := min ρ_cap (2 * (Real.exp (-10 ^ 11 * L₀ ^ 4) * ρ₂ / ((Γ.card : ℝ) + 1)))
  have hρ'_init : 0 < ρ'_init := lt_min hρ_cap (by positivity)
  obtain ⟨ρ', hρ'_lo, hρ'_hi, hreg'⟩ := exists_regular_bohrSet Γ hρ'_init
  refine ⟨Γ, ρ', subset_rfl, by linarith, hρ'_hi.trans (min_le_left _ _), hreg',
    by linarith [pow_nonneg (sq_nonneg L₀) 2],
    (half_le_min_of_two_mul_le le_rfl).trans hρ'_lo, fun x _ ↦ ?_⟩
  rw [hzero x, hzero 0, sub_self, abs_zero]; positivity

private lemma crootSisask_param_bounds {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    let L₀ := Real.log (4 / α)
    let m : ℕ := max 1 ⌈2 * Real.log (512 / α)⌉₊
    let p₀ : ℕ := max 1 ⌈Real.log (1 / α)⌉₊
    let K : ℕ := 64 * m
    let k : ℕ := 512 * p₀ * K ^ 2
    1 ≤ m ∧ 1 ≤ k ∧
      (1 / 2 : ℝ) ^ (2 * m) ≤ α / 512 ∧
      (k : ℝ) ≤ 2 * 10 ^ 9 * L₀ ^ 3 := by
  intro L₀ m p₀ K k
  have hL₀_gt1 : 1 < L₀ := one_lt_log_four_div hα0 hα1
  have hL₀_pos : 0 < L₀ := by linarith
  have hm1 : 1 ≤ m := le_max_left 1 _
  have hp1 : 1 ≤ p₀ := le_max_left 1 _
  have hK1 : 1 ≤ K := by dsimp only [K]; omega
  have hk1 : 1 ≤ k := by have : 1 ≤ K ^ 2 := one_le_pow₀ hK1; dsimp only [k]; nlinarith
  have hhalf_pow : (1 / 2 : ℝ) ^ (2 * m) ≤ α / 512 := by
    have hm_ge : 2 * Real.log (512 / α) ≤ (m : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _))
    have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
    have h512_pos : 0 < 512 / α := by positivity
    have hexp_ge : 512 / α ≤ (2 : ℝ) ^ m := by
      rw [← Real.exp_log h512_pos]
      have h2pow : (2 : ℝ) ^ m = Real.exp ((m : ℝ) * Real.log 2) := by
        rw [Real.exp_nat_mul, Real.exp_log zero_lt_two]
      rw [h2pow]
      exact Real.exp_le_exp.mpr (by nlinarith)
    have hinv_le : (1 / 2 : ℝ) ^ m ≤ α / 512 := by
      rw [one_div_pow, ← inv_eq_one_div]
      have h := inv_anti₀ h512_pos hexp_ge
      rwa [inv_div] at h
    have hinv_le1 : (1 / 2 : ℝ) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    rw [pow_mul']
    calc ((1 / 2 : ℝ) ^ m) ^ 2
        = (1 / 2 : ℝ) ^ m * (1 / 2 : ℝ) ^ m := sq _
      _ ≤ (α / 512) * 1 := mul_le_mul hinv_le hinv_le1 (by positivity) (by positivity)
      _ = α / 512 := mul_one _
  have hm_le : (m : ℝ) ≤ 17 * L₀ := by
    have hlog2_le1 : Real.log (2 : ℝ) ≤ 1 := by
      have h := Real.log_le_sub_one_of_pos zero_lt_two
      linarith
    have h512 : 512 / α = (2 : ℝ) ^ (7 : ℕ) * (4 / α) := by norm_num; ring
    have hlog512 : Real.log (512 / α) ≤ 8 * L₀ := by
      rw [h512, Real.log_mul (by positivity) (by positivity), Real.log_pow]
      change 7 * Real.log 2 + L₀ ≤ 8 * L₀
      linarith
    have hceil : (⌈2 * Real.log (512 / α)⌉₊ : ℝ) ≤ 17 * L₀ := by
      have hnn : 0 ≤ 2 * Real.log (512 / α) :=
        mul_nonneg zero_le_two (Real.log_nonneg ((one_le_div hα0).mpr (by linarith)))
      linarith [(Nat.ceil_lt_add_one hnn).le]
    dsimp only [m]; push_cast
    exact max_le (by linarith) hceil
  have hp_le : (p₀ : ℝ) ≤ 2 * L₀ := by
    have hlog1 : Real.log (1 / α) ≤ L₀ :=
      Real.log_le_log (by positivity) (by rw [div_le_div_iff_of_pos_right hα0]; norm_num)
    have hnn : 0 ≤ Real.log (1 / α) := Real.log_nonneg ((one_le_div hα0).mpr hα1)
    have hceil : (⌈Real.log (1 / α)⌉₊ : ℝ) ≤ 2 * L₀ := by linarith [(Nat.ceil_lt_add_one hnn).le]
    dsimp only [p₀]; push_cast
    exact max_le (by linarith) hceil
  have hk_le : (k : ℝ) ≤ 2 * 10 ^ 9 * L₀ ^ 3 := by
    have hK_le : (K : ℝ) ≤ 1088 * L₀ := by
      dsimp only [K]; push_cast; linarith
    have hK2_le : (K : ℝ) ^ 2 ≤ (1088 * L₀) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hK_le 2
    have hk_cast : (k : ℝ) = 512 * (p₀ : ℝ) * (K : ℝ) ^ 2 := by dsimp only [k]; push_cast; ring
    rw [hk_cast]
    calc 512 * (p₀ : ℝ) * (K : ℝ) ^ 2
        ≤ 512 * (2 * L₀) * (1088 * L₀) ^ 2 := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hp_le (by norm_num)) hK2_le
            (by positivity) (by positivity)
      _ = 1212153856 * L₀ ^ 3 := by ring
      _ ≤ 2 * 10 ^ 9 * L₀ ^ 3 := by
          refine mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  exact ⟨hm1, hk1, hhalf_pow, hk_le⟩

private lemma abs_expect_le {α : Type*} [Fintype α] [Nonempty α] (f : α → ℝ) :
    |𝔼 a : α, f a| ≤ 𝔼 a : α, |f a| := by
  have hpos : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, abs_div, abs_of_pos hpos]
  exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hpos.le

private lemma exists_almostPeriod_and_chang_scale {q : ℕ} [NeZero q]
    (Γ : Finset (ZMod q)) {ρ ρ₁ ρ₂ κ₁ α : ℝ}
    (hρ : 0 < ρ) (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hρ₂_le : ρ₂ ≤ κ₁ * ρ₁)
    {V₁ S U : Finset (ZMod q)}
    (hS_ne : S.Nonempty) (hU_ne : U.Nonempty)
    (hV₁_sub : V₁ ⊆ bohrSet q Γ ((1 - κ₁) * ρ₁))
    (hV₁_card : (α / 2) * ((bohrSet q Γ ρ₁).card : ℝ) ≤ (V₁.card : ℝ))
    (hS_card : (S.card : ℝ) ≤ ((bohrSet q Γ ρ).card : ℝ))
    (hU_card : (U.card : ℝ) ≤ 2 * α * ((bohrSet q Γ ρ).card : ℝ)) :
    ∃ (m : ℕ) (X₀ : Finset (ZMod q)) (M_ch : ℝ),
      1 ≤ m ∧
      (1 / 2 : ℝ) ^ (2 * m) ≤ α / 512 ∧
      X₀ ⊆ bohrSet q Γ ρ₂ ∧ X₀.Nonempty ∧
      1 ≤ M_ch ∧
      Real.log (8 * M_ch) ≤ 3 * 10 ^ 9 * (Real.log (4 / α)) ^ 4 ∧
      (((bohrSet q Γ ρ₂).card : ℝ) / (4 * M_ch) ≤ (X₀.card : ℝ)) ∧
      ∀ (u v : Fin m → ↥X₀) (z : ZMod q),
        |threeSetConv (bohrSet q Γ ρ) V₁ S U
            (z + ∑ j : Fin m, (u j).1 - ∑ j : Fin m, (v j).1) -
          threeSetConv (bohrSet q Γ ρ) V₁ S U z| ≤ α / 64 := by
  have hL₀_gt1 : 1 < Real.log (4 / α) := one_lt_log_four_div hα0 hα1
  obtain ⟨hm1, hk1, hhalf_pow, hk_le⟩ := crootSisask_param_bounds hα0 hα1
  obtain ⟨X₀, hX₀_sub, hX₀_ne, hX₀_card, hX₀_shift⟩ :=
    exists_dense_almostPeriod_subset Γ hρ hρ₁ hρ₂ hα0 hρ₂_le
      hS_ne hU_ne hV₁_sub hV₁_card hS_card hU_card hm1
  let m : ℕ := max 1 ⌈2 * Real.log (512 / α)⌉₊
  let p₀ : ℕ := max 1 ⌈Real.log (1 / α)⌉₊
  let K : ℕ := 64 * m
  let k : ℕ := 512 * p₀ * K ^ 2
  let M_ch : ℝ := (2 / α) ^ k / 2
  have h2α_ge2 : (2 : ℝ) ≤ 2 / α := (le_div_iff₀ hα0).mpr (by linarith)
  have hM_ch : 1 ≤ M_ch := by
    have hpow : (2 : ℝ) ^ 1 ≤ (2 / α) ^ k :=
      (pow_le_pow_right₀ one_le_two hk1).trans (pow_le_pow_left₀ zero_le_two h2α_ge2 k)
    dsimp only [M_ch]; linarith
  have hL_ch_le : Real.log (8 * M_ch) ≤ 3 * 10 ^ 9 * (Real.log (4 / α)) ^ 4 := by
    set L₀ : ℝ := Real.log (4 / α)
    have h8M : 8 * M_ch = 4 * (2 / α) ^ k := by dsimp only [M_ch]; ring
    have hlog4 : Real.log (4 : ℝ) ≤ L₀ :=
      Real.log_le_log (by norm_num) ((le_div_iff₀ hα0).mpr (by linarith))
    have hlog2α : Real.log (2 / α) ≤ L₀ :=
      Real.log_le_log (by positivity) (by rw [div_le_div_iff_of_pos_right hα0]; norm_num)
    have hlog2α_nn : 0 ≤ Real.log (2 / α) := Real.log_nonneg (by linarith)
    have hL₀_le4 : L₀ ≤ L₀ ^ 4 := by
      calc L₀ = L₀ ^ 1 := (pow_one L₀).symm
        _ ≤ L₀ ^ 4 := pow_le_pow_right₀ hL₀_gt1.le (by norm_num)
    rw [h8M, Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    have hkl : (k : ℝ) * Real.log (2 / α) ≤ 2 * 10 ^ 9 * L₀ ^ 4 := by
      calc (k : ℝ) * Real.log (2 / α)
          ≤ (2 * 10 ^ 9 * L₀ ^ 3) * L₀ :=
            mul_le_mul hk_le hlog2α hlog2α_nn (by positivity)
        _ = 2 * 10 ^ 9 * L₀ ^ 4 := by ring
    linarith
  exact ⟨m, X₀, M_ch, hm1, hhalf_pow, hX₀_sub, hX₀_ne, hM_ch, hL_ch_le, hX₀_card, hX₀_shift⟩

/-- **Pointwise `L^∞` almost-periodicity of `ZMod.threeSetConv` on a regular Bohr set**:
given a regular Bohr set `bohrSet q Γ ρ₂` with `ρ₂ ≤ κ₁ * ρ₁` and `ρ₂ ≤ 1`, a dense slice
`V₁ ⊆ bohrSet q Γ ((1 - κ₁) * ρ₁)` with `|V₁| ≥ (α / 2) * |bohrSet q Γ ρ₁|`, and finite sets
`S, U ⊆ ZMod q` with `|S| ≤ |bohrSet q Γ ρ|` and `|U| ≤ 2 * α * |bohrSet q Γ ρ|`, there exists a
regular refined Bohr set `bohrSet q Γ' ρ'` (`Γ ⊆ Γ'`, `ρ' ≤ ρ_cap`) with polylogarithmic rank
increase `≤ 2 * 10 ^ 12 * (log (4 / α)) ^ 4` and radius loss `exp (-10 ^ 11 * (log (4 / α)) ^ 4)`
on which `|threeSetConv B V₁ S U x - threeSetConv B V₁ S U 0| ≤ α / 16`. -/
theorem exists_regular_bohrSet_threeSetConv_sub_le {q : ℕ} [NeZero q]
    (Γ : Finset (ZMod q)) {ρ ρ₁ ρ₂ κ₁ α ρ_cap : ℝ}
    (hρ : 0 < ρ) (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) (hρ₂_le_one : ρ₂ ≤ 1)
    (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hρ_cap : 0 < ρ_cap) (hρ₂_le : ρ₂ ≤ κ₁ * ρ₁)
    (hreg₂ : ∀ κ : ℝ, 0 < κ → κ ≤ (1000 * ((Γ.card : ℝ) + 1))⁻¹ →
      ((bohrSet q Γ (ρ₂ * (1 + κ)) \ bohrSet q Γ (ρ₂ * (1 - κ))).card : ℝ) ≤
        600 * (Γ.card : ℝ) * κ * ((bohrSet q Γ ρ₂).card : ℝ))
    {V₁ S U : Finset (ZMod q)}
    (hV₁_sub : V₁ ⊆ bohrSet q Γ ((1 - κ₁) * ρ₁))
    (hV₁_card : (α / 2) * ((bohrSet q Γ ρ₁).card : ℝ) ≤ (V₁.card : ℝ))
    (hS_card : (S.card : ℝ) ≤ ((bohrSet q Γ ρ).card : ℝ))
    (hU_card : (U.card : ℝ) ≤ 2 * α * ((bohrSet q Γ ρ).card : ℝ)) :
    let L₀ := Real.log (4 / α)
    ∃ (Γ' : Finset (ZMod q)) (ρ' : ℝ),
      Γ ⊆ Γ' ∧
      0 < ρ' ∧ ρ' ≤ ρ_cap ∧
      (∀ κ : ℝ, 0 < κ → κ ≤ (1000 * ((Γ'.card : ℝ) + 1))⁻¹ →
        ((bohrSet q Γ' (ρ' * (1 + κ)) \ bohrSet q Γ' (ρ' * (1 - κ))).card : ℝ) ≤
          600 * (Γ'.card : ℝ) * κ * ((bohrSet q Γ' ρ').card : ℝ)) ∧
      (Γ'.card : ℝ) ≤ (Γ.card : ℝ) + 2 * 10 ^ 12 * L₀ ^ 4 ∧
      min (ρ_cap / 2) (Real.exp (-10 ^ 11 * L₀ ^ 4) * ρ₂ / ((Γ.card : ℝ) + 1)) ≤ ρ' ∧
      ∀ x ∈ bohrSet q Γ' ρ',
        |threeSetConv (bohrSet q Γ ρ) V₁ S U x -
          threeSetConv (bohrSet q Γ ρ) V₁ S U 0| ≤ α / 16 := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | hS_ne
  · exact exists_regular_bohrSet_of_zero_conv Γ hρ₂ hα0 hρ_cap fun _ ↦ by simp
  rcases U.eq_empty_or_nonempty with rfl | hU_ne
  · exact exists_regular_bohrSet_of_zero_conv Γ hρ₂ hα0 hρ_cap fun _ ↦ by simp
  intro L₀
  have hL₀_gt1 : 1 < L₀ := one_lt_log_four_div hα0 hα1
  have hL₀_pos : 0 < L₀ := by linarith
  have hL₀4_gt1 : 1 < L₀ ^ 4 := one_lt_pow₀ hL₀_gt1 (by norm_num)
  obtain ⟨m, X₀, M_ch, _, hhalf_pow, hX₀_sub, hX₀_ne, hM_ch, hL_ch_le, hX₀_card, hX₀_shift⟩ :=
    exists_almostPeriod_and_chang_scale Γ hρ hρ₁ hρ₂ hα0 hα1 hρ₂_le
      hS_ne hU_ne hV₁_sub hV₁_card hS_card hU_card
  set B := bohrSet q Γ ρ
  set B₂ := bohrSet q Γ ρ₂
  set L_ch : ℝ := Real.log (8 * M_ch)
  obtain ⟨Λ, τ, hΛ_sub, hΛ_card, hτ_lo, hτ_pos, hτ_le1, hchang⟩ :=
    relative_chang hX₀_sub (bohrSet_nonempty Γ hρ₂.le) hM_ch hX₀_card
      (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 / 4 : ℝ) ≤ 2)
  have hΛ_bound : (Λ.card : ℝ) ≤ 2 * 10 ^ 12 * L₀ ^ 4 := by
    have h640 : 40 * L_ch / (1 / 4 : ℝ) ^ 2 = 640 * L_ch := by ring
    rw [h640] at hΛ_card
    linarith
  set Γ' : Finset (ZMod q) := Γ ∪ Λ
  have hΓ'_card : (Γ'.card : ℝ) ≤ (Γ.card : ℝ) + 2 * 10 ^ 12 * L₀ ^ 4 := by
    have hcard_u : (Γ'.card : ℝ) ≤ (Γ.card : ℝ) + (Λ.card : ℝ) := by
      exact_mod_cast Finset.card_union_le Γ Λ
    linarith
  set τ' : ℝ := min τ (1 / 4)
  have hτ'_pos : 0 < τ' := lt_min hτ_pos (by norm_num)
  have hτ'_le : τ' ≤ 1 / 4 := min_le_right _ _
  set c₁ : ℝ := α * τ' / 400000
  set c₂ : ℝ := α / (512 * ((Λ.card : ℝ) + 1))
  set ρ'_init : ℝ := min ρ_cap (min c₁ c₂ * ρ₂ / ((Γ.card : ℝ) + 1))
  have hc₁_pos : 0 < c₁ := by positivity
  have hc₂_pos : 0 < c₂ := by positivity
  have hρ'_init_pos : 0 < ρ'_init := lt_min hρ_cap (by positivity)
  obtain ⟨ρ', hρ'_lo, hρ'_hi, hreg'⟩ := exists_regular_bohrSet Γ' hρ'_init_pos
  have hρ'_pos : 0 < ρ' := by linarith
  have hρ'_rad_lo :
      min (ρ_cap / 2) (Real.exp (-10 ^ 11 * L₀ ^ 4) * ρ₂ / ((Γ.card : ℝ) + 1)) ≤ ρ' := by
    have hα_exp : Real.exp (-L₀ ^ 4) ≤ α := by
      have hα_eq : α = 4 * Real.exp (-L₀) := by
        rw [Real.exp_neg, show L₀ = Real.log (4 / α) from rfl,
          Real.exp_log (by positivity : 0 < 4 / α), inv_div]; field_simp [hα0.ne']
      have hL₀_le4 : L₀ ≤ L₀ ^ 4 := by
        simpa using pow_le_pow_right₀ hL₀_gt1.le (by norm_num : 1 ≤ 4)
      rw [hα_eq]; linarith [Real.exp_le_exp.mpr (by linarith : -L₀ ^ 4 ≤ -L₀),
        Real.exp_pos (-L₀ ^ 4)]
    have hτ'_exp : Real.exp (-6 * 10 ^ 10 * L₀ ^ 4) ≤ τ' := by
      have hτ_ge : Real.exp (-6 * 10 ^ 10 * L₀ ^ 4) ≤ τ := by
        rw [show -5 * L_ch / (1 / 4 : ℝ) = -20 * L_ch by ring] at hτ_lo
        exact (Real.exp_le_exp.mpr (by linarith)).trans hτ_lo
      have hquarter : Real.exp (-6 * 10 ^ 10 * L₀ ^ 4) ≤ 1 / 4 := by
        have h4 : (4 : ℝ) ≤ Real.exp (6 * 10 ^ 10 * L₀ ^ 4) := by
          linarith [Real.add_one_le_exp (6 * 10 ^ 10 * L₀ ^ 4), hL₀4_gt1]
        have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 4) h4
        rwa [← Real.exp_neg, show -(6 * 10 ^ 10 * L₀ ^ 4) = -6 * 10 ^ 10 * L₀ ^ 4 by ring,
          show (4 : ℝ)⁻¹ = 1 / 4 by norm_num] at hinv
      exact le_min hτ_ge hquarter
    have hc₁_ge : 2 * Real.exp (-10 ^ 11 * L₀ ^ 4) ≤ c₁ := by
      have h8e5 : (800000 : ℝ) ≤ Real.exp (800000 * L₀ ^ 4) := by
        linarith [Real.add_one_le_exp (800000 * L₀ ^ 4), hL₀4_gt1]
      have hprod : Real.exp (-L₀ ^ 4) * Real.exp (-6 * 10 ^ 10 * L₀ ^ 4) ≤ α * τ' :=
        mul_le_mul hα_exp hτ'_exp (Real.exp_pos _).le hα0.le
      rw [← Real.exp_add] at hprod
      dsimp only [c₁]; rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 400000)]
      have hexp_cmp : 800000 * Real.exp (-10 ^ 11 * L₀ ^ 4) ≤
          Real.exp (-L₀ ^ 4 + -6 * 10 ^ 10 * L₀ ^ 4) :=
        (mul_le_mul_of_nonneg_right h8e5 (Real.exp_pos _).le).trans
          ((Real.exp_add _ _).symm.trans_le (Real.exp_le_exp.mpr (by linarith)))
      linarith
    have hc₂_ge : 2 * Real.exp (-10 ^ 11 * L₀ ^ 4) ≤ c₂ := by
      have hden_pos : (0 : ℝ) < 512 * ((Λ.card : ℝ) + 1) := by positivity
      have hden_le : 1024 * ((Λ.card : ℝ) + 1) ≤ Real.exp (100 * L₀ ^ 4) := by
        have h1 : 1024 * ((Λ.card : ℝ) + 1) ≤ 3 * 10 ^ 15 * L₀ ^ 4 := by linarith
        have he2 : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
        have he60 : (3 * 10 ^ 15 : ℝ) ≤ Real.exp 60 := by
          have hp60 := pow_le_pow_left₀ zero_le_two he2.le (60 : ℕ)
          rw [← Real.exp_nat_mul] at hp60; norm_num at hp60 ⊢; linarith
        have hL_exp : L₀ ^ 4 ≤ Real.exp (L₀ ^ 4) := by
          linarith [Real.add_one_le_exp (L₀ ^ 4)]
        exact h1.trans ((mul_le_mul he60 hL_exp (by positivity) (Real.exp_pos _).le).trans
          ((Real.exp_add _ _).symm.trans_le (Real.exp_le_exp.mpr (by linarith))))
      dsimp only [c₂]; rw [le_div_iff₀ hden_pos]
      calc 2 * Real.exp (-10 ^ 11 * L₀ ^ 4) * (512 * ((Λ.card : ℝ) + 1))
          = Real.exp (-10 ^ 11 * L₀ ^ 4) * (1024 * ((Λ.card : ℝ) + 1)) := by ring
        _ ≤ Real.exp (-10 ^ 11 * L₀ ^ 4) * Real.exp (100 * L₀ ^ 4) :=
            mul_le_mul_of_nonneg_left hden_le (Real.exp_pos _).le
        _ = Real.exp (-10 ^ 11 * L₀ ^ 4 + 100 * L₀ ^ 4) := (Real.exp_add _ _).symm
        _ ≤ Real.exp (-L₀ ^ 4) := Real.exp_le_exp.mpr (by linarith)
        _ ≤ α := hα_exp
    have hmin_c : 2 * Real.exp (-10 ^ 11 * L₀ ^ 4) ≤ min c₁ c₂ := le_min hc₁_ge hc₂_ge
    have hmul : 2 * (Real.exp (-10 ^ 11 * L₀ ^ 4) * ρ₂ / ((Γ.card : ℝ) + 1)) ≤
        min c₁ c₂ * ρ₂ / ((Γ.card : ℝ) + 1) := by
      rw [← mul_div_assoc, ← mul_assoc]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hmin_c hρ₂.le) (by positivity)
    exact (half_le_min_of_two_mul_le hmul).trans hρ'_lo
  refine ⟨Γ', ρ', Finset.subset_union_left, hρ'_pos, hρ'_hi.trans (min_le_left _ _),
    hreg', hΓ'_card, hρ'_rad_lo, fun x hxB' ↦ ?_⟩
  set Φ : ZMod q → ℝ := threeSetConv B V₁ S U
  let _ : Nonempty ↥X₀ := hX₀_ne.to_subtype
  let G₂m : ZMod q → ℝ := fun z ↦
    𝔼 u : Fin m → ↥X₀, 𝔼 v : Fin m → ↥X₀,
      Φ (z + ∑ j : Fin m, (u j).1 - ∑ j : Fin m, (v j).1)
  have hG_approx : ∀ z : ZMod q, |G₂m z - Φ z| ≤ α / 64 := fun z ↦ by
    have hconst : Φ z = 𝔼 _u : Fin m → ↥X₀, 𝔼 _v : Fin m → ↥X₀, Φ z := by
      rw [Finset.expect_const Finset.univ_nonempty, Finset.expect_const Finset.univ_nonempty]
    dsimp only [G₂m]
    conv_lhs => rw [hconst]
    simp_rw [← Finset.expect_sub_distrib]
    calc |𝔼 u : Fin m → ↥X₀, 𝔼 v : Fin m → ↥X₀,
            (Φ (z + ∑ j : Fin m, (u j).1 - ∑ j : Fin m, (v j).1) - Φ z)|
        ≤ 𝔼 u : Fin m → ↥X₀,
            |𝔼 v : Fin m → ↥X₀,
              (Φ (z + ∑ j : Fin m, (u j).1 - ∑ j : Fin m, (v j).1) - Φ z)| :=
          abs_expect_le _
      _ ≤ 𝔼 u : Fin m → ↥X₀, 𝔼 v : Fin m → ↥X₀,
            |Φ (z + ∑ j : Fin m, (u j).1 - ∑ j : Fin m, (v j).1) - Φ z| :=
          Finset.expect_le_expect fun u _ ↦ abs_expect_le _
      _ ≤ 𝔼 _u : Fin m → ↥X₀, 𝔼 _v : Fin m → ↥X₀, (α / 64) :=
          Finset.expect_le_expect fun u _ ↦
            Finset.expect_le_expect fun v _ ↦ hX₀_shift u v z
      _ = α / 64 := by
          rw [Finset.expect_const Finset.univ_nonempty, Finset.expect_const Finset.univ_nonempty]
  have hwiener : (∑ r : ZMod q, ‖invDFTReal Φ r‖) ≤ 2 := by
    have hB_pos : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr (bohrSet_nonempty Γ hρ.le).card_pos
    have h1 := sum_norm_invDFTReal_threeSetConv_le B V₁ S U
    have hU2 : (U.card : ℝ) ≤ 2 * (B.card : ℝ) :=
      hU_card.trans (by
        calc 2 * α * (B.card : ℝ) ≤ 2 * 1 * (B.card : ℝ) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hα1 zero_le_two) hB_pos.le
          _ = 2 * (B.card : ℝ) := by ring)
    have hprod_le : (S.card : ℝ) * (U.card : ℝ) ≤ (2 * (B.card : ℝ)) ^ 2 := by
      calc (S.card : ℝ) * (U.card : ℝ)
          ≤ (B.card : ℝ) * (2 * (B.card : ℝ)) :=
            mul_le_mul hS_card hU2 (Nat.cast_nonneg _) hB_pos.le
        _ ≤ (2 * (B.card : ℝ)) ^ 2 := by
            have hsq : 0 ≤ (B.card : ℝ) ^ 2 := sq_nonneg _
            linarith [show (B.card : ℝ) * (2 * (B.card : ℝ)) = 2 * (B.card : ℝ) ^ 2 by ring,
              show (2 * (B.card : ℝ)) ^ 2 = 4 * (B.card : ℝ) ^ 2 by ring]
    have hsqrt_le : Real.sqrt ((S.card : ℝ) * (U.card : ℝ)) ≤ 2 * (B.card : ℝ) := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 * (B.card : ℝ))]
      exact Real.sqrt_le_sqrt hprod_le
    exact h1.trans ((div_le_iff₀ hB_pos).mpr hsqrt_le)
  set κ₂ : ℝ := c₁ / ((Γ.card : ℝ) + 1)
  have hκ₂_pos : 0 < κ₂ := by positivity
  have hκ₂_small : κ₂ ≤ (1000 * ((Γ.card : ℝ) + 1))⁻¹ := by
    dsimp only [κ₂, c₁]
    have hc₁_le : α * τ' / 400000 ≤ (1000 : ℝ)⁻¹ := by
      have hατ : α * τ' ≤ 1 * (1 / 4) := mul_le_mul hα1 hτ'_le hτ'_pos.le zero_le_one
      linarith
    calc α * τ' / 400000 / ((Γ.card : ℝ) + 1)
        ≤ (1000 : ℝ)⁻¹ / ((Γ.card : ℝ) + 1) :=
          div_le_div_of_nonneg_right hc₁_le (by positivity)
      _ = (1000 * ((Γ.card : ℝ) + 1))⁻¹ := by rw [div_eq_mul_inv, mul_inv]
  have hρ'_le_κ₂ : ρ' ≤ κ₂ * ρ₂ := by
    have h1 : ρ'_init ≤ min c₁ c₂ * ρ₂ / ((Γ.card : ℝ) + 1) := min_le_right _ _
    have h2 : min c₁ c₂ * ρ₂ / ((Γ.card : ℝ) + 1) ≤ c₁ * ρ₂ / ((Γ.card : ℝ) + 1) :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (min_le_left _ _) hρ₂.le) (by positivity)
    calc ρ' ≤ ρ'_init := hρ'_hi
      _ ≤ c₁ * ρ₂ / ((Γ.card : ℝ) + 1) := h1.trans h2
      _ = κ₂ * ρ₂ := by dsimp only [κ₂]; ring
  have hρ'_le_c₂ : ρ' ≤ c₂ := by
    have h1 : ρ'_init ≤ min c₁ c₂ * ρ₂ / ((Γ.card : ℝ) + 1) := min_le_right _ _
    have h2 : min c₁ c₂ * ρ₂ ≤ c₂ * 1 := mul_le_mul (min_le_right _ _) hρ₂_le_one hρ₂.le hc₂_pos.le
    have h3 : min c₁ c₂ * ρ₂ / ((Γ.card : ℝ) + 1) ≤ c₂ := by
      rw [div_le_iff₀ (by positivity)]
      have h1_le : (1 : ℝ) ≤ (Γ.card : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) Γ.card]
      exact h2.trans (mul_le_mul_of_nonneg_left h1_le hc₂_pos.le)
    exact hρ'_hi.trans (h1.trans h3)
  have hx_bohr2 : x ∈ bohrSet q Γ (κ₂ * ρ₂) :=
    bohrSet_mono Finset.subset_union_left hρ'_le_κ₂ hxB'
  have hphase_s : ∀ s : ZMod q, τ' ≤ ‖charAvg B₂ s‖ →
      ‖ZMod.stdAddChar (s * x) - 1‖ ≤ (3 / 1000) * α := fun s hs ↦ by
    have hreg_step :=
      norm_stdAddChar_sub_one_mul_charAvg_le Γ hρ₂ hκ₂_pos (hreg₂ κ₂ hκ₂_pos hκ₂_small) s hx_bohr2
    have hmul : ‖ZMod.stdAddChar (s * x) - 1‖ * τ' ≤ 1200 * (Γ.card : ℝ) * κ₂ :=
      (mul_le_mul_of_nonneg_left hs (norm_nonneg _)).trans hreg_step
    have h1200 : 1200 * (Γ.card : ℝ) * κ₂ ≤ (3 / 1000) * α * τ' := by
      dsimp only [κ₂, c₁]
      have hd_le : (Γ.card : ℝ) / ((Γ.card : ℝ) + 1) ≤ 1 :=
        (div_le_one (by positivity)).mpr (by linarith)
      calc 1200 * (Γ.card : ℝ) * (α * τ' / 400000 / ((Γ.card : ℝ) + 1))
          = (3 / 1000) * α * τ' * ((Γ.card : ℝ) / ((Γ.card : ℝ) + 1)) := by ring
        _ ≤ (3 / 1000) * α * τ' * 1 := mul_le_mul_of_nonneg_left hd_le (by positivity)
        _ = (3 / 1000) * α * τ' := mul_one _
    exact le_of_mul_le_mul_right (hmul.trans h1200) hτ'_pos
  have hmode_bound : ∀ r : ZMod q,
      ‖charAvg X₀ r‖ ^ (2 * m) * ‖ZMod.stdAddChar (-(r * x)) - 1‖ ≤ α / 128 := fun r ↦ by
    rw [norm_stdAddChar_neg_sub_one]
    by_cases hsmall : ‖charAvg X₀ r‖ ≤ 1 / 2
    · have hpow : ‖charAvg X₀ r‖ ^ (2 * m) ≤ (1 / 2 : ℝ) ^ (2 * m) :=
        pow_le_pow_left₀ (norm_nonneg _) hsmall (2 * m)
      have hchar2 : ‖ZMod.stdAddChar (r * x) - 1‖ ≤ 2 := by
        calc ‖ZMod.stdAddChar (r * x) - 1‖
            ≤ ‖ZMod.stdAddChar (r * x)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
          _ = 2 := by rw [ZMod.stdAddChar_apply, Circle.norm_coe, norm_one]; norm_num
      calc ‖charAvg X₀ r‖ ^ (2 * m) * ‖ZMod.stdAddChar (r * x) - 1‖
          ≤ (1 / 2 : ℝ) ^ (2 * m) * 2 :=
            mul_le_mul hpow hchar2 (norm_nonneg _) (by positivity)
        _ ≤ (α / 512) * 2 := mul_le_mul_of_nonneg_right hhalf_pow zero_le_two
        _ ≤ α / 128 := by linarith
    · push Not at hsmall
      have hpow1 : ‖charAvg X₀ r‖ ^ (2 * m) ≤ 1 :=
        pow_le_one₀ (norm_nonneg _) (norm_charAvg_le_one X₀ r)
      have hphase_r : ‖ZMod.stdAddChar (r * x) - 1‖ ≤ α / 128 := by
        by_cases hrΔ : r ∈ Finset.univ.filter fun r' : ZMod q ↦
            (1 / 4 : ℝ) ≤ ‖charAvg X₀ r' - charAvg B₂ r'‖
        · obtain ⟨s, σ, hs_tau, hσ_mem, rfl⟩ := hchang r hrΔ
          have h1 := norm_stdAddChar_add_sub_one_le (s * x)
            ((∑ a ∈ Λ, (σ a : ZMod q) * a) * x)
          rw [← add_mul] at h1
          have h2 := norm_stdAddChar_sum_sub_one_le Λ hσ_mem x
          have hs_bd := hphase_s s ((min_le_left _ _).trans hs_tau)
          have hΛ_bd : (∑ a ∈ Λ, ‖ZMod.stdAddChar (a * x) - 1‖) ≤ α / 512 := by
            have hall : ∀ a ∈ Λ, ‖ZMod.stdAddChar (a * x) - 1‖ ≤ c₂ := fun a ha ↦
              (mem_bohrSet.mp hxB' a (Finset.mem_union_right Γ ha)).trans hρ'_le_c₂
            calc (∑ a ∈ Λ, ‖ZMod.stdAddChar (a * x) - 1‖)
                ≤ ∑ _a ∈ Λ, c₂ := Finset.sum_le_sum hall
              _ = (Λ.card : ℝ) * (α / (512 * ((Λ.card : ℝ) + 1))) := by
                  simp only [Finset.sum_const, nsmul_eq_mul, c₂]
              _ = (α / 512) * ((Λ.card : ℝ) / ((Λ.card : ℝ) + 1)) := by
                  have hne : ((Λ.card : ℝ) + 1) ≠ 0 := by positivity
                  field_simp [hne]
              _ ≤ (α / 512) * 1 := mul_le_mul_of_nonneg_left
                  ((div_le_one (by positivity)).mpr (by linarith)) (by positivity)
              _ = α / 512 := mul_one _
          linarith
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hrΔ
          have hB₂_gt : τ' ≤ ‖charAvg B₂ r‖ := by
            have htri : ‖charAvg X₀ r‖ ≤ ‖charAvg X₀ r - charAvg B₂ r‖ + ‖charAvg B₂ r‖ := by
              simpa using norm_add_le (charAvg X₀ r - charAvg B₂ r) (charAvg B₂ r)
            linarith
          exact (hphase_s r hB₂_gt).trans (by linarith)
      calc ‖charAvg X₀ r‖ ^ (2 * m) * ‖ZMod.stdAddChar (r * x) - 1‖
          ≤ 1 * (α / 128) := mul_le_mul hpow1 hphase_r (norm_nonneg _) zero_le_one
        _ = α / 128 := one_mul _
  have hG_diff : |G₂m x - G₂m 0| ≤ α / 64 := by
    have hfx := ofReal_expect_symm_shift_eq_sum hX₀_ne m Φ x
    have hf0 := ofReal_expect_symm_shift_eq_sum hX₀_ne m Φ 0
    have hsub_c : (((G₂m x - G₂m 0 : ℝ) : ℂ)) =
        ∑ r : ZMod q,
          invDFTReal Φ r * ((‖charAvg X₀ r‖ ^ (2 * m) : ℝ) : ℂ) *
            (ZMod.stdAddChar (-(r * x)) - 1) := by
      rw [Complex.ofReal_sub, hfx, hf0, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp [mul_sub]
    have hnorm_eq : |G₂m x - G₂m 0| = ‖((G₂m x - G₂m 0 : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm_eq, hsub_c]
    calc ‖∑ r : ZMod q,
            invDFTReal Φ r * ((‖charAvg X₀ r‖ ^ (2 * m) : ℝ) : ℂ) *
              (ZMod.stdAddChar (-(r * x)) - 1)‖
        ≤ ∑ r : ZMod q,
            ‖invDFTReal Φ r * ((‖charAvg X₀ r‖ ^ (2 * m) : ℝ) : ℂ) *
              (ZMod.stdAddChar (-(r * x)) - 1)‖ := norm_sum_le _ _
      _ = ∑ r : ZMod q,
            ‖invDFTReal Φ r‖ *
              (‖charAvg X₀ r‖ ^ (2 * m) * ‖ZMod.stdAddChar (-(r * x)) - 1‖) := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_assoc]
      _ ≤ ∑ r : ZMod q, ‖invDFTReal Φ r‖ * (α / 128) :=
          Finset.sum_le_sum fun r _ ↦
            mul_le_mul_of_nonneg_left (hmode_bound r) (norm_nonneg _)
      _ = (∑ r : ZMod q, ‖invDFTReal Φ r‖) * (α / 128) := (Finset.sum_mul _ _ _).symm
      _ ≤ 2 * (α / 128) := mul_le_mul_of_nonneg_right hwiener (by positivity)
      _ = α / 64 := by ring
  have hgx := abs_le.mp (hG_approx x)
  have hg0 := abs_le.mp (hG_approx 0)
  have hgd := abs_le.mp hG_diff
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end IteratedFourierSmoothing

end ZMod
