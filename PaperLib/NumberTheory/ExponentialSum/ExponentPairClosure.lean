module

public import PaperLib.NumberTheory.ExponentialSum.ExponentPair

import PaperLib.NumberTheory.ExponentialSum.HigherDeriv
import PaperLib.NumberTheory.ExponentialSum.VanDerCorput
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Topology.Order.IntermediateValue

/-!
# Finite-Order Monomial Phases and Process A Closure

Finite-order Graham--Kolesnik monomial phases (`CircleMethod.HasMonomialScaleOrder`), smooth
exponent pairs (`CircleMethod.IsSmoothExponentPair`) with base pairs $(0, 1)$ and $(1/2, 1/2)$,
and Weyl differencing closure (`CircleMethod.IsSmoothExponentPair.processA`), all proved under
standard Lean axioms.

## Main declarations

- `CircleMethod.HasMonomialScaleOrder`, `CircleMethod.hasMonomialScaleOrder_def`,
  `CircleMethod.hasMonomialScaleOrder_iff`, `CircleMethod.HasMonomialScaleOrder.mono`,
  `CircleMethod.HasMonomialScaleOrder.mono_order`,
  `CircleMethod.HasMonomialSmoothScale.hasMonomialScaleOrder`,
  `CircleMethod.hasMonomialScaleOrder_log`, `CircleMethod.hasMonomialScaleOrder_const_mul_rpow`,
  `CircleMethod.not_hasMonomialScaleOrder_const`.
- `CircleMethod.IsSmoothExponentPair`, `CircleMethod.isSmoothExponentPair_def`,
  `CircleMethod.isSmoothExponentPair_iff`, `CircleMethod.IsSmoothExponentPair.to_isExponentPair`,
  `CircleMethod.isSmoothExponentPair_zero_one`, `CircleMethod.isSmoothExponentPair_half_half`,
  `CircleMethod.not_isSmoothExponentPair_neg`,
  `CircleMethod.norm_sum_stdExp_le_inv_of_hasMonomialScaleOrder`.
- `CircleMethod.IsSmoothExponentPair.processA`.
-/

public section

open scoped ContDiff

namespace CircleMethod

section MonomialScaleOrder

/-- Finite-order Graham--Kolesnik $s$-monomial phase condition of order $P$ on $[B, B + h]$. -/
def HasMonomialScaleOrder (P : ℕ) (g : ℝ → ℝ) (B h s A ε : ℝ) : Prop :=
  0 < s ∧ ContDiffOn ℝ ⊤ g (Set.Icc B (B + h)) ∧
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      ∀ p : ℕ, p < P → ∀ x ∈ Set.Icc B (B + h),
        |iteratedDeriv (p + 1) g x -
            σ * (-1 : ℝ) ^ p * (∏ i ∈ Finset.range p, (s + (i : ℝ))) *
              (A * B ^ s) * x ^ (-(s + (p : ℝ)))| ≤
          ε * (∏ i ∈ Finset.range p, (s + (i : ℝ))) * (A * B ^ s) * x ^ (-(s + (p : ℝ)))

/-- Definitional equality for `CircleMethod.HasMonomialScaleOrder`. -/
theorem hasMonomialScaleOrder_def (P : ℕ) (g : ℝ → ℝ) (B h s A ε : ℝ) :
    HasMonomialScaleOrder P g B h s A ε =
      (0 < s ∧ ContDiffOn ℝ ⊤ g (Set.Icc B (B + h)) ∧
        ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
          ∀ p : ℕ, p < P → ∀ x ∈ Set.Icc B (B + h),
            |iteratedDeriv (p + 1) g x -
                σ * (-1 : ℝ) ^ p * (∏ i ∈ Finset.range p, (s + (i : ℝ))) *
                  (A * B ^ s) * x ^ (-(s + (p : ℝ)))| ≤
              ε * (∏ i ∈ Finset.range p, (s + (i : ℝ))) * (A * B ^ s) *
                x ^ (-(s + (p : ℝ)))) := by rfl

/-- Unfolding equivalence for `CircleMethod.HasMonomialScaleOrder`. -/
@[simp, grind =]
theorem hasMonomialScaleOrder_iff {P : ℕ} {g : ℝ → ℝ} {B h s A ε : ℝ} :
    HasMonomialScaleOrder P g B h s A ε ↔
      0 < s ∧ ContDiffOn ℝ ⊤ g (Set.Icc B (B + h)) ∧
        ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
          ∀ p : ℕ, p < P → ∀ x ∈ Set.Icc B (B + h),
            |iteratedDeriv (p + 1) g x -
                σ * (-1 : ℝ) ^ p * (∏ i ∈ Finset.range p, (s + (i : ℝ))) *
                  (A * B ^ s) * x ^ (-(s + (p : ℝ)))| ≤
              ε * (∏ i ∈ Finset.range p, (s + (i : ℝ))) * (A * B ^ s) *
                x ^ (-(s + (p : ℝ))) := by exact Iff.rfl

/-- Monotonicity of `CircleMethod.HasMonomialScaleOrder` in $\varepsilon$. -/
theorem HasMonomialScaleOrder.mono {P : ℕ} {g : ℝ → ℝ} {B h s A ε₁ ε₂ : ℝ}
    (hB : 0 < B) (hA : 0 ≤ A) (hle : ε₁ ≤ ε₂) (hg : HasMonomialScaleOrder P g B h s A ε₁) :
    HasMonomialScaleOrder P g B h s A ε₂ := by
  rcases hasMonomialScaleOrder_iff.mp hg with ⟨hs, hcd, σ, hσ, hbd⟩
  refine hasMonomialScaleOrder_iff.mpr ⟨hs, hcd, σ, hσ, fun p hp x hx ↦ (hbd p hp x hx).trans ?_⟩
  have hx_pos : 0 < x := lt_of_lt_of_le hB hx.1
  have hprod_nn : 0 ≤ ∏ i ∈ Finset.range p, (s + (i : ℝ)) :=
    Finset.prod_nonneg fun i _ ↦ by positivity
  have : 0 ≤ (∏ i ∈ Finset.range p, (s + (i : ℝ))) * (A * B ^ s) * x ^ (-(s + (p : ℝ))) := by
    positivity
  nlinarith

/-- Monotonicity of `CircleMethod.HasMonomialScaleOrder` in the derivative order $P$. -/
theorem HasMonomialScaleOrder.mono_order {P₁ P₂ : ℕ} {g : ℝ → ℝ} {B h s A ε : ℝ}
    (hle : P₁ ≤ P₂) (hg : HasMonomialScaleOrder P₂ g B h s A ε) :
    HasMonomialScaleOrder P₁ g B h s A ε := by
  rcases hasMonomialScaleOrder_iff.mp hg with ⟨hs, hcd, σ, hσ, hbd⟩
  exact hasMonomialScaleOrder_iff.mpr ⟨hs, hcd, σ, hσ, fun p hp ↦ hbd p (lt_of_lt_of_le hp hle)⟩

/-- Every infinite-order $s$-monomial phase satisfies `CircleMethod.HasMonomialScaleOrder P`. -/
theorem HasMonomialSmoothScale.hasMonomialScaleOrder (P : ℕ) {g : ℝ → ℝ} {B h s A ε : ℝ}
    (hg : HasMonomialSmoothScale g B h s A ε) : HasMonomialScaleOrder P g B h s A ε := by
  rcases hasMonomialSmoothScale_iff.mp hg with ⟨hs, hcd, σ, hσ, hbd⟩
  exact hasMonomialScaleOrder_iff.mpr ⟨hs, hcd, σ, hσ, fun p _ ↦ hbd p⟩

/-- Positive witness: $\log x$ on $[B, B + h]$ ($B > 0$) satisfies order-$P$ monomial scaling. -/
theorem hasMonomialScaleOrder_log (P : ℕ) {B h ε : ℝ} (hB : 0 < B) (hε : 0 ≤ ε) :
    HasMonomialScaleOrder P Real.log B h 1 B⁻¹ ε :=
  (hasMonomialSmoothScale_log hB hε).hasMonomialScaleOrder P

/-- Positive power-phase witness: $c x^\theta$ ($0 < \theta < 1$) satisfies order-$P$ scaling. -/
theorem hasMonomialScaleOrder_const_mul_rpow (P : ℕ) {c θ B h ε : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hc : c ≠ 0) (hB : 0 < B) (hε : 0 ≤ ε) :
    HasMonomialScaleOrder P (fun x ↦ c * x ^ θ) B h (1 - θ) (|c| * θ * B ^ (θ - 1)) ε :=
  (hasMonomialSmoothScale_const_mul_rpow hθ0 hθ1 hc hB hε).hasMonomialScaleOrder P

/-- Negative witness: for $P \ge 1$, no constant phase satisfies order-$P$ monomial scaling. -/
theorem not_hasMonomialScaleOrder_const {P : ℕ} (hP : 1 ≤ P) {B h s A ε c : ℝ}
    (hB : 0 < B) (hh : 0 ≤ h) (hA : 0 < A) (hε1 : ε < 1) :
    ¬ HasMonomialScaleOrder P (fun _ ↦ c) B h s A ε := by
  intro hmon
  rcases hasMonomialScaleOrder_iff.mp hmon with ⟨hs, _, σ, hσ, hbd⟩
  have hp0 := hbd 0 hP B ⟨le_rfl, by linarith⟩
  simp only [zero_add, pow_zero, Finset.range_zero, Finset.prod_empty, mul_one, Nat.cast_zero,
    add_zero, show iteratedDeriv 1 (fun _ : ℝ ↦ c) B = 0 by simp [iteratedDeriv_succ], zero_sub,
    abs_neg] at hp0
  have hσ_abs : |σ| = 1 := by rcases hσ with rfl | rfl <;> simp
  have hBpow : B ^ s * B ^ (-s) = 1 := by rw [← Real.rpow_add hB, add_neg_cancel, Real.rpow_zero]
  rw [mul_assoc σ (A * B ^ s), abs_mul, hσ_abs, one_mul,
    abs_of_pos (by positivity : 0 < A * B ^ s * B ^ (-s)), mul_assoc _ (B ^ s), hBpow, mul_one,
    mul_assoc _ _ (B ^ (-s)), mul_assoc _ (B ^ s), hBpow, mul_one] at hp0
  nlinarith

end MonomialScaleOrder

section SmoothExponentPair

/-- Finite-order Graham--Kolesnik smooth exponent pair predicate. -/
def IsSmoothExponentPair (κ lam : ℝ) : Prop :=
  0 ≤ κ ∧ κ ≤ 1 / 2 ∧ 1 / 2 ≤ lam ∧ lam ≤ 1 ∧
    ∀ s : ℝ, 0 < s →
      ∃ P : ℕ, ∃ ε : ℝ, 0 < ε ∧ ε < 1 / 2 ∧
        ∃ C : ℝ, 0 < C ∧ ∀ (B h A : ℝ) (g : ℝ → ℝ),
          1 ≤ B → 1 ≤ h → h ≤ B → 0 < A → HasMonomialScaleOrder P g B h s A ε →
            ‖∑ n ∈ Finset.Ioc ⌊B⌋₊ ⌊B + h⌋₊, stdExp (g n)‖ ≤ C * (A ^ κ * B ^ lam + A⁻¹)

/-- Definitional equality for `CircleMethod.IsSmoothExponentPair`. -/
theorem isSmoothExponentPair_def (κ lam : ℝ) :
    IsSmoothExponentPair κ lam =
      (0 ≤ κ ∧ κ ≤ 1 / 2 ∧ 1 / 2 ≤ lam ∧ lam ≤ 1 ∧
        ∀ s : ℝ, 0 < s →
          ∃ P : ℕ, ∃ ε : ℝ, 0 < ε ∧ ε < 1 / 2 ∧
            ∃ C : ℝ, 0 < C ∧ ∀ (B h A : ℝ) (g : ℝ → ℝ),
              1 ≤ B → 1 ≤ h → h ≤ B → 0 < A → HasMonomialScaleOrder P g B h s A ε →
                ‖∑ n ∈ Finset.Ioc ⌊B⌋₊ ⌊B + h⌋₊, stdExp (g n)‖ ≤
                  C * (A ^ κ * B ^ lam + A⁻¹)) := by rfl

/-- Unfolding equivalence for `CircleMethod.IsSmoothExponentPair`. -/
@[simp, grind =]
theorem isSmoothExponentPair_iff {κ lam : ℝ} :
    IsSmoothExponentPair κ lam ↔
      0 ≤ κ ∧ κ ≤ 1 / 2 ∧ 1 / 2 ≤ lam ∧ lam ≤ 1 ∧
        ∀ s : ℝ, 0 < s →
          ∃ P : ℕ, ∃ ε : ℝ, 0 < ε ∧ ε < 1 / 2 ∧
            ∃ C : ℝ, 0 < C ∧ ∀ (B h A : ℝ) (g : ℝ → ℝ),
              1 ≤ B → 1 ≤ h → h ≤ B → 0 < A → HasMonomialScaleOrder P g B h s A ε →
                ‖∑ n ∈ Finset.Ioc ⌊B⌋₊ ⌊B + h⌋₊, stdExp (g n)‖ ≤
                  C * (A ^ κ * B ^ lam + A⁻¹) := by exact Iff.rfl

/-- Bridge from `CircleMethod.IsSmoothExponentPair` to `CircleMethod.IsExponentPair`. -/
theorem IsSmoothExponentPair.to_isExponentPair {κ lam : ℝ}
    (h : IsSmoothExponentPair κ lam) : IsExponentPair κ lam := by
  rcases isSmoothExponentPair_iff.mp h with ⟨hκ0, hκ1, hlam0, hlam1, hmain⟩
  refine isExponentPair_iff.mpr ⟨hκ0, hκ1, hlam0, hlam1, fun s hs ↦ ?_⟩
  obtain ⟨P, ε, hε0, hε1, C, hC0, hbd⟩ := hmain s hs
  exact ⟨ε, hε0, hε1, C, hC0, fun B h A g hB hh1 hhB hA hg ↦
    hbd B h A g hB hh1 hhB hA (hg.hasMonomialScaleOrder P)⟩

/-- Positive witness for `CircleMethod.IsSmoothExponentPair`: the trivial pair $(0, 1)$. -/
theorem isSmoothExponentPair_zero_one : IsSmoothExponentPair 0 1 := by
  rw [isSmoothExponentPair_iff]
  refine ⟨le_rfl, by norm_num, by norm_num, le_rfl,
    fun _ _ ↦ ⟨0, 1 / 4, by norm_num, by norm_num, 2, two_pos, fun B h A g hB _ hhB hA _ ↦ ?_⟩⟩
  have htriv : ‖∑ n ∈ Finset.Ioc ⌊B⌋₊ ⌊B + h⌋₊, stdExp (g n)‖ ≤ 2 * B := by
    refine (norm_sum_le _ _).trans ?_
    simp only [norm_stdExp, Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul, mul_one]
    linarith [Nat.floor_le (show 0 ≤ B + h by linarith),
      (Nat.cast_le (α := ℝ)).mpr (Nat.sub_le ⌊B + h⌋₊ ⌊B⌋₊)]
  calc ‖∑ n ∈ Finset.Ioc ⌊B⌋₊ ⌊B + h⌋₊, stdExp (g n)‖ ≤ 2 * B := htriv
    _ ≤ 2 * (A ^ (0 : ℝ) * B ^ (1 : ℝ) + A⁻¹) := by
        rw [Real.rpow_zero, Real.rpow_one, one_mul]; linarith [inv_nonneg.mpr hA.le]

private lemma const_sign_of_continuousOn_Ioo {a b L U : ℝ} {f : ℝ → ℝ}
    (hab : a < b) (hL : 0 < L) (hf : ContinuousOn f (Set.Ioo a b))
    (hbd : ∀ x ∈ Set.Ioo a b, L ≤ |f x| ∧ |f x| ≤ U) :
    (∀ x ∈ Set.Ioo a b, L ≤ f x ∧ f x ≤ U) ∨ (∀ x ∈ Set.Ioo a b, -U ≤ f x ∧ f x ≤ -L) := by
  have hne : ∀ x ∈ Set.Ioo a b, f x ≠ 0 := fun x hx hz ↦ by
    have := (hbd x hx).1; rw [hz, abs_zero] at this; linarith
  set x₀ : ℝ := (a + b) / 2
  have hx₀ : x₀ ∈ Set.Ioo a b := ⟨by dsimp [x₀]; linarith, by dsimp [x₀]; linarith⟩
  have hsame : ∀ x ∈ Set.Ioo a b, 0 < f x * f x₀ := fun x hx ↦ by
    by_contra! hle
    have hlt : f x * f x₀ < 0 := lt_of_le_of_ne hle (mul_ne_zero (hne x hx) (hne x₀ hx₀))
    have hsub : Set.uIcc x x₀ ⊆ Set.Ioo a b := Set.ordConnected_Ioo.uIcc_subset hx hx₀
    have h0 : (0 : ℝ) ∈ Set.uIcc (f x) (f x₀) := by
      rcases mul_neg_iff.mp hlt with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Set.mem_uIcc.mpr (Or.inr ⟨h2.le, h1.le⟩)
      · exact Set.mem_uIcc.mpr (Or.inl ⟨h1.le, h2.le⟩)
    obtain ⟨z, hz, hz0⟩ := intermediate_value_uIcc (hf.mono hsub) h0
    exact hne z (hsub hz) hz0
  rcases lt_or_gt_of_ne (hne x₀ hx₀) with hneg | hpos
  · refine Or.inr fun x hx ↦ ?_
    have hfx := (mul_pos_iff.mp (hsame x hx)).resolve_left fun h ↦ by linarith [h.2]
    have hb := hbd x hx; rw [abs_of_neg hfx.1] at hb; exact ⟨by linarith, by linarith⟩
  · refine Or.inl fun x hx ↦ ?_
    have hfx := (mul_pos_iff.mp (hsame x hx)).resolve_right fun h ↦ by linarith [h.2]
    have hb := hbd x hx; rwa [abs_of_pos hfx.1] at hb

private lemma hasMonomialScaleOrder_deriv_bounds {P : ℕ} {g : ℝ → ℝ} {B h s A ε : ℝ}
    (hB : 0 < B) (hhB : h ≤ B) (hA : 0 ≤ A) (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (hg : HasMonomialScaleOrder P g B h s A ε) {p : ℕ} (hp : p < P) :
    let pv := ∏ i ∈ Finset.range p, (s + (i : ℝ))
    ∀ x ∈ Set.Icc B (B + h),
      (1 - ε) * (2 : ℝ) ^ (-(s + (p : ℝ))) * pv * (A * B ^ (-(p : ℝ))) ≤
          |iteratedDeriv (p + 1) g x| ∧
        |iteratedDeriv (p + 1) g x| ≤ (1 + ε) * pv * (A * B ^ (-(p : ℝ))) := by
  intro pv x hx
  rcases hasMonomialScaleOrder_iff.mp hg with ⟨hs, _, σ, hσ, hbd⟩
  have hx_pos : 0 < x := lt_of_lt_of_le hB hx.1
  have hpv_pos : 0 < pv := Finset.prod_pos fun i _ ↦ by positivity
  let M : ℝ := pv * (A * B ^ s) * x ^ (-(s + (p : ℝ)))
  have hσ_abs : |σ * (-1 : ℝ) ^ p| = 1 := by
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one]; rcases hσ with rfl | rfl <;> simp
  have hmain_abs : |σ * (-1 : ℝ) ^ p * pv * (A * B ^ s) * x ^ (-(s + (p : ℝ)))| = M := by
    rw [show σ * (-1 : ℝ) ^ p * pv * (A * B ^ s) * x ^ (-(s + (p : ℝ))) =
      (σ * (-1 : ℝ) ^ p) * M by dsimp [M]; ring, abs_mul, hσ_abs, one_mul,
      abs_of_nonneg (by positivity : 0 ≤ M)]
  have hp_bd := hbd p hp x hx
  have htri_lo : (1 - ε) * M ≤ |iteratedDeriv (p + 1) g x| := by
    have h1 := abs_sub_abs_le_abs_sub
      (σ * (-1 : ℝ) ^ p * pv * (A * B ^ s) * x ^ (-(s + (p : ℝ)))) (iteratedDeriv (p + 1) g x)
    rw [abs_sub_comm] at hp_bd; dsimp [M] at *; linarith [h1.trans hp_bd, hmain_abs]
  have htri_hi : |iteratedDeriv (p + 1) g x| ≤ (1 + ε) * M := by
    have h1 := abs_sub_abs_le_abs_sub (iteratedDeriv (p + 1) g x)
      (σ * (-1 : ℝ) ^ p * pv * (A * B ^ s) * x ^ (-(s + (p : ℝ))))
    dsimp [M] at *; linarith [h1.trans hp_bd, hmain_abs]
  have hexp_neg : -(s + (p : ℝ)) ≤ 0 := by linarith [Nat.cast_nonneg (α := ℝ) p]
  have hx_lo : (2 : ℝ) ^ (-(s + (p : ℝ))) * B ^ (-(s + (p : ℝ))) ≤ x ^ (-(s + (p : ℝ))) := by
    rw [← Real.mul_rpow zero_le_two hB.le]
    exact Real.rpow_le_rpow_of_nonpos hx_pos (by linarith [hx.2, hhB]) hexp_neg
  have hx_hi : x ^ (-(s + (p : ℝ))) ≤ B ^ (-(s + (p : ℝ))) :=
    Real.rpow_le_rpow_of_nonpos hB hx.1 hexp_neg
  have hBp : B ^ s * B ^ (-(s + (p : ℝ))) = B ^ (-(p : ℝ)) := by
    rw [← Real.rpow_add hB]; congr 1; ring
  refine ⟨le_trans ?_ htri_lo, htri_hi.trans ?_⟩
  · calc (1 - ε) * (2 : ℝ) ^ (-(s + (p : ℝ))) * pv * (A * B ^ (-(p : ℝ)))
        = (1 - ε) * (pv * (A * (B ^ s * B ^ (-(s + (p : ℝ))))) * (2 : ℝ) ^ (-(s + (p : ℝ)))) := by
          rw [hBp]; ring
      _ = (1 - ε) * (pv * (A * B ^ s) * ((2 : ℝ) ^ (-(s + (p : ℝ))) * B ^ (-(s + (p : ℝ))))) := by
          ring
      _ ≤ (1 - ε) * M := by dsimp [M]; gcongr
  · calc (1 + ε) * M ≤ (1 + ε) * (pv * (A * B ^ s) * B ^ (-(s + (p : ℝ)))) := by
          dsimp [M]; gcongr
      _ = (1 + ε) * pv * (A * B ^ (-(p : ℝ))) := by rw [mul_assoc, mul_assoc _ _ (B ^ _), hBp]; ring

/-- Small-derivative Kusmin--Landau bound for any order-$2$ $s$-monomial phase on $[B, B + h]$. -/
theorem norm_sum_stdExp_le_inv_of_hasMonomialScaleOrder {P : ℕ} (hP : 2 ≤ P)
    {g : ℝ → ℝ} {B h s A ε : ℝ} (hB : 1 ≤ B) (hh1 : 1 ≤ h) (hhB : h ≤ B) (hA : 0 < A)
    (hε0 : 0 ≤ ε) (hε1 : ε < 1) (hA_small : (1 + ε) * A ≤ 1 / 4)
    (hg : HasMonomialScaleOrder P g B h s A ε) :
    ‖∑ n ∈ Finset.Ioc ⌊B⌋₊ ⌊B + h⌋₊, stdExp (g n)‖ ≤ ((2 : ℝ) ^ s / (1 - ε) + 3) * A⁻¹ := by
  rcases hasMonomialScaleOrder_iff.mp hg with ⟨hs, hcd, _⟩
  set M₀ : ℕ := ⌊B⌋₊; set N : ℕ := ⌊B + h⌋₊; set M : ℕ := M₀ + 1
  have hinv_ge4 : (4 : ℝ) ≤ A⁻¹ := by
    rw [show (4 : ℝ) = (1 / 4 : ℝ)⁻¹ by norm_num]
    exact (inv_le_inv₀ (by norm_num) hA).mpr (by nlinarith)
  by_cases hMN : N ≤ M + 2
  · have htriv : ‖∑ n ∈ Finset.Ioc M₀ N, stdExp (g n)‖ ≤ 3 := by
      refine (norm_sum_le _ _).trans ?_
      simp only [norm_stdExp, Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul, mul_one]
      exact_mod_cast (show N - M₀ ≤ 3 by dsimp [M] at hMN; omega)
    have hpos : 0 ≤ (2 : ℝ) ^ s / (1 - ε) := div_nonneg (by positivity) (by linarith)
    nlinarith [inv_nonneg.mpr hA.le]
  push Not at hMN
  have hB_pos : 0 < B := by linarith
  have hsub_Icc : Set.Icc (M : ℝ) (N : ℝ) ⊆ Set.Icc B (B + h) := Set.Icc_subset_Icc
    (by dsimp [M, M₀]; push_cast; exact (Nat.lt_floor_add_one B).le) (Nat.floor_le (by linarith))
  have hMN_lt : (M : ℝ) < (N : ℝ) := by exact_mod_cast (show M < N by omega)
  have hd1_bd := hasMonomialScaleOrder_deriv_bounds hB_pos hhB hA.le hε0 hε1 hg (p := 0) (by omega)
  have hd2_bd := hasMonomialScaleOrder_deriv_bounds hB_pos hhB hA.le hε0 hε1 hg (p := 1) (by omega)
  simp only [Finset.range_zero, Finset.prod_empty, mul_one, Nat.cast_zero, add_zero, neg_zero,
    Real.rpow_zero, zero_add, Finset.range_one, Finset.prod_singleton, Nat.cast_one,
    Real.rpow_neg_one] at hd1_bd hd2_bd
  let lam1 : ℝ := (1 - ε) * (2 : ℝ) ^ (-s) * A
  let lam2 : ℝ := (1 - ε) * (2 : ℝ) ^ (-(s + 1)) * s * (A * B⁻¹)
  have hlam1_pos : 0 < lam1 := by positivity
  have hlam2_pos : 0 < lam2 := by positivity
  have hcd_Ioo : ContDiffOn ℝ ⊤ g (Set.Ioo (M : ℝ) (N : ℝ)) :=
    hcd.mono (Set.Ioo_subset_Icc_self.trans hsub_Icc)
  have hdg_cd : ContDiffOn ℝ ⊤ (deriv g) (Set.Ioo (M : ℝ) (N : ℝ)) :=
    hcd_Ioo.deriv_of_isOpen isOpen_Ioo (by simp)
  have hdg2_cd : ContDiffOn ℝ ⊤ (deriv (deriv g)) (Set.Ioo (M : ℝ) (N : ℝ)) :=
    hdg_cd.deriv_of_isOpen isOpen_Ioo (by simp)
  have hd1_sign := const_sign_of_continuousOn_Ioo hMN_lt hlam1_pos hdg_cd.continuousOn
    fun x hx ↦ by
      simpa only [iteratedDeriv_one] using hd1_bd x (hsub_Icc (Set.Ioo_subset_Icc_self hx))
  have hd2_sign := const_sign_of_continuousOn_Ioo hMN_lt hlam2_pos hdg2_cd.continuousOn
    fun x hx ↦ by
      simpa only [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_zero] using
        hd2_bd x (hsub_Icc (Set.Ioo_subset_Icc_self hx))
  have hsub_oo : ∀ n ∈ Finset.Ico (M + 1) N,
      Set.Ioo (n : ℝ) ((n + 1 : ℕ) : ℝ) ⊆ Set.Ioo (M : ℝ) (N : ℝ) := fun n hn x hx ↦ by
    have hn' := Finset.mem_Ico.mp hn
    exact ⟨lt_trans (by exact_mod_cast (show M < n by omega)) hx.1,
      lt_of_lt_of_le hx.2 (by exact_mod_cast (show n + 1 ≤ N by omega))⟩
  have hΔ_mvt : ∀ n ∈ Finset.Ico (M + 1) N,
      ∃ ξ ∈ Set.Ioo (n : ℝ) ((n + 1 : ℕ) : ℝ), g ((n + 1 : ℕ) : ℝ) - g (n : ℝ) = deriv g ξ := by
    intro n hn; have hn' := Finset.mem_Ico.mp hn
    have hsub_cc : Set.Icc (n : ℝ) ((n + 1 : ℕ) : ℝ) ⊆ Set.Icc (M : ℝ) (N : ℝ) :=
      Set.Icc_subset_Icc (by exact_mod_cast (show M ≤ n by omega))
        (by exact_mod_cast (show n + 1 ≤ N by omega))
    obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope g (by exact_mod_cast Nat.lt_succ_self n)
      (hcd.continuousOn.mono (hsub_cc.trans hsub_Icc))
      ((hcd_Ioo.differentiableOn (by simp)).mono (hsub_oo n hn))
    rw [show ((n + 1 : ℕ) : ℝ) - (n : ℝ) = 1 by push_cast; ring, div_one] at hslope
    exact ⟨ξ, hξ, hslope.symm⟩
  have hmono_Δ :
      (∀ n₁ ∈ Finset.Ico (M + 1) N, ∀ n₂ ∈ Finset.Ico (M + 1) N, n₁ ≤ n₂ →
          g ((n₁ + 1 : ℕ) : ℝ) - g (n₁ : ℝ) ≤ g ((n₂ + 1 : ℕ) : ℝ) - g (n₂ : ℝ)) ∨
        (∀ n₁ ∈ Finset.Ico (M + 1) N, ∀ n₂ ∈ Finset.Ico (M + 1) N, n₁ ≤ n₂ →
          g ((n₂ + 1 : ℕ) : ℝ) - g (n₂ : ℝ) ≤ g ((n₁ + 1 : ℕ) : ℝ) - g (n₁ : ℝ)) := by
    have hdg_diff : DifferentiableOn ℝ (deriv g) (interior (Set.Ioo (M : ℝ) (N : ℝ))) :=
      (hdg_cd.differentiableOn (by simp)).mono interior_subset
    have hm_pair : ∀ {n₁ n₂}, n₁ ∈ Finset.Ico (M + 1) N → n₂ ∈ Finset.Ico (M + 1) N → n₁ < n₂ →
        ∃ ξ₁ ∈ Set.Ioo (M : ℝ) (N : ℝ), ∃ ξ₂ ∈ Set.Ioo (M : ℝ) (N : ℝ), ξ₁ ≤ ξ₂ ∧
          g ((n₁ + 1 : ℕ) : ℝ) - g (n₁ : ℝ) = deriv g ξ₁ ∧
          g ((n₂ + 1 : ℕ) : ℝ) - g (n₂ : ℝ) = deriv g ξ₂ := fun hn₁ hn₂ hlt ↦ by
      obtain ⟨ξ₁, hξ₁, e1⟩ := hΔ_mvt _ hn₁; obtain ⟨ξ₂, hξ₂, e2⟩ := hΔ_mvt _ hn₂
      exact ⟨ξ₁, hsub_oo _ hn₁ hξ₁, ξ₂, hsub_oo _ hn₂ hξ₂,
        le_trans hξ₁.2.le (le_trans (by exact_mod_cast Nat.succ_le_of_lt hlt) hξ₂.1.le), e1, e2⟩
    rcases hd2_sign with hd2 | hd2
    · have hm := monotoneOn_of_deriv_nonneg (convex_Ioo _ _) hdg_cd.continuousOn hdg_diff
        fun x hx ↦ by rw [interior_Ioo] at hx; linarith [(hd2 x hx).1]
      exact Or.inl fun n₁ hn₁ n₂ hn₂ hle ↦ by
        rcases eq_or_lt_of_le hle with rfl | hlt; · exact le_rfl
        obtain ⟨ξ₁, h1, ξ₂, h2, h12, e1, e2⟩ := hm_pair hn₁ hn₂ hlt
        rw [e1, e2]; exact hm h1 h2 h12
    · have ha := antitoneOn_of_deriv_nonpos (convex_Ioo _ _) hdg_cd.continuousOn hdg_diff
        fun x hx ↦ by rw [interior_Ioo] at hx; linarith [(hd2 x hx).2]
      exact Or.inr fun n₁ hn₁ n₂ hn₂ hle ↦ by
        rcases eq_or_lt_of_le hle with rfl | hlt; · exact le_rfl
        obtain ⟨ξ₁, h1, ξ₂, h2, h12, e1, e2⟩ := hm_pair hn₁ hn₂ hlt
        rw [e1, e2]; exact ha h1 h2 h12
  have hlam1_le_half : lam1 ≤ 1 / 2 := by
    have h2neg : (2 : ℝ) ^ (-s) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by linarith)
    dsimp [lam1]; nlinarith [mul_le_of_le_one_right (by linarith : 0 ≤ 1 - ε) h2neg]
  have hkl : ‖∑ n ∈ Finset.Ioc M N, stdExp (g n)‖ ≤ 1 + 1 / lam1 := by
    rcases hd1_sign with hd1_pos | hd1_neg
    · refine norm_sum_Ioc_stdExp_le_kusminLandau (k := 0) hlam1_pos hlam1_le_half (fun n hn ↦ ?_)
        hmono_Δ
      obtain ⟨ξ, hξ, hξeq⟩ := hΔ_mvt n hn; obtain ⟨h1, _⟩ := hd1_pos ξ (hsub_oo n hn hξ)
      rw [hξeq, Int.cast_zero, zero_add, zero_add]; exact ⟨h1, by linarith⟩
    · refine norm_sum_Ioc_stdExp_le_kusminLandau (k := -1) hlam1_pos hlam1_le_half (fun n hn ↦ ?_)
        hmono_Δ
      obtain ⟨ξ, hξ, hξeq⟩ := hΔ_mvt n hn; obtain ⟨_, h2⟩ := hd1_neg ξ (hsub_oo n hn hξ)
      rw [hξeq, Int.cast_neg, Int.cast_one]; exact ⟨by linarith, by linarith⟩
  have hIoc_ins : Finset.Ioc M₀ N = insert M (Finset.Ioc M N) := by
    ext n; simp only [Finset.mem_Ioc, Finset.mem_insert]; dsimp [M]; omega
  rw [hIoc_ins, Finset.sum_insert (by simp)]
  have htri : ‖stdExp (g M) + ∑ n ∈ Finset.Ioc M N, stdExp (g n)‖ ≤
      1 + ‖∑ n ∈ Finset.Ioc M N, stdExp (g n)‖ := (norm_add_le _ _).trans_eq (by rw [norm_stdExp])
  have hinv_eq : 1 / lam1 = ((2 : ℝ) ^ s / (1 - ε)) * A⁻¹ := by
    dsimp [lam1]; rw [Real.rpow_neg zero_le_two]
    field_simp [(by linarith : (1 - ε) ≠ 0), hA.ne', (by positivity : (2 : ℝ) ^ s ≠ 0)]
  linarith [htri, hkl, hinv_eq, show (2 : ℝ) ≤ 3 * A⁻¹ by nlinarith]

/-- Positive witness for `CircleMethod.IsSmoothExponentPair`: $(1/2, 1/2)$ with order $P = 2$. -/
theorem isSmoothExponentPair_half_half : IsSmoothExponentPair (1 / 2) (1 / 2) := by
  rw [isSmoothExponentPair_iff]
  refine ⟨by norm_num, le_rfl, le_rfl, by norm_num, fun s hs ↦ ?_⟩
  let ε : ℝ := 1 / 4; let C₁ : ℝ := (2 : ℝ) ^ s / (1 - ε) + 3
  let lam_c : ℝ := (1 - ε) * (2 : ℝ) ^ (-(s + 1)) * s; let U_c : ℝ := (1 + ε) * s
  let α : ℝ := U_c / lam_c
  have hlam_c_pos : 0 < lam_c := by dsimp [lam_c, ε]; positivity
  have hU_c_pos : 0 < U_c := by dsimp [U_c, ε]; positivity
  have hα_ge1 : 1 ≤ α := by
    dsimp [α]; rw [one_le_div hlam_c_pos]
    have h2le1 : (2 : ℝ) ^ (-(s + 1)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by linarith)
    dsimp [lam_c, U_c, ε]; nlinarith [mul_le_of_le_one_right (by norm_num : (0 : ℝ) ≤ 3 / 4) h2le1]
  let K₂ : ℝ := α * Real.sqrt U_c + Real.sqrt 10 * Real.sqrt α + 5 / Real.sqrt lam_c
  let C₂ : ℝ := 56 * K₂ + 3
  have hK₂_nn : 0 ≤ K₂ := by positivity
  have hC₂_ge3 : 3 ≤ C₂ := by dsimp [C₂]; linarith
  refine ⟨2, ε, by norm_num, by norm_num, max C₁ C₂, by positivity,
    fun B h A g hB hh1 hhB hA hg ↦ ?_⟩
  have hW_nn : 0 ≤ A ^ (1 / 2 : ℝ) * B ^ (1 / 2 : ℝ) := by positivity
  by_cases hA_small : (1 + ε) * A ≤ 1 / 4
  · refine (norm_sum_stdExp_le_inv_of_hasMonomialScaleOrder (P := 2) le_rfl hB hh1 hhB hA
      (by norm_num) (by norm_num) hA_small hg).trans ?_
    have hC₁_nn : 0 ≤ C₁ := by dsimp [C₁, ε]; positivity
    exact (mul_le_mul_of_nonneg_left (by linarith) hC₁_nn).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  push Not at hA_small
  have h5A : 1 ≤ Real.sqrt 5 * Real.sqrt A := by
    have h5 : Real.sqrt 5 * Real.sqrt (1 / 5) = 1 := by
      rw [← Real.sqrt_mul (by norm_num), show (5 : ℝ) * (1 / 5) = 1 by norm_num, Real.sqrt_one]
    nlinarith [Real.sqrt_le_sqrt (by dsimp [ε] at hA_small; linarith : (1 / 5 : ℝ) ≤ A),
      Real.sqrt_nonneg 5]
  let W : ℝ := A ^ (1 / 2 : ℝ) * B ^ (1 / 2 : ℝ)
  have hsum_ge_one : 1 ≤ W + A⁻¹ := by
    rcases le_or_gt 1 A with hA1 | hA1
    · exact le_add_of_le_of_nonneg (one_le_mul_of_one_le_of_one_le
        (Real.one_le_rpow hA1 (by norm_num)) (Real.one_le_rpow hB (by norm_num)))
        (inv_nonneg.mpr hA.le)
    · linarith [(one_le_inv₀ hA).mpr hA1.le, hW_nn]
  set M₀ : ℕ := ⌊B⌋₊; set N₀ : ℕ := ⌊B + h⌋₊; set M : ℕ := M₀ + 1
  by_cases hMN : N₀ ≤ M + 2
  · have htriv : ‖∑ n ∈ Finset.Ioc M₀ N₀, stdExp (g n)‖ ≤ 3 := by
      refine (norm_sum_le _ _).trans ?_
      simp only [norm_stdExp, Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul, mul_one]
      exact_mod_cast (show N₀ - M₀ ≤ 3 by dsimp [M] at hMN; omega)
    nlinarith [hC₂_ge3.trans (le_max_right C₁ C₂)]
  push Not at hMN
  set L : ℕ := N₀ - M; have hN₀_eq : N₀ = M + L := by dsimp [L]; omega
  have hL_le : L ≤ ⌊2 * B⌋₊ := Nat.le_floor (by
    rw [Nat.cast_sub (by omega)]; dsimp [M, M₀]; push_cast
    linarith [Nat.floor_le (show 0 ≤ B + h by linarith), Nat.lt_floor_add_one B])
  have hB_pos : 0 < B := by linarith
  have hsub_Icc : Set.Icc (M : ℝ) ((M + L : ℕ) : ℝ) ⊆ Set.Icc B (B + h) := by
    rw [← hN₀_eq]
    exact Set.Icc_subset_Icc (by dsimp [M, M₀]; push_cast; exact (Nat.lt_floor_add_one B).le)
      (Nat.floor_le (by linarith))
  have hd2_bd := hasMonomialScaleOrder_deriv_bounds hB_pos hhB hA.le (by norm_num : 0 ≤ ε)
    (by norm_num : ε < 1) hg (p := 1) (by omega)
  simp only [Finset.range_one, Finset.prod_singleton, Nat.cast_zero, add_zero, Nat.cast_one,
    Real.rpow_neg_one] at hd2_bd
  let lam2 : ℝ := lam_c * (A * B⁻¹); have hlam2_pos : 0 < lam2 := by positivity
  have hvdc := norm_sum_Ioc_stdExp_le_vanDerCorput (q := 0) (M := M) (N := ⌊2 * B⌋₊) (L := L)
    hL_le hlam2_pos hα_ge1 (((hasMonomialScaleOrder_iff.mp hg).2.1.mono hsub_Icc).of_le
      (by exact_mod_cast le_top)) fun t ht ↦ by
      have ht' := hd2_bd t (hsub_Icc ht)
      refine ⟨ht'.1, ht'.2.trans_eq ?_⟩
      dsimp [lam2, α, U_c]; field_simp [hlam_c_pos.ne']
  rw [← hN₀_eq, vdcRhs_zero_left] at hvdc
  have hsqrt_AB : Real.sqrt A * Real.sqrt B = W := by
    dsimp [W]; rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
  have hsqrt_lam2 : Real.sqrt lam2 = Real.sqrt lam_c * Real.sqrt A / Real.sqrt B := by
    dsimp [lam2]
    rw [Real.sqrt_mul hlam_c_pos.le, Real.sqrt_mul hA.le, Real.sqrt_inv, div_eq_mul_inv, mul_assoc]
  have ht1 : (⌊2 * B⌋₊ : ℝ) * (α ^ 2 * lam2) ^ (1 / 2 : ℝ) ≤ 2 * α * Real.sqrt U_c * W := by
    rw [← Real.sqrt_eq_rpow, Real.sqrt_mul (sq_nonneg α), Real.sqrt_sq (by linarith), hsqrt_lam2]
    have hlam_le_U : Real.sqrt lam_c ≤ Real.sqrt U_c := Real.sqrt_le_sqrt
      (by rw [show U_c = α * lam_c by dsimp [α]; field_simp [hlam_c_pos.ne']]
          exact le_mul_of_one_le_left hlam_c_pos.le hα_ge1)
    have hB_sq : B / Real.sqrt B = Real.sqrt B := by
      rw [div_eq_iff (Real.sqrt_pos.mpr hB_pos).ne', Real.mul_self_sqrt hB_pos.le]
    calc (⌊2 * B⌋₊ : ℝ) * (α * (Real.sqrt lam_c * Real.sqrt A / Real.sqrt B))
        ≤ (2 * B) * (α * (Real.sqrt U_c * Real.sqrt A / Real.sqrt B)) := by
          have := Nat.floor_le (show 0 ≤ 2 * B by positivity); gcongr
      _ = 2 * α * Real.sqrt U_c * (Real.sqrt A * (B / Real.sqrt B)) := by ring
      _ = 2 * α * Real.sqrt U_c * W := by rw [hB_sq, hsqrt_AB]
  have ht2 : (⌊2 * B⌋₊ : ℝ) ^ (1 / 2 : ℝ) * α ^ (1 / 2 : ℝ) ≤ Real.sqrt 10 * Real.sqrt α * W := by
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
    have hN2 : Real.sqrt (⌊2 * B⌋₊ : ℝ) ≤ Real.sqrt 2 * Real.sqrt B := by
      rw [← Real.sqrt_mul (by norm_num)]; exact Real.sqrt_le_sqrt (Nat.floor_le (by positivity))
    have h10 : Real.sqrt 2 * Real.sqrt 5 = Real.sqrt 10 := by
      rw [← Real.sqrt_mul (by norm_num)]; norm_num
    calc Real.sqrt (⌊2 * B⌋₊ : ℝ) * Real.sqrt α
        ≤ (Real.sqrt 2 * Real.sqrt B) * Real.sqrt α * (Real.sqrt 5 * Real.sqrt A) :=
          (mul_le_mul_of_nonneg_right hN2 (by positivity)).trans
            (le_mul_of_one_le_right (by positivity) h5A)
      _ = Real.sqrt 10 * Real.sqrt α * W := by rw [← h10, ← hsqrt_AB]; ring
  have ht3 : lam2 ^ (-(1 / 2 : ℝ)) ≤ (5 / Real.sqrt lam_c) * W := by
    rw [Real.rpow_neg hlam2_pos.le, ← Real.sqrt_eq_rpow, hsqrt_lam2, inv_div]
    have hA_inv : (Real.sqrt A)⁻¹ ≤ 5 * Real.sqrt A := by
      rw [inv_le_iff_one_le_mul₀ (Real.sqrt_pos.mpr hA)]; nlinarith [Real.mul_self_sqrt hA.le]
    calc Real.sqrt B / (Real.sqrt lam_c * Real.sqrt A)
        = (1 / Real.sqrt lam_c) * (Real.sqrt A)⁻¹ * Real.sqrt B := by ring
      _ ≤ (1 / Real.sqrt lam_c) * (5 * Real.sqrt A) * Real.sqrt B := by gcongr
      _ = (5 / Real.sqrt lam_c) * W := by rw [← hsqrt_AB]; ring
  have hIoc_ins : Finset.Ioc M₀ N₀ = insert M (Finset.Ioc M N₀) := by
    ext n; simp only [Finset.mem_Ioc, Finset.mem_insert]; dsimp [M]; omega
  rw [hIoc_ins, Finset.sum_insert (by simp)]
  have htri : ‖stdExp (g M) + ∑ n ∈ Finset.Ioc M N₀, stdExp (g n)‖ ≤
      1 + ‖∑ n ∈ Finset.Ioc M N₀, stdExp (g n)‖ := (norm_add_le _ _).trans_eq (by rw [norm_stdExp])
  have h2K : 2 * α * Real.sqrt U_c * W + Real.sqrt 10 * Real.sqrt α * W +
      (5 / Real.sqrt lam_c) * W ≤ 2 * K₂ * W := by
    have : 0 ≤ Real.sqrt 10 * Real.sqrt α * W := by positivity
    have : 0 ≤ (5 / Real.sqrt lam_c) * W := by positivity
    dsimp [K₂]; linarith
  have hbound : ‖stdExp (g M) + ∑ n ∈ Finset.Ioc M N₀, stdExp (g n)‖ ≤ C₂ * (W + A⁻¹) := by
    have h2 : 1 + 56 * K₂ * W ≤ 3 * (W + A⁻¹) + 56 * K₂ * (W + A⁻¹) := by
      nlinarith [inv_nonneg.mpr hA.le]
    exact (by linarith : _ ≤ 1 + 56 * K₂ * W).trans (h2.trans_eq (by dsimp [C₂]; ring))
  exact hbound.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

/-- Negative witness for `CircleMethod.IsSmoothExponentPair`: $(-1, 1)$ is not a pair. -/
theorem not_isSmoothExponentPair_neg : ¬ IsSmoothExponentPair (-1) 1 := by
  intro h; rw [isSmoothExponentPair_iff] at h; linarith [h.1]

end SmoothExponentPair

section ProcessA

private lemma eventually_differentiableAt_of_iteratedDeriv_ne_zero :
    ∀ (n : ℕ) {f : ℝ → ℝ} {x : ℝ}, (∀ k ≤ n, iteratedDeriv (k + 1) f x ≠ 0) →
      DifferentiableAt ℝ (iteratedDeriv n f) x ∧
        (∀ k < n, ∀ᶠ z in nhds x, DifferentiableAt ℝ (iteratedDeriv k f) z)
  | 0, _, _, h =>
    ⟨differentiableAt_of_deriv_ne_zero (by simpa [iteratedDeriv_one] using h 0 le_rfl),
      fun k hk ↦ (Nat.not_lt_zero k hk).elim⟩
  | n + 1, f, x, h => by
    have ih := eventually_differentiableAt_of_iteratedDeriv_ne_zero n (f := deriv f) (x := x)
      fun k hk ↦ by rw [← iteratedDeriv_succ']; exact h (k + 1) (Nat.succ_le_succ hk)
    refine ⟨by simpa [iteratedDeriv_succ'] using ih.1, fun k hk ↦ ?_⟩
    rcases eq_or_ne k 0 with rfl | hk0
    · have hd : DifferentiableAt ℝ (deriv f) x := by
        cases n with | zero => exact ih.1 | succ m => exact (ih.2 0 (Nat.succ_pos m)).self_of_nhds
      have hne : deriv f x ≠ 0 := by simpa [iteratedDeriv_one] using h 0 (Nat.zero_le _)
      exact (hd.continuousAt.eventually_ne hne).mono fun _ hz ↦ differentiableAt_of_deriv_ne_zero hz
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
      simpa [iteratedDeriv_succ'] using ih.2 j (Nat.lt_of_succ_lt_succ hk)

private lemma eventuallyEq_iteratedDeriv_sub :
    ∀ (k : ℕ) {f₁ f₂ : ℝ → ℝ} {x : ℝ},
      (∀ j ≤ k, iteratedDeriv (j + 1) f₁ x ≠ 0) →
      (∀ j ≤ k, iteratedDeriv (j + 1) f₂ x ≠ 0) →
      iteratedDeriv k (fun z : ℝ ↦ f₁ z - f₂ z) =ᶠ[nhds x]
        fun z ↦ iteratedDeriv k f₁ z - iteratedDeriv k f₂ z
  | 0, _, _, _, _, _ => Filter.EventuallyEq.rfl
  | k + 1, f₁, f₂, x, h₁, h₂ => by
    have hev := eventuallyEq_iteratedDeriv_sub k (f₁ := f₁) (f₂ := f₂) (x := x)
      (fun j hj ↦ h₁ j (hj.trans (Nat.le_succ k))) (fun j hj ↦ h₂ j (hj.trans (Nat.le_succ k)))
    have hd₁ := (eventually_differentiableAt_of_iteratedDeriv_ne_zero (k + 1) h₁).2 k
      (Nat.lt_succ_self k)
    have hd₂ := (eventually_differentiableAt_of_iteratedDeriv_ne_zero (k + 1) h₂).2 k
      (Nat.lt_succ_self k)
    filter_upwards [hev.eventuallyEq_nhds, hd₁, hd₂] with z hz h1z h2z
    rw [iteratedDeriv_succ, hz.deriv_eq, (h1z.hasDerivAt.fun_sub h2z.hasDerivAt).deriv,
      ← iteratedDeriv_succ, ← iteratedDeriv_succ]

private lemma iteratedDeriv_sub_of_ne_zero {n : ℕ} {f₁ f₂ : ℝ → ℝ} {x : ℝ}
    (h₁ : ∀ j ≤ n, iteratedDeriv (j + 1) f₁ x ≠ 0)
    (h₂ : ∀ j ≤ n, iteratedDeriv (j + 1) f₂ x ≠ 0) :
    iteratedDeriv (n + 1) (fun z : ℝ ↦ f₁ z - f₂ z) x =
      iteratedDeriv (n + 1) f₁ x - iteratedDeriv (n + 1) f₂ x := by
  have hev := eventuallyEq_iteratedDeriv_sub n h₁ h₂
  have hd₁ := (eventually_differentiableAt_of_iteratedDeriv_ne_zero n h₁).1
  have hd₂ := (eventually_differentiableAt_of_iteratedDeriv_ne_zero n h₂).1
  rw [iteratedDeriv_succ, hev.deriv_eq, (hd₁.hasDerivAt.fun_sub hd₂.hasDerivAt).deriv,
    ← iteratedDeriv_succ, ← iteratedDeriv_succ]

private lemma abs_rpow_add_sub_rpow_le {x t q : ℝ} (hx : 0 < x) (ht : 0 ≤ t) (hq : 0 < q) :
    |(x + t) ^ (-q) - x ^ (-q)| ≤ q * (t / x) * x ^ (-q) := by
  have hder : ∀ u ∈ Set.Icc (0 : ℝ) t, HasDerivWithinAt (fun w : ℝ ↦ (x + w) ^ (-q))
      (-q * (x + u) ^ (-(q + 1))) (Set.Icc 0 t) u := fun u hu ↦
    (((Real.hasDerivAt_rpow_const (p := -q) (Or.inl (by linarith [hu.1] : x + u ≠ 0))).comp u
      (by simpa using (hasDerivAt_id u).const_add x)).congr_deriv (by ring_nf)).hasDerivWithinAt
  have hbd : ∀ u ∈ Set.Ico (0 : ℝ) t, ‖-q * (x + u) ^ (-(q + 1))‖ ≤ q * x ^ (-(q + 1)) :=
    fun u hu ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos hq,
        abs_of_pos (Real.rpow_pos_of_pos (by linarith [hu.1]) _)]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hx (by linarith [hu.1]) (by linarith)) hq.le
  have hm := norm_image_sub_le_of_norm_deriv_le_segment' hder hbd t ⟨ht, le_rfl⟩
  rw [add_zero, sub_zero, Real.norm_eq_abs] at hm
  have hx_mul : x ^ (-(q + 1)) = x⁻¹ * x ^ (-q) := by
    rw [← Real.rpow_neg_one x, ← Real.rpow_add hx]; congr 1; ring
  exact hm.trans_eq (by rw [hx_mul, div_eq_mul_inv]; ring)

private lemma hasMonomialScaleOrder_shift_sub {P P₀ r : ℕ} {g : ℝ → ℝ}
    {B h s A ε ε₀ δ : ℝ} (hP : P₀ + 1 ≤ P) (hB : 1 ≤ B) (hhB : h ≤ B) (hA : 0 < A)
    (hε0 : 0 ≤ ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hr1 : 1 ≤ r) (hrh : (r : ℝ) ≤ h - 1)
    (hrδ : (r : ℝ) ≤ δ * B) (hε_tol : (1 + ε) * (s + 1 + (P₀ : ℝ)) * δ ≤ ε₀ - ε)
    (hg : HasMonomialScaleOrder P g B h s A ε) :
    HasMonomialScaleOrder P₀ (fun x ↦ g (x + (r : ℝ)) - g x) B (h - (r : ℝ)) (s + 1)
      ((r : ℝ) * s * A * B⁻¹) ε₀ := by
  have hB_pos : 0 < B := by linarith
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr1
  rcases hasMonomialScaleOrder_iff.mp hg with ⟨hs, hcd, σ, hσ, hbd⟩
  have hcd_shift : ContDiffOn ℝ ⊤ (fun x : ℝ ↦ g (x + (r : ℝ)) - g x)
      (Set.Icc B (B + (h - (r : ℝ)))) :=
    (hcd.comp (contDiff_id.add contDiff_const).contDiffOn fun x hx ↦
      ⟨by dsimp; linarith [hx.1], by dsimp; linarith [hx.2]⟩).sub
      (hcd.mono (Set.Icc_subset_Icc_right (by linarith)))
  have hne_all : ∀ k < P, ∀ z ∈ Set.Icc B (B + h), iteratedDeriv (k + 1) g z ≠ 0 :=
    fun k hk z hz hz0 ↦ by
      have hk_bd := hasMonomialScaleOrder_deriv_bounds hB_pos hhB hA.le hε0 hε1 hg hk z hz
      rw [hz0, abs_zero] at hk_bd
      have : 0 < ∏ i ∈ Finset.range k, (s + (i : ℝ)) := Finset.prod_pos fun i _ ↦ by positivity
      linarith [hk_bd.1, show (0 : ℝ) < (1 - ε) * (2 : ℝ) ^ (-(s + (k : ℝ))) *
        (∏ i ∈ Finset.range k, (s + (i : ℝ))) * (A * B ^ (-(k : ℝ))) by positivity]
  refine hasMonomialScaleOrder_iff.mpr ⟨by positivity, hcd_shift, -σ, ?_, fun p hp x hx ↦ ?_⟩
  · rcases hσ with rfl | rfl <;> [exact Or.inr rfl; exact Or.inl (by ring)]
  have hderiv_eq : iteratedDeriv (p + 1) (fun z : ℝ ↦ g (z + (r : ℝ)) - g z) x =
      iteratedDeriv (p + 1) g (x + (r : ℝ)) - iteratedDeriv (p + 1) g x := by
    have h1 : ∀ j ≤ p, iteratedDeriv (j + 1) (fun z : ℝ ↦ g (z + (r : ℝ))) x ≠ 0 := fun j hj ↦ by
      rw [iteratedDeriv_comp_add_const]
      exact hne_all j (by omega) _ ⟨by linarith [hx.1], by linarith [hx.2]⟩
    rw [iteratedDeriv_sub_of_ne_zero h1
        fun j hj ↦ hne_all j (by omega) x ⟨hx.1, by linarith [hx.2]⟩,
      iteratedDeriv_comp_add_const]
  have hint_g : IntervalIntegrable (fun t ↦ iteratedDeriv (p + 2) g (x + t))
      MeasureTheory.volume 0 (r : ℝ) := by
    let Gw : ℝ → ℝ := fun t ↦ iteratedDerivWithin (p + 2) g (Set.Icc B (B + h)) (x + t)
    have hcd_w := (hcd.of_le (le_top : ((p + 2 : ℕ) : ℕ∞ω) ≤ ⊤)).continuousOn_iteratedDerivWithin
      (m := p + 2) le_rfl (uniqueDiffOn_Icc (by linarith : B < B + h))
    have hGw_cont : ContinuousOn Gw (Set.uIcc (0 : ℝ) (r : ℝ)) :=
      hcd_w.comp (continuous_const.add continuous_id).continuousOn fun t ht ↦ by
        rw [Set.uIcc_of_le hr_pos.le] at ht
        exact ⟨by linarith [hx.1, ht.1], by linarith [hx.2, ht.2]⟩
    refine hGw_cont.intervalIntegrable.congr_ae ?_
    rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
    have hneq : ∀ᵐ t ∂MeasureTheory.volume, t ≠ (r : ℝ) :=
      MeasureTheory.ae_iff.mpr (by simp)
    filter_upwards [hneq] with t ht_ne ht_uIoc
    rw [Set.uIoc_of_le hr_pos.le] at ht_uIoc
    have hxt_oo : x + t ∈ Set.Ioo B (B + h) :=
      ⟨by linarith [hx.1, ht_uIoc.1], by linarith [hx.2, lt_of_le_of_ne ht_uIoc.2 ht_ne]⟩
    exact iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (by linarith : B < B + h))
      ((hcd.contDiffAt (Icc_mem_nhds hxt_oo.1 hxt_oo.2)).of_le (by simp)) ⟨hxt_oo.1.le, hxt_oo.2.le⟩
  have hftc : iteratedDeriv (p + 1) g (x + (r : ℝ)) - iteratedDeriv (p + 1) g x =
      ∫ t in (0 : ℝ)..(r : ℝ), iteratedDeriv (p + 2) g (x + t) := by
    have hF_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) (r : ℝ),
        HasDerivAt (fun w ↦ iteratedDeriv (p + 1) g (x + w))
          (iteratedDeriv (p + 2) g (x + t)) t := fun t ht ↦ by
      rw [Set.uIcc_of_le hr_pos.le] at ht
      have hne : deriv (iteratedDeriv (p + 1) g) (x + t) ≠ 0 := by
        rw [← iteratedDeriv_succ]
        exact hne_all (p + 1) (by omega) (x + t)
          ⟨by linarith [hx.1, ht.1], by linarith [hx.2, ht.2]⟩
      rw [show iteratedDeriv (p + 2) g (x + t) = deriv (iteratedDeriv (p + 1) g) (x + t) * 1 by
        rw [← iteratedDeriv_succ, mul_one]]
      exact (differentiableAt_of_deriv_ne_zero hne).hasDerivAt.comp t
        (by simpa using (hasDerivAt_id t).const_add x)
    simpa only [add_zero] using
      (intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hint_g).symm
  let P_s : ℝ := ∏ i ∈ Finset.range p, (s + 1 + (i : ℝ))
  have hP_s_nn : 0 ≤ P_s := Finset.prod_nonneg fun i _ ↦ by positivity
  have hprod_eq : ∏ i ∈ Finset.range (p + 1), (s + (i : ℝ)) = s * P_s := by
    rw [Finset.prod_range_succ', mul_comm]
    simp only [Nat.cast_zero, add_zero, Nat.cast_add, Nat.cast_one]
    congr 1; exact Finset.prod_congr rfl fun j _ ↦ by ring
  let c_coeff : ℝ := (-σ) * (-1 : ℝ) ^ p * P_s * (s * A * B ^ s)
  let M_x : ℝ := c_coeff * x ^ (-(s + 1 + (p : ℝ)))
  have hB_pow : B⁻¹ * B ^ (s + 1) = B ^ s := by
    rw [show s + 1 = 1 + s by ring, Real.rpow_add hB_pos, Real.rpow_one, ← mul_assoc,
      inv_mul_cancel₀ hB_pos.ne', one_mul]
  have htarget_eq : (-σ) * (-1 : ℝ) ^ p * P_s * ((r : ℝ) * s * A * B⁻¹ * B ^ (s + 1)) *
      x ^ (-(s + 1 + (p : ℝ))) = (r : ℝ) * M_x := by
    rw [mul_assoc ((r : ℝ) * s * A) B⁻¹, hB_pow]; dsimp [M_x, c_coeff]; ring
  have hM_rhs_eq : ε₀ * P_s * ((r : ℝ) * s * A * B⁻¹ * B ^ (s + 1)) *
      x ^ (-(s + 1 + (p : ℝ))) =
      (r : ℝ) * (ε₀ * (P_s * (s * A * B ^ s) * x ^ (-(s + 1 + (p : ℝ))))) := by
    rw [mul_assoc ((r : ℝ) * s * A) B⁻¹, hB_pow]; ring
  have hc_abs : |c_coeff| = P_s * (s * A * B ^ s) := by
    have hσ_abs : |(-σ) * (-1 : ℝ) ^ p| = 1 := by
      rw [abs_mul, abs_neg, abs_pow, abs_neg, abs_one, one_pow, mul_one]
      rcases hσ with rfl | rfl <;> simp
    dsimp [c_coeff]
    rw [show (-σ) * (-1 : ℝ) ^ p * P_s * (s * A * B ^ s) =
      ((-σ) * (-1 : ℝ) ^ p) * (P_s * (s * A * B ^ s)) by ring, abs_mul, hσ_abs, one_mul,
      abs_of_nonneg (by positivity)]
  rw [hderiv_eq, hftc, htarget_eq, hM_rhs_eq,
    show (∫ t in (0 : ℝ)..(r : ℝ), iteratedDeriv (p + 2) g (x + t)) - (r : ℝ) * M_x =
      ∫ t in (0 : ℝ)..(r : ℝ), (iteratedDeriv (p + 2) g (x + t) - M_x) by
      rw [intervalIntegral.integral_sub hint_g intervalIntegrable_const,
        intervalIntegral.integral_const, sub_zero, smul_eq_mul]]
  have hpt_bd : ∀ t ∈ Set.uIoc (0 : ℝ) (r : ℝ), ‖iteratedDeriv (p + 2) g (x + t) - M_x‖ ≤
      ε₀ * (P_s * (s * A * B ^ s) * x ^ (-(s + 1 + (p : ℝ)))) := fun t ht ↦ by
    rw [Set.uIoc_of_le hr_pos.le] at ht
    have hx_pos : 0 < x := lt_of_lt_of_le hB_pos hx.1
    have hbd_xt := hbd (p + 1) (by omega) (x + t)
      ⟨by linarith [hx.1, ht.1], by linarith [hx.2, ht.2]⟩
    have hpow_xt : -(s + ((p + 1 : ℕ) : ℝ)) = -(s + 1 + (p : ℝ)) := by push_cast; ring
    have hmain_xt : σ * (-1 : ℝ) ^ (p + 1) * (∏ i ∈ Finset.range (p + 1), (s + (i : ℝ))) *
        (A * B ^ s) * (x + t) ^ (-(s + ((p + 1 : ℕ) : ℝ))) =
        c_coeff * (x + t) ^ (-(s + 1 + (p : ℝ))) := by
      rw [hprod_eq, hpow_xt, pow_succ]; dsimp [c_coeff]; ring
    have hrhs_xt : ε * (∏ i ∈ Finset.range (p + 1), (s + (i : ℝ))) * (A * B ^ s) *
        (x + t) ^ (-(s + ((p + 1 : ℕ) : ℝ))) =
        ε * (P_s * (s * A * B ^ s) * (x + t) ^ (-(s + 1 + (p : ℝ)))) := by
      rw [hprod_eq, hpow_xt]; ring
    rw [hmain_xt, hrhs_xt] at hbd_xt
    have hxt_pow_le : (x + t) ^ (-(s + 1 + (p : ℝ))) ≤ x ^ (-(s + 1 + (p : ℝ))) :=
      Real.rpow_le_rpow_of_nonpos hx_pos (by linarith [ht.1]) (by linarith)
    have hpow_diff := abs_rpow_add_sub_rpow_le hx_pos ht.1.le (q := s + 1 + (p : ℝ)) (by positivity)
    have hq_le : (s + 1 + (p : ℝ)) * (t / x) ≤ (s + 1 + (P₀ : ℝ)) * δ :=
      mul_le_mul (by linarith [Nat.cast_le (α := ℝ).mpr hp.le])
        ((div_le_iff₀ hx_pos).mpr (ht.2.trans (hrδ.trans (mul_le_mul_of_nonneg_left hx.1 hδ0.le))))
        (div_nonneg ht.1.le hx_pos.le) (by positivity)
    have hterm1 : |iteratedDeriv (p + 2) g (x + t) - c_coeff * (x + t) ^ (-(s + 1 + (p : ℝ)))| ≤
        ε * (P_s * (s * A * B ^ s) * x ^ (-(s + 1 + (p : ℝ)))) :=
      hbd_xt.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hxt_pow_le
        (by positivity)) hε0)
    have hterm2 : |c_coeff * (x + t) ^ (-(s + 1 + (p : ℝ))) - M_x| ≤
        (s + 1 + (P₀ : ℝ)) * δ * (P_s * (s * A * B ^ s) * x ^ (-(s + 1 + (p : ℝ)))) := by
      dsimp [M_x]; rw [← mul_sub, abs_mul, hc_abs]
      calc P_s * (s * A * B ^ s) * |(x + t) ^ (-(s + 1 + (p : ℝ))) - x ^ (-(s + 1 + (p : ℝ)))|
          ≤ P_s * (s * A * B ^ s) * ((s + 1 + (p : ℝ)) * (t / x) * x ^ (-(s + 1 + (p : ℝ)))) := by
            gcongr
        _ ≤ P_s * (s * A * B ^ s) * ((s + 1 + (P₀ : ℝ)) * δ * x ^ (-(s + 1 + (p : ℝ)))) := by
            gcongr
        _ = (s + 1 + (P₀ : ℝ)) * δ * (P_s * (s * A * B ^ s) * x ^ (-(s + 1 + (p : ℝ)))) := by ring
    have hε_sum : ε + (s + 1 + (P₀ : ℝ)) * δ ≤ ε₀ := by
      have hle1 : (s + 1 + (P₀ : ℝ)) * δ ≤ (1 + ε) * (s + 1 + (P₀ : ℝ)) * δ := by
        rw [mul_assoc]; exact le_mul_of_one_le_left (by positivity) (by linarith)
      linarith
    rw [Real.norm_eq_abs]
    refine ((abs_sub_le _ (c_coeff * (x + t) ^ (-(s + 1 + (p : ℝ)))) _).trans
      (by linarith)).trans (mul_le_mul_of_nonneg_right hε_sum (by positivity))
  have hres := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := (r : ℝ))
    (f := fun t ↦ iteratedDeriv (p + 2) g (x + t) - M_x)
    (C := ε₀ * (P_s * (s * A * B ^ s) * x ^ (-(s + 1 + (p : ℝ))))) hpt_bd
  rw [Real.norm_eq_abs] at hres
  rwa [sub_zero, abs_of_pos hr_pos, mul_comm _ (r : ℝ)] at hres

private lemma sum_Ico_inv_le_one_add_log {H : ℕ} (hH : 1 ≤ H) :
    ∑ r ∈ Finset.Ico 1 H, (r : ℝ)⁻¹ ≤ 1 + Real.log (H : ℝ) := by
  rcases eq_or_lt_of_le hH with rfl | hH2
  · simp
  have hIco : Finset.Ico 1 H = Finset.Icc 1 (H - 1) := by
    ext r; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
  have hcast : ∑ r ∈ Finset.Icc 1 (H - 1), (r : ℝ)⁻¹ = (harmonic (H - 1) : ℝ) := by
    rw [harmonic_eq_sum_Icc]; simp
  rw [hIco, hcast]
  have hlog : Real.log ((H - 1 : ℕ) : ℝ) ≤ Real.log (H : ℝ) :=
    Real.log_le_log (by exact_mod_cast (show 0 < H - 1 by omega)) (by exact_mod_cast Nat.sub_le H 1)
  linarith [harmonic_le_one_add_log (H - 1)]

private lemma one_add_log_rpow_half_le {B : ℝ} (hB : 1 ≤ B) :
    (1 + Real.log B) ^ (1 / 2 : ℝ) ≤ 2 * B ^ (1 / 6 : ℝ) := by
  have hlog3 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos (by positivity : 0 < B) (1 / 3))
  rw [Real.log_rpow (by positivity)] at hlog3
  have hrpow := Real.rpow_le_rpow (add_nonneg zero_le_one (Real.log_nonneg hB))
    (by linarith [Real.one_le_rpow hB (by norm_num : (0 : ℝ) ≤ 1 / 3)] :
      1 + Real.log B ≤ 4 * B ^ (1 / 3 : ℝ)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul (by positivity),
    show (1 / 3 : ℝ) * (1 / 2 : ℝ) = 1 / 6 by norm_num, show (4 : ℝ) ^ (1 / 2 : ℝ) = 2 by
      rw [← Real.sqrt_eq_rpow, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    at hrpow
  exact hrpow

private lemma processA_smallA_le {κ lam s B h A ε ε_hh C_kl C_log C_hh : ℝ} {P P_hh : ℕ}
    {g : ℝ → ℝ} (hκ0 : 0 ≤ κ) (hP2 : 2 ≤ P) (hPhh : P_hh ≤ P) (hB : 1 ≤ B) (hh1 : 1 ≤ h)
    (hhB : h ≤ B) (hA : 0 < A) (hε0 : 0 ≤ ε) (hε_half : ε < 1 / 2) (hε_le_hh : ε ≤ ε_hh)
    (hκ'_le : κ / (2 * κ + 2) ≤ 1 / 6) (hlam'_ge : 2 / 3 ≤ (κ + lam + 1) / (2 * κ + 2))
    (hCkl_def : C_kl = (2 : ℝ) ^ s / (1 - ε) + 3) (hClog_def : C_log = 2 * C_hh)
    (hA_log : A ≤ 1 + Real.log B) (hg : HasMonomialScaleOrder P g B h s A ε)
    (hbd_hh : ∀ (B' h' A' : ℝ) (g' : ℝ → ℝ), 1 ≤ B' → 1 ≤ h' → h' ≤ B' → 0 < A' →
      HasMonomialScaleOrder P_hh g' B' h' s A' ε_hh →
      ‖∑ n ∈ Finset.Ioc ⌊B'⌋₊ ⌊B' + h'⌋₊, stdExp (g' n)‖ ≤
        C_hh * (A' ^ (1 / 2 : ℝ) * B' ^ (1 / 2 : ℝ) + A'⁻¹)) :
    ‖∑ n ∈ Finset.Ioc ⌊B⌋₊ ⌊B + h⌋₊, stdExp (g n)‖ ≤
      max C_kl C_log * (A ^ (κ / (2 * κ + 2)) * B ^ ((κ + lam + 1) / (2 * κ + 2)) + A⁻¹) := by
  have hB_pos : 0 < B := by linarith
  by_cases hA_small : (1 + ε) * A ≤ 1 / 4
  · refine (norm_sum_stdExp_le_inv_of_hasMonomialScaleOrder hP2 hB hh1 hhB hA hε0
      (hε_half.trans (by norm_num)) hA_small hg).trans ?_
    rw [← hCkl_def]
    have hCkl_nn : 0 ≤ C_kl := by
      rw [hCkl_def]; exact add_nonneg (div_nonneg (by positivity) (by linarith)) (by norm_num)
    exact (mul_le_mul_of_nonneg_left (by linarith [show 0 ≤ A ^ (κ / (2 * κ + 2)) *
      B ^ ((κ + lam + 1) / (2 * κ + 2)) by positivity]) hCkl_nn).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  push Not at hA_small
  have hs_pos : 0 < s := (hasMonomialScaleOrder_iff.mp hg).1
  have h_hh := hbd_hh B h A g hB hh1 hhB hA ((hg.mono hB_pos hA.le hε_le_hh).mono_order hPhh)
  have hκ'_nn : 0 ≤ κ / (2 * κ + 2) := div_nonneg hκ0 (by linarith)
  have hA_pow : A ^ (1 / 2 - κ / (2 * κ + 2)) ≤ 2 * B ^ (1 / 6 : ℝ) :=
    (Real.rpow_le_rpow hA.le hA_log (by linarith)).trans
      ((Real.rpow_le_rpow_of_exponent_le (by linarith [Real.log_nonneg hB])
        (by linarith)).trans (one_add_log_rpow_half_le hB))
  have hAB_hh : A ^ (1 / 2 : ℝ) * B ^ (1 / 2 : ℝ) ≤
      2 * (A ^ (κ / (2 * κ + 2)) * B ^ ((κ + lam + 1) / (2 * κ + 2))) := calc
    A ^ (1 / 2 : ℝ) * B ^ (1 / 2 : ℝ)
        = A ^ (κ / (2 * κ + 2)) * A ^ (1 / 2 - κ / (2 * κ + 2)) * B ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_add hA]; congr 2; ring
    _ ≤ A ^ (κ / (2 * κ + 2)) * (2 * B ^ (1 / 6 : ℝ)) * B ^ (1 / 2 : ℝ) := by gcongr
    _ = 2 * (A ^ (κ / (2 * κ + 2)) * (B ^ (1 / 6 : ℝ) * B ^ (1 / 2 : ℝ))) := by ring
    _ = 2 * (A ^ (κ / (2 * κ + 2)) * B ^ (2 / 3 : ℝ)) := by
        rw [← Real.rpow_add hB_pos, show (1 / 6 : ℝ) + 1 / 2 = 2 / 3 by norm_num]
    _ ≤ 2 * (A ^ (κ / (2 * κ + 2)) * B ^ ((κ + lam + 1) / (2 * κ + 2))) := by gcongr
  have hC_hh_nn : 0 ≤ C_hh := by
    have h0 := (norm_nonneg _).trans h_hh
    have hp : 0 < A ^ (1 / 2 : ℝ) * B ^ (1 / 2 : ℝ) + A⁻¹ := by positivity
    exact nonneg_of_mul_nonneg_left h0 hp
  calc ‖∑ n ∈ Finset.Ioc ⌊B⌋₊ ⌊B + h⌋₊, stdExp (g n)‖
      ≤ C_hh * (A ^ (1 / 2 : ℝ) * B ^ (1 / 2 : ℝ) + A⁻¹) := h_hh
    _ ≤ C_log * (A ^ (κ / (2 * κ + 2)) * B ^ ((κ + lam + 1) / (2 * κ + 2)) + A⁻¹) := by
        rw [hClog_def]; nlinarith [inv_nonneg.mpr hA.le]
    _ ≤ max C_kl C_log * (A ^ (κ / (2 * κ + 2)) * B ^ ((κ + lam + 1) / (2 * κ + 2)) + A⁻¹) := by
        gcongr; exact le_max_right _ _

private lemma processA_inner_sum_le {κ lam s A B C₀' ε₀ δ ε : ℝ} {P₀ P H : ℕ} {g : ℝ → ℝ}
    {h : ℝ} (hκ0 : 0 ≤ κ) (hlam_half : 1 / 2 ≤ lam) (hs : 0 < s) (hB : 1 ≤ B) (hhB : h ≤ B)
    (hA : 0 < A) (hε0 : 0 ≤ ε) (hε_qtr : ε ≤ 1 / 4) (hε_le : ε ≤ ε₀ / 2) (hδ0 : 0 < δ)
    (hδ_eq : (s + 1 + (P₀ : ℝ)) * δ = ε₀ / 4) (hP : P₀ + 1 ≤ P) (hC₀ : 1 ≤ C₀')
    (hH1 : 1 ≤ H) (hH_le_δB : (H : ℝ) ≤ δ * B) (hH_le_B : (H : ℝ) ≤ B)
    (hA_log : 1 + Real.log B < A)
    (hH_κ : (H : ℝ) ^ (κ + 1) ≤ B ^ (1 + κ - lam) * A ^ (-κ))
    (hg : HasMonomialScaleOrder P g B h s A ε)
    (hbd₀ : ∀ (B' h' A' : ℝ) (g' : ℝ → ℝ), 1 ≤ B' → 1 ≤ h' → h' ≤ B' → 0 < A' →
      HasMonomialScaleOrder P₀ g' B' h' (s + 1) A' ε₀ →
      ‖∑ n ∈ Finset.Ioc ⌊B'⌋₊ ⌊B' + h'⌋₊, stdExp (g' n)‖ ≤ C₀' * (A' ^ κ * B' ^ lam + A'⁻¹)) :
    ∑ r ∈ Finset.Ico 1 H, (1 - (r : ℝ) / H) *
        (∑ m ∈ Finset.Ioc ⌊B⌋₊ (⌊B + h⌋₊ - r), stdExp (g (m + r)) * star (stdExp (g m))).re ≤
      C₀' * (s ^ κ + s⁻¹) * B := by
  have hB_pos : 0 < B := by linarith
  have hH_pos : (0 : ℝ) < H := Nat.cast_pos.mpr hH1
  let M₁ : ℕ := ⌊B⌋₊; let M₂ : ℕ := ⌊B + h⌋₊
  have hinner : ∀ r ∈ Finset.Ico 1 H, (1 - (r : ℝ) / H) *
      (∑ m ∈ Finset.Ioc M₁ (M₂ - r), stdExp (g (m + r)) * star (stdExp (g m))).re ≤
      C₀' * (((r : ℝ) * s * A * B⁻¹) ^ κ * B ^ lam + ((r : ℝ) * s * A * B⁻¹)⁻¹) := fun r hr ↦ by
    rw [Finset.mem_Ico] at hr; have hr1 : 1 ≤ r := hr.1
    let A_r : ℝ := (r : ℝ) * s * A * B⁻¹; have hAr_pos : 0 < A_r := by positivity
    have hw_nn : 0 ≤ 1 - (r : ℝ) / H :=
      sub_nonneg.mpr (div_le_one_of_le₀ (by exact_mod_cast hr.2.le) hH_pos.le)
    have hre_le :
        (∑ m ∈ Finset.Ioc M₁ (M₂ - r), stdExp (g (m + r)) * star (stdExp (g m))).re ≤
          ‖∑ m ∈ Finset.Ioc M₁ (M₂ - r), stdExp (g ((m : ℝ) + r) - g m)‖ := by
      refine (Complex.re_le_norm _).trans_eq ?_; congr 1
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [star_stdExp, ← stdExp_add, ← sub_eq_add_neg]
    have hbound_r : ‖∑ m ∈ Finset.Ioc M₁ (M₂ - r), stdExp (g ((m : ℝ) + r) - g m)‖ ≤
        C₀' * (A_r ^ κ * B ^ lam + A_r⁻¹) := by
      by_cases hr_ge_h : h ≤ (r : ℝ)
      · have hM2_le : M₂ - r ≤ M₁ := by
          have := Nat.floor_mono (by linarith : B + h ≤ B + (r : ℝ))
          rw [show ⌊B + (r : ℝ)⌋₊ = M₁ + r by
            simpa [M₁] using Nat.floor_add_natCast (by linarith : 0 ≤ B) r] at this; omega
        rw [show Finset.Ioc M₁ (M₂ - r) = ∅ by
          ext m; simp only [Finset.mem_Ioc, Finset.notMem_empty, iff_false]; omega,
          Finset.sum_empty, norm_zero]; positivity
      push Not at hr_ge_h
      by_cases hhr1 : h - (r : ℝ) < 1
      · have hcard1 : (M₂ - r) - M₁ ≤ 1 := by
          have hM2_lt : M₂ < M₁ + r + 2 := (Nat.floor_lt (by linarith)).mpr
            (by push_cast; linarith [Nat.lt_floor_add_one B])
          omega
        have h1_le_sum : ‖∑ m ∈ Finset.Ioc M₁ (M₂ - r), stdExp (g ((m : ℝ) + r) - g m)‖ ≤ 1 := by
          refine (norm_sum_le _ _).trans ?_
          simp only [norm_stdExp, Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul, mul_one]
          exact_mod_cast hcard1
        have hone_le_rhs : 1 ≤ A_r ^ κ * B ^ lam + A_r⁻¹ := by
          rcases le_or_gt 1 A_r with hAr1 | hAr1
          · exact le_add_of_le_of_nonneg (one_le_mul_of_one_le_of_one_le
              (Real.one_le_rpow hAr1 hκ0) (Real.one_le_rpow hB (by linarith)))
              (inv_nonneg.mpr hAr_pos.le)
          · linarith [(one_le_inv₀ hAr_pos).mpr hAr1.le, show 0 ≤ A_r ^ κ * B ^ lam by positivity]
        exact h1_le_sum.trans (hone_le_rhs.trans (le_mul_of_one_le_left (by positivity) hC₀))
      push Not at hhr1
      have hε_tol : (1 + ε) * (s + 1 + (P₀ : ℝ)) * δ ≤ ε₀ - ε := by
        have h1 : (1 + ε) * ((s + 1 + (P₀ : ℝ)) * δ) ≤ (5 / 4) * (ε₀ / 4) := by
          rw [hδ_eq]; exact mul_le_mul_of_nonneg_right (by linarith) (by linarith [hε_le, hε0])
        linarith
      have hg_r := hasMonomialScaleOrder_shift_sub hP hB hhB hA hε0 (by linarith) hδ0 hr1
        (by linarith) ((by exact_mod_cast hr.2.le : (r : ℝ) ≤ H).trans hH_le_δB) hε_tol hg
      have hM2_eq : M₂ - r = ⌊B + (h - (r : ℝ))⌋₊ := by
        have hfl_add : ⌊B + (h - (r : ℝ))⌋₊ + r = M₂ := by
          simpa [M₂, show B + (h - (r : ℝ)) + (r : ℝ) = B + h by ring] using
            (Nat.floor_add_natCast (by linarith : 0 ≤ B + (h - (r : ℝ))) r).symm
        omega
      rw [hM2_eq]
      exact hbd₀ B (h - (r : ℝ)) A_r (fun x ↦ g (x + (r : ℝ)) - g x) hB hhr1 (by linarith)
        hAr_pos hg_r
    exact (mul_le_mul_of_nonneg_left (hre_le.trans hbound_r) hw_nn).trans
      ((mul_le_mul_of_nonneg_right (sub_le_self _ (by positivity)) (by positivity)).trans_eq
        (one_mul _))
  have h1 := Finset.sum_le_sum hinner
  have hsplit : ∑ r ∈ Finset.Ico 1 H,
        C₀' * (((r : ℝ) * s * A * B⁻¹) ^ κ * B ^ lam + ((r : ℝ) * s * A * B⁻¹)⁻¹) =
      C₀' * ((s * A * B⁻¹) ^ κ * B ^ lam * (∑ r ∈ Finset.Ico 1 H, (r : ℝ) ^ κ) +
        (s * A * B⁻¹)⁻¹ * (∑ r ∈ Finset.Ico 1 H, (r : ℝ)⁻¹)) := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    congr 1; congr 1
    · refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [mul_assoc (r : ℝ) s A, mul_assoc (r : ℝ) (s * A) B⁻¹,
        Real.mul_rpow (Nat.cast_nonneg r) (by positivity)]; ring
    · refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [mul_assoc (r : ℝ) s A, mul_assoc (r : ℝ) (s * A) B⁻¹, mul_inv, mul_comm (r : ℝ)⁻¹]
  have hsum_κ : ∑ r ∈ Finset.Ico 1 H, (r : ℝ) ^ κ ≤ B ^ (1 + κ - lam) * A ^ (-κ) := by
    have hsr : ∑ r ∈ Finset.Ico 1 H, (r : ℝ) ^ κ ≤ (H : ℝ) ^ (κ + 1) := calc
      ∑ r ∈ Finset.Ico 1 H, (r : ℝ) ^ κ
          ≤ ∑ _r ∈ Finset.Ico 1 H, (H : ℝ) ^ κ := Finset.sum_le_sum fun r hr ↦
            Real.rpow_le_rpow (Nat.cast_nonneg r)
              (by exact_mod_cast (Finset.mem_Ico.mp hr).2.le) hκ0
      _ = ((H - 1 : ℕ) : ℝ) * (H : ℝ) ^ κ := by rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      _ ≤ (H : ℝ) * (H : ℝ) ^ κ := by gcongr; exact_mod_cast Nat.sub_le H 1
      _ = (H : ℝ) ^ (κ + 1) := by
          conv_lhs => lhs; rw [← Real.rpow_one (H : ℝ)]
          rw [← Real.rpow_add hH_pos]; congr 1; ring
    exact hsr.trans hH_κ
  have hsum_inv : ∑ r ∈ Finset.Ico 1 H, (r : ℝ)⁻¹ ≤ A :=
    (sum_Ico_inv_le_one_add_log hH1).trans (by linarith [Real.log_le_log hH_pos hH_le_B, hA_log])
  have hterm1 : (s * A * B⁻¹) ^ κ * B ^ lam * (∑ r ∈ Finset.Ico 1 H, (r : ℝ) ^ κ) ≤ s ^ κ * B := by
    calc _ ≤ (s * A * B⁻¹) ^ κ * B ^ lam * (B ^ (1 + κ - lam) * A ^ (-κ)) := by gcongr
      _ = s ^ κ * (A ^ κ * A ^ (-κ)) * (B ^ (-κ) * B ^ lam * B ^ (1 + κ - lam)) := by
          rw [Real.mul_rpow (by positivity) (inv_nonneg.mpr hB_pos.le),
            Real.mul_rpow hs.le hA.le, Real.inv_rpow hB_pos.le, ← Real.rpow_neg hB_pos.le]; ring
      _ = s ^ κ * B := by
          rw [← Real.rpow_add hA, add_neg_cancel, Real.rpow_zero, mul_one, ← Real.rpow_add hB_pos,
            ← Real.rpow_add hB_pos, show -κ + lam + (1 + κ - lam) = 1 by ring, Real.rpow_one]
  have hterm2 : (s * A * B⁻¹)⁻¹ * (∑ r ∈ Finset.Ico 1 H, (r : ℝ)⁻¹) ≤ s⁻¹ * B := by
    calc _ ≤ (s * A * B⁻¹)⁻¹ * A := by gcongr
      _ = s⁻¹ * B := by field_simp [hs.ne', hA.ne', hB_pos.ne']
  rw [hsplit] at h1
  exact h1.trans ((mul_le_mul_of_nonneg_left (add_le_add hterm1 hterm2) (by positivity)).trans_eq
    (by ring))

private lemma processA_main_le {κ lam s B h A ε ε₀ δ C₀' C_smallB C_main : ℝ} {P₀ P : ℕ}
    {g : ℝ → ℝ} (hκ0 : 0 ≤ κ) (hlam_half : 1 / 2 ≤ lam) (hs : 0 < s) (hB : 1 ≤ B) (hh1 : 1 ≤ h)
    (hhB : h ≤ B) (hA : 0 < A) (hε0 : 0 ≤ ε) (hε_qtr : ε ≤ 1 / 4) (hε_le : ε ≤ ε₀ / 2)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hδ_eq : (s + 1 + (P₀ : ℝ)) * δ = ε₀ / 4)
    (hP : P₀ + 1 ≤ P) (hC₀ : 1 ≤ C₀')
    (hCsb : C_smallB = 2 * δ ^ (-2 * (κ + 1)))
    (hCmain : C_main = Real.sqrt (12 * (1 + C₀' * (s ^ κ + s⁻¹))))
    (hA_log : 1 + Real.log B < A) (hg : HasMonomialScaleOrder P g B h s A ε)
    (hbd₀ : ∀ (B' h' A' : ℝ) (g' : ℝ → ℝ), 1 ≤ B' → 1 ≤ h' → h' ≤ B' → 0 < A' →
      HasMonomialScaleOrder P₀ g' B' h' (s + 1) A' ε₀ →
      ‖∑ n ∈ Finset.Ioc ⌊B'⌋₊ ⌊B' + h'⌋₊, stdExp (g' n)‖ ≤ C₀' * (A' ^ κ * B' ^ lam + A'⁻¹)) :
    ‖∑ n ∈ Finset.Ioc ⌊B⌋₊ ⌊B + h⌋₊, stdExp (g n)‖ ≤
      max 4 (max C_smallB C_main) *
        (A ^ (κ / (2 * κ + 2)) * B ^ ((κ + lam + 1) / (2 * κ + 2)) + A⁻¹) := by
  have hB_pos : 0 < B := by linarith
  have hA_ge1 : 1 ≤ A := by linarith [Real.log_nonneg hB]
  let κ' : ℝ := κ / (2 * κ + 2); let lam' : ℝ := (κ + lam + 1) / (2 * κ + 2)
  have hκ'_nn : 0 ≤ κ' := div_nonneg hκ0 (by linarith)
  have hlam'_nn : 0 ≤ lam' := div_nonneg (by linarith) (by linarith)
  have hMdiff : ((⌊B + h⌋₊ - ⌊B⌋₊ : ℕ) : ℝ) ≤ 2 * B := by
    linarith [Nat.floor_le (show 0 ≤ B + h by linarith),
      (Nat.cast_le (α := ℝ)).mpr (Nat.sub_le ⌊B + h⌋₊ ⌊B⌋₊)]
  have htriv : ‖∑ n ∈ Finset.Ioc ⌊B⌋₊ ⌊B + h⌋₊, stdExp (g n)‖ ≤ 2 * B := by
    refine (norm_sum_le _ _).trans ?_
    simpa only [norm_stdExp, Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul, mul_one] using hMdiff
  let H_real : ℝ := (B ^ (1 + κ - lam) * A ^ (-κ)) ^ (1 / (κ + 1))
  have hH_real_pos : 0 < H_real := by positivity
  have hB_div_sq : (B / (A ^ κ' * B ^ lam')) ^ 2 = H_real := by
    have h1 : B / (A ^ κ' * B ^ lam') = B ^ (1 - lam') * A ^ (-κ') := by
      rw [Real.rpow_sub hB_pos, Real.rpow_one, Real.rpow_neg hA.le]; ring
    have he1 : (1 - lam') * 2 = (1 + κ - lam) * (1 / (κ + 1)) := by
      dsimp [lam']; field_simp [(by positivity : κ + 1 ≠ 0)]; ring
    have he2 : (-κ') * 2 = (-κ) * (1 / (κ + 1)) := by
      dsimp [κ']; field_simp [(by positivity : κ + 1 ≠ 0)]
    rw [h1, mul_pow, ← Real.rpow_natCast (B ^ _), ← Real.rpow_mul hB_pos.le,
      ← Real.rpow_natCast (A ^ _), ← Real.rpow_mul hA.le, show ((2 : ℕ) : ℝ) = 2 from rfl,
      he1, he2, Real.rpow_mul hB_pos.le, Real.rpow_mul hA.le,
      ← Real.mul_rpow (Real.rpow_nonneg hB_pos.le _) (Real.rpow_nonneg hA.le _)]
  by_cases hH_le4 : H_real ≤ 4
  · have hB_le : B ≤ 2 * (A ^ κ' * B ^ lam') := (div_le_iff₀ (by positivity)).mp
      (le_of_sq_le_sq (by rw [hB_div_sq]; linarith) (by positivity))
    have h4_le : (4 : ℝ) ≤ max 4 (max C_smallB C_main) := le_max_left _ _
    nlinarith [inv_nonneg.mpr hA.le]
  push Not at hH_le4
  by_cases hH_big : δ * B < H_real
  · have h1 : (δ * B) ^ (κ + 1) < H_real ^ (κ + 1) :=
      Real.rpow_lt_rpow (by positivity) hH_big (by positivity)
    have hHr_pow : H_real ^ (κ + 1) = B ^ (1 + κ - lam) * A ^ (-κ) := by
      dsimp [H_real]; rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (by positivity),
        Real.rpow_one]
    have hA_neg_le : A ^ (-κ) ≤ 1 := by
      rw [Real.rpow_neg hA.le]; exact inv_le_one_of_one_le₀ (Real.one_le_rpow hA_ge1 hκ0)
    have h2 : (δ ^ (κ + 1) * B ^ lam) * B ^ (1 + κ - lam) < 1 * B ^ (1 + κ - lam) := by
      rw [mul_assoc, ← Real.rpow_add hB_pos, show lam + (1 + κ - lam) = κ + 1 by ring,
        ← Real.mul_rpow hδ0.le hB_pos.le, one_mul]
      exact (h1.trans_eq hHr_pow).trans_le
        (by simpa using mul_le_mul_of_nonneg_left hA_neg_le (by positivity : 0 ≤ B ^ (1 + κ - lam)))
    have h3 : B ^ lam < δ ^ (-(κ + 1)) := by
      have h2' : δ ^ (κ + 1) * B ^ lam < 1 :=
        lt_of_mul_lt_mul_right (by simpa [one_mul] using h2) (by positivity : 0 ≤ B ^ (1 + κ - lam))
      rwa [Real.rpow_neg hδ0.le, lt_inv_comm₀ (by positivity) (by positivity), ← one_div,
        lt_div_iff₀ (by positivity)]
    have hB_half : B ^ (1 / 2 : ℝ) < δ ^ (-(κ + 1)) :=
      (Real.rpow_le_rpow_of_exponent_le hB hlam_half).trans_lt h3
    have hB_lt : B < δ ^ (-2 * (κ + 1)) := by
      have hsq := pow_lt_pow_left₀ hB_half (by positivity) two_ne_zero
      rw [← Real.rpow_natCast (B ^ _), ← Real.rpow_mul hB_pos.le,
        ← Real.rpow_natCast (δ ^ _), ← Real.rpow_mul hδ0.le] at hsq
      push_cast at hsq
      exact (hsq.trans_eq (by ring_nf)).trans_le'
        (by rw [show (1 / 2 : ℝ) * 2 = 1 by norm_num, Real.rpow_one])
    have h_ge1 : 1 ≤ A ^ κ' * B ^ lam' + A⁻¹ := by
      have : 1 ≤ A ^ κ' * B ^ lam' := one_le_mul_of_one_le_of_one_le
        (Real.one_le_rpow hA_ge1 hκ'_nn) (Real.one_le_rpow hB hlam'_nn)
      linarith [inv_nonneg.mpr hA.le]
    have hCsb_nn : 0 ≤ C_smallB := by rw [hCsb]; positivity
    calc ‖∑ n ∈ Finset.Ioc ⌊B⌋₊ ⌊B + h⌋₊, stdExp (g n)‖ ≤ 2 * B := htriv
      _ ≤ C_smallB * 1 := by rw [hCsb]; linarith
      _ ≤ max 4 (max C_smallB C_main) * (A ^ κ' * B ^ lam' + A⁻¹) :=
          (mul_le_mul_of_nonneg_left h_ge1 hCsb_nn).trans
            (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _))
              (by positivity))
  push Not at hH_big
  set H : ℕ := ⌊H_real⌋₊
  have hH1 : 1 ≤ H := Nat.floor_pos.mpr (by linarith)
  have hH_pos : (0 : ℝ) < H := Nat.cast_pos.mpr hH1
  have hH_le_Hreal : (H : ℝ) ≤ H_real := Nat.floor_le hH_real_pos.le
  have hH_le_δB : (H : ℝ) ≤ δ * B := hH_le_Hreal.trans hH_big
  have hH_le_B : (H : ℝ) ≤ B := hH_le_δB.trans (mul_le_of_le_one_left hB_pos.le hδ1)
  have hHreal_le_2H : H_real ≤ 2 * (H : ℝ) := by
    have h4R : (4 : ℝ) ≤ H := by exact_mod_cast Nat.le_floor (by exact_mod_cast hH_le4.le)
    linarith [Nat.lt_floor_add_one H_real]
  set M₁ : ℕ := ⌊B⌋₊; set M₂ : ℕ := ⌊B + h⌋₊
  have hw_ratio : ((M₂ - M₁ : ℕ) + (H : ℝ)) / H ≤ 3 * B / H :=
    div_le_div_of_nonneg_right (by linarith) hH_pos.le
  have hweyl := norm_sum_Ioc_nat_sq_le_weylVanDerCorput (M₁ := M₁) (M₂ := M₂) (H := H)
    (ξ := fun n ↦ stdExp (g n)) hH1
  have hdiag : ∑ m ∈ Finset.Ioc M₁ M₂, ‖stdExp (g m)‖ ^ 2 ≤ 2 * B := by
    simpa [norm_stdExp, Nat.card_Ioc] using hMdiff
  have hH_κ : (H : ℝ) ^ (κ + 1) ≤ B ^ (1 + κ - lam) * A ^ (-κ) := by
    refine (Real.rpow_le_rpow hH_pos.le hH_le_Hreal (by positivity)).trans_eq ?_
    dsimp [H_real]
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (by positivity), Real.rpow_one]
  have hsum_r_bound := processA_inner_sum_le hκ0 hlam_half hs hB hhB hA hε0 hε_qtr
    hε_le hδ0 hδ_eq hP hC₀ hH1 hH_le_δB hH_le_B hA_log hH_κ hg hbd₀
  have hsq_bound : ‖∑ n ∈ Finset.Ioc M₁ M₂, stdExp (g n)‖ ^ 2 ≤
      C_main ^ 2 * (A ^ κ' * B ^ lam') ^ 2 := by
    have h1 : (((M₂ - M₁ : ℕ) + H : ℝ) / H) * ∑ m ∈ Finset.Ioc M₁ M₂, ‖stdExp (g m)‖ ^ 2 ≤
        6 * (B ^ 2 / H) :=
      (mul_le_mul hw_ratio hdiag (by positivity) (by positivity)).trans_eq (by ring)
    have hw2 : 2 * ((M₂ - M₁ : ℕ) + H : ℝ) / H ≤ 6 * B / H := by
      rw [mul_div_assoc]; exact (mul_le_mul_of_nonneg_left hw_ratio zero_le_two).trans_eq (by ring)
    have h2 : (2 * ((M₂ - M₁ : ℕ) + H : ℝ) / H) *
          ∑ r ∈ Finset.Ico 1 H, (1 - (r : ℝ) / H) *
            (∑ m ∈ Finset.Ioc M₁ (M₂ - r), stdExp (g (m + r)) * star (stdExp (g m))).re ≤
        6 * C₀' * (s ^ κ + s⁻¹) * (B ^ 2 / H) := by
      rcases le_total 0 (∑ r ∈ Finset.Ico 1 H, (1 - (r : ℝ) / H) *
          (∑ m ∈ Finset.Ioc M₁ (M₂ - r), stdExp (g (m + r)) * star (stdExp (g m))).re) with
        hs0 | hs0
      · exact (mul_le_mul hw2 hsum_r_bound hs0 (by positivity)).trans_eq (by ring)
      · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) hs0).trans (by positivity)
    have h3 : B ^ 2 / H ≤ 2 * (A ^ κ' * B ^ lam') ^ 2 := calc
      B ^ 2 / H ≤ B ^ 2 / (H_real / 2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
      _ = 2 * (B ^ 2 / H_real) := by ring
      _ = 2 * (A ^ κ' * B ^ lam') ^ 2 := by
          rw [← hB_div_sq, div_pow]; field_simp [(by positivity : A ^ κ' * B ^ lam' ≠ 0)]
    rw [hCmain, Real.sq_sqrt (by positivity)]
    calc ‖∑ n ∈ Finset.Ioc M₁ M₂, stdExp (g n)‖ ^ 2
        ≤ (((M₂ - M₁ : ℕ) + H : ℝ) / H) * ∑ m ∈ Finset.Ioc M₁ M₂, ‖stdExp (g m)‖ ^ 2 +
            (2 * ((M₂ - M₁ : ℕ) + H : ℝ) / H) * ∑ r ∈ Finset.Ico 1 H, (1 - (r : ℝ) / H) *
              (∑ m ∈ Finset.Ioc M₁ (M₂ - r), stdExp (g (m + r)) * star (stdExp (g m))).re := by
          simpa only [Nat.cast_add] using hweyl
      _ ≤ 6 * (1 + C₀' * (s ^ κ + s⁻¹)) * (B ^ 2 / H) := by linarith
      _ ≤ 12 * (1 + C₀' * (s ^ κ + s⁻¹)) * (A ^ κ' * B ^ lam') ^ 2 := by
          nlinarith [show 0 ≤ 6 * (1 + C₀' * (s ^ κ + s⁻¹)) by positivity]
  rw [← mul_pow] at hsq_bound
  have hnorm_le' := le_of_sq_le_sq hsq_bound (by rw [hCmain]; positivity)
  have hCm_nn : 0 ≤ C_main := by rw [hCmain]; positivity
  calc ‖∑ n ∈ Finset.Ioc M₁ M₂, stdExp (g n)‖ ≤ C_main * (A ^ κ' * B ^ lam') := hnorm_le'
    _ ≤ C_main * (A ^ κ' * B ^ lam' + A⁻¹) :=
        mul_le_mul_of_nonneg_left (by linarith [inv_nonneg.mpr hA.le]) hCm_nn
    _ ≤ max 4 (max C_smallB C_main) * (A ^ κ' * B ^ lam' + A⁻¹) := by
        gcongr; exact (le_max_right _ _).trans (le_max_right _ _)

/-- **Graham--Kolesnik Process A** (Weyl--van der Corput differencing closure). -/
theorem IsSmoothExponentPair.processA {κ lam : ℝ} (hkl : IsSmoothExponentPair κ lam) :
    IsSmoothExponentPair (κ / (2 * κ + 2)) ((κ + lam + 1) / (2 * κ + 2)) := by
  rcases isSmoothExponentPair_iff.mp hkl with ⟨hκ0, hκ_half, hlam_half, hlam1, hpair⟩
  have hκ'_nn : 0 ≤ κ / (2 * κ + 2) := div_nonneg hκ0 (by linarith)
  have hκ'_le_sixth : κ / (2 * κ + 2) ≤ 1 / 6 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hlam'_ge_twothird : 2 / 3 ≤ (κ + lam + 1) / (2 * κ + 2) := by
    rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
  have hlam'_le_one : (κ + lam + 1) / (2 * κ + 2) ≤ 1 := by
    rw [div_le_one (by linarith)]; linarith
  rw [isSmoothExponentPair_iff]
  refine ⟨hκ'_nn, hκ'_le_sixth.trans (by norm_num), le_trans (by norm_num) hlam'_ge_twothird,
    hlam'_le_one, fun s hs ↦ ?_⟩
  obtain ⟨P₀, ε₀, hε₀_pos, _, C₀, _, hbd₀⟩ := hpair (s + 1) (by positivity)
  obtain ⟨P_hh, ε_hh, hεhh0, _, C_hh, _, hbd_hh⟩ :=
    (isSmoothExponentPair_iff.mp isSmoothExponentPair_half_half).2.2.2.2 s hs
  let C₀' : ℝ := max C₀ 1; let P : ℕ := max (P₀ + 1) (max P_hh 2)
  let ε : ℝ := min (min (ε₀ / 2) (1 / 4)) ε_hh
  have hε_pos : 0 < ε := lt_min (lt_min (half_pos hε₀_pos) (by norm_num)) hεhh0
  have hε_qtr : ε ≤ 1 / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have hε_half : ε < 1 / 2 := hε_qtr.trans_lt (by norm_num)
  let δ : ℝ := ε₀ / (4 * (s + 1 + (P₀ : ℝ)))
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  have hδ_le_one : δ ≤ 1 := by
    dsimp [δ]; rw [div_le_one (by positivity)]; nlinarith [Nat.cast_nonneg (α := ℝ) P₀]
  have hδ_eq : (s + 1 + (P₀ : ℝ)) * δ = ε₀ / 4 := by
    dsimp [δ]; field_simp [(by positivity : s + 1 + (P₀ : ℝ) ≠ 0)]
  let C_kl : ℝ := (2 : ℝ) ^ s / (1 - ε) + 3; let C_log : ℝ := 2 * C_hh
  let C_smallB : ℝ := 2 * δ ^ (-2 * (κ + 1))
  let C_main : ℝ := Real.sqrt (12 * (1 + C₀' * (s ^ κ + s⁻¹)))
  let C_out : ℝ := max (max C_kl C_log) (max 4 (max C_smallB C_main))
  have hC_out_pos : 0 < C_out :=
    lt_of_lt_of_le (by norm_num : (0 : ℝ) < 4) ((le_max_left _ _).trans (le_max_right _ _))
  refine ⟨P, ε, hε_pos, hε_half, C_out, hC_out_pos, fun B h A g hB hh1 hhB hA hg ↦ ?_⟩
  by_cases hA_log : A ≤ 1 + Real.log B
  · exact (processA_smallA_le hκ0 (le_trans (le_max_right _ _) (le_max_right _ _))
      (le_trans (le_max_left _ _) (le_max_right _ _)) hB hh1 hhB hA hε_pos.le hε_half
      (min_le_right _ _) hκ'_le_sixth hlam'_ge_twothird rfl rfl hA_log hg hbd_hh).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  push Not at hA_log
  exact (processA_main_le hκ0 hlam_half hs hB hh1 hhB hA hε_pos.le hε_qtr
    ((min_le_left _ _).trans (min_le_left _ _)) hδ_pos hδ_le_one hδ_eq (le_max_left _ _)
    (le_max_right _ _) rfl rfl hA_log hg fun B' h' A' g' hB' hh1' hhB' hA' hg' ↦
      (hbd₀ B' h' A' g' hB' hh1' hhB' hA' hg').trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

end ProcessA

end CircleMethod
