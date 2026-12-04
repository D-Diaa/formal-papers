module

public import PaperLib.Computability.ProbabilisticProof.ProductInfluence

/-!
# Gowers Uniformity Norms, Four-Function Fourier Sums, and Low-Influence Bounds

This module establishes the four-function Fourier correlation identity, $L^1$ character-product
estimates, and the quantitative Samorodnitsky–Trevisan bounds relating Gowers $U^d$ uniformity
functionals to maximum coordinate influence on finite abelian product groups $\prod_{j \in \iota}
G_j$ and Boolean hypercubes $(\iota \to \mathrm{Bool}) \to \mathbb{R}$:

1. **Four-function Fourier correlation identity and $L^1$ spectral bound**:
   - `AddCommGroup.expect_four_shift_eq_sum_charFourierCoeff`: exact character expansion of
     $\mathbb{E}_{x, y, z}[f_0(x)\,\overline{f_1(x + y)}\,\overline{f_2(x + z)}\,f_3(x + y + z)]$.
   - `AddCommGroup.sum_four_norm_charFourierCoeff_le` and
     `AddCommGroup.sum_ne_zero_four_charFourierCoeff_le_of_prodCrossInf_le`: four-function Fourier
     product bounds under small Fourier modulus or small $4$-way cross-influence.
2. **Low influence implies small Gowers uniformity**:
   - `AddCommGroup.gowersBoxDiag_two_re_le`, `AddCommGroup.gowersBoxDiag_re_le_of_norm_le_one`,
     and `AddCommGroup.gowersBoxDiag_re_le_six_pow`: $(6^{d-1} - 1)/5 \le 6^{d-1}$ bound on any
     finite abelian product group.
   - `BooleanFunction.gowersBoxDiag_re_boolToZModComplex_le_of_isBoolValued` and
     `BooleanFunction.gowersBoxDiag_re_boolToZModComplex_le`: sharp $(2^{d-1} - 1)$ bound on
     $\{-1, 1\}$ and $(4^{d-1} - 1)/3$ bound on $[-1, 1]$.

## Main declarations

* `AddCommGroup.expect_four_shift_eq_sum_charFourierCoeff`,
  `AddCommGroup.sum_four_norm_charFourierCoeff_le`,
  `AddCommGroup.sum_ne_zero_four_charFourierCoeff_le_of_prodCrossInf_le`.
* `AddCommGroup.gowersBoxDiag_two_re_le`, `AddCommGroup.gowersBoxDiag_re_le_of_norm_le_one`,
  `AddCommGroup.gowersBoxDiag_re_le_six_pow`.
* `BooleanFunction.coordInf_shift_zmodTwo`,
  `BooleanFunction.gowersBoxDiag_re_boolToZModComplex_le_of_isBoolValued`,
  `BooleanFunction.gowersBoxDiag_re_boolToZModComplex_le`.
* `BooleanFunction.longCode`, `BooleanFunction.foldBoolFun`,
  `BooleanFunction.cubeExpect_foldBoolFun`, `BooleanFunction.foldBoolFun_longCode`,
  `BooleanFunction.permBoolFun`, `BooleanFunction.permBoolFun_longCode`,
  `BooleanFunction.lowDegCoordInf_permBoolFun`.
-/

@[expose] public section
noncomputable section

open Finset
open scoped BigOperators

namespace AddCommGroup

/-! ### 1. Four-Function Fourier Identity and Spectral Product Inequality -/

section FourFunctionFourier

private lemma norm_expect_le_c {κ : Type*} (s : Finset κ) (g : κ → ℂ) :
    ‖𝔼 i ∈ s, g i‖ ≤ 𝔼 i ∈ s, ‖g i‖ := by
  simp only [expect_eq_sum_div_card, norm_div, Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (norm_sum_le s g) (Nat.cast_nonneg _)

private lemma parityConj_mul_c (k : ℕ) (z w : ℂ) :
    parityConj k (z * w) = parityConj k z * parityConj k w := by
  by_cases hk : Even k <;> simp [parityConj_def, hk]

private lemma norm_parityConj_c (k : ℕ) (z : ℂ) : ‖parityConj k z‖ = ‖z‖ := by
  by_cases hk : Even k <;> simp [parityConj_def, hk]

/-- **Four-function Fourier identity**: on any finite abelian group $H$,
$$\mathbb{E}_{x, y, z \in H}\left[f_0(x)\,\overline{f_1(x + y)}\,\overline{f_2(x + z)}\,
  f_3(x + y + z)\right] = \sum_{\chi \in \widehat{H}} \widehat{f_0}(\chi)\,
  \overline{\widehat{f_1}(\chi)}\,\overline{\widehat{f_2}(\chi)}\,\widehat{f_3}(\chi).$$ -/
theorem expect_four_shift_eq_sum_charFourierCoeff {H : Type*} [AddCommGroup H] [Fintype H]
    (f₀ f₁ f₂ f₃ : H → ℂ) :
    (𝔼 x : H, 𝔼 y : H, 𝔼 z : H,
        f₀ x * starRingEnd ℂ (f₁ (x + y)) * starRingEnd ℂ (f₂ (x + z)) * f₃ (x + y + z)) =
      ∑ χ : AddChar H ℂ, AddChar.charFourierCoeff f₀ χ *
        starRingEnd ℂ (AddChar.charFourierCoeff f₁ χ) *
        starRingEnd ℂ (AddChar.charFourierCoeff f₂ χ) *
        AddChar.charFourierCoeff f₃ χ := by
  have hreindex : ∀ x : H,
      (𝔼 y : H, 𝔼 z : H,
          f₀ x * starRingEnd ℂ (f₁ (x + y)) * starRingEnd ℂ (f₂ (x + z)) * f₃ (x + y + z)) =
        𝔼 u : H, 𝔼 v : H,
          f₀ x * starRingEnd ℂ (f₁ u) * starRingEnd ℂ (f₂ v) * f₃ (u + v - x) := by
    intro x
    have inner_eq : ∀ y : H,
        (𝔼 z : H,
            f₀ x * starRingEnd ℂ (f₁ (x + y)) * starRingEnd ℂ (f₂ (x + z)) * f₃ (x + y + z)) =
          𝔼 v : H,
            f₀ x * starRingEnd ℂ (f₁ (x + y)) * starRingEnd ℂ (f₂ v) * f₃ ((x + y) + v - x) := by
      intro y
      refine Fintype.expect_equiv (Equiv.addLeft x) _ _ fun z ↦ ?_
      have harg : x + y + z = (x + y) + (x + z) - x := by abel
      rw [harg]; rfl
    simp_rw [inner_eq]
    exact Fintype.expect_equiv (Equiv.addLeft x) _ _ fun _ ↦ rfl
  simp_rw [hreindex]
  have hexpand : ∀ x u v : H,
      f₀ x * starRingEnd ℂ (f₁ u) * starRingEnd ℂ (f₂ v) * f₃ (u + v - x) =
        ∑ χ : AddChar H ℂ, AddChar.charFourierCoeff f₃ χ *
          (f₀ x * starRingEnd ℂ (χ x)) *
          (starRingEnd ℂ (f₁ u) * χ u) *
          (starRingEnd ℂ (f₂ v) * χ v) := by
    intro x u v
    conv_lhs => rw [← AddChar.sum_charFourierCoeff_mul_char f₃ (u + v - x)]
    rw [mul_sum]
    refine sum_congr rfl fun χ _ ↦ ?_
    have hchar : χ (u + v - x) = χ u * χ v * starRingEnd ℂ (χ x) := by
      rw [sub_eq_add_neg, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul,
        AddChar.map_neg_eq_inv, AddChar.inv_apply_eq_conj]
    rw [hchar]
    ring
  simp_rw [hexpand, expect_sum_comm]
  refine sum_congr rfl fun χ _ ↦ ?_
  have hconj_coeff : ∀ g : H → ℂ,
      (𝔼 w : H, starRingEnd ℂ (g w) * χ w) = starRingEnd ℂ (AddChar.charFourierCoeff g χ) := by
    intro g
    rw [AddChar.charFourierCoeff_apply, map_expect]
    exact expect_congr rfl fun w _ ↦ by simp
  simp_rw [← mul_expect, hconj_coeff f₂, ← expect_mul, ← mul_expect, hconj_coeff f₁,
    ← expect_mul, ← mul_expect]
  rw [← AddChar.charFourierCoeff_apply f₀ χ]
  ring

private lemma four_prod_le_half_mul_sum_sq {u₀ u₁ u₂ u₃ η : ℝ}
    (hu₀ : 0 ≤ u₀) (hu₁ : 0 ≤ u₁) (hu₂ : 0 ≤ u₂) (hu₃ : 0 ≤ u₃)
    (hb₀ : u₀ ≤ 1) (hb₁ : u₁ ≤ 1) (hb₂ : u₂ ≤ 1) (hb₃ : u₃ ≤ 1) (hη : 0 ≤ η)
    (hmin : u₀ ≤ η ∨ u₁ ≤ η ∨ u₂ ≤ η ∨ u₃ ≤ η) :
    u₀ * u₁ * u₂ * u₃ ≤ (η / 2) * (u₀ ^ 2 + u₁ ^ 2 + u₂ ^ 2 + u₃ ^ 2) := by
  rcases hmin with h0 | h1 | h2 | h3
  · have h01 : u₀ * u₁ ≤ η := by nlinarith
    have h23 : 2 * (u₂ * u₃) ≤ u₂ ^ 2 + u₃ ^ 2 := by nlinarith [sq_nonneg (u₂ - u₃)]
    nlinarith [sq_nonneg u₀, sq_nonneg u₁, mul_nonneg hu₂ hu₃]
  · have h01 : u₀ * u₁ ≤ η := by nlinarith
    have h23 : 2 * (u₂ * u₃) ≤ u₂ ^ 2 + u₃ ^ 2 := by nlinarith [sq_nonneg (u₂ - u₃)]
    nlinarith [sq_nonneg u₀, sq_nonneg u₁, mul_nonneg hu₂ hu₃]
  · have h23 : u₂ * u₃ ≤ η := by nlinarith
    have h01 : 2 * (u₀ * u₁) ≤ u₀ ^ 2 + u₁ ^ 2 := by nlinarith [sq_nonneg (u₀ - u₁)]
    nlinarith [sq_nonneg u₂, sq_nonneg u₃, mul_nonneg hu₀ hu₁]
  · have h23 : u₂ * u₃ ≤ η := by nlinarith
    have h01 : 2 * (u₀ * u₁) ≤ u₀ ^ 2 + u₁ ^ 2 := by nlinarith [sq_nonneg (u₀ - u₁)]
    nlinarith [sq_nonneg u₂, sq_nonneg u₃, mul_nonneg hu₀ hu₁]

private lemma norm_charFourierCoeff_le_one {H : Type*} [AddCommGroup H] [Fintype H]
    {f : H → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) (χ : AddChar H ℂ) :
    ‖AddChar.charFourierCoeff f χ‖ ≤ 1 := by
  rw [AddChar.charFourierCoeff_apply]
  refine (norm_expect_le_c univ _).trans ?_
  refine expect_le univ_nonempty fun x _ ↦ ?_
  rw [norm_mul, RingHomIsometric.norm_map, AddChar.norm_apply, mul_one]
  exact hf x

private lemma sum_norm_charFourierCoeff_sq_le_one {H : Type*} [AddCommGroup H] [Fintype H]
    {f : H → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) :
    (∑ χ : AddChar H ℂ, ‖AddChar.charFourierCoeff f χ‖ ^ 2) ≤ 1 := by
  rw [← AddChar.expect_norm_sq_eq_sum_charFourierCoeff]
  exact expect_le univ_nonempty fun x _ ↦ pow_le_one₀ (norm_nonneg _) (hf x)

/-- **Four-function Fourier $L^1$ bound**: for pointwise $1$-bounded functions
$F_0, F_1, F_2, F_3 : H \to \mathbb{C}$ on a finite abelian group $H$ and any subset
$s \subseteq \widehat{H}$ on which $\min_{r < 4} \|\widehat{F_r}(\chi)\| \le \eta$ ($\eta \ge 0$),
$$\sum_{\chi \in s} \prod_{r \in \mathrm{Fin}\,4} \|\widehat{F_r}(\chi)\| \le 2\eta \le 4\eta.$$ -/
theorem sum_four_norm_charFourierCoeff_le {H : Type*} [AddCommGroup H] [Fintype H]
    (s : Finset (AddChar H ℂ)) {F : Fin 4 → H → ℂ} (hF : ∀ r x, ‖F r x‖ ≤ 1)
    {η : ℝ} (hη : 0 ≤ η)
    (hmin : ∀ χ ∈ s, ∃ r : Fin 4, ‖AddChar.charFourierCoeff (F r) χ‖ ≤ η) :
    (∑ χ ∈ s, ∏ r : Fin 4, ‖AddChar.charFourierCoeff (F r) χ‖) ≤ 2 * η := by
  have hterm : ∀ χ ∈ s, (∏ r : Fin 4, ‖AddChar.charFourierCoeff (F r) χ‖) ≤
      (η / 2) * ∑ r : Fin 4, ‖AddChar.charFourierCoeff (F r) χ‖ ^ 2 := by
    intro χ hχ
    rw [Fin.prod_univ_four, Fin.sum_univ_four]
    obtain ⟨r, hr⟩ := hmin χ hχ
    have hor : ‖AddChar.charFourierCoeff (F 0) χ‖ ≤ η ∨
        ‖AddChar.charFourierCoeff (F 1) χ‖ ≤ η ∨
        ‖AddChar.charFourierCoeff (F 2) χ‖ ≤ η ∨
        ‖AddChar.charFourierCoeff (F 3) χ‖ ≤ η := by
      fin_cases r
      · exact Or.inl hr
      · exact Or.inr (Or.inl hr)
      · exact Or.inr (Or.inr (Or.inl hr))
      · exact Or.inr (Or.inr (Or.inr hr))
    have hmul_assoc : ‖AddChar.charFourierCoeff (F 0) χ‖ * ‖AddChar.charFourierCoeff (F 1) χ‖ *
        ‖AddChar.charFourierCoeff (F 2) χ‖ * ‖AddChar.charFourierCoeff (F 3) χ‖ ≤
        (η / 2) * (‖AddChar.charFourierCoeff (F 0) χ‖ ^ 2 +
          ‖AddChar.charFourierCoeff (F 1) χ‖ ^ 2 +
          ‖AddChar.charFourierCoeff (F 2) χ‖ ^ 2 +
          ‖AddChar.charFourierCoeff (F 3) χ‖ ^ 2) :=
      four_prod_le_half_mul_sum_sq (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
        (norm_charFourierCoeff_le_one (hF 0) χ) (norm_charFourierCoeff_le_one (hF 1) χ)
        (norm_charFourierCoeff_le_one (hF 2) χ) (norm_charFourierCoeff_le_one (hF 3) χ) hη hor
    linarith
  calc (∑ χ ∈ s, ∏ r : Fin 4, ‖AddChar.charFourierCoeff (F r) χ‖)
    _ ≤ ∑ χ ∈ s, (η / 2) * ∑ r : Fin 4, ‖AddChar.charFourierCoeff (F r) χ‖ ^ 2 :=
        sum_le_sum hterm
    _ = (η / 2) * ∑ r : Fin 4, ∑ χ ∈ s, ‖AddChar.charFourierCoeff (F r) χ‖ ^ 2 := by
        rw [← mul_sum, sum_comm]
    _ ≤ (η / 2) * ∑ _r : Fin 4, (1 : ℝ) := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun r _ ↦ ?_) (by positivity)
        exact (sum_le_sum_of_subset_of_nonneg (subset_univ s) (fun _ _ _ ↦ sq_nonneg _)).trans
          (sum_norm_charFourierCoeff_sq_le_one (hF r))
    _ = 2 * η := by simp only [sum_const, card_univ, Fintype.card_fin]; ring

/-- Nontrivial-character four-function sum bound from $4$-way cross-influence on a product
abelian group $\prod_{j \in \iota} G_j$. -/
theorem sum_ne_zero_four_charFourierCoeff_le_of_prodCrossInf_le {ι : Type*} [Fintype ι]
    [DecidableEq ι] {G : ι → Type*} [∀ j, AddCommGroup (G j)] [∀ j, Fintype (G j)]
    {F : Fin 4 → (∀ j, G j) → ℂ} (hF : ∀ r x, ‖F r x‖ ≤ 1) {ε : ℝ} (hε : 0 ≤ ε)
    (hcross : ∀ i : ι, prodCrossInf 4 i F ≤ ε) :
    ‖∑ χ ∈ (univ : Finset (AddChar (∀ j, G j) ℂ)).erase 0,
        AddChar.charFourierCoeff (F 0) χ *
          starRingEnd ℂ (AddChar.charFourierCoeff (F 1) χ) *
          starRingEnd ℂ (AddChar.charFourierCoeff (F 2) χ) *
          AddChar.charFourierCoeff (F 3) χ‖ ≤ 2 * Real.sqrt ε := by
  classical
  refine (norm_sum_le _ _).trans ?_
  have hnorm_eq : ∀ χ : AddChar (∀ j, G j) ℂ,
      ‖AddChar.charFourierCoeff (F 0) χ *
          starRingEnd ℂ (AddChar.charFourierCoeff (F 1) χ) *
          starRingEnd ℂ (AddChar.charFourierCoeff (F 2) χ) *
          AddChar.charFourierCoeff (F 3) χ‖ =
        ∏ r : Fin 4, ‖AddChar.charFourierCoeff (F r) χ‖ := by
    intro χ
    rw [Fin.prod_univ_four]
    simp only [norm_mul, RingHomIsometric.norm_map]
  simp_rw [hnorm_eq]
  refine sum_four_norm_charFourierCoeff_le (univ.erase 0) hF (Real.sqrt_nonneg ε) ?_
  intro χ hχ
  have hχ_ne : χ ≠ 0 := ne_of_mem_erase hχ
  obtain ⟨i, hi⟩ := AddChar.exists_dependsOnCoord_of_ne_zero hχ_ne
  have hcard4 : (univ : Finset (Fin 4)).card = 4 := by decide
  obtain ⟨r, -, hrle⟩ := (prodCrossInf_le_iff (by decide) i F hε).mp (hcross i) univ hcard4
  refine ⟨r, ?_⟩
  rw [← Real.sqrt_sq (norm_nonneg _)]
  exact Real.sqrt_le_sqrt ((norm_charFourierCoeff_sq_le_prodCoordInf (F r) hi).trans hrle)

end FourFunctionFourier

/-! ### 2. Low Influence Implies Small Gowers Uniformity -/

section GowersUniformityVsInfluence

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {G : ι → Type*}
  [∀ j, AddCommGroup (G j)] [∀ j, Fintype (G j)]

private lemma gowersBoxDiag_one_re_eq_norm_expect_sq {H : Type*} [AddCommGroup H] [Fintype H]
    (f : H → ℂ) : (gowersBoxDiag 1 f).re = ‖𝔼 x : H, f x‖ ^ 2 := by
  have h1 := gowersNorm_pow_two_pow (le_refl 1) f
  rw [pow_one, gowersNorm_one_eq_norm_expect] at h1
  exact h1.symm

private lemma expect_gowersBoxDiag_one_mulDeriv {H : Type*} [AddCommGroup H] [Fintype H]
    (f : H → ℂ) :
    (𝔼 t : H, (gowersBoxDiag 1 (mulDeriv t f)).re) = (gowersBoxDiag 2 f).re := by
  simp_rw [gowersBoxDiag_one_re_eq_norm_expect_sq]
  rw [← gowersNorm_two_pow_four_eq_expect, show (4 : ℕ) = 2 ^ 2 from rfl,
    gowersNorm_pow_two_pow (by decide : 1 ≤ 2)]

/-- **$U^2$ vs. maximum influence bound**: for $f : (\prod_j G_j) \to \mathbb{C}$ satisfying
$\|f(x)\| \le 1$,
$$(\mathrm{gowersBoxDiag}\,2\,f).\mathrm{re}
  \le (\mathrm{gowersBoxDiag}\,1\,f).\mathrm{re} + \max_{i \in \iota} \mathrm{Inf}_i(f).$$ -/
theorem gowersBoxDiag_two_re_le {f : (∀ j, G j) → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) :
    (gowersBoxDiag 2 f).re ≤ (gowersBoxDiag 1 f).re + maxProdCoordInf f := by
  classical
  have hdiag2 : (gowersBoxDiag 2 f).re = ∑ χ : AddChar (∀ j, G j) ℂ,
      ‖AddChar.charFourierCoeff f χ‖ ^ 4 := by
    rw [← gowersNorm_pow_two_pow (by decide : 1 ≤ 2) f]
    exact AddChar.gowersNorm_two_pow_four_eq_sum_charFourierCoeff f
  rw [hdiag2, ← add_sum_erase univ (fun χ ↦ ‖AddChar.charFourierCoeff f χ‖ ^ 4) (mem_univ 0)]
  have h0_eq : AddChar.charFourierCoeff f 0 = 𝔼 x : (∀ j, G j), f x := by
    rw [AddChar.charFourierCoeff_apply]
    simp
  have h0_le : ‖AddChar.charFourierCoeff f 0‖ ^ 4 ≤ (gowersBoxDiag 1 f).re := by
    rw [gowersBoxDiag_one_re_eq_norm_expect_sq, ← h0_eq]
    have hc1 : ‖AddChar.charFourierCoeff f 0‖ ≤ 1 := norm_charFourierCoeff_le_one hf 0
    have hsq1 : ‖AddChar.charFourierCoeff f 0‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hc1
    calc ‖AddChar.charFourierCoeff f 0‖ ^ 4
      _ = ‖AddChar.charFourierCoeff f 0‖ ^ 2 * ‖AddChar.charFourierCoeff f 0‖ ^ 2 := by ring
      _ ≤ ‖AddChar.charFourierCoeff f 0‖ ^ 2 * 1 :=
          mul_le_mul_of_nonneg_left hsq1 (sq_nonneg _)
      _ = ‖AddChar.charFourierCoeff f 0‖ ^ 2 := mul_one _
  have hrest : (∑ χ ∈ univ.erase 0, ‖AddChar.charFourierCoeff f χ‖ ^ 4) ≤ maxProdCoordInf f := by
    calc (∑ χ ∈ univ.erase 0, ‖AddChar.charFourierCoeff f χ‖ ^ 4)
      _ ≤ ∑ χ ∈ univ.erase 0, maxProdCoordInf f * ‖AddChar.charFourierCoeff f χ‖ ^ 2 := by
          refine sum_le_sum fun χ hχ ↦ ?_
          have hne : χ ≠ 0 := ne_of_mem_erase hχ
          have hinf := norm_charFourierCoeff_sq_le_maxProdCoordInf f hne
          calc ‖AddChar.charFourierCoeff f χ‖ ^ 4
            _ = ‖AddChar.charFourierCoeff f χ‖ ^ 2 * ‖AddChar.charFourierCoeff f χ‖ ^ 2 := by ring
            _ ≤ maxProdCoordInf f * ‖AddChar.charFourierCoeff f χ‖ ^ 2 :=
                mul_le_mul_of_nonneg_right hinf (sq_nonneg _)
      _ = maxProdCoordInf f * ∑ χ ∈ univ.erase 0, ‖AddChar.charFourierCoeff f χ‖ ^ 2 :=
          (mul_sum _ _ _).symm
      _ ≤ maxProdCoordInf f * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ (maxProdCoordInf_nonneg f)
          exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ ↦ sq_nonneg _)).trans
            (sum_norm_charFourierCoeff_sq_le_one hf)
      _ = maxProdCoordInf f := mul_one _
  exact add_le_add h0_le hrest

/-- **Low influence implies small Gowers uniformity on finite abelian product groups**:
for $d \ge 1$ and $f : (\prod_{j \in \iota} G_j) \to \mathbb{C}$
satisfying $\|f(x)\| \le 1$,
$$(\mathrm{gowersBoxDiag}\,d\,f).\mathrm{re}
  \le (\mathrm{gowersBoxDiag}\,1\,f).\mathrm{re}
    + \frac{6^{d - 1} - 1}{5} \max_{i \in \iota} \mathrm{Inf}_i(f).$$ -/
theorem gowersBoxDiag_re_le_of_norm_le_one {d : ℕ} (hd : 1 ≤ d) {f : (∀ j, G j) → ℂ}
    (hf : ∀ x, ‖f x‖ ≤ 1) :
    (gowersBoxDiag d f).re ≤
      (gowersBoxDiag 1 f).re + ((6 : ℝ) ^ (d - 1) - 1) / 5 * maxProdCoordInf f := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd
  clear hd
  induction k generalizing f with
  | zero => simp
  | succ k ih =>
    have hre_succ : (gowersBoxDiag (k + 1 + 1) f).re =
        𝔼 t : (∀ j, G j), (gowersBoxDiag (k + 1) (mulDeriv t f)).re := by
      have hc := congr_arg Complex.re
        (gowersBoxDiag_succ_eq_expect_mulDeriv (Nat.le_add_left 1 k) f)
      rwa [Complex.re_expect] at hc
    rw [hre_succ]
    have hnorm_md : ∀ t x : (∀ j, G j), ‖mulDeriv t f x‖ ≤ 1 := fun t x ↦ by
      rw [mulDeriv_apply, norm_mul, RingHomIsometric.norm_map]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hf (x + t))).trans (hf x)
    have hinf_md : ∀ t : (∀ j, G j), maxProdCoordInf (mulDeriv t f) ≤ 6 * maxProdCoordInf f := by
      intro t
      rw [maxProdCoordInf_le_iff _ (mul_nonneg (by norm_num) (maxProdCoordInf_nonneg f))]
      intro i
      have hmd_eq : mulDeriv t f = fun x ↦ f (x + t) * starRingEnd ℂ (f x) := rfl
      rw [hmd_eq]
      have hle := prodCoordInf_mul_le i (f := fun x ↦ f (x + t))
        (g := fun x ↦ starRingEnd ℂ (f x)) (fun x ↦ hf (x + t))
        (fun x ↦ by rw [RingHomIsometric.norm_map]; exact hf x)
      rw [prodCoordInf_translate, prodCoordInf_conj] at hle
      have hi := prodCoordInf_le_maxProdCoordInf i f
      linarith
    have hstep : ∀ t : (∀ j, G j),
        (gowersBoxDiag (k + 1) (mulDeriv t f)).re ≤
          (gowersBoxDiag 1 (mulDeriv t f)).re +
            ((6 : ℝ) ^ k - 1) / 5 * (6 * maxProdCoordInf f) := by
      intro t
      have iht := ih (hnorm_md t)
      simp only [Nat.add_sub_cancel] at iht
      have h6_nn : 0 ≤ ((6 : ℝ) ^ k - 1) / 5 := by
        have h1 : (1 : ℝ) ≤ (6 : ℝ) ^ k := one_le_pow₀ (by norm_num)
        linarith
      exact iht.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hinf_md t) h6_nn))
    calc (𝔼 t : (∀ j, G j), (gowersBoxDiag (k + 1) (mulDeriv t f)).re)
      _ ≤ 𝔼 t : (∀ j, G j), ((gowersBoxDiag 1 (mulDeriv t f)).re +
            ((6 : ℝ) ^ k - 1) / 5 * (6 * maxProdCoordInf f)) :=
          expect_le_expect fun t _ ↦ hstep t
      _ = (gowersBoxDiag 2 f).re + ((6 : ℝ) ^ k - 1) / 5 * (6 * maxProdCoordInf f) := by
          rw [expect_add_distrib, expect_gowersBoxDiag_one_mulDeriv, expect_const univ_nonempty]
      _ ≤ ((gowersBoxDiag 1 f).re + maxProdCoordInf f) +
            ((6 : ℝ) ^ k - 1) / 5 * (6 * maxProdCoordInf f) :=
          add_le_add (gowersBoxDiag_two_re_le hf) le_rfl
      _ = (gowersBoxDiag 1 f).re +
            ((6 : ℝ) ^ (k + 1 + 1 - 1) - 1) / 5 * maxProdCoordInf f := by
          simp only [Nat.add_sub_cancel, pow_succ]
          ring

/-- Simplified $6^{d-1}$ corollary of `AddCommGroup.gowersBoxDiag_re_le_of_norm_le_one`. -/
theorem gowersBoxDiag_re_le_six_pow {d : ℕ} (hd : 1 ≤ d) {f : (∀ j, G j) → ℂ}
    (hf : ∀ x, ‖f x‖ ≤ 1) :
    (gowersBoxDiag d f).re ≤
      ‖𝔼 x : (∀ j, G j), f x‖ ^ 2 + (6 : ℝ) ^ (d - 1) * maxProdCoordInf f := by
  refine (gowersBoxDiag_re_le_of_norm_le_one hd hf).trans ?_
  rw [gowersBoxDiag_one_re_eq_norm_expect_sq]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ (maxProdCoordInf_nonneg f))
  have hpos : (0 : ℝ) ≤ (6 : ℝ) ^ (d - 1) := by positivity
  linarith

end GowersUniformityVsInfluence

end AddCommGroup

namespace BooleanFunction

open AddCommGroup

private lemma mulDeriv_boolToZModComplex {ι : Type*} (t : ι → ZMod 2) (f : (ι → Bool) → ℝ) :
    mulDeriv t (boolToZModComplex f) =
      boolToZModComplex (fun x ↦
        f (zmodTwoCubeEquivBool (zmodTwoCubeEquivBool.symm x + t)) * f x) := by
  ext z
  rw [mulDeriv_apply, boolToZModComplex_def, boolToZModComplex_def, boolToZModComplex_def,
    Complex.conj_ofReal, ← Complex.ofReal_mul]
  congr 1
  have hz : (fun i ↦ decide (z i = 1)) = zmodTwoCubeEquivBool z := rfl
  have hzt : (fun i ↦ decide ((z + t) i = 1)) = zmodTwoCubeEquivBool (z + t) := rfl
  rw [hz, hzt, Equiv.symm_apply_apply]

/-- Translation invariance of `BooleanFunction.coordInf` along `ZMod 2`-cube shifts. -/
lemma coordInf_shift_zmodTwo {ι : Type*} [Fintype ι] (t : ι → ZMod 2) (i : ι)
    (f : (ι → Bool) → ℝ) :
    coordInf i (fun x ↦ f (zmodTwoCubeEquivBool (zmodTwoCubeEquivBool.symm x + t))) =
      coordInf i f := by
  classical
  rw [← prodCoordInf_boolToZModComplex i, ← prodCoordInf_boolToZModComplex i f]
  have heq : boolToZModComplex (fun x ↦
      f (zmodTwoCubeEquivBool (zmodTwoCubeEquivBool.symm x + t))) =
      fun z ↦ boolToZModComplex f (z + t) := by
    ext z
    rw [boolToZModComplex_def, boolToZModComplex_def]
    congr 1
    have hz : (fun i ↦ decide (z i = 1)) = zmodTwoCubeEquivBool z := rfl
    have hzt : (fun i ↦ decide ((z + t) i = 1)) = zmodTwoCubeEquivBool (z + t) := rfl
    rw [hz, hzt, Equiv.symm_apply_apply]
  rw [heq, prodCoordInf_translate]

section BooleanGowersUniformity

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Sharp Boolean Gowers uniformity vs. influence bound on $\{-1, 1\}$**:
for $d \ge 1$ and `IsBoolValued f`,
$$(\mathrm{gowersBoxDiag}\,d\,(\mathrm{boolToZModComplex}\,f)).\mathrm{re}
  \le (\mathrm{cubeExpect}\,f)^2 + (2^{d - 1} - 1)\,\mathrm{maxCoordInf}\,f.$$ -/
theorem gowersBoxDiag_re_boolToZModComplex_le_of_isBoolValued {d : ℕ} (hd : 1 ≤ d)
    {f : (ι → Bool) → ℝ} (hf : IsBoolValued f) :
    (gowersBoxDiag d (boolToZModComplex f)).re ≤
      cubeExpect f ^ 2 + ((2 : ℝ) ^ (d - 1) - 1) * maxCoordInf f := by
  have h1_eq : ∀ g : (ι → Bool) → ℝ,
      (gowersBoxDiag 1 (boolToZModComplex g)).re = cubeExpect g ^ 2 := fun g ↦ by
    have h := gowersNorm_pow_two_pow (le_refl 1) (boolToZModComplex g)
    rw [pow_one, gowersNorm_one_eq_norm_expect, expect_boolToZModComplex, Complex.norm_real,
      Real.norm_eq_abs, sq_abs] at h
    exact h.symm
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd
  clear hd
  induction k generalizing f with
  | zero => simp [h1_eq f]
  | succ k ih =>
    have hre_succ : (gowersBoxDiag (k + 1 + 1) (boolToZModComplex f)).re =
        𝔼 t : (ι → ZMod 2), (gowersBoxDiag (k + 1) (mulDeriv t (boolToZModComplex f))).re := by
      have hc := congr_arg Complex.re
        (gowersBoxDiag_succ_eq_expect_mulDeriv (Nat.le_add_left 1 k) (boolToZModComplex f))
      rwa [Complex.re_expect] at hc
    rw [hre_succ]
    let g : (ι → ZMod 2) → (ι → Bool) → ℝ := fun t x ↦
      f (zmodTwoCubeEquivBool (zmodTwoCubeEquivBool.symm x + t)) * f x
    have hg_bool : ∀ t, IsBoolValued (g t) := fun t x ↦ by
      dsimp [g]
      rcases hf (zmodTwoCubeEquivBool (zmodTwoCubeEquivBool.symm x + t)) with h1 | h1 <;>
        rcases hf x with h2 | h2 <;> simp [h1, h2]
    have hg_inf : ∀ t, maxCoordInf (g t) ≤ 2 * maxCoordInf f := by
      intro t
      rw [← maxProdCoordInf_boolToZModComplex,
        maxProdCoordInf_le_iff _ (mul_nonneg (by norm_num) (maxCoordInf_nonneg f))]
      intro i
      rw [prodCoordInf_boolToZModComplex]
      let Fpair : Bool → (ι → Bool) → ℝ := fun b ↦
        if b then f else fun x ↦ f (zmodTwoCubeEquivBool (zmodTwoCubeEquivBool.symm x + t))
      have hprod_eq : g t = fun x ↦ ∏ b ∈ (univ : Finset Bool), Fpair b x := by
        ext x; simp [Fpair, g, mul_comm]
      rw [hprod_eq]
      have hle := coordInf_prod_le_sum (univ : Finset Bool) i (F := Fpair) fun b _ ↦ by
        cases b
        · exact fun x ↦ hf _
        · exact hf
      rw [Fintype.sum_bool] at hle
      simp only [Fpair, ↓reduceIte, Bool.false_eq_true, coordInf_shift_zmodTwo] at hle
      have hi := coordInf_le_maxCoordInf i f
      linarith
    have hstep : ∀ t : (ι → ZMod 2),
        (gowersBoxDiag (k + 1) (mulDeriv t (boolToZModComplex f))).re ≤
          (gowersBoxDiag 1 (mulDeriv t (boolToZModComplex f))).re +
            ((2 : ℝ) ^ k - 1) * (2 * maxCoordInf f) := by
      intro t
      rw [mulDeriv_boolToZModComplex]
      have iht := ih (hg_bool t)
      simp only [Nat.add_sub_cancel, ← h1_eq (g t)] at iht
      have h2_nn : 0 ≤ (2 : ℝ) ^ k - 1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
      exact iht.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hg_inf t) h2_nn))
    have hexp_d1 : (𝔼 t : (ι → ZMod 2),
        (gowersBoxDiag 1 (mulDeriv t (boolToZModComplex f))).re) =
        (gowersBoxDiag 2 (boolToZModComplex f)).re := by
      simp_rw [← gowersNorm_pow_two_pow (le_refl 1), pow_one, gowersNorm_one_eq_norm_expect]
      rw [← gowersNorm_two_pow_four_eq_expect, show (4 : ℕ) = 2 ^ 2 from rfl,
        gowersNorm_pow_two_pow (by decide : 1 ≤ 2)]
    have hnorm_f : ∀ z, ‖boolToZModComplex f z‖ ≤ 1 := fun z ↦ by
      rw [norm_boolToZModComplex]
      rcases hf (zmodTwoCubeEquivBool z) with h1 | h1 <;> simp [h1]
    have hd2 := gowersBoxDiag_two_re_le hnorm_f
    rw [h1_eq f, maxProdCoordInf_boolToZModComplex] at hd2
    calc (𝔼 t : (ι → ZMod 2), (gowersBoxDiag (k + 1) (mulDeriv t (boolToZModComplex f))).re)
      _ ≤ 𝔼 t : (ι → ZMod 2), ((gowersBoxDiag 1 (mulDeriv t (boolToZModComplex f))).re +
            ((2 : ℝ) ^ k - 1) * (2 * maxCoordInf f)) :=
          expect_le_expect fun t _ ↦ hstep t
      _ = (gowersBoxDiag 2 (boolToZModComplex f)).re +
            ((2 : ℝ) ^ k - 1) * (2 * maxCoordInf f) := by
          rw [expect_add_distrib, hexp_d1, expect_const univ_nonempty]
      _ ≤ (cubeExpect f ^ 2 + maxCoordInf f) + ((2 : ℝ) ^ k - 1) * (2 * maxCoordInf f) :=
          add_le_add hd2 le_rfl
      _ = cubeExpect f ^ 2 + ((2 : ℝ) ^ (k + 1 + 1 - 1) - 1) * maxCoordInf f := by
          simp only [Nat.add_sub_cancel, pow_succ]
          ring

/-- **Boolean Gowers uniformity vs. influence bound on $[-1, 1]$**:
for $d \ge 1$ and $|f(x)| \le 1$,
$$(\mathrm{gowersBoxDiag}\,d\,(\mathrm{boolToZModComplex}\,f)).\mathrm{re}
  \le (\mathrm{cubeExpect}\,f)^2 + \frac{4^{d - 1} - 1}{3}\,\mathrm{maxCoordInf}\,f.$$ -/
theorem gowersBoxDiag_re_boolToZModComplex_le {d : ℕ} (hd : 1 ≤ d)
    {f : (ι → Bool) → ℝ} (hf : ∀ x, |f x| ≤ 1) :
    (gowersBoxDiag d (boolToZModComplex f)).re ≤
      cubeExpect f ^ 2 + ((4 : ℝ) ^ (d - 1) - 1) / 3 * maxCoordInf f := by
  have h1_eq : ∀ g : (ι → Bool) → ℝ,
      (gowersBoxDiag 1 (boolToZModComplex g)).re = cubeExpect g ^ 2 := fun g ↦ by
    have h := gowersNorm_pow_two_pow (le_refl 1) (boolToZModComplex g)
    rw [pow_one, gowersNorm_one_eq_norm_expect, expect_boolToZModComplex, Complex.norm_real,
      Real.norm_eq_abs, sq_abs] at h
    exact h.symm
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd
  clear hd
  induction k generalizing f with
  | zero => simp [h1_eq f]
  | succ k ih =>
    have hre_succ : (gowersBoxDiag (k + 1 + 1) (boolToZModComplex f)).re =
        𝔼 t : (ι → ZMod 2), (gowersBoxDiag (k + 1) (mulDeriv t (boolToZModComplex f))).re := by
      have hc := congr_arg Complex.re
        (gowersBoxDiag_succ_eq_expect_mulDeriv (Nat.le_add_left 1 k) (boolToZModComplex f))
      rwa [Complex.re_expect] at hc
    rw [hre_succ]
    let g : (ι → ZMod 2) → (ι → Bool) → ℝ := fun t x ↦
      f (zmodTwoCubeEquivBool (zmodTwoCubeEquivBool.symm x + t)) * f x
    have hg_bdd : ∀ t x, |g t x| ≤ 1 := fun t x ↦ by
      dsimp [g]; rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hf _)).trans (hf x)
    have hg_inf : ∀ t, maxCoordInf (g t) ≤ 4 * maxCoordInf f := by
      intro t
      rw [← maxProdCoordInf_boolToZModComplex,
        maxProdCoordInf_le_iff _ (mul_nonneg (by norm_num) (maxCoordInf_nonneg f))]
      intro i
      rw [prodCoordInf_boolToZModComplex]
      let Fpair : Bool → (ι → Bool) → ℝ := fun b ↦
        if b then f else fun x ↦ f (zmodTwoCubeEquivBool (zmodTwoCubeEquivBool.symm x + t))
      have hprod_eq : g t = fun x ↦ ∏ b ∈ (univ : Finset Bool), Fpair b x := by
        ext x; simp [Fpair, g, mul_comm]
      rw [hprod_eq]
      have hle := coordInf_prod_le_card_mul_sum (univ : Finset Bool) i (F := Fpair)
        fun b _ x ↦ by cases b <;> exact hf _
      have hcard_bool : ((univ : Finset Bool).card : ℝ) = 2 := by simp
      rw [hcard_bool, Fintype.sum_bool] at hle
      simp only [Fpair, ↓reduceIte, Bool.false_eq_true, coordInf_shift_zmodTwo] at hle
      have hi := coordInf_le_maxCoordInf i f
      linarith
    have hstep : ∀ t : (ι → ZMod 2),
        (gowersBoxDiag (k + 1) (mulDeriv t (boolToZModComplex f))).re ≤
          (gowersBoxDiag 1 (mulDeriv t (boolToZModComplex f))).re +
            ((4 : ℝ) ^ k - 1) / 3 * (4 * maxCoordInf f) := by
      intro t
      rw [mulDeriv_boolToZModComplex]
      have iht := ih (hg_bdd t)
      simp only [Nat.add_sub_cancel, ← h1_eq (g t)] at iht
      have h4_nn : 0 ≤ ((4 : ℝ) ^ k - 1) / 3 := by
        have h1 : (1 : ℝ) ≤ (4 : ℝ) ^ k := one_le_pow₀ (by norm_num)
        linarith
      exact iht.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hg_inf t) h4_nn))
    have hexp_d1 : (𝔼 t : (ι → ZMod 2),
        (gowersBoxDiag 1 (mulDeriv t (boolToZModComplex f))).re) =
        (gowersBoxDiag 2 (boolToZModComplex f)).re := by
      simp_rw [← gowersNorm_pow_two_pow (le_refl 1), pow_one, gowersNorm_one_eq_norm_expect]
      rw [← gowersNorm_two_pow_four_eq_expect, show (4 : ℕ) = 2 ^ 2 from rfl,
        gowersNorm_pow_two_pow (by decide : 1 ≤ 2)]
    have hnorm_f : ∀ z, ‖boolToZModComplex f z‖ ≤ 1 := fun z ↦ by
      rw [norm_boolToZModComplex]; exact hf _
    have hd2 := gowersBoxDiag_two_re_le hnorm_f
    rw [h1_eq f, maxProdCoordInf_boolToZModComplex] at hd2
    calc (𝔼 t : (ι → ZMod 2), (gowersBoxDiag (k + 1) (mulDeriv t (boolToZModComplex f))).re)
      _ ≤ 𝔼 t : (ι → ZMod 2), ((gowersBoxDiag 1 (mulDeriv t (boolToZModComplex f))).re +
            ((4 : ℝ) ^ k - 1) / 3 * (4 * maxCoordInf f)) :=
          expect_le_expect fun t _ ↦ hstep t
      _ = (gowersBoxDiag 2 (boolToZModComplex f)).re +
            ((4 : ℝ) ^ k - 1) / 3 * (4 * maxCoordInf f) := by
          rw [expect_add_distrib, hexp_d1, expect_const univ_nonempty]
      _ ≤ (cubeExpect f ^ 2 + maxCoordInf f) + ((4 : ℝ) ^ k - 1) / 3 * (4 * maxCoordInf f) :=
          add_le_add hd2 le_rfl
      _ = cubeExpect f ^ 2 + ((4 : ℝ) ^ (k + 1 + 1 - 1) - 1) / 3 * maxCoordInf f := by
          simp only [Nat.add_sub_cancel, pow_succ]
          ring

end BooleanGowersUniformity

end BooleanFunction

namespace BooleanFunction

section LongCodeAndFolding

/-- **Codeword of the Boolean Long Code**: the dictator character
$\chi_{\{a\}}(x) = (-1)^{x_a}$ at coordinate `a : ι`. -/
noncomputable def longCode {ι : Type*} (a : ι) : (ι → Bool) → ℝ := walshChar {a}

/-- Definitional unfolding of `BooleanFunction.longCode`. -/
lemma longCode_def {ι : Type*} (a : ι) : longCode a = walshChar {a} := rfl

/-- Pointwise evaluation of `BooleanFunction.longCode`: `longCode a x = boolSign (x a)`. -/
@[simp, grind =]
theorem longCode_apply {ι : Type*} (a : ι) (x : ι → Bool) :
    longCode a x = CommunicationComplexity.boolSign (x a) := by
  simp [longCode, walshChar_def]

/-- Every long-code codeword takes values in `{-1, 1}`. -/
theorem isBoolValued_longCode {ι : Type*} (a : ι) : IsBoolValued (longCode a) :=
  fun x ↦ by rw [longCode_apply]; exact CommunicationComplexity.boolSign_eq_one_or_neg_one (x a)

/-- Every long-code codeword is balanced (`cubeExpect = 0`). -/
@[simp, grind =]
theorem cubeExpect_longCode {ι : Type*} [Fintype ι] (a : ι) : cubeExpect (longCode a) = 0 := by
  rw [longCode, cubeExpect_walshChar]; simp

/-- Walsh–Fourier coefficients of `BooleanFunction.longCode a`. -/
theorem fourierCoeff_longCode {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι) (S : Finset ι) :
    fourierCoeff (longCode a) S = if S = {a} then 1 else 0 := by
  rw [longCode, fourierCoeff_walshChar]
  by_cases h : S = {a} <;> simp [h, eq_comm]

/-- For $d \ge 1$, the active coordinate `a` has degree-$\le d$ influence $1$ in `longCode a`. -/
@[simp, grind =]
theorem lowDegCoordInf_longCode_self {ι : Type*} [Fintype ι] {d : ℕ}
    (hd : 1 ≤ d) (a : ι) : lowDegCoordInf d a (longCode a) = 1 := by
  classical
  rw [lowDegCoordInf_def]
  simp_rw [fourierCoeff_longCode]
  rw [sum_eq_single {a}]
  · simp
  · intro S _ hne; simp [hne]
  · intro hnot
    exact absurd (mem_filter.mpr ⟨mem_univ _, mem_singleton_self a, by simpa using hd⟩) hnot

/-- Every coordinate $i \ne a$ has degree-$\le d$ influence $0$ in `longCode a`. -/
@[simp, grind =]
theorem lowDegCoordInf_longCode_of_ne {ι : Type*} [Fintype ι] (d : ℕ)
    {a i : ι} (hne : i ≠ a) : lowDegCoordInf d i (longCode a) = 0 := by
  classical
  rw [lowDegCoordInf_def]
  refine sum_eq_zero fun S hS ↦ ?_
  have hi : i ∈ S := (mem_filter.mp hS).2.1
  have hSa : S ≠ {a} := fun h ↦ hne (mem_singleton.mp (h ▸ hi))
  simp [fourierCoeff_longCode, hSa]

/-- **Antipodal folding** $\overline{f}$ of a Boolean function around pivot coordinate `i₀`:
agrees with `f` when `x i₀ = false` and equals `-f (antipodal x)` when `x i₀ = true`. -/
def foldBoolFun {ι : Type*} (i₀ : ι) (f : (ι → Bool) → ℝ) (x : ι → Bool) : ℝ :=
  if x i₀ then -f (antipodal x) else f x

/-- Definitional unfolding of `BooleanFunction.foldBoolFun`. -/
lemma foldBoolFun_def {ι : Type*} (i₀ : ι) (f : (ι → Bool) → ℝ) (x : ι → Bool) :
    foldBoolFun i₀ f x = if x i₀ then -f (antipodal x) else f x := rfl

/-- Folding preserves `IsBoolValued`. -/
theorem IsBoolValued.foldBoolFun {ι : Type*} (i₀ : ι) {f : (ι → Bool) → ℝ}
    (hf : IsBoolValued f) : IsBoolValued (BooleanFunction.foldBoolFun i₀ f) := by
  intro x; rw [foldBoolFun_def]; split_ifs
  · rcases hf (antipodal x) with h | h <;> simp [h]
  · exact hf x

/-- Folding preserves uniform $L^\infty$ bound `|f x| ≤ 1`. -/
theorem abs_foldBoolFun_le_one {ι : Type*} (i₀ : ι) {f : (ι → Bool) → ℝ}
    (hf : ∀ x, |f x| ≤ 1) (x : ι → Bool) : |foldBoolFun i₀ f x| ≤ 1 := by
  rw [foldBoolFun_def]; split_ifs
  · simpa using hf (antipodal x)
  · exact hf x

/-- Antipodal oddness of `foldBoolFun`: $\overline{f}(\neg x) = -\overline{f}(x)$. -/
@[simp, grind =]
theorem foldBoolFun_antipodal {ι : Type*} (i₀ : ι) (f : (ι → Bool) → ℝ) (x : ι → Bool) :
    foldBoolFun i₀ f (antipodal x) = -foldBoolFun i₀ f x := by
  rw [foldBoolFun_def, foldBoolFun_def, antipodal_apply, antipodal_antipodal]
  cases x i₀ <;> simp

/-- Every folded function is balanced: $\mathbb{E}_x[\overline{f}(x)] = 0$. -/
@[simp, grind =]
theorem cubeExpect_foldBoolFun {ι : Type*} [Fintype ι] (i₀ : ι) (f : (ι → Bool) → ℝ) :
    cubeExpect (foldBoolFun i₀ f) = 0 := by
  have h := cubeExpect_antipodal (foldBoolFun i₀ f)
  simp_rw [foldBoolFun_antipodal] at h
  rw [cubeExpect_neg] at h
  linarith

/-- Empty Walsh–Fourier coefficient of a folded function vanishes. -/
@[grind =]
theorem fourierCoeff_foldBoolFun_empty {ι : Type*} [Fintype ι] (i₀ : ι) (f : (ι → Bool) → ℝ) :
    fourierCoeff (foldBoolFun i₀ f) ∅ = 0 := by
  rw [fourierCoeff_empty, cubeExpect_foldBoolFun]

/-- Folding fixes every long-code codeword: $\overline{\chi_{\{a\}}} = \chi_{\{a\}}$. -/
@[simp, grind =]
theorem foldBoolFun_longCode {ι : Type*} (i₀ a : ι) :
    foldBoolFun i₀ (longCode a) = longCode a := by
  ext x
  simp only [foldBoolFun_def, longCode_apply, antipodal_apply,
    CommunicationComplexity.boolSign_not, neg_neg, ite_self]

/-- **Coordinate permutation** $(f \circ \pi)(x) := f(x \circ \pi)$. -/
def permBoolFun {ι : Type*} (π : Equiv.Perm ι) (f : (ι → Bool) → ℝ) (x : ι → Bool) : ℝ :=
  f (x ∘ π)

/-- Definitional unfolding of `BooleanFunction.permBoolFun`. -/
lemma permBoolFun_def {ι : Type*} (π : Equiv.Perm ι) (f : (ι → Bool) → ℝ) (x : ι → Bool) :
    permBoolFun π f x = f (x ∘ π) := rfl

/-- Coordinate permutation preserves `IsBoolValued`. -/
theorem IsBoolValued.permBoolFun {ι : Type*} (π : Equiv.Perm ι) {f : (ι → Bool) → ℝ}
    (hf : IsBoolValued f) : IsBoolValued (BooleanFunction.permBoolFun π f) :=
  fun x ↦ hf (x ∘ π)

/-- Coordinate permutation preserves `cubeExpect`. -/
@[simp, grind =]
theorem cubeExpect_permBoolFun {ι : Type*} [Fintype ι] (π : Equiv.Perm ι)
    (f : (ι → Bool) → ℝ) : cubeExpect (permBoolFun π f) = cubeExpect f := by
  rw [← cubeExpect_comp_equiv (Equiv.arrowCongr π.symm (Equiv.refl Bool)) f]
  rfl

/-- Action of `permBoolFun` on long codes: $(\chi_{\{a\}} \circ \pi) = \chi_{\{\pi(a)\}}$. -/
@[simp, grind =]
theorem permBoolFun_longCode {ι : Type*} (π : Equiv.Perm ι) (a : ι) :
    permBoolFun π (longCode a) = longCode (π a) := by
  ext x; simp [permBoolFun_def, longCode_apply]

/-- Consistency of permuted long codes: if $\pi(a) = \pi'(b)$, then
$\chi_{\{a\}} \circ \pi = \chi_{\{b\}} \circ \pi'$. -/
theorem permBoolFun_longCode_eq_of_apply_eq {ι : Type*} {π π' : Equiv.Perm ι} {a b : ι}
    (h : π a = π' b) : permBoolFun π (longCode a) = permBoolFun π' (longCode b) := by
  rw [permBoolFun_longCode, permBoolFun_longCode, h]

/-- Walsh–Fourier coefficients under coordinate permutation:
$\widehat{f \circ \pi}(S) = \widehat{f}(\pi^{-1}(S))$. -/
theorem fourierCoeff_permBoolFun {ι : Type*} [Fintype ι] (π : Equiv.Perm ι)
    (f : (ι → Bool) → ℝ) (S : Finset ι) :
    fourierCoeff (permBoolFun π f) S = fourierCoeff f (S.map π.symm.toEmbedding) := by
  rw [fourierCoeff_def, fourierCoeff_def, cubeInner_def, cubeInner_def]
  let e : (ι → Bool) ≃ (ι → Bool) := Equiv.arrowCongr π.symm (Equiv.refl Bool)
  rw [← cubeExpect_comp_equiv e (fun y ↦ f y * walshChar (S.map π.symm.toEmbedding) y)]
  congr 1; ext x
  dsimp only [e, permBoolFun_def, Equiv.arrowCongr_apply, Equiv.symm_symm, Equiv.refl_apply,
    Function.comp_def]
  congr 1; rw [walshChar_def, walshChar_def, prod_map]
  exact prod_congr rfl fun _ _ ↦ by simp

/-- **Exact low-degree influence identity under coordinate permutation**:
$$\mathrm{Inf}_i^{\le d}(f \circ \pi) = \mathrm{Inf}_{\pi^{-1}(i)}^{\le d}(f).$$ -/
theorem lowDegCoordInf_permBoolFun {ι : Type*} [Fintype ι] (d : ℕ) (π : Equiv.Perm ι) (i : ι)
    (f : (ι → Bool) → ℝ) :
    lowDegCoordInf d i (permBoolFun π f) = lowDegCoordInf d (π.symm i) f := by
  classical
  rw [lowDegCoordInf_def, lowDegCoordInf_def]
  simp_rw [fourierCoeff_permBoolFun]
  refine Finset.sum_bij (fun S _ ↦ S.map π.symm.toEmbedding)
    (fun S hS ↦ ?_) (fun _ _ _ _ h ↦ Finset.map_injective π.symm.toEmbedding h)
    (fun T hT ↦ ?_) (fun _ _ ↦ rfl)
  · rcases mem_filter.mp hS with ⟨-, hi, hcard⟩
    exact mem_filter.mpr ⟨mem_univ _, mem_map_of_mem π.symm.toEmbedding hi, by simpa using hcard⟩
  · rcases mem_filter.mp hT with ⟨-, hi, hcard⟩
    refine ⟨T.map π.toEmbedding, mem_filter.mpr ⟨mem_univ _, ?_, by simpa using hcard⟩, ?_⟩
    · simpa using mem_map_of_mem π.toEmbedding hi
    · ext x; simp

end LongCodeAndFolding

end BooleanFunction
