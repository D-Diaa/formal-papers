module

public import PaperLib.Analysis.HarmonicIdempotentConcentration.BohrRegularity

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Inverse DFT Setup and Relative Chang Decomposition on `ZMod q`

This module provides the discrete Fourier representation of Bohr averages on `ZMod q` and proves a
relative Chang decomposition theorem via Riesz products and exponential Jensen's inequality:
1. Normalized real-spectrum inverse DFT `ZMod.invDFTReal`, Fourier inversion, pointwise `ℓ¹ → ℓ∞`
   bounds, and Bohr-average Fourier identities.
2. Relative dissociation `ZMod.IsRelDissociated`, Riesz-product expectation bound
   `ZMod.riesz_prod_avg_le`, and relative Chang decomposition `ZMod.relative_chang`.

## Main declarations

- `ZMod.invDFTReal`, `ZMod.ofReal_eq_sum_invDFTReal`, `ZMod.ofReal_bohrAvg_eq_sum`
- `ZMod.IsRelDissociated`, `ZMod.riesz_prod_avg_le`, `ZMod.relative_chang`
-/

@[expose] public section

namespace ZMod

section FourierSetup

/-- Normalized inverse discrete Fourier transform of a real-valued function `ψ : ZMod q → ℝ`. -/
noncomputable def invDFTReal {q : ℕ} [NeZero q] (ψ : ZMod q → ℝ) (r : ZMod q) : ℂ :=
  (q : ℂ)⁻¹ * ∑ η : ZMod q, (ψ η : ℂ) * ZMod.stdAddChar (η * r)

@[simp]
lemma invDFTReal_apply {q : ℕ} [NeZero q] (ψ : ZMod q → ℝ) (r : ZMod q) :
    invDFTReal ψ r = (q : ℂ)⁻¹ * ∑ η : ZMod q, (ψ η : ℂ) * ZMod.stdAddChar (η * r) := rfl

/-- Fourier inversion for `ZMod.invDFTReal`: every `ψ ξ` is recovered by summing
`invDFTReal ψ r * stdAddChar (-(r * ξ))`. -/
theorem ofReal_eq_sum_invDFTReal {q : ℕ} [NeZero q] (ψ : ZMod q → ℝ) (ξ : ZMod q) :
    (ψ ξ : ℂ) = ∑ r : ZMod q, invDFTReal ψ r * ZMod.stdAddChar (-(r * ξ)) := by
  let Ψ : ZMod q → ℂ := fun η ↦ (ψ η : ℂ)
  have hinv : ∀ r : ZMod q, invDFTReal ψ r = ZMod.dft.symm Ψ r := fun r ↦ by
    rw [invDFTReal_apply, ZMod.invDFT_apply, smul_eq_mul]
    congr 1
    refine Finset.sum_congr rfl fun η _ ↦ ?_
    rw [smul_eq_mul, mul_comm]
  have hdft := congr_fun (ZMod.dft.apply_symm_apply Ψ) ξ
  rw [ZMod.dft_apply] at hdft
  change Ψ ξ = _
  rw [← hdft]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [hinv r, smul_eq_mul, mul_comm]

/-- Pointwise `ℓ¹ → ℓ∞` bound for `ZMod.invDFTReal`. -/
theorem abs_le_sum_norm_invDFTReal {q : ℕ} [NeZero q] (ψ : ZMod q → ℝ) (ξ : ZMod q) :
    |ψ ξ| ≤ ∑ r : ZMod q, ‖invDFTReal ψ r‖ := by
  have hnorm : |ψ ξ| = ‖(ψ ξ : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm, ofReal_eq_sum_invDFTReal]
  calc ‖∑ r : ZMod q, invDFTReal ψ r * ZMod.stdAddChar (-(r * ξ))‖
    _ ≤ ∑ r : ZMod q, ‖invDFTReal ψ r * ZMod.stdAddChar (-(r * ξ))‖ := norm_sum_le _ _
    _ = ∑ r : ZMod q, ‖invDFTReal ψ r‖ := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [norm_mul, ZMod.stdAddChar_apply, Circle.norm_coe, mul_one]

/-- Fourier representation of the Bohr-set spatial average `ZMod.bohrAvg`. -/
theorem ofReal_bohrAvg_eq_sum {q : ℕ} [NeZero q] (B : Finset (ZMod q))
    (ψ : ZMod q → ℝ) (ξ : ZMod q) :
    (bohrAvg B ψ ξ : ℂ) =
      ∑ r : ZMod q, invDFTReal ψ r * ZMod.stdAddChar (-(r * ξ)) * charAvg B r := by
  rw [bohrAvg_apply, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast,
    Complex.ofReal_sum]
  simp_rw [ofReal_eq_sum_invDFTReal]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [charAvg_apply, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have harg : -(r * (ξ + y)) = -(r * ξ) + -(r * y) := by ring
  rw [harg, ZMod.stdAddChar.map_add_eq_mul]
  ring

/-- Spatial averaging preserves mean-zero functions on `ZMod q`. -/
theorem sum_bohrAvg_eq_zero {q : ℕ} [NeZero q] (B : Finset (ZMod q))
    {ψ : ZMod q → ℝ} (hmean : (∑ ξ : ZMod q, ψ ξ) = 0) :
    (∑ ξ : ZMod q, bohrAvg B ψ ξ) = 0 := by
  simp_rw [bohrAvg_apply, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  have hzero : ∀ y ∈ B, (∑ ξ : ZMod q, ψ (ξ + y)) = 0 := fun y _ ↦ by
    simpa using (Equiv.sum_comp (Equiv.addRight y) ψ).trans hmean
  rw [Finset.sum_eq_zero hzero, mul_zero]

/-- Numerical lower bound `2 < Real.log (8 * M)` for `1 ≤ M`. -/
lemma two_lt_log_eight_mul {M : ℝ} (hM : 1 ≤ M) : 2 < Real.log (8 * M) := by
  have hlog2 : (0.693 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have h8 : (8 : ℝ) ≤ 8 * M := by linarith
  have hlog8 : Real.log (8 : ℝ) ≤ Real.log (8 * M) := Real.log_le_log (by norm_num) h8
  have h8pow : Real.log (8 : ℝ) = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.log_pow]
    norm_num
  linarith

/-- Multiplicativity of `ZMod.stdAddChar` over finite sums. -/
lemma stdAddChar_sum_eq_prod {q : ℕ} [NeZero q] {ι : Type*} (s : Finset ι)
    (f : ι → ZMod q) :
    ZMod.stdAddChar (∑ i ∈ s, f i) = ∏ i ∈ s, ZMod.stdAddChar (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, ZMod.stdAddChar.map_add_eq_mul, ih]

end FourierSetup

section RelativeChang

/-- A frequency set `Λ ⊆ ZMod q` is `τ`-dissociated relative to `B` if every nontrivial
`{-1, 0, 1}`-linear combination of elements of `Λ` has `‖charAvg B _‖ < τ`. -/
def IsRelDissociated {q : ℕ} [NeZero q] (B : Finset (ZMod q)) (τ : ℝ)
    (Λ : Finset (ZMod q)) : Prop :=
  ∀ ε : ZMod q → ℤ, (∀ r ∈ Λ, ε r = -1 ∨ ε r = 0 ∨ ε r = 1) →
    (∃ r ∈ Λ, ε r ≠ 0) →
    ‖charAvg B (∑ r ∈ Λ, (ε r : ZMod q) * r)‖ < τ

lemma isRelDissociated_empty {q : ℕ} [NeZero q] (B : Finset (ZMod q)) (τ : ℝ) :
    IsRelDissociated B τ ∅ := by
  intro _ _ ⟨_, hr, _⟩
  exact absurd hr (Finset.notMem_empty _)

lemma IsRelDissociated.mono {q : ℕ} [NeZero q] {B : Finset (ZMod q)} {τ : ℝ}
    {Λ₁ Λ₂ : Finset (ZMod q)} (hsub : Λ₁ ⊆ Λ₂) (h : IsRelDissociated B τ Λ₂) :
    IsRelDissociated B τ Λ₁ := by
  classical
  intro ε hε ⟨r₀, hr₀, hne⟩
  let ε' : ZMod q → ℤ := fun r ↦ if r ∈ Λ₁ then ε r else 0
  have hε' : ∀ r ∈ Λ₂, ε' r = -1 ∨ ε' r = 0 ∨ ε' r = 1 := fun r _ ↦ by
    dsimp only [ε']
    split_ifs with hr
    · exact hε r hr
    · exact Or.inr (Or.inl rfl)
  have hex' : ∃ r ∈ Λ₂, ε' r ≠ 0 := ⟨r₀, hsub hr₀, by simp [ε', hr₀, hne]⟩
  have hsum : (∑ r ∈ Λ₂, (ε' r : ZMod q) * r) = ∑ r ∈ Λ₁, (ε r : ZMod q) * r := by
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun r hr ↦ by simp [ε', hr]
    · intro r _ hr1; simp [ε', hr1]
  simpa only [hsum] using h ε' hε' hex'

private def signFin3 : Fin 3 → ℤ
  | 0 => 0
  | 1 => 1
  | 2 => -1

private lemma signFin3_mem (k : Fin 3) :
    signFin3 k = -1 ∨ signFin3 k = 0 ∨ signFin3 k = 1 := by
  fin_cases k <;> simp [signFin3]

private lemma signFin3_ne_zero {k : Fin 3} (hk : k ≠ 0) : signFin3 k ≠ 0 := by
  fin_cases k
  · exact absurd rfl hk
  · decide
  · decide

private noncomputable def coeffFin3 (t : ℝ) (c : ℂ) : Fin 3 → ℂ
  | 0 => 1
  | 1 => ((t / 2 : ℝ) : ℂ) * c
  | 2 => ((t / 2 : ℝ) : ℂ) * starRingEnd ℂ c

private lemma sum_coeffFin3_mul_stdAddChar {q : ℕ} [NeZero q] (t : ℝ) (c : ℂ) (r x : ZMod q) :
    (∑ k : Fin 3, coeffFin3 t c k * ZMod.stdAddChar (-((signFin3 k : ZMod q) * r * x))) =
      ((1 + t * (c * ZMod.stdAddChar (-(r * x))).re : ℝ) : ℂ) := by
  rw [Fin.sum_univ_three]
  simp only [coeffFin3, signFin3, Int.cast_zero, Int.cast_one, Int.cast_neg, zero_mul, neg_zero,
    AddChar.map_zero_eq_one, mul_one, one_mul, neg_mul, neg_neg]
  have hconj : ZMod.stdAddChar (r * x) = starRingEnd ℂ (ZMod.stdAddChar (-(r * x))) := by
    rw [← stdAddChar_neg_eq_conj, neg_neg]
  rw [hconj, mul_assoc, mul_assoc, ← map_mul]
  apply Complex.ext
  · simp
    ring
  · simp
    ring

private lemma sum_norm_coeffFin3 {t : ℝ} (ht : 0 ≤ t) {c : ℂ} (hc : ‖c‖ = 1) :
    (∑ k : Fin 3, ‖coeffFin3 t c k‖) = 1 + t := by
  rw [Fin.sum_univ_three]
  simp only [coeffFin3, norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by linarith : (0 : ℝ) ≤ t / 2), hc, RCLike.norm_conj, mul_one]
  ring

/-- **Riesz-product average bound on a relatively dissociated set**: if `Λ` is `τ`-dissociated
relative to `B`, `‖c r‖ = 1` for all `r ∈ Λ`, and `0 ≤ t, 0 ≤ τ`, then the average over `B` of the
Riesz product `∏ r ∈ Λ, (1 + t * Re(c r * stdAddChar (-(r * x))))` is at most
`1 + τ * (1 + t) ^ Λ.card`. -/
theorem riesz_prod_avg_le {q : ℕ} [NeZero q] {B : Finset (ZMod q)} (hB : B.Nonempty)
    (Λ : Finset (ZMod q)) {τ t : ℝ} (hτ : 0 ≤ τ) (ht : 0 ≤ t)
    {c : ZMod q → ℂ} (hc : ∀ r ∈ Λ, ‖c r‖ = 1)
    (hdiss : IsRelDissociated B τ Λ) :
    (B.card : ℝ)⁻¹ *
        ∑ x ∈ B, ∏ r ∈ Λ, (1 + t * (c r * ZMod.stdAddChar (-(r * x))).re) ≤
      1 + τ * (1 + t) ^ Λ.card := by
  classical
  have hexpand :
      (((B.card : ℝ)⁻¹ *
        ∑ x ∈ B, ∏ r ∈ Λ, (1 + t * (c r * ZMod.stdAddChar (-(r * x))).re) : ℝ) : ℂ) =
      ∑ σ : Λ → Fin 3,
        (∏ r : Λ, coeffFin3 t (c r.1) (σ r)) *
          charAvg B (∑ r : Λ, (signFin3 (σ r) : ZMod q) * r.1) := by
    rw [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast, Complex.ofReal_sum]
    have hprod_x : ∀ x : ZMod q,
        ((∏ r ∈ Λ, (1 + t * (c r * ZMod.stdAddChar (-(r * x))).re) : ℝ) : ℂ) =
        ∑ σ : Λ → Fin 3,
          (∏ r : Λ, coeffFin3 t (c r.1) (σ r)) *
            ZMod.stdAddChar (-((∑ r : Λ, (signFin3 (σ r) : ZMod q) * r.1) * x)) := fun x ↦ by
      rw [Complex.ofReal_prod, ← Finset.prod_coe_sort]
      have h1 : (∏ r : Λ, ((1 + t * (c r.1 * ZMod.stdAddChar (-(r.1 * x))).re : ℝ) : ℂ)) =
          ∏ r : Λ, ∑ k : Fin 3,
            coeffFin3 t (c r.1) k * ZMod.stdAddChar (-((signFin3 k : ZMod q) * r.1 * x)) :=
        Finset.prod_congr rfl fun r _ ↦ (sum_coeffFin3_mul_stdAddChar t (c r.1) r.1 x).symm
      rw [h1, Fintype.prod_sum]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [Finset.prod_mul_distrib, Finset.sum_mul, ← Finset.sum_neg_distrib,
        stdAddChar_sum_eq_prod]
    simp_rw [hprod_x]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [charAvg_apply, ← Finset.mul_sum]
    ring
  let σ₀ : Λ → Fin 3 := fun _ ↦ 0
  have hσ₀_term :
      (∏ r : Λ, coeffFin3 t (c r.1) (σ₀ r)) *
        charAvg B (∑ r : Λ, (signFin3 (σ₀ r) : ZMod q) * r.1) = 1 := by
    have hsum0 : (∑ r : Λ, (signFin3 (σ₀ r) : ZMod q) * r.1) = 0 := by simp [σ₀, signFin3]
    have hprod1 : (∏ r : Λ, coeffFin3 t (c r.1) (σ₀ r)) = 1 := by simp [σ₀, coeffFin3]
    rw [hsum0, hprod1, one_mul, charAvg_zero hB]
  have hre :
      (B.card : ℝ)⁻¹ * ∑ x ∈ B, ∏ r ∈ Λ, (1 + t * (c r * ZMod.stdAddChar (-(r * x))).re) =
      1 + (∑ σ ∈ Finset.univ.erase σ₀,
        (∏ r : Λ, coeffFin3 t (c r.1) (σ r)) *
          charAvg B (∑ r : Λ, (signFin3 (σ r) : ZMod q) * r.1)).re := by
    have hre_eq := congr_arg Complex.re hexpand
    rw [Complex.ofReal_re, ← Finset.add_sum_erase _ _ (Finset.mem_univ σ₀), hσ₀_term,
      Complex.add_re, Complex.one_re] at hre_eq
    exact hre_eq
  rw [hre]
  have herase_le :
      (∑ σ ∈ Finset.univ.erase σ₀,
        (∏ r : Λ, coeffFin3 t (c r.1) (σ r)) *
          charAvg B (∑ r : Λ, (signFin3 (σ r) : ZMod q) * r.1)).re ≤
      τ * (1 + t) ^ Λ.card := by
    calc (∑ σ ∈ Finset.univ.erase σ₀,
            (∏ r : Λ, coeffFin3 t (c r.1) (σ r)) *
              charAvg B (∑ r : Λ, (signFin3 (σ r) : ZMod q) * r.1)).re
      _ ≤ ‖∑ σ ∈ Finset.univ.erase σ₀,
            (∏ r : Λ, coeffFin3 t (c r.1) (σ r)) *
              charAvg B (∑ r : Λ, (signFin3 (σ r) : ZMod q) * r.1)‖ := Complex.re_le_norm _
      _ ≤ ∑ σ ∈ Finset.univ.erase σ₀,
            ‖(∏ r : Λ, coeffFin3 t (c r.1) (σ r)) *
              charAvg B (∑ r : Λ, (signFin3 (σ r) : ZMod q) * r.1)‖ := norm_sum_le _ _
      _ ≤ ∑ σ ∈ Finset.univ.erase σ₀, (∏ r : Λ, ‖coeffFin3 t (c r.1) (σ r)‖) * τ := by
          refine Finset.sum_le_sum fun σ hσ ↦ ?_
          rw [norm_mul, norm_prod]
          refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
          have hne : σ ≠ σ₀ := Finset.ne_of_mem_erase hσ
          obtain ⟨r₀, hr₀⟩ : ∃ r₀ : Λ, σ r₀ ≠ 0 := by
            by_contra hall
            push Not at hall
            exact hne (funext hall)
          let ε : ZMod q → ℤ := fun r ↦ if hr : r ∈ Λ then signFin3 (σ ⟨r, hr⟩) else 0
          have hε_mem : ∀ r ∈ Λ, ε r = -1 ∨ ε r = 0 ∨ ε r = 1 := fun r hr ↦ by
            simp only [ε, hr, ↓reduceDIte]
            exact signFin3_mem _
          have hε_ne : ∃ r ∈ Λ, ε r ≠ 0 :=
            ⟨r₀.1, r₀.2, by simpa [ε, r₀.2] using signFin3_ne_zero hr₀⟩
          have hsum_eq : (∑ r : Λ, (signFin3 (σ r) : ZMod q) * r.1) =
              ∑ r ∈ Λ, (ε r : ZMod q) * r := by
            rw [← Finset.sum_coe_sort Λ (fun r ↦ (ε r : ZMod q) * r)]
            refine Finset.sum_congr rfl fun r _ ↦ by simp [ε, r.2]
          rw [hsum_eq]
          exact (hdiss ε hε_mem hε_ne).le
      _ ≤ ∑ σ : Λ → Fin 3, (∏ r : Λ, ‖coeffFin3 t (c r.1) (σ r)‖) * τ :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ ↦
            mul_nonneg (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) hτ
      _ = τ * ∑ σ : Λ → Fin 3, ∏ r : Λ, ‖coeffFin3 t (c r.1) (σ r)‖ := by
          rw [← Finset.sum_mul, mul_comm]
      _ = τ * ∏ r : Λ, ∑ k : Fin 3, ‖coeffFin3 t (c r.1) k‖ := by rw [Fintype.prod_sum]
      _ = τ * (1 + t) ^ Λ.card := by
          congr 1
          calc (∏ r : Λ, ∑ k : Fin 3, ‖coeffFin3 t (c r.1) k‖)
            _ = ∏ _r : Λ, (1 + t) :=
                Finset.prod_congr rfl fun r _ ↦ sum_norm_coeffFin3 ht (hc r.1 r.2)
            _ = (1 + t) ^ Λ.card := by simp
  linarith

private lemma rel_dissociated_card_lt {q : ℕ} [NeZero q] {B X Λ : Finset (ZMod q)}
    (hXB : X ⊆ B) (hB : B.Nonempty)
    {M η : ℝ} (hM : 1 ≤ M) (hXcard : (B.card : ℝ) / (4 * M) ≤ (X.card : ℝ))
    (hη0 : 0 < η) (hη2 : η ≤ 2)
    (hΛ_sub : Λ ⊆ Finset.univ.filter fun r : ZMod q ↦ η ≤ ‖charAvg X r - charAvg B r‖)
    (hΛ_diss : IsRelDissociated B
      (Real.exp (-(η / 8) * ((⌊32 * Real.log (8 * M) / η ^ 2⌋₊ + 1 : ℕ) : ℝ))) Λ) :
    Λ.card < ⌊32 * Real.log (8 * M) / η ^ 2⌋₊ + 1 := by
  classical
  set L : ℝ := Real.log (8 * M)
  set D : ℕ := ⌊32 * L / η ^ 2⌋₊ + 1
  set τ : ℝ := Real.exp (-(η / 8) * (D : ℝ))
  have hMpos : 0 < M := by linarith
  have hL2 : 2 < L := two_lt_log_eight_mul hM
  have hBpos : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr hB.card_pos
  have hXpos : (0 : ℝ) < (X.card : ℝ) := lt_of_lt_of_le (by positivity) hXcard
  have hD_gt : 32 * L / η ^ 2 < (D : ℝ) := by
    dsimp only [D]
    push_cast
    exact Nat.lt_floor_add_one _
  have hτ_pos : 0 < τ := Real.exp_pos _
  have hτ_le_half : τ ≤ η / 2 := by
    have h1 : 8 / η < (η / 8) * (D : ℝ) := by
      have hmul := mul_lt_mul_of_pos_left hD_gt (by positivity : (0 : ℝ) < η / 8)
      have heq : η / 8 * (32 * L / η ^ 2) = 4 * L / η := by field_simp [hη0.ne']; ring
      have h8 : 8 / η < 4 * L / η := div_lt_div_of_pos_right (by linarith) hη0
      linarith
    have h2 : 2 / η ≤ Real.exp ((η / 8) * (D : ℝ)) := by
      have hlin := Real.add_one_le_exp (8 / η)
      have hexp := Real.exp_le_exp.mpr h1.le
      have h28 : 2 / η ≤ 8 / η + 1 := by
        have : 2 / η ≤ 8 / η := div_le_div_of_nonneg_right (by norm_num) hη0.le
        linarith
      linarith
    have hinv := inv_anti₀ (by positivity : (0 : ℝ) < 2 / η) h2
    have hτ_eq : τ = (Real.exp ((η / 8) * (D : ℝ)))⁻¹ := by
      dsimp only [τ]
      rw [← Real.exp_neg]
      congr 1
      ring
    rw [hτ_eq]
    simpa [inv_div] using hinv
  by_contra hge
  push Not at hge
  obtain ⟨Λ', hΛ'_sub, hΛ'_card⟩ := Finset.exists_subset_card_eq hge
  have hΛ'_diss : IsRelDissociated B τ Λ' := hΛ_diss.mono hΛ'_sub
  have hΛ'_Δ : Λ' ⊆ Finset.univ.filter fun r : ZMod q ↦ η ≤ ‖charAvg X r - charAvg B r‖ :=
    hΛ'_sub.trans hΛ_sub
  let c : ZMod q → ℂ := fun r ↦
    let z := charAvg X r - charAvg B r
    if z = 0 then 1 else starRingEnd ℂ z / (‖z‖ : ℂ)
  have hc_norm : ∀ r ∈ Λ', ‖c r‖ = 1 := fun r _ ↦ by
    dsimp only [c]
    split_ifs with hz
    · simp
    · have hz_pos : 0 < ‖charAvg X r - charAvg B r‖ := norm_pos_iff.mpr hz
      rw [norm_div, RCLike.norm_conj, Complex.norm_real, Real.norm_of_nonneg hz_pos.le,
        div_self hz_pos.ne']
  have hc_re : ∀ r ∈ Λ', η / 2 ≤ (c r * charAvg X r).re := fun r hr ↦ by
    have hrΔ : η ≤ ‖charAvg X r - charAvg B r‖ := (Finset.mem_filter.mp (hΛ'_Δ hr)).2
    have hz_ne : charAvg X r - charAvg B r ≠ 0 := by
      intro hz
      rw [hz, norm_zero] at hrΔ
      linarith
    have hdiff_re : (c r * (charAvg X r - charAvg B r)).re = ‖charAvg X r - charAvg B r‖ := by
      dsimp only [c]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hz_ne)]
      set z := charAvg X r - charAvg B r
      have hzn : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz_ne)
      have hprod : starRingEnd ℂ z / (‖z‖ : ℂ) * z = (‖z‖ : ℂ) := by
        rw [div_mul_eq_mul_div, Complex.conj_mul', div_eq_iff hzn]
        ring
      rw [hprod, Complex.ofReal_re]
    have hB_lt : ‖charAvg B r‖ < τ := by
      let ε : ZMod q → ℤ := fun a ↦ if a = r then 1 else 0
      have hε_mem : ∀ a ∈ Λ', ε a = -1 ∨ ε a = 0 ∨ ε a = 1 := fun a _ ↦ by
        dsimp only [ε]
        split_ifs
        · exact Or.inr (Or.inr rfl)
        · exact Or.inr (Or.inl rfl)
      have hε_ne : ∃ a ∈ Λ', ε a ≠ 0 := ⟨r, hr, by simp [ε]⟩
      have hsum_r : (∑ a ∈ Λ', (ε a : ZMod q) * a) = r := by
        rw [Finset.sum_eq_single r]
        · simp [ε]
        · intro a _ har; simp [ε, har]
        · intro hnr; exact absurd hr hnr
      simpa only [hsum_r] using hΛ'_diss ε hε_mem hε_ne
    have hB_re : -(η / 2) ≤ (c r * charAvg B r).re := by
      have h1 : |(c r * charAvg B r).re| ≤ ‖c r * charAvg B r‖ := Complex.abs_re_le_norm _
      rw [norm_mul, hc_norm r hr, one_mul] at h1
      have h2 := (abs_le.mp h1).1
      linarith
    have hsplit : (c r * charAvg X r).re =
        (c r * (charAvg X r - charAvg B r)).re + (c r * charAvg B r).re := by
      rw [← Complex.add_re]
      congr 1
      ring
    linarith
  let t : ℝ := η / 8
  have ht_pos : 0 < t := by positivity
  have ht_le : t ≤ 1 / 4 := by dsimp only [t]; linarith
  let u : ZMod q → ZMod q → ℝ := fun r x ↦ t * (c r * ZMod.stdAddChar (-(r * x))).re
  have hu_abs : ∀ r ∈ Λ', ∀ x : ZMod q, |u r x| ≤ t := fun r hr x ↦ by
    dsimp only [u]
    rw [abs_mul, abs_of_pos ht_pos]
    have hre_le : |(c r * ZMod.stdAddChar (-(r * x))).re| ≤ 1 := by
      calc |(c r * ZMod.stdAddChar (-(r * x))).re|
        _ ≤ ‖c r * ZMod.stdAddChar (-(r * x))‖ := Complex.abs_re_le_norm _
        _ = 1 := by rw [norm_mul, hc_norm r hr, ZMod.stdAddChar_apply, Circle.norm_coe, mul_one]
    nlinarith
  have hprod_nonneg : ∀ x : ZMod q, 0 ≤ ∏ r ∈ Λ', (1 + u r x) := fun x ↦
    Finset.prod_nonneg fun r hr ↦ by
      have := (abs_le.mp (hu_abs r hr x)).1
      linarith
  have hexp_le_prod : ∀ x : ZMod q,
      Real.exp (∑ r ∈ Λ', (u r x - 2 * t ^ 2)) ≤ ∏ r ∈ Λ', (1 + u r x) := fun x ↦ by
    rw [Real.exp_sum]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le) fun r hr ↦ ?_
    have habs := hu_abs r hr x
    have hu_lo : -(1 / 2 : ℝ) ≤ u r x := by
      have := (abs_le.mp habs).1
      linarith
    have hsq : (u r x) ^ 2 ≤ t ^ 2 := by nlinarith [(abs_le.mp habs).1, (abs_le.mp habs).2]
    calc Real.exp (u r x - 2 * t ^ 2)
      _ ≤ Real.exp (u r x - 2 * (u r x) ^ 2) := Real.exp_le_exp.mpr (by linarith)
      _ ≤ 1 + u r x := exp_sub_two_mul_sq_le_one_add hu_lo
  have hjensen :
      Real.exp ((X.card : ℝ)⁻¹ * ∑ x ∈ X, ∑ r ∈ Λ', (u r x - 2 * t ^ 2)) ≤
        (X.card : ℝ)⁻¹ * ∑ x ∈ X, Real.exp (∑ r ∈ Λ', (u r x - 2 * t ^ 2)) := by
    have hconv := ConvexOn.map_sum_le convexOn_exp
      (t := X) (w := fun _ ↦ (X.card : ℝ)⁻¹)
      (p := fun x ↦ ∑ r ∈ Λ', (u r x - 2 * t ^ 2))
      (fun _ _ ↦ inv_nonneg.mpr hXpos.le)
      (by simp [hXpos.ne'])
      (fun _ _ ↦ Set.mem_univ _)
    simpa only [smul_eq_mul, ← Finset.mul_sum] using hconv
  have hupper :
      (X.card : ℝ)⁻¹ * ∑ x ∈ X, Real.exp (∑ r ∈ Λ', (u r x - 2 * t ^ 2)) ≤ Real.exp L := by
    have hriesz := riesz_prod_avg_le hB Λ' hτ_pos.le ht_pos.le hc_norm hΛ'_diss
    have hratio : (B.card : ℝ) / (X.card : ℝ) ≤ 4 * M := by
      rw [div_le_iff₀ hXpos]
      have := (div_le_iff₀ (by positivity : (0 : ℝ) < 4 * M)).mp hXcard
      linarith
    have hτ_pow : τ * (1 + t) ^ Λ'.card ≤ 1 := by
      have h1t : (1 + t) ^ Λ'.card ≤ Real.exp (t * (D : ℝ)) := by
        calc (1 + t) ^ Λ'.card
          _ ≤ (Real.exp t) ^ Λ'.card :=
              pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp t]) _
          _ = Real.exp ((Λ'.card : ℝ) * t) := (Real.exp_nat_mul t Λ'.card).symm
          _ = Real.exp (t * (D : ℝ)) := by rw [hΛ'_card, mul_comm]
      calc τ * (1 + t) ^ Λ'.card
        _ ≤ τ * Real.exp (t * (D : ℝ)) := mul_le_mul_of_nonneg_left h1t hτ_pos.le
        _ = 1 := by
            dsimp only [τ, t]
            rw [← Real.exp_add]
            simp
    calc (X.card : ℝ)⁻¹ * ∑ x ∈ X, Real.exp (∑ r ∈ Λ', (u r x - 2 * t ^ 2))
      _ ≤ (X.card : ℝ)⁻¹ * ∑ x ∈ X, ∏ r ∈ Λ', (1 + u r x) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ ↦ hexp_le_prod x)
            (inv_nonneg.mpr hXpos.le)
      _ ≤ (X.card : ℝ)⁻¹ * ∑ x ∈ B, ∏ r ∈ Λ', (1 + u r x) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg hXB fun x _ _ ↦ hprod_nonneg x)
            (inv_nonneg.mpr hXpos.le)
      _ = ((B.card : ℝ) / (X.card : ℝ)) *
            ((B.card : ℝ)⁻¹ * ∑ x ∈ B, ∏ r ∈ Λ', (1 + u r x)) := by
          field_simp [hBpos.ne', hXpos.ne']
      _ ≤ (4 * M) * (1 + τ * (1 + t) ^ Λ'.card) :=
          mul_le_mul hratio hriesz
            (mul_nonneg (inv_nonneg.mpr hBpos.le)
              (Finset.sum_nonneg fun x _ ↦ hprod_nonneg x))
            (by positivity)
      _ ≤ (4 * M) * (1 + 1) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = Real.exp L := by
          dsimp only [L]
          rw [Real.exp_log (by positivity)]
          ring
  have hlower : L < (X.card : ℝ)⁻¹ * ∑ x ∈ X, ∑ r ∈ Λ', (u r x - 2 * t ^ 2) := by
    have hswap : (X.card : ℝ)⁻¹ * ∑ x ∈ X, ∑ r ∈ Λ', (u r x - 2 * t ^ 2) =
        ∑ r ∈ Λ', (t * (c r * charAvg X r).re - 2 * t ^ 2) := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_sub,
        ← mul_assoc, inv_mul_cancel₀ hXpos.ne', one_mul]
      congr 1
      dsimp only [u]
      rw [← Finset.mul_sum, ← mul_assoc, mul_comm ((X.card : ℝ)⁻¹) t, mul_assoc]
      congr 1
      have hre_avg : (c r * charAvg X r).re =
          (X.card : ℝ)⁻¹ * ∑ x ∈ X, (c r * ZMod.stdAddChar (-(r * x))).re := by
        have hmul : c r * charAvg X r =
            (((X.card : ℝ)⁻¹ : ℝ) : ℂ) * ∑ x ∈ X, c r * ZMod.stdAddChar (-(r * x)) := by
          rw [charAvg_apply, Complex.ofReal_inv, Complex.ofReal_natCast, ← mul_assoc,
            mul_comm (c r) ((X.card : ℂ)⁻¹), mul_assoc, Finset.mul_sum]
        rw [hmul, Complex.re_ofReal_mul, Complex.re_sum]
      exact hre_avg.symm
    rw [hswap]
    have hterm : ∀ r ∈ Λ', η ^ 2 / 32 ≤ t * (c r * charAvg X r).re - 2 * t ^ 2 := fun r hr ↦ by
      have h1 := mul_le_mul_of_nonneg_left (hc_re r hr) ht_pos.le
      dsimp only [t] at h1 ⊢
      linarith
    have hsum_ge : (D : ℝ) * (η ^ 2 / 32) ≤
        ∑ r ∈ Λ', (t * (c r * charAvg X r).re - 2 * t ^ 2) := by
      calc (D : ℝ) * (η ^ 2 / 32)
        _ = ∑ _r ∈ Λ', (η ^ 2 / 32) := by simp [hΛ'_card]
        _ ≤ ∑ r ∈ Λ', (t * (c r * charAvg X r).re - 2 * t ^ 2) := Finset.sum_le_sum hterm
    have hL_lt : L < (D : ℝ) * (η ^ 2 / 32) := by
      have hmul := mul_lt_mul_of_pos_right hD_gt (by positivity : (0 : ℝ) < η ^ 2 / 32)
      have heq : 32 * L / η ^ 2 * (η ^ 2 / 32) = L := by field_simp [hη0.ne']
      linarith
    linarith
  have hcontra : Real.exp L < Real.exp L :=
    lt_of_lt_of_le (Real.exp_lt_exp.mpr hlower) (hjensen.trans hupper)
  exact lt_irrefl _ hcontra

/-- **Relative Chang decomposition theorem on `ZMod q`**: for any dense subset `X ⊆ B` with
`|X| ≥ |B| / (4 * M)` (`1 ≤ M`) and any scale `η ∈ (0, 2]`, the large relative spectrum
`Δ = {r | η ≤ ‖charAvg X r - charAvg B r‖}` contains a subset `Λ ⊆ Δ` of size at most
`40 * log (8 * M) / η ^ 2` such that every `r ∈ Δ` decomposes as `s + ∑ a ∈ Λ, σ a * a` with
`σ a ∈ {-1, 0, 1}` and `‖charAvg B s‖ ≥ τ` for a threshold `τ ≥ exp (-5 * log (8 * M) / η)`. -/
theorem relative_chang {q : ℕ} [NeZero q] {B X : Finset (ZMod q)}
    (hXB : X ⊆ B) (hB : B.Nonempty)
    {M η : ℝ} (hM : 1 ≤ M) (hXcard : (B.card : ℝ) / (4 * M) ≤ (X.card : ℝ))
    (hη0 : 0 < η) (hη2 : η ≤ 2) :
    let L := Real.log (8 * M)
    let Δ := Finset.univ.filter fun r : ZMod q ↦ η ≤ ‖charAvg X r - charAvg B r‖
    ∃ (Λ : Finset (ZMod q)) (τ : ℝ),
      Λ ⊆ Δ ∧
      (Λ.card : ℝ) ≤ 40 * L / η ^ 2 ∧
      Real.exp (-5 * L / η) ≤ τ ∧
      0 < τ ∧ τ ≤ 1 ∧
      ∀ r ∈ Δ, ∃ (s : ZMod q) (σ : ZMod q → ℤ),
        τ ≤ ‖charAvg B s‖ ∧
        (∀ a ∈ Λ, σ a = -1 ∨ σ a = 0 ∨ σ a = 1) ∧
        r = s + ∑ a ∈ Λ, (σ a : ZMod q) * a := by
  classical
  intro L Δ
  have hL2 : 2 < L := two_lt_log_eight_mul hM
  let D : ℕ := ⌊32 * L / η ^ 2⌋₊ + 1
  let τ : ℝ := Real.exp (-(η / 8) * (D : ℝ))
  have hD_le : (D : ℝ) ≤ 40 * L / η ^ 2 := by
    have hfl : (⌊32 * L / η ^ 2⌋₊ : ℝ) ≤ 32 * L / η ^ 2 := Nat.floor_le (by positivity)
    have h1_le : (1 : ℝ) ≤ 8 * L / η ^ 2 := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < η ^ 2)]
      nlinarith
    have hsum_eq : 32 * L / η ^ 2 + 8 * L / η ^ 2 = 40 * L / η ^ 2 := by ring
    dsimp only [D]
    push_cast
    linarith
  have hτ_pos : 0 < τ := Real.exp_pos _
  have hτ_le1 : τ ≤ 1 := by
    dsimp only [τ]
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by nlinarith)
  have hτ_lo : Real.exp (-5 * L / η) ≤ τ := by
    dsimp only [τ]
    refine Real.exp_le_exp.mpr ?_
    have hmul := mul_le_mul_of_nonneg_left hD_le (by positivity : (0 : ℝ) ≤ η / 8)
    have heq : η / 8 * (40 * L / η ^ 2) = 5 * L / η := by field_simp [hη0.ne']; ring
    have hneg : -5 * L / η = -(5 * L / η) := by ring
    linarith
  let F : Finset (Finset (ZMod q)) := Δ.powerset.filter (IsRelDissociated B τ)
  have hFne : F.Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _),
      isRelDissociated_empty B τ⟩⟩
  obtain ⟨Λ, hΛ_mem, hΛ_max⟩ := Finset.exists_max_image F Finset.card hFne
  have hΛ_sub : Λ ⊆ Δ := Finset.mem_powerset.mp (Finset.mem_filter.mp hΛ_mem).1
  have hΛ_diss : IsRelDissociated B τ Λ := (Finset.mem_filter.mp hΛ_mem).2
  have hΛ_lt_D : Λ.card < D :=
    rel_dissociated_card_lt hXB hB hM hXcard hη0 hη2 hΛ_sub hΛ_diss
  have hΛ_card : (Λ.card : ℝ) ≤ 40 * L / η ^ 2 :=
    (Nat.cast_le.mpr hΛ_lt_D.le).trans hD_le
  refine ⟨Λ, τ, hΛ_sub, hΛ_card, hτ_lo, hτ_pos, hτ_le1, fun r hrΔ ↦ ?_⟩
  by_cases hrΛ : r ∈ Λ
  · refine ⟨0, fun a ↦ if a = r then 1 else 0, ?_, ?_, ?_⟩
    · rw [charAvg_zero hB, norm_one]
      exact hτ_le1
    · intro a _
      dsimp only
      split_ifs
      · exact Or.inr (Or.inr rfl)
      · exact Or.inr (Or.inl rfl)
    · rw [zero_add, Finset.sum_eq_single r]
      · simp
      · intro a _ har; simp [har]
      · intro hnr; exact absurd hrΛ hnr
  · have hnot : ¬ IsRelDissociated B τ (insert r Λ) := by
      intro hdiss_ins
      have hins_mem : insert r Λ ∈ F :=
        Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset hrΔ hΛ_sub), hdiss_ins⟩
      have hcard_le := hΛ_max (insert r Λ) hins_mem
      rw [Finset.card_insert_of_notMem hrΛ] at hcard_le
      omega
    unfold IsRelDissociated at hnot
    push Not at hnot
    obtain ⟨ε, hε_mem, ⟨a₀, ha₀_mem, ha₀_ne⟩, hbig⟩ := hnot
    have hεr_ne : ε r ≠ 0 := by
      intro h0
      have hε_Λ : ∀ a ∈ Λ, ε a = -1 ∨ ε a = 0 ∨ ε a = 1 :=
        fun a ha ↦ hε_mem a (Finset.mem_insert_of_mem ha)
      have ha₀_Λ : a₀ ∈ Λ := by
        rcases Finset.mem_insert.mp ha₀_mem with rfl | ha₀
        · exact absurd h0 ha₀_ne
        · exact ha₀
      have hsum_eq : (∑ a ∈ insert r Λ, (ε a : ZMod q) * a) = ∑ a ∈ Λ, (ε a : ZMod q) * a := by
        rw [Finset.sum_insert hrΛ, h0, Int.cast_zero, zero_mul, zero_add]
      rw [hsum_eq] at hbig
      have hlt := hΛ_diss ε hε_Λ ⟨a₀, ha₀_Λ, ha₀_ne⟩
      linarith
    set s_raw : ZMod q := ∑ a ∈ insert r Λ, (ε a : ZMod q) * a
    have hs_eq : s_raw = (ε r : ZMod q) * r + ∑ a ∈ Λ, (ε a : ZMod q) * a :=
      Finset.sum_insert hrΛ
    rcases hε_mem r (Finset.mem_insert_self r Λ) with hneg1 | hzero | hpos1
    · refine ⟨-s_raw, ε, ?_, fun a ha ↦ hε_mem a (Finset.mem_insert_of_mem ha), ?_⟩
      · rwa [norm_charAvg_neg]
      · rw [hs_eq, hneg1, Int.cast_neg, Int.cast_one]
        ring
    · exact absurd hzero hεr_ne
    · refine ⟨s_raw, fun a ↦ -ε a, hbig, fun a ha ↦ ?_, ?_⟩
      · rcases hε_mem a (Finset.mem_insert_of_mem ha) with h | h | h <;> simp [h]
      · rw [hs_eq, hpos1, Int.cast_one, one_mul]
        simp only [Int.cast_neg, neg_mul, Finset.sum_neg_distrib]
        ring

end RelativeChang

end ZMod
