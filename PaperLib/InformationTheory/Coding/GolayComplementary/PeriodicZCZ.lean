module

public import PaperLib.InformationTheory.Coding.ComplementaryCode.Basic
public import PaperLib.InformationTheory.Coding.GolayComplementary.Basic

/-!
# One-Dimensional Periodic Correlation, Golay-ZCZ Families, and the Tang–Fan–Matsufuji Bound

One-dimensional periodic cross-correlation and autocorrelation on finite complex sequences
`Fin N → ℂ` (`[NeZero N]`), zero-correlation-zone (ZCZ) and Golay-ZCZ sequence families, the
unconditional Tang–Fan–Matsufuji linear-algebraic ZCZ bound under standard Lean axioms, and the
canonical Tang–Fan–Matsufuji binary ZCZ bound conjecture:

1. **One-dimensional periodic correlation (`\label{def:gcs_pzcz_periodic_corr}`,
   `\label{thm:gcs_pzcz_corr_algebra}`)**:
   - `PaperLib.InformationTheory.GolayComplementary.periodicCrossCorr` and
     `PaperLib.InformationTheory.GolayComplementary.periodicAutoCorr`, defined via modular index
     shifts `PaperLib.Fin.cyclicShift` on `Fin N` (`[NeZero N]`).
   - Sesquilinearity, conjugate reflection symmetry (`periodicCrossCorr_neg`,
     `periodicAutoCorr_neg`), periodicity modulo `N` (`periodicCrossCorr_mod`), zero-lag `ℓ²`
     energy (`periodicAutoCorr_zero`), explicit non-negative and negative lag window formulas,
     and decomposition into aperiodic cross-correlations
     (`periodicCrossCorr_eq_aperiodicCrossCorr_add`).
2. **ZCZ and Golay-ZCZ sequence families (`\label{def:gcs_pzcz_families}`,
   `\label{prop:gcs_pzcz_reductions}`)**:
   - `PaperLib.InformationTheory.GolayComplementary.IsZCZFamily` (for arbitrary `{ι : Type*}`) and
     `PaperLib.InformationTheory.GolayComplementary.IsGolayZCZFamily` (for
     `{ι : Type*} [Fintype ι]`), together with non-negative lag reductions
     (`isZCZFamily_iff_nonneg`, `isGolayZCZFamily_iff_pos_nonneg`) and injectivity for non-zero
     sequences (`IsZCZFamily.injective`).
3. **Tang–Fan–Matsufuji ZCZ bound and binary ZCZ conjecture
   (`\label{thm:gcs_pzcz_tang_fan_matsufuji}`, `\label{conj:gcs_pzcz_binary_bound}`,
   `\label{prop:gcs_pzcz_witnesses}`)**:
   - `PaperLib.InformationTheory.GolayComplementary.IsZCZFamily.card_mul_succ_le`,
     `PaperLib.InformationTheory.GolayComplementary.IsZCZFamily.mul_succ_le`, and
     `PaperLib.InformationTheory.GolayComplementary.IsZCZFamily.le_div`: every `(M, N, Z)`-ZCZ
     family of non-zero sequences satisfies `M * (Z + 1) ≤ N` and `(Z : ℝ) ≤ (N : ℝ) / (M : ℝ)`.
   - `PaperLib.InformationTheory.GolayComplementary.TangFanMatsufujiBinaryZCZConjecture`: the
     canonical open conjecture of Tang, Fan, and Matsufuji (2000) asserting `2 * M * Z ≤ N` for
     every binary `(M, N, Z)`-ZCZ family with `2 ≤ M`, together with conditional real-division
     corollary, unconditional `Z = 0` base case, sharpness of `2 ≤ M` on the length-`4`
     single-sequence family `![golayPairFourA]`, and a concrete `(2, 4, 1)`-Golay-ZCZ positive
     witness attaining `2 * M * Z = N`.

## Main declarations

* `PaperLib.InformationTheory.GolayComplementary.periodicCrossCorr`,
  `PaperLib.InformationTheory.GolayComplementary.periodicAutoCorr`,
  `PaperLib.InformationTheory.GolayComplementary.periodicCrossCorr_eq_aperiodicCrossCorr_add`
* `PaperLib.InformationTheory.GolayComplementary.IsZCZFamily`,
  `PaperLib.InformationTheory.GolayComplementary.IsGolayZCZFamily`,
  `PaperLib.InformationTheory.GolayComplementary.isZCZFamily_iff_nonneg`,
  `PaperLib.InformationTheory.GolayComplementary.isGolayZCZFamily_iff_pos_nonneg`,
  `PaperLib.InformationTheory.GolayComplementary.IsZCZFamily.injective`
* `PaperLib.InformationTheory.GolayComplementary.IsZCZFamily.card_mul_succ_le`,
  `PaperLib.InformationTheory.GolayComplementary.IsZCZFamily.mul_succ_le`,
  `PaperLib.InformationTheory.GolayComplementary.IsZCZFamily.le_div`
* `PaperLib.InformationTheory.GolayComplementary.TangFanMatsufujiBinaryZCZConjecture`,
  `PaperLib.InformationTheory.GolayComplementary.zcz_le_div_two_mul_of_tangFanMatsufuji`,
  `PaperLib.InformationTheory.GolayComplementary.two_mul_zcz_zero_le`,
  `PaperLib.InformationTheory.GolayComplementary.isZCZFamily_singleton_golayPairFourA`,
  `PaperLib.InformationTheory.GolayComplementary.not_two_mul_one_zcz_le_four_singleton`,
  `PaperLib.InformationTheory.GolayComplementary.golayZCZPairFour`,
  `PaperLib.InformationTheory.GolayComplementary.golayZCZPairFour_def`,
  `PaperLib.InformationTheory.GolayComplementary.golayZCZPairFour_apply`,
  `PaperLib.InformationTheory.GolayComplementary.isGolayZCZFamily_golayZCZPairFour`

## References

* X. H. Tang, P. Z. Fan, and S. Matsufuji, *Lower bounds on correlation of spreading sequence set
  with low or zero correlation zone*, Electron. Lett. **36** (2000), no. 6, 551–552.
* H. He, P. Stoica, and J. Li, *On aperiodic-correlation bounds*, IEEE Signal Process. Lett.
  (2009), doi:10.1109/LSP.2009.2038108.
* C.-C. Tseng and C. L. Liu, *Complementary sets of sequences*, IEEE Trans. Inform. Theory **18**
  (1972), no. 5, 644–652, doi:10.1109/TIT.1972.1054860.
* F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*, North-Holland,
  Amsterdam, 1977, ISBN 0-444-85193-3.
-/

public section

namespace PaperLib.InformationTheory.GolayComplementary

open scoped BigOperators

/-! ### Private Norm, Cyclic-Index, and Orthogonal-Row Helpers -/

section PrivateHelpers

private lemma mul_star_eq_ofReal_norm_sq (z : ℂ) :
    z * star z = ((‖z‖ : ℝ) : ℂ) ^ 2 := by
  change z * starRingEnd ℂ z = ((‖z‖ : ℝ) : ℂ) ^ 2
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast
  rfl

private lemma star_mul_eq_ofReal_norm_sq (z : ℂ) :
    star z * z = ((‖z‖ : ℝ) : ℂ) ^ 2 := by
  rw [mul_comm, mul_star_eq_ofReal_norm_sq]

private lemma cyclicShift_nat_of_lt {N : ℕ} [NeZero N] (k : Fin N) {t : ℕ}
    (h : k.val + t < N) :
    PaperLib.Fin.cyclicShift k (t : ℤ) = ⟨k.val + t, h⟩ := by
  apply (ZMod.finEquiv N).injective
  have hcast : ∀ x : Fin N, ZMod.finEquiv N x = ((x.val : ℕ) : ZMod N) := by
    rcases N with _ | n
    · exact (NeZero.ne 0 rfl).elim
    · intro x
      exact (@ZMod.natCast_zmod_val (n + 1) _ x).symm
  rw [PaperLib.Fin.zmodFinEquiv_cyclicShift, hcast, hcast]
  simp [Nat.cast_add]

private lemma cyclicShift_nat_of_ge {N : ℕ} [NeZero N] (k : Fin N) {t : ℕ}
    (ht : t < N) (h : N ≤ k.val + t) :
    PaperLib.Fin.cyclicShift k (t : ℤ) = ⟨k.val + t - N, by omega⟩ := by
  apply (ZMod.finEquiv N).injective
  have hcast : ∀ x : Fin N, ZMod.finEquiv N x = ((x.val : ℕ) : ZMod N) := by
    rcases N with _ | n
    · exact (NeZero.ne 0 rfl).elim
    · intro x
      exact (@ZMod.natCast_zmod_val (n + 1) _ x).symm
  rw [PaperLib.Fin.zmodFinEquiv_cyclicShift, hcast, hcast]
  have hadd : ((k.val + t - N : ℕ) : ZMod N) + (N : ZMod N) =
      ((k.val : ℕ) : ZMod N) + ((t : ℕ) : ZMod N) := by
    rw [← Nat.cast_add, Nat.sub_add_cancel h, Nat.cast_add]
  simpa [ZMod.natCast_self] using hadd.symm

private lemma card_le_of_orthogonal_nonzero_rows {α β : Type*} [Fintype α] [Fintype β]
    (V : α → β → ℂ)
    (hne : ∀ a : α, ∃ b : β, V a b ≠ 0)
    (hortho : ∀ a₁ a₂ : α, a₁ ≠ a₂ → ∑ b : β, V a₁ b * star (V a₂ b) = 0) :
    Fintype.card α ≤ Fintype.card β := by
  classical
  let E : α → ℝ := fun a ↦ ∑ b : β, ‖V a b‖ ^ 2
  have hE_pos : ∀ a : α, 0 < E a := fun a ↦ by
    obtain ⟨b₀, hb₀⟩ := hne a
    exact Finset.sum_pos' (fun b _ ↦ sq_nonneg ‖V a b‖)
      ⟨b₀, Finset.mem_univ b₀, sq_pos_of_pos (norm_pos_iff.mpr hb₀)⟩
  have hE_cast : ∀ a : α, ((E a : ℝ) : ℂ) = ∑ b : β, V a b * star (V a b) := fun a ↦ by
    simp only [E, mul_star_eq_ofReal_norm_sq]
    push_cast
    rfl
  have hcol_le : ∀ b₀ : β, ∑ a : α, ‖V a b₀‖ ^ 2 / E a ≤ 1 := fun b₀ ↦ by
    let S : β → ℂ := fun b ↦ ∑ a : α, ((E a : ℂ)⁻¹) * star (V a b₀) * V a b
    let r : β → ℂ := fun b ↦ (if b = b₀ then (1 : ℂ) else 0) - S b
    have hnonneg : 0 ≤ ∑ b : β, ‖r b‖ ^ 2 :=
      Finset.sum_nonneg fun b _ ↦ sq_nonneg ‖r b‖
    have hSb₀ : S b₀ = ((∑ a : α, ‖V a b₀‖ ^ 2 / E a : ℝ) : ℂ) := by
      simp only [S]
      have hterm : ∀ a : α, ((E a : ℂ)⁻¹) * star (V a b₀) * V a b₀ =
          ((‖V a b₀‖ ^ 2 / E a : ℝ) : ℂ) := fun a ↦ by
        rw [mul_assoc, star_mul_eq_ofReal_norm_sq, div_eq_inv_mul]
        push_cast
        rfl
      simp_rw [hterm]
      push_cast
      rfl
    have hSb₀_star : star (S b₀) = S b₀ := by
      rw [hSb₀]
      exact Complex.conj_ofReal _
    have hSS : ∑ b : β, S b * star (S b) = S b₀ := by
      have hS_star : ∀ b : β,
          star (S b) = ∑ a : α, (E a : ℂ)⁻¹ * V a b₀ * star (V a b) := fun b ↦ by
        simp only [S, star_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        have hc : star ((E a : ℝ) : ℂ) = ((E a : ℝ) : ℂ) := Complex.conj_ofReal _
        simp only [star_mul, star_inv₀, star_star, hc]
        ring
      have hswap : (∑ b : β, S b * star (S b)) =
          ∑ a₁ : α, ∑ a₂ : α,
            ((E a₁ : ℂ)⁻¹ * star (V a₁ b₀) * ((E a₂ : ℂ)⁻¹ * V a₂ b₀)) *
              ∑ b : β, V a₁ b * star (V a₂ b) := by
        simp_rw [hS_star]
        simp only [S]
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a₁ _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a₂ _ ↦ ?_
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        ring
      rw [hswap]
      have hinner : ∀ a₁ : α,
          (∑ a₂ : α, ((E a₁ : ℂ)⁻¹ * star (V a₁ b₀) * ((E a₂ : ℂ)⁻¹ * V a₂ b₀)) *
              ∑ b : β, V a₁ b * star (V a₂ b)) =
            (E a₁ : ℂ)⁻¹ * star (V a₁ b₀) * V a₁ b₀ := fun a₁ ↦ by
        rw [Finset.sum_eq_single a₁]
        · rw [← hE_cast a₁]
          have hneE : ((E a₁ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hE_pos a₁).ne'
          field_simp [hneE]
        · intro a₂ _ ha₂
          rw [hortho a₁ a₂ ha₂.symm, mul_zero]
        · intro ha₁
          exact absurd (Finset.mem_univ a₁) ha₁
      simp_rw [hinner]
      rfl
    have hsumC : (((∑ b : β, ‖r b‖ ^ 2 : ℝ) : ℂ)) = 1 - S b₀ := by
      have hr : (((∑ b : β, ‖r b‖ ^ 2 : ℝ) : ℂ)) = ∑ b : β, r b * star (r b) := by
        simp_rw [mul_star_eq_ofReal_norm_sq]
        push_cast
        rfl
      rw [hr]
      have hexp : ∀ b : β, r b * star (r b) =
          (if b₀ = b then (1 : ℂ) else 0) -
          (if b₀ = b then star (S b) else 0) -
          (if b₀ = b then S b else 0) +
          S b * star (S b) := fun b ↦ by
        simp only [r, star_sub]
        by_cases hb : b = b₀
        · subst hb; simp; ring
        · have hb' : b₀ ≠ b := Ne.symm hb
          simp [hb, hb']
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq]
      simp only [Finset.mem_univ, ite_true, hSb₀_star, hSS]
      ring
    rw [hSb₀] at hsumC
    have hre := congrArg Complex.re hsumC
    simp only [Complex.ofReal_re, Complex.sub_re, Complex.one_re] at hre
    linarith
  have htotal : (Fintype.card α : ℝ) ≤ (Fintype.card β : ℝ) := by
    calc
      (Fintype.card α : ℝ) = ∑ a : α, (E a / E a) := by
        have h1 : ∀ a : α, E a / E a = (1 : ℝ) := fun a ↦ div_self (hE_pos a).ne'
        simp [h1]
      _ = ∑ a : α, ∑ b : β, ‖V a b‖ ^ 2 / E a := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [← Finset.sum_div]
      _ = ∑ b : β, ∑ a : α, ‖V a b‖ ^ 2 / E a := Finset.sum_comm
      _ ≤ ∑ _b : β, (1 : ℝ) := Finset.sum_le_sum fun b _ ↦ hcol_le b
      _ = (Fintype.card β : ℝ) := by simp
  exact_mod_cast htotal

end PrivateHelpers

/-! ### One-Dimensional Periodic Cross-Correlation and Autocorrelation -/

section PeriodicCorrelation

variable {N : ℕ} [NeZero N]

/-- One-dimensional periodic cross-correlation
$R_{\mathbf{a}, \mathbf{b}}(\tau) = \sum_{k=0}^{N-1} a_k \overline{b_{\langle k+\tau\rangle_N}}$
of two length-`N` complex sequences `a, b : Fin N → ℂ` (`[NeZero N]`) at integer shift `τ : ℤ`. -/
def periodicCrossCorr (a b : Fin N → ℂ) (τ : ℤ) : ℂ :=
  ∑ k : Fin N, a k * star (b (PaperLib.Fin.cyclicShift k τ))

/-- Function-level definitional equation for `periodicCrossCorr`. -/
theorem periodicCrossCorr_def (a b : Fin N → ℂ) :
    periodicCrossCorr a b =
      fun τ : ℤ ↦ ∑ k : Fin N, a k * star (b (PaperLib.Fin.cyclicShift k τ)) := by
  rfl

/-- Pointwise evaluation formula for `periodicCrossCorr`. -/
@[grind =]
theorem periodicCrossCorr_apply (a b : Fin N → ℂ) (τ : ℤ) :
    periodicCrossCorr a b τ = ∑ k : Fin N, a k * star (b (PaperLib.Fin.cyclicShift k τ)) := by
  rfl

/-- One-dimensional periodic autocorrelation
$R_{\mathbf{a}}(\tau) = R_{\mathbf{a}, \mathbf{a}}(\tau)$ of a length-`N` complex sequence
`a : Fin N → ℂ` (`[NeZero N]`). -/
def periodicAutoCorr (a : Fin N → ℂ) (τ : ℤ) : ℂ :=
  periodicCrossCorr a a τ

/-- Function-level definitional equation for `periodicAutoCorr`. -/
theorem periodicAutoCorr_def (a : Fin N → ℂ) :
    periodicAutoCorr a = periodicCrossCorr a a := by
  rfl

/-- Pointwise evaluation formula for `periodicAutoCorr`. -/
@[grind =]
theorem periodicAutoCorr_apply (a : Fin N → ℂ) (τ : ℤ) :
    periodicAutoCorr a τ = periodicCrossCorr a a τ := by
  rfl

/-- Periodic cross-correlation with `0` on the left vanishes identically. -/
@[simp]
theorem periodicCrossCorr_zero_left (b : Fin N → ℂ) (τ : ℤ) :
    periodicCrossCorr 0 b τ = 0 := by
  simp [periodicCrossCorr_apply]

/-- Periodic cross-correlation with `0` on the right vanishes identically. -/
@[simp]
theorem periodicCrossCorr_zero_right (a : Fin N → ℂ) (τ : ℤ) :
    periodicCrossCorr a 0 τ = 0 := by
  simp [periodicCrossCorr_apply]

/-- Additivity of `periodicCrossCorr` in its first sequence argument. -/
theorem periodicCrossCorr_add_left (a₁ a₂ b : Fin N → ℂ) (τ : ℤ) :
    periodicCrossCorr (a₁ + a₂) b τ = periodicCrossCorr a₁ b τ + periodicCrossCorr a₂ b τ := by
  simp only [periodicCrossCorr_apply, Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- Additivity of `periodicCrossCorr` in its second sequence argument. -/
theorem periodicCrossCorr_add_right (a b₁ b₂ : Fin N → ℂ) (τ : ℤ) :
    periodicCrossCorr a (b₁ + b₂) τ = periodicCrossCorr a b₁ τ + periodicCrossCorr a b₂ τ := by
  simp only [periodicCrossCorr_apply, Pi.add_apply, star_add, mul_add, Finset.sum_add_distrib]

/-- Complex linearity of `periodicCrossCorr` in its first sequence argument. -/
theorem periodicCrossCorr_smul_left (c : ℂ) (a b : Fin N → ℂ) (τ : ℤ) :
    periodicCrossCorr (c • a) b τ = c * periodicCrossCorr a b τ := by
  simp only [periodicCrossCorr_apply, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]

/-- Conjugate linearity of `periodicCrossCorr` in its second sequence argument. -/
theorem periodicCrossCorr_smul_right (c : ℂ) (a b : Fin N → ℂ) (τ : ℤ) :
    periodicCrossCorr a (c • b) τ = star c * periodicCrossCorr a b τ := by
  rw [periodicCrossCorr_apply, periodicCrossCorr_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Pi.smul_apply, smul_eq_mul, star_mul']
  ring

/-- Conjugate reflection symmetry of periodic cross-correlation:
`periodicCrossCorr a b (-τ) = star (periodicCrossCorr b a τ)`. -/
theorem periodicCrossCorr_neg (a b : Fin N → ℂ) (τ : ℤ) :
    periodicCrossCorr a b (-τ) = star (periodicCrossCorr b a τ) := by
  rw [periodicCrossCorr_apply, periodicCrossCorr_apply, star_sum]
  refine Fintype.sum_equiv (PaperLib.Fin.cyclicShiftEquiv (-τ)) _ _ fun k ↦ ?_
  rw [PaperLib.Fin.cyclicShiftEquiv_apply, ← PaperLib.Fin.cyclicShift_add, neg_add_cancel,
    PaperLib.Fin.cyclicShift_zero, star_mul', star_star, mul_comm]

/-- Conjugate reflection symmetry of periodic autocorrelation:
`periodicAutoCorr a (-τ) = star (periodicAutoCorr a τ)`. -/
theorem periodicAutoCorr_neg (a : Fin N → ℂ) (τ : ℤ) :
    periodicAutoCorr a (-τ) = star (periodicAutoCorr a τ) := by
  rw [periodicAutoCorr_apply, periodicAutoCorr_apply, periodicCrossCorr_neg]

/-- Periodicity of `periodicCrossCorr` modulo `N`. -/
theorem periodicCrossCorr_mod (a b : Fin N → ℂ) {τ₁ τ₂ : ℤ}
    (h : (τ₁ : ZMod N) = (τ₂ : ZMod N)) :
    periodicCrossCorr a b τ₁ = periodicCrossCorr a b τ₂ := by
  rw [periodicCrossCorr_apply, periodicCrossCorr_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [PaperLib.Fin.cyclicShift_eq_cyclicShift_of_zmod h]

/-- Zero-lag periodic cross-correlation equals the standard complex inner product
$\sum_{k=0}^{N-1} a_k \overline{b_k}$. -/
theorem periodicCrossCorr_zero (a b : Fin N → ℂ) :
    periodicCrossCorr a b 0 = ∑ k : Fin N, a k * star (b k) := by
  simp [periodicCrossCorr_apply]

/-- Zero-lag periodic autocorrelation equals the `ℓ²` energy $\sum_{k=0}^{N-1} \|a_k\|^2$. -/
theorem periodicAutoCorr_zero (a : Fin N → ℂ) :
    periodicAutoCorr a 0 = ∑ k : Fin N, ((‖a k‖ : ℝ) : ℂ) ^ 2 := by
  rw [periodicAutoCorr_apply, periodicCrossCorr_zero]
  refine Finset.sum_congr rfl fun k _ ↦ mul_star_eq_ofReal_norm_sq (a k)

/-- Zero-lag periodic autocorrelation of a constant-unit-norm sequence of length `N` equals `N`. -/
theorem IsConstantUnitNorm.periodicAutoCorr_zero {a : Fin N → ℂ} (ha : IsConstantUnitNorm a) :
    periodicAutoCorr a 0 = (N : ℂ) := by
  rw [PaperLib.InformationTheory.GolayComplementary.periodicAutoCorr_zero]
  have h1 : ∀ k : Fin N, ((‖a k‖ : ℝ) : ℂ) ^ 2 = 1 := fun k ↦ by
    rw [isConstantUnitNorm_iff.mp ha k]
    simp
  simp [h1]

/-- Negative-lag shifted-first-argument representation of `periodicCrossCorr`:
$\sum_{k=0}^{N-1} a_{\langle k - \tau \rangle_N} \overline{b_k}$ equals `periodicCrossCorr a b τ`
for all `τ : ℤ` (in particular for `-(N - 1) ≤ τ ≤ -1`). -/
theorem periodicCrossCorr_of_neg (a b : Fin N → ℂ) (τ : ℤ) :
    periodicCrossCorr a b τ = ∑ k : Fin N, a (PaperLib.Fin.cyclicShift k (-τ)) * star (b k) := by
  rw [periodicCrossCorr_apply]
  refine Fintype.sum_equiv (PaperLib.Fin.cyclicShiftEquiv τ) _ _ fun k ↦ ?_
  rw [PaperLib.Fin.cyclicShiftEquiv_apply, ← PaperLib.Fin.cyclicShift_add, add_neg_cancel,
    PaperLib.Fin.cyclicShift_zero]

private lemma periodicCrossCorr_nat_eq_aperiodicCrossCorr_add (a b : Fin N → ℂ) {t : ℕ}
    (ht_lt : t < N) :
    periodicCrossCorr a b (t : ℤ) =
      aperiodicCrossCorr a b (t : ℤ) + aperiodicCrossCorr a b ((t : ℤ) - (N : ℤ)) := by
  rw [periodicCrossCorr_apply,
    ← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin N))
      (fun k : Fin N ↦ k.val + t < N)]
  congr 1
  · rw [aperiodicCrossCorr_of_nonneg a b (Nat.cast_nonneg t) (Int.ofNat_lt.mpr ht_lt)]
    refine (Finset.sum_bij
      (fun (i : Fin (N - (t : ℤ).natAbs)) _ ↦ (⟨i.val, by omega⟩ : Fin N))
      ?_ ?_ ?_ ?_).symm
    · intro i _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩
    · intro i₁ _ i₂ _ h
      exact Fin.ext (Fin.mk.inj h)
    · intro k hk
      rcases Finset.mem_filter.mp hk with ⟨_, hk_lt⟩
      exact ⟨⟨k.val, by omega⟩, Finset.mem_univ _, rfl⟩
    · intro i _
      let k₀ : Fin N := ⟨i.val, by omega⟩
      have hi_lt : k₀.val + t < N := by dsimp [k₀]; omega
      have hcyc : PaperLib.Fin.cyclicShift k₀ (t : ℤ) = ⟨i.val + (t : ℤ).natAbs, by omega⟩ := by
        rw [cyclicShift_nat_of_lt k₀ hi_lt]
        ext
        dsimp [k₀]
      change a k₀ * star (b ⟨i.val + (t : ℤ).natAbs, by omega⟩) =
        a k₀ * star (b (PaperLib.Fin.cyclicShift k₀ (t : ℤ)))
      rw [hcyc]
  · rcases Nat.eq_zero_or_pos t with rfl | ht_pos
    · simp only [Nat.cast_zero, zero_sub, aperiodicCrossCorr_eq_zero_of_le_neg a b (le_refl _)]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hk_not := (Finset.mem_filter.mp hk).2
      exact absurd (by simp : k.val + 0 < N) hk_not
    · have hneg1 : -(N : ℤ) < (t : ℤ) - (N : ℤ) := by omega
      have hneg2 : (t : ℤ) - (N : ℤ) < 0 := by omega
      rw [aperiodicCrossCorr_of_neg a b hneg1 hneg2]
      refine (Finset.sum_bij
        (fun (i : Fin (N - ((t : ℤ) - (N : ℤ)).natAbs)) _ ↦
          (⟨i.val + ((t : ℤ) - (N : ℤ)).natAbs, by omega⟩ : Fin N))
        ?_ ?_ ?_ ?_).symm
      · intro i _
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        dsimp
        omega
      · intro i₁ _ i₂ _ h
        have hv := Fin.mk.inj h
        exact Fin.ext (by omega)
      · intro k hk
        have hk_ge : N ≤ k.val + t := Nat.not_lt.mp (Finset.mem_filter.mp hk).2
        refine ⟨⟨k.val - (N - t), by omega⟩, Finset.mem_univ _, ?_⟩
        ext
        dsimp
        omega
      · intro i _
        let k₀ : Fin N := ⟨i.val + ((t : ℤ) - (N : ℤ)).natAbs, by omega⟩
        have hi_ge : N ≤ k₀.val + t := by dsimp [k₀]; omega
        have hcyc : PaperLib.Fin.cyclicShift k₀ (t : ℤ) = ⟨i.val, by omega⟩ := by
          rw [cyclicShift_nat_of_ge k₀ ht_lt hi_ge]
          ext
          dsimp [k₀]
          omega
        change a k₀ * star (b ⟨i.val, by omega⟩) =
          a k₀ * star (b (PaperLib.Fin.cyclicShift k₀ (t : ℤ)))
        rw [hcyc]

/-- Exact decomposition of 1D periodic cross-correlation into aperiodic cross-correlations on
`0 ≤ τ < N`: `periodicCrossCorr a b τ = aperiodicCrossCorr a b τ + aperiodicCrossCorr a b (τ - N)`.
-/
theorem periodicCrossCorr_eq_aperiodicCrossCorr_add (a b : Fin N → ℂ) {τ : ℤ}
    (h0 : 0 ≤ τ) (hN : τ < (N : ℤ)) :
    periodicCrossCorr a b τ =
      aperiodicCrossCorr a b τ + aperiodicCrossCorr a b (τ - (N : ℤ)) := by
  have ht_eq : (τ.natAbs : ℤ) = τ := Int.natAbs_of_nonneg h0
  have ht_lt : τ.natAbs < N := by omega
  rw [← ht_eq]
  exact periodicCrossCorr_nat_eq_aperiodicCrossCorr_add a b ht_lt

end PeriodicCorrelation

/-! ### ZCZ and Golay-ZCZ Sequence Families and the Tang–Fan–Matsufuji Bound -/

section ZCZFamilies

/-- An indexed family `C : ι → Fin N → ℂ` (`[NeZero N]`) is a *zero correlation zone (ZCZ) family*
of width parameter `Z : ℕ` if:
(1) `periodicAutoCorr (C γ) τ = 0` for all `γ : ι` and `1 ≤ |τ| ≤ Z`, and
(2) `periodicCrossCorr (C γ₁) (C γ₂) τ = 0` for all `γ₁ ≠ γ₂` and `|τ| ≤ Z`. -/
def IsZCZFamily {N : ℕ} [NeZero N] {ι : Type*} (C : ι → Fin N → ℂ) (Z : ℕ) : Prop :=
  (∀ γ : ι, ∀ τ : ℤ, 1 ≤ |τ| → |τ| ≤ (Z : ℤ) → periodicAutoCorr (C γ) τ = 0) ∧
    (∀ γ₁ γ₂ : ι, γ₁ ≠ γ₂ → ∀ τ : ℤ, |τ| ≤ (Z : ℤ) → periodicCrossCorr (C γ₁) (C γ₂) τ = 0)

/-- Definitional unfolding equation for `IsZCZFamily`. -/
theorem isZCZFamily_def {N : ℕ} [NeZero N] {ι : Type*} (C : ι → Fin N → ℂ) (Z : ℕ) :
    IsZCZFamily C Z =
      ((∀ γ : ι, ∀ τ : ℤ, 1 ≤ |τ| → |τ| ≤ (Z : ℤ) → periodicAutoCorr (C γ) τ = 0) ∧
        (∀ γ₁ γ₂ : ι, γ₁ ≠ γ₂ → ∀ τ : ℤ, |τ| ≤ (Z : ℤ) →
          periodicCrossCorr (C γ₁) (C γ₂) τ = 0)) := by
  rfl

/-- Logical characterization of `IsZCZFamily`. -/
@[grind =]
theorem isZCZFamily_iff {N : ℕ} [NeZero N] {ι : Type*} {C : ι → Fin N → ℂ} {Z : ℕ} :
    IsZCZFamily C Z ↔
      (∀ γ : ι, ∀ τ : ℤ, 1 ≤ |τ| → |τ| ≤ (Z : ℤ) → periodicAutoCorr (C γ) τ = 0) ∧
        (∀ γ₁ γ₂ : ι, γ₁ ≠ γ₂ → ∀ τ : ℤ, |τ| ≤ (Z : ℤ) →
          periodicCrossCorr (C γ₁) (C γ₂) τ = 0) := by
  rfl

/-- A finite indexed family `C : ι → Fin N → ℂ` (`[Fintype ι]`, `[NeZero N]`) is a *Golay-ZCZ
sequence family* of width parameter `Z : ℕ` if `C` is both a Golay complementary family
(`∑ γ, aperiodicAutoCorr (C γ) τ = 0` for all `τ ≠ 0`) and a ZCZ family of width parameter `Z`. -/
def IsGolayZCZFamily {N : ℕ} [NeZero N] {ι : Type*} [Fintype ι] (C : ι → Fin N → ℂ)
    (Z : ℕ) : Prop :=
  IsGolayComplementaryFamily C ∧ IsZCZFamily C Z

/-- Definitional unfolding equation for `IsGolayZCZFamily`. -/
theorem isGolayZCZFamily_def {N : ℕ} [NeZero N] {ι : Type*} [Fintype ι] (C : ι → Fin N → ℂ)
    (Z : ℕ) :
    IsGolayZCZFamily C Z = (IsGolayComplementaryFamily C ∧ IsZCZFamily C Z) := by
  rfl

/-- Logical characterization of `IsGolayZCZFamily`. -/
@[simp, grind =]
theorem isGolayZCZFamily_iff {N : ℕ} [NeZero N] {ι : Type*} [Fintype ι] {C : ι → Fin N → ℂ}
    {Z : ℕ} :
    IsGolayZCZFamily C Z ↔ IsGolayComplementaryFamily C ∧ IsZCZFamily C Z := by
  rfl

/-- Projection from `IsGolayZCZFamily` to `IsGolayComplementaryFamily`. -/
theorem IsGolayZCZFamily.isGolayComplementaryFamily {N : ℕ} [NeZero N] {ι : Type*} [Fintype ι]
    {C : ι → Fin N → ℂ} {Z : ℕ} (h : IsGolayZCZFamily C Z) :
    IsGolayComplementaryFamily C :=
  h.1

/-- Projection from `IsGolayZCZFamily` to `IsZCZFamily`. -/
theorem IsGolayZCZFamily.isZCZFamily {N : ℕ} [NeZero N] {ι : Type*} [Fintype ι]
    {C : ι → Fin N → ℂ} {Z : ℕ} (h : IsGolayZCZFamily C Z) :
    IsZCZFamily C Z :=
  h.2

/-- Non-negative shift reduction for `IsZCZFamily`: by conjugate reflection symmetry, checking
`1 ≤ τ ≤ Z` for autocorrelation and `0 ≤ τ ≤ Z` for cross-correlation over `τ : ℕ` is necessary and
sufficient. -/
theorem isZCZFamily_iff_nonneg {N : ℕ} [NeZero N] {ι : Type*} {C : ι → Fin N → ℂ}
    {Z : ℕ} :
    IsZCZFamily C Z ↔
      (∀ γ : ι, ∀ τ : ℕ, 1 ≤ τ → τ ≤ Z → periodicAutoCorr (C γ) (τ : ℤ) = 0) ∧
        (∀ γ₁ γ₂ : ι, γ₁ ≠ γ₂ → ∀ τ : ℕ, τ ≤ Z → periodicCrossCorr (C γ₁) (C γ₂) (τ : ℤ) = 0) := by
  constructor
  · rintro ⟨hauto, hcross⟩
    refine ⟨fun γ τ h1 hZ ↦ hauto γ (τ : ℤ) ?_ ?_,
      fun γ₁ γ₂ hne τ hZ ↦ hcross γ₁ γ₂ hne (τ : ℤ) ?_⟩
    · rw [abs_of_nonneg (Nat.cast_nonneg τ)]
      exact_mod_cast h1
    · rw [abs_of_nonneg (Nat.cast_nonneg τ)]
      exact_mod_cast hZ
    · rw [abs_of_nonneg (Nat.cast_nonneg τ)]
      exact_mod_cast hZ
  · rintro ⟨hauto, hcross⟩
    refine ⟨fun γ τ h1 hZ ↦ ?_, fun γ₁ γ₂ hne τ hZ ↦ ?_⟩
    · rcases le_or_gt 0 τ with h0 | hneg
      · rw [abs_of_nonneg h0] at h1 hZ
        have heq : τ = (τ.natAbs : ℤ) := (Int.natAbs_of_nonneg h0).symm
        rw [heq]
        exact hauto γ τ.natAbs (by omega) (by omega)
      · rw [abs_of_neg hneg] at h1 hZ
        have heq : τ = -(τ.natAbs : ℤ) := by omega
        rw [heq, periodicAutoCorr_neg, hauto γ τ.natAbs (by omega) (by omega), star_zero]
    · rcases le_or_gt 0 τ with h0 | hneg
      · rw [abs_of_nonneg h0] at hZ
        have heq : τ = (τ.natAbs : ℤ) := (Int.natAbs_of_nonneg h0).symm
        rw [heq]
        exact hcross γ₁ γ₂ hne τ.natAbs (by omega)
      · rw [abs_of_neg hneg] at hZ
        have heq : τ = -(τ.natAbs : ℤ) := by omega
        rw [heq, periodicCrossCorr_neg, hcross γ₂ γ₁ hne.symm τ.natAbs (by omega), star_zero]

/-- Combined positive/non-negative shift criterion for `IsGolayZCZFamily`. -/
theorem isGolayZCZFamily_iff_pos_nonneg {N : ℕ} [NeZero N] {ι : Type*} [Fintype ι]
    {C : ι → Fin N → ℂ} {Z : ℕ} :
    IsGolayZCZFamily C Z ↔
      (∀ τ : ℕ, 0 < τ → τ < N → ∑ γ : ι, aperiodicAutoCorr (C γ) (τ : ℤ) = 0) ∧
        (∀ γ : ι, ∀ τ : ℕ, 1 ≤ τ → τ ≤ Z → periodicAutoCorr (C γ) (τ : ℤ) = 0) ∧
        (∀ γ₁ γ₂ : ι, γ₁ ≠ γ₂ → ∀ τ : ℕ, τ ≤ Z → periodicCrossCorr (C γ₁) (C γ₂) (τ : ℤ) = 0) := by
  rw [isGolayZCZFamily_iff, isGolayComplementaryFamily_iff_pos, isZCZFamily_iff_nonneg]

/-- Non-zero sequences in a ZCZ family are pairwise distinct (`Function.Injective C`). -/
theorem IsZCZFamily.injective {N : ℕ} [NeZero N] {ι : Type*} {C : ι → Fin N → ℂ}
    {Z : ℕ} (hC : IsZCZFamily C Z) (hne : ∀ γ : ι, C γ ≠ 0) :
    Function.Injective C := by
  intro γ₁ γ₂ heq
  by_contra hγ
  have hzero := hC.2 γ₁ γ₂ hγ 0 (by simp)
  rw [heq, ← periodicAutoCorr_apply, periodicAutoCorr_zero] at hzero
  have hreal : ∑ k : Fin N, ‖C γ₂ k‖ ^ 2 = 0 := by
    have hcast : (((∑ k : Fin N, ‖C γ₂ k‖ ^ 2 : ℝ) : ℂ)) = 0 := by
      simpa using hzero
    exact Complex.ofReal_eq_zero.mp hcast
  have hall : ∀ k : Fin N, C γ₂ k = 0 := fun k ↦ by
    have hk0 : ‖C γ₂ k‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg ‖C γ₂ i‖).mp hreal k
        (Finset.mem_univ k)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hk0)
  exact hne γ₂ (funext hall)

/-- **Tang–Fan–Matsufuji ZCZ bound** (indexed family form): for any ZCZ family
`C : ι → Fin N → ℂ` (`[NeZero N]`) of non-zero sequences with width parameter `Z`,
`Fintype.card ι * (Z + 1) ≤ N`. -/
theorem IsZCZFamily.card_mul_succ_le {N : ℕ} [NeZero N] {ι : Type*} [Fintype ι]
    {C : ι → Fin N → ℂ} {Z : ℕ} (hC : IsZCZFamily C Z) (hne : ∀ γ : ι, C γ ≠ 0) :
    Fintype.card ι * (Z + 1) ≤ N := by
  let V : ι × Fin (Z + 1) → Fin N → ℂ :=
    fun p k ↦ C p.1 (PaperLib.Fin.cyclicShift k (p.2.val : ℤ))
  have hv_ne : ∀ p : ι × Fin (Z + 1), ∃ k : Fin N, V p k ≠ 0 := fun p ↦ by
    have hp : ∃ j : Fin N, C p.1 j ≠ 0 := Function.ne_iff.mp (hne p.1)
    obtain ⟨j, hj⟩ := hp
    refine ⟨PaperLib.Fin.cyclicShift j (-(p.2.val : ℤ)), ?_⟩
    dsimp only [V]
    rw [← PaperLib.Fin.cyclicShift_add, neg_add_cancel, PaperLib.Fin.cyclicShift_zero]
    exact hj
  have hv_ortho : ∀ p₁ p₂ : ι × Fin (Z + 1), p₁ ≠ p₂ →
      ∑ k : Fin N, V p₁ k * star (V p₂ k) = 0 := fun p₁ p₂ hp ↦ by
    have hcorr : (∑ k : Fin N, V p₁ k * star (V p₂ k)) =
        periodicCrossCorr (C p₁.1) (C p₂.1) ((p₂.2.val : ℤ) - (p₁.2.val : ℤ)) := by
      dsimp only [V]
      rw [periodicCrossCorr_apply]
      refine Fintype.sum_equiv (PaperLib.Fin.cyclicShiftEquiv (p₁.2.val : ℤ)) _ _ fun k ↦ ?_
      rw [PaperLib.Fin.cyclicShiftEquiv_apply, ← PaperLib.Fin.cyclicShift_add]
      have hadd : (p₁.2.val : ℤ) + ((p₂.2.val : ℤ) - (p₁.2.val : ℤ)) = (p₂.2.val : ℤ) := by
        ring
      rw [hadd]
    rw [hcorr]
    have habs : |(p₂.2.val : ℤ) - (p₁.2.val : ℤ)| ≤ (Z : ℤ) := by
      rw [abs_le]
      have h1 := p₁.2.isLt
      have h2 := p₂.2.isLt
      omega
    by_cases hγ : p₁.1 = p₂.1
    · rcases p₁ with ⟨γ₁, s₁⟩
      rcases p₂ with ⟨γ₂, s₂⟩
      dsimp only at hγ hp habs ⊢
      subst hγ
      have hs : s₁ ≠ s₂ := fun hs ↦ hp (Prod.ext rfl hs)
      have hge1 : 1 ≤ |(s₂.val : ℤ) - (s₁.val : ℤ)| := by
        have hne_val : s₁.val ≠ s₂.val := Fin.val_ne_of_ne hs
        rcases le_or_gt (s₁.val : ℤ) (s₂.val : ℤ) with hle | hgt
        · rw [abs_of_nonneg (by omega)]
          omega
        · rw [abs_of_neg (by omega)]
          omega
      exact hC.1 γ₁ ((s₂.val : ℤ) - (s₁.val : ℤ)) hge1 habs
    · exact hC.2 p₁.1 p₂.1 hγ ((p₂.2.val : ℤ) - (p₁.2.val : ℤ)) habs
  have hle := card_le_of_orthogonal_nonzero_rows V hv_ne hv_ortho
  simpa [Fintype.card_prod, Fintype.card_fin] using hle

/-- **Tang–Fan–Matsufuji ZCZ bound** (`Fin M` form): every `(M, N, Z)`-ZCZ family
`C : Fin M → Fin N → ℂ` (`[NeZero N]`) of non-zero sequences satisfies `M * (Z + 1) ≤ N`. -/
theorem IsZCZFamily.mul_succ_le {M N Z : ℕ} [NeZero N] {C : Fin M → Fin N → ℂ}
    (hC : IsZCZFamily C Z) (hne : ∀ i : Fin M, C i ≠ 0) :
    M * (Z + 1) ≤ N := by
  simpa using hC.card_mul_succ_le hne

/-- Real-ratio corollary of the Tang–Fan–Matsufuji ZCZ bound: for `0 < M`, every `(M, N, Z)`-ZCZ
family of non-zero sequences satisfies `(Z : ℝ) ≤ (N : ℝ) / (M : ℝ)`. -/
theorem IsZCZFamily.le_div {M N Z : ℕ} [NeZero N] {C : Fin M → Fin N → ℂ}
    (hC : IsZCZFamily C Z) (hM : 0 < M) (hne : ∀ i : Fin M, C i ≠ 0) :
    (Z : ℝ) ≤ (N : ℝ) / (M : ℝ) := by
  rw [le_div_iff₀ (Nat.cast_pos.mpr hM)]
  have hnat : Z * M ≤ N := by
    have h := hC.mul_succ_le hne
    nlinarith
  exact_mod_cast hnat

end ZCZFamilies

/-! ### Tang–Fan–Matsufuji Binary ZCZ Conjecture and Benchmark Witnesses -/

section BinaryConjectureAndWitnesses

/-- The **Tang–Fan–Matsufuji binary ZCZ bound conjecture** (Tang, Fan, and Matsufuji,
*Electronics Letters* 36(6), 551–552, 2000): every binary (`2`-ary phase) `(M, N, Z)`-ZCZ sequence
family `C : Fin M → Fin N → ℂ` (`[NeZero N]`) of set size `2 ≤ M` satisfies `2 * M * Z ≤ N`
(equivalently, `Z ≤ N / (2 * M)`). -/
def TangFanMatsufujiBinaryZCZConjecture : Prop :=
  ∀ (M N Z : ℕ) [NeZero N] (C : Fin M → Fin N → ℂ),
    2 ≤ M → (∀ i : Fin M, IsQarySequence 2 N (C i)) → IsZCZFamily C Z →
      2 * M * Z ≤ N

/-- Logical characterization of `TangFanMatsufujiBinaryZCZConjecture`. -/
@[grind =]
theorem tangFanMatsufujiBinaryZCZConjecture_iff :
    TangFanMatsufujiBinaryZCZConjecture ↔
      ∀ (M N Z : ℕ) [NeZero N] (C : Fin M → Fin N → ℂ),
        2 ≤ M → (∀ i : Fin M, IsQarySequence 2 N (C i)) → IsZCZFamily C Z →
          2 * M * Z ≤ N := by
  rfl

/-- Definitional unfolding equation for `TangFanMatsufujiBinaryZCZConjecture`. -/
theorem tangFanMatsufujiBinaryZCZConjecture_def :
    TangFanMatsufujiBinaryZCZConjecture =
      ∀ (M N Z : ℕ) [NeZero N] (C : Fin M → Fin N → ℂ),
        2 ≤ M → (∀ i : Fin M, IsQarySequence 2 N (C i)) → IsZCZFamily C Z →
          2 * M * Z ≤ N := by
  exact propext tangFanMatsufujiBinaryZCZConjecture_iff

/-- Conditional real-division form of `TangFanMatsufujiBinaryZCZConjecture`: assuming the
conjecture, every binary `(M, N, Z)`-ZCZ family with `2 ≤ M` satisfies
`(Z : ℝ) ≤ (N : ℝ) / (2 * (M : ℝ))`. -/
theorem zcz_le_div_two_mul_of_tangFanMatsufuji
    (hTFM : TangFanMatsufujiBinaryZCZConjecture)
    {M N Z : ℕ} [NeZero N] {C : Fin M → Fin N → ℂ}
    (hM : 2 ≤ M) (hbin : ∀ i : Fin M, IsQarySequence 2 N (C i)) (hZCZ : IsZCZFamily C Z) :
    (Z : ℝ) ≤ (N : ℝ) / (2 * (M : ℝ)) := by
  have hpos : (0 : ℝ) < 2 * (M : ℝ) := by positivity
  rw [le_div_iff₀ hpos]
  have hnat := hTFM M N Z C hM hbin hZCZ
  have hmul : Z * (2 * M) ≤ N := by nlinarith
  exact_mod_cast hmul

/-- Unconditional `Z = 0` base case of the binary ZCZ inequality `2 * M * Z ≤ N`. -/
theorem two_mul_zcz_zero_le (M N : ℕ) : 2 * M * 0 ≤ N := by
  simp

/-- Sharpness of the `2 ≤ M` hypothesis in `TangFanMatsufujiBinaryZCZConjecture`: the single
length-`4` binary Barker sequence `![golayPairFourA]` (`(1, 1, 1, -1)`) forms a `(1, 4, 3)`-ZCZ
sequence family. -/
theorem isZCZFamily_singleton_golayPairFourA :
    IsZCZFamily (![golayPairFourA] : Fin 1 → Fin 4 → ℂ) 3 := by
  rw [isZCZFamily_iff_nonneg]
  refine ⟨fun γ τ h1 h3 ↦ ?_, fun γ₁ γ₂ hne _ _ ↦ absurd (Subsingleton.elim γ₁ γ₂) hne⟩
  fin_cases γ
  change periodicAutoCorr golayPairFourA (τ : ℤ) = 0
  interval_cases τ
  · rw [periodicAutoCorr_apply,
      periodicCrossCorr_eq_aperiodicCrossCorr_add _ _ (by decide) (by decide),
      aperiodicCrossCorr_of_nonneg _ _ (by decide) (by decide),
      aperiodicCrossCorr_of_neg _ _ (by decide) (by decide)]
    simp [Fin.sum_univ_three]
  · rw [periodicAutoCorr_apply,
      periodicCrossCorr_eq_aperiodicCrossCorr_add _ _ (by decide) (by decide),
      aperiodicCrossCorr_of_nonneg _ _ (by decide) (by decide),
      aperiodicCrossCorr_of_neg _ _ (by decide) (by decide)]
    simp [Fin.sum_univ_two]
  · rw [periodicAutoCorr_apply,
      periodicCrossCorr_eq_aperiodicCrossCorr_add _ _ (by decide) (by decide),
      aperiodicCrossCorr_of_nonneg _ _ (by decide) (by decide),
      aperiodicCrossCorr_of_neg _ _ (by decide) (by decide)]
    simp [Fin.sum_univ_three]

/-- At `M = 1, N = 4, Z = 3`, the binary `(1, 4, 3)`-ZCZ family `![golayPairFourA]` violates
`2 * M * Z ≤ N` (`6 > 4`), showing `2 ≤ M` is necessary in `TangFanMatsufujiBinaryZCZConjecture`.
-/
theorem not_two_mul_one_zcz_le_four_singleton :
    ∃ (N Z : ℕ) (_ : NeZero N) (C : Fin 1 → Fin N → ℂ),
      (∀ i : Fin 1, IsQarySequence 2 N (C i)) ∧ IsZCZFamily C Z ∧ ¬ (2 * 1 * Z ≤ N) := by
  refine ⟨4, 3, inferInstance, ![golayPairFourA], ?_, isZCZFamily_singleton_golayPairFourA,
    by omega⟩
  intro i
  fin_cases i
  exact isQarySequence_golayPairFourA

/-- Concrete binary length-`4` Golay-ZCZ pair `![(1, 1, 1, -1), (1, -1, 1, 1)]` attaining equality
`2 * M * Z = N` (`2 * 2 * 1 = 4`). -/
def golayZCZPairFour : Fin 2 → Fin 4 → ℂ :=
  ![![1, 1, 1, -1], ![1, -1, 1, 1]]

/-- Definitional unfolding equation for `golayZCZPairFour`. -/
theorem golayZCZPairFour_def :
    golayZCZPairFour = ![![1, 1, 1, -1], ![1, -1, 1, 1]] := by
  rfl

/-- Pointwise evaluation formula for `golayZCZPairFour`. -/
@[grind =]
theorem golayZCZPairFour_apply (i : Fin 2) (j : Fin 4) :
    golayZCZPairFour i j = ![![1, 1, 1, -1], ![1, -1, 1, 1]] i j := by
  rfl

/-- `golayZCZPairFour` is a `(2, 4, 1)`-Golay-ZCZ sequence family of binary sequences. -/
theorem isGolayZCZFamily_golayZCZPairFour :
    IsGolayZCZFamily golayZCZPairFour 1 := by
  rw [isGolayZCZFamily_iff_pos_nonneg]
  refine ⟨fun τ h0 h4 ↦ ?_, fun γ τ h1 hZ ↦ ?_, fun γ₁ γ₂ hne τ hZ ↦ ?_⟩
  · interval_cases τ
    · rw [Fin.sum_univ_two]
      change aperiodicAutoCorr ![1, 1, 1, -1] 1 + aperiodicAutoCorr ![1, -1, 1, 1] 1 = 0
      rw [aperiodicAutoCorr_apply, aperiodicAutoCorr_apply,
        aperiodicCrossCorr_of_nonneg _ _ (by decide) (by decide),
        aperiodicCrossCorr_of_nonneg _ _ (by decide) (by decide)]
      simp [Fin.sum_univ_three]
    · rw [Fin.sum_univ_two]
      change aperiodicAutoCorr ![1, 1, 1, -1] 2 + aperiodicAutoCorr ![1, -1, 1, 1] 2 = 0
      rw [aperiodicAutoCorr_apply, aperiodicAutoCorr_apply,
        aperiodicCrossCorr_of_nonneg _ _ (by decide) (by decide),
        aperiodicCrossCorr_of_nonneg _ _ (by decide) (by decide)]
      simp [Fin.sum_univ_two]
    · rw [Fin.sum_univ_two]
      change aperiodicAutoCorr ![1, 1, 1, -1] 3 + aperiodicAutoCorr ![1, -1, 1, 1] 3 = 0
      rw [aperiodicAutoCorr_apply, aperiodicAutoCorr_apply,
        aperiodicCrossCorr_of_nonneg _ _ (by decide) (by decide),
        aperiodicCrossCorr_of_nonneg _ _ (by decide) (by decide)]
      simp
  · have hτ : τ = 1 := by omega
    subst hτ
    fin_cases γ
    · change periodicAutoCorr ![1, 1, 1, -1] 1 = 0
      rw [periodicAutoCorr_apply,
        periodicCrossCorr_eq_aperiodicCrossCorr_add _ _ (by decide) (by decide),
        aperiodicCrossCorr_of_nonneg _ _ (by decide) (by decide),
        aperiodicCrossCorr_of_neg _ _ (by decide) (by decide)]
      simp [Fin.sum_univ_three]
    · change periodicAutoCorr ![1, -1, 1, 1] 1 = 0
      rw [periodicAutoCorr_apply,
        periodicCrossCorr_eq_aperiodicCrossCorr_add _ _ (by decide) (by decide),
        aperiodicCrossCorr_of_nonneg _ _ (by decide) (by decide),
        aperiodicCrossCorr_of_neg _ _ (by decide) (by decide)]
      simp [Fin.sum_univ_three]
  · fin_cases γ₁ <;> fin_cases γ₂
    · exact absurd rfl hne
    · change periodicCrossCorr ![1, 1, 1, -1] ![1, -1, 1, 1] (τ : ℤ) = 0
      interval_cases τ
      · simp [periodicCrossCorr_apply, Fin.sum_univ_four]
      · rw [periodicCrossCorr_eq_aperiodicCrossCorr_add _ _ (by decide) (by decide),
          aperiodicCrossCorr_of_nonneg _ _ (by decide) (by decide),
          aperiodicCrossCorr_of_neg _ _ (by decide) (by decide)]
        simp [Fin.sum_univ_three]
    · change periodicCrossCorr ![1, -1, 1, 1] ![1, 1, 1, -1] (τ : ℤ) = 0
      interval_cases τ
      · simp [periodicCrossCorr_apply, Fin.sum_univ_four]
      · rw [periodicCrossCorr_eq_aperiodicCrossCorr_add _ _ (by decide) (by decide),
          aperiodicCrossCorr_of_nonneg _ _ (by decide) (by decide),
          aperiodicCrossCorr_of_neg _ _ (by decide) (by decide)]
        simp [Fin.sum_univ_three]
    · exact absurd rfl hne

end BinaryConjectureAndWitnesses

end PaperLib.InformationTheory.GolayComplementary
