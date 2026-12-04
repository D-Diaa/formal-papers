module

public import PaperLib.InformationTheory.Cryptography.LinearHashSmoothing.DualDistance

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Quotient.Card
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Linear-Code Smoothing and Pathegama–Barg Random Linear Code Smoothing Theorem

This module defines linear-code smoothing `PaperLib.InformationTheory.codeSmoothPMF` and the
$(p, \varepsilon_s)$-smoothing predicate `PaperLib.InformationTheory.IsLinearCodeSmoothing`,
bridges `codeSmoothPMF` to `PaperLib.InformationTheory.linearHashPMF` when the generator matrix
has linearly independent rows, proves the Pathegama–Barg random linear code smoothing expectation
bounds (`\label{thm:lhs-smoothing-expectation}`) in both unconditional and coordinate-slice
conditional forms, derives Markov tail and existence bounds for good generator matrices, and
provides concrete sharpness results over `ZMod 2`.

## Main declarations

* `PaperLib.InformationTheory.codeSmoothPMF`, `PaperLib.InformationTheory.codeSmoothPMF_def`,
  `PaperLib.InformationTheory.codeSmoothPMF_apply`,
  `PaperLib.InformationTheory.codeSmoothPMF_generatedBy_eq_linearHashPMF`: linear-code smoothing
  distribution $\mathcal{S}(p_X, C)$ and its equivalence with `linearHashPMF` for full-row-rank
  generator matrices.
* `PaperLib.InformationTheory.IsLinearCodeSmoothing`,
  `PaperLib.InformationTheory.isLinearCodeSmoothing_def`,
  `PaperLib.InformationTheory.isLinearCodeSmoothing_iff`: predicate asserting
  $\mathbb{V}_p(\mathcal{S}(p_X, C), U_{F^n}) \le \varepsilon_s$.
* `PaperLib.InformationTheory.avg_pVarDist_pow_linearHashPMF_le`,
  `PaperLib.InformationTheory.avg_pVarDist_linearHashPMF_le`: Pathegama–Barg random linear code
  smoothing $p$-th moment and first-moment expectation bounds over uniform generator matrices
  `G : Matrix (Fin m) (Fin n) F`.
* `PaperLib.InformationTheory.avg_pVarDist_pow_linearHashPMF_condSlicePMF_le`,
  `PaperLib.InformationTheory.avg_pVarDist_linearHashPMF_condSlicePMF_le`: conditional
  coordinate-slice smoothing expectation bounds given `X_R = z`.
* `PaperLib.InformationTheory.prob_lt_of_avg_le`,
  `PaperLib.InformationTheory.exists_linearHashPMF_pVarDist_le`: Markov tail and good-fraction
  bounds and existence of a smoothing generator matrix.
* `PaperLib.InformationTheory.forall_fin_two_zmod_two_pure_zero_pVarDist`: concrete sharpness
  result (`m = 0` on `PMF.pure 0`) over `ZMod 2`.
-/

public section

open scoped BigOperators ENNReal Matrix

namespace PaperLib.InformationTheory

section CodeSmoothing

/-- The linear-code smoothing distribution on `Fin n → F`, defined as the law of `X + C` where
`X ~ pX` and `C ~ Unif(code)` are independent. -/
noncomputable def codeSmoothPMF {F : Type*} [Ring F] [Fintype F] {n : ℕ}
    (pX : PMF (Fin n → F)) (C : Submodule F (Fin n → F)) : PMF (Fin n → F) :=
  let _inst : Fintype C := Fintype.ofFinite C
  pX.bind fun x ↦ (PMF.uniformFintype C).map fun c ↦ x + c.1

/-- Definitional unfolding of `codeSmoothPMF`. -/
theorem codeSmoothPMF_def {F : Type*} [Ring F] [Fintype F] {n : ℕ}
    (pX : PMF (Fin n → F)) (C : Submodule F (Fin n → F)) :
    codeSmoothPMF pX C =
      let _inst : Fintype C := Fintype.ofFinite C
      pX.bind fun x ↦ (PMF.uniformFintype C).map fun c ↦ x + c.1 := by
  rfl

/-- Pointwise evaluation of `codeSmoothPMF pX C` at `xTilde : Fin n → F`:
$\mathcal{S}(p_X, C)(\tilde{x}) = |C|^{-1} \sum_{c \in C} p_X(\tilde{x} - c)$. -/
@[simp, grind =]
theorem codeSmoothPMF_apply {F : Type*} [Ring F] [Fintype F] {n : ℕ}
    (pX : PMF (Fin n → F)) (C : Submodule F (Fin n → F)) (xTilde : Fin n → F) :
    codeSmoothPMF pX C xTilde =
      (Nat.card C : ℝ≥0∞)⁻¹ * ∑' c : C, pX (xTilde - c.1) := by
  classical
  let _inst : Fintype C := Fintype.ofFinite C
  rw [codeSmoothPMF_def, PMF.bind_apply, tsum_fintype]
  have hinner : ∀ x : Fin n → F,
      ((PMF.uniformFintype C).map (fun c : C ↦ x + c.1)) xTilde =
        ∑ c : C, if xTilde = x + c.1 then (Nat.card C : ℝ≥0∞)⁻¹ else 0 := fun x ↦ by
    rw [PMF.map_apply, tsum_fintype]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    simp [PMF.uniformFintype_apply, Nat.card_eq_fintype_card]
  simp_rw [hinner]
  have hmul : ∀ x : Fin n → F,
      (pX x * ∑ c : C, if xTilde = x + c.1 then (Nat.card C : ℝ≥0∞)⁻¹ else 0) =
        ∑ c : C, pX x * if xTilde = x + c.1 then (Nat.card C : ℝ≥0∞)⁻¹ else 0 := fun x ↦
    Finset.mul_sum _ _ _
  simp_rw [hmul]
  rw [Finset.sum_comm, tsum_fintype, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hsingle :
      (∑ x : Fin n → F,
        pX x * if xTilde = x + c.1 then (Nat.card C : ℝ≥0∞)⁻¹ else 0) =
        pX (xTilde - c.1) * (Nat.card C : ℝ≥0∞)⁻¹ := by
    rw [Finset.sum_eq_single (xTilde - c.1)]
    · rw [ite_eq_left (sub_add_cancel xTilde c.1).symm]
    · intro x _ hx
      have hne : xTilde ≠ x + c.1 := fun h ↦ hx (eq_sub_iff_add_eq.mpr h.symm)
      rw [ite_eq_right hne, mul_zero]
    · intro h
      exact False.elim (h (Finset.mem_univ _))
  rw [hsingle, mul_comm]

/-- When `G : Matrix (Fin m) (Fin n) F` has linearly independent rows over a finite field `F`,
smoothing `pX` by the row code `G.generatedBy` coincides with `linearHashPMF pX G`. -/
theorem codeSmoothPMF_generatedBy_eq_linearHashPMF {F : Type*} [Field F] [Fintype F]
    {m n : ℕ} (pX : PMF (Fin n → F)) (G : Matrix (Fin m) (Fin n) F)
    (hli : LinearIndependent F G.row) :
    codeSmoothPMF pX G.generatedBy = linearHashPMF pX G := by
  ext xTilde
  rw [codeSmoothPMF_apply, linearHashPMF_apply]
  let e : (Fin m → F) ≃ₗ[F] G.generatedBy := G.isGeneratorMatrix_generatedBy.encodingEquiv hli
  have hcard : Nat.card G.generatedBy = Fintype.card F ^ m := by
    rw [← Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin]
  have hsum : (∑' c : G.generatedBy, pX (xTilde - c.1)) =
      ∑ k : Fin m → F, pX (xTilde - k ᵥ* G) := by
    rw [← e.toEquiv.tsum_eq, tsum_fintype]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp [e]
    rw [TauCeti.LinearCode.IsGeneratorMatrix.coe_encodingEquiv_apply]
  rw [hcard, hsum]

/-- A linear code `C ≤ F^n` `(p, εs)`-smoothens `pX` when the `p`-variational distance between
`codeSmoothPMF pX C` and the uniform distribution on `Fin n → F` is at most `εs`. -/
def IsLinearCodeSmoothing {F : Type*} [Ring F] [Fintype F] {n : ℕ}
    (C : Submodule F (Fin n → F)) (p εs : ℝ) (pX : PMF (Fin n → F)) : Prop :=
  pVarDist p (codeSmoothPMF pX C) (PMF.uniformFintype (Fin n → F)) ≤ εs

/-- Definitional unfolding of `IsLinearCodeSmoothing`. -/
theorem isLinearCodeSmoothing_def {F : Type*} [Ring F] [Fintype F] {n : ℕ}
    (C : Submodule F (Fin n → F)) (p εs : ℝ) (pX : PMF (Fin n → F)) :
    IsLinearCodeSmoothing C p εs pX =
      (pVarDist p (codeSmoothPMF pX C) (PMF.uniformFintype (Fin n → F)) ≤ εs) := by
  rfl

/-- Characterization of `IsLinearCodeSmoothing`. -/
@[simp, grind =]
theorem isLinearCodeSmoothing_iff {F : Type*} [Ring F] [Fintype F] {n : ℕ}
    (C : Submodule F (Fin n → F)) (p εs : ℝ) (pX : PMF (Fin n → F)) :
    IsLinearCodeSmoothing C p εs pX ↔
      pVarDist p (codeSmoothPMF pX C) (PMF.uniformFintype (Fin n → F)) ≤ εs := by
  rfl

end CodeSmoothing

section RandomLinearCodeSmoothing

private lemma abs_sub_one_pow_le {u : ℝ} (hu : 0 ≤ u) {p : ℕ} (hp : 2 ≤ p) :
    |u - 1| ^ p ≤ 2 ^ (p - 1) * (u ^ p - 1 - p * (u - 1)) := by
  have hbase : |u - 1| ^ p ≤ u ^ p - 1 - p * (u - 1) := by
    rcases le_or_gt 1 u with hu1 | hu1
    · set t : ℝ := u - 1
      have ht0 : 0 ≤ t := sub_nonneg.mpr hu1
      have hut : u = t + 1 := by ring
      rw [abs_of_nonneg ht0, hut]
      have hsplit : ∑ k ∈ Finset.range (p + 1), t ^ k * 1 ^ (p - k) * (p.choose k : ℝ) =
          (1 + p * t) + ∑ k ∈ Finset.Ico 2 (p + 1), (p.choose k : ℝ) * t ^ k := by
        rw [← Finset.sum_range_add_sum_Ico
            (fun k ↦ t ^ k * 1 ^ (p - k) * (p.choose k : ℝ)) (by omega : 2 ≤ p + 1),
          Finset.sum_range_succ, Finset.sum_range_one]
        simp only [pow_zero, mul_one, Nat.choose_zero_right, Nat.cast_one,
          pow_one, Nat.choose_one_right, one_pow]
        rw [mul_comm t (p : ℝ)]
        congr 1
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        ring
      have hdiff : (t + 1) ^ p - 1 - p * t =
          ∑ k ∈ Finset.Ico 2 (p + 1), (p.choose k : ℝ) * t ^ k := by
        rw [add_pow t 1 p, hsplit]
        ring
      rw [hdiff]
      have hterm_nn : ∀ k ∈ Finset.Ico 2 (p + 1), 0 ≤ (p.choose k : ℝ) * t ^ k := fun k _ ↦
        mul_nonneg (Nat.cast_nonneg _) (pow_nonneg ht0 k)
      rcases le_or_gt t 1 with ht1 | ht1
      · calc
          t ^ p ≤ t ^ 2 := pow_le_pow_of_le_one ht0 ht1 hp
          _ = 1 * t ^ 2 := (one_mul _).symm
          _ ≤ (p.choose 2 : ℝ) * t ^ 2 := by
                refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg ht0 2)
                exact_mod_cast Nat.choose_pos hp
          _ ≤ ∑ k ∈ Finset.Ico 2 (p + 1), (p.choose k : ℝ) * t ^ k :=
                Finset.single_le_sum hterm_nn (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩)
      · calc
          t ^ p = (p.choose p : ℝ) * t ^ p := by simp
          _ ≤ ∑ k ∈ Finset.Ico 2 (p + 1), (p.choose k : ℝ) * t ^ k :=
                Finset.single_le_sum hterm_nn (Finset.mem_Ico.mpr ⟨hp, Nat.lt_succ_self p⟩)
    · set t : ℝ := 1 - u
      have ht0 : 0 ≤ t := sub_nonneg.mpr hu1.le
      have ht1 : t ≤ 1 := by linarith
      have habs : |u - 1| = t := by
        rw [abs_of_neg (sub_neg.mpr hu1)]
        ring
      have hgeom_inner : (u - 1) * ∑ k ∈ Finset.Ico 1 p, ∑ j ∈ Finset.range k, u ^ j =
          (∑ k ∈ Finset.Ico 1 p, u ^ k) - ((p - 1 : ℕ) : ℝ) := by
        rw [Finset.mul_sum]
        have hterm : ∀ k ∈ Finset.Ico 1 p,
            (u - 1) * ∑ j ∈ Finset.range k, u ^ j = u ^ k - 1 := fun k _ ↦ by
          rw [mul_comm, geom_sum_mul]
        rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_const,
          Nat.card_Ico, nsmul_eq_mul, mul_one]
      have hrange : ∑ k ∈ Finset.range p, u ^ k = 1 + ∑ k ∈ Finset.Ico 1 p, u ^ k := by
        rw [← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < p), pow_zero]
      have hgeom_outer : (u - 1) ^ 2 * ∑ k ∈ Finset.Ico 1 p, ∑ j ∈ Finset.range k, u ^ j =
          u ^ p - 1 - p * (u - 1) := by
        calc
          (u - 1) ^ 2 * ∑ k ∈ Finset.Ico 1 p, ∑ j ∈ Finset.range k, u ^ j
              = (u - 1) * ((u - 1) * ∑ k ∈ Finset.Ico 1 p, ∑ j ∈ Finset.range k, u ^ j) := by
                  ring
          _ = (u - 1) * ((∑ k ∈ Finset.Ico 1 p, u ^ k) - ((p - 1 : ℕ) : ℝ)) := by
                  rw [hgeom_inner]
          _ = (∑ k ∈ Finset.Ico 1 p, u ^ k) * (u - 1) - ((p - 1 : ℕ) : ℝ) * (u - 1) := by
                  ring
          _ = ((∑ k ∈ Finset.range p, u ^ k) - 1) * (u - 1) -
                ((p - 1 : ℕ) : ℝ) * (u - 1) := by
                  rw [hrange, add_sub_cancel_left]
          _ = (u ^ p - 1) - (u - 1) - ((p - 1 : ℕ) : ℝ) * (u - 1) := by
                  rw [sub_mul, one_mul, geom_sum_mul]
          _ = u ^ p - 1 - (1 + ((p - 1 : ℕ) : ℝ)) * (u - 1) := by ring
          _ = u ^ p - 1 - p * (u - 1) := by
                  rw [← Nat.cast_one, ← Nat.cast_add, Nat.add_sub_of_le (by omega : 1 ≤ p)]
      have hdouble_ge : 1 ≤ ∑ k ∈ Finset.Ico 1 p, ∑ j ∈ Finset.range k, u ^ j := by
        have hmem : 1 ∈ Finset.Ico 1 p := Finset.mem_Ico.mpr ⟨le_rfl, hp⟩
        have hnn : ∀ k ∈ Finset.Ico 1 p, 0 ≤ ∑ j ∈ Finset.range k, u ^ j := fun k _ ↦
          Finset.sum_nonneg fun j _ ↦ pow_nonneg hu j
        simpa using Finset.single_le_sum hnn hmem
      have hsq_eq : (u - 1) ^ 2 = t ^ 2 := by
        dsimp [t]
        ring
      rw [habs, ← hgeom_outer, hsq_eq]
      calc
        t ^ p ≤ t ^ 2 := pow_le_pow_of_le_one ht0 ht1 hp
        _ = t ^ 2 * 1 := (mul_one _).symm
        _ ≤ t ^ 2 * ∑ k ∈ Finset.Ico 1 p, ∑ j ∈ Finset.range k, u ^ j :=
              mul_le_mul_of_nonneg_left hdouble_ge (pow_nonneg ht0 2)
  have hrhs_nn : 0 ≤ u ^ p - 1 - p * (u - 1) := (pow_nonneg (abs_nonneg _) p).trans hbase
  have hpow2 : (1 : ℝ) ≤ 2 ^ (p - 1) := one_le_pow₀ one_le_two
  calc
    |u - 1| ^ p ≤ 1 * (u ^ p - 1 - p * (u - 1)) := by simpa using hbase
    _ ≤ 2 ^ (p - 1) * (u ^ p - 1 - p * (u - 1)) := mul_le_mul_of_nonneg_right hpow2 hrhs_nn

private lemma pVarDist_pow_le_of_sum_pow {X : Type*} [Fintype X] [Nonempty X]
    {p : ℕ} (hp : 2 ≤ p) (p₁ : PMF X) :
    pVarDist p p₁ (PMF.uniformFintype X) ^ p ≤
      2 ^ (p - 1) *
        ((Fintype.card X : ℝ) ^ (p - 1) * (∑ x : X, (p₁ x).toReal ^ p) - 1) := by
  set N : ℝ := (Fintype.card X : ℝ)
  have hN_pos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hN_ne : N ≠ 0 := hN_pos.ne'
  rw [pVarDist_pow_nat_eq (by omega : 1 ≤ p) p₁ (PMF.uniformFintype X)]
  have hterm : ∀ x : X,
      |(p₁ x).toReal - (PMF.uniformFintype X x).toReal| ^ p ≤
        2 ^ (p - 1) * N⁻¹ ^ p *
          ((N * (p₁ x).toReal) ^ p - 1 - p * (N * (p₁ x).toReal - 1)) := fun x ↦ by
    rw [PMF.uniformFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
    have habs_eq : |(p₁ x).toReal - N⁻¹| = N⁻¹ * |N * (p₁ x).toReal - 1| := by
      calc
        |(p₁ x).toReal - N⁻¹| = |N⁻¹ * (N * (p₁ x).toReal - 1)| := by
          congr 1
          field_simp [hN_ne]
        _ = |N⁻¹| * |N * (p₁ x).toReal - 1| := abs_mul _ _
        _ = N⁻¹ * |N * (p₁ x).toReal - 1| := by rw [abs_of_pos (inv_pos.mpr hN_pos)]
    rw [habs_eq, mul_pow]
    have hineq := abs_sub_one_pow_le
      (mul_nonneg hN_pos.le (ENNReal.toReal_nonneg (a := p₁ x))) hp
    calc
      N⁻¹ ^ p * |N * (p₁ x).toReal - 1| ^ p
          ≤ N⁻¹ ^ p * (2 ^ (p - 1) *
              ((N * (p₁ x).toReal) ^ p - 1 - p * (N * (p₁ x).toReal - 1))) :=
            mul_le_mul_of_nonneg_left hineq (pow_nonneg (inv_nonneg.mpr hN_pos.le) p)
      _ = 2 ^ (p - 1) * N⁻¹ ^ p *
            ((N * (p₁ x).toReal) ^ p - 1 - p * (N * (p₁ x).toReal - 1)) := by ring
  have hsum_le :
      (∑ x : X, |(p₁ x).toReal - (PMF.uniformFintype X x).toReal| ^ p) ≤
        2 ^ (p - 1) * N⁻¹ ^ p * (N ^ p * (∑ x : X, (p₁ x).toReal ^ p) - N) := by
    have hsum_eq :
        (∑ x : X, ((N * (p₁ x).toReal) ^ p - 1 - p * (N * (p₁ x).toReal - 1))) =
          N ^ p * (∑ x : X, (p₁ x).toReal ^ p) - N := by
      simp_rw [mul_pow, mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, mul_one]
      rw [PMF.sum_toReal_eq_one p₁]
      dsimp [N]
      ring
    calc
      ∑ x : X, |(p₁ x).toReal - (PMF.uniformFintype X x).toReal| ^ p
          ≤ ∑ x : X, 2 ^ (p - 1) * N⁻¹ ^ p *
              ((N * (p₁ x).toReal) ^ p - 1 - p * (N * (p₁ x).toReal - 1)) :=
            Finset.sum_le_sum fun x _ ↦ hterm x
      _ = 2 ^ (p - 1) * N⁻¹ ^ p *
            ∑ x : X, ((N * (p₁ x).toReal) ^ p - 1 - p * (N * (p₁ x).toReal - 1)) :=
            (Finset.mul_sum _ _ _).symm
      _ = 2 ^ (p - 1) * N⁻¹ ^ p * (N ^ p * (∑ x : X, (p₁ x).toReal ^ p) - N) := by
            rw [hsum_eq]
  have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel (by omega : 1 ≤ p)
  have hN_pow_cancel : N ^ (p - 1) * N⁻¹ ^ p = N⁻¹ := by
    calc
      N ^ (p - 1) * N⁻¹ ^ p = N ^ (p - 1) * (N⁻¹ ^ (p - 1) * N⁻¹) := by
        conv_lhs => rhs; rw [← hp1, pow_succ]
      _ = (N * N⁻¹) ^ (p - 1) * N⁻¹ := by rw [← mul_assoc, ← mul_pow]
      _ = N⁻¹ := by rw [mul_inv_cancel₀ hN_ne, one_pow, one_mul]
  have hN_pow_pred : N⁻¹ * N ^ p = N ^ (p - 1) := by
    conv_lhs => rw [← hp1, pow_succ' N (p - 1)]
    rw [← mul_assoc, inv_mul_cancel₀ hN_ne, one_mul]
  calc
    N ^ (p - 1) * ∑ x : X, |(p₁ x).toReal - (PMF.uniformFintype X x).toReal| ^ p
        ≤ N ^ (p - 1) * (2 ^ (p - 1) * N⁻¹ ^ p * (N ^ p * (∑ x : X, (p₁ x).toReal ^ p) - N)) :=
          mul_le_mul_of_nonneg_left hsum_le (pow_nonneg hN_pos.le _)
    _ = 2 ^ (p - 1) * ((N ^ (p - 1) * N⁻¹ ^ p) * (N ^ p * (∑ x : X, (p₁ x).toReal ^ p) - N)) := by
          ring
    _ = 2 ^ (p - 1) * (N⁻¹ * (N ^ p * (∑ x : X, (p₁ x).toReal ^ p) - N)) := by
          rw [hN_pow_cancel]
    _ = 2 ^ (p - 1) * ((N⁻¹ * N ^ p) * (∑ x : X, (p₁ x).toReal ^ p) - N⁻¹ * N) := by ring
    _ = 2 ^ (p - 1) * (N ^ (p - 1) * (∑ x : X, (p₁ x).toReal ^ p) - 1) := by
          rw [hN_pow_pred, inv_mul_cancel₀ hN_ne]

private lemma sum_linearHashPMF_pow_eq {F : Type*} [Ring F] [Fintype F]
    {m n p : ℕ} (hp : 2 ≤ p) (pX : PMF (Fin n → F)) (G : Matrix (Fin m) (Fin n) F) :
    (∑ xTilde : Fin n → F, (linearHashPMF pX G xTilde).toReal ^ p) =
      (Fintype.card F : ℝ)⁻¹ ^ ((p - 1) * m) *
        ∑ v : Fin (p - 1) → (Fin m → F), ∑ x₀ : Fin n → F,
          (pX x₀).toReal * ∏ j : Fin (p - 1), (pX (x₀ + v j ᵥ* G)).toReal := by
  set q : ℝ := (Fintype.card F : ℝ)
  have hq_ne : q ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel (by omega : 1 ≤ p)
  have hpoint : ∀ xTilde : Fin n → F,
      (linearHashPMF pX G xTilde).toReal =
        q⁻¹ ^ m * ∑ k : Fin m → F, (pX (xTilde - k ᵥ* G)).toReal := fun xTilde ↦ by
    rw [linearHashPMF_apply, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      Nat.cast_pow, inv_pow, ENNReal.toReal_sum fun _ _ ↦ pX.apply_ne_top _]
  have hexpand : ∀ xTilde : Fin n → F,
      (∑ k : Fin m → F, (pX (xTilde - k ᵥ* G)).toReal) ^ p =
        ∑ k₁ : Fin m → F, ∑ ks : Fin (p - 1) → (Fin m → F),
          (pX (xTilde - k₁ ᵥ* G)).toReal *
            ∏ j : Fin (p - 1), (pX (xTilde - ks j ᵥ* G)).toReal := fun xTilde ↦ by
    conv_lhs => rw [← hp1, pow_succ']
    rw [Finset.sum_pow', Fintype.piFinset_univ, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
    exact Finset.mul_sum _ _ _
  have hreidx :
      (∑ xTilde : Fin n → F, ∑ k₁ : Fin m → F, ∑ ks : Fin (p - 1) → (Fin m → F),
        (pX (xTilde - k₁ ᵥ* G)).toReal *
          ∏ j : Fin (p - 1), (pX (xTilde - ks j ᵥ* G)).toReal) =
      q ^ m * ∑ v : Fin (p - 1) → (Fin m → F), ∑ x₀ : Fin n → F,
        (pX x₀).toReal * ∏ j : Fin (p - 1), (pX (x₀ + v j ᵥ* G)).toReal := by
    rw [Finset.sum_comm]
    have hinner_k₁ : ∀ k₁ : Fin m → F,
        (∑ xTilde : Fin n → F, ∑ ks : Fin (p - 1) → (Fin m → F),
          (pX (xTilde - k₁ ᵥ* G)).toReal *
            ∏ j : Fin (p - 1), (pX (xTilde - ks j ᵥ* G)).toReal) =
        ∑ v : Fin (p - 1) → (Fin m → F), ∑ x₀ : Fin n → F,
          (pX x₀).toReal * ∏ j : Fin (p - 1), (pX (x₀ + v j ᵥ* G)).toReal := fun k₁ ↦ by
      rw [Finset.sum_comm]
      let eV : (Fin (p - 1) → (Fin m → F)) ≃ (Fin (p - 1) → (Fin m → F)) :=
        Equiv.piCongrRight fun _ ↦ Equiv.subLeft k₁
      refine Fintype.sum_equiv eV _ _ fun ks ↦ ?_
      refine Fintype.sum_equiv (Equiv.subRight (k₁ ᵥ* G)) _ _ fun xTilde ↦ ?_
      congr 1
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      congr 2
      simp [eV, Matrix.sub_vecMul]
    simp_rw [hinner_k₁, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pow]
    dsimp [q]
  calc
    ∑ xTilde : Fin n → F, (linearHashPMF pX G xTilde).toReal ^ p
        = ∑ xTilde : Fin n → F,
            (q⁻¹ ^ m * ∑ k : Fin m → F, (pX (xTilde - k ᵥ* G)).toReal) ^ p := by
          refine Finset.sum_congr rfl fun xTilde _ ↦ ?_
          rw [hpoint xTilde]
    _ = (q⁻¹ ^ m) ^ p *
          ∑ xTilde : Fin n → F, (∑ k : Fin m → F, (pX (xTilde - k ᵥ* G)).toReal) ^ p := by
          simp_rw [mul_pow, ← Finset.mul_sum]
    _ = (q⁻¹ ^ m) ^ p *
          (q ^ m * ∑ v : Fin (p - 1) → (Fin m → F), ∑ x₀ : Fin n → F,
            (pX x₀).toReal * ∏ j : Fin (p - 1), (pX (x₀ + v j ᵥ* G)).toReal) := by
          simp_rw [hexpand]
          rw [hreidx]
    _ = ((q⁻¹ ^ m) ^ p * q ^ m) *
          ∑ v : Fin (p - 1) → (Fin m → F), ∑ x₀ : Fin n → F,
            (pX x₀).toReal * ∏ j : Fin (p - 1), (pX (x₀ + v j ᵥ* G)).toReal := by ring
    _ = q⁻¹ ^ ((p - 1) * m) *
          ∑ v : Fin (p - 1) → (Fin m → F), ∑ x₀ : Fin n → F,
            (pX x₀).toReal * ∏ j : Fin (p - 1), (pX (x₀ + v j ᵥ* G)).toReal := by
          congr 1
          rw [← pow_mul]
          conv_lhs =>
            lhs
            rw [← hp1]
          rw [mul_add, mul_one, pow_add, mul_assoc, ← mul_pow,
            inv_mul_cancel₀ hq_ne, one_pow, mul_one, mul_comm m (p - 1)]

private lemma exists_basis_subset_span_range {F M : Type*} [Field F] [AddCommGroup M] [Module F M]
    {r : ℕ} (v : Fin r → M) :
    ∃ J : Finset (Fin r),
      J.card = Module.finrank F (Submodule.span F (Set.range v)) ∧
      LinearIndependent F (fun i : J ↦ v i.1) ∧
      Set.range v ⊆ Submodule.span F (Set.range (fun i : J ↦ v i.1)) := by
  classical
  obtain ⟨b, -, -, hspan, hli⟩ :=
    exists_linearIndepOn_extension (linearIndepOn_empty F v) (Set.empty_subset Set.univ)
  let J : Finset (Fin r) := b.toFinset
  have hbJ : (J : Set (Fin r)) = b := Set.coe_toFinset b
  have hliJ : LinearIndependent F (fun i : J ↦ v i.1) := by
    have hli' : LinearIndepOn F v (J : Set (Fin r)) := hbJ ▸ hli
    exact hli'
  have hrange_eq : Set.range (fun i : J ↦ v i.1) = v '' (J : Set (Fin r)) := by
    ext x
    simp
  have hspan_sub : Set.range v ⊆ Submodule.span F (Set.range (fun i : J ↦ v i.1)) := by
    rw [hrange_eq, hbJ, ← Set.image_univ]
    exact hspan
  have hspan_eq : Submodule.span F (Set.range (fun i : J ↦ v i.1)) =
      Submodule.span F (Set.range v) := by
    refine le_antisymm ?_ (Submodule.span_le.mpr hspan_sub)
    rw [hrange_eq]
    exact Submodule.span_mono (Set.image_subset_range v _)
  have hcard : J.card = Module.finrank F (Submodule.span F (Set.range v)) := by
    rw [← hspan_eq, finrank_span_eq_card hliJ, Fintype.card_coe]
  exact ⟨J, hcard, hliJ, hspan_sub⟩

private noncomputable def spanDimFilter {F : Type*} [Field F] [Fintype F] (r m d : ℕ) :
    Finset (Fin r → (Fin m → F)) :=
  @Finset.filter (Fin r → (Fin m → F))
    (fun v ↦ Module.finrank F (Submodule.span F (Set.range v)) = d)
    (Classical.decPred _) Finset.univ

private lemma mem_spanDimFilter {F : Type*} [Field F] [Fintype F] {r m d : ℕ}
    {v : Fin r → (Fin m → F)} :
    v ∈ spanDimFilter r m d ↔ Module.finrank F (Submodule.span F (Set.range v)) = d := by
  classical
  simp [spanDimFilter]

private lemma card_filter_finrank_span_le {F : Type*} [Field F] [Fintype F] (r m d : ℕ) :
    (spanDimFilter (F := F) r m d).card ≤
      r.choose d * Fintype.card F ^ (d * m + d * (r - d)) := by
  classical
  let param : ∀ J : Finset (Fin r),
      (J → (Fin m → F)) × (↥(Jᶜ) → (J → F)) → (Fin r → (Fin m → F)) :=
    fun J ⟨w, c⟩ j ↦
      if hj : j ∈ J then w ⟨j, hj⟩ else ∑ i : J, c ⟨j, Finset.mem_compl.mpr hj⟩ i • w i
  let T := ((Finset.univ : Finset (Fin r)).powersetCard d).biUnion fun J ↦
    Finset.univ.image (param J)
  have hsub : spanDimFilter (F := F) r m d ⊆ T := by
    intro v hv
    rw [mem_spanDimFilter] at hv
    obtain ⟨J, hJcard, _, hspan⟩ := exists_basis_subset_span_range (F := F) v
    have hJmem : J ∈ (Finset.univ : Finset (Fin r)).powersetCard d :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ J, hJcard.trans hv⟩
    refine Finset.mem_biUnion.mpr ⟨J, hJmem, Finset.mem_image.mpr ?_⟩
    have hex : ∀ j : ↥(Jᶜ), ∃ a : J → F, ∑ i : J, a i • v i.1 = v j.1 := fun j ↦
      (Submodule.mem_span_range_iff_exists_fun F).mp (hspan (Set.mem_range_self j.1))
    choose c hc using hex
    refine ⟨(fun i : J ↦ v i.1, c), Finset.mem_univ _, funext fun j ↦ ?_⟩
    dsimp [param]
    by_cases hj : j ∈ J
    · rw [dite_eq_left hj]
    · rw [dite_eq_right hj]
      exact hc ⟨j, Finset.mem_compl.mpr hj⟩
  have hcard_image : ∀ J ∈ (Finset.univ : Finset (Fin r)).powersetCard d,
      (Finset.univ.image (param J)).card ≤ Fintype.card F ^ (d * m + d * (r - d)) := fun J hJ ↦ by
    have hJd : J.card = d := (Finset.mem_powersetCard.mp hJ).2
    refine (Finset.card_image_le).trans_eq ?_
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun,
      Fintype.card_fun, Fintype.card_fun, Fintype.card_coe, Fintype.card_coe,
      Fintype.card_fin, Finset.card_compl, Fintype.card_fin, hJd]
    rw [← pow_mul, ← pow_mul, ← pow_add, mul_comm m d]
  calc
    (spanDimFilter (F := F) r m d).card ≤ T.card := Finset.card_le_card hsub
    _ ≤ ∑ J ∈ (Finset.univ : Finset (Fin r)).powersetCard d,
          (Finset.univ.image (param J)).card := Finset.card_biUnion_le
    _ ≤ ∑ _J ∈ (Finset.univ : Finset (Fin r)).powersetCard d,
          Fintype.card F ^ (d * m + d * (r - d)) := Finset.sum_le_sum hcard_image
    _ = r.choose d * Fintype.card F ^ (d * m + d * (r - d)) := by
          rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
            smul_eq_mul]

private lemma avg_matrix_eval_eq_of_linearIndependent {F : Type*} [Field F] [Fintype F]
    {m n : ℕ} {J : Type*} [Fintype J] [DecidableEq J] (w : J → (Fin m → F))
    (hli : LinearIndependent F w) (g : (J → (Fin n → F)) → ℝ) :
    (Fintype.card (Matrix (Fin m) (Fin n) F) : ℝ)⁻¹ *
        ∑ G : Matrix (Fin m) (Fin n) F, g (fun i : J ↦ w i ᵥ* G) =
      (Fintype.card F : ℝ)⁻¹ ^ (Fintype.card J * n) *
        ∑ y : J → (Fin n → F), g y := by
  classical
  let L : Matrix (Fin m) (Fin n) F →ₗ[F] (J → (Fin n → F)) :=
    { toFun := fun G i ↦ w i ᵥ* G
      map_add' := fun G₁ G₂ ↦ funext fun i ↦ Matrix.vecMul_add G₁ G₂ (w i)
      map_smul' := fun c G ↦ funext fun i ↦ Matrix.vecMul_smul (w i) c G }
  have hsurj : Function.Surjective L := by
    let B : Matrix J (Fin m) F := Matrix.of fun i s ↦ w i s
    have hBrow : B.row = w := rfl
    have hliB : LinearIndependent F B.row := hBrow ▸ hli
    have hrng_dim : Module.finrank F (LinearMap.range B.mulVecLin) = Fintype.card J := by
      have hrank : Module.finrank F (LinearMap.range B.mulVecLin) = B.rank := rfl
      rw [hrank, Matrix.rank_eq_finrank_span_row, finrank_span_eq_card hliB]
    have hsurjB : Function.Surjective B.mulVecLin := by
      rw [← LinearMap.range_eq_top]
      apply Submodule.eq_top_of_finrank_eq
      rw [hrng_dim, Module.finrank_fintype_fun_eq_card]
    intro y
    choose u hu using fun k : Fin n ↦ hsurjB (fun i : J ↦ y i k)
    refine ⟨Matrix.of fun s k ↦ u k s, funext fun i ↦ funext fun k ↦ ?_⟩
    have hik := congrFun (hu k) i
    simpa [L, B, Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm] using hik
  have hfib_card : ∀ y : J → (Fin n → F),
      (Finset.univ.filter fun G : Matrix (Fin m) (Fin n) F ↦ L G = y).card =
        Fintype.card (LinearMap.ker L) := fun y ↦ by
    obtain ⟨G₀, hG₀⟩ := hsurj y
    let eKer : {G : Matrix (Fin m) (Fin n) F // L G = y} ≃ LinearMap.ker L :=
      { toFun := fun G ↦ ⟨G.1 - G₀, by rw [LinearMap.mem_ker, map_sub, G.2, hG₀, sub_self]⟩
        invFun := fun K ↦ ⟨K.1 + G₀, by rw [map_add, LinearMap.mem_ker.mp K.2, zero_add, hG₀]⟩
        left_inv := fun G ↦ Subtype.ext (sub_add_cancel G.1 G₀)
        right_inv := fun K ↦ Subtype.ext (add_sub_cancel_right K.1 G₀) }
    rw [← Fintype.card_subtype, Fintype.card_congr eKer]
  have hcard_total :
      Fintype.card (Matrix (Fin m) (Fin n) F) =
        Fintype.card (J → (Fin n → F)) * Fintype.card (LinearMap.ker L) := by
    have hquot := Submodule.card_eq_card_quotient_mul_card (LinearMap.ker L)
    have heq : Nat.card (Matrix (Fin m) (Fin n) F ⧸ LinearMap.ker L) =
        Nat.card (J → (Fin n → F)) :=
      Nat.card_congr (LinearMap.quotKerEquivOfSurjective L hsurj).toEquiv
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, heq, Nat.card_eq_fintype_card,
      mul_comm] at hquot
    exact hquot
  have hsum_fib :
      (∑ G : Matrix (Fin m) (Fin n) F, g (L G)) =
        (Fintype.card (LinearMap.ker L) : ℝ) * ∑ y : J → (Fin n → F), g y := by
    rw [← Finset.sum_fiberwise Finset.univ L (fun G ↦ g (L G))]
    have hinner : ∀ y : J → (Fin n → F),
        (∑ G ∈ Finset.univ.filter (fun G : Matrix (Fin m) (Fin n) F ↦ L G = y), g (L G)) =
          (Fintype.card (LinearMap.ker L) : ℝ) * g y := fun y ↦ by
      have hcongr :
          (∑ G ∈ Finset.univ.filter (fun G : Matrix (Fin m) (Fin n) F ↦ L G = y), g (L G)) =
            ∑ _G ∈ Finset.univ.filter (fun G : Matrix (Fin m) (Fin n) F ↦ L G = y), g y :=
        Finset.sum_congr rfl fun G hG ↦ by rw [(Finset.mem_filter.mp hG).2]
      rw [hcongr, Finset.sum_const, hfib_card y, nsmul_eq_mul]
    rw [Finset.sum_congr rfl fun y _ ↦ hinner y, ← Finset.mul_sum]
  have hker_ne : (Fintype.card (LinearMap.ker L) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hcard_Y : (Fintype.card (J → (Fin n → F)) : ℝ) =
      (Fintype.card F : ℝ) ^ (Fintype.card J * n) := by
    rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_pow,
      ← pow_mul, mul_comm n (Fintype.card J)]
  calc
    (Fintype.card (Matrix (Fin m) (Fin n) F) : ℝ)⁻¹ *
        ∑ G : Matrix (Fin m) (Fin n) F, g (L G)
        = ((Fintype.card (J → (Fin n → F)) : ℝ) * (Fintype.card (LinearMap.ker L) : ℝ))⁻¹ *
            ((Fintype.card (LinearMap.ker L) : ℝ) * ∑ y : J → (Fin n → F), g y) := by
          rw [hcard_total, Nat.cast_mul, hsum_fib]
    _ = (Fintype.card (J → (Fin n → F)) : ℝ)⁻¹ *
          ((Fintype.card (LinearMap.ker L) : ℝ)⁻¹ * (Fintype.card (LinearMap.ker L) : ℝ)) *
          ∑ y : J → (Fin n → F), g y := by
          rw [mul_inv_rev]
          ring
    _ = (Fintype.card F : ℝ)⁻¹ ^ (Fintype.card J * n) * ∑ y : J → (Fin n → F), g y := by
          rw [inv_mul_cancel₀ hker_ne, mul_one, hcard_Y, inv_pow]

private lemma sum_pi_prod_eq_one {X κ : Type*} [Fintype X] [Fintype κ] [DecidableEq κ]
    (pX : PMF X) : (∑ w : κ → X, ∏ i : κ, (pX (w i)).toReal) = 1 := by
  let e : (κ → X) ≃ (Fin (Fintype.card κ) → X) :=
    Equiv.piCongrLeft (fun _ ↦ X) (Fintype.equivFin κ)
  have heq : (∑ w : κ → X, ∏ i : κ, (pX (w i)).toReal) =
      ∑ w : Fin (Fintype.card κ) → X, ∏ i : Fin (Fintype.card κ), (pX (w i)).toReal := by
    refine Fintype.sum_equiv e
      (fun w : κ → X ↦ ∏ i : κ, (pX (w i)).toReal)
      (fun w : Fin (Fintype.card κ) → X ↦ ∏ i : Fin (Fintype.card κ), (pX (w i)).toReal)
      fun w ↦ ?_
    refine Fintype.prod_equiv (Fintype.equivFin κ) (fun i ↦ (pX (w i)).toReal)
      (fun j ↦ (pX (e w j)).toReal) fun i ↦ ?_
    simp [e]
  rw [heq, ← Fintype.sum_pow (fun x : X ↦ (pX x).toReal) (Fintype.card κ),
    PMF.sum_toReal_eq_one, one_pow]

private lemma sum_prod_mul_pow_affine_le {F : Type*} [Field F] [Fintype F]
    {n : ℕ} {I : Type*} [Fintype I] [DecidableEq I] (pX : PMF (Fin n → F))
    (γ : I → F) (hγ : ∑ r : I, γ r ≠ 0) {k : ℕ} (hk : 0 < k) :
    (∑ w : I → (Fin n → F), (∏ r : I, (pX (w r)).toReal) *
        (pX (∑ r : I, γ r • w r)).toReal ^ k) ≤
      ∑ x : Fin n → F, (pX x).toReal ^ ((k + 1 : ℕ) : ℝ) := by
  classical
  obtain ⟨r₀, _, hr₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero hγ
  let I' := {r : I // r ≠ r₀}
  let eSplit : (I → (Fin n → F)) ≃ (Fin n → F) × (I' → (Fin n → F)) :=
    { toFun := fun w ↦ (w r₀, fun r ↦ w r.1)
      invFun := fun p r ↦ if hr : r = r₀ then p.1 else p.2 ⟨r, hr⟩
      left_inv := fun w ↦ funext fun r ↦ by
        by_cases hr : r = r₀
        · subst hr; exact dite_eq_left rfl
        · exact dite_eq_right hr
      right_inv := fun p ↦ Prod.ext (dite_eq_left rfl)
        (funext fun ⟨r, hr⟩ ↦ dite_eq_right hr) }
  have hprod_split : ∀ w : I → (Fin n → F),
      (∏ r : I, (pX (w r)).toReal) =
        (pX (w r₀)).toReal * ∏ r : I', (pX (w r.1)).toReal := fun w ↦ by
    rw [← Finset.mul_prod_erase Finset.univ (fun r : I ↦ (pX (w r)).toReal) (Finset.mem_univ r₀)]
    congr 1
    refine Finset.prod_bij (fun r hr ↦ (⟨r, (Finset.mem_erase.mp hr).1⟩ : I'))
      (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
    · intro r₁ _ r₂ _ h
      exact Subtype.ext_iff.mp h
    · intro r _
      exact ⟨r.1, Finset.mem_erase.mpr ⟨r.2, Finset.mem_univ _⟩, rfl⟩
    · intro _ _
      rfl
  have hsum_split : ∀ w : I → (Fin n → F),
      (∑ r : I, γ r • w r) = γ r₀ • w r₀ + ∑ r : I', γ r.1 • w r.1 := fun w ↦ by
    rw [← Finset.add_sum_erase Finset.univ (fun r : I ↦ γ r • w r) (Finset.mem_univ r₀)]
    congr 1
    refine Finset.sum_bij (fun r hr ↦ (⟨r, (Finset.mem_erase.mp hr).1⟩ : I'))
      (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
    · intro r₁ _ r₂ _ h
      exact Subtype.ext_iff.mp h
    · intro r _
      exact ⟨r.1, Finset.mem_erase.mpr ⟨r.2, Finset.mem_univ _⟩, rfl⟩
    · intro _ _
      rfl
  have hholder : ∀ c₀ : Fin n → F,
      (∑ z : Fin n → F, (pX z).toReal * (pX (γ r₀ • z + c₀)).toReal ^ k) ≤
        ∑ x : Fin n → F, (pX x).toReal ^ ((k + 1 : ℕ) : ℝ) := fun c₀ ↦ by
    set ph : ℝ := ((k + 1 : ℕ) : ℝ)
    set qh : ℝ := ((k + 1 : ℕ) : ℝ) / (k : ℝ)
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hph_gt1 : 1 < ph := by
      dsimp [ph]
      exact_mod_cast (by omega : 1 < k + 1)
    have hpq : Real.HolderConjugate ph qh := by
      rw [Real.holderConjugate_iff]
      refine ⟨hph_gt1, ?_⟩
      dsimp [ph, qh]
      push_cast
      field_simp [hk_pos.ne']
      ring
    have hineq := Real.inner_le_Lp_mul_Lq_of_nonneg (s := Finset.univ)
      (f := fun z : Fin n → F ↦ (pX z).toReal)
      (g := fun z : Fin n → F ↦ (pX (γ r₀ • z + c₀)).toReal ^ k)
      hpq (fun _ _ ↦ ENNReal.toReal_nonneg) (fun _ _ ↦ pow_nonneg ENNReal.toReal_nonneg k)
    let eAff : (Fin n → F) ≃ (Fin n → F) :=
      { toFun := fun z ↦ γ r₀ • z + c₀
        invFun := fun y ↦ (γ r₀)⁻¹ • (y - c₀)
        left_inv := fun z ↦ by
          dsimp
          rw [add_sub_cancel_right, smul_smul, inv_mul_cancel₀ hr₀, one_smul]
        right_inv := fun y ↦ by
          dsimp
          rw [smul_smul, mul_inv_cancel₀ hr₀, one_smul, sub_add_cancel] }
    have hS1 : (∑ z : Fin n → F, (pX z).toReal ^ ph) =
        ∑ x : Fin n → F, (pX x).toReal ^ ((k + 1 : ℕ) : ℝ) := rfl
    have hS2 : (∑ z : Fin n → F, ((pX (γ r₀ • z + c₀)).toReal ^ k) ^ qh) =
        ∑ x : Fin n → F, (pX x).toReal ^ ((k + 1 : ℕ) : ℝ) := by
      have hterm : ∀ z : Fin n → F,
          ((pX (γ r₀ • z + c₀)).toReal ^ k) ^ qh =
            (pX (eAff z)).toReal ^ ((k + 1 : ℕ) : ℝ) := fun z ↦ by
        rw [← Real.rpow_natCast _ k, ← Real.rpow_mul ENNReal.toReal_nonneg]
        congr 1
        dsimp [qh]
        field_simp [hk_pos.ne']
      rw [Finset.sum_congr rfl fun z _ ↦ hterm z]
      exact Fintype.sum_equiv eAff _ _ fun _ ↦ rfl
    set S : ℝ := ∑ x : Fin n → F, (pX x).toReal ^ ((k + 1 : ℕ) : ℝ)
    have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg ENNReal.toReal_nonneg _
    rw [hS1, hS2] at hineq
    refine hineq.trans_eq ?_
    rcases eq_or_lt_of_le hS_nn with hS0 | hS_pos
    · rw [← hS0, Real.zero_rpow (by positivity), zero_mul]
    · simp only [one_div]
      rw [← Real.rpow_add hS_pos, hpq.inv_add_inv_eq_one, Real.rpow_one]
  have hrewrite :
      (∑ w : I → (Fin n → F), (∏ r : I, (pX (w r)).toReal) *
        (pX (∑ r : I, γ r • w r)).toReal ^ k) =
      ∑ w' : I' → (Fin n → F), (∏ r : I', (pX (w' r)).toReal) *
        ∑ z : Fin n → F, (pX z).toReal *
          (pX (γ r₀ • z + ∑ r : I', γ r.1 • w' r)).toReal ^ k := by
    have h1 :
        (∑ w : I → (Fin n → F), (∏ r : I, (pX (w r)).toReal) *
          (pX (∑ r : I, γ r • w r)).toReal ^ k) =
        ∑ p : (Fin n → F) × (I' → (Fin n → F)),
          (pX p.1).toReal * (∏ r : I', (pX (p.2 r)).toReal) *
            (pX (γ r₀ • p.1 + ∑ r : I', γ r.1 • p.2 r)).toReal ^ k := by
      refine Fintype.sum_equiv eSplit _ _ fun w ↦ ?_
      rw [hprod_split w, hsum_split w]
      rfl
    rw [h1, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun w' _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    ring
  rw [hrewrite]
  calc
    ∑ w' : I' → (Fin n → F), (∏ r : I', (pX (w' r)).toReal) *
        ∑ z : Fin n → F, (pX z).toReal *
          (pX (γ r₀ • z + ∑ r : I', γ r.1 • w' r)).toReal ^ k
        ≤ ∑ w' : I' → (Fin n → F), (∏ r : I', (pX (w' r)).toReal) *
            ∑ x : Fin n → F, (pX x).toReal ^ ((k + 1 : ℕ) : ℝ) := by
          refine Finset.sum_le_sum fun w' _ ↦ mul_le_mul_of_nonneg_left
            (hholder _) (Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)
    _ = (∑ w' : I' → (Fin n → F), ∏ r : I', (pX (w' r)).toReal) *
          ∑ x : Fin n → F, (pX x).toReal ^ ((k + 1 : ℕ) : ℝ) :=
          (Finset.sum_mul _ _ _).symm
    _ = ∑ x : Fin n → F, (pX x).toReal ^ ((k + 1 : ℕ) : ℝ) := by
          rw [sum_pi_prod_eq_one pX, one_mul]

private lemma sum_rpow_succ_le_rpow_div {X : Type*} [Fintype X]
    (pX : PMF X) {k r : ℕ} (hk : 1 ≤ k) (hkr : k ≤ r) :
    (∑ x : X, (pX x).toReal ^ ((k + 1 : ℕ) : ℝ)) ≤
      (∑ x : X, (pX x).toReal ^ ((r + 1 : ℕ) : ℝ)) ^ ((k : ℝ) / (r : ℝ)) := by
  rcases eq_or_lt_of_le hkr with rfl | hlt
  · have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [div_self hk_ne, Real.rpow_one]
  · have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    set θ : ℝ := (k : ℝ) / (r : ℝ)
    have hθ_pos : 0 < θ := div_pos hk_pos hr_pos
    have hθ_lt1 : θ < 1 := (div_lt_one hr_pos).mpr (Nat.cast_lt.mpr hlt)
    have h1θ_pos : 0 < 1 - θ := sub_pos.mpr hθ_lt1
    set ph : ℝ := (1 - θ)⁻¹
    set qh : ℝ := θ⁻¹
    have hpq : Real.HolderConjugate ph qh := by
      rw [Real.holderConjugate_iff]
      refine ⟨one_lt_inv₀ h1θ_pos |>.mpr (by linarith), ?_⟩
      simp [ph, qh]
    have hdecomp : ∀ x : X,
        (pX x).toReal ^ ((k + 1 : ℕ) : ℝ) =
          (pX x).toReal ^ (1 - θ) * ((pX x).toReal ^ ((r + 1 : ℕ) : ℝ)) ^ θ := fun x ↦ by
      have hp_nn : 0 ≤ (pX x).toReal := ENNReal.toReal_nonneg
      rw [← Real.rpow_mul hp_nn, ← Real.rpow_add' hp_nn (by positivity)]
      congr 1
      dsimp [θ]
      push_cast
      field_simp [hr_pos.ne']
      ring
    rw [Finset.sum_congr rfl fun x _ ↦ hdecomp x]
    have hineq := Real.inner_le_Lp_mul_Lq_of_nonneg (s := Finset.univ)
      (f := fun x : X ↦ (pX x).toReal ^ (1 - θ))
      (g := fun x : X ↦ ((pX x).toReal ^ ((r + 1 : ℕ) : ℝ)) ^ θ)
      hpq (fun _ _ ↦ Real.rpow_nonneg ENNReal.toReal_nonneg _)
      (fun _ _ ↦ Real.rpow_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _) _)
    have hS1 : (∑ x : X, ((pX x).toReal ^ (1 - θ)) ^ ph) = 1 := by
      have hterm : ∀ x : X, ((pX x).toReal ^ (1 - θ)) ^ ph = (pX x).toReal := fun x ↦ by
        rw [← Real.rpow_mul ENNReal.toReal_nonneg,
          mul_inv_cancel₀ h1θ_pos.ne', Real.rpow_one]
      rw [Finset.sum_congr rfl fun x _ ↦ hterm x, pX.sum_toReal_eq_one]
    have hS2 : (∑ x : X, (((pX x).toReal ^ ((r + 1 : ℕ) : ℝ)) ^ θ) ^ qh) =
        ∑ x : X, (pX x).toReal ^ ((r + 1 : ℕ) : ℝ) := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [← Real.rpow_mul (Real.rpow_nonneg ENNReal.toReal_nonneg _),
        mul_inv_cancel₀ hθ_pos.ne', Real.rpow_one]
    rw [hS1, hS2, Real.one_rpow, one_mul, one_div, inv_inv] at hineq
    exact hineq

private lemma sum_prod_compl_le {F : Type*} [Field F] [Fintype F]
    {n r : ℕ} (pX : PMF (Fin n → F)) (J : Finset (Fin r))
    (α : ↥(Jᶜ) → F) (β : ↥(Jᶜ) → (J → F))
    (hsum1 : ∀ j : ↥(Jᶜ), α j + ∑ i : J, β j i = 1) :
    (∑ x₀ : Fin n → F, ∑ u : J → (Fin n → F),
      (pX x₀).toReal * (∏ i : J, (pX (u i)).toReal) *
        ∏ j : ↥(Jᶜ), (pX (α j • x₀ + ∑ i : J, β j i • u i)).toReal) ≤
      (∑ x : Fin n → F, (pX x).toReal ^ ((r + 1 : ℕ) : ℝ)) ^
        (((r - J.card : ℕ) : ℝ) / (r : ℝ)) := by
  classical
  set k : ℕ := r - J.card
  have hcard_Jc : Fintype.card ↥(Jᶜ) = k := by
    rw [Fintype.card_coe, Finset.card_compl, Fintype.card_fin]
  rcases Nat.eq_zero_or_pos k with hk0 | hk_pos
  · have hempty : IsEmpty ↥(Jᶜ) := Fintype.card_eq_zero_iff.mp (hcard_Jc.trans hk0)
    simp_rw [Fintype.prod_empty, mul_one, ← Finset.mul_sum]
    rw [sum_pi_prod_eq_one pX]
    simp_rw [mul_one]
    rw [PMF.sum_toReal_eq_one pX, hk0, Nat.cast_zero, zero_div, Real.rpow_zero]
  · have hk_real_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk_pos
    have hk_ne : (k : ℝ) ≠ 0 := hk_real_pos.ne'
    have hgeom : ∀ (x₀ : Fin n → F) (u : J → (Fin n → F)),
        (∏ j : ↥(Jᶜ), (pX (α j • x₀ + ∑ i : J, β j i • u i)).toReal) ≤
          ∑ j : ↥(Jᶜ), (k : ℝ)⁻¹ *
            (pX (α j • x₀ + ∑ i : J, β j i • u i)).toReal ^ k := fun x₀ u ↦ by
      let z : ↥(Jᶜ) → ℝ := fun j ↦ (pX (α j • x₀ + ∑ i : J, β j i • u i)).toReal
      have hw_nn : ∀ _j ∈ (Finset.univ : Finset ↥(Jᶜ)), (0 : ℝ) ≤ (k : ℝ)⁻¹ := fun _ _ ↦
        inv_nonneg.mpr hk_real_pos.le
      have hw_sum : ∑ _j ∈ (Finset.univ : Finset ↥(Jᶜ)), (k : ℝ)⁻¹ = 1 := by
        rw [Finset.sum_const, Finset.card_univ, hcard_Jc, nsmul_eq_mul, mul_inv_cancel₀ hk_ne]
      have hz_nn : ∀ j ∈ (Finset.univ : Finset ↥(Jᶜ)), 0 ≤ z j := fun _ _ ↦ ENNReal.toReal_nonneg
      have hamgm := Real.geom_mean_le_arith_mean_weighted Finset.univ
        (fun _ ↦ (k : ℝ)⁻¹) z hw_nn hw_sum hz_nn
      have hpow_amgm := pow_le_pow_left₀
        (Finset.prod_nonneg fun j hj ↦ Real.rpow_nonneg (hz_nn j hj) _) hamgm k
      have hpow_mean := Real.pow_arith_mean_le_arith_mean_pow Finset.univ
        (fun _ ↦ (k : ℝ)⁻¹) z hw_nn hw_sum hz_nn k
      have hlhs : (∏ j : ↥(Jᶜ), z j ^ (k : ℝ)⁻¹) ^ k = ∏ j : ↥(Jᶜ), z j := by
        rw [← Finset.prod_pow]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        rw [← Real.rpow_natCast _ k, ← Real.rpow_mul (ENNReal.toReal_nonneg (a := pX _)),
          inv_mul_cancel₀ hk_ne, Real.rpow_one]
      rw [hlhs] at hpow_amgm
      exact hpow_amgm.trans hpow_mean
    have hstep1 :
        (∑ x₀ : Fin n → F, ∑ u : J → (Fin n → F),
          (pX x₀).toReal * (∏ i : J, (pX (u i)).toReal) *
            ∏ j : ↥(Jᶜ), (pX (α j • x₀ + ∑ i : J, β j i • u i)).toReal) ≤
        ∑ j : ↥(Jᶜ), (k : ℝ)⁻¹ *
          (∑ x₀ : Fin n → F, ∑ u : J → (Fin n → F),
            (pX x₀).toReal * (∏ i : J, (pX (u i)).toReal) *
              (pX (α j • x₀ + ∑ i : J, β j i • u i)).toReal ^ k) := by
      have hle_terms :
          (∑ x₀ : Fin n → F, ∑ u : J → (Fin n → F),
            (pX x₀).toReal * (∏ i : J, (pX (u i)).toReal) *
              ∏ j : ↥(Jᶜ), (pX (α j • x₀ + ∑ i : J, β j i • u i)).toReal) ≤
          ∑ x₀ : Fin n → F, ∑ u : J → (Fin n → F), ∑ j : ↥(Jᶜ),
            (k : ℝ)⁻¹ * ((pX x₀).toReal * (∏ i : J, (pX (u i)).toReal) *
              (pX (α j • x₀ + ∑ i : J, β j i • u i)).toReal ^ k) := by
        refine Finset.sum_le_sum fun x₀ _ ↦ Finset.sum_le_sum fun u _ ↦ ?_
        have hmul :
            (pX x₀).toReal * (∏ i : J, (pX (u i)).toReal) *
              (∏ j : ↥(Jᶜ), (pX (α j • x₀ + ∑ i : J, β j i • u i)).toReal) ≤
            (pX x₀).toReal * (∏ i : J, (pX (u i)).toReal) *
              ∑ j : ↥(Jᶜ), (k : ℝ)⁻¹ *
                (pX (α j • x₀ + ∑ i : J, β j i • u i)).toReal ^ k :=
          mul_le_mul_of_nonneg_left (hgeom x₀ u)
            (mul_nonneg ENNReal.toReal_nonneg (Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg))
        have hmul_eq :
            (pX x₀).toReal * (∏ i : J, (pX (u i)).toReal) *
              (∑ j : ↥(Jᶜ), (k : ℝ)⁻¹ *
                (pX (α j • x₀ + ∑ i : J, β j i • u i)).toReal ^ k) =
            ∑ j : ↥(Jᶜ), (k : ℝ)⁻¹ * ((pX x₀).toReal * (∏ i : J, (pX (u i)).toReal) *
              (pX (α j • x₀ + ∑ i : J, β j i • u i)).toReal ^ k) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ mul_left_comm _ _ _
        exact hmul.trans_eq hmul_eq
      refine hle_terms.trans_eq ?_
      have hswap : ∀ x₀ : Fin n → F,
          (∑ u : J → (Fin n → F), ∑ j : ↥(Jᶜ),
            (k : ℝ)⁻¹ * ((pX x₀).toReal * (∏ i : J, (pX (u i)).toReal) *
              (pX (α j • x₀ + ∑ i : J, β j i • u i)).toReal ^ k)) =
          ∑ j : ↥(Jᶜ), (k : ℝ)⁻¹ * ∑ u : J → (Fin n → F),
            (pX x₀).toReal * (∏ i : J, (pX (u i)).toReal) *
              (pX (α j • x₀ + ∑ i : J, β j i • u i)).toReal ^ k := fun x₀ ↦ by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum _ _ _).symm
      simp_rw [hswap]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum _ _ _).symm
    have hstep2 : ∀ j : ↥(Jᶜ),
        (∑ x₀ : Fin n → F, ∑ u : J → (Fin n → F),
          (pX x₀).toReal * (∏ i : J, (pX (u i)).toReal) *
            (pX (α j • x₀ + ∑ i : J, β j i • u i)).toReal ^ k) ≤
          ∑ x : Fin n → F, (pX x).toReal ^ ((k + 1 : ℕ) : ℝ) := fun j ↦ by
      let eOpt : (Fin n → F) × (J → (Fin n → F)) ≃ (Option J → (Fin n → F)) :=
        { toFun := fun p ↦ Option.elim' p.1 p.2
          invFun := fun w ↦ (w none, fun i ↦ w (some i))
          left_inv := fun ⟨_, _⟩ ↦ rfl
          right_inv := fun w ↦ funext fun r ↦ by cases r <;> rfl }
      let γ : Option J → F := Option.elim' (α j) (β j)
      have hγ : ∑ r : Option J, γ r ≠ 0 := by
        rw [Fintype.sum_option]
        simp only [γ, Option.elim'_none, Option.elim'_some, hsum1 j, ne_eq, one_ne_zero,
          not_false_eq_true]
      have heq_opt :
          (∑ x₀ : Fin n → F, ∑ u : J → (Fin n → F),
            (pX x₀).toReal * (∏ i : J, (pX (u i)).toReal) *
              (pX (α j • x₀ + ∑ i : J, β j i • u i)).toReal ^ k) =
          ∑ w : Option J → (Fin n → F), (∏ r : Option J, (pX (w r)).toReal) *
            (pX (∑ r : Option J, γ r • w r)).toReal ^ k := by
        rw [← Fintype.sum_prod_type (fun p : (Fin n → F) × (J → (Fin n → F)) ↦
          (pX p.1).toReal * (∏ i : J, (pX (p.2 i)).toReal) *
            (pX (α j • p.1 + ∑ i : J, β j i • p.2 i)).toReal ^ k)]
        refine Fintype.sum_equiv eOpt _ _ fun p ↦ ?_
        rw [Fintype.prod_option, Fintype.sum_option]
        rfl
      rw [heq_opt]
      exact sum_prod_mul_pow_affine_le pX γ hγ hk_pos
    calc
      (∑ x₀ : Fin n → F, ∑ u : J → (Fin n → F),
        (pX x₀).toReal * (∏ i : J, (pX (u i)).toReal) *
          ∏ j : ↥(Jᶜ), (pX (α j • x₀ + ∑ i : J, β j i • u i)).toReal)
          ≤ ∑ _j : ↥(Jᶜ), (k : ℝ)⁻¹ *
              ∑ x : Fin n → F, (pX x).toReal ^ ((k + 1 : ℕ) : ℝ) :=
            hstep1.trans (Finset.sum_le_sum fun j _ ↦
              mul_le_mul_of_nonneg_left (hstep2 j) (inv_nonneg.mpr hk_real_pos.le))
      _ = ∑ x : Fin n → F, (pX x).toReal ^ ((k + 1 : ℕ) : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, hcard_Jc, nsmul_eq_mul,
              ← mul_assoc, mul_inv_cancel₀ hk_ne, one_mul]
      _ ≤ (∑ x : Fin n → F, (pX x).toReal ^ ((r + 1 : ℕ) : ℝ)) ^ ((k : ℝ) / (r : ℝ)) :=
            sum_rpow_succ_le_rpow_div pX hk_pos (Nat.sub_le r J.card)

private noncomputable def avgMatrixProd {F : Type*} [Field F] [Fintype F]
    {m n r : ℕ} (pX : PMF (Fin n → F)) (v : Fin r → (Fin m → F)) : ℝ :=
  (Fintype.card (Matrix (Fin m) (Fin n) F) : ℝ)⁻¹ *
    ∑ G : Matrix (Fin m) (Fin n) F, ∑ x₀ : Fin n → F,
      (pX x₀).toReal * ∏ j : Fin r, (pX (x₀ + v j ᵥ* G)).toReal

private lemma avg_matrix_prod_le_of_span {F : Type*} [Field F] [Fintype F]
    {m n r : ℕ} (pX : PMF (Fin n → F)) (v : Fin r → (Fin m → F)) :
    avgMatrixProd pX v ≤
      (Fintype.card F : ℝ)⁻¹ ^ (Module.finrank F (Submodule.span F (Set.range v)) * n) *
        (∑ x : Fin n → F, (pX x).toReal ^ ((r + 1 : ℕ) : ℝ)) ^
          (((r - Module.finrank F (Submodule.span F (Set.range v)) : ℕ) : ℝ) / (r : ℝ)) := by
  classical
  dsimp [avgMatrixProd]
  obtain ⟨J, hJd, hli, hspan⟩ := exists_basis_subset_span_range (F := F) v
  have hex : ∀ j : Fin r, ∃ c : J → F, ∑ i : J, c i • v i.1 = v j := fun j ↦
    (Submodule.mem_span_range_iff_exists_fun F).mp (hspan (Set.mem_range_self j))
  let coeff : Fin r → (J → F) := fun j ↦
    if hj : j ∈ J then Pi.single ⟨j, hj⟩ (1 : F) else Classical.choose (hex j)
  have hcoeff_eq : ∀ j : Fin r, ∑ i : J, coeff j i • v i.1 = v j := fun j ↦ by
    dsimp [coeff]
    by_cases hj : j ∈ J
    · rw [dite_eq_left hj, Finset.sum_eq_single ⟨j, hj⟩]
      · simp
      · intro i _ hi; simp [Pi.single_eq_of_ne hi]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    · rw [dite_eq_right hj]; exact Classical.choose_spec (hex j)
  have hvecMul_eq : ∀ (G : Matrix (Fin m) (Fin n) F) (j : Fin r),
      v j ᵥ* G = ∑ i : J, coeff j i • (v i.1 ᵥ* G) := fun G j ↦ by
    rw [← hcoeff_eq j]
    change G.vecMulLinear (∑ i : J, coeff j i • v i.1) =
      ∑ i : J, coeff j i • G.vecMulLinear (v i.1)
    simp only [map_sum, map_smul]
  have havg_eq :
      (Fintype.card (Matrix (Fin m) (Fin n) F) : ℝ)⁻¹ *
          ∑ G : Matrix (Fin m) (Fin n) F, ∑ x₀ : Fin n → F,
            (pX x₀).toReal * ∏ j : Fin r, (pX (x₀ + v j ᵥ* G)).toReal =
        (Fintype.card F : ℝ)⁻¹ ^ (J.card * n) *
          ∑ x₀ : Fin n → F, ∑ u : J → (Fin n → F),
            (pX x₀).toReal * ∏ j : Fin r,
              (pX (x₀ + ∑ i : J, coeff j i • (u i - x₀))).toReal := by
    have h1 :
        (Fintype.card (Matrix (Fin m) (Fin n) F) : ℝ)⁻¹ *
            ∑ G : Matrix (Fin m) (Fin n) F, ∑ x₀ : Fin n → F,
              (pX x₀).toReal * ∏ j : Fin r, (pX (x₀ + v j ᵥ* G)).toReal =
          (Fintype.card F : ℝ)⁻¹ ^ (Fintype.card J * n) *
            ∑ y : J → (Fin n → F), ∑ x₀ : Fin n → F,
              (pX x₀).toReal * ∏ j : Fin r,
                (pX (x₀ + ∑ i : J, coeff j i • y i)).toReal := by
      have hG : ∀ G : Matrix (Fin m) (Fin n) F,
          (∑ x₀ : Fin n → F, (pX x₀).toReal * ∏ j : Fin r, (pX (x₀ + v j ᵥ* G)).toReal) =
          ∑ x₀ : Fin n → F, (pX x₀).toReal *
            ∏ j : Fin r, (pX (x₀ + ∑ i : J, coeff j i • (v i.1 ᵥ* G))).toReal := fun G ↦
        Finset.sum_congr rfl fun x₀ _ ↦ congrArg _
          (Finset.prod_congr rfl fun j _ ↦ by rw [hvecMul_eq G j])
      simp_rw [hG]
      exact avg_matrix_eval_eq_of_linearIndependent (fun i : J ↦ v i.1) hli
        (fun y ↦ ∑ x₀ : Fin n → F, (pX x₀).toReal *
          ∏ j : Fin r, (pX (x₀ + ∑ i : J, coeff j i • y i)).toReal)
    rw [h1, Fintype.card_coe]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x₀ _ ↦ ?_
    let eShift : (J → (Fin n → F)) ≃ (J → (Fin n → F)) :=
      Equiv.piCongrRight fun _ ↦ Equiv.addLeft x₀
    refine Fintype.sum_equiv eShift _ _ fun y ↦ congrArg _ (Finset.prod_congr rfl fun j _ ↦ ?_)
    congr 3
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [eShift]
  let α : ↥(Jᶜ) → F := fun j ↦ 1 - ∑ i : J, coeff j.1 i
  let β : ↥(Jᶜ) → (J → F) := fun j ↦ coeff j.1
  have hprod_split : ∀ (x₀ : Fin n → F) (u : J → (Fin n → F)),
      (∏ j : Fin r, (pX (x₀ + ∑ i : J, coeff j i • (u i - x₀))).toReal) =
        (∏ i : J, (pX (u i)).toReal) *
          ∏ j : ↥(Jᶜ), (pX (α j • x₀ + ∑ i : J, β j i • u i)).toReal := fun x₀ u ↦ by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin r ↦ j ∈ J)]
    congr 1
    · refine Finset.prod_bij (fun j hj ↦ (⟨j, (Finset.mem_filter.mp hj).2⟩ : J))
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Subtype.ext_iff.mp h)
        (fun i _ ↦ ⟨i.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩, rfl⟩) fun j hj ↦ ?_
      have hjJ : j ∈ J := (Finset.mem_filter.mp hj).2
      have hc_eq : (∑ i : J, coeff j i • (u i - x₀)) = u ⟨j, hjJ⟩ - x₀ := by
        dsimp [coeff]
        rw [dite_eq_left hjJ, Finset.sum_eq_single ⟨j, hjJ⟩]
        · simp
        · intro i _ hi
          rw [Pi.single_eq_of_ne hi, zero_smul]
        · intro h
          exact False.elim (h (Finset.mem_univ _))
      rw [hc_eq, add_sub_cancel]
    · refine Finset.prod_bij
        (fun j hj ↦ (⟨j, Finset.mem_compl.mpr (Finset.mem_filter.mp hj).2⟩ : ↥(Jᶜ)))
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Subtype.ext_iff.mp h)
        (fun j _ ↦ ⟨j.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_compl.mp j.2⟩, rfl⟩)
        fun j _ ↦ ?_
      congr 2
      simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
      rw [sub_smul, one_smul]
      abel
  rw [← hJd, havg_eq]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) _)
  have hsum_split :
      (∑ x₀ : Fin n → F, ∑ u : J → (Fin n → F),
        (pX x₀).toReal * ∏ j : Fin r, (pX (x₀ + ∑ i : J, coeff j i • (u i - x₀))).toReal) =
      ∑ x₀ : Fin n → F, ∑ u : J → (Fin n → F),
        (pX x₀).toReal * (∏ i : J, (pX (u i)).toReal) *
          ∏ j : ↥(Jᶜ), (pX (α j • x₀ + ∑ i : J, β j i • u i)).toReal :=
    Finset.sum_congr rfl fun x₀ _ ↦ Finset.sum_congr rfl fun u _ ↦ by
      rw [hprod_split x₀ u, mul_assoc]
  rw [hsum_split]
  exact sum_prod_compl_le pX J α β fun j ↦ sub_add_cancel 1 (∑ i : J, coeff j.1 i)

private lemma avg_stratum_le {F : Type*} [Field F] [Fintype F]
    {n m p : ℕ} (hp : 2 ≤ p) {ε : ℝ} (hε : 0 < ε) (pX : PMF (Fin n → F))
    (hm : (n : ℝ) + (p : ℝ) + Real.logb (Fintype.card F) (1 / ε) -
      renyiEntropyBase (Fintype.card F) (ENNReal.ofReal p) pX ≤ (m : ℝ))
    {d : ℕ} (hd : d ∈ Finset.range p) :
    ((Fintype.card F : ℝ) ^ ((p - 1) * n) * (Fintype.card F : ℝ)⁻¹ ^ ((p - 1) * m)) *
      ∑ v ∈ spanDimFilter (F := F) (p - 1) m d, avgMatrixProd pX v ≤
      ((p - 1).choose d : ℝ) * ε ^ ((p - 1) - d) := by
  set q : ℝ := (Fintype.card F : ℝ)
  have hq_gt1 : 1 < q := Nat.one_lt_cast.mpr Fintype.one_lt_card
  have hq_pos : 0 < q := zero_lt_one.trans hq_gt1
  set r : ℕ := p - 1
  have hrp : r + 1 = p := Nat.sub_add_cancel (by omega : 1 ≤ p)
  have hdp : d < p := Finset.mem_range.mp hd
  have hdr : d ≤ r := by omega
  set Sp : ℝ := ∑ x : Fin n → F, (pX x).toReal ^ (p : ℝ)
  obtain ⟨x₀, hx₀⟩ := pX.support_nonempty
  have hSp_pos : 0 < Sp := by
    have hx₀_pos : 0 < (pX x₀).toReal :=
      ENNReal.toReal_pos ((pX.mem_support_iff x₀).mp hx₀) (pX.apply_ne_top x₀)
    exact (Real.rpow_pos_of_pos hx₀_pos p).trans_le
      (Finset.single_le_sum (fun _ _ ↦ Real.rpow_nonneg ENNReal.toReal_nonneg p)
        (Finset.mem_univ x₀))
  have hH_eq : renyiEntropyBase q (ENNReal.ofReal p) pX =
      -((r : ℝ)⁻¹ * Real.logb q Sp) := by
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
    have hα0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
    have hα1 : ENNReal.ofReal p ≠ 1 :=
      (ENNReal.one_lt_ofReal.mpr (by exact_mod_cast (by omega : 1 < p))).ne'
    rw [renyiEntropyBase_fintype q hα0 hα1 ENNReal.ofReal_ne_top pX,
      ENNReal.toReal_ofReal hp_pos.le]
    have hr_cast : (r : ℝ) = (p : ℝ) - 1 := by
      dsimp [r]; rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
    rw [hr_cast, ← neg_mul, ← inv_neg, neg_sub]
  have hinner_v : ∀ v ∈ spanDimFilter (F := F) r m d,
      avgMatrixProd pX v ≤ q⁻¹ ^ (d * n) * Sp ^ (((r - d : ℕ) : ℝ) / (r : ℝ)) := fun v hv ↦ by
    rw [mem_spanDimFilter] at hv
    have hle := avg_matrix_prod_le_of_span pX v
    rw [hv, hrp] at hle
    exact hle
  have hcard_v : ((spanDimFilter (F := F) r m d).card : ℝ) ≤
      (r.choose d : ℝ) * q ^ (d * m + d * (r - d)) := by
    have hc : ((spanDimFilter (F := F) r m d).card : ℝ) ≤
        ((r.choose d * Fintype.card F ^ (d * m + d * (r - d)) : ℕ) : ℝ) :=
      Nat.cast_le.mpr (card_filter_finrank_span_le (F := F) r m d)
    push_cast at hc
    exact hc
  have hsum_v :
      (∑ v ∈ spanDimFilter (F := F) r m d, avgMatrixProd pX v) ≤
        (r.choose d : ℝ) * q ^ (d * m + d * (r - d)) *
          (q⁻¹ ^ (d * n) * Sp ^ (((r - d : ℕ) : ℝ) / (r : ℝ))) := by
    have h1 := Finset.sum_le_sum hinner_v
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right hcard_v
      (mul_nonneg (pow_nonneg (inv_nonneg.mpr hq_pos.le) _)
        (Real.rpow_nonneg hSp_pos.le _)))
  have hq_exp :
      (q ^ (r * n) * q⁻¹ ^ (r * m)) * (q ^ (d * m + d * (r - d)) * q⁻¹ ^ (d * n)) =
        q ^ (((r - d : ℕ) : ℝ) * ((n : ℝ) + (d : ℝ) - (m : ℝ))) := by
    have hrd_cast : ((r - d : ℕ) : ℝ) = (r : ℝ) - (d : ℝ) := Nat.cast_sub hdr
    rw [← Real.rpow_natCast q (r * n), ← Real.rpow_natCast q⁻¹ (r * m),
      ← Real.rpow_natCast q (d * m + d * (r - d)), ← Real.rpow_natCast q⁻¹ (d * n),
      Real.inv_rpow hq_pos.le, Real.inv_rpow hq_pos.le,
      ← Real.rpow_neg hq_pos.le, ← Real.rpow_neg hq_pos.le,
      ← Real.rpow_add hq_pos, ← Real.rpow_add hq_pos, ← Real.rpow_add hq_pos]
    congr 1
    push_cast
    rw [hrd_cast]
    ring
  have hexp_le :
      ((r - d : ℕ) : ℝ) * ((n : ℝ) + (d : ℝ) - (m : ℝ)) ≤
        ((r - d : ℕ) : ℝ) * Real.logb q ε -
          (((r - d : ℕ) : ℝ) / (r : ℝ)) * Real.logb q Sp := by
    have hd_le_p : (d : ℝ) ≤ (p : ℝ) := by exact_mod_cast hdp.le
    have hndm : (n : ℝ) + (d : ℝ) - (m : ℝ) ≤
        Real.logb q ε - (r : ℝ)⁻¹ * Real.logb q Sp := by
      rw [hH_eq, one_div, Real.logb_inv] at hm
      linarith
    exact (mul_le_mul_of_nonneg_left hndm (Nat.cast_nonneg _)).trans_eq (by ring)
  have hq_rpow_le :
      q ^ (((r - d : ℕ) : ℝ) * ((n : ℝ) + (d : ℝ) - (m : ℝ))) *
          Sp ^ (((r - d : ℕ) : ℝ) / (r : ℝ)) ≤
        ε ^ (r - d) := by
    have h1 := Real.rpow_le_rpow_of_exponent_le hq_gt1.le hexp_le
    have hrhs_eq :
        q ^ (((r - d : ℕ) : ℝ) * Real.logb q ε -
            (((r - d : ℕ) : ℝ) / (r : ℝ)) * Real.logb q Sp) =
          ε ^ (r - d) * Sp ^ (-(((r - d : ℕ) : ℝ) / (r : ℝ))) := by
      rw [sub_eq_add_neg, Real.rpow_add hq_pos,
        mul_comm ((r - d : ℕ) : ℝ) (Real.logb q ε), Real.rpow_mul hq_pos.le,
        Real.rpow_logb hq_pos hq_gt1.ne' hε, Real.rpow_natCast,
        ← neg_mul, mul_comm (-(((r - d : ℕ) : ℝ) / (r : ℝ))) (Real.logb q Sp),
        Real.rpow_mul hq_pos.le, Real.rpow_logb hq_pos hq_gt1.ne' hSp_pos]
    rw [hrhs_eq] at h1
    have hmul := mul_le_mul_of_nonneg_right h1
      (Real.rpow_nonneg hSp_pos.le (((r - d : ℕ) : ℝ) / (r : ℝ)))
    refine hmul.trans_eq ?_
    rw [mul_assoc, ← Real.rpow_add hSp_pos, neg_add_cancel, Real.rpow_zero, mul_one]
  calc
    (q ^ (r * n) * q⁻¹ ^ (r * m)) * ∑ v ∈ spanDimFilter (F := F) r m d, avgMatrixProd pX v
        ≤ (q ^ (r * n) * q⁻¹ ^ (r * m)) *
            ((r.choose d : ℝ) * q ^ (d * m + d * (r - d)) *
              (q⁻¹ ^ (d * n) * Sp ^ (((r - d : ℕ) : ℝ) / (r : ℝ)))) :=
          mul_le_mul_of_nonneg_left hsum_v
            (mul_nonneg (pow_nonneg hq_pos.le _) (pow_nonneg (inv_nonneg.mpr hq_pos.le) _))
    _ = (r.choose d : ℝ) *
          ((q ^ (r * n) * q⁻¹ ^ (r * m)) * (q ^ (d * m + d * (r - d)) * q⁻¹ ^ (d * n)) *
            Sp ^ (((r - d : ℕ) : ℝ) / (r : ℝ))) := by ring
    _ = (r.choose d : ℝ) *
          (q ^ (((r - d : ℕ) : ℝ) * ((n : ℝ) + (d : ℝ) - (m : ℝ))) *
            Sp ^ (((r - d : ℕ) : ℝ) / (r : ℝ))) := by rw [hq_exp]
    _ ≤ (r.choose d : ℝ) * ε ^ (r - d) :=
          mul_le_mul_of_nonneg_left hq_rpow_le (Nat.cast_nonneg _)

/-- **Pathegama–Barg random linear code smoothing bound ($p$-th moment)**: for a finite field
`F` of cardinality `q`, natural numbers `n, m` and `p ≥ 2`, `ε > 0`, and `pX : PMF (Fin n → F)`, if
$m \ge n + p + \log_q(1/\varepsilon) - H_p^{(q)}(p_X)$, then
$\mathbb{E}_G[\mathbb{V}_p(\mathcal{H}(p_X, G), U_{F^n})^p] \le
2^{p - 1}((1 + \varepsilon)^p - 1)$. -/
theorem avg_pVarDist_pow_linearHashPMF_le {F : Type*} [Field F] [Fintype F]
    {n m p : ℕ} (hp : 2 ≤ p) {ε : ℝ} (hε : 0 < ε) (pX : PMF (Fin n → F))
    (hm : (n : ℝ) + (p : ℝ) + Real.logb (Fintype.card F) (1 / ε) -
      renyiEntropyBase (Fintype.card F) (ENNReal.ofReal p) pX ≤ (m : ℝ)) :
    (Fintype.card (Matrix (Fin m) (Fin n) F) : ℝ)⁻¹ *
      ∑ G : Matrix (Fin m) (Fin n) F,
        pVarDist p (linearHashPMF pX G) (PMF.uniformFintype (Fin n → F)) ^ p ≤
      (2 : ℝ) ^ (p - 1) * ((1 + ε) ^ p - 1) := by
  set q : ℝ := (Fintype.card F : ℝ)
  set r : ℕ := p - 1
  have hrp : r + 1 = p := Nat.sub_add_cancel (by omega : 1 ≤ p)
  have havg_sum_pow :
      (Fintype.card (Fin n → F) : ℝ) ^ (p - 1) *
          ((Fintype.card (Matrix (Fin m) (Fin n) F) : ℝ)⁻¹ *
            ∑ G : Matrix (Fin m) (Fin n) F,
              ∑ xTilde : Fin n → F, (linearHashPMF pX G xTilde).toReal ^ p) ≤
        (1 + ε) ^ p := by
    have hcard_Fn : (Fintype.card (Fin n → F) : ℝ) ^ (p - 1) = q ^ (r * n) := by
      rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, ← pow_mul, mul_comm n r]
    have hexp_G :
        (Fintype.card (Matrix (Fin m) (Fin n) F) : ℝ)⁻¹ *
            ∑ G : Matrix (Fin m) (Fin n) F,
              ∑ xTilde : Fin n → F, (linearHashPMF pX G xTilde).toReal ^ p =
          q⁻¹ ^ (r * m) * ∑ v : Fin r → (Fin m → F), avgMatrixProd pX v := by
      simp_rw [sum_linearHashPMF_pow_eq hp pX, ← Finset.mul_sum]
      rw [mul_left_comm]
      congr 1
      dsimp [avgMatrixProd]
      rw [← Finset.mul_sum, Finset.sum_comm, Finset.mul_sum]
    have hmaps : ∀ v ∈ (Finset.univ : Finset (Fin r → (Fin m → F))),
        Module.finrank F (Submodule.span F (Set.range v)) ∈ Finset.range p := fun v _ ↦ by
      rw [Finset.mem_range]
      have hle : Module.finrank F (Submodule.span F (Set.range v)) ≤ r := by
        simpa [Set.finrank, Fintype.card_fin] using finrank_range_le_card v
      omega
    have hfib :
        (∑ v : Fin r → (Fin m → F), avgMatrixProd pX v) =
          ∑ d ∈ Finset.range p, ∑ v ∈ spanDimFilter (F := F) r m d, avgMatrixProd pX v := by
      classical
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      refine Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext v
      simp [mem_spanDimFilter]
    rw [hcard_Fn, hexp_G, hfib, ← mul_assoc, Finset.mul_sum]
    calc
      ∑ d ∈ Finset.range p,
          (q ^ (r * n) * q⁻¹ ^ (r * m)) *
            ∑ v ∈ spanDimFilter (F := F) r m d, avgMatrixProd pX v
          ≤ ∑ d ∈ Finset.range p, (r.choose d : ℝ) * ε ^ (r - d) :=
            Finset.sum_le_sum fun d hd ↦ avg_stratum_le hp hε pX hm hd
      _ = (1 + ε) ^ r := by rw [← hrp, add_pow 1 ε r]; simp [mul_comm]
      _ ≤ (1 + ε) ^ p := pow_le_pow_right₀ (by linarith) (Nat.sub_le p 1)
  have hpVar_G : ∀ G : Matrix (Fin m) (Fin n) F,
      pVarDist p (linearHashPMF pX G) (PMF.uniformFintype (Fin n → F)) ^ p ≤
        2 ^ (p - 1) * ((Fintype.card (Fin n → F) : ℝ) ^ (p - 1) *
          (∑ xTilde : Fin n → F, (linearHashPMF pX G xTilde).toReal ^ p) - 1) := fun G ↦
    pVarDist_pow_le_of_sum_pow hp (linearHashPMF pX G)
  have hM_pos : 0 < (Fintype.card (Matrix (Fin m) (Fin n) F) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  calc
    (Fintype.card (Matrix (Fin m) (Fin n) F) : ℝ)⁻¹ *
        ∑ G : Matrix (Fin m) (Fin n) F,
          pVarDist p (linearHashPMF pX G) (PMF.uniformFintype (Fin n → F)) ^ p
        ≤ (Fintype.card (Matrix (Fin m) (Fin n) F) : ℝ)⁻¹ *
            ∑ G : Matrix (Fin m) (Fin n) F,
              2 ^ (p - 1) * ((Fintype.card (Fin n → F) : ℝ) ^ (p - 1) *
                (∑ xTilde : Fin n → F, (linearHashPMF pX G xTilde).toReal ^ p) - 1) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun G _ ↦ hpVar_G G)
            (inv_nonneg.mpr hM_pos.le)
    _ = 2 ^ (p - 1) *
          ((Fintype.card (Fin n → F) : ℝ) ^ (p - 1) *
            ((Fintype.card (Matrix (Fin m) (Fin n) F) : ℝ)⁻¹ *
              ∑ G : Matrix (Fin m) (Fin n) F,
                ∑ xTilde : Fin n → F, (linearHashPMF pX G xTilde).toReal ^ p) - 1) := by
          rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum,
            Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          field_simp [hM_pos.ne']
    _ ≤ 2 ^ (p - 1) * ((1 + ε) ^ p - 1) :=
          mul_le_mul_of_nonneg_left (sub_le_sub_right havg_sum_pow 1) (by positivity)

/-- **Pathegama–Barg random linear code smoothing bound (first moment)**: for a finite field
`F` of cardinality `q`, natural numbers `n, m` and `p ≥ 2`, `ε > 0`, and `pX : PMF (Fin n → F)`, if
$m \ge n + p + \log_q(1/\varepsilon) - H_p^{(q)}(p_X)$, then
$\mathbb{E}_G[\mathbb{V}_p(\mathcal{H}(p_X, G), U_{F^n})] \le
2^{\frac{p - 1}{p}} ((1 + \varepsilon)^p - 1)^{\frac{1}{p}}$. -/
theorem avg_pVarDist_linearHashPMF_le {F : Type*} [Field F] [Fintype F]
    {n m p : ℕ} (hp : 2 ≤ p) {ε : ℝ} (hε : 0 < ε) (pX : PMF (Fin n → F))
    (hm : (n : ℝ) + (p : ℝ) + Real.logb (Fintype.card F) (1 / ε) -
      renyiEntropyBase (Fintype.card F) (ENNReal.ofReal p) pX ≤ (m : ℝ)) :
    (Fintype.card (Matrix (Fin m) (Fin n) F) : ℝ)⁻¹ *
      ∑ G : Matrix (Fin m) (Fin n) F,
        pVarDist p (linearHashPMF pX G) (PMF.uniformFintype (Fin n → F)) ≤
      (2 : ℝ) ^ (((p : ℝ) - 1) / (p : ℝ)) * ((1 + ε) ^ p - 1) ^ ((p : ℝ)⁻¹) := by
  let M := Matrix (Fin m) (Fin n) F
  have hM_pos : (0 : ℝ) < Fintype.card M := Nat.cast_pos.mpr Fintype.card_pos
  have hM_ne : (Fintype.card M : ℝ) ≠ 0 := hM_pos.ne'
  let f : M → ℝ := fun G ↦ pVarDist p (linearHashPMF pX G) (PMF.uniformFintype (Fin n → F))
  have hw_nn : ∀ _G ∈ (Finset.univ : Finset M), (0 : ℝ) ≤ (Fintype.card M : ℝ)⁻¹ := fun _ _ ↦
    inv_nonneg.mpr hM_pos.le
  have hw_sum : ∑ _G ∈ (Finset.univ : Finset M), (Fintype.card M : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hM_ne]
  have hf_nn : ∀ G ∈ (Finset.univ : Finset M), 0 ≤ f G := fun G _ ↦ pVarDist_nonneg _ _ _
  have hjensen := Real.pow_arith_mean_le_arith_mean_pow Finset.univ
    (fun _ ↦ (Fintype.card M : ℝ)⁻¹) f hw_nn hw_sum hf_nn p
  simp_rw [← Finset.mul_sum] at hjensen
  have hpow_le : ((Fintype.card M : ℝ)⁻¹ * ∑ G : M, f G) ^ p ≤
      (2 : ℝ) ^ (p - 1) * ((1 + ε) ^ p - 1) :=
    hjensen.trans (avg_pVarDist_pow_linearHashPMF_le hp hε pX hm)
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
  have havg_nn : 0 ≤ (Fintype.card M : ℝ)⁻¹ * ∑ G : M, f G :=
    mul_nonneg (inv_nonneg.mpr hM_pos.le) (Finset.sum_nonneg fun G _ ↦ pVarDist_nonneg _ _ _)
  have hrpow := Real.rpow_le_rpow (pow_nonneg havg_nn p) hpow_le (inv_nonneg.mpr hp_pos.le)
  have hlhs : (((Fintype.card M : ℝ)⁻¹ * ∑ G : M, f G) ^ p) ^ ((p : ℝ)⁻¹) =
      (Fintype.card M : ℝ)⁻¹ * ∑ G : M, f G := by
    rw [← Real.rpow_natCast _ p, ← Real.rpow_mul havg_nn, mul_inv_cancel₀ hp_pos.ne', Real.rpow_one]
  have h1eps_nn : 0 ≤ (1 + ε) ^ p - 1 := sub_nonneg.mpr (one_le_pow₀ (by linarith))
  have hrhs : ((2 : ℝ) ^ (p - 1) * ((1 + ε) ^ p - 1)) ^ ((p : ℝ)⁻¹) =
      (2 : ℝ) ^ (((p : ℝ) - 1) / (p : ℝ)) * ((1 + ε) ^ p - 1) ^ ((p : ℝ)⁻¹) := by
    rw [Real.mul_rpow (by positivity) h1eps_nn]
    congr 1
    rw [← Real.rpow_natCast (2 : ℝ) (p - 1), ← Real.rpow_mul (by norm_num),
      Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one, div_eq_mul_inv]
  rw [hlhs, hrhs] at hrpow
  exact hrpow

/-- **Conditional Pathegama–Barg random linear code smoothing bound ($p$-th moment)**: for any
coordinate subset `R : Finset (Fin n)` and supported outcome `z ∈ (marginalPMF pX R).support`,
if $m \ge n + p + \log_q(1/\varepsilon) - H_p^{(q)}(X \mid X_R = z)$, then
$\mathbb{E}_G[\mathbb{V}_p(\mathcal{H}(p_{X \mid X_R = z}, G), U_{F^n})^p] \le
2^{p - 1}((1 + \varepsilon)^p - 1)$. -/
theorem avg_pVarDist_pow_linearHashPMF_condSlicePMF_le {F : Type*} [Field F] [Fintype F]
    {n m p : ℕ} (hp : 2 ≤ p) {ε : ℝ} (hε : 0 < ε) (pX : PMF (Fin n → F))
    (R : Finset (Fin n)) (z : R → F) (hz : z ∈ (marginalPMF pX R).support)
    (hm : (n : ℝ) + (p : ℝ) + Real.logb (Fintype.card F) (1 / ε) -
      renyiEntropyBase (Fintype.card F) (ENNReal.ofReal p) (condSlicePMF pX R z hz) ≤
      (m : ℝ)) :
    (Fintype.card (Matrix (Fin m) (Fin n) F) : ℝ)⁻¹ *
      ∑ G : Matrix (Fin m) (Fin n) F,
        pVarDist p (linearHashPMF (condSlicePMF pX R z hz) G)
          (PMF.uniformFintype (Fin n → F)) ^ p ≤
      (2 : ℝ) ^ (p - 1) * ((1 + ε) ^ p - 1) :=
  avg_pVarDist_pow_linearHashPMF_le hp hε (condSlicePMF pX R z hz) hm

/-- **Conditional Pathegama–Barg random linear code smoothing bound (first moment)**: for any
coordinate subset `R : Finset (Fin n)` and supported outcome `z ∈ (marginalPMF pX R).support`,
if $m \ge n + p + \log_q(1/\varepsilon) - H_p^{(q)}(X \mid X_R = z)$, then
$\mathbb{E}_G[\mathbb{V}_p(\mathcal{H}(p_{X \mid X_R = z}, G), U_{F^n})] \le
2^{\frac{p - 1}{p}} ((1 + \varepsilon)^p - 1)^{\frac{1}{p}}$. -/
theorem avg_pVarDist_linearHashPMF_condSlicePMF_le {F : Type*} [Field F] [Fintype F]
    {n m p : ℕ} (hp : 2 ≤ p) {ε : ℝ} (hε : 0 < ε) (pX : PMF (Fin n → F))
    (R : Finset (Fin n)) (z : R → F) (hz : z ∈ (marginalPMF pX R).support)
    (hm : (n : ℝ) + (p : ℝ) + Real.logb (Fintype.card F) (1 / ε) -
      renyiEntropyBase (Fintype.card F) (ENNReal.ofReal p) (condSlicePMF pX R z hz) ≤
      (m : ℝ)) :
    (Fintype.card (Matrix (Fin m) (Fin n) F) : ℝ)⁻¹ *
      ∑ G : Matrix (Fin m) (Fin n) F,
        pVarDist p (linearHashPMF (condSlicePMF pX R z hz) G)
          (PMF.uniformFintype (Fin n → F)) ≤
      (2 : ℝ) ^ (((p : ℝ) - 1) / (p : ℝ)) * ((1 + ε) ^ p - 1) ^ ((p : ℝ)⁻¹) :=
  avg_pVarDist_linearHashPMF_le hp hε (condSlicePMF pX R z hz) hm

/-- **Markov tail and good-fraction bounds**: for a nonnegative function `f : Ω → ℝ` on a finite
nonempty type `Ω` with average at most `B > 0` and any `c > 0`, the fraction of elements with
`c * B < f ω` is at most `c⁻¹`, and the fraction with `f ω ≤ c * B` is at least `1 - c⁻¹`. -/
theorem prob_lt_of_avg_le {Ω : Type*} [Fintype Ω] [Nonempty Ω] (f : Ω → ℝ)
    (hf : ∀ ω : Ω, 0 ≤ f ω) {B c : ℝ} (hB : 0 < B) (hc : 0 < c)
    (havg : (Fintype.card Ω : ℝ)⁻¹ * ∑ ω : Ω, f ω ≤ B) :
    ((Finset.univ.filter fun ω : Ω ↦ c * B < f ω).card : ℝ) / (Fintype.card Ω : ℝ) ≤ c⁻¹ ∧
      1 - c⁻¹ ≤
        ((Finset.univ.filter fun ω : Ω ↦ f ω ≤ c * B).card : ℝ) / (Fintype.card Ω : ℝ) := by
  have hN_pos : (0 : ℝ) < Fintype.card Ω := Nat.cast_pos.mpr Fintype.card_pos
  have hN_ne : (Fintype.card Ω : ℝ) ≠ 0 := hN_pos.ne'
  set S_gt := Finset.univ.filter fun ω : Ω ↦ c * B < f ω
  set S_le := Finset.univ.filter fun ω : Ω ↦ f ω ≤ c * B
  have hsum_tot : ∑ ω : Ω, f ω ≤ (Fintype.card Ω : ℝ) * B := by
    have hmul := mul_le_mul_of_nonneg_left havg hN_pos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hN_ne, one_mul] at hmul
  have htail : (S_gt.card : ℝ) * (c * B) ≤ (Fintype.card Ω : ℝ) * B := by
    calc
      (S_gt.card : ℝ) * (c * B)
          = ∑ _ω ∈ S_gt, c * B := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ ω ∈ S_gt, f ω := Finset.sum_le_sum fun ω hω ↦ le_of_lt (Finset.mem_filter.mp hω).2
      _ ≤ ∑ ω : Ω, f ω := Finset.sum_le_univ_sum_of_nonneg hf
      _ ≤ (Fintype.card Ω : ℝ) * B := hsum_tot
  have hprob_gt : (S_gt.card : ℝ) / (Fintype.card Ω : ℝ) ≤ c⁻¹ := by
    have hcB_pos : 0 < c * B := mul_pos hc hB
    rw [div_le_iff₀ hN_pos]
    calc
      (S_gt.card : ℝ) ≤ ((Fintype.card Ω : ℝ) * B) / (c * B) := (le_div_iff₀ hcB_pos).mpr htail
      _ = c⁻¹ * (Fintype.card Ω : ℝ) := by field_simp [hB.ne', hc.ne']
  have hcard_sum : (S_gt.card : ℝ) + (S_le.card : ℝ) = (Fintype.card Ω : ℝ) := by
    have hfilt : S_le = Finset.univ.filter fun ω : Ω ↦ ¬ (c * B < f ω) := by ext ω; simp [S_le]
    rw [hfilt]
    exact_mod_cast Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset Ω)) (p := fun ω : Ω ↦ c * B < f ω)
  have hprob_le : 1 - c⁻¹ ≤ (S_le.card : ℝ) / (Fintype.card Ω : ℝ) := by
    have hsum_div :
        (S_gt.card : ℝ) / (Fintype.card Ω : ℝ) + (S_le.card : ℝ) / (Fintype.card Ω : ℝ) = 1 := by
      rw [← add_div, hcard_sum, div_self hN_ne]
    linarith
  exact ⟨hprob_gt, hprob_le⟩

/-- **Existence of a smoothing generator matrix**: under the entropy threshold
$m \ge n + p + \log_q(1/\varepsilon) - H_p^{(q)}(p_X)$, there exists a generator matrix
`G : Matrix (Fin m) (Fin n) F` achieving
$\mathbb{V}_p(\mathcal{H}(p_X, G), U_{F^n}) \le
2^{\frac{p - 1}{p}} ((1 + \varepsilon)^p - 1)^{\frac{1}{p}}$. -/
theorem exists_linearHashPMF_pVarDist_le {F : Type*} [Field F] [Fintype F]
    {n m p : ℕ} (hp : 2 ≤ p) {ε : ℝ} (hε : 0 < ε) (pX : PMF (Fin n → F))
    (hm : (n : ℝ) + (p : ℝ) + Real.logb (Fintype.card F) (1 / ε) -
      renyiEntropyBase (Fintype.card F) (ENNReal.ofReal p) pX ≤ (m : ℝ)) :
    ∃ G : Matrix (Fin m) (Fin n) F,
      pVarDist p (linearHashPMF pX G) (PMF.uniformFintype (Fin n → F)) ≤
        (2 : ℝ) ^ (((p : ℝ) - 1) / (p : ℝ)) * ((1 + ε) ^ p - 1) ^ ((p : ℝ)⁻¹) := by
  let M := Matrix (Fin m) (Fin n) F
  set B : ℝ := (2 : ℝ) ^ (((p : ℝ) - 1) / (p : ℝ)) * ((1 + ε) ^ p - 1) ^ ((p : ℝ)⁻¹)
  have havg := avg_pVarDist_linearHashPMF_le hp hε pX hm
  by_contra hnot
  push Not at hnot
  have hN_pos : (0 : ℝ) < Fintype.card M := Nat.cast_pos.mpr Fintype.card_pos
  have hsum_gt : (Fintype.card M : ℝ) * B <
      ∑ G : M, pVarDist p (linearHashPMF pX G) (PMF.uniformFintype (Fin n → F)) := by
    have hlt := Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty (α := M)) (fun G _ ↦ hnot G)
    simpa [nsmul_eq_mul] using hlt
  have havg_gt : B < (Fintype.card M : ℝ)⁻¹ *
      ∑ G : M, pVarDist p (linearHashPMF pX G) (PMF.uniformFintype (Fin n → F)) := by
    rw [lt_inv_mul_iff₀ hN_pos]; linarith
  linarith

end RandomLinearCodeSmoothing

section Witnesses

private def finTwoZModTwoEquiv : (Fin 2 → ZMod 2) ≃ ZMod 2 × ZMod 2 where
  toFun x := (x 0, x 1)
  invFun t i := if i.1 = 0 then t.1 else t.2
  left_inv x := funext fun i ↦ by fin_cases i <;> rfl
  right_inv
    | (_, _) => rfl

private lemma sum_finTwoZModTwo {M : Type*} [AddCommMonoid M] (f : (Fin 2 → ZMod 2) → M) :
    (∑ x : Fin 2 → ZMod 2, f x) =
      f (finTwoZModTwoEquiv.symm (0, 0)) + f (finTwoZModTwoEquiv.symm (0, 1)) +
      (f (finTwoZModTwoEquiv.symm (1, 0)) + f (finTwoZModTwoEquiv.symm (1, 1))) := by
  rw [Fintype.sum_equiv finTwoZModTwoEquiv _
    (fun t ↦ f (finTwoZModTwoEquiv.symm t)) (fun x ↦ by simp)]
  have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  have hsum2 : ∀ g : ZMod 2 → M, ∑ a : ZMod 2, g a = g 0 + g 1 := fun g ↦ by
    rw [huniv, Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1)]
  simp only [Fintype.sum_prod_type, hsum2]

/-- **Positive witness on `Fin 2 → ZMod 2` (`p = 2, ε = 1 / 2, m = 4`)**: exhibits a non-uniform
distribution `pX` on `Fin 2 → ZMod 2` with `H_2^(2)(pX) = 1`, verifying the entropy threshold
`2 + 2 + log_2(1 / (1 / 2)) - H_2^(2)(pX) ≤ 4` and the resulting random-generator expectation and
existence smoothing bounds. -/
private theorem exists_fin_two_zmod_two_lhs_smoothing_witness :
    ∃ pX : PMF (Fin 2 → ZMod 2),
      pX ≠ PMF.uniformFintype (Fin 2 → ZMod 2) ∧
      renyiEntropyBase (Fintype.card (ZMod 2)) (ENNReal.ofReal 2) pX = 1 ∧
      ((2 : ℝ) + (2 : ℝ) + Real.logb (Fintype.card (ZMod 2)) (1 / (1 / 2 : ℝ)) -
        renyiEntropyBase (Fintype.card (ZMod 2)) (ENNReal.ofReal 2) pX ≤ (4 : ℝ)) ∧
      ((Fintype.card (Matrix (Fin 4) (Fin 2) (ZMod 2)) : ℝ)⁻¹ *
        ∑ G : Matrix (Fin 4) (Fin 2) (ZMod 2),
          pVarDist 2 (linearHashPMF pX G) (PMF.uniformFintype (Fin 2 → ZMod 2)) ≤
        (2 : ℝ) ^ (((2 : ℝ) - 1) / (2 : ℝ)) * ((1 + (1 / 2 : ℝ)) ^ 2 - 1) ^ ((2 : ℝ)⁻¹)) ∧
      ∃ G : Matrix (Fin 4) (Fin 2) (ZMod 2),
        pVarDist 2 (linearHashPMF pX G) (PMF.uniformFintype (Fin 2 → ZMod 2)) ≤
          (2 : ℝ) ^ (((2 : ℝ) - 1) / (2 : ℝ)) * ((1 + (1 / 2 : ℝ)) ^ 2 - 1) ^ ((2 : ℝ)⁻¹) := by
  let w : (Fin 2 → ZMod 2) → ℝ≥0∞ := fun x ↦ if x 0 = 0 then ENNReal.ofReal (1 / 2) else 0
  have hw_sum : ∑ x : Fin 2 → ZMod 2, w x = 1 := by
    refine (sum_finTwoZModTwo w).trans ?_
    dsimp [w, finTwoZModTwoEquiv]; norm_num
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
  let pX : PMF (Fin 2 → ZMod 2) := PMF.ofFintype w hw_sum
  have hpX_apply : ∀ x, pX x = w x := fun _ ↦ rfl
  have hne_unif : pX ≠ PMF.uniformFintype (Fin 2 → ZMod 2) := by
    intro h
    have h0 := congrArg (fun p : PMF (Fin 2 → ZMod 2) ↦ (p 0).toReal) h
    rw [hpX_apply, PMF.uniformFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      Fintype.card_fun, Fintype.card_fin, ZMod.card] at h0
    dsimp [w] at h0; norm_num at h0
  have hpX_rpow : ∑ x : Fin 2 → ZMod 2, (pX x).toReal ^ (2 : ℝ) = 1 / 2 := by
    refine (sum_finTwoZModTwo fun x ↦ (pX x).toReal ^ (2 : ℝ)).trans ?_
    simp only [hpX_apply]; dsimp [w, finTwoZModTwoEquiv]; norm_num
  have hH2 : renyiEntropyBase (Fintype.card (ZMod 2)) (ENNReal.ofReal 2) pX = 1 := by
    rw [renyiEntropyBase_fintype _ (by norm_num) (by norm_num) ENNReal.ofReal_ne_top pX]
    simp only [ZMod.card, Nat.cast_ofNat, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 2),
      hpX_rpow]
    norm_num
    rw [one_div, Real.logb_inv, Real.logb_self_eq_one one_lt_two]; norm_num
  have hthresh : (2 : ℝ) + (2 : ℝ) + Real.logb (Fintype.card (ZMod 2)) (1 / (1 / 2 : ℝ)) -
      renyiEntropyBase (Fintype.card (ZMod 2)) (ENNReal.ofReal 2) pX ≤ (4 : ℝ) := by
    rw [hH2, ZMod.card, Nat.cast_ofNat]; norm_num
  have havg := avg_pVarDist_linearHashPMF_le (F := ZMod 2) (n := 2) (m := 4) (p := 2)
    le_rfl (by norm_num) pX hthresh
  obtain ⟨G, hG⟩ := exists_linearHashPMF_pVarDist_le (F := ZMod 2) (n := 2) (m := 4) (p := 2)
    le_rfl (by norm_num) pX hthresh
  exact ⟨pX, hne_unif, hH2, hthresh, havg, G, hG⟩

/-- **Sharpness witness on `Fin 2 → ZMod 2` (`m = 0`)**: for the deterministic distribution
`PMF.pure (0 : Fin 2 → ZMod 2)` (having `H_2^(2)(pX) = 0`) and any `0 × 2` generator matrix
`G : Matrix (Fin 0) (Fin 2) (ZMod 2)`, no smoothing occurs and
`pVarDist 2 (linearHashPMF (PMF.pure 0) G) (PMF.uniformFintype (Fin 2 → ZMod 2)) =
Real.sqrt 3 > 0`. -/
theorem forall_fin_two_zmod_two_pure_zero_pVarDist
    (G : Matrix (Fin 0) (Fin 2) (ZMod 2)) :
    pVarDist 2 (linearHashPMF (PMF.pure (0 : Fin 2 → ZMod 2)) G)
      (PMF.uniformFintype (Fin 2 → ZMod 2)) = Real.sqrt 3 ∧ 0 < Real.sqrt 3 := by
  let pX : PMF (Fin 2 → ZMod 2) := PMF.pure 0
  have hhash : ∀ xTilde : Fin 2 → ZMod 2,
      (linearHashPMF pX G xTilde).toReal = if xTilde = 0 then 1 else 0 := fun xTilde ↦ by
    have hzero : (∑ k : Fin 0 → ZMod 2, pX (xTilde - k ᵥ* G)) = pX xTilde := by simp
    rw [linearHashPMF_apply, hzero, ZMod.card]; norm_num
    by_cases hx : xTilde = 0 <;> simp [pX, hx]
  have hu : ∀ xTilde : Fin 2 → ZMod 2,
      (PMF.uniformFintype (Fin 2 → ZMod 2) xTilde).toReal = 1 / 4 := fun _ ↦ by
    rw [PMF.uniformFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      Fintype.card_fun, Fintype.card_fin, ZMod.card]; norm_num
  have hsum :
      (∑ xTilde : Fin 2 → ZMod 2,
        |(linearHashPMF pX G xTilde).toReal -
          (PMF.uniformFintype (Fin 2 → ZMod 2) xTilde).toReal| ^ (2 : ℝ)) = 3 / 4 := by
    refine (sum_finTwoZModTwo _).trans ?_
    simp_rw [hhash, hu]
    have h00 : finTwoZModTwoEquiv.symm (0, 0) = 0 := by ext i; fin_cases i <;> rfl
    have h01 : finTwoZModTwoEquiv.symm (0, 1) ≠ 0 := by
      intro h; have h1 := congrFun h 1; revert h1; decide
    have h10 : finTwoZModTwoEquiv.symm (1, 0) ≠ 0 := by
      intro h; have h0 := congrFun h 0; revert h0; decide
    have h11 : finTwoZModTwoEquiv.symm (1, 1) ≠ 0 := by
      intro h; have h0 := congrFun h 0; revert h0; decide
    rw [ite_eq_left h00, ite_eq_right h01, ite_eq_right h10, ite_eq_right h11]; norm_num
  have hpvar :
      pVarDist 2 (linearHashPMF pX G) (PMF.uniformFintype (Fin 2 → ZMod 2)) = Real.sqrt 3 := by
    rw [pVarDist_def, hsum, Fintype.card_fun, Fintype.card_fin, ZMod.card]; norm_num
    rw [← Real.sqrt_eq_rpow, show (3 / 16 : ℝ) = 3 / 4 ^ 2 by norm_num,
      Real.sqrt_div (by norm_num), Real.sqrt_sq (by norm_num)]; ring
  exact ⟨hpvar, Real.sqrt_pos.mpr (by norm_num)⟩

end Witnesses

end PaperLib.InformationTheory
