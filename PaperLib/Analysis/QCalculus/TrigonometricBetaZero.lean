module

public import PaperLib.Analysis.QCalculus.TrigonometricBetaAnnulus
public import PaperLib.Analysis.QCalculus.TrigonometricBetaKernel
public import PaperLib.Analysis.QCalculus.VeryWellPoised

import PaperLib.Analysis.QCalculus.ThetaFourTerm

/-!
# Evaluation of the $S^2 \times S^1$ Trigonometric Beta Integral at Zero Flux Sum

This module evaluates the desingularized $S^2 \times S^1$ trigonometric beta bilateral contour
integral `QCalculus.trigBetaLHS` against its closed-form product `QCalculus.trigBetaDesingRHS`
whenever the discrete magnetic fluxes satisfy $\sum_{i=0}^{3} u_i = 0$, proved entirely under
standard Lean axioms.

The proof expands each contour summand into its simple-pole residue series via
`QCalculus.trigBetaKernelTerm_eq_tsum_residues`, reindexes the double sum over
$(y, n) \in \mathbb{Z} \times \mathbb{N}$ by the bijection
$(k, l) \mapsto (k - l + u_j, \min(k, l))$ onto $\mathbb{N} \times \mathbb{N}$, factors each
residue into a product of two independent non-terminating very-well-poised ${}_6\phi_5$ summands,
evaluates both series by `QCalculus.tsum_sixPhiFive_vwp`, reduces the four-term sum over
$j \in \mathrm{Fin}\, 4$ via `QCalculus.qTheta_fourTerm_sum`, and lifts from generic to arbitrary
balanced parameters by `QCalculus.trigBetaLHS_eq_desingRHS_of_generic`.

## Main declarations

* `QCalculus.trigBetaResidue_bijection_factorization`: factorization of each reindexed residue into
  the $(k, l) = (0, 0)$ prefactor and a product of two very-well-poised ${}_6\phi_5$ summands.
* `QCalculus.trigBetaLHS_eq_desingRHS_sum_zero_generic`: evaluation of `QCalculus.trigBetaLHS` at
  $\sum_i u_i = 0$ for generic balanced parameters.
* `QCalculus.trigBetaLHS_eq_desingRHS_sum_zero`: evaluation of `QCalculus.trigBetaLHS` at
  $\sum_i u_i = 0$ on the full balanced parameter domain.
-/

public section

open Filter Topology

namespace QCalculus

/-! ### Index Bijection and `Fin 4` Product Helpers -/

section IndexAndFinHelpers

private def residueIndexEquiv (uj : ℤ) : ℕ × ℕ ≃ ℤ × ℕ where
  toFun p := ((p.1 : ℤ) - (p.2 : ℤ) + uj, min p.1 p.2)
  invFun p := (p.2 + (p.1 - uj).toNat, p.2 + (uj - p.1).toNat)
  left_inv p := by ext <;> dsimp <;> omega
  right_inv p := by ext <;> dsimp <;> omega

private lemma exists_triple_erase (j : Fin 4) :
    ∃ i₀ i₁ i₂ : Fin 4,
      i₀ < i₁ ∧ i₁ < i₂ ∧ i₀ ≠ j ∧ i₁ ≠ j ∧ i₂ ≠ j ∧
      Finset.univ.erase j = {i₀, i₁, i₂} := by
  fin_cases j
  · exact ⟨1, 2, 3, by decide, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨0, 2, 3, by decide, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨0, 1, 3, by decide, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨0, 1, 2, by decide, by decide, by decide, by decide, by decide, by decide⟩

private lemma prod_erase_eq_triple {α : Type*} [CommMonoid α] {j i₀ i₁ i₂ : Fin 4}
    (h01 : i₀ < i₁) (h12 : i₁ < i₂) (herase : Finset.univ.erase j = {i₀, i₁, i₂})
    (f : Fin 4 → α) :
    ∏ i ∈ Finset.univ.erase j, f i = f i₀ * f i₁ * f i₂ := by
  have h02 : i₀ ≠ i₂ := (h01.trans h12).ne
  rw [herase, Finset.prod_insert (by simp [h01.ne, h02]),
    Finset.prod_insert (by simp [h12.ne]), Finset.prod_singleton, mul_assoc]

private lemma prod_univ_eq_quad {α : Type*} [CommMonoid α] {j i₀ i₁ i₂ : Fin 4}
    (h01 : i₀ < i₁) (h12 : i₁ < i₂) (herase : Finset.univ.erase j = {i₀, i₁, i₂})
    (f : Fin 4 → α) :
    ∏ i : Fin 4, f i = f j * f i₀ * f i₁ * f i₂ := by
  rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ j),
    prod_erase_eq_triple h01 h12 herase, ← mul_assoc, ← mul_assoc]

private lemma prod_pairs_erase_eq_triple {α : Type*} [CommMonoid α] {j i₀ i₁ i₂ : Fin 4}
    (h01 : i₀ < i₁) (h12 : i₁ < i₂) (herase : Finset.univ.erase j = {i₀, i₁, i₂})
    (g : Fin 4 → Fin 4 → α) :
    (∏ r ∈ Finset.univ.erase j, ∏ s ∈ (Finset.univ.erase j).filter (r < ·), g r s) =
      g i₀ i₁ * g i₀ i₂ * g i₁ i₂ := by
  have h02 : i₀ < i₂ := h01.trans h12
  rw [herase, Finset.prod_insert (by simp [h01.ne, h02.ne]),
    Finset.prod_insert (by simp [h12.ne]), Finset.prod_singleton]
  simp only [Finset.filter_insert, Finset.filter_singleton, lt_irrefl, h01, h02, h12,
    not_lt_of_gt h01, not_lt_of_gt h02, not_lt_of_gt h12, ↓reduceIte, Finset.prod_insert,
    Finset.mem_singleton, h12.ne, not_false_eq_true, Finset.prod_singleton, Finset.prod_empty,
    mul_one]

private lemma prod_Ioi_split {α : Type*} [CommMonoid α] (j : Fin 4) (g : Fin 4 → Fin 4 → α)
    (hsym : ∀ r s : Fin 4, g r s = g s r) :
    (∏ r : Fin 4, ∏ s ∈ Finset.Ioi r, g r s) =
      (∏ k ∈ Finset.univ.erase j, g j k) *
        (∏ r ∈ Finset.univ.erase j, ∏ s ∈ (Finset.univ.erase j).filter (r < ·), g r s) := by
  have hI : (∏ r : Fin 4, ∏ s ∈ Finset.Ioi r, g r s) =
      g 0 1 * g 0 2 * g 0 3 * g 1 2 * g 1 3 * g 2 3 := by
    rw [Fin.prod_univ_four, show Finset.Ioi (0 : Fin 4) = {1, 2, 3} by decide,
      show Finset.Ioi (1 : Fin 4) = {2, 3} by decide,
      show Finset.Ioi (2 : Fin 4) = {3} by decide, show Finset.Ioi (3 : Fin 4) = ∅ by decide]
    simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton, Finset.prod_singleton,
      Finset.prod_empty, Fin.reduceEq, or_self, not_false_eq_true, mul_one]
    ac_rfl
  have hcase : ∀ {j i₀ i₁ i₂ : Fin 4} (h01 : i₀ < i₁) (h12 : i₁ < i₂),
      Finset.univ.erase j = {i₀, i₁, i₂} →
      (∏ k ∈ Finset.univ.erase j, g j k) *
          (∏ r ∈ Finset.univ.erase j, ∏ s ∈ (Finset.univ.erase j).filter (r < ·), g r s) =
        g j i₀ * g j i₁ * g j i₂ * (g i₀ i₁ * g i₀ i₂ * g i₁ i₂) := fun h01 h12 he ↦ by
    rw [prod_erase_eq_triple h01 h12 he, prod_pairs_erase_eq_triple h01 h12 he]
  rw [hI]
  match j with
  | 0 => rw [hcase (by decide) (by decide) (by decide : Finset.univ.erase (0 : Fin 4) =
    {1, 2, 3})]; ac_rfl
  | 1 => rw [hcase (by decide) (by decide) (by decide : Finset.univ.erase (1 : Fin 4) =
    {0, 2, 3}), hsym 1 0]; ac_rfl
  | 2 => rw [hcase (by decide) (by decide) (by decide : Finset.univ.erase (2 : Fin 4) =
    {0, 1, 3}), hsym 2 0, hsym 2 1]; ac_rfl
  | 3 => rw [hcase (by decide) (by decide) (by decide : Finset.univ.erase (3 : Fin 4) =
    {0, 1, 2}), hsym 3 0, hsym 3 1, hsym 3 2]; ac_rfl

private lemma prod_zpow_fin4 {x : ℂ} (hx : x ≠ 0) (f : Fin 4 → ℤ) :
    (∏ i : Fin 4, x ^ f i) = x ^ (∑ i : Fin 4, f i) := by
  rw [Fin.prod_univ_four, Fin.sum_univ_four, zpow_add₀ hx, zpow_add₀ hx, zpow_add₀ hx]

private lemma norm_prod_fin4_lt_one {a : Fin 4 → ℂ} (ha : ∀ j : Fin 4, ‖a j‖ < 1) :
    ‖∏ i : Fin 4, a i‖ < 1 := by
  rw [norm_prod, Fin.prod_univ_four]
  have h0 := ha 0; have h1 := ha 1; have h2 := ha 2; have h3 := ha 3
  have h01 : ‖a 0‖ * ‖a 1‖ < 1 := by nlinarith [norm_nonneg (a 0), norm_nonneg (a 1)]
  have h012 : ‖a 0‖ * ‖a 1‖ * ‖a 2‖ < 1 := by
    nlinarith [norm_nonneg (a 2), mul_nonneg (norm_nonneg (a 0)) (norm_nonneg (a 1))]
  nlinarith [norm_nonneg (a 3),
    mul_nonneg (mul_nonneg (norm_nonneg (a 0)) (norm_nonneg (a 1))) (norm_nonneg (a 2))]

end IndexAndFinHelpers

/-! ### Shifted Parameters, Nonvanishing, and Finite $q$-Pochhammer Helpers -/

section GenericNonvanishing

private noncomputable def shiftParam (q : ℂ) (a : Fin 4 → ℂ) (u : Fin 4 → ℤ) (i : Fin 4) : ℂ :=
  a i * (q ^ (1 / 2 : ℂ)) ^ (u i)

private lemma shiftParam_ne_zero {q : ℂ} {a : Fin 4 → ℂ} (u : Fin 4 → ℤ)
    (hq0 : q ≠ 0) (ha0 : ∀ i : Fin 4, a i ≠ 0) (i : Fin 4) :
    shiftParam q a u i ≠ 0 :=
  mul_ne_zero (ha0 i) (zpow_ne_zero _ (cpow_half_ne_zero hq0))

private lemma prod_shiftParam_eq {q : ℂ} {a : Fin 4 → ℂ} {u : Fin 4 → ℤ}
    (hq0 : q ≠ 0) (hsum_u : ∑ i : Fin 4, u i = 0) :
    (∏ i : Fin 4, shiftParam q a u i) = ∏ i : Fin 4, a i := by
  simp only [shiftParam, Finset.prod_mul_distrib, prod_zpow_fin4 (cpow_half_ne_zero hq0),
    hsum_u, zpow_zero, mul_one]

private lemma shiftParam_mul_ne_zpow_q {q : ℂ} {a : Fin 4 → ℂ} (u : Fin 4 → ℤ)
    (hq0 : q ≠ 0) (hgen_mul : ∀ j k : Fin 4, ∀ m : ℤ, a j * a k ≠ (q ^ (1 / 2 : ℂ)) ^ m)
    (i j : Fin 4) (m : ℤ) :
    shiftParam q a u i * shiftParam q a u j ≠ q ^ m := by
  set s : ℂ := q ^ (1 / 2 : ℂ)
  have hs0 : s ≠ 0 := cpow_half_ne_zero hq0
  intro hEq
  apply hgen_mul i j (2 * m - u i - u j)
  have h1 : a i * a j * s ^ (u i + u j) = s ^ (2 * m) := by
    dsimp only [shiftParam] at hEq
    rw [cpow_half_two_mul, zpow_add₀ hs0]
    linear_combination hEq
  calc a i * a j = a i * a j * s ^ (u i + u j) * s ^ (-(u i + u j)) := by
        rw [mul_assoc, ← zpow_add₀ hs0, add_neg_cancel, zpow_zero, mul_one]
    _ = s ^ (2 * m) * s ^ (-(u i + u j)) := by rw [h1]
    _ = s ^ (2 * m - u i - u j) := by rw [← zpow_add₀ hs0]; congr 1; ring

private lemma shiftParam_div_ne_zpow_q {q : ℂ} {a : Fin 4 → ℂ} (u : Fin 4 → ℤ)
    (hq0 : q ≠ 0) (hgen_div : ∀ j k : Fin 4, j ≠ k → ∀ m : ℤ, a j / a k ≠ (q ^ (1 / 2 : ℂ)) ^ m)
    {i j : Fin 4} (hij : i ≠ j) (m : ℤ) :
    shiftParam q a u i / shiftParam q a u j ≠ q ^ m := by
  set s : ℂ := q ^ (1 / 2 : ℂ)
  have hs0 : s ≠ 0 := cpow_half_ne_zero hq0
  intro hEq
  apply hgen_div i j hij (2 * m - u i + u j)
  have h1 : (a i / a j) * s ^ (u i - u j) = s ^ (2 * m) := by
    rw [cpow_half_two_mul, zpow_sub₀ hs0, div_mul_div_comm]
    exact hEq
  calc a i / a j = (a i / a j) * s ^ (u i - u j) * s ^ (-(u i - u j)) := by
        rw [mul_assoc, ← zpow_add₀ hs0, add_neg_cancel, zpow_zero, mul_one]
    _ = s ^ (2 * m) * s ^ (-(u i - u j)) := by rw [h1]
    _ = s ^ (2 * m - u i + u j) := by rw [← zpow_add₀ hs0]; congr 1; ring

private lemma qPochhammerInf_mul_zpow_ne_zero {q w : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1)
    (hw : ∀ m : ℤ, w ≠ q ^ m) (r : ℤ) :
    TauCeti.qPochhammerInf (w * q ^ r) q ≠ 0 := by
  refine TauCeti.qPochhammerInf_ne_zero hq1 fun n hn ↦ hw (-(r + (n : ℤ))) ?_
  have h1 : w * q ^ (r + (n : ℤ)) = 1 := by
    rw [zpow_add₀ hq0, zpow_natCast, ← mul_assoc]; exact hn
  calc w = w * q ^ (r + (n : ℤ)) * q ^ (-(r + (n : ℤ))) := by
        rw [mul_assoc, ← zpow_add₀ hq0, add_neg_cancel, zpow_zero, mul_one]
    _ = q ^ (-(r + (n : ℤ))) := by rw [h1, one_mul]

private lemma qPochhammerInf_mul_pow_eq_div {q w : ℂ} (hq1 : ‖q‖ < 1) (k : ℕ)
    (hw : TauCeti.qPochhammerInf w q ≠ 0) :
    TauCeti.qPochhammerInf (w * q ^ k) q =
      TauCeti.qPochhammerInf w q / TauCeti.qPochhammer w q k := by
  have hfac := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq1 w k
  rw [hfac, mul_div_cancel_left₀ _ (left_ne_zero_of_mul (hfac ▸ hw))]

private lemma qPochhammerInf_mul_neg_pow_eq {q w : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (hw : w ≠ 0)
    (k : ℕ) :
    TauCeti.qPochhammerInf (w * q ^ (-(k : ℤ))) q =
      (-1 : ℂ) ^ k * w ^ k * q ^ (-(((k + 1).choose 2 : ℕ) : ℤ)) *
        TauCeti.qPochhammer (q / w) q k * TauCeti.qPochhammerInf w q := by
  have hfac := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq1 (w * q ^ (-(k : ℤ))) k
  have hshift : w * q ^ (-(k : ℤ)) * q ^ k = w := by
    rw [mul_assoc, ← zpow_natCast q k, ← zpow_add₀ hq0, neg_add_cancel, zpow_zero, mul_one]
  rw [hshift] at hfac
  rw [hfac, zpow_neg, zpow_natCast, qPochhammer_mul_inv_pow_eq hq0 hw k, zpow_neg, zpow_natCast]

private lemma qPochhammerInf_div_pow_eq {q w : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (hw : w ≠ 0)
    (l : ℕ) :
    TauCeti.qPochhammerInf (q / w * q ^ (-(l : ℤ))) q =
      (-1 : ℂ) ^ l * w ^ (-(l : ℤ)) * q ^ (-((l.choose 2 : ℕ) : ℤ)) *
        TauCeti.qPochhammer w q l * TauCeti.qPochhammerInf (q / w) q := by
  rw [qPochhammerInf_mul_neg_pow_eq hq0 hq1 (div_ne_zero hq0 hw) l,
    show q / (q / w) = w by field_simp [hq0, hw]]
  have hch : (l + 1).choose 2 = l.choose 2 + l := by
    rw [Nat.choose_succ_succ' l 1, Nat.choose_one_right, add_comm]
  have hqpow : (q / w) ^ l * q ^ (-(((l + 1).choose 2 : ℕ) : ℤ)) =
      w ^ (-(l : ℤ)) * q ^ (-((l.choose 2 : ℕ) : ℤ)) := by
    rw [div_pow, hch, Nat.cast_add, neg_add, zpow_add₀ hq0, zpow_neg, zpow_natCast,
      zpow_neg, zpow_natCast, zpow_neg, zpow_natCast]
    field_simp [pow_ne_zero l hq0, pow_ne_zero l hw]
  calc (-1 : ℂ) ^ l * (q / w) ^ l * q ^ (-(((l + 1).choose 2 : ℕ) : ℤ)) *
          TauCeti.qPochhammer w q l * TauCeti.qPochhammerInf (q / w) q
      = (-1 : ℂ) ^ l * ((q / w) ^ l * q ^ (-(((l + 1).choose 2 : ℕ) : ℤ))) *
          TauCeti.qPochhammer w q l * TauCeti.qPochhammerInf (q / w) q := by ring
    _ = _ := by rw [hqpow]; ring

end GenericNonvanishing

/-! ### Exact Bijection Factorization of `QCalculus.trigBetaResidue` -/

section ResidueFactorization

private lemma trigBetaPole_at_equiv {q : ℂ} {a : Fin 4 → ℂ} (u : Fin 4 → ℤ)
    (hq0 : q ≠ 0) (j : Fin 4) (k l : ℕ) :
    trigBetaPole q a u ((k : ℤ) - (l : ℤ) + u j) j (min k l) =
      a j * (q ^ (1 / 2 : ℂ)) ^ ((k : ℤ) + (l : ℤ)) := by
  set s : ℂ := q ^ (1 / 2 : ℂ)
  have hs0 : s ≠ 0 := cpow_half_ne_zero hq0
  have hmin : q ^ min k l = s ^ (2 * ((min k l : ℕ) : ℤ)) := by
    rw [cpow_half_two_mul, zpow_natCast]
  have hexp : (((l : ℤ) - (k : ℤ)).natAbs : ℤ) + 2 * ((min k l : ℕ) : ℤ) = (k : ℤ) + (l : ℤ) := by
    omega
  rw [trigBetaPole_def, show u j - ((k : ℤ) - (l : ℤ) + u j) = (l : ℤ) - (k : ℤ) by ring,
    hmin, ← zpow_natCast s (((l : ℤ) - (k : ℤ)).natAbs), mul_assoc, ← zpow_add₀ hs0, hexp]

private lemma two_mul_choose_two_int (n : ℕ) : (2 : ℤ) * (n.choose 2 : ℤ) =
    (n : ℤ) * ((n : ℤ) - 1) := by
  have h : 2 * n.choose 2 = n * (n - 1) := by
    rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have := congrArg (Nat.cast (R := ℤ)) h; push_cast [Nat.cast_sub hn] at this; exact this

private lemma middle_factor_eq {q : ℂ} {a : Fin 4 → ℂ} (u : Fin 4 → ℤ)
    (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (ha0 : ∀ i : Fin 4, a i ≠ 0) (j : Fin 4) (k l : ℕ) :
    let y : ℤ := (k : ℤ) - (l : ℤ) + u j
    let n : ℕ := min k l
    let z0 : ℂ := trigBetaPole q a u y j n
    (-(q ^ (1 / 2 : ℂ)) / (a j / z0)) ^ (-(u j - y)).toNat *
      (TauCeti.qPochhammerInf (q * (q ^ (1 / 2 : ℂ)) ^ (u j - y).natAbs / (a j / z0)) q /
        (TauCeti.qPochhammer (q ^ (-(n : ℤ))) q n * TauCeti.qPochhammerInf q q)) =
      (-1 : ℂ) ^ k * q ^ ((k + 1).choose 2) /
        (TauCeti.qPochhammer q q k * TauCeti.qPochhammer q q l) := by
  set s : ℂ := q ^ (1 / 2 : ℂ)
  set y : ℤ := (k : ℤ) - (l : ℤ) + u j
  set n : ℕ := min k l
  set z0 : ℂ := trigBetaPole q a u y j n
  have hs0 : s ≠ 0 := cpow_half_ne_zero hq0
  have hqq_ne : TauCeti.qPochhammerInf q q ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq1 hq1
  have hqk_ne : TauCeti.qPochhammer q q k ≠ 0 := qPochhammer_self_ne_zero_of_norm_lt_one hq1 k
  have hql_ne : TauCeti.qPochhammer q q l ≠ 0 := qPochhammer_self_ne_zero_of_norm_lt_one hq1 l
  have hz0_eq : z0 = a j * s ^ ((k : ℤ) + (l : ℤ)) := trigBetaPole_at_equiv u hq0 j k l
  have haj_div : a j / z0 = s ^ (-((k : ℤ) + (l : ℤ))) := by
    rw [hz0_eq, div_mul_eq_div_div, div_self (ha0 j), one_div, zpow_neg]
  have hneg_q : ∀ m : ℕ, TauCeti.qPochhammer (q ^ (-(m : ℤ))) q m =
      (-1 : ℂ) ^ m * (q ^ ((m + 1).choose 2))⁻¹ * TauCeti.qPochhammer q q m := fun m ↦ by
    simpa [zpow_neg, zpow_natCast] using
      qPochhammer_mul_inv_pow_eq (q := q) (t := (1 : ℂ)) hq0 one_ne_zero m
  have hinf : ∀ m : ℕ, TauCeti.qPochhammerInf (q * q ^ m) q / TauCeti.qPochhammerInf q q =
      (TauCeti.qPochhammer q q m)⁻¹ := fun m ↦ by
    rw [qPochhammerInf_mul_pow_eq_div hq1 m hqq_ne, div_div, mul_comm, ← div_div,
      div_self hqq_ne, one_div]
  have hsub : u j - y = (l : ℤ) - (k : ℤ) := by dsimp only [y]; ring
  rcases le_or_gt l k with hlk | hkl
  · have hn_eq : n = l := min_eq_right hlk
    have hto : (-(u j - y)).toNat = k - l := by rw [hsub]; omega
    have habs : (u j - y).natAbs = k - l := by rw [hsub]; omega
    have harg : q * s ^ (u j - y).natAbs / (a j / z0) = q * q ^ k := by
      rw [habs, haj_div, div_eq_mul_inv, ← zpow_neg, neg_neg, ← zpow_natCast s (k - l),
        mul_assoc, ← zpow_add₀ hs0,
        show ((k - l : ℕ) : ℤ) + ((k : ℤ) + (l : ℤ)) = 2 * (k : ℤ) by omega,
        cpow_half_two_mul, zpow_natCast]
    have hle_ch : (l + 1).choose 2 ≤ (k + 1).choose 2 :=
      Nat.choose_le_choose 2 (Nat.add_le_add_right hlk 1)
    have hpow_pref : (-s / (a j / z0)) ^ (-(u j - y)).toNat =
        (-1 : ℂ) ^ (k - l) * q ^ ((k + 1).choose 2 - (l + 1).choose 2) := by
      rw [hto, haj_div, div_eq_mul_inv, ← zpow_neg, neg_neg,
        show -s * s ^ ((k : ℤ) + (l : ℤ)) = (-1 : ℂ) * s ^ ((k : ℤ) + (l : ℤ) + 1) by
          rw [zpow_add_one₀ hs0]; ring,
        mul_pow, ← zpow_natCast (s ^ _), ← zpow_mul]
      have hexp : ((k : ℤ) + (l : ℤ) + 1) * ((k - l : ℕ) : ℤ) =
          2 * (((k + 1).choose 2 - (l + 1).choose 2 : ℕ) : ℤ) := by
        have h1 := two_mul_choose_two_int (k + 1)
        have h2 := two_mul_choose_two_int (l + 1)
        push_cast [Nat.cast_sub hle_ch, Nat.cast_sub hlk] at h1 h2 ⊢; linarith
      rw [hexp, cpow_half_two_mul, zpow_natCast]
    have hsign : (-1 : ℂ) ^ (k - l) / (-1 : ℂ) ^ l = (-1 : ℂ) ^ k := by
      rw [div_eq_iff (pow_ne_zero l (by norm_num : (-1 : ℂ) ≠ 0)),
        show (-1 : ℂ) ^ k * (-1 : ℂ) ^ l = (-1 : ℂ) ^ (k - l) * ((-1 : ℂ) ^ 2) ^ l by
          rw [← pow_mul, ← pow_add, ← pow_add]; congr 1; omega]
      norm_num
    have hqcomb : q ^ ((k + 1).choose 2 - (l + 1).choose 2) * q ^ ((l + 1).choose 2) =
        q ^ ((k + 1).choose 2) := by rw [← pow_add, Nat.sub_add_cancel hle_ch]
    dsimp only
    rw [harg, hpow_pref, hn_eq, hneg_q l, div_mul_eq_div_div_swap, hinf k, ← hsign, ← hqcomb]
    field_simp [hqk_ne, hql_ne, pow_ne_zero ((l + 1).choose 2) hq0,
      pow_ne_zero l (by norm_num : (-1 : ℂ) ≠ 0)]
  · have hn_eq : n = k := min_eq_left hkl.le
    have hto : (-(u j - y)).toNat = 0 := by rw [hsub]; omega
    have habs : (u j - y).natAbs = l - k := by rw [hsub]; omega
    have harg : q * s ^ (u j - y).natAbs / (a j / z0) = q * q ^ l := by
      rw [habs, haj_div, div_eq_mul_inv, ← zpow_neg, neg_neg, ← zpow_natCast s (l - k),
        mul_assoc, ← zpow_add₀ hs0,
        show ((l - k : ℕ) : ℤ) + ((k : ℤ) + (l : ℤ)) = 2 * (l : ℤ) by omega,
        cpow_half_two_mul, zpow_natCast]
    have hsign : ((-1 : ℂ) ^ k)⁻¹ = (-1 : ℂ) ^ k :=
      inv_eq_of_mul_eq_one_right (by rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow])
    dsimp only
    rw [hto, pow_zero, one_mul, harg, hn_eq, hneg_q k, div_mul_eq_div_div_swap, hinf l]
    calc (TauCeti.qPochhammer q q l)⁻¹ /
            ((-1 : ℂ) ^ k * (q ^ ((k + 1).choose 2))⁻¹ * TauCeti.qPochhammer q q k)
        = ((-1 : ℂ) ^ k)⁻¹ * q ^ ((k + 1).choose 2) /
            (TauCeti.qPochhammer q q k * TauCeti.qPochhammer q q l) := by
          field_simp [hqk_ne, hql_ne, pow_ne_zero ((k + 1).choose 2) hq0,
            pow_ne_zero k (by norm_num : (-1 : ℂ) ≠ 0)]
      _ = _ := by rw [hsign]

private lemma prefactor_ratio_eq {q : ℂ} {a : Fin 4 → ℂ} (u : Fin 4 → ℤ)
    (hq0 : q ≠ 0) (ha0 : ∀ i : Fin 4, a i ≠ 0)
    (hgen_mul : ∀ j k : Fin 4, ∀ m : ℤ, a j * a k ≠ (q ^ (1 / 2 : ℂ)) ^ m)
    (j : Fin 4) (k l : ℕ) :
    let y : ℤ := (k : ℤ) - (l : ℤ) + u j
    let z0 : ℂ := trigBetaPole q a u y j (min k l)
    let bj : ℂ := shiftParam q a u j
    let btj : ℂ := shiftParam q a (-u) j
    ((1 - q ^ y * z0 ^ 2) * (1 - q ^ y * z0 ^ (-2 : ℤ)) / (q ^ y * z0 ^ (4 * y))) =
      ((1 - bj ^ 2) * (1 - btj ^ (-2 : ℤ)) / (q ^ (u j) * a j ^ (4 * u j))) *
        (((1 - bj ^ 2 * q ^ (2 * k)) / (1 - bj ^ 2)) *
          ((1 - btj ^ 2 * q ^ (2 * l)) / (1 - btj ^ 2)) *
          (bj ^ (-(4 * (k : ℤ))) * q ^ (-((2 * (k : ℤ) ^ 2 + (k : ℤ)))) *
            btj ^ (4 * (l : ℤ)) * q ^ (2 * (l : ℤ) ^ 2 - (l : ℤ)))) := by
  dsimp only
  set s : ℂ := q ^ (1 / 2 : ℂ)
  set y : ℤ := (k : ℤ) - (l : ℤ) + u j
  set z0 : ℂ := trigBetaPole q a u y j (min k l)
  set bj : ℂ := shiftParam q a u j
  set btj : ℂ := shiftParam q a (-u) j
  have hs0 : s ≠ 0 := cpow_half_ne_zero hq0
  have hb0 : bj ≠ 0 := shiftParam_ne_zero u hq0 ha0 j
  have hbt0 : btj ≠ 0 := shiftParam_ne_zero (-u) hq0 ha0 j
  have h1b : 1 - bj ^ 2 ≠ 0 := sub_ne_zero.mpr fun h ↦
    shiftParam_mul_ne_zpow_q u hq0 hgen_mul j j 0 (by simpa [sq] using h.symm)
  have h1bt : 1 - btj ^ 2 ≠ 0 := sub_ne_zero.mpr fun h ↦
    shiftParam_mul_ne_zpow_q (-u) hq0 hgen_mul j j 0 (by simpa [sq] using h.symm)
  have hz0_eq : z0 = a j * s ^ ((k : ℤ) + (l : ℤ)) := trigBetaPole_at_equiv u hq0 j k l
  have hq_s : ∀ m : ℤ, q ^ m = s ^ (2 * m) := fun m ↦ (cpow_half_two_mul q m).symm
  have hfac1 : q ^ y * z0 ^ 2 = bj ^ 2 * q ^ (2 * k) := by
    rw [hz0_eq, mul_pow, ← zpow_natCast (s ^ _) 2, ← zpow_mul, hq_s y,
      ← zpow_natCast q (2 * k), hq_s ((2 * k : ℕ) : ℤ), show bj = a j * s ^ (u j) from rfl,
      mul_pow, ← zpow_natCast (s ^ (u j)) 2, ← zpow_mul]
    calc s ^ (2 * y) * (a j ^ 2 * s ^ (((k : ℤ) + (l : ℤ)) * (2 : ℕ)))
        = a j ^ 2 * (s ^ (2 * y) * s ^ (((k : ℤ) + (l : ℤ)) * (2 : ℕ))) := by ring
      _ = a j ^ 2 * (s ^ (u j * (2 : ℕ)) * s ^ (2 * ((2 * k : ℕ) : ℤ))) := by
          simp only [← zpow_add₀ hs0]; congr 2; dsimp only [y]; push_cast; ring
      _ = _ := by ring
  have hfac2 : q ^ y * z0 ^ (-2 : ℤ) = btj ^ (-2 : ℤ) * q ^ (-(2 * (l : ℤ))) := by
    rw [hz0_eq, mul_zpow, ← zpow_mul, hq_s y, hq_s (-(2 * (l : ℤ))),
      show btj = a j * s ^ (-u j) from rfl, mul_zpow, ← zpow_mul]
    calc s ^ (2 * y) * (a j ^ (-2 : ℤ) * s ^ (((k : ℤ) + (l : ℤ)) * (-2 : ℤ)))
        = a j ^ (-2 : ℤ) * (s ^ (2 * y) * s ^ (((k : ℤ) + (l : ℤ)) * (-2 : ℤ))) := by ring
      _ = a j ^ (-2 : ℤ) * (s ^ (-u j * (-2 : ℤ)) * s ^ (2 * (-(2 * (l : ℤ))))) := by
          simp only [← zpow_add₀ hs0]; congr 2; dsimp only [y]; ring
      _ = _ := by ring
  have hfac2_ratio : 1 - btj ^ (-2 : ℤ) * q ^ (-(2 * (l : ℤ))) =
      (1 - btj ^ (-2 : ℤ)) * q ^ (-(2 * (l : ℤ))) *
        ((1 - btj ^ 2 * q ^ (2 * l)) / (1 - btj ^ 2)) := by
    rw [show btj ^ (-2 : ℤ) = (btj ^ 2)⁻¹ by
        rw [zpow_neg, show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast],
      show q ^ (-(2 * (l : ℤ))) = (q ^ (2 * l))⁻¹ by
        rw [zpow_neg, show (2 : ℤ) * (l : ℤ) = ((2 * l : ℕ) : ℤ) by push_cast; ring, zpow_natCast]]
    field_simp [h1bt, pow_ne_zero 2 hbt0, pow_ne_zero (2 * l) hq0]; ring
  have hden : q ^ y * z0 ^ (4 * y) =
      (q ^ (u j) * a j ^ (4 * u j)) *
        (bj ^ (4 * (k : ℤ)) * btj ^ (-(4 * (l : ℤ))) *
          q ^ (2 * (k : ℤ) ^ 2 + (k : ℤ)) * q ^ (-(2 * (l : ℤ) ^ 2 + (l : ℤ)))) := by
    rw [hz0_eq, mul_zpow, ← zpow_mul, hq_s y, hq_s (u j), hq_s (2 * (k : ℤ) ^ 2 + (k : ℤ)),
      hq_s (-(2 * (l : ℤ) ^ 2 + (l : ℤ))),
      show bj ^ (4 * (k : ℤ)) = a j ^ (4 * (k : ℤ)) * s ^ (4 * (k : ℤ) * u j) by
        rw [show bj = a j * s ^ (u j) from rfl, mul_zpow, ← zpow_mul, mul_comm (u j)],
      show btj ^ (-(4 * (l : ℤ))) = a j ^ (-(4 * (l : ℤ))) * s ^ (4 * (l : ℤ) * u j) by
        rw [show btj = a j * s ^ (-u j) from rfl, mul_zpow, ← zpow_mul]; congr 2; ring]
    have ha_eq : a j ^ (4 * y) =
      a j ^ (4 * u j) * a j ^ (4 * (k : ℤ)) * a j ^ (-(4 * (l : ℤ))) := by
      simp only [← zpow_add₀ (ha0 j)]; congr 1; dsimp only [y]; ring
    have hs_eq : s ^ (2 * y) * s ^ (((k : ℤ) + (l : ℤ)) * (4 * y)) =
        s ^ (2 * u j) * s ^ (4 * (k : ℤ) * u j) * s ^ (4 * (l : ℤ) * u j) *
          s ^ (2 * (2 * (k : ℤ) ^ 2 + (k : ℤ))) * s ^ (2 * (-(2 * (l : ℤ) ^ 2 + (l : ℤ)))) := by
      simp only [← zpow_add₀ hs0]; congr 1; dsimp only [y]; ring
    calc s ^ (2 * y) * (a j ^ (4 * y) * s ^ (((k : ℤ) + (l : ℤ)) * (4 * y)))
        = a j ^ (4 * y) * (s ^ (2 * y) * s ^ (((k : ℤ) + (l : ℤ)) * (4 * y))) := by ring
      _ = _ := by rw [ha_eq, hs_eq]; ring
  rw [hfac1, hfac2, hfac2_ratio, hden,
    show q ^ (2 * (l : ℤ) ^ 2 - (l : ℤ)) =
      q ^ (-(2 * (l : ℤ))) / q ^ (-(2 * (l : ℤ) ^ 2 + (l : ℤ))) by
      rw [← zpow_sub₀ hq0]; congr 1; ring,
    zpow_neg (bj) (4 * (k : ℤ)), show btj ^ (4 * (l : ℤ)) = (btj ^ (-(4 * (l : ℤ))))⁻¹ by
      rw [← zpow_neg, neg_neg], zpow_neg q (2 * (k : ℤ) ^ 2 + (k : ℤ))]
  field_simp [h1b, h1bt, mul_ne_zero (zpow_ne_zero (u j) hq0) (zpow_ne_zero (4 * u j) (ha0 j)),
    zpow_ne_zero (4 * (k : ℤ)) hb0, zpow_ne_zero (-(4 * (l : ℤ))) hbt0,
    zpow_ne_zero (2 * (k : ℤ) ^ 2 + (k : ℤ)) hq0,
    zpow_ne_zero (-(2 * (l : ℤ) ^ 2 + (l : ℤ))) hq0]

private lemma trigBetaFactor_plus_at_equiv {q : ℂ} {a : Fin 4 → ℂ} (u : Fin 4 → ℤ)
    (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (ha0 : ∀ i : Fin 4, a i ≠ 0)
    (hgen_mul : ∀ j k : Fin 4, ∀ m : ℤ, a j * a k ≠ (q ^ (1 / 2 : ℂ)) ^ m)
    (i j : Fin 4) (k l : ℕ) :
    trigBetaFactor q (u i + ((k : ℤ) - (l : ℤ) + u j))
        (a i * trigBetaPole q a u ((k : ℤ) - (l : ℤ) + u j) j (min k l)) =
      (TauCeti.qPochhammerInf (q / (shiftParam q a (-u) i * shiftParam q a (-u) j)) q /
          TauCeti.qPochhammerInf (shiftParam q a u i * shiftParam q a u j) q) *
        TauCeti.qPochhammer (shiftParam q a u i * shiftParam q a u j) q k *
        ((-1 : ℂ) ^ l * (shiftParam q a (-u) i * shiftParam q a (-u) j) ^ (-(l : ℤ)) *
          q ^ (-((l.choose 2 : ℕ) : ℤ)) *
          TauCeti.qPochhammer (shiftParam q a (-u) i * shiftParam q a (-u) j) q l) := by
  set s : ℂ := q ^ (1 / 2 : ℂ)
  set y : ℤ := (k : ℤ) - (l : ℤ) + u j
  set z0 : ℂ := trigBetaPole q a u y j (min k l)
  have hs0 : s ≠ 0 := cpow_half_ne_zero hq0
  have hz0_eq : z0 = a j * s ^ ((k : ℤ) + (l : ℤ)) := trigBetaPole_at_equiv u hq0 j k l
  have hz0_ne : z0 ≠ 0 := by rw [hz0_eq]; exact mul_ne_zero (ha0 j) (zpow_ne_zero _ hs0)
  have hbt_ne : shiftParam q a (-u) i * shiftParam q a (-u) j ≠ 0 :=
    mul_ne_zero (shiftParam_ne_zero (-u) hq0 ha0 i) (shiftParam_ne_zero (-u) hq0 ha0 j)
  have hden_arg : s ^ (u i + y) * (a i * z0) = shiftParam q a u i * shiftParam q a u j * q ^ k := by
    rw [hz0_eq, show q ^ k = s ^ (2 * (k : ℤ)) by rw [cpow_half_two_mul, zpow_natCast]]
    dsimp only [shiftParam]
    calc s ^ (u i + y) * (a i * (a j * s ^ ((k : ℤ) + (l : ℤ))))
        = a i * a j * (s ^ (u i + y) * s ^ ((k : ℤ) + (l : ℤ))) := by ring
      _ = a i * a j * (s ^ (u i) * s ^ (u j) * s ^ (2 * (k : ℤ))) := by
          simp only [← zpow_add₀ hs0]; congr 2; dsimp only [y]; ring
      _ = _ := by ring
  have hnum_arg : q * s ^ (u i + y) / (a i * z0) =
      q / (shiftParam q a (-u) i * shiftParam q a (-u) j) * q ^ (-(l : ℤ)) := by
    rw [hz0_eq, show q ^ (-(l : ℤ)) = s ^ (-(2 * (l : ℤ))) by
      rw [show -(2 * (l : ℤ)) = 2 * (-(l : ℤ)) by ring, cpow_half_two_mul]]
    dsimp only [shiftParam, Pi.neg_apply]
    have hsp : s ^ (u i + y) / s ^ ((k : ℤ) + (l : ℤ)) =
        s ^ (-(2 * (l : ℤ))) / (s ^ (-u i) * s ^ (-u j)) := by
      rw [← zpow_sub₀ hs0, ← zpow_add₀ hs0, ← zpow_sub₀ hs0]; congr 1; dsimp only [y]; ring
    calc q * s ^ (u i + y) / (a i * (a j * s ^ ((k : ℤ) + (l : ℤ))))
        = (q / (a i * a j)) * (s ^ (u i + y) / s ^ ((k : ℤ) + (l : ℤ))) := by
          field_simp [ha0 i, ha0 j, zpow_ne_zero ((k : ℤ) + (l : ℤ)) hs0]
      _ = (q / (a i * a j)) * (s ^ (-(2 * (l : ℤ))) / (s ^ (-u i) * s ^ (-u j))) := by rw [hsp]
      _ = _ := by
          dsimp only [s]; field_simp [ha0 i, ha0 j, zpow_ne_zero (-u i) hs0,
            zpow_ne_zero (-u j) hs0]
  have hbibj_ne : TauCeti.qPochhammerInf (shiftParam q a u i * shiftParam q a u j) q ≠ 0 := by
    simpa using qPochhammerInf_mul_zpow_ne_zero hq0 hq1
      (shiftParam_mul_ne_zpow_q u hq0 hgen_mul i j) 0
  have hden_ne : TauCeti.qPochhammerInf (s ^ (u i + y) * (a i * z0)) q ≠ 0 := by
    rw [hden_arg, ← zpow_natCast q k]
    exact qPochhammerInf_mul_zpow_ne_zero hq0 hq1 (shiftParam_mul_ne_zpow_q u hq0 hgen_mul i j) k
  rw [← trigBetaFactor_eq_raw_of_ne_zero hq0 hq1 (mul_ne_zero (ha0 i) hz0_ne) (u i + y) hden_ne,
    hden_arg, hnum_arg, qPochhammerInf_mul_pow_eq_div hq1 k hbibj_ne,
    qPochhammerInf_div_pow_eq hq0 hq1 hbt_ne l, div_div_eq_mul_div]
  ring

private lemma trigBetaFactor_minus_at_equiv {q : ℂ} {a : Fin 4 → ℂ} (u : Fin 4 → ℤ)
    (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (ha0 : ∀ i : Fin 4, a i ≠ 0)
    (hgen_div : ∀ j k : Fin 4, j ≠ k → ∀ m : ℤ, a j / a k ≠ (q ^ (1 / 2 : ℂ)) ^ m)
    {i j : Fin 4} (hij : i ≠ j) (k l : ℕ) :
    trigBetaFactor q (u i - ((k : ℤ) - (l : ℤ) + u j))
        (a i / trigBetaPole q a u ((k : ℤ) - (l : ℤ) + u j) j (min k l)) =
      (TauCeti.qPochhammerInf (q * shiftParam q a (-u) j / shiftParam q a (-u) i) q /
          TauCeti.qPochhammerInf (shiftParam q a u i / shiftParam q a u j) q) *
        ((-1 : ℂ) ^ k * (shiftParam q a u j / shiftParam q a u i) ^ k * q ^ ((k + 1).choose 2) /
          TauCeti.qPochhammer (q * shiftParam q a u j / shiftParam q a u i) q k) *
        (TauCeti.qPochhammer (q * shiftParam q a (-u) j / shiftParam q a (-u) i) q l)⁻¹ := by
  set s : ℂ := q ^ (1 / 2 : ℂ)
  set y : ℤ := (k : ℤ) - (l : ℤ) + u j
  set z0 : ℂ := trigBetaPole q a u y j (min k l)
  have hs0 : s ≠ 0 := cpow_half_ne_zero hq0
  have hz0_eq : z0 = a j * s ^ ((k : ℤ) + (l : ℤ)) := trigBetaPole_at_equiv u hq0 j k l
  have hz0_ne : z0 ≠ 0 := by rw [hz0_eq]; exact mul_ne_zero (ha0 j) (zpow_ne_zero _ hs0)
  have hbi0 : shiftParam q a u i ≠ 0 := shiftParam_ne_zero u hq0 ha0 i
  have hbj0 : shiftParam q a u j ≠ 0 := shiftParam_ne_zero u hq0 ha0 j
  have hden_arg : s ^ (u i - y) * (a i / z0) =
      (shiftParam q a u i / shiftParam q a u j) * q ^ (-(k : ℤ)) := by
    rw [hz0_eq, show q ^ (-(k : ℤ)) = s ^ (-(2 * (k : ℤ))) by
      rw [show -(2 * (k : ℤ)) = 2 * (-(k : ℤ)) by ring, cpow_half_two_mul]]
    dsimp only [shiftParam]
    have hsp : s ^ (u i - y) / s ^ ((k : ℤ) + (l : ℤ)) =
        s ^ (u i) / s ^ (u j) * s ^ (-(2 * (k : ℤ))) := by
      rw [← zpow_sub₀ hs0, ← zpow_sub₀ hs0, ← zpow_add₀ hs0]; congr 1; dsimp only [y]; ring
    calc s ^ (u i - y) * (a i / (a j * s ^ ((k : ℤ) + (l : ℤ))))
        = (a i / a j) * (s ^ (u i - y) / s ^ ((k : ℤ) + (l : ℤ))) := by
          field_simp [ha0 j, zpow_ne_zero ((k : ℤ) + (l : ℤ)) hs0]
      _ = (a i / a j) * (s ^ (u i) / s ^ (u j) * s ^ (-(2 * (k : ℤ)))) := by rw [hsp]
      _ = _ := by dsimp only [s]; field_simp [ha0 j, zpow_ne_zero (u j) hs0]
  have hnum_arg : q * s ^ (u i - y) / (a i / z0) =
      (q * shiftParam q a (-u) j / shiftParam q a (-u) i) * q ^ l := by
    rw [hz0_eq, show q ^ l = s ^ (2 * (l : ℤ)) by rw [cpow_half_two_mul, zpow_natCast]]
    dsimp only [shiftParam, Pi.neg_apply]
    have hsp : s ^ (u i - y) * s ^ ((k : ℤ) + (l : ℤ)) =
        s ^ (-u j) / s ^ (-u i) * s ^ (2 * (l : ℤ)) := by
      rw [← zpow_add₀ hs0, ← zpow_sub₀ hs0, ← zpow_add₀ hs0]; congr 1; dsimp only [y]; ring
    calc q * s ^ (u i - y) / (a i / (a j * s ^ ((k : ℤ) + (l : ℤ))))
        = (q * a j / a i) * (s ^ (u i - y) * s ^ ((k : ℤ) + (l : ℤ))) := by
          field_simp [ha0 i, ha0 j, zpow_ne_zero ((k : ℤ) + (l : ℤ)) hs0]
      _ = (q * a j / a i) * (s ^ (-u j) / s ^ (-u i) * s ^ (2 * (l : ℤ))) := by rw [hsp]
      _ = _ := by dsimp only [s]; field_simp [ha0 i, zpow_ne_zero (-u i) hs0]
  have hden_ne : TauCeti.qPochhammerInf (s ^ (u i - y) * (a i / z0)) q ≠ 0 := by
    rw [hden_arg]
    exact qPochhammerInf_mul_zpow_ne_zero hq0 hq1 (shiftParam_div_ne_zpow_q u hq0 hgen_div hij)
      (-(k : ℤ))
  have hbt_inf_ne :
      TauCeti.qPochhammerInf (q * shiftParam q a (-u) j / shiftParam q a (-u) i) q ≠ 0 := by
    rw [show q * shiftParam q a (-u) j / shiftParam q a (-u) i =
      (shiftParam q a (-u) j / shiftParam q a (-u) i) * q ^ (1 : ℤ) by rw [zpow_one]; ring]
    exact qPochhammerInf_mul_zpow_ne_zero hq0 hq1
      (shiftParam_div_ne_zpow_q (-u) hq0 hgen_div hij.symm) 1
  have hsign : ((-1 : ℂ) ^ k)⁻¹ = (-1 : ℂ) ^ k :=
    inv_eq_of_mul_eq_one_right (by rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow])
  rw [← trigBetaFactor_eq_raw_of_ne_zero hq0 hq1 (div_ne_zero (ha0 i) hz0_ne) (u i - y) hden_ne,
    hden_arg, hnum_arg, qPochhammerInf_mul_pow_eq_div hq1 l hbt_inf_ne,
    qPochhammerInf_mul_neg_pow_eq hq0 hq1 (div_ne_zero hbi0 hbj0) k,
    show q / (shiftParam q a u i / shiftParam q a u j) =
      q * shiftParam q a u j / shiftParam q a u i by field_simp [hbi0, hbj0],
    zpow_neg, zpow_natCast, div_pow (shiftParam q a u i) (shiftParam q a u j) k,
    div_pow (shiftParam q a u j) (shiftParam q a u i) k]
  calc TauCeti.qPochhammerInf (q * shiftParam q a (-u) j / shiftParam q a (-u) i) q /
          TauCeti.qPochhammer (q * shiftParam q a (-u) j / shiftParam q a (-u) i) q l /
        ((-1 : ℂ) ^ k * (shiftParam q a u i ^ k / shiftParam q a u j ^ k) *
          (q ^ ((k + 1).choose 2))⁻¹ *
          TauCeti.qPochhammer (q * shiftParam q a u j / shiftParam q a u i) q k *
          TauCeti.qPochhammerInf (shiftParam q a u i / shiftParam q a u j) q)
      = (TauCeti.qPochhammerInf (q * shiftParam q a (-u) j / shiftParam q a (-u) i) q /
            TauCeti.qPochhammerInf (shiftParam q a u i / shiftParam q a u j) q) *
          (((-1 : ℂ) ^ k)⁻¹ * (shiftParam q a u j ^ k / shiftParam q a u i ^ k) *
            q ^ ((k + 1).choose 2) /
            TauCeti.qPochhammer (q * shiftParam q a u j / shiftParam q a u i) q k) *
          (TauCeti.qPochhammer (q * shiftParam q a (-u) j / shiftParam q a (-u) i) q l)⁻¹ := by
        field_simp [pow_ne_zero k (by norm_num : (-1 : ℂ) ≠ 0),
          pow_ne_zero ((k + 1).choose 2) hq0, pow_ne_zero k hbi0, pow_ne_zero k hbj0]
    _ = _ := by rw [hsign]

private lemma trigBetaResidue_at_zero_eq {q : ℂ} {a : Fin 4 → ℂ} (u : Fin 4 → ℤ)
    (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (ha0 : ∀ i : Fin 4, a i ≠ 0)
    (hgen_div : ∀ j k : Fin 4, j ≠ k → ∀ m : ℤ, a j / a k ≠ (q ^ (1 / 2 : ℂ)) ^ m)
    (hgen_mul : ∀ j k : Fin 4, ∀ m : ℤ, a j * a k ≠ (q ^ (1 / 2 : ℂ)) ^ m)
    (j : Fin 4) :
    trigBetaResidue q a u (u j) j 0 =
      ((1 - shiftParam q a u j ^ 2) * (1 - shiftParam q a (-u) j ^ (-2 : ℤ)) /
          (q ^ (u j) * a j ^ (4 * u j))) *
        (TauCeti.qPochhammerInf (q / shiftParam q a (-u) j ^ 2) q /
          TauCeti.qPochhammerInf (shiftParam q a u j ^ 2) q) *
        ∏ i ∈ Finset.univ.erase j,
          (TauCeti.qPochhammerInf (q / (shiftParam q a (-u) i * shiftParam q a (-u) j)) q *
              TauCeti.qPochhammerInf (q * shiftParam q a (-u) j / shiftParam q a (-u) i) q /
            (TauCeti.qPochhammerInf (shiftParam q a u i * shiftParam q a u j) q *
              TauCeti.qPochhammerInf (shiftParam q a u i / shiftParam q a u j) q)) := by
  have hpref := prefactor_ratio_eq u hq0 ha0 hgen_mul j 0 0
  have hmid := middle_factor_eq u hq0 hq1 ha0 j 0 0
  have hdiag := trigBetaFactor_plus_at_equiv u hq0 hq1 ha0 hgen_mul j j 0 0
  have h1b : 1 - shiftParam q a u j ^ 2 ≠ 0 := sub_ne_zero.mpr fun h ↦
    shiftParam_mul_ne_zpow_q u hq0 hgen_mul j j 0 (by simpa [sq] using h.symm)
  have h1bt : 1 - shiftParam q a (-u) j ^ 2 ≠ 0 := sub_ne_zero.mpr fun h ↦
    shiftParam_mul_ne_zpow_q (-u) hq0 hgen_mul j j 0 (by simpa [sq] using h.symm)
  have hch1 : (1 : ℕ).choose 2 = 0 := rfl
  have hch0 : (0 : ℕ).choose 2 = 0 := rfl
  simp only [Nat.cast_zero, sub_zero, zero_add, min_self, mul_zero, pow_zero, mul_one,
    div_self h1b, div_self h1bt, zpow_zero, neg_zero, hch1, hch0,
    TauCeti.qPochhammer_zero, div_one, one_mul] at hpref hmid hdiag
  rw [trigBetaResidue_def]
  dsimp only
  rw [hpref, TauCeti.qPochhammer_zero, one_mul, hmid, hdiag,
    show (q ^ (-(2 * (0 : ℤ) ^ 2 + 0)) * q ^ (2 * (0 : ℤ) ^ 2)) = 1 by norm_num,
    mul_one, mul_one,
    show shiftParam q a (-u) j * shiftParam q a (-u) j = shiftParam q a (-u) j ^ 2 by ring,
    show shiftParam q a u j * shiftParam q a u j = shiftParam q a u j ^ 2 by ring]
  congr 1
  · refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hp := trigBetaFactor_plus_at_equiv u hq0 hq1 ha0 hgen_mul i j 0 0
    have hm := trigBetaFactor_minus_at_equiv u hq0 hq1 ha0 hgen_div (Finset.ne_of_mem_erase hi) 0 0
    simp only [Nat.cast_zero, sub_zero, zero_add, min_self, pow_zero, zpow_zero, neg_zero,
      hch1, hch0, TauCeti.qPochhammer_zero, mul_one, div_one, inv_one] at hp hm
    rw [hp, hm, mul_div_mul_comm]

private noncomputable def sixPhiFiveEraseTerm (q : ℂ) (c : Fin 4 → ℂ) (j : Fin 4) (k : ℕ) : ℂ :=
  veryWellPoisedFactor (c j ^ 2) q k *
    (∏ i ∈ Finset.univ.erase j, TauCeti.qPochhammer (c j * c i) q k) /
    (TauCeti.qPochhammer q q k *
      ∏ i ∈ Finset.univ.erase j, TauCeti.qPochhammer (q * c j / c i) q k) *
    (q / ∏ i : Fin 4, c i) ^ k

/-- Bijection factorization of the simple-pole residue `QCalculus.trigBetaResidue`: under generic
parameter separation, reindexing $(y, n) = (k - l + u_j, \min(k, l))$ factors each residue into
the $(k, l) = (0, 0)$ prefactor multiplied by two independent very-well-poised ${}_6\phi_5$
summands in $k$ and $l$. -/
theorem trigBetaResidue_bijection_factorization
    {q : ℂ} {a : Fin 4 → ℂ} {u : Fin 4 → ℤ}
    (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1)
    (ha0 : ∀ j : Fin 4, a j ≠ 0)
    (hgen_div : ∀ j k : Fin 4, j ≠ k → ∀ m : ℤ, a j / a k ≠ (q ^ (1 / 2 : ℂ)) ^ m)
    (hgen_mul : ∀ j k : Fin 4, ∀ m : ℤ, a j * a k ≠ (q ^ (1 / 2 : ℂ)) ^ m)
    (j : Fin 4) (k l : ℕ) :
    let s : ℂ := q ^ (1 / 2 : ℂ)
    let b : Fin 4 → ℂ := fun i ↦ a i * s ^ (u i)
    let bt : Fin 4 → ℂ := fun i ↦ a i * s ^ (-u i)
    trigBetaResidue q a u ((k : ℤ) - (l : ℤ) + u j) j (min k l) =
      trigBetaResidue q a u (u j) j 0 *
        (veryWellPoisedFactor (b j ^ 2) q k *
          (∏ i ∈ Finset.univ.erase j, TauCeti.qPochhammer (b j * b i) q k) /
          (TauCeti.qPochhammer q q k *
            ∏ i ∈ Finset.univ.erase j, TauCeti.qPochhammer (q * b j / b i) q k) *
          (q / ∏ i : Fin 4, b i) ^ k) *
        (veryWellPoisedFactor (bt j ^ 2) q l *
          (∏ i ∈ Finset.univ.erase j, TauCeti.qPochhammer (bt j * bt i) q l) /
          (TauCeti.qPochhammer q q l *
            ∏ i ∈ Finset.univ.erase j, TauCeti.qPochhammer (q * bt j / bt i) q l) *
          (q / ∏ i : Fin 4, bt i) ^ l) := by
  dsimp only
  change trigBetaResidue q a u ((k : ℤ) - (l : ℤ) + u j) j (min k l) =
    trigBetaResidue q a u (u j) j 0 * sixPhiFiveEraseTerm q (shiftParam q a u) j k *
      sixPhiFiveEraseTerm q (shiftParam q a (-u)) j l
  set b : Fin 4 → ℂ := shiftParam q a u
  set bt : Fin 4 → ℂ := shiftParam q a (-u)
  have hb0 : ∀ i : Fin 4, b i ≠ 0 := shiftParam_ne_zero u hq0 ha0
  have hbt0 : ∀ i : Fin 4, bt i ≠ 0 := shiftParam_ne_zero (-u) hq0 ha0
  have h1b : b j ^ 2 ≠ 1 := fun h ↦
    shiftParam_mul_ne_zpow_q u hq0 hgen_mul j j 0 (by simpa [sq] using h)
  have h1bt : bt j ^ 2 ≠ 1 := fun h ↦
    shiftParam_mul_ne_zpow_q (-u) hq0 hgen_mul j j 0 (by simpa [sq] using h)
  have hcard : (Finset.univ.erase j).card = 3 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
  have hprod_b : ∏ i ∈ Finset.univ.erase j, (b j / b i) ^ k =
      b j ^ (4 * (k : ℤ)) / (∏ i : Fin 4, b i) ^ k := by
    conv_lhs => rw [Finset.prod_pow, Finset.prod_div_distrib, Finset.prod_const, hcard]
    rw [← Finset.mul_prod_erase Finset.univ b (Finset.mem_univ j), mul_pow, div_pow,
      show b j ^ (4 * (k : ℤ)) = b j ^ k * (b j ^ 3) ^ k by
        rw [← pow_mul, ← pow_add, show k + 3 * k = 4 * k by omega,
          show (4 : ℤ) * (k : ℤ) = ((4 * k : ℕ) : ℤ) by push_cast; ring, zpow_natCast]]
    field_simp [pow_ne_zero k (hb0 j),
      pow_ne_zero k (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hb0 i)]
  have hprod_bt : ∏ i ∈ Finset.univ.erase j, (bt i * bt j) ^ (-(l : ℤ)) =
      bt j ^ (-(2 * (l : ℤ))) / (∏ i : Fin 4, bt i) ^ l := by
    have h1 : ∏ i ∈ Finset.univ.erase j, (bt i * bt j) ^ (-(l : ℤ)) =
        (∏ i ∈ Finset.univ.erase j, bt i) ^ (-(l : ℤ)) * bt j ^ (-(3 * (l : ℤ))) := by
      simp only [mul_zpow, Finset.prod_mul_distrib, Finset.prod_zpow, Finset.prod_const, hcard]
      rw [← zpow_natCast (bt j) 3, ← zpow_mul]; congr 2; push_cast; ring
    rw [h1, ← Finset.mul_prod_erase Finset.univ bt (Finset.mem_univ j), mul_pow,
      zpow_neg, zpow_natCast, zpow_neg, zpow_neg,
      show (3 : ℤ) * (l : ℤ) = ((3 * l : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
      show (2 : ℤ) * (l : ℤ) = ((2 * l : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
      show bt j ^ (3 * l) = bt j ^ (2 * l) * bt j ^ l by rw [← pow_add]; congr 1; omega]
    field_simp [pow_ne_zero l (hbt0 j), pow_ne_zero (2 * l) (hbt0 j),
      pow_ne_zero l (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hbt0 i)]
  have hq_k : q ^ (-((2 * (k : ℤ) ^ 2 + (k : ℤ)))) * q ^ ((k + 1).choose 2) *
      (q ^ ((k + 1).choose 2)) ^ 3 = q ^ k := by
    have hchZ := two_mul_choose_two_int (k + 1)
    rw [← pow_mul, ← zpow_natCast q ((k + 1).choose 2), ← zpow_natCast q _, ← zpow_natCast q k,
      ← zpow_add₀ hq0, ← zpow_add₀ hq0]
    congr 1; push_cast at hchZ ⊢; linarith
  have hq_l : q ^ (2 * (l : ℤ) ^ 2 - (l : ℤ)) * q ^ (-((l.choose 2 : ℕ) : ℤ)) *
      (q ^ (-((l.choose 2 : ℕ) : ℤ))) ^ 3 = q ^ l := by
    have hchZ := two_mul_choose_two_int l
    rw [← zpow_natCast (q ^ _) 3, ← zpow_mul, ← zpow_natCast q l, ← zpow_add₀ hq0, ← zpow_add₀ hq0]
    congr 1; push_cast; linarith
  have hsign4 : ∀ m : ℕ, (-1 : ℂ) ^ m * ((-1 : ℂ) ^ m) ^ 3 = 1 := fun m ↦ by
    rw [← pow_mul, ← pow_add, show m + m * 3 = 2 * (2 * m) by omega, pow_mul, neg_one_sq, one_pow]
  have hprod_erase :
      (∏ i ∈ Finset.univ.erase j,
        (trigBetaFactor q (u i + ((k : ℤ) - (l : ℤ) + u j))
            (a i * trigBetaPole q a u ((k : ℤ) - (l : ℤ) + u j) j (min k l)) *
          trigBetaFactor q (u i - ((k : ℤ) - (l : ℤ) + u j))
            (a i / trigBetaPole q a u ((k : ℤ) - (l : ℤ) + u j) j (min k l)))) =
      (∏ i ∈ Finset.univ.erase j,
        (TauCeti.qPochhammerInf (q / (bt i * bt j)) q *
            TauCeti.qPochhammerInf (q * bt j / bt i) q /
          (TauCeti.qPochhammerInf (b i * b j) q * TauCeti.qPochhammerInf (b i / b j) q))) *
      (((-1 : ℂ) ^ k) ^ 3 * (b j ^ (4 * (k : ℤ)) / (∏ i : Fin 4, b i) ^ k) *
        (q ^ ((k + 1).choose 2)) ^ 3 *
        (∏ i ∈ Finset.univ.erase j, TauCeti.qPochhammer (b j * b i) q k) /
        (∏ i ∈ Finset.univ.erase j, TauCeti.qPochhammer (q * b j / b i) q k)) *
      (((-1 : ℂ) ^ l) ^ 3 * (bt j ^ (-(2 * (l : ℤ))) / (∏ i : Fin 4, bt i) ^ l) *
        (q ^ (-((l.choose 2 : ℕ) : ℤ))) ^ 3 *
        (∏ i ∈ Finset.univ.erase j, TauCeti.qPochhammer (bt j * bt i) q l) /
        (∏ i ∈ Finset.univ.erase j, TauCeti.qPochhammer (q * bt j / bt i) q l)) := by
    have hcongr : ∀ i ∈ Finset.univ.erase j,
        trigBetaFactor q (u i + ((k : ℤ) - (l : ℤ) + u j))
            (a i * trigBetaPole q a u ((k : ℤ) - (l : ℤ) + u j) j (min k l)) *
          trigBetaFactor q (u i - ((k : ℤ) - (l : ℤ) + u j))
            (a i / trigBetaPole q a u ((k : ℤ) - (l : ℤ) + u j) j (min k l)) =
        (TauCeti.qPochhammerInf (q / (bt i * bt j)) q *
            TauCeti.qPochhammerInf (q * bt j / bt i) q /
          (TauCeti.qPochhammerInf (b i * b j) q * TauCeti.qPochhammerInf (b i / b j) q)) *
        ((-1 : ℂ) ^ k * (b j / b i) ^ k * q ^ ((k + 1).choose 2) *
          TauCeti.qPochhammer (b j * b i) q k / TauCeti.qPochhammer (q * b j / b i) q k) *
        ((-1 : ℂ) ^ l * (bt i * bt j) ^ (-(l : ℤ)) * q ^ (-((l.choose 2 : ℕ) : ℤ)) *
          TauCeti.qPochhammer (bt j * bt i) q l /
          TauCeti.qPochhammer (q * bt j / bt i) q l) := fun i hi ↦ by
      rw [trigBetaFactor_plus_at_equiv u hq0 hq1 ha0 hgen_mul i j k l,
        trigBetaFactor_minus_at_equiv u hq0 hq1 ha0 hgen_div (Finset.ne_of_mem_erase hi) k l,
        mul_comm (b i) (b j), mul_comm (bt i) (bt j)]
      ring
    rw [Finset.prod_congr rfl hcongr, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    congr 1
    · congr 1
      rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
        Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const, hcard, hprod_b]
    · rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
        Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const, hcard, hprod_bt]
  have hb_cancel : b j ^ (-(4 * (k : ℤ))) * b j ^ (4 * (k : ℤ)) = 1 := by
    rw [← zpow_add₀ (hb0 j), neg_add_cancel, zpow_zero]
  have hbt_cancel :
      bt j ^ (4 * (l : ℤ)) * (bt j ^ 2) ^ (-(l : ℤ)) * bt j ^ (-(2 * (l : ℤ))) = 1 := by
    rw [← zpow_natCast (bt j) 2, ← zpow_mul, ← zpow_add₀ (hbt0 j), ← zpow_add₀ (hbt0 j),
      show (4 : ℤ) * (l : ℤ) + (2 : ℕ) * (-(l : ℤ)) + -(2 * (l : ℤ)) = 0 by push_cast; ring,
      zpow_zero]
  rw [trigBetaResidue_def, trigBetaResidue_at_zero_eq u hq0 hq1 ha0 hgen_div hgen_mul j]
  dsimp only [sixPhiFiveEraseTerm]
  rw [prefactor_ratio_eq u hq0 ha0 hgen_mul j k l, middle_factor_eq u hq0 hq1 ha0 j k l,
    trigBetaFactor_plus_at_equiv u hq0 hq1 ha0 hgen_mul j j k l, hprod_erase,
    veryWellPoisedFactor_eq_div h1b q k, veryWellPoisedFactor_eq_div h1bt q l,
    show b j * b j = b j ^ 2 by ring, show bt j * bt j = bt j ^ 2 by ring,
    div_pow q (∏ i : Fin 4, b i) k, div_pow q (∏ i : Fin 4, bt i) l]
  set P0 := (1 - b j ^ 2) * (1 - bt j ^ (-2 : ℤ)) / (q ^ (u j) * a j ^ (4 * u j))
  set F0 := TauCeti.qPochhammerInf (q / bt j ^ 2) q / TauCeti.qPochhammerInf (b j ^ 2) q
  set E0 := ∏ i ∈ Finset.univ.erase j,
    (TauCeti.qPochhammerInf (q / (bt i * bt j)) q * TauCeti.qPochhammerInf (q * bt j / bt i) q /
      (TauCeti.qPochhammerInf (b i * b j) q * TauCeti.qPochhammerInf (b i / b j) q))
  set Qk := TauCeti.qPochhammer q q k; set Ql := TauCeti.qPochhammer q q l
  set Pk := ∏ i ∈ Finset.univ.erase j, TauCeti.qPochhammer (b j * b i) q k
  set Pl := ∏ i ∈ Finset.univ.erase j, TauCeti.qPochhammer (bt j * bt i) q l
  set Dk := ∏ i ∈ Finset.univ.erase j, TauCeti.qPochhammer (q * b j / b i) q k
  set Dl := ∏ i ∈ Finset.univ.erase j, TauCeti.qPochhammer (q * bt j / bt i) q l
  set Bb := (∏ i : Fin 4, b i) ^ k; set Bbt := (∏ i : Fin 4, bt i) ^ l
  set rk := (1 - b j ^ 2 * q ^ (2 * k)) / (1 - b j ^ 2)
  set rl := (1 - bt j ^ 2 * q ^ (2 * l)) / (1 - bt j ^ 2)
  set sk := TauCeti.qPochhammer (b j ^ 2) q k; set sl := TauCeti.qPochhammer (bt j ^ 2) q l
  have hk_fac : ((-1 : ℂ) ^ k * ((-1 : ℂ) ^ k) ^ 3) *
      (b j ^ (-(4 * (k : ℤ))) * b j ^ (4 * (k : ℤ))) *
      (q ^ (-((2 * (k : ℤ) ^ 2 + (k : ℤ)))) * q ^ ((k + 1).choose 2) *
        (q ^ ((k + 1).choose 2)) ^ 3) = q ^ k := by
    rw [hsign4 k, hb_cancel, hq_k, one_mul, one_mul]
  have hl_fac : ((-1 : ℂ) ^ l * ((-1 : ℂ) ^ l) ^ 3) *
      (bt j ^ (4 * (l : ℤ)) * (bt j ^ 2) ^ (-(l : ℤ)) * bt j ^ (-(2 * (l : ℤ)))) *
      (q ^ (2 * (l : ℤ) ^ 2 - (l : ℤ)) * q ^ (-((l.choose 2 : ℕ) : ℤ)) *
        (q ^ (-((l.choose 2 : ℕ) : ℤ))) ^ 3) = q ^ l := by
    rw [hsign4 l, hbt_cancel, hq_l, one_mul, one_mul]
  rw [← hk_fac, ← hl_fac]; ring

end ResidueFactorization

/-! ### ${}_6\phi_5$ Evaluation and Four-Term $q$-Theta Reduction -/

section SummationAndThetaReduction

private lemma sixPhiFive_erase_summable_and_tsum {q : ℂ} {c : Fin 4 → ℂ}
    (hq1 : ‖q‖ < 1) (hc0 : ∀ i : Fin 4, c i ≠ 0) (hbal : ‖q‖ < ‖∏ i : Fin 4, c i‖)
    (hden : ∀ j k : Fin 4, j ≠ k → TauCeti.qPochhammerInf (q * c j / c k) q ≠ 0)
    (j : Fin 4) :
    (Summable fun k : ℕ ↦ ‖sixPhiFiveEraseTerm q c j k‖) ∧
      (∑' k : ℕ, sixPhiFiveEraseTerm q c j k) =
        TauCeti.qPochhammerInf (c j ^ 2 * q) q *
          (∏ r ∈ Finset.univ.erase j, ∏ s ∈ (Finset.univ.erase j).filter (r < ·),
            TauCeti.qPochhammerInf (q / (c r * c s)) q) /
          ((∏ k ∈ Finset.univ.erase j, TauCeti.qPochhammerInf (q * c j / c k) q) *
            TauCeti.qPochhammerInf (q / ∏ i : Fin 4, c i) q) := by
  obtain ⟨i₀, i₁, i₂, h01, h12, h0j, h1j, h2j, herase⟩ := exists_triple_erase j
  set A : ℂ := c j ^ 2; set B : ℂ := c j * c i₀
  set C : ℂ := c j * c i₁; set D : ℂ := c j * c i₂
  have hEqB : A * q / B = q * c j / c i₀ := by dsimp only [A, B]; field_simp [hc0 j, hc0 i₀]
  have hEqC : A * q / C = q * c j / c i₁ := by dsimp only [A, C]; field_simp [hc0 j, hc0 i₁]
  have hEqD : A * q / D = q * c j / c i₂ := by dsimp only [A, D]; field_simp [hc0 j, hc0 i₂]
  have hEqBC : A * q / (B * C) = q / (c i₀ * c i₁) := by
    dsimp only [A, B, C]; field_simp [hc0 j, hc0 i₀, hc0 i₁]
  have hEqBD : A * q / (B * D) = q / (c i₀ * c i₂) := by
    dsimp only [A, B, D]; field_simp [hc0 j, hc0 i₀, hc0 i₂]
  have hEqCD : A * q / (C * D) = q / (c i₁ * c i₂) := by
    dsimp only [A, C, D]; field_simp [hc0 j, hc0 i₁, hc0 i₂]
  have hEqX : q * A / (B * C * D) = q / ∏ i : Fin 4, c i := by
    rw [prod_univ_eq_quad h01 h12 herase]
    dsimp only [A, B, C, D]; field_simp [hc0 j, hc0 i₀, hc0 i₁, hc0 i₂]
  have hx : ‖q * A / (B * C * D)‖ < 1 := by
    rw [hEqX, norm_div]
    exact (div_lt_one (norm_pos_iff.mpr (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hc0 i))).mpr hbal
  have hP0 : TauCeti.qPochhammerInf (A * q / B) q ≠ 0 := hEqB.symm ▸ hden j i₀ h0j.symm
  have hP1 : TauCeti.qPochhammerInf (A * q / C) q ≠ 0 := hEqC.symm ▸ hden j i₁ h1j.symm
  have hP2 : TauCeti.qPochhammerInf (A * q / D) q ≠ 0 := hEqD.symm ▸ hden j i₂ h2j.symm
  constructor
  · set P : ℂ := TauCeti.qPochhammerInf (A * q / B) q *
      TauCeti.qPochhammerInf (A * q / C) q * TauCeti.qPochhammerInf (A * q / D) q
    refine ((summable_norm_sixPhiFive_mul_qPochhammerInf A B C D hq1 hx).div_const ‖P‖).congr
      fun k ↦ ?_
    rw [← norm_div]; congr 1; dsimp only [sixPhiFiveEraseTerm]
    have hBfac := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq1 (A * q / B) k
    have hCfac := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq1 (A * q / C) k
    have hDfac := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq1 (A * q / D) k
    rw [prod_erase_eq_triple h01 h12 herase (fun i ↦ TauCeti.qPochhammer (c j * c i) q k),
      prod_erase_eq_triple h01 h12 herase (fun i ↦ TauCeti.qPochhammer (q * c j / c i) q k),
      ← hEqB, ← hEqC, ← hEqD, ← hEqX]
    set IB := TauCeti.qPochhammerInf (A * q / B * q ^ k) q
    set IC := TauCeti.qPochhammerInf (A * q / C * q ^ k) q
    set ID := TauCeti.qPochhammerInf (A * q / D * q ^ k) q
    set QB := TauCeti.qPochhammer (A * q / B) q k
    set QC := TauCeti.qPochhammer (A * q / C) q k
    set QD := TauCeti.qPochhammer (A * q / D) q k
    dsimp only [P]; rw [hBfac, hCfac, hDfac]
    field_simp [left_ne_zero_of_mul (hBfac ▸ hP0), left_ne_zero_of_mul (hCfac ▸ hP1),
      left_ne_zero_of_mul (hDfac ▸ hP2), right_ne_zero_of_mul (hBfac ▸ hP0),
      right_ne_zero_of_mul (hCfac ▸ hP1), right_ne_zero_of_mul (hDfac ▸ hP2)]
    dsimp only [B, C, D]; ring
  · have hvwp := tsum_sixPhiFive_vwp A B C D hq1 (mul_ne_zero (hc0 j) (hc0 i₀))
      (mul_ne_zero (hc0 j) (hc0 i₁)) (mul_ne_zero (hc0 j) (hc0 i₂)) hx hP0 hP1 hP2
    rw [hEqB, hEqC, hEqD, hEqBC, hEqBD, hEqCD, hEqX] at hvwp
    rw [prod_pairs_erase_eq_triple h01 h12 herase
        (fun r s ↦ TauCeti.qPochhammerInf (q / (c r * c s)) q),
      prod_erase_eq_triple h01 h12 herase (fun i ↦ TauCeti.qPochhammerInf (q * c j / c i) q)]
    calc (∑' k : ℕ, sixPhiFiveEraseTerm q c j k)
        = ∑' k : ℕ, veryWellPoisedFactor A q k * TauCeti.qPochhammer B q k *
            TauCeti.qPochhammer C q k * TauCeti.qPochhammer D q k /
            (TauCeti.qPochhammer q q k * TauCeti.qPochhammer (q * c j / c i₀) q k *
              TauCeti.qPochhammer (q * c j / c i₁) q k *
              TauCeti.qPochhammer (q * c j / c i₂) q k) *
            (q / ∏ i : Fin 4, c i) ^ k := by
          refine tsum_congr fun k ↦ ?_
          dsimp only [sixPhiFiveEraseTerm]
          rw [prod_erase_eq_triple h01 h12 herase (fun i ↦ TauCeti.qPochhammer (c j * c i) q k),
            prod_erase_eq_triple h01 h12 herase (fun i ↦ TauCeti.qPochhammer (q * c j / c i) q k)]
          dsimp only [A, B, C, D]; ring
      _ = _ := by rw [hvwp]; ring

private lemma desingRHS_sum_zero_eq_raw {q : ℂ} {a : Fin 4 → ℂ} (u : Fin 4 → ℤ)
    (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1)
    (ha0 : ∀ j : Fin 4, a j ≠ 0) (hbal : ‖q‖ < ‖∏ j : Fin 4, a j‖)
    (hsum_u : ∑ i : Fin 4, u i = 0)
    (hgen_mul : ∀ j k : Fin 4, ∀ m : ℤ, a j * a k ≠ (q ^ (1 / 2 : ℂ)) ^ m) :
    trigBetaDesingRHS q a u =
      (TauCeti.qPochhammerInf (∏ i : Fin 4, shiftParam q a u i) q /
          TauCeti.qPochhammerInf (q / ∏ i : Fin 4, shiftParam q a u i) q) *
        ∏ r : Fin 4, ∏ t ∈ Finset.Ioi r,
          (TauCeti.qPochhammerInf (q / (shiftParam q a (-u) r * shiftParam q a (-u) t)) q /
            TauCeti.qPochhammerInf (shiftParam q a u r * shiftParam q a u t) q) := by
  set s : ℂ := q ^ (1 / 2 : ℂ)
  have hs0 : s ≠ 0 := cpow_half_ne_zero hq0
  have hden_sum : TauCeti.qPochhammerInf
      (q * s ^ (∑ i : Fin 4, u i) / ∏ i : Fin 4, a i) q ≠ 0 := by
    rw [hsum_u, zpow_zero, mul_one]
    refine TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq1 ?_
    rw [norm_div]
    exact (div_lt_one (norm_pos_iff.mpr (Finset.prod_ne_zero_iff.mpr fun i _ ↦ ha0 i))).mpr hbal
  have hden_pair : ∀ r t : Fin 4, r < t →
      TauCeti.qPochhammerInf (s ^ (u r + u t) * (a r * a t)) q ≠ 0 := fun r t _ ↦ by
    have hEq : s ^ (u r + u t) * (a r * a t) =
        shiftParam q a u r * shiftParam q a u t * q ^ (0 : ℤ) := by
      dsimp only [shiftParam]; rw [zpow_add₀ hs0, zpow_zero, mul_one]; ring
    rw [hEq]
    exact qPochhammerInf_mul_zpow_ne_zero hq0 hq1 (shiftParam_mul_ne_zpow_q u hq0 hgen_mul r t) 0
  rw [← trigBetaDesingRHS_eq_raw hq0 hq1 ha0 hden_sum hden_pair, hsum_u, zpow_zero, one_mul,
    mul_one, ← prod_shiftParam_eq hq0 hsum_u]
  congr 1
  refine Finset.prod_congr rfl fun r _ ↦ Finset.prod_congr rfl fun t _ ↦ ?_
  have h1 : q * s ^ (u r + u t) / (a r * a t) =
      q / (shiftParam q a (-u) r * shiftParam q a (-u) t) := by
    dsimp only [shiftParam, Pi.neg_apply]
    rw [zpow_add₀ hs0, zpow_neg, zpow_neg]
    dsimp only [s]
    field_simp [ha0 r, ha0 t, zpow_ne_zero (u r) hs0, zpow_ne_zero (u t) hs0]
  have h2 : s ^ (u r + u t) * (a r * a t) = shiftParam q a u r * shiftParam q a u t := by
    dsimp only [shiftParam]; rw [zpow_add₀ hs0]; ring
  rw [h1, h2]

private lemma qTheta_bt_sq_inv_eq {q : ℂ} {a : Fin 4 → ℂ} (u : Fin 4 → ℤ)
    (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (ha0 : ∀ i : Fin 4, a i ≠ 0) (j : Fin 4) :
    TauCeti.qTheta q ((shiftParam q a (-u) j ^ 2)⁻¹) =
      q ^ (u j) * a j ^ (4 * u j) * TauCeti.qTheta q ((shiftParam q a u j ^ 2)⁻¹) := by
  set s : ℂ := q ^ (1 / 2 : ℂ)
  have hs0 : s ≠ 0 := cpow_half_ne_zero hq0
  have hb0 : shiftParam q a u j ≠ 0 := shiftParam_ne_zero u hq0 ha0 j
  have harg : (shiftParam q a (-u) j ^ 2)⁻¹ = q ^ (2 * u j) * (shiftParam q a u j ^ 2)⁻¹ := by
    have hbt : shiftParam q a (-u) j = q ^ (-u j) * shiftParam q a u j := by
      dsimp only [shiftParam, Pi.neg_apply]
      rw [show q ^ (-u j) = s ^ (2 * (-u j)) from (cpow_half_two_mul q (-u j)).symm,
        mul_left_comm, ← zpow_add₀ hs0, show 2 * -u j + u j = -u j by ring]
    rw [hbt, mul_pow, mul_inv, ← zpow_natCast (q ^ (-u j)) 2, ← zpow_mul, ← zpow_neg]
    congr 2; push_cast; ring
  rw [harg, qTheta_mul_zpow hq0 hq1 (inv_ne_zero (pow_ne_zero 2 hb0)) (2 * u j)]
  have hsign : (-1 : ℂ) ^ (2 * u j) = 1 := by
    rw [zpow_mul, show (-1 : ℂ) ^ (2 : ℤ) = 1 by norm_num, one_zpow]
  have hdiv : 2 * u j * (2 * u j - 1) / 2 = u j * (2 * u j - 1) := by
    rw [mul_assoc, Int.mul_ediv_cancel_left _ (by decide : (2 : ℤ) ≠ 0)]
  have hbj : ((shiftParam q a u j ^ 2)⁻¹) ^ (-(2 * u j)) =
      a j ^ (4 * u j) * q ^ (2 * u j ^ 2) := by
    rw [inv_zpow', neg_neg, ← zpow_natCast (shiftParam q a u j) 2, ← zpow_mul]
    dsimp only [shiftParam]
    rw [mul_zpow, ← zpow_mul,
      show u j * ((2 : ℕ) * (2 * u j)) = 2 * (2 * u j ^ 2) by push_cast; ring,
      cpow_half_two_mul]
    congr 1; push_cast; ring_nf
  have hqcomb : q ^ (-(u j * (2 * u j - 1))) * q ^ (2 * u j ^ 2) = q ^ (u j) := by
    rw [← zpow_add₀ hq0]; congr 1; ring
  rw [hsign, one_mul, hdiv, hbj]
  linear_combination (a j ^ (4 * u j) * TauCeti.qTheta q ((shiftParam q a u j ^ 2)⁻¹)) * hqcomb

private lemma residue_sum_term_eq_theta_quot {q : ℂ} {a : Fin 4 → ℂ} (u : Fin 4 → ℤ)
    (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1)
    (ha : ∀ j : Fin 4, ‖a j‖ < 1) (ha0 : ∀ j : Fin 4, a j ≠ 0)
    (hbal : ‖q‖ < ‖∏ j : Fin 4, a j‖) (hsum_u : ∑ i : Fin 4, u i = 0)
    (hgen_div : ∀ j k : Fin 4, j ≠ k → ∀ m : ℤ, a j / a k ≠ (q ^ (1 / 2 : ℂ)) ^ m)
    (hgen_mul : ∀ j k : Fin 4, ∀ m : ℤ, a j * a k ≠ (q ^ (1 / 2 : ℂ)) ^ m)
    (j : Fin 4) :
    let b : Fin 4 → ℂ := shiftParam q a u
    let bt : Fin 4 → ℂ := shiftParam q a (-u)
    trigBetaResidue q a u (u j) j 0 *
      (TauCeti.qPochhammerInf (b j ^ 2 * q) q *
        (∏ r ∈ Finset.univ.erase j, ∏ t ∈ (Finset.univ.erase j).filter (r < ·),
          TauCeti.qPochhammerInf (q / (b r * b t)) q) /
        ((∏ k ∈ Finset.univ.erase j, TauCeti.qPochhammerInf (q * b j / b k) q) *
          TauCeti.qPochhammerInf (q / ∏ i : Fin 4, b i) q)) *
      (TauCeti.qPochhammerInf (bt j ^ 2 * q) q *
        (∏ r ∈ Finset.univ.erase j, ∏ t ∈ (Finset.univ.erase j).filter (r < ·),
          TauCeti.qPochhammerInf (q / (bt r * bt t)) q) /
        ((∏ k ∈ Finset.univ.erase j, TauCeti.qPochhammerInf (q * bt j / bt k) q) *
          TauCeti.qPochhammerInf (q / ∏ i : Fin 4, bt i) q)) =
      (trigBetaDesingRHS q a u / TauCeti.qTheta q (∏ i : Fin 4, b i)) *
        (TauCeti.qTheta q ((b j ^ 2)⁻¹) *
          (∏ r ∈ Finset.univ.erase j, ∏ t ∈ (Finset.univ.erase j).filter (r < ·),
            TauCeti.qTheta q (b r * b t)) /
          (∏ k ∈ Finset.univ.erase j, TauCeti.qTheta q (b k / b j))) := by
  dsimp only
  set b : Fin 4 → ℂ := shiftParam q a u
  set bt : Fin 4 → ℂ := shiftParam q a (-u)
  have hb0 : ∀ i : Fin 4, b i ≠ 0 := shiftParam_ne_zero u hq0 ha0
  have hsum_neg : ∑ i : Fin 4, (-u) i = 0 := by simp [hsum_u]
  have hA_eq : (∏ i : Fin 4, bt i) = ∏ i : Fin 4, b i := by
    rw [prod_shiftParam_eq hq0 hsum_neg, prod_shiftParam_eq hq0 hsum_u]
  set Nbt1 := ∏ k ∈ Finset.univ.erase j, TauCeti.qPochhammerInf (q / (bt k * bt j)) q
  set Nbt2 := ∏ r ∈ Finset.univ.erase j, ∏ t ∈ (Finset.univ.erase j).filter (r < ·),
    TauCeti.qPochhammerInf (q / (bt r * bt t)) q
  set Db1 := ∏ k ∈ Finset.univ.erase j, TauCeti.qPochhammerInf (b k * b j) q
  set Db2 := ∏ r ∈ Finset.univ.erase j, ∏ t ∈ (Finset.univ.erase j).filter (r < ·),
    TauCeti.qPochhammerInf (b r * b t) q
  set Qb := ∏ r ∈ Finset.univ.erase j, ∏ t ∈ (Finset.univ.erase j).filter (r < ·),
    TauCeti.qPochhammerInf (q / (b r * b t)) q
  set T1 := ∏ k ∈ Finset.univ.erase j, TauCeti.qPochhammerInf (b k / b j) q
  set T2 := ∏ k ∈ Finset.univ.erase j, TauCeti.qPochhammerInf (q * b j / b k) q
  set Qbt := ∏ k ∈ Finset.univ.erase j, TauCeti.qPochhammerInf (q * bt j / bt k) q
  set IA := TauCeti.qPochhammerInf (∏ i : Fin 4, b i) q
  set IqA := TauCeti.qPochhammerInf (q / ∏ i : Fin 4, b i) q
  have hA_inf_ne : IA ≠ 0 := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq1
    (by rw [prod_shiftParam_eq hq0 hsum_u]; exact norm_prod_fin4_lt_one ha)
  have hqA_inf_ne : IqA ≠ 0 := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq1 (by
    rw [norm_div, prod_shiftParam_eq hq0 hsum_u]
    exact (div_lt_one (norm_pos_iff.mpr (Finset.prod_ne_zero_iff.mpr fun i _ ↦ ha0 i))).mpr hbal)
  have hthetaA : TauCeti.qTheta q (∏ i : Fin 4, b i) = IA * IqA := by
    rw [TauCeti.qTheta_eq_qPochhammerInf_mul hq1, ← div_eq_mul_inv]
  have hbt_quot_ne : Qbt ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k hk ↦ by
    rw [show q * bt j / bt k = (bt j / bt k) * q ^ (1 : ℤ) by rw [zpow_one]; ring]
    exact qPochhammerInf_mul_zpow_ne_zero hq0 hq1
      (shiftParam_div_ne_zpow_q (-u) hq0 hgen_div (Finset.ne_of_mem_erase hk).symm) 1
  have hpair_b_ne : Db2 ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun r _ ↦ Finset.prod_ne_zero_iff.mpr fun t _ ↦ by
      simpa using qPochhammerInf_mul_zpow_ne_zero hq0 hq1
        (shiftParam_mul_ne_zpow_q u hq0 hgen_mul r t) 0
  have hdiag_b : (1 - b j ^ 2) * TauCeti.qPochhammerInf (b j ^ 2 * q) q /
      TauCeti.qPochhammerInf (b j ^ 2) q = 1 := by
    rw [TauCeti.qPochhammerInf_eq_mul_shift hq1 (b j ^ 2)]
    exact div_self (by
      rw [← TauCeti.qPochhammerInf_eq_mul_shift hq1 (b j ^ 2)]
      simpa [sq] using qPochhammerInf_mul_zpow_ne_zero hq0 hq1
        (shiftParam_mul_ne_zpow_q u hq0 hgen_mul j j) 0)
  have hdiag_bt : (1 - bt j ^ (-2 : ℤ)) * TauCeti.qPochhammerInf (q / bt j ^ 2) q *
      TauCeti.qPochhammerInf (bt j ^ 2 * q) q =
      q ^ (u j) * a j ^ (4 * u j) * TauCeti.qTheta q ((b j ^ 2)⁻¹) := by
    rw [← qTheta_bt_sq_inv_eq u hq0 hq1 ha0 j, TauCeti.qTheta_eq_qPochhammerInf_mul hq1,
      TauCeti.qPochhammerInf_eq_mul_shift hq1 (bt j ^ 2)⁻¹, inv_inv,
      show bt j ^ (-2 : ℤ) = (bt j ^ 2)⁻¹ by
        rw [zpow_neg, show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast],
      show (bt j ^ 2)⁻¹ * q = q / bt j ^ 2 by ring, mul_comm (bt j ^ 2) q]
  have hprod_Ioi_num :
      (∏ r : Fin 4, ∏ t ∈ Finset.Ioi r, TauCeti.qPochhammerInf (q / (bt r * bt t)) q) =
        Nbt1 * Nbt2 := by
    rw [prod_Ioi_split j (fun r t ↦ TauCeti.qPochhammerInf (q / (bt r * bt t)) q)
      (fun r t ↦ by rw [mul_comm (bt r) (bt t)])]
    congr 1; exact Finset.prod_congr rfl fun k _ ↦ by rw [mul_comm (bt j) (bt k)]
  have hprod_Ioi_den :
      (∏ r : Fin 4, ∏ t ∈ Finset.Ioi r, TauCeti.qPochhammerInf (b r * b t) q) = Db1 * Db2 := by
    rw [prod_Ioi_split j (fun r t ↦ TauCeti.qPochhammerInf (b r * b t) q)
      (fun r t ↦ by rw [mul_comm (b r) (b t)])]
    congr 1; exact Finset.prod_congr rfl fun k _ ↦ by rw [mul_comm (b j) (b k)]
  have htheta_pairs :
      (∏ r ∈ Finset.univ.erase j, ∏ t ∈ (Finset.univ.erase j).filter (r < ·),
          TauCeti.qTheta q (b r * b t)) = Db2 * Qb := by
    simp_rw [TauCeti.qTheta_eq_qPochhammerInf_mul hq1, ← div_eq_mul_inv, Finset.prod_mul_distrib]
    rfl
  have htheta_den : (∏ k ∈ Finset.univ.erase j, TauCeti.qTheta q (b k / b j)) = T1 * T2 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [TauCeti.qTheta_eq_qPochhammerInf_mul hq1,
      show q * (b k / b j)⁻¹ = q * b j / b k by field_simp [hb0 j, hb0 k]]
  have hRHS : trigBetaDesingRHS q a u = (IA / IqA) * ((Nbt1 * Nbt2) / (Db1 * Db2)) := by
    rw [desingRHS_sum_zero_eq_raw u hq0 hq1 ha0 hbal hsum_u hgen_mul, ← hprod_Ioi_num,
      ← hprod_Ioi_den]
    simp only [Finset.prod_div_distrib]; rfl
  have hr0_prod :
      (∏ i ∈ Finset.univ.erase j,
        (TauCeti.qPochhammerInf (q / (bt i * bt j)) q *
            TauCeti.qPochhammerInf (q * bt j / bt i) q /
          (TauCeti.qPochhammerInf (b i * b j) q * TauCeti.qPochhammerInf (b i / b j) q))) =
      (Nbt1 * Qbt) / (Db1 * T1) := by
    rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  have hqu0 : q ^ (u j) * a j ^ (4 * u j) ≠ 0 :=
    mul_ne_zero (zpow_ne_zero _ hq0) (zpow_ne_zero _ (ha0 j))
  rw [trigBetaResidue_at_zero_eq u hq0 hq1 ha0 hgen_div hgen_mul j, hr0_prod, hA_eq, hRHS, hthetaA,
    htheta_pairs, htheta_den]
  have hstep1 :
      ((1 - b j ^ 2) * (1 - bt j ^ (-2 : ℤ)) / (q ^ (u j) * a j ^ (4 * u j))) *
        (TauCeti.qPochhammerInf (q / bt j ^ 2) q / TauCeti.qPochhammerInf (b j ^ 2) q) *
        (Nbt1 * Qbt / (Db1 * T1)) *
        (TauCeti.qPochhammerInf (b j ^ 2 * q) q * Qb / (T2 * IqA)) *
        (TauCeti.qPochhammerInf (bt j ^ 2 * q) q * Nbt2 / (Qbt * IqA)) =
      ((1 - b j ^ 2) * TauCeti.qPochhammerInf (b j ^ 2 * q) q /
          TauCeti.qPochhammerInf (b j ^ 2) q) *
        (((1 - bt j ^ (-2 : ℤ)) * TauCeti.qPochhammerInf (q / bt j ^ 2) q *
          TauCeti.qPochhammerInf (bt j ^ 2 * q) q) / (q ^ (u j) * a j ^ (4 * u j))) *
        (Qbt / Qbt) *
        ((Nbt1 * Nbt2 / Db1) * Qb / (T1 * T2 * IqA * IqA)) := by ring
  rw [hstep1, hdiag_b, hdiag_bt, mul_div_cancel_left₀ _ hqu0, div_self hbt_quot_ne, one_mul,
    mul_one]
  field_simp [hA_inf_ne, hqA_inf_ne, hpair_b_ne]

/-- Evaluation of `QCalculus.trigBetaLHS` against `QCalculus.trigBetaDesingRHS` at zero flux sum
$\sum_{i=0}^{3} u_i = 0$ for generic balanced parameters. -/
theorem trigBetaLHS_eq_desingRHS_sum_zero_generic
    {q : ℂ} {a : Fin 4 → ℂ} {u : Fin 4 → ℤ}
    (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1)
    (ha : ∀ j : Fin 4, ‖a j‖ < 1) (ha0 : ∀ j : Fin 4, a j ≠ 0)
    (hbal : ‖q‖ < ‖∏ j : Fin 4, a j‖) (hsum_u : ∑ i : Fin 4, u i = 0)
    (hgen_div : ∀ j k : Fin 4, j ≠ k → ∀ m : ℤ, a j / a k ≠ (q ^ (1 / 2 : ℂ)) ^ m)
    (hgen_mul : ∀ j k : Fin 4, ∀ m : ℤ, a j * a k ≠ (q ^ (1 / 2 : ℂ)) ^ m) :
    trigBetaLHS q a u = trigBetaDesingRHS q a u := by
  set b : Fin 4 → ℂ := shiftParam q a u
  set bt : Fin 4 → ℂ := shiftParam q a (-u)
  have hb0 : ∀ i : Fin 4, b i ≠ 0 := shiftParam_ne_zero u hq0 ha0
  have hbt0 : ∀ i : Fin 4, bt i ≠ 0 := shiftParam_ne_zero (-u) hq0 ha0
  have hsum_neg : ∑ i : Fin 4, (-u) i = 0 := by simp [hsum_u]
  have hbal_b : ‖q‖ < ‖∏ i : Fin 4, b i‖ := by rwa [prod_shiftParam_eq hq0 hsum_u]
  have hbal_bt : ‖q‖ < ‖∏ i : Fin 4, bt i‖ := by rwa [prod_shiftParam_eq hq0 hsum_neg]
  have hden_shift : ∀ v : Fin 4 → ℤ, ∀ j k : Fin 4, j ≠ k →
      TauCeti.qPochhammerInf (q * shiftParam q a v j / shiftParam q a v k) q ≠ 0 :=
    fun v j k hjk ↦ by
      rw [show q * shiftParam q a v j / shiftParam q a v k =
        (shiftParam q a v j / shiftParam q a v k) * q ^ (1 : ℤ) by rw [zpow_one]; ring]
      exact qPochhammerInf_mul_zpow_ne_zero hq0 hq1 (shiftParam_div_ne_zpow_q v hq0 hgen_div hjk) 1
  have hfac : ∀ (j : Fin 4) (k l : ℕ),
      trigBetaResidue q a u ((k : ℤ) - (l : ℤ) + u j) j (min k l) =
        trigBetaResidue q a u (u j) j 0 * sixPhiFiveEraseTerm q b j k *
          sixPhiFiveEraseTerm q bt j l := fun j k l ↦
    trigBetaResidue_bijection_factorization hq0 hq1 ha0 hgen_div hgen_mul j k l
  have hsum_prod : ∀ j : Fin 4, Summable (fun p : ℤ × ℕ ↦ trigBetaResidue q a u p.1 j p.2) := by
    intro j
    have h1 := (sixPhiFive_erase_summable_and_tsum hq1 hb0 hbal_b (hden_shift u) j).1
    have h2 := (sixPhiFive_erase_summable_and_tsum hq1 hbt0 hbal_bt (hden_shift (-u)) j).1
    have hprod_nn : Summable fun p : ℕ × ℕ ↦
        ‖trigBetaResidue q a u (u j) j 0 * sixPhiFiveEraseTerm q b j p.1 *
          sixPhiFiveEraseTerm q bt j p.2‖ :=
      ((h1.mul_of_nonneg h2 (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)).mul_left
        ‖trigBetaResidue q a u (u j) j 0‖).congr fun p ↦ by simp only [norm_mul, mul_assoc]
    have hsum_nat : Summable fun p : ℕ × ℕ ↦
        trigBetaResidue q a u (residueIndexEquiv (u j) p).1 j (residueIndexEquiv (u j) p).2 :=
      hprod_nn.of_norm.congr fun p ↦ (hfac j p.1 p.2).symm
    exact (Equiv.summable_iff (residueIndexEquiv (u j))).mp hsum_nat
  have hsum_y : ∀ j : Fin 4, Summable (fun y : ℤ ↦ ∑' n : ℕ, trigBetaResidue q a u y j n) :=
    fun j ↦ (((Equiv.hasSum_iff (Equiv.sigmaEquivProd ℤ ℕ)).mpr (hsum_prod j).hasSum).sigma
      fun y ↦ ((hsum_prod j).prod_factor y).hasSum).summable
  have htsum_j : ∀ j : Fin 4,
      (∑' y : ℤ, ∑' n : ℕ, trigBetaResidue q a u y j n) =
        (trigBetaDesingRHS q a u / TauCeti.qTheta q (∏ i : Fin 4, b i)) *
          (TauCeti.qTheta q ((b j ^ 2)⁻¹) *
            (∏ r ∈ Finset.univ.erase j, ∏ t ∈ (Finset.univ.erase j).filter (r < ·),
              TauCeti.qTheta q (b r * b t)) /
            (∏ k ∈ Finset.univ.erase j, TauCeti.qTheta q (b k / b j))) := by
    intro j
    have hprod_nat : Summable fun p : ℕ × ℕ ↦
        trigBetaResidue q a u (u j) j 0 * sixPhiFiveEraseTerm q b j p.1 *
          sixPhiFiveEraseTerm q bt j p.2 :=
      ((Equiv.summable_iff (residueIndexEquiv (u j))).mpr (hsum_prod j)).congr fun p ↦
        hfac j p.1 p.2
    calc (∑' y : ℤ, ∑' n : ℕ, trigBetaResidue q a u y j n)
        = ∑' p : ℤ × ℕ, trigBetaResidue q a u p.1 j p.2 :=
          ((hsum_prod j).tsum_prod' (hsum_prod j).prod_factor).symm
      _ = ∑' p : ℕ × ℕ,
            trigBetaResidue q a u (residueIndexEquiv (u j) p).1 j (residueIndexEquiv (u j) p).2 :=
          ((residueIndexEquiv (u j)).tsum_eq
            (fun p : ℤ × ℕ ↦ trigBetaResidue q a u p.1 j p.2)).symm
      _ = ∑' p : ℕ × ℕ, trigBetaResidue q a u (u j) j 0 * sixPhiFiveEraseTerm q b j p.1 *
            sixPhiFiveEraseTerm q bt j p.2 :=
          tsum_congr fun p ↦ hfac j p.1 p.2
      _ = ∑' k : ℕ, ∑' l : ℕ, trigBetaResidue q a u (u j) j 0 * sixPhiFiveEraseTerm q b j k *
            sixPhiFiveEraseTerm q bt j l :=
          hprod_nat.tsum_prod' hprod_nat.prod_factor
      _ = trigBetaResidue q a u (u j) j 0 * (∑' k : ℕ, sixPhiFiveEraseTerm q b j k) *
            (∑' l : ℕ, sixPhiFiveEraseTerm q bt j l) := by
          simp_rw [tsum_mul_left, tsum_mul_right, tsum_mul_left]
      _ = _ := by
          rw [(sixPhiFive_erase_summable_and_tsum hq1 hb0 hbal_b (hden_shift u) j).2,
            (sixPhiFive_erase_summable_and_tsum hq1 hbt0 hbal_bt (hden_shift (-u)) j).2]
          exact residue_sum_term_eq_theta_quot u hq0 hq1 ha ha0 hbal hsum_u hgen_div hgen_mul j
  have htheta_pair : ∀ j k : Fin 4, j ≠ k → TauCeti.qTheta q (b k / b j) ≠ 0 := fun j k hjk ↦
    TauCeti.qTheta_ne_zero hq1 (shiftParam_div_ne_zpow_q u hq0 hgen_div hjk.symm)
  have hthetaA_ne : TauCeti.qTheta q (∏ i : Fin 4, b i) ≠ 0 := by
    rw [TauCeti.qTheta_eq_qPochhammerInf_mul hq1]
    refine mul_ne_zero
      (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq1
        (by rw [prod_shiftParam_eq hq0 hsum_u]; exact norm_prod_fin4_lt_one ha))
      (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq1 ?_)
    rw [← div_eq_mul_inv, norm_div, prod_shiftParam_eq hq0 hsum_u]
    exact (div_lt_one (norm_pos_iff.mpr (Finset.prod_ne_zero_iff.mpr fun i _ ↦ ha0 i))).mpr hbal
  rw [trigBetaLHS_def]
  calc (∑' y : ℤ, trigBetaKernelTerm q a u y)
      = ∑' y : ℤ, (1 / 2 : ℂ) * ∑ j : Fin 4, ∑' n : ℕ, trigBetaResidue q a u y j n :=
        tsum_congr fun y ↦ trigBetaKernelTerm_eq_tsum_residues hq0 hq1 ha ha0 hbal hgen_div y
    _ = (1 / 2 : ℂ) * ∑' y : ℤ, ∑ j : Fin 4, ∑' n : ℕ, trigBetaResidue q a u y j n :=
        tsum_mul_left
    _ = (1 / 2 : ℂ) * ∑ j : Fin 4, ∑' y : ℤ, ∑' n : ℕ, trigBetaResidue q a u y j n := by
        rw [Summable.tsum_finsetSum fun j _ ↦ hsum_y j]
    _ = (1 / 2 : ℂ) *
          ((trigBetaDesingRHS q a u / TauCeti.qTheta q (∏ i : Fin 4, b i)) *
            ∑ j : Fin 4,
              TauCeti.qTheta q ((b j ^ 2)⁻¹) *
                (∏ r ∈ Finset.univ.erase j, ∏ t ∈ (Finset.univ.erase j).filter (r < ·),
                  TauCeti.qTheta q (b r * b t)) /
                (∏ k ∈ Finset.univ.erase j, TauCeti.qTheta q (b k / b j))) := by
        congr 1
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ htsum_j j
    _ = (1 / 2 : ℂ) *
          ((trigBetaDesingRHS q a u / TauCeti.qTheta q (∏ i : Fin 4, b i)) *
            (2 * TauCeti.qTheta q (∏ i : Fin 4, b i))) := by
        rw [qTheta_fourTerm_sum hq0 hq1 hb0 htheta_pair]
    _ = trigBetaDesingRHS q a u := by
        field_simp [hthetaA_ne]

end SummationAndThetaReduction

/-! ### Main Evaluation at Zero Flux Sum -/

section MainTheorem

/-- Evaluation of the desingularized $S^2 \times S^1$ trigonometric beta integral at zero discrete
flux sum: for $q \ne 0$, $\lVert q \rVert < 1$, $a \in (\mathbb{C} \setminus \{0\})^4$ with
$\lVert a_j \rVert < 1$ and $\lVert q \rVert < \lVert \prod_j a_j \rVert$, and
$\sum_{i=0}^{3} u_i = 0$, the bilateral contour sum `QCalculus.trigBetaLHS q a u` equals the
closed-form product `QCalculus.trigBetaDesingRHS q a u`. -/
theorem trigBetaLHS_eq_desingRHS_sum_zero {q : ℂ} {a : Fin 4 → ℂ} {u : Fin 4 → ℤ}
    (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1)
    (ha : ∀ j : Fin 4, ‖a j‖ < 1) (ha0 : ∀ j : Fin 4, a j ≠ 0)
    (hbal : ‖q‖ < ‖∏ j : Fin 4, a j‖) (hsum_u : ∑ i : Fin 4, u i = 0) :
    trigBetaLHS q a u = trigBetaDesingRHS q a u :=
  trigBetaLHS_eq_desingRHS_of_generic hq0 hq1 u
    (fun _ ha' ha0' hbal' hgen_div hgen_mul ↦
      trigBetaLHS_eq_desingRHS_sum_zero_generic hq0 hq1 ha' ha0' hbal' hsum_u hgen_div hgen_mul)
    ha ha0 hbal

end MainTheorem

end QCalculus
