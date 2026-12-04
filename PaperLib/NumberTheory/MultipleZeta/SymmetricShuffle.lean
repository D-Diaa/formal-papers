module

public import PaperLib.NumberTheory.MultipleZeta.ShuffleComparison
public import PaperLib.NumberTheory.MultipleZeta.SymmetricMultipleZeta
public import PaperLib.NumberTheory.MultipleZeta.SymmetricShuffleMap

/-!
# Kaneko--Zagier Symmetric Shuffle Relation

This module constructs the shuffle-regularized symmetric multiple zeta sum
$\zeta_{\mathcal{S}}^{\mathrm{sh}} : \mathfrak{H} \to \mathcal{Z}$ and proves the repeated-unit
cancellation modulo $\pi^2 \mathcal{Z}$, the congruence
$\pi_{\mathcal{S}}(\zeta_{\mathcal{S}}^*(h)) =
\pi_{\mathcal{S}}(\zeta_{\mathcal{S}}^{\mathrm{sh}}(h))$ on $\mathfrak{H}^1$, and the
unconditional Kaneko--Zagier symmetric shuffle relation
(`\label{thm:symmetric_mzv_double_shuffle}` part (d)):

1. **Shuffle-regularized symmetric sum**:
   - `MultipleZeta.symmetricMZVShufflePre`:
     $\zeta_{\mathcal{S}}^{\mathrm{sh}} = \zeta^{\mathrm{sh}} \circ \Psi :
     \mathfrak{H} \to \mathcal{Z}$.
   - `MultipleZeta.symmetricMZVShufflePre_shuffle`:
     $\zeta_{\mathcal{S}}^{\mathrm{sh}}(f \mathbin{\mathrm{sh}} g)
       = \zeta_{\mathcal{S}}^{\mathrm{sh}}(f\,\rho(g))$ in $\mathcal{Z}$ for all
     $f \in \mathfrak{H}$ and $g \in \mathfrak{H}^1$.
2. **Repeated-unit cancellation modulo $\pi^2 \mathcal{Z}$**:
   - `MultipleZeta.mkSymmetricMZV_sum_replicate_one`:
     $\pi_{\mathcal{S}}\bigl(\sum_{a + b = c} (-1)^b\,\zeta^*(\{1\}^a)\,\zeta^*(\{1\}^b)\bigr)
       = \delta_{c, 0}$ in $\mathcal{Z}_{\mathcal{S}}$.
3. **Congruence and Kaneko--Zagier symmetric shuffle relation**:
   - `MultipleZeta.mkSymmetricMZV_symmetricMZVPre_eq_shufflePre`:
     $\pi_{\mathcal{S}}(\zeta_{\mathcal{S}}^*(h))
       = \pi_{\mathcal{S}}(\zeta_{\mathcal{S}}^{\mathrm{sh}}(h))$ for all $h \in \mathfrak{H}^1$.
   - `MultipleZeta.hoffmanEval_symmetricMultipleZeta_shuffle`:
     $\zeta_{\mathcal{S}}(f \mathbin{\mathrm{sh}} g) = \zeta_{\mathcal{S}}(f\,\rho(g))$ in
     $\mathcal{Z}_{\mathcal{S}}$ for all $f, g \in \mathfrak{H}^1$.

## Main declarations

- `MultipleZeta.symmetricMZVShufflePre`, `MultipleZeta.symmetricMZVShufflePre_shuffle`
- `MultipleZeta.mkSymmetricMZV_sum_replicate_one`
- `MultipleZeta.mkSymmetricMZV_symmetricMZVPre_eq_shufflePre`
- `MultipleZeta.hoffmanEval_symmetricMultipleZeta_shuffle`
-/

@[expose] public section

namespace MultipleZeta

open Finset

/-! ### Section 1: Shuffle-Regularized Symmetric Multiple Zeta Sum -/

section SymmetricShufflePre

/-- The shuffle-regularized symmetric multiple zeta sum
$\zeta_{\mathcal{S}}^{\mathrm{sh}} = \zeta^{\mathrm{sh}} \circ \Psi :
\mathfrak{H} \to \mathcal{Z}$. -/
noncomputable def symmetricMZVShufflePre : HoffmanAlgebra →ₗ[ℚ] mzvSubalgebra :=
  shuffleReg.comp hoffmanSymmetricShuffleMap

lemma symmetricMZVShufflePre_def (f : HoffmanAlgebra) :
    symmetricMZVShufflePre f = shuffleReg (hoffmanSymmetricShuffleMap f) := rfl

lemma symmetricMZVShufflePre_single (w : HoffmanWord) (c : ℚ) :
    symmetricMZVShufflePre (MonoidAlgebra.single w c) =
      c • ((hoffmanWordDeconcat w).map fun p ↦
        shuffleReg (MonoidAlgebra.single p.1 1) *
          shuffleReg (hoffmanSignedRev (MonoidAlgebra.single p.2 1))).sum := by
  rw [symmetricMZVShufflePre_def, hoffmanSymmetricShuffleMap_single, map_smul, map_list_sum,
    List.map_map]
  exact congrArg (c • ·) (congrArg List.sum (List.map_congr_left fun p _ ↦ shuffleReg_shuffle _ _))

@[simp, grind =]
theorem symmetricMZVShufflePre_one : symmetricMZVShufflePre 1 = 1 := by
  rw [symmetricMZVShufflePre_def, hoffmanSymmetricShuffleMap_one, shuffleReg_one]

/-- **Exact shuffle identity for $\zeta_{\mathcal{S}}^{\mathrm{sh}}$**: for all
$f \in \mathfrak{H}$ and $g \in \mathfrak{H}^1$,
$$\zeta_{\mathcal{S}}^{\mathrm{sh}}(f \mathbin{\mathrm{sh}} g)
  = \zeta_{\mathcal{S}}^{\mathrm{sh}}\bigl(f\,\rho(g)\bigr) \quad \text{in } \mathcal{Z}.$$ -/
theorem symmetricMZVShufflePre_shuffle (f : HoffmanAlgebra) {g : HoffmanAlgebra}
    (hg : g ∈ HoffmanOne) :
    symmetricMZVShufflePre (hoffmanShuffle f g) =
      symmetricMZVShufflePre (f * hoffmanSignedRev g) := by
  rw [symmetricMZVShufflePre_def, symmetricMZVShufflePre_def,
    hoffmanSymmetricShuffleMap_shuffle f hg]

end SymmetricShufflePre

/-! ### Section 2: Repeated-Unit Cancellation Modulo $\pi^2 \mathcal{Z}$ -/

section ReplicateOneCancellation

/-- **Repeated-unit cancellation modulo $\pi^2 \mathcal{Z}$**: for every $c \in \mathbb{N}$,
$$\pi_{\mathcal{S}}\!\left(
  \sum_{b_1 + b_2 = c} (-1)^{b_2}\,\zeta^*\bigl(\{1\}^{b_1}\bigr)\,\zeta^*\bigl(\{1\}^{b_2}\bigr)
\right) = \begin{cases} 1 & c = 0, \\ 0 & c > 0 \end{cases}$$
in $\mathcal{Z}_{\mathcal{S}}$. -/
theorem mkSymmetricMZV_sum_replicate_one (c : ℕ) :
    mkSymmetricMZV
      (∑ p ∈ Finset.antidiagonal c,
        (-1 : mzvSubalgebra) ^ p.2 *
          harmonicRegList (List.replicate p.1 1) *
          harmonicRegList (List.replicate p.2 1)) =
      if c = 0 then 1 else 0 := by
  let E : ℕ → SymmetricMZVQuot := fun n ↦
    mkSymmetricMZV (harmonicRegList (List.replicate n 1))
  let α : ℕ → SymmetricMZVQuot := fun k ↦
    (-1 : SymmetricMZVQuot) ^ (k - 1) * mkSymmetricMZV (harmonicRegList [k])
  have hα_even_sign : ∀ k : ℕ, 2 ≤ k → (-1 : SymmetricMZVQuot) ^ k * α k = -α k := by
    intro k hk
    rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
    · have hzero : mkSymmetricMZV (harmonicRegList [2 * m]) = 0 :=
        mkSymmetricMZV_eq_zero_iff.mpr (riemannZeta_two_mul_mem_piSqIdeal (by omega))
      simp [α, hzero]
    · rw [Odd.neg_one_pow ⟨m, rfl⟩, neg_one_mul]
  have hrec_E : ∀ n : ℕ,
      ((n + 1 : ℕ) : SymmetricMZVQuot) * E (n + 1) =
        ∑ k ∈ Finset.Icc 2 (n + 1), α k * E (n + 1 - k) := fun n ↦ by
    have h := congrArg mkSymmetricMZV (harmonicRegList_replicate_one_recurrence n)
    simpa only [E, α, map_mul, map_natCast, map_sum, map_pow, map_neg, map_one] using h
  rw [map_sum]
  change (∑ p ∈ Finset.antidiagonal c,
      (-1 : SymmetricMZVQuot) ^ p.2 * E p.1 * E p.2) = if c = 0 then 1 else 0
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  induction c using Nat.strong_induction_on with
  | ind c _ =>
    cases c with
    | zero => simp [E]
    | succ n =>
      rw [ite_eq_right (Nat.succ_ne_zero n)]
      let S : ℕ → SymmetricMZVQuot := fun m ↦
        ∑ a ∈ Finset.range (m + 1), (-1 : SymmetricMZVQuot) ^ (m - a) * E a * E (m - a)
      change S (n + 1) = 0
      have hmul_zero : ((n + 1 : ℕ) : SymmetricMZVQuot) * S (n + 1) = 0 := by
        dsimp only [S]
        rw [Finset.mul_sum]
        have hsplit :
            ∑ a ∈ Finset.range (n + 1 + 1),
                ((n + 1 : ℕ) : SymmetricMZVQuot) *
                  ((-1 : SymmetricMZVQuot) ^ (n + 1 - a) * E a * E (n + 1 - a)) =
              (∑ a ∈ Finset.range (n + 2),
                (-1 : SymmetricMZVQuot) ^ (n + 1 - a) * ((a : SymmetricMZVQuot) * E a) *
                  E (n + 1 - a)) +
              ∑ a ∈ Finset.range (n + 2),
                (-1 : SymmetricMZVQuot) ^ (n + 1 - a) * E a *
                  (((n + 1 - a : ℕ) : SymmetricMZVQuot) * E (n + 1 - a)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun a ha ↦ ?_
          have ha_le : a ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
          have hcast : ((n + 1 : ℕ) : SymmetricMZVQuot) =
              (a : SymmetricMZVQuot) + ((n + 1 - a : ℕ) : SymmetricMZVQuot) := by
            rw [← Nat.cast_add, Nat.add_sub_of_le ha_le]
          rw [hcast]; ring
        rw [hsplit]
        have hrhs_sigma :
            ∑ k ∈ Finset.Icc 2 (n + 1), α k * S (n + 1 - k) =
              ∑ p ∈ (Finset.Icc 2 (n + 1)).sigma (fun k ↦ Finset.range (n + 1 - k + 1)),
                α p.1 * ((-1 : SymmetricMZVQuot) ^ (n + 1 - p.1 - p.2) *
                  E p.2 * E (n + 1 - p.1 - p.2)) := by
          dsimp only [S]
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_sigma']
        have hsum1 :
            ∑ a ∈ Finset.range (n + 2),
                (-1 : SymmetricMZVQuot) ^ (n + 1 - a) * ((a : SymmetricMZVQuot) * E a) *
                  E (n + 1 - a) =
              ∑ k ∈ Finset.Icc 2 (n + 1), α k * S (n + 1 - k) := by
          rw [Finset.sum_range_succ']
          simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero]
          have hstep1 :
              ∑ j ∈ Finset.range (n + 1),
                  (-1 : SymmetricMZVQuot) ^ (n + 1 - (j + 1)) *
                    (((j + 1 : ℕ) : SymmetricMZVQuot) * E (j + 1)) * E (n + 1 - (j + 1)) =
                ∑ j ∈ Finset.range (n + 1),
                  ∑ k ∈ Finset.Icc 2 (j + 1),
                    α k * ((-1 : SymmetricMZVQuot) ^ (n - j) * E (j + 1 - k) * E (n - j)) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [hrec_E j, Nat.succ_sub_succ_eq_sub, Finset.mul_sum, Finset.sum_mul]
            exact Finset.sum_congr rfl fun k _ ↦ by ring
          rw [hstep1, Finset.sum_sigma', hrhs_sigma]
          refine Finset.sum_bij (fun (x : (k : ℕ) × ℕ) _ ↦ (⟨x.2, x.1 + 1 - x.2⟩ : (k : ℕ) × ℕ))
            ?_ ?_ ?_ ?_
          · rintro ⟨j, k⟩ hjk
            simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc] at hjk ⊢; omega
          · rintro ⟨j₁, k₁⟩ h₁ ⟨j₂, k₂⟩ h₂ heq
            simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc] at h₁ h₂
            dsimp only at heq
            rcases Sigma.mk.inj_iff.mp heq with ⟨rfl, hsub⟩
            have hsub' := eq_of_heq hsub
            have hj : j₁ = j₂ := by omega
            subst hj; rfl
          · rintro ⟨k, a'⟩ hka
            simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range] at hka
            refine ⟨⟨a' + k - 1, k⟩, ?_, ?_⟩
            · simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc]; omega
            · refine Sigma.ext rfl (heq_of_eq ?_); dsimp only; omega
          · rintro ⟨j, k⟩ hjk
            simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc] at hjk
            dsimp only; rw [show n + 1 - k - (j + 1 - k) = n - j by omega]
        have hsum2 :
            ∑ a ∈ Finset.range (n + 2),
                (-1 : SymmetricMZVQuot) ^ (n + 1 - a) * E a *
                  (((n + 1 - a : ℕ) : SymmetricMZVQuot) * E (n + 1 - a)) =
              -(∑ k ∈ Finset.Icc 2 (n + 1), α k * S (n + 1 - k)) := by
          rw [← Finset.sum_range_reflect]
          have hrefl :
              (∑ j ∈ Finset.range (n + 2),
                (-1 : SymmetricMZVQuot) ^ (n + 1 - (n + 2 - 1 - j)) * E (n + 2 - 1 - j) *
                  (((n + 1 - (n + 2 - 1 - j) : ℕ) : SymmetricMZVQuot) *
                    E (n + 1 - (n + 2 - 1 - j)))) =
              ∑ b ∈ Finset.range (n + 2),
                (-1 : SymmetricMZVQuot) ^ b * E (n + 1 - b) *
                  ((b : SymmetricMZVQuot) * E b) := by
            refine Finset.sum_congr rfl fun b hb ↦ ?_
            have hb_le : b ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
            rw [show n + 2 - 1 - b = n + 1 - b by omega, show n + 1 - (n + 1 - b) = b by omega]
          rw [hrefl, Finset.sum_range_succ']
          simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero]
          have hstep2 :
              ∑ j ∈ Finset.range (n + 1),
                  (-1 : SymmetricMZVQuot) ^ (j + 1) * E (n + 1 - (j + 1)) *
                    (((j + 1 : ℕ) : SymmetricMZVQuot) * E (j + 1)) =
                -(∑ j ∈ Finset.range (n + 1),
                    ∑ k ∈ Finset.Icc 2 (j + 1),
                      α k * ((-1 : SymmetricMZVQuot) ^ (j + 1 - k) *
                        E (n - j) * E (j + 1 - k))) := by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [hrec_E j, Nat.succ_sub_succ_eq_sub, Finset.mul_sum, ← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            have hk_mem := Finset.mem_Icc.mp hk
            have hpow_split : (-1 : SymmetricMZVQuot) ^ (j + 1) =
                (-1 : SymmetricMZVQuot) ^ k * (-1 : SymmetricMZVQuot) ^ (j + 1 - k) := by
              rw [← pow_add, Nat.add_sub_of_le hk_mem.2]
            calc
              (-1 : SymmetricMZVQuot) ^ (j + 1) * E (n - j) * (α k * E (j + 1 - k))
                = ((-1 : SymmetricMZVQuot) ^ k * α k) *
                    ((-1 : SymmetricMZVQuot) ^ (j + 1 - k) * E (n - j) * E (j + 1 - k)) := by
                  rw [hpow_split]; ring
              _ = -(α k * ((-1 : SymmetricMZVQuot) ^ (j + 1 - k) *
                    E (n - j) * E (j + 1 - k))) := by
                  rw [hα_even_sign k hk_mem.1]; ring
          rw [hstep2, hrhs_sigma]
          congr 1
          rw [Finset.sum_sigma']
          refine Finset.sum_bij (fun (x : (k : ℕ) × ℕ) _ ↦ (⟨x.2, n - x.1⟩ : (k : ℕ) × ℕ))
            ?_ ?_ ?_ ?_
          · rintro ⟨j, k⟩ hjk
            simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc] at hjk ⊢; omega
          · rintro ⟨j₁, k₁⟩ h₁ ⟨j₂, k₂⟩ h₂ heq
            simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc] at h₁ h₂
            dsimp only at heq
            rcases Sigma.mk.inj_iff.mp heq with ⟨rfl, hsub⟩
            have hsub' := eq_of_heq hsub
            have hj : j₁ = j₂ := by omega
            subst hj; rfl
          · rintro ⟨k, a⟩ hka
            simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range] at hka
            refine ⟨⟨n - a, k⟩, ?_, ?_⟩
            · simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc]; omega
            · refine Sigma.ext rfl (heq_of_eq ?_); dsimp only; omega
          · rintro ⟨j, k⟩ hjk
            simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc] at hjk
            dsimp only; rw [show n + 1 - k - (n - j) = j + 1 - k by omega]
        rw [hsum1, hsum2, add_neg_cancel]
      have hq_nz : ((n + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
      have hsmul_eq : (((n + 1 : ℕ) : ℚ)⁻¹) • (((n + 1 : ℕ) : ℚ) • S (n + 1)) = 0 := by
        rw [Algebra.smul_def ((n + 1 : ℕ) : ℚ), map_natCast, hmul_zero, smul_zero]
      rwa [smul_smul, inv_mul_cancel₀ hq_nz, one_smul] at hsmul_eq

end ReplicateOneCancellation

/-! ### Section 3: Congruence $\pi_{\mathcal{S}}(\zeta_{\mathcal{S}}^*) =
\pi_{\mathcal{S}}(\zeta_{\mathcal{S}}^{\mathrm{sh}})$ and Symmetric Shuffle Theorem -/

section SymmetricShuffleCongruence

private def indexOfOneRuns : ℕ → List (ℕ × ℕ) → List ℕ
  | r₀, [] => List.replicate r₀ 1
  | r₀, (c, r) :: bs => List.replicate r₀ 1 ++ c :: indexOfOneRuns r bs

private def runsOfOne : List ℕ → ℕ × List (ℕ × ℕ)
  | [] => (0, [])
  | c :: ks =>
      let p := runsOfOne ks
      if c = 1 then (p.1 + 1, p.2) else (0, (c, p.1) :: p.2)

private lemma indexOfOneRuns_runsOfOne (k : List ℕ) :
    indexOfOneRuns (runsOfOne k).1 (runsOfOne k).2 = k := by
  induction k with
  | nil => rfl
  | cons c ks ih =>
    dsimp only [runsOfOne]
    split_ifs with hc
    · subst hc
      cases h : runsOfOne ks with
      | mk r₀ bs =>
        rw [h] at ih
        cases bs with
        | nil =>
          simp only [indexOfOneRuns, List.replicate_succ] at ih ⊢
          exact congrArg (1 :: ·) ih
        | cons b bs' =>
          rcases b with ⟨d, r⟩
          simp only [indexOfOneRuns, List.replicate_succ, List.cons_append] at ih ⊢
          exact congrArg (1 :: ·) ih
    · cases h : runsOfOne ks with
      | mk r₀ bs =>
        rw [h] at ih
        simp [indexOfOneRuns, ih]

private lemma runsOfOne_blocks_ge_two {k : List ℕ} (hk : ∀ x ∈ k, 1 ≤ x) :
    ∀ p ∈ (runsOfOne k).2, 2 ≤ p.1 := by
  induction k with
  | nil => simp [runsOfOne]
  | cons c ks ih =>
    have hc1 : 1 ≤ c := hk c List.mem_cons_self
    have hks : ∀ x ∈ ks, 1 ≤ x := fun x hx ↦ hk x (List.mem_cons_of_mem c hx)
    dsimp only [runsOfOne]
    split_ifs with hc
    · exact ih hks
    · intro p hp
      simp only [List.mem_cons] at hp
      rcases hp with rfl | hp'
      · dsimp only; omega
      · exact ih hks p hp'

private lemma indexOfOneRuns_pos {r₀ : ℕ} {bs : List (ℕ × ℕ)} (hbs : ∀ p ∈ bs, 2 ≤ p.1) :
    ∀ x ∈ indexOfOneRuns r₀ bs, 1 ≤ x := by
  induction bs generalizing r₀ with
  | nil => intro x hx; rw [indexOfOneRuns, List.mem_replicate] at hx; omega
  | cons p bs ih =>
    rcases p with ⟨c, r⟩
    have hc2 : 2 ≤ c := hbs (c, r) List.mem_cons_self
    have hbs' : ∀ q ∈ bs, 2 ≤ q.1 := fun q hq ↦ hbs q (List.mem_cons_of_mem _ hq)
    intro x hx
    simp only [indexOfOneRuns, List.mem_append, List.mem_replicate, List.mem_cons] at hx
    rcases hx with ⟨_, rfl⟩ | rfl | hx'
    · omega
    · omega
    · exact ih hbs' x hx'

private lemma hoffmanWordOfIndex_replicate_one_eq_y_pow (m : ℕ) :
    MonoidAlgebra.single (hoffmanWordOfIndex (List.replicate m 1)) (1 : ℚ) = hoffmanY ^ m := by
  induction m with
  | zero => rfl
  | succ m ihm =>
    rw [List.replicate_succ, hoffmanWordOfIndex_cons, Nat.sub_self, pow_zero, mul_one,
      pow_succ', ← ihm, hoffmanY_def, MonoidAlgebra.single_mul_single, one_mul]

private lemma single_wordOfIndex_append_replicate_one (k : List ℕ) (m : ℕ) :
    MonoidAlgebra.single (hoffmanWordOfIndex (k ++ List.replicate m 1)) (1 : ℚ) =
      MonoidAlgebra.single (hoffmanWordOfIndex k) 1 * hoffmanY ^ m := by
  rw [hoffmanWordOfIndex_append, ← hoffmanWordOfIndex_replicate_one_eq_y_pow,
    MonoidAlgebra.single_mul_single, one_mul]

private lemma mem_hoffmanZero_wordOfIndex_of_getLast {k : List ℕ}
    (hlast : ∀ hne : k ≠ [], 2 ≤ k.getLast hne) :
    MonoidAlgebra.single (hoffmanWordOfIndex k) (1 : ℚ) ∈ HoffmanZero := by
  refine single_mem_hoffmanZero ?_ 1
  cases k using List.reverseRecOn with
  | nil => exact isHoffmanZeroWord_one
  | append_singleton ks c =>
    have hc2 : 2 ≤ c := by simpa using hlast (by simp)
    rcases isHoffmanOneWord_wordOfIndex (ks ++ [c]) with h_eq1 | hy
    · exfalso
      have hlen := congrArg (fun w : HoffmanWord ↦ w.toList.length) h_eq1
      rw [hoffmanWordOfIndex_append, hoffmanWordOfIndex_cons, hoffmanWordOfIndex_nil, mul_one,
        FreeMonoid.toList_mul, FreeMonoid.toList_mul, FreeMonoid.toList_of, List.length_append,
        List.length_append, List.length_singleton] at hlen
      simp at hlen
    · refine Or.inr ⟨hy, ?_⟩
      rw [hoffmanWordOfIndex_append, hoffmanWordOfIndex_cons, hoffmanWordOfIndex_nil, mul_one,
        FreeMonoid.toList_mul, FreeMonoid.toList_mul, FreeMonoid.toList_of]
      obtain ⟨d, hd⟩ : ∃ d, c - 1 = d + 1 := ⟨c - 2, by omega⟩
      have hx_rep : (FreeMonoid.of HoffmanLetter.x ^ (d + 1)).toList =
          List.replicate (d + 1) .x := by
        induction (d + 1) with
        | zero => rfl
        | succ m ihm =>
          rw [pow_succ', FreeMonoid.toList_mul, FreeMonoid.toList_of, ihm,
            List.replicate_succ]; rfl
      have hrep_ne : List.replicate (d + 1) HoffmanLetter.x ≠ [] := by simp
      rw [hd, hx_rep, ← List.append_assoc, List.getLast?_append_of_ne_nil _ hrep_ne,
        List.getLast?_eq_some_getLast hrep_ne, List.getLast_replicate]

private lemma block_congruence
    {U V : HoffmanAlgebra} (hU : U ∈ HoffmanZero) (hV : V ∈ HoffmanZero) (r : ℕ) :
    mkSymmetricMZV
      (∑ j ∈ Finset.range (r + 1),
        (-1 : mzvSubalgebra) ^ (r - j) *
          harmonicReg (U * hoffmanY ^ j) * harmonicReg (V * hoffmanY ^ (r - j))) =
    mkSymmetricMZV
      (∑ j ∈ Finset.range (r + 1),
        (-1 : mzvSubalgebra) ^ (r - j) *
          shuffleReg (U * hoffmanY ^ j) * shuffleReg (V * hoffmanY ^ (r - j))) := by
  have hexp :
      (∑ j ∈ Finset.range (r + 1),
        (-1 : mzvSubalgebra) ^ (r - j) *
          harmonicReg (U * hoffmanY ^ j) * harmonicReg (V * hoffmanY ^ (r - j))) =
      ∑ p ∈ Finset.antidiagonal r,
        (∑ q ∈ Finset.antidiagonal p.1,
          (-1 : mzvSubalgebra) ^ q.2 *
            shuffleReg (U * hoffmanY ^ q.1) * shuffleReg (V * hoffmanY ^ q.2)) *
        (∑ b ∈ Finset.antidiagonal p.2,
          (-1 : mzvSubalgebra) ^ b.2 *
            harmonicRegList (List.replicate b.1 1) *
            harmonicRegList (List.replicate b.2 1)) := by
    have hlhs_quad :
        (∑ j ∈ Finset.range (r + 1),
          (-1 : mzvSubalgebra) ^ (r - j) *
            harmonicReg (U * hoffmanY ^ j) * harmonicReg (V * hoffmanY ^ (r - j))) =
        ∑ p ∈ Finset.antidiagonal r,
          ∑ q ∈ Finset.antidiagonal p.1,
            ∑ b ∈ Finset.antidiagonal p.2,
              (-1 : mzvSubalgebra) ^ (b.1 + b.2) *
                (shuffleReg (U * hoffmanY ^ q.1) *
                  harmonicRegList (List.replicate q.2 1)) *
                (shuffleReg (V * hoffmanY ^ b.1) *
                  harmonicRegList (List.replicate b.2 1)) := by
      rw [← Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk
        (fun p : ℕ × ℕ ↦ (-1 : mzvSubalgebra) ^ p.2 *
          harmonicReg (U * hoffmanY ^ p.1) * harmonicReg (V * hoffmanY ^ p.2))]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      have h1 : harmonicReg (U * hoffmanY ^ p.1) =
          ∑ q ∈ Finset.antidiagonal p.1,
            shuffleReg (U * hoffmanY ^ q.1) * harmonicRegList (List.replicate q.2 1) := by
        rw [harmonicReg_mul_hoffmanY_pow hU p.1,
          ← Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk
            (fun q : ℕ × ℕ ↦ shuffleReg (U * hoffmanY ^ q.1) *
              harmonicRegList (List.replicate q.2 1))]
      have h2 : harmonicReg (V * hoffmanY ^ p.2) =
          ∑ b ∈ Finset.antidiagonal p.2,
            shuffleReg (V * hoffmanY ^ b.1) * harmonicRegList (List.replicate b.2 1) := by
        rw [harmonicReg_mul_hoffmanY_pow hV p.2,
          ← Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk
            (fun b : ℕ × ℕ ↦ shuffleReg (V * hoffmanY ^ b.1) *
              harmonicRegList (List.replicate b.2 1))]
      rw [h1, h2, mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b hb ↦ ?_
      rw [← Finset.mem_antidiagonal.mp hb]; ring
    have hrhs_quad :
        (∑ p ∈ Finset.antidiagonal r,
          (∑ q ∈ Finset.antidiagonal p.1,
            (-1 : mzvSubalgebra) ^ q.2 *
              shuffleReg (U * hoffmanY ^ q.1) * shuffleReg (V * hoffmanY ^ q.2)) *
          (∑ b ∈ Finset.antidiagonal p.2,
            (-1 : mzvSubalgebra) ^ b.2 *
              harmonicRegList (List.replicate b.1 1) *
              harmonicRegList (List.replicate b.2 1))) =
        ∑ p ∈ Finset.antidiagonal r,
          ∑ q ∈ Finset.antidiagonal p.1,
            ∑ b ∈ Finset.antidiagonal p.2,
              ((-1 : mzvSubalgebra) ^ q.2 *
                shuffleReg (U * hoffmanY ^ q.1) * shuffleReg (V * hoffmanY ^ q.2)) *
              ((-1 : mzvSubalgebra) ^ b.2 *
                harmonicRegList (List.replicate b.1 1) *
                harmonicRegList (List.replicate b.2 1)) :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_mul_sum _ _ _ _
    rw [hlhs_quad, hrhs_quad, Finset.sum_sigma', Finset.sum_sigma', Finset.sum_sigma',
      Finset.sum_sigma']
    refine Finset.sum_bij
      (fun x _ ↦ ⟨⟨(x.1.2.1 + x.2.1, x.1.2.2 + x.2.2), (x.1.2.1, x.2.1)⟩, (x.1.2.2, x.2.2)⟩)
      ?_ ?_ ?_ ?_
    · rintro ⟨⟨⟨j₁, j₂⟩, ⟨a₁, b₁⟩⟩, ⟨a₂, b₂⟩⟩ hx
      simp only [Finset.mem_sigma, Finset.mem_antidiagonal, and_true] at hx ⊢
      omega
    · rintro ⟨⟨⟨j₁, j₂⟩, ⟨a₁, b₁⟩⟩, ⟨a₂, b₂⟩⟩ h₁ ⟨⟨⟨j₁', j₂'⟩, ⟨a₁', b₁'⟩⟩, ⟨a₂', b₂'⟩⟩ h₂ heq
      simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at h₁ h₂
      rcases h₁ with ⟨⟨_, h1a⟩, h1b⟩
      rcases h₂ with ⟨⟨_, h2a⟩, h2b⟩
      change a₁ + b₁ = j₁ at h1a
      change a₂ + b₂ = j₂ at h1b
      change a₁' + b₁' = j₁' at h2a
      change a₂' + b₂' = j₂' at h2b
      rcases Sigma.mk.inj_iff.mp heq with ⟨htop, hbot⟩
      rcases Sigma.mk.inj_iff.mp htop with ⟨_, hmid⟩
      have hmid' : (a₁, a₂) = (a₁', a₂') := eq_of_heq hmid
      have hbot' : (b₁, b₂) = (b₁', b₂') := eq_of_heq hbot
      rcases Prod.mk.inj hmid' with ⟨rfl, rfl⟩
      rcases Prod.mk.inj hbot' with ⟨rfl, rfl⟩
      subst h1a; subst h1b; subst h2a; subst h2b; rfl
    · rintro ⟨⟨⟨s_a, s_b⟩, ⟨a₁, a₂⟩⟩, ⟨b₁, b₂⟩⟩ hy
      simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hy
      refine ⟨⟨⟨(a₁ + b₁, a₂ + b₂), (a₁, b₁)⟩, (a₂, b₂)⟩, ?_, ?_⟩
      · simp only [Finset.mem_sigma, Finset.mem_antidiagonal, and_true]
        omega
      · refine Sigma.ext (Sigma.ext (Prod.ext (by dsimp only; omega) (by dsimp only; omega))
          (heq_of_eq rfl)) (heq_of_eq rfl)
    · rintro ⟨⟨⟨j₁, j₂⟩, ⟨a₁, b₁⟩⟩, ⟨a₂, b₂⟩⟩ _
      dsimp only
      rw [pow_add]; ring
  rw [hexp, map_sum, Finset.sum_eq_single (r, 0)]
  · rw [map_mul, mkSymmetricMZV_sum_replicate_one 0, ite_eq_left rfl, mul_one,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  · rintro ⟨s_a, s_b⟩ hp hne
    have hsb_ne : s_b ≠ 0 := fun h0 ↦ hne <| by
      subst h0; rw [Finset.mem_antidiagonal, add_zero] at hp; exact Prod.ext hp rfl
    rw [map_mul, mkSymmetricMZV_sum_replicate_one s_b, ite_eq_right hsb_ne, mul_zero]
  · intro h; exact absurd (Finset.mem_antidiagonal.mpr (add_zero r)) h

private lemma symmetricMZVShufflePre_posIndex (ks : List ℕ+) :
    symmetricMZVShufflePre (MonoidAlgebra.single (hoffmanPosIndexEquiv ks).1 1) =
      ∑ j ∈ Finset.range (ks.length + 1),
        (-1 : mzvSubalgebra) ^ ((ks.drop j).map PNat.val).sum *
          shuffleReg (MonoidAlgebra.single (hoffmanPosIndexEquiv (ks.take j)).1 1) *
          shuffleReg (MonoidAlgebra.single (hoffmanPosIndexEquiv (ks.drop j).reverse).1 1) := by
  have hpos_rev : ∀ ls : List ℕ+,
      hoffmanSignedRev (MonoidAlgebra.single (hoffmanPosIndexEquiv ls).1 1) =
        ((-1 : ℚ) ^ (ls.map PNat.val).sum) •
          MonoidAlgebra.single (hoffmanPosIndexEquiv ls.reverse).1 1 := fun ls ↦ by
    have hlen_ls : (hoffmanWordOfIndex (ls.map PNat.val)).toList.length =
        (ls.map PNat.val).sum := by
      induction ls with
      | nil => rfl
      | cons a as iha =>
        have hx_l : (FreeMonoid.of HoffmanLetter.x ^ (a.val - 1)).toList.length = a.val - 1 := by
          induction (a.val - 1) with
          | zero => rfl
          | succ m ihm =>
            rw [pow_succ', FreeMonoid.toList_mul, FreeMonoid.toList_of, List.length_append,
              List.length_singleton, ihm]; omega
        rw [List.map_cons, hoffmanWordOfIndex_cons, FreeMonoid.toList_mul, FreeMonoid.toList_mul,
          FreeMonoid.toList_of, List.length_append, List.length_append, List.length_singleton,
          hx_l, iha, List.sum_cons]
        have := a.pos; omega
    rw [hoffmanSignedRev_single, ite_eq_left (hoffmanPosIndexEquiv ls).2, one_mul,
      hoffmanPosIndexEquiv_apply, hoffmanOneWordRev_wordOfIndex, ← List.map_reverse,
      ← hoffmanPosIndexEquiv_apply, hlen_ls, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  rw [symmetricMZVShufflePre_single, one_smul]
  have hdeconc := hoffmanWordDeconcat_sum_of_isHoffmanOneWord_right ks
    (fun p₁ p₂ ↦ shuffleReg (MonoidAlgebra.single p₁ 1) *
      shuffleReg (hoffmanSignedRev (MonoidAlgebra.single p₂ 1)))
    (fun p₁ p₂ hp₂ ↦ by rw [hoffmanSignedRev_single, ite_eq_right hp₂, map_zero, mul_zero])
  rw [hdeconc]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hpos_rev, map_smul, Algebra.smul_def, map_pow, map_neg, map_one]; ring

/-- **Congruence $\pi_{\mathcal{S}}(\zeta_{\mathcal{S}}^*(h)) =
\pi_{\mathcal{S}}(\zeta_{\mathcal{S}}^{\mathrm{sh}}(h))$ on $\mathfrak{H}^1$** (step (i) of
`\label{thm:symmetric_mzv_double_shuffle}` part (d)). -/
theorem mkSymmetricMZV_symmetricMZVPre_eq_shufflePre
    {h : HoffmanAlgebra} (hh : h ∈ HoffmanOne) :
    mkSymmetricMZV (hoffmanEval symmetricMZVPre h) =
      mkSymmetricMZV (symmetricMZVShufflePre h) := by
  have hblocks : ∀ bs : List (ℕ × ℕ), (∀ p ∈ bs, 2 ≤ p.1) →
      ∀ (r₀ : ℕ) (pref : List ℕ),
        (∀ x ∈ pref, 1 ≤ x) → (∀ hne : pref ≠ [], 2 ≤ pref.getLast hne) →
        let rem := indexOfOneRuns r₀ bs
        mkSymmetricMZV
          (∑ j ∈ Finset.range (rem.length + 1),
            (-1 : mzvSubalgebra) ^ (rem.drop j).sum *
              harmonicRegList (pref ++ rem.take j) *
              harmonicRegList (rem.drop j).reverse) =
        mkSymmetricMZV
          (∑ j ∈ Finset.range (rem.length + 1),
            (-1 : mzvSubalgebra) ^ (rem.drop j).sum *
              shuffleReg (MonoidAlgebra.single (hoffmanWordOfIndex (pref ++ rem.take j)) 1) *
              shuffleReg (MonoidAlgebra.single (hoffmanWordOfIndex (rem.drop j).reverse) 1)) := by
    intro bs
    induction bs with
    | nil =>
      intro _ r₀ pref hpref_pos hpref_last
      dsimp only [indexOfOneRuns]
      rw [List.length_replicate]
      have hU : MonoidAlgebra.single (hoffmanWordOfIndex pref) (1 : ℚ) ∈ HoffmanZero :=
        mem_hoffmanZero_wordOfIndex_of_getLast hpref_last
      have hcong := block_congruence hU one_mem_hoffmanZero r₀
      have hlhs :
          (∑ j ∈ Finset.range (r₀ + 1),
            (-1 : mzvSubalgebra) ^ ((List.replicate r₀ 1).drop j).sum *
              harmonicRegList (pref ++ (List.replicate r₀ 1).take j) *
              harmonicRegList ((List.replicate r₀ 1).drop j).reverse) =
          ∑ j ∈ Finset.range (r₀ + 1),
            (-1 : mzvSubalgebra) ^ (r₀ - j) *
              harmonicReg (MonoidAlgebra.single (hoffmanWordOfIndex pref) 1 * hoffmanY ^ j) *
              harmonicReg ((1 : HoffmanAlgebra) * hoffmanY ^ (r₀ - j)) := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hj_le : j ≤ r₀ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [List.take_replicate, min_eq_left hj_le, List.drop_replicate, List.reverse_replicate,
          List.sum_replicate, smul_eq_mul, mul_one,
          harmonicRegList_def (pref ++ List.replicate j 1),
          ite_eq_left (fun x hx ↦ by
            rcases List.mem_append.mp hx with hx1 | hx2
            · exact hpref_pos x hx1
            · rw [(List.mem_replicate.mp hx2).2]),
          single_wordOfIndex_append_replicate_one,
          harmonicRegList_def (List.replicate (r₀ - j) 1),
          ite_eq_left (fun x hx ↦ by rw [(List.mem_replicate.mp hx).2]),
          hoffmanWordOfIndex_replicate_one_eq_y_pow, one_mul]
      have hrhs :
          (∑ j ∈ Finset.range (r₀ + 1),
            (-1 : mzvSubalgebra) ^ ((List.replicate r₀ 1).drop j).sum *
              shuffleReg
                (MonoidAlgebra.single
                  (hoffmanWordOfIndex (pref ++ (List.replicate r₀ 1).take j)) 1) *
              shuffleReg
                (MonoidAlgebra.single
                  (hoffmanWordOfIndex ((List.replicate r₀ 1).drop j).reverse) 1)) =
          ∑ j ∈ Finset.range (r₀ + 1),
            (-1 : mzvSubalgebra) ^ (r₀ - j) *
              shuffleReg (MonoidAlgebra.single (hoffmanWordOfIndex pref) 1 * hoffmanY ^ j) *
              shuffleReg ((1 : HoffmanAlgebra) * hoffmanY ^ (r₀ - j)) := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hj_le : j ≤ r₀ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [List.take_replicate, min_eq_left hj_le, List.drop_replicate, List.reverse_replicate,
          List.sum_replicate, smul_eq_mul, mul_one, single_wordOfIndex_append_replicate_one,
          hoffmanWordOfIndex_replicate_one_eq_y_pow, one_mul]
      rw [hlhs, hrhs, hcong]
    | cons p bs ih =>
      rcases p with ⟨c, r₁⟩
      intro hbs r₀ pref hpref_pos hpref_last
      have hc2 : 2 ≤ c := hbs (c, r₁) List.mem_cons_self
      have hbs' : ∀ q ∈ bs, 2 ≤ q.1 := fun q hq ↦ hbs q (List.mem_cons_of_mem _ hq)
      let rem' := indexOfOneRuns r₁ bs
      have hrem'_pos : ∀ x ∈ rem', 1 ≤ x := indexOfOneRuns_pos hbs'
      dsimp only [indexOfOneRuns]
      have hlen_eq : (List.replicate r₀ 1 ++ c :: rem').length + 1 =
          (r₀ + 1) + (rem'.length + 1) := by
        rw [List.length_append, List.length_replicate, List.length_cons]; omega
      rw [show indexOfOneRuns r₁ bs = rem' from rfl, hlen_eq,
        Finset.sum_range_add _ (r₀ + 1) (rem'.length + 1),
        Finset.sum_range_add _ (r₀ + 1) (rem'.length + 1), map_add, map_add]
      congr 1
      · have hU : MonoidAlgebra.single (hoffmanWordOfIndex pref) (1 : ℚ) ∈ HoffmanZero :=
          mem_hoffmanZero_wordOfIndex_of_getLast hpref_last
        have hV_pos : ∀ x ∈ rem'.reverse ++ [c], 1 ≤ x := fun x hx ↦ by
          rcases List.mem_append.mp hx with hx1 | hx2
          · exact hrem'_pos x (List.mem_reverse.mp hx1)
          · simp only [List.mem_singleton] at hx2; omega
        have hV : MonoidAlgebra.single (hoffmanWordOfIndex (rem'.reverse ++ [c])) (1 : ℚ) ∈
            HoffmanZero :=
          mem_hoffmanZero_wordOfIndex_of_getLast (fun _ ↦ by simpa using hc2)
        have hcong := block_congruence hU hV r₀
        have hlhs1 :
            (∑ j ∈ Finset.range (r₀ + 1),
              (-1 : mzvSubalgebra) ^ ((List.replicate r₀ 1 ++ c :: rem').drop j).sum *
                harmonicRegList (pref ++ (List.replicate r₀ 1 ++ c :: rem').take j) *
                harmonicRegList ((List.replicate r₀ 1 ++ c :: rem').drop j).reverse) =
            (-1 : mzvSubalgebra) ^ (c + rem'.sum) *
              ∑ j ∈ Finset.range (r₀ + 1),
                (-1 : mzvSubalgebra) ^ (r₀ - j) *
                  harmonicReg
                    (MonoidAlgebra.single (hoffmanWordOfIndex pref) 1 * hoffmanY ^ j) *
                  harmonicReg
                    (MonoidAlgebra.single (hoffmanWordOfIndex (rem'.reverse ++ [c])) 1 *
                      hoffmanY ^ (r₀ - j)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hj_le : j ≤ r₀ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have htake : (List.replicate r₀ 1 ++ c :: rem').take j = List.replicate j 1 := by
            rw [List.take_append_of_le_length (by simp [hj_le]), List.take_replicate,
              min_eq_left hj_le]
          have hdrop : (List.replicate r₀ 1 ++ c :: rem').drop j =
              List.replicate (r₀ - j) 1 ++ c :: rem' := by
            rw [List.drop_append_of_le_length (by simp [hj_le]), List.drop_replicate]
          have hdrop_rev : (List.replicate (r₀ - j) 1 ++ c :: rem').reverse =
              (rem'.reverse ++ [c]) ++ List.replicate (r₀ - j) 1 := by
            rw [List.reverse_append, List.reverse_replicate, List.reverse_cons,
              List.append_assoc]
          have hdrop_sum : (List.replicate (r₀ - j) 1 ++ c :: rem').sum =
              (r₀ - j) + (c + rem'.sum) := by
            rw [List.sum_append, List.sum_replicate, smul_eq_mul, mul_one, List.sum_cons]
          rw [htake, hdrop, hdrop_rev, hdrop_sum, pow_add,
            harmonicRegList_def (pref ++ List.replicate j 1),
            ite_eq_left (fun x hx ↦ by
              rcases List.mem_append.mp hx with hx1 | hx2
              · exact hpref_pos x hx1
              · rw [(List.mem_replicate.mp hx2).2]),
            single_wordOfIndex_append_replicate_one,
            harmonicRegList_def ((rem'.reverse ++ [c]) ++ List.replicate (r₀ - j) 1),
            ite_eq_left (fun x hx ↦ by
              rcases List.mem_append.mp hx with hx1 | hx2
              · exact hV_pos x hx1
              · rw [(List.mem_replicate.mp hx2).2]),
            single_wordOfIndex_append_replicate_one]
          ring
        have hrhs1 :
            (∑ j ∈ Finset.range (r₀ + 1),
              (-1 : mzvSubalgebra) ^ ((List.replicate r₀ 1 ++ c :: rem').drop j).sum *
                shuffleReg
                  (MonoidAlgebra.single
                    (hoffmanWordOfIndex
                      (pref ++ (List.replicate r₀ 1 ++ c :: rem').take j)) 1) *
                shuffleReg
                  (MonoidAlgebra.single
                    (hoffmanWordOfIndex
                      ((List.replicate r₀ 1 ++ c :: rem').drop j).reverse) 1)) =
            (-1 : mzvSubalgebra) ^ (c + rem'.sum) *
              ∑ j ∈ Finset.range (r₀ + 1),
                (-1 : mzvSubalgebra) ^ (r₀ - j) *
                  shuffleReg
                    (MonoidAlgebra.single (hoffmanWordOfIndex pref) 1 * hoffmanY ^ j) *
                  shuffleReg
                    (MonoidAlgebra.single (hoffmanWordOfIndex (rem'.reverse ++ [c])) 1 *
                      hoffmanY ^ (r₀ - j)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hj_le : j ≤ r₀ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have htake : (List.replicate r₀ 1 ++ c :: rem').take j = List.replicate j 1 := by
            rw [List.take_append_of_le_length (by simp [hj_le]), List.take_replicate,
              min_eq_left hj_le]
          have hdrop : (List.replicate r₀ 1 ++ c :: rem').drop j =
              List.replicate (r₀ - j) 1 ++ c :: rem' := by
            rw [List.drop_append_of_le_length (by simp [hj_le]), List.drop_replicate]
          have hdrop_rev : (List.replicate (r₀ - j) 1 ++ c :: rem').reverse =
              (rem'.reverse ++ [c]) ++ List.replicate (r₀ - j) 1 := by
            rw [List.reverse_append, List.reverse_replicate, List.reverse_cons,
              List.append_assoc]
          have hdrop_sum : (List.replicate (r₀ - j) 1 ++ c :: rem').sum =
              (r₀ - j) + (c + rem'.sum) := by
            rw [List.sum_append, List.sum_replicate, smul_eq_mul, mul_one, List.sum_cons]
          rw [htake, hdrop, hdrop_rev, hdrop_sum, pow_add,
            single_wordOfIndex_append_replicate_one, single_wordOfIndex_append_replicate_one]
          ring
        rw [hlhs1, hrhs1, map_mul, map_mul, hcong]
      · let pref' := pref ++ List.replicate r₀ 1 ++ [c]
        have hpref'_pos : ∀ x ∈ pref', 1 ≤ x := fun x hx ↦ by
          rcases List.mem_append.mp hx with hx12 | hx3
          · rcases List.mem_append.mp hx12 with hx1 | hx2
            · exact hpref_pos x hx1
            · rw [(List.mem_replicate.mp hx2).2]
          · simp only [List.mem_singleton] at hx3; omega
        have htake' : ∀ j',
            pref ++ (List.replicate r₀ 1 ++ c :: rem').take (r₀ + 1 + j') =
              pref' ++ rem'.take j' := fun j' ↦ by
          have hl : (List.replicate r₀ 1).length = r₀ := List.length_replicate
          rw [show r₀ + 1 + j' = (List.replicate r₀ 1).length + (j' + 1) by rw [hl]; omega,
            List.take_append, List.take_of_length_le (by omega), Nat.add_sub_cancel_left,
            List.take_succ_cons]
          simp [pref', List.append_assoc]
        have hdrop' : ∀ j',
            (List.replicate r₀ 1 ++ c :: rem').drop (r₀ + 1 + j') = rem'.drop j' := fun j' ↦ by
          have hl : (List.replicate r₀ 1).length = r₀ := List.length_replicate
          rw [show r₀ + 1 + j' = (List.replicate r₀ 1).length + (j' + 1) by rw [hl]; omega,
            List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append,
            Nat.add_sub_cancel_left, List.drop_succ_cons]
        simp_rw [htake', hdrop']
        exact ih hbs' r₁ pref' hpref'_pos (fun _ ↦ by simpa [pref'] using hc2)
  rw [← mkSymmetricMZVₐ_apply, ← mkSymmetricMZVₐ_apply]
  conv_lhs => rw [← MonoidAlgebra.sum_coeff_single h, Finsupp.sum, map_sum, map_sum]
  conv_rhs => rw [← MonoidAlgebra.sum_coeff_single h, Finsupp.sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun w hw ↦ ?_
  have hw1 := mem_hoffmanOne_iff.mp hh w (Finsupp.mem_support_iff.mp hw)
  let ks := hoffmanPosIndexEquiv.symm ⟨w, hw1⟩
  have hks : (hoffmanPosIndexEquiv ks).1 = w :=
    congrArg Subtype.val (hoffmanPosIndexEquiv.apply_symm_apply ⟨w, hw1⟩)
  have hsw : MonoidAlgebra.single w (h.coeff w) =
      h.coeff w • MonoidAlgebra.single (hoffmanPosIndexEquiv ks).1 1 := by
    rw [hks, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  rw [hsw, map_smul, map_smul, map_smul, map_smul, mkSymmetricMZVₐ_apply, mkSymmetricMZVₐ_apply]
  congr 1
  let k := ks.map PNat.val
  have hk_pos : ∀ x ∈ k, 1 ≤ x := fun x hx ↦ by
    rcases List.mem_map.mp hx with ⟨p, _, rfl⟩; exact p.pos
  rw [hoffmanPosIndexEquiv_apply, hoffmanEval_wordOfIndex _ hk_pos, symmetricMZVPre_def,
    ite_eq_left hk_pos, ← hoffmanPosIndexEquiv_apply, symmetricMZVShufflePre_posIndex]
  have hsh_eq :
      (∑ j ∈ Finset.range (ks.length + 1),
        (-1 : mzvSubalgebra) ^ ((ks.drop j).map PNat.val).sum *
          shuffleReg (MonoidAlgebra.single (hoffmanPosIndexEquiv (ks.take j)).1 1) *
          shuffleReg (MonoidAlgebra.single (hoffmanPosIndexEquiv (ks.drop j).reverse).1 1)) =
      ∑ j ∈ Finset.range (k.length + 1),
        (-1 : mzvSubalgebra) ^ (k.drop j).sum *
          shuffleReg (MonoidAlgebra.single (hoffmanWordOfIndex ([] ++ k.take j)) 1) *
          shuffleReg (MonoidAlgebra.single (hoffmanWordOfIndex (k.drop j).reverse) 1) := by
    rw [show k.length = ks.length from List.length_map _]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [k, hoffmanPosIndexEquiv_apply, List.map_take, List.map_drop, List.map_reverse]
  rw [hsh_eq]
  have hrun := hblocks (runsOfOne k).2 (runsOfOne_blocks_ge_two hk_pos) (runsOfOne k).1 []
    (by simp) (fun hne ↦ absurd rfl hne)
  dsimp only at hrun
  rw [indexOfOneRuns_runsOfOne k] at hrun
  simpa only [List.nil_append] using hrun

private lemma hoffmanEval_symmetricMultipleZeta_eq_mkSymmetricMZV (f : HoffmanAlgebra) :
    hoffmanEval symmetricMultipleZeta f =
      mkSymmetricMZV (hoffmanEval symmetricMZVPre f) := by
  conv_lhs => rw [← MonoidAlgebra.sum_coeff_single f, Finsupp.sum, map_sum]
  conv_rhs => rw [← MonoidAlgebra.sum_coeff_single f, Finsupp.sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [hoffmanEval_single, hoffmanEval_single]
  split_ifs with hw
  · rw [← mkSymmetricMZVₐ_apply, map_smul, mkSymmetricMZVₐ_apply, symmetricMultipleZeta_def]
  · simp

/-- **Kaneko--Zagier symmetric shuffle relation** (`\label{thm:symmetric_mzv_double_shuffle}`
part (d)): for all $f, g \in \mathfrak{H}^1$,
$$\zeta_{\mathcal{S}}(f \mathbin{\mathrm{sh}} g)
  = \zeta_{\mathcal{S}}\bigl(f\,\rho(g)\bigr) \quad \text{in } \mathcal{Z}_{\mathcal{S}}.$$ -/
theorem hoffmanEval_symmetricMultipleZeta_shuffle {f g : HoffmanAlgebra} (hf : f ∈ HoffmanOne)
    (hg : g ∈ HoffmanOne) :
    hoffmanEval symmetricMultipleZeta (hoffmanShuffle f g) =
      hoffmanEval symmetricMultipleZeta (f * hoffmanSignedRev g) := by
  rw [hoffmanEval_symmetricMultipleZeta_eq_mkSymmetricMZV,
    hoffmanEval_symmetricMultipleZeta_eq_mkSymmetricMZV,
    mkSymmetricMZV_symmetricMZVPre_eq_shufflePre (hoffmanShuffle_mem_hoffmanOne hf hg),
    mkSymmetricMZV_symmetricMZVPre_eq_shufflePre
      (mul_mem_hoffmanOne hf (hoffmanSignedRev_mem_hoffmanOne g)),
    symmetricMZVShufflePre_shuffle f hg]

end SymmetricShuffleCongruence

end MultipleZeta
