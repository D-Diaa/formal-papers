module

public import PaperLib.Analysis.Approximation.RationalChebyshev.Basic
public import PaperLib.NumericalAnalysis.Approximation.Equioscillation.Basic
public import Mathlib.RingTheory.Polynomial.Chebyshev

/-!
# Achieser's Rational Equioscillation Theorem, Uniqueness, and Defect Sharpness

This module establishes the necessity direction and full `iff` characterization of Achieser's
rational equioscillation theorem on nondegenerate compact intervals `Set.Icc a b` (`a < b`),
global uniqueness of best uniform rational approximants, specialization at denominator degree
`m = 0` to Chebyshev's polynomial alternation theorem, and concrete zero-defect and
positive-defect sharpness witnesses on `Set.Icc (-1 : ℝ) 1`. All results hold under standard
Lean axioms.

## Main results

* `PaperLib.Polynomial.isRationalEquioscillatingOn_of_norm_sub_eq_bestRationalUniformError`:
  necessity direction of Achieser's theorem via alternating sign-block extraction and
  tangent-space perturbation `(p₀ + ε P) / (q₀ - ε Q)`.
* `PaperLib.Polynomial.bestRationalUniformError_eq_norm_iff_isRationalEquioscillatingOn`:
  Achieser's rational equioscillation characterization of best uniform rational approximants.
* `PaperLib.Polynomial.eq_of_norm_sub_eq_bestRationalUniformError`,
  `PaperLib.Polynomial.subsingleton_bestRationalApproximants`, and
  `PaperLib.Polynomial.exists_pos_eq_of_norm_sub_eq_bestRationalUniformError`: global uniqueness
  of best uniform rational approximants on `Set.Icc a b` (`a < b`).
* `PaperLib.Polynomial.isRationalEquioscillatingOn_zero_right_iff`: exact equivalence with
  `Polynomial.IsEquioscillatingOn` when `m = 0`.
* `PaperLib.Polynomial.isRationalEquioscillatingOn_inv_add_two_add_T_two`,
  `PaperLib.Polynomial.unique_bestRationalApproximant_X_Icc`,
  `PaperLib.Polynomial.not_exists_three_alternating_X_Icc`, and
  `PaperLib.Polynomial.isRationalEquioscillatingOn_half_X_sq_Icc`: non-degenerate defect-`0` and
  positive-defect sharpness witnesses on `Set.Icc (-1 : ℝ) 1`.

## References

* N. I. Achieser, *Theory of Approximation*, Frederick Ungar Publishing Co., New York, 1956.
* E. W. Cheney and H. L. Loeb, *On rational Chebyshev approximation*, Numer. Math. **4** (1962),
  124–127, `doi:10.1007/bf01386303`.
* A. Ralston, *Rational Chebyshev approximation by Remes' algorithms*, Numer. Math. **7** (1965),
  322–330, `doi:10.1007/bf01436526`.
* G. Meinardus, *Approximation of Functions: Theory and Numerical Methods*, Springer, 1967,
  `doi:10.1007/978-3-642-85643-3`.
* W. J. Cody, *Rational Chebyshev approximation using linear equations*, Numer. Math. **12**
  (1968), 242–251, `doi:10.1007/bf02162506`.
* L. N. Trefethen, *Approximation Theory and Approximation Practice*, Extended Edition, SIAM,
  2019, `doi:10.1137/1.9781611975949`.
-/

public section

open scoped _root_.Polynomial

namespace PaperLib.Polynomial

open _root_.Polynomial

/-! ### Alternating-Block Decomposition and Tangent-Space Perturbation -/

private lemma abs_sign_mul_negOnePow {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (k : ℕ) :
    |σ * (-1) ^ k| = 1 := by rcases hσ with rfl | rfl <;> simp

private lemma sign_mul_negOnePow_sq {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (k : ℕ) :
    (σ * (-1) ^ k) ^ 2 = 1 := by rw [← sq_abs, abs_sign_mul_negOnePow hσ k, one_pow]

private lemma sign_mul_negOnePow_cases {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (k : ℕ) :
    σ * (-1) ^ k = 1 ∨ σ * (-1) ^ k = -1 := by
  rcases hσ with rfl | rfl <;> rcases neg_one_pow_eq_or ℝ k with h | h <;> simp [h]

private lemma sign_mul_negOnePow_ne_zero {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (k : ℕ) :
    σ * (-1) ^ k ≠ 0 := by
  rcases sign_mul_negOnePow_cases hσ k with h | h <;> rw [h] <;> norm_num

private lemma opp_of_sign_ne {s u : ℝ} (hs : s = 1 ∨ s = -1) (hu : u = 1 ∨ u = -1) (hne : s ≠ u) :
    s = -u := by
  rcases hs with rfl | rfl <;> rcases hu with rfl | rfl <;>
    first | exact absurd rfl hne | norm_num

private lemma sign_negOnePow_mul_eq_abs {σ y : ℝ} (hσ : σ = 1 ∨ σ = -1) (k : ℕ)
    (hpos : 0 < σ * (-1) ^ k * y) : σ * (-1) ^ k * y = |y| := by
  rw [← abs_of_pos hpos, abs_mul, abs_sign_mul_negOnePow hσ k, one_mul]

private lemma strictMono_of_nat_step {N : ℕ} {f : ℕ → ℝ}
    (hstep : ∀ i, i + 1 < N → f i < f (i + 1)) : StrictMono (fun k : Fin N ↦ f k.1) := by
  have hlt : ∀ d i, i + d + 1 < N → f i < f (i + d + 1) := by
    intro d
    induction d with
    | zero => exact fun i hi ↦ hstep i hi
    | succ d ih =>
      intro i hi
      exact (ih i (by omega)).trans (by simpa [Nat.add_assoc] using hstep (i + d + 1) hi)
  intro i j hij
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hij
  have hi : i.1 + d + 1 < N := by rw [← hd]; exact j.isLt
  simpa [← hd] using hlt d i.1 hi

private lemma exists_subinterval_mem {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N)
    {x : ℝ} (hx : x ∈ Set.Icc a b) :
    ∃ j < N, x ∈ Set.Icc (a + (j : ℝ) / N * (b - a)) (a + ((j + 1 : ℕ) : ℝ) / N * (b - a)) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hba : 0 < b - a := sub_pos.mpr hab
  by_cases hxb : x = b
  · refine ⟨N - 1, Nat.sub_lt hN zero_lt_one, ?_, ?_⟩
    · rw [hxb]
      have hle : ((N - 1 : ℕ) : ℝ) / N ≤ 1 :=
        (div_le_one hN_pos).mpr (by exact_mod_cast Nat.sub_le N 1)
      nlinarith
    · rw [hxb, show N - 1 + 1 = N by omega, div_self hN_pos.ne']; linarith
  · set t : ℝ := (x - a) / (b - a) * N
    have ht_nonneg : 0 ≤ t := by have := sub_nonneg.mpr hx.1; positivity
    let j : ℕ := ⌊t⌋₊
    have hj_le : (j : ℝ) ≤ t := Nat.floor_le ht_nonneg
    have ht_lt : t < (j : ℝ) + 1 := Nat.lt_floor_add_one t
    have ht_lt_N : t < N := by
      simpa using mul_lt_mul_of_pos_right
        ((div_lt_one hba).mpr (by linarith [lt_of_le_of_ne hx.2 hxb])) hN_pos
    refine ⟨j, by exact_mod_cast hj_le.trans_lt ht_lt_N, ?_, ?_⟩
    · have hj_div : (j : ℝ) / N ≤ (x - a) / (b - a) := by
        rw [div_le_iff₀ hN_pos]; exact hj_le
      linarith [(le_div_iff₀ hba).mp hj_div]
    · have h2 : (x - a) / (b - a) ≤ ((j + 1 : ℕ) : ℝ) / N := by
        rw [le_div_iff₀ hN_pos]; push_cast; exact ht_lt.le
      linarith [(div_le_iff₀ hba).mp h2]

private lemma subinterval_subset_Icc {a b : ℝ} (hab : a ≤ b) {N j : ℕ} (hj : j < N) :
    Set.Icc (a + (j : ℝ) / N * (b - a)) (a + ((j + 1 : ℕ) : ℝ) / N * (b - a)) ⊆
      Set.Icc a b := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hj)
  have : 0 ≤ b - a := sub_nonneg.mpr hab
  intro x hx
  have h0 : 0 ≤ (j : ℝ) / N * (b - a) := by positivity
  have hle1 : ((j + 1 : ℕ) : ℝ) / N ≤ 1 := by rw [div_le_one hN_pos]; exact_mod_cast hj
  exact ⟨by linarith [hx.1], by nlinarith [hx.2]⟩

private lemma exists_uniform_mesh_osc {a b : ℝ} (hab : a < b) (e : C(Set.Icc a b, ℝ))
    (hE_pos : 0 < ‖e‖) :
    ∃ N : ℕ, 0 < N ∧ ∀ {j : ℕ} {u v : Set.Icc a b},
      u.1 ∈ Set.Icc (a + (j : ℝ) / N * (b - a)) (a + ((j + 1 : ℕ) : ℝ) / N * (b - a)) →
      v.1 ∈ Set.Icc (a + (j : ℝ) / N * (b - a)) (a + ((j + 1 : ℕ) : ℝ) / N * (b - a)) →
      |e u - e v| < ‖e‖ / 2 := by
  have : 0 < b - a := sub_pos.mpr hab
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous e.continuous) (‖e‖ / 2) (half_pos hE_pos)
  let N : ℕ := ⌊(b - a) / δ₀⌋₊ + 1
  have hN_pos : 0 < N := Nat.succ_pos _
  have hN_real_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  have hmesh_lt : (b - a) / N < δ₀ := by
    have hgt : (b - a) / δ₀ < N := by simpa [N] using Nat.lt_floor_add_one ((b - a) / δ₀)
    exact (div_lt_iff₀ hN_real_pos).mpr ((div_lt_iff₀ hδ₀_pos).mp hgt |>.trans_eq (mul_comm _ _))
  refine ⟨N, hN_pos, fun {j u v} hu hv ↦ ?_⟩
  have hdist : dist u v < δ₀ := by
    rw [Subtype.dist_eq, Real.dist_eq]
    have hlen : (a + ((j + 1 : ℕ) : ℝ) / N * (b - a)) - (a + (j : ℝ) / N * (b - a)) =
        (b - a) / N := by simp only [Nat.cast_add, Nat.cast_one]; ring
    exact (abs_sub_le_iff.mpr ⟨by linarith [hu.1, hu.2, hv.1, hv.2],
      by linarith [hu.1, hu.2, hv.1, hv.2]⟩).trans_lt (hlen ▸ hmesh_lt)
  simpa [Real.dist_eq] using hδ₀ hdist

private lemma strictMono_uniform_grid {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N) :
    StrictMono (fun j : ℕ ↦ a + (j : ℝ) / N * (b - a)) := fun _ _ hij ↦ by
  have : 0 < b - a := sub_pos.mpr hab
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have := div_lt_div_of_pos_right (Nat.cast_lt.mpr hij) hN_pos
  nlinarith

private lemma exists_alternating_blocks_of_no_adj_opp :
    ∀ (N : ℕ) (τ : ℕ → ℝ),
      (∀ j < N, τ j = 0 ∨ τ j = 1 ∨ τ j = -1) →
      (∃ j < N, τ j ≠ 0) →
      (∀ j, j + 1 < N → τ j ≠ 0 → τ (j + 1) ≠ 0 → τ j = τ (j + 1)) →
      ∃ (m : ℕ) (σ : ℝ) (rep : Fin (m + 1) → ℕ) (sep : Fin m → ℕ),
        (σ = 1 ∨ σ = -1) ∧ StrictMono rep ∧
        (∀ q : Fin (m + 1), rep q < N ∧ τ (rep q) = σ * (-1) ^ (q : ℕ)) ∧
        (∀ q : Fin m, sep q + 1 < N ∧ τ (sep q + 1) = 0) ∧
        (∀ j < N, τ j ≠ 0 → ∃ k : Fin (m + 1),
          τ j = σ * (-1) ^ (k : ℕ) ∧
          (∀ q : Fin m, (q : ℕ) < (k : ℕ) → sep q + 1 < j) ∧
          (∀ q : Fin m, (k : ℕ) ≤ (q : ℕ) → j ≤ sep q)) := by
  intro N
  induction N with
  | zero => rintro τ - ⟨j, hj, -⟩ -; exact absurd hj (Nat.not_lt_zero j)
  | succ N ih =>
    intro τ hτ hne hadj
    by_cases hprev : ∃ j < N, τ j ≠ 0
    · obtain ⟨m, σ, rep, sep, hσ, hrep_mono, hrep, hsep, hcov⟩ :=
        ih τ (fun j hj ↦ hτ j (Nat.lt_succ_of_lt hj)) hprev
          (fun j hj ↦ hadj j (Nat.lt_succ_of_lt hj))
      by_cases hkeep : τ N = 0 ∨ τ N = σ * (-1) ^ m
      · refine ⟨m, σ, rep, sep, hσ, hrep_mono,
          fun q ↦ ⟨Nat.lt_succ_of_lt (hrep q).1, (hrep q).2⟩,
          fun q ↦ ⟨Nat.lt_succ_of_lt (hsep q).1, (hsep q).2⟩, fun j hj hτj ↦ ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjN | rfl
        · exact hcov j hjN hτj
        · exact ⟨Fin.last m, by simpa using hkeep.resolve_left hτj, fun q _ ↦ (hsep q).1,
            fun q hle ↦ absurd (lt_of_lt_of_le q.isLt (by simpa using hle)) (lt_irrefl _)⟩
      · push Not at hkeep
        rcases hkeep with ⟨hlast, hsame⟩
        have hN_pos : 0 < N := by rcases hprev with ⟨j, hj, _⟩; exact Nat.zero_lt_of_lt hj
        have hprev_zero : τ (N - 1) = 0 := by
          by_contra hprev_ne
          obtain ⟨k, hk_sign, _, hk_le⟩ := hcov (N - 1) (Nat.sub_lt hN_pos zero_lt_one) hprev_ne
          have hk_last : k = Fin.last m := by
            by_contra hk_ne
            have hk_lt : (k : ℕ) < m := lt_of_le_of_ne (Fin.is_le k) fun h ↦ hk_ne (Fin.ext h)
            have hle1 := hk_le ⟨k, hk_lt⟩ le_rfl
            have hlt1 := (hsep ⟨k, hk_lt⟩).1
            omega
          have hlast' : τ (N - 1 + 1) ≠ 0 := by rwa [Nat.sub_add_cancel hN_pos]
          have heq_adj : τ (N - 1) = τ N := by
            simpa [Nat.sub_add_cancel hN_pos] using hadj (N - 1) (by omega) hprev_ne hlast'
          rw [heq_adj, hk_last] at hk_sign
          exact hsame (by simpa using hk_sign)
        have hN_opp : τ N = σ * (-1) ^ (m + 1) := by
          have hopp := opp_of_sign_ne ((hτ N (Nat.lt_succ_self N)).resolve_left hlast)
            (sign_mul_negOnePow_cases hσ m) hsame
          rw [pow_succ, hopp]; ring
        have hN_ge2 : 2 ≤ N := by
          rcases hprev with ⟨j, hj, hτj⟩
          by_contra hlt2; exact hτj (by rwa [show j = N - 1 by omega])
        refine ⟨m + 1, σ, Fin.snoc rep N, Fin.snoc sep (N - 2), hσ, ?_, ?_, ?_,
            fun j hj hτj ↦ ?_⟩
        · intro a b hab
          rcases Fin.eq_castSucc_or_eq_last a with ⟨a', rfl⟩ | rfl
          · rcases Fin.eq_castSucc_or_eq_last b with ⟨b', rfl⟩ | rfl
            · simpa using hrep_mono (Fin.castSucc_lt_castSucc_iff.mp hab)
            · simpa using (hrep a').1
          · exact absurd hab (not_lt_of_ge (Fin.le_last b))
        · intro q; rcases Fin.eq_castSucc_or_eq_last q with ⟨q', rfl⟩ | rfl
          · simpa [Fin.val_castSucc] using And.intro (Nat.lt_succ_of_lt (hrep q').1) (hrep q').2
          · simpa using And.intro (Nat.lt_succ_self N) hN_opp
        · intro q; rcases Fin.eq_castSucc_or_eq_last q with ⟨q', rfl⟩ | rfl
          · simpa using And.intro (Nat.lt_succ_of_lt (hsep q').1) (hsep q').2
          · simp only [Fin.snoc_last]; exact ⟨by omega, by rwa [show N - 2 + 1 = N - 1 by omega]⟩
        · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjN | rfl
          · have hj_lt_N1 : j < N - 1 := by
              by_contra hge; exact hτj (by rwa [show j = N - 1 by omega])
            obtain ⟨k, hk_sign, hk_gt, hk_le⟩ := hcov j hjN hτj
            refine ⟨k.castSucc, by simpa [Fin.val_castSucc] using hk_sign,
              fun q hq ↦ ?_, fun q hq ↦ ?_⟩
            · rcases Fin.eq_castSucc_or_eq_last q with ⟨q', rfl⟩ | rfl
              · simpa using hk_gt q' (by simpa [Fin.val_castSucc] using hq)
              · simp only [Fin.val_last, Fin.val_castSucc] at hq
                exact absurd (lt_of_le_of_lt (Fin.is_le k) hq) (lt_irrefl _)
            · rcases Fin.eq_castSucc_or_eq_last q with ⟨q', rfl⟩ | rfl
              · simpa using hk_le q' (by simpa [Fin.val_castSucc] using hq)
              · simp only [Fin.snoc_last]; omega
          · refine ⟨Fin.last (m + 1), by simpa using hN_opp, fun q _ ↦ ?_, fun q hq ↦ ?_⟩
            · rcases Fin.eq_castSucc_or_eq_last q with ⟨q', rfl⟩ | rfl
              · simpa using (hsep q').1
              · simp only [Fin.snoc_last]; omega
            · simp only [Fin.val_last] at hq
              exact absurd (lt_of_lt_of_le q.isLt hq) (lt_irrefl _)
    · push Not at hprev
      have hlast_ne : τ N ≠ 0 := by
        rcases hne with ⟨j, hj, hτj⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjN | rfl
        · exact absurd (hprev j hjN) hτj
        · exact hτj
      have hlast_sign := (hτ N (Nat.lt_succ_self N)).resolve_left hlast_ne
      refine ⟨0, τ N, fun _ ↦ N, Fin.elim0, hlast_sign, fun _ _ _ ↦ by omega,
        fun q ↦ ⟨Nat.lt_succ_self N, by simp⟩, fun q ↦ q.elim0, fun j hj hτj ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjN | rfl
      · exact absurd (hprev j hjN) hτj
      · exact ⟨0, by simp, fun q ↦ q.elim0, fun q ↦ q.elim0⟩

private lemma card_filter_lt_eq {m : ℕ} (k : ℕ) (hk : k ≤ m) :
    (Finset.univ.filter fun q : Fin m ↦ (q : ℕ) < k).card = k := by
  have heq : (Finset.univ.filter fun q : Fin m ↦ (q : ℕ) < k) =
      Finset.univ.map (Fin.castLEEmb hk) := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Fin.castLEEmb_apply]
    exact ⟨fun hq ↦ ⟨⟨q.1, hq⟩, rfl⟩, by rintro ⟨i, rfl⟩; exact i.2⟩
  rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]

private lemma sign_and_bound_prod_sep {m : ℕ} {σ δ x : ℝ} (hσ : σ = 1 ∨ σ = -1) (hδ : 0 < δ)
    {z : Fin m → ℝ} {k : Fin (m + 1)}
    (hlt : ∀ q : Fin m, (q : ℕ) < (k : ℕ) → δ ≤ x - z q)
    (hgt : ∀ q : Fin m, (k : ℕ) ≤ (q : ℕ) → δ ≤ z q - x) :
    0 < σ * (-1) ^ (k : ℕ) * (σ * ∏ q : Fin m, (z q - x)) ∧
      δ ^ m ≤ |σ * ∏ q : Fin m, (z q - x)| := by
  have habs_σ : |σ| = 1 := by rcases hσ with rfl | rfl <;> simp
  have hbound : δ ^ m ≤ |σ * ∏ q : Fin m, (z q - x)| := by
    rw [abs_mul, habs_σ, one_mul, Finset.abs_prod]
    calc δ ^ m = ∏ _q : Fin m, δ := by simp
      _ ≤ ∏ q : Fin m, |z q - x| := by
          gcongr with q
          by_cases hqk : (q : ℕ) < (k : ℕ)
          · rw [abs_sub_comm]; exact (hlt q hqk).trans (le_abs_self _)
          · exact (hgt q (Nat.le_of_not_lt hqk)).trans (le_abs_self _)
  refine ⟨?_, hbound⟩
  let S₁ : Finset (Fin m) := Finset.univ.filter fun q : Fin m ↦ (q : ℕ) < (k : ℕ)
  let S₂ : Finset (Fin m) := Finset.univ.filter fun q : Fin m ↦ ¬ ((q : ℕ) < (k : ℕ))
  have hunion : S₁ ∪ S₂ = Finset.univ := Finset.filter_union_filter_not_eq _ _
  have hdisj : Disjoint S₁ S₂ := Finset.disjoint_filter_filter_not _ _ _
  have hcard : S₁.card = (k : ℕ) := card_filter_lt_eq k (Fin.is_le k)
  have hprod1 : 0 < ∏ q ∈ S₁, -(z q - x) :=
    Finset.prod_pos fun q hq ↦ by linarith [hlt q (Finset.mem_filter.mp hq).2]
  have hprod2 : 0 < ∏ q ∈ S₂, (z q - x) :=
    Finset.prod_pos fun q hq ↦ by linarith [hgt q (Nat.le_of_not_lt (Finset.mem_filter.mp hq).2)]
  have hprod_split : (∏ q : Fin m, (z q - x)) =
      (-1) ^ (k : ℕ) * ((∏ q ∈ S₁, -(z q - x)) * ∏ q ∈ S₂, (z q - x)) := by
    rw [← hunion, Finset.prod_union hdisj]
    have hS1_eq : (∏ q ∈ S₁, (z q - x)) = (-1) ^ (k : ℕ) * ∏ q ∈ S₁, -(z q - x) := by
      have htmp : (∏ q ∈ S₁, (z q - x)) = ∏ q ∈ S₁, (-1 : ℝ) * -(z q - x) :=
        Finset.prod_congr rfl fun _ _ ↦ by ring
      rw [htmp, Finset.prod_mul_distrib, Finset.prod_const, hcard]
    rw [hS1_eq, mul_assoc]
  rw [show σ * (-1) ^ (k : ℕ) * (σ * ∏ q : Fin m, (z q - x)) =
      (σ * (-1) ^ (k : ℕ)) ^ 2 * ((∏ q ∈ S₁, -(z q - x)) * ∏ q ∈ S₂, (z q - x)) by
        rw [hprod_split]; ring,
    sign_mul_negOnePow_sq hσ k, one_mul]
  exact mul_pos hprod1 hprod2

private lemma not_bestRationalUniformError_of_sep_polynomial {a b : ℝ} (hab : a < b)
    (f : C(Set.Icc a b, ℝ)) {n m m₀ : ℕ}
    {r : C(Set.Icc a b, ℝ)} {p₀ q₀ : ℝ[X]}
    (hrep : IsReducedRationalRep a b n m r p₀ q₀)
    (hm₀ : m₀ ≤ n + m - rationalDefect a b n m r)
    (hE_pos : 0 < ‖f - r‖) {σ δ M₀ : ℝ} (hσ : σ = 1 ∨ σ = -1) (hδ : 0 < δ)
    (hM₀_nonneg : 0 ≤ M₀) (hM₀_lt : M₀ < ‖f - r‖) (z : Fin m₀ → ℝ)
    (hcover : ∀ t : Set.Icc a b,
      |(f - r) t| ≤ M₀ ∨
        (‖f - r‖ / 2 < |(f - r) t| ∧
          ∃ k : Fin (m₀ + 1),
            0 < σ * (-1) ^ (k : ℕ) * (f - r) t ∧
            (∀ q : Fin m₀, (q : ℕ) < (k : ℕ) → δ ≤ t.1 - z q) ∧
            (∀ q : Fin m₀, (k : ℕ) ≤ (q : ℕ) → δ ≤ z q - t.1))) :
    ‖f - r‖ ≠ bestRationalUniformError a b n m f := by
  obtain ⟨hp₀_deg, hq₀_deg, _, hq₀_pos, hr_eq⟩ := (isReducedRationalRep_iff _ _ _ _ _ _ _).mp hrep
  let e : C(Set.Icc a b, ℝ) := f - r
  let E : ℝ := ‖e‖
  let w : ℝ[X] := C σ * ∏ q : Fin m₀, (C (z q) - X)
  have hw_eval : ∀ x : ℝ, w.eval x = σ * ∏ q : Fin m₀, (z q - x) := fun x ↦ by
    simp [w, eval_prod]
  have hw_deg : w ∈ degreeLE ℝ (n + m - rationalDefect a b n m r) := by
    refine degreeLE_mono (Nat.cast_le.mpr hm₀) ?_
    have hprod_mem : (∏ q : Fin m₀, (C (z q) - X)) ∈ degreeLE ℝ m₀ := by
      rw [mem_degreeLE]
      calc (∏ q : Fin m₀, (C (z q) - X)).degree
          ≤ ∑ _q : Fin m₀, (1 : WithBot ℕ) := by
              refine (degree_prod_le _ _).trans (Finset.sum_le_sum fun q _ ↦ ?_)
              have hsub : C (z q) - (X : ℝ[X]) = -(X - C (z q)) := by ring
              rw [hsub, degree_neg, degree_X_sub_C]
        _ = (m₀ : WithBot ℕ) := by simp
    have hsmul := Submodule.smul_mem _ σ hprod_mem
    rwa [smul_eq_C_mul] at hsmul
  obtain ⟨P, hP, Q, hQ, hw_eq⟩ := (mem_degreeLE_sub_rationalDefect_iff hab hrep).mp hw_deg
  have hne_Icc : (Set.univ : Set (Set.Icc a b)).Nonempty :=
    ⟨⟨a, Set.left_mem_Icc.mpr hab.le⟩, trivial⟩
  obtain ⟨t_min, -, ht_min⟩ := isCompact_univ.exists_isMinOn hne_Icc
    (q₀.toContinuousMapOn (Set.Icc a b)).continuous.continuousOn
  let q_min : ℝ := q₀.eval t_min.1
  have hq_min_pos : 0 < q_min := hq₀_pos t_min.1 t_min.2
  have hq_min_le : ∀ t : Set.Icc a b, q_min ≤ q₀.eval t.1 := fun t ↦ ht_min trivial
  let q_max : ℝ := ‖q₀.toContinuousMapOn (Set.Icc a b)‖
  have hq_le_max : ∀ t : Set.Icc a b, q₀.eval t.1 ≤ q_max := fun t ↦
    (le_abs_self _).trans (by
      simpa [q_max, Real.norm_eq_abs] using
        ContinuousMap.norm_coe_le_norm (q₀.toContinuousMapOn (Set.Icc a b)) t)
  have hq_max_pos : 0 < q_max := hq_min_pos.trans_le (hq_le_max t_min)
  let M_Q : ℝ := ‖Q.toContinuousMapOn (Set.Icc a b)‖
  let M_w : ℝ := ‖w.toContinuousMapOn (Set.Icc a b)‖
  let η : ℝ := min (E / 4) ((E - M₀) / 4)
  have hη_pos : 0 < η := lt_min (by linarith) (by linarith)
  let ε : ℝ := min (q_min / (2 * (M_Q + 1))) (η * q_min ^ 2 / (2 * (M_w + 1)))
  have hε_pos : 0 < ε := lt_min (by positivity) (by positivity)
  have hMQ_pos : M_Q + 1 ≠ 0 := by positivity
  have hMw_pos : M_w + 1 ≠ 0 := by positivity
  have hεQ_le : ε * M_Q ≤ q_min / 2 := by
    calc ε * M_Q ≤ (q_min / (2 * (M_Q + 1))) * (M_Q + 1) :=
          mul_le_mul (min_le_left _ _) (by linarith) (norm_nonneg _) (by positivity)
      _ = q_min / 2 := by field_simp [hMQ_pos]
  have hεw_lt : 2 * ε * M_w / q_min ^ 2 < η := by
    have hmul := mul_le_mul_of_nonneg_left (min_le_right (q_min / (2 * (M_Q + 1)))
      (η * q_min ^ 2 / (2 * (M_w + 1)))) (by positivity : (0 : ℝ) ≤ 2 * (M_w + 1))
    have h3 : 2 * ε * M_w < 2 * ε * (M_w + 1) := by nlinarith
    have h4 : 2 * ε * (M_w + 1) ≤ η * q_min ^ 2 := by
      calc 2 * ε * (M_w + 1) = 2 * (M_w + 1) * ε := by ring
        _ ≤ 2 * (M_w + 1) * (η * q_min ^ 2 / (2 * (M_w + 1))) := hmul
        _ = η * q_min ^ 2 := by field_simp [hMw_pos]
    exact (div_lt_iff₀ (pow_pos hq_min_pos 2)).mpr (h3.trans_le h4)
  have hε_lt1 : 2 * ε * M_w / q_min ^ 2 < E / 4 := hεw_lt.trans_le (min_le_left _ _)
  have hε_lt2 : 2 * ε * M_w / q_min ^ 2 < (E - M₀) / 4 := hεw_lt.trans_le (min_le_right _ _)
  let p_new : ℝ[X] := p₀ + ε • P
  let q_new : ℝ[X] := q₀ - ε • Q
  have hq_new_bounds : ∀ t : Set.Icc a b,
      q_min / 2 ≤ q_new.eval t.1 ∧ q_new.eval t.1 ≤ 3 / 2 * q_max := fun t ↦ by
    have hQ_le : |Q.eval t.1| ≤ M_Q := by
      simpa [M_Q, Real.norm_eq_abs] using
        ContinuousMap.norm_coe_le_norm (Q.toContinuousMapOn (Set.Icc a b)) t
    have hεQ_t : |ε * Q.eval t.1| ≤ q_min / 2 := by
      rw [abs_mul, abs_of_pos hε_pos]
      exact (mul_le_mul_of_nonneg_left hQ_le hε_pos.le).trans hεQ_le
    have hq_eval : q_new.eval t.1 = q₀.eval t.1 - ε * Q.eval t.1 := by
      simp [q_new, eval_sub, eval_smul, smul_eq_mul]
    have hq_t := hq_min_le t; have hq_M := hq_le_max t
    rcases abs_le.mp hεQ_t with ⟨hlo, hhi⟩; exact ⟨by linarith, by linarith⟩
  have hq_new_pos : ∀ x ∈ Set.Icc a b, 0 < q_new.eval x := fun x hx ↦
    lt_of_lt_of_le (half_pos hq_min_pos) (hq_new_bounds ⟨x, hx⟩).1
  let r_new : C(Set.Icc a b, ℝ) :=
    ⟨fun t ↦ p_new.eval t.1 / q_new.eval t.1,
      Continuous.div (p_new.continuous.comp continuous_subtype_val)
        (q_new.continuous.comp continuous_subtype_val) fun t ↦ (hq_new_pos t.1 t.2).ne'⟩
  have hr_new_mem : r_new ∈ RationalApproxSet a b n m :=
    (mem_rationalApproxSet_iff _ _ _ _ _).mpr <|
      (isRationalApproxOn_iff _ _ _ _ _).mpr
        ⟨p_new, add_mem hp₀_deg (Submodule.smul_mem _ ε hP), q_new,
          sub_mem hq₀_deg (Submodule.smul_mem _ ε hQ), hq_new_pos, fun _ ↦ rfl⟩
  let c₀ : ℝ := 2 * ε * δ ^ m₀ / (3 * q_max ^ 2)
  have hc₀_pos : 0 < c₀ := div_pos (by positivity) (by positivity)
  let B : ℝ := max ((E + M₀) / 2) (E - c₀)
  have hB_lt_E : B < E := max_lt (by linarith) (by linarith)
  have hnorm_new : ‖f - r_new‖ ≤ B := by
    refine (ContinuousMap.norm_le _ (le_trans (by linarith) (le_max_left _ _))).mpr fun t ↦ ?_
    have hq₀_t := hq_min_le t; have hq₀_M := hq_le_max t; have hqn := hq_new_bounds t
    let D : ℝ := q₀.eval t.1 * q_new.eval t.1
    have hD_low : q_min ^ 2 / 2 ≤ D := by dsimp [D]; nlinarith
    have hD_high : D ≤ 3 / 2 * q_max ^ 2 := by dsimp [D]; nlinarith
    have hD_pos : 0 < D := lt_of_lt_of_le (by positivity) hD_low
    have hdiff_eq : r_new t - r t = ε * w.eval t.1 / D := by
      have hrn : r_new t = (p₀.eval t.1 + ε * P.eval t.1) / (q₀.eval t.1 - ε * Q.eval t.1) := by
        change p_new.eval t.1 / q_new.eval t.1 = _
        simp [p_new, q_new, _root_.Polynomial.eval_add, _root_.Polynomial.eval_sub,
          _root_.Polynomial.eval_smul]
      have hrt : r t = p₀.eval t.1 / q₀.eval t.1 := hr_eq t
      have hw_t : w.eval t.1 = q₀.eval t.1 * P.eval t.1 + p₀.eval t.1 * Q.eval t.1 := by
        rw [hw_eq, _root_.Polynomial.eval_add, _root_.Polynomial.eval_mul,
          _root_.Polynomial.eval_mul]
      have hq_sub_eq : q₀.eval t.1 - ε * Q.eval t.1 = q_new.eval t.1 := by
        simp [q_new, _root_.Polynomial.eval_sub, _root_.Polynomial.eval_smul]
      have hq_sub_ne : q₀.eval t.1 - ε * Q.eval t.1 ≠ 0 := by
        rw [hq_sub_eq]; exact (hq_new_pos t.1 t.2).ne'
      rw [hrn, hrt]; simp only [D, ← hq_sub_eq, hw_t]
      field_simp [(hq₀_pos t.1 t.2).ne', hq_sub_ne]; ring
    have hft_eq : (f - r_new) t = e t - ε * w.eval t.1 / D := by
      change f t - r_new t = f t - r t - ε * w.eval t.1 / D; linarith
    have hw_le : |w.eval t.1| ≤ M_w := by
      simpa [M_w, Real.norm_eq_abs] using
        ContinuousMap.norm_coe_le_norm (w.toContinuousMapOn (Set.Icc a b)) t
    have hpert_le : |ε * w.eval t.1 / D| ≤ 2 * ε * M_w / q_min ^ 2 := by
      rw [abs_div, abs_mul, abs_of_pos hε_pos, abs_of_pos hD_pos]
      calc ε * |w.eval t.1| / D
          ≤ (ε * M_w) / (q_min ^ 2 / 2) :=
            div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hw_le hε_pos.le)
              (by positivity) hD_low
        _ = 2 * ε * M_w / q_min ^ 2 := by ring
    rw [hft_eq, Real.norm_eq_abs]
    rcases hcover t with hlow | ⟨hhigh, k, he_sign, hlt, hgt⟩
    · have htri := abs_sub (e t) (ε * w.eval t.1 / D)
      exact (by linarith : |e t - ε * w.eval t.1 / D| ≤ (E + M₀) / 2).trans (le_max_left _ _)
    · obtain ⟨hw_sign, hw_low⟩ := sign_and_bound_prod_sep hσ hδ hlt hgt
      rw [← hw_eval t.1] at hw_sign hw_low
      have he_abs := sign_negOnePow_mul_eq_abs hσ k he_sign
      have hw_abs := sign_negOnePow_mul_eq_abs hσ k hw_sign
      have hpert_abs : σ * (-1) ^ (k : ℕ) * (ε * w.eval t.1 / D) = ε * |w.eval t.1| / D := by
        calc σ * (-1) ^ (k : ℕ) * (ε * w.eval t.1 / D)
            = (ε / D) * (σ * (-1) ^ (k : ℕ) * w.eval t.1) := by ring
          _ = ε * |w.eval t.1| / D := by rw [hw_abs]; ring
      have hpert_eq_abs : |ε * w.eval t.1 / D| = ε * |w.eval t.1| / D := by
        rw [abs_div, abs_mul, abs_of_pos hε_pos, abs_of_pos hD_pos]
      have hpert_ge_c₀ : c₀ ≤ ε * |w.eval t.1| / D := by
        calc c₀ = (ε * δ ^ m₀) / (3 / 2 * q_max ^ 2) := by dsimp [c₀]; ring
          _ ≤ (ε * |w.eval t.1|) / D :=
              div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hw_low hε_pos.le)
                hD_pos hD_high
      have hdiff_pos : 0 < σ * (-1) ^ (k : ℕ) * (e t - ε * w.eval t.1 / D) := by
        rw [mul_sub, he_abs, hpert_abs]; linarith
      have habs_eq := sign_negOnePow_mul_eq_abs hσ k hdiff_pos
      have he_le_E : |e t| ≤ E := by
        simpa [E, Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm e t
      rw [mul_sub, he_abs, hpert_abs] at habs_eq
      exact (by linarith : |e t - ε * w.eval t.1 / D| ≤ E - c₀).trans (le_max_right _ _)
  intro hopt
  linarith [bestRationalUniformError_le_norm_sub f hr_new_mem]

private lemma isRationalEquioscillatingOn_of_norm_eq_pos {a b : ℝ} (hab : a < b)
    {n m : ℕ} (f : C(Set.Icc a b, ℝ)) {r : C(Set.Icc a b, ℝ)}
    (hr : r ∈ RationalApproxSet a b n m)
    (hopt : ‖f - r‖ = bestRationalUniformError a b n m f) (hE_pos : 0 < ‖f - r‖) :
    IsRationalEquioscillatingOn a b n m f r := by
  classical
  obtain ⟨p₀, q₀, hrep⟩ := exists_isReducedRationalRep hab.le hr
  let d : ℕ := rationalDefect a b n m r
  let e : C(Set.Icc a b, ℝ) := f - r
  let E : ℝ := ‖e‖
  obtain ⟨N₀, hN₀_pos, hI_osc⟩ := exists_uniform_mesh_osc hab e hE_pos
  let y : ℕ → ℝ := fun j ↦ a + (j : ℝ) / N₀ * (b - a)
  let I_set : ℕ → Set ℝ := fun j ↦ Set.Icc (y j) (y (j + 1))
  have hy_mono : StrictMono y := strictMono_uniform_grid hab hN₀_pos
  let posAtt : ℕ → Prop := fun j ↦ j < N₀ ∧ ∃ u : Set.Icc a b, u.1 ∈ I_set j ∧ e u = E
  let negAtt : ℕ → Prop := fun j ↦ j < N₀ ∧ ∃ u : Set.Icc a b, u.1 ∈ I_set j ∧ e u = -E
  have hnot_both : ∀ j, ¬ (posAtt j ∧ negAtt j) := by
    rintro j ⟨⟨_, u, hu, heu⟩, ⟨_, v, hv, hev⟩⟩
    have hosc := hI_osc hu hv
    rw [heu, hev, show E - -E = 2 * E by ring, abs_of_pos (by linarith)] at hosc; linarith
  let τ : ℕ → ℝ := fun j ↦ if posAtt j then 1 else if negAtt j then -1 else 0
  have hτ_ne : ∃ j < N₀, τ j ≠ 0 := by
    obtain ⟨t₀, -, ht₀_max⟩ := isCompact_univ.exists_isMaxOn
      ⟨⟨a, Set.left_mem_Icc.mpr hab.le⟩, trivial⟩ (continuous_abs.comp e.continuous).continuousOn
    have ht₀_abs : |e t₀| = E := le_antisymm
      (by simpa [E, Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm e t₀)
      ((ContinuousMap.norm_le e (abs_nonneg (e t₀))).mpr fun t ↦ by
        simpa [Real.norm_eq_abs] using ht₀_max (Set.mem_univ t))
    obtain ⟨j, hj, hj_mem⟩ := exists_subinterval_mem hab hN₀_pos t₀.2
    refine ⟨j, hj, ?_⟩
    rcases abs_eq hE_pos.le |>.mp ht₀_abs with hpos | hneg
    · simp [τ, show posAtt j from ⟨hj, t₀, hj_mem, hpos⟩]
    · have hnj : negAtt j := ⟨hj, t₀, hj_mem, hneg⟩
      simp [τ, show ¬ posAtt j from fun hpj ↦ hnot_both j ⟨hpj, hnj⟩, hnj]
  have hτ_adj : ∀ j, j + 1 < N₀ → τ j ≠ 0 → τ (j + 1) ≠ 0 → τ j = τ (j + 1) := by
    intro j hj1 hne1 hne2
    have hj : j < N₀ := Nat.lt_of_succ_lt hj1
    let mid : Set.Icc a b :=
      ⟨y (j + 1), subinterval_subset_Icc hab.le hj ⟨(hy_mono (Nat.lt_succ_self j)).le, le_rfl⟩⟩
    have hmid_L : mid.1 ∈ I_set j := ⟨(hy_mono (Nat.lt_succ_self j)).le, le_rfl⟩
    have hmid_R : mid.1 ∈ I_set (j + 1) := ⟨le_rfl, (hy_mono (Nat.lt_succ_self (j + 1))).le⟩
    have hpm : ∀ {i}, mid.1 ∈ I_set i → posAtt i → 0 < e mid := fun hmid ⟨_, u, hu, heu⟩ ↦ by
      have hosc := hI_osc hu hmid; rw [heu] at hosc; linarith [(abs_lt.mp hosc).2]
    have hnm : ∀ {i}, mid.1 ∈ I_set i → negAtt i → e mid < 0 := fun hmid ⟨_, u, hu, heu⟩ ↦ by
      have hosc := hI_osc hu hmid; rw [heu] at hosc; linarith [(abs_lt.mp hosc).1]
    by_cases hp1 : posAtt j
    · by_cases hp2 : posAtt (j + 1); · simp [τ, hp1, hp2]
      by_cases hn2 : negAtt (j + 1); · linarith [hpm hmid_L hp1, hnm hmid_R hn2]
      exact absurd (by simp [τ, hp2, hn2]) hne2
    · by_cases hn1 : negAtt j
      · by_cases hp2 : posAtt (j + 1); · linarith [hnm hmid_L hn1, hpm hmid_R hp2]
        by_cases hn2 : negAtt (j + 1); · simp [τ, hp1, hn1, hp2, hn2]
        exact absurd (by simp [τ, hp2, hn2]) hne2
      · exact absurd (by simp [τ, hp1, hn1]) hne1
  obtain ⟨m₀, σ, rep, sep, hσ, hrep_mono, hrep_tau, _, hcov⟩ :=
    exists_alternating_blocks_of_no_adj_opp N₀ τ
      (fun j _ ↦ by simp only [τ]; split_ifs <;> simp) hτ_ne hτ_adj
  have hd_le : d ≤ n + m := rationalDefect_le_add a b n m r
  by_cases hmn : n + m + 1 - d ≤ m₀
  · have hex_pt : ∀ k : ℕ, k < n + m + 2 - d →
        ∃ u : Set.Icc a b,
          (∃ hkm : k < m₀ + 1, u.1 ∈ I_set (rep ⟨k, hkm⟩)) ∧ e u = σ * (-1) ^ k * E := by
      intro k hk
      have hkm : k < m₀ + 1 := by omega
      let k' : Fin (m₀ + 1) := ⟨k, hkm⟩
      have hτk := (hrep_tau k').2
      rcases sign_mul_negOnePow_cases hσ k with h1 | hm1
      · have hτ1 : τ (rep k') = 1 := by simpa [k', h1] using hτk
        have hpj : posAtt (rep k') := by
          by_contra hnp
          simp only [τ, hnp, ↓reduceIte] at hτ1; split_ifs at hτ1 <;> norm_num at hτ1
        obtain ⟨_, u, hu, heu⟩ := hpj; exact ⟨u, ⟨hkm, hu⟩, by rw [heu, h1, one_mul]⟩
      · have hτm1 : τ (rep k') = -1 := by simpa [k', hm1] using hτk
        have hnj : negAtt (rep k') := by
          by_contra hnn
          simp only [τ, hnn, ↓reduceIte] at hτm1; split_ifs at hτm1 <;> norm_num at hτm1
        obtain ⟨_, u, hu, heu⟩ := hnj; exact ⟨u, ⟨hkm, hu⟩, by rw [heu, hm1, neg_one_mul]⟩
    let xFun : ℕ → ℝ := fun k ↦
      if hk : k < n + m + 2 - d then (hex_pt k hk).choose.1 else 0
    have hx_mem : ∀ k : Fin (n + m + 2 - d), xFun k.1 ∈ Set.Icc a b := fun k ↦ by
      have hk : (k : ℕ) < n + m + 2 - d := k.isLt
      simp only [xFun, dite_eq_left hk]; exact (hex_pt k.1 hk).choose.2
    have hx_mono : StrictMono (fun k : Fin (n + m + 2 - d) ↦ xFun k.1) := by
      refine strictMono_of_nat_step fun k hk ↦ ?_
      have hk0 : k < n + m + 2 - d := by omega
      simp only [xFun, dite_eq_left hk0, dite_eq_left hk]
      obtain ⟨hkm0, hu0⟩ := (hex_pt k hk0).choose_spec.1
      obtain ⟨hkm1, hu1⟩ := (hex_pt (k + 1) hk).choose_spec.1
      let k0 : Fin (m₀ + 1) := ⟨k, hkm0⟩
      let k1 : Fin (m₀ + 1) := ⟨k + 1, hkm1⟩
      have hlt_rep : rep k0 < rep k1 := hrep_mono (Fin.lt_def.mpr (Nat.lt_succ_self k))
      have hne_succ : rep k0 + 1 ≠ rep k1 := fun heq ↦ by
        have heq_τ := hτ_adj (rep k0) (heq ▸ (hrep_tau k1).1)
          ((hrep_tau k0).2 ▸ sign_mul_negOnePow_ne_zero hσ k0)
          (heq ▸ (hrep_tau k1).2 ▸ sign_mul_negOnePow_ne_zero hσ k1)
        rw [heq, (hrep_tau k0).2, (hrep_tau k1).2] at heq_τ
        change σ * (-1) ^ k = σ * (-1) ^ (k + 1) at heq_τ
        rw [pow_succ] at heq_τ; exact sign_mul_negOnePow_ne_zero hσ k (by linarith)
      exact (hu0.2.trans_lt (hy_mono (lt_of_le_of_ne hlt_rep hne_succ))).trans_le hu1.1
    refine (isRationalEquioscillatingOn_iff a b n m f r).mpr
      ⟨hr, fun k ↦ xFun k.1, hx_mem, σ, hx_mono, hσ, fun k ↦ ?_⟩
    have hk : (k : ℕ) < n + m + 2 - d := k.isLt
    have heq_pt : (⟨xFun k.1, hx_mem k⟩ : Set.Icc a b) = (hex_pt k.1 hk).choose :=
      Subtype.ext (by simp only [xFun, dite_eq_left hk])
    change e ⟨xFun k.1, hx_mem k⟩ = _
    rw [heq_pt]
    exact (hex_pt k.1 hk).choose_spec.2
  · push Not at hmn
    let z : Fin m₀ → ℝ := fun q ↦ (y (sep q + 1) + y (sep q + 2)) / 2
    let δ : ℝ := (b - a) / (2 * N₀)
    let K₀ : Set (Set.Icc a b) :=
      ⋃ j ∈ Finset.filter (fun j ↦ τ j = 0) (Finset.range N₀), {t : Set.Icc a b | t.1 ∈ I_set j}
    have hK₀_closed : IsClosed K₀ :=
      isClosed_biUnion_finset fun _ _ ↦ isClosed_Icc.preimage continuous_subtype_val
    have hK₀_lt_E : ∀ t ∈ K₀, |e t| < E := by
      intro t ht; simp only [K₀, Set.mem_iUnion, Finset.mem_filter, Finset.mem_range] at ht
      rcases ht with ⟨j, ⟨hj, hτ0⟩, ht_mem⟩
      refine lt_of_le_of_ne
        (by simpa [E, Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm e t) fun heq ↦ ?_
      rcases abs_eq hE_pos.le |>.mp heq with hpos | hneg
      · simp [τ, show posAtt j from ⟨hj, t, ht_mem, hpos⟩] at hτ0
      · have hnj : negAtt j := ⟨hj, t, ht_mem, hneg⟩
        simp [τ, show ¬ posAtt j from fun hpj ↦ hnot_both j ⟨hpj, hnj⟩, hnj] at hτ0
    obtain ⟨M₀, hM₀_nonneg, hM₀_lt, hM₀_bound⟩ :
        ∃ M₀ : ℝ, 0 ≤ M₀ ∧ M₀ < E ∧ ∀ t ∈ K₀, |e t| ≤ M₀ := by
      by_cases hK₀_ne : K₀.Nonempty
      · obtain ⟨t_max, ht_max_mem, ht_max⟩ := hK₀_closed.isCompact.exists_isMaxOn hK₀_ne
          (continuous_abs.comp e.continuous).continuousOn
        exact ⟨|e t_max|, abs_nonneg _, hK₀_lt_E t_max ht_max_mem, fun t ht ↦ ht_max ht⟩
      · rw [Set.not_nonempty_iff_eq_empty] at hK₀_ne
        exact ⟨0, le_rfl, hE_pos, fun t ht ↦ False.elim (by simp [hK₀_ne] at ht)⟩
    refine False.elim (not_bestRationalUniformError_of_sep_polynomial hab f hrep
      (by omega) hE_pos hσ (by positivity : 0 < δ) hM₀_nonneg hM₀_lt z (fun t ↦ ?_) hopt)
    obtain ⟨j, hj, hj_mem⟩ := exists_subinterval_mem hab hN₀_pos t.2
    by_cases hτj : τ j = 0
    · left; apply hM₀_bound
      simp only [K₀, Set.mem_iUnion, Finset.mem_filter, Finset.mem_range]
      exact ⟨j, ⟨hj, hτj⟩, hj_mem⟩
    · right
      obtain ⟨k, hk_sign, hk_gt, hk_le⟩ := hcov j hj hτj
      have he_bounds : E / 2 < |e t| ∧ 0 < σ * (-1) ^ (k : ℕ) * e t := by
        by_cases hpj : posAtt j
        · simp only [τ, hpj, ↓reduceIte] at hk_sign; obtain ⟨_, u, hu, heu⟩ := hpj
          have hosc := hI_osc hu hj_mem; rw [heu] at hosc
          exact ⟨(by linarith [(abs_lt.mp hosc).2] : E / 2 < e t).trans_le (le_abs_self _),
            by rw [← hk_sign, one_mul]; linarith [(abs_lt.mp hosc).2]⟩
        · have hnj : negAtt j := by by_contra hnn; simp [τ, hpj, hnn] at hτj
          simp only [τ, hpj, hnj, ↓reduceIte] at hk_sign; obtain ⟨_, u, hu, heu⟩ := hnj
          have hosc := hI_osc hu hj_mem; rw [heu] at hosc
          have het : e t < -(E / 2) := by linarith [(abs_lt.mp hosc).1]
          exact ⟨by rw [abs_of_neg (by linarith)]; linarith,
            by rw [← hk_sign, neg_one_mul]; linarith⟩
      refine ⟨he_bounds.1, k, he_bounds.2, fun q hqk ↦ ?_, fun q hkq ↦ ?_⟩
      · have hy_le : y (sep q + 2) ≤ t.1 := (hy_mono.monotone (hk_gt q hqk)).trans hj_mem.1
        have hz_diff : y (sep q + 2) - z q = δ := by
          simp only [z, δ, y, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]; ring
        linarith
      · have hy_ge : t.1 ≤ y (sep q + 1) :=
          hj_mem.2.trans (hy_mono.monotone (Nat.succ_le_succ (hk_le q hkq)))
        have hz_diff : z q - y (sep q + 1) = δ := by
          simp only [z, δ, y, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]; ring
        linarith

/-! ### Achieser's Rational Equioscillation Theorem -/

/-- **Necessity direction of Achieser's theorem**: on a nondegenerate compact interval
`Set.Icc a b` (`a < b`), any `r ∈ RationalApproxSet a b n m` attaining
`PaperLib.Polynomial.bestRationalUniformError a b n m f` rationally equioscillates for `f`. -/
theorem isRationalEquioscillatingOn_of_norm_sub_eq_bestRationalUniformError {a b : ℝ}
    (hab : a < b) {n m : ℕ} {f r : C(Set.Icc a b, ℝ)}
    (hr : r ∈ RationalApproxSet a b n m)
    (hopt : ‖f - r‖ = bestRationalUniformError a b n m f) :
    IsRationalEquioscillatingOn a b n m f r := by
  rcases eq_or_lt_of_le (norm_nonneg (f - r)) with hE0 | hE_pos
  · have hsub0 : f - r = 0 := norm_eq_zero.mp hE0.symm
    let d := rationalDefect a b n m r
    have hd_le : d ≤ n + m := rationalDefect_le_add a b n m r
    let M : ℕ := n + m + 1 - d
    have hM_pos : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
    let x : Fin (n + m + 2 - d) → ℝ := fun k ↦ a + (k : ℝ) / M * (b - a)
    have : 0 < b - a := sub_pos.mpr hab
    have hx_mem : ∀ k : Fin (n + m + 2 - d), x k ∈ Set.Icc a b := fun k ↦ by
      have h0 : 0 ≤ (k : ℝ) / M * (b - a) := by positivity
      have hk_le : (k : ℝ) / M ≤ 1 :=
        (div_le_one hM_pos).mpr (by exact_mod_cast (by have := k.isLt; omega : (k : ℕ) ≤ M))
      exact ⟨by dsimp [x]; linarith, by dsimp [x]; nlinarith⟩
    have hx_mono : StrictMono x := fun i j hij ↦ by
      dsimp [x]; have := div_lt_div_of_pos_right (Nat.cast_lt.mpr hij) hM_pos; nlinarith
    refine (isRationalEquioscillatingOn_iff a b n m f r).mpr
      ⟨hr, x, hx_mem, 1, hx_mono, Or.inl rfl, fun k ↦ ?_⟩
    have hval : (f - r) ⟨x k, hx_mem k⟩ = 0 := by rw [hsub0]; rfl
    change (f - r) ⟨x k, hx_mem k⟩ = _
    rw [hval, ← hE0, mul_zero]
  · exact isRationalEquioscillatingOn_of_norm_eq_pos hab f hr hopt hE_pos

/-- **Achieser's rational equioscillation theorem**: on a nondegenerate compact interval
`Set.Icc a b` (`a < b`), a rational approximant `r ∈ RationalApproxSet a b n m` attains
`PaperLib.Polynomial.bestRationalUniformError a b n m f` if and only if
`PaperLib.Polynomial.IsRationalEquioscillatingOn a b n m f r`. -/
theorem bestRationalUniformError_eq_norm_iff_isRationalEquioscillatingOn {a b : ℝ} (hab : a < b)
    (n m : ℕ) (f : C(Set.Icc a b, ℝ)) {r : C(Set.Icc a b, ℝ)}
    (hr : r ∈ RationalApproxSet a b n m) :
    bestRationalUniformError a b n m f = ‖f - r‖ ↔ IsRationalEquioscillatingOn a b n m f r :=
  ⟨fun h ↦ isRationalEquioscillatingOn_of_norm_sub_eq_bestRationalUniformError hab hr h.symm,
    bestRationalUniformError_eq_norm_of_isRationalEquioscillatingOn hab⟩

/-! ### Global Uniqueness of Best Rational Approximants -/

private lemma natDegree_pos_of_isRoot {h : ℝ[X]} (hh : h ≠ 0) {c : ℝ} (hc : h.eval c = 0) :
    1 ≤ h.natDegree := by
  by_contra hlt
  have hC : h = _root_.Polynomial.C (h.coeff 0) :=
    _root_.Polynomial.eq_C_of_natDegree_eq_zero (by omega)
  have hc0 : h.coeff 0 = 0 := by
    have hev := congrArg (_root_.Polynomial.eval c) hC
    rw [_root_.Polynomial.eval_C, hc] at hev
    exact hev.symm
  exact hh (by rw [hC, hc0, map_zero])

private lemma factor_root_natDegree {h : ℝ[X]} (hh : h ≠ 0) {c : ℝ} (hc : h.eval c = 0) :
    ∃ g : ℝ[X], g ≠ 0 ∧ h = (_root_.Polynomial.X - _root_.Polynomial.C c) * g ∧
      h.natDegree = 1 + g.natDegree := by
  obtain ⟨g, hg⟩ := _root_.Polynomial.dvd_iff_isRoot.mpr hc
  have hg_ne : g ≠ 0 := fun hg0 ↦ hh (by rw [hg, hg0, mul_zero])
  refine ⟨g, hg_ne, hg, ?_⟩
  rw [hg, _root_.Polynomial.natDegree_mul (_root_.Polynomial.X_sub_C_ne_zero c) hg_ne,
    _root_.Polynomial.natDegree_X_sub_C]

private lemma drop_two_nodes_strictMono {M : ℕ} (hM : 2 ≤ M) {t : Fin (M + 1) → ℝ}
    (ht : StrictMono t) {k : ℕ} (hkM : k + 1 ≤ M) :
    StrictMono (fun i : Fin (M - 1) ↦
      if hi : (i : ℕ) < k then t ⟨i.1, by omega⟩ else t ⟨i.1 + 2, by omega⟩) := by
  intro i j hij
  dsimp only
  by_cases hi : (i : ℕ) < k <;> by_cases hj : (j : ℕ) < k
  · simp only [hi, hj, ↓reduceDIte]; exact ht (Fin.lt_def.mpr hij)
  · simp only [hi, hj, ↓reduceDIte]
    exact ht (Fin.lt_def.mpr (by change (i : ℕ) < (j : ℕ) + 2; omega))
  · exact absurd (lt_of_le_of_lt (Nat.le_of_not_lt hi) (lt_trans hij hj)) (lt_irrefl _)
  · simp only [hi, hj, ↓reduceDIte]
    exact ht (Fin.lt_def.mpr (by change (i : ℕ) + 2 < (j : ℕ) + 2; omega))

private lemma mul_nonneg_of_eq_div_pos {a b d q : ℝ} (hd : 0 < d) (ha : a = d * q)
    (hb : 0 ≤ b * a) : 0 ≤ b * q := by
  have hrew : b * q = (b * a) * d⁻¹ := by rw [ha]; field_simp [hd.ne']
  rw [hrew]; exact mul_nonneg hb (inv_nonneg.mpr hd.le)

private lemma natDegree_ge_of_alternating_nonneg :
    ∀ (M : ℕ) (h : ℝ[X]), h ≠ 0 → ∀ (t : Fin (M + 1) → ℝ), StrictMono t →
      ∀ (σ : ℝ), (σ = 1 ∨ σ = -1) →
      (∀ j : Fin (M + 1), 0 ≤ σ * (-1) ^ (j : ℕ) * h.eval (t j)) → M ≤ h.natDegree := by
  intro M
  induction M using Nat.strong_induction_on with
  | ind M ih =>
    intro h hh t ht σ hσ hsign
    rcases Nat.lt_trichotomy M 1 with h0 | rfl | hge2
    · rw [show M = 0 by omega]; exact Nat.zero_le _
    · by_cases h0 : h.eval (t 0) = 0
      · exact natDegree_pos_of_isRoot hh h0
      · by_cases h1 : h.eval (t 1) = 0
        · exact natDegree_pos_of_isRoot hh h1
        · have hs0 : 0 < σ * h.eval (t 0) :=
            lt_of_le_of_ne (by simpa using hsign 0) (fun heq ↦ h0 <| by
              rcases hσ with rfl | rfl <;> linarith)
          have hs1 : 0 < -σ * h.eval (t 1) :=
            lt_of_le_of_ne (by simpa using hsign 1) (fun heq ↦ h1 <| by
              rcases hσ with rfl | rfl <;> linarith)
          have hmul : h.eval (t 0) * h.eval (t 1) < 0 := by
            have hprod := mul_pos hs0 hs1
            have hsq : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
            have hrew : (σ * h.eval (t 0)) * (-σ * h.eval (t 1)) =
                -(σ ^ 2 * (h.eval (t 0) * h.eval (t 1))) := by ring
            rw [hrew, hsq, one_mul] at hprod; linarith
          obtain ⟨c, -, hc⟩ : ∃ c ∈ Set.Icc (t 0) (t 1), h.eval c = 0 := by
            rcases lt_or_gt_of_ne h0 with hn | hp
            · exact intermediate_value_Icc (ht (by decide : (0 : Fin 2) < 1)).le
                h.continuous.continuousOn ⟨hn.le, (pos_of_mul_neg_right hmul hn.le).le⟩
            · exact intermediate_value_Icc' (ht (by decide : (0 : Fin 2) < 1)).le
                h.continuous.continuousOn ⟨(neg_of_mul_neg_right hmul hp.le).le, hp.le⟩
          exact natDegree_pos_of_isRoot hh hc
    · have hM2 : 2 ≤ M := hge2
      by_cases ht0 : h.eval (t 0) = 0
      · obtain ⟨g, hg_ne, hg_eq, hg_deg⟩ := factor_root_natDegree hh ht0
        have hev_g : ∀ u : ℝ, h.eval u = (u - t 0) * g.eval u := fun u ↦ by
          simpa [_root_.Polynomial.eval_mul, _root_.Polynomial.eval_sub,
            _root_.Polynomial.eval_X, _root_.Polynomial.eval_C]
            using congrArg (_root_.Polynomial.eval u) hg_eq
        have hih := ih (M - 1) (by omega) g hg_ne
          (fun j : Fin ((M - 1) + 1) ↦ t ⟨j.1 + 1, by omega⟩)
          (fun i j hij ↦ ht (Fin.lt_def.mpr (Nat.add_lt_add_right hij 1)))
          (-σ) (by rcases hσ with rfl | rfl <;> simp) fun j ↦ by
            have hj := hsign ⟨j.1 + 1, by omega⟩
            have hlt : 0 < t ⟨j.1 + 1, by omega⟩ - t 0 :=
              sub_pos.mpr (ht (Fin.lt_def.mpr (by change (0 : ℕ) < j.1 + 1; omega)))
            have hj' : 0 ≤ (-σ) * (-1) ^ (j : ℕ) * h.eval (t ⟨j.1 + 1, by omega⟩) := by
              simpa [pow_succ, mul_assoc, mul_comm, mul_left_comm] using hj
            exact mul_nonneg_of_eq_div_pos hlt (hev_g _) hj'
        omega
      · by_cases htM : h.eval (t (Fin.last M)) = 0
        · obtain ⟨g, hg_ne, hg_eq, hg_deg⟩ := factor_root_natDegree hh htM
          have hev_g : ∀ u : ℝ, h.eval u = (t (Fin.last M) - u) * (-g).eval u := fun u ↦ by
            have := congrArg (_root_.Polynomial.eval u) hg_eq
            simp only [_root_.Polynomial.eval_mul, _root_.Polynomial.eval_sub,
              _root_.Polynomial.eval_X, _root_.Polynomial.eval_C] at this
            simp only [_root_.Polynomial.eval_neg]; linarith
          have hih := ih (M - 1) (by omega) (-g) (neg_ne_zero.mpr hg_ne)
            (fun j : Fin ((M - 1) + 1) ↦ t ⟨j.1, by omega⟩)
            (fun i j hij ↦ ht (Fin.lt_def.mpr hij)) σ hσ fun j ↦ by
              have hj := hsign ⟨j.1, by omega⟩
              have hlt : 0 < t (Fin.last M) - t ⟨j.1, by omega⟩ :=
                sub_pos.mpr (ht (Fin.lt_def.mpr (by
                  change (j : ℕ) < (Fin.last M : ℕ); rw [Fin.val_last]; omega)))
              exact mul_nonneg_of_eq_div_pos hlt (hev_g _) (by simpa using hj)
          rw [_root_.Polynomial.natDegree_neg] at hih; omega
        · by_cases hex_zero : ∃ j : Fin (M + 1), h.eval (t j) = 0
          · classical
            let P : ℕ → Prop := fun j ↦ ∃ hj : j < M + 1, h.eval (t ⟨j, hj⟩) = 0
            have hex_nat : ∃ j, P j := by rcases hex_zero with ⟨j, hj⟩; exact ⟨j.1, j.2, hj⟩
            let k : ℕ := Nat.find hex_nat
            have hk_spec : P k := Nat.find_spec hex_nat
            rcases hk_spec with ⟨hk_lt, hk_eval⟩
            have hk1 : 1 ≤ k := by
              by_contra h0
              have hk0 : k = 0 := by omega
              simp only [hk0] at hk_eval; exact ht0 hk_eval
            have hkM : k + 1 ≤ M := by
              by_contra hge
              have hk_last : k = M := by omega
              have hfin : (Fin.last M : Fin (M + 1)) = ⟨k, hk_lt⟩ := Fin.ext hk_last.symm
              exact htM (hfin ▸ hk_eval)
            obtain ⟨g, hg_ne, hg_eq, hg_deg⟩ := factor_root_natDegree hh hk_eval
            have hev_g : ∀ u : ℝ, h.eval u = (u - t ⟨k, hk_lt⟩) * g.eval u := fun u ↦ by
              simpa [_root_.Polynomial.eval_mul, _root_.Polynomial.eval_sub,
                _root_.Polynomial.eval_X, _root_.Polynomial.eval_C]
                using congrArg (_root_.Polynomial.eval u) hg_eq
            have hk_min : h.eval (t ⟨k - 1, by omega⟩) ≠ 0 := fun hprev ↦
              Nat.find_min hex_nat (by omega : k - 1 < k) ⟨by omega, hprev⟩
            obtain ⟨c, hc_lo, hc_hi, hc_eval⟩ :
                ∃ c : ℝ, t ⟨k - 1, by omega⟩ < c ∧ c ≤ t ⟨k + 1, by omega⟩ ∧
                  g.eval c = 0 := by
              by_cases hk_succ : h.eval (t ⟨k + 1, by omega⟩) = 0
              · refine ⟨t ⟨k + 1, by omega⟩, ht (Fin.lt_def.mpr (by change k - 1 < k + 1; omega)),
                  le_rfl, ?_⟩
                have hev := hev_g (t ⟨k + 1, by omega⟩)
                rw [hk_succ] at hev
                have hne : t ⟨k + 1, by omega⟩ - t ⟨k, hk_lt⟩ ≠ 0 :=
                  sub_ne_zero.mpr (ht (Fin.lt_def.mpr (by change k < k + 1; omega))).ne'
                exact (mul_eq_zero.mp hev.symm).resolve_left hne
              · have hs_prev : 0 < σ * (-1) ^ (k - 1) * h.eval (t ⟨k - 1, by omega⟩) :=
                  lt_of_le_of_ne (by simpa using hsign ⟨k - 1, by omega⟩) fun heq ↦
                    hk_min (by rcases sign_mul_negOnePow_cases hσ (k - 1) with h1 | hm1 <;>
                      [rw [h1, one_mul] at heq; rw [hm1, neg_one_mul] at heq] <;> linarith)
                have hs_succ : 0 < σ * (-1) ^ (k + 1) * h.eval (t ⟨k + 1, by omega⟩) :=
                  lt_of_le_of_ne (by simpa using hsign ⟨k + 1, by omega⟩) fun heq ↦
                    hk_succ (by rcases sign_mul_negOnePow_cases hσ (k + 1) with h1 | hm1 <;>
                      [rw [h1, one_mul] at heq; rw [hm1, neg_one_mul] at heq] <;> linarith)
                have hpow_eq : (-1 : ℝ) ^ (k + 1) = (-1 : ℝ) ^ (k - 1) := by
                  rw [show k + 1 = (k - 1) + 2 by omega, pow_add]; norm_num
                have hprod_h : 0 < h.eval (t ⟨k - 1, by omega⟩) * h.eval (t ⟨k + 1, by omega⟩) := by
                  have hmul := mul_pos hs_prev hs_succ
                  have hrew : (σ * (-1) ^ (k - 1) * h.eval (t ⟨k - 1, by omega⟩)) *
                      (σ * (-1) ^ (k + 1) * h.eval (t ⟨k + 1, by omega⟩)) =
                      (σ * (-1) ^ (k - 1)) ^ 2 *
                        (h.eval (t ⟨k - 1, by omega⟩) * h.eval (t ⟨k + 1, by omega⟩)) := by
                    rw [hpow_eq]; ring
                  rw [hrew, sign_mul_negOnePow_sq hσ (k - 1), one_mul] at hmul; exact hmul
                have hd1 : t ⟨k - 1, by omega⟩ - t ⟨k, hk_lt⟩ < 0 :=
                  sub_neg.mpr (ht (Fin.lt_def.mpr (by change k - 1 < k; omega)))
                have hd2 : 0 < t ⟨k + 1, by omega⟩ - t ⟨k, hk_lt⟩ :=
                  sub_pos.mpr (ht (Fin.lt_def.mpr (by change k < k + 1; omega)))
                have hprod_g : g.eval (t ⟨k - 1, by omega⟩) * g.eval (t ⟨k + 1, by omega⟩) < 0 := by
                  have hfac : ((t ⟨k - 1, by omega⟩ - t ⟨k, hk_lt⟩) *
                        (t ⟨k + 1, by omega⟩ - t ⟨k, hk_lt⟩)) *
                        (g.eval (t ⟨k - 1, by omega⟩) * g.eval (t ⟨k + 1, by omega⟩)) =
                      h.eval (t ⟨k - 1, by omega⟩) * h.eval (t ⟨k + 1, by omega⟩) := by
                    rw [hev_g, hev_g]; ring
                  exact neg_of_mul_pos_right (hfac.symm ▸ hprod_h)
                    (mul_neg_of_neg_of_pos hd1 hd2).le
                have hg_ne_prev : g.eval (t ⟨k - 1, by omega⟩) ≠ 0 := fun h0 ↦ by
                  rw [h0, zero_mul] at hprod_g; exact lt_irrefl 0 hprod_g
                have hle_iv : t ⟨k - 1, by omega⟩ ≤ t ⟨k + 1, by omega⟩ :=
                  (ht (Fin.lt_def.mpr (by change k - 1 < k + 1; omega))).le
                obtain ⟨c, hc_mem, hc0⟩ : ∃ c ∈ Set.Ioo (t ⟨k - 1, by omega⟩)
                    (t ⟨k + 1, by omega⟩), g.eval c = 0 := by
                  rcases lt_or_gt_of_ne hg_ne_prev with hn | hp
                  · exact intermediate_value_Ioo hle_iv g.continuous.continuousOn
                      ⟨hn, pos_of_mul_neg_right hprod_g hn.le⟩
                  · exact intermediate_value_Ioo' hle_iv g.continuous.continuousOn
                      ⟨neg_of_mul_neg_right hprod_g hp.le, hp⟩
                exact ⟨c, hc_mem.1, hc_mem.2.le, hc0⟩
            obtain ⟨q, hq_ne, hq_eq, hq_deg⟩ := factor_root_natDegree hg_ne hc_eval
            have heval_fac : ∀ u : ℝ,
                h.eval u = ((u - t ⟨k, hk_lt⟩) * (u - c)) * q.eval u := fun u ↦ by
              have hpol : h = ((_root_.Polynomial.X - _root_.Polynomial.C (t ⟨k, hk_lt⟩)) *
                  (_root_.Polynomial.X - _root_.Polynomial.C c)) * q := by
                rw [mul_assoc, ← hq_eq, ← hg_eq]
              simpa [_root_.Polynomial.eval_mul, _root_.Polynomial.eval_sub,
                _root_.Polynomial.eval_X, _root_.Polynomial.eval_C]
                using congrArg (_root_.Polynomial.eval u) hpol
            let y : Fin ((M - 2) + 1) → ℝ := fun i ↦
              if hi : (i : ℕ) < k then t ⟨i.1, by omega⟩ else t ⟨i.1 + 2, by omega⟩
            have hy_mono : StrictMono y := fun i j hij ↦ by
              have hle_eq : M - 2 + 1 = M - 1 := by omega
              let e : Fin (M - 2 + 1) ≃o Fin (M - 1) := Fin.castOrderIso hle_eq
              simpa [y, e] using drop_two_nodes_strictMono hM2 ht hkM (e.strictMono hij)
            have hih := ih (M - 2) (by omega) q hq_ne y hy_mono σ hσ fun i ↦ by
              dsimp only [y]
              split_ifs with hi
              · have hsi := hsign ⟨i.1, by omega⟩
                have hle_tk : t ⟨i.1, by omega⟩ ≤ t ⟨k - 1, by omega⟩ :=
                  ht.monotone (Fin.le_def.mpr (by change i.1 ≤ k - 1; omega))
                have hf1 : t ⟨i.1, by omega⟩ - t ⟨k, hk_lt⟩ < 0 :=
                  sub_neg.mpr (hle_tk.trans_lt (ht (Fin.lt_def.mpr (by change k - 1 < k; omega))))
                have hf2 : t ⟨i.1, by omega⟩ - c < 0 := sub_neg.mpr (hle_tk.trans_lt hc_lo)
                exact mul_nonneg_of_eq_div_pos (mul_pos_of_neg_of_neg hf1 hf2) (heval_fac _)
                  (by simpa using hsi)
              · have hsi := hsign ⟨i.1 + 2, by omega⟩
                have hgt_tk1 : t ⟨k + 1, by omega⟩ < t ⟨i.1 + 2, by omega⟩ :=
                  ht (Fin.lt_def.mpr (by change k + 1 < i.1 + 2; omega))
                have hf1 : 0 < t ⟨i.1 + 2, by omega⟩ - t ⟨k, hk_lt⟩ :=
                  sub_pos.mpr ((ht (Fin.lt_def.mpr (by change k < k + 1; omega))).trans hgt_tk1)
                have hf2 : 0 < t ⟨i.1 + 2, by omega⟩ - c := sub_pos.mpr (hc_hi.trans_lt hgt_tk1)
                have hsi' : 0 ≤ σ * (-1) ^ (i : ℕ) * h.eval (t ⟨i.1 + 2, by omega⟩) := by
                  have hpow : (-1 : ℝ) ^ (i.1 + 2) = (-1 : ℝ) ^ (i : ℕ) := by
                    rw [pow_add]; norm_num
                  simpa [hpow] using hsi
                exact mul_nonneg_of_eq_div_pos (mul_pos hf1 hf2) (heval_fac _) hsi'
            omega
          · push Not at hex_zero
            by_contra! hlt
            have hroots : ∀ j : Fin M,
                ∃ z ∈ Set.Ioo (t j.castSucc) (t j.succ), h.eval z = 0 := fun j ↦ by
              have h0_ne := hex_zero j.castSucc; have h1_ne := hex_zero j.succ
              have hs0 : 0 < σ * (-1) ^ (j : ℕ) * h.eval (t j.castSucc) :=
                lt_of_le_of_ne (by simpa [Fin.val_castSucc] using hsign j.castSucc) fun heq ↦
                  h0_ne (by rcases sign_mul_negOnePow_cases hσ j with h1 | hm1 <;>
                    [rw [h1, one_mul] at heq; rw [hm1, neg_one_mul] at heq] <;> linarith)
              have hs1 : 0 < σ * (-1) ^ (j.1 + 1) * h.eval (t j.succ) :=
                lt_of_le_of_ne (by simpa [Fin.val_succ] using hsign j.succ) fun heq ↦
                  h1_ne (by rcases sign_mul_negOnePow_cases hσ (j.1 + 1) with h1 | hm1 <;>
                    [rw [h1, one_mul] at heq; rw [hm1, neg_one_mul] at heq] <;> linarith)
              have hmul : h.eval (t j.castSucc) * h.eval (t j.succ) < 0 := by
                have hprod := mul_pos hs0 hs1
                have hrew : (σ * (-1) ^ (j : ℕ) * h.eval (t j.castSucc)) *
                    (σ * (-1) ^ (j.1 + 1) * h.eval (t j.succ)) =
                    -((σ * (-1) ^ (j : ℕ)) ^ 2 *
                      (h.eval (t j.castSucc) * h.eval (t j.succ))) := by rw [pow_succ]; ring
                rw [hrew, sign_mul_negOnePow_sq hσ j, one_mul] at hprod; linarith
              have hle : t j.castSucc ≤ t j.succ := (ht j.castSucc_lt_succ).le
              rcases lt_or_gt_of_ne h0_ne with hn | hp
              · exact intermediate_value_Ioo hle h.continuous.continuousOn
                  ⟨hn, pos_of_mul_neg_right hmul hn.le⟩
              · exact intermediate_value_Ioo' hle h.continuous.continuousOn
                  ⟨neg_of_mul_neg_right hmul hp.le, hp⟩
            choose z hz_mem hz_eval using hroots
            have hz_mono : StrictMono z := fun i j hij ↦
              ((hz_mem i).2.trans_le (ht.monotone (Fin.succ_le_castSucc_iff.mpr hij))).trans
                (hz_mem j).1
            have hdeg_lt : h.degree < (Finset.univ : Finset (Fin M)).card := by
              rw [Finset.card_univ, Fintype.card_fin, _root_.Polynomial.degree_eq_natDegree hh]
              exact WithBot.coe_lt_coe.mpr hlt
            exact hh (_root_.Polynomial.eq_zero_of_degree_lt_of_eval_index_eq_zero Finset.univ
              hz_mono.injective.injOn hdeg_lt fun j _ ↦ hz_eval j)

/-- **Global uniqueness of best uniform rational approximants**: on `Set.Icc a b` (`a < b`),
any two functions `r₁, r₂ ∈ RationalApproxSet a b n m` attaining
`PaperLib.Polynomial.bestRationalUniformError a b n m f` coincide on `Set.Icc a b`. -/
theorem eq_of_norm_sub_eq_bestRationalUniformError {a b : ℝ} (hab : a < b) {n m : ℕ}
    {f r₁ r₂ : C(Set.Icc a b, ℝ)}
    (hr₁ : r₁ ∈ RationalApproxSet a b n m) (hr₂ : r₂ ∈ RationalApproxSet a b n m)
    (h₁ : ‖f - r₁‖ = bestRationalUniformError a b n m f)
    (h₂ : ‖f - r₂‖ = bestRationalUniformError a b n m f) :
    r₁ = r₂ := by
  rcases eq_or_lt_of_le (bestRationalUniformError_nonneg a b n m f) with hE0 | _
  · have h1 : f - r₁ = 0 := norm_eq_zero.mp (h₁.trans hE0.symm)
    have h2 : f - r₂ = 0 := norm_eq_zero.mp (h₂.trans hE0.symm)
    rw [← sub_eq_zero.mp h1, ← sub_eq_zero.mp h2]
  · obtain ⟨_, x, hx, σ, hx_mono, hσ, halt⟩ :=
      (isRationalEquioscillatingOn_iff a b n m f r₁).mp
        (isRationalEquioscillatingOn_of_norm_sub_eq_bestRationalUniformError hab hr₁ h₁)
    obtain ⟨p₁, q₁, hrep₁⟩ := exists_isReducedRationalRep hab.le hr₁
    obtain ⟨_, _, _, hq₁_pos, hr₁_eq⟩ := (isReducedRationalRep_iff _ _ _ _ _ _ _).mp hrep₁
    obtain ⟨p₂, hp₂, q₂, hq₂, hq₂_pos, hr₂_eq⟩ :=
      (isRationalApproxOn_iff _ _ _ _ _).mp ((mem_rationalApproxSet_iff _ _ _ _ _).mp hr₂)
    let d₁ := rationalDefect a b n m r₁
    let Δ : ℝ[X] := q₁ * p₂ + p₁ * (-q₂)
    have hΔ_deg : Δ ∈ _root_.Polynomial.degreeLE ℝ (n + m - d₁) :=
      mul_add_mul_mem_degreeLE_sub_rationalDefect hab hrep₁ hp₂ (neg_mem hq₂)
    have hΔ_nonneg : ∀ k : Fin (n + m + 2 - d₁), 0 ≤ σ * (-1) ^ (k : ℕ) * Δ.eval (x k) := by
      intro k
      have hfr₁ : σ * (-1) ^ (k : ℕ) * (f ⟨x k, hx k⟩ - r₁ ⟨x k, hx k⟩) = ‖f - r₁‖ := by
        rw [halt k]
        calc σ * (-1) ^ (k : ℕ) * (σ * (-1) ^ (k : ℕ) * ‖f - r₁‖)
            = (σ * (-1) ^ (k : ℕ)) ^ 2 * ‖f - r₁‖ := by ring
          _ = ‖f - r₁‖ := by rw [sign_mul_negOnePow_sq hσ k, one_mul]
      have hfr₂ : σ * (-1) ^ (k : ℕ) * (f ⟨x k, hx k⟩ - r₂ ⟨x k, hx k⟩) ≤ ‖f - r₂‖ :=
        (le_abs_self _).trans (by
          rw [abs_mul, abs_sign_mul_negOnePow hσ k, one_mul]
          simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm (f - r₂) ⟨x k, hx k⟩)
      have hr_diff : 0 ≤ σ * (-1) ^ (k : ℕ) * (r₂ ⟨x k, hx k⟩ - r₁ ⟨x k, hx k⟩) := by
        have : σ * (-1) ^ (k : ℕ) * (r₂ ⟨x k, hx k⟩ - r₁ ⟨x k, hx k⟩) =
            σ * (-1) ^ (k : ℕ) * (f ⟨x k, hx k⟩ - r₁ ⟨x k, hx k⟩) -
              σ * (-1) ^ (k : ℕ) * (f ⟨x k, hx k⟩ - r₂ ⟨x k, hx k⟩) := by ring
        linarith
      have hq₁_k_pos := hq₁_pos (x k) (hx k); have hq₂_k_pos := hq₂_pos (x k) (hx k)
      have hden_pos : 0 < q₁.eval (x k) * q₂.eval (x k) := mul_pos hq₁_k_pos hq₂_k_pos
      have hr_eq : r₂ ⟨x k, hx k⟩ - r₁ ⟨x k, hx k⟩ =
          Δ.eval (x k) / (q₁.eval (x k) * q₂.eval (x k)) := by
        rw [hr₂_eq ⟨x k, hx k⟩, hr₁_eq ⟨x k, hx k⟩]
        simp only [Δ, _root_.Polynomial.eval_add, _root_.Polynomial.eval_mul,
          _root_.Polynomial.eval_neg]
        field_simp [hq₁_k_pos.ne', hq₂_k_pos.ne']; ring
      rw [hr_eq, ← mul_div_assoc, div_eq_mul_inv] at hr_diff
      have hmul := mul_nonneg hr_diff hden_pos.le
      rwa [mul_assoc, inv_mul_cancel₀ hden_pos.ne', mul_one] at hmul
    have hΔ_zero : Δ = 0 := by
      by_contra hne
      have hd₁_le : d₁ ≤ n + m := rationalDefect_le_add a b n m r₁
      let M : ℕ := n + m + 1 - d₁
      have hM_eq : M + 1 = n + m + 2 - d₁ := by omega
      let e : Fin (M + 1) ≃o Fin (n + m + 2 - d₁) := Fin.castOrderIso hM_eq
      have hge := natDegree_ge_of_alternating_nonneg M Δ hne (fun j ↦ x (e j))
        (hx_mono.comp e.strictMono) σ hσ (fun j ↦ by simpa [e] using hΔ_nonneg (e j))
      have hle : Δ.natDegree ≤ n + m - d₁ := by
        have hdeg := _root_.Polynomial.mem_degreeLE.mp hΔ_deg
        rw [_root_.Polynomial.degree_eq_natDegree hne] at hdeg
        exact WithBot.coe_le_coe.mp hdeg
      omega
    ext t
    have hq₁_t_pos := hq₁_pos t.1 t.2; have hq₂_t_pos := hq₂_pos t.1 t.2
    have hΔ_t : q₁.eval t.1 * p₂.eval t.1 + p₁.eval t.1 * (-q₂.eval t.1) = 0 := by
      simpa [Δ] using congrArg (_root_.Polynomial.eval t.1) hΔ_zero
    rw [hr₁_eq t, hr₂_eq t]
    exact (div_eq_div_iff hq₁_t_pos.ne' hq₂_t_pos.ne').mpr (by linear_combination -hΔ_t)

/-- Subsingleton property of the set of best uniform rational approximants in
`PaperLib.Polynomial.RationalApproxSet a b n m` on `Set.Icc a b` (`a < b`). -/
theorem subsingleton_bestRationalApproximants {a b : ℝ} (hab : a < b) (n m : ℕ)
    (f : C(Set.Icc a b, ℝ)) :
    {r ∈ RationalApproxSet a b n m | ‖f - r‖ = bestRationalUniformError a b n m f}.Subsingleton :=
  fun _ hr₁ _ hr₂ ↦ eq_of_norm_sub_eq_bestRationalUniformError hab hr₁.1 hr₂.1 hr₁.2 hr₂.2

/-- Reduced representations of any two best uniform rational approximants in
`PaperLib.Polynomial.RationalApproxSet a b n m` on `Set.Icc a b` (`a < b`) agree up to a positive
scalar. -/
theorem exists_pos_eq_of_norm_sub_eq_bestRationalUniformError {a b : ℝ} (hab : a < b) {n m : ℕ}
    {f r₁ r₂ : C(Set.Icc a b, ℝ)} {p₁ q₁ p₂ q₂ : ℝ[X]}
    (hrep₁ : IsReducedRationalRep a b n m r₁ p₁ q₁)
    (hrep₂ : IsReducedRationalRep a b n m r₂ p₂ q₂)
    (h₁ : ‖f - r₁‖ = bestRationalUniformError a b n m f)
    (h₂ : ‖f - r₂‖ = bestRationalUniformError a b n m f) :
    ∃ c : ℝ, 0 < c ∧ p₂ = _root_.Polynomial.C c * p₁ ∧ q₂ = _root_.Polynomial.C c * q₁ := by
  have hr_eq : r₁ = r₂ := eq_of_norm_sub_eq_bestRationalUniformError hab
    hrep₁.mem_rationalApproxSet hrep₂.mem_rationalApproxSet h₁ h₂
  subst hr_eq
  exact exists_pos_eq_of_isReducedRationalRep hab hrep₁ hrep₂

/-! ### Polynomial Specialization and Defect Witnesses -/

/-- At denominator degree `m = 0`, `PaperLib.Polynomial.IsRationalEquioscillatingOn` on
`Set.Icc a b` (`a < b`) reduces to `Polynomial.IsEquioscillatingOn`, recovering Chebyshev's
polynomial alternation theorem from Achieser's rational equioscillation theorem. -/
theorem isRationalEquioscillatingOn_zero_right_iff {a b : ℝ} (hab : a < b) {n : ℕ}
    (f : C(Set.Icc a b, ℝ)) {p : ℝ[X]} (hp : p ∈ _root_.Polynomial.degreeLE ℝ n) :
    IsRationalEquioscillatingOn a b n 0 f (p.toContinuousMapOn (Set.Icc a b)) ↔
      IsEquioscillatingOn a b n f p := by
  have hr : p.toContinuousMapOn (Set.Icc a b) ∈ RationalApproxSet a b n 0 :=
    mem_rationalApproxSet_zero_right_iff.mpr ⟨p, hp, rfl⟩
  have hdef : rationalDefect a b n 0 (p.toContinuousMapOn (Set.Icc a b)) = 0 :=
    rationalDefect_m_zero hab hr
  let e : Fin (n + 2) ≃o Fin (n + 0 + 2 - rationalDefect a b n 0 (p.toContinuousMapOn
      (Set.Icc a b))) := Fin.castOrderIso (by rw [hdef]; rfl)
  rw [isRationalEquioscillatingOn_iff, isEquioscillatingOn_iff]
  constructor
  · rintro ⟨_, x, hx, σ, hx_mono, hσ, halt⟩
    refine ⟨hp, fun k ↦ x (e k), fun k ↦ hx (e k), σ, hx_mono.comp e.strictMono, hσ, fun k ↦ ?_⟩
    simpa [e] using halt (e k)
  · rintro ⟨_, x, hx, σ, hx_mono, hσ, halt⟩
    refine ⟨hr, fun k ↦ x (e.symm k), fun k ↦ hx (e.symm k), σ,
      hx_mono.comp e.symm.strictMono, hσ, fun k ↦ ?_⟩
    simpa [e] using halt (e.symm k)

private lemma norm_X_Icc :
    ‖_root_.Polynomial.X.toContinuousMapOn (Set.Icc (-1 : ℝ) 1)‖ = 1 := by
  refine le_antisymm ((ContinuousMap.norm_le _ zero_le_one).mpr fun t ↦ ?_) ?_
  · have ht : (_root_.Polynomial.X.toContinuousMapOn (Set.Icc (-1 : ℝ) 1)) t = t.1 := by simp
    rw [ht, Real.norm_eq_abs, abs_le]; exact t.2
  · have hle := ContinuousMap.norm_coe_le_norm
      (_root_.Polynomial.X.toContinuousMapOn (Set.Icc (-1 : ℝ) 1)) ⟨1, by norm_num⟩
    simpa [Real.norm_eq_abs] using hle

/-- Non-degenerate defect-`0` witness (`n = 0, m = 1`) on `Set.Icc (-1 : ℝ) 1`: for
`r₀(x) = (x + 2)⁻¹` and `f(x) = (x + 2)⁻¹ + T_2(x)`, `r₀` has Achieser defect `0`, rationally
equioscillates for `f` along the `3 = 0 + 1 + 2 - 0` nodes `-1 < 0 < 1` with error `1`, and is
the unique best `(0, 1)` rational approximant to `f` on `[-1, 1]`. -/
theorem isRationalEquioscillatingOn_inv_add_two_add_T_two :
    let r₀ : C(Set.Icc (-1 : ℝ) 1, ℝ) :=
      ⟨fun x ↦ (x.1 + 2)⁻¹, Continuous.inv₀ (by fun_prop) fun x ↦ by linarith [x.2.1]⟩
    let f : C(Set.Icc (-1 : ℝ) 1, ℝ) :=
      r₀ + (_root_.Polynomial.Chebyshev.T ℝ 2).toContinuousMapOn (Set.Icc (-1 : ℝ) 1)
    rationalDefect (-1) 1 0 1 r₀ = 0 ∧
      IsRationalEquioscillatingOn (-1) 1 0 1 f r₀ ∧
      bestRationalUniformError (-1) 1 0 1 f = 1 ∧
      (∀ r ∈ RationalApproxSet (-1) 1 0 1, ‖f - r‖ = 1 → r = r₀) := by
  intro r₀ f
  have hab : (-1 : ℝ) < 1 := by norm_num
  have hrep :
      IsReducedRationalRep (-1) 1 0 1 r₀ 1 (_root_.Polynomial.X + _root_.Polynomial.C 2) :=
    isReducedRationalRep_one_X_add_two.1
  have hdef : rationalDefect (-1) 1 0 1 r₀ = 0 := isReducedRationalRep_one_X_add_two.2.1
  have hsub :
      f - r₀ = (_root_.Polynomial.Chebyshev.T ℝ 2).toContinuousMapOn (Set.Icc (-1 : ℝ) 1) := by
    ext t; simp [f]
  have hnorm : ‖f - r₀‖ = 1 := by
    rw [hsub]
    refine le_antisymm ((ContinuousMap.norm_le _ zero_le_one).mpr fun t ↦ ?_) ?_
    · have ht_val :
          ((_root_.Polynomial.Chebyshev.T ℝ 2).toContinuousMapOn (Set.Icc (-1 : ℝ) 1)) t =
            2 * t.1 ^ 2 - 1 := by simp [_root_.Polynomial.Chebyshev.T_two]
      rw [ht_val, Real.norm_eq_abs, abs_le]
      rcases t.2 with ⟨ht1, ht2⟩; exact ⟨by nlinarith, by nlinarith⟩
    · have hle := ContinuousMap.norm_coe_le_norm
        ((_root_.Polynomial.Chebyshev.T ℝ 2).toContinuousMapOn (Set.Icc (-1 : ℝ) 1))
        ⟨1, by norm_num⟩
      have hval :
          ((_root_.Polynomial.Chebyshev.T ℝ 2).toContinuousMapOn (Set.Icc (-1 : ℝ) 1))
            ⟨1, by norm_num⟩ = 1 := by simp [_root_.Polynomial.Chebyshev.T_two]; norm_num
      rwa [hval, norm_one] at hle
  let e : Fin 3 ≃o Fin (0 + 1 + 2 - rationalDefect (-1) 1 0 1 r₀) :=
    Fin.castOrderIso (by rw [hdef])
  let x : Fin (0 + 1 + 2 - rationalDefect (-1) 1 0 1 r₀) → ℝ :=
    fun k ↦ ((e.symm k : ℕ) : ℝ) - 1
  have hx : ∀ k, x k ∈ Set.Icc (-1 : ℝ) 1 := fun k ↦ by
    have : (0 : ℝ) ≤ (e.symm k : ℕ) := Nat.cast_nonneg _
    have h2 : ((e.symm k : ℕ) : ℝ) ≤ 2 := by exact_mod_cast Nat.le_of_lt_succ (e.symm k).isLt
    exact ⟨by dsimp [x]; linarith, by dsimp [x]; linarith⟩
  have hx_mono : StrictMono x := fun i j hij ↦ by
    dsimp [x]
    have hij' : ((e.symm i : ℕ) : ℝ) < (e.symm j : ℕ) :=
      Nat.cast_lt.mpr (e.symm.strictMono hij)
    linarith
  have hequiosc : IsRationalEquioscillatingOn (-1) 1 0 1 f r₀ := by
    refine (isRationalEquioscillatingOn_iff (-1) 1 0 1 f r₀).mpr
      ⟨hrep.mem_rationalApproxSet, x, hx, 1, hx_mono, Or.inl rfl, fun k ↦ ?_⟩
    change (f - r₀) ⟨x k, hx k⟩ = _
    rw [hnorm, hsub, _root_.Polynomial.toContinuousMapOn_apply, _root_.Polynomial.Chebyshev.T_two]
    have hkv : (k : ℕ) = (e.symm k : ℕ) := by simp [e]
    rw [hkv]; dsimp [x]
    rcases (by have := (e.symm k).isLt; omega :
        (e.symm k : ℕ) = 0 ∨ (e.symm k : ℕ) = 1 ∨ (e.symm k : ℕ) = 2) with h | h | h <;>
      simp [h] <;> norm_num
  have hbest : bestRationalUniformError (-1) 1 0 1 f = 1 :=
    (bestRationalUniformError_eq_norm_of_isRationalEquioscillatingOn hab hequiosc).trans hnorm
  refine ⟨hdef, hequiosc, hbest, fun r hr hnr ↦ ?_⟩
  exact eq_of_norm_sub_eq_bestRationalUniformError hab hr hrep.mem_rationalApproxSet
    (hnr.trans hbest.symm) (hnorm.trans hbest.symm)

/-- Positive-defect uniqueness witness (`n = 0`, arbitrary `m : ℕ`, `d(0) = m`): on
`Set.Icc (-1 : ℝ) 1`, `0` is the unique best `(0, m)` rational approximant to `x ↦ x`, with error
`1`. -/
theorem unique_bestRationalApproximant_X_Icc (m : ℕ) :
    let f := _root_.Polynomial.X.toContinuousMapOn (Set.Icc (-1 : ℝ) 1)
    rationalDefect (-1) 1 0 m (0 : C(Set.Icc (-1 : ℝ) 1, ℝ)) = m ∧
      bestRationalUniformError (-1) 1 0 m f = 1 ∧
      (∀ r ∈ RationalApproxSet (-1) 1 0 m, ‖f - r‖ = 1 → r = 0) := by
  intro f
  have hab : (-1 : ℝ) < 1 := by norm_num
  have hdef : rationalDefect (-1) 1 0 m (0 : C(Set.Icc (-1 : ℝ) 1, ℝ)) = m :=
    rationalDefect_zero hab 0 m
  have hnorm : ‖f - (0 : C(Set.Icc (-1 : ℝ) 1, ℝ))‖ = 1 := by rw [sub_zero]; exact norm_X_Icc
  have hbest : bestRationalUniformError (-1) 1 0 m f = 1 :=
    (bestRationalUniformError_eq_norm_of_isRationalEquioscillatingOn hab
      (isRationalEquioscillatingOn_zero_X_Icc m)).trans hnorm
  refine ⟨hdef, hbest, fun r hr hnr ↦ ?_⟩
  exact eq_of_norm_sub_eq_bestRationalUniformError hab hr (zero_mem_rationalApproxSet (-1) 1 0 m)
    (hnr.trans hbest.symm) (hnorm.trans hbest.symm)

/-- Sharpness of Achieser's defect adjustment `- d`: for `f(x) = x` on `Set.Icc (-1 : ℝ) 1` and
its unique best `(0, 1)` approximant `0`, `f - 0` does not admit `3 = 0 + 1 + 2` alternating
extreme nodes on `Set.Icc (-1 : ℝ) 1`. -/
theorem not_exists_three_alternating_X_Icc :
    let f := _root_.Polynomial.X.toContinuousMapOn (Set.Icc (-1 : ℝ) 1)
    ¬ ∃ (x : Fin 3 → ℝ) (hx : ∀ k, x k ∈ Set.Icc (-1 : ℝ) 1) (σ : ℝ),
      StrictMono x ∧ (σ = 1 ∨ σ = -1) ∧
        ∀ k : Fin 3, (f - 0) ⟨x k, hx k⟩ = σ * (-1) ^ (k : ℕ) * ‖f - 0‖ := by
  intro f
  rintro ⟨x, hx, σ, hx_mono, hσ, halt⟩
  have hnorm : ‖f - 0‖ = 1 := by rw [sub_zero]; exact norm_X_Icc
  have h0 : x 0 = σ := by have ht := halt 0; rw [hnorm] at ht; simpa [f] using ht
  have h1 : x 1 = -σ := by have ht := halt 1; rw [hnorm] at ht; simpa [f] using ht
  have h2 : x 2 = σ := by have ht := halt 2; rw [hnorm] at ht; simpa [f] using ht
  have h01 : x 0 < x 1 := hx_mono (by decide : (0 : Fin 3) < 1)
  have h12 : x 1 < x 2 := hx_mono (by decide : (1 : Fin 3) < 2)
  rcases hσ with rfl | rfl <;> linarith

/-- Positive-defect witness with nonzero numerator (`n = 1, m = 1`, `d(1/2) = 1`): on
`Set.Icc (-1 : ℝ) 1`, the constant function `1/2` has reduced representation `(1, 2)`, Achieser
defect `1`, and rationally equioscillates for `x ↦ x^2` along `-1 < 0 < 1`, hence is uniquely
optimal in `RationalApproxSet (-1) 1 1 1` with uniform error `1/2`. -/
theorem isRationalEquioscillatingOn_half_X_sq_Icc :
    let f := (_root_.Polynomial.X ^ 2 : ℝ[X]).toContinuousMapOn (Set.Icc (-1 : ℝ) 1)
    let r := (_root_.Polynomial.C (2⁻¹ : ℝ)).toContinuousMapOn (Set.Icc (-1 : ℝ) 1)
    rationalDefect (-1) 1 1 1 r = 1 ∧
      IsRationalEquioscillatingOn (-1) 1 1 1 f r ∧
      bestRationalUniformError (-1) 1 1 1 f = 2⁻¹ ∧
      (∀ s ∈ RationalApproxSet (-1) 1 1 1, ‖f - s‖ = 2⁻¹ → s = r) := by
  intro f r
  have hab : (-1 : ℝ) < 1 := by norm_num
  have hrep : IsReducedRationalRep (-1) 1 1 1 r 1 (_root_.Polynomial.C 2) :=
    (isReducedRationalRep_iff (-1) 1 1 1 r 1 (_root_.Polynomial.C 2)).mpr
      ⟨_root_.Polynomial.mem_degreeLE.mpr (by simp), _root_.Polynomial.mem_degreeLE.mpr (by simp),
        isCoprime_one_left, fun _ _ ↦ by norm_num, fun x ↦ by
          simp only [r, _root_.Polynomial.toContinuousMapOn_apply, _root_.Polynomial.eval_C,
            _root_.Polynomial.eval_one]
          norm_num⟩
  have hdef : rationalDefect (-1) 1 1 1 r = 1 := by
    rw [rationalDefect_eq_of_isReducedRationalRep hab hrep]; simp
  have hnorm : ‖f - r‖ = 2⁻¹ := by
    refine le_antisymm ((ContinuousMap.norm_le _ (by norm_num)).mpr fun t ↦ ?_) ?_
    · have ht : (f - r) t = t.1 ^ 2 - 2⁻¹ := by simp [f, r]
      rw [ht, Real.norm_eq_abs, abs_le]
      have hsq0 : 0 ≤ t.1 ^ 2 := sq_nonneg t.1
      have hsq1 : t.1 ^ 2 ≤ 1 := by rcases t.2 with ⟨ht1, ht2⟩; nlinarith
      exact ⟨by linarith, by linarith⟩
    · have hle := ContinuousMap.norm_coe_le_norm (f - r) ⟨1, by norm_num⟩
      have hval : (f - r) ⟨1, by norm_num⟩ = 2⁻¹ := by simp [f, r]; norm_num
      rwa [hval, Real.norm_eq_abs, abs_of_nonneg (by norm_num)] at hle
  let e : Fin 3 ≃o Fin (1 + 1 + 2 - rationalDefect (-1) 1 1 1 r) :=
    Fin.castOrderIso (by rw [hdef])
  let x : Fin (1 + 1 + 2 - rationalDefect (-1) 1 1 1 r) → ℝ :=
    fun k ↦ ((e.symm k : ℕ) : ℝ) - 1
  have hx : ∀ k, x k ∈ Set.Icc (-1 : ℝ) 1 := fun k ↦ by
    have : (0 : ℝ) ≤ (e.symm k : ℕ) := Nat.cast_nonneg _
    have h2 : ((e.symm k : ℕ) : ℝ) ≤ 2 := by exact_mod_cast Nat.le_of_lt_succ (e.symm k).isLt
    exact ⟨by dsimp [x]; linarith, by dsimp [x]; linarith⟩
  have hx_mono : StrictMono x := fun i j hij ↦ by
    dsimp [x]
    have hij' : ((e.symm i : ℕ) : ℝ) < (e.symm j : ℕ) :=
      Nat.cast_lt.mpr (e.symm.strictMono hij)
    linarith
  have hequiosc : IsRationalEquioscillatingOn (-1) 1 1 1 f r := by
    refine (isRationalEquioscillatingOn_iff (-1) 1 1 1 f r).mpr
      ⟨hrep.mem_rationalApproxSet, x, hx, 1, hx_mono, Or.inl rfl, fun k ↦ ?_⟩
    change (f - r) ⟨x k, hx k⟩ = _
    rw [hnorm]
    have hkv : (k : ℕ) = (e.symm k : ℕ) := by simp [e]
    rw [hkv]
    simp only [f, r, ContinuousMap.sub_apply, _root_.Polynomial.toContinuousMapOn_apply, x]
    rcases (by have := (e.symm k).isLt; omega :
        (e.symm k : ℕ) = 0 ∨ (e.symm k : ℕ) = 1 ∨ (e.symm k : ℕ) = 2) with h | h | h <;>
      simp [h] <;> norm_num
  have hbest : bestRationalUniformError (-1) 1 1 1 f = 2⁻¹ :=
    (bestRationalUniformError_eq_norm_of_isRationalEquioscillatingOn hab hequiosc).trans hnorm
  refine ⟨hdef, hequiosc, hbest, fun s hs hns ↦ ?_⟩
  exact eq_of_norm_sub_eq_bestRationalUniformError hab hs hrep.mem_rationalApproxSet
    (hns.trans hbest.symm) (hnorm.trans hbest.symm)

end PaperLib.Polynomial
end
