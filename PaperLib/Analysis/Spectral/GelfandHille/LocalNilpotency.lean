module

public import PaperLib.Analysis.Spectral.GelfandHille.ResolventSeries

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.Normed.Group.Quotient
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

/-!
# Symmetric-Power, Aupetit--Drissi Local, and Classical Gelfand--Hille Theorems

Building on `PaperLib.Analysis.Spectral.GelfandHille.ResolventSeries`, this module proves the
symmetric power-sum local Gelfand--Hille theorem (with its odd/even exponent dichotomy), the
Aupetit--Drissi local Gelfand--Hille theorem, and the classical global Gelfand--Hille theorem on
complex Banach spaces:

1. **Nilpotent step-down and binomial growth bounds**: parity-sensitive binomial cancellation and
   nilpotent exponent reduction under polynomial symmetric-power or positive-power bounds.
2. **Symmetric-power subspace and local Gelfand--Hille theorem**: finite-dimensionality
   ($\dim_{\mathbb{C}} \mathfrak{N}_A(x) \le N + 2$), identity with the cyclic subspace of
   $\frac{1}{2}(A + A^{-1})$, and sharp local nilpotency $(A - 1)^{N+1} x = 0$ for odd $N$ and
   $(A - 1)^{N+2} x = 0$ for general $N$.
3. **Aupetit--Drissi and classical Gelfand--Hille theorems**:
   `PaperLib.ContinuousLinearMap.sub_one_pow_eq_zero_of_pow_and_inverse_pow_isBigO` and
   `PaperLib.ContinuousLinearMap.sub_one_pow_eq_zero_iff_opNorm_pow_and_inverse_pow_isBigO`.

## Main definitions

- `PaperLib.ContinuousLinearMap.symmPowerSubspace`.

## Main results

- `PaperLib.ContinuousLinearMap.sub_one_pow_eq_zero_of_symm_pow_isBigO_of_pow_eq_zero_even`,
  `PaperLib.ContinuousLinearMap.sub_one_pow_eq_zero_of_symm_pow_isBigO_of_pow_eq_zero_odd`,
  `PaperLib.ContinuousLinearMap.pow_and_inverse_pow_isBigO_of_sub_one_pow_eq_zero`,
  `PaperLib.ContinuousLinearMap.symm_pow_isBigO_of_pow_and_inverse_pow_isBigO`,
  `PaperLib.ContinuousLinearMap.sub_one_pow_eq_zero_of_pow_isBigO_of_pow_add_two_eq_zero`.
- `PaperLib.ContinuousLinearMap.finrank_symmPowerSubspace_le`,
  `PaperLib.ContinuousLinearMap.cyclicSubspace_half_add_inverse_eq_symmPowerSubspace`,
  `PaperLib.ContinuousLinearMap.sub_one_pow_two_mul_finrank_symmPowerSubspace_eq_zero`.
- `PaperLib.ContinuousLinearMap.sub_one_pow_eq_zero_of_symm_pow_isBigO_odd`,
  `PaperLib.ContinuousLinearMap.sub_one_pow_add_two_eq_zero_of_symm_pow_isBigO`,
  `PaperLib.ContinuousLinearMap.sub_one_pow_eq_zero_of_symm_pow_isBigO`,
  `PaperLib.ContinuousLinearMap.symm_pow_isBigO_iff_pow_and_inverse_pow_isBigO_of_odd`,
  `PaperLib.ContinuousLinearMap.pow_and_inverse_pow_isBigO_succ_of_symm_pow_isBigO`.
- `PaperLib.ContinuousLinearMap.sub_one_pow_eq_zero_of_pow_and_inverse_pow_isBigO`,
  `PaperLib.ContinuousLinearMap.sub_one_pow_eq_zero_iff_opNorm_pow_and_inverse_pow_isBigO`.

## References

- E. Hille and R. S. Phillips, *Functional Analysis and Semi-groups*, Amer. Math. Soc. Colloq.
  Publ. 31, 1957 (rev. ed. 1996). DOI: `10.1090/coll/031`.
- H. G. Dales, *Banach Algebras and Automatic Continuity*, Oxford Univ. Press, 2001.
  DOI: `10.1093/oso/9780198500131.001.0001`.
- G. R. Allan and T. J. Ransford, *Power-dominated elements in a Banach algebra*,
  Studia Math. 94 (1989), 63–79. DOI: `10.4064/sm-94-1-63-79`.
- J. Zemánek, *On the Gelfand-Hille theorems*, Banach Center Publ. 30 (1994), 369–385.
-/

public section

open Filter Topology
open scoped Asymptotics

namespace PaperLib.ContinuousLinearMap

open _root_.ContinuousLinearMap

section BinomialAsymptoticHelpers

private theorem choose_le_pow (k m : ℕ) : (Nat.choose k m : ℝ) ≤ (k : ℝ) ^ m := by
  have hdesc : ∀ s : ℕ, Nat.descFactorial k s ≤ k ^ s := fun s ↦ by
    induction s with
    | zero => simp
    | succ s ih => rw [Nat.descFactorial_succ, pow_succ']; exact Nat.mul_le_mul (Nat.sub_le k s) ih
  have hnat : Nat.choose k m ≤ k ^ m :=
    (Nat.le_mul_of_pos_left _ (Nat.factorial_pos m)).trans
      ((Nat.descFactorial_eq_factorial_mul_choose k m).symm.le.trans (hdesc m))
  exact_mod_cast hnat

private theorem pow_half_le_choose_mul_factorial (m : ℕ) {k : ℕ} (hk : 2 * m ≤ k) :
    ((k : ℝ) / 2) ^ m ≤ (Nat.choose k m : ℝ) * (m.factorial : ℝ) := by
  have hdesc : (Nat.choose k m : ℝ) * (m.factorial : ℝ) = (Nat.descFactorial k m : ℝ) := by
    exact_mod_cast (mul_comm (Nat.choose k m) m.factorial).trans
      (Nat.descFactorial_eq_factorial_mul_choose k m).symm
  rw [hdesc]
  have hprod : ∀ s ≤ m, ((k : ℝ) / 2) ^ s ≤ (Nat.descFactorial k s : ℝ) := fun s hs ↦ by
    induction s with
    | zero => simp
    | succ s ih =>
      rw [Nat.descFactorial_succ, Nat.cast_mul, pow_succ']
      have hfac : (k : ℝ) / 2 ≤ ((k - s : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega : s ≤ k)]
        have : 2 * (s : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 2 * s ≤ k)
        linarith
      exact mul_le_mul hfac (ih (by omega)) (by positivity) (by positivity)
  exact hprod m le_rfl

private theorem norm_choose_sub_choose_odd_le {m : ℕ} (hm : Odd m) {k : ℕ} (hk : 1 ≤ k) :
    ‖(Nat.choose k m : ℂ) + (-1 : ℂ) ^ m * (Nat.choose (k + m - 1) m : ℂ)‖ ≤
      ((2 * m : ℝ) ^ m) * (k : ℝ) ^ (m - 1) := by
  have hm1 : 1 ≤ m := Odd.pos hm
  rw [Odd.neg_one_pow hm, neg_one_mul, ← sub_eq_add_neg]
  have hle_choose : Nat.choose k m ≤ Nat.choose (k + m - 1) m := Nat.choose_le_choose m (by omega)
  have hnorm : ‖(Nat.choose k m : ℂ) - (Nat.choose (k + m - 1) m : ℂ)‖ =
      (Nat.choose (k + m - 1) m : ℝ) - (Nat.choose k m : ℝ) := by
    rw [← norm_neg, neg_sub]
    have hcast : ((Nat.choose (k + m - 1) m : ℂ) - (Nat.choose k m : ℂ)) =
        (((Nat.choose (k + m - 1) m - Nat.choose k m : ℕ) : ℝ) : ℂ) := by
      rw [Nat.cast_sub hle_choose]; push_cast; rfl
    rw [hcast, Complex.norm_real, Real.norm_of_nonneg (Nat.cast_nonneg _),
      Nat.cast_sub hle_choose]
  have htele : ∀ r : ℕ, Nat.choose (k + r) m - Nat.choose k m =
      ∑ t ∈ Finset.range r, Nat.choose (k + t) (m - 1) := fun r ↦ by
    induction r with
    | zero => simp
    | succ r ih =>
      have hpascal : Nat.choose (k + (r + 1)) m =
          Nat.choose (k + r) m + Nat.choose (k + r) (m - 1) := by
        obtain ⟨s, rfl⟩ : ∃ s, m = s + 1 := ⟨m - 1, by omega⟩
        rw [show k + (r + 1) = (k + r) + 1 by omega]
        simpa [add_comm] using Nat.choose_succ_succ (k + r) s
      have hge : Nat.choose k m ≤ Nat.choose (k + r) m := Nat.choose_le_choose m (by omega)
      rw [hpascal, Finset.sum_range_succ, ← ih]; omega
  have hdiff_nat : (Nat.choose (k + m - 1) m : ℝ) - (Nat.choose k m : ℝ) =
      ∑ t ∈ Finset.range (m - 1), (Nat.choose (k + t) (m - 1) : ℝ) := by
    rw [← Nat.cast_sub hle_choose, show k + m - 1 = k + (m - 1) by omega, htele (m - 1),
      Nat.cast_sum]
  rw [hnorm, hdiff_nat]
  have hkm_nat : k + m ≤ (m + 1) * k := by nlinarith
  calc
    ∑ t ∈ Finset.range (m - 1), (Nat.choose (k + t) (m - 1) : ℝ)
      ≤ ∑ _ ∈ Finset.range (m - 1), ((k + m : ℕ) : ℝ) ^ (m - 1) :=
        Finset.sum_le_sum fun t ht ↦ (choose_le_pow (k + t) (m - 1)).trans (pow_le_pow_left₀
          (Nat.cast_nonneg _)
          (by have := Finset.mem_range.mp ht; exact_mod_cast (by omega : k + t ≤ k + m)) _)
    _ = ((m - 1 : ℕ) : ℝ) * ((k + m : ℕ) : ℝ) ^ (m - 1) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ ((m : ℝ) * ((m + 1 : ℕ) : ℝ) ^ (m - 1)) * (k : ℝ) ^ (m - 1) := by
        have hkm : ((k + m : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) * (k : ℝ) := by exact_mod_cast hkm_nat
        have hm_le : ((m - 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.sub_le m 1
        exact (mul_le_mul hm_le
          (pow_le_pow_left₀ (Nat.cast_nonneg _) hkm _) (by positivity) (by positivity)).trans_eq
          (by rw [mul_pow]; ring)
    _ ≤ ((2 * m : ℝ) ^ m) * (k : ℝ) ^ (m - 1) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        obtain ⟨s, rfl⟩ : ∃ s, m = s + 1 := ⟨m - 1, by omega⟩
        simp only [Nat.add_sub_cancel]
        have h1 : ((s + 1 : ℕ) : ℝ) ≤ 2 * ((s + 1 : ℕ) : ℝ) := by push_cast; linarith
        have h2 : ((s + 1 + 1 : ℕ) : ℝ) ≤ 2 * ((s + 1 : ℕ) : ℝ) := by push_cast; linarith
        exact (mul_le_mul h1 (pow_le_pow_left₀ (Nat.cast_nonneg _) h2 s) (by positivity)
          (by positivity)).trans_eq (pow_succ' _ _).symm

private theorem norm_symm_choose_le (m : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    ‖(Nat.choose k m : ℂ) + (-1 : ℂ) ^ m * (Nat.choose (k + m - 1) m : ℂ)‖ ≤
      2 * ((m + 1 : ℝ) ^ m) * (k : ℝ) ^ m := by
  have h1 : ‖(Nat.choose k m : ℂ)‖ ≤ (k : ℝ) ^ m := by
    rw [Complex.norm_natCast]; exact choose_le_pow k m
  have hkm_nat : k + m - 1 ≤ (m + 1) * k := by
    have hle : k + m ≤ (m + 1) * k := by nlinarith
    omega
  have h2 : ‖(-1 : ℂ) ^ m * (Nat.choose (k + m - 1) m : ℂ)‖ ≤ ((m + 1 : ℝ) ^ m) * (k : ℝ) ^ m := by
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Complex.norm_natCast]
    have hkm : ((k + m - 1 : ℕ) : ℝ) ≤ (m + 1 : ℝ) * (k : ℝ) := by
      simpa using (by exact_mod_cast hkm_nat : ((k + m - 1 : ℕ) : ℝ) ≤ (((m + 1) * k : ℕ) : ℝ))
    exact ((choose_le_pow _ _).trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hkm m)).trans_eq
      (mul_pow _ _ _)
  have h4 : (k : ℝ) ^ m ≤ ((m + 1 : ℝ) ^ m) * (k : ℝ) ^ m := by
    simpa using mul_le_mul_of_nonneg_right (one_le_pow₀ (by linarith : (1 : ℝ) ≤ m + 1))
      (pow_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤ k) m)
  exact (norm_add_le _ _).trans ((add_le_add (h1.trans h4) h2).trans_eq (by ring))

private theorem not_pow_isBigO_pow_of_lt {p q : ℕ} (hqp : q < p) :
    ¬ ((fun k : ℕ ↦ (k : ℝ) ^ p) =O[atTop] (fun k : ℕ ↦ (k : ℝ) ^ q)) := by
  intro hO
  obtain ⟨c, hc⟩ := Asymptotics.isBigO_iff.mp hO
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp hc
  let k₀ : ℕ := max K (Nat.ceil (max c 0) + 2)
  have hineq := hK k₀ (le_max_left _ _)
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at hineq
  have hk₀_gt : max c 0 + 1 ≤ (k₀ : ℝ) := by
    have hcast : ((Nat.ceil (max c 0) + 2 : ℕ) : ℝ) ≤ (k₀ : ℝ) := by
      exact_mod_cast (le_max_right K (Nat.ceil (max c 0) + 2))
    push_cast at hcast; linarith [Nat.le_ceil (max c 0)]
  have hc0 : (0 : ℝ) ≤ max c 0 := le_max_right c 0
  have hpow_le : (k₀ : ℝ) * (k₀ : ℝ) ^ q ≤ (k₀ : ℝ) ^ p :=
    (pow_succ' (k₀ : ℝ) q).symm.le.trans (pow_le_pow_right₀ (by linarith) hqp)
  have hkle : (k₀ : ℝ) ≤ c :=
    le_of_mul_le_mul_right (hpow_le.trans hineq) (pow_pos (by linarith) q)
  linarith [le_max_left c 0]

private theorem pow_isBigO_of_dominant_term {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (v w : ℕ → E) (c : ℕ → ℂ) (u : E) (hu : u ≠ 0) (r : ℕ) (C : ℝ)
    (hdecomp : ∀ k : ℕ, 1 ≤ k → v k = c k • u + w k)
    (hc : ∀ k : ℕ, 1 ≤ k → (Nat.choose k r : ℝ) ≤ ‖c k‖)
    (hw0 : r = 0 → ∀ k : ℕ, 1 ≤ k → w k = 0)
    (hw : 1 ≤ r → ∀ k : ℕ, 1 ≤ k → ‖w k‖ ≤ C * (k : ℝ) ^ (r - 1)) :
    (fun k : ℕ ↦ (k : ℝ) ^ r) =O[atTop] (fun k : ℕ ↦ ‖v k‖) := by
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  by_cases hr0 : r = 0
  · subst hr0; rw [Asymptotics.isBigO_iff]
    refine ⟨‖u‖⁻¹, Filter.eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩⟩
    have hvk : v k = c k • u := by rw [hdecomp k hk, hw0 rfl k hk, add_zero]
    have hlb : ‖u‖ ≤ ‖v k‖ := by
      rw [hvk, norm_smul]
      exact (one_mul ‖u‖).symm.le.trans
        (mul_le_mul_of_nonneg_right (by simpa using hc k hk) hu_pos.le)
    rw [pow_zero, Real.norm_of_nonneg zero_le_one, Real.norm_of_nonneg (norm_nonneg _)]
    exact (inv_mul_cancel₀ hu_pos.ne').symm.le.trans
      (mul_le_mul_of_nonneg_left hlb (inv_nonneg.mpr hu_pos.le))
  · have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
    let α : ℝ := ‖u‖ / ((2 : ℝ) ^ r * (r.factorial : ℝ))
    have hαpos : 0 < α := div_pos hu_pos (by positivity)
    have hα2 : 0 < α / 2 := half_pos hαpos
    rw [Asymptotics.isBigO_iff]
    refine ⟨(α / 2)⁻¹, Filter.eventually_atTop.mpr ⟨max (2 * r) (Nat.ceil (2 * C / α) + 1),
      fun k hk ↦ ?_⟩⟩
    have hk2r : 2 * r ≤ k := (le_max_left _ _).trans hk
    have hk1 : 1 ≤ k := by omega
    have hk_gt : 2 * C / α < (k : ℝ) := by
      have h3 : ((Nat.ceil (2 * C / α) + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by
        exact_mod_cast ((le_max_right _ _).trans hk)
      push_cast at h3; linarith [Nat.le_ceil (2 * C / α)]
    have htop_lb : α * (k : ℝ) ^ r ≤ ‖c k • u‖ := by
      rw [norm_smul]
      have hch := pow_half_le_choose_mul_factorial r hk2r
      rw [div_pow] at hch
      have hfac_pos : (0 : ℝ) < (r.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos r)
      have hch' : (k : ℝ) ^ r / ((2 : ℝ) ^ r * (r.factorial : ℝ)) ≤ ‖c k‖ :=
        ((div_mul_eq_div_div _ _ _).trans_le ((div_le_iff₀ hfac_pos).mpr hch)).trans (hc k hk1)
      exact (by dsimp [α]; ring : α * (k : ℝ) ^ r =
        (k : ℝ) ^ r / ((2 : ℝ) ^ r * (r.factorial : ℝ)) * ‖u‖).le.trans
        (mul_le_mul_of_nonneg_right hch' hu_pos.le)
    have hw_half : ‖w k‖ ≤ (α / 2) * (k : ℝ) ^ r := by
      have hsplit : (k : ℝ) ^ r = (k : ℝ) * (k : ℝ) ^ (r - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hr1, pow_succ']
      have h1 : C ≤ (α / 2) * (k : ℝ) := by linarith [(div_lt_iff₀ hαpos).mp hk_gt]
      exact (hw hr1 k hk1).trans ((mul_le_mul_of_nonneg_right h1 (by positivity)).trans_eq
        (by rw [hsplit]; ring))
    have htri : ‖c k • u‖ - ‖w k‖ ≤ ‖v k‖ := by
      rw [hdecomp k hk1]; simpa using norm_sub_norm_le (c k • u) (-w k)
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (norm_nonneg _),
      ← inv_mul_cancel_left₀ hα2.ne' ((k : ℝ) ^ r)]
    exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hα2.le)

end BinomialAsymptoticHelpers

section NilpotentPerturbationBound

private theorem sub_one_pow_eq_zero_of_even_gt {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] (A : X →L[ℂ] X) (hA : IsUnit A) {y : X} {d N : ℕ}
    (hd_even : Even d) (hNd : N < d) (hnil : ((A - 1) ^ (d + 1)) y = 0)
    (hO : (fun k : ℕ ↦ ‖(A ^ k + Ring.inverse A ^ k) y‖) =O[atTop]
      (fun k : ℕ ↦ (k : ℝ) ^ N)) :
    ((A - 1) ^ d) y = 0 := by
  by_contra hy_ne
  let v : ℕ → X := fun k ↦ (A ^ k + Ring.inverse A ^ k) y
  let c : ℕ → ℂ := fun k ↦ (Nat.choose k d : ℂ) + (-1 : ℂ) ^ d * (Nat.choose (k + d - 1) d : ℂ)
  let w : ℕ → X := fun k ↦ ∑ j : Fin d,
    ((Nat.choose k j.1 : ℂ) + (-1 : ℂ) ^ j.1 * (Nat.choose (k + j.1 - 1) j.1 : ℂ)) •
      ((A - 1) ^ j.1) y
  let C : ℝ := ∑ j : Fin d, 2 * ((j.1 + 1 : ℝ) ^ j.1) * ‖((A - 1) ^ j.1) y‖
  have hpow : (fun k : ℕ ↦ (k : ℝ) ^ d) =O[atTop] (fun k : ℕ ↦ ‖v k‖) := by
    refine pow_isBigO_of_dominant_term v w c (((A - 1) ^ d) y) hy_ne d C ?_ ?_
      (fun hd0 ↦ by omega) ?_
    · intro k hk; dsimp [v, w, c]
      rw [add_apply, pow_apply_eq_sum_sub_one_pow A y d hnil k,
        inverse_pow_apply_eq_sum_sub_one_pow A hA y d hnil hk, ← Finset.sum_add_distrib,
        Finset.sum_range_succ, add_comm, ← Fin.sum_univ_eq_sum_range]
      congr 1; · rw [← add_smul]
      · exact Finset.sum_congr rfl fun j _ ↦ (add_smul _ _ _).symm
    · intro k _; dsimp [c]; rw [Even.neg_one_pow hd_even, one_mul]
      have hcast : ((Nat.choose k d : ℂ) + (Nat.choose (k + d - 1) d : ℂ)) =
          ((Nat.choose k d + Nat.choose (k + d - 1) d : ℕ) : ℂ) := by push_cast; rfl
      rw [hcast, Complex.norm_natCast, Nat.cast_add]
      linarith [(Nat.cast_nonneg (Nat.choose (k + d - 1) d) :
        (0 : ℝ) ≤ (Nat.choose (k + d - 1) d : ℝ))]
    · intro _ k hk
      have hk_real : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      calc
        ‖w k‖ ≤ ∑ j : Fin d,
            (2 * (j.1 + 1 : ℝ) ^ j.1 * ‖((A - 1) ^ j.1) y‖) * (k : ℝ) ^ (d - 1) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
          rw [norm_smul]
          have hjd : j.1 ≤ d - 1 := by have := j.2; omega
          exact (mul_le_mul_of_nonneg_right ((norm_symm_choose_le j.1 hk).trans
            (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hk_real hjd) (by positivity)))
            (norm_nonneg _)).trans_eq (by ring)
        _ = C * (k : ℝ) ^ (d - 1) := by rw [← Finset.sum_mul]
  exact not_pow_isBigO_pow_of_lt hNd (hpow.trans hO)

/-- General step-down bound: if `IsUnit A`, $(A - 1)^m x = 0$ for some $m \in \mathbb{N}$, and
$\|(A^k + A^{-k}) x\| = O(k^N)$, then $(A - 1)^{N+2} x = 0$. -/
theorem sub_one_pow_eq_zero_of_symm_pow_isBigO_of_pow_eq_zero_even
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (A : X →L[ℂ] X) (hA : IsUnit A) {x : X} {N : ℕ}
    (hfin : ∃ m : ℕ, ((A - 1) ^ m) x = 0)
    (hO : (fun k : ℕ ↦ ‖(A ^ k + Ring.inverse A ^ k) x‖) =O[atTop]
      (fun k : ℕ ↦ (k : ℝ) ^ N)) :
    ((A - 1) ^ (N + 2)) x = 0 := by
  obtain ⟨m, hm⟩ := hfin
  have hstep : ∀ d : ℕ, N + 2 ≤ d → ((A - 1) ^ (d + 1)) x = 0 → ((A - 1) ^ d) x = 0 := by
    intro d hd hnil
    rcases Nat.even_or_odd d with hd_even | hd_odd
    · exact sub_one_pow_eq_zero_of_even_gt A hA hd_even (by omega) hnil hO
    · have hd1 : 1 ≤ d := Odd.pos hd_odd
      have heven : Even (d - 1) := by obtain ⟨s, rfl⟩ := hd_odd; exact ⟨s, by omega⟩
      have hcomm_inv : Commute (Ring.inverse A) A := by
        rw [Commute, SemiconjBy, Ring.inverse_mul_cancel A hA, Ring.mul_inverse_cancel A hA]
      have hOy : (fun k : ℕ ↦ ‖(A ^ k + Ring.inverse A ^ k) ((A - 1) x)‖) =O[atTop]
          (fun k : ℕ ↦ (k : ℝ) ^ N) := by
        refine (Asymptotics.isBigO_iff.mpr
          ⟨‖A - 1‖, Filter.eventually_atTop.mpr ⟨0, fun k _ ↦ ?_⟩⟩).trans hO
        rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (norm_nonneg _)]
        have hc1 : Commute (A ^ k) (A - 1) :=
          ((Commute.refl A).sub_right (Commute.one_right A)).pow_left k
        have hc2 : Commute (Ring.inverse A ^ k) (A - 1) :=
          (hcomm_inv.sub_right (Commute.one_right _)).pow_left k
        change ‖((A ^ k + Ring.inverse A ^ k) * (A - 1)) x‖ ≤ _
        rw [_root_.ContinuousLinearMap.ext_iff.mp (hc1.add_left hc2).eq x]
        exact le_opNorm (A - 1) _
      have hnily : ((A - 1) ^ (d - 1 + 1)) ((A - 1) x) = 0 := by
        rw [show d - 1 + 1 = d by omega]; change ((A - 1) ^ d * (A - 1)) x = 0
        rw [← pow_succ, hnil]
      have hres := sub_one_pow_eq_zero_of_even_gt A hA heven (by omega : N < d - 1) hnily hOy
      have hd_eq : ((A - 1) ^ (d - 1)) ((A - 1) x) = ((A - 1) ^ d) x := by
        change ((A - 1) ^ (d - 1) * (A - 1)) x = _; rw [← pow_succ]; congr 2; omega
      rwa [hd_eq] at hres
  by_cases hmle : m ≤ N + 2
  · obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hmle
    have hmul : ((A - 1) ^ (m + t)) x = ((A - 1) ^ t) (((A - 1) ^ m) x) := by
      rw [add_comm, pow_add]; rfl
    rw [ht, hmul, hm, map_zero]
  · obtain ⟨t, ht⟩ : ∃ t : ℕ, m = N + 2 + t := ⟨m - (N + 2), by omega⟩
    clear hmle; subst ht; induction t with
    | zero => simpa using hm
    | succ t ih => exact ih (hstep (N + 2 + t) (by omega) (by simpa [Nat.add_assoc] using hm))

/-- Sharp step-down bound for odd $N$: if `IsUnit A`, $(A - 1)^m x = 0$ for some $m \in \mathbb{N}$,
and $\|(A^k + A^{-k}) x\| = O(k^N)$ with `Odd N`, then $(A - 1)^{N+1} x = 0$. -/
theorem sub_one_pow_eq_zero_of_symm_pow_isBigO_of_pow_eq_zero_odd
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (A : X →L[ℂ] X) (hA : IsUnit A) {x : X} {N : ℕ} (hN : Odd N)
    (hfin : ∃ m : ℕ, ((A - 1) ^ m) x = 0)
    (hO : (fun k : ℕ ↦ ‖(A ^ k + Ring.inverse A ^ k) x‖) =O[atTop]
      (fun k : ℕ ↦ (k : ℝ) ^ N)) :
    ((A - 1) ^ (N + 1)) x = 0 :=
  sub_one_pow_eq_zero_of_even_gt A hA (Odd.add_one hN) (Nat.lt_succ_self N)
    (sub_one_pow_eq_zero_of_symm_pow_isBigO_of_pow_eq_zero_even A hA hfin hO) hO

/-- If `IsUnit A` and $(A - 1)^{r+1} x = 0$, then $\|A^k x\| = O(k^r)$ and
$\|A^{-k} x\| = O(k^r)$. -/
theorem pow_and_inverse_pow_isBigO_of_sub_one_pow_eq_zero {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] {A : X →L[ℂ] X} (hA : IsUnit A) {x : X} {r : ℕ}
    (hnil : ((A - 1) ^ (r + 1)) x = 0) :
    ((fun k : ℕ ↦ ‖(A ^ k) x‖) =O[atTop] (fun k : ℕ ↦ (k : ℝ) ^ r)) ∧
      ((fun k : ℕ ↦ ‖(Ring.inverse A ^ k) x‖) =O[atTop] (fun k : ℕ ↦ (k : ℝ) ^ r)) := by
  let C₁ : ℝ := (∑ j ∈ Finset.range (r + 1), ‖((A - 1) ^ j) x‖) + 1
  let C₂ : ℝ := (∑ j ∈ Finset.range (r + 1), ((r + 1 : ℕ) : ℝ) ^ r * ‖((A - 1) ^ j) x‖) + 1
  constructor
  · rw [isBigO_pow_atTop_iff_forall_one_le (fun _ ↦ norm_nonneg _) r]
    refine ⟨C₁, by positivity, fun k hk ↦ ?_⟩
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    rw [pow_apply_eq_sum_sub_one_pow A x r hnil k]
    calc
      ‖∑ j ∈ Finset.range (r + 1), (Nat.choose k j : ℂ) • ((A - 1) ^ j) x‖
        ≤ ∑ j ∈ Finset.range (r + 1), ‖((A - 1) ^ j) x‖ * (k : ℝ) ^ r :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj ↦ by
            rw [norm_smul, Complex.norm_natCast, mul_comm]
            exact mul_le_mul_of_nonneg_left ((choose_le_pow k j).trans
              (pow_le_pow_right₀ hk1 (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))))
              (norm_nonneg _))
      _ ≤ C₁ * (k : ℝ) ^ r := by
          rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right (by dsimp [C₁]; linarith)
            (by positivity)
  · rw [isBigO_pow_atTop_iff_forall_one_le (fun _ ↦ norm_nonneg _) r]
    refine ⟨C₂, by positivity, fun k hk ↦ ?_⟩
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    rw [inverse_pow_apply_eq_sum_sub_one_pow A hA x r hnil hk]
    calc
      ‖∑ j ∈ Finset.range (r + 1),
          ((-1 : ℂ) ^ j * (Nat.choose (k + j - 1) j : ℂ)) • ((A - 1) ^ j) x‖
        ≤ ∑ j ∈ Finset.range (r + 1),
            (((r + 1 : ℕ) : ℝ) ^ r * ‖((A - 1) ^ j) x‖) * (k : ℝ) ^ r := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
          have hjr : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have hkj : ((k + j - 1 : ℕ) : ℝ) ≤ ((r + 1 : ℕ) : ℝ) * (k : ℝ) := by
            have hle1 : k + j ≤ (r + 1) * k := by nlinarith
            exact_mod_cast (by omega : k + j - 1 ≤ (r + 1) * k)
          have hch : (Nat.choose (k + j - 1) j : ℝ) ≤ ((r + 1 : ℕ) : ℝ) ^ r * (k : ℝ) ^ r :=
            ((choose_le_pow _ j).trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hkj j)).trans
              ((pow_le_pow_right₀ (by push_cast; nlinarith) hjr).trans_eq (mul_pow _ _ _))
          rw [norm_smul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
            Complex.norm_natCast]
          exact (mul_le_mul_of_nonneg_right hch (norm_nonneg _)).trans_eq (by ring)
      _ ≤ C₂ * (k : ℝ) ^ r := by
          rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right (by dsimp [C₂]; linarith)
            (by positivity)

/-- If $\|A^k x\| = O(k^N)$ and $\|A^{-k} x\| = O(k^N)$, then $\|(A^k + A^{-k}) x\| = O(k^N)$. -/
theorem symm_pow_isBigO_of_pow_and_inverse_pow_isBigO {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] {A : X →L[ℂ] X} {x : X} {N : ℕ}
    (hpos : (fun k : ℕ ↦ ‖(A ^ k) x‖) =O[atTop] (fun k : ℕ ↦ (k : ℝ) ^ N))
    (hneg : (fun k : ℕ ↦ ‖(Ring.inverse A ^ k) x‖) =O[atTop] (fun k : ℕ ↦ (k : ℝ) ^ N)) :
    (fun k : ℕ ↦ ‖(A ^ k + Ring.inverse A ^ k) x‖) =O[atTop] (fun k : ℕ ↦ (k : ℝ) ^ N) := by
  rw [isBigO_pow_atTop_iff_forall_one_le (fun _ ↦ norm_nonneg _) N] at hpos hneg ⊢
  obtain ⟨M₁, hM₁_pos, hM₁⟩ := hpos; obtain ⟨M₂, hM₂_pos, hM₂⟩ := hneg
  refine ⟨M₁ + M₂, by positivity, fun k hk ↦ ?_⟩
  rw [add_apply]
  exact (norm_add_le _ _).trans ((add_le_add (hM₁ k hk) (hM₂ k hk)).trans_eq (by ring))

/-- Single-power step-down: if $(A - 1)^{N+2} x = 0$ and $\|A^k x\| = O(k^N)$, then
$(A - 1)^{N+1} x = 0$. -/
theorem sub_one_pow_eq_zero_of_pow_isBigO_of_pow_add_two_eq_zero {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] {A : X →L[ℂ] X} {x : X} {N : ℕ}
    (hnil : ((A - 1) ^ (N + 2)) x = 0)
    (hpos : (fun k : ℕ ↦ ‖(A ^ k) x‖) =O[atTop] (fun k : ℕ ↦ (k : ℝ) ^ N)) :
    ((A - 1) ^ (N + 1)) x = 0 := by
  by_contra hu_ne
  let w : ℕ → X := fun k ↦ ∑ j ∈ Finset.range (N + 1), (Nat.choose k j : ℂ) • ((A - 1) ^ j) x
  let C : ℝ := ∑ j ∈ Finset.range (N + 1), ‖((A - 1) ^ j) x‖
  have hpow : (fun k : ℕ ↦ (k : ℝ) ^ (N + 1)) =O[atTop] (fun k : ℕ ↦ ‖(A ^ k) x‖) := by
    refine pow_isBigO_of_dominant_term (fun k ↦ (A ^ k) x) w
      (fun k ↦ (Nat.choose k (N + 1) : ℂ)) (((A - 1) ^ (N + 1)) x) hu_ne (N + 1) C ?_
      (fun _ _ ↦ by simp) (fun h0 ↦ by omega) ?_
    · intro k _; rw [pow_apply_eq_sum_sub_one_pow A x (N + 1) hnil k, Finset.sum_range_succ,
        add_comm]
    · intro _ k hk
      have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
      simp only [Nat.add_sub_cancel]
      calc
        ‖w k‖ ≤ ∑ j ∈ Finset.range (N + 1), ‖((A - 1) ^ j) x‖ * (k : ℝ) ^ N :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj ↦ by
            rw [norm_smul, Complex.norm_natCast, mul_comm]
            exact mul_le_mul_of_nonneg_left ((choose_le_pow k j).trans
              (pow_le_pow_right₀ hk1 (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))))
              (norm_nonneg _))
        _ = C * (k : ℝ) ^ N := by rw [← Finset.sum_mul]
  exact not_pow_isBigO_pow_of_lt (Nat.lt_succ_self N) (hpow.trans hpos)

end NilpotentPerturbationBound

section SubspacesAndMainTheorem

/-- The closed symmetric-power subspace
$\mathfrak{N} = \overline{\mathrm{span}}\{(A^k + A^{-k}) x : k \ge 0\}$. -/
noncomputable def symmPowerSubspace {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (A : X →L[ℂ] X) (x : X) : Submodule ℂ X :=
  (Submodule.span ℂ (Set.range fun k : ℕ ↦ (A ^ k + Ring.inverse A ^ k) x)).topologicalClosure

/-- Definitional unfolding of `PaperLib.ContinuousLinearMap.symmPowerSubspace`. -/
theorem symmPowerSubspace_def {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (A : X →L[ℂ] X) (x : X) :
    symmPowerSubspace A x =
      (Submodule.span ℂ
        (Set.range fun k : ℕ ↦ (A ^ k + Ring.inverse A ^ k) x)).topologicalClosure := by
  rw [symmPowerSubspace]

/-- Every symmetric power $(A^k + A^{-k}) x$ belongs to `symmPowerSubspace A x`. -/
theorem symm_pow_mem_symmPowerSubspace {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (A : X →L[ℂ] X) (x : X) (k : ℕ) :
    (A ^ k + Ring.inverse A ^ k) x ∈ symmPowerSubspace A x :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨k, rfl⟩)

@[simp]
theorem self_mem_symmPowerSubspace {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (A : X →L[ℂ] X) (x : X) : x ∈ symmPowerSubspace A x := by
  have h0 := symm_pow_mem_symmPowerSubspace A x 0
  rw [pow_zero, pow_zero, add_apply, one_apply_eq_self, ← two_smul ℂ x] at h0
  have h1 := (symmPowerSubspace A x).smul_mem (2 : ℂ)⁻¹ h0
  rwa [smul_smul, inv_mul_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0), one_smul] at h1

/-- Under $\sigma(A) = \{1\}$ and $\|(A^k + A^{-k}) x\| = O(k^N)$, `symmPowerSubspace A x` equals
the finite linear span of $\{(A^k + A^{-k}) x : 0 \le k \le N + 1\}$. -/
theorem symmPowerSubspace_eq_span_fin {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] {A : X →L[ℂ] X} (hspec : spectrum ℂ A = {1}) {x : X} {N : ℕ}
    (hO : (fun k : ℕ ↦ ‖(A ^ k + Ring.inverse A ^ k) x‖) =O[atTop]
      (fun k : ℕ ↦ (k : ℝ) ^ N)) :
    symmPowerSubspace A x =
      Submodule.span ℂ (Set.range fun k : Fin (N + 2) ↦ (A ^ k.1 + Ring.inverse A ^ k.1) x) := by
  let W := Submodule.span ℂ (Set.range fun k : Fin (N + 2) ↦ (A ^ k.1 + Ring.inverse A ^ k.1) x)
  have _hW_fin : FiniteDimensional ℂ W := FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  have hW_closed : IsClosed (W : Set X) := Submodule.isClosed_of_finiteDimensional W
  have hall_mem : ∀ m : ℕ, (A ^ m + Ring.inverse A ^ m) x ∈ W := fun m ↦ by
    by_contra hm_not
    have hm_cl : (A ^ m + Ring.inverse A ^ m) x ∉ closure (W : Set X) := by
      rwa [hW_closed.closure_eq]
    let qMap : X →L[ℂ] (X ⧸ W) :=
      W.mkQ.mkContinuous 1 fun v ↦ by simpa using Submodule.Quotient.norm_mk_le W v
    have hq_ne0 : ‖qMap ((A ^ m + Ring.inverse A ^ m) x)‖ ≠ 0 := fun h0 ↦
      hm_cl (QuotientAddGroup.norm_mk_eq_zero_iff_mem_closure.mp h0)
    obtain ⟨g, _, hg_apply⟩ := exists_dual_vector ℂ (qMap ((A ^ m + Ring.inverse A ^ m) x)) hq_ne0
    let φ : X →L[ℂ] ℂ := g.comp qMap
    have hφ_init : ∀ k < N + 2, φ ((A ^ k + Ring.inverse A ^ k) x) = 0 := fun k hk ↦ by
      have hq0 : qMap ((A ^ k + Ring.inverse A ^ k) x) = 0 :=
        (Submodule.Quotient.mk_eq_zero W).mpr (Submodule.subset_span ⟨⟨k, hk⟩, rfl⟩)
      change g (qMap ((A ^ k + Ring.inverse A ^ k) x)) = 0; rw [hq0, map_zero]
    have hφ_m : φ ((A ^ m + Ring.inverse A ^ m) x) =
        ((‖qMap ((A ^ m + Ring.inverse A ^ m) x)‖ : ℝ) : ℂ) := hg_apply
    rw [dual_apply_symm_pow_eq_zero_of_lt_succ_succ hspec hO φ hφ_init m] at hφ_m
    exact hq_ne0 (Complex.ofReal_eq_zero.mp hφ_m.symm)
  apply le_antisymm
  · rw [symmPowerSubspace_def]
    refine (Submodule.topologicalClosure_mono (Submodule.span_le.mpr fun _ h ↦ ?_)).trans
      hW_closed.submodule_topologicalClosure_eq.le
    obtain ⟨m, rfl⟩ := Set.mem_range.mp h; exact hall_mem m
  · rw [symmPowerSubspace_def]
    refine (Submodule.span_mono fun _ h ↦ ?_).trans (Submodule.le_topologicalClosure _)
    obtain ⟨k, rfl⟩ := Set.mem_range.mp h; exact ⟨k.1, rfl⟩

/-- Under $\sigma(A) = \{1\}$ and $\|(A^k + A^{-k}) x\| = O(k^N)$, $\mathfrak{N}$ is
finite-dimensional. -/
theorem finiteDimensional_symmPowerSubspace {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] {A : X →L[ℂ] X} (hspec : spectrum ℂ A = {1}) {x : X} {N : ℕ}
    (hO : (fun k : ℕ ↦ ‖(A ^ k + Ring.inverse A ^ k) x‖) =O[atTop]
      (fun k : ℕ ↦ (k : ℝ) ^ N)) :
    FiniteDimensional ℂ (symmPowerSubspace A x) := by
  rw [symmPowerSubspace_eq_span_fin hspec hO]
  exact FiniteDimensional.span_of_finite ℂ (Set.finite_range _)

/-- Under $\sigma(A) = \{1\}$ and $\|(A^k + A^{-k}) x\| = O(k^N)$,
$\dim_{\mathbb{C}} \mathfrak{N} \le N + 2$. -/
theorem finrank_symmPowerSubspace_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] {A : X →L[ℂ] X} (hspec : spectrum ℂ A = {1}) {x : X} {N : ℕ}
    (hO : (fun k : ℕ ↦ ‖(A ^ k + Ring.inverse A ^ k) x‖) =O[atTop]
      (fun k : ℕ ↦ (k : ℝ) ^ N)) :
    Module.finrank ℂ (symmPowerSubspace A x) ≤ N + 2 := by
  classical
  rw [symmPowerSubspace_eq_span_fin hspec hO]
  let f : Fin (N + 2) → X := fun k ↦ (A ^ k.1 + Ring.inverse A ^ k.1) x
  rw [show (Set.range fun k : Fin (N + 2) ↦ (A ^ k.1 + Ring.inverse A ^ k.1) x) =
    ↑(Finset.univ.image f) by ext y; simp [f]]
  exact (finrank_span_finset_le_card _).trans (Finset.card_image_le.trans (by simp))

/-- For invertible $A$, the cyclic subspace generated by $x$ under $T = \frac{1}{2}(A + A^{-1})$
coincides with `symmPowerSubspace A x`. -/
theorem cyclicSubspace_half_add_inverse_eq_symmPowerSubspace
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {A : X →L[ℂ] X} (hA : IsUnit A) (x : X) :
    cyclicSubspace ((2 : ℂ)⁻¹ • (A + Ring.inverse A)) x = symmPowerSubspace A x := by
  let B := Ring.inverse A
  let T := (2 : ℂ)⁻¹ • (A + B)
  have hAB : A * B = 1 := Ring.mul_inverse_cancel A hA
  have hBA : B * A = 1 := Ring.inverse_mul_cancel A hA
  have hrec_op : ∀ k : ℕ, (A + B) * (A ^ (k + 1) + B ^ (k + 1)) =
      (A ^ (k + 2) + B ^ (k + 2)) + (A ^ k + B ^ k) := fun k ↦ by
    have hABk : A * B ^ (k + 1) = B ^ k := by rw [pow_succ', ← mul_assoc, hAB, one_mul]
    have hBAk : B * A ^ (k + 1) = A ^ k := by rw [pow_succ', ← mul_assoc, hBA, one_mul]
    calc
      (A + B) * (A ^ (k + 1) + B ^ (k + 1))
        = A * A ^ (k + 1) + A * B ^ (k + 1) + B * A ^ (k + 1) + B * B ^ (k + 1) := by noncomm_ring
      _ = (A ^ (k + 2) + B ^ (k + 2)) + (A ^ k + B ^ k) := by
          rw [hABk, hBAk, ← pow_succ', ← pow_succ']; abel
  have hT_symm : ∀ k : ℕ, T ((A ^ k + B ^ k) x) ∈ symmPowerSubspace A x := fun k ↦ by
    cases k with
    | zero =>
      have h0 : T ((A ^ 0 + B ^ 0) x) = (A ^ 1 + B ^ 1) x := by
        dsimp [T]
        rw [pow_zero, pow_zero, pow_one, pow_one, add_apply, one_apply_eq_self, ← two_smul ℂ x,
          map_smul, smul_apply, smul_smul, mul_inv_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0), one_smul]
      exact h0 ▸ symm_pow_mem_symmPowerSubspace A x 1
    | succ k =>
      have happly : T ((A ^ (k + 1) + B ^ (k + 1)) x) =
          (2 : ℂ)⁻¹ • ((A ^ (k + 2) + B ^ (k + 2)) x + (A ^ k + B ^ k) x) := by
        dsimp [T]; rw [smul_apply]
        exact congr_arg ((2 : ℂ)⁻¹ • ·) (_root_.ContinuousLinearMap.ext_iff.mp (hrec_op k) x)
      rw [happly]
      exact (symmPowerSubspace A x).smul_mem _
        ((symmPowerSubspace A x).add_mem (symm_pow_mem_symmPowerSubspace A x (k + 2))
          (symm_pow_mem_symmPowerSubspace A x k))
  have hT_maps : Set.MapsTo T (symmPowerSubspace A x) (symmPowerSubspace A x) := by
    let S := Submodule.span ℂ (Set.range fun k : ℕ ↦ (A ^ k + B ^ k) x)
    have hS : (S : Set X) ⊆ T ⁻¹' (symmPowerSubspace A x : Set X) := fun y hy ↦ by
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
      · rintro _ ⟨k, rfl⟩; exact hT_symm k
      · simp
      · intro u v _ _ hu hv; refine Set.mem_preimage.mpr ?_; rw [map_add]
        exact (symmPowerSubspace A x).add_mem hu hv
      · intro c u _ hu; refine Set.mem_preimage.mpr ?_; rw [map_smul]
        exact (symmPowerSubspace A x).smul_mem c hu
    exact fun y hy ↦ closure_minimal hS
      ((Submodule.isClosed_topologicalClosure _).preimage T.continuous) hy
  have hsymm_in_T : ∀ k : ℕ, (A ^ k + B ^ k) x ∈ cyclicSubspace T x := by
    intro k; induction k using Nat.strong_induction_on with
    | ind k ih =>
      rcases k with _ | _ | k
      · have h0 : (A ^ 0 + B ^ 0) x = (2 : ℂ) • x := by
          rw [pow_zero, pow_zero, add_apply, one_apply_eq_self, two_smul]
        exact h0 ▸ (cyclicSubspace T x).smul_mem (2 : ℂ) (self_mem_cyclicSubspace T x)
      · have h1 : (A ^ 1 + B ^ 1) x = (2 : ℂ) • (T ^ 1) x := by
          dsimp [T]; rw [pow_one, pow_one, pow_one, smul_apply, smul_smul,
            mul_inv_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0), one_smul]
        exact h1 ▸ (cyclicSubspace T x).smul_mem (2 : ℂ) (pow_apply_mem_cyclicSubspace T x 1)
      · have h2T : (2 : ℂ) • T ((A ^ (k + 1) + B ^ (k + 1)) x) =
            (A ^ (k + 2) + B ^ (k + 2)) x + (A ^ k + B ^ k) x := by
          have h := _root_.ContinuousLinearMap.ext_iff.mp (hrec_op k) x
          rw [add_apply] at h; dsimp [T]
          rwa [smul_apply, smul_smul, mul_inv_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0), one_smul]
        rw [show (A ^ (k + 2) + B ^ (k + 2)) x =
          (2 : ℂ) • T ((A ^ (k + 1) + B ^ (k + 1)) x) - (A ^ k + B ^ k) x by
          rw [h2T, add_sub_cancel_right]]
        exact (cyclicSubspace T x).sub_mem
          ((cyclicSubspace T x).smul_mem (2 : ℂ)
            (mapsTo_cyclicSubspace T x (ih (k + 1) (by omega))))
          (ih k (by omega))
  apply le_antisymm
  · have hTpow : ∀ k : ℕ, (T ^ k) x ∈ symmPowerSubspace A x := fun k ↦ by
      induction k with
      | zero => exact self_mem_symmPowerSubspace A x
      | succ k ih =>
        have hk : (T ^ (k + 1)) x = T ((T ^ k) x) := by rw [pow_succ']; rfl
        exact hk ▸ hT_maps ih
    rw [cyclicSubspace_def]
    refine (Submodule.topologicalClosure_mono (Submodule.span_le.mpr fun _ h ↦ ?_)).trans
      (Submodule.isClosed_topologicalClosure _).submodule_topologicalClosure_eq.le
    obtain ⟨k, rfl⟩ := Set.mem_range.mp h; exact hTpow k
  · rw [symmPowerSubspace_def]
    refine (Submodule.topologicalClosure_mono (Submodule.span_le.mpr fun _ h ↦ ?_)).trans
      (isClosed_cyclicSubspace T x).submodule_topologicalClosure_eq.le
    obtain ⟨k, rfl⟩ := Set.mem_range.mp h; exact hsymm_in_T k

/-- Under $\sigma(A) = \{1\}$ and $\|(A^k + A^{-k}) x\| = O(k^N)$,
$(A - 1)^{2 \dim \mathfrak{N}} x = 0$. -/
theorem sub_one_pow_two_mul_finrank_symmPowerSubspace_eq_zero
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    {A : X →L[ℂ] X} (hspec : spectrum ℂ A = {1}) {x : X} {N : ℕ}
    (hO : (fun k : ℕ ↦ ‖(A ^ k + Ring.inverse A ^ k) x‖) =O[atTop]
      (fun k : ℕ ↦ (k : ℝ) ^ N)) :
    ((A - 1) ^ (2 * Module.finrank ℂ (symmPowerSubspace A x))) x = 0 := by
  have hA : IsUnit A := isUnit_of_spectrum_eq_singleton_one hspec
  let B := Ring.inverse A
  let T := (2 : ℂ)⁻¹ • (A + B)
  let Y := symmPowerSubspace A x
  have _hfin : FiniteDimensional ℂ Y := finiteDimensional_symmPowerSubspace hspec hO
  have hT_maps : ∀ y ∈ Y, T y ∈ Y := fun y hy ↦ by
    have heq := cyclicSubspace_half_add_inverse_eq_symmPowerSubspace hA x
    change y ∈ symmPowerSubspace A x at hy; change T y ∈ symmPowerSubspace A x
    rw [← heq] at hy ⊢; exact mapsTo_cyclicSubspace T x hy
  let T_Y : Y →L[ℂ] Y := (LinearMap.restrict T.toLinearMap hT_maps).toContinuousLinearMap
  have hAB : A * B = 1 := Ring.mul_inverse_cancel A hA
  have hBA : B * A = 1 := Ring.inverse_mul_cancel A hA
  have hc_BA : Commute B A := hBA.trans hAB.symm
  have hc_AB : Commute A B := hAB.trans hBA.symm
  have hT_sub_one : T - 1 = ((2 : ℂ)⁻¹ • B) * (A - 1) ^ 2 := by
    dsimp [T]
    have h1 : (A - 1) ^ 2 = A * A - (2 : ℂ) • A + 1 := by
      rw [sq]; ext v; simp [sub_apply, two_smul]; abel
    have hsq : B * (A - 1) ^ 2 = A + B - (2 : ℂ) • 1 := by
      rw [h1, mul_add, mul_sub, mul_smul_comm, ← mul_assoc, hBA, one_mul, mul_one]; abel
    rw [smul_mul_assoc, hsq, smul_sub, smul_smul,
      inv_mul_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0), one_smul]
  have hcomm_BA1 : Commute ((2 : ℂ)⁻¹ • B) ((A - 1) ^ 2) :=
    ((hc_BA.sub_right (Commute.one_right B)).pow_right 2).smul_left _
  have hspec_TY : spectrum ℂ T_Y ⊆ {1} := fun μ hμ ↦ by
    rw [← spectrum_toLinearMap_eq, spectrum.mem_iff] at hμ
    let fμ : Y →ₗ[ℂ] Y := algebraMap ℂ (Module.End ℂ Y) μ - T_Y.toLinearMap
    have hnot_inj : ¬ Function.Injective fμ := fun hinj ↦ by
      let eqv := LinearEquiv.ofBijective fμ ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
      exact hμ (isUnit_iff_exists.mpr ⟨eqv.symm.toLinearMap,
        LinearMap.ext eqv.apply_symm_apply, LinearMap.ext eqv.symm_apply_apply⟩)
    have hker : ∃ v : Y, v ≠ 0 ∧ fμ v = 0 := by
      by_contra hall; apply hnot_inj; intro u w huw; by_contra hne
      exact hall ⟨u - w, sub_ne_zero.mpr hne, by rw [map_sub, huw, sub_self]⟩
    obtain ⟨⟨v, _⟩, hv_ne, hv0⟩ := hker
    have hv_neX : v ≠ 0 := fun h ↦ hv_ne (Subtype.ext h)
    have hTv : T v = μ • v := by
      have hval := congr_arg Subtype.val hv0
      change μ • v - T v = 0 at hval; exact (sub_eq_zero.mp hval).symm
    have hT1_pow : ∀ m : ℕ, ((T - 1) ^ m) v = (μ - 1) ^ m • v := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ihm =>
        have hs : ((T - 1) ^ (m + 1)) v = (T - 1) (((T - 1) ^ m) v) := by rw [pow_succ']; rfl
        have hsub_v : μ • v - v = (μ - 1) • v := by rw [sub_smul, one_smul]
        rw [hs, ihm, map_smul, sub_apply, hTv, one_apply_eq_self, hsub_v, smul_smul, pow_succ]
    by_contra hμ1
    have hμ_pos : 0 < ‖μ - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hμ1)
    let r : ℝ := Real.sqrt (‖μ - 1‖ / (2 * (‖(2 : ℂ)⁻¹ • B‖ + 1)))
    have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
    obtain ⟨CA, _, hCA⟩ :=
      PaperLib.NormedRing.exists_norm_pow_le_of_spectralRadius_lt (A - 1) hr_pos
        (by rw [spectralRadius_sub_one_eq_zero hspec.subset]; exact ENNReal.ofReal_pos.mpr hr_pos)
    obtain ⟨m, hm1, hCA_lt⟩ : ∃ m : ℕ, 1 ≤ m ∧ CA * (2⁻¹ : ℝ) ^ m < 1 := by
      have ht0 : Filter.Tendsto (fun m : ℕ ↦ CA * (2⁻¹ : ℝ) ^ m) atTop (nhds 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2⁻¹ : ℝ))
          (by norm_num) (by norm_num)).const_mul CA
      obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (ht0.eventually (gt_mem_nhds zero_lt_one))
      exact ⟨max M 1, le_max_right M 1, hM _ (le_max_left M 1)⟩
    have hr_sq : r ^ 2 = ‖μ - 1‖ / (2 * (‖(2 : ℂ)⁻¹ • B‖ + 1)) := Real.sq_sqrt (by positivity)
    have hTm_ub : ‖(T - 1) ^ m‖ < ‖μ - 1‖ ^ m := by
      rw [hT_sub_one, hcomm_BA1.mul_pow, ← pow_mul]
      have hCA_2m : ‖(A - 1) ^ (2 * m)‖ ≤ CA * (r ^ 2) ^ m := by simpa [pow_mul] using hCA (2 * m)
      have h1 : ‖((2 : ℂ)⁻¹ • B) ^ m * (A - 1) ^ (2 * m)‖ ≤
          (‖(2 : ℂ)⁻¹ • B‖ + 1) ^ m * (CA * (r ^ 2) ^ m) :=
        (norm_mul_le _ _).trans (mul_le_mul ((norm_pow_le' _ hm1).trans
          (pow_le_pow_left₀ (norm_nonneg _) (by linarith) m)) hCA_2m
          (norm_nonneg _) (by positivity))
      have h2 : (‖(2 : ℂ)⁻¹ • B‖ + 1) ^ m * (CA * (r ^ 2) ^ m) =
          (CA * (2⁻¹ : ℝ) ^ m) * ‖μ - 1‖ ^ m := by
        have hprod : (‖(2 : ℂ)⁻¹ • B‖ + 1) * r ^ 2 = 2⁻¹ * ‖μ - 1‖ := by
          rw [hr_sq]; have : ‖(2 : ℂ)⁻¹ • B‖ + 1 ≠ 0 := by positivity
          field_simp
        calc
          (‖(2 : ℂ)⁻¹ • B‖ + 1) ^ m * (CA * (r ^ 2) ^ m)
            = CA * ((‖(2 : ℂ)⁻¹ • B‖ + 1) * r ^ 2) ^ m := by rw [mul_pow]; ring
          _ = (CA * (2⁻¹ : ℝ) ^ m) * ‖μ - 1‖ ^ m := by rw [hprod, mul_pow]; ring
      exact lt_of_le_of_lt (h1.trans_eq h2)
        (by simpa using mul_lt_mul_of_pos_right hCA_lt (pow_pos hμ_pos m))
    have hv_eq : ‖μ - 1‖ ^ m * ‖v‖ = ‖((T - 1) ^ m) v‖ := by
      rw [hT1_pow m, norm_smul, norm_pow]
    nlinarith [le_opNorm ((T - 1) ^ m) v, mul_lt_mul_of_pos_right hTm_ub (norm_pos_iff.mpr hv_neX)]
  let d := Module.finrank ℂ Y
  have hTY_nil : (T_Y - 1) ^ d = 0 :=
    sub_one_pow_finrank_eq_zero_of_spectrum_subset_singleton_one T_Y hspec_TY
  have hTY_val : ∀ (m : ℕ) (y : Y), (((T_Y - 1) ^ m) y : X) = ((T - 1) ^ m) y.1 := fun m ↦ by
    induction m with
    | zero => intro _; rfl
    | succ m ihm =>
      intro y
      have h1 : ((T_Y - 1) ^ (m + 1)) y = (T_Y - 1) (((T_Y - 1) ^ m) y) := by rw [pow_succ']; rfl
      have h2 : ((T - 1) ^ (m + 1)) y.1 = (T - 1) (((T - 1) ^ m) y.1) := by rw [pow_succ']; rfl
      rw [h1, h2, sub_apply, sub_apply, Submodule.coe_sub, one_apply_eq_self, one_apply_eq_self]
      change T (((T_Y - 1) ^ m) y).1 - (((T_Y - 1) ^ m) y).1 =
        T (((T - 1) ^ m) y.1) - ((T - 1) ^ m) y.1
      rw [ihm y]
  have hTd_x : ((T - 1) ^ d) x = 0 := by
    have h0 := hTY_val d ⟨x, self_mem_symmPowerSubspace A x⟩
    rw [hTY_nil, zero_apply, ZeroMemClass.coe_zero] at h0; exact h0.symm
  have hTd_eq : (T - 1) ^ d = ((2 : ℂ)⁻¹ • B) ^ d * (A - 1) ^ (2 * d) := by
    rw [hT_sub_one, hcomm_BA1.mul_pow, ← pow_mul]
  have hleft_inv : ((2 : ℂ) • A) ^ d * ((2 : ℂ)⁻¹ • B) ^ d = 1 := by
    have hc : Commute ((2 : ℂ) • A) ((2 : ℂ)⁻¹ • B) := (hc_AB.smul_left _).smul_right _
    rw [← hc.mul_pow, smul_mul_smul_comm, hAB,
      mul_inv_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0), one_smul, one_pow]
  calc
    ((A - 1) ^ (2 * d)) x = (((2 : ℂ) • A) ^ d * (((2 : ℂ)⁻¹ • B) ^ d * (A - 1) ^ (2 * d))) x := by
      rw [← mul_assoc, hleft_inv, one_mul]
    _ = (((2 : ℂ) • A) ^ d) (((T - 1) ^ d) x) := by rw [← hTd_eq]; rfl
    _ = 0 := by rw [hTd_x, map_zero]

/-- **Local Gelfand–Hille theorem for symmetric power sums (odd $N$):** on a complex Banach space
$X$, if $\sigma(A) = \{1\}$ and $\|(A^k + A^{-k}) x\| = O(k^N)$ as $k \to \infty$ with `Odd N`,
then $(A - 1)^{N+1} x = 0$. -/
theorem sub_one_pow_eq_zero_of_symm_pow_isBigO_odd
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    {A : X →L[ℂ] X} (hspec : spectrum ℂ A = {1}) {x : X} {N : ℕ} (hN : Odd N)
    (hO : (fun k : ℕ ↦ ‖(A ^ k + Ring.inverse A ^ k) x‖) =O[atTop]
      (fun k : ℕ ↦ (k : ℝ) ^ N)) :
    ((A - 1) ^ (N + 1)) x = 0 :=
  sub_one_pow_eq_zero_of_symm_pow_isBigO_of_pow_eq_zero_odd A
    (isUnit_of_spectrum_eq_singleton_one hspec) hN
    ⟨2 * Module.finrank ℂ (symmPowerSubspace A x),
      sub_one_pow_two_mul_finrank_symmPowerSubspace_eq_zero hspec hO⟩ hO

/-- **Local Gelfand–Hille theorem for symmetric power sums (general / even $N$):** on a complex
Banach space $X$, for every $N \in \mathbb{N}$ (and sharply when $N$ is even), if
$\sigma(A) = \{1\}$ and $\|(A^k + A^{-k}) x\| = O(k^N)$ as $k \to \infty$, then
$(A - 1)^{N+2} x = 0$. -/
theorem sub_one_pow_add_two_eq_zero_of_symm_pow_isBigO
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    {A : X →L[ℂ] X} (hspec : spectrum ℂ A = {1}) {x : X} {N : ℕ}
    (hO : (fun k : ℕ ↦ ‖(A ^ k + Ring.inverse A ^ k) x‖) =O[atTop]
      (fun k : ℕ ↦ (k : ℝ) ^ N)) :
    ((A - 1) ^ (N + 2)) x = 0 :=
  sub_one_pow_eq_zero_of_symm_pow_isBigO_of_pow_eq_zero_even A
    (isUnit_of_spectrum_eq_singleton_one hspec)
    ⟨2 * Module.finrank ℂ (symmPowerSubspace A x),
      sub_one_pow_two_mul_finrank_symmPowerSubspace_eq_zero hspec hO⟩ hO

/-- Unified parity-indexed local Gelfand–Hille theorem for symmetric power sums: for every
$N \in \mathbb{N}$, if $\sigma(A) = \{1\}$ and $\|(A^k + A^{-k}) x\| = O(k^N)$, then
$(A - 1)^{N+1} x = 0$ if $N$ is odd and $(A - 1)^{N+2} x = 0$ if $N$ is even. -/
theorem sub_one_pow_eq_zero_of_symm_pow_isBigO
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    {A : X →L[ℂ] X} (hspec : spectrum ℂ A = {1}) {x : X} {N : ℕ}
    (hO : (fun k : ℕ ↦ ‖(A ^ k + Ring.inverse A ^ k) x‖) =O[atTop]
      (fun k : ℕ ↦ (k : ℝ) ^ N)) :
    ((A - 1) ^ (if Odd N then N + 1 else N + 2)) x = 0 := by
  classical
  split_ifs with hodd
  · exact sub_one_pow_eq_zero_of_symm_pow_isBigO_odd hspec hodd hO
  · exact sub_one_pow_add_two_eq_zero_of_symm_pow_isBigO hspec hO

end SubspacesAndMainTheorem

section ConverseAndClassicalGelfandHille

/-- If $\sigma(A) = \{1\}$ and `Odd N`, then $\|(A^k + A^{-k}) x\| = O(k^N)$ implies
$\|A^k x\| = O(k^N)$ and $\|A^{-k} x\| = O(k^N)$. -/
theorem pow_and_inverse_pow_isBigO_of_symm_pow_isBigO_odd {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [CompleteSpace X] {A : X →L[ℂ] X} (hspec : spectrum ℂ A = {1})
    {x : X} {N : ℕ} (hN : Odd N)
    (hO : (fun k : ℕ ↦ ‖(A ^ k + Ring.inverse A ^ k) x‖) =O[atTop]
      (fun k : ℕ ↦ (k : ℝ) ^ N)) :
    ((fun k : ℕ ↦ ‖(A ^ k) x‖) =O[atTop] (fun k : ℕ ↦ (k : ℝ) ^ N)) ∧
      ((fun k : ℕ ↦ ‖(Ring.inverse A ^ k) x‖) =O[atTop] (fun k : ℕ ↦ (k : ℝ) ^ N)) :=
  pow_and_inverse_pow_isBigO_of_sub_one_pow_eq_zero (isUnit_of_spectrum_eq_singleton_one hspec)
    (sub_one_pow_eq_zero_of_symm_pow_isBigO_odd hspec hN hO)

/-- Full equivalence of symmetric and separate power bounds for odd $N$ when $\sigma(A) = \{1\}$. -/
theorem symm_pow_isBigO_iff_pow_and_inverse_pow_isBigO_of_odd {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [CompleteSpace X] {A : X →L[ℂ] X} (hspec : spectrum ℂ A = {1})
    {x : X} {N : ℕ} (hN : Odd N) :
    ((fun k : ℕ ↦ ‖(A ^ k + Ring.inverse A ^ k) x‖) =O[atTop] (fun k : ℕ ↦ (k : ℝ) ^ N)) ↔
      (((fun k : ℕ ↦ ‖(A ^ k) x‖) =O[atTop] (fun k : ℕ ↦ (k : ℝ) ^ N)) ∧
        ((fun k : ℕ ↦ ‖(Ring.inverse A ^ k) x‖) =O[atTop] (fun k : ℕ ↦ (k : ℝ) ^ N))) :=
  ⟨pow_and_inverse_pow_isBigO_of_symm_pow_isBigO_odd hspec hN,
    fun ⟨hp, hn⟩ ↦ symm_pow_isBigO_of_pow_and_inverse_pow_isBigO hp hn⟩

/-- Sharp individual power bound for general (and even) $N$: under $\sigma(A) = \{1\}$,
$\|(A^k + A^{-k}) x\| = O(k^N)$ implies $\|A^k x\| = O(k^{N+1})$ and $\|A^{-k} x\| = O(k^{N+1})$. -/
theorem pow_and_inverse_pow_isBigO_succ_of_symm_pow_isBigO {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [CompleteSpace X] {A : X →L[ℂ] X} (hspec : spectrum ℂ A = {1})
    {x : X} {N : ℕ}
    (hO : (fun k : ℕ ↦ ‖(A ^ k + Ring.inverse A ^ k) x‖) =O[atTop]
      (fun k : ℕ ↦ (k : ℝ) ^ N)) :
    ((fun k : ℕ ↦ ‖(A ^ k) x‖) =O[atTop] (fun k : ℕ ↦ (k : ℝ) ^ (N + 1))) ∧
      ((fun k : ℕ ↦ ‖(Ring.inverse A ^ k) x‖) =O[atTop] (fun k : ℕ ↦ (k : ℝ) ^ (N + 1))) :=
  pow_and_inverse_pow_isBigO_of_sub_one_pow_eq_zero (isUnit_of_spectrum_eq_singleton_one hspec)
    (sub_one_pow_add_two_eq_zero_of_symm_pow_isBigO hspec hO)

/-- **Aupetit–Drissi local Gelfand–Hille theorem:** on a complex Banach space $X$, for every
$N \in \mathbb{N}$, if $\sigma(A) = \{1\}$, $\|A^k x\| = O(k^N)$, and $\|A^{-k} x\| = O(k^N)$ as
$k \to \infty$, then $(A - 1)^{N+1} x = 0$. -/
theorem sub_one_pow_eq_zero_of_pow_and_inverse_pow_isBigO {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [CompleteSpace X] {A : X →L[ℂ] X} (hspec : spectrum ℂ A = {1})
    {x : X} {N : ℕ}
    (hpos : (fun k : ℕ ↦ ‖(A ^ k) x‖) =O[atTop] (fun k : ℕ ↦ (k : ℝ) ^ N))
    (hneg : (fun k : ℕ ↦ ‖(Ring.inverse A ^ k) x‖) =O[atTop] (fun k : ℕ ↦ (k : ℝ) ^ N)) :
    ((A - 1) ^ (N + 1)) x = 0 :=
  sub_one_pow_eq_zero_of_pow_isBigO_of_pow_add_two_eq_zero
    (sub_one_pow_add_two_eq_zero_of_symm_pow_isBigO hspec
      (symm_pow_isBigO_of_pow_and_inverse_pow_isBigO hpos hneg)) hpos

private theorem choose_le_pow_op (k m : ℕ) : (Nat.choose k m : ℝ) ≤ (k : ℝ) ^ m := by
  have hdesc : ∀ s : ℕ, Nat.descFactorial k s ≤ k ^ s := fun s ↦ by
    induction s with
    | zero => simp
    | succ s ih => rw [Nat.descFactorial_succ, pow_succ']; exact Nat.mul_le_mul (Nat.sub_le k s) ih
  exact_mod_cast (Nat.le_mul_of_pos_left _ (Nat.factorial_pos m)).trans
    ((Nat.descFactorial_eq_factorial_mul_choose k m).symm.le.trans (hdesc m))

/-- **Classical Gelfand–Hille theorem:** on a complex Banach space $X$, for any operator $A$ with
$\sigma(A) = \{1\}$ and any $N \in \mathbb{N}$, $(A - 1)^{N+1} = 0$ if and only if
$\|A^k\| = O(k^N)$ and $\|A^{-k}\| = O(k^N)$ as $k \to \infty$. -/
theorem sub_one_pow_eq_zero_iff_opNorm_pow_and_inverse_pow_isBigO {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X] {A : X →L[ℂ] X}
    (hspec : spectrum ℂ A = {1}) (N : ℕ) :
    (A - 1) ^ (N + 1) = 0 ↔
      (((fun k : ℕ ↦ ‖A ^ k‖) =O[atTop] (fun k : ℕ ↦ (k : ℝ) ^ N)) ∧
        ((fun k : ℕ ↦ ‖Ring.inverse A ^ k‖) =O[atTop] (fun k : ℕ ↦ (k : ℝ) ^ N))) := by
  have hA : IsUnit A := isUnit_of_spectrum_eq_singleton_one hspec
  constructor
  · intro hnil
    let C₁ : ℝ := (∑ j ∈ Finset.range (N + 1), ‖(A - 1) ^ j‖) + 1
    let C₂ : ℝ := (∑ j ∈ Finset.range (N + 1), ((N + 1 : ℕ) : ℝ) ^ N * ‖(A - 1) ^ j‖) + 1
    constructor
    · rw [isBigO_pow_atTop_iff_forall_one_le (fun _ ↦ norm_nonneg _) N]
      refine ⟨C₁, by positivity, fun k hk ↦ opNorm_le_bound _ (by positivity) fun x ↦ ?_⟩
      have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
      rw [pow_apply_eq_sum_sub_one_pow A x N (by rw [hnil, zero_apply]) k]
      calc
        ‖∑ j ∈ Finset.range (N + 1), (Nat.choose k j : ℂ) • ((A - 1) ^ j) x‖
          ≤ ∑ j ∈ Finset.range (N + 1), (‖(A - 1) ^ j‖ * (k : ℝ) ^ N) * ‖x‖ :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj ↦ by
              rw [norm_smul, Complex.norm_natCast]
              exact (mul_le_mul ((choose_le_pow_op k j).trans
                (pow_le_pow_right₀ hk1 (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))))
                (le_opNorm _ x) (norm_nonneg _) (by positivity)).trans_eq (by ring))
        _ ≤ (C₁ * (k : ℝ) ^ N) * ‖x‖ := by
            rw [← Finset.sum_mul, ← Finset.sum_mul]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (by dsimp [C₁]; linarith) (by positivity)) (norm_nonneg _)
    · rw [isBigO_pow_atTop_iff_forall_one_le (fun _ ↦ norm_nonneg _) N]
      refine ⟨C₂, by positivity, fun k hk ↦ opNorm_le_bound _ (by positivity) fun x ↦ ?_⟩
      have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
      rw [inverse_pow_apply_eq_sum_sub_one_pow A hA x N (by rw [hnil, zero_apply]) hk]
      calc
        ‖∑ j ∈ Finset.range (N + 1),
            ((-1 : ℂ) ^ j * (Nat.choose (k + j - 1) j : ℂ)) • ((A - 1) ^ j) x‖
          ≤ ∑ j ∈ Finset.range (N + 1),
              ((((N + 1 : ℕ) : ℝ) ^ N * ‖(A - 1) ^ j‖) * (k : ℝ) ^ N) * ‖x‖ := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
            have hjN : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            have hkj : ((k + j - 1 : ℕ) : ℝ) ≤ ((N + 1 : ℕ) : ℝ) * (k : ℝ) := by
              have : k + j ≤ (N + 1) * k := by nlinarith
              exact_mod_cast (by omega : k + j - 1 ≤ (N + 1) * k)
            have hch : (Nat.choose (k + j - 1) j : ℝ) ≤ ((N + 1 : ℕ) : ℝ) ^ N * (k : ℝ) ^ N :=
              ((choose_le_pow_op _ j).trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hkj j)).trans
                ((pow_le_pow_right₀ (by push_cast; nlinarith) hjN).trans_eq (mul_pow _ _ _))
            rw [norm_smul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
              Complex.norm_natCast]
            exact (mul_le_mul hch (le_opNorm _ x) (norm_nonneg _) (by positivity)).trans_eq
              (by ring)
        _ ≤ (C₂ * (k : ℝ) ^ N) * ‖x‖ := by
            rw [← Finset.sum_mul, ← Finset.sum_mul]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (by dsimp [C₂]; linarith) (by positivity)) (norm_nonneg _)
  · rintro ⟨hpos, hneg⟩; ext x; rw [zero_apply]
    obtain ⟨M₁, hM₁_pos, hM₁⟩ :=
      (isBigO_pow_atTop_iff_forall_one_le (fun _ ↦ norm_nonneg _) N).mp hpos
    obtain ⟨M₂, hM₂_pos, hM₂⟩ :=
      (isBigO_pow_atTop_iff_forall_one_le (fun _ ↦ norm_nonneg _) N).mp hneg
    refine sub_one_pow_eq_zero_of_pow_and_inverse_pow_isBigO hspec ?_ ?_
    · rw [isBigO_pow_atTop_iff_forall_one_le (fun _ ↦ norm_nonneg _) N]
      exact ⟨M₁ * (‖x‖ + 1), by positivity, fun k hk ↦ (le_opNorm (A ^ k) x).trans
        ((mul_le_mul (hM₁ k hk) (by linarith : ‖x‖ ≤ ‖x‖ + 1) (norm_nonneg _)
          (by positivity)).trans_eq (by ring))⟩
    · rw [isBigO_pow_atTop_iff_forall_one_le (fun _ ↦ norm_nonneg _) N]
      exact ⟨M₂ * (‖x‖ + 1), by positivity, fun k hk ↦ (le_opNorm (Ring.inverse A ^ k) x).trans
        ((mul_le_mul (hM₂ k hk) (by linarith : ‖x‖ ≤ ‖x‖ + 1) (norm_nonneg _)
          (by positivity)).trans_eq (by ring))⟩

end ConverseAndClassicalGelfandHille

end PaperLib.ContinuousLinearMap
