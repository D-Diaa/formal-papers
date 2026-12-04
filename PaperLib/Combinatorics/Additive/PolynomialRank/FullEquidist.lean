/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.PolynomialRank.Basic

import Mathlib.Data.Fintype.BigOperators
import PaperLib.Combinatorics.Additive.PolynomialRank.CubeEquidist
import PaperLib.Combinatorics.Additive.PolynomialRank.CubeSelfCorrection
import PaperLib.Combinatorics.Additive.PolynomialRank.DiscreteDiff
import PaperLib.Combinatorics.Additive.PolynomialRank.FactorRegularize
import PaperLib.Combinatorics.Additive.PolynomialRank.WeightedDegree

/-!
# Full-Alphabet Polynomial Equidistribution Rank Dichotomy

This module completes the proof of the full-alphabet Green–Tao / Kaufman–Lovett polynomial
equidistribution rank dichotomy over `ZMod p` for `1 ≤ d < p` under standard Lean axioms,
combining derivative approximation (`DiscreteDiff`), polynomial factor regularization
(`FactorRegularize`), cube equidistribution (`CubeEquidist`), cube self-correction
(`CubeSelfCorrection`), weighted-degree interpolation (`WeightedDegree`), and Schwartz–Zippel
exact recovery (`DiscreteDiff`).

## Main declarations

* `PaperLib.Combinatorics.PolynomialRank.exists_fullEquidist_threshold`: full-alphabet
  equidistribution rank dichotomy for `1 ≤ d < p` over `ZMod p`.

## References

* B. Green and T. Tao, *The distribution of polynomials over finite fields, with applications to
  the Gowers norms*, Contributions to Discrete Mathematics 4(2) (2009), 1–36, Theorem 1.7.
* T. Kaufman and S. Lovett, *Worst case to average case reductions for polynomials*, Proc. 49th
  Annual IEEE Symposium on Foundations of Computer Science (FOCS 2008), 166–175.
-/

public section

open MvPolynomial Finset

namespace PaperLib.Combinatorics.PolynomialRank

section FullAlphabetDichotomy

private lemma eval_aeval_eq {σ τ R : Type*} [CommRing R] (x : σ → R)
    (f : τ → MvPolynomial σ R) (P : MvPolynomial τ R) :
    eval x (aeval f P) = eval (fun j ↦ eval x (f j)) P := by
  change aeval x (aeval f P) = aeval (fun j ↦ aeval x (f j)) P
  rw [← comp_aeval_apply]

private lemma polyRank_le_of_aeval_weightedDeg {p n M d : ℕ} [Fact p.Prime] (hd : 2 ≤ d)
    {P : MvPolynomial (Fin n) (ZMod p)} (hPdeg : P.totalDegree = d)
    {R : Fin M → MvPolynomial (Fin n) (ZMod p)} (hRdeg : ∀ j, (R j).totalDegree ≤ d - 1)
    {P_G : MvPolynomial (Fin M) (ZMod p)}
    (hPG_deg : ∀ j, P_G.degreeOf j < p)
    (hPG_wt : ∀ α ∈ P_G.support, ∑ j : Fin M, α j * (R j).totalDegree ≤ d)
    (hPeq : P = aeval R P_G) :
    polyRank (d - 1) P ≤ p ^ M := by
  classical
  have hd1 : d - 1 ≠ 0 := by omega
  let T (α : P_G.support) : MvPolynomial (Fin n) (ZMod p) :=
    C (P_G.coeff α.1) * ∏ j ∈ α.1.support, (R j) ^ (α.1 j)
  have hT_prod (α : P_G.support) : HasPolyProductRank (d - 1) (T α) := by
    refine (hasPolyProductRank_C (d - 1) _).mul ?_
    refine HasPolyProductRank.finsetProd _ _ fun j _ ↦ ?_
    exact (HasPolyProductRank.of_totalDegree_le (hRdeg j)).pow (α.1 j)
  have hT_deg (α : P_G.support) : (T α).totalDegree ≤ P.totalDegree := by
    rw [hPdeg]
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    refine (totalDegree_finsetProd_le _ _).trans ?_
    calc ∑ j ∈ α.1.support, ((R j) ^ (α.1 j)).totalDegree
        ≤ ∑ j ∈ α.1.support, α.1 j * (R j).totalDegree :=
          Finset.sum_le_sum fun j _ ↦ totalDegree_pow _ _
      _ ≤ ∑ j : Fin M, α.1 j * (R j).totalDegree :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
      _ ≤ d := hPG_wt α.1 α.2
  have hP_sum : P = ∑ α : P_G.support, T α := by
    rw [hPeq]
    conv_lhs => rw [P_G.as_sum]
    rw [map_sum, ← Finset.sum_coe_sort P_G.support]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [aeval_monomial, algebraMap_eq, Finsupp.prod]
  let eqvS : Fin #P_G.support ≃ P_G.support := P_G.support.equivFin.symm
  have hrk_supp : HasPolyRankLe (d - 1) #P_G.support P := by
    rw [hasPolyRankLe_of_ne_zero hd1]
    refine ⟨fun i ↦ T (eqvS i), fun i ↦ ⟨hT_prod (eqvS i), hT_deg (eqvS i)⟩, ?_⟩
    rw [hP_sum]
    exact (Equiv.sum_comp eqvS T).symm
  have hcard_le : #P_G.support ≤ p ^ M := by
    have h1 := Finset.card_le_card_of_injOn
      (fun α : Fin M →₀ ℕ ↦ fun j : Fin M ↦
        (⟨if α j < p then α j else 0, by
          split_ifs with h
          · exact h
          · exact (Fact.out : p.Prime).pos⟩ : Fin p))
      (fun _ _ ↦ Finset.mem_univ _) (by
        intro α₁ h₁ α₂ h₂ heq
        ext j
        have hlt₁ : α₁ j < p := (Finset.le_sup (f := fun s : Fin M →₀ ℕ ↦ s j) h₁).trans_lt
          (by simpa [degreeOf_eq_sup] using hPG_deg j)
        have hlt₂ : α₂ j < p := (Finset.le_sup (f := fun s : Fin M →₀ ℕ ↦ s j) h₂).trans_lt
          (by simpa [degreeOf_eq_sup] using hPG_deg j)
        have hj := congrArg Fin.val (congrFun heq j)
        simpa [hlt₁, hlt₂] using hj)
    simpa [Fintype.card_fun, Fintype.card_fin] using h1
  exact polyRank_le_iff.mpr (hrk_supp.mono_rank hcard_le)

private lemma highBiasRankHyp_univ {p : ℕ} [Fact p.Prime] :
    ∀ (d_max : ℕ), d_max < p → HighBiasRankHyp p d_max := by
  intro d_max
  induction d_max with
  | zero =>
    intro _ e he1 he0
    omega
  | succ d ih =>
    intro hdp
    have ih_prev : HighBiasRankHyp p d := ih (by omega)
    intro e he1 he_le γ hγ
    by_cases he_lt : e ≤ d
    · exact ih_prev e he1 he_lt γ hγ
    · have he_eq : e = d + 1 := by omega
      subst he_eq
      by_cases hd0 : d = 0
      · subst hd0
        refine ⟨1, fun n _ P hPdeg hbias ↦ ?_⟩
        have hP0 : P.totalDegree = 0 :=
          totalDegree_zero_of_univ_affine_bias one_ne_zero hPdeg hγ hbias
        exact polyRank_le_one_of_totalDegree_le hP0.le
      · -- Main inductive step: 2 ≤ d + 1 < p.
        have hd2 : 2 ≤ d + 1 := by omega
        let K : ℕ := d + 2
        let η : ℝ := 1 / ((2 : ℝ) ^ (3 * K + 4) * (p : ℝ))
        have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
        have hη_pos : 0 < η := by unfold η; positivity
        let m : ℕ := Nat.ceil ((p : ℝ) ^ 2 / (η * γ ^ 2)) + 1
        obtain ⟨B, hB⟩ := exists_regular_factor d (by omega) ih_prev
          (cubeRegTol p K d) (cubeRegTol_antitone K d) (cubeRegTol_pos K d) m
        refine ⟨p ^ B, fun n hn P hPdeg hbias ↦ ?_⟩
        by_cases hP_lt : P.totalDegree ≤ d
        · have h1 : 1 ≤ p ^ B := one_le_pow₀ (Fact.out : p.Prime).one_le
          exact (polyRank_le_one_of_totalDegree_le hP_lt).trans h1
        · have hP_eq : P.totalDegree = d + 1 := by omega
          -- Step A: Kaufman-Lovett derivative approximation.
          obtain ⟨y, G₀, happrox₀⟩ := exists_deriv_approx_of_bias P hγ hη_pos hbias
          let Q : Fin m → MvPolynomial (Fin n) (ZMod p) := fun i ↦ discreteDiff (y i) P
          have hQdeg : ∀ i, (Q i).totalDegree ≤ d := fun i ↦ by
            dsimp only [Q]
            have := totalDegree_discreteDiff_le (y i) P
            omega
          -- Step B: Regularize Q into a cubeRegTol-regular factor R of size M ≤ B.
          obtain ⟨M, R, hMB, hreg, hRdeg, hQexp⟩ := hB n hn Q hQdeg
          choose Ψ hΨ using hQexp
          let G : (Fin M → ZMod p) → ZMod p := fun a ↦ G₀ (fun i ↦ eval a (Ψ i))
          have hGR (x : Fin n → ZMod p) :
              G (fun j ↦ eval x (R j)) = G₀ (fun i ↦ eval x (discreteDiff (y i) P)) := by
            simp only [G]
            congr 1
            funext i
            rw [← eval_aeval_eq, ← hΨ i]
          have happrox :
              (#{x : Fin n → ZMod p | eval x P ≠ G (fun j ↦ eval x (R j))} : ℝ) ≤
                η * (p : ℝ) ^ n := by
            simpa [hGR] using happrox₀
          -- Step C: Cube equidistribution for R.
          obtain ⟨hfib, hcube_bad⟩ := cube_equidist_of_regular hreg hRdeg
          let τ : ℝ := (2 : ℝ) ^ (K + 1) * η
          have hτ0 : 0 ≤ τ := by positivity
          have hτ_small : (2 : ℝ) ^ (2 * K + 2) * τ < 1 := by
            have h1 : (2 : ℝ) ^ (2 * K + 2) * τ = 1 / (2 * (p : ℝ)) := by
              simp only [τ, η]
              have hpow : (2 : ℝ) ^ (3 * K + 4) =
                  (2 : ℝ) ^ (2 * K + 2) * (2 : ℝ) ^ (K + 1) * 2 := by
                rw [← pow_add, show 2 * K + 2 + (K + 1) = 3 * K + 3 by omega, ← pow_succ]
              rw [hpow]
              field_simp [hp_pos.ne']
            rw [h1, div_lt_one (by positivity)]
            have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
            linarith
          have hbadC := hcube_bad P (by omega) G happrox
          -- Step D: Cube self-correction + weighted-degree polynomial interpolation.
          obtain ⟨G', hG'_agree, hG'_cube⟩ :=
            exists_degCube_selfCorrection hreg.1 G hτ0 hτ_small hbadC
          obtain ⟨P_G, hPG_eval, hPG_deg, hPG_wt⟩ :=
            exists_weightedDeg_mvPolynomial_of_degCube_zero (d_val := d + 1) G' hG'_cube
          -- Step E: Schwartz-Zippel forces P = aeval R P_G identically.
          have haeval_deg : (aeval R P_G).totalDegree ≤ d + 1 := by
            conv_lhs => rw [P_G.as_sum, map_sum]
            refine (totalDegree_finsetSum_le _ _).trans (Finset.sup_le fun α hα ↦ ?_)
            rw [aeval_monomial, algebraMap_eq, Finsupp.prod]
            refine (totalDegree_mul _ _).trans ?_
            rw [totalDegree_C, zero_add]
            refine (totalDegree_finsetProd_le _ _).trans ?_
            calc ∑ j ∈ α.support, ((R j) ^ (α j)).totalDegree
                ≤ ∑ j ∈ α.support, α j * (R j).totalDegree :=
                  Finset.sum_le_sum fun j _ ↦ totalDegree_pow _ _
              _ ≤ ∑ j : Fin M, α j * (R j).totalDegree :=
                  Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
              _ ≤ d + 1 := hPG_wt α hα
          have hP_eq_aeval : P = aeval R P_G := by
            classical
            let D : MvPolynomial (Fin n) (ZMod p) := P - aeval R P_G
            have hD_deg : D.totalDegree ≤ d + 1 :=
              (totalDegree_sub _ _).trans (max_le hPdeg haeval_deg)
            by_contra hne
            have hD_ne : D ≠ 0 := sub_ne_zero.mpr hne
            have hsz := card_eval_eq_zero_mul_le_totalDegree_mul hD_ne
            -- Upper bound on #{x | eval x D ≠ 0}.
            let bad1 := Finset.univ.filter fun x : Fin n → ZMod p ↦
              eval x P ≠ G (fun j ↦ eval x (R j))
            let bad2 := Finset.univ.filter fun x : Fin n → ZMod p ↦
              G' (fun j ↦ eval x (R j)) ≠ G (fun j ↦ eval x (R j))
            have hsub_bad :
                (Finset.univ.filter fun x : Fin n → ZMod p ↦ eval x D ≠ 0) ⊆ bad1 ∪ bad2 := by
              intro x hx
              rw [Finset.mem_filter] at hx
              rw [Finset.mem_union]
              by_contra hnot
              rw [not_or] at hnot
              have h1 : eval x P = G (fun j ↦ eval x (R j)) := by
                by_contra hc; exact hnot.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hc⟩)
              have h2 : G' (fun j ↦ eval x (R j)) = G (fun j ↦ eval x (R j)) := by
                by_contra hc; exact hnot.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hc⟩)
              apply hx.2
              simp only [D, map_sub, eval_aeval_eq, hPG_eval, h1, h2, sub_self]
            have hbad2_ub : (#bad2 : ℝ) ≤ 4 * τ * (p : ℝ) ^ n := by
              let badA := Finset.univ.filter fun a : Fin M → ZMod p ↦ G' a ≠ G a
              have hdecomp2 : (#bad2 : ℝ) =
                  ∑ a ∈ badA, (#{x : Fin n → ZMod p | (fun j ↦ eval x (R j)) = a} : ℝ) := by
                have hnat : #bad2 =
                    ∑ a ∈ badA, #{x : Fin n → ZMod p | (fun j ↦ eval x (R j)) = a} := by
                  rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to
                    (g := fun x : Fin n → ZMod p ↦ fun j ↦ eval x (R j)) (t := badA)]
                  · refine Finset.sum_congr rfl fun a ha ↦ ?_
                    rw [Finset.card_eq_sum_ones]
                    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
                    ext x
                    simp only [bad2, Finset.mem_filter, Finset.mem_univ, true_and]
                    exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ (Finset.mem_filter.mp ha).2, h⟩⟩
                  · intro x hx
                    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩
                exact_mod_cast hnat
              rw [hdecomp2]
              have hbadA_le : (#badA : ℝ) ≤ 2 * τ * (p : ℝ) ^ M := by
                simpa [badA, ZMod.card] using hG'_agree
              have hpM_ne : (p : ℝ) ^ M ≠ 0 := (pow_pos hp_pos M).ne'
              calc ∑ a ∈ badA, (#{x : Fin n → ZMod p | (fun j ↦ eval x (R j)) = a} : ℝ)
                  ≤ ∑ _a ∈ badA, (2 * (p : ℝ) ^ n / (p : ℝ) ^ M) :=
                    Finset.sum_le_sum fun a _ ↦ hfib a
                _ = (#badA : ℝ) * (2 * (p : ℝ) ^ n / (p : ℝ) ^ M) := by simp
                _ ≤ (2 * τ * (p : ℝ) ^ M) * (2 * (p : ℝ) ^ n / (p : ℝ) ^ M) :=
                    mul_le_mul_of_nonneg_right hbadA_le (by positivity)
                _ = 4 * τ * (p : ℝ) ^ n := by field_simp [hpM_ne]; ring
            have hbad_tot :
                (#{x : Fin n → ZMod p | eval x D ≠ 0} : ℝ) ≤
                  (1 + (2 : ℝ) ^ (K + 3)) * η * (p : ℝ) ^ n := by
              have h1 : (#{x : Fin n → ZMod p | eval x D ≠ 0} : ℝ) ≤
                  (#bad1 : ℝ) + (#bad2 : ℝ) := by
                exact_mod_cast (Finset.card_le_card hsub_bad).trans (Finset.card_union_le bad1 bad2)
              have hbad1_ub : (#bad1 : ℝ) ≤ η * (p : ℝ) ^ n := happrox
              have h4τ : 4 * τ = (2 : ℝ) ^ (K + 3) * η := by simp only [τ]; ring
              rw [h4τ] at hbad2_ub
              linarith
            have hcoeff_lt : (1 + (2 : ℝ) ^ (K + 3)) * η < 1 / (p : ℝ) := by
              have hpow_lt : (1 : ℝ) + (2 : ℝ) ^ (K + 3) < (2 : ℝ) ^ (3 * K + 4) := by
                have h2K : (2 : ℝ) ^ (K + 4) ≤ (2 : ℝ) ^ (3 * K + 4) :=
                  pow_le_pow_right₀ (by norm_num) (by omega)
                have h1 : (1 : ℝ) < (2 : ℝ) ^ (K + 3) :=
                  one_lt_pow₀ (by norm_num) (by omega)
                have h2 : (2 : ℝ) ^ (K + 4) = (2 : ℝ) ^ (K + 3) + (2 : ℝ) ^ (K + 3) := by ring
                linarith
              have hden_pos : (0 : ℝ) < (2 : ℝ) ^ (3 * K + 4) * (p : ℝ) := by positivity
              simp only [η]
              rw [mul_one_div, div_lt_div_iff₀ hden_pos hp_pos]
              nlinarith
            have hpn_pos : (0 : ℝ) < (p : ℝ) ^ n := pow_pos hp_pos n
            have hbad_strict :
                (#{x : Fin n → ZMod p | eval x D ≠ 0} : ℝ) < (p : ℝ) ^ n / (p : ℝ) := by
              calc (#{x : Fin n → ZMod p | eval x D ≠ 0} : ℝ)
                  ≤ (1 + (2 : ℝ) ^ (K + 3)) * η * (p : ℝ) ^ n := hbad_tot
                _ < (1 / (p : ℝ)) * (p : ℝ) ^ n :=
                    mul_lt_mul_of_pos_right hcoeff_lt hpn_pos
                _ = (p : ℝ) ^ n / (p : ℝ) := by ring
            have hcomp :
                (#{x : Fin n → ZMod p | eval x D = 0} : ℝ) +
                  (#{x : Fin n → ZMod p | eval x D ≠ 0} : ℝ) = (p : ℝ) ^ n := by
              have hnat :
                  #{x : Fin n → ZMod p | eval x D = 0} +
                    #{x : Fin n → ZMod p | eval x D ≠ 0} = p ^ n := by
                rw [Finset.card_filter_add_card_filter_not]
                simp [ZMod.card]
              exact_mod_cast hnat
            have hsz_R :
                (#{x : Fin n → ZMod p | eval x D = 0} : ℝ) * (p : ℝ) ≤
                  (d + 1 : ℝ) * (p : ℝ) ^ n := by
              have h1 : (#{x : Fin n → ZMod p | eval x D = 0} : ℝ) * (p : ℝ) ≤
                  (D.totalDegree : ℝ) * (p : ℝ) ^ n := by exact_mod_cast hsz
              have h2 : (D.totalDegree : ℝ) ≤ (d + 1 : ℝ) := by exact_mod_cast hD_deg
              nlinarith
            have hdp_R : (d + 1 : ℝ) ≤ (p : ℝ) - 1 := by
              have : d + 1 ≤ p - 1 := by omega
              have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_le
              have hcast : ((d + 1 : ℕ) : ℝ) ≤ ((p - 1 : ℕ) : ℝ) := by exact_mod_cast this
              rw [Nat.cast_sub hp1] at hcast
              simpa using hcast
            have hmul_strict :
                (#{x : Fin n → ZMod p | eval x D ≠ 0} : ℝ) * (p : ℝ) < (p : ℝ) ^ n := by
              have h := mul_lt_mul_of_pos_right hbad_strict hp_pos
              rwa [div_mul_cancel₀ _ hp_pos.ne'] at h
            nlinarith
          -- Step F: Bound polyRank d P ≤ p ^ M ≤ p ^ B.
          have hrkM : polyRank d P ≤ p ^ M :=
            polyRank_le_of_aeval_weightedDeg hd2 hP_eq hRdeg hPG_deg hPG_wt hP_eq_aeval
          exact hrkM.trans (Nat.pow_le_pow_right (Fact.out : p.Prime).one_le hMB)

/-- Full-alphabet polynomial equidistribution rank dichotomy (`thm:poly-rank-full-equidist`):
for every prime `p` and degree `1 ≤ d < p`, there exists `H : ℝ → ℕ` such that for every
`ε ∈ (0, 1]`, `n ≥ 1`, polynomial `P : MvPolynomial (Fin n) (ZMod p)` of total degree `d`,
and nonzero frequency `s ≠ 0`, `ε ≤ ‖ZMod.polyBoxAvg Finset.univ s P‖` implies
`relPolyRank (d - 1) (Finset.univ : Set (ZMod p)) P ≤ H ε`. -/
theorem exists_fullEquidist_threshold {p : ℕ} [Fact p.Prime] {d : ℕ}
    (hd1 : 1 ≤ d) (hdp : d < p) :
    ∃ H : ℝ → ℕ, ∀ ε ∈ Set.Ioc (0 : ℝ) 1, ∀ (n : ℕ), 1 ≤ n →
      ∀ (P : MvPolynomial (Fin n) (ZMod p)), P.totalDegree = d → ∀ (s : ZMod p), s ≠ 0 →
        ε ≤ ‖ZMod.polyBoxAvg Finset.univ s P‖ →
          relPolyRank (d - 1) ((Finset.univ : Finset (ZMod p)) : Set (ZMod p)) P ≤ H ε := by
  have hhyp := highBiasRankHyp_univ (p := p) d hdp
  have hex (ε : ℝ) : ∃ N : ℕ, 0 < ε → ∀ (n : ℕ), 1 ≤ n →
      ∀ (P : MvPolynomial (Fin n) (ZMod p)), P.totalDegree ≤ d →
        ε ≤ ‖ZMod.polyBoxAvg Finset.univ 1 P‖ → polyRank (d - 1) P ≤ N := by
    by_cases hε : 0 < ε
    · obtain ⟨N, hN⟩ := hhyp d hd1 le_rfl ε hε
      exact ⟨N, fun _ ↦ hN⟩
    · exact ⟨0, fun h ↦ absurd h hε⟩
  choose H hH using hex
  refine ⟨H, fun ε hε n hn P hPdeg s hs hbias ↦ ?_⟩
  have havg_eq :
      ZMod.polyBoxAvg (Finset.univ : Finset (ZMod p)) s P =
        ZMod.polyBoxAvg (Finset.univ : Finset (ZMod p)) 1 (C s * P) := by
    simp [ZMod.polyBoxAvg_def]
  have hCs_deg : (C s * P).totalDegree ≤ d :=
    (totalDegree_mul _ _).trans (by simp [hPdeg])
  have hrk_Cs : polyRank (d - 1) (C s * P) ≤ H ε :=
    hH ε hε.1 n hn (C s * P) hCs_deg (havg_eq ▸ hbias)
  rw [polyRank_C_mul_eq (d - 1) hs P] at hrk_Cs
  exact (relPolyRank_le_polyRank (d - 1) _ P).trans hrk_Cs

end FullAlphabetDichotomy

end PaperLib.Combinatorics.PolynomialRank
