/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Set.Card

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Data.Fintype.Order
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FinCases

/-!
# Binomial-Weighted Tropical Polynomials and Tropical Descartes Bounds

This module defines the binomial-weighted tropical polynomial of a real univariate polynomial and
its corner locus (weighted tropical variety), establishes continuity, the active-index
characterization, finiteness, and corner-count bounds, proves the degree-`n` tropical corner-count
inequality `PaperLib.Polynomial.TropicalDescartesAt n` unconditionally for `deg ≤ 2` (with equality
and strict-inequality examples), and proves that `PaperLib.Polynomial.TropicalDescartesAt 10` (and
hence `∀ n, PaperLib.Polynomial.TropicalDescartesAt n`) fails in general, all under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Binomial-weighted tropical polynomial (`PaperLib.Polynomial.weightedTropicalPoly`)**: for
   `n : ℕ` and `P : ℝ[X]`, the piecewise-affine convex function
   `t ↦ ⨆ k : Fin (n + 1), (Real.log (P.coeff k) + (k : ℝ) * t + Real.log (n.choose k : ℝ))` and
   its global continuity (`PaperLib.Polynomial.continuous_weightedTropicalPoly`).
2. **Weighted tropical variety (`PaperLib.Polynomial.weightedTropicalVariety`)**: defined
   analytically as the set of real points where `PaperLib.Polynomial.weightedTropicalPoly n P`
   fails to be differentiable, characterized combinatorially as the locus where at least two
   tropical monomial terms simultaneously attain the maximum
   (`PaperLib.Polynomial.mem_weightedTropicalVariety_iff`), and proved finite of cardinality at most
   `n` (`PaperLib.Polynomial.finite_weightedTropicalVariety`,
   `PaperLib.Polynomial.ncard_weightedTropicalVariety_le`, and the sharper excluded-index bound
   `PaperLib.Polynomial.ncard_weightedTropicalVariety_le_of_not_attained`).
3. **Degree-`n` corner-count inequality (`PaperLib.Polynomial.TropicalDescartesAt`)**: the
   condition `P.roots.card ≤ (weightedTropicalVariety n P).ncard` for every degree-`n` polynomial
   `P : ℝ[X]` with strictly positive coefficients `P.coeff k` (`0 ≤ k ≤ n`).
4. **Low-degree validity (`deg ≤ 2`) and degree-`10` refutation**: unconditional proofs of
   `PaperLib.Polynomial.tropicalDescartesAt_zero`, `PaperLib.Polynomial.tropicalDescartesAt_one`,
   `PaperLib.Polynomial.tropicalDescartesAt_two`, and
   `PaperLib.Polynomial.tropicalDescartes_deg_le_two`, paired with equality examples `1 : ℝ[X]`,
   `X + 1 : ℝ[X]`, `(X + 1 : ℝ[X]) ^ 2` and strict-inequality example `X ^ 2 + X + 1 : ℝ[X]`,
   followed by the degree-`10` counterexample `(X + 1) ^ 8 * (50 * X ^ 2 - 77 * X + 50)` proving
   `PaperLib.Polynomial.not_tropicalDescartesAt_ten` and
   `PaperLib.Polynomial.not_forall_tropicalDescartesAt`.

## Main definitions

* `PaperLib.Polynomial.weightedTropicalPoly`: binomial-weighted tropical polynomial
  `t ↦ ⨆ k : Fin (n + 1), (Real.log (P.coeff k) + (k : ℝ) * t + Real.log (n.choose k : ℝ))`.
* `PaperLib.Polynomial.weightedTropicalVariety`: corner locus of `weightedTropicalPoly n P`
  defined as the non-differentiability locus on `ℝ`.
* `PaperLib.Polynomial.TropicalDescartesAt`: property asserting
  `P.roots.card ≤ (weightedTropicalVariety n P).ncard` for all degree-`n` real polynomials `P`
  with strictly positive coefficients.

## Main results

* `PaperLib.Polynomial.continuous_weightedTropicalPoly`: continuity of `weightedTropicalPoly n P`
  on `ℝ`.
* `PaperLib.Polynomial.mem_weightedTropicalVariety_iff`,
  `PaperLib.Polynomial.finite_weightedTropicalVariety`,
  `PaperLib.Polynomial.ncard_weightedTropicalVariety_le_of_not_attained`,
  `PaperLib.Polynomial.ncard_weightedTropicalVariety_le`: active-index characterization,
  finiteness, excluded-index bound, and upper bound `(weightedTropicalVariety n P).ncard ≤ n`.
* `PaperLib.Polynomial.weightedTropicalVariety_zero`,
  `PaperLib.Polynomial.ncard_weightedTropicalVariety_zero`,
  `PaperLib.Polynomial.weightedTropicalVariety_one`,
  `PaperLib.Polynomial.ncard_weightedTropicalVariety_one`,
  `PaperLib.Polynomial.ncard_weightedTropicalVariety_two_of_lt`: explicit corner-locus evaluations
  in degrees `0`, `1`, and `2`.
* `PaperLib.Polynomial.tropicalDescartesAt_zero`, `PaperLib.Polynomial.tropicalDescartesAt_one`,
  `PaperLib.Polynomial.tropicalDescartesAt_two`, `PaperLib.Polynomial.tropicalDescartes_deg_le_two`:
  unconditional low-degree cases (`deg ≤ 2`).
* `PaperLib.Polynomial.tropicalDescartes_one_poly`,
  `PaperLib.Polynomial.tropicalDescartes_X_add_one`,
  `PaperLib.Polynomial.tropicalDescartes_X_add_one_sq`,
  `PaperLib.Polynomial.tropicalDescartes_X_sq_add_X_add_one`: sharpness and strict-inequality
  examples in degrees `0`, `1`, and `2`.
* `PaperLib.Polynomial.not_tropicalDescartesAt_ten`,
  `PaperLib.Polynomial.not_forall_tropicalDescartesAt`: refutation of the binomial-weighted
  corner-count bound at degree `10`.

## References

* Jens Forsgård, Vladimir P. Kostov, and Boris Z. Shapiro (2015), *Could René Descartes have known
  this?*, Experiment. Math. **24**(4), 430–448, `doi:10.1080/10586458.2015.1030051`.
* Boris Shapiro (2015), *Problems with polynomials — the good, the bad, and the ugly*,
  Arnold Math. J. **1**(1), 91–99.
* Diane Maclagan and Bernd Sturmfels (2015), *Introduction to Tropical Geometry*, Graduate Studies
  in Mathematics **161**, American Mathematical Society, `doi:10.1090/gsm/161`.
* Jens Forsgård, Dmitry Novikov, and Boris Shapiro (2017), *A tropical analog of Descartes' rule
  of signs*, Int. Math. Res. Not. IMRN **2017**(12), 3726–3750.

## Tags

tropical geometry, Descartes rule of signs, real polynomial, convex piecewise-affine
-/

public section

namespace PaperLib.Polynomial

open Filter Set Topology _root_.Polynomial

/-! ### 1. Binomial-Weighted Tropical Polynomial and Corner Locus -/

private noncomputable def tropTerm (n : ℕ) (P : ℝ[X]) (t : ℝ) (k : Fin (n + 1)) : ℝ :=
  Real.log (P.coeff k) + (k : ℝ) * t + Real.log (n.choose k : ℝ)

/-- The binomial-weighted tropical polynomial
$f_{\mathrm{trop}}(P)(t) = \max_{0 \le k \le n} (\log a_k + k t + \log \binom{n}{k})$ associated
with degree parameter `n : ℕ` and polynomial `P : ℝ[X]`. -/
@[expose] noncomputable def weightedTropicalPoly (n : ℕ) (P : ℝ[X]) (t : ℝ) : ℝ :=
  ⨆ k : Fin (n + 1), (Real.log (P.coeff k) + (k : ℝ) * t + Real.log (n.choose k : ℝ))

/-- Pointwise evaluation formula for `PaperLib.Polynomial.weightedTropicalPoly`. -/
theorem weightedTropicalPoly_apply (n : ℕ) (P : ℝ[X]) (t : ℝ) :
    weightedTropicalPoly n P t =
      ⨆ k : Fin (n + 1), (Real.log (P.coeff k) + (k : ℝ) * t + Real.log (n.choose k : ℝ)) := by
  rfl

private theorem tropTerm_le_weightedTropicalPoly (n : ℕ) (P : ℝ[X]) (t : ℝ) (k : Fin (n + 1)) :
    tropTerm n P t k ≤ weightedTropicalPoly n P t :=
  le_ciSup (Finite.bddAbove_range _) k

private theorem continuous_tropTerm (n : ℕ) (P : ℝ[X]) (k : Fin (n + 1)) :
    Continuous fun t : ℝ ↦ tropTerm n P t k := by
  dsimp only [tropTerm]
  exact (continuous_const.add (continuous_const.mul continuous_id)).add continuous_const

private theorem hasDerivAt_tropTerm (n : ℕ) (P : ℝ[X]) (k : Fin (n + 1)) (t : ℝ) :
    HasDerivAt (fun s ↦ tropTerm n P s k) (k : ℝ) t := by
  simpa [tropTerm, add_assoc] using
    (((hasDerivAt_id t).const_mul (k : ℝ)).const_add (Real.log (P.coeff k))).add_const
      (Real.log (n.choose k : ℝ))

/-- The binomial-weighted tropical polynomial `PaperLib.Polynomial.weightedTropicalPoly n P` is
continuous on `ℝ` for every `n : ℕ` and `P : ℝ[X]`. -/
@[fun_prop]
theorem continuous_weightedTropicalPoly (n : ℕ) (P : ℝ[X]) :
    Continuous (weightedTropicalPoly n P) := by
  have heq : weightedTropicalPoly n P =
      Finset.univ.sup' Finset.univ_nonempty (fun k : Fin (n + 1) ↦ fun t ↦ tropTerm n P t k) := by
    ext t
    rw [Finset.sup'_apply]
    exact le_antisymm
      (ciSup_le fun k ↦ Finset.le_sup' (fun i : Fin (n + 1) ↦ tropTerm n P t i)
        (Finset.mem_univ k))
      (Finset.sup'_le _ _ fun k _ ↦ tropTerm_le_weightedTropicalPoly n P t k)
  rw [heq]
  exact Continuous.finset_sup' Finset.univ_nonempty fun k _ ↦ continuous_tropTerm n P k

/-- The **weighted tropical variety** (corner locus) of
`PaperLib.Polynomial.weightedTropicalPoly n P`, defined as the set of real points `t : ℝ` at which
`PaperLib.Polynomial.weightedTropicalPoly n P` is not differentiable. -/
@[expose] def weightedTropicalVariety (n : ℕ) (P : ℝ[X]) : Set ℝ :=
  { t | ¬ DifferentiableAt ℝ (weightedTropicalPoly n P) t }

/-- Membership in `PaperLib.Polynomial.weightedTropicalVariety n P` is equivalent to
non-differentiability of `PaperLib.Polynomial.weightedTropicalPoly n P` at `t`. -/
@[simp, grind =]
theorem mem_weightedTropicalVariety_iff_not_differentiableAt {n : ℕ} {P : ℝ[X]} {t : ℝ} :
    t ∈ weightedTropicalVariety n P ↔ ¬ DifferentiableAt ℝ (weightedTropicalPoly n P) t := by
  rfl

private noncomputable def activeTropIndices (n : ℕ) (P : ℝ[X]) (t : ℝ) : Finset (Fin (n + 1)) :=
  Finset.univ.filter fun k ↦ tropTerm n P t k = weightedTropicalPoly n P t

private theorem mem_activeTropIndices_iff {n : ℕ} {P : ℝ[X]} {t : ℝ} {k : Fin (n + 1)} :
    k ∈ activeTropIndices n P t ↔ tropTerm n P t k = weightedTropicalPoly n P t := by
  simp [activeTropIndices]

private theorem nonempty_activeTropIndices (n : ℕ) (P : ℝ[X]) (t : ℝ) :
    (activeTropIndices n P t).Nonempty := by
  obtain ⟨k, hk⟩ := exists_eq_ciSup_of_finite (f := fun k : Fin (n + 1) ↦ tropTerm n P t k)
  exact ⟨k, mem_activeTropIndices_iff.mpr hk⟩

private theorem card_activeTropIndices_eq_card_filter (n : ℕ) (P : ℝ[X]) (t : ℝ) :
    (Finset.univ.filter fun k : Fin (n + 1) ↦
      Real.log (P.coeff k) + (k : ℝ) * t + Real.log (n.choose k : ℝ) =
        weightedTropicalPoly n P t).card = (activeTropIndices n P t).card :=
  rfl

private theorem min'_lt_max'_of_two_le {n : ℕ} {P : ℝ[X]} {t : ℝ}
    (hne : (activeTropIndices n P t).Nonempty) (hcard : 2 ≤ (activeTropIndices n P t).card) :
    (activeTropIndices n P t).min' hne < (activeTropIndices n P t).max' hne := by
  by_contra! hle
  have hsub : activeTropIndices n P t ⊆ {(activeTropIndices n P t).min' hne} := fun k hk ↦ by
    rw [Finset.mem_singleton]
    exact le_antisymm ((Finset.le_max' _ _ hk).trans hle) (Finset.min'_le _ _ hk)
  have := (Finset.card_le_card hsub).trans_eq (Finset.card_singleton _)
  omega

/-- Combinatorial characterization of the corner locus: `t : ℝ` lies in
`PaperLib.Polynomial.weightedTropicalVariety n P` if and only if at least two indices
`k : Fin (n + 1)` simultaneously attain the maximum
`PaperLib.Polynomial.weightedTropicalPoly n P t`. -/
theorem mem_weightedTropicalVariety_iff {n : ℕ} {P : ℝ[X]} {t : ℝ} :
    t ∈ weightedTropicalVariety n P ↔
      2 ≤ (Finset.univ.filter fun k : Fin (n + 1) ↦
        Real.log (P.coeff k) + (k : ℝ) * t + Real.log (n.choose k : ℝ) =
          weightedTropicalPoly n P t).card := by
  rw [mem_weightedTropicalVariety_iff_not_differentiableAt, card_activeTropIndices_eq_card_filter]
  have hne := nonempty_activeTropIndices n P t
  constructor
  · intro hndiff
    by_contra! hlt
    have hcard : (activeTropIndices n P t).card = 1 :=
      le_antisymm (Nat.lt_succ_iff.mp hlt) (Finset.Nonempty.card_pos hne)
    obtain ⟨k₀, hk₀⟩ := Finset.card_eq_one.mp hcard
    have hk₀_eq : tropTerm n P t k₀ = weightedTropicalPoly n P t :=
      mem_activeTropIndices_iff.mp (hk₀ ▸ Finset.mem_singleton_self k₀)
    have hlt_other : ∀ k : Fin (n + 1), k ≠ k₀ → tropTerm n P t k < tropTerm n P t k₀ := by
      intro k hne_k
      refine lt_of_le_of_ne ((tropTerm_le_weightedTropicalPoly n P t k).trans_eq hk₀_eq.symm) ?_
      intro heq
      have hm : k ∈ activeTropIndices n P t := mem_activeTropIndices_iff.mpr (heq.trans hk₀_eq)
      rw [hk₀, Finset.mem_singleton] at hm
      exact hne_k hm
    have hev : ∀ᶠ s in 𝓝 t, ∀ k : Fin (n + 1), tropTerm n P s k ≤ tropTerm n P s k₀ := by
      rw [Filter.eventually_all]
      intro k
      rcases eq_or_ne k k₀ with rfl | hne_k
      · exact Filter.Eventually.of_forall fun _ ↦ le_rfl
      · exact eventually_nhds_iff.mpr ⟨_, fun _ hs ↦ le_of_lt hs,
          isOpen_lt (continuous_tropTerm n P k) (continuous_tropTerm n P k₀), hlt_other k hne_k⟩
    have heq : weightedTropicalPoly n P =ᶠ[𝓝 t] fun s ↦ tropTerm n P s k₀ :=
      hev.mono fun s hs ↦ le_antisymm
        (ciSup_le fun k ↦ hs k) (tropTerm_le_weightedTropicalPoly n P s k₀)
    exact hndiff ((hasDerivAt_tropTerm n P k₀ t).differentiableAt.congr_of_eventuallyEq heq)
  · intro hcard hdiff
    set kmin := (activeTropIndices n P t).min' hne
    set kmax := (activeTropIndices n P t).max' hne
    have hlt_min_max := min'_lt_max'_of_two_le hne hcard
    have hkmin_eq := mem_activeTropIndices_iff.mp (Finset.min'_mem _ hne)
    have hkmax_eq := mem_activeTropIndices_iff.mp (Finset.max'_mem _ hne)
    have hd := hdiff.hasDerivAt
    have hright : (kmax : ℝ) ≤ deriv (weightedTropicalPoly n P) t := by
      refine ge_of_tendsto hd.tendsto_slope_zero_right
        (eventually_nhdsWithin_iff.mpr (Filter.Eventually.of_forall fun h (hh : 0 < h) ↦ ?_))
      have hterm := tropTerm_le_weightedTropicalPoly n P (t + h) kmax
      have hdiff_eq : tropTerm n P (t + h) kmax - tropTerm n P t kmax = (kmax : ℝ) * h := by
        simp only [tropTerm]; ring
      rw [smul_eq_mul, ← hkmax_eq]
      have h1 : (kmax : ℝ) * h ≤ weightedTropicalPoly n P (t + h) - tropTerm n P t kmax := by
        linarith
      calc (kmax : ℝ) = h⁻¹ * ((kmax : ℝ) * h) := by field_simp [hh.ne']
        _ ≤ h⁻¹ * (weightedTropicalPoly n P (t + h) - tropTerm n P t kmax) := by gcongr
    have hleft : deriv (weightedTropicalPoly n P) t ≤ (kmin : ℝ) := by
      refine le_of_tendsto hd.tendsto_slope_zero_left
        (eventually_nhdsWithin_iff.mpr (Filter.Eventually.of_forall fun h (hh : h < 0) ↦ ?_))
      have hterm := tropTerm_le_weightedTropicalPoly n P (t + h) kmin
      have hdiff_eq : tropTerm n P (t + h) kmin - tropTerm n P t kmin = (kmin : ℝ) * h := by
        simp only [tropTerm]; ring
      rw [smul_eq_mul, ← hkmin_eq]
      have h1 : (kmin : ℝ) * h ≤ weightedTropicalPoly n P (t + h) - tropTerm n P t kmin := by
        linarith
      calc h⁻¹ * (weightedTropicalPoly n P (t + h) - tropTerm n P t kmin)
          ≤ h⁻¹ * ((kmin : ℝ) * h) := mul_le_mul_of_nonpos_left h1 (inv_nonpos.mpr hh.le)
        _ = (kmin : ℝ) := by field_simp [hh.ne]
    have hk_real : ((kmin : ℕ) : ℝ) < ((kmax : ℕ) : ℝ) := Nat.cast_lt.mpr hlt_min_max
    linarith

private noncomputable def tropMaxIndex (n : ℕ) (P : ℝ[X]) (t : ℝ) : ℕ :=
  ((activeTropIndices n P t).max' (nonempty_activeTropIndices n P t) : ℕ)

private theorem tropMaxIndex_mem_Icc {n : ℕ} {P : ℝ[X]} {t : ℝ}
    (ht : t ∈ weightedTropicalVariety n P) : tropMaxIndex n P t ∈ Set.Icc 1 n := by
  have hcard : 2 ≤ (activeTropIndices n P t).card := by
    rw [mem_weightedTropicalVariety_iff, card_activeTropIndices_eq_card_filter] at ht
    exact ht
  have hne := nonempty_activeTropIndices n P t
  exact ⟨Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) (min'_lt_max'_of_two_le hne hcard)),
    Nat.lt_succ_iff.mp ((activeTropIndices n P t).max' hne).isLt⟩

private theorem strictMonoOn_tropMaxIndex (n : ℕ) (P : ℝ[X]) :
    StrictMonoOn (tropMaxIndex n P) (weightedTropicalVariety n P) := by
  intro t₁ _ht₁ t₂ ht₂ hlt
  have hcard₂ : 2 ≤ (activeTropIndices n P t₂).card := by
    rw [mem_weightedTropicalVariety_iff, card_activeTropIndices_eq_card_filter] at ht₂
    exact ht₂
  have hne₁ := nonempty_activeTropIndices n P t₁
  have hne₂ := nonempty_activeTropIndices n P t₂
  set j₁ := (activeTropIndices n P t₁).max' hne₁
  set kmin₂ := (activeTropIndices n P t₂).min' hne₂
  have h1 : tropTerm n P t₁ kmin₂ ≤ tropTerm n P t₁ j₁ := by
    rw [mem_activeTropIndices_iff.mp (Finset.max'_mem _ hne₁)]
    exact tropTerm_le_weightedTropicalPoly n P t₁ kmin₂
  have h2 : tropTerm n P t₂ j₁ ≤ tropTerm n P t₂ kmin₂ := by
    rw [mem_activeTropIndices_iff.mp (Finset.min'_mem _ hne₂)]
    exact tropTerm_le_weightedTropicalPoly n P t₂ j₁
  have hmul : 0 ≤ ((kmin₂ : ℝ) - (j₁ : ℝ)) * (t₂ - t₁) := by
    simp only [tropTerm] at h1 h2; linarith
  have hle : (j₁ : ℝ) ≤ (kmin₂ : ℝ) := by nlinarith [sub_pos.mpr hlt]
  exact lt_of_le_of_lt (Fin.mk_le_mk.mpr (Nat.cast_le.mp hle)) (min'_lt_max'_of_two_le hne₂ hcard₂)

/-- The weighted tropical variety `PaperLib.Polynomial.weightedTropicalVariety n P` is finite for
every `n : ℕ` and `P : ℝ[X]`. -/
theorem finite_weightedTropicalVariety (n : ℕ) (P : ℝ[X]) :
    (weightedTropicalVariety n P).Finite :=
  (Set.finite_Icc 1 n).of_injOn (fun _ ht ↦ tropMaxIndex_mem_Icc ht)
    (strictMonoOn_tropMaxIndex n P).injOn

/-- If none of the indices in `S : Finset (Fin (n + 1))` attains the maximum
`PaperLib.Polynomial.weightedTropicalPoly n P t` at any corner
`t ∈ PaperLib.Polynomial.weightedTropicalVariety n P`, then the corner count is bounded by
`((Finset.Icc 1 n) \ (S.image Fin.val)).card`. -/
theorem ncard_weightedTropicalVariety_le_of_not_attained {n : ℕ} {P : ℝ[X]}
    (S : Finset (Fin (n + 1)))
    (hmiss : ∀ t ∈ weightedTropicalVariety n P, ∀ k ∈ S,
      Real.log (P.coeff k) + (k : ℝ) * t + Real.log (n.choose k : ℝ) ≠
        weightedTropicalPoly n P t) :
    (weightedTropicalVariety n P).ncard ≤ ((Finset.Icc 1 n) \ (S.image Fin.val)).card := by
  let T : Finset ℕ := Finset.Icc 1 n \ S.image Fin.val
  have hmaps : ∀ t ∈ weightedTropicalVariety n P, tropMaxIndex n P t ∈ (T : Set ℕ) := by
    intro t ht
    have hmem : tropMaxIndex n P t ∈ Finset.Icc 1 n :=
      Finset.mem_Icc.mpr (Set.mem_Icc.mp (tropMaxIndex_mem_Icc ht))
    refine Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨hmem, fun himg ↦ ?_⟩)
    rw [Finset.mem_image] at himg
    rcases himg with ⟨k, hkS, hkval⟩
    have hmax_mem := Finset.max'_mem (activeTropIndices n P t) (nonempty_activeTropIndices n P t)
    have hmax_eq : (activeTropIndices n P t).max' (nonempty_activeTropIndices n P t) = k :=
      Fin.ext hkval.symm
    have hk_act : k ∈ activeTropIndices n P t := hmax_eq ▸ hmax_mem
    exact hmiss t ht k hkS (mem_activeTropIndices_iff.mp hk_act)
  have hle := Set.ncard_le_ncard_of_injOn (tropMaxIndex n P) hmaps
    (strictMonoOn_tropMaxIndex n P).injOn T.finite_toSet
  simpa only [Set.ncard_coe_finset] using hle

/-- The weighted tropical variety `PaperLib.Polynomial.weightedTropicalVariety n P` contains at
most `n` corners for every `n : ℕ` and `P : ℝ[X]`. -/
theorem ncard_weightedTropicalVariety_le (n : ℕ) (P : ℝ[X]) :
    (weightedTropicalVariety n P).ncard ≤ n := by
  simpa [Nat.card_Icc] using ncard_weightedTropicalVariety_le_of_not_attained (n := n) (P := P) ∅
    fun _ _ k hk ↦ (Finset.notMem_empty k hk).elim

private theorem mem_weightedTropicalVariety_of_pair_eq {n : ℕ} {P : ℝ[X]} {t : ℝ}
    {i j : Fin (n + 1)} (hij : i ≠ j) {v : ℝ}
    (hi : tropTerm n P t i = v) (hj : tropTerm n P t j = v)
    (hle : ∀ k : Fin (n + 1), tropTerm n P t k ≤ v) :
    t ∈ weightedTropicalVariety n P := by
  have hw : weightedTropicalPoly n P t = v :=
    le_antisymm (ciSup_le hle) (hi.symm.le.trans (tropTerm_le_weightedTropicalPoly n P t i))
  rw [mem_weightedTropicalVariety_iff, card_activeTropIndices_eq_card_filter]
  have hsub : ({i, j} : Finset (Fin (n + 1))) ⊆ activeTropIndices n P t := fun k hk ↦ by
    rw [mem_activeTropIndices_iff, hw]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl <;> assumption
  exact (Finset.card_pair hij).symm.le.trans (Finset.card_le_card hsub)

/-- In degree `n = 0`, `PaperLib.Polynomial.weightedTropicalPoly 0 P` is constant and its corner
locus is empty. -/
@[simp]
theorem weightedTropicalVariety_zero (P : ℝ[X]) : weightedTropicalVariety 0 P = ∅ := by
  have h0 : (weightedTropicalVariety 0 P).ncard = 0 :=
    Nat.le_zero.mp (ncard_weightedTropicalVariety_le 0 P)
  exact (Set.ncard_eq_zero (hs := finite_weightedTropicalVariety 0 P)).mp h0

/-- In degree `n = 0`, `PaperLib.Polynomial.weightedTropicalVariety 0 P` has cardinality `0`. -/
theorem ncard_weightedTropicalVariety_zero (P : ℝ[X]) :
    (weightedTropicalVariety 0 P).ncard = 0 := by
  simp

/-- In degree `n = 1`, `PaperLib.Polynomial.weightedTropicalVariety 1 P` consists of the unique
point `Real.log (P.coeff 0) - Real.log (P.coeff 1)` where the two affine branches meet. -/
theorem weightedTropicalVariety_one (P : ℝ[X]) :
    weightedTropicalVariety 1 P = {Real.log (P.coeff 0) - Real.log (P.coeff 1)} := by
  let t₀ : ℝ := Real.log (P.coeff 0) - Real.log (P.coeff 1)
  have ht₀_mem : t₀ ∈ weightedTropicalVariety 1 P := by
    have h0 : tropTerm 1 P t₀ 0 = Real.log (P.coeff 0) := by simp [tropTerm]
    have h1 : tropTerm 1 P t₀ 1 = Real.log (P.coeff 0) := by simp [tropTerm, t₀]
    refine mem_weightedTropicalVariety_of_pair_eq (i := 0) (j := 1) (by decide) h0 h1 fun k ↦ ?_
    fin_cases k <;> [exact h0.le; exact h1.le]
  ext s
  simp only [Set.mem_singleton_iff]
  refine ⟨fun hs ↦ ?_, fun hs ↦ hs ▸ ht₀_mem⟩
  by_contra hne
  have hsub : ({s, t₀} : Set ℝ) ⊆ weightedTropicalVariety 1 P := by
    rintro x (rfl | rfl) <;> assumption
  have h2 : 2 ≤ (weightedTropicalVariety 1 P).ncard :=
    (Set.ncard_pair hne).symm.le.trans
      (Set.ncard_le_ncard hsub (finite_weightedTropicalVariety 1 P))
  have h1 := ncard_weightedTropicalVariety_le 1 P
  omega

/-- In degree `n = 1`, `PaperLib.Polynomial.weightedTropicalVariety 1 P` has cardinality `1`. -/
@[simp]
theorem ncard_weightedTropicalVariety_one (P : ℝ[X]) :
    (weightedTropicalVariety 1 P).ncard = 1 := by
  rw [weightedTropicalVariety_one, Set.ncard_singleton]

/-- In degree `n = 2`, if `P` has positive coefficients `P.coeff 0`, `P.coeff 1`, `P.coeff 2`
satisfying `P.coeff 0 * P.coeff 2 < 4 * P.coeff 1 ^ 2`, then
`PaperLib.Polynomial.weightedTropicalVariety 2 P` has exact cardinality `2`. -/
theorem ncard_weightedTropicalVariety_two_of_lt {P : ℝ[X]}
    (ha0 : 0 < P.coeff 0) (ha1 : 0 < P.coeff 1) (ha2 : 0 < P.coeff 2)
    (hstrict : P.coeff 0 * P.coeff 2 < 4 * P.coeff 1 ^ 2) :
    (weightedTropicalVariety 2 P).ncard = 2 := by
  let t₁ : ℝ := Real.log (P.coeff 0 / (2 * P.coeff 1))
  let t₂ : ℝ := Real.log (2 * P.coeff 1 / P.coeff 2)
  have ht₁_lt : t₁ < t₂ := Real.log_lt_log (by positivity)
    ((div_lt_div_iff₀ (by positivity) (by positivity)).mpr (by linarith))
  have hterm_calc (k : Fin 3) (t : ℝ) : tropTerm 2 P t k = match k with
      | 0 => Real.log (P.coeff 0)
      | 1 => Real.log (2 * P.coeff 1) + t
      | 2 => Real.log (P.coeff 2) + 2 * t := by
    fin_cases k
    · simp [tropTerm]
    · simp only [tropTerm, Nat.cast_one, one_mul, Nat.choose_one_right, Nat.cast_ofNat,
        Real.log_mul two_ne_zero ha1.ne']
      ring
    · simp [tropTerm]
  have ht₁_mem : t₁ ∈ weightedTropicalVariety 2 P := by
    have h01 : Real.log (2 * P.coeff 1) + t₁ = Real.log (P.coeff 0) := by
      dsimp [t₁]; rw [Real.log_div ha0.ne' (by positivity)]; ring
    have h20 : Real.log (P.coeff 2) + 2 * t₁ < Real.log (P.coeff 0) := by
      dsimp [t₁]
      rw [show (2 : ℝ) * Real.log (P.coeff 0 / (2 * P.coeff 1)) =
        ((2 : ℕ) : ℝ) * Real.log (P.coeff 0 / (2 * P.coeff 1)) by norm_num, ← Real.log_pow,
        ← Real.log_mul ha2.ne' (by positivity)]
      exact Real.log_lt_log (by positivity)
        (by rw [div_pow, mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith)
    refine mem_weightedTropicalVariety_of_pair_eq (i := 0) (j := 1) (by decide)
      (hterm_calc 0 t₁) (by rw [hterm_calc 1 t₁]; exact h01) fun k ↦ ?_
    rw [hterm_calc k t₁]
    fin_cases k <;> [exact le_rfl; exact h01.le; exact h20.le]
  have ht₂_mem : t₂ ∈ weightedTropicalVariety 2 P := by
    have h12 : Real.log (2 * P.coeff 1) + t₂ = Real.log (P.coeff 2) + 2 * t₂ := by
      dsimp [t₂]; rw [Real.log_div (by positivity) ha2.ne']; ring
    have h02 : Real.log (P.coeff 0) < Real.log (P.coeff 2) + 2 * t₂ := by
      dsimp [t₂]
      rw [show (2 : ℝ) * Real.log (2 * P.coeff 1 / P.coeff 2) =
        ((2 : ℕ) : ℝ) * Real.log (2 * P.coeff 1 / P.coeff 2) by norm_num, ← Real.log_pow,
        ← Real.log_mul ha2.ne' (by positivity)]
      exact Real.log_lt_log ha0
        (by rw [div_pow, mul_div_assoc', lt_div_iff₀ (by positivity)]; nlinarith)
    refine mem_weightedTropicalVariety_of_pair_eq (i := 1) (j := 2) (by decide)
      (by rw [hterm_calc 1 t₂]; exact h12) (hterm_calc 2 t₂) fun k ↦ ?_
    rw [hterm_calc k t₂]
    fin_cases k <;> [exact h02.le; exact h12.le; exact le_rfl]
  have hsub : ({t₁, t₂} : Set ℝ) ⊆ weightedTropicalVariety 2 P := by
    rintro x (rfl | rfl) <;> assumption
  have hge : 2 ≤ (weightedTropicalVariety 2 P).ncard :=
    (Set.ncard_pair ht₁_lt.ne).symm.le.trans
      (Set.ncard_le_ncard hsub (finite_weightedTropicalVariety 2 P))
  exact le_antisymm (ncard_weightedTropicalVariety_le 2 P) hge

/-! ### 2. Degree-`n` Weighted Tropical Descartes Property -/

/-- The **degree-`n` weighted tropical Descartes property**: for every real polynomial `P : ℝ[X]`
of natural degree `n` whose coefficients `P.coeff k` (`0 ≤ k ≤ n`) are strictly positive, the
number of real roots of `P` counted with multiplicity (`P.roots.card`) does not exceed the number
of corners `(weightedTropicalVariety n P).ncard` of
`PaperLib.Polynomial.weightedTropicalPoly n P`. -/
@[expose] def TropicalDescartesAt (n : ℕ) : Prop :=
  ∀ P : ℝ[X], P.natDegree = n → (∀ k ≤ n, 0 < P.coeff k) →
    P.roots.card ≤ (weightedTropicalVariety n P).ncard

/-- Unfolding characterization of `PaperLib.Polynomial.TropicalDescartesAt`. -/
theorem tropicalDescartesAt_iff (n : ℕ) :
    TropicalDescartesAt n ↔
      ∀ P : ℝ[X], P.natDegree = n → (∀ k ≤ n, 0 < P.coeff k) →
        P.roots.card ≤ (weightedTropicalVariety n P).ncard := by
  rfl

/-! ### 3. Unconditional Low-Degree Cases (`deg ≤ 2`), Examples, and Degree-`10` Refutation -/

/-- `PaperLib.Polynomial.TropicalDescartesAt 0` holds unconditionally: a degree-`0` polynomial has
`0` real roots. -/
theorem tropicalDescartesAt_zero : TropicalDescartesAt 0 := by
  intro P hdeg _
  have hle : P.roots.card ≤ 0 := hdeg ▸ _root_.Polynomial.card_roots' P
  omega

/-- `PaperLib.Polynomial.TropicalDescartesAt 1` holds unconditionally: every degree-`1` polynomial
has at most `1` real root and `PaperLib.Polynomial.weightedTropicalVariety 1 P` has exact
cardinality `1`. -/
theorem tropicalDescartesAt_one : TropicalDescartesAt 1 := by
  intro P hdeg _
  rw [ncard_weightedTropicalVariety_one]
  exact hdeg ▸ _root_.Polynomial.card_roots' P

/-- `PaperLib.Polynomial.TropicalDescartesAt 2` holds unconditionally: if a positive-coefficient
quadratic polynomial has at least one real root, its discriminant is nonnegative, forcing
`P.coeff 0 * P.coeff 2 ≤ P.coeff 1 ^ 2 / 4 < 4 * P.coeff 1 ^ 2` and hence `2` distinct tropical
corners. -/
theorem tropicalDescartesAt_two : TropicalDescartesAt 2 := by
  intro P hdeg hpos
  by_cases hzero : P.roots.card = 0
  · omega
  have hroots_ne : P.roots ≠ 0 := fun h0 ↦ hzero (by simp [h0])
  obtain ⟨r, hr⟩ := Multiset.exists_mem_of_ne_zero hroots_ne
  have ha0 : 0 < P.coeff 0 := hpos 0 (by omega)
  have ha1 : 0 < P.coeff 1 := hpos 1 (by omega)
  have ha2 : 0 < P.coeff 2 := hpos 2 (by omega)
  have hne_zero : P ≠ 0 := by
    rintro rfl
    simp at ha0
  have heval : P.coeff 2 * r ^ 2 + P.coeff 1 * r + P.coeff 0 = 0 := by
    have h := ((mem_roots hne_zero).mp hr).eq_zero
    rw [eval_eq_sum_range' (Nat.lt_succ_of_le hdeg.le), Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one] at h
    linarith [pow_zero r, pow_one r]
  have hdisc : 4 * P.coeff 0 * P.coeff 2 ≤ P.coeff 1 ^ 2 := by
    have hsq : (2 * P.coeff 2 * r + P.coeff 1) ^ 2 =
        P.coeff 1 ^ 2 - 4 * P.coeff 0 * P.coeff 2 := by
      linear_combination 4 * P.coeff 2 * heval
    nlinarith [sq_nonneg (2 * P.coeff 2 * r + P.coeff 1)]
  have hstrict : P.coeff 0 * P.coeff 2 < 4 * P.coeff 1 ^ 2 := by nlinarith
  rw [ncard_weightedTropicalVariety_two_of_lt ha0 ha1 ha2 hstrict]
  exact hdeg ▸ _root_.Polynomial.card_roots' P

/-- `PaperLib.Polynomial.TropicalDescartesAt n` holds unconditionally for all degrees `n ≤ 2`. -/
theorem tropicalDescartes_deg_le_two {n : ℕ} (hn : n ≤ 2) : TropicalDescartesAt n := by
  rcases (show n = 0 ∨ n = 1 ∨ n = 2 by omega) with rfl | rfl | rfl
  · exact tropicalDescartesAt_zero
  · exact tropicalDescartesAt_one
  · exact tropicalDescartesAt_two

/-- Degree-`0` equality example `1 : ℝ[X]`: positive constant term, `0` real roots, and `0`
weighted tropical corners. -/
theorem tropicalDescartes_one_poly :
    (1 : ℝ[X]).natDegree = 0 ∧
      (∀ k ≤ 0, 0 < (1 : ℝ[X]).coeff k) ∧
      (1 : ℝ[X]).roots.card = 0 ∧
      (weightedTropicalVariety 0 1).ncard = 0 := by
  refine ⟨natDegree_one, fun k hk ↦ ?_, by simp, ncard_weightedTropicalVariety_zero 1⟩
  obtain rfl : k = 0 := by omega
  simp

/-- Degree-`1` equality example `X + 1 : ℝ[X]`: positive coefficients, `1` real root (`-1`), and
`1` weighted tropical corner (`0`). -/
theorem tropicalDescartes_X_add_one :
    (X + 1 : ℝ[X]).natDegree = 1 ∧
      (∀ k ≤ 1, 0 < (X + 1 : ℝ[X]).coeff k) ∧
      (X + 1 : ℝ[X]).roots.card = 1 ∧
      (weightedTropicalVariety 1 (X + 1)).ncard = 1 := by
  have hX1c : (X + 1 : ℝ[X]) = X + C 1 := by simp only [map_one]
  have hdeg : (X + 1 : ℝ[X]).natDegree = 1 := by rw [hX1c, natDegree_X_add_C]
  have hpos : ∀ k ≤ 1, 0 < (X + 1 : ℝ[X]).coeff k := fun k hk ↦ by
    rw [hX1c]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl | rfl <;>
      simp [coeff_X, coeff_one]
  have hroots : (X + 1 : ℝ[X]).roots.card = 1 := by
    have hX1 : (X + 1 : ℝ[X]) = X - C (-1 : ℝ) := by
      simp only [map_neg, map_one, sub_neg_eq_add]
    rw [hX1, roots_X_sub_C, Multiset.card_singleton]
  exact ⟨hdeg, hpos, hroots, ncard_weightedTropicalVariety_one (X + 1)⟩

/-- Degree-`2` equality example `(X + 1 : ℝ[X]) ^ 2`: positive coefficients `(1, 2, 1)`, `2` real
roots counted with multiplicity, and `2` weighted tropical corners (`-log 4` and `log 4`). -/
theorem tropicalDescartes_X_add_one_sq :
    ((X + 1 : ℝ[X]) ^ 2).natDegree = 2 ∧
      (∀ k ≤ 2, 0 < ((X + 1 : ℝ[X]) ^ 2).coeff k) ∧
      ((X + 1 : ℝ[X]) ^ 2).roots.card = 2 ∧
      (weightedTropicalVariety 2 ((X + 1) ^ 2)).ncard = 2 := by
  have hsq : (X + 1 : ℝ[X]) ^ 2 = C 1 * X ^ 2 + C 2 * X + C 1 := by
    simp only [map_ofNat, map_one]; ring
  have hdeg : ((X + 1 : ℝ[X]) ^ 2).natDegree = 2 := by
    rw [natDegree_pow, show (X + 1 : ℝ[X]) = X + C 1 by simp only [map_one], natDegree_X_add_C]
  have hpos : ∀ k ≤ 2, 0 < ((X + 1 : ℝ[X]) ^ 2).coeff k := fun k hk ↦ by
    rw [hsq]
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl <;>
      · simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]; norm_num
  have hroots : ((X + 1 : ℝ[X]) ^ 2).roots.card = 2 := by
    have hX1 : (X + 1 : ℝ[X]) = X - C (-1 : ℝ) := by
      simp only [map_neg, map_one, sub_neg_eq_add]
    rw [hX1, roots_pow, roots_X_sub_C, Multiset.card_nsmul, Multiset.card_singleton]
  have hcorners : (weightedTropicalVariety 2 ((X + 1) ^ 2)).ncard = 2 := by
    refine ncard_weightedTropicalVariety_two_of_lt
      (hpos 0 (by omega)) (hpos 1 (by omega)) (hpos 2 (by omega)) ?_
    rw [hsq]
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
    norm_num
  exact ⟨hdeg, hpos, hroots, hcorners⟩

/-- Degree-`2` strict-inequality example `X ^ 2 + X + 1 : ℝ[X]`: strictly positive coefficients
`(1, 1, 1)`, `0` real roots, and `2` weighted tropical corners (`-log 2` and `log 2`), showing
that strict inequality `P.roots.card < (weightedTropicalVariety n P).ncard` can occur. -/
theorem tropicalDescartes_X_sq_add_X_add_one :
    (X ^ 2 + X + 1 : ℝ[X]).natDegree = 2 ∧
      (∀ k ≤ 2, 0 < (X ^ 2 + X + 1 : ℝ[X]).coeff k) ∧
      (X ^ 2 + X + 1 : ℝ[X]).roots.card = 0 ∧
      (weightedTropicalVariety 2 (X ^ 2 + X + 1)).ncard = 2 := by
  let Q : ℝ[X] := X ^ 2 + X + 1
  have hle : Q.natDegree ≤ 2 := by
    refine (natDegree_add_le _ _).trans (max_le ?_ (by simp))
    exact (natDegree_add_le _ _).trans
      (max_le (natDegree_X_pow_le 2) (natDegree_X_le.trans (by omega)))
  have hc2 : Q.coeff 2 = 1 := by
    simp [Q, coeff_X_pow, coeff_X, coeff_one]
  have hdeg : Q.natDegree = 2 :=
    natDegree_eq_of_le_of_coeff_ne_zero hle (by rw [hc2]; exact one_ne_zero)
  have hpos : ∀ k ≤ 2, 0 < Q.coeff k := fun k hk ↦ by
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl <;>
      · simp [Q, coeff_X_pow, coeff_X, coeff_one]
  have hne_zero : Q ≠ 0 := by
    intro h0
    have ha0 := hpos 0 (by omega)
    simp [h0] at ha0
  have hroots : Q.roots.card = 0 := by
    suffices h0 : Q.roots = 0 by simp [h0]
    refine Multiset.eq_zero_iff_forall_notMem.mpr fun r hr ↦ ?_
    have heval : r ^ 2 + r + 1 = 0 := by
      simpa [Q] using ((mem_roots hne_zero).mp hr).eq_zero
    nlinarith [sq_nonneg (r + 1 / 2)]
  have hcorners : (weightedTropicalVariety 2 Q).ncard = 2 := by
    refine ncard_weightedTropicalVariety_two_of_lt
      (hpos 0 (by omega)) (hpos 1 (by omega)) (hpos 2 (by omega)) ?_
    simp [Q, coeff_X_pow, coeff_X, coeff_one]
  exact ⟨hdeg, hpos, hroots, hcorners⟩

/-- **Refutation at degree `10`**: `PaperLib.Polynomial.TropicalDescartesAt 10` is false.
The degree-`10` positive-coefficient polynomial `(X + 1) ^ 8 * (50 * X ^ 2 - 77 * X + 50)` has
at least `8` real roots (counted with multiplicity at `-1`), whereas for every `t : ℝ` the
binomial-weighted terms at indices `4`, `5`, and `6` are strictly dominated by either index `3`
(`t ≤ 0`) or index `7` (`t > 0`), leaving at most `7` corners in
`PaperLib.Polynomial.weightedTropicalVariety 10 P`. -/
theorem not_tropicalDescartesAt_ten : ¬ TropicalDescartesAt 10 := by
  -- Step 1: Define the degree-10 polynomial and establish positivity of all 11 coefficients.
  intro h10
  let P : ℝ[X] := (X + 1) ^ 8 * (50 * X ^ 2 - 77 * X + 50)
  have hP_exp : P = C 50 + C 323 * X + C 834 * X ^ 2 + C 1044 * X ^ 3 + C 588 * X ^ 4 +
      C 210 * X ^ 5 + C 588 * X ^ 6 + C 1044 * X ^ 7 + C 834 * X ^ 8 + C 323 * X ^ 9 +
      C 50 * X ^ 10 := by
    dsimp [P]
    simp only [map_ofNat]
    ring
  have hdeg : P.natDegree = 10 := by
    refine natDegree_eq_of_le_of_coeff_ne_zero (natDegree_le_iff_coeff_eq_zero.mpr fun N hN ↦ ?_) ?_
    · rw [hP_exp]
      simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
      have h0 : N ≠ 0 := by omega
      have h1 : (1 : ℕ) ≠ N := by omega
      have h2 : N ≠ 2 := by omega
      have h3 : N ≠ 3 := by omega
      have h4 : N ≠ 4 := by omega
      have h5 : N ≠ 5 := by omega
      have h6 : N ≠ 6 := by omega
      have h7 : N ≠ 7 := by omega
      have h8 : N ≠ 8 := by omega
      have h9 : N ≠ 9 := by omega
      have h10' : N ≠ 10 := by omega
      simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10', ↓reduceIte, mul_zero, add_zero]
    · rw [hP_exp]
      simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
      norm_num
  have hcoeff_fin : ∀ j : Fin 11, P.coeff j = match j with
      | 0 => 50 | 1 => 323 | 2 => 834 | 3 => 1044 | 4 => 588 | 5 => 210
      | 6 => 588 | 7 => 1044 | 8 => 834 | 9 => 323 | 10 => 50 := by
    intro j
    fin_cases j <;>
      · rw [hP_exp]
        simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
        norm_num
  have hpos : ∀ k ≤ 10, 0 < P.coeff k := fun k hk ↦ by
    have hk' := hcoeff_fin ⟨k, Nat.lt_succ_of_le hk⟩
    dsimp at hk'
    rw [hk']
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨
      k = 9 ∨ k = 10 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl <;> norm_num
  have hne : P ≠ 0 := by
    intro h0
    have ha0 := hpos 0 (by omega)
    simp [h0] at ha0
  -- Step 2: Lower-bound `P.roots.card` by `8` using `(X + 1) ^ 8 ∣ P`.
  have hroots : 8 ≤ P.roots.card := by
    have hX1 : (X + 1 : ℝ[X]) = X - C (-1 : ℝ) := by
      simp only [map_neg, map_one, sub_neg_eq_add]
    have hdvd : (X - C (-1 : ℝ)) ^ 8 ∣ P := by
      rw [← hX1]
      exact dvd_mul_right _ _
    have hmul : 8 ≤ P.rootMultiplicity (-1) := (le_rootMultiplicity_iff hne).mpr hdvd
    rw [← count_roots] at hmul
    exact hmul.trans (Multiset.count_le_card (-1) P.roots)
  -- Step 3: Show indices `{4, 5, 6}` never attain `weightedTropicalPoly 10 P t`.
  have hmiss : ∀ t ∈ weightedTropicalVariety 10 P, ∀ k ∈ ({4, 5, 6} : Finset (Fin 11)),
      Real.log (P.coeff k) + (k : ℝ) * t + Real.log ((10 : ℕ).choose k : ℝ) ≠
        weightedTropicalPoly 10 P t := by
    intro t _ k hk
    refine ne_of_lt ?_
    have hlog_eq (j : Fin 11) (a b ab : ℝ) (ha : P.coeff j = a) (ha0 : a ≠ 0)
        (hb : ((10 : ℕ).choose j : ℝ) = b) (hb0 : b ≠ 0) (hab : a * b = ab) :
        Real.log (P.coeff j) + Real.log ((10 : ℕ).choose j : ℝ) = Real.log ab := by
      rw [ha, hb, ← Real.log_mul ha0 hb0, hab]
    have h3_log : Real.log (P.coeff (3 : Fin 11)) +
        Real.log ((10 : ℕ).choose (3 : Fin 11) : ℝ) = Real.log 125280 :=
      hlog_eq 3 1044 120 125280 (by simpa using hcoeff_fin 3) (by norm_num)
        (by exact_mod_cast (by decide : (10 : ℕ).choose 3 = 120)) (by norm_num) (by norm_num)
    have h7_log : Real.log (P.coeff (7 : Fin 11)) +
        Real.log ((10 : ℕ).choose (7 : Fin 11) : ℝ) = Real.log 125280 :=
      hlog_eq 7 1044 120 125280 (by simpa using hcoeff_fin 7) (by norm_num)
        (by exact_mod_cast (by decide : (10 : ℕ).choose 7 = 120)) (by norm_num) (by norm_num)
    have hk_lt : Real.log (P.coeff k) + Real.log ((10 : ℕ).choose k : ℝ) < Real.log 125280 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl | rfl
      · rw [hlog_eq 4 588 210 123480 (by simpa using hcoeff_fin 4) (by norm_num)
          (by exact_mod_cast (by decide : (10 : ℕ).choose 4 = 210)) (by norm_num) (by norm_num)]
        exact Real.log_lt_log (by norm_num) (by norm_num)
      · rw [hlog_eq 5 210 252 52920 (by simpa using hcoeff_fin 5) (by norm_num)
          (by exact_mod_cast (by decide : (10 : ℕ).choose 5 = 252)) (by norm_num) (by norm_num)]
        exact Real.log_lt_log (by norm_num) (by norm_num)
      · rw [hlog_eq 6 588 210 123480 (by simpa using hcoeff_fin 6) (by norm_num)
          (by exact_mod_cast (by decide : (10 : ℕ).choose 6 = 210)) (by norm_num) (by norm_num)]
        exact Real.log_lt_log (by norm_num) (by norm_num)
    have hterm_lt_37 : tropTerm 10 P t k < max (tropTerm 10 P t 3) (tropTerm 10 P t 7) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      by_cases ht : t ≤ 0
      · refine lt_of_lt_of_le ?_ (le_max_left _ _)
        have hkt : (k : ℝ) * t ≤ ((3 : Fin 11) : ℝ) * t := by
          rcases hk with rfl | rfl | rfl <;> · norm_num; nlinarith
        dsimp only [tropTerm]
        linarith
      · push Not at ht
        refine lt_of_lt_of_le ?_ (le_max_right _ _)
        have hkt : (k : ℝ) * t ≤ ((7 : Fin 11) : ℝ) * t := by
          rcases hk with rfl | rfl | rfl <;> · norm_num; nlinarith
        dsimp only [tropTerm]
        linarith
    exact hterm_lt_37.trans_le (max_le (tropTerm_le_weightedTropicalPoly 10 P t 3)
      (tropTerm_le_weightedTropicalPoly 10 P t 7))
  -- Step 4: Conclude `(weightedTropicalVariety 10 P).ncard ≤ 7 < 8 ≤ P.roots.card`.
  have hcorners : (weightedTropicalVariety 10 P).ncard ≤ 7 := by
    have hle := ncard_weightedTropicalVariety_le_of_not_attained ({4, 5, 6} : Finset (Fin 11)) hmiss
    have hcard : (Finset.Icc 1 10 \ ({4, 5, 6} : Finset (Fin 11)).image Fin.val).card = 7 := by
      decide
    exact hle.trans_eq hcard
  have hbound := h10 P hdeg hpos
  omega

/-- The binomial-weighted tropical corner-count inequality `PaperLib.Polynomial.TropicalDescartesAt`
does not hold for all degrees `n : ℕ`. -/
theorem not_forall_tropicalDescartesAt : ¬ ∀ n : ℕ, TropicalDescartesAt n :=
  fun h ↦ not_tropicalDescartesAt_ten (h 10)

end PaperLib.Polynomial
