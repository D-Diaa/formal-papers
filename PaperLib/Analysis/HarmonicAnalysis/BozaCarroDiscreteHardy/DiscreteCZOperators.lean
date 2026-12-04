/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HarmonicAnalysis.BozaCarroDiscreteHardy.DiscreteRieszKernel
public import PaperLib.Analysis.HarmonicAnalysis.BozaCarroDiscreteHardy.MoleculeDecomposition
public import Mathlib.Analysis.Normed.Lp.lpSpace

import PaperLib.Analysis.HarmonicAnalysis.BozaCarroDiscreteHardy.AtomEquivalence
import Mathlib.Analysis.MeanInequalitiesPow
import TauCeti.Analysis.MeanInequalities
import TauCeti.MeasureTheory.Function.LpSeminorm.Count

/-!
# Discrete Newton Taylor Expansion and Regular Calderón–Zygmund `H^p → ℓ^p` Operators

Discrete multivariate Newton forward-difference Taylor expansion, general `(s_ker, δ)`-regular
discrete Calderón–Zygmund operators on `ℓ²(ℤ^n)`, single-atom exterior decay, and
`H^{p, q, s}_{at}(ℤ^n) → ℓ^p(ℤ^n)` boundedness, proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.BozaCarroDiscreteHardy.IsDiscreteCZOperator`: `(s_ker, δ)`-regular discrete
  Calderón–Zygmund operators on `ℓ²(ℤ^n)`.
* `PaperLib.BozaCarroDiscreteHardy.discreteToLp2`, `PaperLib.BozaCarroDiscreteHardy.finSuppToLp2`,
  `PaperLib.BozaCarroDiscreteHardy.atomToLp2`, `PaperLib.BozaCarroDiscreteHardy.hardyToLp2`:
  canonical
  embeddings into `ℓ²(ℤ^n)`.

## Main results

* `PaperLib.BozaCarroDiscreteHardy.discreteNewton1D_eq_sum_add_remainder`,
  `PaperLib.BozaCarroDiscreteHardy.exists_discreteNewtonTaylor_remainder_le`: one-dimensional and
  multivariate discrete Newton forward-difference Taylor expansions.
* `PaperLib.BozaCarroDiscreteHardy.exists_norm_cz_atom_outer_le`,
  `PaperLib.BozaCarroDiscreteHardy.exists_tsum_cz_atom_rpow_le`: single-atom exterior decay and
  uniform
  `ℓ^p` atomic bound.
* `PaperLib.BozaCarroDiscreteHardy.exists_lp_eLpNorm_le_discreteAtomicHardyENorm_of_cz`,
  `PaperLib.BozaCarroDiscreteHardy.IsDiscreteCZOperator.lp_bound_of_memDiscreteAtomicHardy`:
  `H^{p, q, s}_{at}(ℤ^n) → ℓ^p(ℤ^n)` continuity for regular Calderón–Zygmund operators.

## References

* S. Boza and M. J. Carro, *Discrete Hardy spaces*, Studia Math. **129** (1998), 31–50.
* S. Boza and M. J. Carro, *Hardy spaces on `ℤ^N`*, Proc. Roy. Soc. Edinburgh Sect. A **132**
  (2002), 25–43.
-/

public section

open Filter Finset MeasureTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace PaperLib.BozaCarroDiscreteHardy

/-! ### 1. Discrete Multivariate Newton Forward-Difference Taylor Expansion -/
section DiscreteNewtonTaylor

private def fwdDiffNat (g : ℕ → ℂ) (k : ℕ) : ℂ := g (k + 1) - g k

private lemma fwdDiffNat_iter_eq_add_sum (g : ℕ → ℂ) (r m : ℕ) :
    fwdDiffNat^[r] g m = fwdDiffNat^[r] g 0 + ∑ u ∈ Finset.range m, fwdDiffNat^[r + 1] g u := by
  have hsub : ∀ u ∈ Finset.range m,
      fwdDiffNat^[r + 1] g u = fwdDiffNat^[r] g (u + 1) - fwdDiffNat^[r] g u :=
    fun u _ ↦ by rw [Function.iterate_succ_apply', fwdDiffNat]
  rw [Finset.sum_congr rfl hsub, Finset.sum_range_sub (fun u ↦ fwdDiffNat^[r] g u) m]; ring

private lemma choose_hockey_stick : ∀ (m k : ℕ),
    ∑ u ∈ Finset.range m, Nat.choose u k = Nat.choose m (k + 1)
  | 0, _ => by simp
  | m + 1, k => by rw [Finset.sum_range_succ, choose_hockey_stick m k, add_comm,
    Nat.choose_succ_succ]

private lemma choose_reflect_hockey_stick_cast {m s : ℕ} (hs : 1 ≤ s) :
    (∑ u ∈ Finset.range m, (Nat.choose (m - 1 - u) (s - 1) : ℂ)) = (Nat.choose m s : ℂ) := by
  have hnat := choose_hockey_stick m (s - 1)
  rw [Nat.sub_add_cancel hs, ← Finset.sum_range_reflect (fun u ↦ Nat.choose u (s - 1)) m] at hnat
  exact_mod_cast hnat

private lemma discreteNewton1D_eq_sum_add_remainder_aux (g : ℕ → ℂ) {s : ℕ} (hs : 1 ≤ s) :
    ∀ m : ℕ, g m =
      ∑ r ∈ Finset.range s, (Nat.choose m r : ℂ) * fwdDiffNat^[r] g 0 +
      ∑ u ∈ Finset.range m, (Nat.choose (m - 1 - u) (s - 1) : ℂ) * fwdDiffNat^[s] g u := by
  induction s, hs using Nat.le_induction with
  | base =>
    intro m
    simpa [Nat.sub_self, Nat.choose_zero_right, Finset.range_one] using
      fwdDiffNat_iter_eq_add_sum g 0 m
  | succ s hs ih =>
    intro m
    have hexp : ∀ u ∈ Finset.range m,
        (Nat.choose (m - 1 - u) (s - 1) : ℂ) * fwdDiffNat^[s] g u =
        (Nat.choose (m - 1 - u) (s - 1) : ℂ) * fwdDiffNat^[s] g 0 +
        ∑ v ∈ Finset.range m, if v < u then
          (Nat.choose (m - 1 - u) (s - 1) : ℂ) * fwdDiffNat^[s + 1] g v else 0 := fun u hu ↦ by
      have hum : u < m := Finset.mem_range.mp hu
      rw [fwdDiffNat_iter_eq_add_sum g s u, mul_add, Finset.mul_sum]
      congr 1; rw [← Finset.sum_filter (p := fun v ↦ v < u)]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext v; simp only [Finset.mem_filter, Finset.mem_range]; omega
    have hrem : ∑ u ∈ Finset.range m, (Nat.choose (m - 1 - u) (s - 1) : ℂ) * fwdDiffNat^[s] g u =
        (Nat.choose m s : ℂ) * fwdDiffNat^[s] g 0 +
        ∑ v ∈ Finset.range m, (Nat.choose (m - 1 - v) s : ℂ) * fwdDiffNat^[s + 1] g v := by
      rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, ← Finset.sum_mul,
        choose_reflect_hockey_stick_cast hs, Finset.sum_comm]
      refine congrArg _ (Finset.sum_congr rfl fun v hv ↦ ?_)
      have hvm : v < m := Finset.mem_range.mp hv
      rw [← Finset.sum_filter (p := fun u ↦ v < u), ← Finset.sum_mul]
      refine congrArg (· * fwdDiffNat^[s + 1] g v) ?_
      have hsub : ∑ u ∈ (Finset.range m).filter (fun u ↦ v < u),
            (Nat.choose (m - 1 - u) (s - 1) : ℂ) =
          ∑ j ∈ Finset.range (m - 1 - v), (Nat.choose j (s - 1) : ℂ) := by
        refine Finset.sum_bij (fun u _ ↦ m - 1 - u)
          (fun u hu ↦ by simp only [Finset.mem_filter, Finset.mem_range] at hu ⊢; omega)
          (fun u₁ hu₁ u₂ hu₂ h ↦ by simp only [Finset.mem_filter,
            Finset.mem_range] at hu₁ hu₂; omega)
          (fun j hj ↦ ⟨m - 1 - j, by simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢; omega,
            by have := Finset.mem_range.mp hj; omega⟩)
          (fun _ _ ↦ rfl)
      have hnat := choose_hockey_stick (m - 1 - v) (s - 1)
      rw [Nat.sub_add_cancel hs] at hnat
      rw [hsub]; exact_mod_cast hnat
    rw [ih m, hrem, ← add_assoc, Nat.add_sub_cancel]; congr 1; rw [Finset.sum_range_succ]

/-- One-dimensional discrete Newton forward-difference Taylor expansion with explicit binomial
remainder for every order `s ≥ 1` and index `m : ℕ`. -/
theorem discreteNewton1D_eq_sum_add_remainder (g : ℕ → ℂ) {s : ℕ} (hs : 1 ≤ s) (m : ℕ) :
    g m =
      ∑ r ∈ Finset.range s,
        (Nat.choose m r : ℂ) * ((fun (h : ℕ → ℂ) k ↦ h (k + 1) - h k)^[r] g 0) +
      ∑ u ∈ Finset.range m,
        (Nat.choose (m - 1 - u) (s - 1) : ℂ) *
          ((fun (h : ℕ → ℂ) k ↦ h (k + 1) - h k)^[s] g u) :=
  discreteNewton1D_eq_sum_add_remainder_aux g hs m

private lemma choose_le_pow_nat (m r : ℕ) : Nat.choose m r ≤ m ^ r := by
  have h1 : Nat.choose m r ≤ Nat.factorial r * Nat.choose m r :=
    Nat.le_mul_of_pos_left _ (Nat.factorial_pos r)
  rw [← Nat.descFactorial_eq_factorial_mul_choose] at h1
  exact h1.trans (Nat.descFactorial_le_pow m r)

private lemma discreteNewton1D_remainder_bound (g : ℕ → ℂ) {s L m : ℕ} (hs : 1 ≤ s) (hm : m < L)
    {B : ℝ} (hB : 0 ≤ B)
    (hg : ∀ u : ℕ, u < L → ‖fwdDiffNat^[s] g u - fwdDiffNat^[s] g 0‖ ≤ B) :
    ‖g m - ∑ r ∈ Finset.range (s + 1), (Nat.choose m r : ℂ) * fwdDiffNat^[r] g 0‖ ≤
      (L : ℝ) ^ s * B := by
  have hhs := choose_reflect_hockey_stick_cast (m := m) hs
  have hrem_eq : g m - ∑ r ∈ Finset.range (s + 1), (Nat.choose m r : ℂ) * fwdDiffNat^[r] g 0 =
      ∑ u ∈ Finset.range m, (Nat.choose (m - 1 - u) (s - 1) : ℂ) *
        (fwdDiffNat^[s] g u - fwdDiffNat^[s] g 0) := by
    rw [Finset.sum_range_succ]
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hhs]
    rw [discreteNewton1D_eq_sum_add_remainder_aux g hs m]; ring
  rw [hrem_eq]
  have hsum_le :
      ∑ u ∈ Finset.range m,
        ‖(Nat.choose (m - 1 - u) (s - 1) : ℂ) * (fwdDiffNat^[s] g u - fwdDiffNat^[s] g 0)‖ ≤
      ∑ u ∈ Finset.range m, (Nat.choose (m - 1 - u) (s - 1) : ℝ) * B :=
    Finset.sum_le_sum fun u hu ↦ by
      rw [norm_mul, Complex.norm_natCast]
      exact mul_le_mul_of_nonneg_left (hg u ((Finset.mem_range.mp hu).trans hm)) (Nat.cast_nonneg _)
  refine (norm_sum_le _ _).trans (hsum_le.trans ?_)
  rw [← Finset.sum_mul]
  have hhs_r : ∑ u ∈ Finset.range m, (Nat.choose (m - 1 - u) (s - 1) : ℝ) =
    (Nat.choose m s : ℝ) := by
    have hnat := choose_hockey_stick m (s - 1)
    rw [Nat.sub_add_cancel hs, ← Finset.sum_range_reflect (fun u ↦ Nat.choose u (s - 1)) m] at hnat
    exact_mod_cast hnat
  have hch : (Nat.choose m s : ℝ) ≤ (L : ℝ) ^ s := by
    exact_mod_cast (choose_le_pow_nat m s).trans (Nat.pow_le_pow_left hm.le s)
  rw [hhs_r]
  exact mul_le_mul_of_nonneg_right hch hB

private lemma fwdDiffNat_iter_cons {n : ℕ} (f : (Fin (n + 1) → ℤ) → ℂ)
    (k₀ : Fin (n + 1) → ℤ) (u' : Fin n → ℤ) :
    ∀ (r m : ℕ),
      fwdDiffNat^[r] (fun t ↦ f (k₀ + Fin.cons (t : ℤ) u')) m =
        discreteFwdDiff (Pi.single 0 r) f (k₀ + Fin.cons (m : ℤ) u')
  | 0, m => by simp
  | r + 1, m => by
    rw [Function.iterate_succ_apply', fwdDiffNat, fwdDiffNat_iter_cons f k₀ u' r (m + 1),
      fwdDiffNat_iter_cons f k₀ u' r m, discreteFwdDiff_single_succ, discreteFwdDiffStep_def]
    congr 2; ext i; refine Fin.cases (by simp; omega) (fun l ↦ by simp) i

private lemma discreteFwdDiff_cons_zero {n : ℕ} (g : (Fin (n + 1) → ℤ) → ℂ) (x₀ : ℤ) :
    ∀ (k : ℕ) (β' : Fin n → ℕ) (j' : Fin n → ℤ), (∑ i, β' i) = k →
      discreteFwdDiff β' (fun t' ↦ g (Fin.cons x₀ t')) j' =
        discreteFwdDiff (Fin.cons (0 : ℕ) β') g (Fin.cons x₀ j')
  | 0, β', j', hβ' => by
    have h0 : β' = 0 := funext fun i ↦ Nat.eq_zero_of_le_zero
      ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans hβ'.le)
    subst h0
    rw [show (Fin.cons 0 (0 : Fin n → ℕ) : Fin (n + 1) → ℕ) = 0 from
      funext (Fin.cases rfl fun _ ↦ rfl), discreteFwdDiff_zero, discreteFwdDiff_zero]
  | k + 1, β', j', hβ' => by
    obtain ⟨l, hl⟩ : ∃ l : Fin n, 0 < β' l := by
      by_contra h; push Not at h
      have : ∑ i, β' i = 0 := Finset.sum_eq_zero fun i _ ↦ Nat.eq_zero_of_le_zero (h i); omega
    let γ : Fin n → ℕ := fun i ↦ if i = l then β' i - 1 else β' i
    have hβ_eq : β' = γ + Pi.single l 1 := funext fun i ↦ by
      by_cases hi : i = l <;> [subst hi; simp [γ, hi]]
      simp only [γ, ↓reduceIte, Pi.add_apply, Pi.single_eq_same]; omega
    have hsum1 : ∑ i : Fin n, (Pi.single l 1 : Fin n → ℕ) i = 1 := by
      rw [Finset.sum_eq_single l] <;> simp +contextual
    have h1 := congrArg (fun f : Fin n → ℕ ↦ ∑ i, f i) hβ_eq
    simp only [Pi.add_apply, Finset.sum_add_distrib, hsum1] at h1
    have hγ_sum : ∑ i, γ i = k := by omega
    have hcons_eq : Fin.cons (0 : ℕ) β' =
        Fin.cons (0 : ℕ) γ + (Pi.single l.succ 1 : Fin (n + 1) → ℕ) := funext fun i ↦
      Fin.cases (by simp) (fun r ↦ by
        have hr := congrFun hβ_eq r; by_cases hrl : r = l <;>
          simp [Fin.cons_succ, hrl, Fin.succ_inj] at hr ⊢ <;> omega) i
    have hcons_z : Fin.cons x₀ (j' + Pi.single l 1) =
        Fin.cons x₀ j' + (Pi.single l.succ 1 : Fin (n + 1) → ℤ) := funext fun i ↦
      Fin.cases (by simp) (fun r ↦ by by_cases hrl : r =
        l <;> simp [Fin.cons_succ, hrl, Fin.succ_inj]) i
    rw [hcons_eq]; conv_lhs => rw [hβ_eq]
    rw [discreteFwdDiff_add_single, discreteFwdDiff_add_single, discreteFwdDiffStep_def,
      discreteFwdDiffStep_def, discreteFwdDiff_cons_zero g x₀ k γ (j' + Pi.single l 1) hγ_sum,
      discreteFwdDiff_cons_zero g x₀ k γ j' hγ_sum, hcons_z]

private noncomputable def fallingPoly1D {n : ℕ} (k₀ : ℤ) (r : ℕ) (k : Fin (n + 1) → ℤ) : ℂ :=
  (∏ i ∈ Finset.range r, (((k 0 - k₀ : ℤ) : ℂ) - (i : ℂ))) / (Nat.factorial r : ℂ)

private lemma fallingPoly1D_nat {n : ℕ} (k₀ : ℤ) (r : ℕ) {k : Fin (n + 1) → ℤ} {m : ℕ}
    (hm : k 0 - k₀ = (m : ℤ)) : fallingPoly1D k₀ r k = (Nat.choose m r : ℂ) := by
  dsimp only [fallingPoly1D]; rw [hm, Int.cast_natCast]
  have hprod : (∏ i ∈ Finset.range r, ((m : ℂ) - (i : ℂ))) = (Nat.descFactorial m r : ℂ) := by
    by_cases hrm : r ≤ m
    · clear hm; induction r with
      | zero => simp
      | succ r ih =>
        rw [Finset.prod_range_succ, ih (Nat.le_of_succ_le hrm), Nat.descFactorial_succ,
          Nat.cast_mul, Nat.cast_sub (Nat.lt_of_succ_le hrm).le, mul_comm]
    · have hmr : m < r := Nat.lt_of_not_ge hrm
      rw [Nat.descFactorial_eq_zero_iff_lt.mpr hmr, Nat.cast_zero]
      exact Finset.prod_eq_zero (Finset.mem_range.mpr hmr) (by simp)
  rw [hprod, Nat.descFactorial_eq_factorial_mul_choose m r]; push_cast
  have hfac : (Nat.factorial r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
  field_simp [hfac]

private lemma fallingPoly1D_mem_polySubmodule {n : ℕ} (k₀ : ℤ) (r : ℕ) :
    fallingPoly1D (n := n) k₀ r ∈ polySubmodule (n + 1) r := by
  have hprod_mem : ∀ d : ℕ,
      (fun k : Fin (n + 1) → ℤ ↦ ∏ i ∈ Finset.range d, (((k 0 - k₀ : ℤ) : ℂ) - (i : ℂ))) ∈
        polySubmodule (n + 1) d := fun d ↦ by
    induction d with
    | zero => simpa using const_mem_polySubmodule (n := n + 1) (d := 0) (1 : ℂ)
    | succ d ih =>
      have hlin : (fun k : Fin (n + 1) → ℤ ↦ ((k 0 : ℂ) - (k₀ : ℂ)) - (d : ℂ)) ∈
          polySubmodule (n + 1) 1 :=
        Submodule.sub_mem _ (Submodule.sub_mem _ (coord_mem_polySubmodule 0 le_rfl)
          (const_mem_polySubmodule _)) (const_mem_polySubmodule _)
      rw [show (fun k : Fin (n + 1) → ℤ ↦ ∏ i ∈ Finset.range (d + 1), (((k 0 - k₀ : ℤ) : ℂ) - i)) =
          (fun k ↦ ∏ i ∈ Finset.range d, (((k 0 - k₀ : ℤ) : ℂ) - i)) *
            (fun k ↦ ((k 0 : ℂ) - (k₀ : ℂ)) - d) by ext k; simp [Finset.prod_range_succ]]
      exact mul_mem_polySubmodule le_rfl ih hlin
  rw [show fallingPoly1D (n := n) k₀ r = (Nat.factorial r : ℂ)⁻¹ •
      (fun k : Fin (n + 1) → ℤ ↦ ∏ i ∈ Finset.range r, (((k 0 - k₀ : ℤ) : ℂ) - i)) by
    ext k; simp [fallingPoly1D, div_eq_mul_inv, mul_comm]]
  exact Submodule.smul_mem _ _ (hprod_mem r)

private lemma comp_tail_mem_polySubmodule {n d : ℕ} {P : (Fin n → ℤ) → ℂ}
    (hP : P ∈ polySubmodule n d) :
    (fun k : Fin (n + 1) → ℤ ↦ P (Fin.tail k)) ∈ polySubmodule (n + 1) d := by
  obtain ⟨c, rfl⟩ := isPolyOfDeg_iff.mp ((isPolyOfDeg_def d P).mp hP)
  rw [show (fun k : Fin (n + 1) → ℤ ↦ ∑ β ∈ polyIdxFinset n d, c β * multiPow (Fin.tail k) β) =
      ∑ β ∈ polyIdxFinset n d, c β • fun k : Fin (n + 1) → ℤ ↦ multiPow k (Fin.cons 0 β) by
    ext k; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun β _ ↦ congrArg (c β * ·)
      (by simp [multiPow_def, Fin.prod_univ_succ, Fin.tail])]
  refine Submodule.sum_mem _ fun β hβ ↦ Submodule.smul_mem _ _ (multiPow_mem_polySubmodule ?_)
  rw [Fin.sum_univ_succ, Fin.cons_zero, zero_add]; exact mem_polyIdxFinset.mp hβ

private noncomputable def newtonTaylorConst : ℕ → ℕ → ℝ
  | 0, _ => 1
  | n + 1, s => if s = 0 then 1 else 2 + ∑ r ∈ Finset.range (s + 1), newtonTaylorConst n (s - r)

private lemma newtonTaylorConst_pos : ∀ n s : ℕ, 0 < newtonTaylorConst n s
  | 0, _ => zero_lt_one
  | n + 1, s => by
    unfold newtonTaylorConst; split_ifs
    · exact zero_lt_one
    · have : 0 ≤ ∑ r ∈ Finset.range (s + 1), newtonTaylorConst n (s - r) :=
        Finset.sum_nonneg fun r _ ↦ (newtonTaylorConst_pos n (s - r)).le
      linarith

private lemma exists_discreteNewtonTaylor_remainder_aux :
    ∀ (n s : ℕ) (k₀ : Fin n → ℤ) (L : ℕ), 1 ≤ L → ∀ (f : (Fin n → ℤ) → ℂ) (B : ℝ), 0 ≤ B →
      (∀ α : Fin n → ℕ, (∑ l : Fin n, α l) = s → ∀ u : Fin n → ℤ,
        (∀ l, 0 ≤ u l ∧ u l < (L : ℤ)) →
        ‖discreteFwdDiff α f (k₀ + u) - discreteFwdDiff α f k₀‖ ≤ B) →
      ∃ P ∈ polySubmodule n s, ∀ k ∈ discreteCube k₀ L,
        ‖f k - P k‖ ≤ newtonTaylorConst n s * (L : ℝ) ^ s * B
  | 0, s, k₀, L, _, f, B, hB, _ => by
    refine ⟨fun _ ↦ f k₀, const_mem_polySubmodule _, fun k _ ↦ ?_⟩
    rw [show k = k₀ from funext fun i ↦ Fin.elim0 i, sub_self, norm_zero]
    exact mul_nonneg
      (mul_nonneg (newtonTaylorConst_pos 0 s).le (pow_nonneg (Nat.cast_nonneg L) s)) hB
  | n + 1, 0, k₀, L, _, f, B, _, hf => by
    refine ⟨fun _ ↦ f k₀, const_mem_polySubmodule _, fun k hk ↦ ?_⟩
    have h0 := hf 0 (by simp) (k - k₀) fun l ↦ by have := mem_discreteCube.mp hk l; simp; omega
    simp only [discreteFwdDiff_zero, add_sub_cancel] at h0
    simpa [newtonTaylorConst] using h0
  | n + 1, s + 1, k₀, L, hL, f, B, hB, hf => by
    let k₀' : Fin n → ℤ := Fin.tail k₀
    have hF_step : ∀ r ∈ Finset.range (s + 2), ∃ P_r ∈ polySubmodule n (s + 1 - r),
        ∀ k' ∈ discreteCube k₀' L,
          ‖discreteFwdDiff (Pi.single 0 r) f (Fin.cons (k₀ 0) k') - P_r k'‖ ≤
            newtonTaylorConst n (s + 1 - r) * (L : ℝ) ^ (s + 1 - r) * B := fun r hr ↦ by
      have hrs : r ≤ s + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      refine exists_discreteNewtonTaylor_remainder_aux n (s + 1 - r) k₀' L hL _ B hB
        fun β' hβ' u' hu' ↦ ?_
      have hcons_eq : ∀ v' : Fin n → ℤ,
          discreteFwdDiff β' (fun j' ↦ discreteFwdDiff (Pi.single 0 r) f (Fin.cons (k₀ 0) j')) v' =
            discreteFwdDiff (Fin.cons r β') f (Fin.cons (k₀ 0) v') := fun v' ↦ by
        rw [show (Fin.cons r β' : Fin (n + 1) → ℕ) = Fin.cons (0 : ℕ) β' + Pi.single 0 r from
          funext (Fin.cases (by simp) (fun l ↦ by simp [Fin.cons_succ])), discreteFwdDiff_add]
        exact discreteFwdDiff_cons_zero _ (k₀ 0) (s + 1 - r) β' v' hβ'
      have hsum_cons : (∑ l : Fin (n + 1), (Fin.cons r β' : Fin (n + 1) → ℕ) l) = s + 1 := by
        rw [Fin.sum_univ_succ, Fin.cons_zero]
        have : ∑ i : Fin n, (Fin.cons r β' : Fin (n + 1) → ℕ) i.succ = ∑ i : Fin n, β' i := by simp
        rw [this, hβ']; omega
      rw [hcons_eq (k₀' + u'), hcons_eq k₀',
        show (Fin.cons (k₀ 0) (k₀' + u') : Fin (n + 1) → ℤ) = k₀ + Fin.cons (0 : ℤ) u' from
          funext (Fin.cases (by simp) (fun l ↦ by simp [k₀', Fin.tail, Fin.cons_succ])),
        show (Fin.cons (k₀ 0) k₀' : Fin (n + 1) → ℤ) = k₀ from
          funext (Fin.cases (by simp) (fun l ↦ by simp [k₀', Fin.tail, Fin.cons_succ]))]
      exact hf (Fin.cons r β') hsum_cons (Fin.cons (0 : ℤ) u') fun l ↦
        Fin.cases (by simp only [Fin.cons_zero]; exact ⟨le_rfl, by exact_mod_cast hL⟩)
          (fun i ↦ by simpa using hu' i) l
    choose P_r hP_r_mem hP_r_bd using hF_step
    let P : (Fin (n + 1) → ℤ) → ℂ := fun k ↦ ∑ r ∈ Finset.range (s + 2),
      if hr : r ∈ Finset.range (s + 2) then fallingPoly1D (k₀ 0) r k * P_r r hr (Fin.tail k) else 0
    have hP_mem : P ∈ polySubmodule (n + 1) (s + 1) := by
      rw [show P = ∑ r ∈ Finset.range (s + 2), fun k : Fin (n + 1) → ℤ ↦
          if hr : r ∈ Finset.range (s + 2) then fallingPoly1D (k₀ 0) r k * P_r r hr (Fin.tail k)
          else 0 by ext k; simp [P]]
      refine Submodule.sum_mem _ fun r hr ↦ ?_
      rw [show (fun k : Fin (n + 1) → ℤ ↦ if hr' : r ∈ Finset.range (s + 2) then
          fallingPoly1D (k₀ 0) r k * P_r r hr' (Fin.tail k) else 0) =
          fallingPoly1D (k₀ 0) r * fun k ↦ P_r r hr (Fin.tail k) by ext k; simp [hr]]
      have hrs : r ≤ s + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      exact mul_mem_polySubmodule (by omega) (fallingPoly1D_mem_polySubmodule (k₀ 0) r)
        (comp_tail_mem_polySubmodule (hP_r_mem r hr))
    refine ⟨P, hP_mem, fun k hk ↦ ?_⟩
    have hmem_k := mem_discreteCube.mp hk
    let m : ℕ := (k 0 - k₀ 0).toNat
    have hm_int : (m : ℤ) = k 0 - k₀ 0 := Int.toNat_of_nonneg (by have := (hmem_k 0).1; omega)
    have hmL : m < L := by have := hmem_k 0; omega
    let u' : Fin n → ℤ := fun i ↦ (k - k₀) i.succ
    have hk_eq : k = k₀ + (Fin.cons (m : ℤ) u' : Fin (n + 1) → ℤ) := funext (Fin.cases
      (by simp [hm_int]) (fun l ↦ by simp [u', Fin.cons_succ]))
    have hk'_mem : Fin.tail k ∈ discreteCube k₀' L := mem_discreteCube.mpr fun i ↦ by
      simpa [k₀', Fin.tail] using hmem_k i.succ
    let g : ℕ → ℂ := fun t ↦ f (k₀ + (Fin.cons (t : ℤ) u' : Fin (n + 1) → ℤ))
    have hu'_bd : ∀ i : Fin n, 0 ≤ u' i ∧ u' i < (L : ℤ) := fun i ↦ by
      have hi := hmem_k i.succ; simp only [u', Pi.sub_apply]; omega
    have hg_bd : ∀ t : ℕ, t < L →
        ‖fwdDiffNat^[s + 1] g t - fwdDiffNat^[s + 1] g 0‖ ≤ 2 * B := fun t htL ↦ by
      rw [fwdDiffNat_iter_cons, fwdDiffNat_iter_cons]
      have hsum1 : ∑ l : Fin (n + 1), (Pi.single 0 (s + 1) : Fin (n + 1) → ℕ) l = s + 1 := by
        rw [Finset.sum_eq_single 0] <;> simp +contextual
      have hd1 := hf (Pi.single 0 (s + 1)) hsum1 (Fin.cons (t : ℤ) u') fun l ↦
        Fin.cases (by simp only [Fin.cons_zero]; exact ⟨Int.natCast_nonneg t,
          by exact_mod_cast htL⟩)
          (fun i ↦ by simpa using hu'_bd i) l
      have hd0 := hf (Pi.single 0 (s + 1)) hsum1 (Fin.cons (0 : ℤ) u') fun l ↦
        Fin.cases (by simp only [Fin.cons_zero]; exact ⟨le_rfl, by exact_mod_cast hL⟩)
          (fun i ↦ by simpa using hu'_bd i) l
      simpa [sub_sub_sub_cancel_right, two_mul] using (norm_sub_le _ _).trans (add_le_add hd1 hd0)
    have hrem1D := discreteNewton1D_remainder_bound g (Nat.succ_pos s) hmL (by positivity) hg_bd
    rw [Nat.succ_eq_add_one] at hrem1D
    have hcons_fk : k₀ + (Fin.cons (0 : ℤ) u' : Fin (n + 1) → ℤ) =
        Fin.cons (k₀ 0) (Fin.tail k) := funext (Fin.cases (by simp)
      (fun l ↦ by simp [u', Fin.tail, Fin.cons_succ]))
    have h1D_eq : ∑ r ∈ Finset.range (s + 2), (Nat.choose m r : ℂ) * fwdDiffNat^[r] g 0 - P k =
        ∑ r ∈ Finset.range (s + 2), (Nat.choose m r : ℂ) *
          if hr : r ∈ Finset.range (s + 2) then
            discreteFwdDiff (Pi.single 0 r) f (Fin.cons (k₀ 0) (Fin.tail k)) -
              P_r r hr (Fin.tail k) else 0 := by
      have hP_eval : P k = ∑ r ∈ Finset.range (s + 2), (Nat.choose m r : ℂ) *
          if hr : r ∈ Finset.range (s + 2) then P_r r hr (Fin.tail k) else 0 :=
        Finset.sum_congr rfl fun r hr ↦ by simp [hr, fallingPoly1D_nat (k₀ 0) r hm_int.symm]
      rw [hP_eval, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      simp only [hr, ↓reduceDIte]
      rw [fwdDiffNat_iter_cons f k₀ u' r 0, Nat.cast_zero, hcons_fk, mul_sub]
    have hdiff_sum : ‖∑ r ∈ Finset.range (s + 2), (Nat.choose m r : ℂ) * fwdDiffNat^[r] g 0 - P k‖ ≤
        (∑ r ∈ Finset.range (s + 2), newtonTaylorConst n (s + 1 - r)) * (L : ℝ) ^ (s + 1) * B := by
      rw [h1D_eq]
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun r ↦
          newtonTaylorConst n (s + 1 - r) * (L : ℝ) ^ (s + 1) * B) fun r hr ↦ ?_).trans_eq ?_)
      · simp only [hr, ↓reduceDIte, norm_mul, Complex.norm_natCast]
        have hrs : r ≤ s + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        have hch : (Nat.choose m r : ℝ) ≤ (L : ℝ) ^ r := by
          exact_mod_cast (choose_le_pow_nat m r).trans (Nat.pow_le_pow_left hmL.le r)
        refine (mul_le_mul hch (hP_r_bd r hr (Fin.tail k) hk'_mem) (norm_nonneg _)
          (pow_nonneg (Nat.cast_nonneg L) r)).trans_eq ?_
        have hpow_mul : (L : ℝ) ^ r * (L : ℝ) ^ (s + 1 - r) = (L : ℝ) ^ (s + 1) := by
          rw [← pow_add, add_comm r (s + 1 - r), Nat.sub_add_cancel hrs]
        rw [← mul_assoc, mul_left_comm ((L : ℝ) ^ r), mul_assoc (newtonTaylorConst n _), hpow_mul,
          ← mul_assoc]
      · simp_rw [← Finset.sum_mul]
    rw [show f k = g m by dsimp only [g]; rw [← hk_eq],
      show g m - P k =
        (g m - ∑ r ∈ Finset.range (s + 2), (Nat.choose m r : ℂ) * fwdDiffNat^[r] g 0) +
        (∑ r ∈ Finset.range (s + 2), (Nat.choose m r : ℂ) * fwdDiffNat^[r] g 0 - P k) by ring]
    refine (norm_add_le _ _).trans ((add_le_add hrem1D hdiff_sum).trans_eq ?_)
    rw [show newtonTaylorConst (n + 1) (s + 1) =
      2 + ∑ r ∈ Finset.range (s + 2), newtonTaylorConst n (s + 1 - r) by simp [newtonTaylorConst]]
    ring

/-- Multivariate discrete Newton forward-difference Taylor approximation on any discrete cube
`discreteCube k₀ L` (`L ≥ 1`): if all `s`-th order forward differences of `f` oscillate by at most
`B` across `discreteCube k₀ L`, then there exists a polynomial `P ∈ polySubmodule n s` approximating
`f` on `discreteCube k₀ L` within `C(n, s) * L^s * B`. -/
theorem exists_discreteNewtonTaylor_remainder_le (n s : ℕ) :
    ∃ C > (0 : ℝ), ∀ (k₀ : Fin n → ℤ) (L : ℕ), 1 ≤ L → ∀ (f : (Fin n → ℤ) → ℂ) (B : ℝ), 0 ≤ B →
      (∀ α : Fin n → ℕ, (∑ l : Fin n, α l) = s → ∀ u : Fin n → ℤ,
        (∀ l, 0 ≤ u l ∧ u l < (L : ℤ)) →
        ‖discreteFwdDiff α f (k₀ + u) - discreteFwdDiff α f k₀‖ ≤ B) →
      ∃ P ∈ polySubmodule n s, ∀ k ∈ discreteCube k₀ L,
        ‖f k - P k‖ ≤ C * (L : ℝ) ^ s * B :=
  ⟨newtonTaylorConst n s, newtonTaylorConst_pos n s,
    exists_discreteNewtonTaylor_remainder_aux n s⟩

end DiscreteNewtonTaylor

/-! ### 2. General `(s_ker, δ)`-Regular Discrete Calderón–Zygmund Operators and `H^p → ℓ^p` -/
section DiscreteCZOperators

/-- A bounded linear operator `T : ℓ²(ℤ^n) →L[ℂ] ℓ²(ℤ^n)` is an `(s_ker, δ)`-regular discrete
Calderón–Zygmund operator with kernel `K` if `T a j = ∑' k, K j k * a k`,
`‖K j k‖ ≲ (1 + |j - k|)^{-n}`, and `s_ker`-th order forward differences in the second argument
satisfy `‖Δ^α K(j, k) - Δ^α K(j, k₀)‖ ≤ B |k - k₀|^δ (1 + |j - k₀|)^{-n - s_ker - δ}` whenever
`2 |k - k₀| ≤ |j - k₀|`. -/
structure IsDiscreteCZOperator (n s_ker : ℕ) (δ : ℝ)
    (T : lp (fun _ : Fin n → ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Fin n → ℤ ↦ ℂ) 2)
    (K : (Fin n → ℤ) → (Fin n → ℤ) → ℂ) : Prop where
  /-- Positivity of the regularity exponent `δ`. -/
  delta_pos : 0 < δ
  /-- Upper bound `δ ≤ 1` on the regularity exponent. -/
  delta_le_one : δ ≤ 1
  /-- Coordinatewise kernel series representation `T a j = ∑' k, K j k * a k`. -/
  kernel_rep : ∀ (a : lp (fun _ : Fin n → ℤ ↦ ℂ) 2) (j : Fin n → ℤ),
    HasSum (fun k ↦ K j k * a k) (T a j)
  /-- Kernel size bound and `s_ker`-th forward-difference regularity estimate. -/
  exists_bounds : ∃ B > (0 : ℝ),
    (∀ j k : Fin n → ℤ, ‖K j k‖ ≤ B * (1 + discreteLatticeNorm (j - k)) ^ (-(n : ℝ))) ∧
    (∀ (α : Fin n → ℕ), (∑ l, α l) = s_ker → ∀ j k k₀ : Fin n → ℤ,
      2 * discreteLatticeNorm (k - k₀) ≤ discreteLatticeNorm (j - k₀) →
      ‖discreteFwdDiff α (fun u ↦ K j u) k - discreteFwdDiff α (fun u ↦ K j u) k₀‖ ≤
        B * discreteLatticeNorm (k - k₀) ^ δ *
          (1 + discreteLatticeNorm (j - k₀)) ^ (-(n : ℝ) - s_ker - δ))

/-- Kernel constant extracted from `IsDiscreteCZOperator`. -/
noncomputable def IsDiscreteCZOperator.boundConst {n s_ker : ℕ} {δ : ℝ}
    {T : lp (fun _ : Fin n → ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Fin n → ℤ ↦ ℂ) 2}
    {K : (Fin n → ℤ) → (Fin n → ℤ) → ℂ} (hT : IsDiscreteCZOperator n s_ker δ T K) : ℝ :=
  Classical.choose hT.exists_bounds

/-- Positivity of `IsDiscreteCZOperator.boundConst`. -/
theorem IsDiscreteCZOperator.bound_const_pos {n s_ker : ℕ} {δ : ℝ}
    {T : lp (fun _ : Fin n → ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Fin n → ℤ ↦ ℂ) 2}
    {K : (Fin n → ℤ) → (Fin n → ℤ) → ℂ} (hT : IsDiscreteCZOperator n s_ker δ T K) :
    0 < hT.boundConst := (Classical.choose_spec hT.exists_bounds).1

/-- Kernel size estimate `‖K j k‖ ≤ hT.boundConst * (1 + |j - k|)^{-n}`. -/
theorem IsDiscreteCZOperator.size_le {n s_ker : ℕ} {δ : ℝ}
    {T : lp (fun _ : Fin n → ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Fin n → ℤ ↦ ℂ) 2}
    {K : (Fin n → ℤ) → (Fin n → ℤ) → ℂ} (hT : IsDiscreteCZOperator n s_ker δ T K)
    (j k : Fin n → ℤ) :
    ‖K j k‖ ≤ hT.boundConst * (1 + discreteLatticeNorm (j - k)) ^ (-(n : ℝ)) :=
  (Classical.choose_spec hT.exists_bounds).2.1 j k

/-- Kernel `s_ker`-th forward-difference regularity bound in the second argument. -/
theorem IsDiscreteCZOperator.reg_le {n s_ker : ℕ} {δ : ℝ}
    {T : lp (fun _ : Fin n → ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Fin n → ℤ ↦ ℂ) 2}
    {K : (Fin n → ℤ) → (Fin n → ℤ) → ℂ} (hT : IsDiscreteCZOperator n s_ker δ T K)
    (α : Fin n → ℕ) (hα : (∑ l, α l) = s_ker) (j k k₀ : Fin n → ℤ)
    (hdist : 2 * discreteLatticeNorm (k - k₀) ≤ discreteLatticeNorm (j - k₀)) :
    ‖discreteFwdDiff α (fun u ↦ K j u) k - discreteFwdDiff α (fun u ↦ K j u) k₀‖ ≤
      hT.boundConst * discreteLatticeNorm (k - k₀) ^ δ *
        (1 + discreteLatticeNorm (j - k₀)) ^ (-(n : ℝ) - s_ker - δ) :=
  (Classical.choose_spec hT.exists_bounds).2.2 α hα j k k₀ hdist

/-- Definitional equivalence for `PaperLib.BozaCarroDiscreteHardy.IsDiscreteCZOperator`. -/
theorem isDiscreteCZOperator_def {n s_ker : ℕ} {δ : ℝ}
    {T : lp (fun _ : Fin n → ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Fin n → ℤ ↦ ℂ) 2}
    {K : (Fin n → ℤ) → (Fin n → ℤ) → ℂ} :
    IsDiscreteCZOperator n s_ker δ T K ↔ 0 < δ ∧ δ ≤ 1 ∧
      (∀ (a : lp (fun _ : Fin n → ℤ ↦ ℂ) 2) (j : Fin n → ℤ), HasSum (fun k ↦ K j k * a k) (T a j)) ∧
      ∃ B > (0 : ℝ),
        (∀ j k : Fin n → ℤ, ‖K j k‖ ≤ B * (1 + discreteLatticeNorm (j - k)) ^ (-(n : ℝ))) ∧
        (∀ (α : Fin n → ℕ), (∑ l, α l) = s_ker → ∀ j k k₀ : Fin n → ℤ,
          2 * discreteLatticeNorm (k - k₀) ≤ discreteLatticeNorm (j - k₀) →
          ‖discreteFwdDiff α (fun u ↦ K j u) k - discreteFwdDiff α (fun u ↦ K j u) k₀‖ ≤
            B * discreteLatticeNorm (k - k₀) ^ δ *
              (1 + discreteLatticeNorm (j - k₀)) ^ (-(n : ℝ) - s_ker - δ)) :=
  ⟨fun h ↦ ⟨h.delta_pos, h.delta_le_one, h.kernel_rep, h.exists_bounds⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

/-- Embed a sequence with finite `ℓ²` seminorm into `lp (fun _ : Fin n → ℤ ↦ ℂ) 2`. -/
noncomputable def discreteToLp2 {n : ℕ} {f : (Fin n → ℤ) → ℂ}
    (hf : eLpNorm f 2 Measure.count < ⊤) : lp (fun _ : Fin n → ℤ ↦ ℂ) 2 :=
  ⟨f, (MeasureTheory.memℓp_iff_eLpNorm_count_lt_top (by norm_num)).mpr hf⟩

@[simp] theorem coe_discreteToLp2 {n : ℕ} {f : (Fin n → ℤ) → ℂ}
    (hf : eLpNorm f 2 Measure.count < ⊤) : (discreteToLp2 hf : (Fin n → ℤ) → ℂ) = f := by
  dsimp [discreteToLp2]

/-- Coordinate evaluation of `discreteToLp2 hf`. -/
theorem discreteToLp2_apply {n : ℕ} {f : (Fin n → ℤ) → ℂ}
    (hf : eLpNorm f 2 Measure.count < ⊤) (j : Fin n → ℤ) : discreteToLp2 hf j = f j := by
  dsimp [discreteToLp2]

/-- Embed a finitely supported sequence on `ℤ^n` into `lp (fun _ : Fin n → ℤ ↦ ℂ) 2`. -/
@[expose] noncomputable def finSuppToLp2 {n : ℕ} {a : (Fin n → ℤ) → ℂ}
    (ha : (Function.support a).Finite) : lp (fun _ : Fin n → ℤ ↦ ℂ) 2 :=
  ⟨a, (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mpr
    (summable_of_ne_finset_zero (s := ha.toFinset) fun j hj ↦ by
      simp [Function.notMem_support.mp (by simpa using hj)])⟩

@[simp] theorem coe_finSuppToLp2 {n : ℕ} {a : (Fin n → ℤ) → ℂ}
    (ha : (Function.support a).Finite) : (finSuppToLp2 ha : (Fin n → ℤ) → ℂ) = a := rfl

/-- Coordinate evaluation of `finSuppToLp2 ha`. -/
theorem finSuppToLp2_apply {n : ℕ} {a : (Fin n → ℤ) → ℂ}
    (ha : (Function.support a).Finite) (j : Fin n → ℤ) : finSuppToLp2 ha j = a j := rfl

/-- Embed a discrete `(p, q, s)`-atom into `lp (fun _ : Fin n → ℤ ↦ ℂ) 2`. -/
@[expose] noncomputable def atomToLp2 {n : ℕ} {p : ℝ} {q : ℝ≥0∞} {s : ℕ}
    {Q : Finset (Fin n → ℤ)} {a : (Fin n → ℤ) → ℂ} (ha : IsDiscretePQAtom p q s Q a) :
    lp (fun _ : Fin n → ℤ ↦ ℂ) 2 :=
  finSuppToLp2 (Q.finite_toSet.subset fun j hj ↦
    Finset.mem_coe.mpr (by by_contra hQ; exact hj (ha.eq_zero_of_notMem j hQ)))

@[simp] theorem coe_atomToLp2 {n : ℕ} {p : ℝ} {q : ℝ≥0∞} {s : ℕ} {Q : Finset (Fin n → ℤ)}
    {a : (Fin n → ℤ) → ℂ} (ha : IsDiscretePQAtom p q s Q a) :
    (atomToLp2 ha : (Fin n → ℤ) → ℂ) = a := rfl

/-- Coordinate evaluation of `atomToLp2 ha`. -/
theorem atomToLp2_apply {n : ℕ} {p : ℝ} {q : ℝ≥0∞} {s : ℕ} {Q : Finset (Fin n → ℤ)}
    {a : (Fin n → ℤ) → ℂ} (ha : IsDiscretePQAtom p q s Q a) (j : Fin n → ℤ) :
    atomToLp2 ha j = a j := rfl

/-- Finiteness of the `ℓ²` seminorm for elements of `H^{p, q, s}_{at}(ℤ^n)`. -/
theorem hardy_eLpNorm_two_lt_top {n : ℕ} {p : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1)
    {q : ℝ≥0∞} (hq : 1 ≤ q) {s : ℕ} {f : (Fin n → ℤ) → ℂ}
    (hf : MemDiscreteAtomicHardy n p q s f) : eLpNorm f 2 Measure.count < ⊤ :=
  (eLpNorm_le_discreteAtomicHardyENorm hp₀ hp₁ hq (by
    simpa using ENNReal.ofReal_le_ofReal (hp₁.trans (by norm_num : (1 : ℝ) ≤ 2))) s f).trans_lt
    (ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr hp₀.le) hf.ne)

/-- Embed any element of `H^{p, q, s}_{at}(ℤ^n)` (`0 < p ≤ 1`, `1 ≤ q`) into
`lp (fun _ : Fin n → ℤ ↦ ℂ) 2`. -/
noncomputable def hardyToLp2 {n : ℕ} {p : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1) {q : ℝ≥0∞}
    (hq : 1 ≤ q) {s : ℕ} {f : (Fin n → ℤ) → ℂ} (hf : MemDiscreteAtomicHardy n p q s f) :
    lp (fun _ : Fin n → ℤ ↦ ℂ) 2 :=
  discreteToLp2 (hardy_eLpNorm_two_lt_top hp₀ hp₁ hq hf)

@[simp] theorem coe_hardyToLp2 {n : ℕ} {p : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1) {q : ℝ≥0∞}
    (hq : 1 ≤ q) {s : ℕ} {f : (Fin n → ℤ) → ℂ} (hf : MemDiscreteAtomicHardy n p q s f) :
    (hardyToLp2 hp₀ hp₁ hq hf : (Fin n → ℤ) → ℂ) = f := by dsimp [hardyToLp2, discreteToLp2]

/-- Coordinate evaluation of `hardyToLp2 hp₀ hp₁ hq hf`. -/
theorem hardyToLp2_apply {n : ℕ} {p : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1) {q : ℝ≥0∞}
    (hq : 1 ≤ q) {s : ℕ} {f : (Fin n → ℤ) → ℂ} (hf : MemDiscreteAtomicHardy n p q s f)
    (j : Fin n → ℤ) : hardyToLp2 hp₀ hp₁ hq hf j = f j := by dsimp [hardyToLp2, discreteToLp2]

/-- Identification of `hardyToLp2` with `discreteToLp2`. -/
theorem hardyToLp2_eq_discreteToLp2 {n : ℕ} {p : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1)
    {q : ℝ≥0∞} (hq : 1 ≤ q) {s : ℕ} {f : (Fin n → ℤ) → ℂ}
    (hf : MemDiscreteAtomicHardy n p q s f) :
    hardyToLp2 hp₀ hp₁ hq hf = discreteToLp2 (hardy_eLpNorm_two_lt_top hp₀ hp₁ hq hf) := by
  ext j; rw [hardyToLp2_apply, discreteToLp2_apply]

/-- Squared `ℓ²(ℤ^n)` norm formula `∑' j, ‖b j‖ ^ (2 : ℝ) = ‖b‖ ^ 2`. -/
theorem lp2_norm_sq_eq {n : ℕ} (b : lp (fun _ : Fin n → ℤ ↦ ℂ) 2) :
    ∑' j : Fin n → ℤ, ‖b j‖ ^ (2 : ℝ) = ‖b‖ ^ 2 := by
  have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have h2_eq : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  rw [lp.norm_eq_tsum_rpow h2 b, h2_eq, ← Real.rpow_natCast _ 2,
    ← Real.rpow_mul (tsum_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
    show (1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]

/-- Upper bound `‖atomToLp2 ha‖ ≤ |Q|^{1/2 - 1/p}` for a `(p, q, s)`-atom (`2 ≤ q`). -/
theorem norm_atomToLp2_le {n : ℕ} {p : ℝ} {q : ℝ≥0∞} (hq : 2 ≤ q) {s : ℕ}
    {Q : Finset (Fin n → ℤ)} {a : (Fin n → ℤ) → ℂ} (ha : IsDiscretePQAtom p q s Q a) :
    ‖atomToLp2 ha‖ ≤ (Q.card : ℝ) ^ ((2⁻¹ : ℝ) - p⁻¹) := by
  have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have h2_eq : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  rw [lp.norm_eq_tsum_rpow h2, h2_eq]
  refine (Real.rpow_le_rpow (tsum_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
    (ha.tsum_norm_rpow_le zero_lt_two (by simpa using hq)) (by norm_num)).trans_eq ?_
  rw [← Real.rpow_mul (Nat.cast_nonneg _)]; congr 1; ring

/-- Unit `ℓ²` bound `‖atomToLp2 ha‖ ≤ 1` for a `(p, q, s)`-atom (`0 < p ≤ 1`, `2 ≤ q`). -/
theorem norm_atomToLp2_le_one {n : ℕ} {p : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1)
    {q : ℝ≥0∞} (hq : 2 ≤ q) {s : ℕ} {Q : Finset (Fin n → ℤ)} {a : (Fin n → ℤ) → ℂ}
    (ha : IsDiscretePQAtom p q s Q a) : ‖atomToLp2 ha‖ ≤ 1 := by
  have := (one_le_inv₀ hp₀).mpr hp₁
  exact (norm_atomToLp2_le hq ha).trans (Real.rpow_le_one_of_one_le_of_nonpos
    (by exact_mod_cast ha.isDiscreteCube.card_pos) (by linarith))

/-- Lattice-norm lower bound `R ≤ |j - k₀|` outside the symmetric cube of radius `⌈R⌉`. -/
theorem discreteLatticeNorm_ge_of_notMem_symmCube {n : ℕ} (k₀ : Fin n → ℤ) (R : ℝ) {j : Fin n → ℤ}
    (hj : j ∉ MeasureTheory.discreteSymmCube k₀ (Nat.ceil R)) :
    R ≤ discreteLatticeNorm (j - k₀) := by
  by_contra hlt; push Not at hlt; apply hj
  rw [MeasureTheory.mem_discreteSymmCube_iff_abs]; intro l
  have h1 : |(j l - k₀ l : ℝ)| ≤ discreteLatticeNorm (j - k₀) := by
    simpa [Pi.sub_apply] using abs_coord_le_discreteLatticeNorm (j - k₀) l
  have h2 : ((|j l - k₀ l| : ℤ) : ℝ) ≤ (Nat.ceil R : ℝ) := by
    rw [Int.cast_abs, Int.cast_sub]; exact (h1.trans_lt hlt).le.trans (Nat.le_ceil _)
  exact_mod_cast h2

/-- Single-atom exterior pointwise decay outside `B_Q = {j : |j - k₀| < 2 √n L}` for any
`(s_ker, δ)`-regular discrete Calderón–Zygmund operator. -/
theorem exists_norm_cz_atom_outer_le {n s_ker : ℕ} (hn : 1 ≤ n) {δ : ℝ}
    {T : lp (fun _ : Fin n → ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Fin n → ℤ ↦ ℂ) 2}
    {K : (Fin n → ℤ) → (Fin n → ℤ) → ℂ} (hT : IsDiscreteCZOperator n s_ker δ T K)
    {p : ℝ} (_hp₀ : 0 < p) (_hp₁ : p ≤ 1) {q : ℝ≥0∞} (hq : 1 ≤ q) {s : ℕ} (hs : s_ker ≤ s) :
    ∃ C > (0 : ℝ), ∀ (k₀ : Fin n → ℤ) (L : ℕ), 1 ≤ L → ∀ (a : (Fin n → ℤ) → ℂ)
      (ha : IsDiscretePQAtom p q s (discreteCube k₀ L) a) (j : Fin n → ℤ),
      2 * √(n : ℝ) * (L : ℝ) ≤ discreteLatticeNorm (j - k₀) →
      ‖T (atomToLp2 ha) j‖ ≤
        C * (L : ℝ) ^ ((n : ℝ) + (s_ker : ℝ) + δ - (n : ℝ) / p) *
          (1 + discreteLatticeNorm (j - k₀)) ^ (-(n : ℝ) - (s_ker : ℝ) - δ) := by
  obtain ⟨C_T, hC_T, hTaylor⟩ := exists_discreteNewtonTaylor_remainder_le n s_ker
  have hsqn_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  let C : ℝ := C_T * hT.boundConst * √(n : ℝ) ^ δ
  refine ⟨C, mul_pos (mul_pos hC_T hT.bound_const_pos) (Real.rpow_pos_of_pos hsqn_pos δ),
    fun k₀ L hL a ha j hj ↦ ?_⟩
  let B : ℝ := hT.boundConst * (√(n : ℝ) * (L : ℝ)) ^ δ *
    (1 + discreteLatticeNorm (j - k₀)) ^ (-(n : ℝ) - (s_ker : ℝ) - δ)
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have h1j_nn : 0 ≤ 1 + discreteLatticeNorm (j - k₀) :=
    add_nonneg zero_le_one (discreteLatticeNorm_nonneg _)
  have hB_nn : 0 ≤ B := mul_nonneg (mul_nonneg hT.bound_const_pos.le
    (Real.rpow_nonneg (mul_nonneg hsqn_pos.le hL_pos.le) δ)) (Real.rpow_nonneg h1j_nn _)
  obtain ⟨P, hP_mem, hP_bd⟩ := hTaylor k₀ L hL (fun v ↦ K j v) B hB_nn fun α hα u hu ↦ by
    have hu_norm : discreteLatticeNorm ((k₀ + u) - k₀) ≤ √(n : ℝ) * (L : ℝ) := by
      rw [add_sub_cancel_left]
      exact discreteLatticeNorm_le_sqrt_mul_of_forall_abs_le hL_pos.le fun l ↦ by
        rw [abs_of_nonneg (by exact_mod_cast (hu l).1)]; exact_mod_cast (hu l).2.le
    exact (hT.reg_le α hα j (k₀ + u) k₀ (by linarith)).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (discreteLatticeNorm_nonneg _) hu_norm
        hT.delta_pos.le) hT.bound_const_pos.le) (Real.rpow_nonneg h1j_nn _))
  have hT_eq : T (atomToLp2 ha) j = ∑ k ∈ discreteCube k₀ L, (K j k - P k) * a k := by
    have hsum_k : T (atomToLp2 ha) j = ∑ k ∈ discreteCube k₀ L, K j k * a k := by
      rw [← (hT.kernel_rep (atomToLp2 ha) j).tsum_eq]
      exact tsum_eq_sum fun k hk ↦ by simp [ha.eq_zero_of_notMem k hk]
    rw [hsum_k]; simp_rw [sub_mul, Finset.sum_sub_distrib,
      ha.sum_of_isPolyOfDeg_eq_zero hs ((isPolyOfDeg_def s_ker P).mpr hP_mem), sub_zero]
  have ha_l1 : ∑ k ∈ discreteCube k₀ L, ‖a k‖ ≤ (L : ℝ) ^ ((n : ℝ) - (n : ℝ) / p) := by
    have hts := ha.tsum_norm_rpow_le zero_lt_one (by simpa using hq)
    rw [tsum_eq_sum (s := discreteCube k₀ L) fun k hk ↦ by
        simp [ha.eq_zero_of_notMem k hk]] at hts
    simp only [Real.rpow_one, card_discreteCube, Nat.cast_pow, one_div] at hts
    refine hts.trans_eq ?_; rw [← Real.rpow_natCast (L : ℝ) n,
      ← Real.rpow_mul hL_pos.le]; congr 1; ring
  have hnorm_sum : ‖T (atomToLp2 ha) j‖ ≤
      (C_T * (L : ℝ) ^ s_ker * B) * ∑ k ∈ discreteCube k₀ L, ‖a k‖ := by
    rw [hT_eq]; exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k hk ↦ (norm_mul _ _).trans_le
      (mul_le_mul_of_nonneg_right (hP_bd k hk)
        (norm_nonneg _))).trans_eq (Finset.mul_sum _ _ _).symm)
  refine (hnorm_sum.trans (mul_le_mul_of_nonneg_left ha_l1 (by positivity))).trans_eq ?_
  have hpowL : (L : ℝ) ^ (s_ker : ℕ) * (L : ℝ) ^ δ * (L : ℝ) ^ ((n : ℝ) - (n : ℝ) / p) =
      (L : ℝ) ^ ((n : ℝ) + (s_ker : ℝ) + δ - (n : ℝ) / p) := by
    rw [← Real.rpow_natCast (L : ℝ) s_ker, ← Real.rpow_add hL_pos,
      ← Real.rpow_add hL_pos]; congr 1; ring
  rw [show B = hT.boundConst * (√(n : ℝ) ^ δ * (L : ℝ) ^ δ) *
      (1 + discreteLatticeNorm (j - k₀)) ^ (-(n : ℝ) - (s_ker : ℝ) - δ) by
    dsimp only [B]; rw [Real.mul_rpow hsqn_pos.le hL_pos.le]]
  calc C_T * (L : ℝ) ^ s_ker * (hT.boundConst * (√(n : ℝ) ^ δ * (L : ℝ) ^ δ) *
      (1 + discreteLatticeNorm (j - k₀)) ^ (-(n : ℝ) - (s_ker : ℝ) - δ)) *
      (L : ℝ) ^ ((n : ℝ) - (n : ℝ) / p)
      = C * ((L : ℝ) ^ s_ker * (L : ℝ) ^ δ * (L : ℝ) ^ ((n : ℝ) - (n : ℝ) / p)) *
          (1 + discreteLatticeNorm (j - k₀)) ^ (-(n : ℝ) - (s_ker : ℝ) - δ) := by
            dsimp only [C]; ring
    _ = _ := by rw [hpowL]

private lemma cz_atom_inner_lp_le {n : ℕ}
    (T : lp (fun _ : Fin n → ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Fin n → ℤ ↦ ℂ) 2)
    {p : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1) {q : ℝ≥0∞} (hq : 2 ≤ q) {s : ℕ}
    (k₀ : Fin n → ℤ) {L : ℕ} (hL : 1 ≤ L) (a : (Fin n → ℤ) → ℂ)
    (ha : IsDiscretePQAtom p q s (discreteCube k₀ L) a) :
    ∑ j ∈ MeasureTheory.discreteSymmCube k₀ (Nat.ceil (2 * √(n : ℝ) * (L : ℝ))),
        ‖T (atomToLp2 ha) j‖ ^ p ≤ ‖T‖ ^ p * ((4 * √(n : ℝ) + 3) ^ n) ^ (1 - p / 2) := by
  let R_B : ℕ := Nat.ceil (2 * √(n : ℝ) * (L : ℝ))
  let S_B : Finset (Fin n → ℤ) := MeasureTheory.discreteSymmCube k₀ R_B
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hL_ge1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hSB_card : (S_B.card : ℝ) ≤ (4 * √(n : ℝ) + 3) ^ n * (L : ℝ) ^ n := by
    have hRB_lt : (R_B : ℝ) < 2 * √(n : ℝ) * (L : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
    rw [show S_B = MeasureTheory.discreteSymmCube k₀ R_B from rfl,
      MeasureTheory.card_discreteSymmCube, Nat.cast_pow]
    push_cast; exact (pow_le_pow_left₀ (by positivity) (by nlinarith) n).trans_eq (mul_pow _ _ _)
  have hconj :=
    Real.HolderConjugate.conjExponent ((one_lt_div hp₀).mpr (by linarith) : 1 < (2 : ℝ) / p)
  have hqp_inv : 1 / (2 / p).conjExponent = 1 - p / 2 := by
    have hinv := hconj.inv_add_inv_eq_one; rw [← one_div, one_div_div, ← one_div] at hinv; linarith
  have hhol := Real.inner_le_Lp_mul_Lq S_B (fun j ↦ ‖T (atomToLp2 ha) j‖ ^ p)
    (fun _ ↦ (1 : ℝ)) hconj
  simp only [abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), abs_one, Real.one_rpow,
    mul_one, Finset.sum_const, nsmul_eq_mul] at hhol
  have hpow2 : ∀ j ∈ S_B, (‖T (atomToLp2 ha) j‖ ^ p) ^ (2 / p) = ‖T (atomToLp2 ha) j‖ ^ (2 : ℝ) :=
    fun j _ ↦ by rw [← Real.rpow_mul (norm_nonneg _), mul_div_cancel₀ _ hp₀.ne']
  have hsumm : Summable fun j : Fin n → ℤ ↦ ‖T (atomToLp2 ha) j‖ ^ (2 : ℝ) :=
    (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp (lp.memℓp (T (atomToLp2 ha)))
  have hsum_sq : ∑ j ∈ S_B, (‖T (atomToLp2 ha) j‖ ^ p) ^ (2 / p) ≤
      ‖T‖ ^ 2 * (L : ℝ) ^ ((n : ℝ) * (1 - 2 / p)) := by
    rw [Finset.sum_congr rfl hpow2]
    have hle_lp2 := (hsumm.sum_le_tsum S_B fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _).trans_eq
      (lp2_norm_sq_eq (T (atomToLp2 ha)))
    have ha_l2 : ‖atomToLp2 ha‖ ^ 2 ≤ (L : ℝ) ^ ((n : ℝ) * (1 - 2 / p)) := by
      refine (pow_le_pow_left₀ (norm_nonneg _) (norm_atomToLp2_le hq ha) 2).trans_eq ?_
      rw [card_discreteCube, Nat.cast_pow, ← Real.rpow_natCast (L : ℝ) n,
        ← Real.rpow_mul hL_pos.le, ← Real.rpow_natCast _ 2,
          ← Real.rpow_mul hL_pos.le]; congr 1; ring
    exact hle_lp2.trans (((pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm _) 2).trans_eq
      (mul_pow _ _ 2)).trans (mul_le_mul_of_nonneg_left ha_l2 (sq_nonneg _)))
  have hrp_sq : (∑ j ∈ S_B, (‖T (atomToLp2 ha) j‖ ^ p) ^ (2 / p)) ^ (1 / (2 / p)) ≤
      ‖T‖ ^ p * (L : ℝ) ^ ((n : ℝ) * (p / 2 - 1)) := by
    refine (Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg
      (Real.rpow_nonneg (norm_nonneg _) _) _) hsum_sq (by positivity)).trans_eq ?_
    rw [one_div_div, Real.mul_rpow (sq_nonneg _) (Real.rpow_nonneg hL_pos.le _),
      ← Real.rpow_natCast ‖T‖ 2, ← Real.rpow_mul (norm_nonneg _), ← Real.rpow_mul hL_pos.le]
    exact congrArg₂ (· * ·) (congrArg (‖T‖ ^ ·) (by ring))
      (congrArg ((L : ℝ) ^ ·) (by field_simp [hp₀.ne']))
  have hcard_qp : (S_B.card : ℝ) ^ (1 / (2 / p).conjExponent) ≤
      ((4 * √(n : ℝ) + 3) ^ n) ^ (1 - p / 2) * (L : ℝ) ^ ((n : ℝ) * (1 - p / 2)) := by
    rw [hqp_inv]; refine (Real.rpow_le_rpow (Nat.cast_nonneg _) hSB_card (by linarith)).trans_eq ?_
    rw [Real.mul_rpow (by positivity) (pow_nonneg hL_pos.le n),
      ← Real.rpow_natCast (L : ℝ) n, ← Real.rpow_mul hL_pos.le]
  refine hhol.trans ((mul_le_mul hrp_sq hcard_qp (by positivity) (by positivity)).trans_eq ?_)
  have hL_canc : (L : ℝ) ^ ((n : ℝ) * (p / 2 - 1)) * (L : ℝ) ^ ((n : ℝ) * (1 - p / 2)) = 1 := by
    rw [← Real.rpow_add hL_pos, show (n : ℝ) * (p / 2 - 1) + (n : ℝ) * (1 - p / 2) = 0 by ring,
      Real.rpow_zero]
  calc ‖T‖ ^ p * (L : ℝ) ^ ((n : ℝ) * (p / 2 - 1)) *
      (((4 * √(n : ℝ) + 3) ^ n) ^ (1 - p / 2) * (L : ℝ) ^ ((n : ℝ) * (1 - p / 2)))
      = ‖T‖ ^ p * ((4 * √(n : ℝ) + 3) ^ n) ^ (1 - p / 2) *
          ((L : ℝ) ^ ((n : ℝ) * (p / 2 - 1)) * (L : ℝ) ^ ((n : ℝ) * (1 - p / 2))) := by ring
    _ = _ := by rw [hL_canc, mul_one]

/-- Uniform `ℓ^p(ℤ^n)` energy bound on single `(p, q, s)`-atoms (`2 ≤ q`, `s_ker ≤ s`) for any
`(s_ker, δ)`-regular discrete Calderón–Zygmund operator whenever `n (p⁻¹ - 1) < s_ker + δ`. -/
theorem exists_tsum_cz_atom_rpow_le {n s_ker : ℕ} (hn : 1 ≤ n) {δ : ℝ}
    {T : lp (fun _ : Fin n → ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Fin n → ℤ ↦ ℂ) 2}
    {K : (Fin n → ℤ) → (Fin n → ℤ) → ℂ} (hT : IsDiscreteCZOperator n s_ker δ T K)
    {p : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1) (hp_ker : (n : ℝ) * (p⁻¹ - 1) < (s_ker : ℝ) + δ)
    {q : ℝ≥0∞} (hq : 2 ≤ q) {s : ℕ} (hs : s_ker ≤ s) :
    ∃ C > (0 : ℝ), ∀ (k₀ : Fin n → ℤ) (L : ℕ), 1 ≤ L → ∀ (a : (Fin n → ℤ) → ℂ)
      (ha : IsDiscretePQAtom p q s (discreteCube k₀ L) a),
      Summable (fun j : Fin n → ℤ ↦ ‖T (atomToLp2 ha) j‖ ^ p) ∧
        ∑' j : Fin n → ℤ, ‖T (atomToLp2 ha) j‖ ^ p ≤ C := by
  obtain ⟨C_out, hC_out, h_outer⟩ :=
    exists_norm_cz_atom_outer_le hn hT hp₀ hp₁ ((by norm_num : (1 : ℝ≥0∞) ≤ 2).trans hq) hs
  let α_p : ℝ := p * ((s_ker : ℝ) + δ - (n : ℝ) * (p⁻¹ - 1))
  have hα_p : 0 < α_p := mul_pos hp₀ (sub_pos.mpr hp_ker)
  let C_sh : ℝ := (5 : ℝ) ^ n + (9 : ℝ) ^ n * (1 - (2 : ℝ) ^ (-α_p))⁻¹
  have hC_sh_pos : 0 < C_sh := by
    have : (2 : ℝ) ^ (-α_p) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    have : 0 < 1 - (2 : ℝ) ^ (-α_p) := by linarith
    positivity
  let C_in : ℝ := ‖T‖ ^ p * ((4 * √(n : ℝ) + 3) ^ n) ^ (1 - p / 2)
  let C_ext : ℝ := C_out ^ p * (2 : ℝ) ^ ((n : ℝ) + α_p) * C_sh
  refine ⟨C_in + C_ext, by positivity, fun k₀ L hL a ha ↦ ?_⟩
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hL_ge1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  let R_B : ℕ := Nat.ceil (2 * √(n : ℝ) * (L : ℝ))
  let S_B : Finset (Fin n → ℤ) := MeasureTheory.discreteSymmCube k₀ R_B
  have hSB_cover : ∀ j ∉ S_B, 2 * √(n : ℝ) * (L : ℝ) ≤ discreteLatticeNorm (j - k₀) :=
    fun j hj ↦ discreteLatticeNorm_ge_of_notMem_symmCube k₀ _ hj
  obtain ⟨hsh_sum, hsh_tsum⟩ := latticeShell_summable_and_tsum_le k₀ hL_ge1 hα_p
  let coeff : ℝ := C_out ^ p * (2 : ℝ) ^ ((n : ℝ) + α_p) * (L : ℝ) ^ (-(n : ℝ))
  have hcoeff_nn : 0 ≤ coeff := mul_nonneg (mul_nonneg (Real.rpow_nonneg hC_out.le _)
    (Real.rpow_nonneg (by norm_num) _)) (Real.rpow_nonneg hL_pos.le _)
  have hg_bd_nn : ∀ j : Fin n → ℤ,
      0 ≤ coeff * (1 + discreteLatticeNorm (j - k₀) / (L : ℝ)) ^ (-(n : ℝ) - α_p) := fun j ↦
    mul_nonneg hcoeff_nn (Real.rpow_nonneg
      (add_nonneg zero_le_one (div_nonneg (discreteLatticeNorm_nonneg _) hL_pos.le)) _)
  let g_ext : (Fin n → ℤ) → ℝ := fun j ↦
    if j ∈ S_B then 0 else coeff * (1 + discreteLatticeNorm (j - k₀) / (L : ℝ)) ^ (-(n : ℝ) - α_p)
  have hg_ext_sum : Summable g_ext :=
    Summable.of_nonneg_of_le
      (fun j ↦ by dsimp only [g_ext]; split_ifs <;> [exact le_rfl; exact hg_bd_nn j])
      (fun j ↦ by dsimp only [g_ext]; split_ifs <;> [exact hg_bd_nn j; exact le_rfl])
      (hsh_sum.mul_left coeff)
  have h_outer_pt : ∀ j ∉ S_B, ‖T (atomToLp2 ha) j‖ ^ p ≤ g_ext j := fun j hj ↦ by
    dsimp only [g_ext]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj]
    have h1j_nn : 0 ≤ 1 + discreteLatticeNorm (j - k₀) :=
      add_nonneg zero_le_one (discreteLatticeNorm_nonneg _)
    have h1d_pos : 0 < 1 + discreteLatticeNorm (j - k₀) / (L : ℝ) :=
      add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg (discreteLatticeNorm_nonneg _) hL_pos.le)
    have hrp := Real.rpow_le_rpow (norm_nonneg _)
      (h_outer k₀ L hL a ha j (hSB_cover j hj)) hp₀.le
    rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg h1j_nn _),
      Real.mul_rpow hC_out.le (Real.rpow_nonneg hL_pos.le _), ← Real.rpow_mul hL_pos.le,
      ← Real.rpow_mul h1j_nn,
      show (-(n : ℝ) - (s_ker : ℝ) - δ) * p = -(n : ℝ) - α_p by
        dsimp only [α_p]; field_simp [hp₀.ne']; ring] at hrp
    have hnorm_ge : (L : ℝ) / 2 * (1 + discreteLatticeNorm (j - k₀) / (L : ℝ)) ≤
        1 + discreteLatticeNorm (j - k₀) := by
      have hsq1 : (1 : ℝ) ≤ √(n : ℝ) := by
        simpa using Real.sqrt_le_sqrt (by exact_mod_cast hn : (1 : ℝ) ≤ n)
      have h2L : 2 * (L : ℝ) ≤ discreteLatticeNorm (j - k₀) :=
        (by nlinarith : 2 * (L : ℝ) ≤ 2 * √(n : ℝ) * (L : ℝ)).trans (hSB_cover j hj)
      rw [mul_add, mul_one, show (L : ℝ) / 2 * (discreteLatticeNorm (j - k₀) / (L : ℝ)) =
        discreteLatticeNorm (j - k₀) / 2 by field_simp [hL_pos.ne']]; linarith
    have hL2_inv : ((L : ℝ) / 2) ^ (-(n : ℝ) - α_p) =
        ((L : ℝ) ^ ((n : ℝ) + α_p))⁻¹ * (2 : ℝ) ^ ((n : ℝ) + α_p) := by
      rw [div_eq_mul_inv, Real.mul_rpow hL_pos.le (by norm_num),
        show -(n : ℝ) - α_p = -((n : ℝ) + α_p) by ring, Real.rpow_neg hL_pos.le,
        Real.rpow_neg (by norm_num), Real.inv_rpow (by norm_num), inv_inv]
    have hrp_base := Real.rpow_le_rpow_of_nonpos (mul_pos (half_pos hL_pos) h1d_pos)
      hnorm_ge (by linarith : -(n : ℝ) - α_p ≤ 0)
    rw [Real.mul_rpow (div_nonneg hL_pos.le (by norm_num)) h1d_pos.le, hL2_inv] at hrp_base
    have hL_tot : (L : ℝ) ^ (((n : ℝ) + (s_ker : ℝ) + δ - (n : ℝ) / p) * p) *
        ((L : ℝ) ^ ((n : ℝ) + α_p))⁻¹ = (L : ℝ) ^ (-(n : ℝ)) := by
      rw [← Real.rpow_neg hL_pos.le, ← Real.rpow_add hL_pos]
      congr 1; dsimp only [α_p]; field_simp [hp₀.ne']; ring
    refine hrp.trans ((mul_le_mul_of_nonneg_left hrp_base (by positivity)).trans_eq ?_)
    dsimp only [coeff]; rw [← hL_tot]; ring
  have h_tot_pt : ∀ j : Fin n → ℤ, ‖T (atomToLp2 ha) j‖ ^ p ≤
      (if j ∈ S_B then ‖T (atomToLp2 ha) j‖ ^ p else 0) + g_ext j := fun j ↦ by
    by_cases hj : j ∈ S_B
    · have : 0 ≤ g_ext j := by dsimp only [g_ext]; simp [hj]
      simp [hj, this]
    · simp only [hj, ↓reduceIte, zero_add]; exact h_outer_pt j hj
  have h_in_sum : Summable fun j : Fin n → ℤ ↦ if j ∈ S_B then ‖T (atomToLp2 ha) j‖ ^ p else 0 :=
    summable_of_ne_finset_zero (s := S_B) fun j hj ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hj
  have h_summ : Summable fun j : Fin n → ℤ ↦ ‖T (atomToLp2 ha) j‖ ^ p :=
    Summable.of_nonneg_of_le (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) h_tot_pt
      (h_in_sum.add hg_ext_sum)
  refine ⟨h_summ, ?_⟩
  have hts_le := h_summ.tsum_le_tsum h_tot_pt (h_in_sum.add hg_ext_sum)
  rw [Summable.tsum_add h_in_sum hg_ext_sum,
    tsum_eq_sum (s := S_B) fun j hj ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hj,
    Finset.sum_congr rfl fun j hj ↦ ite_eq_left_iff.mpr fun h ↦ absurd hj h] at hts_le
  have hg_le : ∑' j : Fin n → ℤ, g_ext j ≤ C_ext := by
    have hts1 := hg_ext_sum.tsum_le_tsum
      (fun j ↦ by dsimp only [g_ext]; split_ifs <;> [exact hg_bd_nn j; exact le_rfl])
      (hsh_sum.mul_left coeff)
    rw [tsum_mul_left] at hts1
    refine hts1.trans ((mul_le_mul_of_nonneg_left hsh_tsum hcoeff_nn).trans_eq ?_)
    have hL_canc : (L : ℝ) ^ (-(n : ℝ)) * (L : ℝ) ^ n = 1 := by
      rw [← Real.rpow_natCast (L : ℝ) n, ← Real.rpow_add hL_pos]; simp
    dsimp only [coeff, C_ext, C_sh]
    rw [show C_out ^ p * (2 : ℝ) ^ ((n : ℝ) + α_p) * (L : ℝ) ^ (-(n : ℝ)) *
        (((5 : ℝ) ^ n + (9 : ℝ) ^ n * (1 - (2 : ℝ) ^ (-α_p))⁻¹) * (L : ℝ) ^ n) =
        C_out ^ p * (2 : ℝ) ^ ((n : ℝ) + α_p) *
          ((5 : ℝ) ^ n + (9 : ℝ) ^ n * (1 - (2 : ℝ) ^ (-α_p))⁻¹) *
          ((L : ℝ) ^ (-(n : ℝ)) * (L : ℝ) ^ n) by ring, hL_canc, mul_one]
  exact hts_le.trans (add_le_add (cz_atom_inner_lp_le T hp₀ hp₁ hq k₀ hL a ha) hg_le)

private noncomputable def lp2EvalCLM {n : ℕ} (j : Fin n → ℤ) :
    lp (fun _ : Fin n → ℤ ↦ ℂ) 2 →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun b ↦ b j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 fun b ↦ by change ‖b j‖ ≤ 1 * ‖b‖; rw [one_mul]; exact lp.norm_apply_le_norm (by norm_num) b j

private lemma lp2EvalCLM_apply {n : ℕ} (j : Fin n → ℤ) (b : lp (fun _ : Fin n → ℤ ↦ ℂ) 2) :
    lp2EvalCLM j b = b j := rfl

/-- Coordinatewise convergence of `T` along an `H^{p, q, s}_{at}(ℤ^n)` atomic decomposition
(`2 ≤ q`). -/
theorem hasSum_cz_decomp_coord {n : ℕ} {p : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1)
    {q : ℝ≥0∞} {s : ℕ}
    (T : lp (fun _ : Fin n → ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Fin n → ℤ ↦ ℂ) 2)
    {f : (Fin n → ℤ) → ℂ} (hf₂ : eLpNorm f 2 Measure.count < ⊤)
    {lam : ℕ → ℂ} {Q : ℕ → Finset (Fin n → ℤ)} {a : ℕ → (Fin n → ℤ) → ℂ}
    (hdec : IsDiscreteAtomicDecomp p q s f lam Q a) (hq2 : 2 ≤ q) (j : Fin n → ℤ) :
    HasSum (fun k : ℕ ↦ lam k * T (atomToLp2 (hdec.atom k)) j) (T (discreteToLp2 hf₂) j) := by
  have hsum_lp2 : Summable fun k : ℕ ↦ lam k • atomToLp2 (hdec.atom k) :=
    Summable.of_norm_bounded (hdec.summable_lam hp₀ hp₁) fun k ↦ by
      rw [norm_smul]
      exact mul_le_of_le_one_right (norm_nonneg _) (norm_atomToLp2_le_one hp₀ hp₁ hq2 (hdec.atom k))
  have hS_eq : ∑' k : ℕ, lam k • atomToLp2 (hdec.atom k) = discreteToLp2 hf₂ := by
    ext i
    have hev_i := ((lp2EvalCLM i).hasSum hsum_lp2.hasSum).congr_fun fun k ↦ by
      rw [lp2EvalCLM_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, atomToLp2_apply]
    rw [discreteToLp2_apply]; exact hev_i.unique (hdec.hasSum i)
  exact (((lp2EvalCLM j).comp T).hasSum (hS_eq ▸ hsum_lp2.hasSum)).congr_fun fun k ↦ by
    rw [ContinuousLinearMap.comp_apply, lp2EvalCLM_apply, map_smul, lp.coeFn_smul, Pi.smul_apply,
      smul_eq_mul]

/-- General `H^{p, q, s}_{at}(ℤ^n) → ℓ^p(ℤ^n)` boundedness (`eLpNorm` version) for any
`(s_ker, δ)`-regular discrete Calderón–Zygmund operator, all `1 ≤ n`, `0 < p ≤ 1` with
`n (p⁻¹ - 1) < s_ker + δ`, and all admissible `(q, s)`. -/
theorem exists_lp_eLpNorm_le_discreteAtomicHardyENorm_of_cz {n s_ker : ℕ} (hn : 1 ≤ n) {δ : ℝ}
    {T : lp (fun _ : Fin n → ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Fin n → ℤ ↦ ℂ) 2}
    {K : (Fin n → ℤ) → (Fin n → ℤ) → ℂ} (hT : IsDiscreteCZOperator n s_ker δ T K)
    {p : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1) (hp_ker : (n : ℝ) * (p⁻¹ - 1) < (s_ker : ℝ) + δ)
    {q : ℝ≥0∞} (hq : 1 ≤ q) (hpq : ENNReal.ofReal p < q) {s : ℕ} (hs : discreteHardyOrder n p ≤ s) :
    ∃ C > (0 : ℝ), ∀ (f : (Fin n → ℤ) → ℂ) (hf₂ : eLpNorm f 2 Measure.count < ⊤),
      eLpNorm (⇑(T (discreteToLp2 hf₂))) (ENNReal.ofReal p) Measure.count ≤
        ENNReal.ofReal C * discreteAtomicHardyENorm n p q s f := by
  obtain ⟨C_at, hC_at, h_at⟩ :=
    exists_tsum_cz_atom_rpow_le hn hT hp₀ hp₁ hp_ker (q := ∞) le_top (s := s_ker) le_rfl
  have hs_ker : discreteHardyOrder n p ≤ s_ker := by
    have h1 := discreteHardyOrder_le (n := n) hp₀ hp₁
    have h2 : (discreteHardyOrder n p : ℝ) < (s_ker : ℝ) + 1 := by linarith [hT.delta_le_one]
    exact_mod_cast Nat.lt_succ_iff.mp (by exact_mod_cast h2 : discreteHardyOrder n p < s_ker + 1)
  obtain ⟨C_eqv, hC_eqv, _, _, heqv⟩ := discreteAtomicHardyEPow_equiv_of_admissible hn hp₀ hp₁
    le_top (by simp) hq hpq hs_ker hs
  let C : ℝ := (C_at * C_eqv) ^ (1 / p)
  refine ⟨C, Real.rpow_pos_of_pos (mul_pos hC_at hC_eqv) _, fun f hf₂ ↦ ?_⟩
  by_cases hf : MemDiscreteAtomicHardy n p q s f
  · have h_epow : ∀ lam Q a, IsDiscreteAtomicDecomp p ∞ s_ker f lam Q a →
        ∑' j : Fin n → ℤ, ‖T (discreteToLp2 hf₂) j‖ₑ ^ p ≤
          ENNReal.ofReal C_at * ∑' k : ℕ, ‖lam k‖ₑ ^ p := fun lam Q a hdec ↦ by
      have hatom_bd : ∀ k : ℕ, ∑' j : Fin n → ℤ, ‖T (atomToLp2 (hdec.atom k)) j‖ₑ ^ p ≤
          ENNReal.ofReal C_at := fun k ↦ by
        obtain ⟨k₀, L, hL, hQ_eq⟩ := (isDiscreteCube_def _).mp (hdec.atom k).isDiscreteCube
        let ha' : IsDiscretePQAtom p ∞ s_ker (discreteCube k₀ L) (a k) := hQ_eq ▸ hdec.atom k
        obtain ⟨hs_k, hts_k⟩ := h_at k₀ L hL (a k) ha'
        rw [show atomToLp2 (hdec.atom k) = atomToLp2 ha' from lp.ext rfl,
          show (∑' j : Fin n → ℤ, ‖T (atomToLp2 ha') j‖ₑ ^ p) =
            ENNReal.ofReal (∑' j : Fin n → ℤ, ‖T (atomToLp2 ha') j‖ ^ p) by
          rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hs_k]
          exact tsum_congr fun j ↦ by
            rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp₀.le]]
        exact ENNReal.ofReal_le_ofReal hts_k
      have hterm : ∀ j : Fin n → ℤ, ‖T (discreteToLp2 hf₂) j‖ₑ ^ p ≤
          ∑' k : ℕ, ‖lam k‖ₑ ^ p * ‖T (atomToLp2 (hdec.atom k)) j‖ₑ ^ p := fun j ↦ by
        have hs_j : Summable fun k : ℕ ↦ ‖lam k * T (atomToLp2 (hdec.atom k)) j‖ :=
          Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ by
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_left ((lp.norm_apply_le_norm (by norm_num) _ j).trans
              ((T.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _)
                (norm_atomToLp2_le_one hp₀ hp₁ le_top (hdec.atom k))))) (norm_nonneg _))
            ((hdec.summable_lam hp₀ hp₁).mul_right ‖T‖)
        have hnorm_le : ‖T (discreteToLp2 hf₂) j‖ ≤
            ∑' k : ℕ, ‖lam k * T (atomToLp2 (hdec.atom k)) j‖ := by
          rw [← (hasSum_cz_decomp_coord hp₀ hp₁ T hf₂ hdec le_top j).tsum_eq]
          exact norm_tsum_le_tsum_norm hs_j
        have henorm_le : ‖T (discreteToLp2 hf₂) j‖ₑ ≤
            ∑' k : ℕ, ‖lam k * T (atomToLp2 (hdec.atom k)) j‖ₑ := by
          rw [← ofReal_norm, show (∑' k : ℕ, ‖lam k * T (atomToLp2 (hdec.atom k)) j‖ₑ) =
              ENNReal.ofReal (∑' k : ℕ, ‖lam k * T (atomToLp2 (hdec.atom k)) j‖) by
            rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) hs_j]
            exact tsum_congr fun k ↦ (ofReal_norm _).symm]
          exact ENNReal.ofReal_le_ofReal hnorm_le
        have hlq := ENNReal.Lq_le_Lp_tsum (fun k ↦ ‖lam k * T (atomToLp2 (hdec.atom k)) j‖ₑ) hp₀ hp₁
        simp only [ENNReal.rpow_one, one_div_one] at hlq
        have h2 := ENNReal.rpow_le_rpow hlq hp₀.le
        rw [← ENNReal.rpow_mul, one_div_mul_cancel hp₀.ne', ENNReal.rpow_one] at h2
        refine (ENNReal.rpow_le_rpow henorm_le hp₀.le).trans (h2.trans_eq ?_)
        exact tsum_congr fun k ↦ by rw [eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ hp₀.le]
      calc ∑' j : Fin n → ℤ, ‖T (discreteToLp2 hf₂) j‖ₑ ^ p
          ≤ ∑' k : ℕ, ‖lam k‖ₑ ^ p * ∑' j : Fin n → ℤ, ‖T (atomToLp2 (hdec.atom k)) j‖ₑ ^ p := by
            refine (tsum_le_tsum hterm).trans_eq ?_; rw [tsum_comm]
            exact tsum_congr fun _ ↦ ENNReal.tsum_mul_left
        _ ≤ ∑' k : ℕ, ‖lam k‖ₑ ^ p * ENNReal.ofReal C_at :=
            tsum_le_tsum fun k ↦ mul_le_mul_of_nonneg_left (hatom_bd k) bot_le
        _ = ENNReal.ofReal C_at * ∑' k : ℕ, ‖lam k‖ₑ ^ p := by rw [ENNReal.tsum_mul_right, mul_comm]
    have h_epow' : ∑' j : Fin n → ℤ, ‖T (discreteToLp2 hf₂) j‖ₑ ^ p ≤
        ENNReal.ofReal C_at * discreteAtomicHardyEPow n p ∞ s_ker f := by
      have hC_ne0 : ENNReal.ofReal C_at ≠ 0 := (ENNReal.ofReal_pos.mpr hC_at).ne'
      have hinv : (ENNReal.ofReal C_at)⁻¹ * (∑' j : Fin n → ℤ, ‖T (discreteToLp2 hf₂) j‖ₑ ^ p) ≤
          discreteAtomicHardyEPow n p ∞ s_ker f :=
        le_iInf fun lam ↦ le_iInf fun Q ↦ le_iInf fun a ↦ le_iInf fun hdec ↦ by
          have h1 := mul_le_mul' (le_refl (ENNReal.ofReal C_at)⁻¹) (h_epow lam Q a hdec)
          rwa [← mul_assoc, ENNReal.inv_mul_cancel hC_ne0 ENNReal.ofReal_ne_top, one_mul] at h1
      have h2 := mul_le_mul' (le_refl (ENNReal.ofReal C_at)) hinv
      rwa [← mul_assoc, ENNReal.mul_inv_cancel hC_ne0 ENNReal.ofReal_ne_top, one_mul] at h2
    have h_epow_q := h_epow'.trans ((mul_le_mul_of_nonneg_left (heqv f).1 bot_le).trans_eq
      (by rw [← mul_assoc, ← ENNReal.ofReal_mul hC_at.le]))
    rw [eLpNorm_count_eq_tsum (ENNReal.ofReal_pos.mpr hp₀).ne' ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hp₀.le]
    refine (ENNReal.rpow_le_rpow h_epow_q (one_div_nonneg.mpr hp₀.le)).trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp₀.le),
      ← ENNReal.ofReal_rpow_of_nonneg (by positivity) (one_div_nonneg.mpr hp₀.le),
      discreteAtomicHardyENorm_def]
  · have htop : discreteAtomicHardyEPow n p q s f = ⊤ := by
      by_contra hlt; exact hf (lt_top_iff_ne_top.mpr hlt)
    rw [discreteAtomicHardyENorm_def, htop, ENNReal.top_rpow_of_pos (one_div_pos.mpr hp₀),
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (mul_pos hC_at hC_eqv) _)).ne']
    exact le_top

/-- Dot-notation `H^{p, q, s}_{at}(ℤ^n) → ℓ^p(ℤ^n)` continuity theorem for any
`(s_ker, δ)`-regular discrete Calderón–Zygmund operator. -/
theorem IsDiscreteCZOperator.lp_bound_of_memDiscreteAtomicHardy {n s_ker : ℕ} (hn : 1 ≤ n) {δ : ℝ}
    {T : lp (fun _ : Fin n → ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Fin n → ℤ ↦ ℂ) 2}
    {K : (Fin n → ℤ) → (Fin n → ℤ) → ℂ} (hT : IsDiscreteCZOperator n s_ker δ T K)
    {p : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1) (hp_ker : (n : ℝ) * (p⁻¹ - 1) < (s_ker : ℝ) + δ)
    {q : ℝ≥0∞} (hq : 1 ≤ q) (hpq : ENNReal.ofReal p < q) {s : ℕ} (hs : discreteHardyOrder n p ≤ s) :
    ∃ C > (0 : ℝ), ∀ (f : (Fin n → ℤ) → ℂ) (hf : MemDiscreteAtomicHardy n p q s f),
      Summable (fun j : Fin n → ℤ ↦ ‖T (hardyToLp2 hp₀ hp₁ hq hf) j‖ ^ p) ∧
        (∑' j : Fin n → ℤ, ‖T (hardyToLp2 hp₀ hp₁ hq hf) j‖ ^ p) ^ (1 / p) ≤
          C * discreteAtomicHardyNorm n p q s f := by
  obtain ⟨C, hC, hbound⟩ :=
    exists_lp_eLpNorm_le_discreteAtomicHardyENorm_of_cz hn hT hp₀ hp₁ hp_ker hq hpq hs
  refine ⟨C, hC, fun f hf ↦ ?_⟩
  have he : eLpNorm (⇑(T (hardyToLp2 hp₀ hp₁ hq hf))) (ENNReal.ofReal p) Measure.count ≤
      ENNReal.ofReal C * discreteAtomicHardyENorm n p q s f := by
    rw [hardyToLp2_eq_discreteToLp2]; exact hbound f (hardy_eLpNorm_two_lt_top hp₀ hp₁ hq hf)
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp₀).ne'
  have hnorm_lt : discreteAtomicHardyENorm n p q s f < ⊤ :=
    ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr hp₀.le) hf.ne
  have he_lt := he.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hnorm_lt)
  have hts_ne : (∑' j : Fin n → ℤ, ‖T (hardyToLp2 hp₀ hp₁ hq hf) j‖ₑ ^ p) ≠ ⊤ := by
    rw [eLpNorm_count_eq_tsum hp0 ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp₀.le] at he_lt
    exact (ENNReal.rpow_lt_top_iff_of_pos (one_div_pos.mpr hp₀)).mp he_lt |>.ne
  have hterm : ∀ j, ‖T (hardyToLp2 hp₀ hp₁ hq hf) j‖ₑ ^ p =
      ((‖T (hardyToLp2 hp₀ hp₁ hq hf) j‖₊ ^ p : ℝ≥0) : ℝ≥0∞) := fun j ↦ by
    rw [ENNReal.coe_rpow_of_nonneg _ hp₀.le, eNorm_eq_nnNorm]
  simp_rw [hterm, ENNReal.tsum_coe_ne_top_iff_summable, ← NNReal.summable_coe,
    NNReal.coe_rpow, coe_nnNorm] at hts_ne
  refine ⟨hts_ne, ?_⟩
  have he_eq : eLpNorm (⇑(T (hardyToLp2 hp₀ hp₁ hq hf))) (ENNReal.ofReal p) Measure.count =
      ENNReal.ofReal ((∑' j : Fin n → ℤ, ‖T (hardyToLp2 hp₀ hp₁ hq hf) j‖ ^ p) ^ (1 / p)) := by
    rw [eLpNorm_count_eq_tsum hp0 ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp₀.le,
      ← ENNReal.ofReal_rpow_of_nonneg (tsum_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
        (one_div_nonneg.mpr hp₀.le),
      ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hts_ne]
    congr 1; exact tsum_congr fun j ↦ by
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp₀.le]
  have htr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hnorm_lt.ne)
    (he_eq ▸ he)
  rwa [ENNReal.toReal_ofReal (Real.rpow_nonneg (tsum_nonneg fun _ ↦
    Real.rpow_nonneg (norm_nonneg _) _) _), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hC.le] at htr

example : IsDiscreteCZOperator 1 0 1
    (ContinuousLinearMap.id ℂ (lp (fun _ : Fin 1 → ℤ ↦ ℂ) 2))
    (fun j k ↦ if j = k then 1 else 0) := by
  refine ⟨zero_lt_one, le_rfl, fun a j ↦ ?_, 1, zero_lt_one, fun j k ↦ ?_,
    fun α hα j k k₀ hdist ↦ ?_⟩
  · exact (hasSum_ite_eq j (a j)).congr_fun fun k ↦ by by_cases h : j = k <;> simp [h, eq_comm]
  · by_cases hjk : j = k
    · subst hjk; simp [discreteLatticeNorm_zero]
    · simp only [hjk, ↓reduceIte, norm_zero, one_mul]
      exact Real.rpow_nonneg (by linarith [discreteLatticeNorm_nonneg (j - k)]) _
  · have hα0 : α = 0 := funext fun i ↦ Nat.eq_zero_of_le_zero
      ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans hα.le)
    subst hα0; simp only [discreteFwdDiff_zero]
    have h_nn : 0 ≤ 1 * discreteLatticeNorm (k - k₀) ^ (1 : ℝ) *
        (1 + discreteLatticeNorm (j - k₀)) ^ (-(1 : ℝ) - (0 : ℕ) - 1) :=
      mul_nonneg (mul_nonneg zero_le_one (Real.rpow_nonneg (discreteLatticeNorm_nonneg _) _))
        (Real.rpow_nonneg (by linarith [discreteLatticeNorm_nonneg (j - k₀)]) _)
    by_cases hkk₀ : k = k₀
    · subst hkk₀; simp [discreteLatticeNorm_zero]
    · have hpos : 0 < discreteLatticeNorm (k - k₀) :=
        discreteLatticeNorm_pos_iff.mpr (sub_ne_zero.mpr hkk₀)
      have hjk₀ : j ≠ k₀ := fun h ↦ by
        have : discreteLatticeNorm (j - k₀) = 0 := by simp [h, discreteLatticeNorm_zero]
        linarith
      have htri : discreteLatticeNorm (j - k₀) ≤
          discreteLatticeNorm (j - k) + discreteLatticeNorm (k - k₀) := by
        simpa [sub_add_sub_cancel] using discreteLatticeNorm_add_le (j - k) (k - k₀)
      have hjk : j ≠ k := fun h ↦ by
        have : discreteLatticeNorm (j - k) = 0 := by simp [h, discreteLatticeNorm_zero]
        linarith
      simpa [hjk, hjk₀] using h_nn

example : ¬ IsDiscreteCZOperator 1 0 1
    (ContinuousLinearMap.id ℂ (lp (fun _ : Fin 1 → ℤ ↦ ℂ) 2)) (fun _ _ ↦ (0 : ℂ)) := by
  rintro ⟨_, _, hrep, _⟩
  have h0 := hrep (lp.single 2 (0 : Fin 1 → ℤ) (1 : ℂ)) 0
  simp only [zero_mul] at h0
  have h1 := h0.unique hasSum_zero
  simp [lp.single_apply] at h1

end DiscreteCZOperators

end PaperLib.BozaCarroDiscreteHardy
