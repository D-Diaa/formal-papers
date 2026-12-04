module

public import PaperLib.NumberTheory.ModularForms.JacobiForms.ExtremalMoments
public import PaperLib.NumberTheory.ClassFieldHecke.ExtremalResidue
public import PaperLib.NumberTheory.ClassFieldHecke.ExtremalWitness

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.NumberTheory.ModularForms.LevelOne.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.NumberTheory.ModularForms.DedekindEta.Basic

/-!
# Modular Obstruction Identities for Extremal $\mathcal{N} = (2, 2)$ Elliptic Genera

Establishes the analytic modular-form obstructions governing extremal weak Jacobi forms of
weight `0` and index `m ≥ 1`, using the residue-sum theorems of `ExtremalResidue` together with
the formal power-series identities of `ExtremalSeries` and `ExtremalMoments`:

- `TauCeti.extremal_coeff_zero_zero`: $c(0, 0) = 12 m - 2$ for every extremal index $m \ge 1$.
- `TauCeti.extremal_odd_obstruction`: for $m = 2 k + 1$, $[s^k] P_{\mathrm{odd}}(s) = 3 k + 1$.
- `TauCeti.extremal_even_mod2_obstruction`: for $m = 2 k$ with $k$ odd,
  $[s^k] P_1(s) = 24 k$.
- `TauCeti.extremal_even_obstruction` and `TauCeti.extremal_even_obstruction_elim`:
  universal level-`2` second-moment obstruction for every even $m = 2 k \ge 2$.
- `TauCeti.extremal_level3_div_obstruction`: for $m = 3 r$ with $3 \nmid r$,
  $[s^{2 r}] P_3(s) = 36 r$ (refuting $m = 12$).
- `TauCeti.extremal_level3_mod1_obstruction`: for $m = 3 r + 1$,
  $9 \cdot [s^{2 r}] P_{31}(s) = 36 r + 9$ (refuting $m = 19, 31$).
- `TauCeti.extremal_level4_mod1_obstruction`: for $m = 4 r + 1$,
  $8 \cdot [s^{3 r}] P_{40}(s) + 2 (-1)^r [q^r] P_{4h}(q) = 48 r + 10$ (refuting $m = 41$).
-/

@[expose] public section

open Complex Filter Finset Topology TauCeti.UpperHalfPlane
open UpperHalfPlane hiding I
open scoped BigOperators Manifold MatrixGroups ModularForm Real

local notation "𝕢" => Function.Periodic.qParam
local notation "η" => _root_.ModularForm.eta

namespace TauCeti

/-! ### 1. Polar Fourier Support and Extremal Vacuum Identification -/

section PolarSupport

private lemma weakJacobiCoeffMap_eq_zero_of_disc_lt {m : ℕ} (hm : 1 ≤ m)
    (φ : weakJacobiSubmodule m) {n : ℕ} {l : ℤ}
    (hlt : 4 * (m : ℤ) * (n : ℤ) + (m : ℤ) ^ 2 < l ^ 2) :
    weakJacobiCoeffMap m φ n l = 0 := by
  have hmZ : (0 : ℤ) < 2 * (m : ℤ) := by omega
  let q : ℤ := (l + (m : ℤ)) / (2 * (m : ℤ))
  let r : ℤ := (l + (m : ℤ)) % (2 * (m : ℤ)) - (m : ℤ)
  have hlr : r = l - 2 * (m : ℤ) * q := by
    have := Int.mul_ediv_add_emod (l + (m : ℤ)) (2 * (m : ℤ))
    dsimp only [q, r]; linarith
  have hr_ge : -(m : ℤ) ≤ r := by
    have := Int.emod_nonneg (l + (m : ℤ)) hmZ.ne'
    dsimp only [r]; omega
  have hr_lt : r < (m : ℤ) := by
    have := Int.emod_lt_of_pos (l + (m : ℤ)) hmZ
    dsimp only [r]; omega
  have hr_sq : r ^ 2 ≤ (m : ℤ) ^ 2 := by nlinarith
  have hdisc : 4 * (m : ℤ) * ((n : ℤ) + (-q) * l + (m : ℤ) * (-q) ^ 2) =
      4 * (m : ℤ) * (n : ℤ) + r ^ 2 - l ^ 2 := by rw [hlr]; ring
  have hneg : (n : ℤ) + (-q) * l + (m : ℤ) * (-q) ^ 2 < 0 := by nlinarith
  exact weakJacobiCoeffMap_eq_zero_of_shift_neg m φ hneg

private lemma weakJacobiCoeffMap_eq_zero_of_two_mul_abs_gt {m : ℕ} (hm : 1 ≤ m)
    (φ : weakJacobiSubmodule m) {n : ℕ} {l : ℤ} (hgt : (n : ℤ) + 8 * (m : ℤ) < 2 * |l|) :
    weakJacobiCoeffMap m φ n l = 0 := by
  apply weakJacobiCoeffMap_eq_zero_of_disc_lt hm φ
  have hsq : ((n : ℤ) + 8 * (m : ℤ)) ^ 2 < (2 * |l|) ^ 2 := by nlinarith [abs_nonneg l]
  have habs : |l| ^ 2 = l ^ 2 := sq_abs l
  nlinarith

theorem weakJacobiCoeffMap_eq_zero_of_natAbs_gt {m : ℕ} (hm : 1 ≤ m)
    (φ : weakJacobiSubmodule m) {n : ℕ} {l : ℤ} (hgt : m + 2 * n < l.natAbs) :
    weakJacobiCoeffMap m φ n l = 0 := by
  apply weakJacobiCoeffMap_eq_zero_of_disc_lt hm φ
  have habs : ((m + 2 * n : ℕ) : ℤ) < |l| := by
    have : (m + 2 * n : ℤ) < (l.natAbs : ℤ) := by exact_mod_cast hgt
    simpa [Int.natCast_natAbs] using this
  have hsq : ((m : ℤ) + 2 * (n : ℤ)) ^ 2 < |l| ^ 2 := by
    push_cast at habs; nlinarith [abs_nonneg l]
  rw [sq_abs] at hsq; nlinarith

theorem weakJacobiCoeffMap_eq_zero_of_line_gt {m N : ℕ} (hm : 1 ≤ m) (hN : 2 ≤ N)
    (φ : weakJacobiSubmodule m) {j n : ℕ} (hgt : j + m < n) :
    weakJacobiCoeffMap m φ n ((j : ℤ) - (m : ℤ) - (N : ℤ) * (n : ℤ)) = 0 := by
  apply weakJacobiCoeffMap_eq_zero_of_disc_lt hm φ
  have hN2 : (2 : ℤ) ≤ (N : ℤ) := by exact_mod_cast hN
  have hjm : (j : ℤ) + (m : ℤ) + 1 ≤ (n : ℤ) := by exact_mod_cast hgt
  have hle : 2 * (n : ℤ) + (m : ℤ) - (j : ℤ) ≤ (N : ℤ) * (n : ℤ) + (m : ℤ) - (j : ℤ) := by
    nlinarith
  have hpos : 0 ≤ 2 * (n : ℤ) + (m : ℤ) - (j : ℤ) := by omega
  have hsq : (2 * (n : ℤ) + (m : ℤ) - (j : ℤ)) ^ 2 ≤
      ((j : ℤ) - (m : ℤ) - (N : ℤ) * (n : ℤ)) ^ 2 := by nlinarith
  nlinarith

theorem isWeakJacobiExpansion_finset_sum {m : ℕ} (hm : 1 ≤ m) (φ : weakJacobiSubmodule m) :
    ∀ (τ : ℍ) (z : ℂ),
      HasSum (fun n : ℕ ↦
        (∑ l ∈ Finset.Icc (-((m + 2 * n : ℕ) : ℤ)) ((m + 2 * n : ℕ) : ℤ),
          weakJacobiCoeffMap m φ n l * exp (2 * π * I * (l : ℂ) * z)) * 𝕢 1 (τ : ℂ) ^ n)
        (φ.1 τ z) := by
  obtain ⟨f, hf, hq⟩ := (isWeakJacobiExpansion_iff _ _).mp
    (isWeakJacobiExpansion_weakJacobiCoeffMap φ)
  intro τ z
  refine (hq τ z).congr_fun fun n ↦ ?_
  congr 1
  have hfin : HasSum (fun l : ℤ ↦ weakJacobiCoeffMap m φ n l * exp (2 * π * I * (l : ℂ) * z))
      (∑ l ∈ Finset.Icc (-((m + 2 * n : ℕ) : ℤ)) ((m + 2 * n : ℕ) : ℤ),
        weakJacobiCoeffMap m φ n l * exp (2 * π * I * (l : ℂ) * z)) := by
    refine hasSum_sum_of_ne_finset_zero fun l hl ↦ ?_
    simp only [Finset.mem_Icc, not_and_or, not_le] at hl
    rw [weakJacobiCoeffMap_eq_zero_of_natAbs_gt hm φ (by omega), zero_mul]
  exact hfin.unique (hf n z)

theorem extremal_coeff_zero {m : ℕ} (hm : 1 ≤ m) (φ : weakJacobiSubmodule m)
    (hext : ∀ (n : ℕ) (l : ℤ), -(m : ℤ) ≤ l → l ≤ -1 → 4 * (m : ℤ) * (n : ℤ) - l ^ 2 < 0 →
      weakJacobiCoeffMap m φ n l = (superVirasoroVacuumCoeff m n l : ℂ)) (l : ℤ) :
    weakJacobiCoeffMap m φ 0 l =
      if l = (m : ℤ) ∨ l = -(m : ℤ) then 1
      else if l = 0 then weakJacobiCoeffMap m φ 0 0 else 0 := by
  by_cases hl0 : l = 0
  · subst hl0
    have h0ne : ¬ ((0 : ℤ) = (m : ℤ) ∨ (0 : ℤ) = -(m : ℤ)) := by omega
    rw [ite_eq_right h0ne, ite_eq_left rfl]
  · rcases lt_or_ge (m : ℕ) l.natAbs with hbig | hle
    · have hne : ¬ (l = (m : ℤ) ∨ l = -(m : ℤ)) := by omega
      simp only [hne, ↓reduceIte, hl0]
      exact weakJacobiCoeffMap_eq_zero_of_natAbs_gt hm φ (by omega)
    · have hneg_case : ∀ r : ℤ, -(m : ℤ) ≤ r → r ≤ -1 →
          weakJacobiCoeffMap m φ 0 r = if r = -(m : ℤ) then 1 else 0 := fun r hr1 hr2 ↦ by
        have hdisc : 4 * (m : ℤ) * (0 : ℤ) - r ^ 2 < 0 := by nlinarith
        rw [hext 0 r hr1 hr2 hdisc, superVirasoroVacuumCoeff_zero_right]
        split_ifs <;> simp
      rcases lt_or_gt_of_ne hl0 with hneg | hpos
      · have hr := hneg_case l (by omega) (by omega)
        by_cases hlm : l = -(m : ℤ)
        · rw [hr, ite_eq_left hlm, ite_eq_left (Or.inr hlm)]
        · have hlm' : ¬ (l = (m : ℤ) ∨ l = -(m : ℤ)) := by omega
          rw [hr, ite_eq_right hlm, ite_eq_right hlm', ite_eq_right hl0]
      · rw [← weakJacobiCoeffMap_neg m φ 0 l]
        have hr := hneg_case (-l) (by omega) (by omega)
        by_cases hlm : l = (m : ℤ)
        · have hnlm : -l = -(m : ℤ) := by omega
          rw [hr, ite_eq_left hnlm, ite_eq_left (Or.inl hlm)]
        · have hlm' : ¬ (l = (m : ℤ) ∨ l = -(m : ℤ)) := by omega
          have hnlm : -l ≠ -(m : ℤ) := by omega
          rw [hr, ite_eq_right hnlm, ite_eq_right hlm', ite_eq_right hl0]

theorem extremal_f0_eval {m : ℕ} (hm : 1 ≤ m) (φ : weakJacobiSubmodule m)
    (hext : ∀ (n : ℕ) (l : ℤ), -(m : ℤ) ≤ l → l ≤ -1 → 4 * (m : ℤ) * (n : ℤ) - l ^ 2 < 0 →
      weakJacobiCoeffMap m φ n l = (superVirasoroVacuumCoeff m n l : ℂ)) (z : ℂ) :
    (∑ l ∈ Finset.Icc (-((m + 2 * 0 : ℕ) : ℤ)) ((m + 2 * 0 : ℕ) : ℤ),
      weakJacobiCoeffMap m φ 0 l * exp (2 * π * I * (l : ℂ) * z)) =
        weakJacobiCoeffMap m φ 0 0 + exp (2 * π * I * (m : ℂ) * z) +
          exp (-2 * π * I * (m : ℂ) * z) := by
  have hm_ne : (m : ℤ) ≠ 0 := by omega
  have hnm_ne : -(m : ℤ) ≠ 0 := by omega
  have hmnm : (m : ℤ) ≠ -(m : ℤ) := by omega
  set S : Finset ℤ := Finset.Icc (-(m : ℤ)) (m : ℤ)
  have hS : Finset.Icc (-((m + 2 * 0 : ℕ) : ℤ)) ((m + 2 * 0 : ℕ) : ℤ) = S := by simp [S]
  rw [hS]
  have hsub : ({(0 : ℤ), (m : ℤ), -(m : ℤ)} : Finset ℤ) ⊆ S := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    simp only [S, Finset.mem_Icc]; rcases hx with rfl | rfl | rfl <;> omega
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_insert (by simp [hm_ne.symm, hnm_ne.symm]),
      Finset.sum_insert (by simp [hmnm]), Finset.sum_singleton]
    have hcm : weakJacobiCoeffMap m φ 0 (m : ℤ) = 1 := by
      rw [extremal_coeff_zero hm φ hext (m : ℤ), ite_eq_left (Or.inl rfl)]
    have hcnm : weakJacobiCoeffMap m φ 0 (-(m : ℤ)) = 1 := by
      rw [extremal_coeff_zero hm φ hext (-(m : ℤ)), ite_eq_left (Or.inr rfl)]
    rw [hcm, hcnm]
    simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one,
      Int.cast_natCast, one_mul, Int.cast_neg, neg_mul, mul_neg]
    ring
  · intro l _ hl
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
    rw [extremal_coeff_zero hm φ hext l]
    have h1 : ¬ (l = (m : ℤ) ∨ l = -(m : ℤ)) := by tauto
    simp [h1, hl.1]

private lemma extremal_coeff_eq_superVirasoro {m : ℕ} (φ : weakJacobiSubmodule m)
    (hext : ∀ (n : ℕ) (l : ℤ), -(m : ℤ) ≤ l → l ≤ -1 → 4 * (m : ℤ) * (n : ℤ) - l ^ 2 < 0 →
      weakJacobiCoeffMap m φ n l = (superVirasoroVacuumCoeff m n l : ℂ))
    {n : ℕ} {l : ℤ} (hdisc : 4 * (m : ℤ) * (n : ℤ) - l ^ 2 < 0)
    (hl : (-(2 * (m : ℤ)) < l ∧ l ≤ -1) ∨ (l < -(m : ℤ) ∧ n < (l + (m : ℤ)).natAbs)) :
    weakJacobiCoeffMap m φ n l = (superVirasoroVacuumCoeff 0 n (l + (m : ℤ)) : ℂ) := by
  rw [← superVirasoroVacuumCoeff_eq_zero_left m n l]
  rcases hl with ⟨hl_lo, hl_hi⟩ | ⟨hl_lt, hlt_abs⟩
  · by_cases hlm : -(m : ℤ) ≤ l
    · exact hext n l hlm hl_hi hdisc
    · set d : ℤ := -(m : ℤ) - l
      have hd1 : 1 ≤ d := by omega
      have hdm : d < (m : ℤ) := by omega
      by_cases hnd : (n : ℤ) < d
      · have hsh : (n : ℤ) + 1 * l + (m : ℤ) * 1 ^ 2 < 0 := by omega
        rw [weakJacobiCoeffMap_eq_zero_of_shift_neg m φ hsh,
          superVirasoroVacuumCoeff_eq_zero_of_lt_natAbs (by omega), Int.cast_zero]
      · set n' : ℕ := ((n : ℤ) - d).toNat
        have hn' : (n' : ℤ) = (n : ℤ) - d := Int.toNat_of_nonneg (by omega)
        have hshift := weakJacobiCoeffMap_shift m φ (n := n) (n' := n') (l := l) (lam := 1)
          (by omega)
        have hl' : l + 2 * (m : ℤ) * 1 = -(-(m : ℤ) + d) := by dsimp only [d]; ring
        rw [hl', weakJacobiCoeffMap_neg] at hshift
        rw [← hshift, hext n' (-(m : ℤ) + d) (by omega) (by omega)
          (by rw [hn']; dsimp only [d]; nlinarith)]
        have hsym := superVirasoroVacuumCoeff_symm m n (d := d) (by omega)
        have hl_eq : -(m : ℤ) - d = l := by dsimp only [d]; ring
        rw [hl_eq] at hsym
        exact_mod_cast hsym.symm
  · rw [superVirasoroVacuumCoeff_eq_zero_of_lt_natAbs hlt_abs, Int.cast_zero]
    have hsh : (n : ℤ) + 1 * l + (m : ℤ) * 1 ^ 2 < 0 := by omega
    exact weakJacobiCoeffMap_eq_zero_of_shift_neg m φ hsh

theorem extremal_coeff_line {m N : ℕ} (hm : 1 ≤ m) (hN : 2 ≤ N)
    (φ : weakJacobiSubmodule m)
    (hext : ∀ (n : ℕ) (l : ℤ), -(m : ℤ) ≤ l → l ≤ -1 → 4 * (m : ℤ) * (n : ℤ) - l ^ 2 < 0 →
      weakJacobiCoeffMap m φ n l = (superVirasoroVacuumCoeff m n l : ℂ))
    {j : ℕ} (n : ℕ)
    (hj : N * j < (N - 1) * m ∨ (N * j = (N - 1) * m ∧ N ^ 2 * n ≠ m)) :
    weakJacobiCoeffMap m φ n ((j : ℤ) - (m : ℤ) - (N : ℤ) * (n : ℤ)) =
      (superVirasoroVacuumCoeff 0 n ((j : ℤ) - (N : ℤ) * (n : ℤ)) : ℂ) := by
  set l : ℤ := (j : ℤ) - (m : ℤ) - (N : ℤ) * (n : ℤ)
  have hlm : l + (m : ℤ) = (j : ℤ) - (N : ℤ) * (n : ℤ) := by dsimp only [l]; ring
  rw [← hlm]
  have hid : (N : ℤ) ^ 2 * (l ^ 2 - 4 * (m : ℤ) * (n : ℤ)) =
      ((N : ℤ) ^ 2 * (n : ℤ) + (N : ℤ) * ((m : ℤ) - (j : ℤ)) - 2 * (m : ℤ)) ^ 2 +
        4 * (m : ℤ) * (((N : ℤ) - 1) * (m : ℤ) - (N : ℤ) * (j : ℤ)) := by
    dsimp only [l]; ring
  have hNpos : (0 : ℤ) < (N : ℤ) ^ 2 := by positivity
  have hdisc : 4 * (m : ℤ) * (n : ℤ) - l ^ 2 < 0 := by
    rcases hj with hlt | ⟨heq, hne⟩
    · have hltZ : (N : ℤ) * (j : ℤ) < ((N : ℤ) - 1) * (m : ℤ) := by
        have h1 : N * j < (N - 1) * m := hlt
        have h2 : ((N - 1 : ℕ) : ℤ) = (N : ℤ) - 1 := by omega
        rw [← h2]; exact_mod_cast h1
      have hpos : 0 < (N : ℤ) ^ 2 * (l ^ 2 - 4 * (m : ℤ) * (n : ℤ)) := by
        rw [hid]; nlinarith [sq_nonneg ((N : ℤ) ^ 2 * (n : ℤ) + (N : ℤ) * ((m : ℤ) - (j : ℤ)) -
          2 * (m : ℤ))]
      nlinarith
    · have heqZ : (N : ℤ) * (j : ℤ) = ((N : ℤ) - 1) * (m : ℤ) := by
        have h2 : ((N - 1 : ℕ) : ℤ) = (N : ℤ) - 1 := by omega
        rw [← h2]; exact_mod_cast heq
      have hneZ : (N : ℤ) ^ 2 * (n : ℤ) ≠ (m : ℤ) := by exact_mod_cast hne
      have hlin : (N : ℤ) ^ 2 * (n : ℤ) + (N : ℤ) * ((m : ℤ) - (j : ℤ)) - 2 * (m : ℤ) =
          (N : ℤ) ^ 2 * (n : ℤ) - (m : ℤ) := by linarith
      have hsq : 0 < ((N : ℤ) ^ 2 * (n : ℤ) - (m : ℤ)) ^ 2 :=
        sq_pos_of_ne_zero (sub_ne_zero.mpr hneZ)
      have hpos : 0 < (N : ℤ) ^ 2 * (l ^ 2 - 4 * (m : ℤ) * (n : ℤ)) := by
        rw [hid, hlin, heqZ]; linarith
      nlinarith
  have hNm_lt : (N - 1) * m < N * m := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  have hjm : (j : ℤ) < (m : ℤ) := by
    have hlt : N * j < N * m := by rcases hj with h | ⟨h, _⟩ <;> omega
    exact_mod_cast Nat.lt_of_mul_lt_mul_left hlt
  refine extremal_coeff_eq_superVirasoro φ hext hdisc ?_
  by_cases hgt : -(2 * (m : ℤ)) < l
  · exact Or.inl ⟨hgt, by dsimp only [l]; nlinarith⟩
  · refine Or.inr ⟨by omega, ?_⟩
    have hNj_le : (N : ℤ) * (j : ℤ) ≤ ((N : ℤ) - 1) * (m : ℤ) := by
      have h2 : ((N - 1 : ℕ) : ℤ) = (N : ℤ) - 1 := by omega
      rw [← h2]; rcases hj with hlt | ⟨heq, _⟩ <;> exact_mod_cast (by omega : N * j ≤ (N - 1) * m)
    have hd_ge : (m : ℤ) ≤ (N : ℤ) * (n : ℤ) - (j : ℤ) := by dsimp only [l] at hgt; omega
    have hlt_n : (n : ℤ) < (N : ℤ) * (n : ℤ) - (j : ℤ) := by
      have : ((N : ℤ) - 1) * (m : ℤ) < (N : ℤ) * (m : ℤ) := by nlinarith
      have hN1 : (1 : ℤ) ≤ (N : ℤ) - 1 := by omega
      nlinarith
    rw [hlm]; omega

end PolarSupport

/-! ### 2. Analytic Specialization at Torsion Points and Second $z$-Derivative -/

section TorsionSpecialization

theorem meromorphicAt_and_laurentQExpansion_jacobi_const {m : ℕ} (hm : 1 ≤ m)
    (φ : weakJacobiSubmodule m) (z₀ : ℂ) :
    MeromorphicAt (cuspFunction 1 (fun τ : ℍ ↦ φ.1 τ z₀)) 0 ∧
      TauCeti.UpperHalfPlane.laurentQExpansion 1 (fun τ : ℍ ↦ φ.1 τ z₀) =
        ((PowerSeries.mk fun n : ℕ ↦
          ∑ l ∈ Finset.Icc (-((m + 2 * n : ℕ) : ℤ)) ((m + 2 * n : ℕ) : ℤ),
            weakJacobiCoeffMap m φ n l * exp (2 * π * I * (l : ℂ) * z₀) : PowerSeries ℂ) :
          LaurentSeries ℂ) :=
  meromorphicAt_and_laurentQExpansion_of_hasSum_qParam one_pos
    (Eventually.of_forall fun τ ↦ isWeakJacobiExpansion_finset_sum hm φ τ z₀)

theorem hasSum_jacobi_torsion_line {m N : ℕ} (hm : 1 ≤ m) (hN : 2 ≤ N)
    (φ : weakJacobiSubmodule m) (b : ℝ) :
    ∀ᶠ τ : ℍ in atImInfty,
      HasSum (fun j : ℕ ↦
        (∑ n ∈ Finset.range (j + m + 1),
          weakJacobiCoeffMap m φ n ((j : ℤ) - (m : ℤ) - (N : ℤ) * (n : ℤ)) *
            exp (2 * π * I * (((j : ℤ) - (m : ℤ) - (N : ℤ) * (n : ℤ) : ℤ) : ℂ) * (b : ℂ))) *
          𝕢 (N : ℝ) (τ : ℂ) ^ j)
        (𝕢 (N : ℝ) (τ : ℂ) ^ m * φ.1 τ ((τ : ℂ) / (N : ℂ) + (b : ℂ))) := by
  obtain ⟨C, R, hC, hR, hcsum, hcbd⟩ := weakJacobi_coeff_bound φ
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  let Y₀ : ℝ := max 1 ((Real.log (2 * R)) / (π))
  rw [Filter.Eventually, UpperHalfPlane.atImInfty_mem]
  refine ⟨Y₀ + 1, fun τ hτ ↦ ?_⟩
  have hy : Y₀ < (τ : ℂ).im := lt_of_lt_of_le (by linarith) hτ
  have hy1 : 1 < (τ : ℂ).im := lt_of_le_of_lt (le_max_left _ _) hy
  have hlog : Real.log (2 * R) < π * (τ : ℂ).im := by
    have hlt := lt_of_le_of_lt (le_max_right 1 (Real.log (2 * R) / π)) hy
    linarith [(div_lt_iff₀ Real.pi_pos).mp hlt]
  have hRexp : R * Real.exp (-π * (τ : ℂ).im) < 1 / 2 := by
    have h2R : 0 < 2 * R := by linarith
    have hexp : 2 * R < Real.exp (π * (τ : ℂ).im) := by
      rw [← Real.exp_log h2R]; exact Real.exp_lt_exp.mpr hlog
    rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos _)]; linarith
  let z : ℂ := (τ : ℂ) / (N : ℂ) + (b : ℂ)
  let F : ℕ × ℤ → ℂ := fun p ↦
    weakJacobiCoeffMap m φ p.1 p.2 * exp (2 * π * I * (p.2 : ℂ) * (b : ℂ)) *
      𝕢 (N : ℝ) (τ : ℂ) ^ (N * p.1 + p.2 + (m : ℤ))
  have hqN_norm : ‖𝕢 (N : ℝ) (τ : ℂ)‖ = Real.exp (-2 * π * (τ : ℂ).im / (N : ℝ)) := by
    simp only [Function.Periodic.qParam, Complex.norm_exp, Complex.ofReal_natCast]
    congr 1
    rw [show 2 * π * I * (τ : ℂ) / (N : ℂ) =
      ((2 * π / (N : ℝ) : ℝ) : ℂ) * (I * (τ : ℂ)) by push_cast; ring]
    rw [Complex.re_ofReal_mul]; simp; ring
  have hterm_eq : ∀ (n : ℕ) (l : ℤ),
      𝕢 (N : ℝ) (τ : ℂ) ^ m *
        (weakJacobiCoeffMap m φ n l * exp (2 * π * I * (l : ℂ) * z) * 𝕢 1 (τ : ℂ) ^ n) =
        F (n, l) := fun n l ↦ by
    dsimp only [F, z]
    have hqN_zpow : 𝕢 (N : ℝ) (τ : ℂ) ^ (N * (n : ℤ) + l + (m : ℤ)) =
        𝕢 (N : ℝ) (τ : ℂ) ^ m * (exp (2 * π * I * (l : ℂ) * ((τ : ℂ) / (N : ℂ))) *
          𝕢 1 (τ : ℂ) ^ n) := by
      simp only [Function.Periodic.qParam, Complex.ofReal_one, div_one,
        ← Complex.exp_int_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
      congr 1; push_cast
      have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hN0]; ring
    have hexp_split : exp (2 * π * I * (l : ℂ) * ((τ : ℂ) / (N : ℂ) + (b : ℂ))) =
        exp (2 * π * I * (l : ℂ) * ((τ : ℂ) / (N : ℂ))) *
          exp (2 * π * I * (l : ℂ) * (b : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; ring
    rw [hqN_zpow, hexp_split]; ring
  have hF_norm : ∀ p : ℕ × ℤ, ‖F p‖ ≤
      ‖weakJacobiCoeffMap m φ p.1 p.2‖ * Real.exp (4 * π * (m : ℝ) * (τ : ℂ).im) *
        Real.exp (-π * (τ : ℂ).im) ^ p.1 := fun ⟨n, l⟩ ↦ by
    by_cases hc0 : weakJacobiCoeffMap m φ n l = 0
    · simp only [F, hc0, zero_mul, norm_zero]; positivity
    · have hl_bd : 2 * |l| ≤ (n : ℤ) + 8 * (m : ℤ) := by
        by_contra hgt; push Not at hgt
        exact hc0 (weakJacobiCoeffMap_eq_zero_of_two_mul_abs_gt hm φ hgt)
      have hb1 : ‖exp (2 * π * I * (l : ℂ) * (b : ℂ))‖ = 1 := by
        rw [Complex.norm_exp]; simp [Complex.mul_re]
      dsimp only [F]
      rw [norm_mul, norm_mul, hb1, mul_one, norm_zpow, hqN_norm,
        ← Real.rpow_intCast, ← Real.exp_mul, ← Real.exp_nat_mul,
        mul_assoc ‖weakJacobiCoeffMap m φ n l‖, ← Real.exp_add]
      have hmul_le : Real.exp ((-2 * π * (τ : ℂ).im / (N : ℝ)) *
          (((N : ℤ) * (n : ℤ) + l + (m : ℤ) : ℤ) : ℝ)) ≤
          Real.exp (4 * π * (m : ℝ) * (τ : ℂ).im + (n : ℝ) * (-π * (τ : ℂ).im)) := by
        apply Real.exp_le_exp.mpr
        have hlR : -((n : ℝ) + 8 * (m : ℝ)) / 2 ≤ (l : ℝ) := by
          have : -((n : ℤ) + 8 * (m : ℤ)) ≤ 2 * l := by have := neg_abs_le l; linarith
          have hR' : -((n : ℝ) + 8 * (m : ℝ)) ≤ 2 * (l : ℝ) := by exact_mod_cast this
          linarith
        have hN2R : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        have hdiv : (n : ℝ) / 2 - 2 * (m : ℝ) ≤
            (((N : ℤ) * (n : ℤ) + l + (m : ℤ) : ℤ) : ℝ) / (N : ℝ) := by
          push_cast; rw [le_div_iff₀ hNR]; nlinarith
        have hpiy : 0 ≤ 2 * π * (τ : ℂ).im := by positivity
        have hmul := mul_le_mul_of_nonneg_left hdiv hpiy
        have hlhs : (-2 * π * (τ : ℂ).im / (N : ℝ)) *
            (((N : ℤ) * (n : ℤ) + l + (m : ℤ) : ℤ) : ℝ) =
            -(2 * π * (τ : ℂ).im * ((((N : ℤ) * (n : ℤ) + l + (m : ℤ) : ℤ) : ℝ) / (N : ℝ))) := by
          ring
        rw [hlhs]; linarith
      exact mul_le_mul_of_nonneg_left hmul_le (norm_nonneg _)
  have hF_summable : Summable F := by
    apply Summable.of_norm
    rw [summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)]
    have hrow_sum : ∀ n : ℕ, Summable fun l : ℤ ↦
        ‖weakJacobiCoeffMap m φ n l‖ * Real.exp (4 * π * (m : ℝ) * (τ : ℂ).im) *
          Real.exp (-π * (τ : ℂ).im) ^ n := fun n ↦
      ((hcsum n).mul_right _).mul_right _
    refine ⟨fun n ↦ Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun l ↦ hF_norm (n, l))
      (hrow_sum n), ?_⟩
    have hgeom : Summable fun n : ℕ ↦
        C * Real.exp (4 * π * (m : ℝ) * (τ : ℂ).im) * (R * Real.exp (-π * (τ : ℂ).im)) ^ n :=
      (summable_geometric_of_lt_one (r := R * Real.exp (-π * (τ : ℂ).im))
        (by positivity) (by linarith)).mul_left _
    refine Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hgeom
    have hle1 : ∑' l : ℤ, ‖F (n, l)‖ ≤
        ∑' l : ℤ, ‖weakJacobiCoeffMap m φ n l‖ * Real.exp (4 * π * (m : ℝ) * (τ : ℂ).im) *
          Real.exp (-π * (τ : ℂ).im) ^ n :=
      Summable.tsum_le_tsum (fun l ↦ hF_norm (n, l))
        (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun l ↦ hF_norm (n, l)) (hrow_sum n))
        (hrow_sum n)
    rw [tsum_mul_right, tsum_mul_right] at hle1
    calc ∑' l : ℤ, ‖F (n, l)‖
        ≤ (C * R ^ n) * Real.exp (4 * π * (m : ℝ) * (τ : ℂ).im) *
            Real.exp (-π * (τ : ℂ).im) ^ n :=
          hle1.trans (by gcongr; exact hcbd n)
      _ = C * Real.exp (4 * π * (m : ℝ) * (τ : ℂ).im) *
            (R * Real.exp (-π * (τ : ℂ).im)) ^ n := by rw [mul_pow]; ring
  have htsum_eq : ∑' p : ℕ × ℤ, F p = 𝕢 (N : ℝ) (τ : ℂ) ^ m * φ.1 τ z := by
    rw [hF_summable.tsum_prod]
    have hrow : ∀ n : ℕ, ∑' l : ℤ, F (n, l) =
        𝕢 (N : ℝ) (τ : ℂ) ^ m *
          ((∑ l ∈ Finset.Icc (-((m + 2 * n : ℕ) : ℤ)) ((m + 2 * n : ℕ) : ℤ),
            weakJacobiCoeffMap m φ n l * exp (2 * π * I * (l : ℂ) * z)) * 𝕢 1 (τ : ℂ) ^ n) :=
      fun n ↦ by
        have hfin : ∀ l : ℤ, l ∉ Finset.Icc (-((m + 2 * n : ℕ) : ℤ)) ((m + 2 * n : ℕ) : ℤ) →
            F (n, l) = 0 := fun l hl ↦ by
          simp only [Finset.mem_Icc, not_and_or, not_le] at hl
          have h0 := weakJacobiCoeffMap_eq_zero_of_natAbs_gt hm φ (n := n) (l := l) (by omega)
          simp only [F, h0, zero_mul]
        rw [tsum_eq_sum hfin, Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ ↦ (hterm_eq n l).symm
    simp_rw [hrow]
    exact ((isWeakJacobiExpansion_finset_sum hm φ τ z).mul_left _).tsum_eq
  let e : ℕ × ℤ ≃ ℕ × ℤ :=
    { toFun := fun p ↦ (p.1, (N : ℤ) * (p.1 : ℤ) + p.2 + (m : ℤ))
      invFun := fun q ↦ (q.1, q.2 - (m : ℤ) - (N : ℤ) * (q.1 : ℤ))
      left_inv := fun ⟨_, _⟩ ↦ Prod.ext rfl (by ring)
      right_inv := fun ⟨_, _⟩ ↦ Prod.ext rfl (by ring) }
  have hFe_sum : Summable (F ∘ e.symm) := (e.symm.summable_iff).mpr hF_summable
  have hFe_eq : ∑' q : ℕ × ℤ, F (e.symm q) = 𝕢 (N : ℝ) (τ : ℂ) ^ m * φ.1 τ z := by
    rw [e.symm.tsum_eq F, htsum_eq]
  have hcol : HasSum (fun j : ℤ ↦ ∑' n : ℕ, F (e.symm (n, j)))
      (𝕢 (N : ℝ) (τ : ℂ) ^ m * φ.1 τ z) := by
    have hsw : Summable (fun q : ℤ × ℕ ↦ F (e.symm (q.2, q.1))) :=
      (Equiv.prodComm ℤ ℕ).summable_iff.mpr hFe_sum
    have h1 := hsw.hasSum.prod_fiberwise fun j ↦ (hsw.prod_factor j).hasSum
    have hsum_eq : ∑' q : ℤ × ℕ, F (e.symm (q.2, q.1)) = 𝕢 (N : ℝ) (τ : ℂ) ^ m * φ.1 τ z := by
      rw [← hFe_eq]; exact (Equiv.prodComm ℤ ℕ).tsum_eq (F ∘ e.symm)
    rwa [hsum_eq] at h1
  have hneg_zero : ∀ j : ℤ, j < 0 → (∑' n : ℕ, F (e.symm (n, j))) = 0 := fun j hj ↦ by
    have h0 : ∀ n : ℕ, F (e.symm (n, j)) = 0 := fun n ↦ by
      have hgt : m + 2 * n < (j - (m : ℤ) - (N : ℤ) * (n : ℤ)).natAbs := by
        have hN2 : (2 : ℤ) ≤ (N : ℤ) := by exact_mod_cast hN
        have : (j - (m : ℤ) - (N : ℤ) * (n : ℤ)) < -((m : ℤ) + 2 * (n : ℤ)) := by nlinarith
        omega
      have hc0 := weakJacobiCoeffMap_eq_zero_of_natAbs_gt hm φ
        (n := n) (l := j - (m : ℤ) - (N : ℤ) * (n : ℤ)) hgt
      simp only [e, Equiv.coe_fn_symm_mk, F, hc0, zero_mul]
    simp_rw [h0]; exact tsum_zero
  have hnat : HasSum (fun j : ℕ ↦ ∑' n : ℕ, F (e.symm (n, (j : ℤ))))
      (𝕢 (N : ℝ) (τ : ℂ) ^ m * φ.1 τ z) := by
    refine (Function.Injective.hasSum_iff (Nat.cast_injective (R := ℤ)) fun j hj ↦ ?_).mpr hcol
    rcases lt_or_ge j 0 with hneg | hnn
    · exact hneg_zero j hneg
    · exfalso; exact hj ⟨j.toNat, Int.toNat_of_nonneg hnn⟩
  refine hnat.congr_fun fun j ↦ ?_
  have hfin : ∀ n : ℕ, n ∉ Finset.range (j + m + 1) → F (e.symm (n, (j : ℤ))) = 0 := fun n hn ↦ by
    rw [Finset.mem_range, not_lt] at hn
    have hc0 := weakJacobiCoeffMap_eq_zero_of_line_gt hm hN φ (j := j) (n := n) (by omega)
    simp only [e, Equiv.coe_fn_symm_mk, F, hc0, zero_mul]
  rw [tsum_eq_sum hfin, Finset.sum_mul]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  simp only [e, Equiv.coe_fn_symm_mk, F]
  have hexp_eq :
      (N : ℤ) * (n : ℤ) + ((j : ℤ) - (m : ℤ) - (N : ℤ) * (n : ℤ)) + (m : ℤ) = (j : ℤ) := by
    ring
  rw [hexp_eq, zpow_natCast]

/-- Normalized second elliptic derivative
$(2 \pi i)^{-2} \partial_z^2 \varphi(\tau, z)|_{z = z_0}$. -/
noncomputable def jacobiD2 {m : ℕ} (φ : weakJacobiSubmodule m) (z₀ : ℂ) (τ : ℍ) : ℂ :=
  (2 * π * I) ^ (-2 : ℤ) * iteratedDeriv 2 (φ.1 τ) z₀

theorem jacobiD2_def {m : ℕ} (φ : weakJacobiSubmodule m) (z₀ : ℂ) (τ : ℍ) :
    jacobiD2 φ z₀ τ = (2 * π * I) ^ (-2 : ℤ) * iteratedDeriv 2 (φ.1 τ) z₀ := rfl

theorem sq_add_two_mul_le (m n : ℕ) :
    ((m : ℝ) + 2 * (n : ℝ)) ^ 2 ≤ 6 * ((m : ℝ) + 2) ^ 2 * ((3 : ℝ) / 2) ^ n := by
  have h2 : ((n : ℝ) + 1) ^ 2 ≤ 6 * ((3 : ℝ) / 2) ^ n := by
    induction n with
    | zero => norm_num
    | succ k ih =>
      push_cast
      rcases le_or_gt k 3 with hk | hk
      · interval_cases k <;> norm_num
      · have hkR : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        have hstep : ((k : ℝ) + 1 + 1) ^ 2 ≤ 3 / 2 * ((k : ℝ) + 1) ^ 2 := by nlinarith
        calc ((k : ℝ) + 1 + 1) ^ 2 ≤ 3 / 2 * ((k : ℝ) + 1) ^ 2 := hstep
          _ ≤ 3 / 2 * (6 * ((3 : ℝ) / 2) ^ k) := by gcongr
          _ = 6 * ((3 : ℝ) / 2) ^ (k + 1) := by rw [pow_succ']; ring
  have h1 : (m : ℝ) + 2 * (n : ℝ) ≤ ((m : ℝ) + 2) * ((n : ℝ) + 1) := by nlinarith
  have hsq : ((m : ℝ) + 2 * (n : ℝ)) ^ 2 ≤ (((m : ℝ) + 2) * ((n : ℝ) + 1)) ^ 2 := by nlinarith
  rw [mul_pow] at hsq; nlinarith [sq_nonneg ((m : ℝ) + 2)]

private lemma norm_tprod_one_sub_le {q w : ℂ} {r W : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hW : 0 ≤ W) (hq : ‖q‖ ≤ r) (hw : ‖w‖ ≤ W) :
    ‖∏' n : ℕ, (1 - q ^ (n + 1) * w)‖ ≤ Real.exp (r * W / (1 - r)) := by
  have hsum : Summable fun n : ℕ ↦ ‖-(q ^ (n + 1) * w)‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      ((summable_geometric_of_lt_one hr0 hr1).mul_left (r * W))
    rw [norm_neg, norm_mul, norm_pow, pow_succ']
    calc ‖q‖ * ‖q‖ ^ n * ‖w‖ ≤ r * r ^ n * W := by gcongr
      _ = r * W * r ^ n := by ring
  have hmp : Multipliable fun n : ℕ ↦ (1 - q ^ (n + 1) * w) := by
    simpa only [sub_eq_add_neg] using Complex.multipliable_one_add_of_summable hsum.of_norm
  refine le_of_tendsto (hmp.hasProd.tendsto_prod_nat).norm (Eventually.of_forall fun N ↦ ?_)
  have hprod : ‖∏ n ∈ Finset.range N, (1 - q ^ (n + 1) * w)‖ ≤
      ∏ n ∈ Finset.range N, Real.exp (r * W * r ^ n) := by
    induction N with
    | zero => simp
    | succ k ih =>
      rw [Finset.prod_range_succ, Finset.prod_range_succ, norm_mul]
      refine mul_le_mul ih ?_ (norm_nonneg _) (Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le)
      calc ‖1 - q ^ (k + 1) * w‖ ≤ 1 + ‖q‖ ^ (k + 1) * ‖w‖ := by
            simpa [norm_one, norm_mul, norm_pow] using norm_sub_le (1 : ℂ) (q ^ (k + 1) * w)
        _ ≤ 1 + r * W * r ^ k := by
            rw [pow_succ']
            have hle : ‖q‖ * ‖q‖ ^ k * ‖w‖ ≤ r * r ^ k * W := by gcongr
            linarith
        _ ≤ Real.exp (r * W * r ^ k) := by linarith [Real.add_one_le_exp (r * W * r ^ k)]
  refine hprod.trans ?_
  rw [← Real.exp_sum, ← Finset.mul_sum, div_eq_mul_inv]
  refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ (mul_nonneg hr0 hW))
  rw [← tsum_geometric_of_lt_one hr0 hr1]
  exact (summable_geometric_of_lt_one hr0 hr1).sum_le_tsum _ fun _ _ ↦ pow_nonneg hr0 _

private lemma exists_bound_weakJacobi_ball_prod {m : ℕ} (φ : weakJacobiSubmodule m)
    (τ₀ : ℍ) (z₀ : ℝ) :
    ∃ r > 0, ∃ M ≥ 0, Metric.closedBall (τ₀ : ℂ) r ⊆ {τ : ℂ | 0 < τ.im} ∧
      ∀ τ ∈ Metric.closedBall (τ₀ : ℂ) r, ∀ w ∈ Metric.closedBall (z₀ : ℂ) 1,
        ‖φ.1 (UpperHalfPlane.ofComplex τ) w‖ ≤ M := by
  set r : ℝ := (τ₀ : ℂ).im / 2
  have hr_pos : 0 < r := half_pos τ₀.2
  have hτim_ge : ∀ τ ∈ Metric.closedBall (τ₀ : ℂ) r, r ≤ τ.im := fun τ hτ ↦ by
    have h1 : |(τ - (τ₀ : ℂ)).im| ≤ r :=
      (Complex.abs_im_le_norm _).trans (by simpa [dist_eq_norm] using hτ)
    have h2 := (abs_le.mp h1).1; rw [Complex.sub_im] at h2; dsimp only [r] at h2 ⊢; linarith
  have hsub : Metric.closedBall (τ₀ : ℂ) r ⊆ {τ : ℂ | 0 < τ.im} :=
    fun τ hτ ↦ lt_of_lt_of_le hr_pos (hτim_ge τ hτ)
  set R_big : ℝ := 2 + ‖(τ₀ : ℂ)‖ + r
  set q₀ : ℝ := Real.exp (-2 * π * r)
  have hq0_pos : 0 < q₀ := Real.exp_pos _
  have hq0_lt : q₀ < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
  set W : ℝ := Real.exp (2 * π * R_big)
  have hW_pos : 0 < W := Real.exp_pos _
  have hden0_cont : ContinuousOn (fun τ : ℂ ↦ ((∏' n : ℕ, (1 - 𝕢 1 τ ^ (n + 1))) ^ 4)⁻¹)
      (Metric.closedBall (τ₀ : ℂ) r) := by
    have hdiff : DifferentiableOn ℂ (fun τ : ℂ ↦ (∏' n : ℕ, (1 - 𝕢 1 τ ^ (n + 1))) ^ 4)
        {τ : ℂ | 0 < τ.im} := by
      have hq : DifferentiableOn ℂ (fun τ : ℂ ↦ 𝕢 1 τ) {τ : ℂ | 0 < τ.im} := by
        simp only [Function.Periodic.qParam]; fun_prop
      refine (_root_.ModularForm.differentiableOn_tprod_one_sub_pow.comp hq fun τ hτ ↦ ?_).pow 4
      rw [Metric.mem_ball, dist_zero_right]
      simpa [Function.Periodic.qParam] using UpperHalfPlane.norm_exp_two_pi_I_lt_one ⟨τ, hτ⟩
    refine (hdiff.continuousOn.mono hsub).inv₀ fun τ hτ ↦ pow_ne_zero 4 ?_
    simpa [_root_.ModularForm.eta_q_eq_pow, Function.Periodic.qParam] using
      _root_.ModularForm.eta_tprod_ne_zero (hsub hτ)
  obtain ⟨D0, hD0⟩ := (isCompact_closedBall (τ₀ : ℂ) r).exists_bound_of_continuousOn hden0_cont
  set B₁ : ℝ := W * ((1 + W) * Real.exp (q₀ * W / (1 - q₀)) ^ 2) ^ 2 * max D0 0
  have hB1_nn : 0 ≤ B₁ := by positivity
  have hbd_neg2 : ∀ τ ∈ Metric.closedBall (τ₀ : ℂ) r, ∀ w ∈ Metric.closedBall (z₀ : ℂ) R_big,
      ‖jacobiPhiNegTwo (UpperHalfPlane.ofComplex τ) w‖ ≤ B₁ := fun τ hτ w hw ↦ by
    have hof : (UpperHalfPlane.ofComplex τ : ℂ) = τ :=
      congrArg UpperHalfPlane.coe (UpperHalfPlane.ofComplex_apply_of_im_pos (hsub hτ))
    have hqn : ‖𝕢 1 τ‖ ≤ q₀ := by
      rw [show 𝕢 1 τ = exp (2 * π * I * τ) by simp [Function.Periodic.qParam], Complex.norm_exp,
        show (2 * π * I * τ).re = -2 * π * τ.im by simp [Complex.mul_re]]
      exact Real.exp_le_exp.mpr (by nlinarith [hτim_ge τ hτ, Real.pi_pos])
    have hwim : |w.im| ≤ R_big := by
      have h1 : |(w - (z₀ : ℂ)).im| ≤ R_big :=
        (Complex.abs_im_le_norm _).trans (by simpa [dist_eq_norm] using hw)
      simpa [Complex.sub_im] using h1
    have hy1 : ‖exp (2 * π * I * w)‖ ≤ W := by
      rw [Complex.norm_exp, show (2 * π * I * w).re = -2 * π * w.im by simp [Complex.mul_re]]
      exact Real.exp_le_exp.mpr (by nlinarith [(abs_le.mp hwim).1, Real.pi_pos])
    have hy2 : ‖exp (-2 * π * I * w)‖ ≤ W := by
      rw [Complex.norm_exp, show (-2 * π * I * w).re = 2 * π * w.im by simp [Complex.mul_re]]
      exact Real.exp_le_exp.mpr (by nlinarith [(abs_le.mp hwim).2, Real.pi_pos])
    have hy2' : ‖(exp (2 * π * I * w))⁻¹‖ ≤ W := by
      rwa [← Complex.exp_neg, show -(2 * π * I * w) = -2 * π * I * w by ring]
    have hqt : ‖qTheta (𝕢 1 τ) (exp (2 * π * I * w))‖ ≤
        (1 + W) * Real.exp (q₀ * W / (1 - q₀)) ^ 2 := by
      rw [qTheta_eq_mul_tprod_mul_tprod (hqn.trans_lt hq0_lt), norm_mul, norm_mul]
      have h1 : ‖1 - exp (2 * π * I * w)‖ ≤ 1 + W :=
        (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
      have h2 := norm_tprod_one_sub_le hq0_pos.le hq0_lt hW_pos.le hqn hy1
      have h3 := norm_tprod_one_sub_le hq0_pos.le hq0_lt hW_pos.le hqn hy2'
      calc _ ≤ (1 + W) * (Real.exp (q₀ * W / (1 - q₀)) * Real.exp (q₀ * W / (1 - q₀))) := by gcongr
        _ = (1 + W) * Real.exp (q₀ * W / (1 - q₀)) ^ 2 := by ring
    rw [jacobiPhiNegTwo_def, hof, div_eq_mul_inv, norm_mul, norm_mul, norm_pow]
    have hden_le : ‖((∏' n : ℕ, (1 - 𝕢 1 τ ^ (n + 1))) ^ 4)⁻¹‖ ≤ max D0 0 :=
      (hD0 τ hτ).trans (le_max_left _ _)
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hqt 2
    dsimp only [B₁]; gcongr
  have hden_bd : ∀ a b : ℝ, (a = 1 / 2 ∧ b = 0) ∨ (a = 1 / 2 ∧ b = 1 / 2) ∨ (a = 0 ∧ b = 1 / 2) →
      ∃ C ≥ 0, ∀ τ ∈ Metric.closedBall (τ₀ : ℂ) r,
        ‖(jacobiPhiNegTwo (UpperHalfPlane.ofComplex τ) ((a : ℂ) * τ + (b : ℂ)))⁻¹‖ ≤ C := by
    intro a b hab
    have hcont : ContinuousOn
        (fun τ : ℂ ↦ (jacobiPhiNegTwo (UpperHalfPlane.ofComplex τ) ((a : ℂ) * τ + (b : ℂ)))⁻¹)
        (Metric.closedBall (τ₀ : ℂ) r) := by
      refine ((differentiableOn_jacobiPhiNegTwo_line (a : ℂ) (b : ℂ)).continuousOn.mono hsub).inv₀
        fun τ hτ h0 ↦ ?_
      have hof : (UpperHalfPlane.ofComplex τ : ℂ) = τ :=
        congrArg UpperHalfPlane.coe (UpperHalfPlane.ofComplex_apply_of_im_pos (hsub hτ))
      obtain ⟨p, q, hpq⟩ := (jacobiPhiNegTwo_eq_zero_iff (UpperHalfPlane.ofComplex τ) _).mp h0
      rw [hof] at hpq
      have him := congrArg Complex.im hpq
      have hre := congrArg Complex.re hpq
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re,
        Complex.intCast_im, Complex.intCast_re, zero_mul, add_zero] at him
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.intCast_re, Complex.intCast_im, zero_mul, sub_zero] at hre
      have hp : (p : ℝ) = a := mul_right_cancel₀ (hsub hτ).ne' (by linarith)
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have : (2 * p : ℤ) = 1 := by exact_mod_cast (by linarith : (2 * (p : ℝ)) = 1)
        omega
      · have : (2 * p : ℤ) = 1 := by exact_mod_cast (by linarith : (2 * (p : ℝ)) = 1)
        omega
      · have hp0 : p = 0 := by exact_mod_cast hp
        subst hp0
        have : (2 * q : ℤ) = 1 := by
          have hq : (q : ℝ) = 1 / 2 := by simp at hre; linarith
          exact_mod_cast (by linarith : (2 * (q : ℝ)) = 1)
        omega
    obtain ⟨C, hC⟩ := (isCompact_closedBall (τ₀ : ℂ) r).exists_bound_of_continuousOn hcont
    exact ⟨max C 0, le_max_right _ _, fun τ hτ ↦ (hC τ hτ).trans (le_max_left _ _)⟩
  obtain ⟨D1, hD1_nn, hD1⟩ := hden_bd 0 (1 / 2) (Or.inr (Or.inr ⟨rfl, rfl⟩))
  obtain ⟨D2, hD2_nn, hD2⟩ := hden_bd (1 / 2) (1 / 2) (Or.inr (Or.inl ⟨rfl, rfl⟩))
  obtain ⟨D3, hD3_nn, hD3⟩ := hden_bd (1 / 2) 0 (Or.inl ⟨rfl, rfl⟩)
  set B₂ : ℝ := 4 * (B₁ * D1 + Real.exp (2 * π) * B₁ * D2 + Real.exp (2 * π) * B₁ * D3)
  have hbd_zero : ∀ τ ∈ Metric.closedBall (τ₀ : ℂ) r, ∀ w ∈ Metric.closedBall (z₀ : ℂ) 1,
      ‖jacobiPhiZero (UpperHalfPlane.ofComplex τ) w‖ ≤ B₂ := fun τ hτ w hw ↦ by
    have hof : (UpperHalfPlane.ofComplex τ : ℂ) = τ :=
      congrArg UpperHalfPlane.coe (UpperHalfPlane.ofComplex_apply_of_im_pos (hsub hτ))
    have hτ_norm : ‖τ‖ ≤ ‖(τ₀ : ℂ)‖ + r := by
      have h1 : ‖τ - (τ₀ : ℂ)‖ ≤ r := by simpa [dist_eq_norm] using Metric.mem_closedBall.mp hτ
      have h2 := norm_add_le (τ - (τ₀ : ℂ)) (τ₀ : ℂ); rw [sub_add_cancel] at h2; linarith
    have hw_dist : ‖w - (z₀ : ℂ)‖ ≤ 1 := by simpa [dist_eq_norm] using hw
    have hmem : ∀ s : ℂ, ‖s‖ ≤ (‖τ‖ + 1) / 2 + 1 / 2 →
        w + s ∈ Metric.closedBall (z₀ : ℂ) R_big := fun s hs ↦ by
      rw [Metric.mem_closedBall, dist_eq_norm, show w + s - (z₀ : ℂ) = (w - (z₀ : ℂ)) + s by ring]
      exact (norm_add_le _ _).trans (by dsimp only [R_big]; linarith [norm_nonneg (τ₀ : ℂ)])
    have hyw : ‖exp (2 * π * I * w)‖ ≤ Real.exp (2 * π) := by
      rw [Complex.norm_exp, show (2 * π * I * w).re = -2 * π * w.im by simp [Complex.mul_re]]
      have h1 : |w.im| ≤ 1 := by
        simpa [Complex.sub_im] using (Complex.abs_im_le_norm (w - (z₀ : ℂ))).trans hw_dist
      exact Real.exp_le_exp.mpr (by nlinarith [(abs_le.mp h1).1, Real.pi_pos])
    rw [jacobiPhiZero_def, hof, norm_mul, show ‖(4 : ℂ)‖ = 4 by norm_num]
    refine mul_le_mul_of_nonneg_left
      ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_))
      (by norm_num)
    · rw [div_eq_mul_inv, norm_mul]
      have hd1 := hD1 τ hτ
      rw [show ((0 : ℝ) : ℂ) * τ + ((1 / 2 : ℝ) : ℂ) = 1 / 2 by push_cast; ring] at hd1
      exact mul_le_mul (hbd_neg2 τ hτ _ (hmem (1 / 2) (by
        rw [show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]; linarith [norm_nonneg τ])))
        hd1 (norm_nonneg _) hB1_nn
    · rw [div_eq_mul_inv, norm_mul, norm_mul]
      have hd2 := hD2 τ hτ
      rw [show ((1 / 2 : ℝ) : ℂ) * τ + ((1 / 2 : ℝ) : ℂ) = (τ + 1) / 2 by push_cast; ring] at hd2
      have hw2 : w + (τ + 1) / 2 ∈ Metric.closedBall (z₀ : ℂ) R_big := hmem ((τ + 1) / 2) (by
        rw [norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num]
        have := (norm_add_le τ 1).trans (by rw [norm_one]); linarith)
      exact mul_le_mul (mul_le_mul hyw (hbd_neg2 τ hτ _ hw2) (norm_nonneg _) (Real.exp_pos _).le)
        hd2 (norm_nonneg _) (by positivity)
    · rw [div_eq_mul_inv, norm_mul, norm_mul]
      have hd3 := hD3 τ hτ
      rw [show ((1 / 2 : ℝ) : ℂ) * τ + ((0 : ℝ) : ℂ) = τ / 2 by push_cast; ring] at hd3
      have hw3 : w + τ / 2 ∈ Metric.closedBall (z₀ : ℂ) R_big := hmem (τ / 2) (by
        rw [norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num]; linarith)
      exact mul_le_mul (mul_le_mul hyw (hbd_neg2 τ hτ _ hw3) (norm_nonneg _) (Real.exp_pos _).le)
        hd3 (norm_nonneg _) (by positivity)
  let g := weakJacobiEquiv m φ
  have hg_bd : ∀ j : Fin (m + 1), ∃ Cj ≥ 0, ∀ τ ∈ Metric.closedBall (τ₀ : ℂ) r,
      ‖g j (UpperHalfPlane.ofComplex τ)‖ ≤ Cj := fun j ↦ by
    have hcont : ContinuousOn (fun τ : ℂ ↦ g j (UpperHalfPlane.ofComplex τ))
        (Metric.closedBall (τ₀ : ℂ) r) :=
      (UpperHalfPlane.mdifferentiable_iff.mp (g j).holo').continuousOn.mono hsub
    obtain ⟨C, hC⟩ := (isCompact_closedBall (τ₀ : ℂ) r).exists_bound_of_continuousOn hcont
    exact ⟨max C 0, le_max_right _ _, fun τ hτ ↦ (hC τ hτ).trans (le_max_left _ _)⟩
  choose Cg hCg_nn hCg using hg_bd
  refine ⟨r, hr_pos, ∑ j : Fin (m + 1), Cg j * B₁ ^ (j : ℕ) * B₂ ^ (m - (j : ℕ)),
    Finset.sum_nonneg fun j _ ↦ by have := hCg_nn j; positivity, hsub, fun τ hτ w hw ↦ ?_⟩
  have hdecomp : φ.1 = (eichlerZagierMap m g).1 := by
    change φ.1 = (eichlerZagierMap m (weakJacobiEquiv m φ)).1; rw [eichlerZagierMap_weakJacobiEquiv]
  rw [hdecomp, eichlerZagierMap_apply]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [norm_mul, norm_mul, norm_pow, norm_pow]
  have hw_big : w ∈ Metric.closedBall (z₀ : ℂ) R_big :=
    Metric.closedBall_subset_closedBall (by dsimp only [R_big]; linarith [norm_nonneg (τ₀ : ℂ)]) hw
  have h1 := hCg j τ hτ
  have h2 := pow_le_pow_left₀ (norm_nonneg _) (hbd_neg2 τ hτ w hw_big) (j : ℕ)
  have h3 := pow_le_pow_left₀ (norm_nonneg _) (hbd_zero τ hτ w hw) (m - (j : ℕ))
  exact mul_le_mul (mul_le_mul h1 h2 (by positivity) (hCg_nn j)) h3 (by positivity)
    (mul_nonneg (hCg_nn j) (by positivity))

private lemma second_diff_quot_sub_iteratedDeriv_le {g : ℂ → ℂ} {z₀ : ℂ} {M : ℝ}
    (hg : Differentiable ℂ g) (hM : 0 ≤ M)
    (hbd : ∀ w ∈ Metric.closedBall z₀ 1, ‖g w‖ ≤ M) {h : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 1 / 2) :
    ‖(g (z₀ + (h : ℂ)) + g (z₀ - (h : ℂ)) - 2 * g z₀) / (h : ℂ) ^ 2 -
        iteratedDeriv 2 g z₀‖ ≤ 4 * M * h := by
  have hcauchy : ∀ n : ℕ, ‖((Nat.factorial n : ℂ)⁻¹ * iteratedDeriv n g z₀)‖ ≤ M := fun n ↦ by
    have hci := (hg.differentiableOn.mono
      (Set.subset_univ (Metric.closedBall z₀ 1))).circleIntegral_one_div_sub_center_pow_smul
      zero_lt_one n
    have hnorm_ci : ‖∮ w in C(z₀, 1), (1 / (w - z₀) ^ (n + 1)) • g w‖ ≤ 2 * π * 1 * M := by
      refine circleIntegral.norm_integral_le_of_norm_le_const zero_le_one fun w hw ↦ ?_
      rw [Metric.mem_sphere, dist_eq_norm] at hw
      rw [smul_eq_mul, norm_mul, norm_div, norm_one, norm_pow, hw, one_pow, div_one, one_mul]
      exact hbd w (by rw [Metric.mem_closedBall, dist_eq_norm, hw])
    rw [hci, smul_eq_mul, show (2 * π * I / (Nat.factorial n : ℂ)) * iteratedDeriv n g z₀ =
      (2 * π * I) * ((Nat.factorial n : ℂ)⁻¹ * iteratedDeriv n g z₀) by ring, norm_mul,
      show ‖(2 * π * I : ℂ)‖ = 2 * π by
        rw [norm_mul, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num, Complex.norm_real,
          Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]] at hnorm_ci
    nlinarith [Real.pi_pos]
  have htay : ∀ ε : ℝ, |ε| = 1 →
      HasSum (fun n : ℕ ↦ ((Nat.factorial n : ℂ)⁻¹ * iteratedDeriv n g z₀) * ((ε * h : ℝ) : ℂ) ^ n)
        (g (z₀ + ((ε * h : ℝ) : ℂ))) := fun ε hε ↦ by
    have h1 := Complex.hasSum_taylorSeries_on_ball (hg.differentiableOn.mono (Set.subset_univ _))
      (c := z₀) (r := 1) (z := z₀ + ((ε * h : ℝ) : ℂ)) (by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
          abs_mul, hε, one_mul, abs_of_pos hh0]; linarith)
    exact h1.congr_fun fun n ↦ by rw [add_sub_cancel_left, smul_eq_mul, smul_eq_mul]; ring
  have hp := htay 1 (by norm_num)
  have hm := htay (-1) (by norm_num)
  simp only [one_mul, neg_one_mul, Complex.ofReal_neg, ← sub_eq_add_neg] at hp hm
  have hshift := (hasSum_nat_add_iff' 3).mpr (hp.add hm)
  have hsum3 :
      ∑ i ∈ Finset.range 3, (((Nat.factorial i : ℂ)⁻¹ * iteratedDeriv i g z₀) * (h : ℂ) ^ i +
      ((Nat.factorial i : ℂ)⁻¹ * iteratedDeriv i g z₀) * (-(h : ℂ)) ^ i) =
      2 * g z₀ + iteratedDeriv 2 g z₀ * (h : ℂ) ^ 2 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat,
      inv_one, pow_zero, pow_one, iteratedDeriv_zero]; ring
  rw [hsum3] at hshift
  have hhC : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh0.ne'
  have hdiv : HasSum (fun n : ℕ ↦
      (((Nat.factorial (n + 3) : ℂ)⁻¹ * iteratedDeriv (n + 3) g z₀) *
        ((h : ℂ) ^ (n + 1) + (-1 : ℂ) ^ (n + 3) * (h : ℂ) ^ (n + 1))))
      ((g (z₀ + (h : ℂ)) + g (z₀ - (h : ℂ)) - 2 * g z₀) / (h : ℂ) ^ 2 -
        iteratedDeriv 2 g z₀) := by
    have hmul := hshift.mul_right (((h : ℂ) ^ 2)⁻¹)
    rw [show (g (z₀ + (h : ℂ)) + g (z₀ - (h : ℂ)) -
        (2 * g z₀ + iteratedDeriv 2 g z₀ * (h : ℂ) ^ 2)) * ((h : ℂ) ^ 2)⁻¹ =
        (g (z₀ + (h : ℂ)) + g (z₀ - (h : ℂ)) - 2 * g z₀) / (h : ℂ) ^ 2 -
          iteratedDeriv 2 g z₀ by field_simp [hhC]; ring] at hmul
    refine hmul.congr_fun fun n ↦ ?_
    rw [show (-(h : ℂ)) ^ (n + 3) = (-1 : ℂ) ^ (n + 3) * (h : ℂ) ^ (n + 3) by
      rw [← mul_pow, neg_one_mul], show n + 3 = (n + 1) + 2 by omega, pow_add]
    field_simp [hhC]; ring
  have hgeom : Summable fun n : ℕ ↦ (2 * M * h) * h ^ n :=
    (summable_geometric_of_lt_one hh0.le (by linarith)).mul_left _
  have hterm : ∀ n : ℕ, ‖(((Nat.factorial (n + 3) : ℂ)⁻¹ * iteratedDeriv (n + 3) g z₀) *
      ((h : ℂ) ^ (n + 1) + (-1 : ℂ) ^ (n + 3) * (h : ℂ) ^ (n + 1)))‖ ≤ (2 * M * h) * h ^ n :=
    fun n ↦ by
      rw [norm_mul]
      have h2 : ‖(h : ℂ) ^ (n + 1) + (-1 : ℂ) ^ (n + 3) * (h : ℂ) ^ (n + 1)‖ ≤ 2 * h * h ^ n :=
        (norm_add_le _ _).trans (by
          rw [norm_pow, norm_mul, norm_pow, norm_pow, norm_neg, norm_one, one_pow, one_mul,
            Complex.norm_real, Real.norm_of_nonneg hh0.le, pow_succ']; linarith)
      calc _ ≤ M * (2 * h * h ^ n) := mul_le_mul (hcauchy (n + 3)) h2 (norm_nonneg _) hM
        _ = (2 * M * h) * h ^ n := by ring
  have hsn : Summable fun n : ℕ ↦ ‖(((Nat.factorial (n + 3) : ℂ)⁻¹ * iteratedDeriv (n + 3) g z₀) *
      ((h : ℂ) ^ (n + 1) + (-1 : ℂ) ^ (n + 3) * (h : ℂ) ^ (n + 1)))‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm hgeom
  have hsum_norm := (norm_tsum_le_tsum_norm hsn).trans (hsn.tsum_le_tsum hterm hgeom)
  rw [hdiv.tsum_eq, tsum_mul_left, tsum_geometric_of_lt_one hh0.le (by linarith)] at hsum_norm
  have hinv : (1 - h)⁻¹ ≤ 2 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  calc _ ≤ (2 * M * h) * (1 - h)⁻¹ := hsum_norm
    _ ≤ (2 * M * h) * 2 := mul_le_mul_of_nonneg_left hinv (by positivity)
    _ = 4 * M * h := by ring

theorem mdifferentiable_jacobiD2_real {m : ℕ} (φ : weakJacobiSubmodule m) (z₀ : ℝ) :
    MDiff (jacobiD2 φ (z₀ : ℂ)) := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  have hφ := (isWeakJacobiFormZero_iff m φ.1).mp (mem_weakJacobiSubmodule_iff.mp φ.2)
  have hmain :
      DifferentiableOn ℂ (fun τ : ℂ ↦ iteratedDeriv 2 (φ.1 (UpperHalfPlane.ofComplex τ)) (z₀ : ℂ))
      {τ : ℂ | 0 < τ.im} := fun τ₀ hτ₀ ↦ by
    obtain ⟨r, hr_pos, M, hM, hsub, hbd⟩ := exists_bound_weakJacobi_ball_prod φ ⟨τ₀, hτ₀⟩ z₀
    have hball_sub : Metric.ball τ₀ r ⊆ Metric.closedBall τ₀ r := Metric.ball_subset_closedBall
    let Q : ℕ → ℂ → ℂ := fun k τ ↦
      let h : ℝ := 1 / ((k : ℝ) + 2)
      (φ.1 (UpperHalfPlane.ofComplex τ) ((z₀ : ℂ) + (h : ℂ)) +
        φ.1 (UpperHalfPlane.ofComplex τ) ((z₀ : ℂ) - (h : ℂ)) -
        2 * φ.1 (UpperHalfPlane.ofComplex τ) (z₀ : ℂ)) / (h : ℂ) ^ 2
    have hQ_diff : ∀ k : ℕ, DifferentiableOn ℂ (Q k) (Metric.ball τ₀ r) := fun k ↦
      ((((hφ.1 _).mono (hball_sub.trans hsub)).add ((hφ.1 _).mono (hball_sub.trans hsub))).sub
        ((differentiableOn_const 2).mul ((hφ.1 _).mono (hball_sub.trans hsub)))).div_const _
    have hQ_unif : TendstoUniformlyOn Q
        (fun τ : ℂ ↦ iteratedDeriv 2 (φ.1 (UpperHalfPlane.ofComplex τ)) (z₀ : ℂ)) atTop
        (Metric.ball τ₀ r) := by
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      obtain ⟨K, hK⟩ := exists_nat_gt (4 * M / ε)
      filter_upwards [Filter.Ici_mem_atTop K] with k hk τ hτ
      have hh0 : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
      have hh1 : 1 / ((k : ℝ) + 2) ≤ 1 / 2 := by
        rw [one_div_le_one_div (by positivity) (by norm_num)]; linarith
      rw [dist_comm, dist_eq_norm]
      refine (second_diff_quot_sub_iteratedDeriv_le (hφ.2.1 _) hM (hbd τ (hball_sub hτ))
        hh0 hh1).trans_lt ?_
      have hkR : 4 * M / ε < (k : ℝ) + 2 := by
        have hKk : (K : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        linarith
      have hmul : 4 * M < ε * ((k : ℝ) + 2) := ((div_lt_iff₀ hε).mp hkR).trans_eq (mul_comm _ _)
      rw [mul_one_div, div_lt_iff₀ (by positivity)]; linarith
    exact ((hQ_unif.tendstoLocallyUniformlyOn.differentiableOn (Eventually.of_forall hQ_diff)
      Metric.isOpen_ball).differentiableAt (Metric.isOpen_ball.mem_nhds
      (Metric.mem_ball_self hr_pos))).differentiableWithinAt
  exact ((differentiableOn_const ((2 * π * I) ^ (-2 : ℤ))).mul hmain).congr fun τ _ ↦ by
    simp [jacobiD2_def]

theorem meromorphicAt_and_laurentQExpansion_jacobiD2_real {m : ℕ} (hm : 1 ≤ m)
    (φ : weakJacobiSubmodule m) (z₀ : ℝ) :
    MeromorphicAt (cuspFunction 1 (jacobiD2 φ (z₀ : ℂ))) 0 ∧
      laurentQExpansion 1 (jacobiD2 φ (z₀ : ℂ)) =
        ((PowerSeries.mk fun n : ℕ ↦
          ∑ l ∈ Finset.Icc (-((m + 2 * n : ℕ) : ℤ)) ((m + 2 * n : ℕ) : ℤ),
            (l : ℂ) ^ 2 * weakJacobiCoeffMap m φ n l * exp (2 * π * I * (l : ℂ) * (z₀ : ℂ)) :
            PowerSeries ℂ) : LaurentSeries ℂ) := by
  obtain ⟨C, R, hC, hR, hcsum, hcbd⟩ := weakJacobi_coeff_bound φ
  let Y₀ : ℝ := max 1 (2 + Real.log (2 * R) / (2 * π))
  refine meromorphicAt_and_laurentQExpansion_of_hasSum_qParam one_pos ?_
  rw [Filter.Eventually, UpperHalfPlane.atImInfty_mem]
  refine ⟨Y₀ + 1, fun τ hτ ↦ ?_⟩
  have hy : Y₀ < (τ : ℂ).im := lt_of_lt_of_le (by linarith) hτ
  set ρ : ℝ := R * Real.exp (4 * π) * Real.exp (-2 * π * (τ : ℂ).im)
  have hρ_lt : ρ < 1 / 2 := by
    have hlt := lt_of_le_of_lt (le_max_right 1 _) hy
    have hlog : Real.log (2 * R) < 2 * π * (τ : ℂ).im - 4 * π := by
      have := (div_lt_iff₀ (by positivity : 0 < 2 * π)).mp
        (by linarith : Real.log (2 * R) / (2 * π) < (τ : ℂ).im - 2)
      linarith
    have hexp : 2 * R < Real.exp (2 * π * (τ : ℂ).im - 4 * π) := by
      rw [← Real.exp_log (by linarith : 0 < 2 * R)]; exact Real.exp_lt_exp.mpr hlog
    rw [Real.exp_sub, lt_div_iff₀ (Real.exp_pos _)] at hexp
    dsimp only [ρ]
    rw [show -2 * π * (τ : ℂ).im = -(2 * π * (τ : ℂ).im) by ring, Real.exp_neg,
      ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos _)]; linarith
  have hq_norm : ‖𝕢 1 (τ : ℂ)‖ = Real.exp (-2 * π * (τ : ℂ).im) := by
    simp only [Function.Periodic.qParam, Complex.ofReal_one, div_one, Complex.norm_exp]
    congr 1; simp [Complex.mul_re]
  let f : ℕ → ℂ → ℂ := fun n z ↦
    (∑ l ∈ Finset.Icc (-((m + 2 * n : ℕ) : ℤ)) ((m + 2 * n : ℕ) : ℤ),
      weakJacobiCoeffMap m φ n l * exp (2 * π * I * (l : ℂ) * z)) * 𝕢 1 (τ : ℂ) ^ n
  let F : ℕ → ℂ → ℂ := fun N z ↦ ∑ n ∈ Finset.range N, f n z
  have hF_diff : ∀ N : ℕ, DifferentiableOn ℂ (F N) (Metric.ball (z₀ : ℂ) 1) := fun N ↦
    DifferentiableOn.fun_sum fun n _ ↦ (DifferentiableOn.fun_sum fun _ _ ↦ by fun_prop).mul_const _
  have hf_bound : ∀ n : ℕ, ∀ z ∈ Metric.ball (z₀ : ℂ) 1,
      ‖f n z‖ ≤ (C * Real.exp (2 * π * (m : ℝ))) * ρ ^ n := fun n z hz ↦ by
    have hzim : |z.im| ≤ 1 := by
      have h1 : |(z - (z₀ : ℂ)).im| ≤ 1 :=
        ((Complex.abs_im_le_norm (z - (z₀ : ℂ))).trans_lt (by simpa [dist_eq_norm] using hz)).le
      simpa [Complex.sub_im] using h1
    dsimp only [f]; rw [norm_mul, norm_pow, hq_norm]
    have hsum_le : ‖∑ l ∈ Finset.Icc (-((m + 2 * n : ℕ) : ℤ)) ((m + 2 * n : ℕ) : ℤ),
          weakJacobiCoeffMap m φ n l * exp (2 * π * I * (l : ℂ) * z)‖ ≤
        (C * R ^ n) * Real.exp (2 * π * ((m : ℝ) + 2 * (n : ℝ))) := by
      calc ‖∑ l ∈ Finset.Icc (-((m + 2 * n : ℕ) : ℤ)) ((m + 2 * n : ℕ) : ℤ),
              weakJacobiCoeffMap m φ n l * exp (2 * π * I * (l : ℂ) * z)‖
          ≤ ∑ l ∈ Finset.Icc (-((m + 2 * n : ℕ) : ℤ)) ((m + 2 * n : ℕ) : ℤ),
              ‖weakJacobiCoeffMap m φ n l * exp (2 * π * I * (l : ℂ) * z)‖ := norm_sum_le _ _
        _ ≤ ∑ l ∈ Finset.Icc (-((m + 2 * n : ℕ) : ℤ)) ((m + 2 * n : ℕ) : ℤ),
              ‖weakJacobiCoeffMap m φ n l‖ * Real.exp (2 * π * ((m : ℝ) + 2 * (n : ℝ))) := by
            refine Finset.sum_le_sum fun l hl ↦ ?_
            rw [norm_mul, Complex.norm_exp,
              show (2 * π * I * (l : ℂ) * z).re = -2 * π * (l : ℝ) * z.im by simp [Complex.mul_re]]
            refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
            rw [Finset.mem_Icc] at hl
            have hl1 : -((m + 2 * n : ℕ) : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl.1
            have hl2 : (l : ℝ) ≤ ((m + 2 * n : ℕ) : ℝ) := by exact_mod_cast hl.2
            have hlR : |(l : ℝ)| ≤ (m : ℝ) + 2 * (n : ℝ) := abs_le.mpr
              ⟨by push_cast at hl1; linarith, by push_cast at hl2; linarith⟩
            have hmul : |(l : ℝ) * z.im| ≤ (m : ℝ) + 2 * (n : ℝ) := by
              rw [abs_mul]; nlinarith [abs_nonneg (l : ℝ), abs_nonneg z.im]
            nlinarith [(abs_le.mp hmul).1, Real.pi_pos]
        _ ≤ (C * R ^ n) * Real.exp (2 * π * ((m : ℝ) + 2 * (n : ℝ))) := by
            rw [← Finset.sum_mul]
            exact mul_le_mul_of_nonneg_right
              (((hcsum n).sum_le_tsum _ fun _ _ ↦ norm_nonneg _).trans (hcbd n))
              (Real.exp_pos _).le
    calc _ ≤ (C * R ^ n) * Real.exp (2 * π * ((m : ℝ) + 2 * (n : ℝ))) *
          Real.exp (-2 * π * (τ : ℂ).im) ^ n := by gcongr
      _ = (C * Real.exp (2 * π * (m : ℝ))) * ρ ^ n := by
          dsimp only [ρ]; rw [mul_pow, mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
          have h1 : Real.exp (2 * π * ((m : ℝ) + 2 * (n : ℝ))) =
              Real.exp (2 * π * (m : ℝ)) * Real.exp ((n : ℝ) * (4 * π)) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [h1]; ring
  have hF_unif : TendstoUniformlyOn F (φ.1 τ) atTop (Metric.ball (z₀ : ℂ) 1) := by
    have ht := (tendstoUniformlyOn_tsum
      ((summable_geometric_of_lt_one (by positivity) (by linarith)).mul_left _)
      hf_bound).congr_right fun z _ ↦ (isWeakJacobiExpansion_finset_sum hm φ τ z).tsum_eq
    rw [Metric.tendstoUniformlyOn_iff] at ht ⊢
    intro ε hε
    obtain ⟨s₀, hs₀⟩ := Filter.eventually_atTop.mp (ht ε hε)
    refine Filter.eventually_atTop.mpr ⟨s₀.sup id + 1, fun N hN z hz ↦
      hs₀ (Finset.range N) (fun x hx ↦
      Finset.mem_range.mpr (lt_of_le_of_lt (Finset.le_sup (f := id) hx) hN)) z hz⟩
  have hlim := ((hF_unif.tendstoLocallyUniformlyOn.deriv (Eventually.of_forall hF_diff)
    Metric.isOpen_ball).deriv (Eventually.of_forall fun N ↦ (hF_diff N).deriv Metric.isOpen_ball)
    Metric.isOpen_ball).tendsto_at (Metric.mem_ball_self zero_lt_one)
  have hderiv_exp : ∀ (c : ℂ) (l : ℤ),
      deriv (fun z : ℂ ↦ c * exp (2 * π * I * (l : ℂ) * z)) =
        fun z : ℂ ↦ ((2 * π * I * (l : ℂ)) * c) * exp (2 * π * I * (l : ℂ) * z) := fun c l ↦ by
    funext z
    have h1 : HasDerivAt (fun w : ℂ ↦ 2 * π * I * (l : ℂ) * w) (2 * π * I * (l : ℂ)) z := by
      simpa using (hasDerivAt_id z).const_mul (2 * π * I * (l : ℂ))
    rw [(h1.cexp.const_mul c).deriv]; ring
  have hiter_F : ∀ N : ℕ, deriv (deriv (F N)) (z₀ : ℂ) =
      (2 * π * I) ^ 2 * ∑ n ∈ Finset.range N,
        (∑ l ∈ Finset.Icc (-((m + 2 * n : ℕ) : ℤ)) ((m + 2 * n : ℕ) : ℤ),
          (l : ℂ) ^ 2 * weakJacobiCoeffMap m φ n l * exp (2 * π * I * (l : ℂ) * (z₀ : ℂ))) *
          𝕢 1 (τ : ℂ) ^ n := fun N ↦ by
    have hF1 : deriv (F N) = fun z ↦ ∑ n ∈ Finset.range N,
        (∑ l ∈ Finset.Icc (-((m + 2 * n : ℕ) : ℤ)) ((m + 2 * n : ℕ) : ℤ),
          ((2 * π * I * (l : ℂ)) * weakJacobiCoeffMap m φ n l) * exp (2 * π * I * (l : ℂ) * z)) *
          𝕢 1 (τ : ℂ) ^ n := by
      funext z; dsimp only [F, f]; rw [deriv_fun_sum fun _ _ ↦ by fun_prop]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [deriv_mul_const (by fun_prop), deriv_fun_sum fun _ _ ↦ by fun_prop]
      congr 1; exact Finset.sum_congr rfl fun l _ ↦ congrFun (hderiv_exp _ l) z
    rw [hF1, deriv_fun_sum fun _ _ ↦ by fun_prop, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [deriv_mul_const (by fun_prop), deriv_fun_sum fun _ _ ↦ by fun_prop, ← mul_assoc,
      Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [congrFun (hderiv_exp _ l) (z₀ : ℂ)]; ring
  have hpiI : (2 * π * I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  change HasSum _ _
  rw [hasSum_iff_tendsto_nat_of_summable_norm]
  · have hlim' := hlim.const_mul ((2 * π * I) ^ (-2 : ℤ))
    rw [show (2 * π * I) ^ (-2 : ℤ) * deriv (deriv (φ.1 τ)) (z₀ : ℂ) = jacobiD2 φ (z₀ : ℂ) τ by
      rw [jacobiD2_def, iteratedDeriv_succ, iteratedDeriv_one]] at hlim'
    exact hlim'.congr fun N ↦ by
      dsimp only [Function.comp_def]
      rw [hiter_F N, ← mul_assoc, zpow_neg, zpow_ofNat,
        inv_mul_cancel₀ (pow_ne_zero 2 hpiI), one_mul]
  · have hgeom : Summable fun n : ℕ ↦ (6 * ((m : ℝ) + 2) ^ 2 * C) * ((3 / 2 : ℝ) * ρ) ^ n :=
      (summable_geometric_of_lt_one (by positivity) (by linarith)).mul_left _
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hgeom
    rw [norm_mul, norm_pow, hq_norm]
    have hsum_le : ‖∑ l ∈ Finset.Icc (-((m + 2 * n : ℕ) : ℤ)) ((m + 2 * n : ℕ) : ℤ),
          (l : ℂ) ^ 2 * weakJacobiCoeffMap m φ n l * exp (2 * π * I * (l : ℂ) * (z₀ : ℂ))‖ ≤
        ((m : ℝ) + 2 * (n : ℝ)) ^ 2 * (C * R ^ n) := by
      calc ‖∑ l ∈ Finset.Icc (-((m + 2 * n : ℕ) : ℤ)) ((m + 2 * n : ℕ) : ℤ),
              (l : ℂ) ^ 2 * weakJacobiCoeffMap m φ n l * exp (2 * π * I * (l : ℂ) * (z₀ : ℂ))‖
          ≤ ∑ l ∈ Finset.Icc (-((m + 2 * n : ℕ) : ℤ)) ((m + 2 * n : ℕ) : ℤ),
              ‖(l : ℂ) ^ 2 * weakJacobiCoeffMap m φ n l * exp (2 * π * I * (l : ℂ) * (z₀ : ℂ))‖ :=
            norm_sum_le _ _
        _ ≤ ∑ l ∈ Finset.Icc (-((m + 2 * n : ℕ) : ℤ)) ((m + 2 * n : ℕ) : ℤ),
              ((m : ℝ) + 2 * (n : ℝ)) ^ 2 * ‖weakJacobiCoeffMap m φ n l‖ := by
            refine Finset.sum_le_sum fun l hl ↦ ?_
            rw [norm_mul, norm_mul, norm_pow, Complex.norm_intCast, Complex.norm_exp,
              show (2 * π * I * (l : ℂ) * (z₀ : ℂ)).re = 0 by simp [Complex.mul_re], Real.exp_zero,
              mul_one]
            rw [Finset.mem_Icc] at hl
            have hl1 : -((m + 2 * n : ℕ) : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl.1
            have hl2 : (l : ℝ) ≤ ((m + 2 * n : ℕ) : ℝ) := by exact_mod_cast hl.2
            have hlR : |(l : ℝ)| ≤ (m : ℝ) + 2 * (n : ℝ) := abs_le.mpr
              ⟨by push_cast at hl1; linarith, by push_cast at hl2; linarith⟩
            have hsq : |(l : ℝ)| ^ 2 ≤ ((m : ℝ) + 2 * (n : ℝ)) ^ 2 := by
              nlinarith [abs_nonneg (l : ℝ)]
            exact mul_le_mul_of_nonneg_right hsq (norm_nonneg _)
        _ ≤ ((m : ℝ) + 2 * (n : ℝ)) ^ 2 * (C * R ^ n) := by
            rw [← Finset.mul_sum]
            exact mul_le_mul_of_nonneg_left
              (((hcsum n).sum_le_tsum _ fun _ _ ↦ norm_nonneg _).trans (hcbd n)) (by positivity)
    have hexp_ge : 1 ≤ Real.exp (4 * π) := Real.one_le_exp (by positivity)
    have hRρ : R * Real.exp (-2 * π * (τ : ℂ).im) ≤ ρ := by
      dsimp only [ρ]
      calc R * Real.exp (-2 * π * (τ : ℂ).im) = R * 1 * Real.exp (-2 * π * (τ : ℂ).im) := by ring
        _ ≤ R * Real.exp (4 * π) * Real.exp (-2 * π * (τ : ℂ).im) := by gcongr
    have hpoly := sq_add_two_mul_le m n
    calc _ ≤ ((m : ℝ) + 2 * (n : ℝ)) ^ 2 * (C * R ^ n) * Real.exp (-2 * π * (τ : ℂ).im) ^ n := by
          gcongr
      _ = ((m : ℝ) + 2 * (n : ℝ)) ^ 2 * C * (R * Real.exp (-2 * π * (τ : ℂ).im)) ^ n := by
          rw [mul_pow]; ring
      _ ≤ (6 * ((m : ℝ) + 2) ^ 2 * ((3 : ℝ) / 2) ^ n) * C * ρ ^ n := by gcongr
      _ = (6 * ((m : ℝ) + 2) ^ 2 * C) * ((3 / 2 : ℝ) * ρ) ^ n := by rw [mul_pow]; ring

theorem iteratedDeriv_two_exp_mul_even {h : ℂ → ℂ} {a : ℂ}
    (hd : Differentiable ℂ h) (heven : ∀ u, h (-u) = h u) :
    iteratedDeriv 2 (fun u : ℂ ↦ exp (a * u ^ 2) * h u) 0 = 2 * a * h 0 + iteratedDeriv 2 h 0 := by
  have hd0 : deriv h 0 = 0 := by
    have h0' : HasDerivAt h (deriv h 0) (-(0 : ℂ)) := by rw [neg_zero]; exact (hd 0).hasDerivAt
    have h1 : HasDerivAt (h ∘ Neg.neg) (-deriv h 0) 0 := by
      simpa [mul_neg_one] using h0'.comp (0 : ℂ) (hasDerivAt_neg (0 : ℂ))
    have h2 : HasDerivAt (h ∘ Neg.neg) (deriv h 0) 0 := by
      simpa only [Function.comp_def, heven] using (hd 0).hasDerivAt
    exact (mul_eq_zero.mp (by linear_combination -(h1.unique h2) : 2 * deriv h 0 = 0)).resolve_left
      two_ne_zero
  rw [iteratedDeriv_fun_mul (by fun_prop) (hd.contDiff (n := 2)).contDiffAt]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.choose_zero_right, Nat.choose_one_right, Nat.choose_self, Nat.cast_one, Nat.cast_ofNat,
    one_mul, Nat.sub_zero, show (2 : ℕ) - 1 = 1 by rfl, Nat.sub_self,
    iteratedDeriv_zero, iteratedDeriv_one]
  have hf2 : iteratedDeriv 2 (fun u : ℂ ↦ exp (a * u ^ 2)) 0 = 2 * a := by
    have h1 : deriv (fun u : ℂ ↦ exp (a * u ^ 2)) = fun u : ℂ ↦ (2 * a * u) * exp (a * u ^ 2) := by
      funext u
      have hu : HasDerivAt (fun w : ℂ ↦ a * w ^ 2) (2 * a * u) u := by
        convert ((hasDerivAt_pow 2 u).const_mul a) using 1; ring
      exact (hu.cexp.deriv).trans (by ring)
    rw [iteratedDeriv_succ, iteratedDeriv_one, h1]
    have ha : HasDerivAt (fun u : ℂ ↦ 2 * a * u) (2 * a) 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).const_mul (2 * a)
    have hb : HasDerivAt (fun u : ℂ ↦ exp (a * u ^ 2)) 0 0 := by
      simpa using ((hasDerivAt_pow 2 (0 : ℂ)).const_mul a).cexp
    simpa using (ha.fun_mul hb).deriv
  rw [hf2, hd0]; simp; ring

private lemma jacobiD2_S_slash_zero {m : ℕ} (φ : weakJacobiSubmodule m) (τ : ℍ) :
    (jacobiD2 φ 0 ∣[(2 : ℤ)] ModularGroup.S) τ =
      jacobiD2 φ 0 τ + (m : ℂ) / (π * I * (τ : ℂ)) * φ.1 τ 0 := by
  have hφ := (isWeakJacobiFormZero_iff m φ.1).mp (mem_weakJacobiSubmodule_iff.mp φ.2)
  have hτ : (τ : ℂ) ≠ 0 := UpperHalfPlane.ne_zero τ
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hden : UpperHalfPlane.denom ModularGroup.S τ = (τ : ℂ) := by
    rw [ModularGroup.denom_apply]; simp [ModularGroup.S]
  have hmod : (fun u : ℂ ↦ φ.1 (ModularGroup.S • τ) (u / (τ : ℂ))) =
      fun u : ℂ ↦ exp ((2 * π * I * (m : ℂ) / (τ : ℂ)) * u ^ 2) * φ.1 τ u := by
    funext u
    have hS := hφ.2.2.1 ModularGroup.S τ u
    have h10 : ((ModularGroup.S : Matrix (Fin 2) (Fin 2) ℤ) 1 0) = 1 := rfl
    have h11 : ((ModularGroup.S : Matrix (Fin 2) (Fin 2) ℤ) 1 1) = 0 := rfl
    simp only [h10, h11, Int.cast_one, Int.cast_zero, one_mul, add_zero, mul_one] at hS
    rw [hS]; congr 2; ring
  have hcomp : iteratedDeriv 2 (fun u : ℂ ↦ φ.1 (ModularGroup.S • τ) (u / (τ : ℂ))) 0 =
      ((τ : ℂ) ^ 2)⁻¹ * iteratedDeriv 2 (φ.1 (ModularGroup.S • τ)) 0 := by
    rw [show (fun u : ℂ ↦ φ.1 (ModularGroup.S • τ) (u / (τ : ℂ))) =
      fun u : ℂ ↦ φ.1 (ModularGroup.S • τ) ((τ : ℂ)⁻¹ * u) by funext u; rw [div_eq_inv_mul],
      iteratedDeriv_comp_const_mul ((hφ.2.1 _).contDiff (n := 2))]
    simp [inv_pow]
  have hlhs := iteratedDeriv_two_exp_mul_even (a := 2 * π * I * (m : ℂ) / (τ : ℂ))
    (hφ.2.1 τ) ((mem_weakJacobiSubmodule_iff.mp φ.2).even τ)
  rw [← hmod, hcomp] at hlhs
  rw [ModularForm.SL_slash_apply, jacobiD2_def, jacobiD2_def, hden, zpow_neg, zpow_ofNat,
    zpow_neg, zpow_ofNat]
  have h2 := congrArg (((2 * π * I) ^ 2)⁻¹ * ·) hlhs
  have hgoal :
      ((2 * π * I) ^ 2)⁻¹ * iteratedDeriv 2 (φ.1 (ModularGroup.S • τ)) 0 * ((τ : ℂ) ^ 2)⁻¹ =
      ((2 * π * I) ^ 2)⁻¹ * (((τ : ℂ) ^ 2)⁻¹ * iteratedDeriv 2 (φ.1 (ModularGroup.S • τ)) 0) := by
    ring
  rw [hgoal, h2]; field_simp [hτ, hpi, Complex.I_ne_zero]; ring

private lemma weakJacobi_eval_zero_const {m : ℕ} (hm : 1 ≤ m) (φ : weakJacobiSubmodule m) (τ : ℍ) :
    φ.1 τ 0 =
      ∑ l ∈ Finset.Icc (-((m + 2 * 0 : ℕ) : ℤ)) ((m + 2 * 0 : ℕ) : ℤ),
        weakJacobiCoeffMap m φ 0 l := by
  let g := weakJacobiEquiv m φ
  have hG1 :
      Subgroup.map (Matrix.SpecialLinearGroup.mapGL (R := ℤ) ℝ) (CongruenceSubgroup.Gamma 1) =
        (Matrix.SpecialLinearGroup.mapGL (R := ℤ) ℝ).range := by
    ext x; simp only [Subgroup.mem_map, MonoidHom.mem_range]
    exact ⟨fun ⟨γ, _, h⟩ ↦ ⟨γ, h⟩, fun ⟨γ, h⟩ ↦ ⟨γ, CongruenceSubgroup.mem_Gamma_one γ, h⟩⟩
  let g0 : ModularForm (Matrix.SpecialLinearGroup.mapGL (R := ℤ) ℝ).range 0 :=
    { toFun := (g ⟨0, Nat.zero_lt_succ m⟩).toFun
      slash_action_eq' := fun γ hγ ↦ by
        rw [← hG1] at hγ
        simpa only [Fin.val_zero, Nat.cast_zero, mul_zero] using
          (g ⟨0, Nat.zero_lt_succ m⟩).slash_action_eq' γ hγ
      holo' := (g ⟨0, Nat.zero_lt_succ m⟩).holo'
      bdd_at_cusps' := fun {c} hc ↦ by
        rw [← hG1] at hc
        simpa only [Fin.val_zero, Nat.cast_zero, mul_zero] using
          (g ⟨0, Nat.zero_lt_succ m⟩).bdd_at_cusps' hc }
  obtain ⟨c0, hc0⟩ := ModularFormClass.levelOne_weight_zero_const g0
  have hconst : ∀ τ' : ℍ, φ.1 τ' 0 = c0 * (12 : ℂ) ^ m := fun τ' ↦ by
    have hdecomp : φ.1 = (eichlerZagierMap m g).1 := by
      change φ.1 = (eichlerZagierMap m (weakJacobiEquiv m φ)).1
      rw [eichlerZagierMap_weakJacobiEquiv]
    rw [hdecomp, eichlerZagierMap_apply, Finset.sum_eq_single (0 : Fin (m + 1))]
    · have h1 : (g 0) τ' = c0 := congrFun hc0 τ'
      rw [h1]; simp
    · intro j _ hj; simp [zero_pow (fun h ↦ hj (Fin.ext h))]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hmer := meromorphicAt_and_laurentQExpansion_jacobi_const hm φ 0
  have hconst_exp :
      laurentQExpansion 1 (fun τ' : ℍ ↦ φ.1 τ' 0) = HahnSeries.C (c0 * (12 : ℂ) ^ m) := by
    rw [show (fun τ' : ℍ ↦ φ.1 τ' 0) = fun _ : ℍ ↦ c0 * (12 : ℂ) ^ m from funext hconst,
      laurentQExpansion_const]
  have hcoeff := congrArg (fun L : LaurentSeries ℂ ↦ L.coeff 0) (hmer.2.symm.trans hconst_exp)
  rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) by rfl, HahnSeries.ofPowerSeries_apply_coeff,
    PowerSeries.coeff_mk] at hcoeff
  simp only [mul_zero, Complex.exp_zero, mul_one, HahnSeries.C_apply, Nat.cast_zero,
    HahnSeries.coeff_single_same] at hcoeff
  rw [hconst τ, ← hcoeff]; rfl

/-- For every extremal weak Jacobi form of index `m ≥ 1`, the constant Fourier coefficient is
$c(0, 0) = 12 m - 2$. -/
theorem extremal_coeff_zero_zero {m : ℕ} (hm : 1 ≤ m) (φ : weakJacobiSubmodule m)
    (hext : ∀ (n : ℕ) (l : ℤ), -(m : ℤ) ≤ l → l ≤ -1 → 4 * (m : ℤ) * (n : ℤ) - l ^ 2 < 0 →
      weakJacobiCoeffMap m φ n l = (superVirasoroVacuumCoeff m n l : ℂ)) :
    weakJacobiCoeffMap m φ 0 0 = 12 * (m : ℂ) - 2 := by
  have hφ := (isWeakJacobiFormZero_iff m φ.1).mp (mem_weakJacobiSubmodule_iff.mp φ.2)
  have h0 : ∀ τ : ℍ, φ.1 τ 0 = weakJacobiCoeffMap m φ 0 0 + 2 := fun τ ↦ by
    have h1 := weakJacobi_eval_zero_const hm φ τ
    have h2 := extremal_f0_eval hm φ hext 0
    simp only [mul_zero, Complex.exp_zero, mul_one] at h2
    rw [h1, show (∑ l ∈ Finset.Icc (-((m + 2 * 0 : ℕ) : ℤ)) ((m + 2 * 0 : ℕ) : ℤ),
      weakJacobiCoeffMap m φ 0 l) = ∑ l ∈ Finset.Icc (-((m + 0 : ℕ) : ℤ)) ((m + 0 : ℕ) : ℤ),
      weakJacobiCoeffMap m φ 0 l by rfl, h2]; ring
  set C₀ : ℂ := weakJacobiCoeffMap m φ 0 0 + 2
  let h : ℍ → ℂ := jacobiD2 φ 0 - ((m : ℂ) * C₀ / 6) • EisensteinSeries.E2
  have hh_mdiff : MDiff h :=
    (mdifferentiable_jacobiD2_real φ 0).sub (mdifferentiable_const.mul _root_.E2_mdifferentiable)
  have hh_T : h ∣[(2 : ℤ)] ModularGroup.T = h := by
    ext τ; have hT : φ.1 ((1 : ℝ) +ᵥ τ) = φ.1 τ := funext fun z ↦ by
      have hmT := hφ.2.2.1 ModularGroup.T τ z
      rw [UpperHalfPlane.modular_T_smul] at hmT; simpa [ModularGroup.T] using hmT
    have hdenT : UpperHalfPlane.denom (ModularGroup.T : GL (Fin 2) ℝ) τ = 1 := by
      rw [ModularGroup.denom_apply]; simp [ModularGroup.T]
    have hE_T : EisensteinSeries.E2 ((1 : ℝ) +ᵥ τ) = EisensteinSeries.E2 τ := by
      rw [← UpperHalfPlane.modular_T_smul]; exact EisensteinSeries.E2_T_smul τ
    rw [ModularForm.SL_slash_apply, UpperHalfPlane.modular_T_smul, hdenT]
    simp [h, jacobiD2_def, hT, hE_T]
  have hh_S : h ∣[(2 : ℤ)] ModularGroup.S = h := by
    ext τ; have hE_S := E2_S_slash_apply τ; have hD_S := jacobiD2_S_slash_zero φ τ
    rw [ModularForm.SL_slash_apply] at hE_S hD_S ⊢
    dsimp only [h, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [sub_mul, mul_assoc, hD_S, hE_S, h0 τ]
    have hτ : (τ : ℂ) ≠ 0 := UpperHalfPlane.ne_zero τ
    have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp [hτ, hpi, Complex.I_ne_zero]; ring
  obtain ⟨hD_mer, hD_exp⟩ := meromorphicAt_and_laurentQExpansion_jacobiD2_real hm φ 0
  obtain ⟨hE_mer, hE_exp⟩ := meromorphicAt_and_laurentQExpansion_E2
  simp only [Complex.ofReal_zero] at hD_mer hD_exp
  have hE_smul_mer : MeromorphicAt (cuspFunction 1 (((m : ℂ) * C₀ / 6) • EisensteinSeries.E2)) 0 :=
    meromorphicAt_cuspFunction_mul (meromorphicAt_cuspFunction_const _) hE_mer
  have hh_mer : MeromorphicAt (cuspFunction 1 h) 0 :=
    meromorphicAt_cuspFunction_sub hD_mer hE_smul_mer
  have hh_exp : laurentQExpansion 1 h =
      laurentQExpansion 1 (jacobiD2 φ 0) -
        ((m : ℂ) * C₀ / 6) • laurentQExpansion 1 EisensteinSeries.E2 := by
    rw [show h = jacobiD2 φ 0 - (((m : ℂ) * C₀ / 6) • EisensteinSeries.E2) from rfl,
      laurentQExpansion_sub hD_mer hE_smul_mer, laurentQExpansion_smul hE_mer]
  have hzero := laurentQExpansion_coeff_zero_eq_zero_of_weight_two hh_mdiff
    (SlashInvariantForm.slash_action_generators_SL2Z hh_S hh_T) hh_mer
  have hcoeff0 : (laurentQExpansion 1 (jacobiD2 φ 0)).coeff 0 = 2 * (m : ℂ) ^ 2 := by
    rw [hD_exp, show (0 : ℤ) = ((0 : ℕ) : ℤ) by rfl, HahnSeries.ofPowerSeries_apply_coeff,
      PowerSeries.coeff_mk]
    simp only [mul_zero, Complex.exp_zero, mul_one]
    have hm_ne : (m : ℤ) ≠ 0 := by omega
    have hnm_ne : -(m : ℤ) ≠ 0 := by omega
    have hmnm : (m : ℤ) ≠ -(m : ℤ) := by omega
    set S : Finset ℤ := Finset.Icc (-(m : ℤ)) (m : ℤ)
    rw [show Finset.Icc (-((m + 0 : ℕ) : ℤ)) ((m + 0 : ℕ) : ℤ) = S by simp [S]]
    have hsub : ({(0 : ℤ), (m : ℤ), -(m : ℤ)} : Finset ℤ) ⊆ S := fun x hx ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      simp only [S, Finset.mem_Icc]; rcases hx with rfl | rfl | rfl <;> omega
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_insert (by simp [hm_ne.symm, hnm_ne.symm]), Finset.sum_insert (by simp [hmnm]),
        Finset.sum_singleton, extremal_coeff_zero hm φ hext (m : ℤ), ite_eq_left (Or.inl rfl),
        extremal_coeff_zero hm φ hext (-(m : ℤ)), ite_eq_left (Or.inr rfl)]; simp; ring
    · intro l _ hl; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
      rw [extremal_coeff_zero hm φ hext l, ite_eq_right (by tauto), ite_eq_right hl.1, mul_zero]
  have hE0 : (laurentQExpansion 1 EisensteinSeries.E2).coeff 0 = 1 := by
    rw [hE_exp, show (0 : ℤ) = ((0 : ℕ) : ℤ) by rfl, coeff_intSeriesToLaurent_nat,
      coeff_svE2Series, ite_eq_left rfl, Int.cast_one]
  rw [hh_exp, HahnSeries.coeff_sub, hcoeff0, HahnSeries.coeff_smul, hE0, smul_eq_mul,
    mul_one] at hzero
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hC0_eq : C₀ = 12 * (m : ℂ) := by
    have : (m : ℂ) * (12 * (m : ℂ) - C₀) = 0 := by linear_combination 6 * hzero
    linear_combination -((mul_eq_zero.mp this).resolve_left hmC)
  dsimp only [C₀] at hC0_eq; linear_combination hC0_eq

theorem extremal_f0_second_deriv_eval {m : ℕ} (hm : 1 ≤ m) (φ : weakJacobiSubmodule m)
    (hext : ∀ (n : ℕ) (l : ℤ), -(m : ℤ) ≤ l → l ≤ -1 → 4 * (m : ℤ) * (n : ℤ) - l ^ 2 < 0 →
      weakJacobiCoeffMap m φ n l = (superVirasoroVacuumCoeff m n l : ℂ)) (z : ℂ) :
    (∑ l ∈ Finset.Icc (-((m + 2 * 0 : ℕ) : ℤ)) ((m + 2 * 0 : ℕ) : ℤ),
      (l : ℂ) ^ 2 * weakJacobiCoeffMap m φ 0 l * exp (2 * π * I * (l : ℂ) * z)) =
        (m : ℂ) ^ 2 * (exp (2 * π * I * (m : ℂ) * z) + exp (-2 * π * I * (m : ℂ) * z)) := by
  have hm_ne : (m : ℤ) ≠ 0 := by omega
  have hnm_ne : -(m : ℤ) ≠ 0 := by omega
  have hmnm : (m : ℤ) ≠ -(m : ℤ) := by omega
  set S : Finset ℤ := Finset.Icc (-(m : ℤ)) (m : ℤ)
  rw [show Finset.Icc (-((m + 2 * 0 : ℕ) : ℤ)) ((m + 2 * 0 : ℕ) : ℤ) = S by simp [S]]
  have hsub : ({(0 : ℤ), (m : ℤ), -(m : ℤ)} : Finset ℤ) ⊆ S := fun x hx ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    simp only [S, Finset.mem_Icc]; rcases hx with rfl | rfl | rfl <;> omega
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_insert (by simp [hm_ne.symm, hnm_ne.symm]), Finset.sum_insert (by simp [hmnm]),
      Finset.sum_singleton, extremal_coeff_zero hm φ hext (m : ℤ), ite_eq_left (Or.inl rfl),
      extremal_coeff_zero hm φ hext (-(m : ℤ)), ite_eq_left (Or.inr rfl)]; simp; ring
  · intro l _ hl; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
    rw [extremal_coeff_zero hm φ hext l, ite_eq_right (by tauto), ite_eq_right hl.1]; simp

theorem jacobiD2_S_slash_half {m : ℕ} (φ : weakJacobiSubmodule m) (τ : ℍ) :
    (jacobiD2 φ ((1 / 2 : ℝ) : ℂ) ∣[(2 : ℤ)] ModularGroup.S) τ =
      exp (π * I * (m : ℂ) * (τ : ℂ) / 2) * (((m : ℂ) / (π * I * (τ : ℂ))) * φ.1 τ ((τ : ℂ) / 2) +
        (2 * π * I) ^ (-2 : ℤ) * iteratedDeriv 2
          (fun u : ℂ ↦ exp (2 * π * I * (m : ℂ) * u) * φ.1 τ ((τ : ℂ) / 2 + u)) 0) := by
  have hφ := (isWeakJacobiFormZero_iff m φ.1).mp (mem_weakJacobiSubmodule_iff.mp φ.2)
  have hτ : (τ : ℂ) ≠ 0 := UpperHalfPlane.ne_zero τ
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hden : UpperHalfPlane.denom ModularGroup.S τ = (τ : ℂ) := by
    rw [ModularGroup.denom_apply]; simp [ModularGroup.S]
  let H : ℂ → ℂ := fun u ↦ exp (2 * π * I * (m : ℂ) * u) * φ.1 τ ((τ : ℂ) / 2 + u)
  have hH_diff : Differentiable ℂ H :=
    (Complex.differentiable_exp.comp (differentiable_const _ |>.mul differentiable_id)).mul
      ((hφ.2.1 τ).comp (differentiable_const _ |>.add differentiable_id))
  have hH_even : ∀ u : ℂ, H (-u) = H u := fun u ↦ by
    dsimp only [H]; have hell := hφ.2.2.2.1 1 0 τ (-((τ : ℂ) / 2) + u)
    simp only [Int.cast_one, Int.cast_zero, one_mul, add_zero, one_pow] at hell
    rw [show -((τ : ℂ) / 2) + u + (τ : ℂ) = (τ : ℂ) / 2 + u by ring] at hell
    have hneg := (mem_weakJacobiSubmodule_iff.mp φ.2).even τ ((τ : ℂ) / 2 - u)
    rw [show -((τ : ℂ) / 2 - u) = -((τ : ℂ) / 2) + u by ring] at hneg
    rw [show (τ : ℂ) / 2 + -u = (τ : ℂ) / 2 - u by ring, ← hneg, hell,
      ← mul_assoc, ← Complex.exp_add]; congr 2; ring
  have hmod : (fun u : ℂ ↦ φ.1 (ModularGroup.S • τ) (((1 / 2 : ℝ) : ℂ) + (τ : ℂ)⁻¹ * u)) =
      fun u : ℂ ↦ exp (π * I * (m : ℂ) * (τ : ℂ) / 2) *
        (exp ((2 * π * I * (m : ℂ) / (τ : ℂ)) * u ^ 2) * H u) := funext fun u ↦ by
    have hS := hφ.2.2.1 ModularGroup.S τ ((τ : ℂ) / 2 + u)
    have h10 : ((ModularGroup.S : Matrix (Fin 2) (Fin 2) ℤ) 1 0) = 1 := rfl
    have h11 : ((ModularGroup.S : Matrix (Fin 2) (Fin 2) ℤ) 1 1) = 0 := rfl
    simp only [h10, h11, Int.cast_one, Int.cast_zero, one_mul, add_zero, mul_one] at hS
    rw [show ((τ : ℂ) / 2 + u) / (τ : ℂ) = ((1 / 2 : ℝ) : ℂ) + (τ : ℂ)⁻¹ * u by
      push_cast; field_simp [hτ]] at hS
    rw [hS]; dsimp only [H]; rw [← mul_assoc, ← mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
    congr 2; field_simp [hτ]; ring
  have hcomp : iteratedDeriv 2
      (fun u : ℂ ↦ φ.1 (ModularGroup.S • τ) (((1 / 2 : ℝ) : ℂ) + (τ : ℂ)⁻¹ * u)) 0 =
      ((τ : ℂ) ^ 2)⁻¹ * iteratedDeriv 2 (φ.1 (ModularGroup.S • τ)) ((1 / 2 : ℝ) : ℂ) := by
    have hg : ContDiff ℂ 2 (fun v : ℂ ↦ φ.1 (ModularGroup.S • τ) (((1 / 2 : ℝ) : ℂ) + v)) :=
      ((hφ.2.1 _).comp (differentiable_const _ |>.add differentiable_id)).contDiff
    have h1 := congrFun (iteratedDeriv_comp_const_mul hg (τ : ℂ)⁻¹) 0
    have h2 := congrFun
      (iteratedDeriv_comp_const_add 2 (φ.1 (ModularGroup.S • τ)) ((1 / 2 : ℝ) : ℂ)) 0
    simp only [mul_zero, add_zero] at h1 h2; rw [h1, h2, inv_pow]
  have hlhs := congrArg (iteratedDeriv 2 · 0) hmod
  rw [hcomp, iteratedDeriv_const_mul_field,
    iteratedDeriv_two_exp_mul_even (a := 2 * π * I * (m : ℂ) / (τ : ℂ)) hH_diff hH_even,
    show H 0 = φ.1 τ ((τ : ℂ) / 2) by simp [H]] at hlhs
  rw [ModularForm.SL_slash_apply, jacobiD2_def, hden, zpow_neg, zpow_ofNat, zpow_neg, zpow_ofNat]
  have h2 := congrArg (((2 * π * I) ^ 2)⁻¹ * ·) hlhs
  rw [show ((2 * π * I) ^ 2)⁻¹ * iteratedDeriv 2 (φ.1 (ModularGroup.S • τ)) ((1 / 2 : ℝ) : ℂ) *
        ((τ : ℂ) ^ 2)⁻¹ = ((2 * π * I) ^ 2)⁻¹ * (((τ : ℂ) ^ 2)⁻¹ *
          iteratedDeriv 2 (φ.1 (ModularGroup.S • τ)) ((1 / 2 : ℝ) : ℂ)) by ring, h2]
  dsimp only [H]; field_simp [hτ, hpi, Complex.I_ne_zero]

theorem hasSum_jacobiD2_half_line {m : ℕ} (hm : 1 ≤ m) (φ : weakJacobiSubmodule m) :
    ∀ᶠ τ : ℍ in atImInfty,
      HasSum (fun j : ℕ ↦
        (∑ n ∈ Finset.range (j + m + 1),
          ((((j : ℤ) - 2 * (n : ℤ)) ^ 2 : ℤ) : ℂ) *
            weakJacobiCoeffMap m φ n ((j : ℤ) - (m : ℤ) - 2 * (n : ℤ))) *
          𝕢 2 (τ : ℂ) ^ j)
        (𝕢 2 (τ : ℂ) ^ m * (2 * π * I) ^ (-2 : ℤ) *
          iteratedDeriv 2
            (fun u : ℂ ↦ exp (2 * π * I * (m : ℂ) * u) * φ.1 τ ((τ : ℂ) / 2 + u)) 0) := by
  obtain ⟨C, R, hC, hR, hcsum, hcbound⟩ := weakJacobi_coeff_bound φ
  let c := weakJacobiCoeffMap m φ
  let S : ℕ → Finset ℤ := fun n ↦ Finset.Icc (-((m + 2 * n : ℕ) : ℤ)) ((m + 2 * n : ℕ) : ℤ)
  rw [Filter.Eventually, UpperHalfPlane.atImInfty_mem]
  refine ⟨max 3 (1 + Real.log (2 * R * Real.exp (π / 4)) / π), fun τ hτY ↦ ?_⟩
  have hRexp_lt : R * Real.exp (π / 4) * Real.exp (-π * (τ : ℂ).im) < 1 := by
    have hlog : Real.log (2 * R * Real.exp (π / 4)) < π * (τ : ℂ).im := by
      have h1 : 1 + Real.log (2 * R * Real.exp (π / 4)) / π ≤ (τ : ℂ).im :=
        (le_max_right _ _).trans hτY
      have h2 := mul_lt_mul_of_pos_left
        (by linarith : Real.log (2 * R * Real.exp (π / 4)) / π < (τ : ℂ).im) Real.pi_pos
      rwa [mul_div_cancel₀ _ Real.pi_pos.ne'] at h2
    have hlt := Real.exp_lt_exp.mpr hlog; rw [Real.exp_log (by positivity)] at hlt
    have hpos : 0 < R * Real.exp (π / 4) := by positivity
    rw [show -π * (τ : ℂ).im = -(π * (τ : ℂ).im) by ring, Real.exp_neg, ← div_eq_mul_inv,
      div_lt_one (Real.exp_pos _)]; linarith
  have hq2_norm : ‖𝕢 2 (τ : ℂ)‖ = Real.exp (-π * (τ : ℂ).im) := by
    rw [Function.Periodic.qParam, Complex.norm_exp]; congr 1; simp [Complex.mul_re]; ring
  let term : ℕ → ℂ → ℂ := fun n u ↦ ∑ l ∈ S n,
    c n l * exp (2 * π * I * ((l + (m : ℤ) : ℤ) : ℂ) * u) *
      𝕢 2 (τ : ℂ) ^ ((2 : ℤ) * (n : ℤ) + l + (m : ℤ))
  let g : ℂ → ℂ := fun u ↦
    𝕢 2 (τ : ℂ) ^ m * (exp (2 * π * I * (m : ℂ) * u) * φ.1 τ ((τ : ℂ) / 2 + u))
  have hterm_eq : ∀ u : ℂ, HasSum (fun n : ℕ ↦ term n u) (g u) := fun u ↦ by
    dsimp only [g]; rw [← mul_assoc]
    refine ((isWeakJacobiExpansion_finset_sum hm φ τ ((τ : ℂ) / 2 + u)).mul_left
      (𝕢 2 (τ : ℂ) ^ m * exp (2 * π * I * (m : ℂ) * u))).congr_fun fun n ↦ ?_
    dsimp only [term, S, c]; rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hq2 : 𝕢 2 (τ : ℂ) ^ ((2 : ℤ) * (n : ℤ) + l + (m : ℤ)) =
        𝕢 2 (τ : ℂ) ^ m * 𝕢 1 (τ : ℂ) ^ n * exp (2 * π * I * (l : ℂ) * ((τ : ℂ) / 2)) := by
      simp only [Function.Periodic.qParam, Complex.ofReal_ofNat, Complex.ofReal_one, div_one,
        ← Complex.exp_int_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]; congr 1; push_cast; ring
    have heu : exp (2 * π * I * ((l + (m : ℤ) : ℤ) : ℂ) * u) = exp (2 * π * I * (m : ℂ) * u) *
        exp (2 * π * I * (l : ℂ) * u) := by rw [← Complex.exp_add]; congr 1; push_cast; ring
    have hes : exp (2 * π * I * (l : ℂ) * ((τ : ℂ) / 2 + u)) =
        exp (2 * π * I * (l : ℂ) * ((τ : ℂ) / 2)) * exp (2 * π * I * (l : ℂ) * u) := by
      rw [← Complex.exp_add]; congr 1; ring
    rw [hq2, heu, hes]; ring
  have hq_exp_of : ∀ {n : ℕ} {l : ℤ}, c n l ≠ 0 → |(l : ℝ)| ≤ ((n : ℝ) + 8 * (m : ℝ)) / 2 ∧
      ‖𝕢 2 (τ : ℂ) ^ ((2 : ℤ) * (n : ℤ) + l + (m : ℤ))‖ ≤
        Real.exp (4 * π * (m : ℝ) * (τ : ℂ).im) * Real.exp (-π * (τ : ℂ).im) ^ n := by
    intro n l hc0
    have hl_bd : 2 * |l| ≤ (n : ℤ) + 8 * (m : ℤ) := by
      by_contra hgt; push Not at hgt
      exact hc0 (weakJacobiCoeffMap_eq_zero_of_two_mul_abs_gt hm φ hgt)
    have hlR : |(l : ℝ)| ≤ ((n : ℝ) + 8 * (m : ℝ)) / 2 := by
      have : 2 * |(l : ℝ)| ≤ (n : ℝ) + 8 * (m : ℝ) := by exact_mod_cast hl_bd
      linarith
    refine ⟨hlR, ?_⟩
    rw [norm_zpow, hq2_norm, ← Real.rpow_intCast, ← Real.exp_mul,
      ← Real.exp_nat_mul, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hl_lo : -((n : ℝ) + 8 * (m : ℝ)) / 2 ≤ (l : ℝ) := by linarith [neg_abs_le (l : ℝ)]
    have hpiy : 0 ≤ π * (τ : ℂ).im := mul_nonneg Real.pi_pos.le τ.im_pos.le
    push_cast; nlinarith
  have hterm_bd : ∀ (n : ℕ) {u : ℂ}, u ∈ Metric.ball (0 : ℂ) (1 / 4) → ‖term n u‖ ≤
      C * Real.exp (5 * π * (m : ℝ) / 2 + 4 * π * (m : ℝ) * (τ : ℂ).im) *
        (R * Real.exp (π / 4) * Real.exp (-π * (τ : ℂ).im)) ^ n := by
    intro n u hu
    have hu_im : |u.im| ≤ 1 / 4 := (Complex.abs_im_le_norm u).trans
      (by simpa [Metric.mem_ball, dist_zero_right] using hu : ‖u‖ < 1 / 4).le
    set B : ℝ := Real.exp (5 * π * (m : ℝ) / 2 + 4 * π * (m : ℝ) * (τ : ℂ).im) *
      (Real.exp (π / 4) * Real.exp (-π * (τ : ℂ).im)) ^ n
    have hsum1 : ‖term n u‖ ≤ ∑ l ∈ S n, ‖c n l‖ * B := (norm_sum_le _ _).trans
      (Finset.sum_le_sum fun l _ ↦ by
        by_cases hc0 : c n l = 0
        · simp only [hc0, zero_mul, norm_zero]; positivity
        · obtain ⟨hlR, hq_exp⟩ := hq_exp_of hc0
          have hlm_abs : |(l : ℝ) + (m : ℝ)| ≤ (n : ℝ) / 2 + 5 * (m : ℝ) := by
            have := abs_add_le (l : ℝ) (m : ℝ)
            rw [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m)] at this; linarith
          have hu_exp : ‖exp (2 * π * I * ((l + (m : ℤ) : ℤ) : ℂ) * u)‖ ≤
              Real.exp (5 * π * (m : ℝ) / 2 + (n : ℝ) * (π / 4)) := by
            rw [Complex.norm_exp]; apply Real.exp_le_exp.mpr
            rw [show (2 * π * I * ((l + (m : ℤ) : ℤ) : ℂ) * u).re =
                -(2 * π * ((l : ℝ) + (m : ℝ)) * u.im) by simp [Complex.mul_re]]
            have h1 := neg_le_abs (2 * π * ((l : ℝ) + (m : ℝ)) * u.im)
            rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * π)] at h1
            have h2 := mul_le_mul hlm_abs hu_im (abs_nonneg _) (by positivity)
            nlinarith [Real.pi_pos]
          rw [norm_mul, norm_mul, mul_assoc]
          refine mul_le_mul_of_nonneg_left ((mul_le_mul hu_exp hq_exp (norm_nonneg _)
            (by positivity)).trans_eq ?_) (norm_nonneg _)
          dsimp only [B]; rw [mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add,
            ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring)
    have hsum2 : ‖term n u‖ ≤ (∑' l : ℤ, ‖c n l‖) * B := by
      refine hsum1.trans ?_; rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right
        (Summable.sum_le_tsum _ (fun _ _ ↦ norm_nonneg _) (hcsum n)) (by positivity)
    exact hsum2.trans ((mul_le_mul_of_nonneg_right (hcbound n) (by positivity)).trans_eq
      (by dsimp only [B]; rw [mul_pow, mul_pow]; ring))
  have hterm_diff : ∀ n : ℕ, Differentiable ℂ (term n) := fun n ↦
    Differentiable.fun_sum fun l _ ↦ ((differentiable_const _).mul
      (Complex.differentiable_exp.comp ((differentiable_const _).mul differentiable_id))).mul
        (differentiable_const _)
  have hG_diff : ∀ N : ℕ, DifferentiableOn ℂ (fun u ↦ ∑ n ∈ Finset.range N, term n u)
      (Metric.ball (0 : ℂ) (1 / 4)) := fun N ↦
    (Differentiable.fun_sum fun n _ ↦ hterm_diff n).differentiableOn
  have hderiv2 := ((tendstoUniformlyOn_tsum_nat
      ((summable_geometric_of_lt_one (by positivity) hRexp_lt).mul_left _)
      fun n u hu ↦ hterm_bd n hu).tendstoLocallyUniformlyOn.congr_right
      fun u _ ↦ (hterm_eq u).tsum_eq).deriv (Eventually.of_forall hG_diff) Metric.isOpen_ball
    |>.deriv (Eventually.of_forall fun N ↦ (hG_diff N).deriv Metric.isOpen_ball) Metric.isOpen_ball
  have htend0 : Tendsto (fun N ↦ (2 * π * I) ^ (-2 : ℤ) *
      iteratedDeriv 2 (fun w ↦ ∑ n ∈ Finset.range N, term n w) 0)
      atTop (𝓝 ((2 * π * I) ^ (-2 : ℤ) * iteratedDeriv 2 g 0)) := by
    have h0 := (hderiv2.tendsto_at (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 4))).const_mul
      ((2 * π * I) ^ (-2 : ℤ))
    simpa only [iteratedDeriv_succ, iteratedDeriv_zero, Function.comp_apply] using h0
  let F : ℕ × ℤ → ℂ := fun ⟨n, l⟩ ↦
    ((((l + (m : ℤ) : ℤ) ^ 2 : ℤ) : ℂ) * c n l) * 𝕢 2 (τ : ℂ) ^ ((2 : ℤ) * (n : ℤ) + l + (m : ℤ))
  have hpoly_le : ∀ n : ℕ, ((n : ℝ) + 5 * (m : ℝ)) ^ 2 ≤
      ((5 * (m : ℝ) + 1) ^ 2 * 16) * Real.exp (π / 4) ^ n := fun n ↦ by
    have hsq : ((n : ℝ) + 5 * (m : ℝ)) ^ 2 ≤ (5 * (m : ℝ) + 1) ^ 2 * ((n : ℝ) + 1) ^ 2 := by
      have : (n : ℝ) + 5 * (m : ℝ) ≤ (5 * (m : ℝ) + 1) * ((n : ℝ) + 1) := by nlinarith
      nlinarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) m]
    have hpi4 : (1 : ℝ) / 2 ≤ π / 4 := by linarith [Real.two_le_pi]
    have hnn : 0 ≤ (n : ℝ) * (π / 4) / 2 := by positivity
    have h2 := Real.add_one_le_exp ((n : ℝ) * (π / 4) / 2)
    have h3 : ((n : ℝ) + 1) ^ 2 ≤ 16 * (1 + (n : ℝ) * (π / 4) / 2) ^ 2 := by
      have : (n : ℝ) + 1 ≤ 4 * (1 + (n : ℝ) * (π / 4) / 2) := by
        nlinarith [Nat.cast_nonneg (α := ℝ) n]
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have h4 : (1 + (n : ℝ) * (π / 4) / 2) ^ 2 ≤ Real.exp (π / 4) ^ n := by
      have hsqe : (1 + (n : ℝ) * (π / 4) / 2) ^ 2 ≤ Real.exp ((n : ℝ) * (π / 4) / 2) ^ 2 := by
        nlinarith [Real.exp_pos ((n : ℝ) * (π / 4) / 2)]
      exact hsqe.trans_eq (by
        rw [sq, ← Real.exp_add, show (n : ℝ) * (π / 4) / 2 + (n : ℝ) * (π / 4) / 2 =
          (n : ℝ) * (π / 4) by ring, Real.exp_nat_mul])
    nlinarith
  have hF_bd : ∀ (n : ℕ) (l : ℤ), ‖F (n, l)‖ ≤ ‖c n l‖ * (Real.exp (4 * π * (m : ℝ) * (τ : ℂ).im) *
      ((n : ℝ) + 5 * (m : ℝ)) ^ 2 * Real.exp (-π * (τ : ℂ).im) ^ n) := fun n l ↦ by
    by_cases hc0 : c n l = 0
    · simp only [F, hc0, mul_zero, zero_mul, norm_zero]; positivity
    · obtain ⟨hlR, hq_exp⟩ := hq_exp_of hc0
      have hlm_sq : ‖((((l + (m : ℤ) : ℤ) ^ 2 : ℤ) : ℂ))‖ ≤ ((n : ℝ) + 5 * (m : ℝ)) ^ 2 := by
        rw [Complex.norm_intCast, Int.cast_pow, abs_pow]
        have h2 := abs_add_le (l : ℝ) (m : ℝ)
        rw [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m)] at h2
        have h2' : |(l : ℝ) + (m : ℝ)| ≤ (n : ℝ) + 5 * (m : ℝ) := by linarith
        push_cast; nlinarith [abs_nonneg ((l : ℝ) + (m : ℝ))]
      dsimp only [F]; rw [norm_mul, norm_mul]
      exact (mul_le_mul (mul_le_mul_of_nonneg_right hlm_sq (norm_nonneg _)) hq_exp
        (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have hrow_sum : ∀ n : ℕ, Summable fun l : ℤ ↦ ‖F (n, l)‖ := fun n ↦
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (hF_bd n) ((hcsum n).mul_right _)
  have hrow_bd : ∀ n : ℕ, ∑' l : ℤ, ‖F (n, l)‖ ≤
      (C * Real.exp (4 * π * (m : ℝ) * (τ : ℂ).im) * ((5 * (m : ℝ) + 1) ^ 2 * 16)) *
        (R * Real.exp (π / 4) * Real.exp (-π * (τ : ℂ).im)) ^ n := fun n ↦
    ((Summable.tsum_le_tsum (hF_bd n) (hrow_sum n) ((hcsum n).mul_right _)).trans_eq
      tsum_mul_right).trans ((mul_le_mul (hcbound n) (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hpoly_le n) (by positivity)) (by positivity))
        (by positivity) (by positivity)).trans_eq (by rw [mul_pow, mul_pow]; ring))
  have hF_summable : Summable F := by
    apply Summable.of_norm; rw [summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)]
    exact ⟨hrow_sum, Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) hrow_bd
        ((summable_geometric_of_lt_one (by positivity) hRexp_lt).mul_left _)⟩
  have hterm_d2 : ∀ n : ℕ, (2 * π * I) ^ (-2 : ℤ) * iteratedDeriv 2 (term n) 0 =
      ∑ l ∈ S n, F (n, l) := fun n ↦ by
    have h2piI : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hsd : iteratedDeriv 2 (term n) 0 = ∑ l ∈ S n, iteratedDeriv 2 (fun u : ℂ ↦
        c n l * exp (2 * π * I * ((l + (m : ℤ) : ℤ) : ℂ) * u) *
          𝕢 2 (τ : ℂ) ^ ((2 : ℤ) * (n : ℤ) + l + (m : ℤ))) 0 :=
      iteratedDeriv_fun_sum fun l _ ↦ (((differentiable_const _).mul
        (Complex.differentiable_exp.comp ((differentiable_const _).mul differentiable_id))).mul
          (differentiable_const _)).contDiff.contDiffAt
    rw [hsd, Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ ↦ ?_
    set a : ℂ := 2 * π * I * ((l + (m : ℤ) : ℤ) : ℂ)
    have h1 : ∀ u : ℂ, deriv (fun w ↦ exp (a * w)) u = a * exp (a * u) := fun u ↦ by
      have hd := (((hasDerivAt_id u).const_mul a).cexp).deriv
      change deriv (fun w ↦ exp (a * w)) u = exp (a * u) * (a * 1) at hd; rw [hd]; ring
    have hexp2 : iteratedDeriv 2 (fun u : ℂ ↦ exp (a * u)) 0 = a ^ 2 := by
      rw [iteratedDeriv_succ, iteratedDeriv_one, show deriv _ = _ from funext h1,
        deriv_const_mul_field, h1 0]; simp [sq]
    rw [show (fun u : ℂ ↦ c n l * exp (a * u) * 𝕢 2 (τ : ℂ) ^ ((2 : ℤ) * (n : ℤ) + l + (m : ℤ))) =
        fun u ↦ (c n l * 𝕢 2 (τ : ℂ) ^ ((2 : ℤ) * (n : ℤ) + l + (m : ℤ))) * exp (a * u) from
          funext fun _ ↦ by ring, iteratedDeriv_const_mul_field, hexp2, zpow_neg, zpow_ofNat]
    dsimp only [F, a]; push_cast; field_simp [h2piI]
  have hF_tsum : ∑' p : ℕ × ℤ, F p = 𝕢 2 (τ : ℂ) ^ m * (2 * π * I) ^ (-2 : ℤ) *
      iteratedDeriv 2 (fun u : ℂ ↦ exp (2 * π * I * (m : ℂ) * u) * φ.1 τ ((τ : ℂ) / 2 + u)) 0 := by
    have hfin : ∀ N : ℕ, (2 * π * I) ^ (-2 : ℤ) *
        iteratedDeriv 2 (fun w ↦ ∑ n ∈ Finset.range N, term n w) 0 =
        ∑ n ∈ Finset.range N, ∑ l ∈ S n, F (n, l) := fun N ↦ by
      have hsd : iteratedDeriv 2 (fun w ↦ ∑ n ∈ Finset.range N, term n w) 0 =
          ∑ n ∈ Finset.range N, iteratedDeriv 2 (term n) 0 :=
        iteratedDeriv_fun_sum fun n _ ↦ (hterm_diff n).contDiff.contDiffAt
      rw [hsd, Finset.mul_sum]; exact Finset.sum_congr rfl fun n _ ↦ hterm_d2 n
    simp_rw [hfin] at htend0
    have hsum_row : HasSum (fun n : ℕ ↦ ∑ l ∈ S n, F (n, l))
        ((2 * π * I) ^ (-2 : ℤ) * iteratedDeriv 2 g 0) :=
      (hasSum_iff_tendsto_nat_of_summable_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        (fun n ↦ ((norm_sum_le _ _).trans
          (Summable.sum_le_tsum _ (fun _ _ ↦ norm_nonneg _) (hrow_sum n))).trans (hrow_bd n))
        ((summable_geometric_of_lt_one (by positivity) hRexp_lt).mul_left _))).mpr htend0
    rw [hF_summable.tsum_prod' (fun b ↦ (hrow_sum b).of_norm),
      show (∑' n : ℕ, ∑' l : ℤ, F (n, l)) = ∑' n : ℕ, ∑ l ∈ S n, F (n, l) from
        tsum_congr fun n ↦ tsum_eq_sum fun l hl ↦ by
          simp [F, c, weakJacobiCoeffMap_eq_zero_of_natAbs_gt hm φ (n := n) (l := l)
            (by simp only [S, Finset.mem_Icc] at hl; omega)], hsum_row.tsum_eq]
    dsimp only [g]; rw [iteratedDeriv_const_mul_field]; ring
  let e : ℕ × ℤ ≃ ℕ × ℤ := ⟨fun p ↦ (p.1, (2 : ℤ) * (p.1 : ℤ) + p.2 + (m : ℤ)),
    fun q ↦ (q.1, q.2 - (m : ℤ) - (2 : ℤ) * (q.1 : ℤ)),
    fun ⟨_, _⟩ ↦ Prod.ext rfl (by ring), fun ⟨_, _⟩ ↦ Prod.ext rfl (by ring)⟩
  have hsw : Summable (fun q : ℤ × ℕ ↦ (F ∘ e.symm) (q.2, q.1)) :=
    (Equiv.prodComm ℤ ℕ).summable_iff.mpr ((e.symm.summable_iff).mpr hF_summable)
  have hG_swap : HasSum (fun k : ℤ ↦ ∑' n : ℕ, (F ∘ e.symm) (n, k)) (∑' p : ℕ × ℤ, F p) := by
    rw [← ((Equiv.prodComm ℤ ℕ).tsum_eq (F ∘ e.symm)).trans (e.symm.tsum_eq F)]
    exact hsw.hasSum.prod_fiberwise fun k ↦ (hsw.prod_factor k).hasSum
  have hG_nat : HasSum (fun j : ℕ ↦ ∑' n : ℕ, (F ∘ e.symm) (n, (j : ℤ))) (∑' p : ℕ × ℤ, F p) := by
    refine (Function.Injective.hasSum_iff Nat.cast_injective ?_).mpr hG_swap
    intro k hk; rw [tsum_congr fun n ↦ ?_, tsum_zero]
    have hklt : k < 0 := by
      by_contra hge; push Not at hge; exact hk ⟨k.toNat, Int.toNat_of_nonneg hge⟩
    dsimp only [Function.comp_apply, F, c, e, Equiv.coe_fn_symm_mk]
    simp [weakJacobiCoeffMap_eq_zero_of_natAbs_gt hm φ (n := n)
      (l := k - (m : ℤ) - (2 : ℤ) * (n : ℤ)) (by omega)]
  rw [hF_tsum] at hG_nat; refine hG_nat.congr_fun fun j ↦ ?_
  rw [tsum_eq_sum (s := Finset.range (j + m + 1))]
  · rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun n _ ↦ ?_
    dsimp only [Function.comp_apply, F, c, e, Equiv.coe_fn_symm_mk]
    rw [show (j : ℤ) - (m : ℤ) - (2 : ℤ) * (n : ℤ) + (m : ℤ) = (j : ℤ) - 2 * (n : ℤ) by ring,
      show (2 : ℤ) * (n : ℤ) + ((j : ℤ) - (m : ℤ) - (2 : ℤ) * (n : ℤ)) + (m : ℤ) = (j : ℤ) by ring,
      zpow_natCast]
  · intro n hn; rw [Finset.mem_range, not_lt] at hn
    dsimp only [Function.comp_apply, F, c, e, Equiv.coe_fn_symm_mk]
    have hz := weakJacobiCoeffMap_eq_zero_of_line_gt hm (N := 2) (by decide) φ (j := j) (n := n)
      (by omega)
    simp only [Nat.cast_ofNat] at hz; simp [hz]
end TorsionSpecialization
end TauCeti
