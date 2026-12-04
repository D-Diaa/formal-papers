/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.Polynomial.Disintegrated

import PaperLib.Dynamics.Polynomial.BottcherSeries
import PaperLib.Dynamics.Polynomial.CommutingRigidity

/-!
# Ritt–Eremenko–Nguyen Commuting-Polynomial Iterate Decomposition

This module proves the canonical Ritt–Eremenko–Nguyen commuting-polynomial iterate decomposition
theorem (`PaperLib.Polynomial.exists_commuting_iterate_decomposition`) over algebraically closed
fields of characteristic zero under standard Lean axioms, derives its consequences (minimal
common-iterate realization, degree-power laws for commuting polynomials, Ritt's commuting
polynomials theorem `PaperLib.Polynomial.hasCommonIterate_of_comm`, and preservation of
disintegratedness under positive iterates and minimal common-iterate representatives), and proves
the standard Lean axioms twist sharpness counterexample
`PaperLib.Polynomial.exists_disintegrated_comm_polyIterate_not_polyIterate_two` constructing
$Q(X) = X^7 + X^3$ and $f(X) = i Q^{[2]}(X)$ where $f^{[4]} = Q^{[8]}$ and $Q$ commutes with
$f^{[4]}$, yet $f$ is not a $k$-th iterate $g^{[k]}$ for any $g \in K[X]$ and $k \ge 2$.

## Main declarations
- `PaperLib.Polynomial.exists_commuting_iterate_decomposition`: Ritt–Eremenko–Nguyen theorem
  decomposing every non-constant $Q \in K[X]$ commuting with a positive iterate of a disintegrated
  polynomial $f$ as $\tilde{f}^{[m]} \circ (a X + b)$ for a disintegrated common-iterate
  representative $\tilde{f}$ of $f$.
- `PaperLib.Polynomial.exists_isMinimalCommonIterate_commuting_decomposition`,
  `PaperLib.Polynomial.exists_natDegree_eq_minCommonIterateDeg_pow`,
  `PaperLib.Polynomial.exists_pos_pow_minCommonIterateDeg_eq_natDegree`,
  `PaperLib.Polynomial.hasCommonIterate_of_comm`,
  `PaperLib.Polynomial.IsDisintegrated.polyIterate`,
  `PaperLib.Polynomial.IsMinimalCommonIterate.isDisintegrated`: minimal common-iterate realization,
  degree-power laws, Ritt's commuting polynomials theorem, and iterate preservation of
  disintegratedness.
- `PaperLib.Polynomial.minCommonIterateDeg_X_sq_add_one`,
  `PaperLib.Polynomial.comm_neg_X_cube_add_X_polyIterate_two`,
  `PaperLib.Polynomial.exists_disintegrated_comm_polyIterate_not_polyIterate_two`: base-case and
  twist sharpness theorems showing that $\tilde{f}$ in
  `PaperLib.Polynomial.exists_commuting_iterate_decomposition` must range over common-iterate
  representatives (`PaperLib.Polynomial.HasCommonIterate`) rather than iterate-roots
  ($g^{[k]} = f$).
-/

public section

namespace PaperLib.Polynomial

open _root_.Polynomial

section DecompositionProofHelpers

variable {K : Type*}

private lemma natDegree_linear_of_ne_zero [Field K] {a : K} (ha : a ≠ 0) (b : K) :
    (C a * X + C b).natDegree = 1 := by
  rw [natDegree_add_C, natDegree_C_mul_X _ ha]

private lemma linear_comp_linear_aux {R : Type*} [CommRing R] (a b c d : R) :
    (C a * X + C b).comp (C c * X + C d) = C (a * c) * X + C (a * d + b) := by
  simp only [add_comp, mul_comp, C_comp, X_comp, map_mul, map_add]
  ring

private lemma isLinearlyConjugate_C_mul_X_pow [Field K] [IsAlgClosed K] {d : ℕ} (hd : 2 ≤ d)
    {c : K} (hc : c ≠ 0) : (C c * X ^ d).IsLinearlyConjugate (X ^ d) := by
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq c (by omega : 0 < d - 1)
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [zero_pow (by omega)] at ha
    exact hc ha.symm
  rw [isLinearlyConjugate_iff_exists]
  refine ⟨a, 0, ha0.isUnit, ?_⟩
  rw [map_zero, add_zero, mul_comp, C_comp, X_comp, pow_comp, X_comp, mul_pow, ← C_pow,
    ← mul_assoc, ← C_mul]
  congr 2
  rw [← ha, ← pow_succ', show d - 1 + 1 = d by omega]

private lemma comp_gap_step [Field K] [CharZero K] {f p : K[X]} {s : ℕ}
    (hf : 2 ≤ f.natDegree) (hp : 2 ≤ p.natDegree) (hs2 : 2 ≤ s) (hsd : s ≤ f.natDegree)
    (hf_gap : f.coeff (f.natDegree - s) ≠ 0)
    (hf_zero : ∀ k, f.natDegree - s < k → k < f.natDegree → f.coeff k = 0)
    (hp_sub : p.coeff (p.natDegree - 1) = 0) :
    (p.comp f).coeff (p.natDegree * f.natDegree - s) ≠ 0 ∧
      ∀ k, p.natDegree * f.natDegree - s < k → k < p.natDegree * f.natDegree →
        (p.comp f).coeff k = 0 := by
  set d := f.natDegree
  set D := p.natDegree
  have hp0 : p ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by omega)
  have hf0 : f ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by omega)
  let M : K[X] := C f.leadingCoeff * X ^ d
  let R : K[X] := f.eraseLead
  have hR0 : R ≠ 0 := fun h0 ↦ hf_gap (by
    have hcoeff := congr_arg (fun q : K[X] ↦ q.coeff (d - s)) h0
    rwa [eraseLead_coeff_of_ne (d - s) (by omega), coeff_zero] at hcoeff)
  have hR_deg : R.natDegree = d - s := le_antisymm
    (natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ by
      by_cases hkd : k < d
      · rw [eraseLead_coeff_of_ne k (by omega)]
        exact hf_zero k hk hkd
      · exact coeff_eq_zero_of_natDegree_lt
          (lt_of_lt_of_le ((eraseLead_natDegree_lt_or_eraseLead_eq_zero f).resolve_right hR0)
            (by omega)))
    (le_natDegree_of_ne_zero (by rwa [eraseLead_coeff_of_ne (d - s) (by omega)]))
  have hM_deg : M.natDegree = d :=
    natDegree_C_mul_X_pow d f.leadingCoeff (leadingCoeff_ne_zero.mpr hf0)
  have hM0 : M ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by omega)
  have hcomp_split : p.comp f = p.eraseLead.comp f + C p.leadingCoeff * f ^ D := by
    have hp_split : p = p.eraseLead + C p.leadingCoeff * X ^ D :=
      (eraseLead_add_C_mul_X_pow p).symm
    conv_lhs => arg 1; rw [hp_split]
    rw [add_comp, mul_comp, C_comp, pow_comp, X_comp]
  have hpe_zero : ∀ k, D * d - s ≤ k → (p.eraseLead.comp f).coeff k = 0 := fun k hk ↦ by
    by_cases hpe0 : p.eraseLead = 0
    · rw [hpe0, zero_comp, coeff_zero]
    · have hpe_lt := (eraseLead_natDegree_lt_or_eraseLead_eq_zero p).resolve_right hpe0
      have hpe_ne : p.eraseLead.natDegree ≠ D - 1 := fun heq ↦ by
        have hlc := leadingCoeff_ne_zero.mpr hpe0
        rw [leadingCoeff, heq, eraseLead_coeff_of_ne (D - 1) (by omega)] at hlc
        exact hlc hp_sub
      have hdeg_lt : (p.eraseLead.comp f).natDegree < k := by
        rw [natDegree_comp]
        change p.eraseLead.natDegree * d < k
        have h1 : p.eraseLead.natDegree * d ≤ (D - 2) * d := Nat.mul_le_mul_right d (by omega)
        have h2 : (D - 2) * d + 2 * d = D * d := by rw [← add_mul, Nat.sub_add_cancel hp]
        omega
      exact coeff_eq_zero_of_natDegree_lt hdeg_lt
  have hpow_coeff : ∀ k, D * d - s ≤ k → k < D * d →
      (f ^ D).coeff k = (R * M ^ (D - 1) * (D : K[X])).coeff k := fun k hk1 hk2 ↦ by
    rw [← eraseLead_add_C_mul_X_pow f, add_pow, finsetSum_coeff, Finset.sum_eq_single 1]
    · simp only [pow_one, Nat.choose_one_right]
      rfl
    · intro i hi hne
      rcases eq_or_ne i 0 with rfl | hi0
      · simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
          mul_pow, ← C_pow, ← pow_mul]
        rw [coeff_C_mul_X_pow]
        have hmul : f.natDegree * D = D * d := mul_comm d D
        exact ite_eq_right_iff.mpr fun h ↦ by omega
      · have hi2 : 2 ≤ i := by omega
        have hiD : i ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hterm_lt : (R ^ i * M ^ (D - i) * (D.choose i : K[X])).natDegree < k := by
          have h1 := natDegree_mul_le (p := R ^ i * M ^ (D - i)) (q := (D.choose i : K[X]))
          have h2 := natDegree_mul_le (p := R ^ i) (q := M ^ (D - i))
          rw [natDegree_natCast, add_zero] at h1
          rw [natDegree_pow, hR_deg, natDegree_pow, hM_deg] at h2
          have h6 : i * (d - s) + (D - i) * d + i * s = D * d := by
            calc i * (d - s) + (D - i) * d + i * s = i * (d - s + s) + (D - i) * d := by ring
              _ = (i + (D - i)) * d := by rw [Nat.sub_add_cancel hsd]; ring
              _ = D * d := by rw [Nat.add_sub_of_le hiD]
          have hs_lt : s < i * s := by nlinarith
          omega
        exact coeff_eq_zero_of_natDegree_lt hterm_lt
    · intro hnot
      exact False.elim (hnot (Finset.mem_range.mpr (by omega)))
  have h1_deg : (R * M ^ (D - 1) * (D : K[X])).natDegree = D * d - s := by
    rw [show (D : K[X]) = C (D : K) from (C_eq_natCast D).symm, mul_comm _ (C (D : K)),
      natDegree_C_mul (Nat.cast_ne_zero.mpr (by omega)), natDegree_mul hR0 (pow_ne_zero _ hM0),
      natDegree_pow, hR_deg, hM_deg]
    have hcalc : d - s + (D - 1) * d + s = D * d := by
      calc d - s + (D - 1) * d + s = (d - s + s) + (D - 1) * d := by ring
        _ = (1 + (D - 1)) * d := by rw [Nat.sub_add_cancel hsd]; ring
        _ = D * d := by rw [Nat.add_sub_of_le (by omega)]
    omega
  refine ⟨?_, fun k hk1 hk2 ↦ by
    rw [hcomp_split, coeff_add, hpe_zero _ (le_of_lt hk1), zero_add, coeff_C_mul,
      hpow_coeff k (le_of_lt hk1) hk2,
      coeff_eq_zero_of_natDegree_lt (h1_deg.symm ▸ hk1), mul_zero]⟩
  have hR_lead : R.leadingCoeff = f.coeff (d - s) := by
    rw [leadingCoeff, hR_deg, eraseLead_coeff_of_ne (d - s) (by omega)]
  have hlt_Dd : D * d - s < D * d := by
    have hpos : 1 ≤ D * d := Nat.mul_pos (by omega) (by omega)
    omega
  rw [hcomp_split, coeff_add, hpe_zero _ le_rfl, zero_add, coeff_C_mul,
    hpow_coeff _ le_rfl hlt_Dd, ← h1_deg, coeff_natDegree,
    show (D : K[X]) = C (D : K) from (C_eq_natCast D).symm, mul_comm _ (C (D : K)),
    leadingCoeff_mul, leadingCoeff_C, leadingCoeff_mul, leadingCoeff_pow, hR_lead,
    leadingCoeff_C_mul_X_pow]
  exact mul_ne_zero (leadingCoeff_ne_zero.mpr hp0) (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega))
    (mul_ne_zero hf_gap (pow_ne_zero _ (leadingCoeff_ne_zero.mpr hf0))))

private lemma polyIterate_gap [Field K] [CharZero K] {f : K[X]} {s : ℕ}
    (hf : 2 ≤ f.natDegree) (hs2 : 2 ≤ s) (hsd : s ≤ f.natDegree)
    (hf_gap : f.coeff (f.natDegree - s) ≠ 0)
    (hf_zero : ∀ k, f.natDegree - s < k → k < f.natDegree → f.coeff k = 0) :
    ∀ N : ℕ, 0 < N →
      (f.polyIterate N).coeff (f.natDegree ^ N - s) ≠ 0 ∧
        ∀ k, f.natDegree ^ N - s < k → k < f.natDegree ^ N → (f.polyIterate N).coeff k = 0 := by
  intro N hN
  induction N with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => simpa using ⟨hf_gap, hf_zero⟩
    | succ m =>
      have ⟨_, ih_zero⟩ := ih (Nat.succ_pos m)
      have hpow_ge : f.natDegree ≤ f.natDegree ^ (m + 1) :=
        Nat.le_self_pow (Nat.succ_ne_zero m) _
      have hp2 : 2 ≤ (f.polyIterate (m + 1)).natDegree := by
        rw [natDegree_polyIterate]
        omega
      have hp_sub : (f.polyIterate (m + 1)).coeff ((f.polyIterate (m + 1)).natDegree - 1) = 0 := by
        rw [natDegree_polyIterate]
        exact ih_zero _ (by omega) (by omega)
      have hstep := comp_gap_step hf hp2 hs2 hsd hf_gap hf_zero hp_sub
      rwa [← polyIterate_succ_right, natDegree_polyIterate, ← pow_succ] at hstep

private lemma linear_comm_gap_eq [Field K] [CharZero K] {p : K[X]} {s : ℕ}
    (hp : 2 ≤ p.natDegree) (hs2 : 2 ≤ s) (hsD : s ≤ p.natDegree)
    (hp_gap : p.coeff (p.natDegree - s) ≠ 0)
    (hp_zero : ∀ k, p.natDegree - s < k → k < p.natDegree → p.coeff k = 0)
    {a b : K} (ha : a ≠ 0) (hcomm : p.comp (C a * X + C b) = (C a * X + C b).comp p) :
    b = 0 ∧ a ^ s = 1 := by
  set D := p.natDegree
  have hp0 : p ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by omega)
  have hp_sub : p.coeff (D - 1) = 0 := hp_zero (D - 1) (by omega) (by omega)
  have hrhs : (C a * X + C b).comp p = C a * p + C b := by
    simp only [add_comp, mul_comp, C_comp, X_comp]
  have hb0 : b = 0 := by
    have hc := congr_arg (fun q : K[X] ↦ q.coeff (D - 1)) (hcomm.trans hrhs)
    rw [coeff_comp_linear_sub_one p b ha hp, hp_sub, zero_mul, add_zero, coeff_add, coeff_C_mul,
      hp_sub, mul_zero, coeff_C_of_ne_zero (by omega), add_zero] at hc
    exact (mul_eq_zero.mp hc).resolve_left
      (mul_ne_zero (mul_ne_zero (leadingCoeff_ne_zero.mpr hp0) (Nat.cast_ne_zero.mpr (by omega)))
        (pow_ne_zero _ ha))
  refine ⟨hb0, ?_⟩
  rw [hb0, map_zero, add_zero] at hcomm
  rw [hb0, map_zero, add_zero, add_zero] at hrhs
  have hcoeff_k : ∀ k : ℕ, p.coeff k * a ^ k = a * p.coeff k := fun k ↦ by
    have hc := congr_arg (fun q : K[X] ↦ q.coeff k) (hcomm.trans hrhs)
    rwa [comp_C_mul_X_coeff, coeff_C_mul] at hc
  have haD : a ^ D = a := by
    have h := hcoeff_k D
    rw [coeff_natDegree] at h
    exact mul_left_cancel₀ (leadingCoeff_ne_zero.mpr hp0) (by linear_combination h)
  have haDs : a ^ (D - s) = a :=
    mul_left_cancel₀ hp_gap (by linear_combination hcoeff_k (D - s))
  exact mul_left_cancel₀ (pow_ne_zero _ ha) (by
    rw [← pow_add, Nat.sub_add_cancel hsD, haD, haDs, mul_one])

private lemma comp_left_cancel [Field K] {p₁ p₂ q : K[X]} (hq : 1 ≤ q.natDegree)
    (heq : p₁.comp q = p₂.comp q) : p₁ = p₂ := by
  by_contra hne
  have hsub : (p₁ - p₂).comp q = 0 := by rw [sub_comp, heq, sub_self]
  by_cases hdeg : (p₁ - p₂).natDegree = 0
  · have hC := eq_C_of_natDegree_eq_zero hdeg
    rw [hC, C_comp] at hsub
    exact sub_ne_zero.mpr hne (hC.trans hsub)
  · have hpos := congr_arg natDegree hsub
    rw [natDegree_comp, natDegree_zero] at hpos
    exact Nat.mul_ne_zero hdeg (by omega) hpos

private lemma exists_monic_centered_conj [Field K] [CharZero K] [IsAlgClosed K] {f : K[X]}
    (hf : IsDisintegrated f) :
    ∃ (f₀ : K[X]) (α β : K), α ≠ 0 ∧ f₀.Monic ∧ f₀.coeff (f₀.natDegree - 1) = 0 ∧
      IsDisintegrated f₀ ∧ (C α * X + C β).comp f = f₀.comp (C α * X + C β) := by
  set d := f.natDegree
  have hd : 2 ≤ d := hf.two_le_natDegree
  let c : K := -f.coeff (d - 1) / (f.leadingCoeff * (d : K))
  let τ : K[X] := C 1 * X + C c
  let τInv : K[X] := C 1 * X + C (-c)
  have hτ_inv : τ.comp τInv = X := by dsimp [τ, τInv]; rw [linear_comp_linear_aux]; simp
  let f₁ : K[X] := τInv.comp (f.comp τ)
  have hconj₁ : f.IsLinearConjugacy f₁ 1 (-c) :=
    ⟨isUnit_one, by
      change τInv.comp f = (τInv.comp (f.comp τ)).comp τInv
      rw [comp_assoc, comp_assoc f, hτ_inv, comp_X]⟩
  have hf₁_deg : f₁.natDegree = d := hconj₁.natDegree_eq.symm
  have hf₁_dis : IsDisintegrated f₁ := hf.of_isLinearlyConjugate ⟨1, -c, hconj₁⟩
  have hf₁_sub : f₁.coeff (d - 1) = 0 := by
    have hτInv_comp : f₁ = f.comp τ + C (-c) := by
      simp only [f₁, τInv, add_comp, C_comp, X_comp, map_one, one_mul]
    rw [hτInv_comp, coeff_add, coeff_C_of_ne_zero (by omega), add_zero,
      coeff_comp_linear_sub_one f c one_ne_zero hd]
    change f.leadingCoeff * (d : K) * 1 ^ (d - 1) * c + f.coeff (d - 1) * 1 ^ (d - 1) = 0
    have hflc : f.leadingCoeff ≠ 0 :=
      leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt (n := 0) (by omega))
    have hd0 : (d : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp only [c]; field_simp [hflc, hd0]; ring
  obtain ⟨f₀, u, hconj_u, hf₀_mon⟩ := exists_isLinearConjugacy_monic (hf₁_deg ▸ hd)
  have hu0 : u ≠ 0 := hconj_u.1.ne_zero
  have hf₀_deg : f₀.natDegree = d := hconj_u.natDegree_eq.symm.trans hf₁_deg
  have hu_eq : C u * f₁ = f₀.comp (C u * X) := by
    simpa [add_comp, mul_comp, C_comp, X_comp] using hconj_u.2
  have hf₀_sub : f₀.coeff (f₀.natDegree - 1) = 0 := by
    rw [hf₀_deg]
    have hc := congr_arg (fun q : K[X] ↦ q.coeff (d - 1)) hu_eq
    rw [coeff_C_mul, hf₁_sub, mul_zero, comp_C_mul_X_coeff] at hc
    exact (mul_eq_zero.mp hc.symm).resolve_right (pow_ne_zero _ hu0)
  have hlin_comp : (C u * X + C 0).comp τInv = C u * X + C (-(u * c)) := by
    dsimp [τInv]; rw [linear_comp_linear_aux, mul_one, mul_neg, add_zero]
  have htot : (C u * X + C (-(u * c))).comp f = f₀.comp (C u * X + C (-(u * c))) := by
    rw [← hlin_comp, comp_assoc, hconj₁.2, ← comp_assoc, hconj_u.2, comp_assoc]
  have hf₀_dis : IsDisintegrated f₀ :=
    hf.of_isLinearlyConjugate ⟨u, -(u * c), hu0.isUnit, htot⟩
  exact ⟨f₀, u, -(u * c), hu0, hf₀_mon, hf₀_sub, hf₀_dis, htot⟩

private lemma left_div_in_monic_centralizer [Field K] [CharZero K] {f₀ A B : K[X]}
    (hd : 2 ≤ f₀.natDegree) (hm : f₀.Monic) {q : ℕ} (hq : 1 ≤ q) (hB : 1 ≤ B.natDegree)
    (hdeg : A.natDegree = q * B.natDegree) {N_A N_B : ℕ} (hNA : 1 ≤ N_A) (hNB : 1 ≤ N_B)
    (hcA : (f₀.polyIterate N_A).comp A = A.comp (f₀.polyIterate N_A))
    (hcB : (f₀.polyIterate N_B).comp B = B.comp (f₀.polyIterate N_B)) :
    ∃ R : K[X], R.natDegree = q ∧ A = R.comp B ∧
      ∃ M : ℕ, 1 ≤ M ∧ (f₀.polyIterate M).comp R = R.comp (f₀.polyIterate M) := by
  let M : ℕ := N_A * N_B
  have hM : 1 ≤ M := Nat.mul_pos hNA hNB
  have hcAM : (f₀.polyIterate M).comp A = A.comp (f₀.polyIterate M) := by
    dsimp [M]; rw [polyIterate_mul]; exact polyIterate_comp_comm hcA N_B
  have hcBM : (f₀.polyIterate M).comp B = B.comp (f₀.polyIterate M) := by
    dsimp [M]; rw [mul_comm, polyIterate_mul]; exact polyIterate_comp_comm hcB N_A
  have hA1 : 1 ≤ A.natDegree := hdeg ▸ Nat.mul_pos hq hB
  obtain ⟨hζA_pow, hA_ev⟩ := Bottcher.evalAtInf_eq_substPow_of_comm hd hm hA1 hM hcAM
  obtain ⟨hζB_pow, hB_ev⟩ := Bottcher.evalAtInf_eq_substPow_of_comm hd hm hB hM hcBM
  have hζA0 : A.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt (n := 0) hA1)
  have hζB0 : B.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt (n := 0) hB)
  have hψ := Bottcher.isLocalConj_monicConj hd hm
  obtain ⟨R, hR_deg, hAB_eq, hR_ev⟩ := Bottcher.exists_comp_of_dvd_natDegree hψ.degAtInf_eq_one
    (Bottcher.coeffAtInf_monicConj_one hd) hq hB hζA0 hζB0 (hdeg ▸ hA_ev) hB_ev
  have hζR_pow : (A.leadingCoeff * (B.leadingCoeff ^ q)⁻¹) ^ (f₀.natDegree ^ M - 1) = 1 := by
    rw [mul_pow, hζA_pow, one_mul, inv_pow, ← pow_mul, mul_comm q, pow_mul B.leadingCoeff,
      hζB_pow, one_pow, inv_one]
  exact ⟨R, hR_deg, hAB_eq, M, hM,
    Bottcher.comm_polyIterate_of_evalAtInf_eq_substPow hd hm hq hM hζR_pow hR_ev⟩

private lemma isDisintegrated_polyIterate_monic_centered [Field K] [CharZero K] [IsAlgClosed K]
    {f₀ : K[X]} (hf₀ : IsDisintegrated f₀) (hm : f₀.Monic)
    (hcent : f₀.coeff (f₀.natDegree - 1) = 0) {n : ℕ} (hn : 1 ≤ n) :
    IsDisintegrated (f₀.polyIterate n) := by
  have hd : 2 ≤ f₀.natDegree := hf₀.two_le_natDegree
  have hn_deg2 : 2 ≤ (f₀.polyIterate n).natDegree := by
    rw [natDegree_polyIterate]; exact le_trans hd (Nat.le_self_pow (by omega) _)
  have hc1 : (f₀.polyIterate 1).comp (f₀.polyIterate n) =
      (f₀.polyIterate n).comp (f₀.polyIterate 1) := by
    rw [polyIterate_one, comp_polyIterate_comm]
  obtain ⟨_, hev⟩ := Bottcher.evalAtInf_eq_substPow_of_comm hd hm (by omega) le_rfl hc1
  have hlc0 : (f₀.polyIterate n).leadingCoeff ≠ 0 :=
    leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt (n := 0) (by omega))
  exact Bottcher.isDisintegrated_of_evalAtInf_eq_substPow hf₀ hm hcent hn_deg2 hlc0 hev

private lemma hasCommonIterate_of_comm_polyIterate_monic_centered [Field K] [CharZero K]
    [IsAlgClosed K] {f₀ Q : K[X]} (hf₀ : IsDisintegrated f₀) (hm : f₀.Monic)
    (hcent : f₀.coeff (f₀.natDegree - 1) = 0) (hQ : 2 ≤ Q.natDegree) {N : ℕ} (hN : 1 ≤ N)
    (hcomm : (f₀.polyIterate N).comp Q = Q.comp (f₀.polyIterate N)) :
    HasCommonIterate Q f₀ := by
  set d := f₀.natDegree
  have hd : 2 ≤ d := hf₀.two_le_natDegree
  have hfe0 : f₀.eraseLead ≠ 0 := fun h0 ↦ by
    have hmon : f₀ = C f₀.leadingCoeff * X ^ d := by
      have hs := (eraseLead_add_C_mul_X_pow f₀).symm; rwa [h0, zero_add] at hs
    have hlc : f₀.leadingCoeff ≠ 0 :=
      leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt (n := 0) (by omega))
    have hconj_mon : f₀.IsLinearlyConjugate (X ^ d) := by
      have hc := isLinearlyConjugate_C_mul_X_pow hd hlc
      rwa [← hmon] at hc
    exact (isDisintegrated_iff.mp hf₀).2.1 hconj_mon
  set j := f₀.eraseLead.natDegree
  have hj_lt : j < d := (eraseLead_natDegree_lt_or_eraseLead_eq_zero f₀).resolve_right hfe0
  have hj_coeff : f₀.coeff j ≠ 0 := by
    have hlc := leadingCoeff_ne_zero.mpr hfe0
    rwa [leadingCoeff, eraseLead_coeff_of_ne j (by omega)] at hlc
  have hj_ne : j ≠ d - 1 := fun heq ↦ hj_coeff (heq ▸ hcent)
  set s := d - j
  have hs2 : 2 ≤ s := by omega
  have hsd : s ≤ d := by omega
  have hf_gap : f₀.coeff (d - s) ≠ 0 := (show d - s = j by omega) ▸ hj_coeff
  have hf_zero : ∀ k, d - s < k → k < d → f₀.coeff k = 0 := fun k hk1 hk2 ↦ by
    rw [← eraseLead_coeff_of_ne k (by omega)]
    exact coeff_eq_zero_of_natDegree_lt (by omega)
  have hFN_dis : IsDisintegrated (f₀.polyIterate N) :=
    isDisintegrated_polyIterate_monic_centered hf₀ hm hcent hN
  obtain ⟨u, v, hu, hv, huv_deg⟩ :=
    exists_pow_natDegree_eq_of_comm_of_isDisintegrated hFN_dis hQ hcomm
  set G := f₀.polyIterate (N * u)
  set Q₁ := Q.polyIterate v
  have hG_deg : G.natDegree = d ^ (N * u) := natDegree_polyIterate f₀ (N * u)
  have hQ₁_deg : Q₁.natDegree = d ^ (N * u) := by
    rw [natDegree_polyIterate, ← huv_deg, natDegree_polyIterate, ← pow_mul]
  have hG1 : 1 ≤ G.natDegree := by rw [hG_deg]; exact one_le_pow₀ (by omega)
  have hG_Q₁_comm : G.comp Q₁ = Q₁.comp G := by
    have hGQ : G.comp Q = Q.comp G := by
      dsimp [G]; rw [polyIterate_mul]; exact polyIterate_comp_comm hcomm u
    exact (polyIterate_comp_comm hGQ.symm v).symm
  have hcQ₁ : (f₀.polyIterate N).comp Q₁ = Q₁.comp (f₀.polyIterate N) :=
    (polyIterate_comp_comm hcomm.symm v).symm
  have hcG : (f₀.polyIterate 1).comp G = G.comp (f₀.polyIterate 1) := by
    rw [polyIterate_one, comp_polyIterate_comm]
  obtain ⟨L, hL_deg, hQ₁_eq, M, hM, hcLM⟩ :=
    left_div_in_monic_centralizer hd hm le_rfl hG1 (by rw [one_mul, hQ₁_deg, hG_deg])
      hN le_rfl hcQ₁ hcG
  have hL_lin : L = C (L.coeff 1) * X + C (L.coeff 0) := eq_X_add_C_of_natDegree_le_one hL_deg.le
  set c₁ := L.coeff 1
  set c₀ := L.coeff 0
  have hc₁_ne : c₁ ≠ 0 := by
    intro h0
    rw [h0, C_0, zero_mul, zero_add] at hL_lin
    rw [hL_lin, natDegree_C] at hL_deg; omega
  obtain ⟨hgapM, hzeroM⟩ := polyIterate_gap hd hs2 hsd hf_gap hf_zero M hM
  have hM2 : 2 ≤ (f₀.polyIterate M).natDegree := by
    rw [natDegree_polyIterate]; exact le_trans hd (Nat.le_self_pow (by omega) _)
  have hsM : s ≤ (f₀.polyIterate M).natDegree := by
    rw [natDegree_polyIterate]; exact hsd.trans (Nat.le_self_pow (by omega) _)
  obtain ⟨hc₀_0, hc₁_s⟩ := linear_comm_gap_eq hM2 hs2 hsM (by rwa [natDegree_polyIterate])
    (by simpa [natDegree_polyIterate] using hzeroM) hc₁_ne (hL_lin ▸ hcLM)
  have hL_scale : L = C c₁ * X := by rw [hL_lin, hc₀_0, C_0, add_zero]
  have hGL_comm : G.comp L = L.comp G := by
    refine comp_left_cancel hG1 ?_
    rw [comp_assoc, ← hQ₁_eq, hG_Q₁_comm, hQ₁_eq]
  have hL_iter : ∀ r : ℕ, L.polyIterate r = C (c₁ ^ r) * X := fun r ↦ by
    induction r with
    | zero => simp [polyIterate_zero]
    | succ r ih =>
      rw [polyIterate_succ, ih, hL_scale, mul_comp, C_comp, X_comp, ← mul_assoc, ← C_mul,
        ← pow_succ']
  have hQ₁_iter : ∀ r : ℕ, Q₁.polyIterate r = (L.polyIterate r).comp (G.polyIterate r) := fun r ↦ by
    induction r with
    | zero => simp [polyIterate_zero]
    | succ r ih =>
      rw [polyIterate_succ, ih]
      calc Q₁.comp ((L.polyIterate r).comp (G.polyIterate r))
          = L.comp ((G.comp (L.polyIterate r)).comp (G.polyIterate r)) := by
              rw [hQ₁_eq, comp_assoc, comp_assoc, ← comp_assoc G]
        _ = (L.polyIterate (r + 1)).comp (G.polyIterate (r + 1)) := by
              rw [(polyIterate_comp_comm hGL_comm.symm r).symm, comp_assoc (L.polyIterate r),
                ← polyIterate_succ, ← comp_assoc, ← polyIterate_succ]
  refine hasCommonIterate_iff.mpr ⟨v * s, N * u * s, Nat.mul_pos hv (by omega),
    Nat.mul_pos (Nat.mul_pos hN hu) (by omega), ?_⟩
  calc Q.polyIterate (v * s)
      = Q₁.polyIterate s := polyIterate_mul Q v s
    _ = (L.polyIterate s).comp (G.polyIterate s) := hQ₁_iter s
    _ = G.polyIterate s := by rw [hL_iter s, hc₁_s, C_1, one_mul, X_comp]
    _ = f₀.polyIterate (N * u * s) := (polyIterate_mul f₀ (N * u) s).symm

private lemma exists_bezout_pos_nat {a b : ℕ} (ha : 2 ≤ a) (hb : 1 ≤ b) (hcop : Nat.Coprime a b) :
    ∃ x y : ℕ, 1 ≤ x ∧ 1 ≤ y ∧ a * x = b * y + 1 := by
  let u : ℤ := a.gcdA b
  let v : ℤ := a.gcdB b
  have hbez : (a : ℤ) * u + (b : ℤ) * v = 1 := by
    have h := Nat.gcd_eq_gcd_ab a b
    rw [hcop.gcd_eq_one, Nat.cast_one] at h
    linear_combination -h
  let K_sh : ℕ := u.natAbs + v.natAbs + 1
  let xZ : ℤ := u + (K_sh : ℤ) * (b : ℤ)
  let yZ : ℤ := (K_sh : ℤ) * (a : ℤ) - v
  have hx_pos : 1 ≤ xZ := by
    have hu_abs : -((u.natAbs : ℤ)) ≤ u := neg_le_of_abs_le (Int.abs_eq_natAbs u).le
    have hKb : (u.natAbs + 1 : ℤ) ≤ (K_sh : ℤ) * (b : ℤ) := by
      have hK : (u.natAbs + 1 : ℤ) ≤ K_sh := by dsimp [K_sh]; lia
      nlinarith
    dsimp [xZ]; lia
  have hy_pos : 1 ≤ yZ := by
    have hv_abs : v ≤ (v.natAbs : ℤ) := le_of_abs_le (Int.abs_eq_natAbs v).le
    have hKa : 2 * (v.natAbs + 1 : ℤ) ≤ (K_sh : ℤ) * (a : ℤ) := by
      have hK : (v.natAbs + 1 : ℤ) ≤ K_sh := by dsimp [K_sh]; lia
      nlinarith
    dsimp [yZ]; lia
  have heqZ : (a : ℤ) * xZ = (b : ℤ) * yZ + 1 := by
    dsimp [xZ, yZ]; linear_combination hbez
  refine ⟨xZ.toNat, yZ.toNat, by lia, by lia, ?_⟩
  have hx_cast : ((xZ.toNat : ℕ) : ℤ) = xZ := Int.toNat_of_nonneg (by lia)
  have hy_cast : ((yZ.toNat : ℕ) : ℤ) = yZ := Int.toNat_of_nonneg (by lia)
  exact_mod_cast (by rw [hx_cast, hy_cast]; exact heqZ :
    (a : ℤ) * (xZ.toNat : ℤ) = (b : ℤ) * (yZ.toNat : ℤ) + 1)

private lemma nat_dvd_of_pow_dvd_pow {A B k : ℕ} (hA : 1 ≤ A) (hk : 1 ≤ k) (h : A ^ k ∣ B ^ k) :
    A ∣ B := by
  set g := Nat.gcd A B
  have hg : 0 < g := Nat.gcd_pos_of_pos_left B hA
  have hA_eq : (A / g) * g = A := Nat.div_mul_cancel (Nat.gcd_dvd_left A B)
  have hB_eq : (B / g) * g = B := Nat.div_mul_cancel (Nat.gcd_dvd_right A B)
  have hcop : Nat.Coprime ((A / g) ^ k) ((B / g) ^ k) :=
    (Nat.coprime_div_gcd_div_gcd hg).pow k k
  rcases h with ⟨c, hc⟩
  have hc' : (B / g) ^ k = (A / g) ^ k * c := by
    refine Nat.eq_of_mul_eq_mul_right (pow_pos hg k) ?_
    rw [← mul_pow, hB_eq, hc, mul_right_comm, ← mul_pow, hA_eq]
  have hdvd1 : (A / g) ^ k ∣ 1 := by
    rw [← hcop.gcd_eq_one]; exact Nat.dvd_gcd dvd_rfl ⟨c, hc'⟩
  have hpow1 : (A / g) ^ k = 1 := Nat.eq_one_of_dvd_one hdvd1
  have hAg1 : A / g = 1 := by
    rcases lt_trichotomy (A / g) 1 with hlt | heq | hgt
    · have h0 : A / g = 0 := Nat.lt_one_iff.mp hlt
      rw [h0, zero_pow (by omega)] at hpow1; omega
    · exact heq
    · have hge2 : 2 ≤ (A / g) ^ k :=
        (show 2 ≤ 2 ^ k from Nat.le_self_pow (by omega) 2).trans (Nat.pow_le_pow_left hgt k)
      omega
  rw [← hA_eq, hAg1, one_mul]
  exact Nat.gcd_dvd_right A B

private lemma monic_centered_commuting_decomposition [Field K] [CharZero K] [IsAlgClosed K]
    {f₀ : K[X]} (hf₀ : IsDisintegrated f₀) (hm : f₀.Monic)
    (hcent : f₀.coeff (f₀.natDegree - 1) = 0) :
    ∃ g₀ : K[X], IsDisintegrated g₀ ∧ HasCommonIterate g₀ f₀ ∧
      ∀ ⦃Q : K[X]⦄, 1 ≤ Q.natDegree →
        (∃ N : ℕ, 0 < N ∧ (f₀.polyIterate N).comp Q = Q.comp (f₀.polyIterate N)) →
        ∃ m : ℕ, ∃ a b : K, a ≠ 0 ∧
          (∃ M : ℕ, 0 < M ∧
            (f₀.polyIterate M).comp (C a * X + C b) = (C a * X + C b).comp (f₀.polyIterate M)) ∧
          Q = (g₀.polyIterate m).comp (C a * X + C b) := by
  have hd : 2 ≤ f₀.natDegree := hf₀.two_le_natDegree
  obtain ⟨g₀, hg₀_min⟩ := exists_isMinimalCommonIterate hd
  rcases hasCommonIterate_iff.mp hg₀_min.hasCommonIterate with ⟨u₀, v₀, hu₀, hv₀, huv₀⟩
  have hg₀_dis : IsDisintegrated g₀ :=
    IsDisintegrated.of_polyIterate hu₀
      (huv₀.symm ▸ isDisintegrated_polyIterate_monic_centered hf₀ hm hcent hv₀)
  set δ := g₀.natDegree
  have hδ2 : 2 ≤ δ := hg₀_min.two_le_natDegree
  have hc_g₀_v₀ : (f₀.polyIterate v₀).comp g₀ = g₀.comp (f₀.polyIterate v₀) := by
    rw [← huv₀, ← comp_polyIterate_comm]
  refine ⟨g₀, hg₀_dis, hg₀_min.hasCommonIterate, fun Q hQ1 ⟨N, hN, hcQ⟩ ↦ ?_⟩
  have hdeg_pow : ∃ m : ℕ, Q.natDegree = δ ^ m := by
    rcases eq_or_lt_of_le hQ1 with hQ_deg1 | hQ2
    · exact ⟨0, hQ_deg1.symm⟩
    · have hQ_comm : HasCommonIterate Q f₀ :=
        hasCommonIterate_of_comm_polyIterate_monic_centered hf₀ hm hcent hQ2 hN hcQ
      rcases hasCommonIterate_iff.mp (hQ_comm.trans hg₀_min.hasCommonIterate.symm) with
        ⟨a, b, ha, hb, hab_eq⟩
      have hab_deg : Q.natDegree ^ a = δ ^ b := by
        have h := congr_arg natDegree hab_eq
        rwa [natDegree_polyIterate, natDegree_polyIterate] at h
      set g_exp := Nat.gcd a b
      have hg_pos : 1 ≤ g_exp := Nat.gcd_pos_of_pos_left _ ha
      set a' := a / g_exp
      set b' := b / g_exp
      have ha'_mul : a' * g_exp = a := Nat.div_mul_cancel (Nat.gcd_dvd_left a b)
      have hb'_mul : b' * g_exp = b := Nat.div_mul_cancel (Nat.gcd_dvd_right a b)
      have ha'_pos : 1 ≤ a' := Nat.div_pos (Nat.le_of_dvd ha (Nat.gcd_dvd_left a b)) hg_pos
      have hb'_pos : 1 ≤ b' := Nat.div_pos (Nat.le_of_dvd hb (Nat.gcd_dvd_right a b)) hg_pos
      have hcop : Nat.Coprime a' b' := Nat.coprime_div_gcd_div_gcd hg_pos
      have hab'_deg : Q.natDegree ^ a' = δ ^ b' := by
        have hpow_g : (Q.natDegree ^ a') ^ g_exp = (δ ^ b') ^ g_exp := by
          rw [← pow_mul, ← pow_mul, ha'_mul, hb'_mul, hab_deg]
        rcases lt_trichotomy (Q.natDegree ^ a') (δ ^ b') with hlt | heq | hgt
        · exfalso; exact (Nat.pow_lt_pow_left hlt (by omega)).ne hpow_g
        · exact heq
        · exfalso; exact (Nat.pow_lt_pow_left hgt (by omega)).ne' hpow_g
      rcases eq_or_lt_of_le ha'_pos with ha'1 | ha'2
      · exact ⟨b', by rwa [← ha'1, pow_one] at hab'_deg⟩
      · exfalso
        obtain ⟨x, y, hx, hy, hbez⟩ := exists_bezout_pos_nat ha'2 hb'_pos hcop
        have hdvd_pow : (Q.natDegree ^ y) ^ a' ∣ (δ ^ x) ^ a' := by
          refine ⟨δ, ?_⟩
          calc (δ ^ x) ^ a' = δ ^ (a' * x) := by rw [← pow_mul, mul_comm]
            _ = δ ^ (b' * y + 1) := by rw [hbez]
            _ = (δ ^ b') ^ y * δ := by rw [pow_succ, pow_mul]
            _ = (Q.natDegree ^ y) ^ a' * δ := by rw [← hab'_deg, ← pow_mul, mul_comm a' y, pow_mul]
        have hdvd : Q.natDegree ^ y ∣ δ ^ x :=
          nat_dvd_of_pow_dvd_pow (one_le_pow₀ hQ1) ha'_pos hdvd_pow
        set q := δ ^ x / Q.natDegree ^ y
        have hq_mul : q * Q.natDegree ^ y = δ ^ x := Nat.div_mul_cancel hdvd
        have hqa'_eq : q ^ a' = δ := by
          have h1 : q ^ a' * (Q.natDegree ^ y) ^ a' = δ * (Q.natDegree ^ y) ^ a' := by
            calc q ^ a' * (Q.natDegree ^ y) ^ a'
                = (q * Q.natDegree ^ y) ^ a' := (mul_pow _ _ _).symm
              _ = (δ ^ x) ^ a' := by rw [hq_mul]
              _ = δ ^ (a' * x) := by rw [← pow_mul, mul_comm]
              _ = δ ^ (b' * y + 1) := by rw [hbez]
              _ = δ * (δ ^ b') ^ y := by rw [pow_succ', pow_mul]
              _ = δ * (Q.natDegree ^ y) ^ a' := by
                    rw [← hab'_deg, ← pow_mul, mul_comm a' y, pow_mul]
          exact Nat.eq_of_mul_eq_mul_right (pow_pos (pow_pos (by omega) y) a') h1
        have hq2 : 2 ≤ q := by
          by_contra! hlt
          have hle1 : q ^ a' ≤ 1 := (Nat.pow_le_pow_left (by omega : q ≤ 1) a').trans (by simp)
          omega
        have hq_lt_δ : q < δ := calc
          q < 2 * q := by omega
          _ ≤ q * q := Nat.mul_le_mul_right q hq2
          _ = q ^ 2 := (sq q).symm
          _ ≤ q ^ a' := Nat.pow_le_pow_right (by omega) ha'2
          _ = δ := hqa'_eq
        have hc_gx : (f₀.polyIterate v₀).comp (g₀.polyIterate x) =
            (g₀.polyIterate x).comp (f₀.polyIterate v₀) :=
          (polyIterate_comp_comm hc_g₀_v₀.symm x).symm
        have hc_Qy : (f₀.polyIterate N).comp (Q.polyIterate y) =
            (Q.polyIterate y).comp (f₀.polyIterate N) :=
          (polyIterate_comp_comm hcQ.symm y).symm
        have hQy1 : 1 ≤ (Q.polyIterate y).natDegree := by
          rw [natDegree_polyIterate]; exact one_le_pow₀ hQ1
        obtain ⟨R, hR_deg, _, M_R, hMR, hcR⟩ := left_div_in_monic_centralizer hd hm
          (by omega : 1 ≤ q) hQy1
          (by rw [natDegree_polyIterate, natDegree_polyIterate]; exact hq_mul.symm)
          hv₀ hN hc_gx hc_Qy
        have hR_comm : HasCommonIterate R f₀ :=
          hasCommonIterate_of_comm_polyIterate_monic_centered hf₀ hm hcent
            (hR_deg.symm ▸ hq2) hMR hcR
        have hmin_le := hg₀_min.2.2.2 R (hR_deg.symm ▸ hq2) hR_comm
        omega
  obtain ⟨m, hm_deg⟩ := hdeg_pow
  let r : ℕ := (m + 1) * N * u₀
  have hr_gt : m < r := by
    have hNu : 1 ≤ N * u₀ := Nat.mul_pos hN hu₀
    calc m < m + 1 := Nat.lt_succ_self m
      _ = (m + 1) * 1 := (mul_one _).symm
      _ ≤ (m + 1) * (N * u₀) := Nat.mul_le_mul_left _ hNu
      _ = r := (mul_assoc _ _ _).symm
  have hgr_eq_f : g₀.polyIterate r = (f₀.polyIterate N).polyIterate ((m + 1) * v₀) := by
    calc g₀.polyIterate r
        = (g₀.polyIterate u₀).polyIterate ((m + 1) * N) := by
            dsimp [r]; rw [mul_comm ((m + 1) * N) u₀, polyIterate_mul]
      _ = (f₀.polyIterate v₀).polyIterate ((m + 1) * N) := by rw [huv₀]
      _ = (f₀.polyIterate N).polyIterate ((m + 1) * v₀) := by
            rw [← polyIterate_mul, ← polyIterate_mul]; ring_nf
  have hgr_comm_Q : (g₀.polyIterate r).comp Q = Q.comp (g₀.polyIterate r) := by
    rw [hgr_eq_f]; exact polyIterate_comp_comm hcQ ((m + 1) * v₀)
  have hc_gr : (f₀.polyIterate v₀).comp (g₀.polyIterate r) =
      (g₀.polyIterate r).comp (f₀.polyIterate v₀) :=
    (polyIterate_comp_comm hc_g₀_v₀.symm r).symm
  have hq_rm_pos : 1 ≤ δ ^ (r - m) := one_le_pow₀ (by omega)
  have hgr_deg : (g₀.polyIterate r).natDegree = δ ^ (r - m) * Q.natDegree := by
    rw [natDegree_polyIterate, hm_deg, ← pow_add, Nat.sub_add_cancel hr_gt.le]
  obtain ⟨P₁, hP₁_deg, hgr_P₁Q, M₁, hM₁, hcP₁⟩ :=
    left_div_in_monic_centralizer hd hm hq_rm_pos hQ1 hgr_deg hv₀ hN hc_gr hcQ
  have hgr_QP₁ : g₀.polyIterate r = Q.comp P₁ :=
    comp_left_cancel hQ1 (by rw [hgr_comm_Q, hgr_P₁Q, comp_assoc])
  have hP₁1 : 1 ≤ P₁.natDegree := hP₁_deg.symm ▸ hq_rm_pos
  have hc_grm : (f₀.polyIterate v₀).comp (g₀.polyIterate (r - m)) =
      (g₀.polyIterate (r - m)).comp (f₀.polyIterate v₀) :=
    (polyIterate_comp_comm hc_g₀_v₀.symm (r - m)).symm
  obtain ⟨L, hL_deg, hgrm_LP₁, M, hM, hcLM⟩ :=
    left_div_in_monic_centralizer hd hm le_rfl hP₁1
      (by rw [one_mul, natDegree_polyIterate, hP₁_deg]) hv₀ hM₁ hc_grm hcP₁
  have hQ_gmL : Q = (g₀.polyIterate m).comp L := by
    refine comp_left_cancel hP₁1 ?_
    calc Q.comp P₁ = g₀.polyIterate r := hgr_QP₁.symm
      _ = (g₀.polyIterate m).comp (g₀.polyIterate (r - m)) := by
            conv_lhs => rw [show r = m + (r - m) by omega, polyIterate_add]
      _ = ((g₀.polyIterate m).comp L).comp P₁ := by rw [hgrm_LP₁, comp_assoc]
  have hL_lin : L = C (L.coeff 1) * X + C (L.coeff 0) := eq_X_add_C_of_natDegree_le_one hL_deg.le
  have ha0 : L.coeff 1 ≠ 0 := by
    intro h0; rw [h0, C_0, zero_mul, zero_add] at hL_lin; rw [hL_lin, natDegree_C] at hL_deg; omega
  exact ⟨m, L.coeff 1, L.coeff 0, ha0, ⟨M, hM, hL_lin ▸ hcLM⟩, hL_lin ▸ hQ_gmL⟩

end DecompositionProofHelpers

section DecompositionAndRitt

variable {K : Type*}

/-- **Ritt–Eremenko–Nguyen Commuting-Polynomial Iterate Decomposition** (J. F. Ritt,
*Prime and composite polynomials*, Trans. Amer. Math. Soc. **23** (1922), 51–66; J. F. Ritt,
*Permutable rational functions*, Trans. Amer. Math. Soc. **25** (1923), 399–448; A. E. Eremenko,
*Some functional equations connected with the iteration of rational functions*, Leningrad Math. J.
**1** (1990), 905–919; K. Nguyen, *Some arithmetic dynamics of diagonally split polynomial maps*,
Compos. Math. **151** (2015), no. 3, 525–544, Proposition 2.3): over an algebraically closed field
$K$ of characteristic zero, for every disintegrated polynomial $f \in K[X]$, there exists a
disintegrated polynomial $\tilde{f} \in K[X]$ sharing a common iterate with $f$ such that every
non-constant polynomial $Q \in K[X]$ ($\mathrm{natDegree}(Q) \ge 1$) commuting with some positive
iterate $f^{[N]}$ ($N > 0$) has the form $Q = \tilde{f}^{[m]} \circ (C(a) X + C(b))$ for some
$m \in \mathbb{N}$ and $a, b \in K$ with $a \ne 0$ and $C(a) X + C(b)$ commuting with some
positive iterate $f^{[M]}$ ($M > 0$). -/
theorem exists_commuting_iterate_decomposition
    {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {f : K[X]} (hf : IsDisintegrated f) :
    ∃ f_tilde : K[X], IsDisintegrated f_tilde ∧ HasCommonIterate f_tilde f ∧
      ∀ ⦃Q : K[X]⦄, 1 ≤ Q.natDegree →
        (∃ N : ℕ, 0 < N ∧ (f.polyIterate N).comp Q = Q.comp (f.polyIterate N)) →
        ∃ m : ℕ, ∃ a b : K, a ≠ 0 ∧
          (∃ M : ℕ, 0 < M ∧
            (f.polyIterate M).comp (C a * X + C b) = (C a * X + C b).comp (f.polyIterate M)) ∧
          Q = (f_tilde.polyIterate m).comp (C a * X + C b) := by
  obtain ⟨f₀, α, β, hα0, hf₀_mon, hf₀_cent, hf₀_dis, hconj⟩ := exists_monic_centered_conj hf
  obtain ⟨g₀, hg₀_dis, hg₀_comm, hdecomp₀⟩ :=
    monic_centered_commuting_decomposition hf₀_dis hf₀_mon hf₀_cent
  let L₀ : K[X] := C α * X + C β
  let L₀_inv : K[X] := C α⁻¹ * X + C (-(α⁻¹ * β))
  have hLLinv : L₀.comp L₀_inv = X := by
    dsimp [L₀, L₀_inv]
    rw [linear_comp_linear_aux, mul_inv_cancel₀ hα0, C_1, one_mul, mul_neg, ← mul_assoc,
      mul_inv_cancel₀ hα0, one_mul, neg_add_cancel, C_0, add_zero]
  have hLinvL : L₀_inv.comp L₀ = X := by
    dsimp [L₀, L₀_inv]
    rw [linear_comp_linear_aux, inv_mul_cancel₀ hα0, C_1, one_mul, add_neg_cancel, C_0, add_zero]
  have hconj_iter : ∀ k : ℕ, L₀.comp (f.polyIterate k) = (f₀.polyIterate k).comp L₀ :=
    fun k ↦ (IsLinearConjugacy.polyIterate ⟨hα0.isUnit, hconj⟩ k).2
  have hpull_iter : ∀ (p : K[X]) (k : ℕ),
      (L₀_inv.comp (p.comp L₀)).polyIterate k = L₀_inv.comp ((p.polyIterate k).comp L₀) :=
    fun p k ↦ by
      induction k with
      | zero => simp [polyIterate_zero, hLinvL]
      | succ k ih =>
        rw [polyIterate_succ, polyIterate_succ, ih]
        simp only [comp_assoc]
        rw [← comp_assoc L₀ L₀_inv, hLLinv, X_comp]
  let f_tilde : K[X] := L₀_inv.comp (g₀.comp L₀)
  have hft_dis : IsDisintegrated f_tilde :=
    hg₀_dis.of_isLinearlyConjugate ⟨α⁻¹, -(α⁻¹ * β), (inv_ne_zero hα0).isUnit, by
      change L₀_inv.comp g₀ = (L₀_inv.comp (g₀.comp L₀)).comp L₀_inv
      rw [comp_assoc, comp_assoc g₀, hLLinv, comp_X]⟩
  have hft_comm : HasCommonIterate f_tilde f := by
    rcases hasCommonIterate_iff.mp hg₀_comm with ⟨u, v, hu, hv, huv⟩
    refine hasCommonIterate_iff.mpr ⟨u, v, hu, hv, ?_⟩
    have hf_pull : f.polyIterate v = L₀_inv.comp ((f₀.polyIterate v).comp L₀) := by
      rw [← hconj_iter v, ← comp_assoc, hLinvL, X_comp]
    rw [hpull_iter g₀ u, huv, ← hf_pull]
  refine ⟨f_tilde, hft_dis, hft_comm, fun Q hQ1 ⟨N, hN, hcQ⟩ ↦ ?_⟩
  let Q₀ : K[X] := L₀.comp (Q.comp L₀_inv)
  have hQ₀_deg : 1 ≤ Q₀.natDegree := by
    dsimp [Q₀]
    rw [natDegree_comp, natDegree_comp, natDegree_linear_of_ne_zero hα0,
      natDegree_linear_of_ne_zero (inv_ne_zero hα0), one_mul, mul_one]
    exact hQ1
  have hcQ₀ : (f₀.polyIterate N).comp Q₀ = Q₀.comp (f₀.polyIterate N) := by
    have hf₀_push : f₀.polyIterate N = L₀.comp ((f.polyIterate N).comp L₀_inv) := by
      rw [← comp_assoc, hconj_iter N, comp_assoc, hLLinv, comp_X]
    dsimp [Q₀]
    rw [hf₀_push]
    simp only [comp_assoc]
    rw [← comp_assoc L₀_inv L₀, hLinvL, X_comp, ← comp_assoc (f.polyIterate N) Q, hcQ,
      comp_assoc, ← comp_assoc L₀_inv L₀, hLinvL, X_comp]
  obtain ⟨m, a₀, b₀, ha₀, ⟨M, hM, hcM₀⟩, hQ₀_eq⟩ := hdecomp₀ hQ₀_deg ⟨N, hN, hcQ₀⟩
  let a : K := α⁻¹ * (a₀ * α)
  let b : K := α⁻¹ * (a₀ * β + b₀) + -(α⁻¹ * β)
  have ha_ne : a ≠ 0 := mul_ne_zero (inv_ne_zero hα0) (mul_ne_zero ha₀ hα0)
  have hL_pull : L₀_inv.comp ((C a₀ * X + C b₀).comp L₀) = C a * X + C b := by
    dsimp [L₀, L₀_inv, a, b]; rw [linear_comp_linear_aux, linear_comp_linear_aux]
  have hcM : (f.polyIterate M).comp (C a * X + C b) = (C a * X + C b).comp (f.polyIterate M) := by
    have hf_pull : f.polyIterate M = L₀_inv.comp ((f₀.polyIterate M).comp L₀) := by
      rw [← hconj_iter M, ← comp_assoc, hLinvL, X_comp]
    rw [← hL_pull, hf_pull]
    simp only [comp_assoc]
    rw [← comp_assoc L₀ L₀_inv, hLLinv, X_comp, ← comp_assoc (f₀.polyIterate M), hcM₀,
      comp_assoc, ← comp_assoc L₀ L₀_inv, hLLinv, X_comp]
  have hQ_eq : Q = (f_tilde.polyIterate m).comp (C a * X + C b) := by
    have hunwrap : L₀_inv.comp (Q₀.comp L₀) = Q := by
      dsimp [Q₀]
      simp only [comp_assoc]
      rw [hLinvL, comp_X, ← comp_assoc, hLinvL, X_comp]
    rw [← hunwrap, hQ₀_eq, hpull_iter g₀ m, ← hL_pull]
    simp only [comp_assoc]
    rw [← comp_assoc L₀ L₀_inv, hLLinv, X_comp]
  exact ⟨m, a, b, ha_ne, ⟨M, hM, hcM⟩, hQ_eq⟩

/-- The disintegrated representative $\tilde{f}$ produced by
`PaperLib.Polynomial.exists_commuting_iterate_decomposition` is automatically a minimal
common-iterate representative (`PaperLib.Polynomial.IsMinimalCommonIterate`) of $f$. -/
theorem exists_isMinimalCommonIterate_commuting_decomposition
    [Field K] [CharZero K] [IsAlgClosed K] {f : K[X]} (hf : IsDisintegrated f) :
    ∃ f_tilde : K[X], IsDisintegrated f_tilde ∧ IsMinimalCommonIterate f_tilde f ∧
      ∀ ⦃Q : K[X]⦄, 1 ≤ Q.natDegree →
        (∃ N : ℕ, 0 < N ∧ (f.polyIterate N).comp Q = Q.comp (f.polyIterate N)) →
        ∃ m : ℕ, ∃ a b : K, a ≠ 0 ∧
          (∃ M : ℕ, 0 < M ∧
            (f.polyIterate M).comp (C a * X + C b) = (C a * X + C b).comp (f.polyIterate M)) ∧
          Q = (f_tilde.polyIterate m).comp (C a * X + C b) := by
  obtain ⟨f_tilde, hft_dis, hft_comm, hdecomp⟩ := exists_commuting_iterate_decomposition hf
  refine ⟨f_tilde, hft_dis,
    isMinimalCommonIterate_iff.mpr ⟨hf.two_le_natDegree, hft_dis.two_le_natDegree, hft_comm, ?_⟩,
    hdecomp⟩
  intro h hh2 hh_comm
  rcases hasCommonIterate_iff.mp hh_comm with ⟨u, v, hu, hv, huv⟩
  have hcomm_v : (f.polyIterate v).comp h = h.comp (f.polyIterate v) := by
    rw [← huv]
    exact (comp_polyIterate_comm h u).symm
  obtain ⟨m, a, b, ha, _, h_eq⟩ := hdecomp (by omega) ⟨v, hv, hcomm_v⟩
  have hdeg := congr_arg natDegree h_eq
  rw [natDegree_comp, natDegree_polyIterate, natDegree_linear_of_ne_zero ha, mul_one] at hdeg
  have hm : 1 ≤ m := by
    by_contra! hm0
    obtain rfl : m = 0 := by omega
    rw [pow_zero] at hdeg
    omega
  rw [hdeg]
  exact Nat.le_self_pow (by omega) _

/-- Over an algebraically closed field $K$ of characteristic zero, every non-constant polynomial
$Q \in K[X]$ commuting with some positive iterate $f^{[N]}$ ($N > 0$) of a disintegrated
polynomial $f \in K[X]$ has natural degree equal to a natural power of
`PaperLib.Polynomial.minCommonIterateDeg f`. -/
theorem exists_natDegree_eq_minCommonIterateDeg_pow
    [Field K] [CharZero K] [IsAlgClosed K] {f Q : K[X]}
    (hf : IsDisintegrated f) (hQ : 1 ≤ Q.natDegree) {N : ℕ} (hN : 0 < N)
    (hcomm : (f.polyIterate N).comp Q = Q.comp (f.polyIterate N)) :
    ∃ m : ℕ, Q.natDegree = minCommonIterateDeg f ^ m := by
  obtain ⟨f_tilde, _, hmin, hdecomp⟩ := exists_isMinimalCommonIterate_commuting_decomposition hf
  obtain ⟨m, a, b, ha, _, rfl⟩ := hdecomp hQ ⟨N, hN, hcomm⟩
  refine ⟨m, ?_⟩
  rw [natDegree_comp, natDegree_polyIterate, natDegree_linear_of_ne_zero ha, mul_one,
    hmin.natDegree_eq_minCommonIterateDeg]

/-- Over an algebraically closed field $K$ of characteristic zero, the degree of any disintegrated
polynomial $f \in K[X]$ is a positive natural power of
`PaperLib.Polynomial.minCommonIterateDeg f`. -/
theorem exists_pos_pow_minCommonIterateDeg_eq_natDegree
    [Field K] [CharZero K] [IsAlgClosed K] {f : K[X]} (hf : IsDisintegrated f) :
    ∃ r : ℕ, 0 < r ∧ minCommonIterateDeg f ^ r = f.natDegree := by
  have hf1 : 1 ≤ f.natDegree := le_trans (by decide : 1 ≤ 2) hf.two_le_natDegree
  obtain ⟨r, hr_eq⟩ := exists_natDegree_eq_minCommonIterateDeg_pow hf hf1 one_pos
    (by simp only [polyIterate_one])
  refine ⟨r, ?_, hr_eq.symm⟩
  by_contra! hr0
  obtain rfl : r = 0 := by omega
  have hf2 := hf.two_le_natDegree
  rw [hr_eq, pow_zero] at hf2
  omega

private lemma hasCommonIterate_of_comm_centered [Field K] [CharZero K] [IsAlgClosed K]
    {f g : K[X]} (hf : IsDisintegrated f) (hg : IsDisintegrated g) (hcomm : f.comp g = g.comp f)
    (hf_sub : f.coeff (f.natDegree - 1) = 0) : HasCommonIterate f g := by
  classical
  set d := f.natDegree
  have hd : 2 ≤ d := hf.two_le_natDegree
  have hfe0 : f.eraseLead ≠ 0 := fun h0 ↦ by
    have hmon : f = C f.leadingCoeff * X ^ d := by
      have hs := (eraseLead_add_C_mul_X_pow f).symm
      rwa [h0, zero_add] at hs
    have hlc : f.leadingCoeff ≠ 0 :=
      leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt (n := 0) (by omega))
    have hc := isLinearlyConjugate_C_mul_X_pow hd hlc
    rw [← hmon] at hc
    exact (isDisintegrated_iff.mp hf).2.1 hc
  set j := f.eraseLead.natDegree
  have hj_lt : j < d := (eraseLead_natDegree_lt_or_eraseLead_eq_zero f).resolve_right hfe0
  have hj_coeff : f.coeff j ≠ 0 := by
    have hlc := leadingCoeff_ne_zero.mpr hfe0
    rwa [leadingCoeff, eraseLead_coeff_of_ne j (by omega)] at hlc
  have hj_ne : j ≠ d - 1 := fun heq ↦ hj_coeff (heq ▸ hf_sub)
  set s := d - j
  have hs2 : 2 ≤ s := by omega
  have hsd : s ≤ d := by omega
  have hf_gap : f.coeff (d - s) ≠ 0 := (show d - s = j by omega) ▸ hj_coeff
  have hf_zero : ∀ k, d - s < k → k < d → f.coeff k = 0 := fun k hk1 hk2 ↦ by
    rw [← eraseLead_coeff_of_ne k (by omega)]
    exact coeff_eq_zero_of_natDegree_lt (by omega)
  obtain ⟨f_tilde, hft_dis, hft_comm, hdecomp⟩ := exists_commuting_iterate_decomposition hf
  rcases hasCommonIterate_iff.mp hft_comm with ⟨u, v, hu, hv, huv⟩
  have h_decomp_g : ∀ k : ℕ, 0 < k →
      ∃ m : ℕ, ∃ a : K, a ^ s = 1 ∧ g.polyIterate k = (f_tilde.polyIterate m).comp (C a * X) := by
    intro k hk
    have hgk_deg : 1 ≤ (g.polyIterate k).natDegree := by
      rw [natDegree_polyIterate]
      exact le_trans (by omega : 1 ≤ 2)
        (le_trans hg.two_le_natDegree (Nat.le_self_pow (by omega) _))
    obtain ⟨m, a, b, ha, ⟨M, hM, hMcomm⟩, hQ⟩ := hdecomp hgk_deg
      ⟨1, one_pos, by rw [polyIterate_one]; exact (polyIterate_comp_comm hcomm.symm k).symm⟩
    have ⟨hgapM, hzeroM⟩ := polyIterate_gap hd hs2 hsd hf_gap hf_zero M hM
    have hM2 : 2 ≤ (f.polyIterate M).natDegree := by
      rw [natDegree_polyIterate]
      exact le_trans hd (Nat.le_self_pow (by omega) _)
    have hsM : s ≤ (f.polyIterate M).natDegree := by
      rw [natDegree_polyIterate]
      exact hsd.trans (Nat.le_self_pow (by omega) _)
    obtain ⟨hb0, has⟩ := linear_comm_gap_eq hM2 hs2 hsM (by rwa [natDegree_polyIterate])
      (by simpa [natDegree_polyIterate] using hzeroM) ha hMcomm
    rw [hb0, map_zero, add_zero] at hQ
    exact ⟨m, a, has, hQ⟩
  let mOf : ℕ → ℕ := fun k ↦ if hk : 0 < k then (h_decomp_g k hk).choose else 0
  let aOf : ℕ → K := fun k ↦ if hk : 0 < k then (h_decomp_g k hk).choose_spec.choose else 1
  have hspec : ∀ {k : ℕ} (hk : 0 < k),
      (aOf k) ^ s = 1 ∧ g.polyIterate k = (f_tilde.polyIterate (mOf k)).comp (C (aOf k) * X) := by
    intro k hk
    simpa [mOf, aOf, hk] using (h_decomp_g _ hk).choose_spec.choose_spec
  let U : Finset K := (X ^ s - 1 : K[X]).roots.toFinset
  have hpoly_deg : (X ^ s - 1 : K[X]).natDegree = s := by
    rw [sub_eq_add_neg, ← C_1, ← map_neg, natDegree_add_C, natDegree_X_pow]
  have hpoly0 : (X ^ s - 1 : K[X]) ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by omega)
  have hU_le : U.card ≤ s := by
    calc U.card ≤ (X ^ s - 1 : K[X]).roots.card := Multiset.toFinset_card_le _
      _ ≤ (X ^ s - 1 : K[X]).natDegree := card_roots' _
      _ = s := hpoly_deg
  have hcard_lt : U.card < (Finset.Icc 1 (s + 1)).card := by
    rw [Nat.card_Icc]
    omega
  obtain ⟨k₁, hk₁, k₂, hk₂, hne, haeq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to (f := aOf) hcard_lt fun k hk ↦ by
      simp only [U, Finset.mem_coe, Multiset.mem_toFinset, mem_roots hpoly0, IsRoot.def, eval_sub,
        eval_pow, eval_X, eval_one, sub_eq_zero]
      exact (hspec (Finset.mem_Icc.mp hk).1).1
  wlog hlt : k₁ < k₂ generalizing k₁ k₂
  · exact this k₂ hk₂ k₁ hk₁ hne.symm haeq.symm (by omega)
  obtain ⟨ha₁_pow, hg₁⟩ := hspec (Finset.mem_Icc.mp hk₁).1
  obtain ⟨_, hg₂⟩ := hspec (Finset.mem_Icc.mp hk₂).1
  have ha₁_ne : aOf k₁ ≠ 0 := fun h0 ↦
    zero_ne_one (by rwa [h0, zero_pow (by omega)] at ha₁_pow)
  have hm_lt : mOf k₁ < mOf k₂ := by
    have hdeg₁ := congr_arg natDegree hg₁
    have hdeg₂ := congr_arg natDegree hg₂
    rw [natDegree_polyIterate, natDegree_comp, natDegree_polyIterate, natDegree_C_mul_X _ ha₁_ne,
      mul_one] at hdeg₁
    rw [natDegree_polyIterate, natDegree_comp, natDegree_polyIterate, ← haeq,
      natDegree_C_mul_X _ ha₁_ne, mul_one] at hdeg₂
    have hg_lt := Nat.pow_lt_pow_right
      (show 1 < g.natDegree by have := hg.two_le_natDegree; omega) hlt
    rw [hdeg₁, hdeg₂] at hg_lt
    exact (Nat.pow_lt_pow_iff_right
      (show 1 < f_tilde.natDegree by have := hft_dis.two_le_natDegree; omega)).mp hg_lt
  have hcancel : (g.polyIterate (k₂ - k₁)).comp (g.polyIterate k₁) =
      (f_tilde.polyIterate (mOf k₂ - mOf k₁)).comp (g.polyIterate k₁) := calc
    (g.polyIterate (k₂ - k₁)).comp (g.polyIterate k₁)
        = g.polyIterate k₂ := by rw [← polyIterate_add, Nat.sub_add_cancel (le_of_lt hlt)]
    _ = (f_tilde.polyIterate ((mOf k₂ - mOf k₁) + mOf k₁)).comp (C (aOf k₁) * X) := by
          rw [Nat.sub_add_cancel (le_of_lt hm_lt), hg₂, haeq]
    _ = (f_tilde.polyIterate (mOf k₂ - mOf k₁)).comp (g.polyIterate k₁) := by
          rw [polyIterate_add, comp_assoc, ← hg₁]
  have hgk₁_deg : 1 ≤ (g.polyIterate k₁).natDegree := by
    have hk₁_pos : 0 < k₁ := (Finset.mem_Icc.mp hk₁).1
    rw [natDegree_polyIterate]
    exact le_trans (by omega : 1 ≤ 2)
      (le_trans hg.two_le_natDegree (Nat.le_self_pow (by omega) _))
  have hbase := comp_left_cancel hgk₁_deg hcancel
  refine hasCommonIterate_iff.mpr ⟨v * (mOf k₂ - mOf k₁), (k₂ - k₁) * u,
    Nat.mul_pos hv (by omega), Nat.mul_pos (by omega) hu, ?_⟩
  calc f.polyIterate (v * (mOf k₂ - mOf k₁))
      = (f.polyIterate v).polyIterate (mOf k₂ - mOf k₁) := polyIterate_mul f v _
    _ = (f_tilde.polyIterate u).polyIterate (mOf k₂ - mOf k₁) := by rw [huv]
    _ = f_tilde.polyIterate ((mOf k₂ - mOf k₁) * u) := by
          rw [← polyIterate_mul, mul_comm]
    _ = (f_tilde.polyIterate (mOf k₂ - mOf k₁)).polyIterate u := polyIterate_mul _ _ u
    _ = (g.polyIterate (k₂ - k₁)).polyIterate u := by rw [hbase]
    _ = g.polyIterate ((k₂ - k₁) * u) := (polyIterate_mul g _ u).symm

/-- **Ritt's Commuting Polynomials Theorem** (J. F. Ritt, *Permutable rational functions*,
Trans. Amer. Math. Soc. **25** (1923), 399–448): over an algebraically closed field $K$ of
characteristic zero, any two commuting disintegrated polynomials $f, g \in K[X]$ share a common
iterate. -/
theorem hasCommonIterate_of_comm [Field K] [CharZero K] [IsAlgClosed K] {f g : K[X]}
    (hf : IsDisintegrated f) (hg : IsDisintegrated g) (hcomm : f.comp g = g.comp f) :
    HasCommonIterate f g := by
  set d := f.natDegree
  have hd : 2 ≤ d := hf.two_le_natDegree
  let c : K := -f.coeff (d - 1) / (f.leadingCoeff * (d : K))
  let τ : K[X] := C 1 * X + C c
  let τInv : K[X] := C 1 * X + C (-c)
  have hτ_inv : τ.comp τInv = X := by
    dsimp [τ, τInv]
    rw [linear_comp_linear_aux]
    simp
  have hτInv_τ : τInv.comp τ = X := by
    dsimp [τ, τInv]
    rw [linear_comp_linear_aux]
    simp
  let f₁ : K[X] := τInv.comp (f.comp τ)
  let g₁ : K[X] := τInv.comp (g.comp τ)
  have hconj_of : ∀ p : K[X], p.IsLinearlyConjugate (τInv.comp (p.comp τ)) := fun p ↦
    isLinearlyConjugate_iff_exists.mpr ⟨1, -c, isUnit_one, by
      change τInv.comp p = (τInv.comp (p.comp τ)).comp τInv
      rw [comp_assoc, comp_assoc p, hτ_inv, comp_X]⟩
  have hcomm₁ : f₁.comp g₁ = g₁.comp f₁ := calc
    f₁.comp g₁ = τInv.comp (f.comp ((τ.comp τInv).comp (g.comp τ))) := by
      simp only [f₁, g₁, comp_assoc]
    _ = τInv.comp ((g.comp f).comp τ) := by rw [hτ_inv, X_comp, ← comp_assoc f, hcomm]
    _ = g₁.comp f₁ := by
      simp only [f₁, g₁, comp_assoc]
      rw [← comp_assoc τ τInv, hτ_inv, X_comp]
  have hf₁_sub : f₁.coeff (f₁.natDegree - 1) = 0 := by
    rw [(hconj_of f).natDegree_eq.symm]
    have hτInv_comp : f₁ = f.comp τ + C (-c) := by
      simp only [f₁, τInv, add_comp, C_comp, X_comp, map_one, one_mul]
    rw [hτInv_comp, coeff_add, coeff_C_of_ne_zero (by omega), add_zero,
      coeff_comp_linear_sub_one f c one_ne_zero hd]
    change f.leadingCoeff * (d : K) * 1 ^ (d - 1) * c + f.coeff (d - 1) * 1 ^ (d - 1) = 0
    have hflc : f.leadingCoeff ≠ 0 :=
      leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt (n := 0) (by omega))
    have hd0 : (d : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp only [c]
    field_simp [hflc, hd0]
    ring
  have hcommon := hasCommonIterate_of_comm_centered
    (hf.of_isLinearlyConjugate (hconj_of f)) (hg.of_isLinearlyConjugate (hconj_of g))
    hcomm₁ hf₁_sub
  rcases hasCommonIterate_iff.mp hcommon with ⟨m, n, hm, hn, hiter⟩
  have hconj_iter : ∀ (p : K[X]) (k : ℕ),
      (τInv.comp (p.comp τ)).polyIterate k = τInv.comp ((p.polyIterate k).comp τ) := fun p k ↦ by
    induction k with
    | zero => simp only [polyIterate_zero, X_comp, hτInv_τ]
    | succ k ih =>
      rw [polyIterate_succ, polyIterate_succ, ih]
      simp only [comp_assoc]
      rw [← comp_assoc τ τInv, hτ_inv, X_comp]
  rw [hconj_iter f m, hconj_iter g n] at hiter
  have hunwrap : ∀ p : K[X], τ.comp ((τInv.comp (p.comp τ)).comp τInv) = p := fun p ↦ by
    rw [← comp_assoc τ, ← comp_assoc τ, hτ_inv, X_comp, comp_assoc, hτ_inv, comp_X]
  refine hasCommonIterate_iff.mpr ⟨m, n, hm, hn, ?_⟩
  have h2 := congr_arg (fun q ↦ τ.comp (q.comp τInv)) hiter
  rwa [hunwrap, hunwrap] at h2

/-- Over an algebraically closed field $K$ of characteristic zero, every positive iterate
$f^{[n]}$ ($n \ge 1$) of a disintegrated polynomial $f \in K[X]$ is disintegrated. -/
theorem IsDisintegrated.polyIterate [Field K] [CharZero K] [IsAlgClosed K] {f : K[X]}
    (hf : IsDisintegrated f) {n : ℕ} (hn : 1 ≤ n) : IsDisintegrated (f.polyIterate n) := by
  have hdeg : 2 ≤ (f.polyIterate n).natDegree := by
    rw [natDegree_polyIterate]
    exact le_trans hf.two_le_natDegree (Nat.le_self_pow (by omega) _)
  have hconj_comm : ∀ {P R₁ R₂ : K[X]},
      (f.polyIterate n).IsLinearlyConjugate P →
      R₁.natDegree = 3 → R₂.natDegree = 5 →
      P.comp R₁ = R₁.comp P → P.comp R₂ = R₂.comp P → False := by
    intro P R₁ R₂ hconj hdeg1 hdeg2 hc1 hc2
    rcases isLinearlyConjugate_iff_exists.mp hconj with ⟨a, b, ha, hLP⟩
    have ha0 : a ≠ 0 := ha.ne_zero
    let L : K[X] := C a * X + C b
    let Linv : K[X] := C a⁻¹ * X + C (-(a⁻¹ * b))
    have hLL : L.comp Linv = X := by
      dsimp [L, Linv]
      rw [linear_comp_linear_aux, mul_inv_cancel₀ ha0, map_one, one_mul,
        mul_neg, ← mul_assoc, mul_inv_cancel₀ ha0, one_mul, neg_add_cancel, map_zero, add_zero]
    have hLinvL : Linv.comp L = X := by
      dsimp [L, Linv]
      rw [linear_comp_linear_aux, inv_mul_cancel₀ ha0, map_one, one_mul, add_neg_cancel, map_zero,
        add_zero]
    have hpull : ∀ {R₀ : K[X]}, P.comp R₀ = R₀.comp P →
        (f.polyIterate n).comp ((Linv.comp R₀).comp L) =
          ((Linv.comp R₀).comp L).comp (f.polyIterate n) := by
      intro R₀ hcR
      have hfn : f.polyIterate n = (Linv.comp P).comp L := by
        calc f.polyIterate n = (Linv.comp L).comp (f.polyIterate n) := by rw [hLinvL, X_comp]
          _ = Linv.comp (P.comp L) := by rw [comp_assoc, hLP]
          _ = (Linv.comp P).comp L := (comp_assoc Linv P L).symm
      rw [hfn]
      simp only [comp_assoc]
      rw [← comp_assoc L Linv, hLL, X_comp, ← comp_assoc P R₀, hcR, comp_assoc,
        ← comp_assoc L Linv, hLL, X_comp]
    let Q₁ : K[X] := (Linv.comp R₁).comp L
    let Q₂ : K[X] := (Linv.comp R₂).comp L
    have hQ₁_deg : Q₁.natDegree = 3 := by
      dsimp [Q₁]
      rw [natDegree_comp, natDegree_comp, natDegree_linear_of_ne_zero (inv_ne_zero ha0),
        natDegree_linear_of_ne_zero ha0, hdeg1, one_mul, mul_one]
    have hQ₂_deg : Q₂.natDegree = 5 := by
      dsimp [Q₂]
      rw [natDegree_comp, natDegree_comp, natDegree_linear_of_ne_zero (inv_ne_zero ha0),
        natDegree_linear_of_ne_zero ha0, hdeg2, one_mul, mul_one]
    obtain ⟨m₁, hm₁⟩ := exists_natDegree_eq_minCommonIterateDeg_pow hf
      (by omega : 1 ≤ Q₁.natDegree) (by omega : 0 < n) (hpull hc1)
    obtain ⟨m₂, hm₂⟩ := exists_natDegree_eq_minCommonIterateDeg_pow hf
      (by omega : 1 ≤ Q₂.natDegree) (by omega : 0 < n) (hpull hc2)
    rw [hQ₁_deg] at hm₁
    rw [hQ₂_deg] at hm₂
    have hδ2 : 2 ≤ minCommonIterateDeg f := two_le_minCommonIterateDeg hf.two_le_natDegree
    have hm₁_one : m₁ = 1 := by
      rcases m₁ with _ | _ | m₁
      · rw [pow_zero] at hm₁; omega
      · rfl
      · have hge : 4 ≤ minCommonIterateDeg f ^ (m₁ + 2) := calc
          4 = 2 ^ 2 := by decide
          _ ≤ minCommonIterateDeg f ^ 2 := Nat.pow_le_pow_left hδ2 2
          _ ≤ minCommonIterateDeg f ^ (m₁ + 2) :=
              Nat.pow_le_pow_right (by omega) (by omega)
        rw [← hm₁] at hge
        omega
    rw [hm₁_one, pow_one] at hm₁
    rw [← hm₁] at hm₂
    rcases m₂ with _ | _ | m₂
    · rw [pow_zero] at hm₂; omega
    · rw [pow_one] at hm₂; omega
    · have hge : 9 ≤ 3 ^ (m₂ + 2) := calc
        9 = 3 ^ 2 := by decide
        _ ≤ 3 ^ (m₂ + 2) := Nat.pow_le_pow_right (by decide) (by omega)
      rw [← hm₂] at hge
      omega
  refine isDisintegrated_iff.mpr ⟨hdeg, ?_, ?_, ?_⟩
  · intro hc
    exact hconj_comm (R₁ := X ^ 3) (R₂ := X ^ 5) hc
      (natDegree_X_pow 3) (natDegree_X_pow 5)
      (by simp only [pow_comp, X_comp, ← pow_mul, mul_comm])
      (by simp only [pow_comp, X_comp, ← pow_mul, mul_comm])
  · intro hc
    exact hconj_comm (R₁ := Chebyshev.C K (3 : ℕ)) (R₂ := Chebyshev.C K (5 : ℕ)) hc
      (natDegree_chebyshev_C (by decide)) (natDegree_chebyshev_C (by decide))
      (by rw [← Chebyshev.C_mul, ← Chebyshev.C_mul, mul_comm])
      (by rw [← Chebyshev.C_mul, ← Chebyshev.C_mul, mul_comm])
  · intro hc
    have hodd : ∀ k : ℕ, Odd k →
        (-Chebyshev.C K (f.polyIterate n).natDegree).comp (Chebyshev.C K k) =
          (Chebyshev.C K k).comp (-Chebyshev.C K (f.polyIterate n).natDegree) := by
      intro k hk
      have hneg : (Chebyshev.C K k).comp (-Chebyshev.C K (f.polyIterate n).natDegree) =
          -(Chebyshev.C K k).comp (Chebyshev.C K (f.polyIterate n).natDegree) := by
        rw [show -Chebyshev.C K (f.polyIterate n).natDegree =
              (-X).comp (Chebyshev.C K (f.polyIterate n).natDegree) by simp,
          ← comp_assoc, chebyshev_C_comp_neg_X, hk.neg_one_pow, neg_one_mul, neg_comp]
      rw [hneg, neg_comp, ← Chebyshev.C_mul, ← Chebyshev.C_mul, mul_comm]
    exact hconj_comm (R₁ := Chebyshev.C K (3 : ℕ)) (R₂ := Chebyshev.C K (5 : ℕ)) hc
      (natDegree_chebyshev_C (by decide)) (natDegree_chebyshev_C (by decide))
      (hodd 3 (by decide)) (hodd 5 (by decide))

/-- Over an algebraically closed field $K$ of characteristic zero, every minimal common-iterate
representative $\tilde{f}$ of a disintegrated polynomial $f \in K[X]$ is disintegrated. -/
theorem IsMinimalCommonIterate.isDisintegrated [Field K] [CharZero K] [IsAlgClosed K]
    {g f : K[X]} (h : IsMinimalCommonIterate g f) (hf : IsDisintegrated f) :
    IsDisintegrated g := by
  rcases hasCommonIterate_iff.mp h.hasCommonIterate with ⟨m, n, hm, hn, heq⟩
  exact IsDisintegrated.of_polyIterate hm (heq.symm ▸ hf.polyIterate hn)

end DecompositionAndRitt

section StandardLeanAxiomsBaseAndSharpness

variable {K : Type*} [Field K]

/-- **Base Case (under standard Lean axioms)** ($f(X) = X^2 + 1$): over any field $K$, the quadratic
  polynomial
$f(X) = X^2 + 1$ satisfies $\mathrm{minCommonIterateDeg}(f) = 2$. -/
theorem minCommonIterateDeg_X_sq_add_one :
    minCommonIterateDeg (X ^ 2 + 1 : K[X]) = 2 := by
  have hdeg : (X ^ 2 + 1 : K[X]).natDegree = 2 := by
    rw [← C_1, natDegree_add_C, natDegree_X_pow]
  exact le_antisymm
    ((minCommonIterateDeg_le_natDegree (by omega)).trans (le_of_eq hdeg))
    (two_le_minCommonIterateDeg (by omega))

/-- **Base Case (under standard Lean axioms)** (odd cubic symmetry): over any field $K$, for the
  cubic
$f(X) = X^3 + X$, the negated cubic $Q(X) = -X^3 - X = f^{[1]} \circ (-X)$ commutes with the second
iterate $f^{[2]}$ via the involution $L(X) = -X$ commuting with $f$. -/
theorem comm_neg_X_cube_add_X_polyIterate_two :
    ((X ^ 3 + X : K[X]).polyIterate 2).comp (-X ^ 3 - X) =
      (-X ^ 3 - X : K[X]).comp ((X ^ 3 + X).polyIterate 2) ∧
    (-X ^ 3 - X : K[X]) = ((X ^ 3 + X).polyIterate 1).comp (C (-1) * X + C 0) := by
  refine ⟨?_, ?_⟩
  · simp only [polyIterate_two, add_comp, sub_comp, neg_comp, pow_comp, X_comp]
    ring
  · simp only [polyIterate_one, map_zero, add_zero, map_neg, map_one, neg_one_mul,
      add_comp, pow_comp, X_comp]
    ring

private lemma not_polyIterate_eq_twist [CharZero K] {ι : K} (hι_sq : ι ^ 2 = -1)
    (g : K[X]) {k : ℕ} (hk : 2 ≤ k) :
    g.polyIterate k ≠ C ι * (X ^ 7 + X ^ 3 : K[X]).polyIterate 2 := by
  intro heq
  have hι0 : ι ≠ 0 := by rintro rfl; norm_num at hι_sq
  let Q : K[X] := X ^ 7 + X ^ 3
  have hQ_deg : Q.natDegree = 7 := by
    dsimp [Q]; rw [natDegree_add_eq_left_of_natDegree_lt] <;> simp
  let f : K[X] := C ι * Q.polyIterate 2
  have hf_deg : f.natDegree = 49 := by
    dsimp [f]; rw [natDegree_C_mul hι0, natDegree_polyIterate, hQ_deg]; norm_num
  change g.polyIterate k = f at heq
  have hgk_deg : g.natDegree ^ k = 49 := by
    have hd := congr_arg natDegree heq
    rwa [natDegree_polyIterate, hf_deg] at hd
  have hg2 : 2 ≤ g.natDegree := by
    by_contra! hlt
    have hle : g.natDegree ^ k ≤ 1 :=
      (Nat.pow_le_pow_left (by omega : g.natDegree ≤ 1) k).trans (by simp)
    omega
  have hk2 : k = 2 ∧ g.natDegree = 7 := by
    rcases eq_or_lt_of_le hk with rfl | hk3
    · refine ⟨rfl, ?_⟩
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt7 | hgt7
      · have hle : g.natDegree ^ 2 ≤ 6 ^ 2 := Nat.pow_le_pow_left (by omega) 2
        omega
      · have hge : 8 ^ 2 ≤ g.natDegree ^ 2 := Nat.pow_le_pow_left (by omega) 2
        omega
    · exfalso
      rcases eq_or_lt_of_le hg2 with hg_eq2 | hg_gt2
      · rw [← hg_eq2] at hgk_deg
        have hdvd : 2 ∣ 49 := by rw [← hgk_deg]; exact dvd_pow_self 2 (by omega)
        omega
      · rcases eq_or_lt_of_le (show 3 ≤ g.natDegree by omega) with hg_eq3 | hg_ge4
        · rw [← hg_eq3] at hgk_deg
          have hdvd : 3 ∣ 49 := by rw [← hgk_deg]; exact dvd_pow_self 3 (by omega)
          omega
        · have hge4 : 4 ^ 3 ≤ g.natDegree ^ k :=
            (Nat.pow_le_pow_left (by omega : 4 ≤ g.natDegree) 3).trans
              (Nat.pow_le_pow_right (by omega) (by omega))
          omega
  rcases hk2 with ⟨rfl, hg_deg⟩
  rw [polyIterate_two] at heq
  have hg0 : g ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by omega)
  set c := g.leadingCoeff
  have hc0 : c ≠ 0 := leadingCoeff_ne_zero.mpr hg0
  have hQ_lc : Q.leadingCoeff = 1 := by
    rw [leadingCoeff, hQ_deg]; dsimp [Q]; simp only [coeff_X_pow]; norm_num
  have hc8 : c ^ 8 = ι := by
    have hlc := congr_arg leadingCoeff heq
    have hflc : f.leadingCoeff = ι := by
      dsimp [f]
      rw [leadingCoeff_mul, leadingCoeff_C, leadingCoeff_polyIterate, hQ_lc, one_pow, mul_one]
    rw [leadingCoeff_comp (by omega), hg_deg, hflc] at hlc
    calc c ^ 8 = c * c ^ 7 := by ring
      _ = ι := hlc
  have hg_split : g = g.eraseLead + C c * X ^ 7 := by
    simpa [hg_deg, c] using (eraseLead_add_C_mul_X_pow g).symm
  let g₀ : K[X] := C c * Q
  have hg₀_deg : g₀.natDegree = 7 := by rw [natDegree_C_mul hc0, hQ_deg]
  have hg₀_lc : g₀.leadingCoeff = c := by
    dsimp [g₀]
    rw [leadingCoeff_mul, leadingCoeff_C, hQ_lc, mul_one]
  let Δ : K[X] := g - g₀
  have hΔ_le6 : Δ.natDegree ≤ 6 := by
    have hsplit_g₀ : g₀ = C c * X ^ 7 + C c * X ^ 3 := by dsimp [g₀, Q]; ring
    have hΔ_eq : Δ = g.eraseLead - C c * X ^ 3 := by
      calc Δ = (g.eraseLead + C c * X ^ 7) - g₀ := by dsimp [Δ]; rw [← hg_split]
        _ = g.eraseLead - C c * X ^ 3 := by rw [hsplit_g₀]; ring
    rw [hΔ_eq]
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · by_cases he0 : g.eraseLead = 0
      · simp [he0]
      · have hlt := (eraseLead_natDegree_lt_or_eraseLead_eq_zero g).resolve_right he0
        omega
    · exact (natDegree_C_mul_le c (X ^ 3)).trans (by simp)
  have hΔ_zero : Δ = 0 := by
    by_contra hΔ0
    set d₀ := Δ.natDegree
    have hg_sum : Δ + g₀ = g := sub_add_cancel g g₀
    have he_deg_lt : (g.eraseLead.comp g).natDegree < 42 + d₀ := by
      rcases Nat.eq_zero_or_pos d₀ with hd₀0 | hd₀_pos
      · set b₀ := Δ.coeff 0
        have hΔC : Δ = C b₀ := eq_C_of_natDegree_eq_zero hd₀0
        have hg_eq : g = (C c * X ^ 3 + C b₀) + C c * X ^ 7 := by
          calc g = Δ + g₀ := hg_sum.symm
            _ = (C c * X ^ 3 + C b₀) + C c * X ^ 7 := by rw [hΔC]; dsimp [g₀, Q]; ring
        have he_eq : g.eraseLead = C c * X ^ 3 + C b₀ :=
          add_right_cancel (hg_split.symm.trans hg_eq)
        rw [he_eq, natDegree_comp, natDegree_add_C, natDegree_C_mul_X_pow 3 c hc0, hg_deg]
        omega
      · by_cases he0 : g.eraseLead = 0
        · rw [he0, zero_comp, natDegree_zero]; omega
        · have hlt7 := (eraseLead_natDegree_lt_or_eraseLead_eq_zero g).resolve_right he0
          rw [natDegree_comp, hg_deg]
          omega
    have hcoeff_m : f.coeff (42 + d₀) = c * (g ^ 7).coeff (42 + d₀) := by
      have hsplit : g.comp g = g.eraseLead.comp g + C c * g ^ 7 := by
        conv_lhs => arg 1; rw [hg_split]
        rw [add_comp, mul_comp, C_comp, pow_comp, X_comp]
      rw [← heq, hsplit, coeff_add, coeff_eq_zero_of_natDegree_lt he_deg_lt, zero_add, coeff_C_mul]
    have hg7_m : (g ^ 7).coeff (42 + d₀) =
        (g₀ ^ 7).coeff (42 + d₀) + 7 * c ^ 6 * Δ.leadingCoeff := by
      rw [← hg_sum, add_pow, finsetSum_coeff]
      have hrange : (Finset.range 8 : Finset ℕ) = ({0, 1} : Finset ℕ) ∪ Finset.Icc 2 7 := by
        decide
      have hdisj : Disjoint ({0, 1} : Finset ℕ) (Finset.Icc 2 7) := by decide
      rw [hrange, Finset.sum_union hdisj, Finset.sum_pair zero_ne_one]
      have htail : ∑ i ∈ Finset.Icc 2 7,
          (Δ ^ i * g₀ ^ (7 - i) * ((7 : ℕ).choose i : K[X])).coeff (42 + d₀) = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        obtain ⟨hi2, hi7⟩ := Finset.mem_Icc.mp hi
        have hdeg_lt : (Δ ^ i * g₀ ^ (7 - i) * ((7 : ℕ).choose i : K[X])).natDegree <
            42 + d₀ := by
          have h1 := natDegree_mul_le (p := Δ ^ i * g₀ ^ (7 - i)) (q := ((7 : ℕ).choose i : K[X]))
          have h2 := natDegree_mul_le (p := Δ ^ i) (q := g₀ ^ (7 - i))
          rw [natDegree_natCast, add_zero] at h1
          rw [natDegree_pow, natDegree_pow, hg₀_deg] at h2
          have h2' : (Δ ^ i * g₀ ^ (7 - i)).natDegree ≤ i * d₀ + (7 - i) * 7 := h2
          fin_cases hi <;> omega
        exact coeff_eq_zero_of_natDegree_lt hdeg_lt
      rw [htail, add_zero]
      simp only [pow_zero, one_mul, Nat.choose_zero_right, Nat.cast_one, mul_one,
        pow_one, Nat.choose_one_right, Nat.cast_ofNat, show 7 - 0 = 7 from rfl,
        show 7 - 1 = 6 from rfl]
      congr 1
      have hterm_deg : (Δ * g₀ ^ 6 * (7 : K[X])).natDegree = 42 + d₀ := by
        rw [show (7 : K[X]) = C 7 from (C_ofNat 7).symm, mul_comm _ (C 7),
          natDegree_C_mul (Nat.cast_ne_zero.mpr (by decide : (7 : ℕ) ≠ 0)),
          natDegree_mul hΔ0 (pow_ne_zero 6 (ne_zero_of_natDegree_gt (n := 0) (by omega))),
          natDegree_pow, hg₀_deg]
        omega
      rw [← hterm_deg, coeff_natDegree, show (7 : K[X]) = C 7 from (C_ofNat 7).symm,
        leadingCoeff_mul, leadingCoeff_mul, leadingCoeff_pow, hg₀_lc, leadingCoeff_C]
      ring
    have hcg₀_m : f.coeff (42 + d₀) = c * (g₀ ^ 7).coeff (42 + d₀) := by
      have hcg₀ : C c * g₀ ^ 7 = C ι * Q ^ 7 := by
        dsimp [g₀]
        rw [mul_pow, ← C_pow, ← mul_assoc, ← C_mul, show c * c ^ 7 = c ^ 8 by ring, hc8]
      have hfQ : f = C ι * Q ^ 7 + C ι * Q ^ 3 := by
        dsimp [f]; rw [polyIterate_two]; dsimp [Q]; simp only [add_comp, pow_comp, X_comp, mul_add]
      rw [hfQ, coeff_add, ← coeff_C_mul, hcg₀,
        coeff_eq_zero_of_natDegree_lt (p := C ι * Q ^ 3) (by
          refine (natDegree_C_mul_le ι (Q ^ 3)).trans_lt ?_
          rw [natDegree_pow, hQ_deg]; omega),
        add_zero]
    rw [hg7_m, mul_add, ← hcg₀_m] at hcoeff_m
    have hzero_prod : c * (7 * c ^ 6 * Δ.leadingCoeff) = 0 := by linear_combination -hcoeff_m
    exact (mul_ne_zero hc0 (mul_ne_zero
      (mul_ne_zero (Nat.cast_ne_zero.mpr (by decide : (7 : ℕ) ≠ 0)) (pow_ne_zero 6 hc0))
      (leadingCoeff_ne_zero.mpr hΔ0))) hzero_prod
  have hg_eq : g = C c * Q := sub_eq_zero.mp hΔ_zero
  have hgg : g.comp g = C ι * Q ^ 7 + C (c ^ 4) * Q ^ 3 := by
    rw [hg_eq]
    have hQcomp : Q.comp (C c * Q) = C (c ^ 7) * Q ^ 7 + C (c ^ 3) * Q ^ 3 := by
      dsimp [Q]
      simp only [add_comp, pow_comp, X_comp, mul_pow, ← C_pow]
    rw [mul_comp, C_comp, hQcomp, mul_add, ← mul_assoc, ← mul_assoc, ← C_mul, ← C_mul,
      show c * c ^ 7 = c ^ 8 by ring, hc8, show c * c ^ 3 = c ^ 4 by ring]
  have hfQ : f = C ι * Q ^ 7 + C ι * Q ^ 3 := by
    dsimp [f]; rw [polyIterate_two]; dsimp [Q]; simp only [add_comp, pow_comp, X_comp, mul_add]
  have hdiff : C (c ^ 4 - ι) * Q ^ 3 = 0 := by
    calc C (c ^ 4 - ι) * Q ^ 3
        = (C ι * Q ^ 7 + C (c ^ 4) * Q ^ 3) - (C ι * Q ^ 7 + C ι * Q ^ 3) := by
          rw [C_sub]; ring
      _ = g.comp g - f := by rw [← hgg, ← hfQ]
      _ = 0 := sub_eq_zero.mpr heq
  have hQ3_ne : Q ^ 3 ≠ 0 := pow_ne_zero 3 (ne_zero_of_natDegree_gt (n := 0) (by omega))
  have hc4_eq : c ^ 4 = ι :=
    sub_eq_zero.mp (C_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hQ3_ne))
  have hι_eq_neg1 : ι = -1 := by
    calc ι = c ^ 8 := hc8.symm
      _ = (c ^ 4) ^ 2 := by ring
      _ = ι ^ 2 := by rw [hc4_eq]
      _ = -1 := hι_sq
  rw [hι_eq_neg1] at hι_sq
  exact two_ne_zero (show (2 : K) = 0 by linear_combination hι_sq)

/-- **Twist Sharpness Theorem (under standard Lean axioms)**: over any algebraically closed field
  $K$ of characteristic
zero, let $Q(X) = X^7 + X^3 \in K[X]$ and choose $i \in K$ with $i^2 = -1$. Setting
$f(X) := C(i) Q^{[2]}(X)$ ($\mathrm{natDegree}(f) = 49$) yields a disintegrated polynomial $f$
satisfying $f^{[4]} = Q^{[8]}$ (hence $Q$ shares a common iterate with $f$ and commutes with
$f^{[4]}$), yet $f$ is **not** a $k$-th iterate $g^{[k]}$ for any $g \in K[X]$ and any $k \ge 2$.
In particular, $\tilde{f}$ in `PaperLib.Polynomial.exists_commuting_iterate_decomposition` must be
chosen among common-iterate representatives (`PaperLib.Polynomial.HasCommonIterate`) rather than
iterate-roots ($g^{[k]} = f$). -/
theorem exists_disintegrated_comm_polyIterate_not_polyIterate_two [CharZero K] [IsAlgClosed K] :
    ∃ f Q : K[X], IsDisintegrated f ∧ IsDisintegrated Q ∧
      f.natDegree = 49 ∧ Q.natDegree = 7 ∧
      f.polyIterate 4 = Q.polyIterate 8 ∧
      (f.polyIterate 4).comp Q = Q.comp (f.polyIterate 4) ∧
      ∀ (g : K[X]) (k : ℕ), 2 ≤ k → g.polyIterate k ≠ f := by
  obtain ⟨ι, hι_sq⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : K) two_pos
  have hι0 : ι ≠ 0 := by rintro rfl; norm_num at hι_sq
  have hι4 : ι ^ 4 = 1 := by
    calc ι ^ 4 = (ι ^ 2) ^ 2 := by ring
      _ = (-1) ^ 2 := by rw [hι_sq]
      _ = 1 := by ring
  let Q : K[X] := X ^ 7 + X ^ 3
  have hQ_dis : IsDisintegrated Q := isDisintegrated_X_pow_seven_add_X_cube
  have hQ_deg : Q.natDegree = 7 := by
    dsimp [Q]; rw [natDegree_add_eq_left_of_natDegree_lt] <;> simp
  have hQ_odd : Q.comp (-X) = -Q := by
    dsimp [Q]; simp only [add_comp, pow_comp, X_comp]; ring
  have hQ_scale : Q.comp (C ι * X) = -C ι * Q := by
    dsimp [Q]
    simp only [add_comp, pow_comp, X_comp, mul_pow, ← C_pow]
    have hι3 : ι ^ 3 = -ι := by
      calc ι ^ 3 = ι ^ 2 * ι := by ring
        _ = -ι := by rw [hι_sq, neg_one_mul]
    have hι7 : ι ^ 7 = -ι := by
      calc ι ^ 7 = ι ^ 4 * ι ^ 3 := by ring
        _ = -ι := by rw [hι4, one_mul, hι3]
    rw [hι7, hι3]
    simp only [map_neg]
    ring
  have hQ2_odd : (Q.polyIterate 2).comp (-X) = -(Q.polyIterate 2) := by
    calc (Q.polyIterate 2).comp (-X)
        = Q.comp (Q.comp (-X)) := by rw [polyIterate_two, comp_assoc]
      _ = Q.comp ((-X).comp Q) := by rw [hQ_odd, show -Q = (-X).comp Q by simp]
      _ = -(Q.polyIterate 2) := by rw [← comp_assoc, hQ_odd, neg_comp, ← polyIterate_two]
  have hQ2_scale : (Q.polyIterate 2).comp (C ι * X) = C ι * Q.polyIterate 2 := by
    calc (Q.polyIterate 2).comp (C ι * X)
        = Q.comp (Q.comp (C ι * X)) := by rw [polyIterate_two, comp_assoc]
      _ = Q.comp ((-X).comp ((C ι * X).comp Q)) := by
          rw [hQ_scale, show -C ι * Q = (-X).comp ((C ι * X).comp Q) by simp]
      _ = (-Q).comp ((C ι * X).comp Q) := by rw [← comp_assoc Q (-X), hQ_odd]
      _ = -(Q.comp (C ι * X)).comp Q := by rw [neg_comp, comp_assoc]
      _ = -(-C ι * Q).comp Q := by rw [hQ_scale]
      _ = C ι * Q.polyIterate 2 := by
          rw [mul_comp, neg_comp, C_comp, neg_mul, neg_neg, ← polyIterate_two]
  let f : K[X] := C ι * Q.polyIterate 2
  have hf_deg : f.natDegree = 49 := by
    dsimp [f]; rw [natDegree_C_mul hι0, natDegree_polyIterate, hQ_deg]; norm_num
  have hf2 : f.polyIterate 2 = -(Q.polyIterate 4) := by
    calc f.polyIterate 2
        = C ι * ((Q.polyIterate 2).comp ((C ι * X).comp (Q.polyIterate 2))) := by
          dsimp [f]
          rw [polyIterate_two, mul_comp, C_comp,
            show C ι * Q.polyIterate 2 = (C ι * X).comp (Q.polyIterate 2) by simp]
      _ = C ι * ((C ι * Q.polyIterate 2).comp (Q.polyIterate 2)) := by
          rw [← comp_assoc (Q.polyIterate 2) (C ι * X), hQ2_scale]
      _ = C (ι ^ 2) * Q.polyIterate 4 := by
          rw [mul_comp, C_comp, ← mul_assoc, ← C_mul, ← sq, ← polyIterate_add]
      _ = -(Q.polyIterate 4) := by rw [hι_sq, map_neg, map_one, neg_one_mul]
  have hf4 : f.polyIterate 4 = Q.polyIterate 8 := by
    have hQ4_odd : (Q.polyIterate 4).comp (-X) = -(Q.polyIterate 4) := by
      calc (Q.polyIterate 4).comp (-X)
          = (Q.polyIterate 2).comp ((Q.polyIterate 2).comp (-X)) := by
            rw [show (4 : ℕ) = 2 * 2 from rfl, polyIterate_mul, polyIterate_two, comp_assoc]
        _ = (Q.polyIterate 2).comp ((-X).comp (Q.polyIterate 2)) := by
            rw [hQ2_odd, show -(Q.polyIterate 2) = (-X).comp (Q.polyIterate 2) by simp]
        _ = -(Q.polyIterate 4) := by
            rw [← comp_assoc (Q.polyIterate 2) (-X), hQ2_odd, neg_comp, ← polyIterate_add]
    calc f.polyIterate 4
        = (-(Q.polyIterate 4)).polyIterate 2 := by
          rw [show (4 : ℕ) = 2 * 2 from rfl, polyIterate_mul, hf2]
      _ = -((Q.polyIterate 4).comp ((-X).comp (Q.polyIterate 4))) := by
          rw [polyIterate_two, neg_comp,
            show -(Q.polyIterate 4) = (-X).comp (Q.polyIterate 4) by simp]
      _ = Q.polyIterate 8 := by
          rw [← comp_assoc (Q.polyIterate 4) (-X), hQ4_odd, neg_comp, neg_neg, ← polyIterate_add]
  have hQ8_dis : IsDisintegrated (Q.polyIterate 8) := by
    have hQ_gap : Q.coeff (Q.natDegree - 4) ≠ 0 := by
      rw [hQ_deg]; dsimp [Q]; simp only [coeff_X_pow]; norm_num
    have hQ_zero : ∀ k, Q.natDegree - 4 < k → k < Q.natDegree → Q.coeff k = 0 := by
      intro k hk1 hk2
      rw [hQ_deg] at hk1 hk2
      dsimp [Q]; simp only [coeff_X_pow]
      have hk7 : k ≠ 7 := by omega
      have hk3 : k ≠ 3 := by omega
      simp [hk7, hk3]
    obtain ⟨h8_gap, h8_zero⟩ := polyIterate_gap (by omega : 2 ≤ Q.natDegree)
      (by decide : 2 ≤ 4) (by omega : 4 ≤ Q.natDegree) hQ_gap hQ_zero 8 (by decide)
    set D8 := (Q.polyIterate 8).natDegree
    have hQpow8 : Q.natDegree ^ 8 = D8 := (natDegree_polyIterate Q 8).symm
    have hD8_eq : D8 = 7 ^ 8 := by rw [← hQpow8, hQ_deg]
    have hD8_ge : 8 ≤ D8 := by rw [hD8_eq]; decide
    rw [hQpow8] at h8_gap h8_zero
    have h8_sub1 : (Q.polyIterate 8).coeff (D8 - 1) = 0 := h8_zero (D8 - 1) (by omega) (by omega)
    have h8_sub2 : (Q.polyIterate 8).coeff (D8 - 2) = 0 := h8_zero (D8 - 2) (by omega) (by omega)
    have h8_sub4 : (Q.polyIterate 8).coeff (D8 - 4) ≠ 0 := h8_gap
    have h_no_conj : ∀ {P : K[X]}, P.natDegree = D8 → P.leadingCoeff ≠ 0 →
        P.coeff (D8 - 1) = 0 → (P.coeff (D8 - 2) = 0 → P.coeff (D8 - 4) = 0) →
        ¬ (Q.polyIterate 8).IsLinearlyConjugate P := by
      intro P hPdeg hPlc hP1 hP24 hconj
      rcases isLinearlyConjugate_iff_exists.mp hconj with ⟨a, b, ha, heq⟩
      have ha0 : a ≠ 0 := ha.ne_zero
      have hlhs : (C a * X + C b).comp (Q.polyIterate 8) = C a * (Q.polyIterate 8) + C b := by
        simp only [add_comp, mul_comp, C_comp, X_comp]
      have hb0 : b = 0 := by
        have hc1 := congr_arg (fun p : K[X] ↦ p.coeff (D8 - 1)) (hlhs.symm.trans heq)
        rw [coeff_add, coeff_C_mul, h8_sub1, mul_zero, coeff_C_of_ne_zero (by omega),
          add_zero] at hc1
        have hrhs1 := coeff_comp_linear_sub_one P b ha0 (by omega)
        rw [hPdeg, hP1, zero_mul, add_zero] at hrhs1
        rw [hrhs1] at hc1
        exact (mul_eq_zero.mp hc1.symm).resolve_left
          (mul_ne_zero (mul_ne_zero hPlc (Nat.cast_ne_zero.mpr (by omega)))
            (pow_ne_zero (D8 - 1) ha0))
      rw [hb0, map_zero, add_zero] at heq hlhs
      rw [add_zero] at hlhs
      have heq' : C a * Q.polyIterate 8 = P.comp (C a * X) := hlhs.symm.trans heq
      have hc2 := congr_arg (fun p : K[X] ↦ p.coeff (D8 - 2)) heq'
      rw [coeff_C_mul, h8_sub2, mul_zero, comp_C_mul_X_coeff] at hc2
      have hP2_0 : P.coeff (D8 - 2) = 0 :=
        (mul_eq_zero.mp hc2.symm).resolve_right (pow_ne_zero (D8 - 2) ha0)
      have hP4_0 : P.coeff (D8 - 4) = 0 := hP24 hP2_0
      have hc4 := congr_arg (fun p : K[X] ↦ p.coeff (D8 - 4)) heq'
      rw [coeff_C_mul, comp_C_mul_X_coeff, hP4_0, zero_mul] at hc4
      exact mul_ne_zero ha0 h8_sub4 hc4
    obtain ⟨hC_1, hC_2⟩ := chebyshev_C_sub_one_and_sub_two (K := K) D8 (by omega)
    rw [isDisintegrated_iff]
    refine ⟨by omega, ?_, ?_, ?_⟩
    · exact h_no_conj (natDegree_X_pow D8) (by simp)
        (by rw [coeff_X_pow, ← hQpow8]; exact ite_eq_right_iff.mpr fun h ↦ by omega)
        (fun _ ↦ by rw [coeff_X_pow, ← hQpow8]; exact ite_eq_right_iff.mpr fun h ↦ by omega)
    · refine h_no_conj (natDegree_chebyshev_C (by omega))
        (by rw [leadingCoeff_chebyshev_C (by omega)]; exact one_ne_zero) hC_1 (fun h2 ↦ ?_)
      exfalso
      rw [hC_2] at h2
      exact (Nat.cast_ne_zero.mpr (by omega : D8 ≠ 0)) (neg_eq_zero.mp h2)
    · refine h_no_conj (by rw [natDegree_neg, natDegree_chebyshev_C (by omega)])
        (by rw [leadingCoeff_neg, leadingCoeff_chebyshev_C (by omega)]
            exact neg_ne_zero.mpr one_ne_zero)
        (by rw [coeff_neg, hC_1, neg_zero]) (fun h2 ↦ ?_)
      exfalso
      rw [coeff_neg, hC_2, neg_neg] at h2
      exact (Nat.cast_ne_zero.mpr (by omega : D8 ≠ 0)) h2
  have hf_dis : IsDisintegrated f :=
    IsDisintegrated.of_polyIterate (by decide : 1 ≤ 4) (hf4.symm ▸ hQ8_dis)
  refine ⟨f, Q, hf_dis, hQ_dis, hf_deg, hQ_deg, hf4, ?_, fun g k hk ↦
    not_polyIterate_eq_twist hι_sq g hk⟩
  rw [hf4, ← comp_polyIterate_comm]

end StandardLeanAxiomsBaseAndSharpness

end PaperLib.Polynomial
