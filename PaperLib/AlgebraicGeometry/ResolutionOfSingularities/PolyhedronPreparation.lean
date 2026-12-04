/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.EquimultipleDescent

import Mathlib.RingTheory.Filtration

/-!
# Complete Diagonal and Axis Preparation for Characteristic Polyhedra

This module proves that in a complete 3-dimensional regular local ring `(S, 𝔪)` where no prime
square divides `f ∈ 𝔪 ^ m` (`2 ≤ m`), every regular system of parameters `(u, v, z)` can be
prepared in `z` (`exists_diagPrepared`, `exists_fullyPrepared`) so that `deltaInv < ⊤`, the
diagonal weighted initial form is not a pure `m`-th power `C c * (X 2 + P(X 0, X 1)) ^ m`, and
the `a = 0` vertical axis vertex `(0, leftmostB)` cannot be cleared by any shift
`z ↦ z + r * v ^ b`.
-/

@[expose] public section

universe u

open IsLocalRing MvPolynomial
open TauCeti

namespace AlgebraicGeometry

/-! ### 4. Complete Diagonal and Axis Preparation in Complete 3D Regular Local Rings -/

section CompletePreparation

variable {S : Type u} [CommRing S]

/-- A regular system of parameters `(u, v, z)` is **diagonally solvable** for `(f, m)` if
`deltaInv = n` for a positive integer `n ≥ 1` and the diagonal weighted initial form is a pure
`m`-th power `C c * (X 2 + P(X 0, X 1)) ^ m` with `P` homogeneous of degree `n`. -/
def IsDiagonalSolvable [IsRegularLocalRing S] (hdim : ringKrullDim S = 3)
    {u v z : S} (hspan : Ideal.span {u, v, z} = maximalIdeal S) (f : S) (m : ℕ) : Prop :=
  ∃ (n : ℕ) (hn : 1 ≤ n) (hdelta : deltaInv hdim hspan f m = ((n : ℚ) : WithTop ℚ))
    (P : MvPolynomial (Fin 2) (ResidueField S)) (c : ResidueField S),
    P.IsHomogeneous n ∧
    weightedInitialForm hdim hspan
      (inv_pos.mpr (Nat.cast_pos.mpr (by omega : 0 < n)))
      (inv_pos.mpr (Nat.cast_pos.mpr (by omega : 0 < n)))
      m ((le_deltaInv_iff_mem_weightedIdeal hdim hspan f m
          (Nat.cast_pos.mpr (by omega : 0 < n))).mp (le_of_eq hdelta.symm)) =
      C c * (X 2 + rename Fin.castSucc P) ^ m

/-- A regular system of parameters `(u, v, z)` is **axis-prepared** for `(f, m)` if whenever
`leftmostA = 0` and `leftmostB = b` for a positive integer `b ≥ 1`, no shift `z' = z + r * v^b`
clears all `a = 0` polyhedron points of height `≤ b`. -/
def IsAxisPrepared [IsRegularLocalRing S] (hdim : ringKrullDim S = 3)
    {u v z : S} (hspan : Ideal.span {u, v, z} = maximalIdeal S) (f : S) (m : ℕ) : Prop :=
  leftmostA hdim hspan f m = (0 : WithTop ℚ) →
    ∀ (b : ℕ) (hb : 1 ≤ b), leftmostB hdim hspan f m = ((b : ℚ) : WithTop ℚ) →
      ∀ (r : S),
        have hspan' : Ideal.span {u, v, z + r * v ^ b} = maximalIdeal S := by
          have := span_param_change_z (u := u) (v := v) (z := z) (r := r) (a := 0) (b := b)
            (by omega)
          simpa using this.trans hspan
        ∃ p ∈ polyhedronPoints hdim hspan' f m, p.1 = 0 ∧ p.2 ≤ (b : ℚ)

/-- Nakayama helper: perturbing `z` by an element of `𝔪 ^ 2` preserves
`Ideal.span {u, v, z} = 𝔪`. -/
theorem span_eq_maximalIdeal_of_sub_mem_sq [IsLocalRing S] [IsNoetherianRing S]
    {u v z z' : S} (hspan : Ideal.span {u, v, z} = maximalIdeal S)
    (hsub : z' - z ∈ maximalIdeal S ^ 2) :
    Ideal.span {u, v, z'} = maximalIdeal S := by
  have hz'_mem : z' ∈ maximalIdeal S := by
    have hz : z ∈ maximalIdeal S := hspan ▸ Ideal.subset_span (by simp)
    have h1 : z' = z + (z' - z) := by ring
    rw [h1]
    exact add_mem hz (Ideal.pow_le_self (by norm_num) hsub)
  have hle : Ideal.span {u, v, z'} ≤ maximalIdeal S := by
    rw [Ideal.span_le]
    rintro w (rfl | rfl | rfl)
    · exact hspan ▸ Ideal.subset_span (by simp)
    · exact hspan ▸ Ideal.subset_span (by simp)
    · exact hz'_mem
  refine le_antisymm hle ?_
  have hsup : maximalIdeal S ≤ Ideal.span {u, v, z'} ⊔ maximalIdeal S • maximalIdeal S := by
    have hz_mem_sup : z ∈ Ideal.span {u, v, z'} ⊔ maximalIdeal S • maximalIdeal S := by
      have hz_eq : z = z' + -(z' - z) := by ring
      rw [hz_eq, smul_eq_mul, ← pow_two]
      exact add_mem (Ideal.mem_sup_left (Ideal.subset_span (by simp)))
        (Ideal.mem_sup_right (neg_mem hsub))
    conv_lhs => rw [← hspan]
    rw [Ideal.span_le]
    rintro w (rfl | rfl | rfl)
    · exact Ideal.mem_sup_left (Ideal.subset_span (by simp))
    · exact Ideal.mem_sup_left (Ideal.subset_span (by simp))
    · exact hz_mem_sup
  have hjac : maximalIdeal S ≤ Ring.jacobson S := by
    rw [Ring.jacobson_eq_sInf_isMaximal]
    exact le_sInf fun J hJ ↦ (IsLocalRing.eq_maximalIdeal hJ).ge
  exact Submodule.le_of_le_smul_of_le_jacobson (IsNoetherian.noetherian _) hjac hsup

/-- Multiplying by `r * u^(n - k) * v^k` over a finite set of indices `k ∈ s` shifts
`weightedInitialForm` at `α = β = n⁻¹` by `X₂ ↦ X₂ - ∑_{k ∈ s} (res r k) X₀^{n-k} X₁^k`. -/
private lemma weightedInitialForm_param_change_z_finset [IsRegularLocalRing S]
    (hdim : ringKrullDim S = 3) {u v z : S} (hspan : Ideal.span {u, v, z} = maximalIdeal S)
    {n : ℕ} (hn : 1 ≤ n) (r : Fin (n + 1) → S) (s : Finset (Fin (n + 1))) (q : ℚ) {f : S}
    (hf : f ∈ weightedIdeal u v z (n : ℚ)⁻¹ (n : ℚ)⁻¹ q) :
    let h := ∑ k ∈ s, r k * u ^ (n - k.1) * v ^ k.1
    ∃ (hspan' : Ideal.span {u, v, z + h} = maximalIdeal S)
      (hf' : f ∈ weightedIdeal u v (z + h) (n : ℚ)⁻¹ (n : ℚ)⁻¹ q),
      h ∈ maximalIdeal S ^ n ∧
      weightedInitialForm hdim hspan'
        (inv_pos.mpr (Nat.cast_pos.mpr (by omega : 0 < n)))
        (inv_pos.mpr (Nat.cast_pos.mpr (by omega : 0 < n))) q hf' =
      aeval ![X 0, X 1, X 2 -
          ∑ k ∈ s, C (residue S (r k)) * X 0 ^ (n - k.1) * X 1 ^ k.1]
        (weightedInitialForm hdim hspan
          (inv_pos.mpr (Nat.cast_pos.mpr (by omega : 0 < n)))
          (inv_pos.mpr (Nat.cast_pos.mpr (by omega : 0 < n))) q hf) := by
  classical
  have hn_pos : (0 : ℚ) < (n : ℚ) := Nat.cast_pos.mpr (by omega)
  have hinv : 0 < (n : ℚ)⁻¹ := inv_pos.mpr hn_pos
  have heq_w : ∀ (z₁ z₂ : S) (hz : z₁ = z₂) (hs₁ : Ideal.span {u, v, z₁} = maximalIdeal S)
      (hs₂ : Ideal.span {u, v, z₂} = maximalIdeal S)
      (hf₁ : f ∈ weightedIdeal u v z₁ (n : ℚ)⁻¹ (n : ℚ)⁻¹ q)
      (hf₂ : f ∈ weightedIdeal u v z₂ (n : ℚ)⁻¹ (n : ℚ)⁻¹ q),
      weightedInitialForm hdim hs₁ hinv hinv q hf₁ =
        weightedInitialForm hdim hs₂ hinv hinv q hf₂ := by
    intro z₁ z₂ hz; subst hz; intro _ _ _ _; rfl
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨by simpa using hspan, by simpa using hf, by simp, ?_⟩
    have hid : aeval ![X 0, X 1, (X 2 : MvPolynomial (Fin 3) (ResidueField S)) - 0] =
        AlgHom.id (ResidueField S) (MvPolynomial (Fin 3) (ResidueField S)) := by
      refine MvPolynomial.algHom_ext fun i ↦ ?_
      fin_cases i <;> simp
    conv_rhs => rw [Finset.sum_empty, hid, AlgHom.id_apply]
    exact heq_w _ _ (by simp) _ _ _ _
  | @insert k s hks ih =>
    obtain ⟨hspan_s, hf_s, hh_mem, hwin_s⟩ := ih
    set hs_val := ∑ j ∈ s, r j * u ^ (n - j.1) * v ^ j.1
    have hab : 1 ≤ (n - k.1) + k.1 := by omega
    have hw : ((n - k.1 : ℕ) : ℚ) * (n : ℚ)⁻¹ + (k.1 : ℚ) * (n : ℚ)⁻¹ = 1 := by
      rw [← add_mul, ← Nat.cast_add, Nat.sub_add_cancel (Nat.le_of_lt_succ k.2),
        mul_inv_cancel₀ hn_pos.ne']
    have hsum_eq : z + ∑ j ∈ insert k s, r j * u ^ (n - j.1) * v ^ j.1 =
        (z + hs_val) + r k * u ^ (n - k.1) * v ^ k.1 := by
      rw [Finset.sum_insert hks]; ring
    have hspan_new : Ideal.span {u, v, z + ∑ j ∈ insert k s, r j * u ^ (n - j.1) * v ^ j.1} =
        maximalIdeal S := by
      rw [hsum_eq]; exact (span_param_change_z hab).trans hspan_s
    have hf_new : f ∈ weightedIdeal u v
        (z + ∑ j ∈ insert k s, r j * u ^ (n - j.1) * v ^ j.1) (n : ℚ)⁻¹ (n : ℚ)⁻¹ q := by
      rw [hsum_eq]
      exact (weightedIdeal_param_change_z (u := u) (v := v) (z := z + hs_val)
        (r := r k) (q := q) hw).symm ▸ hf_s
    have hterm_mem : r k * u ^ (n - k.1) * v ^ k.1 ∈ maximalIdeal S ^ n := by
      have hu : u ∈ maximalIdeal S := hspan ▸ Ideal.subset_span (by simp)
      have hv : v ∈ maximalIdeal S := hspan ▸ Ideal.subset_span (by simp)
      have hpow : u ^ (n - k.1) * v ^ k.1 ∈ maximalIdeal S ^ n := by
        have h1 : u ^ (n - k.1) * v ^ k.1 ∈ maximalIdeal S ^ ((n - k.1) + k.1) := by
          rw [pow_add]
          exact Ideal.mul_mem_mul (Ideal.pow_mem_pow hu _) (Ideal.pow_mem_pow hv _)
        rwa [Nat.sub_add_cancel (Nat.le_of_lt_succ k.2)] at h1
      rw [mul_assoc]
      exact Ideal.mul_mem_left _ (r k) hpow
    refine ⟨hspan_new, hf_new, ?_, ?_⟩
    · rw [Finset.sum_insert hks]; exact add_mem hterm_mem hh_mem
    · have hstep := weightedInitialForm_param_change_z hdim hspan_s hinv hinv hab hw q hf_s
        (r := r k)
      have hstep' : weightedInitialForm hdim hspan_new hinv hinv q hf_new =
          aeval ![X 0, X 1, X 2 - C (residue S (r k)) * X 0 ^ (n - k.1) * X 1 ^ k.1]
            (weightedInitialForm hdim hspan_s hinv hinv q hf_s) :=
        (heq_w _ _ hsum_eq _ _ _ _).trans hstep
      rw [hstep', hwin_s, ← AlgHom.comp_apply]
      congr 1
      refine MvPolynomial.algHom_ext fun i ↦ ?_
      fin_cases i
      · change (aeval ![X 0, X 1, X 2 - C (residue S (r k)) * X 0 ^ (n - k.1) * X 1 ^ k.1])
            (aeval ![X 0, X 1, X 2 - ∑ j ∈ s, C (residue S (r j)) * X 0 ^ (n - j.1) * X 1 ^ j.1]
              (X 0)) =
          aeval ![X 0, X 1,
            X 2 - ∑ j ∈ insert k s, C (residue S (r j)) * X 0 ^ (n - j.1) * X 1 ^ j.1] (X 0)
        simp only [aeval_X, Matrix.cons_val_zero]
      · change (aeval ![X 0, X 1, X 2 - C (residue S (r k)) * X 0 ^ (n - k.1) * X 1 ^ k.1])
            (aeval ![X 0, X 1, X 2 - ∑ j ∈ s, C (residue S (r j)) * X 0 ^ (n - j.1) * X 1 ^ j.1]
              (X 1)) =
          aeval ![X 0, X 1,
            X 2 - ∑ j ∈ insert k s, C (residue S (r j)) * X 0 ^ (n - j.1) * X 1 ^ j.1] (X 1)
        simp only [aeval_X, Matrix.cons_val_one, Matrix.cons_val_zero]
      · change (aeval ![X 0, X 1, X 2 - C (residue S (r k)) * X 0 ^ (n - k.1) * X 1 ^ k.1])
            (aeval ![X 0, X 1, X 2 - ∑ j ∈ s, C (residue S (r j)) * X 0 ^ (n - j.1) * X 1 ^ j.1]
              (X 2)) =
          aeval ![X 0, X 1,
            X 2 - ∑ j ∈ insert k s, C (residue S (r j)) * X 0 ^ (n - j.1) * X 1 ^ j.1] (X 2)
        simp only [aeval_X, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, map_sub,
          map_sum, map_mul, map_pow, aeval_C, algebraMap_eq, Matrix.cons_val_zero,
          Matrix.cons_val_one, Finset.sum_insert hks]
        ring

/-- Every homogeneous polynomial `P ∈ MvPolynomial (Fin 2) k` of degree `n` equals
`∑ k : Fin (n + 1), C (c k) * X 0 ^ (n - k.1) * X 1 ^ k.1`. -/
private lemma eq_sum_fin_of_isHomogeneous_fin2 {k : Type*} [CommRing k] {n : ℕ}
    {P : MvPolynomial (Fin 2) k} (hP : P.IsHomogeneous n) :
    ∃ c : Fin (n + 1) → k,
      P = ∑ j : Fin (n + 1), C (c j) * X 0 ^ (n - j.1) * X 1 ^ j.1 := by
  classical
  refine ⟨fun j ↦ P.coeff (Finsupp.single 0 (n - j.1) + Finsupp.single 1 j.1), ?_⟩
  ext s
  rw [coeff_sum]
  by_cases hs : s 0 + s 1 = n
  · have hlt : s 1 < n + 1 := by omega
    let j0 : Fin (n + 1) := ⟨s 1, hlt⟩
    have hs_eq : Finsupp.single (0 : Fin 2) (n - j0.1) + Finsupp.single 1 j0.1 = s := by
      ext i; fin_cases i
      · simp [j0]; omega
      · simp [j0]
    have hmon (j : Fin (n + 1)) :
        C (P.coeff (Finsupp.single 0 (n - j.1) + Finsupp.single 1 j.1)) *
          (X (0 : Fin 2) : MvPolynomial (Fin 2) k) ^ (n - j.1) *
          (X (1 : Fin 2) : MvPolynomial (Fin 2) k) ^ j.1 =
        monomial (Finsupp.single 0 (n - j.1) + Finsupp.single 1 j.1)
          (P.coeff (Finsupp.single 0 (n - j.1) + Finsupp.single 1 j.1)) := by
      rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two, mul_assoc]
      simp [Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
        Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0)]
    change P.coeff s = ∑ j : Fin (n + 1),
      (C (P.coeff (Finsupp.single 0 (n - j.1) + Finsupp.single 1 j.1)) *
        (X (0 : Fin 2) : MvPolynomial (Fin 2) k) ^ (n - j.1) *
        (X (1 : Fin 2) : MvPolynomial (Fin 2) k) ^ j.1).coeff s
    rw [Finset.sum_eq_single j0]
    · rw [hmon j0, hs_eq, coeff_monomial]; simp
    · intro j _ hjne
      rw [hmon j, coeff_monomial]
      have hne : Finsupp.single (0 : Fin 2) (n - j.1) + Finsupp.single 1 j.1 ≠ s := fun heq ↦ by
        apply hjne; ext
        have h1 := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) heq
        simpa [j0, Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1)] using h1
      simp only [hne, ↓reduceIte]
    · intro hnot; exact absurd (Finset.mem_univ j0) hnot
  · have hP0 : P.coeff s = 0 := by
      by_contra hne
      have hdeg := hP hne
      have : s 0 + s 1 = n := by
        simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using hdeg
      exact hs this
    rw [hP0]
    symm
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    change (C (P.coeff (Finsupp.single 0 (n - j.1) + Finsupp.single 1 j.1)) *
      (X (0 : Fin 2) : MvPolynomial (Fin 2) k) ^ (n - j.1) *
      (X (1 : Fin 2) : MvPolynomial (Fin 2) k) ^ j.1).coeff s = 0
    have hmon : C (P.coeff (Finsupp.single 0 (n - j.1) + Finsupp.single 1 j.1)) *
        (X (0 : Fin 2) : MvPolynomial (Fin 2) k) ^ (n - j.1) *
        (X (1 : Fin 2) : MvPolynomial (Fin 2) k) ^ j.1 =
      monomial (Finsupp.single 0 (n - j.1) + Finsupp.single 1 j.1)
        (P.coeff (Finsupp.single 0 (n - j.1) + Finsupp.single 1 j.1)) := by
      rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two, mul_assoc]
      simp [Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
        Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0)]
    have hne : Finsupp.single (0 : Fin 2) (n - j.1) + Finsupp.single 1 j.1 ≠ s := fun heq ↦ by
      apply hs
      have h0 := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) heq
      have h1 := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) heq
      simp [Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
        Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0)] at h0 h1
      omega
    rw [hmon, coeff_monomial]
    simp only [hne, ↓reduceIte]

/-- **Dissolving a Diagonally Solvable Face**: if `IsDiagonalSolvable` holds with `deltaInv = n`,
there exists `h ∈ maximalIdeal S ^ n` such that `z' = z + h` satisfies
`Ideal.span {u, v, z'} = maximalIdeal S` and `(n : WithTop ℚ) < deltaInv (u, v, z') f m`. -/
theorem dissolve_diagonal_solvable [IsRegularLocalRing S]
    (hdim : ringKrullDim S = 3) {u v z : S} (hspan : Ideal.span {u, v, z} = maximalIdeal S)
    {f : S} {m : ℕ} (hsolv : IsDiagonalSolvable hdim hspan f m) :
    ∃ (n : ℕ), 1 ≤ n ∧ deltaInv hdim hspan f m = ((n : ℚ) : WithTop ℚ) ∧
      ∃ (h : S), h ∈ maximalIdeal S ^ n ∧
        ∃ (hspan' : Ideal.span {u, v, z + h} = maximalIdeal S),
          ((n : ℚ) : WithTop ℚ) < deltaInv hdim hspan' f m := by
  obtain ⟨n, hn, hdelta, P, c, hP_hom, hinit⟩ := hsolv
  obtain ⟨coeffs, hP_eq⟩ := eq_sum_fin_of_isHomogeneous_fin2 hP_hom
  have hn_pos : (0 : ℚ) < (n : ℚ) := Nat.cast_pos.mpr (by omega)
  have hinv : 0 < (n : ℚ)⁻¹ := inv_pos.mpr hn_pos
  have hf_w : f ∈ weightedIdeal u v z (n : ℚ)⁻¹ (n : ℚ)⁻¹ m :=
    (le_deltaInv_iff_mem_weightedIdeal hdim hspan f m hn_pos).mp (le_of_eq hdelta.symm)
  let r : Fin (n + 1) → S := fun k ↦ residueSection S (coeffs k)
  obtain ⟨hspan', hf', hh_mem, hwin⟩ :=
    weightedInitialForm_param_change_z_finset hdim hspan hn r Finset.univ (m : ℚ) hf_w
  refine ⟨n, hn, hdelta, ∑ k : Fin (n + 1), r k * u ^ (n - k.1) * v ^ k.1, hh_mem, hspan', ?_⟩
  have hrenP : rename Fin.castSucc P =
      ∑ k : Fin (n + 1), C (residue S (r k)) * X 0 ^ (n - k.1) * X 1 ^ k.1 := by
    rw [hP_eq, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [r, residue_residueSection]
  have hwin_eq : weightedInitialForm hdim hspan' hinv hinv m hf' = C c * X 2 ^ m := by
    rw [hwin, hinit, hrenP]
    simp only [map_mul, map_pow, map_add, map_sum, aeval_C, algebraMap_eq, aeval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    have : X (2 : Fin 3) - (∑ k : Fin (n + 1),
        C (residue S (r k)) * (X 0 : MvPolynomial (Fin 3) (ResidueField S)) ^ (n - k.1) *
          X 1 ^ k.1) +
        (∑ k : Fin (n + 1),
          C (residue S (r k)) * (X 0 : MvPolynomial (Fin 3) (ResidueField S)) ^ (n - k.1) *
            X 1 ^ k.1) = X 2 := by ring
    rw [this]
  have hgt : ∀ p ∈ polyhedronPoints hdim hspan' f m, (n : ℚ) < p.1 + p.2 := by
    rintro p ⟨s, hs, hcs, rfl⟩
    have hge : 1 ≤ (projPoint m s).1 * (n : ℚ)⁻¹ + (projPoint m s).2 * (n : ℚ)⁻¹ :=
      (mem_weightedIdeal_iff_polyhedronPoints hdim hspan' hinv hinv m f).mp hf' _ ⟨s, hs, hcs, rfl⟩
    have hge_n : (n : ℚ) ≤ (projPoint m s).1 + (projPoint m s).2 := by
      rw [← add_mul, ← div_eq_mul_inv, one_le_div hn_pos] at hge; exact hge
    refine lt_of_le_of_ne hge_n fun heq ↦ hcs ?_
    have hws : monomialWeight (n : ℚ)⁻¹ (n : ℚ)⁻¹ s = (m : ℚ) := by
      have hden : (0 : ℚ) < (m : ℚ) - (s 2 : ℚ) := sub_pos.mpr (Nat.cast_lt.mpr hs)
      rw [monomialWeight_def]; rw [projPoint_fst_eq, projPoint_snd_eq] at heq
      rw [← add_div, eq_div_iff hden.ne'] at heq
      have hmul : ((s 0 : ℚ) + (s 1 : ℚ)) * (n : ℚ)⁻¹ = (m : ℚ) - (s 2 : ℚ) := by
        rw [← heq, mul_comm (n : ℚ), mul_assoc, mul_inv_cancel₀ hn_pos.ne', mul_one]
      linarith
    have hc := congrArg (fun q ↦ q.coeff s) hwin_eq
    rw [coeff_weightedInitialForm] at hc
    simp only [hws, ↓reduceIte] at hc
    have hX2 : (C c * (X 2 : MvPolynomial (Fin 3) (ResidueField S)) ^ m).coeff s = 0 := by
      have hmon : C c * (X 2 : MvPolynomial (Fin 3) (ResidueField S)) ^ m =
          monomial (Finsupp.single 2 m) c := by simp [monomial_eq]
      rw [hmon, coeff_monomial]
      split_ifs with h
      · exfalso; have := congrArg (fun t : Fin 3 →₀ ℕ ↦ t 2) h; simp at this; omega
      · rfl
    exact hc.trans hX2
  cases hδ : deltaInv hdim hspan' f m with
  | top => exact WithTop.coe_lt_top _
  | coe q =>
    obtain ⟨p, hp, rfl⟩ := exists_min_sum_point hdim hspan' f m hδ
    exact WithTop.coe_lt_coe.mpr (hgt p hp)

/-- Helper: if `z' - z ∈ I`, then `z' ^ m - z ^ m ∈ I`. -/
private lemma pow_sub_pow_mem_of_sub_mem {R : Type*} [CommRing R] (I : Ideal R)
    {a b : R} (hab : a - b ∈ I) (m : ℕ) : a ^ m - b ^ m ∈ I := by
  have hdvd : a - b ∣ a ^ m - b ^ m := sub_dvd_pow_sub_pow a b m
  obtain ⟨c, hc⟩ := hdvd
  rw [hc]
  exact Ideal.mul_mem_right c I hab

/-- **Complete Diagonal Preparation Theorem**: in a complete 3D regular local ring `S`, if `2 ≤ m`,
`f ∈ 𝔪 ^ m`, and no prime square divides `f`, then every regular system of parameters `(u, v, z)`
can be shifted in `z` to a diagonally prepared `(u, v, z')` with `deltaInv < ⊤` and
`¬ IsDiagonalSolvable` (and `z' - z ∈ 𝔪 ^ 2` whenever `1 < deltaInv (u, v, z) f m`). -/
theorem exists_diagPrepared [IsRegularLocalRing S] [IsAdicComplete (maximalIdeal S) S]
    (hdim : ringKrullDim S = 3) {u v z : S} (hspan : Ideal.span {u, v, z} = maximalIdeal S)
    {f : S} {m : ℕ} (hm2 : 2 ≤ m)
    (hnsq : ∀ w : S, Prime w → ¬ w ^ 2 ∣ f) :
    ∃ (z' : S) (hspan' : Ideal.span {u, v, z'} = maximalIdeal S),
      deltaInv hdim hspan f m ≤ deltaInv hdim hspan' f m ∧
      deltaInv hdim hspan' f m ≠ ⊤ ∧
      ¬ IsDiagonalSolvable hdim hspan' f m ∧
      ((1 : WithTop ℚ) < deltaInv hdim hspan f m → z' - z ∈ maximalIdeal S ^ 2) := by
  classical
  by_contra hnone
  have hsolv_of : ∀ (z0 : S) (hsp0 : Ideal.span {u, v, z0} = maximalIdeal S),
      deltaInv hdim hspan f m ≤ deltaInv hdim hsp0 f m →
      ((1 : WithTop ℚ) < deltaInv hdim hspan f m → z0 - z ∈ maximalIdeal S ^ 2) →
      IsDiagonalSolvable hdim hsp0 f m := fun z0 hsp0 hle0 hsq0 ↦ by
    by_contra hnot
    have hne_top : deltaInv hdim hsp0 f m ≠ ⊤ :=
      deltaInv_ne_top_of_not_sq_dvd hdim hsp0 hm2
        (hnsq z0 (prime_param_of_span_eq_maximalIdeal hdim hsp0))
    exact hnone ⟨z0, hsp0, hle0, hne_top, hnot, hsq0⟩
  -- Recursive step: from any valid state `(z0, n0)` produce `(z1, n1)` with `n0 < n1` and
  -- `z1 - z0 ∈ 𝔪 ^ n0`.
  let Valid (p : S × ℕ) : Prop :=
    ∃ hsp : Ideal.span {u, v, p.1} = maximalIdeal S,
      deltaInv hdim hspan f m ≤ deltaInv hdim hsp f m ∧
      ((1 : WithTop ℚ) < deltaInv hdim hspan f m → p.1 - z ∈ maximalIdeal S ^ 2) ∧
      deltaInv hdim hsp f m = ((p.2 : ℚ) : WithTop ℚ) ∧ 1 ≤ p.2
  have hnext : ∀ p : { q : S × ℕ // Valid q },
      ∃ q : { q : S × ℕ // Valid q }, p.1.2 < q.1.2 ∧ q.1.1 - p.1.1 ∈ maximalIdeal S ^ p.1.2 := by
    rintro ⟨⟨z0, n0⟩, hsp0, hle0, hsq0, hδ0, hn0⟩
    have hsolv0 := hsolv_of z0 hsp0 hle0 hsq0
    obtain ⟨n', hn', hδ', h, hh_mem, hsp1, hlt1⟩ := dissolve_diagonal_solvable hdim hsp0 hsolv0
    have hn_eq : n' = n0 := by
      have : ((n' : ℚ) : WithTop ℚ) = ((n0 : ℚ) : WithTop ℚ) := hδ'.symm.trans hδ0
      exact Nat.cast_injective (WithTop.coe_injective this)
    subst hn_eq
    have hle1 : deltaInv hdim hspan f m ≤ deltaInv hdim hsp1 f m := hle0.trans (hδ0 ▸ hlt1.le)
    have hsq1 : (1 : WithTop ℚ) < deltaInv hdim hspan f m → (z0 + h) - z ∈ maximalIdeal S ^ 2 := by
      intro h1
      have hn2 : 2 ≤ n' := by
        have h1lt : (1 : WithTop ℚ) < ((n' : ℚ) : WithTop ℚ) := hδ0 ▸ h1.trans_le hle0
        have : (1 : ℚ) < (n' : ℚ) := WithTop.coe_lt_coe.mp h1lt
        exact_mod_cast (by exact_mod_cast this : 1 < n')
      have : (z0 + h) - z = (z0 - z) + h := by ring
      rw [this]
      exact add_mem (hsq0 h1) (Ideal.pow_le_pow_right hn2 hh_mem)
    have hsolv1 := hsolv_of (z0 + h) hsp1 hle1 hsq1
    obtain ⟨n1, hn1, hδ1, _, _, _, _⟩ := dissolve_diagonal_solvable hdim hsp1 hsolv1
    have hlt_n : n' < n1 := by
      rw [hδ1] at hlt1
      exact Nat.cast_lt.mp (WithTop.coe_lt_coe.mp hlt1)
    exact ⟨⟨(z0 + h, n1), hsp1, hle1, hsq1, hδ1, hn1⟩, hlt_n, by simpa using hh_mem⟩
  -- Initial valid state from `(z, hspan)`.
  have hsolv_init := hsolv_of z hspan le_rfl (fun _ ↦ by simp)
  obtain ⟨n_init, hn_init, hδ_init, _, _, _, _⟩ := dissolve_diagonal_solvable hdim hspan hsolv_init
  let p0 : { q : S × ℕ // Valid q } :=
    ⟨(z, n_init), hspan, le_rfl, fun _ ↦ by simp, hδ_init, hn_init⟩
  let step : { q : S × ℕ // Valid q } → { q : S × ℕ // Valid q } :=
    fun p ↦ Classical.choose (hnext p)
  let seq : ℕ → { q : S × ℕ // Valid q } := fun k ↦ Nat.rec p0 (fun _ acc ↦ step acc) k
  have hstep_lt (k : ℕ) : (seq k).1.2 < (seq (k + 1)).1.2 :=
    (Classical.choose_spec (hnext (seq k))).1
  have hstep_sub (k : ℕ) : (seq (k + 1)).1.1 - (seq k).1.1 ∈ maximalIdeal S ^ (seq k).1.2 :=
    (Classical.choose_spec (hnext (seq k))).2
  have hn_ge (k : ℕ) : k + 1 ≤ (seq k).1.2 := by
    induction k with
    | zero => exact hn_init
    | succ k ih => have := hstep_lt k; omega
  have hcauchy : ∀ {k l : ℕ}, k ≤ l →
      (seq k).1.1 ≡ (seq l).1.1 [SMOD (maximalIdeal S ^ k • (⊤ : Submodule S S))] := by
    intro k l hkl
    rw [SModEq.sub_mem, Ideal.smul_top_eq_map, Algebra.algebraMap_self, Ideal.map_id]
    induction l, hkl using Nat.le_induction with
    | base => simp
    | succ l hkl ih =>
      have hsub1 : (seq l).1.1 - (seq (l + 1)).1.1 ∈ maximalIdeal S ^ k := by
        have h1 : (seq (l + 1)).1.1 - (seq l).1.1 ∈ maximalIdeal S ^ k :=
          Ideal.pow_le_pow_right (by have := hn_ge l; omega) (hstep_sub l)
        simpa [neg_sub] using neg_mem h1
      have : (seq k).1.1 - (seq (l + 1)).1.1 =
          ((seq k).1.1 - (seq l).1.1) + ((seq l).1.1 - (seq (l + 1)).1.1) := by ring
      rw [this]; exact add_mem ih hsub1
  obtain ⟨z_lim, hz_lim⟩ :=
    IsPrecomplete.prec (I := maximalIdeal S) (M := S) inferInstance (f := fun k ↦ (seq k).1.1)
      hcauchy
  have hz_lim_sub (k : ℕ) : z_lim - (seq k).1.1 ∈ maximalIdeal S ^ k := by
    have h1 := hz_lim k
    rw [SModEq.sub_mem, Ideal.smul_top_eq_map, Algebra.algebraMap_self, Ideal.map_id] at h1
    simpa [neg_sub] using neg_mem h1
  -- `Ideal.span {u, v, z_lim} = 𝔪` since `z_lim - (seq 2).1.1 ∈ 𝔪 ^ 2`.
  have hspan_lim : Ideal.span {u, v, z_lim} = maximalIdeal S := by
    obtain ⟨hsp2, _, _, _, _⟩ := (seq 2).2
    exact span_eq_maximalIdeal_of_sub_mem_sq hsp2 (hz_lim_sub 2)
  -- Show `z_lim ^ m ∣ f` via Krull's intersection theorem.
  have hmem_sup (k : ℕ) (hk : 1 ≤ k) : f ∈ Ideal.span {z_lim ^ m} ⊔ maximalIdeal S ^ k := by
    obtain ⟨hspk, _, _, hδk, hnk⟩ := (seq k).2
    have hnk_ge : k ≤ (seq k).1.2 := by have := hn_ge k; omega
    have hf_w : f ∈ weightedIdeal u v (seq k).1.1 ((seq k).1.2 : ℚ)⁻¹ ((seq k).1.2 : ℚ)⁻¹ m :=
      (le_deltaInv_iff_mem_weightedIdeal hdim hspk f m
        (Nat.cast_pos.mpr (by omega : 0 < (seq k).1.2))).mp (le_of_eq hδk.symm)
    have hf_sup_k : f ∈ Ideal.span {(seq k).1.1 ^ m} ⊔ maximalIdeal S ^ (seq k).1.2 :=
      weightedIdeal_le_span_pow_sup_maximalIdeal_pow hspk hnk hf_w
    obtain ⟨a, ha, b, hb, hfab⟩ := Submodule.mem_sup.mp hf_sup_k
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp ha
    have hpow_diff : (seq k).1.1 ^ m - z_lim ^ m ∈ maximalIdeal S ^ k := by
      have hsub_k : (seq k).1.1 - z_lim ∈ maximalIdeal S ^ k := by
        simpa [neg_sub] using neg_mem (hz_lim_sub k)
      exact pow_sub_pow_mem_of_sub_mem (maximalIdeal S ^ k) hsub_k m
    have hEq : f = z_lim ^ m * c + (((seq k).1.1 ^ m - z_lim ^ m) * c + b) := by
      rw [← hfab]; ring
    rw [hEq]
    refine Submodule.mem_sup.mpr ⟨z_lim ^ m * c, Ideal.mem_span_singleton.mpr (dvd_mul_right _ _),
      ((seq k).1.1 ^ m - z_lim ^ m) * c + b,
      add_mem (Ideal.mul_mem_right c _ hpow_diff) (Ideal.pow_le_pow_right hnk_ge hb), rfl⟩
  let Q := S ⧸ Ideal.span {z_lim ^ m}
  have hmk_inf : Ideal.Quotient.mk (Ideal.span {z_lim ^ m}) f ∈
      ⨅ k : ℕ, maximalIdeal S ^ k • (⊤ : Submodule S Q) := by
    refine (Submodule.mem_iInf _).mpr fun k ↦ ?_
    cases k with
    | zero =>
      rw [pow_zero]
      have htop : (1 : Ideal S) • (⊤ : Submodule S Q) = ⊤ := by
        ext q; simp only [Submodule.mem_top, iff_true]
        have h1 : (1 : S) ∈ (1 : Ideal S) := by rw [Ideal.one_eq_top]; trivial
        simpa using Submodule.smul_mem_smul h1 (Submodule.mem_top (x := q))
      rw [htop]
      exact Submodule.mem_top
    | succ k =>
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp (hmem_sup (k + 1) (Nat.succ_pos k))
      rw [map_add, Ideal.Quotient.eq_zero_iff_mem.mpr ha, zero_add]
      have h1 : Ideal.Quotient.mk (Ideal.span {z_lim ^ m}) b =
          b • Ideal.Quotient.mk (Ideal.span {z_lim ^ m}) (1 : S) := by
        rw [Algebra.smul_def, map_one, mul_one]; rfl
      rw [h1]; exact Submodule.smul_mem_smul hb trivial
  have hbot := Ideal.iInf_pow_smul_eq_bot_of_isLocalRing (R := S) (M := Q) (maximalIdeal S)
    (maximalIdeal.isMaximal S).ne_top
  rw [hbot] at hmk_inf
  have hdvd_m : z_lim ^ m ∣ f :=
    Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hmk_inf)
  exact hnsq z_lim (prime_param_of_span_eq_maximalIdeal hdim hspan_lim)
    ((pow_dvd_pow z_lim hm2).trans hdvd_m)

/-- **Taylor-coefficient stability under high-order perturbation of `z`**: if `z' - z ∈ 𝔪 ^ N`,
then `taylorCoeff` agrees for every multi-index `s` with `s 0 + s 1 + s 2 < N`. -/
theorem taylorCoeff_eq_of_sub_mem_pow [IsRegularLocalRing S]
    (hdim : ringKrullDim S = 3) {u v z z' : S} (hspan : Ideal.span {u, v, z} = maximalIdeal S)
    (hspan' : Ideal.span {u, v, z'} = maximalIdeal S) (f : S) {N : ℕ}
    (hsub : z' - z ∈ maximalIdeal S ^ N) {s : Fin 3 →₀ ℕ} (hs : s 0 + s 1 + s 2 < N) :
    taylorCoeff hdim hspan' f s = taylorCoeff hdim hspan f s := by
  classical
  let P : MvPolynomial (Fin 3) S := taylorPoly hdim hspan f N
  have hrem := (taylorRemainder hdim hspan f N).2
  have hdecomp := sub_eval_taylorPoly_eq_remainder hdim hspan f N
  have heval_diff : eval (paramTuple u v z) P - eval (paramTuple u v z') P ∈
      maximalIdeal S ^ N := by
    rw [P.as_sum, map_sum, map_sum, ← Finset.sum_sub_distrib]
    refine Submodule.sum_mem _ fun t _ ↦ ?_
    rw [eval_monomial, eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
      Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_three, Fin.prod_univ_three]
    simp only [paramTuple_zero, paramTuple_one, paramTuple_two]
    have hfac : P.coeff t * (u ^ t 0 * v ^ t 1 * z ^ t 2) -
        P.coeff t * (u ^ t 0 * v ^ t 1 * z' ^ t 2) =
        (P.coeff t * (u ^ t 0 * v ^ t 1)) * (z ^ t 2 - z' ^ t 2) := by ring
    rw [hfac]
    have hsub' : z - z' ∈ maximalIdeal S ^ N := by simpa [neg_sub] using neg_mem hsub
    exact Ideal.mul_mem_left _ _ (pow_sub_pow_mem_of_sub_mem (maximalIdeal S ^ N) hsub' (t 2))
  have hsub_f : f - eval (paramTuple u v z') P ∈ maximalIdeal S ^ N := by
    have hEq : f - eval (paramTuple u v z') P =
        (eval (paramTuple u v z) P - eval (paramTuple u v z') P) +
          (taylorRemainder hdim hspan f N).1 := by linear_combination hdecomp
    rw [hEq]; exact add_mem heval_diff hrem
  -- Compare `P` and `taylorPoly hdim hspan' f N` modulo `𝔪 ^ N` by induction on total degree.
  have hP_deg : ∀ t ∈ P.support, t 0 + t 1 + t 2 < N := fun t ht ↦ by
    by_contra hge
    have h0 : P.coeff t = 0 := by
      dsimp only [P]; rw [coeff_taylorPoly]; simp [hge]
    exact mem_support_iff.mp ht h0
  let P' : MvPolynomial (Fin 3) S := taylorPoly hdim hspan' f N
  have hdiff_eval : eval (paramTuple u v z') (P' - P) ∈ maximalIdeal S ^ N := by
    rw [map_sub]
    have hdecomp' := sub_eval_taylorPoly_eq_remainder hdim hspan' f N
    have hEq : eval (paramTuple u v z') P' - eval (paramTuple u v z') P =
        (f - eval (paramTuple u v z') P) - (taylorRemainder hdim hspan' f N).1 := by
      linear_combination -hdecomp'
    rw [hEq]; exact sub_mem hsub_f (taylorRemainder hdim hspan' f N).2
  -- Show by induction on `d < N` that `residue S ((P' - P).coeff t) = 0` for `t 0 + t 1 + t 2 = d`.
  have hzero_deg : ∀ d : ℕ, d < N → ∀ t : Fin 3 →₀ ℕ, t 0 + t 1 + t 2 = d →
      residue S ((P' - P).coeff t) = 0 := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro hdN t htd
      let D := P' - P
      let D_d : MvPolynomial (Fin 3) S :=
        ∑ u_t ∈ D.support.filter (fun u_t ↦ u_t 0 + u_t 1 + u_t 2 = d), monomial u_t (D.coeff u_t)
      have hDd_hom : D_d.IsHomogeneous d := by
        refine IsHomogeneous.sum _ _ _ fun u_t hu_t ↦ ?_
        have hdeg : u_t 0 + u_t 1 + u_t 2 = d := (Finset.mem_filter.mp hu_t).2
        intro w hw; rw [coeff_monomial] at hw; split_ifs at hw with hwu
        · subst hwu
          simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_three] using hdeg
        · exact absurd rfl hw
      have heval_Dd : eval (paramTuple u v z') D_d ∈ maximalIdeal S ^ (d + 1) := by
        have hrem_terms : eval (paramTuple u v z') (D - D_d) ∈ maximalIdeal S ^ (d + 1) := by
          have hD_sub : D - D_d =
              ∑ u_t ∈ D.support.filter (fun u_t ↦ u_t 0 + u_t 1 + u_t 2 ≠ d),
                monomial u_t (D.coeff u_t) := by
            have hsplit : D = D_d +
                ∑ u_t ∈ D.support.filter (fun u_t ↦ u_t 0 + u_t 1 + u_t 2 ≠ d),
                  monomial u_t (D.coeff u_t) := by
              conv_lhs => rw [D.as_sum]
              exact (Finset.sum_filter_add_sum_filter_not D.support
                (fun u_t ↦ u_t 0 + u_t 1 + u_t 2 = d)
                (f := fun u_t ↦ monomial u_t (D.coeff u_t))).symm
            linear_combination hsplit
          rw [hD_sub, map_sum]
          refine Submodule.sum_mem _ fun u_t hu_t ↦ ?_
          have hne_d : u_t 0 + u_t 1 + u_t 2 ≠ d := (Finset.mem_filter.mp hu_t).2
          rw [eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_three]
          simp only [paramTuple_zero, paramTuple_one, paramTuple_two]
          have hmon_mem : u ^ u_t 0 * v ^ u_t 1 * z' ^ u_t 2 ∈
              maximalIdeal S ^ (u_t 0 + u_t 1 + u_t 2) := by
            have hu : u ∈ maximalIdeal S := hspan' ▸ Ideal.subset_span (by simp)
            have hv : v ∈ maximalIdeal S := hspan' ▸ Ideal.subset_span (by simp)
            have hz' : z' ∈ maximalIdeal S := hspan' ▸ Ideal.subset_span (by simp)
            rw [pow_add, pow_add]
            exact Ideal.mul_mem_mul (Ideal.mul_mem_mul (Ideal.pow_mem_pow hu _)
              (Ideal.pow_mem_pow hv _)) (Ideal.pow_mem_pow hz' _)
          by_cases hlt : u_t 0 + u_t 1 + u_t 2 < d
          · have hcoef0 : D.coeff u_t = 0 := by
              have hltN : u_t 0 + u_t 1 + u_t 2 < N := by omega
              have hP'_c : P'.coeff u_t = residueSection S (taylorCoeff hdim hspan' f u_t) := by
                dsimp only [P']; rw [coeff_taylorPoly]; simp [hltN]
              have hP_c : P.coeff u_t = residueSection S (taylorCoeff hdim hspan f u_t) := by
                dsimp only [P]; rw [coeff_taylorPoly]; simp [hltN]
              have hres0 : residue S (P'.coeff u_t) = residue S (P.coeff u_t) :=
                sub_eq_zero.mp (by rw [← map_sub]; exact ih _ hlt (by omega) u_t rfl)
              rw [hP'_c, hP_c, residue_residueSection, residue_residueSection] at hres0
              dsimp only [D]; rw [coeff_sub, hP'_c, hP_c, hres0, sub_self]
            rw [hcoef0, zero_mul]; exact zero_mem _
          · have hge : d + 1 ≤ u_t 0 + u_t 1 + u_t 2 := by omega
            exact Ideal.mul_mem_left _ _ (Ideal.pow_le_pow_right hge hmon_mem)
        have hEq : eval (paramTuple u v z') D_d =
            eval (paramTuple u v z') D - eval (paramTuple u v z') (D - D_d) := by
          have hsub_eq : D_d = D - (D - D_d) := by ring
          conv_lhs => rw [hsub_eq]
          rw [map_sub]
        rw [hEq]
        exact sub_mem (Ideal.pow_le_pow_right (by omega) hdiff_eval) hrem_terms
      have hmap0 : MvPolynomial.map (residue S) D_d = 0 := by
        have hinit0 := initialForm_eq_of_sub_eval_mem hdim hspan'
          (zero_mem (maximalIdeal S ^ d)) hDd_hom
          (by rw [zero_sub]; exact neg_mem heval_Dd)
        rw [(initialForm_eq_zero_iff hdim hspan' d (zero_mem (maximalIdeal S ^ d))).mpr
          (zero_mem _)] at hinit0
        exact hinit0.symm
      have hcoeff_Dd : (MvPolynomial.map (residue S) D_d).coeff t = 0 := by rw [hmap0]; simp
      rw [coeff_map] at hcoeff_Dd
      have hDd_t : D_d.coeff t = D.coeff t := by
        dsimp only [D_d]
        rw [coeff_sum]
        by_cases ht_supp : t ∈ D.support
        · rw [Finset.sum_eq_single t]
          · simp
          · intro u_t _ hne; simp [coeff_monomial, hne]
          · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨ht_supp, htd⟩) hnot
        · rw [notMem_support_iff.mp ht_supp]
          refine Finset.sum_eq_zero fun u_t hu_t ↦ ?_
          have hne : u_t ≠ t := fun heq ↦ ht_supp (heq ▸ (Finset.mem_filter.mp hu_t).1)
          simp [coeff_monomial, hne]
      rw [hDd_t] at hcoeff_Dd
      exact hcoeff_Dd
  have hres := hzero_deg (s 0 + s 1 + s 2) hs s rfl
  rw [coeff_sub, map_sub, sub_eq_zero] at hres
  have hP'_s : P'.coeff s = residueSection S (taylorCoeff hdim hspan' f s) := by
    dsimp only [P']; rw [coeff_taylorPoly]; simp [hs]
  have hP_s : P.coeff s = residueSection S (taylorCoeff hdim hspan f s) := by
    dsimp only [P]; rw [coeff_taylorPoly]; simp [hs]
  rw [hP'_s, hP_s, residue_residueSection, residue_residueSection] at hres
  exact hres

/-- Helper: if `deltaInv (u, v, z) f m = d` (`1 ≤ d`) and `z' - z ∈ 𝔪 ^ N` with `m * d + m < N`,
then `deltaInv (u, v, z') f m = d` and diagonal-solvability is preserved. -/
private lemma deltaInv_and_diagSolv_of_sub_mem_pow [IsRegularLocalRing S]
    (hdim : ringKrullDim S = 3) {u v z z' : S} (hspan : Ideal.span {u, v, z} = maximalIdeal S)
    (hspan' : Ideal.span {u, v, z'} = maximalIdeal S) {f : S} {m N : ℕ}
    {d : ℚ} (hd_pos : 0 < d) (hδ : deltaInv hdim hspan f m = (d : WithTop ℚ))
    (hN : (m : ℚ) * d + (m : ℚ) < (N : ℚ)) (hsub : z' - z ∈ maximalIdeal S ^ N) :
    deltaInv hdim hspan' f m = (d : WithTop ℚ) ∧
      (IsDiagonalSolvable hdim hspan' f m ↔ IsDiagonalSolvable hdim hspan f m) := by
  have htc_eq : ∀ s : Fin 3 →₀ ℕ,
      (s 2 < m ∧ (projPoint m s).1 + (projPoint m s).2 ≤ d) ∨
        (s 2 = m ∧ s 0 = 0 ∧ s 1 = 0) →
      taylorCoeff hdim hspan' f s = taylorCoeff hdim hspan f s := by
    intro s hs_or
    refine taylorCoeff_eq_of_sub_mem_pow hdim hspan hspan' f hsub ?_
    rcases hs_or with ⟨hs2, hsum⟩ | ⟨hs2, hs0, hs1⟩
    · have hden : (0 : ℚ) < (m : ℚ) - (s 2 : ℚ) := sub_pos.mpr (Nat.cast_lt.mpr hs2)
      rw [projPoint_fst_eq, projPoint_snd_eq] at hsum
      rw [← add_div, div_le_iff₀ hden] at hsum
      have hq : ((s 0 + s 1 + s 2 : ℕ) : ℚ) < (N : ℚ) := by
        push_cast
        have hs2_le : (s 2 : ℚ) ≤ (m : ℚ) := Nat.cast_le.mpr hs2.le
        have hmul : d * ((m : ℚ) - (s 2 : ℚ)) ≤ (m : ℚ) * d := by nlinarith
        linarith
      exact Nat.cast_lt.mp hq
    · rw [hs0, hs1, hs2, zero_add, zero_add]
      have : (m : ℚ) < (N : ℚ) := by nlinarith
      exact Nat.cast_lt.mp this
  have hδ' : deltaInv hdim hspan' f m = (d : WithTop ℚ) := by
    obtain ⟨p, ⟨s0, hs0, hcs0, rfl⟩, hp_sum⟩ := exists_min_sum_point hdim hspan f m hδ
    have hcs0' : taylorCoeff hdim hspan' f s0 ≠ 0 := by
      rw [htc_eq s0 (Or.inl ⟨hs0, le_of_eq hp_sum⟩)]; exact hcs0
    have hle_d : deltaInv hdim hspan' f m ≤ (d : WithTop ℚ) := by
      rw [← hp_sum]; exact deltaInv_le_projPoint_sum hdim hspan' f m ⟨s0, hs0, hcs0', rfl⟩
    cases hδ'_eq : deltaInv hdim hspan' f m with
    | top => rw [hδ'_eq] at hle_d; exact absurd hle_d (not_le.mpr (WithTop.coe_lt_top d))
    | coe d' =>
      rw [hδ'_eq, WithTop.coe_le_coe] at hle_d
      obtain ⟨p', ⟨s', hs', hcs', rfl⟩, hp'_sum⟩ := exists_min_sum_point hdim hspan' f m hδ'_eq
      have hcs_orig : taylorCoeff hdim hspan f s' ≠ 0 := by
        rw [← htc_eq s' (Or.inl ⟨hs', hp'_sum.le.trans hle_d⟩)]; exact hcs'
      have hge_d : (d : WithTop ℚ) ≤ (d' : WithTop ℚ) := by
        rw [← hδ, ← hp'_sum]
        exact deltaInv_le_projPoint_sum hdim hspan f m ⟨s', hs', hcs_orig, rfl⟩
      rw [WithTop.coe_le_coe] at hge_d
      exact congrArg WithTop.some (le_antisymm hle_d hge_d)
  refine ⟨hδ', ?_⟩
  -- For any `n ≥ 1` with `d = n`, `weightedInitialForm` at `n⁻¹` is identical in `z` and `z'`.
  have hwin_eq (n : ℕ) (hn : 1 ≤ n) (hdn : d = (n : ℚ)) :
      have hpos : (0 : ℚ) < (n : ℚ) := Nat.cast_pos.mpr (by omega)
      have hf1 : f ∈ weightedIdeal u v z (n : ℚ)⁻¹ (n : ℚ)⁻¹ m :=
        (le_deltaInv_iff_mem_weightedIdeal hdim hspan f m hpos).mp
          (le_of_eq (hδ.trans (by rw [hdn])).symm)
      have hf2 : f ∈ weightedIdeal u v z' (n : ℚ)⁻¹ (n : ℚ)⁻¹ m :=
        (le_deltaInv_iff_mem_weightedIdeal hdim hspan' f m hpos).mp
          (le_of_eq (hδ'.trans (by rw [hdn])).symm)
      weightedInitialForm hdim hspan' (inv_pos.mpr hpos) (inv_pos.mpr hpos) m hf2 =
        weightedInitialForm hdim hspan (inv_pos.mpr hpos) (inv_pos.mpr hpos) m hf1 := by
    intro hpos hf1 hf2
    ext s
    rw [coeff_weightedInitialForm, coeff_weightedInitialForm]
    split_ifs with hw
    · rw [monomialWeight_def] at hw
      by_cases hs2 : s 2 < m
      · refine htc_eq s (Or.inl ⟨hs2, ?_⟩)
        have hden : (0 : ℚ) < (m : ℚ) - (s 2 : ℚ) := sub_pos.mpr (Nat.cast_lt.mpr hs2)
        rw [projPoint_fst_eq, projPoint_snd_eq, ← add_div, div_le_iff₀ hden, hdn]
        have h1 : ((s 0 : ℚ) + (s 1 : ℚ)) * (n : ℚ)⁻¹ = (m : ℚ) - (s 2 : ℚ) := by linarith
        have h2 := congrArg (· * (n : ℚ)) h1
        simp only [mul_assoc, inv_mul_cancel₀ hpos.ne', mul_one] at h2
        linarith
      · have hs2_eq : s 2 = m := by
          have hge : (m : ℚ) ≤ (s 2 : ℚ) := Nat.cast_le.mpr (not_lt.mp hs2)
          have hnn : 0 ≤ (s 0 : ℚ) * (n : ℚ)⁻¹ + (s 1 : ℚ) * (n : ℚ)⁻¹ := by positivity
          have : (s 2 : ℚ) = (m : ℚ) := by linarith
          exact Nat.cast_injective this
        have h01 : (s 0 : ℚ) * (n : ℚ)⁻¹ + (s 1 : ℚ) * (n : ℚ)⁻¹ = 0 := by
          rw [hs2_eq] at hw; linarith
        have hs0 : s 0 = 0 := by
          have hinv_pos : (0 : ℚ) < (n : ℚ)⁻¹ := inv_pos.mpr hpos
          have h1 : (s 0 : ℚ) * (n : ℚ)⁻¹ ≤ 0 := by
            have : 0 ≤ (s 1 : ℚ) * (n : ℚ)⁻¹ := by positivity
            linarith
          have : (s 0 : ℚ) = 0 :=
            le_antisymm (nonpos_of_mul_nonpos_left h1 hinv_pos) (Nat.cast_nonneg _)
          exact Nat.cast_injective this
        have hs1 : s 1 = 0 := by
          rw [hs0, Nat.cast_zero, zero_mul, zero_add] at h01
          exact Nat.cast_injective ((mul_eq_zero.mp h01).resolve_right (inv_ne_zero hpos.ne'))
        exact htc_eq s (Or.inr ⟨hs2_eq, hs0, hs1⟩)
    · rfl
  constructor
  · rintro ⟨n, hn, hδn', P, c, hPhom, hinit⟩
    have hdn : d = (n : ℚ) := WithTop.coe_injective (hδ'.symm.trans hδn')
    refine ⟨n, hn, hδ.trans (by rw [hdn]), P, c, hPhom, ?_⟩
    rw [← hwin_eq n hn hdn]; exact hinit
  · rintro ⟨n, hn, hδn, P, c, hPhom, hinit⟩
    have hdn : d = (n : ℚ) := WithTop.coe_injective (hδ.symm.trans hδn)
    refine ⟨n, hn, hδ'.trans (by rw [hdn]), P, c, hPhom, ?_⟩
    rw [hwin_eq n hn hdn]; exact hinit

/-- Helper: shifting `z' = z + r * v^b` with `b ≥ deltaInv` preserves `deltaInv` and
`¬ IsDiagonalSolvable`. -/
private lemma deltaInv_and_not_diagSolv_of_axis_shift [IsRegularLocalRing S]
    (hdim : ringKrullDim S = 3) {u v z r : S} (hspan : Ideal.span {u, v, z} = maximalIdeal S)
    {f : S} {m b : ℕ} (hb : 1 ≤ b) {d : ℚ} (hd_pos : 0 < d)
    (hδ : deltaInv hdim hspan f m = (d : WithTop ℚ)) (hnot : ¬ IsDiagonalSolvable hdim hspan f m)
    (hdb : d ≤ (b : ℚ)) :
    let z' := z + r * v ^ b
    have hspan' : Ideal.span {u, v, z'} = maximalIdeal S := by
      have := span_param_change_z (u := u) (v := v) (z := z) (r := r) (a := 0) (b := b) (by omega)
      simpa using this.trans hspan
    deltaInv hdim hspan' f m = (d : WithTop ℚ) ∧ ¬ IsDiagonalSolvable hdim hspan' f m := by
  intro z' hspan'
  have hinv : 0 < d⁻¹ := inv_pos.mpr hd_pos
  have hf_w : f ∈ weightedIdeal u v z d⁻¹ d⁻¹ m :=
    (le_deltaInv_iff_mem_weightedIdeal hdim hspan f m hd_pos).mp (le_of_eq hδ.symm)
  by_cases hlt : d < (b : ℚ)
  · -- Strictly above the diagonal: `r * v^b ∈ weightedIdealGT u v z d⁻¹ d⁻¹ 1`, so `weightedIdeal`
    -- and `weightedInitialForm` at `d⁻¹` are completely unchanged!
    have hmem_gt : r * v ^ b ∈ weightedIdealGT u v z d⁻¹ d⁻¹ 1 := by
      have hwb : 1 < monomialWeight d⁻¹ d⁻¹ (Finsupp.single 1 b) := by
        rw [monomialWeight_def]
        simp only [Finsupp.single_eq_same,
          Finsupp.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 1),
          Finsupp.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 1),
          Nat.cast_zero, zero_mul, zero_add, add_zero]
        rw [← div_eq_mul_inv, one_lt_div hd_pos]; exact hlt
      have hmon := monomial_mem_weightedIdealGT u v z hwb
      simp only [Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 1),
        Finsupp.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 1),
        pow_zero, one_mul, mul_one] at hmon
      exact Ideal.mul_mem_left _ r hmon
    -- In fact `weightedIdeal u v z' d⁻¹ d⁻¹ q = weightedIdeal u v z d⁻¹ d⁻¹ q` and
    -- `weightedIdealGT u v z' d⁻¹ d⁻¹ q = weightedIdealGT u v z d⁻¹ d⁻¹ q`!
    have hle_w : ∀ (z₁ z₂ : S) (q : ℚ), z₂ - z₁ ∈ weightedIdealGT u v z₁ d⁻¹ d⁻¹ 1 →
        weightedIdeal u v z₂ d⁻¹ d⁻¹ q ≤ weightedIdeal u v z₁ d⁻¹ d⁻¹ q := by
      intro z₁ z₂ q hsub_gt
      refine Ideal.span_le.mpr ?_
      rintro _ ⟨i, j, l, hw, rfl⟩
      have h1 : z₂ = z₁ + (z₂ - z₁) := by ring
      rw [h1, add_pow, Finset.mul_sum]
      refine Submodule.sum_mem _ fun k hk ↦ ?_
      have hkl : k ≤ l := Finset.mem_range_succ_iff.mp hk
      have hterm : u ^ i * v ^ j * (z₁ ^ k * (z₂ - z₁) ^ (l - k) * ↑(l.choose k)) =
          (↑(l.choose k) : S) * (u ^ i * v ^ j * z₁ ^ k * (z₂ - z₁) ^ (l - k)) := by ring
      rw [hterm]
      refine Ideal.mul_mem_left _ _ ?_
      have hpow_gt : (z₂ - z₁) ^ (l - k) ∈ weightedIdeal u v z₁ d⁻¹ d⁻¹ (l - k : ℕ) := by
        have hmem1 : z₂ - z₁ ∈ weightedIdeal u v z₁ d⁻¹ d⁻¹ 1 :=
          weightedIdealGT_le_weightedIdeal _ _ _ _ _ _ hsub_gt
        have hpow_mem : (z₂ - z₁) ^ (l - k) ∈ weightedIdeal u v z₁ d⁻¹ d⁻¹ 1 ^ (l - k) :=
          Ideal.pow_mem_pow hmem1 (l - k)
        have hle_p : ∀ t : ℕ,
            weightedIdeal u v z₁ d⁻¹ d⁻¹ 1 ^ t ≤ weightedIdeal u v z₁ d⁻¹ d⁻¹ t := by
          intro t; induction t with
          | zero =>
            rw [pow_zero, Ideal.one_eq_top]
            exact top_le_iff.mpr (Submodule.eq_top_iff'.mpr fun x ↦ by
              have h1w : (1 : S) ∈ weightedIdeal u v z₁ d⁻¹ d⁻¹ 0 := by
                simpa using monomial_mem_weightedIdeal u v z₁ (α := d⁻¹) (β := d⁻¹)
                  (i := 0) (j := 0) (l := 0) (r := 0) (by simp)
              simpa using Ideal.mul_mem_left _ x h1w)
          | succ t iht =>
            rw [pow_succ, Ideal.mul_le]
            intro x hx y hy
            have hxy := weightedIdeal_mul_le u v z₁ d⁻¹ d⁻¹ (t : ℚ) 1
              (Ideal.mul_mem_mul (iht hx) hy)
            simpa [Nat.cast_succ] using hxy
        exact hle_p (l - k) hpow_mem
      have hbase : u ^ i * v ^ j * z₁ ^ k ∈
          weightedIdeal u v z₁ d⁻¹ d⁻¹ ((i : ℚ) * d⁻¹ + (j : ℚ) * d⁻¹ + (k : ℚ)) :=
        Ideal.subset_span ⟨i, j, k, le_rfl, rfl⟩
      have hmul := weightedIdeal_mul_le u v z₁ d⁻¹ d⁻¹
        ((i : ℚ) * d⁻¹ + (j : ℚ) * d⁻¹ + (k : ℚ)) (l - k : ℕ) (Ideal.mul_mem_mul hbase hpow_gt)
      refine weightedIdeal_anti u v z₁ d⁻¹ d⁻¹ ?_ hmul
      have hsub_nat : ((l - k : ℕ) : ℚ) = (l : ℚ) - (k : ℚ) := Nat.cast_sub hkl
      linarith
    have hmem_gt_symm : z - z' ∈ weightedIdealGT u v z' d⁻¹ d⁻¹ 1 := by
      have hwb : 1 < monomialWeight d⁻¹ d⁻¹ (Finsupp.single 1 b) := by
        rw [monomialWeight_def]
        simp only [Finsupp.single_eq_same,
          Finsupp.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 1),
          Finsupp.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 1),
          Nat.cast_zero, zero_mul, zero_add, add_zero]
        rw [← div_eq_mul_inv, one_lt_div hd_pos]; exact hlt
      have hmon := monomial_mem_weightedIdealGT u v z' hwb
      simp only [Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 1),
        Finsupp.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 1),
        pow_zero, one_mul, mul_one] at hmon
      have : z - z' = (-r) * v ^ b := by dsimp only [z']; ring
      rw [this]; exact Ideal.mul_mem_left _ (-r) hmon
    have hw_eq (q : ℚ) : weightedIdeal u v z' d⁻¹ d⁻¹ q = weightedIdeal u v z d⁻¹ d⁻¹ q :=
      le_antisymm (hle_w z z' q (by simpa [z'] using hmem_gt))
        (hle_w z' z q hmem_gt_symm)
    have hf_w' : f ∈ weightedIdeal u v z' d⁻¹ d⁻¹ m := hw_eq m ▸ hf_w
    -- Build a weight-`m` lift `F` from `taylorPoly` so `weightedInitialForm` is unchanged!
    let c_w : ℚ := min d⁻¹ 1
    have hc_pos : 0 < c_w := lt_min hinv one_pos
    obtain ⟨B, hB_gt⟩ := exists_nat_gt ((m : ℚ) / c_w)
    have hB : ∀ s : Fin 3 →₀ ℕ, monomialWeight d⁻¹ d⁻¹ s ≤ (m : ℚ) → s 0 + s 1 + s 2 < B := by
      intro s hs
      have hcw_d : c_w ≤ d⁻¹ := min_le_left _ _
      have hcw_1 : c_w ≤ 1 := min_le_right _ _
      have h1 : (m : ℚ) < (B : ℚ) * c_w := (div_lt_iff₀ hc_pos).mp hB_gt
      rw [monomialWeight_def] at hs
      have h2 : ((s 0 + s 1 + s 2 : ℕ) : ℚ) * c_w ≤ (m : ℚ) := by
        push_cast
        nlinarith [Nat.cast_nonneg (α := ℚ) (s 0), Nat.cast_nonneg (α := ℚ) (s 1),
          Nat.cast_nonneg (α := ℚ) (s 2)]
      have h3 : ((s 0 + s 1 + s 2 : ℕ) : ℚ) < (B : ℚ) := by nlinarith
      exact_mod_cast h3
    obtain ⟨Ngt, hNgt⟩ := span_pow_le_weightedIdealGT u v z hinv hinv (m : ℚ)
    let M := max B Ngt
    let P_t := taylorPoly hdim hspan f M
    let F : MvPolynomial (Fin 3) S :=
      ∑ s ∈ P_t.support.filter (fun s ↦ monomialWeight d⁻¹ d⁻¹ s = (m : ℚ)),
        monomial s (P_t.coeff s)
    have hF_coeff (s : Fin 3 →₀ ℕ) :
        F.coeff s = if monomialWeight d⁻¹ d⁻¹ s = (m : ℚ) then P_t.coeff s else 0 := by
      dsimp only [F]; rw [coeff_sum]
      split_ifs with hw
      · by_cases hs : s ∈ P_t.support
        · rw [Finset.sum_eq_single s (fun t _ hts ↦ by simp [coeff_monomial, hts])
            (fun h ↦ absurd (Finset.mem_filter.mpr ⟨hs, hw⟩) h), coeff_monomial]; simp
        · rw [notMem_support_iff.mp hs]
          exact Finset.sum_eq_zero fun t ht ↦ by
            simp [coeff_monomial, show t ≠ s from fun h ↦ hs (h ▸ (Finset.mem_filter.mp ht).1)]
      · exact Finset.sum_eq_zero fun t ht ↦ by
          simp [coeff_monomial, show t ≠ s from fun h ↦ hw (h ▸ (Finset.mem_filter.mp ht).2)]
    have hF_hom : IsWeightedHomogeneous3 d⁻¹ d⁻¹ m F := fun s hs ↦ by
      rw [mem_support_iff, hF_coeff] at hs
      split_ifs at hs with hw
      · exact hw
      · exact absurd rfl hs
    have hF_map : MvPolynomial.map (residue S) F =
        weightedInitialForm hdim hspan hinv hinv m hf_w := by
      ext s; rw [coeff_map, hF_coeff, coeff_weightedInitialForm]
      split_ifs with hw
      · have hsM : s 0 + s 1 + s 2 < M := lt_of_lt_of_le (hB s hw.le) (le_max_left _ _)
        dsimp only [P_t]; rw [coeff_taylorPoly]; simp [hsM]
      · simp
    have hF_sub : f - eval (paramTuple u v z) F ∈ weightedIdealGT u v z d⁻¹ d⁻¹ m := by
      have hge_tc := (mem_weightedIdeal_iff_taylorCoeff hdim hspan hinv hinv (m : ℚ) f).mp hf_w
      have hrem_gt : (taylorRemainder hdim hspan f M).1 ∈ weightedIdealGT u v z d⁻¹ d⁻¹ m := by
        rw [hspan] at hNgt
        exact hNgt (Ideal.pow_le_pow_right (le_max_right B Ngt) (taylorRemainder hdim hspan f M).2)
      have hrest_gt : eval (paramTuple u v z) (P_t - F) ∈ weightedIdealGT u v z d⁻¹ d⁻¹ m := by
        have hsplit : P_t - F =
            ∑ s ∈ P_t.support.filter (fun s ↦ monomialWeight d⁻¹ d⁻¹ s ≠ (m : ℚ)),
              monomial s (P_t.coeff s) := by
          have h1 : P_t = F +
              ∑ s ∈ P_t.support.filter (fun s ↦ monomialWeight d⁻¹ d⁻¹ s ≠ (m : ℚ)),
                monomial s (P_t.coeff s) := by
            conv_lhs => rw [P_t.as_sum]
            exact (Finset.sum_filter_add_sum_filter_not P_t.support
              (fun s ↦ monomialWeight d⁻¹ d⁻¹ s = (m : ℚ))
              (f := fun s ↦ monomial s (P_t.coeff s))).symm
          linear_combination h1
        rw [hsplit, map_sum]
        refine Submodule.sum_mem _ fun s hs ↦ ?_
        obtain ⟨hs_supp, hne_w⟩ := Finset.mem_filter.mp hs
        have htc_ne : taylorCoeff hdim hspan f s ≠ 0 := by
          intro h0; apply mem_support_iff.mp hs_supp
          dsimp only [P_t]; rw [coeff_taylorPoly]; split_ifs <;> simp [h0]
        have hgt_w : (m : ℚ) < monomialWeight d⁻¹ d⁻¹ s :=
          lt_of_le_of_ne (hge_tc s htc_ne) (Ne.symm hne_w)
        rw [monomialWeight_def] at hgt_w
        rw [eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_three]
        simp only [paramTuple_zero, paramTuple_one, paramTuple_two]
        exact Ideal.mul_mem_left _ _ (monomial_mem_weightedIdealGT u v z hgt_w)
      have hEq : f - eval (paramTuple u v z) F =
          (taylorRemainder hdim hspan f M).1 + eval (paramTuple u v z) (P_t - F) := by
        rw [map_sub]; linear_combination sub_eval_taylorPoly_eq_remainder hdim hspan f M
      rw [hEq]; exact add_mem hrem_gt hrest_gt
    have hgt_eq (q : ℚ) : weightedIdealGT u v z' d⁻¹ d⁻¹ q = weightedIdealGT u v z d⁻¹ d⁻¹ q := by
      have hle_gt : ∀ (z₁ z₂ : S), z₂ - z₁ ∈ weightedIdealGT u v z₁ d⁻¹ d⁻¹ 1 →
          weightedIdealGT u v z₂ d⁻¹ d⁻¹ q ≤ weightedIdealGT u v z₁ d⁻¹ d⁻¹ q := by
        intro z₁ z₂ hsub_gt
        refine Ideal.span_le.mpr ?_
        rintro _ ⟨i, j, l, hw, rfl⟩
        have h1 : z₂ = z₁ + (z₂ - z₁) := by ring
        rw [h1, add_pow, Finset.mul_sum]
        refine Submodule.sum_mem _ fun k hk ↦ ?_
        have hkl : k ≤ l := Finset.mem_range_succ_iff.mp hk
        have hterm : u ^ i * v ^ j * (z₁ ^ k * (z₂ - z₁) ^ (l - k) * ↑(l.choose k)) =
            (↑(l.choose k) : S) * ((z₂ - z₁) ^ (l - k) * (u ^ i * v ^ j * z₁ ^ k)) := by ring
        rw [hterm]; refine Ideal.mul_mem_left _ _ ?_
        have hpow_w : (z₂ - z₁) ^ (l - k) ∈ weightedIdeal u v z₁ d⁻¹ d⁻¹ (l - k : ℕ) := by
          have hmem1 : z₂ - z₁ ∈ weightedIdeal u v z₁ d⁻¹ d⁻¹ 1 :=
            weightedIdealGT_le_weightedIdeal _ _ _ _ _ _ hsub_gt
          have hle_p : ∀ t : ℕ,
              weightedIdeal u v z₁ d⁻¹ d⁻¹ 1 ^ t ≤ weightedIdeal u v z₁ d⁻¹ d⁻¹ t := by
            intro t; induction t with
            | zero =>
              rw [pow_zero, Ideal.one_eq_top]
              exact top_le_iff.mpr (Submodule.eq_top_iff'.mpr fun x ↦ by
                have h1w : (1 : S) ∈ weightedIdeal u v z₁ d⁻¹ d⁻¹ 0 := by
                  simpa using monomial_mem_weightedIdeal u v z₁ (α := d⁻¹) (β := d⁻¹)
                    (i := 0) (j := 0) (l := 0) (r := 0) (by simp)
                simpa using Ideal.mul_mem_left _ x h1w)
            | succ t iht =>
              rw [pow_succ, Ideal.mul_le]; intro x hx y hy
              simpa [Nat.cast_succ] using weightedIdeal_mul_le u v z₁ d⁻¹ d⁻¹ (t : ℚ) 1
                (Ideal.mul_mem_mul (iht hx) hy)
          exact hle_p (l - k) (Ideal.pow_mem_pow hmem1 (l - k))
        have hbase : u ^ i * v ^ j * z₁ ^ k ∈
            weightedIdealGT u v z₁ d⁻¹ d⁻¹ (q - (l - k : ℕ)) := by
          refine Ideal.subset_span ⟨i, j, k, ?_, rfl⟩
          have hsub_nat : ((l - k : ℕ) : ℚ) = (l : ℚ) - (k : ℚ) := Nat.cast_sub hkl
          linarith
        have hmul := weightedIdeal_mul_weightedIdealGT_le u v z₁ d⁻¹ d⁻¹ (l - k : ℕ)
          (q - (l - k : ℕ)) (Ideal.mul_mem_mul hpow_w hbase)
        simpa using hmul
      exact le_antisymm (hle_gt z z' (by simpa [z'] using hmem_gt)) (hle_gt z' z hmem_gt_symm)
    have heval_diff_gt : eval (paramTuple u v z') F - eval (paramTuple u v z) F ∈
        weightedIdealGT u v z d⁻¹ d⁻¹ m := by
      rw [F.as_sum, map_sum, map_sum, ← Finset.sum_sub_distrib]
      refine Submodule.sum_mem _ fun s hs ↦ ?_
      have hws : monomialWeight d⁻¹ d⁻¹ s = (m : ℚ) := hF_hom s hs
      rw [eval_monomial, eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
        Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_three, Fin.prod_univ_three]
      simp only [paramTuple_zero, paramTuple_one, paramTuple_two]
      have hfac : F.coeff s * (u ^ s 0 * v ^ s 1 * z' ^ s 2) -
          F.coeff s * (u ^ s 0 * v ^ s 1 * z ^ s 2) =
          F.coeff s * (u ^ s 0 * v ^ s 1 * (z' ^ s 2 - z ^ s 2)) := by ring
      rw [hfac]; refine Ideal.mul_mem_left _ _ ?_
      cases hl : s 2 with
      | zero => simp
      | succ l =>
        have hpow_sub : z' ^ (l + 1) - z ^ (l + 1) =
            (z' - z) * ∑ k ∈ Finset.range (l + 1), z' ^ k * z ^ (l - k) := by
          have := geom_sum₂_mul z' z (l + 1)
          rw [mul_comm] at this
          convert this.symm using 2
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have : l + 1 - 1 - k = l - k := by omega
          rw [this]
        rw [hpow_sub, Finset.mul_sum, Finset.mul_sum]
        refine Submodule.sum_mem _ fun k hk ↦ ?_
        have hkl : k ≤ l := by have := Finset.mem_range.mp hk; omega
        have hterm : u ^ s 0 * v ^ s 1 * ((z' - z) * (z' ^ k * z ^ (l - k))) =
            (u ^ s 0 * v ^ s 1 * z' ^ k * z ^ (l - k)) * (z' - z) := by ring
        rw [hterm]
        have hzk : z' ^ k ∈ weightedIdeal u v z d⁻¹ d⁻¹ k := by
          rw [← hw_eq k]
          exact Ideal.subset_span ⟨0, 0, k, by simp, by simp⟩
        have huvzl : u ^ s 0 * v ^ s 1 * z ^ (l - k) ∈
            weightedIdeal u v z d⁻¹ d⁻¹ ((s 0 : ℚ) * d⁻¹ + (s 1 : ℚ) * d⁻¹ + ((l - k : ℕ) : ℚ)) :=
          Ideal.subset_span ⟨s 0, s 1, l - k, le_rfl, rfl⟩
        have hprod1 : u ^ s 0 * v ^ s 1 * z' ^ k * z ^ (l - k) ∈
            weightedIdeal u v z d⁻¹ d⁻¹ ((m : ℚ) - 1) := by
          have h1 : u ^ s 0 * v ^ s 1 * z' ^ k * z ^ (l - k) =
              (u ^ s 0 * v ^ s 1 * z ^ (l - k)) * z' ^ k := by ring
          rw [h1]
          have hmul := weightedIdeal_mul_le u v z d⁻¹ d⁻¹
            ((s 0 : ℚ) * d⁻¹ + (s 1 : ℚ) * d⁻¹ + ((l - k : ℕ) : ℚ)) (k : ℚ)
            (Ideal.mul_mem_mul huvzl hzk)
          refine weightedIdeal_anti u v z d⁻¹ d⁻¹ ?_ hmul
          rw [monomialWeight_def, hl] at hws
          have hsub_nat : ((l - k : ℕ) : ℚ) = (l : ℚ) - (k : ℚ) := Nat.cast_sub hkl
          push_cast at hws ⊢; linarith
        have hsub_z : z' - z ∈ weightedIdealGT u v z d⁻¹ d⁻¹ 1 := by
          have : z' - z = r * v ^ b := by dsimp only [z']; ring
          rw [this]; exact hmem_gt
        have hmul_gt := weightedIdeal_mul_weightedIdealGT_le u v z d⁻¹ d⁻¹ ((m : ℚ) - 1) 1
          (Ideal.mul_mem_mul hprod1 hsub_z)
        simpa using hmul_gt
    have hF_sub' : f - eval (paramTuple u v z') F ∈ weightedIdealGT u v z' d⁻¹ d⁻¹ m := by
      rw [hgt_eq m]
      have : f - eval (paramTuple u v z') F =
          (f - eval (paramTuple u v z) F) -
            (eval (paramTuple u v z') F - eval (paramTuple u v z) F) := by ring
      rw [this]; exact sub_mem hF_sub heval_diff_gt
    have hwin_eq : weightedInitialForm hdim hspan' hinv hinv m hf_w' =
        weightedInitialForm hdim hspan hinv hinv m hf_w := by
      rw [weightedInitialForm_eq_of_sub_mem hdim hspan' hinv hinv m hf_w' hF_hom hF_sub', hF_map]
    have hδ' : deltaInv hdim hspan' f m = (d : WithTop ℚ) := by
      have hge : (d : WithTop ℚ) ≤ deltaInv hdim hspan' f m :=
        (le_deltaInv_iff_mem_weightedIdeal hdim hspan' f m hd_pos).mpr hf_w'
      obtain ⟨p, ⟨s, hs, hcs, rfl⟩, hp_sum⟩ := exists_min_sum_point hdim hspan f m hδ
      have hws : monomialWeight d⁻¹ d⁻¹ s = (m : ℚ) := by
        have hden : (0 : ℚ) < (m : ℚ) - (s 2 : ℚ) := sub_pos.mpr (Nat.cast_lt.mpr hs)
        rw [monomialWeight_def]; rw [projPoint_fst_eq, projPoint_snd_eq] at hp_sum
        rw [← add_div, div_eq_iff hden.ne'] at hp_sum
        have : ((s 0 : ℚ) + (s 1 : ℚ)) * d⁻¹ = (m : ℚ) - (s 2 : ℚ) := by
          rw [hp_sum, mul_comm d, mul_assoc, mul_inv_cancel₀ hd_pos.ne', mul_one]
        linarith
      have hcs' : taylorCoeff hdim hspan' f s ≠ 0 := by
        have hc := congrArg (fun q ↦ q.coeff s) hwin_eq
        rw [coeff_weightedInitialForm, coeff_weightedInitialForm] at hc
        simp only [hws, ↓reduceIte] at hc
        rw [hc]; exact hcs
      have hle : deltaInv hdim hspan' f m ≤ (d : WithTop ℚ) := by
        rw [← hp_sum]; exact deltaInv_le_projPoint_sum hdim hspan' f m ⟨s, hs, hcs', rfl⟩
      exact le_antisymm hle hge
    refine ⟨hδ', fun hsolv' ↦ hnot ?_⟩
    obtain ⟨n, hn, hδn', P, c, hPhom, hinit'⟩ := hsolv'
    have hdn : d = (n : ℚ) := WithTop.coe_injective (hδ'.symm.trans hδn')
    refine ⟨n, hn, hδ.trans (by rw [hdn]), P, c, hPhom, ?_⟩
    subst hdn
    exact hwin_eq.symm.trans hinit'
  · -- Equality `d = b`: `z' = z + r * v^b` shifts `weightedInitialForm` at `b⁻¹` by
    -- `X₂ ↦ X₂ - C (residue S r) * X₁^b`.
    have hdb_eq : d = (b : ℚ) := le_antisymm hdb (not_lt.mp hlt)
    subst hdb_eq
    have hw : (0 : ℚ) * (b : ℚ)⁻¹ + (b : ℚ) * (b : ℚ)⁻¹ = 1 := by
      simp [mul_inv_cancel₀ hd_pos.ne']
    have hspan_eq : Ideal.span {u, v, z + r * u ^ 0 * v ^ b} = maximalIdeal S := by
      simpa using hspan'
    have hf_w' : f ∈ weightedIdeal u v z' (b : ℚ)⁻¹ (b : ℚ)⁻¹ m := by
      have := (weightedIdeal_param_change_z (u := u) (v := v) (z := z) (r := r)
        (a := 0) (b := b) (q := (m : ℚ)) hw).symm ▸ hf_w
      simpa [z'] using this
    have hwin_shift : weightedInitialForm hdim hspan' hinv hinv m hf_w' =
        aeval ![X 0, X 1, X 2 - C (residue S r) * X 1 ^ b]
          (weightedInitialForm hdim hspan hinv hinv m hf_w) := by
      have hstep := weightedInitialForm_param_change_z hdim hspan hinv hinv
        (a := 0) (b := b) (by omega) hw (m : ℚ) hf_w (r := r)
      have heq_z : z' = z + r * u ^ 0 * v ^ b := by simp [z']
      have heq_w : ∀ (z₁ z₂ : S) (hz : z₁ = z₂) (hs₁ : Ideal.span {u, v, z₁} = maximalIdeal S)
          (hs₂ : Ideal.span {u, v, z₂} = maximalIdeal S)
          (hf₁ : f ∈ weightedIdeal u v z₁ (b : ℚ)⁻¹ (b : ℚ)⁻¹ m)
          (hf₂ : f ∈ weightedIdeal u v z₂ (b : ℚ)⁻¹ (b : ℚ)⁻¹ m),
          weightedInitialForm hdim hs₁ hinv hinv m hf₁ =
            weightedInitialForm hdim hs₂ hinv hinv m hf₂ := by
        intro z₁ z₂ hz; subst hz; intro _ _ _ _; rfl
      simpa using (heq_w _ _ heq_z _ _ _ _).trans hstep
    -- First show `weightedInitialForm` in `z'` is NOT of the form `C c * (X₂ + P)^m`.
    have hnot_pow : ∀ (P : MvPolynomial (Fin 2) (ResidueField S)) (c : ResidueField S),
        P.IsHomogeneous b →
        weightedInitialForm hdim hspan' hinv hinv m hf_w' ≠
          C c * (X 2 + rename Fin.castSucc P) ^ m := by
      intro P c hPhom heq
      apply hnot
      let P' : MvPolynomial (Fin 2) (ResidueField S) := P + C (residue S r) * X 1 ^ b
      have hP'_hom : P'.IsHomogeneous b := by
        refine hPhom.add ?_
        have hX1 : (X (1 : Fin 2) : MvPolynomial (Fin 2) (ResidueField S)).IsHomogeneous 1 :=
          isHomogeneous_X _ _
        have hC : (C (residue S r) : MvPolynomial (Fin 2) (ResidueField S)).IsHomogeneous 0 :=
          isHomogeneous_C _ _
        simpa using hC.mul (hX1.pow b)
      refine ⟨b, hb, hδ, P', c, hP'_hom, ?_⟩
      have hcomp := congrArg
        (aeval ![X (0 : Fin 3), X 1, X 2 + C (residue S r) * X 1 ^ b])
        (hwin_shift.symm.trans heq)
      have hid : (aeval ![X 0, X 1, X 2 + C (residue S r) * X 1 ^ b]).comp
          (aeval ![X 0, X 1, X 2 - C (residue S r) * X 1 ^ b]) =
          AlgHom.id (ResidueField S) (MvPolynomial (Fin 3) (ResidueField S)) := by
        refine MvPolynomial.algHom_ext fun i ↦ ?_
        fin_cases i <;> simp
      have hcomp' : weightedInitialForm hdim hspan hinv hinv m hf_w =
          aeval ![X 0, X 1, X 2 + C (residue S r) * X 1 ^ b]
            (C c * (X 2 + rename Fin.castSucc P) ^ m) := by
        calc weightedInitialForm hdim hspan hinv hinv m hf_w
            = ((aeval ![X 0, X 1, X 2 + C (residue S r) * X 1 ^ b]).comp
                (aeval ![X 0, X 1, X 2 - C (residue S r) * X 1 ^ b]))
                (weightedInitialForm hdim hspan hinv hinv m hf_w) := by
              rw [hid, AlgHom.id_apply]
          _ = aeval ![X 0, X 1, X 2 + C (residue S r) * X 1 ^ b]
                (C c * (X 2 + rename Fin.castSucc P) ^ m) := by
              rw [AlgHom.comp_apply]; exact hcomp
      rw [hcomp']
      simp only [map_mul, map_pow, map_add, aeval_C, algebraMap_eq, aeval_X,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, P', rename_C, rename_X]
      have hren : aeval ![X 0, X 1, X 2 + C (residue S r) * X 1 ^ b] (rename Fin.castSucc P) =
          rename Fin.castSucc P := by
        have heq_hom : (aeval ![X 0, X 1, X 2 + C (residue S r) * X 1 ^ b]).comp
            (rename (Fin.castSucc : Fin 2 → Fin 3)) = rename Fin.castSucc := by
          refine MvPolynomial.algHom_ext fun i ↦ ?_
          fin_cases i <;> simp
        exact AlgHom.congr_fun heq_hom P
      rw [hren]
      have hcast1 : (Fin.castSucc (1 : Fin 2) : Fin 3) = 1 := rfl
      rw [hcast1]; ring
    have hδ' : deltaInv hdim hspan' f m = ((b : ℚ) : WithTop ℚ) := by
      have hge : ((b : ℚ) : WithTop ℚ) ≤ deltaInv hdim hspan' f m :=
        (le_deltaInv_iff_mem_weightedIdeal hdim hspan' f m hd_pos).mpr hf_w'
      refine le_antisymm ?_ hge
      by_contra hlt_not
      have hlt' : ((b : ℚ) : WithTop ℚ) < deltaInv hdim hspan' f m := not_le.mp hlt_not
      let c := taylorCoeff hdim hspan' f (Finsupp.single 2 m)
      apply hnot_pow 0 c (isHomogeneous_zero _ _ b)
      ext s
      rw [coeff_weightedInitialForm]
      have hX2_eq : C c *
          (X 2 + rename Fin.castSucc (0 : MvPolynomial (Fin 2) (ResidueField S))) ^ m =
          monomial (Finsupp.single 2 m) c := by simp [monomial_eq]
      rw [hX2_eq, coeff_monomial]
      split_ifs with hw hs_eq hs_eq'
      · subst hs_eq; rfl
      · by_contra hcs
        rw [monomialWeight_def] at hw
        by_cases hs2 : s 2 < m
        · have hsum_eq : (projPoint m s).1 + (projPoint m s).2 = (b : ℚ) := by
            have hden : (0 : ℚ) < (m : ℚ) - (s 2 : ℚ) := sub_pos.mpr (Nat.cast_lt.mpr hs2)
            rw [projPoint_fst_eq, projPoint_snd_eq, ← add_div, div_eq_iff hden.ne']
            have h1 : ((s 0 : ℚ) + (s 1 : ℚ)) * (b : ℚ)⁻¹ = (m : ℚ) - (s 2 : ℚ) := by linarith
            have h2 := congrArg (· * (b : ℚ)) h1
            simp only [mul_assoc, inv_mul_cancel₀ hd_pos.ne', mul_one] at h2
            linarith
          have hle := deltaInv_le_projPoint_sum hdim hspan' f m ⟨s, hs2, hcs, rfl⟩
          rw [hsum_eq] at hle
          exact absurd (hlt'.trans_le hle) (lt_irrefl _)
        · have hs2_eq : s 2 = m := by
            have hge2 : (m : ℚ) ≤ (s 2 : ℚ) := Nat.cast_le.mpr (not_lt.mp hs2)
            have hnn : 0 ≤ (s 0 : ℚ) * (b : ℚ)⁻¹ + (s 1 : ℚ) * (b : ℚ)⁻¹ := by positivity
            have : (s 2 : ℚ) = (m : ℚ) := by linarith
            exact Nat.cast_injective this
          have h01 : (s 0 : ℚ) * (b : ℚ)⁻¹ + (s 1 : ℚ) * (b : ℚ)⁻¹ = 0 := by
            rw [hs2_eq] at hw; linarith
          have hs0 : s 0 = 0 := by
            have h1 : (s 0 : ℚ) * (b : ℚ)⁻¹ ≤ 0 := by
              have : 0 ≤ (s 1 : ℚ) * (b : ℚ)⁻¹ := by positivity
              linarith
            exact Nat.cast_injective (le_antisymm (nonpos_of_mul_nonpos_left h1 hinv)
              (Nat.cast_nonneg _))
          have hs1 : s 1 = 0 := by
            rw [hs0, Nat.cast_zero, zero_mul, zero_add] at h01
            exact Nat.cast_injective ((mul_eq_zero.mp h01).resolve_right (inv_ne_zero hd_pos.ne'))
          apply hs_eq; ext i; fin_cases i <;> simp [hs0, hs1, hs2_eq]
      · subst hs_eq'
        exfalso; apply hw; rw [monomialWeight_def]; simp
      · rfl
    refine ⟨hδ', ?_⟩
    rintro ⟨n, hn, hδn', P, c, hPhom, hinit'⟩
    have hnb : n = b := Nat.cast_injective (WithTop.coe_injective (hδn'.symm.trans hδ'))
    subst hnb
    exact hnot_pow P c hPhom hinit'

/-- **Complete Diagonal and Axis Preparation Theorem**: in a complete 3D regular local ring `S`,
if `2 ≤ m`, `f ∈ 𝔪 ^ m`, and no prime square divides `f`, then every regular system of parameters
`(u, v, z)` can be shifted in `z` to `(u, v, z')` such that:
1. `deltaInv (u, v, z) f m ≤ deltaInv (u, v, z') f m < ⊤`,
2. `¬ IsDiagonalSolvable (u, v, z') f m`,
3. `IsAxisPrepared (u, v, z') f m`, and
4. `z' - z ∈ 𝔪 ^ 2` whenever `1 < deltaInv (u, v, z) f m`. -/
theorem exists_fullyPrepared [IsRegularLocalRing S] [IsAdicComplete (maximalIdeal S) S]
    (hdim : ringKrullDim S = 3) {u v z : S} (hspan : Ideal.span {u, v, z} = maximalIdeal S)
    {f : S} {m : ℕ} (hm2 : 2 ≤ m) (hf : f ∈ maximalIdeal S ^ m)
    (hnsq : ∀ w : S, Prime w → ¬ w ^ 2 ∣ f) :
    ∃ (z' : S) (hspan' : Ideal.span {u, v, z'} = maximalIdeal S),
      deltaInv hdim hspan f m ≤ deltaInv hdim hspan' f m ∧
      deltaInv hdim hspan' f m ≠ ⊤ ∧
      ¬ IsDiagonalSolvable hdim hspan' f m ∧
      IsAxisPrepared hdim hspan' f m ∧
      ((1 : WithTop ℚ) < deltaInv hdim hspan f m → z' - z ∈ maximalIdeal S ^ 2) := by
  classical
  obtain ⟨z1, hspan1, hle1, hne1, hnot1, hsq1⟩ := exists_diagPrepared hdim hspan hm2 hnsq
  cases hδ1 : deltaInv hdim hspan1 f m with
  | top => exact absurd hδ1 hne1
  | coe d =>
    have hd_ge1 : (1 : ℚ) ≤ d := by
      have h1 : (1 : WithTop ℚ) ≤ deltaInv hdim hspan1 f m :=
        one_le_deltaInv hdim hspan1 hf
      rw [hδ1] at h1; exact WithTop.coe_le_coe.mp h1
    have hd_pos : 0 < d := lt_of_lt_of_le zero_lt_one hd_ge1
    by_cases hax1 : IsAxisPrepared hdim hspan1 f m
    · exact ⟨z1, hspan1, hle1, hne1, hnot1, hax1, hsq1⟩
    · -- Iterate axis shifts `z_{k+1} = z_k + r_k * v ^ b_k` while `¬ IsAxisPrepared`.
      by_contra hnone
      let Valid (p : S × ℕ) : Prop :=
        ∃ hsp : Ideal.span {u, v, p.1} = maximalIdeal S,
          deltaInv hdim hsp f m = (d : WithTop ℚ) ∧
          ¬ IsDiagonalSolvable hdim hsp f m ∧
          ((1 : WithTop ℚ) < deltaInv hdim hspan f m → p.1 - z ∈ maximalIdeal S ^ 2) ∧
          leftmostA hdim hsp f m = (0 : WithTop ℚ) ∧
          leftmostB hdim hsp f m = ((p.2 : ℚ) : WithTop ℚ) ∧ 1 ≤ p.2
      have hnot_ax : ∀ (z0 : S) (hsp0 : Ideal.span {u, v, z0} = maximalIdeal S),
          deltaInv hdim hsp0 f m = (d : WithTop ℚ) →
          ¬ IsDiagonalSolvable hdim hsp0 f m →
          ((1 : WithTop ℚ) < deltaInv hdim hspan f m → z0 - z ∈ maximalIdeal S ^ 2) →
          ¬ IsAxisPrepared hdim hsp0 f m := fun z0 hsp0 hδ0 hnd0 hsq0 hax0 ↦
        hnone ⟨z0, hsp0, by rw [hδ0, ← hδ1]; exact hle1, by rw [hδ0]; exact WithTop.coe_ne_top,
          hnd0, hax0, hsq0⟩
      have hstep : ∀ p : { q : S × ℕ // Valid q },
          ∃ q : { q : S × ℕ // Valid q },
            p.1.2 < q.1.2 ∧ q.1.1 - p.1.1 ∈ maximalIdeal S ^ p.1.2 := by
        rintro ⟨⟨z0, b0⟩, hsp0, hδ0, hnd0, hsq0, hA0, hB0, hb0⟩
        have hnot0 := hnot_ax z0 hsp0 hδ0 hnd0 hsq0
        dsimp only [IsAxisPrepared] at hnot0
        push Not at hnot0
        obtain ⟨_, b', hb', hB', r, hclear⟩ := hnot0
        have hbeq : b' = b0 := Nat.cast_injective (WithTop.coe_injective (hB'.symm.trans hB0))
        subst hbeq
        have hdb : d ≤ (b' : ℚ) := by
          have hne0 : (polyhedronPoints hdim hsp0 f m).Nonempty :=
            Set.nonempty_iff_ne_empty.mpr fun he ↦
              WithTop.coe_ne_top (hδ0.symm.trans ((deltaInv_eq_top_iff hdim hsp0 f m).mpr he))
          have hle := deltaInv_le_leftmostA_add_leftmostB hdim hsp0 f m hne0
          rw [hδ0, hA0, hB0, zero_add] at hle
          exact WithTop.coe_le_coe.mp hle
        let z0' := z0 + r * v ^ b'
        have hsp0' : Ideal.span {u, v, z0'} = maximalIdeal S := by
          have := span_param_change_z (u := u) (v := v) (z := z0) (r := r) (a := 0) (b := b')
            (by omega)
          simpa [z0'] using this.trans hsp0
        obtain ⟨hδ0', hnd0'⟩ :=
          deltaInv_and_not_diagSolv_of_axis_shift hdim hsp0 hb' hd_pos hδ0 hnd0 hdb (r := r)
        have hsq0' : (1 : WithTop ℚ) < deltaInv hdim hspan f m → z0' - z ∈ maximalIdeal S ^ 2 := by
          intro h1
          have hb2 : 2 ≤ b' := by
            have h1lt : (1 : WithTop ℚ) < (d : WithTop ℚ) := hδ1 ▸ h1.trans_le hle1
            have : (1 : ℚ) < (b' : ℚ) := lt_of_lt_of_le (WithTop.coe_lt_coe.mp h1lt) hdb
            exact_mod_cast (by exact_mod_cast this : 1 < b')
          have hv : v ∈ maximalIdeal S := hspan ▸ Ideal.subset_span (by simp)
          have hrv : r * v ^ b' ∈ maximalIdeal S ^ 2 :=
            Ideal.mul_mem_left _ r (Ideal.pow_le_pow_right hb2 (Ideal.pow_mem_pow hv b'))
          have : z0' - z = (z0 - z) + r * v ^ b' := by dsimp only [z0']; ring
          rw [this]; exact add_mem (hsq0 h1) hrv
        have hnot0' := hnot_ax z0' hsp0' hδ0' hnd0' hsq0'
        dsimp only [IsAxisPrepared] at hnot0'
        push Not at hnot0'
        obtain ⟨hA1, b1, hb1, hB1, _, _⟩ := hnot0'
        have hlt_b : b' < b1 := by
          have hne' : (polyhedronPoints hdim hsp0' f m).Nonempty :=
            Set.nonempty_iff_ne_empty.mpr fun he ↦
              WithTop.coe_ne_top (hδ0'.symm.trans ((deltaInv_eq_top_iff hdim hsp0' f m).mpr he))
          obtain ⟨a', b'', _, _, hA'', hB'', hab'', _, _⟩ :=
            exists_leftmostVertex hdim hsp0' f m hne'
          have ha'0 : a' = 0 := WithTop.coe_injective (hA''.symm.trans hA1)
          have hb''1 : b'' = (b1 : ℚ) := WithTop.coe_injective (hB''.symm.trans hB1)
          have hgt := hclear (a', b'') hab'' ha'0
          rw [hb''1] at hgt
          exact Nat.cast_lt.mp hgt
        have hdiff_mem : z0' - z0 ∈ maximalIdeal S ^ b' := by
          have hv : v ∈ maximalIdeal S := hspan ▸ Ideal.subset_span (by simp)
          have : z0' - z0 = r * v ^ b' := by dsimp only [z0']; ring
          rw [this]; exact Ideal.mul_mem_left _ r (Ideal.pow_mem_pow hv b')
        exact ⟨⟨(z0', b1), hsp0', hδ0', hnd0', hsq0', hA1, hB1, hb1⟩, hlt_b, hdiff_mem⟩
      -- Initial valid state from `z1`.
      have hnot1_ax := hax1
      dsimp only [IsAxisPrepared] at hnot1_ax
      push Not at hnot1_ax
      obtain ⟨hA_init, b_init, hb_init, hB_init, _, _⟩ := hnot1_ax
      let p0 : { q : S × ℕ // Valid q } :=
        ⟨(z1, b_init), hspan1, hδ1, hnot1, hsq1, hA_init, hB_init, hb_init⟩
      let next : { q : S × ℕ // Valid q } → { q : S × ℕ // Valid q } :=
        fun p ↦ Classical.choose (hstep p)
      let seq : ℕ → { q : S × ℕ // Valid q } := fun k ↦ Nat.rec p0 (fun _ acc ↦ next acc) k
      have hlt_seq (k : ℕ) : (seq k).1.2 < (seq (k + 1)).1.2 :=
        (Classical.choose_spec (hstep (seq k))).1
      have hsub_seq (k : ℕ) : (seq (k + 1)).1.1 - (seq k).1.1 ∈ maximalIdeal S ^ (seq k).1.2 :=
        (Classical.choose_spec (hstep (seq k))).2
      have hb_ge (k : ℕ) : k + 1 ≤ (seq k).1.2 := by
        induction k with
        | zero => exact hb_init
        | succ k ih => have := hlt_seq k; omega
      have hcauchy : ∀ {k l : ℕ}, k ≤ l →
          (seq k).1.1 ≡ (seq l).1.1 [SMOD (maximalIdeal S ^ k • (⊤ : Submodule S S))] := by
        intro k l hkl
        rw [SModEq.sub_mem, Ideal.smul_top_eq_map, Algebra.algebraMap_self, Ideal.map_id]
        induction l, hkl using Nat.le_induction with
        | base => simp
        | succ l hkl ih =>
          have h1 : (seq l).1.1 - (seq (l + 1)).1.1 ∈ maximalIdeal S ^ k := by
            have h2 : (seq (l + 1)).1.1 - (seq l).1.1 ∈ maximalIdeal S ^ k :=
              Ideal.pow_le_pow_right (by have := hb_ge l; omega) (hsub_seq l)
            simpa [neg_sub] using neg_mem h2
          have : (seq k).1.1 - (seq (l + 1)).1.1 =
              ((seq k).1.1 - (seq l).1.1) + ((seq l).1.1 - (seq (l + 1)).1.1) := by ring
          rw [this]; exact add_mem ih h1
      obtain ⟨z_lim, hz_lim⟩ :=
        IsPrecomplete.prec (I := maximalIdeal S) (M := S) inferInstance (f := fun k ↦ (seq k).1.1)
          hcauchy
      have hz_lim_sub (k : ℕ) : z_lim - (seq k).1.1 ∈ maximalIdeal S ^ k := by
        have h1 := hz_lim k
        rw [SModEq.sub_mem, Ideal.smul_top_eq_map, Algebra.algebraMap_self, Ideal.map_id] at h1
        simpa [neg_sub] using neg_mem h1
      have hspan_lim : Ideal.span {u, v, z_lim} = maximalIdeal S := by
        obtain ⟨hsp2, _, _, _, _, _, _⟩ := (seq 2).2
        exact span_eq_maximalIdeal_of_sub_mem_sq hsp2 (hz_lim_sub 2)
      -- Pick `K` large so `m * d + m < K`, preserving `deltaInv = d` and `¬ IsDiagonalSolvable`.
      obtain ⟨K, hK⟩ := exists_nat_gt ((m : ℚ) * d + (m : ℚ))
      obtain ⟨hspK, hδK, hndK, _, _, _, _⟩ := (seq K).2
      obtain ⟨hδ_lim, hiff_lim⟩ :=
        deltaInv_and_diagSolv_of_sub_mem_pow hdim hspK hspan_lim hd_pos hδK hK (hz_lim_sub K)
      have hnd_lim : ¬ IsDiagonalSolvable hdim hspan_lim f m := fun h ↦ hndK (hiff_lim.mp h)
      have hsq_lim : (1 : WithTop ℚ) < deltaInv hdim hspan f m →
          z_lim - z ∈ maximalIdeal S ^ 2 := fun h1 ↦ by
        obtain ⟨_, _, _, hsq2, _, _, _⟩ := (seq 2).2
        have : z_lim - z = (z_lim - (seq 2).1.1) + ((seq 2).1.1 - z) := by ring
        rw [this]; exact add_mem (hz_lim_sub 2) (hsq2 h1)
      -- Show `leftmostA (u, v, z_lim) f m ≠ 0`, so `IsAxisPrepared` holds vacuously!
      have hax_lim : IsAxisPrepared hdim hspan_lim f m := by
        intro hA_lim
        exfalso
        have hne_lim : (polyhedronPoints hdim hspan_lim f m).Nonempty :=
          Set.nonempty_iff_ne_empty.mpr fun he ↦
            WithTop.coe_ne_top (hδ_lim.symm.trans ((deltaInv_eq_top_iff hdim hspan_lim f m).mpr he))
        obtain ⟨a_l, b_l, _, _, hAl, _, ⟨s, hs, hcs, hs_proj⟩, _, _⟩ :=
          exists_leftmostVertex hdim hspan_lim f m hne_lim
        have ha_l0 : a_l = 0 := WithTop.coe_injective (hAl.symm.trans hA_lim)
        have hs0_0 : s 0 = 0 := by
          have h1 : (projPoint m s).1 = 0 := by rw [← hs_proj, ha_l0]
          rw [projPoint_fst_eq] at h1
          have hden : (m : ℚ) - (s 2 : ℚ) ≠ 0 := (sub_pos.mpr (Nat.cast_lt.mpr hs)).ne'
          exact Nat.cast_injective ((div_eq_zero_iff.mp h1).resolve_right hden)
        let N := s 1 + s 2 + 1
        obtain ⟨hspN, _, _, _, hAN, hBN, _⟩ := (seq N).2
        have htc_eq := taylorCoeff_eq_of_sub_mem_pow hdim hspN hspan_lim f (hz_lim_sub N)
          (by omega : s 0 + s 1 + s 2 < N)
        have hcsN : taylorCoeff hdim hspN f s ≠ 0 := htc_eq ▸ hcs
        have hpN : projPoint m s ∈ polyhedronPoints hdim hspN f m := ⟨s, hs, hcsN, rfl⟩
        have hpN_fst : ((projPoint m s).1 : WithTop ℚ) = leftmostA hdim hspN f m := by
          rw [hAN, ← hs_proj, ha_l0]; rfl
        have hle_B := leftmostB_le_projPoint hdim hspN f m hpN hpN_fst
        rw [hBN, WithTop.coe_le_coe] at hle_B
        have hlt_B : (projPoint m s).2 < ((seq N).1.2 : ℚ) := by
          rw [projPoint_snd_eq]
          have hden1 : (1 : ℚ) ≤ (m : ℚ) - (s 2 : ℚ) := by
            have : (1 : ℕ) ≤ m - s 2 := by omega
            have hq : (1 : ℚ) ≤ ((m - s 2 : ℕ) : ℚ) := by exact_mod_cast this
            rwa [Nat.cast_sub hs.le] at hq
          have hle_s1 : (s 1 : ℚ) / ((m : ℚ) - (s 2 : ℚ)) ≤ (s 1 : ℚ) :=
            div_le_self (Nat.cast_nonneg _) hden1
          have hs1_lt : (s 1 : ℚ) < ((seq N).1.2 : ℚ) := by
            have := hb_ge N; exact_mod_cast (by omega : s 1 < (seq N).1.2)
          linarith
        exact absurd (hle_B.trans_lt hlt_B) (lt_irrefl _)
      exact hnone ⟨z_lim, hspan_lim, by rw [hδ_lim, ← hδ1]; exact hle1,
        by rw [hδ_lim]; exact WithTop.coe_ne_top, hnd_lim, hax_lim, hsq_lim⟩

end CompletePreparation

end AlgebraicGeometry



