/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LinearAlgebra.Matrix.SymmetricJordan.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import TauCeti.LinearAlgebra.BilinearForm.Orthogonal

/-!
# Symmetric Jordan Canonical Form and Complex Orthogonal Square Roots

This module develops the complex orthogonal symmetric Jordan canonical form theorem for arbitrary
complex symmetric matrices, building on `PaperLib.LinearAlgebra.Matrix.SymmetricJordan.Basic`,
deduces the existence of commuting complex symmetric invertible square roots for every invertible
symmetric matrix `A` and invertible perturbation `1 - z • A`, and supplies explicit
non-diagonalizable `2 × 2` and `3 × 3` complex symmetric nilpotent witnesses. All results are
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `Matrix.symmNilpotentWitnessTwo`, `Matrix.symmNilpotentWitnessTwoOrth`: concrete `2 × 2`
  complex symmetric nilpotent matrix of index `2` and complex orthogonal conjugating matrix.
* `Matrix.symmNilpotentWitnessThree`, `Matrix.symmNilpotentWitnessThreeOrth`: concrete `3 × 3`
  complex symmetric nilpotent matrix of index `3` and complex orthogonal conjugating matrix.

## Main results

* `Matrix.exists_orth_conj_symmJordanBlock`: every complex symmetric matrix `A` is
  complex-orthogonally congruent (`R ∈ Matrix.orthogonalGroup (Fin n) ℂ`) to a direct sum of
  shifted symmetric Jordan blocks `μ i • 1 + symmJordanBlock (d i)`.
* `Matrix.exists_symm_commute_sqrt_of_isSymm`, `Matrix.exists_symm_commute_sqrt_sub_smul`:
  existence of complex symmetric, invertible, commuting matrix square roots for invertible
  complex symmetric matrices `A` and invertible perturbations `1 - z • A`.
* `Matrix.symmNilpotentWitnessTwo_apply`, `Matrix.symmNilpotentWitnessTwoOrth_apply`,
  `Matrix.isSymm_symmNilpotentWitnessTwo`, `Matrix.symmNilpotentWitnessTwo_sq`,
  `Matrix.symmNilpotentWitnessTwo_ne_zero`, `Matrix.not_diagonalizable_symmNilpotentWitnessTwo`,
  `Matrix.symmNilpotentWitnessTwoOrth_mem_orthogonalGroup`,
  `Matrix.symmNilpotentWitnessTwo_orth_conj`, `Matrix.one_add_symmNilpotentWitnessTwo_sqrt`:
  entry evaluation, symmetry, nilpotency, non-diagonalizability, complex orthogonal conjugation to
  `symmJordanBlock 2`, and explicit commuting symmetric square root of `1 + A₂`.
* `Matrix.symmNilpotentWitnessThree_apply`, `Matrix.symmNilpotentWitnessThreeOrth_apply`,
  `Matrix.isSymm_symmNilpotentWitnessThree`, `Matrix.symmNilpotentWitnessThree_sq_ne_zero`,
  `Matrix.symmNilpotentWitnessThree_cube`,
  `Matrix.symmNilpotentWitnessThreeOrth_mem_orthogonalGroup`,
  `Matrix.symmNilpotentWitnessThree_orth_conj`: entry evaluation, symmetry, nilpotency of index `3`,
  and complex orthogonal conjugation to `symmJordanBlock 3`.

## References

* R. A. Horn and C. R. Johnson, *Matrix Analysis* (2013), 2nd ed., Cambridge University Press,
  Chapter 4 (§4.4), ISBN 978-0-521-54823-6.
* F. R. Gantmacher, *The Theory of Matrices* (1959), Vol. 2, Chelsea Publishing Company, New York,
  Chapter XI (§2).

## Tags

complex symmetric matrix, symmetric Jordan form, complex orthogonal group, matrix square root
-/

public section

namespace Matrix

open Finset
open Module (Basis)

/-! ### Part 4: Symmetric Jordan Canonical Form and Orthogonal Square Roots -/

section SymmJordanForm

private lemma bilinform_apply_genEigenspace_eq_zero {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] (B : LinearMap.BilinForm K V) (f : Module.End K V)
    (hf : ∀ x y, B (f x) y = B x (f y)) {μ ν : K} (hμν : μ ≠ ν) :
    ∀ k l : ℕ, ∀ x y : V,
      ((f - μ • (1 : Module.End K V)) ^ k) x = 0 →
      ((f - ν • (1 : Module.End K V)) ^ l) y = 0 →
      B x y = 0 := by
  intro k
  induction k with
  | zero =>
    intro l x y hx _
    simp only [pow_zero, one_apply_eq_self] at hx
    simp [hx]
  | succ k ihk =>
    intro l
    induction l with
    | zero =>
      intro x y _ hy
      simp only [pow_zero, one_apply_eq_self] at hy
      simp [hy]
    | succ l ihl =>
      intro x y hx hy
      have hsa : ∀ c : K, ∀ u v : V,
          B ((f - c • (1 : Module.End K V)) u) v = B u ((f - c • (1 : Module.End K V)) v) := by
        intro c u v
        simp only [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self,
          map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
        rw [hf u v]
      have hx' :
          ((f - μ • (1 : Module.End K V)) ^ k) ((f - μ • (1 : Module.End K V)) x) = 0 := by
        rwa [pow_succ, mul_apply_eq_comp] at hx
      have hy' :
          ((f - ν • (1 : Module.End K V)) ^ l) ((f - ν • (1 : Module.End K V)) y) = 0 := by
        rwa [pow_succ, mul_apply_eq_comp] at hy
      have h1 : B ((f - μ • (1 : Module.End K V)) x) y = 0 := ihk (l + 1) _ y hx' hy
      have h2 : B x ((f - ν • (1 : Module.End K V)) y) = 0 := ihl x _ hx hy'
      have hdecomp : (f - ν • (1 : Module.End K V)) x =
          (f - μ • (1 : Module.End K V)) x + (μ - ν) • x := by
        simp only [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self, sub_smul]
        abel
      have hmul : (μ - ν) * B x y = 0 := by
        have hstep : B ((f - ν • (1 : Module.End K V)) x) y =
            B ((f - μ • (1 : Module.End K V)) x) y + (μ - ν) * B x y := by
          rw [hdecomp, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
        rw [hsa ν x y, h2, h1, zero_add] at hstep
        exact hstep.symm
      exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hμν)

private lemma bilinform_maxGenEigenspace_ortho {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] (B : LinearMap.BilinForm K V) (f : Module.End K V)
    (hf : ∀ x y, B (f x) y = B x (f y)) {μ ν : K} (hμν : μ ≠ ν) {x y : V}
    (hx : x ∈ f.maxGenEigenspace μ) (hy : y ∈ f.maxGenEigenspace ν) : B x y = 0 := by
  rw [Module.End.mem_maxGenEigenspace] at hx hy
  obtain ⟨k, hk⟩ := hx
  obtain ⟨l, hl⟩ := hy
  exact bilinform_apply_genEigenspace_eq_zero B f hf hμν k l x y hk hl

private lemma bilinform_nondegenerate_restrict_maxGenEigenspace {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] (B : LinearMap.BilinForm K V) (hBs : B.IsSymm)
    (hBnd : B.Nondegenerate) (f : Module.End K V) (hf : ∀ x y, B (f x) y = B x (f y))
    (htop : ⨆ ν : K, f.maxGenEigenspace ν = ⊤) (μ : K) :
    (B.restrict (f.maxGenEigenspace μ)).Nondegenerate := by
  refine B.nondegenerate_restrict_of_disjoint_orthogonal hBs.isRefl ?_
  rw [Submodule.disjoint_def]
  intro x hx hxO
  have hker : ∀ ν : K, f.maxGenEigenspace ν ≤ LinearMap.ker (B x) := by
    intro ν z hz
    by_cases hν : ν = μ
    · subst hν; exact (hBs.eq x z).trans ((B.mem_orthogonal_iff.mp hxO) z hz)
    · exact bilinform_maxGenEigenspace_ortho B f hf (Ne.symm hν) hx hz
  exact hBnd.1 x fun z ↦ (iSup_le hker) (by rw [htop]; trivial)

private lemma bilinform_pow_self_adjoint {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] (B : LinearMap.BilinForm K V) (N : Module.End K V)
    (hN : ∀ x y, B (N x) y = B x (N y)) (k : ℕ) (x y : V) :
    B ((N ^ k) x) y = B x ((N ^ k) y) := by
  induction k generalizing x y with
  | zero => rfl
  | succ k ih =>
    nth_rw 1 [pow_succ']
    nth_rw 1 [pow_succ]
    rw [mul_apply_eq_comp, mul_apply_eq_comp, hN, ih]

private lemma exists_maximal_nilpotent_pow {V : Type*} [AddCommGroup V] [Module ℂ V]
    [Nontrivial V] (N : Module.End ℂ V) (hN : IsNilpotent N) :
    ∃ q : ℕ, N ^ q ≠ 0 ∧ N ^ (q + 1) = 0 := by
  classical
  let m := Nat.find hN
  have hm : N ^ m = 0 := Nat.find_spec hN
  have hm_pos : 0 < m := by
    by_contra hm0
    have hm' : m = 0 := by omega
    rw [hm', pow_zero] at hm
    exact one_ne_zero hm
  refine ⟨m - 1, Nat.find_min hN (Nat.sub_lt hm_pos Nat.zero_lt_one), ?_⟩
  rwa [Nat.sub_add_cancel hm_pos]

private lemma exists_apply_pow_self_ne_zero {V : Type*} [AddCommGroup V] [Module ℂ V]
    (B : LinearMap.BilinForm ℂ V) (hBs : B.IsSymm) (hBnd : B.Nondegenerate)
    (N : Module.End ℂ V) (hNsa : ∀ x y, B (N x) y = B x (N y))
    {q : ℕ} (hq : N ^ q ≠ 0) :
    ∃ v : V, B v ((N ^ q) v) ≠ 0 := by
  by_contra hzero
  push Not at hzero
  obtain ⟨w, hw⟩ : ∃ w : V, (N ^ q) w ≠ 0 := by
    by_contra hw0; push Not at hw0; apply hq; ext x; exact hw0 x
  obtain ⟨z, hz⟩ : ∃ z : V, B z ((N ^ q) w) ≠ 0 := by
    by_contra hz0; push Not at hz0; exact hw (hBnd.2 ((N ^ q) w) hz0)
  have hpol : 2 * B z ((N ^ q) w) =
      B (z + w) ((N ^ q) (z + w)) - B z ((N ^ q) z) - B w ((N ^ q) w) := by
    simp only [map_add, LinearMap.add_apply]
    have hsym : B w ((N ^ q) z) = B z ((N ^ q) w) := by
      rw [← bilinform_pow_self_adjoint B N hNsa q, hBs.eq]
    rw [hsym]
    ring
  rw [hzero (z + w), hzero z, hzero w] at hpol
  norm_num at hpol
  exact hz hpol

private lemma exists_normalized_jordan_seed {V : Type*} [AddCommGroup V] [Module ℂ V]
    (B : LinearMap.BilinForm ℂ V) (N : Module.End ℂ V)
    (hNsa : ∀ x y, B (N x) y = B x (N y)) {q : ℕ} (hq1 : N ^ (q + 1) = 0)
    {v₀ : V} (hv₀ : B v₀ ((N ^ q) v₀) ≠ 0) :
    ∃ v : V, ∀ r : ℕ, B v ((N ^ r) v) = if r = q then 1 else 0 := by
  -- Step 1: Normalize the top pairing `B v₁ (N^q v₁) = 1`.
  have hpow_ge : ∀ s : ℕ, q + 1 ≤ s → N ^ s = 0 := fun s hs ↦ by
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hs
    rw [pow_add, hq1, zero_mul]
  obtain ⟨α, hα⟩ := IsAlgClosed.isSquare (B v₀ ((N ^ q) v₀))⁻¹
  let v₁ : V := α • v₀
  have hv₁ : B v₁ ((N ^ q) v₁) = 1 := by
    simp only [v₁, map_smul, LinearMap.smul_apply, smul_eq_mul]
    calc
      α * (α * B v₀ ((N ^ q) v₀)) = (α * α) * B v₀ ((N ^ q) v₀) := by ring
      _ = (B v₀ ((N ^ q) v₀))⁻¹ * B v₀ ((N ^ q) v₀) := by rw [← hα]
      _ = 1 := inv_mul_cancel₀ hv₀
  -- Step 2: Inductively annihilate lower pairings `B v (N^r v)` for `q - t ≤ r < q`.
  have hstep : ∀ t : ℕ, t ≤ q →
      ∃ v : V, B v ((N ^ q) v) = 1 ∧ ∀ r, q - t ≤ r → r < q → B v ((N ^ r) v) = 0 := by
    intro t
    induction t with
    | zero =>
      intro _
      exact ⟨v₁, hv₁, fun r hr1 hr2 ↦ absurd (hr1.trans_lt hr2) (lt_irrefl _)⟩
    | succ t ih =>
      intro ht
      obtain ⟨v, hvq, hvr⟩ := ih (Nat.le_of_succ_le ht)
      let m := q - (t + 1)
      let k := t + 1
      let c := -(B v ((N ^ m) v)) / 2
      let w := v + c • (N ^ k) v
      have hmk : m + k = q := Nat.sub_add_cancel ht
      have hexp : ∀ r : ℕ, m ≤ r →
          B w ((N ^ r) w) =
            B v ((N ^ r) v) + (2 * c) * B v ((N ^ (r + k)) v) +
              (c * c) * B v ((N ^ (r + 2 * k)) v) := by
        intro r _
        have h1 : (N ^ r) ((N ^ k) v) = (N ^ (r + k)) v := by
          rw [← mul_apply_eq_comp, ← pow_add]
        have h2 : B ((N ^ k) v) ((N ^ r) v) = B v ((N ^ (r + k)) v) := by
          rw [bilinform_pow_self_adjoint B N hNsa k, ← mul_apply_eq_comp, ← pow_add,
            add_comm k r]
        have h3 : B ((N ^ k) v) ((N ^ (r + k)) v) = B v ((N ^ (r + 2 * k)) v) := by
          rw [bilinform_pow_self_adjoint B N hNsa k, ← mul_apply_eq_comp, ← pow_add,
            show k + (r + k) = r + 2 * k by omega]
        simp only [w, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
          smul_eq_mul, h1]
        rw [h2, h3]
        ring
      refine ⟨w, ?_, fun r hr1 hr2 ↦ ?_⟩
      · rw [hexp q (by omega), hpow_ge (q + k) (by omega), hpow_ge (q + 2 * k) (by omega)]
        simpa using hvq
      · by_cases hrm : r = m
        · subst hrm
          rw [hexp m (le_refl _), hmk, hvq, hpow_ge (m + 2 * k) (by omega)]
          simp only [LinearMap.zero_apply, map_zero, mul_zero, add_zero]
          dsimp only [c]
          ring
        · have hrgt : q - t ≤ r := by omega
          rw [hexp r hr1, hvr r hrgt hr2, hpow_ge (r + k) (by omega),
            hpow_ge (r + 2 * k) (by omega)]
          simp
  -- Step 3: Conclude for all `r : ℕ` by trichotomy against `q`.
  obtain ⟨v, hvq, hvr⟩ := hstep q (le_refl q)
  refine ⟨v, fun r ↦ ?_⟩
  rcases lt_trichotomy r q with hr | rfl | hr
  · simp [Nat.ne_of_lt hr, hvr r (by omega) hr]
  · simp [hvq]
  · simp [Nat.ne_of_gt hr, hpow_ge r (by omega)]

private lemma exists_single_symmJordanBlock {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [Nontrivial V] (B : LinearMap.BilinForm ℂ V) (hBs : B.IsSymm)
    (hBnd : B.Nondegenerate) (N : Module.End ℂ V) (hNnil : IsNilpotent N)
    (hNsa : ∀ x y, B (N x) y = B x (N y)) :
    ∃ (p : ℕ) (W : Submodule ℂ V) (bW : Basis (Fin p) ℂ W),
      0 < p ∧
      (∀ r s : Fin p, B (bW r) (bW s) = if s = r.rev then 1 else 0) ∧
      (∀ r : Fin p,
        N (bW r) = if h : (r : ℕ) = 0 then 0 else (bW ⟨(r : ℕ) - 1, by omega⟩ : V)) ∧
      (∀ x ∈ W, N x ∈ W) ∧
      IsCompl W (B.orthogonal W) ∧
      (B.restrict (B.orthogonal W)).Nondegenerate ∧
      (∀ y ∈ B.orthogonal W, N y ∈ B.orthogonal W) ∧
      Module.finrank ℂ (B.orthogonal W) < Module.finrank ℂ V := by
  -- Step 1: Extract a normalized Jordan seed `v` at maximal nilpotency exponent `q`.
  obtain ⟨q, hq, hq1⟩ := exists_maximal_nilpotent_pow N hNnil
  obtain ⟨v₀, hv₀⟩ := exists_apply_pow_self_ne_zero B hBs hBnd N hNsa hq
  obtain ⟨v, hv⟩ := exists_normalized_jordan_seed B N hNsa hq1 hv₀
  -- Step 2: Build the dual-paired cyclic chain `u r = N^(q - r) v` and its span `W`.
  let u : Fin (q + 1) → V := fun r ↦ (N ^ (q - (r : ℕ))) v
  have hu_pair : ∀ r s : Fin (q + 1), B (u r) (u s) = if s = r.rev then 1 else 0 := by
    intro r s
    dsimp [u]
    rw [bilinform_pow_self_adjoint B N hNsa, ← mul_apply_eq_comp, ← pow_add, hv]
    refine if_congr ?_ rfl rfl
    have hrv := Fin.val_rev r
    have hrlt := r.isLt
    have hslt := s.isLt
    rw [Fin.ext_iff, hrv]
    omega
  have hu_li : LinearIndependent ℂ u := by
    rw [Fintype.linearIndependent_iff]
    intro c hc r
    have h0 : B (u r.rev) (∑ s : Fin (q + 1), c s • u s) = 0 := by rw [hc, map_zero]
    simp only [map_sum, map_smul, smul_eq_mul, hu_pair, Fin.rev_rev, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h0
    exact h0
  let W : Submodule ℂ V := Submodule.span ℂ (Set.range u)
  let bW : Basis (Fin (q + 1)) ℂ W := Module.Basis.span hu_li
  have hbW_coe : ∀ r : Fin (q + 1), (bW r : V) = u r := fun r ↦ by
    rw [Module.Basis.span_apply]
  -- Step 3: Verify `N`-invariance of `W` and split `V = W ⊕ W⊥`.
  have hu_act : ∀ r : Fin (q + 1),
      N (u r) = if h : (r : ℕ) = 0 then 0 else u ⟨(r : ℕ) - 1, by omega⟩ := by
    intro r
    dsimp [u]
    by_cases hr : (r : ℕ) = 0
    · simp only [hr, ↓reduceIte]
      rw [Nat.sub_zero, ← mul_apply_eq_comp, ← pow_succ', hq1, LinearMap.zero_apply]
    · simp only [hr, ↓reduceIte, ← mul_apply_eq_comp, ← pow_succ']
      congr 2; have hrlt := r.isLt; omega
  have hW_inv : ∀ x ∈ W, N x ∈ W := by
    have hle : W.map N ≤ W := by
      rw [Submodule.map_span_le]
      rintro _ ⟨r, rfl⟩
      rw [hu_act]
      split_ifs
      · exact Submodule.zero_mem W
      · exact Submodule.subset_span ⟨_, rfl⟩
    intro x hx
    exact hle (Submodule.mem_map_of_mem hx)
  have hdisj : Disjoint W (B.orthogonal W) := by
    rw [disjoint_iff, Submodule.eq_bot_iff]
    rintro x ⟨hxW, hxO⟩
    let xw : W := ⟨x, hxW⟩
    have hcoeff : ∀ r : Fin (q + 1), bW.repr xw r = 0 := fun r ↦ by
      have hsum := congrArg Subtype.val (bW.sum_repr xw).symm
      simp only [xw, Submodule.coe_sum, SetLike.val_smul, hbW_coe] at hsum
      have h0 : B (u r.rev) x = 0 := (B.mem_orthogonal_iff.mp hxO) (u r.rev)
        (Submodule.subset_span ⟨r.rev, rfl⟩)
      rw [hsum, map_sum] at h0
      simpa [hu_pair, Fin.rev_rev] using h0
    have hx0 : xw = 0 := bW.repr.injective (by ext r; simp [hcoeff r])
    exact congrArg Subtype.val hx0
  -- Step 4: Transfer nondegeneracy, `N`-invariance, and strict dimension drop to `W⊥`.
  have hcompl : IsCompl W (B.orthogonal W) :=
    (B.isCompl_orthogonal_iff_disjoint hBs.isRefl).mpr hdisj
  have hO_nd : (B.restrict (B.orthogonal W)).Nondegenerate :=
    B.nondegenerate_restrict_orthogonal_of_isCompl hBs.isRefl hBnd hcompl
  have hO_inv : ∀ y ∈ B.orthogonal W, N y ∈ B.orthogonal W := fun y hy x hx ↦ by
    rw [← hNsa]; exact (B.mem_orthogonal_iff.mp hy) (N x) (hW_inv x hx)
  have hu0_ne : (⟨u 0, Submodule.subset_span ⟨0, rfl⟩⟩ : W) ≠ 0 := by
    intro h0
    have hu0 : u 0 = 0 := congrArg Subtype.val h0
    have h1 := hu_pair 0 (0 : Fin (q + 1)).rev
    simp [hu0] at h1
  have hW_pos : 0 < Module.finrank ℂ W :=
    Module.finrank_pos_iff_exists_ne_zero.mpr ⟨_, hu0_ne⟩
  have hW_le : Module.finrank ℂ W ≤ Module.finrank ℂ V := W.finrank_le
  have hfin_eq : Module.finrank ℂ (B.orthogonal W) = Module.finrank ℂ V - Module.finrank ℂ W :=
    B.finrank_orthogonal hBnd W
  refine ⟨q + 1, W, bW, Nat.succ_pos q, fun r s ↦ ?_, fun r ↦ ?_, hW_inv, hcompl, hO_nd,
    hO_inv, by omega⟩
  · simpa [hbW_coe] using hu_pair r s
  · simpa [hbW_coe] using hu_act r

private noncomputable def sigmaConsEquiv {k : ℕ} (p : ℕ) (d : Fin k → ℕ) :
    (Fin p ⊕ (Σ i : Fin k, Fin (d i))) ≃
      (Σ i : Fin (k + 1), Fin (@Fin.cons k (fun _ ↦ ℕ) p d i)) where
  toFun
    | Sum.inl r => ⟨0, r⟩
    | Sum.inr ⟨i, s⟩ => ⟨i.succ, s⟩
  invFun x := Fin.cases (fun r ↦ Sum.inl r) (fun i s ↦ Sum.inr ⟨i, s⟩) x.1 x.2
  left_inv := by rintro (r | ⟨i, s⟩) <;> rfl
  right_inv := by rintro ⟨i, r⟩; cases i using Fin.cases <;> rfl

private lemma exists_nilpotent_symmJordanBasis :
    ∀ (n : ℕ) {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V],
      Module.finrank ℂ V = n →
      ∀ (B : LinearMap.BilinForm ℂ V), B.IsSymm → B.Nondegenerate →
      ∀ (N : Module.End ℂ V), IsNilpotent N → (∀ x y, B (N x) y = B x (N y)) →
      ∃ (k : ℕ) (d : Fin k → ℕ) (b : Basis (Σ i : Fin k, Fin (d i)) ℂ V),
        (∀ i, 0 < d i) ∧
        (∀ i j r s, B (b ⟨i, r⟩) (b ⟨j, s⟩) =
          if i = j then (if (s : ℕ) = (Fin.rev r : ℕ) then 1 else 0) else 0) ∧
        (∀ i (r : Fin (d i)), N (b ⟨i, r⟩) =
          if h : (r : ℕ) = 0 then 0 else b ⟨i, ⟨(r : ℕ) - 1, by omega⟩⟩) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ _ _ hfin B hBs hBnd N hNnil hNsa
    by_cases hn : n = 0
    · subst hn
      have hsub : Subsingleton V := Module.finrank_zero_iff.mp hfin
      exact ⟨0, Fin.elim0, Basis.empty V, fun i ↦ Fin.elim0 i,
        fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
    · -- Step 1: Split off one symmetric Jordan block `W` and restrict `B, N` to `W⊥`.
      have hnt : Nontrivial V := Module.finrank_pos_iff.mp (by rw [hfin]; omega)
      obtain ⟨p, W, bW, hp_pos, hbW_pair, hbW_act, hW_inv, hcompl, hO_nd, hO_inv, hlt⟩ :=
        exists_single_symmJordanBlock B hBs hBnd N hNnil hNsa
      let O := B.orthogonal W
      let BO := B.restrict O
      have hBO_symm : BO.IsSymm := hBs.restrict O
      let NO : Module.End ℂ O := N.restrict hO_inv
      have hNO_nil : IsNilpotent NO := by
        obtain ⟨m, hm⟩ := hNnil
        refine ⟨m, ?_⟩
        ext ⟨y, hy⟩
        have hpow : ((NO ^ m) ⟨y, hy⟩ : V) = (N ^ m) y := by
          clear hm
          induction m with
          | zero => rfl
          | succ m ihm =>
            rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp]
            change N ((NO ^ m) ⟨y, hy⟩ : V) = N ((N ^ m) y)
            rw [ihm]
        simp [hpow, hm]
      have hNO_sa : ∀ x y : O, BO (NO x) y = BO x (NO y) := fun x y ↦ hNsa x.1 y.1
      -- Step 2: Apply strong induction to `W⊥` and combine bases via `W × W⊥ ≃ₗ V`.
      obtain ⟨k', d', bO, hd'_pos, hbO_pair, hbO_act⟩ :=
        ih (Module.finrank ℂ O) (hfin ▸ hlt) rfl BO hBO_symm hO_nd NO hNO_nil hNO_sa
      let eW : (W × O) ≃ₗ[ℂ] V := Submodule.prodEquivOfIsCompl W O hcompl
      let d : Fin (k' + 1) → ℕ := @Fin.cons k' (fun _ ↦ ℕ) p d'
      let e := sigmaConsEquiv p d'
      let b : Basis (Σ i : Fin (k' + 1), Fin (d i)) ℂ V :=
        ((bW.prod bO).map eW).reindex e
      have hb_zero : ∀ r : Fin p, b ⟨0, r⟩ = (bW r : V) := fun r ↦ by
        simp [b, e, sigmaConsEquiv, eW]
      have hb_succ : ∀ (i : Fin k') (s : Fin (d' i)),
          b ⟨i.succ, s⟩ = (bO ⟨i, s⟩ : V) := fun i s ↦ by
        simp [b, e, sigmaConsEquiv, eW]
      have hzz : ∀ r' s' : Fin p,
          B (b ⟨0, r'⟩) (b ⟨0, s'⟩) = if (s' : ℕ) = (Fin.rev r' : ℕ) then 1 else 0 :=
        fun r' s' ↦ by
          rw [hb_zero r', hb_zero s', hbW_pair r' s']
          simp only [Fin.ext_iff]
      have hss : ∀ (i' j' : Fin k') (r' : Fin (d' i')) (s' : Fin (d' j')),
          B (b ⟨i'.succ, r'⟩) (b ⟨j'.succ, s'⟩) =
            if i'.succ = j'.succ then
              if (s' : ℕ) = (Fin.rev r' : ℕ) then 1 else 0
            else 0 := fun i' j' r' s' ↦ by
        rw [hb_succ i' r', hb_succ j' s']
        by_cases hij : i' = j'
        · subst hij
          simpa [BO] using hbO_pair i' i' r' s'
        · have hij' : i'.succ ≠ j'.succ := fun h ↦ hij (Fin.succ_inj.mp h)
          simpa [hij, hij', BO] using hbO_pair i' j' r' s'
      -- Step 3: Verify block sizes, Gram pairing, and nilpotent shift action on `b`.
      refine ⟨k' + 1, d, b, ?_, ?_, ?_⟩
      · intro i; cases i using Fin.cases with
        | zero => exact hp_pos
        | succ i => exact hd'_pos i
      · intro i j r s
        cases i using Fin.cases with
        | zero =>
          cases j using Fin.cases with
          | zero =>
            simp only [↓reduceIte]
            exact hzz r s
          | succ j =>
            dsimp only [d, Fin.cons_zero, Fin.cons_succ] at r s
            have hne : (0 : Fin (k' + 1)) ≠ j.succ := (Fin.succ_ne_zero j).symm
            simp only [hne, ↓reduceIte]
            rw [hb_zero r, hb_succ j s]
            exact hBs.eq _ _ ▸ (B.mem_orthogonal_iff.mp (bO ⟨j, s⟩).2) _ (bW r).2
        | succ i =>
          cases j using Fin.cases with
          | zero =>
            dsimp only [d, Fin.cons_zero, Fin.cons_succ] at r s
            simp only [Fin.succ_ne_zero, ↓reduceIte]
            rw [hb_succ i r, hb_zero s]
            exact hBs.eq _ _ ▸ (B.mem_orthogonal_iff.mp (bO ⟨i, r⟩).2) _ (bW s).2
          | succ j =>
            exact hss i j r s
      · intro i r
        cases i using Fin.cases with
        | zero =>
          dsimp only [d, Fin.cons_zero] at r
          rw [hb_zero r, hbW_act r]
          split_ifs with hr
          · rfl
          · exact (hb_zero _).symm
        | succ i =>
          dsimp only [d, Fin.cons_succ] at r
          rw [hb_succ i r]
          have hact : N (bO ⟨i, r⟩ : V) = (NO (bO ⟨i, r⟩) : V) := rfl
          rw [hact, hbO_act i r]
          split_ifs with hr
          · rfl
          · exact (hb_succ i _).symm

private lemma exists_symmJordan_collectedBasis {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsSymm) :
    ∃ (k : ℕ) (d : Fin k → ℕ) (μ : Fin k → ℂ)
      (u : Basis (Σ l : Fin k, Fin (d l)) ℂ (Fin n → ℂ)),
      (∀ l, 0 < d l) ∧
      (∀ l₁ l₂ r₁ r₂,
        u ⟨l₁, r₁⟩ ⬝ᵥ u ⟨l₂, r₂⟩ =
          if l₁ = l₂ then (if (r₂ : ℕ) = (Fin.rev r₁ : ℕ) then 1 else 0) else 0) ∧
      (∀ l (r : Fin (d l)),
        A *ᵥ u ⟨l, r⟩ = μ l • u ⟨l, r⟩ +
          if h : (r : ℕ) = 0 then 0 else u ⟨l, ⟨(r : ℕ) - 1, by omega⟩⟩) := by
  classical
  -- Step 1: Decompose `ℂⁿ` into its finitely many nonzero generalized eigenspaces.
  let V := Fin n → ℂ
  let f : Module.End ℂ V := Matrix.toLin' A
  let B : LinearMap.BilinForm ℂ V := Matrix.toBilin' 1
  have hB_apply : ∀ x y : V, B x y = x ⬝ᵥ y := fun x y ↦ by
    dsimp [B]
    rw [Matrix.toBilin'_apply', Matrix.one_mulVec]
  have hBs : B.IsSymm := ⟨fun x y ↦ by rw [hB_apply, hB_apply, dotProduct_comm]⟩
  have hBnd : B.Nondegenerate := by
    refine ⟨fun x hx ↦ dotProduct_eq_zero x fun y ↦ ?_,
        fun y hy ↦ dotProduct_eq_zero y fun x ↦ ?_⟩
    · simpa [hB_apply] using hx y
    · simpa [hB_apply, dotProduct_comm] using hy x
  have hf_sa : ∀ x y : V, B (f x) y = B x (f y) := fun x y ↦ by
    rw [hB_apply, hB_apply]
    change (A *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (A *ᵥ y)
    rw [dotProduct_mulVec, ← mulVec_transpose, hA.eq, dotProduct_comm]
  have htop : ⨆ μ : ℂ, f.maxGenEigenspace μ = ⊤ := Module.End.iSup_maxGenEigenspace_eq_top f
  have hind : iSupIndep f.maxGenEigenspace := f.independent_maxGenEigenspace
  have hfin : {μ : ℂ | f.maxGenEigenspace μ ≠ ⊥}.Finite :=
    WellFoundedGT.finite_ne_bot_of_iSupIndep hind
  let s := hfin.toFinset
  let k₀ := s.card
  let e₀ : Fin k₀ ≃ s := s.equivFin.symm
  let μ₀ : Fin k₀ → ℂ := fun i ↦ (e₀ i).1
  let P : Fin k₀ → Submodule ℂ V := fun i ↦ f.maxGenEigenspace (μ₀ i)
  have hμ₀_inj : Function.Injective μ₀ := fun i j hij ↦ e₀.injective (Subtype.ext hij)
  have hP_int : DirectSum.IsInternal P := by
    rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
    refine ⟨hind.comp hμ₀_inj, le_antisymm le_top ?_⟩
    rw [← htop]
    refine iSup_le fun ν ↦ ?_
    by_cases hν : f.maxGenEigenspace ν = ⊥
    · simp [hν]
    · have hmem : ν ∈ s := hfin.mem_toFinset.mpr hν
      have hEq : ν = μ₀ (e₀.symm ⟨ν, hmem⟩) := by simp [μ₀]
      rw [hEq]
      exact le_iSup P _
  -- Step 2: Obtain a nilpotent symmetric Jordan basis on each generalized eigenspace `P i`.
  have hblock : ∀ i : Fin k₀,
      ∃ (m : ℕ) (d_sub : Fin m → ℕ)
        (b : Basis (Σ a : Fin m, Fin (d_sub a)) ℂ (P i)),
        (∀ a, 0 < d_sub a) ∧
        (∀ a₁ a₂ (r₁ : Fin (d_sub a₁)) (r₂ : Fin (d_sub a₂)), B (b ⟨a₁, r₁⟩) (b ⟨a₂, r₂⟩) =
          if a₁ = a₂ then (if (r₂ : ℕ) = (Fin.rev r₁ : ℕ) then 1 else 0) else 0) ∧
        (∀ a (r : Fin (d_sub a)),
          f (b ⟨a, r⟩) = μ₀ i • (b ⟨a, r⟩ : V) +
            if h : (r : ℕ) = 0 then 0 else (b ⟨a, ⟨(r : ℕ) - 1, by omega⟩⟩ : V)) := by
    intro i
    have hPi_nd : (B.restrict (P i)).Nondegenerate :=
      bilinform_nondegenerate_restrict_maxGenEigenspace B hBs hBnd f hf_sa htop (μ₀ i)
    have hPi_inv := f.mapsTo_maxGenEigenspace_of_comm (Algebra.mul_sub_algebraMap_commutes f (μ₀ i))
      (μ₀ i)
    let Ni : Module.End ℂ (P i) := (f - algebraMap ℂ (Module.End ℂ V) (μ₀ i)).restrict hPi_inv
    have hNi_nil : IsNilpotent Ni := f.isNilpotent_restrict_maxGenEigenspace_sub_algebraMap (μ₀ i)
    have hNi_sa : ∀ x y : P i, (B.restrict (P i)) (Ni x) y = (B.restrict (P i)) x (Ni y) := by
      intro x y
      change B ((f - algebraMap ℂ (Module.End ℂ V) (μ₀ i)) x.1) y.1 =
        B x.1 ((f - algebraMap ℂ (Module.End ℂ V) (μ₀ i)) y.1)
      simp only [LinearMap.sub_apply, Module.algebraMap_end_apply, map_sub, map_smul,
        LinearMap.smul_apply, smul_eq_mul]
      rw [hf_sa]
    obtain ⟨m, d_sub, b, hd_pos, hb_pair, hb_act⟩ :=
      exists_nilpotent_symmJordanBasis (Module.finrank ℂ (P i)) rfl (B.restrict (P i))
        (hBs.restrict (P i)) hPi_nd Ni hNi_nil hNi_sa
    refine ⟨m, d_sub, b, hd_pos, fun a₁ a₂ r₁ r₂ ↦ ?_, fun a r ↦ ?_⟩
    · simpa using hb_pair a₁ a₂ r₁ r₂
    · have hNi_apply : (Ni (b ⟨a, r⟩) : V) = f (b ⟨a, r⟩) - μ₀ i • (b ⟨a, r⟩ : V) := rfl
      have hact := congrArg Subtype.val (hb_act a r)
      rw [hNi_apply] at hact
      have hsum := eq_add_of_sub_eq' hact
      rw [hsum]
      by_cases hr : (r : ℕ) = 0
      · simp only [hr, ↓reduceDIte, Submodule.coe_zero, add_zero]
      · simp only [hr, ↓reduceDIte]
  -- Step 3: Reindex the collected basis across all blocks into `Fin k`.
  choose m d_sub u_sub hu_pos hu_pair hu_act using hblock
  let k := Fintype.card (Σ i : Fin k₀, Fin (m i))
  let e_idx : (Σ i : Fin k₀, Fin (m i)) ≃ Fin k := Fintype.equivFin _
  let d : Fin k → ℕ := fun l ↦ d_sub (e_idx.symm l).1 (e_idx.symm l).2
  let μ : Fin k → ℂ := fun l ↦ μ₀ (e_idx.symm l).1
  let wrap : (p : Σ i : Fin k₀, Fin (m i)) → Fin (d_sub p.1 p.2) →
      (Σ i : Fin k₀, Σ a : Fin (m i), Fin (d_sub i a)) :=
    fun p r ↦ ⟨p.1, p.2, r⟩
  have hwrap_cast : ∀ (p q : Σ i : Fin k₀, Fin (m i)) (h : p = q) (r : Fin (d_sub q.1 q.2)),
      wrap p (cast (congrArg (fun x ↦ Fin (d_sub x.1 x.2)) h.symm) r) = wrap q r := by
    rintro p q rfl r; rfl
  let e_tot : (Σ l : Fin k, Fin (d l)) ≃ (Σ i : Fin k₀, Σ a : Fin (m i), Fin (d_sub i a)) :=
    { toFun := fun ⟨l, r⟩ ↦ ⟨(e_idx.symm l).1, (e_idx.symm l).2, r⟩
      invFun := fun ⟨i, a, r⟩ ↦
        ⟨e_idx ⟨i, a⟩,
          cast (congrArg (fun x ↦ Fin (d_sub x.1 x.2)) (e_idx.symm_apply_apply ⟨i, a⟩).symm) r⟩
      left_inv := by
        rintro ⟨l, r⟩
        refine Sigma.ext (e_idx.apply_symm_apply l) ?_
        exact cast_heq _ r
      right_inv := by
        rintro ⟨i, a, r⟩
        exact hwrap_cast (e_idx.symm (e_idx ⟨i, a⟩)) ⟨i, a⟩ (e_idx.symm_apply_apply ⟨i, a⟩) r }
  let u : Basis (Σ l : Fin k, Fin (d l)) ℂ V := (hP_int.collectedBasis u_sub).reindex e_tot.symm
  have hu_val : ∀ l (r : Fin (d l)),
      u ⟨l, r⟩ = (u_sub (e_idx.symm l).1 ⟨(e_idx.symm l).2, r⟩ : V) := fun l r ↦ by
    simp only [u, Basis.reindex_apply, e_tot, DirectSum.IsInternal.collectedBasis_coe]
    rfl
  refine ⟨k, d, μ, u, fun l ↦ hu_pos _ _, ?_, ?_⟩
  · intro l₁ l₂ r₁ r₂
    rw [← hB_apply, hu_val, hu_val]
    by_cases hl : l₁ = l₂
    · subst hl
      simpa using hu_pair (e_idx.symm l₁).1 (e_idx.symm l₁).2 (e_idx.symm l₁).2 r₁ r₂
    · have hne : e_idx.symm l₁ ≠ e_idx.symm l₂ := fun h ↦ hl (e_idx.symm.injective h)
      by_cases hi : (e_idx.symm l₁).1 = (e_idx.symm l₂).1
      · have hstep : ∀ (p q : Σ i : Fin k₀, Fin (m i)), p ≠ q → p.1 = q.1 →
            ∀ (r₁' : Fin (d_sub p.1 p.2)) (r₂' : Fin (d_sub q.1 q.2)),
              B (u_sub p.1 ⟨p.2, r₁'⟩) (u_sub q.1 ⟨q.2, r₂'⟩) = 0 := by
          rintro ⟨i₁, a₁⟩ ⟨i₂, a₂⟩ hpq rfl r₁' r₂'
          have ha : a₁ ≠ a₂ := fun h ↦ hpq (congrArg (Sigma.mk i₁) h)
          simpa [ha] using hu_pair i₁ a₁ a₂ r₁' r₂'
        simp only [hl, ↓reduceIte]
        exact hstep _ _ hne hi r₁ r₂
      · simp only [hl, ↓reduceIte]
        exact bilinform_maxGenEigenspace_ortho B f hf_sa (fun h ↦ hi (hμ₀_inj h))
          (Subtype.mem _) (Subtype.mem _)
  · intro l r
    have hf_u : f (u ⟨l, r⟩) = A *ᵥ u ⟨l, r⟩ := by
      dsimp only [f]
      rw [Matrix.toLin'_apply', Matrix.mulVecLin_apply]
    rw [← hf_u, hu_val, hu_act (e_idx.symm l).1 (e_idx.symm l).2 r]
    split_ifs with hr <;> simp only [μ, hu_val, add_zero]

private lemma orthConj_of_symmJordan_basis {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    {d : Fin k → ℕ} {μ : Fin k → ℂ} (u : Basis (Σ l : Fin k, Fin (d l)) ℂ (Fin n → ℂ))
    (hu_dot : ∀ l₁ l₂ (r₁ : Fin (d l₁)) (r₂ : Fin (d l₂)),
      u ⟨l₁, r₁⟩ ⬝ᵥ u ⟨l₂, r₂⟩ =
        if l₁ = l₂ then (if (r₂ : ℕ) = (Fin.rev r₁ : ℕ) then 1 else 0) else 0)
    (hu_mulVec : ∀ l (r : Fin (d l)),
      A *ᵥ u ⟨l, r⟩ = μ l • u ⟨l, r⟩ +
        if h : (r : ℕ) = 0 then 0 else u ⟨l, ⟨(r : ℕ) - 1, by omega⟩⟩) :
    ∃ (e : (Σ i : Fin k, Fin (d i)) ≃ Fin n) (R : Matrix (Fin n) (Fin n) ℂ),
      ∑ i, d i = n ∧
      R ∈ Matrix.orthogonalGroup (Fin n) ℂ ∧
      Rᵀ * A * R =
        (Matrix.blockDiagonal' fun i ↦ μ i • 1 + symmJordanBlock (d i)).reindex e e := by
  -- Step 1: Assemble basis matrix `U_n`, reference Jordan basis `W_n`, and `R = U_n * W_n⁻¹`.
  have hcard : Fintype.card (Σ l : Fin k, Fin (d l)) = n := by
    rw [← Module.finrank_eq_card_basis u, Module.finrank_fin_fun]
  have hsum_d : ∑ i, d i = n := by simpa [Fintype.card_sigma] using hcard
  let e : (Σ l : Fin k, Fin (d l)) ≃ Fin n := Fintype.equivOfCardEq (by simp [hcard])
  let U_n : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun row col ↦ u (e.symm col) row
  let W : Matrix (Σ l : Fin k, Fin (d l)) (Σ l : Fin k, Fin (d l)) ℂ :=
    Matrix.blockDiagonal' fun l ↦ symmJordanBasisMatrix (d l)
  let W_n : Matrix (Fin n) (Fin n) ℂ := W.reindex e e
  have hW_unit : IsUnit W_n := by
    have hpi : IsUnit (fun l : Fin k ↦ symmJordanBasisMatrix (d l)) :=
      Pi.isUnit_iff.mpr fun l ↦ isUnit_symmJordanBasisMatrix (d l)
    have hW : IsUnit W := hpi.map (Matrix.blockDiagonal'RingHom (fun l ↦ Fin (d l)) ℂ)
    exact hW.map (Matrix.reindexRingEquiv ℂ e).toMonoidHom
  let W_inv : Matrix (Fin n) (Fin n) ℂ := hW_unit.unit⁻¹.1
  have hWW_inv : W_n * W_inv = 1 := hW_unit.mul_val_inv
  have hW_invW : W_inv * W_n = 1 := hW_unit.val_inv_mul
  let R : Matrix (Fin n) (Fin n) ℂ := U_n * W_inv
  -- Step 2: Deduce `U_nᵀ * U_n = W_nᵀ * W_n` and hence `R ∈ O_n(ℂ)`.
  have hUTU : U_nᵀ * U_n = W_nᵀ * W_n := by
    ext a b
    have hu_ab : (U_nᵀ * U_n) a b = u (e.symm a) ⬝ᵥ u (e.symm b) := rfl
    have hw_ab : (W_nᵀ * W_n) a b = (Wᵀ * W) (e.symm a) (e.symm b) := by
      change (Wᵀ.reindex e e * W.reindex e e) a b = (Wᵀ * W) (e.symm a) (e.symm b)
      rw [← Matrix.coe_reindexRingEquiv ℂ e, ← map_mul, Matrix.coe_reindexRingEquiv,
        Matrix.reindex_apply, Matrix.submatrix_apply]
    rw [hu_ab, hw_ab]
    have hWTW : Wᵀ * W =
        Matrix.blockDiagonal' fun l ↦
          (symmJordanBasisMatrix (d l))ᵀ * symmJordanBasisMatrix (d l) := by
      dsimp only [W]
      rw [Matrix.blockDiagonal'_transpose, ← Matrix.blockDiagonal'_mul]
    rw [hWTW, Matrix.blockDiagonal'_apply]
    rcases hx : e.symm a with ⟨l₁, r₁⟩
    rcases hy : e.symm b with ⟨l₂, r₂⟩
    rw [hu_dot]
    by_cases hl : l₁ = l₂
    · subst hl
      simp only [↓reduceIte, ↓reduceDIte, transpose_mul_symmJordanBasisMatrix,
        Matrix.of_apply, cast_eq]
      refine if_congr ?_ rfl rfl
      rw [Fin.ext_iff]
    · simp [hl]
  have hR_orth : R ∈ Matrix.orthogonalGroup (Fin n) ℂ := by
    rw [Matrix.mem_orthogonalGroup_iff']
    calc
      Rᵀ * R = (W_invᵀ * (U_nᵀ * U_n)) * W_inv := by
        simp [R, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = (W_invᵀ * (W_nᵀ * W_n)) * W_inv := by rw [hUTU]
      _ = (W_n * W_inv)ᵀ * (W_n * W_inv) := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hWW_inv, Matrix.transpose_one, Matrix.one_mul]
  -- Step 3: Compare actions on `W_n` columns (`A * R * W_n = R * J_n * W_n`) to conclude.
  let J : Matrix (Σ l : Fin k, Fin (d l)) (Σ l : Fin k, Fin (d l)) ℂ :=
    Matrix.blockDiagonal' fun l ↦ μ l • 1 + symmJordanBlock (d l)
  let J_n : Matrix (Fin n) (Fin n) ℂ := J.reindex e e
  have hRW : R * W_n = U_n := by
    dsimp only [R]
    rw [Matrix.mul_assoc, hW_invW, Matrix.mul_one]
  have hARW : A * R * W_n = R * J_n * W_n := by
    ext row col
    rw [Matrix.mul_assoc A R W_n, Matrix.mul_assoc R J_n W_n]
    change (A *ᵥ ((R * W_n).col col)) row = (R *ᵥ (J_n *ᵥ (W_n.col col))) row
    rw [hRW]
    have hUcol : ∀ c : Fin n, U_n.col c = u (e.symm c) := fun _ ↦ rfl
    have hJW_block : ∀ (l l' : Fin k) (r : Fin (d l)) (r' : Fin (d l')),
        (J *ᵥ (W.col ⟨l, r⟩)) ⟨l', r'⟩ =
          if hl : l' = l then
            ((μ l • 1 + symmJordanBlock (d l)) *ᵥ symmJordanBasis (d l) r)
              (cast (congrArg (fun x ↦ Fin (d x)) hl) r')
          else 0 := by
      intro l l' r r'
      simp only [Matrix.mulVec, dotProduct, Matrix.col_apply, J, W, Matrix.blockDiagonal'_apply]
      rw [Fintype.sum_sigma, Finset.sum_eq_single l]
      · by_cases hl : l' = l
        · subst hl
          simp
        · simp [hl]
      · intro l'' _ hl''
        exact Finset.sum_eq_zero fun r'' _ ↦ by
          have hne : ¬ (l'' = l) := hl''
          simp [hne]
      · intro hl; exact absurd (Finset.mem_univ l) hl
    have hJW : ∀ c : Fin n,
        J_n *ᵥ (W_n.col c) =
          μ (e.symm c).1 • W_n.col c +
            if h : ((e.symm c).2 : ℕ) = 0 then 0
            else W_n.col (e ⟨(e.symm c).1, ⟨((e.symm c).2 : ℕ) - 1, by omega⟩⟩) := by
      intro c
      ext d_idx
      have hmul : (J_n *ᵥ (W_n.col c)) d_idx = (J *ᵥ (W.col (e.symm c))) (e.symm d_idx) := by
        simp only [Matrix.mulVec, dotProduct, Matrix.col_apply]
        refine Fintype.sum_equiv e.symm _ _ fun x ↦ ?_
        simp [J_n, W_n]
      rw [hmul, show (J *ᵥ (W.col (e.symm c))) (e.symm d_idx) =
          (J *ᵥ (W.col ⟨(e.symm c).1, (e.symm c).2⟩)) ⟨(e.symm d_idx).1, (e.symm d_idx).2⟩
          from rfl,
        hJW_block]
      have hsub : ∀ (l l' : Fin k) (r : Fin (d l)) (r' : Fin (d l')) (c' d' : Fin n),
          e.symm c' = ⟨l, r⟩ → e.symm d' = ⟨l', r'⟩ →
          (if hl : l' = l then
            ((μ l • 1 + symmJordanBlock (d l)) *ᵥ symmJordanBasis (d l) r)
              (cast (congrArg (fun x ↦ Fin (d x)) hl) r')
          else 0) =
          (μ l • W_n.col c' +
            if h : (r : ℕ) = 0 then 0
            else W_n.col (e ⟨l, ⟨(r : ℕ) - 1, by omega⟩⟩)) d' := by
        intro l l' r r' c' d' hc' hd'
        by_cases hl : l' = l
        · subst hl
          simp only [↓reduceDIte]
          rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, symmJordanBlock_mulVec_eq]
          by_cases hr0 : (r : ℕ) = 0
          · simp [hr0, W_n, W, hc', hd', symmJordanBasisMatrix_apply]
          · simp [hr0, W_n, W, hc', hd', symmJordanBasisMatrix_apply, Matrix.blockDiagonal'_apply]
        · by_cases hr0 : (r : ℕ) = 0 <;>
            simp [hl, hr0, W_n, W, hc', hd', Matrix.blockDiagonal'_apply]
      exact hsub (e.symm c).1 (e.symm d_idx).1 (e.symm c).2 (e.symm d_idx).2 c d_idx rfl rfl
    rw [hUcol, hJW, Matrix.mulVec_add, Matrix.mulVec_smul]
    have hRW_col : ∀ c', R *ᵥ (W_n.col c') = u (e.symm c') := fun c' ↦ by
      have hcol : R *ᵥ (W_n.col c') = (R * W_n).col c' := rfl
      rw [hcol, hRW]
      rfl
    rw [hRW_col]
    split_ifs with hr0
    · simp only [Matrix.mulVec_zero, add_zero]
      rw [hu_mulVec (e.symm col).1 (e.symm col).2]
      simp [hr0]
    · rw [hRW_col, e.symm_apply_apply, hu_mulVec (e.symm col).1 (e.symm col).2]
      simp [hr0]
  have hAR : A * R = R * J_n := by
    calc
      A * R = (A * R * W_n) * W_inv := by rw [Matrix.mul_assoc, hWW_inv, Matrix.mul_one]
      _ = (R * J_n * W_n) * W_inv := by rw [hARW]
      _ = R * J_n := by rw [Matrix.mul_assoc, hWW_inv, Matrix.mul_one]
  have hconj : Rᵀ * A * R = J_n := by
    rw [Matrix.mul_assoc, hAR, ← Matrix.mul_assoc,
      (Matrix.mem_orthogonalGroup_iff' (Fin n) ℂ).mp hR_orth, Matrix.one_mul]
  exact ⟨e, R, hsum_d, hR_orth, hconj⟩

/-- Every complex symmetric matrix is complex-orthogonally congruent to a direct sum of
symmetric Jordan blocks `μᵢ • 1 + symmJordanBlock (dᵢ)`. -/
theorem exists_orth_conj_symmJordanBlock {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsSymm) :
    ∃ (k : ℕ) (d : Fin k → ℕ) (μ : Fin k → ℂ)
      (e : (Σ i : Fin k, Fin (d i)) ≃ Fin n) (R : Matrix (Fin n) (Fin n) ℂ),
      (∀ i, 0 < d i) ∧
      ∑ i, d i = n ∧
      R ∈ Matrix.orthogonalGroup (Fin n) ℂ ∧
      Rᵀ * A * R =
        (Matrix.blockDiagonal' fun i ↦ μ i • 1 + symmJordanBlock (d i)).reindex e e := by
  obtain ⟨k, d, μ, u, hd_pos, hu_dot, hu_mulVec⟩ := exists_symmJordan_collectedBasis hA
  obtain ⟨e, R, hsum_d, hR_orth, hconj⟩ := orthConj_of_symmJordan_basis u hu_dot hu_mulVec
  exact ⟨k, d, μ, e, R, hd_pos, hsum_d, hR_orth, hconj⟩

/-- Every invertible complex symmetric matrix `A` admits a complex symmetric, invertible,
commuting matrix square root `S` with `S ^ 2 = A`. -/
theorem exists_symm_commute_sqrt_of_isSymm {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsSymm) (hdet : IsUnit A.det) :
    ∃ S : Matrix (Fin n) (Fin n) ℂ, S.IsSymm ∧ S ^ 2 = A ∧ IsUnit S.det ∧ Commute S A := by
  -- Step 1: Conjugate `A` orthogonally to symmetric Jordan form `J`.
  obtain ⟨k, d, μ, e, R, hd_pos, _, hR_orth, hconj⟩ := exists_orth_conj_symmJordanBlock hA
  have hRtR : Rᵀ * R = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℂ).mp hR_orth
  have hRRt : R * Rᵀ = 1 := mul_eq_one_comm.mpr hRtR
  let J : Matrix (Σ i : Fin k, Fin (d i)) (Σ i : Fin k, Fin (d i)) ℂ :=
    Matrix.blockDiagonal' fun i ↦ μ i • 1 + symmJordanBlock (d i)
  have hA_eq : A = R * J.reindex e e * Rᵀ := by
    calc
      A = (R * Rᵀ) * A * (R * Rᵀ) := by rw [hRRt, Matrix.one_mul, Matrix.mul_one]
      _ = R * (Rᵀ * A * R) * Rᵀ := by simp only [Matrix.mul_assoc]
      _ = R * J.reindex e e * Rᵀ := by rw [hconj]
  -- Step 2: Deduce invertibility of `J` and hence `μ i ≠ 0` for every block.
  have hJ_unit : IsUnit J := by
    have hA_unit : IsUnit A := (Matrix.isUnit_iff_isUnit_det A).mpr hdet
    have hR_unit : IsUnit R := ⟨⟨R, Rᵀ, hRRt, hRtR⟩, rfl⟩
    have hRt_unit : IsUnit Rᵀ := ⟨⟨Rᵀ, R, hRtR, hRRt⟩, rfl⟩
    have hJ_re : IsUnit (J.reindex e e) := by
      have hJ_conj : J.reindex e e = Rᵀ * A * R := hconj.symm
      rw [hJ_conj]
      exact (hRt_unit.mul hA_unit).mul hR_unit
    have hJ_eq : (Matrix.reindexRingEquiv ℂ e).symm (J.reindex e e) = J :=
      (Matrix.reindexRingEquiv ℂ e).symm_apply_apply J
    exact hJ_eq ▸ hJ_re.map (Matrix.reindexRingEquiv ℂ e).symm.toMonoidHom
  have hμ_ne : ∀ i : Fin k, μ i ≠ 0 := by
    intro i hi
    have hne_d : ∀ j, NeZero (d j) := fun j ↦ ⟨Nat.ne_of_gt (hd_pos j)⟩
    let v : (Σ l : Fin k, Fin (d l)) → ℂ := fun ⟨l, r⟩ ↦
      if hl : l = i then symmJordanBasis (d i) 0 (cast (congrArg (fun x ↦ Fin (d x)) hl) r)
      else 0
    have hJv : J *ᵥ v = 0 := by
      ext ⟨l, r⟩
      simp only [J, Matrix.mulVec, dotProduct, Matrix.blockDiagonal'_apply, Fintype.sum_sigma,
        Pi.zero_apply]
      by_cases hl : l = i
      · subst hl
        rw [Finset.sum_eq_single l]
        · have hsub : ((μ l • 1 + symmJordanBlock (d l)) *ᵥ symmJordanBasis (d l) 0) r = 0 := by
            rw [Matrix.add_mulVec, hi, zero_smul, Matrix.zero_mulVec, zero_add,
              symmJordanBlock_mulVec_eq]
            simp
          simpa [v, Matrix.mulVec, dotProduct] using hsub
        · intro l' _ hl'
          exact Finset.sum_eq_zero fun r' _ ↦ by
            have hne : ¬ l = l' := hl'.symm
            simp [hne]
        · intro h; exact absurd (Finset.mem_univ l) h
      · exact Finset.sum_eq_zero fun l' _ ↦ Finset.sum_eq_zero fun r' _ ↦ by
          by_cases hll' : l = l'
          · subst hll'; simp [v, hl]
          · simp [hll']
    obtain ⟨J_inv, hJ_inv⟩ := hJ_unit
    have hv_zero : v = 0 := by
      calc
        v = (1 : Matrix (Σ l : Fin k, Fin (d l)) (Σ l : Fin k, Fin (d l)) ℂ) *ᵥ v :=
              (Matrix.one_mulVec v).symm
        _ = (↑J_inv⁻¹ * J) *ᵥ v := by rw [← hJ_inv, Units.inv_mul]
        _ = ↑J_inv⁻¹ *ᵥ (J *ᵥ v) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [hJv, Matrix.mulVec_zero]
    have hv_i : symmJordanBasis (d i) 0 = 0 := by
      ext r
      have hv_ir := congrFun hv_zero ⟨i, r⟩
      simpa [v] using hv_ir
    exact symmJordanBasis_ne_zero (d i) 0 hv_i
  -- Step 3: Assemble blockwise square roots `S₀` and transport back via `R * S₀^e * Rᵀ`.
  have hsq : ∀ i : Fin k, ∃ sqμ : ℂ, sqμ ^ 2 = μ i := fun i ↦ by
    obtain ⟨z, hz⟩ := IsAlgClosed.isSquare (μ i)
    exact ⟨z, by rw [sq, hz]⟩
  choose sqμ hsqμ using hsq
  let S₀ : Matrix (Σ i : Fin k, Fin (d i)) (Σ i : Fin k, Fin (d i)) ℂ :=
    Matrix.blockDiagonal' fun i ↦ symmJordanSqrt (d i) (μ i) (sqμ i)
  let S : Matrix (Fin n) (Fin n) ℂ := R * S₀.reindex e e * Rᵀ
  have hS_symm : S.IsSymm := by
    have hS₀_symm : S₀.IsSymm := by
      rw [IsSymm, Matrix.blockDiagonal'_transpose]
      congr 1; funext i
      exact (isSymm_symmJordanSqrt (d i) (μ i) (sqμ i)).eq
    dsimp only [S]
    rw [IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      (hS₀_symm.reindex e).eq, Matrix.mul_assoc]
  have hS_sq : S ^ 2 = A := by
    have hS₀_sq : S₀ ^ 2 = J := by
      simp only [S₀, sq, ← Matrix.blockDiagonal'_mul]
      refine congrArg Matrix.blockDiagonal' (funext fun i ↦ ?_)
      rw [← sq, symmJordanSqrt_sq (d i) (hμ_ne i) (hsqμ i)]
    calc
      S ^ 2 = (R * S₀.reindex e e * Rᵀ) * (R * S₀.reindex e e * Rᵀ) := sq S
      _ = R * (S₀.reindex e e * (Rᵀ * R) * S₀.reindex e e) * Rᵀ := by
            simp only [Matrix.mul_assoc]
      _ = R * (S₀ ^ 2).reindex e e * Rᵀ := by
            rw [hRtR, Matrix.mul_one, ← sq, ← Matrix.coe_reindexRingEquiv ℂ e,
              ← map_pow (Matrix.reindexRingEquiv ℂ e) S₀ 2, Matrix.coe_reindexRingEquiv]
      _ = A := by rw [hS₀_sq, hA_eq]
  have hS_det : IsUnit S.det := by
    have hsq_det : S.det ^ 2 = A.det := by rw [← Matrix.det_pow, hS_sq]
    exact isUnit_of_mul_isUnit_left (by rw [← sq, hsq_det]; exact hdet)
  have hS_comm : Commute S A := by
    rw [← hS_sq]
    exact (Commute.pow_self S 2).symm
  exact ⟨S, hS_symm, hS_sq, hS_det, hS_comm⟩

/-- Every invertible perturbation `1 - z • A` of a complex symmetric matrix `A` admits a
complex symmetric, invertible square root `S` with `S ^ 2 = 1 - z • A` that commutes with `A`. -/
theorem exists_symm_commute_sqrt_sub_smul {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsSymm) (z : ℂ) (hdet : IsUnit (1 - z • A).det) :
    ∃ S : Matrix (Fin n) (Fin n) ℂ,
      S.IsSymm ∧ S ^ 2 = 1 - z • A ∧ IsUnit S.det ∧ Commute S A := by
  by_cases hz : z = 0
  · subst hz
    refine ⟨1, isSymm_one, by simp, by simp, Commute.one_left A⟩
  · have hsymm : (1 - z • A).IsSymm := isSymm_one.sub (hA.smul z)
    obtain ⟨S, hS_symm, hS_sq, hS_det, hS_comm⟩ := exists_symm_commute_sqrt_of_isSymm hsymm hdet
    have hSA : Commute S A := by
      have hsub : Commute S (z • A) := by
        have hsub_one := (Commute.one_right S).sub_right hS_comm
        simpa [sub_sub_cancel] using hsub_one
      have hmul : z • (S * A) = z • (A * S) := by
        rw [← Matrix.mul_smul, ← Matrix.smul_mul]
        exact hsub.eq
      exact smul_right_injective (Matrix (Fin n) (Fin n) ℂ) hz hmul
    exact ⟨S, hS_symm, hS_sq, hS_det, hSA⟩

end SymmJordanForm

/-! ### Part 5: Concrete Non-Diagonalizable Symmetric Witnesses -/

section Witnesses

/-- Concrete `2 × 2` complex symmetric nilpotent matrix `[[1, i], [i, -1]]`. -/
@[expose] def symmNilpotentWitnessTwo : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1
    | 0, 1 => Complex.I
    | 1, 0 => Complex.I
    | 1, 1 => -1

/-- Entrywise evaluation of `Matrix.symmNilpotentWitnessTwo`. -/
@[simp]
theorem symmNilpotentWitnessTwo_apply (i j : Fin 2) :
    symmNilpotentWitnessTwo i j =
      match i, j with
      | 0, 0 => 1
      | 0, 1 => Complex.I
      | 1, 0 => Complex.I
      | 1, 1 => -1 :=
  rfl

/-- Complex orthogonal matrix conjugating `symmNilpotentWitnessTwo` to `symmJordanBlock 2`. -/
@[expose] noncomputable def symmNilpotentWitnessTwoOrth : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 3 / (2 * Complex.ofReal (Real.sqrt 2))
    | 0, 1 => Complex.I / (2 * Complex.ofReal (Real.sqrt 2))
    | 1, 0 => Complex.I / (2 * Complex.ofReal (Real.sqrt 2))
    | 1, 1 => -3 / (2 * Complex.ofReal (Real.sqrt 2))

/-- Entrywise evaluation of `Matrix.symmNilpotentWitnessTwoOrth`. -/
@[simp]
theorem symmNilpotentWitnessTwoOrth_apply (i j : Fin 2) :
    symmNilpotentWitnessTwoOrth i j =
      match i, j with
      | 0, 0 => 3 / (2 * Complex.ofReal (Real.sqrt 2))
      | 0, 1 => Complex.I / (2 * Complex.ofReal (Real.sqrt 2))
      | 1, 0 => Complex.I / (2 * Complex.ofReal (Real.sqrt 2))
      | 1, 1 => -3 / (2 * Complex.ofReal (Real.sqrt 2)) :=
  rfl

/-- `Matrix.symmNilpotentWitnessTwo` is complex symmetric. -/
theorem isSymm_symmNilpotentWitnessTwo : symmNilpotentWitnessTwo.IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- `Matrix.symmNilpotentWitnessTwo` has square zero. -/
theorem symmNilpotentWitnessTwo_sq : symmNilpotentWitnessTwo ^ 2 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sq, Matrix.mul_apply, Fin.sum_univ_two, symmNilpotentWitnessTwo, Complex.I_mul_I]

/-- `Matrix.symmNilpotentWitnessTwo` is nonzero. -/
theorem symmNilpotentWitnessTwo_ne_zero : symmNilpotentWitnessTwo ≠ 0 := by
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) h
  simp [symmNilpotentWitnessTwo] at h00

/-- `Matrix.symmNilpotentWitnessTwo` is not diagonalizable over `ℂ`. -/
theorem not_diagonalizable_symmNilpotentWitnessTwo :
    ¬ ∃ (D : Fin 2 → ℂ) (P : Matrix (Fin 2) (Fin 2) ℂ),
      IsUnit P.det ∧ P⁻¹ * symmNilpotentWitnessTwo * P = Matrix.diagonal D := by
  rintro ⟨D, P, hPdet, hdiag⟩
  have hP_inv : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P hPdet
  have hDsq : Matrix.diagonal D ^ 2 = 0 := by
    calc
      Matrix.diagonal D ^ 2 = (P⁻¹ * symmNilpotentWitnessTwo * P) *
          (P⁻¹ * symmNilpotentWitnessTwo * P) := by rw [hdiag, sq]
      _ = P⁻¹ * symmNilpotentWitnessTwo * (P * P⁻¹) * symmNilpotentWitnessTwo * P := by
            simp only [Matrix.mul_assoc]
      _ = P⁻¹ * (symmNilpotentWitnessTwo ^ 2) * P := by
            rw [hP_inv, Matrix.mul_one, sq]
            simp only [Matrix.mul_assoc]
      _ = 0 := by rw [symmNilpotentWitnessTwo_sq, Matrix.mul_zero, Matrix.zero_mul]
  have hD0 : D = 0 := by
    rw [Matrix.diagonal_pow] at hDsq
    ext i
    have hdiag_i := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M i i) hDsq
    simp only [Matrix.diagonal_apply_eq, Matrix.zero_apply, Pi.pow_apply, sq_eq_zero_iff] at hdiag_i
    exact hdiag_i
  rw [hD0, show Matrix.diagonal (0 : Fin 2 → ℂ) = 0 from Matrix.diagonal_zero] at hdiag
  have hA0 : symmNilpotentWitnessTwo = 0 := by
    calc
      symmNilpotentWitnessTwo
          = (P * P⁻¹) * symmNilpotentWitnessTwo * (P * P⁻¹) := by
            rw [hP_inv, Matrix.one_mul, Matrix.mul_one]
      _ = P * (P⁻¹ * symmNilpotentWitnessTwo * P) * P⁻¹ := by
            simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hdiag, Matrix.mul_zero, Matrix.zero_mul]
  exact symmNilpotentWitnessTwo_ne_zero hA0

private lemma sqrt_two_sq : Complex.ofReal (Real.sqrt 2) ^ 2 = 2 := by
  rw [sq, ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
  norm_num

/-- `Matrix.symmNilpotentWitnessTwoOrth` belongs to `Matrix.orthogonalGroup (Fin 2) ℂ`. -/
theorem symmNilpotentWitnessTwoOrth_mem_orthogonalGroup :
    symmNilpotentWitnessTwoOrth ∈ Matrix.orthogonalGroup (Fin 2) ℂ := by
  rw [Matrix.mem_orthogonalGroup_iff']
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, symmNilpotentWitnessTwoOrth] <;>
    ring_nf <;>
    simp [Complex.I_sq, sqrt_two_sq] <;>
    norm_num

/-- `Matrix.symmNilpotentWitnessTwoOrth` conjugates `Matrix.symmNilpotentWitnessTwo` to
`0 • 1 + symmJordanBlock 2`. -/
theorem symmNilpotentWitnessTwo_orth_conj :
    symmNilpotentWitnessTwoOrthᵀ * symmNilpotentWitnessTwo * symmNilpotentWitnessTwoOrth =
      (0 : ℂ) • 1 + symmJordanBlock 2 := by
  rw [zero_smul, zero_add, symmJordanBlock_two_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, symmNilpotentWitnessTwo,
      symmNilpotentWitnessTwoOrth] <;>
    ring_nf <;>
    simp [Complex.I_sq, Complex.I_pow_three, sqrt_two_sq] <;>
    ring

/-- Explicit complex symmetric, invertible, commuting square root `1 + (2 : ℂ)⁻¹ • A₂` of the
unipotent matrix `1 + A₂` where `A₂ = Matrix.symmNilpotentWitnessTwo`. -/
theorem one_add_symmNilpotentWitnessTwo_sqrt :
    let A := (1 : Matrix (Fin 2) (Fin 2) ℂ) + symmNilpotentWitnessTwo
    let S := (1 : Matrix (Fin 2) (Fin 2) ℂ) + (2 : ℂ)⁻¹ • symmNilpotentWitnessTwo
    A.IsSymm ∧ IsUnit A.det ∧ S.IsSymm ∧ S ^ 2 = A ∧ IsUnit S.det ∧ Commute S A := by
  let A := (1 : Matrix (Fin 2) (Fin 2) ℂ) + symmNilpotentWitnessTwo
  let S := (1 : Matrix (Fin 2) (Fin 2) ℂ) + (2 : ℂ)⁻¹ • symmNilpotentWitnessTwo
  have hA_symm : A.IsSymm := isSymm_one.add isSymm_symmNilpotentWitnessTwo
  have hS_symm : S.IsSymm := isSymm_one.add (isSymm_symmNilpotentWitnessTwo.smul _)
  have hS_sq : S ^ 2 = A := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [S, A, sq, Matrix.mul_apply, Fin.sum_univ_two, symmNilpotentWitnessTwo] <;>
      ring_nf
    · simp only [Complex.I_sq]; norm_num
    · simp [Complex.I_sq]
  have hA_det : A.det = 1 := by
    simp [A, Matrix.det_fin_two, symmNilpotentWitnessTwo, Complex.I_mul_I]
  have hS_det : S.det = 1 := by
    simp only [S, Matrix.det_fin_two, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply,
      symmNilpotentWitnessTwo, Matrix.of_apply, smul_eq_mul]
    ring_nf
    simp [Complex.I_sq]
  have hSA : Commute S A := by
    rw [← hS_sq]
    exact (Commute.pow_self S 2).symm
  exact ⟨hA_symm, by rw [hA_det]; exact isUnit_one, hS_symm, hS_sq,
    by rw [hS_det]; exact isUnit_one, hSA⟩

/-- Concrete `3 × 3` complex symmetric nilpotent matrix of index 3. -/
@[expose] def symmNilpotentWitnessThree : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 2 => 1
    | 2, 0 => 1
    | 1, 2 => -Complex.I
    | 2, 1 => -Complex.I
    | _, _ => 0

/-- Entrywise evaluation of `Matrix.symmNilpotentWitnessThree`. -/
@[simp]
theorem symmNilpotentWitnessThree_apply (i j : Fin 3) :
    symmNilpotentWitnessThree i j =
      match i, j with
      | 0, 2 => 1
      | 2, 0 => 1
      | 1, 2 => -Complex.I
      | 2, 1 => -Complex.I
      | _, _ => 0 :=
  rfl

/-- Complex orthogonal matrix conjugating `symmNilpotentWitnessThree` to `symmJordanBlock 3`. -/
@[expose] noncomputable def symmNilpotentWitnessThreeOrth : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 3 / (2 * Complex.ofReal (Real.sqrt 2))
    | 0, 1 => Complex.I / (2 * Complex.ofReal (Real.sqrt 2))
    | 1, 0 => -Complex.I / (2 * Complex.ofReal (Real.sqrt 2))
    | 1, 1 => 3 / (2 * Complex.ofReal (Real.sqrt 2))
    | 2, 2 => 1
    | _, _ => 0

/-- Entrywise evaluation of `Matrix.symmNilpotentWitnessThreeOrth`. -/
@[simp]
theorem symmNilpotentWitnessThreeOrth_apply (i j : Fin 3) :
    symmNilpotentWitnessThreeOrth i j =
      match i, j with
      | 0, 0 => 3 / (2 * Complex.ofReal (Real.sqrt 2))
      | 0, 1 => Complex.I / (2 * Complex.ofReal (Real.sqrt 2))
      | 1, 0 => -Complex.I / (2 * Complex.ofReal (Real.sqrt 2))
      | 1, 1 => 3 / (2 * Complex.ofReal (Real.sqrt 2))
      | 2, 2 => 1
      | _, _ => 0 :=
  rfl

/-- `Matrix.symmNilpotentWitnessThree` is complex symmetric. -/
theorem isSymm_symmNilpotentWitnessThree : symmNilpotentWitnessThree.IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- The square of `Matrix.symmNilpotentWitnessThree` is nonzero. -/
theorem symmNilpotentWitnessThree_sq_ne_zero : symmNilpotentWitnessThree ^ 2 ≠ 0 := by
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ ↦ M 0 0) h
  simp [sq, Matrix.mul_apply, Fin.sum_univ_three, symmNilpotentWitnessThree] at h00

/-- `Matrix.symmNilpotentWitnessThree` has cube zero. -/
theorem symmNilpotentWitnessThree_cube : symmNilpotentWitnessThree ^ 3 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pow_succ, Matrix.mul_apply, Fin.sum_univ_three, symmNilpotentWitnessThree,
      Complex.I_mul_I]

/-- `Matrix.symmNilpotentWitnessThreeOrth` belongs to `Matrix.orthogonalGroup (Fin 3) ℂ`. -/
theorem symmNilpotentWitnessThreeOrth_mem_orthogonalGroup :
    symmNilpotentWitnessThreeOrth ∈ Matrix.orthogonalGroup (Fin 3) ℂ := by
  rw [Matrix.mem_orthogonalGroup_iff']
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, symmNilpotentWitnessThreeOrth, Function.swap] <;>
    ring_nf <;>
    simp [Complex.I_sq, sqrt_two_sq] <;>
    norm_num

/-- `Matrix.symmNilpotentWitnessThreeOrth` conjugates `Matrix.symmNilpotentWitnessThree` to
`0 • 1 + symmJordanBlock 3`. -/
theorem symmNilpotentWitnessThree_orth_conj :
    symmNilpotentWitnessThreeOrthᵀ * symmNilpotentWitnessThree * symmNilpotentWitnessThreeOrth =
      (0 : ℂ) • 1 + symmJordanBlock 3 := by
  rw [zero_smul, zero_add, symmJordanBlock_three_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, symmNilpotentWitnessThree,
      symmNilpotentWitnessThreeOrth, Function.swap] <;>
    ring_nf <;>
    simp [Complex.I_sq] <;>
    ring

end Witnesses

end Matrix
