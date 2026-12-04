/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import PaperLib.NumberTheory.Transcendental.Hypergeometric.Interlacing

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.RowCol

/-!
# Beukers–Heckman Monodromy Finiteness via Interlacing and Levelt Rigidity

This module proves the linear-algebraic core of the Beukers–Heckman theorem (1989) for the
strictly interlacing, reflection-symmetric rational parameter sets produced by
`PaperLib.Hypergeometric.InterlacingPair`:

1. **Companion matrices**: constructs `companionMatrix p m` and proves its characteristic
   polynomial equals `p` for every monic `p` of degree `m ≥ 1`.
2. **Levelt's theorem (1961)**: if `A, B ∈ M_m(ℂ)` have coprime characteristic polynomials
   `Q = A.charpoly`, `P = B.charpoly` and `B - A = vecMulVec u v` has rank at most `1`, then
   `(A, B)` is irreducible and simultaneously conjugate to
   `(companionMatrix Q m, companionMatrix P m)`.
3. **Beukers–Heckman positive definite Hermitian form (Theorem 4.5)**: for any
   `D : InterlacingPair`, the explicit diagonal form `H = diag(h_0, ..., h_{m-1})` with
   $h_j = \prod_k \sin(\pi(\beta_j - \alpha_k)) /
     \prod_{\ell \ne j} \sin(\pi(\beta_j - \beta_\ell))$
   is strictly positive definite (`h_j > 0`, `∑ h_j = 1`) and preserved by the diagonal–reflection
   pair `(diag(b), diag(b) * (1 - 2 * vecMulVec 1 h))` of characteristic polynomials `(Q, P)`.
4. **Finiteness of integral unitary monodromy**: because `companionMatrix D.polyB D.m` and
   `companionMatrix D.polyA D.m` lie in `GL_m(ℤ)` and preserve a conjugate of `H`, their generated
   subgroup is discrete and entrywise bounded, hence finite.

## Main results

* `PaperLib.Hypergeometric.finite_closure_of_charpoly_rank_one`: any `A, B ∈ GL_m(ℂ)` whose
  characteristic polynomials equal `D.polyB`, `D.polyA` (cast to `ℂ[X]`) and whose difference
  `B - A` has rank at most `1` generate a finite subgroup of `GL_m(ℂ)`.
* `PaperLib.Hypergeometric.finite_monodromy_closure`: corollary in the `(M₀, M₁)` form used by
  hypergeometric monodromy (`M₀.charpoly = Q`, `(M₁⁻¹ * M₀).charpoly = P`, `rank (M₁ - 1) ≤ 1`).

## References

* F. Beukers and G. Heckman, *Monodromy for the hypergeometric function ${}_n F_{n-1}$*,
  Invent. Math. 95 (1989), no. 2, 325–354, Theorems 3.5, 4.5, and 4.8.
  DOI: 10.1007/BF01393900.
* A. H. M. Levelt, *Hypergeometric functions*, Indag. Math. 23 (1961), 361–403, Theorem 1.1.
  DOI: 10.1016/S1385-7258(61)50036-4.

## Tags

Beukers-Heckman, Levelt theorem, companion matrix, Hermitian form, hypergeometric monodromy
-/

public section

open Finset Matrix Polynomial
open scoped Matrix ComplexConjugate

namespace PaperLib.Hypergeometric

section Companion

/-- Companion matrix of a polynomial `p : R[X]` of size `m × m`: columns `0, ..., m - 2` are the
shifted basis vectors `e_1, ..., e_{m - 1}`, and column `m - 1` holds `-p.coeff i`. -/
def companionMatrix {R : Type*} [Ring R] (p : R[X]) (m : ℕ) : Matrix (Fin m) (Fin m) R :=
  Matrix.of fun i j ↦
    if j.1 + 1 < m then if i.1 = j.1 + 1 then 1 else 0
    else -p.coeff i.1

private lemma companionMatrix_map {R S : Type*} [Ring R] [Ring S] (f : R →+* S) (p : R[X])
    (m : ℕ) :
    (companionMatrix p m).map f = companionMatrix (p.map f) m := by
  ext i j
  simp only [Matrix.map_apply, companionMatrix, Matrix.of_apply]
  split_ifs <;> simp [Polynomial.coeff_map]

private lemma companionMatrix_mulVec_single {R : Type*} [CommRing R] (p : R[X]) {m : ℕ}
    (j : Fin m) :
    companionMatrix p m *ᵥ Pi.single j 1 =
      if hj : j.1 + 1 < m then Pi.single ⟨j.1 + 1, hj⟩ 1
      else fun i ↦ -p.coeff i.1 := by
  ext i
  rw [Matrix.mulVec_single, MulOpposite.op_one, one_smul]
  dsimp only [Matrix.col_apply, companionMatrix, Matrix.of_apply]
  split_ifs with hj hi
  · have hfin : i = ⟨j.1 + 1, hj⟩ := Fin.ext hi
    subst hfin; simp
  · have hne : i ≠ ⟨j.1 + 1, hj⟩ := fun h ↦ hi (congrArg Fin.val h)
    simp [Pi.single_eq_of_ne hne]
  · rfl

private lemma companionMatrix_pow_mulVec_zero {R : Type*} [CommRing R] (p : R[X]) {m : ℕ}
    (hm : 0 < m) : ∀ (k : ℕ) (hk : k < m),
    companionMatrix p m ^ k *ᵥ Pi.single ⟨0, hm⟩ 1 = Pi.single ⟨k, hk⟩ 1 := by
  intro k
  induction k with
  | zero => intro _; rw [pow_zero, Matrix.one_mulVec]
  | succ k ih =>
    intro hk
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih (by omega), companionMatrix_mulVec_single]
    simp only [hk, ↓reduceDIte]

private lemma companionMatrix_aeval_mulVec_zero_of_natDegree_lt {R : Type*} [CommRing R]
    (p q : R[X]) {m : ℕ} (hm : 0 < m) (hq : ∀ i, m ≤ i → q.coeff i = 0) :
    (Polynomial.aeval (companionMatrix p m) q) *ᵥ Pi.single ⟨0, hm⟩ 1 = fun i ↦ q.coeff i.1 := by
  have hdeg : q.natDegree < m := by
    by_cases h0 : q = 0
    · subst h0; simpa using hm
    · by_contra hge
      push Not at hge
      exact Polynomial.leadingCoeff_ne_zero.mpr h0 (hq q.natDegree hge)
  conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow' q hdeg]
  rw [map_sum, Matrix.sum_mulVec]
  ext i
  rw [Finset.sum_apply]
  have hterm : ∀ k ∈ Finset.range m,
      ((Polynomial.aeval (companionMatrix p m) (Polynomial.C (q.coeff k) * Polynomial.X ^ k)) *ᵥ
        Pi.single ⟨0, hm⟩ 1) i = if k = i.1 then q.coeff k else 0 := by
    intro k hk
    have hkm : k < m := Finset.mem_range.mp hk
    rw [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X, ← Algebra.smul_def,
      Matrix.smul_mulVec, Pi.smul_apply, companionMatrix_pow_mulVec_zero p hm k hkm, smul_eq_mul]
    by_cases hki : k = i.1
    · have hfin : i = ⟨k, hkm⟩ := Fin.ext hki.symm
      subst hfin; simp
    · have hne : i ≠ ⟨k, hkm⟩ := fun h ↦ hki (congrArg Fin.val h).symm
      simp [Pi.single_eq_of_ne hne, hki]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' (Finset.range m) i.1]
  simp only [Finset.mem_range.mpr i.2, ↓reduceIte]

private lemma companionMatrix_aeval_self_mulVec_zero {R : Type*} [CommRing R] (p : R[X]) {m : ℕ}
    (hm : 0 < m) (hp_mon : p.Monic) (hp_deg : p.natDegree = m) :
    (Polynomial.aeval (companionMatrix p m) p) *ᵥ Pi.single ⟨0, hm⟩ 1 = 0 := by
  have hp_split : p = Polynomial.X ^ m + ∑ k ∈ Finset.range m, Polynomial.C (p.coeff k) *
      Polynomial.X ^ k := by
    conv_lhs =>
      rw [Polynomial.as_sum_range_C_mul_X_pow' p (n := m + 1) (by omega), Finset.sum_range_succ,
        add_comm]
    congr 1
    have hlc : p.coeff m = 1 := by
      have h := hp_mon.leadingCoeff; rw [Polynomial.leadingCoeff, hp_deg] at h; exact h
    rw [hlc, map_one, one_mul]
  have hpow : companionMatrix p m ^ m *ᵥ Pi.single ⟨0, hm⟩ 1 = fun i ↦ -p.coeff i.1 := by
    have hm_eq : companionMatrix p m ^ m =
        companionMatrix p m * companionMatrix p m ^ (m - 1) := by
      conv_lhs => arg 2; rw [show m = (m - 1) + 1 by omega]
      rw [pow_succ']
    rw [hm_eq, ← Matrix.mulVec_mulVec,
      companionMatrix_pow_mulVec_zero p hm (m - 1) (by omega), companionMatrix_mulVec_single]
    have hnot : ¬ (m - 1 + 1 < m) := by omega
    simp only [hnot, ↓reduceDIte]
  have hrest : (Polynomial.aeval (companionMatrix p m)
      (∑ k ∈ Finset.range m, Polynomial.C (p.coeff k) * Polynomial.X ^ k)) *ᵥ
      Pi.single ⟨0, hm⟩ 1 = fun i ↦ p.coeff i.1 := by
    let q : R[X] := ∑ k ∈ Finset.range m, Polynomial.C (p.coeff k) * Polynomial.X ^ k
    have hq_coeff : ∀ i, q.coeff i = if i < m then p.coeff i else 0 := fun i ↦ by
      simp only [q, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      by_cases hi : i < m
      · rw [Finset.sum_eq_single i (fun b _ hbi ↦ by simp only [Ne.symm hbi, ↓reduceIte, mul_zero])
          (fun h ↦ absurd (Finset.mem_range.mpr hi) h)]
        simp [hi]
      · rw [Finset.sum_eq_zero fun b hb ↦ by
          have := Finset.mem_range.mp hb
          simp only [show i ≠ b by omega, ↓reduceIte, mul_zero]]
        simp [hi]
    have hq_zero : ∀ i, m ≤ i → q.coeff i = 0 := fun i hi ↦ by
      rw [hq_coeff]; simp [not_lt.mpr hi]
    have h := companionMatrix_aeval_mulVec_zero_of_natDegree_lt p q hm hq_zero
    ext i
    rw [congrFun h i, hq_coeff, ite_eq_left_iff.mpr fun hn ↦ absurd i.2 hn]
  nth_rw 2 [hp_split]
  rw [map_add, map_pow, Polynomial.aeval_X, Matrix.add_mulVec, hpow, hrest]
  ext i
  simp

/-- The characteristic polynomial of `companionMatrix p m` equals `p` for any monic polynomial `p`
of degree `m ≥ 1` over a nontrivial commutative ring. -/
theorem charpoly_companionMatrix {R : Type*} [CommRing R] [Nontrivial R] (p : R[X]) {m : ℕ}
    (hm : 0 < m) (hp_mon : p.Monic) (hp_deg : p.natDegree = m) :
    (companionMatrix p m).charpoly = p := by
  let A := companionMatrix p m
  let r : R[X] := A.charpoly - p
  have hch_mon : A.charpoly.Monic := Matrix.charpoly_monic A
  have hch_deg : A.charpoly.natDegree = m := by simp [Matrix.charpoly_natDegree_eq_dim]
  have hr_zero : ∀ i, m ≤ i → r.coeff i = 0 := by
    intro i hi
    simp only [r, Polynomial.coeff_sub]
    rcases eq_or_lt_of_le hi with rfl | hlt
    · have h1 : A.charpoly.coeff m = 1 := by
        have h := hch_mon.leadingCoeff; rw [Polynomial.leadingCoeff, hch_deg] at h; exact h
      have h2 : p.coeff m = 1 := by
        have h := hp_mon.leadingCoeff; rw [Polynomial.leadingCoeff, hp_deg] at h; exact h
      rw [h1, h2, sub_self]
    · rw [A.charpoly.coeff_eq_zero_of_natDegree_lt (by omega),
        p.coeff_eq_zero_of_natDegree_lt (by omega), sub_self]
  have haeval : (Polynomial.aeval A r) *ᵥ Pi.single ⟨0, hm⟩ 1 = 0 := by
    simp only [r, map_sub, Matrix.sub_mulVec, Matrix.aeval_self_charpoly A, Matrix.zero_mulVec]
    rw [companionMatrix_aeval_self_mulVec_zero p hm hp_mon hp_deg, sub_self]
  have hcoeff := companionMatrix_aeval_mulVec_zero_of_natDegree_lt p r hm hr_zero
  rw [haeval] at hcoeff
  have hr0 : r = 0 := by
    ext i
    by_cases hi : i < m
    · exact (congrFun hcoeff ⟨i, hi⟩).symm
    · exact hr_zero i (by omega)
  exact sub_eq_zero.mp hr0

end Companion

section Levelt

private lemma aeval_mulVec_of_mulVec_eq_smul {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) (p : ℂ[X])
    {v : Fin m → ℂ} {μ : ℂ} (hv : A *ᵥ v = μ • v) :
    (Polynomial.aeval A p) *ᵥ v = (p.eval μ) • v := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, Matrix.add_mulVec, hp, hq, Polynomial.eval_add, add_smul]
  | monomial n c =>
    have hpow : ∀ k : ℕ, (A ^ k) *ᵥ v = (μ ^ k) • v := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hv, smul_smul, mul_comm,
          ← pow_succ']
    rw [Polynomial.aeval_monomial, Polynomial.eval_monomial, ← Algebra.smul_def,
      Matrix.smul_mulVec, hpow, smul_smul]

private lemma exists_eigenvector_of_invariant_ne_bot {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ)
    {W : Submodule ℂ (Fin m → ℂ)} (hW_ne : W ≠ ⊥)
    (hWA : ∀ w ∈ W, A *ᵥ w ∈ W) :
    ∃ (μ : ℂ) (w : Fin m → ℂ), w ∈ W ∧ w ≠ 0 ∧ A *ᵥ w = μ • w := by
  let _ : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hW_ne
  let f : Module.End ℂ W := A.mulVecLin.restrict fun w hw ↦ hWA w hw
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue f
  obtain ⟨⟨w, hwW⟩, hw⟩ := hμ.exists_hasEigenvector
  refine ⟨μ, w, hwW, fun h0 ↦ hw.2 (Subtype.ext h0), ?_⟩
  have hfw : (f ⟨w, hwW⟩ : Fin m → ℂ) = μ • w := congrArg Subtype.val hw.apply_eq_smul
  exact hfw

/-- **Levelt irreducibility**: if `A, B : Matrix (Fin m) (Fin m) ℂ` have coprime characteristic
polynomials and `B - A = vecMulVec u v`, then no proper nonzero subspace is invariant under both
`A` and `B`. -/
private lemma levelt_irreducible {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℂ)
    (u v : Fin m → ℂ) (hBA : B - A = Matrix.vecMulVec u v)
    (hcop : IsCoprime A.charpoly B.charpoly)
    {W : Submodule ℂ (Fin m → ℂ)} (hW_ne : W ≠ ⊥)
    (hWA : ∀ w ∈ W, A *ᵥ w ∈ W) (hWB : ∀ w ∈ W, B *ᵥ w ∈ W) :
    W = ⊤ := by
  by_contra hW_top
  have hno_common_eig : ∀ (μ : ℂ) (w : Fin m → ℂ), w ≠ 0 → A *ᵥ w = μ • w → B *ᵥ w = μ • w →
      False := by
    intro μ w hw hAw hBw
    have hQA : A.charpoly.eval μ = 0 := by
      have h0 : (A.charpoly.eval μ) • w = 0 := by
        rw [← aeval_mulVec_of_mulVec_eq_smul A A.charpoly hAw, Matrix.aeval_self_charpoly A,
          Matrix.zero_mulVec]
      exact (smul_eq_zero.mp h0).resolve_right hw
    have hPB : B.charpoly.eval μ = 0 := by
      have h0 : (B.charpoly.eval μ) • w = 0 := by
        rw [← aeval_mulVec_of_mulVec_eq_smul B B.charpoly hBw, Matrix.aeval_self_charpoly B,
          Matrix.zero_mulVec]
      exact (smul_eq_zero.mp h0).resolve_right hw
    obtain ⟨r, s, hrs⟩ := hcop
    have h1 := congrArg (Polynomial.eval μ) hrs
    simp [hQA, hPB] at h1
  by_cases hu : u ∈ W
  · -- Consider the annihilator `W⊥ = {y | ∀ w ∈ W, y ⬝ᵥ w = 0}` under `Aᵀ, Bᵀ`.
    let Wp : Submodule ℂ (Fin m → ℂ) :=
      { carrier := {y | ∀ w ∈ W, y ⬝ᵥ w = 0}
        add_mem' := fun hx hy w hw ↦ by rw [add_dotProduct, hx w hw, hy w hw, add_zero]
        zero_mem' := fun w _ ↦ zero_dotProduct w
        smul_mem' := fun c x hx w hw ↦ by rw [smul_dotProduct, hx w hw, smul_zero] }
    have hWp_ne : Wp ≠ ⊥ := by
      -- Since `W ≠ ⊤`, there is a nonzero linear functional vanishing on `W`.
      have hlt : Module.finrank ℂ W < Module.finrank ℂ (Fin m → ℂ) :=
        Submodule.finrank_lt hW_top
      let evalMap : (Fin m → ℂ) →ₗ[ℂ] Module.Dual ℂ W :=
        { toFun := fun y ↦
            { toFun := fun w ↦ y ⬝ᵥ w.1
              map_add' := fun a b ↦ dotProduct_add y a.1 b.1
              map_smul' := fun c a ↦ by simp [dotProduct_smul] }
          map_add' := fun x y ↦ by ext w; simp [add_dotProduct]
          map_smul' := fun c x ↦ by ext w; simp [smul_dotProduct] }
      have hker_pos : 0 < Module.finrank ℂ (LinearMap.ker evalMap) := by
        have hrn := LinearMap.finrank_range_add_finrank_ker evalMap
        have hle : Module.finrank ℂ (LinearMap.range evalMap) ≤
            Module.finrank ℂ (Module.Dual ℂ W) := Submodule.finrank_le _
        have hdual : Module.finrank ℂ (Module.Dual ℂ W) = Module.finrank ℂ W :=
          Subspace.dual_finrank_eq
        omega
      have hker_ne : LinearMap.ker evalMap ≠ ⊥ := by
        intro hbot; rw [hbot, finrank_bot] at hker_pos; omega
      obtain ⟨y, hy_ker, hy_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
      intro hbot
      have hy_Wp : y ∈ Wp := fun w hw ↦ by
        have := congrArg (fun f : Module.Dual ℂ W ↦ f ⟨w, hw⟩) (LinearMap.mem_ker.mp hy_ker)
        simpa [evalMap] using this
      rw [hbot] at hy_Wp
      exact hy_ne hy_Wp
    have hWp_A : ∀ y ∈ Wp, Aᵀ *ᵥ y ∈ Wp := fun y hy w hw ↦ by
      have hdot : (Aᵀ *ᵥ y) ⬝ᵥ w = y ⬝ᵥ (A *ᵥ w) := by
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply,
          Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hdot]
      exact hy (A *ᵥ w) (hWA w hw)
    have hWp_eq : ∀ y ∈ Wp, Bᵀ *ᵥ y = Aᵀ *ᵥ y := fun y hy ↦ by
      have hsub : (Bᵀ - Aᵀ) *ᵥ y = 0 := by
        rw [← Matrix.transpose_sub, hBA, Matrix.transpose_vecMulVec]
        ext i
        simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.zero_apply]
        have hyu : y ⬝ᵥ u = 0 := hy u hu
        have hsum : ∑ j : Fin m, v i * u j * y j = v i * (y ⬝ᵥ u) := by
          simp only [dotProduct, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
        rw [hsum, hyu, mul_zero]
      rw [Matrix.sub_mulVec] at hsub
      exact sub_eq_zero.mp hsub
    obtain ⟨μ, y, hyWp, hy_ne, hAy⟩ := exists_eigenvector_of_invariant_ne_bot Aᵀ hWp_ne hWp_A
    have hBy : Bᵀ *ᵥ y = μ • y := by rw [hWp_eq y hyWp, hAy]
    have hQA : A.charpoly.eval μ = 0 := by
      rw [← Matrix.charpoly_transpose A]
      have h0 : (Aᵀ.charpoly.eval μ) • y = 0 := by
        rw [← aeval_mulVec_of_mulVec_eq_smul Aᵀ Aᵀ.charpoly hAy, Matrix.aeval_self_charpoly Aᵀ,
          Matrix.zero_mulVec]
      exact (smul_eq_zero.mp h0).resolve_right hy_ne
    have hPB : B.charpoly.eval μ = 0 := by
      rw [← Matrix.charpoly_transpose B]
      have h0 : (Bᵀ.charpoly.eval μ) • y = 0 := by
        rw [← aeval_mulVec_of_mulVec_eq_smul Bᵀ Bᵀ.charpoly hBy, Matrix.aeval_self_charpoly Bᵀ,
          Matrix.zero_mulVec]
      exact (smul_eq_zero.mp h0).resolve_right hy_ne
    obtain ⟨r, s, hrs⟩ := hcop
    have h1 := congrArg (Polynomial.eval μ) hrs
    simp [hQA, hPB] at h1
  · -- Case `u ∉ W`: `(B - A) *ᵥ w = (v ⬝ᵥ w) • u ∈ W`, so `B *ᵥ w = A *ᵥ w` on `W`.
    have hW_eq : ∀ w ∈ W, B *ᵥ w = A *ᵥ w := fun w hw ↦ by
      have hdiff_mem : (B - A) *ᵥ w ∈ W := by
        rw [Matrix.sub_mulVec]; exact W.sub_mem (hWB w hw) (hWA w hw)
      have hdiff_eq : (B - A) *ᵥ w = (v ⬝ᵥ w) • u := by
        rw [hBA]; ext i
        simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
          Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hdiff_eq] at hdiff_mem
      have hvw : v ⬝ᵥ w = 0 := by
        by_contra hne
        have hu_mem : u ∈ W := by
          have := W.smul_mem (v ⬝ᵥ w)⁻¹ hdiff_mem
          rwa [inv_smul_smul₀ hne] at this
        exact hu hu_mem
      rw [hvw, zero_smul] at hdiff_eq
      rw [Matrix.sub_mulVec] at hdiff_eq
      exact sub_eq_zero.mp hdiff_eq
    obtain ⟨μ, w, hwW, hw_ne, hAw⟩ := exists_eigenvector_of_invariant_ne_bot A hW_ne hWA
    exact hno_common_eig μ w hw_ne hAw (by rw [hW_eq w hwW, hAw])

/-- **Levelt's simultaneous conjugacy theorem**: if `A, B : Matrix (Fin m) (Fin m) ℂ` (`m ≥ 1`)
have coprime characteristic polynomials and `B - A = vecMulVec u v`, then there exists an
invertible matrix `S` such that `A * S = S * companionMatrix A.charpoly m` and
`B * S = S * companionMatrix B.charpoly m`. -/
theorem levelt_simultaneous_conjugacy {m : ℕ} (hm : 0 < m)
    (A B : Matrix (Fin m) (Fin m) ℂ) (u v : Fin m → ℂ)
    (hBA : B - A = Matrix.vecMulVec u v) (hcop : IsCoprime A.charpoly B.charpoly) :
    ∃ S : Matrix (Fin m) (Fin m) ℂ, S.det ≠ 0 ∧
      A * S = S * companionMatrix A.charpoly m ∧
      B * S = S * companionMatrix B.charpoly m := by
  -- 1. Find a nonzero `e₀` with `v ⬝ᵥ (A ^ k *ᵥ e₀) = 0` for `k < m - 1`.
  let Φ : (Fin m → ℂ) →ₗ[ℂ] (Fin (m - 1) → ℂ) :=
    { toFun := fun x k ↦ v ⬝ᵥ (A ^ k.1 *ᵥ x)
      map_add' := fun x y ↦ by ext k; simp [Matrix.mulVec_add, dotProduct_add]
      map_smul' := fun c x ↦ by ext k; simp [Matrix.mulVec_smul, dotProduct_smul] }
  have hker_ne : LinearMap.ker Φ ≠ ⊥ := by
    have hrn := LinearMap.finrank_range_add_finrank_ker Φ
    have hle : Module.finrank ℂ (LinearMap.range Φ) ≤ Module.finrank ℂ (Fin (m - 1) → ℂ) :=
      Submodule.finrank_le _
    simp only [Module.finrank_pi, Fintype.card_fin] at hrn hle
    intro hbot
    rw [hbot, finrank_bot, add_zero] at hrn
    omega
  obtain ⟨e₀, he₀_ker, he₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  have he₀_orth : ∀ k : ℕ, k + 1 < m → v ⬝ᵥ (A ^ k *ᵥ e₀) = 0 := fun k hk ↦ by
    have := congrFun (LinearMap.mem_ker.mp he₀_ker) ⟨k, by omega⟩
    simpa [Φ] using this
  -- 2. Show `B ^ k *ᵥ e₀ = A ^ k *ᵥ e₀` for all `k < m`.
  have hBA_pow : ∀ k : ℕ, k < m → B ^ k *ᵥ e₀ = A ^ k *ᵥ e₀ := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih (by omega), pow_succ', ← Matrix.mulVec_mulVec]
      have hdiff : (B - A) *ᵥ (A ^ k *ᵥ e₀) = 0 := by
        let w : Fin m → ℂ := A ^ k *ᵥ e₀
        change (B - A) *ᵥ w = 0
        rw [hBA]; ext i
        simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.zero_apply]
        have hsum : ∑ j : Fin m, u i * v j * w j = u i * (v ⬝ᵥ w) := by
          simp only [dotProduct, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
        rw [hsum, he₀_orth k hk, mul_zero]
      rw [Matrix.sub_mulVec] at hdiff
      exact sub_eq_zero.mp hdiff
  -- 3. Krylov relations for `A ^ m *ᵥ e₀` and `B ^ m *ᵥ e₀`.
  have hAm : A ^ m *ᵥ e₀ = ∑ k : Fin m, (-(A.charpoly.coeff k.1)) • (A ^ k.1 *ᵥ e₀) := by
    have hch_mon : A.charpoly.Monic := Matrix.charpoly_monic A
    have hch_deg : A.charpoly.natDegree = m := by simp [Matrix.charpoly_natDegree_eq_dim]
    have hsplit : A.charpoly = Polynomial.X ^ m +
        ∑ k ∈ Finset.range m, Polynomial.C (A.charpoly.coeff k) * Polynomial.X ^ k := by
      conv_lhs =>
        rw [Polynomial.as_sum_range_C_mul_X_pow' A.charpoly (n := m + 1) (by omega),
          Finset.sum_range_succ, add_comm]
      congr 1
      have hlc : A.charpoly.coeff m = 1 := by
        have h := hch_mon.leadingCoeff; rw [Polynomial.leadingCoeff, hch_deg] at h; exact h
      rw [hlc, map_one, one_mul]
    have h0 : (Polynomial.aeval A A.charpoly) *ᵥ e₀ = 0 := by
      rw [Matrix.aeval_self_charpoly A, Matrix.zero_mulVec]
    rw [hsplit, map_add, map_pow, Polynomial.aeval_X, map_sum, Matrix.add_mulVec,
      Matrix.sum_mulVec] at h0
    have hsum : ∑ k ∈ Finset.range m,
        (Polynomial.aeval A (Polynomial.C (A.charpoly.coeff k) * Polynomial.X ^ k)) *ᵥ e₀ =
        ∑ k : Fin m, (A.charpoly.coeff k.1) • (A ^ k.1 *ᵥ e₀) := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X, ← Algebra.smul_def,
        Matrix.smul_mulVec]
    rw [hsum] at h0
    have heq := eq_neg_of_add_eq_zero_left h0
    rw [heq, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ (neg_smul _ _).symm
  have hBm : B ^ m *ᵥ e₀ = ∑ k : Fin m, (-(B.charpoly.coeff k.1)) • (A ^ k.1 *ᵥ e₀) := by
    have hch_mon : B.charpoly.Monic := Matrix.charpoly_monic B
    have hch_deg : B.charpoly.natDegree = m := by simp [Matrix.charpoly_natDegree_eq_dim]
    have hsplit : B.charpoly = Polynomial.X ^ m +
        ∑ k ∈ Finset.range m, Polynomial.C (B.charpoly.coeff k) * Polynomial.X ^ k := by
      conv_lhs =>
        rw [Polynomial.as_sum_range_C_mul_X_pow' B.charpoly (n := m + 1) (by omega),
          Finset.sum_range_succ, add_comm]
      congr 1
      have hlc : B.charpoly.coeff m = 1 := by
        have h := hch_mon.leadingCoeff; rw [Polynomial.leadingCoeff, hch_deg] at h; exact h
      rw [hlc, map_one, one_mul]
    have h0 : (Polynomial.aeval B B.charpoly) *ᵥ e₀ = 0 := by
      rw [Matrix.aeval_self_charpoly B, Matrix.zero_mulVec]
    rw [hsplit, map_add, map_pow, Polynomial.aeval_X, map_sum, Matrix.add_mulVec,
      Matrix.sum_mulVec] at h0
    have hsum : ∑ k ∈ Finset.range m,
        (Polynomial.aeval B (Polynomial.C (B.charpoly.coeff k) * Polynomial.X ^ k)) *ᵥ e₀ =
        ∑ k : Fin m, (B.charpoly.coeff k.1) • (A ^ k.1 *ᵥ e₀) := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X, ← Algebra.smul_def,
        Matrix.smul_mulVec, hBA_pow k.1 k.2]
    rw [hsum] at h0
    have heq := eq_neg_of_add_eq_zero_left h0
    rw [heq, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ (neg_smul _ _).symm
  -- 4. The Krylov subspace `W = span {A^k *ᵥ e₀ | k < m}` is `(A, B)`-invariant, hence `⊤`.
  let W : Submodule ℂ (Fin m → ℂ) := Submodule.span ℂ (Set.range fun k : Fin m ↦ A ^ k.1 *ᵥ e₀)
  have hgen_mem : ∀ k : Fin m, A ^ k.1 *ᵥ e₀ ∈ W := fun k ↦
    Submodule.subset_span ⟨k, rfl⟩
  have hW_ne : W ≠ ⊥ := by
    intro hbot
    have h0 : e₀ ∈ W := by simpa using hgen_mem ⟨0, hm⟩
    rw [hbot] at h0
    exact he₀_ne h0
  have hWA : ∀ w ∈ W, A *ᵥ w ∈ W := by
    intro w hw
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
    · rintro _ ⟨k, rfl⟩
      dsimp only
      rw [Matrix.mulVec_mulVec, ← pow_succ']
      by_cases hk : k.1 + 1 < m
      · exact hgen_mem ⟨k.1 + 1, hk⟩
      · have hkm : k.1 + 1 = m := by omega
        rw [hkm, hAm]
        exact Submodule.sum_mem W fun i _ ↦ W.smul_mem _ (hgen_mem i)
    · simp
    · intro x y _ _ hx hy; rw [Matrix.mulVec_add]; exact W.add_mem hx hy
    · intro c x _ hx; rw [Matrix.mulVec_smul]; exact W.smul_mem c hx
  have hWB : ∀ w ∈ W, B *ᵥ w ∈ W := by
    intro w hw
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
    · rintro _ ⟨k, rfl⟩
      dsimp only
      rw [← hBA_pow k.1 k.2, Matrix.mulVec_mulVec, ← pow_succ']
      by_cases hk : k.1 + 1 < m
      · rw [hBA_pow (k.1 + 1) hk]; exact hgen_mem ⟨k.1 + 1, hk⟩
      · have hkm : k.1 + 1 = m := by omega
        rw [hkm, hBm]
        exact Submodule.sum_mem W fun i _ ↦ W.smul_mem _ (hgen_mem i)
    · simp
    · intro x y _ _ hx hy; rw [Matrix.mulVec_add]; exact W.add_mem hx hy
    · intro c x _ hx; rw [Matrix.mulVec_smul]; exact W.smul_mem c hx
  have hW_top : W = ⊤ := levelt_irreducible A B u v hBA hcop hW_ne hWA hWB
  -- 5. Assemble the basis matrix `S` with columns `A ^ k *ᵥ e₀`.
  let S : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun i k ↦ (A ^ k.1 *ᵥ e₀) i
  have hS_mulVec : ∀ x : Fin m → ℂ, S *ᵥ x = ∑ k : Fin m, x k • (A ^ k.1 *ᵥ e₀) := fun x ↦ by
    ext i
    simp only [Matrix.mulVec, dotProduct, S, Matrix.of_apply, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul]
    exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  have hS_surj : Function.Surjective S.mulVecLin := by
    intro y
    have hy : y ∈ W := hW_top.symm ▸ Submodule.mem_top
    rw [Submodule.mem_span_range_iff_exists_fun] at hy
    obtain ⟨x, hx⟩ := hy
    exact ⟨x, by simpa [Matrix.mulVecLin_apply, hS_mulVec] using hx⟩
  have hS_det : S.det ≠ 0 := by
    have hbij : Function.Bijective S.mulVecLin :=
      ⟨LinearMap.injective_iff_surjective.mpr hS_surj, hS_surj⟩
    have hisUnit : IsUnit S := by
      rw [Matrix.isUnit_iff_isUnit_det]
      let hlin := LinearEquiv.ofBijective S.mulVecLin hbij
      let T : Matrix (Fin m) (Fin m) ℂ := LinearMap.toMatrix' hlin.symm.toLinearMap
      have hST : S * T = 1 := by
        apply Matrix.toLin'.injective
        refine LinearMap.ext fun x ↦ ?_
        have hT : T.toLin' x = hlin.symm x := by simp [T]
        have hS : S.toLin' (hlin.symm x) = hlin (hlin.symm x) := Matrix.toLin'_apply S _
        rw [Matrix.toLin'_mul, LinearMap.comp_apply, hT, hS, hlin.apply_symm_apply,
          Matrix.toLin'_one, LinearMap.id_apply]
      have hdet : S.det * T.det = 1 := by rw [← Matrix.det_mul, hST, Matrix.det_one]
      exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one hdet)
    exact (Matrix.isUnit_iff_isUnit_det S).mp hisUnit |>.ne_zero
  have hAS : A * S = S * companionMatrix A.charpoly m := by
    ext i j
    have h1 : (A * S) i j = (A *ᵥ (A ^ j.1 *ᵥ e₀)) i := by
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, S]
    have h2 : (S * companionMatrix A.charpoly m) i j =
        (S *ᵥ (companionMatrix A.charpoly m *ᵥ Pi.single j 1)) i := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_single, MulOpposite.op_one, one_smul]
      rfl
    rw [h1, h2, companionMatrix_mulVec_single, hS_mulVec]
    split_ifs with hj
    · rw [Matrix.mulVec_mulVec, ← pow_succ']
      rw [Finset.sum_eq_single ⟨j.1 + 1, hj⟩ (fun k _ hkj ↦ by simp [Pi.single_eq_of_ne hkj])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp
    · have hjm : j.1 + 1 = m := by omega
      rw [Matrix.mulVec_mulVec, ← pow_succ', hjm, hAm]
  have hBS : B * S = S * companionMatrix B.charpoly m := by
    ext i j
    have h1 : (B * S) i j = (B *ᵥ (A ^ j.1 *ᵥ e₀)) i := by
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, S]
    have h2 : (S * companionMatrix B.charpoly m) i j =
        (S *ᵥ (companionMatrix B.charpoly m *ᵥ Pi.single j 1)) i := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_single, MulOpposite.op_one, one_smul]
      rfl
    rw [h1, h2, companionMatrix_mulVec_single, hS_mulVec]
    split_ifs with hj
    · rw [← hBA_pow j.1 j.2, Matrix.mulVec_mulVec, ← pow_succ', hBA_pow (j.1 + 1) hj]
      rw [Finset.sum_eq_single ⟨j.1 + 1, hj⟩ (fun k _ hkj ↦ by simp [Pi.single_eq_of_ne hkj])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp
    · have hjm : j.1 + 1 = m := by omega
      rw [← hBA_pow j.1 j.2, Matrix.mulVec_mulVec, ← pow_succ', hjm, hBm]
  exact ⟨S, hS_det, hAS, hBS⟩

end Levelt

section HermitianModel

private lemma charpoly_eval_eq_det {R : Type*} [CommRing R] {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n R) (t : R) :
    M.charpoly.eval t = (t • (1 : Matrix n n R) - M).det := by
  rw [Matrix.charpoly, ← Polynomial.coe_evalRingHom, RingHom.map_det]
  congr 1
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.charmatrix, Matrix.sub_apply,
    Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    Polynomial.coe_evalRingHom, Polynomial.eval_sub, Polynomial.eval_C]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

private lemma det_one_add_vecMulVec {m : ℕ} (u v : Fin m → ℂ) :
    (1 + Matrix.vecMulVec u v).det = 1 + v ⬝ᵥ u := by
  let U : Matrix (Fin m) Unit ℂ := Matrix.replicateCol Unit u
  let V : Matrix Unit (Fin m) ℂ := Matrix.replicateRow Unit v
  have hUV : U * V = Matrix.vecMulVec u v := (Matrix.vecMulVec_eq Unit u v).symm
  have hVU : V * U = Matrix.of fun _ _ ↦ v ⬝ᵥ u := by
    ext _ _
    simp [V, U, Matrix.mul_apply, dotProduct]
  have hch := Matrix.charpoly_mul_comm' U V
  have hev := congrArg (Polynomial.eval (-1 : ℂ)) hch
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Fintype.card_unit,
    Fintype.card_fin, pow_one, hUV, hVU] at hev
  have hdet1 : (Matrix.vecMulVec u v).charpoly.eval (-1 : ℂ) =
      (-1 : ℂ) ^ m * (1 + Matrix.vecMulVec u v).det := by
    rw [charpoly_eval_eq_det]
    have hmat : (-1 : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) - Matrix.vecMulVec u v =
        (-1 : ℂ) • (1 + Matrix.vecMulVec u v) := by
      ext i j; simp; ring
    rw [hmat, Matrix.det_smul, Fintype.card_fin]
  have hdet2 : (Matrix.of fun _ _ : Unit ↦ v ⬝ᵥ u).charpoly.eval (-1 : ℂ) = -(1 + v ⬝ᵥ u) := by
    rw [charpoly_eval_eq_det, Matrix.det_unique]
    simp
    ring
  rw [hdet1, hdet2] at hev
  have hne : (-1 : ℂ) ^ (m + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  apply mul_left_cancel₀ hne
  calc (-1 : ℂ) ^ (m + 1) * (1 + Matrix.vecMulVec u v).det
      = -1 * ((-1 : ℂ) ^ m * (1 + Matrix.vecMulVec u v).det) := by rw [pow_succ']; ring
    _ = (-1 : ℂ) ^ m * -(1 + v ⬝ᵥ u) := hev
    _ = (-1 : ℂ) ^ (m + 1) * (1 + v ⬝ᵥ u) := by rw [pow_succ']; ring

private lemma charpoly_diagonal_eq_prod {m : ℕ} (d : Fin m → ℂ) :
    (Matrix.diagonal d).charpoly = ∏ j : Fin m, (Polynomial.X - Polynomial.C (d j)) := by
  rw [Matrix.charpoly]
  have hdiag : (Matrix.diagonal d).charmatrix =
      Matrix.diagonal (fun j : Fin m ↦ Polynomial.X - Polynomial.C (d j)) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [Matrix.charmatrix, Matrix.scalar_apply]
    · simp [Matrix.charmatrix, Matrix.scalar_apply, hij]
  rw [hdiag, Matrix.det_diagonal]

private lemma exp_two_pi_I_sub_eq {x y : ℝ} :
    Complex.exp (2 * Real.pi * Complex.I * x) - Complex.exp (2 * Real.pi * Complex.I * y) =
      (2 * Complex.I) * Complex.exp (Real.pi * Complex.I * (x + y)) *
        (Real.sin (Real.pi * (x - y)) : ℂ) := by
  rw [Complex.ofReal_sin, Complex.sin]
  have h1 : Real.pi * Complex.I * (x + y) + Complex.I * ((Real.pi * (x - y) : ℝ) : ℂ) =
      2 * Real.pi * Complex.I * x := by push_cast; ring
  have h2 : Real.pi * Complex.I * (x + y) + -(Complex.I * ((Real.pi * (x - y) : ℝ) : ℂ)) =
      2 * Real.pi * Complex.I * y := by push_cast; ring
  have hI : (2 * Complex.I : ℂ) ≠ 0 := by simp [Complex.I_ne_zero]
  field_simp [hI]
  rw [Complex.I_sq, mul_sub]
  have hmul : ∀ a b c : ℂ, -1 * a * b - -1 * a * c = a * c - a * b := fun _ _ _ ↦ by ring
  rw [hmul, ← Complex.exp_add, ← Complex.exp_add, h1, h2]

private lemma lagrange_sub_monic {m : ℕ} (P Q : ℂ[X]) (b : Fin m → ℂ)
    (hb_inj : Function.Injective b)
    (hP_mon : P.Monic) (hP_deg : P.natDegree = m)
    (hQ_eq : Q = ∏ j : Fin m, (Polynomial.X - Polynomial.C (b j))) :
    P = Q + ∑ j : Fin m,
      Polynomial.C (P.eval (b j) / ∏ ℓ ∈ Finset.univ.erase j, (b j - b ℓ)) *
        ∏ ℓ ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (b ℓ)) := by
  let R : ℂ[X] := P - Q - ∑ j : Fin m,
    Polynomial.C (P.eval (b j) / ∏ ℓ ∈ Finset.univ.erase j, (b j - b ℓ)) *
      ∏ ℓ ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (b ℓ))
  have hQ_mon : Q.Monic := hQ_eq ▸ Polynomial.monic_prod_of_monic _ _ fun _ _ ↦
    Polynomial.monic_X_sub_C _
  have hQ_deg : Q.natDegree = m := by
    rw [hQ_eq, Polynomial.natDegree_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _]; simp
  have hPQ_deg : (P - Q).degree < m := by
    by_cases h0 : P - Q = 0
    · rw [h0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe m
    · rw [Polynomial.degree_eq_natDegree h0]
      refine WithBot.coe_lt_coe.mpr (lt_of_not_ge fun hge ↦ ?_)
      have hle : (P - Q).natDegree ≤ m := (Polynomial.natDegree_sub_le P Q).trans (by omega)
      have heq : (P - Q).natDegree = m := le_antisymm hle hge
      have hlc : (P - Q).leadingCoeff = 0 := by
        rw [Polynomial.leadingCoeff, heq, Polynomial.coeff_sub]
        have h1 : P.coeff m = 1 := by
          have h := hP_mon.leadingCoeff; rw [Polynomial.leadingCoeff, hP_deg] at h; exact h
        have h2 : Q.coeff m = 1 := by
          have h := hQ_mon.leadingCoeff; rw [Polynomial.leadingCoeff, hQ_deg] at h; exact h
        rw [h1, h2, sub_self]
      exact Polynomial.leadingCoeff_ne_zero.mpr h0 hlc
  have hsum_deg : (∑ j : Fin m,
      Polynomial.C (P.eval (b j) / ∏ ℓ ∈ Finset.univ.erase j, (b j - b ℓ)) *
        ∏ ℓ ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (b ℓ))).degree < m := by
    refine (Polynomial.degree_sum_le _ _).trans_lt ?_
    have hbot : (⊥ : WithBot ℕ) < (m : WithBot ℕ) := WithBot.bot_lt_coe m
    refine (Finset.sup_lt_iff hbot).mpr fun j _ ↦ ?_
    let c_j : ℂ := P.eval (b j) / ∏ ℓ ∈ Finset.univ.erase j, (b j - b ℓ)
    let q : ℂ[X] := ∏ ℓ ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (b ℓ))
    have hdeg_le : (Polynomial.C c_j * q).degree ≤ q.degree := by
      by_cases hc : c_j = 0
      · simp [hc]
      · rw [Polynomial.degree_C_mul hc]
    refine hdeg_le.trans_lt ?_
    have hmon_er : q.Monic :=
      Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _
    rw [Polynomial.degree_eq_natDegree hmon_er.ne_zero,
      Polynomial.natDegree_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _]
    have hcard : (Finset.univ.erase j).card = m - 1 := by simp
    have hm_pos : 0 < m := Fin.pos j
    simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one, hcard]
    exact Nat.cast_lt.mpr (by omega)
  have hR_deg : R.degree < m :=
    lt_of_le_of_lt (Polynomial.degree_sub_le _ _) (max_lt hPQ_deg hsum_deg)
  have hR_root : ∀ j : Fin m, R.eval (b j) = 0 := fun j ↦ by
    have hQ_ev : Q.eval (b j) = 0 := by
      rw [hQ_eq, Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
    have hden_ne : (∏ ℓ ∈ Finset.univ.erase j, (b j - b ℓ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun ℓ hℓ ↦
        sub_ne_zero.mpr fun h ↦ (Finset.mem_erase.mp hℓ).1 (hb_inj h).symm
    have hsum_ev : (∑ k : Fin m,
        Polynomial.C (P.eval (b k) / ∏ ℓ ∈ Finset.univ.erase k, (b k - b ℓ)) *
          ∏ ℓ ∈ Finset.univ.erase k, (Polynomial.X - Polynomial.C (b ℓ))).eval (b j) =
        P.eval (b j) := by
      rw [← Polynomial.coe_evalRingHom, map_sum, Finset.sum_eq_single j]
      · simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X]
        exact div_mul_cancel₀ _ hden_ne
      · intro k _ hkj
        simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X]
        have hzero : ∏ ℓ ∈ Finset.univ.erase k, (b j - b ℓ) = 0 :=
          Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hkj.symm, Finset.mem_univ j⟩) (sub_self _)
        rw [hzero, mul_zero]
      · intro h; exact absurd (Finset.mem_univ j) h
    simp only [R, Polynomial.eval_sub, hQ_ev, hsum_ev, sub_zero, sub_self]
  have hR0 : R = 0 := by
    by_contra hne
    have hcard_le : (Finset.univ.image b).card ≤ R.roots.card := by
      have hsub : (Finset.univ.image b).val ⊆ R.roots := by
        intro x hx
        rw [Finset.mem_val, Finset.mem_image] at hx
        obtain ⟨j, _, rfl⟩ := hx
        exact (Polynomial.mem_roots hne).mpr (hR_root j)
      exact Multiset.card_le_card ((Multiset.le_iff_subset (Finset.univ.image b).nodup).mpr hsub)
    have himg_card : (Finset.univ.image b).card = m := by
      rw [Finset.card_image_of_injective _ hb_inj, Finset.card_univ, Fintype.card_fin]
    have hroots_le : R.roots.card ≤ R.natDegree := Polynomial.card_roots' R
    have hdeg_lt : R.natDegree < m := by
      rw [Polynomial.degree_eq_natDegree hne] at hR_deg
      exact WithBot.coe_lt_coe.mp hR_deg
    omega
  linear_combination hR0

/-- **Beukers–Heckman positive definite Hermitian model**: for any `D : InterlacingPair`, there
exist positive weights `h : Fin D.m → ℝ` (`∀ j, 0 < h j`) and matrices `M₀', Minf'` with
characteristic polynomials `Q = D.polyB` and `P = D.polyA` (cast to `ℂ[X]`), rank-`≤ 1` difference
`Minf' - M₀'`, both preserving the positive definite diagonal Hermitian form `diag(h)`. -/
private theorem exists_hermitian_model (D : InterlacingPair) :
    ∃ (h : Fin D.m → ℝ) (M₀' Minf' : Matrix (Fin D.m) (Fin D.m) ℂ) (u v : Fin D.m → ℂ),
      (∀ j, 0 < h j) ∧
      M₀'.charpoly = D.polyB.map (Int.castRingHom ℂ) ∧
      Minf'.charpoly = D.polyA.map (Int.castRingHom ℂ) ∧
      Minf' - M₀' = Matrix.vecMulVec u v ∧
      M₀'ᴴ * Matrix.diagonal (fun j ↦ (h j : ℂ)) * M₀' =
        Matrix.diagonal (fun j ↦ (h j : ℂ)) ∧
      Minf'ᴴ * Matrix.diagonal (fun j ↦ (h j : ℂ)) * Minf' =
        Matrix.diagonal (fun j ↦ (h j : ℂ)) := by
  let a : Fin D.m → ℂ := fun k ↦ Complex.exp (2 * Real.pi * Complex.I * (D.α k : ℂ))
  let b : Fin D.m → ℂ := fun j ↦ Complex.exp (2 * Real.pi * Complex.I * (D.β j : ℂ))
  let Q : ℂ[X] := D.polyB.map (Int.castRingHom ℂ)
  let P : ℂ[X] := D.polyA.map (Int.castRingHom ℂ)
  have hb_inj : Function.Injective b := by
    intro i j heq
    rw [Complex.exp_eq_exp_iff_exists_int] at heq
    obtain ⟨n, hn⟩ := heq
    have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hqC : (D.β i : ℂ) = (D.β j : ℂ) + (n : ℂ) :=
      mul_left_cancel₀ hpi (by linear_combination hn)
    have hqQ : D.β i = D.β j + (n : ℚ) := by exact_mod_cast hqC
    have hbi := D.β_pos i; have hbi1 := D.β_le_one i
    have hbj := D.β_pos j; have hbj1 := D.β_le_one j
    have hn0 : n = 0 := by
      have h1 : (-1 : ℤ) < n := by exact_mod_cast (show (-1 : ℚ) < (n : ℚ) by linarith)
      have h2 : n < 1 := by exact_mod_cast (show (n : ℚ) < 1 by linarith)
      omega
    have hβeq : D.β i = D.β j := by simpa [hn0] using hqQ
    exact D.β_strictMono.injective hβeq
  let h : Fin D.m → ℝ := fun j ↦
    (∏ k : Fin D.m, Real.sin (Real.pi * ((D.β j : ℝ) - (D.α k : ℝ)))) /
      (∏ ℓ ∈ Finset.univ.erase j, Real.sin (Real.pi * ((D.β j : ℝ) - (D.β ℓ : ℝ))))
  -- 1. Positivity of every `h j` by pairing `k` with `k` on `univ.erase j`.
  have hh_pos : ∀ j : Fin D.m, 0 < h j := fun j ↦ by
    have hsplit_num : ∏ k : Fin D.m, Real.sin (Real.pi * ((D.β j : ℝ) - (D.α k : ℝ))) =
        Real.sin (Real.pi * ((D.β j : ℝ) - (D.α j : ℝ))) *
          ∏ k ∈ Finset.univ.erase j, Real.sin (Real.pi * ((D.β j : ℝ) - (D.α k : ℝ))) :=
      (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)).symm
    have hrew : h j = Real.sin (Real.pi * ((D.β j : ℝ) - (D.α j : ℝ))) *
        ∏ k ∈ Finset.univ.erase j,
          (Real.sin (Real.pi * ((D.β j : ℝ) - (D.α k : ℝ))) /
            Real.sin (Real.pi * ((D.β j : ℝ) - (D.β k : ℝ)))) := by
      dsimp only [h]; rw [hsplit_num, mul_div_assoc, Finset.prod_div_distrib]
    rw [hrew]
    refine mul_pos ?_ (Finset.prod_pos fun k hk ↦ ?_)
    · have h1 : (0 : ℝ) < (D.β j : ℝ) - (D.α j : ℝ) := by exact_mod_cast sub_pos.mpr (D.α_lt_β j)
      have h2 : (D.β j : ℝ) - (D.α j : ℝ) < 1 := by
        have hα0 : (0 : ℝ) < (D.α j : ℝ) := by exact_mod_cast D.α_pos j
        have hβ1 : (D.β j : ℝ) ≤ 1 := by exact_mod_cast D.β_le_one j
        linarith
      exact Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos h1) (by nlinarith [Real.pi_pos])
    · have hne : k ≠ j := (Finset.mem_erase.mp hk).1
      rcases lt_or_gt_of_ne hne with hkj | hjk
      · have hα_pos : (0 : ℝ) < (D.β j : ℝ) - (D.α k : ℝ) := by
          exact_mod_cast sub_pos.mpr ((D.α_strictMono hkj).trans (D.α_lt_β j))
        have hα_lt1 : (D.β j : ℝ) - (D.α k : ℝ) < 1 := by
          have h1 : (0 : ℝ) < (D.α k : ℝ) := by exact_mod_cast D.α_pos k
          have h2 : (D.β j : ℝ) ≤ 1 := by exact_mod_cast D.β_le_one j
          linarith
        have hβ_pos : (0 : ℝ) < (D.β j : ℝ) - (D.β k : ℝ) := by
          exact_mod_cast sub_pos.mpr (D.β_strictMono hkj)
        have hβ_lt1 : (D.β j : ℝ) - (D.β k : ℝ) < 1 := by
          have h1 : (0 : ℝ) < (D.β k : ℝ) := by exact_mod_cast D.β_pos k
          have h2 : (D.β j : ℝ) ≤ 1 := by exact_mod_cast D.β_le_one j
          linarith
        exact div_pos
          (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hα_pos) (by nlinarith [Real.pi_pos]))
          (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hβ_pos) (by nlinarith [Real.pi_pos]))
      · have hα_neg : (D.β j : ℝ) - (D.α k : ℝ) < 0 := by
          have hlt : D.β j < D.α k :=
            (D.β_lt_α_succ j (by have := k.2; omega)).trans_le
              (D.α_strictMono.monotone (show (⟨j.1 + 1, by omega⟩ : Fin D.m) ≤ k from hjk))
          exact_mod_cast sub_neg.mpr hlt
        have hα_gt : (-1 : ℝ) < (D.β j : ℝ) - (D.α k : ℝ) := by
          have h1 : (0 : ℝ) < (D.β j : ℝ) := by exact_mod_cast D.β_pos j
          have h2 : (D.α k : ℝ) < 1 := by exact_mod_cast D.α_lt_one k
          linarith
        have hβ_neg : (D.β j : ℝ) - (D.β k : ℝ) < 0 := by
          exact_mod_cast sub_neg.mpr (D.β_strictMono hjk)
        have hβ_gt : (-1 : ℝ) < (D.β j : ℝ) - (D.β k : ℝ) := by
          have h1 : (0 : ℝ) < (D.β j : ℝ) := by exact_mod_cast D.β_pos j
          have h2 : (D.β k : ℝ) ≤ 1 := by exact_mod_cast D.β_le_one k
          linarith
        exact div_pos_of_neg_of_neg
          (Real.sin_neg_of_neg_of_neg_pi_lt (mul_neg_of_pos_of_neg Real.pi_pos hα_neg)
            (by nlinarith [Real.pi_pos]))
          (Real.sin_neg_of_neg_of_neg_pi_lt (mul_neg_of_pos_of_neg Real.pi_pos hβ_neg)
            (by nlinarith [Real.pi_pos]))
  -- 2. Residue identity `P.eval (b j) / ∏_{ℓ ≠ j} (b j - b ℓ) = 2 * b j * h j`.
  have hres : ∀ j : Fin D.m,
      P.eval (b j) / (∏ ℓ ∈ Finset.univ.erase j, (b j - b ℓ)) = 2 * b j * (h j : ℂ) := fun j ↦ by
    have hP_ev : P.eval (b j) = ∏ k : Fin D.m, (b j - a k) := by
      simp [P, D.polyA_eq_prod, Polynomial.eval_prod, a]
    rw [hP_ev]
    have hnum : ∏ k : Fin D.m, (b j - a k) =
        (2 * Complex.I) ^ D.m *
          Complex.exp (Real.pi * Complex.I *
            ((D.m : ℂ) * (D.β j : ℂ) + ∑ k : Fin D.m, (D.α k : ℂ))) *
          ((∏ k : Fin D.m, Real.sin (Real.pi * ((D.β j : ℝ) - (D.α k : ℝ))) : ℝ) : ℂ) := by
      have hfac : ∀ k : Fin D.m, b j - a k =
          (2 * Complex.I) * Complex.exp (Real.pi * Complex.I * ((D.β j : ℂ) + (D.α k : ℂ))) *
            (Real.sin (Real.pi * ((D.β j : ℝ) - (D.α k : ℝ))) : ℂ) := fun k ↦ by
        simpa [a, b, Complex.ofReal_ratCast] using
          exp_two_pi_I_sub_eq (x := (D.β j : ℝ)) (y := (D.α k : ℝ))
      rw [Finset.prod_congr rfl fun k _ ↦ hfac k, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Complex.exp_sum,
        ← Complex.ofReal_prod]
      congr 2; congr 1
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
    have hden : ∏ ℓ ∈ Finset.univ.erase j, (b j - b ℓ) =
        (2 * Complex.I) ^ (D.m - 1) *
          Complex.exp (Real.pi * Complex.I *
            (((D.m - 1 : ℕ) : ℂ) * (D.β j : ℂ) + ∑ ℓ ∈ Finset.univ.erase j, (D.β ℓ : ℂ))) *
          ((∏ ℓ ∈ Finset.univ.erase j,
            Real.sin (Real.pi * ((D.β j : ℝ) - (D.β ℓ : ℝ))) : ℝ) : ℂ) := by
      have hfac : ∀ ℓ ∈ Finset.univ.erase j, b j - b ℓ =
          (2 * Complex.I) * Complex.exp (Real.pi * Complex.I * ((D.β j : ℂ) + (D.β ℓ : ℂ))) *
            (Real.sin (Real.pi * ((D.β j : ℝ) - (D.β ℓ : ℝ))) : ℂ) := fun ℓ _ ↦ by
        simpa [b, Complex.ofReal_ratCast] using
          exp_two_pi_I_sub_eq (x := (D.β j : ℝ)) (y := (D.β ℓ : ℝ))
      rw [Finset.prod_congr rfl hfac, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
        Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ,
        Fintype.card_fin, ← Complex.exp_sum, ← Complex.ofReal_prod]
      congr 2; congr 1
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
    have hsin_den_ne : (∏ ℓ ∈ Finset.univ.erase j,
        Real.sin (Real.pi * ((D.β j : ℝ) - (D.β ℓ : ℝ)))) ≠ 0 := by
      intro h0
      have hhj0 : h j = 0 := by dsimp only [h]; rw [h0, div_zero]
      exact (hh_pos j).ne' hhj0
    have hphase :
        (2 * Complex.I) ^ D.m / (2 * Complex.I) ^ (D.m - 1) *
          (Complex.exp (Real.pi * Complex.I *
            ((D.m : ℂ) * (D.β j : ℂ) + ∑ k : Fin D.m, (D.α k : ℂ))) /
          Complex.exp (Real.pi * Complex.I *
            (((D.m - 1 : ℕ) : ℂ) * (D.β j : ℂ) + ∑ ℓ ∈ Finset.univ.erase j, (D.β ℓ : ℂ)))) =
        2 * b j := by
      have hm_eq : D.m = (D.m - 1) + 1 := by have := D.hm; omega
      have h2I : (2 * Complex.I) ^ D.m / (2 * Complex.I) ^ (D.m - 1) = 2 * Complex.I := by
        conv_lhs => rw [hm_eq, pow_succ]
        exact mul_div_cancel_left₀ _ (pow_ne_zero _ (by simp [Complex.I_ne_zero]))
      rw [h2I, ← Complex.exp_sub]
      have hsum_er : (∑ ℓ ∈ Finset.univ.erase j, (D.β ℓ : ℂ)) + (D.β j : ℂ) =
          ∑ ℓ : Fin D.m, (D.β ℓ : ℂ) :=
        Finset.sum_erase_add Finset.univ (fun ℓ ↦ (D.β ℓ : ℂ)) (Finset.mem_univ j)
      have hdiff_sum :
          (∑ k : Fin D.m, (D.α k : ℂ)) - (∑ ℓ : Fin D.m, (D.β ℓ : ℂ)) = -(1 / 2 : ℂ) := by
        have hQ := D.sum_β_sub_sum_α
        have hC : (∑ ℓ : Fin D.m, (D.β ℓ : ℂ)) - (∑ k : Fin D.m, (D.α k : ℂ)) = 1 / 2 := by
          simpa [Rat.cast_sub, Rat.cast_sum] using congrArg (Rat.cast (K := ℂ)) hQ
        linear_combination -hC
      have hcast_m : ((D.m - 1 : ℕ) : ℂ) = (D.m : ℂ) - 1 := by
        rw [Nat.cast_sub D.hm, Nat.cast_one]
      have hexp_arg :
          Real.pi * Complex.I * ((D.m : ℂ) * (D.β j : ℂ) + ∑ k : Fin D.m, (D.α k : ℂ)) -
            Real.pi * Complex.I *
              (((D.m - 1 : ℕ) : ℂ) * (D.β j : ℂ) + ∑ ℓ ∈ Finset.univ.erase j, (D.β ℓ : ℂ)) =
          2 * Real.pi * Complex.I * (D.β j : ℂ) + (-(Real.pi / 2) : ℝ) * Complex.I := by
        rw [hcast_m]; push_cast
        linear_combination -(Real.pi * Complex.I) * hsum_er + (Real.pi * Complex.I) * hdiff_sum
      rw [hexp_arg, Complex.exp_add, Complex.exp_mul_I]
      have hcos : Complex.cos (-(Real.pi / 2) : ℝ) = 0 := by simp
      have hsin : Complex.sin (-(Real.pi / 2) : ℝ) = -1 := by simp
      rw [hcos, hsin]
      dsimp only [b]
      have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
      linear_combination -(2 * Complex.exp (2 * Real.pi * Complex.I * (D.β j : ℂ))) * hI2
    rw [hnum, hden]
    dsimp only [h]
    rw [Complex.ofReal_div, mul_div_mul_comm, mul_div_mul_comm, hphase]
  -- 3. Lagrange interpolation and evaluation at `0` prove `∑ j, h j = 1`.
  have hlag := lagrange_sub_monic P Q b hb_inj (D.polyA_monic.map _)
    (by rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective, D.polyA_natDegree])
    D.polyB_eq_prod
  have hlag_h : P = Q + ∑ j : Fin D.m,
      Polynomial.C (2 * b j * (h j : ℂ)) *
        ∏ ℓ ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (b ℓ)) := by
    rw [hlag]; congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hres j]
  have hsum_h : ∑ j : Fin D.m, h j = 1 := by
    have hP0 : P.eval 0 = 1 := by
      rw [show P = ∏ k : Fin D.m, (Polynomial.X - Polynomial.C (a k)) from D.polyA_eq_prod,
        Polynomial.eval_prod]
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      have hprod : ∏ k : Fin D.m, (0 - a k) = (-1 : ℂ) ^ D.m * ∏ k : Fin D.m, a k := by
        simp only [zero_sub, Finset.prod_neg, Finset.card_univ, Fintype.card_fin]
      rw [hprod]
      have hsumA : ∑ k : Fin D.m, (D.α k : ℂ) = (D.m : ℂ) / 2 := by
        rw [← Rat.cast_sum, D.sum_α]; push_cast; rfl
      have hexp : ∏ k : Fin D.m, a k = (-1 : ℂ) ^ D.m := by
        dsimp only [a]
        rw [← Complex.exp_sum, ← Finset.mul_sum, hsumA]
        have harg : 2 * Real.pi * Complex.I * ((D.m : ℂ) / 2) =
            (D.m : ℂ) * (Real.pi * Complex.I) := by ring
        rw [harg, Complex.exp_nat_mul, Complex.exp_pi_mul_I]
      rw [hexp, ← mul_pow]; simp
    have hQ0 : Q.eval 0 = -1 := by
      rw [show Q = ∏ j : Fin D.m, (Polynomial.X - Polynomial.C (b j)) from D.polyB_eq_prod,
        Polynomial.eval_prod]
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      have hprod : ∏ j : Fin D.m, (0 - b j) = (-1 : ℂ) ^ D.m * ∏ j : Fin D.m, b j := by
        simp only [zero_sub, Finset.prod_neg, Finset.card_univ, Fintype.card_fin]
      rw [hprod]
      have hsumB : ∑ j : Fin D.m, (D.β j : ℂ) = ((D.m : ℂ) + 1) / 2 := by
        rw [← Rat.cast_sum, D.sum_β]; push_cast; rfl
      have hexp : ∏ j : Fin D.m, b j = (-1 : ℂ) ^ (D.m + 1) := by
        dsimp only [b]
        rw [← Complex.exp_sum, ← Finset.mul_sum, hsumB]
        have harg : 2 * Real.pi * Complex.I * (((D.m : ℂ) + 1) / 2) =
            ((D.m + 1 : ℕ) : ℂ) * (Real.pi * Complex.I) := by push_cast; ring
        rw [harg, Complex.exp_nat_mul, Complex.exp_pi_mul_I]
      rw [hexp, pow_succ, ← mul_assoc, ← mul_pow]; simp
    have hev0 := congrArg (Polynomial.evalRingHom (0 : ℂ)) hlag_h
    simp only [map_add, map_sum, Polynomial.coe_evalRingHom, hP0, hQ0] at hev0
    have hterm0 : ∀ j : Fin D.m,
        (Polynomial.C (2 * b j * (h j : ℂ)) *
          ∏ ℓ ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (b ℓ))).eval 0 =
        2 * (h j : ℂ) := fun j ↦ by
      have hQsplit : (0 - b j) * ∏ ℓ ∈ Finset.univ.erase j, (0 - b ℓ) = Q.eval 0 := by
        rw [show Q = ∏ ℓ : Fin D.m, (Polynomial.X - Polynomial.C (b ℓ)) from D.polyB_eq_prod,
          Polynomial.eval_prod]
        simpa using Finset.mul_prod_erase Finset.univ (fun ℓ ↦ (0 : ℂ) - b ℓ) (Finset.mem_univ j)
      rw [hQ0, zero_sub] at hQsplit
      have hbj_ne : b j ≠ 0 := Complex.exp_ne_zero _
      have her0 : ∏ ℓ ∈ Finset.univ.erase j, (0 - b ℓ) = (b j)⁻¹ := by
        apply mul_left_cancel₀ (neg_ne_zero.mpr hbj_ne)
        rw [hQsplit]
        field_simp [hbj_ne]
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_sub,
        Polynomial.eval_X, her0]
      field_simp [hbj_ne]
    rw [Finset.sum_congr rfl fun j _ ↦ hterm0 j, ← Finset.mul_sum] at hev0
    have hsumC : (∑ j : Fin D.m, (h j : ℂ)) = 1 := by linear_combination -(1 / 2 : ℂ) * hev0
    exact_mod_cast (show ((∑ j : Fin D.m, h j : ℝ) : ℂ) = 1 by simpa using hsumC)
  -- 4. Build `H`, reflection `R`, and `M₀' = diag(b)`, `Minf' = M₀' * R`.
  let H : Matrix (Fin D.m) (Fin D.m) ℂ := Matrix.diagonal fun j ↦ (h j : ℂ)
  let ones : Fin D.m → ℂ := fun _ ↦ 1
  let hC : Fin D.m → ℂ := fun j ↦ (h j : ℂ)
  let R : Matrix (Fin D.m) (Fin D.m) ℂ := 1 - (2 : ℂ) • Matrix.vecMulVec ones hC
  let M₀' : Matrix (Fin D.m) (Fin D.m) ℂ := Matrix.diagonal b
  let Minf' : Matrix (Fin D.m) (Fin D.m) ℂ := M₀' * R
  have hsum_hC : ∑ j : Fin D.m, hC j = 1 := by
    dsimp only [hC]; exact_mod_cast hsum_h
  have hM₀'_unit : M₀'ᴴ * H * M₀' = H := by
    have hdiagH : M₀'ᴴ = Matrix.diagonal (fun j ↦ star (b j)) := by
      ext i j
      simp only [M₀', Matrix.conjTranspose_apply, Matrix.diagonal_apply]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij, Ne.symm hij]
    rw [hdiagH]
    ext i j
    simp only [M₀', H, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij
      have hconj : star (b i) * b i = 1 := by
        dsimp only [b]
        rw [RCLike.star_def, ← Complex.exp_conj]
        have harg : (starRingEnd ℂ) (2 * Real.pi * Complex.I * (D.β i : ℂ)) +
            2 * Real.pi * Complex.I * (D.β i : ℂ) = 0 := by
          simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
            show (D.β i : ℂ) = ((D.β i : ℝ) : ℂ) from (Complex.ofReal_ratCast _).symm]
          ring
        rw [← Complex.exp_add, harg, Complex.exp_zero]
      simp only [↓reduceIte]
      calc star (b i) * (h i : ℂ) * b i = (h i : ℂ) * (star (b i) * b i) := by ring
        _ = (h i : ℂ) := by rw [hconj, mul_one]
    · simp [hij]
  have hR_unit : Rᴴ * H * R = H := by
    have hRhH : Rᴴ * H = H - (2 : ℂ) • Matrix.vecMulVec hC hC := by
      ext i j
      simp only [H, R, ones, hC, Matrix.mul_diagonal, Matrix.conjTranspose_sub,
        Matrix.conjTranspose_one, Matrix.conjTranspose_smul, Matrix.sub_apply, Matrix.one_apply,
        Matrix.smul_apply, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply,
        Matrix.diagonal_apply, star_ofNat, star_mul', star_one, RCLike.star_def,
        Complex.conj_ofReal, smul_eq_mul]
      by_cases hij : i = j
      · subst hij; simp only [↓reduceIte]; ring
      · simp only [hij, ↓reduceIte]; ring
    have hH_v : H * Matrix.vecMulVec ones hC = Matrix.vecMulVec hC hC := by
      ext i j
      simp [H, ones, hC, Matrix.diagonal_mul, Matrix.vecMulVec_apply]
    have hvv : Matrix.vecMulVec hC hC * Matrix.vecMulVec ones hC = Matrix.vecMulVec hC hC := by
      ext i j
      simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, ones, one_mul]
      calc ∑ k : Fin D.m, hC i * hC k * hC j
          = (∑ k : Fin D.m, hC k) * (hC i * hC j) := by
              rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ by ring
        _ = hC i * hC j := by rw [hsum_hC, one_mul]
    rw [hRhH]
    dsimp only [R]
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_smul,
      Matrix.smul_mul, hH_v, hvv]
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hMinf'_unit : Minf'ᴴ * H * Minf' = H := by
    dsimp only [Minf']
    rw [Matrix.conjTranspose_mul]
    calc (Rᴴ * M₀'ᴴ) * H * (M₀' * R) = Rᴴ * (M₀'ᴴ * H * M₀') * R := by simp [Matrix.mul_assoc]
      _ = Rᴴ * H * R := by rw [hM₀'_unit]
      _ = H := hR_unit
  have hdiff : Minf' - M₀' = Matrix.vecMulVec (fun j ↦ -2 * b j) hC := by
    ext i j
    simp only [Minf', M₀', R, ones, hC, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.one_apply,
      Matrix.smul_apply, Matrix.vecMulVec_apply, Matrix.diagonal_apply, smul_eq_mul, one_mul]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte]; ring
    · simp only [hij, ↓reduceIte]; ring
  have hM₀'_char : M₀'.charpoly = Q := by
    rw [charpoly_diagonal_eq_prod]
    exact D.polyB_eq_prod.symm
  have hMinf'_char : Minf'.charpoly = P := by
    have heval_eq : ∀ t : ℂ, (∀ j : Fin D.m, t ≠ b j) → Minf'.charpoly.eval t = P.eval t := by
      intro t ht
      have htb_ne : ∀ j : Fin D.m, t - b j ≠ 0 := fun j ↦ sub_ne_zero.mpr (ht j)
      have hchar_ev : Minf'.charpoly.eval t =
          (t • (1 : Matrix (Fin D.m) (Fin D.m) ℂ) - Minf').det := charpoly_eval_eq_det Minf' t
      let u_t : Fin D.m → ℂ := fun j ↦ 2 * b j / (t - b j)
      have hfac : t • (1 : Matrix (Fin D.m) (Fin D.m) ℂ) - Minf' =
          Matrix.diagonal (fun j ↦ t - b j) * (1 + Matrix.vecMulVec u_t hC) := by
        ext i j
        have hMinf_ij : Minf' i j = (if i = j then b i else 0) - 2 * b i * hC j := by
          have := congrFun (congrFun hdiff i) j
          simp only [Matrix.sub_apply, Matrix.vecMulVec_apply, M₀', Matrix.diagonal_apply] at this
          linear_combination this
        rw [Matrix.diagonal_mul, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
          Matrix.add_apply, Matrix.one_apply, Matrix.vecMulVec_apply, hMinf_ij]
        dsimp only [u_t]
        have hne := htb_ne i
        by_cases hij : i = j
        · subst hij; simp only [↓reduceIte, smul_eq_mul, mul_one]; field_simp [hne]; ring
        · simp only [hij, ↓reduceIte, smul_eq_mul, mul_zero, zero_add]; field_simp [hne]; ring
      rw [hchar_ev, hfac, Matrix.det_mul, Matrix.det_diagonal, det_one_add_vecMulVec]
      have hQ_ev : ∏ j : Fin D.m, (t - b j) = Q.eval t := by
        rw [show Q = ∏ j : Fin D.m, (Polynomial.X - Polynomial.C (b j)) from D.polyB_eq_prod,
          Polynomial.eval_prod]
        simp
      have hdot : hC ⬝ᵥ u_t = ∑ j : Fin D.m, 2 * b j * hC j / (t - b j) := by
        simp only [dotProduct, u_t]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hQ_ev, hdot, mul_add, mul_one, Finset.mul_sum]
      have hterm : ∀ j : Fin D.m,
          Q.eval t * (2 * b j * hC j / (t - b j)) =
            (2 * b j * hC j) * ∏ ℓ ∈ Finset.univ.erase j, (t - b ℓ) := fun j ↦ by
        have hQsplit : Q.eval t = (t - b j) * ∏ ℓ ∈ Finset.univ.erase j, (t - b ℓ) := by
          rw [← hQ_ev]
          exact (Finset.mul_prod_erase Finset.univ (fun ℓ ↦ t - b ℓ) (Finset.mem_univ j)).symm
        rw [hQsplit]
        have hne := htb_ne j
        field_simp [hne]
      rw [Finset.sum_congr rfl fun j _ ↦ hterm j]
      have hP_ev := congrArg (Polynomial.evalRingHom t) hlag_h
      simp only [map_add, map_sum, Polynomial.coe_evalRingHom, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X] at hP_ev
      exact hP_ev.symm
    by_contra hne
    have hdiff_ne : Minf'.charpoly - P ≠ 0 := sub_ne_zero.mpr hne
    let bad : Finset ℂ := (Minf'.charpoly - P).roots.toFinset ∪ Finset.univ.image b
    obtain ⟨t, ht_not⟩ := Infinite.exists_notMem_finset bad
    have ht_b : ∀ j : Fin D.m, t ≠ b j := fun j htb ↦
      ht_not (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, htb.symm⟩))
    have ht_root : t ∈ (Minf'.charpoly - P).roots := by
      rw [Polynomial.mem_roots hdiff_ne, Polynomial.IsRoot.def, Polynomial.eval_sub,
        heval_eq t ht_b, sub_self]
    exact ht_not (Finset.mem_union_left _ (Multiset.mem_toFinset.mpr ht_root))
  exact ⟨h, M₀', Minf', fun j ↦ -2 * b j, hC, hh_pos, hM₀'_char, hMinf'_char, hdiff,
    hM₀'_unit, hMinf'_unit⟩

end HermitianModel

section Finiteness

private lemma coprime_polyA_polyB (D : InterlacingPair) :
    IsCoprime (D.polyA.map (Int.castRingHom ℂ)) (D.polyB.map (Int.castRingHom ℂ)) := by
  rw [D.polyA_eq_prod, D.polyB_eq_prod]
  refine IsCoprime.prod_left fun i _ ↦ IsCoprime.prod_right fun j _ ↦ ?_
  have hne : Complex.exp (2 * Real.pi * Complex.I * (D.α i : ℂ)) ≠
      Complex.exp (2 * Real.pi * Complex.I * (D.β j : ℂ)) := by
    intro heq
    rw [Complex.exp_eq_exp_iff_exists_int] at heq
    obtain ⟨n, hn⟩ := heq
    have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hqC : (D.α i : ℂ) = (D.β j : ℂ) + (n : ℂ) :=
      mul_left_cancel₀ hpi (by linear_combination hn)
    have hqQ : D.α i = D.β j + (n : ℚ) := by exact_mod_cast hqC
    have hα0 := D.α_pos i; have hα1 := D.α_lt_one i
    have hβ0 := D.β_pos j; have hβ1 := D.β_le_one j
    have hn0 : n = 0 := by
      have h1 : (-1 : ℤ) < n := by exact_mod_cast (show (-1 : ℚ) < (n : ℚ) by linarith)
      have h2 : n < 1 := by exact_mod_cast (show (n : ℚ) < 1 by linarith)
      omega
    have heqQ : D.α i = D.β j := by simpa [hn0] using hqQ
    rcases le_or_gt i j with hij | hji
    · exact (lt_of_le_of_lt (D.α_strictMono.monotone hij) (D.α_lt_β j)).ne heqQ
    · have hlt : D.β j < D.α i :=
        (D.β_lt_α_succ j (by have := i.2; omega)).trans_le
          (D.α_strictMono.monotone (show (⟨j.1 + 1, by omega⟩ : Fin D.m) ≤ i from hji))
      exact hlt.ne' heqQ
  let a := Complex.exp (2 * Real.pi * Complex.I * (D.α i : ℂ))
  let b := Complex.exp (2 * Real.pi * Complex.I * (D.β j : ℂ))
  have hsub : a - b ≠ 0 := sub_ne_zero.mpr hne
  refine ⟨Polynomial.C (-(a - b)⁻¹), Polynomial.C (a - b)⁻¹, ?_⟩
  have h1 : Polynomial.C (-(a - b)⁻¹) * (Polynomial.X - Polynomial.C a) +
      Polynomial.C (a - b)⁻¹ * (Polynomial.X - Polynomial.C b) =
      Polynomial.C ((a - b)⁻¹ * (a - b)) := by
    simp only [map_neg, map_mul, map_sub]; ring
  rw [h1, inv_mul_cancel₀ hsub, map_one]

private lemma det_companionMatrix_eq {R : Type*} [CommRing R] [Nontrivial R] (p : R[X]) {m : ℕ}
    (hm : 0 < m) (hp_mon : p.Monic) (hp_deg : p.natDegree = m) :
    (companionMatrix p m).det = (-1 : R) ^ m * p.eval 0 := by
  have hch := congrArg (Polynomial.eval 0) (charpoly_companionMatrix p hm hp_mon hp_deg)
  rw [charpoly_eval_eq_det] at hch
  have hmat : (0 : R) • (1 : Matrix (Fin m) (Fin m) R) - companionMatrix p m =
      (-1 : R) • companionMatrix p m := by
    ext i j; simp
  rw [hmat, Matrix.det_smul, Fintype.card_fin] at hch
  calc (companionMatrix p m).det
      = (-1 : R) ^ m * ((-1 : R) ^ m * (companionMatrix p m).det) := by
          rw [← mul_assoc, ← mul_pow]; simp
    _ = (-1 : R) ^ m * p.eval 0 := by rw [hch]

private lemma finite_int_preserving_hermitian {m : ℕ} (hm : 0 < m) (h : Fin m → ℝ)
    (hh : ∀ j, 0 < h j) (S₀ : Matrix (Fin m) (Fin m) ℂ) (hS₀ : S₀.det ≠ 0) :
    Set.Finite {g : Matrix (Fin m) (Fin m) ℤ |
      let gC := g.map (Int.castRingHom ℂ)
      gCᴴ * (S₀ᴴ * Matrix.diagonal (fun j ↦ (h j : ℂ)) * S₀) * gC =
        S₀ᴴ * Matrix.diagonal (fun j ↦ (h j : ℂ)) * S₀} := by
  let H : Matrix (Fin m) (Fin m) ℂ := Matrix.diagonal fun j ↦ (h j : ℂ)
  let H' : Matrix (Fin m) (Fin m) ℂ := S₀ᴴ * H * S₀
  have hS₀_unit : IsUnit S₀.det := isUnit_iff_ne_zero.mpr hS₀
  have hS₀_mul_inv : S₀ * S₀⁻¹ = 1 := Matrix.mul_nonsing_inv S₀ hS₀_unit
  have hS₀_inv_mul : S₀⁻¹ * S₀ = 1 := Matrix.nonsing_inv_mul S₀ hS₀_unit
  have hne_univ : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  let hmin : ℝ := Finset.univ.inf' hne_univ h
  let hmax : ℝ := Finset.univ.sup' hne_univ h
  have hhmin_pos : 0 < hmin := (Finset.lt_inf'_iff hne_univ).mpr fun j _ ↦ hh j
  have hhmin_le : ∀ j : Fin m, hmin ≤ h j := fun j ↦ Finset.inf'_le h (Finset.mem_univ j)
  have hh_le_max : ∀ j : Fin m, h j ≤ hmax := fun j ↦ Finset.le_sup' h (Finset.mem_univ j)
  let M_U : ℝ := Real.sqrt (hmax / hmin)
  let B : ℝ := ∑ k : Fin m, ∑ l : Fin m,
    (Finset.univ.sup' hne_univ fun a ↦ ‖S₀⁻¹ a k‖) * M_U *
      (Finset.univ.sup' hne_univ fun b ↦ ‖S₀ l b‖)
  let N : ℤ := ⌈B⌉ + 1
  have hsub : {g : Matrix (Fin m) (Fin m) ℤ |
      let gC := g.map (Int.castRingHom ℂ)
      gCᴴ * H' * gC = H'} ⊆
      Set.pi Set.univ fun _ : Fin m ↦ Set.pi Set.univ fun _ : Fin m ↦
        ((Finset.Icc (-N) N : Finset ℤ) : Set ℤ) := by
    intro g hg a _ b _
    dsimp only [Set.mem_ofPred_eq] at hg
    let gC : Matrix (Fin m) (Fin m) ℂ := g.map (Int.castRingHom ℂ)
    let U : Matrix (Fin m) (Fin m) ℂ := S₀ * gC * S₀⁻¹
    have hU_unit : Uᴴ * H * U = H := by
      have h1 : Uᴴ * H * U = (S₀⁻¹)ᴴ * (gCᴴ * H' * gC) * S₀⁻¹ := by
        dsimp only [U, H']
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      rw [h1, hg]
      have hS₀_inv_conj : (S₀⁻¹)ᴴ * S₀ᴴ = 1 := by
        rw [← Matrix.conjTranspose_mul, hS₀_mul_inv, Matrix.conjTranspose_one]
      calc (S₀⁻¹)ᴴ * (S₀ᴴ * H * S₀) * S₀⁻¹
          = ((S₀⁻¹)ᴴ * S₀ᴴ) * H * (S₀ * S₀⁻¹) := by simp only [Matrix.mul_assoc]
        _ = H := by rw [hS₀_inv_conj, hS₀_mul_inv, Matrix.one_mul, Matrix.mul_one]
    have hU_norm : ∀ i j : Fin m, ‖U i j‖ ≤ M_U := by
      intro i j
      have hdiag := congrFun (congrFun hU_unit j) j
      have hdiag_lhs : (Uᴴ * H * U) j j = ∑ k : Fin m, (h k : ℂ) * (star (U k j) * U k j) := by
        rw [Matrix.mul_apply]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [show (Uᴴ * H) j k = star (U k j) * (h k : ℂ) by
          simp [H, Matrix.mul_diagonal, Matrix.conjTranspose_apply]]
        ring
      have hdiag_rhs : H j j = (h j : ℂ) := by simp [H]
      rw [hdiag_lhs, hdiag_rhs] at hdiag
      have hre := congrArg Complex.re hdiag
      simp only [Complex.re_sum, Complex.ofReal_re] at hre
      have hterm_re : ∀ k : Fin m,
          ((h k : ℂ) * (star (U k j) * U k j)).re = h k * ‖U k j‖ ^ 2 := fun k ↦ by
        rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        have hcs : star (U k j) * U k j = ((‖U k j‖ ^ 2 : ℝ) : ℂ) := by
          rw [RCLike.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        rw [hcs, Complex.ofReal_re]
      rw [Finset.sum_congr rfl fun k _ ↦ hterm_re k] at hre
      have hterm_le : h i * ‖U i j‖ ^ 2 ≤ h j := by
        rw [← hre]
        exact Finset.single_le_sum (f := fun k : Fin m ↦ h k * ‖U k j‖ ^ 2)
          (fun k _ ↦ mul_nonneg (hh k).le (sq_nonneg _)) (Finset.mem_univ i)
      have hsq_le : ‖U i j‖ ^ 2 ≤ hmax / hmin := by
        rw [le_div_iff₀ hhmin_pos]
        calc ‖U i j‖ ^ 2 * hmin = hmin * ‖U i j‖ ^ 2 := mul_comm _ _
          _ ≤ h i * ‖U i j‖ ^ 2 := mul_le_mul_of_nonneg_right (hhmin_le i) (sq_nonneg _)
          _ ≤ h j := hterm_le
          _ ≤ hmax := hh_le_max j
      have hratio_nn : 0 ≤ hmax / hmin :=
        div_nonneg (hhmin_pos.le.trans ((hhmin_le j).trans (hh_le_max j))) hhmin_pos.le
      exact (Real.le_sqrt (norm_nonneg _) hratio_nn).mpr hsq_le
    have hgC_eq : gC = S₀⁻¹ * U * S₀ := by
      dsimp only [U]
      calc gC = (S₀⁻¹ * S₀) * gC * (S₀⁻¹ * S₀) := by
            rw [hS₀_inv_mul, Matrix.one_mul, Matrix.mul_one]
        _ = S₀⁻¹ * (S₀ * gC * S₀⁻¹) * S₀ := by simp only [Matrix.mul_assoc]
    have hg_norm : |(g a b : ℝ)| ≤ B := by
      have hab : ‖gC a b‖ = |(g a b : ℝ)| := by
        simp [gC, Complex.norm_intCast]
      rw [← hab, hgC_eq]
      have hexp : (S₀⁻¹ * U * S₀) a b = ∑ k : Fin m, ∑ l : Fin m, S₀⁻¹ a k * U k l * S₀ l b := by
        simp only [Matrix.mul_apply, Finset.sum_mul]
        rw [Finset.sum_comm]
      rw [hexp]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
      rw [norm_mul, norm_mul]
      have h1 : ‖S₀⁻¹ a k‖ ≤ Finset.univ.sup' hne_univ fun a' ↦ ‖S₀⁻¹ a' k‖ :=
        Finset.le_sup' (fun a' ↦ ‖S₀⁻¹ a' k‖) (Finset.mem_univ a)
      have h2 : ‖U k l‖ ≤ M_U := hU_norm k l
      have h3 : ‖S₀ l b‖ ≤ Finset.univ.sup' hne_univ fun b' ↦ ‖S₀ l b'‖ :=
        Finset.le_sup' (fun b' ↦ ‖S₀ l b'‖) (Finset.mem_univ b)
      have hM_nn : 0 ≤ M_U := Real.sqrt_nonneg _
      have h1_nn : 0 ≤ Finset.univ.sup' hne_univ fun a' ↦ ‖S₀⁻¹ a' k‖ := (norm_nonneg _).trans h1
      exact mul_le_mul (mul_le_mul h1 h2 (norm_nonneg _) h1_nn) h3 (norm_nonneg _)
        (mul_nonneg h1_nn hM_nn)
    have hBN : B ≤ (N : ℝ) := by
      dsimp only [N]; push_cast; linarith [Int.le_ceil B]
    have habN : |(g a b : ℝ)| ≤ (N : ℝ) := hg_norm.trans hBN
    rw [abs_le] at habN
    have hlo : -N ≤ g a b := by exact_mod_cast habN.1
    have hhi : g a b ≤ N := by exact_mod_cast habN.2
    exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨hlo, hhi⟩)
  have hfin : (Set.pi Set.univ fun _ : Fin m ↦ Set.pi Set.univ fun _ : Fin m ↦
      ((Finset.Icc (-N) N : Finset ℤ) : Set ℤ)).Finite :=
    Set.Finite.pi fun _ ↦ Set.Finite.pi fun _ ↦ (Finset.Icc (-N) N).finite_toSet
  exact hfin.subset hsub

/-- **Beukers–Heckman finiteness theorem (rank-one difference form)**: for any interlacing data `D`,
if `A, B ∈ GL(m, ℂ)` have characteristic polynomials `D.polyB` and `D.polyA` (cast to `ℂ[X]`) and
`B - A` has rank `≤ 1` (`B - A = vecMulVec u v`), then the subgroup generated by `A` and `B` is
finite. -/
theorem finite_closure_of_charpoly_rank_one (D : InterlacingPair)
    (A B : Matrix.GeneralLinearGroup (Fin D.m) ℂ) (u v : Fin D.m → ℂ)
    (hA : (A : Matrix (Fin D.m) (Fin D.m) ℂ).charpoly = D.polyB.map (Int.castRingHom ℂ))
    (hB : (B : Matrix (Fin D.m) (Fin D.m) ℂ).charpoly = D.polyA.map (Int.castRingHom ℂ))
    (hBA : (B : Matrix (Fin D.m) (Fin D.m) ℂ) - (A : Matrix (Fin D.m) (Fin D.m) ℂ) =
      Matrix.vecMulVec u v) :
    (Subgroup.closure ({A, B} : Set (Matrix.GeneralLinearGroup (Fin D.m) ℂ)) :
      Set (Matrix.GeneralLinearGroup (Fin D.m) ℂ)).Finite := by
  let Q : ℂ[X] := D.polyB.map (Int.castRingHom ℂ)
  let P : ℂ[X] := D.polyA.map (Int.castRingHom ℂ)
  have hcop : IsCoprime Q P := (coprime_polyA_polyB D).symm
  -- 1. Build the integer companion matrices `gB, gA ∈ GL(m, ℤ)`.
  let CZ_B : Matrix (Fin D.m) (Fin D.m) ℤ := companionMatrix D.polyB D.m
  let CZ_A : Matrix (Fin D.m) (Fin D.m) ℤ := companionMatrix D.polyA D.m
  have hdet_B : IsUnit CZ_B.det := by
    rw [det_companionMatrix_eq D.polyB D.hm D.polyB_monic D.polyB_natDegree]
    have h1 : |(-1 : ℤ) ^ D.m * D.polyB.eval 0| = 1 := by
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, D.polyB_eval_zero_abs]
    exact Int.isUnit_iff_abs_eq.mpr h1
  have hdet_A : IsUnit CZ_A.det := by
    rw [det_companionMatrix_eq D.polyA D.hm D.polyA_monic D.polyA_natDegree]
    have h1 : |(-1 : ℤ) ^ D.m * D.polyA.eval 0| = 1 := by
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, D.polyA_eval_zero_abs]
    exact Int.isUnit_iff_abs_eq.mpr h1
  let gB : Matrix.GeneralLinearGroup (Fin D.m) ℤ :=
    ((Matrix.isUnit_iff_isUnit_det CZ_B).mpr hdet_B).unit
  let gA : Matrix.GeneralLinearGroup (Fin D.m) ℤ :=
    ((Matrix.isUnit_iff_isUnit_det CZ_A).mpr hdet_A).unit
  have hgB_val : (gB : Matrix (Fin D.m) (Fin D.m) ℤ) = CZ_B := rfl
  have hgA_val : (gA : Matrix (Fin D.m) (Fin D.m) ℤ) = CZ_A := rfl
  -- 2. Conjugate the positive definite Hermitian model to the companion matrices.
  obtain ⟨h, M₀', Minf', u', v', hh_pos, hM₀'_ch, hMinf'_ch, hdiff', hM₀'_u, hMinf'_u⟩ :=
    exists_hermitian_model D
  have hcop' : IsCoprime M₀'.charpoly Minf'.charpoly := by rw [hM₀'_ch, hMinf'_ch]; exact hcop
  obtain ⟨S₀, hS₀_det, hM₀'_S₀, hMinf'_S₀⟩ :=
    levelt_simultaneous_conjugacy D.hm M₀' Minf' u' v' hdiff' hcop'
  let H : Matrix (Fin D.m) (Fin D.m) ℂ := Matrix.diagonal fun j ↦ (h j : ℂ)
  let H' : Matrix (Fin D.m) (Fin D.m) ℂ := S₀ᴴ * H * S₀
  have hmap_B : CZ_B.map (Int.castRingHom ℂ) = companionMatrix Q D.m :=
    companionMatrix_map (Int.castRingHom ℂ) D.polyB D.m
  have hmap_A : CZ_A.map (Int.castRingHom ℂ) = companionMatrix P D.m :=
    companionMatrix_map (Int.castRingHom ℂ) D.polyA D.m
  have hCB_pres : (CZ_B.map (Int.castRingHom ℂ))ᴴ * H' * (CZ_B.map (Int.castRingHom ℂ)) = H' := by
    rw [hmap_B]
    dsimp only [Q]
    rw [← hM₀'_ch]
    dsimp only [H']
    have hconj : (companionMatrix M₀'.charpoly D.m)ᴴ * S₀ᴴ = S₀ᴴ * M₀'ᴴ := by
      rw [← Matrix.conjTranspose_mul, ← hM₀'_S₀, Matrix.conjTranspose_mul]
    calc (companionMatrix M₀'.charpoly D.m)ᴴ * (S₀ᴴ * H * S₀) * companionMatrix M₀'.charpoly D.m
        = ((companionMatrix M₀'.charpoly D.m)ᴴ * S₀ᴴ) * H *
            (S₀ * companionMatrix M₀'.charpoly D.m) := by simp only [Matrix.mul_assoc]
      _ = (S₀ᴴ * M₀'ᴴ) * H * (M₀' * S₀) := by rw [hconj, ← hM₀'_S₀]
      _ = S₀ᴴ * (M₀'ᴴ * H * M₀') * S₀ := by simp only [Matrix.mul_assoc]
      _ = S₀ᴴ * H * S₀ := by rw [hM₀'_u]
  have hCA_pres : (CZ_A.map (Int.castRingHom ℂ))ᴴ * H' * (CZ_A.map (Int.castRingHom ℂ)) = H' := by
    rw [hmap_A]
    dsimp only [P]
    rw [← hMinf'_ch]
    dsimp only [H']
    have hconj : (companionMatrix Minf'.charpoly D.m)ᴴ * S₀ᴴ = S₀ᴴ * Minf'ᴴ := by
      rw [← Matrix.conjTranspose_mul, ← hMinf'_S₀, Matrix.conjTranspose_mul]
    calc (companionMatrix Minf'.charpoly D.m)ᴴ * (S₀ᴴ * H * S₀) *
            companionMatrix Minf'.charpoly D.m
        = ((companionMatrix Minf'.charpoly D.m)ᴴ * S₀ᴴ) * H *
            (S₀ * companionMatrix Minf'.charpoly D.m) := by simp only [Matrix.mul_assoc]
      _ = (S₀ᴴ * Minf'ᴴ) * H * (Minf' * S₀) := by rw [hconj, ← hMinf'_S₀]
      _ = S₀ᴴ * (Minf'ᴴ * H * Minf') * S₀ := by simp only [Matrix.mul_assoc]
      _ = S₀ᴴ * H * S₀ := by rw [hMinf'_u]
  -- 3. Every element of `closure {gB, gA}` in `GL(m, ℤ)` preserves `H'`, hence is finite.
  have hpres_closure :
      ∀ g ∈ Subgroup.closure ({gB, gA} : Set (Matrix.GeneralLinearGroup (Fin D.m) ℤ)),
      ((g : Matrix (Fin D.m) (Fin D.m) ℤ).map (Int.castRingHom ℂ))ᴴ * H' *
        ((g : Matrix (Fin D.m) (Fin D.m) ℤ).map (Int.castRingHom ℂ)) = H' := by
    intro g hg
    refine Subgroup.closure_induction
      (p := fun (g : Matrix.GeneralLinearGroup (Fin D.m) ℤ) _ ↦
        ((g : Matrix (Fin D.m) (Fin D.m) ℤ).map (Int.castRingHom ℂ))ᴴ * H' *
          ((g : Matrix (Fin D.m) (Fin D.m) ℤ).map (Int.castRingHom ℂ)) = H') ?_ ?_ ?_ ?_ hg
    · intro x hx
      rcases Set.mem_insert_iff.mp hx with rfl | hx
      · exact hCB_pres
      · rw [Set.mem_singleton_iff.mp hx]; exact hCA_pres
    · simp [Matrix.map_one]
    · intro x y _ _ hx hy
      have hmul : (((x * y : Matrix.GeneralLinearGroup (Fin D.m) ℤ) :
          Matrix (Fin D.m) (Fin D.m) ℤ).map (Int.castRingHom ℂ)) =
          ((x : Matrix (Fin D.m) (Fin D.m) ℤ).map (Int.castRingHom ℂ)) *
          ((y : Matrix (Fin D.m) (Fin D.m) ℤ).map (Int.castRingHom ℂ)) := by
        rw [Units.val_mul, Matrix.map_mul]
      rw [hmul, Matrix.conjTranspose_mul]
      calc (((y : Matrix (Fin D.m) (Fin D.m) ℤ).map (Int.castRingHom ℂ))ᴴ *
              ((x : Matrix (Fin D.m) (Fin D.m) ℤ).map (Int.castRingHom ℂ))ᴴ) * H' *
              (((x : Matrix (Fin D.m) (Fin D.m) ℤ).map (Int.castRingHom ℂ)) *
                ((y : Matrix (Fin D.m) (Fin D.m) ℤ).map (Int.castRingHom ℂ)))
          = ((y : Matrix (Fin D.m) (Fin D.m) ℤ).map (Int.castRingHom ℂ))ᴴ *
              (((x : Matrix (Fin D.m) (Fin D.m) ℤ).map (Int.castRingHom ℂ))ᴴ * H' *
                ((x : Matrix (Fin D.m) (Fin D.m) ℤ).map (Int.castRingHom ℂ))) *
              ((y : Matrix (Fin D.m) (Fin D.m) ℤ).map (Int.castRingHom ℂ)) := by
                simp only [Matrix.mul_assoc]
        _ = H' := by rw [hx, hy]
    · intro x _ hx
      let xC := (x : Matrix (Fin D.m) (Fin D.m) ℤ).map (Int.castRingHom ℂ)
      let xiC := ((x⁻¹ : Matrix.GeneralLinearGroup (Fin D.m) ℤ) :
        Matrix (Fin D.m) (Fin D.m) ℤ).map (Int.castRingHom ℂ)
      have hxxi : xC * xiC = 1 := by
        dsimp only [xC, xiC]
        rw [← Matrix.map_mul, Units.mul_inv x, Matrix.map_one _ (map_zero _) (map_one _)]
      have hconj : xiCᴴ * xCᴴ = 1 := by
        rw [← Matrix.conjTranspose_mul, hxxi, Matrix.conjTranspose_one]
      change xiCᴴ * H' * xiC = H'
      calc xiCᴴ * H' * xiC = xiCᴴ * (xCᴴ * H' * xC) * xiC := by rw [hx]
        _ = (xiCᴴ * xCᴴ) * H' * (xC * xiC) := by simp only [Matrix.mul_assoc]
        _ = H' := by rw [hconj, hxxi, Matrix.one_mul, Matrix.mul_one]
  have hfin_int : (Subgroup.closure ({gB, gA} : Set (Matrix.GeneralLinearGroup (Fin D.m) ℤ)) :
      Set (Matrix.GeneralLinearGroup (Fin D.m) ℤ)).Finite :=
    Set.Finite.of_finite_image
      ((finite_int_preserving_hermitian D.hm h hh_pos S₀ hS₀_det).subset
        fun M ⟨g, hg, h⟩ ↦ h ▸ hpres_closure g hg)
      Units.val_injective.injOn
  -- 4. Simultaneously conjugate `(A, B)` to `(gB, gA)` in `GL(m, ℂ)`.
  have hcopAB : IsCoprime (A : Matrix (Fin D.m) (Fin D.m) ℂ).charpoly
      (B : Matrix (Fin D.m) (Fin D.m) ℂ).charpoly := by rw [hA, hB]; exact hcop
  obtain ⟨S, hS_det, hAS, hBS⟩ := levelt_simultaneous_conjugacy D.hm
    (A : Matrix (Fin D.m) (Fin D.m) ℂ) (B : Matrix (Fin D.m) (Fin D.m) ℂ) u v hBA hcopAB
  let gS : Matrix.GeneralLinearGroup (Fin D.m) ℂ :=
    ((Matrix.isUnit_iff_isUnit_det S).mpr (isUnit_iff_ne_zero.mpr hS_det)).unit
  have hS_inv : S * ((gS⁻¹ : Matrix.GeneralLinearGroup (Fin D.m) ℂ) :
      Matrix (Fin D.m) (Fin D.m) ℂ) = 1 := Units.mul_inv gS
  let φ : Matrix.GeneralLinearGroup (Fin D.m) ℤ →* Matrix.GeneralLinearGroup (Fin D.m) ℂ :=
    (MulAut.conj gS).toMonoidHom.comp
      (Units.map (RingHom.mapMatrix (Int.castRingHom ℂ)).toMonoidHom)
  have hφB : φ gB = A := by
    apply Units.ext
    have h1 : S * (CZ_B.map (Int.castRingHom ℂ)) *
        ((gS⁻¹ : Matrix.GeneralLinearGroup (Fin D.m) ℂ) : Matrix (Fin D.m) (Fin D.m) ℂ) = A := by
      rw [hmap_B]; dsimp only [Q]; rw [← hA, ← hAS, Matrix.mul_assoc, hS_inv, Matrix.mul_one]
    simpa [φ, MulAut.conj_apply, hgB_val, gS] using h1
  have hφA : φ gA = B := by
    apply Units.ext
    have h1 : S * (CZ_A.map (Int.castRingHom ℂ)) *
        ((gS⁻¹ : Matrix.GeneralLinearGroup (Fin D.m) ℂ) : Matrix (Fin D.m) (Fin D.m) ℂ) = B := by
      rw [hmap_A]; dsimp only [P]; rw [← hB, ← hBS, Matrix.mul_assoc, hS_inv, Matrix.mul_one]
    simpa [φ, MulAut.conj_apply, hgA_val, gS] using h1
  have hle : Subgroup.closure ({A, B} : Set (Matrix.GeneralLinearGroup (Fin D.m) ℂ)) ≤
      (Subgroup.closure ({gB, gA} : Set (Matrix.GeneralLinearGroup (Fin D.m) ℤ))).map φ := by
    rw [Subgroup.closure_le]
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | hx
    · exact ⟨gB, Subgroup.subset_closure (Set.mem_insert _ _), hφB⟩
    · rw [Set.mem_singleton_iff.mp hx]
      exact ⟨gA, Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _)), hφA⟩
  exact (hfin_int.image φ).subset hle

/-- **Beukers–Heckman monodromy finiteness theorem**: for any interlacing data `D`, if
`M₀, M₁ ∈ GL(m, ℂ)` satisfy `charpoly M₀ = D.polyB`, `charpoly (M₁⁻¹ * M₀) = D.polyA`, and
`M₁⁻¹ - 1` has rank `≤ 1` (`M₁⁻¹ - 1 = vecMulVec u v`), then the monodromy group
`⟨M₀, M₁⟩ ⊆ GL(m, ℂ)` is finite. -/
theorem finite_monodromy_closure (D : InterlacingPair)
    (M₀ M₁ : Matrix.GeneralLinearGroup (Fin D.m) ℂ) (u v : Fin D.m → ℂ)
    (hM₀ : (M₀ : Matrix (Fin D.m) (Fin D.m) ℂ).charpoly = D.polyB.map (Int.castRingHom ℂ))
    (hMinf : ((M₁⁻¹ * M₀ : Matrix.GeneralLinearGroup (Fin D.m) ℂ) :
        Matrix (Fin D.m) (Fin D.m) ℂ).charpoly = D.polyA.map (Int.castRingHom ℂ))
    (hM₁ : ((M₁⁻¹ : Matrix.GeneralLinearGroup (Fin D.m) ℂ) : Matrix (Fin D.m) (Fin D.m) ℂ) - 1 =
      Matrix.vecMulVec u v) :
    (Subgroup.closure ({M₀, M₁} : Set (Matrix.GeneralLinearGroup (Fin D.m) ℂ)) :
      Set (Matrix.GeneralLinearGroup (Fin D.m) ℂ)).Finite := by
  let A := M₀
  let B := M₁⁻¹ * M₀
  have hBA : (B : Matrix (Fin D.m) (Fin D.m) ℂ) - (A : Matrix (Fin D.m) (Fin D.m) ℂ) =
      Matrix.vecMulVec u ((M₀ : Matrix (Fin D.m) (Fin D.m) ℂ)ᵀ *ᵥ v) := by
    have hmul : (B : Matrix (Fin D.m) (Fin D.m) ℂ) - (A : Matrix (Fin D.m) (Fin D.m) ℂ) =
        (((M₁⁻¹ : Matrix.GeneralLinearGroup (Fin D.m) ℂ) : Matrix (Fin D.m) (Fin D.m) ℂ) - 1) *
          (M₀ : Matrix (Fin D.m) (Fin D.m) ℂ) := by
      simp [A, B, Matrix.sub_mul]
    rw [hmul, hM₁]
    ext i j
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct,
      Matrix.transpose_apply]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hfinAB := finite_closure_of_charpoly_rank_one D A B u
    ((M₀ : Matrix (Fin D.m) (Fin D.m) ℂ)ᵀ *ᵥ v) hM₀ hMinf hBA
  have hsub : Subgroup.closure ({M₀, M₁} : Set (Matrix.GeneralLinearGroup (Fin D.m) ℂ)) ≤
      Subgroup.closure ({A, B} : Set (Matrix.GeneralLinearGroup (Fin D.m) ℂ)) := by
    rw [Subgroup.closure_le]
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | hx
    · exact Subgroup.subset_closure (Set.mem_insert _ _)
    · rw [Set.mem_singleton_iff.mp hx]
      have hM₁_eq : M₁ = A * B⁻¹ := by simp [A, B]
      rw [hM₁_eq]
      exact Subgroup.mul_mem _ (Subgroup.subset_closure (Set.mem_insert _ _))
        (Subgroup.inv_mem _ (Subgroup.subset_closure
          (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
  exact hfinAB.subset hsub

end Finiteness

end PaperLib.Hypergeometric
