/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.CongruenceRelation.MonodromyWeightFiltration
public import PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.CongruenceRelation.SeedEulerFactors

/-!
# Canonical Steinberg Jordan Blocks and Regular-Nilpotent Rigidity

Simultaneous canonical normal form, invariant-subspace classification (`W = ker (N^k)`), exact
characteristic and Euler polynomials, and monodromy-weight purity criterion for general-rank
regular-nilpotent Steinberg pairs `(Φ, N)` satisfying `N^a = 0`, `N^(a-1) ≠ 0`, and
`Φ * N = q⁻¹ • (N * Φ)`, proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.SteinbergBlockRigidity.steinbergMonodromyMat`: canonical rank-`a` Steinberg nilpotent
  Jordan shift matrix (`e_{j+1} ↦ e_j`, `e_0 ↦ 0`).
* `PaperLib.SteinbergBlockRigidity.steinbergFrobMat`: canonical rank-`a` geometric-progression
  Frobenius matrix `diag(c, c q, ..., c q^(a-1))`.

## Main results

* `steinbergMonodromyMat_pow_eq_zero`, `steinbergMonodromyMat_pow_pred_ne_zero`, and
  `steinberg_intertwine`: basic nilpotency and Frobenius-monodromy intertwining of canonical blocks.
* `exists_steinberg_normal_form`: over any characteristic-zero field `K` (`1 ≤ a`, `2 ≤ q`), every
  regular-nilpotent pair `(Φ, N)` is simultaneously conjugate to
  `(steinbergFrobMat K q c a, steinbergMonodromyMat K a)` for a unit `c : Kˣ`.
* `steinberg_invariant_submodules_eq_ker_pow`: every `(Φ, N)`-invariant subspace equals
  `ker (N^k)` for a unique `k ≤ a`, forcing every nonzero invariant subspace to contain the unique
  invariant line `ker N` and rendering `(Φ, N)` indecomposable.
* `regular_monodromy_steinberg_structure`: exact geometric-progression characteristic and Euler
  polynomials, `dim ker N = 1`, and exact monodromy-weight purity equivalence
  `IsMonodromyWeightPure q w_wt ι Φ N ↔ ‖ι c‖ = q ^ ((w_wt - (a - 1)) / 2)`.

## References

* P. Deligne, *La conjecture de Weil : II*, Publ. Math. IHÉS **52** (1980), 137--252, §1.6.
* M. Harris and R. Taylor, *Simple Shimura Varieties*, Princeton, 2001, doi:10.1515/9781400837205.
* R. Taylor and T. Yoshida, *J. Amer. Math. Soc.* **20** (2007), 467--493.
* S. W. Shin, *Ann. of Math.* **173** (2011), 1645--1741, doi:10.4007/annals.2011.173.3.9.
* A. Caraiani, *Duke Math. J.* **161** (2012), 2311--2413, doi:10.1215/00127094-1723706.
-/

open scoped Matrix BigOperators

public section

noncomputable section

namespace PaperLib.SteinbergBlockRigidity

open Submodule Finset
open scoped Matrix _root_.Polynomial
open PaperLib.MonodromyWeightFiltration PaperLib.SeedCompatibleSystem PaperLib.SeedEulerFactors

/-! ### Section 1: Canonical Steinberg Jordan Blocks & Regular-Nilpotent Rigidity -/

section CanonicalSteinbergMatrices

/-- Canonical rank-`a` Steinberg nilpotent Jordan shift matrix (`e_{j+1} ↦ e_j`, `e_0 ↦ 0`). -/
@[expose]
def steinbergMonodromyMat (K : Type*) [Semiring K] (a : ℕ) : Matrix (Fin a) (Fin a) K :=
  Matrix.of fun i j ↦ if i.val + 1 = j.val then 1 else 0

/-- Canonical rank-`a` Steinberg Frobenius matrix `diag(c, c q, ..., c q^(a-1))`. -/
@[expose]
def steinbergFrobMat (K : Type*) [CommRing K] (q : ℕ) (c : K) (a : ℕ) : Matrix (Fin a) (Fin a) K :=
  Matrix.diagonal fun j : Fin a ↦ c * (q : K) ^ j.val

/-- Characteristic polynomial of `steinbergFrobMat K q c a`. -/
@[simp]
lemma steinbergFrobMat_charpoly (K : Type*) [CommRing K] (q : ℕ) (c : K) (a : ℕ) :
    (steinbergFrobMat K q c a).charpoly =
      ∏ j : Fin a, (Polynomial.X - Polynomial.C (c * (q : K) ^ j.val)) := by
  rw [steinbergFrobMat, Matrix.charpoly_diagonal]

end CanonicalSteinbergMatrices

section SteinbergRigidity

variable {K : Type*} [Field K]

lemma steinbergMonodromyMat_pow_apply (a k : ℕ) (i j : Fin a) :
    (steinbergMonodromyMat K a ^ k) i j = if i.val + k = j.val then 1 else 0 := by
  induction k generalizing i j with
  | zero =>
    simp only [pow_zero, Matrix.one_apply, add_zero, Fin.ext_iff]
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    have hsum : ∑ r : Fin a, (steinbergMonodromyMat K a ^ k) i r *
        steinbergMonodromyMat K a r j =
        ∑ r : Fin a, if i.val + k = r.val ∧ r.val + 1 = j.val then (1 : K) else 0 := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [ih i r]
      simp only [steinbergMonodromyMat, Matrix.of_apply]
      by_cases h1 : i.val + k = r.val <;> by_cases h2 : r.val + 1 = j.val <;> simp [h1, h2]
    rw [hsum]
    by_cases h : i.val + (k + 1) = j.val
    · have hlt : i.val + k < a := by omega
      let r0 : Fin a := ⟨i.val + k, hlt⟩
      rw [Finset.sum_eq_single r0]
      · simp only [r0, true_and]; rw [add_assoc, h]
      · intro r _ hne
        have : ¬ (i.val + k = r.val ∧ r.val + 1 = j.val) := by
          rintro ⟨h1, _⟩; exact hne (Fin.ext h1.symm)
        simp [this]
      · intro hnot; exact absurd (Finset.mem_univ r0) hnot
    · rw [Finset.sum_eq_zero]
      · simp [h]
      · intro r _
        have : ¬ (i.val + k = r.val ∧ r.val + 1 = j.val) := by rintro ⟨h1, h2⟩; omega
        simp [this]

theorem steinbergMonodromyMat_pow_eq_zero (a : ℕ) : (steinbergMonodromyMat K a) ^ a = 0 := by
  ext i j
  rw [steinbergMonodromyMat_pow_apply, Matrix.zero_apply]
  have : ¬ (i.val + a = j.val) := by omega
  simp [this]

theorem steinbergMonodromyMat_pow_pred_ne_zero {a : ℕ} (ha : 1 ≤ a) :
    (steinbergMonodromyMat K a) ^ (a - 1) ≠ 0 := by
  intro h
  have h0 := congrFun (congrFun h ⟨0, ha⟩) ⟨a - 1, by omega⟩
  rw [steinbergMonodromyMat_pow_apply, Matrix.zero_apply] at h0
  simp only [zero_add, ↓reduceIte] at h0
  exact one_ne_zero h0

theorem steinberg_intertwine {q : ℕ} (hq : (q : K) ≠ 0) (c : K) (a : ℕ) :
    steinbergFrobMat K q c a * steinbergMonodromyMat K a =
      (q : K)⁻¹ • (steinbergMonodromyMat K a * steinbergFrobMat K q c a) := by
  ext i j
  simp only [steinbergFrobMat, steinbergMonodromyMat, Matrix.diagonal_mul, Matrix.mul_diagonal,
    Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  by_cases h : i.val + 1 = j.val
  · simp only [h, ↓reduceIte, mul_one, one_mul]
    rw [← h, pow_succ]
    field_simp [hq]
  · simp only [h, ↓reduceIte, mul_zero, zero_mul]

private lemma toLin'_pow {a : ℕ} (M : Matrix (Fin a) (Fin a) K) (k : ℕ) :
    Matrix.toLin' M ^ k = Matrix.toLin' (M ^ k) := by
  induction k with
  | zero => simp [Matrix.toLin'_one]; rfl
  | succ k ih =>
    rw [pow_succ, pow_succ, ih]
    exact (Matrix.toLin'_mul (M ^ k) M).symm

private lemma gl_of_linearIndependent {a : ℕ} (eVec : Fin a → (Fin a → K))
    (hli : LinearIndependent K eVec) :
    ∃ U : GL (Fin a) K, (U : Matrix (Fin a) (Fin a) K) = Matrix.of fun i j ↦ eVec j i := by
  let P : Matrix (Fin a) (Fin a) K := Matrix.of fun i j ↦ eVec j i
  have hinj : Function.Injective (Matrix.toLin' P) := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro v hv
    rw [LinearMap.mem_ker, Matrix.toLin'_apply] at hv
    have hsum : ∑ j : Fin a, v j • eVec j = 0 := by
      ext i
      have hi := congrFun hv i
      simp only [Matrix.mulVec, dotProduct, P, Matrix.of_apply, Pi.zero_apply] at hi
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using hi
    have hv0 := Fintype.linearIndependent_iff.mp hli v hsum
    exact funext hv0
  have hbij : Function.Bijective (Matrix.toLin' P) :=
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  let e : (Fin a → K) ≃ₗ[K] (Fin a → K) := LinearEquiv.ofBijective (Matrix.toLin' P) hbij
  let Q : Matrix (Fin a) (Fin a) K := LinearMap.toMatrix' e.symm.toLinearMap
  have hPQ : P * Q = 1 := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_one]
    refine LinearMap.ext fun v ↦ ?_
    simp only [LinearMap.comp_apply, LinearMap.id_apply, Q, Matrix.toLin'_toMatrix']
    exact e.apply_symm_apply v
  have hQP : Q * P = 1 := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_one]
    refine LinearMap.ext fun v ↦ ?_
    simp only [LinearMap.comp_apply, LinearMap.id_apply, Q, Matrix.toLin'_toMatrix']
    exact e.symm_apply_apply v
  exact ⟨Units.mk P Q hPQ hQP, rfl⟩

/-- Step 1 helper: any regular nilpotent `N : Mat_a(K)` (`N^a = 0`, `N^(a-1) ≠ 0`) is conjugate to
`steinbergMonodromyMat K a`. -/
private lemma exists_conj_steinbergMonodromyMat {a : ℕ} (ha : 1 ≤ a) (N : Matrix (Fin a) (Fin a) K)
    (hNa : N ^ a = 0) (hNpred : N ^ (a - 1) ≠ 0) :
    ∃ U : GL (Fin a) K,
      ((U⁻¹ : GL (Fin a) K) : Matrix (Fin a) (Fin a) K) * N * (U : Matrix (Fin a) (Fin a) K) =
        steinbergMonodromyMat K a := by
  classical
  obtain ⟨v₀, hv₀⟩ : ∃ v₀ : Fin a → K, (N ^ (a - 1)) *ᵥ v₀ ≠ 0 := by
    by_contra hall; push Not at hall
    apply hNpred; ext i j
    simpa [Matrix.mulVec_single] using congrFun (hall (Pi.single j 1)) i
  let eVec : Fin a → (Fin a → K) := fun j ↦ (N ^ (a - 1 - j.val)) *ᵥ v₀
  have hli : LinearIndependent K eVec := by
    rw [Fintype.linearIndependent_iff]
    intro g hg; by_contra hne
    have hex : ∃ j : Fin a, g j ≠ 0 := by by_contra hall; push Not at hall; exact hne hall
    let S := Finset.univ.filter fun j : Fin a ↦ g j ≠ 0
    have hS : S.Nonempty := by
      rcases hex with ⟨j, hj⟩
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
    let jmax := S.max' hS
    have hjmax_ne : g jmax ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem S hS)).2
    have happly := congrArg ((N ^ jmax.val) *ᵥ ·) hg
    rw [Matrix.mulVec_zero, Matrix.mulVec_sum] at happly
    have hsingle : ∑ j : Fin a, (N ^ jmax.val) *ᵥ (g j • eVec j) =
        g jmax • ((N ^ (a - 1)) *ᵥ v₀) := by
      rw [Finset.sum_eq_single jmax]
      · rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← pow_add,
          Nat.add_sub_of_le (by omega : jmax.val ≤ a - 1)]
      · intro j _ hjne
        by_cases hgj : g j = 0
        · simp [hgj]
        · have hjlt : j.val < jmax.val :=
            lt_of_le_of_ne (Finset.le_max' S j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hgj⟩))
              (Fin.val_ne_of_ne hjne)
          rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← pow_add]
          have h0 : N ^ (jmax.val + (a - 1 - j.val)) = 0 := by
            rw [← Nat.add_sub_of_le (by omega : a ≤ jmax.val + (a - 1 - j.val)), pow_add, hNa,
              zero_mul]
          rw [h0, Matrix.zero_mulVec, smul_zero]
      · intro hnot; exact absurd (Finset.mem_univ jmax) hnot
    rw [hsingle] at happly
    exact absurd (smul_eq_zero.mp happly) (not_or.mpr ⟨hjmax_ne, hv₀⟩)
  have hNe : ∀ j : Fin a, N *ᵥ eVec j =
      if h : 0 < j.val then eVec ⟨j.val - 1, by omega⟩ else 0 := fun j ↦ by
    by_cases hj : 0 < j.val
    · simp only [hj, ↓reduceDIte, eVec, Matrix.mulVec_mulVec, ← pow_succ']
      congr 2; omega
    · simp only [hj, ↓reduceDIte, eVec, Matrix.mulVec_mulVec, ← pow_succ']
      have hj0 : j.val = 0 := by omega
      rw [hj0, Nat.sub_zero, Nat.sub_add_cancel ha, hNa, Matrix.zero_mulVec]
  obtain ⟨U, hU⟩ := gl_of_linearIndependent eVec hli
  have hU_mul : (U : Matrix (Fin a) (Fin a) K) * steinbergMonodromyMat K a =
      N * (U : Matrix (Fin a) (Fin a) K) := by
    ext i j
    have hL : ((U : Matrix (Fin a) (Fin a) K) * steinbergMonodromyMat K a) i j =
        if h : 0 < j.val then eVec ⟨j.val - 1, by omega⟩ i else 0 := by
      rw [Matrix.mul_apply]
      by_cases hj : 0 < j.val
      · simp only [hj, ↓reduceDIte]
        rw [Finset.sum_eq_single ⟨j.val - 1, by omega⟩]
        · simp [hU, steinbergMonodromyMat, Nat.sub_add_cancel hj]
        · intro r _ hne
          have hnr : ¬ (r.val + 1 = j.val) := fun h ↦ hne (Fin.ext (by dsimp; omega))
          simp [steinbergMonodromyMat, hnr]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      · simp only [hj, ↓reduceDIte]
        refine Finset.sum_eq_zero fun r _ ↦ ?_
        have hnr : ¬ (r.val + 1 = j.val) := by omega
        simp [steinbergMonodromyMat, hnr]
    have hR : (N * (U : Matrix (Fin a) (Fin a) K)) i j = (N *ᵥ eVec j) i := by
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, hU]
    rw [hL, hR, hNe j]
    split_ifs <;> rfl
  refine ⟨U, ?_⟩
  have hl : ((U⁻¹ : GL (Fin a) K) : Matrix (Fin a) (Fin a) K) *
      (U : Matrix (Fin a) (Fin a) K) = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  rw [Matrix.mul_assoc, ← hU_mul, ← Matrix.mul_assoc, hl, Matrix.one_mul]

/-- Step 2 helper: if `A : GL (Fin a) K` satisfies `q • (A * S) = S * A` (`1 ≤ a`, `2 ≤ q`,
`CharZero K`) for `S := steinbergMonodromyMat K a`, then there exist `c : Kˣ` and `U₂ : GL`
commuting with `S` that conjugates `A` to `steinbergFrobMat K q c a`. -/
private lemma exists_steinberg_diag_comm_shift [CharZero K] {a q : ℕ} (ha : 1 ≤ a) (hq : 2 ≤ q)
    (A_gl : GL (Fin a) K)
    (hAS : (q : K) • ((A_gl : Matrix (Fin a) (Fin a) K) * steinbergMonodromyMat K a) =
      steinbergMonodromyMat K a * (A_gl : Matrix (Fin a) (Fin a) K)) :
    ∃ (c : Kˣ) (U₂ : GL (Fin a) K),
      ((U₂⁻¹ : GL (Fin a) K) : Matrix (Fin a) (Fin a) K) * (A_gl : Matrix (Fin a) (Fin a) K) *
          (U₂ : Matrix (Fin a) (Fin a) K) = steinbergFrobMat K q (c : K) a ∧
      ((U₂⁻¹ : GL (Fin a) K) : Matrix (Fin a) (Fin a) K) * steinbergMonodromyMat K a *
          (U₂ : Matrix (Fin a) (Fin a) K) = steinbergMonodromyMat K a := by
  classical
  have hqK : (q : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let A : Matrix (Fin a) (Fin a) K := (A_gl : Matrix (Fin a) (Fin a) K)
  have hAS_entry : ∀ i j : Fin a,
      (if h : 0 < j.val then (q : K) * A i ⟨j.val - 1, by omega⟩ else 0) =
        if h' : i.val + 1 < a then A ⟨i.val + 1, h'⟩ j else 0 := fun i j ↦ by
    have hij := congrFun (congrFun hAS i) j
    have hL : ((q : K) • (A * steinbergMonodromyMat K a)) i j =
        if h : 0 < j.val then (q : K) * A i ⟨j.val - 1, by omega⟩ else 0 := by
      rw [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
      by_cases hj : 0 < j.val
      · simp only [hj, ↓reduceDIte]
        rw [Finset.sum_eq_single ⟨j.val - 1, by omega⟩]
        · simp [steinbergMonodromyMat, Nat.sub_add_cancel hj]
        · intro r _ hne
          have hnr : ¬ (r.val + 1 = j.val) := fun h ↦ hne (Fin.ext (by dsimp; omega))
          simp [steinbergMonodromyMat, hnr]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      · simp only [hj, ↓reduceDIte]
        rw [Finset.sum_eq_zero, mul_zero]
        intro r _; simp [steinbergMonodromyMat, show ¬ (r.val + 1 = j.val) by omega]
    have hR : (steinbergMonodromyMat K a * A) i j =
        if h' : i.val + 1 < a then A ⟨i.val + 1, h'⟩ j else 0 := by
      rw [Matrix.mul_apply]
      by_cases hi : i.val + 1 < a
      · simp only [hi, ↓reduceDIte]
        rw [Finset.sum_eq_single ⟨i.val + 1, hi⟩]
        · simp [steinbergMonodromyMat]
        · intro r _ hne
          have hnr : ¬ (i.val + 1 = r.val) := fun h ↦ hne (Fin.ext (by dsimp; omega))
          simp [steinbergMonodromyMat, hnr]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      · simp only [hi, ↓reduceDIte]
        refine Finset.sum_eq_zero fun r _ ↦ ?_
        simp [steinbergMonodromyMat, show ¬ (i.val + 1 = r.val) by omega]
    rwa [hL, hR] at hij
  have hA_upper : ∀ (j i : Fin a), j.val < i.val → A i j = 0 := by
    intro j; rcases j with ⟨jv, hjv⟩
    induction jv with
    | zero =>
      intro i hi
      have h1 := hAS_entry ⟨i.val - 1, by omega⟩ ⟨0, ha⟩
      simp only [lt_irrefl, ↓reduceDIte, Nat.sub_add_cancel (by omega : 1 ≤ i.val), i.isLt] at h1
      exact h1.symm
    | succ m ih =>
      intro i hi
      dsimp only at hi
      have h1 := hAS_entry ⟨i.val - 1, by omega⟩ ⟨m + 1, hjv⟩
      simp only [Nat.succ_pos, ↓reduceDIte, Nat.add_sub_cancel,
        Nat.sub_add_cancel (by omega : 1 ≤ i.val), i.isLt] at h1
      rw [← h1, ih (by omega) ⟨i.val - 1, by omega⟩ (by dsimp; omega), mul_zero]
  have hA_diag : ∀ j : Fin a, A j j = A ⟨0, ha⟩ ⟨0, ha⟩ * (q : K) ^ j.val := by
    intro j; rcases j with ⟨jv, hjv⟩
    induction jv with
    | zero => simp
    | succ m ih =>
      have h1 := hAS_entry ⟨m, by omega⟩ ⟨m + 1, hjv⟩
      simp only [Nat.succ_pos, ↓reduceDIte, Nat.add_sub_cancel, hjv] at h1
      rw [← h1, ih (by omega), pow_succ]; ring
  have hc_ne : A ⟨0, ha⟩ ⟨0, ha⟩ ≠ 0 := by
    intro h0
    have hdet0 : A.det = 0 := by
      rw [Matrix.det_of_isUpperTriangular (fun i j hij ↦ hA_upper j i hij)]
      exact Finset.prod_eq_zero (Finset.mem_univ ⟨0, ha⟩) (by simpa using h0)
    exact ((Matrix.isUnit_iff_isUnit_det A).mp A_gl.isUnit).ne_zero hdet0
  let c : Kˣ := Units.mk0 (A ⟨0, ha⟩ ⟨0, ha⟩) hc_ne
  have hA_cp : A.charpoly =
      ∏ j : Fin a, (Polynomial.X - Polynomial.C ((c : K) * (q : K) ^ j.val)) := by
    rw [Matrix.charpoly_of_isUpperTriangular A (fun i j hij ↦ hA_upper j i hij)]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [hA_diag j]; rfl
  have htop_root : A.charpoly.IsRoot ((c : K) * (q : K) ^ (a - 1)) := by
    rw [hA_cp, Polynomial.IsRoot.def, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ ⟨a - 1, by omega⟩) (by simp)
  obtain ⟨w, hw0, hAw⟩ : ∃ w : Fin a → K, w ≠ 0 ∧ A *ᵥ w = ((c : K) * (q : K) ^ (a - 1)) • w := by
    rw [← Matrix.charpoly_toLin', ← Module.End.hasEigenvalue_iff_isRoot_charpoly,
      Module.End.HasEigenvalue, Module.End.HasUnifEigenvalue, Module.End.genEigenspace_one,
      Submodule.ne_bot_iff] at htop_root
    rcases htop_root with ⟨w, hw, hw0⟩
    rw [LinearMap.mem_ker, LinearMap.sub_apply, Matrix.toLin'_apply, LinearMap.smul_apply,
      one_apply_eq_self, sub_eq_zero] at hw
    exact ⟨w, hw0, hw⟩
  have hw_top : w ⟨a - 1, by omega⟩ ≠ 0 := by
    intro h0
    have hex : ∃ j : Fin a, w j ≠ 0 := by
      by_contra hall; push Not at hall; exact hw0 (funext hall)
    let T := Finset.univ.filter fun j : Fin a ↦ w j ≠ 0
    have hT : T.Nonempty := by
      rcases hex with ⟨j, hj⟩
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
    let j0 := T.max' hT
    have hj0_ne : w j0 ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem T hT)).2
    have hj0_lt : j0.val < a - 1 := by
      have : j0 ≠ ⟨a - 1, by omega⟩ := fun heq ↦ hj0_ne (heq ▸ h0)
      have hne_val := Fin.val_ne_of_ne this
      dsimp at hne_val; omega
    have hrow := congrFun hAw j0
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hrow
    have hsum : ∑ k : Fin a, A j0 k * w k = A j0 j0 * w j0 := by
      rw [Finset.sum_eq_single j0]
      · intro k _ hkne
        by_cases hlt : k.val < j0.val
        · rw [hA_upper k j0 hlt, zero_mul]
        · have hgt : j0.val < k.val :=
            lt_of_le_of_ne (le_of_not_gt hlt) (Fin.val_ne_of_ne hkne.symm)
          have hwk0 : w k = 0 := by
            by_contra hwk
            have hle := Finset.le_max' T k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hwk⟩)
            exact not_le_of_gt hgt hle
          rw [hwk0, mul_zero]
      · intro hnot; exact absurd (Finset.mem_univ j0) hnot
    rw [hsum, hA_diag j0] at hrow
    have hpow_eq : (q : K) ^ j0.val = (q : K) ^ (a - 1) :=
      mul_left_cancel₀ c.ne_zero (mul_right_cancel₀ hj0_ne hrow)
    have hnat : q ^ j0.val = q ^ (a - 1) := by exact_mod_cast hpow_eq
    have hlt_pow : q ^ j0.val < q ^ (a - 1) := Nat.pow_lt_pow_right hq hj0_lt
    omega
  let uVec : Fin a → (Fin a → K) := fun j ↦ (steinbergMonodromyMat K a ^ (a - 1 - j.val)) *ᵥ w
  have hu_apply : ∀ j i : Fin a, uVec j i =
      if h : i.val + (a - 1 - j.val) < a then w ⟨i.val + (a - 1 - j.val), h⟩ else 0 := by
    intro j i
    simp only [uVec, Matrix.mulVec, dotProduct]
    by_cases h : i.val + (a - 1 - j.val) < a
    · simp only [h, ↓reduceDIte]
      rw [Finset.sum_eq_single ⟨i.val + (a - 1 - j.val), h⟩]
      · rw [steinbergMonodromyMat_pow_apply]; simp
      · intro r _ hne
        rw [steinbergMonodromyMat_pow_apply]
        have hnr : ¬ (i.val + (a - 1 - j.val) = r.val) := fun heq ↦
          hne (Fin.ext (by dsimp; omega))
        simp [hnr]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    · simp only [h, ↓reduceDIte]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      rw [steinbergMonodromyMat_pow_apply]
      simp [show ¬ (i.val + (a - 1 - j.val) = r.val) by omega]
  have hli_u : LinearIndependent K uVec := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hzero : ∀ k : ℕ, ∀ j : Fin a, j.val = a - 1 - k → g j = 0 := fun k ↦ by
      induction k using Nat.strong_induction_on with
      | ind k ih =>
        intro j hj
        have hrow := congrFun hg j
        rw [Finset.sum_apply, Pi.zero_apply] at hrow
        have hsing : ∑ r : Fin a, (g r • uVec r) j = g j * w ⟨a - 1, by omega⟩ := by
          rw [Finset.sum_eq_single j]
          · simp only [Pi.smul_apply, smul_eq_mul, hu_apply]
            have hlt : j.val + (a - 1 - j.val) < a := by omega
            simp only [hlt, ↓reduceDIte]
            congr 2; exact Fin.ext (by dsimp; omega)
          · intro r _ hrne
            simp only [Pi.smul_apply, smul_eq_mul]
            by_cases hlt : r.val < j.val
            · rw [hu_apply]
              have hge : ¬ (j.val + (a - 1 - r.val) < a) := by omega
              simp [hge]
            · have hgt : j.val < r.val :=
                lt_of_le_of_ne (le_of_not_gt hlt) (Fin.val_ne_of_ne hrne.symm)
              have hgr0 : g r = 0 := ih (a - 1 - r.val) (by omega) r (by omega)
              rw [hgr0, zero_mul]
          · intro hnot; exact absurd (Finset.mem_univ j) hnot
        rw [hsing] at hrow
        exact (mul_eq_zero.mp hrow).resolve_right hw_top
    intro j; exact hzero (a - 1 - j.val) j (by omega)
  obtain ⟨U₂, hU₂⟩ := gl_of_linearIndependent uVec hli_u
  have hSu : ∀ j : Fin a, steinbergMonodromyMat K a *ᵥ uVec j =
      if h : 0 < j.val then uVec ⟨j.val - 1, by omega⟩ else 0 := fun j ↦ by
    by_cases hj : 0 < j.val
    · simp only [hj, ↓reduceDIte, uVec, Matrix.mulVec_mulVec, ← pow_succ']
      congr 2; omega
    · simp only [hj, ↓reduceDIte, uVec, Matrix.mulVec_mulVec, ← pow_succ']
      have hj0 : j.val = 0 := by omega
      rw [hj0, Nat.sub_zero, Nat.sub_add_cancel ha, steinbergMonodromyMat_pow_eq_zero,
        Matrix.zero_mulVec]
  have hA_Spow : ∀ m : ℕ, A * steinbergMonodromyMat K a ^ m =
      ((q : K)⁻¹ ^ m) • (steinbergMonodromyMat K a ^ m * A) := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      have h1 : A * steinbergMonodromyMat K a = (q : K)⁻¹ • (steinbergMonodromyMat K a * A) := by
        have := congrArg ((q : K)⁻¹ • ·) hAS
        rwa [smul_smul, inv_mul_cancel₀ hqK, one_smul] at this
      calc A * steinbergMonodromyMat K a ^ (m + 1)
          = (A * steinbergMonodromyMat K a ^ m) * steinbergMonodromyMat K a := by
            rw [pow_succ, Matrix.mul_assoc]
        _ = ((q : K)⁻¹ ^ m) • (steinbergMonodromyMat K a ^ m *
              (A * steinbergMonodromyMat K a)) := by
            rw [ih, Matrix.smul_mul, Matrix.mul_assoc]
        _ = ((q : K)⁻¹ ^ (m + 1)) • (steinbergMonodromyMat K a ^ (m + 1) * A) := by
            rw [h1, Matrix.mul_smul, smul_smul, ← pow_succ, ← Matrix.mul_assoc, ← pow_succ]
  have hAu : ∀ j : Fin a, A *ᵥ uVec j = ((c : K) * (q : K) ^ j.val) • uVec j := fun j ↦ by
    dsimp only [uVec]
    rw [Matrix.mulVec_mulVec, hA_Spow, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, hAw,
      Matrix.mulVec_smul, smul_smul]
    congr 1
    have hpow_split : (q : K) ^ (a - 1) = (q : K) ^ (a - 1 - j.val) * (q : K) ^ j.val := by
      rw [← pow_add, Nat.sub_add_cancel (by omega : j.val ≤ a - 1)]
    rw [hpow_split, inv_pow]
    field_simp [hqK]
  have hU₂_S : (U₂ : Matrix (Fin a) (Fin a) K) * steinbergMonodromyMat K a =
      steinbergMonodromyMat K a * (U₂ : Matrix (Fin a) (Fin a) K) := by
    ext i j
    have hL : ((U₂ : Matrix (Fin a) (Fin a) K) * steinbergMonodromyMat K a) i j =
        if h : 0 < j.val then uVec ⟨j.val - 1, by omega⟩ i else 0 := by
      rw [Matrix.mul_apply]
      by_cases hj : 0 < j.val
      · simp only [hj, ↓reduceDIte]
        rw [Finset.sum_eq_single ⟨j.val - 1, by omega⟩]
        · simp [hU₂, steinbergMonodromyMat, Nat.sub_add_cancel hj]
        · intro r _ hne
          have hnr : ¬ (r.val + 1 = j.val) := fun h ↦ hne (Fin.ext (by dsimp; omega))
          simp [steinbergMonodromyMat, hnr]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      · simp only [hj, ↓reduceDIte]
        refine Finset.sum_eq_zero fun r _ ↦ ?_
        simp [steinbergMonodromyMat, show ¬ (r.val + 1 = j.val) by omega]
    have hR : (steinbergMonodromyMat K a * (U₂ : Matrix (Fin a) (Fin a) K)) i j =
        (steinbergMonodromyMat K a *ᵥ uVec j) i := by
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, hU₂]
    rw [hL, hR, hSu j]
    split_ifs <;> rfl
  have hU₂_A : (U₂ : Matrix (Fin a) (Fin a) K) * steinbergFrobMat K q (c : K) a =
      A * (U₂ : Matrix (Fin a) (Fin a) K) := by
    ext i j
    have hL : ((U₂ : Matrix (Fin a) (Fin a) K) * steinbergFrobMat K q (c : K) a) i j =
        ((c : K) * (q : K) ^ j.val) * uVec j i := by
      rw [steinbergFrobMat, Matrix.mul_diagonal, hU₂, Matrix.of_apply, mul_comm]
    have hR : (A * (U₂ : Matrix (Fin a) (Fin a) K)) i j = (A *ᵥ uVec j) i := by
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, hU₂]
    rw [hL, hR, hAu j, Pi.smul_apply, smul_eq_mul]
  have hl : ((U₂⁻¹ : GL (Fin a) K) : Matrix (Fin a) (Fin a) K) *
      (U₂ : Matrix (Fin a) (Fin a) K) = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  refine ⟨c, U₂, ?_, ?_⟩
  · rw [Matrix.mul_assoc, ← hU₂_A, ← Matrix.mul_assoc, hl, Matrix.one_mul]
  · rw [Matrix.mul_assoc, ← hU₂_S, ← Matrix.mul_assoc, hl, Matrix.one_mul]

/-- **Simultaneous Canonical Steinberg Normal Form**: over any characteristic-zero field `K`,
if `Φ : GL (Fin a) K` and `N : Matrix (Fin a) (Fin a) K` (`1 ≤ a`, `2 ≤ q`) satisfy
`N ^ a = 0`, `N ^ (a - 1) ≠ 0`, and `Φ * N = q⁻¹ • (N * Φ)`, then there exist a unit
`c : Kˣ` and a change-of-basis matrix `P : GL (Fin a) K` such that
`P * Φ * P⁻¹ = steinbergFrobMat K q c a` and `P * N * P⁻¹ = steinbergMonodromyMat K a`. -/
theorem exists_steinberg_normal_form [CharZero K] {a q : ℕ} (ha : 1 ≤ a) (hq : 2 ≤ q)
    (Φ : GL (Fin a) K) (N : Matrix (Fin a) (Fin a) K) (hNa : N ^ a = 0)
    (hNpred : N ^ (a - 1) ≠ 0)
    (hinter : (Φ : Matrix (Fin a) (Fin a) K) * N =
      (q : K)⁻¹ • (N * (Φ : Matrix (Fin a) (Fin a) K))) :
    ∃ (c : Kˣ) (P : GL (Fin a) K),
      (P : Matrix (Fin a) (Fin a) K) * (Φ : Matrix (Fin a) (Fin a) K) *
          ((P⁻¹ : GL (Fin a) K) : Matrix (Fin a) (Fin a) K) = steinbergFrobMat K q (c : K) a ∧
      (P : Matrix (Fin a) (Fin a) K) * N *
          ((P⁻¹ : GL (Fin a) K) : Matrix (Fin a) (Fin a) K) = steinbergMonodromyMat K a := by
  have hqK : (q : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  obtain ⟨U₁, hU₁_conj_N⟩ := exists_conj_steinbergMonodromyMat ha N hNa hNpred
  let A_gl : GL (Fin a) K := U₁⁻¹ * Φ * U₁
  have hAS : (q : K) • ((A_gl : Matrix (Fin a) (Fin a) K) * steinbergMonodromyMat K a) =
      steinbergMonodromyMat K a * (A_gl : Matrix (Fin a) (Fin a) K) := by
    have h1 : (A_gl : Matrix (Fin a) (Fin a) K) * steinbergMonodromyMat K a =
        (q : K)⁻¹ • (steinbergMonodromyMat K a * (A_gl : Matrix (Fin a) (Fin a) K)) := by
      have hlr : (U₁ : Matrix (Fin a) (Fin a) K) *
          ((U₁⁻¹ : GL (Fin a) K) : Matrix (Fin a) (Fin a) K) = 1 := by
        rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
      calc (A_gl : Matrix (Fin a) (Fin a) K) * steinbergMonodromyMat K a
          = ((U₁⁻¹ : GL (Fin a) K) : Matrix (Fin a) (Fin a) K) *
              (Φ : Matrix (Fin a) (Fin a) K) *
              (((U₁ : Matrix (Fin a) (Fin a) K) *
                ((U₁⁻¹ : GL (Fin a) K) : Matrix (Fin a) (Fin a) K)) * N) *
              (U₁ : Matrix (Fin a) (Fin a) K) := by
            simp only [A_gl, Units.val_mul, ← hU₁_conj_N, Matrix.mul_assoc]
        _ = ((U₁⁻¹ : GL (Fin a) K) : Matrix (Fin a) (Fin a) K) *
              ((Φ : Matrix (Fin a) (Fin a) K) * N) * (U₁ : Matrix (Fin a) (Fin a) K) := by
            rw [hlr, Matrix.one_mul]; simp only [Matrix.mul_assoc]
        _ = (q : K)⁻¹ • (((U₁⁻¹ : GL (Fin a) K) : Matrix (Fin a) (Fin a) K) * N *
              (((U₁ : Matrix (Fin a) (Fin a) K) *
                ((U₁⁻¹ : GL (Fin a) K) : Matrix (Fin a) (Fin a) K)) *
                (Φ : Matrix (Fin a) (Fin a) K)) * (U₁ : Matrix (Fin a) (Fin a) K)) := by
            rw [hinter, hlr, Matrix.one_mul, Matrix.mul_smul, Matrix.smul_mul]
            simp only [Matrix.mul_assoc]
        _ = (q : K)⁻¹ • (steinbergMonodromyMat K a * (A_gl : Matrix (Fin a) (Fin a) K)) := by
            simp only [A_gl, Units.val_mul, ← hU₁_conj_N, Matrix.mul_assoc]
    rw [h1, smul_smul, mul_inv_cancel₀ hqK, one_smul]
  obtain ⟨c, U₂, hU₂_A, hU₂_S⟩ := exists_steinberg_diag_comm_shift ha hq A_gl hAS
  refine ⟨c, U₂⁻¹ * U₁⁻¹, ?_, ?_⟩
  · simpa only [A_gl, mul_inv_rev, inv_inv, Units.val_mul, Matrix.mul_assoc] using hU₂_A
  · simpa only [← hU₁_conj_N, mul_inv_rev, inv_inv, Units.val_mul, Matrix.mul_assoc] using hU₂_S

private lemma mem_ker_steinbergMonodromyMat_pow (a k : ℕ) (v : Fin a → K) :
    v ∈ LinearMap.ker (Matrix.toLin' (steinbergMonodromyMat K a) ^ k) ↔
      ∀ i : Fin a, k ≤ i.val → v i = 0 := by
  rw [LinearMap.mem_ker, toLin'_pow, Matrix.toLin'_apply]
  constructor
  · intro hv i hi
    have hrow := congrFun hv ⟨i.val - k, by omega⟩
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hrow
    rw [Finset.sum_eq_single i] at hrow
    · rw [steinbergMonodromyMat_pow_apply] at hrow
      simpa [Nat.sub_add_cancel hi] using hrow
    · intro r _ hne
      rw [steinbergMonodromyMat_pow_apply]
      have hnr : ¬ (i.val - k + k = r.val) := fun h ↦ hne (Fin.ext (by omega))
      simp [hnr]
    · intro hnot; exact absurd (Finset.mem_univ i) hnot
  · intro hv
    ext i
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    rw [steinbergMonodromyMat_pow_apply]
    by_cases h : i.val + k = r.val
    · rw [hv r (by omega), mul_zero]
    · simp [h]

private def glToLinearEquiv {a : ℕ} (P : GL (Fin a) K) : (Fin a → K) ≃ₗ[K] (Fin a → K) :=
  LinearEquiv.ofLinearMap (Matrix.toLin' (P : Matrix (Fin a) (Fin a) K))
    (Matrix.toLin' ((P⁻¹ : GL (Fin a) K) : Matrix (Fin a) (Fin a) K))
    (by rw [← Matrix.toLin'_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.toLin'_one])
    (by rw [← Matrix.toLin'_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.toLin'_one])

private lemma glToLinearEquiv_apply {a : ℕ} (P : GL (Fin a) K) (v : Fin a → K) :
    glToLinearEquiv P v = (P : Matrix (Fin a) (Fin a) K) *ᵥ v := rfl

/-- **Invariant Subspace Classification for Regular Steinberg Blocks**: if `(Φ, N)` satisfies
regular Steinberg conditions (`N ^ a = 0`, `N ^ (a - 1) ≠ 0`, `Φ * N = q⁻¹ • (N * Φ)`, `1 ≤ a`,
`2 ≤ q`, `CharZero K`), then EVERY subspace `W ≤ (Fin a → K)` stabilized by both `Φ` and `N`
equals `LinearMap.ker (Matrix.toLin' N ^ k)` for a unique `k ≤ a`.
Consequently, every nonzero `(Φ, N)`-invariant subspace contains the unique invariant line
`LinearMap.ker (Matrix.toLin' N)`, so `(Φ, N)` is indecomposable. -/
theorem steinberg_invariant_submodules_eq_ker_pow [CharZero K] {a q : ℕ} (ha : 1 ≤ a) (hq : 2 ≤ q)
    (Φ : GL (Fin a) K) (N : Matrix (Fin a) (Fin a) K) (hNa : N ^ a = 0)
    (hNpred : N ^ (a - 1) ≠ 0)
    (hinter : (Φ : Matrix (Fin a) (Fin a) K) * N =
      (q : K)⁻¹ • (N * (Φ : Matrix (Fin a) (Fin a) K))) :
    (∀ W : Submodule K (Fin a → K),
      (∀ v ∈ W, (Φ : Matrix (Fin a) (Fin a) K) *ᵥ v ∈ W) →
      (∀ v ∈ W, N *ᵥ v ∈ W) →
      ∃ k ≤ a, W = LinearMap.ker (Matrix.toLin' N ^ k)) ∧
    (∀ W : Submodule K (Fin a → K), W ≠ ⊥ →
      (∀ v ∈ W, (Φ : Matrix (Fin a) (Fin a) K) *ᵥ v ∈ W) →
      (∀ v ∈ W, N *ᵥ v ∈ W) →
      LinearMap.ker (Matrix.toLin' N) ≤ W) ∧
    (∀ W₁ W₂ : Submodule K (Fin a → K), W₁ ≠ ⊥ → W₂ ≠ ⊥ →
      (∀ v ∈ W₁, (Φ : Matrix (Fin a) (Fin a) K) *ᵥ v ∈ W₁) →
      (∀ v ∈ W₁, N *ᵥ v ∈ W₁) →
      (∀ v ∈ W₂, (Φ : Matrix (Fin a) (Fin a) K) *ᵥ v ∈ W₂) →
      (∀ v ∈ W₂, N *ᵥ v ∈ W₂) →
      W₁ ⊓ W₂ ≠ ⊥) := by
  classical
  obtain ⟨c, P, hPΦ, hPN⟩ := exists_steinberg_normal_form ha hq Φ N hNa hNpred hinter
  have hclass : ∀ W : Submodule K (Fin a → K),
      (∀ v ∈ W, (Φ : Matrix (Fin a) (Fin a) K) *ᵥ v ∈ W) →
      (∀ v ∈ W, N *ᵥ v ∈ W) →
      ∃ k ≤ a, W = LinearMap.ker (Matrix.toLin' N ^ k) := by
    intro W hWΦ hWN
    let eP : (Fin a → K) ≃ₗ[K] (Fin a → K) := glToLinearEquiv P
    let W' := W.map eP.toLinearMap
    have hPP : ((P⁻¹ : GL (Fin a) K) : Matrix (Fin a) (Fin a) K) *
        (P : Matrix (Fin a) (Fin a) K) = 1 := by
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    have hW'D : ∀ u ∈ W', steinbergFrobMat K q (c : K) a *ᵥ u ∈ W' := by
      rintro _ ⟨v, hv, rfl⟩
      refine ⟨(Φ : Matrix (Fin a) (Fin a) K) *ᵥ v, hWΦ v hv, ?_⟩
      simp only [LinearEquiv.coe_coe, eP, glToLinearEquiv_apply, Matrix.mulVec_mulVec]
      rw [← hPΦ, Matrix.mul_assoc, Matrix.mul_assoc, hPP, Matrix.mul_one]
    have hW'S : ∀ u ∈ W', steinbergMonodromyMat K a *ᵥ u ∈ W' := by
      rintro _ ⟨v, hv, rfl⟩
      refine ⟨N *ᵥ v, hWN v hv, ?_⟩
      simp only [LinearEquiv.coe_coe, eP, glToLinearEquiv_apply, Matrix.mulVec_mulVec]
      rw [← hPN, Matrix.mul_assoc, Matrix.mul_assoc, hPP, Matrix.mul_one]
    let d : Fin a → K := fun j ↦ (c : K) * (q : K) ^ j.val
    have hd_inj : Function.Injective d := by
      intro i j hij
      have hpow : (q : K) ^ i.val = (q : K) ^ j.val := mul_left_cancel₀ c.ne_zero hij
      have hnat : q ^ i.val = q ^ j.val := by exact_mod_cast hpow
      rcases lt_trichotomy i.val j.val with hlt | heq | hgt
      · exact absurd hnat (ne_of_lt (Nat.pow_lt_pow_right hq hlt))
      · exact Fin.ext heq
      · exact absurd hnat.symm (ne_of_lt (Nat.pow_lt_pow_right hq hgt))
    have hW'_poly : ∀ (p : Polynomial K) (u : Fin a → K), u ∈ W' →
        (Polynomial.aeval (steinbergFrobMat K q (c : K) a) p) *ᵥ u ∈ W' := by
      intro p
      induction p using Polynomial.induction_on' with
      | add p₁ p₂ ih₁ ih₂ =>
        intro u hu; rw [map_add, Matrix.add_mulVec]; exact add_mem (ih₁ u hu) (ih₂ u hu)
      | monomial n b =>
        intro u hu
        rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
          Matrix.smul_mulVec]
        refine Submodule.smul_mem W' b ?_
        induction n with
        | zero => simpa using hu
        | succ n ihn => rw [pow_succ', ← Matrix.mulVec_mulVec]; exact hW'D _ ihn
    have hcoord : ∀ (u : Fin a → K), u ∈ W' → ∀ j : Fin a, u j ≠ 0 →
        Pi.single j (1 : K) ∈ W' := by
      intro u hu j huj
      let L : Polynomial K := ∏ i ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (d i))
      have hLu : (Polynomial.aeval (steinbergFrobMat K q (c : K) a) L) *ᵥ u ∈ W' :=
        hW'_poly L u hu
      have hdiag : Polynomial.aeval (steinbergFrobMat K q (c : K) a) L =
          Matrix.diagonal (fun r : Fin a ↦ L.eval (d r)) := by
        have hgen : ∀ p : Polynomial K,
            Polynomial.aeval (steinbergFrobMat K q (c : K) a) p =
              Matrix.diagonal (fun r : Fin a ↦ p.eval (d r)) := fun p ↦ by
          induction p using Polynomial.induction_on' with
          | add p₁ p₂ ih₁ ih₂ =>
            rw [map_add, ih₁, ih₂]; ext r s
            by_cases hrs : r = s <;> simp [hrs, Polynomial.eval_add]
          | monomial n b =>
            have hDpow : steinbergFrobMat K q (c : K) a ^ n =
                Matrix.diagonal (fun r : Fin a ↦ d r ^ n) := by
              induction n with
              | zero => simp [Matrix.diagonal_one]
              | succ n ihn =>
                rw [pow_succ, ihn, steinbergFrobMat, Matrix.diagonal_mul_diagonal]
                congr 1; ext r; exact (pow_succ (d r) n).symm
            rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
              hDpow, ← Matrix.diagonal_smul]
            congr 1; ext r; simp [Polynomial.eval_monomial]
        exact hgen L
      have hvec : (Polynomial.aeval (steinbergFrobMat K q (c : K) a) L) *ᵥ u =
          (L.eval (d j) * u j) • Pi.single j (1 : K) := by
        rw [hdiag]; ext r
        simp only [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
        by_cases hrj : r = j
        · subst hrj; simp
        · simp only [hrj, ↓reduceIte, mul_zero]
          have hLr : L.eval (d r) = 0 := by
            rw [Polynomial.eval_prod]
            exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hrj, Finset.mem_univ r⟩) (by simp)
          rw [hLr, zero_mul]
      have hLj_ne : L.eval (d j) ≠ 0 := by
        rw [Polynomial.eval_prod, Finset.prod_ne_zero_iff]
        intro i hi
        have hij : i ≠ j := (Finset.mem_erase.mp hi).1
        simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_ne_zero]
        exact fun heq ↦ hij (hd_inj heq.symm)
      rw [hvec] at hLu
      have hscal := Submodule.smul_mem W' ((L.eval (d j) * u j)⁻¹) hLu
      rwa [smul_smul, inv_mul_cancel₀ (mul_ne_zero hLj_ne huj), one_smul] at hscal
    have hdown : ∀ (i j : Fin a), i.val ≤ j.val →
        Pi.single j (1 : K) ∈ W' → Pi.single i (1 : K) ∈ W' := by
      intro i j hij hj
      have hpowS : ∀ (m : ℕ) (u : Fin a → K), u ∈ W' →
          (steinbergMonodromyMat K a ^ m) *ᵥ u ∈ W' := by
        intro m
        induction m with
        | zero => intro u hu; simpa using hu
        | succ m ihm =>
          intro u hu; rw [pow_succ', ← Matrix.mulVec_mulVec]; exact hW'S _ (ihm u hu)
      have hstep : (steinbergMonodromyMat K a ^ (j.val - i.val)) *ᵥ Pi.single j (1 : K) =
          Pi.single i (1 : K) := by
        ext r
        rw [Matrix.mulVec_single, Pi.smul_apply, op_smul_eq_mul, mul_one, Matrix.col_apply,
          steinbergMonodromyMat_pow_apply, Pi.single_apply]
        by_cases hri : r = i
        · subst hri; simp [Nat.add_sub_of_le hij]
        · have hnr : ¬ (r.val + (j.val - i.val) = j.val) := fun h ↦
            hri (Fin.ext (by omega))
          simp [hri, hnr]
      rw [← hstep]; exact hpowS (j.val - i.val) _ hj
    let idxSet := Finset.univ.filter fun j : Fin a ↦ Pi.single j (1 : K) ∈ W'
    have hW'_eq_S : W' =
        LinearMap.ker (Matrix.toLin' (steinbergMonodromyMat K a) ^ idxSet.card) := by
      have hlt_mem : ∀ j : Fin a, j ∈ idxSet ↔ j.val < idxSet.card := by
        have hdown_set : ∀ i j : Fin a, i.val ≤ j.val → j ∈ idxSet → i ∈ idxSet :=
          fun i j hij hj ↦ Finset.mem_filter.mpr
            ⟨Finset.mem_univ i, hdown i j hij (Finset.mem_filter.mp hj).2⟩
        have hsub : idxSet = Finset.univ.filter fun j : Fin a ↦ j.val < idxSet.card := by
          by_cases hemp : idxSet = ∅
          · rw [hemp]; simp
          · have hne : idxSet.Nonempty := Finset.nonempty_iff_ne_empty.mpr hemp
            let m := idxSet.max' hne
            have hm_mem : m ∈ idxSet := Finset.max'_mem idxSet hne
            have hchar : idxSet = Finset.univ.filter fun j : Fin a ↦ j.val ≤ m.val := by
              ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨fun hj ↦ Finset.le_max' idxSet j hj, fun hle ↦ hdown_set j m hle hm_mem⟩
            have hcard : idxSet.card = m.val + 1 := by
              rw [hchar]
              have hbij : (Finset.univ.filter fun j : Fin a ↦ j.val ≤ m.val).card =
                  (Finset.range (m.val + 1)).card := by
                refine Finset.card_bij (fun j _ ↦ j.val) ?_ ?_ ?_
                · intro j hj; rw [Finset.mem_filter] at hj; rw [Finset.mem_range]; omega
                · intro j₁ _ j₂ _ h; exact Fin.ext h
                · intro r hr; rw [Finset.mem_range] at hr
                  exact ⟨⟨r, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
                    rfl⟩
              rw [hbij, Finset.card_range]
            rw [hcard, hchar]
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
        intro j
        have hmem : j ∈ idxSet ↔ j ∈ Finset.univ.filter fun j : Fin a ↦ j.val < idxSet.card := by
          conv_lhs => rw [hsub]
        simpa using hmem
      ext u
      rw [mem_ker_steinbergMonodromyMat_pow]
      constructor
      · intro hu i hi
        by_contra hui
        have hmem : i ∈ idxSet := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hcoord u hu i hui⟩
        have hlt := (hlt_mem i).mp hmem
        omega
      · intro hu
        have hexp : u = ∑ i : Fin a, u i • Pi.single i (1 : K) := by
          ext r; simp [Finset.sum_apply, Pi.single_apply]
        rw [hexp]
        refine Submodule.sum_mem W' fun i _ ↦ ?_
        by_cases hi : i.val < idxSet.card
        · exact Submodule.smul_mem W' (u i) (Finset.mem_filter.mp ((hlt_mem i).mpr hi)).2
        · rw [hu i (le_of_not_gt hi), zero_smul]; exact zero_mem _
    refine ⟨idxSet.card, (Finset.card_le_univ _).trans_eq (Fintype.card_fin a), ?_⟩
    have hpow_conj : ∀ k : ℕ,
        eP.toLinearMap ∘ₗ (Matrix.toLin' N ^ k) =
          (Matrix.toLin' (steinbergMonodromyMat K a) ^ k) ∘ₗ eP.toLinearMap := by
      intro k
      induction k with
      | zero => ext v; simp
      | succ k ih =>
        have h1 : eP.toLinearMap ∘ₗ Matrix.toLin' N =
            Matrix.toLin' (steinbergMonodromyMat K a) ∘ₗ eP.toLinearMap := by
          ext v
          simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, eP, glToLinearEquiv_apply,
            Matrix.toLin'_apply, Matrix.mulVec_mulVec]
          rw [← hPN, Matrix.mul_assoc, Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel,
            Units.val_one, Matrix.mul_one]
        calc eP.toLinearMap ∘ₗ (Matrix.toLin' N ^ (k + 1))
            = (eP.toLinearMap ∘ₗ (Matrix.toLin' N ^ k)) ∘ₗ Matrix.toLin' N := by rw [pow_succ]; rfl
          _ = (Matrix.toLin' (steinbergMonodromyMat K a) ^ k) ∘ₗ
                (eP.toLinearMap ∘ₗ Matrix.toLin' N) := by rw [ih]; rfl
          _ = (Matrix.toLin' (steinbergMonodromyMat K a) ^ (k + 1)) ∘ₗ eP.toLinearMap := by
              rw [h1, pow_succ]; rfl
    ext v
    have hmem_iff : v ∈ W ↔ eP v ∈ W' :=
      ⟨fun hv ↦ ⟨v, hv, rfl⟩, fun ⟨w, hw, hweq⟩ ↦ (eP.injective hweq) ▸ hw⟩
    rw [hmem_iff, hW'_eq_S, LinearMap.mem_ker, LinearMap.mem_ker]
    have h1 := LinearMap.congr_fun (hpow_conj idxSet.card) v
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h1
    rw [← h1]
    exact ⟨fun h ↦ eP.injective (h.trans (map_zero eP).symm), fun h ↦ by rw [h, map_zero]⟩
  have hker_le : ∀ W : Submodule K (Fin a → K), W ≠ ⊥ →
      (∀ v ∈ W, (Φ : Matrix (Fin a) (Fin a) K) *ᵥ v ∈ W) →
      (∀ v ∈ W, N *ᵥ v ∈ W) →
      LinearMap.ker (Matrix.toLin' N) ≤ W := by
    intro W hWne hWΦ hWN
    obtain ⟨k, _, rfl⟩ := hclass W hWΦ hWN
    have hk1 : 1 ≤ k := by
      by_contra h0
      have hk0 : k = 0 := by omega
      subst hk0
      apply hWne; ext v; simp [LinearMap.mem_ker]
    intro v hv
    rw [LinearMap.mem_ker] at hv ⊢
    rw [← Nat.sub_add_cancel hk1, pow_add, pow_one, mul_apply_eq_comp, hv, map_zero]
  refine ⟨hclass, hker_le, fun W₁ W₂ h1 h2 h1Φ h1N h2Φ h2N ↦ ?_⟩
  have hker_ne : LinearMap.ker (Matrix.toLin' N) ≠ ⊥ := by
    obtain ⟨v₀, hv₀⟩ : ∃ v₀ : Fin a → K, (N ^ (a - 1)) *ᵥ v₀ ≠ 0 := by
      by_contra hall; push Not at hall; apply hNpred
      ext i j; simpa [Matrix.mulVec_single] using congrFun (hall (Pi.single j 1)) i
    rw [Submodule.ne_bot_iff]
    refine ⟨(N ^ (a - 1)) *ᵥ v₀, ?_, hv₀⟩
    rw [LinearMap.mem_ker, Matrix.toLin'_apply, Matrix.mulVec_mulVec, ← pow_succ',
      Nat.sub_add_cancel ha, hNa, Matrix.zero_mulVec]
  intro hbot
  exact hker_ne (le_bot_iff.mp (hbot ▸ le_inf (hker_le W₁ h1 h1Φ h1N) (hker_le W₂ h2 h2Φ h2N)))

/-- **General-Rank Steinberg Structure & Monodromy-Weight Purity Criterion**:
for `(Φ, N)` on `Fin a` (`1 ≤ a`, `2 ≤ q`, `CharZero K`) satisfying `N ^ a = 0`, `N ^ (a - 1) ≠ 0`,
and `Φ * N = q⁻¹ • (N * Φ)`:
1. There exists a unit `c : Kˣ` with `(Φ : Matrix (Fin a) (Fin a) K).charpoly =
   ∏ j : Fin a, (X - C (c * q^j))` and `eulerPoly Φ = ∏ j : Fin a, (1 - C (c * q^j) * X)`;
2. `Module.finrank K (LinearMap.ker (Matrix.toLin' N)) = 1`;
3. `IsMonodromyWeightPure q w_wt ι (Matrix.toLin' Φ) (Matrix.toLin' N) hΦ` holds **if and only if**
   `‖ι (c : K)‖ = (q : ℝ) ^ ((w_wt - ((a - 1 : ℕ) : ℝ)) / 2)`. -/
theorem regular_monodromy_steinberg_structure [CharZero K] {a q : ℕ} (ha : 1 ≤ a) (hq : 2 ≤ q)
    (Φ : GL (Fin a) K) (N : Matrix (Fin a) (Fin a) K) (hNa : N ^ a = 0)
    (hNpred : N ^ (a - 1) ≠ 0)
    (hinter : (Φ : Matrix (Fin a) (Fin a) K) * N =
      (q : K)⁻¹ • (N * (Φ : Matrix (Fin a) (Fin a) K))) (w_wt : ℝ) (ι : K →+* ℂ) :
    let hqK : (q : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    let hlin : Matrix.toLin' (Φ : Matrix (Fin a) (Fin a) K) ∘ₗ Matrix.toLin' N =
        (q : K)⁻¹ • (Matrix.toLin' N ∘ₗ Matrix.toLin' (Φ : Matrix (Fin a) (Fin a) K)) := by
      ext v; simp only [LinearMap.comp_apply, Matrix.toLin'_apply, LinearMap.smul_apply,
        Matrix.mulVec_mulVec, hinter, Matrix.smul_mulVec]
    let hΦ := map_monodromyFil_le_of_intertwine (inv_ne_zero hqK) hlin
    ∃ c : Kˣ,
      (Φ : Matrix (Fin a) (Fin a) K).charpoly =
        ∏ j : Fin a, (Polynomial.X - Polynomial.C ((c : K) * (q : K) ^ j.val)) ∧
      eulerPoly (Φ : Matrix (Fin a) (Fin a) K) =
        ∏ j : Fin a, (1 - Polynomial.C ((c : K) * (q : K) ^ j.val) * Polynomial.X) ∧
      Module.finrank K (LinearMap.ker (Matrix.toLin' N)) = 1 ∧
      (IsMonodromyWeightPure q w_wt ι (Matrix.toLin' (Φ : Matrix (Fin a) (Fin a) K))
          (Matrix.toLin' N) hΦ ↔
        ‖ι (c : K)‖ = (q : ℝ) ^ ((w_wt - ((a - 1 : ℕ) : ℝ)) / 2)) := by
  intro hqK hlin hΦ
  obtain ⟨c, P, hPΦ, hPN⟩ := exists_steinberg_normal_form ha hq Φ N hNa hNpred hinter
  have hcp_P : (Φ : Matrix (Fin a) (Fin a) K).charpoly =
      (steinbergFrobMat K q (c : K) a).charpoly := by
    rw [← hPΦ]
    have h := Matrix.charpoly_mul_comm ((P : Matrix (Fin a) (Fin a) K) *
      (Φ : Matrix (Fin a) (Fin a) K)) ((P⁻¹ : GL (Fin a) K) : Matrix (Fin a) (Fin a) K)
    rw [h, ← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]
  have hD_cp : (steinbergFrobMat K q (c : K) a).charpoly =
      ∏ j : Fin a, (Polynomial.X - Polynomial.C ((c : K) * (q : K) ^ j.val)) := by
    simpa [steinbergFrobMat] using
      Matrix.charpoly_diagonal (fun j : Fin a ↦ (c : K) * (q : K) ^ j.val)
  have hΦ_eul : eulerPoly (Φ : Matrix (Fin a) (Fin a) K) =
      ∏ j : Fin a, (1 - Polynomial.C ((c : K) * (q : K) ^ j.val) * Polynomial.X) := by
    rw [← eulerPoly_conj P (Φ : Matrix (Fin a) (Fin a) K), hPΦ, steinbergFrobMat,
      eulerPoly_diagonal]
  let eP : (Fin a → K) ≃ₗ[K] (Fin a → K) := glToLinearEquiv P
  have hPP : ((P⁻¹ : GL (Fin a) K) : Matrix (Fin a) (Fin a) K) *
      (P : Matrix (Fin a) (Fin a) K) = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hePN : eP.toLinearMap ∘ₗ Matrix.toLin' N =
      Matrix.toLin' (steinbergMonodromyMat K a) ∘ₗ eP.toLinearMap := by
    refine LinearMap.ext fun v ↦ ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, eP, glToLinearEquiv_apply,
      Matrix.toLin'_apply, Matrix.mulVec_mulVec]
    rw [← hPN, Matrix.mul_assoc, Matrix.mul_assoc, hPP, Matrix.mul_one]
  have hePΦ : eP.toLinearMap ∘ₗ Matrix.toLin' (Φ : Matrix (Fin a) (Fin a) K) =
      Matrix.toLin' (steinbergFrobMat K q (c : K) a) ∘ₗ eP.toLinearMap := by
    refine LinearMap.ext fun v ↦ ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, eP, glToLinearEquiv_apply,
      Matrix.toLin'_apply, Matrix.mulVec_mulVec]
    rw [← hPΦ, Matrix.mul_assoc, Matrix.mul_assoc, hPP, Matrix.mul_one]
  have hker_dim : Module.finrank K (LinearMap.ker (Matrix.toLin' N)) = 1 := by
    have hker_S : LinearMap.ker (Matrix.toLin' (steinbergMonodromyMat K a)) =
        Submodule.span K {Pi.single (⟨0, ha⟩ : Fin a) (1 : K)} := by
      ext v
      have h1 := mem_ker_steinbergMonodromyMat_pow (K := K) a 1 v
      rw [pow_one] at h1
      rw [h1, Submodule.mem_span_singleton]
      constructor
      · intro hv
        refine ⟨v ⟨0, ha⟩, ?_⟩
        ext i
        simp only [Pi.smul_apply, smul_eq_mul, Pi.single_apply]
        by_cases hi : i = ⟨0, ha⟩
        · subst hi; simp
        · have hi1 : 1 ≤ i.val := Nat.pos_of_ne_zero fun h ↦ hi (Fin.ext h)
          simp [hi, hv i hi1]
      · rintro ⟨t, rfl⟩ i hi
        have hne : i ≠ ⟨0, ha⟩ := fun h ↦ by subst h; dsimp at hi; omega
        simp [hne]
    have heq_ker : (LinearMap.ker (Matrix.toLin' N)).map eP.toLinearMap =
        LinearMap.ker (Matrix.toLin' (steinbergMonodromyMat K a)) := by
      ext w
      simp only [Submodule.mem_map, LinearMap.mem_ker]
      constructor
      · rintro ⟨v, hv, rfl⟩
        have h := LinearMap.congr_fun hePN v
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hv, map_zero] at h
        exact h.symm
      · intro hw
        refine ⟨eP.symm w, ?_, eP.apply_symm_apply w⟩
        have h := LinearMap.congr_fun hePN (eP.symm w)
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, eP.apply_symm_apply, hw] at h
        exact eP.injective (h.trans (map_zero eP).symm)
    rw [← LinearEquiv.finrank_map_eq eP (LinearMap.ker (Matrix.toLin' N)), heq_ker, hker_S,
      finrank_span_singleton]
    intro h0
    have := congrFun h0 ⟨0, ha⟩
    simp at this
  have hlin_S : Matrix.toLin' (steinbergFrobMat K q (c : K) a) ∘ₗ
      Matrix.toLin' (steinbergMonodromyMat K a) =
      (q : K)⁻¹ • (Matrix.toLin' (steinbergMonodromyMat K a) ∘ₗ
        Matrix.toLin' (steinbergFrobMat K q (c : K) a)) := by
    ext v
    simp only [LinearMap.comp_apply, Matrix.toLin'_apply, LinearMap.smul_apply,
      Matrix.mulVec_mulVec, steinberg_intertwine hqK (c : K) a, Matrix.smul_mulVec]
  let hD := map_monodromyFil_le_of_intertwine (inv_ne_zero hqK) hlin_S
  have hpure_conj := isMonodromyWeightPure_conj (q := q) (w_wt := w_wt) ι hΦ hD eP hePN hePΦ
  have hmem_range_S : ∀ (r : ℕ) (v : Fin a → K),
      v ∈ LinearMap.range (Matrix.toLin' (steinbergMonodromyMat K a) ^ r) ↔
        ∀ i : Fin a, a ≤ i.val + r → v i = 0 := fun r v ↦ by
    rw [LinearMap.mem_range, toLin'_pow]
    constructor
    · rintro ⟨u, rfl⟩ i hi
      simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [steinbergMonodromyMat_pow_apply]
      simp [show ¬ (i.val + r = j.val) by omega]
    · intro hv
      refine ⟨fun j ↦ if h : r ≤ j.val then v ⟨j.val - r, by omega⟩ else 0, ?_⟩
      ext i
      simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
      by_cases hi : i.val + r < a
      · rw [Finset.sum_eq_single ⟨i.val + r, hi⟩]
        · rw [steinbergMonodromyMat_pow_apply]
          simp [show r ≤ i.val + r by omega]
        · intro j _ hne
          rw [steinbergMonodromyMat_pow_apply]
          have hnr : ¬ (i.val + r = j.val) := fun h ↦ hne (Fin.ext (by dsimp; omega))
          simp [hnr]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      · rw [hv i (by omega)]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [steinbergMonodromyMat_pow_apply]
        simp [show ¬ (i.val + r = j.val) by omega]
  have hmem_fil_S : ∀ (m : ℤ) (v : Fin a → K),
      v ∈ monodromyFil (Matrix.toLin' (steinbergMonodromyMat K a)) m ↔
        ∀ i : Fin a, m < 2 * (i.val : ℤ) - ((a : ℤ) - 1) → v i = 0 := fun m v ↦ by
    constructor
    · intro hv
      have hle : monodromyFil (Matrix.toLin' (steinbergMonodromyMat K a)) m ≤
          { carrier := {w : Fin a → K | ∀ i : Fin a, m < 2 * (i.val : ℤ) - ((a : ℤ) - 1) → w i = 0}
            add_mem' := fun ha' hb' i hi ↦ by simp [ha' i hi, hb' i hi]
            zero_mem' := fun _ _ ↦ rfl
            smul_mem' := fun t _ hx i hi ↦ by simp [hx i hi] } := by
        refine iSup₂_le fun p r ↦ iSup_le fun hpr w ⟨hw_ker, hw_rng⟩ i hi ↦ ?_
        rw [SetLike.mem_coe, mem_ker_steinbergMonodromyMat_pow] at hw_ker
        rw [SetLike.mem_coe, hmem_range_S] at hw_rng
        by_cases hip : p + 1 ≤ i.val
        · exact hw_ker i hip
        · exact hw_rng i (by omega)
      exact hle hv
    · intro hv
      have hexp : v = ∑ i : Fin a, v i • Pi.single i (1 : K) := by
        ext r; simp [Finset.sum_apply, Pi.single_apply]
      rw [hexp]
      refine Submodule.sum_mem _ fun i _ ↦ ?_
      by_cases hi : m < 2 * (i.val : ℤ) - ((a : ℤ) - 1)
      · rw [hv i hi, zero_smul]; exact zero_mem _
      · refine Submodule.smul_mem _ (v i) ?_
        refine ker_inf_range_le_monodromyFil (Matrix.toLin' (steinbergMonodromyMat K a))
          (p := i.val) (q := a - 1 - i.val) (by omega) ⟨?_, ?_⟩
        · rw [SetLike.mem_coe, mem_ker_steinbergMonodromyMat_pow]
          intro j hj; simp [show j ≠ i by intro h; subst h; omega]
        · rw [SetLike.mem_coe, hmem_range_S]
          intro j hj; simp [show j ≠ i by intro h; subst h; omega]
  have hgr_cp_at : ∀ j : Fin a,
      (grFrobEnd (Matrix.toLin' (steinbergMonodromyMat K a))
        (Matrix.toLin' (steinbergFrobMat K q (c : K) a)) hD
        (2 * (j.val : ℤ) - ((a : ℤ) - 1))).charpoly =
        Polynomial.X - Polynomial.C ((c : K) * (q : K) ^ j.val) := by
    intro j
    let m : ℤ := 2 * (j.val : ℤ) - ((a : ℤ) - 1)
    let evalJ : monodromyFil (Matrix.toLin' (steinbergMonodromyMat K a)) m →ₗ[K] K :=
      { toFun := fun x ↦ x.1 j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    let e1 : monodromyGr (Matrix.toLin' (steinbergMonodromyMat K a)) m ≃ₗ[K] K :=
      { toFun := Submodule.liftQ _ evalJ (fun x hx ↦ by
          change x.1 ∈ monodromyFil (Matrix.toLin' (steinbergMonodromyMat K a)) (m - 1) at hx
          exact (hmem_fil_S (m - 1) x.1).mp hx j (by omega))
        map_add' := map_add _, map_smul' := map_smul _
        invFun := fun t ↦ Submodule.Quotient.mk ⟨t • Pi.single j (1 : K),
          (hmem_fil_S m _).mpr fun i hi ↦ by
            have hne : i ≠ j := fun h ↦ by subst h; omega
            simp [hne]⟩
        left_inv := fun y ↦ by
          rcases Submodule.Quotient.mk_surjective _ y with ⟨⟨v, hv⟩, rfl⟩
          rw [Submodule.liftQ_apply]; symm; rw [Submodule.Quotient.eq]
          change (v - v j • Pi.single j (1 : K)) ∈
            monodromyFil (Matrix.toLin' (steinbergMonodromyMat K a)) (m - 1)
          rw [hmem_fil_S]
          intro i hi
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
          by_cases hij : i = j
          · subst hij; simp
          · have hgt : m < 2 * (i.val : ℤ) - ((a : ℤ) - 1) := by
              have : i.val ≠ j.val := Fin.val_ne_of_ne hij; omega
            simp [hij, (hmem_fil_S m v).mp hv i hgt]
        right_inv := fun t ↦ by simp [evalJ] }
    have hconj_e1 : e1.conj (grFrobEnd (Matrix.toLin' (steinbergMonodromyMat K a))
        (Matrix.toLin' (steinbergFrobMat K q (c : K) a)) hD m) =
        ((c : K) * (q : K) ^ j.val) • LinearMap.id :=
      LinearMap.ext fun t ↦ by
        simp only [e1, evalJ, steinbergFrobMat, LinearEquiv.conj_apply]
        simp [mul_comm]
    rw [← LinearEquiv.charpoly_conj e1, hconj_e1]
    let b1 : Module.Basis (Fin 1) K K := Module.Basis.singleton (Fin 1) K
    rw [← LinearMap.charpoly_toMatrix _ b1]
    have hm1 : LinearMap.toMatrix b1 b1
        (((c : K) * (q : K) ^ j.val) • (LinearMap.id : Module.End K K)) =
        Matrix.diagonal (fun _ : Fin 1 ↦ (c : K) * (q : K) ^ j.val) := by
      ext r s; fin_cases r; fin_cases s; simp [b1, LinearMap.toMatrix_apply]
    rw [hm1, Matrix.charpoly_diagonal, Fin.prod_univ_one]
  have hgr_cp_other : ∀ m : ℤ, (∀ j : Fin a, m ≠ 2 * (j.val : ℤ) - ((a : ℤ) - 1)) →
      (grFrobEnd (Matrix.toLin' (steinbergMonodromyMat K a))
        (Matrix.toLin' (steinbergFrobMat K q (c : K) a)) hD m).charpoly = 1 := by
    intro m hm
    have : Subsingleton (monodromyGr (Matrix.toLin' (steinbergMonodromyMat K a)) m) := by
      refine ⟨fun x y ↦ ?_⟩
      rcases Submodule.Quotient.mk_surjective _ x with ⟨⟨vx, hvx⟩, rfl⟩
      rcases Submodule.Quotient.mk_surjective _ y with ⟨⟨vy, hvy⟩, rfl⟩
      rw [Submodule.Quotient.eq]
      change vx - vy ∈ monodromyFil (Matrix.toLin' (steinbergMonodromyMat K a)) (m - 1)
      rw [hmem_fil_S]
      intro i hi
      have hne : m ≠ 2 * (i.val : ℤ) - ((a : ℤ) - 1) := hm i
      have hgt : m < 2 * (i.val : ℤ) - ((a : ℤ) - 1) := by omega
      simp [(hmem_fil_S m vx).mp hvx i hgt, (hmem_fil_S m vy).mp hvy i hgt]
    let b0 := Module.finBasis K (monodromyGr (Matrix.toLin' (steinbergMonodromyMat K a)) m)
    rw [← LinearMap.charpoly_toMatrix _ b0]
    have h0 : Module.finrank K (monodromyGr (Matrix.toLin' (steinbergMonodromyMat K a)) m) = 0 :=
      Module.finrank_zero_of_subsingleton
    have : IsEmpty (Fin (Module.finrank K
        (monodromyGr (Matrix.toLin' (steinbergMonodromyMat K a)) m))) := by
      rw [h0]; infer_instance
    simp [Matrix.charpoly]
  refine ⟨c, hcp_P.trans hD_cp, hΦ_eul, hker_dim, hpure_conj.trans ?_⟩
  have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  constructor
  · intro hp
    have h0 := hp (-(a - 1 : ℕ) : ℤ) (ι (c : K))
    have hidx : (-(a - 1 : ℕ) : ℤ) = 2 * ((⟨0, ha⟩ : Fin a).val : ℤ) - ((a : ℤ) - 1) := by
      simp only [Nat.cast_zero, mul_zero, zero_sub]; omega
    have hroot : ((grFrobEnd (Matrix.toLin' (steinbergMonodromyMat K a))
        (Matrix.toLin' (steinbergFrobMat K q (c : K) a)) hD
        (-(a - 1 : ℕ) : ℤ)).charpoly.map ι).IsRoot (ι (c : K)) := by
      rw [hidx, hgr_cp_at ⟨0, ha⟩, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
      simp [Polynomial.IsRoot.def]
    simpa [sub_eq_add_neg] using h0 hroot
  · intro hcnorm m α hα
    by_cases hex : ∃ j : Fin a, m = 2 * (j.val : ℤ) - ((a : ℤ) - 1)
    · rcases hex with ⟨j, rfl⟩
      rw [hgr_cp_at j, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
        Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
        sub_eq_zero] at hα
      rw [hα, map_mul, map_pow, map_natCast, norm_mul, norm_pow, Complex.norm_natCast, hcnorm,
        ← Real.rpow_natCast (q : ℝ) j.val, ← Real.rpow_add hq0]
      congr 1
      have ha1 : (((a - 1 : ℕ) : ℝ)) = (a : ℝ) - 1 := by rw [Nat.cast_sub ha, Nat.cast_one]
      push_cast; linarith
    · push Not at hex
      rw [hgr_cp_other m hex, Polynomial.map_one, Polynomial.IsRoot.def, Polynomial.eval_one] at hα
      exact absurd hα one_ne_zero

end SteinbergRigidity

/-! ### Section 2: Concrete Rank-2 Steinberg Purity & Sharpness Witness -/

section ConcreteWitnesses

/-- Rank-`2` Steinberg witness at `q = 5`, central weight `1`, `c = 1`: verifies
`IsMonodromyWeightPure 5 1` AND sharpness `¬ IsPureOfWeight 5 1 Φ.charpoly`. -/
private example :
    let Φ : GL (Fin 2) ℂ := Units.mk (steinbergFrobMat ℂ 5 1 2)
      (Matrix.diagonal ![1, (5 : ℂ)⁻¹])
      (by ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [steinbergFrobMat, Matrix.mul_apply, Fin.sum_univ_two])
      (by ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [steinbergFrobMat, Matrix.mul_apply, Fin.sum_univ_two])
    let N : Matrix (Fin 2) (Fin 2) ℂ := steinbergMonodromyMat ℂ 2
    let hlin : Matrix.toLin' (Φ : Matrix (Fin 2) (Fin 2) ℂ) ∘ₗ Matrix.toLin' N =
        (5 : ℂ)⁻¹ • (Matrix.toLin' N ∘ₗ Matrix.toLin' (Φ : Matrix (Fin 2) (Fin 2) ℂ)) :=
      LinearMap.ext fun v ↦ by
        simp only [LinearMap.comp_apply, Matrix.toLin'_apply, LinearMap.smul_apply,
          Matrix.mulVec_mulVec, Φ, N, steinberg_intertwine (by norm_num : ((5 : ℕ) : ℂ) ≠ 0) 1 2,
          Matrix.smul_mulVec, Nat.cast_ofNat]
    let hΦ := map_monodromyFil_le_of_intertwine (by norm_num : (5 : ℂ)⁻¹ ≠ 0) hlin
    IsMonodromyWeightPure 5 1 (RingHom.id ℂ)
        (Matrix.toLin' (Φ : Matrix (Fin 2) (Fin 2) ℂ)) (Matrix.toLin' N) hΦ ∧
      ¬ IsPureOfWeight 5 1 ((Φ : Matrix (Fin 2) (Fin 2) ℂ).charpoly) := by
  intro Φ N hlin hΦ
  have hNa : N ^ 2 = 0 := steinbergMonodromyMat_pow_eq_zero 2
  have hNpred : N ^ 1 ≠ 0 := steinbergMonodromyMat_pow_pred_ne_zero (by norm_num)
  have hinter : (Φ : Matrix (Fin 2) (Fin 2) ℂ) * N =
      (5 : ℂ)⁻¹ • (N * (Φ : Matrix (Fin 2) (Fin 2) ℂ)) :=
    steinberg_intertwine (by norm_num) 1 2
  obtain ⟨c, hcp, -, -, hpure_iff⟩ :=
    regular_monodromy_steinberg_structure (by norm_num) (by norm_num) Φ N hNa hNpred hinter
      1 (RingHom.id ℂ)
  have hcp_diag : (Φ : Matrix (Fin 2) (Fin 2) ℂ).charpoly =
      (Polynomial.X - 1) * (Polynomial.X - Polynomial.C 5) := by
    change (steinbergFrobMat ℂ 5 1 2).charpoly = _
    rw [steinbergFrobMat, Matrix.charpoly_diagonal, Fin.prod_univ_two]
    simp
  have hc1 : (c : ℂ) = 1 := by
    have hr : ((Φ : Matrix (Fin 2) (Fin 2) ℂ).charpoly).IsRoot (c : ℂ) := by
      rw [hcp, Polynomial.IsRoot.def, Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ 0) (by simp)
    rw [hcp_diag, Polynomial.IsRoot.def, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_C,
      mul_eq_zero, sub_eq_zero, sub_eq_zero] at hr
    rcases hr with h1 | h5
    · exact h1
    · exfalso
      have hr25 : ((Φ : Matrix (Fin 2) (Fin 2) ℂ).charpoly).IsRoot 25 := by
        rw [hcp, Polynomial.IsRoot.def, Polynomial.eval_prod]
        refine Finset.prod_eq_zero (Finset.mem_univ 1) ?_
        simp [h5]; norm_num
      rw [hcp_diag, Polynomial.IsRoot.def] at hr25
      norm_num at hr25
  refine ⟨hpure_iff.mpr (by rw [RingHom.id_apply, hc1]; norm_num), fun hsingle ↦ ?_⟩
  have h1 := hsingle 1 (by rw [hcp_diag, Polynomial.IsRoot.def]; simp)
  have h5 := hsingle 5 (by rw [hcp_diag, Polynomial.IsRoot.def]; simp)
  norm_num at h1 h5
  linarith

end ConcreteWitnesses

end PaperLib.SteinbergBlockRigidity
