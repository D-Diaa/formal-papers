module

public import Mathlib.Analysis.Polynomial.MahlerMeasure
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-!
# Companion-Matrix Real Spectral Splitting and Dynamical Box Volume Bound

This module establishes the real spectral block-triangularization and Lebesgue volume bound
needed for the one-dimensional covering lower bound in the proof of the Lind–Schmidt–Ward
entropy formula (`PaperLib.Dynamics.TopologicalEntropy.MahlerEntropyLower`).

## Main results

- `PaperLib.Dynamics.TopologicalEntropy.companionMat`: companion matrix of a real polynomial.
- `PaperLib.Dynamics.TopologicalEntropy.companionMat_charpoly`: the characteristic polynomial of the
  companion matrix of a monic degree-$r$ polynomial $P \in \mathbb{R}[X]$ ($r \ge 1$) equals $P$.
- `PaperLib.Dynamics.TopologicalEntropy.mahlerMeasure_int_eq_leadingCoeff_mul_prod_unstable`:
  $M(g) = |c_r| \prod_{|\lambda| > 1} |\lambda|$ for every nonzero $g \in \mathbb{Z}[X]$.
- `PaperLib.Dynamics.TopologicalEntropy.volume_companion_box_le`:
  the $r$-dimensional Lebesgue measure of the dynamical box
  $\{v \in \mathbb{R}^r : \max_{0 \le m < L} |(A^m v)_0| < \delta\}$ is at most
  $(2 \sqrt{r} \delta)^r / \bigl(\prod_{|\lambda| > 1} |\lambda|\bigr)^{L - r}$.

## References

- D. Lind, K. Schmidt, and T. Ward, *Mahler measure and entropy for commuting automorphisms of
  compact groups*, Invent. Math. **101** (1990), no. 3, 593–629, Theorem 3.1,
  DOI: `10.1007/BF01231517`.
- K. Schmidt, *Dynamical Systems of Algebraic Origin*, Progress in Mathematics **128**,
  Birkhäuser, Basel, 1995, Theorem 18.1, ISBN: `978-3-7643-5174-8`.
-/

public section

open MeasureTheory Set
open scoped BigOperators ENNReal Matrix

namespace PaperLib.Dynamics.TopologicalEntropy

/-- Coefficient extraction commutes with finite sums of polynomials. -/
lemma coeff_finset_sum {R ι : Type*} [Semiring R] (s : Finset ι)
    (f : ι → Polynomial R) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Polynomial.coeff_add, ih, Finset.sum_insert ha]

private lemma norm_multiset_prod_complex (s : Multiset ℂ) :
    ‖s.prod‖ = (s.map norm).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => rw [Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons, norm_mul, ih]

private noncomputable def realPartPoly (Q : Polynomial ℂ) : Polynomial ℝ :=
  ∑ k ∈ Q.support, Polynomial.monomial k (Q.coeff k).re

private lemma map_realPartPoly {Q : Polynomial ℂ} (hQ : ∀ k, (Q.coeff k).im = 0) :
    (realPartPoly Q).map (algebraMap ℝ ℂ) = Q := by
  ext k
  rw [Polynomial.coeff_map, realPartPoly, coeff_finset_sum]
  by_cases hk : k ∈ Q.support
  · rw [Finset.sum_eq_single k]
    · simp only [Polynomial.coeff_monomial, Finsupp.single_eq_same]
      exact Complex.ext rfl (by simp [hQ k])
    · intro x _ hxk
      simp [Polynomial.coeff_monomial, hxk]
    · intro hnot; exact absurd hk hnot
  · rw [Finset.sum_eq_zero, map_zero]
    · exact (Polynomial.notMem_support_iff.mp hk).symm
    · intro x hx
      have hxk : x ≠ k := fun h ↦ hk (h ▸ hx)
      simp [Polynomial.coeff_monomial, hxk]

/-- Companion matrix of a real polynomial $P$ of dimension $r$: rows $0, \dots, r-2$ shift
coordinates upward and row $r - 1$ carries the negated coefficients $-P_0, \dots, -P_{r-1}$. -/
noncomputable def companionMat {r : ℕ} (P : Polynomial ℝ) : Matrix (Fin r) (Fin r) ℝ :=
  fun i j ↦ if i.val + 1 < r then (if j.val = i.val + 1 then 1 else 0) else -P.coeff j.val

/-- Entrywise action of `companionMat P` on a vector `v : Fin r → ℝ`. -/
lemma companionMat_mulVec_apply {r : ℕ} (P : Polynomial ℝ) (v : Fin r → ℝ) (i : Fin r) :
    (companionMat P *ᵥ v) i =
      if h : i.val + 1 < r then v ⟨i.val + 1, h⟩
      else -∑ j : Fin r, P.coeff j.val * v j := by
  rw [Matrix.mulVec, dotProduct]
  by_cases h : i.val + 1 < r
  · simp only [companionMat, h, ↓reduceDIte, ↓reduceIte]
    rw [Finset.sum_eq_single ⟨i.val + 1, h⟩]
    · simp
    · intro j _ hj
      have hne : j.val ≠ i.val + 1 := fun heq ↦ hj (Fin.ext heq)
      simp [hne]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  · simp only [companionMat, h, ↓reduceDIte, ↓reduceIte, neg_mul, Finset.sum_neg_distrib]

/-- For $i + k < r$, applying `companionMat P ^ k` shifts coordinate $i$ to coordinate $i + k$. -/
lemma companionMat_pow_mulVec_apply {r : ℕ} (P : Polynomial ℝ) (v : Fin r → ℝ) :
    ∀ k : ℕ, ∀ i : Fin r, (hk : i.val + k < r) →
      (companionMat P ^ k *ᵥ v) i = v ⟨i.val + k, hk⟩ := by
  intro k
  induction k with
  | zero =>
    intro i hk
    simp [pow_zero]
  | succ k ih =>
    intro i hk
    rw [pow_succ', ← Matrix.mulVec_mulVec, companionMat_mulVec_apply]
    have hlt : i.val + 1 < r := by omega
    simp only [hlt, ↓reduceDIte]
    rw [ih ⟨i.val + 1, hlt⟩ (by dsimp; omega)]
    congr 1; exact Fin.ext (by dsimp; omega)

private lemma companionMat_transpose_pow_mulVec_e0 {r : ℕ} (hr : 1 ≤ r) (P : Polynomial ℝ) :
    ∀ k : ℕ, (hk : k < r) →
      ((companionMat (r := r) P)ᵀ ^ k *ᵥ Pi.single ⟨0, hr⟩ (1 : ℝ)) =
        Pi.single ⟨k, hk⟩ (1 : ℝ) := by
  intro k
  induction k with
  | zero =>
    intro hk
    rw [pow_zero, Matrix.one_mulVec]
  | succ k ih =>
    intro hk
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih (by omega)]
    ext j
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single ⟨k, by omega⟩]
    · simp only [Matrix.transpose_apply, companionMat, Pi.single_eq_same, mul_one, hk, ↓reduceIte]
      by_cases hjk : j = ⟨k + 1, hk⟩
      · subst hjk; simp
      · have hne : j.val ≠ k + 1 := fun heq ↦ hjk (Fin.ext heq)
        simp [hne, Pi.single_eq_of_ne hjk]
    · intro i _ hi
      simp [Pi.single_eq_of_ne hi]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot

private lemma aeval_mulVec_eq_sum {r : ℕ} (M : Matrix (Fin r) (Fin r) ℝ)
    (Q : Polynomial ℝ) (v : Fin r → ℝ) :
    (Polynomial.aeval M Q) *ᵥ v =
      ∑ k ∈ Finset.range (Q.natDegree + 1), Q.coeff k • (M ^ k *ᵥ v) := by
  rw [Polynomial.aeval_eq_sum_range, Matrix.sum_mulVec]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.smul_mulVec]

/-- The characteristic polynomial of `companionMat P` equals `P` for monic `P` of degree `r ≥ 1`. -/
lemma companionMat_charpoly {r : ℕ} (hr : 1 ≤ r) {P : Polynomial ℝ}
    (hP_monic : P.Monic) (hP_deg : P.natDegree = r) :
    (companionMat (r := r) P).charpoly = P := by
  let A : Matrix (Fin r) (Fin r) ℝ := companionMat P
  let e0 : Fin r → ℝ := Pi.single ⟨0, hr⟩ 1
  have hAT_P_e0 : (Polynomial.aeval Aᵀ P) *ᵥ e0 = 0 := by
    rw [aeval_mulVec_eq_sum, hP_deg, Finset.sum_range_succ,
      show P.coeff r = 1 by rw [← hP_deg]; exact hP_monic.leadingCoeff, one_smul]
    have hpow_r : Aᵀ ^ r *ᵥ e0 = fun j ↦ -P.coeff j.val := by
      have hpow_eq : Aᵀ ^ r = Aᵀ * Aᵀ ^ (r - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hr]
      rw [hpow_eq, ← Matrix.mulVec_mulVec,
        companionMat_transpose_pow_mulVec_e0 hr P (r - 1) (by omega)]
      ext j
      rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single ⟨r - 1, by omega⟩]
      · have hnot : ¬ (r - 1 + 1 < r) := by omega
        simp [A, Matrix.transpose_apply, companionMat, hnot]
      · intro i _ hi; simp [Pi.single_eq_of_ne hi]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    rw [hpow_r]
    ext j
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    have hsum_j : ∑ k ∈ Finset.range r, P.coeff k * (Aᵀ ^ k *ᵥ e0) j = P.coeff j.val := by
      rw [Finset.sum_eq_single j.val]
      · rw [companionMat_transpose_pow_mulVec_e0 hr P j.val j.isLt]
        simp
      · intro k hk hkj
        rw [companionMat_transpose_pow_mulVec_e0 hr P k (Finset.mem_range.mp hk)]
        have hne : j ≠ ⟨k, Finset.mem_range.mp hk⟩ := fun h ↦ hkj (congrArg Fin.val h).symm
        simp [Pi.single_eq_of_ne hne]
      · intro hnot; exact absurd (Finset.mem_range.mpr j.isLt) hnot
    rw [hsum_j, add_neg_cancel]
  have hAT_P : Polynomial.aeval Aᵀ P = 0 := by
    ext i j
    have hbasis : (Polynomial.aeval Aᵀ P *ᵥ Pi.single j (1 : ℝ)) i = 0 := by
      rw [← companionMat_transpose_pow_mulVec_e0 hr P j.val j.isLt, Matrix.mulVec_mulVec]
      have hcomm : Polynomial.aeval Aᵀ P * Aᵀ ^ j.val = Aᵀ ^ j.val * Polynomial.aeval Aᵀ P := by
        calc Polynomial.aeval Aᵀ P * Aᵀ ^ j.val
            = Polynomial.aeval Aᵀ P * Polynomial.aeval Aᵀ (Polynomial.X ^ j.val) := by
              rw [map_pow, Polynomial.aeval_X]
          _ = Polynomial.aeval Aᵀ (P * Polynomial.X ^ j.val) := (map_mul _ _ _).symm
          _ = Polynomial.aeval Aᵀ (Polynomial.X ^ j.val * P) := by rw [mul_comm]
          _ = Aᵀ ^ j.val * Polynomial.aeval Aᵀ P := by rw [map_mul, map_pow, Polynomial.aeval_X]
      rw [hcomm, ← Matrix.mulVec_mulVec, hAT_P_e0, Matrix.mulVec_zero, Pi.zero_apply]
    simpa [Matrix.mulVec_single] using hbasis
  have hno_small : ∀ Q : Polynomial ℝ, Q ≠ 0 → Q.natDegree < r → Polynomial.aeval Aᵀ Q ≠ 0 := by
    intro Q hQ0 hQdeg hkill
    have hev : (Polynomial.aeval Aᵀ Q) *ᵥ e0 = 0 := by rw [hkill, Matrix.zero_mulVec]
    rw [aeval_mulVec_eq_sum] at hev
    apply hQ0
    ext k
    by_cases hk : k < Q.natDegree + 1
    · have hk_r : k < r := by omega
      have hj := congrFun hev ⟨k, hk_r⟩
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj
      rw [Finset.sum_eq_single k] at hj
      · rw [companionMat_transpose_pow_mulVec_e0 hr P k hk_r] at hj
        simpa using hj
      · intro m hm hmk
        have hm_r : m < r := by have := Finset.mem_range.mp hm; omega
        rw [companionMat_transpose_pow_mulVec_e0 hr P m hm_r]
        have hne : (⟨k, hk_r⟩ : Fin r) ≠ ⟨m, hm_r⟩ := fun h ↦ hmk (congrArg Fin.val h).symm
        simp [Pi.single_eq_of_ne hne]
      · intro hnot; exact absurd (Finset.mem_range.mpr hk) hnot
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have hmin_dvd_P : minpoly ℝ Aᵀ ∣ P := minpoly.dvd ℝ Aᵀ hAT_P
  have hmin_dvd_char : minpoly ℝ Aᵀ ∣ Aᵀ.charpoly := Matrix.minpoly_dvd_charpoly Aᵀ
  have hmin_ne : minpoly ℝ Aᵀ ≠ 0 := minpoly.ne_zero (Matrix.isIntegral Aᵀ)
  have hmin_monic : (minpoly ℝ Aᵀ).Monic := minpoly.monic (Matrix.isIntegral Aᵀ)
  have hmin_deg_ge : r ≤ (minpoly ℝ Aᵀ).natDegree := by
    by_contra hlt; push Not at hlt
    exact hno_small (minpoly ℝ Aᵀ) hmin_ne hlt (minpoly.aeval ℝ Aᵀ)
  have hP_eq : P = minpoly ℝ Aᵀ :=
    Polynomial.eq_of_monic_of_dvd_of_natDegree_le hmin_monic hP_monic hmin_dvd_P (by omega)
  have hchar_eq : Aᵀ.charpoly = minpoly ℝ Aᵀ :=
    Polynomial.eq_of_monic_of_dvd_of_natDegree_le hmin_monic (Matrix.charpoly_monic Aᵀ)
      hmin_dvd_char (by rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]; exact hmin_deg_ge)
  rw [← Matrix.charpoly_transpose, hchar_eq, hP_eq]

private lemma fromBlocks_zero₂₁_pow {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (A : Matrix α α ℝ) (B : Matrix α β ℝ) (D : Matrix β β ℝ) (m : ℕ) :
    ((Matrix.fromBlocks A B 0 D) ^ m).toBlocks₁₁ = A ^ m ∧
      ((Matrix.fromBlocks A B 0 D) ^ m).toBlocks₂₁ = 0 ∧
      ((Matrix.fromBlocks A B 0 D) ^ m).toBlocks₂₂ = D ^ m := by
  induction m with
  | zero =>
    refine ⟨?_, ?_, ?_⟩ <;> ext i j <;> simp [Matrix.toBlocks₁₁, Matrix.toBlocks₂₁,
      Matrix.toBlocks₂₂, Matrix.one_apply]
  | succ m ih =>
    obtain ⟨h11, h21, h22⟩ := ih
    have hm : (Matrix.fromBlocks A B 0 D) ^ m =
        Matrix.fromBlocks (A ^ m) (((Matrix.fromBlocks A B 0 D) ^ m).toBlocks₁₂) 0 (D ^ m) := by
      have hfb := (Matrix.fromBlocks_toBlocks ((Matrix.fromBlocks A B 0 D) ^ m)).symm
      rwa [h11, h21, h22] at hfb
    rw [pow_succ, hm, Matrix.fromBlocks_multiply]
    simp [pow_succ]

private lemma fromBlocks_zero₂₁_aeval {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (A : Matrix α α ℝ) (B : Matrix α β ℝ) (D : Matrix β β ℝ) (Q : Polynomial ℝ) :
    (Polynomial.aeval (Matrix.fromBlocks A B 0 D) Q).toBlocks₁₁ = Polynomial.aeval A Q ∧
      (Polynomial.aeval (Matrix.fromBlocks A B 0 D) Q).toBlocks₂₂ = Polynomial.aeval D Q := by
  induction Q using Polynomial.induction_on' with
  | add p q ihp ihq =>
    rw [map_add, map_add, map_add]
    constructor
    · ext i j
      change (Polynomial.aeval (Matrix.fromBlocks A B 0 D) p).toBlocks₁₁ i j +
          (Polynomial.aeval (Matrix.fromBlocks A B 0 D) q).toBlocks₁₁ i j =
        (Polynomial.aeval A p) i j + (Polynomial.aeval A q) i j
      rw [ihp.1, ihq.1]
    · ext i j
      change (Polynomial.aeval (Matrix.fromBlocks A B 0 D) p).toBlocks₂₂ i j +
          (Polynomial.aeval (Matrix.fromBlocks A B 0 D) q).toBlocks₂₂ i j =
        (Polynomial.aeval D p) i j + (Polynomial.aeval D q) i j
      rw [ihp.2, ihq.2]
  | monomial n c =>
    rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, Polynomial.aeval_monomial]
    have hpow := fromBlocks_zero₂₁_pow A B D n
    constructor
    · ext i j
      have h1 := congrFun (congrFun hpow.1 i) j
      simpa [Matrix.toBlocks₁₁, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul] using
        congrArg (c * ·) h1
    · ext i j
      have h2 := congrFun (congrFun hpow.2.2 i) j
      simpa [Matrix.toBlocks₂₂, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul] using
        congrArg (c * ·) h2

private lemma aeval_conj_orth {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (A : Matrix α α ℝ) (Q : Matrix α β ℝ) (hQtQ : Qᵀ * Q = 1) (hQQt : Q * Qᵀ = 1)
    (R : Polynomial ℝ) :
    Polynomial.aeval (Qᵀ * A * Q) R = Qᵀ * Polynomial.aeval A R * Q := by
  have hpow : ∀ k : ℕ, (Qᵀ * A * Q) ^ k = Qᵀ * A ^ k * Q := fun k ↦ by
    induction k with
    | zero => simpa using hQtQ.symm
    | succ k ih =>
      rw [pow_succ, pow_succ, ih]
      calc Qᵀ * A ^ k * Q * (Qᵀ * A * Q)
          = Qᵀ * A ^ k * (Q * Qᵀ) * A * Q := by simp only [Matrix.mul_assoc]
        _ = Qᵀ * (A ^ k * A) * Q := by rw [hQQt, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  induction R using Polynomial.induction_on' with
  | add p q ihp ihq =>
    rw [map_add, map_add, ihp, ihq, Matrix.mul_add, Matrix.add_mul]
  | monomial n c =>
    rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, hpow n,
      Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
      Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.one_mul,
      Matrix.mul_smul, Matrix.smul_mul]

/-- The Mahler measure of a nonzero integer polynomial `g` equals the absolute value of its
leading coefficient times the product of `‖z‖` over its unstable complex roots `‖z‖ > 1`. -/
lemma mahlerMeasure_int_eq_leadingCoeff_mul_prod_unstable {g : Polynomial ℤ}
    (hg : g ≠ 0) :
    (g.map (Int.castRingHom ℂ)).mahlerMeasure =
      (g.leadingCoeff.natAbs : ℝ) *
        ((((g.map (Int.castRingHom ℝ) * Polynomial.C ((g.leadingCoeff : ℝ)⁻¹)).map
            (algebraMap ℝ ℂ)).roots.filter fun z : ℂ ↦ 1 < ‖z‖).map norm).prod := by
  let gC : Polynomial ℂ := g.map (Int.castRingHom ℂ)
  have hlc_ne : (g.leadingCoeff : ℂ) ≠ 0 :=
    Int.cast_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr hg)
  have hmap_eq : (g.map (Int.castRingHom ℝ) * Polynomial.C ((g.leadingCoeff : ℝ)⁻¹)).map
      (algebraMap ℝ ℂ) = Polynomial.C ((g.leadingCoeff : ℂ)⁻¹) * gC := by
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_map, mul_comm]
    have hcomp : (algebraMap ℝ ℂ).comp (Int.castRingHom ℝ) = Int.castRingHom ℂ := by
      ext; simp
    simp [gC, hcomp]
  have hroots_eq :
      ((g.map (Int.castRingHom ℝ) * Polynomial.C ((g.leadingCoeff : ℝ)⁻¹)).map
        (algebraMap ℝ ℂ)).roots = gC.roots := by
    rw [hmap_eq, Polynomial.roots_C_mul _ (inv_ne_zero hlc_ne)]
  rw [hroots_eq, Polynomial.mahlerMeasure_eq_leadingCoeff_mul_prod_roots gC]
  have hlc_norm : ‖gC.leadingCoeff‖ = (g.leadingCoeff.natAbs : ℝ) := by
    have hlc : gC.leadingCoeff = (g.leadingCoeff : ℂ) :=
      Polynomial.leadingCoeff_map_of_injective Int.cast_injective g
    rw [hlc, Complex.norm_intCast, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  rw [hlc_norm]
  congr 1
  have hsplit : gC.roots =
      gC.roots.filter (fun z : ℂ ↦ ‖z‖ ≤ 1) + gC.roots.filter (fun z : ℂ ↦ 1 < ‖z‖) := by
    have h := (Multiset.filter_add_not (fun z : ℂ ↦ ‖z‖ ≤ 1) gC.roots).symm
    simpa only [not_le] using h
  conv_lhs => rw [hsplit, Multiset.map_add, Multiset.prod_add]
  have hcs_one : ((gC.roots.filter fun z : ℂ ↦ ‖z‖ ≤ 1).map fun a ↦ max 1 ‖a‖).prod = 1 := by
    refine Multiset.prod_eq_one fun x hx ↦ ?_
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hx
    exact max_eq_left (Multiset.mem_filter.mp hz).2
  have hu_eq : ((gC.roots.filter fun z : ℂ ↦ 1 < ‖z‖).map fun a ↦ max 1 ‖a‖) =
      (gC.roots.filter fun z : ℂ ↦ 1 < ‖z‖).map norm := by
    refine Multiset.map_congr rfl fun z hz ↦ ?_
    exact max_eq_right (Multiset.mem_filter.mp hz).2.le
  rw [hcs_one, one_mul, hu_eq]

/-- **Companion-matrix dynamical box volume bound**: for a degree-$r$ integer polynomial `g`
($r \ge 1$) with monic real normalization $P = c_r^{-1} g$ and companion matrix $A$, the
$r$-dimensional Lebesgue measure of $\{v : \max_{0 \le m < L} |(A^m v)_0| < \delta\}$ is at most
$(2 \sqrt{r} \delta)^r / \bigl(\prod_{|\lambda| > 1} |\lambda|\bigr)^{L - r}$. -/
lemma volume_companion_box_le {g : Polynomial ℤ} (hr : 1 ≤ g.natDegree)
    {L : ℕ} (hL : g.natDegree ≤ L) {δ : ℝ} (hδ : 0 < δ) :
    let r := g.natDegree
    let P : Polynomial ℝ := g.map (Int.castRingHom ℝ) * Polynomial.C ((g.leadingCoeff : ℝ)⁻¹)
    let A : Matrix (Fin r) (Fin r) ℝ := companionMat P
    let roots_u : Multiset ℂ := (P.map (algebraMap ℝ ℂ)).roots.filter fun z : ℂ ↦ 1 < ‖z‖
    (volume : Measure (Fin r → ℝ))
        {v : Fin r → ℝ | ∀ m < L, |(A ^ m *ᵥ v) ⟨0, hr⟩| < δ} ≤
      ENNReal.ofReal ((2 * Real.sqrt r * δ) ^ r / ((roots_u.map norm).prod) ^ (L - r)) := by
  intro r P A roots_u
  have hg_ne : g ≠ 0 := by intro h0; subst h0; simp at hr
  have hlc_ne : (g.leadingCoeff : ℝ) ≠ 0 :=
    Int.cast_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr hg_ne)
  have hgR_deg : (g.map (Int.castRingHom ℝ)).natDegree = r :=
    Polynomial.natDegree_map_eq_of_injective Int.cast_injective g
  have hgR_lc : (g.map (Int.castRingHom ℝ)).leadingCoeff = (g.leadingCoeff : ℝ) :=
    Polynomial.leadingCoeff_map_of_injective Int.cast_injective g
  have hP_monic : P.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hgR_lc,
      mul_inv_cancel₀ hlc_ne]
  have hP_deg : P.natDegree = r := by
    have hC_ne : Polynomial.C ((g.leadingCoeff : ℝ)⁻¹) ≠ 0 :=
      Polynomial.C_ne_zero.mpr (inv_ne_zero hlc_ne)
    have hgR_ne : g.map (Int.castRingHom ℝ) ≠ 0 := by
      intro h0
      have : (g.map (Int.castRingHom ℝ)).leadingCoeff = 0 := by rw [h0]; simp
      exact hlc_ne (hgR_lc ▸ this)
    rw [Polynomial.natDegree_mul hgR_ne hC_ne, Polynomial.natDegree_C, add_zero, hgR_deg]
  -- Step 1: Split P = P_cs * P_u over ℝ via conjugation-invariant complex root multisets
  let P_C : Polynomial ℂ := P.map (algebraMap ℝ ℂ)
  have hPC_monic : P_C.Monic := hP_monic.map _
  have hPC_conj : P_C.map (starRingEnd ℂ) = P_C := by
    simp only [P_C, Polynomial.map_map]
    congr 1; ext x; simp
  have hroots_conj : P_C.roots.map (starRingEnd ℂ) = P_C.roots := by
    rw [← (IsAlgClosed.splits P_C).roots_map (starRingEnd ℂ), hPC_conj]
  let roots_cs : Multiset ℂ := P_C.roots.filter fun z : ℂ ↦ ‖z‖ ≤ 1
  have hroots_split : P_C.roots = roots_cs + roots_u := by
    have h := (Multiset.filter_add_not (fun z : ℂ ↦ ‖z‖ ≤ 1) P_C.roots).symm
    simpa only [not_le] using h
  have hfilter_conj : ∀ (p : ℂ → Prop) [DecidablePred p],
      (∀ z, p (starRingEnd ℂ z) ↔ p z) →
      (P_C.roots.filter p).map (starRingEnd ℂ) = P_C.roots.filter p := by
    intro p _ hp
    conv_rhs => rw [← hroots_conj]
    rw [Multiset.filter_map]
    congr 1
    exact Multiset.filter_congr fun z _ ↦ (hp z).symm
  let Q_cs : Polynomial ℂ := (roots_cs.map fun z ↦ Polynomial.X - Polynomial.C z).prod
  let Q_u : Polynomial ℂ := (roots_u.map fun z ↦ Polynomial.X - Polynomial.C z).prod
  have hQ_real : ∀ (S : Multiset ℂ), S.map (starRingEnd ℂ) = S →
      ∀ k, (((S.map fun z ↦ Polynomial.X - Polynomial.C z).prod).coeff k).im = 0 := by
    intro S hS k
    have hmap : ((S.map fun z ↦ Polynomial.X - Polynomial.C z).prod).map (starRingEnd ℂ) =
        (S.map fun z ↦ Polynomial.X - Polynomial.C z).prod := by
      rw [Polynomial.map_multiset_prod, Multiset.map_map]
      have hcomp : (Polynomial.map (starRingEnd ℂ) ∘ fun z : ℂ ↦ Polynomial.X - Polynomial.C z) =
          (fun z : ℂ ↦ Polynomial.X - Polynomial.C z) ∘ starRingEnd ℂ := by
        ext z; simp
      rw [hcomp, ← Multiset.map_map, hS]
    have hck := congrArg (fun q : Polynomial ℂ ↦ q.coeff k) hmap
    rw [Polynomial.coeff_map] at hck
    exact Complex.conj_eq_iff_im.mp hck
  let P_cs : Polynomial ℝ := realPartPoly Q_cs
  let P_u : Polynomial ℝ := realPartPoly Q_u
  have hPcs_map : P_cs.map (algebraMap ℝ ℂ) = Q_cs :=
    map_realPartPoly (hQ_real roots_cs (hfilter_conj _ fun z ↦ by simp))
  have hPu_map : P_u.map (algebraMap ℝ ℂ) = Q_u :=
    map_realPartPoly (hQ_real roots_u (hfilter_conj _ fun z ↦ by simp))
  have hPC_prod : P_C = Q_cs * Q_u := by
    rw [(IsAlgClosed.splits P_C).eq_prod_roots_of_monic hPC_monic, hroots_split,
      Multiset.map_add, Multiset.prod_add]
  have hP_factor : P_cs * P_u = P := by
    apply Polynomial.map_injective (algebraMap ℝ ℂ) Complex.ofReal_injective
    rw [Polynomial.map_mul, hPcs_map, hPu_map, ← hPC_prod]
  -- Step 2: Companion charpoly and orthogonal block triangularization
  have hA_char : A.charpoly = P := companionMat_charpoly hr hP_monic hP_deg
  have hA_P : Polynomial.aeval A P = 0 := by
    rw [← hA_char]; exact Matrix.aeval_self_charpoly A
  let E := EuclideanSpace ℝ (Fin r)
  let eE : E ≃ₗ[ℝ] (Fin r → ℝ) := WithLp.linearEquiv 2 ℝ (Fin r → ℝ)
  let L_A : E →ₗ[ℝ] E := eE.symm.toLinearMap ∘ₗ A.toLin' ∘ₗ eE.toLinearMap
  have haeval_LA : ∀ R : Polynomial ℝ,
      Polynomial.aeval L_A R =
        eE.symm.toLinearMap ∘ₗ (Polynomial.aeval A R).toLin' ∘ₗ eE.toLinearMap := by
    have hpow : ∀ k : ℕ, L_A ^ k = eE.symm.toLinearMap ∘ₗ (A ^ k).toLin' ∘ₗ eE.toLinearMap := by
      intro k
      induction k with
      | zero => ext x i; simp [eE]
      | succ k ih =>
        rw [pow_succ, pow_succ, Module.End.mul_eq_comp, ih]
        ext x i
        simp [L_A, eE, Matrix.toLin'_mul, LinearMap.comp_apply]
    intro R
    induction R using Polynomial.induction_on' with
    | add p q ihp ihq =>
      rw [map_add, map_add, ihp, ihq]
      ext x i; simp [Matrix.toLin'_apply]
    | monomial n c =>
      rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, hpow n]
      ext x i
      simp [Algebra.algebraMap_eq_smul_one]
  let W : Submodule ℝ E := LinearMap.ker (Polynomial.aeval L_A P_cs)
  have hW_inv : ∀ x ∈ W, L_A x ∈ W := by
    intro x hx
    rw [LinearMap.mem_ker] at hx ⊢
    have hcomm : Polynomial.aeval L_A P_cs * L_A = L_A * Polynomial.aeval L_A P_cs := by
      calc Polynomial.aeval L_A P_cs * L_A
          = Polynomial.aeval L_A P_cs * Polynomial.aeval L_A Polynomial.X := by
            rw [Polynomial.aeval_X]
        _ = Polynomial.aeval L_A (P_cs * Polynomial.X) := (map_mul _ _ _).symm
        _ = Polynomial.aeval L_A (Polynomial.X * P_cs) := by rw [mul_comm]
        _ = L_A * Polynomial.aeval L_A P_cs := by rw [map_mul, Polynomial.aeval_X]
    change (Polynomial.aeval L_A P_cs * L_A) x = 0
    rw [hcomm]; change L_A ((Polynomial.aeval L_A P_cs) x) = 0; rw [hx, map_zero]
  let k₁ : ℕ := Module.finrank ℝ W
  let k₂ : ℕ := Module.finrank ℝ Wᗮ
  have hk_sum : k₁ + k₂ = r := by
    have h := Submodule.finrank_add_finrank_orthogonal W
    simpa [k₁, k₂, E, finrank_euclideanSpace_fin] using h
  let b₁ := stdOrthonormalBasis ℝ W
  let b₂ := stdOrthonormalBasis ℝ Wᗮ
  let Q : Matrix (Fin r) (Fin k₁ ⊕ Fin k₂) ℝ := fun i s ↦
    match s with
    | Sum.inl a => (b₁ a : E).ofLp i
    | Sum.inr b => (b₂ b : E).ofLp i
  have hinner_eq : ∀ u v : E, ∑ i : Fin r, u.ofLp i * v.ofLp i = inner ℝ u v := fun u v ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, mul_comm]
  have hQtQ : Qᵀ * Q = 1 := by
    ext s₁ s₂
    rw [Matrix.mul_apply]
    cases s₁ with
    | inl a₁ =>
      cases s₂ with
      | inl a₂ =>
        change ∑ i : Fin r, (b₁ a₁ : E).ofLp i * (b₁ a₂ : E).ofLp i =
          (1 : Matrix (Fin k₁ ⊕ Fin k₂) _ ℝ) (Sum.inl a₁) (Sum.inl a₂)
        rw [hinner_eq, ← Submodule.coe_inner, orthonormal_iff_ite.mp b₁.orthonormal a₁ a₂]
        simp [Matrix.one_apply]
      | inr b₂' =>
        change ∑ i : Fin r, (b₁ a₁ : E).ofLp i * (b₂ b₂' : E).ofLp i =
          (1 : Matrix (Fin k₁ ⊕ Fin k₂) _ ℝ) (Sum.inl a₁) (Sum.inr b₂')
        rw [hinner_eq, Submodule.inner_right_of_mem_orthogonal (b₁ a₁).2 (b₂ b₂').2]
        simp
    | inr b₁' =>
      cases s₂ with
      | inl a₂ =>
        change ∑ i : Fin r, (b₂ b₁' : E).ofLp i * (b₁ a₂ : E).ofLp i =
          (1 : Matrix (Fin k₁ ⊕ Fin k₂) _ ℝ) (Sum.inr b₁') (Sum.inl a₂)
        rw [hinner_eq, Submodule.inner_left_of_mem_orthogonal (b₁ a₂).2 (b₂ b₁').2]
        simp
      | inr b₂' =>
        change ∑ i : Fin r, (b₂ b₁' : E).ofLp i * (b₂ b₂' : E).ofLp i =
          (1 : Matrix (Fin k₁ ⊕ Fin k₂) _ ℝ) (Sum.inr b₁') (Sum.inr b₂')
        rw [hinner_eq, ← Submodule.coe_inner, orthonormal_iff_ite.mp b₂.orthonormal b₁' b₂']
        simp [Matrix.one_apply]
  let e : Fin k₁ ⊕ Fin k₂ ≃ Fin r := finSumFinEquiv.trans (finCongr hk_sum)
  let Q₀ : Matrix (Fin r) (Fin r) ℝ := Q.submatrix id e.symm
  have hQ₀tQ₀ : Q₀ᵀ * Q₀ = 1 := by
    ext i j
    rw [Matrix.mul_apply]
    have h := congrFun (congrFun hQtQ (e.symm i)) (e.symm j)
    rw [Matrix.mul_apply] at h
    simpa [Q₀, Matrix.one_apply] using h
  have hQ₀_det_sq : Q₀.det * Q₀.det = 1 := by
    have h := congrArg Matrix.det hQ₀tQ₀
    rwa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
  have hQ₀_abs_det : |Q₀.det| = 1 := by
    have hsq : |Q₀.det| ^ 2 = 1 := by rw [sq_abs, sq]; exact hQ₀_det_sq
    nlinarith [abs_nonneg Q₀.det]
  have hQ₀_unit : IsUnit Q₀.det := isUnit_iff_ne_zero.mpr fun h0 ↦ by
    rw [h0, zero_mul] at hQ₀_det_sq; norm_num at hQ₀_det_sq
  have hQ₀Q₀t : Q₀ * Q₀ᵀ = 1 := by
    have hinv : Q₀ᵀ = Q₀⁻¹ := by
      calc Q₀ᵀ = Q₀ᵀ * (Q₀ * Q₀⁻¹) := by rw [Matrix.mul_nonsing_inv Q₀ hQ₀_unit, Matrix.mul_one]
        _ = (Q₀ᵀ * Q₀) * Q₀⁻¹ := by rw [Matrix.mul_assoc]
        _ = Q₀⁻¹ := by rw [hQ₀tQ₀, Matrix.one_mul]
    rw [hinv, Matrix.mul_nonsing_inv Q₀ hQ₀_unit]
  have hQQt : Q * Qᵀ = 1 := by
    ext i j
    rw [Matrix.mul_apply, ← Equiv.sum_comp e.symm]
    have h := congrFun (congrFun hQ₀Q₀t i) j
    rw [Matrix.mul_apply] at h
    simpa [Q₀] using h
  let T : Matrix (Fin k₁ ⊕ Fin k₂) (Fin k₁ ⊕ Fin k₂) ℝ := Qᵀ * A * Q
  have hT₂₁ : T.toBlocks₂₁ = 0 := by
    ext b a
    change (Qᵀ * A * Q) (Sum.inr b) (Sum.inl a) = 0
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    have hmv : ∀ i : Fin r, (A * Q) i (Sum.inl a) = (L_A (b₁ a : E)).ofLp i := fun i ↦ by
      rw [Matrix.mul_apply]; rfl
    simp_rw [Matrix.transpose_apply, hmv]
    change ∑ i : Fin r, (b₂ b : E).ofLp i * (L_A (b₁ a : E)).ofLp i = 0
    rw [hinner_eq]
    exact Submodule.inner_left_of_mem_orthogonal (hW_inv (b₁ a : E) (b₁ a).2) (b₂ b).2
  let T_cs : Matrix (Fin k₁) (Fin k₁) ℝ := T.toBlocks₁₁
  let B : Matrix (Fin k₁) (Fin k₂) ℝ := T.toBlocks₁₂
  let T_u : Matrix (Fin k₂) (Fin k₂) ℝ := T.toBlocks₂₂
  have hT_blocks : T = Matrix.fromBlocks T_cs B 0 T_u := by
    rw [← hT₂₁]; exact (Matrix.fromBlocks_toBlocks T).symm
  -- Step 3: Identify (T_u.charpoly.map ofReal).roots = roots_u and |T_u.det| = prod_u |λ|
  have hT_char : T.charpoly = P := by
    have hre : Matrix.reindex e e T = Q₀ᵀ * A * Q₀ := by
      ext i j
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, T, Q₀, Matrix.mul_assoc]
      rw [Matrix.mul_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      simp [Matrix.mul_apply]
    rw [← Matrix.charpoly_reindex e T, hre, Matrix.mul_assoc, Matrix.charpoly_mul_comm,
      Matrix.mul_assoc, hQ₀Q₀t, Matrix.mul_one, hA_char]
  have hchar_prod : T_cs.charpoly * T_u.charpoly = P := by
    rw [← Matrix.charpoly_fromBlocks_zero₂₁ T_cs B T_u, ← hT_blocks, hT_char]
  have hTcs_kill : Polynomial.aeval T_cs P_cs = 0 := by
    have h1 := (fromBlocks_zero₂₁_aeval T_cs B T_u P_cs).1
    rw [← hT_blocks, aeval_conj_orth A Q hQtQ hQQt P_cs] at h1
    rw [← h1]
    ext a₁ a₂
    change (Qᵀ * Polynomial.aeval A P_cs * Q) (Sum.inl a₁) (Sum.inl a₂) = 0
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    have hmv : ∀ i : Fin r, (Polynomial.aeval A P_cs * Q) i (Sum.inl a₂) =
        ((Polynomial.aeval L_A P_cs) (b₁ a₂ : E)).ofLp i := fun i ↦ by
      rw [haeval_LA P_cs, Matrix.mul_apply]; rfl
    simp_rw [Matrix.transpose_apply, hmv]
    have hker : (Polynomial.aeval L_A P_cs) (b₁ a₂ : E) = 0 := (b₁ a₂).2
    simp [hker]
  have hTu_kill : Polynomial.aeval T_u P_u = 0 := by
    have h1 := (fromBlocks_zero₂₁_aeval T_cs B T_u P_u).2
    rw [← hT_blocks, aeval_conj_orth A Q hQtQ hQQt P_u] at h1
    rw [← h1]
    ext b₁' b₂'
    change (Qᵀ * Polynomial.aeval A P_u * Q) (Sum.inr b₁') (Sum.inr b₂') = 0
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    have hmv : ∀ i : Fin r, (Polynomial.aeval A P_u * Q) i (Sum.inr b₂') =
        ((Polynomial.aeval L_A P_u) (b₂ b₂' : E)).ofLp i := fun i ↦ by
      rw [haeval_LA P_u, Matrix.mul_apply]; rfl
    simp_rw [Matrix.transpose_apply, hmv]
    change ∑ i : Fin r, (b₂ b₁' : E).ofLp i * ((Polynomial.aeval L_A P_u) (b₂ b₂' : E)).ofLp i = 0
    rw [hinner_eq]
    have hmemW : (Polynomial.aeval L_A P_u) (b₂ b₂' : E) ∈ W := by
      rw [LinearMap.mem_ker]
      change ((Polynomial.aeval L_A P_cs) * (Polynomial.aeval L_A P_u)) (b₂ b₂' : E) = 0
      rw [← map_mul, hP_factor, haeval_LA P, hA_P]
      simp
    exact Submodule.inner_left_of_mem_orthogonal hmemW (b₂ b₁').2
  -- Eigenvalue localization over ℂ
  have heig_mem : ∀ {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ) (R : Polynomial ℝ) (S : Multiset ℂ),
      Polynomial.aeval M R = 0 →
      R.map (algebraMap ℝ ℂ) = (S.map fun z ↦ Polynomial.X - Polynomial.C z).prod →
      ∀ z ∈ (M.charpoly.map (algebraMap ℝ ℂ)).roots, z ∈ S := by
    intro k M R S hkill hmap z hz
    let MC : Matrix (Fin k) (Fin k) ℂ := M.map (algebraMap ℝ ℂ)
    have hMC_char : MC.charpoly = M.charpoly.map (algebraMap ℝ ℂ) :=
      Matrix.charpoly_map M (algebraMap ℝ ℂ)
    have hev0 : MC.charpoly.eval z = 0 := by
      rw [hMC_char]; exact (Polynomial.mem_roots (Polynomial.Monic.ne_zero
        ((Matrix.charpoly_monic M).map _))).mp hz
    rw [Matrix.eval_charpoly] at hev0
    obtain ⟨v, hv_ne, hv_eq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hev0
    have hMv : MC *ᵥ v = z • v := by
      have hsub : (Matrix.scalar (Fin k) z *ᵥ v) - (MC *ᵥ v) = 0 := by
        simpa [Matrix.sub_mulVec] using hv_eq
      have hsc : Matrix.scalar (Fin k) z *ᵥ v = z • v := by
        ext i; simp [Matrix.scalar_apply, Matrix.mulVec_diagonal]
      rw [hsc, sub_eq_zero] at hsub
      exact hsub.symm
    have hMpow : ∀ n : ℕ, MC ^ n *ᵥ v = z ^ n • v := fun n ↦ by
      induction n with
      | zero => rw [pow_zero, pow_zero, Matrix.one_mulVec, one_smul]
      | succ n ih =>
        rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hMv, smul_smul,
          mul_comm, pow_succ']
    have haev_map : ∀ R' : Polynomial ℝ,
        Polynomial.aeval MC (R'.map (algebraMap ℝ ℂ)) =
          (Polynomial.aeval M R').map (algebraMap ℝ ℂ) := by
      intro R'
      induction R' using Polynomial.induction_on' with
      | add p q ihp ihq =>
        rw [Polynomial.map_add, map_add, map_add, ihp, ihq]
        ext i j; simp
      | monomial n c =>
        rw [Polynomial.map_monomial, Polynomial.aeval_monomial, Polynomial.aeval_monomial]
        have hmpow : MC ^ n = (M ^ n).map (algebraMap ℝ ℂ) := by
          induction n with
          | zero =>
            ext i j
            by_cases hij : i = j <;> simp [hij]
          | succ n ihn =>
            rw [pow_succ, pow_succ, ihn]
            ext i j; simp [MC, Matrix.mul_apply]
        rw [hmpow]
        ext i j
        simp [Algebra.algebraMap_eq_smul_one]
    have haev_MC : Polynomial.aeval MC (R.map (algebraMap ℝ ℂ)) = 0 := by
      rw [haev_map R, hkill, Matrix.map_zero (algebraMap ℝ ℂ) (map_zero _)]
    have hev_aeval : ∀ Q : Polynomial ℂ, (Polynomial.aeval MC Q) *ᵥ v = Q.eval z • v := by
      intro Q
      induction Q using Polynomial.induction_on' with
      | add p q ihp ihq =>
        rw [map_add, Matrix.add_mulVec, Polynomial.eval_add, add_smul, ihp, ihq]
      | monomial n c =>
        rw [Polynomial.aeval_monomial, Polynomial.eval_monomial, Algebra.algebraMap_eq_smul_one,
          Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mulVec, hMpow n, smul_smul]
    have hev_R : (R.map (algebraMap ℝ ℂ)).eval z • v = 0 := by
      rw [← hev_aeval, haev_MC, Matrix.zero_mulVec]
    have hRz0 : (R.map (algebraMap ℝ ℂ)).eval z = 0 := (smul_eq_zero.mp hev_R).resolve_right hv_ne
    have hprod_ne : (S.map fun w ↦ Polynomial.X - Polynomial.C w).prod ≠ 0 :=
      (Polynomial.monic_multiset_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _).ne_zero
    rw [hmap] at hRz0
    have hmem : z ∈ ((S.map fun w ↦ Polynomial.X - Polynomial.C w).prod).roots :=
      (Polynomial.mem_roots hprod_ne).mpr hRz0
    rwa [Polynomial.roots_multiset_prod_X_sub_C] at hmem
  have hTcs_roots_cs : ∀ z ∈ (T_cs.charpoly.map (algebraMap ℝ ℂ)).roots, ‖z‖ ≤ 1 := fun z hz ↦
    (Multiset.mem_filter.mp (heig_mem T_cs P_cs roots_cs hTcs_kill hPcs_map z hz)).2
  have hTu_roots_u : ∀ z ∈ (T_u.charpoly.map (algebraMap ℝ ℂ)).roots, 1 < ‖z‖ := fun z hz ↦
    (Multiset.mem_filter.mp (heig_mem T_u P_u roots_u hTu_kill hPu_map z hz)).2
  have hroots_add :
      (T_cs.charpoly.map (algebraMap ℝ ℂ)).roots + (T_u.charpoly.map (algebraMap ℝ ℂ)).roots =
        roots_cs + roots_u := by
    rw [← hroots_split, show P_C = P.map (algebraMap ℝ ℂ) from rfl, ← hchar_prod,
      Polynomial.map_mul, Polynomial.roots_mul]
    exact mul_ne_zero ((Matrix.charpoly_monic T_cs).map _).ne_zero
      ((Matrix.charpoly_monic T_u).map _).ne_zero
  have hTu_roots_eq : (T_u.charpoly.map (algebraMap ℝ ℂ)).roots = roots_u := by
    have hfilt := congrArg (Multiset.filter fun z : ℂ ↦ 1 < ‖z‖) hroots_add
    rw [Multiset.filter_add, Multiset.filter_add] at hfilt
    have h1 : (T_cs.charpoly.map (algebraMap ℝ ℂ)).roots.filter (fun z : ℂ ↦ 1 < ‖z‖) = 0 :=
      Multiset.filter_eq_nil.mpr fun z hz ↦ not_lt_of_ge (hTcs_roots_cs z hz)
    have h2 : (T_u.charpoly.map (algebraMap ℝ ℂ)).roots.filter (fun z : ℂ ↦ 1 < ‖z‖) =
        (T_u.charpoly.map (algebraMap ℝ ℂ)).roots :=
      Multiset.filter_eq_self.mpr hTu_roots_u
    have h3 : roots_cs.filter (fun z : ℂ ↦ 1 < ‖z‖) = 0 :=
      Multiset.filter_eq_nil.mpr fun z hz ↦ not_lt_of_ge (Multiset.mem_filter.mp hz).2
    have h4 : roots_u.filter (fun z : ℂ ↦ 1 < ‖z‖) = roots_u :=
      Multiset.filter_eq_self.mpr fun z hz ↦ (Multiset.mem_filter.mp hz).2
    simpa [h1, h2, h3, h4] using hfilt
  have hTu_abs_det : |T_u.det| = (roots_u.map norm).prod := by
    have hdetC : (T_u.det : ℂ) = (-1 : ℂ) ^ k₂ * (T_u.charpoly.map (algebraMap ℝ ℂ)).coeff 0 := by
      have h := Matrix.det_eq_sign_charpoly_coeff T_u
      rw [Fintype.card_fin] at h
      have hC := congrArg (algebraMap ℝ ℂ) h
      simpa [Polynomial.coeff_map] using hC
    have hsplit_Tu : T_u.charpoly.map (algebraMap ℝ ℂ) =
        (roots_u.map fun z ↦ Polynomial.X - Polynomial.C z).prod := by
      rw [← hTu_roots_eq]
      exact (IsAlgClosed.splits _).eq_prod_roots_of_monic ((Matrix.charpoly_monic T_u).map _)
    have hcoeff0 : (T_u.charpoly.map (algebraMap ℝ ℂ)).coeff 0 = (roots_u.map fun z ↦ -z).prod := by
      rw [Polynomial.coeff_zero_eq_eval_zero, hsplit_Tu, Polynomial.eval_multiset_prod,
        Multiset.map_map]
      congr 1; ext z; simp
    rw [hcoeff0] at hdetC
    calc |T_u.det|
        = ‖(T_u.det : ℂ)‖ := (Complex.norm_real T_u.det).symm
      _ = ‖(-1 : ℂ) ^ k₂ * (roots_u.map fun z ↦ -z).prod‖ := by rw [hdetC]
      _ = ‖(roots_u.map fun z ↦ -z).prod‖ := by simp
      _ = ((roots_u.map fun z ↦ -z).map norm).prod := norm_multiset_prod_complex _
      _ = (roots_u.map norm).prod := by rw [Multiset.map_map]; congr 1; ext z; simp
  have hprod_pos : 0 < (roots_u.map norm).prod := by
    refine Multiset.prod_pos fun x hx ↦ ?_
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hx
    exact lt_trans zero_lt_one (Multiset.mem_filter.mp hz).2
  -- Step 4: Linear compression M_lin maps B_L into [-√r * δ, √r * δ]^r
  let M_block : Matrix (Fin k₁ ⊕ Fin k₂) (Fin k₁ ⊕ Fin k₂) ℝ :=
    Matrix.fromBlocks (1 : Matrix (Fin k₁) (Fin k₁) ℝ) 0 0 (T_u ^ (L - r))
  let M_lin : Matrix (Fin r) (Fin r) ℝ := (M_block * Qᵀ).submatrix e.symm id
  have hM_lin_det : |M_lin.det| = ((roots_u.map norm).prod) ^ (L - r) := by
    have hre : M_lin = (Matrix.reindex e e M_block) * Q₀ᵀ := by
      ext i j
      simp only [M_lin, Matrix.submatrix_apply, Matrix.reindex_apply, Q₀, Matrix.mul_apply,
        Matrix.transpose_apply, id_eq]
      rw [← Equiv.sum_comp e.symm]
    rw [hre, Matrix.det_mul, Matrix.det_transpose, Matrix.det_reindex_self,
      Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul, Matrix.det_pow,
      abs_mul, abs_pow, hTu_abs_det, hQ₀_abs_det, mul_one]
  have hM_lin_det_ne : M_lin.det ≠ 0 := fun h0 ↦ by
    rw [h0, abs_zero] at hM_lin_det
    exact (pow_pos hprod_pos (L - r)).ne hM_lin_det
  let B_L : Set (Fin r → ℝ) := {v : Fin r → ℝ | ∀ m < L, |(A ^ m *ᵥ v) ⟨0, hr⟩| < δ}
  let cube : Set (Fin r → ℝ) :=
    Set.pi Set.univ fun _ : Fin r ↦ Set.Icc (-(Real.sqrt r * δ)) (Real.sqrt r * δ)
  have horth_coord : ∀ x : Fin r → ℝ, (∀ i : Fin r, |x i| < δ) →
      ∀ s : Fin k₁ ⊕ Fin k₂, |(Qᵀ *ᵥ x) s| ≤ Real.sqrt r * δ := by
    intro x hx s
    have hnorm_sq : ∑ s' : Fin k₁ ⊕ Fin k₂, ((Qᵀ *ᵥ x) s') ^ 2 = ∑ i : Fin r, (x i) ^ 2 := by
      have h1 : (Qᵀ *ᵥ x) ⬝ᵥ (Qᵀ *ᵥ x) = x ⬝ᵥ x := by
        rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_mulVec, hQQt,
          Matrix.one_mulVec]
      simpa only [dotProduct, sq] using h1
    have hle_sum : ((Qᵀ *ᵥ x) s) ^ 2 ≤ ∑ i : Fin r, (x i) ^ 2 := by
      rw [← hnorm_sq]
      exact Finset.single_le_sum (fun s' _ ↦ sq_nonneg _) (Finset.mem_univ s)
    have hsum_le : ∑ i : Fin r, (x i) ^ 2 ≤ (r : ℝ) * δ ^ 2 := by
      calc ∑ i : Fin r, (x i) ^ 2
          ≤ ∑ _i : Fin r, δ ^ 2 := Finset.sum_le_sum fun i _ ↦ by
            rw [← sq_abs (x i)]; exact sq_le_sq' (by linarith [hx i, abs_nonneg (x i)]) (hx i).le
        _ = (r : ℝ) * δ ^ 2 := by simp
    have hsq_le : ((Qᵀ *ᵥ x) s) ^ 2 ≤ (Real.sqrt r * δ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg r)]
      exact hle_sum.trans hsum_le
    have hrt := Real.sqrt_le_sqrt hsq_le
    rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (by positivity)] at hrt
  have hBL_sub : B_L ⊆ M_lin.toLin' ⁻¹' cube := by
    intro v hv
    simp only [Set.mem_preimage, Matrix.toLin'_apply, cube, Set.mem_pi, Set.mem_univ,
      Set.mem_Icc, true_implies]
    intro i
    rw [← abs_le]
    have hv_small : ∀ j : Fin r, |v j| < δ := fun j ↦ by
      have h0 := hv j.val (lt_of_lt_of_le j.isLt hL)
      have hj0 : (⟨0, hr⟩ : Fin r).val + j.val < r := by simp
      rw [companionMat_pow_mulVec_apply P v j.val ⟨0, hr⟩ hj0] at h0
      simpa using h0
    let w : Fin r → ℝ := A ^ (L - r) *ᵥ v
    have hw_small : ∀ j : Fin r, |w j| < δ := fun j ↦ by
      have h0 := hv (j.val + (L - r)) (by omega)
      rw [pow_add, ← Matrix.mulVec_mulVec] at h0
      have hj0 : (⟨0, hr⟩ : Fin r).val + j.val < r := by simp
      rw [companionMat_pow_mulVec_apply P w j.val ⟨0, hr⟩ hj0] at h0
      simpa using h0
    have hM_val : (M_lin *ᵥ v) i = (M_block *ᵥ (Qᵀ *ᵥ v)) (e.symm i) := by
      change ((M_block * Qᵀ) *ᵥ v) (e.symm i) = _
      rw [← Matrix.mulVec_mulVec]
    rw [hM_val]
    cases hs : e.symm i with
    | inl a =>
      have h1 : (M_block *ᵥ (Qᵀ *ᵥ v)) (Sum.inl a) = (Qᵀ *ᵥ v) (Sum.inl a) := by
        rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
        have hzero : ∑ b : Fin k₂, M_block (Sum.inl a) (Sum.inr b) * (Qᵀ *ᵥ v) (Sum.inr b) = 0 :=
          Finset.sum_eq_zero fun b _ ↦ by simp [M_block]
        rw [hzero, add_zero, Finset.sum_eq_single a]
        · simp [M_block]
        · intro a' _ ha'; simp [M_block, ha'.symm]
        · intro hnot; exact absurd (Finset.mem_univ a) hnot
      rw [h1]
      exact horth_coord v hv_small (Sum.inl a)
    | inr b =>
      have hpow_T : T ^ (L - r) = Qᵀ * A ^ (L - r) * Q := by
        have := aeval_conj_orth A Q hQtQ hQQt (Polynomial.X ^ (L - r))
        simpa [T] using this
      have h21_0 := (fromBlocks_zero₂₁_pow T_cs B T_u (L - r)).2.1
      have h22_eq := (fromBlocks_zero₂₁_pow T_cs B T_u (L - r)).2.2
      have h2 : (M_block *ᵥ (Qᵀ *ᵥ v)) (Sum.inr b) = (Qᵀ *ᵥ w) (Sum.inr b) := by
        have hL1 : (M_block *ᵥ (Qᵀ *ᵥ v)) (Sum.inr b) =
            ∑ b' : Fin k₂, (T_u ^ (L - r)) b b' * (Qᵀ *ᵥ v) (Sum.inr b') := by
          rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
          have hzero : ∑ a : Fin k₁, M_block (Sum.inr b) (Sum.inl a) * (Qᵀ *ᵥ v) (Sum.inl a) =
              0 := Finset.sum_eq_zero fun a _ ↦ by simp [M_block]
          rw [hzero, zero_add]
          rfl
        have hR1 : (T ^ (L - r) *ᵥ (Qᵀ *ᵥ v)) (Sum.inr b) = (Qᵀ *ᵥ w) (Sum.inr b) := by
          have hprod : T ^ (L - r) * Qᵀ = Qᵀ * A ^ (L - r) := by
            rw [hpow_T, Matrix.mul_assoc, hQQt, Matrix.mul_one]
          rw [Matrix.mulVec_mulVec, hprod, ← Matrix.mulVec_mulVec]
        have hzero2 : ∑ a : Fin k₁, (T ^ (L - r)) (Sum.inr b) (Sum.inl a) *
            (Qᵀ *ᵥ v) (Sum.inl a) = 0 := by
          refine Finset.sum_eq_zero fun a _ ↦ ?_
          have hba : (T ^ (L - r)) (Sum.inr b) (Sum.inl a) = 0 := by
            rw [hT_blocks]
            exact congrFun (congrFun h21_0 b) a
          rw [hba, zero_mul]
        rw [← hR1, hL1]
        symm
        rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, hzero2, zero_add]
        refine Finset.sum_congr rfl fun b' _ ↦ ?_
        have hbb : (T ^ (L - r)) (Sum.inr b) (Sum.inr b') = (T_u ^ (L - r)) b b' := by
          rw [hT_blocks]; exact congrFun (congrFun h22_eq b) b'
        rw [hbb]
      rw [h2]
      exact horth_coord w hw_small (Sum.inr b)
  have hdet_lin : LinearMap.det M_lin.toLin' = M_lin.det := LinearMap.det_toLin' M_lin
  have hvol_pre := Measure.addHaar_preimage_linearMap (volume : Measure (Fin r → ℝ))
    (f := M_lin.toLin') (by rwa [hdet_lin]) cube
  have hvol_cube : (volume : Measure (Fin r → ℝ)) cube =
      ENNReal.ofReal ((2 * Real.sqrt r * δ) ^ r) := by
    rw [volume_pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Real.volume_Icc]
    have hsub : Real.sqrt r * δ - -(Real.sqrt r * δ) = 2 * Real.sqrt r * δ := by ring
    rw [hsub, ENNReal.ofReal_pow (by positivity)]
  calc (volume : Measure (Fin r → ℝ)) B_L
      ≤ (volume : Measure (Fin r → ℝ)) (M_lin.toLin' ⁻¹' cube) := measure_mono hBL_sub
    _ = ENNReal.ofReal |(M_lin.det)⁻¹| * ENNReal.ofReal ((2 * Real.sqrt r * δ) ^ r) := by
        rw [hvol_pre, hdet_lin, hvol_cube]
    _ = ENNReal.ofReal ((2 * Real.sqrt r * δ) ^ r / ((roots_u.map norm).prod) ^ (L - r)) := by
        rw [abs_inv, hM_lin_det, ← ENNReal.ofReal_mul (by positivity), inv_mul_eq_div]

end PaperLib.Dynamics.TopologicalEntropy
