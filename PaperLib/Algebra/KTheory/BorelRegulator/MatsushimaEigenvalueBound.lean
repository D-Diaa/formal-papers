/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.KTheory.BorelRegulator.CartanCurvatureSpectrum

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Matsushima–Bochner Operators, Casimir Spectrum, and Borel Curvature Thresholds

Following Y. Matsushima (*Osaka Math. J.* **14** (1962), 1–20) and A. Borel (*Ann. Sci. Éc. Norm.
Supér.* (4) **7** (1974), 235–272, §7 and Table 1), this module builds on
`CartanCurvatureSpectrum` to establish:

* `realCompactAd`, `realCasimirForm`, `realCurvatureSq_eq_casimir`: the compact-isotropy Casimir
  quadratic form $\langle C_{\mathfrak{so}(N)} \alpha, \alpha \rangle$ and the exact
  curvature-to-Casimir identity on $\Lambda^q \mathfrak{p}_{\mathbb{R}}^*$.
* `realCurvatureInteraction`, `realMatsushimaOp`, `realMatsushimaForm`,
  `complexCurvatureInteraction`, `complexMatsushimaOp`, `complexMatsushimaForm`: the
  Matsushima–Bochner operators $R_q$ and quadratic forms $Q_q(\xi) = \langle R_q \xi, \xi \rangle$
  on $\Lambda^q \mathfrak{p}^* \otimes \mathfrak{p}^*$.
* `realCurvatureInteraction_one_ge`, `complexCurvatureInteraction_one_ge`,
  `realCurvatureInteraction_ge`, `complexCurvatureInteraction_ge`: exact sum-of-squares and
  slot-sliced lower bounds $\langle T_q \xi, \xi \rangle \ge -2 q \|\xi\|^2$.
* `realMatsushimaForm_ge`, `complexMatsushimaForm_ge`, `borelThresholdReal`,
  `matsushimaThresholdReal`, `borelThresholdComplex`,
  `realMatsushimaForm_pos_of_four_mul_lt`, `complexMatsushimaForm_pos_of_two_mul_lt`: the explicit
  Matsushima–Borel eigenvalue lower bounds and strict positivity thresholds.
-/

public noncomputable section

open Matrix
open PaperLib.Algebra.KTheory.BorelRegulator.CartanCurvatureSpectrum
open scoped BigOperators ComplexConjugate Matrix

namespace PaperLib.Algebra.KTheory.BorelRegulator.MatsushimaEigenvalueBound

/-! ### 1. Compact-Isotropy Casimir Form and Curvature-to-Casimir Identity -/

section CasimirSpectrum

/-- Linear adjoint action `ad_U(X) = [U, X]` of `U ∈ 𝔰𝔬(N)` on `RealCartanTangent N`
(`\label{def:br-meb-casimir}`). -/
def realCompactAd {N : ℕ} (U : Matrix (Fin N) (Fin N) ℝ) (hU : Uᵀ = -U) :
    RealCartanTangent N →ₗ[ℝ] RealCartanTangent N where
  toFun X :=
    { mat := matBracket U X.mat
      isSymm := by
        change (matBracket U X.mat)ᵀ = matBracket U X.mat
        rw [transpose_matBracket, hU, X.isSymm.eq, matBracket_neg_left, neg_neg]
      trace_zero := trace_matBracket U X.mat }
  map_add' X Y := RealCartanTangent.ext (by
    change matBracket U (X.mat + Y.mat) = matBracket U X.mat + matBracket U Y.mat
    exact matBracket_add_right U X.mat Y.mat)
  map_smul' r X := RealCartanTangent.ext (by
    change matBracket U (r • X.mat) = r • matBracket U X.mat
    exact matBracket_smul_right r U X.mat)

private lemma skewElem_transpose {N : ℕ} (p r : Fin N) :
    (Matrix.single p r (1 : ℝ) - Matrix.single r p (1 : ℝ))ᵀ =
      -(Matrix.single p r (1 : ℝ) - Matrix.single r p (1 : ℝ)) := by
  ext i j
  simp only [Matrix.transpose_apply, Matrix.neg_apply, Matrix.sub_apply, Matrix.single_apply,
    neg_sub]
  congr 1 <;> exact if_congr and_comm rfl rfl

/-- Compact-isotropy Casimir quadratic form $\langle C_{\mathfrak{so}(N)} \alpha, \alpha \rangle$
on $\Lambda^q \mathfrak{p}_{\mathbb{R}}^*$ (`\label{def:br-meb-casimir}`). -/
def realCasimirForm (N q : ℕ)
    (α : AlternatingMap ℝ (RealCartanTangent N) ℝ (Fin q)) : ℝ :=
  (1 / 4 : ℝ) * ∑ p : Fin N, ∑ r : Fin N,
    altFormNormSq (RealCartanTangent N) q
      (altMapDeriv q (realCompactAd (Matrix.single p r 1 - Matrix.single r p 1)
        (skewElem_transpose p r)) α)

/-- **Exact Curvature-to-Casimir Identity** on $\Lambda^q \mathfrak{p}_{\mathbb{R}}^*$:
$\sum_{k, i} \|R(b_k, b_i) \cdot \alpha\|_{\Lambda^q}^2 = (N + 2)
\langle C_{\mathfrak{so}(N)} \alpha, \alpha \rangle$ (`\label{thm:br-meb-casimir}`). -/
theorem realCurvatureSq_eq_casimir (N q : ℕ)
    (α : AlternatingMap ℝ (RealCartanTangent N) ℝ (Fin q)) :
    ∑ k : Fin (Module.finrank ℝ (RealCartanTangent N)),
      ∑ i : Fin (Module.finrank ℝ (RealCartanTangent N)),
        altFormNormSq (RealCartanTangent N) q
          (altMapDeriv q (realCurvatureLin
            (stdOrthonormalBasis ℝ (RealCartanTangent N) k)
            (stdOrthonormalBasis ℝ (RealCartanTangent N) i)) α) =
      ((N : ℝ) + 2) * realCasimirForm N q α := by
  let b := stdOrthonormalBasis ℝ (RealCartanTangent N)
  let U : Fin N → Fin N → Matrix (Fin N) (Fin N) ℝ :=
    fun p r ↦ Matrix.single p r 1 - Matrix.single r p 1
  let D : Fin N → Fin N → AlternatingMap ℝ (RealCartanTangent N) ℝ (Fin q) :=
    fun p r ↦ altMapDeriv q (realCompactAd (U p r) (skewElem_transpose p r)) α
  have hcurv_eq : ∀ k i (v : Fin q → RealCartanTangent N),
      altMapDeriv q (realCurvatureLin (b k) (b i)) α v =
        -(1 / 2 : ℝ) * ∑ p, ∑ r, matBracket (b k).mat (b i).mat p r * D p r v := by
    intro k i v
    have hskew : (matBracket (b k).mat (b i).mat)ᵀ = -matBracket (b k).mat (b i).mat := by
      rw [transpose_matBracket, (b k).isSymm.eq, (b i).isSymm.eq]
    have hA_eq : matBracket (b k).mat (b i).mat =
        (1 / 2 : ℝ) • ∑ p, ∑ r, matBracket (b k).mat (b i).mat p r • U p r := by
      ext a c
      have hac : matBracket (b k).mat (b i).mat c a = -matBracket (b k).mat (b i).mat a c := by
        simpa [Matrix.transpose_apply, Matrix.neg_apply] using congrFun (congrFun hskew a) c
      simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, U, Matrix.sub_apply,
        Matrix.single_apply, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero]
      have hs1 := sum_ite_pair a c fun p r ↦ matBracket (b k).mat (b i).mat p r
      have hs2 : ∑ p, ∑ r, (if r = a ∧ p = c then matBracket (b k).mat (b i).mat p r else 0) =
          matBracket (b k).mat (b i).mat c a := by
        rw [Finset.sum_comm]; exact sum_ite_pair a c fun r p ↦ matBracket (b k).mat (b i).mat p r
      rw [hs1, hs2, hac]; ring
    have hR : ∀ Z : RealCartanTangent N,
        realCurvatureLin (b k) (b i) Z =
          -(1 / 2 : ℝ) • ∑ p, ∑ r, matBracket (b k).mat (b i).mat p r •
            realCompactAd (U p r) (skewElem_transpose p r) Z := fun Z ↦ RealCartanTangent.ext (by
      have hmap : (∑ p, ∑ r, matBracket (b k).mat (b i).mat p r •
          realCompactAd (U p r) (skewElem_transpose p r) Z).mat =
          ∑ p, ∑ r, matBracket (b k).mat (b i).mat p r • matBracket (U p r) Z.mat := by
        change RealCartanTangent.toMatrixLinearMap N _ = _
        simp [map_sum, realCompactAd]
      change -matBracket (matBracket (b k).mat (b i).mat) Z.mat =
        (-(1 / 2 : ℝ)) • (∑ p, ∑ r, matBracket (b k).mat (b i).mat p r •
          realCompactAd (U p r) (skewElem_transpose p r) Z).mat
      rw [hmap]; conv_lhs => rw [hA_eq]
      rw [matBracket_smul_left, matBracket_sum_left]
      simp_rw [matBracket_sum_left, matBracket_smul_left]
      rw [neg_smul])
    simp only [altMapDeriv_apply, hR, D]
    simp only [AlternatingMap.map_update_smul, AlternatingMap.map_update_sum, smul_eq_mul,
      Finset.mul_sum, neg_mul, mul_neg, Finset.sum_neg_distrib, neg_neg]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p _ ↦ ?_; rw [Finset.sum_comm]
  have hpol : ∀ p r p' r' : Fin N,
      ∑ k, ∑ i, matBracket (b k).mat (b i).mat p r * matBracket (b k).mat (b i).mat p' r' =
        ((N : ℝ) + 2) * (1 / 4 : ℝ) * Matrix.trace ((U p r)ᵀ * U p' r') := by
    intro p r p' r'
    have hpair : ∀ (k i : Fin (Module.finrank ℝ (RealCartanTangent N))) (a c : Fin N),
        matBracket (b k).mat (b i).mat a c =
          (1 / 2 : ℝ) *
            inner ℝ (realCompactAd (U a c) (skewElem_transpose a c) (b i)) (b k) := by
      intro k i a c; rw [realCartan_inner_eq]
      change _ = (1 / 2 : ℝ) * Matrix.trace (matBracket (U a c) (b i).mat * (b k).mat)
      rw [trace_matBracket_mul]
      have hsk : (matBracket (b i).mat (b k).mat)ᵀ = -matBracket (b i).mat (b k).mat := by
        rw [transpose_matBracket, (b i).isSymm.eq, (b k).isSymm.eq]
      have hca : matBracket (b i).mat (b k).mat c a = -matBracket (b i).mat (b k).mat a c := by
        simpa [Matrix.transpose_apply, Matrix.neg_apply] using congrFun (congrFun hsk a) c
      have htr : Matrix.trace (U a c * matBracket (b i).mat (b k).mat) =
          matBracket (b i).mat (b k).mat c a - matBracket (b i).mat (b k).mat a c := by
        rw [Matrix.sub_mul, Matrix.trace_sub]
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply,
          ite_mul, one_mul, zero_mul]
        rw [sum_ite_pair' a c fun x y ↦ matBracket (b i).mat (b k).mat y x,
          sum_ite_pair' c a fun x y ↦ matBracket (b i).mat (b k).mat y x]
      rw [htr, hca, matBracket_antisymm (b i).mat (b k).mat, Matrix.neg_apply]; ring
    have hbil : ∀ A B : Matrix (Fin N) (Fin N) ℝ, Aᵀ = -A → Bᵀ = -B →
        ∑ k, Matrix.trace ((matBracket A (b k).mat)ᵀ * matBracket B (b k).mat) =
          ((N : ℝ) + 2) * Matrix.trace (Aᵀ * B) := fun A B hA hB ↦ by
      have h1 := realCompactTrace_eq N (A + B) (by rw [Matrix.transpose_add, hA, hB, neg_add])
      have h2 := realCompactTrace_eq N A hA; have h3 := realCompactTrace_eq N B hB
      change ∑ k, Matrix.trace ((matBracket (A + B) (b k).mat)ᵀ *
        matBracket (A + B) (b k).mat) = _ at h1
      change ∑ k, Matrix.trace ((matBracket A (b k).mat)ᵀ * matBracket A (b k).mat) = _ at h2
      change ∑ k, Matrix.trace ((matBracket B (b k).mat)ᵀ * matBracket B (b k).mat) = _ at h3
      have hsym : ∀ M₁ M₂ : Matrix (Fin N) (Fin N) ℝ,
          Matrix.trace (M₁ᵀ * M₂) = Matrix.trace (M₂ᵀ * M₁) := fun M₁ M₂ ↦ by
        rw [← Matrix.trace_transpose (M₁ᵀ * M₂), Matrix.transpose_mul,
          Matrix.transpose_transpose]
      have hexp : ∀ k,
          Matrix.trace ((matBracket (A + B) (b k).mat)ᵀ * matBracket (A + B) (b k).mat) =
          Matrix.trace ((matBracket A (b k).mat)ᵀ * matBracket A (b k).mat) +
          Matrix.trace ((matBracket B (b k).mat)ᵀ * matBracket B (b k).mat) +
          2 * Matrix.trace ((matBracket A (b k).mat)ᵀ * matBracket B (b k).mat) := fun k ↦ by
        have hl : matBracket (A + B) (b k).mat =
            matBracket A (b k).mat + matBracket B (b k).mat :=
          matBracket_add_left A B (b k).mat
        rw [hl, Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
          Matrix.trace_add, Matrix.trace_add, Matrix.trace_add, hsym (matBracket B _)]; ring
      simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum] at h1
      rw [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.trace_add,
        Matrix.trace_add, Matrix.trace_add, hsym B A] at h1; linarith
    calc
      ∑ k, ∑ i, matBracket (b k).mat (b i).mat p r * matBracket (b k).mat (b i).mat p' r'
          = (1 / 4 : ℝ) * ∑ i, ∑ k,
              inner ℝ (realCompactAd (U p r) (skewElem_transpose p r) (b i)) (b k) *
              inner ℝ (b k) (realCompactAd (U p' r') (skewElem_transpose p' r') (b i)) := by
            rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by
              rw [hpair k i p r, hpair k i p' r',
                real_inner_comm (b k) (realCompactAd (U p' r') (skewElem_transpose p' r') (b i))]
              ring
      _ = (1 / 4 : ℝ) * ∑ i,
            Matrix.trace ((matBracket (U p r) (b i).mat)ᵀ * matBracket (U p' r') (b i).mat) := by
            congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [b.sum_inner_mul_inner, realCartan_inner_eq]
            change Matrix.trace (matBracket (U p r) (b i).mat *
              matBracket (U p' r') (b i).mat) = _
            have hs := (realCompactAd (U p r) (skewElem_transpose p r) (b i)).isSymm.eq
            change (matBracket (U p r) (b i).mat)ᵀ = matBracket (U p r) (b i).mat at hs; rw [hs]
      _ = ((N : ℝ) + 2) * (1 / 4 : ℝ) * Matrix.trace ((U p r)ᵀ * U p' r') := by
            rw [hbil (U p r) (U p' r') (skewElem_transpose p r) (skewElem_transpose p' r')]; ring
  have htr_U : ∀ p r p' r' : Fin N, Matrix.trace ((U p r)ᵀ * U p' r') =
      (if p = p' ∧ r = r' then (2 : ℝ) else 0) -
        (if p = r' ∧ r = p' then (2 : ℝ) else 0) := by
    intro p r p' r'
    let δ : Fin N → Fin N → ℝ := fun a c ↦ if a = c then 1 else 0
    have hs : ∀ a b₁ c d : Fin N,
        Matrix.trace ((Matrix.single a b₁ (1 : ℝ))ᵀ * Matrix.single c d (1 : ℝ)) =
          δ a c * δ b₁ d := fun a b₁ c d ↦ by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.single_apply, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_comm]
      rw [sum_ite_pair' c d fun y x ↦ if a = y ∧ b₁ = x then (1 : ℝ) else 0]
      by_cases h1 : a = c <;> by_cases h2 : b₁ = d <;> simp [δ, h1, h2]
    have h2 : ∀ a b₁ c d : Fin N,
        (if a = c ∧ b₁ = d then (2 : ℝ) else 0) = 2 * (δ a c * δ b₁ d) :=
      fun a b₁ c d ↦ by
        by_cases h1 : a = c <;> by_cases h2 : b₁ = d <;> simp [δ, h1, h2]
    dsimp only [U]
    rw [Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.trace_sub,
      Matrix.trace_sub, Matrix.trace_sub, hs, hs, hs, hs, h2, h2]
    ring
  have hanti_D : ∀ p r v, D r p v = -D p r v := fun p r v ↦ by
    have hUrp : ∀ Z : RealCartanTangent N,
        realCompactAd (U r p) (skewElem_transpose r p) Z =
          -realCompactAd (U p r) (skewElem_transpose p r) Z := fun Z ↦ RealCartanTangent.ext (by
      change matBracket (U r p) Z.mat = -matBracket (U p r) Z.mat
      rw [show U r p = -U p r by simp [U], matBracket_neg_left])
    simp only [D, altMapDeriv_apply, hUrp, AlternatingMap.map_update_neg, Finset.sum_neg_distrib,
      neg_neg]
  change ∑ k, ∑ i, altFormNormSq (RealCartanTangent N) q
    (altMapDeriv q (realCurvatureLin (b k) (b i)) α) = _
  simp only [altFormNormSq_eq_sum, hcurv_eq]
  have h1 : ∀ k i (J : Fin q → Fin (Module.finrank ℝ (RealCartanTangent N))),
      (-(1 / 2 : ℝ) * ∑ p, ∑ r, matBracket (b k).mat (b i).mat p r * D p r (b ∘ J)) *
      (-(1 / 2 : ℝ) * ∑ p', ∑ r', matBracket (b k).mat (b i).mat p' r' * D p' r' (b ∘ J)) =
      (1 / 4 : ℝ) * ∑ p, ∑ r, ∑ p', ∑ r',
        (matBracket (b k).mat (b i).mat p r * matBracket (b k).mat (b i).mat p' r') *
        (D p r (b ∘ J) * D p' r' (b ∘ J)) := fun k i J ↦ by
    simp only [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun r _ ↦
      Finset.sum_congr rfl fun p' _ ↦ Finset.sum_congr rfl fun r' _ ↦ by ring
  simp_rw [show stdOrthonormalBasis ℝ (RealCartanTangent N) = b from rfl, h1]
  rw [sum_comm_2_1 (fun k i J ↦ (1 / 4 : ℝ) * ∑ p, ∑ r, ∑ p', ∑ r',
    (matBracket (b k).mat (b i).mat p r * matBracket (b k).mat (b i).mat p' r') *
    (D p r (b ∘ J) * D p' r' (b ∘ J)))]
  have hJ : ∀ J : Fin q → Fin (Module.finrank ℝ (RealCartanTangent N)),
      ∑ k, ∑ i, (1 / 4 : ℝ) * ∑ p, ∑ r, ∑ p', ∑ r',
        (matBracket (b k).mat (b i).mat p r * matBracket (b k).mat (b i).mat p' r') *
        (D p r (b ∘ J) * D p' r' (b ∘ J)) =
      ((N : ℝ) + 2) *
        ((1 / 4 : ℝ) * ∑ p, ∑ r, D p r (b ∘ J) * D p r (b ∘ J)) := fun J ↦ by
    simp only [← Finset.mul_sum]; rw [sum_comm_2_4]
    have hin : ∀ p r : Fin N, ∑ p', ∑ r', ∑ k, ∑ i,
        (matBracket (b k).mat (b i).mat p r * matBracket (b k).mat (b i).mat p' r') *
        (D p r (b ∘ J) * D p' r' (b ∘ J)) =
        ((N : ℝ) + 2) * (D p r (b ∘ J) * D p r (b ∘ J)) := fun p r ↦ by
      simp_rw [← Finset.sum_mul, hpol, htr_U]
      simp only [mul_sub, sub_mul, Finset.sum_sub_distrib, mul_ite, ite_mul, mul_zero, zero_mul]
      have s1 : ∑ p', ∑ r', (if p = p' ∧ r = r' then
          ((N : ℝ) + 2) * (1 / 4 : ℝ) * 2 * (D p r (b ∘ J) * D p' r' (b ∘ J)) else 0) =
          ((N : ℝ) + 2) * (1 / 2 : ℝ) * (D p r (b ∘ J) * D p r (b ∘ J)) := by
        rw [sum_ite_pair' p r fun p' r' ↦
          ((N : ℝ) + 2) * (1 / 4 : ℝ) * 2 * (D p r (b ∘ J) * D p' r' (b ∘ J))]
        ring
      have s2 : ∑ p', ∑ r', (if p = r' ∧ r = p' then
          ((N : ℝ) + 2) * (1 / 4 : ℝ) * 2 * (D p r (b ∘ J) * D p' r' (b ∘ J)) else 0) =
          -((N : ℝ) + 2) * (1 / 2 : ℝ) * (D p r (b ∘ J) * D p r (b ∘ J)) := by
        rw [Finset.sum_comm, sum_ite_pair' p r fun r' p' ↦
          ((N : ℝ) + 2) * (1 / 4 : ℝ) * 2 * (D p r (b ∘ J) * D p' r' (b ∘ J)),
          hanti_D p r (b ∘ J)]
        ring
      rw [s1, s2]; ring
    simp_rw [hin, ← Finset.mul_sum]; ring
  simp_rw [hJ, ← Finset.mul_sum]
  unfold realCasimirForm
  simp only [altFormNormSq_eq_sum]
  congr 1; congr 1
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_comm

end CasimirSpectrum

/-! ### 2. Matsushima–Bochner Operators and Quadratic Forms -/

section MatsushimaOperators

private lemma altMap_add_apply {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {q : ℕ} (α β : AlternatingMap ℝ V ℝ (Fin q)) (v : Fin q → V) :
    (α + β) v = α v + β v := rfl

private lemma altMap_smul_apply {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {q : ℕ} (c : ℝ) (α : AlternatingMap ℝ V ℝ (Fin q)) (v : Fin q → V) :
    (c • α) v = c * α v := rfl

/-- Matsushima–Bochner curvature interaction form $\langle T_q^{\mathbb{R}} \xi, \xi \rangle$
(`\label{def:br-meb-matsushima}`). -/
@[expose] def realCurvatureInteraction (N q : ℕ)
    (ξ : RealCartanTangent N →ₗ[ℝ] AlternatingMap ℝ (RealCartanTangent N) ℝ (Fin q)) :
    ℝ :=
  ∑ k, ∑ i, altFormInner (RealCartanTangent N) q
    (altMapDeriv q (realCurvatureLin (stdOrthonormalBasis ℝ (RealCartanTangent N) k)
      (stdOrthonormalBasis ℝ (RealCartanTangent N) i))
      (ξ (stdOrthonormalBasis ℝ (RealCartanTangent N) k)))
    (ξ (stdOrthonormalBasis ℝ (RealCartanTangent N) i))

/-- Matsushima–Bochner operator $R_q^{\mathbb{R}}$ on
$\Lambda^q \mathfrak{p}_{\mathbb{R}}^* \otimes \mathfrak{p}_{\mathbb{R}}^*$
(`\label{def:br-meb-matsushima}`). -/
@[expose] def realMatsushimaOp (N q : ℕ)
    (ξ : RealCartanTangent N →ₗ[ℝ] AlternatingMap ℝ (RealCartanTangent N) ℝ (Fin q)) :
    RealCartanTangent N →ₗ[ℝ] AlternatingMap ℝ (RealCartanTangent N) ℝ (Fin q) where
  toFun X := (((N : ℝ) + 2) / 2) • ξ X + ∑ k,
    altMapDeriv q (realCurvatureLin (stdOrthonormalBasis ℝ (RealCartanTangent N) k) X)
      (ξ (stdOrthonormalBasis ℝ (RealCartanTangent N) k))
  map_add' X Y := by
    have ha : ∀ k Z,
        realCurvatureLin (stdOrthonormalBasis ℝ (RealCartanTangent N) k) (X + Y) Z =
          realCurvatureLin (stdOrthonormalBasis ℝ (RealCartanTangent N) k) X Z +
          realCurvatureLin (stdOrthonormalBasis ℝ (RealCartanTangent N) k) Y Z := fun k Z ↦
      RealCartanTangent.ext (by
        change -matBracket (matBracket _ (X.mat + Y.mat)) Z.mat =
          -matBracket (matBracket _ X.mat) Z.mat + -matBracket (matBracket _ Y.mat) Z.mat
        rw [matBracket_add_right, matBracket_add_left, neg_add])
    ext v
    simp only [altMap_add_apply, altMap_smul_apply, map_add, altMap_sum_apply, altMapDeriv_apply,
      ha, AlternatingMap.map_update_add, Finset.sum_add_distrib, neg_add]; ring
  map_smul' r X := by
    have hs : ∀ k Z,
        realCurvatureLin (stdOrthonormalBasis ℝ (RealCartanTangent N) k) (r • X) Z =
          r • realCurvatureLin (stdOrthonormalBasis ℝ (RealCartanTangent N) k) X Z :=
      fun k Z ↦ RealCartanTangent.ext (by
        change -matBracket (matBracket _ (r • X.mat)) Z.mat =
          r • (-matBracket (matBracket _ X.mat) Z.mat)
        rw [matBracket_smul_right, matBracket_smul_left, smul_neg])
    ext v
    simp only [RingHom.id_apply, altMap_add_apply, altMap_smul_apply, map_smul,
      altMap_sum_apply, altMapDeriv_apply, hs, AlternatingMap.map_update_smul, smul_eq_mul,
      ← Finset.mul_sum, ← mul_neg]; ring

/-- **Matsushima–Bochner quadratic form** $Q_q^{\mathbb{R}}(\xi) = \langle R_q^{\mathbb{R}} \xi,
\xi \rangle$ (`\label{def:br-meb-matsushima}`). -/
@[expose] def realMatsushimaForm (N q : ℕ)
    (ξ : RealCartanTangent N →ₗ[ℝ] AlternatingMap ℝ (RealCartanTangent N) ℝ (Fin q)) :
    ℝ :=
  covFormInner (RealCartanTangent N) q (realMatsushimaOp N q ξ) ξ

theorem realMatsushimaForm_eq (N q : ℕ)
    (ξ : RealCartanTangent N →ₗ[ℝ] AlternatingMap ℝ (RealCartanTangent N) ℝ (Fin q)) :
    realMatsushimaForm N q ξ =
      (((N : ℝ) + 2) / 2) * covFormNormSq (RealCartanTangent N) q ξ +
        realCurvatureInteraction N q ξ := by
  simp only [realMatsushimaForm, covFormInner_eq_sum, covFormNormSq_eq_sum, altFormNormSq_eq_sum,
    realMatsushimaOp, LinearMap.coe_mk, AddHom.coe_mk, altFormInner_eq_sum, altMap_add_apply,
    altMap_smul_apply, altMap_sum_apply, add_mul, Finset.sum_add_distrib, Finset.sum_mul,
    realCurvatureInteraction]
  congr 1
  · simp only [mul_assoc, ← Finset.mul_sum]
  · conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
    rw [Finset.sum_comm]

@[simp]
theorem realCurvatureInteraction_zero (N q : ℕ) : realCurvatureInteraction N q 0 = 0 := by
  simp [realCurvatureInteraction, altFormInner_eq_sum, altMapDeriv_apply]

@[simp]
theorem realMatsushimaForm_zero (N q : ℕ) : realMatsushimaForm N q 0 = 0 := by
  simp [realMatsushimaForm_eq]

/-- Matsushima–Bochner curvature interaction form $\langle T_q^{\mathbb{C}} \xi, \xi \rangle$
(`\label{def:br-meb-matsushima}`). -/
@[expose] def complexCurvatureInteraction (N q : ℕ)
    (ξ : ComplexCartanTangent N →ₗ[ℝ]
      AlternatingMap ℝ (ComplexCartanTangent N) ℝ (Fin q)) : ℝ :=
  ∑ k, ∑ i, altFormInner (ComplexCartanTangent N) q
    (altMapDeriv q (complexCurvatureLin (stdOrthonormalBasis ℝ (ComplexCartanTangent N) k)
      (stdOrthonormalBasis ℝ (ComplexCartanTangent N) i))
      (ξ (stdOrthonormalBasis ℝ (ComplexCartanTangent N) k)))
    (ξ (stdOrthonormalBasis ℝ (ComplexCartanTangent N) i))

/-- Matsushima–Bochner operator $R_q^{\mathbb{C}}$ on
$\Lambda^q \mathfrak{p}_{\mathbb{C}}^* \otimes \mathfrak{p}_{\mathbb{C}}^*$
(`\label{def:br-meb-matsushima}`). -/
@[expose] def complexMatsushimaOp (N q : ℕ)
    (ξ : ComplexCartanTangent N →ₗ[ℝ]
      AlternatingMap ℝ (ComplexCartanTangent N) ℝ (Fin q)) :
    ComplexCartanTangent N →ₗ[ℝ] AlternatingMap ℝ (ComplexCartanTangent N) ℝ (Fin q) where
  toFun X := (N : ℝ) • ξ X + ∑ k,
    altMapDeriv q (complexCurvatureLin (stdOrthonormalBasis ℝ (ComplexCartanTangent N) k) X)
      (ξ (stdOrthonormalBasis ℝ (ComplexCartanTangent N) k))
  map_add' X Y := by
    have ha : ∀ k Z,
        complexCurvatureLin (stdOrthonormalBasis ℝ (ComplexCartanTangent N) k) (X + Y) Z =
          complexCurvatureLin (stdOrthonormalBasis ℝ (ComplexCartanTangent N) k) X Z +
          complexCurvatureLin (stdOrthonormalBasis ℝ (ComplexCartanTangent N) k) Y Z :=
      fun k Z ↦ ComplexCartanTangent.ext (by
        change -matBracket (matBracket _ (X.mat + Y.mat)) Z.mat =
          -matBracket (matBracket _ X.mat) Z.mat + -matBracket (matBracket _ Y.mat) Z.mat
        rw [matBracket_add_right, matBracket_add_left, neg_add])
    ext v
    simp only [altMap_add_apply, altMap_smul_apply, map_add, altMap_sum_apply, altMapDeriv_apply,
      ha, AlternatingMap.map_update_add, Finset.sum_add_distrib, neg_add]; ring
  map_smul' r X := by
    have hs : ∀ k Z,
        complexCurvatureLin (stdOrthonormalBasis ℝ (ComplexCartanTangent N) k) (r • X) Z =
          r • complexCurvatureLin (stdOrthonormalBasis ℝ (ComplexCartanTangent N) k) X Z :=
      fun k Z ↦ ComplexCartanTangent.ext (by
        change -matBracket (matBracket _ ((r : ℂ) • X.mat)) Z.mat =
          (r : ℂ) • (-matBracket (matBracket _ X.mat) Z.mat)
        rw [matBracket_smul_right, matBracket_smul_left, smul_neg])
    ext v
    simp only [RingHom.id_apply, altMap_add_apply, altMap_smul_apply, map_smul,
      altMap_sum_apply, altMapDeriv_apply, hs, AlternatingMap.map_update_smul, smul_eq_mul,
      ← Finset.mul_sum, ← mul_neg]; ring

/-- **Matsushima–Bochner quadratic form** $Q_q^{\mathbb{C}}(\xi) = \langle R_q^{\mathbb{C}} \xi,
\xi \rangle$ (`\label{def:br-meb-matsushima}`). -/
@[expose] def complexMatsushimaForm (N q : ℕ)
    (ξ : ComplexCartanTangent N →ₗ[ℝ]
      AlternatingMap ℝ (ComplexCartanTangent N) ℝ (Fin q)) : ℝ :=
  covFormInner (ComplexCartanTangent N) q (complexMatsushimaOp N q ξ) ξ

theorem complexMatsushimaForm_eq (N q : ℕ)
    (ξ : ComplexCartanTangent N →ₗ[ℝ]
      AlternatingMap ℝ (ComplexCartanTangent N) ℝ (Fin q)) :
    complexMatsushimaForm N q ξ =
      (N : ℝ) * covFormNormSq (ComplexCartanTangent N) q ξ +
        complexCurvatureInteraction N q ξ := by
  simp only [complexMatsushimaForm, covFormInner_eq_sum, covFormNormSq_eq_sum,
    altFormNormSq_eq_sum, complexMatsushimaOp, LinearMap.coe_mk, AddHom.coe_mk,
    altFormInner_eq_sum, altMap_add_apply, altMap_smul_apply, altMap_sum_apply, add_mul,
    Finset.sum_add_distrib, Finset.sum_mul, complexCurvatureInteraction]
  congr 1
  · simp only [mul_assoc, ← Finset.mul_sum]
  · conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
    rw [Finset.sum_comm]

@[simp]
theorem complexCurvatureInteraction_zero (N q : ℕ) : complexCurvatureInteraction N q 0 = 0 := by
  simp [complexCurvatureInteraction, altFormInner_eq_sum, altMapDeriv_apply]

@[simp]
theorem complexMatsushimaForm_zero (N q : ℕ) : complexMatsushimaForm N q 0 = 0 := by
  simp [complexMatsushimaForm_eq]

end MatsushimaOperators

/-! ### 3. Sum-of-Squares Proofs and Matsushima–Borel Eigenvalue Lower Bounds -/

/-- Riesz representative of a `1`-form covariant tensor `ξ : V →ₗ[ℝ] Λ¹ V*`. -/
@[expose] def oneFormRep {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (ξ : V →ₗ[ℝ] AlternatingMap ℝ V ℝ (Fin 1)) (X : V) : V :=
  ∑ j, ξ X (fun _ ↦ stdOrthonormalBasis ℝ V j) • stdOrthonormalBasis ℝ V j

theorem oneFormRep_inner {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (ξ : V →ₗ[ℝ] AlternatingMap ℝ V ℝ (Fin 1)) (X Y : V) :
    inner ℝ (oneFormRep ξ X) Y = ξ X (fun _ ↦ Y) := by
  let b := stdOrthonormalBasis ℝ V
  have hY : (fun _ : Fin 1 ↦ Y) = fun _ ↦ ∑ j ∈ Finset.univ, inner ℝ (b j) Y • b j :=
    funext fun _ ↦ (b.sum_repr' Y).symm
  change inner ℝ (oneFormRep ξ X) Y = (ξ X).toMultilinearMap (fun _ ↦ Y)
  rw [hY, (ξ X).toMultilinearMap.map_sum_finset]
  let e1 : (Fin 1 → Fin (Module.finrank ℝ V)) ≃ Fin (Module.finrank ℝ V) :=
    Equiv.funUnique (Fin 1) _
  rw [show Fintype.piFinset (fun _ : Fin 1 ↦ (Finset.univ : Finset _)) = Finset.univ by
    ext; simp, ← e1.symm.sum_comp]
  simp only [oneFormRep, sum_inner, real_inner_smul_left]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  change ξ X (fun _ ↦ b j) * inner ℝ (b j) Y = ξ X (fun _ ↦ inner ℝ (b j) Y • b j)
  rw [AlternatingMap.map_smul_univ, Fin.prod_univ_one, smul_eq_mul, mul_comm]

theorem covFormNormSq_one_eq_rep {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (ξ : V →ₗ[ℝ] AlternatingMap ℝ V ℝ (Fin 1)) :
    covFormNormSq V 1 ξ =
      ∑ k, inner ℝ (oneFormRep ξ (stdOrthonormalBasis ℝ V k))
        (oneFormRep ξ (stdOrthonormalBasis ℝ V k)) := by
  let b := stdOrthonormalBasis ℝ V
  let e1 : (Fin 1 → Fin (Module.finrank ℝ V)) ≃ Fin (Module.finrank ℝ V) :=
    Equiv.funUnique (Fin 1) _
  simp only [covFormNormSq_eq_sum, altFormNormSq_eq_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← e1.symm.sum_comp, ← b.sum_inner_mul_inner]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h1 : b ∘ e1.symm j = fun _ ↦ b j := by ext s; simp [e1]
  rw [h1, real_inner_comm (oneFormRep ξ _) (b j), oneFormRep_inner]

theorem curvInteraction_one_eq_rep {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (R : V → V → V →ₗ[ℝ] V)
    (ξ : V →ₗ[ℝ] AlternatingMap ℝ V ℝ (Fin 1)) :
    ∑ k, ∑ i, altFormInner V 1 (altMapDeriv 1 (R (stdOrthonormalBasis ℝ V k)
        (stdOrthonormalBasis ℝ V i)) (ξ (stdOrthonormalBasis ℝ V k)))
        (ξ (stdOrthonormalBasis ℝ V i)) =
      -∑ k, ∑ i, inner ℝ (oneFormRep ξ (stdOrthonormalBasis ℝ V k))
        (R (stdOrthonormalBasis ℝ V k) (stdOrthonormalBasis ℝ V i)
          (oneFormRep ξ (stdOrthonormalBasis ℝ V i))) := by
  let b := stdOrthonormalBasis ℝ V
  let e1 : (Fin 1 → Fin (Module.finrank ℝ V)) ≃ Fin (Module.finrank ℝ V) :=
    Equiv.funUnique (Fin 1) _
  change ∑ k, ∑ i, altFormInner V 1 (altMapDeriv 1 (R (b k) (b i)) (ξ (b k))) (ξ (b i)) =
    -∑ k, ∑ i, inner ℝ (oneFormRep ξ (b k)) (R (b k) (b i) (oneFormRep ξ (b i)))
  simp only [altFormInner_eq_sum, altMapDeriv_apply, Fin.sum_univ_one, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← e1.symm.sum_comp]
  have ht : ∀ j,
      (-ξ (b k) (Function.update (b ∘ e1.symm j) 0 (R (b k) (b i) ((b ∘ e1.symm j) 0)))) *
      ξ (b i) (b ∘ e1.symm j) =
      -(inner ℝ (oneFormRep ξ (b k)) (R (b k) (b i) (b j)) *
        inner ℝ (b j) (oneFormRep ξ (b i))) := fun j ↦ by
    have h1 : b ∘ e1.symm j = fun _ ↦ b j := by ext s; simp [e1]
    have h2 : Function.update (b ∘ e1.symm j) 0 (R (b k) (b i) ((b ∘ e1.symm j) 0)) =
        fun _ ↦ R (b k) (b i) (b j) := by
      ext s; obtain rfl : s = 0 := Subsingleton.elim s 0; simp [e1]
    rw [h2, h1, ← oneFormRep_inner ξ (b k), real_inner_comm (oneFormRep ξ _) (b j),
      oneFormRep_inner ξ (b i), neg_mul]
  rw [Finset.sum_congr rfl (fun j _ ↦ ht j), Finset.sum_neg_distrib]; congr 1
  conv_rhs => rw [← b.sum_repr' (oneFormRep ξ (b i))]
  rw [map_sum, inner_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, real_inner_smul_right, mul_comm]

/-- **Degree-1 Exact Sum-of-Squares Lower Bound** on $\mathrm{SL}_N(\mathbb{R})/\mathrm{SO}(N)$:
$\langle T_1^{\mathbb{R}} \xi, \xi \rangle \ge -2 \|\xi\|^2$ (`\label{thm:br-meb-sos}`). -/
theorem realCurvatureInteraction_one_ge (N : ℕ)
    (ξ : RealCartanTangent N →ₗ[ℝ] AlternatingMap ℝ (RealCartanTangent N) ℝ (Fin 1)) :
    realCurvatureInteraction N 1 ξ ≥ -2 * covFormNormSq (RealCartanTangent N) 1 ξ := by
  let b := stdOrthonormalBasis ℝ (RealCartanTangent N)
  let Φ := oneFormRep ξ
  let T : Fin N → Fin N → Fin N → Fin N → ℝ :=
    fun p q r s ↦ ∑ k, (b k).mat p q * (Φ (b k)).mat r s
  have hTs1 : ∀ p q r s, T q p r s = T p q r s := fun p q r s ↦
    Finset.sum_congr rfl fun k _ ↦ by
      have h : (b k).mat q p = (b k).mat p q := by
        simpa [Matrix.transpose_apply] using congrFun (congrFun (b k).isSymm.eq p) q
      rw [h]
  have hTs2 : ∀ p q r s, T p q s r = T p q r s := fun p q r s ↦
    Finset.sum_congr rfl fun k _ ↦ by
      have h : (Φ (b k)).mat s r = (Φ (b k)).mat r s := by
        simpa [Matrix.transpose_apply] using congrFun (congrFun (Φ (b k)).isSymm.eq r) s
      rw [h]
  have hTnorm :
      ∑ p, ∑ q, ∑ r, ∑ s, (T p q r s) ^ 2 = covFormNormSq (RealCartanTangent N) 1 ξ := by
    rw [covFormNormSq_one_eq_rep]
    have h1 : ∑ p, ∑ q, ∑ r, ∑ s, (T p q r s) ^ 2 =
        ∑ k, ∑ l, (∑ p, ∑ q, (b k).mat p q * (b l).mat p q) *
          (∑ r, ∑ s, (Φ (b k)).mat r s * (Φ (b l)).mat r s) := by
      calc ∑ p, ∑ q, ∑ r, ∑ s, (T p q r s) ^ 2
          = ∑ p, ∑ q, ∑ r, ∑ s, ∑ k, ∑ l,
              ((b k).mat p q * (b l).mat p q) * ((Φ (b k)).mat r s * (Φ (b l)).mat r s) :=
            Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦
              Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ by
                dsimp only [T]; rw [sq, Finset.sum_mul]
                refine Finset.sum_congr rfl fun k _ ↦ ?_
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ ↦ by ring
        _ = ∑ k, ∑ l, ∑ p, ∑ q, ∑ r, ∑ s,
              ((b k).mat p q * (b l).mat p q) * ((Φ (b k)).mat r s * (Φ (b l)).mat r s) :=
            (sum_comm_2_4 _).symm
        _ = _ := Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by
            simp only [← Finset.mul_sum, ← Finset.sum_mul]
    rw [h1]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hkl : ∀ l, (∑ p, ∑ q, (b k).mat p q * (b l).mat p q) =
        if k = l then (1 : ℝ) else 0 := by
      intro l; rw [← realTraceInner_eq_sum, ← realCartan_inner_eq]
      by_cases h : k = l
      · subst h; simp [b.orthonormal.1]
      · simp [h, b.orthonormal.2 h]
    simp_rw [hkl, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      ← realTraceInner_eq_sum, ← realCartan_inner_eq]; rfl
  have hcurv_tr : realCurvatureInteraction N 1 ξ =
      -∑ k, ∑ i, Matrix.trace (matBracket (Φ (b k)).mat (Φ (b i)).mat *
        matBracket (b k).mat (b i).mat) := by
    change ∑ k, ∑ i, altFormInner _ 1 (altMapDeriv 1 (realCurvatureLin (b k) (b i)) (ξ (b k)))
      (ξ (b i)) = _
    rw [curvInteraction_one_eq_rep]
    congr 1; refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [real_inner_comm, show realCurvatureLin (b k) (b i) (Φ (b i)) =
      realCurvature (b k) (b i) (Φ (b i)) from rfl, realCurvature_inner_eq,
      matBracket_antisymm (Φ (b i)).mat (Φ (b k)).mat, Matrix.mul_neg, Matrix.trace_neg, neg_neg,
      Matrix.trace_mul_comm]
  have hcurv_T : realCurvatureInteraction N 1 ξ =
      2 * ∑ a, ∑ b', ∑ c, ∑ d, T a d a c * T b' d b' c -
      2 * ∑ a, ∑ b', ∑ c, ∑ d, T b' d a c * T a d b' c := by
    rw [hcurv_tr]
    have hexp : ∀ k i,
        Matrix.trace (matBracket (Φ (b k)).mat (Φ (b i)).mat * matBracket (b k).mat (b i).mat) =
        ∑ a, ∑ b', ∑ c, ∑ d,
          (((Φ (b k)).mat a c * (b k).mat b' d) * ((Φ (b i)).mat c b' * (b i).mat d a) -
           ((Φ (b k)).mat a c * (b k).mat d a) * ((Φ (b i)).mat c b' * (b i).mat b' d) -
           ((Φ (b i)).mat a c * (b i).mat d a) * ((Φ (b k)).mat c b' * (b k).mat b' d) +
           ((Φ (b i)).mat a c * (b i).mat b' d) * ((Φ (b k)).mat c b' * (b k).mat d a)) := by
      intro k i
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, matBracket_apply]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b' _ ↦ ?_
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.sum_mul]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun d _ ↦ by ring
    simp_rw [hexp]; rw [sum_comm_2_4]
    have hm : ∀ u₁ v₁ x₁ y₁ u₂ v₂ x₂ y₂ : Fin N,
        ∑ k, ∑ i, ((Φ (b k)).mat x₁ y₁ * (b k).mat u₁ v₁) *
          ((Φ (b i)).mat x₂ y₂ * (b i).mat u₂ v₂) =
        T u₁ v₁ x₁ y₁ * T u₂ v₂ x₂ y₂ :=
      fun _ _ _ _ _ _ _ _ ↦ by
        dsimp only [T]; rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hm' : ∀ u₁ v₁ x₁ y₁ u₂ v₂ x₂ y₂ : Fin N,
        ∑ k, ∑ i, ((Φ (b i)).mat x₁ y₁ * (b i).mat u₁ v₁) *
          ((Φ (b k)).mat x₂ y₂ * (b k).mat u₂ v₂) =
        T u₁ v₁ x₁ y₁ * T u₂ v₂ x₂ y₂ :=
      fun u₁ v₁ x₁ y₁ u₂ v₂ x₂ y₂ ↦ by rw [Finset.sum_comm]; exact hm ..
    have hcoll : ∀ a b' c d,
        ∑ k, ∑ i,
          (((Φ (b k)).mat a c * (b k).mat b' d) * ((Φ (b i)).mat c b' * (b i).mat d a) -
           ((Φ (b k)).mat a c * (b k).mat d a) * ((Φ (b i)).mat c b' * (b i).mat b' d) -
           ((Φ (b i)).mat a c * (b i).mat d a) * ((Φ (b k)).mat c b' * (b k).mat b' d) +
           ((Φ (b i)).mat a c * (b i).mat b' d) * ((Φ (b k)).mat c b' * (b k).mat d a)) =
        2 * (T b' d a c * T a d b' c) - 2 * (T a d a c * T b' d b' c) := fun a b' c d ↦ by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, hm, hm']
      rw [hTs1 a d c b', hTs2 a d b' c, hTs1 a d a c, hTs2 b' d b' c]; ring
    simp_rw [hcoll, Finset.sum_sub_distrib, ← Finset.mul_sum]; ring
  have hsos : 0 ≤ 2 * ∑ c, ∑ d, (∑ a, T a d a c) ^ 2 +
      ∑ a, ∑ b', ∑ c, ∑ d, (T b' d a c - T a d b' c) ^ 2 :=
    add_nonneg (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) (Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hsq1 : ∑ c, ∑ d, (∑ a, T a d a c) ^ 2 =
      ∑ a, ∑ b', ∑ c, ∑ d, T a d a c * T b' d b' c := by
    have h : ∀ c d, (∑ a, T a d a c) ^ 2 =
        ∑ a, ∑ b', T a d a c * T b' d b' c := fun c d ↦ by
      rw [sq, Finset.sum_mul]; exact Finset.sum_congr rfl fun a _ ↦ Finset.mul_sum ..
    simp_rw [h]
    rw [sum_comm_2_1 (fun c d a ↦ ∑ b', T a d a c * T b' d b' c)]
    exact Finset.sum_congr rfl fun a _ ↦ sum_comm_2_1 (fun c d b' ↦ T a d a c * T b' d b' c)
  have hsq2 : ∑ a, ∑ b', ∑ c, ∑ d, (T b' d a c - T a d b' c) ^ 2 =
      2 * (∑ p, ∑ q, ∑ r, ∑ s, (T p q r s) ^ 2) -
      2 * ∑ a, ∑ b', ∑ c, ∑ d, T b' d a c * T a d b' c := by
    have he : ∀ a b' c d, (T b' d a c - T a d b' c) ^ 2 =
        (T b' d a c) ^ 2 + (T a d b' c) ^ 2 - 2 * (T b' d a c * T a d b' c) :=
      fun _ _ _ _ ↦ by ring
    simp_rw [he, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    have h1 : ∑ a, ∑ b', ∑ c, ∑ d, (T b' d a c) ^ 2 =
        ∑ p, ∑ q, ∑ r, ∑ s, (T p q r s) ^ 2 := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b' _ ↦ ?_
      rw [sum_comm_2_1 (fun a c d ↦ (T b' d a c) ^ 2)]
    have h2 : ∑ a, ∑ b', ∑ c, ∑ d, (T a d b' c) ^ 2 =
        ∑ p, ∑ q, ∑ r, ∑ s, (T p q r s) ^ 2 := by
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [sum_comm_2_1 (fun b' c d ↦ (T a d b' c) ^ 2)]
    rw [h1, h2]; ring
  rw [hsq1, hsq2, hTnorm] at hsos
  linarith

/-- **Degree-1 Exact Sum-of-Squares Lower Bound** on $\mathrm{SL}_N(\mathbb{C})/\mathrm{SU}(N)$:
$\langle T_1^{\mathbb{C}} \xi, \xi \rangle \ge -2 \|\xi\|^2$ (`\label{thm:br-meb-sos}`). -/
theorem complexCurvatureInteraction_one_ge (N : ℕ)
    (ξ : ComplexCartanTangent N →ₗ[ℝ]
      AlternatingMap ℝ (ComplexCartanTangent N) ℝ (Fin 1)) :
    complexCurvatureInteraction N 1 ξ ≥ -2 * covFormNormSq (ComplexCartanTangent N) 1 ξ := by
  let b := stdOrthonormalBasis ℝ (ComplexCartanTangent N)
  let Φ := oneFormRep ξ
  let T : Fin N → Fin N → Fin N → Fin N → ℂ :=
    fun p q r s ↦ ∑ k, (b k).mat p q * (Φ (b k)).mat r s
  have hTconj : ∀ p q r s, conj (T p q r s) = T q p s r := fun p q r s ↦ by
    simp only [T, map_sum, map_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have h1 : conj ((b k).mat p q) = (b k).mat q p := by
      simpa [Matrix.conjTranspose_apply, Complex.star_def] using
        congrFun (congrFun (b k).isHermitian.eq q) p
    have h2 : conj ((Φ (b k)).mat r s) = (Φ (b k)).mat s r := by
      simpa [Matrix.conjTranspose_apply, Complex.star_def] using
        congrFun (congrFun (Φ (b k)).isHermitian.eq s) r
    rw [h1, h2]
  have hTnorm : ∑ p, ∑ q, ∑ r, ∑ s, Complex.normSq (T p q r s) =
      covFormNormSq (ComplexCartanTangent N) 1 ξ := by
    rw [covFormNormSq_one_eq_rep]
    have h1 : ∑ p, ∑ q, ∑ r, ∑ s, T p q r s * conj (T p q r s) =
        ∑ k, ∑ l, Matrix.trace ((b k).mat * (b l).mat) *
          Matrix.trace ((Φ (b k)).mat * (Φ (b l)).mat) := by
      calc ∑ p, ∑ q, ∑ r, ∑ s, T p q r s * conj (T p q r s)
          = ∑ p, ∑ q, ∑ r, ∑ s, ∑ k, ∑ l,
              ((b k).mat p q * conj ((b l).mat p q)) *
                ((Φ (b k)).mat r s * conj ((Φ (b l)).mat r s)) :=
            Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦
              Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ by
                dsimp only [T]; rw [map_sum, Finset.sum_mul]
                refine Finset.sum_congr rfl fun k _ ↦ ?_
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ ↦ ?_
                rw [map_mul]; ring
        _ = ∑ k, ∑ l, ∑ p, ∑ q, ∑ r, ∑ s,
              ((b k).mat p q * conj ((b l).mat p q)) *
                ((Φ (b k)).mat r s * conj ((Φ (b l)).mat r s)) :=
            (sum_comm_2_4 _).symm
        _ = _ := Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by
            simp only [complexTrace_eq_sum, ← Finset.mul_sum, ← Finset.sum_mul]
    have hre := congrArg Complex.re h1
    simp only [Complex.re_sum, Complex.mul_conj, Complex.ofReal_re] at hre
    rw [hre]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hkl : ∀ l, (Matrix.trace ((b k).mat * (b l).mat) *
        Matrix.trace ((Φ (b k)).mat * (Φ (b l)).mat)).re =
        if k = l then inner ℝ (Φ (b k)) (Φ (b k)) else 0 := fun l ↦ by
      rw [Complex.mul_re, complexTrace_isReal N (b k) (b l), zero_mul, sub_zero]
      have hre1 : (Matrix.trace ((b k).mat * (b l).mat)).re = if k = l then 1 else 0 := by
        rw [← complexCartan_inner_eq]
        by_cases h : k = l
        · subst h; simp [b.orthonormal.1]
        · simp [h, b.orthonormal.2 h]
      rw [hre1]; split_ifs with h
      · subst h; rw [one_mul]; rfl
      · simp
    simp_rw [hkl, Finset.sum_ite_eq, Finset.mem_univ, ite_true]; rfl
  have hcurv_tr : complexCurvatureInteraction N 1 ξ =
      -(∑ k, ∑ i, Matrix.trace (matBracket (Φ (b k)).mat (Φ (b i)).mat *
        matBracket (b k).mat (b i).mat)).re := by
    change ∑ k, ∑ i, altFormInner _ 1
      (altMapDeriv 1 (complexCurvatureLin (b k) (b i)) (ξ (b k))) (ξ (b i)) = _
    rw [curvInteraction_one_eq_rep]
    simp only [Complex.re_sum]
    congr 1; refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [real_inner_comm, show complexCurvatureLin (b k) (b i) (Φ (b i)) =
      complexCurvature (b k) (b i) (Φ (b i)) from rfl, complexCurvature_inner_eq,
      matBracket_antisymm (Φ (b i)).mat (Φ (b k)).mat, Matrix.mul_neg, Matrix.trace_neg,
      Complex.neg_re, neg_neg, Matrix.trace_mul_comm]
  have hcurv_T : complexCurvatureInteraction N 1 ξ =
      2 * (∑ a, ∑ b', ∑ c, ∑ d, T d a a c * T b' d c b').re -
      2 * (∑ a, ∑ b', ∑ c, ∑ d, T b' d a c * T d a c b').re := by
    rw [hcurv_tr]
    have hexp : ∀ k i,
        Matrix.trace (matBracket (Φ (b k)).mat (Φ (b i)).mat * matBracket (b k).mat (b i).mat) =
        ∑ a, ∑ b', ∑ c, ∑ d,
          (((Φ (b k)).mat a c * (b k).mat b' d) * ((Φ (b i)).mat c b' * (b i).mat d a) -
           ((Φ (b k)).mat a c * (b k).mat d a) * ((Φ (b i)).mat c b' * (b i).mat b' d) -
           ((Φ (b i)).mat a c * (b i).mat d a) * ((Φ (b k)).mat c b' * (b k).mat b' d) +
           ((Φ (b i)).mat a c * (b i).mat b' d) * ((Φ (b k)).mat c b' * (b k).mat d a)) := by
      intro k i
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, matBracket_apply]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b' _ ↦ ?_
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.sum_mul]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun d _ ↦ by ring
    simp_rw [hexp]; rw [sum_comm_2_4]
    have hm : ∀ u₁ v₁ x₁ y₁ u₂ v₂ x₂ y₂ : Fin N,
        ∑ k, ∑ i, ((Φ (b k)).mat x₁ y₁ * (b k).mat u₁ v₁) *
          ((Φ (b i)).mat x₂ y₂ * (b i).mat u₂ v₂) =
        T u₁ v₁ x₁ y₁ * T u₂ v₂ x₂ y₂ :=
      fun _ _ _ _ _ _ _ _ ↦ by
        dsimp only [T]; rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hm' : ∀ u₁ v₁ x₁ y₁ u₂ v₂ x₂ y₂ : Fin N,
        ∑ k, ∑ i, ((Φ (b i)).mat x₁ y₁ * (b i).mat u₁ v₁) *
          ((Φ (b k)).mat x₂ y₂ * (b k).mat u₂ v₂) =
        T u₁ v₁ x₁ y₁ * T u₂ v₂ x₂ y₂ :=
      fun u₁ v₁ x₁ y₁ u₂ v₂ x₂ y₂ ↦ by rw [Finset.sum_comm]; exact hm ..
    have hcoll : ∀ a b' c d,
        ∑ k, ∑ i,
          (((Φ (b k)).mat a c * (b k).mat b' d) * ((Φ (b i)).mat c b' * (b i).mat d a) -
           ((Φ (b k)).mat a c * (b k).mat d a) * ((Φ (b i)).mat c b' * (b i).mat b' d) -
           ((Φ (b i)).mat a c * (b i).mat d a) * ((Φ (b k)).mat c b' * (b k).mat b' d) +
           ((Φ (b i)).mat a c * (b i).mat b' d) * ((Φ (b k)).mat c b' * (b k).mat d a)) =
        2 * (T b' d a c * T d a c b') - 2 * (T d a a c * T b' d c b') := fun a b' c d ↦ by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, hm, hm']; ring
    simp_rw [hcoll, Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp only [Complex.sub_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul,
      sub_zero]; ring
  have hsos : 0 ≤ 2 * ∑ c, ∑ d, Complex.normSq (∑ a, T d a a c) +
      ∑ a, ∑ b', ∑ c, ∑ d, Complex.normSq (T b' d a c - T a d b' c) :=
    add_nonneg (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _)) (Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _)
  have hsq1 : ∑ c, ∑ d, Complex.normSq (∑ a, T d a a c) =
      (∑ a, ∑ b', ∑ c, ∑ d, T d a a c * T b' d c b').re := by
    have hC1 : ∑ c, ∑ d, (∑ a, T d a a c) * conj (∑ a, T d a a c) =
        ∑ a, ∑ b', ∑ c, ∑ d, T d a a c * T b' d c b' := by
      have h : ∀ c d, (∑ a, T d a a c) * conj (∑ a, T d a a c) =
          ∑ a, ∑ b', T d a a c * T b' d c b' := fun c d ↦ by
        rw [map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b' _ ↦ by rw [hTconj]
      simp_rw [h]
      rw [sum_comm_2_1 (fun c d a ↦ ∑ b', T d a a c * T b' d c b')]
      exact Finset.sum_congr rfl fun a _ ↦ sum_comm_2_1 (fun c d b' ↦ T d a a c * T b' d c b')
    have hre := congrArg Complex.re hC1
    simp only [Complex.re_sum, Complex.mul_conj, Complex.ofReal_re] at hre
    rw [hre]; simp only [Complex.re_sum]
  have hsq2 : ∑ a, ∑ b', ∑ c, ∑ d, Complex.normSq (T b' d a c - T a d b' c) =
      2 * (∑ p, ∑ q, ∑ r, ∑ s, Complex.normSq (T p q r s)) -
      2 * (∑ a, ∑ b', ∑ c, ∑ d, T b' d a c * T d a c b').re := by
    have he : ∀ a b' c d, Complex.normSq (T b' d a c - T a d b' c) =
        Complex.normSq (T b' d a c) + Complex.normSq (T a d b' c) -
        2 * (T b' d a c * T d a c b').re := fun a b' c d ↦ by
      have hc := hTconj a d b' c
      have h1 : Complex.normSq (T b' d a c - T a d b' c) =
          ((T b' d a c - T a d b' c) * conj (T b' d a c - T a d b' c)).re := by
        rw [Complex.mul_conj, Complex.ofReal_re]
      rw [h1, map_sub, sub_mul, mul_sub, mul_sub, Complex.sub_re, Complex.sub_re, Complex.sub_re,
        Complex.mul_conj, Complex.mul_conj, Complex.ofReal_re, Complex.ofReal_re, hc]
      have hsym : (T a d b' c * conj (T b' d a c)).re = (T b' d a c * T d a c b').re := by
        have h := Complex.conj_re (T a d b' c * conj (T b' d a c))
        rw [map_mul, Complex.conj_conj, hc, mul_comm] at h; exact h.symm
      rw [hsym]; ring
    simp_rw [he, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Complex.re_sum]
    have h1 : ∑ a, ∑ b', ∑ c, ∑ d, Complex.normSq (T b' d a c) =
        ∑ p, ∑ q, ∑ r, ∑ s, Complex.normSq (T p q r s) := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b' _ ↦ ?_
      rw [sum_comm_2_1 (fun a c d ↦ Complex.normSq (T b' d a c))]
    have h2 : ∑ a, ∑ b', ∑ c, ∑ d, Complex.normSq (T a d b' c) =
        ∑ p, ∑ q, ∑ r, ∑ s, Complex.normSq (T p q r s) := by
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [sum_comm_2_1 (fun b' c d ↦ Complex.normSq (T a d b' c))]
    rw [h1, h2]; ring
  rw [hsq1, hsq2, hTnorm] at hsos
  linarith

private def finSplitAt {q : ℕ} {ι : Type*} (r : Fin q) :
    (Fin q → ι) ≃ ι × ({s : Fin q // s ≠ r} → ι) where
  toFun J := (J r, fun s ↦ J s.1)
  invFun p s := if h : s = r then p.1 else p.2 ⟨s, h⟩
  left_inv J := by ext s; by_cases h : s = r <;> simp [h]
  right_inv p := by
    ext
    · simp
    · rename_i s; simp [s.2]

private def sliceOneForm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {q : ℕ} (ξ : V →ₗ[ℝ] AlternatingMap ℝ V ℝ (Fin q))
    (r : Fin q) (K : {s : Fin q // s ≠ r} → Fin (Module.finrank ℝ V)) :
    V →ₗ[ℝ] AlternatingMap ℝ V ℝ (Fin 1) where
  toFun X :=
    { toFun := fun v ↦
        ξ X (fun s ↦ if h : s = r then v 0 else stdOrthonormalBasis ℝ V (K ⟨s, h⟩))
      map_update_add' := fun v i x y ↦ by
        obtain rfl : i = 0 := Subsingleton.elim i 0
        have hu : ∀ z : V, (fun s : Fin q ↦ if h : s = r then Function.update v 0 z 0 else
              stdOrthonormalBasis ℝ V (K ⟨s, h⟩)) =
            Function.update (fun s : Fin q ↦ if h : s = r then x else
              stdOrthonormalBasis ℝ V (K ⟨s, h⟩)) r z := fun z ↦ by
          ext s; by_cases h : s = r <;> simp [h]
        rw [hu (x + y), hu x, hu y, AlternatingMap.map_update_add]
      map_update_smul' := fun v i c x ↦ by
        obtain rfl : i = 0 := Subsingleton.elim i 0
        have hu : ∀ z : V, (fun s : Fin q ↦ if h : s = r then Function.update v 0 z 0 else
              stdOrthonormalBasis ℝ V (K ⟨s, h⟩)) =
            Function.update (fun s : Fin q ↦ if h : s = r then x else
              stdOrthonormalBasis ℝ V (K ⟨s, h⟩)) r z := fun z ↦ by
          ext s; by_cases h : s = r <;> simp [h]
        rw [hu (c • x), hu x, AlternatingMap.map_update_smul]; rfl
      map_eq_zero_of_eq' := fun _ i j _ hij ↦ absurd (Subsingleton.elim i j) hij }
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

private lemma covFormNormSq_eq_sum_slice {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {q : ℕ}
    (ξ : V →ₗ[ℝ] AlternatingMap ℝ V ℝ (Fin q)) (r : Fin q) :
    covFormNormSq V q ξ =
      ∑ K : {s : Fin q // s ≠ r} → Fin (Module.finrank ℝ V),
        covFormNormSq V 1 (sliceOneForm ξ r K) := by
  simp only [covFormNormSq_eq_sum, altFormNormSq_eq_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let er : (Fin q → Fin (Module.finrank ℝ V)) ≃
      Fin (Module.finrank ℝ V) × ({s : Fin q // s ≠ r} → Fin (Module.finrank ℝ V)) :=
    finSplitAt r
  rw [← er.symm.sum_comp (M := ℝ), Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun K _ ↦ ?_
  let e1 : (Fin 1 → Fin (Module.finrank ℝ V)) ≃ Fin (Module.finrank ℝ V) :=
    Equiv.funUnique (Fin 1) _
  rw [← e1.symm.sum_comp]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hf : (stdOrthonormalBasis ℝ V ∘ er.symm (j, K)) =
      fun s ↦ if h : s = r then stdOrthonormalBasis ℝ V j
        else stdOrthonormalBasis ℝ V (K ⟨s, h⟩) := by
    ext s; by_cases h : s = r <;> simp [er, finSplitAt, h]
  simp [sliceOneForm, hf, e1]

private lemma curvInteraction_eq_sum_slice {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (R : V → V → V →ₗ[ℝ] V) (q : ℕ)
    (ξ : V →ₗ[ℝ] AlternatingMap ℝ V ℝ (Fin q)) :
    ∑ k, ∑ i, altFormInner V q (altMapDeriv q (R (stdOrthonormalBasis ℝ V k)
        (stdOrthonormalBasis ℝ V i)) (ξ (stdOrthonormalBasis ℝ V k)))
        (ξ (stdOrthonormalBasis ℝ V i)) =
      ∑ r : Fin q, ∑ K : {s : Fin q // s ≠ r} → Fin (Module.finrank ℝ V),
        ∑ k, ∑ i, altFormInner V 1 (altMapDeriv 1 (R (stdOrthonormalBasis ℝ V k)
          (stdOrthonormalBasis ℝ V i)) (sliceOneForm ξ r K (stdOrthonormalBasis ℝ V k)))
          (sliceOneForm ξ r K (stdOrthonormalBasis ℝ V i)) := by
  let b := stdOrthonormalBasis ℝ V
  change ∑ k, ∑ i, altFormInner V q (altMapDeriv q (R (b k) (b i)) (ξ (b k))) (ξ (b i)) =
    ∑ r : Fin q, ∑ K : {s : Fin q // s ≠ r} → Fin (Module.finrank ℝ V),
      ∑ k, ∑ i, altFormInner V 1 (altMapDeriv 1 (R (b k) (b i)) (sliceOneForm ξ r K (b k)))
        (sliceOneForm ξ r K (b i))
  simp only [altFormInner_eq_sum, altMapDeriv_apply, Fin.sum_univ_one]
  have hi : ∀ k i,
      ∑ J : Fin q → Fin (Module.finrank ℝ V),
        (-∑ r : Fin q, ξ (b k) (Function.update (b ∘ J) r (R (b k) (b i) ((b ∘ J) r)))) *
          ξ (b i) (b ∘ J) =
      ∑ r : Fin q, ∑ K : {s : Fin q // s ≠ r} → Fin (Module.finrank ℝ V),
        ∑ J1 : Fin 1 → Fin (Module.finrank ℝ V),
          (-(sliceOneForm ξ r K (b k)
            (Function.update (b ∘ J1) 0 (R (b k) (b i) ((b ∘ J1) 0))))) *
            sliceOneForm ξ r K (b i) (b ∘ J1) := fun k i ↦ by
    simp only [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    let er : (Fin q → Fin (Module.finrank ℝ V)) ≃
        Fin (Module.finrank ℝ V) × ({s : Fin q // s ≠ r} → Fin (Module.finrank ℝ V)) :=
      finSplitAt r
    rw [← er.symm.sum_comp (M := ℝ), Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun K _ ↦ ?_
    let e1 : (Fin 1 → Fin (Module.finrank ℝ V)) ≃ Fin (Module.finrank ℝ V) :=
      Equiv.funUnique (Fin 1) _
    rw [← e1.symm.sum_comp]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hb : (b ∘ er.symm (j, K)) =
        fun s ↦ if h : s = r then b j else b (K ⟨s, h⟩) := by
      ext s; by_cases h : s = r <;> simp [er, finSplitAt, h]
    have hu : Function.update (b ∘ er.symm (j, K)) r
        (R (b k) (b i) ((b ∘ er.symm (j, K)) r)) =
        fun s ↦ if h : s = r then R (b k) (b i) (b j) else b (K ⟨s, h⟩) := by
      ext s; by_cases h : s = r <;> simp [er, finSplitAt, h]
    rw [hu, hb]; simp [sliceOneForm, e1, b]
  rw [Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ hi k i]
  rw [sum_comm_2_1 (fun k i r ↦ ∑ K : {s : Fin q // s ≠ r} → Fin (Module.finrank ℝ V),
    ∑ J1 : Fin 1 → Fin (Module.finrank ℝ V),
      (-(sliceOneForm ξ r K (b k)
        (Function.update (b ∘ J1) 0 (R (b k) (b i) ((b ∘ J1) 0))))) *
        sliceOneForm ξ r K (b i) (b ∘ J1))]
  exact Finset.sum_congr rfl fun r _ ↦ sum_comm_2_1 (fun k i K ↦
    ∑ J1 : Fin 1 → Fin (Module.finrank ℝ V),
      (-(sliceOneForm ξ r K (b k)
        (Function.update (b ∘ J1) 0 (R (b k) (b i) ((b ∘ J1) 0))))) *
        sliceOneForm ξ r K (b i) (b ∘ J1))

/-- **General Degree-$q$ Curvature Interaction Lower Bound** on
$\mathrm{SL}_N(\mathbb{R})/\mathrm{SO}(N)$ (`\label{thm:br-meb-bound}`). -/
theorem realCurvatureInteraction_ge (N q : ℕ)
    (ξ : RealCartanTangent N →ₗ[ℝ] AlternatingMap ℝ (RealCartanTangent N) ℝ (Fin q)) :
    realCurvatureInteraction N q ξ ≥
      -(2 * (q : ℝ)) * covFormNormSq (RealCartanTangent N) q ξ := by
  have hsplit := curvInteraction_eq_sum_slice (fun X Y ↦ realCurvatureLin X Y) q ξ
  change realCurvatureInteraction N q ξ =
    ∑ r : Fin q, ∑ K, realCurvatureInteraction N 1 (sliceOneForm ξ r K) at hsplit
  rw [hsplit]
  have hle := Finset.sum_le_sum fun r (_ : r ∈ Finset.univ) ↦
    Finset.sum_le_sum fun K (_ : K ∈ Finset.univ) ↦
      realCurvatureInteraction_one_ge N (sliceOneForm ξ r K)
  have hrhs : ∑ r : Fin q,
      ∑ K : {s : Fin q // s ≠ r} → Fin (Module.finrank ℝ (RealCartanTangent N)),
      (-2 * covFormNormSq (RealCartanTangent N) 1 (sliceOneForm ξ r K)) =
      -(2 * (q : ℝ)) * covFormNormSq (RealCartanTangent N) q ξ := by
    simp only [← Finset.mul_sum, ← covFormNormSq_eq_sum_slice, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  linarith

/-- **General Degree-$q$ Curvature Interaction Lower Bound** on
$\mathrm{SL}_N(\mathbb{C})/\mathrm{SU}(N)$ (`\label{thm:br-meb-bound}`). -/
theorem complexCurvatureInteraction_ge (N q : ℕ)
    (ξ : ComplexCartanTangent N →ₗ[ℝ]
      AlternatingMap ℝ (ComplexCartanTangent N) ℝ (Fin q)) :
    complexCurvatureInteraction N q ξ ≥
      -(2 * (q : ℝ)) * covFormNormSq (ComplexCartanTangent N) q ξ := by
  have hsplit := curvInteraction_eq_sum_slice (fun X Y ↦ complexCurvatureLin X Y) q ξ
  change complexCurvatureInteraction N q ξ =
    ∑ r : Fin q, ∑ K, complexCurvatureInteraction N 1 (sliceOneForm ξ r K) at hsplit
  rw [hsplit]
  have hle := Finset.sum_le_sum fun r (_ : r ∈ Finset.univ) ↦
    Finset.sum_le_sum fun K (_ : K ∈ Finset.univ) ↦
      complexCurvatureInteraction_one_ge N (sliceOneForm ξ r K)
  have hrhs : ∑ r : Fin q,
      ∑ K : {s : Fin q // s ≠ r} → Fin (Module.finrank ℝ (ComplexCartanTangent N)),
      (-2 * covFormNormSq (ComplexCartanTangent N) 1 (sliceOneForm ξ r K)) =
      -(2 * (q : ℝ)) * covFormNormSq (ComplexCartanTangent N) q ξ := by
    simp only [← Finset.mul_sum, ← covFormNormSq_eq_sum_slice, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  linarith

/-- **Matsushima–Borel Eigenvalue Lower Bound** on $\mathrm{SL}_N(\mathbb{R})/\mathrm{SO}(N)$:
$Q_q^{\mathbb{R}}(\xi) \ge \frac{N + 2 - 4 q}{2} \|\xi\|^2$ (`\label{thm:br-meb-bound}`). -/
theorem realMatsushimaForm_ge (N q : ℕ)
    (ξ : RealCartanTangent N →ₗ[ℝ] AlternatingMap ℝ (RealCartanTangent N) ℝ (Fin q)) :
    realMatsushimaForm N q ξ ≥
      (((N : ℝ) + 2 - 4 * (q : ℝ)) / 2) * covFormNormSq (RealCartanTangent N) q ξ := by
  rw [realMatsushimaForm_eq]; linarith [realCurvatureInteraction_ge N q ξ]

/-- **Matsushima–Borel Eigenvalue Lower Bound** on $\mathrm{SL}_N(\mathbb{C})/\mathrm{SU}(N)$:
$Q_q^{\mathbb{C}}(\xi) \ge (N - 2 q) \|\xi\|^2$ (`\label{thm:br-meb-bound}`). -/
theorem complexMatsushimaForm_ge (N q : ℕ)
    (ξ : ComplexCartanTangent N →ₗ[ℝ]
      AlternatingMap ℝ (ComplexCartanTangent N) ℝ (Fin q)) :
    complexMatsushimaForm N q ξ ≥
      ((N : ℝ) - 2 * (q : ℝ)) * covFormNormSq (ComplexCartanTangent N) q ξ := by
  rw [complexMatsushimaForm_eq]; linarith [complexCurvatureInteraction_ge N q ξ]

/-- Borel's real threshold $\lfloor (N - 1)/4 \rfloor$ (`\label{def:br-meb-thresholds}`). -/
@[expose] def borelThresholdReal (N : ℕ) : ℕ := (N - 1) / 4

/-- Matsushima's real threshold $\lfloor (N + 1)/4 \rfloor$ (`\label{def:br-meb-thresholds}`). -/
@[expose] def matsushimaThresholdReal (N : ℕ) : ℕ := (N + 1) / 4

/-- Matsushima–Borel complex threshold $\lfloor (N - 1)/2 \rfloor$
(`\label{def:br-meb-thresholds}`). -/
@[expose] def borelThresholdComplex (N : ℕ) : ℕ := (N - 1) / 2

theorem le_borelThresholdReal_iff {N q : ℕ} (hN : 1 ≤ N) :
    q ≤ borelThresholdReal N ↔ 4 * q < N := by unfold borelThresholdReal; omega

theorem le_matsushimaThresholdReal_iff {N q : ℕ} :
    q ≤ matsushimaThresholdReal N ↔ 4 * q < N + 2 := by unfold matsushimaThresholdReal; omega

theorem le_borelThresholdComplex_iff {N q : ℕ} (hN : 1 ≤ N) :
    q ≤ borelThresholdComplex N ↔ 2 * q < N := by unfold borelThresholdComplex; omega

theorem realMatsushimaForm_pos_of_four_mul_lt_add_two {N q : ℕ} (hq : 4 * q < N + 2)
    {ξ : RealCartanTangent N →ₗ[ℝ] AlternatingMap ℝ (RealCartanTangent N) ℝ (Fin q)}
    (hξ : ξ ≠ 0) : 0 < realMatsushimaForm N q ξ := by
  have hc : (0 : ℝ) < ((N : ℝ) + 2 - 4 * (q : ℝ)) / 2 := by
    have : (4 * q : ℝ) < (N : ℝ) + 2 := by exact_mod_cast hq
    linarith
  have hn : 0 < covFormNormSq (RealCartanTangent N) q ξ :=
    lt_of_le_of_ne (covFormNormSq_nonneg q ξ)
      (Ne.symm (mt (covFormNormSq_eq_zero_iff q ξ).mp hξ))
  exact lt_of_lt_of_le (mul_pos hc hn) (realMatsushimaForm_ge N q ξ)

theorem realMatsushimaForm_pos_of_four_mul_lt {N q : ℕ} (hq : 4 * q < N)
    {ξ : RealCartanTangent N →ₗ[ℝ] AlternatingMap ℝ (RealCartanTangent N) ℝ (Fin q)}
    (hξ : ξ ≠ 0) : 0 < realMatsushimaForm N q ξ :=
  realMatsushimaForm_pos_of_four_mul_lt_add_two (by omega) hξ

theorem complexMatsushimaForm_pos_of_two_mul_lt {N q : ℕ} (hq : 2 * q < N)
    {ξ : ComplexCartanTangent N →ₗ[ℝ]
      AlternatingMap ℝ (ComplexCartanTangent N) ℝ (Fin q)}
    (hξ : ξ ≠ 0) : 0 < complexMatsushimaForm N q ξ := by
  have hc : (0 : ℝ) < (N : ℝ) - 2 * (q : ℝ) := by
    have : (2 * q : ℝ) < (N : ℝ) := by exact_mod_cast hq
    linarith
  have hn : 0 < covFormNormSq (ComplexCartanTangent N) q ξ :=
    lt_of_le_of_ne (covFormNormSq_nonneg q ξ)
      (Ne.symm (mt (covFormNormSq_eq_zero_iff q ξ).mp hξ))
  exact lt_of_lt_of_le (mul_pos hc hn) (complexMatsushimaForm_ge N q ξ)

end PaperLib.Algebra.KTheory.BorelRegulator.MatsushimaEigenvalueBound
