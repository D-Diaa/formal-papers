/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.RandomMatrix.ComplexGaussianMatrix
public import PaperLib.Probability.RandomMatrix.GaussianProjection
public import PaperLib.Probability.RandomMatrix.OrthogonalProjection
public import Mathlib.Analysis.Matrix.PosDef

import PaperLib.Probability.RandomMatrix.ComplexWishartInverse
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.Swap
import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.Matrix.Normed

/-!
# Second Quadratic-Form Covariance of Gaussian Orthogonal Projections

Full second-moment covariance formula for bilinear quadratic forms of
`Matrix.orthProjCompl Z` under centered complex matrix-normal proper Gaussian laws
`ProbabilityTheory.complexGaussianMatrix M K 0 Sigma` with `1 < M`, `K ≤ M`, and `Sigma.PosDef`,
together with an explicit non-identity covariance witness at `M = 2`, `K = 1`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `ProbabilityTheory.integral_mul_quadForm_orthProjCompl_complexGaussianMatrix`
* `ProbabilityTheory.exists_fin_two_gaussianProjection_witness`
-/

public section

open scoped BigOperators ComplexOrder Matrix MatrixOrder Matrix.Norms.L2Operator

namespace ProbabilityTheory

open MeasureTheory

section Helpers

private lemma prod_I_pow_ne_one {a b : ℕ} (ha : a ≤ 2) (hb : b ≤ 2) (hab : a ≠ b) :
    Complex.I ^ a * (-Complex.I) ^ b ≠ 1 := by
  interval_cases a <;> interval_cases b <;> simp_all [Complex.ext_iff] <;> norm_num

private lemma entry_prod_integral_eq_zero_of_ne {M K : ℕ}
    (i j k l : Fin M) (h1 : ¬ (i = j ∧ k = l)) (h2 : ¬ (i = l ∧ k = j)) :
    ∫ Z : Matrix (Fin M) (Fin K) ℂ,
        Matrix.orthProjCompl Z i j * Matrix.orthProjCompl Z k l
        ∂stdComplexGaussianMatrix M K = 0 := by
  let cnt : Fin M → Fin M → Fin M → ℕ :=
    fun x y r ↦ (if x = r then 1 else 0) + (if y = r then 1 else 0)
  have hex : ∃ r₀ : Fin M, cnt i k r₀ ≠ cnt j l r₀ := by
    by_contra hall; push Not at hall
    have hc_sum : ∀ x y r, cnt x y r = 2 → x = r ∧ y = r := by
      intro x y r hr; simp only [cnt] at hr; split_ifs at hr <;> simp_all
    have hc_mem : ∀ x y r, 1 ≤ cnt x y r → x = r ∨ y = r := by
      intro x y r hr; simp only [cnt] at hr; split_ifs at hr <;> simp_all
    have hi : 1 ≤ cnt j l i := by rw [← hall i]; simp only [cnt]; split_ifs <;> omega
    rcases hc_mem j l i hi with rfl | rfl
    · by_cases hkj : k = j
      · have h2j : cnt j l j = 2 := by rw [← hall j]; simp [cnt, hkj]
        exact h1 ⟨rfl, hkj.trans (hc_sum j l j h2j).2.symm⟩
      · have hk1 : 1 ≤ cnt j l k := by rw [← hall k]; simp only [cnt]; split_ifs <;> omega
        rcases hc_mem j l k hk1 with rfl | rfl
        · exact absurd rfl hkj
        · exact h1 ⟨rfl, rfl⟩
    · by_cases hkl : k = l
      · have h2l : cnt j l l = 2 := by rw [← hall l]; simp [cnt, hkl]
        exact h2 ⟨rfl, hkl.trans (hc_sum j l l h2l).1.symm⟩
      · have hk1 : 1 ≤ cnt j l k := by rw [← hall k]; simp only [cnt]; split_ifs <;> omega
        rcases hc_mem j l k hk1 with rfl | rfl
        · exact h2 ⟨rfl, rfl⟩
        · exact absurd rfl hkl
  obtain ⟨r₀, hr₀⟩ := hex
  let u : Fin M → ℂ := fun r ↦ if r = r₀ then Complex.I else 1
  let U : Matrix (Fin M) (Fin M) ℂ := Matrix.diagonal u
  have hUU : U * Uᴴ = 1 := by
    rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
      ← (Matrix.diagonal_one : Matrix.diagonal (fun _ : Fin M ↦ (1 : ℂ)) = 1)]
    congr 1; funext r; by_cases hr : r = r₀ <;> simp [u, hr]
  have hmeas : Measurable (fun P : Matrix (Fin M) (Fin M) ℂ ↦ P i j * P k l) :=
    Matrix.measurable_apply.mul Matrix.measurable_apply
  have hinv := integral_left_unitary_orthProjCompl (M := M) (K := K) hmeas hUU
  let phase : ℂ := u i * star (u j) * u k * star (u l)
  have htrans : (fun Z : Matrix (Fin M) (Fin K) ℂ ↦
      (U * Matrix.orthProjCompl Z * Uᴴ) i j * (U * Matrix.orthProjCompl Z * Uᴴ) k l) =
      fun Z ↦ phase * (Matrix.orthProjCompl Z i j * Matrix.orthProjCompl Z k l) := by
    funext Z; rw [Matrix.diagonal_conjTranspose]
    simp only [U, Matrix.mul_diagonal, Matrix.diagonal_mul, Pi.star_apply, phase]; ring
  rw [htrans, integral_const_mul] at hinv
  have hphase_eq : phase = Complex.I ^ (cnt i k r₀) * (-Complex.I) ^ (cnt j l r₀) := by
    have hui : u i = Complex.I ^ (if i = r₀ then 1 else 0) := by
      by_cases h : i = r₀ <;> simp [u, h]
    have huk : u k = Complex.I ^ (if k = r₀ then 1 else 0) := by
      by_cases h : k = r₀ <;> simp [u, h]
    have huj : star (u j) = (-Complex.I) ^ (if j = r₀ then 1 else 0) := by
      by_cases h : j = r₀ <;> simp [u, h]
    have hul : star (u l) = (-Complex.I) ^ (if l = r₀ then 1 else 0) := by
      by_cases h : l = r₀ <;> simp [u, h]
    simp only [phase, hui, huk, huj, hul, cnt, pow_add]; ring
  have hphase_ne : phase ≠ 1 := by
    rw [hphase_eq]
    refine prod_I_pow_ne_one ?_ ?_ hr₀ <;> · dsimp [cnt]; split_ifs <;> omega
  have hmul0 : (phase - 1) * ∫ Z, Matrix.orthProjCompl Z i j * Matrix.orthProjCompl Z k l
      ∂stdComplexGaussianMatrix M K = 0 := by
    linear_combination hinv
  exact (mul_eq_zero.mp hmul0).resolve_left (sub_ne_zero.mpr hphase_ne)

private lemma entry_prod_integral_swap {M K : ℕ} (p q i j k l : Fin M) :
    ∫ Z : Matrix (Fin M) (Fin K) ℂ,
        Matrix.orthProjCompl Z (Equiv.swap p q i) (Equiv.swap p q j) *
          Matrix.orthProjCompl Z (Equiv.swap p q k) (Equiv.swap p q l)
        ∂stdComplexGaussianMatrix M K =
      ∫ Z : Matrix (Fin M) (Fin K) ℂ,
        Matrix.orthProjCompl Z i j * Matrix.orthProjCompl Z k l
        ∂stdComplexGaussianMatrix M K := by
  let U : Matrix (Fin M) (Fin M) ℂ := Matrix.swap ℂ p q
  have hUh : Uᴴ = U := Matrix.conjTranspose_swap p q
  have hUU : U * Uᴴ = 1 := by rw [hUh]; exact Matrix.swap_mul_self p q
  have hmeas : Measurable (fun P : Matrix (Fin M) (Fin M) ℂ ↦ P i j * P k l) :=
    Matrix.measurable_apply.mul Matrix.measurable_apply
  have hinv := integral_left_unitary_orthProjCompl (M := M) (K := K) hmeas hUU
  have hswap : (fun Z : Matrix (Fin M) (Fin K) ℂ ↦
      (U * Matrix.orthProjCompl Z * Uᴴ) i j * (U * Matrix.orthProjCompl Z * Uᴴ) k l) =
      fun Z ↦ Matrix.orthProjCompl Z (Equiv.swap p q i) (Equiv.swap p q j) *
        Matrix.orthProjCompl Z (Equiv.swap p q k) (Equiv.swap p q l) := by
    funext Z; rw [hUh]; simp [U, Matrix.swap_mul_mul_swap_apply]
  rw [hswap] at hinv; exact hinv

end Helpers

/-- Second quadratic-form moment of `Matrix.orthProjCompl` under `complexGaussianMatrix M K 0 Sigma`
for `1 < M`, `K ≤ M`, and `Sigma.PosDef`. -/
theorem integral_mul_quadForm_orthProjCompl_complexGaussianMatrix {M K : ℕ}
    {Sigma : Matrix (Fin K) (Fin K) ℂ} (hM : 1 < M) (hKM : K ≤ M) (hSigma : Sigma.PosDef)
    (a b c d : Fin M → ℂ) :
    ∫ Z : Matrix (Fin M) (Fin K) ℂ,
        (star a ⬝ᵥ Matrix.orthProjCompl Z *ᵥ b) *
          (star c ⬝ᵥ Matrix.orthProjCompl Z *ᵥ d)
        ∂complexGaussianMatrix M K 0 Sigma =
      (((M - K : ℕ) : ℂ) * ((M : ℂ) ^ 2 - (M : ℂ) * K - 1) /
        ((M : ℂ) * ((M - 1 : ℕ) : ℂ) * ((M + 1 : ℕ) : ℂ))) *
        (star a ⬝ᵥ b) * (star c ⬝ᵥ d) +
      (((K : ℂ) * ((M - K : ℕ) : ℂ)) /
        ((M : ℂ) * ((M - 1 : ℕ) : ℂ) * ((M + 1 : ℕ) : ℂ))) *
        (star a ⬝ᵥ d) * (star c ⬝ᵥ b) := by
  have hMpos : 0 < M := lt_trans zero_lt_one hM
  let μ := stdComplexGaussianMatrix M K
  let i₀ : Fin M := ⟨0, hMpos⟩
  let i₁ : Fin M := ⟨1, hM⟩
  have hi₀₁ : i₀ ≠ i₁ := by intro h; simp [i₀, i₁, Fin.ext_iff] at h
  let T : Fin M → Fin M → Fin M → Fin M → ℂ := fun i j k l ↦
    ∫ Z : Matrix (Fin M) (Fin K) ℂ,
      Matrix.orthProjCompl Z i j * Matrix.orthProjCompl Z k l ∂μ
  let α : ℂ := T i₀ i₀ i₀ i₀
  let β : ℂ := T i₀ i₀ i₁ i₁
  let γ : ℂ := T i₀ i₁ i₁ i₀
  have hT_diag : ∀ i : Fin M, T i i i i = α := fun i ↦ by
    have h : T (Equiv.swap i i₀ i₀) (Equiv.swap i i₀ i₀)
        (Equiv.swap i i₀ i₀) (Equiv.swap i i₀ i₀) = α :=
      entry_prod_integral_swap (M := M) (K := K) i i₀ i₀ i₀ i₀ i₀
    simpa [Equiv.swap_apply_right] using h
  have hT_off_diag : ∀ i k : Fin M, i ≠ k → T i i k k = β := by
    intro i k hik
    let k' := Equiv.swap i i₀ k
    have hk'0 : k' ≠ i₀ := fun h ↦ hik ((Equiv.swap i i₀).injective (by simpa [k'] using h.symm))
    have h1 := entry_prod_integral_swap (M := M) (K := K) i i₀ i i k k
    have h2 := entry_prod_integral_swap (M := M) (K := K) k' i₁ i₀ i₀ k' k'
    simp only [Equiv.swap_apply_left] at h1
    have h2' : T (Equiv.swap k' i₁ i₀) (Equiv.swap k' i₁ i₀)
        (Equiv.swap k' i₁ k') (Equiv.swap k' i₁ k') = T i₀ i₀ k' k' := h2
    rw [Equiv.swap_apply_of_ne_of_ne hk'0.symm hi₀₁, Equiv.swap_apply_left] at h2'
    exact h1.symm.trans h2'.symm
  have hT_cross : ∀ i j : Fin M, i ≠ j → T i j j i = γ := by
    intro i j hij
    let j' := Equiv.swap i i₀ j
    have hj'0 : j' ≠ i₀ := fun h ↦ hij ((Equiv.swap i i₀).injective (by simpa [j'] using h.symm))
    have h1 := entry_prod_integral_swap (M := M) (K := K) i i₀ i j j i
    have h2 := entry_prod_integral_swap (M := M) (K := K) j' i₁ i₀ j' j' i₀
    simp only [Equiv.swap_apply_left] at h1
    have h2' : T (Equiv.swap j' i₁ i₀) (Equiv.swap j' i₁ j')
        (Equiv.swap j' i₁ j') (Equiv.swap j' i₁ i₀) = T i₀ j' j' i₀ := h2
    rw [Equiv.swap_apply_of_ne_of_ne hj'0.symm hi₀₁, Equiv.swap_apply_left] at h2'
    exact h1.symm.trans h2'.symm
  have hα_bg : α = β + γ := by
    let c₀ : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
    have hc₀_sq : c₀ * c₀ = (2 : ℂ)⁻¹ := by
      have h : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (2 : ℝ)⁻¹ := by
        rw [← mul_inv, Real.mul_self_sqrt zero_le_two]
      dsimp [c₀]
      rw [← Complex.ofReal_mul, h, Complex.ofReal_inv, Complex.ofReal_ofNat]
    have hc₀_star : star c₀ = c₀ := by simp [c₀]
    let U : Matrix (Fin M) (Fin M) ℂ := Matrix.of fun r s ↦
      if r = i₀ then (if s = i₀ then c₀ else if s = i₁ then c₀ else 0)
      else if r = i₁ then (if s = i₀ then -c₀ else if s = i₁ then c₀ else 0)
      else if r = s then 1 else 0
    have hU_00 : U i₀ i₀ = c₀ := by simp [U]
    have hU_01 : U i₀ i₁ = c₀ := by simp [U, hi₀₁.symm]
    have hU_10 : U i₁ i₀ = -c₀ := by simp [U, hi₀₁.symm]
    have hU_11 : U i₁ i₁ = c₀ := by simp [U, hi₀₁.symm]
    have hU_0_of_ne : ∀ s, s ≠ i₀ → s ≠ i₁ → U i₀ s = 0 := fun s hs0 hs1 ↦ by
      simp [U, hs0, hs1]
    have hU_1_of_ne : ∀ s, s ≠ i₀ → s ≠ i₁ → U i₁ s = 0 := fun s hs0 hs1 ↦ by
      simp [U, hi₀₁.symm, hs0, hs1]
    have hU_rest : ∀ r s, r ≠ i₀ → r ≠ i₁ → U r s = if r = s then 1 else 0 := fun r s hr0 hr1 ↦ by
      simp [U, hr0, hr1]
    have hsum_er : ∀ f : Fin M → ℂ,
        (∑ s : Fin M, f s) = f i₀ + f i₁ + ∑ s ∈ (Finset.univ.erase i₀).erase i₁, f s := by
      intro f
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hi₀₁.symm, Finset.mem_univ i₁⟩)]
      ring
    have hUU : U * Uᴴ = 1 := by
      ext r₁ r₂; rw [Matrix.mul_apply, Matrix.one_apply, hsum_er]
      have hct : ∀ s : Fin M, Uᴴ s r₂ = star (U r₂ s) := fun s ↦ rfl
      simp_rw [hct]
      have hrest : (∑ s ∈ (Finset.univ.erase i₀).erase i₁, U r₁ s * star (U r₂ s)) =
          if r₁ ≠ i₀ ∧ r₁ ≠ i₁ ∧ r₁ = r₂ then 1 else 0 := by
        have hterm : ∀ s ∈ (Finset.univ.erase i₀).erase i₁,
            U r₁ s * star (U r₂ s) = if s = r₁ ∧ r₁ = r₂ then 1 else 0 := by
          intro s hs
          have hs0 : s ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hs).2).1
          have hs1 : s ≠ i₁ := (Finset.mem_erase.mp hs).1
          rcases eq_or_ne r₁ i₀ with rfl | h10
          · simp [hU_0_of_ne s hs0 hs1, hs0]
          · rcases eq_or_ne r₁ i₁ with rfl | h11
            · simp [hU_1_of_ne s hs0 hs1, hs1]
            · rcases eq_or_ne r₂ i₀ with rfl | h20
              · simp [hU_0_of_ne s hs0 hs1, h10]
              · rcases eq_or_ne r₂ i₁ with rfl | h21
                · simp [hU_1_of_ne s hs0 hs1, h11]
                · rw [hU_rest r₁ s h10 h11, hU_rest r₂ s h20 h21]
                  by_cases h1 : r₁ = s
                  · subst h1
                    by_cases h2 : r₂ = r₁
                    · subst h2; simp
                    · simp [h2, Ne.symm h2]
                  · simp [h1, Ne.symm h1]
        rw [Finset.sum_congr rfl hterm]
        by_cases h10 : r₁ = i₀
        · subst h10
          have hz : (∑ x ∈ (Finset.univ.erase i₀).erase i₁,
              if x = i₀ ∧ i₀ = r₂ then (1 : ℂ) else 0) = 0 :=
            Finset.sum_eq_zero fun x hx ↦ by
              have hx0 : x ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
              simp [hx0]
          rw [hz]; simp
        · by_cases h11 : r₁ = i₁
          · subst h11
            have hz : (∑ x ∈ (Finset.univ.erase i₀).erase i₁,
                if x = i₁ ∧ i₁ = r₂ then (1 : ℂ) else 0) = 0 :=
              Finset.sum_eq_zero fun x hx ↦ by
                have hx1 : x ≠ i₁ := (Finset.mem_erase.mp hx).1
                simp [hx1]
            rw [hz]; simp [h10]
          · by_cases h12 : r₁ = r₂
            · subst h12
              have hmem : r₁ ∈ (Finset.univ.erase i₀).erase i₁ :=
                Finset.mem_erase.mpr ⟨h11, Finset.mem_erase.mpr ⟨h10, Finset.mem_univ r₁⟩⟩
              simp [h10, h11, hmem]
            · simp [h10, h11, h12]
      rw [hrest]
      rcases eq_or_ne r₁ i₀ with rfl | h10 <;> rcases eq_or_ne r₂ i₀ with rfl | h20
      · suffices c₀ * c₀ + c₀ * c₀ = 1 by simpa [hU_00, hU_01, hc₀_star] using this
        calc c₀ * c₀ + c₀ * c₀ = 2 * (c₀ * c₀) := by ring
          _ = 1 := by rw [hc₀_sq]; norm_num
      · rcases eq_or_ne r₂ i₁ with rfl | h21
        · simp [hU_00, hU_01, hU_10, hU_11, hc₀_star, hi₀₁]
        · simp [hU_rest r₂ _ h20 h21, h20, h21, Ne.symm h20]
      · rcases eq_or_ne r₁ i₁ with rfl | h11
        · simp [hU_00, hU_01, hU_10, hU_11, hc₀_star, hi₀₁.symm]
        · simp [hU_rest r₁ _ h10 h11, h10, h11]
      · rcases eq_or_ne r₁ i₁ with rfl | h11 <;> rcases eq_or_ne r₂ i₁ with rfl | h21
        · suffices c₀ * c₀ + c₀ * c₀ = 1 by simpa [hU_10, hU_11, hc₀_star] using this
          calc c₀ * c₀ + c₀ * c₀ = 2 * (c₀ * c₀) := by ring
            _ = 1 := by rw [hc₀_sq]; norm_num
        · simp [hU_rest r₂ _ h20 h21, h20, h21, h10, Ne.symm h21]
        · simp [hU_rest r₁ _ h10 h11, h10, h11]
        · simp [hU_rest r₁ _ h10 h11, hU_rest r₂ _ h20 h21, h10, h11]
    let S : Finset (Fin M) := {i₀, i₁}
    have hU_entry : ∀ A : Matrix (Fin M) (Fin M) ℂ,
        (U * A * Uᴴ) i₀ i₀ = c₀ * c₀ * ∑ a ∈ S, ∑ b ∈ S, A a b := by
      intro A
      have hleft : ∀ t : Fin M, (U * A) i₀ t = c₀ * (A i₀ t + A i₁ t) := by
        intro t; rw [Matrix.mul_apply, hsum_er]
        have h0 : (∑ s ∈ (Finset.univ.erase i₀).erase i₁, U i₀ s * A s t) = 0 :=
          Finset.sum_eq_zero fun s hs ↦ by
            have hs0 : s ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hs).2).1
            have hs1 : s ≠ i₁ := (Finset.mem_erase.mp hs).1
            simp [hU_0_of_ne s hs0 hs1]
        rw [h0, hU_00, hU_01]; ring
      rw [Matrix.mul_apply, hsum_er]
      have h0 : (∑ t ∈ (Finset.univ.erase i₀).erase i₁, (U * A) i₀ t * (Uᴴ) t i₀) = 0 :=
        Finset.sum_eq_zero fun t ht ↦ by
          have ht0 : t ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1
          have ht1 : t ≠ i₁ := (Finset.mem_erase.mp ht).1
          simp [Matrix.conjTranspose_apply, hU_0_of_ne t ht0 ht1]
      rw [h0, hleft i₀, hleft i₁]
      simp only [S, Finset.sum_pair hi₀₁, Matrix.conjTranspose_apply, hU_00, hU_01, hc₀_star]
      ring
    have hmeas : Measurable (fun P : Matrix (Fin M) (Fin M) ℂ ↦ P i₀ i₀ * P i₀ i₀) :=
      Matrix.measurable_apply.mul Matrix.measurable_apply
    have hinv := integral_left_unitary_orthProjCompl (M := M) (K := K) hmeas hUU
    have hexpand : (fun Z : Matrix (Fin M) (Fin K) ℂ ↦
        (U * Matrix.orthProjCompl Z * Uᴴ) i₀ i₀ * (U * Matrix.orthProjCompl Z * Uᴴ) i₀ i₀) =
        fun Z ↦ ((4 : ℂ)⁻¹) * ∑ a ∈ S, ∑ b ∈ S, ∑ d ∈ S, ∑ e ∈ S,
          Matrix.orthProjCompl Z a b * Matrix.orthProjCompl Z d e := by
      funext Z; rw [hU_entry (Matrix.orthProjCompl Z)]
      have hc4 : (c₀ * c₀) * (c₀ * c₀) = (4 : ℂ)⁻¹ := by rw [hc₀_sq]; norm_num
      calc (c₀ * c₀ * ∑ a ∈ S, ∑ b ∈ S, Matrix.orthProjCompl Z a b) *
            (c₀ * c₀ * ∑ d ∈ S, ∑ e ∈ S, Matrix.orthProjCompl Z d e)
          = (c₀ * c₀ * (c₀ * c₀)) *
              ((∑ a ∈ S, ∑ b ∈ S, Matrix.orthProjCompl Z a b) *
                ∑ d ∈ S, ∑ e ∈ S, Matrix.orthProjCompl Z d e) := by ring
        _ = (4 : ℂ)⁻¹ * ∑ a ∈ S, ∑ b ∈ S, ∑ d ∈ S, ∑ e ∈ S,
              Matrix.orthProjCompl Z a b * Matrix.orthProjCompl Z d e := by
          rw [hc4]
          refine congrArg ((4 : ℂ)⁻¹ * ·) ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun d _ ↦ Finset.mul_sum _ _ _
    have hint := integrable_mul_orthProjCompl_apply_std hKM
    rw [hexpand, integral_const_mul] at hinv
    have hsum4 :
        (∫ Z : Matrix (Fin M) (Fin K) ℂ,
          ∑ a ∈ S, ∑ b ∈ S, ∑ d ∈ S, ∑ e ∈ S,
            Matrix.orthProjCompl Z a b * Matrix.orthProjCompl Z d e ∂μ) =
        ∑ a ∈ S, ∑ b ∈ S, ∑ d ∈ S, ∑ e ∈ S, T a b d e := by
      rw [integral_finsetSum S fun a _ ↦
        integrable_finsetSum S fun b _ ↦
          integrable_finsetSum S fun d _ ↦
            integrable_finsetSum S fun e _ ↦ hint a b d e]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [integral_finsetSum S fun b _ ↦
        integrable_finsetSum S fun d _ ↦
          integrable_finsetSum S fun e _ ↦ hint a b d e]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [integral_finsetSum S fun d _ ↦ integrable_finsetSum S fun e _ ↦ hint a b d e]
      refine Finset.sum_congr rfl fun d _ ↦
        integral_finsetSum S fun e _ ↦ hint a b d e
    rw [hsum4] at hinv
    simp only [S, Finset.sum_pair hi₀₁] at hinv
    have hz01 : ∀ x y : Fin M, x ≠ y →
        T x x x y = 0 ∧ T x x y x = 0 ∧ T x y x x = 0 ∧ T y x x x = 0 ∧ T x y x y = 0 :=
      fun x y hxy ↦ ⟨entry_prod_integral_eq_zero_of_ne x x x y (by simp [hxy]) (by simp [hxy]),
        entry_prod_integral_eq_zero_of_ne x x y x (by simp [hxy.symm]) (by simp [hxy.symm]),
        entry_prod_integral_eq_zero_of_ne x y x x (by simp [hxy]) (by simp [hxy]),
        entry_prod_integral_eq_zero_of_ne y x x x (by simp [hxy.symm]) (by simp [hxy.symm]),
        entry_prod_integral_eq_zero_of_ne x y x y (by simp [hxy]) (by simp [hxy])⟩
    have h01 := hz01 i₀ i₁ hi₀₁
    have h10 := hz01 i₁ i₀ hi₀₁.symm
    change _ = α at hinv
    rw [hT_diag i₀, hT_diag i₁, hT_off_diag i₀ i₁ hi₀₁, hT_off_diag i₁ i₀ hi₀₁.symm,
      hT_cross i₀ i₁ hi₀₁, hT_cross i₁ i₀ hi₀₁.symm,
      h01.1, h01.2.1, h01.2.2.1, h01.2.2.2.1, h01.2.2.2.2,
      h10.1, h10.2.1, h10.2.2.1, h10.2.2.2.1, h10.2.2.2.2] at hinv
    have hinv2 : (4 : ℂ)⁻¹ * (2 * α + 2 * β + 2 * γ) = α := by
      linear_combination hinv
    linear_combination -2 * hinv2
  have hT_formula : ∀ i j k l : Fin M,
      T i j k l =
        β * (if i = j then 1 else 0) * (if k = l then 1 else 0) +
        γ * (if i = l then 1 else 0) * (if k = j then 1 else 0) := by
    intro i j k l
    by_cases h1 : i = j ∧ k = l <;> by_cases h2 : i = l ∧ k = j
    · obtain ⟨rfl, rfl⟩ := h1; obtain ⟨rfl, _⟩ := h2; simp [hT_diag, hα_bg]
    · obtain ⟨rfl, rfl⟩ := h1
      have hik : i ≠ k := fun h ↦ by subst h; exact h2 ⟨rfl, rfl⟩
      simp [hT_off_diag i k hik, hik, hik.symm]
    · obtain ⟨rfl, rfl⟩ := h2
      have hik : i ≠ k := fun h ↦ by subst h; exact h1 ⟨rfl, rfl⟩
      simp [hT_cross i k hik, hik, hik.symm]
    · have hz : T i j k l = 0 := entry_prod_integral_eq_zero_of_ne (M := M) (K := K) i j k l h1 h2
      have h1' : ¬ (i = j) ∨ ¬ (k = l) := not_and_or.mp h1
      have h2' : ¬ (i = l) ∨ ¬ (k = j) := not_and_or.mp h2
      rw [hz]
      rcases h1' with hij | hkl <;> rcases h2' with hil | hkj
      · simp [hij, hil]
      · simp [hij, hkj]
      · simp [hkl, hil]
      · simp [hkl, hkj]
  have hidem_ae : (fun Z : Matrix (Fin M) (Fin K) ℂ ↦
      ∑ k : Fin M, Matrix.orthProjCompl Z i₀ k * Matrix.orthProjCompl Z k i₀) =ᵐ[μ]
      fun Z ↦ Matrix.orthProjCompl Z i₀ i₀ := by
    filter_upwards [ae_isUnit_det_conjTranspose_mul_stdComplexGaussianMatrix hKM] with Z hZ
    simpa [Matrix.mul_apply] using
      congrFun (congrFun (Matrix.orthProjCompl_mul_orthProjCompl hZ) i₀) i₀
  have hsum_idem : α + ((M - 1 : ℕ) : ℂ) * γ = ((M - K : ℕ) : ℂ) / (M : ℂ) := by
    have h1 : (∑ k : Fin M, T i₀ k k i₀) =
        ∫ Z, ∑ k : Fin M, Matrix.orthProjCompl Z i₀ k * Matrix.orthProjCompl Z k i₀ ∂μ :=
      (integral_finsetSum Finset.univ fun k _ ↦
        integrable_mul_orthProjCompl_apply_std hKM i₀ k k i₀).symm
    have h2 : ∫ Z, Matrix.orthProjCompl Z i₀ i₀ ∂μ = ((M - K : ℕ) : ℂ) / (M : ℂ) := by
      have hq := integral_quadForm_orthProjCompl_complexGaussianMatrix
        (M := M) (K := K) (Sigma := (1 : Matrix (Fin K) (Fin K) ℂ))
        hKM Matrix.PosDef.one (Pi.single i₀ 1) (Pi.single i₀ 1)
      have hstd : complexGaussianMatrix M K 0 (1 : Matrix (Fin K) (Fin K) ℂ) = μ :=
        (stdComplexGaussianMatrix_def M K).symm
      rw [hstd] at hq
      have hpt : (fun Z : Matrix (Fin M) (Fin K) ℂ ↦
          star (Pi.single i₀ (1 : ℂ)) ⬝ᵥ Matrix.orthProjCompl Z *ᵥ Pi.single i₀ 1) =
          fun Z ↦ Matrix.orthProjCompl Z i₀ i₀ := by
        funext Z
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
        rw [Finset.sum_eq_single i₀]
        · rw [Pi.single_eq_same, star_one, one_mul, Finset.sum_eq_single i₀]
          · rw [Pi.single_eq_same, mul_one]
          · intro x _ hx; rw [Pi.single_eq_of_ne hx, mul_zero]
          · intro h0; exact (h0 (Finset.mem_univ _)).elim
        · intro x _ hx; rw [Pi.single_eq_of_ne hx, star_zero, zero_mul]
        · intro h0; exact (h0 (Finset.mem_univ _)).elim
      have h11 : star (Pi.single i₀ (1 : ℂ)) ⬝ᵥ Pi.single i₀ (1 : ℂ) = 1 := by
        simp only [dotProduct, Pi.star_apply]
        rw [Finset.sum_eq_single i₀]
        · simp
        · intro x _ hx; rw [Pi.single_eq_of_ne hx, mul_zero]
        · intro h0; exact (h0 (Finset.mem_univ _)).elim
      rw [hpt, h11, mul_one] at hq
      exact hq
    rw [integral_congr_ae hidem_ae, h2, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)] at h1
    have hrest : (∑ k ∈ Finset.univ.erase i₀, T i₀ k k i₀) = ((M - 1 : ℕ) : ℂ) * γ := by
      have hterm : ∀ k ∈ Finset.univ.erase i₀, T i₀ k k i₀ = γ := fun k hk ↦
        hT_cross i₀ k (Finset.ne_of_mem_erase hk).symm
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_erase_of_mem
        (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hrest] at h1; exact h1
  have hα_val : α = (((M - K : ℕ) : ℂ) * ((M - K + 1 : ℕ) : ℂ)) /
      ((M : ℂ) * ((M + 1 : ℕ) : ℂ)) := by
    simpa [T, α, pow_two] using integral_sq_orthProjCompl_zero_zero M K hMpos hKM
  have hMne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hMpos.ne'
  have hMm1ne : ((M - 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hMp1ne : ((M + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero M)
  have hsubMK : ((M - K : ℕ) : ℂ) = (M : ℂ) - (K : ℂ) := Nat.cast_sub hKM
  have hsubMK1 : ((M - K + 1 : ℕ) : ℂ) = (M : ℂ) - (K : ℂ) + 1 := by
    rw [Nat.cast_add, Nat.cast_one, hsubMK]
  have hsubMm1 : ((M - 1 : ℕ) : ℂ) = (M : ℂ) - 1 := by
    rw [Nat.cast_sub hMpos, Nat.cast_one]
  have hMp1 : ((M + 1 : ℕ) : ℂ) = (M : ℂ) + 1 := by push_cast; ring
  have hM_sub_ne : (M : ℂ) - 1 ≠ 0 := by rw [← hsubMm1]; exact hMm1ne
  have hM_add_ne : (M : ℂ) + 1 ≠ 0 := by rw [← hMp1]; exact hMp1ne
  have hγ_val : γ = ((K : ℂ) * ((M - K : ℕ) : ℂ)) /
      ((M : ℂ) * ((M - 1 : ℕ) : ℂ) * ((M + 1 : ℕ) : ℂ)) := by
    have hmul : ((M - 1 : ℕ) : ℂ) * γ = ((M - K : ℕ) : ℂ) / (M : ℂ) - α := by
      linear_combination hsum_idem
    rw [hα_val] at hmul
    apply eq_div_of_mul_eq (mul_ne_zero (mul_ne_zero hMne hMm1ne) hMp1ne)
    have h1 : γ * ((M : ℂ) * ((M - 1 : ℕ) : ℂ) * ((M + 1 : ℕ) : ℂ)) =
        (((M - 1 : ℕ) : ℂ) * γ) * ((M : ℂ) * ((M + 1 : ℕ) : ℂ)) := by ring
    rw [h1, hmul, hsubMK, hsubMK1, hMp1]; field_simp; ring
  have hβ_val : β = (((M - K : ℕ) : ℂ) * ((M : ℂ) ^ 2 - (M : ℂ) * K - 1)) /
      ((M : ℂ) * ((M - 1 : ℕ) : ℂ) * ((M + 1 : ℕ) : ℂ)) := by
    have h1 : β = α - γ := by linear_combination -hα_bg
    rw [h1, hα_val, hγ_val, hsubMK, hsubMK1, hsubMm1, hMp1]; field_simp; ring
  let F : Matrix (Fin M) (Fin M) ℂ → ℂ :=
    fun P ↦ (star a ⬝ᵥ P *ᵥ b) * (star c ⬝ᵥ P *ᵥ d)
  change ∫ Z, F (Matrix.orthProjCompl Z) ∂complexGaussianMatrix M K 0 Sigma = _
  rw [integral_comp_orthProjCompl_eq_std hSigma (measurable_mul_quadForm a b c d)]
  have hexp_int : (fun Z : Matrix (Fin M) (Fin K) ℂ ↦ F (Matrix.orthProjCompl Z)) =
      fun Z ↦ ∑ i : Fin M, ∑ j : Fin M, ∑ k : Fin M, ∑ l : Fin M,
        (star (a i) * b j * star (c k) * d l) *
          (Matrix.orthProjCompl Z i j * Matrix.orthProjCompl Z k l) := by
    funext Z
    have hleft : star a ⬝ᵥ Matrix.orthProjCompl Z *ᵥ b =
        ∑ i : Fin M, ∑ j : Fin M, star (a i) * b j * Matrix.orthProjCompl Z i j := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      change star (a i) * (Matrix.orthProjCompl Z i j * b j) = _
      ring
    have hright : star c ⬝ᵥ Matrix.orthProjCompl Z *ᵥ d =
        ∑ k : Fin M, ∑ l : Fin M, star (c k) * d l * Matrix.orthProjCompl Z k l := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
      change star (c k) * (Matrix.orthProjCompl Z k l * d l) = _
      ring
    dsimp only [F]; rw [hleft, hright, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ by ring
  rw [hexp_int]
  have hint4 : ∀ i j k l : Fin M, Integrable (fun Z : Matrix (Fin M) (Fin K) ℂ ↦
      (star (a i) * b j * star (c k) * d l) *
        (Matrix.orthProjCompl Z i j * Matrix.orthProjCompl Z k l)) μ := fun i j k l ↦
    (integrable_mul_orthProjCompl_apply_std hKM i j k l).const_mul _
  have hint3 : ∀ i j k : Fin M, Integrable (fun Z : Matrix (Fin M) (Fin K) ℂ ↦
      ∑ l : Fin M, (star (a i) * b j * star (c k) * d l) *
        (Matrix.orthProjCompl Z i j * Matrix.orthProjCompl Z k l)) μ := fun i j k ↦
    integrable_finsetSum Finset.univ fun l _ ↦ hint4 i j k l
  have hint2 : ∀ i j : Fin M, Integrable (fun Z : Matrix (Fin M) (Fin K) ℂ ↦
      ∑ k : Fin M, ∑ l : Fin M, (star (a i) * b j * star (c k) * d l) *
        (Matrix.orthProjCompl Z i j * Matrix.orthProjCompl Z k l)) μ := fun i j ↦
    integrable_finsetSum Finset.univ fun k _ ↦ hint3 i j k
  rw [integral_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ hint2 i j]
  have hsum_eval :
      (∑ i : Fin M, ∫ Z : Matrix (Fin M) (Fin K) ℂ,
        ∑ j : Fin M, ∑ k : Fin M, ∑ l : Fin M,
          (star (a i) * b j * star (c k) * d l) *
             (Matrix.orthProjCompl Z i j * Matrix.orthProjCompl Z k l) ∂μ) =
      ∑ i : Fin M, ∑ j : Fin M, ∑ k : Fin M, ∑ l : Fin M,
        (star (a i) * b j * star (c k) * d l) * T i j k l := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun j _ ↦ hint2 i j]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun k _ ↦ hint3 i j k]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun l _ ↦ hint4 i j k l]
    refine Finset.sum_congr rfl fun l _ ↦ integral_const_mul _ _
  rw [hsum_eval]
  simp_rw [hT_formula, mul_add, Finset.sum_add_distrib]
  rw [← hβ_val, ← hγ_val]
  have hterm1 :
      (∑ i : Fin M, ∑ j : Fin M, ∑ k : Fin M, ∑ l : Fin M,
        (star (a i) * b j * star (c k) * d l) *
          (β * (if i = j then 1 else 0) * (if k = l then 1 else 0))) =
      β * (star a ⬝ᵥ b) * (star c ⬝ᵥ d) := by
    have hinner1 : ∀ i : Fin M,
        (∑ j : Fin M, ∑ k : Fin M, ∑ l : Fin M,
          (star (a i) * b j * star (c k) * d l) *
            (β * (if i = j then 1 else 0) * (if k = l then 1 else 0))) =
        β * (star (a i) * b i) * (star c ⬝ᵥ d) := by
      intro i
      rw [Finset.sum_eq_single i]
      · simp only [↓reduceIte, mul_one, dotProduct, Finset.mul_sum, Pi.star_apply]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.sum_eq_single k]
        · simp only [↓reduceIte, mul_one]; ring
        · intro l _ hlk; simp [Ne.symm hlk]
        · intro hk; exact (hk (Finset.mem_univ _)).elim
      · intro j _ hji; simp [Ne.symm hji]
      · intro hi; exact (hi (Finset.mem_univ _)).elim
    simp_rw [hinner1]
    rw [← Finset.sum_mul, ← Finset.mul_sum]
    rfl
  have hterm2 :
      (∑ i : Fin M, ∑ j : Fin M, ∑ k : Fin M, ∑ l : Fin M,
        (star (a i) * b j * star (c k) * d l) *
          (γ * (if i = l then 1 else 0) * (if k = j then 1 else 0))) =
      γ * (star a ⬝ᵥ d) * (star c ⬝ᵥ b) := by
    have hinner2 : ∀ i : Fin M,
        (∑ j : Fin M, ∑ k : Fin M, ∑ l : Fin M,
          (star (a i) * b j * star (c k) * d l) *
            (γ * (if i = l then 1 else 0) * (if k = j then 1 else 0))) =
        γ * (star (a i) * d i) * (star c ⬝ᵥ b) := by
      intro i
      rw [Finset.sum_comm]
      simp only [dotProduct, Pi.star_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_eq_single k]
      · simp only [↓reduceIte, mul_one]
        rw [Finset.sum_eq_single i]
        · simp only [↓reduceIte, mul_one]; ring
        · intro l _ hli; simp [Ne.symm hli]
        · intro hi; exact (hi (Finset.mem_univ _)).elim
      · intro j _ hjk; simp [Ne.symm hjk]
      · intro hk; exact (hk (Finset.mem_univ _)).elim
    simp_rw [hinner2]
    rw [← Finset.sum_mul, ← Finset.mul_sum]
    rfl
  rw [hterm1, hterm2]

/-- Concrete `M = 2, K = 1` non-vacuity witness for `Matrix.orthProjCompl` moments under
`complexGaussianMatrix 2 1 0 Sigma` with non-identity covariance `Sigma`. -/
theorem exists_fin_two_gaussianProjection_witness :
    ∃ (Sigma : Matrix (Fin 1) (Fin 1) ℂ) (a b c d : Fin 2 → ℂ),
      Sigma.PosDef ∧
      (∫ Z : Matrix (Fin 2) (Fin 1) ℂ, Matrix.orthProjCompl Z
          ∂complexGaussianMatrix 2 1 0 Sigma) =
        ((1 : ℂ) / 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
      (∫ Z : Matrix (Fin 2) (Fin 1) ℂ, star a ⬝ᵥ Matrix.orthProjCompl Z *ᵥ b
          ∂complexGaussianMatrix 2 1 0 Sigma) =
        ((1 : ℂ) / 2) * (star a ⬝ᵥ b) ∧
      (∫ Z : Matrix (Fin 2) (Fin 1) ℂ,
          (star a ⬝ᵥ Matrix.orthProjCompl Z *ᵥ b) *
            (star c ⬝ᵥ Matrix.orthProjCompl Z *ᵥ d)
          ∂complexGaussianMatrix 2 1 0 Sigma) =
        ((1 : ℂ) / 6) * (star a ⬝ᵥ b) * (star c ⬝ᵥ d) +
          ((1 : ℂ) / 6) * (star a ⬝ᵥ d) * (star c ⬝ᵥ b) := by
  let Sigma : Matrix (Fin 1) (Fin 1) ℂ := (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)
  have hSigma : Sigma.PosDef := Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 2)
  let a : Fin 2 → ℂ := ![1, Complex.I]
  let b : Fin 2 → ℂ := ![2, 1]
  let c : Fin 2 → ℂ := ![1, 0]
  let d : Fin 2 → ℂ := ![0, 1]
  refine ⟨Sigma, a, b, c, d, hSigma, ?_, ?_, ?_⟩
  · have h1 := integral_orthProjCompl_complexGaussianMatrix (M := 2) (K := 1)
      (by decide) hSigma
    norm_num at h1 ⊢; exact h1
  · have h2 := integral_quadForm_orthProjCompl_complexGaussianMatrix (M := 2) (K := 1)
      (by decide) hSigma a b
    norm_num at h2 ⊢; exact h2
  · have h3 := integral_mul_quadForm_orthProjCompl_complexGaussianMatrix (M := 2) (K := 1)
      (by decide) (by decide) hSigma a b c d
    norm_num at h3 ⊢; exact h3

end ProbabilityTheory
