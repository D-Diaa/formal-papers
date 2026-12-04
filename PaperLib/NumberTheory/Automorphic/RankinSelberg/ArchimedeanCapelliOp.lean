/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Automorphic.RankinSelberg.ArchimedeanEnvelopingScalar
public import PaperLib.NumberTheory.Automorphic.RankinSelberg.ParabolicCapelliIdentity

import PaperLib.NumberTheory.Automorphic.RankinSelberg.ArchimedeanSmoothVec
import PaperLib.NumberTheory.Automorphic.RankinSelberg.EnvelopingSmoothJet
import PaperLib.NumberTheory.Automorphic.RankinSelberg.ParabolicHarishChandra
import PaperLib.NumberTheory.Automorphic.RankinSelberg.SmoothAutomorphicConv
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bivariate Monic Tensor-Sum Annihilation and Archimedean Parabolic Capelli Decompositions

Combines the real and complex central enveloping scalar theorems on `smoothCuspForm` with the
algebraic maximal parabolic Capelli identity (`ParabolicCapelliIdentity`) and bivariate monic
tensor-sum ideal annihilation (`exists_monic_bivariate_add_mem_ideal`) to express radial Levi
center operators `P(admRealLeviEnd w j)` on `smoothCuspForm` as finite sums of upper-nilpotent
matrix-entry derivatives `admSingleNilEnd w a b s` composed with shift-decomposable endomorphisms.

## Main declarations

- `exists_monic_bivariate_add_mem_ideal`, `leviCenterRealMat`, `leviCenterComplexMat`,
  `admRealLeviEnd`, `admSingleNilEnd`, `exists_archPlace_capelli_leviCenter_decomp`.

## Source clarifications

None.
-/

public noncomputable section

open AutomorphicForm
namespace PaperLib
open AutomorphicForm.RankinSelberg
open AutomorphicForm.RankinSelberg.AdelicRankinSelberg.ArchSmoothJet
open AutomorphicForm.RankinSelberg.AdelicRankinSelberg.CongruenceCompact
open AutomorphicForm.RankinSelberg.AdelicRankinSelberg.GardingCasimir
open AutomorphicForm.RankinSelberg.AdelicRankinSelberg.ParabolicCapelli
open AutomorphicForm.RankinSelberg.AdelicRankinSelberg.SmoothConv
open AutomorphicForm.RankinSelberg.AdelicRankinSelberg.SmoothCuspidal
open Complex Filter Function IsDedekindDomain Matrix _root_.NumberField Set TopologicalSpace
open MeasureTheory hiding RightCosetQuotient
open Topology TauCeti TauCeti.GlobalNumberFields
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace Matrix.Norms.Operator
open scoped MatrixGroups NNReal _root_.NumberField Pointwise

namespace AutomorphicForm.RankinSelberg.AdelicRankinSelberg

attribute [local instance] TauCeti.normedAlgebraRatOfReal
attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### 2. Bivariate Monic Tensor-Sum Lemma and Archimedean Parabolic Capelli Decompositions -/

section CapelliBridge

/-- **Bivariate Monic Tensor-Sum Ideal Lemma**: for any monic polynomials $P_1, P_2 \in
\mathbb{C}[T]$, there exist a monic polynomial $Q \in \mathbb{C}[T]$ and bivariate polynomials
$R_1, R_2 \in \mathbb{C}[X_0, X_1]$ such that $Q(X_0 + X_1) = R_1 P_1(X_0) + R_2 P_2(X_1)$. -/
theorem exists_monic_bivariate_add_mem_ideal {P₁ P₂ : Polynomial ℂ}
    (hP₁ : P₁.Monic) (hP₂ : P₂.Monic) :
    ∃ (Q : Polynomial ℂ) (R₁ R₂ : MvPolynomial (Fin 2) ℂ),
      Q.Monic ∧
      Polynomial.aeval (MvPolynomial.X 0 + MvPolynomial.X 1) Q =
        R₁ * Polynomial.aeval (MvPolynomial.X 0) P₁ +
          R₂ * Polynomial.aeval (MvPolynomial.X 1) P₂ := by
  classical
  rcases Nat.eq_zero_or_pos P₁.natDegree with hd₁ | hd₁
  · rw [Polynomial.eq_one_of_monic_natDegree_zero hP₁ hd₁]
    exact ⟨1, 1, 0, Polynomial.monic_one, by simp⟩
  rcases Nat.eq_zero_or_pos P₂.natDegree with hd₂ | hd₂
  · rw [Polynomial.eq_one_of_monic_natDegree_zero hP₂ hd₂]
    exact ⟨1, 0, 1, Polynomial.monic_one, by simp⟩
  let S := MvPolynomial (Fin 2) ℂ
  let g₁ : S := Polynomial.aeval (MvPolynomial.X 0) P₁
  let g₂ : S := Polynomial.aeval (MvPolynomial.X 1) P₂
  let I : Ideal S := Ideal.span {g₁, g₂}
  let qk : S →ₐ[ℂ] S ⧸ I := Ideal.Quotient.mkₐ ℂ I
  let x₀ : S ⧸ I := qk (MvPolynomial.X 0)
  let x₁ : S ⧸ I := qk (MvPolynomial.X 1)
  have hpow_span : ∀ {P : Polynomial ℂ}, P.Monic → 0 < P.natDegree → ∀ {x : S ⧸ I},
      Polynomial.aeval x P = 0 → ∀ (k : ℕ),
      x ^ k ∈ Submodule.span ℂ ((Finset.range P.natDegree).image (x ^ ·) : Set (S ⧸ I)) :=
    fun {P} hP hd {x} hx k ↦ by
      let r := Polynomial.X ^ k %ₘ P
      have haev : x ^ k = Polynomial.aeval x r := by
        have h := congrArg (Polynomial.aeval x)
          (Polynomial.modByMonic_add_div (Polynomial.X ^ k) P)
        simpa [r, hx] using h.symm
      have hr_lt : r.natDegree < P.natDegree := by
        by_cases hr0 : r = 0
        · simp [hr0, hd]
        · have hdeg := Polynomial.degree_modByMonic_lt (Polynomial.X ^ k) hP
          rw [Polynomial.degree_eq_natDegree hr0,
            Polynomial.degree_eq_natDegree hP.ne_zero] at hdeg
          exact WithBot.coe_lt_coe.mp hdeg
      rw [haev, Polynomial.aeval_eq_sum_range' hr_lt]
      exact Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ _
        (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hi)))
  have hx₀_zero : Polynomial.aeval x₀ P₁ = 0 := by
    dsimp only [x₀]
    rw [Polynomial.aeval_algHom_apply qk (MvPolynomial.X 0) P₁]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp [g₁]))
  have hx₁_zero : Polynomial.aeval x₁ P₂ = 0 := by
    dsimp only [x₁]
    rw [Polynomial.aeval_algHom_apply qk (MvPolynomial.X 1) P₂]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp [g₂]))
  let B_fin : Finset (S ⧸ I) :=
    (Finset.range P₁.natDegree ×ˢ Finset.range P₂.natDegree).image
      (fun p : ℕ × ℕ ↦ x₀ ^ p.1 * x₁ ^ p.2)
  let W : Submodule ℂ (S ⧸ I) := Submodule.span ℂ (B_fin : Set (S ⧸ I))
  have hprod_mem : ∀ k l : ℕ, x₀ ^ k * x₁ ^ l ∈ W := fun k l ↦ by
    have hk := hpow_span hP₁ hd₁ hx₀_zero k
    refine Submodule.span_induction ?_ (by simp)
      (fun a b _ _ ha hb ↦ by rw [add_mul]; exact W.add_mem ha hb)
      (fun c a _ ha ↦ by rw [smul_mul_assoc]; exact W.smul_mem c ha) hk
    intro y hy
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
    have hl := hpow_span hP₂ hd₂ hx₁_zero l
    refine Submodule.span_induction ?_ (by simp)
      (fun a b _ _ ha hb ↦ by rw [mul_add]; exact W.add_mem ha hb)
      (fun c a _ ha ↦ by rw [mul_smul_comm]; exact W.smul_mem c ha) hl
    intro z hz
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hz)
    exact Submodule.subset_span (Finset.mem_coe.mpr
      (Finset.mem_image.mpr ⟨(i, j), Finset.mem_product.mpr ⟨hi, hj⟩, rfl⟩))
  have hW_top : W = ⊤ := eq_top_iff.mpr fun z _ ↦ by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
    change qk p ∈ W
    refine MvPolynomial.induction_on (motive := fun p ↦ qk p ∈ W) p
      (fun c ↦ ?_) (fun p₁ p₂ h₁ h₂ ↦ ?_) (fun q idx hq ↦ ?_)
    · have h1 : qk (MvPolynomial.C c) = c • (x₀ ^ 0 * x₁ ^ 0) := by
        rw [← MvPolynomial.algebraMap_eq, qk.commutes, Algebra.algebraMap_eq_smul_one]
        simp
      rw [h1]
      exact W.smul_mem c (hprod_mem 0 0)
    · rw [map_add]
      exact W.add_mem h₁ h₂
    · suffices hmono : ∀ p₀ : S, qk p₀ ∈ W → ∀ r : Fin 2, qk (p₀ * MvPolynomial.X r) ∈ W from
        hmono q hq idx
      intro p₀ hp₀ r
      rw [map_mul]
      refine Submodule.span_induction ?_ (by simp)
        (fun a b _ _ ha hb ↦ by rw [add_mul]; exact W.add_mem ha hb)
        (fun c a _ ha ↦ by rw [smul_mul_assoc]; exact W.smul_mem c ha) hp₀
      intro w₀ hw₀
      obtain ⟨⟨i, j⟩, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hw₀)
      fin_cases r
      · change (x₀ ^ i * x₁ ^ j) * x₀ ∈ W
        have heq : (x₀ ^ i * x₁ ^ j) * x₀ = x₀ ^ (i + 1) * x₁ ^ j := by ring
        rw [heq]
        exact hprod_mem (i + 1) j
      · change (x₀ ^ i * x₁ ^ j) * x₁ ∈ W
        have heq : (x₀ ^ i * x₁ ^ j) * x₁ = x₀ ^ i * x₁ ^ (j + 1) := by ring
        rw [heq]
        exact hprod_mem i (j + 1)
  have _ : Module.Finite ℂ (S ⧸ I) := ⟨⟨B_fin, hW_top⟩⟩
  let L : (S ⧸ I) →ₗ[ℂ] (S ⧸ I) := Algebra.lmul ℂ (S ⧸ I) (x₀ + x₁)
  let Q : Polynomial ℂ := L.charpoly
  have hQ_zero : (Polynomial.aeval L Q) (1 : S ⧸ I) = 0 := by
    rw [L.aeval_self_charpoly, LinearMap.zero_apply]
  have haev_L : ∀ P : Polynomial ℂ, (Polynomial.aeval L P) (1 : S ⧸ I) =
      qk (Polynomial.aeval (MvPolynomial.X 0 + MvPolynomial.X 1) P) := fun P ↦ by
    induction P using Polynomial.induction_on' with
    | add p₁ p₂ hp₁ hp₂ => simp [hp₁, hp₂]
    | monomial m c =>
        have hpow : ∀ k : ℕ, (L ^ k) 1 = (x₀ + x₁) ^ k := fun k ↦ by
          induction k with
          | zero => simp
          | succ k ih =>
              rw [pow_succ', Module.End.mul_eq_comp, LinearMap.comp_apply, ih, pow_succ']
              rfl
        rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, map_mul, AlgHom.commutes,
          map_pow, map_add, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
          LinearMap.smul_apply, hpow, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  rw [haev_L Q] at hQ_zero
  have hmem_I : Polynomial.aeval (MvPolynomial.X 0 + MvPolynomial.X 1) Q ∈ I :=
    Ideal.Quotient.eq_zero_iff_mem.mp hQ_zero
  obtain ⟨R₁, R₂, hR⟩ := Ideal.mem_span_pair.mp hmem_I
  exact ⟨Q, R₁, R₂, L.charpoly_monic, hR.symm⟩

private def commEvalBivariate {E : Type*} [Ring E] [Algebra ℂ E] {A B : E} (hAB : Commute A B) :
    MvPolynomial (Fin 2) ℂ →ₐ[ℂ] E where
  toFun p := p.coeff.sum fun m c ↦ algebraMap ℂ E c * (A ^ m 0 * B ^ m 1)
  map_zero' := by
    change (0 : (Fin 2 →₀ ℕ) →₀ ℂ).sum _ = 0
    exact Finsupp.sum_zero_index
  map_add' p q := by
    change (p.coeff + q.coeff).sum _ = p.coeff.sum _ + q.coeff.sum _
    exact Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by rw [map_add, add_mul])
  map_one' := by
    rw [← MvPolynomial.C_1, MvPolynomial.C_apply]
    change (Finsupp.single (0 : Fin 2 →₀ ℕ) (1 : ℂ)).sum _ = 1
    rw [Finsupp.sum_single_index (by simp)]
    simp
  map_mul' p q := by
    let mono : (Fin 2 →₀ ℕ) → E := fun m ↦ A ^ m 0 * B ^ m 1
    have hmono_add : ∀ m₁ m₂ : Fin 2 →₀ ℕ, mono (m₁ + m₂) = mono m₁ * mono m₂ := fun m₁ m₂ ↦ by
      dsimp only [mono]
      rw [Finsupp.add_apply, Finsupp.add_apply, pow_add, pow_add]
      calc (A ^ m₁ 0 * A ^ m₂ 0) * (B ^ m₁ 1 * B ^ m₂ 1)
          = A ^ m₁ 0 * (A ^ m₂ 0 * B ^ m₁ 1) * B ^ m₂ 1 := by noncomm_ring
        _ = A ^ m₁ 0 * (B ^ m₁ 1 * A ^ m₂ 0) * B ^ m₂ 1 := by
            rw [(hAB.pow_left (m₂ 0)).pow_right (m₁ 1)]
        _ = (A ^ m₁ 0 * B ^ m₁ 1) * (A ^ m₂ 0 * B ^ m₂ 1) := by noncomm_ring
    let linMap : MvPolynomial (Fin 2) ℂ →+ E :=
      { toFun r := r.coeff.sum fun m c ↦ algebraMap ℂ E c * mono m
        map_zero' := by
          change (0 : (Fin 2 →₀ ℕ) →₀ ℂ).sum _ = 0
          exact Finsupp.sum_zero_index
        map_add' r s := by
          change (r.coeff + s.coeff).sum _ = r.coeff.sum _ + s.coeff.sum _
          exact Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by rw [map_add, add_mul]) }
    have hlin_monomial : ∀ (m : Fin 2 →₀ ℕ) (c : ℂ),
        linMap (MvPolynomial.monomial m c) = algebraMap ℂ E c * mono m := fun m c ↦ by
      change (Finsupp.single m c).sum (fun m' c' ↦ algebraMap ℂ E c' * mono m') = _
      exact Finsupp.sum_single_index (by simp)
    rw [MvPolynomial.mul_def]
    change linMap (p.coeff.sum fun m₁ c₁ ↦ q.coeff.sum fun m₂ c₂ ↦
      MvPolynomial.monomial (m₁ + m₂) (c₁ * c₂)) =
      (p.coeff.sum fun m₁ c₁ ↦ algebraMap ℂ E c₁ * mono m₁) *
        (q.coeff.sum fun m₂ c₂ ↦ algebraMap ℂ E c₂ * mono m₂)
    rw [map_finsuppSum, Finsupp.sum_mul]
    refine Finsupp.sum_congr fun m₁ _ ↦ ?_
    rw [map_finsuppSum, Finsupp.mul_sum]
    refine Finsupp.sum_congr fun m₂ _ ↦ ?_
    rw [hlin_monomial, map_mul, hmono_add]
    have hcomm_c := Algebra.commutes (q.coeff m₂) (mono m₁)
    calc algebraMap ℂ E (p.coeff m₁) * algebraMap ℂ E (q.coeff m₂) * (mono m₁ * mono m₂)
        = algebraMap ℂ E (p.coeff m₁) * (algebraMap ℂ E (q.coeff m₂) * mono m₁) * mono m₂ := by
          noncomm_ring
      _ = algebraMap ℂ E (p.coeff m₁) * (mono m₁ * algebraMap ℂ E (q.coeff m₂)) * mono m₂ := by
          rw [hcomm_c]
      _ = (algebraMap ℂ E (p.coeff m₁) * mono m₁) *
            (algebraMap ℂ E (q.coeff m₂) * mono m₂) := by noncomm_ring
  commutes' c := by
    rw [MvPolynomial.algebraMap_eq, MvPolynomial.C_apply]
    change (Finsupp.single (0 : Fin 2 →₀ ℕ) c).sum _ = _
    rw [Finsupp.sum_single_index (by simp)]
    simp

private lemma commEvalBivariate_X0 {E : Type*} [Ring E] [Algebra ℂ E] {A B : E}
    (hAB : Commute A B) : commEvalBivariate hAB (MvPolynomial.X 0) = A := by
  dsimp only [commEvalBivariate]
  simp only [AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
  rw [MvPolynomial.X]
  change (Finsupp.single (Finsupp.single (0 : Fin 2) 1) (1 : ℂ)).sum _ = A
  rw [Finsupp.sum_single_index (by simp)]
  have h1 : (Finsupp.single (0 : Fin 2) 1 : Fin 2 →₀ ℕ) 1 = 0 :=
    Finsupp.single_eq_of_ne (by simp)
  simp [h1]

private lemma commEvalBivariate_X1 {E : Type*} [Ring E] [Algebra ℂ E] {A B : E}
    (hAB : Commute A B) : commEvalBivariate hAB (MvPolynomial.X 1) = B := by
  dsimp only [commEvalBivariate]
  simp only [AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
  rw [MvPolynomial.X]
  change (Finsupp.single (Finsupp.single (1 : Fin 2) 1) (1 : ℂ)).sum _ = B
  rw [Finsupp.sum_single_index (by simp)]
  have h0 : (Finsupp.single (1 : Fin 2) 1 : Fin 2 →₀ ℕ) 0 = 0 :=
    Finsupp.single_eq_of_ne (by simp)
  simp [h0]

private lemma ueaAdjoint_mem_gelfandCenterSubalgebra {n : ℕ}
    (c : gelfandCenterSubalgebra n) (g : GL (Fin n) ℂ) :
    ueaAdjoint g c.1 = c.1 := by
  let U := UniversalEnvelopingAlgebra ℂ (Matrix (Fin n) (Fin n) ℂ)
  let InvSub : Subalgebra ℂ U :=
    { carrier := {Z | ∀ u : GL (Fin n) ℂ, ueaAdjoint u Z = Z}
      mul_mem' {a b} ha hb u := by rw [map_mul, ha u, hb u]
      one_mem' u := map_one _
      add_mem' {a b} ha hb u := by rw [map_add, ha u, hb u]
      zero_mem' u := map_zero _
      algebraMap_mem' r u := AlgHom.commutes _ r }
  have hle : gelfandCenterSubalgebra n ≤ InvSub := by
    rw [gelfandCenterSubalgebra_def]
    refine Algebra.adjoin_le ?_
    rintro _ ⟨r, _, rfl⟩ u
    have hmat : TauCeti.glGeneratorMatrix ℂ (Fin n) = ueaGenMatrix n :=
      Matrix.ext fun i j ↦ TauCeti.glGeneratorMatrix_apply ℂ (Fin n) i j
    rw [TauCeti.gelfandInvariant_def, hmat]
    exact ueaAdjoint_trace_ueaGenMatrix_pow u r
  exact hle c.2 g

private lemma parabolicLeviCenter_pow_mul_single {n j : ℕ} {a b : Fin n}
    (ha : a.1 < j) (hb : j ≤ b.1) (p : ℕ) :
    parabolicLeviCenter n j ^ p * UniversalEnvelopingAlgebra.ι ℂ (Matrix.single a b (1 : ℂ)) =
      UniversalEnvelopingAlgebra.ι ℂ (Matrix.single a b (1 : ℂ)) *
        (parabolicLeviCenter n j + 1) ^ p := by
  have hstep : parabolicLeviCenter n j *
      UniversalEnvelopingAlgebra.ι ℂ (Matrix.single a b (1 : ℂ)) =
      UniversalEnvelopingAlgebra.ι ℂ (Matrix.single a b (1 : ℂ)) *
        (parabolicLeviCenter n j + 1) := by
    let H_mat : Matrix (Fin n) (Fin n) ℂ :=
      ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ k.1 < j), Matrix.single k k (1 : ℂ)
    have hH_eq : parabolicLeviCenter n j = UniversalEnvelopingAlgebra.ι ℂ H_mat := by
      rw [parabolicLeviCenter_def, map_sum]
    have hcomm_mat : ⁅H_mat, Matrix.single a b (1 : ℂ)⁆ = Matrix.single a b (1 : ℂ) := by
      rw [LieRing.of_associative_ring_bracket]
      have hm1 : H_mat * Matrix.single a b (1 : ℂ) = Matrix.single a b (1 : ℂ) := by
        dsimp only [H_mat]
        rw [Finset.sum_mul, Finset.sum_eq_single a]
        · simp
        · intro k _ hka
          refine Matrix.ext fun r c ↦ ?_
          rw [Matrix.mul_apply, Matrix.zero_apply]
          refine Finset.sum_eq_zero fun x _ ↦ ?_
          rcases eq_or_ne a x with rfl | hax
          · simp [Matrix.single, hka]
          · simp [Matrix.single, hax]
        · exact fun h ↦ False.elim (h (Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩))
      have hm2 : Matrix.single a b (1 : ℂ) * H_mat = 0 := by
        dsimp only [H_mat]
        rw [Finset.mul_sum]
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hbk : b ≠ k := fun h ↦ Nat.not_lt.mpr hb (h ▸ (Finset.mem_filter.mp hk).2)
        refine Matrix.ext fun r c ↦ ?_
        rw [Matrix.mul_apply, Matrix.zero_apply]
        refine Finset.sum_eq_zero fun x _ ↦ ?_
        rcases eq_or_ne k x with rfl | hkx
        · simp [Matrix.single, hbk]
        · simp [Matrix.single, hkx]
      rw [hm1, hm2, sub_zero]
    have hbr : UniversalEnvelopingAlgebra.ι ℂ ⁅H_mat, Matrix.single a b 1⁆ =
        UniversalEnvelopingAlgebra.ι ℂ H_mat *
            UniversalEnvelopingAlgebra.ι ℂ (Matrix.single a b 1) -
          UniversalEnvelopingAlgebra.ι ℂ (Matrix.single a b 1) *
            UniversalEnvelopingAlgebra.ι ℂ H_mat := by
      rw [(UniversalEnvelopingAlgebra.ι ℂ).map_lie, LieRing.of_associative_ring_bracket]
    rw [hcomm_mat, ← hH_eq] at hbr
    calc parabolicLeviCenter n j * UniversalEnvelopingAlgebra.ι ℂ (Matrix.single a b 1)
        = (parabolicLeviCenter n j * UniversalEnvelopingAlgebra.ι ℂ (Matrix.single a b 1) -
            UniversalEnvelopingAlgebra.ι ℂ (Matrix.single a b 1) * parabolicLeviCenter n j) +
          UniversalEnvelopingAlgebra.ι ℂ (Matrix.single a b 1) * parabolicLeviCenter n j := by
          abel
      _ = UniversalEnvelopingAlgebra.ι ℂ (Matrix.single a b 1) +
          UniversalEnvelopingAlgebra.ι ℂ (Matrix.single a b 1) * parabolicLeviCenter n j := by
          rw [← hbr]
      _ = UniversalEnvelopingAlgebra.ι ℂ (Matrix.single a b 1) * (parabolicLeviCenter n j + 1) := by
          rw [mul_add, mul_one, add_comm]
  induction p with
  | zero => simp
  | succ p ih =>
      rw [pow_succ, mul_assoc, hstep, ← mul_assoc, ih, mul_assoc, ← pow_succ]

/-- Real diagonal Levi center matrix $\sum_{a < j} E_{a, a} \in M_n(\mathbb{R})$. -/
@[expose] def leviCenterRealMat (n j : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  ∑ a ∈ Finset.univ.filter (fun a : Fin n ↦ a.1 < j), Matrix.single a a 1

/-- Complex diagonal Levi center matrix $\sum_{a < j} E_{a, a} \in M_n(\mathbb{C})$. -/
@[expose] def leviCenterComplexMat (n j : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  ∑ a ∈ Finset.univ.filter (fun a : Fin n ↦ a.1 < j), Matrix.single a a 1

/-- Canonical real radial Levi center Lie endomorphism at place $w : \mathrm{InfinitePlace}\ F$
and split $j$. -/
@[expose] def admRealLeviEnd {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (w : InfinitePlace F) (j : ℕ) : Module.End ℂ (admBumpSubmodule F n) :=
  have := Classical.propDecidable w.IsReal
  if hwr : w.IsReal then
    admPlaceLeftLie (InfinitePlace.Completion.ringEquivRealOfIsReal hwr)
      (show Continuous (InfinitePlace.Completion.ringEquivRealOfIsReal hwr) from
        (InfinitePlace.Completion.isometryEquivRealOfIsReal hwr).continuous)
      (show Continuous (InfinitePlace.Completion.ringEquivRealOfIsReal hwr).symm from
        (InfinitePlace.Completion.isometryEquivRealOfIsReal hwr).symm.continuous)
      (leviCenterRealMat n j)
  else
    let hwc := NumberField.InfinitePlace.not_isReal_iff_isComplex.mp hwr
    admPlaceLeftLie (InfinitePlace.Completion.ringEquivComplexOfIsComplex hwc)
      (show Continuous (InfinitePlace.Completion.ringEquivComplexOfIsComplex hwc) from
        (InfinitePlace.Completion.isometryEquivComplexOfIsComplex hwc).continuous)
      (show Continuous (InfinitePlace.Completion.ringEquivComplexOfIsComplex hwc).symm from
        (InfinitePlace.Completion.isometryEquivComplexOfIsComplex hwc).symm.continuous)
      (leviCenterComplexMat n j)

/-- Definitional real/complex case split formula for `admRealLeviEnd`. -/
theorem admRealLeviEnd_def {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (w : InfinitePlace F) (j : ℕ) :
    admRealLeviEnd (n := n) w j =
      @dite _ w.IsReal (Classical.propDecidable w.IsReal)
        (fun hwr ↦ admPlaceLeftLie (InfinitePlace.Completion.ringEquivRealOfIsReal hwr)
          (InfinitePlace.Completion.isometryEquivRealOfIsReal hwr).continuous
          (InfinitePlace.Completion.isometryEquivRealOfIsReal hwr).symm.continuous
          (leviCenterRealMat n j))
        (fun hwr ↦
          let hwc := NumberField.InfinitePlace.not_isReal_iff_isComplex.mp hwr
          admPlaceLeftLie (InfinitePlace.Completion.ringEquivComplexOfIsComplex hwc)
            (InfinitePlace.Completion.isometryEquivComplexOfIsComplex hwc).continuous
            (InfinitePlace.Completion.isometryEquivComplexOfIsComplex hwc).symm.continuous
            (leviCenterComplexMat n j)) := by rfl

/-- Canonical single-entry $(a, b)$ nilpotent Lie endomorphism at place $w$ with real/imaginary
selector `s : Bool` (`false` for $E_{a, b}$, `true` for $i E_{a, b}$ at complex places and `0` at
real places). -/
@[expose] def admSingleNilEnd {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (w : InfinitePlace F) (a b : Fin n) (s : Bool) : Module.End ℂ (admBumpSubmodule F n) :=
  have := Classical.propDecidable w.IsReal
  if hwr : w.IsReal then
    if s then 0
    else admPlaceLeftLie (InfinitePlace.Completion.ringEquivRealOfIsReal hwr)
      (show Continuous (InfinitePlace.Completion.ringEquivRealOfIsReal hwr) from
        (InfinitePlace.Completion.isometryEquivRealOfIsReal hwr).continuous)
      (show Continuous (InfinitePlace.Completion.ringEquivRealOfIsReal hwr).symm from
        (InfinitePlace.Completion.isometryEquivRealOfIsReal hwr).symm.continuous)
      (Matrix.single a b (1 : ℝ))
  else
    let hwc := NumberField.InfinitePlace.not_isReal_iff_isComplex.mp hwr
    admPlaceLeftLie (InfinitePlace.Completion.ringEquivComplexOfIsComplex hwc)
      (show Continuous (InfinitePlace.Completion.ringEquivComplexOfIsComplex hwc) from
        (InfinitePlace.Completion.isometryEquivComplexOfIsComplex hwc).continuous)
      (show Continuous (InfinitePlace.Completion.ringEquivComplexOfIsComplex hwc).symm from
        (InfinitePlace.Completion.isometryEquivComplexOfIsComplex hwc).symm.continuous)
      (if s then Complex.I • Matrix.single a b (1 : ℂ) else Matrix.single a b (1 : ℂ))

/-- Definitional real/complex case split formula for `admSingleNilEnd`. -/
theorem admSingleNilEnd_def {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (w : InfinitePlace F) (a b : Fin n) (s : Bool) :
    admSingleNilEnd w a b s =
      @dite _ w.IsReal (Classical.propDecidable w.IsReal)
        (fun hwr ↦ if s then 0
          else admPlaceLeftLie (InfinitePlace.Completion.ringEquivRealOfIsReal hwr)
            (InfinitePlace.Completion.isometryEquivRealOfIsReal hwr).continuous
            (InfinitePlace.Completion.isometryEquivRealOfIsReal hwr).symm.continuous
            (Matrix.single a b (1 : ℝ)))
        (fun hwr ↦
          let hwc := NumberField.InfinitePlace.not_isReal_iff_isComplex.mp hwr
          admPlaceLeftLie (InfinitePlace.Completion.ringEquivComplexOfIsComplex hwc)
            (InfinitePlace.Completion.isometryEquivComplexOfIsComplex hwc).continuous
            (InfinitePlace.Completion.isometryEquivComplexOfIsComplex hwc).symm.continuous
            (if s then Complex.I • Matrix.single a b (1 : ℂ)
              else Matrix.single a b (1 : ℂ))) := by rfl

/-- Entry formula for `leviCenterRealMat`. -/
@[simp, grind =]
theorem leviCenterRealMat_apply (n j : ℕ) (i k : Fin n) :
    leviCenterRealMat n j i k = if i = k ∧ i.1 < j then 1 else 0 := by
  simp only [leviCenterRealMat, Matrix.sum_apply]
  by_cases hik : i = k
  · subst hik
    by_cases hij : i.1 < j
    · rw [Finset.sum_eq_single i]
      · simp [hij]
      · intro a _ hai
        simp [Matrix.single, hai]
      · intro hi
        exact False.elim (hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hij⟩))
    · simp only [true_and, hij, ↓reduceIte]
      refine Finset.sum_eq_zero fun a ha ↦ ?_
      have hai : a ≠ i := fun h ↦ hij (h ▸ (Finset.mem_filter.mp ha).2)
      simp [Matrix.single, hai]
  · simp only [hik, false_and, ↓reduceIte]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    have hne : ¬ (a = i ∧ a = k) := fun h ↦ hik (h.1.symm.trans h.2)
    simp [Matrix.single, hne]

/-- Entry formula for `leviCenterComplexMat`. -/
@[simp, grind =]
theorem leviCenterComplexMat_apply (n j : ℕ) (i k : Fin n) :
    leviCenterComplexMat n j i k = if i = k ∧ i.1 < j then 1 else 0 := by
  simp only [leviCenterComplexMat, Matrix.sum_apply]
  by_cases hik : i = k
  · subst hik
    by_cases hij : i.1 < j
    · rw [Finset.sum_eq_single i]
      · simp [hij]
      · intro a _ hai
        simp [Matrix.single, hai]
      · intro hi
        exact False.elim (hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hij⟩))
    · simp only [true_and, hij, ↓reduceIte]
      refine Finset.sum_eq_zero fun a ha ↦ ?_
      have hai : a ≠ i := fun h ↦ hij (h ▸ (Finset.mem_filter.mp ha).2)
      simp [Matrix.single, hai]
  · simp only [hik, false_and, ↓reduceIte]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    have hne : ¬ (a = i ∧ a = k) := fun h ↦ hik (h.1.symm.trans h.2)
    simp [Matrix.single, hne]

/-- Formula for `admRealLeviEnd` at a real infinite place. -/
theorem admRealLeviEnd_of_isReal {F : Type*} [Field F] [NumberField F] {n : ℕ}
    {w : InfinitePlace F} (hwr : w.IsReal) (j : ℕ) :
    admRealLeviEnd (n := n) w j =
      admPlaceLeftLie (InfinitePlace.Completion.ringEquivRealOfIsReal hwr)
        (InfinitePlace.Completion.isometryEquivRealOfIsReal hwr).continuous
        (InfinitePlace.Completion.isometryEquivRealOfIsReal hwr).symm.continuous
        (leviCenterRealMat n j) := by
  simp [admRealLeviEnd, hwr]

/-- Formula for `admRealLeviEnd` at a complex infinite place. -/
theorem admRealLeviEnd_of_isComplex {F : Type*} [Field F] [NumberField F] {n : ℕ}
    {w : InfinitePlace F} (hwc : w.IsComplex) (j : ℕ) :
    admRealLeviEnd (n := n) w j =
      admPlaceLeftLie (InfinitePlace.Completion.ringEquivComplexOfIsComplex hwc)
        (InfinitePlace.Completion.isometryEquivComplexOfIsComplex hwc).continuous
        (InfinitePlace.Completion.isometryEquivComplexOfIsComplex hwc).symm.continuous
        (leviCenterComplexMat n j) := by
  have hnr : ¬ w.IsReal := NumberField.InfinitePlace.not_isReal_iff_isComplex.mpr hwc
  simp [admRealLeviEnd, hnr]

/-- Formula for `admSingleNilEnd` at a real infinite place. -/
theorem admSingleNilEnd_of_isReal {F : Type*} [Field F] [NumberField F] {n : ℕ}
    {w : InfinitePlace F} (hwr : w.IsReal) (a b : Fin n) (s : Bool) :
    admSingleNilEnd w a b s =
      if s then 0
      else admPlaceLeftLie (InfinitePlace.Completion.ringEquivRealOfIsReal hwr)
        (InfinitePlace.Completion.isometryEquivRealOfIsReal hwr).continuous
        (InfinitePlace.Completion.isometryEquivRealOfIsReal hwr).symm.continuous
        (Matrix.single a b (1 : ℝ)) := by
  simp [admSingleNilEnd, hwr]

/-- Formula for `admSingleNilEnd` at a complex infinite place. -/
theorem admSingleNilEnd_of_isComplex {F : Type*} [Field F] [NumberField F] {n : ℕ}
    {w : InfinitePlace F} (hwc : w.IsComplex) (a b : Fin n) (s : Bool) :
    admSingleNilEnd w a b s =
      admPlaceLeftLie (InfinitePlace.Completion.ringEquivComplexOfIsComplex hwc)
        (InfinitePlace.Completion.isometryEquivComplexOfIsComplex hwc).continuous
        (InfinitePlace.Completion.isometryEquivComplexOfIsComplex hwc).symm.continuous
        (if s then Complex.I • Matrix.single a b (1 : ℂ) else Matrix.single a b (1 : ℂ)) := by
  have hnr : ¬ w.IsReal := NumberField.InfinitePlace.not_isReal_iff_isComplex.mpr hwc
  simp [admSingleNilEnd, hnr]

private lemma admPlaceLeftLie_conj_ringEquiv {F : Type*} [Field F] [NumberField F] {n : ℕ}
    {w : InfinitePlace F} {e : w.Completion ≃+* ℂ} (he : Continuous e) (he_symm : Continuous e.symm)
    (X : Matrix (Fin n) (Fin n) ℂ) :
    admPlaceLeftLie (e.trans Complex.conjAe.toRingEquiv)
      (Complex.continuous_conj.comp he) (he_symm.comp Complex.continuous_conj) X =
      admPlaceLeftLie e he he_symm (X.map (starRingEnd ℂ)) := by
  let e_bar := e.trans Complex.conjAe.toRingEquiv
  have he_b : Continuous e_bar := Complex.continuous_conj.comp he
  have hes_b : Continuous e_bar.symm := he_symm.comp Complex.continuous_conj
  let eqv := placeMixedMatEquiv n e he he_symm
  let eqv_b := placeMixedMatEquiv n e_bar he_b hes_b
  apply LinearMap.ext fun φ ↦ Subtype.ext <| funext fun A ↦ ?_
  have h1 : (eqv_b A).1 = (eqv A).1.map (starRingEnd ℂ) := Matrix.ext fun _ _ ↦ rfl
  have hsymm_dir : ∀ N : Matrix (Fin n) (Fin n) ℂ,
      eqv_b.symm (N, 0) = eqv.symm (N.map (starRingEnd ℂ), 0) := fun N ↦ by
    apply eqv.injective
    rw [eqv.apply_symm_apply]
    refine Prod.ext (Matrix.ext fun i j ↦ ?_) (funext fun i ↦ funext fun j ↦ ?_)
    · have hb := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ ↦ starRingEnd ℂ (M i j))
        (congrArg Prod.fst (eqv_b.apply_symm_apply (N, 0)))
      change (placeMixedMatEquiv n e he he_symm (eqv_b.symm (N, 0))).1 i j = starRingEnd ℂ (N i j)
      dsimp only [eqv_b] at hb
      rw [← hb, placeMixedMatEquiv_fst_apply, placeMixedMatEquiv_fst_apply]
      exact (RingEquiv.symm_apply_apply Complex.conjAe.toRingEquiv _).symm
    · exact congrArg (fun B : AwayMixedMat F n w ↦ B i j)
        (show (eqv (eqv_b.symm (N, 0))).2 = 0 from
          congrArg Prod.snd (eqv_b.apply_symm_apply (N, 0)))
  have hmat_mul : (X * (eqv_b A).1).map (starRingEnd ℂ) =
      X.map (starRingEnd ℂ) * (eqv A).1 :=
    Matrix.ext fun i j ↦ by simp [h1, Matrix.mul_apply, map_sum, map_mul]
  simp only [admPlaceLeftLie_apply]
  change -fderiv ℝ φ.1 A (eqv_b.symm (X * (eqv_b A).1, 0)) =
    -fderiv ℝ φ.1 A (eqv.symm (X.map (starRingEnd ℂ) * (eqv A).1, 0))
  rw [hsymm_dir, hmat_mul]

private lemma commute_admUEAEndHol_conj {F : Type*} [Field F] [NumberField F] {n : ℕ}
    {w : InfinitePlace F} {e : w.Completion ≃+* ℂ} (he : Continuous e) (he_symm : Continuous e.symm)
    (Z₁ Z₂ : UniversalEnvelopingAlgebra ℂ (Matrix (Fin n) (Fin n) ℂ)) :
    Commute (admUEAEndHol e he he_symm Z₁)
      (admUEAEndHol (e.trans Complex.conjAe.toRingEquiv)
        (Complex.continuous_conj.comp he) (he_symm.comp Complex.continuous_conj) Z₂) := by
  let e_bar := e.trans Complex.conjAe.toRingEquiv
  have he_b : Continuous e_bar := Complex.continuous_conj.comp he
  have hes_b : Continuous e_bar.symm := he_symm.comp Complex.continuous_conj
  let D₁ := admUEAEndHol (n := n) e he he_symm
  let D₂ := admUEAEndHol (n := n) e_bar he_b hes_b
  have hgen : ∀ X Y : Matrix (Fin n) (Fin n) ℂ,
      Commute (D₁ (UniversalEnvelopingAlgebra.ι ℂ X))
        (D₂ (UniversalEnvelopingAlgebra.ι ℂ Y)) := fun X Y ↦ by
    rw [commute_iff_eq, ← sub_eq_zero]
    let Ys := Y.map (starRingEnd ℂ)
    have hIYs : (Complex.I • Y).map (starRingEnd ℂ) = (-1 : ℝ) • (Complex.I • Ys) := by
      ext i j
      simp [Ys, Complex.conj_I]
    have hD₁ : D₁ (UniversalEnvelopingAlgebra.ι ℂ X) =
        (2⁻¹ : ℂ) • (admPlaceLeftLie e he he_symm X -
          Complex.I • admPlaceLeftLie e he he_symm (Complex.I • X)) :=
      UniversalEnvelopingAlgebra.lift_ι_apply _ _ X
    have hD₂ : D₂ (UniversalEnvelopingAlgebra.ι ℂ Y) =
        (2⁻¹ : ℂ) • (admPlaceLeftLie e he he_symm Ys +
          Complex.I • admPlaceLeftLie e he he_symm (Complex.I • Ys)) := by
      rw [show D₂ (UniversalEnvelopingAlgebra.ι ℂ Y) = _ from
          UniversalEnvelopingAlgebra.lift_ι_apply _ _ Y]
      simp only [LieHom.coe_mk]
      rw [admPlaceLeftLie_conj_ringEquiv he he_symm Y,
        admPlaceLeftLie_conj_ringEquiv he he_symm (Complex.I • Y), hIYs,
        admPlaceLeftLie_real_smul]
      push_cast
      module
    rw [hD₁, hD₂]
    let LX := admPlaceLeftLie e he he_symm X
    let LIX := admPlaceLeftLie e he he_symm (Complex.I • X)
    let LY := admPlaceLeftLie e he he_symm Ys
    let LIY := admPlaceLeftLie e he he_symm (Complex.I • Ys)
    have hc1 : LX * LY - LY * LX = admPlaceLeftLie e he he_symm (X * Ys - Ys * X) :=
      admPlaceLeftLie_commutator he he_symm X Ys
    have hc2 : LX * LIY - LIY * LX =
        admPlaceLeftLie e he he_symm (Complex.I • (X * Ys - Ys * X)) := by
      rw [admPlaceLeftLie_commutator]
      congr 1
      rw [Matrix.mul_smul, Matrix.smul_mul, smul_sub]
    have hc3 : LIX * LY - LY * LIX =
        admPlaceLeftLie e he he_symm (Complex.I • (X * Ys - Ys * X)) := by
      rw [admPlaceLeftLie_commutator]
      congr 1
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_sub]
    have hc4 : LIX * LIY - LIY * LIX =
        (-1 : ℂ) • admPlaceLeftLie e he he_symm (X * Ys - Ys * X) := by
      rw [admPlaceLeftLie_commutator]
      have hII : (Complex.I • X) * (Complex.I • Ys) - (Complex.I • Ys) * (Complex.I • X) =
          (-1 : ℝ) • (X * Ys - Ys * X) := by
        ext i j
        simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul,
          Complex.real_smul, Complex.ofReal_neg, Complex.ofReal_one]
        rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        linear_combination (X i l * Ys l j - Ys i l * X l j) * Complex.I_sq
      rw [hII, admPlaceLeftLie_real_smul]
      push_cast
      rfl
    have hexpand : (2⁻¹ : ℂ) • (LX - Complex.I • LIX) * ((2⁻¹ : ℂ) • (LY + Complex.I • LIY)) -
        (2⁻¹ : ℂ) • (LY + Complex.I • LIY) * ((2⁻¹ : ℂ) • (LX - Complex.I • LIX)) =
        (4⁻¹ : ℂ) • ((LX * LY - LY * LX) + Complex.I • (LX * LIY - LIY * LX) -
          Complex.I • (LIX * LY - LY * LIX) +
          (-Complex.I * Complex.I) • (LIX * LIY - LIY * LIX)) := by
      apply LinearMap.ext fun φ ↦ Subtype.ext <| funext fun A ↦ ?_
      simp only [Module.End.mul_eq_comp, LinearMap.comp_apply, LinearMap.add_apply,
        LinearMap.sub_apply, LinearMap.smul_apply, map_add, map_sub, LinearMap.map_smul,
        Submodule.coe_add, Submodule.coe_sub, Submodule.coe_smul_of_tower,
        Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hexpand, hc1, hc2, hc3, hc4]
    have hII1 : -Complex.I * Complex.I = (1 : ℂ) := by
      rw [neg_mul, Complex.I_mul_I, neg_neg]
    rw [hII1, one_smul]
    module
  refine uea_induction (P := fun Z₁ ↦ Commute (D₁ Z₁) (D₂ Z₂))
    (fun r ↦ by rw [AlgHom.commutes]; exact Algebra.commutes r (D₂ Z₂))
    (fun X ↦ uea_induction (P := fun Z₂ ↦ Commute (D₁ (UniversalEnvelopingAlgebra.ι ℂ X)) (D₂ Z₂))
      (fun r ↦ by rw [AlgHom.commutes]; exact (Algebra.commutes r _).symm)
      (fun Y ↦ hgen X Y)
      (fun a b ha hb ↦ by rw [map_mul]; exact ha.mul_right hb)
      (fun a b ha hb ↦ by rw [map_add]; exact ha.add_right hb) Z₂)
    (fun a b ha hb ↦ by rw [map_mul]; exact ha.mul_left hb)
    (fun a b ha hb ↦ by rw [map_add]; exact ha.add_left hb) Z₁

private lemma exists_uea_capelli_poly_smoothCuspForm
    {F : Type*} [Field F] [NumberField F] {n : ℕ} (j : ℕ)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ω : HeckeCharacter F} {π : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 F) F)) H}
    (hπ : IsUnitaryCuspidalAutomorphicRep ω π)
    {Q : Polynomial (gelfandCenterSubalgebra n)} (hQ_monic : Q.Monic)
    (D : UniversalEnvelopingAlgebra ℂ (Matrix (Fin n) (Fin n) ℂ) →ₐ[ℂ]
      Module.End ℂ (admBumpSubmodule F n))
    (hscal : ∀ c : gelfandCenterSubalgebra n, ∃ χ : ℂ, ∀ (φ : admBumpSubmodule F n)
      {Kf : Subgroup (GL (Fin n) (FiniteAdeleRing (𝓞 F) F))}, IsOpenCompactSubgroup Kf →
      ∀ (x : H) (g : GL (Fin n) (AdeleRing (𝓞 F) F)),
        smoothCuspForm ω π (haarWeightEquiv (D c.1 φ)).1 Kf x g =
          χ * smoothCuspForm ω π (haarWeightEquiv φ).1 Kf x g) :
    ∃ (P : Polynomial ℂ) (χ_k : ℕ → ℂ),
      P.Monic ∧
      Polynomial.aeval (D (parabolicLeviCenter n j)) P =
        D (Polynomial.eval (parabolicLeviCenter n j)
            (Q.map (gelfandCenterSubalgebra n).val.toRingHom)) +
          ∑ k ∈ Finset.range (Q.natDegree + 1),
            (χ_k k • (1 : Module.End ℂ (admBumpSubmodule F n)) - D (Q.coeff k).1) *
              D (parabolicLeviCenter n j) ^ k ∧
      ∀ k ≤ Q.natDegree, ∀ (φ : admBumpSubmodule F n)
        {Kf : Subgroup (GL (Fin n) (FiniteAdeleRing (𝓞 F) F))}, IsOpenCompactSubgroup Kf →
        ∀ (x : H) (g : GL (Fin n) (AdeleRing (𝓞 F) F)),
          smoothCuspForm ω π
            (haarWeightEquiv
              (((χ_k k • (1 : Module.End ℂ (admBumpSubmodule F n)) - D (Q.coeff k).1)) φ)).1
            Kf x g = 0 := by
  classical
  choose χ_fn hχ_fn using hscal
  let χ_k : ℕ → ℂ := fun k ↦ if k = Q.natDegree then 1 else χ_fn (Q.coeff k)
  let P : Polynomial ℂ :=
    ∑ k ∈ Finset.range (Q.natDegree + 1), Polynomial.monomial k (χ_k k)
  have hP_deg_le : P.natDegree ≤ Q.natDegree := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk ↦ ?_
    exact (Polynomial.natDegree_monomial_le (χ_k k)).trans
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
  have hP_coeff : ∀ k ≤ Q.natDegree, P.coeff k = χ_k k := fun k hk ↦ by
    dsimp only [P]
    rw [← Polynomial.lcoeff_apply, map_sum, Finset.sum_eq_single k]
    · simp
    · intro l _ hlk
      rw [Polynomial.lcoeff_apply]; exact Polynomial.coeff_monomial_of_ne _ hlk.symm
    · exact fun h ↦ False.elim (h (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)))
  have hP_top : P.coeff Q.natDegree = 1 := by
    rw [hP_coeff Q.natDegree le_rfl]
    simp [χ_k]
  have hP_monic : P.Monic := by
    have hd_ge : Q.natDegree ≤ P.natDegree :=
      Polynomial.le_natDegree_of_ne_zero (hP_top ▸ one_ne_zero)
    rw [Polynomial.Monic, Polynomial.leadingCoeff, le_antisymm hP_deg_le hd_ge, hP_top]
  refine ⟨P, χ_k, hP_monic, ?_, fun k _ φ {Kf} hKf x g ↦ ?_⟩
  · have haev_P : Polynomial.aeval (D (parabolicLeviCenter n j)) P =
        ∑ k ∈ Finset.range (Q.natDegree + 1),
          χ_k k • D (parabolicLeviCenter n j) ^ k := by
      dsimp only [P]
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    have heval_Q : D (Polynomial.eval (parabolicLeviCenter n j)
          (Q.map (gelfandCenterSubalgebra n).val.toRingHom)) =
        ∑ k ∈ Finset.range (Q.natDegree + 1),
          D (Q.coeff k).1 * D (parabolicLeviCenter n j) ^ k := by
      rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range, map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_mul, map_pow]
      rfl
    rw [haev_P, heval_Q, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [sub_mul (α := Module.End ℂ (admBumpSubmodule F n)), Algebra.smul_mul_assoc,
      one_mul (M := Module.End ℂ (admBumpSubmodule F n)),
      add_sub_cancel (G := Module.End ℂ (admBumpSubmodule F n))]
  · by_cases htop : k = Q.natDegree
    · subst htop
      have hc1 : (Q.leadingCoeff).1 = 1 := congrArg Subtype.val hQ_monic
      have h0 : (χ_k Q.natDegree • (1 : Module.End ℂ (admBumpSubmodule F n)) -
          D (Q.coeff Q.natDegree).1) = 0 := by
        have hχ1 : χ_k Q.natDegree = 1 := by simp [χ_k]
        have hD1 : D (Q.coeff Q.natDegree).1 = 1 := by
          rw [← Polynomial.leadingCoeff, hc1, map_one]
        rw [hχ1, one_smul, hD1, sub_self (G := Module.End ℂ (admBumpSubmodule F n))]
      rw [h0, LinearMap.zero_apply, map_zero, smoothCuspForm_adm_zero hπ hKf]
    · have hχ_eq : χ_k k = χ_fn (Q.coeff k) := by simp [χ_k, htop]
      have hsub : (χ_k k • (1 : Module.End ℂ (admBumpSubmodule F n)) - D (Q.coeff k).1) φ =
          χ_k k • φ + (-1 : ℂ) • D (Q.coeff k).1 φ := by
        ext A
        simp only [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self,
          Submodule.coe_add, Submodule.coe_sub, Submodule.coe_smul_of_tower,
          Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        ring
      rw [hsub, map_add, LinearEquiv.map_smul, LinearEquiv.map_smul,
        smoothCuspForm_adm_add hπ _ _ hKf, smoothCuspForm_adm_smul hπ _ _ hKf,
        smoothCuspForm_adm_smul hπ _ _ hKf, hχ_fn (Q.coeff k) φ hKf x g, hχ_eq]
      ring

/-- **Archimedean Parabolic Capelli Levi-Center Decomposition Theorem**: at every real or complex
place $w$ of $F$ and every split $j$, there exist a monic polynomial $P \in \mathbb{C}[T]$ and
$\mathbb{C}$-linear endomorphisms $T_{a, b, s}$ of `admBumpSubmodule F n` (depending only on
$(\omega, \pi, w, j)$) expressing $P(\text{`admRealLeviEnd w j`})$ on `smoothCuspForm` as a finite
sum of single-entry upper-nilpotent Lie derivatives `admSingleNilEnd w a b s` with $a < j \le b$. -/
theorem exists_archPlace_capelli_leviCenter_decomp {F : Type*} [Field F] [NumberField F] {n : ℕ}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ω : HeckeCharacter F} {π : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 F) F)) H}
    (hπ : IsUnitaryCuspidalAutomorphicRep ω π) (w : InfinitePlace F) (j : ℕ) :
    ∃ (P : Polynomial ℂ) (T : Fin n → Fin n → Bool → Module.End ℂ (admBumpSubmodule F n)),
      P.Monic ∧
      (∀ (a b : Fin n) (s : Bool), IsShiftDecomposableEnd (T a b s)) ∧
      ∀ (φ : admBumpSubmodule F n)
        {Kf : Subgroup (GL (Fin n) (FiniteAdeleRing (𝓞 F) F))}, IsOpenCompactSubgroup Kf →
        ∀ (x : H) (g : GL (Fin n) (AdeleRing (𝓞 F) F)),
          smoothCuspForm ω π
              (haarWeightEquiv
                ((Polynomial.aeval (R := ℂ) (admRealLeviEnd (F := F) (n := n) w j) P) φ)).1
              Kf x g =
            ∑ a ∈ Finset.univ.filter (fun a : Fin n ↦ a.1 < j),
              ∑ b ∈ Finset.univ.filter (fun b : Fin n ↦ j ≤ b.1),
                ∑ s : Bool,
                  smoothCuspForm ω π
                    (haarWeightEquiv (admSingleNilEnd w a b s (T a b s φ))).1 Kf x g := by
  classical
  obtain ⟨Q, u, hQ_monic, hQ_id⟩ := exists_monic_parabolicLeviCenter_decomp n j
  by_cases hwr : w.IsReal
  · let e := InfinitePlace.Completion.ringEquivRealOfIsReal hwr
    have he : Continuous e :=
      (InfinitePlace.Completion.isometryEquivRealOfIsReal hwr).continuous
    have hes : Continuous e.symm :=
      (InfinitePlace.Completion.isometryEquivRealOfIsReal hwr).symm.continuous
    let D := admUEAEndReal (n := n) e he hes
    obtain ⟨P, χ_k, hP_monic, hdecomp, herr0⟩ :=
      exists_uea_capelli_poly_smoothCuspForm j hπ hQ_monic D fun c ↦
        exists_central_scalar_smoothCuspForm_real hπ he hes fun u_r ↦ by
          rw [ueaAdjointReal_apply]
          exact ueaAdjoint_mem_gelfandCenterSubalgebra c _
    have hlevi_eq : admRealLeviEnd w j = D (parabolicLeviCenter n j) := by
      simp only [admRealLeviEnd, hwr, ↓reduceDIte, parabolicLeviCenter_def, map_sum]
      have h1 : ∀ a : Fin n, D (UniversalEnvelopingAlgebra.ι ℂ (Matrix.single a a 1)) =
          admPlaceLeftLie e he hes (Matrix.single a a 1) := fun a ↦ by
        have hre : (Matrix.single a a (1 : ℂ)).map Complex.re = Matrix.single a a (1 : ℝ) :=
          Matrix.ext fun i k ↦ by
            rcases eq_or_ne a i with rfl | hai <;> rcases eq_or_ne a k with rfl | hak <;>
              simp [Matrix.single, *]
        have him : (Matrix.single a a (1 : ℂ)).map Complex.im = 0 :=
          Matrix.ext fun i k ↦ by
            rcases eq_or_ne a i with rfl | hai <;> rcases eq_or_ne a k with rfl | hak <;>
              simp [Matrix.single, *]
        have h0 : admPlaceLeftLie e he hes (0 : Matrix (Fin n) (Fin n) ℝ) = 0 := by
          have := admPlaceLeftLie_real_smul he hes 0 (1 : Matrix (Fin n) (Fin n) ℝ)
          simpa using this
        dsimp only [D]
        rw [admUEAEndReal_ι, hre, him, h0, smul_zero, add_zero]
      simp_rw [h1]
      dsimp only [leviCenterRealMat]
      induction (Finset.univ.filter (fun a : Fin n ↦ a.1 < j)) using Finset.induction_on with
      | empty =>
          have h0 := admPlaceLeftLie_real_smul he hes 0 (1 : Matrix (Fin n) (Fin n) ℝ)
          simpa using h0
      | insert a s ha ih =>
          rw [Finset.sum_insert ha, admPlaceLeftLie_add, ih, Finset.sum_insert ha]
    let T : Fin n → Fin n → Bool → Module.End ℂ (admBumpSubmodule F n) :=
      fun a b s ↦ if s then 0 else D (u a b)
    have hT_sd : ∀ a b s, IsShiftDecomposableEnd (T a b s) := fun a b s ↦ by
      dsimp only [T]
      split_ifs
      · exact (shiftDecomposableSubalgebra F n).zero_mem
      · exact admUEAEndReal_mem_shiftDecomposable he hes (u a b)
    refine ⟨P, T, hP_monic, hT_sd, fun φ {Kf} hKf x g ↦ ?_⟩
    rw [hlevi_eq, hdecomp, hQ_id, LinearMap.add_apply, map_add,
      smoothCuspForm_adm_add hπ _ _ hKf]
    have hkill : smoothCuspForm ω π
        (haarWeightEquiv
          ((∑ k ∈ Finset.range (Q.natDegree + 1),
            (χ_k k • (1 : Module.End ℂ (admBumpSubmodule F n)) - D (Q.coeff k).1) *
              D (parabolicLeviCenter n j) ^ k) φ)).1 Kf x g = 0 := by
      have hsum_ap : (∑ k ∈ Finset.range (Q.natDegree + 1),
          (χ_k k • (1 : Module.End ℂ (admBumpSubmodule F n)) - D (Q.coeff k).1) *
            D (parabolicLeviCenter n j) ^ k) φ =
          ∑ k ∈ Finset.range (Q.natDegree + 1),
            (χ_k k • (1 : Module.End ℂ (admBumpSubmodule F n)) - D (Q.coeff k).1)
              ((D (parabolicLeviCenter n j) ^ k) φ) := by
        simp [LinearMap.sum_apply]
      rw [hsum_ap, map_sum, smoothCuspForm_adm_sum hπ hKf]
      exact Finset.sum_eq_zero fun k hk ↦
        herr0 k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) _ hKf x g
    rw [hkill, add_zero, map_sum, LinearMap.sum_apply, map_sum, smoothCuspForm_adm_sum hπ hKf]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [map_sum, LinearMap.sum_apply, map_sum, smoothCuspForm_adm_sum hπ hKf]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hEab : D (UniversalEnvelopingAlgebra.ι ℂ (Matrix.single a b 1)) =
        admSingleNilEnd w a b false := by
      simp only [admSingleNilEnd, hwr, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
      have hre : (Matrix.single a b (1 : ℂ)).map Complex.re = Matrix.single a b (1 : ℝ) :=
        Matrix.ext fun i k ↦ by
          rcases eq_or_ne a i with rfl | hai <;> rcases eq_or_ne b k with rfl | hbk <;>
            simp [Matrix.single, *]
      have him : (Matrix.single a b (1 : ℂ)).map Complex.im = 0 :=
        Matrix.ext fun i k ↦ by
          rcases eq_or_ne a i with rfl | hai <;> rcases eq_or_ne b k with rfl | hbk <;>
            simp [Matrix.single, *]
      have h0 := admPlaceLeftLie_real_smul he hes 0 (1 : Matrix (Fin n) (Fin n) ℝ)
      dsimp only [D]
      rw [admUEAEndReal_ι, hre, him, show admPlaceLeftLie e he hes 0 = 0 by simpa using h0,
        smul_zero, add_zero]
    rw [map_mul, Module.End.mul_eq_comp, LinearMap.comp_apply, hEab, Fintype.sum_bool]
    simp only [T, ↓reduceIte, Bool.false_eq_true, LinearMap.zero_apply, map_zero]
    rw [smoothCuspForm_adm_zero hπ hKf, zero_add]
  · have hwc : w.IsComplex := NumberField.InfinitePlace.not_isReal_iff_isComplex.mp hwr
    let e := InfinitePlace.Completion.ringEquivComplexOfIsComplex hwc
    have he : Continuous e :=
      (InfinitePlace.Completion.isometryEquivComplexOfIsComplex hwc).continuous
    have hes : Continuous e.symm :=
      (InfinitePlace.Completion.isometryEquivComplexOfIsComplex hwc).symm.continuous
    let e_bar := e.trans Complex.conjAe.toRingEquiv
    have he_b : Continuous e_bar := Complex.continuous_conj.comp he
    have hes_b : Continuous e_bar.symm := hes.comp Complex.continuous_conj
    let D₁ := admUEAEndHol (n := n) e he hes
    let D₂ := admUEAEndHol (n := n) e_bar he_b hes_b
    obtain ⟨P₁, χ₁, hP₁_m, hd₁, herr₁⟩ :=
      exists_uea_capelli_poly_smoothCuspForm j hπ hQ_monic D₁ fun c ↦
        exists_central_scalar_smoothCuspForm_complex hπ he hes
          (ueaAdjoint_mem_gelfandCenterSubalgebra c)
    obtain ⟨P₂, χ₂, hP₂_m, hd₂, herr₂⟩ :=
      exists_uea_capelli_poly_smoothCuspForm j hπ hQ_monic D₂ fun c ↦
        exists_central_scalar_smoothCuspForm_complex hπ he_b hes_b
          (ueaAdjoint_mem_gelfandCenterSubalgebra c)
    obtain ⟨P, R₁, R₂, hP_monic, hP_id⟩ := exists_monic_bivariate_add_mem_ideal hP₁_m hP₂_m
    let A₁ := D₁ (parabolicLeviCenter n j)
    let A₂ := D₂ (parabolicLeviCenter n j)
    have hcomm_A : Commute A₁ A₂ := commute_admUEAEndHol_conj he hes _ _
    have hsum_A : A₁ + A₂ = admRealLeviEnd w j := by
      simp only [admRealLeviEnd, hwr, ↓reduceDIte]
      have hH_ι : parabolicLeviCenter n j =
          UniversalEnvelopingAlgebra.ι ℂ (leviCenterComplexMat n j) := by
        rw [parabolicLeviCenter_def, leviCenterComplexMat, map_sum]
      have hstar_H : (leviCenterComplexMat n j).map (starRingEnd ℂ) = leviCenterComplexMat n j := by
        ext i k
        simp only [leviCenterComplexMat, Matrix.map_apply, Matrix.sum_apply]
        rw [map_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rcases eq_or_ne a i with rfl | hai <;> rcases eq_or_ne a k with rfl | hak <;>
          simp [Matrix.single, *]
      have hstar_IH : (Complex.I • leviCenterComplexMat n j).map (starRingEnd ℂ) =
          (-1 : ℝ) • (Complex.I • leviCenterComplexMat n j) := by
        have h1 : (Complex.I • leviCenterComplexMat n j).map (starRingEnd ℂ) =
            (-Complex.I) • (leviCenterComplexMat n j).map (starRingEnd ℂ) :=
          Matrix.ext fun i k ↦ by
            simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul,
              Complex.conj_I, neg_mul]
        rw [h1, hstar_H]
        ext i k
        simp
      dsimp only [A₁, A₂]
      rw [hH_ι]
      dsimp only [D₁, D₂]
      rw [admUEAEndHol_ι, admUEAEndHol_ι, admPlaceLeftLie_conj_ringEquiv he hes,
        admPlaceLeftLie_conj_ringEquiv he hes, hstar_H, hstar_IH, admPlaceLeftLie_real_smul]
      push_cast
      norm_num
      module
    let ev := commEvalBivariate (E := Module.End ℂ (admBumpSubmodule F n)) hcomm_A
    have hev_P : Polynomial.aeval (R := ℂ) (admRealLeviEnd (F := F) (n := n) w j) P =
        ev R₁ * Polynomial.aeval (R := ℂ) A₁ P₁ + ev R₂ * Polynomial.aeval (R := ℂ) A₂ P₂ := by
      have h := congrArg ev hP_id
      have haev_comp : ∀ (q : MvPolynomial (Fin 2) ℂ) (Q₀ : Polynomial ℂ),
          ev (Polynomial.aeval q Q₀) = Polynomial.aeval (ev q) Q₀ := fun q Q₀ ↦
        (Polynomial.aeval_algHom_apply ev q Q₀).symm
      rw [haev_comp, map_add,
        commEvalBivariate_X0 (E := Module.End ℂ (admBumpSubmodule F n)),
        commEvalBivariate_X1 (E := Module.End ℂ (admBumpSubmodule F n)), hsum_A,
        map_add, map_mul, map_mul, haev_comp, haev_comp,
        commEvalBivariate_X0 (E := Module.End ℂ (admBumpSubmodule F n)),
        commEvalBivariate_X1 (E := Module.End ℂ (admBumpSubmodule F n))] at h
      exact h
    let shiftR₁ : Module.End ℂ (admBumpSubmodule F n) :=
      R₁.coeff.sum fun m c ↦ algebraMap ℂ _ c *
        (D₁ ((parabolicLeviCenter n j + 1) ^ m 0) * A₂ ^ m 1)
    let shiftR₂ : Module.End ℂ (admBumpSubmodule F n) :=
      R₂.coeff.sum fun m c ↦ algebraMap ℂ _ c *
        (A₁ ^ m 0 * D₂ ((parabolicLeviCenter n j + 1) ^ m 1))
    have hpull₁ : ∀ {a b : Fin n}, a.1 < j → j ≤ b.1 →
        ev R₁ * D₁ (UniversalEnvelopingAlgebra.ι ℂ (Matrix.single a b 1)) =
          D₁ (UniversalEnvelopingAlgebra.ι ℂ (Matrix.single a b 1)) * shiftR₁ :=
      fun {a b} ha hb ↦ by
        change (R₁.coeff.sum fun m c ↦ algebraMap ℂ _ c * (A₁ ^ m 0 * A₂ ^ m 1)) * _ =
          _ * (R₁.coeff.sum fun m c ↦ _)
        rw [Finsupp.sum_mul, Finsupp.mul_sum]
        refine Finsupp.sum_congr fun m _ ↦ ?_
        let Eab := D₁ (UniversalEnvelopingAlgebra.ι ℂ (Matrix.single a b 1))
        have h1 : A₁ ^ m 0 * (A₂ ^ m 1 * Eab) =
            Eab * (D₁ ((parabolicLeviCenter n j + 1) ^ m 0) * A₂ ^ m 1) := by
          have hc_b : A₂ ^ m 1 * Eab = Eab * A₂ ^ m 1 :=
            ((commute_admUEAEndHol_conj he hes _ _).pow_right (m 1)).symm.eq
          have hc_a : A₁ ^ m 0 * Eab = Eab * D₁ ((parabolicLeviCenter n j + 1) ^ m 0) := by
            dsimp only [A₁, Eab]
            rw [← map_pow, ← map_mul, parabolicLeviCenter_pow_mul_single ha hb (m 0), map_mul]
          rw [hc_b, ← mul_assoc, hc_a, mul_assoc]
        have hsc := Algebra.commutes (R₁.coeff m) Eab
        calc algebraMap ℂ _ (R₁.coeff m) * (A₁ ^ m 0 * A₂ ^ m 1) * Eab
            = algebraMap ℂ _ (R₁.coeff m) * (A₁ ^ m 0 * (A₂ ^ m 1 * Eab)) := by noncomm_ring
          _ = (algebraMap ℂ _ (R₁.coeff m) * Eab) *
                (D₁ ((parabolicLeviCenter n j + 1) ^ m 0) * A₂ ^ m 1) := by
              rw [h1]
              noncomm_ring
          _ = Eab * (algebraMap ℂ _ (R₁.coeff m) *
                (D₁ ((parabolicLeviCenter n j + 1) ^ m 0) * A₂ ^ m 1)) := by
              rw [hsc]
              noncomm_ring
    have hpull₂ : ∀ {a b : Fin n}, a.1 < j → j ≤ b.1 →
        ev R₂ * D₂ (UniversalEnvelopingAlgebra.ι ℂ (Matrix.single a b 1)) =
          D₂ (UniversalEnvelopingAlgebra.ι ℂ (Matrix.single a b 1)) * shiftR₂ :=
      fun {a b} ha hb ↦ by
        change (R₂.coeff.sum fun m c ↦ algebraMap ℂ _ c * (A₁ ^ m 0 * A₂ ^ m 1)) * _ =
          _ * (R₂.coeff.sum fun m c ↦ _)
        rw [Finsupp.sum_mul, Finsupp.mul_sum]
        refine Finsupp.sum_congr fun m _ ↦ ?_
        let Eab := D₂ (UniversalEnvelopingAlgebra.ι ℂ (Matrix.single a b 1))
        have h1 : A₁ ^ m 0 * (A₂ ^ m 1 * Eab) =
            Eab * (A₁ ^ m 0 * D₂ ((parabolicLeviCenter n j + 1) ^ m 1)) := by
          have hc_b : A₂ ^ m 1 * Eab = Eab * D₂ ((parabolicLeviCenter n j + 1) ^ m 1) := by
            dsimp only [A₂, Eab]
            rw [← map_pow, ← map_mul, parabolicLeviCenter_pow_mul_single ha hb (m 1), map_mul]
          have hc_a : A₁ ^ m 0 * Eab = Eab * A₁ ^ m 0 :=
            ((commute_admUEAEndHol_conj he hes _ _).pow_left (m 0)).eq
          rw [hc_b, ← mul_assoc, hc_a, mul_assoc]
        have hsc := Algebra.commutes (R₂.coeff m) Eab
        calc algebraMap ℂ _ (R₂.coeff m) * (A₁ ^ m 0 * A₂ ^ m 1) * Eab
            = algebraMap ℂ _ (R₂.coeff m) * (A₁ ^ m 0 * (A₂ ^ m 1 * Eab)) := by noncomm_ring
          _ = (algebraMap ℂ _ (R₂.coeff m) * Eab) *
                (A₁ ^ m 0 * D₂ ((parabolicLeviCenter n j + 1) ^ m 1)) := by
              rw [h1]
              noncomm_ring
          _ = Eab * (algebraMap ℂ _ (R₂.coeff m) *
                (A₁ ^ m 0 * D₂ ((parabolicLeviCenter n j + 1) ^ m 1))) := by
              rw [hsc]
              noncomm_ring
    let T : Fin n → Fin n → Bool → Module.End ℂ (admBumpSubmodule F n) := fun a b s ↦
      if s then
        (-(2⁻¹ * Complex.I)) • (shiftR₁ * D₁ (u a b)) +
          (2⁻¹ * Complex.I) • (shiftR₂ * D₂ (u a b))
      else
        (2⁻¹ : ℂ) • (shiftR₁ * D₁ (u a b)) + (2⁻¹ : ℂ) • (shiftR₂ * D₂ (u a b))
    have hR₁_sd : shiftR₁ ∈ shiftDecomposableSubalgebra F n := by
      dsimp only [shiftR₁]
      rw [Finsupp.sum]
      exact (shiftDecomposableSubalgebra F n).sum_mem fun m _ ↦
        (shiftDecomposableSubalgebra F n).mul_mem
          ((shiftDecomposableSubalgebra F n).algebraMap_mem _)
          ((shiftDecomposableSubalgebra F n).mul_mem
            (admUEAEndHol_mem_shiftDecomposable he hes _)
            ((shiftDecomposableSubalgebra F n).pow_mem
              (admUEAEndHol_mem_shiftDecomposable he_b hes_b _) _))
    have hR₂_sd : shiftR₂ ∈ shiftDecomposableSubalgebra F n := by
      dsimp only [shiftR₂]
      rw [Finsupp.sum]
      exact (shiftDecomposableSubalgebra F n).sum_mem fun m _ ↦
        (shiftDecomposableSubalgebra F n).mul_mem
          ((shiftDecomposableSubalgebra F n).algebraMap_mem _)
          ((shiftDecomposableSubalgebra F n).mul_mem
            ((shiftDecomposableSubalgebra F n).pow_mem
              (admUEAEndHol_mem_shiftDecomposable he hes _) _)
            (admUEAEndHol_mem_shiftDecomposable he_b hes_b _))
    have hT_sd : ∀ a b s, IsShiftDecomposableEnd (T a b s) := fun a b s ↦ by
      dsimp only [T]
      have hm1 := (shiftDecomposableSubalgebra F n).mul_mem hR₁_sd
        (admUEAEndHol_mem_shiftDecomposable he hes (u a b))
      have hm2 := (shiftDecomposableSubalgebra F n).mul_mem hR₂_sd
        (admUEAEndHol_mem_shiftDecomposable he_b hes_b (u a b))
      split_ifs
      · exact (shiftDecomposableSubalgebra F n).add_mem
          ((shiftDecomposableSubalgebra F n).smul_mem hm1 _)
          ((shiftDecomposableSubalgebra F n).smul_mem hm2 _)
      · exact (shiftDecomposableSubalgebra F n).add_mem
          ((shiftDecomposableSubalgebra F n).smul_mem hm1 _)
          ((shiftDecomposableSubalgebra F n).smul_mem hm2 _)
    refine ⟨P, T, hP_monic, hT_sd, fun φ {Kf} hKf x g ↦ ?_⟩
    have herr_kill : ∀ (R : MvPolynomial (Fin 2) ℂ)
        (E_fn B_fn : ℕ → Module.End ℂ (admBumpSubmodule F n)),
        (∀ k ≤ Q.natDegree, Commute (E_fn k) A₁ ∧ Commute (E_fn k) A₂ ∧
          ∀ ψ : admBumpSubmodule F n,
            smoothCuspForm ω π (haarWeightEquiv (E_fn k ψ)).1 Kf x g = 0) →
        smoothCuspForm ω π
          (haarWeightEquiv
            ((ev R * ∑ k ∈ Finset.range (Q.natDegree + 1), E_fn k * B_fn k) φ)).1 Kf x g = 0 :=
      fun R E_fn B_fn hEB ↦ by
        have hcomm_ev : ∀ k ≤ Q.natDegree, ev R * E_fn k = E_fn k * ev R := fun k hk ↦ by
          change (R.coeff.sum fun m c ↦ algebraMap ℂ _ c * (A₁ ^ m 0 * A₂ ^ m 1)) * E_fn k =
            E_fn k * (R.coeff.sum fun m c ↦ algebraMap ℂ _ c * (A₁ ^ m 0 * A₂ ^ m 1))
          rw [Finsupp.sum_mul, Finsupp.mul_sum]
          refine Finsupp.sum_congr fun m _ ↦ ?_
          have hc1 := ((hEB k hk).1.symm.pow_left (m 0)).eq
          have hc2 := ((hEB k hk).2.1.symm.pow_left (m 1)).eq
          have hsc := Algebra.commutes (R.coeff m) (E_fn k)
          calc algebraMap ℂ _ (R.coeff m) * (A₁ ^ m 0 * A₂ ^ m 1) * E_fn k
              = algebraMap ℂ _ (R.coeff m) * (A₁ ^ m 0 * (A₂ ^ m 1 * E_fn k)) := by noncomm_ring
            _ = algebraMap ℂ _ (R.coeff m) * ((A₁ ^ m 0 * E_fn k) * A₂ ^ m 1) := by
                rw [hc2]
                noncomm_ring
            _ = (algebraMap ℂ _ (R.coeff m) * E_fn k) * (A₁ ^ m 0 * A₂ ^ m 1) := by
                rw [hc1]
                noncomm_ring
            _ = E_fn k * (algebraMap ℂ _ (R.coeff m) * (A₁ ^ m 0 * A₂ ^ m 1)) := by
                rw [hsc]
                noncomm_ring
        have hsum_eq : (ev R * ∑ k ∈ Finset.range (Q.natDegree + 1), E_fn k * B_fn k) φ =
            ∑ k ∈ Finset.range (Q.natDegree + 1), E_fn k ((ev R * B_fn k) φ) := by
          rw [Finset.mul_sum, LinearMap.sum_apply]
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          rw [← mul_assoc, hcomm_ev k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)), mul_assoc]
          rfl
        rw [hsum_eq, map_sum, smoothCuspForm_adm_sum hπ hKf]
        exact Finset.sum_eq_zero fun k hk ↦
          (hEB k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))).2.2 _
    let E₁ : ℕ → Module.End ℂ (admBumpSubmodule F n) :=
      fun k ↦ χ₁ k • 1 - D₁ (Q.coeff k).1
    let E₂ : ℕ → Module.End ℂ (admBumpSubmodule F n) :=
      fun k ↦ χ₂ k • 1 - D₂ (Q.coeff k).1
    have hE₁_props : ∀ k ≤ Q.natDegree, Commute (E₁ k) A₁ ∧ Commute (E₁ k) A₂ ∧
        ∀ ψ, smoothCuspForm ω π (haarWeightEquiv (E₁ k ψ)).1 Kf x g = 0 := fun k hk ↦ by
      dsimp only [E₁]
      have hsc_c : ∀ X : Module.End ℂ (admBumpSubmodule F n),
          Commute (χ₁ k • (1 : Module.End ℂ (admBumpSubmodule F n))) X := fun X ↦ by
        rw [← Algebra.algebraMap_eq_smul_one]
        exact Algebra.commute_algebraMap_left (χ₁ k) X
      have hc11 : Commute (D₁ (Q.coeff k).1) A₁ := by
        rw [commute_iff_eq, ← map_mul, ← map_mul]
        exact congrArg D₁ (Subalgebra.mem_center_iff.mp
          (gelfandCenterSubalgebra_le_center n (Q.coeff k).2) _).symm
      have hc12 : Commute (D₁ (Q.coeff k).1) A₂ :=
        commute_admUEAEndHol_conj (n := n) he hes (Q.coeff k).1 (parabolicLeviCenter n j)
      refine ⟨?_, ?_, fun ψ ↦ herr₁ k hk ψ hKf x g⟩
      · rw [commute_iff_eq, sub_mul (α := Module.End ℂ (admBumpSubmodule F n)),
          mul_sub (α := Module.End ℂ (admBumpSubmodule F n)), (hsc_c A₁).eq, hc11.eq]
      · rw [commute_iff_eq, sub_mul (α := Module.End ℂ (admBumpSubmodule F n)),
          mul_sub (α := Module.End ℂ (admBumpSubmodule F n)), (hsc_c A₂).eq, hc12.eq]
    have hE₂_props : ∀ k ≤ Q.natDegree, Commute (E₂ k) A₁ ∧ Commute (E₂ k) A₂ ∧
        ∀ ψ, smoothCuspForm ω π (haarWeightEquiv (E₂ k ψ)).1 Kf x g = 0 := fun k hk ↦ by
      dsimp only [E₂]
      have hsc_c : ∀ X : Module.End ℂ (admBumpSubmodule F n),
          Commute (χ₂ k • (1 : Module.End ℂ (admBumpSubmodule F n))) X := fun X ↦ by
        rw [← Algebra.algebraMap_eq_smul_one]
        exact Algebra.commute_algebraMap_left (χ₂ k) X
      have hc21 : Commute (D₂ (Q.coeff k).1) A₁ :=
        (commute_admUEAEndHol_conj (n := n) he hes (parabolicLeviCenter n j) (Q.coeff k).1).symm
      have hc22 : Commute (D₂ (Q.coeff k).1) A₂ := by
        rw [commute_iff_eq, ← map_mul, ← map_mul]
        exact congrArg D₂ (Subalgebra.mem_center_iff.mp
          (gelfandCenterSubalgebra_le_center n (Q.coeff k).2) _).symm
      refine ⟨?_, ?_, fun ψ ↦ herr₂ k hk ψ hKf x g⟩
      · rw [commute_iff_eq, sub_mul (α := Module.End ℂ (admBumpSubmodule F n)),
          mul_sub (α := Module.End ℂ (admBumpSubmodule F n)), (hsc_c A₁).eq, hc21.eq]
      · rw [commute_iff_eq, sub_mul (α := Module.End ℂ (admBumpSubmodule F n)),
          mul_sub (α := Module.End ℂ (admBumpSubmodule F n)), (hsc_c A₂).eq, hc22.eq]
    let U_sum := ∑ a ∈ Finset.univ.filter (fun a : Fin n ↦ a.1 < j),
      ∑ b ∈ Finset.univ.filter (fun b : Fin n ↦ j ≤ b.1),
        UniversalEnvelopingAlgebra.ι ℂ (Matrix.single a b (1 : ℂ)) * u a b
    have hsplit : Polynomial.aeval (R := ℂ) (admRealLeviEnd (F := F) (n := n) w j) P =
        (ev R₁ * D₁ U_sum + ev R₂ * D₂ U_sum) +
          (ev R₁ * ∑ k ∈ Finset.range (Q.natDegree + 1), E₁ k * A₁ ^ k) +
          (ev R₂ * ∑ k ∈ Finset.range (Q.natDegree + 1), E₂ k * A₂ ^ k) := by
      rw [hev_P]
      have hd₁' : Polynomial.aeval A₁ P₁ =
          D₁ U_sum + ∑ k ∈ Finset.range (Q.natDegree + 1), E₁ k * A₁ ^ k := by
        simpa only [A₁, E₁, U_sum, hQ_id] using hd₁
      have hd₂' : Polynomial.aeval A₂ P₂ =
          D₂ U_sum + ∑ k ∈ Finset.range (Q.natDegree + 1), E₂ k * A₂ ^ k := by
        simpa only [A₂, E₂, U_sum, hQ_id] using hd₂
      rw [hd₁', hd₂', mul_add, mul_add]
      abel
    rw [hsplit, LinearMap.add_apply, map_add, smoothCuspForm_adm_add hπ _ _ hKf,
      herr_kill R₂ E₂ (fun k ↦ A₂ ^ k) hE₂_props, add_zero,
      LinearMap.add_apply, map_add, smoothCuspForm_adm_add hπ _ _ hKf,
      herr_kill R₁ E₁ (fun k ↦ A₁ ^ k) hE₁_props, add_zero]
    have hmain_op : ev R₁ * D₁ U_sum + ev R₂ * D₂ U_sum =
        ∑ a ∈ Finset.univ.filter (fun a : Fin n ↦ a.1 < j),
          ∑ b ∈ Finset.univ.filter (fun b : Fin n ↦ j ≤ b.1),
            ∑ s : Bool, admSingleNilEnd w a b s * T a b s := by
      dsimp only [U_sum]
      rw [map_sum, map_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      rw [map_sum, map_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b hb ↦ ?_
      have ha' : a.1 < j := (Finset.mem_filter.mp ha).2
      have hb' : j ≤ b.1 := (Finset.mem_filter.mp hb).2
      rw [map_mul, map_mul,
        ← mul_assoc (G := Module.End ℂ (admBumpSubmodule F n)) (ev R₁),
        hpull₁ ha' hb', mul_assoc (G := Module.End ℂ (admBumpSubmodule F n)),
        ← mul_assoc (G := Module.End ℂ (admBumpSubmodule F n)) (ev R₂),
        hpull₂ ha' hb', mul_assoc (G := Module.End ℂ (admBumpSubmodule F n))]
      let L_f := admSingleNilEnd w a b false
      let L_t := admSingleNilEnd w a b true
      have hLf_eq : L_f = admPlaceLeftLie e he hes (Matrix.single a b 1) := by
        simp only [L_f, admSingleNilEnd, hwr, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
        rfl
      have hLt_eq : L_t = admPlaceLeftLie e he hes (Complex.I • Matrix.single a b 1) := by
        simp only [L_t, admSingleNilEnd, hwr, ↓reduceDIte, ↓reduceIte]
        rfl
      have hD₁_E : D₁ (UniversalEnvelopingAlgebra.ι ℂ (Matrix.single a b 1)) =
          (2⁻¹ : ℂ) • (L_f - Complex.I • L_t) := by
        rw [hLf_eq, hLt_eq]
        exact UniversalEnvelopingAlgebra.lift_ι_apply _ _ _
      have hD₂_E : D₂ (UniversalEnvelopingAlgebra.ι ℂ (Matrix.single a b 1)) =
          (2⁻¹ : ℂ) • (L_f + Complex.I • L_t) := by
        have hconj1 : (Matrix.single a b (1 : ℂ)).map (starRingEnd ℂ) = Matrix.single a b 1 :=
          Matrix.ext fun i k ↦ by
            rcases eq_or_ne a i with rfl | hai <;> rcases eq_or_ne b k with rfl | hbk <;>
              simp [Matrix.single, *]
        have hconjI : (Complex.I • Matrix.single a b (1 : ℂ)).map (starRingEnd ℂ) =
            (-1 : ℝ) • (Complex.I • Matrix.single a b 1) :=
          Matrix.ext fun i k ↦ by
            rcases eq_or_ne a i with rfl | hai <;> rcases eq_or_ne b k with rfl | hbk <;>
              simp [Matrix.single, *, Complex.conj_I]
        dsimp only [D₂]
        rw [admUEAEndHol_ι, admPlaceLeftLie_conj_ringEquiv he hes,
          admPlaceLeftLie_conj_ringEquiv he hes,
          hconj1, hconjI, admPlaceLeftLie_real_smul, ← hLf_eq, ← hLt_eq]
        push_cast
        module
      rw [hD₁_E, hD₂_E, Fintype.sum_bool]
      dsimp only [T]
      simp only [↓reduceIte, Bool.false_eq_true]
      let M₁ := shiftR₁ * D₁ (u a b)
      let M₂ := shiftR₂ * D₂ (u a b)
      change ((2⁻¹ : ℂ) • (L_f - Complex.I • L_t)) * M₁ +
          ((2⁻¹ : ℂ) • (L_f + Complex.I • L_t)) * M₂ =
        L_t * ((-(2⁻¹ * Complex.I)) • M₁ + (2⁻¹ * Complex.I) • M₂) +
          L_f * ((2⁻¹ : ℂ) • M₁ + (2⁻¹ : ℂ) • M₂)
      apply LinearMap.ext fun ψ ↦ Subtype.ext <| funext fun A ↦ ?_
      simp only [Module.End.mul_eq_comp, LinearMap.comp_apply, LinearMap.add_apply,
        LinearMap.sub_apply, LinearMap.smul_apply, map_add, LinearMap.map_smul,
        Submodule.coe_add, Submodule.coe_sub, Submodule.coe_smul_of_tower,
        Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, neg_mul]
      ring
    rw [hmain_op, LinearMap.sum_apply, map_sum, smoothCuspForm_adm_sum hπ hKf]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [LinearMap.sum_apply, map_sum, smoothCuspForm_adm_sum hπ hKf]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [LinearMap.sum_apply, map_sum, smoothCuspForm_adm_sum hπ hKf]
    rfl

end CapelliBridge

end AutomorphicForm.RankinSelberg.AdelicRankinSelberg
end PaperLib
