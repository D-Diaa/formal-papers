/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.NumberTheory.NumberField.Basic
public import TauCeti.NumberTheory.ModularForms.EisensteinSeries.Bernoulli
public import TauCeti.NumberTheory.ModularForms.EisensteinSeries.WeightOne.Bernoulli
public import TauCeti.NumberTheory.ModularForms.EisensteinSeries.WeightOne.Normalized
public import TauCeti.NumberTheory.ModularForms.EisensteinSeries.WeightTwo.Normalized
public import TauCeti.NumberTheory.ModularForms.Newforms.Fields

import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import TauCeti.Analysis.Fourier.ZMod
import TauCeti.Data.ZMod.Count
import TauCeti.NumberTheory.DirichletCharacter.Basic
import TauCeti.NumberTheory.DirichletCharacter.Conductor
import TauCeti.NumberTheory.DirichletCharacter.Primitive
import TauCeti.NumberTheory.ModularForms.QExpansion.Positive

/-!
# Auxiliary Quadratic Characters and Algebraic Imprimitive Eisenstein Series

Under standard Lean axioms, this submodule constructs auxiliary odd primes $q \nmid N$ carrying
primitive rational quadratic characters $\psi_q$ of prescribed parity $\psi_q(-1) = \delta \in
\{1, -1\}$, proves minimal-polynomial eigenvalue separation over intermediate fields
$K / \mathbb{Q}$, and establishes the $K$-rationality of normalized level-raised Eisenstein series
together with the Möbius–Gauss-sum factorization of unnormalized imprimitive character Eisenstein
series across all weights $j \ge 1$ (`\label{sec:esk-eisenstein-algebraicity}`).
-/

public noncomputable section

open Complex CongruenceSubgroup HeckeRing.GL2
open Matrix Matrix.SpecialLinearGroup ModularForm
open UpperHalfPlane hiding I
open scoped ComplexConjugate MatrixGroups ModularForm Real

namespace PaperLib.NumberTheory.EulerSystems.Kato.ShimuraPeriods

private theorem exists_prime_mod_four_eq_one_gt (B : ℕ) :
    ∃ q : ℕ, q.Prime ∧ B < q ∧ q % 4 = 1 := by
  let m : ℕ := 2 * Nat.factorial (B + 2)
  let A : ℕ := m ^ 2 + 1
  have hm_pos : 0 < m := mul_pos two_pos (Nat.factorial_pos _)
  have hA_gt : 1 < A := by
    dsimp [A]
    nlinarith
  let q : ℕ := A.minFac
  have hq_prime : q.Prime := Nat.minFac_prime hA_gt.ne'
  have hq_dvd : q ∣ A := Nat.minFac_dvd A
  have hB_lt : B < q := by
    by_contra! hle
    have hq_le : q ≤ B + 2 := by omega
    have hq_dvd_m : q ∣ m := dvd_mul_of_dvd_right (Nat.dvd_factorial hq_prime.pos hq_le) 2
    have hq_dvd_sq : q ∣ m ^ 2 := by
      rw [sq]
      exact dvd_mul_of_dvd_left hq_dvd_m m
    have hq1 : q ∣ 1 := (Nat.dvd_add_right hq_dvd_sq).mp hq_dvd
    exact hq_prime.not_dvd_one hq1
  have hq_ne_two : q ≠ 2 := by
    intro h2
    have h2_dvd : 2 ∣ A := h2 ▸ hq_dvd
    have h2_m : 2 ∣ m ^ 2 := by
      rw [sq]
      exact dvd_mul_of_dvd_left (dvd_mul_right 2 _) m
    exact absurd ((Nat.dvd_add_right h2_m).mp h2_dvd) (by decide)
  have : Fact q.Prime := ⟨hq_prime⟩
  have hsq : IsSquare (-1 : ZMod q) := by
    refine ⟨(m : ZMod q), ?_⟩
    have hz : ((A : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff A q).mpr hq_dvd
    dsimp [A] at hz
    push_cast at hz
    linear_combination -hz
  have hmod3 : q % 4 ≠ 3 := ZMod.exists_sq_eq_neg_one_iff.mp hsq
  have hodd : q % 2 = 1 := hq_prime.eq_two_or_odd.resolve_left hq_ne_two
  exact ⟨q, hq_prime, hB_lt, by omega⟩

private theorem exists_prime_dvd_mod_four_eq_three :
    ∀ n : ℕ, n % 4 = 3 → ∃ q : ℕ, q.Prime ∧ q ∣ n ∧ q % 4 = 3 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    have hn1 : n ≠ 1 := by omega
    let q : ℕ := n.minFac
    have hq_prime : q.Prime := Nat.minFac_prime hn1
    have hq_dvd : q ∣ n := Nat.minFac_dvd n
    have hq_ne_two : q ≠ 2 := by
      intro h2
      have h2n : 2 ∣ n := h2 ▸ hq_dvd
      omega
    have hodd : q % 2 = 1 := hq_prime.eq_two_or_odd.resolve_left hq_ne_two
    by_cases hq3 : q % 4 = 3
    · exact ⟨q, hq_prime, hq_dvd, hq3⟩
    · have hq1 : q % 4 = 1 := by omega
      let m : ℕ := n / q
      have hqm : q * m = n := Nat.mul_div_cancel' hq_dvd
      have hm_lt : m < n := Nat.div_lt_self (by omega) hq_prime.one_lt
      have hm_mod : m % 4 = 3 := by
        have hmul_mod : (q * m) % 4 = ((q % 4) * (m % 4)) % 4 := Nat.mul_mod q m 4
        rw [hqm, hn, hq1, one_mul, Nat.mod_mod] at hmul_mod
        exact hmul_mod.symm
      obtain ⟨p, hp, hpm, hp3⟩ := ih m hm_lt hm_mod
      exact ⟨p, hp, hpm.trans (Dvd.intro_left q hqm), hp3⟩

private theorem exists_prime_mod_four_eq_three_gt (B : ℕ) :
    ∃ q : ℕ, q.Prime ∧ B < q ∧ q % 4 = 3 := by
  let k0 : ℕ := Nat.factorial (B + 2)
  have hk0_pos : 0 < k0 := Nat.factorial_pos _
  let A : ℕ := 4 * k0 - 1
  have hA_mod : A % 4 = 3 := by omega
  obtain ⟨q, hq_prime, hq_dvd, hq3⟩ := exists_prime_dvd_mod_four_eq_three A hA_mod
  refine ⟨q, hq_prime, ?_, hq3⟩
  by_contra! hle
  have hq_le : q ≤ B + 2 := by omega
  have hq_k0 : q ∣ 4 * k0 := dvd_mul_of_dvd_right (Nat.dvd_factorial hq_prime.pos hq_le) 4
  have hsum : A + 1 = 4 * k0 := by omega
  have hq1 : q ∣ 1 := by
    have hsub : q ∣ A + 1 - A := Nat.dvd_sub (hsum ▸ hq_k0) hq_dvd
    simpa using hsub
  exact hq_prime.not_dvd_one hq1

/-- Existence of an odd prime $q > 2$ coprime to $N$ and a primitive rational-valued quadratic
Dirichlet character $\psi$ modulo $q$ taking a prescribed sign $\delta \in \{1, -1\}$ at $-1$. -/
theorem exists_aux_quadratic_char (N : ℕ) [NeZero N] {δ : ℂ} (hδ : δ = 1 ∨ δ = -1) :
    ∃ (q : ℕ) (_ : Fact q.Prime) (ψ : DirichletCharacter ℂ q),
      2 < q ∧ q.Coprime N ∧ ψ.IsPrimitive ∧ ψ ≠ 1 ∧ ψ (-1) = δ ∧
      ψ.IsQuadratic ∧ ∀ a : ZMod q, ψ a ∈ (⊥ : IntermediateField ℚ ℂ) := by
  have hchoice : ∃ q : ℕ, q.Prime ∧ N + 2 < q ∧
      ((δ = 1 ∧ q % 4 = 1) ∨ (δ = -1 ∧ q % 4 = 3)) := by
    rcases hδ with rfl | rfl
    · obtain ⟨q, hqp, hqgt, hq1⟩ := exists_prime_mod_four_eq_one_gt (N + 2)
      exact ⟨q, hqp, hqgt, Or.inl ⟨rfl, hq1⟩⟩
    · obtain ⟨q, hqp, hqgt, hq3⟩ := exists_prime_mod_four_eq_three_gt (N + 2)
      exact ⟨q, hqp, hqgt, Or.inr ⟨rfl, hq3⟩⟩
  obtain ⟨q, hqp, hqgt, hmod⟩ := hchoice
  have : Fact q.Prime := ⟨hqp⟩
  have : NeZero q := ⟨hqp.ne_zero⟩
  let ψ : DirichletCharacter ℂ q := (quadraticChar (ZMod q)).ringHomComp (Int.castRingHom ℂ)
  have hq2 : 2 < q := by omega
  have hq_ne2 : q ≠ 2 := by omega
  have hcop : q.Coprime N :=
    hqp.coprime_iff_not_dvd.mpr fun hdvd ↦ by
      have hle : q ≤ N := Nat.le_of_dvd (NeZero.pos N) hdvd
      omega
  have hchar2 : ringChar ℂ ≠ 2 := by simp
  have hne1 : ψ ≠ 1 := DirichletCharacter.quadraticChar_ringHomComp_ne_one hchar2 hq_ne2
  have hprim : ψ.IsPrimitive := by
    rw [DirichletCharacter.isPrimitive_def]
    have hcond := DirichletCharacter.conductor_changeLevel_quadraticChar hchar2 hq_ne2 (dvd_refl q)
    simpa [ψ] using hcond
  have hquad : ψ.IsQuadratic := (quadraticChar_isQuadratic (ZMod q)).comp (Int.castRingHom ℂ)
  have hrat : ∀ a : ZMod q, ψ a ∈ (⊥ : IntermediateField ℚ ℂ) := fun a ↦ by
    rw [IntermediateField.mem_bot]
    refine ⟨(quadraticChar (ZMod q) a : ℚ), ?_⟩
    simp [ψ]
  have hpar : ψ (-1) = δ := by
    change ((quadraticChar (ZMod q) (-1 : ZMod q) : ℤ) : ℂ) = δ
    rcases hmod with ⟨rfl, hq1⟩ | ⟨rfl, hq3⟩
    · have hsq : IsSquare (-1 : ZMod q) := ZMod.exists_sq_eq_neg_one_iff.mpr (by omega)
      have hneg_ne : (-1 : ZMod q) ≠ 0 := by
        rw [neg_ne_zero]
        exact one_ne_zero
      rw [(quadraticChar_one_iff_isSquare hneg_ne).mpr hsq]
      simp
    · have hnsq : ¬ IsSquare (-1 : ZMod q) := by
        rw [ZMod.exists_sq_eq_neg_one_iff]
        omega
      rw [quadraticChar_neg_one_iff_not_isSquare.mpr hnsq]
      simp
  exact ⟨q, ⟨hqp⟩, ψ, hq2, hcop, hprim, hne1, hpar, hquad, hrat⟩

/-! ### 3. Minimal-Polynomial Annihilators over Subfields and Eisenstein Algebraicity -/

/-- Given an algebraic integer $\mu$ distinct from $\alpha \in K$, the minimal polynomial of $\mu$
over $K$ annihilates $\mu$ and evaluates at $\alpha$ to a nonzero element of $K$. -/
theorem exists_minpoly_annihilator (K : IntermediateField ℚ ℂ) {μ α : ℂ}
    (hμ : IsIntegral ℤ μ) (hα : α ∈ K) (hne : μ ≠ α) :
    ∃ Q : Polynomial K,
      Polynomial.aeval μ Q = 0 ∧
      Polynomial.aeval α Q ≠ 0 ∧
      Polynomial.aeval α Q ∈ K := by
  have hμQ : IsIntegral ℚ μ := IsIntegral.tower_top (R := ℤ) hμ
  have hμK : IsIntegral K μ := IsIntegral.tower_top (R := ℚ) hμQ
  let Q : Polynomial K := minpoly K μ
  have hann : Polynomial.aeval μ Q = 0 := minpoly.aeval K μ
  let αK : K := ⟨α, hα⟩
  have heval_eq : Polynomial.aeval α Q = ((Polynomial.eval αK Q : K) : ℂ) := by
    change Polynomial.aeval ((algebraMap K ℂ) αK) Q = (algebraMap K ℂ) (Polynomial.eval αK Q)
    induction Q using Polynomial.induction_on' with
    | add p q hp hq =>
      simp only [map_add, Polynomial.eval_add, hp, hq]
    | monomial n a =>
      simp [Polynomial.aeval_monomial, Polynomial.eval_monomial]
  have hval_mem : Polynomial.aeval α Q ∈ K := by
    rw [heval_eq]
    exact (Polynomial.eval αK Q).2
  refine ⟨Q, hann, ?_, hval_mem⟩
  intro hz
  rw [heval_eq] at hz
  have hz' : Polynomial.eval αK Q = 0 := Subtype.ext hz
  have hdvd : Polynomial.X - Polynomial.C αK ∣ Q := Polynomial.dvd_iff_isRoot.mpr hz'
  have hirr : Irreducible Q := minpoly.irreducible hμK
  have hmonQ : Q.Monic := minpoly.monic hμK
  have hmonX : (Polynomial.X - Polynomial.C αK).Monic := Polynomial.monic_X_sub_C αK
  have hnu : ¬ IsUnit (Polynomial.X - Polynomial.C αK) :=
    Polynomial.not_isUnit_of_natDegree_pos _ (by simp)
  obtain ⟨u, hu⟩ := hdvd
  have hu_unit : IsUnit u := (hirr.isUnit_or_isUnit hu).resolve_left hnu
  have hassoc : Associated (Polynomial.X - Polynomial.C αK) Q := ⟨hu_unit.unit, hu.symm⟩
  have hQ_eq : Polynomial.X - Polynomial.C αK = Q :=
    Polynomial.eq_of_monic_of_associated hmonX hmonQ hassoc
  have h0 : Polynomial.aeval μ (Polynomial.X - Polynomial.C αK) = 0 := by
    rw [hQ_eq]
    exact hann
  simp only [map_sub, Polynomial.aeval_X, Polynomial.aeval_C] at h0
  exact hne (sub_eq_zero.mp h0)

private theorem generalizedBernoulli_mem_field {v : ℕ} [NeZero v]
    (K : IntermediateField ℚ ℂ) (φ : DirichletCharacter ℂ v)
    (hφ : ∀ a : ZMod v, φ a ∈ K) (n : ℕ) :
    φ.generalizedBernoulli n ∈ K := by
  rw [DirichletCharacter.generalizedBernoulli_def]
  refine K.mul_mem (K.algebraMap_mem _) ?_
  exact K.sum_mem fun a _ ↦ K.mul_mem (hφ a) (K.algebraMap_mem _)

private theorem twistedDivisorSum_mem_field {u v : ℕ}
    (K : IntermediateField ℚ ℂ) (e : ℕ) (ψ : DirichletCharacter ℂ u) (φ : DirichletCharacter ℂ v)
    (hψ : ∀ a : ZMod u, ψ a ∈ K) (hφ : ∀ b : ZMod v, φ b ∈ K) (n : ℕ) :
    DirichletCharacter.twistedDivisorSum e ψ φ n ∈ K := by
  rw [DirichletCharacter.twistedDivisorSum_apply]
  exact K.sum_mem fun d _ ↦
    mul_mem (mul_mem (hψ _) (hφ _)) (pow_mem (natCast_mem K d) e)

/-- Parity identity $\chi_f(-1) = (-1)^k$ for the Dirichlet lift of the nebentypus of a weight-$k$
newform $f$. -/
theorem newform_dirichletLift_neg_one {N : ℕ} [NeZero N] {k : ℕ}
    (f : HeckeRing.GL2.Newform N (k : ℤ)) :
    f.dirichletLift (-1) = (-1 : ℂ) ^ k := by
  have hmem0 : (-1 : SL(2, ℤ)) ∈ Gamma0 N := by simp [Gamma0_mem]
  have hcoe : ((-1 : SL(2, ℤ)) : GL (Fin 2) ℝ) = -1 := mapGL_neg_one
  have hslash1 : ⇑f.toCuspForm ∣[(k : ℤ)] ((-1 : SL(2, ℤ)) : GL (Fin 2) ℝ) =
      (-1 : ℂ) ^ (k : ℤ) • ⇑f.toCuspForm := by
    rw [hcoe, ModularForm.slash_neg_one]
    rfl
  have hslash2 := (TauCeti.mem_cuspFormCharSpace_iff_nebentypus (k : ℤ) f.χ f.toCuspForm).mp
    f.mem_charSpace ⟨-1, hmem0⟩
  have hu : (Gamma0Map N).toHomUnits ⟨-1, hmem0⟩ = (-1 : (ZMod N)ˣ) := by
    ext
    simp [Gamma0Map]
  rw [hu] at hslash2
  have heq : (f.χ (-1) : ℂ) • ⇑f.toCuspForm = (-1 : ℂ) ^ (k : ℤ) • ⇑f.toCuspForm :=
    hslash2.symm.trans hslash1
  obtain ⟨τ, hτ⟩ : ∃ τ : ℍ, f.toCuspForm τ ≠ 0 := by
    by_contra! hall
    exact f.ne_zero (DFunLike.ext _ _ hall)
  have hpt := congrFun heq τ
  simp only [Pi.smul_apply, smul_eq_mul, zpow_natCast] at hpt
  have hval : (f.χ (-1) : ℂ) = (-1 : ℂ) ^ k := mul_right_cancel₀ hτ hpt
  have hneg1 : (((-1 : (ZMod N)ˣ) : ZMod N)) = -1 := by simp
  rw [HeckeRing.GL2.Newform.dirichletLift_def, ← hneg1, MulChar.ofUnitHom_coe]
  exact hval

/-- Every value of `f.dirichletLift` lies in `TauCeti.CoefficientField f`. -/
theorem newform_dirichletLift_mem_coefficientField {N : ℕ} [NeZero N] {k : ℤ}
    (f : HeckeRing.GL2.Newform N k) (a : ZMod N) :
    f.dirichletLift a ∈ TauCeti.CoefficientField f := by
  rw [HeckeRing.GL2.Newform.dirichletLift_def]
  by_cases ha : IsUnit a
  · rw [← ha.unit_spec, MulChar.ofUnitHom_coe]
    exact TauCeti.char_mem_CoefficientField f ha.unit
  · rw [MulChar.map_nonunit _ ha]
    exact (TauCeti.CoefficientField f).zero_mem

/-- Unified level-raised normalized character Eisenstein series of weight $j \ge 1$ on $\Gamma_1(M)$
attached to characters $\psi$ modulo $u$ and $\varphi$ modulo $v$ with $t u v \mid M$. -/
@[expose] def normEisensteinRaise {u v M : ℕ} [NeZero M]
    (ψ : DirichletCharacter ℂ u) (φ : DirichletCharacter ℂ v) (t : ℕ)
    (htuv : t * (u * v) ∣ M) : (j : ℕ) → 1 ≤ j → ModularForm ((Gamma1 M).map (mapGL ℝ)) (j : ℤ)
  | 0, hj => absurd hj (by omega)
  | 1, _ => TauCeti.EisensteinSeries.normalizedCharE1MFRaise ψ φ t htuv
  | 2, _ => TauCeti.EisensteinSeries.normalizedCharG2MFRaise ψ φ t htuv
  | m + 3, _ =>
      TauCeti.EisensteinSeries.normalizedCharEisensteinSeriesMFRaise ψ φ t (by omega) htuv

/-- `normEisensteinRaise` belongs to the character subspace with nebentypus $\psi \cdot \varphi$
lifted to level $M$. -/
theorem normEisensteinRaise_mem_charSpace {u v M : ℕ} [NeZero M]
    (ψ : DirichletCharacter ℂ u) (φ : DirichletCharacter ℂ v) (t j : ℕ) (hj : 1 ≤ j)
    (htuv : t * (u * v) ∣ M) :
    normEisensteinRaise ψ φ t htuv j hj ∈
      TauCeti.modFormCharSpace (j : ℤ)
        (ψ.changeLevel ((dvd_mul_right u v).trans ((dvd_mul_left (u * v) t).trans htuv)) *
          φ.changeLevel
            ((dvd_mul_left v u).trans ((dvd_mul_left (u * v) t).trans htuv))).toUnitHom := by
  match j, hj with
  | 1, _ =>
    exact TauCeti.EisensteinSeries.normalizedCharE1MFRaise_mem_modFormCharSpace ψ φ htuv
  | 2, _ =>
    exact TauCeti.EisensteinSeries.normalizedCharG2MFRaise_mem_modFormCharSpace ψ φ htuv
  | m + 3, _ =>
    exact
      TauCeti.EisensteinSeries.normalizedCharEisensteinSeriesMFRaise_mem_modFormCharSpace
        ψ φ (by omega) htuv

/-- Positive-index $q$-expansion coefficients of `normEisensteinRaise` are given by shifted twisted
divisor sums $\sigma_{j-1}^{\psi, \varphi}(n / t)$. -/
theorem normEisensteinRaise_coeff_pos {u v M : ℕ} [NeZero M]
    (ψ : DirichletCharacter ℂ u) (φ : DirichletCharacter ℂ v) (t j : ℕ) (hj : 1 ≤ j)
    (htuv : t * (u * v) ∣ M) (hnt : ψ ≠ 1 ∨ φ ≠ 1)
    (hpar : ψ (-1) * φ (-1) = (-1 : ℂ) ^ j) (hφ : φ.IsPrimitive) {n : ℕ} (hn : n ≠ 0) :
    (qExpansion 1 (normEisensteinRaise ψ φ t htuv j hj)).coeff n =
      if t ∣ n then DirichletCharacter.twistedDivisorSum (j - 1) ψ φ (n / t) else 0 := by
  match j, hj with
  | 1, _ =>
    have hp1 : ψ (-1) * φ (-1) = -1 := by simpa using hpar
    exact TauCeti.EisensteinSeries.qExpansion_normalizedCharE1MFRaise_coeff ψ φ htuv hp1 hφ hn
  | 2, _ =>
    have hp2 : ψ (-1) * φ (-1) = 1 := by simpa using hpar
    exact TauCeti.EisensteinSeries.qExpansion_normalizedCharG2MFRaise_coeff ψ φ htuv hnt hp2 hφ hn
  | m + 3, _ =>
    have hpj : ψ (-1) * φ (-1) = (-1 : ℂ) ^ ((m + 3 : ℕ) : ℤ) := by
      rw [zpow_natCast]
      exact hpar
    exact TauCeti.EisensteinSeries.qExpansion_normalizedCharEisensteinSeriesMFRaise_coeff
      ψ φ (by omega) htuv hpj hφ hn

/-- All $q$-expansion coefficients (including $n = 0$) of `normEisensteinRaise` belong to any
intermediate field $K / \mathbb{Q}$ containing the values of $\psi$ and $\varphi$. -/
theorem normEisensteinRaise_coeff_mem_field {u v M : ℕ} [NeZero M]
    (K : IntermediateField ℚ ℂ)
    (ψ : DirichletCharacter ℂ u) (φ : DirichletCharacter ℂ v) (t j : ℕ) (hj : 1 ≤ j)
    (htuv : t * (u * v) ∣ M) (hnt : ψ ≠ 1 ∨ φ ≠ 1)
    (hpar : ψ (-1) * φ (-1) = (-1 : ℂ) ^ j) (hφ : φ.IsPrimitive)
    (hψK : ∀ a : ZMod u, ψ a ∈ K) (hφK : ∀ b : ZMod v, φ b ∈ K) (n : ℕ) :
    (qExpansion 1 (normEisensteinRaise ψ φ t htuv j hj)).coeff n ∈ K := by
  let _ : NeZero t := NeZero.of_dvd (dvd_of_mul_right_dvd htuv)
  let _ : NeZero (u * v) := NeZero.of_dvd (dvd_of_mul_left_dvd htuv)
  let _ : NeZero u := NeZero.of_dvd ((dvd_mul_right u v).trans (dvd_of_mul_left_dvd htuv))
  let _ : NeZero v := NeZero.of_dvd ((dvd_mul_left v u).trans (dvd_of_mul_left_dvd htuv))
  rcases eq_or_ne n 0 with rfl | hn
  · match j, hj with
    | 1, _ =>
      have hp1 : ψ (-1) * φ (-1) = -1 := by simpa using hpar
      have hg : _root_.gaussSum φ⁻¹ ZMod.stdAddChar ≠ 0 :=
        DirichletCharacter.gaussSum_ne_zero_of_isPrimitive hφ.inv (ZMod.isPrimitive_stdAddChar v)
      have hv0 : (v : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne v)
      rw [normEisensteinRaise, TauCeti.EisensteinSeries.normalizedCharE1MFRaise_eq_smul,
        FunLike.coe_smul,
        ModularForm.qExpansion_smul one_pos (TauCeti.one_mem_strictPeriods_Gamma1_map M),
        PowerSeries.coeff_smul,
        TauCeti.EisensteinSeries.qExpansion_charE1MFRaise_coeff_zero ψ φ htuv hp1 hφ,
        smul_eq_mul]
      set G : ℂ := 2 * Real.pi * Complex.I / (v : ℂ) * _root_.gaussSum φ⁻¹ ZMod.stdAddChar
      set B : ℂ := (if v = 1 then ψ.generalizedBernoulli 1 else 0) +
        if u = 1 then φ.generalizedBernoulli 1 else 0
      have hG_ne : G ≠ 0 := by
        dsimp [G]
        exact mul_ne_zero (div_ne_zero (by simp [Real.pi_ne_zero]) hv0) hg
      have h2G : 2 * (-2 * Real.pi * Complex.I) / (v : ℂ) *
          _root_.gaussSum φ⁻¹ ZMod.stdAddChar = -2 * G := by
        dsimp [G]
        ring
      have hsimp : (-2 * G)⁻¹ * (G * B) = -(2 : ℂ)⁻¹ * B := by
        field_simp [hG_ne]
      rw [h2G, hsimp]
      refine mul_mem (neg_mem (inv_mem (ofNat_mem K 2))) (add_mem ?_ ?_)
      · split_ifs
        · exact generalizedBernoulli_mem_field K ψ hψK 1
        · exact K.zero_mem
      · split_ifs
        · exact generalizedBernoulli_mem_field K φ hφK 1
        · exact K.zero_mem
    | 2, _ =>
      rw [normEisensteinRaise,
        TauCeti.EisensteinSeries.qExpansion_normalizedCharG2MFRaise_coeff_zero ψ φ htuv hnt hφ]
      split_ifs
      · exact div_mem (neg_mem (generalizedBernoulli_mem_field K φ hφK 2)) (ofNat_mem K 4)
      · exact K.zero_mem
    | m + 3, _ =>
      have hpj : ψ (-1) * φ (-1) = (-1 : ℂ) ^ ((m + 3 : ℕ) : ℤ) := by
        rw [zpow_natCast]
        exact hpar
      rw [normEisensteinRaise,
        TauCeti.EisensteinSeries.qExpansion_normalizedCharEisensteinSeriesMFRaise_coeff_zero
          ψ φ (by omega) htuv hpj hφ]
      split_ifs
      · exact div_mem (neg_mem (generalizedBernoulli_mem_field K φ hφK (m + 3)))
          (mul_mem (ofNat_mem K 2) (natCast_mem K (m + 3)))
      · exact K.zero_mem
  · rw [normEisensteinRaise_coeff_pos ψ φ t j hj htuv hnt hpar hφ hn]
    split_ifs
    · exact twistedDivisorSum_mem_field K (j - 1) ψ φ hψK hφK (n / t)
    · exact K.zero_mem

/-- Unnormalized character Eisenstein series of weight $j \ge 1$ on $\Gamma_1(M)$ attached to
$(1 \bmod 1, \varphi \bmod M)$. -/
@[expose] def rawCharEisenstein {M : ℕ} [NeZero M] (φ : DirichletCharacter ℂ M) :
    (j : ℕ) → 1 ≤ j → ModularForm ((Gamma1 M).map (mapGL ℝ)) (j : ℤ)
  | 0, hj => absurd hj (by omega)
  | 1, _ => TauCeti.EisensteinSeries.charE1MF (1 : DirichletCharacter ℂ 1) φ (by simp)
  | 2, _ => TauCeti.EisensteinSeries.charG2MF (1 : DirichletCharacter ℂ 1) φ (by simp)
  | m + 3, _ =>
      TauCeti.EisensteinSeries.charEisensteinSeriesMF (1 : DirichletCharacter ℂ 1) φ
        (by omega) (by simp)

/-- Weight-$1$ evaluation of `rawCharEisenstein`. -/
@[simp]
theorem rawCharEisenstein_one {M : ℕ} [NeZero M] (φ : DirichletCharacter ℂ M) (hj : 1 ≤ 1) :
    rawCharEisenstein φ 1 hj =
      TauCeti.EisensteinSeries.charE1MF (1 : DirichletCharacter ℂ 1) φ (by simp) :=
  rfl

/-- Weight-$2$ evaluation of `rawCharEisenstein`. -/
@[simp]
theorem rawCharEisenstein_two {M : ℕ} [NeZero M] (φ : DirichletCharacter ℂ M) (hj : 1 ≤ 2) :
    rawCharEisenstein φ 2 hj =
      TauCeti.EisensteinSeries.charG2MF (1 : DirichletCharacter ℂ 1) φ (by simp) :=
  rfl

/-- Higher-weight ($j = m + 3$) evaluation of `rawCharEisenstein`. -/
@[simp]
theorem rawCharEisenstein_add_three {M : ℕ} [NeZero M] (φ : DirichletCharacter ℂ M)
    (m : ℕ) (hj : 1 ≤ m + 3) :
    rawCharEisenstein φ (m + 3) hj =
      TauCeti.EisensteinSeries.charEisensteinSeriesMF (1 : DirichletCharacter ℂ 1) φ
        (by omega) (by simp) :=
  rfl

/-- `rawCharEisenstein φ j hj` belongs to the character subspace
`modFormCharSpace j φ.toUnitHom`. -/
theorem rawCharEisenstein_mem_charSpace {M : ℕ} [NeZero M]
    (φ : DirichletCharacter ℂ M) (j : ℕ) (hj : 1 ≤ j) :
    rawCharEisenstein φ j hj ∈ TauCeti.modFormCharSpace (j : ℤ) φ.toUnitHom := by
  have hchar :
      ((1 : DirichletCharacter ℂ 1).changeLevel (one_dvd M) *
        φ.changeLevel (dvd_refl M)).toUnitHom = φ.toUnitHom := by
    rw [DirichletCharacter.changeLevel_one, one_mul, DirichletCharacter.changeLevel_self]
  rw [← hchar]
  match j, hj with
  | 1, _ =>
    exact TauCeti.EisensteinSeries.charE1MF_mem_modFormCharSpace
      (1 : DirichletCharacter ℂ 1) φ (by simp)
  | 2, _ =>
    exact TauCeti.EisensteinSeries.charG2MF_mem_modFormCharSpace
      (1 : DirichletCharacter ℂ 1) φ (by simp)
  | m + 3, _ =>
    exact TauCeti.EisensteinSeries.charEisensteinSeriesMF_mem_modFormCharSpace
      (1 : DirichletCharacter ℂ 1) φ (by omega) (by simp)

private theorem rawCharEisenstein_coeff_pos {M : ℕ} [NeZero M]
    (φ : DirichletCharacter ℂ M) (hφ1 : φ ≠ 1) (j : ℕ) (hj : 1 ≤ j)
    (hpar : φ (-1) = (-1 : ℂ) ^ j) {n : ℕ} (hn : n ≠ 0) :
    (qExpansion 1 (rawCharEisenstein φ j hj)).coeff n =
      2 * (-2 * Real.pi * Complex.I) ^ j / (((j - 1).factorial : ℂ) * (M : ℂ) ^ j) *
        ∑ x ∈ n.divisorsAntidiagonal,
          ZMod.dft (⇑(φ⁻¹)) (-(x.2 : ZMod M)) * (x.2 : ℂ) ^ (j - 1) := by
  have h1neg : (1 : DirichletCharacter ℂ 1) (-1) = 1 := by
    rw [Subsingleton.elim (-1 : ZMod 1) 1, map_one]
  have h1x : ∀ a : ℕ, (1 : DirichletCharacter ℂ 1) a = 1 := fun a ↦ by
    rw [Subsingleton.elim (a : ZMod 1) 1, map_one]
  match j, hj with
  | 1, _ =>
    have hp1 : (1 : DirichletCharacter ℂ 1) (-1) * φ (-1) = -1 := by
      rw [h1neg, one_mul]
      simpa using hpar
    rw [rawCharEisenstein,
      TauCeti.EisensteinSeries.qExpansion_charE1MF_coeff _ φ (by simp) hp1 n,
      ite_eq_right hn]
    simp only [Nat.sub_self, pow_zero, Nat.factorial_zero, Nat.cast_one, one_mul, pow_one,
      mul_one, h1x]
  | 2, _ =>
    have hp2 : (1 : DirichletCharacter ℂ 1) (-1) * φ (-1) = 1 := by
      rw [h1neg, one_mul]
      simpa using hpar
    rw [rawCharEisenstein,
      TauCeti.EisensteinSeries.qExpansion_charG2MF_coeff _ φ (by simp) (Or.inr hφ1) hp2 n,
      ite_eq_right hn]
    simp only [Nat.add_one_sub_one, Nat.factorial_one, Nat.cast_one, one_mul, pow_one, h1x]
    congr 1
    rw [mul_pow, mul_pow, neg_sq, Complex.I_sq]
    ring
  | m + 3, _ =>
    have hpj : (1 : DirichletCharacter ℂ 1) (-1) * φ (-1) = (-1 : ℂ) ^ (m + 3) := by
      rw [h1neg, one_mul]
      exact hpar
    rw [rawCharEisenstein,
      TauCeti.EisensteinSeries.qExpansion_charEisensteinSeriesMF_coeff _ φ (by omega)
        (by simp) hpj n,
      ite_eq_right hn]
    simp only [h1x, one_mul]

/-- Linearity of $q$-expansion coefficients across finite sums of modular forms on $\Gamma_1(M)$. -/
theorem qExpansion_finset_sum_coeff {M : ℕ} {k : ℤ} {ι : Type*}
    (s : Finset ι) (F : ι → ModularForm ((Gamma1 M).map (mapGL ℝ)) k) (n : ℕ) :
    (qExpansion 1 ⇑(∑ i ∈ s, F i)).coeff n = ∑ i ∈ s, (qExpansion 1 ⇑(F i)).coeff n := by
  classical
  have hΓ := TauCeti.one_mem_strictPeriods_Gamma1_map M
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty, FunLike.coe_zero, UpperHalfPlane.qExpansion_zero,
      map_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, FunLike.coe_add,
      ModularForm.qExpansion_add one_pos hΓ (F a) (∑ i ∈ s, F i), map_add, ih]

private theorem char_of_changeLevel_mem_field {v M : ℕ} [NeZero v] [NeZero M]
    (K : IntermediateField ℚ ℂ) (χ₀ : DirichletCharacter ℂ v) (hv : v ∣ M)
    (hφ : ∀ a : ZMod M, χ₀.changeLevel hv a ∈ K) (b : ZMod v) :
    χ₀ b ∈ K := by
  by_cases hb : IsUnit b
  · obtain ⟨u, rfl⟩ := hb
    obtain ⟨w, rfl⟩ := ZMod.unitsMap_surjective hv u
    have heq : χ₀ (ZMod.unitsMap hv w : ZMod v) = χ₀.changeLevel hv (w : ZMod M) := by
      rw [DirichletCharacter.changeLevel_def, MulChar.ofUnitHom_coe, MonoidHom.comp_apply,
        MulChar.coe_toUnitHom]
    rw [heq]
    exact hφ (w : ZMod M)
  · rw [MulChar.map_nonunit _ hb]
    exact K.zero_mem

/-- Divisibility witness `((M / v) / e) * (1 * v) ∣ M` for divisors `e ∣ M / v`. -/
theorem algImprimitive_dvd {v M : ℕ} (hv : v ∣ M)
    {e : ℕ} (he : e ∈ (M / v).divisors) :
    ((M / v) / e) * (1 * v) ∣ M := by
  have he_dvd : e ∣ M / v := Nat.dvd_of_mem_divisors he
  refine ⟨e, ?_⟩
  calc M = (M / v) * v := (Nat.div_mul_cancel hv).symm
    _ = (((M / v) / e) * e) * v := by rw [Nat.div_mul_cancel he_dvd]
    _ = ((M / v) / e) * (1 * v) * e := by ring

/-- Algebraic Möbius-stabilized imprimitive Eisenstein linear combination of weight $j \ge 1$ on
$\Gamma_1(M)$ induced from a primitive character $\chi_0$ modulo $v \mid M$. -/
@[expose] def algImprimitiveEisenstein {v M : ℕ} [NeZero M]
    (χ₀ : DirichletCharacter ℂ v) (hv : v ∣ M) (j : ℕ) (hj : 1 ≤ j) :
    ModularForm ((Gamma1 M).map (mapGL ℝ)) (j : ℤ) :=
  ∑ e ∈ (M / v).divisors.attach,
    ((ArithmeticFunction.moebius e.1 : ℂ) * χ₀⁻¹ e.1 * ((e.1 : ℂ) ^ j)⁻¹) •
      normEisensteinRaise (1 : DirichletCharacter ℂ 1) χ₀
        ((M / v) / e.1) (algImprimitive_dvd hv e.2) j hj

/-- `algImprimitiveEisenstein` lies in the character subspace attached to `χ₀.changeLevel hv`. -/
theorem algImprimitiveEisenstein_mem_charSpace {v M : ℕ} [NeZero M]
    (χ₀ : DirichletCharacter ℂ v) (hv : v ∣ M) (j : ℕ) (hj : 1 ≤ j) :
    algImprimitiveEisenstein χ₀ hv j hj ∈
      TauCeti.modFormCharSpace (j : ℤ) (χ₀.changeLevel hv).toUnitHom := by
  refine Submodule.sum_mem _ fun e _ ↦ Submodule.smul_mem _ _ ?_
  have hmem := normEisensteinRaise_mem_charSpace (1 : DirichletCharacter ℂ 1)
    χ₀ ((M / v) / e.1) j hj (algImprimitive_dvd hv e.2)
  have hchar : ((1 : DirichletCharacter ℂ 1).changeLevel
      ((dvd_mul_right 1 v).trans
        ((dvd_mul_left (1 * v) ((M / v) / e.1)).trans (algImprimitive_dvd hv e.2))) *
      χ₀.changeLevel
        ((dvd_mul_left v 1).trans
          ((dvd_mul_left (1 * v) ((M / v) / e.1)).trans (algImprimitive_dvd hv e.2)))).toUnitHom =
      (χ₀.changeLevel hv).toUnitHom := by
    rw [DirichletCharacter.changeLevel_one, one_mul]
  rwa [hchar] at hmem

/-- Every $q$-expansion coefficient of `algImprimitiveEisenstein` belongs to any intermediate
field $K / \mathbb{Q}$ containing the values of $\chi_0$. -/
theorem algImprimitiveEisenstein_coeff_mem_field {v M : ℕ} [NeZero M]
    (K : IntermediateField ℚ ℂ) (χ₀ : DirichletCharacter ℂ v) (hv : v ∣ M)
    (hχ₀ : χ₀.IsPrimitive) (hχ₀1 : χ₀ ≠ 1) (j : ℕ) (hj : 1 ≤ j)
    (hpar : χ₀ (-1) = (-1 : ℂ) ^ j) (hχ₀K : ∀ b : ZMod v, χ₀ b ∈ K) (n : ℕ) :
    (qExpansion 1 (algImprimitiveEisenstein χ₀ hv j hj)).coeff n ∈ K := by
  have hpar' : (1 : DirichletCharacter ℂ 1) (-1) * χ₀ (-1) = (-1 : ℂ) ^ j := by
    rw [Subsingleton.elim (-1 : ZMod 1) 1, map_one, one_mul]
    exact hpar
  have h1K : ∀ a : ZMod 1, (1 : DirichletCharacter ℂ 1) a ∈ K := fun a ↦ by
    rw [Subsingleton.elim a 1, map_one]
    exact K.one_mem
  have hΓ := TauCeti.one_mem_strictPeriods_Gamma1_map M
  rw [algImprimitiveEisenstein, qExpansion_finset_sum_coeff]
  refine K.sum_mem fun e _ ↦ ?_
  rw [FunLike.coe_smul, ModularForm.qExpansion_smul one_pos hΓ, PowerSeries.coeff_smul,
    smul_eq_mul]
  have hχ₀inv : χ₀⁻¹ e.1 ∈ K := by
    rw [MulChar.inv_apply_eq_inv']
    exact inv_mem (hχ₀K _)
  exact mul_mem
    (mul_mem (mul_mem (intCast_mem K _) hχ₀inv) (inv_mem (pow_mem (natCast_mem K e.1) j)))
    (normEisensteinRaise_coeff_mem_field K _ _ _ j hj (algImprimitive_dvd hv e.2)
      (Or.inr hχ₀1) hpar' hχ₀ h1K hχ₀K n)

private theorem changeLevel_inv_moebius_decomp {v M : ℕ} [NeZero M]
    (χ₀ : DirichletCharacter ℂ v) (hv : v ∣ M) (x : ZMod M) :
    (χ₀.changeLevel hv)⁻¹ x = ∑ e ∈ (M / v).divisors.attach,
      if e.1 ∣ x.val then
        (ArithmeticFunction.moebius e.1 : ℂ) * χ₀⁻¹ (x.val : ZMod v)
      else 0 := by
  set L : ℕ := M / v
  have hM : v * L = M := Nat.mul_div_cancel' hv
  have hL_ne : L ≠ 0 := fun h0 ↦ NeZero.ne M (by rw [← hM, h0, mul_zero])
  set g : ℕ := L.gcd x.val
  have hg_ne : g ≠ 0 := Nat.gcd_ne_zero_left hL_ne
  have hsum_eq : (∑ e ∈ L.divisors.attach,
      if e.1 ∣ x.val then (ArithmeticFunction.moebius e.1 : ℂ) * χ₀⁻¹ (x.val : ZMod v) else 0) =
      (∑ d ∈ g.divisors, (ArithmeticFunction.moebius d : ℂ)) * χ₀⁻¹ (x.val : ZMod v) := by
    rw [Finset.sum_attach L.divisors (fun d ↦ if d ∣ x.val then
      (ArithmeticFunction.moebius d : ℂ) * χ₀⁻¹ (x.val : ZMod v) else 0), Finset.sum_mul,
      ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, g, Nat.dvd_gcd_iff]
    exact ⟨fun ⟨⟨hdL, _⟩, hdx⟩ ↦ ⟨⟨hdL, hdx⟩, hg_ne⟩,
      fun ⟨⟨hdL, hdx⟩, _⟩ ↦ ⟨⟨hdL, hL_ne⟩, hdx⟩⟩
  rw [hsum_eq]
  have hmoeb_g : (∑ d ∈ g.divisors, (ArithmeticFunction.moebius d : ℂ)) =
      if g = 1 then 1 else 0 := by
    have hm := congrArg (fun F : ArithmeticFunction ℤ ↦ (F g : ℂ))
      ArithmeticFunction.moebius_mul_coe_zeta
    rw [ArithmeticFunction.coe_mul_zeta_apply, Int.cast_sum] at hm
    simpa [ArithmeticFunction.one_apply] using hm
  rw [hmoeb_g]
  set m0 : ℕ := x.val
  have hx_eq : (m0 : ZMod M) = x := ZMod.natCast_zmod_val x
  by_cases hcop : m0.Coprime M
  · have hcop_pair : m0.Coprime v ∧ m0.Coprime L := by
      have hcop' : m0.Coprime (v * L) := hM.symm ▸ hcop
      exact Nat.coprime_mul_iff_right.mp hcop'
    have hg1 : g = 1 := hcop_pair.2.symm
    rw [ite_eq_left hg1, one_mul]
    conv_lhs => rw [← hx_eq]
    rw [MulChar.inv_apply_eq_inv', MulChar.inv_apply_eq_inv',
      DirichletCharacter.changeLevel_natCast_of_coprime hv χ₀ hcop]
  · conv_lhs => rw [← hx_eq]
    rw [MulChar.map_nonunit (χ₀.changeLevel hv)⁻¹ (by rwa [ZMod.isUnit_iff_coprime])]
    by_cases hcop_c : m0.Coprime v
    · have hnotL : ¬ m0.Coprime L := fun hL ↦
        hcop (hM ▸ Nat.Coprime.mul_right hcop_c hL)
      have hg_ne1 : g ≠ 1 := fun hg1 ↦ hnotL (Nat.Coprime.symm hg1)
      rw [ite_eq_right hg_ne1, zero_mul]
    · rw [MulChar.map_nonunit χ₀⁻¹ (by rwa [ZMod.isUnit_iff_coprime]), mul_zero]

private theorem dft_changeLevel_inv_eq_sum {v M : ℕ} [NeZero v] [NeZero M]
    (χ₀ : DirichletCharacter ℂ v) (hv : v ∣ M) (hχ₀ : χ₀.IsPrimitive) (m : ℕ) :
    ZMod.dft (⇑((χ₀.changeLevel hv)⁻¹)) (-(m : ZMod M)) =
      ∑ e ∈ (M / v).divisors.attach,
        if (M / v) / e.1 ∣ m then
          (ArithmeticFunction.moebius e.1 : ℂ) * χ₀⁻¹ e.1 *
            (((M / v) / e.1 : ℕ) : ℂ) *
            χ₀ ((m / ((M / v) / e.1) : ℕ) : ZMod v) *
            _root_.gaussSum χ₀⁻¹ ZMod.stdAddChar
        else 0 := by
  set L : ℕ := M / v
  have hM : v * L = M := Nat.mul_div_cancel' hv
  rw [ZMod.dft_apply]
  have hterm : ∀ x : ZMod M, ZMod.stdAddChar (-(x * -(m : ZMod M))) • (χ₀.changeLevel hv)⁻¹ x =
      ∑ e ∈ L.divisors.attach,
        if e.1 ∣ x.val then
          (ArithmeticFunction.moebius e.1 : ℂ) *
            (χ₀⁻¹ (x.val : ZMod v) * ZMod.stdAddChar ((m : ZMod M) * x))
        else 0 := fun x ↦ by
    rw [smul_eq_mul, changeLevel_inv_moebius_decomp χ₀ hv x, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    split_ifs
    · have hneg : -(x * -(m : ZMod M)) = (m : ZMod M) * x := by ring
      rw [hneg]
      ring
    · rw [mul_zero]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  have he_dvd : e.1 ∣ L := Nat.dvd_of_mem_divisors e.2
  set te : ℕ := L / e.1
  set Ne : ℕ := v * te
  have hL_eq : e.1 * te = L := Nat.mul_div_cancel' he_dvd
  have hM_Ne : e.1 * Ne = M := by
    dsimp [Ne]
    calc e.1 * (v * te) = v * (e.1 * te) := by ring
      _ = M := by rw [hL_eq, hM]
  have hNe_dvd : Ne ∣ M := dvd_of_mul_left_dvd (dvd_of_eq hM_Ne)
  let _ : NeZero Ne := NeZero.of_dvd hNe_dvd
  have hdiv_Ne : M / Ne = e.1 := by
    rw [← hM_Ne, Nat.mul_div_cancel _ (NeZero.pos Ne)]
  have hv_Ne : v ∣ Ne := dvd_mul_right v te
  have hNe_div_v : Ne / v = te := Nat.mul_div_cancel_left te (NeZero.pos v)
  have hsum_x := ZMod.sum_ite_dvd_val (m := Ne) (n := M) hNe_dvd
    (fun q ↦ (ArithmeticFunction.moebius e.1 : ℂ) *
      (χ₀⁻¹ ((e.1 * q : ℕ) : ZMod v) *
        ZMod.stdAddChar ((m : ZMod M) * ((e.1 * q : ℕ) : ZMod M))))
  rw [hdiv_Ne] at hsum_x
  have hcongr_x : (∑ x : ZMod M, if e.1 ∣ x.val then
      (ArithmeticFunction.moebius e.1 : ℂ) *
        (χ₀⁻¹ (x.val : ZMod v) * ZMod.stdAddChar ((m : ZMod M) * x)) else 0) =
      ∑ y : ZMod Ne, (ArithmeticFunction.moebius e.1 : ℂ) *
        (χ₀⁻¹ ((e.1 * y.val : ℕ) : ZMod v) *
          ZMod.stdAddChar ((m : ZMod M) * ((e.1 * y.val : ℕ) : ZMod M))) := by
    rw [← hsum_x]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    split_ifs with hx
    · rw [Nat.mul_div_cancel' hx, ZMod.natCast_zmod_val]
    · rfl
  rw [hcongr_x]
  have hchar_y : ∀ y : ZMod Ne,
      ZMod.stdAddChar ((m : ZMod M) * ((e.1 * y.val : ℕ) : ZMod M)) =
        ZMod.stdAddChar (-((y : ZMod Ne) * ((-(m : ℤ) : ℤ) : ZMod Ne))) := fun y ↦ by
    have hcomm : M = Ne * e.1 := by
      rw [mul_comm]
      exact hM_Ne.symm
    have hstd : ∀ (k : ℕ) [NeZero k], (h : M = k) →
        ZMod.stdAddChar ((m : ZMod M) * ((e.1 * y.val : ℕ) : ZMod M)) =
          ZMod.stdAddChar ((m : ZMod k) * ((e.1 * y.val : ℕ) : ZMod k)) := by
      rintro k _ rfl
      rfl
    let _ : NeZero (Ne * e.1) := hcomm ▸ inferInstance
    rw [hstd (Ne * e.1) hcomm]
    have hmul_k : (m : ZMod (Ne * e.1)) * ((e.1 * y.val : ℕ) : ZMod (Ne * e.1)) =
        (((e.1 : ℤ) * ((m : ℤ) * (y.val : ℤ)) : ℤ) : ZMod (Ne * e.1)) := by
      push_cast
      ring
    let _ : NeZero e.1 := ⟨(Nat.pos_of_mem_divisors e.2).ne'⟩
    rw [hmul_k, ZMod.stdAddChar_intCast_natCast_mul (m := Ne) (n := e.1)]
    congr 1
    push_cast
    rw [ZMod.natCast_zmod_val]
    ring
  have hpull : (∑ y : ZMod Ne, (ArithmeticFunction.moebius e.1 : ℂ) *
      (χ₀⁻¹ ((e.1 * y.val : ℕ) : ZMod v) *
        ZMod.stdAddChar ((m : ZMod M) * ((e.1 * y.val : ℕ) : ZMod M)))) =
      (ArithmeticFunction.moebius e.1 : ℂ) * χ₀⁻¹ e.1 *
        ZMod.dft (fun y : ZMod Ne ↦ χ₀⁻¹ (y.val : ZMod v)) ((-(m : ℤ) : ℤ) : ZMod Ne) := by
    rw [ZMod.dft_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [hchar_y y, Nat.cast_mul, map_mul, smul_eq_mul]
    ring
  rw [hpull, ZMod.dft_comp_natCast_val hv_Ne, hNe_div_v]
  simp only [Int.dvd_neg, Int.natCast_dvd_natCast]
  split_ifs with htm
  · rw [Int.neg_ediv_of_dvd (Int.natCast_dvd_natCast.mpr htm),
      hχ₀.inv.fourierTransform_eq_inv_mul_gaussSum, inv_inv, Int.cast_neg, neg_neg,
      nsmul_eq_mul, ← Int.natCast_div, Int.cast_natCast]
    ring
  · rw [mul_zero]

/-- Exact Gauss-sum and $(-2\pi i)^j / (j-1)!$ proportionality between `rawCharEisenstein` for an
imprimitive character `χ₀.changeLevel hv` and `algImprimitiveEisenstein`. -/
theorem rawCharEisenstein_eq_smul_algImprimitive {v M : ℕ} [NeZero v] [NeZero M]
    (χ₀ : DirichletCharacter ℂ v) (hv : v ∣ M) (hχ₀ : χ₀.IsPrimitive) (hχ₀1 : χ₀ ≠ 1)
    (j : ℕ) (hj : 1 ≤ j) (hpar : χ₀ (-1) = (-1 : ℂ) ^ j) :
    rawCharEisenstein (χ₀.changeLevel hv) j hj =
      (2 * (-2 * Real.pi * Complex.I) ^ j / (((j - 1).factorial : ℂ) * (v : ℂ) ^ j) *
        _root_.gaussSum χ₀⁻¹ ZMod.stdAddChar) •
        algImprimitiveEisenstein χ₀ hv j hj := by
  have hφ1 : χ₀.changeLevel hv ≠ 1 := fun h1 ↦
    hχ₀1 ((DirichletCharacter.changeLevel_eq_one_iff hv).mp h1)
  have hpar_φ : χ₀.changeLevel hv (-1) = (-1 : ℂ) ^ j := by
    rw [DirichletCharacter.changeLevel_apply_neg_one hv]
    exact hpar
  have hpar' : (1 : DirichletCharacter ℂ 1) (-1) * χ₀ (-1) = (-1 : ℂ) ^ j := by
    rw [Subsingleton.elim (-1 : ZMod 1) 1, map_one, one_mul]
    exact hpar
  have hΓ := TauCeti.one_mem_strictPeriods_Gamma1_map M
  apply TauCeti.ModularForm.eq_of_forall_pos_qExpansion_coeff_eq one_pos hΓ (by omega)
  intro n hn
  rw [rawCharEisenstein_coeff_pos (χ₀.changeLevel hv) hφ1 j hj hpar_φ hn.ne', FunLike.coe_smul,
    ModularForm.qExpansion_smul one_pos hΓ, PowerSeries.coeff_smul, smul_eq_mul,
    algImprimitiveEisenstein, qExpansion_finset_sum_coeff]
  simp_rw [dft_changeLevel_inv_eq_sum χ₀ hv hχ₀, Finset.sum_mul]
  rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [FunLike.coe_smul, ModularForm.qExpansion_smul one_pos hΓ, PowerSeries.coeff_smul,
    smul_eq_mul, normEisensteinRaise_coeff_pos _ _ _ j hj (algImprimitive_dvd hv e.2)
      (Or.inr hχ₀1) hpar' hχ₀ hn.ne']
  have he_dvd : e.1 ∣ M / v := Nat.dvd_of_mem_divisors e.2
  have he_ne : (e.1 : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_mem_divisors e.2).ne'
  set te : ℕ := (M / v) / e.1
  have hM_eq : M = v * (e.1 * te) := by
    calc M = v * (M / v) := (Nat.mul_div_cancel' hv).symm
      _ = v * (e.1 * te) := by rw [Nat.mul_div_cancel' he_dvd]
  have hte_pos : 0 < te := by
    by_contra! h0
    have hte0 : te = 0 := Nat.eq_zero_of_le_zero h0
    rw [hte0, mul_zero, mul_zero] at hM_eq
    exact NeZero.ne M hM_eq
  have hte_ne : (te : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hte_pos.ne'
  have hv_ne : (v : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne v)
  have hf_ne : ((j - 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  by_cases htn : te ∣ n
  · rw [ite_eq_left htn, DirichletCharacter.twistedDivisorSum_apply]
    have h1 : ∀ a : ZMod 1, (1 : DirichletCharacter ℂ 1) a = 1 := fun a ↦ by
      rw [Subsingleton.elim a 1, map_one]
    simp_rw [h1, one_mul]
    have hbij : (∑ x ∈ n.divisorsAntidiagonal,
        (if te ∣ x.2 then
          (ArithmeticFunction.moebius e.1 : ℂ) * χ₀⁻¹ e.1 * (te : ℂ) *
            χ₀ ((x.2 / te : ℕ) : ZMod v) * _root_.gaussSum χ₀⁻¹ ZMod.stdAddChar
        else 0) * (x.2 : ℂ) ^ (j - 1)) =
        ∑ d ∈ (n / te).divisors,
          ((ArithmeticFunction.moebius e.1 : ℂ) * χ₀⁻¹ e.1 * (te : ℂ) *
            χ₀ (d : ZMod v) * _root_.gaussSum χ₀⁻¹ ZMod.stdAddChar) *
            ((te * d : ℕ) : ℂ) ^ (j - 1) := by
      simp_rw [ite_mul, zero_mul, ← Finset.sum_filter]
      refine Finset.sum_bij (fun x _ ↦ x.2 / te) ?_ ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_filter, Nat.mem_divisorsAntidiagonal] at hx
        rw [Nat.mem_divisors]
        refine ⟨⟨x.1, ?_⟩, Nat.div_ne_zero_iff.mpr ⟨hte_pos.ne', Nat.le_of_dvd hn htn⟩⟩
        have hmul : te * (x.1 * (x.2 / te)) = n := by
          calc te * (x.1 * (x.2 / te)) = x.1 * (te * (x.2 / te)) := by ring
            _ = x.1 * x.2 := by rw [Nat.mul_div_cancel' hx.2]
            _ = n := hx.1.1
        calc n / te = (te * (x.1 * (x.2 / te))) / te := by rw [hmul]
          _ = x.2 / te * x.1 := by rw [Nat.mul_div_cancel_left _ hte_pos, mul_comm]
      · intro x₁ hx₁ x₂ hx₂ heq
        simp only [Finset.mem_filter, Nat.mem_divisorsAntidiagonal] at hx₁ hx₂
        have h2 : x₁.2 = x₂.2 := by
          rw [← Nat.mul_div_cancel' hx₁.2, ← Nat.mul_div_cancel' hx₂.2, heq]
        have hx2_pos : 0 < x₂.2 :=
          Nat.pos_of_ne_zero fun h0 ↦ hx₂.1.2 (by rw [← hx₂.1.1, h0, mul_zero])
        have h1' : x₁.1 = x₂.1 :=
          Nat.mul_right_cancel hx2_pos (by rw [← h2, hx₁.1.1, ← hx₂.1.1, h2])
        exact Prod.ext h1' h2
      · intro d hd
        rw [Nat.mem_divisors] at hd
        obtain ⟨c, hc⟩ := hd.1
        refine ⟨(c, te * d), ?_, Nat.mul_div_cancel_left d hte_pos⟩
        simp only [Finset.mem_filter, Nat.mem_divisorsAntidiagonal]
        refine ⟨⟨?_, hn.ne'⟩, dvd_mul_right te d⟩
        calc c * (te * d) = te * (d * c) := by ring
          _ = te * (n / te) := by rw [← hc]
          _ = n := Nat.mul_div_cancel' htn
      · intro x hx
        simp only [Finset.mem_filter] at hx
        rw [Nat.mul_div_cancel' hx.2]
    rw [hbij]
    have hM_cast : (M : ℂ) = (v : ℂ) * ((e.1 : ℂ) * (te : ℂ)) := by exact_mod_cast hM_eq
    have hte_pow : ∀ d : ℕ, ((te * d : ℕ) : ℂ) ^ (j - 1) * (te : ℂ) =
        (te : ℂ) ^ j * (d : ℂ) ^ (j - 1) := fun d ↦ by
      rw [Nat.cast_mul, mul_pow, mul_right_comm, ← pow_succ, Nat.sub_add_cancel hj]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    have hrew : 2 * (-2 * Real.pi * Complex.I) ^ j / (((j - 1).factorial : ℂ) * (M : ℂ) ^ j) *
        (((ArithmeticFunction.moebius e.1 : ℂ) * χ₀⁻¹ e.1 * (te : ℂ) *
          χ₀ (d : ZMod v) * _root_.gaussSum χ₀⁻¹ ZMod.stdAddChar) *
          ((te * d : ℕ) : ℂ) ^ (j - 1)) =
        2 * (-2 * Real.pi * Complex.I) ^ j / (((j - 1).factorial : ℂ) * (M : ℂ) ^ j) *
          (((te * d : ℕ) : ℂ) ^ (j - 1) * (te : ℂ)) *
          ((ArithmeticFunction.moebius e.1 : ℂ) * χ₀⁻¹ e.1 *
            χ₀ (d : ZMod v) * _root_.gaussSum χ₀⁻¹ ZMod.stdAddChar) := by ring
    rw [hrew, hte_pow d, hM_cast]
    field_simp [he_ne, hte_ne, hv_ne, hf_ne]
    ring
  · rw [ite_eq_right htn, mul_zero, mul_zero, mul_eq_zero]
    refine Or.inr (Finset.sum_eq_zero fun x hx ↦ ?_)
    have hnot : ¬ te ∣ x.2 := fun htx ↦
      htn (htx.trans ⟨x.1, by rw [← (Nat.mem_divisorsAntidiagonal.mp hx).1, mul_comm]⟩)
    rw [ite_eq_right hnot, zero_mul]


end PaperLib.NumberTheory.EulerSystems.Kato.ShimuraPeriods
