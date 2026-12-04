module

public import PaperLib.CategoryTheory.ModularTensorExtension.G2GenericField
public import TauCeti.QuantumGroups.QuantumInteger.Laurent.Lucas

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

/-!
# Lusztig Divided Powers, Weyl Reflection Operators, and Universal Sphericality

This module constructs the Lusztig divided powers $E_i^{(r)}, F_i^{(r)}$ on the tensor powers
$P_n = V(\omega_1)^{\otimes n}$ over an arbitrary field $F$ and unit $v \in F^\times$, derives
their algebraic identities by specialization from the generic field $\mathbb{C}(X)$, proves
Lucas dominance of Lusztig-singular vectors at the root of unity $v_0 = e^{\pi i/(3(k+4))}$,
constructs the Lusztig Weyl reflection operators $T_0, T_1$ and longest-element involution
$W = (T_0 T_1)^3$, and establishes universal sphericality for `G2LusModHom`.
-/

@[expose] public section

namespace CategoryTheory

namespace G2Quantum

section LusztigDivPow

open scoped LaurentPolynomial

variable {F : Type*} [Field F]

/-! ### 1. Simple-Root Coordinates, $q_i = v^{d_i}$, and Laurent Specialization -/

/-- The $i$-th fundamental weight coordinate $\langle \mu, \alpha_i^\vee \rangle$. -/
def g2WtCoord (i : Fin 2) (μ : ℤ × ℤ) : ℤ :=
  if i = 0 then μ.1 else μ.2

@[simp] lemma g2WtCoord_zero (μ : ℤ × ℤ) : g2WtCoord 0 μ = μ.1 := rfl

@[simp] lemma g2WtCoord_one (μ : ℤ × ℤ) : g2WtCoord 1 μ = μ.2 := rfl

lemma g2WtCoord_add (i : Fin 2) (μ ν : ℤ × ℤ) :
    g2WtCoord i (μ + ν) = g2WtCoord i μ + g2WtCoord i ν := by
  fin_cases i <;> rfl

lemma g2WtCoord_sub (i : Fin 2) (μ ν : ℤ × ℤ) :
    g2WtCoord i (μ - ν) = g2WtCoord i μ - g2WtCoord i ν := by
  fin_cases i <;> rfl

lemma g2WtCoord_neg (i : Fin 2) (μ : ℤ × ℤ) :
    g2WtCoord i (-μ) = -g2WtCoord i μ := by
  fin_cases i <;> rfl

lemma g2WtCoord_zsmul (i : Fin 2) (a : ℤ) (μ : ℤ × ℤ) :
    g2WtCoord i (a • μ) = a * g2WtCoord i μ := by
  fin_cases i <;> rfl

@[simp] lemma g2WtCoord_simpleRoot (i : Fin 2) :
    g2WtCoord i (g2SimpleRoot i) = 2 := by
  fin_cases i <;> decide

lemma g2WeightForm3_simpleRoot_eq (μ : ℤ × ℤ) (i : Fin 2) :
    g2WeightForm3 μ (g2SimpleRoot i) = (g2Deg i : ℤ) * g2WtCoord i μ := by
  rw [g2WeightForm3_simpleRoot]
  fin_cases i <;> simp [g2Deg_zero, g2Deg_one]

/-- The scaled quantum unit $q_i = v^{d_i}$ ($d_0 = 1, d_1 = 3$). -/
def qUnit (v : Fˣ) (i : Fin 2) : Fˣ := v ^ g2Deg i

@[simp] lemma qUnit_val (v : Fˣ) (i : Fin 2) :
    (qUnit v i : F) = (v : F) ^ g2Deg i := by
  simp [qUnit]

@[simp] lemma qUnit_zero (v : Fˣ) : qUnit v 0 = v := by
  simp [qUnit, g2Deg_zero]

@[simp] lemma qUnit_one (v : Fˣ) : qUnit v 1 = v ^ 3 := by
  simp [qUnit, g2Deg_one]

lemma zpow_g2WeightForm3_simpleRoot (v : Fˣ) (μ : ℤ × ℤ) (i : Fin 2) :
    (v : F) ^ g2WeightForm3 μ (g2SimpleRoot i) = (qUnit v i : F) ^ g2WtCoord i μ := by
  rw [g2WeightForm3_simpleRoot_eq, zpow_mul, zpow_natCast, qUnit_val]

lemma mem_laurentSubring_laurentEval_qUnit [Algebra ℤ F] (v : Fˣ) (i : Fin 2)
    (p : ℤ[T;T⁻¹]) :
    TauCeti.laurentEval (R := ℤ) (qUnit v i) p ∈ laurentSubring v := by
  have hle : laurentSubring (qUnit v i) ≤ laurentSubring v := by
    apply laurentSubring_le_of_mem
    · rw [qUnit_val]; exact pow_mem (mem_laurentSubring_v v) (g2Deg i)
    · rw [qUnit_val, ← inv_pow]; exact pow_mem (mem_laurentSubring_v_inv v) (g2Deg i)
  exact hle (mem_laurentSubring_laurentEval (qUnit v i) p)

lemma map_laurentEval_qUnit {F' : Type*} [Field F'] [inst : Algebra ℤ F] [inst' : Algebra ℤ F']
    {R : Subring F} (φ : R →+* F') {v : Fˣ} {v' : F'ˣ}
    (hv : (v : F) ∈ R) (hvi : (v : F)⁻¹ ∈ R) (hφv : φ ⟨(v : F), hv⟩ = (v' : F'))
    (i : Fin 2) (p : ℤ[T;T⁻¹])
    (hp : TauCeti.laurentEval (R := ℤ) (qUnit v i) p ∈ R) :
    φ ⟨TauCeti.laurentEval (R := ℤ) (qUnit v i) p, hp⟩ =
      TauCeti.laurentEval (R := ℤ) (qUnit v' i) p := by
  have hA : Ring.toIntAlgebra F = inst := Subsingleton.elim _ _
  have hA' : Ring.toIntAlgebra F' = inst' := Subsingleton.elim _ _
  subst hA; subst hA'
  have hq : (qUnit v i : F) ∈ R := by rw [qUnit_val]; exact pow_mem hv (g2Deg i)
  have hqi : (qUnit v i : F)⁻¹ ∈ R := by rw [qUnit_val, ← inv_pow]; exact pow_mem hvi (g2Deg i)
  have hφq : φ ⟨(qUnit v i : F), hq⟩ = (qUnit v' i : F') := by
    have heq : (⟨(qUnit v i : F), hq⟩ : R) = ⟨(v : F), hv⟩ ^ g2Deg i :=
      Subtype.ext (by simp [qUnit_val])
    rw [heq, map_pow, hφv, qUnit_val]
  have hle : laurentSubring (qUnit v i) ≤ R := laurentSubring_le_of_mem hq hqi
  let g1 : ℤ[T;T⁻¹] →+* F' :=
    φ.comp ((Subring.inclusion hle).comp
      ((TauCeti.laurentEval (R := ℤ) (qUnit v i)).toRingHom.codRestrict
        (laurentSubring (qUnit v i)) (mem_laurentSubring_laurentEval (qUnit v i))))
  let g2 : ℤ[T;T⁻¹] →+* F' := (TauCeti.laurentEval (R := ℤ) (qUnit v' i)).toRingHom
  have hEq : g1 = g2 := by
    apply RingHom.ext fun q ↦ ?_
    induction q using LaurentPolynomial.induction_on_mul_T with
    | mul_T f n =>
      rw [map_mul, map_mul]
      have hT : g1 (LaurentPolynomial.T (-(n : ℤ))) = g2 (LaurentPolynomial.T (-(n : ℤ))) := by
        change φ ⟨TauCeti.laurentEval (R := ℤ) (qUnit v i) (LaurentPolynomial.T (-(n : ℤ))), _⟩ =
          TauCeti.laurentEval (R := ℤ) (qUnit v' i) (LaurentPolynomial.T (-(n : ℤ)))
        have h1 : TauCeti.laurentEval (R := ℤ) (qUnit v i) (LaurentPolynomial.T (-(n : ℤ))) =
            (qUnit v i : F) ^ (-(n : ℤ)) := by simp [TauCeti.laurentEval_T]
        have h2 : TauCeti.laurentEval (R := ℤ) (qUnit v' i) (LaurentPolynomial.T (-(n : ℤ))) =
            (qUnit v' i : F') ^ (-(n : ℤ)) := by simp [TauCeti.laurentEval_T]
        have hsub : (⟨TauCeti.laurentEval (R := ℤ) (qUnit v i) (LaurentPolynomial.T (-(n : ℤ))),
            hle (mem_laurentSubring_laurentEval (qUnit v i) (LaurentPolynomial.T (-(n : ℤ))))⟩ :
              R) =
            ⟨(qUnit v i : F) ^ (-(n : ℤ)), hle (mem_laurentSubring_zpow (qUnit v i) (-(n : ℤ)))⟩ :=
          Subtype.ext h1
        rw [hsub, h2]
        exact map_zpow_of_map_v φ hq hqi hφq (-(n : ℤ))
      rw [hT]; congr 1
      induction f using Polynomial.induction_on' with
      | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
      | monomial k a =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, Polynomial.toLaurent_C, map_pow,
          Polynomial.toLaurent_X, map_mul, map_mul, map_pow, map_pow]
        have hC : g1 (LaurentPolynomial.C a) = g2 (LaurentPolynomial.C a) := by
          change φ ⟨TauCeti.laurentEval (R := ℤ) (qUnit v i) (LaurentPolynomial.C a), _⟩ =
            TauCeti.laurentEval (R := ℤ) (qUnit v' i) (LaurentPolynomial.C a)
          have ha1 : (⟨TauCeti.laurentEval (R := ℤ) (qUnit v i) (LaurentPolynomial.C a),
              hle (mem_laurentSubring_laurentEval (qUnit v i) (LaurentPolynomial.C a))⟩ : R) =
              (a : R) := Subtype.ext (by simp)
          rw [ha1, map_intCast, AlgHom.apply_laurentPolynomial_C, eq_intCast]
        have hX : g1 (LaurentPolynomial.T 1) = g2 (LaurentPolynomial.T 1) := by
          change φ ⟨TauCeti.laurentEval (R := ℤ) (qUnit v i) (LaurentPolynomial.T 1), _⟩ =
            TauCeti.laurentEval (R := ℤ) (qUnit v' i) (LaurentPolynomial.T 1)
          have h1 : (⟨TauCeti.laurentEval (R := ℤ) (qUnit v i) (LaurentPolynomial.T 1),
              hle (mem_laurentSubring_laurentEval (qUnit v i) (LaurentPolynomial.T 1))⟩ : R) =
              ⟨(qUnit v i : F), hq⟩ := Subtype.ext (by simp [TauCeti.laurentEval_T])
          rw [h1, hφq, TauCeti.laurentEval_T, zpow_one]
        rw [hC, hX]
  have hp' := congrFun (congrArg DFunLike.coe hEq) p
  exact hp'

lemma laurentEval_qUnit_quantumInteger_ne_zero (i : Fin 2) {m : ℤ} (hm : m ≠ 0) :
    TauCeti.laurentEval (R := ℤ) (qUnit g2RatParam i) (TauCeti.laurentQuantumInteger m) ≠ 0 := by
  intro h0
  have hmul := TauCeti.sub_inv_mul_laurentEval_laurentQuantumInteger (qUnit g2RatParam i) m
  have hA : Ring.toIntAlgebra (RatFunc ℂ) = RatFunc.instAlgebraOfPolynomial ℂ ℤ :=
    Subsingleton.elim _ _
  have h0' : @TauCeti.laurentEval ℤ _ (RatFunc ℂ) _ (Ring.toIntAlgebra (RatFunc ℂ))
      (qUnit g2RatParam i) (TauCeti.laurentQuantumInteger m) = 0 := by
    rw [hA]; exact h0
  rw [h0', mul_zero] at hmul
  have heq : (qUnit g2RatParam i : RatFunc ℂ) ^ m = (qUnit g2RatParam i : RatFunc ℂ) ^ (-m) := by
    simpa [Units.val_zpow_eq_zpow_val] using (sub_eq_zero.mp hmul.symm)
  have h1 : (qUnit g2RatParam i : RatFunc ℂ) ^ (2 * m) = 1 := by
    have h2 := congrArg (· * (qUnit g2RatParam i : RatFunc ℂ) ^ m) heq
    rw [← zpow_add₀ (qUnit g2RatParam i).ne_zero, ← zpow_add₀ (qUnit g2RatParam i).ne_zero,
      neg_add_cancel, zpow_zero, ← two_mul] at h2
    exact h2
  rw [qUnit_val, ← zpow_natCast, ← zpow_mul] at h1
  refine g2RatParam_zpow_ne_one ?_ h1
  have hd : (g2Deg i : ℤ) ≠ 0 := by fin_cases i <;> decide
  exact mul_ne_zero hd (mul_ne_zero (by decide) hm)

lemma laurentEval_qUnit_factorial_ne_zero (i : Fin 2) (r : ℕ) :
    TauCeti.laurentEval (R := ℤ) (qUnit g2RatParam i) (TauCeti.laurentQuantumFactorial r) ≠ 0 := by
  rw [TauCeti.laurentQuantumFactorial_def, map_prod]
  refine Finset.prod_ne_zero_iff.mpr fun j _ ↦ ?_
  exact laurentEval_qUnit_quantumInteger_ne_zero i (by positivity)

/-! ### 2. Lusztig Divided Powers `divPowE` and `divPowF` on $P_n$ -/

/-- Divided power $E_i^{(r)}$ on the $7$-dimensional fundamental representation $V(\omega_1)$. -/
def g2FundDivPowE (v : Fˣ) (i : Fin 2) : ℕ → Module.End F (Fin 7 → F)
  | 0 => LinearMap.id
  | 1 => g2FundActE v i
  | 2 =>
    if i = 0 then
      { toFun := fun u a ↦ if a = 2 then u 4 else 0
        map_add' := fun _ _ ↦ by funext a; by_cases h : a = 2 <;> simp [h]
        map_smul' := fun _ _ ↦ by funext a; by_cases h : a = 2 <;> simp [h] }
    else 0
  | _ + 3 => 0

/-- Divided power $F_i^{(r)}$ on $V(\omega_1)$, defined by reversal symmetry. -/
def g2FundDivPowF (v : Fˣ) (i : Fin 2) (r : ℕ) : Module.End F (Fin 7 → F) :=
  g2FundRevLin ∘ₗ g2FundDivPowE v i r ∘ₗ g2FundRevLin

@[simp] lemma g2FundDivPowE_zero (v : Fˣ) (i : Fin 2) :
    g2FundDivPowE v i 0 = LinearMap.id := rfl

@[simp] lemma g2FundDivPowE_one (v : Fˣ) (i : Fin 2) :
    g2FundDivPowE v i 1 = g2FundActE v i := rfl

@[simp] lemma g2FundDivPowF_zero (v : Fˣ) (i : Fin 2) :
    g2FundDivPowF v i 0 = LinearMap.id := by
  ext u a; simp [g2FundDivPowF]

@[simp] lemma g2FundDivPowF_one (v : Fˣ) (i : Fin 2) :
    g2FundDivPowF v i 1 = g2FundActF v i := rfl

lemma g2FundDivPowE_eq_zero_of_gt (v : Fˣ) (i : Fin 2) {r : ℕ} (hr : 2 < r) :
    g2FundDivPowE v i r = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show 3 ≤ r by omega)
  rw [add_comm]; rfl

lemma g2FundDivPowF_eq_zero_of_gt (v : Fˣ) (i : Fin 2) {r : ℕ} (hr : 2 < r) :
    g2FundDivPowF v i r = 0 := by
  rw [g2FundDivPowF, g2FundDivPowE_eq_zero_of_gt v i hr]; simp

lemma g2FundDivPowE_laurent (v : Fˣ) (i : Fin 2) (r : ℕ) :
    IsLaurentMap v (g2FundDivPowE v i r) := by
  match r with
  | 0 => exact hasMatEntries_id _
  | 1 =>
    intro b a
    have hq2 : (v : F) + (v : F)⁻¹ ∈ laurentSubring v :=
      (laurentSubring v).add_mem (mem_laurentSubring_v v) (mem_laurentSubring_v_inv v)
    fin_cases i <;> fin_cases b <;> fin_cases a <;>
      simp [g2FundDivPowE, g2FundActE_single_vec, g2Q2_def, hq2]
  | 2 =>
    intro b a
    fin_cases i <;> fin_cases b <;> fin_cases a <;> simp [g2FundDivPowE]
  | _ + 3 => exact hasMatEntries_zero _

lemma g2FundDivPowF_laurent (v : Fˣ) (i : Fin 2) (r : ℕ) :
    IsLaurentMap v (g2FundDivPowF v i r) := by
  have hrev : IsLaurentMap v (g2FundRevLin (F := F)) := fun b a ↦ by
    rw [g2FundRevLin_single]
    by_cases h : a = g2FundRev b <;> simp [h]
  exact hrev.comp ((g2FundDivPowE_laurent v i r).comp hrev)

lemma mapMat_g2FundDivPowE {F' : Type*} [Field F'] {R : Subring F} (φ : R →+* F')
    {v : Fˣ} {v' : F'ˣ} (hv : (v : F) ∈ R) (hvi : (v : F)⁻¹ ∈ R)
    (hφv : φ ⟨(v : F), hv⟩ = (v' : F')) (i : Fin 2) (r : ℕ)
    (h : HasMatEntries R (g2FundDivPowE v i r)) :
    mapMat φ (g2FundDivPowE v i r) h = g2FundDivPowE v' i r := by
  have h0 : φ ⟨0, R.zero_mem⟩ = 0 := map_zero φ
  have h1 : φ ⟨1, R.one_mem⟩ = 1 := map_one φ
  match r with
  | 0 => exact (mapMat_congr φ h (hasMatEntries_id R) rfl).trans (mapMat_id φ)
  | 1 =>
    refine mapMat_eq_of_entries φ _ h _ fun b a ↦ ?_
    have hφvi : φ ⟨(v : F)⁻¹, hvi⟩ = (v' : F')⁻¹ := by
      have h' := map_zpow_of_map_v φ hv hvi hφv (-1)
      simpa using h'
    have hq2 : φ ⟨(v : F) + (v : F)⁻¹, R.add_mem hv hvi⟩ = (v' : F') + (v' : F')⁻¹ := by
      have heq : (⟨(v : F) + (v : F)⁻¹, R.add_mem hv hvi⟩ : R) =
          ⟨(v : F), hv⟩ + ⟨(v : F)⁻¹, hvi⟩ := Subtype.ext rfl
      rw [heq, map_add, hφv, hφvi]
    fin_cases i <;> fin_cases b <;> fin_cases a <;>
      simp [g2FundDivPowE, g2FundActE_single_vec, g2Q2_def, h0, h1, hq2]
  | 2 =>
    refine mapMat_eq_of_entries φ _ h _ fun b a ↦ ?_
    fin_cases i <;> fin_cases b <;> fin_cases a <;> simp [g2FundDivPowE, h0, h1]
  | _ + 3 => exact (mapMat_congr φ h (hasMatEntries_zero R) rfl).trans (mapMat_zero φ)

lemma mapMat_g2FundDivPowF {F' : Type*} [Field F'] {R : Subring F} (φ : R →+* F')
    {v : Fˣ} {v' : F'ˣ} (hv : (v : F) ∈ R) (hvi : (v : F)⁻¹ ∈ R)
    (hφv : φ ⟨(v : F), hv⟩ = (v' : F')) (i : Fin 2) (r : ℕ)
    (h : HasMatEntries R (g2FundDivPowF v i r)) :
    mapMat φ (g2FundDivPowF v i r) h = g2FundDivPowF v' i r := by
  have h0 : φ ⟨0, R.zero_mem⟩ = 0 := map_zero φ
  have h1 : φ ⟨1, R.one_mem⟩ = 1 := map_one φ
  have hrev : HasMatEntries R (g2FundRevLin (F := F)) := fun b a ↦ by
    rw [g2FundRevLin_single]
    by_cases h : a = g2FundRev b <;> simp [h]
  have hE : HasMatEntries R (g2FundDivPowE v i r) :=
    (g2FundDivPowE_laurent v i r).of_le (laurentSubring_le_of_mem hv hvi)
  have hmrev : mapMat φ (g2FundRevLin (F := F)) hrev = g2FundRevLin := by
    refine mapMat_eq_of_entries φ _ hrev _ fun b a ↦ ?_
    by_cases h : g2FundRev a = b
    · simp [h, h1]
    · simp [h, h0]
  refine (mapMat_congr φ h (hrev.comp (hE.comp hrev)) rfl).trans ?_
  rw [mapMat_comp φ hrev (hE.comp hrev), mapMat_comp φ hE hrev, hmrev,
    mapMat_g2FundDivPowE φ hv hvi hφv i r hE]
  rfl

lemma laurentFactorial_smul_g2FundDivPowE [Algebra ℤ F] (v : Fˣ) (i : Fin 2) (r : ℕ) :
    TauCeti.laurentEval (R := ℤ) (qUnit v i) (TauCeti.laurentQuantumFactorial r) •
      g2FundDivPowE v i r = g2FundActE v i ^ r := by
  match r with
  | 0 => simp [TauCeti.laurentQuantumFactorial_zero, Module.End.one_eq_id]
  | 1 =>
    rw [TauCeti.laurentQuantumFactorial_succ, TauCeti.laurentQuantumFactorial_zero,
      Nat.cast_zero, zero_add, TauCeti.laurentQuantumInteger_one, one_mul, map_one, one_smul,
      pow_one, g2FundDivPowE_one]
  | 2 =>
    have h2 : TauCeti.laurentEval (R := ℤ) (qUnit v i) (TauCeti.laurentQuantumFactorial 2) =
        (qUnit v i : F) + (qUnit v i : F)⁻¹ := by
      have hfac : TauCeti.laurentQuantumFactorial 2 = TauCeti.laurentQuantumInteger 2 := by
        rw [TauCeti.laurentQuantumFactorial_succ, TauCeti.laurentQuantumFactorial_succ,
          TauCeti.laurentQuantumFactorial_zero, Nat.cast_zero, zero_add, Nat.cast_one,
          TauCeti.laurentQuantumInteger_one, one_mul, one_mul]
        norm_num
      have h2eq : TauCeti.laurentQuantumInteger 2 =
          LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) := by
        have h := TauCeti.laurentQuantumInteger_add 1 1
        rw [show (1 : ℤ) + 1 = 2 by norm_num, TauCeti.laurentQuantumInteger_one] at h
        simpa [add_comm] using h
      rw [hfac, h2eq, map_add, TauCeti.laurentEval_T, TauCeti.laurentEval_T]
      simp
    rw [h2, pow_two]
    refine linMap_ext_single fun b a ↦ ?_
    fin_cases i <;> fin_cases b <;> fin_cases a <;>
      simp [g2FundDivPowE, g2FundActE_single_vec, g2Q2_def, mul_apply_eq_comp]
  | k + 3 =>
    have h3 : g2FundActE v i ^ 3 = 0 := by
      rw [pow_succ, pow_two]
      refine linMap_ext_single fun b a ↦ ?_
      fin_cases i <;> fin_cases b <;> fin_cases a <;>
        simp [g2FundActE_single_vec, mul_apply_eq_comp]
    rw [show g2FundDivPowE v i (k + 3) = 0 from rfl, smul_zero,
      show k + 3 = 3 + k by omega, pow_add, h3, zero_mul]

lemma laurentFactorial_smul_g2FundDivPowF [Algebra ℤ F] (v : Fˣ) (i : Fin 2) (r : ℕ) :
    TauCeti.laurentEval (R := ℤ) (qUnit v i) (TauCeti.laurentQuantumFactorial r) •
      g2FundDivPowF v i r = g2FundActF v i ^ r := by
  have hrr : g2FundRevLin (F := F) ∘ₗ g2FundRevLin = LinearMap.id := by ext u a; simp
  have hpow : ∀ k : ℕ, g2FundActF v i ^ k =
      g2FundRevLin ∘ₗ (g2FundActE v i ^ k) ∘ₗ g2FundRevLin := by
    intro k
    induction k with
    | zero => rw [pow_zero, pow_zero, Module.End.one_eq_id, LinearMap.id_comp, hrr]
    | succ k ih =>
      rw [pow_succ, ih, pow_succ, Module.End.mul_eq_comp, Module.End.mul_eq_comp]
      change (g2FundRevLin ∘ₗ (g2FundActE v i ^ k) ∘ₗ g2FundRevLin) ∘ₗ
        (g2FundRevLin ∘ₗ g2FundActE v i ∘ₗ g2FundRevLin) = _
      simp only [LinearMap.comp_assoc]
      rw [← LinearMap.comp_assoc (f := g2FundActE v i ∘ₗ g2FundRevLin)
        (g := g2FundRevLin) (h := g2FundRevLin), hrr, LinearMap.id_comp]
  rw [hpow, ← laurentFactorial_smul_g2FundDivPowE v i r]
  ext u a
  simp [g2FundDivPowF]

/-- Diagonal Cartan operator $K_i$ on $P_n$ with eigenvalue
$q_i^{\langle \mu, \alpha_i^\vee \rangle}$. -/
def powOpK (v : Fˣ) (n : ℕ) (i : Fin 2) : Module.End F (g2FundPowIdx n → F) :=
  diagEnd fun p ↦ (qUnit v i : F) ^ g2WtCoord i (g2PowWt p)

/-- Inverse diagonal Cartan operator $K_i^{-1}$ on $P_n$. -/
def powOpKInv (v : Fˣ) (n : ℕ) (i : Fin 2) : Module.End F (g2FundPowIdx n → F) :=
  diagEnd fun p ↦ (qUnit v i : F) ^ (-g2WtCoord i (g2PowWt p))

/-- Inverse diagonal Cartan operator $K_i^{-1}$ on $V(\omega_1)$. -/
def fundOpKInv (v : Fˣ) (i : Fin 2) : Module.End F (Fin 7 → F) :=
  diagEnd fun a ↦ (qUnit v i : F) ^ (-g2WtCoord i (g2FundWt a))

lemma powOpK_pow_apply (v : Fˣ) (n : ℕ) (i : Fin 2) (s : ℕ)
    (x : g2FundPowIdx n → F) (p : g2FundPowIdx n) :
    (powOpK v n i ^ s) x p =
      (qUnit v i : F) ^ ((s : ℤ) * g2WtCoord i (g2PowWt p)) * x p := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [pow_succ', mul_apply_eq_comp]
    change (qUnit v i : F) ^ g2WtCoord i (g2PowWt p) * (powOpK v n i ^ s) x p = _
    rw [ih, ← mul_assoc, ← zpow_add₀ (qUnit v i).ne_zero]
    congr 2; push_cast; ring

lemma powOpKInv_pow_apply (v : Fˣ) (n : ℕ) (i : Fin 2) (s : ℕ)
    (x : g2FundPowIdx n → F) (p : g2FundPowIdx n) :
    (powOpKInv v n i ^ s) x p =
      (qUnit v i : F) ^ (-(s : ℤ) * g2WtCoord i (g2PowWt p)) * x p := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [pow_succ', mul_apply_eq_comp]
    change (qUnit v i : F) ^ (-g2WtCoord i (g2PowWt p)) * (powOpKInv v n i ^ s) x p = _
    rw [ih, ← mul_assoc, ← zpow_add₀ (qUnit v i).ne_zero]
    congr 2; push_cast; ring

lemma fundOpKInv_pow_apply (v : Fˣ) (i : Fin 2) (s : ℕ)
    (x : Fin 7 → F) (a : Fin 7) :
    (fundOpKInv v i ^ s) x a =
      (qUnit v i : F) ^ (-(s : ℤ) * g2WtCoord i (g2FundWt a)) * x a := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [pow_succ', mul_apply_eq_comp]
    change (qUnit v i : F) ^ (-g2WtCoord i (g2FundWt a)) * (fundOpKInv v i ^ s) x a = _
    rw [ih, ← mul_assoc, ← zpow_add₀ (qUnit v i).ne_zero]
    congr 2; push_cast; ring

/-- Lusztig divided power $E_i^{(r)}$ on $P_n = V(\omega_1)^{\otimes n}$ defined recursively via the
quantum binomial coproduct formula. -/
def divPowE (v : Fˣ) : ∀ (n : ℕ), Fin 2 → ℕ → Module.End F (g2FundPowIdx n → F)
  | 0, _, 0 => LinearMap.id
  | 0, _, _ + 1 => 0
  | n + 1, i, r =>
      (∑ s ∈ Finset.range (r + 1),
        ((qUnit v i : F) ^ ((s : ℤ) * ((r - s : ℕ) : ℤ))) •
          kronMap (divPowE v n i (r - s) ∘ₗ (powOpK v n i ^ s)) (g2FundDivPowE v i s) :
        Module.End F (g2FundPowIdx n × Fin 7 → F))

/-- Lusztig divided power $F_i^{(r)}$ on $P_n = V(\omega_1)^{\otimes n}$ defined recursively via the
quantum binomial coproduct formula. -/
def divPowF (v : Fˣ) : ∀ (n : ℕ), Fin 2 → ℕ → Module.End F (g2FundPowIdx n → F)
  | 0, _, 0 => LinearMap.id
  | 0, _, _ + 1 => 0
  | n + 1, i, r =>
      (∑ s ∈ Finset.range (r + 1),
        ((qUnit v i : F) ^ ((s : ℤ) * ((r - s : ℕ) : ℤ))) •
          kronMap (divPowF v n i (r - s)) (g2FundDivPowF v i s ∘ₗ (fundOpKInv v i ^ (r - s))) :
        Module.End F (g2FundPowIdx n × Fin 7 → F))

@[simp] lemma divPowE_zero_nat (v : Fˣ) :
    ∀ (n : ℕ) (i : Fin 2), divPowE v n i 0 = LinearMap.id
  | 0, _ => rfl
  | n + 1, i => by
    change (∑ s ∈ Finset.range 1,
      ((qUnit v i : F) ^ ((s : ℤ) * ((0 - s : ℕ) : ℤ))) •
        kronMap (divPowE v n i (0 - s) ∘ₗ (powOpK v n i ^ s)) (g2FundDivPowE v i s) :
      Module.End F (g2FundPowIdx n × Fin 7 → F)) = LinearMap.id
    simp [divPowE_zero_nat v n i, Module.End.one_eq_id, kronMap_id]

@[simp] lemma divPowF_zero_nat (v : Fˣ) :
    ∀ (n : ℕ) (i : Fin 2), divPowF v n i 0 = LinearMap.id
  | 0, _ => rfl
  | n + 1, i => by
    change (∑ s ∈ Finset.range 1,
      ((qUnit v i : F) ^ ((s : ℤ) * ((0 - s : ℕ) : ℤ))) •
        kronMap (divPowF v n i (0 - s)) (g2FundDivPowF v i s ∘ₗ (fundOpKInv v i ^ (0 - s))) :
      Module.End F (g2FundPowIdx n × Fin 7 → F)) = LinearMap.id
    simp [divPowF_zero_nat v n i, Module.End.one_eq_id, kronMap_id]

lemma divPowE_one (v : Fˣ) :
    ∀ (n : ℕ) (i : Fin 2), divPowE v n i 1 = g2PowActE v n i
  | 0, _ => rfl
  | n + 1, i => by
    change (∑ s ∈ Finset.range 2,
      ((qUnit v i : F) ^ ((s : ℤ) * ((1 - s : ℕ) : ℤ))) •
        kronMap (divPowE v n i (1 - s) ∘ₗ (powOpK v n i ^ s)) (g2FundDivPowE v i s) :
      Module.End F (g2FundPowIdx n × Fin 7 → F)) =
      kronMap (g2PowActE v n i) LinearMap.id +
        kronMap (diagEnd fun p ↦ (v : F) ^ g2WeightForm3 (g2PowWt p) (g2RootVec (g2UnitDeg i)))
          (g2FundActE v i)
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.sub_zero, Nat.sub_self, Nat.cast_zero, mul_zero, zero_mul, zpow_zero, one_smul,
      pow_zero, pow_one, Module.End.one_eq_id, LinearMap.comp_id, LinearMap.id_comp,
      divPowE_zero_nat, divPowE_one v n i, g2FundDivPowE_zero, g2FundDivPowE_one]
    congr 2
    rw [powOpK]
    congr 1
    funext p
    rw [g2RootVec_unitDeg, zpow_g2WeightForm3_simpleRoot]

lemma divPowF_one (v : Fˣ) :
    ∀ (n : ℕ) (i : Fin 2), divPowF v n i 1 = g2PowActF v n i
  | 0, _ => rfl
  | n + 1, i => by
    change (∑ s ∈ Finset.range 2,
      ((qUnit v i : F) ^ ((s : ℤ) * ((1 - s : ℕ) : ℤ))) •
        kronMap (divPowF v n i (1 - s)) (g2FundDivPowF v i s ∘ₗ (fundOpKInv v i ^ (1 - s))) :
      Module.End F (g2FundPowIdx n × Fin 7 → F)) =
      kronMap (g2PowActF v n i)
        (diagEnd fun a ↦ (v : F) ^ (-g2WeightForm3 (g2FundWt a) (g2RootVec (g2UnitDeg i)))) +
        kronMap LinearMap.id (g2FundActF v i)
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.sub_zero, Nat.sub_self, Nat.cast_zero, mul_zero, zero_mul, zpow_zero, one_smul,
      pow_zero, pow_one, Module.End.one_eq_id, LinearMap.comp_id, LinearMap.id_comp,
      divPowF_zero_nat, divPowF_one v n i, g2FundDivPowF_zero, g2FundDivPowF_one]
    congr 3
    rw [fundOpKInv]
    congr 1
    funext a
    rw [g2RootVec_unitDeg, g2WeightForm3_simpleRoot_eq, ← mul_neg, zpow_mul, zpow_natCast,
      qUnit_val]

lemma divPowE_eq_zero_of_gt (v : Fˣ) (i : Fin 2) :
    ∀ (n r : ℕ), 2 * n < r → divPowE v n i r = 0
  | 0, r, hr => by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ r by omega)
    rw [add_comm]; rfl
  | n + 1, r, hr => by
    change (∑ s ∈ Finset.range (r + 1),
      ((qUnit v i : F) ^ ((s : ℤ) * ((r - s : ℕ) : ℤ))) •
        kronMap (divPowE v n i (r - s) ∘ₗ (powOpK v n i ^ s)) (g2FundDivPowE v i s) :
      Module.End F (g2FundPowIdx n × Fin 7 → F)) = 0
    refine Finset.sum_eq_zero fun s hs ↦ ?_
    by_cases h2 : 2 < s
    · rw [g2FundDivPowE_eq_zero_of_gt v i h2, kronMap_zero_right, smul_zero]
    · have hgt : 2 * n < r - s := by omega
      rw [divPowE_eq_zero_of_gt v i n (r - s) hgt, LinearMap.zero_comp, kronMap_zero_left,
        smul_zero]

lemma divPowF_eq_zero_of_gt (v : Fˣ) (i : Fin 2) :
    ∀ (n r : ℕ), 2 * n < r → divPowF v n i r = 0
  | 0, r, hr => by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ r by omega)
    rw [add_comm]; rfl
  | n + 1, r, hr => by
    change (∑ s ∈ Finset.range (r + 1),
      ((qUnit v i : F) ^ ((s : ℤ) * ((r - s : ℕ) : ℤ))) •
        kronMap (divPowF v n i (r - s)) (g2FundDivPowF v i s ∘ₗ (fundOpKInv v i ^ (r - s))) :
      Module.End F (g2FundPowIdx n × Fin 7 → F)) = 0
    refine Finset.sum_eq_zero fun s hs ↦ ?_
    by_cases h2 : 2 < s
    · rw [g2FundDivPowF_eq_zero_of_gt v i h2, LinearMap.zero_comp, kronMap_zero_right, smul_zero]
    · have hgt : 2 * n < r - s := by omega
      rw [divPowF_eq_zero_of_gt v i n (r - s) hgt, kronMap_zero_left, smul_zero]

lemma g2FundDivPowE_wt (v : Fˣ) (i : Fin 2) (r : ℕ) (a b : Fin 7)
    (h : g2FundDivPowE v i r (Pi.single b 1) a ≠ 0) :
    g2FundWt a = g2FundWt b + (r : ℤ) • g2SimpleRoot i := by
  match r with
  | 0 =>
    simp only [g2FundDivPowE_zero, LinearMap.id_apply] at h
    by_cases hab : a = b
    · subst hab; simp
    · exact (h (Pi.single_eq_of_ne hab 1)).elim
  | 1 =>
    simpa using g2FundActE_wt v i a b h
  | 2 =>
    fin_cases i <;> fin_cases b <;> fin_cases a <;> simp [g2FundDivPowE] at h
    decide
  | _ + 3 => exact (h rfl).elim

lemma g2FundDivPowF_wt (v : Fˣ) (i : Fin 2) (r : ℕ) (a b : Fin 7)
    (h : g2FundDivPowF v i r (Pi.single b 1) a ≠ 0) :
    g2FundWt a = g2FundWt b - (r : ℤ) • g2SimpleRoot i := by
  simp only [g2FundDivPowF, LinearMap.comp_apply, g2FundRevLin_single, g2FundRevLin_apply] at h
  have hw := g2FundDivPowE_wt v i r (g2FundRev a) (g2FundRev b) h
  rw [g2FundWt_rev, g2FundWt_rev] at hw
  calc g2FundWt a = -(-g2FundWt a) := (neg_neg _).symm
    _ = -(-g2FundWt b + (r : ℤ) • g2SimpleRoot i) := by rw [hw]
    _ = g2FundWt b - (r : ℤ) • g2SimpleRoot i := by rw [neg_add, neg_neg, sub_eq_add_neg]

lemma divPowE_wt (v : Fˣ) (i : Fin 2) :
    ∀ (n r : ℕ) (a b : g2FundPowIdx n),
      divPowE v n i r (Pi.single b 1) a ≠ 0 →
      g2PowWt a = g2PowWt b + (r : ℤ) • g2SimpleRoot i
  | 0, 0, (), (), _ => by simp [g2PowWt]
  | 0, _ + 1, (), (), h => (h rfl).elim
  | n + 1, r, (a₁, a₂), (b₁, b₂), h => by
    have h' : (∑ s ∈ Finset.range (r + 1),
        ((qUnit v i : F) ^ ((s : ℤ) * ((r - s : ℕ) : ℤ))) •
          kronMap (divPowE v n i (r - s) ∘ₗ (powOpK v n i ^ s)) (g2FundDivPowE v i s) :
        Module.End F (g2FundPowIdx n × Fin 7 → F)) (Pi.single (b₁, b₂) 1) (a₁, a₂) ≠ 0 := h
    rw [LinearMap.sum_apply, Finset.sum_apply] at h'
    obtain ⟨s, hs, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h'
    simp only [LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, kronMap_single,
      LinearMap.comp_apply] at hne
    have hK : (powOpK v n i ^ s) (Pi.single b₁ (1 : F)) =
        ((qUnit v i : F) ^ ((s : ℤ) * g2WtCoord i (g2PowWt b₁))) • Pi.single b₁ (1 : F) := by
      funext p
      rw [powOpK_pow_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hp : p = b₁
      · subst hp; simp
      · simp [Pi.single_eq_of_ne hp]
    rw [hK, map_smul, Pi.smul_apply, smul_eq_mul] at hne
    have hne1 : divPowE v n i (r - s) (Pi.single b₁ 1) a₁ ≠ 0 := by
      intro hz; apply hne; rw [hz, mul_zero, zero_mul, mul_zero]
    have hne2 : g2FundDivPowE v i s (Pi.single b₂ 1) a₂ ≠ 0 := by
      intro hz; apply hne; rw [hz, mul_zero, mul_zero]
    have hw1 := divPowE_wt v i n (r - s) a₁ b₁ hne1
    have hw2 := g2FundDivPowE_wt v i s a₂ b₂ hne2
    have hsr : s ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    change g2PowWt a₁ + g2FundWt a₂ = g2PowWt b₁ + g2FundWt b₂ + (r : ℤ) • g2SimpleRoot i
    rw [hw1, hw2]
    have hadd : ((r - s : ℕ) : ℤ) + (s : ℤ) = (r : ℤ) := by omega
    rw [← hadd, add_smul]
    abel

lemma divPowF_wt (v : Fˣ) (i : Fin 2) :
    ∀ (n r : ℕ) (a b : g2FundPowIdx n),
      divPowF v n i r (Pi.single b 1) a ≠ 0 →
      g2PowWt a = g2PowWt b - (r : ℤ) • g2SimpleRoot i
  | 0, 0, (), (), _ => by simp [g2PowWt]
  | 0, _ + 1, (), (), h => (h rfl).elim
  | n + 1, r, (a₁, a₂), (b₁, b₂), h => by
    have h' : (∑ s ∈ Finset.range (r + 1),
        ((qUnit v i : F) ^ ((s : ℤ) * ((r - s : ℕ) : ℤ))) •
          kronMap (divPowF v n i (r - s)) (g2FundDivPowF v i s ∘ₗ (fundOpKInv v i ^ (r - s))) :
        Module.End F (g2FundPowIdx n × Fin 7 → F)) (Pi.single (b₁, b₂) 1) (a₁, a₂) ≠ 0 := h
    rw [LinearMap.sum_apply, Finset.sum_apply] at h'
    obtain ⟨s, hs, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h'
    simp only [LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, kronMap_single,
      LinearMap.comp_apply] at hne
    have hK : (fundOpKInv v i ^ (r - s)) (Pi.single b₂ (1 : F)) =
        ((qUnit v i : F) ^ (-((r - s : ℕ) : ℤ) * g2WtCoord i (g2FundWt b₂))) •
          Pi.single b₂ (1 : F) := by
      funext p
      rw [fundOpKInv_pow_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hp : p = b₂
      · subst hp; simp
      · simp [Pi.single_eq_of_ne hp]
    rw [hK, map_smul, Pi.smul_apply, smul_eq_mul] at hne
    have hne1 : divPowF v n i (r - s) (Pi.single b₁ 1) a₁ ≠ 0 := by
      intro hz; apply hne; rw [hz, zero_mul, mul_zero]
    have hne2 : g2FundDivPowF v i s (Pi.single b₂ 1) a₂ ≠ 0 := by
      intro hz; apply hne; rw [hz, mul_zero, mul_zero, mul_zero]
    have hw1 := divPowF_wt v i n (r - s) a₁ b₁ hne1
    have hw2 := g2FundDivPowF_wt v i s a₂ b₂ hne2
    have hsr : s ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    change g2PowWt a₁ + g2FundWt a₂ = g2PowWt b₁ + g2FundWt b₂ - (r : ℤ) • g2SimpleRoot i
    rw [hw1, hw2]
    have hadd : ((r - s : ℕ) : ℤ) + (s : ℤ) = (r : ℤ) := by omega
    rw [← hadd, add_smul]
    abel

lemma hasMatEntries_finset_sum {α β ι : Type*} [DecidableEq α] {R : Subring F}
    (s : Finset ι) (f : ι → (α → F) →ₗ[F] (β → F)) (hf : ∀ x ∈ s, HasMatEntries R (f x)) :
    HasMatEntries R (∑ x ∈ s, f x) := fun a b ↦ by
  rw [LinearMap.sum_apply, Finset.sum_apply]
  exact R.sum_mem fun x hx ↦ hf x hx a b

lemma powOpK_laurent (v : Fˣ) (n : ℕ) (i : Fin 2) : IsLaurentMap v (powOpK v n i) := by
  refine hasMatEntries_diagEnd fun p ↦ ?_
  rw [qUnit_val, ← zpow_natCast, ← zpow_mul]
  exact mem_laurentSubring_zpow v _

lemma powOpKInv_laurent (v : Fˣ) (n : ℕ) (i : Fin 2) : IsLaurentMap v (powOpKInv v n i) := by
  refine hasMatEntries_diagEnd fun p ↦ ?_
  rw [qUnit_val, ← zpow_natCast, ← zpow_mul]
  exact mem_laurentSubring_zpow v _

lemma fundOpKInv_laurent (v : Fˣ) (i : Fin 2) : IsLaurentMap v (fundOpKInv v i) := by
  refine hasMatEntries_diagEnd fun a ↦ ?_
  rw [qUnit_val, ← zpow_natCast, ← zpow_mul]
  exact mem_laurentSubring_zpow v _

lemma divPowE_laurent (v : Fˣ) (i : Fin 2) :
    ∀ (n r : ℕ), IsLaurentMap v (divPowE v n i r)
  | 0, 0 => hasMatEntries_id _
  | 0, _ + 1 => hasMatEntries_zero _
  | n + 1, r => by
    refine hasMatEntries_finset_sum (Finset.range (r + 1)) _ fun s _ ↦ ?_
    have hq : (qUnit v i : F) ^ ((s : ℤ) * ((r - s : ℕ) : ℤ)) ∈ laurentSubring v := by
      rw [qUnit_val, ← zpow_natCast, ← zpow_mul]
      exact mem_laurentSubring_zpow v _
    exact (((divPowE_laurent v i n (r - s)).comp ((powOpK_laurent v n i).pow s)).kronMap
      (g2FundDivPowE_laurent v i s)).smul hq

lemma divPowF_laurent (v : Fˣ) (i : Fin 2) :
    ∀ (n r : ℕ), IsLaurentMap v (divPowF v n i r)
  | 0, 0 => hasMatEntries_id _
  | 0, _ + 1 => hasMatEntries_zero _
  | n + 1, r => by
    refine hasMatEntries_finset_sum (Finset.range (r + 1)) _ fun s _ ↦ ?_
    have hq : (qUnit v i : F) ^ ((s : ℤ) * ((r - s : ℕ) : ℤ)) ∈ laurentSubring v := by
      rw [qUnit_val, ← zpow_natCast, ← zpow_mul]
      exact mem_laurentSubring_zpow v _
    exact ((divPowF_laurent v i n (r - s)).kronMap
      ((g2FundDivPowF_laurent v i s).comp ((fundOpKInv_laurent v i).pow (r - s)))).smul hq

lemma mapMat_powOpK {F' : Type*} [Field F'] {R : Subring F} (φ : R →+* F')
    {v : Fˣ} {v' : F'ˣ} (hv : (v : F) ∈ R) (hvi : (v : F)⁻¹ ∈ R)
    (hφv : φ ⟨(v : F), hv⟩ = (v' : F')) (n : ℕ) (i : Fin 2)
    (h : HasMatEntries R (powOpK v n i)) :
    mapMat φ (powOpK v n i) h = powOpK v' n i := by
  refine mapMat_eq_of_entries φ _ h _ fun a b ↦ ?_
  by_cases hab : b = a
  · subst hab
    have hle : laurentSubring v ≤ R := laurentSubring_le_of_mem hv hvi
    have hvz : (⟨powOpK v n i (Pi.single b 1) b, h b b⟩ : R) =
        ⟨(v : F) ^ ((g2Deg i : ℤ) * g2WtCoord i (g2PowWt b)),
          hle (mem_laurentSubring_zpow v _)⟩ := by
      apply Subtype.ext
      simp only [powOpK, diagEnd_apply, Pi.single_eq_same, mul_one, qUnit_val,
        ← zpow_natCast, ← zpow_mul]
    rw [hvz, map_zpow_of_map_v φ hv hvi hφv _]
    simp only [powOpK, diagEnd_apply, Pi.single_eq_same, mul_one, qUnit_val,
      ← zpow_natCast, ← zpow_mul]
  · have h0 : (⟨powOpK v n i (Pi.single a 1) b, h a b⟩ : R) = 0 :=
      Subtype.ext (by simp [powOpK, diagEnd_apply, Pi.single_eq_of_ne hab])
    rw [h0, map_zero]
    simp [powOpK, diagEnd_apply, Pi.single_eq_of_ne hab]

lemma mapMat_powOpKInv {F' : Type*} [Field F'] {R : Subring F} (φ : R →+* F')
    {v : Fˣ} {v' : F'ˣ} (hv : (v : F) ∈ R) (hvi : (v : F)⁻¹ ∈ R)
    (hφv : φ ⟨(v : F), hv⟩ = (v' : F')) (n : ℕ) (i : Fin 2)
    (h : HasMatEntries R (powOpKInv v n i)) :
    mapMat φ (powOpKInv v n i) h = powOpKInv v' n i := by
  refine mapMat_eq_of_entries φ _ h _ fun a b ↦ ?_
  by_cases hab : b = a
  · subst hab
    have hle : laurentSubring v ≤ R := laurentSubring_le_of_mem hv hvi
    have hvz : (⟨powOpKInv v n i (Pi.single b 1) b, h b b⟩ : R) =
        ⟨(v : F) ^ ((g2Deg i : ℤ) * (-g2WtCoord i (g2PowWt b))),
          hle (mem_laurentSubring_zpow v _)⟩ := by
      apply Subtype.ext
      simp only [powOpKInv, diagEnd_apply, Pi.single_eq_same, mul_one, qUnit_val,
        ← zpow_natCast, ← zpow_mul]
    rw [hvz, map_zpow_of_map_v φ hv hvi hφv _]
    simp only [powOpKInv, diagEnd_apply, Pi.single_eq_same, mul_one, qUnit_val,
      ← zpow_natCast, ← zpow_mul]
  · have h0 : (⟨powOpKInv v n i (Pi.single a 1) b, h a b⟩ : R) = 0 :=
      Subtype.ext (by simp [powOpKInv, diagEnd_apply, Pi.single_eq_of_ne hab])
    rw [h0, map_zero]
    simp [powOpKInv, diagEnd_apply, Pi.single_eq_of_ne hab]

lemma mapMat_fundOpKInv {F' : Type*} [Field F'] {R : Subring F} (φ : R →+* F')
    {v : Fˣ} {v' : F'ˣ} (hv : (v : F) ∈ R) (hvi : (v : F)⁻¹ ∈ R)
    (hφv : φ ⟨(v : F), hv⟩ = (v' : F')) (i : Fin 2)
    (h : HasMatEntries R (fundOpKInv v i)) :
    mapMat φ (fundOpKInv v i) h = fundOpKInv v' i := by
  refine mapMat_eq_of_entries φ _ h _ fun a b ↦ ?_
  by_cases hab : b = a
  · subst hab
    have hle : laurentSubring v ≤ R := laurentSubring_le_of_mem hv hvi
    have hvz : (⟨fundOpKInv v i (Pi.single b 1) b, h b b⟩ : R) =
        ⟨(v : F) ^ ((g2Deg i : ℤ) * (-g2WtCoord i (g2FundWt b))),
          hle (mem_laurentSubring_zpow v _)⟩ := by
      apply Subtype.ext
      simp only [fundOpKInv, diagEnd_apply, Pi.single_eq_same, mul_one, qUnit_val,
        ← zpow_natCast, ← zpow_mul]
    rw [hvz, map_zpow_of_map_v φ hv hvi hφv _]
    simp only [fundOpKInv, diagEnd_apply, Pi.single_eq_same, mul_one, qUnit_val,
      ← zpow_natCast, ← zpow_mul]
  · have h0 : (⟨fundOpKInv v i (Pi.single a 1) b, h a b⟩ : R) = 0 :=
      Subtype.ext (by simp [fundOpKInv, diagEnd_apply, Pi.single_eq_of_ne hab])
    rw [h0, map_zero]
    simp [fundOpKInv, diagEnd_apply, Pi.single_eq_of_ne hab]

lemma mapMat_divPowE {F' : Type*} [Field F'] {R : Subring F} (φ : R →+* F')
    {v : Fˣ} {v' : F'ˣ} (hv : (v : F) ∈ R) (hvi : (v : F)⁻¹ ∈ R)
    (hφv : φ ⟨(v : F), hv⟩ = (v' : F')) (i : Fin 2) :
    ∀ (n r : ℕ) (h : HasMatEntries R (divPowE v n i r)),
      mapMat φ (divPowE v n i r) h = divPowE v' n i r
  | 0, 0, h => (mapMat_congr φ h (hasMatEntries_id R) rfl).trans (mapMat_id φ)
  | 0, _ + 1, h => (mapMat_congr φ h (hasMatEntries_zero R) rfl).trans (mapMat_zero φ)
  | n + 1, r, h => by
    have hle : laurentSubring v ≤ R := laurentSubring_le_of_mem hv hvi
    let term (s : ℕ) : Module.End F (g2FundPowIdx n × Fin 7 → F) :=
      ((qUnit v i : F) ^ ((s : ℤ) * ((r - s : ℕ) : ℤ))) •
        kronMap (divPowE v n i (r - s) ∘ₗ (powOpK v n i ^ s)) (g2FundDivPowE v i s)
    have hterm (s : ℕ) : HasMatEntries R (term s) := by
      have hq : (qUnit v i : F) ^ ((s : ℤ) * ((r - s : ℕ) : ℤ)) ∈ R := by
        rw [qUnit_val, ← zpow_natCast, ← zpow_mul]
        exact hle (mem_laurentSubring_zpow v _)
      exact ((((divPowE_laurent v i n (r - s)).of_le hle).comp
        (((powOpK_laurent v n i).of_le hle).pow s)).kronMap
        ((g2FundDivPowE_laurent v i s).of_le hle)).smul hq
    refine mapMat_eq_of_entries φ _ h _
      fun (a : g2FundPowIdx n × Fin 7) (b : g2FundPowIdx n × Fin 7) ↦ ?_
    have hsum : (⟨divPowE v (n + 1) i r (Pi.single a 1) b, h a b⟩ : R) =
        ∑ s ∈ Finset.range (r + 1), ⟨term s (Pi.single a 1) b, hterm s a b⟩ := by
      apply Subtype.ext
      change (∑ s ∈ Finset.range (r + 1), term s) (Pi.single a 1) b =
        R.subtype (∑ s ∈ Finset.range (r + 1), ⟨term s (Pi.single a 1) b, hterm s a b⟩)
      rw [LinearMap.sum_apply, Finset.sum_apply, map_sum]; rfl
    rw [hsum, map_sum]
    change (∑ s ∈ Finset.range (r + 1),
      ((qUnit v' i : F') ^ ((s : ℤ) * ((r - s : ℕ) : ℤ))) •
        kronMap (divPowE v' n i (r - s) ∘ₗ (powOpK v' n i ^ s)) (g2FundDivPowE v' i s) :
      Module.End F' (g2FundPowIdx n × Fin 7 → F')) (Pi.single a 1) b = _
    rw [LinearMap.sum_apply, Finset.sum_apply]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hq : (qUnit v i : F) ^ ((s : ℤ) * ((r - s : ℕ) : ℤ)) ∈ R := by
      rw [qUnit_val, ← zpow_natCast, ← zpow_mul]
      exact hle (mem_laurentSubring_zpow v _)
    have hE := (divPowE_laurent v i n (r - s)).of_le hle
    have hK := (powOpK_laurent v n i).of_le hle
    have hF := (g2FundDivPowE_laurent v i s).of_le hle
    have hstep := congrFun (congrArg (fun L ↦ L (Pi.single a 1))
      (mapMat_smul φ hq ((hE.comp (hK.pow s)).kronMap hF))) b
    rw [mapMat_single] at hstep
    dsimp only [term]
    rw [hstep, mapMat_kronMap φ (hE.comp (hK.pow s)) hF, mapMat_comp φ hE (hK.pow s),
      mapMat_pow φ hK s, mapMat_divPowE φ hv hvi hφv i n (r - s) hE,
      mapMat_powOpK φ hv hvi hφv n i hK,
      mapMat_g2FundDivPowE φ hv hvi hφv i s hF]
    simp only [LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul]
    congr 1
    have hqeq : (⟨(qUnit v i : F) ^ ((s : ℤ) * ((r - s : ℕ) : ℤ)), hq⟩ : R) =
        ⟨(v : F) ^ ((g2Deg i : ℤ) * ((s : ℤ) * ((r - s : ℕ) : ℤ))),
          hle (mem_laurentSubring_zpow v _)⟩ := by
      apply Subtype.ext; dsimp only; rw [qUnit_val, ← zpow_natCast, ← zpow_mul]
    rw [hqeq, map_zpow_of_map_v φ hv hvi hφv _, qUnit_val, ← zpow_natCast, ← zpow_mul]

lemma mapMat_divPowF {F' : Type*} [Field F'] {R : Subring F} (φ : R →+* F')
    {v : Fˣ} {v' : F'ˣ} (hv : (v : F) ∈ R) (hvi : (v : F)⁻¹ ∈ R)
    (hφv : φ ⟨(v : F), hv⟩ = (v' : F')) (i : Fin 2) :
    ∀ (n r : ℕ) (h : HasMatEntries R (divPowF v n i r)),
      mapMat φ (divPowF v n i r) h = divPowF v' n i r
  | 0, 0, h => (mapMat_congr φ h (hasMatEntries_id R) rfl).trans (mapMat_id φ)
  | 0, _ + 1, h => (mapMat_congr φ h (hasMatEntries_zero R) rfl).trans (mapMat_zero φ)
  | n + 1, r, h => by
    have hle : laurentSubring v ≤ R := laurentSubring_le_of_mem hv hvi
    let term (s : ℕ) : Module.End F (g2FundPowIdx n × Fin 7 → F) :=
      ((qUnit v i : F) ^ ((s : ℤ) * ((r - s : ℕ) : ℤ))) •
        kronMap (divPowF v n i (r - s)) (g2FundDivPowF v i s ∘ₗ (fundOpKInv v i ^ (r - s)))
    have hterm (s : ℕ) : HasMatEntries R (term s) := by
      have hq : (qUnit v i : F) ^ ((s : ℤ) * ((r - s : ℕ) : ℤ)) ∈ R := by
        rw [qUnit_val, ← zpow_natCast, ← zpow_mul]
        exact hle (mem_laurentSubring_zpow v _)
      exact (((divPowF_laurent v i n (r - s)).of_le hle).kronMap
        (((g2FundDivPowF_laurent v i s).of_le hle).comp
          (((fundOpKInv_laurent v i).of_le hle).pow (r - s)))).smul hq
    refine mapMat_eq_of_entries φ _ h _
      fun (a : g2FundPowIdx n × Fin 7) (b : g2FundPowIdx n × Fin 7) ↦ ?_
    have hsum : (⟨divPowF v (n + 1) i r (Pi.single a 1) b, h a b⟩ : R) =
        ∑ s ∈ Finset.range (r + 1), ⟨term s (Pi.single a 1) b, hterm s a b⟩ := by
      apply Subtype.ext
      change (∑ s ∈ Finset.range (r + 1), term s) (Pi.single a 1) b =
        R.subtype (∑ s ∈ Finset.range (r + 1), ⟨term s (Pi.single a 1) b, hterm s a b⟩)
      rw [LinearMap.sum_apply, Finset.sum_apply, map_sum]; rfl
    rw [hsum, map_sum]
    change (∑ s ∈ Finset.range (r + 1),
      ((qUnit v' i : F') ^ ((s : ℤ) * ((r - s : ℕ) : ℤ))) •
        kronMap (divPowF v' n i (r - s)) (g2FundDivPowF v' i s ∘ₗ (fundOpKInv v' i ^ (r - s))) :
      Module.End F' (g2FundPowIdx n × Fin 7 → F')) (Pi.single a 1) b = _
    rw [LinearMap.sum_apply, Finset.sum_apply]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hq : (qUnit v i : F) ^ ((s : ℤ) * ((r - s : ℕ) : ℤ)) ∈ R := by
      rw [qUnit_val, ← zpow_natCast, ← zpow_mul]
      exact hle (mem_laurentSubring_zpow v _)
    have hFn := (divPowF_laurent v i n (r - s)).of_le hle
    have hFf := (g2FundDivPowF_laurent v i s).of_le hle
    have hK := (fundOpKInv_laurent v i).of_le hle
    have hstep := congrFun (congrArg (fun L ↦ L (Pi.single a 1))
      (mapMat_smul φ hq (hFn.kronMap (hFf.comp (hK.pow (r - s)))))) b
    rw [mapMat_single] at hstep
    dsimp only [term]
    rw [hstep, mapMat_kronMap φ hFn (hFf.comp (hK.pow (r - s))),
      mapMat_comp φ hFf (hK.pow (r - s)), mapMat_pow φ hK (r - s),
      mapMat_divPowF φ hv hvi hφv i n (r - s) hFn,
      mapMat_g2FundDivPowF φ hv hvi hφv i s hFf,
      mapMat_fundOpKInv φ hv hvi hφv i hK]
    simp only [LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul]
    congr 1
    have hqeq : (⟨(qUnit v i : F) ^ ((s : ℤ) * ((r - s : ℕ) : ℤ)), hq⟩ : R) =
        ⟨(v : F) ^ ((g2Deg i : ℤ) * ((s : ℤ) * ((r - s : ℕ) : ℤ))),
          hle (mem_laurentSubring_zpow v _)⟩ := by
      apply Subtype.ext; dsimp only; rw [qUnit_val, ← zpow_natCast, ← zpow_mul]
    rw [hqeq, map_zpow_of_map_v φ hv hvi hφv _, qUnit_val, ← zpow_natCast, ← zpow_mul]

/-! ### 3. Quantum Binomial Theorem, Divided-Power Relations, and Tensor Splitting -/

/-- General noncommutative $q$-binomial formula: if $B A = q^2 A B$ in an $F$-algebra, then
$(A + B)^r = \sum_{s=0}^r q^{s(r-s)} [r; s]_q A^{r-s} B^s$. -/
theorem qBinomial_add_pow {R : Type*} [Ring R] [Algebra F R] [Algebra ℤ F]
    (q : Fˣ) (A B : R) (hBA : B * A = ((q : F) ^ (2 : ℤ)) • (A * B)) :
    ∀ r : ℕ, (A + B) ^ r =
      ∑ s ∈ Finset.range (r + 1),
        (((q : F) ^ ((s : ℤ) * ((r - s : ℕ) : ℤ)) *
          TauCeti.laurentEval (R := ℤ) q (TauCeti.laurentQuantumBinomial r s)) •
          (A ^ (r - s) * B ^ s)) := by
  have hBA_pow : ∀ k : ℕ, B * A ^ k = ((q : F) ^ (2 * (k : ℤ))) • (A ^ k * B) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ← mul_assoc, hBA, smul_mul_assoc, mul_assoc, ih, mul_smul_comm, smul_smul,
        ← zpow_add₀ q.ne_zero, ← mul_assoc]
      congr 2; push_cast; ring
  intro r
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ', ih, add_mul, Finset.mul_sum, Finset.mul_sum]
    have hA : ∑ s ∈ Finset.range (r + 1),
        A * (((q : F) ^ ((s : ℤ) * ((r - s : ℕ) : ℤ)) *
          TauCeti.laurentEval (R := ℤ) q (TauCeti.laurentQuantumBinomial r s)) •
          (A ^ (r - s) * B ^ s)) =
        ∑ s ∈ Finset.range (r + 1),
          ((q : F) ^ ((s : ℤ) * ((r - s : ℕ) : ℤ)) *
            TauCeti.laurentEval (R := ℤ) q (TauCeti.laurentQuantumBinomial r s)) •
            (A ^ (r + 1 - s) * B ^ s) := by
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hsr : s ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
      rw [mul_smul_comm, ← mul_assoc, ← pow_succ', show r - s + 1 = r + 1 - s by omega]
    have hB : ∑ s ∈ Finset.range (r + 1),
        B * (((q : F) ^ ((s : ℤ) * ((r - s : ℕ) : ℤ)) *
          TauCeti.laurentEval (R := ℤ) q (TauCeti.laurentQuantumBinomial r s)) •
          (A ^ (r - s) * B ^ s)) =
        ∑ s ∈ Finset.range (r + 1),
          ((q : F) ^ (((s : ℤ) + 2) * ((r - s : ℕ) : ℤ)) *
            TauCeti.laurentEval (R := ℤ) q (TauCeti.laurentQuantumBinomial r s)) •
            (A ^ (r - s) * B ^ (s + 1)) := by
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [mul_smul_comm, ← mul_assoc, hBA_pow, smul_mul_assoc, smul_smul,
        mul_assoc (A ^ (r - s)), ← pow_succ']
      congr 1
      rw [mul_right_comm, ← zpow_add₀ q.ne_zero]
      congr 2; ring
    rw [hA, hB]
    have hsplitA : ∑ s ∈ Finset.range (r + 1),
        ((q : F) ^ ((s : ℤ) * ((r - s : ℕ) : ℤ)) *
          TauCeti.laurentEval (R := ℤ) q (TauCeti.laurentQuantumBinomial r s)) •
          (A ^ (r + 1 - s) * B ^ s) =
        A ^ (r + 1) + ∑ s ∈ Finset.range r,
          ((q : F) ^ ((((s + 1 : ℕ) : ℤ)) * ((r - (s + 1) : ℕ) : ℤ)) *
            TauCeti.laurentEval (R := ℤ) q (TauCeti.laurentQuantumBinomial r (s + 1))) •
            (A ^ (r - s) * B ^ (s + 1)) := by
      rw [Finset.sum_range_succ']
      simp only [Nat.sub_zero, Nat.cast_zero, zero_mul, zpow_zero,
        TauCeti.laurentQuantumBinomial_zero_right, map_one, mul_one, one_smul, pow_zero,
        add_comm]
      congr 1
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Nat.add_sub_add_right]
    have hsplitB : ∑ s ∈ Finset.range (r + 1),
        ((q : F) ^ (((s : ℤ) + 2) * ((r - s : ℕ) : ℤ)) *
          TauCeti.laurentEval (R := ℤ) q (TauCeti.laurentQuantumBinomial r s)) •
          (A ^ (r - s) * B ^ (s + 1)) =
        (∑ s ∈ Finset.range r,
          ((q : F) ^ (((s : ℤ) + 2) * ((r - s : ℕ) : ℤ)) *
            TauCeti.laurentEval (R := ℤ) q (TauCeti.laurentQuantumBinomial r s)) •
            (A ^ (r - s) * B ^ (s + 1))) + B ^ (r + 1) := by
      rw [Finset.sum_range_succ]
      simp only [Nat.sub_self, Nat.cast_zero, mul_zero, zpow_zero,
        TauCeti.laurentQuantumBinomial_self, map_one, mul_one, one_smul, pow_zero, one_mul]
    have hsplitR : ∑ s ∈ Finset.range (r + 2),
        ((q : F) ^ ((s : ℤ) * ((r + 1 - s : ℕ) : ℤ)) *
          TauCeti.laurentEval (R := ℤ) q (TauCeti.laurentQuantumBinomial (r + 1) s)) •
          (A ^ (r + 1 - s) * B ^ s) =
        A ^ (r + 1) +
        (∑ s ∈ Finset.range r,
          ((q : F) ^ ((((s + 1 : ℕ) : ℤ)) * ((r - s : ℕ) : ℤ)) *
            TauCeti.laurentEval (R := ℤ) q (TauCeti.laurentQuantumBinomial (r + 1) (s + 1))) •
            (A ^ (r - s) * B ^ (s + 1))) + B ^ (r + 1) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ']
      simp only [Nat.sub_zero, Nat.sub_self, Nat.cast_zero, zero_mul, mul_zero, zpow_zero,
        TauCeti.laurentQuantumBinomial_zero_right, TauCeti.laurentQuantumBinomial_self,
        map_one, mul_one, one_smul, pow_zero, one_mul]
      rw [add_comm (∑ s ∈ Finset.range r, _)]
      congr 2
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Nat.add_sub_add_right]
    rw [hsplitA, hsplitB, hsplitR, add_assoc, ← add_assoc (∑ s ∈ Finset.range r, _),
      ← Finset.sum_add_distrib, ← add_assoc]
    congr 2
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hsr : s < r := Finset.mem_range.mp hs
    rw [← add_smul]
    congr 1
    rw [TauCeti.laurentQuantumBinomial_succ_succ, map_add, map_mul, map_mul,
      TauCeti.laurentEval_T, TauCeti.laurentEval_T, Units.val_zpow_eq_zpow_val,
      Units.val_zpow_eq_zpow_val, mul_add, ← mul_assoc, ← mul_assoc,
      ← zpow_add₀ q.ne_zero, ← zpow_add₀ q.ne_zero]
    have h1 : ((s + 1 : ℕ) : ℤ) * ((r - (s + 1) : ℕ) : ℤ) =
        ((s + 1 : ℕ) : ℤ) * ((r - s : ℕ) : ℤ) + -((s : ℤ) + 1) := by
      have hsub : ((r - (s + 1) : ℕ) : ℤ) = ((r - s : ℕ) : ℤ) - 1 := by omega
      rw [hsub]; push_cast; ring
    have h2 : ((s : ℤ) + 2) * ((r - s : ℕ) : ℤ) =
        ((s + 1 : ℕ) : ℤ) * ((r - s : ℕ) : ℤ) + ((r : ℤ) - (s : ℤ)) := by
      have hsub : ((r - s : ℕ) : ℤ) = (r : ℤ) - (s : ℤ) := by omega
      rw [hsub]; push_cast; ring
    rw [h1, h2, add_comm]

lemma laurentFactorial_smul_divPowE [Algebra ℤ F] (v : Fˣ) (i : Fin 2) :
    ∀ (n r : ℕ),
      TauCeti.laurentEval (R := ℤ) (qUnit v i) (TauCeti.laurentQuantumFactorial r) •
        divPowE v n i r = g2PowActE v n i ^ r
  | 0, 0 => by simp [TauCeti.laurentQuantumFactorial_zero, Module.End.one_eq_id]
  | 0, r + 1 => by
    change _ • (0 : Module.End F _) = (0 : Module.End F _) ^ (r + 1)
    rw [smul_zero, zero_pow (Nat.succ_ne_zero r)]
  | n + 1, r => by
    let A : Module.End F (g2FundPowIdx n × Fin 7 → F) := kronMap (g2PowActE v n i) LinearMap.id
    let B : Module.End F (g2FundPowIdx n × Fin 7 → F) := kronMap (powOpK v n i) (g2FundActE v i)
    have hact : (g2PowActE v (n + 1) i : Module.End F (g2FundPowIdx n × Fin 7 → F)) = A + B := by
      change kronMap (g2PowActE v n i) LinearMap.id +
        kronMap (diagEnd fun p ↦ (v : F) ^ g2WeightForm3 (g2PowWt p) (g2RootVec (g2UnitDeg i)))
          (g2FundActE v i) = A + B
      congr 2
      rw [powOpK]; congr 1
      funext p
      rw [g2RootVec_unitDeg, zpow_g2WeightForm3_simpleRoot]
    have hBA : B * A = ((qUnit v i : F) ^ (2 : ℤ)) • (A * B) := by
      rw [Module.End.mul_eq_comp, Module.End.mul_eq_comp]
      dsimp only [A, B]
      rw [kronMap_comp, kronMap_comp, LinearMap.comp_id, LinearMap.id_comp]
      refine linMap_ext_single fun ⟨b₁, b₂⟩ ⟨a₁, a₂⟩ ↦ ?_
      simp only [LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, kronMap_single,
        LinearMap.comp_apply]
      have hK (p : g2FundPowIdx n) : powOpK v n i (Pi.single p (1 : F)) =
          ((qUnit v i : F) ^ g2WtCoord i (g2PowWt p)) • Pi.single p 1 := by
        funext q; by_cases hq : q = p <;> simp [powOpK, diagEnd_apply, hq, Pi.single_eq_of_ne]
      rw [hK b₁, map_smul, Pi.smul_apply, smul_eq_mul]
      change (qUnit v i : F) ^ g2WtCoord i (g2PowWt a₁) * g2PowActE v n i (Pi.single b₁ 1) a₁ *
          g2FundActE v i (Pi.single b₂ 1) a₂ =
        (qUnit v i : F) ^ (2 : ℤ) * ((qUnit v i : F) ^ g2WtCoord i (g2PowWt b₁) *
          g2PowActE v n i (Pi.single b₁ 1) a₁ * g2FundActE v i (Pi.single b₂ 1) a₂)
      by_cases hE : g2PowActE v n i (Pi.single b₁ 1) a₁ = 0
      · simp [hE]
      · have hw := divPowE_wt v i n 1 a₁ b₁ (by simpa [divPowE_one] using hE)
        have hcoord : g2WtCoord i (g2PowWt a₁) = g2WtCoord i (g2PowWt b₁) + 2 := by
          rw [hw, g2WtCoord_add, Nat.cast_one, one_smul, g2WtCoord_simpleRoot]
        rw [hcoord, zpow_add₀ (qUnit v i).ne_zero]
        ring
    have hApow : ∀ k : ℕ, A ^ k = kronMap (g2PowActE v n i ^ k) LinearMap.id := by
      intro k; induction k with
      | zero => simp [Module.End.one_eq_id, kronMap_id]
      | succ k ih =>
        rw [pow_succ', pow_succ', Module.End.mul_eq_comp, ih]
        dsimp only [A]
        rw [kronMap_comp, LinearMap.id_comp, ← Module.End.mul_eq_comp]
    have hBpow : ∀ k : ℕ, B ^ k = kronMap (powOpK v n i ^ k) (g2FundActE v i ^ k) := by
      intro k; induction k with
      | zero => simp [Module.End.one_eq_id, kronMap_id]
      | succ k ih =>
        rw [pow_succ', pow_succ', pow_succ', Module.End.mul_eq_comp, ih]
        dsimp only [B]
        rw [kronMap_comp, ← Module.End.mul_eq_comp, ← Module.End.mul_eq_comp]
    have hmain : TauCeti.laurentEval (R := ℤ) (qUnit v i) (TauCeti.laurentQuantumFactorial r) •
        (∑ s ∈ Finset.range (r + 1),
          ((qUnit v i : F) ^ ((s : ℤ) * ((r - s : ℕ) : ℤ))) •
            kronMap (divPowE v n i (r - s) ∘ₗ (powOpK v n i ^ s)) (g2FundDivPowE v i s) :
          Module.End F (g2FundPowIdx n × Fin 7 → F)) = (A + B) ^ r := by
      rw [qBinomial_add_pow (qUnit v i) A B hBA r, Finset.smul_sum]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hsr : s ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
      rw [hApow, hBpow, Module.End.mul_eq_comp, kronMap_comp, LinearMap.id_comp,
        ← laurentFactorial_smul_divPowE v i n (r - s),
        ← laurentFactorial_smul_g2FundDivPowE v i s,
        LinearMap.smul_comp, kronMap_smul_left, kronMap_smul_right, smul_smul, smul_smul, smul_smul]
      congr 1
      have hfac := congrArg (TauCeti.laurentEval (R := ℤ) (qUnit v i))
        (TauCeti.laurentQuantumBinomial_mul_laurentQuantumFactorial_mul_laurentQuantumFactorial hsr)
      simp only [map_mul] at hfac
      linear_combination (qUnit v i : F) ^ ((s : ℤ) * ((r - s : ℕ) : ℤ)) * hfac.symm
    exact hmain.trans (congrArg (· ^ r) hact.symm)

lemma laurentFactorial_smul_divPowF [Algebra ℤ F] (v : Fˣ) (i : Fin 2) :
    ∀ (n r : ℕ),
      TauCeti.laurentEval (R := ℤ) (qUnit v i) (TauCeti.laurentQuantumFactorial r) •
        divPowF v n i r = g2PowActF v n i ^ r
  | 0, 0 => by simp [TauCeti.laurentQuantumFactorial_zero, Module.End.one_eq_id]
  | 0, r + 1 => by
    change _ • (0 : Module.End F _) = (0 : Module.End F _) ^ (r + 1)
    rw [smul_zero, zero_pow (Nat.succ_ne_zero r)]
  | n + 1, r => by
    let C : Module.End F (g2FundPowIdx n × Fin 7 → F) := kronMap (g2PowActF v n i) (fundOpKInv v i)
    let D : Module.End F (g2FundPowIdx n × Fin 7 → F) := kronMap LinearMap.id (g2FundActF v i)
    have hact : (g2PowActF v (n + 1) i : Module.End F (g2FundPowIdx n × Fin 7 → F)) = D + C := by
      change kronMap (g2PowActF v n i)
        (diagEnd fun a ↦ (v : F) ^ (-g2WeightForm3 (g2FundWt a) (g2RootVec (g2UnitDeg i)))) +
        kronMap LinearMap.id (g2FundActF v i) = D + C
      rw [add_comm D C]
      congr 3
      funext a
      rw [g2RootVec_unitDeg, g2WeightForm3_simpleRoot_eq, ← mul_neg, zpow_mul, zpow_natCast,
        qUnit_val]
    have hCD : C * D = ((qUnit v i : F) ^ (2 : ℤ)) • (D * C) := by
      rw [Module.End.mul_eq_comp, Module.End.mul_eq_comp]
      dsimp only [C, D]
      rw [kronMap_comp, kronMap_comp, LinearMap.comp_id, LinearMap.id_comp]
      refine linMap_ext_single fun ⟨b₁, b₂⟩ ⟨a₁, a₂⟩ ↦ ?_
      simp only [LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, kronMap_single,
        LinearMap.comp_apply]
      have hK (a : Fin 7) : fundOpKInv v i (Pi.single a (1 : F)) =
          ((qUnit v i : F) ^ (-g2WtCoord i (g2FundWt a))) • Pi.single a 1 := by
        funext q; by_cases hq : q = a <;> simp [fundOpKInv, diagEnd_apply, hq, Pi.single_eq_of_ne]
      rw [hK b₂, map_smul, Pi.smul_apply, smul_eq_mul]
      change g2PowActF v n i (Pi.single b₁ 1) a₁ *
          ((qUnit v i : F) ^ (-g2WtCoord i (g2FundWt a₂)) * g2FundActF v i (Pi.single b₂ 1) a₂) =
        (qUnit v i : F) ^ (2 : ℤ) * (g2PowActF v n i (Pi.single b₁ 1) a₁ *
          ((qUnit v i : F) ^ (-g2WtCoord i (g2FundWt b₂)) * g2FundActF v i (Pi.single b₂ 1) a₂))
      by_cases hF : g2FundActF v i (Pi.single b₂ 1) a₂ = 0
      · simp [hF]
      · have hw := g2FundActF_wt v i a₂ b₂ hF
        have hcoord : -g2WtCoord i (g2FundWt a₂) = -g2WtCoord i (g2FundWt b₂) + 2 := by
          rw [hw, g2WtCoord_sub, g2WtCoord_simpleRoot]; omega
        rw [hcoord, zpow_add₀ (qUnit v i).ne_zero]
        ring
    have hDpow : ∀ k : ℕ, D ^ k = kronMap LinearMap.id (g2FundActF v i ^ k) := by
      intro k; induction k with
      | zero => simp [Module.End.one_eq_id, kronMap_id]
      | succ k ih =>
        rw [pow_succ', pow_succ', Module.End.mul_eq_comp, ih]
        dsimp only [D]
        rw [kronMap_comp, LinearMap.id_comp, ← Module.End.mul_eq_comp]
    have hCpow : ∀ k : ℕ, C ^ k = kronMap (g2PowActF v n i ^ k) (fundOpKInv v i ^ k) := by
      intro k; induction k with
      | zero => simp [Module.End.one_eq_id, kronMap_id]
      | succ k ih =>
        rw [pow_succ', pow_succ', pow_succ', Module.End.mul_eq_comp, ih]
        dsimp only [C]
        rw [kronMap_comp, ← Module.End.mul_eq_comp, ← Module.End.mul_eq_comp]
    have hmain : TauCeti.laurentEval (R := ℤ) (qUnit v i) (TauCeti.laurentQuantumFactorial r) •
        (∑ s ∈ Finset.range (r + 1),
          ((qUnit v i : F) ^ ((s : ℤ) * ((r - s : ℕ) : ℤ))) •
            kronMap (divPowF v n i (r - s)) (g2FundDivPowF v i s ∘ₗ (fundOpKInv v i ^ (r - s))) :
          Module.End F (g2FundPowIdx n × Fin 7 → F)) = (D + C) ^ r := by
      rw [qBinomial_add_pow (qUnit v i) D C hCD r, Finset.smul_sum, ← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hsr : s ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
      have hsub : r - (r - s) = s := Nat.sub_sub_self hsr
      simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero]
      rw [hsub, hDpow, hCpow, Module.End.mul_eq_comp, kronMap_comp, LinearMap.id_comp,
        ← laurentFactorial_smul_divPowF v i n s,
        ← laurentFactorial_smul_g2FundDivPowF v i (r - s),
        LinearMap.smul_comp, kronMap_smul_left, kronMap_smul_right, smul_smul, smul_smul, smul_smul]
      congr 1
      have hfac := congrArg (TauCeti.laurentEval (R := ℤ) (qUnit v i))
        (TauCeti.laurentQuantumBinomial_mul_laurentQuantumFactorial_mul_laurentQuantumFactorial hsr)
      simp only [map_mul] at hfac
      rw [mul_comm ((r - s : ℕ) : ℤ) (s : ℤ)]
      linear_combination (qUnit v i : F) ^ ((s : ℤ) * ((r - s : ℕ) : ℤ)) * hfac.symm
    exact hmain.trans (congrArg (· ^ r) hact.symm)

lemma divPowE_comp_divPowE [Algebra ℤ F] (v : Fˣ) (n : ℕ) (i : Fin 2) (r s : ℕ) :
    divPowE v n i r ∘ₗ divPowE v n i s =
      TauCeti.laurentEval (R := ℤ) (qUnit v i) (TauCeti.laurentQuantumBinomial (r + s) r) •
        divPowE v n i (r + s) := by
  have hRat : divPowE g2RatParam n i r ∘ₗ divPowE g2RatParam n i s =
      TauCeti.laurentEval (R := ℤ) (qUnit g2RatParam i)
        (TauCeti.laurentQuantumBinomial (r + s) r) • divPowE g2RatParam n i (r + s) := by
    have hfr := laurentEval_qUnit_factorial_ne_zero i r
    have hfs := laurentEval_qUnit_factorial_ne_zero i s
    refine smul_right_injective _ (mul_ne_zero hfr hfs) ?_
    dsimp only
    rw [mul_smul, ← LinearMap.comp_smul, ← LinearMap.smul_comp,
      laurentFactorial_smul_divPowE g2RatParam i n r,
      laurentFactorial_smul_divPowE g2RatParam i n s, ← Module.End.mul_eq_comp, ← pow_add,
      ← laurentFactorial_smul_divPowE g2RatParam i n (r + s), smul_smul]
    congr 1
    have hfac := congrArg (TauCeti.laurentEval (R := ℤ) (qUnit g2RatParam i))
      (TauCeti.laurentQuantumBinomial_mul_laurentQuantumFactorial_mul_laurentQuantumFactorial
        (Nat.le_add_right r s))
    rw [Nat.add_sub_cancel_left, map_mul, map_mul] at hfac
    linear_combination hfac.symm
  have hrL := divPowE_laurent g2RatParam i n r
  have hsL := divPowE_laurent g2RatParam i n s
  have hrsL := divPowE_laurent g2RatParam i n (r + s)
  have hc : TauCeti.laurentEval (R := ℤ) (qUnit g2RatParam i)
      (TauCeti.laurentQuantumBinomial (r + s) r) ∈ laurentSubring g2RatParam :=
    mem_laurentSubring_laurentEval_qUnit g2RatParam i _
  have hmap := mapMat_congr (laurentSpec v) (hrL.comp hsL) (hrsL.smul hc) hRat
  rw [mapMat_comp (laurentSpec v) hrL hsL, mapMat_smul (laurentSpec v) hc hrsL,
    mapMat_divPowE (laurentSpec v) (mem_laurentSubring_v _) (mem_laurentSubring_v_inv _)
      (laurentSpec_v v) i n r hrL,
    mapMat_divPowE (laurentSpec v) (mem_laurentSubring_v _) (mem_laurentSubring_v_inv _)
      (laurentSpec_v v) i n s hsL,
    mapMat_divPowE (laurentSpec v) (mem_laurentSubring_v _) (mem_laurentSubring_v_inv _)
      (laurentSpec_v v) i n (r + s) hrsL,
    map_laurentEval_qUnit (laurentSpec v) (mem_laurentSubring_v _) (mem_laurentSubring_v_inv _)
      (laurentSpec_v v) i _ hc] at hmap
  exact hmap

lemma divPowF_comp_divPowF [Algebra ℤ F] (v : Fˣ) (n : ℕ) (i : Fin 2) (r s : ℕ) :
    divPowF v n i r ∘ₗ divPowF v n i s =
      TauCeti.laurentEval (R := ℤ) (qUnit v i) (TauCeti.laurentQuantumBinomial (r + s) r) •
        divPowF v n i (r + s) := by
  have hRat : divPowF g2RatParam n i r ∘ₗ divPowF g2RatParam n i s =
      TauCeti.laurentEval (R := ℤ) (qUnit g2RatParam i)
        (TauCeti.laurentQuantumBinomial (r + s) r) • divPowF g2RatParam n i (r + s) := by
    have hfr := laurentEval_qUnit_factorial_ne_zero i r
    have hfs := laurentEval_qUnit_factorial_ne_zero i s
    refine smul_right_injective _ (mul_ne_zero hfr hfs) ?_
    dsimp only
    rw [mul_smul, ← LinearMap.comp_smul, ← LinearMap.smul_comp,
      laurentFactorial_smul_divPowF g2RatParam i n r,
      laurentFactorial_smul_divPowF g2RatParam i n s, ← Module.End.mul_eq_comp, ← pow_add,
      ← laurentFactorial_smul_divPowF g2RatParam i n (r + s), smul_smul]
    congr 1
    have hfac := congrArg (TauCeti.laurentEval (R := ℤ) (qUnit g2RatParam i))
      (TauCeti.laurentQuantumBinomial_mul_laurentQuantumFactorial_mul_laurentQuantumFactorial
        (Nat.le_add_right r s))
    rw [Nat.add_sub_cancel_left, map_mul, map_mul] at hfac
    linear_combination hfac.symm
  have hrL := divPowF_laurent g2RatParam i n r
  have hsL := divPowF_laurent g2RatParam i n s
  have hrsL := divPowF_laurent g2RatParam i n (r + s)
  have hc : TauCeti.laurentEval (R := ℤ) (qUnit g2RatParam i)
      (TauCeti.laurentQuantumBinomial (r + s) r) ∈ laurentSubring g2RatParam :=
    mem_laurentSubring_laurentEval_qUnit g2RatParam i _
  have hmap := mapMat_congr (laurentSpec v) (hrL.comp hsL) (hrsL.smul hc) hRat
  rw [mapMat_comp (laurentSpec v) hrL hsL, mapMat_smul (laurentSpec v) hc hrsL,
    mapMat_divPowF (laurentSpec v) (mem_laurentSubring_v _) (mem_laurentSubring_v_inv _)
      (laurentSpec_v v) i n r hrL,
    mapMat_divPowF (laurentSpec v) (mem_laurentSubring_v _) (mem_laurentSubring_v_inv _)
      (laurentSpec_v v) i n s hsL,
    mapMat_divPowF (laurentSpec v) (mem_laurentSubring_v _) (mem_laurentSubring_v_inv _)
      (laurentSpec_v v) i n (r + s) hrsL,
    map_laurentEval_qUnit (laurentSpec v) (mem_laurentSubring_v _) (mem_laurentSubring_v_inv _)
      (laurentSpec_v v) i _ hc] at hmap
  exact hmap

end LusztigDivPow

end G2Quantum

end CategoryTheory
