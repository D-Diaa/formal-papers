module

public import PaperLib.NumberTheory.ModularForms.WeightedPopaZagier
public import TauCeti.NumberTheory.ModularForms.LevelOne.PeriodPolynomial.ParityDimension
public import TauCeti.NumberTheory.ModularForms.LevelOne.TraceFormula.ExplicitElement.Trace

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NoncommRing
import TauCeti.LinearAlgebra.End.OrderTwoThree
import TauCeti.LinearAlgebra.Trace.Exchange
import TauCeti.LinearAlgebra.Trace.Idempotent
import TauCeti.LinearAlgebra.Trace.Pi
import TauCeti.LinearAlgebra.Trace.Submodule
import TauCeti.NumberTheory.Modular.Relations
import TauCeti.RingTheory.MvPolynomial.Finrank
import TauCeti.RingTheory.Polynomial.Dickson

/-!
# Level Period Polynomials and Pașol–Popa Trace Formulas at Levels 4 and 8

This module develops the induced period-polynomial spaces `ModularForm.LevelPeriodPolynomials N R w`
on `ProjLineZMod N → homogeneousSubmodule (Fin 2) R w` following Pașol and Popa, proves
codisjointness of `ker (1 + S)` and `ker (1 + U + U²)` at arbitrary level `N ≥ 1`, computes the
total, even, and odd period-polynomial dimensions at levels `4` and `8`, and evaluates the trace of
Popa–Zagier's explicit Hecke element `popaZagierElement K p` on `LevelPeriodPolynomials N K w` for
every odd prime `p` and `N ∈ {4, 8}`.
-/

public noncomputable section

open Finset Matrix Matrix.SpecialLinearGroup MonoidAlgebra MulOpposite MvPolynomial ModularGroup
  Module Polynomial TauCeti
open scoped MatrixGroups RightActions

namespace ModularForm

/-! ### Section 1: Induced Binary Forms and Level Period Polynomials -/

/-- The induced binary-form module `ProjLineZMod N → V_w` at level `N`. -/
abbrev InducedBinaryForms (N : ℕ) (R : Type*) [CommRing R] (w : ℕ) : Type _ :=
  ProjLineZMod N → homogeneousSubmodule (Fin 2) R w

/-- Right action of an integer `2 × 2` matrix `M` with `det M ∈ (ZMod N)ˣ` on
`InducedBinaryForms N R w`, sending `F` to `L ↦ (F (L · adj M)) ∣ M`. -/
@[expose]
def levelMatrixRep (N : ℕ) (R : Type*) [CommRing R] (w : ℕ)
    (M : Matrix (Fin 2) (Fin 2) ℤ) (hM : IsUnit ((M.det : ℤ) : ZMod N)) :
    Module.End R (InducedBinaryForms N R w) where
  toFun F L :=
    binaryFormRep R w (op M)
      (F (L.mulGL (intMatToGL M.adjugate (by rwa [det_adjugate_fin_two_int]))))
  map_add' F G := funext fun L ↦ by simp
  map_smul' c F := funext fun L ↦ by simp

@[simp]
theorem levelMatrixRep_apply {N : ℕ} {R : Type*} [CommRing R] {w : ℕ}
    (M : Matrix (Fin 2) (Fin 2) ℤ) (hM : IsUnit ((M.det : ℤ) : ZMod N))
    (F : InducedBinaryForms N R w) (L : ProjLineZMod N) :
    levelMatrixRep N R w M hM F L =
      binaryFormRep R w (op M)
        (F (L.mulGL (intMatToGL M.adjugate (by rwa [det_adjugate_fin_two_int])))) :=
  rfl

theorem levelMatrixRep_congr {N : ℕ} {R : Type*} [CommRing R] {w : ℕ}
    {M₁ M₂ : Matrix (Fin 2) (Fin 2) ℤ} (h : M₁ = M₂)
    (h₁ : IsUnit ((M₁.det : ℤ) : ZMod N)) (h₂ : IsUnit ((M₂.det : ℤ) : ZMod N)) :
    levelMatrixRep N R w M₁ h₁ = levelMatrixRep N R w M₂ h₂ := by
  subst h; rfl

@[simp]
theorem levelMatrixRep_one (N : ℕ) (R : Type*) [CommRing R] (w : ℕ) :
    levelMatrixRep N R w 1 (by simp) = 1 := by
  refine LinearMap.ext fun F ↦ funext fun L ↦ ?_
  have h1 : IsUnit (((1 : Matrix (Fin 2) (Fin 2) ℤ).adjugate.det : ℤ) : ZMod N) := by
    rw [det_adjugate_fin_two_int]; simp
  have hadj : intMatToGL (1 : Matrix (Fin 2) (Fin 2) ℤ).adjugate h1 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [levelMatrixRep_apply, hadj, ProjLineZMod.mulGL_one]
  simp

/-- `levelMatrixRep` is a right action: `M₁ * M₂` acts as
`levelMatrixRep M₂ * levelMatrixRep M₁`. -/
theorem levelMatrixRep_mul {N : ℕ} {R : Type*} [CommRing R] {w : ℕ}
    (M₁ M₂ : Matrix (Fin 2) (Fin 2) ℤ)
    (h₁ : IsUnit ((M₁.det : ℤ) : ZMod N)) (h₂ : IsUnit ((M₂.det : ℤ) : ZMod N)) :
    levelMatrixRep N R w (M₁ * M₂)
        (by rw [Matrix.det_mul, Int.cast_mul]; exact h₁.mul h₂) =
      levelMatrixRep N R w M₂ h₂ * levelMatrixRep N R w M₁ h₁ := by
  refine LinearMap.ext fun F ↦ funext fun L ↦ ?_
  rw [mul_apply_eq_comp, levelMatrixRep_apply, levelMatrixRep_apply, levelMatrixRep_apply,
    ← binaryFormRep_op_mul_apply]
  congr 2
  rw [← ProjLineZMod.mulGL_mul]
  congr 1
  rw [← intMatToGL_mul]
  ext i j; simp [Matrix.adjugate_mul_distrib]

theorem levelMatrixRep_neg_of_even {N : ℕ} {R : Type*} [CommRing R] {w : ℕ}
    (hw : Even w) (M : Matrix (Fin 2) (Fin 2) ℤ) (hM : IsUnit ((M.det : ℤ) : ZMod N)) :
    levelMatrixRep N R w (-M)
        (by rwa [Matrix.det_neg, Fintype.card_fin, even_two.neg_one_pow, one_mul]) =
      levelMatrixRep N R w M hM := by
  refine LinearMap.ext fun F ↦ funext fun L ↦ ?_
  rw [levelMatrixRep_apply, levelMatrixRep_apply, binaryFormRep_op_neg_of_even hw]
  congr 2
  have hadj : (-M).adjugate = -M.adjugate := by
    rw [Matrix.adjugate_fin_two, Matrix.adjugate_fin_two]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hgl : intMatToGL (-M).adjugate
      (by rwa [det_adjugate_fin_two_int, Matrix.det_neg, Fintype.card_fin,
        even_two.neg_one_pow, one_mul]) =
      -intMatToGL M.adjugate (by rwa [det_adjugate_fin_two_int]) := by
    ext i j; simp [hadj]
  rw [hgl, ProjLineZMod.mulGL_neg]

/-- Right action of `SL(2, ℤ)` on `InducedBinaryForms N R w`. -/
@[expose, nolint unusedArguments]
def levelSLRep (N : ℕ) [NeZero N] (R : Type*) [CommRing R] (w : ℕ) (g : SL(2, ℤ)) :
    Module.End R (InducedBinaryForms N R w) :=
  levelMatrixRep N R w (g : Matrix (Fin 2) (Fin 2) ℤ)
    (by rw [Matrix.SpecialLinearGroup.det_coe]; simp)

theorem levelSLRep_mul {N : ℕ} [NeZero N] {R : Type*} [CommRing R] {w : ℕ} (g₁ g₂ : SL(2, ℤ)) :
    levelSLRep N R w (g₁ * g₂) = levelSLRep N R w g₂ * levelSLRep N R w g₁ :=
  levelMatrixRep_mul (g₁ : Matrix (Fin 2) (Fin 2) ℤ) (g₂ : Matrix (Fin 2) (Fin 2) ℤ) _ _

@[simp]
theorem levelSLRep_one (N : ℕ) [NeZero N] (R : Type*) [CommRing R] (w : ℕ) :
    levelSLRep N R w 1 = 1 :=
  levelMatrixRep_one N R w

theorem levelSLRep_neg_one_of_even {N : ℕ} [NeZero N] {R : Type*} [CommRing R] {w : ℕ}
    (hw : Even w) :
    levelSLRep N R w (-1) = 1 := by
  unfold levelSLRep
  have hc : ((-1 : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = -1 := by simp
  exact (levelMatrixRep_congr hc _ _).trans
    ((levelMatrixRep_neg_of_even hw 1 (by simp)).trans (levelMatrixRep_one N R w))

/-- Trace of `levelMatrixRep N K w M hM` on `InducedBinaryForms N K w`. -/
theorem trace_levelMatrixRep_eq_projLineQuadZeros_mul_dickson {N : ℕ} [NeZero N]
    {K : Type*} [Field K] (w : ℕ) (M : Matrix (Fin 2) (Fin 2) ℤ)
    (hM : IsUnit ((M.det : ℤ) : ZMod N)) :
    LinearMap.trace K (InducedBinaryForms N K w) (levelMatrixRep N K w M hM) =
      (projLineQuadZeros N (BinaryQuadraticForm.ofMatrix M) : K) *
        (dickson 2 (M.det : K) w).eval (M.trace : K) := by
  rw [LinearMap.trace_pi]
  set gAdj := intMatToGL M.adjugate (by rwa [det_adjugate_fin_two_int])
  have hterm : ∀ L : ProjLineZMod N,
      LinearMap.trace K (homogeneousSubmodule (Fin 2) K w)
        (LinearMap.proj L ∘ₗ levelMatrixRep N K w M hM ∘ₗ
          LinearMap.single K (fun _ : ProjLineZMod N ↦ homogeneousSubmodule (Fin 2) K w) L) =
      if L.mulGL gAdj = L then (dickson 2 (M.det : K) w).eval (M.trace : K) else 0 := by
    intro L
    split_ifs with hfix
    · have heq : LinearMap.proj L ∘ₗ levelMatrixRep N K w M hM ∘ₗ
          LinearMap.single K _ L = binaryFormRep K w (op M) := by
        ext P : 1
        simp [levelMatrixRep_apply, gAdj, hfix]
      rw [heq, trace_binaryFormRep_eq_dickson_eval]
    · have heq : LinearMap.proj L ∘ₗ levelMatrixRep N K w M hM ∘ₗ
          LinearMap.single K _ L = 0 := by
        ext P : 1
        simp [levelMatrixRep_apply, gAdj, Pi.single_eq_of_ne hfix]
      rw [heq, map_zero]
  rw [Finset.sum_congr rfl fun L _ ↦ hterm L, ← Finset.sum_filter, Finset.sum_const,
    nsmul_eq_mul, card_fixed_mulGL_adjugate_eq_projLineQuadZeros M hM]

/-- The space of level-`N` period polynomials `W_{N, w} = ker(1 + S) ∩ ker(1 + U + U²)` inside
`InducedBinaryForms N R w`. -/
@[expose]
def LevelPeriodPolynomials (N : ℕ) [NeZero N] (R : Type*) [CommRing R] (w : ℕ) :
    Submodule R (InducedBinaryForms N R w) :=
  LinearMap.ker (1 + levelSLRep N R w S) ⊓
    LinearMap.ker (1 + levelSLRep N R w (T * S) + levelSLRep N R w (T * S) ^ 2)

theorem LevelPeriodPolynomials_def {N : ℕ} [NeZero N] {R : Type*} [CommRing R] {w : ℕ} :
    LevelPeriodPolynomials N R w =
      LinearMap.ker (1 + levelSLRep N R w S) ⊓
        LinearMap.ker (1 + levelSLRep N R w (T * S) + levelSLRep N R w (T * S) ^ 2) :=
  rfl

@[simp]
theorem mem_LevelPeriodPolynomials_iff {N : ℕ} [NeZero N] {R : Type*} [CommRing R] {w : ℕ}
    {F : InducedBinaryForms N R w} :
    F ∈ LevelPeriodPolynomials N R w ↔
      F + levelSLRep N R w S F = 0 ∧
        F + levelSLRep N R w (T * S) F +
          levelSLRep N R w (T * S) (levelSLRep N R w (T * S) F) = 0 := by
  simp [LevelPeriodPolynomials, pow_two]

theorem levelSLRep_S_sq_of_even {N : ℕ} [NeZero N] {R : Type*} [CommRing R] {w : ℕ}
    (hw : Even w) :
    levelSLRep N R w S ^ 2 = 1 := by
  have hSS : (S : SL(2, ℤ)) * S = -1 := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [pow_two, ← levelSLRep_mul, hSS, levelSLRep_neg_one_of_even hw]

theorem levelSLRep_U_pow_three_of_even {N : ℕ} [NeZero N] {R : Type*} [CommRing R] {w : ℕ}
    (hw : Even w) :
    levelSLRep N R w (T * S) ^ 3 = 1 := by
  rw [pow_succ, pow_two, ← levelSLRep_mul, ← levelSLRep_mul, ← pow_three,
    TauCeti.ModularGroup.T_mul_S_pow_three, levelSLRep_neg_one_of_even hw]

/-! #### Codisjointness of `ker(1 + S)` and `ker(1 + U + U²)` at Arbitrary Level `N ≥ 1` -/

section Codisjoint

variable {N : ℕ} [NeZero N] {K : Type*} [Field K] [CharZero K] {w : ℕ}

omit [CharZero K] in
private lemma linearSubst_T_monomial_step (i k : ℕ) :
    linearSubst ((T : Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → K))
        (X 0 ^ (i + 1) * X 1 ^ k) =
      X 0 ^ (i + 1) * X 1 ^ k + (i + 1) • (X 0 ^ i * X 1 ^ (k + 1)) +
        ∑ m ∈ Finset.range i, (i + 1).choose m • (X 0 ^ m * X 1 ^ (i + 1 - m + k)) := by
  have hT : linearSubst ((T : Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → K))
      (X 0 ^ (i + 1) * X 1 ^ k) = (X 0 + X 1) ^ (i + 1) * X 1 ^ k := by
    simp [Fin.sum_univ_two, coe_T]
  have hsum : ∑ m ∈ Finset.range i, X 0 ^ m * X 1 ^ (i + 1 - m) *
      ((i + 1).choose m : MvPolynomial (Fin 2) K) * X 1 ^ k =
      ∑ m ∈ Finset.range i, (i + 1).choose m • (X 0 ^ m * X 1 ^ (i + 1 - m + k)) :=
    Finset.sum_congr rfl fun m _ ↦ by rw [nsmul_eq_mul, pow_add]; ring
  rw [hT, add_pow, Finset.sum_range_succ, Finset.sum_range_succ, add_mul, add_mul, Finset.sum_mul,
    hsum, Nat.choose_succ_self_right, Nat.choose_self, add_tsub_cancel_left, tsub_self,
    Nat.cast_succ]
  ring

private lemma monomial_mem_of_lt_of_T
    {W₀ : Submodule K (homogeneousSubmodule (Fin 2) K w)}
    (hT : ∀ P, P - binaryFormRep K w (op (T : Matrix (Fin 2) (Fin 2) ℤ)) P ∈ W₀) {a b : ℕ}
    (hab : a + b = w) (ha : a < w) :
    X 0 ^ a * X 1 ^ b ∈ W₀.map (homogeneousSubmodule (Fin 2) K w).subtype := by
  induction a using Nat.strong_induction_on generalizing b with
  | _ i ih =>
    obtain ⟨k, rfl⟩ : ∃ k, w = i + 1 + k := ⟨w - (i + 1), by omega⟩
    obtain rfl : b = k + 1 := by omega
    have h1 := Submodule.mem_map_of_mem (f := (homogeneousSubmodule (Fin 2) K _).subtype)
      (hT ⟨_, (isHomogeneous_X_pow 0 (i + 1)).mul (isHomogeneous_X_pow 1 k)⟩)
    rw [Submodule.subtype_apply, Submodule.coe_sub, coe_binaryFormRep_apply,
      linearSubst_T_monomial_step] at h1
    have h2 : ∑ m ∈ Finset.range i, (i + 1).choose m • (X 0 ^ m * X 1 ^ (i + 1 - m + k)) ∈
        W₀.map (homogeneousSubmodule (Fin 2) K _).subtype :=
      Submodule.sum_mem _ fun m hm ↦ by
        have hm := Finset.mem_range.1 hm
        exact Submodule.smul_of_tower_mem _ _ (ih m hm (by omega) (by omega))
    have h3 : ((i + 1 : ℕ) : K) • (X 0 ^ i * X 1 ^ (k + 1)) ∈
        W₀.map (homogeneousSubmodule (Fin 2) K _).subtype := by
      rw [Nat.cast_smul_eq_nsmul]
      convert sub_mem (neg_mem h1) h2 using 1
      abel
    exact (Submodule.smul_mem_iff _ (Nat.cast_ne_zero.2 i.succ_ne_zero)).1 h3

theorem sl2BottomRowProj_mul_inv {N : ℕ} (g h : SL(2, ℤ)) :
    (sl2BottomRowProj (N := N) g).mulGL
      (intMatToGL (h : Matrix (Fin 2) (Fin 2) ℤ).adjugate
        (by rw [det_adjugate_fin_two_int, Matrix.SpecialLinearGroup.det_coe]; simp)) =
      sl2BottomRowProj (g * h⁻¹) := by
  rw [sl2BottomRowProj_def, sl2BottomRowProj_def, ProjLineZMod.mulGL_mk]
  congr 1
  apply Subtype.ext; apply Prod.ext
  · rw [AdmissiblePair.mulGL_fst]
    dsimp only
    rw [Matrix.SpecialLinearGroup.coe_mul, SL2_inv_expl, Matrix.mul_apply, Fin.sum_univ_two]
    simp [Matrix.adjugate_fin_two]
  · rw [AdmissiblePair.mulGL_snd]
    dsimp only
    rw [Matrix.SpecialLinearGroup.coe_mul, SL2_inv_expl, Matrix.mul_apply, Fin.sum_univ_two]
    simp [Matrix.adjugate_fin_two]

/-- **Codisjointness at level `N`**: for positive even `w` over a field of characteristic zero,
`ker(1 + S)` and `ker(1 + U + U²)` span `InducedBinaryForms N K w`. -/
theorem codisjoint_level_ker_S_ker_U (hw : Even w) (hw₀ : w ≠ 0) :
    Codisjoint (LinearMap.ker (1 + levelSLRep N K w S))
      (LinearMap.ker (1 + levelSLRep N K w (T * S) + levelSLRep N K w (T * S) ^ 2)) := by
  rw [codisjoint_iff]
  set W := LinearMap.ker (1 + levelSLRep N K w S) ⊔
    LinearMap.ker (1 + levelSLRep N K w (T * S) + levelSLRep N K w (T * S) ^ 2)
  have hS : ∀ F, F - levelSLRep N K w S F ∈ W := fun F ↦
    Submodule.mem_sup_left <| by
      simpa only [LinearMap.sub_apply, one_apply_eq_self] using
        End.range_one_sub_le_ker_one_add (levelSLRep_S_sq_of_even hw)
          (LinearMap.mem_range_self _ F)
  have hU : ∀ F, F - levelSLRep N K w (T * S) F ∈ W := fun F ↦
    Submodule.mem_sup_right <| by
      simpa only [LinearMap.sub_apply, one_apply_eq_self] using
        End.range_one_sub_le_ker_one_add_add_sq (levelSLRep_U_pow_three_of_even hw)
          (LinearMap.mem_range_self _ F)
  have hUS : (T * S : SL(2, ℤ)) * S = -T := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hT_eq : levelSLRep N K w T = levelSLRep N K w S * levelSLRep N K w (T * S) := by
    calc levelSLRep N K w T = levelSLRep N K w (-1 * -T) := by simp
      _ = levelSLRep N K w (-T) * levelSLRep N K w (-1) := levelSLRep_mul _ _
      _ = levelSLRep N K w ((T * S) * S) := by rw [levelSLRep_neg_one_of_even hw, mul_one, hUS]
      _ = levelSLRep N K w S * levelSLRep N K w (T * S) := levelSLRep_mul _ _
  have hT : ∀ F, F - levelSLRep N K w T F ∈ W := fun F ↦ by
    have hsplit : F - levelSLRep N K w T F =
        (levelSLRep N K w (T * S) F - levelSLRep N K w S (levelSLRep N K w (T * S) F)) +
          (F - levelSLRep N K w (T * S) F) := by
      rw [hT_eq, mul_apply_eq_comp]; abel
    rw [hsplit]
    exact W.add_mem (hS _) (hU _)
  let H : Subgroup SL(2, ℤ) :=
    { carrier := {g : SL(2, ℤ) | ∀ F, F - levelSLRep N K w g F ∈ W}
      one_mem' F := by simp
      mul_mem' {g₁ g₂} hg₁ hg₂ F := by
        have hsplit : F - levelSLRep N K w (g₁ * g₂) F =
            (F - levelSLRep N K w g₁ F) +
              (levelSLRep N K w g₁ F - levelSLRep N K w g₂ (levelSLRep N K w g₁ F)) := by
          rw [levelSLRep_mul, mul_apply_eq_comp]; abel
        rw [hsplit]; exact W.add_mem (hg₁ F) (hg₂ _)
      inv_mem' {g} hg F := by
        have hinv : levelSLRep N K w g (levelSLRep N K w g⁻¹ F) = F := by
          rw [← mul_apply_eq_comp, ← levelSLRep_mul, inv_mul_cancel, levelSLRep_one,
            one_apply_eq_self]
        have hneg : F - levelSLRep N K w g⁻¹ F =
            -(levelSLRep N K w g⁻¹ F - levelSLRep N K w g (levelSLRep N K w g⁻¹ F)) := by
          rw [hinv]; abel
        rw [hneg]; exact W.neg_mem (hg _) }
  have hH_top : H = ⊤ := by
    rw [eq_top_iff, ← SpecialLinearGroup.SL2Z_generators, Subgroup.closure_le]
    rintro g (rfl | rfl)
    · exact hS
    · exact hT
  have hSL : ∀ (g : SL(2, ℤ)) (F : InducedBinaryForms N K w), F - levelSLRep N K w g F ∈ W :=
    fun g ↦ show g ∈ H by rw [hH_top]; trivial
  -- Work at `L₀ = sl2BottomRowProj 1`, fixed by `T` and `gN = !![1, 0; N, 1]`.
  set L₀ : ProjLineZMod N := sl2BottomRowProj 1
  let ι₀ := LinearMap.single K (fun _ : ProjLineZMod N ↦ homogeneousSubmodule (Fin 2) K w) L₀
  set W₀ : Submodule K (homogeneousSubmodule (Fin 2) K w) := W.comap ι₀
  have hmul_bij : ∀ g : SL(2, ℤ), Function.Bijective (fun L : ProjLineZMod N ↦
      L.mulGL (intMatToGL (g : Matrix (Fin 2) (Fin 2) ℤ).adjugate
        (by rw [det_adjugate_fin_two_int, Matrix.SpecialLinearGroup.det_coe]; simp))) := by
    intro g
    refine Function.bijective_iff_has_inverse.mpr
      ⟨fun L ↦ L.mulGL (intMatToGL ((g⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ).adjugate
        (by rw [det_adjugate_fin_two_int, Matrix.SpecialLinearGroup.det_coe]; simp)),
        fun L ↦ ?_, fun L ↦ ?_⟩
    · dsimp only
      rw [← ProjLineZMod.mulGL_mul, ← intMatToGL_mul]
      have h1 : (g : Matrix (Fin 2) (Fin 2) ℤ).adjugate *
          ((g⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ).adjugate = 1 := by
        rw [← Matrix.adjugate_mul_distrib, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
          Matrix.SpecialLinearGroup.coe_one, Matrix.adjugate_one]
      have hgl : intMatToGL (N := N) ((g : Matrix (Fin 2) (Fin 2) ℤ).adjugate *
          ((g⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ).adjugate) (by rw [h1]; simp) = 1 := by
        ext i j; rw [coe_intMatToGL, h1]; fin_cases i <;> fin_cases j <;> simp
      rw [hgl, ProjLineZMod.mulGL_one]
    · dsimp only
      rw [← ProjLineZMod.mulGL_mul, ← intMatToGL_mul]
      have h1 : ((g⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ).adjugate *
          (g : Matrix (Fin 2) (Fin 2) ℤ).adjugate = 1 := by
        rw [← Matrix.adjugate_mul_distrib, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
          Matrix.SpecialLinearGroup.coe_one, Matrix.adjugate_one]
      have hgl : intMatToGL (N := N) (((g⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ).adjugate *
          (g : Matrix (Fin 2) (Fin 2) ℤ).adjugate) (by rw [h1]; simp) = 1 := by
        ext i j; rw [coe_intMatToGL, h1]; fin_cases i <;> fin_cases j <;> simp
      rw [hgl, ProjLineZMod.mulGL_one]
  have hsingle_fix : ∀ (g : SL(2, ℤ)),
      L₀.mulGL (intMatToGL (g : Matrix (Fin 2) (Fin 2) ℤ).adjugate
        (by rw [det_adjugate_fin_two_int, Matrix.SpecialLinearGroup.det_coe]; simp)) = L₀ →
      ∀ P, levelSLRep N K w g (ι₀ P) =
        ι₀ (binaryFormRep K w (op (g : Matrix (Fin 2) (Fin 2) ℤ)) P) := by
    intro g hfix P
    ext L : 1
    simp only [levelSLRep, levelMatrixRep_apply, ι₀, LinearMap.coe_single]
    by_cases hL : L = L₀
    · subst hL; simp [hfix]
    · have hne : L.mulGL (intMatToGL (g : Matrix (Fin 2) (Fin 2) ℤ).adjugate _) ≠ L₀ :=
        fun heq ↦ hL ((hmul_bij g).1 (heq.trans hfix.symm))
      rw [Pi.single_eq_of_ne hne, Pi.single_eq_of_ne hL, map_zero]
  have hT_fix : L₀.mulGL (intMatToGL (T : Matrix (Fin 2) (Fin 2) ℤ).adjugate
      (by rw [det_adjugate_fin_two_int, Matrix.SpecialLinearGroup.det_coe]; simp)) = L₀ := by
    rw [sl2BottomRowProj_mul_inv, one_mul, sl2BottomRowProj_eq_iff, inv_one, mul_one]
    rw [CongruenceSubgroup.Gamma0_mem]; simp [SL2_inv_expl, coe_T]
  have hW₀_T : ∀ P, P - binaryFormRep K w (op (T : Matrix (Fin 2) (Fin 2) ℤ)) P ∈ W₀ := fun P ↦ by
    rw [Submodule.mem_comap, map_sub, ← hsingle_fix T hT_fix P]
    exact hSL T (ι₀ P)
  -- Use `gN = !![1, 0; N, 1] ∈ Gamma0 N` to obtain `X 0 ^ w` at `L₀`.
  let gN : SL(2, ℤ) := ⟨!![1, 0; (N : ℤ), 1], by rw [Matrix.det_fin_two_of]; ring⟩
  have hgN_fix : L₀.mulGL (intMatToGL (gN : Matrix (Fin 2) (Fin 2) ℤ).adjugate
      (by rw [det_adjugate_fin_two_int, Matrix.SpecialLinearGroup.det_coe]; simp)) = L₀ := by
    rw [sl2BottomRowProj_mul_inv, one_mul, sl2BottomRowProj_eq_iff, inv_one, mul_one]
    rw [CongruenceSubgroup.Gamma0_mem, SL2_inv_expl]; simp [gN]
  have hW₀_gN : ∀ P, P - binaryFormRep K w (op (gN : Matrix (Fin 2) (Fin 2) ℤ)) P ∈ W₀ := fun P ↦ by
    rw [Submodule.mem_comap, map_sub, ← hsingle_fix gN hgN_fix P]
    exact hSL gN (ι₀ P)
  have hX0_pow : (MvPolynomial.X 0 : MvPolynomial (Fin 2) K) ^ w * MvPolynomial.X 1 ^ 0 ∈
      W₀.map (homogeneousSubmodule (Fin 2) K w).subtype := by
    have hY : (MvPolynomial.X 0 : MvPolynomial (Fin 2) K) ^ 0 * MvPolynomial.X 1 ^ w ∈
        W₀.map (homogeneousSubmodule (Fin 2) K w).subtype :=
      monomial_mem_of_lt_of_T hW₀_T (zero_add w) (Nat.pos_of_ne_zero hw₀)
    have hgNY : linearSubst ((gN : Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → K))
        ((MvPolynomial.X 1 : MvPolynomial (Fin 2) K) ^ w) =
        ((N : K) • (MvPolynomial.X 0 : MvPolynomial (Fin 2) K) + MvPolynomial.X 1) ^ w := by
      simp [Fin.sum_univ_two, gN, Algebra.smul_def]
    have hexp : ((N : K) • (MvPolynomial.X 0 : MvPolynomial (Fin 2) K) + MvPolynomial.X 1) ^ w =
        ((N : K) ^ w) • ((MvPolynomial.X 0 : MvPolynomial (Fin 2) K) ^ w * MvPolynomial.X 1 ^ 0) +
          ∑ m ∈ Finset.range w,
            (w.choose m : K) • ((N : K) ^ m •
              ((MvPolynomial.X 0 : MvPolynomial (Fin 2) K) ^ m *
                MvPolynomial.X 1 ^ (w - m))) := by
      rw [add_pow, Finset.sum_range_succ, Nat.choose_self, tsub_self, Nat.cast_one, mul_one,
        smul_pow, smul_mul_assoc, add_comm]
      congr 1
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      simp only [Algebra.smul_def, map_pow, map_natCast]
      ring
    have hdiff := Submodule.mem_map_of_mem (f := (homogeneousSubmodule (Fin 2) K w).subtype)
      (hW₀_gN ⟨MvPolynomial.X 1 ^ w, isHomogeneous_X_pow 1 w⟩)
    rw [Submodule.subtype_apply, Submodule.coe_sub, coe_binaryFormRep_apply, hgNY, hexp] at hdiff
    have hlow : ∑ m ∈ Finset.range w,
        (w.choose m : K) • ((N : K) ^ m •
          ((MvPolynomial.X 0 : MvPolynomial (Fin 2) K) ^ m * MvPolynomial.X 1 ^ (w - m))) ∈
        W₀.map (homogeneousSubmodule (Fin 2) K w).subtype :=
      Submodule.sum_mem _ fun m hm ↦ by
        have hm' := Finset.mem_range.mp hm
        exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _
          (monomial_mem_of_lt_of_T hW₀_T (by omega) hm'))
    have hscaled : ((N : K) ^ w) •
        ((MvPolynomial.X 0 : MvPolynomial (Fin 2) K) ^ w * MvPolynomial.X 1 ^ 0) ∈
        W₀.map (homogeneousSubmodule (Fin 2) K w).subtype := by
      convert sub_mem (sub_mem hY hdiff) hlow using 1
      simp only [pow_zero, one_mul]; abel
    have hN_ne : ((N : K) ^ w) ≠ 0 := pow_ne_zero w (Nat.cast_ne_zero.mpr (NeZero.ne N))
    exact (Submodule.smul_mem_iff _ hN_ne).mp hscaled
  have hW₀_top : W₀ = ⊤ := by
    rw [eq_top_iff, ← (homogeneousMonomialBasis (R := K) w).span_eq, Submodule.span_le]
    rintro _ ⟨s, rfl⟩
    rw [SetLike.mem_coe, ← Submodule.comap_map_eq_of_injective
      (homogeneousSubmodule (Fin 2) K w).injective_subtype W₀, Submodule.mem_comap,
      Submodule.subtype_apply, coe_homogeneousMonomialBasis, monomial_eq,
      Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two, MvPolynomial.C_1, one_mul]
    have hab : s.1 0 + s.1 1 = w := by simpa [Finsupp.degree_eq_sum, Fin.sum_univ_two] using s.2
    rcases (Nat.le.intro hab).lt_or_eq with ha | ha
    · exact monomial_mem_of_lt_of_T hW₀_T hab ha
    · have hs1 : s.1 1 = 0 := by omega
      rw [ha, hs1]
      exact hX0_pow
  rw [eq_top_iff]
  intro F _
  have hF_sum : F = ∑ L : ProjLineZMod N, Pi.single L (F L) := by
    ext L; simp
  rw [hF_sum]
  refine W.sum_mem fun L _ ↦ ?_
  obtain ⟨g, hg⟩ := sl2BottomRowProj_surjective N L
  set Q := binaryFormRep K w (op ((g⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)) (F L)
  have hQ_mem : ι₀ Q ∈ W := Submodule.mem_comap.mp (show Q ∈ W₀ by rw [hW₀_top]; trivial)
  have hmove : levelSLRep N K w g (ι₀ Q) = Pi.single L (F L) := by
    ext L' : 1
    simp only [levelSLRep, levelMatrixRep_apply, ι₀, LinearMap.coe_single]
    by_cases hL' : L' = L
    · rw [hL', ← hg, sl2BottomRowProj_mul_inv, mul_inv_cancel, Pi.single_eq_same, Pi.single_eq_same]
      dsimp only [Q]
      rw [← binaryFormRep_op_mul_apply, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
        Matrix.SpecialLinearGroup.coe_one, op_one, map_one, one_apply_eq_self, hg]
    · have hg_det : IsUnit (((g : Matrix (Fin 2) (Fin 2) ℤ).adjugate.det : ℤ) : ZMod N) := by
        rw [det_adjugate_fin_two_int, Matrix.SpecialLinearGroup.det_coe]; simp
      have hne : L'.mulGL (intMatToGL (g : Matrix (Fin 2) (Fin 2) ℤ).adjugate hg_det) ≠ L₀ := by
        intro heq
        have hfixL : L.mulGL (intMatToGL (g : Matrix (Fin 2) (Fin 2) ℤ).adjugate hg_det) = L₀ := by
          rw [← hg, sl2BottomRowProj_mul_inv, mul_inv_cancel]
        exact hL' ((hmul_bij g).1 (heq.trans hfixL.symm))
      rw [Pi.single_eq_of_ne hne, Pi.single_eq_of_ne hL', map_zero]
  have hdiff := hSL g (ι₀ Q)
  rw [hmove] at hdiff
  simpa using W.sub_mem hQ_mem hdiff

end Codisjoint

/-! ### Section 2: Dimensions and Parity Split at Levels 4 and 8 -/

/-- The parity involution `ε = !![-1, 0; 0, 1]` on `InducedBinaryForms N R w`. -/
@[expose, nolint unusedArguments]
def levelParityAction (N : ℕ) [NeZero N] (R : Type*) [CommRing R] (w : ℕ) :
    Module.End R (InducedBinaryForms N R w) :=
  levelMatrixRep N R w !![-1, 0; 0, 1] (by rw [Matrix.det_fin_two_of]; norm_num)

/-- Even level-`N` period polynomials `W_{N, w}^+`. -/
@[expose]
def EvenLevelPeriodPolynomials (N : ℕ) [NeZero N] (R : Type*) [CommRing R] (w : ℕ) :
    Submodule R (InducedBinaryForms N R w) :=
  LevelPeriodPolynomials N R w ⊓ LinearMap.ker (levelParityAction N R w - 1)

/-- Odd level-`N` period polynomials `W_{N, w}^-`. -/
@[expose]
def OddLevelPeriodPolynomials (N : ℕ) [NeZero N] (R : Type*) [CommRing R] (w : ℕ) :
    Submodule R (InducedBinaryForms N R w) :=
  LevelPeriodPolynomials N R w ⊓ LinearMap.ker (levelParityAction N R w + 1)

@[simp]
theorem mem_EvenLevelPeriodPolynomials_iff {N : ℕ} [NeZero N] {R : Type*} [CommRing R] {w : ℕ}
    {F : InducedBinaryForms N R w} :
    F ∈ EvenLevelPeriodPolynomials N R w ↔
      F ∈ LevelPeriodPolynomials N R w ∧ levelParityAction N R w F = F := by
  simp [EvenLevelPeriodPolynomials, sub_eq_zero]

@[simp]
theorem mem_OddLevelPeriodPolynomials_iff {N : ℕ} [NeZero N] {R : Type*} [CommRing R] {w : ℕ}
    {F : InducedBinaryForms N R w} :
    F ∈ OddLevelPeriodPolynomials N R w ↔
      F ∈ LevelPeriodPolynomials N R w ∧ levelParityAction N R w F = -F := by
  simp [OddLevelPeriodPolynomials, add_eq_zero_iff_eq_neg]

section LevelDimensions

variable {K : Type*} [Field K] [CharZero K] {w : ℕ}

private def levelSwapAction (N : ℕ) (R : Type*) [CommRing R] (w : ℕ) :
    Module.End R (InducedBinaryForms N R w) :=
  levelMatrixRep N R w !![0, 1; 1, 0] (by rw [Matrix.det_fin_two_of]; norm_num)

omit [CharZero K] in
private lemma levelSwap_sq {N : ℕ} (w : ℕ) :
    levelSwapAction N K w * levelSwapAction N K w = 1 := by
  unfold levelSwapAction
  rw [← levelMatrixRep_mul]
  have h1 : (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ) * !![0, 1; 1, 0] = 1 := by decide
  exact (levelMatrixRep_congr h1 _ _).trans (levelMatrixRep_one N K w)

omit [CharZero K] in
theorem levelParity_sq {N : ℕ} [NeZero N] (w : ℕ) :
    levelParityAction N K w * levelParityAction N K w = 1 := by
  unfold levelParityAction
  rw [← levelMatrixRep_mul]
  have h1 : (!![-1, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ) * !![-1, 0; 0, 1] = 1 := by decide
  exact (levelMatrixRep_congr h1 _ _).trans (levelMatrixRep_one N K w)

omit [CharZero K] in
private lemma levelSwap_commute_S {N : ℕ} [NeZero N] (hw : Even w) :
    Commute (levelSLRep N K w S) (levelSwapAction N K w) := by
  unfold levelSLRep levelSwapAction Commute SemiconjBy
  rw [← levelMatrixRep_mul, ← levelMatrixRep_mul]
  have h : (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ) * (S : Matrix (Fin 2) (Fin 2) ℤ) =
      -((S : Matrix (Fin 2) (Fin 2) ℤ) * !![0, 1; 1, 0]) := by decide
  exact (levelMatrixRep_congr h _ _).trans
    (levelMatrixRep_neg_of_even hw ((S : Matrix (Fin 2) (Fin 2) ℤ) * !![0, 1; 1, 0]) _)

omit [CharZero K] in
private lemma levelSwap_mul_U {N : ℕ} [NeZero N] (hw : Even w) :
    levelSwapAction N K w * levelSLRep N K w (T * S) =
      levelSLRep N K w (T * S) ^ 2 * levelSwapAction N K w := by
  have hU2 : levelSLRep N K w (T * S) ^ 2 = levelSLRep N K w ((T * S) ^ 2) := by
    rw [pow_two, ← levelSLRep_mul, ← pow_two]
  rw [hU2]
  unfold levelSLRep levelSwapAction
  rw [← levelMatrixRep_mul, ← levelMatrixRep_mul]
  have h : ((T * S : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) * !![0, 1; 1, 0] =
      -(!![0, 1; 1, 0] * (((T * S) ^ 2 : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)) := by
    rw [Matrix.SpecialLinearGroup.coe_pow]; decide
  exact (levelMatrixRep_congr h _ _).trans (levelMatrixRep_neg_of_even hw _ _)

omit [CharZero K] in
private lemma levelSwap_mul_U_sq {N : ℕ} [NeZero N] (hw : Even w) :
    levelSwapAction N K w * levelSLRep N K w (T * S) ^ 2 =
      levelSLRep N K w (T * S) * levelSwapAction N K w := by
  have hU2 : levelSLRep N K w (T * S) ^ 2 = levelSLRep N K w ((T * S) ^ 2) := by
    rw [pow_two, ← levelSLRep_mul, ← pow_two]
  rw [hU2]
  unfold levelSLRep levelSwapAction
  rw [← levelMatrixRep_mul, ← levelMatrixRep_mul]
  have h : (((T * S) ^ 2 : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) * !![0, 1; 1, 0] =
      -(!![0, 1; 1, 0] * ((T * S : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)) := by
    rw [Matrix.SpecialLinearGroup.coe_pow]; decide
  exact (levelMatrixRep_congr h _ _).trans (levelMatrixRep_neg_of_even hw _ _)

omit [CharZero K] in
private lemma levelSwap_commute_sum_U {N : ℕ} [NeZero N] (hw : Even w) :
    Commute (1 + levelSLRep N K w (T * S) + levelSLRep N K w (T * S) ^ 2)
      (levelSwapAction N K w) := by
  let _ : IsCancelAdd (Module.End K (InducedBinaryForms N K w)) :=
    AddCancelMonoid.toIsCancelAdd _
  have h₁ := levelSwap_mul_U (N := N) (K := K) hw
  have h₂ := levelSwap_mul_U_sq (N := N) (K := K) hw
  unfold Commute SemiconjBy
  linear_combination (norm := noncomm_ring) -h₁ - h₂

omit [CharZero K] in
private lemma levelSwap_preserves_ker {N : ℕ}
    {c : Module.End K (InducedBinaryForms N K w)} (hc : Commute c (levelSwapAction N K w)) :
    ∀ x ∈ LinearMap.ker c, levelSwapAction N K w x ∈ LinearMap.ker c := fun x hx ↦ by
  rw [LinearMap.mem_ker] at hx ⊢
  rw [← mul_apply_eq_comp, hc.eq, mul_apply_eq_comp, hx, map_zero]

omit [CharZero K] in
private lemma levelParity_eq_swap_mul_S {N : ℕ} [NeZero N] :
    levelParityAction N K w = levelSwapAction N K w * levelSLRep N K w S := by
  unfold levelParityAction levelSwapAction levelSLRep
  rw [← levelMatrixRep_mul]
  have h : !![-1, 0; 0, 1] = (S : Matrix (Fin 2) (Fin 2) ℤ) * !![0, 1; 1, 0] := by decide
  exact levelMatrixRep_congr h _ _

omit [CharZero K] in
private lemma levelParity_eq_neg_swap_on_periods {N : ℕ} [NeZero N]
    (F : LevelPeriodPolynomials N K w) :
    levelParityAction N K w F = -levelSwapAction N K w F := by
  have hS := eq_neg_of_add_eq_zero_right (mem_LevelPeriodPolynomials_iff.mp F.2).1
  rw [levelParity_eq_swap_mul_S, mul_apply_eq_comp, hS, map_neg]

omit [CharZero K] in
theorem mem_LevelPeriodPolynomials_parity {N : ℕ} [NeZero N] (hw : Even w)
    {F : InducedBinaryForms N K w} (hF : F ∈ LevelPeriodPolynomials N K w) :
    levelParityAction N K w F ∈ LevelPeriodPolynomials N K w := by
  rw [levelParity_eq_neg_swap_on_periods ⟨F, hF⟩, Submodule.coe_mk]
  refine (LevelPeriodPolynomials N K w).neg_mem ?_
  rw [LevelPeriodPolynomials_def] at hF ⊢
  exact ⟨levelSwap_preserves_ker ((Commute.one_left _).add_left (levelSwap_commute_S hw)) F hF.1,
    levelSwap_preserves_ker (levelSwap_commute_sum_U hw) F hF.2⟩

/-- `W_{N, w} = W_{N, w}^+ ⊕ W_{N, w}^-` over a characteristic-zero field for even `w`. -/
theorem isCompl_Even_OddLevelPeriodPolynomials {N : ℕ} [NeZero N] (hw : Even w) :
    IsCompl ((EvenLevelPeriodPolynomials N K w).comap (LevelPeriodPolynomials N K w).subtype)
      ((OddLevelPeriodPolynomials N K w).comap (LevelPeriodPolynomials N K w).subtype) := by
  refine IsCompl.of_eq ?_ ?_
  · rw [eq_bot_iff]
    intro ⟨F, hF⟩ hmem
    obtain ⟨h₁, h₂⟩ := Submodule.mem_inf.mp hmem
    rw [Submodule.mem_comap, Submodule.subtype_apply, mem_EvenLevelPeriodPolynomials_iff] at h₁
    rw [Submodule.mem_comap, Submodule.subtype_apply, mem_OddLevelPeriodPolynomials_iff] at h₂
    dsimp only at h₁ h₂
    apply Subtype.ext
    have h2 : (2 : K) • F = 0 := by
      calc (2 : K) • F = F + F := two_smul K F
        _ = levelParityAction N K w F + (-levelParityAction N K w F) := by
            nth_rw 1 [← h₁.2]; nth_rw 2 [← neg_eq_iff_eq_neg.mpr h₂.2]
        _ = 0 := add_neg_cancel _
    exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
  · rw [eq_top_iff]
    rintro ⟨F, hF⟩ _
    have hεF := mem_LevelPeriodPolynomials_parity hw hF
    have hinv := levelParity_sq (N := N) (K := K) w
    have hεε : levelParityAction N K w (levelParityAction N K w F) = F :=
      congrArg (fun L : Module.End K _ ↦ L F) hinv
    set W := LevelPeriodPolynomials N K w
    refine Submodule.mem_sup.mpr
      ⟨⟨(2 : K)⁻¹ • (F + levelParityAction N K w F), W.smul_mem _ (W.add_mem hF hεF)⟩, ?_,
        ⟨(2 : K)⁻¹ • (F - levelParityAction N K w F), W.smul_mem _ (W.sub_mem hF hεF)⟩, ?_, ?_⟩
    · rw [Submodule.mem_comap, Submodule.subtype_apply, mem_EvenLevelPeriodPolynomials_iff]
      refine ⟨W.smul_mem _ (W.add_mem hF hεF), ?_⟩
      rw [map_smul, map_add, hεε, add_comm]
    · rw [Submodule.mem_comap, Submodule.subtype_apply, mem_OddLevelPeriodPolynomials_iff]
      refine ⟨W.smul_mem _ (W.sub_mem hF hεF), ?_⟩
      rw [map_smul, map_sub, hεε, ← smul_neg, neg_sub]
    · apply Subtype.ext
      rw [Submodule.coe_add]
      change (2 : K)⁻¹ • (F + levelParityAction N K w F) +
        (2 : K)⁻¹ • (F - levelParityAction N K w F) = F
      rw [← smul_add, add_add_sub_cancel, ← two_smul K F, smul_smul, inv_mul_cancel₀ two_ne_zero,
        one_smul]

private lemma finrank_even_add_odd_level {N : ℕ} [NeZero N] (hw : Even w) :
    finrank K (EvenLevelPeriodPolynomials N K w) +
      finrank K (OddLevelPeriodPolynomials N K w) =
      finrank K (LevelPeriodPolynomials N K w) := by
  have hc := isCompl_Even_OddLevelPeriodPolynomials (N := N) (K := K) hw
  have h := Submodule.finrank_sup_add_finrank_inf_eq
    ((EvenLevelPeriodPolynomials N K w).comap (LevelPeriodPolynomials N K w).subtype)
    ((OddLevelPeriodPolynomials N K w).comap (LevelPeriodPolynomials N K w).subtype)
  have he : finrank K ((EvenLevelPeriodPolynomials N K w).comap
      (LevelPeriodPolynomials N K w).subtype) = finrank K (EvenLevelPeriodPolynomials N K w) := by
    have hle : EvenLevelPeriodPolynomials N K w ≤ LevelPeriodPolynomials N K w := inf_le_left
    exact (Submodule.comapSubtypeEquivOfLe hle).finrank_eq
  have ho : finrank K ((OddLevelPeriodPolynomials N K w).comap
      (LevelPeriodPolynomials N K w).subtype) = finrank K (OddLevelPeriodPolynomials N K w) := by
    have hle : OddLevelPeriodPolynomials N K w ≤ LevelPeriodPolynomials N K w := inf_le_left
    exact (Submodule.comapSubtypeEquivOfLe hle).finrank_eq
  rw [hc.sup_eq_top, hc.inf_eq_bot, finrank_top, finrank_bot, add_zero, he, ho] at h
  exact h.symm

omit [CharZero K] in
private lemma finrank_InducedBinaryForms (N : ℕ) [NeZero N] (w : ℕ) :
    finrank K (InducedBinaryForms N K w) = Fintype.card (ProjLineZMod N) * (w + 1) := by
  rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    finrank_homogeneousSubmodule_fin_two]

private lemma card_projLineZMod_four : Fintype.card (ProjLineZMod 4) = 6 := by decide

omit [CharZero K] in
private lemma dickson_neg_one_eval_zero_of_even (hw : Even w) :
    (dickson 2 (-1 : K) w).eval 0 = 1 := by
  obtain ⟨m, rfl⟩ := hw
  induction m with
  | zero => rw [add_zero, dickson_zero]; norm_num
  | succ m ih =>
    have hm : m + 1 + (m + 1) = (m + m) + 2 := by omega
    simp only [hm, dickson_add_two, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_C, ih]
    ring

private lemma finrank_LevelPeriodPolynomials_of_card {N d : ℕ} [NeZero N] (hw : Even w)
    (hw₀ : w ≠ 0) (hcard : Fintype.card (ProjLineZMod N) = 6 * d)
    (hS0 : projLineQuadZeros N (BinaryQuadraticForm.ofMatrix (S : Matrix (Fin 2) (Fin 2) ℤ)) = 0)
    (hU0 : projLineQuadZeros N
      (BinaryQuadraticForm.ofMatrix ((T * S : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)) = 0)
    (hU20 : projLineQuadZeros N
      (BinaryQuadraticForm.ofMatrix (((T * S) ^ 2 : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)) = 0) :
    finrank K (LevelPeriodPolynomials N K w) = d * (w + 1) := by
  have htrS : LinearMap.trace K _ (levelSLRep N K w S) = 0 := by
    rw [levelSLRep, trace_levelMatrixRep_eq_projLineQuadZeros_mul_dickson, hS0, Nat.cast_zero,
      zero_mul]
  have htrU : LinearMap.trace K _ (levelSLRep N K w (T * S)) = 0 := by
    rw [levelSLRep, trace_levelMatrixRep_eq_projLineQuadZeros_mul_dickson, hU0, Nat.cast_zero,
      zero_mul]
  have htrU2 : LinearMap.trace K _ (levelSLRep N K w (T * S) ^ 2) = 0 := by
    have hsq : levelSLRep N K w (T * S) ^ 2 = levelSLRep N K w ((T * S) ^ 2) := by
      rw [pow_two, ← levelSLRep_mul, ← pow_two]
    rw [hsq, levelSLRep, trace_levelMatrixRep_eq_projLineQuadZeros_mul_dickson, hU20,
      Nat.cast_zero, zero_mul]
  have hkerS := TauCeti.LinearMap.two_mul_finrank_ker_one_add_of_sq_eq_one
    (levelSLRep_S_sq_of_even (N := N) (R := K) hw)
  rw [finrank_InducedBinaryForms, hcard, htrS, sub_zero] at hkerS
  have hdimA : finrank K (LinearMap.ker (1 + levelSLRep N K w S)) = 3 * d * (w + 1) := by
    have hdK : (finrank K (LinearMap.ker (1 + levelSLRep N K w S)) : K) =
        ((3 * d * (w + 1) : ℕ) : K) := by push_cast at hkerS ⊢; linear_combination hkerS / 2
    exact Nat.cast_injective hdK
  have hkerU := TauCeti.LinearMap.three_mul_finrank_ker_one_add_add_sq_of_pow_three_eq_one
    (levelSLRep_U_pow_three_of_even (N := N) (R := K) hw)
  rw [finrank_InducedBinaryForms, hcard, htrU, htrU2, sub_zero, sub_zero] at hkerU
  have hdimB : finrank K
      (LinearMap.ker (1 + levelSLRep N K w (T * S) + levelSLRep N K w (T * S) ^ 2)) =
      4 * d * (w + 1) := by
    have hdK : (finrank K (LinearMap.ker
        (1 + levelSLRep N K w (T * S) + levelSLRep N K w (T * S) ^ 2)) : K) =
        ((4 * d * (w + 1) : ℕ) : K) := by push_cast at hkerU ⊢; linear_combination hkerU / 3
    exact Nat.cast_injective hdK
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.ker (1 + levelSLRep N K w S))
    (LinearMap.ker (1 + levelSLRep N K w (T * S) + levelSLRep N K w (T * S) ^ 2))
  have htop := (codisjoint_level_ker_S_ker_U (N := N) (K := K) hw hw₀).eq_top
  rw [htop, finrank_top (R := K) (M := InducedBinaryForms N K w),
    finrank_InducedBinaryForms, hcard, ← LevelPeriodPolynomials_def, hdimA, hdimB] at hsup
  nlinarith

omit [CharZero K] in
private lemma levelSwap_traces {N j₀ js₀ : ℕ} [NeZero N] (hw : Even w)
    (hJ : projLineQuadZeros N (BinaryQuadraticForm.ofMatrix !![0, 1; 1, 0]) = j₀)
    (hJS : projLineQuadZeros N
      (BinaryQuadraticForm.ofMatrix (!![0, 1; 1, 0] * (S : Matrix (Fin 2) (Fin 2) ℤ))) = js₀)
    (hJU : projLineQuadZeros N
      (BinaryQuadraticForm.ofMatrix
        (!![0, 1; 1, 0] * ((T * S : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ))) = j₀)
    (hJU2 : projLineQuadZeros N
      (BinaryQuadraticForm.ofMatrix
        (!![0, 1; 1, 0] * (((T * S) ^ 2 : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ))) = j₀) :
    LinearMap.trace K _ (levelSwapAction N K w) = (j₀ : K) ∧
      LinearMap.trace K _ (levelSLRep N K w S * levelSwapAction N K w) = (js₀ : K) ∧
      LinearMap.trace K _ (levelSLRep N K w (T * S) * levelSwapAction N K w) = (j₀ : K) ∧
      LinearMap.trace K _ (levelSLRep N K w (T * S) ^ 2 * levelSwapAction N K w) = (j₀ : K) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold levelSwapAction
    rw [trace_levelMatrixRep_eq_projLineQuadZeros_mul_dickson, hJ]
    have hd : (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ).det = -1 := by simp [Matrix.det_fin_two]
    have ht : (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ).trace = 0 := by
      simp [Matrix.trace_fin_two]
    rw [hd, ht, Int.cast_neg, Int.cast_one, Int.cast_zero, dickson_neg_one_eval_zero_of_even hw,
      mul_one]
  · unfold levelSLRep levelSwapAction
    rw [← levelMatrixRep_mul, trace_levelMatrixRep_eq_projLineQuadZeros_mul_dickson, hJS]
    have hd : ((!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ) * S).det = -1 := by
      simp [Matrix.det_fin_two, coe_S]
    have ht : ((!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ) * S).trace = 0 := by
      simp [Matrix.trace_fin_two, coe_S]
    rw [hd, ht, Int.cast_neg, Int.cast_one, Int.cast_zero, dickson_neg_one_eval_zero_of_even hw,
      mul_one]
  · unfold levelSLRep levelSwapAction
    rw [← levelMatrixRep_mul, trace_levelMatrixRep_eq_projLineQuadZeros_mul_dickson, hJU]
    have hd : ((!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ) * (T * S : SL(2, ℤ))).det = -1 := by
      simp [Matrix.det_fin_two, coe_T, coe_S]
    have ht : ((!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ) * (T * S : SL(2, ℤ))).trace = 0 := by
      simp [Matrix.trace_fin_two, coe_T, coe_S]
    rw [hd, ht, Int.cast_neg, Int.cast_one, Int.cast_zero, dickson_neg_one_eval_zero_of_even hw,
      mul_one]
  · have hsq : levelSLRep N K w (T * S) ^ 2 = levelSLRep N K w ((T * S) ^ 2) := by
      rw [pow_two, ← levelSLRep_mul, ← pow_two]
    rw [hsq]
    unfold levelSLRep levelSwapAction
    rw [← levelMatrixRep_mul, trace_levelMatrixRep_eq_projLineQuadZeros_mul_dickson, hJU2]
    have hd : ((!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ) *
        (((T * S) ^ 2 : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)).det = -1 := by
      rw [Matrix.SpecialLinearGroup.coe_pow, sq]; simp [Matrix.det_fin_two, coe_T, coe_S]
    have ht : ((!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ) *
        (((T * S) ^ 2 : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)).trace = 0 := by
      rw [Matrix.SpecialLinearGroup.coe_pow, sq]; simp [Matrix.trace_fin_two, coe_T, coe_S]
    rw [hd, ht, Int.cast_neg, Int.cast_one, Int.cast_zero, dickson_neg_one_eval_zero_of_even hw,
      mul_one]

private lemma finrank_and_parity_from_card {N c d j₀ js₀ : ℕ} [NeZero N] (hw : Even w) (hw₀ : w ≠ 0)
    (hcard : Fintype.card (ProjLineZMod N) = 6 * d)
    (hS0 : projLineQuadZeros N (BinaryQuadraticForm.ofMatrix (S : Matrix (Fin 2) (Fin 2) ℤ)) = 0)
    (hU0 : projLineQuadZeros N
      (BinaryQuadraticForm.ofMatrix ((T * S : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)) = 0)
    (hU20 : projLineQuadZeros N
      (BinaryQuadraticForm.ofMatrix (((T * S) ^ 2 : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)) = 0)
    (hJ : projLineQuadZeros N (BinaryQuadraticForm.ofMatrix !![0, 1; 1, 0]) = j₀)
    (hJS : projLineQuadZeros N
      (BinaryQuadraticForm.ofMatrix (!![0, 1; 1, 0] * (S : Matrix (Fin 2) (Fin 2) ℤ))) = js₀)
    (hJU : projLineQuadZeros N
      (BinaryQuadraticForm.ofMatrix
        (!![0, 1; 1, 0] * ((T * S : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ))) = j₀)
    (hJU2 : projLineQuadZeros N
      (BinaryQuadraticForm.ofMatrix
        (!![0, 1; 1, 0] * (((T * S) ^ 2 : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ))) = j₀)
    (hrel : j₀ + js₀ = 2 * c) :
    finrank K (LevelPeriodPolynomials N K w) = d * (w + 1) ∧
      2 * finrank K (EvenLevelPeriodPolynomials N K w) = d * (w + 1) + c := by
  have hdimW := finrank_LevelPeriodPolynomials_of_card (N := N) (K := K) hw hw₀ hcard hS0 hU0 hU20
  obtain ⟨htrJ, htrSJ, htrUJ, htrU2J⟩ := levelSwap_traces (N := N) (K := K) hw hJ hJS hJU hJU2
  let _ : IsCancelAdd (Module.End K (InducedBinaryForms N K w)) :=
    AddCancelMonoid.toIsCancelAdd _
  have hpresA := levelSwap_preserves_ker
    ((Commute.one_left _).add_left (levelSwap_commute_S (N := N) (K := K) hw))
  have hpresB := levelSwap_preserves_ker (levelSwap_commute_sum_U (N := N) (K := K) hw)
  have hcA : (1 + levelSLRep N K w S) * (1 + levelSLRep N K w S) =
      (2 : K) • (1 + levelSLRep N K w S) := by
    rw [Algebra.smul_def, map_ofNat]
    linear_combination (norm := noncomm_ring) levelSLRep_S_sq_of_even (N := N) (R := K) hw
  have hJA := TauCeti.LinearMap.trace_sub_mul_eq_mul_trace_restrict_ker hcA
    ((Commute.one_left _).add_left (levelSwap_commute_S hw)) hpresA
  have heqA : ((2 : K) • 1 - (1 + levelSLRep N K w S)) * levelSwapAction N K w =
      levelSwapAction N K w - levelSLRep N K w S * levelSwapAction N K w :=
    LinearMap.ext fun x ↦ by
      simp only [mul_apply_eq_comp, LinearMap.sub_apply, LinearMap.smul_apply,
        LinearMap.add_apply, one_apply_eq_self]
      module
  have htA := (LinearMap.trace K (InducedBinaryForms N K w)).map_sub
    (levelSwapAction N K w) (levelSLRep N K w S * levelSwapAction N K w)
  rw [heqA, htA, htrJ, htrSJ] at hJA
  have hcB : (1 + levelSLRep N K w (T * S) + levelSLRep N K w (T * S) ^ 2) *
      (1 + levelSLRep N K w (T * S) + levelSLRep N K w (T * S) ^ 2) =
      (3 : K) • (1 + levelSLRep N K w (T * S) + levelSLRep N K w (T * S) ^ 2) := by
    rw [Algebra.smul_def, map_ofNat]
    have hu3 := levelSLRep_U_pow_three_of_even (N := N) (R := K) hw
    linear_combination (norm := noncomm_ring) 2 * hu3 + levelSLRep N K w (T * S) * hu3
  have hJB := TauCeti.LinearMap.trace_sub_mul_eq_mul_trace_restrict_ker hcB
    (levelSwap_commute_sum_U hw) hpresB
  have heqB : ((3 : K) • 1 - (1 + levelSLRep N K w (T * S) + levelSLRep N K w (T * S) ^ 2)) *
      levelSwapAction N K w =
      (2 : K) • levelSwapAction N K w - levelSLRep N K w (T * S) * levelSwapAction N K w -
        levelSLRep N K w (T * S) ^ 2 * levelSwapAction N K w :=
    LinearMap.ext fun x ↦ by
      simp only [mul_apply_eq_comp, LinearMap.sub_apply, LinearMap.smul_apply,
        LinearMap.add_apply, one_apply_eq_self]
      module
  have htB₁ := (LinearMap.trace K (InducedBinaryForms N K w)).map_sub
    ((2 : K) • levelSwapAction N K w - levelSLRep N K w (T * S) * levelSwapAction N K w)
    (levelSLRep N K w (T * S) ^ 2 * levelSwapAction N K w)
  have htB₂ := (LinearMap.trace K (InducedBinaryForms N K w)).map_sub
    ((2 : K) • levelSwapAction N K w) (levelSLRep N K w (T * S) * levelSwapAction N K w)
  have htB₃ := (LinearMap.trace K (InducedBinaryForms N K w)).map_smul
    (2 : K) (levelSwapAction N K w)
  rw [heqB, htB₁, htB₂, htB₃, smul_eq_mul, htrJ, htrUJ, htrU2J] at hJB
  have htrJB : LinearMap.trace K _ ((levelSwapAction N K w).restrict hpresB) = 0 := by
    linear_combination -hJB / 3
  have hpresW : ∀ x ∈ LevelPeriodPolynomials N K w,
      levelSwapAction N K w x ∈ LevelPeriodPolynomials N K w := by
    intro x hx; rw [LevelPeriodPolynomials_def] at hx ⊢
    exact ⟨hpresA x hx.1, hpresB x hx.2⟩
  let J_W : Module.End K (LevelPeriodPolynomials N K w) :=
    (levelSwapAction N K w).restrict hpresW
  have hIE := _root_.LinearMap.trace_restrict_add_trace_restrict_eq_trace_add_trace_restrict_inf
    (codisjoint_level_ker_S_ker_U (N := N) (K := K) hw hw₀)
    (levelSwapAction N K w) hpresA hpresB
  rw [htrJB, add_zero, htrJ] at hIE
  have hcongr := _root_.LinearMap.trace_restrict_congr
    (LevelPeriodPolynomials_def (N := N) (R := K) (w := w))
    (levelSwapAction N K w) hpresW (fun x hx ↦ ⟨hpresA x hx.1, hpresB x hx.2⟩)
  have hJW_sq : J_W ^ 2 = 1 := by
    ext1 F; apply Subtype.ext
    simpa [J_W, LinearMap.restrict, mul_apply_eq_comp, pow_two] using
      congrArg (fun L : Module.End K _ ↦ L F.1) (levelSwap_sq (N := N) (K := K) w)
  have htrJW : LinearMap.trace K _ J_W = -(c : K) := by
    have hrelK : (j₀ : K) + (js₀ : K) = 2 * (c : K) := by exact_mod_cast hrel
    dsimp only [J_W]; rw [hcongr]
    linear_combination -hIE - hJA / 2 - hrelK / 2
  have hkerJW := TauCeti.LinearMap.two_mul_finrank_ker_one_add_of_sq_eq_one hJW_sq
  rw [hdimW, htrJW] at hkerJW
  have hker_eq_even : finrank K (LinearMap.ker (1 + J_W)) =
      finrank K (EvenLevelPeriodPolynomials N K w) := by
    have he : LinearMap.ker (1 + J_W) =
        (EvenLevelPeriodPolynomials N K w).comap (LevelPeriodPolynomials N K w).subtype := by
      ext F
      rw [LinearMap.mem_ker, Submodule.mem_comap, Submodule.subtype_apply,
        mem_EvenLevelPeriodPolynomials_iff, and_iff_right F.2, levelParity_eq_neg_swap_on_periods]
      rw [← Subtype.val_inj]
      simp only [LinearMap.add_apply, one_apply_eq_self, Submodule.coe_add,
        ZeroMemClass.coe_zero, J_W, LinearMap.coe_restrict_apply]
      exact ⟨fun h ↦ neg_eq_iff_eq_neg.mpr (eq_neg_of_add_eq_zero_right h),
        fun h ↦ add_eq_zero_iff_eq_neg.mpr h.symm⟩
    have hle : EvenLevelPeriodPolynomials N K w ≤ LevelPeriodPolynomials N K w := inf_le_left
    rw [he]
    exact (Submodule.comapSubtypeEquivOfLe hle).finrank_eq
  rw [hker_eq_even] at hkerJW
  refine ⟨hdimW, ?_⟩
  have h2K : ((2 * finrank K (EvenLevelPeriodPolynomials N K w) : ℕ) : K) =
      ((d * (w + 1) + c : ℕ) : K) := by
    push_cast at hkerJW ⊢; linear_combination hkerJW
  exact Nat.cast_injective h2K

private lemma ofMatrix_S_eq :
    BinaryQuadraticForm.ofMatrix (S : Matrix (Fin 2) (Fin 2) ℤ) = ⟨1, 0, 1⟩ := by
  ext <;> simp [coe_S]

private lemma ofMatrix_U_eq :
    BinaryQuadraticForm.ofMatrix ((T * S : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = ⟨1, -1, 1⟩ := by
  ext <;> simp [coe_T, coe_S]

private lemma ofMatrix_U_sq_eq :
    BinaryQuadraticForm.ofMatrix (((T * S) ^ 2 : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) =
      ⟨1, -1, 1⟩ := by
  rw [Matrix.SpecialLinearGroup.coe_pow, sq]
  ext <;> simp [coe_T, coe_S]

private lemma ofMatrix_swap_eq :
    BinaryQuadraticForm.ofMatrix (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ) = ⟨1, 0, -1⟩ := by
  ext <;> simp

private lemma ofMatrix_swap_S_eq :
    BinaryQuadraticForm.ofMatrix (!![0, 1; 1, 0] * (S : Matrix (Fin 2) (Fin 2) ℤ)) =
      ⟨0, -2, 0⟩ := by
  ext <;> simp [coe_S]

private lemma ofMatrix_swap_U_eq :
    BinaryQuadraticForm.ofMatrix
      (!![0, 1; 1, 0] * ((T * S : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)) = ⟨1, -2, 0⟩ := by
  ext <;> simp [coe_T, coe_S]

private lemma ofMatrix_swap_U_sq_eq :
    BinaryQuadraticForm.ofMatrix
      (!![0, 1; 1, 0] * (((T * S) ^ 2 : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)) =
      ⟨0, -2, 1⟩ := by
  rw [Matrix.SpecialLinearGroup.coe_pow, sq]
  ext <;> simp [coe_T, coe_S]

/-- Dimensions of `W_{4, w}`, `W_{4, w}^+`, and `W_{4, w}^-` for positive even `w`. -/
theorem finrank_LevelPeriodPolynomials_four (hw : Even w) (hw₀ : w ≠ 0) :
    finrank K (LevelPeriodPolynomials 4 K w) = w + 1 ∧
      finrank K (EvenLevelPeriodPolynomials 4 K w) = w / 2 + 2 ∧
      finrank K (OddLevelPeriodPolynomials 4 K w) = w / 2 - 1 := by
  obtain ⟨hW, hE⟩ := finrank_and_parity_from_card (N := 4) (K := K) (c := 3) (d := 1)
    (j₀ := 2) (js₀ := 4) hw hw₀ card_projLineZMod_four
    (by rw [ofMatrix_S_eq]; decide)
    (by rw [ofMatrix_U_eq]; decide)
    (by rw [ofMatrix_U_sq_eq]; decide)
    (by rw [ofMatrix_swap_eq]; decide)
    (by rw [ofMatrix_swap_S_eq]; decide)
    (by rw [ofMatrix_swap_U_eq]; decide)
    (by rw [ofMatrix_swap_U_sq_eq]; decide)
    rfl
  have hsum := finrank_even_add_odd_level (N := 4) (K := K) hw
  obtain ⟨m, rfl⟩ := hw
  exact ⟨by omega, by omega, by omega⟩

/-- Dimensions of `W_{8, w}`, `W_{8, w}^+`, and `W_{8, w}^-` for positive even `w`. -/
theorem finrank_LevelPeriodPolynomials_eight (hw : Even w) (hw₀ : w ≠ 0) :
    finrank K (LevelPeriodPolynomials 8 K w) = 2 * (w + 1) ∧
      finrank K (EvenLevelPeriodPolynomials 8 K w) = w + 3 ∧
      finrank K (OddLevelPeriodPolynomials 8 K w) = w - 1 := by
  obtain ⟨hW, hE⟩ := finrank_and_parity_from_card (N := 8) (K := K) (c := 4) (d := 2)
    (j₀ := 4) (js₀ := 4) hw hw₀ card_projLineZMod_eight
    (by rw [ofMatrix_S_eq, projLineQuadZeros_eight_eq]; decide)
    (by rw [ofMatrix_U_eq, projLineQuadZeros_eight_eq]; decide)
    (by rw [ofMatrix_U_sq_eq, projLineQuadZeros_eight_eq]; decide)
    (by rw [ofMatrix_swap_eq, projLineQuadZeros_eight_eq]; decide)
    (by rw [ofMatrix_swap_S_eq, projLineQuadZeros_eight_eq]; decide)
    (by rw [ofMatrix_swap_U_eq, projLineQuadZeros_eight_eq]; decide)
    (by rw [ofMatrix_swap_U_sq_eq, projLineQuadZeros_eight_eq]; decide)
    rfl
  have hsum := finrank_even_add_odd_level (N := 8) (K := K) hw
  obtain ⟨m, rfl⟩ := hw
  exact ⟨hW, by omega, by omega⟩

end LevelDimensions

/-! ### Section 3: Action and Trace of Popa–Zagier's Element on Level Period Polynomials -/

open TauCeti.TraceFormulaMatrixModule

section LevelAction

variable {N : ℕ} {R : Type*} [CommRing R] {n : ℤ} {w : ℕ}

/-- Linear action of `R[TraceFormulaMatrixModule n]` on `InducedBinaryForms N R w` when
`n` is a unit modulo `N`. -/
@[expose]
def levelPeriodAction (hw : Even w) (hnu : IsUnit ((n : ℤ) : ZMod N)) :
    R[TraceFormulaMatrixModule n] →ₗ[R] Module.End R (InducedBinaryForms N R w) :=
  linearLift (fun A ↦ levelMatrixRep N R w A.1 (by rwa [A.2])) fun A ↦
    (levelMatrixRep_congr (TraceFormulaMatrix.val_neg A) _ _).trans
      (levelMatrixRep_neg_of_even hw A.1 _)

@[simp]
theorem levelPeriodAction_single_mk (hw : Even w) (hnu : IsUnit ((n : ℤ) : ZMod N))
    (A : TraceFormulaMatrix n) (c : R) :
    levelPeriodAction (N := N) (R := R) hw hnu (single (TraceFormulaMatrixModule.mk A) c) =
      c • levelMatrixRep N R w A.1 (by rwa [A.2]) :=
  linearLift_single _ _ A c

variable [NeZero N]

theorem levelPeriodAction_ofMulAction (hw : Even w) (hnu : IsUnit ((n : ℤ) : ZMod N))
    (g : SL(2, ℤ)) (ξ : R[TraceFormulaMatrixModule n]) :
    levelPeriodAction (N := N) (R := R) hw hnu
        (Representation.ofMulAction R SL(2, ℤ) (TraceFormulaMatrixModule n) g ξ) =
      levelPeriodAction (N := N) (R := R) hw hnu ξ * levelSLRep N R w g := by
  induction ξ using MonoidAlgebra.induction_linear with
  | zero => simp
  | add ξ ζ hξ hζ => simp [map_add, add_mul, hξ, hζ]
  | single x c =>
    induction x using TraceFormulaMatrixModule.induction with | h A =>
    rw [Representation.ofMulAction_single, smul_mk, levelPeriodAction_single_mk,
      levelPeriodAction_single_mk, smul_mul_assoc]
    congr 1
    exact levelMatrixRep_mul (g : Matrix (Fin 2) (Fin 2) ℤ) A.1 _ _

theorem levelPeriodAction_ofMulAction_op (hw : Even w) (hnu : IsUnit ((n : ℤ) : ZMod N))
    (g : SL(2, ℤ)) (ξ : R[TraceFormulaMatrixModule n]) :
    levelPeriodAction (N := N) (R := R) hw hnu
        (Representation.ofMulAction R PSL(2, ℤ)ᵐᵒᵖ (TraceFormulaMatrixModule n)
          (op (g : PSL(2, ℤ))) ξ) =
      levelSLRep N R w g * levelPeriodAction (N := N) (R := R) hw hnu ξ := by
  induction ξ using MonoidAlgebra.induction_linear with
  | zero => simp
  | add ξ ζ hξ hζ => simp [map_add, mul_add, hξ, hζ]
  | single x c =>
    induction x using TraceFormulaMatrixModule.induction with | h A =>
    rw [Representation.ofMulAction_single, op_smul_mk, levelPeriodAction_single_mk,
      levelPeriodAction_single_mk, mul_smul_comm]
    congr 1
    have hval : (traceFormulaMatrixRight g⁻¹ A).1 = A.1 * (g : Matrix (Fin 2) (Fin 2) ℤ) := by
      simp [val_traceFormulaMatrixRight]
    exact (levelMatrixRep_congr hval _ _).trans
      (levelMatrixRep_mul A.1 (g : Matrix (Fin 2) (Fin 2) ℤ) _ _)

theorem levelPeriodAction_mem_ker_S (hw : Even w)
    (hnu : IsUnit ((n : ℤ) : ZMod N)) {ξ : R[TraceFormulaMatrixModule n]}
    (hξ : ExchangeRelations R n ξ) {F : InducedBinaryForms N R w}
    (hF : F ∈ LinearMap.ker
      (1 + levelSLRep N R w (T * S) + levelSLRep N R w (T * S) ^ 2)) :
    levelPeriodAction hw hnu ξ F ∈ LinearMap.ker (1 + levelSLRep N R w S) := by
  have hU : F + levelSLRep N R w (T * S) F +
      levelSLRep N R w (T * S) (levelSLRep N R w (T * S) F) = 0 := by simpa [pow_two] using hF
  obtain ⟨θ, hθ⟩ := hξ.one_add_S
  have h := congrArg (fun ζ ↦ levelPeriodAction (N := N) (R := R) hw hnu ζ F) hθ
  simp only [LinearMap.add_apply, one_apply_eq_self, pow_two, mul_apply_eq_comp, map_add,
    levelPeriodAction_ofMulAction, levelPeriodAction_ofMulAction_op] at h
  rw [← map_add, ← map_add, hU, map_zero] at h
  simpa using h.symm

theorem levelPeriodAction_mem_ker_U (hw : Even w)
    (hnu : IsUnit ((n : ℤ) : ZMod N)) {ξ : R[TraceFormulaMatrixModule n]}
    (hξ : ExchangeRelations R n ξ) {F : InducedBinaryForms N R w}
    (hF : F ∈ LinearMap.ker (1 + levelSLRep N R w S)) :
    levelPeriodAction hw hnu ξ F ∈
      LinearMap.ker (1 + levelSLRep N R w (T * S) + levelSLRep N R w (T * S) ^ 2) := by
  have hS : F + levelSLRep N R w S F = 0 := by simpa using hF
  obtain ⟨θ, hθ⟩ := hξ.one_add_U_add_U_sq
  have hU : ((T * S : SL(2, ℤ)) : PSL(2, ℤ)) = (T : PSL(2, ℤ)) * S := QuotientGroup.mk_mul _ _ _
  rw [← hU] at hθ
  have h := congrArg (fun ζ ↦ levelPeriodAction (N := N) (R := R) hw hnu ζ F) hθ
  simp only [LinearMap.add_apply, one_apply_eq_self, pow_two, mul_apply_eq_comp, map_add,
    levelPeriodAction_ofMulAction, levelPeriodAction_ofMulAction_op] at h
  rw [← map_add, hS, map_zero] at h
  simpa [pow_two] using h.symm

theorem levelPeriodAction_mem_LevelPeriodPolynomials (hw : Even w)
    (hnu : IsUnit ((n : ℤ) : ZMod N)) {ξ : R[TraceFormulaMatrixModule n]}
    (hξ : ExchangeRelations R n ξ) {F : InducedBinaryForms N R w}
    (hF : F ∈ LevelPeriodPolynomials N R w) :
    levelPeriodAction hw hnu ξ F ∈ LevelPeriodPolynomials N R w :=
  ⟨levelPeriodAction_mem_ker_S hw hnu hξ hF.2, levelPeriodAction_mem_ker_U hw hnu hξ hF.1⟩

/-- Restriction of `levelPeriodAction hw hnu ξ` to `LevelPeriodPolynomials N R w`. -/
@[expose]
def levelPeriodActionRestrict (hw : Even w)
    (hnu : IsUnit ((n : ℤ) : ZMod N)) {ξ : R[TraceFormulaMatrixModule n]}
    (hξ : ExchangeRelations R n ξ) :
    Module.End R (LevelPeriodPolynomials N R w) :=
  (levelPeriodAction hw hnu ξ).restrict fun _ hF ↦
    levelPeriodAction_mem_LevelPeriodPolynomials hw hnu hξ hF

end LevelAction

section LevelTrace

variable {N : ℕ} [NeZero N] {K : Type*} [Field K] [CharZero K] {n : ℤ} {w : ℕ}

theorem trace_levelPeriodActionRestrict_eq_trace (hw : Even w) (hw₀ : w ≠ 0)
    (hnu : IsUnit ((n : ℤ) : ZMod N)) {ξ : K[TraceFormulaMatrixModule n]}
    (hξ : ExchangeRelations K n ξ) :
    LinearMap.trace K (LevelPeriodPolynomials N K w) (levelPeriodActionRestrict hw hnu hξ) =
      LinearMap.trace K (InducedBinaryForms N K w) (levelPeriodAction hw hnu ξ) :=
  LinearMap.trace_restrict_inf_eq_trace
    (codisjoint_level_ker_S_ker_U (N := N) (K := K) hw hw₀)
    (fun _ ↦ levelPeriodAction_mem_ker_U hw hnu hξ)
    (fun _ ↦ levelPeriodAction_mem_ker_S hw hnu hξ)

omit [CharZero K] in
theorem trace_levelPeriodAction_popaZagierElement_eq_sum_trace_fibres (hn : n ≠ 0)
    (hnu : IsUnit ((n : ℤ) : ZMod N)) (w : ℕ) (hw : Even w) :
    LinearMap.trace K (InducedBinaryForms N K w)
        (levelPeriodAction hw hnu (popaZagierElement K n)) =
      (12 : K)⁻¹ * ∑ t ∈ Finset.Icc (-4 * n) (4 * n),
        (↑(∑ᶠ A : traceDetFiber (Fin 2) t n,
            PopaZagier.weight A.1 *
              (projLineQuadZeros N (BinaryQuadraticForm.ofMatrix A.1) : ℤ)) : K) *
          (dickson 2 (n : K) w).eval (t : K) := by
  classical
  let s := (FixedDetMatrices.finite_setOf_abs_le (m := Fin 2) n (2 * n)).toFinset
  have hsK (A : TraceFormulaMatrix n) (hA : (PopaZagier.weight A.1 : K) ≠ 0) : A ∈ s := by
    simpa [s] using abs_le_of_intCast_ne_zero (fun _ ↦ id) A hA
  have hsZ (A : TraceFormulaMatrix n) (hA : PopaZagier.weight A.1 ≠ 0) : A ∈ s := by
    simpa [s, A.2] using PopaZagier.abs_le_of_weight_ne_zero hA
  have htrace (A : TraceFormulaMatrix n) (hA : A ∈ s) :
      A.1.trace ∈ Finset.Icc (-4 * n) (4 * n) := by
    have hbound : ∀ i j, |A.1 i j| ≤ 2 * n := by simpa [s] using hA
    have h0 := abs_le.mp (hbound 0 0)
    have h1 := abs_le.mp (hbound 1 1)
    have ht : -4 * n ≤ A.1 0 0 + A.1 1 1 ∧ A.1 0 0 + A.1 1 1 ≤ 4 * n := by omega
    simpa only [Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply, Finset.mem_Icc] using ht
  have hfibre (t : ℤ) :
      (∑ᶠ A : traceDetFiber (Fin 2) t n,
        PopaZagier.weight A.1 * (projLineQuadZeros N (BinaryQuadraticForm.ofMatrix A.1) : ℤ)) =
      ∑ A ∈ s with A.1.trace = t,
        PopaZagier.weight A.1 * (projLineQuadZeros N (BinaryQuadraticForm.ofMatrix A.1) : ℤ) := by
    let e : {A : TraceFormulaMatrix n // A.1.trace = t} ≃ traceDetFiber (Fin 2) t n :=
      { toFun A := ⟨A.1.1, mem_traceDetFiber.mpr ⟨A.2, A.1.2⟩⟩
        invFun A := ⟨⟨A.1, (mem_traceDetFiber.mp A.2).2⟩, (mem_traceDetFiber.mp A.2).1⟩ }
    calc
      _ = ∑ᶠ A : {A : TraceFormulaMatrix n // A.1.trace = t},
            PopaZagier.weight A.1.1 *
              (projLineQuadZeros N (BinaryQuadraticForm.ofMatrix A.1.1) : ℤ) :=
          (finsum_comp_equiv e).symm
      _ = ∑ᶠ A ∈ {A : TraceFormulaMatrix n | A.1.trace = t},
            PopaZagier.weight A.1 *
              (projLineQuadZeros N (BinaryQuadraticForm.ofMatrix A.1) : ℤ) :=
          finsum_subtype_eq_finsum_cond
            (f := fun A : TraceFormulaMatrix n ↦
              PopaZagier.weight A.1 *
                (projLineQuadZeros N (BinaryQuadraticForm.ofMatrix A.1) : ℤ))
            (fun A ↦ A.1.trace = t)
      _ = _ := finsum_mem_eq_sum_of_subset _
          (fun A hA ↦ Finset.mem_filter.mpr
            ⟨hsZ A fun h0 ↦ hA.2 (by dsimp only; rw [h0, zero_mul]), hA.1⟩)
          (fun A hA ↦ (Finset.mem_filter.mp hA).2)
  rw [popaZagierElement_eq_inv_smul_ofWeight, ofWeight_eq_sum hn _ _ _ s hsK,
    map_smul, map_smul, smul_eq_mul]
  congr 1
  rw [map_sum, map_sum, ← Finset.sum_fiberwise_of_maps_to htrace]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [hfibre, Int.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun A hA ↦ ?_
  rw [levelPeriodAction_single_mk, map_smul, smul_eq_mul,
    trace_levelMatrixRep_eq_projLineQuadZeros_mul_dickson, A.2, (Finset.mem_filter.mp hA).2]
  push_cast; ring

theorem isUnit_odd_prime_zmod {N p : ℕ} (hN : N = 4 ∨ N = 8) (hp : p.Prime) (hp2 : p ≠ 2) :
    IsUnit (((p : ℤ) : ZMod N)) := by
  rcases hN with rfl | rfl
  · rw [Int.cast_natCast, ZMod.isUnit_iff_coprime]
    exact (((Nat.coprime_primes (by decide) hp).mpr hp2.symm).pow_left 2).symm
  · rw [Int.cast_natCast, ZMod.isUnit_iff_coprime]
    exact (((Nat.coprime_primes (by decide) hp).mpr hp2.symm).pow_left 3).symm

private lemma trace_popaZagier_prime_eval {c p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hw : Even w) (hw₀ : w ≠ 0) (hnu : IsUnit (((p : ℤ) : ZMod N)))
    (hupper : ∑ᶠ M : traceDetFiber (Fin 2) ((p : ℤ) + 1) (p : ℤ),
        PopaZagier.weight M.1 * (projLineQuadZeros N (BinaryQuadraticForm.ofMatrix M.1) : ℤ) =
      12 * (c : ℤ) * ((p : ℤ) - 1)) :
    LinearMap.trace K (LevelPeriodPolynomials N K w)
        (levelPeriodActionRestrict hw hnu (exchangeRelations_popaZagierElement K (p : ℤ))) =
      (c : K) * ((p : K) ^ (w + 1) - 1) -
        ∑ t ∈ (Finset.Icc (-(p : ℤ)) (p : ℤ)).filter (fun t ↦ t ^ 2 < 4 * (p : ℤ)),
          (levelHurwitzClassNumber N (4 * (p : ℤ) - t ^ 2).toNat : K) *
            (dickson 2 (p : K) w).eval (t : K) := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hpZ_ne : (p : ℤ) ≠ 0 := by positivity
  rw [trace_levelPeriodActionRestrict_eq_trace hw hw₀ hnu
      (exchangeRelations_popaZagierElement K (p : ℤ)),
    trace_levelPeriodAction_popaZagierElement_eq_sum_trace_fibres hpZ_ne hnu w hw]
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc (-4 * (p : ℤ)) (4 * (p : ℤ)))
    (fun t : ℤ ↦ t ^ 2 < 4 * (p : ℤ)), mul_add]
  have hnonell : (12 : K)⁻¹ *
      ∑ t ∈ (Finset.Icc (-4 * (p : ℤ)) (4 * (p : ℤ))).filter (fun t : ℤ ↦ ¬ t ^ 2 < 4 * (p : ℤ)),
        (↑(∑ᶠ A : traceDetFiber (Fin 2) t (p : ℤ),
            PopaZagier.weight A.1 *
              (projLineQuadZeros N (BinaryQuadraticForm.ofMatrix A.1) : ℤ)) : K) *
          (dickson 2 ((p : ℤ) : K) w).eval (t : K) =
      (c : K) * ((p : K) ^ (w + 1) - 1) := by
    rw [Finset.sum_eq_single ((p : ℤ) + 1)]
    · rw [hupper]
      have hdick := Polynomial.dickson_two_eval_add_mul_sub
        (x := (p : K)) (y := 1) (a := (p : K)) (mul_one (p : K)) w
      have h12_ne : (12 : K) ≠ 0 := by norm_num
      push_cast at hdick ⊢
      rw [one_pow] at hdick
      field_simp [h12_ne]
      linear_combination (c : K) * hdick
    · intro t ht hne
      rw [Finset.mem_filter] at ht
      rw [finsum_weight_mul_projLineQuadZeros_prime_eq_zero_of_ne hp hp2
        (by omega) hne, Int.cast_zero, zero_mul]
    · intro hmem
      exfalso; apply hmem
      rw [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨by omega, by omega⟩, by nlinarith⟩
  have hfilt_eq :
      (Finset.Icc (-4 * (p : ℤ)) (4 * (p : ℤ))).filter (fun t : ℤ ↦ t ^ 2 < 4 * (p : ℤ)) =
        (Finset.Icc (-(p : ℤ)) (p : ℤ)).filter (fun t : ℤ ↦ t ^ 2 < 4 * (p : ℤ)) := by
    ext t
    rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Icc]
    refine ⟨fun ⟨_, ht2⟩ ↦ ⟨⟨?_, ?_⟩, ht2⟩, fun ⟨⟨h1, h2⟩, ht2⟩ ↦ ⟨⟨by omega, by omega⟩, ht2⟩⟩ <;>
      nlinarith
  have hell : (12 : K)⁻¹ *
      ∑ t ∈ (Finset.Icc (-4 * (p : ℤ)) (4 * (p : ℤ))).filter (fun t : ℤ ↦ t ^ 2 < 4 * (p : ℤ)),
        (↑(∑ᶠ A : traceDetFiber (Fin 2) t (p : ℤ),
            PopaZagier.weight A.1 *
              (projLineQuadZeros N (BinaryQuadraticForm.ofMatrix A.1) : ℤ)) : K) *
          (dickson 2 ((p : ℤ) : K) w).eval (t : K) =
      -∑ t ∈ (Finset.Icc (-(p : ℤ)) (p : ℤ)).filter (fun t : ℤ ↦ t ^ 2 < 4 * (p : ℤ)),
        (levelHurwitzClassNumber N (4 * (p : ℤ) - t ^ 2).toNat : K) *
          (dickson 2 (p : K) w).eval (t : K) := by
    rw [hfilt_eq, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    rw [Finset.mem_filter] at ht
    set D : ℕ := (4 * (p : ℤ) - t ^ 2).toNat
    have hD_pos : 0 < D := by dsimp [D]; omega
    let _ : NeZero D := ⟨hD_pos.ne'⟩
    have hD_eq : t ^ 2 - 4 * (p : ℤ) = -(D : ℤ) := by dsimp [D]; omega
    have hQ :=
      finsum_weight_mul_projLineQuadZeros_eq_neg_twelve_mul_levelHurwitzClassNumber
        (N := N) hD_eq
    have hK := congrArg (Rat.cast : ℚ → K) hQ
    rw [Rat.cast_intCast, Rat.cast_mul, Rat.cast_neg, Rat.cast_ofNat] at hK
    rw [hK, Int.cast_natCast]
    have h12 : (12 : K) ≠ 0 := by norm_num
    field_simp [h12]
  rw [hnonell, hell]; ring

/-- **Pașol–Popa trace at level `4`**: for an odd prime `p` and positive even `w`, the trace of
`popaZagierElement K p` on `LevelPeriodPolynomials 4 K w` equals
`3 (p^(w+1) - 1) - ∑_{t² < 4p} H_4^*(4p - t²) P_{w+2}(t, p)`. -/
theorem trace_popaZagierElement_LevelPeriodPolynomials_four {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hw : Even w) (hw₀ : w ≠ 0) :
    LinearMap.trace K (LevelPeriodPolynomials 4 K w)
        (levelPeriodActionRestrict hw (isUnit_odd_prime_zmod (Or.inl rfl) hp hp2)
          (exchangeRelations_popaZagierElement K (p : ℤ))) =
      3 * ((p : K) ^ (w + 1) - 1) -
        ∑ t ∈ (Finset.Icc (-(p : ℤ)) (p : ℤ)).filter (fun t ↦ t ^ 2 < 4 * (p : ℤ)),
          (levelHurwitzClassNumber 4 (4 * (p : ℤ) - t ^ 2).toNat : K) *
            (dickson 2 (p : K) w).eval (t : K) := by
  have hup := finsum_weight_mul_projLineQuadZeros_four_prime_succ hp hp2
  exact trace_popaZagier_prime_eval (N := 4) (c := 3) hp hp2 hw hw₀
    (isUnit_odd_prime_zmod (Or.inl rfl) hp hp2) (by linear_combination hup)

/-- **Pașol–Popa trace at level `8`**: for an odd prime `p` and positive even `w`, the trace of
`popaZagierElement K p` on `LevelPeriodPolynomials 8 K w` equals
`4 (p^(w+1) - 1) - ∑_{t² < 4p} H_8^*(4p - t²) P_{w+2}(t, p)`. -/
theorem trace_popaZagierElement_LevelPeriodPolynomials_eight {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hw : Even w) (hw₀ : w ≠ 0) :
    LinearMap.trace K (LevelPeriodPolynomials 8 K w)
        (levelPeriodActionRestrict hw (isUnit_odd_prime_zmod (Or.inr rfl) hp hp2)
          (exchangeRelations_popaZagierElement K (p : ℤ))) =
      4 * ((p : K) ^ (w + 1) - 1) -
        ∑ t ∈ (Finset.Icc (-(p : ℤ)) (p : ℤ)).filter (fun t ↦ t ^ 2 < 4 * (p : ℤ)),
          (levelHurwitzClassNumber 8 (4 * (p : ℤ) - t ^ 2).toNat : K) *
            (dickson 2 (p : K) w).eval (t : K) := by
  have hup := finsum_weight_mul_projLineQuadZeros_eight_prime_succ hp hp2
  exact trace_popaZagier_prime_eval (N := 8) (c := 4) hp hp2 hw hw₀
    (isUnit_odd_prime_zmod (Or.inr rfl) hp hp2) (by linear_combination hup)

end LevelTrace

end ModularForm
