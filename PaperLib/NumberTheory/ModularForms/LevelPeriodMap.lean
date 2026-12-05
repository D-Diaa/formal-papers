module

public import PaperLib.NumberTheory.ModularForms.EtaQuotient
public import PaperLib.NumberTheory.ModularForms.EtaQuotientCusp
public import PaperLib.NumberTheory.ModularForms.PasolPopaTrace
public import TauCeti.NumberTheory.HeckeRing.GL2.Gamma0.Diagonal.Composite
public import TauCeti.NumberTheory.ModularForms.HeckeSlash.Nebentypus.Prime.Basic
public import TauCeti.NumberTheory.ModularForms.LevelOne.PeriodPolynomial.LValue
public import TauCeti.NumberTheory.ModularForms.LevelOne.TraceFormula.HeckeSymbol
public import TauCeti.NumberTheory.ModularForms.LevelOne.TraceFormula.Parity
public import TauCeti.NumberTheory.ModularForms.ModularSymbols.Manin
public import TauCeti.NumberTheory.ModularForms.SturmBound
public import TauCeti.NumberTheory.ModularForms.TrivialNebentypus

import TauCeti.NumberTheory.Modular.Relations

/-!
# Induced Period Polynomials and Eta-Quotient Bases on `Γ₀(4)` and `Γ₀(8)`

This module constructs the induced period-polynomial maps `r_f`, `r_f^+`, and `r_f^-` for
cusp forms on `Γ₀(N)`, proves their Hecke equivariance under solutions of Popa and Zagier's period
relation at primes `p ∤ N`, constructs the linearly independent boundary period-polynomial families
`{B_{N, e}}_{e ∣ N}` with eigenvalue `1 + p^(w + 1)` at levels `4` and `8`, and builds explicit
unitriangular eta-quotient cusp-form families giving `dim S_k(Γ₀(4)) ≥ w / 2 - 1` and
`dim S_k(Γ₀(8)) ≥ w - 1`.
-/

public noncomputable section

open Complex CongruenceSubgroup HeckeRing.GL2 Matrix Matrix.SpecialLinearGroup ModularGroup Module
  MonoidAlgebra MulOpposite MvPolynomial OnePoint Polynomial Representation TauCeti
  TauCeti.ModularSymbols TauCeti.TraceFormulaMatrixModule
open FixedDetMatrices (toGL toGL_smul)
open _root_.UpperHalfPlane hiding I
open PaperLib.ModularForm
open scoped ArithmeticFunction.sigma MatrixGroups ModularForm Pointwise Real

namespace ModularForm


section LevelPeriodMap

@[simp] private lemma admissiblePair_smul_fst {N : ℕ} (u : (ZMod N)ˣ) (v : AdmissiblePair N) :
    (u • v).1.1 = (u : ZMod N) * v.1.1 := rfl

@[simp] private lemma admissiblePair_smul_snd {N : ℕ} (u : (ZMod N)ˣ) (v : AdmissiblePair N) :
    (u • v).1.2 = (u : ZMod N) * v.1.2 := rfl

private lemma levelSLRep_eq {N w : ℕ} [NeZero N] {R : Type*} [CommRing R] (g : SL(2, ℤ)) :
    levelSLRep N R w g = levelMatrixRep N R w (g : Matrix (Fin 2) (Fin 2) ℤ)
      (by rw [Matrix.SpecialLinearGroup.det_coe]; simp) := rfl

private lemma levelParityAction_eq {N w : ℕ} [NeZero N] (R : Type*) [CommRing R] :
    levelParityAction N R w = levelMatrixRep N R w !![-1, 0; 0, 1]
      (by rw [Matrix.det_fin_two_of]; norm_num) := rfl


private def rawLevelManinSymbol (N w : ℕ) (g : SL(2, ℤ)) :
    homogeneousSubmodule (Fin 2) ℂ w →ₗ[ℂ] ModularSymbols ℂ (Gamma0 N) w :=
  maninSymbol (Gamma0 N) g ∘ₗ binaryFormAdjugateRep ℂ w (g : Matrix (Fin 2) (Fin 2) ℤ)

private lemma adjugate_mul_self_sl2 (g : SL(2, ℤ)) :
    (g : Matrix (Fin 2) (Fin 2) ℤ).adjugate * (g : Matrix (Fin 2) (Fin 2) ℤ) = 1 := by
  rw [Matrix.adjugate_mul, g.det_coe, one_smul]

private lemma rawLevelManinSymbol_mul_left_of_mem {N w : ℕ} {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 N)
    (g : SL(2, ℤ)) :
    rawLevelManinSymbol N w (γ * g) = rawLevelManinSymbol N w g := by
  ext P
  simp only [rawLevelManinSymbol, LinearMap.comp_apply, Matrix.SpecialLinearGroup.coe_mul,
    map_mul, mul_apply_eq_comp]
  rw [maninSymbol_mul_of_mem (Gamma0 N) hγ g, binaryFormAdjugateRep_apply,
    ← binaryFormRep_op_mul_apply, adjugate_mul_self_sl2 γ, op_one, map_one, one_apply_eq_self]

private lemma rawLevelManinSymbol_eq_of_sl2BottomRowProj_eq {N w : ℕ} {g₁ g₂ : SL(2, ℤ)}
    (h : sl2BottomRowProj (N := N) g₁ = sl2BottomRowProj g₂) :
    rawLevelManinSymbol N w g₁ = rawLevelManinSymbol N w g₂ := by
  have hγ : g₁ * g₂⁻¹ ∈ Gamma0 N := (sl2BottomRowProj_eq_iff g₁ g₂).mp h
  have hg₁ : g₁ = (g₁ * g₂⁻¹) * g₂ := by group
  rw [hg₁, rawLevelManinSymbol_mul_left_of_mem hγ g₂]

/-- Level-`N` Manin symbol map attached to `L ∈ ProjLineZMod N`, sending `P` to
`{g∞, g0} ⊗ (P ∣ adj g)` for any `g ∈ SL(2, ℤ)` with bottom row projecting to `L`. -/
@[nolint unusedArguments]
def levelManinSymbol (N w : ℕ) [NeZero N] (L : ProjLineZMod N) :
    homogeneousSubmodule (Fin 2) ℂ w →ₗ[ℂ] ModularSymbols ℂ (Gamma0 N) w :=
  rawLevelManinSymbol N w (sl2BottomRowProj_surjective N L).choose

private lemma levelManinSymbol_sl2BottomRowProj' (N w : ℕ) [NeZero N] (g : SL(2, ℤ)) :
    levelManinSymbol N w (sl2BottomRowProj g) = rawLevelManinSymbol N w g :=
  rawLevelManinSymbol_eq_of_sl2BottomRowProj_eq
    (sl2BottomRowProj_surjective N (sl2BottomRowProj g)).choose_spec

@[simp]
theorem levelManinSymbol_sl2BottomRowProj (N w : ℕ) [NeZero N] (g : SL(2, ℤ)) :
    levelManinSymbol N w (sl2BottomRowProj g) =
      maninSymbol (Gamma0 N) g ∘ₗ binaryFormAdjugateRep ℂ w (g : Matrix (Fin 2) (Fin 2) ℤ) :=
  levelManinSymbol_sl2BottomRowProj' N w g

private lemma levelManinSymbol_mulGL_comp_adj {N w : ℕ} [NeZero N] (g h : SL(2, ℤ)) :
    levelManinSymbol N w
      ((sl2BottomRowProj (N := N) g).mulGL
        (intMatToGL (h : Matrix (Fin 2) (Fin 2) ℤ).adjugate
          (by rw [det_adjugate_fin_two_int, Matrix.SpecialLinearGroup.det_coe]; simp))) ∘ₗ
      binaryFormAdjugateRep ℂ w (h : Matrix (Fin 2) (Fin 2) ℤ) =
    maninSymbol (Gamma0 N) (g * h⁻¹) ∘ₗ
      binaryFormAdjugateRep ℂ w (g : Matrix (Fin 2) (Fin 2) ℤ) := by
  rw [sl2BottomRowProj_mul_inv, levelManinSymbol_sl2BottomRowProj', rawLevelManinSymbol,
    LinearMap.comp_assoc, ← Module.End.mul_eq_comp, ← map_mul,
    ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel_right]

/-- Induced binary form attached to a `ℂ`-linear functional on `ModularSymbols ℂ (Gamma0 N) w`. -/
def levelPeriodForm (N w : ℕ) [NeZero N] (φ : ModularSymbols ℂ (Gamma0 N) w →ₗ[ℂ] ℂ) :
    InducedBinaryForms N ℂ w :=
  fun L ↦ binaryFormDual ℂ w (φ ∘ₗ levelManinSymbol N w L)

private lemma S_inv_eq_neg_S : (S⁻¹ : SL(2, ℤ)) = -S := by
  have hS : S * S = (-1 : SL(2, ℤ)) := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  exact inv_eq_of_mul_eq_one_right (by rw [mul_neg, hS, neg_neg])

private lemma U_inv_eq_neg_U_sq : ((T * S)⁻¹ : SL(2, ℤ)) = -((T * S) ^ 2) :=
  inv_eq_of_mul_eq_one_right <| by
    rw [mul_neg, ← pow_succ', show 2 + 1 = 3 from rfl, ModularGroup.T_mul_S_pow_three, neg_neg]

private lemma U_sq_inv_eq_neg_U : (((T * S) ^ 2)⁻¹ : SL(2, ℤ)) = -(T * S) :=
  inv_eq_of_mul_eq_one_right <| by
    rw [mul_neg, ← pow_succ, show 2 + 1 = 3 from rfl, ModularGroup.T_mul_S_pow_three, neg_neg]

private lemma levelPeriodForm_mem_LevelPeriodPolynomials {N w : ℕ} [NeZero N]
    (φ : ModularSymbols ℂ (Gamma0 N) w →ₗ[ℂ] ℂ) :
    levelPeriodForm N w φ ∈ LevelPeriodPolynomials N ℂ w := by
  rw [mem_LevelPeriodPolynomials_iff]
  have hUU : levelSLRep N ℂ w (T * S) (levelSLRep N ℂ w (T * S) (levelPeriodForm N w φ)) =
      levelSLRep N ℂ w ((T * S) ^ 2) (levelPeriodForm N w φ) := by
    rw [← mul_apply_eq_comp, ← levelSLRep_mul, ← pow_two]
  rw [hUU]
  constructor
  · ext1 L
    obtain ⟨g, rfl⟩ := sl2BottomRowProj_surjective N L
    simp only [Pi.add_apply, Pi.zero_apply, levelPeriodForm, levelSLRep_eq, levelMatrixRep_apply,
      binaryFormRep_binaryFormDual, LinearMap.comp_assoc, levelManinSymbol_mulGL_comp_adj,
      levelManinSymbol_sl2BottomRowProj, ← map_add]
    have hrel : maninSymbol (Gamma0 N) g + maninSymbol (Gamma0 N) (g * S⁻¹) =
        (0 : homogeneousSubmodule (Fin 2) ℂ w →ₗ[ℂ] ModularSymbols ℂ (Gamma0 N) w) := by
      rw [S_inv_eq_neg_S, mul_neg, maninSymbol_neg, maninSymbol_mul_S, add_neg_cancel]
    rw [← LinearMap.comp_add, ← LinearMap.add_comp, hrel]
    simp
  · ext1 L
    obtain ⟨g, rfl⟩ := sl2BottomRowProj_surjective N L
    simp only [Pi.add_apply, Pi.zero_apply, levelPeriodForm, levelSLRep_eq, levelMatrixRep_apply,
      binaryFormRep_binaryFormDual, LinearMap.comp_assoc, levelManinSymbol_mulGL_comp_adj,
      levelManinSymbol_sl2BottomRowProj, ← map_add]
    have hrel : maninSymbol (Gamma0 N) g + maninSymbol (Gamma0 N) (g * (T * S)⁻¹) +
        maninSymbol (Gamma0 N) (g * ((T * S) ^ 2)⁻¹) =
        (0 : homogeneousSubmodule (Fin 2) ℂ w →ₗ[ℂ] ModularSymbols ℂ (Gamma0 N) w) := by
      rw [U_inv_eq_neg_U_sq, U_sq_inv_eq_neg_U, mul_neg, mul_neg, maninSymbol_neg,
        maninSymbol_neg, add_right_comm, maninSymbol_add_mul_T_mul_S_add_mul_T_mul_S_sq]
    rw [← LinearMap.comp_add, ← LinearMap.comp_add, ← LinearMap.add_comp, ← LinearMap.add_comp,
      hrel]
    simp

/-- Induced period-polynomial map `f ↦ r_f` from `S_k(Γ₀(N))` into `LevelPeriodPolynomials N ℂ w`
for `k = w + 2`. -/
def levelPeriodPolynomial {N w : ℕ} [NeZero N] {k : ℤ} (hk : k = w + 2) :
    CuspForm ((Gamma0 N).map (mapGL ℝ)) k →ₗ[ℂ] LevelPeriodPolynomials N ℂ w where
  toFun f := ⟨levelPeriodForm N w (periodMap ℂ (Gamma0 N) hk f),
    levelPeriodForm_mem_LevelPeriodPolynomials _⟩
  map_add' f g := Subtype.ext <| funext fun L ↦ by
    simp [levelPeriodForm, map_add, LinearMap.add_comp]
  map_smul' c f := Subtype.ext <| funext fun L ↦ by
    simp [levelPeriodForm, LinearMap.smul_comp]

/-- Even induced period-polynomial map `f ↦ r_f^+` into `EvenLevelPeriodPolynomials N ℂ w`. -/
def evenLevelPeriodPolynomial {N w : ℕ} [NeZero N] {k : ℤ} (hk : k = w + 2) (hw : Even w) :
    CuspForm ((Gamma0 N).map (mapGL ℝ)) k →ₗ[ℂ] EvenLevelPeriodPolynomials N ℂ w where
  toFun f :=
    ⟨(2 : ℂ)⁻¹ • ((levelPeriodPolynomial hk f).1 +
        levelParityAction N ℂ w (levelPeriodPolynomial hk f).1), by
      rw [mem_EvenLevelPeriodPolynomials_iff]
      have hW := (levelPeriodPolynomial hk f).2
      have hεW := mem_LevelPeriodPolynomials_parity hw hW
      have hεε : levelParityAction N ℂ w
          (levelParityAction N ℂ w (levelPeriodPolynomial hk f).1) =
          (levelPeriodPolynomial hk f).1 :=
        congrArg (fun M : Module.End ℂ _ ↦ M _) (levelParity_sq (N := N) (K := ℂ) w)
      refine ⟨Submodule.smul_mem _ _ (Submodule.add_mem _ hW hεW), ?_⟩
      rw [_root_.map_smul, map_add, hεε, add_comm]⟩
  map_add' f g := Subtype.ext <| by simp [map_add, smul_add]; abel
  map_smul' c f := Subtype.ext <| by simp [_root_.map_smul, smul_add, smul_comm (2 : ℂ)⁻¹ c]

/-- Odd induced period-polynomial map `f ↦ r_f^-` into `OddLevelPeriodPolynomials N ℂ w`. -/
def oddLevelPeriodPolynomial {N w : ℕ} [NeZero N] {k : ℤ} (hk : k = w + 2) (hw : Even w) :
    CuspForm ((Gamma0 N).map (mapGL ℝ)) k →ₗ[ℂ] OddLevelPeriodPolynomials N ℂ w where
  toFun f :=
    ⟨(2 : ℂ)⁻¹ • ((levelPeriodPolynomial hk f).1 -
        levelParityAction N ℂ w (levelPeriodPolynomial hk f).1), by
      rw [mem_OddLevelPeriodPolynomials_iff]
      have hW := (levelPeriodPolynomial hk f).2
      have hεW := mem_LevelPeriodPolynomials_parity hw hW
      have hεε : levelParityAction N ℂ w
          (levelParityAction N ℂ w (levelPeriodPolynomial hk f).1) =
          (levelPeriodPolynomial hk f).1 :=
        congrArg (fun M : Module.End ℂ _ ↦ M _) (levelParity_sq (N := N) (K := ℂ) w)
      refine ⟨Submodule.smul_mem _ _ (Submodule.sub_mem _ hW hεW), ?_⟩
      rw [_root_.map_smul, map_sub, hεε, ← smul_neg, neg_sub]⟩
  map_add' f g := Subtype.ext <| by simp [map_add, smul_sub]; abel
  map_smul' c f := Subtype.ext <| by simp [_root_.map_smul, smul_sub, smul_comm (2 : ℂ)⁻¹ c]

private lemma sl2BottomRowProj_one_mulGL_parity {N : ℕ} :
    (sl2BottomRowProj (N := N) 1).mulGL
      (intMatToGL (!![-1, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ).adjugate
        (by rw [det_adjugate_fin_two_int]; simp)) =
      sl2BottomRowProj 1 := by
  rw [sl2BottomRowProj_def, ProjLineZMod.mulGL_mk]
  refine ProjLineZMod.mk_eq_mk_iff.mpr ⟨-1, Subtype.ext (Prod.ext ?_ ?_)⟩ <;>
    simp [AdmissiblePair.mulGL_fst, AdmissiblePair.mulGL_snd, Matrix.adjugate_fin_two]

private lemma repr_levelPeriodPolynomial_one {N w : ℕ} [NeZero N] {k : ℤ} (hk : k = w + 2)
    (f : CuspForm ((Gamma0 N).map (mapGL ℝ)) k) (j : Fin (w + 1)) :
    (binaryFormMonomialBasis ℂ w).repr
        ((levelPeriodPolynomial hk f).1 (sl2BottomRowProj 1)) j =
      (-1) ^ (w - j : ℕ) * (w.choose j : ℂ) * I ^ (w - j + 1 : ℕ) *
        ModularForm.Λ (by omega) f ((w - j : ℕ) + 1) := by
  have h1 : levelManinSymbol N w (sl2BottomRowProj 1) =
      symbol (Gamma0 N) ∞ ((0 : ℚ) : OnePoint ℚ) := by
    rw [levelManinSymbol_sl2BottomRowProj]
    ext P
    rw [LinearMap.comp_apply, maninSymbol_apply, binaryFormAdjugateRep_apply,
      Matrix.SpecialLinearGroup.coe_one, Matrix.adjugate_one, op_one,
      (binaryFormRep ℂ w).map_one, one_apply_eq_self]
    simp only [map_one, _root_.one_smul]
  have hsum : (levelPeriodPolynomial hk f).1 (sl2BottomRowProj 1) =
      ∑ i : Fin (w + 1),
        ((-1) ^ (w - i : ℕ) * (w.choose i : ℂ) * I ^ (w - i + 1 : ℕ) *
          ModularForm.Λ (by omega) f ((w - i : ℕ) + 1)) • binaryFormMonomialBasis ℂ w i := by
    change binaryFormDual ℂ w (periodMap ℂ (Gamma0 N) hk f ∘ₗ
      levelManinSymbol N w (sl2BottomRowProj 1)) = _
    rw [h1, binaryFormDual_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hint : periodIntegrand f (binaryFormMonomialBasis ℂ w (Fin.rev i)) =
        fun τ ↦ f τ * (τ : ℂ) ^ (w - i : ℕ) := by
      ext τ
      simp only [periodIntegrand_apply, coe_binaryFormMonomialBasis, Fin.val_rev]
      rw [show w + 1 - ((i : ℕ) + 1) = w - i by omega, Nat.sub_sub_self (by omega)]
      simp
    rw [LinearMap.comp_apply, periodMap_symbol, hint, cuspIntegral_mul_pow_zero_infty (by omega)]
    ring_nf
  rw [hsum, Module.Basis.repr_sum_self]

theorem L_eq_zero_of_evenLevelPeriodPolynomial_eq_zero {N w : ℕ} [NeZero N] {k : ℤ}
    (hk : k = w + 2) (hw : Even w) {f : CuspForm ((Gamma0 N).map (mapGL ℝ)) k}
    (hf : evenLevelPeriodPolynomial hk hw f = 0) {n : ℕ} (hn : n ≤ w) (hpar : Even (w - n)) :
    ModularForm.L (by omega) f (n + 1) = 0 := by
  let j : Fin (w + 1) := ⟨w - n, by omega⟩
  have hj_sub : w - (j : ℕ) = n := by dsimp [j]; omega
  have hval := congrArg (fun x : EvenLevelPeriodPolynomials N ℂ w ↦
    (binaryFormMonomialBasis ℂ w).repr (x.1 (sl2BottomRowProj 1)) j) hf
  simp only [ZeroMemClass.coe_zero, Pi.zero_apply, map_zero, Finsupp.zero_apply] at hval
  change (binaryFormMonomialBasis ℂ w).repr
    ((2 : ℂ)⁻¹ • ((levelPeriodPolynomial hk f).1 (sl2BottomRowProj 1) +
      (levelParityAction N ℂ w (levelPeriodPolynomial hk f).1) (sl2BottomRowProj 1))) j = 0 at hval
  rw [levelParityAction_eq, levelMatrixRep_apply, sl2BottomRowProj_one_mulGL_parity,
    _root_.map_smul, map_add, Finsupp.smul_apply, Finsupp.add_apply,
    binaryFormMonomialBasis_repr_binaryFormRep_parity, hpar.neg_one_pow, one_mul,
    smul_eq_mul, ← two_mul, ← mul_assoc, inv_mul_cancel₀ two_ne_zero,
    one_mul, repr_levelPeriodPolynomial_one, hj_sub, mul_eq_zero,
    ModularForm.Λ_natCast_add_one_eq_zero_iff] at hval
  refine hval.resolve_left ?_
  have hj_le : (j : ℕ) ≤ w := Nat.lt_succ_iff.mp j.2
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
    (Nat.cast_ne_zero.mpr (Nat.choose_pos hj_le).ne')) (pow_ne_zero _ I_ne_zero)

theorem L_eq_zero_of_oddLevelPeriodPolynomial_eq_zero {N w : ℕ} [NeZero N] {k : ℤ}
    (hk : k = w + 2) (hw : Even w) {f : CuspForm ((Gamma0 N).map (mapGL ℝ)) k}
    (hf : oddLevelPeriodPolynomial hk hw f = 0) {n : ℕ} (hn : n ≤ w) (hpar : Odd (w - n)) :
    ModularForm.L (by omega) f (n + 1) = 0 := by
  let j : Fin (w + 1) := ⟨w - n, by omega⟩
  have hj_sub : w - (j : ℕ) = n := by dsimp [j]; omega
  have hval := congrArg (fun x : OddLevelPeriodPolynomials N ℂ w ↦
    (binaryFormMonomialBasis ℂ w).repr (x.1 (sl2BottomRowProj 1)) j) hf
  simp only [ZeroMemClass.coe_zero, Pi.zero_apply, map_zero, Finsupp.zero_apply] at hval
  change (binaryFormMonomialBasis ℂ w).repr
    ((2 : ℂ)⁻¹ • ((levelPeriodPolynomial hk f).1 (sl2BottomRowProj 1) -
      (levelParityAction N ℂ w (levelPeriodPolynomial hk f).1) (sl2BottomRowProj 1))) j = 0 at hval
  rw [levelParityAction_eq, levelMatrixRep_apply, sl2BottomRowProj_one_mulGL_parity,
    _root_.map_smul, map_sub, Finsupp.smul_apply, Finsupp.sub_apply,
    binaryFormMonomialBasis_repr_binaryFormRep_parity, hpar.neg_one_pow, neg_one_mul,
    sub_neg_eq_add, smul_eq_mul, ← two_mul, ← mul_assoc,
    inv_mul_cancel₀ two_ne_zero, one_mul, repr_levelPeriodPolynomial_one, hj_sub,
    mul_eq_zero, ModularForm.Λ_natCast_add_one_eq_zero_iff] at hval
  refine hval.resolve_left ?_
  have hj_le : (j : ℕ) ≤ w := Nat.lt_succ_iff.mp j.2
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
    (Nat.cast_ne_zero.mpr (Nat.choose_pos hj_le).ne')) (pow_ne_zero _ I_ne_zero)

end LevelPeriodMap

/-! ### Section 2: Hecke Equivariance of Induced Period Polynomials -/

section HeckeEquivariance

@[nolint unusedArguments]
private def cuspLift {N : ℕ} [NeZero N] {n : ℤ} (hnu : IsUnit ((n : ℤ) : ZMod N))
    (L : ProjLineZMod N) (A : TraceFormulaMatrix n) : SL(2, ℤ) :=
  (sl2BottomRowProj_surjective N
    (L.mulGL (intMatToGL A.1.adjugate (by rw [det_adjugate_fin_two_int, A.2]; exact hnu)))).choose

private lemma sl2BottomRowProj_cuspLift {N : ℕ} [NeZero N] {n : ℤ}
    (hnu : IsUnit ((n : ℤ) : ZMod N)) (L : ProjLineZMod N) (A : TraceFormulaMatrix n) :
    sl2BottomRowProj (N := N) (cuspLift hnu L A) =
      L.mulGL (intMatToGL A.1.adjugate (by rw [det_adjugate_fin_two_int, A.2]; exact hnu)) :=
  (sl2BottomRowProj_surjective N _).choose_spec

private def levelCuspSymbol {N w : ℕ} [NeZero N] {n : ℤ} (hn : n ≠ 0)
    (hnu : IsUnit ((n : ℤ) : ZMod N)) (L : ProjLineZMod N) (A : TraceFormulaMatrix n) :
    homogeneousSubmodule (Fin 2) ℂ w →ₗ[ℂ] ModularSymbols ℂ (Gamma0 N) w :=
  symbol (Gamma0 N) (mapGL ℚ (cuspLift hnu L A) • ∞)
    (mapGL ℚ (cuspLift hnu L A) • toGL hn A • ((0 : ℚ) : OnePoint ℚ)) ∘ₗ
    binaryFormAdjugateRep ℂ w ((cuspLift hnu L A : Matrix (Fin 2) (Fin 2) ℤ) * A.1)

private lemma levelCuspSymbol_eq_of_sl2BottomRowProj {N w : ℕ} [NeZero N] {n : ℤ} (hn : n ≠ 0)
    (hnu : IsUnit ((n : ℤ) : ZMod N)) (L : ProjLineZMod N) (A : TraceFormulaMatrix n)
    (g' : SL(2, ℤ))
    (hg' : sl2BottomRowProj (N := N) g' =
      L.mulGL (intMatToGL A.1.adjugate (by rw [det_adjugate_fin_two_int, A.2]; exact hnu))) :
    levelCuspSymbol (w := w) hn hnu L A =
      symbol (Gamma0 N) (mapGL ℚ g' • ∞) (mapGL ℚ g' • toGL hn A • ((0 : ℚ) : OnePoint ℚ)) ∘ₗ
        binaryFormAdjugateRep ℂ w ((g' : Matrix (Fin 2) (Fin 2) ℤ) * A.1) := by
  dsimp only [levelCuspSymbol]
  set g₀ := cuspLift hnu L A
  have hg₀ : sl2BottomRowProj (N := N) g₀ =
      L.mulGL (intMatToGL A.1.adjugate (by rw [det_adjugate_fin_two_int, A.2]; exact hnu)) :=
    sl2BottomRowProj_cuspLift hnu L A
  have hγ : g₀ * g'⁻¹ ∈ Gamma0 N := (sl2BottomRowProj_eq_iff g₀ g').mp (hg₀.trans hg'.symm)
  set γ := g₀ * g'⁻¹
  have hg₀_eq : g₀ = γ * g' := by dsimp [γ]; group
  have hmat_eq : ((g₀ : Matrix (Fin 2) (Fin 2) ℤ) * A.1).adjugate =
      ((g' : Matrix (Fin 2) (Fin 2) ℤ) * A.1).adjugate *
        (γ : Matrix (Fin 2) (Fin 2) ℤ).adjugate := by
    rw [hg₀_eq, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_assoc, Matrix.adjugate_mul_distrib]
  ext P
  rw [LinearMap.comp_apply, LinearMap.comp_apply]
  nth_rw 1 [hg₀_eq]; nth_rw 1 [hg₀_eq]
  rw [map_mul, mul_smul, mul_smul, symbol_mapGL_smul (Gamma0 N) hγ,
    binaryFormAdjugateRep_apply, binaryFormAdjugateRep_apply, hmat_eq, op_mul, map_mul,
    mul_apply_eq_comp, ← binaryFormRep_op_mul_apply, adjugate_mul_self_sl2 γ, op_one, map_one,
    one_apply_eq_self]

private lemma levelCuspSymbol_neg {N w : ℕ} [NeZero N] {n : ℤ} (hn : n ≠ 0) (hw : Even w)
    (hnu : IsUnit ((n : ℤ) : ZMod N)) (L : ProjLineZMod N) (A : TraceFormulaMatrix n) :
    levelCuspSymbol (w := w) hn hnu L (-A) = levelCuspSymbol hn hnu L A := by
  obtain ⟨g', hg'⟩ := sl2BottomRowProj_surjective N
    (L.mulGL (intMatToGL A.1.adjugate (by rw [det_adjugate_fin_two_int, A.2]; exact hnu)))
  have hneg_gl : intMatToGL (N := N) (-A).1.adjugate
      (by rw [det_adjugate_fin_two_int, (-A).2]; exact hnu) =
      -intMatToGL A.1.adjugate (by rw [det_adjugate_fin_two_int, A.2]; exact hnu) := by
    ext i j
    rw [coe_intMatToGL, Units.val_neg, coe_intMatToGL, TraceFormulaMatrix.val_neg]
    fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two]
  have hg'_neg : sl2BottomRowProj (N := N) g' =
      L.mulGL (intMatToGL (-A).1.adjugate
        (by rw [det_adjugate_fin_two_int, (-A).2]; exact hnu)) := by
    rw [hneg_gl, ProjLineZMod.mulGL_neg, hg']
  have hz : toGL hn (-A) • ((0 : ℚ) : OnePoint ℚ) = toGL hn A • ((0 : ℚ) : OnePoint ℚ) := by
    rw [OnePoint.smul_some_eq_ite, OnePoint.smul_some_eq_ite, FixedDetMatrices.coe_toGL,
      FixedDetMatrices.coe_toGL, TraceFormulaMatrix.val_neg]
    simp [neg_div_neg_eq]
  rw [levelCuspSymbol_eq_of_sl2BottomRowProj hn hnu L (-A) g' hg'_neg,
    levelCuspSymbol_eq_of_sl2BottomRowProj hn hnu L A g' hg', hz,
    TraceFormulaMatrix.val_neg, Matrix.mul_neg, binaryFormAdjugateRep_neg_of_even hw]

private lemma levelCuspSymbol_smul {N w : ℕ} [NeZero N] {n : ℤ} (hn : n ≠ 0)
    (hnu : IsUnit ((n : ℤ) : ZMod N)) (L : ProjLineZMod N) (h : SL(2, ℤ))
    (A : TraceFormulaMatrix n) :
    levelCuspSymbol (w := w) hn hnu L (h • A) =
      symbol (Gamma0 N) (mapGL ℚ (cuspLift hnu L A) • mapGL ℚ h⁻¹ • ∞)
        (mapGL ℚ (cuspLift hnu L A) • toGL hn A • ((0 : ℚ) : OnePoint ℚ)) ∘ₗ
        binaryFormAdjugateRep ℂ w ((cuspLift hnu L A : Matrix (Fin 2) (Fin 2) ℤ) * A.1) := by
  set g' := cuspLift hnu L A
  have hg' := sl2BottomRowProj_cuspLift hnu L A
  have hgl : intMatToGL (N := N) (h • A).1.adjugate
      (by rw [det_adjugate_fin_two_int, (h • A).2]; exact hnu) =
      intMatToGL A.1.adjugate (by rw [det_adjugate_fin_two_int, A.2]; exact hnu) *
        intMatToGL (h : Matrix (Fin 2) (Fin 2) ℤ).adjugate
          (by rw [det_adjugate_fin_two_int, h.det_coe]; simp) := by
    rw [← intMatToGL_mul]
    ext i j
    simp [FixedDetMatrices.smul_coe, Matrix.adjugate_mul_distrib]
  have hg'' : sl2BottomRowProj (N := N) (g' * h⁻¹) =
      L.mulGL (intMatToGL (h • A).1.adjugate
        (by rw [det_adjugate_fin_two_int, (h • A).2]; exact hnu)) := by
    rw [← sl2BottomRowProj_mul_inv, hg', hgl, ProjLineZMod.mulGL_mul]
  rw [levelCuspSymbol_eq_of_sl2BottomRowProj hn hnu L (h • A) (g' * h⁻¹) hg'']
  have hmul_mat : ((g' * h⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) * (h • A).1 =
      (g' : Matrix (Fin 2) (Fin 2) ℤ) * A.1 := by
    rw [FixedDetMatrices.smul_coe, ← Matrix.mul_assoc,
      ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel_right]
  have hcusp2 : mapGL ℚ (g' * h⁻¹) • toGL hn (h • A) • ((0 : ℚ) : OnePoint ℚ) =
      mapGL ℚ g' • toGL hn A • ((0 : ℚ) : OnePoint ℚ) := by
    rw [FixedDetMatrices.toGL_smul, map_mul, map_inv, mul_smul, mul_smul, inv_smul_smul]
  rw [hmul_mat, hcusp2, map_mul, mul_smul]

private def levelCuspSymbolAction {N w : ℕ} [NeZero N] {n : ℤ} (hn : n ≠ 0) (hw : Even w)
    (hnu : IsUnit ((n : ℤ) : ZMod N)) (L : ProjLineZMod N) :
    ℂ[TraceFormulaMatrixModule n] →ₗ[ℂ]
      homogeneousSubmodule (Fin 2) ℂ w →ₗ[ℂ] ModularSymbols ℂ (Gamma0 N) w :=
  linearLift (levelCuspSymbol hn hnu L) (levelCuspSymbol_neg hn hw hnu L)

private lemma levelCuspSymbolAction_ofMulAction_T {N w : ℕ} [NeZero N] {n : ℤ} (hn : n ≠ 0)
    (hw : Even w) (hnu : IsUnit ((n : ℤ) : ZMod N)) (L : ProjLineZMod N)
    (ζ : ℂ[TraceFormulaMatrixModule n]) :
    levelCuspSymbolAction (w := w) hn hw hnu L
        (ofMulAction ℂ SL(2, ℤ) (TraceFormulaMatrixModule n) T ζ) =
      levelCuspSymbolAction hn hw hnu L ζ := by
  induction ζ using MonoidAlgebra.induction_linear with
  | zero => simp
  | add ξ θ hξ hθ => simp [map_add, hξ, hθ]
  | single x c =>
    induction x using TraceFormulaMatrixModule.induction with | h A =>
    rw [ofMulAction_single, smul_mk, levelCuspSymbolAction, linearLift_single, linearLift_single,
      levelCuspSymbol_smul, map_inv, inv_smul_eq_iff.mpr mapGL_T_smul_infty.symm, levelCuspSymbol]

private lemma levelCuspSymbolAction_sub_ofMulAction_S {N w : ℕ} [NeZero N] {n : ℤ} (hn : n ≠ 0)
    (_hw : Even w) (hnu : IsUnit ((n : ℤ) : ZMod N)) (L : ProjLineZMod N)
    (A : TraceFormulaMatrix n) :
    levelCuspSymbol (w := w) hn hnu L A - levelCuspSymbol hn hnu L (S • A) =
      levelManinSymbol N w
        (L.mulGL (intMatToGL A.1.adjugate (by rw [det_adjugate_fin_two_int, A.2]; exact hnu))) ∘ₗ
        binaryFormAdjugateRep ℂ w A.1 := by
  set g' := cuspLift hnu L A
  have hg' := sl2BottomRowProj_cuspLift hnu L A
  rw [levelCuspSymbol_smul, levelCuspSymbol, map_inv,
    inv_smul_eq_iff.mpr mapGL_S_smul_zero.symm, ← hg', levelManinSymbol_sl2BottomRowProj,
    LinearMap.comp_assoc, ← Module.End.mul_eq_comp, ← map_mul,
    ← LinearMap.sub_comp, ← symbol_add_symbol (Gamma0 N) (mapGL ℚ g' • ∞)
      (mapGL ℚ g' • ((0 : ℚ) : OnePoint ℚ)), add_sub_cancel_right]
  congr 1; ext P; exact (maninSymbol_apply _ _ _).symm

private lemma levelCuspSymbolAction_op_S_upperTriangularSum {N w : ℕ} [NeZero N] {n : ℤ}
    (hn : n ≠ 0) (hw : Even w) (hnu : IsUnit ((n : ℤ) : ZMod N)) (L : ProjLineZMod N) :
    levelCuspSymbolAction (w := w) hn hw hnu L
      (ofMulAction ℂ PSL(2, ℤ)ᵐᵒᵖ (TraceFormulaMatrixModule n) (op (S : PSL(2, ℤ)))
        (upperTriangularSum ℂ n)) = 0 := by
  rw [upperTriangularSum_eq_sum_reps, map_sum, map_sum]
  refine Finset.sum_eq_zero fun A _ ↦ ?_
  have hz : toGL hn (traceFormulaMatrixRight S⁻¹ A.1) • ((0 : ℚ) : OnePoint ℚ) = ∞ := by
    rw [OnePoint.smul_some_eq_ite, FixedDetMatrices.coe_toGL]
    simp [A.2.1, Matrix.mul_apply, Fin.sum_univ_two]
  rw [ofMulAction_single, op_smul_mk, levelCuspSymbolAction, linearLift_single, _root_.one_smul,
    levelCuspSymbol, hz, symbol_self, LinearMap.zero_comp]

private lemma periodAction_levelPeriodForm_eq_upperTriangular {N w : ℕ} [NeZero N] {n : ℤ}
    (hn : n ≠ 0) (hw : Even w) (hnu : IsUnit ((n : ℤ) : ZMod N))
    {ξ : ℂ[TraceFormulaMatrixModule n]} (hξ : PeriodRelation ℂ n ξ)
    (φ : ModularSymbols ℂ (Gamma0 N) w →ₗ[ℂ] ℂ) (L : ProjLineZMod N) :
    (levelPeriodAction hw hnu ξ (levelPeriodForm N w φ)) L =
      binaryFormDual ℂ w (φ ∘ₗ ∑ A : FixedDetMatrices.reps n, levelCuspSymbol hn hnu L A.1) := by
  have hlhs : ∀ θ : ℂ[TraceFormulaMatrixModule n],
      (levelPeriodAction hw hnu θ (levelPeriodForm N w φ)) L =
      binaryFormDual ℂ w (φ ∘ₗ (levelCuspSymbolAction hn hw hnu L θ -
        levelCuspSymbolAction hn hw hnu L
          (ofMulAction ℂ SL(2, ℤ) (TraceFormulaMatrixModule n) S θ))) := fun θ ↦ by
    induction θ using MonoidAlgebra.induction_linear with
    | zero => simp
    | add ξ₁ ξ₂ h₁ h₂ =>
      rw [map_add, LinearMap.add_apply, Pi.add_apply, h₁, h₂, ← map_add, ← LinearMap.comp_add]
      congr 2; simp only [map_add]; abel
    | single x c =>
      induction x using TraceFormulaMatrixModule.induction with | h A =>
      rw [levelPeriodAction_single_mk, LinearMap.smul_apply, Pi.smul_apply,
        levelMatrixRep_apply, levelPeriodForm, binaryFormRep_binaryFormDual,
        ofMulAction_single, smul_mk, levelCuspSymbolAction, linearLift_single, linearLift_single,
        ← smul_sub, levelCuspSymbolAction_sub_ofMulAction_S hn hw hnu L A,
        LinearMap.comp_smul, _root_.map_smul, LinearMap.comp_assoc]
  obtain ⟨ζ, hζ⟩ := periodRelation_iff.mp hξ
  have hrel := congrArg (levelCuspSymbolAction (w := w) hn hw hnu L) hζ
  simp only [LinearMap.sub_apply, one_apply_eq_self, map_sub,
    levelCuspSymbolAction_ofMulAction_T, sub_self,
    levelCuspSymbolAction_op_S_upperTriangularSum, sub_zero] at hrel
  have hup : levelCuspSymbolAction (w := w) hn hw hnu L (upperTriangularSum ℂ n) =
      ∑ A : FixedDetMatrices.reps n, levelCuspSymbol hn hnu L A.1 := by
    rw [upperTriangularSum_eq_sum_reps, map_sum]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    rw [levelCuspSymbolAction, linearLift_single, _root_.one_smul]
  rw [hlhs ξ, sub_eq_zero.mp hrel.symm, hup]

private lemma dvd_bottom_left_of_mulGL_adj {N : ℕ} {p : ℤ}
    (hnu : IsUnit ((p : ℤ) : ZMod N)) (g g' : SL(2, ℤ)) (A : TraceFormulaMatrix p)
    (hg' : sl2BottomRowProj (N := N) g' =
      (sl2BottomRowProj g).mulGL
        (intMatToGL A.1.adjugate (by rw [det_adjugate_fin_two_int, A.2]; exact hnu))) :
    (((((g' : Matrix (Fin 2) (Fin 2) ℤ) * A.1 * (g⁻¹ : SL(2, ℤ))) 1 0 : ℤ) : ZMod N)) = 0 := by
  have hg'_symm := hg'.symm
  rw [sl2BottomRowProj_def, sl2BottomRowProj_def, ProjLineZMod.mulGL_mk,
    ProjLineZMod.mk_eq_mk_iff] at hg'_symm
  obtain ⟨u, hu⟩ := hg'_symm
  have hx := congrArg (fun q : AdmissiblePair N ↦ q.1.1) hu
  have hy := congrArg (fun q : AdmissiblePair N ↦ q.1.2) hu
  rw [AdmissiblePair.mulGL_fst] at hx; rw [AdmissiblePair.mulGL_snd] at hy
  simp only [admissiblePair_smul_fst, admissiblePair_smul_snd, coe_intMatToGL, Matrix.map_apply,
    Matrix.adjugate_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one] at hx hy
  push_cast at hx hy
  have h1 : ((g' 1 0 : ZMod N) * (A.1 0 0 : ZMod N) + (g' 1 1 : ZMod N) * (A.1 1 0 : ZMod N)) *
      (g 1 1 : ZMod N) -
      ((g' 1 0 : ZMod N) * (A.1 0 1 : ZMod N) + (g' 1 1 : ZMod N) * (A.1 1 1 : ZMod N)) *
      (g 1 0 : ZMod N) = 0 := by
    calc _ = (↑u⁻¹ : ZMod N) * (((u : ZMod N) * (g' 1 0 : ZMod N)) * (A.1 0 0 : ZMod N) *
              (g 1 1 : ZMod N) +
              ((u : ZMod N) * (g' 1 1 : ZMod N)) * (A.1 1 0 : ZMod N) * (g 1 1 : ZMod N) -
              ((u : ZMod N) * (g' 1 0 : ZMod N)) * (A.1 0 1 : ZMod N) * (g 1 0 : ZMod N) -
              ((u : ZMod N) * (g' 1 1 : ZMod N)) * (A.1 1 1 : ZMod N) * (g 1 0 : ZMod N)) := by
            have hu0 : (↑u⁻¹ : ZMod N) * (u : ZMod N) = 1 := Units.inv_mul u
            linear_combination -((g' 1 0 * A.1 0 0 * g 1 1 + g' 1 1 * A.1 1 0 * g 1 1 -
              g' 1 0 * A.1 0 1 * g 1 0 - g' 1 1 * A.1 1 1 * g 1 0 : ZMod N)) * hu0
      _ = (↑u⁻¹ : ZMod N) * ((g 1 0 : ZMod N) * (g 1 1 : ZMod N) *
            ((A.1 0 0 * A.1 1 1 - A.1 0 1 * A.1 1 0) -
              (A.1 0 0 * A.1 1 1 - A.1 0 1 * A.1 1 0))) := by
            rw [hx, hy]; ring
      _ = 0 := by ring
  rw [Matrix.SpecialLinearGroup.coe_inv]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.adjugate_fin_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  push_cast
  linear_combination h1

private lemma exists_mem_Gamma0_toGL_eq_primeRep {N p : ℕ} (hp : p.Prime)
    (hpN : Nat.Coprime p N) (B : TraceFormulaMatrix (p : ℤ))
    (hB10 : ((B.1 1 0 : ℤ) : ZMod N) = 0) :
    ∃ (i : Option (Fin p)) (δ : SL(2, ℤ)), δ ∈ Gamma0 N ∧
      toGL (Int.natCast_ne_zero.mpr hp.ne_zero) B =
        mapGL ℚ δ * primeRep (gamma0Twist N p hpN) p i := by
  have hp_pos : 0 < p := hp.pos
  have hdetB : B.1 0 0 * B.1 1 1 - B.1 0 1 * B.1 1 0 = (p : ℤ) := by
    simpa [Matrix.det_fin_two] using B.2
  have hN_dvd : (N : ℤ) ∣ B.1 1 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hB10
  by_cases hboth : (p : ℤ) ∣ B.1 0 0 ∧ (p : ℤ) ∣ B.1 1 0
  · obtain ⟨x', hx'⟩ := hboth.1
    obtain ⟨z', hz'⟩ := hboth.2
    have hNz' : (N : ℤ) ∣ z' := by
      rw [hz'] at hN_dvd
      exact (Int.isCoprime_iff_nat_coprime.mpr (by simpa using hpN.symm)).dvd_of_dvd_mul_left
        hN_dvd
    have hdet' : x' * B.1 1 1 - B.1 0 1 * z' = 1 := by
      have hpz : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hp.ne_zero
      apply mul_left_cancel₀ hpz
      linear_combination hdetB - B.1 1 1 * hx' + B.1 0 1 * hz'
    let δ₀ : SL(2, ℤ) := ⟨!![x', B.1 0 1; z', B.1 1 1], by
      rw [Matrix.det_fin_two_of]; exact hdet'⟩
    have hδ₀ : δ₀ ∈ Gamma0 N := Gamma0_mem.mpr <| by
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd z' N).mpr hNz'
    have hσ : gamma0Twist N p hpN ∈ Gamma0 N := gamma0Twist_mem_Gamma0 hpN
    refine ⟨Option.none, δ₀ * (gamma0Twist N p hpN)⁻¹,
      Subgroup.mul_mem _ hδ₀ (Subgroup.inv_mem _ hσ), ?_⟩
    rw [primeRep_none, map_mul, map_inv, mul_assoc, ← mul_assoc (mapGL ℚ (gamma0Twist N p hpN))⁻¹,
      inv_mul_cancel, one_mul]
    apply Units.ext
    rw [FixedDetMatrices.coe_toGL, Units.val_mul, coe_mapGL_int_rat_fin_two δ₀,
      coe_scaleRep p hp_pos]
    ext r s
    fin_cases r <;> fin_cases s <;>
      simp [δ₀, Matrix.mul_apply, Fin.sum_univ_two, hx', hz', mul_comm]
  · have hcop : IsCoprime (B.1 0 0) (B.1 1 0) := by
      rw [Int.isCoprime_iff_gcd_eq_one]
      by_contra hne1
      set g0 : ℕ := Int.gcd (B.1 0 0) (B.1 1 0)
      have hdvd_p : g0 ∣ p := by
        rw [← Int.natCast_dvd_natCast, ← hdetB]
        exact dvd_sub (dvd_mul_of_dvd_left (Int.gcd_dvd_left _ _) _)
          (dvd_mul_of_dvd_right (Int.gcd_dvd_right _ _) _)
      rcases (Nat.dvd_prime hp).mp hdvd_p with h1 | hgp
      · exact hne1 h1
      · apply hboth
        have hgl : (g0 : ℤ) ∣ B.1 0 0 := Int.gcd_dvd_left _ _
        have hgr : (g0 : ℤ) ∣ B.1 1 0 := Int.gcd_dvd_right _ _
        rw [hgp] at hgl hgr
        exact ⟨hgl, hgr⟩
    obtain ⟨u, v, huv⟩ := hcop
    let γ : SL(2, ℤ) := ⟨!![u, v; -B.1 1 0, B.1 0 0], by
      rw [Matrix.det_fin_two_of]; linear_combination huv⟩
    have hγ : γ ∈ Gamma0 N := Gamma0_mem.mpr <| by simp [γ, hB10]
    set m : ℤ := u * B.1 0 1 + v * B.1 1 1
    set q : ℤ := m / (p : ℤ)
    set r : ℕ := (m % (p : ℤ)).toNat
    have hpZ_pos : (0 : ℤ) < (p : ℤ) := Int.natCast_pos.mpr hp_pos
    have hr_lt : r < p := by
      have hmod_lt : m % (p : ℤ) < (p : ℤ) := Int.emod_lt_of_pos m hpZ_pos
      have hmod_nn : 0 ≤ m % (p : ℤ) := Int.emod_nonneg m hpZ_pos.ne'
      dsimp [r]; omega
    have hmqr : m = (p : ℤ) * q + (r : ℤ) := by
      have hmod_nn : 0 ≤ m % (p : ℤ) := Int.emod_nonneg m hpZ_pos.ne'
      have h1 := (Int.mul_ediv_add_emod m (p : ℤ)).symm
      dsimp [q, r]
      rw [Int.toNat_of_nonneg hmod_nn]
      linear_combination h1
    let j : Fin p := ⟨r, hr_lt⟩
    have hTj : ModularGroup.T ^ q ∈ Gamma0 N :=
      Gamma1_in_Gamma0 N (T_zpow_mem_Gamma1 N q)
    refine ⟨Option.some j, γ⁻¹ * ModularGroup.T ^ q,
      Subgroup.mul_mem _ (Subgroup.inv_mem _ hγ) hTj, ?_⟩
    rw [primeRep_some, map_mul, map_inv, mul_assoc, eq_inv_mul_iff_mul_eq]
    apply Units.ext
    rw [Units.val_mul, Units.val_mul, coe_mapGL_int_rat_fin_two γ, FixedDetMatrices.coe_toGL,
      coe_mapGL_int_rat_fin_two (ModularGroup.T ^ q), coe_upperTriRep]
    have hTcoe := ModularGroup.coe_T_zpow q
    ext a b
    fin_cases a <;> fin_cases b
    · suffices (u : ℚ) * B.1 0 0 + v * B.1 1 0 = 1 by
        simpa [γ, j, Matrix.mul_apply, Fin.sum_univ_two, hTcoe] using this
      exact_mod_cast huv
    · suffices (u : ℚ) * B.1 0 1 + v * B.1 1 1 = r + q * p by
        simpa [γ, j, Matrix.mul_apply, Fin.sum_univ_two, hTcoe] using this
      exact_mod_cast (show u * B.1 0 1 + v * B.1 1 1 = (r : ℤ) + q * (p : ℤ) by
        linear_combination hmqr)
    · suffices -(B.1 1 0 : ℚ) * B.1 0 0 + B.1 0 0 * B.1 1 0 = 0 by
        simpa [γ, j, Matrix.mul_apply, Fin.sum_univ_two, hTcoe] using this
      ring
    · suffices -(B.1 1 0 : ℚ) * B.1 0 1 + B.1 0 0 * B.1 1 1 = p by
        simpa [γ, j, Matrix.mul_apply, Fin.sum_univ_two, hTcoe] using this
      exact_mod_cast (show -(B.1 1 0 : ℤ) * B.1 0 1 + B.1 0 0 * B.1 1 1 = (p : ℤ) by
        linear_combination hdetB)

private lemma card_reps_prime {p : ℕ} (hp : p.Prime) :
    Fintype.card (FixedDetMatrices.reps (p : ℤ)) = p + 1 := by
  have hn : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hp.ne_zero
  rw [Fintype.card_congr (FixedDetMatrices.repsEquiv hn), Fintype.card_sigma]
  have h1 : (p : ℤ).natAbs = p := Int.natAbs_natCast p
  have hsum : (∑ x : ↥(p : ℤ).natAbs.divisorsAntidiagonal, Fintype.card (Fin x.1.2)) =
      ∑ x ∈ p.divisorsAntidiagonal, x.2 := by
    rw [h1]
    simp only [Fintype.card_fin]
    exact Finset.sum_coe_sort p.divisorsAntidiagonal (fun x ↦ x.2)
  rw [hsum, Nat.sum_divisorsAntidiagonal (fun _ y ↦ y), hp.sum_divisors,
    Nat.div_one, Nat.div_self hp.pos, add_comm]

private lemma periodMap_sum_levelCuspSymbol_eq {N w : ℕ} [NeZero N] {k : ℤ} (hk : k = w + 2)
    {p : ℕ} (hp : p.Prime) (hpN : Nat.Coprime p N) (L : ProjLineZMod N)
    (f : CuspForm ((Gamma0 N).map (mapGL ℝ)) k) (P : homogeneousSubmodule (Fin 2) ℂ w) :
    periodMap ℂ (Gamma0 N) hk f
        (∑ A : FixedDetMatrices.reps (p : ℤ),
          levelCuspSymbol (Int.natCast_ne_zero.mpr hp.ne_zero)
            (by rw [Int.cast_natCast, ZMod.isUnit_iff_coprime]; exact hpN) L A.1 P) =
      periodMap ℂ (Gamma0 N) hk
        (cuspFormCharSpaceOneEquiv N k
          (heckeRingHomCuspCharSpace k (1 : (ZMod N)ˣ →* ℂˣ)
            (heckeTCompositeGamma0 N p) ((cuspFormCharSpaceOneEquiv N k).symm f)))
        (levelManinSymbol N w L P) := by
  set hn : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hp.ne_zero
  have hnu : IsUnit (((p : ℤ) : ZMod N)) := by
    rw [Int.cast_natCast, ZMod.isUnit_iff_coprime]; exact hpN
  obtain ⟨g, rfl⟩ := sl2BottomRowProj_surjective N L
  let g'Of (A : FixedDetMatrices.reps (p : ℤ)) : SL(2, ℤ) :=
    cuspLift hnu (sl2BottomRowProj g) A.1
  let BOf (A : FixedDetMatrices.reps (p : ℤ)) : TraceFormulaMatrix (p : ℤ) :=
    ⟨(g'Of A : Matrix (Fin 2) (Fin 2) ℤ) * A.1.1 * ((g⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ),
      by rw [Matrix.det_mul, Matrix.det_mul, (g'Of A).det_coe, A.1.2, (g⁻¹).det_coe]; ring⟩
  have hB10 (A : FixedDetMatrices.reps (p : ℤ)) : ((BOf A).1 1 0 : ZMod N) = 0 :=
    dvd_bottom_left_of_mulGL_adj hnu g (g'Of A) A.1
      (sl2BottomRowProj_cuspLift hnu (sl2BottomRowProj g) A.1)
  choose idxOf δOf hδOf hB_eq using
    fun A ↦ exists_mem_Gamma0_toGL_eq_primeRep hp hpN (BOf A) (hB10 A)
  have hidx_inj : Function.Injective idxOf := by
    intro A₁ A₂ hidx
    have hgl : toGL hn (BOf A₁) = mapGL ℚ (δOf A₁ * (δOf A₂)⁻¹) * toGL hn (BOf A₂) := by
      have h2 : primeRep (gamma0Twist N p hpN) p (idxOf A₂) =
          (mapGL ℚ (δOf A₂))⁻¹ * toGL hn (BOf A₂) :=
        eq_inv_mul_of_mul_eq (hB_eq A₂).symm
      rw [hB_eq A₁, hidx, h2, map_mul, map_inv, mul_assoc]
    let γ : SL(2, ℤ) := δOf A₁ * (δOf A₂)⁻¹
    have hmat_z : (BOf A₁).1 = (γ : Matrix (Fin 2) (Fin 2) ℤ) * (BOf A₂).1 := by
      have h1 := congrArg (fun u : GL (Fin 2) ℚ ↦ (u : Matrix (Fin 2) (Fin 2) ℚ)) hgl
      rw [FixedDetMatrices.coe_toGL, Units.val_mul, coe_mapGL_int_rat_fin_two,
        FixedDetMatrices.coe_toGL] at h1
      ext r s
      have hrs := congrFun (congrFun h1 r) s
      fin_cases r <;> fin_cases s <;>
        exact Int.cast_injective (α := ℚ)
          (by push_cast; simpa [γ, Matrix.mul_apply, Fin.sum_univ_two] using hrs)
    have hA_eq : (g'Of A₁ : Matrix (Fin 2) (Fin 2) ℤ) * A₁.1.1 =
        ((γ * g'Of A₂ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) * A₂.1.1 := by
      have hmul := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ ↦
        M * (g : Matrix (Fin 2) (Fin 2) ℤ)) hmat_z
      dsimp only [BOf] at hmul
      rwa [Matrix.mul_assoc ((g'Of A₁ : Matrix (Fin 2) (Fin 2) ℤ) * A₁.1.1),
        ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one,
        Matrix.mul_one, Matrix.mul_assoc (γ : Matrix (Fin 2) (Fin 2) ℤ),
        Matrix.mul_assoc ((g'Of A₂ : Matrix (Fin 2) (Fin 2) ℤ) * A₂.1.1),
        ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one,
        Matrix.mul_one, ← Matrix.mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul] at hmul
    have hsmul : ((g'Of A₁)⁻¹ * γ * g'Of A₂) • A₂.1 = A₁.1 := by
      apply FixedDetMatrices.ext'
      rw [FixedDetMatrices.smul_coe]
      calc (((g'Of A₁)⁻¹ * γ * g'Of A₂ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) * A₂.1.1
          = ((g'Of A₁)⁻¹ : SL(2, ℤ)) * (((γ * g'Of A₂ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *
              A₂.1.1) := by simp [Matrix.mul_assoc]
        _ = ((g'Of A₁)⁻¹ : SL(2, ℤ)) * ((g'Of A₁ : Matrix (Fin 2) (Fin 2) ℤ) * A₁.1.1) := by
            rw [← hA_eq]
        _ = A₁.1.1 := by
            rw [← Matrix.mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
              Matrix.SpecialLinearGroup.coe_one, Matrix.one_mul]
    have hmk : TraceFormulaMatrixModule.mk A₁.1 =
        ((g'Of A₁)⁻¹ * γ * g'Of A₂) • TraceFormulaMatrixModule.mk A₂.1 := by
      rw [smul_mk, hsmul]
    have hmem₁ : TraceFormulaMatrixModule.mk A₁.1 ∈ upperTriangularReps (p : ℤ) :=
      mem_upperTriangularReps.mpr ⟨A₁.1, A₁.2, rfl⟩
    have hmem₂ : TraceFormulaMatrixModule.mk A₂.1 ∈ upperTriangularReps (p : ℤ) :=
      mem_upperTriangularReps.mpr ⟨A₂.1, A₂.2, rfl⟩
    have hmk_eq : TraceFormulaMatrixModule.mk A₁.1 = TraceFormulaMatrixModule.mk A₂.1 :=
      hmk.trans (smul_eq_self_of_mem_upperTriangularReps hmem₂ (hmk ▸ hmem₁))
    exact Subtype.ext (mk_injOn_reps A₁.2 A₂.2 hmk_eq)
  have hidx_bij : Function.Bijective idxOf :=
    (Fintype.bijective_iff_injective_and_card idxOf).mpr
      ⟨hidx_inj, by rw [card_reps_prime hp, Fintype.card_option, Fintype.card_fin]⟩
  let eqv : FixedDetMatrices.reps (p : ℤ) ≃ Option (Fin p) := Equiv.ofBijective idxOf hidx_bij
  -- Compute each summand on the left as a geodesic integral of `(f ∣[k] primeRep i) ∣[k] g`.
  have hterm (A : FixedDetMatrices.reps (p : ℤ)) :
      periodMap ℂ (Gamma0 N) hk f (levelCuspSymbol hn hnu (sl2BottomRowProj g) A.1 P) =
        cuspIntegral
          (periodIntegrand
            ((⇑f ∣[k] primeRep (gamma0Twist N p hpN) p (eqv A)) ∣[k] mapGL ℚ g) P)
          ((0 : ℚ) : OnePoint ℚ) ∞ := by
    have hA_inf : toGL hn A.1 • (∞ : OnePoint ℚ) = ∞ :=
      OnePoint.smul_infty_eq_self_iff.mpr (by simp [FixedDetMatrices.coe_toGL, A.2.1])
    have hGA_eq : mapGL ℚ (g'Of A) * toGL hn A.1 = toGL hn (BOf A) * mapGL ℚ g := by
      apply Units.ext
      rw [Units.val_mul, Units.val_mul, coe_mapGL_int_rat_fin_two, FixedDetMatrices.coe_toGL,
        FixedDetMatrices.coe_toGL, coe_mapGL_int_rat_fin_two]
      have hBA : (BOf A).1 * (g : Matrix (Fin 2) (Fin 2) ℤ) =
          (g'Of A : Matrix (Fin 2) (Fin 2) ℤ) * A.1.1 := by
        dsimp only [BOf]
        rw [Matrix.mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
          Matrix.SpecialLinearGroup.coe_one, Matrix.mul_one]
      have hmap := congrArg (Matrix.map · (Int.cast : ℤ → ℚ)) hBA.symm
      ext r s
      fin_cases r <;> fin_cases s <;>
        simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hmap _) _
    have hdet_pos : 0 < ((mapGL ℚ (g'Of A) * toGL hn A.1 : GL (Fin 2) ℚ) :
        Matrix (Fin 2) (Fin 2) ℚ).det := by
      rw [Units.val_mul, Matrix.det_mul, FixedDetMatrices.det_toGL]
      have hd1 : ((mapGL ℚ (g'Of A) : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ).det = 1 := by
        rw [← Matrix.GeneralLinearGroup.val_det_apply, det_mapGL, Units.val_one]
      rw [hd1, one_mul]
      exact Nat.cast_pos.mpr hp.pos
    have hmat_coe : ((mapGL ℚ (g'Of A) * toGL hn A.1 : GL (Fin 2) ℚ) :
        Matrix (Fin 2) (Fin 2) ℚ) =
        (((g'Of A : Matrix (Fin 2) (Fin 2) ℤ) * A.1.1).map (Int.cast : ℤ → ℚ)) := by
      rw [Units.val_mul, coe_mapGL_int_rat_fin_two, FixedDetMatrices.coe_toGL]
      ext r s
      fin_cases r <;> fin_cases s <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    have hslash_eq : ⇑f ∣[k] (mapGL ℚ (g'Of A) * toGL hn A.1) =
        (⇑f ∣[k] primeRep (gamma0Twist N p hpN) p (eqv A)) ∣[k] mapGL ℚ g := by
      rw [hGA_eq, hB_eq A, mul_assoc, SlashAction.slash_mul,
        ModularForm.rat_slash k (mapGL ℚ (δOf A)), map_mapGL,
        SlashInvariantFormClass.slash_action_eq f _ (Subgroup.mem_map_of_mem _ (hδOf A)),
        SlashAction.slash_mul]
      rfl
    have hinf_eq : (mapGL ℚ (g'Of A) * toGL hn A.1) • (∞ : OnePoint ℚ) =
        mapGL ℚ (g'Of A) • ∞ := by rw [mul_smul, hA_inf]
    rw [levelCuspSymbol, LinearMap.comp_apply, periodMap_symbol, ← mul_smul]
    change cuspIntegral
        (periodIntegrand (⇑f) (binaryFormAdjugateRep ℂ w ((g'Of A : Matrix (Fin 2) (Fin 2) ℤ) *
          A.1.1) P))
        ((mapGL ℚ (g'Of A) * toGL hn A.1) • ((0 : ℚ) : OnePoint ℚ))
        (mapGL ℚ (g'Of A) • ∞) = _
    rw [← hinf_eq, binaryFormAdjugateRep_apply,
      ← cuspIntegral_periodIntegrand_slash hk f P hmat_coe hdet_pos, hslash_eq]
  have hsum_eqv : (∑ A : FixedDetMatrices.reps (p : ℤ),
      cuspIntegral (periodIntegrand
        ((⇑f ∣[k] primeRep (gamma0Twist N p hpN) p (eqv A)) ∣[k] mapGL ℚ g) P)
        ((0 : ℚ) : OnePoint ℚ) ∞) =
      ∑ i : Option (Fin p),
        cuspIntegral (periodIntegrand
          ((⇑f ∣[k] primeRep (gamma0Twist N p hpN) p i) ∣[k] mapGL ℚ g) P)
          ((0 : ℚ) : OnePoint ℚ) ∞ :=
    Fintype.sum_equiv eqv _ _ (fun _ ↦ rfl)
  rw [map_sum, Fintype.sum_congr _ _ hterm, hsum_eqv]
  -- Match the RHS function `(T_p f) ∣[k] g` with the sum over `Option (Fin p)`.
  set G := cuspFormCharSpaceOneEquiv N k
    (heckeRingHomCuspCharSpace k (1 : (ZMod N)ˣ →* ℂˣ)
      (heckeTCompositeGamma0 N p) ((cuspFormCharSpaceOneEquiv N k).symm f))
  have hG_fn : ⇑G = ∑ i : Option (Fin p), ⇑f ∣[k] primeRep (gamma0Twist N p hpN) p i := by
    let F₀ : cuspFormCharSpace (N := N) k (1 : (ZMod N)ˣ →* ℂˣ) :=
      (cuspFormCharSpaceOneEquiv N k).symm f
    have hF₀_fn : ⇑(F₀ : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) = ⇑f := by
      rw [← coe_cuspFormCharSpaceOneEquiv_apply, LinearEquiv.apply_symm_apply]
    have hF₀_char : ⇑(F₀ : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) ∈
        functionCharSpace k (1 : (ZMod N)ˣ →* ℂˣ) :=
      (mem_functionCharSpace_iff k _ _).mpr ((mem_cuspFormCharSpace_iff_nebentypus k _ _).mp F₀.2)
    change ⇑(cuspFormCharSpaceOneEquiv N k
      (heckeRingHomCuspCharSpace k (1 : (ZMod N)ˣ →* ℂˣ)
        (heckeTCompositeGamma0 N p) F₀)) = _
    rw [coe_cuspFormCharSpaceOneEquiv_apply, heckeTCompositeGamma0_prime N hp,
      heckeTGeneratorGamma0_eq_single N hp.pos, heckeRingHomCuspCharSpace_apply,
      twistedHeckeSlashCuspFormCharLinearMap_single, one_smul,
      coe_twistedHeckeSlashCuspFormCharEnd,
      twistedHeckeSlashSum_diagCosetGamma0_of_prime k _ hp hpN hF₀_char,
      MonoidHom.one_apply, Units.val_one, _root_.one_smul, hF₀_fn, Fintype.sum_option,
      primeRep_none, heckeSlashUpperTri_def, add_comm]
    have hnone : ⇑f ∣[k] (mapGL ℚ (gamma0Twist N p hpN) * scaleRep p) = ⇑f ∣[k] scaleRep p := by
      rw [SlashAction.slash_mul, ModularForm.rat_slash k (mapGL ℚ (gamma0Twist N p hpN)),
        map_mapGL,
        SlashInvariantFormClass.slash_action_eq f _
          (Subgroup.mem_map_of_mem _ (gamma0Twist_mem_Gamma0 hpN))]
    rw [hnone]
    simp only [primeRep_some]
  have _ : NeZero p := ⟨hp.ne_zero⟩
  have hdet_g : 0 < ((mapGL ℚ g : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ).det := by
    rw [← Matrix.GeneralLinearGroup.val_det_apply, det_mapGL, Units.val_one]; exact one_pos
  have hdet_rep (i : Option (Fin p)) :
      0 < ((primeRep (gamma0Twist N p hpN) p i * mapGL ℚ g : GL (Fin 2) ℚ) :
        Matrix (Fin 2) (Fin 2) ℚ).det := by
    rw [Units.val_mul, Matrix.det_mul]
    have hd_i : 0 < ((primeRep (gamma0Twist N p hpN) p i : GL (Fin 2) ℚ) :
        Matrix (Fin 2) (Fin 2) ℚ).det := by
      cases i with
      | none =>
        rw [primeRep_none, Units.val_mul, Matrix.det_mul]
        have h1 : ((mapGL ℚ (gamma0Twist N p hpN) : GL (Fin 2) ℚ) :
            Matrix (Fin 2) (Fin 2) ℚ).det = 1 := by
          rw [← Matrix.GeneralLinearGroup.val_det_apply, det_mapGL, Units.val_one]
        rw [h1, one_mul]; exact det_scaleRep_pos p
      | some b =>
        rw [primeRep_some, coe_upperTriRep, Matrix.det_fin_two_of]
        simp [hp.pos]
    exact mul_pos hd_i hdet_g
  let MOf : Option (Fin p) → Matrix (Fin 2) (Fin 2) ℤ
    | Option.none => (gamma0Twist N p hpN : Matrix (Fin 2) (Fin 2) ℤ) * !![(p : ℤ), 0; 0, 1] *
        (g : Matrix (Fin 2) (Fin 2) ℤ)
    | Option.some b => !![(1 : ℤ), ((b : ℕ) : ℤ); 0, (p : ℤ)] * (g : Matrix (Fin 2) (Fin 2) ℤ)
  have hM_rep (i : Option (Fin p)) :
      ((primeRep (gamma0Twist N p hpN) p i * mapGL ℚ g : GL (Fin 2) ℚ) :
        Matrix (Fin 2) (Fin 2) ℚ) = (MOf i).map (Int.cast : ℤ → ℚ) := by
    cases i with
    | none =>
      rw [primeRep_none, Units.val_mul, Units.val_mul, coe_mapGL_int_rat_fin_two,
        coe_scaleRep p hp.pos, coe_mapGL_int_rat_fin_two]
      ext r s; fin_cases r <;> fin_cases s <;> simp [MOf, Matrix.mul_apply, Fin.sum_univ_two]
    | some b =>
      rw [primeRep_some, Units.val_mul, coe_upperTriRep, coe_mapGL_int_rat_fin_two]
      ext r s
      fin_cases r <;> fin_cases s <;>
        simp [MOf, Matrix.mul_apply, Matrix.vecMul, Matrix.vecHead, Matrix.vecTail,
          Fin.sum_univ_two]
  have hsum_int := cuspIntegral_sum (g := 1) Finset.univ
    (F := fun i : Option (Fin p) ↦
      periodIntegrand ((⇑f ∣[k] primeRep (gamma0Twist N p hpN) p i) ∣[k] mapGL ℚ g) P)
    fun i _ ↦ by
      rw [SlashAction.slash_one, ← SlashAction.slash_mul,
        ← periodIntegrand_adjugate_slash hk f P (hM_rep i) (hdet_rep i)]
      exact integrableOn_resToImagAxis_periodIntegrand_slash f hk _ (hdet_rep i)
  simp only [_root_.one_smul] at hsum_int
  have hg_coe : ((mapGL ℚ g : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) =
      (g : Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → ℚ) := by
    rw [coe_mapGL_int_rat_fin_two]
    ext r s; fin_cases r <;> fin_cases s <;> simp
  rw [levelManinSymbol_sl2BottomRowProj, LinearMap.comp_apply,
    maninSymbol_apply, binaryFormAdjugateRep_apply, periodMap_symbol,
    ← cuspIntegral_periodIntegrand_slash hk G P hg_coe hdet_g, hG_fn,
    SlashAction.sum_slash, periodIntegrand_sum_left, hsum_int]

/-- **Hecke equivariance of `levelPeriodPolynomial`**: at any prime `p` coprime to `N`, every
solution `ξ` of `PeriodRelation ℂ p` acts on `r_f` as `T_p`. -/
theorem levelPeriodAction_levelPeriodPolynomial {N w : ℕ} [NeZero N] {k : ℤ} (hk : k = w + 2)
    (hw : Even w) {p : ℕ} (hp : p.Prime) (hpN : Nat.Coprime p N)
    {ξ : ℂ[TraceFormulaMatrixModule p]} (hξ : PeriodRelation ℂ p ξ)
    (f : CuspForm ((Gamma0 N).map (mapGL ℝ)) k) :
    levelPeriodAction hw (by rw [Int.cast_natCast, ZMod.isUnit_iff_coprime]; exact hpN)
        ξ (levelPeriodPolynomial hk f).1 =
      (levelPeriodPolynomial hk
        (cuspFormCharSpaceOneEquiv N k
          (heckeRingHomCuspCharSpace k (1 : (ZMod N)ˣ →* ℂˣ)
            (heckeTCompositeGamma0 N p) ((cuspFormCharSpaceOneEquiv N k).symm f)))).1 := by
  ext L : 1
  rw [show (levelPeriodPolynomial hk f).1 = levelPeriodForm N w (periodMap ℂ (Gamma0 N) hk f)
      from rfl,
    periodAction_levelPeriodForm_eq_upperTriangular (Int.natCast_ne_zero.mpr hp.ne_zero) hw _ hξ]
  change _ = binaryFormDual ℂ w (periodMap ℂ (Gamma0 N) hk _ ∘ₗ levelManinSymbol N w L)
  congr 1
  ext P
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.sum_apply]
  exact periodMap_sum_levelCuspSymbol_eq hk hp hpN L f P

private lemma levelPeriodAction_mapDomainLinearMap_parityConj {N w : ℕ} [NeZero N] {n : ℤ}
    (hw : Even w) (hnu : IsUnit ((n : ℤ) : ZMod N)) (ξ : ℂ[TraceFormulaMatrixModule n]) :
    levelPeriodAction (N := N) (R := ℂ) hw hnu (mapDomainLinearMap ℂ ℂ parityConj ξ) =
      levelParityAction N ℂ w * levelPeriodAction hw hnu ξ * levelParityAction N ℂ w := by
  induction ξ using MonoidAlgebra.induction_linear with
  | zero => simp
  | add ξ₁ ξ₂ h₁ h₂ => rw [map_add, map_add, map_add, h₁, h₂, mul_add, add_mul]
  | single x c =>
    induction x using TraceFormulaMatrixModule.induction with | h A =>
    rw [mapDomainLinearMap_single, parityConj_mk, levelPeriodAction_single_mk,
      levelPeriodAction_single_mk, mul_smul_comm, smul_mul_assoc]
    congr 1
    rw [levelParityAction_eq]
    have hval : (A.parityConj).1 = !![-1, 0; 0, 1] * A.1 * !![-1, 0; 0, 1] :=
      TraceFormulaMatrix.val_parityConj A
    have hP : IsUnit (((!![-1, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ).det : ℤ) : ZMod N) := by
      rw [Matrix.det_fin_two_of]; norm_num
    have hA : IsUnit ((A.1.det : ℤ) : ZMod N) := by rw [A.2]; exact hnu
    have hPA : IsUnit (((!![-1, 0; 0, 1] * A.1).det : ℤ) : ZMod N) := by
      rw [Matrix.det_mul, Int.cast_mul]; exact hP.mul hA
    exact (levelMatrixRep_congr hval _ _).trans
      ((levelMatrixRep_mul (!![-1, 0; 0, 1] * A.1) !![-1, 0; 0, 1] hPA hP).trans
        ((congrArg (levelMatrixRep N ℂ w !![-1, 0; 0, 1] hP * ·)
          (levelMatrixRep_mul !![-1, 0; 0, 1] A.1 hP hA)).trans (mul_assoc _ _ _).symm))

/-- **Hecke equivariance of `evenLevelPeriodPolynomial`**. -/
theorem levelPeriodAction_evenLevelPeriodPolynomial {N w : ℕ} [NeZero N] {k : ℤ}
    (hk : k = w + 2) (hw : Even w) {p : ℕ} (hp : p.Prime) (hpN : Nat.Coprime p N)
    {ξ : ℂ[TraceFormulaMatrixModule p]} (hξ : PeriodRelation ℂ p ξ)
    (f : CuspForm ((Gamma0 N).map (mapGL ℝ)) k) :
    levelPeriodAction hw (by rw [Int.cast_natCast, ZMod.isUnit_iff_coprime]; exact hpN)
        ξ (evenLevelPeriodPolynomial hk hw f).1 =
      (evenLevelPeriodPolynomial hk hw
        (cuspFormCharSpaceOneEquiv N k
          (heckeRingHomCuspCharSpace k (1 : (ZMod N)ˣ →* ℂˣ)
            (heckeTCompositeGamma0 N p) ((cuspFormCharSpaceOneEquiv N k).symm f)))).1 := by
  have h1 := levelPeriodAction_levelPeriodPolynomial hk hw hp hpN hξ f
  have h2 := levelPeriodAction_levelPeriodPolynomial hk hw hp hpN hξ.mapDomainLinearMap_parityConj f
  rw [levelPeriodAction_mapDomainLinearMap_parityConj, mul_apply_eq_comp, mul_apply_eq_comp] at h2
  have hpar_inv : ∀ G : InducedBinaryForms N ℂ w,
      levelParityAction N ℂ w (levelParityAction N ℂ w G) = G := fun G ↦
    congrArg (fun M : Module.End ℂ _ ↦ M G) (levelParity_sq (N := N) (K := ℂ) w)
  have hpar_eq : levelPeriodAction hw
      (by rw [Int.cast_natCast, ZMod.isUnit_iff_coprime]; exact hpN) ξ
      (levelParityAction N ℂ w (levelPeriodPolynomial hk f).1) =
      levelParityAction N ℂ w
        (levelPeriodPolynomial hk
          (cuspFormCharSpaceOneEquiv N k
            (heckeRingHomCuspCharSpace k (1 : (ZMod N)ˣ →* ℂˣ)
              (heckeTCompositeGamma0 N p) ((cuspFormCharSpaceOneEquiv N k).symm f)))).1 := by
    rw [← h2, hpar_inv]
  change levelPeriodAction hw _ ξ ((2 : ℂ)⁻¹ • (_ + _)) = (2 : ℂ)⁻¹ • (_ + _)
  rw [_root_.map_smul, map_add, h1, hpar_eq]

/-- **Hecke equivariance of `oddLevelPeriodPolynomial`**. -/
theorem levelPeriodAction_oddLevelPeriodPolynomial {N w : ℕ} [NeZero N] {k : ℤ}
    (hk : k = w + 2) (hw : Even w) {p : ℕ} (hp : p.Prime) (hpN : Nat.Coprime p N)
    {ξ : ℂ[TraceFormulaMatrixModule p]} (hξ : PeriodRelation ℂ p ξ)
    (f : CuspForm ((Gamma0 N).map (mapGL ℝ)) k) :
    levelPeriodAction hw (by rw [Int.cast_natCast, ZMod.isUnit_iff_coprime]; exact hpN)
        ξ (oddLevelPeriodPolynomial hk hw f).1 =
      (oddLevelPeriodPolynomial hk hw
        (cuspFormCharSpaceOneEquiv N k
          (heckeRingHomCuspCharSpace k (1 : (ZMod N)ˣ →* ℂˣ)
            (heckeTCompositeGamma0 N p) ((cuspFormCharSpaceOneEquiv N k).symm f)))).1 := by
  have h1 := levelPeriodAction_levelPeriodPolynomial hk hw hp hpN hξ f
  have h2 := levelPeriodAction_levelPeriodPolynomial hk hw hp hpN hξ.mapDomainLinearMap_parityConj f
  rw [levelPeriodAction_mapDomainLinearMap_parityConj, mul_apply_eq_comp, mul_apply_eq_comp] at h2
  have hpar_inv : ∀ G : InducedBinaryForms N ℂ w,
      levelParityAction N ℂ w (levelParityAction N ℂ w G) = G := fun G ↦
    congrArg (fun M : Module.End ℂ _ ↦ M G) (levelParity_sq (N := N) (K := ℂ) w)
  have hpar_eq : levelPeriodAction hw
      (by rw [Int.cast_natCast, ZMod.isUnit_iff_coprime]; exact hpN) ξ
      (levelParityAction N ℂ w (levelPeriodPolynomial hk f).1) =
      levelParityAction N ℂ w
        (levelPeriodPolynomial hk
          (cuspFormCharSpaceOneEquiv N k
            (heckeRingHomCuspCharSpace k (1 : (ZMod N)ˣ →* ℂˣ)
              (heckeTCompositeGamma0 N p) ((cuspFormCharSpaceOneEquiv N k).symm f)))).1 := by
    rw [← h2, hpar_inv]
  change levelPeriodAction hw _ ξ ((2 : ℂ)⁻¹ • (_ - _)) = (2 : ℂ)⁻¹ • (_ - _)
  rw [_root_.map_smul, map_sub, h1, hpar_eq]

end HeckeEquivariance

/-! ### Section 3: Boundary Period Subspace and `(1 + p^(w + 1))`-Eigenvalues -/

section BoundarySubspace

/-- Unit-invariant cusp denominator `gcd(c.val, N)` of `[c : d] ∈ ProjLineZMod N`. -/
@[expose]
def cuspDenomGcd {N : ℕ} (L : ProjLineZMod N) : ℕ :=
  Quotient.liftOn' L (fun v ↦ Nat.gcd v.1.1.val N) fun v₁ v₂ h ↦ by
    obtain ⟨u, hu⟩ := MulAction.orbitRel_apply.mp h
    have hx : (u : ZMod N) * v₂.1.1 = v₁.1.1 := congrArg (fun q : AdmissiblePair N ↦ q.1.1) hu
    have hdvd1 : Nat.gcd v₂.1.1.val N ∣ Nat.gcd v₁.1.1.val N := by
      rw [← hx, ZMod.val_mul]
      exact Nat.dvd_gcd
        ((Nat.dvd_mod_iff (Nat.gcd_dvd_right _ _)).mpr
          (dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) _))
        (Nat.gcd_dvd_right _ _)
    have hx' : (u⁻¹ : (ZMod N)ˣ).val * v₁.1.1 = v₂.1.1 := by
      rw [← hx, ← mul_assoc, Units.inv_mul, one_mul]
    have hdvd2 : Nat.gcd v₁.1.1.val N ∣ Nat.gcd v₂.1.1.val N := by
      rw [← hx', ZMod.val_mul]
      exact Nat.dvd_gcd
        ((Nat.dvd_mod_iff (Nat.gcd_dvd_right _ _)).mpr
          (dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) _))
        (Nat.gcd_dvd_right _ _)
    exact Nat.dvd_antisymm hdvd2 hdvd1

@[simp]
theorem cuspDenomGcd_mk {N : ℕ} (v : AdmissiblePair N) :
    cuspDenomGcd (ProjLineZMod.mk v) = Nat.gcd v.1.1.val N :=
  rfl

private lemma cuspDenomGcd_mulGL_upperTri {N : ℕ} [NeZero N] (L : ProjLineZMod N)
    (A : Matrix (Fin 2) (Fin 2) ℤ) (hA10 : A 1 0 = 0)
    (hdet : IsUnit ((A.det : ℤ) : ZMod N)) :
    cuspDenomGcd (L.mulGL (intMatToGL A.adjugate
      (by rw [det_adjugate_fin_two_int]; exact hdet))) = cuspDenomGcd L := by
  induction L using Quotient.inductionOn' with | h v =>
  rw [← ProjLineZMod.mk_def, ProjLineZMod.mulGL_mk, cuspDenomGcd_mk, cuspDenomGcd_mk]
  have hdetA : ((A.det : ℤ) : ZMod N) = (A 0 0 : ZMod N) * (A 1 1 : ZMod N) := by
    rw [Matrix.det_fin_two, hA10]; simp
  have hu11 : IsUnit ((A 1 1 : ZMod N)) := by
    rw [hdetA] at hdet; exact isUnit_of_mul_isUnit_right hdet
  obtain ⟨u, hu⟩ := hu11
  have hfst : (v.mulGL (intMatToGL A.adjugate
      (by rw [det_adjugate_fin_two_int]; exact hdet))).1.1 = v.1.1 * (u : ZMod N) := by
    rw [AdmissiblePair.mulGL_fst, coe_intMatToGL]
    simp [Matrix.adjugate_fin_two, hA10, hu]
  rw [hfst, mul_comm]
  have hdvd (a x : ZMod N) : x.val.gcd N ∣ (a * x).val.gcd N := by
    rw [ZMod.val_mul]
    exact Nat.dvd_gcd ((Nat.dvd_mod_iff (Nat.gcd_dvd_right _ _)).mpr
      (dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) _)) (Nat.gcd_dvd_right _ _)
  refine Nat.dvd_antisymm ?_ (hdvd (u : ZMod N) v.1.1)
  simpa [Units.inv_mul_cancel_left] using hdvd (u⁻¹ : (ZMod N)ˣ) ((u : ZMod N) * v.1.1)

/-- Seed function `F_{N, e}(L) = Y^w` if `cuspDenomGcd L = e`, else `0`. -/
def boundarySeed (N e w : ℕ) : InducedBinaryForms N ℂ w :=
  fun L ↦ if cuspDenomGcd L = e then ⟨MvPolynomial.X 1 ^ w, isHomogeneous_X_pow 1 w⟩ else 0

private lemma levelSLRep_T_boundarySeed (N e w : ℕ) [NeZero N] :
    levelSLRep N ℂ w T (boundarySeed N e w) = boundarySeed N e w := by
  ext1 L
  simp only [levelSLRep_eq, levelMatrixRep_apply, boundarySeed]
  rw [cuspDenomGcd_mulGL_upperTri L T (by simp [coe_T]) (by rw [T.det_coe]; simp)]
  split_ifs
  · simpa [coe_T] using binaryFormRep_upperTriangular_X_one_pow (R := ℂ) (w := w)
      (M := (T : Matrix (Fin 2) (Fin 2) ℤ)) (by simp [coe_T])
  · exact map_zero _

/-- Boundary period polynomial `B_{N, e} = F_{N, e} - F_{N, e} ∣ S ∈ W_{N, w}^+(ℂ)`. -/
def boundaryPeriodPoly (N e w : ℕ) [NeZero N] (hw : Even w) :
    EvenLevelPeriodPolynomials N ℂ w :=
  ⟨boundarySeed N e w - levelSLRep N ℂ w S (boundarySeed N e w), by
    rw [mem_EvenLevelPeriodPolynomials_iff, mem_LevelPeriodPolynomials_iff]
    have hSS : levelSLRep N ℂ w S (levelSLRep N ℂ w S (boundarySeed N e w)) =
        boundarySeed N e w :=
      congrArg (fun M : Module.End ℂ _ ↦ M _) (levelSLRep_S_sq_of_even hw)
    have hU_eq_S : levelSLRep N ℂ w (T * S) (boundarySeed N e w) =
        levelSLRep N ℂ w S (boundarySeed N e w) := by
      rw [levelSLRep_mul, mul_apply_eq_comp, levelSLRep_T_boundarySeed]
    have hUU : ∀ G : InducedBinaryForms N ℂ w,
        levelSLRep N ℂ w (T * S)
          (levelSLRep N ℂ w (T * S) (levelSLRep N ℂ w (T * S) G)) = G :=
      fun G ↦ congrArg (fun M : Module.End ℂ _ ↦ M G) (levelSLRep_U_pow_three_of_even hw)
    have hpar_seed : levelParityAction N ℂ w (boundarySeed N e w) = boundarySeed N e w := by
      ext1 L
      simp only [levelParityAction_eq, levelMatrixRep_apply, boundarySeed]
      rw [cuspDenomGcd_mulGL_upperTri L !![-1, 0; 0, 1] rfl (by simp [Matrix.det_fin_two])]
      split_ifs
      · apply Subtype.ext; rw [coe_binaryFormRep_apply]; simp [Fin.sum_univ_two]
      · exact map_zero _
    have hpar_S : levelParityAction N ℂ w (levelSLRep N ℂ w S (boundarySeed N e w)) =
        levelSLRep N ℂ w S (boundarySeed N e w) := by
      have hP : IsUnit (((!![-1, 0; 0, (1 : ℤ)]).det : ℤ) : ZMod N) := by
        simp [Matrix.det_fin_two]
      have hS : IsUnit (((S : Matrix (Fin 2) (Fin 2) ℤ).det : ℤ) : ZMod N) := by
        rw [S.det_coe]; simp
      have hSP : (S : Matrix (Fin 2) (Fin 2) ℤ) * !![-1, 0; 0, 1] =
          -(!![-1, 0; 0, 1] * (S : Matrix (Fin 2) (Fin 2) ℤ)) := by
        ext i j; fin_cases i <;> fin_cases j <;> simp
      have hop : levelParityAction N ℂ w * levelSLRep N ℂ w S =
          levelSLRep N ℂ w S * levelParityAction N ℂ w := by
        rw [levelParityAction_eq, levelSLRep_eq, ← levelMatrixRep_mul _ _ hS hP,
          levelMatrixRep_congr hSP _
            (by rw [Matrix.det_neg, Fintype.card_fin, even_two.neg_one_pow, one_mul,
              Matrix.det_mul, Int.cast_mul]; exact hP.mul hS),
          levelMatrixRep_neg_of_even hw _ (by rw [Matrix.det_mul, Int.cast_mul]; exact hP.mul hS),
          levelMatrixRep_mul _ _ hP hS]
      rw [← mul_apply_eq_comp, hop, mul_apply_eq_comp, hpar_seed]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [map_sub, hSS]; abel
    · have h1 : boundarySeed N e w - levelSLRep N ℂ w S (boundarySeed N e w) =
          boundarySeed N e w - levelSLRep N ℂ w (T * S) (boundarySeed N e w) := by rw [hU_eq_S]
      rw [h1, map_sub, map_sub, hUU]; abel
    · rw [map_sub, hpar_seed, hpar_S]⟩

/-- Every solution `ξ` of `PeriodRelation ℂ p` (`gcd(p, N) = 1`) acts on `B_{N, e}` with
eigenvalue `(1 + p ^ (w + 1))`. -/
theorem levelPeriodAction_boundaryPeriodPoly {N e w : ℕ} [NeZero N] (hw : Even w) {p : ℕ}
    (hp : p.Prime) (hpN : Nat.Coprime p N) {ξ : ℂ[TraceFormulaMatrixModule p]}
    (hξ : PeriodRelation ℂ p ξ) :
    levelPeriodAction hw (by rw [Int.cast_natCast, ZMod.isUnit_iff_coprime]; exact hpN)
        ξ (boundaryPeriodPoly N e w hw).1 =
      (1 + (p : ℂ) ^ (w + 1)) • (boundaryPeriodPoly N e w hw).1 := by
  have hnu : IsUnit (((p : ℤ) : ZMod N)) := by
    rw [Int.cast_natCast, ZMod.isUnit_iff_coprime]; exact hpN
  let _ : NeZero p := ⟨hp.ne_zero⟩
  have hup_seed : levelPeriodAction hw hnu (upperTriangularSum ℂ p) (boundarySeed N e w) =
      (σ (w + 1) p : ℂ) • boundarySeed N e w := by
    ext1 L
    rw [upperTriangularSum_eq_sum_reps, map_sum, LinearMap.sum_apply, Finset.sum_apply,
      Pi.smul_apply]
    have hterm (A : FixedDetMatrices.reps (p : ℤ)) :
        (levelPeriodAction hw hnu (single (TraceFormulaMatrixModule.mk A.1) 1)
          (boundarySeed N e w)) L =
        if cuspDenomGcd L = e then
          (A.1.1 1 1 : ℂ) ^ w • ⟨MvPolynomial.X 1 ^ w, isHomogeneous_X_pow 1 w⟩
        else 0 := by
      rw [levelPeriodAction_single_mk, one_smul, levelMatrixRep_apply, boundarySeed,
        cuspDenomGcd_mulGL_upperTri L A.1.1 A.2.1 (by rw [A.1.2]; exact hnu)]
      split_ifs
      · exact binaryFormRep_upperTriangular_X_one_pow A.2.1
      · exact map_zero _
    simp_rw [hterm]
    dsimp only [boundarySeed]
    split_ifs
    · have h1 := periodAction_upperTriangularSum_X_one_pow (R := ℂ) hw p
      rw [upperTriangularSum_eq_sum_reps, map_sum, LinearMap.sum_apply] at h1
      have h2 (A : FixedDetMatrices.reps (p : ℤ)) :
          periodAction (R := ℂ) hw (single (TraceFormulaMatrixModule.mk A.1) 1)
            ⟨MvPolynomial.X 1 ^ w, isHomogeneous_X_pow 1 w⟩ =
          (A.1.1 1 1 : ℂ) ^ w • ⟨MvPolynomial.X 1 ^ w, isHomogeneous_X_pow 1 w⟩ := by
        rw [periodAction_single, one_smul, binaryFormAction_mk,
          binaryFormRep_upperTriangular_X_one_pow A.2.1]
      simp_rw [h2] at h1
      exact h1
    · simp
  obtain ⟨ζ, hζ⟩ := periodRelation_iff.mp hξ
  have hrel := congrArg (fun θ ↦ levelPeriodAction hw hnu θ (boundarySeed N e w)) hζ
  simp only [LinearMap.sub_apply, one_apply_eq_self, map_sub, levelPeriodAction_ofMulAction,
    levelPeriodAction_ofMulAction_op, mul_apply_eq_comp, levelSLRep_T_boundarySeed,
    sub_self] at hrel
  have hlhs : levelPeriodAction hw hnu ξ (boundarySeed N e w) -
      levelPeriodAction hw hnu ξ (levelSLRep N ℂ w S (boundarySeed N e w)) =
      (σ (w + 1) p : ℂ) • (boundarySeed N e w - levelSLRep N ℂ w S (boundarySeed N e w)) := by
    rw [hup_seed, _root_.map_smul, ← smul_sub] at hrel
    exact sub_eq_zero.mp hrel.symm
  have hsig : (σ (w + 1) p : ℂ) = 1 + (p : ℂ) ^ (w + 1) := by
    rw [ArithmeticFunction.sigma_apply, hp.divisors, Finset.sum_pair hp.ne_one.symm, one_pow]
    push_cast; ring
  change levelPeriodAction hw hnu ξ
    (boundarySeed N e w - levelSLRep N ℂ w S (boundarySeed N e w)) = _
  rw [map_sub, hlhs, hsig]
  rfl

private def mkProjLinePair {N : ℕ} (c d : ZMod N) (h : ∃ a b : ZMod N, a * c + b * d = 1) :
    ProjLineZMod N :=
  ProjLineZMod.mk ⟨(c, d), h⟩

private lemma coe_boundaryPeriodPoly_apply {N e w : ℕ} [NeZero N] (hw : Even w)
    (L : ProjLineZMod N) :
    (((boundaryPeriodPoly N e w hw).1 L).1) =
      (if cuspDenomGcd L = e then MvPolynomial.X 1 ^ w else 0) -
        if cuspDenomGcd (L.mulGL (intMatToGL (S : Matrix (Fin 2) (Fin 2) ℤ).adjugate
            (by rw [det_adjugate_fin_two_int, S.det_coe]; simp))) = e then
          (binaryFormRep ℂ w (op (S : Matrix (Fin 2) (Fin 2) ℤ))
            ⟨MvPolynomial.X 1 ^ w, isHomogeneous_X_pow 1 w⟩).1
        else 0 := by
  simp only [boundaryPeriodPoly, Submodule.coe_sub, Pi.sub_apply, levelSLRep_eq,
    levelMatrixRep_apply, boundarySeed]
  split_ifs <;> simp

private def ev10Map : MvPolynomial (Fin 2) ℂ →ₗ[ℂ] ℂ :=
  (MvPolynomial.aeval ![1, (0 : ℂ)]).toLinearMap

private def ev01Map : MvPolynomial (Fin 2) ℂ →ₗ[ℂ] ℂ :=
  (MvPolynomial.aeval ![0, (1 : ℂ)]).toLinearMap

@[simp] private lemma ev01Map_X1_pow (w : ℕ) : ev01Map (MvPolynomial.X 1 ^ w) = 1 := by
  simp [ev01Map]

@[simp] private lemma ev10Map_X1_pow {w : ℕ} (hw₀ : w ≠ 0) :
    ev10Map (MvPolynomial.X 1 ^ w) = 0 := by simp [ev10Map, zero_pow hw₀]

@[simp] private lemma ev01Map_X0_pow {w : ℕ} (hw₀ : w ≠ 0) :
    ev01Map (MvPolynomial.X 0 ^ w) = 0 := by simp [ev01Map, zero_pow hw₀]

@[simp] private lemma ev10Map_X0_pow (w : ℕ) : ev10Map (MvPolynomial.X 0 ^ w) = 1 := by
  simp [ev10Map]

private lemma S_X1_pow_eq (w : ℕ) :
    ((binaryFormRep ℂ w (op (S : Matrix (Fin 2) (Fin 2) ℤ))
      ⟨MvPolynomial.X 1 ^ w, isHomogeneous_X_pow 1 w⟩).1) = MvPolynomial.X 0 ^ w := by
  rw [coe_binaryFormRep_apply]; simp [Fin.sum_univ_two]

theorem linearIndependent_boundaryPeriodPoly_four {w : ℕ} (hw : Even w) (hw₀ : w ≠ 0) :
    LinearIndependent ℂ (fun i : Fin 3 ↦ boundaryPeriodPoly 4 (![1, 2, 4] i) w hw) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  let L₁ : ProjLineZMod 4 := mkProjLinePair 1 0 ⟨1, 0, by decide⟩
  let L₂ : ProjLineZMod 4 := mkProjLinePair 2 1 ⟨0, 1, by decide⟩
  let L₄ : ProjLineZMod 4 := mkProjLinePair 0 1 ⟨0, 1, by decide⟩
  let L₁₂ : ProjLineZMod 4 := mkProjLinePair (-1) 2 ⟨-1, 0, by decide⟩
  have hval (L : ProjLineZMod 4) (P : MvPolynomial (Fin 2) ℂ →ₗ[ℂ] ℂ) :
      c 0 * P (((boundaryPeriodPoly 4 1 w hw).1 L).1) +
        c 1 * P (((boundaryPeriodPoly 4 2 w hw).1 L).1) +
        c 2 * P (((boundaryPeriodPoly 4 4 w hw).1 L).1) = 0 := by
    have h0 := congrArg (fun x : EvenLevelPeriodPolynomials 4 ℂ w ↦ P ((x.1 L).1)) hc
    simpa [Fin.sum_univ_three, map_add, _root_.map_smul, add_assoc] using h0
  have hS_L₂ : L₂.mulGL (intMatToGL (S : Matrix (Fin 2) (Fin 2) ℤ).adjugate
      (by rw [det_adjugate_fin_two_int, S.det_coe]; simp)) = L₁₂ := by
    dsimp only [L₂, L₁₂, mkProjLinePair]; rw [ProjLineZMod.mulGL_mk]
    refine ProjLineZMod.mk_eq_mk_iff.mpr ⟨1, Subtype.ext (Prod.ext ?_ ?_)⟩ <;>
      simp [AdmissiblePair.mulGL_fst, AdmissiblePair.mulGL_snd, Matrix.adjugate_fin_two]
  have hS_L₄ : L₄.mulGL (intMatToGL (S : Matrix (Fin 2) (Fin 2) ℤ).adjugate
      (by rw [det_adjugate_fin_two_int, S.det_coe]; simp)) = L₁ := by
    dsimp only [L₁, L₄, mkProjLinePair]; rw [ProjLineZMod.mulGL_mk]
    refine ProjLineZMod.mk_eq_mk_iff.mpr ⟨-1, Subtype.ext (Prod.ext ?_ ?_)⟩ <;>
      simp [AdmissiblePair.mulGL_fst, AdmissiblePair.mulGL_snd, Matrix.adjugate_fin_two]
  have hg₁ : cuspDenomGcd L₁ = 1 := by dsimp [L₁, mkProjLinePair]; decide
  have hg₂ : cuspDenomGcd L₂ = 2 := by dsimp [L₂, mkProjLinePair]; decide
  have hg₄ : cuspDenomGcd L₄ = 4 := by dsimp [L₄, mkProjLinePair]; decide
  have hg₁₂ : cuspDenomGcd L₁₂ = 1 := by dsimp [L₁₂, mkProjLinePair]; decide
  have hc2 := hval L₄ ev01Map
  simp_rw [coe_boundaryPeriodPoly_apply, S_X1_pow_eq, hS_L₄, hg₄, hg₁] at hc2
  norm_num [map_sub, map_zero, ev01Map_X1_pow, ev01Map_X0_pow hw₀] at hc2
  have hc1 := hval L₂ ev01Map
  simp_rw [coe_boundaryPeriodPoly_apply, S_X1_pow_eq, hS_L₂, hg₂, hg₁₂] at hc1
  norm_num [map_sub, map_zero, ev01Map_X1_pow, ev01Map_X0_pow hw₀] at hc1
  have hc0 := hval L₄ ev10Map
  simp_rw [coe_boundaryPeriodPoly_apply, S_X1_pow_eq, hS_L₄, hg₄, hg₁] at hc0
  norm_num [map_sub, map_zero, ev10Map_X1_pow hw₀, ev10Map_X0_pow] at hc0
  intro i; fin_cases i
  · exact hc0
  · exact hc1
  · exact hc2

theorem linearIndependent_boundaryPeriodPoly_eight {w : ℕ} (hw : Even w) (hw₀ : w ≠ 0) :
    LinearIndependent ℂ (fun i : Fin 4 ↦ boundaryPeriodPoly 8 (![1, 2, 4, 8] i) w hw) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  let L₁ : ProjLineZMod 8 := mkProjLinePair 1 0 ⟨1, 0, by decide⟩
  let L₂ : ProjLineZMod 8 := mkProjLinePair 2 1 ⟨0, 1, by decide⟩
  let L₄ : ProjLineZMod 8 := mkProjLinePair 4 1 ⟨0, 1, by decide⟩
  let L₈ : ProjLineZMod 8 := mkProjLinePair 0 1 ⟨0, 1, by decide⟩
  let L₁₂ : ProjLineZMod 8 := mkProjLinePair (-1) 2 ⟨-1, 0, by decide⟩
  let L₁₄ : ProjLineZMod 8 := mkProjLinePair (-1) 4 ⟨-1, 0, by decide⟩
  have hval (L : ProjLineZMod 8) (P : MvPolynomial (Fin 2) ℂ →ₗ[ℂ] ℂ) :
      c 0 * P (((boundaryPeriodPoly 8 1 w hw).1 L).1) +
        c 1 * P (((boundaryPeriodPoly 8 2 w hw).1 L).1) +
        c 2 * P (((boundaryPeriodPoly 8 4 w hw).1 L).1) +
        c 3 * P (((boundaryPeriodPoly 8 8 w hw).1 L).1) = 0 := by
    have h0 := congrArg (fun x : EvenLevelPeriodPolynomials 8 ℂ w ↦ P ((x.1 L).1)) hc
    simpa [Fin.sum_univ_four, map_add, _root_.map_smul, add_assoc] using h0
  have hS_L₂ : L₂.mulGL (intMatToGL (S : Matrix (Fin 2) (Fin 2) ℤ).adjugate
      (by rw [det_adjugate_fin_two_int, S.det_coe]; simp)) = L₁₂ := by
    dsimp only [L₂, L₁₂, mkProjLinePair]; rw [ProjLineZMod.mulGL_mk]
    refine ProjLineZMod.mk_eq_mk_iff.mpr ⟨1, Subtype.ext (Prod.ext ?_ ?_)⟩ <;>
      simp [AdmissiblePair.mulGL_fst, AdmissiblePair.mulGL_snd, Matrix.adjugate_fin_two]
  have hS_L₄ : L₄.mulGL (intMatToGL (S : Matrix (Fin 2) (Fin 2) ℤ).adjugate
      (by rw [det_adjugate_fin_two_int, S.det_coe]; simp)) = L₁₄ := by
    dsimp only [L₄, L₁₄, mkProjLinePair]; rw [ProjLineZMod.mulGL_mk]
    refine ProjLineZMod.mk_eq_mk_iff.mpr ⟨1, Subtype.ext (Prod.ext ?_ ?_)⟩ <;>
      simp [AdmissiblePair.mulGL_fst, AdmissiblePair.mulGL_snd, Matrix.adjugate_fin_two]
  have hS_L₈ : L₈.mulGL (intMatToGL (S : Matrix (Fin 2) (Fin 2) ℤ).adjugate
      (by rw [det_adjugate_fin_two_int, S.det_coe]; simp)) = L₁ := by
    dsimp only [L₁, L₈, mkProjLinePair]; rw [ProjLineZMod.mulGL_mk]
    refine ProjLineZMod.mk_eq_mk_iff.mpr ⟨-1, Subtype.ext (Prod.ext ?_ ?_)⟩ <;>
      simp [AdmissiblePair.mulGL_fst, AdmissiblePair.mulGL_snd, Matrix.adjugate_fin_two]
  have hg₁ : cuspDenomGcd L₁ = 1 := by dsimp [L₁, mkProjLinePair]; decide
  have hg₂ : cuspDenomGcd L₂ = 2 := by dsimp [L₂, mkProjLinePair]; decide
  have hg₄ : cuspDenomGcd L₄ = 4 := by dsimp [L₄, mkProjLinePair]; decide
  have hg₈ : cuspDenomGcd L₈ = 8 := by dsimp [L₈, mkProjLinePair]; decide
  have hg₁₂ : cuspDenomGcd L₁₂ = 1 := by dsimp [L₁₂, mkProjLinePair]; decide
  have hg₁₄ : cuspDenomGcd L₁₄ = 1 := by dsimp [L₁₄, mkProjLinePair]; decide
  have hc3 := hval L₈ ev01Map
  simp_rw [coe_boundaryPeriodPoly_apply, S_X1_pow_eq, hS_L₈, hg₈, hg₁] at hc3
  norm_num [map_sub, map_zero, ev01Map_X1_pow, ev01Map_X0_pow hw₀] at hc3
  have hc2 := hval L₄ ev01Map
  simp_rw [coe_boundaryPeriodPoly_apply, S_X1_pow_eq, hS_L₄, hg₄, hg₁₄] at hc2
  norm_num [map_sub, map_zero, ev01Map_X1_pow, ev01Map_X0_pow hw₀] at hc2
  have hc1 := hval L₂ ev01Map
  simp_rw [coe_boundaryPeriodPoly_apply, S_X1_pow_eq, hS_L₂, hg₂, hg₁₂] at hc1
  norm_num [map_sub, map_zero, ev01Map_X1_pow, ev01Map_X0_pow hw₀] at hc1
  have hc0 := hval L₈ ev10Map
  simp_rw [coe_boundaryPeriodPoly_apply, S_X1_pow_eq, hS_L₈, hg₈, hg₁] at hc0
  norm_num [map_sub, map_zero, ev10Map_X1_pow hw₀, ev10Map_X0_pow] at hc0
  intro i; fin_cases i
  · exact hc0
  · exact hc1
  · exact hc2
  · exact hc3

end BoundarySubspace

/-! ### Section 4: Explicit Eta-Quotient Cusp-Form Bases at Levels 4 and 8 -/

section EtaBases

/-- Bundled `Γ₀(N)` cusp form built from a Newman eta quotient with positive Ligozat orders. -/
def etaQuotientCuspForm {r : ℕ → ℤ} {N : ℕ} [NeZero N] {k : ℤ}
    (hN : IsNewmanEtaQuotient r N k) (hsq : IsSquare (etaQuotientDisc r N k))
    (hord : ∀ c ∈ N.divisors, 0 < ligozatCuspOrder r N c) :
    CuspForm ((Gamma0 N).map (mapGL ℝ)) k where
  toFun := etaQuotient r N
  slash_action_eq' := by
    rintro _ ⟨γ, hγ, rfl⟩
    have halg : algebraMap ℤ ℝ = Int.castRingHom ℝ := RingHom.ext fun _ ↦ rfl
    rw [Matrix.SpecialLinearGroup.mapGL, MonoidHom.comp_apply, halg, ← ModularForm.SL_slash]
    exact etaQuotient_slash_Gamma0_of_isSquare hN hsq hγ
  holo' := etaQuotient_mdifferentiable r N
  zero_at_cusps' hc :=
    etaQuotient_isZeroAt_cusps hN.sum_eq hord (hc.mono (Subgroup.map_le_range _ _))

private lemma linearIndependent_of_triangular_qExpansion {N n : ℕ} {k : ℤ}
    (F : Fin n → CuspForm ((Gamma0 N).map (mapGL ℝ)) k)
    (hlt : ∀ i j : Fin n, j < i → (qExpansion 1 (F i)).coeff ((j : ℕ) + 1) = 0)
    (hdiag : ∀ i : Fin n, (qExpansion 1 (F i)).coeff ((i : ℕ) + 1) = 1) :
    LinearIndependent ℂ F := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have h1 : (1 : ℝ) ∈ ((Gamma0 N).map (mapGL ℝ)).strictPeriods :=
    (Gamma1_map_le_Gamma0_map N) (one_mem_strictPeriods_Gamma1_map N)
  have hcoeff (m : ℕ) : ∑ i : Fin n, c i * (qExpansion 1 (F i)).coeff m = 0 := by
    have hq := congrArg (fun f : CuspForm ((Gamma0 N).map (mapGL ℝ)) k ↦
      CuspForm.qExpansionCoeffₗ (k := k) one_pos h1 m f) hc
    rw [map_sum, map_zero] at hq
    simpa [CuspForm.qExpansionCoeffₗ_apply] using hq
  intro i
  induction h_idx : (i : ℕ) using Nat.strong_induction_on generalizing i with
  | ind m ih =>
    have hm := hcoeff (m + 1)
    rw [Finset.sum_eq_single i] at hm
    · rw [← h_idx, hdiag i, mul_one] at hm; exact hm
    · intro b _ hbi
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hbi) with hlt_b | hgt_b
      · rw [ih b.1 (h_idx ▸ hlt_b) b rfl, zero_mul]
      · have hij : i < b := Fin.lt_def.mpr (h_idx ▸ hgt_b)
        rw [← h_idx, hlt b i hij, mul_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi

private def rFourExp (m b c : ℕ) : ℤ :=
  if c = 1 then 8 * ((m : ℤ) - 3 - b)
  else if c = 2 then 24 - 4 * (m : ℤ)
  else if c = 4 then 8 * (b : ℤ)
  else 0

private lemma divisors_four : (4 : ℕ).divisors = {1, 2, 4} := by decide

private lemma divisors_eight : (8 : ℕ).divisors = {1, 2, 4, 8} := by decide

theorem finrank_cuspForm_gamma0_four_ge {w : ℕ} (hw : Even w) (hw₀ : w ≠ 0) :
    w / 2 - 1 ≤
      finrank ℂ (CuspForm ((Gamma0 4).map (mapGL ℝ)) ((w + 2 : ℕ) : ℤ)) := by
  obtain ⟨m', rfl⟩ := hw
  have hm' : 1 ≤ m' := by omega
  set m := m' + 1
  have hm_eq : m' + m' + 2 = 2 * m := by omega
  have hcnt : (m' + m') / 2 - 1 = m - 2 := by omega
  rw [hcnt, hm_eq]
  rcases le_or_gt m 2 with hm2 | hm3
  · rw [show m - 2 = 0 by omega]; exact Nat.zero_le _
  · let B (b : Fin (m - 2)) : CuspForm ((Gamma0 4).map (mapGL ℝ)) ((2 * m : ℕ) : ℤ) :=
      etaQuotientCuspForm (r := rFourExp m b.1) (N := 4) (k := ((2 * m : ℕ) : ℤ))
        (by
          refine ⟨by decide, ?_, ?_, ?_⟩
          · rw [divisors_four]; simp [rFourExp]; omega
          · refine ⟨(b.1 : ℤ) + 1, ?_⟩
            rw [divisors_four]; simp [rFourExp]; ring
          · refine ⟨(m : ℤ) - 2 - b.1, ?_⟩
            rw [divisors_four]; simp [rFourExp]; ring)
        (by
          refine ⟨1, ?_⟩
          rw [etaQuotientDisc_def, divisors_four]
          have hev : Even (((2 * m : ℕ) : ℤ).natAbs) := by simp
          rw [hev.neg_one_pow]
          have hmod1 : rFourExp m b.1 1 % 2 = 0 :=
            Int.emod_eq_zero_of_dvd ⟨4 * ((m : ℤ) - 3 - b.1), by dsimp [rFourExp]; ring⟩
          have hmod2 : rFourExp m b.1 2 % 2 = 0 :=
            Int.emod_eq_zero_of_dvd ⟨12 - 2 * (m : ℤ), by dsimp [rFourExp]; ring⟩
          have hmod4 : rFourExp m b.1 4 % 2 = 0 :=
            Int.emod_eq_zero_of_dvd ⟨4 * (b.1 : ℤ), by dsimp [rFourExp]; ring⟩
          simp [hmod1, hmod2, hmod4])
        (by
          intro c hc
          rw [divisors_four] at hc
          have hb_lt : b.1 < m - 2 := b.2
          have h1 : (1 : ℚ) ≤ (m : ℚ) - 2 - (b.1 : ℚ) := by
            have hz : (1 : ℤ) ≤ (m : ℤ) - 2 - (b.1 : ℤ) := by omega
            have hq : ((1 : ℤ) : ℚ) ≤ (((m : ℤ) - 2 - (b.1 : ℤ) : ℤ) : ℚ) := Int.cast_le.mpr hz
            push_cast at hq; exact hq
          have h0 : (0 : ℚ) ≤ (b.1 : ℚ) := Nat.cast_nonneg _
          rcases Finset.mem_insert.mp hc with rfl | hc
          · have heq : ligozatCuspOrder (rFourExp m b.1) 4 1 = ((m : ℚ) - 2 - b.1) / 4 := by
              rw [ligozatCuspOrder_def, divisors_four]; norm_num [rFourExp]; ring
            rw [heq]; linarith
          · rcases Finset.mem_insert.mp hc with rfl | hc
            · have heq : ligozatCuspOrder (rFourExp m b.1) 4 2 = 1 := by
                rw [ligozatCuspOrder_def, divisors_four]; norm_num [rFourExp]; ring
              rw [heq]; norm_num
            · rw [Finset.mem_singleton.mp hc]
              have heq : ligozatCuspOrder (rFourExp m b.1) 4 4 = (b.1 : ℚ) + 1 := by
                rw [ligozatCuspOrder_def, divisors_four]; norm_num [rFourExp]; ring
              rw [heq]; linarith)
    have hv (b : Fin (m - 2)) :
        ∑ d ∈ (4 : ℕ).divisors, (d : ℤ) * rFourExp m b.1 d = 24 * ((b.1 + 1 : ℕ) : ℤ) := by
      rw [divisors_four]; simp [rFourExp]; ring
    have hli : LinearIndependent ℂ B :=
      linearIndependent_of_triangular_qExpansion B
        (fun i j hij ↦ etaQuotient_qExpansion_coeff_of_lt (hv i) (by omega))
        (fun i ↦ etaQuotient_qExpansion_coeff_leading (hv i))
    simpa using hli.fintype_card_le_finrank

private def rEightExp (m q e c : ℕ) : ℤ :=
  if c = 1 then 8 * ((m : ℤ) - 2 - q - e)
  else if c = 2 then 4 - 4 * ((m : ℤ) - 2 - q - e) - 4 * (e : ℤ)
  else if c = 4 then 4 + 8 * (e : ℤ) - 4 * (q : ℤ)
  else if c = 8 then 8 * (q : ℤ)
  else 0

theorem finrank_cuspForm_gamma0_eight_ge {w : ℕ} (hw : Even w) (_hw₀ : w ≠ 0) :
    w - 1 ≤
      finrank ℂ (CuspForm ((Gamma0 8).map (mapGL ℝ)) ((w + 2 : ℕ) : ℤ)) := by
  obtain ⟨m', rfl⟩ := hw
  have hm' : 1 ≤ m' := by omega
  set m := m' + 1
  have hm_eq : m' + m' + 2 = 2 * m := by omega
  have hcnt : (m' + m') - 1 = 2 * m - 3 := by omega
  rw [hcnt, hm_eq]
  let B (j : Fin (2 * m - 3)) : CuspForm ((Gamma0 8).map (mapGL ℝ)) ((2 * m : ℕ) : ℤ) :=
    etaQuotientCuspForm (r := rEightExp m (j.1 / 2) (j.1 % 2)) (N := 8) (k := ((2 * m : ℕ) : ℤ))
      (by
        refine ⟨by decide, ?_, ?_, ?_⟩
        · rw [divisors_eight]; simp [rEightExp]; omega
        · refine ⟨(j.1 : ℤ) + 1, ?_⟩
          have hj_div : 2 * (j.1 / 2) + j.1 % 2 = j.1 := Nat.div_add_mod j.1 2
          rw [divisors_eight]; simp [rEightExp]; omega
        · refine ⟨1 + 2 * ((m : ℤ) - 2 - (j.1 / 2 : ℕ) - (j.1 % 2 : ℕ)), ?_⟩
          rw [divisors_eight]; simp [rEightExp]; ring)
      (by
        refine ⟨1, ?_⟩
        rw [etaQuotientDisc_def, divisors_eight]
        have hev : Even (((2 * m : ℕ) : ℤ).natAbs) := by simp
        rw [hev.neg_one_pow]
        set q : ℕ := j.1 / 2; set e : ℕ := j.1 % 2
        have hmod1 : rEightExp m q e 1 % 2 = 0 :=
          Int.emod_eq_zero_of_dvd ⟨4 * ((m : ℤ) - 2 - q - e), by dsimp [rEightExp]; ring⟩
        have hmod2 : rEightExp m q e 2 % 2 = 0 :=
          Int.emod_eq_zero_of_dvd
            ⟨2 - 2 * ((m : ℤ) - 2 - q - e) - 2 * (e : ℤ), by dsimp [rEightExp]; ring⟩
        have hmod4 : rEightExp m q e 4 % 2 = 0 :=
          Int.emod_eq_zero_of_dvd ⟨2 + 4 * (e : ℤ) - 2 * (q : ℤ), by dsimp [rEightExp]; ring⟩
        have hmod8 : rEightExp m q e 8 % 2 = 0 :=
          Int.emod_eq_zero_of_dvd ⟨4 * (q : ℤ), by dsimp [rEightExp]; ring⟩
        simp [hmod1, hmod2, hmod4, hmod8])
      (by
        intro c hc
        rw [divisors_eight] at hc
        set q : ℕ := j.1 / 2; set e : ℕ := j.1 % 2
        have hj_lt : j.1 < 2 * m - 3 := j.2
        have ha_nn : (0 : ℚ) ≤ (m : ℚ) - 2 - (q : ℚ) - (e : ℚ) := by
          have hz : (0 : ℤ) ≤ (m : ℤ) - 2 - q - e := by omega
          have hq : ((0 : ℤ) : ℚ) ≤ (((m : ℤ) - 2 - q - e : ℤ) : ℚ) := Int.cast_le.mpr hz
          push_cast at hq; exact hq
        have hb_nn : (0 : ℚ) ≤ (q : ℚ) := Nat.cast_nonneg _
        have he_nn : (0 : ℚ) ≤ (e : ℚ) := Nat.cast_nonneg _
        rcases Finset.mem_insert.mp hc with rfl | hc
        · have heq : ligozatCuspOrder (rEightExp m q e) 8 1 =
              ((m : ℚ) - 2 - q - e) / 4 + 1 / 8 := by
            rw [ligozatCuspOrder_def, divisors_eight]; norm_num [rEightExp]; ring
          rw [heq]; linarith
        · rcases Finset.mem_insert.mp hc with rfl | hc
          · have heq : ligozatCuspOrder (rEightExp m q e) 8 2 = 1 / 2 := by
              rw [ligozatCuspOrder_def, divisors_eight]; norm_num [rEightExp]; ring
            rw [heq]; norm_num
          · rcases Finset.mem_insert.mp hc with rfl | hc
            · have heq : ligozatCuspOrder (rEightExp m q e) 8 4 = 1 + (e : ℚ) := by
                rw [ligozatCuspOrder_def, divisors_eight]; norm_num [rEightExp]; ring
              rw [heq]; linarith
            · rw [Finset.mem_singleton.mp hc]
              have heq : ligozatCuspOrder (rEightExp m q e) 8 8 =
                  1 + (e : ℚ) + 2 * (q : ℚ) := by
                rw [ligozatCuspOrder_def, divisors_eight]; norm_num [rEightExp]; ring
              rw [heq]; linarith)
  have hv (j : Fin (2 * m - 3)) :
      ∑ d ∈ (8 : ℕ).divisors, (d : ℤ) * rEightExp m (j.1 / 2) (j.1 % 2) d =
        24 * ((j.1 + 1 : ℕ) : ℤ) := by
    have hj_div : 2 * (j.1 / 2) + j.1 % 2 = j.1 := Nat.div_add_mod j.1 2
    rw [divisors_eight]; simp [rEightExp]; omega
  have hli : LinearIndependent ℂ B :=
    linearIndependent_of_triangular_qExpansion B
      (fun i j hij ↦ etaQuotient_qExpansion_coeff_of_lt (hv i) (by omega))
      (fun i ↦ etaQuotient_qExpansion_coeff_leading (hv i))
  simpa using hli.fintype_card_le_finrank

end EtaBases


end ModularForm
