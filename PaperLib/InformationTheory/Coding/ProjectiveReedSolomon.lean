module

public import PaperLib.InformationTheory.Coding.ReedSolomon
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

import Mathlib.FieldTheory.Finite.Basic
import TauCeti.FieldTheory.Finite.PowerSums
import TauCeti.LinearAlgebra.ExtendByZero

/-!
# Full-Field Reed–Solomon Duality and Projective Reed–Solomon Codes

This module develops full-field affine Reed–Solomon duality and projective (doubly-extended)
Reed–Solomon evaluation codes over the projective line $\mathbb{P}^1(F)$, together with their
monomial bases, Maximum Distance Separable (`IsMDS`) optimality, Euclidean self-family duality,
zero-extension and affine-restriction functoriality, and subcode lattice operations (`⊓` and `⊔`):

1. **Finite-field power sums and full-locus nodal weights**: `Coding.sum_pow_eq_ite_card_sub_one`
   and `Coding.grsNodalUnit_id` showing that the barycentric nodal weight on `id : F → F` equals
   `-1` at every point $a \in F$.
2. **Integer-indexed full-field affine Reed–Solomon codes**: `Coding.fullReedSolomonCode`, its
   parameters, `IsMDS` optimality, and unconditional Euclidean duality
   `(fullReedSolomonCode F k).euclideanDual = fullReedSolomonCode F (Fintype.card F - k)` for all
   $k \in \mathbb{Z}$.
3. **Projective line representatives and homogeneous bivariate evaluation**: normalized coordinates
   `Coding.p1Coords` on `Option F`, `Coding.optionEquivProjectiveLine :
   Option F ≃ Projectivization F (Fin 2 → F)` over any division ring, homogeneous evaluation
   `Coding.homogP1EvalLinearMap`, and monomial vectors `Coding.projMonomialVec`.
4. **Projective Reed–Solomon codes and lattice operations**: `Coding.zeroExtendOption` and
   `Coding.affineRestrictOption` (with `Coding.euclideanDual_zeroExtendOption`),
   `Coding.projReedSolomonCode`, `Coding.projReedSolomonBasis`, exact dimension and minimum
   Hamming distance, `IsMDS` optimality, unconditional Euclidean duality
   `Coding.euclideanDual_projReedSolomonCode`, intersection `Coding.projReedSolomonCode_inf`, sum
   `Coding.projReedSolomonCode_sup`, strict non-inclusion `Coding.not_projReedSolomonCode_le`,
   and concrete benchmarks over `ZMod 5`.

## Main declarations

* `Coding.sum_pow_eq_ite_card_sub_one`, `Coding.grsNodalUnit_id`, `Coding.grsCode_const_unit`.
* `Coding.fullReedSolomonCode`, `Coding.fullReedSolomonCode_of_nonpos`,
  `Coding.fullReedSolomonCode_coe_nat`, `Coding.fullReedSolomonCode_eq_top_of_card_le`,
  `Coding.fullReedSolomonCode_mono`, `Coding.finrank_fullReedSolomonCode`,
  `Coding.finrank_fullReedSolomonCode_eq_min`, `Coding.hammingMinDist_fullReedSolomonCode`,
  `Coding.isMDS_fullReedSolomonCode`, `Coding.euclideanDual_fullReedSolomonCode`.
* `Coding.p1Coords`, `Coding.optionEquivProjectiveLine`, `Coding.card_projectivization_fin_two`,
  `Coding.homogP1EvalLinearMap`, `Coding.projMonomialVec`, `Coding.range_homogP1EvalLinearMap`.
* `Coding.zeroExtendOption`, `Coding.affineRestrictOption`,
  `Coding.affineRestrictOption_zeroExtendOption`, `Coding.finrank_zeroExtendOption`,
  `Coding.euclideanDual_zeroExtendOption`.
* `Coding.projReedSolomonCode`, `Coding.projReedSolomonCode_of_nonpos`,
  `Coding.projReedSolomonCode_eq_span_projMonomialVec`,
  `Coding.projReedSolomonCode_eq_sup_zeroExtendOption`,
  `Coding.zeroExtendOption_fullReedSolomonCode_pred_le`,
  `Coding.affineRestrictOption_projReedSolomonCode`,
  `Coding.projReedSolomonCode_eq_top_of_card_add_one_le`,
  `Coding.linearIndependent_projMonomialVec`, `Coding.projReedSolomonBasis`,
  `Coding.finrank_projReedSolomonCode`, `Coding.finrank_projReedSolomonCode_eq_min`,
  `Coding.hammingMinDist_projReedSolomonCode`, `Coding.isMDS_projReedSolomonCode`,
  `Coding.euclideanDual_projReedSolomonCode`,
  `Coding.isSelfDual_projReedSolomonCode_of_two_mul_eq`, `Coding.projReedSolomonCode_inf`,
  `Coding.projReedSolomonCode_sup`, `Coding.not_projReedSolomonCode_le`.
* `Coding.isMDS_projReedSolomonCode_zmod_five`, `Coding.finrank_projReedSolomonCode_zmod_five`,
  `Coding.hammingMinDist_projReedSolomonCode_zmod_five`,
  `Coding.isSelfDual_projReedSolomonCode_zmod_five`,
  `Coding.not_projReedSolomonCode_zmod_five_two_le_three`,
  `Coding.projReedSolomonCode_inf_zmod_five`,
  `Coding.not_projReedSolomonCode_inf_eq_zeroExtendOption_zmod_five_six`.
-/

public section

noncomputable section

namespace Coding

open Finset MvPolynomial Polynomial TauCeti
open scoped BigOperators Matrix

/-! ### 1. Finite-field power sums and full-locus nodal weights -/

section PowerSumAndNodal

variable {F : Type*} [Field F]

/-- A Generalized Reed–Solomon code whose multiplier vector is a constant unit `fun _ ↦ u`
coincides with the unweighted Reed–Solomon code on the same evaluation locus. -/
theorem grsCode_const_unit {ι : Type*} (α : ι → F) (u : Fˣ) (k : ℕ) :
    grsCode α (fun _ ↦ u) k = reedSolomonCode α k := by
  ext x
  rw [mem_grsCode, mem_reedSolomonCode]
  exact ⟨fun ⟨f, hf, hfx⟩ ↦ ⟨(u : F) • f, Submodule.smul_mem _ _ hf, fun i ↦ by
      rw [Polynomial.eval_smul, smul_eq_mul, hfx i]⟩,
    fun ⟨f, hf, hfx⟩ ↦ ⟨(↑u⁻¹ : F) • f, Submodule.smul_mem _ _ hf, fun i ↦ by
      rw [Polynomial.eval_smul, smul_eq_mul, ← mul_assoc, Units.mul_inv, one_mul, hfx i]⟩⟩

section FiniteField

variable [Fintype F]

/-- **Finite-field power-sum identity**: for every $d \in \mathbb{N}$ over a finite field $F$,
$\sum_{x \in F} x^d = -1$ when $d \neq 0$ and $(\lvert F\rvert - 1) \mid d$, and $0$ otherwise. -/
theorem sum_pow_eq_ite_card_sub_one {d : ℕ} :
    (∑ x : F, x ^ d) = if d ≠ 0 ∧ (Fintype.card F - 1) ∣ d then -1 else 0 := by
  rcases eq_or_ne d 0 with rfl | hd
  · have hq := Fintype.one_lt_card (α := F)
    rw [_root_.FiniteField.sum_pow_lt_card_sub_one F 0 (by omega)]
    simp
  · rw [TauCeti.FiniteField.sum_pow_of_pos (Nat.pos_of_ne_zero hd)]
    simp [hd]

/-- **Full-locus barycentric nodal weight identity**: when the evaluation locus is the entire
finite field `id : F → F`, the nodal weight $\prod_{b \neq a} (a - b)^{-1}$ equals `-1` at every
point $a \in F$. -/
@[scoped simp]
theorem grsNodalUnit_id (a : F) :
    grsNodalUnit (Function.injective_id : Function.Injective (id : F → F)) a = -1 := by
  classical
  ext
  rw [coe_grsNodalUnit, Units.val_neg, Units.val_one]
  dsimp only [id]
  have hbij : (∏ b ∈ Finset.univ.erase a, (a - b)⁻¹) = ∏ u : Fˣ, (u : F) := by
    refine (Finset.prod_bij (fun (u : Fˣ) _ ↦ a - (↑u⁻¹ : F)) ?_ ?_ ?_ ?_).symm
    · exact fun u _ ↦ Finset.mem_erase.mpr
        ⟨fun h ↦ u⁻¹.ne_zero (sub_eq_self.mp h), Finset.mem_univ _⟩
    · intro u₁ _ u₂ _ h
      have hsub : (↑u₁⁻¹ : F) = ↑u₂⁻¹ := by
        simpa using congrArg (a - ·) h
      exact inv_injective (Units.ext hsub)
    · intro b hb
      have hab : a - b ≠ 0 := sub_ne_zero.mpr (Finset.ne_of_mem_erase hb).symm
      exact ⟨(Units.mk0 (a - b) hab)⁻¹, Finset.mem_univ _, by simp⟩
    · exact fun _ _ ↦ by simp
  have hprod : ∏ u : Fˣ, (u : F) = ((∏ u : Fˣ, u : Fˣ) : F) :=
    (map_prod (Units.coeHom F) id Finset.univ).symm
  rw [hbij, hprod, _root_.FiniteField.prod_univ_units_id_eq_neg_one, Units.val_neg, Units.val_one]

end FiniteField

end PowerSumAndNodal

/-! ### 2. Integer-indexed full-field affine Reed–Solomon codes -/

section FullReedSolomon

/-- The **full-field affine Reed–Solomon code** $\mathcal{RS}_F(k) \le F^F$ indexed by an arbitrary
integer $k \in \mathbb{Z}$, equal to `⊥` for $k \le 0$ and to
`reedSolomonCode (id : F → F) k.toNat` for $k \ge 1$. -/
def fullReedSolomonCode (F : Type*) [Field F] (k : ℤ) : LinearCode F F :=
  if k ≤ 0 then ⊥ else reedSolomonCode (id : F → F) k.toNat

/-- Definitional formula for `Coding.fullReedSolomonCode`. -/
theorem fullReedSolomonCode_def (F : Type*) [Field F] (k : ℤ) :
    fullReedSolomonCode F k =
      if k ≤ 0 then ⊥ else reedSolomonCode (id : F → F) k.toNat := (rfl)

section Field

variable {F : Type*} [Field F]

/-- When $k \le 0$, `fullReedSolomonCode F k` is the zero code `⊥`. -/
@[simp]
theorem fullReedSolomonCode_of_nonpos {k : ℤ} (hk : k ≤ 0) :
    fullReedSolomonCode F k = ⊥ :=
  ite_eq_left hk

/-- When $0 < k$, `fullReedSolomonCode F k` equals `reedSolomonCode (id : F → F) k.toNat`. -/
theorem fullReedSolomonCode_of_pos {k : ℤ} (hk : 0 < k) :
    fullReedSolomonCode F k = reedSolomonCode (id : F → F) k.toNat :=
  ite_eq_right (not_le.mpr hk)

/-- For every integer $k \in \mathbb{Z}$, `fullReedSolomonCode F k` agrees with
`reedSolomonCode (id : F → F) k.toNat` since `k.toNat = 0` for $k \le 0$. -/
theorem fullReedSolomonCode_eq_reedSolomonCode_toNat (k : ℤ) :
    fullReedSolomonCode F k = reedSolomonCode (id : F → F) k.toNat := by
  by_cases hk : k ≤ 0
  · rw [fullReedSolomonCode_of_nonpos hk, Int.toNat_of_nonpos hk, reedSolomonCode_zero]
  · exact fullReedSolomonCode_of_pos (not_le.mp hk)

/-- On natural numbers $k \in \mathbb{N}$, `fullReedSolomonCode F (k : ℤ)` equals
`reedSolomonCode (id : F → F) k`. -/
@[simp]
theorem fullReedSolomonCode_coe_nat (k : ℕ) :
    fullReedSolomonCode F (k : ℤ) = reedSolomonCode (id : F → F) k := by
  rw [fullReedSolomonCode_eq_reedSolomonCode_toNat, Int.toNat_natCast]

@[simp, grind =]
theorem mem_fullReedSolomonCode {k : ℤ} {x : F → F} :
    x ∈ fullReedSolomonCode F k ↔
      ∃ f : F[X], f ∈ Polynomial.degreeLT F k.toNat ∧ ∀ a : F, f.eval a = x a := by
  rw [fullReedSolomonCode_eq_reedSolomonCode_toNat, mem_reedSolomonCode]
  rfl

/-- Full-field Reed–Solomon codes are monotone across all integer orders $k_1 \le k_2$. -/
@[gcongr]
theorem fullReedSolomonCode_mono {k₁ k₂ : ℤ} (hk : k₁ ≤ k₂) :
    fullReedSolomonCode F k₁ ≤ fullReedSolomonCode F k₂ := by
  rw [fullReedSolomonCode_eq_reedSolomonCode_toNat, fullReedSolomonCode_eq_reedSolomonCode_toNat]
  exact reedSolomonCode_mono id (by omega)

/-- Whenever $1 \le k$, `fullReedSolomonCode F k` is nonzero (`≠ ⊥`) over any field $F$. -/
theorem fullReedSolomonCode_ne_bot {k : ℤ} (hk : 1 ≤ k) :
    fullReedSolomonCode F k ≠ ⊥ := by
  intro h
  have h1 : (1 : F → F) ∈ fullReedSolomonCode F k := by
    refine mem_fullReedSolomonCode.mpr ⟨1, ?_, fun _ ↦ by simp⟩
    rw [Polynomial.mem_degreeLT, Polynomial.degree_one]
    exact Nat.cast_pos.mpr (by omega)
  rw [h, Submodule.mem_bot] at h1
  exact one_ne_zero (congrFun h1 0)

section FiniteField

variable [Fintype F]

/-- When $(\lvert F\rvert : \mathbb{Z}) \le k$, `fullReedSolomonCode F k` fills the entire ambient
word space `⊤`. -/
@[simp]
theorem fullReedSolomonCode_eq_top_of_card_le {k : ℤ} (hk : (Fintype.card F : ℤ) ≤ k) :
    fullReedSolomonCode F k = ⊤ := by
  rw [fullReedSolomonCode_eq_reedSolomonCode_toNat]
  exact reedSolomonCode_eq_top_of_card_le Function.injective_id (by omega)

/-- For $0 \le k \le \lvert F\rvert$, `fullReedSolomonCode F k` has exact dimension `k.toNat`. -/
@[simp]
theorem finrank_fullReedSolomonCode {k : ℤ} (hk0 : 0 ≤ k) (hk : k ≤ Fintype.card F) :
    Module.finrank F (fullReedSolomonCode F k) = k.toNat := by
  rcases eq_or_lt_of_le hk0 with rfl | hkpos
  · simp
  · rw [fullReedSolomonCode_of_pos hkpos,
      finrank_reedSolomonCode Function.injective_id (by omega)]

/-- Unconditional dimension formula for `fullReedSolomonCode F k` at every $k \in \mathbb{Z}$:
`Module.finrank F (fullReedSolomonCode F k) = min k.toNat (Fintype.card F)`. -/
theorem finrank_fullReedSolomonCode_eq_min (k : ℤ) :
    Module.finrank F (fullReedSolomonCode F k) = min k.toNat (Fintype.card F) := by
  by_cases hk0 : k ≤ 0
  · rw [fullReedSolomonCode_of_nonpos hk0, finrank_bot, Int.toNat_of_nonpos hk0, Nat.zero_min]
  · by_cases hkq : k ≤ Fintype.card F
    · rw [finrank_fullReedSolomonCode (by omega) hkq, min_eq_left (by omega)]
    · rw [fullReedSolomonCode_eq_top_of_card_le (by omega), finrank_top,
        Module.finrank_fintype_fun_eq_card, min_eq_right (by omega)]

/-- For $1 \le k \le \lvert F\rvert$, `fullReedSolomonCode F k` has exact minimum Hamming distance
`(Fintype.card F + 1 - k).toNat`. -/
@[simp]
theorem hammingMinDist_fullReedSolomonCode [DecidableEq F] {k : ℤ}
    (hk1 : 1 ≤ k) (hkq : k ≤ Fintype.card F) :
    (fullReedSolomonCode F k : Set (F → F)).hammingMinDist =
      (Fintype.card F + 1 - k).toNat := by
  rw [fullReedSolomonCode_eq_reedSolomonCode_toNat,
    hammingMinDist_reedSolomonCode Function.injective_id (by omega) (by omega)]
  omega

/-- For $1 \le k \le \lvert F\rvert$, `fullReedSolomonCode F k` is Maximum Distance Separable. -/
theorem isMDS_fullReedSolomonCode [DecidableEq F] {k : ℤ}
    (hk1 : 1 ≤ k) (hkq : k ≤ Fintype.card F) :
    IsMDS (fullReedSolomonCode F k) := by
  rw [fullReedSolomonCode_eq_reedSolomonCode_toNat]
  exact isMDS_reedSolomonCode Function.injective_id (by omega) (by omega)

variable (F) in
/-- **Euclidean self-family duality of full-field Reed–Solomon codes**: for every integer
$k \in \mathbb{Z}$, the Euclidean dual of `fullReedSolomonCode F k` is
`fullReedSolomonCode F (Fintype.card F - k)`. -/
@[simp]
theorem euclideanDual_fullReedSolomonCode (k : ℤ) :
    (fullReedSolomonCode F k).euclideanDual = fullReedSolomonCode F (Fintype.card F - k) := by
  by_cases hk0 : k ≤ 0
  · rw [fullReedSolomonCode_of_nonpos hk0, Submodule.euclideanDual_bot_eq_top,
      fullReedSolomonCode_eq_top_of_card_le (by omega)]
  · by_cases hkq : (Fintype.card F : ℤ) ≤ k
    · rw [fullReedSolomonCode_eq_top_of_card_le hkq, Submodule.euclideanDual_top_eq_bot,
        fullReedSolomonCode_of_nonpos (by omega)]
    · rw [fullReedSolomonCode_eq_reedSolomonCode_toNat,
        fullReedSolomonCode_eq_reedSolomonCode_toNat,
        euclideanDual_reedSolomonCode Function.injective_id (by omega)]
      have hnodal : grsNodalUnit (Function.injective_id : Function.Injective (id : F → F)) =
          fun _ ↦ (-1 : Fˣ) := funext grsNodalUnit_id
      rw [hnodal, grsCode_const_unit]
      congr 1
      omega

end FiniteField

end Field

end FullReedSolomon

/-! ### 3. Projective line representatives and homogeneous bivariate evaluation -/

section ProjectiveLineEval

/-- Normalized homogeneous coordinate representatives on `Option F` for $\mathbb{P}^1(F)$:
`none ↦ ![0, 1]` (the point at infinity) and `some α ↦ ![1, α]` (the affine point $\alpha$). -/
def p1Coords (F : Type*) [Zero F] [One F] : Option F → Fin 2 → F
  | none => ![0, 1]
  | some α => ![1, α]

/-- Pattern-matching formula for `Coding.p1Coords`. -/
theorem p1Coords_def (F : Type*) [Zero F] [One F] (p : Option F) :
    p1Coords F p = match p with | none => ![0, 1] | some α => ![1, α] := (rfl)

@[simp, grind =]
theorem p1Coords_none (F : Type*) [Zero F] [One F] :
    p1Coords F none = ![0, 1] := (rfl)

@[simp, grind =]
theorem p1Coords_some (F : Type*) [Zero F] [One F] (α : F) :
    p1Coords F (some α) = ![1, α] := (rfl)

/-- Every normalized projective-line representative `p1Coords F p` is nonzero over any nontrivial
semiring with zero and one (`MulZeroOneClass`). -/
theorem p1Coords_ne_zero {F : Type*} [MulZeroOneClass F] [Nontrivial F] (p : Option F) :
    p1Coords F p ≠ 0 := by
  cases p with
  | none => exact fun h ↦ one_ne_zero (α := F) (by simpa using congrFun h (1 : Fin 2))
  | some α => exact fun h ↦ one_ne_zero (α := F) (by simpa using congrFun h (0 : Fin 2))

private noncomputable def projectiveLineToOptionAux (F : Type*) [DivisionRing F]
    (v : { v : Fin 2 → F // v ≠ 0 }) : Option F :=
  let _ := Classical.decEq F
  if v.1 0 = 0 then none else some ((v.1 0)⁻¹ * v.1 1)

private lemma projectiveLineToOptionAux_smul {F : Type*} [DivisionRing F]
    (a b : { v : Fin 2 → F // v ≠ 0 }) (t : F) (h : a.1 = t • b.1) :
    projectiveLineToOptionAux F a = projectiveLineToOptionAux F b := by
  have ht : t ≠ 0 := by rintro rfl; exact a.2 (by simp [h])
  have ha0 : a.1 0 = t * b.1 0 := by simpa using congrFun h 0
  have ha1 : a.1 1 = t * b.1 1 := by simpa using congrFun h 1
  dsimp [projectiveLineToOptionAux]
  by_cases hb0 : b.1 0 = 0
  · have ha0' : a.1 0 = 0 := by rw [ha0, hb0, mul_zero]
    simp [ha0', hb0]
  · have ha0' : a.1 0 ≠ 0 := by rw [ha0]; exact mul_ne_zero ht hb0
    simp only [ha0', hb0, ↓reduceIte, Option.some.injEq]
    rw [ha0, ha1, mul_inv_rev, mul_assoc, ← mul_assoc t⁻¹, inv_mul_cancel₀ ht, one_mul]

/-- Explicit bijection `Option F ≃ Projectivization F (Fin 2 → F)` identifying `none` with the
point at infinity `[0 : 1]` and `some α` with the affine point `[1 : α]` over any division ring
`F`. -/
noncomputable def optionEquivProjectiveLine (F : Type*) [DivisionRing F] :
    Option F ≃ Projectivization F (Fin 2 → F) where
  toFun p := Projectivization.mk F (p1Coords F p) (p1Coords_ne_zero p)
  invFun := Projectivization.lift (projectiveLineToOptionAux F) projectiveLineToOptionAux_smul
  left_inv p := by cases p <;> simp [projectiveLineToOptionAux]
  right_inv p := by
    induction p using Projectivization.ind with | h v hv =>
    rw [Projectivization.lift_mk]
    dsimp [projectiveLineToOptionAux]
    by_cases hv0 : v 0 = 0
    · simp only [hv0, ↓reduceIte, p1Coords_none]
      have hv1 : v 1 ≠ 0 := fun hv1 ↦ hv (funext (Fin.forall_fin_two.mpr ⟨hv0, hv1⟩))
      refine (Projectivization.mk_eq_mk_iff' F _ _ _ _).mpr ⟨(v 1)⁻¹, ?_⟩
      exact funext (Fin.forall_fin_two.mpr ⟨by simp [hv0], by simp [inv_mul_cancel₀ hv1]⟩)
    · simp only [hv0, ↓reduceIte, p1Coords_some]
      refine (Projectivization.mk_eq_mk_iff' F _ _ _ _).mpr ⟨(v 0)⁻¹, ?_⟩
      exact funext (Fin.forall_fin_two.mpr ⟨by simp [inv_mul_cancel₀ hv0], by simp⟩)

/-- Forward evaluation formula for `Coding.optionEquivProjectiveLine`. -/
theorem optionEquivProjectiveLine_apply (F : Type*) [DivisionRing F] (p : Option F) :
    optionEquivProjectiveLine F p =
      Projectivization.mk F (p1Coords F p) (p1Coords_ne_zero p) := (rfl)

@[simp]
theorem optionEquivProjectiveLine_none (F : Type*) [DivisionRing F] :
    optionEquivProjectiveLine F none = Projectivization.mk F ![0, 1] (by simp) := (rfl)

@[simp]
theorem optionEquivProjectiveLine_some (F : Type*) [DivisionRing F] (α : F) :
    optionEquivProjectiveLine F (some α) = Projectivization.mk F ![1, α] (by simp) := (rfl)

/-- Inverse evaluation of `optionEquivProjectiveLine F` on `[v₀ : v₁]` when `v₀ = 0`. -/
theorem optionEquivProjectiveLine_symm_mk_of_eq_zero {F : Type*} [DivisionRing F]
    {v : Fin 2 → F} (hv : v ≠ 0) (hv0 : v 0 = 0) :
    (optionEquivProjectiveLine F).symm (Projectivization.mk F v hv) = none := by
  change Projectivization.lift (projectiveLineToOptionAux F) projectiveLineToOptionAux_smul
    (Projectivization.mk F v hv) = none
  rw [Projectivization.lift_mk]
  simp [projectiveLineToOptionAux, hv0]

/-- Inverse evaluation of `optionEquivProjectiveLine F` on `[v₀ : v₁]` when `v₀ ≠ 0`. -/
theorem optionEquivProjectiveLine_symm_mk_of_ne_zero {F : Type*} [DivisionRing F]
    {v : Fin 2 → F} (hv : v ≠ 0) (hv0 : v 0 ≠ 0) :
    (optionEquivProjectiveLine F).symm (Projectivization.mk F v hv) =
      some ((v 0)⁻¹ * v 1) := by
  change Projectivization.lift (projectiveLineToOptionAux F) projectiveLineToOptionAux_smul
    (Projectivization.mk F v hv) = some ((v 0)⁻¹ * v 1)
  rw [Projectivization.lift_mk]
  simp [projectiveLineToOptionAux, hv0]

/-- Over any finite division ring `F`, the projective line `Projectivization F (Fin 2 → F)` has
cardinality `Fintype.card F + 1`. -/
@[scoped simp]
theorem card_projectivization_fin_two (F : Type*) [DivisionRing F] [Fintype F]
    [Fintype (Projectivization F (Fin 2 → F))] :
    Fintype.card (Projectivization F (Fin 2 → F)) = Fintype.card F + 1 := by
  rw [← Fintype.card_congr (optionEquivProjectiveLine F), Fintype.card_option]

/-- Homogeneous bivariate polynomial evaluation map
`MvPolynomial.homogeneousSubmodule (Fin 2) F d →ₗ[F] (Option F → F)` sending a degree-`d`
homogeneous polynomial $P(X_0, X_1)$ to `fun p ↦ MvPolynomial.eval (p1Coords F p) P.1`. -/
def homogP1EvalLinearMap (F : Type*) [CommSemiring F] (d : ℕ) :
    ↥(MvPolynomial.homogeneousSubmodule (Fin 2) F d) →ₗ[F] (Option F → F) where
  toFun P p := MvPolynomial.eval (p1Coords F p) P.1
  map_add' P Q := by ext p; simp
  map_smul' c P := by
    ext p
    change MvPolynomial.eval (p1Coords F p) (c • P.1) = c * MvPolynomial.eval (p1Coords F p) P.1
    rw [Algebra.smul_def, map_mul, MvPolynomial.algebraMap_eq, MvPolynomial.eval_C]

/-- Definitional constructor formula for `Coding.homogP1EvalLinearMap`. -/
theorem homogP1EvalLinearMap_def (F : Type*) [CommSemiring F] (d : ℕ) :
    homogP1EvalLinearMap F d =
      { toFun := fun P p ↦ MvPolynomial.eval (p1Coords F p) P.1
        map_add' := fun P Q ↦ by ext p; simp
        map_smul' := fun c P ↦ by
          ext p
          change MvPolynomial.eval (p1Coords F p) (c • P.1) =
            c * MvPolynomial.eval (p1Coords F p) P.1
          rw [Algebra.smul_def, map_mul, MvPolynomial.algebraMap_eq,
            MvPolynomial.eval_C] } := (rfl)

@[simp, grind =]
theorem homogP1EvalLinearMap_apply (F : Type*) [CommSemiring F] (d : ℕ)
    (P : ↥(MvPolynomial.homogeneousSubmodule (Fin 2) F d)) (p : Option F) :
    homogP1EvalLinearMap F d P p = MvPolynomial.eval (p1Coords F p) P.1 := (rfl)

/-- Canonical homogeneous monomial evaluation vector on `Option F` attached to bidegree
`(d₁, d₂)`, sending `p ↦ (p1Coords F p 0) ^ d₁ * (p1Coords F p 1) ^ d₂`
(so `none ↦ 0 ^ d₁` and `some α ↦ α ^ d₂`). -/
def projMonomialVec (F : Type*) [Semiring F] (d₁ d₂ : ℕ) : Option F → F :=
  fun p ↦ p1Coords F p 0 ^ d₁ * p1Coords F p 1 ^ d₂

/-- Definitional formula for `Coding.projMonomialVec`. -/
theorem projMonomialVec_def (F : Type*) [Semiring F] (d₁ d₂ : ℕ) :
    projMonomialVec F d₁ d₂ = fun p ↦ p1Coords F p 0 ^ d₁ * p1Coords F p 1 ^ d₂ := (rfl)

/-- Pointwise evaluation formula for `Coding.projMonomialVec`. -/
theorem projMonomialVec_apply (F : Type*) [Semiring F] (d₁ d₂ : ℕ) (p : Option F) :
    projMonomialVec F d₁ d₂ p = p1Coords F p 0 ^ d₁ * p1Coords F p 1 ^ d₂ := (rfl)

@[simp, grind =]
theorem projMonomialVec_none (F : Type*) [Semiring F] (d₁ d₂ : ℕ) :
    projMonomialVec F d₁ d₂ none = 0 ^ d₁ := by
  simp [projMonomialVec]

@[simp, grind =]
theorem projMonomialVec_some (F : Type*) [Semiring F] (d₁ d₂ : ℕ) (α : F) :
    projMonomialVec F d₁ d₂ (some α) = α ^ d₂ := by
  simp [projMonomialVec]

@[simp]
theorem projMonomialVec_zero_zero (F : Type*) [Semiring F] :
    projMonomialVec F 0 0 = 1 := by
  ext p; cases p <;> simp

/-- For `d₁ + d₂ = d`, the bivariate monomial $X_0^{d_1} X_1^{d_2}$ lies in
`MvPolynomial.homogeneousSubmodule (Fin 2) F d`. -/
theorem X_pow_mul_X_pow_mem_homogeneousSubmodule {F : Type*} [CommSemiring F]
    {d₁ d₂ d : ℕ} (hd : d₁ + d₂ = d) :
    (MvPolynomial.X (0 : Fin 2) ^ d₁ * MvPolynomial.X (1 : Fin 2) ^ d₂ :
      MvPolynomial (Fin 2) F) ∈ MvPolynomial.homogeneousSubmodule (Fin 2) F d := by
  rw [MvPolynomial.mem_homogeneousSubmodule, ← hd]
  exact (MvPolynomial.isHomogeneous_X_pow (0 : Fin 2) d₁).mul
    (MvPolynomial.isHomogeneous_X_pow (1 : Fin 2) d₂)

@[simp]
theorem homogP1EvalLinearMap_X_pow_mul_X_pow {F : Type*} [CommSemiring F]
    {d₁ d₂ d : ℕ} (hd : d₁ + d₂ = d) :
    homogP1EvalLinearMap F d ⟨MvPolynomial.X 0 ^ d₁ * MvPolynomial.X 1 ^ d₂,
      X_pow_mul_X_pow_mem_homogeneousSubmodule hd⟩ = projMonomialVec F d₁ d₂ := by
  ext p; simp [projMonomialVec_apply]

/-- Over any commutative semiring `F`, the range of `homogP1EvalLinearMap F m` is spanned by the
`m + 1` homogeneous monomial vectors `{projMonomialVec F (m - d) d | d ∈ Finset.range (m + 1)}`. -/
theorem range_homogP1EvalLinearMap (F : Type*) [CommSemiring F] (m : ℕ) :
    LinearMap.range (homogP1EvalLinearMap F m) =
      Submodule.span F {projMonomialVec F (m - d) d | d ∈ Finset.range (m + 1)} := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨⟨P, hP⟩, rfl⟩
    have hmem : ∀ Q : MvPolynomial (Fin 2) F, (hQ : Q.IsHomogeneous m) →
        homogP1EvalLinearMap F m ⟨Q, hQ⟩ ∈
          Submodule.span F {projMonomialVec F (m - d) d | d ∈ Finset.range (m + 1)} := by
      intro Q hQ
      induction hQ using MvPolynomial.IsWeightedHomogeneous.induction_on with
      | zero =>
        change homogP1EvalLinearMap F m 0 ∈ _
        rw [map_zero]
        exact Submodule.zero_mem _
      | add p q hp hq ihp ihq =>
        change homogP1EvalLinearMap F m (⟨p, hp⟩ + ⟨q, hq⟩) ∈ _
        rw [map_add]
        exact Submodule.add_mem _ ihp ihq
      | monomial s c hs =>
        have hdeg : s 0 + s 1 = m := by
          have h1 : s.degree = m := by
            rw [Finsupp.degree_eq_weight_one, ← Pi.one_def]
            exact hs
          rw [Finsupp.degree_apply, Finset.sum_subset (Finset.subset_univ s.support)
            (fun _ _ hi ↦ Finsupp.notMem_support_iff.mp hi), Fin.sum_univ_two] at h1
          exact h1
        have heval : homogP1EvalLinearMap F m ⟨MvPolynomial.monomial s c,
            MvPolynomial.isWeightedHomogeneous_monomial 1 s c hs⟩ =
              c • projMonomialVec F (m - s 1) (s 1) := by
          ext p
          rw [homogP1EvalLinearMap_apply, MvPolynomial.eval_monomial, Pi.smul_apply, smul_eq_mul,
            Finsupp.prod_of_support_subset s (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _),
            Fin.prod_univ_two, show m - s 1 = s 0 by omega, projMonomialVec_apply]
        rw [heval]
        exact Submodule.smul_mem _ c
          (Submodule.subset_span ⟨s 1, Finset.mem_range.mpr (by omega), rfl⟩)
    exact hmem P hP
  · rw [Submodule.span_le]
    rintro _ ⟨d, hd, rfl⟩
    rw [Finset.mem_range] at hd
    exact ⟨⟨MvPolynomial.X 0 ^ (m - d) * MvPolynomial.X 1 ^ d,
      X_pow_mul_X_pow_mem_homogeneousSubmodule (by omega)⟩,
      homogP1EvalLinearMap_X_pow_mul_X_pow (by omega)⟩

end ProjectiveLineEval

/-! ### 4. Zero-extension `(0, C)` on `Option F` and affine restriction (puncturing at `none`) -/

section ZeroExtendAndRestrict

private lemma extendSome_none {R : Type*} [Semiring R] (x : R → R) :
    Function.ExtendByZero.linearMap R R (Option.some : R → Option R) x none = 0 :=
  Function.ExtendByZero.linearMap_apply_of_notMem_range R x (e := Option.some) (by simp)

private lemma extendSome_some {R : Type*} [Semiring R] (x : R → R) (α : R) :
    Function.ExtendByZero.linearMap R R (Option.some : R → Option R) x (some α) = x α :=
  Function.ExtendByZero.linearMap_apply_of_injective R (Option.some_injective R) x α

private lemma eq_single_none_add_extendSome {R : Type*} [Semiring R] [DecidableEq R]
    (w : Option R → R) :
    w = w none • Pi.single none 1 +
      Function.ExtendByZero.linearMap R R (Option.some : R → Option R) (fun α ↦ w (some α)) := by
  ext p
  cases p with
  | none =>
    rw [Pi.add_apply, extendSome_none]
    simp
  | some α =>
    rw [Pi.add_apply, extendSome_some]
    simp

section Semiring

variable (F : Type*) [Semiring F]

/-- Zero-extension of an affine code `C : LinearCode F F` to `Option F`, placing `0` at the
coordinate `none` at infinity and copying `C` on `some α`. -/
noncomputable def zeroExtendOption (C : LinearCode F F) : LinearCode F (Option F) :=
  C.map (Function.ExtendByZero.linearMap F F (Option.some : F → Option F))

/-- Definitional map formula for `Coding.zeroExtendOption`. -/
theorem zeroExtendOption_def (C : LinearCode F F) :
    zeroExtendOption F C =
      C.map (Function.ExtendByZero.linearMap F F (Option.some : F → Option F)) := (rfl)

/-- Affine restriction (puncturing at `none`) of a projective code `C : LinearCode F (Option F)`,
retaining the affine coordinates `some α` (`α : F`). -/
def affineRestrictOption (C : LinearCode F (Option F)) : LinearCode F F :=
  C.map (LinearMap.funLeft F F Option.some)

/-- Definitional map formula for `Coding.affineRestrictOption`. -/
theorem affineRestrictOption_def (C : LinearCode F (Option F)) :
    affineRestrictOption F C = C.map (LinearMap.funLeft F F Option.some) := (rfl)

variable {F}

@[simp, grind =]
theorem mem_zeroExtendOption {C : LinearCode F F} {w : Option F → F} :
    w ∈ zeroExtendOption F C ↔ w none = 0 ∧ (fun α ↦ w (some α)) ∈ C := by
  rw [zeroExtendOption_def, Submodule.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hfun : (fun α ↦ Function.ExtendByZero.linearMap F F Option.some x (some α)) = x :=
      funext (extendSome_some x)
    exact ⟨extendSome_none x, hfun.symm ▸ hx⟩
  · rintro ⟨hw0, hws⟩
    refine ⟨fun α ↦ w (some α), hws, ?_⟩
    ext p
    cases p with
    | none => rw [extendSome_none, hw0]
    | some α => exact extendSome_some _ α

@[simp, grind =]
theorem mem_affineRestrictOption {C : LinearCode F (Option F)} {x : F → F} :
    x ∈ affineRestrictOption F C ↔ ∃ w ∈ C, (fun α ↦ w (some α)) = x := by
  simp only [affineRestrictOption_def, Submodule.mem_map]
  rfl

@[simp]
theorem zeroExtendOption_bot : zeroExtendOption F (⊥ : LinearCode F F) = ⊥ :=
  Submodule.map_bot _

@[simp]
theorem affineRestrictOption_bot : affineRestrictOption F (⊥ : LinearCode F (Option F)) = ⊥ :=
  Submodule.map_bot _

@[simp]
theorem affineRestrictOption_top : affineRestrictOption F (⊤ : LinearCode F (Option F)) = ⊤ :=
  top_unique fun x _ ↦ mem_affineRestrictOption.mpr
    ⟨Function.ExtendByZero.linearMap F F Option.some x, Submodule.mem_top,
      funext (extendSome_some x)⟩

@[gcongr]
theorem zeroExtendOption_mono {C D : LinearCode F F} (h : C ≤ D) :
    zeroExtendOption F C ≤ zeroExtendOption F D :=
  Submodule.map_mono h

@[gcongr]
theorem affineRestrictOption_mono {C D : LinearCode F (Option F)} (h : C ≤ D) :
    affineRestrictOption F C ≤ affineRestrictOption F D :=
  Submodule.map_mono h

@[simp]
theorem zeroExtendOption_sup (C D : LinearCode F F) :
    zeroExtendOption F (C ⊔ D) = zeroExtendOption F C ⊔ zeroExtendOption F D :=
  Submodule.map_sup _ _ _

@[simp]
theorem affineRestrictOption_sup (C D : LinearCode F (Option F)) :
    affineRestrictOption F (C ⊔ D) = affineRestrictOption F C ⊔ affineRestrictOption F D :=
  Submodule.map_sup _ _ _

/-- Affine restriction is a left inverse to zero-extension on `Option F`. -/
@[simp]
theorem affineRestrictOption_zeroExtendOption (C : LinearCode F F) :
    affineRestrictOption F (zeroExtendOption F C) = C := by
  ext x
  simp only [mem_affineRestrictOption, mem_zeroExtendOption]
  exact ⟨fun ⟨_, ⟨_, hw⟩, hwx⟩ ↦ hwx ▸ hw, fun hx ↦
    ⟨Function.ExtendByZero.linearMap F F Option.some x,
      ⟨extendSome_none x, (funext (extendSome_some x)).symm ▸ hx⟩, funext (extendSome_some x)⟩⟩

/-- `zeroExtendOption F` is injective on affine linear codes. -/
theorem zeroExtendOption_injective :
    Function.Injective (zeroExtendOption F) :=
  Function.LeftInverse.injective affineRestrictOption_zeroExtendOption

@[simp]
theorem zeroExtendOption_inf (C D : LinearCode F F) :
    zeroExtendOption F (C ⊓ D) = zeroExtendOption F C ⊓ zeroExtendOption F D := by
  ext w; simp [and_left_comm, and_assoc]

/-- Zero-extension preserves `Module.finrank` over `F`. -/
@[simp]
theorem finrank_zeroExtendOption (C : LinearCode F F) :
    Module.finrank F (zeroExtendOption F C) = Module.finrank F C := by
  have hinj :
      Function.Injective (Function.ExtendByZero.linearMap F F (Option.some : F → Option F)) :=
    Function.extend_injective (Option.some_injective F) (0 : Option F → F)
  exact (Submodule.equivMapOfInjective _ hinj C).symm.finrank_eq

end Semiring

section EuclideanDual

/-- **Euclidean dual of a zero-extended code**: over a finite commutative semiring `F`, the
Euclidean dual of `zeroExtendOption F C` is `Submodule.span F {Pi.single none 1} ⊔
zeroExtendOption F C.euclideanDual`. -/
@[simp]
theorem euclideanDual_zeroExtendOption {F : Type*} [CommSemiring F] [Fintype F] [DecidableEq F]
    (C : LinearCode F F) :
    (zeroExtendOption F C).euclideanDual =
      Submodule.span F {Pi.single none 1} ⊔ zeroExtendOption F C.euclideanDual := by
  let eInf : Option F → F := Pi.single none 1
  ext y
  have hy_mem : y ∈ (zeroExtendOption F C).euclideanDual ↔
      (fun α ↦ y (some α)) ∈ C.euclideanDual := by
    rw [Submodule.mem_euclideanDual, Submodule.mem_euclideanDual]
    constructor
    · intro hy x hx
      have hdot := hy _ (Submodule.mem_map_of_mem hx)
      rw [dotProduct, Fintype.sum_option, extendSome_none, zero_mul, zero_add] at hdot
      exact (Finset.sum_congr rfl fun α _ ↦ by rw [extendSome_some]).symm.trans hdot
    · intro hy w hw
      rcases mem_zeroExtendOption.mp hw with ⟨hw0, hws⟩
      rw [dotProduct, Fintype.sum_option, hw0, zero_mul, zero_add]
      exact hy _ hws
  rw [hy_mem]
  constructor
  · intro hy
    rw [eq_single_none_add_extendSome y]
    exact Submodule.add_mem_sup (Submodule.smul_mem _ _ (Submodule.subset_span rfl))
      (Submodule.mem_map_of_mem hy)
  · intro hy
    rcases Submodule.mem_sup.mp hy with ⟨u, hu, v, hv, rfl⟩
    rw [Submodule.mem_span_singleton] at hu
    rcases hu with ⟨c, rfl⟩
    rcases mem_zeroExtendOption.mp hv with ⟨-, hvs⟩
    have hfun : (fun α ↦ (c • eInf + v) (some α)) = fun α ↦ v (some α) := by
      ext α; simp [eInf]
    rwa [hfun]

end EuclideanDual

end ZeroExtendAndRestrict

/-! ### 5. Projective Reed–Solomon codes, MDS parameters, duality, and lattice operations -/

section ProjectiveReedSolomon

/-- The **projective (doubly-extended) Reed–Solomon code**
$\mathcal{PRS}_F(k) \le F^{\mathrm{Option}\, F}$ indexed by an arbitrary integer $k \in \mathbb{Z}$,
equal to `⊥` for $k \le 0$ and to `LinearMap.range (homogP1EvalLinearMap F (k - 1).toNat)` for
$k \ge 1$. -/
def projReedSolomonCode (F : Type*) [Field F] (k : ℤ) : LinearCode F (Option F) :=
  if k ≤ 0 then ⊥ else LinearMap.range (homogP1EvalLinearMap F (k - 1).toNat)

/-- Definitional formula for `Coding.projReedSolomonCode`. -/
theorem projReedSolomonCode_def (F : Type*) [Field F] (k : ℤ) :
    projReedSolomonCode F k =
      if k ≤ 0 then ⊥ else LinearMap.range (homogP1EvalLinearMap F (k - 1).toNat) := (rfl)

section GeneralField

variable {F : Type*} [Field F]

/-- When $k \le 0$, `projReedSolomonCode F k` is the zero code `⊥`. -/
@[simp]
theorem projReedSolomonCode_of_nonpos {k : ℤ} (hk : k ≤ 0) :
    projReedSolomonCode F k = ⊥ :=
  ite_eq_left hk

/-- When $1 \le k$, `projReedSolomonCode F k` is the range of
`homogP1EvalLinearMap F (k - 1).toNat`. -/
theorem projReedSolomonCode_of_one_le {k : ℤ} (hk : 1 ≤ k) :
    projReedSolomonCode F k = LinearMap.range (homogP1EvalLinearMap F (k - 1).toNat) :=
  ite_eq_right (by omega)

/-- For $1 \le k$, `projReedSolomonCode F k` is spanned by the homogeneous monomial evaluation
vectors `{projMonomialVec F ((k - 1).toNat - d) d | d ∈ Finset.range k.toNat}`. -/
theorem projReedSolomonCode_eq_span_projMonomialVec {k : ℤ} (hk : 1 ≤ k) :
    projReedSolomonCode F k =
      Submodule.span F {projMonomialVec F ((k - 1).toNat - d) d | d ∈ Finset.range k.toNat} := by
  rw [projReedSolomonCode_of_one_le hk, range_homogP1EvalLinearMap,
    show (k - 1).toNat + 1 = k.toNat by omega]

/-- `Fin`-indexed span presentation of `projReedSolomonCode F k` valid for **every**
$k \in \mathbb{Z}$ (reducing to `⊥` when $k \le 0$). -/
theorem projReedSolomonCode_eq_span_range {k : ℤ} :
    projReedSolomonCode F k =
      Submodule.span F
        (Set.range fun i : Fin k.toNat ↦ projMonomialVec F ((k - 1).toNat - i) i) := by
  by_cases hk : k ≤ 0
  · rw [projReedSolomonCode_of_nonpos hk, Int.toNat_of_nonpos hk]; simp
  · rw [projReedSolomonCode_eq_span_projMonomialVec (by omega)]
    congr 1; ext w
    simp only [Finset.mem_range, Set.mem_ofPred_eq, Set.mem_range]
    exact ⟨fun ⟨d, hd, hdw⟩ ↦ ⟨⟨d, hd⟩, hdw⟩, fun ⟨i, hi⟩ ↦ ⟨i.1, i.2, hi⟩⟩

private lemma fullReedSolomonCode_coe_nat_eq_span_pow (m : ℕ) :
    fullReedSolomonCode F (m : ℤ) =
      Submodule.span F {x : F → F | ∃ d ∈ Finset.range m, (fun α : F ↦ α ^ d) = x} := by
  rw [fullReedSolomonCode_coe_nat, reedSolomonCode_def, ← generatedBy_grsVandermonde,
    Matrix.generatedBy_eq_span_rows]
  congr 1; ext x
  simp only [Set.mem_range, Finset.mem_range, Set.mem_ofPred_eq]
  exact ⟨fun ⟨r, hr⟩ ↦ ⟨r.1, r.2, hr ▸ funext fun α ↦ by simp [Matrix.row_apply]⟩,
    fun ⟨d, hd, hx⟩ ↦ ⟨⟨d, hd⟩, hx ▸ funext fun α ↦ by simp [Matrix.row_apply]⟩⟩

/-- **Affine-infinity decomposition of `projReedSolomonCode`**: for every $k \in \mathbb{Z}$ with
$1 \le k$, `projReedSolomonCode F k` decomposes as the join of
`Submodule.span F {projMonomialVec F 0 (k - 1).toNat}` and
`zeroExtendOption F (fullReedSolomonCode F (k - 1))`. -/
theorem projReedSolomonCode_eq_sup_zeroExtendOption {k : ℤ} (hk : 1 ≤ k) :
    projReedSolomonCode F k =
      Submodule.span F {projMonomialVec F 0 (k - 1).toNat} ⊔
        zeroExtendOption F (fullReedSolomonCode F (k - 1)) := by
  set m : ℕ := (k - 1).toNat
  have hk_nat : k.toNat = m + 1 := by omega
  have hkm : k - 1 = (m : ℤ) := by omega
  rw [projReedSolomonCode_eq_span_projMonomialVec hk, hk_nat, hkm,
    fullReedSolomonCode_coe_nat_eq_span_pow, zeroExtendOption_def, Submodule.map_span,
    ← Submodule.span_union]
  congr 1; ext w
  simp only [Finset.range_add_one, Finset.mem_insert, Finset.mem_range, Set.mem_ofPred_eq,
    Set.mem_union, Set.mem_singleton_iff, Set.mem_image, Int.toNat_natCast]
  constructor
  · rintro ⟨d, rfl | hd, rfl⟩
    · exact Or.inl (by simp)
    · refine Or.inr ⟨fun α ↦ α ^ d, ⟨d, hd, rfl⟩, funext fun p ↦ ?_⟩
      cases p with
      | none => rw [extendSome_none, projMonomialVec_none, zero_pow (by omega)]
      | some α => rw [extendSome_some, projMonomialVec_some]
  · rintro (rfl | ⟨_, ⟨d, hd, rfl⟩, rfl⟩)
    · exact ⟨m, Or.inl rfl, by simp⟩
    · refine ⟨d, Or.inr hd, funext fun p ↦ ?_⟩
      cases p with
      | none => rw [projMonomialVec_none, zero_pow (by omega), extendSome_none]
      | some α => rw [projMonomialVec_some, extendSome_some]

/-- Whenever $k \le k'$ in $\mathbb{Z}$, the zero-extended affine code
`zeroExtendOption F (fullReedSolomonCode F (k - 1))` is contained in `projReedSolomonCode F k'`. -/
theorem zeroExtendOption_fullReedSolomonCode_pred_le {k k' : ℤ} (hkk' : k ≤ k') :
    zeroExtendOption F (fullReedSolomonCode F (k - 1)) ≤ projReedSolomonCode F k' := by
  by_cases hk : k ≤ 1
  · rw [fullReedSolomonCode_of_nonpos (by omega), zeroExtendOption_bot]
    exact bot_le
  · rw [projReedSolomonCode_eq_sup_zeroExtendOption (by omega)]
    exact (zeroExtendOption_mono (fullReedSolomonCode_mono (by omega))).trans le_sup_right

/-- **Puncturing at infinity**: for every integer $k \in \mathbb{Z}$, restricting
`projReedSolomonCode F k` to the affine locus $F$ recovers `fullReedSolomonCode F k`. -/
@[simp]
theorem affineRestrictOption_projReedSolomonCode (k : ℤ) :
    affineRestrictOption F (projReedSolomonCode F k) = fullReedSolomonCode F k := by
  by_cases hk : k ≤ 0
  · rw [projReedSolomonCode_of_nonpos hk, affineRestrictOption_bot,
      fullReedSolomonCode_of_nonpos hk]
  · have hk1 : 1 ≤ k := by omega
    set m : ℕ := (k - 1).toNat
    have hk_eq : k = (m + 1 : ℕ) := by omega
    have hkm : k - 1 = (m : ℤ) := by omega
    have hfun : LinearMap.funLeft F F Option.some (projMonomialVec F 0 m) = fun α : F ↦ α ^ m := by
      ext α; simp [LinearMap.funLeft]
    rw [projReedSolomonCode_eq_sup_zeroExtendOption hk1, affineRestrictOption_sup,
      affineRestrictOption_zeroExtendOption, affineRestrictOption_def, Submodule.map_span,
      Set.image_singleton, hfun, hkm, hk_eq, fullReedSolomonCode_coe_nat_eq_span_pow,
      fullReedSolomonCode_coe_nat_eq_span_pow, ← Submodule.span_union]
    congr 1; ext x
    simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq, Finset.range_add_one,
      Finset.mem_insert, Finset.mem_range]
    exact ⟨fun h ↦ h.elim (fun hx ↦ ⟨m, Or.inl rfl, hx.symm⟩)
        (fun ⟨d, hd, hx⟩ ↦ ⟨d, Or.inr hd, hx⟩),
      fun ⟨d, hd, hx⟩ ↦ hd.elim (fun hdm ↦ Or.inl (hdm ▸ hx.symm))
        (fun hdm ↦ Or.inr ⟨d, hdm, hx⟩)⟩

/-- Whenever $1 \le k$, `projReedSolomonCode F k` is nonzero (`≠ ⊥`) over any field $F$. -/
theorem projReedSolomonCode_ne_bot {k : ℤ} (hk : 1 ≤ k) :
    projReedSolomonCode F k ≠ ⊥ := by
  intro h
  have h1 := congrArg (affineRestrictOption F) h
  rw [affineRestrictOption_projReedSolomonCode, affineRestrictOption_bot] at h1
  exact fullReedSolomonCode_ne_bot hk h1

/-- **Sum of projective Reed–Solomon codes**: over any field $F$, for integers $1 \le k_1 < k_2$,
the sum of `projReedSolomonCode F k₁` and `projReedSolomonCode F k₂` is
`Submodule.span F {Pi.single none 1} ⊔ zeroExtendOption F (fullReedSolomonCode F k₂)`. -/
theorem projReedSolomonCode_sup [DecidableEq F] {k₁ k₂ : ℤ}
    (hk₁ : 1 ≤ k₁) (hk₁₂ : k₁ < k₂) :
    projReedSolomonCode F k₁ ⊔ projReedSolomonCode F k₂ =
      Submodule.span F {Pi.single none 1} ⊔ zeroExtendOption F (fullReedSolomonCode F k₂) := by
  set m₁ : ℕ := (k₁ - 1).toNat
  set m₂ : ℕ := (k₂ - 1).toNat
  have hm₁₂ : m₁ < m₂ := by omega
  let eInf : Option F → F := Pi.single none 1
  let u₁ : Option F → F := Function.ExtendByZero.linearMap F F Option.some (fun α ↦ α ^ m₁)
  let u₂ : Option F → F := Function.ExtendByZero.linearMap F F Option.some (fun α ↦ α ^ m₂)
  have hu₁_mem_k₂_pred : u₁ ∈ zeroExtendOption F (fullReedSolomonCode F (k₂ - 1)) := by
    refine Submodule.mem_map_of_mem (mem_fullReedSolomonCode.mpr ⟨Polynomial.X ^ m₁, ?_, ?_⟩)
    · rw [Polynomial.mem_degreeLT, Polynomial.degree_X_pow]; exact Nat.cast_lt.mpr hm₁₂
    · intro α; simp
  have hu₂_mem_k₂ : u₂ ∈ zeroExtendOption F (fullReedSolomonCode F k₂) := by
    refine Submodule.mem_map_of_mem (mem_fullReedSolomonCode.mpr ⟨Polynomial.X ^ m₂, ?_, ?_⟩)
    · rw [Polynomial.mem_degreeLT, Polynomial.degree_X_pow]; exact Nat.cast_lt.mpr (by omega)
    · intro α; simp
  have hv₁_split : projMonomialVec F 0 m₁ = eInf + u₁ := by
    simpa [eInf, u₁] using eq_single_none_add_extendSome (projMonomialVec F 0 m₁)
  have hv₂_split : projMonomialVec F 0 m₂ = eInf + u₂ := by
    simpa [eInf, u₂] using eq_single_none_add_extendSome (projMonomialVec F 0 m₂)
  refine le_antisymm ?_ ?_
  · refine sup_le ?_ ?_
    · rw [projReedSolomonCode_eq_sup_zeroExtendOption hk₁]
      refine sup_le ?_ ((zeroExtendOption_mono (fullReedSolomonCode_mono (by omega))).trans
        le_sup_right)
      rw [Submodule.span_singleton_le_iff_mem, hv₁_split]
      exact Submodule.add_mem_sup (Submodule.subset_span rfl)
        ((zeroExtendOption_mono (fullReedSolomonCode_mono (by omega))) hu₁_mem_k₂_pred)
    · rw [projReedSolomonCode_eq_sup_zeroExtendOption (by omega)]
      refine sup_le ?_ ((zeroExtendOption_mono (fullReedSolomonCode_mono (by omega))).trans
        le_sup_right)
      rw [Submodule.span_singleton_le_iff_mem, hv₂_split]
      exact Submodule.add_mem_sup (Submodule.subset_span rfl) hu₂_mem_k₂
  · have hsingle_mem : eInf ∈ projReedSolomonCode F k₁ ⊔ projReedSolomonCode F k₂ := by
      have hv₁_mem : projMonomialVec F 0 m₁ ∈
          projReedSolomonCode F k₁ ⊔ projReedSolomonCode F k₂ := by
        refine Submodule.mem_sup_left ?_
        rw [projReedSolomonCode_eq_sup_zeroExtendOption hk₁]
        exact Submodule.mem_sup_left (Submodule.subset_span rfl)
      have hu₁_mem : u₁ ∈ projReedSolomonCode F k₁ ⊔ projReedSolomonCode F k₂ := by
        refine Submodule.mem_sup_right ?_
        rw [projReedSolomonCode_eq_sup_zeroExtendOption (by omega)]
        exact Submodule.mem_sup_right hu₁_mem_k₂_pred
      have hsub : projMonomialVec F 0 m₁ - u₁ = eInf := by rw [hv₁_split, add_sub_cancel_right]
      rw [← hsub]
      exact Submodule.sub_mem _ hv₁_mem hu₁_mem
    refine sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr hsingle_mem) ?_
    have hk₂_eq : fullReedSolomonCode F k₂ =
        Submodule.span F {fun α : F ↦ α ^ m₂} ⊔ fullReedSolomonCode F (k₂ - 1) := by
      have hk₂_pred : k₂ - 1 = (m₂ : ℤ) := by omega
      have hk₂_cast : k₂ = (m₂ + 1 : ℕ) := by omega
      rw [hk₂_pred, hk₂_cast, fullReedSolomonCode_coe_nat_eq_span_pow,
        fullReedSolomonCode_coe_nat_eq_span_pow, ← Submodule.span_union]
      congr 1; ext x
      simp only [Finset.range_add_one, Finset.mem_insert, Finset.mem_range, Set.mem_ofPred_eq,
        Set.mem_union, Set.mem_singleton_iff]
      exact ⟨fun ⟨d, hd, hx⟩ ↦ hd.elim (fun hdm ↦ Or.inl (hdm ▸ hx.symm))
          (fun hdm ↦ Or.inr ⟨d, hdm, hx⟩),
        fun h ↦ h.elim (fun hx ↦ ⟨m₂, Or.inl rfl, hx.symm⟩)
          (fun ⟨d, hd, hx⟩ ↦ ⟨d, Or.inr hd, hx⟩)⟩
    rw [hk₂_eq, zeroExtendOption_sup]
    refine sup_le ?_ ?_
    · rw [zeroExtendOption_def, Submodule.map_span, Set.image_singleton,
        Submodule.span_singleton_le_iff_mem]
      have hv₂_mem : projMonomialVec F 0 m₂ ∈
          projReedSolomonCode F k₁ ⊔ projReedSolomonCode F k₂ := by
        refine Submodule.mem_sup_right ?_
        rw [projReedSolomonCode_eq_sup_zeroExtendOption (by omega)]
        exact Submodule.mem_sup_left (Submodule.subset_span rfl)
      have hsub : projMonomialVec F 0 m₂ - eInf = u₂ := by rw [hv₂_split, add_sub_cancel_left]
      change u₂ ∈ projReedSolomonCode F k₁ ⊔ projReedSolomonCode F k₂
      rw [← hsub]
      exact Submodule.sub_mem _ hv₂_mem hsingle_mem
    · refine le_trans ?_ le_sup_right
      rw [projReedSolomonCode_eq_sup_zeroExtendOption (by omega)]
      exact le_sup_right

end GeneralField

section FiniteField

variable {F : Type*} [Field F] [Fintype F]

/-- When $(\lvert F\rvert : \mathbb{Z}) + 1 \le k$, `projReedSolomonCode F k` fills the entire
ambient projective word space `⊤`. -/
@[simp]
theorem projReedSolomonCode_eq_top_of_card_add_one_le
    {k : ℤ} (hk : (Fintype.card F : ℤ) + 1 ≤ k) :
    projReedSolomonCode F k = ⊤ := by
  classical
  have hk1 : 1 ≤ k := by omega
  set m : ℕ := (k - 1).toNat
  let eInf : Option F → F := Pi.single none 1
  have hfull : fullReedSolomonCode F (k - 1) = ⊤ :=
    fullReedSolomonCode_eq_top_of_card_le (by omega)
  refine top_unique fun w _ ↦ ?_
  rw [projReedSolomonCode_eq_sup_zeroExtendOption hk1, hfull]
  have hu_mem : Function.ExtendByZero.linearMap F F Option.some (fun α : F ↦ α ^ m) ∈
      zeroExtendOption F (⊤ : LinearCode F F) :=
    Submodule.mem_map_of_mem Submodule.mem_top
  have hsingle_mem : eInf ∈
      Submodule.span F {projMonomialVec F 0 m} ⊔ zeroExtendOption F (⊤ : LinearCode F F) := by
    have hv_split : projMonomialVec F 0 m = eInf +
        Function.ExtendByZero.linearMap F F Option.some (fun α : F ↦ α ^ m) := by
      simpa [eInf] using eq_single_none_add_extendSome (projMonomialVec F 0 m)
    have heq : projMonomialVec F 0 m -
        Function.ExtendByZero.linearMap F F Option.some (fun α : F ↦ α ^ m) = eInf := by
      rw [hv_split, add_sub_cancel_right]
    rw [← heq]
    exact Submodule.sub_mem _ (Submodule.mem_sup_left (Submodule.subset_span rfl))
      (Submodule.mem_sup_right hu_mem)
  rw [eq_single_none_add_extendSome w]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ hsingle_mem)
    (Submodule.mem_sup_right (Submodule.mem_map_of_mem Submodule.mem_top))

/-- For $k \le \lvert F\rvert + 1$, the `Fin k.toNat`-indexed family of homogeneous monomial
vectors `i ↦ projMonomialVec F ((k - 1).toNat - i) i` is linearly independent over `F`. -/
theorem linearIndependent_projMonomialVec {k : ℤ} (hk : k ≤ Fintype.card F + 1) :
    LinearIndependent F
      (fun i : Fin k.toNat ↦ projMonomialVec F ((k - 1).toNat - i) i) := by
  by_cases hk0 : k ≤ 0
  · have h0 : k.toNat = 0 := Int.toNat_of_nonpos hk0
    rw [Fintype.linearIndependent_iff]
    exact fun _ _ i ↦ Fin.elim0 (h0 ▸ i)
  · set m : ℕ := (k - 1).toNat
    have hkt : k.toNat = m + 1 := by omega
    have hmq : m ≤ Fintype.card F := by omega
    suffices LinearIndependent F (fun i : Fin (m + 1) ↦ projMonomialVec F (m - i) i) by
      exact this.comp (finCongr hkt) (finCongr hkt).injective
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hc_last : c (Fin.last m) = 0 := by
      have hnone := congrFun hc none
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
        Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last, Nat.sub_self,
        projMonomialVec_none, pow_zero, mul_one] at hnone
      have hzero : (∑ j : Fin m, c j.castSucc * 0 ^ (m - (j : ℕ))) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by rw [zero_pow (by omega), mul_zero]
      rwa [hzero, zero_add] at hnone
    have hc_init : ∀ j : Fin m, c j.castSucc = 0 := by
      have hli := linearIndependent_row_grsVandermonde
        (Function.injective_id : Function.Injective (id : F → F)) 1 hmq
      refine Fintype.linearIndependent_iff.mp hli (fun j ↦ c j.castSucc) ?_
      ext α
      have hsome := congrFun hc (some α)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
        Fin.sum_univ_castSucc, Fin.val_castSucc, hc_last, zero_mul, add_zero,
        projMonomialVec_some] at hsome
      simpa [Matrix.row_apply] using hsome
    exact fun i ↦ Fin.lastCases hc_last hc_init i

/-- Set-indexed linear independence of `d ↦ projMonomialVec F ((k - 1).toNat - d) d` on
`Finset.range k.toNat` when $k \le \lvert F\rvert + 1$. -/
theorem linearIndepOn_projMonomialVec {k : ℤ} (hk : k ≤ Fintype.card F + 1) :
    LinearIndepOn F (fun d : ℕ ↦ projMonomialVec F ((k - 1).toNat - d) d)
      (Finset.range k.toNat : Set ℕ) := by
  let e : (Finset.range k.toNat : Set ℕ) ≃ Fin k.toNat :=
    { toFun := fun d ↦ ⟨d.1, Finset.mem_range.mp d.2⟩
      invFun := fun i ↦ ⟨i.1, Finset.mem_range.mpr i.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  exact (linearIndependent_projMonomialVec hk).comp e e.injective

/-- Canonical monomial `F`-basis of `projReedSolomonCode F k` indexed by `Fin k.toNat` whenever
$k \le \lvert F\rvert + 1$. -/
noncomputable def projReedSolomonBasis {k : ℤ} (hk : k ≤ Fintype.card F + 1) :
    Module.Basis (Fin k.toNat) F (projReedSolomonCode F k) :=
  (Module.Basis.span (linearIndependent_projMonomialVec hk)).map
    (LinearEquiv.ofEq _ _ projReedSolomonCode_eq_span_range.symm)

@[simp]
theorem coe_projReedSolomonBasis_apply {k : ℤ} (hk : k ≤ Fintype.card F + 1) (i : Fin k.toNat) :
    ((projReedSolomonBasis hk i : projReedSolomonCode F k) : Option F → F) =
      projMonomialVec F ((k - 1).toNat - i) i := by
  simp [projReedSolomonBasis]

/-- For $0 \le k \le \lvert F\rvert + 1$, `projReedSolomonCode F k` has exact dimension
`k.toNat`. -/
@[simp]
theorem finrank_projReedSolomonCode {k : ℤ} (hk0 : 0 ≤ k) (hk : k ≤ Fintype.card F + 1) :
    Module.finrank F (projReedSolomonCode F k) = k.toNat := by
  rcases eq_or_lt_of_le hk0 with rfl | _
  · simp
  · rw [Module.finrank_eq_card_basis (projReedSolomonBasis hk), Fintype.card_fin]

/-- Unconditional dimension formula for `projReedSolomonCode F k` at every $k \in \mathbb{Z}$:
`Module.finrank F (projReedSolomonCode F k) = min k.toNat (Fintype.card F + 1)`. -/
theorem finrank_projReedSolomonCode_eq_min (k : ℤ) :
    Module.finrank F (projReedSolomonCode F k) = min k.toNat (Fintype.card F + 1) := by
  by_cases hk0 : k ≤ 0
  · rw [projReedSolomonCode_of_nonpos hk0, finrank_bot, Int.toNat_of_nonpos hk0, Nat.zero_min]
  · by_cases hkq : k ≤ Fintype.card F + 1
    · rw [finrank_projReedSolomonCode (by omega) hkq, min_eq_left (by omega)]
    · rw [projReedSolomonCode_eq_top_of_card_add_one_le (by omega), finrank_top,
        Module.finrank_fintype_fun_eq_card, Fintype.card_option, min_eq_right (by omega)]

/-- Every nonzero codeword in `projReedSolomonCode F k` ($1 \le k \le \lvert F\rvert + 1$) has
Hamming weight at least `(Fintype.card F + 2 - k).toNat`. -/
theorem le_hammingNorm_of_mem_projReedSolomonCode [DecidableEq F] {k : ℤ}
    (hk1 : 1 ≤ k) (hk : k ≤ Fintype.card F + 1)
    {w : Option F → F} (hw : w ∈ projReedSolomonCode F k) (hw0 : w ≠ 0) :
    (Fintype.card F + 2 - k).toNat ≤ hammingNorm w := by
  set m : ℕ := (k - 1).toNat
  have hmq : m ≤ Fintype.card F := by omega
  rw [projReedSolomonCode_eq_sup_zeroExtendOption hk1] at hw
  rcases Submodule.mem_sup.mp hw with ⟨u, hu, v, hv, rfl⟩
  rw [Submodule.mem_span_singleton] at hu
  rcases hu with ⟨c, rfl⟩
  rcases mem_zeroExtendOption.mp hv with ⟨hv0, hvs⟩
  have hkm : (k - 1).toNat = m := rfl
  rw [mem_fullReedSolomonCode, hkm] at hvs
  rcases hvs with ⟨g, hg, hgv⟩
  let f : F[X] := c • Polynomial.X ^ m + g
  have hfeval : ∀ α : F, (c • projMonomialVec F 0 m + v) (some α) = f.eval α := fun α ↦ by
    simp [f, hgv α]
  have hfnone : (c • projMonomialVec F 0 m + v) none = c := by simp [hv0]
  have hwt_split : hammingNorm (c • projMonomialVec F 0 m + v) =
      (if c = 0 then 0 else 1) + hammingNorm (fun α : F ↦ f.eval α) := by
    simp only [hammingNorm, Finset.card_filter]
    rw [Fintype.sum_option]
    congr 1
    · simp [hfnone]
    · exact Finset.sum_congr rfl fun α _ ↦ by simp [hfeval α]
  rw [hwt_split]
  by_cases hc0 : c = 0
  · subst hc0
    simp only [↓reduceIte, zero_add]
    have hg0 : g ≠ 0 := by
      rintro rfl
      refine hw0 (funext fun p ↦ ?_)
      cases p with
      | none => simp [hv0]
      | some α => simp [← hgv α]
    have hm1 : 1 ≤ m := by
      by_contra hm0
      have hm_eq : m = 0 := by omega
      rw [hm_eq, Polynomial.mem_degreeLT, Nat.cast_zero] at hg
      refine hg0 (Polynomial.degree_eq_bot.mp ?_)
      cases hd : g.degree with
      | bot => rfl
      | coe d =>
        rw [hd] at hg
        exact absurd hg (not_lt.mpr (WithBot.coe_le_coe.mpr (Nat.zero_le d)))
    have hf_eq : (fun α : F ↦ f.eval α) = grsEvalLinearMap (id : F → F) 1 m ⟨g, hg⟩ := by
      ext α; simp [f]
    have hg_sub0 : (⟨g, hg⟩ : Polynomial.degreeLT F m) ≠ 0 :=
      fun h ↦ hg0 (congrArg Subtype.val h)
    rw [hf_eq]
    have hbound := card_sub_add_one_le_hammingNorm_grsEvalLinearMap
      (Function.injective_id : Function.Injective (id : F → F)) 1 hm1 hmq hg_sub0
    omega
  · simp only [hc0, ↓reduceIte]
    have hg_deg : g = 0 ∨ g.natDegree < m := by
      by_cases hg0 : g = 0
      · exact Or.inl hg0
      · exact Or.inr ((Polynomial.natDegree_lt_iff_degree_lt hg0).mpr
          (Polynomial.mem_degreeLT.mp hg))
    have hf_coeff : f.coeff m = c := by
      have hgm : g.coeff m = 0 :=
        Polynomial.coeff_eq_zero_of_degree_lt (Polynomial.mem_degreeLT.mp hg)
      simp [f, hgm]
    have hf0 : f ≠ 0 := fun h ↦ hc0 (by simpa [h] using hf_coeff.symm)
    have hf_deg : f.natDegree ≤ m := by
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
      · exact (Polynomial.natDegree_smul_le c (Polynomial.X ^ m)).trans (by simp)
      · rcases hg_deg with rfl | hlt
        · simp
        · omega
    let Z : Finset F := Finset.univ.filter fun α : F ↦ f.eval α = 0
    have hZ_sub : Z ⊆ f.roots.toFinset := fun α hα ↦ by
      rw [Finset.mem_filter] at hα
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hf0, Polynomial.IsRoot.def]
      exact hα.2
    have hZ_card : Z.card ≤ m :=
      (Finset.card_le_card hZ_sub).trans
        ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' f).trans hf_deg))
    have hpart := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset F)) (fun α : F ↦ f.eval α = 0)
    rw [Finset.card_univ] at hpart
    have hwt : hammingNorm (fun α : F ↦ f.eval α) =
        (Finset.univ.filter fun α : F ↦ ¬ f.eval α = 0).card := (rfl)
    rw [← hwt] at hpart
    change Z.card + hammingNorm (fun α : F ↦ f.eval α) = Fintype.card F at hpart
    omega

/-- For $1 \le k \le \lvert F\rvert + 1$, `projReedSolomonCode F k` has exact minimum Hamming
distance `(Fintype.card F + 2 - k).toNat`. -/
@[simp]
theorem hammingMinDist_projReedSolomonCode [DecidableEq F] {k : ℤ}
    (hk1 : 1 ≤ k) (hk : k ≤ Fintype.card F + 1) :
    (projReedSolomonCode F k : Set (Option F → F)).hammingMinDist =
      (Fintype.card F + 2 - k).toNat := by
  have hne : projReedSolomonCode F k ≠ ⊥ := projReedSolomonCode_ne_bot hk1
  have hub := finrank_add_hammingMinDist_le_card_add_one hne
  rw [finrank_projReedSolomonCode (by omega) hk, Fintype.card_option] at hub
  refine le_antisymm (by omega) ?_
  have hne_add : (projReedSolomonCode F k).toAddSubgroup ≠ ⊥ :=
    fun h ↦ hne (Submodule.toAddSubgroup_injective h)
  have hlb : (Fintype.card F + 2 - k).toNat ≤
      ((projReedSolomonCode F k).toAddSubgroup : Set (Option F → F)).hammingMinDist := by
    rw [Set.le_hammingMinDist_iff_hammingNorm hne_add]
    exact fun _ hw hw0 ↦ le_hammingNorm_of_mem_projReedSolomonCode hk1 hk hw hw0
  simpa only [Submodule.coe_toAddSubgroup] using hlb

/-- **Projective Reed–Solomon codes are MDS**: for $1 \le k \le \lvert F\rvert + 1$,
`projReedSolomonCode F k` is Maximum Distance Separable over `F`. -/
theorem isMDS_projReedSolomonCode [DecidableEq F] {k : ℤ}
    (hk1 : 1 ≤ k) (hk : k ≤ Fintype.card F + 1) :
    IsMDS (projReedSolomonCode F k) := by
  rw [isMDS_iff_of_ne_bot (projReedSolomonCode_ne_bot hk1),
    finrank_projReedSolomonCode (by omega) hk, hammingMinDist_projReedSolomonCode hk1 hk,
    Fintype.card_option]
  omega

variable (F) in
/-- **Euclidean self-family duality of projective Reed–Solomon codes**: for every integer
$k \in \mathbb{Z}$, the Euclidean dual of `projReedSolomonCode F k` is
`projReedSolomonCode F (Fintype.card F + 1 - k)`. -/
@[simp]
theorem euclideanDual_projReedSolomonCode (k : ℤ) :
    (projReedSolomonCode F k).euclideanDual =
      projReedSolomonCode F (Fintype.card F + 1 - k) := by
  by_cases hk0 : k ≤ 0
  · rw [projReedSolomonCode_of_nonpos hk0, Submodule.euclideanDual_bot_eq_top,
      projReedSolomonCode_eq_top_of_card_add_one_le (by omega)]
  · by_cases hkq : (Fintype.card F : ℤ) + 1 ≤ k
    · rw [projReedSolomonCode_eq_top_of_card_add_one_le hkq, Submodule.euclideanDual_top_eq_bot,
        projReedSolomonCode_of_nonpos (by omega)]
    · have hk1 : 1 ≤ k := by omega
      set k' : ℤ := Fintype.card F + 1 - k
      have hk'1 : 1 ≤ k' := by omega
      have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
      set m : ℕ := (k - 1).toNat
      set m' : ℕ := (k' - 1).toNat
      have hmm' : m + m' = Fintype.card F - 1 := by omega
      have hle : projReedSolomonCode F k' ≤ (projReedSolomonCode F k).euclideanDual := by
        rw [Submodule.le_euclideanDual_comm, projReedSolomonCode_eq_span_projMonomialVec hk1,
          projReedSolomonCode_eq_span_projMonomialVec hk'1, Submodule.span_le]
        rintro _ ⟨d, hd, rfl⟩
        rw [SetLike.mem_coe, Submodule.mem_euclideanDual_span]
        rintro _ ⟨e, he, rfl⟩
        rw [Finset.mem_range] at hd he
        have hd_le : d ≤ m := by omega
        have he_le : e ≤ m' := by omega
        change projMonomialVec F (m' - e) e ⬝ᵥ projMonomialVec F (m - d) d = 0
        rw [dotProduct, Fintype.sum_option, projMonomialVec_none, projMonomialVec_none]
        have hsum_some : (∑ α : F, projMonomialVec F (m' - e) e (some α) *
            projMonomialVec F (m - d) d (some α)) = ∑ α : F, α ^ (e + d) :=
          Finset.sum_congr rfl fun α _ ↦ by
            rw [projMonomialVec_some, projMonomialVec_some, pow_add]
        rw [hsum_some, sum_pow_eq_ite_card_sub_one]
        by_cases htop : e + d = Fintype.card F - 1
        · have he_eq : e = m' := by omega
          have hd_eq : d = m := by omega
          have hcond : e + d ≠ 0 ∧ (Fintype.card F - 1) ∣ (e + d) :=
            ⟨by omega, by rw [htop]⟩
          rw [ite_eq_left hcond, he_eq, hd_eq, Nat.sub_self, Nat.sub_self, pow_zero, mul_one,
            add_neg_cancel]
        · have hlt : e + d < Fintype.card F - 1 := by omega
          have hndvd : ¬ (e + d ≠ 0 ∧ (Fintype.card F - 1) ∣ (e + d)) := by
            rintro ⟨hne0, hdvd⟩
            exact not_le_of_gt hlt (Nat.le_of_dvd (Nat.pos_of_ne_zero hne0) hdvd)
          have hnone0 : (0 : F) ^ (m' - e) * (0 : F) ^ (m - d) = 0 := by
            by_cases hem : e < m'
            · rw [zero_pow (Nat.sub_ne_zero_of_lt hem), zero_mul]
            · have hdm : d < m := by omega
              rw [zero_pow (Nat.sub_ne_zero_of_lt hdm), mul_zero]
          rw [hnone0, ite_eq_right hndvd, add_zero]
      refine (Submodule.eq_of_le_of_finrank_eq hle ?_).symm
      have hdim := Submodule.finrank_add_finrank_euclideanDual (projReedSolomonCode F k)
      rw [finrank_projReedSolomonCode (by omega) (by omega), Fintype.card_option] at hdim
      rw [finrank_projReedSolomonCode (by omega) (by omega)]
      omega

/-- Whenever $2k = \lvert F\rvert + 1$ (so $\lvert F\rvert$ is odd and
$k = (\lvert F\rvert + 1)/2$), `projReedSolomonCode F k` is Euclidean self-dual. -/
theorem isSelfDual_projReedSolomonCode_of_two_mul_eq {k : ℤ}
    (hk : 2 * k = (Fintype.card F : ℤ) + 1) :
    (projReedSolomonCode F k).IsSelfDual := by
  rw [Submodule.isSelfDual_iff, euclideanDual_projReedSolomonCode]
  congr 1; omega

/-- **Intersection of projective Reed–Solomon codes**: over a finite field $F$, for integers
$1 \le k_1 < k_2 \le \lvert F\rvert$, the intersection of `projReedSolomonCode F k₁` and
`projReedSolomonCode F k₂` is `zeroExtendOption F (fullReedSolomonCode F (k₁ - 1))`. -/
theorem projReedSolomonCode_inf {k₁ k₂ : ℤ}
    (hk₁ : 1 ≤ k₁) (hk₁₂ : k₁ < k₂) (hk₂ : k₂ ≤ Fintype.card F) :
    projReedSolomonCode F k₁ ⊓ projReedSolomonCode F k₂ =
      zeroExtendOption F (fullReedSolomonCode F (k₁ - 1)) := by
  refine le_antisymm ?_ (le_inf (zeroExtendOption_fullReedSolomonCode_pred_le le_rfl)
    (zeroExtendOption_fullReedSolomonCode_pred_le hk₁₂.le))
  rintro w ⟨hw₁, hw₂⟩
  set m₁ : ℕ := (k₁ - 1).toNat
  set m₂ : ℕ := (k₂ - 1).toNat
  have hm₁₂ : m₁ < m₂ := by omega
  have hm₂q : m₂ + 1 ≤ Fintype.card F := by omega
  rw [projReedSolomonCode_eq_sup_zeroExtendOption hk₁] at hw₁
  rw [projReedSolomonCode_eq_sup_zeroExtendOption (by omega)] at hw₂
  rcases Submodule.mem_sup.mp hw₁ with ⟨u₁, hu₁, v₁, hv₁, rfl⟩
  rw [Submodule.mem_span_singleton] at hu₁
  rcases hu₁ with ⟨c₁, rfl⟩
  rcases Submodule.mem_sup.mp hw₂ with ⟨u₂, hu₂, v₂, hv₂, hw_eq⟩
  rw [Submodule.mem_span_singleton] at hu₂
  rcases hu₂ with ⟨c₂, rfl⟩
  rcases mem_zeroExtendOption.mp hv₁ with ⟨hv₁0, hv₁s⟩
  rcases mem_zeroExtendOption.mp hv₂ with ⟨hv₂0, hv₂s⟩
  have hc_eq : c₂ = c₁ := by simpa [hv₁0, hv₂0] using congrFun hw_eq none
  subst hc_eq
  rcases mem_fullReedSolomonCode.mp hv₁s with ⟨f₁, hf₁, hf₁v⟩
  rcases mem_fullReedSolomonCode.mp hv₂s with ⟨f₂, hf₂, hf₂v⟩
  let P : F[X] := (c₂ • Polynomial.X ^ m₂ + f₂) - (c₂ • Polynomial.X ^ m₁ + f₁)
  have hP_deg : P ∈ Polynomial.degreeLT F (m₂ + 1) := by
    refine Submodule.sub_mem _ (Submodule.add_mem _ ?_ ?_) (Submodule.add_mem _ ?_ ?_)
    · refine Submodule.smul_mem _ _ ?_
      rw [Polynomial.mem_degreeLT, Polynomial.degree_X_pow]
      exact Nat.cast_lt.mpr (Nat.lt_succ_self m₂)
    · rw [Polynomial.mem_degreeLT] at hf₂ ⊢
      exact hf₂.trans_le (Nat.cast_le.mpr (by omega))
    · refine Submodule.smul_mem _ _ ?_
      rw [Polynomial.mem_degreeLT, Polynomial.degree_X_pow]
      exact Nat.cast_lt.mpr (by omega)
    · rw [Polynomial.mem_degreeLT] at hf₁ ⊢
      exact hf₁.trans_le (Nat.cast_le.mpr (by omega))
  have hP_eval : grsEvalLinearMap (id : F → F) 1 (m₂ + 1) ⟨P, hP_deg⟩ = 0 := by
    ext α
    have hsome := congrFun hw_eq (some α)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, projMonomialVec_some,
      ← hf₁v α, ← hf₂v α] at hsome
    change c₂ * α ^ m₂ + f₂.eval α = c₂ * α ^ m₁ + f₁.eval α at hsome
    simp only [grsEvalLinearMap_apply, Pi.one_apply, Units.val_one, one_mul, id_eq, Pi.zero_apply,
      P, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_smul, Polynomial.eval_pow,
      Polynomial.eval_X, smul_eq_mul]
    exact sub_eq_zero.mpr hsome
  have hP0 : P = 0 := by
    have hinj := injective_grsEvalLinearMap
      (Function.injective_id : Function.Injective (id : F → F))
      1 hm₂q (a₁ := ⟨P, hP_deg⟩) (a₂ := 0) (by simpa using hP_eval)
    exact congrArg Subtype.val hinj
  have hc0 : c₂ = 0 := by
    have hcoeff := congrArg (fun q : F[X] ↦ q.coeff m₂) hP0
    have hf₂_c : f₂.coeff m₂ = 0 :=
      Polynomial.coeff_eq_zero_of_degree_lt (Polynomial.mem_degreeLT.mp hf₂)
    have hf₁_c : f₁.coeff m₂ = 0 :=
      Polynomial.coeff_eq_zero_of_degree_lt
        ((Polynomial.mem_degreeLT.mp hf₁).trans_le (Nat.cast_le.mpr (by omega)))
    have hm_ne : m₂ ≠ m₁ := ne_of_gt hm₁₂
    simpa [P, hf₂_c, hf₁_c, hm_ne] using hcoeff
  subst hc0
  simpa using mem_zeroExtendOption.mpr ⟨hv₁0, hv₁s⟩

/-- **Non-inclusion of projective Reed–Solomon codes**: over a finite field $F$, for any integers
$1 \le k_1 < k_2 \le \lvert F\rvert$, `projReedSolomonCode F k₁` is NOT contained in
`projReedSolomonCode F k₂`. -/
theorem not_projReedSolomonCode_le {k₁ k₂ : ℤ}
    (hk₁ : 1 ≤ k₁) (hk₁₂ : k₁ < k₂) (hk₂ : k₂ ≤ Fintype.card F) :
    ¬ projReedSolomonCode F k₁ ≤ projReedSolomonCode F k₂ := by
  intro hle
  have hinf : projReedSolomonCode F k₁ =
      zeroExtendOption F (fullReedSolomonCode F (k₁ - 1)) := by
    rw [← inf_eq_left.mpr hle, projReedSolomonCode_inf hk₁ hk₁₂ hk₂]
  have hdim := congrArg (fun C : LinearCode F (Option F) ↦ Module.finrank F C) hinf
  rw [finrank_projReedSolomonCode (by omega) (by omega), finrank_zeroExtendOption,
    finrank_fullReedSolomonCode (by omega) (by omega)] at hdim
  omega

end FiniteField

end ProjectiveReedSolomon

/-! ### 6. Concrete `[6, 3, 4]_5` self-dual MDS and non-inclusion witnesses over `ZMod 5` -/

section ConcreteWitness

/-- Local primality fact for `5`, synthesizing `Field (ZMod 5)` in the concrete benchmarks below
without exporting a global instance. -/
local instance instFactPrimeFivePRS : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

/-- Non-vacuity witness: `projReedSolomonCode (ZMod 5) 3` is Maximum Distance Separable over
`ZMod 5`. -/
theorem isMDS_projReedSolomonCode_zmod_five :
    IsMDS (projReedSolomonCode (ZMod 5) 3) :=
  isMDS_projReedSolomonCode (by omega) (by simp)

/-- `projReedSolomonCode (ZMod 5) 3` has dimension `3` over `ZMod 5`. -/
theorem finrank_projReedSolomonCode_zmod_five :
    Module.finrank (ZMod 5) (projReedSolomonCode (ZMod 5) 3) = 3 :=
  finrank_projReedSolomonCode (by omega) (by simp)

/-- `projReedSolomonCode (ZMod 5) 3` has minimum Hamming distance `4` on `Option (ZMod 5)`. -/
theorem hammingMinDist_projReedSolomonCode_zmod_five :
    (projReedSolomonCode (ZMod 5) 3 : Set (Option (ZMod 5) → ZMod 5)).hammingMinDist = 4 :=
  hammingMinDist_projReedSolomonCode (by omega) (by simp)

/-- `projReedSolomonCode (ZMod 5) 3` is a `[6, 3, 4]_5` Euclidean self-dual MDS code. -/
theorem isSelfDual_projReedSolomonCode_zmod_five :
    (projReedSolomonCode (ZMod 5) 3).IsSelfDual :=
  isSelfDual_projReedSolomonCode_of_two_mul_eq (by rw [ZMod.card]; norm_num)

/-- Non-inclusion witness: `projReedSolomonCode (ZMod 5) 2` is not contained in
`projReedSolomonCode (ZMod 5) 3`. -/
theorem not_projReedSolomonCode_zmod_five_two_le_three :
    ¬ projReedSolomonCode (ZMod 5) 2 ≤ projReedSolomonCode (ZMod 5) 3 :=
  not_projReedSolomonCode_le (by omega) (by omega) (by simp)

/-- Concrete intersection identity over `ZMod 5`:
`projReedSolomonCode (ZMod 5) 2 ⊓ projReedSolomonCode (ZMod 5) 3 =
zeroExtendOption (ZMod 5) (fullReedSolomonCode (ZMod 5) 1)`. -/
theorem projReedSolomonCode_inf_zmod_five :
    projReedSolomonCode (ZMod 5) 2 ⊓ projReedSolomonCode (ZMod 5) 3 =
      zeroExtendOption (ZMod 5) (fullReedSolomonCode (ZMod 5) 1) :=
  projReedSolomonCode_inf (by omega) (by omega) (by simp)

/-- Sharpness of `k₂ ≤ Fintype.card F` in `projReedSolomonCode_inf`: at `k₁ = 2` and `k₂ = 6 =
Fintype.card (ZMod 5) + 1`, the intersection equals `projReedSolomonCode (ZMod 5) 2` rather than
`zeroExtendOption (ZMod 5) (fullReedSolomonCode (ZMod 5) 1)`. -/
theorem not_projReedSolomonCode_inf_eq_zeroExtendOption_zmod_five_six :
    projReedSolomonCode (ZMod 5) 2 ⊓ projReedSolomonCode (ZMod 5) 6 ≠
      zeroExtendOption (ZMod 5) (fullReedSolomonCode (ZMod 5) 1) := by
  rw [projReedSolomonCode_eq_top_of_card_add_one_le (k := 6) (by rw [ZMod.card]; omega),
    inf_top_eq]
  intro h
  have hdim := congrArg
    (fun C : LinearCode (ZMod 5) (Option (ZMod 5)) ↦ Module.finrank (ZMod 5) C) h
  rw [finrank_projReedSolomonCode (by omega) (by simp), finrank_zeroExtendOption,
    finrank_fullReedSolomonCode (by omega) (by simp)] at hdim
  omega

end ConcreteWitness

end Coding
