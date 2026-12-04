module

public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.TensorProduct.Basis

import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.InvariantBasisNumber
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Integral Unitary Kodaira-Spencer Isomorphism for PEL Shimura Varieties

Integral linear-algebraic and deformation-theoretic formalization of the Kodaira-Spencer
isomorphism for signature-`(a, b)` unitary PEL Shimura varieties over any commutative ring `R`,
following Kai-Wen Lan (*Arithmetic Compactifications of PEL-Type Shimura Varieties*, LMS
Monographs 36, Princeton University Press, 2013, Section 2.3, Theorem 2.3.5.2) and Ellen Eischen,
Michael Harris, Jian-Shu Li, and Christopher Skinner (*Forum of Mathematics, Pi* 8, e9, 2020,
Section 2.3):

1. **Unitary PEL Hodge Filtration**: Lagrangian isotropy of `pelWeilForm` and `Module.finrank R`.
2. **Gauss-Manin Higgs Skew-Adjointness**: Proves `(A⁺, A⁻) ∈ pelCompatibleSubmod P` iff
   `A⁻ = -((P⁺)⁻¹)ᵀ * (A⁺)ᵀ * P⁻`, identifying PEL tangent deformations with `M_{a × b}(R)`.
3. **Integral Unitary Kodaira-Spencer Isomorphism**: `unitaryKsEquiv` and `pelCotangentKsEquiv`.
4. **`GL_a(R) × GL_b(R)` Equivariance**: Congruence equivariance and weight `(det g⁺)^b (det g⁻)^a`.
5. **Serre-Tate Duality and Isogenies**: Biorthogonality and prime-to-`p` `primeToPIsogenyKsEquiv`.
6. **Closed `(2, 2)` and `(3, 2)` Realizations and Sharpness**: Models over `ℤ`, `ℚ`, and `ZMod 5`.

## Main declarations

- `NumberTheory.ShimuraVarieties.KodairaUnitaryKs.PelPairing`
- `NumberTheory.ShimuraVarieties.KodairaUnitaryKs.pelWeilForm`
- `NumberTheory.ShimuraVarieties.KodairaUnitaryKs.quotPosDualEquiv`
- `NumberTheory.ShimuraVarieties.KodairaUnitaryKs.quotNegDualEquiv`
- `NumberTheory.ShimuraVarieties.KodairaUnitaryKs.finrank_hodgeSubmod`
- `NumberTheory.ShimuraVarieties.KodairaUnitaryKs.PelHiggsPair`
- `NumberTheory.ShimuraVarieties.KodairaUnitaryKs.pelCompatibleSubmod`
- `NumberTheory.ShimuraVarieties.KodairaUnitaryKs.unitaryKsEquiv`
- `NumberTheory.ShimuraVarieties.KodairaUnitaryKs.pelCotangentKsEquiv`
- `NumberTheory.ShimuraVarieties.KodairaUnitaryKs.HodgeFrameChange`
- `NumberTheory.ShimuraVarieties.KodairaUnitaryKs.det_congruenceEquiv_toLinearMap`
- `NumberTheory.ShimuraVarieties.KodairaUnitaryKs.serreTatePair`
- `NumberTheory.ShimuraVarieties.KodairaUnitaryKs.PelIsogenyPullback`
- `NumberTheory.ShimuraVarieties.KodairaUnitaryKs.primeToPIsogenyKsEquiv`
- `NumberTheory.ShimuraVarieties.KodairaUnitaryKs.siegelSymSubmod_finrank_two_lt_unitary`
-/

@[expose] public section

open Matrix TensorProduct
open scoped Kronecker Matrix TensorProduct

namespace NumberTheory.ShimuraVarieties.KodairaUnitaryKs

/-! ### 1. Signature-`(a, b)` Unitary PEL Hodge Filtration and Alternating Weil Pairing -/

private theorem sum_smul_single_eq {R : Type*} [CommRing R] {n : ℕ} (u : Fin n → R) :
    (∑ i : Fin n, u i • Pi.single i (1 : R)) = u := funext fun k ↦ by simp [Pi.single_apply]
private theorem dot_single_left {R : Type*} [CommRing R] {n : ℕ} (i : Fin n) (v : Fin n → R) :
    dotProduct (Pi.single i (1 : R)) v = v i := by simp [dotProduct, Pi.single_apply]
private theorem dot_single_right {R : Type*} [CommRing R] {n : ℕ} (v : Fin n → R) (i : Fin n) :
    dotProduct v (Pi.single i (1 : R)) = v i := by simp [dotProduct, Pi.single_apply]
private theorem gl_mul_inv_val {R : Type*} [CommRing R] {n : ℕ}
    (G : Matrix.GeneralLinearGroup (Fin n) R) : G.val * (G⁻¹).val = 1 :=
  congrArg Units.val (mul_inv_cancel G)
private theorem gl_inv_mul_val {R : Type*} [CommRing R] {n : ℕ}
    (G : Matrix.GeneralLinearGroup (Fin n) R) : (G⁻¹).val * G.val = 1 :=
  congrArg Units.val (inv_mul_cancel G)
private theorem gl_transpose_inv_mul {R : Type*} [CommRing R] {n : ℕ}
    (G : Matrix.GeneralLinearGroup (Fin n) R) : ((G⁻¹).val)ᵀ * (G.val)ᵀ = 1 := by
  rw [← transpose_mul, gl_mul_inv_val, transpose_one]
private theorem gl_transpose_mul_inv {R : Type*} [CommRing R] {n : ℕ}
    (G : Matrix.GeneralLinearGroup (Fin n) R) : (G.val)ᵀ * ((G⁻¹).val)ᵀ = 1 := by
  rw [← transpose_mul, gl_inv_mul_val, transpose_one]
private theorem eq_zero_of_gl_transpose_mulVec {R : Type*} [CommRing R] {n : ℕ}
    (G : Matrix.GeneralLinearGroup (Fin n) R) {v : Fin n → R} (hv : (G.val)ᵀ *ᵥ v = 0) : v = 0 := by
  calc
    v = (((G⁻¹).val)ᵀ * (G.val)ᵀ) *ᵥ v := by rw [gl_transpose_inv_mul, one_mulVec]
    _ = ((G⁻¹).val)ᵀ *ᵥ ((G.val)ᵀ *ᵥ v) := (mulVec_mulVec v ((G⁻¹).val)ᵀ (G.val)ᵀ).symm
    _ = 0 := by rw [hv, mulVec_zero]
private theorem finrank_matrix_fin {R : Type*} [CommRing R] [StrongRankCondition R] (a b : ℕ) :
    Module.finrank R (Matrix (Fin a) (Fin b) R) = a * b := by
  rw [Module.finrank_matrix R R (Fin a) (Fin b), Fintype.card_fin, Fintype.card_fin,
    Module.finrank_self, mul_one]
private def deRhamFlatEquiv (R : Type*) [CommRing R] (a b : ℕ) :
    (((Fin a → R) × (Fin b → R)) × ((Fin b → R) × (Fin a → R))) ≃ₗ[R]
      (((Fin a ⊕ Fin b) ⊕ (Fin b ⊕ Fin a)) → R) where
  toFun x := Sum.elim (Sum.elim x.1.1 x.1.2) (Sum.elim x.2.1 x.2.2)
  map_add' _ _ := funext fun s ↦ match s with
    | Sum.inl (Sum.inl _) => rfl | Sum.inl (Sum.inr _) => rfl
    | Sum.inr (Sum.inl _) => rfl | Sum.inr (Sum.inr _) => rfl
  map_smul' _ _ := funext fun s ↦ match s with
    | Sum.inl (Sum.inl _) => rfl | Sum.inl (Sum.inr _) => rfl
    | Sum.inr (Sum.inl _) => rfl | Sum.inr (Sum.inr _) => rfl
  invFun f := ((fun i ↦ f (Sum.inl (Sum.inl i)), fun j ↦ f (Sum.inl (Sum.inr j))),
    (fun j ↦ f (Sum.inr (Sum.inl j)), fun i ↦ f (Sum.inr (Sum.inr i))))
  left_inv _ := rfl
  right_inv _ := funext fun s ↦ match s with
    | Sum.inl (Sum.inl _) => rfl | Sum.inl (Sum.inr _) => rfl
    | Sum.inr (Sum.inl _) => rfl | Sum.inr (Sum.inr _) => rfl

/-- Unimodular pairing matrices `(P⁺, P⁻) ∈ GL_a(R) × GL_b(R)` for signature `(a, b)`. -/
structure PelPairing (R : Type*) [CommRing R] (a b : ℕ) where
  /-- Invertible `a × a` pairing matrix coupling `ω⁺` and `Q⁻`. -/
  pairPos : Matrix.GeneralLinearGroup (Fin a) R
  /-- Invertible `b × b` pairing matrix coupling `Q⁺` and `ω⁻`. -/
  pairNeg : Matrix.GeneralLinearGroup (Fin b) R
/-- Extensionality for `PelPairing`. -/
@[scoped ext] theorem pelPairing_ext {R : Type*} [CommRing R] {a b : ℕ} {P₁ P₂ : PelPairing R a b}
    (hPos : P₁.pairPos = P₂.pairPos) (hNeg : P₁.pairNeg = P₂.pairNeg) : P₁ = P₂ :=
  congrArg₂ PelPairing.mk hPos hNeg
/-- Eta reconstruction law for `PelPairing`. -/
theorem pelPairing_fields {R : Type*} [CommRing R] {a b : ℕ} (P : PelPairing R a b) :
    PelPairing.mk P.pairPos P.pairNeg = P := rfl
/-- Bilinear cross-pairing `⟨u⁺, q⁻⟩_{P⁺} = q⁻ ⬝ᵥ (P⁺ *ᵥ u⁺)` between `ω⁺` and `Q⁻`. -/
def pelCrossPos {R : Type*} [CommRing R] {a b : ℕ} (P : PelPairing R a b) :
    (Fin a → R) →ₗ[R] (Fin a → R) →ₗ[R] R where
  toFun uPos := { toFun := fun qNeg ↦ dotProduct qNeg (P.pairPos.val *ᵥ uPos)
                  map_add' := fun q₁ q₂ ↦ add_dotProduct q₁ q₂ (P.pairPos.val *ᵥ uPos)
                  map_smul' := fun _ _ ↦ by simp [smul_dotProduct] }
  map_add' u₁ u₂ := LinearMap.ext fun qNeg ↦ by
    change dotProduct qNeg (P.pairPos.val *ᵥ (u₁ + u₂)) =
      dotProduct qNeg (P.pairPos.val *ᵥ u₁) + dotProduct qNeg (P.pairPos.val *ᵥ u₂)
    rw [mulVec_add, dotProduct_add]
  map_smul' r u := LinearMap.ext fun qNeg ↦ by
    change dotProduct qNeg (P.pairPos.val *ᵥ (r • u)) = r • dotProduct qNeg (P.pairPos.val *ᵥ u)
    rw [mulVec_smul, dotProduct_smul]
/-- Evaluation formula for `pelCrossPos`. -/
@[scoped simp] theorem pelCrossPos_apply {R : Type*} [CommRing R] {a b : ℕ} (P : PelPairing R a b)
    (uPos qNeg : Fin a → R) : pelCrossPos P uPos qNeg = dotProduct qNeg (P.pairPos.val *ᵥ uPos) :=
  rfl
/-- Transpose-adjoint rewrite `⟨u⁺, q⁻⟩_{P⁺} = u⁺ ⬝ᵥ ((P⁺)ᵀ *ᵥ q⁻)`. -/
theorem pelCrossPos_eq_dot_transpose {R : Type*} [CommRing R] {a b : ℕ} (P : PelPairing R a b)
    (uPos qNeg : Fin a → R) :
    pelCrossPos P uPos qNeg = dotProduct uPos ((P.pairPos.val)ᵀ *ᵥ qNeg) := by
  rw [pelCrossPos_apply, dotProduct_mulVec, dotProduct_comm, mulVec_transpose]
/-- Bilinear cross-pairing `⟨q⁺, u⁻⟩_{P⁻} = q⁺ ⬝ᵥ (P⁻ *ᵥ u⁻)` between `Q⁺` and `ω⁻`. -/
def pelCrossNeg {R : Type*} [CommRing R] {a b : ℕ} (P : PelPairing R a b) :
    (Fin b → R) →ₗ[R] (Fin b → R) →ₗ[R] R where
  toFun qPos := { toFun := fun uNeg ↦ dotProduct qPos (P.pairNeg.val *ᵥ uNeg)
                  map_add' := fun _ _ ↦ by rw [mulVec_add, dotProduct_add]
                  map_smul' := fun _ _ ↦ by rw [mulVec_smul, dotProduct_smul, RingHom.id_apply] }
  map_add' q₁ q₂ := LinearMap.ext fun uNeg ↦ add_dotProduct q₁ q₂ (P.pairNeg.val *ᵥ uNeg)
  map_smul' r q := LinearMap.ext fun uNeg ↦ smul_dotProduct r q (P.pairNeg.val *ᵥ uNeg)
/-- Evaluation formula for `pelCrossNeg`. -/
@[scoped simp] theorem pelCrossNeg_apply {R : Type*} [CommRing R] {a b : ℕ} (P : PelPairing R a b)
    (qPos uNeg : Fin b → R) : pelCrossNeg P qPos uNeg = dotProduct qPos (P.pairNeg.val *ᵥ uNeg) :=
  rfl
/-- Transpose-adjoint rewrite `⟨q⁺, u⁻⟩_{P⁻} = ((P⁻)ᵀ *ᵥ q⁺) ⬝ᵥ u⁻`. -/
theorem pelCrossNeg_eq_transpose_dot {R : Type*} [CommRing R] {a b : ℕ} (P : PelPairing R a b)
    (qPos uNeg : Fin b → R) :
    pelCrossNeg P qPos uNeg = dotProduct ((P.pairNeg.val)ᵀ *ᵥ qPos) uNeg := by
  rw [pelCrossNeg_apply, dotProduct_mulVec, mulVec_transpose]
/-- Alternating PEL Weil bilinear form on `H = H⁺ ⊕ H⁻`. -/
def pelWeilForm {R : Type*} [CommRing R] {a b : ℕ} (P : PelPairing R a b) :
    (((Fin a → R) × (Fin b → R)) × ((Fin b → R) × (Fin a → R))) →ₗ[R]
      (((Fin a → R) × (Fin b → R)) × ((Fin b → R) × (Fin a → R))) →ₗ[R] R where
  toFun x :=
    { toFun := fun y ↦ pelCrossNeg P x.1.2 y.2.1 + pelCrossPos P x.1.1 y.2.2 -
        pelCrossNeg P y.1.2 x.2.1 - pelCrossPos P y.1.1 x.2.2
      map_add' := fun _ _ ↦ by
        simp only [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply]
        ring
      map_smul' := fun _ _ ↦ by
        simp only [Prod.smul_fst, Prod.smul_snd, map_smul, LinearMap.smul_apply,
          RingHom.id_apply, smul_eq_mul]
        ring }
  map_add' _ _ := LinearMap.ext fun _ ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Prod.fst_add, Prod.snd_add,
      map_add]
    ring
  map_smul' _ _ := LinearMap.ext fun _ ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Prod.smul_fst, Prod.smul_snd,
      map_smul, RingHom.id_apply, smul_eq_mul]
    ring
/-- Explicit coordinate expansion of `pelWeilForm`. -/
@[scoped simp] theorem pelWeilForm_apply {R : Type*} [CommRing R] {a b : ℕ} (P : PelPairing R a b)
    (x y : ((Fin a → R) × (Fin b → R)) × ((Fin b → R) × (Fin a → R))) :
    pelWeilForm P x y = pelCrossNeg P x.1.2 y.2.1 + pelCrossPos P x.1.1 y.2.2 -
      pelCrossNeg P y.1.2 x.2.1 - pelCrossPos P y.1.1 x.2.2 := rfl
/-- `pelWeilForm` is alternating (`⟨x, x⟩_P = 0`) over every commutative ring `R`. -/
theorem pelWeilForm_self_eq_zero {R : Type*} [CommRing R] {a b : ℕ} (P : PelPairing R a b)
    (x : ((Fin a → R) × (Fin b → R)) × ((Fin b → R) × (Fin a → R))) : pelWeilForm P x x = 0 := by
  rw [pelWeilForm_apply]
  ring
/-- `pelWeilForm` is skew-symmetric (`⟨y, x⟩_P = -⟨x, y⟩_P`). -/
theorem pelWeilForm_swap {R : Type*} [CommRing R] {a b : ℕ} (P : PelPairing R a b)
    (x y : ((Fin a → R) × (Fin b → R)) × ((Fin b → R) × (Fin a → R))) :
    pelWeilForm P y x = -pelWeilForm P x y := by
  rw [pelWeilForm_apply, pelWeilForm_apply]
  ring
/-- Total isotropy of `H⁺ ⊕ 0` under `pelWeilForm`. -/
theorem pelWeilForm_pos_isotropy {R : Type*} [CommRing R] {a b : ℕ} (P : PelPairing R a b)
    (xPos yPos : (Fin a → R) × (Fin b → R)) :
    pelWeilForm P (xPos, (0, 0)) (yPos, (0, 0)) = 0 := by simp [pelWeilForm_apply]
/-- Total isotropy of `0 ⊕ H⁻` under `pelWeilForm`. -/
theorem pelWeilForm_neg_isotropy {R : Type*} [CommRing R] {a b : ℕ} (P : PelPairing R a b)
    (xNeg yNeg : (Fin b → R) × (Fin a → R)) :
    pelWeilForm P ((0, 0), xNeg) ((0, 0), yNeg) = 0 := by simp [pelWeilForm_apply]
/-- Inclusion `ω = ω⁺ ⊕ ω⁻ →ₗ[R] H` of the Hodge filtration submodule into `H = H⁺ ⊕ H⁻`. -/
def hodgeIncl (R : Type*) [CommRing R] (a b : ℕ) : ((Fin a → R) × (Fin b → R)) →ₗ[R]
    (((Fin a → R) × (Fin b → R)) × ((Fin b → R) × (Fin a → R))) where
  toFun u := ((u.1, 0), (u.2, 0))
  map_add' _ _ := Prod.ext (Prod.ext rfl (add_zero 0).symm) (Prod.ext rfl (add_zero 0).symm)
  map_smul' r _ := Prod.ext (Prod.ext rfl (smul_zero r).symm) (Prod.ext rfl (smul_zero r).symm)
/-- Evaluation law for `hodgeIncl`. -/
@[scoped simp] theorem hodgeIncl_apply {R : Type*} [CommRing R] {a b : ℕ}
    (u : (Fin a → R) × (Fin b → R)) : hodgeIncl R a b u = ((u.1, 0), (u.2, 0)) := rfl
/-- Quotient projection `H →ₗ[R] Q⁺ ⊕ Q⁻` onto the Lie-algebra Hodge quotient. -/
def hodgeQuotProj (R : Type*) [CommRing R] (a b : ℕ) :
    (((Fin a → R) × (Fin b → R)) × ((Fin b → R) × (Fin a → R))) →ₗ[R] ((Fin b → R) × (Fin a → R)) :=
  { toFun := fun x ↦ (x.1.2, x.2.2), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
/-- Evaluation law for `hodgeQuotProj`. -/
@[scoped simp] theorem hodgeQuotProj_apply {R : Type*} [CommRing R] {a b : ℕ}
    (x : ((Fin a → R) × (Fin b → R)) × ((Fin b → R) × (Fin a → R))) :
    hodgeQuotProj R a b x = (x.1.2, x.2.2) := rfl
/-- Injectivity of `hodgeIncl`. -/
theorem hodgeIncl_injective (R : Type*) [CommRing R] (a b : ℕ) :
    Function.Injective (hodgeIncl R a b) := fun _ _ huv ↦
  Prod.ext (congrArg (fun z ↦ z.1.1) huv) (congrArg (fun z ↦ z.2.1) huv)
/-- Surjectivity of `hodgeQuotProj`. -/
theorem hodgeQuotProj_surjective (R : Type*) [CommRing R] (a b : ℕ) :
    Function.Surjective (hodgeQuotProj R a b) := fun q ↦ ⟨((0, q.1), (0, q.2)), rfl⟩
/-- Exactness `range hodgeIncl = ker hodgeQuotProj` of the unitary PEL Hodge filtration. -/
theorem range_hodgeIncl_eq_ker_hodgeQuotProj (R : Type*) [CommRing R] (a b : ℕ) :
    LinearMap.range (hodgeIncl R a b) = LinearMap.ker (hodgeQuotProj R a b) := by
  ext x
  simp only [LinearMap.mem_range, LinearMap.mem_ker, hodgeIncl_apply, hodgeQuotProj_apply,
    Prod.mk_eq_zero]
  exact ⟨fun ⟨_, h⟩ ↦ ⟨congrArg (fun z ↦ z.1.2) h.symm, congrArg (fun z ↦ z.2.2) h.symm⟩,
    fun ⟨hq1, hq2⟩ ↦ ⟨(x.1.1, x.2.1), Prod.ext (Prod.ext rfl hq1.symm) (Prod.ext rfl hq2.symm)⟩⟩
/-- Total isotropy of `ω = ω⁺ ⊕ ω⁻` under `pelWeilForm`. -/
theorem pelWeilForm_hodgeIncl_eq_zero {R : Type*} [CommRing R] {a b : ℕ} (P : PelPairing R a b)
    (u v : (Fin a → R) × (Fin b → R)) :
    pelWeilForm P (hodgeIncl R a b u) (hodgeIncl R a b v) = 0 := by
  simp [pelWeilForm_apply, hodgeIncl_apply]
/-- Maximal Lagrangian isotropy of `ω = ω⁺ ⊕ ω⁻` inside `H` under unimodular `(P⁺, P⁻)`. -/
theorem mem_range_hodgeIncl_iff_pelWeilForm_ortho {R : Type*} [CommRing R] {a b : ℕ}
    (P : PelPairing R a b) (x : ((Fin a → R) × (Fin b → R)) × ((Fin b → R) × (Fin a → R))) :
    x ∈ LinearMap.range (hodgeIncl R a b) ↔
      ∀ u : (Fin a → R) × (Fin b → R), pelWeilForm P (hodgeIncl R a b u) x = 0 := by
  rw [range_hodgeIncl_eq_ker_hodgeQuotProj, LinearMap.mem_ker, hodgeQuotProj_apply, Prod.mk_eq_zero]
  refine ⟨fun ⟨hqPos, hqNeg⟩ u ↦ by simp [hodgeIncl_apply, pelWeilForm_apply, hqPos, hqNeg], ?_⟩
  intro hortho
  have hqNeg_tr : (P.pairPos.val)ᵀ *ᵥ x.2.2 = 0 := by
    ext i
    have hi := hortho (Pi.single i 1, 0)
    rw [hodgeIncl_apply, pelWeilForm_apply] at hi
    dsimp only at hi
    rw [map_zero, LinearMap.zero_apply, zero_add, map_zero, map_zero, sub_zero, sub_zero,
      pelCrossPos_eq_dot_transpose, dot_single_left] at hi
    exact hi
  have hqPos_tr : (P.pairNeg.val)ᵀ *ᵥ x.1.2 = 0 := by
    ext j
    have hj := hortho (0, Pi.single j 1)
    rw [hodgeIncl_apply, pelWeilForm_apply] at hj
    dsimp only at hj
    rw [map_zero, LinearMap.zero_apply, map_zero, LinearMap.zero_apply, add_zero, map_zero,
      sub_zero, zero_sub, pelCrossNeg_eq_transpose_dot, dot_single_right] at hj
    exact neg_eq_zero.mp hj
  exact ⟨eq_zero_of_gl_transpose_mulVec P.pairNeg hqPos_tr,
    eq_zero_of_gl_transpose_mulVec P.pairPos hqNeg_tr⟩
/-- Unimodular PEL duality `Q⁺ ≃ₗ[R] (ω⁻)∨` induced on `Fin b → R` by `P⁻ ∈ GL_b(R)`. -/
def quotPosDualEquiv {R : Type*} [CommRing R] {a b : ℕ} (P : PelPairing R a b) :
    (Fin b → R) ≃ₗ[R] ((Fin b → R) →ₗ[R] R) where
  toLinearMap := pelCrossNeg P
  invFun φ := ((P.pairNeg⁻¹).val)ᵀ *ᵥ fun j ↦ φ (Pi.single j 1)
  left_inv qPos := by
    change ((P.pairNeg⁻¹).val)ᵀ *ᵥ (fun j ↦ pelCrossNeg P qPos (Pi.single j 1)) = qPos
    have hval : (fun j ↦ pelCrossNeg P qPos (Pi.single j 1)) = (P.pairNeg.val)ᵀ *ᵥ qPos :=
      funext fun j ↦ by rw [pelCrossNeg_eq_transpose_dot, dot_single_right]
    rw [hval, mulVec_mulVec, gl_transpose_inv_mul, one_mulVec]
  right_inv φ := LinearMap.ext fun uNeg ↦ by
    change pelCrossNeg P (((P.pairNeg⁻¹).val)ᵀ *ᵥ fun j ↦ φ (Pi.single j 1)) uNeg = φ uNeg
    rw [pelCrossNeg_eq_transpose_dot, mulVec_mulVec, gl_transpose_mul_inv, one_mulVec]
    calc
      dotProduct (fun j ↦ φ (Pi.single j 1)) uNeg = ∑ j : Fin b, φ (uNeg j • Pi.single j 1) :=
          Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]
      _ = φ uNeg := by rw [← map_sum, sum_smul_single_eq]
/-- Forward evaluation law for `quotPosDualEquiv`. -/
@[scoped simp] theorem quotPosDualEquiv_apply {R : Type*} [CommRing R] {a b : ℕ}
    (P : PelPairing R a b) (qPos uNeg : Fin b → R) :
    quotPosDualEquiv P qPos uNeg = pelCrossNeg P qPos uNeg := rfl
/-- Explicit inverse formula for `quotPosDualEquiv`. -/
theorem quotPosDualEquiv_symm_apply {R : Type*} [CommRing R] {a b : ℕ} (P : PelPairing R a b)
    (φ : (Fin b → R) →ₗ[R] R) :
    (quotPosDualEquiv P).symm φ = ((P.pairNeg⁻¹).val)ᵀ *ᵥ fun j ↦ φ (Pi.single j 1) := rfl
/-- Unimodular PEL duality `Q⁻ ≃ₗ[R] (ω⁺)∨` induced on `Fin a → R` by `P⁺ ∈ GL_a(R)`. -/
def quotNegDualEquiv {R : Type*} [CommRing R] {a b : ℕ} (P : PelPairing R a b) :
    (Fin a → R) ≃ₗ[R] ((Fin a → R) →ₗ[R] R) where
  toLinearMap := (pelCrossPos P).flip
  invFun ψ := ((P.pairPos⁻¹).val)ᵀ *ᵥ fun i ↦ ψ (Pi.single i 1)
  left_inv qNeg := by
    change ((P.pairPos⁻¹).val)ᵀ *ᵥ (fun i ↦ pelCrossPos P (Pi.single i 1) qNeg) = qNeg
    have hval : (fun i ↦ pelCrossPos P (Pi.single i 1) qNeg) = (P.pairPos.val)ᵀ *ᵥ qNeg :=
      funext fun i ↦ by rw [pelCrossPos_eq_dot_transpose, dot_single_left]
    rw [hval, mulVec_mulVec, gl_transpose_inv_mul, one_mulVec]
  right_inv ψ := LinearMap.ext fun uPos ↦ by
    change pelCrossPos P uPos (((P.pairPos⁻¹).val)ᵀ *ᵥ fun i ↦ ψ (Pi.single i 1)) = ψ uPos
    rw [pelCrossPos_eq_dot_transpose, mulVec_mulVec, gl_transpose_mul_inv, one_mulVec]
    calc
      dotProduct uPos (fun i ↦ ψ (Pi.single i 1)) = ∑ i : Fin a, ψ (uPos i • Pi.single i 1) :=
          Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul]
      _ = ψ uPos := by rw [← map_sum, sum_smul_single_eq]
/-- Forward evaluation law for `quotNegDualEquiv`. -/
@[scoped simp] theorem quotNegDualEquiv_apply {R : Type*} [CommRing R] {a b : ℕ}
    (P : PelPairing R a b) (qNeg uPos : Fin a → R) :
    quotNegDualEquiv P qNeg uPos = pelCrossPos P uPos qNeg := rfl
/-- Explicit inverse formula for `quotNegDualEquiv`. -/
theorem quotNegDualEquiv_symm_apply {R : Type*} [CommRing R] {a b : ℕ} (P : PelPairing R a b)
    (ψ : (Fin a → R) →ₗ[R] R) :
    (quotNegDualEquiv P).symm ψ = ((P.pairPos⁻¹).val)ᵀ *ᵥ fun i ↦ ψ (Pi.single i 1) := rfl
/-- The Hodge filtration module `ω = ω⁺ ⊕ ω⁻` has `R`-rank `a + b`. -/
theorem finrank_hodgeSubmod (R : Type*) [CommRing R] [StrongRankCondition R] (a b : ℕ) :
    Module.finrank R ((Fin a → R) × (Fin b → R)) = a + b := by
  rw [Module.finrank_prod, Module.finrank_pi, Module.finrank_pi, Fintype.card_fin, Fintype.card_fin]
/-- The embedded Hodge submodule `range hodgeIncl ⊆ H` has `R`-rank `a + b`. -/
theorem finrank_hodgeRange (R : Type*) [CommRing R] [StrongRankCondition R] (a b : ℕ) :
    Module.finrank R (LinearMap.range (hodgeIncl R a b)) = a + b := by
  rw [← (LinearEquiv.ofInjective (hodgeIncl R a b) (hodgeIncl_injective R a b)).finrank_eq,
    finrank_hodgeSubmod]
/-- The full CM-split relative de Rham module `H = H⁺ ⊕ H⁻` has `R`-rank `2 * (a + b)`. -/
theorem finrank_deRhamTotal (R : Type*) [CommRing R] [StrongRankCondition R] (a b : ℕ) :
    Module.finrank R (((Fin a → R) × (Fin b → R)) × ((Fin b → R) × (Fin a → R))) =
      2 * (a + b) := by
  rw [(deRhamFlatEquiv R a b).finrank_eq, Module.finrank_pi, Fintype.card_sum, Fintype.card_sum,
    Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
  omega

/-! ### 2. Gauss-Manin Higgs Projection and PEL Skew-Adjointness Transpose Theorem -/

/-- Pair of first-order Gauss-Manin Higgs matrices `(A⁺, A⁻) ∈ M_{b × a}(R) × M_{a × b}(R)`. -/
structure PelHiggsPair (R : Type*) [CommRing R] (a b : ℕ) where
  /-- Matrix `A⁺ ∈ M_{b × a}(R)` of `∇⁺ : ω⁺ → Q⁺`. -/
  higgsPos : Matrix (Fin b) (Fin a) R
  /-- Matrix `A⁻ ∈ M_{a × b}(R)` of `∇⁻ : ω⁻ → Q⁻`. -/
  higgsNeg : Matrix (Fin a) (Fin b) R
/-- Extensionality for `PelHiggsPair`. -/
@[scoped ext] theorem pelHiggsPair_ext {R : Type*} [CommRing R] {a b : ℕ}
    {H₁ H₂ : PelHiggsPair R a b} (hPos : H₁.higgsPos = H₂.higgsPos)
    (hNeg : H₁.higgsNeg = H₂.higgsNeg) : H₁ = H₂ := congrArg₂ PelHiggsPair.mk hPos hNeg
/-- Eta reconstruction law for `PelHiggsPair`. -/
theorem pelHiggsPair_fields {R : Type*} [CommRing R] {a b : ℕ} (H : PelHiggsPair R a b) :
    PelHiggsPair.mk H.higgsPos H.higgsNeg = H := rfl
/-- Zero instance on `PelHiggsPair R a b`. -/
instance instZeroPelHiggsPair {R : Type*} [CommRing R] {a b : ℕ} :
    Zero (PelHiggsPair R a b) := ⟨⟨0, 0⟩⟩
/-- Addition instance on `PelHiggsPair R a b`. -/
instance instAddPelHiggsPair {R : Type*} [CommRing R] {a b : ℕ} :
    Add (PelHiggsPair R a b) := ⟨fun H₁ H₂ ↦ ⟨H₁.higgsPos + H₂.higgsPos, H₁.higgsNeg + H₂.higgsNeg⟩⟩
/-- Negation instance on `PelHiggsPair R a b`. -/
instance instNegPelHiggsPair {R : Type*} [CommRing R] {a b : ℕ} :
    Neg (PelHiggsPair R a b) := ⟨fun H ↦ ⟨-H.higgsPos, -H.higgsNeg⟩⟩
/-- Subtraction instance on `PelHiggsPair R a b`. -/
instance instSubPelHiggsPair {R : Type*} [CommRing R] {a b : ℕ} :
    Sub (PelHiggsPair R a b) := ⟨fun H₁ H₂ ↦ ⟨H₁.higgsPos - H₂.higgsPos, H₁.higgsNeg - H₂.higgsNeg⟩⟩
/-- Scalar multiplication instance on `PelHiggsPair R a b`. -/
instance instSMulPelHiggsPair {R : Type*} [CommRing R] {a b : ℕ} {S : Type*} [SMul S R] :
    SMul S (PelHiggsPair R a b) := ⟨fun s H ↦ ⟨s • H.higgsPos, s • H.higgsNeg⟩⟩
/-- Positive matrix component of `0`. -/
@[scoped simp] theorem pelHiggsPair_zero_higgsPos {R : Type*} [CommRing R] {a b : ℕ} :
    (0 : PelHiggsPair R a b).higgsPos = 0 := rfl
/-- Negative matrix component of `0`. -/
@[scoped simp] theorem pelHiggsPair_zero_higgsNeg {R : Type*} [CommRing R] {a b : ℕ} :
    (0 : PelHiggsPair R a b).higgsNeg = 0 := rfl
/-- Positive matrix component of `H₁ + H₂`. -/
@[scoped simp] theorem pelHiggsPair_add_higgsPos {R : Type*} [CommRing R] {a b : ℕ}
    (H₁ H₂ : PelHiggsPair R a b) : (H₁ + H₂).higgsPos = H₁.higgsPos + H₂.higgsPos := rfl
/-- Negative matrix component of `H₁ + H₂`. -/
@[scoped simp] theorem pelHiggsPair_add_higgsNeg {R : Type*} [CommRing R] {a b : ℕ}
    (H₁ H₂ : PelHiggsPair R a b) : (H₁ + H₂).higgsNeg = H₁.higgsNeg + H₂.higgsNeg := rfl
/-- Positive matrix component of `s • H`. -/
@[scoped simp] theorem pelHiggsPair_smul_higgsPos {R : Type*} [CommRing R] {a b : ℕ} {S : Type*}
    [SMul S R] (s : S) (H : PelHiggsPair R a b) : (s • H).higgsPos = s • H.higgsPos := rfl
/-- Negative matrix component of `s • H`. -/
@[scoped simp] theorem pelHiggsPair_smul_higgsNeg {R : Type*} [CommRing R] {a b : ℕ} {S : Type*}
    [SMul S R] (s : S) (H : PelHiggsPair R a b) : (s • H).higgsNeg = s • H.higgsNeg := rfl
/-- Additive commutative group structure on `PelHiggsPair R a b`. -/
instance instAddCommGroupPelHiggsPair {R : Type*} [CommRing R] {a b : ℕ} :
    AddCommGroup (PelHiggsPair R a b) where
  add_assoc H₁ H₂ H₃ := pelHiggsPair_ext (add_assoc H₁.higgsPos H₂.higgsPos H₃.higgsPos)
    (add_assoc H₁.higgsNeg H₂.higgsNeg H₃.higgsNeg)
  zero_add H := pelHiggsPair_ext (zero_add H.higgsPos) (zero_add H.higgsNeg)
  add_zero H := pelHiggsPair_ext (add_zero H.higgsPos) (add_zero H.higgsNeg)
  nsmul n H := n • H
  nsmul_zero H := pelHiggsPair_ext (zero_smul ℕ H.higgsPos) (zero_smul ℕ H.higgsNeg)
  nsmul_succ n H := pelHiggsPair_ext (succ_nsmul H.higgsPos n) (succ_nsmul H.higgsNeg n)
  zsmul z H := z • H
  zsmul_zero' H := pelHiggsPair_ext (zero_smul ℤ H.higgsPos) (zero_smul ℤ H.higgsNeg)
  zsmul_succ' n H := pelHiggsPair_ext (SubNegMonoid.zsmul_succ' n H.higgsPos)
    (SubNegMonoid.zsmul_succ' n H.higgsNeg)
  zsmul_neg' n H := pelHiggsPair_ext (SubNegMonoid.zsmul_neg' n H.higgsPos)
    (SubNegMonoid.zsmul_neg' n H.higgsNeg)
  neg_add_cancel H := pelHiggsPair_ext (neg_add_cancel H.higgsPos) (neg_add_cancel H.higgsNeg)
  add_comm H₁ H₂ := pelHiggsPair_ext (add_comm H₁.higgsPos H₂.higgsPos)
    (add_comm H₁.higgsNeg H₂.higgsNeg)
  sub_eq_add_neg H₁ H₂ := pelHiggsPair_ext (sub_eq_add_neg H₁.higgsPos H₂.higgsPos)
    (sub_eq_add_neg H₁.higgsNeg H₂.higgsNeg)
/-- `R`-module structure on `PelHiggsPair R a b`. -/
instance instModulePelHiggsPair {R : Type*} [CommRing R] {a b : ℕ} :
    Module R (PelHiggsPair R a b) where
  one_smul H := pelHiggsPair_ext (one_smul R H.higgsPos) (one_smul R H.higgsNeg)
  mul_smul r s H := pelHiggsPair_ext (mul_smul r s H.higgsPos) (mul_smul r s H.higgsNeg)
  smul_zero r := pelHiggsPair_ext (smul_zero r) (smul_zero r)
  smul_add r H₁ H₂ := pelHiggsPair_ext (smul_add r H₁.higgsPos H₂.higgsPos)
    (smul_add r H₁.higgsNeg H₂.higgsNeg)
  add_smul r s H := pelHiggsPair_ext (add_smul r s H.higgsPos) (add_smul r s H.higgsNeg)
  zero_smul H := pelHiggsPair_ext (zero_smul R H.higgsPos) (zero_smul R H.higgsNeg)
/-- Linear `+`-eigenspace Higgs operator `∇⁺ : ω⁺ →ₗ[R] Q⁺`. -/
def higgsPosLin {R : Type*} [CommRing R] {a b : ℕ} (H : PelHiggsPair R a b) :
    (Fin a → R) →ₗ[R] (Fin b → R) := Matrix.mulVecLin H.higgsPos
/-- Evaluation law for `higgsPosLin`. -/
@[scoped simp] theorem higgsPosLin_apply {R : Type*} [CommRing R] {a b : ℕ}
    (H : PelHiggsPair R a b) (uPos : Fin a → R) : higgsPosLin H uPos = H.higgsPos *ᵥ uPos := rfl
/-- Linear `-`-eigenspace Higgs operator `∇⁻ : ω⁻ →ₗ[R] Q⁻`. -/
def higgsNegLin {R : Type*} [CommRing R] {a b : ℕ} (H : PelHiggsPair R a b) :
    (Fin b → R) →ₗ[R] (Fin a → R) := Matrix.mulVecLin H.higgsNeg
/-- Evaluation law for `higgsNegLin`. -/
@[scoped simp] theorem higgsNegLin_apply {R : Type*} [CommRing R] {a b : ℕ}
    (H : PelHiggsPair R a b) (uNeg : Fin b → R) : higgsNegLin H uNeg = H.higgsNeg *ᵥ uNeg := rfl
/-- Bilinear PEL polarization integrability defect. -/
def pelPolarDefect {R : Type*} [CommRing R] {a b : ℕ}
    (P : PelPairing R a b) (H : PelHiggsPair R a b) : (Fin a → R) →ₗ[R] (Fin b → R) →ₗ[R] R where
  toFun uPos :=
    { toFun := fun uNeg ↦
        pelCrossNeg P (higgsPosLin H uPos) uNeg + pelCrossPos P uPos (higgsNegLin H uNeg)
      map_add' := fun _ _ ↦ by
        simp only [map_add]
        ring
      map_smul' := fun _ _ ↦ by
        simp only [map_smul, RingHom.id_apply, smul_eq_mul]
        ring }
  map_add' _ _ := LinearMap.ext fun _ ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, map_add, LinearMap.add_apply]
    ring
  map_smul' _ _ := LinearMap.ext fun _ ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, map_smul, LinearMap.smul_apply, RingHom.id_apply,
      smul_eq_mul]
    ring
/-- Evaluation law for `pelPolarDefect`. -/
@[scoped simp] theorem pelPolarDefect_apply {R : Type*} [CommRing R] {a b : ℕ}
    (P : PelPairing R a b) (H : PelHiggsPair R a b) (uPos : Fin a → R) (uNeg : Fin b → R) :
    pelPolarDefect P H uPos uNeg =
      pelCrossNeg P (higgsPosLin H uPos) uNeg + pelCrossPos P uPos (higgsNegLin H uNeg) := rfl
/-- Compatibility of `pelPolarDefect` with the Leibniz rule for `pelWeilForm` along `ω`. -/
theorem pelPolarDefect_eq_weilForm {R : Type*} [CommRing R] {a b : ℕ}
    (P : PelPairing R a b) (H : PelHiggsPair R a b) (uPos : Fin a → R) (uNeg : Fin b → R) :
    pelPolarDefect P H uPos uNeg =
      pelWeilForm P ((0, higgsPosLin H uPos), (0, 0)) (hodgeIncl R a b (0, uNeg)) +
        pelWeilForm P (hodgeIncl R a b (uPos, 0)) ((0, 0), (0, higgsNegLin H uNeg)) := by
  simp [pelPolarDefect_apply, hodgeIncl_apply, pelWeilForm_apply]
/-- Linear map sending `H = (A⁺, A⁻)` to `(A⁺)ᵀ * P⁻ + (P⁺)ᵀ * A⁻`. -/
def pelDefectMatLin {R : Type*} [CommRing R] {a b : ℕ} (P : PelPairing R a b) :
    PelHiggsPair R a b →ₗ[R] Matrix (Fin a) (Fin b) R where
  toFun H := (H.higgsPos)ᵀ * P.pairNeg.val + (P.pairPos.val)ᵀ * H.higgsNeg
  map_add' _ _ := by
    simp only [pelHiggsPair_add_higgsPos, pelHiggsPair_add_higgsNeg, transpose_add, Matrix.add_mul,
      Matrix.mul_add]
    abel
  map_smul' _ _ := by
    simp only [pelHiggsPair_smul_higgsPos, pelHiggsPair_smul_higgsNeg, transpose_smul,
      Matrix.smul_mul, Matrix.mul_smul, RingHom.id_apply, smul_add]
/-- Evaluation law for `pelDefectMatLin`. -/
@[scoped simp] theorem pelDefectMatLin_apply {R : Type*} [CommRing R] {a b : ℕ}
    (P : PelPairing R a b) (H : PelHiggsPair R a b) :
    pelDefectMatLin P H = (H.higgsPos)ᵀ * P.pairNeg.val + (P.pairPos.val)ᵀ * H.higgsNeg := rfl
/-- Matrix representation `pelPolarDefect P H u⁺ u⁻ = u⁺ ⬝ᵥ (pelDefectMatLin P H *ᵥ u⁻)`. -/
theorem pelPolarDefect_eq_dot_defectMat {R : Type*} [CommRing R] {a b : ℕ}
    (P : PelPairing R a b) (H : PelHiggsPair R a b) (uPos : Fin a → R) (uNeg : Fin b → R) :
    pelPolarDefect P H uPos uNeg = dotProduct uPos (pelDefectMatLin P H *ᵥ uNeg) := by
  rw [pelPolarDefect_apply, pelCrossPos_eq_dot_transpose, pelCrossNeg_apply, higgsPosLin_apply,
    higgsNegLin_apply, pelDefectMatLin_apply, add_mulVec, dotProduct_add, ← mulVec_mulVec,
    ← mulVec_mulVec]
  refine congrArg (· + dotProduct uPos ((P.pairPos.val)ᵀ *ᵥ (H.higgsNeg *ᵥ uNeg))) ?_
  simp only [dotProduct, mulVec, transpose_apply]
  calc
    ∑ k : Fin b, (∑ i : Fin a, H.higgsPos k i * uPos i) * (∑ j : Fin b, P.pairNeg.val k j * uNeg j)
      = ∑ i : Fin a, ∑ k : Fin b, uPos i *
          (H.higgsPos k i * ∑ j : Fin b, P.pairNeg.val k j * uNeg j) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
    _ = ∑ i : Fin a, uPos i * ∑ k : Fin b, H.higgsPos k i *
          ∑ j : Fin b, P.pairNeg.val k j * uNeg j :=
        Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
/-- The `R`-submodule of PEL-compatible Gauss-Manin Higgs pairs `(A⁺, A⁻)`. -/
def pelCompatibleSubmod {R : Type*} [CommRing R] {a b : ℕ} (P : PelPairing R a b) :
    Submodule R (PelHiggsPair R a b) := LinearMap.ker (pelDefectMatLin P)
/-- Matrix criterion for membership in `pelCompatibleSubmod P`. -/
theorem mem_pelCompatibleSubmod_iff_defectMat {R : Type*} [CommRing R] {a b : ℕ}
    (P : PelPairing R a b) (H : PelHiggsPair R a b) : H ∈ pelCompatibleSubmod P ↔
      (H.higgsPos)ᵀ * P.pairNeg.val + (P.pairPos.val)ᵀ * H.higgsNeg = 0 := Iff.rfl
/-- Bilinear polarization integrability characterization of `pelCompatibleSubmod P`. -/
theorem mem_pelCompatibleSubmod_iff_forall {R : Type*} [CommRing R] {a b : ℕ}
    (P : PelPairing R a b) (H : PelHiggsPair R a b) :
    H ∈ pelCompatibleSubmod P ↔ ∀ (uPos : Fin a → R) (uNeg : Fin b → R),
      pelCrossNeg P (higgsPosLin H uPos) uNeg + pelCrossPos P uPos (higgsNegLin H uNeg) = 0 := by
  rw [mem_pelCompatibleSubmod_iff_defectMat]
  refine ⟨fun hmat uPos uNeg ↦ ?_, fun hforall ↦ ?_⟩
  · rw [← pelPolarDefect_apply, pelPolarDefect_eq_dot_defectMat, pelDefectMatLin_apply, hmat,
      zero_mulVec, dotProduct_zero]
  · ext i j
    have hij := hforall (Pi.single i 1) (Pi.single j 1)
    rw [← pelPolarDefect_apply, pelPolarDefect_eq_dot_defectMat, dot_single_left] at hij
    simpa [pelDefectMatLin_apply, mulVec, dotProduct, Pi.single_apply] using hij
/-- **PEL Skew-Adjointness / Transpose Theorem**: `H = (A⁺, A⁻)` is PEL-compatible iff
`A⁻ = -(((P⁺)⁻¹)ᵀ * (A⁺)ᵀ * P⁻)`. -/
theorem mem_pelCompatibleSubmod_iff_higgsNeg_eq {R : Type*} [CommRing R] {a b : ℕ}
    (P : PelPairing R a b) (H : PelHiggsPair R a b) : H ∈ pelCompatibleSubmod P ↔
      H.higgsNeg = -(((P.pairPos⁻¹).val)ᵀ * (H.higgsPos)ᵀ * P.pairNeg.val) := by
  rw [mem_pelCompatibleSubmod_iff_defectMat]
  refine ⟨fun hsum ↦ ?_, fun hEq ↦ ?_⟩
  · have hneg := eq_neg_of_add_eq_zero_right hsum
    calc
      H.higgsNeg = (((P.pairPos⁻¹).val)ᵀ * (P.pairPos.val)ᵀ) * H.higgsNeg := by
          rw [gl_transpose_inv_mul, Matrix.one_mul]
      _ = ((P.pairPos⁻¹).val)ᵀ * ((P.pairPos.val)ᵀ * H.higgsNeg) := Matrix.mul_assoc _ _ _
      _ = -(((P.pairPos⁻¹).val)ᵀ * (H.higgsPos)ᵀ * P.pairNeg.val) := by
          rw [hneg, Matrix.mul_neg, Matrix.mul_assoc]
  · rw [hEq, Matrix.mul_neg, ← Matrix.mul_assoc, ← Matrix.mul_assoc, gl_transpose_mul_inv,
      Matrix.one_mul, add_neg_cancel]
/-- Linear equivalence `M_{b × a}(R) ≃ₗ[R] pelCompatibleSubmod P` from `A⁺`. -/
def pelHiggsFromPos {R : Type*} [CommRing R] {a b : ℕ} (P : PelPairing R a b) :
    Matrix (Fin b) (Fin a) R ≃ₗ[R] pelCompatibleSubmod P where
  toFun Apos := ⟨⟨Apos, -(((P.pairPos⁻¹).val)ᵀ * Aposᵀ * P.pairNeg.val)⟩,
    (mem_pelCompatibleSubmod_iff_higgsNeg_eq P _).mpr rfl⟩
  map_add' _ _ := Subtype.ext <| pelHiggsPair_ext rfl <| by
    simp only [Submodule.coe_add, pelHiggsPair_add_higgsNeg, transpose_add, Matrix.mul_add,
      Matrix.add_mul, neg_add]
  map_smul' _ _ := Subtype.ext <| pelHiggsPair_ext rfl <| by
    simp only [RingHom.id_apply, Submodule.coe_smul, pelHiggsPair_smul_higgsNeg, transpose_smul,
      Matrix.mul_smul, Matrix.smul_mul, smul_neg]
  invFun H := H.1.higgsPos
  left_inv _ := rfl
  right_inv H := Subtype.ext
    (pelHiggsPair_ext rfl ((mem_pelCompatibleSubmod_iff_higgsNeg_eq P H.1).mp H.2).symm)
/-- Positive Higgs component of `pelHiggsFromPos P A⁺`. -/
@[scoped simp] theorem pelHiggsFromPos_apply_pos {R : Type*} [CommRing R] {a b : ℕ}
    (P : PelPairing R a b) (Apos : Matrix (Fin b) (Fin a) R) :
    (pelHiggsFromPos P Apos).1.higgsPos = Apos := rfl
/-- Negative Higgs component of `pelHiggsFromPos P A⁺`. -/
theorem pelHiggsFromPos_apply_neg {R : Type*} [CommRing R] {a b : ℕ}
    (P : PelPairing R a b) (Apos : Matrix (Fin b) (Fin a) R) :
    (pelHiggsFromPos P Apos).1.higgsNeg = -(((P.pairPos⁻¹).val)ᵀ * Aposᵀ * P.pairNeg.val) := rfl
/-- Canonical `R`-linear equivalence `pelCompatibleSubmod P ≃ₗ[R] Matrix (Fin a) (Fin b) R`. -/
def pelTangentMatrixEquiv {R : Type*} [CommRing R] {a b : ℕ} (P : PelPairing R a b) :
    pelCompatibleSubmod P ≃ₗ[R] Matrix (Fin a) (Fin b) R :=
  (pelHiggsFromPos P).symm.trans (Matrix.transposeLinearEquiv (Fin b) (Fin a) R R)
/-- Evaluation law `(pelTangentMatrixEquiv P H) = (H.1.higgsPos)ᵀ`. -/
@[scoped simp] theorem pelTangentMatrixEquiv_apply {R : Type*} [CommRing R] {a b : ℕ}
    (P : PelPairing R a b) (H : pelCompatibleSubmod P) :
    pelTangentMatrixEquiv P H = (H.1.higgsPos)ᵀ := rfl
/-- Inverse evaluation law `((pelTangentMatrixEquiv P).symm M).1.higgsPos = Mᵀ`. -/
theorem pelTangentMatrixEquiv_symm_pos {R : Type*} [CommRing R] {a b : ℕ}
    (P : PelPairing R a b) (M : Matrix (Fin a) (Fin b) R) :
    ((pelTangentMatrixEquiv P).symm M).1.higgsPos = Mᵀ := rfl
/-- The module `pelCompatibleSubmod P` has `R`-rank `a * b`. -/
theorem finrank_pelCompatibleSubmod {R : Type*} [CommRing R] [StrongRankCondition R]
    {a b : ℕ} (P : PelPairing R a b) : Module.finrank R (pelCompatibleSubmod P) = a * b := by
  rw [(pelTangentMatrixEquiv P).finrank_eq, finrank_matrix_fin]

/-! ### 3. Integral Unitary Kodaira-Spencer Isomorphism -/

/-- **Integral Unitary Kodaira-Spencer Equivalence**: canonical `R`-linear isomorphism
`((Fin a → R) ⊗[R] (Fin b → R)) ≃ₗ[R] Matrix (Fin a) (Fin b) R`. -/
def unitaryKsEquiv (R : Type*) [CommRing R] (a b : ℕ) :
    ((Fin a → R) ⊗[R] (Fin b → R)) ≃ₗ[R] Matrix (Fin a) (Fin b) R :=
  LinearEquiv.ofLinearMap
    (TensorProduct.lift
      ({ toFun := fun uPos ↦
           { toFun := fun uNeg ↦ Matrix.of fun i j ↦ uPos i * uNeg j
             map_add' := fun v₁ v₂ ↦ Matrix.ext fun i j ↦ mul_add (uPos i) (v₁ j) (v₂ j)
             map_smul' := fun _ _ ↦ Matrix.ext fun _ _ ↦ by
               simp only [of_apply, Pi.smul_apply, Matrix.smul_apply, RingHom.id_apply, smul_eq_mul]
               ring }
         map_add' := fun u₁ u₂ ↦ LinearMap.ext fun v ↦
           Matrix.ext fun i j ↦ add_mul (u₁ i) (u₂ i) (v j)
         map_smul' := fun r u ↦ LinearMap.ext fun v ↦
           Matrix.ext fun i j ↦ mul_assoc r (u i) (v j) } :
        (Fin a → R) →ₗ[R] (Fin b → R) →ₗ[R] Matrix (Fin a) (Fin b) R))
    ({ toFun := fun M ↦
         ∑ i : Fin a, ∑ j : Fin b, M i j • (Pi.single i (1 : R) ⊗ₜ[R] Pi.single j (1 : R))
       map_add' := fun _ _ ↦ by simp only [Matrix.add_apply, add_smul, Finset.sum_add_distrib]
       map_smul' := fun _ _ ↦ by
         simp only [Matrix.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum,
           RingHom.id_apply] } :
      Matrix (Fin a) (Fin b) R →ₗ[R] ((Fin a → R) ⊗[R] (Fin b → R)))
    (LinearMap.ext fun M ↦ Matrix.ext fun i₀ j₀ ↦ by
      simp only [LinearMap.comp_apply, LinearMap.id_apply, LinearMap.coe_mk, AddHom.coe_mk,
        map_sum, map_smul, lift.tmul, Matrix.sum_apply, Matrix.smul_apply, of_apply,
        smul_eq_mul, Pi.single_apply]
      rw [Finset.sum_eq_single i₀]
      · rw [Finset.sum_eq_single j₀]
        · simp
        · exact fun j _ hj ↦ by simp [hj.symm]
        · exact fun hj₀ ↦ False.elim (hj₀ (Finset.mem_univ j₀))
      · exact fun i _ hi ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hi.symm]
      · exact fun hi₀ ↦ False.elim (hi₀ (Finset.mem_univ i₀)))
    (TensorProduct.ext' fun uPos uNeg ↦ by
      simp only [LinearMap.comp_apply, LinearMap.id_apply, lift.tmul, LinearMap.coe_mk,
        AddHom.coe_mk, of_apply]
      have hterm : ∀ (i : Fin a) (j : Fin b),
          (uPos i * uNeg j) • (Pi.single i (1 : R) ⊗ₜ[R] Pi.single j (1 : R)) =
            (uPos i • Pi.single i (1 : R)) ⊗ₜ[R] (uNeg j • Pi.single j (1 : R)) := fun i j ↦ by
        rw [mul_smul, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul]
      simp_rw [hterm, ← TensorProduct.tmul_sum, ← TensorProduct.sum_tmul, sum_smul_single_eq])
/-- Evaluation of `unitaryKsEquiv` on pure tensors `u⁺ ⊗ₜ u⁻`. -/
@[scoped simp] theorem unitaryKsEquiv_tmul {R : Type*} [CommRing R] {a b : ℕ}
    (uPos : Fin a → R) (uNeg : Fin b → R) :
    unitaryKsEquiv R a b (uPos ⊗ₜ[R] uNeg) = Matrix.of fun i j ↦ uPos i * uNeg j := rfl
/-- Matrix entry evaluation `unitaryKsEquiv R a b (u⁺ ⊗ₜ u⁻) i j = u⁺ i * u⁻ j`. -/
theorem unitaryKsEquiv_tmul_apply {R : Type*} [CommRing R] {a b : ℕ}
    (uPos : Fin a → R) (uNeg : Fin b → R) (i : Fin a) (j : Fin b) :
    unitaryKsEquiv R a b (uPos ⊗ₜ[R] uNeg) i j = uPos i * uNeg j := rfl
/-- Explicit basis expansion of `(unitaryKsEquiv R a b).symm M`. -/
theorem unitaryKsEquiv_symm_apply {R : Type*} [CommRing R] {a b : ℕ}
    (M : Matrix (Fin a) (Fin b) R) : (unitaryKsEquiv R a b).symm M =
      ∑ i : Fin a, ∑ j : Fin b, M i j • (Pi.single i (1 : R) ⊗ₜ[R] Pi.single j (1 : R)) := rfl
/-- `unitaryKsEquiv` sends standard tensor basis vectors `e_i ⊗ₜ f_j` to `Matrix.single i j 1`. -/
@[scoped simp] theorem unitaryKsEquiv_single_tmul_single {R : Type*} [CommRing R] {a b : ℕ}
    (i : Fin a) (j : Fin b) :
    unitaryKsEquiv R a b (Pi.single i (1 : R) ⊗ₜ[R] Pi.single j (1 : R)) =
      Matrix.single i j (1 : R) := Matrix.ext fun i' j' ↦ by
  rw [unitaryKsEquiv_tmul_apply, Matrix.single_apply]
  by_cases hi : i = i'
  · subst hi
    by_cases hj : j = j'
    · subst hj
      simp
    · simp [hj, Ne.symm hj]
  · simp [hi, Ne.symm hi]
/-- `(unitaryKsEquiv R a b).symm` sends `Matrix.single i j r` to `r • (e_i ⊗ₜ f_j)`. -/
@[scoped simp] theorem unitaryKsEquiv_symm_single {R : Type*} [CommRing R] {a b : ℕ}
    (i : Fin a) (j : Fin b) (r : R) : (unitaryKsEquiv R a b).symm (Matrix.single i j r) =
      r • (Pi.single i (1 : R) ⊗ₜ[R] Pi.single j (1 : R)) := by
  apply (unitaryKsEquiv R a b).injective
  rw [LinearEquiv.apply_symm_apply, map_smul, unitaryKsEquiv_single_tmul_single]
  ext i' j'
  simp [Matrix.single_apply]
/-- Unimodular PEL pairing twist `M ↦ P⁺ * M * (P⁻)ᵀ` on `Matrix (Fin a) (Fin b) R`. -/
def pelTwistEquiv {R : Type*} [CommRing R] {a b : ℕ} (P : PelPairing R a b) :
    Matrix (Fin a) (Fin b) R ≃ₗ[R] Matrix (Fin a) (Fin b) R where
  toFun M := P.pairPos.val * M * (P.pairNeg.val)ᵀ
  map_add' M₁ M₂ := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' _ _ := by simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]
  invFun N := (P.pairPos⁻¹).val * N * ((P.pairNeg⁻¹).val)ᵀ
  left_inv M := by
    change (P.pairPos⁻¹).val * (P.pairPos.val * M * (P.pairNeg.val)ᵀ) * ((P.pairNeg⁻¹).val)ᵀ = M
    calc
      (P.pairPos⁻¹).val * (P.pairPos.val * M * (P.pairNeg.val)ᵀ) * ((P.pairNeg⁻¹).val)ᵀ
        = ((P.pairPos⁻¹).val * P.pairPos.val) * M *
            ((P.pairNeg.val)ᵀ * ((P.pairNeg⁻¹).val)ᵀ) := by simp only [Matrix.mul_assoc]
      _ = M := by rw [gl_inv_mul_val, gl_transpose_mul_inv, Matrix.one_mul, Matrix.mul_one]
  right_inv N := by
    change P.pairPos.val * ((P.pairPos⁻¹).val * N * ((P.pairNeg⁻¹).val)ᵀ) * (P.pairNeg.val)ᵀ = N
    calc
      P.pairPos.val * ((P.pairPos⁻¹).val * N * ((P.pairNeg⁻¹).val)ᵀ) * (P.pairNeg.val)ᵀ
        = (P.pairPos.val * (P.pairPos⁻¹).val) * N *
            (((P.pairNeg⁻¹).val)ᵀ * (P.pairNeg.val)ᵀ) := by simp only [Matrix.mul_assoc]
      _ = N := by rw [gl_mul_inv_val, gl_transpose_inv_mul, Matrix.one_mul, Matrix.mul_one]
/-- Forward evaluation law for `pelTwistEquiv`. -/
@[scoped simp] theorem pelTwistEquiv_apply {R : Type*} [CommRing R] {a b : ℕ}
    (P : PelPairing R a b) (M : Matrix (Fin a) (Fin b) R) :
    pelTwistEquiv P M = P.pairPos.val * M * (P.pairNeg.val)ᵀ := rfl
/-- Inverse evaluation law for `pelTwistEquiv`. -/
theorem pelTwistEquiv_symm_apply {R : Type*} [CommRing R] {a b : ℕ}
    (P : PelPairing R a b) (N : Matrix (Fin a) (Fin b) R) :
    (pelTwistEquiv P).symm N = (P.pairPos⁻¹).val * N * ((P.pairNeg⁻¹).val)ᵀ := rfl
/-- Pairing-twisted unitary Kodaira-Spencer isomorphism. -/
def pelTwistedKsEquiv {R : Type*} [CommRing R] {a b : ℕ} (P : PelPairing R a b) :
    ((Fin a → R) ⊗[R] (Fin b → R)) ≃ₗ[R] Matrix (Fin a) (Fin b) R :=
  (unitaryKsEquiv R a b).trans (pelTwistEquiv P)
/-- Action of `pelTwistedKsEquiv` on pure tensors `u⁺ ⊗ₜ u⁻`. -/
theorem pelTwistedKsEquiv_tmul {R : Type*} [CommRing R] {a b : ℕ}
    (P : PelPairing R a b) (uPos : Fin a → R) (uNeg : Fin b → R) :
    pelTwistedKsEquiv P (uPos ⊗ₜ[R] uNeg) =
      P.pairPos.val * (Matrix.of fun i j ↦ uPos i * uNeg j) * (P.pairNeg.val)ᵀ := by
  rw [pelTwistedKsEquiv, LinearEquiv.trans_apply, unitaryKsEquiv_tmul, pelTwistEquiv_apply]
private theorem sum_smul_matrix_single {R : Type*} [CommRing R] {a b : ℕ}
    (M : Matrix (Fin a) (Fin b) R) :
    (∑ i : Fin a, ∑ j : Fin b, M i j • Matrix.single i j (1 : R)) = M := by
  simpa only [unitaryKsEquiv_symm_apply, map_sum, map_smul, unitaryKsEquiv_single_tmul_single]
    using (unitaryKsEquiv R a b).apply_symm_apply M
/-- Logarithmic Serre-Tate coordinate derivation `θ_{i', j'} ∈ Matrix (Fin a) (Fin b) R`. -/
def serreTateLogDeriv (R : Type*) [CommRing R] (a b : ℕ) (i' : Fin a) (j' : Fin b) :
    Matrix (Fin a) (Fin b) R := Matrix.single i' j' 1
/-- Definitional unfolding theorem for `serreTateLogDeriv`. -/
theorem serreTateLogDeriv_def (R : Type*) [CommRing R] (a b : ℕ) (i' : Fin a) (j' : Fin b) :
    serreTateLogDeriv R a b i' j' = Matrix.single i' j' 1 := rfl
/-- Bilinear Serre-Tate logarithmic duality pairing `⟨ω, θ⟩_ST = ∑_{i, j} ω_{i, j} θ_{i, j}`. -/
def serreTatePair (R : Type*) [CommRing R] (a b : ℕ) :
    Matrix (Fin a) (Fin b) R →ₗ[R] Matrix (Fin a) (Fin b) R →ₗ[R] R where
  toFun ω :=
    { toFun := fun θ ↦ ∑ i : Fin a, ∑ j : Fin b, ω i j * θ i j
      map_add' := fun _ _ ↦ by simp only [Matrix.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by
        simp only [Matrix.smul_apply, RingHom.id_apply, smul_eq_mul]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring }
  map_add' _ _ := LinearMap.ext fun _ ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Matrix.add_apply, add_mul,
      Finset.sum_add_distrib]
  map_smul' _ _ := LinearMap.ext fun _ ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Matrix.smul_apply,
      RingHom.id_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
/-- Evaluation law for `serreTatePair`. -/
@[scoped simp] theorem serreTatePair_apply {R : Type*} [CommRing R] {a b : ℕ}
    (ω θ : Matrix (Fin a) (Fin b) R) :
    serreTatePair R a b ω θ = ∑ i : Fin a, ∑ j : Fin b, ω i j * θ i j := rfl
/-- Coordinate extraction of any differential `ω` via `serreTateLogDeriv`. -/
theorem serreTateCoord_eq_pair_logDeriv {R : Type*} [CommRing R] {a b : ℕ}
    (ω : Matrix (Fin a) (Fin b) R) (i : Fin a) (j : Fin b) :
    ω i j = serreTatePair R a b ω (serreTateLogDeriv R a b i j) := by
  rw [serreTateLogDeriv_def, serreTatePair_apply, Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · exact fun k _ hk ↦ by simp [hk.symm]
    · exact fun hj ↦ False.elim (hj (Finset.mem_univ j))
  · exact fun r _ hr ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hr.symm]
  · exact fun hi ↦ False.elim (hi (Finset.mem_univ i))
/-- Perfect `R`-linear duality induced by `serreTatePair`. -/
def serreTateDualEquiv (R : Type*) [CommRing R] (a b : ℕ) :
    Matrix (Fin a) (Fin b) R ≃ₗ[R] (Matrix (Fin a) (Fin b) R →ₗ[R] R) where
  toLinearMap := serreTatePair R a b
  invFun φ := Matrix.of fun i j ↦ φ (serreTateLogDeriv R a b i j)
  left_inv ω := Matrix.ext fun i j ↦ (serreTateCoord_eq_pair_logDeriv ω i j).symm
  right_inv φ := LinearMap.ext fun θ ↦ by
    change (∑ i : Fin a, ∑ j : Fin b, φ (serreTateLogDeriv R a b i j) * θ i j) = φ θ
    calc
      ∑ i : Fin a, ∑ j : Fin b, φ (serreTateLogDeriv R a b i j) * θ i j
        = φ (∑ i : Fin a, ∑ j : Fin b, θ i j • Matrix.single i j (1 : R)) := by
          rw [map_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [map_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [map_smul, serreTateLogDeriv_def, smul_eq_mul, mul_comm]
      _ = φ θ := by rw [sum_smul_matrix_single]
/-- Evaluation law for `serreTateDualEquiv`. -/
@[scoped simp] theorem serreTateDualEquiv_apply {R : Type*} [CommRing R] {a b : ℕ}
    (ω θ : Matrix (Fin a) (Fin b) R) : serreTateDualEquiv R a b ω θ = serreTatePair R a b ω θ := rfl
/-- **Lan's Integral Unitary PEL Kodaira-Spencer Cotangent Isomorphism** (Lan 2013,
Theorem 2.3.5.2): `((Fin a → R) ⊗[R] (Fin b → R)) ≃ₗ[R] (pelCompatibleSubmod P →ₗ[R] R)`. -/
def pelCotangentKsEquiv {R : Type*} [CommRing R] {a b : ℕ} (P : PelPairing R a b) :
    ((Fin a → R) ⊗[R] (Fin b → R)) ≃ₗ[R] (pelCompatibleSubmod P →ₗ[R] R) :=
  ((unitaryKsEquiv R a b).trans (pelTwistEquiv ⟨1, P.pairNeg⟩)).trans
    ((serreTateDualEquiv R a b).trans (LinearEquiv.congrLeft R R (pelTangentMatrixEquiv P).symm))
/-- On pure tensors `u⁺ ⊗ₜ u⁻`, `pelCotangentKsEquiv P` evaluates against `H = (∇⁺, ∇⁻)`
via `⟨∇⁺ u⁺, u⁻⟩_{P⁻}`. -/
theorem pelCotangentKsEquiv_tmul_apply {R : Type*} [CommRing R] {a b : ℕ}
    (P : PelPairing R a b) (uPos : Fin a → R) (uNeg : Fin b → R) (H : pelCompatibleSubmod P) :
    pelCotangentKsEquiv P (uPos ⊗ₜ[R] uNeg) H = pelCrossNeg P (higgsPosLin H.1 uPos) uNeg := by
  change serreTateDualEquiv R a b
      (pelTwistEquiv ⟨1, P.pairNeg⟩ (unitaryKsEquiv R a b (uPos ⊗ₜ[R] uNeg)))
      (pelTangentMatrixEquiv P H) = pelCrossNeg P (higgsPosLin H.1 uPos) uNeg
  rw [pelTangentMatrixEquiv_apply, unitaryKsEquiv_tmul, pelTwistEquiv_apply, Units.val_one,
    Matrix.one_mul, serreTateDualEquiv_apply, serreTatePair_apply, pelCrossNeg_apply,
    higgsPosLin_apply]
  simp only [dotProduct, mulVec, Matrix.mul_apply, transpose_apply, of_apply]
  calc
    ∑ i : Fin a, ∑ j : Fin b, (∑ k : Fin b, uPos i * uNeg k * P.pairNeg.val j k) * H.1.higgsPos j i
      = ∑ j : Fin b, ∑ i : Fin a, (∑ k : Fin b, uPos i * uNeg k * P.pairNeg.val j k) *
          H.1.higgsPos j i := Finset.sum_comm
    _ = ∑ j : Fin b, (∑ i : Fin a, H.1.higgsPos j i * uPos i) *
          (∑ k : Fin b, P.pairNeg.val j k * uNeg k) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
/-- Skew-adjointness rewrite `pelCotangentKsEquiv P (u⁺ ⊗ₜ u⁻) H = -⟨u⁺, ∇⁻ u⁻⟩_{P⁺}`. -/
theorem pelCotangentKsEquiv_tmul_eq_neg_crossPos {R : Type*} [CommRing R] {a b : ℕ}
    (P : PelPairing R a b) (uPos : Fin a → R) (uNeg : Fin b → R) (H : pelCompatibleSubmod P) :
    pelCotangentKsEquiv P (uPos ⊗ₜ[R] uNeg) H = -pelCrossPos P uPos (higgsNegLin H.1 uNeg) :=
  (pelCotangentKsEquiv_tmul_apply P uPos uNeg H).trans
    (eq_neg_of_add_eq_zero_left ((mem_pelCompatibleSubmod_iff_forall P H.1).mp H.2 uPos uNeg))
/-- The unitary PEL cotangent module `Ω¹_PEL(P)` is free over `R`. -/
theorem free_pelCotangentMod {R : Type*} [CommRing R] {a b : ℕ} (P : PelPairing R a b) :
    Module.Free R (pelCompatibleSubmod P →ₗ[R] R) :=
  Module.Free.of_equiv ((unitaryKsEquiv R a b).symm.trans (pelCotangentKsEquiv P))
/-- The Hodge tensor product `(Fin a → R) ⊗[R] (Fin b → R)` has `R`-rank `a * b`. -/
theorem finrank_hodgeTensor (R : Type*) [CommRing R] [StrongRankCondition R] (a b : ℕ) :
    Module.finrank R ((Fin a → R) ⊗[R] (Fin b → R)) = a * b := by
  rw [(unitaryKsEquiv R a b).finrank_eq, finrank_matrix_fin]
/-- The unitary PEL cotangent module `Ω¹_PEL(P)` has `R`-rank `a * b`. -/
theorem finrank_pelCotangentMod {R : Type*} [CommRing R] [StrongRankCondition R]
    {a b : ℕ} (P : PelPairing R a b) :
    Module.finrank R (pelCompatibleSubmod P →ₗ[R] R) = a * b := by
  rw [← (pelCotangentKsEquiv P).finrank_eq, finrank_hodgeTensor]

/-! ### 4. `GL_a(R) × GL_b(R)` Equivariance and Canonical Determinant Weight Scaling -/

/-- Pair of invertible Hodge frame-change matrices `(g⁺, g⁻) ∈ GL_a(R) × GL_b(R)`. -/
structure HodgeFrameChange (R : Type*) [CommRing R] (a b : ℕ) where
  /-- Frame-change matrix `g⁺ ∈ GL_a(R)` on `ω⁺`. -/
  framePos : Matrix.GeneralLinearGroup (Fin a) R
  /-- Frame-change matrix `g⁻ ∈ GL_b(R)` on `ω⁻`. -/
  frameNeg : Matrix.GeneralLinearGroup (Fin b) R
/-- Extensionality for `HodgeFrameChange`. -/
@[scoped ext] theorem hodgeFrameChange_ext {R : Type*} [CommRing R] {a b : ℕ}
    {g₁ g₂ : HodgeFrameChange R a b} (hPos : g₁.framePos = g₂.framePos)
    (hNeg : g₁.frameNeg = g₂.frameNeg) : g₁ = g₂ := congrArg₂ HodgeFrameChange.mk hPos hNeg
/-- Eta reconstruction law for `HodgeFrameChange`. -/
theorem hodgeFrameChange_fields {R : Type*} [CommRing R] {a b : ℕ} (g : HodgeFrameChange R a b) :
    HodgeFrameChange.mk g.framePos g.frameNeg = g := rfl
/-- Congruence `R`-linear automorphism `M ↦ (g⁺)ᵀ * M * g⁻` on `Matrix (Fin a) (Fin b) R`. -/
def congruenceEquiv {R : Type*} [CommRing R] {a b : ℕ} (g : HodgeFrameChange R a b) :
    Matrix (Fin a) (Fin b) R ≃ₗ[R] Matrix (Fin a) (Fin b) R where
  toFun M := (g.framePos.val)ᵀ * M * g.frameNeg.val
  map_add' M₁ M₂ := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' _ _ := by simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]
  invFun N := ((g.framePos⁻¹).val)ᵀ * N * (g.frameNeg⁻¹).val
  left_inv M := by
    change ((g.framePos⁻¹).val)ᵀ * ((g.framePos.val)ᵀ * M * g.frameNeg.val) * (g.frameNeg⁻¹).val = M
    calc
      ((g.framePos⁻¹).val)ᵀ * ((g.framePos.val)ᵀ * M * g.frameNeg.val) * (g.frameNeg⁻¹).val
        = (((g.framePos⁻¹).val)ᵀ * (g.framePos.val)ᵀ) * M *
            (g.frameNeg.val * (g.frameNeg⁻¹).val) := by simp only [Matrix.mul_assoc]
      _ = M := by rw [gl_transpose_inv_mul, gl_mul_inv_val, Matrix.one_mul, Matrix.mul_one]
  right_inv N := by
    change (g.framePos.val)ᵀ * (((g.framePos⁻¹).val)ᵀ * N * (g.frameNeg⁻¹).val) * g.frameNeg.val = N
    calc
      (g.framePos.val)ᵀ * (((g.framePos⁻¹).val)ᵀ * N * (g.frameNeg⁻¹).val) * g.frameNeg.val
        = ((g.framePos.val)ᵀ * ((g.framePos⁻¹).val)ᵀ) * N *
            ((g.frameNeg⁻¹).val * g.frameNeg.val) := by simp only [Matrix.mul_assoc]
      _ = N := by rw [gl_transpose_mul_inv, gl_inv_mul_val, Matrix.one_mul, Matrix.mul_one]
/-- Forward evaluation law for `congruenceEquiv`. -/
@[scoped simp] theorem congruenceEquiv_apply {R : Type*} [CommRing R] {a b : ℕ}
    (g : HodgeFrameChange R a b) (M : Matrix (Fin a) (Fin b) R) :
    congruenceEquiv g M = (g.framePos.val)ᵀ * M * g.frameNeg.val := rfl
/-- Inverse evaluation law for `congruenceEquiv`. -/
theorem congruenceEquiv_symm_apply {R : Type*} [CommRing R] {a b : ℕ}
    (g : HodgeFrameChange R a b) (N : Matrix (Fin a) (Fin b) R) :
    (congruenceEquiv g).symm N = ((g.framePos⁻¹).val)ᵀ * N * (g.frameNeg⁻¹).val := rfl
/-- **`GL_a(R) × GL_b(R)` Equivariance of the Unitary Kodaira-Spencer Isomorphism**. -/
theorem unitaryKsEquiv_frameChange {R : Type*} [CommRing R] {a b : ℕ}
    (g : HodgeFrameChange R a b) (t : (Fin a → R) ⊗[R] (Fin b → R)) :
    unitaryKsEquiv R a b (TensorProduct.map (Matrix.mulVecLin (g.framePos.val)ᵀ)
      (Matrix.mulVecLin (g.frameNeg.val)ᵀ) t) = congruenceEquiv g (unitaryKsEquiv R a b t) := by
  have hlin : (unitaryKsEquiv R a b).toLinearMap.comp
      (TensorProduct.map (Matrix.mulVecLin (g.framePos.val)ᵀ)
        (Matrix.mulVecLin (g.frameNeg.val)ᵀ)) =
        (congruenceEquiv g).toLinearMap.comp (unitaryKsEquiv R a b).toLinearMap :=
    TensorProduct.ext' fun uPos uNeg ↦ Matrix.ext fun i j ↦ by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.map_tmul, mulVecLin_apply,
        unitaryKsEquiv_tmul, congruenceEquiv_apply, of_apply, Matrix.mul_apply, mulVec, dotProduct,
        transpose_apply]
      calc
        (∑ k : Fin a, g.framePos.val k i * uPos k) * ∑ l : Fin b, g.frameNeg.val l j * uNeg l
          = ∑ l : Fin b, (∑ k : Fin a, g.framePos.val k i * uPos k) *
              (g.frameNeg.val l j * uNeg l) := Finset.mul_sum _ _ _
        _ = ∑ l : Fin b, (∑ k : Fin a, g.framePos.val k i * (uPos k * uNeg l)) *
              g.frameNeg.val l j := by
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            rw [Finset.sum_mul, Finset.sum_mul]
            exact Finset.sum_congr rfl fun k _ ↦ by ring
  exact LinearMap.congr_fun hlin t
/-- Vectorization `Matrix (Fin a) (Fin b) R ≃ₗ[R] (Fin a × Fin b → R)`. -/
def matrixUncurryEquiv (R : Type*) [CommRing R] (a b : ℕ) :
    Matrix (Fin a) (Fin b) R ≃ₗ[R] (Fin a × Fin b → R) :=
  { toFun := fun M p ↦ M p.1 p.2, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
    invFun := fun f ↦ Matrix.of fun i j ↦ f (i, j)
    left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ funext fun ⟨_, _⟩ ↦ rfl }
/-- Evaluation law for `matrixUncurryEquiv`. -/
@[scoped simp] theorem matrixUncurryEquiv_apply {R : Type*} [CommRing R] {a b : ℕ}
    (M : Matrix (Fin a) (Fin b) R) (p : Fin a × Fin b) :
    matrixUncurryEquiv R a b M p = M p.1 p.2 := rfl
/-- Inverse evaluation law for `matrixUncurryEquiv`. -/
@[scoped simp] theorem matrixUncurryEquiv_symm_apply {R : Type*} [CommRing R] {a b : ℕ}
    (f : Fin a × Fin b → R) (i : Fin a) (j : Fin b) :
    (matrixUncurryEquiv R a b).symm f i j = f (i, j) := rfl
/-- Block-Kronecker matrix `(g⁺)ᵀ ⊗_Kron (g⁻)ᵀ` representing `congruenceEquiv g`. -/
def frameKroneckerMat {R : Type*} [CommRing R] {a b : ℕ} (g : HodgeFrameChange R a b) :
    Matrix (Fin a × Fin b) (Fin a × Fin b) R :=
  Matrix.kroneckerMap (· * ·) (g.framePos.val)ᵀ (g.frameNeg.val)ᵀ
/-- Explicit definition of `frameKroneckerMat`. -/
theorem frameKroneckerMat_def {R : Type*} [CommRing R] {a b : ℕ} (g : HodgeFrameChange R a b) :
    frameKroneckerMat g = Matrix.kroneckerMap (· * ·) (g.framePos.val)ᵀ (g.frameNeg.val)ᵀ := rfl
/-- Action of `frameKroneckerMat g` intertwines `congruenceEquiv g` via `matrixUncurryEquiv`. -/
theorem mulVec_frameKroneckerMat {R : Type*} [CommRing R] {a b : ℕ}
    (g : HodgeFrameChange R a b) (M : Matrix (Fin a) (Fin b) R) :
    frameKroneckerMat g *ᵥ matrixUncurryEquiv R a b M =
      matrixUncurryEquiv R a b (congruenceEquiv g M) := funext fun ⟨i, j⟩ ↦ by
  simp only [frameKroneckerMat, mulVec, dotProduct, kroneckerMap_apply, matrixUncurryEquiv_apply,
    congruenceEquiv_apply, Matrix.mul_apply, transpose_apply]
  rw [Fintype.sum_prod_type]
  calc
    ∑ k : Fin a, ∑ l : Fin b, g.framePos.val k i * g.frameNeg.val l j * M k l
      = ∑ l : Fin b, ∑ k : Fin a, g.framePos.val k i * M k l * g.frameNeg.val l j := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    _ = ∑ l : Fin b, (∑ k : Fin a, g.framePos.val k i * M k l) * g.frameNeg.val l j :=
        Finset.sum_congr rfl fun l _ ↦ (Finset.sum_mul _ _ _).symm
/-- **Canonical Determinant Weight Scaling (Kronecker Form)**. -/
theorem det_frameKroneckerMat {R : Type*} [CommRing R] {a b : ℕ} (g : HodgeFrameChange R a b) :
    (frameKroneckerMat g).det = g.framePos.val.det ^ b * g.frameNeg.val.det ^ a := by
  rw [frameKroneckerMat, Matrix.det_kronecker, det_transpose, det_transpose, Fintype.card_fin,
    Fintype.card_fin]
/-- **Canonical Bundle Determinant Scaling (Cotangent Endomorphism Form)**. -/
theorem det_congruenceEquiv_toLinearMap {R : Type*} [CommRing R] {a b : ℕ}
    (g : HodgeFrameChange R a b) :
    LinearMap.det (congruenceEquiv g).toLinearMap =
      g.framePos.val.det ^ b * g.frameNeg.val.det ^ a := by
  let e := matrixUncurryEquiv R a b
  have hconj_det := LinearEquiv.det_conj (congruenceEquiv g) e
  have hlin_eq : (e.symm ≪≫ₗ congruenceEquiv g ≪≫ₗ e).toLinearMap =
      Matrix.toLin' (frameKroneckerMat g) := LinearMap.ext fun v ↦ funext fun ⟨i, j⟩ ↦ by
    have hv := mulVec_frameKroneckerMat g (e.symm v)
    rw [e.apply_symm_apply] at hv
    simpa only [LinearEquiv.coe_coe, LinearEquiv.trans_apply, Matrix.toLin'_apply] using
      (congrFun hv (i, j)).symm
  calc
    LinearMap.det (congruenceEquiv g).toLinearMap
      = (LinearEquiv.det (congruenceEquiv g) : R) := (LinearEquiv.coe_det _).symm
    _ = (LinearEquiv.det (e.symm ≪≫ₗ congruenceEquiv g ≪≫ₗ e) : R) := by rw [hconj_det]
    _ = LinearMap.det (e.symm ≪≫ₗ congruenceEquiv g ≪≫ₗ e).toLinearMap := LinearEquiv.coe_det _
    _ = (frameKroneckerMat g).det := by rw [hlin_eq, LinearMap.det_toLin']
    _ = g.framePos.val.det ^ b * g.frameNeg.val.det ^ a := det_frameKroneckerMat g
/-- **Canonical Bundle Determinant Scaling on `ω⁺ ⊗_R ω⁻`**. -/
theorem det_tensorFrameMap {R : Type*} [CommRing R] {a b : ℕ} (g : HodgeFrameChange R a b) :
    LinearMap.det (TensorProduct.map (Matrix.mulVecLin (g.framePos.val)ᵀ)
      (Matrix.mulVecLin (g.frameNeg.val)ᵀ)) =
      g.framePos.val.det ^ b * g.frameNeg.val.det ^ a := by
  let ek := unitaryKsEquiv R a b
  let tf := ek ≪≫ₗ congruenceEquiv g ≪≫ₗ ek.symm
  have htf_lin : tf.toLinearMap = TensorProduct.map (Matrix.mulVecLin (g.framePos.val)ᵀ)
      (Matrix.mulVecLin (g.frameNeg.val)ᵀ) := LinearMap.ext fun t ↦ ek.injective <| by
    change ek (ek.symm (congruenceEquiv g (ek t))) =
      ek (TensorProduct.map (Matrix.mulVecLin (g.framePos.val)ᵀ)
        (Matrix.mulVecLin (g.frameNeg.val)ᵀ) t)
    rw [ek.apply_symm_apply, unitaryKsEquiv_frameChange]
  have hconj := LinearEquiv.det_conj (congruenceEquiv g) ek.symm
  calc
    LinearMap.det (TensorProduct.map (Matrix.mulVecLin (g.framePos.val)ᵀ)
        (Matrix.mulVecLin (g.frameNeg.val)ᵀ))
      = (LinearEquiv.det tf : R) := by rw [← htf_lin, LinearEquiv.coe_det]
    _ = (LinearEquiv.det (congruenceEquiv g) : R) := by
        simpa only [tf, LinearEquiv.symm_symm] using congrArg Units.val hconj
    _ = g.framePos.val.det ^ b * g.frameNeg.val.det ^ a := by
        rw [LinearEquiv.coe_det, det_congruenceEquiv_toLinearMap]
/-- Invertibility of the canonical bundle determinant scaling factor in `R`. -/
theorem isUnit_det_congruenceEquiv {R : Type*} [CommRing R] {a b : ℕ}
    (g : HodgeFrameChange R a b) : IsUnit (LinearMap.det (congruenceEquiv g).toLinearMap) := by
  rw [← LinearEquiv.coe_det]
  exact (LinearEquiv.det (congruenceEquiv g)).isUnit

/-! ### 5. Serre-Tate Logarithmic Differential Duality and Prime-to-`p` Isogeny Pullback -/

/-- Standard `i`-th Hodge basis section `e_i ∈ ω⁺ = (Fin a → R)`. -/
def hodgePosBasisVec (R : Type*) [CommRing R] (a : ℕ) (i : Fin a) : Fin a → R := Pi.single i 1
/-- Definitional unfolding theorem for `hodgePosBasisVec`. -/
theorem hodgePosBasisVec_def (R : Type*) [CommRing R] (a : ℕ) (i : Fin a) :
    hodgePosBasisVec R a i = Pi.single i 1 := rfl
/-- Standard `j`-th Hodge basis section `f_j ∈ ω⁻ = (Fin b → R)`. -/
def hodgeNegBasisVec (R : Type*) [CommRing R] (b : ℕ) (j : Fin b) : Fin b → R := Pi.single j 1
/-- Definitional unfolding theorem for `hodgeNegBasisVec`. -/
theorem hodgeNegBasisVec_def (R : Type*) [CommRing R] (b : ℕ) (j : Fin b) :
    hodgeNegBasisVec R b j = Pi.single j 1 := rfl
/-- Kodaira-Spencer basis differential `ks(e_i ⊗ f_j) ∈ Matrix (Fin a) (Fin b) R`. -/
def ksBasisDiff (R : Type*) [CommRing R] (a b : ℕ) (i : Fin a) (j : Fin b) :
    Matrix (Fin a) (Fin b) R :=
  unitaryKsEquiv R a b (hodgePosBasisVec R a i ⊗ₜ[R] hodgeNegBasisVec R b j)
/-- `ksBasisDiff R a b i j` coincides with the elementary matrix `Matrix.single i j 1`. -/
@[scoped simp] theorem ksBasisDiff_eq_single {R : Type*} [CommRing R] {a b : ℕ}
    (i : Fin a) (j : Fin b) : ksBasisDiff R a b i j = Matrix.single i j (1 : R) := by
  rw [ksBasisDiff, hodgePosBasisVec_def, hodgeNegBasisVec_def, unitaryKsEquiv_single_tmul_single]
/-- Basis-independent matrix trace identity `serreTatePair R a b ω θ = trace (ωᵀ * θ)`. -/
theorem serreTatePair_eq_trace_transpose_mul {R : Type*} [CommRing R] {a b : ℕ}
    (ω θ : Matrix (Fin a) (Fin b) R) : serreTatePair R a b ω θ = Matrix.trace (ωᵀ * θ) := by
  simp only [serreTatePair_apply, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    transpose_apply]
  exact Finset.sum_comm
/-- **Serre-Tate Logarithmic Differential Kronecker Biorthogonality**. -/
theorem serreTatePair_ksBasisDiff_logDeriv {R : Type*} [CommRing R] {a b : ℕ}
    (i i' : Fin a) (j j' : Fin b) :
    serreTatePair R a b (ksBasisDiff R a b i j) (serreTateLogDeriv R a b i' j') =
      (if i = i' then (1 : R) else 0) * (if j = j' then (1 : R) else 0) := by
  rw [ksBasisDiff_eq_single, serreTateLogDeriv_def, serreTatePair_apply, Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp only [Matrix.single_apply, true_and, ↓reduceIte, one_mul]
      by_cases hi : i = i'
      · subst hi
        by_cases hj : j = j'
        · subst hj
          simp
        · simp [hj, Ne.symm hj]
      · simp [hi, Ne.symm hi]
    · exact fun k _ hk ↦ by simp [Matrix.single_apply, hk.symm]
    · exact fun hj ↦ False.elim (hj (Finset.mem_univ j))
  · exact fun r _ hr ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [Matrix.single_apply, hr.symm]
  · exact fun hi ↦ False.elim (hi (Finset.mem_univ i))
/-- Diagonal biorthogonality `⟨ks(e_i ⊗ f_j), θ_{i, j}⟩_ST = 1`. -/
@[scoped simp] theorem serreTatePair_ksBasisDiff_self {R : Type*} [CommRing R] {a b : ℕ}
    (i : Fin a) (j : Fin b) :
    serreTatePair R a b (ksBasisDiff R a b i j) (serreTateLogDeriv R a b i j) = 1 := by
  rw [serreTatePair_ksBasisDiff_logDeriv]
  simp
/-- Off-diagonal biorthogonality `⟨ks(e_i ⊗ f_j), θ_{i', j'}⟩_ST = 0` for `(i, j) ≠ (i', j')`. -/
theorem serreTatePair_ksBasisDiff_of_ne {R : Type*} [CommRing R] {a b : ℕ}
    {i i' : Fin a} {j j' : Fin b} (hne : (i, j) ≠ (i', j')) :
    serreTatePair R a b (ksBasisDiff R a b i j) (serreTateLogDeriv R a b i' j') = 0 := by
  rw [serreTatePair_ksBasisDiff_logDeriv]
  by_cases hi : i = i'
  · subst hi
    have hj : j ≠ j' := fun hj ↦ hne (Prod.ext rfl hj)
    simp [hj]
  · simp [hi]
/-- Degree-`deg` PEL isogeny pullback and contragredient cogeny pullback matrices. -/
structure PelIsogenyPullback (R : Type*) [CommRing R] (a b : ℕ) where
  /-- Positive integer isogeny degree `N`. -/
  deg : ℕ
  /-- Pullback matrix `α⁺ ∈ M_{a × a}(R)` on `ω⁺`. -/
  pullPos : Matrix (Fin a) (Fin a) R
  /-- Contragredient cogeny pullback matrix `β⁺ ∈ M_{a × a}(R)` on `ω⁺`. -/
  cogensPos : Matrix (Fin a) (Fin a) R
  /-- Pullback matrix `α⁻ ∈ M_{b × b}(R)` on `ω⁻`. -/
  pullNeg : Matrix (Fin b) (Fin b) R
  /-- Contragredient cogeny pullback matrix `β⁻ ∈ M_{b × b}(R)` on `ω⁻`. -/
  cogensNeg : Matrix (Fin b) (Fin b) R
/-- Extensionality for `PelIsogenyPullback`. -/
@[scoped ext] theorem pelIsogenyPullback_ext {R : Type*} [CommRing R] {a b : ℕ}
    {φ₁ φ₂ : PelIsogenyPullback R a b} (hdeg : φ₁.deg = φ₂.deg)
    (hpPos : φ₁.pullPos = φ₂.pullPos) (hcPos : φ₁.cogensPos = φ₂.cogensPos)
    (hpNeg : φ₁.pullNeg = φ₂.pullNeg) (hcNeg : φ₁.cogensNeg = φ₂.cogensNeg) : φ₁ = φ₂ := by
  cases φ₁
  cases φ₂
  simp only [PelIsogenyPullback.mk.injEq]
  exact ⟨hdeg, hpPos, hcPos, hpNeg, hcNeg⟩
/-- Eta reconstruction law for `PelIsogenyPullback`. -/
theorem pelIsogenyPullback_fields {R : Type*} [CommRing R] {a b : ℕ}
    (φ : PelIsogenyPullback R a b) :
    PelIsogenyPullback.mk φ.deg φ.pullPos φ.cogensPos φ.pullNeg φ.cogensNeg = φ := rfl
/-- PEL isogeny-cogeny identities `β⁺ α⁺ = α⁺ β⁺ = N • I_a` and `β⁻ α⁻ = α⁻ β⁻ = N • I_b`. -/
def PelCogenyRel {R : Type*} [CommRing R] {a b : ℕ} (φ : PelIsogenyPullback R a b) : Prop :=
  φ.cogensPos * φ.pullPos = (φ.deg : R) • (1 : Matrix (Fin a) (Fin a) R) ∧
    φ.pullPos * φ.cogensPos = (φ.deg : R) • (1 : Matrix (Fin a) (Fin a) R) ∧
    φ.cogensNeg * φ.pullNeg = (φ.deg : R) • (1 : Matrix (Fin b) (Fin b) R) ∧
    φ.pullNeg * φ.cogensNeg = (φ.deg : R) • (1 : Matrix (Fin b) (Fin b) R)
/-- Explicit conjunction rewrite for `PelCogenyRel`. -/
theorem pelCogenyRel_iff {R : Type*} [CommRing R] {a b : ℕ} (φ : PelIsogenyPullback R a b) :
    PelCogenyRel φ ↔
      φ.cogensPos * φ.pullPos = (φ.deg : R) • (1 : Matrix (Fin a) (Fin a) R) ∧
        φ.pullPos * φ.cogensPos = (φ.deg : R) • (1 : Matrix (Fin a) (Fin a) R) ∧
        φ.cogensNeg * φ.pullNeg = (φ.deg : R) • (1 : Matrix (Fin b) (Fin b) R) ∧
        φ.pullNeg * φ.cogensNeg = (φ.deg : R) • (1 : Matrix (Fin b) (Fin b) R) := Iff.rfl
/-- Induced Kodaira-Spencer cotangent pullback `M ↦ (α⁺)ᵀ * M * α⁻` along `φ`. -/
def isogenyKsPullback {R : Type*} [CommRing R] {a b : ℕ} (φ : PelIsogenyPullback R a b) :
    Matrix (Fin a) (Fin b) R →ₗ[R] Matrix (Fin a) (Fin b) R where
  toFun M := (φ.pullPos)ᵀ * M * φ.pullNeg
  map_add' M₁ M₂ := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' _ _ := by simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]
/-- Evaluation law for `isogenyKsPullback`. -/
@[scoped simp] theorem isogenyKsPullback_apply {R : Type*} [CommRing R] {a b : ℕ}
    (φ : PelIsogenyPullback R a b) (M : Matrix (Fin a) (Fin b) R) :
    isogenyKsPullback φ M = (φ.pullPos)ᵀ * M * φ.pullNeg := rfl
/-- Induced contragredient Kodaira-Spencer pullback `M ↦ (β⁺)ᵀ * M * β⁻` along `φ`. -/
def isogenyCogenyPullback {R : Type*} [CommRing R] {a b : ℕ} (φ : PelIsogenyPullback R a b) :
    Matrix (Fin a) (Fin b) R →ₗ[R] Matrix (Fin a) (Fin b) R where
  toFun M := (φ.cogensPos)ᵀ * M * φ.cogensNeg
  map_add' M₁ M₂ := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' _ _ := by simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]
/-- Evaluation law for `isogenyCogenyPullback`. -/
@[scoped simp] theorem isogenyCogenyPullback_apply {R : Type*} [CommRing R] {a b : ℕ}
    (φ : PelIsogenyPullback R a b) (M : Matrix (Fin a) (Fin b) R) :
    isogenyCogenyPullback φ M = (φ.cogensPos)ᵀ * M * φ.cogensNeg := rfl
/-- Composition `isogenyCogenyPullback ∘ isogenyKsPullback` scales by `(deg : R) ^ 2`. -/
theorem isogenyCogeny_comp_ksPullback {R : Type*} [CommRing R] {a b : ℕ}
    {φ : PelIsogenyPullback R a b} (hφ : PelCogenyRel φ) (M : Matrix (Fin a) (Fin b) R) :
    isogenyCogenyPullback φ (isogenyKsPullback φ M) = ((φ.deg : R) ^ 2) • M := by
  rcases hφ with ⟨_, hpcPos, _, hpcNeg⟩
  calc
    (φ.cogensPos)ᵀ * ((φ.pullPos)ᵀ * M * φ.pullNeg) * φ.cogensNeg
      = ((φ.pullPos * φ.cogensPos)ᵀ) * M * (φ.pullNeg * φ.cogensNeg) := by
        rw [transpose_mul]
        simp only [Matrix.mul_assoc]
    _ = ((φ.deg : R) • (1 : Matrix (Fin a) (Fin a) R))ᵀ * M *
          ((φ.deg : R) • (1 : Matrix (Fin b) (Fin b) R)) := by rw [hpcPos, hpcNeg]
    _ = ((φ.deg : R) ^ 2) • M := by
        simp only [transpose_smul, transpose_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
          Matrix.mul_one, smul_smul, sq]
/-- Composition `isogenyKsPullback ∘ isogenyCogenyPullback` scales by `(deg : R) ^ 2`. -/
theorem isogenyKsPullback_comp_cogeny {R : Type*} [CommRing R] {a b : ℕ}
    {φ : PelIsogenyPullback R a b} (hφ : PelCogenyRel φ) (M : Matrix (Fin a) (Fin b) R) :
    isogenyKsPullback φ (isogenyCogenyPullback φ M) = ((φ.deg : R) ^ 2) • M := by
  rcases hφ with ⟨hcpPos, _, hcpNeg, _⟩
  calc
    (φ.pullPos)ᵀ * ((φ.cogensPos)ᵀ * M * φ.cogensNeg) * φ.pullNeg
      = ((φ.cogensPos * φ.pullPos)ᵀ) * M * (φ.cogensNeg * φ.pullNeg) := by
        rw [transpose_mul]
        simp only [Matrix.mul_assoc]
    _ = ((φ.deg : R) • (1 : Matrix (Fin a) (Fin a) R))ᵀ * M *
          ((φ.deg : R) • (1 : Matrix (Fin b) (Fin b) R)) := by rw [hcpPos, hcpNeg]
    _ = ((φ.deg : R) ^ 2) • M := by
        simp only [transpose_smul, transpose_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
          Matrix.mul_one, smul_smul, sq]
/-- **Prime-to-`p` PEL Isogeny Kodaira-Spencer Equivalence**. -/
def primeToPIsogenyKsEquiv {R : Type*} [CommRing R] {a b : ℕ}
    (φ : PelIsogenyPullback R a b) (hφ : PelCogenyRel φ) (u : Rˣ) (hu : (u : R) = (φ.deg : R)) :
    Matrix (Fin a) (Fin b) R ≃ₗ[R] Matrix (Fin a) (Fin b) R where
  toLinearMap := isogenyKsPullback φ
  invFun N := (((u⁻¹ : Rˣ) : R) ^ 2) • isogenyCogenyPullback φ N
  left_inv M := by
    change (((u⁻¹ : Rˣ) : R) ^ 2) • isogenyCogenyPullback φ (isogenyKsPullback φ M) = M
    rw [isogenyCogeny_comp_ksPullback hφ, ← hu, smul_smul, ← mul_pow, Units.inv_mul, one_pow,
      one_smul]
  right_inv N := by
    change isogenyKsPullback φ ((((u⁻¹ : Rˣ) : R) ^ 2) • isogenyCogenyPullback φ N) = N
    rw [map_smul, isogenyKsPullback_comp_cogeny hφ, ← hu, smul_smul, ← mul_pow, Units.inv_mul,
      one_pow, one_smul]
/-- Forward evaluation law for `primeToPIsogenyKsEquiv`. -/
@[scoped simp] theorem primeToPIsogenyKsEquiv_apply {R : Type*} [CommRing R] {a b : ℕ}
    (φ : PelIsogenyPullback R a b) (hφ : PelCogenyRel φ) (u : Rˣ)
    (hu : (u : R) = (φ.deg : R)) (M : Matrix (Fin a) (Fin b) R) :
    primeToPIsogenyKsEquiv φ hφ u hu M = isogenyKsPullback φ M := rfl
/-- Inverse evaluation law for `primeToPIsogenyKsEquiv`. -/
theorem primeToPIsogenyKsEquiv_symm_apply {R : Type*} [CommRing R] {a b : ℕ}
    (φ : PelIsogenyPullback R a b) (hφ : PelCogenyRel φ) (u : Rˣ) (hu : (u : R) = (φ.deg : R))
    (N : Matrix (Fin a) (Fin b) R) : (primeToPIsogenyKsEquiv φ hφ u hu).symm N =
      (((u⁻¹ : Rˣ) : R) ^ 2) • isogenyCogenyPullback φ N := rfl
/-- Prime-to-`p` PEL isogenies (`IsUnit (φ.deg : R)`) induce bijective Kodaira-Spencer pullbacks. -/
theorem isogenyKsPullback_bijective_of_isUnit_deg {R : Type*} [CommRing R] {a b : ℕ}
    {φ : PelIsogenyPullback R a b} (hφ : PelCogenyRel φ) (hdeg : IsUnit (φ.deg : R)) :
    Function.Bijective (isogenyKsPullback φ) :=
  let ⟨u, hu⟩ := hdeg
  (primeToPIsogenyKsEquiv φ hφ u hu).bijective

/-! ### 6. Closed Signature-`(2, 2)` and `(3, 2)` Realizations and Sharpness Witnesses -/

private theorem mat2_ext {R : Type*} {A B : Matrix (Fin 2) (Fin 2) R}
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1)
    (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) : A = B := by
  ext i j
  fin_cases i
  · fin_cases j
    · exact h00
    · exact h01
  · fin_cases j
    · exact h10
    · exact h11
/-- Closed signature-`(2, 2)` integral PEL pairing over `ℤ` with shear matrices. -/
def unipotentPairing22 : PelPairing ℤ 2 2 where
  pairPos := { val := Matrix.of ![![1, 1], ![0, 1]], inv := Matrix.of ![![1, -1], ![0, 1]]
               val_inv := by decide, inv_val := by decide }
  pairNeg := { val := Matrix.of ![![1, 0], ![-1, 1]], inv := Matrix.of ![![1, 0], ![1, 1]]
               val_inv := by decide, inv_val := by decide }
/-- Explicit shear entries of `unipotentPairing22`. -/
theorem unipotentPairing22_entries :
    unipotentPairing22.pairPos.val 0 0 = 1 ∧ unipotentPairing22.pairPos.val 0 1 = 1 ∧
      unipotentPairing22.pairNeg.val 1 0 = -1 ∧ unipotentPairing22.pairNeg.val 1 1 = 1 :=
  ⟨rfl, rfl, rfl, rfl⟩
/-- Signature-`(2, 2)` cotangent module over `ℤ` has `ℤ`-rank `4`. -/
theorem finrank_cotangent_unipotentPairing22 :
    Module.finrank ℤ (pelCompatibleSubmod unipotentPairing22 →ₗ[ℤ] ℤ) = 4 := by
  simpa using finrank_pelCotangentMod unipotentPairing22
/-- Closed signature-`(3, 2)` integral PEL pairing over `ℤ`. -/
def stdPairing32 : PelPairing ℤ 3 2 where
  pairPos := { val := Matrix.of ![![1, 1, 0], ![0, 1, 1], ![0, 0, 1]]
               inv := Matrix.of ![![1, -1, 1], ![0, 1, -1], ![0, 0, 1]]
               val_inv := by decide, inv_val := by decide }
  pairNeg := 1
/-- Explicit off-diagonal unipotent entries of `stdPairing32`. -/
theorem stdPairing32_entries :
    stdPairing32.pairPos.val 0 1 = 1 ∧ stdPairing32.pairPos.val 1 2 = 1 ∧
      stdPairing32.pairNeg.val = 1 := ⟨rfl, rfl, rfl⟩
/-- Signature-`(3, 2)` cotangent module over `ℤ` has `ℤ`-rank `6`. -/
theorem finrank_cotangent_stdPairing32 :
    Module.finrank ℤ (pelCompatibleSubmod stdPairing32 →ₗ[ℤ] ℤ) = 6 := by
  simpa using finrank_pelCotangentMod stdPairing32
/-- Closed signature-`(3, 2)` mod-`5` PEL pairing over `ZMod 5`. -/
def modFivePairing32 : PelPairing (ZMod 5) 3 2 where
  pairPos := { val := Matrix.diagonal ![2, 1, 1], inv := Matrix.diagonal ![3, 1, 1]
               val_inv := by decide, inv_val := by decide }
  pairNeg := { val := Matrix.diagonal ![3, 1], inv := Matrix.diagonal ![2, 1]
               val_inv := by decide, inv_val := by decide }
/-- Non-unit-one invertible determinants `(2, 3)` of `modFivePairing32` in `ZMod 5`. -/
theorem modFivePairing32_det :
    modFivePairing32.pairPos.val.det = 2 ∧ modFivePairing32.pairNeg.val.det = 3 := by
  change (Matrix.diagonal ![(2 : ZMod 5), 1, 1]).det = 2 ∧
    (Matrix.diagonal ![(3 : ZMod 5), 1]).det = 3
  rw [Matrix.det_diagonal, Matrix.det_diagonal]
  decide
/-- Signature-`(3, 2)` cotangent module over `ZMod 5` has `(ZMod 5)`-rank `6`. -/
theorem finrank_cotangent_modFivePairing32 :
    Module.finrank (ZMod 5) (pelCompatibleSubmod modFivePairing32 →ₗ[ZMod 5] ZMod 5) = 6 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  simpa using finrank_pelCotangentMod modFivePairing32
/-- Explicit non-zero PEL-compatible Higgs pair in signature `(2, 2)` for `unipotentPairing22`. -/
def compatHiggs22 : PelHiggsPair ℤ 2 2 :=
  (pelHiggsFromPos unipotentPairing22 (Matrix.single 0 1 1)).1
/-- Explicit entry values of `compatHiggs22`. -/
theorem compatHiggs22_fields :
    compatHiggs22.higgsPos 0 1 = 1 ∧ compatHiggs22.higgsNeg 1 0 = -1 := by decide
/-- `compatHiggs22` lies in `pelCompatibleSubmod unipotentPairing22`. -/
theorem compatHiggs22_mem_pelCompatible : compatHiggs22 ∈ pelCompatibleSubmod unipotentPairing22 :=
  (pelHiggsFromPos unipotentPairing22 (Matrix.single 0 1 1)).2
/-- Explicit non-zero PEL-compatible Higgs pair in signature `(3, 2)` for `stdPairing32`. -/
def compatHiggs32 : PelHiggsPair ℤ 3 2 := (pelHiggsFromPos stdPairing32 (Matrix.single 1 0 1)).1
/-- Explicit entry values of `compatHiggs32`. -/
theorem compatHiggs32_fields :
    compatHiggs32.higgsPos 1 0 = 1 ∧ compatHiggs32.higgsNeg 0 1 = -1 := by decide
/-- `compatHiggs32` lies in `pelCompatibleSubmod stdPairing32`. -/
theorem compatHiggs32_mem_pelCompatible : compatHiggs32 ∈ pelCompatibleSubmod stdPairing32 :=
  (pelHiggsFromPos stdPairing32 (Matrix.single 1 0 1)).2
/-- Diagonal Higgs pair `(I_2, I_2)` in signature `(2, 2)` over `ℤ`. -/
def diagHiggs22 : PelHiggsPair ℤ 2 2 := ⟨1, 1⟩
/-- Component equations for `diagHiggs22`. -/
theorem diagHiggs22_fields : diagHiggs22.higgsPos = 1 ∧ diagHiggs22.higgsNeg = 1 := ⟨rfl, rfl⟩
/-- Closed signature-`(2, 2)` Hodge frame change over `ℤ`. -/
def shearFrame22 : HodgeFrameChange ℤ 2 2 where
  framePos := { val := Matrix.of ![![1, 2], ![0, 1]], inv := Matrix.of ![![1, -2], ![0, 1]]
                val_inv := by decide, inv_val := by decide }
  frameNeg := { val := Matrix.of ![![1, 0], ![3, 1]], inv := Matrix.of ![![1, 0], ![-3, 1]]
                val_inv := by decide, inv_val := by decide }
/-- Unit determinant `1` of `congruenceEquiv shearFrame22`. -/
theorem shearFrame22_det_congruence :
    LinearMap.det (congruenceEquiv shearFrame22).toLinearMap = 1 := by
  rw [det_congruenceEquiv_toLinearMap]
  simp [shearFrame22, Matrix.det_fin_two]
/-- Closed signature-`(3, 2)` Hodge frame change over `ZMod 5`. -/
def scaledFrame32Mod5 : HodgeFrameChange (ZMod 5) 3 2 where
  framePos := { val := Matrix.diagonal ![2, 1, 1], inv := Matrix.diagonal ![3, 1, 1]
                val_inv := by decide, inv_val := by decide }
  frameNeg := { val := Matrix.diagonal ![3, 1], inv := Matrix.diagonal ![2, 1]
                val_inv := by decide, inv_val := by decide }
/-- Canonical determinant scaling `(det g⁺)^2 * (det g⁻)^3 = 2^2 * 3^3 = 108 ≡ 3 (mod 5)`. -/
theorem scaledFrame32Mod5_det_kronecker :
    (frameKroneckerMat scaledFrame32Mod5).det = 3 ∧
      LinearMap.det (congruenceEquiv scaledFrame32Mod5).toLinearMap = 3 := by
  rw [det_frameKroneckerMat, det_congruenceEquiv_toLinearMap]
  have hp : scaledFrame32Mod5.framePos.val.det = 2 := by
    change (Matrix.diagonal ![(2 : ZMod 5), 1, 1]).det = 2
    rw [Matrix.det_diagonal]
    decide
  have hn : scaledFrame32Mod5.frameNeg.val.det = 3 := by
    change (Matrix.diagonal ![(3 : ZMod 5), 1]).det = 3
    rw [Matrix.det_diagonal]
    decide
  rw [hp, hn]
  decide
/-- Closed prime-to-`5` degree-`3` PEL isogeny pullback in signature `(3, 2)` over `ZMod 5`. -/
def degThreeIsogenyMod5 : PelIsogenyPullback (ZMod 5) 3 2 :=
  ⟨3, Matrix.diagonal ![3, 1, 3], Matrix.diagonal ![1, 3, 1],
    Matrix.diagonal ![3, 1], Matrix.diagonal ![1, 3]⟩
/-- Verification of `PelCogenyRel` for `degThreeIsogenyMod5`. -/
theorem pelCogenyRel_degThreeIsogenyMod5 : PelCogenyRel degThreeIsogenyMod5 := by
  rw [pelCogenyRel_iff]
  decide
/-- Bijectivity of `isogenyKsPullback degThreeIsogenyMod5` over `ZMod 5`. -/
theorem bijective_ksPullback_degThreeIsogenyMod5 :
    Function.Bijective (isogenyKsPullback degThreeIsogenyMod5) :=
  isogenyKsPullback_bijective_of_isUnit_deg pelCogenyRel_degThreeIsogenyMod5
    ⟨⟨3, 2, by decide, by decide⟩, by decide⟩
/-- Closed degree-`2` PEL isogeny pullback in signature `(2, 2)` over `ℚ`. -/
def degTwoIsogeny22Rat : PelIsogenyPullback ℚ 2 2 :=
  ⟨2, Matrix.diagonal ![2, 1], Matrix.diagonal ![1, 2],
    Matrix.diagonal ![1, 2], Matrix.diagonal ![2, 1]⟩
private theorem rat_diag2_mul_12 :
    Matrix.diagonal ![(1 : ℚ), 2] * Matrix.diagonal ![(2 : ℚ), 1] =
      ((2 : ℕ) : ℚ) • (1 : Matrix (Fin 2) (Fin 2) ℚ) :=
  mat2_ext (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem rat_diag2_mul_21 :
    Matrix.diagonal ![(2 : ℚ), 1] * Matrix.diagonal ![(1 : ℚ), 2] =
      ((2 : ℕ) : ℚ) • (1 : Matrix (Fin 2) (Fin 2) ℚ) :=
  mat2_ext (by norm_num) (by norm_num) (by norm_num) (by norm_num)
/-- Verification of `PelCogenyRel` for `degTwoIsogeny22Rat`. -/
theorem pelCogenyRel_degTwoIsogeny22Rat : PelCogenyRel degTwoIsogeny22Rat :=
  ⟨rat_diag2_mul_12, rat_diag2_mul_21, rat_diag2_mul_21, rat_diag2_mul_12⟩
/-- Bijectivity of `isogenyKsPullback degTwoIsogeny22Rat` over `ℚ`. -/
theorem bijective_ksPullback_degTwoIsogeny22Rat :
    Function.Bijective (isogenyKsPullback degTwoIsogeny22Rat) :=
  isogenyKsPullback_bijective_of_isUnit_deg pelCogenyRel_degTwoIsogeny22Rat
    ⟨⟨2, 1 / 2, by norm_num, by norm_num⟩, by norm_num [degTwoIsogeny22Rat]⟩
/-- Closed prime-`p` degree-`5` PEL isogeny pullback in signature `(2, 2)` over `ZMod 5`. -/
def degFiveIsogenyMod5 : PelIsogenyPullback (ZMod 5) 2 2 :=
  ⟨5, (5 : ZMod 5) • (1 : Matrix (Fin 2) (Fin 2) (ZMod 5)), 1,
    1, (5 : ZMod 5) • (1 : Matrix (Fin 2) (Fin 2) (ZMod 5))⟩
/-- Verification of `PelCogenyRel` for `degFiveIsogenyMod5`. -/
theorem pelCogenyRel_degFiveIsogenyMod5 : PelCogenyRel degFiveIsogenyMod5 := by
  rw [pelCogenyRel_iff]
  decide
/-- Submodule `{ M : Matrix (Fin n) (Fin n) R | Mᵀ = M }` of symmetric `n × n` matrices. -/
def siegelSymSubmod (R : Type*) [CommRing R] (n : ℕ) : Submodule R (Matrix (Fin n) (Fin n) R) where
  carrier := { M | Mᵀ = M }
  add_mem' {M₁ M₂} h₁ h₂ := by
    change (M₁ + M₂)ᵀ = M₁ + M₂
    rw [transpose_add, h₁, h₂]
  zero_mem' := transpose_zero
  smul_mem' r {M} hM := by
    change (r • M)ᵀ = r • M
    rw [transpose_smul, hM]
/-- Membership characterization for `siegelSymSubmod`. -/
@[scoped simp] theorem mem_siegelSymSubmod_iff {R : Type*} [CommRing R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) : M ∈ siegelSymSubmod R n ↔ Mᵀ = M := Iff.rfl
/-- The identity matrix `1` belongs to `siegelSymSubmod R n`. -/
theorem one_mem_siegelSymSubmod (R : Type*) [CommRing R] (n : ℕ) :
    (1 : Matrix (Fin n) (Fin n) R) ∈ siegelSymSubmod R n := transpose_one
/-- Explicit `R`-linear equivalence `(Fin 3 → R) ≃ₗ[R] siegelSymSubmod R 2`. -/
def siegelSymTwoEquiv (R : Type*) [CommRing R] : (Fin 3 → R) ≃ₗ[R] siegelSymSubmod R 2 where
  toFun v := ⟨Matrix.of ![![v 0, v 1], ![v 1, v 2]], by exact mat2_ext rfl rfl rfl rfl⟩
  map_add' _ _ := by exact Subtype.ext (mat2_ext rfl rfl rfl rfl)
  map_smul' _ _ := by exact Subtype.ext (mat2_ext rfl rfl rfl rfl)
  invFun M k := match k with | 0 => M.1 0 0 | 1 => M.1 0 1 | 2 => M.1 1 1
  left_inv _ := by
    ext k
    fin_cases k
    · rfl
    · rfl
    · rfl
  right_inv M := by exact Subtype.ext (mat2_ext rfl rfl (congrFun (congrFun M.2 1) 0) rfl)
/-- Explicit entry formula for `siegelSymTwoEquiv`. -/
theorem siegelSymTwoEquiv_apply_entries {R : Type*} [CommRing R] (v : Fin 3 → R) :
    (siegelSymTwoEquiv R v).1 0 0 = v 0 ∧ (siegelSymTwoEquiv R v).1 0 1 = v 1 ∧
      (siegelSymTwoEquiv R v).1 1 0 = v 1 ∧ (siegelSymTwoEquiv R v).1 1 1 = v 2 :=
  ⟨rfl, rfl, rfl, rfl⟩
/-- Genus-`2` Siegel symmetric matrices over `R` have `R`-rank `3`. -/
theorem finrank_siegelSymSubmod_two (R : Type*) [CommRing R] [StrongRankCondition R] :
    Module.finrank R (siegelSymSubmod R 2) = 3 := by
  rw [← (siegelSymTwoEquiv R).finrank_eq, Module.finrank_pi, Fintype.card_fin]
/-- **Sharpness Witness 1 (Siegel Symmetric Rank vs. Unitary Unrestricted Rank)**. -/
theorem siegelSymSubmod_finrank_two_lt_unitary :
    Module.finrank ℚ (siegelSymSubmod ℚ 2) = 3 ∧
      Module.finrank ℚ (siegelSymSubmod ℚ 2) < Module.finrank ℚ (Matrix (Fin 2) (Fin 2) ℚ) := by
  rw [finrank_siegelSymSubmod_two ℚ, finrank_matrix_fin 2 2]
  exact ⟨rfl, by omega⟩
/-- Pairing-twisted Kodaira-Spencer `R`-linear map for arbitrary matrices `Ppos` and `Pneg`. -/
def degenerateKsLin {R : Type*} [CommRing R] {a b : ℕ}
    (Ppos : Matrix (Fin a) (Fin a) R) (Pneg : Matrix (Fin b) (Fin b) R) :
    ((Fin a → R) ⊗[R] (Fin b → R)) →ₗ[R] Matrix (Fin a) (Fin b) R where
  toFun t := Ppos * unitaryKsEquiv R a b t * Pnegᵀ
  map_add' t₁ t₂ := by rw [map_add, Matrix.mul_add, Matrix.add_mul]
  map_smul' _ _ := by simp only [map_smul, Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]
/-- Evaluation of `degenerateKsLin` on pure tensors `u⁺ ⊗ₜ u⁻`. -/
@[scoped simp] theorem degenerateKsLin_tmul {R : Type*} [CommRing R] {a b : ℕ}
    (Ppos : Matrix (Fin a) (Fin a) R) (Pneg : Matrix (Fin b) (Fin b) R)
    (uPos : Fin a → R) (uNeg : Fin b → R) :
    degenerateKsLin Ppos Pneg (uPos ⊗ₜ[R] uNeg) =
      Ppos * (Matrix.of fun i j ↦ uPos i * uNeg j) * Pnegᵀ := by
  rw [degenerateKsLin, LinearMap.coe_mk, AddHom.coe_mk, unitaryKsEquiv_tmul]
/-- Ramified pairing matrix `diag(5, 1)` over `ZMod 5`. -/
def ramifiedPairMatMod5 : Matrix (Fin 2) (Fin 2) (ZMod 5) := Matrix.diagonal ![(5 : ZMod 5), 1]
/-- Vanishing determinant `det ramifiedPairMatMod5 = 0` in `ZMod 5`. -/
theorem ramifiedPairMatMod5_det_eq_zero : ramifiedPairMatMod5.det = 0 := by
  rw [ramifiedPairMatMod5, Matrix.det_diagonal]
  decide
/-- **Sharpness Witness 2 (Ramified Pairing Non-Trivial Kodaira-Spencer Kernel)**. -/
theorem ramifiedKs_ker_nontrivial_mod_five :
    ∃ t : (Fin 2 → ZMod 5) ⊗[ZMod 5] (Fin 2 → ZMod 5), t ≠ 0 ∧
      degenerateKsLin ramifiedPairMatMod5 (1 : Matrix (Fin 2) (Fin 2) (ZMod 5)) t = 0 := by
  refine ⟨Pi.single (0 : Fin 2) (1 : ZMod 5) ⊗ₜ[ZMod 5] Pi.single (0 : Fin 2) (1 : ZMod 5), ?_, ?_⟩
  · intro hzero
    have hmat := congrArg (unitaryKsEquiv (ZMod 5) 2 2) hzero
    rw [map_zero, unitaryKsEquiv_single_tmul_single] at hmat
    have h00 : (1 : ZMod 5) = 0 := by
      simpa [Matrix.single_apply] using congrFun (congrFun hmat (0 : Fin 2)) (0 : Fin 2)
    exact (by decide : (1 : ZMod 5) ≠ 0) h00
  · rw [degenerateKsLin_tmul]
    decide
/-- **Sharpness Witness 3 (Non-PEL-Compatible Diagonal Higgs Pair Violates Skew-Adjointness)**. -/
theorem diagHiggs22_polarDefect_nonzero :
    ∃ (uPos : Fin 2 → ℤ) (uNeg : Fin 2 → ℤ),
      pelPolarDefect unipotentPairing22 diagHiggs22 uPos uNeg = 2 ∧
        pelPolarDefect unipotentPairing22 diagHiggs22 uPos uNeg ≠ 0 := by
  have heval : pelPolarDefect unipotentPairing22 diagHiggs22
      (Pi.single 0 1) (Pi.single 0 1) = 2 := by decide
  exact ⟨Pi.single 0 1, Pi.single 0 1, heval, by omega⟩
/-- **Sharpness Witness 4 (Prime-`p` Degree-`p` Isogeny Pullback Vanishes Modulo `p`)**. -/
theorem degFiveIsogeny_ksPullback_zero_mod_five :
    isogenyKsPullback degFiveIsogenyMod5 = 0 ∧ ∃ M : Matrix (Fin 2) (Fin 2) (ZMod 5),
      M ≠ 0 ∧ isogenyKsPullback degFiveIsogenyMod5 M = 0 := by
  have hzero : isogenyKsPullback degFiveIsogenyMod5 = 0 := LinearMap.ext fun M ↦ by
    have h5 : (5 : ZMod 5) = 0 := by decide
    simp [isogenyKsPullback_apply, degFiveIsogenyMod5, h5]
  refine ⟨hzero, Matrix.single (0 : Fin 2) (0 : Fin 2) 1, ?_, ?_⟩
  · intro hm
    have h00 : (1 : ZMod 5) = 0 := by
      simpa [Matrix.single_apply] using congrFun (congrFun hm (0 : Fin 2)) (0 : Fin 2)
    exact (by decide : (1 : ZMod 5) ≠ 0) h00
  · rw [hzero, LinearMap.zero_apply]

end NumberTheory.ShimuraVarieties.KodairaUnitaryKs
