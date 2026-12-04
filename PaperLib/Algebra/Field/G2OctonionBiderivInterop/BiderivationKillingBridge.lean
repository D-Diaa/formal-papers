module

public import PaperLib.Algebra.Lie.Biderivation.KillingVanishing
public import PaperLib.Algebra.Octonion.CompactG2
public import TauCeti.Algebra.Lie.G2.ShortRoot.AdmissibleLattice

import PaperLib.Algebra.Lie.SpecialLinear.KillingForm
import Mathlib.Algebra.Lie.Abelian
import Mathlib.Algebra.Lie.IdealOperations
import Mathlib.Algebra.Lie.Solvable
import Mathlib.Algebra.Lie.Killing
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.LinearAlgebra.BilinearForm.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Lie.Killing.Basic
import TauCeti.Algebra.Lie.Killing.Perfect
import TauCeti.Algebra.Lie.Sl2.Basic

/-!
# Compact $G_2$ Quaternion Derivations, Short-Root Trace Forms, and Symmetric Biderivation Vanishing

This module bridges three independent algebraic structures:

1. **Seven-dimensional $G_2$ short-root trace geometry**
   (`TauCeti.Algebra.Lie.G2.ShortRoot.AdmissibleLattice`): we construct the invariant symmetric
   trace bilinear form `shortRootTraceForm` on the Serre Lie algebra
   `Matrix.ToLieAlgebra ℚ CartanMatrix.G₂`, evaluate its exact Cartan Gram matrix
   `![![12, -6], ![-6, 4]]` (determinant `12 ≠ 0`) and root Gram matrix `![![6, 0], ![0, 2]]`,
   and prove exact Dynkin-index proportionality (`3/2` for the short simple root and `1/2` for
   the long simple root) against the Killing form of `SpecialLinear.sl (Fin 2) ℚ`.
2. **Compact $\mathfrak{so}(3)$ Lie subalgebra of inner quaternion derivations**
   (`PaperLib.Algebra.Octonion.CompactG2`): we realize the three normalized inner derivations
   `quatImagDeriv j : x ↦ 2⁻¹ • (ρ_j * x - x * ρ_j)` of `ℍ[ℝ]` as a 3-dimensional Lie
   subalgebra `quatImagBasis_derivation_lieSubalgebra` of `Module.End ℝ ℍ[ℝ]`, prove its cyclic
   $\mathfrak{so}(3)$ brackets, Casimir identity via `Quaternion.sum_quatImagBasis_mul_mul` and
   `Quaternion.sum_quatBasis_mul_mul_star`, negative-definite Killing form
   `κ(D_i, D_j) = -2 δ_{ij}`, `LieAlgebra.IsKilling`, and conjugation compatibility with
   `TauCeti.DivisionOctonionReal.quatEmbed` and `TauCeti.DivisionOctonionReal.frameEquiv`.
3. **Symmetric biderivation radical-center bounds, commutator projections, and abelian
   equivalences** (`PaperLib.Algebra.Lie.Biderivation.KillingVanishing`): we prove the
   structural bound `symmBiderivation_radical_center_bound` for reductive Lie algebras in
   characteristic zero (yielding vanishing of symmetric biderivations, $A_{BD}$-structures, and
   CPA-structures on `quatImagBasis_derivation_lieSubalgebra`), establish explicit
   `LieModule.commutatorProj` compatibility `commutatorProj_rationalSerre_compat` on the
   non-orphan wrapper `ShortRootModule (i : Fin 2)`, and construct the canonical equivalence
   `abelianLie_ofLinearEquiv_bideriv` together with semidirect-product radical containment and a
   concrete perfect semidirect-product witness over `ShortRootModule 0`.

All results are proved under standard Lean axioms.

## Main declarations

- `Algebra.G2PrimeChevalleyInterop.shortRootCartan_trace_killing`: exact Cartan trace Gram matrix
  `![![12, -6], ![-6, 4]]` of the 7-dimensional rational $G_2$ short-root representation.
- `Algebra.G2PrimeChevalleyInterop.quatImagBasis_derivation_lieSubalgebra`: the 3-dimensional
  $\mathfrak{so}(3)$ Lie subalgebra of inner derivations of `ℍ[ℝ]`.
- `Algebra.G2PrimeChevalleyInterop.symmBiderivation_radical_center_bound`: central-radical bound
  and derived-series vanishing for symmetric Lie biderivations.
- `Algebra.G2PrimeChevalleyInterop.commutatorProj_rationalSerre_compat`: explicit coordinate
  formula and `rationalSerreRepresentation` equivariance for `LieModule.commutatorProj` (via
  `isKilling_sl_finTwo_rat`).
- `Algebra.G2PrimeChevalleyInterop.abelianLie_ofLinearEquiv_bideriv`: canonical linear equivalence
  between bilinear maps on `M` and Lie biderivations on `AbelianLie M`.
-/

public section

open scoped Matrix Quaternion

namespace Algebra.G2PrimeChevalleyInterop

open LieAlgebra LieBiderivation TauCeti.G2ShortRoot

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### 1. Short-root trace form, Cartan Gram matrix, and $\mathfrak{sl}_2$ Dynkin indices -/

section ShortRootTraceKilling

/-- The simple-root $\mathfrak{sl}_2$-embedding into the rational Serre Lie algebra of type $G_2$,
sending `(e, f, h)` to `(serreE, serreF, serreH)`. -/
noncomputable def serreSl2Hom (i : Fin 2) :
    SpecialLinear.sl (Fin 2) ℚ →ₗ⁅ℚ⁆ Matrix.ToLieAlgebra ℚ CartanMatrix.G₂ :=
  TauCeti.lieHomOfSl2Basis (TauCeti.slFinTwoBasis ℚ)
    (TauCeti.lie_slFinTwoBasis_zero_one ℚ)
    (TauCeti.lie_slFinTwoBasis_two_zero ℚ)
    (TauCeti.lie_slFinTwoBasis_two_one ℚ)
    (TauCeti.serreE ℚ CartanMatrix.G₂ i)
    (TauCeti.serreF ℚ CartanMatrix.G₂ i)
    (TauCeti.serreH ℚ CartanMatrix.G₂ i)
    (TauCeti.lie_serreE_serreF_self ℚ CartanMatrix.G₂ i)
    (by
      rw [TauCeti.lie_serreH_serreE]
      have hii : CartanMatrix.G₂ i i = 2 := by fin_cases i <;> rfl
      rw [hii]
      change (2 : ℤ) • TauCeti.serreE ℚ CartanMatrix.G₂ i =
        (2 : ℚ) • TauCeti.serreE ℚ CartanMatrix.G₂ i
      rw [← Int.cast_smul_eq_zsmul ℚ (2 : ℤ), Int.cast_ofNat])
    (by
      rw [TauCeti.lie_serreH_serreF]
      have hii : CartanMatrix.G₂ i i = 2 := by fin_cases i <;> rfl
      rw [hii]
      change -((2 : ℤ) • TauCeti.serreF ℚ CartanMatrix.G₂ i) =
        -((2 : ℚ) • TauCeti.serreF ℚ CartanMatrix.G₂ i)
      rw [← Int.cast_smul_eq_zsmul ℚ (2 : ℤ), Int.cast_ofNat])

/-- `serreSl2Hom i` maps the standard raising generator of $\mathfrak{sl}_2(\mathbb{Q})$ to
`serreE ℚ CartanMatrix.G₂ i`. -/
@[simp, grind =]
theorem serreSl2Hom_single_zero_one (i : Fin 2) :
    serreSl2Hom i (SpecialLinear.single 0 1 zero_ne_one 1) =
      TauCeti.serreE ℚ CartanMatrix.G₂ i := by
  rw [← TauCeti.slFinTwoBasis_zero ℚ]
  exact TauCeti.lieHomOfSl2Basis_apply _ _ _ _ _ _ _ _ _ _ 0

/-- `serreSl2Hom i` maps the standard lowering generator of $\mathfrak{sl}_2(\mathbb{Q})$ to
`serreF ℚ CartanMatrix.G₂ i`. -/
@[simp, grind =]
theorem serreSl2Hom_single_one_zero (i : Fin 2) :
    serreSl2Hom i (SpecialLinear.single 1 0 one_ne_zero 1) =
      TauCeti.serreF ℚ CartanMatrix.G₂ i := by
  rw [← TauCeti.slFinTwoBasis_one ℚ]
  exact TauCeti.lieHomOfSl2Basis_apply _ _ _ _ _ _ _ _ _ _ 1

/-- `serreSl2Hom i` maps the standard Cartan generator of $\mathfrak{sl}_2(\mathbb{Q})$ to
`serreH ℚ CartanMatrix.G₂ i`. -/
@[simp, grind =]
theorem serreSl2Hom_singleSubSingle (i : Fin 2) :
    serreSl2Hom i (SpecialLinear.singleSubSingle 0 1 1) =
      TauCeti.serreH ℚ CartanMatrix.G₂ i := by
  rw [← TauCeti.slFinTwoBasis_two ℚ]
  exact TauCeti.lieHomOfSl2Basis_apply _ _ _ _ _ _ _ _ _ _ 2

/-- The restriction of `rationalSerreRepresentation` to the `i`-th simple-root
$\mathfrak{sl}_2(\mathbb{Q})$ subalgebra. -/
noncomputable def shortRootSl2Hom (i : Fin 2) :
    SpecialLinear.sl (Fin 2) ℚ →ₗ⁅ℚ⁆ Matrix (Fin 7) (Fin 7) ℚ :=
  rationalSerreRepresentation.comp (serreSl2Hom i)

/-- Definitional factorization of `shortRootSl2Hom i` through `rationalSerreRepresentation`. -/
theorem shortRootSl2Hom_def (i : Fin 2) :
    shortRootSl2Hom i = rationalSerreRepresentation.comp (serreSl2Hom i) := by rfl

/-- Pointwise evaluation of `shortRootSl2Hom i`. -/
@[simp, grind =]
theorem shortRootSl2Hom_apply (i : Fin 2) (x : SpecialLinear.sl (Fin 2) ℚ) :
    shortRootSl2Hom i x = rationalSerreRepresentation (serreSl2Hom i x) := by rfl

/-- `shortRootSl2Hom i` maps the standard raising matrix to `raisingMatrixRat i`. -/
@[grind =]
theorem shortRootSl2Hom_single_zero_one (i : Fin 2) :
    shortRootSl2Hom i (SpecialLinear.single 0 1 zero_ne_one 1) = raisingMatrixRat i := by
  rw [shortRootSl2Hom_apply, serreSl2Hom_single_zero_one, rationalSerreRepresentation_serreE]

/-- `shortRootSl2Hom i` maps the standard lowering matrix to `loweringMatrixRat i`. -/
@[grind =]
theorem shortRootSl2Hom_single_one_zero (i : Fin 2) :
    shortRootSl2Hom i (SpecialLinear.single 1 0 one_ne_zero 1) = loweringMatrixRat i := by
  rw [shortRootSl2Hom_apply, serreSl2Hom_single_one_zero, rationalSerreRepresentation_serreF]

/-- `shortRootSl2Hom i` maps the standard Cartan matrix to `cartanMatrixRat i`. -/
@[grind =]
theorem shortRootSl2Hom_singleSubSingle (i : Fin 2) :
    shortRootSl2Hom i (SpecialLinear.singleSubSingle 0 1 1) = cartanMatrixRat i := by
  rw [shortRootSl2Hom_apply, serreSl2Hom_singleSubSingle, rationalSerreRepresentation_serreH]

/-- The 7-dimensional short-root trace bilinear form on `Matrix.ToLieAlgebra ℚ CartanMatrix.G₂`. -/
noncomputable def shortRootTraceForm :
    LinearMap.BilinForm ℚ (Matrix.ToLieAlgebra ℚ CartanMatrix.G₂) :=
  LinearMap.mk₂ ℚ
    (fun x y ↦ Matrix.trace (rationalSerreRepresentation x * rationalSerreRepresentation y))
    (fun _ _ _ ↦ by rw [map_add, add_mul, Matrix.trace_add])
    (fun _ _ _ ↦ by rw [map_smul, smul_mul_assoc, Matrix.trace_smul, smul_eq_mul])
    (fun _ _ _ ↦ by rw [map_add, mul_add, Matrix.trace_add])
    (fun _ _ _ ↦ by rw [map_smul, mul_smul_comm, Matrix.trace_smul, smul_eq_mul])

/-- Pointwise evaluation of `shortRootTraceForm`. -/
@[simp, grind =]
theorem shortRootTraceForm_apply (x y : Matrix.ToLieAlgebra ℚ CartanMatrix.G₂) :
    shortRootTraceForm x y =
      Matrix.trace (rationalSerreRepresentation x * rationalSerreRepresentation y) := by rfl

/-- `shortRootTraceForm` is symmetric. -/
theorem shortRootTraceForm_symm (x y : Matrix.ToLieAlgebra ℚ CartanMatrix.G₂) :
    shortRootTraceForm x y = shortRootTraceForm y x := by
  simpa only [shortRootTraceForm_apply] using
    Matrix.trace_mul_comm (rationalSerreRepresentation x) (rationalSerreRepresentation y)

/-- `shortRootTraceForm` is invariant under the Lie bracket: `B([x, y], z) = B(x, [y, z])`. -/
theorem shortRootTraceForm_invariant (x y z : Matrix.ToLieAlgebra ℚ CartanMatrix.G₂) :
    shortRootTraceForm ⁅x, y⁆ z = shortRootTraceForm x ⁅y, z⁆ := by
  simp only [shortRootTraceForm_apply, LieHom.map_lie, LieRing.of_associative_ring_bracket,
    sub_mul, mul_sub, Matrix.trace_sub, Matrix.mul_assoc]
  have h1 : Matrix.trace (rationalSerreRepresentation y *
      (rationalSerreRepresentation x * rationalSerreRepresentation z)) =
      Matrix.trace (rationalSerreRepresentation x *
        (rationalSerreRepresentation z * rationalSerreRepresentation y)) := by
    rw [Matrix.trace_mul_comm, Matrix.mul_assoc]
  rw [h1]

/-- Exact Cartan trace Gram matrix of the 7-dimensional rational $G_2$ short-root representation:
`tr(H_i H_j) = ![![12, -6], ![-6, 4]] i j`. -/
theorem shortRootCartan_trace_killing (i j : Fin 2) :
    Matrix.trace (cartanMatrixRat i * cartanMatrixRat j) =
      ![![(12 : ℚ), -6], ![-6, 4]] i j := by
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.trace, Matrix.diag, Fin.sum_univ_seven, Matrix.mul_apply,
      cartanMatrixRat_apply, weight_apply] <;> norm_num

/-- Evaluation of `shortRootTraceForm` on the two Serre Cartan generators. -/
@[grind =]
theorem shortRootTraceForm_serreH (i j : Fin 2) :
    shortRootTraceForm (TauCeti.serreH ℚ CartanMatrix.G₂ i)
      (TauCeti.serreH ℚ CartanMatrix.G₂ j) =
      ![![(12 : ℚ), -6], ![-6, 4]] i j := by
  rw [shortRootTraceForm_apply, rationalSerreRepresentation_serreH,
    rationalSerreRepresentation_serreH, shortRootCartan_trace_killing]

/-- Exact raising/lowering trace Gram matrix of the 7-dimensional rational $G_2$ short-root
representation: `tr(E_i F_j) = ![![6, 0], ![0, 2]] i j`. -/
theorem shortRootRoot_trace_gram (i j : Fin 2) :
    Matrix.trace (raisingMatrixRat i * loweringMatrixRat j) =
      ![![(6 : ℚ), 0], ![0, 2]] i j := by
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.trace, Matrix.diag, Fin.sum_univ_seven, Matrix.mul_apply,
      raisingMatrixRat_apply, loweringMatrixRat_apply, raisingMatrix_apply, loweringMatrix_apply,
      raisingCoefficient_apply, loweringCoefficient_apply] <;> norm_num

/-- Nondegeneracy and determinant `12 ≠ 0` of the Cartan trace Gram matrix
`![![12, -6], ![-6, 4]]` on `Fin 2 → ℚ`. -/
theorem shortRootCartanGram_det_and_nondegenerate :
    (∀ v : Fin 2 → ℚ,
      (∀ w : Fin 2 → ℚ,
        ∑ i : Fin 2, ∑ j : Fin 2, v i * (![![(12 : ℚ), -6], ![-6, 4]] i j) * w j = 0) →
      v = 0) ∧
    (∀ u : Fin 2 → ℚ, Matrix.mulVec ![![(12 : ℚ), -6], ![-6, 4]] u = 0 → u = 0) ∧
    Matrix.det (!![12, -6; -6, 4] : Matrix (Fin 2) (Fin 2) ℚ) = 12 := by
  refine ⟨fun v hv ↦ ?_, fun u hu ↦ ?_, ?_⟩
  · have h0 := hv ![1, 0]; have h1 := hv ![0, 1]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      mul_one, mul_zero, add_zero, zero_add] at h0 h1
    ext k; fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Pi.zero_apply] <;> linarith
  · have h0 := congr_fun hu 0; have h1 := congr_fun hu 1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Pi.zero_apply] at h0 h1
    ext k; fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Pi.zero_apply] <;> linarith
  · rw [Matrix.det_fin_two]
    norm_num

private theorem trace_offdiag_zero (i : Fin 2) :
    Matrix.trace (raisingMatrixRat i * raisingMatrixRat i) = 0 ∧
    Matrix.trace (loweringMatrixRat i * loweringMatrixRat i) = 0 ∧
    Matrix.trace (cartanMatrixRat i * raisingMatrixRat i) = 0 ∧
    Matrix.trace (cartanMatrixRat i * loweringMatrixRat i) = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · fin_cases i <;>
      simp [Matrix.trace, Matrix.diag, Fin.sum_univ_seven, Matrix.mul_apply,
        cartanMatrixRat_apply, raisingMatrixRat_apply, loweringMatrixRat_apply,
        raisingMatrix_apply, loweringMatrix_apply, raisingCoefficient_apply,
        loweringCoefficient_apply, weight_apply]

private theorem killingForm_sl_basis_eval (a b : Fin 3) :
    killingForm ℚ (SpecialLinear.sl (Fin 2) ℚ)
      (TauCeti.slFinTwoBasis ℚ a) (TauCeti.slFinTwoBasis ℚ b) =
      ![![(0 : ℚ), 4, 0], ![4, 0, 0], ![0, 0, 8]] a b := by
  have h01 : ((SpecialLinear.single (0 : Fin 2) 1 zero_ne_one (1 : ℚ) :
      SpecialLinear.sl (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) = Matrix.single 0 1 1 := rfl
  have h10 : ((SpecialLinear.single (1 : Fin 2) 0 one_ne_zero (1 : ℚ) :
      SpecialLinear.sl (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) = Matrix.single 1 0 1 := rfl
  have h00 : ((SpecialLinear.singleSubSingle (0 : Fin 2) 1 (1 : ℚ) :
      SpecialLinear.sl (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) =
      Matrix.single 0 0 1 - Matrix.single 1 1 1 := rfl
  fin_cases a <;> fin_cases b <;> dsimp <;>
    simp only [TauCeti.slFinTwoBasis_zero, TauCeti.slFinTwoBasis_one, TauCeti.slFinTwoBasis_two,
      SpecialLinear.killingForm_sl_right_single, SpecialLinear.killingForm_sl_right_singleSubSingle,
      Fintype.card_fin, Nat.cast_ofNat, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, h01, h10, h00, Matrix.sub_apply, Matrix.single_apply] <;>
    norm_num

/-- Exact Dynkin-index proportionality between the 7-dimensional short-root trace form restricted
to each simple-root $\mathfrak{sl}_2(\mathbb{Q})$ triple and the Killing form of
$\mathfrak{sl}_2(\mathbb{Q})$: Dynkin index `3 / 2` on the short root (`i = 0`) and `1 / 2` on
the long root (`i = 1`). -/
theorem shortRootSl2Hom_trace_eq_dynkinIndex_mul_killingForm (i : Fin 2)
    (x y : SpecialLinear.sl (Fin 2) ℚ) :
    Matrix.trace (shortRootSl2Hom i x * shortRootSl2Hom i y) =
      (![(3 / 2 : ℚ), (1 / 2 : ℚ)] i) * killingForm ℚ (SpecialLinear.sl (Fin 2) ℚ) x y := by
  let B := TauCeti.slFinTwoBasis ℚ
  have hbasis (a b : Fin 3) :
      Matrix.trace (shortRootSl2Hom i (B a) * shortRootSl2Hom i (B b)) =
        (![(3 / 2 : ℚ), (1 / 2 : ℚ)] i) *
          killingForm ℚ (SpecialLinear.sl (Fin 2) ℚ) (B a) (B b) := by
    rw [killingForm_sl_basis_eval]
    obtain ⟨hee, hff, hhe, hhf⟩ := trace_offdiag_zero i
    have hfl : Matrix.trace (loweringMatrixRat i * raisingMatrixRat i) =
        Matrix.trace (raisingMatrixRat i * loweringMatrixRat i) := Matrix.trace_mul_comm _ _
    have hre : Matrix.trace (raisingMatrixRat i * cartanMatrixRat i) =
        Matrix.trace (cartanMatrixRat i * raisingMatrixRat i) := Matrix.trace_mul_comm _ _
    have hle : Matrix.trace (loweringMatrixRat i * cartanMatrixRat i) =
        Matrix.trace (cartanMatrixRat i * loweringMatrixRat i) := Matrix.trace_mul_comm _ _
    fin_cases a <;> fin_cases b <;> dsimp <;>
      simp only [B, TauCeti.slFinTwoBasis_zero, TauCeti.slFinTwoBasis_one,
        TauCeti.slFinTwoBasis_two, shortRootSl2Hom_single_zero_one,
        shortRootSl2Hom_single_one_zero, shortRootSl2Hom_singleSubSingle, hfl, hre, hle, hee, hff,
        hhe, hhf, shortRootRoot_trace_gram, shortRootCartan_trace_killing] <;>
      fin_cases i <;> norm_num
  have hx : x = ∑ a : Fin 3, B.repr x a • B a := (B.sum_repr x).symm
  have hy : y = ∑ b : Fin 3, B.repr y b • B b := (B.sum_repr y).symm
  conv_lhs => rw [hx, hy]
  conv_rhs => rw [hx, hy]
  simp only [map_sum, map_smul, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
    Matrix.trace_sum, Matrix.trace_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  rw [hbasis]; ring

end ShortRootTraceKilling

/-! ### 2. Compact $\mathfrak{so}(3)$ Lie subalgebra of inner quaternion derivations -/

section QuatImagDerivationSo3

/-- Normalized inner derivation `x ↦ 2⁻¹ • (ρ_j * x - x * ρ_j)` of `ℍ[ℝ]` along the `j`-th
standard imaginary quaternion unit `Quaternion.quatImagBasis j`. -/
noncomputable def quatImagDeriv (j : Fin 3) : Module.End ℝ ℍ[ℝ] where
  toFun r := (2⁻¹ : ℝ) • (Quaternion.quatImagBasis j * r - r * Quaternion.quatImagBasis j)
  map_add' _ _ := by rw [mul_add, add_mul, add_sub_add_comm, smul_add]
  map_smul' _ _ := by
    simp only [RingHom.id_apply, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, ← smul_sub]
    rw [smul_comm]

/-- Pointwise evaluation of `quatImagDeriv j`. -/
@[simp, grind =]
theorem quatImagDeriv_apply (j : Fin 3) (r : ℍ[ℝ]) :
    quatImagDeriv j r =
      (2⁻¹ : ℝ) • (Quaternion.quatImagBasis j * r - r * Quaternion.quatImagBasis j) := by rfl

/-- `quatImagDeriv j` satisfies the Leibniz derivation rule on `ℍ[ℝ]`. -/
theorem quatImagDeriv_mul (j : Fin 3) (r s : ℍ[ℝ]) :
    quatImagDeriv j (r * s) = quatImagDeriv j r * s + r * quatImagDeriv j s := by
  simp only [quatImagDeriv_apply, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, ← smul_add]
  congr 1; simp only [sub_mul, mul_sub, mul_assoc]; abel

/-- `quatImagDeriv j` annihilates real scalars `(a : ℍ[ℝ])`. -/
@[grind =]
theorem quatImagDeriv_coe (j : Fin 3) (a : ℝ) : quatImagDeriv j (a : ℍ[ℝ]) = 0 := by
  simp only [quatImagDeriv_apply, Quaternion.coe_mul_eq_smul, Quaternion.mul_coe_eq_smul,
    sub_self, smul_zero]

/-- Action of `quatImagDeriv` on the standard imaginary quaternion units `quatImagBasis`. -/
theorem quatImagDeriv_quatImagBasis (j k : Fin 3) :
    quatImagDeriv j (Quaternion.quatImagBasis k) =
      ![![0, Quaternion.quatImagBasis 2, -Quaternion.quatImagBasis 1],
        ![-Quaternion.quatImagBasis 2, 0, Quaternion.quatImagBasis 0],
        ![Quaternion.quatImagBasis 1, -Quaternion.quatImagBasis 0, 0]] j k := by
  fin_cases j <;> fin_cases k <;>
    ext <;> simp [quatImagDeriv_apply, Quaternion.quatImagBasis_def] <;> norm_num

/-- Cyclic $\mathfrak{so}(3)$ commutator `[D₀, D₁] = D₂` in `Module.End ℝ ℍ[ℝ]`. -/
theorem lie_quatImagDeriv_zero_one :
    ⁅quatImagDeriv 0, quatImagDeriv 1⁆ = quatImagDeriv 2 := by
  ext r <;>
    simp [LieRing.of_associative_ring_bracket, quatImagDeriv_apply,
      Quaternion.quatImagBasis_def] <;> ring

/-- Cyclic $\mathfrak{so}(3)$ commutator `[D₁, D₂] = D₀` in `Module.End ℝ ℍ[ℝ]`. -/
theorem lie_quatImagDeriv_one_two :
    ⁅quatImagDeriv 1, quatImagDeriv 2⁆ = quatImagDeriv 0 := by
  ext r <;>
    simp [LieRing.of_associative_ring_bracket, quatImagDeriv_apply,
      Quaternion.quatImagBasis_def] <;> ring

/-- Cyclic $\mathfrak{so}(3)$ commutator `[D₂, D₀] = D₁` in `Module.End ℝ ℍ[ℝ]`. -/
theorem lie_quatImagDeriv_two_zero :
    ⁅quatImagDeriv 2, quatImagDeriv 0⁆ = quatImagDeriv 1 := by
  ext r <;>
    simp [LieRing.of_associative_ring_bracket, quatImagDeriv_apply,
      Quaternion.quatImagBasis_def] <;> ring

private theorem quatImagBasis_mul_self (j : Fin 3) :
    Quaternion.quatImagBasis j * Quaternion.quatImagBasis j = -1 := by
  fin_cases j <;> (ext <;> simp [Quaternion.quatImagBasis_def])

/-- Casimir identity for the three inner quaternion derivations, proved via
`Quaternion.sum_quatImagBasis_mul_mul`:
`∑ j, D_j (D_j r) = (-2 : ℝ) • (r - (r.re : ℍ[ℝ]))`. -/
theorem sum_quatImagDeriv_sq (r : ℍ[ℝ]) :
    ∑ j : Fin 3, quatImagDeriv j (quatImagDeriv j r) =
      (-2 : ℝ) • (r - (r.re : ℍ[ℝ])) := by
  have hterm (j : Fin 3) :
      quatImagDeriv j (quatImagDeriv j r) =
        (-(2⁻¹ : ℝ)) • (r + Quaternion.quatImagBasis j * r * Quaternion.quatImagBasis j) := by
    have hq2 := quatImagBasis_mul_self j
    simp only [quatImagDeriv_apply, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, ← smul_sub,
      smul_smul, mul_sub, sub_mul, ← mul_assoc, hq2, neg_one_mul]
    rw [mul_assoc r (Quaternion.quatImagBasis j) (Quaternion.quatImagBasis j), hq2, mul_neg_one]
    ext <;> simp <;> ring
  simp_rw [hterm, ← Finset.smul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, Quaternion.sum_quatImagBasis_mul_mul]
  rw [← Nat.cast_smul_eq_nsmul ℝ 3 r, show (2 : ℍ[ℝ]) * star r = (2 : ℝ) • star r from by
    rw [← Quaternion.coe_mul_eq_smul]; norm_cast]
  ext <;> simp <;> ring

/-- Casimir identity rewritten via `Quaternion.sum_quatBasis_mul_mul_star`. -/
theorem sum_quatImagDeriv_sq_eq_quatBasis_sum (r : ℍ[ℝ]) :
    ∑ j : Fin 3, quatImagDeriv j (quatImagDeriv j r) =
      (-2 : ℝ) • r + (2⁻¹ : ℝ) •
        ∑ k : Fin 4, Quaternion.quatBasis k * r * star (Quaternion.quatBasis k) := by
  rw [sum_quatImagDeriv_sq, Quaternion.sum_quatBasis_mul_mul_star]
  ext <;> simp; ring

private theorem lie_quatImagDeriv_mem_span (i j : Fin 3) :
    ⁅quatImagDeriv i, quatImagDeriv j⁆ ∈ Submodule.span ℝ (Set.range quatImagDeriv) := by
  have hmem (k : Fin 3) : quatImagDeriv k ∈ Submodule.span ℝ (Set.range quatImagDeriv) :=
    Submodule.subset_span ⟨k, rfl⟩
  fin_cases i <;> fin_cases j <;> dsimp
  · simp
  · rw [lie_quatImagDeriv_zero_one]; exact hmem 2
  · rw [← lie_skew, lie_quatImagDeriv_two_zero]; exact neg_mem (hmem 1)
  · rw [← lie_skew, lie_quatImagDeriv_zero_one]; exact neg_mem (hmem 2)
  · simp
  · rw [lie_quatImagDeriv_one_two]; exact hmem 0
  · rw [lie_quatImagDeriv_two_zero]; exact hmem 1
  · rw [← lie_skew, lie_quatImagDeriv_one_two]; exact neg_mem (hmem 0)
  · simp

/-- The 3-dimensional $\mathfrak{so}(3)$ Lie subalgebra of `Module.End ℝ ℍ[ℝ]` spanned by the
normalized inner derivations `quatImagDeriv j` (`j : Fin 3`). -/
@[nolint defsWithUnderscore]
noncomputable def quatImagBasis_derivation_lieSubalgebra : LieSubalgebra ℝ (Module.End ℝ ℍ[ℝ]) :=
  { Submodule.span ℝ (Set.range quatImagDeriv) with
    lie_mem' := by
      intro x y hx hy
      refine Submodule.span_induction (p := fun a _ ↦ ⁅a, y⁆ ∈
        Submodule.span ℝ (Set.range quatImagDeriv)) ?_ ?_ ?_ ?_ hx
      · rintro _ ⟨i, rfl⟩
        refine Submodule.span_induction (p := fun b _ ↦ ⁅quatImagDeriv i, b⁆ ∈
          Submodule.span ℝ (Set.range quatImagDeriv)) ?_ ?_ ?_ ?_ hy
        · rintro _ ⟨j, rfl⟩; exact lie_quatImagDeriv_mem_span i j
        · simp
        · intro _ _ _ _ hb₁ hb₂; rw [lie_add]; exact add_mem hb₁ hb₂
        · intro c _ _ hb; rw [lie_smul]; exact Submodule.smul_mem _ c hb
      · simp
      · intro _ _ _ _ ha₁ ha₂; rw [add_lie]; exact add_mem ha₁ ha₂
      · intro c _ _ ha; rw [smul_lie]; exact Submodule.smul_mem _ c ha }

/-- Membership characterization for `quatImagBasis_derivation_lieSubalgebra`. -/
@[simp, grind =]
theorem mem_quatImagBasis_derivation_lieSubalgebra_iff {D : Module.End ℝ ℍ[ℝ]} :
    D ∈ quatImagBasis_derivation_lieSubalgebra ↔
      D ∈ Submodule.span ℝ (Set.range quatImagDeriv) := by rfl

/-- The `j`-th generator `quatImagDeriv j` viewed in `quatImagBasis_derivation_lieSubalgebra`. -/
noncomputable def quatImagDerivGen (j : Fin 3) : quatImagBasis_derivation_lieSubalgebra :=
  ⟨quatImagDeriv j, Submodule.subset_span ⟨j, rfl⟩⟩

/-- Coercion of `quatImagDerivGen j` back to `Module.End ℝ ℍ[ℝ]`. -/
@[simp, grind =]
theorem coe_quatImagDerivGen (j : Fin 3) :
    (quatImagDerivGen j : Module.End ℝ ℍ[ℝ]) = quatImagDeriv j := by rfl

/-- Cyclic bracket `[e₀, e₁] = e₂` inside `quatImagBasis_derivation_lieSubalgebra`. -/
@[simp, grind =]
theorem lie_quatImagDerivGen_zero_one :
    ⁅quatImagDerivGen 0, quatImagDerivGen 1⁆ = quatImagDerivGen 2 :=
  Subtype.ext lie_quatImagDeriv_zero_one

/-- Cyclic bracket `[e₁, e₂] = e₀` inside `quatImagBasis_derivation_lieSubalgebra`. -/
@[simp, grind =]
theorem lie_quatImagDerivGen_one_two :
    ⁅quatImagDerivGen 1, quatImagDerivGen 2⁆ = quatImagDerivGen 0 :=
  Subtype.ext lie_quatImagDeriv_one_two

/-- Cyclic bracket `[e₂, e₀] = e₁` inside `quatImagBasis_derivation_lieSubalgebra`. -/
@[simp, grind =]
theorem lie_quatImagDerivGen_two_zero :
    ⁅quatImagDerivGen 2, quatImagDerivGen 0⁆ = quatImagDerivGen 1 :=
  Subtype.ext lie_quatImagDeriv_two_zero

/-- Every element of `quatImagBasis_derivation_lieSubalgebra` is a derivation of `ℍ[ℝ]`. -/
theorem quatImagBasis_derivation_leibniz (D : quatImagBasis_derivation_lieSubalgebra) (r s : ℍ[ℝ]) :
    (D : Module.End ℝ ℍ[ℝ]) (r * s) =
      (D : Module.End ℝ ℍ[ℝ]) r * s + r * (D : Module.End ℝ ℍ[ℝ]) s := by
  refine Submodule.span_induction
    (p := fun f _ ↦ f (r * s) = f r * s + r * f s) ?_ ?_ ?_ ?_ D.2
  · rintro _ ⟨j, rfl⟩; exact quatImagDeriv_mul j r s
  · simp
  · intro _ _ _ _ hf hg; simp only [LinearMap.add_apply, hf, hg, add_mul, mul_add]; abel
  · intro _ _ _ hf
    simp only [LinearMap.smul_apply, hf, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_add]

/-- Every element of `quatImagBasis_derivation_lieSubalgebra` annihilates the real-part projection
sum `∑ k, quatBasis k * r * star (quatBasis k)`. -/
theorem quatImagBasis_derivation_apply_sum_quatBasis (D : quatImagBasis_derivation_lieSubalgebra)
    (r : ℍ[ℝ]) :
    (D : Module.End ℝ ℍ[ℝ])
      (∑ k : Fin 4, Quaternion.quatBasis k * r * star (Quaternion.quatBasis k)) = 0 := by
  rw [Quaternion.sum_quatBasis_mul_mul_star]
  refine Submodule.span_induction (p := fun f _ ↦ f ((4 * r.re : ℝ) : ℍ[ℝ]) = 0) ?_ ?_ ?_ ?_ D.2
  · rintro _ ⟨j, rfl⟩; exact quatImagDeriv_coe j (4 * r.re)
  · simp
  · intro _ _ _ _ hf hg; simp only [LinearMap.add_apply, hf, hg, add_zero]
  · intro _ _ _ hf; simp only [LinearMap.smul_apply, hf, smul_zero]

private theorem linearIndependent_quatImagDerivGen : LinearIndependent ℝ quatImagDerivGen := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hcoe : (∑ j : Fin 3, c j • quatImagDeriv j) = 0 := by
    simpa [Fin.sum_univ_three] using congr_arg Subtype.val hc
  have h0 : (∑ j : Fin 3, c j • quatImagDeriv j) (Quaternion.quatImagBasis 0) = 0 := by
    rw [hcoe]; rfl
  have h1 : (∑ j : Fin 3, c j • quatImagDeriv j) (Quaternion.quatImagBasis 1) = 0 := by
    rw [hcoe]; rfl
  simp only [Fin.sum_univ_three, LinearMap.add_apply, LinearMap.smul_apply,
    quatImagDeriv_quatImagBasis, Matrix.cons_val_zero, Matrix.cons_val_one,
    smul_zero, zero_add, add_zero, smul_neg] at h0 h1
  have hc1 : c 1 = 0 := by
    have h : -c 1 = 0 := by
      simpa [Quaternion.quatImagBasis_def] using congr_arg QuaternionAlgebra.imK h0
    linarith
  have hc2 : c 2 = 0 := by
    have h := congr_arg QuaternionAlgebra.imJ h0
    simpa [Quaternion.quatImagBasis_def] using h
  have hc0 : c 0 = 0 := by
    have h := congr_arg QuaternionAlgebra.imK h1
    simpa [Quaternion.quatImagBasis_def] using h
  intro j; fin_cases j <;> assumption

private theorem span_quatImagDerivGen_eq_top :
    Submodule.span ℝ (Set.range quatImagDerivGen) = ⊤ := by
  rw [Submodule.eq_top_iff']
  intro D
  refine Submodule.span_induction
    (p := fun f hf ↦ (⟨f, hf⟩ : quatImagBasis_derivation_lieSubalgebra) ∈
      Submodule.span ℝ (Set.range quatImagDerivGen)) ?_ ?_ ?_ ?_ D.2
  · rintro _ ⟨j, rfl⟩; exact Submodule.subset_span ⟨j, rfl⟩
  · exact Submodule.zero_mem _
  · intro _ _ _ _ h1 h2; exact Submodule.add_mem _ h1 h2
  · intro c _ _ h1; exact Submodule.smul_mem _ c h1

/-- Canonical 3-element `ℝ`-basis `(D₀, D₁, D₂)` of `quatImagBasis_derivation_lieSubalgebra`. -/
noncomputable def quatImagDerivBasis :
    Module.Basis (Fin 3) ℝ quatImagBasis_derivation_lieSubalgebra :=
  Module.Basis.mk linearIndependent_quatImagDerivGen (by rw [span_quatImagDerivGen_eq_top])

/-- Evaluation of `quatImagDerivBasis` at `j : Fin 3`. -/
@[simp, grind =]
theorem quatImagDerivBasis_apply (j : Fin 3) : quatImagDerivBasis j = quatImagDerivGen j := by
  simp [quatImagDerivBasis]

/-- `quatImagBasis_derivation_lieSubalgebra` is 3-dimensional over `ℝ`. -/
theorem finrank_quatImagBasis_derivation_lieSubalgebra :
    Module.finrank ℝ quatImagBasis_derivation_lieSubalgebra = 3 := by
  rw [Module.finrank_eq_card_basis quatImagDerivBasis, Fintype.card_fin]

/-- `quatImagBasis_derivation_lieSubalgebra` is finite-dimensional over `ℝ`. -/
theorem finiteDimensional_quatImagBasis_derivation_lieSubalgebra :
    FiniteDimensional ℝ quatImagBasis_derivation_lieSubalgebra :=
  Module.Finite.of_basis quatImagDerivBasis

private lemma lie_quatImagDerivGen_zero_two :
    ⁅quatImagDerivGen 0, quatImagDerivGen 2⁆ = -quatImagDerivGen 1 := by
  rw [← lie_skew, lie_quatImagDerivGen_two_zero]

private lemma lie_quatImagDerivGen_one_zero :
    ⁅quatImagDerivGen 1, quatImagDerivGen 0⁆ = -quatImagDerivGen 2 := by
  rw [← lie_skew, lie_quatImagDerivGen_zero_one]

private lemma lie_quatImagDerivGen_two_one :
    ⁅quatImagDerivGen 2, quatImagDerivGen 1⁆ = -quatImagDerivGen 0 := by
  rw [← lie_skew, lie_quatImagDerivGen_one_two]

/-- Exact Killing form on the basis generators of `quatImagBasis_derivation_lieSubalgebra`:
`κ(D_i, D_j) = -2 δ_{ij}`. -/
theorem killingForm_quatImagDerivGen (i j : Fin 3) :
    killingForm ℝ quatImagBasis_derivation_lieSubalgebra
      (quatImagDerivGen i) (quatImagDerivGen j) = if i = j then -2 else 0 := by
  have : FiniteDimensional ℝ quatImagBasis_derivation_lieSubalgebra :=
    finiteDimensional_quatImagBasis_derivation_lieSubalgebra
  rw [killingForm_apply_apply, LinearMap.trace_eq_matrix_trace ℝ quatImagDerivBasis]
  simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply, LinearMap.comp_apply,
    quatImagDerivBasis_apply, LieAlgebra.ad_apply]
  fin_cases i <;> fin_cases j <;> dsimp <;>
    simp [Fin.sum_univ_three, lie_quatImagDerivGen_zero_two, lie_quatImagDerivGen_one_zero,
      lie_quatImagDerivGen_two_one] <;>
    simp [← quatImagDerivBasis_apply] <;>
    norm_num

/-- Explicit coordinate formula for the Killing form on `quatImagBasis_derivation_lieSubalgebra`:
`κ(x, y) = -2 ∑ i, x_i y_i`. -/
theorem killingForm_quatImagBasis_derivation_apply
    (x y : quatImagBasis_derivation_lieSubalgebra) :
    killingForm ℝ quatImagBasis_derivation_lieSubalgebra x y =
      -2 * ∑ i : Fin 3, quatImagDerivBasis.repr x i * quatImagDerivBasis.repr y i := by
  have hx : x = ∑ i : Fin 3, quatImagDerivBasis.repr x i • quatImagDerivGen i := by
    simpa [quatImagDerivBasis_apply] using (quatImagDerivBasis.sum_repr x).symm
  have hy : y = ∑ j : Fin 3, quatImagDerivBasis.repr y j • quatImagDerivGen j := by
    simpa [quatImagDerivBasis_apply] using (quatImagDerivBasis.sum_repr y).symm
  conv_lhs => rw [hx, hy]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    killingForm_quatImagDerivGen]
  simp only [Fin.sum_univ_three]
  norm_num; ring

/-- The Killing form of `quatImagBasis_derivation_lieSubalgebra` is strictly negative-definite. -/
theorem killingForm_quatImagBasis_derivation_neg_def
    {x : quatImagBasis_derivation_lieSubalgebra} (hx : x ≠ 0) :
    killingForm ℝ quatImagBasis_derivation_lieSubalgebra x x < 0 := by
  rw [killingForm_quatImagBasis_derivation_apply]
  have hne : ∃ i : Fin 3, quatImagDerivBasis.repr x i ≠ 0 := by
    by_contra h; push Not at h
    exact hx (by rw [← quatImagDerivBasis.sum_repr x]; simp [h])
  obtain ⟨i₀, hi₀⟩ := hne
  have hle := Finset.single_le_sum (f := fun i : Fin 3 ↦
    quatImagDerivBasis.repr x i * quatImagDerivBasis.repr x i)
    (fun _ _ ↦ mul_self_nonneg _) (Finset.mem_univ i₀)
  have hpos : 0 < quatImagDerivBasis.repr x i₀ * quatImagDerivBasis.repr x i₀ :=
    mul_self_pos.mpr hi₀
  linarith

/-- `quatImagBasis_derivation_lieSubalgebra` satisfies `LieAlgebra.IsKilling ℝ`. -/
theorem isKilling_quatImagBasis_derivation :
    LieAlgebra.IsKilling ℝ quatImagBasis_derivation_lieSubalgebra := by
  have : FiniteDimensional ℝ quatImagBasis_derivation_lieSubalgebra :=
    finiteDimensional_quatImagBasis_derivation_lieSubalgebra
  refine TauCeti.isKilling_of_ker_killingForm_eq_bot ℝ quatImagBasis_derivation_lieSubalgebra ?_
  rw [eq_bot_iff]
  intro x hx
  rw [LinearMap.mem_ker] at hx
  by_contra hne
  have hlt := killingForm_quatImagBasis_derivation_neg_def hne
  have h0 : killingForm ℝ quatImagBasis_derivation_lieSubalgebra x x = 0 := by rw [hx]; rfl
  linarith

/-- `quatImagBasis_derivation_lieSubalgebra` is perfect: `[L, L] = L`. -/
theorem derivedSeries_one_quatImagBasis_derivation_eq_top :
    LieAlgebra.derivedSeries ℝ quatImagBasis_derivation_lieSubalgebra 1 = ⊤ := by
  have : LieAlgebra.IsKilling ℝ quatImagBasis_derivation_lieSubalgebra :=
    isKilling_quatImagBasis_derivation
  exact TauCeti.derivedSeries_one_eq_top_of_isKilling ℝ quatImagBasis_derivation_lieSubalgebra

/-- `quatImagBasis_derivation_lieSubalgebra` has trivial center. -/
theorem center_quatImagBasis_derivation_eq_bot :
    LieAlgebra.center ℝ quatImagBasis_derivation_lieSubalgebra = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  rw [LieAlgebra.center, LieModule.mem_maxTrivSubmodule] at hx
  by_contra hne
  have hlt := killingForm_quatImagBasis_derivation_neg_def hne
  have had : LieAlgebra.ad ℝ quatImagBasis_derivation_lieSubalgebra x = 0 := by
    refine LinearMap.ext fun y ↦ ?_
    rw [LieAlgebra.ad_apply, ← lie_skew, hx y, neg_zero, LinearMap.zero_apply]
  have h0 : killingForm ℝ quatImagBasis_derivation_lieSubalgebra x x = 0 := by
    rw [killingForm_apply_apply, had, LinearMap.zero_comp, map_zero]
  linarith

/-- Compatibility of `quatImagDeriv j` with the quaternion embedding `quatEmbed h` attached to
any orthonormal pair `(u, v)` of imaginary octonions. -/
theorem quatEmbed_quatImagDeriv {u v : TauCeti.DivisionOctonionReal}
    (h : TauCeti.DivisionOctonionReal.IsOrthonormalImagPair u v) (j : Fin 3) (r : ℍ[ℝ]) :
    TauCeti.DivisionOctonionReal.quatEmbed h (quatImagDeriv j r) =
      (2⁻¹ : ℝ) •
        (TauCeti.DivisionOctonionReal.quatEmbed h (Quaternion.quatImagBasis j) *
            TauCeti.DivisionOctonionReal.quatEmbed h r -
          TauCeti.DivisionOctonionReal.quatEmbed h r *
            TauCeti.DivisionOctonionReal.quatEmbed h (Quaternion.quatImagBasis j)) := by
  simp only [quatImagDeriv_apply, TauCeti.DivisionOctonionReal.quatEmbed_map_smul, map_sub,
    map_mul]

/-- Compatibility of `quatImagDeriv j` with the Cayley--Dickson frame automorphism
`TauCeti.DivisionOctonionReal.frameEquiv h` on any Cayley--Dickson triple `(u, v, l)`. -/
theorem frameEquiv_inl_quatImagDeriv {u v l : TauCeti.DivisionOctonionReal}
    (h : TauCeti.DivisionOctonionReal.IsCayleyDicksonTriple u v l) (j : Fin 3) (r : ℍ[ℝ]) :
    TauCeti.DivisionOctonionReal.frameEquiv h (TauCeti.CayleyDickson.inl (quatImagDeriv j r)) =
      (2⁻¹ : ℝ) •
        (TauCeti.DivisionOctonionReal.frameEquiv h
            (![TauCeti.DivisionOctonionReal.stdI, TauCeti.DivisionOctonionReal.stdJ,
              TauCeti.DivisionOctonionReal.stdK] j) *
            TauCeti.DivisionOctonionReal.frameEquiv h (TauCeti.CayleyDickson.inl r) -
          TauCeti.DivisionOctonionReal.frameEquiv h (TauCeti.CayleyDickson.inl r) *
            TauCeti.DivisionOctonionReal.frameEquiv h
              (![TauCeti.DivisionOctonionReal.stdI, TauCeti.DivisionOctonionReal.stdJ,
                TauCeti.DivisionOctonionReal.stdK] j)) := by
  have hunit :
      TauCeti.CayleyDickson.inl (Quaternion.quatImagBasis j) =
        ![TauCeti.DivisionOctonionReal.stdI, TauCeti.DivisionOctonionReal.stdJ,
          TauCeti.DivisionOctonionReal.stdK] j := by
    fin_cases j <;>
      simp [Quaternion.quatImagBasis_def, TauCeti.DivisionOctonionReal.stdI_def,
        TauCeti.DivisionOctonionReal.stdJ_def, TauCeti.DivisionOctonionReal.stdK_def]
  simp only [quatImagDeriv_apply, TauCeti.CayleyDickson.inl_smul,
    TauCeti.DivisionOctonionReal.map_smul_real, map_sub, map_mul, hunit]

/-- Conjugation equivariance of the quaternion-embedded `so(3)` derivations under any octonion
automorphism `g : RingAut TauCeti.DivisionOctonionReal`. -/
theorem map_frameEquiv_inl_quatImagDeriv {u v l : TauCeti.DivisionOctonionReal}
    (h : TauCeti.DivisionOctonionReal.IsCayleyDicksonTriple u v l)
    (g : RingAut TauCeti.DivisionOctonionReal) (j : Fin 3) (r : ℍ[ℝ]) :
    g (TauCeti.DivisionOctonionReal.frameEquiv h
        (TauCeti.CayleyDickson.inl (quatImagDeriv j r))) =
      TauCeti.DivisionOctonionReal.frameEquiv (h.map g)
        (TauCeti.CayleyDickson.inl (quatImagDeriv j r)) := by
  have hcomp : TauCeti.DivisionOctonionReal.frameEquiv (h.map g) =
      g * TauCeti.DivisionOctonionReal.frameEquiv h := by
    refine TauCeti.DivisionOctonionReal.eq_of_map_stdTriple ?_ ?_ ?_
    · simp [TauCeti.DivisionOctonionReal.frameEquiv_stdI]
    · simp [TauCeti.DivisionOctonionReal.frameEquiv_stdJ]
    · simp [TauCeti.DivisionOctonionReal.frameEquiv_stdL]
  rw [hcomp]; rfl

end QuatImagDerivationSo3

/-! ### 3. Symmetric biderivation radical-center bound and compact $\mathfrak{so}(3)$ vanishing -/

section RadicalCenterBound

/-- For any symmetric adjoint-valued Lie biderivation `φ` on a finite-dimensional Lie algebra `L`
over a characteristic-zero field `K`, the values of `hφ.leftDerivationRadical` lie in
`LieAlgebra.radical K L`. -/
theorem symmBiderivation_leftDerivationRadical_mem_radical
    {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]
    {φ : LieBiderivation K L L} (hφ : φ.IsSymm) (x y : L) :
    (hφ.leftDerivationRadical x y : L) ∈ LieAlgebra.radical K L :=
  (hφ.leftDerivationRadical x y).2

/-- Structural bound for symmetric adjoint-valued Lie biderivations on reductive Lie algebras in
characteristic zero: whenever `LieAlgebra.radical K L ≤ LieAlgebra.center K L`, every value
`(hφ.leftDerivationRadical x y : L)` is central, and `φ` vanishes whenever either argument lies
in the derived ideal `LieAlgebra.derivedSeries K L 1`. -/
theorem symmBiderivation_radical_center_bound
    {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]
    {φ : LieBiderivation K L L} (hφ : φ.IsSymm)
    (hrc : LieAlgebra.radical K L ≤ LieAlgebra.center K L) :
    (∀ x y : L, (hφ.leftDerivationRadical x y : L) ∈ LieAlgebra.center K L) ∧
    (∀ x : L, ∀ w ∈ LieAlgebra.derivedSeries K L 1, φ x w = 0) ∧
    (∀ w ∈ LieAlgebra.derivedSeries K L 1, ∀ y : L, φ w y = 0) := by
  have hcent : ∀ x y : L, (hφ.leftDerivationRadical x y : L) ∈ LieAlgebra.center K L :=
    fun x y ↦ hrc (hφ.apply_mem_radical x y)
  have hright : ∀ x : L, ∀ w ∈ LieAlgebra.derivedSeries K L 1, φ x w = 0 := by
    intro x w hw
    have hle : (LieAlgebra.derivedSeries K L 1).toSubmodule ≤ LinearMap.ker (φ x) := by
      rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
        LieAlgebra.derivedSeriesOfIdeal_zero]
      have hspan := LieSubmodule.lieIdeal_oper_eq_linear_span'
        (R := K) (L := L) (M := L) (⊤ : LieSubmodule K L L) (⊤ : LieIdeal K L)
      refine le_trans (le_of_eq hspan) (Submodule.span_le.mpr ?_)
      rintro _ ⟨a, _, b, _, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, φ.apply_lie_right_eq_add]
      have ha : ⁅φ x a, b⁆ = 0 := by
        have hca := hcent x a
        rw [LieBiderivation.IsSymm.coe_leftDerivationRadical_apply,
          LieAlgebra.center, LieModule.mem_maxTrivSubmodule] at hca
        rw [← lie_skew, hca b, neg_zero]
      have hb : ⁅a, φ x b⁆ = 0 := by
        have hcb := hcent x b
        rw [LieBiderivation.IsSymm.coe_leftDerivationRadical_apply,
          LieAlgebra.center, LieModule.mem_maxTrivSubmodule] at hcb
        exact hcb a
      rw [ha, hb, add_zero]
    exact hle hw
  exact ⟨hcent, hright, fun w hw y ↦ by rw [hφ w y]; exact hright y w hw⟩

/-- Every symmetric adjoint-valued Lie biderivation vanishes on a finite-dimensional perfect Lie
algebra over a characteristic-zero field whose radical is central. -/
theorem symmBiderivation_eq_zero_of_radical_le_center_of_perfect
    {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]
    (hrc : LieAlgebra.radical K L ≤ LieAlgebra.center K L)
    (hperf : LieAlgebra.derivedSeries K L 1 = ⊤)
    {φ : LieBiderivation K L L} (hφ : φ.IsSymm) :
    φ = 0 := by
  obtain ⟨_, hright, _⟩ := symmBiderivation_radical_center_bound hφ hrc
  ext x y
  exact hright x y (by rw [hperf]; trivial)

/-- Every $A_{BD}$-structure vanishes on a finite-dimensional perfect Lie algebra over a
characteristic-zero field whose radical is central. -/
theorem isABDStructure_eq_zero_of_radical_le_center_of_perfect
    {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]
    (hrc : LieAlgebra.radical K L ≤ LieAlgebra.center K L)
    (hperf : LieAlgebra.derivedSeries K L 1 = ⊤)
    {φ : L →ₗ[K] L →ₗ[K] L} (hφ : LieBiderivation.IsABDStructure φ) :
    φ = 0 := by
  have hzero := symmBiderivation_eq_zero_of_radical_le_center_of_perfect hrc hperf
    hφ.isSymm_toLieBiderivation
  rw [← hφ.coe_toLieBiderivation, hzero, LieBiderivation.coe_zero]

/-- Every CPA-structure vanishes on a finite-dimensional perfect Lie algebra over a
characteristic-zero field whose radical is central. -/
theorem isCPAStructure_eq_zero_of_radical_le_center_of_perfect
    {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]
    (hrc : LieAlgebra.radical K L ≤ LieAlgebra.center K L)
    (hperf : LieAlgebra.derivedSeries K L 1 = ⊤)
    {φ : L →ₗ[K] L →ₗ[K] L} (hφ : LieBiderivation.IsCPAStructure φ) :
    φ = 0 :=
  isABDStructure_eq_zero_of_radical_le_center_of_perfect hrc hperf hφ.isABDStructure

/-- Every symmetric Lie biderivation from the compact $\mathfrak{so}(3)$ subalgebra
`quatImagBasis_derivation_lieSubalgebra` into any finite-dimensional module vanishes. -/
theorem symmSubmodule_quatImagBasis_derivation_eq_bot
    (M : Type*) [AddCommGroup M] [Module ℝ M]
    [LieRingModule quatImagBasis_derivation_lieSubalgebra M]
    [LieModule ℝ quatImagBasis_derivation_lieSubalgebra M]
    [FiniteDimensional ℝ M] :
    LieBiderivation.symmSubmodule ℝ quatImagBasis_derivation_lieSubalgebra M = ⊥ := by
  have : LieAlgebra.IsKilling ℝ quatImagBasis_derivation_lieSubalgebra :=
    isKilling_quatImagBasis_derivation
  exact LieBiderivation.symmSubmodule_eq_bot_of_isKilling ℝ
    quatImagBasis_derivation_lieSubalgebra M

/-- Every $A_{BD}$-structure on `quatImagBasis_derivation_lieSubalgebra` is zero. -/
theorem isABDStructure_quatImagBasis_derivation_eq_zero
    {φ : quatImagBasis_derivation_lieSubalgebra →ₗ[ℝ]
      quatImagBasis_derivation_lieSubalgebra →ₗ[ℝ]
      quatImagBasis_derivation_lieSubalgebra}
    (hφ : LieBiderivation.IsABDStructure φ) : φ = 0 := by
  have : LieAlgebra.IsKilling ℝ quatImagBasis_derivation_lieSubalgebra :=
    isKilling_quatImagBasis_derivation
  exact hφ.eq_zero_of_isKilling

/-- Every CPA-structure on `quatImagBasis_derivation_lieSubalgebra` is zero. -/
theorem isCPAStructure_quatImagBasis_derivation_eq_zero
    {φ : quatImagBasis_derivation_lieSubalgebra →ₗ[ℝ]
      quatImagBasis_derivation_lieSubalgebra →ₗ[ℝ]
      quatImagBasis_derivation_lieSubalgebra}
    (hφ : LieBiderivation.IsCPAStructure φ) : φ = 0 := by
  have : LieAlgebra.IsKilling ℝ quatImagBasis_derivation_lieSubalgebra :=
    isKilling_quatImagBasis_derivation
  exact hφ.eq_zero_of_isKilling

end RadicalCenterBound

/-! ### 4. Short-root $\mathfrak{sl}_2$-module wrapper and `commutatorProj` compatibility -/

section ShortRootCommutatorProj

/-- Dedicated non-orphan wrapper type for the 7-dimensional rational short-root module restricted
to the `i`-th simple-root $\mathfrak{sl}_2(\mathbb{Q})$ subalgebra via `shortRootSl2Hom i`. -/
@[ext]
structure ShortRootModule (i : Fin 2) where
  /-- Underlying 7-tuple of rational coordinates. -/
  val : Fin 7 → ℚ

namespace ShortRootModule

/-- Zero vector in `ShortRootModule i`. -/
instance instZero (i : Fin 2) : Zero (ShortRootModule i) := ⟨⟨0⟩⟩

/-- Addition in `ShortRootModule i`. -/
instance instAdd (i : Fin 2) : Add (ShortRootModule i) := ⟨fun u v ↦ ⟨u.val + v.val⟩⟩

/-- Negation in `ShortRootModule i`. -/
instance instNeg (i : Fin 2) : Neg (ShortRootModule i) := ⟨fun u ↦ ⟨-u.val⟩⟩

/-- Subtraction in `ShortRootModule i`. -/
instance instSub (i : Fin 2) : Sub (ShortRootModule i) := ⟨fun u v ↦ ⟨u.val - v.val⟩⟩

/-- Natural-number scalar multiplication in `ShortRootModule i`. -/
instance instSMulNat (i : Fin 2) : SMul ℕ (ShortRootModule i) := ⟨fun n u ↦ ⟨n • u.val⟩⟩

/-- Integer scalar multiplication in `ShortRootModule i`. -/
instance instSMulInt (i : Fin 2) : SMul ℤ (ShortRootModule i) := ⟨fun n u ↦ ⟨n • u.val⟩⟩

/-- Rational scalar multiplication in `ShortRootModule i`. -/
instance instSMulRat (i : Fin 2) : SMul ℚ (ShortRootModule i) := ⟨fun c u ↦ ⟨c • u.val⟩⟩

/-- Additive commutative group structure on `ShortRootModule i`. -/
instance instAddCommGroup (i : Fin 2) : AddCommGroup (ShortRootModule i) :=
  Function.Injective.addCommGroup ShortRootModule.val (fun _ _ h ↦ ShortRootModule.ext h)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Rational vector-space structure on `ShortRootModule i`. -/
instance instModuleRat (i : Fin 2) : Module ℚ (ShortRootModule i) :=
  Function.Injective.module ℚ
    { toFun := ShortRootModule.val, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun _ _ h ↦ ShortRootModule.ext h) (fun _ _ ↦ rfl)

/-- Coordinate formula for `0 : ShortRootModule i`. -/
@[simp, grind =] theorem zero_val (i : Fin 2) : (0 : ShortRootModule i).val = 0 := by rfl

/-- Coordinate formula for addition in `ShortRootModule i`. -/
@[simp, grind =] theorem add_val {i : Fin 2} (u v : ShortRootModule i) :
    (u + v).val = u.val + v.val := by rfl

/-- Coordinate formula for negation in `ShortRootModule i`. -/
@[simp, grind =] theorem neg_val {i : Fin 2} (u : ShortRootModule i) :
    (-u).val = -u.val := by rfl

/-- Coordinate formula for subtraction in `ShortRootModule i`. -/
@[simp, grind =] theorem sub_val {i : Fin 2} (u v : ShortRootModule i) :
    (u - v).val = u.val - v.val := by rfl

/-- Coordinate formula for scalar multiplication in `ShortRootModule i`. -/
@[simp, grind =] theorem smul_val {i : Fin 2} (c : ℚ) (u : ShortRootModule i) :
    (c • u).val = c • u.val := by rfl

/-- Coordinate equivalence `ShortRootModule i ≃ₗ[ℚ] (Fin 7 → ℚ)`. -/
def valEquiv (i : Fin 2) : ShortRootModule i ≃ₗ[ℚ] (Fin 7 → ℚ) where
  toFun := ShortRootModule.val
  invFun := ShortRootModule.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Forward application of `valEquiv`. -/
@[simp, grind =] theorem valEquiv_apply (i : Fin 2) (u : ShortRootModule i) :
    valEquiv i u = u.val := by rfl

/-- Inverse application of `valEquiv`. -/
@[simp, grind =] theorem valEquiv_symm_apply (i : Fin 2) (v : Fin 7 → ℚ) :
    (valEquiv i).symm v = ⟨v⟩ := by rfl

/-- `ShortRootModule i` is finite-dimensional over `ℚ`. -/
instance instFiniteDimensional (i : Fin 2) : FiniteDimensional ℚ (ShortRootModule i) :=
  (valEquiv i).symm.finiteDimensional

/-- Standard coordinate basis vector `e_a` in `ShortRootModule i`. -/
def basisVec (i : Fin 2) (a : Fin 7) : ShortRootModule i := ⟨Pi.single a 1⟩

/-- Coordinate formula for `basisVec i a`. -/
@[simp, grind =] theorem basisVec_val (i : Fin 2) (a : Fin 7) :
    (basisVec i a).val = Pi.single a 1 := by rfl

/-- Lie action bracket of `sl₂(ℚ)` on `ShortRootModule i`. -/
noncomputable instance instBracket (i : Fin 2) :
    Bracket (SpecialLinear.sl (Fin 2) ℚ) (ShortRootModule i) :=
  ⟨fun x u ↦ ⟨shortRootSl2Hom i x *ᵥ u.val⟩⟩

/-- Coordinate formula for the `sl₂(ℚ)` bracket on `ShortRootModule i`. -/
@[simp, grind =] theorem bracket_val {i : Fin 2} (x : SpecialLinear.sl (Fin 2) ℚ)
    (u : ShortRootModule i) : ⁅x, u⁆.val = shortRootSl2Hom i x *ᵥ u.val := by rfl

/-- Lie-ring module instance for `ShortRootModule i`. -/
noncomputable instance instLieRingModule (i : Fin 2) :
    LieRingModule (SpecialLinear.sl (Fin 2) ℚ) (ShortRootModule i) where
  add_lie _ _ _ := by ext k; simp [bracket_val, map_add, Matrix.add_mulVec]
  lie_add _ _ _ := by ext k; simp [bracket_val, Matrix.mulVec_add]
  leibniz_lie _ _ _ := by
    ext k
    simp only [bracket_val, LieHom.map_lie, LieRing.of_associative_ring_bracket,
      Matrix.sub_mulVec, Matrix.mulVec_mulVec, add_val, Pi.add_apply, Pi.sub_apply]
    ring

/-- `ℚ`-Lie module instance for `ShortRootModule i`. -/
noncomputable instance instLieModule (i : Fin 2) :
    LieModule ℚ (SpecialLinear.sl (Fin 2) ℚ) (ShortRootModule i) where
  smul_lie _ _ _ := by ext k; simp [bracket_val, map_smul, Matrix.smul_mulVec]
  lie_smul _ _ _ := by ext k; simp [bracket_val, Matrix.mulVec_smul]

end ShortRootModule

/-- Explicit coordinate projection on `ShortRootModule i`: the identity for `i = 0` (short root),
and the projection zeroing `{0, 3, 6}` while preserving `{1, 2, 4, 5}` for `i = 1` (long root). -/
def shortRootCoordProj (i : Fin 2) : ShortRootModule i →ₗ[ℚ] ShortRootModule i where
  toFun u :=
    match i with
    | ⟨0, _⟩ => u
    | ⟨1, _⟩ => ⟨fun a ↦ if a = 0 ∨ a = 3 ∨ a = 6 then 0 else u.val a⟩
  map_add' _ _ := by
    match i with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => ext a; by_cases h : a = 0 ∨ a = 3 ∨ a = 6 <;> simp [h]
  map_smul' _ _ := by
    match i with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => ext a; by_cases h : a = 0 ∨ a = 3 ∨ a = 6 <;> simp [h]

/-- For the short root (`i = 0`), `shortRootCoordProj 0` is the identity map. -/
@[simp, grind =]
theorem shortRootCoordProj_zero_apply (u : ShortRootModule 0) :
    shortRootCoordProj 0 u = u := by rfl

/-- For the long root (`i = 1`), `shortRootCoordProj 1` zeroes `{0, 3, 6}` and preserves
`{1, 2, 4, 5}`. -/
@[simp, grind =]
theorem shortRootCoordProj_one_apply (u : ShortRootModule 1) (a : Fin 7) :
    (shortRootCoordProj 1 u).val a = if a = 0 ∨ a = 3 ∨ a = 6 then 0 else u.val a := by rfl

/-- For the short root (`i = 0`), `ShortRootModule 0` has trivial maximal trivial submodule. -/
theorem maxTrivSubmodule_shortRootModule_zero_eq_bot :
    LieModule.maxTrivSubmodule ℚ (SpecialLinear.sl (Fin 2) ℚ) (ShortRootModule 0) = ⊥ := by
  rw [eq_bot_iff]
  intro u hu
  rw [LieModule.mem_maxTrivSubmodule] at hu
  have hH : cartanMatrixRat 0 *ᵥ u.val = 0 := by
    simpa [ShortRootModule.bracket_val, shortRootSl2Hom_singleSubSingle] using
      congr_arg ShortRootModule.val (hu (SpecialLinear.singleSubSingle 0 1 1))
  have hE : raisingMatrixRat 0 *ᵥ u.val = 0 := by
    simpa [ShortRootModule.bracket_val, shortRootSl2Hom_single_zero_one] using
      congr_arg ShortRootModule.val (hu (SpecialLinear.single 0 1 zero_ne_one 1))
  rw [LieSubmodule.mem_bot]
  ext a
  have hHa := congr_fun hH a
  have hE2 := congr_fun hE 2
  fin_cases a <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_seven, cartanMatrixRat_apply,
      raisingMatrixRat_apply, raisingMatrix_apply, raisingCoefficient_apply,
      weight_apply] at hHa hE2 ⊢ <;> linarith

/-- For the short root (`i = 0`), the commutator submodule `⁅⊤, ⊤⁆` is all of
`ShortRootModule 0`. -/
theorem lie_top_shortRootModule_zero_eq_top :
    ⁅(⊤ : LieIdeal ℚ (SpecialLinear.sl (Fin 2) ℚ)),
      (⊤ : LieSubmodule ℚ (SpecialLinear.sl (Fin 2) ℚ) (ShortRootModule 0))⁆ = ⊤ := by
  have : LieAlgebra.IsKilling ℚ (SpecialLinear.sl (Fin 2) ℚ) := SpecialLinear.isKilling_sl_finTwo
  have hcompl := LieModule.isCompl_lie_top_maxTrivSubmodule ℚ
    (SpecialLinear.sl (Fin 2) ℚ) (ShortRootModule 0)
  rw [maxTrivSubmodule_shortRootModule_zero_eq_bot] at hcompl
  simpa using hcompl.sup_eq_top

/-- Coordinate characterization of `maxTrivSubmodule` for the long root (`i = 1`). -/
theorem mem_maxTrivSubmodule_shortRootModule_one_iff (u : ShortRootModule 1) :
    u ∈ LieModule.maxTrivSubmodule ℚ (SpecialLinear.sl (Fin 2) ℚ) (ShortRootModule 1) ↔
      u.val 1 = 0 ∧ u.val 2 = 0 ∧ u.val 4 = 0 ∧ u.val 5 = 0 := by
  rw [LieModule.mem_maxTrivSubmodule]
  constructor
  · intro hu
    have hH : cartanMatrixRat 1 *ᵥ u.val = 0 := by
      simpa [ShortRootModule.bracket_val, shortRootSl2Hom_singleSubSingle] using
        congr_arg ShortRootModule.val (hu (SpecialLinear.singleSubSingle 0 1 1))
    refine ⟨?_, ?_, ?_, ?_⟩
    · have h := congr_fun hH 1
      simp [Matrix.mulVec, dotProduct, cartanMatrixRat_apply, weight_apply] at h; linarith
    · have h := congr_fun hH 2
      simp [Matrix.mulVec, dotProduct, cartanMatrixRat_apply, weight_apply] at h; linarith
    · have h := congr_fun hH 4
      simp [Matrix.mulVec, dotProduct, cartanMatrixRat_apply, weight_apply] at h; linarith
    · have h := congr_fun hH 5
      simp [Matrix.mulVec, dotProduct, cartanMatrixRat_apply, weight_apply] at h; linarith
  · rintro ⟨h1, h2, h4, h5⟩ x
    have hx := ((TauCeti.slFinTwoBasis ℚ).sum_repr x).symm
    have hgen (k : Fin 3) : ⁅TauCeti.slFinTwoBasis ℚ k, u⁆ = 0 := by
      ext a
      fin_cases k <;> fin_cases a <;>
        simp [ShortRootModule.bracket_val, TauCeti.slFinTwoBasis_zero, TauCeti.slFinTwoBasis_one,
          TauCeti.slFinTwoBasis_two, Matrix.mulVec, dotProduct, Fin.sum_univ_seven,
          cartanMatrixRat_apply, raisingMatrixRat_apply, loweringMatrixRat_apply,
          raisingMatrix_apply, loweringMatrix_apply, raisingCoefficient_apply,
          loweringCoefficient_apply, weight_apply, h1, h2, h4, h5]
    rw [hx, Fin.sum_univ_three, add_lie, add_lie, smul_lie, smul_lie, smul_lie,
      hgen 0, hgen 1, hgen 2]
    simp

/-- For the long root (`i = 1`), `maxTrivSubmodule` is the span of `{e₀, e₃, e₆}`. -/
theorem maxTrivSubmodule_shortRootModule_one_eq_span :
    (LieModule.maxTrivSubmodule ℚ (SpecialLinear.sl (Fin 2) ℚ) (ShortRootModule 1)).toSubmodule =
      Submodule.span ℚ
        ({ShortRootModule.basisVec 1 0, ShortRootModule.basisVec 1 3,
          ShortRootModule.basisVec 1 6} : Set (ShortRootModule 1)) := by
  ext u
  rw [LieSubmodule.mem_toSubmodule, mem_maxTrivSubmodule_shortRootModule_one_iff]
  constructor
  · rintro ⟨h1, h2, h4, h5⟩
    have hu : u = u.val 0 • ShortRootModule.basisVec 1 0 +
        u.val 3 • ShortRootModule.basisVec 1 3 +
        u.val 6 • ShortRootModule.basisVec 1 6 := by
      ext a; fin_cases a <;> simp [h1, h2, h4, h5]
    rw [hu]
    exact add_mem (add_mem (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  · intro hu
    refine Submodule.span_induction (p := fun v _ ↦
      v.val 1 = 0 ∧ v.val 2 = 0 ∧ v.val 4 = 0 ∧ v.val 5 = 0) ?_ ?_ ?_ ?_ hu
    · intro v hv; rcases hv with rfl | rfl | rfl <;> simp
    · simp
    · rintro _ _ _ _ ⟨h1, h2, h4, h5⟩ ⟨k1, k2, k4, k5⟩; simp [h1, h2, h4, h5, k1, k2, k4, k5]
    · rintro _ _ _ ⟨h1, h2, h4, h5⟩; simp [h1, h2, h4, h5]

/-- For the long root (`i = 1`), `maxTrivSubmodule` has dimension `3`. -/
theorem finrank_maxTrivSubmodule_shortRootModule_one :
    Module.finrank ℚ
      (LieModule.maxTrivSubmodule ℚ (SpecialLinear.sl (Fin 2) ℚ) (ShortRootModule 1)) = 3 := by
  let b : Fin 3 →
      LieModule.maxTrivSubmodule ℚ (SpecialLinear.sl (Fin 2) ℚ) (ShortRootModule 1) :=
    fun k ↦ ⟨ShortRootModule.basisVec 1 (![0, 3, 6] k), by
      rw [mem_maxTrivSubmodule_shortRootModule_one_iff]; fin_cases k <;> simp⟩
  have hli : LinearIndependent ℚ b := by
    rw [Fintype.linearIndependent_iff]; intro c hc k
    have hval := congr_arg (fun z : LieModule.maxTrivSubmodule ℚ
      (SpecialLinear.sl (Fin 2) ℚ) (ShortRootModule 1) ↦ z.1.val (![0, 3, 6] k)) hc
    fin_cases k <;> simpa [b, Fin.sum_univ_three] using hval
  have hsp : Submodule.span ℚ (Set.range b) = ⊤ := by
    rw [Submodule.eq_top_iff']; intro u
    obtain ⟨h1, h2, h4, h5⟩ := (mem_maxTrivSubmodule_shortRootModule_one_iff u.1).mp u.2
    have hu : u = u.1.val 0 • b 0 + u.1.val 3 • b 1 + u.1.val 6 • b 2 := by
      apply Subtype.ext; ext a; fin_cases a <;> simp [b, h1, h2, h4, h5]
    rw [hu]
    exact add_mem (add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩))
  rw [Module.finrank_eq_card_basis (Module.Basis.mk hli (by rw [hsp])), Fintype.card_fin]

/-- Coordinate characterization of `⁅⊤, ⊤⁆` for the long root (`i = 1`). -/
theorem mem_lie_top_shortRootModule_one_iff (u : ShortRootModule 1) :
    u ∈ ⁅(⊤ : LieIdeal ℚ (SpecialLinear.sl (Fin 2) ℚ)),
      (⊤ : LieSubmodule ℚ (SpecialLinear.sl (Fin 2) ℚ) (ShortRootModule 1))⁆ ↔
      u.val 0 = 0 ∧ u.val 3 = 0 ∧ u.val 6 = 0 := by
  constructor
  · intro hu
    change u ∈ (↑⁅(⊤ : LieIdeal ℚ (SpecialLinear.sl (Fin 2) ℚ)),
      (⊤ : LieSubmodule ℚ (SpecialLinear.sl (Fin 2) ℚ) (ShortRootModule 1))⁆ :
        Submodule ℚ (ShortRootModule 1)) at hu
    rw [LieSubmodule.lieIdeal_oper_eq_linear_span'] at hu
    refine Submodule.span_induction
      (p := fun v _ ↦ v.val 0 = 0 ∧ v.val 3 = 0 ∧ v.val 6 = 0) ?_ ?_ ?_ ?_ hu
    · rintro _ ⟨x, _, w, _, rfl⟩
      have hx := ((TauCeti.slFinTwoBasis ℚ).sum_repr x).symm
      have hgen (k : Fin 3) :
          ⁅TauCeti.slFinTwoBasis ℚ k, w⁆.val 0 = 0 ∧
          ⁅TauCeti.slFinTwoBasis ℚ k, w⁆.val 3 = 0 ∧
          ⁅TauCeti.slFinTwoBasis ℚ k, w⁆.val 6 = 0 := by
        fin_cases k <;>
          simp [ShortRootModule.bracket_val, TauCeti.slFinTwoBasis_zero, TauCeti.slFinTwoBasis_one,
            TauCeti.slFinTwoBasis_two, Matrix.mulVec, dotProduct, cartanMatrixRat_apply,
            raisingMatrixRat_apply, loweringMatrixRat_apply, raisingMatrix_apply,
            loweringMatrix_apply, raisingCoefficient_apply, loweringCoefficient_apply,
            weight_apply]
      rw [hx, Fin.sum_univ_three, add_lie, add_lie, smul_lie, smul_lie, smul_lie]
      simp only [ShortRootModule.add_val, ShortRootModule.smul_val, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, (hgen 0).1, (hgen 0).2.1, (hgen 0).2.2, (hgen 1).1, (hgen 1).2.1,
        (hgen 1).2.2, (hgen 2).1, (hgen 2).2.1, (hgen 2).2.2, mul_zero, add_zero, and_self]
    · simp
    · rintro _ _ _ _ ⟨h0, h3, h6⟩ ⟨k0, k3, k6⟩; simp [h0, h3, h6, k0, k3, k6]
    · rintro _ _ _ ⟨h0, h3, h6⟩; simp [h0, h3, h6]
  · rintro ⟨h0, h3, h6⟩
    let hgen : SpecialLinear.sl (Fin 2) ℚ := SpecialLinear.singleSubSingle 0 1 1
    have hHH : ⁅hgen, ⁅hgen, u⁆⁆ = u := by
      ext a
      fin_cases a <;>
        simp [hgen, ShortRootModule.bracket_val, Matrix.mulVec, dotProduct, cartanMatrixRat_apply,
          weight_apply, h0, h3, h6]
    rw [← hHH]
    exact LieSubmodule.lie_mem_lie trivial trivial

/-- For the long root (`i = 1`), `⁅⊤, ⊤⁆` is the span of `{e₁, e₂, e₄, e₅}`. -/
theorem lie_top_shortRootModule_one_eq_span :
    (⁅(⊤ : LieIdeal ℚ (SpecialLinear.sl (Fin 2) ℚ)),
      (⊤ : LieSubmodule ℚ (SpecialLinear.sl (Fin 2) ℚ) (ShortRootModule 1))⁆).toSubmodule =
      Submodule.span ℚ
        ({ShortRootModule.basisVec 1 1, ShortRootModule.basisVec 1 2,
          ShortRootModule.basisVec 1 4, ShortRootModule.basisVec 1 5} :
            Set (ShortRootModule 1)) := by
  ext u
  rw [LieSubmodule.mem_toSubmodule, mem_lie_top_shortRootModule_one_iff]
  constructor
  · rintro ⟨h0, h3, h6⟩
    have hu : u = u.val 1 • ShortRootModule.basisVec 1 1 +
        u.val 2 • ShortRootModule.basisVec 1 2 +
        u.val 4 • ShortRootModule.basisVec 1 4 +
        u.val 5 • ShortRootModule.basisVec 1 5 := by
      ext a; fin_cases a <;> simp [h0, h3, h6]
    rw [hu]
    exact add_mem (add_mem (add_mem
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  · intro hu
    refine Submodule.span_induction (p := fun v _ ↦
      v.val 0 = 0 ∧ v.val 3 = 0 ∧ v.val 6 = 0) ?_ ?_ ?_ ?_ hu
    · intro v hv; rcases hv with rfl | rfl | rfl | rfl <;> simp
    · simp
    · rintro _ _ _ _ ⟨h0, h3, h6⟩ ⟨k0, k3, k6⟩; simp [h0, h3, h6, k0, k3, k6]
    · rintro _ _ _ ⟨h0, h3, h6⟩; simp [h0, h3, h6]

/-- For the long root (`i = 1`), the commutator submodule `⁅⊤, ⊤⁆` has dimension `4`. -/
theorem finrank_lie_top_shortRootModule_one :
    Module.finrank ℚ
      ↥⁅(⊤ : LieIdeal ℚ (SpecialLinear.sl (Fin 2) ℚ)),
        (⊤ : LieSubmodule ℚ (SpecialLinear.sl (Fin 2) ℚ) (ShortRootModule 1))⁆ = 4 := by
  let b : Fin 4 →
      ↥⁅(⊤ : LieIdeal ℚ (SpecialLinear.sl (Fin 2) ℚ)),
        (⊤ : LieSubmodule ℚ (SpecialLinear.sl (Fin 2) ℚ) (ShortRootModule 1))⁆ :=
    fun k ↦ ⟨ShortRootModule.basisVec 1 (![1, 2, 4, 5] k), by
      rw [mem_lie_top_shortRootModule_one_iff]; fin_cases k <;> simp⟩
  have hli : LinearIndependent ℚ b := by
    rw [Fintype.linearIndependent_iff]; intro c hc k
    have hval := congr_arg (fun z : ↥⁅(⊤ : LieIdeal ℚ (SpecialLinear.sl (Fin 2) ℚ)),
      (⊤ : LieSubmodule ℚ (SpecialLinear.sl (Fin 2) ℚ) (ShortRootModule 1))⁆ ↦
        z.1.val (![1, 2, 4, 5] k)) hc
    fin_cases k <;> simpa [b, Fin.sum_univ_four] using hval
  have hsp : Submodule.span ℚ (Set.range b) = ⊤ := by
    rw [Submodule.eq_top_iff']; intro u
    obtain ⟨h0, h3, h6⟩ := (mem_lie_top_shortRootModule_one_iff u.1).mp u.2
    have hu : u = u.1.val 1 • b 0 + u.1.val 2 • b 1 + u.1.val 4 • b 2 + u.1.val 5 • b 3 := by
      apply Subtype.ext; ext a; fin_cases a <;> simp [b, h0, h3, h6]
    rw [hu]
    exact add_mem (add_mem (add_mem
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩)))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨3, rfl⟩))
  rw [Module.finrank_eq_card_basis (Module.Basis.mk hli (by rw [hsp])), Fintype.card_fin]

/-- Rational $\mathfrak{sl}_2$ satisfies `LieAlgebra.IsKilling ℚ`. -/
theorem isKilling_sl_finTwo_rat : LieAlgebra.IsKilling ℚ (SpecialLinear.sl (Fin 2) ℚ) :=
  SpecialLinear.isKilling_sl_finTwo

/-- Explicit compatibility of `LieModule.commutatorProj` with `rationalSerreRepresentation` on
each simple-root $\mathfrak{sl}_2$-module `ShortRootModule i` (`i : Fin 2`). -/
theorem commutatorProj_rationalSerre_compat (i : Fin 2)
    (x : SpecialLinear.sl (Fin 2) ℚ) (u : ShortRootModule i) :
    have : LieAlgebra.IsKilling ℚ (SpecialLinear.sl (Fin 2) ℚ) := isKilling_sl_finTwo_rat
    ((LieModule.commutatorProj ℚ (SpecialLinear.sl (Fin 2) ℚ) (ShortRootModule i) u :
        ShortRootModule i) = shortRootCoordProj i u) ∧
    ((LieModule.commutatorProj ℚ (SpecialLinear.sl (Fin 2) ℚ) (ShortRootModule i) ⁅x, u⁆ :
        ShortRootModule i).val =
      rationalSerreRepresentation (serreSl2Hom i x) *ᵥ (shortRootCoordProj i u).val) ∧
    (rationalSerreRepresentation (serreSl2Hom i x) *ᵥ (shortRootCoordProj i u).val =
      rationalSerreRepresentation (serreSl2Hom i x) *ᵥ u.val) := by
  have : LieAlgebra.IsKilling ℚ (SpecialLinear.sl (Fin 2) ℚ) := isKilling_sl_finTwo_rat
  have hproj :
      (LieModule.commutatorProj ℚ (SpecialLinear.sl (Fin 2) ℚ) (ShortRootModule i) u :
        ShortRootModule i) = shortRootCoordProj i u := by
    have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    rcases hi with rfl | rfl
    · have hmem : u ∈ ⁅(⊤ : LieIdeal ℚ (SpecialLinear.sl (Fin 2) ℚ)),
          (⊤ : LieSubmodule ℚ (SpecialLinear.sl (Fin 2) ℚ) (ShortRootModule 0))⁆ := by
        rw [lie_top_shortRootModule_zero_eq_top]; trivial
      rw [LieModule.commutatorProj_apply_of_mem_lie_top hmem, shortRootCoordProj_zero_apply]
    · have h1 : shortRootCoordProj 1 u ∈ ⁅(⊤ : LieIdeal ℚ (SpecialLinear.sl (Fin 2) ℚ)),
          (⊤ : LieSubmodule ℚ (SpecialLinear.sl (Fin 2) ℚ) (ShortRootModule 1))⁆ := by
        rw [mem_lie_top_shortRootModule_one_iff]; simp
      have h2 : u - shortRootCoordProj 1 u ∈
          LieModule.maxTrivSubmodule ℚ (SpecialLinear.sl (Fin 2) ℚ) (ShortRootModule 1) := by
        rw [mem_maxTrivSubmodule_shortRootModule_one_iff]; simp
      have hdecomp : u = shortRootCoordProj 1 u + (u - shortRootCoordProj 1 u) := by abel
      conv_lhs => rw [hdecomp]
      rw [map_add, LieModule.commutatorProj_apply_of_mem_lie_top h1,
        LieModule.commutatorProj_apply_eq_zero_of_mem_maxTrivSubmodule h2, add_zero]
  have hact : rationalSerreRepresentation (serreSl2Hom i x) *ᵥ (shortRootCoordProj i u).val =
      rationalSerreRepresentation (serreSl2Hom i x) *ᵥ u.val := by
    have hlie := LieModule.lie_coe_commutatorProj (K := ℚ) x u
    rw [hproj] at hlie
    exact congr_arg ShortRootModule.val hlie
  refine ⟨hproj, ?_, hact⟩
  rw [LieModule.commutatorProj_lie x u, hact]
  rfl

end ShortRootCommutatorProj

/-! ### 5. Abelian Lie biderivation equivalence and semidirect-product radical containment -/

section AbelianLieBiderivAndSemiDirect

/-- Canonical `R`-linear equivalence `(M →ₗ[R] M →ₗ[R] M) ≃ₗ[R]
LieBiderivation R (AbelianLie M) (AbelianLie M)` induced by `AbelianLie.ofLinearEquiv R M`. -/
@[nolint defsWithUnderscore]
def abelianLie_ofLinearEquiv_bideriv (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M] :
    (M →ₗ[R] M →ₗ[R] M) ≃ₗ[R] LieBiderivation R (AbelianLie M) (AbelianLie M) where
  toFun B :=
    { toLinearMap :=
        ((LinearMap.llcomp R (AbelianLie M) M (AbelianLie M)
            (AbelianLie.ofLinearEquiv R M).toLinearMap).comp
          ((LinearMap.lcomp R M (AbelianLie.ofLinearEquiv R M).symm.toLinearMap).comp B)).comp
          (AbelianLie.ofLinearEquiv R M).symm.toLinearMap
      apply_lie_right' := fun _ _ _ ↦ by simp [trivial_lie_zero]
      apply_lie_left' := fun _ _ _ ↦ by simp [trivial_lie_zero] }
  invFun φ :=
    ((LinearMap.llcomp R M (AbelianLie M) M
        (AbelianLie.ofLinearEquiv R M).symm.toLinearMap).comp
      ((LinearMap.lcomp R (AbelianLie M) (AbelianLie.ofLinearEquiv R M).toLinearMap).comp
        (φ : AbelianLie M →ₗ[R] AbelianLie M →ₗ[R] AbelianLie M))).comp
      (AbelianLie.ofLinearEquiv R M).toLinearMap
  left_inv _ := by ext _ _; simp
  right_inv _ := by ext _ _; simp
  map_add' _ _ := by ext _ _; simp
  map_smul' _ _ := by ext _ _; simp

/-- Pointwise evaluation of `abelianLie_ofLinearEquiv_bideriv`. -/
@[simp, grind =]
theorem abelianLie_ofLinearEquiv_bideriv_apply {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] (B : M →ₗ[R] M →ₗ[R] M) (x y : AbelianLie M) :
    abelianLie_ofLinearEquiv_bideriv R M B x y =
      AbelianLie.ofLinearEquiv R M
        (B ((AbelianLie.ofLinearEquiv R M).symm x) ((AbelianLie.ofLinearEquiv R M).symm y)) := by
  rfl

/-- Pointwise evaluation of `(abelianLie_ofLinearEquiv_bideriv R M).symm`. -/
@[simp, grind =]
theorem abelianLie_ofLinearEquiv_bideriv_symm_apply {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] (φ : LieBiderivation R (AbelianLie M) (AbelianLie M)) (m n : M) :
    (abelianLie_ofLinearEquiv_bideriv R M).symm φ m n =
      (AbelianLie.ofLinearEquiv R M).symm
        (φ (AbelianLie.ofLinearEquiv R M m) (AbelianLie.ofLinearEquiv R M n)) := by rfl

/-- `abelianLie_ofLinearEquiv_bideriv` preserves and reflects symmetry. -/
theorem abelianLie_ofLinearEquiv_bideriv_isSymm_iff {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] (B : M →ₗ[R] M →ₗ[R] M) :
    (abelianLie_ofLinearEquiv_bideriv R M B).IsSymm ↔ ∀ m n : M, B m n = B n m := by
  rw [LieBiderivation.isSymm_iff]
  constructor
  · intro h m n
    have hmn := h (AbelianLie.ofLinearEquiv R M m) (AbelianLie.ofLinearEquiv R M n)
    simp only [abelianLie_ofLinearEquiv_bideriv_apply, LinearEquiv.symm_apply_apply] at hmn
    exact (AbelianLie.ofLinearEquiv R M).injective hmn
  · intro h x y; simp only [abelianLie_ofLinearEquiv_bideriv_apply]; rw [h]

/-- Concrete non-vacuity witness: under `abelianLie_ofLinearEquiv_bideriv ℚ ℚ`, rational
multiplication corresponds to `LieBiderivation.abelianLieRatMul`. -/
theorem abelianLie_ofLinearEquiv_bideriv_mul_eq_ratMul :
    (abelianLie_ofLinearEquiv_bideriv ℚ ℚ (LinearMap.mul ℚ ℚ) :
      AbelianLie ℚ →ₗ[ℚ] AbelianLie ℚ →ₗ[ℚ] AbelianLie ℚ) =
      LieBiderivation.abelianLieRatMul := by
  refine LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ ?_
  apply (AbelianLie.ofLinearEquiv ℚ ℚ).symm.injective
  simp [LieBiderivation.symm_abelianLieRatMul_apply, AbelianLie.ofLinearEquiv_symm_apply]

/-- The rational multiplication biderivation on `AbelianLie ℚ` is symmetric and nonzero. -/
theorem abelianLie_ofLinearEquiv_bideriv_mul_witness :
    (abelianLie_ofLinearEquiv_bideriv ℚ ℚ (LinearMap.mul ℚ ℚ)).IsSymm ∧
    abelianLie_ofLinearEquiv_bideriv ℚ ℚ (LinearMap.mul ℚ ℚ) ≠ 0 := by
  refine ⟨(abelianLie_ofLinearEquiv_bideriv_isSymm_iff _).mpr (fun m n ↦ mul_comm m n), ?_⟩
  intro h
  have h1 := LieBiderivation.congr_fun₂ h
    (AbelianLie.ofLinearEquiv ℚ ℚ 1) (AbelianLie.ofLinearEquiv ℚ ℚ 1)
  have h2 := congr_arg (AbelianLie.ofLinearEquiv ℚ ℚ).symm h1
  simp at h2

/-- Semidirect-product radical containment: for any Killing Lie algebra `L` over a char-0 field `K`
and finite-dimensional `L`-module `M`, every symmetric adjoint-valued Lie biderivation on
`AbelianLie M ⋊⁅AbelianLie.lieHom K L M⁆ L` maps into `ker (SemiDirectSum.projr _)`. -/
theorem symmBiderivation_semiDirect_mem_ker_projr
    {K L M : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] [LieAlgebra.IsKilling K L]
    [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M] [FiniteDimensional K M]
    {φ : LieBiderivation K
      (AbelianLie M ⋊⁅AbelianLie.lieHom K L M⁆ L)
      (AbelianLie M ⋊⁅AbelianLie.lieHom K L M⁆ L)}
    (hφ : φ.IsSymm)
    (x y : AbelianLie M ⋊⁅AbelianLie.lieHom K L M⁆ L) :
    LieAlgebra.SemiDirectSum.projr (AbelianLie.lieHom K L M) (φ x y) = 0 := by
  have : FiniteDimensional K L := TauCeti.finite_of_isKilling (R := K) (L := L)
  have : FiniteDimensional K (AbelianLie M ⋊⁅AbelianLie.lieHom K L M⁆ L) :=
    (LieAlgebra.SemiDirectSum.toProdl (AbelianLie.lieHom K L M)).symm.finiteDimensional
  have hmem : φ x y ∈ LieAlgebra.radical K (AbelianLie M ⋊⁅AbelianLie.lieHom K L M⁆ L) :=
    hφ.apply_mem_radical x y
  rw [AbelianLie.radical_eq_ker_projr K L M] at hmem
  exact hmem

/-- Concrete 10-dimensional perfect semidirect-product Lie algebra
`AbelianLie (ShortRootModule 0) ⋊⁅AbelianLie.lieHom ℚ (sl₂ ℚ) (ShortRootModule 0)⁆ sl₂ ℚ`. -/
abbrev ShortRootSemiDirect : Type :=
  AbelianLie (ShortRootModule 0) ⋊⁅AbelianLie.lieHom ℚ (SpecialLinear.sl (Fin 2) ℚ)
    (ShortRootModule 0)⁆ SpecialLinear.sl (Fin 2) ℚ

/-- `ShortRootSemiDirect` is perfect despite having a 7-dimensional abelian radical. -/
theorem derivedSeries_one_shortRootSemiDirect_eq_top :
    LieAlgebra.derivedSeries ℚ ShortRootSemiDirect 1 = ⊤ := by
  have : LieAlgebra.IsKilling ℚ (SpecialLinear.sl (Fin 2) ℚ) := SpecialLinear.isKilling_sl_finTwo
  rw [AbelianLie.derivedSeries_one_semiDirect_eq_top_iff_of_isKilling]
  exact lie_top_shortRootModule_zero_eq_top

/-- The solvable radical of `ShortRootSemiDirect` equals `ker (SemiDirectSum.projr _)`, and every
symmetric Lie biderivation on `ShortRootSemiDirect` projects to `0` on `sl₂ ℚ`. -/
theorem shortRootSemiDirect_radical_and_symmBiderivation :
    LieAlgebra.radical ℚ ShortRootSemiDirect =
      (LieAlgebra.SemiDirectSum.projr
        (AbelianLie.lieHom ℚ (SpecialLinear.sl (Fin 2) ℚ) (ShortRootModule 0))).ker ∧
    ∀ (φ : LieBiderivation ℚ ShortRootSemiDirect ShortRootSemiDirect), φ.IsSymm →
      ∀ x y : ShortRootSemiDirect,
        LieAlgebra.SemiDirectSum.projr
          (AbelianLie.lieHom ℚ (SpecialLinear.sl (Fin 2) ℚ) (ShortRootModule 0)) (φ x y) = 0 := by
  have : LieAlgebra.IsKilling ℚ (SpecialLinear.sl (Fin 2) ℚ) := SpecialLinear.isKilling_sl_finTwo
  exact ⟨AbelianLie.radical_eq_ker_projr ℚ (SpecialLinear.sl (Fin 2) ℚ) (ShortRootModule 0),
    fun _ hφ x y ↦ symmBiderivation_semiDirect_mem_ker_projr hφ x y⟩

end AbelianLieBiderivAndSemiDirect

end Algebra.G2PrimeChevalleyInterop
