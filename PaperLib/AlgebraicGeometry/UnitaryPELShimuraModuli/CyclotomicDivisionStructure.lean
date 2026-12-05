module

public import PaperLib.AlgebraicGeometry.UnitaryPELShimuraModuli.CyclotomicDivisionAlgebra
public import PaperLib.AlgebraicGeometry.UnitaryPELShimuraModuli.SignatureReflexField

import PaperLib.Algebra.CentralSimple.ReducedTrace
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.BilinearForm.BaseChange
import TauCeti.LinearAlgebra.Trace.RestrictScalars
import TauCeti.RingTheory.Semisimple.Trace.Form

/-!
# PEL Complex Structure, Real Splitting, and KHT Signature on `CyclotomicEightDivAlg`

Equips the degree-3 cyclotomic division algebra `CyclotomicEightDivAlg` over `CyclotomicField 8 ℚ`
with its skew-Hermitian alternating form `cyclotomicEightPelForm`, real splitting
`cyclotomicEightRealEquiv : ℝ ⊗[ℚ] B ≃ₐ[ℝ] M₃(ℂ) × M₃(ℂ)`, positive PEL complex structure
`cyclotomicEightComplexJ` (`IsPelComplexStruct`), Hodge eigenspace dimensions `(3, 6)` at `τ₁` and
`(0, 9)` at `τ₂`, KHT signature `(1, 2) × (0, 3)`, and exact reflex field `τ₁(F)`, proved under
standard Lean axioms.

## Main declarations

* `UnitaryPELShimura.cyclotomicEightPsi0`, `UnitaryPELShimura.cyclotomicEightSkewForm`,
  `UnitaryPELShimura.cyclotomicEightPelForm`,
  `UnitaryPELShimura.isPelSymplecticForm_cyclotomicEightPelForm`.
* `UnitaryPELShimura.cyclotomicEightRealEquiv`, `UnitaryPELShimura.cyclotomicEightComplexJ`,
  `UnitaryPELShimura.instIsPelComplexStructCyclotomicEight`.
* `UnitaryPELShimura.cyclotomicEightTauSpace`, `UnitaryPELShimura.cyclotomicEightTauPlusSpace`,
  `UnitaryPELShimura.cyclotomicEightTauMinusSpace`,
  `UnitaryPELShimura.cyclotomicEight_kht_pel_signature`.
-/

public section

open Complex NumberField NumberField.IsCMField
open scoped Matrix TensorProduct

namespace UnitaryPELShimura

/-! ### PEL Symplectic Form, Real Splitting, `J`, and KHT Signature `(1, 2) × (0, 3)` -/

section ArchimedeanPEL

local instance instIsCMFieldCyclotomicEightPEL : IsCMField (CyclotomicField 8 ℚ) :=
  isCMField_cyclotomicEight

private noncomputable def a8L : CyclotomicEightCubicExt :=
  algebraMap (CyclotomicField 8 ℚ) CyclotomicEightCubicExt cyclotomicEightCyclicUnit

private theorem a8L_ne_zero : a8L ≠ 0 :=
  (_root_.map_ne_zero (algebraMap (CyclotomicField 8 ℚ) CyclotomicEightCubicExt)).mpr
    cyclotomicEightCyclicUnit_ne_zero

private noncomputable def psi0L : CyclotomicEightCubicExt :=
  algebraMap (CyclotomicField 8 ℚ) CyclotomicEightCubicExt cyclotomicEightI *
    (cubicExtGen +
      algebraMap (CyclotomicField 8 ℚ) CyclotomicEightCubicExt cyclotomicEightSqrt2 - 2)

/-- Skew-adjoint unit `ψ₀ = i(η + √2 - 2)` in `CyclotomicEightDivAlg`. -/
noncomputable def cyclotomicEightPsi0 : CyclotomicEightDivAlg := ⟨psi0L, 0, 0⟩

/-- Definitional unfolding of `cyclotomicEightPsi0`. -/
theorem cyclotomicEightPsi0_def : cyclotomicEightPsi0 =
    ⟨algebraMap (CyclotomicField 8 ℚ) CyclotomicEightCubicExt cyclotomicEightI *
      (cubicExtGen +
        algebraMap (CyclotomicField 8 ℚ) CyclotomicEightCubicExt cyclotomicEightSqrt2 - 2),
      0, 0⟩ := by
  rw [cyclotomicEightPsi0]; rfl

/-- Constant coordinate of `cyclotomicEightPsi0`. -/
@[simp] theorem cyclotomicEightPsi0_c0 : cyclotomicEightPsi0.c0 =
    algebraMap (CyclotomicField 8 ℚ) CyclotomicEightCubicExt cyclotomicEightI *
      (cubicExtGen +
        algebraMap (CyclotomicField 8 ℚ) CyclotomicEightCubicExt cyclotomicEightSqrt2 - 2) := by
  rw [cyclotomicEightPsi0]; rfl

/-- Degree-1 coordinate of `cyclotomicEightPsi0`. -/
@[simp] theorem cyclotomicEightPsi0_c1 : cyclotomicEightPsi0.c1 = 0 := by
  rw [cyclotomicEightPsi0]

/-- Degree-2 coordinate of `cyclotomicEightPsi0`. -/
@[simp] theorem cyclotomicEightPsi0_c2 : cyclotomicEightPsi0.c2 = 0 := by
  rw [cyclotomicEightPsi0]

/-- Skew-adjointness `ψ₀* = -ψ₀`. -/
theorem cyclotomicEightPsi0_star : star cyclotomicEightPsi0 = -cyclotomicEightPsi0 := by
  ext : 1
  · simp only [CyclotomicEightDivAlg.star_c0, CyclotomicEightDivAlg.neg_c0]
    change cubicConj psi0L = -psi0L
    simp only [psi0L, map_mul, map_sub, map_add, map_ofNat, cubicConj_algebraMap, cubicConj_gen,
      complexConj_cyclotomicEightI, complexConj_cyclotomicEightSqrt2, map_neg]; ring
  · simp
  · simp

/-- Nonvanishing `ψ₀ ≠ 0` in `CyclotomicEightDivAlg`. -/
theorem cyclotomicEightPsi0_ne_zero : cyclotomicEightPsi0 ≠ 0 := fun h ↦ by
  have h0 : psi0L = 0 := by simpa [cyclotomicEightPsi0] using congrArg CyclotomicEightDivAlg.c0 h
  have hi : (algebraMap (CyclotomicField 8 ℚ) CyclotomicEightCubicExt cyclotomicEightI) ≠ 0 :=
    fun h' ↦ by
      have hsq := congrArg (· ^ 2) h'
      rw [← map_pow, cyclotomicEightI_sq, map_neg, map_one, zero_pow (by norm_num)] at hsq
      exact one_ne_zero (neg_eq_zero.mp hsq)
  have hlin : algebraMap (CyclotomicField 8 ℚ) CyclotomicEightCubicExt (cyclotomicEightSqrt2 - 2) +
      algebraMap _ _ (1 : CyclotomicField 8 ℚ) * cubicExtGen +
      algebraMap _ _ (0 : CyclotomicField 8 ℚ) * cubicExtGen ^ 2 = 0 := by
    simp only [map_sub, map_ofNat, map_one, one_mul, map_zero, zero_mul, add_zero]
    linear_combination (mul_eq_zero.mp h0).resolve_left hi
  exact one_ne_zero (linear_indep_cubic hlin).2.1

/-- Canonical skew-Hermitian `B`-sesquilinear form `(x, y) ↦ x * ψ₀ * star y`. -/
noncomputable def cyclotomicEightSkewForm :
    SkewHermitianBForm CyclotomicEightDivAlg CyclotomicEightDivAlg where
  toFun :=
    { toFun := fun x ↦
        { toFun := fun y ↦ x * cyclotomicEightPsi0 * star y
          map_zero' := by simp
          map_add' := fun _ _ ↦ by rw [star_add, mul_add] }
      map_zero' := by ext y : 1; simp
      map_add' := fun _ _ ↦ by ext y : 1; simp [add_mul] }
  map_smul_left' _ _ _ := by simp [smul_eq_mul, mul_assoc]
  map_smul_right' _ _ _ := by dsimp; rw [star_mul, ← mul_assoc]
  skew' _ _ := by
    dsimp; rw [star_mul, star_mul, star_star, cyclotomicEightPsi0_star, neg_mul, mul_neg,
      neg_neg, mul_assoc]
  nondegenerate' _ hx := by
    have h1 := hx 1; dsimp at h1; rw [star_one, mul_one] at h1
    exact (mul_eq_zero.mp h1).resolve_right cyclotomicEightPsi0_ne_zero

/-- Definitional unfolding of `cyclotomicEightSkewForm`. -/
theorem cyclotomicEightSkewForm_def :
    (fun x y : CyclotomicEightDivAlg ↦ cyclotomicEightSkewForm.toFun x y) =
      fun x y ↦ x * cyclotomicEightPsi0 * star y := by
  rw [cyclotomicEightSkewForm]; rfl

/-- Evaluation formula for `cyclotomicEightSkewForm`. -/
@[simp, grind =] theorem cyclotomicEightSkewForm_apply (x y : CyclotomicEightDivAlg) :
    cyclotomicEightSkewForm.toFun x y = x * cyclotomicEightPsi0 * star y := by
  rw [cyclotomicEightSkewForm]; rfl

/-- Canonical skew-Hermitian alternating `ℚ`-form `ψ(x, y) = Tr_{B/ℚ}(x ψ₀ y^*)`. -/
noncomputable def cyclotomicEightPelForm : LinearMap.BilinForm ℚ CyclotomicEightDivAlg :=
  cyclotomicEightSkewForm.traceAltForm

/-- Evaluation formula for `cyclotomicEightPelForm`. -/
theorem cyclotomicEightPelForm_apply (x y : CyclotomicEightDivAlg) :
    cyclotomicEightPelForm x y =
      algTrace ℚ CyclotomicEightDivAlg (x * cyclotomicEightPsi0 * star y) := by
  change cyclotomicEightSkewForm.traceAltForm x y = _
  rw [SkewHermitianBForm.traceAltForm_apply, cyclotomicEightSkewForm_apply]

private theorem algTrace_rat_divAlg_eq (x : CyclotomicEightDivAlg) :
    algTrace ℚ CyclotomicEightDivAlg x = 3 * algTrace ℚ CyclotomicEightCubicExt x.c0 := by
  have _ : Module.Free ℚ CyclotomicEightCubicExt := Module.Free.of_divisionRing ℚ _
  have _ : Module.Free ℚ CyclotomicEightDivAlg := Module.Free.of_divisionRing ℚ _
  let ι := Module.Free.ChooseBasisIndex ℚ CyclotomicEightCubicExt
  let b := Module.Free.chooseBasis ℚ CyclotomicEightCubicExt
  let e : CyclotomicEightDivAlg ≃ₗ[ℚ] (Fin 3 → CyclotomicEightCubicExt) :=
    { toFun := fun y ↦ ![y.c0, y.c1, y.c2], invFun := fun v ↦ ⟨v 0, v 1, v 2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun v ↦ by ext k; fin_cases k <;> rfl
      map_add' := fun _ _ ↦ by ext k; fin_cases k <;> simp
      map_smul' := fun q y ↦ by
        funext k; fin_cases k <;> exact IsScalarTower.algebraMap_smul (CyclotomicField 8 ℚ) q _ }
  let bB : Module.Basis ((_ : Fin 3) × ι) ℚ CyclotomicEightDivAlg :=
    (Pi.basis (fun _ : Fin 3 ↦ b)).map e.symm
  have hdiag (k : Fin 3) :
      (∑ i : ι, bB.repr (x * bB ⟨k, i⟩) ⟨k, i⟩) = ∑ i : ι, b.repr (x.c0 * b i) i := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hk (j : Fin 3) : e.symm (Pi.single j (b i)) =
        if j = 0 then ⟨b i, 0, 0⟩ else if j = 1 then ⟨0, b i, 0⟩ else ⟨0, 0, b i⟩ :=
      e.injective <| by
        rw [e.apply_symm_apply]
        fin_cases j <;> [change Pi.single 0 (b i) = ![b i, 0, 0];
          change Pi.single 1 (b i) = ![0, b i, 0]; change Pi.single 2 (b i) = ![0, 0, b i]] <;>
          (ext m; fin_cases m <;> simp)
    change ((Pi.basis (fun _ : Fin 3 ↦ b)).repr (e (x * e.symm (Pi.basis (fun _ : Fin 3 ↦ b)
      ⟨k, i⟩))) ⟨k, i⟩) = _
    rw [Pi.basis_repr, Pi.basis_apply, hk]
    fin_cases k
    · change b.repr (x * ⟨b i, 0, 0⟩).c0 i = _; simp
    · change b.repr (x * ⟨0, b i, 0⟩).c1 i = _; simp
    · change b.repr (x * ⟨0, 0, b i⟩).c2 i = _; simp
  rw [algTrace_apply, LinearMap.trace_eq_matrix_trace ℚ bB, algTrace_apply,
    LinearMap.trace_eq_matrix_trace ℚ b]
  simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply,
    _root_.Algebra.coe_lmul_eq_mul, LinearMap.mul_apply', Fintype.sum_sigma, Fin.sum_univ_three]
  change (∑ i : ι, bB.repr (x * bB ⟨0, i⟩) ⟨0, i⟩) +
      (∑ i : ι, bB.repr (x * bB ⟨1, i⟩) ⟨1, i⟩) +
      (∑ i : ι, bB.repr (x * bB ⟨2, i⟩) ⟨2, i⟩) = 3 * ∑ i : ι, b.repr (x.c0 * b i) i
  rw [hdiag 0, hdiag 1, hdiag 2]; ring

private theorem algTrace_rat_cubicConj (y : CyclotomicEightCubicExt) :
    algTrace ℚ CyclotomicEightCubicExt (cubicConj y) = algTrace ℚ CyclotomicEightCubicExt y := by
  let conjL : CyclotomicEightCubicExt ≃ₗ[ℚ] CyclotomicEightCubicExt :=
    { toFun := cubicConj, invFun := cubicConj, left_inv := cubicConj_cubicConj
      right_inv := cubicConj_cubicConj, map_add' := cubicConj.map_add
      map_smul' := fun q w ↦ by
        change cubicConj (algebraMap ℚ _ q • w) = algebraMap ℚ _ q • cubicConj w
        simp [Algebra.smul_def, IsScalarTower.algebraMap_apply ℚ (CyclotomicField 8 ℚ)
          CyclotomicEightCubicExt, eq_ratCast] }
  have hconj : conjL.conj (Algebra.lmul ℚ CyclotomicEightCubicExt y) =
      Algebra.lmul ℚ CyclotomicEightCubicExt (cubicConj y) := LinearMap.ext fun w ↦ by
    change cubicConj (y * cubicConj w) = cubicConj y * w; rw [map_mul, cubicConj_cubicConj]
  rw [algTrace_apply, algTrace_apply, ← hconj, LinearMap.trace_conj']

private theorem algTrace_rat_divAlg_star (z : CyclotomicEightDivAlg) :
    algTrace ℚ CyclotomicEightDivAlg (star z) = algTrace ℚ CyclotomicEightDivAlg z := by
  rw [algTrace_rat_divAlg_eq, CyclotomicEightDivAlg.star_c0, algTrace_rat_cubicConj,
    ← algTrace_rat_divAlg_eq]

/-- Symplectic PEL form property for `cyclotomicEightPelForm`. -/
theorem isPelSymplecticForm_cyclotomicEightPelForm :
    IsPelSymplecticForm CyclotomicEightDivAlg cyclotomicEightPelForm := by
  have _ : IsArtinianRing CyclotomicEightDivAlg := IsArtinianRing.of_finite ℚ CyclotomicEightDivAlg
  have hreg : (algTraceForm ℚ CyclotomicEightDivAlg).Nondegenerate := by
    have heq : algTraceForm ℚ CyclotomicEightDivAlg =
        _root_.Algebra.regularTraceForm ℚ CyclotomicEightDivAlg := by
      ext x y; rw [algTraceForm_apply, algTrace_apply, _root_.Algebra.regularTraceForm_apply]
    exact heq ▸ TauCeti.nondegenerate_regularTraceForm
  exact cyclotomicEightSkewForm.isPelSymplecticForm_traceAltForm hreg algTrace_rat_divAlg_star

private noncomputable def matRep (φ : CyclotomicField 8 ℚ →+* ℂ) (x : CyclotomicEightDivAlg) :
    Matrix (Fin 3) (Fin 3) ℂ :=
  !![cubicEmb φ 0 x.c0, cubicEmb φ 0 x.c1, cubicEmb φ 0 x.c2;
    φ cyclotomicEightCyclicUnit * cubicEmb φ 1 x.c2, cubicEmb φ 1 x.c0, cubicEmb φ 1 x.c1;
    φ cyclotomicEightCyclicUnit * cubicEmb φ 2 x.c1,
      φ cyclotomicEightCyclicUnit * cubicEmb φ 2 x.c2, cubicEmb φ 2 x.c0]

private noncomputable def matRepHom (φ : CyclotomicField 8 ℚ →+* ℂ) :
    CyclotomicEightDivAlg →+* Matrix (Fin 3) (Fin 3) ℂ where
  toFun := matRep φ
  map_one' := by ext i j; fin_cases i <;> fin_cases j <;> simp [matRep]
  map_mul' x y := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [matRep, Matrix.mul_apply, Fin.sum_univ_three, cubicEmb_algebraMap, cubicEmb_sigma] <;>
      ring
  map_zero' := by ext i j; fin_cases i <;> fin_cases j <;> simp [matRep]
  map_add' x y := by ext i j; fin_cases i <;> fin_cases j <;> simp [matRep] <;> ring

private theorem matRepHom_star (φ : CyclotomicField 8 ℚ →+* ℂ) (x : CyclotomicEightDivAlg) :
    matRepHom φ (star x) = (matRepHom φ x)ᴴ := by
  have ha_star : star (φ cyclotomicEightCyclicUnit) = (φ cyclotomicEightCyclicUnit)⁻¹ := by
    change starRingEnd ℂ (φ cyclotomicEightCyclicUnit) = _
    rw [← complexEmbedding_complexConj, complexConj_cyclotomicEightCyclicUnit, map_inv₀]
  have ha_ne : φ cyclotomicEightCyclicUnit ≠ 0 :=
    (_root_.map_ne_zero φ).mpr cyclotomicEightCyclicUnit_ne_zero
  ext i j; fin_cases i <;> fin_cases j <;> simp [matRepHom, matRep, cubicEmb_algebraMap,
    cubicEmb_conj, cubicEmb_sigma, ha_star] <;> field_simp [ha_ne]

private theorem matRepHom_algebraMap (φ : CyclotomicField 8 ℚ →+* ℂ)
    (a : CyclotomicField 8 ℚ) :
    matRepHom φ (algebraMap (CyclotomicField 8 ℚ) CyclotomicEightDivAlg a) =
      Matrix.scalar (Fin 3) (φ a) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [matRepHom, matRep, cubicEmb_algebraMap,
    Matrix.scalar_apply]

private theorem matRepHom_psi0 (φ : CyclotomicField 8 ℚ →+* ℂ)
    (hφi : φ cyclotomicEightI = Complex.I) :
    matRepHom φ cyclotomicEightPsi0 =
      Complex.I • Matrix.diagonal (fun k ↦ (cubicRoot k : ℂ) + φ cyclotomicEightSqrt2 - 2) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [matRepHom, matRep, cyclotomicEightPsi0_c0,
    cyclotomicEightPsi0_c1, cyclotomicEightPsi0_c2, cubicEmb_algebraMap, cubicEmb_gen, hφi,
    map_ofNat]

private theorem cubicRoot_diff_eq {i j : Fin 3} (hij : i < j) :
    cubicRoot i ^ 2 + cubicRoot i * cubicRoot j + cubicRoot j ^ 2 +
      cubicRoot i + cubicRoot j - 4 = 0 :=
  (mul_eq_zero.mp (by linear_combination cubicRoot_poly i - cubicRoot_poly j)).resolve_left
    (sub_ne_zero.mpr (cubicRoot_strictMono hij).ne)

private theorem cubicRoot_sum : cubicRoot 0 + cubicRoot 1 + cubicRoot 2 = -1 := by
  have e02 : cubicRoot 0 + cubicRoot 1 + cubicRoot 2 + 1 = 0 := (mul_eq_zero.mp (by
    linear_combination cubicRoot_diff_eq (by decide : (0 : Fin 3) < 1) -
      cubicRoot_diff_eq (by decide : (1 : Fin 3) < 2))).resolve_left
    (sub_ne_zero.mpr (cubicRoot_strictMono (by decide : (0 : Fin 3) < 2)).ne)
  linarith

private theorem cubicRoot_sq_sum : cubicRoot 0 ^ 2 + cubicRoot 1 ^ 2 + cubicRoot 2 ^ 2 = 9 := by
  have hs := cubicRoot_sum
  have hs_sq : (cubicRoot 0 + cubicRoot 1 + cubicRoot 2 + 1) ^ 2 = 0 := by rw [hs]; norm_num
  linear_combination 2 * cubicRoot_diff_eq (by decide : (0 : Fin 3) < 1) +
    (2 * cubicRoot 2) * hs - hs_sq

private theorem matRepHom_trace (φ : CyclotomicField 8 ℚ →+* ℂ) (x : CyclotomicEightDivAlg)
    {c₀ c₁ c₂ : CyclotomicField 8 ℚ}
    (hx : x.c0 = algebraMap _ CyclotomicEightCubicExt c₀ +
      algebraMap _ CyclotomicEightCubicExt c₁ * cubicExtGen +
      algebraMap _ CyclotomicEightCubicExt c₂ * cubicExtGen ^ 2) :
    (matRepHom φ x).trace = φ (3 * c₀ - c₁ + 9 * c₂) := by
  have hs : (cubicRoot 0 : ℂ) + cubicRoot 1 + cubicRoot 2 = -1 := by exact_mod_cast cubicRoot_sum
  have hsq : (cubicRoot 0 : ℂ) ^ 2 + (cubicRoot 1 : ℂ) ^ 2 + (cubicRoot 2 : ℂ) ^ 2 = 9 := by
    exact_mod_cast cubicRoot_sq_sum
  rw [Matrix.trace, Fin.sum_univ_three]
  change cubicEmb φ 0 x.c0 + cubicEmb φ 1 x.c0 + cubicEmb φ 2 x.c0 = φ (3 * c₀ - c₁ + 9 * c₂)
  simp only [hx, map_add, map_mul, map_pow, cubicEmb_algebraMap, cubicEmb_gen, map_sub,
    map_ofNat]
  linear_combination (φ c₁) * hs + (φ c₂) * hsq

private noncomputable def cubicBasisF :
    Module.Basis (Fin 3) (CyclotomicField 8 ℚ) CyclotomicEightCubicExt :=
  Module.Basis.mk (v := ![1, cubicExtGen, cubicExtGen ^ 2])
    (by
      rw [Fintype.linearIndependent_iff]; intro g hg i
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Algebra.smul_def, mul_one] at hg
      have h := linear_indep_cubic hg; fin_cases i <;> [exact h.1; exact h.2.1; exact h.2.2])
    (by
      intro x _; obtain ⟨c₀, c₁, c₂, rfl⟩ := cubicExt_basis_decomp x
      let v : Fin 3 → CyclotomicEightCubicExt := ![1, cubicExtGen, cubicExtGen ^ 2]
      rw [show algebraMap (CyclotomicField 8 ℚ) CyclotomicEightCubicExt c₀ +
          algebraMap _ _ c₁ * cubicExtGen + algebraMap _ _ c₂ * cubicExtGen ^ 2 =
          c₀ • v 0 + c₁ • v 1 + c₂ • v 2 by simp [v, Algebra.smul_def]]
      exact add_mem (add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩)))

private theorem algTrace_F_cubicExt {c₀ c₁ c₂ : CyclotomicField 8 ℚ}
    {y : CyclotomicEightCubicExt}
    (hy : y = algebraMap _ CyclotomicEightCubicExt c₀ +
      algebraMap _ CyclotomicEightCubicExt c₁ * cubicExtGen +
      algebraMap _ CyclotomicEightCubicExt c₂ * cubicExtGen ^ 2) :
    algTrace (CyclotomicField 8 ℚ) CyclotomicEightCubicExt y = 3 * c₀ - c₁ + 9 * c₂ := by
  have hb : cubicBasisF 0 = 1 ∧ cubicBasisF 1 = cubicExtGen ∧ cubicBasisF 2 = cubicExtGen ^ 2 := by
    simp [cubicBasisF]
  have hrep (a₀ a₁ a₂ : CyclotomicField 8 ℚ) (k : Fin 3) :
      cubicBasisF.repr (a₀ • cubicBasisF 0 + a₁ • cubicBasisF 1 + a₂ • cubicBasisF 2) k =
        ![a₀, a₁, a₂] k := by
    simp only [map_add, map_smul, Module.Basis.repr_self, Finsupp.coe_add, Finsupp.coe_smul,
      Pi.add_apply, Pi.smul_apply, Finsupp.single_apply, smul_eq_mul]; fin_cases k <;> simp
  have h0 : y * cubicBasisF 0 = c₀ • cubicBasisF 0 + c₁ • cubicBasisF 1 + c₂ • cubicBasisF 2 := by
    simp only [hy, hb.1, hb.2.1, hb.2.2, Algebra.smul_def, mul_one]
  have h1 : y * cubicBasisF 1 =
      (-c₂) • cubicBasisF 0 + (c₀ + 4 * c₂) • cubicBasisF 1 + (c₁ - c₂) • cubicBasisF 2 := by
    simp only [hy, hb.1, hb.2.1, hb.2.2, Algebra.smul_def, map_neg, map_add, map_sub, map_mul,
      map_ofNat]; linear_combination (algebraMap _ CyclotomicEightCubicExt c₂) * cubicExtGen_poly
  have h2 : y * cubicBasisF 2 = (c₂ - c₁) • cubicBasisF 0 +
      (4 * c₁ - 5 * c₂) • cubicBasisF 1 + (c₀ - c₁ + 5 * c₂) • cubicBasisF 2 := by
    simp only [hy, hb.1, hb.2.1, hb.2.2, Algebra.smul_def, map_add, map_sub, map_mul, map_ofNat]
    linear_combination (algebraMap _ CyclotomicEightCubicExt c₁ +
      algebraMap _ CyclotomicEightCubicExt c₂ * (cubicExtGen - 1)) * cubicExtGen_poly
  rw [algTrace_apply, LinearMap.trace_eq_matrix_trace _ cubicBasisF]
  simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply,
    _root_.Algebra.coe_lmul_eq_mul, LinearMap.mul_apply', Fin.sum_univ_three,
    h0, h1, h2, hrep, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring

private theorem algTrace_rat_cyclotomicEight_eq (a : CyclotomicField 8 ℚ) :
    (_root_.Algebra.trace ℚ (CyclotomicField 8 ℚ) a : ℝ) =
      2 * ((cyclotomicEightEmb₁ a).re + (cyclotomicEightEmb₂ a).re) := by
  classical
  have htr := congrArg Complex.re (isCMType_cyclotomicEightCMType.cmTrace_add_conj_eq_trace a)
  have hcm : cmTrace cyclotomicEightCMType a =
      cyclotomicEightEmb₁ a + cyclotomicEightEmb₂ a := by
    rw [cmTrace_apply, cyclotomicEightCMType_def]
    exact Finset.sum_pair cyclotomicEightEmb₁_ne_emb₂
  rw [hcm, eq_ratCast] at htr
  simp only [Complex.add_re, Complex.conj_re, Complex.ratCast_re] at htr
  linarith

private theorem algTrace_rat_divAlg_eq_six_re (x : CyclotomicEightDivAlg) :
    (algTrace ℚ CyclotomicEightDivAlg x : ℝ) =
      6 * ((matRepHom cyclotomicEightEmb₁ x).trace.re +
        (matRepHom cyclotomicEightEmb₂ x).trace.re) := by
  obtain ⟨c₀, c₁, c₂, hx⟩ := cubicExt_basis_decomp x.c0
  have h1 : algTrace ℚ CyclotomicEightCubicExt x.c0 =
      _root_.Algebra.trace ℚ (CyclotomicField 8 ℚ) (3 * c₀ - c₁ + 9 * c₂) := by
    have hres :
        (_root_.Algebra.lmul (CyclotomicField 8 ℚ) CyclotomicEightCubicExt x.c0).restrictScalars
          ℚ = _root_.Algebra.lmul ℚ CyclotomicEightCubicExt x.c0 := rfl
    rw [algTrace_apply, ← hres, LinearMap.trace_restrictScalars, ← algTrace_apply,
      algTrace_F_cubicExt hx]
  rw [algTrace_rat_divAlg_eq, h1, Rat.cast_mul, Rat.cast_ofNat, algTrace_rat_cyclotomicEight_eq,
    matRepHom_trace _ _ hx, matRepHom_trace _ _ hx]
  ring

private noncomputable def toRealMatProd :
    (ℝ ⊗[ℚ] CyclotomicEightDivAlg) →ₐ[ℝ]
      Matrix (Fin 3) (Fin 3) ℂ × Matrix (Fin 3) (Fin 3) ℂ :=
  Algebra.TensorProduct.lift (Algebra.ofId ℝ _)
    { toFun := fun x ↦ (matRepHom cyclotomicEightEmb₁ x, matRepHom cyclotomicEightEmb₂ x)
      map_one' := by simp [map_one]
      map_mul' := fun _ _ ↦ by simp [map_mul]
      map_zero' := by simp [map_zero]
      map_add' := fun _ _ ↦ by simp [map_add]
      commutes' := fun q ↦ by
        apply Prod.ext <;>
          (dsimp; rw [IsScalarTower.algebraMap_apply ℚ (CyclotomicField 8 ℚ) CyclotomicEightDivAlg,
            matRepHom_algebraMap, eq_ratCast]; ext i j
           simp only [Matrix.scalar_apply, Matrix.algebraMap_eq_diagonal, Matrix.diagonal_apply,
             Pi.algebraMap_apply, eq_ratCast, map_ratCast]) }
    (fun r _ ↦ show Commute ((Algebra.ofId ℝ _) r) _ by
      rw [Algebra.ofId_apply]; exact Algebra.commutes r _)

@[simp] private theorem toRealMatProd_tmul (r : ℝ) (x : CyclotomicEightDivAlg) :
    toRealMatProd (r ⊗ₜ[ℚ] x) =
      ((r : ℂ) • matRepHom cyclotomicEightEmb₁ x, (r : ℂ) • matRepHom cyclotomicEightEmb₂ x) := by
  rw [toRealMatProd, Algebra.TensorProduct.lift_tmul]
  apply Prod.ext <;>
    simp only [AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
      Algebra.ofId_apply, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul] <;>
    ext i j <;> simp [Complex.real_smul]

private theorem rosatiBaseChange_eq_six_re (u v : ℝ ⊗[ℚ] CyclotomicEightDivAlg) :
    (rosatiTraceForm CyclotomicEightDivAlg).baseChange ℝ u v =
      6 * (((toRealMatProd u).1 * (toRealMatProd v).1ᴴ).trace.re +
        ((toRealMatProd u).2 * (toRealMatProd v).2ᴴ).trace.re) := by
  induction u using TensorProduct.inductionOn with
  | tmul r₁ x =>
    induction v using TensorProduct.inductionOn with
    | tmul r₂ y =>
      rw [LinearMap.BilinForm.baseChange_tmul, Algebra.smul_def, eq_ratCast, rosatiTraceForm_apply,
        algTrace_rat_divAlg_eq_six_re, map_mul, map_mul, matRepHom_star, matRepHom_star,
        toRealMatProd_tmul, toRealMatProd_tmul]
      simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.conjTranspose_smul, Complex.star_def,
        Complex.conj_ofReal, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]; ring
    | add y₁ y₂ hy₁ hy₂ =>
      simp only [map_add, Prod.fst_add, Prod.snd_add, Matrix.conjTranspose_add,
        Matrix.trace_add, Complex.add_re, mul_add] at hy₁ hy₂ ⊢; linarith
  | add x₁ x₂ hx₁ hx₂ =>
    simp only [map_add, LinearMap.add_apply, Prod.fst_add, Prod.snd_add, Matrix.add_mul,
      Matrix.trace_add, Complex.add_re, mul_add] at hx₁ hx₂ ⊢; linarith

/-- Real splitting `ℝ ⊗[ℚ] B ≃ₐ[ℝ] M₃(ℂ) × M₃(ℂ)` along `(τ₁, τ₂)`. -/
noncomputable def cyclotomicEightRealEquiv :
    (ℝ ⊗[ℚ] CyclotomicEightDivAlg) ≃ₐ[ℝ]
      Matrix (Fin 3) (Fin 3) ℂ × Matrix (Fin 3) (Fin 3) ℂ := by
  have _ : Module.Free ℚ CyclotomicEightDivAlg := Module.Free.of_divisionRing ℚ _
  have hfin : Module.finrank ℝ (ℝ ⊗[ℚ] CyclotomicEightDivAlg) =
      Module.finrank ℝ (Matrix (Fin 3) (Fin 3) ℂ × Matrix (Fin 3) (Fin 3) ℂ) := by
    rw [Module.finrank_baseChange, ← Module.finrank_mul_finrank ℚ (CyclotomicField 8 ℚ),
      finrank_cyclotomicEight, finrank_F_cyclotomicEightDivAlg, Module.finrank_prod,
      Module.finrank_matrix, Complex.finrank_real_complex]; norm_num
  have hinj : Function.Injective toRealMatProd := by
    rw [injective_iff_map_eq_zero]; intro u hu; by_contra hu0
    have hpos := ((LinearMap.BilinForm.posDef_toQuadraticMap_baseChange_iff (K := ℝ)
      (rosatiTraceForm CyclotomicEightDivAlg)).mpr fun _ hx ↦ rosatiTraceForm_self_pos hx) u hu0
    rw [LinearMap.BilinMap.toQuadraticMap_apply, rosatiBaseChange_eq_six_re, hu] at hpos
    simp at hpos
  exact AlgEquiv.ofBijective toRealMatProd
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin
      (f := toRealMatProd.toLinearMap)).mp hinj⟩

/-- Evaluation of `cyclotomicEightRealEquiv` on pure tensors `r ⊗ₜ[ℚ] x`. -/
@[simp] theorem cyclotomicEightRealEquiv_tmul (r : ℝ) (x : CyclotomicEightDivAlg) :
    cyclotomicEightRealEquiv (r ⊗ₜ[ℚ] x) =
      ((r : ℂ) • !![cubicEmb cyclotomicEightEmb₁ 0 x.c0,
          cubicEmb cyclotomicEightEmb₁ 0 x.c1, cubicEmb cyclotomicEightEmb₁ 0 x.c2;
          cyclotomicEightEmb₁ cyclotomicEightCyclicUnit * cubicEmb cyclotomicEightEmb₁ 1 x.c2,
          cubicEmb cyclotomicEightEmb₁ 1 x.c0, cubicEmb cyclotomicEightEmb₁ 1 x.c1;
          cyclotomicEightEmb₁ cyclotomicEightCyclicUnit * cubicEmb cyclotomicEightEmb₁ 2 x.c1,
          cyclotomicEightEmb₁ cyclotomicEightCyclicUnit * cubicEmb cyclotomicEightEmb₁ 2 x.c2,
          cubicEmb cyclotomicEightEmb₁ 2 x.c0],
        (r : ℂ) • !![cubicEmb cyclotomicEightEmb₂ 0 x.c0,
          cubicEmb cyclotomicEightEmb₂ 0 x.c1, cubicEmb cyclotomicEightEmb₂ 0 x.c2;
          cyclotomicEightEmb₂ cyclotomicEightCyclicUnit * cubicEmb cyclotomicEightEmb₂ 1 x.c2,
          cubicEmb cyclotomicEightEmb₂ 1 x.c0, cubicEmb cyclotomicEightEmb₂ 1 x.c1;
          cyclotomicEightEmb₂ cyclotomicEightCyclicUnit * cubicEmb cyclotomicEightEmb₂ 2 x.c1,
          cyclotomicEightEmb₂ cyclotomicEightCyclicUnit * cubicEmb cyclotomicEightEmb₂ 2 x.c2,
          cubicEmb cyclotomicEightEmb₂ 2 x.c0]) :=
  toRealMatProd_tmul r x

private theorem cyclotomicEightRealEquiv_tmul_mat (r : ℝ) (x : CyclotomicEightDivAlg) :
    cyclotomicEightRealEquiv (r ⊗ₜ[ℚ] x) =
      ((r : ℂ) • matRepHom cyclotomicEightEmb₁ x,
        (r : ℂ) • matRepHom cyclotomicEightEmb₂ x) := toRealMatProd_tmul r x

private noncomputable def pelDiag1 : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.diagonal (fun k ↦ (cubicRoot k : ℂ) + cyclotomicEightEmb₁ cyclotomicEightSqrt2 - 2)

private noncomputable def pelDiag2 : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.diagonal (fun k ↦ (cubicRoot k : ℂ) + cyclotomicEightEmb₂ cyclotomicEightSqrt2 - 2)

private noncomputable def jMatPair : Matrix (Fin 3) (Fin 3) ℂ × Matrix (Fin 3) (Fin 3) ℂ :=
  (Complex.I • Matrix.diagonal ![-1, -1, 1], Complex.I • Matrix.diagonal ![-1, -1, -1])

private theorem cyclotomicEightPelForm_baseChange_eq (u v : ℝ ⊗[ℚ] CyclotomicEightDivAlg) :
    cyclotomicEightPelForm.baseChange ℝ u v =
      6 * ((Complex.I * ((cyclotomicEightRealEquiv u).1 * pelDiag1 *
          (cyclotomicEightRealEquiv v).1ᴴ).trace).re +
        (Complex.I * ((cyclotomicEightRealEquiv u).2 * pelDiag2 *
          (cyclotomicEightRealEquiv v).2ᴴ).trace).re) := by
  induction u using TensorProduct.inductionOn with
  | tmul r₁ x =>
    induction v using TensorProduct.inductionOn with
    | tmul r₂ y =>
      rw [LinearMap.BilinForm.baseChange_tmul, Algebra.smul_def, eq_ratCast,
        cyclotomicEightPelForm_apply, algTrace_rat_divAlg_eq_six_re]
      simp only [map_mul, matRepHom_psi0 _ cyclotomicEightEmb₁_i,
        matRepHom_psi0 _ cyclotomicEightEmb₂_i, matRepHom_star, cyclotomicEightRealEquiv_tmul_mat,
        pelDiag1, pelDiag2, Matrix.smul_mul, Matrix.mul_smul, Matrix.conjTranspose_smul,
        Complex.star_def, Complex.conj_ofReal, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
        Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, one_mul, sub_zero, add_zero]
      ring
    | add y₁ y₂ hy₁ hy₂ =>
      simp only [map_add, Prod.fst_add, Prod.snd_add, Matrix.conjTranspose_add,
        Matrix.trace_add, Complex.add_re, mul_add] at hy₁ hy₂ ⊢; linarith
  | add x₁ x₂ hx₁ hx₂ =>
    simp only [map_add, LinearMap.add_apply, Prod.fst_add, Prod.snd_add, Matrix.add_mul,
      Matrix.trace_add, Complex.add_re, mul_add] at hx₁ hx₂ ⊢; linarith

/-- PEL complex structure `J` on `ℝ ⊗[ℚ] CyclotomicEightDivAlg`, acting by right multiplication
by `(I • diag(-1, -1, 1), I • diag(-1, -1, -1))` under `cyclotomicEightRealEquiv`. -/
noncomputable def cyclotomicEightComplexJ :
    (ℝ ⊗[ℚ] CyclotomicEightDivAlg) →ₗ[ℝ] (ℝ ⊗[ℚ] CyclotomicEightDivAlg) :=
  LinearMap.mulRight ℝ (cyclotomicEightRealEquiv.symm jMatPair)

/-- Evaluation of `cyclotomicEightComplexJ` via `cyclotomicEightRealEquiv`. -/
theorem cyclotomicEightComplexJ_apply (u : ℝ ⊗[ℚ] CyclotomicEightDivAlg) :
    cyclotomicEightComplexJ u = u * cyclotomicEightRealEquiv.symm
      (Complex.I • Matrix.diagonal ![-1, -1, 1], Complex.I • Matrix.diagonal ![-1, -1, -1]) := by
  rw [cyclotomicEightComplexJ]; rfl

/-- Action of `cyclotomicEightComplexJ` under the real splitting `cyclotomicEightRealEquiv`. -/
theorem cyclotomicEightRealEquiv_complexJ (u : ℝ ⊗[ℚ] CyclotomicEightDivAlg) :
    cyclotomicEightRealEquiv (cyclotomicEightComplexJ u) =
      ((cyclotomicEightRealEquiv u).1 * (Complex.I • Matrix.diagonal ![-1, -1, 1]),
        (cyclotomicEightRealEquiv u).2 * (Complex.I • Matrix.diagonal ![-1, -1, -1])) := by
  change cyclotomicEightRealEquiv (u * cyclotomicEightRealEquiv.symm jMatPair) = _
  rw [map_mul, cyclotomicEightRealEquiv.apply_symm_apply]; rfl

private theorem leftMulRatEnd_baseChange_apply (b : CyclotomicEightDivAlg)
    (u : ℝ ⊗[ℚ] CyclotomicEightDivAlg) :
    (leftMulRatEnd b).baseChange ℝ u = ((1 : ℝ) ⊗ₜ[ℚ] b) * u := by
  induction u using TensorProduct.inductionOn with
  | tmul r x => simp only [LinearMap.baseChange_tmul, leftMulRatEnd_apply, smul_eq_mul,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  | add _ _ hx hy => rw [map_add, mul_add, hx, hy]

private theorem trace_diag_conj_re (X D J : Matrix (Fin 3) (Fin 3) ℂ) (w : Fin 3 → ℝ)
    (hDJ : Complex.I • (D * Jᴴ) = Matrix.diagonal (fun k ↦ (w k : ℂ))) :
    (Complex.I * (X * D * (X * J)ᴴ).trace).re =
      ∑ i : Fin 3, ∑ k : Fin 3, w k * Complex.normSq (X i k) := by
  have hprod : Complex.I * (X * D * (X * J)ᴴ).trace =
      ∑ i : Fin 3, ∑ k : Fin 3, (w k : ℂ) * (X i k * starRingEnd ℂ (X i k)) := by
    rw [Matrix.conjTranspose_mul, show X * D * (Jᴴ * Xᴴ) = X * (D * Jᴴ) * Xᴴ by
        simp [Matrix.mul_assoc], ← smul_eq_mul (a := Complex.I), ← Matrix.trace_smul,
      show Complex.I • (X * (D * Jᴴ) * Xᴴ) = X * (Complex.I • (D * Jᴴ)) * Xᴴ by
        simp only [Matrix.smul_mul, Matrix.mul_smul], hDJ]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply,
      Matrix.conjTranspose_apply, Complex.star_def]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
  rw [hprod]; simp only [Complex.re_sum, Complex.mul_conj, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]

private theorem sum_normSq_nonneg {w : Fin 3 → ℝ} (hw : ∀ k, 0 < w k)
    (X : Matrix (Fin 3) (Fin 3) ℂ) :
    0 ≤ ∑ i : Fin 3, ∑ k : Fin 3, w k * Complex.normSq (X i k) :=
  Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (hw k).le (Complex.normSq_nonneg _)

private theorem sum_normSq_pos {w : Fin 3 → ℝ} (hw : ∀ k, 0 < w k)
    {X : Matrix (Fin 3) (Fin 3) ℂ} (hX : X ≠ 0) :
    0 < ∑ i : Fin 3, ∑ k : Fin 3, w k * Complex.normSq (X i k) := by
  obtain ⟨i₀, k₀, hik⟩ : ∃ i k, X i k ≠ 0 := by
    by_contra h0; push Not at h0; exact hX (Matrix.ext h0)
  exact lt_of_lt_of_le (mul_pos (hw k₀) (Complex.normSq_pos.mpr hik))
    (le_trans (Finset.single_le_sum (fun k _ ↦ mul_nonneg (hw k).le (Complex.normSq_nonneg _))
      (Finset.mem_univ k₀)) (Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun k _ ↦
        mul_nonneg (hw k).le (Complex.normSq_nonneg _)) (Finset.mem_univ i₀)))

/-- `IsPelComplexStruct` instance on `CyclotomicEightDivAlg` with `cyclotomicEightPelForm`
and `cyclotomicEightComplexJ`. -/
instance instIsPelComplexStructCyclotomicEight :
    IsPelComplexStruct (CyclotomicField 8 ℚ) CyclotomicEightDivAlg
      cyclotomicEightPelForm cyclotomicEightComplexJ where
  nontrivial := inferInstance
  finite_rat := inferInstance
  secondKind := inferInstance
  positiveInv := inferInstance
  symp := isPelSymplecticForm_cyclotomicEightPelForm
  sq := LinearMap.ext fun u ↦ cyclotomicEightRealEquiv.injective <| by
    rw [LinearMap.comp_apply, cyclotomicEightRealEquiv_complexJ, cyclotomicEightRealEquiv_complexJ,
      LinearMap.neg_apply, LinearMap.id_apply, map_neg]
    have hj1 : (Complex.I • Matrix.diagonal ![-1, -1, 1] : Matrix (Fin 3) (Fin 3) ℂ) *
        (Complex.I • Matrix.diagonal ![-1, -1, 1]) = -1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp
    have hj2 : (Complex.I • Matrix.diagonal ![-1, -1, -1] : Matrix (Fin 3) (Fin 3) ℂ) *
        (Complex.I • Matrix.diagonal ![-1, -1, -1]) = -1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp
    apply Prod.ext
    · dsimp only; rw [mul_assoc, hj1, mul_neg_one, Prod.fst_neg]
    · dsimp only; rw [mul_assoc, hj2, mul_neg_one, Prod.snd_neg]
  comm b := LinearMap.ext fun u ↦ by
    simp only [mul_apply_eq_comp, leftMulRatEnd_baseChange_apply,
      cyclotomicEightComplexJ, LinearMap.mulRight_apply]; exact mul_assoc _ _ _
  isometry u v := by
    rw [cyclotomicEightPelForm_baseChange_eq, cyclotomicEightPelForm_baseChange_eq,
      cyclotomicEightRealEquiv_complexJ, cyclotomicEightRealEquiv_complexJ]
    have hj1 : jMatPair.1 * pelDiag1 * jMatPair.1ᴴ = pelDiag1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [jMatPair, pelDiag1, ← mul_assoc, Complex.I_mul_I]
    have hj2 : jMatPair.2 * pelDiag2 * jMatPair.2ᴴ = pelDiag2 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [jMatPair, pelDiag2, ← mul_assoc, Complex.I_mul_I]
    have h1 (X : Matrix (Fin 3) (Fin 3) ℂ) :
        jMatPair.1 * (pelDiag1 * (jMatPair.1ᴴ * X)) = pelDiag1 * X := by
      simpa only [Matrix.mul_assoc] using congrArg (· * X) hj1
    have h2 (X : Matrix (Fin 3) (Fin 3) ℂ) :
        jMatPair.2 * (pelDiag2 * (jMatPair.2ᴴ * X)) = pelDiag2 * X := by
      simpa only [Matrix.mul_assoc] using congrArg (· * X) hj2
    change 6 * ((Complex.I * ((cyclotomicEightRealEquiv u).1 * jMatPair.1 * pelDiag1 *
        ((cyclotomicEightRealEquiv v).1 * jMatPair.1)ᴴ).trace).re +
      (Complex.I * ((cyclotomicEightRealEquiv u).2 * jMatPair.2 * pelDiag2 *
        ((cyclotomicEightRealEquiv v).2 * jMatPair.2)ᴴ).trace).re) = _
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc, h1, h2]
  pos u hu := by
    rw [cyclotomicEightPelForm_baseChange_eq, cyclotomicEightRealEquiv_complexJ]
    let w1 : Fin 3 → ℝ := fun k ↦ ![-(cubicRoot 0 + Real.sqrt 2 - 2),
      -(cubicRoot 1 + Real.sqrt 2 - 2), cubicRoot 2 + Real.sqrt 2 - 2] k
    let w2 : Fin 3 → ℝ := fun k ↦ -(cubicRoot k - Real.sqrt 2 - 2)
    have hw1 : ∀ k, 0 < w1 k := fun k ↦ by
      have hs := cubicRoot_plus_sqrt2_sub_two_signs; fin_cases k <;> simp [w1] <;> linarith
    have hw2 : ∀ k, 0 < w2 k := fun k ↦ by
      have hs := cubicRoot_sub_sqrt2_sub_two_neg k; simp [w2]; linarith
    have hd1 : Complex.I • (pelDiag1 * jMatPair.1ᴴ) = Matrix.diagonal (fun k ↦ (w1 k : ℂ)) := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [pelDiag1, jMatPair, w1, cyclotomicEightEmb₁_sqrt2] <;>
        ring_nf <;> rw [Complex.I_sq] <;> ring
    have hd2 : Complex.I • (pelDiag2 * jMatPair.2ᴴ) = Matrix.diagonal (fun k ↦ (w2 k : ℂ)) := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [pelDiag2, jMatPair, w2, cyclotomicEightEmb₂_sqrt2] <;>
        ring_nf <;> rw [Complex.I_sq] <;> ring
    change 0 < 6 * ((Complex.I * ((cyclotomicEightRealEquiv u).1 * pelDiag1 *
        ((cyclotomicEightRealEquiv u).1 * jMatPair.1)ᴴ).trace).re +
      (Complex.I * ((cyclotomicEightRealEquiv u).2 * pelDiag2 *
        ((cyclotomicEightRealEquiv u).2 * jMatPair.2)ᴴ).trace).re)
    rw [trace_diag_conj_re _ _ _ w1 hd1, trace_diag_conj_re _ _ _ w2 hd2]
    have hne : cyclotomicEightRealEquiv u ≠ (0, 0) :=
      fun h ↦ hu (cyclotomicEightRealEquiv.injective (h.trans (map_zero _).symm))
    by_cases hX1 : (cyclotomicEightRealEquiv u).1 = 0
    · have hX2 : (cyclotomicEightRealEquiv u).2 ≠ 0 := fun h2 ↦ hne (Prod.ext hX1 h2)
      linarith [sum_normSq_nonneg hw1 (cyclotomicEightRealEquiv u).1, sum_normSq_pos hw2 hX2]
    · linarith [sum_normSq_pos hw1 hX1, sum_normSq_nonneg hw2 (cyclotomicEightRealEquiv u).2]

/-- For `τ : CyclotomicField 8 ℚ →+* ℂ`, the `τ`-isotypic subspace of
`ℂ ⊗[ℝ] (ℝ ⊗[ℚ] CyclotomicEightDivAlg)`. -/
@[expose] noncomputable def cyclotomicEightTauSpace (τ : CyclotomicField 8 ℚ →+* ℂ) :
    Submodule ℂ (ℂ ⊗[ℝ] (ℝ ⊗[ℚ] CyclotomicEightDivAlg)) where
  carrier := {w | ∀ a : CyclotomicField 8 ℚ, pelLeftMulComplex CyclotomicEightDivAlg
    CyclotomicEightDivAlg (algebraMap (CyclotomicField 8 ℚ) CyclotomicEightDivAlg a) w = τ a • w}
  zero_mem' _ := by simp
  add_mem' h₁ h₂ a := by rw [map_add, smul_add, h₁ a, h₂ a]
  smul_mem' _ _ hw a := by rw [map_smul, hw a, smul_comm]

/-- Definitional set characterization of `cyclotomicEightTauSpace`. -/
theorem cyclotomicEightTauSpace_def (τ : CyclotomicField 8 ℚ →+* ℂ) :
    (cyclotomicEightTauSpace τ : Set (ℂ ⊗[ℝ] (ℝ ⊗[ℚ] CyclotomicEightDivAlg))) =
      {w | ∀ a : CyclotomicField 8 ℚ, pelLeftMulComplex CyclotomicEightDivAlg
        CyclotomicEightDivAlg (algebraMap (CyclotomicField 8 ℚ) CyclotomicEightDivAlg a) w =
          τ a • w} := rfl

/-- Membership characterization for `cyclotomicEightTauSpace`. -/
@[simp, grind =] theorem mem_cyclotomicEightTauSpace_iff {τ : CyclotomicField 8 ℚ →+* ℂ}
    {w : ℂ ⊗[ℝ] (ℝ ⊗[ℚ] CyclotomicEightDivAlg)} :
    w ∈ cyclotomicEightTauSpace τ ↔ ∀ a : CyclotomicField 8 ℚ, pelLeftMulComplex
      CyclotomicEightDivAlg CyclotomicEightDivAlg
      (algebraMap (CyclotomicField 8 ℚ) CyclotomicEightDivAlg a) w = τ a • w := Iff.rfl

/-- `(1, 0)` Hodge piece inside `cyclotomicEightTauSpace τ`. -/
@[expose] noncomputable def cyclotomicEightTauPlusSpace (τ : CyclotomicField 8 ℚ →+* ℂ) :
    Submodule ℂ (ℂ ⊗[ℝ] (ℝ ⊗[ℚ] CyclotomicEightDivAlg)) :=
  cyclotomicEightTauSpace τ ⊓ Module.End.eigenspace (pelComplexJ cyclotomicEightComplexJ) Complex.I

/-- Definitional unfolding of `cyclotomicEightTauPlusSpace`. -/
theorem cyclotomicEightTauPlusSpace_def (τ : CyclotomicField 8 ℚ →+* ℂ) :
    cyclotomicEightTauPlusSpace τ = cyclotomicEightTauSpace τ ⊓
      Module.End.eigenspace (pelComplexJ cyclotomicEightComplexJ) Complex.I := rfl

/-- Membership characterization for `cyclotomicEightTauPlusSpace`. -/
@[simp, grind =] theorem mem_cyclotomicEightTauPlusSpace_iff {τ : CyclotomicField 8 ℚ →+* ℂ}
    {w : ℂ ⊗[ℝ] (ℝ ⊗[ℚ] CyclotomicEightDivAlg)} :
    w ∈ cyclotomicEightTauPlusSpace τ ↔
      (∀ a : CyclotomicField 8 ℚ, pelLeftMulComplex CyclotomicEightDivAlg CyclotomicEightDivAlg
        (algebraMap (CyclotomicField 8 ℚ) CyclotomicEightDivAlg a) w = τ a • w) ∧
        pelComplexJ cyclotomicEightComplexJ w = Complex.I • w := by
  rw [cyclotomicEightTauPlusSpace_def, Submodule.mem_inf, mem_cyclotomicEightTauSpace_iff,
    Module.End.mem_eigenspace_iff]

/-- `(0, 1)` Hodge piece inside `cyclotomicEightTauSpace τ`. -/
@[expose] noncomputable def cyclotomicEightTauMinusSpace (τ : CyclotomicField 8 ℚ →+* ℂ) :
    Submodule ℂ (ℂ ⊗[ℝ] (ℝ ⊗[ℚ] CyclotomicEightDivAlg)) :=
  cyclotomicEightTauSpace τ ⊓
    Module.End.eigenspace (pelComplexJ cyclotomicEightComplexJ) (-Complex.I)

/-- Definitional unfolding of `cyclotomicEightTauMinusSpace`. -/
theorem cyclotomicEightTauMinusSpace_def (τ : CyclotomicField 8 ℚ →+* ℂ) :
    cyclotomicEightTauMinusSpace τ = cyclotomicEightTauSpace τ ⊓
      Module.End.eigenspace (pelComplexJ cyclotomicEightComplexJ) (-Complex.I) := rfl

/-- Membership characterization for `cyclotomicEightTauMinusSpace`. -/
@[simp, grind =] theorem mem_cyclotomicEightTauMinusSpace_iff {τ : CyclotomicField 8 ℚ →+* ℂ}
    {w : ℂ ⊗[ℝ] (ℝ ⊗[ℚ] CyclotomicEightDivAlg)} :
    w ∈ cyclotomicEightTauMinusSpace τ ↔
      (∀ a : CyclotomicField 8 ℚ, pelLeftMulComplex CyclotomicEightDivAlg CyclotomicEightDivAlg
        (algebraMap (CyclotomicField 8 ℚ) CyclotomicEightDivAlg a) w = τ a • w) ∧
        pelComplexJ cyclotomicEightComplexJ w = (-Complex.I) • w := by
  rw [cyclotomicEightTauMinusSpace_def, Submodule.mem_inf, mem_cyclotomicEightTauSpace_iff,
    Module.End.mem_eigenspace_iff]

private noncomputable def conjMatAlgHom :
    Matrix (Fin 3) (Fin 3) ℂ →ₐ[ℝ] Matrix (Fin 3) (Fin 3) ℂ where
  toRingHom := (starRingEnd ℂ).mapMatrix
  commutes' r := by
    ext i j; dsimp; simp only [RingHom.mapMatrix_apply, Matrix.map_apply,
      Matrix.algebraMap_eq_diagonal, Matrix.diagonal_apply, Pi.algebraMap_apply,
      Complex.coe_algebraMap]; split_ifs <;> simp [Complex.conj_ofReal]

private noncomputable def complexRealSplitHom :
    (ℂ ⊗[ℝ] (ℝ ⊗[ℚ] CyclotomicEightDivAlg)) →ₐ[ℂ]
      (Matrix (Fin 3) (Fin 3) ℂ × Matrix (Fin 3) (Fin 3) ℂ) ×
        (Matrix (Fin 3) (Fin 3) ℂ × Matrix (Fin 3) (Fin 3) ℂ) :=
  Algebra.TensorProduct.lift (Algebra.ofId ℂ _)
    (cyclotomicEightRealEquiv.toAlgHom.prod
      ((conjMatAlgHom.comp ((AlgHom.fst ℝ _ _).comp cyclotomicEightRealEquiv.toAlgHom)).prod
        (conjMatAlgHom.comp ((AlgHom.snd ℝ _ _).comp cyclotomicEightRealEquiv.toAlgHom))))
    (fun c _ ↦ show Commute ((Algebra.ofId ℂ _) c) _ by
      rw [Algebra.ofId_apply]; exact Algebra.commutes c _)

@[simp] private theorem complexRealSplitHom_tmul (c : ℂ) (u : ℝ ⊗[ℚ] CyclotomicEightDivAlg) :
    complexRealSplitHom (c ⊗ₜ[ℝ] u) =
      ((c • (cyclotomicEightRealEquiv u).1, c • (cyclotomicEightRealEquiv u).2),
        (c • (cyclotomicEightRealEquiv u).1.map (starRingEnd ℂ),
          c • (cyclotomicEightRealEquiv u).2.map (starRingEnd ℂ))) := by
  rw [complexRealSplitHom, Algebra.TensorProduct.lift_tmul]
  apply Prod.ext <;> apply Prod.ext <;>
    simp only [AlgHom.coe_mk, AlgHom.prod_apply, AlgHom.comp_apply, AlgHom.fst_apply,
      AlgHom.snd_apply, conjMatAlgHom, RingHom.mapMatrix_apply, Algebra.ofId_apply,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul] <;> rfl

private noncomputable def complexRealSplit :
    (ℂ ⊗[ℝ] (ℝ ⊗[ℚ] CyclotomicEightDivAlg)) ≃ₐ[ℂ]
      (Matrix (Fin 3) (Fin 3) ℂ × Matrix (Fin 3) (Fin 3) ℂ) ×
        (Matrix (Fin 3) (Fin 3) ℂ × Matrix (Fin 3) (Fin 3) ℂ) := by
  have hsurj : Function.Surjective complexRealSplitHom := fun ⟨⟨A₁, A₂⟩, ⟨B₁, B₂⟩⟩ ↦ by
    refine ⟨((1 / 2 : ℂ) ⊗ₜ[ℝ] cyclotomicEightRealEquiv.symm (A₁, A₂) -
        (Complex.I / 2 : ℂ) ⊗ₜ[ℝ] cyclotomicEightRealEquiv.symm (Complex.I • A₁, Complex.I • A₂)) +
      ((1 / 2 : ℂ) ⊗ₜ[ℝ] cyclotomicEightRealEquiv.symm (B₁.map (starRingEnd ℂ),
        B₂.map (starRingEnd ℂ)) + (Complex.I / 2 : ℂ) ⊗ₜ[ℝ] cyclotomicEightRealEquiv.symm
        (Complex.I • B₁.map (starRingEnd ℂ), Complex.I • B₂.map (starRingEnd ℂ))), ?_⟩
    simp only [map_add, map_sub, complexRealSplitHom_tmul, AlgEquiv.apply_symm_apply]
    apply Prod.ext <;> apply Prod.ext <;> ext i j <;>
      simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Matrix.add_apply,
        Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, map_mul,
        Complex.conj_I, Complex.conj_conj] <;> ring_nf <;> simp only [Complex.I_sq] <;> ring
  have _ : Module.Free ℝ (ℝ ⊗[ℚ] CyclotomicEightDivAlg) := Module.Free.of_divisionRing ℝ _
  have hfin : Module.finrank ℂ (ℂ ⊗[ℝ] (ℝ ⊗[ℚ] CyclotomicEightDivAlg)) = Module.finrank ℂ
      ((Matrix (Fin 3) (Fin 3) ℂ × Matrix (Fin 3) (Fin 3) ℂ) ×
        (Matrix (Fin 3) (Fin 3) ℂ × Matrix (Fin 3) (Fin 3) ℂ)) := by
    rw [Module.finrank_baseChange, cyclotomicEightRealEquiv.toLinearEquiv.finrank_eq,
      Module.finrank_prod, Module.finrank_prod, Module.finrank_prod, Module.finrank_matrix,
      Module.finrank_matrix, Complex.finrank_real_complex, Module.finrank_self]; norm_num
  exact AlgEquiv.ofBijective complexRealSplitHom
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin
      (f := complexRealSplitHom.toLinearMap)).mpr hsurj, hsurj⟩

@[simp] private theorem complexRealSplit_tmul (c : ℂ) (u : ℝ ⊗[ℚ] CyclotomicEightDivAlg) :
    complexRealSplit (c ⊗ₜ[ℝ] u) =
      ((c • (cyclotomicEightRealEquiv u).1, c • (cyclotomicEightRealEquiv u).2),
        (c • (cyclotomicEightRealEquiv u).1.map (starRingEnd ℂ),
          c • (cyclotomicEightRealEquiv u).2.map (starRingEnd ℂ))) := complexRealSplitHom_tmul c u

private theorem complexRealSplit_pelLeftMul (a : CyclotomicField 8 ℚ)
    (w : ℂ ⊗[ℝ] (ℝ ⊗[ℚ] CyclotomicEightDivAlg)) :
    complexRealSplit (pelLeftMulComplex CyclotomicEightDivAlg CyclotomicEightDivAlg
        (algebraMap (CyclotomicField 8 ℚ) CyclotomicEightDivAlg a) w) =
      ((cyclotomicEightEmb₁ a • (complexRealSplit w).1.1,
          cyclotomicEightEmb₂ a • (complexRealSplit w).1.2),
        (starRingEnd ℂ (cyclotomicEightEmb₁ a) • (complexRealSplit w).2.1,
          starRingEnd ℂ (cyclotomicEightEmb₂ a) • (complexRealSplit w).2.2)) := by
  induction w using TensorProduct.inductionOn with
  | tmul c u =>
    rw [pelLeftMulComplex_tmul, leftMulRatEnd_baseChange_apply, complexRealSplit_tmul,
      complexRealSplit_tmul, map_mul, cyclotomicEightRealEquiv_tmul_mat, Complex.ofReal_one,
      one_smul]
    simp only [matRepHom_algebraMap, Matrix.scalar_apply]
    apply Prod.ext <;> apply Prod.ext <;> ext i j <;>
      simp [Matrix.mul_apply, Matrix.diagonal_apply] <;> ring
  | add _ _ hx hy =>
    simp only [map_add, Prod.fst_add, Prod.snd_add, smul_add] at hx hy ⊢; rw [hx, hy]; rfl

private theorem complexRealSplit_pelComplexJ_fst (w : ℂ ⊗[ℝ] (ℝ ⊗[ℚ] CyclotomicEightDivAlg)) :
    (complexRealSplit (pelComplexJ cyclotomicEightComplexJ w)).1 =
      ((complexRealSplit w).1.1 * jMatPair.1, (complexRealSplit w).1.2 * jMatPair.2) := by
  induction w using TensorProduct.inductionOn with
  | tmul c u =>
    rw [pelComplexJ_tmul, complexRealSplit_tmul, complexRealSplit_tmul,
      cyclotomicEightRealEquiv_complexJ]; simp [jMatPair, smul_comm c Complex.I]
  | add _ _ hx hy =>
    simp only [map_add, Prod.fst_add, Prod.snd_add, Matrix.add_mul] at hx hy ⊢; rw [hx, hy]; rfl

private theorem eq_zero_of_smul_eq {α : Type*} [AddCommGroup α] [Module ℂ α]
    {a b : ℂ} (hab : a ≠ b) {x : α} (hx : a • x = b • x) : x = 0 :=
  (smul_eq_zero.mp (by rw [sub_smul, sub_eq_zero.mpr hx])).resolve_left (sub_ne_zero.mpr hab)

private theorem neg_sqrt2_ne_sqrt2 : -(Real.sqrt 2 : ℂ) ≠ (Real.sqrt 2 : ℂ) := fun h ↦
  mul_ne_zero two_ne_zero (by exact_mod_cast (Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)))
    (by linear_combination -h : (2 : ℂ) * (Real.sqrt 2 : ℂ) = 0)

private theorem neg_I_ne_I : -Complex.I ≠ Complex.I := fun h ↦
  Complex.I_ne_zero (by linear_combination -h / 2)

private theorem mem_tau1_iff (w : ℂ ⊗[ℝ] (ℝ ⊗[ℚ] CyclotomicEightDivAlg)) :
    w ∈ cyclotomicEightTauSpace cyclotomicEightEmb₁ ↔
      (complexRealSplit w).1.2 = 0 ∧ (complexRealSplit w).2 = (0, 0) := by
  constructor
  · intro hw
    have hmul (a : CyclotomicField 8 ℚ) := congrArg complexRealSplit (hw a)
    simp only [complexRealSplit_pelLeftMul, map_smul] at hmul
    have hs := hmul cyclotomicEightSqrt2
    have hA2 := eq_zero_of_smul_eq neg_sqrt2_ne_sqrt2 <| by
      simpa only [cyclotomicEightEmb₁_sqrt2, cyclotomicEightEmb₂_sqrt2, Prod.smul_fst,
        Prod.smul_snd] using congrArg (fun p ↦ p.1.2) hs
    have hB2 := eq_zero_of_smul_eq neg_sqrt2_ne_sqrt2 <| by
      simpa only [cyclotomicEightEmb₁_sqrt2, cyclotomicEightEmb₂_sqrt2, map_neg,
        Complex.conj_ofReal, Prod.smul_fst, Prod.smul_snd] using congrArg (fun p ↦ p.2.2) hs
    have hB1 := eq_zero_of_smul_eq neg_I_ne_I <| by
      simpa only [cyclotomicEightEmb₁_i, Complex.conj_I, Prod.smul_fst,
        Prod.smul_snd] using congrArg (fun p ↦ p.2.1) (hmul cyclotomicEightI)
    exact ⟨hA2, Prod.ext hB1 hB2⟩
  · rintro ⟨hA2, hB⟩ a; apply complexRealSplit.injective
    rw [complexRealSplit_pelLeftMul, map_smul]
    apply Prod.ext <;> apply Prod.ext <;> simp [hA2, congrArg Prod.fst hB, congrArg Prod.snd hB]

private theorem mem_tau2_iff (w : ℂ ⊗[ℝ] (ℝ ⊗[ℚ] CyclotomicEightDivAlg)) :
    w ∈ cyclotomicEightTauSpace cyclotomicEightEmb₂ ↔
      (complexRealSplit w).1.1 = 0 ∧ (complexRealSplit w).2 = (0, 0) := by
  constructor
  · intro hw
    have hmul (a : CyclotomicField 8 ℚ) := congrArg complexRealSplit (hw a)
    simp only [complexRealSplit_pelLeftMul, map_smul] at hmul
    have hs := hmul cyclotomicEightSqrt2
    have hA1 := eq_zero_of_smul_eq neg_sqrt2_ne_sqrt2.symm <| by
      simpa only [cyclotomicEightEmb₁_sqrt2, cyclotomicEightEmb₂_sqrt2, Prod.smul_fst,
        Prod.smul_snd] using congrArg (fun p ↦ p.1.1) hs
    have hB1 := eq_zero_of_smul_eq neg_sqrt2_ne_sqrt2.symm <| by
      simpa only [cyclotomicEightEmb₁_sqrt2, cyclotomicEightEmb₂_sqrt2, Complex.conj_ofReal,
        Prod.smul_fst, Prod.smul_snd] using congrArg (fun p ↦ p.2.1) hs
    have hB2 := eq_zero_of_smul_eq neg_I_ne_I <| by
      simpa only [cyclotomicEightEmb₂_i, Complex.conj_I, Prod.smul_fst,
        Prod.smul_snd] using congrArg (fun p ↦ p.2.2) (hmul cyclotomicEightI)
    exact ⟨hA1, Prod.ext hB1 hB2⟩
  · rintro ⟨hA1, hB⟩ a; apply complexRealSplit.injective
    rw [complexRealSplit_pelLeftMul, map_smul]
    apply Prod.ext <;> apply Prod.ext <;> simp [hA1, congrArg Prod.fst hB, congrArg Prod.snd hB]

private theorem pelComplexJ_mem_tauSpace {τ : CyclotomicField 8 ℚ →+* ℂ}
    {w : ℂ ⊗[ℝ] (ℝ ⊗[ℚ] CyclotomicEightDivAlg)} (hw : w ∈ cyclotomicEightTauSpace τ) :
    pelComplexJ cyclotomicEightComplexJ w ∈ cyclotomicEightTauSpace τ := fun a ↦ by
  rw [← LinearMap.comp_apply, pelLeftMulComplex_comm_pelComplexJ (CyclotomicField 8 ℚ)
    CyclotomicEightDivAlg cyclotomicEightPelForm cyclotomicEightComplexJ, LinearMap.comp_apply,
    hw a, map_smul]

private theorem pelComplexJ_eigenspace_iff_tau1 (c : ℂ)
    {w : ℂ ⊗[ℝ] (ℝ ⊗[ℚ] CyclotomicEightDivAlg)}
    (hw : w ∈ cyclotomicEightTauSpace cyclotomicEightEmb₁) :
    pelComplexJ cyclotomicEightComplexJ w = c • w ↔
      (complexRealSplit w).1.1 * jMatPair.1 = c • (complexRealSplit w).1.1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ complexRealSplit.injective ?_⟩
  · have h1 := congrArg (fun z ↦ (complexRealSplit z).1.1) h
    rwa [congrArg Prod.fst (complexRealSplit_pelComplexJ_fst w), map_smul] at h1
  · have hJτ := (mem_tau1_iff _).mp (pelComplexJ_mem_tauSpace hw)
    have hSτ := (mem_tau1_iff _).mp (Submodule.smul_mem _ c hw)
    rw [map_smul] at hSτ ⊢
    have h1 : (complexRealSplit (pelComplexJ cyclotomicEightComplexJ w)).1.1 =
        (c • complexRealSplit w).1.1 := by
      rw [congrArg Prod.fst (complexRealSplit_pelComplexJ_fst w), h]; rfl
    exact Prod.ext (Prod.ext h1 (hJτ.1.trans hSτ.1.symm)) (hJτ.2.trans hSτ.2.symm)

private theorem pelComplexJ_eigenspace_iff_tau2 (c : ℂ)
    {w : ℂ ⊗[ℝ] (ℝ ⊗[ℚ] CyclotomicEightDivAlg)}
    (hw : w ∈ cyclotomicEightTauSpace cyclotomicEightEmb₂) :
    pelComplexJ cyclotomicEightComplexJ w = c • w ↔
      (complexRealSplit w).1.2 * jMatPair.2 = c • (complexRealSplit w).1.2 := by
  refine ⟨fun h ↦ ?_, fun h ↦ complexRealSplit.injective ?_⟩
  · have h1 := congrArg (fun z ↦ (complexRealSplit z).1.2) h
    rwa [congrArg Prod.snd (complexRealSplit_pelComplexJ_fst w), map_smul] at h1
  · have hJτ := (mem_tau2_iff _).mp (pelComplexJ_mem_tauSpace hw)
    have hSτ := (mem_tau2_iff _).mp (Submodule.smul_mem _ c hw)
    rw [map_smul] at hSτ ⊢
    exact Prod.ext (Prod.ext (hJτ.1.trans hSτ.1.symm)
      (by rw [congrArg Prod.snd (complexRealSplit_pelComplexJ_fst w), h]; rfl))
      (hJτ.2.trans hSτ.2.symm)

private theorem mul_jMat1_apply (M : Matrix (Fin 3) (Fin 3) ℂ) (i j : Fin 3) :
    (M * jMatPair.1) i j = (if j = 2 then Complex.I else -Complex.I) * M i j := by
  fin_cases j <;> simp [Matrix.mul_apply, jMatPair, Fin.sum_univ_three] <;> ring

private theorem mul_jMat2_eq (M : Matrix (Fin 3) (Fin 3) ℂ) :
    M * jMatPair.2 = (-Complex.I) • M := by
  ext i j; fin_cases j <;> simp [Matrix.mul_apply, jMatPair, Fin.sum_univ_three] <;> ring

private theorem tau1_eq_of_fst {w : ℂ ⊗[ℝ] (ℝ ⊗[ℚ] CyclotomicEightDivAlg)}
    {M : Matrix (Fin 3) (Fin 3) ℂ} (hτ : w ∈ cyclotomicEightTauSpace cyclotomicEightEmb₁)
    (hM : M = (complexRealSplit w).1.1) : complexRealSplit.symm ((M, 0), (0, 0)) = w := by
  have hτ' := (mem_tau1_iff w).mp hτ
  apply complexRealSplit.injective; rw [AlgEquiv.apply_symm_apply]
  exact Prod.ext (Prod.ext hM hτ'.1.symm) hτ'.2.symm

/-- At `τ₁`, the `(1, 0)` Hodge eigenspace has `ℂ`-dimension `3`. -/
theorem finrank_cyclotomicEightTauPlusSpace_emb1 :
    Module.finrank ℂ (cyclotomicEightTauPlusSpace cyclotomicEightEmb₁) = 3 := by
  let Mplus : (Fin 3 → ℂ) → Matrix (Fin 3) (Fin 3) ℂ :=
    fun v ↦ Matrix.of fun i j ↦ if j = 2 then v i else 0
  have hmem (v : Fin 3 → ℂ) : complexRealSplit.symm ((Mplus v, 0), (0, 0)) ∈
      cyclotomicEightTauPlusSpace cyclotomicEightEmb₁ := by
    have hτ : complexRealSplit.symm ((Mplus v, 0), (0, 0)) ∈
        cyclotomicEightTauSpace cyclotomicEightEmb₁ := (mem_tau1_iff _).mpr (by simp)
    refine mem_cyclotomicEightTauPlusSpace_iff.mpr ⟨fun a ↦ hτ a,
      (pelComplexJ_eigenspace_iff_tau1 Complex.I hτ).mpr ?_⟩
    ext i j; simp only [AlgEquiv.apply_symm_apply]; rw [mul_jMat1_apply]
    fin_cases j <;> simp [Mplus]
  let e : cyclotomicEightTauPlusSpace cyclotomicEightEmb₁ ≃ₗ[ℂ] (Fin 3 → ℂ) :=
    { toFun := fun w i ↦ (complexRealSplit w.1).1.1 i 2
      invFun := fun v ↦ ⟨complexRealSplit.symm ((Mplus v, 0), (0, 0)), hmem v⟩
      left_inv := fun ⟨w,
        hw⟩ ↦ Subtype.ext <| tau1_eq_of_fst (mem_cyclotomicEightTauPlusSpace_iff.mp hw).1 <| by
        have hJ := (pelComplexJ_eigenspace_iff_tau1 Complex.I
          (mem_cyclotomicEightTauPlusSpace_iff.mp hw).1).mp
          (mem_cyclotomicEightTauPlusSpace_iff.mp hw).2
        have hc (i j : Fin 3) (hj : j ≠ 2) : (complexRealSplit w).1.1 i j = 0 :=
          eq_zero_of_smul_eq neg_I_ne_I <| by
            have hij := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ ↦ M i j) hJ
            rw [mul_jMat1_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hj] at hij; exact hij
        ext i j; fin_cases j <;> simp [Mplus, hc i 0 (by decide), hc i 1 (by decide)]
      right_inv := fun v ↦ by ext i; simp [Mplus]
      map_add' := fun _ _ ↦ by ext i; simp
      map_smul' := fun _ _ ↦ by ext i; simp }
  rw [e.finrank_eq, Module.finrank_fin_fun]

/-- At `τ₁`, the `(0, 1)` Hodge eigenspace has `ℂ`-dimension `6`. -/
theorem finrank_cyclotomicEightTauMinusSpace_emb1 :
    Module.finrank ℂ (cyclotomicEightTauMinusSpace cyclotomicEightEmb₁) = 6 := by
  let Mminus : (Fin 3 × Fin 2 → ℂ) → Matrix (Fin 3) (Fin 3) ℂ :=
    fun v ↦ Matrix.of fun i j ↦ if j = 0 then v (i, 0) else if j = 1 then v (i, 1) else 0
  have hmem (v : Fin 3 × Fin 2 → ℂ) : complexRealSplit.symm ((Mminus v, 0), (0, 0)) ∈
      cyclotomicEightTauMinusSpace cyclotomicEightEmb₁ := by
    have hτ : complexRealSplit.symm ((Mminus v, 0), (0, 0)) ∈
        cyclotomicEightTauSpace cyclotomicEightEmb₁ := (mem_tau1_iff _).mpr (by simp)
    refine mem_cyclotomicEightTauMinusSpace_iff.mpr ⟨fun a ↦ hτ a,
      (pelComplexJ_eigenspace_iff_tau1 (-Complex.I) hτ).mpr ?_⟩
    ext i j; simp only [AlgEquiv.apply_symm_apply]; rw [mul_jMat1_apply]
    fin_cases j <;> simp [Mminus]
  let e : cyclotomicEightTauMinusSpace cyclotomicEightEmb₁ ≃ₗ[ℂ] (Fin 3 × Fin 2 → ℂ) :=
    { toFun := fun w p ↦ (complexRealSplit w.1).1.1 p.1 p.2.castSucc
      invFun := fun v ↦ ⟨complexRealSplit.symm ((Mminus v, 0), (0, 0)), hmem v⟩
      left_inv := fun ⟨w,
        hw⟩ ↦ Subtype.ext <| tau1_eq_of_fst (mem_cyclotomicEightTauMinusSpace_iff.mp hw).1 <| by
        have hJ := (pelComplexJ_eigenspace_iff_tau1 (-Complex.I)
          (mem_cyclotomicEightTauMinusSpace_iff.mp hw).1).mp
          (mem_cyclotomicEightTauMinusSpace_iff.mp hw).2
        have hc2 (i : Fin 3) : (complexRealSplit w).1.1 i 2 = 0 :=
          eq_zero_of_smul_eq neg_I_ne_I.symm <| by
            have hij := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ ↦ M i 2) hJ
            rw [mul_jMat1_apply, ite_eq_left_iff.mpr fun h ↦ absurd rfl h] at hij; exact hij
        ext i j; fin_cases j <;> simp [Mminus, hc2 i]
      right_inv := fun v ↦ by ext ⟨i, k⟩; fin_cases k <;> simp [Mminus]
      map_add' := fun _ _ ↦ by ext p; simp
      map_smul' := fun _ _ ↦ by ext p; simp }
  rw [e.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin]

/-- At `τ₂`, the `(1, 0)` Hodge eigenspace is trivial (`ℂ`-dimension `0`). -/
theorem finrank_cyclotomicEightTauPlusSpace_emb2 :
    Module.finrank ℂ (cyclotomicEightTauPlusSpace cyclotomicEightEmb₂) = 0 := by
  have hbot : cyclotomicEightTauPlusSpace cyclotomicEightEmb₂ = ⊥ := by
    rw [eq_bot_iff]; intro w hw
    have hτ : w ∈ cyclotomicEightTauSpace cyclotomicEightEmb₂ :=
      (mem_cyclotomicEightTauPlusSpace_iff.mp hw).1
    have hJ := (pelComplexJ_eigenspace_iff_tau2 Complex.I hτ).mp
      (mem_cyclotomicEightTauPlusSpace_iff.mp hw).2
    rw [mul_jMat2_eq] at hJ
    have hA2 := eq_zero_of_smul_eq neg_I_ne_I hJ; have hτ' := (mem_tau2_iff w).mp hτ
    exact complexRealSplit.injective (by rw [map_zero]; apply Prod.ext <;> apply Prod.ext <;>
      simp [hτ'.1, hA2, congrArg Prod.fst hτ'.2, congrArg Prod.snd hτ'.2])
  rw [hbot, finrank_bot]

/-- At `τ₂`, the `(0, 1)` Hodge eigenspace has `ℂ`-dimension `9`. -/
theorem finrank_cyclotomicEightTauMinusSpace_emb2 :
    Module.finrank ℂ (cyclotomicEightTauMinusSpace cyclotomicEightEmb₂) = 9 := by
  have hmem (M : Matrix (Fin 3) (Fin 3) ℂ) : complexRealSplit.symm ((0, M), (0, 0)) ∈
      cyclotomicEightTauMinusSpace cyclotomicEightEmb₂ := by
    have hτ : complexRealSplit.symm ((0, M), (0, 0)) ∈
        cyclotomicEightTauSpace cyclotomicEightEmb₂ := (mem_tau2_iff _).mpr (by simp)
    refine mem_cyclotomicEightTauMinusSpace_iff.mpr ⟨fun a ↦ hτ a,
      (pelComplexJ_eigenspace_iff_tau2 (-Complex.I) hτ).mpr (by simp [mul_jMat2_eq])⟩
  let e : cyclotomicEightTauMinusSpace cyclotomicEightEmb₂ ≃ₗ[ℂ] Matrix (Fin 3) (Fin 3) ℂ :=
    { toFun := fun w ↦ (complexRealSplit w.1).1.2
      invFun := fun M ↦ ⟨complexRealSplit.symm ((0, M), (0, 0)), hmem M⟩
      left_inv := fun ⟨w, hw⟩ ↦ by
        ext1; apply complexRealSplit.injective; rw [AlgEquiv.apply_symm_apply]
        have hτ := (mem_tau2_iff w).mp (mem_cyclotomicEightTauMinusSpace_iff.mp hw).1
        exact Prod.ext (Prod.ext hτ.1.symm rfl) hτ.2.symm
      right_inv := fun _ ↦ by simp, map_add' := fun _ _ ↦ by simp
      map_smul' := fun _ _ ↦ by simp }
  rw [e.finrank_eq, Module.finrank_matrix, Module.finrank_self]; norm_num

/-- The concrete PEL datum `(CyclotomicEightDivAlg, *, ψ, J)` satisfies the KHT signature
`(1, 2) × (0, 3)` at `(τ₁, τ₂)` and has reflex field `E(Φ, p, q) = τ₁(F) = ℚ(ζ₈)`. -/
theorem cyclotomicEight_kht_pel_signature :
    let p : (CyclotomicField 8 ℚ →+* ℂ) → ℕ :=
      fun τ ↦ Module.finrank ℂ (cyclotomicEightTauPlusSpace τ) / 3
    let q : (CyclotomicField 8 ℚ →+* ℂ) → ℕ :=
      fun τ ↦ Module.finrank ℂ (cyclotomicEightTauMinusSpace τ) / 3
    IsCMType (CyclotomicField 8 ℚ) cyclotomicEightCMType ∧
      IsKhtSignature cyclotomicEightCMType cyclotomicEightEmb₁ 3 p q ∧
      pelReflexField cyclotomicEightCMType p q = cyclotomicEightEmb₁.fieldRange := by
  let p : (CyclotomicField 8 ℚ →+* ℂ) → ℕ :=
    fun τ ↦ Module.finrank ℂ (cyclotomicEightTauPlusSpace τ) / 3
  let q : (CyclotomicField 8 ℚ →+* ℂ) → ℕ :=
    fun τ ↦ Module.finrank ℂ (cyclotomicEightTauMinusSpace τ) / 3
  have hmem₁ : cyclotomicEightEmb₁ ∈ cyclotomicEightCMType :=
    mem_cyclotomicEightCMType_iff.mpr (Or.inl rfl)
  have hkht : IsKhtSignature cyclotomicEightCMType cyclotomicEightEmb₁ 3 p q :=
    isKhtSignature_iff.mpr ⟨hmem₁, by norm_num,
      by simp [p, finrank_cyclotomicEightTauPlusSpace_emb1],
      by simp [q, finrank_cyclotomicEightTauMinusSpace_emb1], fun τ hτ hne ↦ by
        rcases mem_cyclotomicEightCMType_iff.mp hτ with rfl | rfl
        · exact absurd rfl hne
        · simp [p, q, finrank_cyclotomicEightTauPlusSpace_emb2,
            finrank_cyclotomicEightTauMinusSpace_emb2]⟩
  have hnd : 3 * cyclotomicEightCMType.card ≠ 2 := by
    rw [card_cyclotomicEightCMType]; decide
  exact ⟨isCMType_cyclotomicEightCMType, hkht,
    pelReflexField_eq_fieldRange_of_kht isCMType_cyclotomicEightCMType hkht hnd
      (fun h ↦ Complex.I_ne_zero (by rw [← cyclotomicEightEmb₁_i, h, map_zero]))
      complexConj_cyclotomicEightI fun φ hφ ↦ by
        rcases mem_cyclotomicEightCMType_iff.mp hφ with rfl | rfl
        · rfl
        · rw [cyclotomicEightEmb₂_i, cyclotomicEightEmb₁_i]⟩

end ArchimedeanPEL

end UnitaryPELShimura
