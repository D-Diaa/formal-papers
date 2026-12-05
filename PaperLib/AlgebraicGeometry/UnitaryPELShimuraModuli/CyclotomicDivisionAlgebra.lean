module

public import PaperLib.AlgebraicGeometry.UnitaryPELShimuraModuli.CyclotomicDivisionPEL
public import PaperLib.Algebra.Algebra.CrossedProduct.Cyclic

import Mathlib.FieldTheory.Galois.Basic
import Mathlib.RingTheory.Norm.Defs
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.Norm.Units

/-!
# Degree-Three Cyclotomic Division Algebra and Cyclic Crossed-Product Realization

Constructs the degree-3 cyclic division algebra `CyclotomicEightDivAlg = (L/F, σ, a₈)` over
`F = CyclotomicField 8 ℚ` with `L = CyclotomicEightCubicExt` and `a₈ = (4 + i)/(4 - i)`, equips
it with a positive involution of the second kind, realizes `L/F` as a cyclic Galois extension,
exhibits an `F`-algebra isomorphism `CyclotomicEightDivAlg ≃ₐ[F]`
`PaperLib.BrauerGroup.CyclicAlgebra`, and deduces non-splitting in `TauCeti.BrauerGroup F` from
`a₈ ∉ TauCeti.normGroup F L`, proved under standard Lean axioms.

## Main declarations

* `UnitaryPELShimura.cyclotomicEightCyclicUnit`,
  `UnitaryPELShimura.cyclotomicEightCyclicUnitUnit`,
  `UnitaryPELShimura.CyclotomicEightDivAlg`, `UnitaryPELShimura.cyclotomicEightDivMul`,
  `UnitaryPELShimura.instDivisionRingCyclotomicEightDivAlg`.
* `UnitaryPELShimura.instIsCentralFCyclotomicEightDivAlg`,
  `UnitaryPELShimura.deg_cyclotomicEightDivAlg`,
  `UnitaryPELShimura.instIsSecondKindCyclotomicEightDivAlg`,
  `UnitaryPELShimura.instIsPositiveInvolutionCyclotomicEightDivAlg`.
* `UnitaryPELShimura.cyclotomicEightCubic_mem_zpowers`,
  `UnitaryPELShimura.instIsGaloisCyclotomicEightCubicExt`,
  `UnitaryPELShimura.cyclotomicEightDivAlgEquivCyclicAlgebra`,
  `UnitaryPELShimura.cyclotomicEightCyclicUnit_not_mem_normGroup`,
  `UnitaryPELShimura.crossedProductClass_cyclotomicEight_ne_one`.
-/

public section

open NumberField NumberField.IsCMField
open scoped TensorProduct

namespace UnitaryPELShimura

/-! ### 1. Degree-3 Central Division Algebra `CyclotomicEightDivAlg` -/

section DivisionAlgebra

local instance instIsCMFieldCyclotomicEightAlg : IsCMField (CyclotomicField 8 ℚ) :=
  isCMField_cyclotomicEight

/-- Cyclic unit `a₈ = (4 + i) / (4 - i) ∈ CyclotomicField 8 ℚ`. -/
noncomputable def cyclotomicEightCyclicUnit : CyclotomicField 8 ℚ :=
  (4 + cyclotomicEightI) / (4 - cyclotomicEightI)

/-- Definitional unfolding of `cyclotomicEightCyclicUnit`. -/
theorem cyclotomicEightCyclicUnit_def :
    cyclotomicEightCyclicUnit = (4 + cyclotomicEightI) / (4 - cyclotomicEightI) := by
  rw [cyclotomicEightCyclicUnit]

private theorem four_add_i_ne_zero : (4 + cyclotomicEightI : CyclotomicField 8 ℚ) ≠ 0 := fun h ↦ by
  have hre := congrArg (fun z : CyclotomicField 8 ℚ ↦ (cyclotomicEightEmb₁ z).re) h
  simp only [map_add, map_ofNat, cyclotomicEightEmb₁_i, map_zero, Complex.add_re,
    Complex.re_ofNat, Complex.I_re, add_zero, Complex.zero_re] at hre
  norm_num at hre

private theorem four_sub_i_ne_zero : (4 - cyclotomicEightI : CyclotomicField 8 ℚ) ≠ 0 := fun h ↦ by
  have hre := congrArg (fun z : CyclotomicField 8 ℚ ↦ (cyclotomicEightEmb₁ z).re) h
  simp only [map_sub, map_ofNat, cyclotomicEightEmb₁_i, map_zero, Complex.sub_re,
    Complex.re_ofNat, Complex.I_re, sub_zero, Complex.zero_re] at hre
  norm_num at hre

/-- Nonvanishing `a₈ ≠ 0` in `CyclotomicField 8 ℚ`. -/
theorem cyclotomicEightCyclicUnit_ne_zero : cyclotomicEightCyclicUnit ≠ 0 :=
  div_ne_zero four_add_i_ne_zero four_sub_i_ne_zero

/-- The cyclic unit `a₈ = (4 + i)/(4 - i)` packaged in `(CyclotomicField 8 ℚ)ˣ`. -/
noncomputable def cyclotomicEightCyclicUnitUnit : (CyclotomicField 8 ℚ)ˣ :=
  Units.mk0 cyclotomicEightCyclicUnit cyclotomicEightCyclicUnit_ne_zero

/-- Coercion of `cyclotomicEightCyclicUnitUnit` equals `cyclotomicEightCyclicUnit`. -/
@[simp] theorem val_cyclotomicEightCyclicUnitUnit :
    (cyclotomicEightCyclicUnitUnit : CyclotomicField 8 ℚ) = cyclotomicEightCyclicUnit := by
  rw [cyclotomicEightCyclicUnitUnit]; rfl

/-- CM complex conjugation sends `a₈ ↦ a₈⁻¹`. -/
theorem complexConj_cyclotomicEightCyclicUnit :
    complexConj (CyclotomicField 8 ℚ) cyclotomicEightCyclicUnit = cyclotomicEightCyclicUnit⁻¹ := by
  rw [cyclotomicEightCyclicUnit, map_div₀, map_add, map_sub, map_ofNat,
    complexConj_cyclotomicEightI, inv_div]
  ring

private noncomputable def a8L : CyclotomicEightCubicExt :=
  algebraMap (CyclotomicField 8 ℚ) CyclotomicEightCubicExt cyclotomicEightCyclicUnit

private theorem a8L_ne_zero : a8L ≠ 0 :=
  (_root_.map_ne_zero (algebraMap (CyclotomicField 8 ℚ) CyclotomicEightCubicExt)).mpr
    cyclotomicEightCyclicUnit_ne_zero

private theorem cubicSigma_a8L : cubicSigma a8L = a8L :=
  cubicSigma.commutes cyclotomicEightCyclicUnit

private theorem cubicConj_a8L : cubicConj a8L = a8L⁻¹ := by
  dsimp [a8L]; rw [cubicConj_algebraMap, complexConj_cyclotomicEightCyclicUnit, map_inv₀]

private theorem cubicSigma_a8L_inv : cubicSigma a8L⁻¹ = a8L⁻¹ := by rw [map_inv₀, cubicSigma_a8L]

private theorem cubicConj_a8L_inv : cubicConj a8L⁻¹ = a8L := by
  rw [map_inv₀, cubicConj_a8L, inv_inv]

/-- Cyclic algebra `B = (L/F, σ, a₈)` of degree `3` over `F = CyclotomicField 8 ℚ`, represented as
`c₀ + c₁ u + c₂ u²` with `u * s = σ(s) * u` and `u³ = a₈`. -/
@[ext]
structure CyclotomicEightDivAlg where
  /-- Constant coefficient in `L`. -/
  c0 : CyclotomicEightCubicExt
  /-- Coefficient of `u` in `L`. -/
  c1 : CyclotomicEightCubicExt
  /-- Coefficient of `u²` in `L`. -/
  c2 : CyclotomicEightCubicExt

/-- Explicit cyclic multiplication on `CyclotomicEightDivAlg`. -/
@[expose] noncomputable def cyclotomicEightDivMul
    (x y : CyclotomicEightDivAlg) : CyclotomicEightDivAlg :=
  ⟨x.c0 * y.c0 +
      algebraMap (CyclotomicField 8 ℚ) CyclotomicEightCubicExt cyclotomicEightCyclicUnit *
        x.c1 * cubicSigma y.c2 +
      algebraMap (CyclotomicField 8 ℚ) CyclotomicEightCubicExt cyclotomicEightCyclicUnit *
        x.c2 * cubicSigma (cubicSigma y.c1),
    x.c0 * y.c1 + x.c1 * cubicSigma y.c0 +
      algebraMap (CyclotomicField 8 ℚ) CyclotomicEightCubicExt cyclotomicEightCyclicUnit *
        x.c2 * cubicSigma (cubicSigma y.c2),
    x.c0 * y.c2 + x.c1 * cubicSigma y.c1 + x.c2 * cubicSigma (cubicSigma y.c0)⟩

section DivRingSetup

private noncomputable local instance instZeroDivSetup : Zero CyclotomicEightDivAlg := ⟨⟨0, 0, 0⟩⟩

private noncomputable local instance instOneDivSetup : One CyclotomicEightDivAlg := ⟨⟨1, 0, 0⟩⟩

private noncomputable local instance instAddDivSetup : Add CyclotomicEightDivAlg :=
  ⟨fun x y ↦ ⟨x.c0 + y.c0, x.c1 + y.c1, x.c2 + y.c2⟩⟩

private noncomputable local instance instNegDivSetup : Neg CyclotomicEightDivAlg :=
  ⟨fun x ↦ ⟨-x.c0, -x.c1, -x.c2⟩⟩

private noncomputable local instance instSubDivSetup : Sub CyclotomicEightDivAlg :=
  ⟨fun x y ↦ ⟨x.c0 - y.c0, x.c1 - y.c1, x.c2 - y.c2⟩⟩

private noncomputable local instance instMulDivSetup : Mul CyclotomicEightDivAlg :=
  ⟨cyclotomicEightDivMul⟩

private theorem setup_mul_c0 (x y : CyclotomicEightDivAlg) : (x * y).c0 =
    x.c0 * y.c0 + a8L * x.c1 * cubicSigma y.c2 + a8L * x.c2 * cubicSigma (cubicSigma y.c1) := rfl

private theorem setup_mul_c1 (x y : CyclotomicEightDivAlg) : (x * y).c1 =
    x.c0 * y.c1 + x.c1 * cubicSigma y.c0 + a8L * x.c2 * cubicSigma (cubicSigma y.c2) := rfl

private theorem setup_mul_c2 (x y : CyclotomicEightDivAlg) : (x * y).c2 =
    x.c0 * y.c2 + x.c1 * cubicSigma y.c1 + x.c2 * cubicSigma (cubicSigma y.c0) := rfl

private theorem div_zero_mul (x : CyclotomicEightDivAlg) : 0 * x = 0 := by
  change cyclotomicEightDivMul ⟨0, 0, 0⟩ x = ⟨0, 0, 0⟩; ext : 1 <;> simp [cyclotomicEightDivMul]

private theorem div_mul_zero (x : CyclotomicEightDivAlg) : x * 0 = 0 := by
  change cyclotomicEightDivMul x ⟨0, 0, 0⟩ = ⟨0, 0, 0⟩; ext : 1 <;> simp [cyclotomicEightDivMul]

private theorem div_one_mul (x : CyclotomicEightDivAlg) : 1 * x = x := by
  change cyclotomicEightDivMul ⟨1, 0, 0⟩ x = x; ext : 1 <;> simp [cyclotomicEightDivMul]

private theorem div_mul_one (x : CyclotomicEightDivAlg) : x * 1 = x := by
  change cyclotomicEightDivMul x ⟨1, 0, 0⟩ = x; ext : 1 <;> simp [cyclotomicEightDivMul]

private theorem div_mul_assoc (x y z : CyclotomicEightDivAlg) : (x * y) * z = x * (y * z) := by
  ext : 1 <;> simp only [setup_mul_c0, setup_mul_c1, setup_mul_c2, map_add, map_mul,
    cubicSigma_a8L, cubicSigma_cubed] <;> ring

private theorem setup_add_c0 (u v : CyclotomicEightDivAlg) : (u + v).c0 = u.c0 + v.c0 := rfl

private theorem setup_add_c1 (u v : CyclotomicEightDivAlg) : (u + v).c1 = u.c1 + v.c1 := rfl

private theorem setup_add_c2 (u v : CyclotomicEightDivAlg) : (u + v).c2 = u.c2 + v.c2 := rfl

private theorem div_left_distrib (x y z : CyclotomicEightDivAlg) :
    x * (y + z) = x * y + x * z := by
  ext : 1 <;> simp only [setup_mul_c0, setup_mul_c1, setup_mul_c2,
    setup_add_c0, setup_add_c1, setup_add_c2, map_add] <;> ring

private theorem div_right_distrib (x y z : CyclotomicEightDivAlg) :
    (x + y) * z = x * z + y * z := by
  ext : 1 <;> simp only [setup_mul_c0, setup_mul_c1, setup_mul_c2,
    setup_add_c0, setup_add_c1, setup_add_c2] <;> ring

private noncomputable def incL0 (x : CyclotomicEightCubicExt) : CyclotomicEightDivAlg := ⟨x, 0, 0⟩

private theorem div_exists_left_inv {z : CyclotomicEightDivAlg} (hz : z ≠ 0) :
    ∃ w : CyclotomicEightDivAlg, w * z = 1 := by
  have leftInvCase12 : ∀ {y : CyclotomicEightDivAlg}, y ≠ 0 → y.c2 = 0 →
      ∃ w : CyclotomicEightDivAlg, w * y = 1 := by
    intro y hy hy2
    by_cases hy1 : y.c1 = 0
    · have hy0 : y.c0 ≠ 0 := fun h0 ↦ hy (CyclotomicEightDivAlg.ext h0 hy1 hy2)
      refine ⟨incL0 y.c0⁻¹, ?_⟩
      change cyclotomicEightDivMul (incL0 y.c0⁻¹) y = ⟨1, 0, 0⟩
      ext : 1 <;> simp [cyclotomicEightDivMul, incL0, hy1, hy2, inv_mul_cancel₀ hy0]
    · let c := y.c1⁻¹ * y.c0; let y1 : CyclotomicEightDivAlg := incL0 y.c1⁻¹ * y
      have hy1_eq : y1 = ⟨c, 1, 0⟩ := by
        ext : 1 <;> simp [y1, c, incL0, setup_mul_c0, setup_mul_c1, setup_mul_c2, hy2,
          inv_mul_cancel₀ hy1]
      let w1 : CyclotomicEightDivAlg :=
        ⟨cubicSigma (cubicSigma c) * cubicSigma c, -(cubicSigma (cubicSigma c)), 1⟩
      let d := c * cubicSigma c * cubicSigma (cubicSigma c) + a8L
      have hd_ne : d ≠ 0 := fun hd0 ↦ norm_cubicSigma_ne_cyclicUnit_core (-c) <| by
        dsimp [d, a8L, cyclotomicEightCyclicUnit] at hd0 ⊢
        simp only [map_neg]; linear_combination -hd0
      have hw1y1 : w1 * y1 = incL0 d := by
        rw [hy1_eq]; ext : 1 <;> simp [w1, d, incL0, setup_mul_c0, setup_mul_c1, setup_mul_c2]; ring
      refine ⟨incL0 d⁻¹ * w1 * incL0 y.c1⁻¹, ?_⟩
      rw [div_mul_assoc, div_mul_assoc]
      change cyclotomicEightDivMul (incL0 d⁻¹) (w1 * y1) = ⟨1, 0, 0⟩
      rw [hw1y1]; ext : 1 <;> simp [cyclotomicEightDivMul, incL0, inv_mul_cancel₀ hd_ne]
  by_cases hz2 : z.c2 = 0
  · exact leftInvCase12 hz hz2
  · let d0 := z.c2⁻¹ * z.c0; let d1 := z.c2⁻¹ * z.c1
    let z1 : CyclotomicEightDivAlg := incL0 z.c2⁻¹ * z
    have hz1_eq : z1 = ⟨d0, d1, 1⟩ := by
      ext : 1 <;> simp [z1, d0, d1, incL0, setup_mul_c0, setup_mul_c1, setup_mul_c2,
        inv_mul_cancel₀ hz2]
    have hz1_ne : z1 ≠ 0 := fun h ↦ one_ne_zero (congrArg CyclotomicEightDivAlg.c2 (hz1_eq ▸ h))
    let p1 : CyclotomicEightDivAlg := ⟨-(cubicSigma d1), 1, 0⟩
    have hp1_ne : p1 ≠ 0 := fun h ↦ one_ne_zero (congrArg CyclotomicEightDivAlg.c1 h)
    obtain ⟨q1, hq1⟩ := leftInvCase12 hp1_ne rfl
    let p : CyclotomicEightDivAlg := p1 * z1
    have hp_ne : p ≠ 0 := fun hp0 ↦ hz1_ne <| by
      calc z1 = (q1 * p1) * z1 := by rw [hq1, div_one_mul]
        _ = q1 * p := div_mul_assoc q1 p1 z1
        _ = 0 := by rw [hp0, div_mul_zero]
    have hp2 : p.c2 = 0 := by change (p1 * z1).c2 = 0; rw [hz1_eq]; simp [p1, setup_mul_c2]
    obtain ⟨q2, hq2⟩ := leftInvCase12 hp_ne hp2
    exact ⟨q2 * p1 * incL0 z.c2⁻¹, by rw [div_mul_assoc, div_mul_assoc]; exact hq2⟩

private theorem div_exists_two_sided_inv_raw {z : CyclotomicEightDivAlg} (hz : z ≠ 0) :
    ∃ w : CyclotomicEightDivAlg,
      cyclotomicEightDivMul w z = ⟨1, 0, 0⟩ ∧ cyclotomicEightDivMul z w = ⟨1, 0, 0⟩ := by
  let _ : AddCommGroup CyclotomicEightDivAlg :=
    { add_assoc _ _ _ := CyclotomicEightDivAlg.ext (add_assoc _ _ _) (add_assoc _ _ _)
        (add_assoc _ _ _)
      zero_add _ := CyclotomicEightDivAlg.ext (zero_add _) (zero_add _) (zero_add _)
      add_zero _ := CyclotomicEightDivAlg.ext (add_zero _) (add_zero _) (add_zero _)
      nsmul := nsmulRec, zsmul := zsmulRec
      add_comm _ _ := CyclotomicEightDivAlg.ext (add_comm _ _) (add_comm _ _) (add_comm _ _)
      neg_add_cancel _ := CyclotomicEightDivAlg.ext (neg_add_cancel _) (neg_add_cancel _)
        (neg_add_cancel _)
      sub_eq_add_neg _ _ := CyclotomicEightDivAlg.ext (sub_eq_add_neg _ _)
        (sub_eq_add_neg _ _) (sub_eq_add_neg _ _) }
  let _ : Module (CyclotomicField 8 ℚ) CyclotomicEightDivAlg :=
    { smul a x := ⟨a • x.c0, a • x.c1, a • x.c2⟩
      one_smul _ := CyclotomicEightDivAlg.ext (one_smul _ _) (one_smul _ _) (one_smul _ _)
      mul_smul _ _ _ := CyclotomicEightDivAlg.ext (mul_smul _ _ _) (mul_smul _ _ _)
        (mul_smul _ _ _)
      smul_zero _ := CyclotomicEightDivAlg.ext (smul_zero _) (smul_zero _) (smul_zero _)
      smul_add _ _ _ := CyclotomicEightDivAlg.ext (smul_add _ _ _) (smul_add _ _ _)
        (smul_add _ _ _)
      add_smul _ _ _ := CyclotomicEightDivAlg.ext (add_smul _ _ _) (add_smul _ _ _)
        (add_smul _ _ _)
      zero_smul _ := CyclotomicEightDivAlg.ext (zero_smul _ _) (zero_smul _ _) (zero_smul _ _) }
  let e : CyclotomicEightDivAlg ≃ₗ[CyclotomicField 8 ℚ] (Fin 3 → CyclotomicEightCubicExt) :=
    { toFun := fun x ↦ ![x.c0, x.c1, x.c2], invFun := fun v ↦ ⟨v 0, v 1, v 2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun v ↦ by ext i; fin_cases i <;> rfl
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> rfl
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> rfl }
  have _ : FiniteDimensional (CyclotomicField 8 ℚ) CyclotomicEightDivAlg :=
    Module.Finite.equiv e.symm
  let mulL : CyclotomicEightDivAlg →ₗ[CyclotomicField 8 ℚ] CyclotomicEightDivAlg :=
    { toFun := fun y ↦ z * y, map_add' := div_left_distrib z
      map_smul' := fun a y ↦ by
        change cyclotomicEightDivMul z ⟨a • y.c0, a • y.c1, a • y.c2⟩ =
          ⟨a • (cyclotomicEightDivMul z y).c0, a • (cyclotomicEightDivMul z y).c1,
            a • (cyclotomicEightDivMul z y).c2⟩
        ext : 1 <;> simp only [cyclotomicEightDivMul, Algebra.smul_def, map_mul,
          cubicSigma.commutes] <;> ring }
  obtain ⟨w, hw⟩ := div_exists_left_inv hz
  have hlinj : Function.Injective mulL := (injective_iff_map_eq_zero _).mpr fun _ hy ↦ by
    calc _ = (w * z) * _ := by rw [hw, div_one_mul]
      _ = w * (z * _) := div_mul_assoc w z _
      _ = 0 := by change w * mulL _ = 0; rw [hy, div_mul_zero]
  obtain ⟨v, hv⟩ := (LinearMap.injective_iff_surjective (V := CyclotomicEightDivAlg)).mp hlinj 1
  have hwv : w = v := by calc w = w * (z * v) := by rw [show z * v = 1 from hv, div_mul_one]
    _ = (w * z) * v := (div_mul_assoc w z v).symm
    _ = v := by rw [hw, div_one_mul]
  exact ⟨w, hw, hwv ▸ hv⟩

end DivRingSetup

/-- Every nonzero element of `CyclotomicEightDivAlg` has a two-sided multiplicative inverse. -/
theorem exists_two_sided_inv_cyclotomicEightDivAlg {z : CyclotomicEightDivAlg}
    (hz : z ≠ ⟨0, 0, 0⟩) :
    ∃ w : CyclotomicEightDivAlg,
      cyclotomicEightDivMul w z = ⟨1, 0, 0⟩ ∧ cyclotomicEightDivMul z w = ⟨1, 0, 0⟩ :=
  div_exists_two_sided_inv_raw hz

/-- Division ring instance on `CyclotomicEightDivAlg`. -/
noncomputable instance instDivisionRingCyclotomicEightDivAlg :
    DivisionRing CyclotomicEightDivAlg :=
  let _ : Zero CyclotomicEightDivAlg := ⟨⟨0, 0, 0⟩⟩
  let _ : One CyclotomicEightDivAlg := ⟨⟨1, 0, 0⟩⟩
  let _ : Add CyclotomicEightDivAlg := ⟨fun x y ↦ ⟨x.c0 + y.c0, x.c1 + y.c1, x.c2 + y.c2⟩⟩
  let _ : Neg CyclotomicEightDivAlg := ⟨fun x ↦ ⟨-x.c0, -x.c1, -x.c2⟩⟩
  let _ : Sub CyclotomicEightDivAlg := ⟨fun x y ↦ ⟨x.c0 - y.c0, x.c1 - y.c1, x.c2 - y.c2⟩⟩
  let _ : Mul CyclotomicEightDivAlg := ⟨cyclotomicEightDivMul⟩
  let invFn : CyclotomicEightDivAlg → CyclotomicEightDivAlg := fun z ↦ by
    classical
    exact if hz : z = ⟨0, 0, 0⟩ then ⟨0, 0, 0⟩
      else (exists_two_sided_inv_cyclotomicEightDivAlg hz).choose
  let _ : Inv CyclotomicEightDivAlg := ⟨invFn⟩
  let _ : Div CyclotomicEightDivAlg := ⟨fun x y ↦ cyclotomicEightDivMul x (invFn y)⟩
  let _ : NPow CyclotomicEightDivAlg := ⟨npowRec⟩
  let _ : ZPow CyclotomicEightDivAlg := ⟨zpowRec⟩
  let _ : NatCast CyclotomicEightDivAlg := ⟨Nat.unaryCast⟩
  let _ : IntCast CyclotomicEightDivAlg := ⟨Int.castDef⟩
  let _ : NNRatCast CyclotomicEightDivAlg := ⟨NNRat.castRec⟩
  let _ : RatCast CyclotomicEightDivAlg := ⟨Rat.castRec⟩
  { zero := ⟨0, 0, 0⟩, one := ⟨1, 0, 0⟩
    add x y := ⟨x.c0 + y.c0, x.c1 + y.c1, x.c2 + y.c2⟩
    neg x := ⟨-x.c0, -x.c1, -x.c2⟩, sub x y := ⟨x.c0 - y.c0, x.c1 - y.c1, x.c2 - y.c2⟩
    mul := cyclotomicEightDivMul, nsmul := nsmulRec, zsmul := zsmulRec, npow := npowRec
    add_assoc _ _ _ := CyclotomicEightDivAlg.ext (add_assoc _ _ _) (add_assoc _ _ _)
      (add_assoc _ _ _)
    zero_add _ := CyclotomicEightDivAlg.ext (zero_add _) (zero_add _) (zero_add _)
    add_zero _ := CyclotomicEightDivAlg.ext (add_zero _) (add_zero _) (add_zero _)
    add_comm _ _ := CyclotomicEightDivAlg.ext (add_comm _ _) (add_comm _ _) (add_comm _ _)
    neg_add_cancel _ := CyclotomicEightDivAlg.ext (neg_add_cancel _) (neg_add_cancel _)
      (neg_add_cancel _)
    sub_eq_add_neg _ _ := CyclotomicEightDivAlg.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
      (sub_eq_add_neg _ _)
    zero_mul x := by exact div_zero_mul x, mul_zero x := by exact div_mul_zero x
    one_mul x := by exact div_one_mul x, mul_one x := by exact div_mul_one x
    mul_assoc x y z := by exact div_mul_assoc x y z
    left_distrib x y z := by exact div_left_distrib x y z
    right_distrib x y z := by exact div_right_distrib x y z
    exists_pair_ne := ⟨⟨1, 0, 0⟩, ⟨0, 0, 0⟩, fun h ↦
      one_ne_zero (congrArg CyclotomicEightDivAlg.c0 h)⟩
    inv := invFn
    mul_inv_cancel z hz := by
      classical
      change cyclotomicEightDivMul z (invFn z) = ⟨1, 0, 0⟩
      dsimp [invFn]; split_ifs with h
      · exact absurd h hz
      · exact (exists_two_sided_inv_cyclotomicEightDivAlg h).choose_spec.2
    inv_zero := by
      classical
      change invFn ⟨0, 0, 0⟩ = ⟨0, 0, 0⟩
      dsimp [invFn]; split_ifs with h <;> [rfl; exact absurd rfl h]
    nnqsmul q x := (q : CyclotomicEightDivAlg) * x
    qsmul q x := (q : CyclotomicEightDivAlg) * x
    nnqsmul_def _ _ := rfl, qsmul_def _ _ := rfl }

/-- Star involution operation on `CyclotomicEightDivAlg`. -/
noncomputable instance instStarCyclotomicEightDivAlg : Star CyclotomicEightDivAlg :=
  ⟨fun x ↦
    ⟨cubicConj x.c0,
      (algebraMap (CyclotomicField 8 ℚ) CyclotomicEightCubicExt cyclotomicEightCyclicUnit)⁻¹ *
        cubicConj (cubicSigma x.c2),
      (algebraMap (CyclotomicField 8 ℚ) CyclotomicEightCubicExt cyclotomicEightCyclicUnit)⁻¹ *
        cubicConj (cubicSigma (cubicSigma x.c1))⟩⟩

/-- `CyclotomicField 8 ℚ`-algebra instance on `CyclotomicEightDivAlg`. -/
noncomputable instance instAlgebraFCyclotomicEightDivAlg :
    Algebra (CyclotomicField 8 ℚ) CyclotomicEightDivAlg where
  algebraMap :=
    { toFun := fun a ↦ ⟨algebraMap (CyclotomicField 8 ℚ) CyclotomicEightCubicExt a, 0, 0⟩
      map_one' := by ext : 1 <;> first | exact map_one _ | rfl
      map_mul' a b := by
        ext : 1
        · change algebraMap (CyclotomicField 8 ℚ) CyclotomicEightCubicExt (a * b) =
            (cyclotomicEightDivMul ⟨algebraMap _ _ a, 0, 0⟩ ⟨algebraMap _ _ b, 0, 0⟩).c0
          simp [cyclotomicEightDivMul]
        · change (0 : CyclotomicEightCubicExt) =
            (cyclotomicEightDivMul ⟨algebraMap _ _ a, 0, 0⟩ ⟨algebraMap _ _ b, 0, 0⟩).c1
          simp [cyclotomicEightDivMul]
        · change (0 : CyclotomicEightCubicExt) =
            (cyclotomicEightDivMul ⟨algebraMap _ _ a, 0, 0⟩ ⟨algebraMap _ _ b, 0, 0⟩).c2
          simp [cyclotomicEightDivMul]
      map_zero' := by ext : 1 <;> first | exact map_zero _ | rfl
      map_add' a b := by
        ext : 1
        · change algebraMap (CyclotomicField 8 ℚ) CyclotomicEightCubicExt (a + b) =
            algebraMap _ _ a + algebraMap _ _ b
          simp [map_add]
        · change (0 : CyclotomicEightCubicExt) = 0 + 0; simp
        · change (0 : CyclotomicEightCubicExt) = 0 + 0; simp }
  smul a x := ⟨a • x.c0, a • x.c1, a • x.c2⟩
  commutes' a x := by
    ext : 1
    · change (cyclotomicEightDivMul ⟨algebraMap _ _ a, 0, 0⟩ x).c0 =
        (cyclotomicEightDivMul x ⟨algebraMap _ _ a, 0, 0⟩).c0
      simp [cyclotomicEightDivMul, mul_comm]
    · change (cyclotomicEightDivMul ⟨algebraMap _ _ a, 0, 0⟩ x).c1 =
        (cyclotomicEightDivMul x ⟨algebraMap _ _ a, 0, 0⟩).c1
      simp [cyclotomicEightDivMul, AlgEquiv.commutes, mul_comm]
    · change (cyclotomicEightDivMul ⟨algebraMap _ _ a, 0, 0⟩ x).c2 =
        (cyclotomicEightDivMul x ⟨algebraMap _ _ a, 0, 0⟩).c2
      simp [cyclotomicEightDivMul, AlgEquiv.commutes, mul_comm]
  smul_def' a x := by
    ext : 1
    · change a • x.c0 = (cyclotomicEightDivMul ⟨algebraMap _ _ a, 0, 0⟩ x).c0
      simp [cyclotomicEightDivMul, Algebra.smul_def]
    · change a • x.c1 = (cyclotomicEightDivMul ⟨algebraMap _ _ a, 0, 0⟩ x).c1
      simp [cyclotomicEightDivMul, Algebra.smul_def]
    · change a • x.c2 = (cyclotomicEightDivMul ⟨algebraMap _ _ a, 0, 0⟩ x).c2
      simp [cyclotomicEightDivMul, Algebra.smul_def]

namespace CyclotomicEightDivAlg

/-- Constant coordinate of `0 : CyclotomicEightDivAlg`. -/
@[simp] theorem zero_c0 : (0 : CyclotomicEightDivAlg).c0 = 0 := rfl

/-- Degree-1 coordinate of `0 : CyclotomicEightDivAlg`. -/
@[simp] theorem zero_c1 : (0 : CyclotomicEightDivAlg).c1 = 0 := rfl

/-- Degree-2 coordinate of `0 : CyclotomicEightDivAlg`. -/
@[simp] theorem zero_c2 : (0 : CyclotomicEightDivAlg).c2 = 0 := rfl

/-- Constant coordinate of `1 : CyclotomicEightDivAlg`. -/
@[simp] theorem one_c0 : (1 : CyclotomicEightDivAlg).c0 = 1 := rfl

/-- Degree-1 coordinate of `1 : CyclotomicEightDivAlg`. -/
@[simp] theorem one_c1 : (1 : CyclotomicEightDivAlg).c1 = 0 := rfl

/-- Degree-2 coordinate of `1 : CyclotomicEightDivAlg`. -/
@[simp] theorem one_c2 : (1 : CyclotomicEightDivAlg).c2 = 0 := rfl

/-- Constant coordinate of a sum in `CyclotomicEightDivAlg`. -/
@[simp] theorem add_c0 (x y : CyclotomicEightDivAlg) : (x + y).c0 = x.c0 + y.c0 := rfl

/-- Degree-1 coordinate of a sum in `CyclotomicEightDivAlg`. -/
@[simp] theorem add_c1 (x y : CyclotomicEightDivAlg) : (x + y).c1 = x.c1 + y.c1 := rfl

/-- Degree-2 coordinate of a sum in `CyclotomicEightDivAlg`. -/
@[simp] theorem add_c2 (x y : CyclotomicEightDivAlg) : (x + y).c2 = x.c2 + y.c2 := rfl

/-- Constant coordinate of negation in `CyclotomicEightDivAlg`. -/
@[simp] theorem neg_c0 (x : CyclotomicEightDivAlg) : (-x).c0 = -x.c0 := rfl

/-- Degree-1 coordinate of negation in `CyclotomicEightDivAlg`. -/
@[simp] theorem neg_c1 (x : CyclotomicEightDivAlg) : (-x).c1 = -x.c1 := rfl

/-- Degree-2 coordinate of negation in `CyclotomicEightDivAlg`. -/
@[simp] theorem neg_c2 (x : CyclotomicEightDivAlg) : (-x).c2 = -x.c2 := rfl

/-- Constant coordinate of subtraction in `CyclotomicEightDivAlg`. -/
@[simp] theorem sub_c0 (x y : CyclotomicEightDivAlg) : (x - y).c0 = x.c0 - y.c0 := rfl

/-- Degree-1 coordinate of subtraction in `CyclotomicEightDivAlg`. -/
@[simp] theorem sub_c1 (x y : CyclotomicEightDivAlg) : (x - y).c1 = x.c1 - y.c1 := rfl

/-- Degree-2 coordinate of subtraction in `CyclotomicEightDivAlg`. -/
@[simp] theorem sub_c2 (x y : CyclotomicEightDivAlg) : (x - y).c2 = x.c2 - y.c2 := rfl

/-- Constant coordinate of a product in `CyclotomicEightDivAlg`. -/
@[simp] theorem mul_c0 (x y : CyclotomicEightDivAlg) : (x * y).c0 =
    x.c0 * y.c0 +
      algebraMap (CyclotomicField 8 ℚ) CyclotomicEightCubicExt cyclotomicEightCyclicUnit *
        x.c1 * cubicSigma y.c2 +
      algebraMap (CyclotomicField 8 ℚ) CyclotomicEightCubicExt cyclotomicEightCyclicUnit *
        x.c2 * cubicSigma (cubicSigma y.c1) := rfl

/-- Degree-1 coordinate of a product in `CyclotomicEightDivAlg`. -/
@[simp] theorem mul_c1 (x y : CyclotomicEightDivAlg) : (x * y).c1 =
    x.c0 * y.c1 + x.c1 * cubicSigma y.c0 +
      algebraMap (CyclotomicField 8 ℚ) CyclotomicEightCubicExt cyclotomicEightCyclicUnit *
        x.c2 * cubicSigma (cubicSigma y.c2) := rfl

/-- Degree-2 coordinate of a product in `CyclotomicEightDivAlg`. -/
@[simp] theorem mul_c2 (x y : CyclotomicEightDivAlg) : (x * y).c2 =
    x.c0 * y.c2 + x.c1 * cubicSigma y.c1 + x.c2 * cubicSigma (cubicSigma y.c0) := rfl

/-- Constant coordinate of `star x` in `CyclotomicEightDivAlg`. -/
@[simp] theorem star_c0 (x : CyclotomicEightDivAlg) : (star x).c0 = cubicConj x.c0 := rfl

/-- Degree-1 coordinate of `star x` in `CyclotomicEightDivAlg`. -/
@[simp] theorem star_c1 (x : CyclotomicEightDivAlg) : (star x).c1 =
    (algebraMap (CyclotomicField 8 ℚ) CyclotomicEightCubicExt cyclotomicEightCyclicUnit)⁻¹ *
      cubicConj (cubicSigma x.c2) := rfl

/-- Degree-2 coordinate of `star x` in `CyclotomicEightDivAlg`. -/
@[simp] theorem star_c2 (x : CyclotomicEightDivAlg) : (star x).c2 =
    (algebraMap (CyclotomicField 8 ℚ) CyclotomicEightCubicExt cyclotomicEightCyclicUnit)⁻¹ *
      cubicConj (cubicSigma (cubicSigma x.c1)) := rfl

/-- Constant coordinate of `algebraMap F B a`. -/
@[simp] theorem algebraMap_c0 (a : CyclotomicField 8 ℚ) :
    (algebraMap (CyclotomicField 8 ℚ) CyclotomicEightDivAlg a).c0 =
      algebraMap (CyclotomicField 8 ℚ) CyclotomicEightCubicExt a := rfl

/-- Degree-1 coordinate of `algebraMap F B a`. -/
@[simp] theorem algebraMap_c1 (a : CyclotomicField 8 ℚ) :
    (algebraMap (CyclotomicField 8 ℚ) CyclotomicEightDivAlg a).c1 = 0 := rfl

/-- Degree-2 coordinate of `algebraMap F B a`. -/
@[simp] theorem algebraMap_c2 (a : CyclotomicField 8 ℚ) :
    (algebraMap (CyclotomicField 8 ℚ) CyclotomicEightDivAlg a).c2 = 0 := rfl

end CyclotomicEightDivAlg

private noncomputable def incL (x : CyclotomicEightCubicExt) : CyclotomicEightDivAlg := ⟨x, 0, 0⟩

private noncomputable def uGen : CyclotomicEightDivAlg := ⟨0, 1, 0⟩

/-- `*`-ring instance on `CyclotomicEightDivAlg`. -/
noncomputable instance instStarRingCyclotomicEightDivAlg : StarRing CyclotomicEightDivAlg where
  star_involutive x := by
    have ha : a8L⁻¹ * a8L = 1 := inv_mul_cancel₀ a8L_ne_zero
    ext : 1 <;> simp only [CyclotomicEightDivAlg.star_c0, CyclotomicEightDivAlg.star_c1,
      CyclotomicEightDivAlg.star_c2, map_mul, show (algebraMap (CyclotomicField 8 ℚ)
        CyclotomicEightCubicExt cyclotomicEightCyclicUnit) = a8L from rfl,
      cubicSigma_a8L_inv, cubicConj_a8L_inv, cubicConj_comm_cubicSigma, cubicConj_cubicConj,
      cubicSigma_cubed] <;> rw [← mul_assoc, ha, one_mul]
  star_add _ _ := by
    ext : 1 <;> simp [CyclotomicEightDivAlg.star_c0, CyclotomicEightDivAlg.star_c1,
      CyclotomicEightDivAlg.star_c2, mul_add]
  star_mul x y := by
    ext : 1
    · simp only [CyclotomicEightDivAlg.star_c0, CyclotomicEightDivAlg.mul_c0,
        CyclotomicEightDivAlg.star_c1, CyclotomicEightDivAlg.star_c2, map_add, map_mul,
        show (algebraMap (CyclotomicField 8 ℚ) CyclotomicEightCubicExt
          cyclotomicEightCyclicUnit) = a8L from rfl,
        cubicConj_a8L, cubicSigma_a8L_inv, cubicConj_comm_cubicSigma, cubicSigma_cubed]
      field_simp [a8L_ne_zero]
    · simp only [CyclotomicEightDivAlg.star_c1, CyclotomicEightDivAlg.mul_c2,
        CyclotomicEightDivAlg.mul_c1, CyclotomicEightDivAlg.star_c0,
        CyclotomicEightDivAlg.star_c2, map_add, map_mul,
        show (algebraMap (CyclotomicField 8 ℚ) CyclotomicEightCubicExt
          cyclotomicEightCyclicUnit) = a8L from rfl,
        cubicSigma_a8L_inv, cubicConj_comm_cubicSigma, cubicSigma_cubed]
      field_simp [a8L_ne_zero]; ring
    · simp only [CyclotomicEightDivAlg.star_c2, CyclotomicEightDivAlg.mul_c1,
        CyclotomicEightDivAlg.mul_c2, CyclotomicEightDivAlg.star_c0,
        CyclotomicEightDivAlg.star_c1, map_add, map_mul,
        show (algebraMap (CyclotomicField 8 ℚ) CyclotomicEightCubicExt
          cyclotomicEightCyclicUnit) = a8L from rfl,
        cubicConj_a8L, cubicSigma_a8L_inv, cubicConj_comm_cubicSigma, cubicSigma_cubed]
      field_simp [a8L_ne_zero]; ring

/-- Rational algebra instance on `CyclotomicEightDivAlg` by restriction along `ℚ → F`. -/
noncomputable instance instAlgebraRatCyclotomicEightDivAlg : Algebra ℚ CyclotomicEightDivAlg :=
  Algebra.compHom CyclotomicEightDivAlg (algebraMap ℚ (CyclotomicField 8 ℚ))

/-- Scalar tower `ℚ → F → CyclotomicEightDivAlg`. -/
instance instIsScalarTowerRatFCyclotomicEightDivAlg :
    IsScalarTower ℚ (CyclotomicField 8 ℚ) CyclotomicEightDivAlg :=
  IsScalarTower.of_algebraMap_eq fun _ ↦ rfl

private noncomputable def divLinearEquivF :
    CyclotomicEightDivAlg ≃ₗ[CyclotomicField 8 ℚ] (Fin 3 → CyclotomicEightCubicExt) where
  toFun x := ![x.c0, x.c1, x.c2]; invFun v := ⟨v 0, v 1, v 2⟩
  left_inv _ := rfl; right_inv v := by ext i; fin_cases i <;> rfl
  map_add' _ _ := by ext i; fin_cases i <;> simp
  map_smul' _ _ := by ext i; fin_cases i <;> rfl

/-- Finite dimensionality of `CyclotomicEightDivAlg` over `F = CyclotomicField 8 ℚ`. -/
instance instFiniteDimensionalFCyclotomicEightDivAlg :
    FiniteDimensional (CyclotomicField 8 ℚ) CyclotomicEightDivAlg :=
  Module.Finite.equiv divLinearEquivF.symm

/-- Finite dimensionality of `CyclotomicEightDivAlg` over `ℚ`. -/
instance instFiniteDimensionalRatCyclotomicEightDivAlg :
    FiniteDimensional ℚ CyclotomicEightDivAlg :=
  Module.Finite.trans (CyclotomicField 8 ℚ) CyclotomicEightDivAlg

/-- Dimension `[CyclotomicEightDivAlg : CyclotomicField 8 ℚ] = 9`. -/
theorem finrank_F_cyclotomicEightDivAlg :
    Module.finrank (CyclotomicField 8 ℚ) CyclotomicEightDivAlg = 9 := by
  rw [divLinearEquivF.finrank_eq, Module.finrank_pi_fintype, finrank_cyclotomicEightCubicExt]
  norm_num

/-- Centrality of `CyclotomicEightDivAlg` over `CyclotomicField 8 ℚ`. -/
instance instIsCentralFCyclotomicEightDivAlg :
    Algebra.IsCentral (CyclotomicField 8 ℚ) CyclotomicEightDivAlg := by
  refine Algebra.IsCentral.mk fun z hz ↦ ?_; rw [Subalgebra.mem_center_iff] at hz
  have hη := hz (incL cubicExtGen)
  have hc1 : z.c1 = 0 := by
    have h1 := congrArg CyclotomicEightDivAlg.c1 hη
    simp only [incL, CyclotomicEightDivAlg.mul_c1, zero_mul, map_zero, mul_zero, add_zero,
      zero_add] at h1
    have hne : cubicExtGen - cubicSigma cubicExtGen ≠ 0 := fun h ↦ by
      have hlin : algebraMap (CyclotomicField 8 ℚ) CyclotomicEightCubicExt 2 +
          algebraMap _ _ (-3 : CyclotomicField 8 ℚ) * cubicExtGen +
          algebraMap _ _ (-1 : CyclotomicField 8 ℚ) * cubicExtGen ^ 2 = 0 := by
        simp only [map_ofNat, map_neg, map_one, neg_mul, one_mul]
        linear_combination -h - cubicSigma_gen
      have h2 := (linear_indep_cubic hlin).2.2; norm_num at h2
    exact (mul_eq_zero.mp (by rw [sub_mul, h1, mul_comm z.c1, sub_self])).resolve_left hne
  have hc2 : z.c2 = 0 := by
    have h2 := congrArg CyclotomicEightDivAlg.c2 hη
    simp only [incL, CyclotomicEightDivAlg.mul_c2, zero_mul, map_zero, mul_zero, add_zero,
      zero_add] at h2
    have hne : cubicExtGen - cubicSigma (cubicSigma cubicExtGen) ≠ 0 := fun h ↦ by
      have hlin : algebraMap (CyclotomicField 8 ℚ) CyclotomicEightCubicExt (-3) +
          algebraMap _ _ (0 : CyclotomicField 8 ℚ) * cubicExtGen +
          algebraMap _ _ (1 : CyclotomicField 8 ℚ) * cubicExtGen ^ 2 = 0 := by
        simp only [map_neg, map_ofNat, map_zero, zero_mul, map_one, one_mul, add_zero]
        linear_combination -h - cubicSigma_sq_gen
      have h2' := (linear_indep_cubic hlin).2.2; norm_num at h2'
    exact (mul_eq_zero.mp (by rw [sub_mul, h2, mul_comm z.c2, sub_self])).resolve_left hne
  have hc0_fix : cubicSigma z.c0 = z.c0 := by
    simpa only [uGen, CyclotomicEightDivAlg.mul_c1, hc1, hc2, zero_mul, mul_zero, add_zero,
      zero_add, mul_one, one_mul] using congrArg CyclotomicEightDivAlg.c1 (hz uGen)
  obtain ⟨a, ha⟩ := (cubicSigma_eq_self_iff z.c0).mp hc0_fix
  exact Algebra.mem_bot.mpr ⟨a, CyclotomicEightDivAlg.ext ha hc1.symm hc2.symm⟩

/-- Degree `deg_F(CyclotomicEightDivAlg) = 3`. -/
theorem deg_cyclotomicEightDivAlg :
    TauCeti.Algebra.deg (CyclotomicField 8 ℚ) CyclotomicEightDivAlg = 3 :=
  TauCeti.Algebra.deg_eq_of_finrank_eq_sq (by rw [finrank_F_cyclotomicEightDivAlg]; norm_num)

/-- The star involution on `CyclotomicEightDivAlg` is of the second kind over
`CyclotomicField 8 ℚ`. -/
instance instIsSecondKindCyclotomicEightDivAlg :
    IsSecondKindInvolution (CyclotomicField 8 ℚ) CyclotomicEightDivAlg where
  star_algebraMap a := by ext : 1 <;> simp [cubicConj_algebraMap]

private theorem mul_star_c0 (x : CyclotomicEightDivAlg) :
    (x * star x).c0 = x.c0 * cubicConj x.c0 + x.c1 * cubicConj x.c1 + x.c2 * cubicConj x.c2 := by
  simp only [CyclotomicEightDivAlg.mul_c0, CyclotomicEightDivAlg.star_c0,
    CyclotomicEightDivAlg.star_c1, CyclotomicEightDivAlg.star_c2, map_mul,
    show (algebraMap (CyclotomicField 8 ℚ) CyclotomicEightCubicExt
      cyclotomicEightCyclicUnit) = a8L from rfl,
    cubicSigma_a8L_inv, cubicConj_comm_cubicSigma, cubicSigma_cubed]
  field_simp [a8L_ne_zero]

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

/-- Positive involution instance on `CyclotomicEightDivAlg` over `ℚ`. -/
instance instIsPositiveInvolutionCyclotomicEightDivAlg :
    IsPositiveInvolution ℚ CyclotomicEightDivAlg where
  trace_mul_star_pos x hx := by
    rw [algTrace_rat_divAlg_eq, mul_star_c0, map_add, map_add]
    have hnn (y : CyclotomicEightCubicExt) :
        0 ≤ algTrace ℚ CyclotomicEightCubicExt (y * cubicConj y) := by
      by_cases hy : y = 0 <;> [simp [hy]; exact (algTrace_cubicExt_mul_cubicConj_pos hy).le]
    by_cases h0 : x.c0 = 0
    · by_cases h1 : x.c1 = 0
      · have h2 : x.c2 ≠ 0 := fun h2 ↦ hx (CyclotomicEightDivAlg.ext h0 h1 h2)
        linarith [hnn x.c0, hnn x.c1, algTrace_cubicExt_mul_cubicConj_pos h2]
      · linarith [hnn x.c0, hnn x.c2, algTrace_cubicExt_mul_cubicConj_pos h1]
    · linarith [hnn x.c1, hnn x.c2, algTrace_cubicExt_mul_cubicConj_pos h0]

end DivisionAlgebra

/-! ### 2. Galois Automorphism Group, Cyclic Algebra Bridge, and Brauer Class -/

section CyclicAlgebraBridge

open Polynomial

local instance instIsCMFieldCyclotomicEightBridge : IsCMField (CyclotomicField 8 ℚ) :=
  isCMField_cyclotomicEight

private theorem cubicPolyF8_map_eq_poly :
    cubicPolyF8.map (algebraMap (CyclotomicField 8 ℚ) CyclotomicEightCubicExt) =
      X ^ 3 + X ^ 2 - 4 * X + 1 := by
  change ((X ^ 3 + X ^ 2 - 4 * X + 1 : ℚ[X]).map (algebraMap ℚ (CyclotomicField 8 ℚ))).map
    (algebraMap (CyclotomicField 8 ℚ) CyclotomicEightCubicExt) = X ^ 3 + X ^ 2 - 4 * X + 1
  rw [Polynomial.map_map]
  simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_one, Polynomial.map_ofNat]

private theorem cubicPolyF8_map_eq :
    cubicPolyF8.map (algebraMap (CyclotomicField 8 ℚ) CyclotomicEightCubicExt) =
      (X - C cubicExtGen) * (X - C (cubicSigma cubicExtGen)) *
        (X - C (cubicSigma (cubicSigma cubicExtGen))) := by
  have h3 : (C cubicExtGen : CyclotomicEightCubicExt[X]) ^ 3 =
      -(C cubicExtGen) ^ 2 + 4 * C cubicExtGen - 1 := by
    have h := congrArg (C : CyclotomicEightCubicExt → CyclotomicEightCubicExt[X])
      cubicExtGen_pow_three
    simpa only [map_add, map_sub, map_neg, map_mul, map_pow, map_one, map_ofNat] using h
  have h4 : (C cubicExtGen : CyclotomicEightCubicExt[X]) ^ 4 =
      5 * (C cubicExtGen) ^ 2 - 5 * C cubicExtGen + 1 := by
    calc (C cubicExtGen : CyclotomicEightCubicExt[X]) ^ 4
        = C cubicExtGen * (C cubicExtGen) ^ 3 := by ring
      _ = C cubicExtGen * (-(C cubicExtGen) ^ 2 + 4 * C cubicExtGen - 1) := by rw [h3]
      _ = -(C cubicExtGen) ^ 3 + 4 * (C cubicExtGen) ^ 2 - C cubicExtGen := by ring
      _ = -(-(C cubicExtGen) ^ 2 + 4 * C cubicExtGen - 1) +
            4 * (C cubicExtGen) ^ 2 - C cubicExtGen := by rw [h3]
      _ = 5 * (C cubicExtGen) ^ 2 - 5 * C cubicExtGen + 1 := by ring
  have h5 : (C cubicExtGen : CyclotomicEightCubicExt[X]) ^ 5 =
      -10 * (C cubicExtGen) ^ 2 + 21 * C cubicExtGen - 5 := by
    calc (C cubicExtGen : CyclotomicEightCubicExt[X]) ^ 5
        = C cubicExtGen * (C cubicExtGen) ^ 4 := by ring
      _ = C cubicExtGen * (5 * (C cubicExtGen) ^ 2 - 5 * C cubicExtGen + 1) := by rw [h4]
      _ = 5 * (C cubicExtGen) ^ 3 - 5 * (C cubicExtGen) ^ 2 + C cubicExtGen := by ring
      _ = 5 * (-(C cubicExtGen) ^ 2 + 4 * C cubicExtGen - 1) -
            5 * (C cubicExtGen) ^ 2 + C cubicExtGen := by rw [h3]
      _ = -10 * (C cubicExtGen) ^ 2 + 21 * C cubicExtGen - 5 := by ring
  rw [cubicPolyF8_map_eq_poly, cubicSigma_sq_gen, cubicSigma_gen]
  simp only [map_add, map_sub, map_neg, map_mul, map_pow, map_ofNat]
  ring_nf; rw [h5, h4, h3]; ring

private theorem algEquiv_ext_gen {τ₁ τ₂ : CyclotomicEightCubicExt ≃ₐ[CyclotomicField 8 ℚ]
      CyclotomicEightCubicExt} (h : τ₁ cubicExtGen = τ₂ cubicExtGen) : τ₁ = τ₂ := by
  ext x; obtain ⟨c₀, c₁, c₂, rfl⟩ := cubicExt_basis_decomp x
  simp only [map_add, map_mul, map_pow, AlgEquiv.commutes, h]

private theorem cubicExtAut_cases
    (τ : CyclotomicEightCubicExt ≃ₐ[CyclotomicField 8 ℚ] CyclotomicEightCubicExt) :
    τ = 1 ∨ τ = cubicSigma ∨ τ = cubicSigma ^ 2 := by
  have hrt : (τ cubicExtGen) ^ 3 + (τ cubicExtGen) ^ 2 - 4 * (τ cubicExtGen) + 1 = 0 := by
    simpa only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, map_zero] using
      congrArg τ cubicExtGen_poly
  have hev := congrArg (eval (τ cubicExtGen)) cubicPolyF8_map_eq
  have hlhs : eval (τ cubicExtGen)
      (cubicPolyF8.map (algebraMap (CyclotomicField 8 ℚ) CyclotomicEightCubicExt)) = 0 := by
    rw [cubicPolyF8_map_eq_poly]
    simpa only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_one, eval_ofNat] using hrt
  rw [hlhs] at hev
  simp only [eval_mul, eval_sub, eval_X, eval_C] at hev
  rcases mul_eq_zero.mp hev.symm with h12 | h3
  · rcases mul_eq_zero.mp h12 with h1 | h2
    · exact Or.inl (algEquiv_ext_gen (sub_eq_zero.mp h1))
    · exact Or.inr (Or.inl (algEquiv_ext_gen (sub_eq_zero.mp h2)))
  · refine Or.inr (Or.inr (algEquiv_ext_gen ?_))
    rw [sub_eq_zero.mp h3]; rfl

private theorem cubicSigma_sq_ne_one : cubicSigma ^ 2 ≠ 1 := fun h ↦ by
  have h1 : cubicSigma = 1 := by
    calc cubicSigma = cubicSigma * (cubicSigma ^ 2) := by rw [h, mul_one]
      _ = 1 := AlgEquiv.ext fun x ↦ by
        change cubicSigma (cubicSigma (cubicSigma x)) = x; exact cubicSigma_cubed x
  exact cubicSigma_ne_one h1

private theorem cubicSigma_sq_ne_sigma : cubicSigma ^ 2 ≠ cubicSigma := fun h ↦
  cubicSigma_ne_one <| by
    have := congrArg (· * cubicSigma⁻¹) h
    simpa [sq, mul_assoc] using this

/-- Every `F`-automorphism of `CyclotomicEightCubicExt` is a power of `cubicSigma`. -/
theorem cyclotomicEightCubic_mem_zpowers
    (τ : CyclotomicEightCubicExt ≃ₐ[CyclotomicField 8 ℚ] CyclotomicEightCubicExt) :
    τ ∈ Subgroup.zpowers cubicSigma := by
  rcases cubicExtAut_cases τ with rfl | rfl | rfl
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp⟩
  · exact ⟨2, by simp⟩

private theorem cubicSigma_orderOf : orderOf cubicSigma = 3 := by
  refine (orderOf_eq_iff (by decide : 0 < 3)).mpr ⟨AlgEquiv.ext fun x ↦ cubicSigma_cubed x, ?_⟩
  intro m hm0 hm3; interval_cases m
  · exact cubicSigma_ne_one
  · exact cubicSigma_sq_ne_one

private theorem univ_aut_eq
    [DecidableEq (CyclotomicEightCubicExt ≃ₐ[CyclotomicField 8 ℚ] CyclotomicEightCubicExt)] :
    (Finset.univ : Finset
      (CyclotomicEightCubicExt ≃ₐ[CyclotomicField 8 ℚ] CyclotomicEightCubicExt)) =
      {1, cubicSigma, cubicSigma ^ 2} := by
  ext τ; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  exact cubicExtAut_cases τ

/-- `CyclotomicEightCubicExt` is a Galois extension of `CyclotomicField 8 ℚ`. -/
instance instIsGaloisCyclotomicEightCubicExt :
    IsGalois (CyclotomicField 8 ℚ) CyclotomicEightCubicExt := by
  classical
  refine IsGalois.of_card_aut_eq_finrank (CyclotomicField 8 ℚ) CyclotomicEightCubicExt ?_
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ, univ_aut_eq,
    Finset.card_insert_of_notMem, Finset.card_pair cubicSigma_sq_ne_sigma.symm,
    finrank_cyclotomicEightCubicExt]
  simp [cubicSigma_ne_one.symm, cubicSigma_sq_ne_one.symm]

private noncomputable def incC (x : CyclotomicEightCubicExt) :
    PaperLib.BrauerGroup.CyclicAlgebra cyclotomicEightCubic_mem_zpowers
      cyclotomicEightCyclicUnitUnit :=
  TauCeti.CrossedProduct.inc _ x

private noncomputable def uC :
    PaperLib.BrauerGroup.CyclicAlgebra cyclotomicEightCubic_mem_zpowers
      cyclotomicEightCyclicUnitUnit :=
  TauCeti.CrossedProduct.basis _ cubicSigma

private theorem uC_mul_inc (x : CyclotomicEightCubicExt) :
    uC * incC x = incC (cubicSigma x) * uC :=
  PaperLib.BrauerGroup.CrossedProduct.basis_cyclic_mul_inc
    cyclotomicEightCubic_mem_zpowers cyclotomicEightCyclicUnitUnit x

private theorem uC_sq_mul_inc (x : CyclotomicEightCubicExt) :
    uC ^ 2 * incC x = incC (cubicSigma (cubicSigma x)) * uC ^ 2 := by
  rw [sq, mul_assoc, uC_mul_inc, ← mul_assoc, uC_mul_inc, mul_assoc]

private theorem uC_cubed : uC ^ 3 = incC a8L := by
  have hord : 1 < orderOf cubicSigma := by rw [cubicSigma_orderOf]; norm_num
  have h := PaperLib.BrauerGroup.CrossedProduct.basis_cyclic_pow_orderOf
    cyclotomicEightCubic_mem_zpowers cyclotomicEightCyclicUnitUnit hord
  rw [cubicSigma_orderOf] at h
  change uC ^ 3 = algebraMap (CyclotomicField 8 ℚ) _ (cyclotomicEightCyclicUnitUnit : _) at h
  rw [h, val_cyclotomicEightCyclicUnitUnit]
  exact ((TauCeti.CrossedProduct.inc _).commutes cyclotomicEightCyclicUnit).symm

private theorem uC_mul_uC_sq : uC * uC ^ 2 = incC a8L := by rw [← pow_succ', uC_cubed]

private theorem uC_sq_mul_uC : uC ^ 2 * uC = incC a8L := by rw [← pow_succ, uC_cubed]

private theorem uC_sq_mul_uC_sq : uC ^ 2 * uC ^ 2 = incC a8L * uC := by
  rw [show uC ^ 2 * uC ^ 2 = uC ^ 3 * uC by
    rw [← pow_add, show (2 : ℕ) + 2 = 3 + 1 by decide, pow_add, pow_one], uC_cubed]

private theorem incC_a8L_comm
    (p : PaperLib.BrauerGroup.CyclicAlgebra cyclotomicEightCubic_mem_zpowers
      cyclotomicEightCyclicUnitUnit) :
    incC a8L * p = p * incC a8L := by
  have h : incC a8L = algebraMap (CyclotomicField 8 ℚ) _ cyclotomicEightCyclicUnit :=
    (TauCeti.CrossedProduct.inc (PaperLib.BrauerGroup.TwoCocycle.cyclic
      cyclotomicEightCubic_mem_zpowers cyclotomicEightCyclicUnitUnit)).commutes
      cyclotomicEightCyclicUnit
  rw [h]; exact Algebra.commutes _ _

private noncomputable def divToCyclic :
    CyclotomicEightDivAlg →ₐ[CyclotomicField 8 ℚ]
      PaperLib.BrauerGroup.CyclicAlgebra cyclotomicEightCubic_mem_zpowers
        cyclotomicEightCyclicUnitUnit where
  toFun x := incC x.c0 + incC x.c1 * uC + incC x.c2 * uC ^ 2
  map_one' := by simp [incC]
  map_zero' := by simp [incC]
  map_add' x y := by
    simp only [CyclotomicEightDivAlg.add_c0, CyclotomicEightDivAlg.add_c1,
      CyclotomicEightDivAlg.add_c2, incC, map_add, add_mul]; abel
  map_mul' x y := by
    let t00 := incC (x.c0 * y.c0)
    let t01 := incC (x.c0 * y.c1) * uC
    let t02 := incC (x.c0 * y.c2) * uC ^ 2
    let t10 := incC (x.c1 * cubicSigma y.c0) * uC
    let t11 := incC (x.c1 * cubicSigma y.c1) * uC ^ 2
    let t12 := incC (a8L * x.c1 * cubicSigma y.c2)
    let t20 := incC (x.c2 * cubicSigma (cubicSigma y.c0)) * uC ^ 2
    let t21 := incC (a8L * x.c2 * cubicSigma (cubicSigma y.c1))
    let t22 := incC (a8L * x.c2 * cubicSigma (cubicSigma y.c2)) * uC
    have hlhs :
        incC (x * y).c0 + incC (x * y).c1 * uC + incC (x * y).c2 * uC ^ 2 =
          (t00 + t12 + t21) + (t01 + t10 + t22) + (t02 + t11 + t20) := by
      simp only [CyclotomicEightDivAlg.mul_c0, CyclotomicEightDivAlg.mul_c1,
        CyclotomicEightDivAlg.mul_c2, show (algebraMap (CyclotomicField 8 ℚ)
          CyclotomicEightCubicExt cyclotomicEightCyclicUnit) = a8L from rfl,
        incC, map_add, add_mul, t00, t01, t02, t10, t11, t12, t20, t21, t22]
    have h00 : incC x.c0 * incC y.c0 = t00 := by simp [t00, incC]
    have h01 : incC x.c0 * (incC y.c1 * uC) = t01 := by simp [t01, incC, mul_assoc]
    have h02 : incC x.c0 * (incC y.c2 * uC ^ 2) = t02 := by simp [t02, incC, mul_assoc]
    have h10 : (incC x.c1 * uC) * incC y.c0 = t10 := by
      rw [mul_assoc, uC_mul_inc, ← mul_assoc]; simp [t10, incC]
    have h11 : (incC x.c1 * uC) * (incC y.c1 * uC) = t11 := by
      rw [mul_assoc, ← mul_assoc uC, uC_mul_inc, mul_assoc, ← sq, ← mul_assoc]
      simp [t11, incC]
    have h12 : (incC x.c1 * uC) * (incC y.c2 * uC ^ 2) = t12 := by
      rw [mul_assoc, ← mul_assoc uC, uC_mul_inc, mul_assoc, uC_mul_uC_sq]
      simp only [t12, incC, ← map_mul]; congr 1; ring
    have h20 : (incC x.c2 * uC ^ 2) * incC y.c0 = t20 := by
      rw [mul_assoc, uC_sq_mul_inc, ← mul_assoc]; simp [t20, incC]
    have h21 : (incC x.c2 * uC ^ 2) * (incC y.c1 * uC) = t21 := by
      rw [mul_assoc, ← mul_assoc (uC ^ 2), uC_sq_mul_inc, mul_assoc, uC_sq_mul_uC]
      simp only [t21, incC, ← map_mul]; congr 1; ring
    have h22 : (incC x.c2 * uC ^ 2) * (incC y.c2 * uC ^ 2) = t22 := by
      rw [mul_assoc, ← mul_assoc (uC ^ 2), uC_sq_mul_inc, mul_assoc, uC_sq_mul_uC_sq,
        ← mul_assoc (incC (cubicSigma (cubicSigma y.c2))), ← mul_assoc (incC x.c2)]
      simp only [t22, incC, ← map_mul]; congr 2; ring
    have hrhs :
        (incC x.c0 + incC x.c1 * uC + incC x.c2 * uC ^ 2) *
            (incC y.c0 + incC y.c1 * uC + incC y.c2 * uC ^ 2) =
          (t00 + t01 + t02) + (t10 + t11 + t12) + (t20 + t21 + t22) := by
      simp only [add_mul, mul_add, h00, h01, h02, h10, h11, h12, h20, h21, h22]; abel
    rw [hlhs, hrhs]; abel
  commutes' r := by
    simp only [CyclotomicEightDivAlg.algebraMap_c0, CyclotomicEightDivAlg.algebraMap_c1,
      CyclotomicEightDivAlg.algebraMap_c2, incC, map_zero, zero_mul, add_zero]
    exact (TauCeti.CrossedProduct.inc (PaperLib.BrauerGroup.TwoCocycle.cyclic
      cyclotomicEightCubic_mem_zpowers cyclotomicEightCyclicUnitUnit)).commutes r

private noncomputable def incToDiv :
    CyclotomicEightCubicExt →ₐ[CyclotomicField 8 ℚ] CyclotomicEightDivAlg where
  toFun x := ⟨x, 0, 0⟩
  map_one' := rfl
  map_mul' _ _ := by ext : 1 <;> simp
  map_zero' := rfl
  map_add' _ _ := by ext : 1 <;> simp
  commutes' _ := rfl

private noncomputable def autToDiv
    (τ : CyclotomicEightCubicExt ≃ₐ[CyclotomicField 8 ℚ] CyclotomicEightCubicExt) :
    CyclotomicEightDivAlg := by
  classical exact if τ = 1 then 1 else if τ = cubicSigma then ⟨0, 1, 0⟩ else ⟨0, 0, 1⟩

private theorem autToDiv_one : autToDiv 1 = 1 := by classical simp [autToDiv]

private theorem autToDiv_sigma : autToDiv cubicSigma = ⟨0, 1, 0⟩ := by
  classical simp [autToDiv, cubicSigma_ne_one]

private theorem autToDiv_sigma_sq : autToDiv (cubicSigma ^ 2) = ⟨0, 0, 1⟩ := by
  classical simp [autToDiv, cubicSigma_sq_ne_one, cubicSigma_sq_ne_sigma]

private theorem cubicSigma_pow_two_apply (x : CyclotomicEightCubicExt) :
    (cubicSigma ^ 2) x = cubicSigma (cubicSigma x) := rfl

private theorem cubicSigma_pow_three_eq : cubicSigma ^ 3 = 1 :=
  AlgEquiv.ext fun x ↦ by
    change cubicSigma (cubicSigma (cubicSigma x)) = x; exact cubicSigma_cubed x

private theorem cubicSigma_pow_four_eq : cubicSigma ^ 4 = cubicSigma := by
  rw [show (4 : ℕ) = 3 + 1 by decide, pow_add, cubicSigma_pow_three_eq, one_mul, pow_one]

private noncomputable def cyclicToDiv :
    PaperLib.BrauerGroup.CyclicAlgebra cyclotomicEightCubic_mem_zpowers
        cyclotomicEightCyclicUnitUnit →ₐ[CyclotomicField 8 ℚ]
      CyclotomicEightDivAlg :=
  TauCeti.CrossedProduct.lift incToDiv autToDiv
    (fun σ x ↦ by
      rcases cubicExtAut_cases σ with rfl | rfl | rfl
      · simp [autToDiv_one, incToDiv]
      · simp only [autToDiv_sigma, incToDiv, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk,
          OneHom.coe_mk]
        ext : 1 <;> simp
      · simp only [autToDiv_sigma_sq, incToDiv, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk,
          OneHom.coe_mk, cubicSigma_pow_two_apply]
        ext : 1 <;> simp)
    (fun σ₁ σ₂ ↦ by
      have hord : orderOf cubicSigma = 3 := cubicSigma_orderOf
      rcases cubicExtAut_cases σ₁ with rfl | rfl | rfl <;>
        rcases cubicExtAut_cases σ₂ with rfl | rfl | rfl
      · simp [autToDiv_one]
      · simp [autToDiv_one, autToDiv_sigma]
      · simp [autToDiv_one, autToDiv_sigma_sq]
      · simp [autToDiv_one, autToDiv_sigma]
      · have hc := PaperLib.BrauerGroup.TwoCocycle.cyclic_toFun_pow cyclotomicEightCubic_mem_zpowers
          cyclotomicEightCyclicUnitUnit (i := 1) (j := 1) (by omega) (by omega)
        have hc' : (PaperLib.BrauerGroup.TwoCocycle.cyclic cyclotomicEightCubic_mem_zpowers
            cyclotomicEightCyclicUnitUnit).toFun cubicSigma cubicSigma = 1 := by
          simpa [pow_one, hord] using hc
        rw [← sq cubicSigma, hc', autToDiv_sigma, autToDiv_sigma_sq]
        ext : 1 <;> simp [incToDiv]
      · have hc := PaperLib.BrauerGroup.TwoCocycle.cyclic_toFun_pow cyclotomicEightCubic_mem_zpowers
          cyclotomicEightCyclicUnitUnit (i := 1) (j := 2) (by omega) (by omega)
        have hc' : (PaperLib.BrauerGroup.TwoCocycle.cyclic cyclotomicEightCubic_mem_zpowers
            cyclotomicEightCyclicUnitUnit).toFun cubicSigma (cubicSigma ^ 2) =
            Units.map (algebraMap (CyclotomicField 8 ℚ) CyclotomicEightCubicExt).toMonoidHom
              cyclotomicEightCyclicUnitUnit := by
          simpa [pow_one, hord] using hc
        rw [show cubicSigma * cubicSigma ^ 2 = 1 by rw [← pow_succ', cubicSigma_pow_three_eq],
          hc', autToDiv_sigma, autToDiv_sigma_sq, autToDiv_one]
        ext : 1 <;> simp [incToDiv, val_cyclotomicEightCyclicUnitUnit]
      · simp [autToDiv_one, autToDiv_sigma_sq]
      · have hc := PaperLib.BrauerGroup.TwoCocycle.cyclic_toFun_pow cyclotomicEightCubic_mem_zpowers
          cyclotomicEightCyclicUnitUnit (i := 2) (j := 1) (by omega) (by omega)
        have hc' : (PaperLib.BrauerGroup.TwoCocycle.cyclic cyclotomicEightCubic_mem_zpowers
            cyclotomicEightCyclicUnitUnit).toFun (cubicSigma ^ 2) cubicSigma =
            Units.map (algebraMap (CyclotomicField 8 ℚ) CyclotomicEightCubicExt).toMonoidHom
              cyclotomicEightCyclicUnitUnit := by
          simpa [pow_one, hord] using hc
        rw [show cubicSigma ^ 2 * cubicSigma = 1 by rw [← pow_succ, cubicSigma_pow_three_eq],
          hc', autToDiv_sigma_sq, autToDiv_sigma, autToDiv_one]
        ext : 1 <;> simp [incToDiv, val_cyclotomicEightCyclicUnitUnit]
      · have hc := PaperLib.BrauerGroup.TwoCocycle.cyclic_toFun_pow cyclotomicEightCubic_mem_zpowers
          cyclotomicEightCyclicUnitUnit (i := 2) (j := 2) (by omega) (by omega)
        have hc' : (PaperLib.BrauerGroup.TwoCocycle.cyclic cyclotomicEightCubic_mem_zpowers
            cyclotomicEightCyclicUnitUnit).toFun (cubicSigma ^ 2) (cubicSigma ^ 2) =
            Units.map (algebraMap (CyclotomicField 8 ℚ) CyclotomicEightCubicExt).toMonoidHom
              cyclotomicEightCyclicUnitUnit := by
          simp [hord]
        rw [show cubicSigma ^ 2 * cubicSigma ^ 2 = cubicSigma by
          rw [← pow_add, show 2 + 2 = 4 by decide, cubicSigma_pow_four_eq]]
        rw [hc', autToDiv_sigma_sq, autToDiv_sigma]
        ext : 1 <;> simp [incToDiv, val_cyclotomicEightCyclicUnitUnit])
    (by simp [autToDiv_one])

/-- Explicit `CyclotomicField 8 ℚ`-algebra isomorphism between `CyclotomicEightDivAlg` and the
cyclic crossed-product algebra `PaperLib.BrauerGroup.CyclicAlgebra`. -/
noncomputable def cyclotomicEightDivAlgEquivCyclicAlgebra :
    CyclotomicEightDivAlg ≃ₐ[CyclotomicField 8 ℚ]
      PaperLib.BrauerGroup.CyclicAlgebra cyclotomicEightCubic_mem_zpowers
        cyclotomicEightCyclicUnitUnit :=
  AlgEquiv.ofAlgHom divToCyclic cyclicToDiv
    (TauCeti.CrossedProduct.algHom_ext
      (fun x ↦ by
        change divToCyclic (cyclicToDiv (TauCeti.CrossedProduct.inc _ x)) =
          TauCeti.CrossedProduct.inc _ x
        rw [cyclicToDiv, TauCeti.CrossedProduct.lift_inc]
        simp [divToCyclic, incToDiv, incC])
      (fun τ ↦ by
        change divToCyclic (cyclicToDiv (TauCeti.CrossedProduct.basis _ τ)) =
          TauCeti.CrossedProduct.basis _ τ
        rw [cyclicToDiv, TauCeti.CrossedProduct.lift_basis]
        have hord : orderOf cubicSigma = 3 := cubicSigma_orderOf
        rcases cubicExtAut_cases τ with rfl | rfl | rfl
        · simp [autToDiv_one]
        · simp only [autToDiv_sigma, divToCyclic, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk,
            OneHom.coe_mk, incC, uC, map_zero, zero_mul, map_one, one_mul, zero_add, add_zero]
        · simp only [autToDiv_sigma_sq, divToCyclic, AlgHom.coe_mk, RingHom.coe_mk,
            MonoidHom.coe_mk, OneHom.coe_mk, incC, uC, map_zero, zero_mul, map_one, one_mul,
            zero_add]
          exact PaperLib.BrauerGroup.CrossedProduct.basis_cyclic_pow_eq_basis_pow
            cyclotomicEightCubic_mem_zpowers cyclotomicEightCyclicUnitUnit (i := 2) (by omega)))
    (AlgHom.ext fun x ↦ by
      change cyclicToDiv (divToCyclic x) = x
      simp only [divToCyclic, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
        incC, uC, map_add, map_mul, map_pow, cyclicToDiv, TauCeti.CrossedProduct.lift_inc,
        TauCeti.CrossedProduct.lift_basis, autToDiv_sigma]
      ext : 1 <;> simp [incToDiv, sq])

/-- Forward evaluation formula for `cyclotomicEightDivAlgEquivCyclicAlgebra`. -/
@[simp] theorem cyclotomicEightDivAlgEquivCyclicAlgebra_apply (x : CyclotomicEightDivAlg) :
    cyclotomicEightDivAlgEquivCyclicAlgebra x =
      TauCeti.CrossedProduct.inc _ x.c0 +
        TauCeti.CrossedProduct.inc _ x.c1 * TauCeti.CrossedProduct.basis _ cubicSigma +
        TauCeti.CrossedProduct.inc _ x.c2 * (TauCeti.CrossedProduct.basis _ cubicSigma) ^ 2 := by
  rw [cyclotomicEightDivAlgEquivCyclicAlgebra]; rfl

/-- Inverse of `cyclotomicEightDivAlgEquivCyclicAlgebra` on embedded elements of `L`. -/
@[simp] theorem cyclotomicEightDivAlgEquivCyclicAlgebra_symm_inc (x : CyclotomicEightCubicExt) :
    cyclotomicEightDivAlgEquivCyclicAlgebra.symm (TauCeti.CrossedProduct.inc _ x) = ⟨x, 0, 0⟩ :=
  TauCeti.CrossedProduct.lift_inc _ _ _ _ _ x

/-- Inverse of `cyclotomicEightDivAlgEquivCyclicAlgebra` on the cyclic generator `u_σ`. -/
@[simp] theorem cyclotomicEightDivAlgEquivCyclicAlgebra_symm_basis_sigma :
    cyclotomicEightDivAlgEquivCyclicAlgebra.symm (TauCeti.CrossedProduct.basis _ cubicSigma) =
      ⟨0, 1, 0⟩ := by
  change cyclicToDiv (TauCeti.CrossedProduct.basis _ cubicSigma) = ⟨0, 1, 0⟩
  rw [cyclicToDiv, TauCeti.CrossedProduct.lift_basis, autToDiv_sigma]

/-- Inverse of `cyclotomicEightDivAlgEquivCyclicAlgebra` on `u_{σ²}`. -/
@[simp] theorem cyclotomicEightDivAlgEquivCyclicAlgebra_symm_basis_sigma_sq :
    cyclotomicEightDivAlgEquivCyclicAlgebra.symm
        (TauCeti.CrossedProduct.basis _ (cubicSigma ^ 2)) =
      ⟨0, 0, 1⟩ := by
  change cyclicToDiv (TauCeti.CrossedProduct.basis _ (cubicSigma ^ 2)) = ⟨0, 0, 1⟩
  rw [cyclicToDiv, TauCeti.CrossedProduct.lift_basis, autToDiv_sigma_sq]

/-- Non-norm theorem: `a₈ = (4 + i)/(4 - i)` is not a norm from `Lˣ` to `Fˣ`. -/
theorem cyclotomicEightCyclicUnit_not_mem_normGroup :
    cyclotomicEightCyclicUnitUnit ∉
      TauCeti.normGroup (CyclotomicField 8 ℚ) CyclotomicEightCubicExt := by
  classical
  rw [TauCeti.mem_normGroup_iff]
  rintro ⟨b, hb⟩
  have hnorm :=
    Algebra.norm_eq_prod_automorphisms (CyclotomicField 8 ℚ) (b : CyclotomicEightCubicExt)
  rw [hb, val_cyclotomicEightCyclicUnitUnit] at hnorm
  have hprod :
      (∏ σ : CyclotomicEightCubicExt ≃ₐ[CyclotomicField 8 ℚ] CyclotomicEightCubicExt,
          σ (b : CyclotomicEightCubicExt)) =
        (b : CyclotomicEightCubicExt) * cubicSigma (b : CyclotomicEightCubicExt) *
          cubicSigma (cubicSigma (b : CyclotomicEightCubicExt)) := by
    rw [univ_aut_eq, Finset.prod_insert, Finset.prod_pair cubicSigma_sq_ne_sigma.symm]
    · simp only [AlgEquiv.one_apply, cubicSigma_pow_two_apply, mul_assoc]
    · simp [cubicSigma_ne_one.symm, cubicSigma_sq_ne_one.symm]
  rw [hprod] at hnorm
  exact norm_cubicSigma_ne_cyclicUnit_core (b : CyclotomicEightCubicExt) hnorm.symm

/-- Non-triviality in the Brauer group `TauCeti.BrauerGroup (CyclotomicField 8 ℚ)`. -/
theorem crossedProductClass_cyclotomicEight_ne_one :
    TauCeti.BrauerGroup.crossedProductClass
        (PaperLib.BrauerGroup.TwoCocycle.cyclic cyclotomicEightCubic_mem_zpowers
          cyclotomicEightCyclicUnitUnit) ≠
      1 :=
  mt (PaperLib.BrauerGroup.crossedProductClass_cyclic_eq_one_iff
    cyclotomicEightCubic_mem_zpowers cyclotomicEightCyclicUnitUnit).mp
    cyclotomicEightCyclicUnit_not_mem_normGroup

end CyclicAlgebraBridge

end UnitaryPELShimura
