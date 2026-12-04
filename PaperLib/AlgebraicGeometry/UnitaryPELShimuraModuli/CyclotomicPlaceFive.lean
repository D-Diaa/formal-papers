module

public import PaperLib.AlgebraicGeometry.UnitaryPELShimuraModuli.CyclotomicDivisionAlgebra
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.RingTheory.AdjoinRoot

import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import TauCeti.Algebra.CentralSimple.BaseChange

/-!
# Local `5`-Adic Splitting of `CyclotomicEightDivAlg` over `ℚ₅(√2)`

Constructs the unramified quadratic extension `CyclotomicEightPlace5 = ℚ₅(√2)` over `ℚ₅`, lifts
`F = CyclotomicField 8 ℚ` and `L = CyclotomicEightCubicExt` into `ℚ₅(√2)` via Hensel's lemma,
and proves that `CyclotomicEightPlace5 ⊗[F] CyclotomicEightDivAlg ≃ₐ[ℚ₅(√2)] M₃(ℚ₅(√2))` under
standard Lean axioms.

## Main declarations

* `UnitaryPELShimura.exists_sqrtNegOne_padicInt5`,
  `UnitaryPELShimura.exists_cubicRoot_padicInt5`,
  `UnitaryPELShimura.irreducible_X_sq_sub_two_padic5`.
* `UnitaryPELShimura.CyclotomicEightPlace5`, `UnitaryPELShimura.place5ValEquiv`,
  `UnitaryPELShimura.place5Sqrt2`.
* `UnitaryPELShimura.cyclotomicEightToPlace5`,
  `UnitaryPELShimura.cyclotomicEightCubicExtToPlace5`,
  `UnitaryPELShimura.nonempty_algEquiv_matrix_cyclotomicEightPlace5`.
-/

public section

open Polynomial
open scoped Matrix TensorProduct

namespace UnitaryPELShimura

/-! ### 1. Local Hensel Roots and Place `v₅ = ℚ₅(√2)` -/

section PlaceFiveSetup

local instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Existence of `i₅ ∈ ℤ_[5]` satisfying `i₅^2 + 1 = 0`. -/
theorem exists_sqrtNegOne_padicInt5 : ∃ i5 : ℤ_[5], i5 ^ 2 + 1 = 0 := by
  let P : ℤ[X] := X ^ 2 + 1
  have hnorm : ‖P.aeval (2 : ℤ_[5])‖ < ‖P.derivative.aeval (2 : ℤ_[5])‖ ^ 2 := by
    have hP : P.aeval (2 : ℤ_[5]) = ((5 : ℕ) : ℤ_[5]) := by simp [P]; norm_num
    have hd : P.derivative = 2 * X := by simp [P]
    have hdP : P.derivative.aeval (2 : ℤ_[5]) = ((4 : ℤ) : ℤ_[5]) := by
      rw [hd, aeval_mul, aeval_X, map_ofNat]; norm_num
    have h4 : ‖((4 : ℤ) : ℤ_[5])‖ = 1 := PadicInt.norm_intCast_eq_one_iff.mpr (by decide)
    rw [hP, hdP, PadicInt.norm_p, h4]; norm_num
  obtain ⟨z, hz, _⟩ := hensels_lemma hnorm
  exact ⟨z, by simpa [P] using hz⟩

/-- Existence of `η₅ ∈ ℤ_[5]` satisfying `η₅^3 + η₅^2 - 4 η₅ + 1 = 0`. -/
theorem exists_cubicRoot_padicInt5 : ∃ η5 : ℤ_[5], η5 ^ 3 + η5 ^ 2 - 4 * η5 + 1 = 0 := by
  let P : ℤ[X] := X ^ 3 + X ^ 2 - 4 * X + 1
  have hnorm : ‖P.aeval (2 : ℤ_[5])‖ < ‖P.derivative.aeval (2 : ℤ_[5])‖ ^ 2 := by
    have hP : P.aeval (2 : ℤ_[5]) = ((5 : ℕ) : ℤ_[5]) := by
      simp only [P, map_add, map_sub, map_mul, map_pow, aeval_X, map_one, map_ofNat]; norm_num
    have hdP : P.derivative.aeval (2 : ℤ_[5]) = ((12 : ℤ) : ℤ_[5]) := by
      rw [show P.derivative = 3 * X ^ 2 + 2 * X - 4 by simp [P]]
      simp only [map_sub, map_add, map_mul, map_pow, aeval_X, map_ofNat]; norm_num
    have h12 : ‖((12 : ℤ) : ℤ_[5])‖ = 1 := PadicInt.norm_intCast_eq_one_iff.mpr (by decide)
    rw [hP, hdP, PadicInt.norm_p, h12]; norm_num
  obtain ⟨z, hz, _⟩ := hensels_lemma hnorm
  exact ⟨z, by
    simpa only [P, map_add, map_sub, map_mul, map_pow, aeval_X, map_one, map_ofNat] using hz⟩

/-- Irreducibility of `X^2 - 2` over `ℚ_[5]`. -/
theorem irreducible_X_sq_sub_two_padic5 : Irreducible (X ^ 2 - 2 : ℚ_[5][X]) := by
  have hmon : (X ^ 2 - 2 : ℚ_[5][X]).Monic := by monicity!
  have hdeg : (X ^ 2 - 2 : ℚ_[5][X]).natDegree = 2 := by compute_degree!
  rw [Polynomial.Monic.irreducible_iff_roots_eq_zero_of_degree_le_three hmon (by omega) (by omega),
    Multiset.eq_zero_iff_forall_notMem]
  intro r hr; rw [mem_roots hmon.ne_zero, IsRoot, eval_sub, eval_X_pow, eval_ofNat] at hr
  have hr2 : r ^ 2 = (2 : ℚ_[5]) := sub_eq_zero.mp hr
  have hnorm2 : ‖(2 : ℚ_[5])‖ = 1 := Padic.norm_natCast_eq_one_iff.mpr (by decide)
  have hnormr : ‖r‖ = 1 := by
    have hsq : ‖r‖ ^ 2 = 1 := by rw [← norm_pow, hr2, hnorm2]
    nlinarith [norm_nonneg r]
  let r₀ : ℤ_[5] := ⟨r, hnormr.le⟩
  have hzmod := congrArg PadicInt.toZMod (Subtype.ext (by
    change (r₀ : ℚ_[5]) ^ 2 = (2 : ℚ_[5]); simpa [r₀] using hr2) : r₀ ^ 2 = (2 : ℤ_[5]))
  rw [map_pow, map_ofNat] at hzmod
  exact (by decide : ∀ x : ZMod 5, x ^ 2 ≠ 2) (PadicInt.toZMod r₀) hzmod

local instance instFactIrreducibleXSqSubTwo5 :
    Fact (Irreducible (X ^ 2 - 2 : ℚ_[5][X])) := ⟨irreducible_X_sq_sub_two_padic5⟩

/-- The unramified quadratic extension `ℚ₅(√2)` over `ℚ₅`. -/
@[ext]
structure CyclotomicEightPlace5 where
  /-- Underlying element of `AdjoinRoot (X^2 - 2 : ℚ_[5][X])`. -/
  val : AdjoinRoot (X ^ 2 - 2 : ℚ_[5][X])

/-- Underlying equivalence between `CyclotomicEightPlace5` and `AdjoinRoot (X^2 - 2 : ℚ_[5][X])`. -/
@[expose]
noncomputable def place5ValEquiv :
    CyclotomicEightPlace5 ≃ AdjoinRoot (X ^ 2 - 2 : ℚ_[5][X]) where
  toFun := CyclotomicEightPlace5.val
  invFun := CyclotomicEightPlace5.mk
  left_inv _ := rfl; right_inv _ := rfl

/-- Forward evaluation of `place5ValEquiv`. -/
@[simp] theorem place5ValEquiv_apply (x : CyclotomicEightPlace5) :
    place5ValEquiv x = x.val := rfl

/-- Inverse evaluation of `place5ValEquiv`. -/
@[simp] theorem place5ValEquiv_symm_apply (y : AdjoinRoot (X ^ 2 - 2 : ℚ_[5][X])) :
    place5ValEquiv.symm y = ⟨y⟩ := rfl

/-- Field instance on `CyclotomicEightPlace5`. -/
noncomputable instance instFieldCyclotomicEightPlace5 : Field CyclotomicEightPlace5 :=
  Equiv.field place5ValEquiv

/-- `ℚ_[5]`-algebra instance on `CyclotomicEightPlace5`. -/
noncomputable instance instAlgebraPadic5CyclotomicEightPlace5 :
    Algebra ℚ_[5] CyclotomicEightPlace5 := Equiv.algebra ℚ_[5] place5ValEquiv

/-- Rational algebra instance on `CyclotomicEightPlace5`. -/
noncomputable instance instAlgebraRatCyclotomicEightPlace5 :
    Algebra ℚ CyclotomicEightPlace5 := Algebra.compHom CyclotomicEightPlace5 (algebraMap ℚ ℚ_[5])

/-- Scalar tower `ℚ → ℚ_[5] → CyclotomicEightPlace5`. -/
instance instIsScalarTowerRatPadic5Place5 :
    IsScalarTower ℚ ℚ_[5] CyclotomicEightPlace5 := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl

/-- Characteristic zero instance on `CyclotomicEightPlace5`. -/
instance instCharZeroCyclotomicEightPlace5 : CharZero CyclotomicEightPlace5 :=
  ⟨fun _ _ h ↦ Nat.cast_injective <| (algebraMap ℚ_[5] CyclotomicEightPlace5).injective <| by
    simpa only [map_natCast] using h⟩

/-- Canonical generator `√2 ∈ CyclotomicEightPlace5`. -/
noncomputable def place5Sqrt2 : CyclotomicEightPlace5 :=
  ⟨AdjoinRoot.root (X ^ 2 - 2 : ℚ_[5][X])⟩

/-- Defining square identity `place5Sqrt2 ^ 2 = 2`. -/
@[simp] theorem place5Sqrt2_sq : place5Sqrt2 ^ 2 = 2 := by
  have h := AdjoinRoot.eval₂_root (X ^ 2 - 2 : ℚ_[5][X])
  change eval₂ (AdjoinRoot.of _) (AdjoinRoot.root _) (X ^ 2 - 2) = 0 at h
  simp only [eval₂_sub, eval₂_X_pow, eval₂_ofNat] at h
  exact CyclotomicEightPlace5.ext (sub_eq_zero.mp h)

private theorem place5Sqrt2_ne_zero : place5Sqrt2 ≠ 0 := fun h ↦ by
  have h2 := congrArg (· ^ 2) h; rw [place5Sqrt2_sq, zero_pow (by norm_num)] at h2
  exact (two_ne_zero : (2 : CyclotomicEightPlace5) ≠ 0) h2

private theorem isCyc8 :
    IsCyclotomicExtension ({8} : Set ℕ) ℚ (CyclotomicField 8 ℚ) := by
  convert CyclotomicField.isCyclotomicExtension 8 ℚ
  exact Algebra.algebra_ext _ _ fun q ↦ RingHom.congr_fun (Subsingleton.elim _ _) q

private noncomputable def cyc8PB : PowerBasis ℚ (CyclotomicField 8 ℚ) :=
  have := isCyc8
  (IsCyclotomicExtension.zeta_spec 8 ℚ (CyclotomicField 8 ℚ)).powerBasis ℚ

private theorem cyc8PB_gen : cyc8PB.gen = cyclotomicEightZeta := by
  have := isCyc8
  rw [cyclotomicEightZeta_def]
  exact (IsCyclotomicExtension.zeta_spec 8 ℚ (CyclotomicField 8 ℚ)).powerBasis_gen ℚ

private theorem cyc8_minpoly : minpoly ℚ cyclotomicEightZeta = 1 + X ^ 4 := by
  have := isCyc8
  have hζ := IsCyclotomicExtension.zeta_spec 8 ℚ (CyclotomicField 8 ℚ)
  have h8 := cyclotomic_prime_pow_eq_geom_sum (R := ℚ) (n := 2) Nat.prime_two
  norm_num at h8
  rw [cyclotomicEightZeta_def, ← hζ.minpoly_eq_cyclotomic_of_irreducible
    (cyclotomic.irreducible_rat (by norm_num)), h8]; ring

private noncomputable def place5I : CyclotomicEightPlace5 :=
  algebraMap ℚ_[5] CyclotomicEightPlace5 (exists_sqrtNegOne_padicInt5.choose : ℚ_[5])

private theorem place5I_sq : place5I ^ 2 = -1 := by
  have h5 : (exists_sqrtNegOne_padicInt5.choose : ℚ_[5]) ^ 2 + 1 = 0 := by
    simpa only [PadicInt.coe_add, PadicInt.coe_pow, PadicInt.coe_one, PadicInt.coe_zero] using
      congrArg ((↑) : ℤ_[5] → ℚ_[5]) exists_sqrtNegOne_padicInt5.choose_spec
  exact eq_neg_of_add_eq_zero_left <| by
    simpa only [place5I, map_add, map_pow, map_one, map_zero] using
      congrArg (algebraMap ℚ_[5] CyclotomicEightPlace5) h5

/-- Canonical `5`-adic embedding `CyclotomicField 8 ℚ →+* CyclotomicEightPlace5`. -/
noncomputable def cyclotomicEightToPlace5 : CyclotomicField 8 ℚ →+* CyclotomicEightPlace5 := by
  let ζ5 : CyclotomicEightPlace5 := (1 + place5I) / place5Sqrt2
  have hζ5_sq : ζ5 ^ 2 = place5I := by
    dsimp [ζ5]; rw [div_pow, place5Sqrt2_sq,
      show (1 + place5I) ^ 2 = 1 + 2 * place5I + place5I ^ 2 by ring, place5I_sq]
    field_simp; ring
  have haev : aeval ζ5 (minpoly ℚ cyclotomicEightZeta) = 0 := by
    rw [cyc8_minpoly, map_add, map_one, map_pow, aeval_X,
      show ζ5 ^ 4 = (ζ5 ^ 2) ^ 2 by ring, hζ5_sq, place5I_sq]; ring
  exact (cyc8PB.lift ζ5 (by rw [cyc8PB_gen]; exact haev)).toRingHom

/-- Image of `cyclotomicEightZeta` in `CyclotomicEightPlace5`. -/
theorem cyclotomicEightToPlace5_zeta :
    cyclotomicEightToPlace5 cyclotomicEightZeta =
      (1 + cyclotomicEightToPlace5 cyclotomicEightI) / place5Sqrt2 := by
  have hζ : cyclotomicEightToPlace5 cyclotomicEightZeta = (1 + place5I) / place5Sqrt2 := by
    dsimp [cyclotomicEightToPlace5]; conv_lhs => arg 2; rw [← cyc8PB_gen]
    exact cyc8PB.lift_gen _ _
  have hi : cyclotomicEightToPlace5 cyclotomicEightI = place5I := by
    rw [cyclotomicEightI_def, map_pow, hζ, div_pow, place5Sqrt2_sq,
      show (1 + place5I) ^ 2 = 1 + 2 * place5I + place5I ^ 2 by ring, place5I_sq]
    field_simp; ring
  rw [hζ, hi]

/-- Image of `cyclotomicEightI` squares to `-1` in `CyclotomicEightPlace5`. -/
theorem cyclotomicEightToPlace5_i_sq :
    (cyclotomicEightToPlace5 cyclotomicEightI) ^ 2 = -1 := by
  rw [← map_pow, cyclotomicEightI_sq, map_neg, map_one]

/-- Image of `cyclotomicEightSqrt2` in `CyclotomicEightPlace5` equals `place5Sqrt2`. -/
theorem cyclotomicEightToPlace5_sqrt2 :
    cyclotomicEightToPlace5 cyclotomicEightSqrt2 = place5Sqrt2 := by
  have hζ : cyclotomicEightToPlace5 cyclotomicEightZeta = (1 + place5I) / place5Sqrt2 := by
    dsimp [cyclotomicEightToPlace5]; conv_lhs => arg 2; rw [← cyc8PB_gen]
    exact cyc8PB.lift_gen _ _
  rw [cyclotomicEightSqrt2_def, map_sub, map_pow, hζ]
  have h3 : ((1 + place5I) / place5Sqrt2) ^ 3 =
      ((1 + place5I) * ((1 + place5I) ^ 2)) / (place5Sqrt2 ^ 2 * place5Sqrt2) := by ring
  rw [h3, place5Sqrt2_sq, show (1 + place5I) ^ 2 = 2 * place5I by
    linear_combination place5I_sq]
  have hne : place5Sqrt2 ≠ 0 := place5Sqrt2_ne_zero
  field_simp [hne]
  calc (1 + place5I) * (1 - place5I) = 1 - place5I ^ 2 := by ring
    _ = 2 := by rw [place5I_sq]; norm_num
    _ = place5Sqrt2 ^ 2 := place5Sqrt2_sq.symm

private noncomputable def place5Eta : CyclotomicEightPlace5 :=
  algebraMap ℚ_[5] CyclotomicEightPlace5 (exists_cubicRoot_padicInt5.choose : ℚ_[5])

private theorem place5Eta_eval₂ :
    eval₂ cyclotomicEightToPlace5 place5Eta cubicPolyF8 = 0 := by
  have h4 : ((4 : ℤ_[5]) : ℚ_[5]) = 4 := PadicInt.coe_natCast 4
  have h5 : (exists_cubicRoot_padicInt5.choose : ℚ_[5]) ^ 3 +
      (exists_cubicRoot_padicInt5.choose : ℚ_[5]) ^ 2 -
      4 * (exists_cubicRoot_padicInt5.choose : ℚ_[5]) + 1 = 0 := by
    simpa only [PadicInt.coe_add, PadicInt.coe_sub, PadicInt.coe_mul, PadicInt.coe_pow,
      PadicInt.coe_one, PadicInt.coe_zero, h4] using
      congrArg ((↑) : ℤ_[5] → ℚ_[5]) exists_cubicRoot_padicInt5.choose_spec
  have hη : place5Eta ^ 3 + place5Eta ^ 2 - 4 * place5Eta + 1 = 0 := by
    simpa only [place5Eta, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, map_zero] using
      congrArg (algebraMap ℚ_[5] CyclotomicEightPlace5) h5
  change eval₂ cyclotomicEightToPlace5 place5Eta
    ((X ^ 3 + X ^ 2 - 4 * X + 1 : ℚ[X]).map (algebraMap ℚ (CyclotomicField 8 ℚ))) = 0
  rw [eval₂_map, show cyclotomicEightToPlace5.comp (algebraMap ℚ (CyclotomicField 8 ℚ)) =
    algebraMap ℚ CyclotomicEightPlace5 by ext q; simp [eq_ratCast]]
  simpa only [eval₂_add, eval₂_sub, eval₂_mul, eval₂_pow, eval₂_X, eval₂_one, eval₂_ofNat] using hη

/-- Canonical `5`-adic embedding `CyclotomicEightCubicExt →+* CyclotomicEightPlace5`. -/
noncomputable def cyclotomicEightCubicExtToPlace5 :
    CyclotomicEightCubicExt →+* CyclotomicEightPlace5 :=
  (AdjoinRoot.lift cyclotomicEightToPlace5 place5Eta place5Eta_eval₂).comp
    cubicExtValAlgEquiv.toRingHom

/-- Image of `cubicExtGen` satisfies `X^3 + X^2 - 4X + 1 = 0` in `CyclotomicEightPlace5`. -/
theorem cyclotomicEightCubicExtToPlace5_gen :
    cyclotomicEightCubicExtToPlace5 cubicExtGen ^ 3 +
      cyclotomicEightCubicExtToPlace5 cubicExtGen ^ 2 -
      4 * cyclotomicEightCubicExtToPlace5 cubicExtGen + 1 = 0 := by
  simpa only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, map_zero] using
    congrArg cyclotomicEightCubicExtToPlace5 cubicExtGen_poly

/-- Restriction of `cyclotomicEightCubicExtToPlace5` to `CyclotomicField 8 ℚ` equals
`cyclotomicEightToPlace5`. -/
theorem cyclotomicEightCubicExtToPlace5_algebraMap (a : CyclotomicField 8 ℚ) :
    cyclotomicEightCubicExtToPlace5
        (algebraMap (CyclotomicField 8 ℚ) CyclotomicEightCubicExt a) =
      cyclotomicEightToPlace5 a := by
  change AdjoinRoot.lift cyclotomicEightToPlace5 place5Eta place5Eta_eval₂
    (cubicExtValAlgEquiv (algebraMap _ _ a)) = cyclotomicEightToPlace5 a
  rw [cubicExtValAlgEquiv.commutes a, AdjoinRoot.algebraMap_eq, AdjoinRoot.lift_of]

end PlaceFiveSetup

/-! ### 2. Splitting of `CyclotomicEightDivAlg` at the `5`-adic Place `v₅ = ℚ₅(√2)` -/

section PlaceFiveSplitting

private noncomputable def place5CubicEmb (k : Fin 3) :
    CyclotomicEightCubicExt →+* CyclotomicEightPlace5 :=
  if k = 0 then cyclotomicEightCubicExtToPlace5
  else if k = 1 then cyclotomicEightCubicExtToPlace5.comp cubicSigma.toRingHom
  else cyclotomicEightCubicExtToPlace5.comp (cubicSigma.toRingHom.comp cubicSigma.toRingHom)

private theorem place5CubicEmb_algebraMap (k : Fin 3) (a : CyclotomicField 8 ℚ) :
    place5CubicEmb k (algebraMap (CyclotomicField 8 ℚ) CyclotomicEightCubicExt a) =
      cyclotomicEightToPlace5 a := by
  fin_cases k <;> simp [place5CubicEmb, AlgEquiv.commutes,
    cyclotomicEightCubicExtToPlace5_algebraMap]

private theorem place5CubicEmb_sigma (k : Fin 3) (x : CyclotomicEightCubicExt) :
    place5CubicEmb k (cubicSigma x) = place5CubicEmb (k + 1) x := by
  fin_cases k <;> simp [place5CubicEmb, cubicSigma_cubed]

private noncomputable def place5MatRepHom :
    CyclotomicEightDivAlg →+* Matrix (Fin 3) (Fin 3) CyclotomicEightPlace5 where
  toFun x :=
    !![place5CubicEmb 0 x.c0, place5CubicEmb 0 x.c1, place5CubicEmb 0 x.c2;
      cyclotomicEightToPlace5 cyclotomicEightCyclicUnit * place5CubicEmb 1 x.c2,
        place5CubicEmb 1 x.c0, place5CubicEmb 1 x.c1;
      cyclotomicEightToPlace5 cyclotomicEightCyclicUnit * place5CubicEmb 2 x.c1,
        cyclotomicEightToPlace5 cyclotomicEightCyclicUnit * place5CubicEmb 2 x.c2,
        place5CubicEmb 2 x.c0]
  map_one' := by refine Matrix.ext fun i j ↦ ?_; fin_cases i <;> fin_cases j <;> simp
  map_mul' x y := by
    refine Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;> simp [place5CubicEmb_algebraMap, Matrix.mul_apply,
      Fin.sum_univ_three, place5CubicEmb_sigma] <;> ring
  map_zero' := by refine Matrix.ext fun i j ↦ ?_; fin_cases i <;> fin_cases j <;> simp
  map_add' x y := by
    refine Matrix.ext fun i j ↦ ?_; fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Over the unramified `5`-adic quadratic extension `CyclotomicEightPlace5 = ℚ₅(√2)`,
`CyclotomicEightDivAlg` splits as `M₃(ℚ₅(√2))`. -/
theorem nonempty_algEquiv_matrix_cyclotomicEightPlace5 :
    let : Algebra (CyclotomicField 8 ℚ) CyclotomicEightPlace5 := cyclotomicEightToPlace5.toAlgebra
    Nonempty ((CyclotomicEightPlace5 ⊗[CyclotomicField 8 ℚ] CyclotomicEightDivAlg)
      ≃ₐ[CyclotomicEightPlace5] Matrix (Fin 3) (Fin 3) CyclotomicEightPlace5) := by
  let : Algebra (CyclotomicField 8 ℚ) CyclotomicEightPlace5 := cyclotomicEightToPlace5.toAlgebra
  let : Algebra (CyclotomicField 8 ℚ) (Matrix (Fin 3) (Fin 3) CyclotomicEightPlace5) :=
    Algebra.compHom _ cyclotomicEightToPlace5
  let : IsScalarTower (CyclotomicField 8 ℚ) CyclotomicEightPlace5
      (Matrix (Fin 3) (Fin 3) CyclotomicEightPlace5) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let fF : CyclotomicEightDivAlg →ₐ[CyclotomicField 8 ℚ]
      Matrix (Fin 3) (Fin 3) CyclotomicEightPlace5 :=
    { toRingHom := place5MatRepHom
      commutes' := fun a ↦ by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [place5MatRepHom, place5CubicEmb_algebraMap, Matrix.algebraMap_eq_diagonal,
            show ∀ x : CyclotomicField 8 ℚ, algebraMap (CyclotomicField 8 ℚ)
              CyclotomicEightPlace5 x = cyclotomicEightToPlace5 x from fun _ ↦ rfl] }
  let f5 := Algebra.TensorProduct.lift (Algebra.ofId CyclotomicEightPlace5 _) fF
    (fun c _ ↦ show Commute ((Algebra.ofId CyclotomicEightPlace5 _) c) _ by
      rw [Algebra.ofId_apply]; exact Algebra.commutes c _)
  have _ : IsSimpleRing (CyclotomicEightPlace5 ⊗[CyclotomicField 8 ℚ] CyclotomicEightDivAlg) :=
    (TauCeti.isSimpleRing_baseChange_iff (CyclotomicField 8 ℚ)
      CyclotomicEightPlace5 CyclotomicEightDivAlg).mpr inferInstance
  have hinj : Function.Injective f5 := RingHom.injective f5.toRingHom
  have _ : Module.Free (CyclotomicField 8 ℚ) CyclotomicEightDivAlg :=
    Module.Free.of_divisionRing _ _
  have hfin : Module.finrank CyclotomicEightPlace5
        (CyclotomicEightPlace5 ⊗[CyclotomicField 8 ℚ] CyclotomicEightDivAlg) =
      Module.finrank CyclotomicEightPlace5 (Matrix (Fin 3) (Fin 3) CyclotomicEightPlace5) := by
    rw [Module.finrank_baseChange, finrank_F_cyclotomicEightDivAlg, Module.finrank_matrix,
      Module.finrank_self]; norm_num
  exact ⟨AlgEquiv.ofBijective f5 ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    hfin (f := f5.toLinearMap)).mp hinj⟩⟩

end PlaceFiveSplitting

end UnitaryPELShimura
