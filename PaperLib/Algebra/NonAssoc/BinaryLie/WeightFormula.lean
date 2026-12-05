module

public import PaperLib.Algebra.NonAssoc.BinaryLie.BaseChange
public import PaperLib.Algebra.NonAssoc.BinaryLie.SuperalgebraB2
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Inverse

import Mathlib.Algebra.Polynomial.Derivation
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Weight Functionals and the Weight Formula for Binary Lie Superalgebras

Weight functionals, the weight formula over an arbitrary commutative ring, and the formal power
series deformation argument proving vanishing of the weight defect over fields of characteristic
zero:

1. **Odd multiplication and weight functionals (`oddMul`, `IsWeightFunctional`)**: the symmetric
   `R`-bilinear odd-odd product `oddMul : ↥(𝒮 1) →ₗ[R] ↥(𝒮 1) →ₗ[R] ↥(𝒮 0)`, the surjectivity
   criterion `exists_eq_one_of_surjective`, the weight functional predicate `IsWeightFunctional`,
   the weight defect `sigmaOf`, and the kernel-valued defect vector `hVec`.
2. **Weight identities and the weight formula over a commutative ring**: scalar identities
   `weight_phi_identity` and `weight_lam_half_identity`, kernel/symmetry identities
   (`weight_basic_ker`, `weight_basic_u`, `weight_lam_symm`, `weight_lam_hVec_ker`), and the
   weight formula `weight_formula`, `sigmaOf_mul_eq_zero`, and `sigmaOf_indep` whenever `2` is
   invertible.
3. **Formal power series deformation (`thetaOp`, `psiSeries`, `phiSeries`, `lamSeries`,
   `tauSeries`)**: over a field `K` of characteristic zero, the differential identities for the
   one-parameter deformation `(Λ, Φ)` of `(λ, φ)` and the truncation lemma `trunc_weight_formula`
   over `K⟦X⟧ ⧸ (X^k)` via `BaseChange` and `extendLinear`.
4. **Vanishing of the weight defect (`sigmaOf_eq_zero`, `lam_evenAct_oddMul_eq`)**: whenever
   `↥(𝒮 1)` is finite-dimensional over `K` (`[CharZero K]`), Cayley--Hamilton forces `Λ(a)` to be
   constant, yielding `σ = 0` and `λ((ax)y) = λ(a)λ(xy)`.
5. **Non-vacuity witnesses on `SuperalgebraB2`**: positive and negative weight functional witnesses
   exercising `weight_formula` and `lam_evenAct_oddMul_eq` on `SuperalgebraB2 ℚ`.

## Main declarations

- `BinaryLie.oddMul`, `BinaryLie.exists_eq_one_of_surjective`, `BinaryLie.IsWeightFunctional`,
  `BinaryLie.sigmaOf`, `BinaryLie.hVec`
- `BinaryLie.weight_phi_identity`, `BinaryLie.weight_lam_half_identity`,
  `BinaryLie.weight_scalar_identities`, `BinaryLie.weight_basic_ker`, `BinaryLie.weight_basic_u`,
  `BinaryLie.weight_lam_symm`, `BinaryLie.weight_lam_hVec_ker`
- `BinaryLie.weight_formula`, `BinaryLie.sigmaOf_mul_eq_zero`, `BinaryLie.sigmaOf_indep`
- `BinaryLie.thetaOp`, `BinaryLie.psiSeries`, `BinaryLie.phiSeries`, `BinaryLie.lamSeries`,
  `BinaryLie.tauSeries`, `BinaryLie.derivative_phiSeries`, `BinaryLie.derivative_lamSeries`,
  `BinaryLie.derivative_phiSeries_evenAct_sub`, `BinaryLie.trunc_weight_formula`
- `BinaryLie.phiSeries_evenAct`, `BinaryLie.lamSeries_mul_eq_zero`, `BinaryLie.lamSeries_eq_C`,
  `BinaryLie.sigmaOf_eq_zero`, `BinaryLie.lam_evenAct_oddMul_eq`
- `BinaryLie.b2Lam`, `BinaryLie.b2Phi`, `BinaryLie.isWeightFunctional_b2`,
  `BinaryLie.witness_weightFormula_b2_rat`
-/

@[expose] public section

namespace BinaryLie

open Superalgebra

/-! ### 1. Odd multiplication and weight functionals over a commutative ring -/

/-- An `R`-linear functional `g : N →ₗ[R] R` is surjective iff it takes the value `1`. -/
theorem exists_eq_one_of_surjective {R N : Type*} [Semiring R] [AddCommMonoid N] [Module R N]
    (g : N →ₗ[R] R) : Function.Surjective g ↔ ∃ v : N, g v = 1 :=
  ⟨fun hg ↦ hg 1, fun ⟨v, hv⟩ r ↦ ⟨r • v, by rw [map_smul, hv, smul_eq_mul, mul_one]⟩⟩

section WeightFunctionalRing
variable {R S : Type*} [CommRing R] [NonUnitalNonAssocRing S] [Module R S]
variable [IsScalarTower R S S] [SMulCommClass R S S]
variable (𝒮 : ZMod 2 → Submodule R S) [DirectSum.Decomposition 𝒮]
variable [IsBinaryLieSuperalgebra R 𝒮]

/-- The symmetric `R`-bilinear odd-odd multiplication `↥(𝒮 1) →ₗ[R] ↥(𝒮 1) →ₗ[R] ↥(𝒮 0)`. -/
def oddMul : ↥(𝒮 1) →ₗ[R] ↥(𝒮 1) →ₗ[R] ↥(𝒮 0) :=
  LinearMap.mk₂ R
    (fun x y ↦ ⟨(x : S) * (y : S), by
      have h := IsBinaryLieSuperalgebra.mul_mem_grading (R := R) (𝒮 := 𝒮) x.2 y.2
      rwa [show (1 : ZMod 2) + 1 = 0 by decide] at h⟩)
    (fun _ _ _ ↦ Subtype.ext (add_mul _ _ _)) (fun _ _ _ ↦ Subtype.ext (smul_mul_assoc _ _ _))
    (fun _ _ _ ↦ Subtype.ext (mul_add _ _ _)) (fun _ _ _ ↦ Subtype.ext (mul_smul_comm _ _ _))

@[simp, grind =] theorem coe_oddMul (x y : ↥(𝒮 1)) :
    ((oddMul 𝒮 x y : ↥(𝒮 0)) : S) = (x : S) * (y : S) := rfl

/-- Odd-odd multiplication in a binary Lie superalgebra is symmetric. -/
theorem oddMul_comm (x y : ↥(𝒮 1)) : oddMul 𝒮 x y = oddMul 𝒮 y x :=
  Subtype.ext (mul_odd_odd (𝒮 := 𝒮) x.2 y.2)

theorem oddMul_add_left (x₁ x₂ y : ↥(𝒮 1)) :
    oddMul 𝒮 (x₁ + x₂) y = oddMul 𝒮 x₁ y + oddMul 𝒮 x₂ y := by rw [map_add, LinearMap.add_apply]

theorem oddMul_add_right (x y₁ y₂ : ↥(𝒮 1)) :
    oddMul 𝒮 x (y₁ + y₂) = oddMul 𝒮 x y₁ + oddMul 𝒮 x y₂ := map_add (oddMul 𝒮 x) y₁ y₂

theorem oddMul_smul_left (r : R) (x y : ↥(𝒮 1)) :
    oddMul 𝒮 (r • x) y = r • oddMul 𝒮 x y := by rw [map_smul, LinearMap.smul_apply]

theorem oddMul_smul_right (r : R) (x y : ↥(𝒮 1)) :
    oddMul 𝒮 x (r • y) = r • oddMul 𝒮 x y := map_smul (oddMul 𝒮 x) r y

/-- A pair `(lam, phi)` of surjective `R`-linear functionals on `𝒮 0` and `𝒮 1` is a *weight
functional* of `(S, 𝒮)` if `phi (a * x) = lam a * phi x` and `lam (a * b) = 0` for all
`a, b ∈ 𝒮 0` and `x ∈ 𝒮 1`. -/
def IsWeightFunctional (lam : ↥(𝒮 0) →ₗ[R] R) (phi : ↥(𝒮 1) →ₗ[R] R) : Prop :=
  Function.Surjective lam ∧ Function.Surjective phi ∧
    (∀ (a : ↥(𝒮 0)) (x : ↥(𝒮 1)), phi (evenAct 𝒮 a x) = lam a * phi x) ∧
    (∀ (a b : ↥(𝒮 0)), lam (a * b) = 0)

theorem isWeightFunctional_def (lam : ↥(𝒮 0) →ₗ[R] R) (phi : ↥(𝒮 1) →ₗ[R] R) :
    IsWeightFunctional 𝒮 lam phi =
      (Function.Surjective lam ∧ Function.Surjective phi ∧
        (∀ (a : ↥(𝒮 0)) (x : ↥(𝒮 1)), phi (evenAct 𝒮 a x) = lam a * phi x) ∧
        (∀ (a b : ↥(𝒮 0)), lam (a * b) = 0)) := rfl

@[simp, grind =] theorem isWeightFunctional_iff {lam : ↥(𝒮 0) →ₗ[R] R} {phi : ↥(𝒮 1) →ₗ[R] R} :
    IsWeightFunctional 𝒮 lam phi ↔
      Function.Surjective lam ∧ Function.Surjective phi ∧
        (∀ (a : ↥(𝒮 0)) (x : ↥(𝒮 1)), phi (evenAct 𝒮 a x) = lam a * phi x) ∧
        (∀ (a b : ↥(𝒮 0)), lam (a * b) = 0) := Iff.rfl

/-- The weight defect functional `σ(a) = lam ((a * u) * u) - lam a * lam (u * u)` associated to
`lam : ↥(𝒮 0) →ₗ[R] R` and `u : ↥(𝒮 1)`. -/
def sigmaOf (lam : ↥(𝒮 0) →ₗ[R] R) (u : ↥(𝒮 1)) : ↥(𝒮 0) →ₗ[R] R where
  toFun a := lam (oddMul 𝒮 (evenAct 𝒮 a u) u) - lam a * lam (oddMul 𝒮 u u)
  map_add' _ _ := by simp only [map_add, LinearMap.add_apply]; ring
  map_smul' _ _ := by
    simp only [map_smul, LinearMap.smul_apply, RingHom.id_apply, smul_eq_mul]; ring

@[simp, grind =] theorem sigmaOf_apply (lam : ↥(𝒮 0) →ₗ[R] R) (u : ↥(𝒮 1)) (a : ↥(𝒮 0)) :
    sigmaOf 𝒮 lam u a = lam (oddMul 𝒮 (evenAct 𝒮 a u) u) - lam a * lam (oddMul 𝒮 u u) := rfl

/-- The defect vector `h_a = a * u - lam a • u` in `↥(𝒮 1)`. -/
def hVec (lam : ↥(𝒮 0) →ₗ[R] R) (u : ↥(𝒮 1)) (a : ↥(𝒮 0)) : ↥(𝒮 1) :=
  evenAct 𝒮 a u - lam a • u

theorem hVec_def (lam : ↥(𝒮 0) →ₗ[R] R) (u : ↥(𝒮 1)) (a : ↥(𝒮 0)) :
    hVec 𝒮 lam u a = evenAct 𝒮 a u - lam a • u := rfl

/-- The defect vector `hVec 𝒮 lam u a` lies in `ker phi` whenever `phi u = 1`. -/
theorem hVec_mem_ker {lam : ↥(𝒮 0) →ₗ[R] R} {phi : ↥(𝒮 1) →ₗ[R] R}
    (hw : IsWeightFunctional 𝒮 lam phi) {u : ↥(𝒮 1)} (hu : phi u = 1) (a : ↥(𝒮 0)) :
    hVec 𝒮 lam u a ∈ LinearMap.ker phi := by
  rw [LinearMap.mem_ker, hVec_def, map_sub, map_smul, hw.2.2.1, hu, smul_eq_mul, mul_one, sub_self]

/-- Expresses `sigmaOf 𝒮 lam u a` as `lam (h_a * u)`. -/
theorem sigmaOf_eq_lam_hVec_u (lam : ↥(𝒮 0) →ₗ[R] R) (u : ↥(𝒮 1)) (a : ↥(𝒮 0)) :
    sigmaOf 𝒮 lam u a = lam (oddMul 𝒮 (hVec 𝒮 lam u a) u) := by
  rw [hVec_def, map_sub, LinearMap.sub_apply, oddMul_smul_left, map_sub, map_smul, smul_eq_mul,
    sigmaOf_apply]

/-- The kernel `ker phi` is invariant under the even action `evenAct 𝒮`. -/
theorem evenAct_mem_ker {lam : ↥(𝒮 0) →ₗ[R] R} {phi : ↥(𝒮 1) →ₗ[R] R}
    (hw : IsWeightFunctional 𝒮 lam phi) (a : ↥(𝒮 0)) {p : ↥(𝒮 1)} (hp : p ∈ LinearMap.ker phi) :
    evenAct 𝒮 a p ∈ LinearMap.ker phi := by
  rw [LinearMap.mem_ker] at hp ⊢; rw [hw.2.2.1, hp, mul_zero]

/-! ### 2. Scalar identities and the weight formula over a commutative ring -/

/-- First scalar identity obtained by applying `phi` to `sbl_even_odd_odd_odd`. -/
theorem weight_phi_identity {lam : ↥(𝒮 0) →ₗ[R] R} {phi : ↥(𝒮 1) →ₗ[R] R}
    (hw : IsWeightFunctional 𝒮 lam phi) (a : ↥(𝒮 0)) (y z t : ↥(𝒮 1)) :
    (lam (oddMul 𝒮 (evenAct 𝒮 a y) z) - lam (oddMul 𝒮 (evenAct 𝒮 a z) y)) * phi t +
      lam (oddMul 𝒮 (evenAct 𝒮 a y) t) * phi z - lam (oddMul 𝒮 (evenAct 𝒮 a z) t) * phi y +
      lam a * (lam (oddMul 𝒮 z t) * phi y - lam (oddMul 𝒮 y t) * phi z) = 0 := by
  have hsbl :
      evenAct 𝒮 (oddMul 𝒮 (evenAct 𝒮 a y) z) t + evenAct 𝒮 a (evenAct 𝒮 (oddMul 𝒮 z t) y) -
        evenAct 𝒮 (oddMul 𝒮 (evenAct 𝒮 a z) t) y - evenAct 𝒮 (a * oddMul 𝒮 z t) y -
        evenAct 𝒮 (oddMul 𝒮 (evenAct 𝒮 a z) y) t - evenAct 𝒮 a (evenAct 𝒮 (oddMul 𝒮 y t) z) +
        evenAct 𝒮 (oddMul 𝒮 (evenAct 𝒮 a y) t) z + evenAct 𝒮 (a * oddMul 𝒮 y t) z = 0 :=
    Subtype.ext (by
      simpa only [Submodule.coe_add, Submodule.coe_sub, Submodule.coe_zero, coe_evenAct,
        coe_oddMul, coe_mul_evenPart] using sbl_even_odd_odd_odd (𝒮 := 𝒮) a.2 y.2 z.2 t.2)
  have hphi := congrArg phi hsbl
  simp only [map_add, map_sub, map_zero, hw.2.2.1, hw.2.2.2, zero_mul] at hphi
  linear_combination hphi

/-- Second scalar identity obtained by applying `lam` to `sbl_even_even_odd_odd`. -/
theorem weight_lam_half_identity {lam : ↥(𝒮 0) →ₗ[R] R} {phi : ↥(𝒮 1) →ₗ[R] R}
    (hw : IsWeightFunctional 𝒮 lam phi) (a b : ↥(𝒮 0)) (z t : ↥(𝒮 1)) :
    lam (oddMul 𝒮 (evenAct 𝒮 (a * b) z) t) - lam (oddMul 𝒮 (evenAct 𝒮 b (evenAct 𝒮 a z)) t) +
      lam (oddMul 𝒮 (evenAct 𝒮 (a * b) t) z) + lam (oddMul 𝒮 (evenAct 𝒮 a (evenAct 𝒮 b t)) z) =
      0 := by
  have hsbl :
      oddMul 𝒮 (evenAct 𝒮 (a * b) z) t - a * (b * oddMul 𝒮 z t) +
        b * oddMul 𝒮 (evenAct 𝒮 a z) t + b * (a * oddMul 𝒮 z t) -
        oddMul 𝒮 (evenAct 𝒮 b (evenAct 𝒮 a z)) t - a * oddMul 𝒮 (evenAct 𝒮 b t) z +
        oddMul 𝒮 (evenAct 𝒮 (a * b) t) z + oddMul 𝒮 (evenAct 𝒮 a (evenAct 𝒮 b t)) z = 0 :=
    Subtype.ext (by
      simpa only [Submodule.coe_add, Submodule.coe_sub, Submodule.coe_zero, coe_evenAct,
        coe_oddMul, coe_mul_evenPart] using sbl_even_even_odd_odd (𝒮 := 𝒮) a.2 b.2 z.2 t.2)
  have hlam := congrArg lam hsbl
  simp only [map_add, map_sub, map_zero, hw.2.2.2] at hlam
  linear_combination hlam

/-- Combined scalar identities for a weight functional `(lam, phi)` on `(S, 𝒮)`. -/
theorem weight_scalar_identities {lam : ↥(𝒮 0) →ₗ[R] R} {phi : ↥(𝒮 1) →ₗ[R] R}
    (hw : IsWeightFunctional 𝒮 lam phi) (a b : ↥(𝒮 0)) (y z t : ↥(𝒮 1)) :
    ((lam (oddMul 𝒮 (evenAct 𝒮 a y) z) - lam (oddMul 𝒮 (evenAct 𝒮 a z) y)) * phi t +
      lam (oddMul 𝒮 (evenAct 𝒮 a y) t) * phi z - lam (oddMul 𝒮 (evenAct 𝒮 a z) t) * phi y +
      lam a * (lam (oddMul 𝒮 z t) * phi y - lam (oddMul 𝒮 y t) * phi z) = 0) ∧
    (lam (oddMul 𝒮 (evenAct 𝒮 (a * b) z) t) - lam (oddMul 𝒮 (evenAct 𝒮 b (evenAct 𝒮 a z)) t) +
      lam (oddMul 𝒮 (evenAct 𝒮 (a * b) t) z) + lam (oddMul 𝒮 (evenAct 𝒮 a (evenAct 𝒮 b t)) z) =
      0) :=
  ⟨weight_phi_identity 𝒮 hw a y z t, weight_lam_half_identity 𝒮 hw a b z t⟩

/-- On pairs `p, q ∈ ker phi`, the weight formula holds with no defect term. -/
theorem weight_basic_ker {lam : ↥(𝒮 0) →ₗ[R] R} {phi : ↥(𝒮 1) →ₗ[R] R}
    (hw : IsWeightFunctional 𝒮 lam phi) (a : ↥(𝒮 0)) {p q : ↥(𝒮 1)}
    (hp : p ∈ LinearMap.ker phi) (hq : q ∈ LinearMap.ker phi) :
    lam (oddMul 𝒮 (evenAct 𝒮 a p) q) = lam a * lam (oddMul 𝒮 p q) := by
  obtain ⟨u, hu⟩ := (exists_eq_one_of_surjective phi).mp hw.2.1
  have h := weight_phi_identity 𝒮 hw a u p q
  rw [LinearMap.mem_ker] at hp hq; rw [hu, hp, hq] at h; linear_combination -h

/-- Mixed `(p, u)` identity for `p ∈ ker phi` and `phi u = 1`. -/
theorem weight_basic_u {lam : ↥(𝒮 0) →ₗ[R] R} {phi : ↥(𝒮 1) →ₗ[R] R}
    (hw : IsWeightFunctional 𝒮 lam phi) {u : ↥(𝒮 1)} (hu : phi u = 1) (a : ↥(𝒮 0))
    {p : ↥(𝒮 1)} (hp : p ∈ LinearMap.ker phi) :
    2 * lam (oddMul 𝒮 (evenAct 𝒮 a p) u) =
      lam (oddMul 𝒮 (evenAct 𝒮 a u) p) + lam a * lam (oddMul 𝒮 p u) := by
  have h := weight_phi_identity 𝒮 hw a u p u
  rw [LinearMap.mem_ker] at hp; rw [hu, hp] at h; linear_combination -h

/-- Symmetrized double-action identity for `lam` on odd elements `z, t`. -/
theorem weight_lam_symm {lam : ↥(𝒮 0) →ₗ[R] R} {phi : ↥(𝒮 1) →ₗ[R] R}
    (hw : IsWeightFunctional 𝒮 lam phi) (a b : ↥(𝒮 0)) (z t : ↥(𝒮 1)) :
    lam (oddMul 𝒮 (evenAct 𝒮 a (evenAct 𝒮 b z) + evenAct 𝒮 b (evenAct 𝒮 a z)) t) =
      lam (oddMul 𝒮 z (evenAct 𝒮 a (evenAct 𝒮 b t) + evenAct 𝒮 b (evenAct 𝒮 a t))) := by
  have h1 := weight_lam_half_identity 𝒮 hw a b z t
  have h2 := weight_lam_half_identity 𝒮 hw b a z t
  have hba : b * a = -(a * b) := IsBinaryLieAlgebra.mul_skew b a
  simp only [hba, map_neg, LinearMap.neg_apply] at h2
  rw [oddMul_add_left, oddMul_add_right, map_add, map_add,
    oddMul_comm 𝒮 z (evenAct 𝒮 a (evenAct 𝒮 b t)),
    oddMul_comm 𝒮 z (evenAct 𝒮 b (evenAct 𝒮 a t))]
  linear_combination -(h1 + h2)

private lemma eq_zero_of_two_mul_eq_zero [Invertible (2 : R)] {r : R} (hr : 2 * r = 0) : r = 0 := by
  rw [← one_mul r, ← invOf_mul_self (2 : R), mul_assoc, hr, mul_zero]

/-- When `2` is invertible in `R`, the defect vector `hVec 𝒮 lam u a` is orthogonal to `ker phi`
under `(x, y) ↦ lam (x * y)`. -/
theorem weight_lam_hVec_ker [Invertible (2 : R)] {lam : ↥(𝒮 0) →ₗ[R] R} {phi : ↥(𝒮 1) →ₗ[R] R}
    (hw : IsWeightFunctional 𝒮 lam phi) {u : ↥(𝒮 1)} (hu : phi u = 1) (a : ↥(𝒮 0))
    {p : ↥(𝒮 1)} (hp : p ∈ LinearMap.ker phi) :
    lam (oddMul 𝒮 (hVec 𝒮 lam u a) p) = 0 := by
  set ell : R := lam (oddMul 𝒮 p u)
  let eps : ↥(𝒮 0) → R := fun c ↦ lam (oddMul 𝒮 (hVec 𝒮 lam u c) p)
  have hau : ∀ c : ↥(𝒮 0), evenAct 𝒮 c u = lam c • u + hVec 𝒮 lam u c := fun c ↦ by
    rw [hVec_def, add_sub_cancel]
  have hau_p : ∀ c : ↥(𝒮 0), lam (oddMul 𝒮 (evenAct 𝒮 c u) p) = lam c * ell + eps c := fun c ↦ by
    rw [hau c, oddMul_add_left, oddMul_smul_left, map_add, map_smul, smul_eq_mul,
      oddMul_comm 𝒮 u p]
  have h2bp : ∀ c : ↥(𝒮 0), 2 * lam (oddMul 𝒮 (evenAct 𝒮 c p) u) = 2 * lam c * ell + eps c :=
    fun c ↦ by rw [weight_basic_u 𝒮 hw hu c hp, hau_p c]; ring
  have h2abp : ∀ c d : ↥(𝒮 0),
      2 * lam (oddMul 𝒮 (evenAct 𝒮 c (evenAct 𝒮 d p)) u) =
        2 * lam c * lam d * ell + lam c * eps d + lam d * eps c := fun c d ↦ by
    have hdp := evenAct_mem_ker 𝒮 hw d hp
    have hhc := hVec_mem_ker 𝒮 hw hu c
    rw [weight_basic_u 𝒮 hw hu c hdp, hau c, oddMul_add_left, oddMul_smul_left, map_add, map_smul,
      smul_eq_mul, oddMul_comm 𝒮 u (evenAct 𝒮 d p), oddMul_comm 𝒮 (hVec 𝒮 lam u c) (evenAct 𝒮 d p),
      weight_basic_ker 𝒮 hw d hp hhc, oddMul_comm 𝒮 p (hVec 𝒮 lam u c)]
    linear_combination lam c * h2bp d
  have hp_abu : ∀ c d : ↥(𝒮 0),
      lam (oddMul 𝒮 p (evenAct 𝒮 c (evenAct 𝒮 d u))) =
        lam c * lam d * ell + lam d * eps c + lam c * eps d := fun c d ↦ by
    have hhd := hVec_mem_ker 𝒮 hw hu d
    rw [hau d, map_add, map_smul, oddMul_add_right, oddMul_smul_right, map_add, map_smul,
      smul_eq_mul, oddMul_comm 𝒮 p (evenAct 𝒮 c u), hau_p c,
      oddMul_comm 𝒮 p (evenAct 𝒮 c (hVec 𝒮 lam u d)), weight_basic_ker 𝒮 hw c hhd hp]
    change lam d * (lam c * ell + eps c) + lam c * eps d = _; ring
  have hsymm : ∀ c d : ↥(𝒮 0), lam c * eps d + lam d * eps c = 0 := fun c d ↦ by
    have hs := weight_lam_symm 𝒮 hw c d p u
    rw [oddMul_add_left, oddMul_add_right, map_add, map_add] at hs
    exact eq_zero_of_two_mul_eq_zero
      (by linear_combination -2 * hs + h2abp c d + h2abp d c - 2 * hp_abu c d - 2 * hp_abu d c)
  obtain ⟨h, hh⟩ := (exists_eq_one_of_surjective lam).mp hw.1
  have hepsh : eps h = 0 := by
    have h0 := hsymm h h; rw [hh, one_mul] at h0
    exact eq_zero_of_two_mul_eq_zero (by linear_combination h0)
  have ha0 := hsymm h a
  rw [hh, one_mul, hepsh, mul_zero, add_zero] at ha0; exact ha0

/-- **The Weight Formula**: over any commutative ring `R` with `2` invertible, a weight functional
`(lam, phi)` with `phi u = 1` satisfies
`lam ((a * x) * y) = lam a * lam (x * y) + sigmaOf 𝒮 lam u a * phi x * phi y`. -/
theorem weight_formula [Invertible (2 : R)] {lam : ↥(𝒮 0) →ₗ[R] R} {phi : ↥(𝒮 1) →ₗ[R] R}
    (hw : IsWeightFunctional 𝒮 lam phi) {u : ↥(𝒮 1)} (hu : phi u = 1)
    (a : ↥(𝒮 0)) (x y : ↥(𝒮 1)) :
    lam (oddMul 𝒮 (evenAct 𝒮 a x) y) =
      lam a * lam (oddMul 𝒮 x y) + sigmaOf 𝒮 lam u a * phi x * phi y := by
  have hker : ∀ w : ↥(𝒮 1), w - phi w • u ∈ LinearMap.ker phi := fun w ↦ by
    rw [LinearMap.mem_ker, map_sub, map_smul, hu, smul_eq_mul, mul_one, sub_self]
  set p : ↥(𝒮 1) := x - phi x • u
  set q : ↥(𝒮 1) := y - phi y • u
  have hp : p ∈ LinearMap.ker phi := hker x
  have hq : q ∈ LinearMap.ker phi := hker y
  have hx : x = phi x • u + p := by simp [p]
  have hy : y = phi y • u + q := by simp [q]
  have hpq := weight_basic_ker 𝒮 hw a hp hq
  have hau_ker : ∀ r ∈ LinearMap.ker phi,
      lam (oddMul 𝒮 (evenAct 𝒮 a u) r) = lam a * lam (oddMul 𝒮 u r) := fun r hr ↦ by
    have hau : evenAct 𝒮 a u = lam a • u + hVec 𝒮 lam u a := by rw [hVec_def, add_sub_cancel]
    rw [hau, oddMul_add_left, oddMul_smul_left, map_add, map_smul, smul_eq_mul,
      weight_lam_hVec_ker 𝒮 hw hu a hr, add_zero]
  have huq := hau_ker q hq
  have hpu : lam (oddMul 𝒮 (evenAct 𝒮 a p) u) = lam a * lam (oddMul 𝒮 p u) := by
    have h2 := weight_basic_u 𝒮 hw hu a hp; rw [hau_ker p hp, oddMul_comm 𝒮 u p] at h2
    exact sub_eq_zero.mp (eq_zero_of_two_mul_eq_zero (by linear_combination h2))
  have huu : lam (oddMul 𝒮 (evenAct 𝒮 a u) u) =
      lam a * lam (oddMul 𝒮 u u) + sigmaOf 𝒮 lam u a := by rw [sigmaOf_apply]; ring
  rw [LinearMap.mem_ker] at hp hq
  conv_lhs => rw [hx, hy]
  conv_rhs => rw [hx, hy]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    hpq, huq, hpu, huu, hu, hp, hq]
  ring

/-- The weight defect functional `sigmaOf` vanishes on products `a * b` in `𝒮 0`. -/
theorem sigmaOf_mul_eq_zero [Invertible (2 : R)] {lam : ↥(𝒮 0) →ₗ[R] R} {phi : ↥(𝒮 1) →ₗ[R] R}
    (hw : IsWeightFunctional 𝒮 lam phi) {u : ↥(𝒮 1)} (hu : phi u = 1) (a b : ↥(𝒮 0)) :
    sigmaOf 𝒮 lam u (a * b) = 0 := by
  have h := weight_lam_half_identity 𝒮 hw a b u u
  have hab : lam (oddMul 𝒮 (evenAct 𝒮 (a * b) u) u) = sigmaOf 𝒮 lam u (a * b) := by
    rw [weight_formula 𝒮 hw hu, hw.2.2.2 a b, hu]; ring
  have hba_u : ∀ c d : ↥(𝒮 0),
      lam (oddMul 𝒮 (evenAct 𝒮 d (evenAct 𝒮 c u)) u) =
        lam c * lam d * lam (oddMul 𝒮 u u) + lam d * sigmaOf 𝒮 lam u c +
          lam c * sigmaOf 𝒮 lam u d := fun c d ↦ by
    rw [weight_formula 𝒮 hw hu d (evenAct 𝒮 c u) u, weight_formula 𝒮 hw hu c u u,
      hw.2.2.1 c u, hu]; ring
  rw [hab, hba_u a b, hba_u b a] at h
  exact eq_zero_of_two_mul_eq_zero (by linear_combination h)

/-- The weight defect functional `sigmaOf 𝒮 lam u` is independent of the choice of `u` with
`phi u = 1`. -/
theorem sigmaOf_indep [Invertible (2 : R)] {lam : ↥(𝒮 0) →ₗ[R] R} {phi : ↥(𝒮 1) →ₗ[R] R}
    (hw : IsWeightFunctional 𝒮 lam phi) {u u' : ↥(𝒮 1)} (hu : phi u = 1) (hu' : phi u' = 1) :
    sigmaOf 𝒮 lam u' = sigmaOf 𝒮 lam u := by
  ext a; have h := weight_formula 𝒮 hw hu a u' u'
  rw [hu', mul_one, mul_one] at h; rw [sigmaOf_apply, h, add_sub_cancel_left]

end WeightFunctionalRing

/-! ### 3. Formal power series deformation over a field of characteristic zero -/

section DeformationDefs
variable {K S : Type*} [Field K] [NonUnitalNonAssocRing S] [Module K S]
variable [IsScalarTower K S S] [SMulCommClass K S S]
variable (𝒮 : ZMod 2 → Submodule K S) [DirectSum.Decomposition 𝒮]
variable [IsBinaryLieSuperalgebra K 𝒮]

/-- The odd-part linear operator `Θ(z) = (u * z) * u` associated to `u ∈ 𝒮 1`. -/
def thetaOp (u : ↥(𝒮 1)) : ↥(𝒮 1) →ₗ[K] ↥(𝒮 1) where
  toFun z := evenAct 𝒮 (oddMul 𝒮 u z) u
  map_add' _ _ := by simp only [map_add, LinearMap.add_apply]
  map_smul' _ _ := by simp only [map_smul, LinearMap.smul_apply, RingHom.id_apply]

@[simp, grind =] theorem thetaOp_apply (u z : ↥(𝒮 1)) :
    thetaOp 𝒮 u z = evenAct 𝒮 (oddMul 𝒮 u z) u := rfl

/-- The unnormalized formal power series functional `Ψ(z) = ∑_{n ≥ 0} phi(Θ^n z) X^n / n!`. -/
noncomputable def psiSeries (phi : ↥(𝒮 1) →ₗ[K] K) (u : ↥(𝒮 1)) :
    ↥(𝒮 1) →ₗ[K] PowerSeries K where
  toFun z := PowerSeries.mk fun n ↦
    phi (((thetaOp 𝒮 u : Module.End K ↥(𝒮 1)) ^ n) z) / (n.factorial : K)
  map_add' _ _ := by ext n; simp only [PowerSeries.coeff_mk, map_add, add_div]
  map_smul' _ _ := by
    ext n; simp only [PowerSeries.coeff_mk, RingHom.id_apply, map_smul, smul_eq_mul, mul_div_assoc]

@[simp, grind =] theorem coeff_psiSeries (phi : ↥(𝒮 1) →ₗ[K] K) (u z : ↥(𝒮 1)) (n : ℕ) :
    PowerSeries.coeff n (psiSeries 𝒮 phi u z) =
      phi (((thetaOp 𝒮 u : Module.End K ↥(𝒮 1)) ^ n) z) / (n.factorial : K) := by simp [psiSeries]

@[simp] theorem constantCoeff_psiSeries (phi : ↥(𝒮 1) →ₗ[K] K) (u z : ↥(𝒮 1)) :
    PowerSeries.constantCoeff (psiSeries 𝒮 phi u z) = phi z := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_psiSeries]; simp

/-- The normalized formal power series functional `Φ(z) = Ψ(u)⁻¹ · Ψ(z)`. -/
noncomputable def phiSeries (phi : ↥(𝒮 1) →ₗ[K] K) (u : ↥(𝒮 1)) :
    ↥(𝒮 1) →ₗ[K] PowerSeries K where
  toFun z := (psiSeries 𝒮 phi u u)⁻¹ * psiSeries 𝒮 phi u z
  map_add' _ _ := by rw [map_add, mul_add]
  map_smul' _ _ := by rw [map_smul, RingHom.id_apply, mul_smul_comm]

@[simp, grind =] theorem phiSeries_apply (phi : ↥(𝒮 1) →ₗ[K] K) (u z : ↥(𝒮 1)) :
    phiSeries 𝒮 phi u z = (psiSeries 𝒮 phi u u)⁻¹ * psiSeries 𝒮 phi u z := rfl

/-- Normalization of the deformed functional `phiSeries`: `Φ(u) = 1` whenever `phi u = 1`. -/
theorem phiSeries_u {phi : ↥(𝒮 1) →ₗ[K] K} {u : ↥(𝒮 1)} (hu : phi u = 1) :
    phiSeries 𝒮 phi u u = 1 := by
  rw [phiSeries_apply, PowerSeries.inv_mul_cancel]
  rw [constantCoeff_psiSeries, hu]; exact one_ne_zero

/-- Expresses `Ψ(z)` as `Ψ(u) * Φ(z)` whenever `phi u = 1`. -/
theorem psiSeries_eq_mul_phiSeries {phi : ↥(𝒮 1) →ₗ[K] K} {u : ↥(𝒮 1)} (hu : phi u = 1)
    (z : ↥(𝒮 1)) : psiSeries 𝒮 phi u z = psiSeries 𝒮 phi u u * phiSeries 𝒮 phi u z := by
  rw [phiSeries_apply, ← mul_assoc, PowerSeries.mul_inv_cancel, one_mul]
  rw [constantCoeff_psiSeries, hu]; exact one_ne_zero

/-- The deformed even functional `Λ(a) = Φ(a * u)`. -/
noncomputable def lamSeries (phi : ↥(𝒮 1) →ₗ[K] K) (u : ↥(𝒮 1)) :
    ↥(𝒮 0) →ₗ[K] PowerSeries K :=
  (phiSeries 𝒮 phi u).comp ((evenAct 𝒮).flip u)

@[simp, grind =] theorem lamSeries_apply (phi : ↥(𝒮 1) →ₗ[K] K) (u : ↥(𝒮 1)) (a : ↥(𝒮 0)) :
    lamSeries 𝒮 phi u a = phiSeries 𝒮 phi u (evenAct 𝒮 a u) := rfl

/-- The deformed weight defect `τ(a) = Λ((a * u) * u) - Λ(a) * Λ(u * u)`. -/
noncomputable def tauSeries (phi : ↥(𝒮 1) →ₗ[K] K) (u : ↥(𝒮 1)) :
    ↥(𝒮 0) →ₗ[K] PowerSeries K where
  toFun a := lamSeries 𝒮 phi u (oddMul 𝒮 (evenAct 𝒮 a u) u) -
    lamSeries 𝒮 phi u a * lamSeries 𝒮 phi u (oddMul 𝒮 u u)
  map_add' _ _ := by simp only [map_add, LinearMap.add_apply]; ring
  map_smul' _ _ := by
    simp only [map_smul, LinearMap.smul_apply, RingHom.id_apply, smul_sub, smul_mul_assoc]

@[simp, grind =] theorem tauSeries_apply (phi : ↥(𝒮 1) →ₗ[K] K) (u : ↥(𝒮 1)) (a : ↥(𝒮 0)) :
    tauSeries 𝒮 phi u a = lamSeries 𝒮 phi u (oddMul 𝒮 (evenAct 𝒮 a u) u) -
      lamSeries 𝒮 phi u a * lamSeries 𝒮 phi u (oddMul 𝒮 u u) := rfl

/-- Constant term of `Φ(z)` is `phi z` whenever `phi u = 1`. -/
theorem constantCoeff_phiSeries {phi : ↥(𝒮 1) →ₗ[K] K} {u : ↥(𝒮 1)} (hu : phi u = 1)
    (z : ↥(𝒮 1)) : PowerSeries.constantCoeff (phiSeries 𝒮 phi u z) = phi z := by
  rw [phiSeries_apply, map_mul, PowerSeries.constantCoeff_inv, constantCoeff_psiSeries,
    constantCoeff_psiSeries, hu, inv_one, one_mul]

/-- Constant term of `Λ(a)` is `lam a` whenever `phi u = 1`. -/
theorem constantCoeff_lamSeries {lam : ↥(𝒮 0) →ₗ[K] K} {phi : ↥(𝒮 1) →ₗ[K] K}
    (hw : IsWeightFunctional 𝒮 lam phi) {u : ↥(𝒮 1)} (hu : phi u = 1) (a : ↥(𝒮 0)) :
    PowerSeries.constantCoeff (lamSeries 𝒮 phi u a) = lam a := by
  rw [lamSeries_apply, constantCoeff_phiSeries 𝒮 hu, hw.2.2.1, hu, mul_one]

/-- Constant term of `Λ(x * y)` is `lam (x * y)` whenever `phi u = 1`. -/
theorem constantCoeff_lamSeries_oddMul {lam : ↥(𝒮 0) →ₗ[K] K} {phi : ↥(𝒮 1) →ₗ[K] K}
    (hw : IsWeightFunctional 𝒮 lam phi) {u : ↥(𝒮 1)} (hu : phi u = 1) (x y : ↥(𝒮 1)) :
    PowerSeries.constantCoeff (lamSeries 𝒮 phi u (oddMul 𝒮 x y)) = lam (oddMul 𝒮 x y) :=
  constantCoeff_lamSeries 𝒮 hw hu (oddMul 𝒮 x y)

/-- Constant term of `τ(a)` is `sigmaOf 𝒮 lam u a` whenever `phi u = 1`. -/
theorem constantCoeff_tauSeries {lam : ↥(𝒮 0) →ₗ[K] K} {phi : ↥(𝒮 1) →ₗ[K] K}
    (hw : IsWeightFunctional 𝒮 lam phi) {u : ↥(𝒮 1)} (hu : phi u = 1) (a : ↥(𝒮 0)) :
    PowerSeries.constantCoeff (tauSeries 𝒮 phi u a) = sigmaOf 𝒮 lam u a := by
  rw [tauSeries_apply, map_sub, map_mul, constantCoeff_lamSeries 𝒮 hw hu,
    constantCoeff_lamSeries 𝒮 hw hu, constantCoeff_lamSeries 𝒮 hw hu, sigmaOf_apply]

private lemma eq_zero_of_forall_mem_span_X_pow {f : PowerSeries K}
    (hf : ∀ k : ℕ, f ∈ Ideal.span {(PowerSeries.X : PowerSeries K) ^ k}) : f = 0 := by
  ext n; rw [map_zero]
  have h := hf (n + 1); rw [Ideal.mem_span_singleton, PowerSeries.X_pow_dvd_iff] at h
  exact h n (Nat.lt_succ_self n)

end DeformationDefs

section DeformationCharZero
variable {K S : Type*} [Field K] [CharZero K] [NonUnitalNonAssocRing S] [Module K S]
variable [IsScalarTower K S S] [SMulCommClass K S S]
variable (𝒮 : ZMod 2 → Submodule K S) [DirectSum.Decomposition 𝒮]
variable [IsBinaryLieSuperalgebra K 𝒮]

/-- Formal derivative of `Ψ(z)` equals `Ψ(Θ(z))`. -/
theorem derivative_psiSeries (phi : ↥(𝒮 1) →ₗ[K] K) (u z : ↥(𝒮 1)) :
    PowerSeries.derivative (psiSeries 𝒮 phi u z) = psiSeries 𝒮 phi u (thetaOp 𝒮 u z) := by
  ext n
  rw [PowerSeries.coeff_derivative, coeff_psiSeries, coeff_psiSeries, pow_succ,
    mul_apply_eq_comp, Nat.factorial_succ]
  push_cast
  have hn : (n : K) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  field_simp [hn]

/-- Derivative identity `∂Φ(z) = Λ(u * z) - Φ(z) * Λ(u * u)`. -/
theorem derivative_phiSeries {phi : ↥(𝒮 1) →ₗ[K] K} {u : ↥(𝒮 1)} (hu : phi u = 1)
    (z : ↥(𝒮 1)) :
    PowerSeries.derivative (phiSeries 𝒮 phi u z) =
      lamSeries 𝒮 phi u (oddMul 𝒮 u z) -
        phiSeries 𝒮 phi u z * lamSeries 𝒮 phi u (oddMul 𝒮 u u) := by
  have hc : PowerSeries.constantCoeff (psiSeries 𝒮 phi u u) ≠ 0 := by
    rw [constantCoeff_psiSeries, hu]; exact one_ne_zero
  have hd := congrArg PowerSeries.derivative (psiSeries_eq_mul_phiSeries 𝒮 hu z)
  rw [derivative_psiSeries, PowerSeries.derivative.leibniz, derivative_psiSeries] at hd
  simp only [smul_eq_mul] at hd
  have hmul := congrArg (fun f ↦ (psiSeries 𝒮 phi u u)⁻¹ * f) hd
  rw [mul_add, ← mul_assoc, PowerSeries.inv_mul_cancel _ hc, one_mul] at hmul
  have hlhs : (psiSeries 𝒮 phi u u)⁻¹ * psiSeries 𝒮 phi u (thetaOp 𝒮 u z) =
      lamSeries 𝒮 phi u (oddMul 𝒮 u z) := rfl
  have hrhs : (psiSeries 𝒮 phi u u)⁻¹ * (phiSeries 𝒮 phi u z * psiSeries 𝒮 phi u (thetaOp 𝒮 u u)) =
      phiSeries 𝒮 phi u z * lamSeries 𝒮 phi u (oddMul 𝒮 u u) := by rw [mul_left_comm]; rfl
  rw [hlhs, hrhs] at hmul; linear_combination -hmul

/-- Derivative identity `∂Λ(a) = τ(a)`. -/
theorem derivative_lamSeries {phi : ↥(𝒮 1) →ₗ[K] K} {u : ↥(𝒮 1)} (hu : phi u = 1)
    (a : ↥(𝒮 0)) :
    PowerSeries.derivative (lamSeries 𝒮 phi u a) = tauSeries 𝒮 phi u a := by
  rw [lamSeries_apply, derivative_phiSeries 𝒮 hu (evenAct 𝒮 a u), tauSeries_apply,
    oddMul_comm 𝒮 u (evenAct 𝒮 a u)]
  rfl

/-- Derivative of `Λ(a * b)` equals `τ(a * b)`. -/
theorem derivative_lamSeries_mul {phi : ↥(𝒮 1) →ₗ[K] K} {u : ↥(𝒮 1)} (hu : phi u = 1)
    (a b : ↥(𝒮 0)) :
    PowerSeries.derivative (lamSeries 𝒮 phi u (a * b)) = tauSeries 𝒮 phi u (a * b) :=
  derivative_lamSeries 𝒮 hu (a * b)

/-- Derivative identity for the weight-action defect `Φ(a * z) - Λ(a) * Φ(z)`. -/
theorem derivative_phiSeries_evenAct_sub {phi : ↥(𝒮 1) →ₗ[K] K} {u : ↥(𝒮 1)} (hu : phi u = 1)
    (a : ↥(𝒮 0)) (z : ↥(𝒮 1)) :
    PowerSeries.derivative (phiSeries 𝒮 phi u (evenAct 𝒮 a z) -
        lamSeries 𝒮 phi u a * phiSeries 𝒮 phi u z) =
      lamSeries 𝒮 phi u (oddMul 𝒮 (evenAct 𝒮 a z) u) -
        lamSeries 𝒮 phi u a * lamSeries 𝒮 phi u (oddMul 𝒮 z u) -
        tauSeries 𝒮 phi u a * phiSeries 𝒮 phi u z -
        lamSeries 𝒮 phi u (oddMul 𝒮 u u) *
          (phiSeries 𝒮 phi u (evenAct 𝒮 a z) - lamSeries 𝒮 phi u a * phiSeries 𝒮 phi u z) := by
  rw [map_sub, PowerSeries.derivative.leibniz, derivative_phiSeries 𝒮 hu (evenAct 𝒮 a z),
    derivative_phiSeries 𝒮 hu z, derivative_lamSeries 𝒮 hu a,
    oddMul_comm 𝒮 u (evenAct 𝒮 a z), oddMul_comm 𝒮 u z]
  simp only [smul_eq_mul]; ring

private lemma mem_span_X_pow_succ_of_derivative {k : ℕ} {f : PowerSeries K}
    (hc : PowerSeries.constantCoeff f = 0)
    (hd : PowerSeries.derivative f ∈ Ideal.span {(PowerSeries.X : PowerSeries K) ^ k}) :
    f ∈ Ideal.span {(PowerSeries.X : PowerSeries K) ^ (k + 1)} := by
  rw [Ideal.mem_span_singleton, PowerSeries.X_pow_dvd_iff] at hd ⊢
  intro j hj
  cases j with
  | zero => simpa [PowerSeries.coeff_zero_eq_constantCoeff_apply] using hc
  | succ m =>
    have hdm := hd m (Nat.lt_of_succ_lt_succ hj)
    rw [PowerSeries.coeff_derivative] at hdm
    have hne : ((m : K) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
    exact (mul_eq_zero.mp hdm).resolve_right hne

/-- **Truncation lemma**: if `(Λ, Φ)` satisfies the weight functional identities modulo `X^k`, then
applying the weight formula over the base change `BaseChange K S (K⟦X⟧ ⧸ (X^k))` yields the weight
formula for `(Λ, Φ, τ)` and `τ(a * b) ≡ 0` modulo `X^k`. -/
theorem trunc_weight_formula {lam : ↥(𝒮 0) →ₗ[K] K} {phi : ↥(𝒮 1) →ₗ[K] K}
    (hw : IsWeightFunctional 𝒮 lam phi) {u : ↥(𝒮 1)} (hu : phi u = 1) (k : ℕ)
    (hAct : ∀ (a : ↥(𝒮 0)) (z : ↥(𝒮 1)),
      phiSeries 𝒮 phi u (evenAct 𝒮 a z) - lamSeries 𝒮 phi u a * phiSeries 𝒮 phi u z ∈
        Ideal.span {(PowerSeries.X : PowerSeries K) ^ k})
    (hMul : ∀ (a b : ↥(𝒮 0)),
      lamSeries 𝒮 phi u (a * b) ∈ Ideal.span {(PowerSeries.X : PowerSeries K) ^ k}) :
    (∀ (a : ↥(𝒮 0)) (x y : ↥(𝒮 1)),
      lamSeries 𝒮 phi u (oddMul 𝒮 (evenAct 𝒮 a x) y) -
          (lamSeries 𝒮 phi u a * lamSeries 𝒮 phi u (oddMul 𝒮 x y) +
            tauSeries 𝒮 phi u a * phiSeries 𝒮 phi u x * phiSeries 𝒮 phi u y) ∈
        Ideal.span {(PowerSeries.X : PowerSeries K) ^ k}) ∧
    (∀ (a b : ↥(𝒮 0)),
      tauSeries 𝒮 phi u (a * b) ∈ Ideal.span {(PowerSeries.X : PowerSeries K) ^ k}) := by
  let I : Ideal (PowerSeries K) := Ideal.span {(PowerSeries.X : PowerSeries K) ^ k}
  let 𝒪 := PowerSeries K ⧸ I
  let π : PowerSeries K →ₐ[K] 𝒪 := Ideal.Quotient.mkₐ K I
  have hπ_zero : ∀ f : PowerSeries K, π f = 0 ↔ f ∈ I := fun _ ↦ Ideal.Quotient.eq_zero_iff_mem
  have h2K : (2 : K) ≠ 0 := two_ne_zero
  let _ : Invertible (2 : 𝒪) := ⟨algebraMap K 𝒪 (2 : K)⁻¹,
    by rw [← map_ofNat (algebraMap K 𝒪) 2, ← map_mul, inv_mul_cancel₀ h2K, map_one],
    by rw [← map_ofNat (algebraMap K 𝒪) 2, ← map_mul, mul_inv_cancel₀ h2K, map_one]⟩
  let lamK := extendLinear 𝒮 𝒪 0 (π.toLinearMap.comp (lamSeries 𝒮 phi u))
  let phiK := extendLinear 𝒮 𝒪 1 (π.toLinearMap.comp (phiSeries 𝒮 phi u))
  let mk0 (a : ↥(𝒮 0)) (c : 𝒪) : ↥(baseChangeGrading 𝒮 𝒪 0) :=
    ⟨BaseChange.tmul a.1 c, tmul_mem_baseChangeGrading 𝒮 𝒪 a.2 c⟩
  let mk1 (x : ↥(𝒮 1)) (c : 𝒪) : ↥(baseChangeGrading 𝒮 𝒪 1) :=
    ⟨BaseChange.tmul x.1 c, tmul_mem_baseChangeGrading 𝒮 𝒪 x.2 c⟩
  have hlamK : ∀ a c, lamK (mk0 a c) = c * π (lamSeries 𝒮 phi u a) := fun a c ↦
    extendLinear_tmul 𝒮 𝒪 0 _ a.2 c
  have hphiK : ∀ x c, phiK (mk1 x c) = c * π (phiSeries 𝒮 phi u x) := fun x c ↦
    extendLinear_tmul 𝒮 𝒪 1 _ x.2 c
  have hact_mk : ∀ a x c d, evenAct (baseChangeGrading 𝒮 𝒪) (mk0 a c) (mk1 x d) =
      mk1 (evenAct 𝒮 a x) (c * d) := fun _ _ _ _ ↦ Subtype.ext rfl
  have hmul_mk : ∀ a b c d, mk0 a c * mk0 b d = mk0 (a * b) (c * d) := fun _ _ _ _ ↦ Subtype.ext rfl
  have hodd_mk : ∀ x y c d, oddMul (baseChangeGrading 𝒮 𝒪) (mk1 x c) (mk1 y d) =
      mk0 (oddMul 𝒮 x y) (c * d) := fun _ _ _ _ ↦ Subtype.ext rfl
  have hphiK_u : phiK (mk1 u 1) = 1 := by rw [hphiK, one_mul, phiSeries_u 𝒮 hu, map_one]
  have hwK : IsWeightFunctional (baseChangeGrading 𝒮 𝒪) lamK phiK := by
    refine ⟨?_, (exists_eq_one_of_surjective phiK).mpr ⟨mk1 u 1, hphiK_u⟩, ?_, ?_⟩
    · rw [exists_eq_one_of_surjective]
      obtain ⟨h, hh⟩ := (exists_eq_one_of_surjective lam).mp hw.1
      have hhc : PowerSeries.constantCoeff (lamSeries 𝒮 phi u h) ≠ 0 := by
        rw [constantCoeff_lamSeries 𝒮 hw hu, hh]; exact one_ne_zero
      refine ⟨mk0 h (π (lamSeries 𝒮 phi u h)⁻¹), ?_⟩
      rw [hlamK, ← map_mul, PowerSeries.inv_mul_cancel _ hhc, map_one]
    · let actPhi : ↥(baseChangeGrading 𝒮 𝒪 0) →ₗ[𝒪] ↥(baseChangeGrading 𝒮 𝒪 1) →ₗ[𝒪] 𝒪 :=
        LinearMap.mk₂ 𝒪 (fun a x ↦ phiK (evenAct (baseChangeGrading 𝒮 𝒪) a x))
          (fun _ _ _ ↦ by rw [map_add, LinearMap.add_apply, map_add])
          (fun _ _ _ ↦ by rw [map_smul, LinearMap.smul_apply, map_smul])
          (fun _ _ _ ↦ by rw [map_add, map_add]) (fun _ _ _ ↦ by rw [map_smul, map_smul])
      have hLR : actPhi = lamK.smulRight phiK :=
        baseChangeGrading_linearMap_ext 𝒮 𝒪 fun a₀ ha₀ ↦
          baseChangeGrading_linearMap_ext 𝒮 𝒪 fun x₀ hx₀ ↦ by
            change phiK (evenAct (baseChangeGrading 𝒮 𝒪) (mk0 ⟨a₀, ha₀⟩ 1) (mk1 ⟨x₀, hx₀⟩ 1)) =
              lamK (mk0 ⟨a₀, ha₀⟩ 1) * phiK (mk1 ⟨x₀, hx₀⟩ 1)
            rw [hact_mk, hphiK, hlamK, hphiK, one_mul, one_mul, one_mul, one_mul, ← map_mul,
              ← sub_eq_zero, ← map_sub, hπ_zero]
            exact hAct ⟨a₀, ha₀⟩ ⟨x₀, hx₀⟩
      exact fun a x ↦ LinearMap.congr_fun (LinearMap.congr_fun hLR a) x
    · let mulLam : ↥(baseChangeGrading 𝒮 𝒪 0) →ₗ[𝒪] ↥(baseChangeGrading 𝒮 𝒪 0) →ₗ[𝒪] 𝒪 :=
        LinearMap.mk₂ 𝒪 (fun a b ↦ lamK (a * b))
          (fun _ _ _ ↦ by rw [add_mul, map_add]) (fun _ _ _ ↦ by rw [smul_mul_assoc, map_smul])
          (fun _ _ _ ↦ by rw [mul_add, map_add]) (fun _ _ _ ↦ by rw [mul_smul_comm, map_smul])
      have hM : mulLam = 0 :=
        baseChangeGrading_linearMap_ext 𝒮 𝒪 fun a₀ ha₀ ↦
          baseChangeGrading_linearMap_ext 𝒮 𝒪 fun b₀ hb₀ ↦ by
            change lamK (mk0 ⟨a₀, ha₀⟩ 1 * mk0 ⟨b₀, hb₀⟩ 1) = 0
            rw [hmul_mk, hlamK, one_mul, (hπ_zero _).mpr (hMul ⟨a₀, ha₀⟩ ⟨b₀, hb₀⟩), mul_zero]
      exact fun a b ↦ LinearMap.congr_fun (LinearMap.congr_fun hM a) b
  have hsigmaK : ∀ a : ↥(𝒮 0),
      sigmaOf (baseChangeGrading 𝒮 𝒪) lamK (mk1 u 1) (mk0 a 1) = π (tauSeries 𝒮 phi u a) :=
    fun a ↦ by
      rw [sigmaOf_apply, hact_mk, hodd_mk, hodd_mk, hlamK, hlamK, hlamK, tauSeries_apply,
        map_sub, map_mul]; simp only [mul_one, one_mul]
  refine ⟨fun a x y ↦ ?_, fun a b ↦ ?_⟩
  · rw [← hπ_zero, map_sub, map_add, map_mul, map_mul, map_mul, sub_eq_zero]
    have hwf := weight_formula (baseChangeGrading 𝒮 𝒪) hwK hphiK_u (mk0 a 1) (mk1 x 1) (mk1 y 1)
    rw [hact_mk, hodd_mk, hodd_mk, hlamK, hlamK, hlamK, hphiK, hphiK, hsigmaK] at hwf
    simpa only [mul_one, one_mul] using hwf
  · rw [← hπ_zero, ← hsigmaK (a * b)]
    have hsm := sigmaOf_mul_eq_zero (baseChangeGrading 𝒮 𝒪) hwK hphiK_u (mk0 a 1) (mk0 b 1)
    rw [hmul_mk, one_mul] at hsm; exact hsm

private lemma phiSeries_evenAct_and_lamSeries_mul_mod {lam : ↥(𝒮 0) →ₗ[K] K}
    {phi : ↥(𝒮 1) →ₗ[K] K} (hw : IsWeightFunctional 𝒮 lam phi) {u : ↥(𝒮 1)} (hu : phi u = 1) :
    ∀ k : ℕ,
      (∀ (a : ↥(𝒮 0)) (z : ↥(𝒮 1)),
        phiSeries 𝒮 phi u (evenAct 𝒮 a z) - lamSeries 𝒮 phi u a * phiSeries 𝒮 phi u z ∈
          Ideal.span {(PowerSeries.X : PowerSeries K) ^ k}) ∧
      (∀ (a b : ↥(𝒮 0)),
        lamSeries 𝒮 phi u (a * b) ∈ Ideal.span {(PowerSeries.X : PowerSeries K) ^ k}) := by
  intro k
  induction k with
  | zero =>
    have h0 : ∀ f : PowerSeries K, f ∈ Ideal.span {(PowerSeries.X : PowerSeries K) ^ 0} :=
      fun _ ↦ by rw [Ideal.mem_span_singleton, PowerSeries.X_pow_dvd_iff]; intro _ hj; omega
    exact ⟨fun _ _ ↦ h0 _, fun _ _ ↦ h0 _⟩
  | succ k ih =>
    obtain ⟨hWFk, hTauk⟩ := trunc_weight_formula 𝒮 hw hu k ih.1 ih.2
    refine ⟨fun a z ↦ mem_span_X_pow_succ_of_derivative ?_ ?_,
      fun a b ↦ mem_span_X_pow_succ_of_derivative ?_ ?_⟩
    · rw [map_sub, map_mul, constantCoeff_phiSeries 𝒮 hu, constantCoeff_lamSeries 𝒮 hw hu,
        constantCoeff_phiSeries 𝒮 hu, hw.2.2.1, sub_self]
    · rw [derivative_phiSeries_evenAct_sub 𝒮 hu a z]
      have h1 := hWFk a z u; rw [phiSeries_u 𝒮 hu, mul_one, sub_add_eq_sub_sub] at h1
      exact Ideal.sub_mem _ h1 (Ideal.mul_mem_left _ _ (ih.1 a z))
    · rw [constantCoeff_lamSeries 𝒮 hw hu, hw.2.2.2]
    · rw [derivative_lamSeries_mul 𝒮 hu a b]; exact hTauk a b

/-- **Step 1 (a)**: the deformed pair `(Λ, Φ)` satisfies `Φ(a * z) = Λ(a) * Φ(z)` in `K⟦X⟧`. -/
theorem phiSeries_evenAct {lam : ↥(𝒮 0) →ₗ[K] K} {phi : ↥(𝒮 1) →ₗ[K] K}
    (hw : IsWeightFunctional 𝒮 lam phi) {u : ↥(𝒮 1)} (hu : phi u = 1)
    (a : ↥(𝒮 0)) (z : ↥(𝒮 1)) :
    phiSeries 𝒮 phi u (evenAct 𝒮 a z) = lamSeries 𝒮 phi u a * phiSeries 𝒮 phi u z :=
  sub_eq_zero.mp (eq_zero_of_forall_mem_span_X_pow fun k ↦
    (phiSeries_evenAct_and_lamSeries_mul_mod 𝒮 hw hu k).1 a z)

/-- **Step 1 (b)**: the deformed functional `Λ` vanishes on products `a * b` in `𝒮 0`. -/
theorem lamSeries_mul_eq_zero {lam : ↥(𝒮 0) →ₗ[K] K} {phi : ↥(𝒮 1) →ₗ[K] K}
    (hw : IsWeightFunctional 𝒮 lam phi) {u : ↥(𝒮 1)} (hu : phi u = 1)
    (a b : ↥(𝒮 0)) :
    lamSeries 𝒮 phi u (a * b) = 0 :=
  eq_zero_of_forall_mem_span_X_pow fun k ↦
    (phiSeries_evenAct_and_lamSeries_mul_mod 𝒮 hw hu k).2 a b

/-! ### 4. Cayley--Hamilton rigidity and vanishing of `σ` -/

private lemma derivative_eq_zero_of_aeval_eq_zero {f : PowerSeries K} {p : Polynomial K}
    (hp : p ≠ 0) (hf : Polynomial.aeval f p = 0) : PowerSeries.derivative f = 0 := by
  induction hn : p.natDegree using Nat.strong_induction_on generalizing p with
  | ind d ih =>
    by_cases hd : d = 0
    · subst hd; rw [Polynomial.eq_C_of_natDegree_eq_zero hn] at hp hf
      simp only [Polynomial.aeval_C, map_eq_zero] at hf
      exact absurd (by rw [hf, map_zero]) hp
    · have hd_pos : 0 < p.natDegree := hn ▸ Nat.pos_of_ne_zero hd
      have hp'_ne : Polynomial.derivative p ≠ 0 := by
        intro h0
        have hcoeff := congrArg (fun q ↦ q.coeff (p.natDegree - 1)) h0
        rw [Polynomial.coeff_derivative, Polynomial.coeff_zero, Nat.sub_add_cancel hd_pos] at hcoeff
        have hlc : p.coeff p.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp
        have hnat : ((p.natDegree - 1 : ℕ) : K) + 1 ≠ 0 := by
          exact_mod_cast Nat.succ_ne_zero (p.natDegree - 1)
        exact mul_ne_zero hlc hnat hcoeff
      have hderiv :
          Polynomial.aeval f (Polynomial.derivative p) * PowerSeries.derivative f = 0 := by
        have h := congrArg PowerSeries.derivative hf
        rw [map_zero, Derivation.comp_aeval_eq, smul_eq_mul] at h; exact h
      rcases mul_eq_zero.mp hderiv with h1 | h2
      · exact ih (Polynomial.derivative p).natDegree
          (hn ▸ Polynomial.natDegree_derivative_lt (hn ▸ hd)) hp'_ne h1 rfl
      · exact h2

private lemma eq_C_constantCoeff_of_derivative_eq_zero {f : PowerSeries K}
    (hd : PowerSeries.derivative f = 0) : f = PowerSeries.C (PowerSeries.constantCoeff f) := by
  ext n; cases n with
  | zero => simp [PowerSeries.coeff_zero_eq_constantCoeff_apply]
  | succ m =>
    have hm := congrArg (PowerSeries.coeff m) hd; rw [PowerSeries.coeff_derivative, map_zero] at hm
    have hne : ((m : K) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
    rw [(mul_eq_zero.mp hm).resolve_right hne, PowerSeries.coeff_C]; simp

private lemma phiSeries_aeval_evenAct {lam : ↥(𝒮 0) →ₗ[K] K} {phi : ↥(𝒮 1) →ₗ[K] K}
    (hw : IsWeightFunctional 𝒮 lam phi) {u : ↥(𝒮 1)} (hu : phi u = 1)
    (a : ↥(𝒮 0)) (p : Polynomial K) (z : ↥(𝒮 1)) :
    phiSeries 𝒮 phi u (Polynomial.aeval (evenAct 𝒮 a) p z) =
      Polynomial.aeval (lamSeries 𝒮 phi u a) p * phiSeries 𝒮 phi u z := by
  have hpow : ∀ (n : ℕ) (w : ↥(𝒮 1)),
      phiSeries 𝒮 phi u (((evenAct 𝒮 a : Module.End K ↥(𝒮 1)) ^ n) w) =
        (lamSeries 𝒮 phi u a) ^ n * phiSeries 𝒮 phi u w := by
    intro n; induction n with
    | zero => intro w; simp
    | succ n ih =>
      intro w
      rw [pow_succ', mul_apply_eq_comp, phiSeries_evenAct 𝒮 hw hu, ih, pow_succ', mul_assoc]
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq => simp only [map_add, LinearMap.add_apply, add_mul, ihp, ihq]
  | monomial n c =>
    rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, ← Algebra.smul_def,
      ← Algebra.smul_def, LinearMap.smul_apply, map_smul, hpow n z, Algebra.smul_mul_assoc]

/-- **Step 2**: when `↥(𝒮 1)` is finite-dimensional over `K` (`[CharZero K]`), `Λ(a)` is constant
and equal to `PowerSeries.C (lam a)`. -/
theorem lamSeries_eq_C [FiniteDimensional K ↥(𝒮 1)]
    {lam : ↥(𝒮 0) →ₗ[K] K} {phi : ↥(𝒮 1) →ₗ[K] K}
    (hw : IsWeightFunctional 𝒮 lam phi) {u : ↥(𝒮 1)} (hu : phi u = 1) (a : ↥(𝒮 0)) :
    lamSeries 𝒮 phi u a = PowerSeries.C (lam a) := by
  let ρ : Module.End K ↥(𝒮 1) := evenAct 𝒮 a
  have haeval : Polynomial.aeval (lamSeries 𝒮 phi u a) ρ.charpoly = 0 := by
    have h := phiSeries_aeval_evenAct 𝒮 hw hu a ρ.charpoly u
    rw [LinearMap.aeval_self_charpoly, LinearMap.zero_apply, map_zero, phiSeries_u 𝒮 hu,
      mul_one] at h; exact h.symm
  have hd := derivative_eq_zero_of_aeval_eq_zero (LinearMap.charpoly_monic ρ).ne_zero haeval
  rw [eq_C_constantCoeff_of_derivative_eq_zero hd, constantCoeff_lamSeries 𝒮 hw hu]

/-- **Step 3 (vanishing of `σ`)**: for any binary Lie superalgebra over a field `K` of
characteristic zero with finite-dimensional odd part `↥(𝒮 1)`, the weight defect `sigmaOf`
vanishes identically. -/
theorem sigmaOf_eq_zero [FiniteDimensional K ↥(𝒮 1)]
    {lam : ↥(𝒮 0) →ₗ[K] K} {phi : ↥(𝒮 1) →ₗ[K] K}
    (hw : IsWeightFunctional 𝒮 lam phi) {u : ↥(𝒮 1)} (hu : phi u = 1) :
    sigmaOf 𝒮 lam u = 0 := by
  ext a
  rw [LinearMap.zero_apply, ← constantCoeff_tauSeries 𝒮 hw hu a, ← derivative_lamSeries 𝒮 hu a,
    lamSeries_eq_C 𝒮 hw hu a, PowerSeries.derivative_C, map_zero]

/-- **Sharp weight formula over characteristic-zero fields**: when `↥(𝒮 1)` is finite-dimensional
over a field `K` of characteristic zero, every weight functional `(lam, phi)` satisfies
`lam ((a * x) * y) = lam a * lam (x * y)` for all `a ∈ 𝒮 0` and `x, y ∈ 𝒮 1`. -/
theorem lam_evenAct_oddMul_eq [FiniteDimensional K ↥(𝒮 1)]
    {lam : ↥(𝒮 0) →ₗ[K] K} {phi : ↥(𝒮 1) →ₗ[K] K}
    (hw : IsWeightFunctional 𝒮 lam phi) (a : ↥(𝒮 0)) (x y : ↥(𝒮 1)) :
    lam (oddMul 𝒮 (evenAct 𝒮 a x) y) = lam a * lam (oddMul 𝒮 x y) := by
  obtain ⟨u, hu⟩ := (exists_eq_one_of_surjective phi).mp hw.2.1
  let _ : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  rw [weight_formula 𝒮 hw hu a x y, sigmaOf_eq_zero 𝒮 hw hu, LinearMap.zero_apply, zero_mul,
    zero_mul, add_zero]

end DeformationCharZero

/-! ### 5. Non-vacuity and non-tautology witnesses on `SuperalgebraB2` -/

section WitnessB2

/-- Canonical even weight functional `a ↦ a.fst` on `SuperalgebraB2 R` (sending `e ↦ 1`). -/
def b2Lam (R : Type*) [CommRing R] : ↥(b2Grading R 0) →ₗ[R] R :=
  ⟨⟨fun a ↦ a.1.fst, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩

@[simp, grind =] theorem b2Lam_apply {R : Type*} [CommRing R] (a : ↥(b2Grading R 0)) :
    b2Lam R a = a.1.fst := rfl

/-- Canonical odd weight functional `y ↦ y.snd` on `SuperalgebraB2 R` (sending `x ↦ 1`). -/
def b2Phi (R : Type*) [CommRing R] : ↥(b2Grading R 1) →ₗ[R] R :=
  ⟨⟨fun y ↦ y.1.snd, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩

@[simp, grind =] theorem b2Phi_apply {R : Type*} [CommRing R] (y : ↥(b2Grading R 1)) :
    b2Phi R y = y.1.snd := rfl

/-- Over any commutative ring `R`, `(b2Lam R, b2Phi R)` is a weight functional of
`SuperalgebraB2 R`. -/
theorem isWeightFunctional_b2 (R : Type*) [CommRing R] :
    IsWeightFunctional (b2Grading R) (b2Lam R) (b2Phi R) := by
  refine ⟨(exists_eq_one_of_surjective (b2Lam R)).mpr ⟨⟨SuperalgebraB2.of 1 0, by simp⟩, rfl⟩,
    (exists_eq_one_of_surjective (b2Phi R)).mpr ⟨⟨SuperalgebraB2.of 0 1, by simp⟩, rfl⟩, ?_, ?_⟩
  · intro a y; have ha : a.1.snd = 0 := (mem_b2Grading_zero_iff (R := R)).mp a.2
    simp only [b2Phi_apply, b2Lam_apply, coe_evenAct, SuperalgebraB2.snd_mul, ha, zero_mul,
      sub_zero]
  · intro a b; have ha : a.1.snd = 0 := (mem_b2Grading_zero_iff (R := R)).mp a.2
    simp only [b2Lam_apply, coe_mul_evenPart, SuperalgebraB2.fst_mul, ha, zero_mul]

/-- Witness over `ℚ`: `SuperalgebraB2 ℚ` admits a weight functional satisfying the sharp weight
formula, while rescaling `b2Lam ℚ` by `2` destroys the weight functional property. -/
theorem witness_weightFormula_b2_rat :
    IsWeightFunctional (b2Grading ℚ) (b2Lam ℚ) (b2Phi ℚ) ∧
      (∀ (a : ↥(b2Grading ℚ 0)) (x y : ↥(b2Grading ℚ 1)),
        b2Lam ℚ (oddMul (b2Grading ℚ) (evenAct (b2Grading ℚ) a x) y) =
          b2Lam ℚ a * b2Lam ℚ (oddMul (b2Grading ℚ) x y)) ∧
      ¬ IsWeightFunctional (b2Grading ℚ) ((2 : ℚ) • b2Lam ℚ) (b2Phi ℚ) := by
  have hw := isWeightFunctional_b2 ℚ
  have : FiniteDimensional ℚ (SuperalgebraB2 ℚ) := inferInstanceAs (FiniteDimensional ℚ (ℚ × ℚ))
  have : FiniteDimensional ℚ ↥(b2Grading ℚ 1) := inferInstance
  refine ⟨hw, fun a x y ↦ lam_evenAct_oddMul_eq (b2Grading ℚ) hw a x y, fun hbad ↦ ?_⟩
  have h := hbad.2.2.1 ⟨SuperalgebraB2.of 1 0, by simp⟩ ⟨SuperalgebraB2.of 0 1, by simp⟩
  simp only [b2Phi_apply, coe_evenAct, SuperalgebraB2.snd_mul, LinearMap.smul_apply, b2Lam_apply,
    smul_eq_mul, SuperalgebraB2.fst_of, SuperalgebraB2.snd_of] at h
  norm_num at h

end WitnessB2

end BinaryLie
