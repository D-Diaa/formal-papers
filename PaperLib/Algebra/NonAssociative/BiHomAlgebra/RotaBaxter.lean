module

public import PaperLib.Algebra.NonAssociative.BiHomAlgebra.Dendriform
public import PaperLib.RingTheory.RotaBaxter.Basic

/-!
# Rota–Baxter Operators, BiHom-Systems, and Paired Operators on BiHom-Algebras

Weighted Rota–Baxter operators on BiHom-algebras, Rota–Baxter BiHom-systems, induced
BiHom-dendriform algebras, Rota–Baxter BiHom-paired operators on BiHom-modules, and concrete
nontrivial witnesses on `ℤ × ℤ`.

## Main declarations

- `PaperLib.BiHomAlgebra.IsRotaBaxterOp`: weighted Rota–Baxter operators on a BiHom-algebra `H`,
  with zero, scaling, Yau twisting, and ordinary non-unital algebra bridge.
- `PaperLib.BiHomAlgebra.IsRotaBaxterSystem`: Rota–Baxter BiHom-systems `(P, Q)` on `H`, induced by
  `(P, P + w • id)` and `(P + w • id, P)` for a weight-`w` operator `P`.
- `PaperLib.BiHomAlgebra.IsRotaBaxterSystem.dendriformAlgebra`,
  `PaperLib.BiHomAlgebra.IsRotaBaxterOp.dendriformAlgebra_right`,
  `PaperLib.BiHomAlgebra.IsRotaBaxterOp.dendriformAlgebra_left`: induced multiplicative
  BiHom-dendriform algebras on BiHom-associative algebras.
- `PaperLib.BiHomAlgebra.IsRotaBaxterPairedOp`: Rota–Baxter BiHom-paired operators `(P, T)` for a
  bimodule action `B` of `H` on `V`, with regular and split null extension bridges.
- `PaperLib.BiHomAlgebra.Examples`: nontrivial weight-`-1` projection operator on Yau-twisted dual
  numbers over `ℤ × ℤ`, induced BiHom-dendriform algebra, paired operators, and negative witnesses.
-/

public section

namespace PaperLib

universe u v w

namespace BiHomAlgebra

/-! ### 1. Rota–Baxter Operators on BiHom-Algebras -/

section RotaBaxterOp

variable {R : Type u} [CommRing R] {A : Type v} [AddCommGroup A] [Module R A]

/-- An `R`-linear map `P : A →ₗ[R] A` is a *Rota–Baxter operator of weight `w`* on a
BiHom-algebra `H` if `P` commutes with `H.leftTwist` and `H.rightTwist` and satisfies
`H.mul (P a) (P b) = P (H.mul (P a) b + H.mul a (P b) + w • H.mul a b)`. -/
def IsRotaBaxterOp (H : BiHomAlgebra R A) (w : R) (P : A →ₗ[R] A) : Prop :=
  (∀ a : A, H.leftTwist (P a) = P (H.leftTwist a)) ∧
    (∀ a : A, H.rightTwist (P a) = P (H.rightTwist a)) ∧
    ∀ a b : A, H.mul (P a) (P b) = P (H.mul (P a) b + H.mul a (P b) + w • H.mul a b)

/-- Definitional unfolding of `BiHomAlgebra.IsRotaBaxterOp`. -/
theorem isRotaBaxterOp_def (H : BiHomAlgebra R A) (w : R) (P : A →ₗ[R] A) :
    H.IsRotaBaxterOp w P =
      ((∀ a : A, H.leftTwist (P a) = P (H.leftTwist a)) ∧
        (∀ a : A, H.rightTwist (P a) = P (H.rightTwist a)) ∧
        ∀ a b : A, H.mul (P a) (P b) = P (H.mul (P a) b + H.mul a (P b) + w • H.mul a b)) :=
  (rfl)

/-- Characterization of `BiHomAlgebra.IsRotaBaxterOp`. -/
@[grind =] theorem isRotaBaxterOp_iff (H : BiHomAlgebra R A) (w : R) (P : A →ₗ[R] A) :
    H.IsRotaBaxterOp w P ↔
      (∀ a : A, H.leftTwist (P a) = P (H.leftTwist a)) ∧
        (∀ a : A, H.rightTwist (P a) = P (H.rightTwist a)) ∧
        ∀ a b : A, H.mul (P a) (P b) = P (H.mul (P a) b + H.mul a (P b) + w • H.mul a b) :=
  Iff.rfl

namespace IsRotaBaxterOp
variable {H : BiHomAlgebra R A} {w : R} {P : A →ₗ[R] A}
/-- A Rota–Baxter operator on `H` commutes with `H.leftTwist`. -/
theorem leftTwist_op (hP : H.IsRotaBaxterOp w P) (a : A) :
    H.leftTwist (P a) = P (H.leftTwist a) := hP.1 a

/-- A Rota–Baxter operator on `H` commutes with `H.rightTwist`. -/
theorem rightTwist_op (hP : H.IsRotaBaxterOp w P) (a : A) :
    H.rightTwist (P a) = P (H.rightTwist a) := hP.2.1 a

/-- The weighted Rota–Baxter identity on `H`. -/
theorem map_mul_map (hP : H.IsRotaBaxterOp w P) (a b : A) :
    H.mul (P a) (P b) = P (H.mul (P a) b + H.mul a (P b) + w • H.mul a b) := hP.2.2 a b

/-- The zero linear map is a Rota–Baxter operator of any weight `w` on `H`. -/
theorem zero (H : BiHomAlgebra R A) (w : R) : H.IsRotaBaxterOp w (0 : A →ₗ[R] A) :=
  ⟨fun _ ↦ by simp, fun _ ↦ by simp, fun _ _ ↦ by simp⟩

/-- Scaling a weight-`w` Rota–Baxter operator `P` by `c : R` gives weight `c * w`. -/
theorem smul (hP : H.IsRotaBaxterOp w P) (c : R) : H.IsRotaBaxterOp (c * w) (c • P) := by
  refine ⟨fun a ↦ ?_, fun a ↦ ?_, fun a b ↦ ?_⟩
  · simp only [LinearMap.smul_apply, map_smul, hP.leftTwist_op]
  · simp only [LinearMap.smul_apply, map_smul, hP.rightTwist_op]
  · simp only [LinearMap.smul_apply, map_smul]
    calc c • (c • H.mul (P a) (P b))
        = c • (c • P (H.mul (P a) b + H.mul a (P b) + w • H.mul a b)) := by
            rw [hP.map_mul_map a b]
      _ = c • P (c • (H.mul (P a) b + H.mul a (P b) + w • H.mul a b)) := by rw [← map_smul]
      _ = c • P (c • H.mul (P a) b + c • H.mul a (P b) + (c * w) • H.mul a b) := by
            congr 2; simp only [smul_add, smul_smul]

/-- Lifting a Rota–Baxter operator `P` on `H` to `H.yauTwist α' β' hcomm`. -/
theorem yauTwist (hP : H.IsRotaBaxterOp w P) (α' β' : BiHomAlgebraHom H H)
    (hcomm : ∀ x : A, α' (β' x) = β' (α' x))
    (hα' : ∀ x : A, α' (P x) = P (α' x)) (hβ' : ∀ x : A, β' (P x) = P (β' x)) :
    (H.yauTwist α' β' hcomm).IsRotaBaxterOp w P := by
  refine ⟨fun a ↦ ?_, fun a ↦ ?_, fun a b ↦ ?_⟩
  · simp only [yauTwist_leftTwist_apply, hα', hP.leftTwist_op]
  · simp only [yauTwist_rightTwist_apply, hβ', hP.rightTwist_op]
  · simp only [yauTwist_mul_apply, hα', hβ', hP.map_mul_map]
end IsRotaBaxterOp

/-- Characterization of weight-`0` Rota–Baxter operators on a BiHom-algebra. -/
@[grind =] theorem isRotaBaxterOp_zero_weight_iff (H : BiHomAlgebra R A) (P : A →ₗ[R] A) :
    H.IsRotaBaxterOp 0 P ↔
      (∀ a : A, H.leftTwist (P a) = P (H.leftTwist a)) ∧
        (∀ a : A, H.rightTwist (P a) = P (H.rightTwist a)) ∧
        ∀ a b : A, H.mul (P a) (P b) = P (H.mul (P a) b + H.mul a (P b)) := by
  simp only [isRotaBaxterOp_iff, zero_smul, add_zero]

end RotaBaxterOp

section OrdinaryNonUnital

variable {R : Type u} [CommRing R] {A : Type v} [NonUnitalRing A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A]

/-- On `BiHomAlgebra.ofNonUnitalAlg R A`, `BiHomAlgebra.IsRotaBaxterOp` coincides with
`IsRotaBaxterOperator`. -/
@[grind =] theorem isRotaBaxterOp_ofNonUnitalAlg_iff (w : R) (P : A →ₗ[R] A) :
    (ofNonUnitalAlg R A).IsRotaBaxterOp w P ↔ IsRotaBaxterOperator w P := by
  simp only [isRotaBaxterOp_iff, ofNonUnitalAlg_leftTwist, ofNonUnitalAlg_rightTwist,
    ofNonUnitalAlg_mul, isRotaBaxterOperator_iff, implies_true, true_and]

/-- Lifting an ordinary Rota–Baxter operator along `ofNonUnitalAlgTwist α' β' hcomm`. -/
theorem IsRotaBaxterOp.ofNonUnitalAlgTwist {w : R} {P : A →ₗ[R] A}
    (hP : IsRotaBaxterOperator w P) (α' β' : A →ₙₐ[R] A)
    (hcomm : ∀ x : A, α' (β' x) = β' (α' x))
    (hα' : ∀ x : A, α' (P x) = P (α' x)) (hβ' : ∀ x : A, β' (P x) = P (β' x)) :
    (ofNonUnitalAlgTwist α' β' hcomm).IsRotaBaxterOp w P :=
  ((isRotaBaxterOp_ofNonUnitalAlg_iff w P).mpr hP).yauTwist
    (endOfNonUnitalAlgHom α') (endOfNonUnitalAlgHom β') hcomm hα' hβ'

end OrdinaryNonUnital

/-! ### 2. Rota–Baxter BiHom-Systems and Induced BiHom-Dendriform Algebras -/

section RotaBaxterSystem

variable {R : Type u} [CommRing R] {A : Type v} [AddCommGroup A] [Module R A]

/-- A pair `(P, Q)` of `R`-linear maps on `A` is a *Rota–Baxter BiHom-system* on `H` if both
commute with `H.leftTwist` and `H.rightTwist` and satisfy
`H.mul (P a) (P b) = P (H.mul (P a) b + H.mul a (Q b))` and
`H.mul (Q a) (Q b) = Q (H.mul (P a) b + H.mul a (Q b))`. -/
def IsRotaBaxterSystem (H : BiHomAlgebra R A) (P Q : A →ₗ[R] A) : Prop :=
  (∀ a : A, H.leftTwist (P a) = P (H.leftTwist a)) ∧
    (∀ a : A, H.leftTwist (Q a) = Q (H.leftTwist a)) ∧
    (∀ a : A, H.rightTwist (P a) = P (H.rightTwist a)) ∧
    (∀ a : A, H.rightTwist (Q a) = Q (H.rightTwist a)) ∧
    (∀ a b : A, H.mul (P a) (P b) = P (H.mul (P a) b + H.mul a (Q b))) ∧
    ∀ a b : A, H.mul (Q a) (Q b) = Q (H.mul (P a) b + H.mul a (Q b))

/-- Definitional unfolding of `BiHomAlgebra.IsRotaBaxterSystem`. -/
theorem isRotaBaxterSystem_def (H : BiHomAlgebra R A) (P Q : A →ₗ[R] A) :
    H.IsRotaBaxterSystem P Q =
      ((∀ a : A, H.leftTwist (P a) = P (H.leftTwist a)) ∧
        (∀ a : A, H.leftTwist (Q a) = Q (H.leftTwist a)) ∧
        (∀ a : A, H.rightTwist (P a) = P (H.rightTwist a)) ∧
        (∀ a : A, H.rightTwist (Q a) = Q (H.rightTwist a)) ∧
        (∀ a b : A, H.mul (P a) (P b) = P (H.mul (P a) b + H.mul a (Q b))) ∧
        ∀ a b : A, H.mul (Q a) (Q b) = Q (H.mul (P a) b + H.mul a (Q b))) :=
  (rfl)

/-- Characterization of `BiHomAlgebra.IsRotaBaxterSystem`. -/
@[grind =] theorem isRotaBaxterSystem_iff (H : BiHomAlgebra R A) (P Q : A →ₗ[R] A) :
    H.IsRotaBaxterSystem P Q ↔
      (∀ a : A, H.leftTwist (P a) = P (H.leftTwist a)) ∧
        (∀ a : A, H.leftTwist (Q a) = Q (H.leftTwist a)) ∧
        (∀ a : A, H.rightTwist (P a) = P (H.rightTwist a)) ∧
        (∀ a : A, H.rightTwist (Q a) = Q (H.rightTwist a)) ∧
        (∀ a b : A, H.mul (P a) (P b) = P (H.mul (P a) b + H.mul a (Q b))) ∧
        ∀ a b : A, H.mul (Q a) (Q b) = Q (H.mul (P a) b + H.mul a (Q b)) :=
  Iff.rfl

namespace IsRotaBaxterSystem
variable {H : BiHomAlgebra R A} {P Q : A →ₗ[R] A}
/-- The first operator of a Rota–Baxter BiHom-system commutes with `H.leftTwist`. -/
theorem leftTwist_fst (hPQ : H.IsRotaBaxterSystem P Q) (a : A) :
    H.leftTwist (P a) = P (H.leftTwist a) := hPQ.1 a

/-- The second operator of a Rota–Baxter BiHom-system commutes with `H.leftTwist`. -/
theorem leftTwist_snd (hPQ : H.IsRotaBaxterSystem P Q) (a : A) :
    H.leftTwist (Q a) = Q (H.leftTwist a) := hPQ.2.1 a

/-- The first operator of a Rota–Baxter BiHom-system commutes with `H.rightTwist`. -/
theorem rightTwist_fst (hPQ : H.IsRotaBaxterSystem P Q) (a : A) :
    H.rightTwist (P a) = P (H.rightTwist a) := hPQ.2.2.1 a

/-- The second operator of a Rota–Baxter BiHom-system commutes with `H.rightTwist`. -/
theorem rightTwist_snd (hPQ : H.IsRotaBaxterSystem P Q) (a : A) :
    H.rightTwist (Q a) = Q (H.rightTwist a) := hPQ.2.2.2.1 a

/-- First product identity of a Rota–Baxter BiHom-system. -/
theorem map_fst_mul (hPQ : H.IsRotaBaxterSystem P Q) (a b : A) :
    H.mul (P a) (P b) = P (H.mul (P a) b + H.mul a (Q b)) := hPQ.2.2.2.2.1 a b

/-- Second product identity of a Rota–Baxter BiHom-system. -/
theorem map_snd_mul (hPQ : H.IsRotaBaxterSystem P Q) (a b : A) :
    H.mul (Q a) (Q b) = Q (H.mul (P a) b + H.mul a (Q b)) := hPQ.2.2.2.2.2 a b

/-- The pair `(0, 0)` is a Rota–Baxter BiHom-system on `H`. -/
theorem zero (H : BiHomAlgebra R A) :
    H.IsRotaBaxterSystem (0 : A →ₗ[R] A) (0 : A →ₗ[R] A) :=
  ⟨fun _ ↦ by simp, fun _ ↦ by simp, fun _ ↦ by simp, fun _ ↦ by simp,
   fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩

/-- Scaling both operators of a Rota–Baxter BiHom-system by `c : R`. -/
theorem smul (hPQ : H.IsRotaBaxterSystem P Q) (c : R) :
    H.IsRotaBaxterSystem (c • P) (c • Q) := by
  refine ⟨fun a ↦ ?_, fun a ↦ ?_, fun a ↦ ?_, fun a ↦ ?_, fun a b ↦ ?_, fun a b ↦ ?_⟩
  · simp only [LinearMap.smul_apply, map_smul, hPQ.leftTwist_fst]
  · simp only [LinearMap.smul_apply, map_smul, hPQ.leftTwist_snd]
  · simp only [LinearMap.smul_apply, map_smul, hPQ.rightTwist_fst]
  · simp only [LinearMap.smul_apply, map_smul, hPQ.rightTwist_snd]
  · simp only [LinearMap.smul_apply, map_smul, ← smul_add, hPQ.map_fst_mul a b]
  · simp only [LinearMap.smul_apply, map_smul, ← smul_add, hPQ.map_snd_mul a b]
end IsRotaBaxterSystem

/-- A Rota–Baxter operator `P` of weight `w` induces the Rota–Baxter BiHom-system
`(P, P + w • id)`. -/
theorem IsRotaBaxterOp.isRotaBaxterSystem_add_smul {H : BiHomAlgebra R A} {w : R} {P : A →ₗ[R] A}
    (hP : H.IsRotaBaxterOp w P) : H.IsRotaBaxterSystem P (P + w • LinearMap.id) := by
  refine ⟨hP.leftTwist_op, fun a ↦ ?_, hP.rightTwist_op, fun a ↦ ?_, fun a b ↦ ?_, fun a b ↦ ?_⟩
  · simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, map_add, map_smul,
      hP.leftTwist_op]
  · simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, map_add, map_smul,
      hP.rightTwist_op]
  · simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, map_add, map_smul,
      ← add_assoc, hP.map_mul_map a b]
  · simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, map_add, map_smul,
      hP.map_mul_map a b, smul_add, smul_smul]
    abel

/-- A Rota–Baxter operator `P` of weight `w` induces the Rota–Baxter BiHom-system
`(P + w • id, P)`. -/
theorem IsRotaBaxterOp.isRotaBaxterSystem_add_smul_left {H : BiHomAlgebra R A} {w : R}
    {P : A →ₗ[R] A} (hP : H.IsRotaBaxterOp w P) :
    H.IsRotaBaxterSystem (P + w • LinearMap.id) P := by
  refine ⟨fun a ↦ ?_, hP.leftTwist_op, fun a ↦ ?_, hP.rightTwist_op, fun a b ↦ ?_, fun a b ↦ ?_⟩
  · simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, map_add, map_smul,
      hP.leftTwist_op]
  · simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, map_add, map_smul,
      hP.rightTwist_op]
  · simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, map_add, map_smul,
      hP.map_mul_map a b, smul_add, smul_smul]
    abel
  · simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, map_add, map_smul,
      hP.map_mul_map a b]
    abel

/-- A weight-`0` Rota–Baxter operator `P` gives the diagonal Rota–Baxter BiHom-system `(P, P)`. -/
theorem IsRotaBaxterOp.isRotaBaxterSystem_self {H : BiHomAlgebra R A} {P : A →ₗ[R] A}
    (hP : H.IsRotaBaxterOp 0 P) : H.IsRotaBaxterSystem P P := by
  simpa only [zero_smul, add_zero] using hP.isRotaBaxterSystem_add_smul

namespace IsRotaBaxterSystem
variable {H : BiHomAlgebra R A} {P Q : A →ₗ[R] A}

/-- The `BiHomDendriformAlgebra` carrier induced by a Rota–Baxter BiHom-system `(P, Q)` on `H`,
with `x ≺ y = H.mul x (Q y)` and `x ≻ y = H.mul (P x) y`. -/
def dendriformAlgebra (_hPQ : H.IsRotaBaxterSystem P Q) : BiHomDendriformAlgebra R A where
  toBiHomModule := H.toBiHomModule
  prec := (H.mul.flip.comp Q).flip
  succ := H.mul.comp P

/-- Definitional unfolding of `BiHomAlgebra.IsRotaBaxterSystem.dendriformAlgebra`. -/
theorem dendriformAlgebra_def (hPQ : H.IsRotaBaxterSystem P Q) : hPQ.dendriformAlgebra =
    { toBiHomModule := H.toBiHomModule, prec := (H.mul.flip.comp Q).flip
      succ := H.mul.comp P } := (rfl)

/-- Evaluation of `leftTwist` on `hPQ.dendriformAlgebra`. -/
@[simp, grind =] theorem dendriformAlgebra_leftTwist_apply (hPQ : H.IsRotaBaxterSystem P Q)
    (x : A) : hPQ.dendriformAlgebra.leftTwist x = H.leftTwist x := (rfl)

/-- Evaluation of `rightTwist` on `hPQ.dendriformAlgebra`. -/
@[simp, grind =] theorem dendriformAlgebra_rightTwist_apply (hPQ : H.IsRotaBaxterSystem P Q)
    (x : A) : hPQ.dendriformAlgebra.rightTwist x = H.rightTwist x := (rfl)

/-- Evaluation of `prec` on `hPQ.dendriformAlgebra`. -/
@[simp, grind =] theorem dendriformAlgebra_prec_apply (hPQ : H.IsRotaBaxterSystem P Q)
    (x y : A) : hPQ.dendriformAlgebra.prec x y = H.mul x (Q y) := (rfl)

/-- Evaluation of `succ` on `hPQ.dendriformAlgebra`. -/
@[simp, grind =] theorem dendriformAlgebra_succ_apply (hPQ : H.IsRotaBaxterSystem P Q)
    (x y : A) : hPQ.dendriformAlgebra.succ x y = H.mul (P x) y := (rfl)

/-- Evaluation of `totalMul` on `hPQ.dendriformAlgebra`. -/
@[grind =] theorem dendriformAlgebra_totalMul_apply (hPQ : H.IsRotaBaxterSystem P Q)
    (x y : A) : hPQ.dendriformAlgebra.totalMul x y = H.mul x (Q y) + H.mul (P x) y := by
  rw [BiHomDendriformAlgebra.totalMul_apply, dendriformAlgebra_prec_apply,
    dendriformAlgebra_succ_apply]

/-- `hPQ.dendriformAlgebra` is multiplicative whenever `H` is multiplicative. -/
instance instIsMultiplicativeDendriformAlgebra [H.IsMultiplicative]
    (hPQ : H.IsRotaBaxterSystem P Q) : hPQ.dendriformAlgebra.IsMultiplicative where
  map_prec_left x y := by
    simp only [dendriformAlgebra_leftTwist_apply, dendriformAlgebra_prec_apply,
      IsMultiplicative.leftTwist_mul, hPQ.leftTwist_snd]
  map_prec_right x y := by
    simp only [dendriformAlgebra_rightTwist_apply, dendriformAlgebra_prec_apply,
      IsMultiplicative.rightTwist_mul, hPQ.rightTwist_snd]
  map_succ_left x y := by
    simp only [dendriformAlgebra_leftTwist_apply, dendriformAlgebra_succ_apply,
      IsMultiplicative.leftTwist_mul, hPQ.leftTwist_fst]
  map_succ_right x y := by
    simp only [dendriformAlgebra_rightTwist_apply, dendriformAlgebra_succ_apply,
      IsMultiplicative.rightTwist_mul, hPQ.rightTwist_fst]

/-- `hPQ.dendriformAlgebra` is regular whenever `H` is regular. -/
instance instIsRegularDendriformAlgebra [hr : H.IsRegular] (hPQ : H.IsRotaBaxterSystem P Q) :
    hPQ.dendriformAlgebra.IsRegular where
  toIsMultiplicative := instIsMultiplicativeDendriformAlgebra hPQ
  bijective_leftTwist := hr.bijective_leftTwist
  bijective_rightTwist := hr.bijective_rightTwist

/-- `hPQ.dendriformAlgebra` satisfies `IsBiHomDendriform` when `H` is BiHom-associative. -/
instance instIsBiHomDendriformDendriformAlgebra [H.IsBiHomAssociative]
    (hPQ : H.IsRotaBaxterSystem P Q) : hPQ.dendriformAlgebra.IsBiHomDendriform where
  prec_prec x y z := by
    simp only [dendriformAlgebra_prec_apply, dendriformAlgebra_rightTwist_apply,
      dendriformAlgebra_leftTwist_apply, dendriformAlgebra_succ_apply]
    rw [← hPQ.rightTwist_snd z, IsBiHomAssociative.mul_mul_rightTwist, hPQ.map_snd_mul y z,
      add_comm (H.mul (P y) z) (H.mul y (Q z)), map_add, map_add]
  prec_succ x y z := by
    simp only [dendriformAlgebra_prec_apply, dendriformAlgebra_succ_apply,
      dendriformAlgebra_rightTwist_apply, dendriformAlgebra_leftTwist_apply]
    rw [← hPQ.rightTwist_snd z, IsBiHomAssociative.mul_mul_rightTwist, hPQ.leftTwist_fst x]
  succ_succ x y z := by
    simp only [dendriformAlgebra_succ_apply, dendriformAlgebra_leftTwist_apply,
      dendriformAlgebra_prec_apply, dendriformAlgebra_rightTwist_apply]
    rw [← hPQ.leftTwist_fst x, ← IsBiHomAssociative.mul_mul_rightTwist, hPQ.map_fst_mul x y,
      add_comm (H.mul (P x) y) (H.mul x (Q y)), map_add, map_add, LinearMap.add_apply]

/-- `P` intertwines the total multiplication of `hPQ.dendriformAlgebra` with `H.mul`. -/
theorem map_totalMul_fst (hPQ : H.IsRotaBaxterSystem P Q) (x y : A) :
    P (hPQ.dendriformAlgebra.totalMul x y) = H.mul (P x) (P y) := by
  rw [dendriformAlgebra_totalMul_apply, add_comm, ← hPQ.map_fst_mul]

/-- `Q` intertwines the total multiplication of `hPQ.dendriformAlgebra` with `H.mul`. -/
theorem map_totalMul_snd (hPQ : H.IsRotaBaxterSystem P Q) (x y : A) :
    Q (hPQ.dendriformAlgebra.totalMul x y) = H.mul (Q x) (Q y) := by
  rw [dendriformAlgebra_totalMul_apply, add_comm, ← hPQ.map_snd_mul]

end IsRotaBaxterSystem

namespace IsRotaBaxterOp
variable {H : BiHomAlgebra R A} {w : R} {P : A →ₗ[R] A}

/-- Right-folded `BiHomDendriformAlgebra` induced by `P` of weight `w` via `(P + w • id, P)`:
`x ≺ y = H.mul x (P y)` and `x ≻ y = H.mul (P x) y + w • H.mul x y`. -/
@[nolint defsWithUnderscore]
def dendriformAlgebra_right (hP : H.IsRotaBaxterOp w P) : BiHomDendriformAlgebra R A :=
  hP.isRotaBaxterSystem_add_smul_left.dendriformAlgebra

/-- Definitional unfolding of `IsRotaBaxterOp.dendriformAlgebra_right`. -/
theorem dendriformAlgebra_right_def (hP : H.IsRotaBaxterOp w P) :
    hP.dendriformAlgebra_right = hP.isRotaBaxterSystem_add_smul_left.dendriformAlgebra := (rfl)

/-- Evaluation of `leftTwist` on `hP.dendriformAlgebra_right`. -/
@[simp, grind =] theorem dendriformAlgebra_right_leftTwist_apply (hP : H.IsRotaBaxterOp w P)
    (x : A) : hP.dendriformAlgebra_right.leftTwist x = H.leftTwist x := (rfl)

/-- Evaluation of `rightTwist` on `hP.dendriformAlgebra_right`. -/
@[simp, grind =] theorem dendriformAlgebra_right_rightTwist_apply (hP : H.IsRotaBaxterOp w P)
    (x : A) : hP.dendriformAlgebra_right.rightTwist x = H.rightTwist x := (rfl)

/-- Evaluation of `prec` on `hP.dendriformAlgebra_right`. -/
@[simp, grind =] theorem dendriformAlgebra_right_prec_apply (hP : H.IsRotaBaxterOp w P)
    (x y : A) : hP.dendriformAlgebra_right.prec x y = H.mul x (P y) := (rfl)

/-- Evaluation of `succ` on `hP.dendriformAlgebra_right`. -/
@[simp, grind =] theorem dendriformAlgebra_right_succ_apply (hP : H.IsRotaBaxterOp w P)
    (x y : A) : hP.dendriformAlgebra_right.succ x y = H.mul (P x) y + w • H.mul x y := by
  rw [dendriformAlgebra_right_def, IsRotaBaxterSystem.dendriformAlgebra_succ_apply]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, map_add, map_smul]

/-- Evaluation of `totalMul` on `hP.dendriformAlgebra_right`. -/
@[grind =] theorem dendriformAlgebra_right_totalMul_apply (hP : H.IsRotaBaxterOp w P)
    (x y : A) :
    hP.dendriformAlgebra_right.totalMul x y = H.mul x (P y) + H.mul (P x) y + w • H.mul x y := by
  rw [BiHomDendriformAlgebra.totalMul_apply, dendriformAlgebra_right_prec_apply,
    dendriformAlgebra_right_succ_apply, add_assoc]

/-- `hP.dendriformAlgebra_right` is multiplicative whenever `H` is multiplicative. -/
instance instIsMultiplicativeDendriformAlgebra_right [H.IsMultiplicative]
    (hP : H.IsRotaBaxterOp w P) : hP.dendriformAlgebra_right.IsMultiplicative :=
  IsRotaBaxterSystem.instIsMultiplicativeDendriformAlgebra hP.isRotaBaxterSystem_add_smul_left

/-- `hP.dendriformAlgebra_right` satisfies `IsBiHomDendriform` when `H` is BiHom-associative. -/
instance instIsBiHomDendriformDendriformAlgebra_right [H.IsBiHomAssociative]
    (hP : H.IsRotaBaxterOp w P) : hP.dendriformAlgebra_right.IsBiHomDendriform :=
  IsRotaBaxterSystem.instIsBiHomDendriformDendriformAlgebra hP.isRotaBaxterSystem_add_smul_left

/-- Double Rota–Baxter law on `hP.dendriformAlgebra_right.toBiHomAlgebra`. -/
theorem isRotaBaxterOp_dendriformAlgebra_right (hP : H.IsRotaBaxterOp w P) :
    hP.dendriformAlgebra_right.toBiHomAlgebra.IsRotaBaxterOp w P := by
  rw [isRotaBaxterOp_iff]
  refine ⟨fun a ↦ ?_, fun a ↦ ?_, fun a b ↦ ?_⟩
  · simp only [BiHomDendriformAlgebra.toBiHomAlgebra_leftTwist_apply,
      dendriformAlgebra_right_leftTwist_apply, hP.leftTwist_op]
  · simp only [BiHomDendriformAlgebra.toBiHomAlgebra_rightTwist_apply,
      dendriformAlgebra_right_rightTwist_apply, hP.rightTwist_op]
  · simp only [BiHomDendriformAlgebra.toBiHomAlgebra_mul_apply,
      dendriformAlgebra_right_totalMul_apply]
    have hmap (x y : A) :
        P (H.mul x (P y) + H.mul (P x) y + w • H.mul x y) = H.mul (P x) (P y) := by
      rw [add_comm (H.mul x (P y)) (H.mul (P x) y), ← hP.map_mul_map x y]
    rw [map_add, map_add, map_smul, hmap (P a) b, hmap a (P b), hmap a b,
      add_comm (H.mul (P a) _)]

/-- Left-folded `BiHomDendriformAlgebra` induced by `P` of weight `w` via `(P, P + w • id)`:
`x ≺ y = H.mul x (P y) + w • H.mul x y` and `x ≻ y = H.mul (P x) y`. -/
@[nolint defsWithUnderscore]
def dendriformAlgebra_left (hP : H.IsRotaBaxterOp w P) : BiHomDendriformAlgebra R A :=
  hP.isRotaBaxterSystem_add_smul.dendriformAlgebra

/-- Definitional unfolding of `IsRotaBaxterOp.dendriformAlgebra_left`. -/
theorem dendriformAlgebra_left_def (hP : H.IsRotaBaxterOp w P) :
    hP.dendriformAlgebra_left = hP.isRotaBaxterSystem_add_smul.dendriformAlgebra := (rfl)

/-- Evaluation of `leftTwist` on `hP.dendriformAlgebra_left`. -/
@[simp, grind =] theorem dendriformAlgebra_left_leftTwist_apply (hP : H.IsRotaBaxterOp w P)
    (x : A) : hP.dendriformAlgebra_left.leftTwist x = H.leftTwist x := (rfl)

/-- Evaluation of `rightTwist` on `hP.dendriformAlgebra_left`. -/
@[simp, grind =] theorem dendriformAlgebra_left_rightTwist_apply (hP : H.IsRotaBaxterOp w P)
    (x : A) : hP.dendriformAlgebra_left.rightTwist x = H.rightTwist x := (rfl)

/-- Evaluation of `prec` on `hP.dendriformAlgebra_left`. -/
@[simp, grind =] theorem dendriformAlgebra_left_prec_apply (hP : H.IsRotaBaxterOp w P)
    (x y : A) : hP.dendriformAlgebra_left.prec x y = H.mul x (P y) + w • H.mul x y := by
  rw [dendriformAlgebra_left_def, IsRotaBaxterSystem.dendriformAlgebra_prec_apply]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, map_add, map_smul]

/-- Evaluation of `succ` on `hP.dendriformAlgebra_left`. -/
@[simp, grind =] theorem dendriformAlgebra_left_succ_apply (hP : H.IsRotaBaxterOp w P)
    (x y : A) : hP.dendriformAlgebra_left.succ x y = H.mul (P x) y := (rfl)

/-- Evaluation of `totalMul` on `hP.dendriformAlgebra_left`. -/
@[grind =] theorem dendriformAlgebra_left_totalMul_apply (hP : H.IsRotaBaxterOp w P)
    (x y : A) :
    hP.dendriformAlgebra_left.totalMul x y = H.mul x (P y) + H.mul (P x) y + w • H.mul x y := by
  rw [BiHomDendriformAlgebra.totalMul_apply, dendriformAlgebra_left_prec_apply,
    dendriformAlgebra_left_succ_apply]
  abel

/-- `hP.dendriformAlgebra_left` is multiplicative whenever `H` is multiplicative. -/
instance instIsMultiplicativeDendriformAlgebra_left [H.IsMultiplicative]
    (hP : H.IsRotaBaxterOp w P) : hP.dendriformAlgebra_left.IsMultiplicative :=
  IsRotaBaxterSystem.instIsMultiplicativeDendriformAlgebra hP.isRotaBaxterSystem_add_smul

/-- `hP.dendriformAlgebra_left` satisfies `IsBiHomDendriform` when `H` is BiHom-associative. -/
instance instIsBiHomDendriformDendriformAlgebra_left [H.IsBiHomAssociative]
    (hP : H.IsRotaBaxterOp w P) : hP.dendriformAlgebra_left.IsBiHomDendriform :=
  IsRotaBaxterSystem.instIsBiHomDendriformDendriformAlgebra hP.isRotaBaxterSystem_add_smul

/-- Double Rota–Baxter law on `hP.dendriformAlgebra_left.toBiHomAlgebra`. -/
theorem isRotaBaxterOp_dendriformAlgebra_left (hP : H.IsRotaBaxterOp w P) :
    hP.dendriformAlgebra_left.toBiHomAlgebra.IsRotaBaxterOp w P := by
  rw [isRotaBaxterOp_iff]
  refine ⟨fun a ↦ ?_, fun a ↦ ?_, fun a b ↦ ?_⟩
  · simp only [BiHomDendriformAlgebra.toBiHomAlgebra_leftTwist_apply,
      dendriformAlgebra_left_leftTwist_apply, hP.leftTwist_op]
  · simp only [BiHomDendriformAlgebra.toBiHomAlgebra_rightTwist_apply,
      dendriformAlgebra_left_rightTwist_apply, hP.rightTwist_op]
  · simp only [BiHomDendriformAlgebra.toBiHomAlgebra_mul_apply,
      dendriformAlgebra_left_totalMul_apply]
    have hmap (x y : A) :
        P (H.mul x (P y) + H.mul (P x) y + w • H.mul x y) = H.mul (P x) (P y) := by
      rw [add_comm (H.mul x (P y)) (H.mul (P x) y), ← hP.map_mul_map x y]
    rw [map_add, map_add, map_smul, hmap (P a) b, hmap a (P b), hmap a b,
      add_comm (H.mul (P a) _)]

end IsRotaBaxterOp

end RotaBaxterSystem

/-! ### 3. Rota–Baxter BiHom-Paired Operators on BiHom-Modules -/

section RotaBaxterPairedOp

variable {R : Type u} [CommRing R] {A : Type v} [AddCommGroup A] [Module R A]
  {M : Type w} [AddCommGroup M] [Module R M]

/-- A pair `(P, T)` on `A` and `M` is a *Rota–Baxter BiHom-paired operator of weight `w`* with
respect to `B : BimoduleAction H V` if `T` commutes with `V`'s twists, `P` commutes with `H`'s
twists, and `B.left.act (P a) (T m) = T (B.left.act (P a) m) + T (B.left.act a (T m)) +
w • T (B.left.act a m)`. -/
def IsRotaBaxterPairedOp {H : BiHomAlgebra R A} {V : BiHomModule R M}
    (B : BimoduleAction H V) (w : R) (P : A →ₗ[R] A) (T : M →ₗ[R] M) : Prop :=
  (∀ m : M, V.leftTwist (T m) = T (V.leftTwist m)) ∧
    (∀ m : M, V.rightTwist (T m) = T (V.rightTwist m)) ∧
    (∀ a : A, H.leftTwist (P a) = P (H.leftTwist a)) ∧
    (∀ a : A, H.rightTwist (P a) = P (H.rightTwist a)) ∧
    ∀ (a : A) (m : M), B.left.act (P a) (T m) =
      T (B.left.act (P a) m) + T (B.left.act a (T m)) + w • T (B.left.act a m)

/-- Definitional unfolding of `BiHomAlgebra.IsRotaBaxterPairedOp`. -/
theorem isRotaBaxterPairedOp_def {H : BiHomAlgebra R A} {V : BiHomModule R M}
    (B : BimoduleAction H V) (w : R) (P : A →ₗ[R] A) (T : M →ₗ[R] M) :
    IsRotaBaxterPairedOp B w P T =
      ((∀ m : M, V.leftTwist (T m) = T (V.leftTwist m)) ∧
        (∀ m : M, V.rightTwist (T m) = T (V.rightTwist m)) ∧
        (∀ a : A, H.leftTwist (P a) = P (H.leftTwist a)) ∧
        (∀ a : A, H.rightTwist (P a) = P (H.rightTwist a)) ∧
        ∀ (a : A) (m : M), B.left.act (P a) (T m) =
          T (B.left.act (P a) m) + T (B.left.act a (T m)) + w • T (B.left.act a m)) :=
  (rfl)

/-- Characterization of `BiHomAlgebra.IsRotaBaxterPairedOp`. -/
@[grind =] theorem isRotaBaxterPairedOp_iff {H : BiHomAlgebra R A} {V : BiHomModule R M}
    (B : BimoduleAction H V) (w : R) (P : A →ₗ[R] A) (T : M →ₗ[R] M) :
    IsRotaBaxterPairedOp B w P T ↔
      (∀ m : M, V.leftTwist (T m) = T (V.leftTwist m)) ∧
        (∀ m : M, V.rightTwist (T m) = T (V.rightTwist m)) ∧
        (∀ a : A, H.leftTwist (P a) = P (H.leftTwist a)) ∧
        (∀ a : A, H.rightTwist (P a) = P (H.rightTwist a)) ∧
        ∀ (a : A) (m : M), B.left.act (P a) (T m) =
          T (B.left.act (P a) m) + T (B.left.act a (T m)) + w • T (B.left.act a m) :=
  Iff.rfl

namespace IsRotaBaxterPairedOp
variable {H : BiHomAlgebra R A} {V : BiHomModule R M} {B : BimoduleAction H V}
  {w : R} {P : A →ₗ[R] A} {T : M →ₗ[R] M}
/-- `T` commutes with `V.leftTwist`. -/
theorem leftTwist_mod (hPT : IsRotaBaxterPairedOp B w P T) (m : M) :
    V.leftTwist (T m) = T (V.leftTwist m) := hPT.1 m

/-- `T` commutes with `V.rightTwist`. -/
theorem rightTwist_mod (hPT : IsRotaBaxterPairedOp B w P T) (m : M) :
    V.rightTwist (T m) = T (V.rightTwist m) := hPT.2.1 m

/-- `P` commutes with `H.leftTwist`. -/
theorem leftTwist_alg (hPT : IsRotaBaxterPairedOp B w P T) (a : A) :
    H.leftTwist (P a) = P (H.leftTwist a) := hPT.2.2.1 a

/-- `P` commutes with `H.rightTwist`. -/
theorem rightTwist_alg (hPT : IsRotaBaxterPairedOp B w P T) (a : A) :
    H.rightTwist (P a) = P (H.rightTwist a) := hPT.2.2.2.1 a

/-- The paired Rota–Baxter left-action identity on `(P, T)`. -/
theorem act_map (hPT : IsRotaBaxterPairedOp B w P T) (a : A) (m : M) :
    B.left.act (P a) (T m) =
      T (B.left.act (P a) m) + T (B.left.act a (T m)) + w • T (B.left.act a m) :=
  hPT.2.2.2.2 a m

/-- The zero pair `(0, 0)` is a Rota–Baxter BiHom-paired operator of any weight `w`. -/
theorem zero (B : BimoduleAction H V) (w : R) :
    IsRotaBaxterPairedOp B w (0 : A →ₗ[R] A) (0 : M →ₗ[R] M) :=
  ⟨fun _ ↦ by simp, fun _ ↦ by simp, fun _ ↦ by simp, fun _ ↦ by simp, fun _ _ ↦ by simp⟩

/-- Scaling `(P, T)` by `c : R` yields weight `c * w`. -/
theorem smul (hPT : IsRotaBaxterPairedOp B w P T) (c : R) :
    IsRotaBaxterPairedOp B (c * w) (c • P) (c • T) := by
  refine ⟨fun m ↦ ?_, fun m ↦ ?_, fun a ↦ ?_, fun a ↦ ?_, fun a m ↦ ?_⟩
  · simp only [LinearMap.smul_apply, map_smul, hPT.leftTwist_mod]
  · simp only [LinearMap.smul_apply, map_smul, hPT.rightTwist_mod]
  · simp only [LinearMap.smul_apply, map_smul, hPT.leftTwist_alg]
  · simp only [LinearMap.smul_apply, map_smul, hPT.rightTwist_alg]
  · simp only [LinearMap.smul_apply, map_smul, hPT.act_map, smul_add, smul_smul]
    rw [mul_comm (c * w) c]
end IsRotaBaxterPairedOp

private theorem regularBimodule_left_act (H : BiHomAlgebra R A) (a b : A) :
    H.regularBimodule.left.act a b = H.mul a b := rfl

/-- On `H.regularBimodule`, `(P, P)` satisfies `IsRotaBaxterPairedOp` iff `P` satisfies
`H.IsRotaBaxterOp w P`. -/
@[grind =] theorem isRotaBaxterPairedOp_regular_iff (H : BiHomAlgebra R A) (w : R)
    (P : A →ₗ[R] A) : IsRotaBaxterPairedOp H.regularBimodule w P P ↔ H.IsRotaBaxterOp w P := by
  simp only [isRotaBaxterPairedOp_iff, isRotaBaxterOp_iff, regularBimodule_left_act, map_add,
    map_smul]
  tauto

/-- Every weight-`w` Rota–Baxter operator `P` on `H` yields `IsRotaBaxterPairedOp` for `(P, P)`
on `H.regularBimodule`. -/
theorem IsRotaBaxterPairedOp.regular {H : BiHomAlgebra R A} {w : R} {P : A →ₗ[R] A}
    (hP : H.IsRotaBaxterOp w P) : IsRotaBaxterPairedOp H.regularBimodule w P P :=
  (isRotaBaxterPairedOp_regular_iff H w P).mpr hP

private theorem splitNullExt_leftTwist_apply {H : BiHomAlgebra R A} {V : BiHomModule R M}
    (B : BimoduleAction H V) (x : A × M) :
    (splitNullExt B).leftTwist x = (H.leftTwist x.1, V.leftTwist x.2) := rfl

private theorem splitNullExt_rightTwist_apply {H : BiHomAlgebra R A} {V : BiHomModule R M}
    (B : BimoduleAction H V) (x : A × M) :
    (splitNullExt B).rightTwist x = (H.rightTwist x.1, V.rightTwist x.2) := rfl

private theorem splitNullExt_mul_apply {H : BiHomAlgebra R A} {V : BiHomModule R M}
    (B : BimoduleAction H V) (x y : A × M) :
    (splitNullExt B).mul x y = (H.mul x.1 y.1, B.left.act x.1 y.2 + B.right.act x.2 y.1) := rfl

/-- On `splitNullExt B` for a pure-left action (`B.right.act = 0`), `P.prodMap T` is a weight-`w`
Rota–Baxter operator iff `H.IsRotaBaxterOp w P` and `IsRotaBaxterPairedOp B w P T`. -/
theorem isRotaBaxterOp_splitNullExt_prodMap_iff {H : BiHomAlgebra R A} {V : BiHomModule R M}
    {B : BimoduleAction H V} (hright : ∀ (m : M) (a : A), B.right.act m a = 0)
    (w : R) (P : A →ₗ[R] A) (T : M →ₗ[R] M) :
    (splitNullExt B).IsRotaBaxterOp w (P.prodMap T) ↔
      H.IsRotaBaxterOp w P ∧ IsRotaBaxterPairedOp B w P T := by
  constructor
  · intro h
    refine ⟨⟨fun a ↦ ?_, fun a ↦ ?_, fun a b ↦ ?_⟩,
      ⟨fun m ↦ ?_, fun m ↦ ?_, fun a ↦ ?_, fun a ↦ ?_, fun a m ↦ ?_⟩⟩
    · exact congrArg Prod.fst (h.leftTwist_op (a, 0))
    · exact congrArg Prod.fst (h.rightTwist_op (a, 0))
    · exact congrArg Prod.fst (h.map_mul_map (a, 0) (b, 0))
    · exact congrArg Prod.snd (h.leftTwist_op (0, m))
    · exact congrArg Prod.snd (h.rightTwist_op (0, m))
    · exact congrArg Prod.fst (h.leftTwist_op (a, 0))
    · exact congrArg Prod.fst (h.rightTwist_op (a, 0))
    · have h2 := congrArg Prod.snd (h.map_mul_map (a, 0) (0, m))
      simpa [splitNullExt_mul_apply, hright, map_add, map_smul] using h2
  · rintro ⟨hP, hPT⟩
    refine ⟨fun x ↦ ?_, fun x ↦ ?_, fun x y ↦ ?_⟩
    · simp only [LinearMap.prodMap_apply, splitNullExt_leftTwist_apply, hP.leftTwist_op,
        hPT.leftTwist_mod]
    · simp only [LinearMap.prodMap_apply, splitNullExt_rightTwist_apply, hP.rightTwist_op,
        hPT.rightTwist_mod]
    · ext
      · simp only [splitNullExt_mul_apply, LinearMap.prodMap_apply, Prod.fst_add, Prod.smul_fst,
          hP.map_mul_map]
      · simp only [splitNullExt_mul_apply, LinearMap.prodMap_apply, hright, add_zero,
          Prod.snd_add, Prod.smul_snd, map_add, map_smul]
        exact hPT.act_map x.1 y.2

end RotaBaxterPairedOp

/-! ### 4. Concrete Nontrivial Witnesses on `ℤ × ℤ` -/

namespace Examples

/-- Nontrivial regular BiHom-associative algebra on `ℤ × ℤ` from `signIdTwist.toBiHomAlgebra`,
with `leftTwist (x₁, x₂) = (x₁, -x₂)`, `rightTwist = id`, and
`mul (x₁, x₂) (y₁, y₂) = (x₁ y₁, x₁ y₂ - x₂ y₁)`. -/
def signDualAlg : BiHomAlgebra ℤ (ℤ × ℤ) :=
  BiHomDendriformAlgebra.Examples.signIdTwist.toBiHomAlgebra

/-- Definitional unfolding of `BiHomAlgebra.Examples.signDualAlg`. -/
theorem signDualAlg_def :
    signDualAlg = BiHomDendriformAlgebra.Examples.signIdTwist.toBiHomAlgebra := (rfl)

/-- Evaluation of `leftTwist` on `signDualAlg`. -/
@[simp, grind =] theorem signDualAlg_leftTwist_apply (x : ℤ × ℤ) :
    signDualAlg.leftTwist x = (x.1, -x.2) := by
  rw [signDualAlg_def, BiHomDendriformAlgebra.toBiHomAlgebra_leftTwist_apply,
    BiHomDendriformAlgebra.Examples.signIdTwist_leftTwist_apply]

/-- Evaluation of `rightTwist` on `signDualAlg`. -/
@[simp, grind =] theorem signDualAlg_rightTwist_apply (x : ℤ × ℤ) :
    signDualAlg.rightTwist x = x := by
  rw [signDualAlg_def, BiHomDendriformAlgebra.toBiHomAlgebra_rightTwist_apply,
    BiHomDendriformAlgebra.Examples.signIdTwist_rightTwist_apply]

/-- Evaluation of `mul` on `signDualAlg`. -/
@[simp, grind =] theorem signDualAlg_mul_apply (x y : ℤ × ℤ) :
    signDualAlg.mul x y = (x.1 * y.1, x.1 * y.2 - x.2 * y.1) := by
  rw [signDualAlg_def, BiHomDendriformAlgebra.toBiHomAlgebra_mul_apply,
    BiHomDendriformAlgebra.totalMul_apply, BiHomDendriformAlgebra.Examples.signIdTwist_prec_apply,
    BiHomDendriformAlgebra.Examples.signIdTwist_succ_apply]
  ext <;> simp [sub_eq_add_neg, add_comm]

/-- `signDualAlg` is regular. -/
instance instIsRegularSignDualAlg : signDualAlg.IsRegular :=
  BiHomDendriformAlgebra.instIsRegularToBiHomAlgebra _

/-- `signDualAlg` is BiHom-associative. -/
instance instIsBiHomAssociativeSignDualAlg : signDualAlg.IsBiHomAssociative :=
  BiHomDendriformAlgebra.instIsBiHomAssociativeToBiHomAlgebra _

/-- The two twists of `signDualAlg` are distinct (`α ≠ β`). -/
theorem signDualAlg_leftTwist_ne_rightTwist : signDualAlg.leftTwist ≠ signDualAlg.rightTwist := by
  intro h
  have h1 := congrArg Prod.snd (DFunLike.congr_fun h (0, 1))
  simp only [signDualAlg_leftTwist_apply, signDualAlg_rightTwist_apply] at h1
  omega

/-- First-coordinate projection `(x₁, x₂) ↦ (x₁, 0)` is a weight-`-1` Rota–Baxter operator on
`signDualAlg`. -/
theorem isRotaBaxterOp_fstProjProd_signDualAlg :
    signDualAlg.IsRotaBaxterOp (-1 : ℤ) (RotaBaxter.fstProjProd ℤ) := by
  refine ⟨fun a ↦ ?_, fun a ↦ ?_, fun a b ↦ ?_⟩ <;> ext <;> simp

/-- `RotaBaxter.fstProjProd ℤ` is nonzero on `ℤ × ℤ`. -/
theorem fstProjProd_ne_zero : RotaBaxter.fstProjProd ℤ ≠ 0 := by
  intro h
  have h1 := congrArg Prod.fst (DFunLike.congr_fun h (1, 0))
  simp only [RotaBaxter.fstProjProd_apply, LinearMap.zero_apply, Prod.fst_zero] at h1
  omega

/-- `RotaBaxter.fstProjProd ℤ` is distinct from `LinearMap.id` on `ℤ × ℤ`. -/
theorem fstProjProd_ne_id : RotaBaxter.fstProjProd ℤ ≠ LinearMap.id := by
  intro h
  have h1 := congrArg Prod.snd (DFunLike.congr_fun h (0, 1))
  simp only [RotaBaxter.fstProjProd_apply, LinearMap.id_apply] at h1
  omega

/-- Induced Rota–Baxter BiHom-system `(P - id, P)` on `signDualAlg` for `P = fstProjProd ℤ`. -/
theorem signDualSystem :
    signDualAlg.IsRotaBaxterSystem
      (RotaBaxter.fstProjProd ℤ + (-1 : ℤ) • LinearMap.id) (RotaBaxter.fstProjProd ℤ) :=
  isRotaBaxterOp_fstProjProd_signDualAlg.isRotaBaxterSystem_add_smul_left

/-- Induced BiHom-dendriform algebra on `ℤ × ℤ` from `isRotaBaxterOp_fstProjProd_signDualAlg`. -/
def signDualDendriform : BiHomDendriformAlgebra ℤ (ℤ × ℤ) :=
  isRotaBaxterOp_fstProjProd_signDualAlg.dendriformAlgebra_right

/-- Definitional unfolding of `BiHomAlgebra.Examples.signDualDendriform`. -/
theorem signDualDendriform_def :
    signDualDendriform = isRotaBaxterOp_fstProjProd_signDualAlg.dendriformAlgebra_right := (rfl)

/-- Evaluation of `leftTwist` on `signDualDendriform`. -/
@[simp, grind =] theorem signDualDendriform_leftTwist_apply (x : ℤ × ℤ) :
    signDualDendriform.leftTwist x = (x.1, -x.2) := by
  rw [signDualDendriform_def, IsRotaBaxterOp.dendriformAlgebra_right_leftTwist_apply,
    signDualAlg_leftTwist_apply]

/-- Evaluation of `rightTwist` on `signDualDendriform`. -/
@[simp, grind =] theorem signDualDendriform_rightTwist_apply (x : ℤ × ℤ) :
    signDualDendriform.rightTwist x = x := by
  rw [signDualDendriform_def, IsRotaBaxterOp.dendriformAlgebra_right_rightTwist_apply,
    signDualAlg_rightTwist_apply]

/-- Evaluation of `prec` on `signDualDendriform`. -/
@[simp, grind =] theorem signDualDendriform_prec_apply (x y : ℤ × ℤ) :
    signDualDendriform.prec x y = (x.1 * y.1, -(x.2 * y.1)) := by
  rw [signDualDendriform_def, IsRotaBaxterOp.dendriformAlgebra_right_prec_apply,
    signDualAlg_mul_apply, RotaBaxter.fstProjProd_apply]
  simp only [mul_zero, zero_sub]

/-- Evaluation of `succ` on `signDualDendriform`. -/
@[simp, grind =] theorem signDualDendriform_succ_apply (x y : ℤ × ℤ) :
    signDualDendriform.succ x y = (0, x.2 * y.1) := by
  rw [signDualDendriform_def, IsRotaBaxterOp.dendriformAlgebra_right_succ_apply,
    signDualAlg_mul_apply, signDualAlg_mul_apply, RotaBaxter.fstProjProd_apply]
  ext <;> simp

/-- `signDualDendriform` is multiplicative. -/
instance instIsMultiplicativeSignDualDendriform : signDualDendriform.IsMultiplicative :=
  IsRotaBaxterOp.instIsMultiplicativeDendriformAlgebra_right _

/-- `signDualDendriform` satisfies `IsBiHomDendriform`. -/
instance instIsBiHomDendriformSignDualDendriform : signDualDendriform.IsBiHomDendriform :=
  IsRotaBaxterOp.instIsBiHomDendriformDendriformAlgebra_right _

/-- `signDualDendriform.prec ≠ signDualDendriform.succ`. -/
theorem signDualDendriform_prec_ne_succ : signDualDendriform.prec ≠ signDualDendriform.succ := by
  intro h
  have h1 := congrArg Prod.fst (DFunLike.congr_fun (DFunLike.congr_fun h (1, 0)) (1, 0))
  simp only [signDualDendriform_prec_apply, signDualDendriform_succ_apply, mul_one] at h1
  omega

/-- `signDualDendriform` fails the untwisted dendriform identity at `((0, 1), (1, 0), (1, 0))`. -/
theorem signDualDendriform_not_ordinary :
    ¬ IsDendriformPair signDualDendriform.prec signDualDendriform.succ := by
  intro h
  have h1 := congrArg Prod.snd (h.1 (0, 1) (1, 0) (1, 0))
  simp only [signDualDendriform_prec_apply, signDualDendriform_succ_apply, Prod.fst_add, mul_one,
    neg_zero, neg_neg] at h1
  omega

/-- Regular paired Rota–Baxter witness on `signDualAlg.regularBimodule`. -/
theorem signDualPairedOp_regular :
    IsRotaBaxterPairedOp signDualAlg.regularBimodule (-1 : ℤ)
      (RotaBaxter.fstProjProd ℤ) (RotaBaxter.fstProjProd ℤ) :=
  IsRotaBaxterPairedOp.regular isRotaBaxterOp_fstProjProd_signDualAlg

/-- Pure-left bimodule action of `signDualAlg` on `BiHomModule.id ℤ ℤ` via
`(a₁, a₂) *_L m = a₁ * m`. -/
def signDualLeftModAction : BimoduleAction signDualAlg (BiHomModule.id ℤ ℤ) where
  left :=
    { act :=
        { toFun := fun a ↦ a.1 • LinearMap.id
          map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ add_mul _ _ _
          map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ mul_assoc _ _ _ } }
  right := { act := 0 }

/-- Definitional unfolding of `BiHomAlgebra.Examples.signDualLeftModAction`. -/
theorem signDualLeftModAction_def : signDualLeftModAction =
    { left :=
        { act :=
            { toFun := fun a ↦ a.1 • LinearMap.id
              map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ add_mul _ _ _
              map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ mul_assoc _ _ _ } }
      right := { act := 0 } } := (rfl)

/-- Evaluation of the left action on `signDualLeftModAction`. -/
@[simp, grind =] theorem signDualLeftModAction_left_act_apply (a : ℤ × ℤ) (m : ℤ) :
    signDualLeftModAction.left.act a m = a.1 * m := (rfl)

/-- Evaluation of the right action on `signDualLeftModAction`. -/
@[simp, grind =] theorem signDualLeftModAction_right_act_apply (m : ℤ) (a : ℤ × ℤ) :
    signDualLeftModAction.right.act m a = 0 := (rfl)

/-- `(fstProjProd ℤ, id)` is a nontrivial weight-`-1` paired operator on `signDualLeftModAction`.
-/
theorem isRotaBaxterPairedOp_signDualLeftModAction :
    IsRotaBaxterPairedOp signDualLeftModAction (-1 : ℤ)
      (RotaBaxter.fstProjProd ℤ) LinearMap.id := by
  refine ⟨fun _ ↦ rfl, fun _ ↦ rfl, fun a ↦ ?_, fun a ↦ ?_, fun a m ↦ ?_⟩
  · ext <;> simp
  · ext <;> simp
  · simp only [signDualLeftModAction_left_act_apply, RotaBaxter.fstProjProd_apply,
      LinearMap.id_apply, neg_one_smul]
    ring

/-- Scaling the module operator to `2 • id` violates `IsRotaBaxterPairedOp` at weight `-1`. -/
theorem not_isRotaBaxterPairedOp_two_smul_signDualLeftModAction :
    ¬ IsRotaBaxterPairedOp signDualLeftModAction (-1 : ℤ)
      (RotaBaxter.fstProjProd ℤ) ((2 : ℤ) • LinearMap.id) := by
  intro h
  have h1 := h.act_map (1, 0) 1
  simp only [signDualLeftModAction_left_act_apply, RotaBaxter.fstProjProd_apply,
    LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul, mul_one] at h1
  omega

/-- Negative witness: `LinearMap.id` fails `swapIdTwist.IsRotaBaxterOp 0` at `((1, 1), (1, 1))`.
-/
theorem not_isRotaBaxterOp_id_swapIdTwist :
    ¬ swapIdTwist.IsRotaBaxterOp (0 : ℤ) LinearMap.id := by
  intro h
  have h1 := congrArg Prod.fst (h.map_mul_map (1, 1) (1, 1))
  simp only [LinearMap.id_apply, zero_smul, add_zero] at h1
  change (1 : ℤ) = 2 at h1
  omega

/-- Negative witness: `fstProjProd ℤ` fails `swapIdTwist.IsRotaBaxterOp (-1)` by twist
non-commutation at `(0, 1)`. -/
theorem not_isRotaBaxterOp_fstProjProd_swapIdTwist :
    ¬ swapIdTwist.IsRotaBaxterOp (-1 : ℤ) (RotaBaxter.fstProjProd ℤ) := by
  intro h
  have h1 := congrArg Prod.fst (h.leftTwist_op (0, 1))
  simp only [RotaBaxter.fstProjProd_apply] at h1
  change (0 : ℤ) = 1 at h1
  omega

end Examples

end BiHomAlgebra

end PaperLib
