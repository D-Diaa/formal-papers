module

public import Mathlib.Algebra.Group.Opposite
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.Nilpotent.Basic
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# PEL Igusa Level Towers, Levi Torsors, and Principal Congruence Kernels

In the $p$-adic theory of ordinary PEL-type Shimura varieties at a split prime $p$ (H. Hida,
*p-Adic Automorphic Forms on Shimura Varieties*, Springer Monographs in Mathematics, 2004,
Section 8.1.2, and K.-W. Lan, *Arithmetic Compactifications of PEL-Type Shimura Varieties*, London
Mathematical Society Monographs 36, 2013, Section 6.4), a level-$p^m$ Igusa structure trivializes
the split $(a, b)$-eigensummands `(MPlus, MMinus)` of the connected $p^m$-torsion against
`(Fin a → ZMod (p ^ m), Fin b → ZMod (p ^ m))`.

This module develops split-signature $(a, b)$ PEL Igusa level towers over commutative rings and
prime-power residue rings `ZMod (p ^ m)`:
1. Split-signature $(a, b)$ PEL Igusa frames `PelIgusaFrame`, the PEL Levi group `PelLeviGroup`,
   its right precomposition action `act`, the cocycle `transitionLevi`, and `igusaTorsorEquiv`.
2. Nilpotent-kernel unit lifting `isUnit_iff_isUnit_map_of_ker_isNilpotent`, general linear and
   PEL Levi surjectivity, level reduction `resIgusaFrame`, scalar extension `baseChangeIgusaFrame`,
   and tower transition surjectivity `igusaTransition_surjective`.
3. The principal congruence kernel `pelCongruenceKer`, unipotent matrix parametrization
   `pelCongruenceKerEquiv`, square-zero abelianization, the Levi determinant character `pelDetChar`
   and splitting `pelDetSection`, and exact kernel order `p ^ ((m - n) * (a ^ 2 + b ^ 2))`.
4. Explicit signature-$(2, 1)$ witnesses over `ZMod 9` and `ZMod 25 →+* ZMod 5` (order `3125`) and
   non-nilpotent lifting failure `not_surjective_leviMap_int_zmod5` along `ℤ →+* ZMod 5`.

## Main declarations

* `PelIgusaFrame`, `PelLeviGroup`, `act`, `transitionLevi`, `igusaTorsorEquiv` (in namespace
  `UnitaryShimura.OrdinaryIgusaTrivialization.IgusaLevelTower`).
* `isUnit_iff_isUnit_map_of_ker_isNilpotent`, `map_units_surjective_of_ker_isNilpotent`,
  `pelLeviMap`, `resIgusaFrame`, `baseChangeIgusaFrame`, `igusaTransition_surjective`.
* `pelCongruenceKer`, `pelCongruenceKerEquiv`, `pelDetChar`, `pelDetSection`,
  `pelDetChar_surjective`, `natCard_pelCongruenceKer_zmod_pow`.
* `witnessFrameZMod9`, `witnessCongruenceZMod25`, `natCard_pelCongruenceKer_zmod25_zmod5_sig21`,
  `not_surjective_leviMap_int_zmod5`.
-/

@[expose] public section

open Matrix
open scoped TensorProduct

namespace UnitaryShimura.OrdinaryIgusaTrivialization.IgusaLevelTower

/-! ### 1. Split-Signature `(a, b)` PEL Igusa Frames and Simply Transitive Levi Torsor -/

section LeviTorsor

/-- A split-signature `(a, b)` PEL Igusa frame over a commutative ring `R` trivializes a pair of
`R`-modules `(MPlus, MMinus)` via `R`-linear equivalences `(Fin a → R) ≃ₗ[R] MPlus` and
`(Fin b → R) ≃ₗ[R] MMinus`. -/
@[ext]
structure PelIgusaFrame (R : Type*) [CommRing R]
    (MPlus MMinus : Type*) [AddCommGroup MPlus] [Module R MPlus]
    [AddCommGroup MMinus] [Module R MMinus] (a b : ℕ) where
  /-- `R`-linear trivialization of the `+`-eigensummand `MPlus` by `Fin a → R`. -/
  trivPlus : (Fin a → R) ≃ₗ[R] MPlus
  /-- `R`-linear trivialization of the `-`-eigensummand `MMinus` by `Fin b → R`. -/
  trivMinus : (Fin b → R) ≃ₗ[R] MMinus

/-- The split PEL Levi group `GL_a(R) × GL_b(R)` of signature `(a, b)` over `R`. -/
abbrev PelLeviGroup (R : Type*) [CommRing R] (a b : ℕ) : Type _ :=
  (Matrix (Fin a) (Fin a) R)ˣ × (Matrix (Fin b) (Fin b) R)ˣ

/-- The tautological PEL Igusa frame on the standard free model `(Fin a → R, Fin b → R)`. -/
def stdPelIgusaFrame (R : Type*) [CommRing R] (a b : ℕ) :
    PelIgusaFrame R (Fin a → R) (Fin b → R) a b where
  trivPlus := LinearEquiv.refl R (Fin a → R)
  trivMinus := LinearEquiv.refl R (Fin b → R)

/-- Definitional unfolding of `stdPelIgusaFrame`. -/
theorem stdPelIgusaFrame_def (R : Type*) [CommRing R] (a b : ℕ) :
    stdPelIgusaFrame R a b = ⟨LinearEquiv.refl R (Fin a → R), LinearEquiv.refl R (Fin b → R)⟩ :=
  rfl

@[scoped simp] theorem trivPlus_stdPelIgusaFrame (R : Type*) [CommRing R] (a b : ℕ) :
    (stdPelIgusaFrame R a b).trivPlus = LinearEquiv.refl R (Fin a → R) := rfl

@[scoped simp] theorem trivMinus_stdPelIgusaFrame (R : Type*) [CommRing R] (a b : ℕ) :
    (stdPelIgusaFrame R a b).trivMinus = LinearEquiv.refl R (Fin b → R) := rfl

/-- Standard-model PEL Igusa frames are always inhabited by `stdPelIgusaFrame`. -/
theorem nonempty_stdPelIgusaFrame (R : Type*) [CommRing R] (a b : ℕ) :
    Nonempty (PelIgusaFrame R (Fin a → R) (Fin b → R) a b) := ⟨stdPelIgusaFrame R a b⟩

section MatrixUnitEquiv

variable {R : Type*} [CommRing R] {d : ℕ}

/-- An invertible `d × d` matrix over `R` defines an `R`-linear automorphism of `Fin d → R` by
matrix-vector multiplication `v ↦ u *ᵥ v`. -/
def matrixUnitLinearEquiv (u : (Matrix (Fin d) (Fin d) R)ˣ) : (Fin d → R) ≃ₗ[R] (Fin d → R) :=
  LinearEquiv.ofLinearMap (Matrix.mulVecLin (u : Matrix (Fin d) (Fin d) R))
    (Matrix.mulVecLin ((u⁻¹ : (Matrix (Fin d) (Fin d) R)ˣ) : Matrix (Fin d) (Fin d) R))
    (LinearMap.ext fun v ↦ by simp [← Matrix.mulVecLin_mul])
    (LinearMap.ext fun v ↦ by simp [← Matrix.mulVecLin_mul])

/-- Definitional unfolding of `matrixUnitLinearEquiv`. -/
theorem matrixUnitLinearEquiv_def (u : (Matrix (Fin d) (Fin d) R)ˣ) :
    (matrixUnitLinearEquiv u).toLinearMap = Matrix.mulVecLin (u : Matrix (Fin d) (Fin d) R) := rfl

/-- Evaluating `matrixUnitLinearEquiv u` at `v : Fin d → R` multiplies `v` on the left by `u`. -/
theorem matrixUnitLinearEquiv_apply (u : (Matrix (Fin d) (Fin d) R)ˣ) (v : Fin d → R) :
    matrixUnitLinearEquiv u v = (u : Matrix (Fin d) (Fin d) R) *ᵥ v := rfl

/-- Evaluating the inverse of `matrixUnitLinearEquiv u` at `v` multiplies by `u⁻¹`. -/
theorem matrixUnitLinearEquiv_symm_apply (u : (Matrix (Fin d) (Fin d) R)ˣ) (v : Fin d → R) :
    (matrixUnitLinearEquiv u).symm v =
      ((u⁻¹ : (Matrix (Fin d) (Fin d) R)ˣ) : Matrix (Fin d) (Fin d) R) *ᵥ v := rfl

@[scoped simp] theorem matrixUnitLinearEquiv_one :
    matrixUnitLinearEquiv (1 : (Matrix (Fin d) (Fin d) R)ˣ) = LinearEquiv.refl R (Fin d → R) :=
  LinearEquiv.ext fun v ↦ by simp [matrixUnitLinearEquiv_apply]

theorem matrixUnitLinearEquiv_mul (u₁ u₂ : (Matrix (Fin d) (Fin d) R)ˣ) :
    matrixUnitLinearEquiv (u₁ * u₂) =
      (matrixUnitLinearEquiv u₂).trans (matrixUnitLinearEquiv u₁) :=
  LinearEquiv.ext fun v ↦ by simp [matrixUnitLinearEquiv_apply, Matrix.mulVec_mulVec]

@[scoped simp] theorem matrixUnitLinearEquiv_inv (u : (Matrix (Fin d) (Fin d) R)ˣ) :
    matrixUnitLinearEquiv u⁻¹ = (matrixUnitLinearEquiv u).symm := LinearEquiv.ext fun _ ↦ rfl

/-- Inverse construction turning an `R`-linear automorphism of `Fin d → R` into an invertible
`d × d` matrix via `LinearMap.toMatrixAlgEquiv'`. -/
def linearEquivMatrixUnit (e : (Fin d → R) ≃ₗ[R] (Fin d → R)) : (Matrix (Fin d) (Fin d) R)ˣ where
  val := LinearMap.toMatrixAlgEquiv' e.toLinearMap
  inv := LinearMap.toMatrixAlgEquiv' e.symm.toLinearMap
  val_inv := by
    rw [← map_mul, show e.toLinearMap * e.symm.toLinearMap = 1 from LinearMap.ext fun v ↦ by simp]
    exact map_one LinearMap.toMatrixAlgEquiv'
  inv_val := by
    rw [← map_mul, show e.symm.toLinearMap * e.toLinearMap = 1 from LinearMap.ext fun v ↦ by simp]
    exact map_one LinearMap.toMatrixAlgEquiv'

/-- Coercing `linearEquivMatrixUnit e` to a matrix recovers `LinearMap.toMatrixAlgEquiv'`. -/
theorem val_linearEquivMatrixUnit (e : (Fin d → R) ≃ₗ[R] (Fin d → R)) :
    ((linearEquivMatrixUnit e : (Matrix (Fin d) (Fin d) R)ˣ) : Matrix (Fin d) (Fin d) R) =
      LinearMap.toMatrixAlgEquiv' e.toLinearMap := rfl

@[scoped simp] theorem matrixUnitLinearEquiv_linearEquivMatrixUnit
    (e : (Fin d → R) ≃ₗ[R] (Fin d → R)) :
    matrixUnitLinearEquiv (linearEquivMatrixUnit e) = e := by
  apply LinearEquiv.toLinearMap_inj.mp
  change Matrix.toLinAlgEquiv' (LinearMap.toMatrixAlgEquiv' e.toLinearMap) = e.toLinearMap
  rw [← Matrix.toLinAlgEquiv'_symm]
  exact AlgEquiv.apply_symm_apply Matrix.toLinAlgEquiv' e.toLinearMap

@[scoped simp] theorem linearEquivMatrixUnit_matrixUnitLinearEquiv
    (u : (Matrix (Fin d) (Fin d) R)ˣ) :
    linearEquivMatrixUnit (matrixUnitLinearEquiv u) = u := by
  apply Units.ext
  change LinearMap.toMatrixAlgEquiv' (Matrix.toLinAlgEquiv' (u : Matrix (Fin d) (Fin d) R)) =
    (u : Matrix (Fin d) (Fin d) R)
  rw [← Matrix.toLinAlgEquiv'_symm]
  exact AlgEquiv.symm_apply_apply Matrix.toLinAlgEquiv' (u : Matrix (Fin d) (Fin d) R)

@[scoped simp] theorem linearEquivMatrixUnit_refl :
    linearEquivMatrixUnit (LinearEquiv.refl R (Fin d → R)) = 1 :=
  Units.ext (map_one LinearMap.toMatrixAlgEquiv')

theorem linearEquivMatrixUnit_trans (e₁ e₂ : (Fin d → R) ≃ₗ[R] (Fin d → R)) :
    linearEquivMatrixUnit (e₁.trans e₂) =
      linearEquivMatrixUnit e₂ * linearEquivMatrixUnit e₁ :=
  Units.ext (map_mul LinearMap.toMatrixAlgEquiv' e₂.toLinearMap e₁.toLinearMap)

end MatrixUnitEquiv

section FrameVariables

variable {R : Type*} [CommRing R]
variable {MPlus MMinus : Type*} [AddCommGroup MPlus] [Module R MPlus]
  [AddCommGroup MMinus] [Module R MMinus] {a b : ℕ}

/-- Right precomposition action of `PelLeviGroup R a b` on `PelIgusaFrame R MPlus MMinus a b`,
sending `(φ, (g₁, g₂))` to `(φ⁺ ∘ g₁, φ⁻ ∘ g₂)`. -/
def act (φ : PelIgusaFrame R MPlus MMinus a b) (g : PelLeviGroup R a b) :
    PelIgusaFrame R MPlus MMinus a b where
  trivPlus := (matrixUnitLinearEquiv g.1).trans φ.trivPlus
  trivMinus := (matrixUnitLinearEquiv g.2).trans φ.trivMinus

/-- Definitional unfolding of `act`. -/
theorem act_def (φ : PelIgusaFrame R MPlus MMinus a b) (g : PelLeviGroup R a b) :
    act φ g =
      ⟨(matrixUnitLinearEquiv g.1).trans φ.trivPlus,
        (matrixUnitLinearEquiv g.2).trans φ.trivMinus⟩ := rfl

@[scoped simp] theorem trivPlus_act (φ : PelIgusaFrame R MPlus MMinus a b)
    (g : PelLeviGroup R a b) :
    (act φ g).trivPlus = (matrixUnitLinearEquiv g.1).trans φ.trivPlus := rfl

@[scoped simp] theorem trivMinus_act (φ : PelIgusaFrame R MPlus MMinus a b)
    (g : PelLeviGroup R a b) :
    (act φ g).trivMinus = (matrixUnitLinearEquiv g.2).trans φ.trivMinus := rfl

theorem trivPlus_act_apply (φ : PelIgusaFrame R MPlus MMinus a b) (g : PelLeviGroup R a b)
    (v : Fin a → R) :
    (act φ g).trivPlus v = φ.trivPlus ((g.1 : Matrix (Fin a) (Fin a) R) *ᵥ v) := rfl

theorem trivMinus_act_apply (φ : PelIgusaFrame R MPlus MMinus a b) (g : PelLeviGroup R a b)
    (w : Fin b → R) :
    (act φ g).trivMinus w = φ.trivMinus ((g.2 : Matrix (Fin b) (Fin b) R) *ᵥ w) := rfl

/-- Right identity law `act φ 1 = φ` for the PEL Levi action on Igusa frames. -/
@[scoped simp] theorem act_one (φ : PelIgusaFrame R MPlus MMinus a b) : act φ 1 = φ :=
  PelIgusaFrame.ext (LinearEquiv.ext fun _ ↦ by simp) (LinearEquiv.ext fun _ ↦ by simp)

/-- Right associativity law `act φ (g * h) = act (act φ g) h` for the PEL Levi action. -/
@[scoped simp] theorem act_mul (φ : PelIgusaFrame R MPlus MMinus a b) (g h : PelLeviGroup R a b) :
    act φ (g * h) = act (act φ g) h :=
  PelIgusaFrame.ext (LinearEquiv.ext fun _ ↦ by simp [matrixUnitLinearEquiv_mul])
    (LinearEquiv.ext fun _ ↦ by simp [matrixUnitLinearEquiv_mul])

/-- Acting by `g` and then `g⁻¹` restores the original PEL Igusa frame. -/
@[scoped simp] theorem act_inv_cancel (φ : PelIgusaFrame R MPlus MMinus a b)
    (g : PelLeviGroup R a b) : act (act φ g) g⁻¹ = φ := by
  rw [← act_mul, mul_inv_cancel, act_one]

/-- Acting by `g⁻¹` and then `g` restores the original PEL Igusa frame. -/
@[scoped simp] theorem act_inv_mul_cancel (φ : PelIgusaFrame R MPlus MMinus a b)
    (g : PelLeviGroup R a b) : act (act φ g⁻¹) g = φ := by
  rw [← act_mul, inv_mul_cancel, act_one]

/-- Scoped right `MulAction` instance (via `MulOpposite`) of `PelLeviGroup R a b` on frames. -/
scoped instance instMulActionOpPelLeviGroup :
    MulAction (PelLeviGroup R a b)ᵐᵒᵖ (PelIgusaFrame R MPlus MMinus a b) where
  smul g φ := act φ (MulOpposite.unop g)
  one_smul φ := act_one φ
  mul_smul g h φ := act_mul φ (MulOpposite.unop h) (MulOpposite.unop g)

/-- The unique PEL Levi transition element `τ(φ₁, φ₂) ∈ PelLeviGroup R a b` carrying `φ₁` to `φ₂`,
represented by `(φ₁⁺)⁻¹ ∘ φ₂⁺` and `(φ₁⁻)⁻¹ ∘ φ₂⁻`. -/
def transitionLevi (φ₁ φ₂ : PelIgusaFrame R MPlus MMinus a b) : PelLeviGroup R a b :=
  (linearEquivMatrixUnit (φ₂.trivPlus.trans φ₁.trivPlus.symm),
    linearEquivMatrixUnit (φ₂.trivMinus.trans φ₁.trivMinus.symm))

/-- Definitional unfolding of `transitionLevi`. -/
theorem transitionLevi_def (φ₁ φ₂ : PelIgusaFrame R MPlus MMinus a b) :
    transitionLevi φ₁ φ₂ =
      (linearEquivMatrixUnit (φ₂.trivPlus.trans φ₁.trivPlus.symm),
        linearEquivMatrixUnit (φ₂.trivMinus.trans φ₁.trivMinus.symm)) := rfl

/-- Acting on `φ₁` by `transitionLevi φ₁ φ₂` recovers `φ₂`. -/
@[scoped simp] theorem act_transitionLevi (φ₁ φ₂ : PelIgusaFrame R MPlus MMinus a b) :
    act φ₁ (transitionLevi φ₁ φ₂) = φ₂ := by
  apply PelIgusaFrame.ext
  · ext v
    simp [transitionLevi_def, trivPlus_act, matrixUnitLinearEquiv_linearEquivMatrixUnit]
  · ext w
    simp [transitionLevi_def, trivMinus_act, matrixUnitLinearEquiv_linearEquivMatrixUnit]

/-- Recovering `g` as the transition Levi element from `φ₀` to `act φ₀ g`. -/
@[scoped simp] theorem transitionLevi_act_right (φ₀ : PelIgusaFrame R MPlus MMinus a b)
    (g : PelLeviGroup R a b) : transitionLevi φ₀ (act φ₀ g) = g := by
  have hplus : (act φ₀ g).trivPlus.trans φ₀.trivPlus.symm = matrixUnitLinearEquiv g.1 := by
    ext v i
    simp [matrixUnitLinearEquiv_apply]
  have hminus : (act φ₀ g).trivMinus.trans φ₀.trivMinus.symm = matrixUnitLinearEquiv g.2 := by
    ext w i
    simp [matrixUnitLinearEquiv_apply]
  rw [transitionLevi_def, hplus, hminus]
  exact Prod.ext (linearEquivMatrixUnit_matrixUnitLinearEquiv g.1)
    (linearEquivMatrixUnit_matrixUnitLinearEquiv g.2)

/-- For any fixed base frame `φ₀`, the orbit map `g ↦ act φ₀ g` is an equivalence
`PelLeviGroup R a b ≃ PelIgusaFrame R MPlus MMinus a b` with inverse `transitionLevi φ₀`. -/
def igusaTorsorEquiv (φ₀ : PelIgusaFrame R MPlus MMinus a b) :
    PelLeviGroup R a b ≃ PelIgusaFrame R MPlus MMinus a b where
  toFun g := act φ₀ g
  invFun φ := transitionLevi φ₀ φ
  left_inv g := transitionLevi_act_right φ₀ g
  right_inv φ := act_transitionLevi φ₀ φ

theorem igusaTorsorEquiv_apply (φ₀ : PelIgusaFrame R MPlus MMinus a b)
    (g : PelLeviGroup R a b) : igusaTorsorEquiv φ₀ g = act φ₀ g := rfl

theorem igusaTorsorEquiv_symm_apply (φ₀ φ : PelIgusaFrame R MPlus MMinus a b) :
    (igusaTorsorEquiv φ₀).symm φ = transitionLevi φ₀ φ := rfl

/-- Freeness of the PEL Levi action: `g ↦ act φ₀ g` is injective for every frame `φ₀`. -/
theorem act_injective (φ₀ : PelIgusaFrame R MPlus MMinus a b) : Function.Injective (act φ₀) :=
  (igusaTorsorEquiv φ₀).injective

/-- Transitivity of the PEL Levi action from any base frame `φ₀`. -/
theorem act_surjective (φ₀ : PelIgusaFrame R MPlus MMinus a b) : Function.Surjective (act φ₀) :=
  (igusaTorsorEquiv φ₀).surjective

/-- Equality characterization `act φ₁ g = φ₂ ↔ g = transitionLevi φ₁ φ₂`. -/
theorem act_eq_iff (φ₁ φ₂ : PelIgusaFrame R MPlus MMinus a b) (g : PelLeviGroup R a b) :
    act φ₁ g = φ₂ ↔ g = transitionLevi φ₁ φ₂ := by
  constructor
  · intro hg
    have h1 := congrArg (transitionLevi φ₁) hg
    rwa [transitionLevi_act_right] at h1
  · rintro rfl
    exact act_transitionLevi φ₁ φ₂

/-- Simply transitive torsor theorem: for any two frames `φ₁, φ₂`, `transitionLevi φ₁ φ₂` is the
unique element `g ∈ PelLeviGroup R a b` satisfying `act φ₁ g = φ₂`. -/
theorem existsUnique_act_eq (φ₁ φ₂ : PelIgusaFrame R MPlus MMinus a b) :
    ∃! g : PelLeviGroup R a b, act φ₁ g = φ₂ :=
  ⟨transitionLevi φ₁ φ₂, act_transitionLevi φ₁ φ₂, fun _ hg ↦ (act_eq_iff φ₁ φ₂ _).mp hg⟩

/-- Reflexivity of the transition Levi map: `transitionLevi φ φ = 1`. -/
@[scoped simp] theorem transitionLevi_self (φ : PelIgusaFrame R MPlus MMinus a b) :
    transitionLevi φ φ = 1 := by
  have h := transitionLevi_act_right φ 1
  rwa [act_one] at h

/-- The `1`-cocycle law `transitionLevi φ₁ φ₃ = transitionLevi φ₁ φ₂ * transitionLevi φ₂ φ₃`. -/
theorem transitionLevi_cocycle (φ₁ φ₂ φ₃ : PelIgusaFrame R MPlus MMinus a b) :
    transitionLevi φ₁ φ₃ = transitionLevi φ₁ φ₂ * transitionLevi φ₂ φ₃ := by
  apply act_injective φ₁
  rw [act_transitionLevi, act_mul, act_transitionLevi, act_transitionLevi]

/-- Antisymmetry `transitionLevi φ₂ φ₁ = (transitionLevi φ₁ φ₂)⁻¹` of the transition cocycle. -/
theorem transitionLevi_symm (φ₁ φ₂ : PelIgusaFrame R MPlus MMinus a b) :
    transitionLevi φ₂ φ₁ = (transitionLevi φ₁ φ₂)⁻¹ := by
  apply mul_left_cancel (a := transitionLevi φ₁ φ₂)
  rw [← transitionLevi_cocycle, transitionLevi_self, mul_inv_cancel]

/-- Equivariance of `transitionLevi` under right action on the first argument. -/
theorem transitionLevi_act_left (φ₁ φ₂ : PelIgusaFrame R MPlus MMinus a b)
    (g : PelLeviGroup R a b) :
    transitionLevi (act φ₁ g) φ₂ = g⁻¹ * transitionLevi φ₁ φ₂ := by
  have h1 : transitionLevi (act φ₁ g) φ₁ = g⁻¹ := by
    rw [transitionLevi_symm, transitionLevi_act_right]
  rw [transitionLevi_cocycle (act φ₁ g) φ₁ φ₂, h1]

/-- Simultaneous right action on both frames conjugates `transitionLevi` by `g⁻¹ * · * h`. -/
theorem transitionLevi_act_act (φ₁ φ₂ : PelIgusaFrame R MPlus MMinus a b)
    (g h : PelLeviGroup R a b) :
    transitionLevi (act φ₁ g) (act φ₂ h) = g⁻¹ * transitionLevi φ₁ φ₂ * h := by
  rw [transitionLevi_act_left, transitionLevi_cocycle φ₁ φ₂ (act φ₂ h),
    transitionLevi_act_right, mul_assoc]

end FrameVariables

end LeviTorsor

/-! ### 2. Base-Change Tower Transitions and Nilpotent-Kernel Surjectivity -/

section TowerTransitions

section RingHomPair

variable {R_high R_low : Type*} [CommRing R_high] [CommRing R_low]

/-- Over commutative rings, a surjective ring homomorphism `π : R_high →+* R_low` whose kernel
consists of nilpotent elements reflects and preserves units: `IsUnit r ↔ IsUnit (π r)`. -/
theorem isUnit_iff_isUnit_map_of_ker_isNilpotent {π : R_high →+* R_low}
    (hπ : Function.Surjective π) (hker : ∀ x ∈ RingHom.ker π, IsNilpotent x) (r : R_high) :
    IsUnit r ↔ IsUnit (π r) := by
  constructor
  · exact fun hr ↦ hr.map π
  · intro hπr
    rcases hπr with ⟨u, hu⟩
    obtain ⟨s, hs⟩ := hπ (↑u⁻¹ : R_low)
    have hmem : r * s - 1 ∈ RingHom.ker π := by
      rw [RingHom.mem_ker, map_sub, map_mul, map_one, ← hu, hs, Units.mul_inv, sub_self]
    have hu_rs : IsUnit (1 + (r * s - 1)) := (hker (r * s - 1) hmem).isUnit_one_add
    rw [add_sub_cancel] at hu_rs
    rcases hu_rs with ⟨w, hw⟩
    refine ⟨⟨r, s * ↑w⁻¹, ?_, ?_⟩, rfl⟩
    · rw [← mul_assoc, ← hw, Units.mul_inv]
    · calc
        s * ↑w⁻¹ * r = r * s * ↑w⁻¹ := by ring
        _ = (w : R_high) * ↑w⁻¹ := by rw [← hw]
        _ = 1 := Units.mul_inv w

/-- Entrywise reduction `(Matrix (Fin d) (Fin d) R_high)ˣ →* (Matrix (Fin d) (Fin d) R_low)ˣ` is
surjective for any surjective ring homomorphism `π` with nilpotent kernel. -/
theorem map_units_surjective_of_ker_isNilpotent {π : R_high →+* R_low}
    (hπ : Function.Surjective π) (hker : ∀ x ∈ RingHom.ker π, IsNilpotent x) (d : ℕ) :
    Function.Surjective
      (Units.map (RingHom.mapMatrix π).toMonoidHom :
        (Matrix (Fin d) (Fin d) R_high)ˣ →* (Matrix (Fin d) (Fin d) R_low)ˣ) := by
  intro g_low
  let A_high : Matrix (Fin d) (Fin d) R_high :=
    Matrix.of fun i j ↦ Classical.choose (hπ ((g_low : Matrix (Fin d) (Fin d) R_low) i j))
  have hmap : (RingHom.mapMatrix π) A_high = (g_low : Matrix (Fin d) (Fin d) R_low) := by
    ext i j
    exact Classical.choose_spec (hπ ((g_low : Matrix (Fin d) (Fin d) R_low) i j))
  have hdet_low : IsUnit ((g_low : Matrix (Fin d) (Fin d) R_low).det) :=
    (Matrix.isUnit_iff_isUnit_det (g_low : Matrix (Fin d) (Fin d) R_low)).mp g_low.isUnit
  have hdet_map : π A_high.det = ((g_low : Matrix (Fin d) (Fin d) R_low)).det := by
    rw [RingHom.map_det, hmap]
  have hdet_high : IsUnit A_high.det := by
    apply (isUnit_iff_isUnit_map_of_ker_isNilpotent hπ hker A_high.det).mpr
    rwa [hdet_map]
  have hunit_high : IsUnit A_high := (Matrix.isUnit_iff_isUnit_det A_high).mpr hdet_high
  refine ⟨hunit_high.unit, ?_⟩
  apply Units.ext
  change (RingHom.mapMatrix π) (hunit_high.unit : Matrix (Fin d) (Fin d) R_high) =
    (g_low : Matrix (Fin d) (Fin d) R_low)
  rw [IsUnit.unit_spec, hmap]

/-- The PEL Levi group homomorphism `PelLeviGroup R_high a b →* PelLeviGroup R_low a b` induced
by applying a ring homomorphism `π : R_high →+* R_low` entrywise on both matrix factors. -/
def pelLeviMap (π : R_high →+* R_low) (a b : ℕ) :
    PelLeviGroup R_high a b →* PelLeviGroup R_low a b :=
  MonoidHom.prodMap (Units.map (RingHom.mapMatrix π).toMonoidHom)
    (Units.map (RingHom.mapMatrix π).toMonoidHom)

/-- Definitional unfolding of `pelLeviMap`. -/
theorem pelLeviMap_def (π : R_high →+* R_low) (a b : ℕ) :
    pelLeviMap π a b =
      MonoidHom.prodMap (Units.map (RingHom.mapMatrix π).toMonoidHom)
        (Units.map (RingHom.mapMatrix π).toMonoidHom) := rfl

theorem pelLeviMap_apply (π : R_high →+* R_low) (a b : ℕ) (g : PelLeviGroup R_high a b) :
    pelLeviMap π a b g =
      (Units.map (RingHom.mapMatrix π).toMonoidHom g.1,
        Units.map (RingHom.mapMatrix π).toMonoidHom g.2) := rfl

/-- Surjectivity of `pelLeviMap π a b` for any surjective ring homomorphism `π` whose kernel
consists of nilpotent elements. -/
theorem pelLeviMap_surjective_of_ker_isNilpotent {π : R_high →+* R_low}
    (hπ : Function.Surjective π) (hker : ∀ x ∈ RingHom.ker π, IsNilpotent x) (a b : ℕ) :
    Function.Surjective (pelLeviMap π a b) := by
  rintro ⟨g₁, g₂⟩
  obtain ⟨h₁, hh₁⟩ := map_units_surjective_of_ker_isNilpotent hπ hker a g₁
  obtain ⟨h₂, hh₂⟩ := map_units_surjective_of_ker_isNilpotent hπ hker b g₂
  exact ⟨(h₁, h₂), Prod.ext hh₁ hh₂⟩

/-- Level reduction of a standard-model PEL Igusa frame along a ring homomorphism
`π : R_high →+* R_low`, sending `φ` to `stdPelIgusaFrame · pelLeviMap π (τ(std, φ))`. -/
def resIgusaFrame (π : R_high →+* R_low) {a b : ℕ}
    (φ : PelIgusaFrame R_high (Fin a → R_high) (Fin b → R_high) a b) :
    PelIgusaFrame R_low (Fin a → R_low) (Fin b → R_low) a b :=
  act (stdPelIgusaFrame R_low a b)
    (pelLeviMap π a b (transitionLevi (stdPelIgusaFrame R_high a b) φ))

/-- Definitional unfolding of `resIgusaFrame`. -/
theorem resIgusaFrame_def (π : R_high →+* R_low) {a b : ℕ}
    (φ : PelIgusaFrame R_high (Fin a → R_high) (Fin b → R_high) a b) :
    resIgusaFrame π φ =
      act (stdPelIgusaFrame R_low a b)
        (pelLeviMap π a b (transitionLevi (stdPelIgusaFrame R_high a b) φ)) := rfl

@[scoped simp] theorem resIgusaFrame_std (π : R_high →+* R_low) (a b : ℕ) :
    resIgusaFrame π (stdPelIgusaFrame R_high a b) = stdPelIgusaFrame R_low a b := by
  rw [resIgusaFrame_def, transitionLevi_self, map_one, act_one]

/-- Right Levi equivariance of `resIgusaFrame` along any ring homomorphism `π`. -/
theorem resIgusaFrame_act (π : R_high →+* R_low) {a b : ℕ}
    (φ : PelIgusaFrame R_high (Fin a → R_high) (Fin b → R_high) a b)
    (g : PelLeviGroup R_high a b) :
    resIgusaFrame π (act φ g) = act (resIgusaFrame π φ) (pelLeviMap π a b g) := by
  have hcoc :
      transitionLevi (stdPelIgusaFrame R_high a b) (act φ g) =
        transitionLevi (stdPelIgusaFrame R_high a b) φ * g := by
    rw [transitionLevi_cocycle (stdPelIgusaFrame R_high a b) φ (act φ g),
      transitionLevi_act_right]
  rw [resIgusaFrame_def, hcoc, map_mul, act_mul, ← resIgusaFrame_def]

/-- Transition-cocycle compatibility of `resIgusaFrame` with `pelLeviMap`. -/
theorem transitionLevi_resIgusaFrame (π : R_high →+* R_low) {a b : ℕ}
    (φ₁ φ₂ : PelIgusaFrame R_high (Fin a → R_high) (Fin b → R_high) a b) :
    transitionLevi (resIgusaFrame π φ₁) (resIgusaFrame π φ₂) =
      pelLeviMap π a b (transitionLevi φ₁ φ₂) := by
  conv_lhs => rw [← act_transitionLevi φ₁ φ₂]
  rw [resIgusaFrame_act, transitionLevi_act_right]

/-- Surjectivity of `resIgusaFrame π` for any surjective ring homomorphism `π` with nilpotent
kernel. -/
theorem resIgusaFrame_surjective_of_ker_isNilpotent {π : R_high →+* R_low}
    (hπ : Function.Surjective π) (hker : ∀ x ∈ RingHom.ker π, IsNilpotent x) (a b : ℕ) :
    Function.Surjective
      (resIgusaFrame π :
        PelIgusaFrame R_high (Fin a → R_high) (Fin b → R_high) a b →
          PelIgusaFrame R_low (Fin a → R_low) (Fin b → R_low) a b) := by
  intro ψ
  obtain ⟨g_high, hg_high⟩ :=
    pelLeviMap_surjective_of_ker_isNilpotent hπ hker a b
      (transitionLevi (stdPelIgusaFrame R_low a b) ψ)
  refine ⟨act (stdPelIgusaFrame R_high a b) g_high, ?_⟩
  rw [resIgusaFrame_act, resIgusaFrame_std, hg_high, act_transitionLevi]

end RingHomPair

@[scoped simp] theorem pelLeviMap_id (R : Type*) [CommRing R] (a b : ℕ) :
    pelLeviMap (RingHom.id R) a b = MonoidHom.id (PelLeviGroup R a b) := by
  ext g : 1
  exact Prod.ext (Units.ext (Matrix.ext fun _ _ ↦ rfl)) (Units.ext (Matrix.ext fun _ _ ↦ rfl))

theorem pelLeviMap_comp {R₃ R₂ R₁ : Type*} [CommRing R₃] [CommRing R₂] [CommRing R₁]
    (π₂ : R₂ →+* R₁) (π₁ : R₃ →+* R₂) (a b : ℕ) :
    pelLeviMap (π₂.comp π₁) a b = (pelLeviMap π₂ a b).comp (pelLeviMap π₁ a b) := by
  ext g : 1
  exact Prod.ext (Units.ext (Matrix.ext fun _ _ ↦ rfl)) (Units.ext (Matrix.ext fun _ _ ↦ rfl))

/-- Identity functoriality of `resIgusaFrame`. -/
@[scoped simp] theorem resIgusaFrame_id {R : Type*} [CommRing R] {a b : ℕ}
    (φ : PelIgusaFrame R (Fin a → R) (Fin b → R) a b) : resIgusaFrame (RingHom.id R) φ = φ := by
  rw [resIgusaFrame_def, pelLeviMap_id, MonoidHom.id_apply, act_transitionLevi]

/-- Tower composition functoriality of `resIgusaFrame`. -/
theorem resIgusaFrame_comp {R₃ R₂ R₁ : Type*} [CommRing R₃] [CommRing R₂] [CommRing R₁]
    (π₂ : R₂ →+* R₁) (π₁ : R₃ →+* R₂) {a b : ℕ}
    (φ : PelIgusaFrame R₃ (Fin a → R₃) (Fin b → R₃) a b) :
    resIgusaFrame (π₂.comp π₁) φ = resIgusaFrame π₂ (resIgusaFrame π₁ φ) := by
  rw [resIgusaFrame_def, pelLeviMap_comp, MonoidHom.comp_apply]
  rw [resIgusaFrame_def π₁ φ, resIgusaFrame_def π₂, transitionLevi_act_right]

section ScalarExtension

variable {R_high : Type*} [CommRing R_high] (R_low : Type*) [CommRing R_low] [Algebra R_high R_low]
variable {MPlus MMinus : Type*} [AddCommGroup MPlus] [Module R_high MPlus]
  [AddCommGroup MMinus] [Module R_high MMinus] {a b : ℕ}

/-- Coordinate-free scalar extension of a PEL Igusa frame on `(MPlus, MMinus)` to
`(R_low ⊗[R_high] MPlus, R_low ⊗[R_high] MMinus)` along an `R_high`-algebra `R_low`. -/
noncomputable def baseChangeIgusaFrame (φ : PelIgusaFrame R_high MPlus MMinus a b) :
    PelIgusaFrame R_low (R_low ⊗[R_high] MPlus) (R_low ⊗[R_high] MMinus) a b where
  trivPlus := (TensorProduct.piScalarRight R_high R_low R_low (Fin a)).symm.trans
    (φ.trivPlus.baseChange R_high R_low (Fin a → R_high) MPlus)
  trivMinus := (TensorProduct.piScalarRight R_high R_low R_low (Fin b)).symm.trans
    (φ.trivMinus.baseChange R_high R_low (Fin b → R_high) MMinus)

/-- Definitional unfolding of `baseChangeIgusaFrame`. -/
theorem baseChangeIgusaFrame_def (φ : PelIgusaFrame R_high MPlus MMinus a b) :
    baseChangeIgusaFrame R_low φ =
      ⟨(TensorProduct.piScalarRight R_high R_low R_low (Fin a)).symm.trans
          (φ.trivPlus.baseChange R_high R_low (Fin a → R_high) MPlus),
        (TensorProduct.piScalarRight R_high R_low R_low (Fin b)).symm.trans
          (φ.trivMinus.baseChange R_high R_low (Fin b → R_high) MMinus)⟩ := rfl

private lemma baseChange_component_act {M : Type*} [AddCommGroup M] [Module R_high M] {d : ℕ}
    (e : (Fin d → R_high) ≃ₗ[R_high] M) (u : (Matrix (Fin d) (Fin d) R_high)ˣ) :
    (TensorProduct.piScalarRight R_high R_low R_low (Fin d)).symm.trans
        (((matrixUnitLinearEquiv u).trans e).baseChange R_high R_low (Fin d → R_high) M) =
      (matrixUnitLinearEquiv
          (Units.map (RingHom.mapMatrix (algebraMap R_high R_low)).toMonoidHom u)).trans
        ((TensorProduct.piScalarRight R_high R_low R_low (Fin d)).symm.trans
          (e.baseChange R_high R_low (Fin d → R_high) M)) := by
  apply LinearEquiv.toLinearMap_inj.mp
  ext i
  change (((matrixUnitLinearEquiv u).trans e).baseChange R_high R_low (Fin d → R_high) M)
      ((TensorProduct.piScalarRight R_high R_low R_low (Fin d)).symm (Pi.single i (1 : R_low))) =
    (e.baseChange R_high R_low (Fin d → R_high) M)
      ((TensorProduct.piScalarRight R_high R_low R_low (Fin d)).symm
        (matrixUnitLinearEquiv
          (Units.map (RingHom.mapMatrix (algebraMap R_high R_low)).toMonoidHom u)
          (Pi.single i (1 : R_low))))
  rw [TensorProduct.piScalarRight_symm_single]
  change ((1 : R_low) ⊗ₜ[R_high] e ((u : Matrix (Fin d) (Fin d) R_high) *ᵥ Pi.single i 1)) = _
  have hvec_high : (u : Matrix (Fin d) (Fin d) R_high) *ᵥ Pi.single i (1 : R_high) =
      ∑ j : Fin d, (u : Matrix (Fin d) (Fin d) R_high) j i • Pi.single j (1 : R_high) := by
    ext k
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  have hvec_low :
      matrixUnitLinearEquiv (Units.map (RingHom.mapMatrix (algebraMap R_high R_low)).toMonoidHom u)
          (Pi.single i (1 : R_low)) =
        ∑ j : Fin d, algebraMap R_high R_low ((u : Matrix (Fin d) (Fin d) R_high) j i) •
          Pi.single j (1 : R_low) := by
    ext k
    simp [matrixUnitLinearEquiv_apply, Matrix.mulVec, dotProduct, Pi.single_apply,
      Algebra.smul_def]
  rw [hvec_high, map_sum, TensorProduct.tmul_sum, hvec_low, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, ← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
  rw [map_smul, map_smul, TensorProduct.piScalarRight_symm_single]
  change algebraMap R_high R_low ((u : Matrix (Fin d) (Fin d) R_high) j i) ⊗ₜ[R_high]
      e (Pi.single j 1) =
    algebraMap R_high R_low ((u : Matrix (Fin d) (Fin d) R_high) j i) •
      ((1 : R_low) ⊗ₜ[R_high] e (Pi.single j 1))
  rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]

/-- Right PEL Levi equivariance of coordinate-free scalar extension `baseChangeIgusaFrame`. -/
theorem baseChangeIgusaFrame_act (φ : PelIgusaFrame R_high MPlus MMinus a b)
    (g : PelLeviGroup R_high a b) :
    baseChangeIgusaFrame R_low (act φ g) =
      act (baseChangeIgusaFrame R_low φ) (pelLeviMap (algebraMap R_high R_low) a b g) :=
  PelIgusaFrame.ext (baseChange_component_act R_low φ.trivPlus g.1)
    (baseChange_component_act R_low φ.trivMinus g.2)

/-- Surjectivity of `baseChangeIgusaFrame R_low` whenever `algebraMap R_high R_low` is surjective
with nilpotent kernel and `(MPlus, MMinus)` admits at least one `R_high`-Igusa frame. -/
theorem baseChangeIgusaFrame_surjective_of_ker_isNilpotent
    (hπ : Function.Surjective (algebraMap R_high R_low))
    (hker : ∀ x ∈ RingHom.ker (algebraMap R_high R_low), IsNilpotent x)
    (hne : Nonempty (PelIgusaFrame R_high MPlus MMinus a b)) :
    Function.Surjective
      (baseChangeIgusaFrame R_low :
        PelIgusaFrame R_high MPlus MMinus a b →
          PelIgusaFrame R_low (R_low ⊗[R_high] MPlus) (R_low ⊗[R_high] MMinus) a b) := by
  rcases hne with ⟨φ₀⟩
  intro ψ
  obtain ⟨g_high, hg_high⟩ :=
    pelLeviMap_surjective_of_ker_isNilpotent hπ hker a b
      (transitionLevi (baseChangeIgusaFrame R_low φ₀) ψ)
  refine ⟨act φ₀ g_high, ?_⟩
  rw [baseChangeIgusaFrame_act, hg_high, act_transitionLevi]

end ScalarExtension

/-- For every `p : ℕ` and `1 ≤ n ≤ m`, every element of the kernel of
`ZMod.castHom (pow_dvd_pow p hnm) (ZMod (p ^ n))` is nilpotent (`x ^ m = 0`). -/
theorem isNilpotent_of_mem_ker_zmod_castHom (p : ℕ) {n m : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m)
    {x : ZMod (p ^ m)}
    (hx : x ∈ RingHom.ker (ZMod.castHom (pow_dvd_pow p hnm) (ZMod (p ^ n)))) :
    IsNilpotent x := by
  obtain ⟨z, rfl⟩ := ZMod.intCast_surjective x
  rw [RingHom.mem_ker, map_intCast] at hx
  obtain ⟨q, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd z (p ^ n)).mp hx
  refine ⟨m, ?_⟩
  rw [← Int.cast_pow]
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ m)).mpr
  push_cast
  rw [mul_pow, ← pow_mul]
  exact dvd_mul_of_dvd_left (pow_dvd_pow (p : ℤ) (Nat.le_mul_of_pos_left m hn)) (q ^ m)

/-- Surjectivity of `pelLeviMap` across `ZMod (p ^ m) →+* ZMod (p ^ n)` for `1 ≤ n ≤ m`. -/
theorem pelLeviMap_zmod_pow_surjective (p : ℕ) {n m : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) (a b : ℕ) :
    Function.Surjective (pelLeviMap (ZMod.castHom (pow_dvd_pow p hnm) (ZMod (p ^ n))) a b) :=
  pelLeviMap_surjective_of_ker_isNilpotent (ZMod.castHom_surjective (pow_dvd_pow p hnm))
    (fun _ hx ↦ isNilpotent_of_mem_ker_zmod_castHom p hn hnm hx) a b

/-- Surjectivity of PEL Igusa level transitions across `ZMod (p ^ m) →+* ZMod (p ^ n)` for all
`p : ℕ`, `1 ≤ n ≤ m`, and split signatures `(a, b)`. -/
theorem igusaTransition_surjective (p : ℕ) {n m : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) (a b : ℕ) :
    Function.Surjective
      (resIgusaFrame (ZMod.castHom (pow_dvd_pow p hnm) (ZMod (p ^ n))) :
        PelIgusaFrame (ZMod (p ^ m)) (Fin a → ZMod (p ^ m)) (Fin b → ZMod (p ^ m)) a b →
          PelIgusaFrame (ZMod (p ^ n)) (Fin a → ZMod (p ^ n)) (Fin b → ZMod (p ^ n)) a b) :=
  resIgusaFrame_surjective_of_ker_isNilpotent (ZMod.castHom_surjective (pow_dvd_pow p hnm))
    (fun _ hx ↦ isNilpotent_of_mem_ker_zmod_castHom p hn hnm hx) a b

/-- Compatibility of `ZMod` prime-power tower transitions across `1 ≤ n ≤ m ≤ k`. -/
theorem resIgusaFrame_zmod_pow_comp (p : ℕ) {n m k : ℕ} (hnm : n ≤ m) (hmk : m ≤ k) {a b : ℕ}
    (φ : PelIgusaFrame (ZMod (p ^ k)) (Fin a → ZMod (p ^ k)) (Fin b → ZMod (p ^ k)) a b) :
    resIgusaFrame (ZMod.castHom (pow_dvd_pow p (le_trans hnm hmk)) (ZMod (p ^ n))) φ =
      resIgusaFrame (ZMod.castHom (pow_dvd_pow p hnm) (ZMod (p ^ n)))
        (resIgusaFrame (ZMod.castHom (pow_dvd_pow p hmk) (ZMod (p ^ m))) φ) := by
  rw [← resIgusaFrame_comp, ZMod.castHom_comp]

end TowerTransitions

/-! ### 3. Principal Igusa Congruence Kernels, Unipotent Parametrization & Determinant Characters -/

section CongruenceAndDeterminant

section CongruenceRingHom

variable {R_high R_low : Type*} [CommRing R_high] [CommRing R_low]

/-- The principal Igusa congruence kernel of `pelLeviMap π a b`. -/
def pelCongruenceKer (π : R_high →+* R_low) (a b : ℕ) : Subgroup (PelLeviGroup R_high a b) :=
  (pelLeviMap π a b).ker

/-- Definitional unfolding of `pelCongruenceKer`. -/
theorem pelCongruenceKer_def (π : R_high →+* R_low) (a b : ℕ) :
    pelCongruenceKer π a b = (pelLeviMap π a b).ker := rfl

/-- Scoped `Subgroup.Normal` instance for `pelCongruenceKer π a b`. -/
scoped instance instNormalPelCongruenceKer (π : R_high →+* R_low) (a b : ℕ) :
    (pelCongruenceKer π a b).Normal := (pelLeviMap π a b).normal_ker

/-- `pelCongruenceKer π a b` is normal in `PelLeviGroup R_high a b`. -/
theorem pelCongruenceKer_normal (π : R_high →+* R_low) (a b : ℕ) :
    (pelCongruenceKer π a b).Normal := (pelLeviMap π a b).normal_ker

private lemma unitsMap_mapMatrix_eq_one_iff (π : R_high →+* R_low) {d : ℕ}
    (u : (Matrix (Fin d) (Fin d) R_high)ˣ) :
    Units.map (RingHom.mapMatrix π).toMonoidHom u = 1 ↔
      ∀ i j : Fin d, ((u : Matrix (Fin d) (Fin d) R_high) - 1) i j ∈ RingHom.ker π := by
  constructor
  · intro hu i j
    have hm : (RingHom.mapMatrix π) (u : Matrix (Fin d) (Fin d) R_high) = 1 :=
      congrArg Units.val hu
    have hsub : (RingHom.mapMatrix π) ((u : Matrix (Fin d) (Fin d) R_high) - 1) = 0 := by
      rw [map_sub, map_one, hm, sub_self]
    exact congrFun (congrFun hsub i) j
  · intro hent
    apply Units.ext
    have hsub : (RingHom.mapMatrix π) ((u : Matrix (Fin d) (Fin d) R_high) - 1) = 0 :=
      Matrix.ext hent
    rwa [map_sub, map_one, sub_eq_zero] at hsub

/-- Entrywise congruence characterization: `g ∈ pelCongruenceKer π a b` iff all entries of
`g₁ - 1` and `g₂ - 1` belong to `RingHom.ker π`. -/
theorem mem_pelCongruenceKer_iff {π : R_high →+* R_low} {a b : ℕ} {g : PelLeviGroup R_high a b} :
    g ∈ pelCongruenceKer π a b ↔
      (∀ i j : Fin a, ((g.1 : Matrix (Fin a) (Fin a) R_high) - 1) i j ∈ RingHom.ker π) ∧
        (∀ i j : Fin b, ((g.2 : Matrix (Fin b) (Fin b) R_high) - 1) i j ∈ RingHom.ker π) := by
  change pelLeviMap π a b g = 1 ↔ _
  rw [pelLeviMap_apply, Prod.ext_iff]
  exact and_congr (unitsMap_mapMatrix_eq_one_iff π g.1) (unitsMap_mapMatrix_eq_one_iff π g.2)

/-- For any `g ∈ pelCongruenceKer π a b`, acting by `g` preserves `resIgusaFrame π φ`. -/
theorem resIgusaFrame_act_of_mem_pelCongruenceKer {π : R_high →+* R_low} {a b : ℕ}
    (φ : PelIgusaFrame R_high (Fin a → R_high) (Fin b → R_high) a b)
    {g : PelLeviGroup R_high a b} (hg : g ∈ pelCongruenceKer π a b) :
    resIgusaFrame π (act φ g) = resIgusaFrame π φ := by
  have hg1 : pelLeviMap π a b g = 1 := hg
  rw [resIgusaFrame_act, hg1, act_one]

/-- Two standard-model frames over `R_high` have equal reduction over `R_low` iff their transition
Levi element lies in `pelCongruenceKer π a b`. -/
theorem resIgusaFrame_eq_iff_transitionLevi_mem (π : R_high →+* R_low) {a b : ℕ}
    (φ₁ φ₂ : PelIgusaFrame R_high (Fin a → R_high) (Fin b → R_high) a b) :
    resIgusaFrame π φ₁ = resIgusaFrame π φ₂ ↔
      transitionLevi φ₁ φ₂ ∈ pelCongruenceKer π a b := by
  change resIgusaFrame π φ₁ = resIgusaFrame π φ₂ ↔
    pelLeviMap π a b (transitionLevi φ₁ φ₂) = 1
  rw [← transitionLevi_resIgusaFrame]
  constructor
  · intro h
    rw [h, transitionLevi_self]
  · intro h
    have hact := act_transitionLevi (resIgusaFrame π φ₁) (resIgusaFrame π φ₂)
    rwa [h, act_one] at hact

/-- When `RingHom.ker π` consists of nilpotent elements, `1 + E` is invertible in
`Matrix (Fin d) (Fin d) R_high` whenever all entries of `E` belong to `RingHom.ker π`. -/
theorem isUnit_one_add_matrix_of_ker_isNilpotent {π : R_high →+* R_low}
    (hker : ∀ x ∈ RingHom.ker π, IsNilpotent x) {d : ℕ}
    {E : Matrix (Fin d) (Fin d) R_high} (hE : ∀ i j : Fin d, E i j ∈ RingHom.ker π) :
    IsUnit (1 + E) := by
  have hmapE : (RingHom.mapMatrix π) E = 0 := Matrix.ext hE
  have hmap1E : (RingHom.mapMatrix π) (1 + E) = 1 := by rw [map_add, map_one, hmapE, add_zero]
  have hdet_mem : (1 + E).det - 1 ∈ RingHom.ker π := by
    rw [RingHom.mem_ker, map_sub, map_one, RingHom.map_det, hmap1E, Matrix.det_one, sub_self]
  have hdet_unit : IsUnit (1 + E).det := by
    have hu := (hker ((1 + E).det - 1) hdet_mem).isUnit_one_add
    rwa [add_sub_cancel] at hu
  exact (Matrix.isUnit_iff_isUnit_det (1 + E)).mpr hdet_unit

/-- Invertible `d × d` matrix `1 + E` associated to `E : Fin d → Fin d → RingHom.ker π` when
`RingHom.ker π` consists of nilpotent elements. -/
noncomputable def unitOfKerEntries {π : R_high →+* R_low}
    (hker : ∀ x ∈ RingHom.ker π, IsNilpotent x) {d : ℕ}
    (E : Fin d → Fin d → RingHom.ker π) : (Matrix (Fin d) (Fin d) R_high)ˣ :=
  (isUnit_one_add_matrix_of_ker_isNilpotent hker
    (E := Matrix.of fun i j ↦ (E i j : R_high)) (fun i j ↦ (E i j).2)).unit

theorem val_unitOfKerEntries {π : R_high →+* R_low}
    (hker : ∀ x ∈ RingHom.ker π, IsNilpotent x) {d : ℕ} (E : Fin d → Fin d → RingHom.ker π) :
    ((unitOfKerEntries hker E : (Matrix (Fin d) (Fin d) R_high)ˣ) :
      Matrix (Fin d) (Fin d) R_high) = 1 + Matrix.of fun i j ↦ (E i j : R_high) :=
  IsUnit.unit_spec _

/-- Entrywise identity `(unitOfKerEntries hker E - 1) i j = E i j`. -/
theorem unitOfKerEntries_sub_one_apply {π : R_high →+* R_low}
    (hker : ∀ x ∈ RingHom.ker π, IsNilpotent x) {d : ℕ}
    (E : Fin d → Fin d → RingHom.ker π) (i j : Fin d) :
    ((unitOfKerEntries hker E : Matrix (Fin d) (Fin d) R_high) - 1) i j = (E i j : R_high) := by
  rw [val_unitOfKerEntries, add_sub_cancel_left]
  rfl

/-- Unipotent matrix parametrization of `pelCongruenceKer π a b` when `RingHom.ker π` consists of
nilpotent elements, sending `g = (g₁, g₂)` to `(g₁ - 1, g₂ - 1)`. -/
noncomputable def pelCongruenceKerEquiv {π : R_high →+* R_low}
    (hker : ∀ x ∈ RingHom.ker π, IsNilpotent x) (a b : ℕ) :
    pelCongruenceKer π a b ≃
      (Fin a → Fin a → RingHom.ker π) × (Fin b → Fin b → RingHom.ker π) where
  toFun g :=
    (fun i j ↦ ⟨((g.1.1 : Matrix (Fin a) (Fin a) R_high) - 1) i j,
        (mem_pelCongruenceKer_iff.mp g.2).1 i j⟩,
      fun i j ↦ ⟨((g.1.2 : Matrix (Fin b) (Fin b) R_high) - 1) i j,
        (mem_pelCongruenceKer_iff.mp g.2).2 i j⟩)
  invFun E :=
    ⟨(unitOfKerEntries hker E.1, unitOfKerEntries hker E.2), mem_pelCongruenceKer_iff.mpr
      ⟨fun i j ↦ by
          rw [unitOfKerEntries_sub_one_apply]
          exact (E.1 i j).2,
        fun i j ↦ by
          rw [unitOfKerEntries_sub_one_apply]
          exact (E.2 i j).2⟩⟩
  left_inv g := Subtype.ext (Prod.ext
    (Units.ext (by
      rw [val_unitOfKerEntries]
      ext i j
      simp))
    (Units.ext (by
      rw [val_unitOfKerEntries]
      ext i j
      simp)))
  right_inv E :=
    Prod.ext
      (funext fun i ↦ funext fun j ↦ Subtype.ext (unitOfKerEntries_sub_one_apply hker E.1 i j))
      (funext fun i ↦ funext fun j ↦ Subtype.ext (unitOfKerEntries_sub_one_apply hker E.2 i j))

theorem pelCongruenceKerEquiv_apply_fst {π : R_high →+* R_low}
    (hker : ∀ x ∈ RingHom.ker π, IsNilpotent x) {a b : ℕ}
    (g : pelCongruenceKer π a b) (i j : Fin a) :
    ((pelCongruenceKerEquiv hker a b g).1 i j : R_high) =
      ((g.1.1 : Matrix (Fin a) (Fin a) R_high) - 1) i j := rfl

theorem pelCongruenceKerEquiv_apply_snd {π : R_high →+* R_low}
    (hker : ∀ x ∈ RingHom.ker π, IsNilpotent x) {a b : ℕ}
    (g : pelCongruenceKer π a b) (i j : Fin b) :
    ((pelCongruenceKerEquiv hker a b g).2 i j : R_high) =
      ((g.1.2 : Matrix (Fin b) (Fin b) R_high) - 1) i j := rfl

/-- Over a ring homomorphism `π` whose kernel satisfies `x * y = 0` for all `x, y ∈ RingHom.ker π`,
unipotent perturbations linearize multiplication: `(1 + E₁) * (1 + E₂) = 1 + E₁ + E₂`. -/
theorem one_add_mul_one_add_of_ker_sq_zero {π : R_high →+* R_low}
    (hsq : ∀ x ∈ RingHom.ker π, ∀ y ∈ RingHom.ker π, x * y = 0) {d : ℕ}
    {E₁ E₂ : Matrix (Fin d) (Fin d) R_high}
    (hE₁ : ∀ i j : Fin d, E₁ i j ∈ RingHom.ker π)
    (hE₂ : ∀ i j : Fin d, E₂ i j ∈ RingHom.ker π) :
    (1 + E₁) * (1 + E₂) = 1 + E₁ + E₂ := by
  have hmul : E₁ * E₂ = 0 := by
    ext i k
    rw [Matrix.mul_apply, Matrix.zero_apply]
    exact Finset.sum_eq_zero fun j _ ↦ hsq (E₁ i j) (hE₁ i j) (E₂ j k) (hE₂ j k)
  rw [add_mul, one_mul, mul_add, mul_one, hmul, add_zero]
  abel

private lemma units_mul_comm_of_ker_sq_zero {π : R_high →+* R_low}
    (hsq : ∀ x ∈ RingHom.ker π, ∀ y ∈ RingHom.ker π, x * y = 0) {d : ℕ}
    {u₁ u₂ : (Matrix (Fin d) (Fin d) R_high)ˣ}
    (hu₁ : ∀ i j : Fin d, ((u₁ : Matrix (Fin d) (Fin d) R_high) - 1) i j ∈ RingHom.ker π)
    (hu₂ : ∀ i j : Fin d, ((u₂ : Matrix (Fin d) (Fin d) R_high) - 1) i j ∈ RingHom.ker π) :
    u₁ * u₂ = u₂ * u₁ := by
  apply Units.ext
  change (u₁ : Matrix (Fin d) (Fin d) R_high) * (u₂ : Matrix (Fin d) (Fin d) R_high) =
    (u₂ : Matrix (Fin d) (Fin d) R_high) * (u₁ : Matrix (Fin d) (Fin d) R_high)
  have eq1 : (u₁ : Matrix (Fin d) (Fin d) R_high) =
      1 + ((u₁ : Matrix (Fin d) (Fin d) R_high) - 1) := (add_sub_cancel 1 _).symm
  have eq2 : (u₂ : Matrix (Fin d) (Fin d) R_high) =
      1 + ((u₂ : Matrix (Fin d) (Fin d) R_high) - 1) := (add_sub_cancel 1 _).symm
  rw [eq1, eq2, one_add_mul_one_add_of_ker_sq_zero hsq hu₁ hu₂,
    one_add_mul_one_add_of_ker_sq_zero hsq hu₂ hu₁]
  abel

/-- When `RingHom.ker π` has square zero, `pelCongruenceKer π a b` is abelian. -/
theorem pelCongruenceKer_mul_comm_of_ker_sq_zero {π : R_high →+* R_low}
    (hsq : ∀ x ∈ RingHom.ker π, ∀ y ∈ RingHom.ker π, x * y = 0) {a b : ℕ}
    (k₁ k₂ : pelCongruenceKer π a b) : k₁ * k₂ = k₂ * k₁ := by
  obtain ⟨h₁a, h₁b⟩ := mem_pelCongruenceKer_iff.mp k₁.2
  obtain ⟨h₂a, h₂b⟩ := mem_pelCongruenceKer_iff.mp k₂.2
  exact Subtype.ext (Prod.ext (units_mul_comm_of_ker_sq_zero hsq h₁a h₂a)
    (units_mul_comm_of_ker_sq_zero hsq h₁b h₂b))

end CongruenceRingHom

/-- Diagonal `d × d` matrix `diag(r, 1, …, 1)` modifying entry `(0, 0)` when `1 ≤ d`. -/
def diagFirstMatrix {R : Type*} [CommRing R] {d : ℕ} (hd : 1 ≤ d) (r : R) :
    Matrix (Fin d) (Fin d) R :=
  Matrix.diagonal (Function.update (fun _ : Fin d ↦ (1 : R)) ⟨0, hd⟩ r)

@[scoped simp] theorem diagFirstMatrix_one {R : Type*} [CommRing R] {d : ℕ} (hd : 1 ≤ d) :
    diagFirstMatrix hd (1 : R) = 1 := by
  rw [diagFirstMatrix, Function.update_eq_self_iff.mpr rfl, Matrix.diagonal_one]

theorem diagFirstMatrix_mul {R : Type*} [CommRing R] {d : ℕ} (hd : 1 ≤ d) (r s : R) :
    diagFirstMatrix hd r * diagFirstMatrix hd s = diagFirstMatrix hd (r * s) := by
  rw [diagFirstMatrix, diagFirstMatrix, diagFirstMatrix, Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  by_cases hi : i = ⟨0, hd⟩
  · subst hi
    simp
  · simp [hi]

theorem det_diagFirstMatrix {R : Type*} [CommRing R] {d : ℕ} (hd : 1 ≤ d) (r : R) :
    (diagFirstMatrix hd r).det = r := by
  rw [diagFirstMatrix, Matrix.det_diagonal]
  rw [Finset.prod_update_of_mem (Finset.mem_univ (⟨0, hd⟩ : Fin d))]
  simp

section DetChar

variable (R : Type*) [CommRing R]

/-- The PEL Levi determinant character `PelLeviGroup R a b →* Rˣ × Rˣ` sending `(g₁, g₂)` to
`(det g₁, det g₂)`. -/
def pelDetChar (a b : ℕ) : PelLeviGroup R a b →* Rˣ × Rˣ :=
  MonoidHom.prodMap (Units.map Matrix.detMonoidHom) (Units.map Matrix.detMonoidHom)

/-- Definitional unfolding of `pelDetChar`. -/
theorem pelDetChar_def (a b : ℕ) :
    pelDetChar R a b =
      MonoidHom.prodMap (Units.map Matrix.detMonoidHom) (Units.map Matrix.detMonoidHom) := rfl

theorem pelDetChar_apply {a b : ℕ} (g : PelLeviGroup R a b) :
    pelDetChar R a b g =
      (Units.map Matrix.detMonoidHom g.1, Units.map Matrix.detMonoidHom g.2) := rfl

theorem val_fst_pelDetChar {a b : ℕ} (g : PelLeviGroup R a b) :
    ((pelDetChar R a b g).1 : R) = (g.1 : Matrix (Fin a) (Fin a) R).det := rfl

theorem val_snd_pelDetChar {a b : ℕ} (g : PelLeviGroup R a b) :
    ((pelDetChar R a b g).2 : R) = (g.2 : Matrix (Fin b) (Fin b) R).det := rfl

/-- The special PEL Levi subgroup `SL_a(R) × SL_b(R) = ker(pelDetChar R a b)`. -/
def pelSpecialLeviSubgroup (a b : ℕ) : Subgroup (PelLeviGroup R a b) := (pelDetChar R a b).ker

/-- Scoped `Subgroup.Normal` instance for `pelSpecialLeviSubgroup R a b`. -/
scoped instance instNormalPelSpecialLeviSubgroup (a b : ℕ) :
    (pelSpecialLeviSubgroup R a b).Normal := (pelDetChar R a b).normal_ker

/-- Multiplicative embedding `Rˣ →* (Matrix (Fin d) (Fin d) R)ˣ` placing a unit at `(0, 0)`. -/
def diagFirstUnitHom {d : ℕ} (hd : 1 ≤ d) : Rˣ →* (Matrix (Fin d) (Fin d) R)ˣ where
  toFun u :=
    { val := diagFirstMatrix hd (u : R)
      inv := diagFirstMatrix hd ((u⁻¹ : Rˣ) : R)
      val_inv := by rw [diagFirstMatrix_mul, Units.mul_inv, diagFirstMatrix_one]
      inv_val := by rw [diagFirstMatrix_mul, Units.inv_mul, diagFirstMatrix_one] }
  map_one' := Units.ext (diagFirstMatrix_one hd)
  map_mul' u v := Units.ext (diagFirstMatrix_mul hd (u : R) (v : R)).symm

/-- Canonical diagonal homomorphism `Rˣ × Rˣ →* PelLeviGroup R a b` splitting `pelDetChar`. -/
def pelDetSection {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) : Rˣ × Rˣ →* PelLeviGroup R a b :=
  MonoidHom.prodMap (diagFirstUnitHom R ha) (diagFirstUnitHom R hb)

theorem pelDetChar_pelDetSection {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (u : Rˣ × Rˣ) :
    pelDetChar R a b (pelDetSection R ha hb u) = u := by
  apply Prod.ext
  · apply Units.ext
    change (diagFirstMatrix ha (u.1 : R)).det = (u.1 : R)
    exact det_diagFirstMatrix ha (u.1 : R)
  · apply Units.ext
    change (diagFirstMatrix hb (u.2 : R)).det = (u.2 : R)
    exact det_diagFirstMatrix hb (u.2 : R)

theorem pelDetChar_comp_pelDetSection {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (pelDetChar R a b).comp (pelDetSection R ha hb) = MonoidHom.id (Rˣ × Rˣ) :=
  MonoidHom.ext (pelDetChar_pelDetSection R ha hb)

/-- Whenever `1 ≤ a` and `1 ≤ b`, `pelDetChar R a b` is surjective over any commutative ring `R`. -/
theorem pelDetChar_surjective {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    Function.Surjective (pelDetChar R a b) :=
  fun u ↦ ⟨pelDetSection R ha hb u, pelDetChar_pelDetSection R ha hb u⟩

/-- Sharpness of `1 ≤ a`: when `a = 0` and `Rˣ` is nontrivial, `pelDetChar R 0 b` is not
surjective because every `0 × 0` matrix has determinant `1`. -/
theorem not_surjective_pelDetChar_zero_left [Nontrivial Rˣ] (b : ℕ) :
    ¬ Function.Surjective (pelDetChar R 0 b) := by
  intro hsurj
  obtain ⟨u, hu⟩ := exists_ne (1 : Rˣ)
  obtain ⟨g, hg⟩ := hsurj (u, 1)
  have hdet : ((pelDetChar R 0 b g).1 : R) = 1 := by
    rw [val_fst_pelDetChar]
    exact Matrix.det_isEmpty
  rw [hg] at hdet
  exact hu (Units.ext hdet)

/-- Sharpness of `1 ≤ b`: when `b = 0` and `Rˣ` is nontrivial, `pelDetChar R a 0` is not
surjective. -/
theorem not_surjective_pelDetChar_zero_right [Nontrivial Rˣ] (a : ℕ) :
    ¬ Function.Surjective (pelDetChar R a 0) := by
  intro hsurj
  obtain ⟨u, hu⟩ := exists_ne (1 : Rˣ)
  obtain ⟨g, hg⟩ := hsurj (1, u)
  have hdet : ((pelDetChar R a 0 g).2 : R) = 1 := by
    rw [val_snd_pelDetChar]
    exact Matrix.det_isEmpty
  rw [hg] at hdet
  exact hu (Units.ext hdet)

end DetChar

/-- Membership in `pelSpecialLeviSubgroup R a b` holds iff both factors have determinant `1`. -/
theorem mem_pelSpecialLeviSubgroup_iff {R : Type*} [CommRing R] {a b : ℕ}
    {g : PelLeviGroup R a b} :
    g ∈ pelSpecialLeviSubgroup R a b ↔
      (g.1 : Matrix (Fin a) (Fin a) R).det = 1 ∧ (g.2 : Matrix (Fin b) (Fin b) R).det = 1 := by
  change pelDetChar R a b g = 1 ↔ _
  rw [pelDetChar_apply, Prod.ext_iff, Units.ext_iff, Units.ext_iff]
  rfl

/-- Compatibility of `pelDetChar` with ring homomorphisms `π : R_high →+* R_low`. -/
theorem pelDetChar_pelLeviMap {R_high R_low : Type*} [CommRing R_high] [CommRing R_low]
    (π : R_high →+* R_low) (a b : ℕ) (g : PelLeviGroup R_high a b) :
    pelDetChar R_low a b (pelLeviMap π a b g) =
      (Units.map π.toMonoidHom (pelDetChar R_high a b g).1,
        Units.map π.toMonoidHom (pelDetChar R_high a b g).2) :=
  Prod.ext (Units.ext (RingHom.map_det π (g.1 : Matrix (Fin a) (Fin a) R_high)).symm)
    (Units.ext (RingHom.map_det π (g.2 : Matrix (Fin b) (Fin b) R_high)).symm)

private lemma natCard_fin_matrix_fun (d : ℕ) (K : Type*) :
    Nat.card (Fin d → Fin d → K) = Nat.card K ^ (d ^ 2) := by
  rw [Nat.card_pi]
  simp only [Nat.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← pow_mul, ← sq]

/-- Exact cardinality formula `|pelCongruenceKer π a b| = |RingHom.ker π| ^ (a ^ 2 + b ^ 2)`
for any ring homomorphism `π` whose kernel consists of nilpotent elements. -/
theorem natCard_pelCongruenceKer_of_ker_isNilpotent {R_high R_low : Type*}
    [CommRing R_high] [CommRing R_low] {π : R_high →+* R_low}
    (hker : ∀ x ∈ RingHom.ker π, IsNilpotent x) (a b : ℕ) :
    Nat.card (pelCongruenceKer π a b) = (Nat.card (RingHom.ker π)) ^ (a ^ 2 + b ^ 2) := by
  rw [Nat.card_congr (pelCongruenceKerEquiv hker a b), Nat.card_prod]
  rw [natCard_fin_matrix_fun a (RingHom.ker π), natCard_fin_matrix_fun b (RingHom.ker π)]
  rw [← pow_add]

/-- For `N ∣ M`, the kernel of `ZMod.castHom hNM (ZMod N) : ZMod M →+* ZMod N` satisfies
`Nat.card (RingHom.ker _) * N = M`. -/
theorem natCard_ker_zmod_castHom_mul {N M : ℕ} (hNM : N ∣ M) :
    Nat.card (RingHom.ker (ZMod.castHom hNM (ZMod N))) * N = M := by
  let f : ZMod M →+ ZMod N := (ZMod.castHom hNM (ZMod N)).toAddMonoidHom
  have hcard_eq : Nat.card (RingHom.ker (ZMod.castHom hNM (ZMod N))) = Nat.card f.ker := rfl
  have hquot : Nat.card (ZMod M ⧸ f.ker) = N := by
    rw [Nat.card_congr (QuotientAddGroup.quotientKerEquivRange f).toEquiv]
    rw [AddMonoidHom.range_eq_top.mpr (ZMod.castHom_surjective hNM)]
    rw [Nat.card_congr AddSubgroup.topEquiv.toEquiv, Nat.card_zmod]
  have hlag := AddSubgroup.card_mul_index f.ker
  change Nat.card f.ker * Nat.card (ZMod M ⧸ f.ker) = Nat.card (ZMod M) at hlag
  calc
    Nat.card (RingHom.ker (ZMod.castHom hNM (ZMod N))) * N = Nat.card f.ker * N := by
      rw [hcard_eq]
    _ = Nat.card f.ker * Nat.card (ZMod M ⧸ f.ker) := by rw [hquot]
    _ = Nat.card (ZMod M) := hlag
    _ = M := Nat.card_zmod M

/-- For a prime `p` and `n ≤ m`, the kernel of `ZMod.castHom (pow_dvd_pow p hnm) (ZMod (p ^ n))`
has exact cardinality `p ^ (m - n)`. -/
theorem natCard_ker_zmod_castHom_pow (p : ℕ) [Fact p.Prime] {n m : ℕ} (hnm : n ≤ m) :
    Nat.card (RingHom.ker (ZMod.castHom (pow_dvd_pow p hnm) (ZMod (p ^ n)))) = p ^ (m - n) := by
  apply Nat.mul_right_cancel (pow_pos (Fact.out : p.Prime).pos n)
  rw [natCard_ker_zmod_castHom_mul (pow_dvd_pow p hnm), ← pow_add, Nat.sub_add_cancel hnm]

/-- Exact prime-power cardinality formula `p ^ ((m - n) * (a ^ 2 + b ^ 2))` for the congruence
kernel of `ZMod (p ^ m) →+* ZMod (p ^ n)` when `p` is prime and `1 ≤ n ≤ m`. -/
theorem natCard_pelCongruenceKer_zmod_pow (p : ℕ) [Fact p.Prime] {n m : ℕ}
    (hn : 1 ≤ n) (hnm : n ≤ m) (a b : ℕ) :
    Nat.card (pelCongruenceKer (ZMod.castHom (pow_dvd_pow p hnm) (ZMod (p ^ n))) a b) =
      p ^ ((m - n) * (a ^ 2 + b ^ 2)) := by
  rw [natCard_pelCongruenceKer_of_ker_isNilpotent
    (fun _ hx ↦ isNilpotent_of_mem_ker_zmod_castHom p hn hnm hx) a b]
  rw [natCard_ker_zmod_castHom_pow p hnm, ← pow_mul]

/-- Square-zero property of the kernel of `ZMod (p ^ m) →+* ZMod (p ^ n)` whenever `m ≤ 2 * n`. -/
theorem mul_eq_zero_of_mem_ker_zmod_castHom (p : ℕ) {n m : ℕ} (hnm : n ≤ m) (hm2n : m ≤ 2 * n)
    {x y : ZMod (p ^ m)}
    (hx : x ∈ RingHom.ker (ZMod.castHom (pow_dvd_pow p hnm) (ZMod (p ^ n))))
    (hy : y ∈ RingHom.ker (ZMod.castHom (pow_dvd_pow p hnm) (ZMod (p ^ n)))) :
    x * y = 0 := by
  obtain ⟨zx, rfl⟩ := ZMod.intCast_surjective x
  obtain ⟨zy, rfl⟩ := ZMod.intCast_surjective y
  rw [RingHom.mem_ker, map_intCast] at hx hy
  obtain ⟨qx, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd zx (p ^ n)).mp hx
  obtain ⟨qy, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd zy (p ^ n)).mp hy
  rw [← Int.cast_mul]
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ m)).mpr
  push_cast
  have hrearrange :
      (p : ℤ) ^ n * qx * ((p : ℤ) ^ n * qy) = (p : ℤ) ^ (2 * n) * (qx * qy) := by
    rw [two_mul, pow_add]
    ring
  rw [hrearrange]
  exact dvd_mul_of_dvd_left (pow_dvd_pow (p : ℤ) hm2n) (qx * qy)

end CongruenceAndDeterminant

/-! ### 4. Concrete Signature-`(2, 1)` Witnesses & Non-Nilpotent Lifting Counterexample -/

section ConcreteWitnesses

/-- Upper-triangular `2 × 2` matrix `[[c₀₀, c₀₁], [0, c₁₁]]` over a ring `R`. -/
def upperTri2 {R : Type*} [CommRing R] (c₀₀ c₀₁ c₁₁ : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦ match i, j with | 0, 0 => c₀₀ | 0, 1 => c₀₁ | 1, 0 => 0 | 1, 1 => c₁₁

private lemma upperTri2_mul {R : Type*} [CommRing R] (a₀₀ a₀₁ a₁₁ b₀₀ b₀₁ b₁₁ : R) :
    upperTri2 a₀₀ a₀₁ a₁₁ * upperTri2 b₀₀ b₀₁ b₁₁ =
      upperTri2 (a₀₀ * b₀₀) (a₀₀ * b₀₁ + a₀₁ * b₁₁) (a₁₁ * b₁₁) := by
  ext i j
  fin_cases i
  · fin_cases j
    · simp [upperTri2, Matrix.mul_apply, Fin.sum_univ_two]
    · simp [upperTri2, Matrix.mul_apply, Fin.sum_univ_two]
  · fin_cases j
    · simp [upperTri2, Matrix.mul_apply, Fin.sum_univ_two]
    · simp [upperTri2, Matrix.mul_apply, Fin.sum_univ_two]

private lemma upperTri2_one {R : Type*} [CommRing R] : upperTri2 (1 : R) 0 1 = 1 := by
  ext i j
  fin_cases i
  · fin_cases j
    · rfl
    · rfl
  · fin_cases j
    · rfl
    · rfl

/-- Construct an invertible `2 × 2` upper-triangular matrix from verified product equations. -/
def upperTri2Unit {R : Type*} [CommRing R] (a₀₀ a₀₁ a₁₁ b₀₀ b₀₁ b₁₁ : R)
    (h1 : upperTri2 (a₀₀ * b₀₀) (a₀₀ * b₀₁ + a₀₁ * b₁₁) (a₁₁ * b₁₁) = upperTri2 1 0 1)
    (h2 : upperTri2 (b₀₀ * a₀₀) (b₀₀ * a₀₁ + b₀₁ * a₁₁) (b₁₁ * a₁₁) = upperTri2 1 0 1) :
    (Matrix (Fin 2) (Fin 2) R)ˣ where
  val := upperTri2 a₀₀ a₀₁ a₁₁
  inv := upperTri2 b₀₀ b₀₁ b₁₁
  val_inv := by rw [upperTri2_mul, h1, upperTri2_one]
  inv_val := by rw [upperTri2_mul, h2, upperTri2_one]

/-- Construct an invertible `1 × 1` matrix from mutual inverse scalars `x * y = 1`. -/
def mat1Unit {R : Type*} [CommRing R] (x y : R) (hxy : x * y = 1) :
    (Matrix (Fin 1) (Fin 1) R)ˣ where
  val := Matrix.of fun _ _ ↦ x
  inv := Matrix.of fun _ _ ↦ y
  val_inv := Matrix.ext fun i j ↦ by
    fin_cases i
    fin_cases j
    simp [Matrix.mul_apply, hxy]
  inv_val := Matrix.ext fun i j ↦ by
    fin_cases i
    fin_cases j
    have hyx : y * x = 1 := by rw [mul_comm, hxy]
    simp [Matrix.mul_apply, hyx]

/-- Explicit invertible `2 × 2` matrix `[[2, 3], [0, 5]]` over `ZMod 9`. -/
def witnessPlusUnitZMod9 : (Matrix (Fin 2) (Fin 2) (ZMod 9))ˣ :=
  upperTri2Unit (2 : ZMod 9) 3 5 5 6 2 rfl rfl

/-- Explicit invertible `1 × 1` matrix `[4]` over `ZMod 9` with inverse `[7]`. -/
def witnessMinusUnitZMod9 : (Matrix (Fin 1) (Fin 1) (ZMod 9))ˣ :=
  mat1Unit (4 : ZMod 9) 7 (by decide)

/-- Unconditional signature-`(2, 1)` PEL Levi group witness over `ZMod 9`. -/
def witnessLeviZMod9 : PelLeviGroup (ZMod 9) 2 1 := (witnessPlusUnitZMod9, witnessMinusUnitZMod9)

/-- Unconditional non-standard signature-`(2, 1)` PEL Igusa frame over `ZMod 9`. -/
def witnessFrameZMod9 : PelIgusaFrame (ZMod 9) (Fin 2 → ZMod 9) (Fin 1 → ZMod 9) 2 1 :=
  act (stdPelIgusaFrame (ZMod 9) 2 1) witnessLeviZMod9

/-- `witnessLeviZMod9` is non-identity in `PelLeviGroup (ZMod 9) 2 1`. -/
theorem witnessLeviZMod9_ne_one : witnessLeviZMod9 ≠ 1 := by
  intro h
  have h00 : ((witnessLeviZMod9.1 : Matrix (Fin 2) (Fin 2) (ZMod 9)) 0 0) =
      ((1 : Matrix (Fin 2) (Fin 2) (ZMod 9)) 0 0) := by
    rw [h]
    rfl
  exact (by decide : (2 : ZMod 9) ≠ 1) h00

/-- `witnessFrameZMod9` is distinct from `stdPelIgusaFrame (ZMod 9) 2 1`. -/
theorem witnessFrameZMod9_ne_std : witnessFrameZMod9 ≠ stdPelIgusaFrame (ZMod 9) 2 1 := by
  intro h
  apply witnessLeviZMod9_ne_one
  have ht := congrArg (transitionLevi (stdPelIgusaFrame (ZMod 9) 2 1)) h
  rwa [witnessFrameZMod9, transitionLevi_act_right, transitionLevi_self] at ht

/-- Evaluating the determinant character on `witnessLeviZMod9` gives `(1, 4)` over `ZMod 9`. -/
theorem pelDetChar_witnessLeviZMod9 :
    ((pelDetChar (ZMod 9) 2 1 witnessLeviZMod9).1 : ZMod 9) = 1 ∧
      ((pelDetChar (ZMod 9) 2 1 witnessLeviZMod9).2 : ZMod 9) = 4 := by
  constructor
  · change (witnessPlusUnitZMod9 : Matrix (Fin 2) (Fin 2) (ZMod 9)).det = 1
    rw [Matrix.det_fin_two]
    decide
  · change (witnessMinusUnitZMod9 : Matrix (Fin 1) (Fin 1) (ZMod 9)).det = 4
    rw [Matrix.det_fin_one]
    rfl

private lemma isNilpotent_of_mem_ker_zmod_sq {p M : ℕ} (hM : M = p ^ 2) (hpM : p ∣ M)
    {x : ZMod M} (hx : x ∈ RingHom.ker (ZMod.castHom hpM (ZMod p))) : IsNilpotent x := by
  obtain ⟨z, rfl⟩ := ZMod.intCast_surjective x
  rw [RingHom.mem_ker, map_intCast] at hx
  obtain ⟨q, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd z p).mp hx
  refine ⟨2, ?_⟩
  rw [← Int.cast_pow]
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ M).mpr
  subst hM
  push_cast
  exact ⟨q ^ 2, by ring⟩

/-- Nilpotency of every element in `RingHom.ker (ZMod 9 →+* ZMod 3)`. -/
theorem isNilpotent_of_mem_ker_zmod9_zmod3 {x : ZMod 9}
    (hx : x ∈ RingHom.ker (ZMod.castHom (by decide : 3 ∣ 9) (ZMod 3))) : IsNilpotent x :=
  isNilpotent_of_mem_ker_zmod_sq (by decide : 9 = 3 ^ 2) (by decide : 3 ∣ 9) hx

/-- Exact congruence kernel size `3 ^ (4 + 1) = 243` for signature `(2, 1)` along
`ZMod 9 →+* ZMod 3`. -/
theorem natCard_pelCongruenceKer_zmod9_zmod3_sig21 :
    Nat.card (pelCongruenceKer (ZMod.castHom (by decide : 3 ∣ 9) (ZMod 3)) 2 1) = 243 := by
  rw [natCard_pelCongruenceKer_of_ker_isNilpotent
    (fun _ hx ↦ isNilpotent_of_mem_ker_zmod9_zmod3 hx) 2 1]
  have hker3 : Nat.card (RingHom.ker (ZMod.castHom (by decide : 3 ∣ 9) (ZMod 3))) = 3 := by
    apply Nat.mul_right_cancel (by decide : 0 < 3)
    rw [natCard_ker_zmod_castHom_mul (by decide : 3 ∣ 9)]
  rw [hker3]
  norm_num

/-- Explicit congruence `2 × 2` matrix `[[6, 5], [0, 1]]` over `ZMod 25`. -/
def witnessCongruencePlusZMod25 : (Matrix (Fin 2) (Fin 2) (ZMod 25))ˣ :=
  upperTri2Unit (6 : ZMod 25) 5 1 21 20 1 rfl rfl

/-- Explicit congruence `1 × 1` matrix `[6]` over `ZMod 25` with inverse `[21]`. -/
def witnessCongruenceMinusZMod25 : (Matrix (Fin 1) (Fin 1) (ZMod 25))ˣ :=
  mat1Unit (6 : ZMod 25) 21 (by decide)

/-- Nontrivial congruence element in `pelCongruenceKer (ZMod 25 →+* ZMod 5) 2 1`. -/
def witnessCongruenceZMod25 :
    pelCongruenceKer (ZMod.castHom (by decide : 5 ∣ 25) (ZMod 5)) 2 1 :=
  ⟨(witnessCongruencePlusZMod25, witnessCongruenceMinusZMod25), by
    rw [mem_pelCongruenceKer_iff]
    constructor
    · intro i j
      rw [RingHom.mem_ker]
      fin_cases i
      · fin_cases j
        · decide
        · decide
      · fin_cases j
        · decide
        · decide
    · intro i j
      rw [RingHom.mem_ker]
      fin_cases i
      fin_cases j
      decide⟩

/-- `witnessCongruenceZMod25` is non-identity in `pelCongruenceKer (ZMod 25 →+* ZMod 5) 2 1`. -/
theorem witnessCongruenceZMod25_ne_one : witnessCongruenceZMod25 ≠ 1 := by
  intro h
  have h00 : ((witnessCongruenceZMod25.1.1 : Matrix (Fin 2) (Fin 2) (ZMod 25)) 0 0) =
      ((1 : Matrix (Fin 2) (Fin 2) (ZMod 25)) 0 0) := by
    rw [h]
    rfl
  exact (by decide : (6 : ZMod 25) ≠ 1) h00

/-- Nilpotency of every element in `RingHom.ker (ZMod 25 →+* ZMod 5)`. -/
theorem isNilpotent_of_mem_ker_zmod25_zmod5 {x : ZMod 25}
    (hx : x ∈ RingHom.ker (ZMod.castHom (by decide : 5 ∣ 25) (ZMod 5))) : IsNilpotent x :=
  isNilpotent_of_mem_ker_zmod_sq (by decide : 25 = 5 ^ 2) (by decide : 5 ∣ 25) hx

/-- Surjectivity of signature-`(2, 1)` Igusa frame reduction along `ZMod 25 →+* ZMod 5`. -/
theorem resIgusaFrame_zmod25_zmod5_surjective :
    Function.Surjective
      (resIgusaFrame (ZMod.castHom (by decide : 5 ∣ 25) (ZMod 5)) :
        PelIgusaFrame (ZMod 25) (Fin 2 → ZMod 25) (Fin 1 → ZMod 25) 2 1 →
          PelIgusaFrame (ZMod 5) (Fin 2 → ZMod 5) (Fin 1 → ZMod 5) 2 1) :=
  resIgusaFrame_surjective_of_ker_isNilpotent (ZMod.castHom_surjective (by decide : 5 ∣ 25))
    (fun _ hx ↦ isNilpotent_of_mem_ker_zmod25_zmod5 hx) 2 1

/-- Exact congruence kernel size `5 ^ (4 + 1) = 3125` for signature `(2, 1)` along
`ZMod 25 →+* ZMod 5`. -/
theorem natCard_pelCongruenceKer_zmod25_zmod5_sig21 :
    Nat.card (pelCongruenceKer (ZMod.castHom (by decide : 5 ∣ 25) (ZMod 5)) 2 1) = 3125 := by
  rw [natCard_pelCongruenceKer_of_ker_isNilpotent
    (fun _ hx ↦ isNilpotent_of_mem_ker_zmod25_zmod5 hx) 2 1]
  have hker5 : Nat.card (RingHom.ker (ZMod.castHom (by decide : 5 ∣ 25) (ZMod 5))) = 5 := by
    apply Nat.mul_right_cancel (by decide : 0 < 5)
    rw [natCard_ker_zmod_castHom_mul (by decide : 5 ∣ 25)]
  rw [hker5]
  norm_num

/-- Exact congruence kernel size `5 ^ ((2 - 1) * (2 ^ 2 + 1 ^ 2)) = 3125` via
`natCard_pelCongruenceKer_zmod_pow` at `p = 5, m = 2, n = 1`. -/
theorem natCard_pelCongruenceKer_zmod_five_sq_sig21 :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    Nat.card
      (pelCongruenceKer
        (ZMod.castHom (pow_dvd_pow 5 (by decide : 1 ≤ 2)) (ZMod (5 ^ 1))) 2 1) = 3125 := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  rw [natCard_pelCongruenceKer_zmod_pow 5 (by decide : 1 ≤ 1) (by decide : 1 ≤ 2) 2 1]
  norm_num

/-- The kernel `(5)` of `Int.castRingHom (ZMod 5) : ℤ →+* ZMod 5` is NOT nilpotent. -/
theorem not_forall_isNilpotent_ker_int_zmod5 :
    ¬ ∀ x ∈ RingHom.ker (Int.castRingHom (ZMod 5)), IsNilpotent x := by
  intro hker
  have hmem : (5 : ℤ) ∈ RingHom.ker (Int.castRingHom (ZMod 5)) := by
    rw [RingHom.mem_ker]
    decide
  rcases hker (5 : ℤ) hmem with ⟨k, hk⟩
  exact pow_ne_zero k (by norm_num : (5 : ℤ) ≠ 0) hk

/-- Invertible `1 × 1` matrix `[2]` in `(Matrix (Fin 1) (Fin 1) (ZMod 5))ˣ` with inverse `[3]`. -/
def twoUnitMatZMod5 : (Matrix (Fin 1) (Fin 1) (ZMod 5))ˣ :=
  mat1Unit (2 : ZMod 5) 3 (by decide)

/-- Sharpness counterexample: `twoUnitMatZMod5` in `(Matrix (Fin 1) (Fin 1) (ZMod 5))ˣ` admits no
lift in `(Matrix (Fin 1) (Fin 1) ℤ)ˣ` since `ℤˣ = {1, -1}`. -/
theorem not_exists_lift_twoUnitMatZMod5 :
    ¬ ∃ u : (Matrix (Fin 1) (Fin 1) ℤ)ˣ,
      Units.map (RingHom.mapMatrix (Int.castRingHom (ZMod 5))).toMonoidHom u = twoUnitMatZMod5 := by
  rintro ⟨u, hu⟩
  have hdet_unit : IsUnit ((u : Matrix (Fin 1) (Fin 1) ℤ) 0 0) := by
    have hdu : IsUnit (u : Matrix (Fin 1) (Fin 1) ℤ).det :=
      (Matrix.isUnit_iff_isUnit_det (u : Matrix (Fin 1) (Fin 1) ℤ)).mp u.isUnit
    rwa [Matrix.det_fin_one] at hdu
  have hmap00 : (((u : Matrix (Fin 1) (Fin 1) ℤ) 0 0 : ℤ) : ZMod 5) = (2 : ZMod 5) := by
    have hm := congrArg Units.val hu
    exact congrFun (congrFun hm 0) 0
  rcases Int.isUnit_iff.mp hdet_unit with h1 | hm1
  · rw [h1] at hmap00
    exact (by decide : ((1 : ℤ) : ZMod 5) ≠ 2) hmap00
  · rw [hm1] at hmap00
    exact (by decide : ((-1 : ℤ) : ZMod 5) ≠ 2) hmap00

/-- Entrywise reduction `(Matrix (Fin 1) (Fin 1) ℤ)ˣ →* (Matrix (Fin 1) (Fin 1) (ZMod 5))ˣ` fails
to be surjective when the nilpotent-kernel hypothesis is dropped. -/
theorem not_surjective_map_units_int_zmod5 :
    ¬ Function.Surjective
      (Units.map (RingHom.mapMatrix (Int.castRingHom (ZMod 5))).toMonoidHom :
        (Matrix (Fin 1) (Fin 1) ℤ)ˣ →* (Matrix (Fin 1) (Fin 1) (ZMod 5))ˣ) :=
  fun hsurj ↦ not_exists_lift_twoUnitMatZMod5 (hsurj twoUnitMatZMod5)

/-- Sharpness counterexample: the PEL Levi reduction `pelLeviMap (Int.castRingHom (ZMod 5)) 1 1`
along `ℤ →+* ZMod 5` is NOT surjective. -/
theorem not_surjective_leviMap_int_zmod5 :
    ¬ Function.Surjective (pelLeviMap (Int.castRingHom (ZMod 5)) 1 1) := by
  intro hsurj
  obtain ⟨g, hg⟩ := hsurj (twoUnitMatZMod5, 1)
  exact not_exists_lift_twoUnitMatZMod5 ⟨g.1, congrArg Prod.fst hg⟩

/-- Standard-model PEL Igusa frame reduction `resIgusaFrame (Int.castRingHom (ZMod 5))` in
signature `(1, 1)` is NOT surjective either. -/
theorem not_surjective_resIgusaFrame_int_zmod5 :
    ¬ Function.Surjective
      (resIgusaFrame (Int.castRingHom (ZMod 5)) :
        PelIgusaFrame ℤ (Fin 1 → ℤ) (Fin 1 → ℤ) 1 1 →
          PelIgusaFrame (ZMod 5) (Fin 1 → ZMod 5) (Fin 1 → ZMod 5) 1 1) := by
  intro hsurj
  obtain ⟨φ, hφ⟩ := hsurj (act (stdPelIgusaFrame (ZMod 5) 1 1) (twoUnitMatZMod5, 1))
  rw [resIgusaFrame_def] at hφ
  have heq := act_injective (stdPelIgusaFrame (ZMod 5) 1 1) hφ
  exact not_exists_lift_twoUnitMatZMod5
    ⟨(transitionLevi (stdPelIgusaFrame ℤ 1 1) φ).1, congrArg Prod.fst heq⟩

end ConcreteWitnesses

end UnitaryShimura.OrdinaryIgusaTrivialization.IgusaLevelTower

end
