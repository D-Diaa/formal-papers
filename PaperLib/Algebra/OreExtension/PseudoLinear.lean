module

public import PaperLib.Algebra.OreExtension.Conjugacy
public import PaperLib.Algebra.OreExtension.PetitAlgebra.Basic
public import Mathlib.Data.List.TFAE
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# Pseudo-Linear Transformations, Matrix Skew Similarity, and Companion Evaluation

This module develops the module-theoretic and matrix representation theory of Ore extensions
`R[X; σ, δ]` (`TauCeti.OreExtension σ δ`) over an arbitrary associative unital `k`-algebra
ring `R`:

1. **Pseudo-linear transformations (`PseudoLinearMap`, `pointPLT`, `toOreRingHom`, `evalPLT`)**:
   additive endomorphisms `T : V →+ V` of a left `R`-module satisfying the skew-linearity law
   `T (r • v) = σ r • T v + δ r • v`, their universal ring homomorphisms
   `toOreRingHom T : OreExtension σ δ →+* AddMonoid.End V`, skew polynomial evaluations
   `evalPLT T g v`, and the three-way bijection among `(σ, δ)`-pseudo-linear maps on `V`, unital
   ring homomorphisms `OreExtension σ δ →+* AddMonoid.End V` extending `r • -`, and compatible
   `OreExtension σ δ`-module structures on `V`.
2. **General-ring Lam–Leroy product evaluation formula (`skewEval_pointPLT_one`,
   `skewEval_mul_eq_evalPLT`, `skewConjRing`, `skewEval_mul_unit`)**: the multiplicative identity
   `skewEval a (g * h) = evalPLT (pointPLT σ δ a) g (skewEval a h)` over arbitrary rings `R`,
   together with its `(σ, δ)`-conjugation simplification whenever `skewEval a h` is a unit.
3. **Matrix PLTs, `(σ, δ)`-similarity, and intertwiners (`SigmaDerivation.mapMatrix`,
   `matrixPLT`, `matrixSkewConj`, `IsMatrixSkewSimilar`, `IsMatrixSkewDiag`,
   `intertwine_matrixPLT_iff`, `invariant_matrixPLT_skewSimilar`)**: extension of `(σ, δ)` to
   square matrix rings, row-vector pseudo-linear maps `v ↦ (σ ∘ v) ᵥ* M + (δ ∘ v)`, matrix
   `(σ, δ)`-conjugation and skew-diagonalizability, the matrix intertwiner characterization,
   invariant-submodule transport, and bijectivity equivalence under invertible intertwiners.
4. **Companion matrices, matrix skew evaluation, and Leroy's idealizer criterion
   (`companionMatrix`, `evalMatrix`, `single_one_vecMul_evalMatrix_companionMatrix`,
   `idealizer_companionMatrix_tfae`)**: matrix Lam–Leroy evaluation `evalMatrix σ δ M g`,
   explicit row computation on companion matrices via `PetitAlgebra` reduction modulo a monic `f`,
   Leroy's equivalence among `X ∈ idealizer f`, vanishing of `evalMatrix σ δ (companionMatrix f)`
   on `Ideal.span {f}`, and `evalMatrix σ δ (companionMatrix f) f = 0` when `1 < f.natDegree`,
   alongside positive and sharpness witnesses over `DualNumber ℤ` and `ℤ × ℤ`.

## Main declarations

- `TauCeti.SigmaDerivation.mapMatrix`: entrywise `(σ.mapMatrix)`-derivation on `Matrix ι ι R`.
- `TauCeti.OreExtension.PseudoLinearMap`, `TauCeti.OreExtension.pointPLT`,
  `TauCeti.OreExtension.toOreRingHom`, `TauCeti.OreExtension.evalPLT`,
  `TauCeti.OreExtension.pseudoLinearMapEquivRingHom`,
  `TauCeti.OreExtension.ringHomEquivModule`,
  `TauCeti.OreExtension.pseudoLinearMapEquivModule`: pseudo-linear transformations, their Ore
  evaluation homomorphisms, and the three-way equivalence with compatible
  `OreExtension σ δ`-modules.
- `TauCeti.OreExtension.skewEval_pointPLT_one`, `TauCeti.OreExtension.skewEval_mul_eq_evalPLT`,
  `TauCeti.OreExtension.skewConjRing`, `TauCeti.OreExtension.skewEval_mul_unit`: general-ring
  Lam–Leroy product evaluation formula and unit conjugation identity.
- `TauCeti.OreExtension.matrixPLT`, `TauCeti.OreExtension.matrixSkewConj`,
  `TauCeti.OreExtension.IsMatrixSkewSimilar`, `TauCeti.OreExtension.AreMatrixSkewSimilar`,
  `TauCeti.OreExtension.IsMatrixSkewDiag`, `TauCeti.OreExtension.intertwine_matrixPLT_iff`,
  `TauCeti.OreExtension.invariant_matrixPLT_skewSimilar`: matrix PLTs, `(σ, δ)`-similarity,
  intertwiner equivalence, and invariant submodule transport.
- `TauCeti.OreExtension.companionMatrix`, `TauCeti.OreExtension.evalMatrix`,
  `TauCeti.OreExtension.single_one_vecMul_evalMatrix_companionMatrix`,
  `TauCeti.OreExtension.idealizer_companionMatrix_tfae`: companion matrix evaluation and Leroy's
  idealizer criterion for `1 < f.natDegree`, with twisted witnesses over `DualNumber ℤ` and
  `ℤ × ℤ`.
-/

@[expose] public section

noncomputable section

/-! ### 0. Matrix extensions of `σ`-derivations -/

namespace TauCeti.SigmaDerivation

section Matrix

variable {k R ι : Type*} [CommSemiring k] [Semiring R] [Algebra k R]
  [Fintype ι] [DecidableEq ι] {σ : R →ₐ[k] R}

/-- Entrywise extension of a `σ`-derivation `δ` to square matrices `Matrix ι ι R`, forming a
`(σ.mapMatrix)`-derivation. -/
def mapMatrix (δ : SigmaDerivation σ) : SigmaDerivation (σ.mapMatrix (m := ι)) where
  toLinearMap := δ.toLinearMap.mapMatrix
  leibniz' A B := by
    ext i j
    simp only [LinearMap.mapMatrix_apply, Matrix.map_apply, SigmaDerivation.coe_toLinearMap,
      Matrix.add_apply, Matrix.mul_apply, AlgHom.mapMatrix_apply, map_sum, δ.leibniz,
      Finset.sum_add_distrib]
  map_one' := by
    ext i j
    by_cases hij : i = j <;> simp [hij]

@[simp, grind =]
theorem mapMatrix_apply (δ : SigmaDerivation σ) (A : Matrix ι ι R) (i j : ι) :
    δ.mapMatrix A i j = δ (A i j) :=
  rfl

/-- Underlying matrix formula for `δ.mapMatrix A`. -/
theorem coe_mapMatrix (δ : SigmaDerivation σ) (A : Matrix ι ι R) :
    δ.mapMatrix A = A.map δ :=
  rfl

@[simp]
theorem mapMatrix_zero : (0 : SigmaDerivation σ).mapMatrix (ι := ι) = 0 := by
  ext A i j
  simp

end Matrix

end TauCeti.SigmaDerivation

namespace TauCeti.OreExtension

open scoped Matrix

/-! ### 1. Pseudo-linear transformations, `toOreRingHom`, `evalPLT`, and 3-way equivalence -/

section PseudoLinearMaps

variable {k R : Type*} [CommSemiring k] [Semiring R] [Algebra k R]

/-- A `(σ, δ)`-pseudo-linear transformation on a left `R`-module `V`: an additive endomorphism
`T : V →+ V` satisfying `T (r • v) = σ r • T v + δ r • v` for all `r : R` and `v : V`. -/
structure PseudoLinearMap (σ : R →ₐ[k] R) (δ : SigmaDerivation σ) (V : Type*)
    [AddCommMonoid V] [Module R V] extends V →+ V where
  /-- Skew-linearity law `T (r • v) = σ r • T v + δ r • v`. -/
  map_smul_skew' (r : R) (v : V) : toFun (r • v) = σ r • toFun v + δ r • v

namespace PseudoLinearMap

/-- When `δ = 0`, the zero map `0 : V →+ V` is a `(σ, 0)`-pseudo-linear transformation on `V`. -/
def zero (σ : R →ₐ[k] R) (V : Type*) [AddCommMonoid V] [Module R V] :
    PseudoLinearMap σ (0 : SigmaDerivation σ) V where
  toAddMonoidHom := 0
  map_smul_skew' r v := by simp

variable {σ : R →ₐ[k] R} {δ : SigmaDerivation σ} {V : Type*} [AddCommMonoid V] [Module R V]

instance instFunLike : FunLike (PseudoLinearMap σ δ V) V V where
  coe T := T.toAddMonoidHom
  coe_injective T₁ T₂ h := by
    cases T₁
    cases T₂
    congr 1
    exact DFunLike.coe_injective h

instance instAddMonoidHomClass : AddMonoidHomClass (PseudoLinearMap σ δ V) V V where
  map_add T := T.toAddMonoidHom.map_add
  map_zero T := T.toAddMonoidHom.map_zero

/-- Two pseudo-linear maps are equal if and only if they agree on every vector. -/
@[ext]
theorem ext {T₁ T₂ : PseudoLinearMap σ δ V} (h : ∀ v, T₁ v = T₂ v) : T₁ = T₂ :=
  DFunLike.ext _ _ h

/-- Coercion to `V →+ V` preserves function application. -/
@[simp, grind =]
theorem coe_toAddMonoidHom (T : PseudoLinearMap σ δ V) : ⇑T.toAddMonoidHom = T :=
  rfl

/-- Underlying additive endomorphism determines a pseudo-linear map uniquely. -/
theorem toAddMonoidHom_injective :
    Function.Injective (toAddMonoidHom : PseudoLinearMap σ δ V → (V →+ V)) :=
  fun _ _ h ↦ ext fun v ↦ DFunLike.congr_fun h v

/-- A pseudo-linear map sends `0` to `0`. -/
theorem map_zero (T : PseudoLinearMap σ δ V) : T 0 = 0 :=
  _root_.map_zero T

/-- A pseudo-linear map preserves addition. -/
theorem map_add (T : PseudoLinearMap σ δ V) (u v : V) : T (u + v) = T u + T v :=
  _root_.map_add T u v

/-- Skew-linearity of a pseudo-linear map under `R`-scalar multiplication. -/
@[simp, grind =]
theorem map_smul_skew (T : PseudoLinearMap σ δ V) (r : R) (v : V) :
    T (r • v) = σ r • T v + δ r • v :=
  T.map_smul_skew' r v

instance instZero : Zero (PseudoLinearMap σ (0 : SigmaDerivation σ) V) := ⟨zero σ V⟩

instance instInhabitedZero : Inhabited (PseudoLinearMap σ (0 : SigmaDerivation σ) V) := ⟨0⟩

@[simp, grind =]
theorem zero_apply (v : V) : (0 : PseudoLinearMap σ (0 : SigmaDerivation σ) V) v = 0 :=
  rfl

end PseudoLinearMap

/-- The canonical rank-one `(σ, δ)`-pseudo-linear transformation on `R` associated to `a : R`,
sending `x` to `σ x * a + δ x`. -/
def pointPLT (σ : R →ₐ[k] R) (δ : SigmaDerivation σ) (a : R) : PseudoLinearMap σ δ R where
  toFun x := σ x * a + δ x
  map_zero' := by simp
  map_add' x y := by
    rw [map_add σ, map_add δ, add_mul, add_add_add_comm]
  map_smul_skew' r x := by
    change σ (r * x) * a + δ (r * x) = σ r * (σ x * a + δ x) + δ r * x
    rw [map_mul σ, δ.leibniz, mul_add, mul_assoc (σ r) (σ x) a, add_assoc]

/-- Defining formula for `pointPLT`. -/
theorem pointPLT_def (σ : R →ₐ[k] R) (δ : SigmaDerivation σ) (a x : R) :
    pointPLT σ δ a x = σ x * a + δ x :=
  rfl

@[simp, grind =]
theorem pointPLT_apply (σ : R →ₐ[k] R) (δ : SigmaDerivation σ) (a x : R) :
    pointPLT σ δ a x = σ x * a + δ x :=
  rfl

section EvaluationAndModule

variable {σ : R →ₐ[k] R} {δ : SigmaDerivation σ} {V : Type*} [AddCommMonoid V] [Module R V]

/-- Universal unital ring homomorphism `OreExtension σ δ →+* AddMonoid.End V` associated to a
`(σ, δ)`-pseudo-linear transformation `T`, sending `C r` to `(r • ·)` and `X` to `T`. -/
def toOreRingHom (T : PseudoLinearMap σ δ V) : OreExtension σ δ →+* AddMonoid.End V :=
  lift (Module.toAddMonoidEnd R V) T.toAddMonoidHom fun r ↦ AddMonoidHom.ext fun v ↦ by
    change T (r • v) = σ r • T v + δ r • v
    exact T.map_smul_skew r v

@[simp, grind =]
theorem toOreRingHom_C (T : PseudoLinearMap σ δ V) (r : R) :
    toOreRingHom T (C r) = Module.toAddMonoidEnd R V r :=
  lift_C _ _ _ r

@[simp, grind =]
theorem toOreRingHom_X (T : PseudoLinearMap σ δ V) :
    toOreRingHom T X = T.toAddMonoidHom :=
  lift_X _ _ _

/-- Action of an Ore polynomial `g : OreExtension σ δ` on a vector `v : V` induced by a
`(σ, δ)`-pseudo-linear transformation `T`. -/
def evalPLT (T : PseudoLinearMap σ δ V) (g : OreExtension σ δ) (v : V) : V :=
  toOreRingHom T g v

/-- Defining formula for `evalPLT`. -/
theorem evalPLT_def (T : PseudoLinearMap σ δ V) (g : OreExtension σ δ) (v : V) :
    evalPLT T g v = toOreRingHom T g v :=
  rfl

@[simp, grind =]
theorem evalPLT_C (T : PseudoLinearMap σ δ V) (r : R) (v : V) :
    evalPLT T (C r) v = r • v := by
  rw [evalPLT_def, toOreRingHom_C]; rfl

@[simp, grind =]
theorem evalPLT_one (T : PseudoLinearMap σ δ V) (v : V) :
    evalPLT T 1 v = v := by
  simp [evalPLT]

@[simp, grind =]
theorem evalPLT_X (T : PseudoLinearMap σ δ V) (v : V) :
    evalPLT T X v = T v := by
  rw [evalPLT_def, toOreRingHom_X]; rfl

@[simp, grind =]
theorem evalPLT_X_pow (T : PseudoLinearMap σ δ V) (n : ℕ) (v : V) :
    evalPLT T (X ^ n) v = T^[n] v := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Function.iterate_succ_apply', evalPLT_def, map_mul]
    change evalPLT T X (evalPLT T (X ^ n) v) = T (T^[n] v)
    rw [ih, evalPLT_X]

@[simp, grind =]
theorem evalPLT_zero (T : PseudoLinearMap σ δ V) (v : V) :
    evalPLT T 0 v = 0 := by
  simp [evalPLT]

@[simp, grind =]
theorem evalPLT_map_zero (T : PseudoLinearMap σ δ V) (g : OreExtension σ δ) :
    evalPLT T g 0 = 0 :=
  map_zero (toOreRingHom T g)

@[simp, grind =]
theorem evalPLT_mul (T : PseudoLinearMap σ δ V) (g h : OreExtension σ δ) (v : V) :
    evalPLT T (g * h) v = evalPLT T g (evalPLT T h v) := by
  simp [evalPLT, map_mul]

@[simp, grind =]
theorem evalPLT_add (T : PseudoLinearMap σ δ V) (g h : OreExtension σ δ) (v : V) :
    evalPLT T (g + h) v = evalPLT T g v + evalPLT T h v := by
  rw [evalPLT_def, map_add]; rfl

/-- `evalPLT T g` is additive in the vector argument. -/
theorem evalPLT_map_add (T : PseudoLinearMap σ δ V) (g : OreExtension σ δ) (u v : V) :
    evalPLT T g (u + v) = evalPLT T g u + evalPLT T g v :=
  map_add (toOreRingHom T g) u v

@[simp, grind =]
theorem evalPLT_smul (T : PseudoLinearMap σ δ V) (r : R) (g : OreExtension σ δ) (v : V) :
    evalPLT T (r • g) v = r • evalPLT T g v := by
  rw [smul_eq_C_mul, evalPLT_mul, evalPLT_C]

/-- Left `C r` multiplication in `evalPLT` pulls out as `r • -`. -/
theorem evalPLT_C_mul (T : PseudoLinearMap σ δ V) (r : R) (g : OreExtension σ δ) (v : V) :
    evalPLT T (C r * g) v = r • evalPLT T g v := by
  rw [evalPLT_mul, evalPLT_C]

/-- Any `R`-linear map `φ : V₁ →ₗ[R] V₂` intertwining `T₁` and `T₂` intertwines `evalPLT T₁ g`
and `evalPLT T₂ g` for every `g : OreExtension σ δ`. -/
theorem evalPLT_intertwine {V₁ V₂ : Type*} [AddCommMonoid V₁] [Module R V₁]
    [AddCommMonoid V₂] [Module R V₂] {T₁ : PseudoLinearMap σ δ V₁}
    {T₂ : PseudoLinearMap σ δ V₂} (φ : V₁ →ₗ[R] V₂) (hφ : ∀ v, φ (T₁ v) = T₂ (φ v))
    (g : OreExtension σ δ) (v : V₁) :
    φ (evalPLT T₁ g v) = evalPLT T₂ g (φ v) := by
  induction g using induction_on_mul generalizing v with
  | C r => simp
  | X => simpa using hφ v
  | add g₁ g₂ ih₁ ih₂ => simp [ih₁, ih₂]
  | mul g₁ g₂ ih₁ ih₂ => simp [ih₁, ih₂]

/-- Equivalence between `(σ, δ)`-pseudo-linear transformations on `V` and unital ring
homomorphisms `Λ : OreExtension σ δ →+* AddMonoid.End V` extending `r • -`. -/
def pseudoLinearMapEquivRingHom :
    PseudoLinearMap σ δ V ≃
      { Λ : OreExtension σ δ →+* AddMonoid.End V // ∀ (r : R) (v : V), Λ (C r) v = r • v } where
  toFun T := ⟨toOreRingHom T, fun r v ↦ evalPLT_C T r v⟩
  invFun Λ :=
    { toAddMonoidHom := Λ.1 X
      map_smul_skew' := fun r v ↦ by
        have hv := DFunLike.congr_fun (oreRelation_of_ringHom Λ.1 r) v
        change Λ.1 X (Λ.1 (C r) v) = Λ.1 (C (σ r)) (Λ.1 X v) + Λ.1 (C (δ r)) v at hv
        rw [Λ.2, Λ.2, Λ.2] at hv
        exact hv }
  left_inv T := PseudoLinearMap.ext fun v ↦ evalPLT_X T v
  right_inv Λ := Subtype.ext <| ringHom_ext
    (fun r ↦ AddMonoidHom.ext fun v ↦ (evalPLT_C _ r v).trans (Λ.2 r v).symm)
    (toOreRingHom_X _)

@[simp, grind =]
theorem pseudoLinearMapEquivRingHom_apply (T : PseudoLinearMap σ δ V) :
    (pseudoLinearMapEquivRingHom T).1 = toOreRingHom T := by
  rfl

@[simp, grind =]
theorem pseudoLinearMapEquivRingHom_symm_apply
    (Λ : { Λ : OreExtension σ δ →+* AddMonoid.End V // ∀ (r : R) (v : V), Λ (C r) v = r • v })
    (v : V) :
    pseudoLinearMapEquivRingHom.symm Λ v = Λ.1 X v := by
  rfl

/-- Equivalence between compatible ring homomorphisms `OreExtension σ δ →+* AddMonoid.End V` and
`OreExtension σ δ`-module structures on `V` extending the `R`-action via `C`. -/
def ringHomEquivModule :
    { Λ : OreExtension σ δ →+* AddMonoid.End V // ∀ (r : R) (v : V), Λ (C r) v = r • v } ≃
      { M : Module (OreExtension σ δ) V //
        ∀ (r : R) (v : V), @SMul.smul _ _ M.toSMul (C r) v = r • v } where
  toFun Λ := ⟨Module.compHom V Λ.1, fun r v ↦ Λ.2 r v⟩
  invFun M :=
    ⟨let _ := M.1; Module.toAddMonoidEnd (OreExtension σ δ) V,
      fun r v ↦ M.2 r v⟩
  left_inv _ := Subtype.ext <| RingHom.ext fun _ ↦ AddMonoidHom.ext fun _ ↦ rfl
  right_inv M := Subtype.ext <| Module.ext' _ M.1 fun _ _ ↦ rfl

/-- Scalar action induced by `ringHomEquivModule Λ` agrees with `Λ.1`. -/
theorem ringHomEquivModule_apply_smul
    (Λ : { Λ : OreExtension σ δ →+* AddMonoid.End V // ∀ (r : R) (v : V), Λ (C r) v = r • v })
    (g : OreExtension σ δ) (v : V) :
    @SMul.smul _ _ (ringHomEquivModule Λ).1.toSMul g v = Λ.1 g v := by
  rfl

@[simp, grind =]
theorem ringHomEquivModule_symm_apply
    (M : { M : Module (OreExtension σ δ) V //
      ∀ (r : R) (v : V), @SMul.smul _ _ M.toSMul (C r) v = r • v })
    (g : OreExtension σ δ) (v : V) :
    (ringHomEquivModule.symm M).1 g v = @SMul.smul _ _ M.1.toSMul g v := by
  rfl

/-- Three-way equivalence identifying `(σ, δ)`-pseudo-linear transformations on `V` with
compatible `OreExtension σ δ`-module structures on `V`. -/
def pseudoLinearMapEquivModule :
    PseudoLinearMap σ δ V ≃
      { M : Module (OreExtension σ δ) V //
        ∀ (r : R) (v : V), @SMul.smul _ _ M.toSMul (C r) v = r • v } :=
  pseudoLinearMapEquivRingHom.trans ringHomEquivModule

/-- Scalar action induced by `pseudoLinearMapEquivModule T` agrees with `evalPLT T`. -/
theorem pseudoLinearMapEquivModule_apply_smul (T : PseudoLinearMap σ δ V)
    (g : OreExtension σ δ) (v : V) :
    @SMul.smul _ _ (pseudoLinearMapEquivModule T).1.toSMul g v = evalPLT T g v := by
  rfl

@[simp, grind =]
theorem pseudoLinearMapEquivModule_symm_apply
    (M : { M : Module (OreExtension σ δ) V //
      ∀ (r : R) (v : V), @SMul.smul _ _ M.toSMul (C r) v = r • v }) (v : V) :
    pseudoLinearMapEquivModule.symm M v = @SMul.smul _ _ M.1.toSMul X v := by
  rfl

/-- A module structure `M : Module (OreExtension σ δ) V` satisfies `C r • v = r • v` if and only
if `R → OreExtension σ δ → V` forms a scalar tower. -/
theorem isScalarTower_iff_C_smul (M : Module (OreExtension σ δ) V) :
    @IsScalarTower R (OreExtension σ δ) V _ M.toSMul _ ↔
      ∀ (r : R) (v : V), @SMul.smul _ _ M.toSMul (C r) v = r • v := by
  let _ := M
  constructor
  · intro h r v
    calc
      (C (σ := σ) (δ := δ) r) • v = (r • (1 : OreExtension σ δ)) • v := by
        rw [smul_eq_C_mul, mul_one]
      _ = r • ((1 : OreExtension σ δ) • v) := h.smul_assoc r 1 v
      _ = r • v := by rw [one_smul]
  · intro h
    refine ⟨fun r g v ↦ ?_⟩
    calc
      (r • g) • v = (C r * g) • v := by rw [smul_eq_C_mul]
      _ = C r • (g • v) := mul_smul (C r) g v
      _ = r • (g • v) := h r (g • v)

end EvaluationAndModule

end PseudoLinearMaps

section RingEvalPLT

variable {k R V : Type*} [CommSemiring k] [Ring R] [Algebra k R]
  {σ : R →ₐ[k] R} {δ : SigmaDerivation σ} [AddCommGroup V] [Module R V]

@[simp, grind =]
theorem evalPLT_neg (T : PseudoLinearMap σ δ V) (g : OreExtension σ δ) (v : V) :
    evalPLT T (-g) v = -evalPLT T g v := by
  rw [evalPLT_def, map_neg]; rfl

@[simp, grind =]
theorem evalPLT_sub (T : PseudoLinearMap σ δ V) (g h : OreExtension σ δ) (v : V) :
    evalPLT T (g - h) v = evalPLT T g v - evalPLT T h v := by
  rw [evalPLT_def, map_sub]; rfl

end RingEvalPLT

/-! ### 2. General-ring Lam–Leroy product evaluation formula -/

section GeneralRingProductFormula

variable {k R : Type*} [CommSemiring k] [Ring R] [Algebra k R]
  {σ : R →ₐ[k] R} {δ : SigmaDerivation σ}

private theorem pointPLT_iterate_one (a : R) (n : ℕ) :
    (pointPLT σ δ a)^[n] 1 = normPower σ δ a n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, normPower_succ, pointPLT_apply]

/-- Evaluating `pointPLT σ δ a` at `g` on `1 : R` recovers Lam–Leroy skew evaluation
`skewEval a g` over an arbitrary `k`-algebra ring `R`. -/
@[simp, grind =]
theorem skewEval_pointPLT_one (a : R) (g : OreExtension σ δ) :
    evalPLT (pointPLT σ δ a) g 1 = skewEval a g := by
  induction g using induction_on with
  | zero => simp
  | add n r p _ _ ih =>
    rw [← C_mul_X_pow_eq_monomial, evalPLT_add, evalPLT_C_mul, evalPLT_X_pow,
      pointPLT_iterate_one, ih, map_add (skewEval a), skewEval_C_mul, skewEval_X_pow, smul_eq_mul]

/-- **General-Ring Lam–Leroy Product Evaluation Formula**: over an arbitrary ring `R`,
`skewEval a (g * h) = evalPLT (pointPLT σ δ a) g (skewEval a h)`. -/
theorem skewEval_mul_eq_evalPLT (a : R) (g h : OreExtension σ δ) :
    skewEval a (g * h) = evalPLT (pointPLT σ δ a) g (skewEval a h) := by
  rw [← skewEval_pointPLT_one a (g * h), evalPLT_mul, skewEval_pointPLT_one]

/-- When `skewEval a h = 0`, `skewEval a (g * h) = 0` over any ring `R`. -/
theorem skewEval_mul_eq_zero_of_eq_zero {a : R} (g : OreExtension σ δ) {h : OreExtension σ δ}
    (hh : skewEval a h = 0) :
    skewEval a (g * h) = 0 := by
  rw [skewEval_mul_eq_evalPLT, hh, evalPLT_map_zero]

/-- Lam–Leroy `(σ, δ)`-conjugation of `a : R` by a unit `u : Rˣ` in an arbitrary ring `R`:
`skewConjRing σ δ u a = σ u * a * ↑u⁻¹ + δ u * ↑u⁻¹`. -/
def skewConjRing (σ : R →ₐ[k] R) (δ : SigmaDerivation σ) (u : Rˣ) (a : R) : R :=
  σ u * a * ↑u⁻¹ + δ u * ↑u⁻¹

/-- Defining formula for `skewConjRing`. -/
theorem skewConjRing_def (σ : R →ₐ[k] R) (δ : SigmaDerivation σ) (u : Rˣ) (a : R) :
    skewConjRing σ δ u a = σ u * a * ↑u⁻¹ + δ u * ↑u⁻¹ :=
  rfl

/-- For `σ = AlgHom.id k R` and `δ = 0`, `skewConjRing` reduces to ordinary conjugation
`u * a * ↑u⁻¹`. -/
@[simp, grind =]
theorem skewConjRing_id_zero (u : Rˣ) (a : R) :
    skewConjRing (AlgHom.id k R) 0 u a = u * a * ↑u⁻¹ := by
  simp [skewConjRing_def]

/-- Conjugating by `1 : Rˣ` acts as the identity on `R`. -/
@[simp, grind =]
theorem skewConjRing_one (a : R) : skewConjRing σ δ 1 a = a := by
  simp [skewConjRing_def]

/-- Linear equation characterization of `(σ, δ)`-conjugation over arbitrary rings:
`skewConjRing σ δ u a = b ↔ σ u * a + δ u = b * u`. -/
theorem skewConjRing_eq_iff (u : Rˣ) (a b : R) :
    skewConjRing σ δ u a = b ↔ σ u * a + δ u = b * u := by
  rw [skewConjRing_def, ← add_mul]
  exact ⟨fun h ↦ by rw [← h, mul_assoc, Units.inv_mul, mul_one],
    fun h ↦ by rw [h, mul_assoc, Units.mul_inv, mul_one]⟩

/-- Associativity of the left `Rˣ`-action on `R` by `(σ, δ)`-conjugation. -/
theorem skewConjRing_mul (u v : Rˣ) (a : R) :
    skewConjRing σ δ (u * v) a = skewConjRing σ δ u (skewConjRing σ δ v a) := by
  have hinv : ((u * v)⁻¹ : Rˣ) = v⁻¹ * u⁻¹ := mul_inv_rev u v
  simp only [skewConjRing_def, Units.val_mul, hinv, map_mul σ, δ.leibniz, mul_add, add_mul,
    mul_assoc]
  rw [Units.mul_inv_cancel_left]
  abel

/-- Conjugating by `u⁻¹` cancels conjugation by `u`. -/
@[simp, grind =]
theorem skewConjRing_inv_apply (u : Rˣ) (a : R) :
    skewConjRing σ δ u⁻¹ (skewConjRing σ δ u a) = a := by
  rw [← skewConjRing_mul, inv_mul_cancel, skewConjRing_one]

/-- Conjugating by `u` cancels conjugation by `u⁻¹`. -/
@[simp, grind =]
theorem skewConjRing_apply_inv (u : Rˣ) (a : R) :
    skewConjRing σ δ u (skewConjRing σ δ u⁻¹ a) = a := by
  rw [← skewConjRing_mul, mul_inv_cancel, skewConjRing_one]

/-- Over a division ring `D`, `skewConjRing` coincides with `skewConj`. -/
theorem skewConjRing_eq_skewConj {D : Type*} [DivisionRing D] [Algebra k D]
    (σ : D →ₐ[k] D) (δ : SigmaDerivation σ) (u : Dˣ) (a : D) :
    skewConjRing σ δ u a = skewConj σ δ u a :=
  rfl

/-- Pointwise unit evaluation identity for `pointPLT`:
`evalPLT (pointPLT σ δ a) g (u : R) = skewEval (skewConjRing σ δ u a) g * (u : R)`. -/
theorem evalPLT_pointPLT_unit (a : R) (u : Rˣ) (g : OreExtension σ δ) :
    evalPLT (pointPLT σ δ a) g (u : R) = skewEval (skewConjRing σ δ u a) g * (u : R) := by
  let b : R := skewConjRing σ δ u a
  have hstep : ∀ x : R,
      pointPLT σ δ a (x * (u : R)) = pointPLT σ δ b x * (u : R) := fun x ↦ by
    have hb : σ (u : R) * a + δ (u : R) = b * (u : R) :=
      (skewConjRing_eq_iff u a b).mp rfl
    simp only [pointPLT_apply, map_mul σ, δ.leibniz]
    rw [mul_assoc (σ x) (σ ↑u) a, ← add_assoc, ← mul_add (σ x), hb, ← mul_assoc, ← add_mul]
  have hgen : ∀ x : R,
      evalPLT (pointPLT σ δ a) g (x * (u : R)) = evalPLT (pointPLT σ δ b) g x * (u : R) := by
    induction g using induction_on_mul with
    | C r => intro x; simp [mul_assoc]
    | X => intro x; simpa using hstep x
    | add g₁ g₂ ih₁ ih₂ => intro x; simp [ih₁ x, ih₂ x, add_mul]
    | mul g₁ g₂ ih₁ ih₂ =>
      intro x
      simp only [evalPLT_mul]
      rw [ih₂ x, ih₁]
  simpa only [one_mul, skewEval_pointPLT_one] using hgen 1

/-- **Lam–Leroy Unit Product Formula**: whenever `hu : IsUnit (skewEval a h)` in an arbitrary
ring `R`, `skewEval a (g * h) = skewEval (skewConjRing σ δ hu.unit a) g * (hu.unit : R)`. -/
theorem skewEval_mul_unit {a : R} {g h : OreExtension σ δ} (hu : IsUnit (skewEval a h)) :
    skewEval a (g * h) = skewEval (skewConjRing σ δ hu.unit a) g * (hu.unit : R) := by
  have h1 := evalPLT_pointPLT_unit a hu.unit g
  rwa [hu.unit_spec, ← skewEval_mul_eq_evalPLT] at h1

end GeneralRingProductFormula

/-! ### 3. Matrix PLTs, `(σ, δ)`-similarity, and intertwiners -/

section MatrixPLT

variable {k R : Type*} [CommSemiring k] [Ring R] [Algebra k R]
  {σ : R →ₐ[k] R} {δ : SigmaDerivation σ}

/-- The `(σ, δ)`-pseudo-linear transformation on row vectors `ι → R` induced by a square matrix
`M : Matrix ι ι R`, given by `v ↦ (σ ∘ v) ᵥ* M + (δ ∘ v)`. -/
def matrixPLT {ι : Type*} [Fintype ι] (σ : R →ₐ[k] R) (δ : SigmaDerivation σ)
    (M : Matrix ι ι R) : PseudoLinearMap σ δ (ι → R) where
  toFun v := (σ ∘ v) ᵥ* M + (δ ∘ v)
  map_zero' := by ext j; simp
  map_add' u v := by
    ext j
    simp only [Pi.add_apply, Function.comp_apply, map_add, Matrix.vecMul, dotProduct,
      add_mul, Finset.sum_add_distrib]
    abel
  map_smul_skew' r v := by
    ext j
    simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply, Function.comp_apply,
      map_mul σ, δ.leibniz, Matrix.vecMul, dotProduct, mul_add, Finset.mul_sum, mul_assoc]
    abel

/-- Defining formula for `matrixPLT`. -/
theorem matrixPLT_def {ι : Type*} [Fintype ι] (M : Matrix ι ι R) (v : ι → R) :
    matrixPLT σ δ M v = (σ ∘ v) ᵥ* M + (δ ∘ v) :=
  rfl

/-- Row-vector evaluation identity `matrixPLT σ δ M v = (σ ∘ v) ᵥ* M + (δ ∘ v)`. -/
@[simp, grind =]
theorem matrixPLT_eq_vecMul {ι : Type*} [Fintype ι] (M : Matrix ι ι R) (v : ι → R) :
    matrixPLT σ δ M v = (σ ∘ v) ᵥ* M + (δ ∘ v) :=
  rfl

/-- Entrywise formula for `matrixPLT σ δ M v`. -/
theorem matrixPLT_apply {ι : Type*} [Fintype ι] (M : Matrix ι ι R) (v : ι → R) (j : ι) :
    matrixPLT σ δ M v j = (∑ i : ι, σ (v i) * M i j) + δ (v j) :=
  rfl

section MatrixSimilarity

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Matrix `(σ, δ)`-conjugation of `A : Matrix ι ι R` by an invertible matrix
`P : (Matrix ι ι R)ˣ`, defined as `σ.mapMatrix P * A * ↑P⁻¹ + δ.mapMatrix P * ↑P⁻¹`. -/
def matrixSkewConj (σ : R →ₐ[k] R) (δ : SigmaDerivation σ) (P : (Matrix ι ι R)ˣ)
    (A : Matrix ι ι R) : Matrix ι ι R :=
  σ.mapMatrix (P : Matrix ι ι R) * A * (↑P⁻¹ : Matrix ι ι R) +
    δ.mapMatrix (P : Matrix ι ι R) * (↑P⁻¹ : Matrix ι ι R)

/-- `matrixSkewConj` is `skewConjRing` for the lifted twist `(σ.mapMatrix, δ.mapMatrix)`. -/
theorem matrixSkewConj_eq_skewConjRing (P : (Matrix ι ι R)ˣ) (A : Matrix ι ι R) :
    matrixSkewConj σ δ P A = skewConjRing (σ.mapMatrix) (δ.mapMatrix) P A :=
  rfl

@[simp, grind =]
theorem matrixSkewConj_one (A : Matrix ι ι R) : matrixSkewConj σ δ 1 A = A :=
  skewConjRing_one A

@[simp, grind =]
theorem matrixSkewConj_id_zero (P : (Matrix ι ι R)ˣ) (A : Matrix ι ι R) :
    matrixSkewConj (AlgHom.id k R) 0 P A = (P : Matrix ι ι R) * A * (↑P⁻¹ : Matrix ι ι R) := by
  rw [matrixSkewConj, TauCeti.SigmaDerivation.mapMatrix_zero,
    TauCeti.SigmaDerivation.coe_zero, Pi.zero_apply, zero_mul, add_zero, AlgHom.mapMatrix_id,
    AlgHom.id_apply]

/-- Left `GL`-action multiplicativity of `matrixSkewConj`. -/
theorem matrixSkewConj_mul (P Q : (Matrix ι ι R)ˣ) (A : Matrix ι ι R) :
    matrixSkewConj σ δ (P * Q) A = matrixSkewConj σ δ P (matrixSkewConj σ δ Q A) :=
  skewConjRing_mul P Q A

@[simp, grind =]
theorem matrixSkewConj_inv_apply (P : (Matrix ι ι R)ˣ) (A : Matrix ι ι R) :
    matrixSkewConj σ δ P⁻¹ (matrixSkewConj σ δ P A) = A :=
  skewConjRing_inv_apply P A

@[simp, grind =]
theorem matrixSkewConj_apply_inv (P : (Matrix ι ι R)ˣ) (A : Matrix ι ι R) :
    matrixSkewConj σ δ P (matrixSkewConj σ δ P⁻¹ A) = A :=
  skewConjRing_apply_inv P A

/-- Matrix `M₁` is `(σ, δ)`-similar to `M₂` via `P : (Matrix ι ι R)ˣ` if
`M₂ = matrixSkewConj σ δ P M₁`. -/
def IsMatrixSkewSimilar (σ : R →ₐ[k] R) (δ : SigmaDerivation σ)
    (M₁ M₂ : Matrix ι ι R) (P : (Matrix ι ι R)ˣ) : Prop :=
  M₂ = matrixSkewConj σ δ P M₁

/-- Defining formula for `IsMatrixSkewSimilar`. -/
theorem isMatrixSkewSimilar_def (M₁ M₂ : Matrix ι ι R) (P : (Matrix ι ι R)ˣ) :
    IsMatrixSkewSimilar σ δ M₁ M₂ P ↔ M₂ = matrixSkewConj σ δ P M₁ :=
  Iff.rfl

/-- Linear equation characterization of matrix `(σ, δ)`-similarity:
`IsMatrixSkewSimilar σ δ M₁ M₂ P ↔ M₂ * P = σ.mapMatrix P * M₁ + δ.mapMatrix P`. -/
theorem isMatrixSkewSimilar_iff_mul_eq (M₁ M₂ : Matrix ι ι R) (P : (Matrix ι ι R)ˣ) :
    IsMatrixSkewSimilar σ δ M₁ M₂ P ↔
      M₂ * (P : Matrix ι ι R) =
        σ.mapMatrix (P : Matrix ι ι R) * M₁ + δ.mapMatrix (P : Matrix ι ι R) := by
  rw [isMatrixSkewSimilar_def, matrixSkewConj, ← add_mul]
  exact ⟨fun h ↦ by rw [h, mul_assoc, Units.inv_mul, mul_one],
    fun h ↦ by rw [← h, mul_assoc, Units.mul_inv, mul_one]⟩

/-- Reflexivity of `IsMatrixSkewSimilar` via the identity matrix `1`. -/
theorem IsMatrixSkewSimilar.refl (M : Matrix ι ι R) :
    IsMatrixSkewSimilar σ δ M M 1 :=
  (matrixSkewConj_one M).symm

/-- Symmetry of `IsMatrixSkewSimilar` via the inverse matrix `P⁻¹`. -/
theorem IsMatrixSkewSimilar.symm {M₁ M₂ : Matrix ι ι R} {P : (Matrix ι ι R)ˣ}
    (h : IsMatrixSkewSimilar σ δ M₁ M₂ P) :
    IsMatrixSkewSimilar σ δ M₂ M₁ P⁻¹ := by
  rw [isMatrixSkewSimilar_def, h, matrixSkewConj_inv_apply]

/-- Transitivity of `IsMatrixSkewSimilar` via `Q * P`. -/
theorem IsMatrixSkewSimilar.trans {M₁ M₂ M₃ : Matrix ι ι R} {P Q : (Matrix ι ι R)ˣ}
    (h₁₂ : IsMatrixSkewSimilar σ δ M₁ M₂ P) (h₂₃ : IsMatrixSkewSimilar σ δ M₂ M₃ Q) :
    IsMatrixSkewSimilar σ δ M₁ M₃ (Q * P) := by
  rw [isMatrixSkewSimilar_def, h₂₃, h₁₂, matrixSkewConj_mul]

/-- Existential `(σ, δ)`-similarity relation between square matrices `M₁` and `M₂`. -/
def AreMatrixSkewSimilar (σ : R →ₐ[k] R) (δ : SigmaDerivation σ)
    (M₁ M₂ : Matrix ι ι R) : Prop :=
  ∃ P : (Matrix ι ι R)ˣ, IsMatrixSkewSimilar σ δ M₁ M₂ P

/-- `(σ, δ)`-similarity of square matrices is an equivalence relation. -/
theorem areMatrixSkewSimilar_equivalence :
    Equivalence (AreMatrixSkewSimilar σ δ (ι := ι)) where
  refl M := ⟨1, IsMatrixSkewSimilar.refl M⟩
  symm := fun ⟨P, hP⟩ ↦ ⟨P⁻¹, hP.symm⟩
  trans := fun ⟨P, hP⟩ ⟨Q, hQ⟩ ↦ ⟨Q * P, hP.trans hQ⟩

/-- A matrix `M : Matrix ι ι R` is `(σ, δ)`-diagonalizable if it is `(σ, δ)`-similar to a
diagonal matrix `Matrix.diagonal d`. -/
def IsMatrixSkewDiag (σ : R →ₐ[k] R) (δ : SigmaDerivation σ) (M : Matrix ι ι R) : Prop :=
  ∃ (d : ι → R) (P : (Matrix ι ι R)ˣ), IsMatrixSkewSimilar σ δ M (Matrix.diagonal d) P

end MatrixSimilarity

section Intertwiners

private theorem vecMul_comp_sigma_delta {ι₁ ι₂ : Type*} [Fintype ι₁]
    (v : ι₁ → R) (B : Matrix ι₁ ι₂ R) :
    (σ ∘ (v ᵥ* B)) = (σ ∘ v) ᵥ* B.map σ ∧
      (δ ∘ (v ᵥ* B)) = (σ ∘ v) ᵥ* B.map δ + (δ ∘ v) ᵥ* B := by
  constructor
  · ext j
    simp [Matrix.vecMul, dotProduct, map_sum, map_mul σ]
  · ext j
    simp [Matrix.vecMul, dotProduct, map_sum, δ.leibniz, Finset.sum_add_distrib]

/-- **Matrix PLT Intertwiner Theorem**: a rectangular matrix `B : Matrix ι₁ ι₂ R` intertwines
`matrixPLT σ δ M₁` and `matrixPLT σ δ M₂` via `v ↦ v ᵥ* B` if and only if
`M₁ * B = B.map σ * M₂ + B.map δ`. -/
theorem intertwine_matrixPLT_iff {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (M₁ : Matrix ι₁ ι₁ R) (M₂ : Matrix ι₂ ι₂ R) (B : Matrix ι₁ ι₂ R) :
    (∀ v : ι₁ → R, (matrixPLT σ δ M₁ v) ᵥ* B = matrixPLT σ δ M₂ (v ᵥ* B)) ↔
      M₁ * B = B.map σ * M₂ + B.map δ := by
  classical
  have hcomp : ∀ v : ι₁ → R,
      (matrixPLT σ δ M₁ v) ᵥ* B = matrixPLT σ δ M₂ (v ᵥ* B) ↔
        (σ ∘ v) ᵥ* (M₁ * B) = (σ ∘ v) ᵥ* (B.map σ * M₂ + B.map δ) := fun v ↦ by
    obtain ⟨hσ, hδ⟩ := vecMul_comp_sigma_delta (σ := σ) (δ := δ) v B
    rw [matrixPLT_eq_vecMul, matrixPLT_eq_vecMul, Matrix.add_vecMul, Matrix.vecMul_vecMul,
      hσ, hδ, ← add_assoc, Matrix.vecMul_vecMul, ← Matrix.vecMul_add]
    exact add_right_cancel_iff
  constructor
  · intro h
    refine Matrix.ext_of_single_vecMul fun r ↦ ?_
    have hr := (hcomp (Pi.single r 1)).mp (h (Pi.single r 1))
    have hsingle : σ ∘ Pi.single r (1 : R) = Pi.single r (1 : R) := by
      ext i
      by_cases hi : i = r <;> simp [hi]
    rwa [hsingle] at hr
  · intro hB v
    exact (hcomp v).mpr (by rw [hB])

/-- Square-matrix form of the matrix PLT intertwiner theorem using `σ.mapMatrix` and
`δ.mapMatrix`. -/
theorem intertwine_matrixPLT_square_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M₁ M₂ B : Matrix ι ι R) :
    (∀ v : ι → R, (matrixPLT σ δ M₁ v) ᵥ* B = matrixPLT σ δ M₂ (v ᵥ* B)) ↔
      M₁ * B = σ.mapMatrix B * M₂ + δ.mapMatrix B :=
  intertwine_matrixPLT_iff M₁ M₂ B

/-- Whenever `M₁ * B = B.map σ * M₂ + B.map δ`, right multiplication by `B` intertwines
`evalPLT (matrixPLT σ δ M₁) g` and `evalPLT (matrixPLT σ δ M₂) g` for every `g`. -/
theorem evalPLT_matrixPLT_vecMul_eq_of_intertwine {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    {M₁ : Matrix ι₁ ι₁ R} {M₂ : Matrix ι₂ ι₂ R} {B : Matrix ι₁ ι₂ R}
    (hB : M₁ * B = B.map σ * M₂ + B.map δ) (g : OreExtension σ δ) (v : ι₁ → R) :
    (evalPLT (matrixPLT σ δ M₁) g v) ᵥ* B = evalPLT (matrixPLT σ δ M₂) g (v ᵥ* B) :=
  evalPLT_intertwine (Matrix.vecMulLinear B)
    ((intertwine_matrixPLT_iff M₁ M₂ B).mpr hB) g v

/-- If an invertible matrix `B` intertwines `M₁` and `M₂` (`M₁ * B = σ.mapMatrix B * M₂ +
δ.mapMatrix B`), then `evalPLT (matrixPLT σ δ M₁) g` is bijective if and only if
`evalPLT (matrixPLT σ δ M₂) g` is bijective. -/
theorem bijective_evalPLT_matrixPLT_iff_of_isUnit {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M₁ M₂ B : Matrix ι ι R} (hB : M₁ * B = σ.mapMatrix B * M₂ + δ.mapMatrix B)
    (hunit : IsUnit B) (g : OreExtension σ δ) :
    Function.Bijective (evalPLT (matrixPLT σ δ M₁) g) ↔
      Function.Bijective (evalPLT (matrixPLT σ δ M₂) g) := by
  rcases hunit with ⟨P, rfl⟩
  let Φ : (ι → R) ≃ₗ[R] (ι → R) :=
    LinearEquiv.ofLinearMap (Matrix.vecMulLinear (P : Matrix ι ι R))
      (Matrix.vecMulLinear (↑P⁻¹ : Matrix ι ι R))
      (LinearMap.ext fun v ↦ by simp [Matrix.vecMul_vecMul])
      (LinearMap.ext fun v ↦ by simp [Matrix.vecMul_vecMul])
  have hcomm : Φ ∘ evalPLT (matrixPLT σ δ M₁) g = evalPLT (matrixPLT σ δ M₂) g ∘ Φ :=
    funext fun v ↦ evalPLT_matrixPLT_vecMul_eq_of_intertwine hB g v
  rw [← Φ.bijective.of_comp_iff' (evalPLT (matrixPLT σ δ M₁) g), hcomm,
    Φ.bijective.of_comp_iff]

/-- If an invertible matrix `B` intertwines `M₁` and `M₂`, then `matrixPLT σ δ M₁` is
bijective if and only if `matrixPLT σ δ M₂` is bijective. -/
theorem bijective_matrixPLT_iff_of_isUnit {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M₁ M₂ B : Matrix ι ι R} (hB : M₁ * B = σ.mapMatrix B * M₂ + δ.mapMatrix B)
    (hunit : IsUnit B) :
    Function.Bijective (matrixPLT σ δ M₁) ↔ Function.Bijective (matrixPLT σ δ M₂) := by
  simpa only [show (matrixPLT σ δ M₁ : (ι → R) → (ι → R)) = evalPLT (matrixPLT σ δ M₁) X by
    ext; simp,
    show (matrixPLT σ δ M₂ : (ι → R) → (ι → R)) = evalPLT (matrixPLT σ δ M₂) X by
    ext; simp] using bijective_evalPLT_matrixPLT_iff_of_isUnit hB hunit X

/-- **Invariant Submodule Transport under `(σ, δ)`-Similarity**: when `IsMatrixSkewSimilar σ δ
M₁ M₂ P`, a submodule `W : Submodule R (ι → R)` is invariant under `matrixPLT σ δ M₂` if and
only if its image `W.map (Matrix.vecMulLinear (P : Matrix ι ι R))` is invariant under
`matrixPLT σ δ M₁`. -/
theorem invariant_matrixPLT_skewSimilar {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M₁ M₂ : Matrix ι ι R} {P : (Matrix ι ι R)ˣ} (hsim : IsMatrixSkewSimilar σ δ M₁ M₂ P)
    (W : Submodule R (ι → R)) :
    (∀ v ∈ W, matrixPLT σ δ M₂ v ∈ W) ↔
      ∀ w ∈ W.map (Matrix.vecMulLinear (P : Matrix ι ι R)),
        matrixPLT σ δ M₁ w ∈ W.map (Matrix.vecMulLinear (P : Matrix ι ι R)) := by
  have hinter : ∀ v : ι → R,
      (matrixPLT σ δ M₂ v) ᵥ* (P : Matrix ι ι R) =
        matrixPLT σ δ M₁ (v ᵥ* (P : Matrix ι ι R)) :=
    (intertwine_matrixPLT_square_iff M₂ M₁ (P : Matrix ι ι R)).mpr
      ((isMatrixSkewSimilar_iff_mul_eq M₁ M₂ P).mp hsim)
  have hinj : Function.Injective (Matrix.vecMulLinear (P : Matrix ι ι R)) :=
    Matrix.vecMul_injective_of_isUnit P.isUnit
  constructor
  · intro hW w hw
    obtain ⟨v, hv, rfl⟩ := Submodule.mem_map.mp hw
    rw [Matrix.vecMulLinear_apply, ← hinter v]
    exact Submodule.mem_map.mpr ⟨matrixPLT σ δ M₂ v, hW v hv, rfl⟩
  · intro hW v hv
    have hmem := hW (v ᵥ* (P : Matrix ι ι R)) (Submodule.mem_map.mpr ⟨v, hv, rfl⟩)
    rw [← hinter v] at hmem
    obtain ⟨u, hu, hu_eq⟩ := Submodule.mem_map.mp hmem
    rw [Matrix.vecMulLinear_apply] at hu_eq
    rwa [← hinj hu_eq]

end Intertwiners

end MatrixPLT

/-! ### 4. Companion matrix, matrix skew evaluation, and Leroy's idealizer criterion -/

section CompanionMatrix

open PaperLib.OreExtension (PetitAlgebra idealizer mem_idealizer_iff modByUnit_mul_modByUnit_right)

variable {k R : Type*} [CommSemiring k] [Ring R] [Algebra k R]
  {σ : R →ₐ[k] R} {δ : SigmaDerivation σ}

/-- The `(f.natDegree) × (f.natDegree)` companion matrix of an Ore polynomial `f` over `R`:
rows `i` with `i.1 + 1 < f.natDegree` shift the standard row basis (`1` at `(i, i + 1)`), while
the last row `i.1 + 1 = f.natDegree` holds the negated left coefficients `-(coeff f j)`. -/
def companionMatrix (f : OreExtension σ δ) :
    Matrix (Fin f.natDegree) (Fin f.natDegree) R :=
  Matrix.of fun i j ↦
    if i.1 + 1 < f.natDegree then (if i.1 + 1 = j.1 then 1 else 0) else -(coeff f j.1)

/-- Defining formula for `companionMatrix`. -/
theorem companionMatrix_def (f : OreExtension σ δ) :
    companionMatrix f = Matrix.of fun i j ↦
      if i.1 + 1 < f.natDegree then (if i.1 + 1 = j.1 then 1 else 0) else -(coeff f j.1) :=
  rfl

/-- Shift rows of `companionMatrix f` (`i.1 + 1 < f.natDegree`). -/
theorem companionMatrix_apply_lt {f : OreExtension σ δ} {i j : Fin f.natDegree}
    (hi : i.1 + 1 < f.natDegree) :
    companionMatrix f i j = if i.1 + 1 = j.1 then 1 else 0 := by
  simp [companionMatrix, hi]

/-- Last row of `companionMatrix f` (`i.1 + 1 = f.natDegree`). -/
theorem companionMatrix_apply_last {f : OreExtension σ δ} {i j : Fin f.natDegree}
    (hi : i.1 + 1 = f.natDegree) :
    companionMatrix f i j = -(coeff f j.1) := by
  simp [companionMatrix, hi]

/-- Matrix Lam–Leroy skew evaluation `evalMatrix σ δ M g` of an Ore polynomial `g : OreExtension
σ δ` at a square matrix `M : Matrix ι ι R`, defined as
`∑ i ∈ g.toFinsupp.support, coeff g i • normPower σ.mapMatrix δ.mapMatrix M i`. -/
def evalMatrix {ι : Type*} [Fintype ι] [DecidableEq ι] (σ : R →ₐ[k] R)
    (δ : SigmaDerivation σ) (M : Matrix ι ι R) (g : OreExtension σ δ) : Matrix ι ι R :=
  ∑ i ∈ g.toFinsupp.support, coeff g i • normPower σ.mapMatrix δ.mapMatrix M i

/-- Defining finite-support sum formula for `evalMatrix`. -/
theorem evalMatrix_def {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι R)
    (g : OreExtension σ δ) :
    evalMatrix σ δ M g =
      ∑ i ∈ g.toFinsupp.support, coeff g i • normPower σ.mapMatrix δ.mapMatrix M i :=
  rfl

/-- Diagonal-matrix form of `evalMatrix_def`. -/
theorem evalMatrix_eq_sum_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι R)
    (g : OreExtension σ δ) :
    evalMatrix σ δ M g =
      ∑ i ∈ g.toFinsupp.support,
        Matrix.diagonal (fun _ ↦ coeff g i) * normPower σ.mapMatrix δ.mapMatrix M i :=
  Finset.sum_congr rfl fun _ _ ↦ Matrix.smul_eq_diagonal_mul _ _

private def scalarToMatrixOreHom (σ : R →ₐ[k] R) (δ : SigmaDerivation σ)
    (ι : Type*) [Fintype ι] [DecidableEq ι] :
    OreExtension σ δ →+* OreExtension (σ.mapMatrix (m := ι)) δ.mapMatrix :=
  mapRingHom (Matrix.scalar ι)
    (fun a ↦ by ext i j; by_cases hij : i = j <;> simp [hij])
    (fun a ↦ by ext i j; by_cases hij : i = j <;> simp [hij])

private theorem scalarToMatrixOreHom_C {ι : Type*} [Fintype ι] [DecidableEq ι] (r : R) :
    scalarToMatrixOreHom σ δ ι (C r) = C (Matrix.scalar ι r) :=
  mapRingHom_C _ _ _ r

private theorem scalarToMatrixOreHom_X {ι : Type*} [Fintype ι] [DecidableEq ι] :
    scalarToMatrixOreHom σ δ ι X = X :=
  mapRingHom_X _ _ _

private theorem evalMatrix_eq_skewEval {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι R) (g : OreExtension σ δ) :
    evalMatrix σ δ M g =
      skewEval (σ := σ.mapMatrix) (δ := δ.mapMatrix) M (scalarToMatrixOreHom σ δ ι g) := by
  rw [evalMatrix]
  conv_rhs => rw [← sum_monomial_eq g, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, scalarToMatrixOreHom_C,
    scalarToMatrixOreHom_X, skewEval_C_mul, skewEval_X_pow, Matrix.scalar_apply,
    ← Matrix.smul_eq_diagonal_mul]

@[simp, grind =]
theorem evalMatrix_C {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι R) (r : R) :
    evalMatrix σ δ M (C r) = Matrix.diagonal (fun _ ↦ r) := by
  rw [evalMatrix_eq_skewEval, scalarToMatrixOreHom_C, skewEval_C, Matrix.scalar_apply]

/-- Constant evaluation `evalMatrix σ δ M (C r)` expressed via `Matrix.scalar ι r`. -/
theorem evalMatrix_C_eq_scalar {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι R)
    (r : R) :
    evalMatrix σ δ M (C r) = Matrix.scalar ι r := by
  rw [evalMatrix_C, Matrix.scalar_apply]

@[simp, grind =]
theorem evalMatrix_one {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι R) :
    evalMatrix σ δ M 1 = 1 := by
  rw [evalMatrix_eq_skewEval, map_one, skewEval_one]

@[simp, grind =]
theorem evalMatrix_X {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι R) :
    evalMatrix σ δ M X = M := by
  rw [evalMatrix_eq_skewEval, scalarToMatrixOreHom_X, skewEval_X]

@[simp, grind =]
theorem evalMatrix_X_pow {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι R) (m : ℕ) :
    evalMatrix σ δ M (X ^ m) = normPower σ.mapMatrix δ.mapMatrix M m := by
  rw [evalMatrix_eq_skewEval, map_pow, scalarToMatrixOreHom_X, skewEval_X_pow]

@[simp, grind =]
theorem evalMatrix_zero {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι R) :
    evalMatrix σ δ M 0 = 0 := by
  rw [evalMatrix_eq_skewEval, map_zero, _root_.map_zero]

@[simp, grind =]
theorem evalMatrix_add {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι R)
    (g h : OreExtension σ δ) :
    evalMatrix σ δ M (g + h) = evalMatrix σ δ M g + evalMatrix σ δ M h := by
  simp only [evalMatrix_eq_skewEval, map_add]

@[simp, grind =]
theorem evalMatrix_neg {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι R)
    (g : OreExtension σ δ) :
    evalMatrix σ δ M (-g) = -evalMatrix σ δ M g := by
  simp only [evalMatrix_eq_skewEval, map_neg]

@[simp, grind =]
theorem evalMatrix_sub {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι R)
    (g h : OreExtension σ δ) :
    evalMatrix σ δ M (g - h) = evalMatrix σ δ M g - evalMatrix σ δ M h := by
  simp only [evalMatrix_eq_skewEval, map_sub]

/-- Left `C r` multiplication scales `evalMatrix σ δ M g` on the left by `Matrix.scalar ι r`. -/
theorem evalMatrix_C_mul {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι R)
    (r : R) (g : OreExtension σ δ) :
    evalMatrix σ δ M (C r * g) = Matrix.scalar ι r * evalMatrix σ δ M g := by
  rw [evalMatrix_eq_skewEval, evalMatrix_eq_skewEval, map_mul, scalarToMatrixOreHom_C,
    skewEval_C_mul]

@[simp, grind =]
theorem evalMatrix_smul {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι R)
    (r : R) (g : OreExtension σ δ) :
    evalMatrix σ δ M (r • g) = r • evalMatrix σ δ M g := by
  rw [smul_eq_C_mul, evalMatrix_C_mul, Matrix.scalar_apply, ← Matrix.smul_eq_diagonal_mul]

@[simp, grind =]
theorem evalMatrix_X_mul {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι R)
    (g : OreExtension σ δ) :
    evalMatrix σ δ M (X * g) =
      σ.mapMatrix (evalMatrix σ δ M g) * M + δ.mapMatrix (evalMatrix σ δ M g) := by
  rw [evalMatrix_eq_skewEval, evalMatrix_eq_skewEval, map_mul, scalarToMatrixOreHom_X,
    skewEval_X_mul]

private theorem normPower_mapMatrix_id_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι R) (m : ℕ) :
    normPower (AlgHom.id k R).mapMatrix (0 : SigmaDerivation (AlgHom.id k R)).mapMatrix M m =
      M ^ m := by
  induction m with
  | zero => rw [normPower_zero, pow_zero]
  | succ m ih =>
    rw [normPower_succ, ih, TauCeti.SigmaDerivation.mapMatrix_zero,
      TauCeti.SigmaDerivation.coe_zero, Pi.zero_apply, add_zero, AlgHom.mapMatrix_id,
      AlgHom.id_apply, pow_succ]

/-- When `σ = AlgHom.id k R` and `δ = 0`, `evalMatrix` evaluates the ordinary matrix polynomial
`∑ i, coeff g i • M ^ i`. -/
theorem evalMatrix_id_zero {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι R)
    (g : OreExtension (AlgHom.id k R) 0) :
    evalMatrix (AlgHom.id k R) 0 M g = ∑ i ∈ g.toFinsupp.support, coeff g i • M ^ i := by
  rw [evalMatrix_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [normPower_mapMatrix_id_zero]

private theorem single_one_vecMul_normPower {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι R) (r : ι) (m : ℕ) :
    Pi.single r (1 : R) ᵥ* normPower σ.mapMatrix δ.mapMatrix M m =
      (matrixPLT σ δ M)^[m] (Pi.single r (1 : R)) := by
  have hwσ : σ ∘ Pi.single r (1 : R) = Pi.single r (1 : R) := by
    ext i; by_cases hi : i = r <;> simp [hi]
  have hwδ : δ ∘ Pi.single r (1 : R) = 0 := by
    ext i; by_cases hi : i = r <;> simp [hi]
  have hstep : ∀ A : Matrix ι ι R,
      Pi.single r (1 : R) ᵥ* (σ.mapMatrix A * M + δ.mapMatrix A) =
        matrixPLT σ δ M (Pi.single r (1 : R) ᵥ* A) := fun A ↦ by
    obtain ⟨hσ, hδ⟩ := vecMul_comp_sigma_delta (σ := σ) (δ := δ) (Pi.single r (1 : R)) A
    rw [matrixPLT_eq_vecMul, hσ, hδ, hwσ, hwδ, Matrix.zero_vecMul, add_zero,
      Matrix.vecMul_add, Matrix.vecMul_vecMul]
    rfl
  induction m with
  | zero => simp
  | succ m ih => rw [normPower_succ, Function.iterate_succ_apply', hstep, ih]

/-- For every matrix `M`, Ore polynomial `g`, and index `r`, multiplying the `r`-th standard basis
row vector on the right by `evalMatrix σ δ M g` evaluates the PLT action of `g` on `Pi.single r 1`.
-/
theorem single_one_vecMul_evalMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι R) (g : OreExtension σ δ) (r : ι) :
    Pi.single r (1 : R) ᵥ* evalMatrix σ δ M g =
      evalPLT (matrixPLT σ δ M) g (Pi.single r (1 : R)) := by
  rw [evalMatrix_def, Matrix.vecMul_sum]
  have hrhs :
      evalPLT (matrixPLT σ δ M) g (Pi.single r (1 : R)) =
        ∑ i ∈ g.toFinsupp.support,
          coeff g i • (matrixPLT σ δ M)^[i] (Pi.single r (1 : R)) := by
    conv_lhs => rw [← sum_monomial_eq g]
    have hadd (s : Finset ℕ) :
        evalPLT (matrixPLT σ δ M) (∑ i ∈ s, monomial i (coeff g i)) (Pi.single r (1 : R)) =
          ∑ i ∈ s, evalPLT (matrixPLT σ δ M) (monomial i (coeff g i)) (Pi.single r (1 : R)) := by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => simp [Finset.sum_insert ha, ih]
    rw [hadd]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← C_mul_X_pow_eq_monomial, evalPLT_C_mul, evalPLT_X_pow]
  rw [hrhs]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← single_one_vecMul_normPower]
  ext j; simp

private theorem coeff_modByUnit_X_pow_natDegree {f : OreExtension σ δ}
    (hf : f.Monic) (hm : 1 ≤ f.natDegree) (j : Fin f.natDegree) :
    coeff (modByUnit (X ^ f.natDegree) hf.isUnit_leadingCoeff) j.1 = -(coeff f j.1) := by
  have hsub_deg : (X (σ := σ) (δ := δ) ^ f.natDegree - f).natDegree < f.natDegree := by
    have hle : (X (σ := σ) (δ := δ) ^ f.natDegree - f).natDegree ≤ f.natDegree - 1 := by
      refine natDegree_le_iff.mpr fun m hm' ↦ ?_
      rw [coeff_sub, X_pow_eq_monomial, coeff_monomial]
      by_cases hmf : m = f.natDegree
      · subst hmf
        simp [← leadingCoeff_def, monic_iff.mp hf]
      · have hm_gt : f.natDegree < m := by omega
        simp [hm_gt.ne, coeff_eq_zero_of_natDegree_lt hm_gt]
    omega
  have hmod : modByUnit (X ^ f.natDegree) hf.isUnit_leadingCoeff = X ^ f.natDegree - f :=
    (eq_divByUnit_and_modByUnit_of_eq (s := 1) hf.isUnit_leadingCoeff
      (by rw [one_mul, add_sub_cancel]) (Or.inr hsub_deg)).2.symm
  rw [hmod, coeff_sub, X_pow_eq_monomial, coeff_monomial]
  split_ifs with hj
  · exact absurd hj j.2.ne'
  · exact zero_sub _

private theorem toOre_ofOre_X_pow_lt {f : OreExtension σ δ}
    (hf : f.Monic) (hm : 1 ≤ f.natDegree) {m : ℕ} (hm_lt : m < f.natDegree) :
    (PetitAlgebra.ofOre (hf := hf.isUnit_leadingCoeff) (hm := hm) (X ^ m)).toOre = X ^ m := by
  rcases subsingleton_or_nontrivial R with hsub | _
  · have : Subsingleton (OreExtension σ δ) := toFinsupp_injective.subsingleton
    exact Subsingleton.elim _ _
  · exact PetitAlgebra.toOre_ofOre_of_natDegree_lt (by rw [natDegree_X_pow]; exact hm_lt)

private theorem ofOre_sum {ι : Type*} {f : OreExtension σ δ}
    (hf : IsUnit f.leadingCoeff) (hm : 1 ≤ f.natDegree)
    (s : Finset ι) (F : ι → OreExtension σ δ) :
    PetitAlgebra.ofOre (hf := hf) (hm := hm) (∑ i ∈ s, F i) =
      ∑ i ∈ s, PetitAlgebra.ofOre (hf := hf) (hm := hm) (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private theorem evalPLT_companionMatrix_eq_modByUnit {f : OreExtension σ δ}
    (hf : f.Monic) (hm : 1 ≤ f.natDegree) (g : OreExtension σ δ)
    (x : PetitAlgebra hf.isUnit_leadingCoeff hm) (j : Fin f.natDegree) :
    evalPLT (matrixPLT σ δ (companionMatrix f)) g (fun i ↦ coeff x.toOre i.1) j =
      coeff (modByUnit (g * x.toOre) hf.isUnit_leadingCoeff) j.1 := by
  let v : PetitAlgebra hf.isUnit_leadingCoeff hm → (Fin f.natDegree → R) :=
    fun y i ↦ coeff y.toOre i.1
  have hv_add : ∀ y₁ y₂, v (y₁ + y₂) = v y₁ + v y₂ := fun _ _ ↦ by ext i; simp [v]
  have hv_smul : ∀ (r : R) y, v (r • y) = r • v y := fun _ _ ↦ by ext i; simp [v]
  have hsum_v : ∀ (s : Finset (Fin f.natDegree))
      (F : Fin f.natDegree → PetitAlgebra hf.isUnit_leadingCoeff hm),
      v (∑ i ∈ s, F i) = ∑ i ∈ s, v (F i) := by
    intro s F
    induction s using Finset.induction_on with
    | empty => ext k; simp [v]
    | insert a s ha ih => rw [Finset.sum_insert ha, hv_add, ih, Finset.sum_insert ha]
  have hX_step : ∀ y : PetitAlgebra hf.isUnit_leadingCoeff hm,
      matrixPLT σ δ (companionMatrix f) (v y) =
        v (PetitAlgebra.ofOre (X * y.toOre)) := fun y ↦ by
    have hy_sum : y.toOre = ∑ i : Fin f.natDegree, C (v y i) * X ^ (i : ℕ) := by
      have h1 : y = ∑ i : Fin f.natDegree, v y i • PetitAlgebra.monomialBasis i := by
        simpa [v] using
          ((PetitAlgebra.monomialBasis (hf := hf.isUnit_leadingCoeff) (hm := hm)).sum_repr y).symm
      have h2 := congrArg PetitAlgebra.toOre h1
      have hto : ∀ (s : Finset (Fin f.natDegree))
          (F : Fin f.natDegree → PetitAlgebra hf.isUnit_leadingCoeff hm),
          (∑ i ∈ s, F i).toOre = ∑ i ∈ s, (F i).toOre := by
        intro s F
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih => simp [Finset.sum_insert ha, ih]
      rw [hto] at h2
      refine h2.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
      rw [PetitAlgebra.toOre_smul_R, PetitAlgebra.monomialBasis_apply,
        toOre_ofOre_X_pow_lt hf hm i.2]
    have hX_sum : PetitAlgebra.ofOre (hf := hf.isUnit_leadingCoeff) (hm := hm) (X * y.toOre) =
        ∑ i : Fin f.natDegree,
          (σ (v y i) • PetitAlgebra.ofOre (X ^ (i.1 + 1)) +
            δ (v y i) • PetitAlgebra.ofOre (X ^ (i : ℕ))) := by
      conv_lhs => rw [hy_sum, Finset.mul_sum, ofOre_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← mul_assoc, X_mul_C, add_mul, PetitAlgebra.ofOre_add,
        mul_assoc (C (σ (v y i))), ← pow_succ', PetitAlgebra.ofOre_C_mul,
        PetitAlgebra.ofOre_C_mul]
    have hv_sum : v (PetitAlgebra.ofOre (X * y.toOre)) =
        ∑ i : Fin f.natDegree,
          (σ (v y i) • v (PetitAlgebra.ofOre (X ^ (i.1 + 1))) +
            δ (v y i) • v (PetitAlgebra.ofOre (X ^ (i : ℕ)))) := by
      rw [hX_sum, hsum_v]
      refine Finset.sum_congr rfl fun i _ ↦ by rw [hv_add, hv_smul, hv_smul]
    ext k
    rw [hv_sum, Finset.sum_apply, matrixPLT_apply]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      congr 1
      by_cases hi : i.1 + 1 < f.natDegree
      · rw [companionMatrix_apply_lt hi]
        dsimp only [v]
        rw [toOre_ofOre_X_pow_lt hf hm hi, X_pow_eq_monomial, coeff_monomial]
      · have hlast : i.1 + 1 = f.natDegree := by omega
        rw [companionMatrix_apply_last hlast]
        dsimp only [v]
        rw [PetitAlgebra.toOre_ofOre, hlast]
        exact (coeff_modByUnit_X_pow_natDegree hf hm k).symm
    · rw [Finset.sum_eq_single k]
      · dsimp only [v]
        rw [toOre_ofOre_X_pow_lt hf hm k.2, X_pow_eq_monomial, coeff_monomial]
        simp
      · intro i _ hik
        dsimp only [v]
        rw [toOre_ofOre_X_pow_lt hf hm i.2, X_pow_eq_monomial, coeff_monomial]
        split_ifs with h
        · exact absurd (Fin.ext h) hik
        · exact mul_zero _
      · exact fun hk ↦ absurd (Finset.mem_univ k) hk
  have hmain : ∀ g : OreExtension σ δ, ∀ y : PetitAlgebra hf.isUnit_leadingCoeff hm,
      evalPLT (matrixPLT σ δ (companionMatrix f)) g (v y) =
        v (PetitAlgebra.ofOre (g * y.toOre)) := by
    intro g
    induction g using induction_on_mul with
    | C r => intro y; rw [evalPLT_C, PetitAlgebra.ofOre_C_mul, PetitAlgebra.ofOre_toOre, hv_smul]
    | X => intro y; rw [evalPLT_X, hX_step y]
    | add g₁ g₂ ih₁ ih₂ =>
      intro y; rw [evalPLT_add, ih₁ y, ih₂ y, add_mul, PetitAlgebra.ofOre_add, hv_add]
    | mul g₁ g₂ ih₁ ih₂ =>
      intro y
      rw [evalPLT_mul, ih₂ y, ih₁, mul_assoc, PetitAlgebra.toOre_ofOre]
      congr 1
      exact PetitAlgebra.ext (modByUnit_mul_modByUnit_right g₁ (g₂ * y.toOre) _)
  simpa only [v, PetitAlgebra.toOre_ofOre] using congrFun (hmain g x) j

/-- **Companion Matrix Row-Evaluation Formula**: for any monic `f : OreExtension σ δ` with
`1 ≤ f.natDegree` and any `r : Fin f.natDegree`, the `r`-th row of
`evalMatrix σ δ (companionMatrix f) g` records the coefficients of `modByUnit (g * X ^ r) hf`. -/
theorem single_one_vecMul_evalMatrix_companionMatrix {f : OreExtension σ δ}
    (hf : f.Monic) (hm : 1 ≤ f.natDegree) (g : OreExtension σ δ) (r : Fin f.natDegree) :
    Pi.single r (1 : R) ᵥ* evalMatrix σ δ (companionMatrix f) g =
      fun j ↦ coeff (modByUnit (g * X ^ (r : ℕ)) hf.isUnit_leadingCoeff) j.1 := by
  let x : PetitAlgebra hf.isUnit_leadingCoeff hm := PetitAlgebra.ofOre (X ^ (r : ℕ))
  have hx_to : x.toOre = X ^ (r : ℕ) := toOre_ofOre_X_pow_lt hf hm r.2
  have hv_eq : (fun i : Fin f.natDegree ↦ coeff x.toOre i.1) = Pi.single r (1 : R) := by
    ext i
    rw [hx_to, X_pow_eq_monomial, coeff_monomial]
    by_cases hri : (r : ℕ) = (i : ℕ)
    · simp [Fin.ext hri]
    · simp [hri, Pi.single_eq_of_ne (fun h ↦ hri (congrArg Fin.val h).symm)]
  rw [single_one_vecMul_evalMatrix, ← hv_eq]
  ext j
  rw [evalPLT_companionMatrix_eq_modByUnit hf hm g x j, hx_to]

/-- Kernel characterization of `evalMatrix σ δ (companionMatrix f) g = 0`: the evaluation matrix
vanishes if and only if `g * X ^ r ∈ Ideal.span {f}` for all `r < f.natDegree`. -/
theorem evalMatrix_companionMatrix_eq_zero_iff {f : OreExtension σ δ}
    (hf : f.Monic) (hm : 1 ≤ f.natDegree) (g : OreExtension σ δ) :
    evalMatrix σ δ (companionMatrix f) g = 0 ↔
      ∀ r : Fin f.natDegree, g * X ^ (r : ℕ) ∈ Ideal.span ({f} : Set (OreExtension σ δ)) := by
  have hrow : ∀ r : Fin f.natDegree,
      (∀ j : Fin f.natDegree, coeff (modByUnit (g * X ^ (r : ℕ)) hf.isUnit_leadingCoeff) j.1 = 0) ↔
        g * X ^ (r : ℕ) ∈ Ideal.span ({f} : Set (OreExtension σ δ)) := fun r ↦ by
    rw [← modByUnit_eq_zero_iff _ hf.isUnit_leadingCoeff]
    refine ⟨fun h ↦ ext fun n ↦ ?_, fun h j ↦ by rw [h, coeff_zero]⟩
    by_cases hn : n < f.natDegree
    · exact (h ⟨n, hn⟩).trans (coeff_zero n).symm
    · have hlt : (modByUnit (g * X ^ (r : ℕ)) hf.isUnit_leadingCoeff).natDegree < f.natDegree := by
        rcases modByUnit_eq_zero_or_natDegree_lt (g * X ^ (r : ℕ)) hf.isUnit_leadingCoeff with
          h0 | hlt
        · rw [h0, natDegree_zero]; exact hm
        · exact hlt
      exact (coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hlt (not_lt.mp hn))).trans
        (coeff_zero n).symm
  rw [Matrix.ext_iff_vecMul]
  constructor
  · intro h0 r
    have hr := congrFun (h0 (Pi.single r 1))
    rw [single_one_vecMul_evalMatrix_companionMatrix hf hm g r, Matrix.vecMul_zero] at hr
    exact (hrow r).mp hr
  · intro h v
    have hzero : evalMatrix σ δ (companionMatrix f) g = 0 := by
      ext r j
      have hr := (hrow r).mpr (h r) j
      have hvec := congrFun (single_one_vecMul_evalMatrix_companionMatrix hf hm g r) j
      simpa [Matrix.single_one_vecMul, hr] using hvec
    rw [hzero, Matrix.vecMul_zero]

/-- **Leroy's Idealizer Theorem** (`1 < f.natDegree`): for a monic Ore polynomial `f` of degree
strictly greater than `1`, the following are equivalent:
1. `X ∈ idealizer f` (`f * X ∈ Ideal.span {f}`),
2. `∀ g : OreExtension σ δ, g ∈ Ideal.span {f} ↔ evalMatrix σ δ (companionMatrix f) g = 0`,
3. `evalMatrix σ δ (companionMatrix f) f = 0`. -/
theorem idealizer_companionMatrix_tfae {f : OreExtension σ δ}
    (hf : f.Monic) (hm2 : 1 < f.natDegree) :
    List.TFAE
      [ X ∈ idealizer f,
        ∀ g : OreExtension σ δ, g ∈ Ideal.span ({f} : Set (OreExtension σ δ)) ↔
          evalMatrix σ δ (companionMatrix f) g = 0,
        evalMatrix σ δ (companionMatrix f) f = 0 ] := by
  have hm : 1 ≤ f.natDegree := hm2.le
  tfae_have 1 → 2 := fun hX g ↦ by
    rw [evalMatrix_companionMatrix_eq_zero_iff hf hm g]
    refine ⟨fun hg r ↦ ?_, fun hg ↦ ?_⟩
    · obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton'.mp hg
      have hXr : f * X ^ (r : ℕ) ∈ Ideal.span ({f} : Set (OreExtension σ δ)) :=
        (mem_idealizer_iff).mp (pow_mem hX r)
      rw [mul_assoc]
      exact (Ideal.span ({f} : Set (OreExtension σ δ))).mul_mem_left q hXr
    · simpa using hg ⟨0, hm⟩
  tfae_have 2 → 3 := fun h ↦ (h f).mp (Ideal.mem_span_singleton_self f)
  tfae_have 3 → 1 := fun hf0 ↦ by
    have h := (evalMatrix_companionMatrix_eq_zero_iff hf hm f).mp hf0 ⟨1, hm2⟩
    simpa [mem_idealizer_iff] using h
  tfae_finish

end CompanionMatrix

/-! ### 5. Concrete nontrivial positive and sharpness witnesses -/

section Witnesses

open PaperLib.OreExtension (idealizer mem_idealizer_iff)

/-- Noncommutative degree-2 positive witness over `DualNumber ℤ` with sign-flipping twist
`ε ↦ -ε`: `f = X ^ 2 + C DualNumber.eps * X` is monic of degree `2`, has `X ∈ idealizer f`
(`f * X = (X + C (2 * DualNumber.eps)) * f`), and satisfies
`evalMatrix _ _ (companionMatrix f) f = 0`. -/
theorem idealizer_companionMatrix_dualNumber_witness :
    let σ : DualNumber ℤ →ₐ[ℤ] DualNumber ℤ :=
      DualNumber.lift ⟨(Algebra.ofId ℤ (DualNumber ℤ), -DualNumber.eps),
        by simp, fun _ ↦ (DualNumber.commute_eps_left _).neg_left⟩
    let f : OreExtension σ 0 :=
      (X : OreExtension σ 0) ^ 2 + C (DualNumber.eps : DualNumber ℤ) * X
    1 < f.natDegree ∧ f.Monic ∧ X ∈ idealizer f ∧
      evalMatrix σ 0 (companionMatrix f) f = 0 := by
  intro σ f
  have hσ_eps : σ (DualNumber.eps : DualNumber ℤ) = -DualNumber.eps := by
    simp [σ]
  have hf_deg : f.natDegree = 2 := by
    refine le_antisymm ((natDegree_add_le _ _).trans
      (max_le (by simp) ((natDegree_mul_le _ _).trans (by simp)))) (le_natDegree_of_ne_zero ?_)
    rw [coeff_add, X_pow_eq_monomial, coeff_monomial, ← pow_one X, C_mul_X_pow_eq_monomial,
      coeff_monomial]
    simp
  have hf_monic : f.Monic := by
    rw [monic_iff, leadingCoeff_def, hf_deg, coeff_add, X_pow_eq_monomial, coeff_monomial,
      ← pow_one X, C_mul_X_pow_eq_monomial, coeff_monomial]
    simp
  have hX_mem : X ∈ idealizer f := by
    rw [mem_idealizer_iff, Ideal.mem_span_singleton']
    refine ⟨X + C (2 * DualNumber.eps : DualNumber ℤ), ?_⟩
    have hXeps : (X : OreExtension σ 0) * C (DualNumber.eps : DualNumber ℤ) =
        C (-DualNumber.eps : DualNumber ℤ) * X := by
      rw [X_mul_C_zero, hσ_eps]
    have heps2 : (2 * DualNumber.eps : DualNumber ℤ) * DualNumber.eps = 0 := by
      rw [mul_assoc, DualNumber.eps_mul_eps, mul_zero]
    have h2eps : (-DualNumber.eps : DualNumber ℤ) + 2 * DualNumber.eps = DualNumber.eps := by
      rw [← neg_one_mul, ← add_mul]; norm_num
    have hC2eps : C (σ := σ) (δ := 0) ((-DualNumber.eps : DualNumber ℤ) + 2 * DualNumber.eps) =
        C DualNumber.eps := congrArg C h2eps
    have hX3 : (X : OreExtension σ 0) ^ 2 * X = X ^ 3 := by rw [← pow_succ]
    have hX3' : (X : OreExtension σ 0) * X ^ 2 = X ^ 3 := by rw [← pow_succ']
    have hXX : (X : OreExtension σ 0) * X = X ^ 2 := (sq X).symm
    change (X + C (2 * DualNumber.eps : DualNumber ℤ)) * f = f * X
    dsimp only [f]
    rw [add_mul, mul_add, mul_add, hX3', add_mul, hX3, mul_assoc, hXX,
      ← mul_assoc X (C (DualNumber.eps : DualNumber ℤ)) X, hXeps,
      mul_assoc (C (-DualNumber.eps : DualNumber ℤ)) X X, hXX,
      ← mul_assoc (C (2 * DualNumber.eps : DualNumber ℤ)) (C (DualNumber.eps : DualNumber ℤ)) X,
      ← C_mul, heps2, map_zero, zero_mul, add_zero,
      add_assoc,
      ← add_mul (C (-DualNumber.eps : DualNumber ℤ))
        (C (2 * DualNumber.eps : DualNumber ℤ)) (X ^ 2),
      ← map_add, hC2eps]
  have hm2 : 1 < f.natDegree := by omega
  exact ⟨hm2, hf_monic, hX_mem,
    ((idealizer_companionMatrix_tfae hf_monic hm2).out 1 3).mp hX_mem⟩

/-- Twisted degree-2 negative witness over `ℤ × ℤ` with coordinate-swap twist `Prod.swap`:
there exist a `ℤ`-algebra twist `σ` on `ℤ × ℤ` and `f = X ^ 2 - C (1, 0)` with `1 < f.natDegree`,
`f.Monic`, `X ∉ idealizer f`, and `evalMatrix σ 0 (companionMatrix f) f ≠ 0`. -/
theorem not_idealizer_companionMatrix_prodSwap_degTwo :
    ∃ (σ : ℤ × ℤ →ₐ[ℤ] ℤ × ℤ) (f : OreExtension σ 0),
      (∀ x : ℤ × ℤ, σ x = x.swap) ∧
      f = X ^ 2 - C (1, 0) ∧
      1 < f.natDegree ∧ f.Monic ∧ X ∉ idealizer f ∧
      evalMatrix σ 0 (companionMatrix f) f ≠ 0 := by
  let σ : ℤ × ℤ →ₐ[ℤ] ℤ × ℤ :=
    RingHom.toIntAlgHom
      { toFun := Prod.swap, map_one' := rfl, map_mul' := fun _ _ ↦ rfl,
        map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  let f : OreExtension σ 0 := X ^ 2 - C ((1 : ℤ), (0 : ℤ))
  have hf_deg : f.natDegree = 2 := by
    refine le_antisymm ((natDegree_sub_le _ _).trans (max_le (by simp) (by simp)))
      (le_natDegree_of_ne_zero ?_)
    rw [coeff_sub, X_pow_eq_monomial, coeff_monomial, coeff_C]; simp
  have hf_monic : f.Monic := by
    rw [monic_iff, leadingCoeff_def, hf_deg, coeff_sub, X_pow_eq_monomial, coeff_monomial,
      coeff_C]
    simp
  have hm2 : 1 < f.natDegree := by omega
  have hne : evalMatrix σ 0 (companionMatrix f) f ≠ 0 := by
    intro h0
    have hcoeff := congrFun (congrFun h0 ⟨1, hm2⟩) ⟨1, hm2⟩
    have hM : evalMatrix σ 0 (companionMatrix f) f =
        σ.mapMatrix (companionMatrix f) * companionMatrix f -
          Matrix.diagonal (fun _ : Fin f.natDegree ↦ (1, 0)) := by
      rw [evalMatrix_sub, evalMatrix_X_pow, evalMatrix_C, normPower_succ, normPower_one,
        TauCeti.SigmaDerivation.mapMatrix_zero,
        TauCeti.SigmaDerivation.coe_zero, Pi.zero_apply, add_zero]
    rw [hM, Matrix.sub_apply, Matrix.mul_apply] at hcoeff
    have hfin : (Finset.univ : Finset (Fin f.natDegree)) = {⟨0, by omega⟩, ⟨1, hm2⟩} := by
      ext ⟨_ | _ | k, hk⟩ <;> [simp; simp; omega]
    have h00 : companionMatrix f ⟨0, by omega⟩ ⟨1, hm2⟩ = 1 := by
      rw [companionMatrix_apply_lt (by omega : 0 + 1 < f.natDegree)]; simp
    have h10 : companionMatrix f ⟨1, hm2⟩ ⟨0, by omega⟩ = (1, 0) := by
      rw [companionMatrix_apply_last (by omega : 1 + 1 = f.natDegree)]
      simp [f, coeff_sub, X_pow_eq_monomial, coeff_monomial, coeff_C]
    have h11 : companionMatrix f ⟨1, hm2⟩ ⟨1, hm2⟩ = 0 := by
      rw [companionMatrix_apply_last (by omega : 1 + 1 = f.natDegree)]
      simp [f, coeff_sub, X_pow_eq_monomial, coeff_monomial, coeff_C]
    have hσ01 : σ (1, 0) = (0, 1) := rfl
    rw [hfin, Finset.sum_pair (by simp [Fin.ext_iff])] at hcoeff
    simp [AlgHom.mapMatrix_apply, h00, h10, h11, hσ01] at hcoeff
  exact ⟨σ, f, fun _ ↦ rfl, rfl, hm2, hf_monic,
    fun hmem ↦ hne (((idealizer_companionMatrix_tfae hf_monic hm2).out 1 3).mp hmem), hne⟩

/-- Sharpness witness for `1 < f.natDegree` in `idealizer_companionMatrix_tfae`: over `ℤ × ℤ`
with coordinate-swap twist, `f = X - C (1, 0)` is monic of degree `1` (`f.natDegree = 1`),
satisfies `evalMatrix σ 0 (companionMatrix f) f = 0`, yet `X ∉ idealizer f`. -/
theorem not_idealizer_companionMatrix_prodSwap_degOne :
    ∃ (σ : ℤ × ℤ →ₐ[ℤ] ℤ × ℤ) (f : OreExtension σ 0),
      (∀ x : ℤ × ℤ, σ x = x.swap) ∧
      f = X - C (1, 0) ∧
      f.natDegree = 1 ∧ f.Monic ∧ evalMatrix σ 0 (companionMatrix f) f = 0 ∧
      X ∉ idealizer f := by
  let σ : ℤ × ℤ →ₐ[ℤ] ℤ × ℤ :=
    RingHom.toIntAlgHom
      { toFun := Prod.swap, map_one' := rfl, map_mul' := fun _ _ ↦ rfl,
        map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  let f : OreExtension σ 0 := X - C ((1 : ℤ), (0 : ℤ))
  have hf_deg : f.natDegree = 1 := natDegree_X_sub_C (1, 0)
  have hf_monic : f.Monic := monic_X_sub_C (1, 0)
  have heval : evalMatrix σ 0 (companionMatrix f) f = 0 := by
    ext i j
    · have hi0 : i = ⟨0, by omega⟩ := Fin.ext (by omega)
      have hj0 : j = ⟨0, by omega⟩ := Fin.ext (by omega)
      subst hi0; subst hj0
      have hM00 : companionMatrix f ⟨0, by omega⟩ ⟨0, by omega⟩ = (1, 0) := by
        rw [companionMatrix_apply_last (by omega : 0 + 1 = f.natDegree)]
        simp [f, coeff_sub, coeff_X, coeff_C]
      simp [f, evalMatrix_sub, evalMatrix_X, evalMatrix_C, hM00]
    · have hi0 : i = ⟨0, by omega⟩ := Fin.ext (by omega)
      have hj0 : j = ⟨0, by omega⟩ := Fin.ext (by omega)
      subst hi0; subst hj0
      have hM00 : companionMatrix f ⟨0, by omega⟩ ⟨0, by omega⟩ = (1, 0) := by
        rw [companionMatrix_apply_last (by omega : 0 + 1 = f.natDegree)]
        simp [f, coeff_sub, coeff_X, coeff_C]
      simp [f, evalMatrix_sub, evalMatrix_X, evalMatrix_C, hM00]
  have hnot : X ∉ idealizer f := by
    intro hmem
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton'.mp ((mem_idealizer_iff).mp hmem)
    have hq_deg : q.natDegree ≤ 1 := by
      by_cases hq0 : q = 0
      · simp [hq0]
      · have hdeg := (natDegree_mul_le f X).trans (by rw [hf_deg, natDegree_X])
        have hq_mul : (q * f).natDegree = q.natDegree + f.natDegree :=
          hf_monic.natDegree_mul hq0
        rw [← hq, hq_mul, hf_deg] at hdeg
        omega
    have hCX : ∀ a : ℤ × ℤ, C (σ := σ) (δ := 0) a * X = monomial 1 a := fun a ↦ by
      rw [← pow_one X, C_mul_X_pow_eq_monomial]
    have hfx : f * X = X ^ 2 - C (1, 0) * X := by rw [sub_mul, sq]
    have hq_split : q = C (coeff q 0) + C (coeff q 1) * X := by
      ext m
      · rcases m with _ | _ | m
        · simp [hCX]
        · simp [hCX]
        · rw [coeff_eq_zero_of_natDegree_lt (by omega : q.natDegree < m + 2)]
          simp [hCX]
      · rcases m with _ | _ | m
        · simp [hCX]
        · simp [hCX]
        · rw [coeff_eq_zero_of_natDegree_lt (by omega : q.natDegree < m + 2)]
          simp [hCX]
    have hX10 : (X : OreExtension σ 0) * C (1, 0) = C (0, 1) * X := by
      rw [X_mul_C_zero]; rfl
    have hqf : q * f = C (coeff q 1) * X ^ 2 + C (coeff q 0 - coeff q 1 * (0, 1)) * X -
        C (coeff q 0 * (1, 0)) := by
      conv_lhs => rw [hq_split]
      rw [add_mul, mul_sub, mul_sub, mul_assoc (C (coeff q 1)) X X, ← sq,
        mul_assoc (C (coeff q 1)) X (C (1, 0)), hX10, ← mul_assoc (C (coeff q 1)) (C (0, 1)) X,
        ← C_mul, ← C_mul, map_sub, sub_mul]
      abel
    have hc0 := congrArg (fun p ↦ coeff p 0) hq
    have hc1 := congrArg (fun p ↦ coeff p 1) hq
    rw [hfx, hqf, coeff_sub, coeff_sub, coeff_add, C_mul_X_pow_eq_monomial,
      X_pow_eq_monomial, hCX, hCX] at hc0 hc1
    simp only [coeff_monomial, coeff_C] at hc0 hc1
    have h0 := congrArg Prod.fst hc0
    have h1 := congrArg Prod.fst hc1
    simp at h0 h1
    omega
  exact ⟨σ, f, fun _ ↦ rfl, rfl, hf_deg, hf_monic, heval, hnot⟩

end Witnesses

end TauCeti.OreExtension
