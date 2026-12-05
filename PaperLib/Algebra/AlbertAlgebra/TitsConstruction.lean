module

public import PaperLib.Algebra.AlbertAlgebra.CubicJordan

import Mathlib.RingTheory.Finiteness.Prod
import Mathlib.Tactic.LinearCombination

/-!
# Tits' First Construction of Cubic Jordan Algebras

Characteristic-free formalization of Tits' first construction $J(M_3(R), \mu)$ over $3 \times 3$
matrix algebras, its Springer--McCrimmon cubic norm structure, and its compatible $27$-dimensional
unital commutative Jordan algebra structure when $2 \in R^\times$:

1. **Tits' first construction (`CubicJordan.TitsFirstConstruction`)**: over any commutative ring
   `R` and unit `μ : Rˣ`, `TitsFirstConstruction R μ` models the graded triple module
   $M_3(R) \oplus M_3(R) \oplus M_3(R)$ with basepoint `1 = ⟨1, 0, 0⟩`, free finite `R`-module
   structure of rank `27` (`finrank_eq_twentySeven`), cubic norm `titsNorm`, quadratic adjoint
   `titsAdjoint`, symmetric bilinear trace pairing `titsTraceForm`, and functorial base-change
   `map`.
2. **Springer--McCrimmon cubic norm (`instCubicNorm`)**: we establish the iterated adjoint identity
   `(titsAdjoint u).titsAdjoint = titsNorm u • u` directly over every commutative ring `R`, deduce
   the remaining polarized cubic norm laws universally over the characteristic-zero polynomial
   domain `MvPolynomial (Bool × Fin 3 × Fin 3 × Fin 3) ℚ` via `CubicJordan.domain_norm_adjoint` /
   `domain_adjoint_freudenthal_*`, and equip `TitsFirstConstruction R μ` with `CubicNorm R` across
   all characteristics (including `2` and `3`).
3. **Compatible $27$-dimensional Jordan algebra (`instIsCubicJordan`, `instIsCommJordan`)**: when
   `Invertible (2 : R)`, Springer's product endows `TitsFirstConstruction R μ` with
   `NonAssocCommRing`, `IsCubicJordan R`, and `IsCommJordan`, together with the injective
   zero-grade subalgebra embedding `inlZeroLinearMap` / `inlZeroRingHom` from
   `(Matrix (Fin 3) (Fin 3) R)ˢʸᵐ`.

Parameter symmetries, $\mathrm{GL}_3(R)$ determinant twisting, universal splitting, pure-grade
Jordan inverses, and isotropic witnesses are developed in
`PaperLib.Algebra.AlbertAlgebra.TitsSymmetry`.

## Main declarations

- `CubicJordan.TitsFirstConstruction`
- `CubicJordan.TitsFirstConstruction`: `addEquivProd`, `linearEquivProd`, `finrank_eq_twentySeven`,
  `titsNorm`, `titsAdjoint`, `titsTraceForm`, `map`, `titsAdjoint_titsAdjoint`, `instCubicNorm`,
  `norm_eq_titsNorm`, `adjoint_eq_titsAdjoint`, `traceForm_eq_titsTraceForm`, `trace_apply_eq`,
  `spur_apply_eq`, `freudenthalProd_apply`, `inlZeroLinearMap`, `instNonAssocCommRing`,
  `instIsCubicJordan`, `instIsCommJordan`, `inlZeroRingHom`
-/

public section

namespace CubicJordan

/-! ### 1. Carrier, module structure, rank 27, and Tits invariants -/

/-- **Tits' first construction** $J(M_3(R), \mu) = M_3(R) \oplus M_3(R) \oplus M_3(R)$ over a
commutative ring `R` twisted by `μ : Rˣ`. -/
@[ext]
structure TitsFirstConstruction (R : Type*) [CommRing R] (μ : Rˣ) where
  /-- Zero-grade $3 \times 3$ matrix component $a_0 \in M_3(R)$. -/
  fst : Matrix (Fin 3) (Fin 3) R
  /-- First-grade $3 \times 3$ matrix component $a_1 \in M_3(R)$. -/
  snd : Matrix (Fin 3) (Fin 3) R
  /-- Second-grade $3 \times 3$ matrix component $a_2 \in M_3(R)$. -/
  trd : Matrix (Fin 3) (Fin 3) R

namespace TitsFirstConstruction

section CarrierModule

variable {R : Type*} [CommRing R] {μ : Rˣ}

/-- Zero triple `⟨0, 0, 0⟩` in `TitsFirstConstruction R μ`. -/
instance instZero : Zero (TitsFirstConstruction R μ) := ⟨⟨0, 0, 0⟩⟩

/-- Basepoint `1 = ⟨1, 0, 0⟩` in `TitsFirstConstruction R μ`. -/
instance instOne : One (TitsFirstConstruction R μ) := ⟨⟨1, 0, 0⟩⟩

/-- Default element `0` of `TitsFirstConstruction R μ`. -/
instance instInhabited : Inhabited (TitsFirstConstruction R μ) := ⟨0⟩

/-- Componentwise addition on `TitsFirstConstruction R μ`. -/
instance instAdd : Add (TitsFirstConstruction R μ) :=
  ⟨fun u v ↦ ⟨u.fst + v.fst, u.snd + v.snd, u.trd + v.trd⟩⟩

/-- Componentwise negation on `TitsFirstConstruction R μ`. -/
instance instNeg : Neg (TitsFirstConstruction R μ) := ⟨fun u ↦ ⟨-u.fst, -u.snd, -u.trd⟩⟩

/-- Componentwise subtraction on `TitsFirstConstruction R μ`. -/
instance instSub : Sub (TitsFirstConstruction R μ) :=
  ⟨fun u v ↦ ⟨u.fst - v.fst, u.snd - v.snd, u.trd - v.trd⟩⟩

/-- Componentwise scalar multiplication on `TitsFirstConstruction R μ`. -/
instance instSMul {S : Type*} [SMul S R] : SMul S (TitsFirstConstruction R μ) :=
  ⟨fun r u ↦ ⟨r • u.fst, r • u.snd, r • u.trd⟩⟩

/-- Zero-grade component of `0 : TitsFirstConstruction R μ`. -/
@[simp, grind =] theorem zero_fst : (0 : TitsFirstConstruction R μ).fst = 0 := by rfl

/-- First-grade component of `0 : TitsFirstConstruction R μ`. -/
@[simp, grind =] theorem zero_snd : (0 : TitsFirstConstruction R μ).snd = 0 := by rfl

/-- Second-grade component of `0 : TitsFirstConstruction R μ`. -/
@[simp, grind =] theorem zero_trd : (0 : TitsFirstConstruction R μ).trd = 0 := by rfl

/-- Zero-grade component of `1 : TitsFirstConstruction R μ`. -/
@[simp, grind =] theorem one_fst : (1 : TitsFirstConstruction R μ).fst = 1 := by rfl

/-- First-grade component of `1 : TitsFirstConstruction R μ`. -/
@[simp, grind =] theorem one_snd : (1 : TitsFirstConstruction R μ).snd = 0 := by rfl

/-- Second-grade component of `1 : TitsFirstConstruction R μ`. -/
@[simp, grind =] theorem one_trd : (1 : TitsFirstConstruction R μ).trd = 0 := by rfl

/-- Zero-grade component of a sum `u + v` in `TitsFirstConstruction R μ`. -/
@[simp, grind =] theorem add_fst (u v : TitsFirstConstruction R μ) :
    (u + v).fst = u.fst + v.fst := by rfl

/-- First-grade component of a sum `u + v` in `TitsFirstConstruction R μ`. -/
@[simp, grind =] theorem add_snd (u v : TitsFirstConstruction R μ) :
    (u + v).snd = u.snd + v.snd := by rfl

/-- Second-grade component of a sum `u + v` in `TitsFirstConstruction R μ`. -/
@[simp, grind =] theorem add_trd (u v : TitsFirstConstruction R μ) :
    (u + v).trd = u.trd + v.trd := by rfl

/-- Zero-grade component of a negation `-u` in `TitsFirstConstruction R μ`. -/
@[simp, grind =] theorem neg_fst (u : TitsFirstConstruction R μ) : (-u).fst = -u.fst := by rfl

/-- First-grade component of a negation `-u` in `TitsFirstConstruction R μ`. -/
@[simp, grind =] theorem neg_snd (u : TitsFirstConstruction R μ) : (-u).snd = -u.snd := by rfl

/-- Second-grade component of a negation `-u` in `TitsFirstConstruction R μ`. -/
@[simp, grind =] theorem neg_trd (u : TitsFirstConstruction R μ) : (-u).trd = -u.trd := by rfl

/-- Zero-grade component of a difference `u - v` in `TitsFirstConstruction R μ`. -/
@[simp, grind =] theorem sub_fst (u v : TitsFirstConstruction R μ) :
    (u - v).fst = u.fst - v.fst := by rfl

/-- First-grade component of a difference `u - v` in `TitsFirstConstruction R μ`. -/
@[simp, grind =] theorem sub_snd (u v : TitsFirstConstruction R μ) :
    (u - v).snd = u.snd - v.snd := by rfl

/-- Second-grade component of a difference `u - v` in `TitsFirstConstruction R μ`. -/
@[simp, grind =] theorem sub_trd (u v : TitsFirstConstruction R μ) :
    (u - v).trd = u.trd - v.trd := by rfl

/-- Zero-grade component of a scalar multiple `r • u` in `TitsFirstConstruction R μ`. -/
@[simp, grind =] theorem smul_fst {S : Type*} [SMul S R] (r : S) (u : TitsFirstConstruction R μ) :
    (r • u).fst = r • u.fst := by rfl

/-- First-grade component of a scalar multiple `r • u` in `TitsFirstConstruction R μ`. -/
@[simp, grind =] theorem smul_snd {S : Type*} [SMul S R] (r : S) (u : TitsFirstConstruction R μ) :
    (r • u).snd = r • u.snd := by rfl

/-- Second-grade component of a scalar multiple `r • u` in `TitsFirstConstruction R μ`. -/
@[simp, grind =] theorem smul_trd {S : Type*} [SMul S R] (r : S) (u : TitsFirstConstruction R μ) :
    (r • u).trd = r • u.trd := by rfl

variable (R μ) in
/-- Additive equivalence identifying `TitsFirstConstruction R μ` with $M_3(R)^3$. -/
def addEquivProd :
    TitsFirstConstruction R μ ≃+
      Matrix (Fin 3) (Fin 3) R × Matrix (Fin 3) (Fin 3) R × Matrix (Fin 3) (Fin 3) R :=
  { toFun := fun u ↦ (u.fst, u.snd, u.trd), invFun := fun p ↦ ⟨p.1, p.2.1, p.2.2⟩
    left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl }

variable (R μ) in
/-- Definitional unfolding of `addEquivProd`. -/
theorem addEquivProd_def : addEquivProd R μ =
    { toFun := fun u ↦ (u.fst, u.snd, u.trd), invFun := fun p ↦ ⟨p.1, p.2.1, p.2.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl } := by rfl

/-- Forward evaluation of `addEquivProd R μ`. -/
@[simp, grind =] theorem addEquivProd_apply (u : TitsFirstConstruction R μ) :
    addEquivProd R μ u = (u.fst, u.snd, u.trd) := by rfl

/-- Inverse evaluation of `addEquivProd R μ`. -/
@[simp, grind =] theorem addEquivProd_symm_apply
    (p : Matrix (Fin 3) (Fin 3) R × Matrix (Fin 3) (Fin 3) R × Matrix (Fin 3) (Fin 3) R) :
    (addEquivProd R μ).symm p = ⟨p.1, p.2.1, p.2.2⟩ := by rfl

/-- Abelian group structure on `TitsFirstConstruction R μ`. -/
instance instAddCommGroup : AddCommGroup (TitsFirstConstruction R μ) := by
  apply (addEquivProd R μ).injective.addCommGroup <;> intros <;> simp

/-- Additive group with `1` structure on `TitsFirstConstruction R μ`. -/
instance instAddCommGroupWithOne : AddCommGroupWithOne (TitsFirstConstruction R μ) :=
  { (inferInstance : AddCommGroup (TitsFirstConstruction R μ)) with one := 1 }

/-- Module action of any semiring `S` acting `R`-linearly on `R`. -/
instance instModule {S : Type*} [Semiring S] [Module S R] :
    Module S (TitsFirstConstruction R μ) :=
  (addEquivProd R μ).injective.module S (addEquivProd R μ).toAddMonoidHom fun _ _ ↦ by simp

variable (R μ) in
/-- `R`-linear isomorphism between `TitsFirstConstruction R μ` and `M_3(R) × M_3(R) × M_3(R)`. -/
def linearEquivProd :
    TitsFirstConstruction R μ ≃ₗ[R]
      Matrix (Fin 3) (Fin 3) R × Matrix (Fin 3) (Fin 3) R × Matrix (Fin 3) (Fin 3) R :=
  (addEquivProd R μ).toLinearEquiv fun _ _ ↦ by rfl

variable (R μ) in
/-- Definitional unfolding of `linearEquivProd`. -/
theorem linearEquivProd_def :
    linearEquivProd R μ = (addEquivProd R μ).toLinearEquiv (fun _ _ ↦ by rfl) := by rfl

/-- Forward evaluation of `linearEquivProd R μ`. -/
@[simp, grind =] theorem linearEquivProd_apply (u : TitsFirstConstruction R μ) :
    linearEquivProd R μ u = (u.fst, u.snd, u.trd) := by rfl

/-- Inverse evaluation of `linearEquivProd R μ`. -/
@[simp, grind =] theorem linearEquivProd_symm_apply
    (p : Matrix (Fin 3) (Fin 3) R × Matrix (Fin 3) (Fin 3) R × Matrix (Fin 3) (Fin 3) R) :
    (linearEquivProd R μ).symm p = ⟨p.1, p.2.1, p.2.2⟩ := by rfl

/-- `TitsFirstConstruction R μ` is a free `R`-module. -/
instance instModuleFree : Module.Free R (TitsFirstConstruction R μ) :=
  Module.Free.of_equiv (linearEquivProd R μ).symm

/-- `TitsFirstConstruction R μ` is a finitely generated `R`-module. -/
instance instModuleFinite : Module.Finite R (TitsFirstConstruction R μ) :=
  Module.Finite.equiv (linearEquivProd R μ).symm

/-- Over any nontrivial commutative ring `R`, `TitsFirstConstruction R μ` is nontrivial. -/
instance instNontrivial [Nontrivial R] : Nontrivial (TitsFirstConstruction R μ) :=
  ⟨⟨1, 0, fun h ↦ one_ne_zero <| by
    have h0 := congrArg (fun u : TitsFirstConstruction R μ ↦ u.fst 0 0) h
    simp only [one_fst, zero_fst, Matrix.one_apply_eq, Matrix.zero_apply] at h0; exact h0⟩⟩

variable (R μ) in
/-- Over any commutative ring `R` satisfying `StrongRankCondition R`, `TitsFirstConstruction R μ`
is a free `R`-module of rank `27`. -/
theorem finrank_eq_twentySeven [StrongRankCondition R] :
    Module.finrank R (TitsFirstConstruction R μ) = 27 := by
  rw [(linearEquivProd R μ).finrank_eq, Module.finrank_prod, Module.finrank_prod,
    Module.finrank_matrix, Fintype.card_fin, Module.finrank_self]

/-- Tits' cubic norm $N_\mu(a_0, a_1, a_2) = \det(a_0) + \mu \det(a_1) + \mu^{-1} \det(a_2) -
\mathrm{tr}(a_0 a_1 a_2)$. -/
def titsNorm (u : TitsFirstConstruction R μ) : R :=
  u.fst.det + (μ : R) * u.snd.det + (↑μ⁻¹ : R) * u.trd.det - (u.fst * u.snd * u.trd).trace

/-- Definitional unfolding of `titsNorm`. -/
theorem titsNorm_def (u : TitsFirstConstruction R μ) :
    u.titsNorm = u.fst.det + (μ : R) * u.snd.det + (↑μ⁻¹ : R) * u.trd.det -
      (u.fst * u.snd * u.trd).trace := by rfl

/-- Evaluation of `titsNorm` on a triple `⟨a₀, a₁, a₂⟩`. -/
@[simp, grind =] theorem titsNorm_mk (a₀ a₁ a₂ : Matrix (Fin 3) (Fin 3) R) :
    (⟨a₀, a₁, a₂⟩ : TitsFirstConstruction R μ).titsNorm =
      a₀.det + (μ : R) * a₁.det + (↑μ⁻¹ : R) * a₂.det - (a₀ * a₁ * a₂).trace := by rfl

/-- Tits' quadratic adjoint $(a_0, a_1, a_2)^\# = (a_0^{\mathrm{adj}} - a_1 a_2,\;
\mu^{-1} a_2^{\mathrm{adj}} - a_0 a_1,\; \mu a_1^{\mathrm{adj}} - a_2 a_0)$. -/
def titsAdjoint (u : TitsFirstConstruction R μ) : TitsFirstConstruction R μ :=
  ⟨u.fst.adjugate - u.snd * u.trd, (↑μ⁻¹ : R) • u.trd.adjugate - u.fst * u.snd,
   (μ : R) • u.snd.adjugate - u.trd * u.fst⟩

/-- Definitional unfolding of `titsAdjoint`. -/
theorem titsAdjoint_def (u : TitsFirstConstruction R μ) :
    u.titsAdjoint = ⟨u.fst.adjugate - u.snd * u.trd,
      (↑μ⁻¹ : R) • u.trd.adjugate - u.fst * u.snd,
      (μ : R) • u.snd.adjugate - u.trd * u.fst⟩ := by rfl

/-- Zero-grade component of `u.titsAdjoint`. -/
@[simp, grind =] theorem titsAdjoint_fst (u : TitsFirstConstruction R μ) :
    u.titsAdjoint.fst = u.fst.adjugate - u.snd * u.trd := by rfl

/-- First-grade component of `u.titsAdjoint`. -/
@[simp, grind =] theorem titsAdjoint_snd (u : TitsFirstConstruction R μ) :
    u.titsAdjoint.snd = (↑μ⁻¹ : R) • u.trd.adjugate - u.fst * u.snd := by rfl

/-- Second-grade component of `u.titsAdjoint`. -/
@[simp, grind =] theorem titsAdjoint_trd (u : TitsFirstConstruction R μ) :
    u.titsAdjoint.trd = (μ : R) • u.snd.adjugate - u.trd * u.fst := by rfl

variable (R μ) in
/-- Symmetric `R`-bilinear trace pairing $T(u, v) = \mathrm{tr}(a_0 b_0) +
\mathrm{tr}(a_1 b_2 + a_2 b_1)$. -/
def titsTraceForm : LinearMap.BilinForm R (TitsFirstConstruction R μ) :=
  LinearMap.mk₂ R (fun u v ↦ (u.fst * v.fst).trace + (u.snd * v.trd + u.trd * v.snd).trace)
    (fun u v w ↦ by simp only [add_fst, add_snd, add_trd, add_mul, Matrix.trace_add]; ring)
    (fun r u v ↦ by
      simp only [smul_fst, smul_snd, smul_trd, Matrix.smul_mul, ← smul_add, Matrix.trace_smul,
        smul_eq_mul]; ring)
    (fun u v w ↦ by simp only [add_fst, add_snd, add_trd, mul_add, Matrix.trace_add]; ring)
    (fun r u v ↦ by
      simp only [smul_fst, smul_snd, smul_trd, Matrix.mul_smul, ← smul_add, Matrix.trace_smul,
        smul_eq_mul]; ring)

variable (R μ) in
/-- Definitional unfolding of `titsTraceForm`. -/
theorem titsTraceForm_def : titsTraceForm R μ =
    LinearMap.mk₂ R (fun u v ↦ (u.fst * v.fst).trace + (u.snd * v.trd + u.trd * v.snd).trace)
      (fun u v w ↦ by simp only [add_fst, add_snd, add_trd, add_mul, Matrix.trace_add]; ring)
      (fun r u v ↦ by
        simp only [smul_fst, smul_snd, smul_trd, Matrix.smul_mul, ← smul_add, Matrix.trace_smul,
          smul_eq_mul]; ring)
      (fun u v w ↦ by simp only [add_fst, add_snd, add_trd, mul_add, Matrix.trace_add]; ring)
      (fun r u v ↦ by
        simp only [smul_fst, smul_snd, smul_trd, Matrix.mul_smul, ← smul_add, Matrix.trace_smul,
          smul_eq_mul]; ring) := by rfl

/-- Evaluation formula for `titsTraceForm R μ u v`. -/
@[simp, grind =] theorem titsTraceForm_apply (u v : TitsFirstConstruction R μ) :
    titsTraceForm R μ u v = (u.fst * v.fst).trace + (u.snd * v.trd + u.trd * v.snd).trace := by rfl

/-- Functorial base change of `TitsFirstConstruction R μ` along `φ : R →+* S`. -/
def map {S : Type*} [CommRing S] (φ : R →+* S) (u : TitsFirstConstruction R μ) :
    TitsFirstConstruction S (Units.map φ μ) :=
  ⟨φ.mapMatrix u.fst, φ.mapMatrix u.snd, φ.mapMatrix u.trd⟩

/-- Definitional unfolding of `TitsFirstConstruction.map`. -/
theorem map_def {S : Type*} [CommRing S] (φ : R →+* S) (u : TitsFirstConstruction R μ) :
    u.map φ = ⟨φ.mapMatrix u.fst, φ.mapMatrix u.snd, φ.mapMatrix u.trd⟩ := by rfl

/-- Zero-grade component of `u.map φ`. -/
@[simp, grind =] theorem map_fst {S : Type*} [CommRing S] (φ : R →+* S)
    (u : TitsFirstConstruction R μ) : (u.map φ).fst = φ.mapMatrix u.fst := by rfl

/-- First-grade component of `u.map φ`. -/
@[simp, grind =] theorem map_snd {S : Type*} [CommRing S] (φ : R →+* S)
    (u : TitsFirstConstruction R μ) : (u.map φ).snd = φ.mapMatrix u.snd := by rfl

/-- Second-grade component of `u.map φ`. -/
@[simp, grind =] theorem map_trd {S : Type*} [CommRing S] (φ : R →+* S)
    (u : TitsFirstConstruction R μ) : (u.map φ).trd = φ.mapMatrix u.trd := by rfl

/-- Base change `TitsFirstConstruction.map φ` preserves `0`. -/
@[simp, grind =] theorem map_zero {S : Type*} [CommRing S] (φ : R →+* S) :
    (0 : TitsFirstConstruction R μ).map φ = 0 := by ext i j <;> simp

/-- Base change `TitsFirstConstruction.map φ` preserves `1`. -/
@[simp, grind =] theorem map_one {S : Type*} [CommRing S] (φ : R →+* S) :
    (1 : TitsFirstConstruction R μ).map φ = 1 := by
  ext : 1 <;> [exact RingHom.map_one φ.mapMatrix; exact RingHom.map_zero φ.mapMatrix;
    exact RingHom.map_zero φ.mapMatrix]

/-- Base change `TitsFirstConstruction.map φ` preserves addition. -/
@[simp, grind =] theorem map_add {S : Type*} [CommRing S] (φ : R →+* S)
    (u v : TitsFirstConstruction R μ) : (u + v).map φ = u.map φ + v.map φ := by ext i j <;> simp

/-- Base change `TitsFirstConstruction.map φ` preserves subtraction. -/
@[simp, grind =] theorem map_sub {S : Type*} [CommRing S] (φ : R →+* S)
    (u v : TitsFirstConstruction R μ) : (u - v).map φ = u.map φ - v.map φ := by ext i j <;> simp

/-- Base change `TitsFirstConstruction.map φ` is `φ`-semilinear for scalar multiplication. -/
@[simp, grind =] theorem map_smul {S : Type*} [CommRing S] (φ : R →+* S) (r : R)
    (u : TitsFirstConstruction R μ) : (r • u).map φ = φ r • u.map φ := by ext i j <;> simp

private lemma ringHom_map_trace {S : Type*} [CommRing S] (φ : R →+* S)
    (M : Matrix (Fin 3) (Fin 3) R) : (φ.mapMatrix M).trace = φ M.trace := by
  simp [Matrix.trace_fin_three]

private lemma ringHom_mapMatrix_smul {S : Type*} [CommRing S] (φ : R →+* S) (r : R)
    (M : Matrix (Fin 3) (Fin 3) R) : φ.mapMatrix (r • M) = φ r • φ.mapMatrix M := by ext i j; simp

private lemma ringHom_mapMatrix_sub {S : Type*} [CommRing S] (φ : R →+* S)
    (A B : Matrix (Fin 3) (Fin 3) R) : φ.mapMatrix (A - B) = φ.mapMatrix A - φ.mapMatrix B := by
  ext i j; simp

/-- Base change commutes with `titsNorm`: `titsNorm (u.map φ) = φ u.titsNorm`. -/
@[simp, grind =]
theorem titsNorm_map {S : Type*} [CommRing S] (φ : R →+* S) (u : TitsFirstConstruction R μ) :
    (u.map φ).titsNorm = φ u.titsNorm := by
  have hinv : (↑(Units.map (φ : R →* S) μ)⁻¹ : S) = φ (↑μ⁻¹ : R) := by rw [← _root_.map_inv]; rfl
  have hμ : ((Units.map (φ : R →* S) μ : Sˣ) : S) = φ (μ : R) := rfl
  rw [titsNorm_def, titsNorm_def, map_fst, map_snd, map_trd, hμ, hinv, ← RingHom.map_det,
    ← RingHom.map_det, ← RingHom.map_det, ← RingHom.map_mul φ.mapMatrix,
    ← RingHom.map_mul φ.mapMatrix, ringHom_map_trace]
  simp only [RingHom.map_sub, RingHom.map_add, RingHom.map_mul]

/-- Base change commutes with `titsAdjoint`: `(u.map φ).titsAdjoint = u.titsAdjoint.map φ`. -/
@[simp, grind =]
theorem titsAdjoint_map {S : Type*} [CommRing S] (φ : R →+* S) (u : TitsFirstConstruction R μ) :
    (u.map φ).titsAdjoint = u.titsAdjoint.map φ := by
  have hinv : (↑(Units.map (φ : R →* S) μ)⁻¹ : S) = φ (↑μ⁻¹ : R) := by rw [← _root_.map_inv]; rfl
  have hμ : ((Units.map (φ : R →* S) μ : Sˣ) : S) = φ (μ : R) := rfl
  ext : 1 <;> simp only [titsAdjoint_fst, titsAdjoint_snd, titsAdjoint_trd, map_fst, map_snd,
    map_trd, ringHom_mapMatrix_sub, ringHom_mapMatrix_smul, RingHom.map_adjugate,
    RingHom.map_mul, hinv, hμ]

/-- Base change commutes with `titsTraceForm`. -/
@[grind =]
theorem titsTraceForm_map {S : Type*} [CommRing S] (φ : R →+* S)
    (u v : TitsFirstConstruction R μ) :
    titsTraceForm S (Units.map φ μ) (u.map φ) (v.map φ) = φ (titsTraceForm R μ u v) := by
  rw [titsTraceForm_apply, titsTraceForm_apply, map_fst, map_snd, map_trd, map_fst, map_snd,
    map_trd, ← RingHom.map_mul φ.mapMatrix, ← RingHom.map_mul φ.mapMatrix,
    ← RingHom.map_mul φ.mapMatrix, ← RingHom.map_add φ.mapMatrix,
    ringHom_map_trace, ringHom_map_trace, RingHom.map_add]

end CarrierModule

/-! ### 2. Cubic norm structure and compatible 27-dimensional Jordan algebra -/

section CubicNormProof

variable {R : Type*} [CommRing R] {μ : Rˣ}

private lemma titsNorm_smul_aux (r : R) (u : TitsFirstConstruction R μ) :
    (r • u).titsNorm = r ^ 3 * u.titsNorm := by
  simp only [titsNorm_def, smul_fst, smul_snd, smul_trd, Matrix.det_smul, Fintype.card_fin,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, smul_eq_mul]; ring

private lemma titsAdjoint_smul_aux (r : R) (u : TitsFirstConstruction R μ) :
    (r • u).titsAdjoint = r ^ 2 • u.titsAdjoint := by
  have ha (M : Matrix (Fin 3) (Fin 3) R) : (r • M).adjugate = r ^ 2 • M.adjugate := by
    simpa [Fintype.card_fin] using Matrix.adjugate_smul r M
  ext : 1 <;> (simp only [titsAdjoint_fst, titsAdjoint_snd, titsAdjoint_trd, smul_fst, smul_snd,
    smul_trd, ha, Matrix.smul_mul, Matrix.mul_smul, smul_smul]; module)

private lemma titsFreudenthal_eq (u v : TitsFirstConstruction R μ) :
    (u + v).titsAdjoint - u.titsAdjoint - v.titsAdjoint =
      ⟨freudenthalProd R u.fst v.fst - u.snd * v.trd - v.snd * u.trd,
       (↑μ⁻¹ : R) • freudenthalProd R u.trd v.trd - u.fst * v.snd - v.fst * u.snd,
       (μ : R) • freudenthalProd R u.snd v.snd - u.trd * v.fst - v.trd * u.fst⟩ := by
  ext : 1 <;> (simp only [sub_fst, sub_snd, sub_trd, titsAdjoint_fst, titsAdjoint_snd,
    titsAdjoint_trd, add_fst, add_snd, add_trd, add_mul, mul_add, freudenthalProd_def,
    adjoint_matrix_eq_adjugate]; module)

private lemma titsFreudenthal_add_left_aux (u v w : TitsFirstConstruction R μ) :
    (u + v + w).titsAdjoint - (u + v).titsAdjoint - w.titsAdjoint =
      ((u + w).titsAdjoint - u.titsAdjoint - w.titsAdjoint) +
        ((v + w).titsAdjoint - v.titsAdjoint - w.titsAdjoint) := by
  simp only [titsFreudenthal_eq]
  ext : 1 <;>
    (simp only [add_fst, add_snd, add_trd, freudenthalProd_add_left, add_mul, mul_add]; module)

private lemma titsFreudenthal_smul_left_aux (r : R) (u v : TitsFirstConstruction R μ) :
    (r • u + v).titsAdjoint - (r • u).titsAdjoint - v.titsAdjoint =
      r • ((u + v).titsAdjoint - u.titsAdjoint - v.titsAdjoint) := by
  simp only [titsFreudenthal_eq]
  ext : 1 <;> (simp only [smul_fst, smul_snd, smul_trd, freudenthalProd_smul_left,
    Matrix.smul_mul, Matrix.mul_smul]; module)

private lemma titsTraceForm_symm_aux (u v : TitsFirstConstruction R μ) :
    titsTraceForm R μ u v = titsTraceForm R μ v u := by
  simp only [titsTraceForm_apply, Matrix.trace_add]
  rw [Matrix.trace_mul_comm u.fst v.fst, Matrix.trace_mul_comm u.snd v.trd,
    Matrix.trace_mul_comm u.trd v.snd]; ring

private lemma tits_one_freudenthal_aux (u : TitsFirstConstruction R μ) :
    (1 + u).titsAdjoint - (1 : TitsFirstConstruction R μ).titsAdjoint - u.titsAdjoint =
      titsTraceForm R μ 1 u • (1 : TitsFirstConstruction R μ) - u := by
  rw [titsFreudenthal_eq]
  ext : 1 <;> [simp only [one_fst, one_snd, one_trd, zero_mul, mul_zero, sub_zero,
    titsTraceForm_apply, add_zero, Matrix.trace_zero, smul_fst, sub_fst, one_freudenthalProd,
    trace_matrix_apply, one_mul]; simp [titsTraceForm_apply]; simp [titsTraceForm_apply]]

private lemma titsNorm_add_aux (u v : TitsFirstConstruction R μ) :
    (u + v).titsNorm = u.titsNorm + titsTraceForm R μ u.titsAdjoint v +
        titsTraceForm R μ u v.titsAdjoint + v.titsNorm := by
  have hd0 := norm_add R u.fst v.fst; have hd1 := norm_add R u.snd v.snd
  have hd2 := norm_add R u.trd v.trd
  simp only [norm_matrix_eq_det, adjoint_matrix_eq_adjugate, traceForm_matrix_apply] at hd0 hd1 hd2
  have hc1 : (v.fst * u.snd * u.trd).trace = (u.snd * u.trd * v.fst).trace := by
    rw [mul_assoc, Matrix.trace_mul_comm v.fst (u.snd * u.trd)]
  have hc2 : (u.fst * v.snd * u.trd).trace = (u.trd * u.fst * v.snd).trace := by
    rw [Matrix.trace_mul_comm (u.fst * v.snd) u.trd, ← mul_assoc]
  have hc3 := Matrix.trace_mul_comm (v.fst * v.snd) u.trd
  have hc4 : (v.fst * u.snd * v.trd).trace = (u.snd * (v.trd * v.fst)).trace := by
    rw [Matrix.trace_mul_comm (v.fst * u.snd) v.trd, ← mul_assoc,
      Matrix.trace_mul_comm (v.trd * v.fst) u.snd]
  have hc5 : (u.fst * v.snd * v.trd).trace = (u.fst * (v.snd * v.trd)).trace := by rw [mul_assoc]
  simp only [titsNorm_def, titsTraceForm_apply, titsAdjoint_fst, titsAdjoint_snd, titsAdjoint_trd,
    add_fst, add_snd, add_trd, hd0, hd1, hd2, add_mul, mul_add, sub_mul, mul_sub, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, hc1, hc2,
    hc3, hc4, hc5]; ring

private lemma titsTraceForm_adjoint_self_aux (u : TitsFirstConstruction R μ) :
    titsTraceForm R μ u.titsAdjoint u = 3 * u.titsNorm := by
  have h0 := traceForm_adjoint_self R u.fst; have h1 := traceForm_adjoint_self R u.snd
  have h2 := traceForm_adjoint_self R u.trd
  simp only [traceForm_matrix_apply, adjoint_matrix_eq_adjugate, norm_matrix_eq_det] at h0 h1 h2
  have hc1 : (u.snd * u.trd * u.fst).trace = (u.fst * u.snd * u.trd).trace := by
    rw [Matrix.trace_mul_comm (u.snd * u.trd) u.fst, mul_assoc]
  have hc2 : (u.trd * u.fst * u.snd).trace = (u.fst * u.snd * u.trd).trace := by
    rw [← Matrix.trace_mul_comm u.trd (u.fst * u.snd), mul_assoc]
  simp only [titsTraceForm_apply, titsAdjoint_fst, titsAdjoint_snd, titsAdjoint_trd, titsNorm_def,
    sub_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul,
    h0, h1, h2, hc1, hc2]; ring

private lemma adjugate_smul_adjugate_sub (r : R) (X W : Matrix (Fin 3) (Fin 3) R) :
    (r • X.adjugate - W).adjugate =
      r ^ 2 • X.det • X - r • (X * W).trace • X + r • (X * W * X) + W.adjugate := by
  have hsub := adjoint_sub R (r • X.adjugate) W
  have hfp : freudenthalProd R (adjoint R X) W = (X * W).trace • X - X * W * X := by
    have hs := springerQuadOp_matrix_apply X W
    rw [springerQuadOp_apply, traceForm_matrix_apply] at hs
    linear_combination (norm := abel) -hs
  rw [adjoint_matrix_eq_adjugate] at hfp
  have hadj2 : X.adjugate.adjugate = X.det • X := by
    simpa only [adjoint_matrix_eq_adjugate, norm_matrix_eq_det] using adjoint_adjoint R X
  rw [adjoint_smul, freudenthalProd_smul_left] at hsub
  simp only [adjoint_matrix_eq_adjugate] at hsub; rw [hsub, hadj2, hfp]; module

/-- **Iterated adjoint identity** $(u^\#)^\# = N_\mu(u) u$ on `TitsFirstConstruction R μ` over
every commutative ring `R` (including characteristics `2` and `3`). -/
theorem titsAdjoint_titsAdjoint (u : TitsFirstConstruction R μ) :
    u.titsAdjoint.titsAdjoint = u.titsNorm • u := by
  have htr2 := Matrix.trace_mul_comm u.trd (u.fst * u.snd)
  have htr1 : (u.snd * (u.trd * u.fst)).trace = (u.fst * u.snd * u.trd).trace := by
    rw [Matrix.trace_mul_comm u.snd (u.trd * u.fst), mul_assoc, htr2]
  have hm1 : (↑μ⁻¹ : R) * (μ : R) ^ 2 = (μ : R) := by rw [sq, ← mul_assoc, Units.inv_mul, one_mul]
  have hm2 : (μ : R) * (↑μ⁻¹ : R) ^ 2 = (↑μ⁻¹ : R) := by
    rw [sq, ← mul_assoc, Units.mul_inv, one_mul]
  ext : 1
  · have hc0 := adjugate_smul_adjugate_sub 1 u.fst (u.snd * u.trd)
    rw [one_smul, one_pow, one_smul, one_smul] at hc0
    simp only [titsAdjoint_fst, titsAdjoint_snd, titsAdjoint_trd, smul_fst, titsNorm_def]
    rw [hc0, Matrix.adjugate_mul_distrib]
    simp only [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← mul_assoc,
      Units.mul_inv, one_smul]
    rw [mul_assoc u.fst u.snd u.snd.adjugate, Matrix.mul_adjugate u.snd, Matrix.adjugate_mul u.trd,
      Matrix.mul_smul, Matrix.smul_mul, one_mul, mul_one, smul_smul]; module
  · simp only [titsAdjoint_fst, titsAdjoint_snd, titsAdjoint_trd, smul_snd, titsNorm_def]
    rw [adjugate_smul_adjugate_sub (μ : R) u.snd (u.trd * u.fst), Matrix.adjugate_mul_distrib, htr1]
    simp only [smul_add, smul_sub, sub_mul, mul_sub, Matrix.mul_smul, smul_smul, ← mul_assoc]
    rw [hm1, Units.inv_mul, one_mul, one_smul, Matrix.adjugate_mul u.fst,
      mul_assoc u.snd u.trd u.trd.adjugate, Matrix.mul_adjugate u.trd, Matrix.smul_mul,
      Matrix.mul_smul, one_mul, mul_one, smul_smul]; module
  · simp only [titsAdjoint_fst, titsAdjoint_snd, titsAdjoint_trd, smul_trd, titsNorm_def]
    rw [adjugate_smul_adjugate_sub (↑μ⁻¹ : R) u.trd (u.fst * u.snd), Matrix.adjugate_mul_distrib,
      htr2]
    simp only [smul_add, smul_sub, sub_mul, mul_sub, Matrix.smul_mul, smul_smul, ← mul_assoc]
    rw [hm2, Units.mul_inv, one_mul, one_smul, Matrix.adjugate_mul u.snd,
      mul_assoc u.trd u.fst u.fst.adjugate, Matrix.mul_adjugate u.fst, Matrix.smul_mul,
      Matrix.mul_smul, one_mul, mul_one, smul_smul]; module

end CubicNormProof

section UniversalPolarization

variable {R : Type*} [CommRing R]

private lemma diag_mul_diag_inv (μ : Rˣ) :
    Matrix.diagonal ![μ.val, 1, 1] * Matrix.diagonal ![μ⁻¹.val, 1, 1] = 1 := by
  rw [Matrix.diagonal_mul_diagonal]
  have h : (fun i : Fin 3 ↦ (![μ.val, 1, 1] i) * (![μ⁻¹.val, 1, 1] i)) = fun _ ↦ 1 := by
    funext i; fin_cases i <;> simp
  rw [h, Matrix.diagonal_one]

private lemma diag_inv_mul_diag (μ : Rˣ) :
    Matrix.diagonal ![μ⁻¹.val, 1, 1] * Matrix.diagonal ![μ.val, 1, 1] = 1 := by
  rw [Matrix.diagonal_mul_diagonal]
  have h : (fun i : Fin 3 ↦ (![μ⁻¹.val, 1, 1] i) * (![μ.val, 1, 1] i)) = fun _ ↦ 1 := by
    funext i; fin_cases i <;> simp
  rw [h, Matrix.diagonal_one]

private def diagTwist (μ : Rˣ) : TitsFirstConstruction R μ ≃ₗ[R] TitsFirstConstruction R 1 where
  toFun u := ⟨u.fst, u.snd * Matrix.diagonal ![μ.val, 1, 1],
    Matrix.diagonal ![μ⁻¹.val, 1, 1] * u.trd⟩
  invFun v := ⟨v.fst, v.snd * Matrix.diagonal ![μ⁻¹.val, 1, 1],
    Matrix.diagonal ![μ.val, 1, 1] * v.trd⟩
  left_inv u := by
    ext : 1 <;> [rfl; (dsimp only; rw [mul_assoc, diag_mul_diag_inv, mul_one]);
      (dsimp only; rw [← mul_assoc, diag_mul_diag_inv, one_mul])]
  right_inv v := by
    ext : 1 <;> [rfl; (dsimp only; rw [mul_assoc, diag_inv_mul_diag, mul_one]);
      (dsimp only; rw [← mul_assoc, diag_inv_mul_diag, one_mul])]
  map_add' u v := by ext : 1 <;> simp [add_mul, mul_add]
  map_smul' r u := by ext : 1 <;> simp

private lemma titsNorm_diagTwist_aux (μ : Rˣ) (u : TitsFirstConstruction R μ) :
    (diagTwist μ u).titsNorm = u.titsNorm := by
  have hmul : u.fst * (u.snd * Matrix.diagonal ![μ.val, 1, 1]) *
      (Matrix.diagonal ![μ⁻¹.val, 1, 1] * u.trd) = u.fst * u.snd * u.trd := by
    calc u.fst * (u.snd * Matrix.diagonal ![μ.val, 1, 1]) *
          (Matrix.diagonal ![μ⁻¹.val, 1, 1] * u.trd)
        = u.fst * u.snd * (Matrix.diagonal ![μ.val, 1, 1] *
            Matrix.diagonal ![μ⁻¹.val, 1, 1]) * u.trd := by simp only [mul_assoc]
      _ = u.fst * u.snd * u.trd := by rw [diag_mul_diag_inv, mul_one]
  simp only [titsNorm_def, diagTwist, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
    Matrix.det_mul, Matrix.det_diagonal, Fin.prod_univ_three, hmul, inv_one, Units.val_one,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]; ring

private lemma titsAdjoint_diagTwist_aux (μ : Rˣ) (u : TitsFirstConstruction R μ) :
    (diagTwist μ u).titsAdjoint = diagTwist μ u.titsAdjoint := by
  have hadj1 : (Matrix.diagonal ![μ.val, 1, 1]).adjugate =
      (μ : R) • Matrix.diagonal ![μ⁻¹.val, 1, 1] := by
    have h := congrArg (Matrix.diagonal ![μ⁻¹.val, 1, 1] * ·)
      (Matrix.mul_adjugate (Matrix.diagonal ![μ.val, 1, 1]))
    rw [← mul_assoc, diag_inv_mul_diag, one_mul, Matrix.mul_smul, mul_one] at h
    simpa [Fin.prod_univ_three] using h
  have hadj2 : (Matrix.diagonal ![μ⁻¹.val, 1, 1]).adjugate =
      (↑μ⁻¹ : R) • Matrix.diagonal ![μ.val, 1, 1] := by
    have h := congrArg (Matrix.diagonal ![μ.val, 1, 1] * ·)
      (Matrix.mul_adjugate (Matrix.diagonal ![μ⁻¹.val, 1, 1]))
    rw [← mul_assoc, diag_mul_diag_inv, one_mul, Matrix.mul_smul, mul_one] at h
    simpa [Fin.prod_univ_three] using h
  ext : 1
  · simp only [titsAdjoint_fst, diagTwist, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    congr 1
    calc u.snd * Matrix.diagonal ![μ.val, 1, 1] * (Matrix.diagonal ![μ⁻¹.val, 1, 1] * u.trd)
        = u.snd * (Matrix.diagonal ![μ.val, 1, 1] * Matrix.diagonal ![μ⁻¹.val, 1, 1]) *
            u.trd := by simp only [mul_assoc]
      _ = u.snd * u.trd := by rw [diag_mul_diag_inv, mul_one]
  · simp only [titsAdjoint_snd, diagTwist, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.adjugate_mul_distrib, hadj2, Matrix.mul_smul, Matrix.smul_mul, smul_smul, sub_mul,
      mul_assoc, inv_one, Units.val_one, one_mul]
  · simp only [titsAdjoint_trd, diagTwist, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.adjugate_mul_distrib, hadj1, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_sub,
      ← mul_assoc, Units.val_one, one_mul]

private lemma titsTraceForm_diagTwist_aux (μ : Rˣ) (u v : TitsFirstConstruction R μ) :
    titsTraceForm R 1 (diagTwist μ u) (diagTwist μ v) = titsTraceForm R μ u v := by
  have h1 : u.snd * Matrix.diagonal ![μ.val, 1, 1] * (Matrix.diagonal ![μ⁻¹.val, 1, 1] * v.trd) =
      u.snd * v.trd := by
    calc u.snd * Matrix.diagonal ![μ.val, 1, 1] * (Matrix.diagonal ![μ⁻¹.val, 1, 1] * v.trd)
        = u.snd * (Matrix.diagonal ![μ.val, 1, 1] *
            Matrix.diagonal ![μ⁻¹.val, 1, 1]) * v.trd := by simp only [mul_assoc]
      _ = u.snd * v.trd := by rw [diag_mul_diag_inv, mul_one]
  have h2 : (Matrix.diagonal ![μ⁻¹.val, 1, 1] * u.trd *
      (v.snd * Matrix.diagonal ![μ.val, 1, 1])).trace = (u.trd * v.snd).trace := by
    rw [Matrix.trace_mul_comm (Matrix.diagonal ![μ⁻¹.val, 1, 1] * u.trd)
      (v.snd * Matrix.diagonal ![μ.val, 1, 1]),
      show v.snd * Matrix.diagonal ![μ.val, 1, 1] * (Matrix.diagonal ![μ⁻¹.val, 1, 1] * u.trd) =
        v.snd * (Matrix.diagonal ![μ.val, 1, 1] * Matrix.diagonal ![μ⁻¹.val, 1, 1]) * u.trd by
        simp only [mul_assoc], diag_mul_diag_inv, mul_one, Matrix.trace_mul_comm]
  simp only [titsTraceForm_apply, diagTwist, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
    h1, Matrix.trace_add, h2]

private abbrev GenIdx := Bool × Fin 3 × Fin 3 × Fin 3

private noncomputable def genTriple (b : Bool) : TitsFirstConstruction (MvPolynomial GenIdx ℤ) 1 :=
  ⟨Matrix.of fun i j ↦ MvPolynomial.X (b, 0, i, j),
   Matrix.of fun i j ↦ MvPolynomial.X (b, 1, i, j),
   Matrix.of fun i j ↦ MvPolynomial.X (b, 2, i, j)⟩

private def entryVal (u v : TitsFirstConstruction R 1) : GenIdx → R
  | (false, 0, i, j) => u.fst i j | (false, 1, i, j) => u.snd i j | (false, 2, i, j) => u.trd i j
  | (true, 0, i, j) => v.fst i j | (true, 1, i, j) => v.snd i j | (true, 2, i, j) => v.trd i j

private noncomputable def polyMap {S₁ S₂ : Type*} [CommRing S₁] [CommRing S₂]
    (φ : MvPolynomial GenIdx S₁ →+* S₂)
    (w : TitsFirstConstruction (MvPolynomial GenIdx S₁) 1) : TitsFirstConstruction S₂ 1 :=
  ⟨φ.mapMatrix w.fst, φ.mapMatrix w.snd, φ.mapMatrix w.trd⟩

private lemma polyMap_add {S₁ S₂ : Type*} [CommRing S₁] [CommRing S₂]
    (φ : MvPolynomial GenIdx S₁ →+* S₂) (x y : TitsFirstConstruction (MvPolynomial GenIdx S₁) 1) :
    polyMap φ (x + y) = polyMap φ x + polyMap φ y := by ext i j <;> simp [polyMap]

private lemma polyMap_sub {S₁ S₂ : Type*} [CommRing S₁] [CommRing S₂]
    (φ : MvPolynomial GenIdx S₁ →+* S₂) (x y : TitsFirstConstruction (MvPolynomial GenIdx S₁) 1) :
    polyMap φ (x - y) = polyMap φ x - polyMap φ y := by ext i j <;> simp [polyMap]

private lemma polyMap_smul {S₁ S₂ : Type*} [CommRing S₁] [CommRing S₂]
    (φ : MvPolynomial GenIdx S₁ →+* S₂) (r : MvPolynomial GenIdx S₁)
    (x : TitsFirstConstruction (MvPolynomial GenIdx S₁) 1) :
    polyMap φ (r • x) = φ r • polyMap φ x := by ext i j <;> simp [polyMap]

private lemma polyMap_titsNorm {S₁ S₂ : Type*} [CommRing S₁] [CommRing S₂]
    (φ : MvPolynomial GenIdx S₁ →+* S₂) (x : TitsFirstConstruction (MvPolynomial GenIdx S₁) 1) :
    φ x.titsNorm = (polyMap φ x).titsNorm := by
  have h1 : Units.map (φ : MvPolynomial GenIdx S₁ →* S₂) 1 = 1 := MonoidHom.map_one _
  rw [← titsNorm_map φ x]; simp only [titsNorm_def, map_fst, map_snd, map_trd, polyMap, h1]

private lemma polyMap_titsAdjoint {S₁ S₂ : Type*} [CommRing S₁] [CommRing S₂]
    (φ : MvPolynomial GenIdx S₁ →+* S₂) (x : TitsFirstConstruction (MvPolynomial GenIdx S₁) 1) :
    polyMap φ x.titsAdjoint = (polyMap φ x).titsAdjoint := by
  have h1 : Units.map (φ : MvPolynomial GenIdx S₁ →* S₂) 1 = 1 := MonoidHom.map_one _
  have h := (titsAdjoint_map φ x).symm
  ext : 1 <;> [
    simpa only [map_fst, map_snd, map_trd, titsAdjoint_fst, polyMap] using congrArg fst h;
    simpa only [map_fst, map_snd, map_trd, titsAdjoint_snd, polyMap, h1] using congrArg snd h;
    simpa only [map_fst, map_snd, map_trd, titsAdjoint_trd, polyMap, h1] using congrArg trd h]

private lemma polyMap_titsTraceForm {S₁ S₂ : Type*} [CommRing S₁] [CommRing S₂]
    (φ : MvPolynomial GenIdx S₁ →+* S₂) (x y : TitsFirstConstruction (MvPolynomial GenIdx S₁) 1) :
    φ (titsTraceForm _ 1 x y) = titsTraceForm S₂ 1 (polyMap φ x) (polyMap φ y) := by
  rw [← titsTraceForm_map φ x y]; rfl

private lemma polyMap_eval_false (u v : TitsFirstConstruction R 1) :
    polyMap (MvPolynomial.eval₂Hom (Int.castRingHom R) (entryVal u v)) (genTriple false) = u := by
  ext i j <;> simp [polyMap, genTriple, entryVal]

private lemma polyMap_eval_true (u v : TitsFirstConstruction R 1) :
    polyMap (MvPolynomial.eval₂Hom (Int.castRingHom R) (entryVal u v)) (genTriple true) = v := by
  ext i j <;> simp [polyMap, genTriple, entryVal]

private lemma split_domain_identities :
    let u₀ := genTriple false; let v₀ := genTriple true
    (u₀.titsAdjoint.titsNorm = u₀.titsNorm ^ 2) ∧
    ((u₀.titsAdjoint + ((u₀ + v₀).titsAdjoint - u₀.titsAdjoint - v₀.titsAdjoint)).titsAdjoint -
        u₀.titsAdjoint.titsAdjoint -
        ((u₀ + v₀).titsAdjoint - u₀.titsAdjoint - v₀.titsAdjoint).titsAdjoint =
      u₀.titsNorm • v₀ + titsTraceForm _ 1 u₀.titsAdjoint v₀ • u₀) ∧
    (((u₀ + v₀).titsAdjoint - u₀.titsAdjoint - v₀.titsAdjoint).titsAdjoint +
        ((u₀.titsAdjoint + v₀.titsAdjoint).titsAdjoint -
          u₀.titsAdjoint.titsAdjoint - v₀.titsAdjoint.titsAdjoint) =
      titsTraceForm _ 1 u₀.titsAdjoint v₀ • v₀ + titsTraceForm _ 1 u₀ v₀.titsAdjoint • u₀) ∧
    ((u₀ + ((u₀.titsAdjoint + v₀).titsAdjoint - u₀.titsAdjoint.titsAdjoint -
          v₀.titsAdjoint)).titsAdjoint - u₀.titsAdjoint -
        ((u₀.titsAdjoint + v₀).titsAdjoint - u₀.titsAdjoint.titsAdjoint -
          v₀.titsAdjoint).titsAdjoint =
      u₀.titsNorm • v₀ + titsTraceForm _ 1 u₀ v₀ • u₀.titsAdjoint) := by
  set ι : MvPolynomial GenIdx ℤ →+* MvPolynomial GenIdx ℚ := MvPolynomial.map (Int.castRingHom ℚ)
  have hι : Function.Injective ι := MvPolynomial.map_injective _ Int.cast_injective
  have hmap_inj : Function.Injective (polyMap ι) := fun x y hxy ↦
    TitsFirstConstruction.ext
      (Matrix.ext fun i j ↦ hι (by simpa [polyMap] using congrArg (fun w ↦ w.fst i j) hxy))
      (Matrix.ext fun i j ↦ hι (by simpa [polyMap] using congrArg (fun w ↦ w.snd i j) hxy))
      (Matrix.ext fun i j ↦ hι (by simpa [polyMap] using congrArg (fun w ↦ w.trd i j) hxy))
  let JQ := TitsFirstConstruction (MvPolynomial GenIdx ℚ) 1
  have hTF : Module.IsTorsionFree (MvPolynomial GenIdx ℚ) JQ :=
    (linearEquivProd _ 1).injective.moduleIsTorsionFree _ (LinearEquiv.map_smul _)
  let uQ : JQ := polyMap ι (genTriple false); let vQ : JQ := polyMap ι (genTriple true)
  have hN0 : uQ.titsNorm ≠ 0 := fun h0 ↦ by
    have hZ : (genTriple false).titsNorm = 0 := hι (by rw [polyMap_titsNorm, h0, RingHom.map_zero])
    let u1 : TitsFirstConstruction ℤ 1 := 1
    have hs := polyMap_titsNorm (MvPolynomial.eval₂Hom (Int.castRingHom ℤ) (entryVal u1 0))
      (genTriple false)
    rw [hZ, RingHom.map_zero, polyMap_eval_false] at hs
    exact one_ne_zero ((by simp [u1, titsNorm_def] : u1.titsNorm = 1).symm.trans hs.symm)
  have hQ1 := domain_norm_adjoint titsTraceForm_symm_aux titsTraceForm_adjoint_self_aux
    titsAdjoint_titsAdjoint uQ
  have hQ2 := @domain_adjoint_freudenthal_self _ JQ _ _ _ _ _ hTF titsNorm titsAdjoint
    (titsTraceForm _ 1) titsAdjoint_smul_aux titsFreudenthal_add_left_aux
    titsFreudenthal_smul_left_aux titsNorm_smul_aux titsNorm_add_aux titsAdjoint_titsAdjoint uQ vQ
  have hQ3 := @domain_adjoint_freudenthal_add _ JQ _ _ _ _ _ hTF titsNorm titsAdjoint
    (titsTraceForm _ 1) titsAdjoint_smul_aux titsFreudenthal_add_left_aux
    titsFreudenthal_smul_left_aux titsNorm_smul_aux titsNorm_add_aux titsAdjoint_titsAdjoint uQ vQ
  have hQ4 := @domain_freudenthal_adjoint_self _ JQ _ _ _ _ _ hTF titsNorm titsAdjoint
    (titsTraceForm _ 1) titsAdjoint_smul_aux titsFreudenthal_add_left_aux
    titsFreudenthal_smul_left_aux titsTraceForm_symm_aux titsNorm_smul_aux titsNorm_add_aux
    titsTraceForm_adjoint_self_aux titsAdjoint_titsAdjoint uQ hN0 vQ
  refine ⟨hι (by simpa only [uQ, map_pow, polyMap_titsNorm, polyMap_titsAdjoint] using hQ1),
    hmap_inj (by simpa only [uQ, vQ, polyMap_add, polyMap_sub, polyMap_smul, polyMap_titsAdjoint,
      polyMap_titsNorm, polyMap_titsTraceForm] using hQ2),
    hmap_inj (by simpa only [uQ, vQ, polyMap_add, polyMap_sub, polyMap_smul, polyMap_titsAdjoint,
      polyMap_titsTraceForm] using hQ3),
    hmap_inj (by simpa only [uQ, vQ, polyMap_add, polyMap_sub, polyMap_smul, polyMap_titsAdjoint,
      polyMap_titsNorm, polyMap_titsTraceForm] using hQ4)⟩

end UniversalPolarization

section CubicNormInstance

variable {R : Type*} [CommRing R] {μ : Rˣ}

private lemma titsNorm_titsAdjoint_one (u₁ : TitsFirstConstruction R 1) :
    u₁.titsAdjoint.titsNorm = u₁.titsNorm ^ 2 := by
  have hφ := congrArg (MvPolynomial.eval₂Hom (Int.castRingHom R) (entryVal u₁ u₁))
    split_domain_identities.1
  rwa [map_pow, polyMap_titsNorm, polyMap_titsNorm, polyMap_titsAdjoint, polyMap_eval_false] at hφ

private lemma tits_adjoint_freudenthal_self_one (u₁ v₁ : TitsFirstConstruction R 1) :
    (u₁.titsAdjoint + ((u₁ + v₁).titsAdjoint - u₁.titsAdjoint - v₁.titsAdjoint)).titsAdjoint -
        u₁.titsAdjoint.titsAdjoint -
        ((u₁ + v₁).titsAdjoint - u₁.titsAdjoint - v₁.titsAdjoint).titsAdjoint =
      u₁.titsNorm • v₁ + titsTraceForm R 1 u₁.titsAdjoint v₁ • u₁ := by
  simpa only [polyMap_add, polyMap_sub, polyMap_smul, polyMap_titsAdjoint, polyMap_titsNorm,
    polyMap_titsTraceForm, polyMap_eval_false, polyMap_eval_true] using
    congrArg (polyMap (MvPolynomial.eval₂Hom (Int.castRingHom R) (entryVal u₁ v₁)))
      split_domain_identities.2.1

private lemma tits_freudenthal_adjoint_self_one (u₁ v₁ : TitsFirstConstruction R 1) :
    (u₁ + ((u₁.titsAdjoint + v₁).titsAdjoint - u₁.titsAdjoint.titsAdjoint -
        v₁.titsAdjoint)).titsAdjoint - u₁.titsAdjoint -
      ((u₁.titsAdjoint + v₁).titsAdjoint - u₁.titsAdjoint.titsAdjoint -
        v₁.titsAdjoint).titsAdjoint =
      u₁.titsNorm • v₁ + titsTraceForm R 1 u₁ v₁ • u₁.titsAdjoint := by
  simpa only [polyMap_add, polyMap_sub, polyMap_smul, polyMap_titsAdjoint, polyMap_titsNorm,
    polyMap_titsTraceForm, polyMap_eval_false, polyMap_eval_true] using
    congrArg (polyMap (MvPolynomial.eval₂Hom (Int.castRingHom R) (entryVal u₁ v₁)))
      split_domain_identities.2.2.2

private lemma tits_adjoint_freudenthal_add_one (u₁ v₁ : TitsFirstConstruction R 1) :
    ((u₁ + v₁).titsAdjoint - u₁.titsAdjoint - v₁.titsAdjoint).titsAdjoint +
        ((u₁.titsAdjoint + v₁.titsAdjoint).titsAdjoint -
          u₁.titsAdjoint.titsAdjoint - v₁.titsAdjoint.titsAdjoint) =
      titsTraceForm R 1 u₁.titsAdjoint v₁ • v₁ + titsTraceForm R 1 u₁ v₁.titsAdjoint • u₁ := by
  simpa only [polyMap_add, polyMap_sub, polyMap_smul, polyMap_titsAdjoint,
    polyMap_titsTraceForm, polyMap_eval_false, polyMap_eval_true] using
    congrArg (polyMap (MvPolynomial.eval₂Hom (Int.castRingHom R) (entryVal u₁ v₁)))
      split_domain_identities.2.2.1

private lemma titsNorm_titsAdjoint_aux (u : TitsFirstConstruction R μ) :
    u.titsAdjoint.titsNorm = u.titsNorm ^ 2 := by
  have h := titsNorm_titsAdjoint_one (diagTwist μ u)
  rwa [titsAdjoint_diagTwist_aux, titsNorm_diagTwist_aux, titsNorm_diagTwist_aux] at h

private lemma diagTwist_sub_aux (x y : TitsFirstConstruction R μ) :
    diagTwist μ (x - y) = diagTwist μ x - diagTwist μ y :=
  LinearMap.map_sub (diagTwist μ).toLinearMap x y

private lemma tits_adjoint_freudenthal_self_aux (u v : TitsFirstConstruction R μ) :
    (u.titsAdjoint + ((u + v).titsAdjoint - u.titsAdjoint - v.titsAdjoint)).titsAdjoint -
        u.titsAdjoint.titsAdjoint -
        ((u + v).titsAdjoint - u.titsAdjoint - v.titsAdjoint).titsAdjoint =
      u.titsNorm • v + titsTraceForm R μ u.titsAdjoint v • u :=
  (diagTwist μ).injective <| by
    have h := tits_adjoint_freudenthal_self_one (diagTwist μ u) (diagTwist μ v)
    rw [titsAdjoint_diagTwist_aux, titsNorm_diagTwist_aux, titsTraceForm_diagTwist_aux] at h
    simpa only [LinearEquiv.map_add, diagTwist_sub_aux, LinearEquiv.map_smul,
      ← titsAdjoint_diagTwist_aux] using h

private lemma tits_freudenthal_adjoint_self_aux (u v : TitsFirstConstruction R μ) :
    (u + ((u.titsAdjoint + v).titsAdjoint - u.titsAdjoint.titsAdjoint -
        v.titsAdjoint)).titsAdjoint - u.titsAdjoint -
      ((u.titsAdjoint + v).titsAdjoint - u.titsAdjoint.titsAdjoint - v.titsAdjoint).titsAdjoint =
      u.titsNorm • v + titsTraceForm R μ u v • u.titsAdjoint :=
  (diagTwist μ).injective <| by
    have h := tits_freudenthal_adjoint_self_one (diagTwist μ u) (diagTwist μ v)
    rw [titsAdjoint_diagTwist_aux, titsAdjoint_diagTwist_aux, titsNorm_diagTwist_aux,
      titsTraceForm_diagTwist_aux] at h
    simpa only [LinearEquiv.map_add, diagTwist_sub_aux, LinearEquiv.map_smul,
      ← titsAdjoint_diagTwist_aux] using h

private lemma tits_adjoint_freudenthal_add_aux (u v : TitsFirstConstruction R μ) :
    ((u + v).titsAdjoint - u.titsAdjoint - v.titsAdjoint).titsAdjoint +
        ((u.titsAdjoint + v.titsAdjoint).titsAdjoint -
          u.titsAdjoint.titsAdjoint - v.titsAdjoint.titsAdjoint) =
      titsTraceForm R μ u.titsAdjoint v • v + titsTraceForm R μ u v.titsAdjoint • u :=
  (diagTwist μ).injective <| by
    have h := tits_adjoint_freudenthal_add_one (diagTwist μ u) (diagTwist μ v)
    rw [titsAdjoint_diagTwist_aux, titsAdjoint_diagTwist_aux, titsTraceForm_diagTwist_aux,
      titsTraceForm_diagTwist_aux] at h
    simpa only [LinearEquiv.map_add, diagTwist_sub_aux, LinearEquiv.map_smul,
      ← titsAdjoint_diagTwist_aux] using h

variable (R μ) in
/-- **Springer--McCrimmon cubic norm structure on Tits' first construction** $J(M_3(R), \mu)$ over
any commutative ring `R` and unit `μ : Rˣ` (valid across all characteristics). -/
instance instCubicNorm : CubicNorm R (TitsFirstConstruction R μ) where
  norm := titsNorm
  adjoint := titsAdjoint
  traceForm := titsTraceForm R μ
  norm_one := by simp [titsNorm_def]
  norm_smul := by exact titsNorm_smul_aux
  adjoint_one := by ext : 1 <;> simp [titsAdjoint_def]
  adjoint_smul := by exact titsAdjoint_smul_aux
  freudenthal_add_left := by exact titsFreudenthal_add_left_aux
  freudenthal_smul_left := by exact titsFreudenthal_smul_left_aux
  traceForm_symm := by exact titsTraceForm_symm_aux
  traceForm_one_one := by simp [titsTraceForm_apply, Fintype.card_fin]
  one_freudenthal := by exact tits_one_freudenthal_aux
  norm_add := by exact titsNorm_add_aux
  traceForm_adjoint_self := by exact titsTraceForm_adjoint_self_aux
  norm_adjoint := by exact titsNorm_titsAdjoint_aux
  adjoint_adjoint := titsAdjoint_titsAdjoint
  adjoint_freudenthal_self := by exact tits_adjoint_freudenthal_self_aux
  freudenthal_adjoint_self := by exact tits_freudenthal_adjoint_self_aux
  adjoint_freudenthal_add := by exact tits_adjoint_freudenthal_add_aux

/-- `CubicJordan.norm` on `TitsFirstConstruction R μ` equals `titsNorm`. -/
@[simp, grind =] theorem norm_eq_titsNorm (u : TitsFirstConstruction R μ) : norm R u = u.titsNorm :=
  by rw [norm_def]; rfl

/-- `CubicJordan.adjoint` on `TitsFirstConstruction R μ` equals `titsAdjoint`. -/
@[simp, grind =] theorem adjoint_eq_titsAdjoint (u : TitsFirstConstruction R μ) :
    adjoint R u = u.titsAdjoint := by rw [adjoint_def]; rfl

/-- `CubicJordan.traceForm` on `TitsFirstConstruction R μ` equals `titsTraceForm`. -/
@[simp, grind =] theorem traceForm_eq_titsTraceForm (u v : TitsFirstConstruction R μ) :
    traceForm R u v = titsTraceForm R μ u v := by rw [traceForm_def]; rfl

/-- `CubicJordan.trace` on `TitsFirstConstruction R μ` equals `u.fst.trace`. -/
@[simp, grind =] theorem trace_apply_eq (u : TitsFirstConstruction R μ) : trace R u = u.fst.trace :=
  by rw [trace_apply, traceForm_eq_titsTraceForm, titsTraceForm_apply]; simp

/-- `CubicJordan.spur` on `TitsFirstConstruction R μ` equals
`u.fst.adjugate.trace - (u.snd * u.trd).trace`. -/
@[simp, grind =] theorem spur_apply_eq (u : TitsFirstConstruction R μ) :
    spur R u = u.fst.adjugate.trace - (u.snd * u.trd).trace := by
  rw [spur_def, adjoint_eq_titsAdjoint, traceForm_eq_titsTraceForm, titsTraceForm_apply]; simp

/-- Componentwise formula for `freudenthalProd R u v` in `TitsFirstConstruction R μ`. -/
theorem freudenthalProd_apply (u v : TitsFirstConstruction R μ) :
    freudenthalProd R u v =
      ⟨freudenthalProd R u.fst v.fst - u.snd * v.trd - v.snd * u.trd,
       (↑μ⁻¹ : R) • freudenthalProd R u.trd v.trd - u.fst * v.snd - v.fst * u.snd,
       (μ : R) • freudenthalProd R u.snd v.snd - u.trd * v.fst - v.trd * u.fst⟩ := by
  rw [freudenthalProd_def, adjoint_eq_titsAdjoint, adjoint_eq_titsAdjoint, adjoint_eq_titsAdjoint,
    titsFreudenthal_eq]

end CubicNormInstance

section JordanStructure

variable {R : Type*} [CommRing R] {μ : Rˣ}

variable (R μ) in
/-- Zero-grade `R`-linear inclusion $\iota_0 : M_3(R)^{\mathrm{sym}} \hookrightarrow
J(M_3(R), \mu)$, sending `a₀ ↦ ⟨SymAlg.unsym a₀, 0, 0⟩`. -/
def inlZeroLinearMap : (Matrix (Fin 3) (Fin 3) R)ˢʸᵐ →ₗ[R] TitsFirstConstruction R μ where
  toFun a₀ := ⟨SymAlg.unsym a₀, 0, 0⟩
  map_add' x y := by ext : 1 <;> simp
  map_smul' r x := by ext : 1 <;> simp

variable (R μ) in
/-- Definitional unfolding of `inlZeroLinearMap`. -/
theorem inlZeroLinearMap_def : inlZeroLinearMap R μ =
    { toFun := fun a₀ ↦ ⟨SymAlg.unsym a₀, 0, 0⟩, map_add' := fun x y ↦ by ext : 1 <;> simp
      map_smul' := fun r x ↦ by ext : 1 <;> simp } := by rfl

/-- Evaluation of `inlZeroLinearMap R μ` at `a₀`. -/
@[simp, grind =] theorem inlZeroLinearMap_apply (a₀ : (Matrix (Fin 3) (Fin 3) R)ˢʸᵐ) :
    inlZeroLinearMap R μ a₀ = ⟨SymAlg.unsym a₀, 0, 0⟩ := by rfl

/-- Injectivity of the zero-grade inclusion `inlZeroLinearMap R μ`. -/
theorem inlZeroLinearMap_injective : Function.Injective (inlZeroLinearMap R μ) := fun _ _ hxy ↦
  SymAlg.unsym_injective (congrArg TitsFirstConstruction.fst hxy)

/-- `inlZeroLinearMap R μ` preserves the unit `1`. -/
@[grind =] theorem inlZeroLinearMap_one : inlZeroLinearMap R μ 1 = 1 := by ext : 1 <;> simp

/-- `inlZeroLinearMap R μ` preserves `CubicJordan.norm`. -/
@[grind =] theorem norm_inlZeroLinearMap (a₀ : (Matrix (Fin 3) (Fin 3) R)ˢʸᵐ) :
    norm R (inlZeroLinearMap R μ a₀) = norm R a₀ := by simp [titsNorm_def]

/-- `inlZeroLinearMap R μ` commutes with `CubicJordan.adjoint`. -/
@[grind =] theorem adjoint_inlZeroLinearMap (a₀ : (Matrix (Fin 3) (Fin 3) R)ˢʸᵐ) :
    adjoint R (inlZeroLinearMap R μ a₀) = inlZeroLinearMap R μ (adjoint R a₀) := by ext : 1 <;> simp

/-- `inlZeroLinearMap R μ` preserves `CubicJordan.traceForm`. -/
@[grind =] theorem traceForm_inlZeroLinearMap (a₀ b₀ : (Matrix (Fin 3) (Fin 3) R)ˢʸᵐ) :
    traceForm R (inlZeroLinearMap R μ a₀) (inlZeroLinearMap R μ b₀) = traceForm R a₀ b₀ := by simp

/-- `inlZeroLinearMap R μ` commutes with `CubicJordan.freudenthalProd`. -/
@[grind =] theorem freudenthalProd_inlZeroLinearMap (a₀ b₀ : (Matrix (Fin 3) (Fin 3) R)ˢʸᵐ) :
    freudenthalProd R (inlZeroLinearMap R μ a₀) (inlZeroLinearMap R μ b₀) =
      inlZeroLinearMap R μ (freudenthalProd R a₀ b₀) := by
  rw [freudenthalProd_def, ← LinearMap.map_add, adjoint_inlZeroLinearMap, adjoint_inlZeroLinearMap,
    adjoint_inlZeroLinearMap, ← LinearMap.map_sub, ← LinearMap.map_sub, ← freudenthalProd_def]

variable [Invertible (2 : R)]

/-- Springer's commutative nonassociative ring structure on `TitsFirstConstruction R μ`. -/
instance instNonAssocCommRing : NonAssocCommRing (TitsFirstConstruction R μ) :=
  mkNonAssocCommRing R (TitsFirstConstruction R μ)

/-- Scalar multiplication commutes with multiplication on `TitsFirstConstruction R μ`. -/
instance instSMulCommClass :
    SMulCommClass R (TitsFirstConstruction R μ) (TitsFirstConstruction R μ) :=
  mkSMulCommClass R (TitsFirstConstruction R μ)

/-- Scalar tower instance for `TitsFirstConstruction R μ`. -/
instance instIsScalarTower :
    IsScalarTower R (TitsFirstConstruction R μ) (TitsFirstConstruction R μ) :=
  mkIsScalarTower R (TitsFirstConstruction R μ)

/-- Compatible cubic Jordan `R`-algebra instance on `TitsFirstConstruction R μ`. -/
instance instIsCubicJordan : IsCubicJordan R (TitsFirstConstruction R μ) :=
  mkIsCubicJordan R (TitsFirstConstruction R μ)

/-- **When `2` is invertible in `R`, `TitsFirstConstruction R μ` is a unital commutative Jordan
`R`-algebra** (`IsCommJordan`). -/
instance instIsCommJordan : IsCommJordan (TitsFirstConstruction R μ) :=
  IsCubicJordan.toIsCommJordan R

variable (R μ) in
/-- Unital ring homomorphism $\iota_0 : M_3(R)^{\mathrm{sym}} \to+* J(M_3(R), \mu)$ when `2` is
invertible in `R`. -/
def inlZeroRingHom : (Matrix (Fin 3) (Fin 3) R)ˢʸᵐ →+* TitsFirstConstruction R μ where
  toFun := inlZeroLinearMap R μ
  map_one' := inlZeroLinearMap_one
  map_zero' := LinearMap.map_zero _
  map_add' := LinearMap.map_add _
  map_mul' x y := by
    have htr (z : (Matrix (Fin 3) (Fin 3) R)ˢʸᵐ) :
        trace R (inlZeroLinearMap R μ z) = trace R z := by
      rw [trace_apply, ← inlZeroLinearMap_one, traceForm_inlZeroLinearMap, ← trace_apply]
    rw [mul_eq_invOf_two_smul R (inlZeroLinearMap R μ x) (inlZeroLinearMap R μ y),
      mul_eq_invOf_two_smul R x y, freudenthalProd_inlZeroLinearMap, htr x, htr y,
      traceForm_inlZeroLinearMap, LinearMap.map_smul, LinearMap.map_sub, LinearMap.map_add,
      LinearMap.map_add, LinearMap.map_smul, LinearMap.map_smul, LinearMap.map_smul,
      inlZeroLinearMap_one]

variable (R μ) in
/-- Definitional unfolding of `inlZeroRingHom`. -/
theorem inlZeroRingHom_def : ⇑(inlZeroRingHom R μ) = ⇑(inlZeroLinearMap R μ) := by rfl

/-- Evaluation of `inlZeroRingHom R μ` at `a₀`. -/
@[simp, grind =] theorem inlZeroRingHom_apply (a₀ : (Matrix (Fin 3) (Fin 3) R)ˢʸᵐ) :
    inlZeroRingHom R μ a₀ = ⟨SymAlg.unsym a₀, 0, 0⟩ := by rfl

/-- Injectivity of `inlZeroRingHom R μ`. -/
theorem inlZeroRingHom_injective : Function.Injective (inlZeroRingHom R μ) :=
  inlZeroLinearMap_injective

end JordanStructure

end TitsFirstConstruction

end CubicJordan
