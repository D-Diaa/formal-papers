module

public import PaperLib.Algebra.Superalgebra.Supermatrix.Basic
public import PaperLib.Algebra.Superalgebra.Exterior
public import Mathlib.Basic.Complex.Basic

/-!
# Berezin Second-Kind Graded Involution, Complex Grassmann Algebra, and Supermatrix Adjoints

This module introduces Berezin's second-kind graded involution
(`PaperLib.Superalgebra.SuperStarAlgebra`) on a `ZMod 2`-graded `R₀`-algebra `A = 𝒜 0 ⊕ 𝒜 1`
over a `*`-commutative ring `R₀`, constructs the canonical `SuperStarAlgebra` instance on the
complex Grassmann algebra `PaperLib.Superalgebra.ComplexGrassmannAlgebra K = Λ_ℂ(ℂ^K ⊕ ℂ^K)`
via `ExteriorAlgebra.lift`, and defines supertransposition (`superTranspose`), entrywise
conjugation (`conj`), and superadjoint (`superAdjoint`) on both `RectSupermatrix` and
`EvenSupermatrix`.

## Main declarations

- `PaperLib.Superalgebra.SuperStarAlgebra`, `PaperLib.Superalgebra.superStar`: typeclass for
  Berezin's second-kind graded involution (ring endomorphism, `R₀`-conjugate-linear,
  grade-preserving, involutive on `𝒜 0`, anti-involutive on `𝒜 1`).
- `PaperLib.Superalgebra.ComplexGrassmannAlgebra`, `PaperLib.Superalgebra.grassmannGrading`,
  `PaperLib.Superalgebra.grassmannGen`, `PaperLib.Superalgebra.grassmannConjGen`,
  `PaperLib.Superalgebra.instSuperStarAlgebraComplexGrassmannAlgebra`: the `2K`-generator complex
  Grassmann algebra, odd coordinate generators `θ_p` and `θ_p^*`, and canonical
  `SuperStarAlgebra` structure.
- `PaperLib.Superalgebra.RectSupermatrix.superTranspose`,
  `PaperLib.Superalgebra.RectSupermatrix.conj`,
  `PaperLib.Superalgebra.RectSupermatrix.superAdjoint`: supertranspose
  `⟨M.Pᵀ, M.Rᵀ, -M.Qᵀ, M.Sᵀ⟩`, entrywise conjugation, and superadjoint `M.conj.superTranspose`
  on rectangular supermatrices.
- `PaperLib.Superalgebra.RectSupermatrix.superAdjoint_superAdjoint`,
  `PaperLib.Superalgebra.RectSupermatrix.superAdjoint_hMul`,
  `PaperLib.Superalgebra.RectSupermatrix.parityFlip_conj`,
  `PaperLib.Superalgebra.RectSupermatrix.parityFlip_superAdjoint`,
  `PaperLib.Superalgebra.RectSupermatrix.superAdjoint_wishart_selfAdjoint`: involutivity of
  `superAdjoint`, anti-multiplicativity under `hMul`, commutation with `parityFlip`, and
  self-adjointness of Wishart products `W.hMul W.superAdjoint`.
- `PaperLib.Superalgebra.EvenSupermatrix.superTranspose`,
  `PaperLib.Superalgebra.EvenSupermatrix.conj`,
  `PaperLib.Superalgebra.EvenSupermatrix.superAdjoint`,
  `PaperLib.Superalgebra.EvenSupermatrix.superAdjoint_superAdjoint`,
  `PaperLib.Superalgebra.EvenSupermatrix.superAdjoint_mul`,
  `PaperLib.Superalgebra.EvenSupermatrix.parityFlipEven_conj`,
  `PaperLib.Superalgebra.EvenSupermatrix.parityFlipEven_superAdjoint`: square `EvenSupermatrix`
  counterparts.
-/

public section

open scoped Matrix
open Superalgebra

namespace PaperLib.Superalgebra

/-! ### Berezin's second-kind graded involution -/

/-- Berezin's second-kind graded involution on a `ZMod 2`-graded `R₀`-algebra `A = 𝒜 0 ⊕ 𝒜 1`:
an `R₀`-conjugate-linear, grade-preserving ring endomorphism that is involutive on `𝒜 0` and
anti-involutive on `𝒜 1`. -/
class SuperStarAlgebra (R₀ : outParam Type*) (A : Type*) [CommRing R₀] [StarRing R₀]
    [Ring A] [Algebra R₀ A] (𝒜 : outParam (ZMod 2 → Submodule R₀ A)) where
  /-- Second-kind graded involution `x ↦ x^*`. -/
  superStar : A → A
  /-- `superStar` preserves `1`. -/
  superStar_one : superStar 1 = 1
  /-- `superStar` is multiplicative. -/
  superStar_mul : ∀ x y : A, superStar (x * y) = superStar x * superStar y
  /-- `superStar` preserves `0`. -/
  superStar_zero : superStar 0 = 0
  /-- `superStar` is additive. -/
  superStar_add : ∀ x y : A, superStar (x + y) = superStar x + superStar y
  /-- `superStar` is `R₀`-conjugate-linear. -/
  superStar_smul : ∀ (r : R₀) (x : A), superStar (r • x) = star r • superStar x
  /-- `superStar` preserves each homogeneous parity piece `𝒜 i`. -/
  superStar_mem : ∀ ⦃i : ZMod 2⦄ ⦃x : A⦄, x ∈ 𝒜 i → superStar x ∈ 𝒜 i
  /-- On even elements `x ∈ 𝒜 0`, `(x^*)^* = x`. -/
  superStar_superStar_of_mem_zero : ∀ ⦃x : A⦄, x ∈ 𝒜 0 → superStar (superStar x) = x
  /-- On odd elements `x ∈ 𝒜 1`, `(x^*)^* = -x`. -/
  superStar_superStar_of_mem_one : ∀ ⦃x : A⦄, x ∈ 𝒜 1 → superStar (superStar x) = -x

export SuperStarAlgebra (superStar)

/-- `superStar` bundled as a ring endomorphism `A →+* A`. -/
@[expose] def superStarRingHom (R₀ A : Type*) [CommRing R₀] [StarRing R₀] [Ring A] [Algebra R₀ A]
    (𝒜 : ZMod 2 → Submodule R₀ A) [SuperStarAlgebra R₀ A 𝒜] : A →+* A where
  toFun := superStar
  map_one' := SuperStarAlgebra.superStar_one
  map_mul' := SuperStarAlgebra.superStar_mul
  map_zero' := SuperStarAlgebra.superStar_zero
  map_add' := SuperStarAlgebra.superStar_add

/-- Definitional unfolding of `superStarRingHom R₀ A 𝒜`. -/
theorem superStarRingHom_def (R₀ A : Type*) [CommRing R₀] [StarRing R₀] [Ring A] [Algebra R₀ A]
    (𝒜 : ZMod 2 → Submodule R₀ A) [SuperStarAlgebra R₀ A 𝒜] :
    (superStarRingHom R₀ A 𝒜 : A → A) = superStar := rfl

section SuperStarProperties
variable {R₀ A : Type*} [CommRing R₀] [StarRing R₀] [Ring A] [Algebra R₀ A]
variable {𝒜 : ZMod 2 → Submodule R₀ A} [SuperStarAlgebra R₀ A 𝒜]

@[simp, grind =] theorem superStarRingHom_apply (x : A) :
    superStarRingHom R₀ A 𝒜 x = superStar x := rfl

@[simp, grind =] theorem superStar_one_elem : (superStar (1 : A) : A) = 1 :=
  SuperStarAlgebra.superStar_one

@[simp, grind =] theorem superStar_zero_elem : (superStar (0 : A) : A) = 0 :=
  SuperStarAlgebra.superStar_zero

@[simp, grind =] theorem superStar_add_elem (x y : A) :
    superStar (x + y) = superStar x + superStar y :=
  SuperStarAlgebra.superStar_add x y

@[simp, grind =] theorem superStar_mul_elem (x y : A) :
    superStar (x * y) = superStar x * superStar y :=
  SuperStarAlgebra.superStar_mul x y

@[simp, grind =] theorem superStar_neg_elem (x : A) : superStar (-x) = -superStar x :=
  map_neg (superStarRingHom R₀ A 𝒜) x

@[simp, grind =] theorem superStar_sub_elem (x y : A) :
    superStar (x - y) = superStar x - superStar y :=
  map_sub (superStarRingHom R₀ A 𝒜) x y

@[simp, grind =] theorem superStar_smul_elem (r : R₀) (x : A) :
    superStar (r • x) = star r • superStar x :=
  SuperStarAlgebra.superStar_smul r x

@[simp, grind =] theorem superStar_sum {ι : Type*} (s : Finset ι) (f : ι → A) :
    superStar (∑ i ∈ s, f i) = ∑ i ∈ s, superStar (f i) :=
  map_sum (superStarRingHom R₀ A 𝒜) f s

@[simp, grind =] theorem superStar_pow (x : A) (n : ℕ) :
    superStar (x ^ n) = superStar x ^ n :=
  map_pow (superStarRingHom R₀ A 𝒜) x n

@[simp, grind =] theorem superStar_algebraMap (r : R₀) :
    superStar (algebraMap R₀ A r) = algebraMap R₀ A (star r) := by
  rw [Algebra.algebraMap_eq_smul_one, superStar_smul_elem, superStar_one_elem,
    Algebra.algebraMap_eq_smul_one]

end SuperStarProperties

/-- Restriction of `superStar` to the even subring `↥(𝒜 0)` as a ring endomorphism. -/
@[expose] def superStarZero (R₀ A : Type*) [CommRing R₀] [StarRing R₀] [Ring A] [Algebra R₀ A]
    (𝒜 : ZMod 2 → Submodule R₀ A) [SuperStarAlgebra R₀ A 𝒜] [SetLike.GradedMonoid 𝒜] :
    ↥(𝒜 0) →+* ↥(𝒜 0) where
  toFun a := ⟨superStar (a : A), SuperStarAlgebra.superStar_mem a.2⟩
  map_one' := by
    apply Subtype.ext
    exact SuperStarAlgebra.superStar_one (R₀ := R₀) (A := A) (𝒜 := 𝒜)
  map_mul' a b := Subtype.ext (SuperStarAlgebra.superStar_mul (R₀ := R₀) (a : A) (b : A))
  map_zero' := by
    apply Subtype.ext
    exact SuperStarAlgebra.superStar_zero (R₀ := R₀) (A := A) (𝒜 := 𝒜)
  map_add' a b := Subtype.ext (SuperStarAlgebra.superStar_add (R₀ := R₀) (a : A) (b : A))

/-- Restriction of `superStar` to the odd submodule `↥(𝒜 1)`. -/
@[expose] def superStarOne (R₀ A : Type*) [CommRing R₀] [StarRing R₀] [Ring A] [Algebra R₀ A]
    (𝒜 : ZMod 2 → Submodule R₀ A) [SuperStarAlgebra R₀ A 𝒜] :
    ↥(𝒜 1) → ↥(𝒜 1) :=
  fun x ↦ ⟨superStar (x : A), SuperStarAlgebra.superStar_mem x.2⟩

section SuperStarRestrictions
variable {R₀ A : Type*} [CommRing R₀] [StarRing R₀] [Ring A] [Algebra R₀ A]
variable {𝒜 : ZMod 2 → Submodule R₀ A} [SuperStarAlgebra R₀ A 𝒜]

@[simp, grind =] theorem coe_superStarZero [SetLike.GradedMonoid 𝒜] (a : ↥(𝒜 0)) :
    ((superStarZero R₀ A 𝒜 a : ↥(𝒜 0)) : A) = superStar (a : A) := rfl

@[simp, grind =] theorem coe_superStarOne (x : ↥(𝒜 1)) :
    ((superStarOne R₀ A 𝒜 x : ↥(𝒜 1)) : A) = superStar (x : A) := rfl

@[simp, grind =] theorem superStarZero_superStarZero [SetLike.GradedMonoid 𝒜] (a : ↥(𝒜 0)) :
    superStarZero R₀ A 𝒜 (superStarZero R₀ A 𝒜 a) = a :=
  Subtype.ext (SuperStarAlgebra.superStar_superStar_of_mem_zero a.2)

@[simp, grind =] theorem superStarOne_superStarOne (x : ↥(𝒜 1)) :
    superStarOne R₀ A 𝒜 (superStarOne R₀ A 𝒜 x) = -x :=
  Subtype.ext (SuperStarAlgebra.superStar_superStar_of_mem_one x.2)

end SuperStarRestrictions

/-! ### Complex Grassmann algebra and canonical `SuperStarAlgebra` instance -/

section ComplexGrassmann

/-- The complex Grassmann algebra `Λ_ℂ(ℂ^K ⊕ ℂ^K)` on `2K` anticommuting odd generators. -/
abbrev ComplexGrassmannAlgebra (K : ℕ) : Type :=
  ExteriorAlgebra ℂ (Fin K ⊕ Fin K → ℂ)

/-- Canonical `ZMod 2`-grading on `ComplexGrassmannAlgebra K` induced by
`CliffordAlgebra.evenOdd`. -/
@[expose] noncomputable def grassmannGrading (K : ℕ) :
    ZMod 2 → Submodule ℂ (ComplexGrassmannAlgebra K) :=
  CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (Fin K ⊕ Fin K → ℂ))

/-- Definitional unfolding of `grassmannGrading K`. -/
theorem grassmannGrading_def (K : ℕ) :
    grassmannGrading K = CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (Fin K ⊕ Fin K → ℂ)) := rfl

/-- `GradedAlgebra` instance on `grassmannGrading K`. -/
noncomputable instance instGradedAlgebraGrassmannGrading (K : ℕ) :
    GradedAlgebra (grassmannGrading K) := by
  rw [grassmannGrading_def]
  infer_instance

/-- Koszul supercommutativity of `ComplexGrassmannAlgebra K` with respect to
`grassmannGrading K`. -/
instance instIsSuperCommutativeGrassmannGrading (K : ℕ) :
    IsSuperCommutative (grassmannGrading K) :=
  instIsSuperCommutativeExteriorAlgebra ℂ (Fin K ⊕ Fin K → ℂ)

/-- The `p`-th odd coordinate generator `θ_p` of `ComplexGrassmannAlgebra K`. -/
@[expose] noncomputable def grassmannGen (K : ℕ) (p : Fin K) : ComplexGrassmannAlgebra K :=
  ExteriorAlgebra.ι ℂ (Pi.single (Sum.inl p) (1 : ℂ))

/-- Definitional unfolding of `grassmannGen K p`. -/
theorem grassmannGen_def (K : ℕ) (p : Fin K) :
    grassmannGen K p = ExteriorAlgebra.ι ℂ (Pi.single (Sum.inl p) (1 : ℂ)) := rfl

/-- The `p`-th conjugate odd coordinate generator `θ_p^*` of `ComplexGrassmannAlgebra K`. -/
@[expose] noncomputable def grassmannConjGen (K : ℕ) (p : Fin K) : ComplexGrassmannAlgebra K :=
  ExteriorAlgebra.ι ℂ (Pi.single (Sum.inr p) (1 : ℂ))

/-- Definitional unfolding of `grassmannConjGen K p`. -/
theorem grassmannConjGen_def (K : ℕ) (p : Fin K) :
    grassmannConjGen K p = ExteriorAlgebra.ι ℂ (Pi.single (Sum.inr p) (1 : ℂ)) := rfl

/-- Every generator `grassmannGen K p` has odd parity `1`. -/
theorem grassmannGen_mem_one (K : ℕ) (p : Fin K) :
    grassmannGen K p ∈ grassmannGrading K 1 :=
  CliffordAlgebra.ι_mem_evenOdd_one _ _

/-- Every conjugate generator `grassmannConjGen K p` has odd parity `1`. -/
theorem grassmannConjGen_mem_one (K : ℕ) (p : Fin K) :
    grassmannConjGen K p ∈ grassmannGrading K 1 :=
  CliffordAlgebra.ι_mem_evenOdd_one _ _

/-- Every generator `grassmannGen K p` squares to `0`. -/
@[simp, grind =] theorem grassmannGen_sq (K : ℕ) (p : Fin K) : grassmannGen K p ^ 2 = 0 := by
  rw [sq, grassmannGen_def, ExteriorAlgebra.ι_sq_zero]

/-- Every conjugate generator `grassmannConjGen K p` squares to `0`. -/
@[simp, grind =] theorem grassmannConjGen_sq (K : ℕ) (p : Fin K) :
    grassmannConjGen K p ^ 2 = 0 := by
  rw [sq, grassmannConjGen_def, ExteriorAlgebra.ι_sq_zero]

/-- Anticommutation `θ_p * θ_q = -(θ_q * θ_p)` among `grassmannGen`. -/
theorem grassmannGen_mul_grassmannGen (K : ℕ) (p q : Fin K) :
    grassmannGen K p * grassmannGen K q = -(grassmannGen K q * grassmannGen K p) :=
  odd_mul_odd_comm (grassmannGen_mem_one K p) (grassmannGen_mem_one K q)

/-- Anticommutation `θ_p^* * θ_q^* = -(θ_q^* * θ_p^*)` among `grassmannConjGen`. -/
theorem grassmannConjGen_mul_grassmannConjGen (K : ℕ) (p q : Fin K) :
    grassmannConjGen K p * grassmannConjGen K q =
      -(grassmannConjGen K q * grassmannConjGen K p) :=
  odd_mul_odd_comm (grassmannConjGen_mem_one K p) (grassmannConjGen_mem_one K q)

/-- Anticommutation `θ_p * θ_q^* = -(θ_q^* * θ_p)` between `grassmannGen` and
`grassmannConjGen`. -/
theorem grassmannGen_mul_grassmannConjGen (K : ℕ) (p q : Fin K) :
    grassmannGen K p * grassmannConjGen K q = -(grassmannConjGen K q * grassmannGen K p) :=
  odd_mul_odd_comm (grassmannGen_mem_one K p) (grassmannConjGen_mem_one K q)

/-- Conjugate-linear involution on `Fin K ⊕ Fin K → ℂ` sending `e_p ↦ f_p` and `f_p ↦ -e_p`. -/
private noncomputable def grassmannStarVec (K : ℕ) (v : Fin K ⊕ Fin K → ℂ) :
    Fin K ⊕ Fin K → ℂ :=
  Sum.elim (fun p ↦ -star (v (Sum.inr p))) (fun p ↦ star (v (Sum.inl p)))

private lemma grassmannStarVec_add (K : ℕ) (u v : Fin K ⊕ Fin K → ℂ) :
    grassmannStarVec K (u + v) = grassmannStarVec K u + grassmannStarVec K v := by
  ext (p | p) <;> simp [grassmannStarVec, add_comm]

private lemma grassmannStarVec_smul (K : ℕ) (z : ℂ) (v : Fin K ⊕ Fin K → ℂ) :
    grassmannStarVec K (z • v) = star z • grassmannStarVec K v := by
  ext (p | p) <;> simp [grassmannStarVec]

private lemma grassmannStarVec_invol (K : ℕ) (v : Fin K ⊕ Fin K → ℂ) :
    grassmannStarVec K (grassmannStarVec K v) = -v := by
  ext (p | p) <;> simp [grassmannStarVec]

/-- Conjugate-`ℂ`-linear target wrapper used to lift `grassmannStarVec` via
`ExteriorAlgebra.lift`. -/
private structure ConjGrassmannTarget (A : Type*) where
  /-- Underlying element of `A`. -/
  val : A

private instance {A : Type*} [Zero A] : Zero (ConjGrassmannTarget A) := ⟨⟨0⟩⟩

private instance {A : Type*} [One A] : One (ConjGrassmannTarget A) := ⟨⟨1⟩⟩

private instance {A : Type*} [Add A] : Add (ConjGrassmannTarget A) := ⟨fun x y ↦ ⟨x.val + y.val⟩⟩

private instance {A : Type*} [Neg A] : Neg (ConjGrassmannTarget A) := ⟨fun x ↦ ⟨-x.val⟩⟩

private instance {A : Type*} [Sub A] : Sub (ConjGrassmannTarget A) := ⟨fun x y ↦ ⟨x.val - y.val⟩⟩

private instance {A : Type*} [Mul A] : Mul (ConjGrassmannTarget A) := ⟨fun x y ↦ ⟨x.val * y.val⟩⟩

private instance {A : Type*} [Ring A] : Ring (ConjGrassmannTarget A) where
  add_assoc a b c := congrArg ConjGrassmannTarget.mk (add_assoc a.val b.val c.val)
  zero_add a := congrArg ConjGrassmannTarget.mk (zero_add a.val)
  add_zero a := congrArg ConjGrassmannTarget.mk (add_zero a.val)
  nsmul n a := ⟨n • a.val⟩
  nsmul_zero a := congrArg ConjGrassmannTarget.mk (zero_nsmul a.val)
  nsmul_succ n a := congrArg ConjGrassmannTarget.mk (succ_nsmul a.val n)
  zsmul := zsmulRec
  neg_add_cancel a := congrArg ConjGrassmannTarget.mk (neg_add_cancel a.val)
  add_comm a b := congrArg ConjGrassmannTarget.mk (add_comm a.val b.val)
  left_distrib a b c := congrArg ConjGrassmannTarget.mk (left_distrib a.val b.val c.val)
  right_distrib a b c := congrArg ConjGrassmannTarget.mk (right_distrib a.val b.val c.val)
  zero_mul a := congrArg ConjGrassmannTarget.mk (zero_mul a.val)
  mul_zero a := congrArg ConjGrassmannTarget.mk (mul_zero a.val)
  mul_assoc a b c := congrArg ConjGrassmannTarget.mk (mul_assoc a.val b.val c.val)
  one_mul a := congrArg ConjGrassmannTarget.mk (one_mul a.val)
  mul_one a := congrArg ConjGrassmannTarget.mk (mul_one a.val)
  sub_eq_add_neg a b := congrArg ConjGrassmannTarget.mk (sub_eq_add_neg a.val b.val)

private instance {A : Type*} [Ring A] [Algebra ℂ A] : Algebra ℂ (ConjGrassmannTarget A) where
  algebraMap :=
    { toFun := fun z ↦ ⟨algebraMap ℂ A (star z)⟩
      map_one' := congrArg ConjGrassmannTarget.mk (by simp)
      map_mul' := fun z w ↦ congrArg ConjGrassmannTarget.mk (by simp [star_mul, mul_comm])
      map_zero' := congrArg ConjGrassmannTarget.mk (by simp)
      map_add' := fun z w ↦ congrArg ConjGrassmannTarget.mk (by simp [star_add]) }
  smul z x := ⟨star z • x.val⟩
  commutes' z x := congrArg ConjGrassmannTarget.mk (Algebra.commutes (star z) x.val)
  smul_def' z x := congrArg ConjGrassmannTarget.mk (Algebra.smul_def (star z) x.val)

/-- Ring endomorphism of `ComplexGrassmannAlgebra K` induced by `ExteriorAlgebra.lift` sending
`θ_p ↦ θ_p^*` and `θ_p^* ↦ -θ_p`. -/
noncomputable def grassmannSuperStarRingHom (K : ℕ) :
    ComplexGrassmannAlgebra K →+* ComplexGrassmannAlgebra K :=
  let algHom :
      ComplexGrassmannAlgebra K →ₐ[ℂ] ConjGrassmannTarget (ComplexGrassmannAlgebra K) :=
    ExteriorAlgebra.lift ℂ
      ⟨{ toFun := fun v ↦ ⟨ExteriorAlgebra.ι ℂ (grassmannStarVec K v)⟩
         map_add' := fun u v ↦ congrArg ConjGrassmannTarget.mk <| by
           rw [grassmannStarVec_add, map_add]
         map_smul' := fun z v ↦ congrArg ConjGrassmannTarget.mk <| by
           rw [grassmannStarVec_smul, map_smul]; rfl },
       fun v ↦ congrArg ConjGrassmannTarget.mk (ExteriorAlgebra.ι_sq_zero _)⟩
  { toFun := fun x ↦ (algHom x).val
    map_one' := congrArg ConjGrassmannTarget.val (map_one algHom)
    map_mul' := fun x y ↦ congrArg ConjGrassmannTarget.val (map_mul algHom x y)
    map_zero' := congrArg ConjGrassmannTarget.val (map_zero algHom)
    map_add' := fun x y ↦ congrArg ConjGrassmannTarget.val (map_add algHom x y) }

private lemma grassmannSuperStarRingHom_ι (K : ℕ) (v : Fin K ⊕ Fin K → ℂ) :
    grassmannSuperStarRingHom K (ExteriorAlgebra.ι ℂ v) =
      ExteriorAlgebra.ι ℂ (grassmannStarVec K v) := by
  simp [grassmannSuperStarRingHom]

private lemma grassmannSuperStarRingHom_algebraMap (K : ℕ) (z : ℂ) :
    grassmannSuperStarRingHom K (algebraMap ℂ (ComplexGrassmannAlgebra K) z) =
      algebraMap ℂ (ComplexGrassmannAlgebra K) (star z) := by
  simp only [grassmannSuperStarRingHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    AlgHom.commutes]
  rfl

private lemma grassmannSuperStarRingHom_comp_self (K : ℕ) (x : ComplexGrassmannAlgebra K) :
    grassmannSuperStarRingHom K (grassmannSuperStarRingHom K x) =
      CliffordAlgebra.involute (Q := (0 : QuadraticForm ℂ (Fin K ⊕ Fin K → ℂ))) x := by
  let f : ComplexGrassmannAlgebra K →ₐ[ℂ] ComplexGrassmannAlgebra K :=
    { toFun := fun y ↦ grassmannSuperStarRingHom K (grassmannSuperStarRingHom K y)
      map_one' := by simp
      map_mul' := fun y₁ y₂ ↦ by simp
      map_zero' := by simp
      map_add' := fun y₁ y₂ ↦ by simp
      commutes' := fun z ↦ by
        rw [grassmannSuperStarRingHom_algebraMap, grassmannSuperStarRingHom_algebraMap, star_star] }
  have hfg : f = CliffordAlgebra.involute := ExteriorAlgebra.hom_ext <| LinearMap.ext fun v ↦ by
    change grassmannSuperStarRingHom K (grassmannSuperStarRingHom K (ExteriorAlgebra.ι ℂ v)) =
      CliffordAlgebra.involute (ExteriorAlgebra.ι ℂ v)
    rw [grassmannSuperStarRingHom_ι, grassmannSuperStarRingHom_ι, grassmannStarVec_invol, map_neg,
      CliffordAlgebra.involute_ι]
  exact DFunLike.congr_fun hfg x

/-- Canonical Berezin second-kind graded involution on `ComplexGrassmannAlgebra K`, constructed
via `ExteriorAlgebra.lift` and sending `θ_p ↦ θ_p^*` and `θ_p^* ↦ -θ_p`. -/
noncomputable instance instSuperStarAlgebraComplexGrassmannAlgebra (K : ℕ) :
    SuperStarAlgebra ℂ (ComplexGrassmannAlgebra K) (grassmannGrading K) where
  superStar := grassmannSuperStarRingHom K
  superStar_one := map_one (grassmannSuperStarRingHom K)
  superStar_mul := map_mul (grassmannSuperStarRingHom K)
  superStar_zero := map_zero (grassmannSuperStarRingHom K)
  superStar_add := map_add (grassmannSuperStarRingHom K)
  superStar_smul z x := by
    rw [Algebra.smul_def, map_mul, grassmannSuperStarRingHom_algebraMap, ← Algebra.smul_def]
  superStar_mem i x hx := by
    rcases eq_zero_or_eq_one i with rfl | rfl
    · induction x, hx using CliffordAlgebra.even_induction with
      | algebraMap z =>
        rw [grassmannSuperStarRingHom_algebraMap]
        exact SetLike.algebraMap_mem_graded (grassmannGrading K) (star z)
      | add x y _ _ ihx ihy =>
        rw [map_add]
        exact add_mem ihx ihy
      | ι_mul_ι_mul m₁ m₂ x _ ih =>
        rw [map_mul, map_mul, grassmannSuperStarRingHom_ι, grassmannSuperStarRingHom_ι]
        have h12 : ExteriorAlgebra.ι ℂ (grassmannStarVec K m₁) *
            ExteriorAlgebra.ι ℂ (grassmannStarVec K m₂) ∈ grassmannGrading K 0 :=
          odd_mul_odd_mem_zero (CliffordAlgebra.ι_mem_evenOdd_one _ _)
            (CliffordAlgebra.ι_mem_evenOdd_one _ _)
        simpa using SetLike.mul_mem_graded h12 ih
    · induction x, hx using CliffordAlgebra.odd_induction with
      | ι v =>
        rw [grassmannSuperStarRingHom_ι]
        exact CliffordAlgebra.ι_mem_evenOdd_one _ _
      | add x y _ _ ihx ihy =>
        rw [map_add]
        exact add_mem ihx ihy
      | ι_mul_ι_mul m₁ m₂ x _ ih =>
        rw [map_mul, map_mul, grassmannSuperStarRingHom_ι, grassmannSuperStarRingHom_ι]
        have h12 : ExteriorAlgebra.ι ℂ (grassmannStarVec K m₁) *
            ExteriorAlgebra.ι ℂ (grassmannStarVec K m₂) ∈ grassmannGrading K 0 :=
          odd_mul_odd_mem_zero (CliffordAlgebra.ι_mem_evenOdd_one _ _)
            (CliffordAlgebra.ι_mem_evenOdd_one _ _)
        simpa using SetLike.mul_mem_graded h12 ih
  superStar_superStar_of_mem_zero x hx := by
    rw [grassmannSuperStarRingHom_comp_self]
    exact CliffordAlgebra.involute_eq_of_mem_even hx
  superStar_superStar_of_mem_one x hx := by
    rw [grassmannSuperStarRingHom_comp_self]
    exact CliffordAlgebra.involute_eq_of_mem_odd hx

/-- Action of `superStar` on the generator `grassmannGen K p`: `θ_p^* = grassmannConjGen K p`. -/
@[simp, grind =] theorem superStar_grassmannGen (K : ℕ) (p : Fin K) :
    superStar (grassmannGen K p) = grassmannConjGen K p := by
  change grassmannSuperStarRingHom K (ExteriorAlgebra.ι ℂ (Pi.single (Sum.inl p) (1 : ℂ))) = _
  rw [grassmannSuperStarRingHom_ι, grassmannConjGen_def]
  congr 1
  ext (q | q) <;> simp [grassmannStarVec, Pi.single_apply]

/-- Action of `superStar` on `grassmannConjGen K p`: `(θ_p^*)^* = -θ_p`. -/
@[simp, grind =] theorem superStar_grassmannConjGen (K : ℕ) (p : Fin K) :
    superStar (grassmannConjGen K p) = -grassmannGen K p := by
  change grassmannSuperStarRingHom K (ExteriorAlgebra.ι ℂ (Pi.single (Sum.inr p) (1 : ℂ))) = _
  rw [grassmannSuperStarRingHom_ι, grassmannGen_def, ← map_neg]
  congr 1
  ext (q | q) <;> simp [grassmannStarVec, Pi.single_apply]

/-- Every quadratic Grassmann pair `θ_p^* * θ_p` is fixed by `superStar`. -/
@[grind =] theorem superStar_grassmannConjGen_mul_grassmannGen (K : ℕ) (p : Fin K) :
    superStar (grassmannConjGen K p * grassmannGen K p) =
      grassmannConjGen K p * grassmannGen K p := by
  rw [superStar_mul_elem, superStar_grassmannConjGen, superStar_grassmannGen, neg_mul,
    grassmannGen_mul_grassmannConjGen, neg_neg]

end ComplexGrassmann

/-! ### Supertranspose, entrywise conjugation, and superadjoint on supermatrices -/

namespace RectSupermatrix

section TransposeAndConj
variable {R₀ A : Type*} [CommRing R₀] [Ring A] [Algebra R₀ A] {𝒜 : ZMod 2 → Submodule R₀ A}

/-- Supertranspose of an `(m₁ | n₁) × (m₂ | n₂)` rectangular supermatrix `(P, Q, R, S)`, defined
as `⟨M.Pᵀ, M.Rᵀ, -M.Qᵀ, M.Sᵀ⟩`. -/
@[expose] def superTranspose {m₁ n₁ m₂ n₂ : Type*} (M : RectSupermatrix 𝒜 m₁ n₁ m₂ n₂) :
    RectSupermatrix 𝒜 m₂ n₂ m₁ n₁ :=
  ⟨M.Pᵀ, M.Rᵀ, -M.Qᵀ, M.Sᵀ⟩

/-- Definitional unfolding of `M.superTranspose`. -/
theorem superTranspose_def {m₁ n₁ m₂ n₂ : Type*} (M : RectSupermatrix 𝒜 m₁ n₁ m₂ n₂) :
    M.superTranspose = ⟨M.Pᵀ, M.Rᵀ, -M.Qᵀ, M.Sᵀ⟩ := rfl

@[simp, grind =] theorem superTranspose_P {m₁ n₁ m₂ n₂ : Type*}
    (M : RectSupermatrix 𝒜 m₁ n₁ m₂ n₂) :
    M.superTranspose.P = M.Pᵀ := rfl

@[simp, grind =] theorem superTranspose_Q {m₁ n₁ m₂ n₂ : Type*}
    (M : RectSupermatrix 𝒜 m₁ n₁ m₂ n₂) :
    M.superTranspose.Q = M.Rᵀ := rfl

@[simp, grind =] theorem superTranspose_R {m₁ n₁ m₂ n₂ : Type*}
    (M : RectSupermatrix 𝒜 m₁ n₁ m₂ n₂) :
    M.superTranspose.R = -M.Qᵀ := rfl

@[simp, grind =] theorem superTranspose_S {m₁ n₁ m₂ n₂ : Type*}
    (M : RectSupermatrix 𝒜 m₁ n₁ m₂ n₂) :
    M.superTranspose.S = M.Sᵀ := rfl

@[simp, grind =] theorem superTranspose_zero {m₁ n₁ m₂ n₂ : Type*} :
    (0 : RectSupermatrix 𝒜 m₁ n₁ m₂ n₂).superTranspose = 0 := by
  ext <;> simp

@[simp, grind =] theorem superTranspose_add {m₁ n₁ m₂ n₂ : Type*}
    (M₁ M₂ : RectSupermatrix 𝒜 m₁ n₁ m₂ n₂) :
    (M₁ + M₂).superTranspose = M₁.superTranspose + M₂.superTranspose := by
  ext <;> simp [Matrix.transpose_add, add_comm]

@[simp, grind =] theorem superTranspose_neg {m₁ n₁ m₂ n₂ : Type*}
    (M : RectSupermatrix 𝒜 m₁ n₁ m₂ n₂) :
    (-M).superTranspose = -M.superTranspose := by
  ext <;> simp

@[simp, grind =] theorem superTranspose_smul {m₁ n₁ m₂ n₂ : Type*} (r : R₀)
    (M : RectSupermatrix 𝒜 m₁ n₁ m₂ n₂) :
    (r • M).superTranspose = r • M.superTranspose := by
  ext <;> simp

/-- Entrywise second-kind graded conjugation `M.conj` of a rectangular supermatrix. -/
@[expose] def conj [StarRing R₀] [SuperStarAlgebra R₀ A 𝒜] {m₁ n₁ m₂ n₂ : Type*}
    (M : RectSupermatrix 𝒜 m₁ n₁ m₂ n₂) : RectSupermatrix 𝒜 m₁ n₁ m₂ n₂ where
  P := M.P.map fun a ↦ ⟨superStar (a : A), SuperStarAlgebra.superStar_mem a.2⟩
  Q := M.Q.map fun x ↦ ⟨superStar (x : A), SuperStarAlgebra.superStar_mem x.2⟩
  R := M.R.map fun x ↦ ⟨superStar (x : A), SuperStarAlgebra.superStar_mem x.2⟩
  S := M.S.map fun a ↦ ⟨superStar (a : A), SuperStarAlgebra.superStar_mem a.2⟩

/-- Definitional unfolding of `M.conj`. -/
theorem conj_def [StarRing R₀] [SuperStarAlgebra R₀ A 𝒜] {m₁ n₁ m₂ n₂ : Type*}
    (M : RectSupermatrix 𝒜 m₁ n₁ m₂ n₂) :
    M.conj =
      ⟨M.P.map fun a ↦ ⟨superStar (a : A), SuperStarAlgebra.superStar_mem a.2⟩,
       M.Q.map fun x ↦ ⟨superStar (x : A), SuperStarAlgebra.superStar_mem x.2⟩,
       M.R.map fun x ↦ ⟨superStar (x : A), SuperStarAlgebra.superStar_mem x.2⟩,
       M.S.map fun a ↦ ⟨superStar (a : A), SuperStarAlgebra.superStar_mem a.2⟩⟩ := rfl

@[simp, grind =] theorem conj_P_apply [StarRing R₀] [SuperStarAlgebra R₀ A 𝒜]
    {m₁ n₁ m₂ n₂ : Type*} (M : RectSupermatrix 𝒜 m₁ n₁ m₂ n₂) (i : m₁) (j : m₂) :
    (M.conj.P i j : A) = superStar (M.P i j : A) := rfl

@[simp, grind =] theorem conj_Q_apply [StarRing R₀] [SuperStarAlgebra R₀ A 𝒜]
    {m₁ n₁ m₂ n₂ : Type*} (M : RectSupermatrix 𝒜 m₁ n₁ m₂ n₂) (i : m₁) (j : n₂) :
    (M.conj.Q i j : A) = superStar (M.Q i j : A) := rfl

@[simp, grind =] theorem conj_R_apply [StarRing R₀] [SuperStarAlgebra R₀ A 𝒜]
    {m₁ n₁ m₂ n₂ : Type*} (M : RectSupermatrix 𝒜 m₁ n₁ m₂ n₂) (i : n₁) (j : m₂) :
    (M.conj.R i j : A) = superStar (M.R i j : A) := rfl

@[simp, grind =] theorem conj_S_apply [StarRing R₀] [SuperStarAlgebra R₀ A 𝒜]
    {m₁ n₁ m₂ n₂ : Type*} (M : RectSupermatrix 𝒜 m₁ n₁ m₂ n₂) (i : n₁) (j : n₂) :
    (M.conj.S i j : A) = superStar (M.S i j : A) := rfl

/-- Superadjoint `M.superAdjoint = M.conj.superTranspose` of a rectangular supermatrix. -/
@[expose] def superAdjoint [StarRing R₀] [SuperStarAlgebra R₀ A 𝒜] {m₁ n₁ m₂ n₂ : Type*}
    (M : RectSupermatrix 𝒜 m₁ n₁ m₂ n₂) : RectSupermatrix 𝒜 m₂ n₂ m₁ n₁ :=
  M.conj.superTranspose

/-- Definitional unfolding of `M.superAdjoint` as `M.conj.superTranspose`. -/
theorem superAdjoint_def [StarRing R₀] [SuperStarAlgebra R₀ A 𝒜] {m₁ n₁ m₂ n₂ : Type*}
    (M : RectSupermatrix 𝒜 m₁ n₁ m₂ n₂) :
    M.superAdjoint = M.conj.superTranspose := rfl

@[simp, grind =] theorem superAdjoint_P_apply [StarRing R₀] [SuperStarAlgebra R₀ A 𝒜]
    {m₁ n₁ m₂ n₂ : Type*} (M : RectSupermatrix 𝒜 m₁ n₁ m₂ n₂) (i : m₂) (j : m₁) :
    (M.superAdjoint.P i j : A) = superStar (M.P j i : A) := rfl

@[simp, grind =] theorem superAdjoint_Q_apply [StarRing R₀] [SuperStarAlgebra R₀ A 𝒜]
    {m₁ n₁ m₂ n₂ : Type*} (M : RectSupermatrix 𝒜 m₁ n₁ m₂ n₂) (i : m₂) (j : n₁) :
    (M.superAdjoint.Q i j : A) = superStar (M.R j i : A) := rfl

@[simp, grind =] theorem superAdjoint_R_apply [StarRing R₀] [SuperStarAlgebra R₀ A 𝒜]
    {m₁ n₁ m₂ n₂ : Type*} (M : RectSupermatrix 𝒜 m₁ n₁ m₂ n₂) (i : n₂) (j : m₁) :
    (M.superAdjoint.R i j : A) = -superStar (M.Q j i : A) := rfl

@[simp, grind =] theorem superAdjoint_S_apply [StarRing R₀] [SuperStarAlgebra R₀ A 𝒜]
    {m₁ n₁ m₂ n₂ : Type*} (M : RectSupermatrix 𝒜 m₁ n₁ m₂ n₂) (i : n₂) (j : n₁) :
    (M.superAdjoint.S i j : A) = superStar (M.S j i : A) := rfl

/-- The superadjoint on rectangular supermatrices is involutive:
`M.superAdjoint.superAdjoint = M`. -/
@[simp, grind =] theorem superAdjoint_superAdjoint [StarRing R₀] [SuperStarAlgebra R₀ A 𝒜]
    {m₁ n₁ m₂ n₂ : Type*} (M : RectSupermatrix 𝒜 m₁ n₁ m₂ n₂) :
    M.superAdjoint.superAdjoint = M := by
  ext : 3
  · exact SuperStarAlgebra.superStar_superStar_of_mem_zero (M.P _ _).2
  · rw [superAdjoint_Q_apply, superAdjoint_R_apply, superStar_neg_elem,
      SuperStarAlgebra.superStar_superStar_of_mem_one (M.Q _ _).2, neg_neg]
  · rw [superAdjoint_R_apply, superAdjoint_Q_apply,
      SuperStarAlgebra.superStar_superStar_of_mem_one (M.R _ _).2, neg_neg]
  · exact SuperStarAlgebra.superStar_superStar_of_mem_zero (M.S _ _).2

@[simp, grind =] theorem superAdjoint_zero [StarRing R₀] [SuperStarAlgebra R₀ A 𝒜]
    {m₁ n₁ m₂ n₂ : Type*} :
    (0 : RectSupermatrix 𝒜 m₁ n₁ m₂ n₂).superAdjoint = 0 := by
  ext : 3 <;> simp

@[simp, grind =] theorem superAdjoint_add [StarRing R₀] [SuperStarAlgebra R₀ A 𝒜]
    {m₁ n₁ m₂ n₂ : Type*} (M₁ M₂ : RectSupermatrix 𝒜 m₁ n₁ m₂ n₂) :
    (M₁ + M₂).superAdjoint = M₁.superAdjoint + M₂.superAdjoint := by
  ext : 3 <;> simp [add_comm]

@[simp, grind =] theorem superAdjoint_neg [StarRing R₀] [SuperStarAlgebra R₀ A 𝒜]
    {m₁ n₁ m₂ n₂ : Type*} (M : RectSupermatrix 𝒜 m₁ n₁ m₂ n₂) :
    (-M).superAdjoint = -M.superAdjoint := by
  ext : 3 <;> simp

@[simp, grind =] theorem superAdjoint_smul [StarRing R₀] [SuperStarAlgebra R₀ A 𝒜]
    {m₁ n₁ m₂ n₂ : Type*} (r : R₀) (M : RectSupermatrix 𝒜 m₁ n₁ m₂ n₂) :
    (r • M).superAdjoint = star r • M.superAdjoint := by
  ext : 3 <;> simp

/-- Commutation of `parityFlip` with entrywise conjugation `conj`. -/
@[simp, grind =] theorem parityFlip_conj [StarRing R₀] [SuperStarAlgebra R₀ A 𝒜]
    {m₁ n₁ m₂ n₂ : Type*} (M : RectSupermatrix 𝒜 m₁ n₁ m₂ n₂) :
    M.parityFlip.conj = M.conj.parityFlip := by
  ext : 3 <;> simp

/-- Commutation of `parityFlip` with superadjoint `superAdjoint`. -/
@[simp, grind =] theorem parityFlip_superAdjoint [StarRing R₀] [SuperStarAlgebra R₀ A 𝒜]
    {m₁ n₁ m₂ n₂ : Type*} (M : RectSupermatrix 𝒜 m₁ n₁ m₂ n₂) :
    M.parityFlip.superAdjoint = M.superAdjoint.parityFlip := by
  ext : 3 <;> simp

end TransposeAndConj

section SuperAdjointMul
variable {R₀ A : Type*} [CommRing R₀] [StarRing R₀] [Ring A] [Algebra R₀ A]
variable {𝒜 : ZMod 2 → Submodule R₀ A} [GradedAlgebra 𝒜] [IsSuperCommutative 𝒜]
variable [SuperStarAlgebra R₀ A 𝒜]

omit [IsSuperCommutative 𝒜] in
@[simp, grind =] theorem superAdjoint_one {m n : Type*} [DecidableEq m] [DecidableEq n] :
    (1 : RectSupermatrix 𝒜 m n m n).superAdjoint = 1 := by
  ext i j : 3
  · by_cases h : i = j
    · subst h; simp
    · simp [h, Ne.symm h]
  · simp
  · simp
  · by_cases h : i = j
    · subst h; simp
    · simp [h, Ne.symm h]

/-- Anti-multiplicativity of `superAdjoint` under heterogeneous supermatrix multiplication:
`(M.hMul N).superAdjoint = N.superAdjoint.hMul M.superAdjoint`. -/
@[simp, grind =] theorem superAdjoint_hMul {m₁ n₁ m₂ n₂ m₃ n₃ : Type*} [Fintype m₂] [Fintype n₂]
    (M : RectSupermatrix 𝒜 m₁ n₁ m₂ n₂) (N : RectSupermatrix 𝒜 m₂ n₂ m₃ n₃) :
    (M.hMul N).superAdjoint = N.superAdjoint.hMul M.superAdjoint := by
  ext k i : 3
  · simp only [superAdjoint_P_apply, hMul_P, Matrix.add_apply, Matrix.mul_apply,
      Submodule.coe_add, Submodule.coe_sum, SetLike.GradeZero.coe_mul, coe_oddMulOdd_apply,
      superStar_add_elem, superStar_sum, superStar_mul_elem, superAdjoint_Q_apply,
      superAdjoint_R_apply]
    congr 1
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      exact (commute_of_mem_zero (SuperStarAlgebra.superStar_mem (M.P i j).2) _).eq
    · refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [mul_neg, odd_mul_odd_comm (SuperStarAlgebra.superStar_mem (N.R l k).2)
        (SuperStarAlgebra.superStar_mem (M.Q i l).2), neg_neg]
  · simp only [superAdjoint_Q_apply, hMul_R, hMul_Q, Matrix.add_apply, Submodule.coe_add,
      coe_evenOddMulLeft_apply, coe_evenOddMulRight_apply, superStar_add_elem, superStar_sum,
      superStar_mul_elem, superAdjoint_P_apply, superAdjoint_S_apply]
    congr 1
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      exact (commute_of_mem_zero (SuperStarAlgebra.superStar_mem (N.P j k).2) _).eq.symm
    · refine Finset.sum_congr rfl fun l _ ↦ ?_
      exact (commute_of_mem_zero (SuperStarAlgebra.superStar_mem (M.S i l).2) _).eq
  · simp only [superAdjoint_R_apply, hMul_Q, hMul_R, Matrix.add_apply, Submodule.coe_add,
      coe_evenOddMulLeft_apply, coe_evenOddMulRight_apply, superStar_add_elem, superStar_sum,
      superStar_mul_elem, superAdjoint_P_apply, superAdjoint_S_apply, neg_add,
      ← Finset.sum_neg_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [(commute_of_mem_zero (SuperStarAlgebra.superStar_mem (M.P i j).2) _).eq, neg_mul]
    · refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [mul_neg, (commute_of_mem_zero (SuperStarAlgebra.superStar_mem (N.S l k).2) _).eq]
  · simp only [superAdjoint_S_apply, hMul_S, Matrix.add_apply, Matrix.mul_apply,
      Submodule.coe_add, Submodule.coe_sum, SetLike.GradeZero.coe_mul, coe_oddMulOdd_apply,
      superStar_add_elem, superStar_sum, superStar_mul_elem, superAdjoint_R_apply,
      superAdjoint_Q_apply]
    congr 1
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [neg_mul, odd_mul_odd_comm (SuperStarAlgebra.superStar_mem (N.Q j k).2)
        (SuperStarAlgebra.superStar_mem (M.R i j).2), neg_neg]
    · refine Finset.sum_congr rfl fun l _ ↦ ?_
      exact (commute_of_mem_zero (SuperStarAlgebra.superStar_mem (M.S i l).2) _).eq

/-- Self-adjointness of the right Wishart supermatrix `W.hMul W.superAdjoint`. -/
@[grind =] theorem superAdjoint_wishart_selfAdjoint {m₁ n₁ m₂ n₂ : Type*}
    [Fintype m₂] [Fintype n₂] (W : RectSupermatrix 𝒜 m₁ n₁ m₂ n₂) :
    (W.hMul W.superAdjoint).superAdjoint = W.hMul W.superAdjoint := by
  rw [superAdjoint_hMul, superAdjoint_superAdjoint]

/-- Self-adjointness of the left Wishart supermatrix `W.superAdjoint.hMul W`. -/
@[grind =] theorem superAdjoint_wishart_left_selfAdjoint {m₁ n₁ m₂ n₂ : Type*}
    [Fintype m₁] [Fintype n₁] (W : RectSupermatrix 𝒜 m₁ n₁ m₂ n₂) :
    (W.superAdjoint.hMul W).superAdjoint = W.superAdjoint.hMul W := by
  rw [superAdjoint_hMul, superAdjoint_superAdjoint]

end SuperAdjointMul

end RectSupermatrix

/-! ### Square `EvenSupermatrix` counterparts -/

namespace EvenSupermatrix

section TransposeAndConj
variable {R₀ A : Type*} [CommRing R₀] [Ring A] [Algebra R₀ A] {𝒜 : ZMod 2 → Submodule R₀ A}

/-- Supertranspose `⟨M.Pᵀ, M.Rᵀ, -M.Qᵀ, M.Sᵀ⟩` on square even supermatrices. -/
@[expose] def superTranspose {m n : Type*} (M : EvenSupermatrix 𝒜 m n) :
    EvenSupermatrix 𝒜 m n :=
  ⟨M.Pᵀ, M.Rᵀ, -M.Qᵀ, M.Sᵀ⟩

/-- Definitional unfolding of `superTranspose M`. -/
theorem superTranspose_def {m n : Type*} (M : EvenSupermatrix 𝒜 m n) :
    superTranspose M = ⟨M.Pᵀ, M.Rᵀ, -M.Qᵀ, M.Sᵀ⟩ := rfl

@[simp, grind =] theorem superTranspose_P {m n : Type*} (M : EvenSupermatrix 𝒜 m n) :
    (superTranspose M).P = M.Pᵀ := rfl

@[simp, grind =] theorem superTranspose_Q {m n : Type*} (M : EvenSupermatrix 𝒜 m n) :
    (superTranspose M).Q = M.Rᵀ := rfl

@[simp, grind =] theorem superTranspose_R {m n : Type*} (M : EvenSupermatrix 𝒜 m n) :
    (superTranspose M).R = -M.Qᵀ := rfl

@[simp, grind =] theorem superTranspose_S {m n : Type*} (M : EvenSupermatrix 𝒜 m n) :
    (superTranspose M).S = M.Sᵀ := rfl

/-- Entrywise second-kind graded conjugation `conj M` on square even supermatrices. -/
@[expose] def conj [StarRing R₀] [SuperStarAlgebra R₀ A 𝒜] {m n : Type*}
    (M : EvenSupermatrix 𝒜 m n) : EvenSupermatrix 𝒜 m n where
  P := M.P.map fun a ↦ ⟨superStar (a : A), SuperStarAlgebra.superStar_mem a.2⟩
  Q := M.Q.map fun x ↦ ⟨superStar (x : A), SuperStarAlgebra.superStar_mem x.2⟩
  R := M.R.map fun x ↦ ⟨superStar (x : A), SuperStarAlgebra.superStar_mem x.2⟩
  S := M.S.map fun a ↦ ⟨superStar (a : A), SuperStarAlgebra.superStar_mem a.2⟩

/-- Definitional unfolding of `conj M`. -/
theorem conj_def [StarRing R₀] [SuperStarAlgebra R₀ A 𝒜] {m n : Type*}
    (M : EvenSupermatrix 𝒜 m n) :
    conj M =
      ⟨M.P.map fun a ↦ ⟨superStar (a : A), SuperStarAlgebra.superStar_mem a.2⟩,
       M.Q.map fun x ↦ ⟨superStar (x : A), SuperStarAlgebra.superStar_mem x.2⟩,
       M.R.map fun x ↦ ⟨superStar (x : A), SuperStarAlgebra.superStar_mem x.2⟩,
       M.S.map fun a ↦ ⟨superStar (a : A), SuperStarAlgebra.superStar_mem a.2⟩⟩ := rfl

@[simp, grind =] theorem conj_P_apply [StarRing R₀] [SuperStarAlgebra R₀ A 𝒜] {m n : Type*}
    (M : EvenSupermatrix 𝒜 m n) (i j : m) : ((conj M).P i j : A) = superStar (M.P i j : A) := rfl

@[simp, grind =] theorem conj_Q_apply [StarRing R₀] [SuperStarAlgebra R₀ A 𝒜] {m n : Type*}
    (M : EvenSupermatrix 𝒜 m n) (i : m) (j : n) :
    ((conj M).Q i j : A) = superStar (M.Q i j : A) := rfl

@[simp, grind =] theorem conj_R_apply [StarRing R₀] [SuperStarAlgebra R₀ A 𝒜] {m n : Type*}
    (M : EvenSupermatrix 𝒜 m n) (i : n) (j : m) :
    ((conj M).R i j : A) = superStar (M.R i j : A) := rfl

@[simp, grind =] theorem conj_S_apply [StarRing R₀] [SuperStarAlgebra R₀ A 𝒜] {m n : Type*}
    (M : EvenSupermatrix 𝒜 m n) (i j : n) : ((conj M).S i j : A) = superStar (M.S i j : A) := rfl

/-- Superadjoint `superAdjoint M = superTranspose (conj M)` on square even supermatrices. -/
@[expose] def superAdjoint [StarRing R₀] [SuperStarAlgebra R₀ A 𝒜] {m n : Type*}
    (M : EvenSupermatrix 𝒜 m n) : EvenSupermatrix 𝒜 m n :=
  superTranspose (conj M)

/-- Definitional unfolding of `superAdjoint M`. -/
theorem superAdjoint_def [StarRing R₀] [SuperStarAlgebra R₀ A 𝒜] {m n : Type*}
    (M : EvenSupermatrix 𝒜 m n) :
    superAdjoint M = superTranspose (conj M) := rfl

@[simp, grind =] theorem superAdjoint_P_apply [StarRing R₀] [SuperStarAlgebra R₀ A 𝒜]
    {m n : Type*} (M : EvenSupermatrix 𝒜 m n) (i j : m) :
    ((superAdjoint M).P i j : A) = superStar (M.P j i : A) := rfl

@[simp, grind =] theorem superAdjoint_Q_apply [StarRing R₀] [SuperStarAlgebra R₀ A 𝒜]
    {m n : Type*} (M : EvenSupermatrix 𝒜 m n) (i : m) (j : n) :
    ((superAdjoint M).Q i j : A) = superStar (M.R j i : A) := rfl

@[simp, grind =] theorem superAdjoint_R_apply [StarRing R₀] [SuperStarAlgebra R₀ A 𝒜]
    {m n : Type*} (M : EvenSupermatrix 𝒜 m n) (i : n) (j : m) :
    ((superAdjoint M).R i j : A) = -superStar (M.Q j i : A) := rfl

@[simp, grind =] theorem superAdjoint_S_apply [StarRing R₀] [SuperStarAlgebra R₀ A 𝒜]
    {m n : Type*} (M : EvenSupermatrix 𝒜 m n) (i j : n) :
    ((superAdjoint M).S i j : A) = superStar (M.S j i : A) := rfl

@[grind =] theorem toEvenSupermatrix_superTranspose {m n : Type*}
    (M : RectSupermatrix 𝒜 m n m n) :
    M.superTranspose.toEvenSupermatrix = superTranspose M.toEvenSupermatrix := rfl

@[grind =] theorem toEvenSupermatrix_conj [StarRing R₀] [SuperStarAlgebra R₀ A 𝒜]
    {m n : Type*} (M : RectSupermatrix 𝒜 m n m n) :
    M.conj.toEvenSupermatrix = conj M.toEvenSupermatrix := by
  ext : 3 <;> rfl

@[grind =] theorem toEvenSupermatrix_superAdjoint [StarRing R₀] [SuperStarAlgebra R₀ A 𝒜]
    {m n : Type*} (M : RectSupermatrix 𝒜 m n m n) :
    M.superAdjoint.toEvenSupermatrix = superAdjoint M.toEvenSupermatrix := by
  ext : 3 <;> rfl

/-- The superadjoint on `EvenSupermatrix` is involutive: `superAdjoint (superAdjoint M) = M`. -/
@[simp, grind =] theorem superAdjoint_superAdjoint [StarRing R₀] [SuperStarAlgebra R₀ A 𝒜]
    {m n : Type*} (M : EvenSupermatrix 𝒜 m n) :
    superAdjoint (superAdjoint M) = M := by
  ext : 3
  · exact SuperStarAlgebra.superStar_superStar_of_mem_zero (M.P _ _).2
  · rw [superAdjoint_Q_apply, superAdjoint_R_apply, superStar_neg_elem,
      SuperStarAlgebra.superStar_superStar_of_mem_one (M.Q _ _).2, neg_neg]
  · rw [superAdjoint_R_apply, superAdjoint_Q_apply,
      SuperStarAlgebra.superStar_superStar_of_mem_one (M.R _ _).2, neg_neg]
  · exact SuperStarAlgebra.superStar_superStar_of_mem_zero (M.S _ _).2

/-- Commutation of `parityFlipEven` with `conj`. -/
@[simp, grind =] theorem parityFlipEven_conj [StarRing R₀] [SuperStarAlgebra R₀ A 𝒜]
    {m n : Type*} (M : EvenSupermatrix 𝒜 m n) :
    conj (parityFlipEven M) = parityFlipEven (conj M) := by
  ext : 3 <;> simp

/-- Commutation of `parityFlipEven` with `superAdjoint`. -/
@[simp, grind =] theorem parityFlipEven_superAdjoint [StarRing R₀] [SuperStarAlgebra R₀ A 𝒜]
    {m n : Type*} (M : EvenSupermatrix 𝒜 m n) :
    superAdjoint (parityFlipEven M) = parityFlipEven (superAdjoint M) := by
  ext : 3 <;> simp

end TransposeAndConj

section SuperAdjointMul
variable {R₀ A : Type*} [CommRing R₀] [StarRing R₀] [Ring A] [Algebra R₀ A]
variable {𝒜 : ZMod 2 → Submodule R₀ A} [GradedAlgebra 𝒜] [IsSuperCommutative 𝒜]
variable [SuperStarAlgebra R₀ A 𝒜]

/-- Anti-multiplicativity of `superAdjoint` on `EvenSupermatrix`:
`superAdjoint (M * N) = superAdjoint N * superAdjoint M`. -/
@[simp, grind =] theorem superAdjoint_mul {m n : Type*} [Fintype m] [Fintype n]
    (M N : EvenSupermatrix 𝒜 m n) :
    superAdjoint (M * N) = superAdjoint N * superAdjoint M := by
  have h := congrArg RectSupermatrix.toEvenSupermatrix
    (((RectSupermatrix.toEvenSupermatrix (𝒜 := 𝒜)).symm M).superAdjoint_hMul
      ((RectSupermatrix.toEvenSupermatrix (𝒜 := 𝒜)).symm N))
  simpa only [RectSupermatrix.toEvenSupermatrix_hMul, LinearEquiv.apply_symm_apply,
    toEvenSupermatrix_superAdjoint] using h

omit [IsSuperCommutative 𝒜] in
@[simp, grind =] theorem superAdjoint_one {m n : Type*} [DecidableEq m] [DecidableEq n] :
    superAdjoint (1 : EvenSupermatrix 𝒜 m n) = 1 := by
  ext i j : 3
  · by_cases h : i = j
    · subst h; simp
    · simp [h, Ne.symm h]
  · simp
  · simp
  · by_cases h : i = j
    · subst h; simp
    · simp [h, Ne.symm h]

end SuperAdjointMul

end EvenSupermatrix

end PaperLib.Superalgebra
