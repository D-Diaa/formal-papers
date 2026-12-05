module

public import PaperLib.Algebra.NonAssociative.PartialMagma.Associative
public import PaperLib.Topology.ContinuousMap.Ideals.Basic
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.MonoidAlgebra.Module
public import Mathlib.Algebra.Ring.PUnit

import Mathlib.Algebra.Field.Rat

open scoped NonUnitalAlgEquiv

/-!
# Partial Magma Algebras over Commutative Rings

This module constructs the *partial magma algebra* `PaperLib.PartialMagmaAlgebra K M` (written
`K[M]`) of a partial magma `M : PaperLib.PartialMagma` over a commutative ring `K`, equips it with
its canonical `K`-basis `basis K M` and bilinear multiplication extending `M.op` by zero outside
`(M.op).Dom`, establishes functoriality under `PaperLib.PartialMagma.Equiv` and compatibility with
Mathlib's `MonoidAlgebra K X` when `M = PaperLib.PartialMagma.ofTotal X`, and proves that
`PaperLib.PartialMagmaAlgebra K M` is associative if and only if `M` is associative whenever `K`
is nontrivial.

Over the zero ring `PUnit`, `PaperLib.PartialMagmaAlgebra PUnit M` collapses to the subsingleton
algebra, showing that `[Nontrivial K]` is sharp for reflecting associativity from `K[M]` to `M`.

## Main definitions

- `PaperLib.PartialMagmaAlgebra`, `PaperLib.PartialMagmaAlgebra.coeffEquiv`,
  `PaperLib.PartialMagmaAlgebra.coeffAddEquiv`, `PaperLib.PartialMagmaAlgebra.coeffLinearEquiv`,
  `PaperLib.PartialMagmaAlgebra.single`, `PaperLib.PartialMagmaAlgebra.lsingle`,
  `PaperLib.PartialMagmaAlgebra.basis`, `PaperLib.PartialMagmaAlgebra.basisRange`: carrier,
  coordinate equivalences, monomials, and canonical `K`-basis of `K[M]`.
- `PaperLib.PartialMagmaAlgebra.mul'`, `PaperLib.PartialMagmaAlgebra.instNonUnitalNonAssocRing`,
  `PaperLib.PartialMagmaAlgebra.instIsScalarTower`,
  `PaperLib.PartialMagmaAlgebra.instSMulCommClass`: bilinear partial magma multiplication and
  non-unital non-associative `K`-algebra instances.
- `PaperLib.PartialMagmaAlgebra.toMonoidAlgebraEquiv`: canonical `K`-algebra equivalence between
  `PaperLib.PartialMagmaAlgebra K (PaperLib.PartialMagma.ofTotal X)` and `MonoidAlgebra K X`.
- `PaperLib.PartialMagmaAlgebra.equivMapDomain`: functoriality of `PaperLib.PartialMagmaAlgebra K`
  on `PaperLib.PartialMagma.Equiv`.

## Main results

- `PaperLib.PartialMagmaAlgebra.isAssociative_iff_basis`,
  `PaperLib.PartialMagmaAlgebra.isAssociative_iff`,
  `PaperLib.PartialMagmaAlgebra.isAssociative_ofTotal_iff`: exact associativity characterization
  over `[CommRing K] [Nontrivial K]`.
- `PaperLib.PartialMagmaAlgebra.subsingleton_mul_assoc`,
  `PaperLib.PartialMagmaAlgebra.exists_zeroRing_associative_counterexample`: sharpness of
  nontriviality over `PUnit`.

## References

- E. S. Ljapin and A. E. Evseev, *The Theory of Partial Algebraic Operations*, Kluwer Academic
  Publishers, 1997, DOI: 10.1007/978-94-017-3483-7.
- J. M. Howie, *Fundamentals of Semigroup Theory*, Oxford University Press, 1995,
  DOI: 10.1093/oso/9780198511946.001.0001.
-/

public section

universe u v

namespace PaperLib

/-- The *partial magma algebra* `K[M]` of a partial magma `M` over a commutative ring `K`,
consisting of finitely supported formal `K`-linear combinations of elements of `M`. -/
structure PartialMagmaAlgebra (K : Type u) (M : PartialMagma.{v}) [CommRing K] :
    Type (max u v) where
  /-- Construct an element of `PartialMagmaAlgebra K M` from its coefficient function `M →₀ K`. -/
  ofCoeff ::
  /-- The coefficient function `M →₀ K` of an element of `PartialMagmaAlgebra K M`. -/
  coeff : M →₀ K

namespace PartialMagmaAlgebra

/-! ### 1. Carrier, module, monomial, and basis API -/

section ModuleAPI

variable {K : Type u} {M : PartialMagma.{v}} [CommRing K]

variable (K M) in
/-- Equivalence between `PartialMagmaAlgebra K M` and finitely supported functions `M →₀ K`. -/
@[expose]
def coeffEquiv : PartialMagmaAlgebra K M ≃ (M →₀ K) where
  toFun := coeff
  invFun := ofCoeff
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =]
theorem coeffEquiv_apply (a : PartialMagmaAlgebra K M) : coeffEquiv K M a = a.coeff := rfl

@[simp, grind =]
theorem coeffEquiv_symm_apply (f : M →₀ K) : (coeffEquiv K M).symm f = ofCoeff f := rfl

/-- `PartialMagmaAlgebra.coeff` is injective. -/
theorem coeff_injective : (coeff : PartialMagmaAlgebra K M → M →₀ K).Injective :=
  (coeffEquiv K M).injective

@[simp]
theorem coeff_inj {a b : PartialMagmaAlgebra K M} : a.coeff = b.coeff ↔ a = b :=
  coeff_injective.eq_iff

/-- Two elements of `PartialMagmaAlgebra K M` are equal if they have the same coefficients. -/
@[ext]
theorem ext {a b : PartialMagmaAlgebra K M} (h : a.coeff = b.coeff) : a = b :=
  coeff_injective h

/-- `PartialMagmaAlgebra K M` is inhabited by `0`. -/
instance instInhabited : Inhabited (PartialMagmaAlgebra K M) :=
  (coeffEquiv K M).inhabited

omit M in
/-- `PartialMagmaAlgebra K M` is nontrivial whenever `K` is nontrivial and `M` is nonempty. -/
instance instNontrivial {X : Type v} [Nontrivial K] [Nonempty X] {op : X × X →. X} :
    Nontrivial (PartialMagmaAlgebra K (PartialMagma.of X op)) :=
  (coeffEquiv K (PartialMagma.of X op)).nontrivial

/-- `PartialMagmaAlgebra K M` is a subsingleton whenever `K` is a subsingleton. -/
instance instUnique [Subsingleton K] : Unique (PartialMagmaAlgebra K M) :=
  (coeffEquiv K M).unique

/-- Additive commutative group structure on `PartialMagmaAlgebra K M` transferred from `M →₀ K`. -/
noncomputable instance instAddCommGroup : AddCommGroup (PartialMagmaAlgebra K M) :=
  (coeffEquiv K M).addCommGroup

variable (K M) in
/-- `PartialMagmaAlgebra.coeff` as an additive equivalence `PartialMagmaAlgebra K M ≃+ (M →₀ K)`. -/
@[expose]
noncomputable def coeffAddEquiv : PartialMagmaAlgebra K M ≃+ (M →₀ K) :=
  (coeffEquiv K M).addEquiv

@[simp, grind =]
theorem coeffAddEquiv_apply (a : PartialMagmaAlgebra K M) : coeffAddEquiv K M a = a.coeff := rfl

@[simp, grind =]
theorem coeffAddEquiv_symm_apply (f : M →₀ K) : (coeffAddEquiv K M).symm f = ofCoeff f := rfl

@[simp] theorem coeff_zero : (0 : PartialMagmaAlgebra K M).coeff = 0 := rfl

@[simp] theorem ofCoeff_zero : ofCoeff (K := K) (M := M) 0 = 0 := rfl

@[simp] theorem coeff_eq_zero {a : PartialMagmaAlgebra K M} : a.coeff = 0 ↔ a = 0 := coeff_inj

@[simp] theorem coeff_add (a b : PartialMagmaAlgebra K M) : (a + b).coeff = a.coeff + b.coeff := rfl

@[simp] theorem coeff_neg (a : PartialMagmaAlgebra K M) : (-a).coeff = -a.coeff := rfl

@[simp] theorem coeff_sub (a b : PartialMagmaAlgebra K M) : (a - b).coeff = a.coeff - b.coeff := rfl

@[simp]
theorem ofCoeff_add (f g : M →₀ K) :
    ofCoeff (K := K) (M := M) (f + g) = ofCoeff f + ofCoeff g := rfl

@[simp]
theorem coeff_sum {ι : Type*} (s : Finset ι) (f : ι → PartialMagmaAlgebra K M) :
    (∑ i ∈ s, f i).coeff = ∑ i ∈ s, (f i).coeff :=
  map_sum (coeffAddEquiv K M) f s

@[simp]
theorem coeff_finsuppSum {ι N : Type*} [AddCommMonoid N] (f : ι →₀ N)
    (g : ι → N → PartialMagmaAlgebra K M) :
    (f.sum g).coeff = f.sum fun i n ↦ (g i n).coeff :=
  map_finsuppSum (coeffAddEquiv K M) f g

@[simp]
theorem ofCoeff_finsuppSum {ι N : Type*} [AddCommMonoid N] (f : ι →₀ N)
    (g : ι → N → M →₀ K) :
    ofCoeff (K := K) (M := M) (f.sum g) = f.sum fun i n ↦ ofCoeff (K := K) (M := M) (g i n) :=
  map_finsuppSum (coeffAddEquiv K M).symm f g

/-- `K`-module structure on `PartialMagmaAlgebra K M` transferred from `M →₀ K`. -/
noncomputable instance instModule : Module K (PartialMagmaAlgebra K M) :=
  (coeffAddEquiv K M).module K

variable (K M) in
/-- `PartialMagmaAlgebra.coeff` as a `K`-linear equivalence
`PartialMagmaAlgebra K M ≃ₗ[K] (M →₀ K)`. -/
@[expose]
noncomputable def coeffLinearEquiv : PartialMagmaAlgebra K M ≃ₗ[K] (M →₀ K) :=
  (coeffAddEquiv K M).linearEquiv K

@[simp, grind =]
theorem coeffLinearEquiv_apply (a : PartialMagmaAlgebra K M) :
    coeffLinearEquiv K M a = a.coeff := rfl

@[simp, grind =]
theorem coeffLinearEquiv_symm_apply (f : M →₀ K) :
    (coeffLinearEquiv K M).symm f = ofCoeff f := rfl

@[simp]
theorem coeff_smul (c : K) (a : PartialMagmaAlgebra K M) : (c • a).coeff = c • a.coeff := rfl

/-- The monomial `single x r` in `PartialMagmaAlgebra K M` supported at `x : M` with coefficient
`r : K`. -/
@[expose]
noncomputable def single (x : M) (r : K) : PartialMagmaAlgebra K M :=
  ofCoeff (Finsupp.single x r)

@[simp, grind =]
theorem coeff_single (x : M) (r : K) :
    (single x r : PartialMagmaAlgebra K M).coeff = Finsupp.single x r := rfl

@[simp]
theorem ofCoeff_single (x : M) (r : K) :
    ofCoeff (K := K) (M := M) (Finsupp.single x r) = single x r := rfl

@[simp, grind =]
theorem single_zero (x : M) : (single x 0 : PartialMagmaAlgebra K M) = 0 := by ext; simp

@[simp]
theorem single_add (x : M) (r₁ r₂ : K) :
    (single x (r₁ + r₂) : PartialMagmaAlgebra K M) = single x r₁ + single x r₂ := by ext; simp

@[simp]
theorem single_neg (x : M) (r : K) :
    (single x (-r) : PartialMagmaAlgebra K M) = -single x r := by ext; simp

@[simp]
theorem single_sub (x : M) (r₁ r₂ : K) :
    (single x (r₁ - r₂) : PartialMagmaAlgebra K M) = single x r₁ - single x r₂ := by ext; simp

@[simp, grind =]
theorem smul_single (c : K) (x : M) (r : K) :
    c • (single x r : PartialMagmaAlgebra K M) = single x (c * r) := by ext; simp

@[simp]
theorem single_eq_zero {x : M} {r : K} :
    (single x r : PartialMagmaAlgebra K M) = 0 ↔ r = 0 := by simp [← coeff_inj]

theorem single_ne_zero {x : M} {r : K} :
    (single x r : PartialMagmaAlgebra K M) ≠ 0 ↔ r ≠ 0 := single_eq_zero.not

theorem single_inj {x₁ x₂ : M} {r₁ r₂ : K} :
    (single x₁ r₁ : PartialMagmaAlgebra K M) = single x₂ r₂ ↔
      x₁ = x₂ ∧ r₁ = r₂ ∨ r₁ = 0 ∧ r₂ = 0 := by
  simp [← coeff_inj, Finsupp.single_eq_single_iff]

theorem single_left_inj {x₁ x₂ : M} {r : K} (hr : r ≠ 0) :
    (single x₁ r : PartialMagmaAlgebra K M) = single x₂ r ↔ x₁ = x₂ := by simp [single_inj, hr]

@[simp]
theorem single_right_inj {x : M} {r₁ r₂ : K} :
    (single x r₁ : PartialMagmaAlgebra K M) = single x r₂ ↔ r₁ = r₂ := by
  simp +contextual [single_inj]

theorem single_left_injective {r : K} (hr : r ≠ 0) :
    Function.Injective fun x : M ↦ (single x r : PartialMagmaAlgebra K M) :=
  fun _ _ ↦ (single_left_inj hr).1

theorem single_right_injective (x : M) :
    Function.Injective (single x : K → PartialMagmaAlgebra K M) :=
  fun _ _ ↦ single_right_inj.1

@[simp]
theorem sum_coeff_single (a : PartialMagmaAlgebra K M) : a.coeff.sum single = a := by ext; simp

/-- Linear induction principle on `PartialMagmaAlgebra K M`. -/
theorem induction_linear {motive : PartialMagmaAlgebra K M → Prop} (a : PartialMagmaAlgebra K M)
    (zero : motive 0) (add : ∀ x y : PartialMagmaAlgebra K M, motive x → motive y → motive (x + y))
    (single_mem : ∀ (x : M) (r : K), motive (single x r)) : motive a :=
  Finsupp.induction_linear (motive := fun f ↦ motive (ofCoeff f)) a.coeff zero
    (fun f g hf hg ↦ add (ofCoeff f) (ofCoeff g) hf hg)
    (fun x r ↦ single_mem x r)

variable (K M) in
/-- `PartialMagmaAlgebra.single x` as a `K`-linear map `K →ₗ[K] PartialMagmaAlgebra K M`. -/
@[expose]
noncomputable def lsingle (x : M) : K →ₗ[K] PartialMagmaAlgebra K M :=
  (coeffLinearEquiv K M).symm.toLinearMap.comp (Finsupp.lsingle x)

@[simp]
theorem lsingle_apply (x : M) (r : K) : lsingle K M x r = single x r := rfl

/-- Two `K`-linear maps from `PartialMagmaAlgebra K M` agree if they agree on every `lsingle`. -/
theorem lhom_ext' {N : Type*} [AddCommMonoid N] [Module K N]
    ⦃f g : PartialMagmaAlgebra K M →ₗ[K] N⦄
    (h : ∀ x : M, f.comp (lsingle K M x) = g.comp (lsingle K M x)) : f = g := by
  apply LinearMap.ext
  intro a
  induction a using induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single_mem x r => exact LinearMap.congr_fun (h x) r

/-- Two `K`-linear maps from `PartialMagmaAlgebra K M` agree if they agree on all monomials. -/
theorem lhom_ext {N : Type*} [AddCommMonoid N] [Module K N]
    ⦃f g : PartialMagmaAlgebra K M →ₗ[K] N⦄
    (h : ∀ (x : M) (r : K), f (single x r) = g (single x r)) : f = g :=
  lhom_ext' fun x ↦ LinearMap.ext (h x)

variable (K M) in
/-- The canonical `K`-basis of `PartialMagmaAlgebra K M` indexed by `M`. -/
@[expose]
noncomputable def basis : Module.Basis M K (PartialMagmaAlgebra K M) where
  repr := coeffLinearEquiv K M

@[simp, grind =]
theorem basis_apply (x : M) : basis K M x = single x 1 := rfl

/-- Every canonical basis vector is nonzero when `K` is nontrivial. -/
theorem basis_ne_zero [Nontrivial K] (x : M) : basis K M x ≠ 0 := by simp [basis_apply]

variable (K M) in
/-- The range of the canonical `K`-basis in `PartialMagmaAlgebra K M`. -/
noncomputable def basisRange : Set (PartialMagmaAlgebra K M) :=
  Set.range (basis K M)

/-- Definitional unfolding of `PartialMagmaAlgebra.basisRange`. -/
theorem basisRange_def : basisRange K M = Set.range (basis K M) := by rfl

@[simp, grind =]
theorem mem_basisRange (a : PartialMagmaAlgebra K M) :
    a ∈ basisRange K M ↔ ∃ x : M, basis K M x = a :=
  Set.mem_range

end ModuleAPI

/-! ### 2. Bilinear partial magma multiplication and bridge to `MonoidAlgebra` -/

section MulAPI

variable {K : Type u} {M : PartialMagma.{v}} [CommRing K]

/-- Bilinear multiplication on `PartialMagmaAlgebra K M` induced by `M.op`, sending
`(single x r₁, single y r₂)` to `single z (r₁ * r₂)` when `z ∈ M.op (x, y)` and `0` when
`M.op (x, y)` is undefined. -/
@[expose]
noncomputable def mul' (a b : PartialMagmaAlgebra K M) : PartialMagmaAlgebra K M := by
  classical
  exact a.coeff.sum fun x r₁ ↦ b.coeff.sum fun y r₂ ↦
    if h : (M.op (x, y)).Dom then single ((M.op (x, y)).get h) (r₁ * r₂) else 0

/-- Multiplication instance on `PartialMagmaAlgebra K M`. -/
noncomputable instance instMul : Mul (PartialMagmaAlgebra K M) where
  mul := mul'

/-- Definitional formula for multiplication in `PartialMagmaAlgebra K M`. -/
theorem mul_def (a b : PartialMagmaAlgebra K M) :
    a * b = by
      classical
      exact a.coeff.sum fun x r₁ ↦ b.coeff.sum fun y r₂ ↦
        if h : (M.op (x, y)).Dom then single ((M.op (x, y)).get h) (r₁ * r₂) else 0 :=
  rfl

/-- `PartialMagmaAlgebra K M` is a non-unital, non-associative ring. -/
noncomputable instance instNonUnitalNonAssocRing :
    NonUnitalNonAssocRing (PartialMagmaAlgebra K M) where
  left_distrib a b c := by
    classical
    rw [mul_def, mul_def, mul_def, coeff_add, ← Finsupp.sum_add]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    dsimp only
    rw [Finsupp.sum_add_index']
    · intro y; split_ifs <;> simp
    · intro y r₂ r₃; split_ifs <;> simp [mul_add]
  right_distrib a b c := by
    classical
    rw [mul_def, mul_def, mul_def, coeff_add, Finsupp.sum_add_index']
    · intro x
      refine Finset.sum_eq_zero fun y _ ↦ ?_
      dsimp only
      split_ifs <;> simp
    · intro x r₁ r₂
      rw [← Finsupp.sum_add]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      dsimp only
      split_ifs <;> simp [add_mul]
  zero_mul a := by classical rw [mul_def]; simp
  mul_zero a := by classical rw [mul_def]; simp

/-- Left `K`-scalar compatibility `(c • a) * b = c • (a * b)` in `PartialMagmaAlgebra K M`. -/
noncomputable instance instIsScalarTower :
    IsScalarTower K (PartialMagmaAlgebra K M) (PartialMagmaAlgebra K M) where
  smul_assoc c a b := by
    classical
    change (c • a) * b = c • (a * b)
    rw [mul_def, mul_def, coeff_smul, Finsupp.sum_smul_index', Finsupp.smul_sum]
    · refine Finset.sum_congr rfl fun x _ ↦ ?_
      dsimp only
      rw [Finsupp.smul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      dsimp only
      split_ifs <;> simp [smul_eq_mul, mul_assoc]
    · intro x
      refine Finset.sum_eq_zero fun y _ ↦ ?_
      dsimp only
      split_ifs <;> simp

/-- Right `K`-scalar compatibility `c • (a * b) = a * (c • b)` in `PartialMagmaAlgebra K M`. -/
noncomputable instance instSMulCommClass :
    SMulCommClass K (PartialMagmaAlgebra K M) (PartialMagmaAlgebra K M) where
  smul_comm c a b := by
    classical
    change c • (a * b) = a * (c • b)
    rw [mul_def, mul_def, coeff_smul, Finsupp.smul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    dsimp only
    rw [Finsupp.sum_smul_index', Finsupp.smul_sum]
    · refine Finset.sum_congr rfl fun y _ ↦ ?_
      dsimp only
      split_ifs <;> simp [smul_eq_mul, mul_left_comm]
    · intro y
      split_ifs <;> simp

/-- Product of two monomials `single x r₁` and `single y r₂` in `PartialMagmaAlgebra K M`. -/
@[simp, grind =]
theorem single_mul_single (x y : M) (r₁ r₂ : K) :
    (single x r₁ : PartialMagmaAlgebra K M) * single y r₂ =
      by
        classical
        exact if h : (M.op (x, y)).Dom then single ((M.op (x, y)).get h) (r₁ * r₂) else 0 := by
  classical
  rw [mul_def, coeff_single, Finsupp.sum_single_index]
  · rw [coeff_single, Finsupp.sum_single_index]
    split_ifs <;> simp
  · simp

/-- Product of monomials when `z ∈ M.op (x, y)`. -/
theorem single_mul_single_of_mem {x y z : M} (h : z ∈ M.op (x, y)) (r₁ r₂ : K) :
    (single x r₁ : PartialMagmaAlgebra K M) * single y r₂ = single z (r₁ * r₂) := by
  have hdom : (M.op (x, y)).Dom := Part.dom_iff_mem.mpr ⟨z, h⟩
  rw [single_mul_single, dite_eq_left hdom, Part.get_eq_of_mem h hdom]

/-- Product of monomials when `(M.op (x, y)).Dom` holds. -/
theorem single_mul_single_of_dom {x y : M} (h : (M.op (x, y)).Dom) (r₁ r₂ : K) :
    (single x r₁ : PartialMagmaAlgebra K M) * single y r₂ =
      single ((M.op (x, y)).get h) (r₁ * r₂) :=
  single_mul_single_of_mem (Part.get_mem h) r₁ r₂

/-- Product of monomials vanishes when `M.op (x, y)` is undefined. -/
theorem single_mul_single_of_not_dom {x y : M} (h : ¬ (M.op (x, y)).Dom) (r₁ r₂ : K) :
    (single x r₁ : PartialMagmaAlgebra K M) * single y r₂ = 0 := by
  rw [single_mul_single, dite_eq_right h]

variable (K) in
/-- On canonical basis vectors of `PartialMagmaAlgebra K M`, `basis K M x * basis K M y` equals
`basis K M z` whenever `z ∈ M.op (x, y)`. -/
theorem basis_mul_basis_of_mem {x y z : M} (h : z ∈ M.op (x, y)) :
    basis K M x * basis K M y = basis K M z := by
  rw [basis_apply, basis_apply, basis_apply, single_mul_single_of_mem h, one_mul]

variable (K) in
/-- On canonical basis vectors of `PartialMagmaAlgebra K M`, `basis K M x * basis K M y = 0`
whenever `M.op (x, y)` is undefined. -/
theorem basis_mul_basis_of_not_dom {x y : M} (h : ¬ (M.op (x, y)).Dom) :
    basis K M x * basis K M y = 0 := by
  rw [basis_apply, basis_apply, single_mul_single_of_not_dom h]

end MulAPI

section MonoidAlgebraBridge

/-- Canonical non-unital `K`-algebra equivalence between `PartialMagmaAlgebra K (ofTotal X)` and
Mathlib's `MonoidAlgebra K X` for any type `X` with `[Mul X]`. -/
noncomputable def toMonoidAlgebraEquiv (K : Type u) (X : Type v) [CommRing K] [Mul X] :
    PartialMagmaAlgebra K (PartialMagma.ofTotal X) ≃ₙₐ[K] MonoidAlgebra K X where
  toFun a := MonoidAlgebra.ofCoeff a.coeff
  invFun b := ofCoeff b.coeff
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_mul' a b := by
    classical
    change MonoidAlgebra.ofCoeff (a * b).coeff =
      MonoidAlgebra.ofCoeff a.coeff * MonoidAlgebra.ofCoeff b.coeff
    rw [mul_def, MonoidAlgebra.mul_def, coeff_finsuppSum, MonoidAlgebra.ofCoeff_finsuppSum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    dsimp only
    rw [coeff_finsuppSum, MonoidAlgebra.ofCoeff_finsuppSum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    dsimp only
    have hmem : x * y ∈ (PartialMagma.ofTotal X).op (x, y) :=
      (PartialMagma.mem_op_ofTotal X x y (x * y)).mpr rfl
    have hdom : ((PartialMagma.ofTotal X).op (x, y)).Dom := Part.dom_iff_mem.mpr ⟨x * y, hmem⟩
    rw [dite_eq_left hdom, Part.get_eq_of_mem hmem hdom, coeff_single, MonoidAlgebra.ofCoeff_single]

@[simp]
theorem toMonoidAlgebraEquiv_apply {K : Type u} {X : Type v} [CommRing K] [Mul X]
    (a : PartialMagmaAlgebra K (PartialMagma.ofTotal X)) :
    toMonoidAlgebraEquiv K X a = MonoidAlgebra.ofCoeff a.coeff := by rfl

@[simp]
theorem toMonoidAlgebraEquiv_symm_apply {K : Type u} {X : Type v} [CommRing K] [Mul X]
    (b : MonoidAlgebra K X) :
    (toMonoidAlgebraEquiv K X).symm b = ofCoeff b.coeff := by rfl

@[grind =]
theorem toMonoidAlgebraEquiv_single {K : Type u} {X : Type v} [CommRing K] [Mul X]
    (x : X) (r : K) :
    toMonoidAlgebraEquiv K X (single x r) = MonoidAlgebra.single x r := by rfl

@[grind =]
theorem toMonoidAlgebraEquiv_symm_single {K : Type u} {X : Type v} [CommRing K] [Mul X]
    (x : X) (r : K) :
    (toMonoidAlgebraEquiv K X).symm (MonoidAlgebra.single x r) = single x r := by rfl

end MonoidAlgebraBridge

/-! ### 3. Associativity characterization for `PartialMagmaAlgebra` -/

section Associativity

private noncomputable def partSingle (K : Type u) {M : PartialMagma.{v}} [CommRing K]
    (p : Part M) : PartialMagmaAlgebra K M := by
  classical
  exact if h : p.Dom then single (p.get h) (1 : K) else 0

private lemma partSingle_of_mem {K : Type u} {M : PartialMagma.{v}} [CommRing K]
    {p : Part M} {w : M} (hw : w ∈ p) :
    partSingle K p = single w (1 : K) := by
  have hdom : p.Dom := Part.dom_iff_mem.mpr ⟨w, hw⟩
  rw [partSingle, dite_eq_left hdom, Part.get_eq_of_mem hw hdom]

private lemma partSingle_of_not_dom {K : Type u} {M : PartialMagma.{v}} [CommRing K]
    {p : Part M} (h : ¬ p.Dom) :
    partSingle K p = (0 : PartialMagmaAlgebra K M) := by
  rw [partSingle, dite_eq_right h]

private lemma partSingle_ne_zero_iff {K : Type u} {M : PartialMagma.{v}} [CommRing K]
    [Nontrivial K] (p : Part M) :
    partSingle K p ≠ 0 ↔ p.Dom := by
  by_cases h : p.Dom
  · rw [partSingle_of_mem (Part.get_mem h)]
    exact iff_of_true (single_ne_zero.mpr one_ne_zero) h
  · rw [partSingle_of_not_dom h]
    exact iff_of_false (not_not.mpr rfl) h

private lemma partSingle_eq_partSingle_iff {K : Type u} {M : PartialMagma.{v}} [CommRing K]
    [Nontrivial K] (p q : Part M) :
    partSingle K p = partSingle K q ↔ p = q := by
  constructor
  · intro heq
    ext w
    constructor
    · intro hw
      have hne : partSingle K q ≠ 0 := by
        rw [← heq, partSingle_ne_zero_iff]
        exact Part.dom_iff_mem.mpr ⟨w, hw⟩
      have hq : q.Dom := (partSingle_ne_zero_iff q).mp hne
      rw [partSingle_of_mem hw, partSingle_of_mem (Part.get_mem hq)] at heq
      have hw' : w = q.get hq := (single_left_inj (K := K) one_ne_zero).mp heq
      exact hw' ▸ Part.get_mem hq
    · intro hw
      have hne : partSingle K p ≠ 0 := by
        rw [heq, partSingle_ne_zero_iff]
        exact Part.dom_iff_mem.mpr ⟨w, hw⟩
      have hp : p.Dom := (partSingle_ne_zero_iff p).mp hne
      rw [partSingle_of_mem (Part.get_mem hp), partSingle_of_mem hw] at heq
      have hw' : p.get hp = w := (single_left_inj (K := K) one_ne_zero).mp heq
      exact hw' ▸ Part.get_mem hp
  · rintro rfl
    rfl

private lemma partSingle_mul_partSingle {K : Type u} {M : PartialMagma.{v}} [CommRing K]
    (p q : Part M) :
    partSingle K p * partSingle K q =
      partSingle K (p.bind fun u ↦ q.bind fun v ↦ M.op (u, v)) := by
  by_cases hp : p.Dom
  · by_cases hq : q.Dom
    · have hbind : (p.bind fun u ↦ q.bind fun v ↦ M.op (u, v)) = M.op (p.get hp, q.get hq) := by
        conv_lhs => rw [← Part.some_get hp, Part.bind_some, ← Part.some_get hq, Part.bind_some]
      rw [partSingle_of_mem (Part.get_mem hp), partSingle_of_mem (Part.get_mem hq), hbind]
      by_cases hop : (M.op (p.get hp, q.get hq)).Dom
      · rw [single_mul_single_of_dom hop, one_mul, partSingle_of_mem (Part.get_mem hop)]
      · rw [single_mul_single_of_not_dom hop, partSingle_of_not_dom hop]
    · have hnb : ¬ (p.bind fun u ↦ q.bind fun v ↦ M.op (u, v)).Dom := by
        intro hdom
        obtain ⟨z, hz⟩ := Part.dom_iff_mem.mp hdom
        obtain ⟨u, _, hzu⟩ := Part.mem_bind_iff.mp hz
        obtain ⟨v, hv, _⟩ := Part.mem_bind_iff.mp hzu
        exact hq (Part.dom_iff_mem.mpr ⟨v, hv⟩)
      rw [partSingle_of_not_dom hq, mul_zero, partSingle_of_not_dom hnb]
  · have hnb : ¬ (p.bind fun u ↦ q.bind fun v ↦ M.op (u, v)).Dom := by
      intro hdom
      obtain ⟨z, hz⟩ := Part.dom_iff_mem.mp hdom
      obtain ⟨u, hu, _⟩ := Part.mem_bind_iff.mp hz
      exact hp (Part.dom_iff_mem.mpr ⟨u, hu⟩)
    rw [partSingle_of_not_dom hp, zero_mul, partSingle_of_not_dom hnb]

private lemma basis_mul_basis_eq {K : Type u} {M : PartialMagma.{v}} [CommRing K] (x y : M) :
    basis K M x * basis K M y = partSingle K (M.op (x, y)) := by
  simpa [basis_apply, ← partSingle_of_mem (Part.mem_some x),
    ← partSingle_of_mem (Part.mem_some y)] using
    partSingle_mul_partSingle (K := K) (Part.some x) (Part.some y)

private lemma basis_tripleLeft_eq {K : Type u} {M : PartialMagma.{v}} [CommRing K] (x y z : M) :
    basis K M x * (basis K M y * basis K M z) = partSingle K (M.tripleLeft (x, y, z)) := by
  have hx : basis K M x = partSingle K (Part.some x) := by
    rw [basis_apply, partSingle_of_mem (Part.mem_some x)]
  rw [hx, basis_mul_basis_eq, partSingle_mul_partSingle]
  congr 1
  ext w
  rw [Part.mem_bind_iff, PartialMagma.mem_tripleLeft]
  constructor
  · rintro ⟨x', hx', hw⟩
    rw [Part.mem_some_iff] at hx'
    subst hx'
    exact Part.mem_bind_iff.mp hw
  · intro hw
    exact ⟨x, Part.mem_some x, Part.mem_bind_iff.mpr hw⟩

private lemma basis_tripleRight_eq {K : Type u} {M : PartialMagma.{v}} [CommRing K] (x y z : M) :
    (basis K M x * basis K M y) * basis K M z = partSingle K (M.tripleRight (x, y, z)) := by
  have hz : basis K M z = partSingle K (Part.some z) := by
    rw [basis_apply, partSingle_of_mem (Part.mem_some z)]
  rw [basis_mul_basis_eq, hz, partSingle_mul_partSingle]
  congr 1
  ext w
  rw [Part.mem_bind_iff, PartialMagma.mem_tripleRight]
  constructor
  · rintro ⟨v, hv, hw⟩
    obtain ⟨z', hz', hw'⟩ := Part.mem_bind_iff.mp hw
    rw [Part.mem_some_iff] at hz'
    subst hz'
    exact ⟨v, hv, hw'⟩
  · rintro ⟨v, hv, hw⟩
    exact ⟨v, hv, Part.mem_bind_iff.mpr ⟨z, Part.mem_some z, hw⟩⟩

/-- Multiplication in `PartialMagmaAlgebra K M` is associative if and only if it is associative on
all triples of canonical basis elements `basis K M`. -/
theorem isAssociative_iff_basis {K : Type u} {M : PartialMagma.{v}} [CommRing K] :
    (∀ a b c : PartialMagmaAlgebra K M, a * (b * c) = (a * b) * c) ↔
      ∀ x y z : M,
        basis K M x * (basis K M y * basis K M z) =
          (basis K M x * basis K M y) * basis K M z := by
  refine ⟨fun h x y z ↦ h (basis K M x) (basis K M y) (basis K M z), fun h a b c ↦ ?_⟩
  induction a using induction_linear with
  | zero => simp
  | add a₁ a₂ ha₁ ha₂ => simp [add_mul, ha₁, ha₂]
  | single_mem x r₁ =>
    induction b using induction_linear with
    | zero => simp
    | add b₁ b₂ hb₁ hb₂ => simp [mul_add, add_mul, hb₁, hb₂]
    | single_mem y r₂ =>
      induction c using induction_linear with
      | zero => simp
      | add c₁ c₂ hc₁ hc₂ => simp [mul_add, hc₁, hc₂]
      | single_mem z r₃ =>
        have hsingle : ∀ (w : M) (r : K),
            (single w r : PartialMagmaAlgebra K M) = r • basis K M w := by
          intro w r
          rw [basis_apply, smul_single, mul_one]
        rw [hsingle x r₁, hsingle y r₂, hsingle z r₃]
        simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
        rw [mul_assoc r₃ r₂ r₁, h x y z]

/-- Over any nontrivial commutative ring `K`, `PartialMagmaAlgebra K M` is associative if and only
if `M` is associative. -/
theorem isAssociative_iff {K : Type u} {M : PartialMagma.{v}} [CommRing K] [Nontrivial K] :
    (∀ a b c : PartialMagmaAlgebra K M, a * (b * c) = (a * b) * c) ↔ M.IsAssociative := by
  rw [isAssociative_iff_basis, PartialMagma.isAssociative_def]
  constructor
  · intro h
    ext ⟨x, y, z⟩ w
    have hxyz := h x y z
    rw [basis_tripleLeft_eq, basis_tripleRight_eq, partSingle_eq_partSingle_iff] at hxyz
    exact Part.ext_iff.mp hxyz w
  · intro h x y z
    rw [basis_tripleLeft_eq, basis_tripleRight_eq, partSingle_eq_partSingle_iff]
    exact congrFun h (x, y, z)

/-- Specialization to a total magma `[Mul X]`: over any nontrivial commutative ring `K`,
`PartialMagmaAlgebra K (PartialMagma.ofTotal X)` is associative if and only if `*` on `X` is
associative. -/
theorem isAssociative_ofTotal_iff {K : Type u} {X : Type v} [CommRing K] [Nontrivial K] [Mul X] :
    (∀ a b c : PartialMagmaAlgebra K (PartialMagma.ofTotal X), a * (b * c) = (a * b) * c) ↔
      ∀ x y z : X, x * (y * z) = x * y * z := by
  rw [isAssociative_iff, PartialMagma.isAssociative_ofTotal_iff]

end Associativity

/-! ### 4. Functoriality on partial magma isomorphisms -/

section Functoriality

variable {K : Type u} [CommRing K]

variable (K) in
/-- Functoriality of `PartialMagmaAlgebra` on partial magma isomorphisms: any
`e : PartialMagma.Equiv M N` induces a non-unital `K`-algebra equivalence
`PartialMagmaAlgebra K M ≃ₙₐ[K] PartialMagmaAlgebra K N`. -/
noncomputable def equivMapDomain {M N : PartialMagma.{v}} (e : PartialMagma.Equiv M N) :
    PartialMagmaAlgebra K M ≃ₙₐ[K] PartialMagmaAlgebra K N where
  toFun a := ofCoeff (Finsupp.mapDomain e a.coeff)
  invFun b := ofCoeff (Finsupp.mapDomain e.symm b.coeff)
  left_inv a := by
    ext z
    change (Finsupp.mapDomain e.symm (Finsupp.mapDomain e a.coeff)) z = a.coeff z
    rw [← Finsupp.mapDomain_comp]
    have hid : (⇑e.symm ∘ ⇑e) = id := funext e.symm_apply_apply
    rw [hid, Finsupp.mapDomain_id]
  right_inv b := by
    ext z
    change (Finsupp.mapDomain e (Finsupp.mapDomain e.symm b.coeff)) z = b.coeff z
    rw [← Finsupp.mapDomain_comp]
    have hid : (⇑e ∘ ⇑e.symm) = id := funext e.apply_symm_apply
    rw [hid, Finsupp.mapDomain_id]
  map_add' a b := by
    ext z
    simp [Finsupp.mapDomain_add]
  map_smul' c a := by
    ext z
    simp [Finsupp.mapDomain_smul]
  map_mul' a b := by
    induction a using induction_linear with
    | zero => simp
    | add a₁ a₂ ha₁ ha₂ =>
      change ofCoeff (Finsupp.mapDomain e ((a₁ + a₂) * b).coeff) =
        ofCoeff (Finsupp.mapDomain e (a₁ + a₂).coeff) * ofCoeff (Finsupp.mapDomain e b.coeff)
      rw [add_mul, coeff_add, Finsupp.mapDomain_add, ofCoeff_add, coeff_add,
        Finsupp.mapDomain_add, ofCoeff_add, add_mul]
      exact congrArg₂ (· + ·) ha₁ ha₂
    | single_mem x r₁ =>
      induction b using induction_linear with
      | zero => simp
      | add b₁ b₂ hb₁ hb₂ =>
        change ofCoeff (Finsupp.mapDomain e (single x r₁ * (b₁ + b₂)).coeff) =
          ofCoeff (Finsupp.mapDomain e (single x r₁).coeff) *
            ofCoeff (Finsupp.mapDomain e (b₁ + b₂).coeff)
        rw [mul_add, coeff_add, Finsupp.mapDomain_add, ofCoeff_add, coeff_add,
          Finsupp.mapDomain_add, ofCoeff_add, mul_add]
        exact congrArg₂ (· + ·) hb₁ hb₂
      | single_mem y r₂ =>
        change ofCoeff (Finsupp.mapDomain e (single x r₁ * single y r₂).coeff) =
          ofCoeff (Finsupp.mapDomain e (single x r₁).coeff) *
            ofCoeff (Finsupp.mapDomain e (single y r₂).coeff)
        rw [coeff_single, coeff_single, Finsupp.mapDomain_single, Finsupp.mapDomain_single,
          ofCoeff_single, ofCoeff_single]
        by_cases hm : (M.op (x, y)).Dom
        · have hmem : e ((M.op (x, y)).get hm) ∈ N.op (e x, e y) :=
            (e.mem_op_iff x y _).mpr (Part.get_mem hm)
          rw [single_mul_single_of_dom hm, single_mul_single_of_mem hmem, coeff_single,
            Finsupp.mapDomain_single, ofCoeff_single]
        · have hn : ¬ (N.op (e x, e y)).Dom := fun hdom ↦ hm ((e.dom_op_iff x y).mp hdom)
          rw [single_mul_single_of_not_dom hm, single_mul_single_of_not_dom hn, coeff_zero,
            Finsupp.mapDomain_zero, ofCoeff_zero]

@[simp]
theorem coeff_equivMapDomain {M N : PartialMagma.{v}} (e : PartialMagma.Equiv M N)
    (a : PartialMagmaAlgebra K M) :
    (equivMapDomain K e a).coeff = Finsupp.mapDomain e a.coeff := by rfl

@[simp, grind =]
theorem equivMapDomain_single {M N : PartialMagma.{v}} (e : PartialMagma.Equiv M N)
    (x : M) (r : K) :
    equivMapDomain K e (single x r) = single (e x) r := by ext z; simp

@[simp]
theorem equivMapDomain_refl (M : PartialMagma.{v}) :
    equivMapDomain K (PartialMagma.Equiv.refl M) = NonUnitalAlgEquiv.refl K _ := by
  ext a z
  change (Finsupp.mapDomain (PartialMagma.Equiv.refl M) a.coeff) z = a.coeff z
  have hid : (⇑(PartialMagma.Equiv.refl M) : M → M) = id := funext (PartialMagma.Equiv.refl_apply M)
  rw [hid, Finsupp.mapDomain_id]

@[simp]
theorem equivMapDomain_symm {M N : PartialMagma.{v}} (e : PartialMagma.Equiv M N) :
    (equivMapDomain K e).symm = equivMapDomain K e.symm := by rfl

@[simp]
theorem equivMapDomain_trans {M N P : PartialMagma.{v}} (e₁ : PartialMagma.Equiv M N)
    (e₂ : PartialMagma.Equiv N P) :
    (equivMapDomain K e₁).trans (equivMapDomain K e₂) = equivMapDomain K (e₁.trans e₂) := by
  ext a z
  change (Finsupp.mapDomain e₂ (Finsupp.mapDomain e₁ a.coeff)) z =
    (Finsupp.mapDomain (e₁.trans e₂) a.coeff) z
  rw [← Finsupp.mapDomain_comp]
  rfl

@[grind =]
theorem equivMapDomain_basis {M N : PartialMagma.{v}} (e : PartialMagma.Equiv M N) (x : M) :
    equivMapDomain K e (basis K M x) = basis K N (e x) :=
  equivMapDomain_single e x 1

end Functoriality

/-! ### 5. Sharpness over the zero ring and non-vacuous rational witnesses -/

section SharpnessAndWitnesses

/-- Over any subsingleton ring `K` (such as `PUnit`), `PartialMagmaAlgebra K M` is vacuously
associative for every partial magma `M`. -/
theorem subsingleton_mul_assoc {K : Type u} (M : PartialMagma.{v})
    [CommRing K] [Subsingleton K] (a b c : PartialMagmaAlgebra K M) :
    a * (b * c) = (a * b) * c :=
  Subsingleton.elim _ _

/-- Sharpness of `[Nontrivial K]` in `isAssociative_iff`: over the zero ring `PUnit`, there exists
a partial magma `M` that is neither partially associative nor associative, yet
`PartialMagmaAlgebra PUnit M` is associative. -/
theorem exists_zeroRing_associative_counterexample :
    ∃ M : PartialMagma.{0},
      (∀ a b c : PartialMagmaAlgebra PUnit M, a * (b * c) = (a * b) * c) ∧
      ¬ M.IsPartiallyAssociative ∧ ¬ M.IsAssociative := by
  let M : PartialMagma.{0} := PartialMagma.of Bool (fun p ↦ Part.some (p.1 || !p.2))
  have hnot_pa : ¬ M.IsPartiallyAssociative := by
    rw [PartialMagma.isPartiallyAssociative_iff]
    intro h
    have hft := h false true false true (by simp [M]) false (by simp [M])
      false (by simp [M]) true (by simp [M])
    cases hft
  exact ⟨M, subsingleton_mul_assoc M, hnot_pa, fun ha ↦ hnot_pa ha.isPartiallyAssociative⟩

-- Over `ℚ`, partial magma algebras witness both non-total associative partial magma algebras and
-- partially associative yet non-associative partial magma algebras.
example :
    (∃ M : PartialMagma.{0}, ¬ M.IsTotal ∧
      (∀ a b c : PartialMagmaAlgebra ℚ M, a * (b * c) = (a * b) * c)) ∧
    (∃ M : PartialMagma.{0}, M.IsPartiallyAssociative ∧
      ¬ (∀ a b c : PartialMagmaAlgebra ℚ M, a * (b * c) = (a * b) * c)) := by
  obtain ⟨M₁, hnt, hassoc⟩ := PartialMagma.exists_not_isTotal_isAssociative
  obtain ⟨M₂, hpa₂, hna₂⟩ := PartialMagma.not_isAssociative_of_isPartiallyAssociative
  exact ⟨⟨M₁, hnt, isAssociative_iff.mpr hassoc⟩,
    ⟨M₂, hpa₂, fun h ↦ hna₂ (isAssociative_iff.mp h)⟩⟩

end SharpnessAndWitnesses

end PartialMagmaAlgebra

end PaperLib
