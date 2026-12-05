module

public import PaperLib.Algebra.Octonion.CayleyDickson.Basic
public import PaperLib.Algebra.NonAssociative.Division
public import PaperLib.Algebra.NonAssociative.Structurable
public import PaperLib.Algebra.NonAssoc.PowerAssociative.Basic
public import PaperLib.Algebra.Octonion.ConwaySmith
public import Mathlib.Algebra.Regular.Defs

/-!
# Placed Cayley–Dickson Doublings and Quadratic Algebras

Parameterized Cayley–Dickson doublings $(A, \gamma)_p$ over nonassociative rings with involution
at general noncentral parameters `γ : A` under the left, middle, and right placement conventions
`p ∈ {left, middle, right}` (`PaperLib.CayleyDickson.Placed.DoublePlaced p A γ`), together with
quadratic algebras (`PaperLib.CayleyDickson.Placed.IsQuadratic`) and the scalar-parameter bridge
to `PaperLib.CayleyDickson.Double`:

1. **Quadratic algebras**: `PaperLib.CayleyDickson.Placed.IsStarOne`,
   `PaperLib.CayleyDickson.Placed.IsQuadratic`, and the implication from
   `PaperLib.StructurableAlgebra.IsScalarInvolution` to quadraticity.
2. **Placed doublings `(A, γ)_L / _M / _R`**: `PaperLib.CayleyDickson.Placed.Placement`,
   `PaperLib.CayleyDickson.Placed.DoublePlaced`, `PaperLib.CayleyDickson.Placed.Double`,
   `PaperLib.CayleyDickson.Placed.DoubleM`, `PaperLib.CayleyDickson.Placed.DoubleR`,
   `NonAssocRing` and module structures, embeddings `inl` and `inr`, equivalence when
   `γ ∈ NonAssocRing.assocCenter A`, bridge `ringEquivTauCetiDouble` to
   `PaperLib.CayleyDickson.Double`, failure of third-power-associativity and flexibility when
   `star γ ≠ γ`, and exact division-ring and nucleus characterizations over fields with involution.

## Main declarations

- `PaperLib.CayleyDickson.Placed.IsStarOne`, `PaperLib.CayleyDickson.Placed.IsQuadratic`,
  `PaperLib.CayleyDickson.Placed.IsQuadratic.of_isScalarInvolution`
- `PaperLib.CayleyDickson.Placed.Placement`, `PaperLib.CayleyDickson.Placed.DoublePlaced`,
  `PaperLib.CayleyDickson.Placed.Double`, `PaperLib.CayleyDickson.Placed.DoubleM`,
  `PaperLib.CayleyDickson.Placed.DoubleR`,
  `PaperLib.CayleyDickson.Placed.DoublePlaced.linearEquivConwaySmith`,
  `PaperLib.CayleyDickson.Placed.DoublePlaced.linearEquivProd`,
  `PaperLib.CayleyDickson.Placed.DoublePlaced.equivLeftOfMemAssocCenter`,
  `PaperLib.CayleyDickson.Placed.DoublePlaced.ringEquivTauCetiDouble`,
  `PaperLib.CayleyDickson.Placed.DoublePlaced.not_isThirdPowerAssociative`,
  `PaperLib.CayleyDickson.Placed.DoublePlaced.not_isFlexible`,
  `PaperLib.CayleyDickson.Placed.DoublePlaced.noZeroDivisors_of_star_ne`,
  `PaperLib.CayleyDickson.Placed.DoublePlaced.isDivisionRing_of_star_ne`,
  `PaperLib.CayleyDickson.Placed.DoublePlaced.nucleusRingEquiv`

## References

- B. N. Allison and J. R. Faulkner, *A Cayley--Dickson process for a class of structurable
  algebras*, Trans. Amer. Math. Soc. **283** (1984), 185--210.
  DOI: `10.1090/s0002-9947-1984-0735416-2`.
- R. Brown, *On generalized Cayley--Dickson algebras*, Pacific J. Math. **20** (1967),
  415--422. DOI: `10.2140/pjm.1967.20.415`.
- K. McCrimmon, *Nonassociative algebras with scalar involution*, Pacific J. Math. **116**
  (1985), 85--109. DOI: `10.2140/pjm.1985.116.85`.
- A. A. Albert, *Quadratic forms permitting composition*, Ann. of Math. **43** (1942),
  161--177. DOI: `10.2307/1968887`.
- T. A. Springer and F. D. Veldkamp, *Octonions, Jordan Algebras and Exceptional Groups*,
  Springer Monographs in Mathematics, Springer, 2000. DOI: `10.1007/978-3-662-12622-6`.
- M.-A. Knus, A. S. Merkurjev, M. Rost, and J.-P. Tignol, *The Book of Involutions*,
  Colloquium Publications **44**, American Mathematical Society, 1998.
  DOI: `10.1090/coll/044`.
- A. Polishchuk and L. Positselski, *Quadratic Algebras*, University Lecture Series **37**,
  American Mathematical Society, Providence, RI, 2005. DOI: `10.1090/ulect/037`.
-/

namespace PaperLib

public section

namespace CayleyDickson.Placed

/-! ### 1. Unital involutions and quadratic algebras -/

/-- Typeclass recording that `star (1 : A) = 1` without requiring `StarMul A`. -/
class IsStarOne (A : Type*) [One A] [Star A] : Prop where
  /-- The involution fixes the multiplicative identity `1`. -/
  star_one : star (1 : A) = 1

@[simp, grind =]
theorem star_one_eq {A : Type*} [One A] [Star A] [IsStarOne A] : star (1 : A) = 1 :=
  IsStarOne.star_one

instance (priority := 100) IsStarOne.of_starRing {A : Type*} [NonAssocSemiring A] [StarRing A] :
    IsStarOne A where
  star_one := _root_.star_one A

/-- A (possibly nonassociative) unital `K`-algebra `A` is *quadratic* if every `x : A` satisfies a
monic degree-two relation `x * x + α • x + β • 1 = 0` with `α, β : K`. -/
class IsQuadratic (K A : Type*) [CommRing K] [NonAssocRing A] [Module K A] : Prop where
  /-- Every element `x : A` satisfies `x * x + α • x + β • 1 = 0` for some `α, β : K`. -/
  sq_mem_span : ∀ x : A, ∃ α β : K, x * x + α • x + β • (1 : A) = 0

/-- Characterization of `PaperLib.CayleyDickson.Placed.IsQuadratic`. -/
theorem isQuadratic_iff (K A : Type*) [CommRing K] [NonAssocRing A] [Module K A] :
    IsQuadratic K A ↔ ∀ x : A, ∃ α β : K, x * x + α • x + β • (1 : A) = 0 :=
  ⟨fun h ↦ h.sq_mem_span, fun h ↦ ⟨h⟩⟩

/-- Every unital algebra equipped with a `PaperLib.StructurableAlgebra.IsScalarInvolution` is a
quadratic algebra. -/
instance (priority := 100) IsQuadratic.of_isScalarInvolution {K A : Type*} [CommRing K]
    [NonAssocRing A] [StarRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    [StructurableAlgebra.IsScalarInvolution K A] : IsQuadratic K A where
  sq_mem_span x := by
    obtain ⟨t, n, _, _, hquad⟩ :=
      StructurableAlgebra.IsScalarInvolution.exists_sq_sub_smul_add_smul_eq_zero (R := K) x
    refine ⟨-t, n, ?_⟩
    rw [neg_smul, ← sub_eq_add_neg]
    exact hquad

/-! ### 2. Placed Cayley–Dickson doublings `(A, γ)_L / _M / _R` -/

/-- Placement convention for the doubling parameter `γ` in a generalized Cayley–Dickson product. -/
inductive Placement : Type
  | left
  | middle
  | right
  deriving DecidableEq, Repr

/-- The `γ`-twisted term in the first coordinate of the Cayley–Dickson product under `p`. -/
@[expose] def placementTerm {A : Type*} [Mul A] (p : Placement) (γ x y : A) : A :=
  match p with
  | .left => γ * (x * y)
  | .middle => x * (γ * y)
  | .right => (x * y) * γ

@[simp, grind =]
theorem placementTerm_left {A : Type*} [Mul A] (γ x y : A) :
    placementTerm .left γ x y = γ * (x * y) := rfl

@[simp, grind =]
theorem placementTerm_middle {A : Type*} [Mul A] (γ x y : A) :
    placementTerm .middle γ x y = x * (γ * y) := rfl

@[simp, grind =]
theorem placementTerm_right {A : Type*} [Mul A] (γ x y : A) :
    placementTerm .right γ x y = (x * y) * γ := rfl

private lemma placementTerm_zero_left {A : Type*} [NonUnitalNonAssocRing A]
    (p : Placement) (γ y : A) : placementTerm p γ 0 y = 0 := by
  cases p <;> simp

private lemma placementTerm_zero_right {A : Type*} [NonUnitalNonAssocRing A]
    (p : Placement) (γ x : A) : placementTerm p γ x 0 = 0 := by
  cases p <;> simp

private lemma placementTerm_add_left {A : Type*} [NonUnitalNonAssocRing A]
    (p : Placement) (γ x₁ x₂ y : A) :
    placementTerm p γ (x₁ + x₂) y = placementTerm p γ x₁ y + placementTerm p γ x₂ y := by
  cases p <;> simp [add_mul, mul_add]

private lemma placementTerm_add_right {A : Type*} [NonUnitalNonAssocRing A]
    (p : Placement) (γ x y₁ y₂ : A) :
    placementTerm p γ x (y₁ + y₂) = placementTerm p γ x y₁ + placementTerm p γ x y₂ := by
  cases p <;> simp [add_mul, mul_add]

private lemma placementTerm_smul_left {R A : Type*} [AddMonoid A] [Monoid R] [Mul A]
    [DistribMulAction R A] [IsScalarTower R A A] [SMulCommClass R A A]
    (p : Placement) (γ : A) (r : R) (x y : A) :
    placementTerm p γ (r • x) y = r • placementTerm p γ x y := by
  cases p <;> simp [smul_mul_assoc, mul_smul_comm]

private lemma placementTerm_smul_right {R A : Type*} [AddMonoid A] [Monoid R] [Mul A]
    [DistribMulAction R A] [IsScalarTower R A A] [SMulCommClass R A A]
    (p : Placement) (γ : A) (r : R) (x y : A) :
    placementTerm p γ x (r • y) = r • placementTerm p γ x y := by
  cases p <;> simp [smul_mul_assoc, mul_smul_comm]

private lemma placementTerm_eq_left_of_mem_assocCenter {A : Type*} [NonUnitalNonAssocRing A]
    (p : Placement) {γ : A} (hγ : γ ∈ NonAssocRing.assocCenter A) (x y : A) :
    placementTerm p γ x y = γ * (x * y) := by
  have hnuc := (NonAssocRing.mem_assocCenter_iff.mp hγ).1
  have hcomm := (NonAssocRing.mem_assocCenter_iff.mp hγ).2
  have hl := NonAssocRing.mem_leftNucleus_iff_mul_assoc.mp (NonAssocRing.mem_nucleus_iff.mp hnuc).1
  have hm := NonAssocRing.mem_middleNucleus_iff_mul_assoc.mp
    (NonAssocRing.mem_nucleus_iff.mp hnuc).2.1
  cases p
  · rfl
  · rw [placementTerm_middle, ← hm x y, ← hcomm x, hl x y]
  · rw [placementTerm_right, hcomm (x * y)]

/-- The generalized Cayley–Dickson double `(A, γ)_p` of a ring with involution `A` at parameter
`γ : A` under placement convention `p : Placement`. -/
@[ext]
structure DoublePlaced (p : Placement) (A : Type*) (γ : A) where
  /-- First coordinate in `A`. -/
  fst : A
  /-- Second coordinate in `A`. -/
  snd : A

/-- Left-placed Cayley–Dickson double `(A, γ)_L`. -/
abbrev Double (A : Type*) (γ : A) : Type _ := DoublePlaced .left A γ

/-- Middle-placed Cayley–Dickson double `(A, γ)_M`. -/
abbrev DoubleM (A : Type*) (γ : A) : Type _ := DoublePlaced .middle A γ

/-- Right-placed Cayley–Dickson double `(A, γ)_R`. -/
abbrev DoubleR (A : Type*) (γ : A) : Type _ := DoublePlaced .right A γ

namespace DoublePlaced

section Additive

variable {R A : Type*} {p : Placement} {γ : A}

instance [Zero A] : Zero (DoublePlaced p A γ) := ⟨⟨0, 0⟩⟩

instance [Zero A] : Inhabited (DoublePlaced p A γ) := ⟨0⟩

instance [Zero A] [One A] : One (DoublePlaced p A γ) := ⟨⟨1, 0⟩⟩

instance [Add A] : Add (DoublePlaced p A γ) := ⟨fun x y ↦ ⟨x.fst + y.fst, x.snd + y.snd⟩⟩

instance [Neg A] : Neg (DoublePlaced p A γ) := ⟨fun x ↦ ⟨-x.fst, -x.snd⟩⟩

instance [Sub A] : Sub (DoublePlaced p A γ) := ⟨fun x y ↦ ⟨x.fst - y.fst, x.snd - y.snd⟩⟩

instance [SMul R A] : SMul R (DoublePlaced p A γ) := ⟨fun r x ↦ ⟨r • x.fst, r • x.snd⟩⟩

instance [Zero A] [NatCast A] : NatCast (DoublePlaced p A γ) := ⟨fun n ↦ ⟨n, 0⟩⟩

instance [Zero A] [IntCast A] : IntCast (DoublePlaced p A γ) := ⟨fun z ↦ ⟨z, 0⟩⟩

instance [Star A] [Neg A] : Star (DoublePlaced p A γ) := ⟨fun x ↦ ⟨star x.fst, -x.snd⟩⟩

@[simp, grind =] theorem zero_fst [Zero A] : (0 : DoublePlaced p A γ).fst = 0 := rfl

@[simp, grind =] theorem zero_snd [Zero A] : (0 : DoublePlaced p A γ).snd = 0 := rfl

@[simp, grind =] theorem one_fst [Zero A] [One A] : (1 : DoublePlaced p A γ).fst = 1 := rfl

@[simp, grind =] theorem one_snd [Zero A] [One A] : (1 : DoublePlaced p A γ).snd = 0 := rfl

@[simp, grind =] theorem add_fst [Add A] (x y : DoublePlaced p A γ) :
    (x + y).fst = x.fst + y.fst := rfl

@[simp, grind =] theorem add_snd [Add A] (x y : DoublePlaced p A γ) :
    (x + y).snd = x.snd + y.snd := rfl

@[simp, grind =] theorem neg_fst [Neg A] (x : DoublePlaced p A γ) : (-x).fst = -x.fst := rfl

@[simp, grind =] theorem neg_snd [Neg A] (x : DoublePlaced p A γ) : (-x).snd = -x.snd := rfl

@[simp, grind =] theorem sub_fst [Sub A] (x y : DoublePlaced p A γ) :
    (x - y).fst = x.fst - y.fst := rfl

@[simp, grind =] theorem sub_snd [Sub A] (x y : DoublePlaced p A γ) :
    (x - y).snd = x.snd - y.snd := rfl

@[simp, grind =] theorem smul_fst [SMul R A] (r : R) (x : DoublePlaced p A γ) :
    (r • x).fst = r • x.fst := rfl

@[simp, grind =] theorem smul_snd [SMul R A] (r : R) (x : DoublePlaced p A γ) :
    (r • x).snd = r • x.snd := rfl

@[simp, grind =] theorem natCast_fst [Zero A] [NatCast A] (n : ℕ) :
    (n : DoublePlaced p A γ).fst = n := rfl

@[simp, grind =] theorem natCast_snd [Zero A] [NatCast A] (n : ℕ) :
    (n : DoublePlaced p A γ).snd = 0 := rfl

@[simp, grind =] theorem intCast_fst [Zero A] [IntCast A] (z : ℤ) :
    (z : DoublePlaced p A γ).fst = z := rfl

@[simp, grind =] theorem intCast_snd [Zero A] [IntCast A] (z : ℤ) :
    (z : DoublePlaced p A γ).snd = 0 := rfl

@[simp, grind =] theorem star_fst [Star A] [Neg A] (x : DoublePlaced p A γ) :
    (star x).fst = star x.fst := rfl

@[simp, grind =] theorem star_snd [Star A] [Neg A] (x : DoublePlaced p A γ) :
    (star x).snd = -x.snd := rfl

instance [AddCommMonoid A] : AddCommMonoid (DoublePlaced p A γ) :=
  Function.Injective.addCommMonoid (fun x : DoublePlaced p A γ ↦ (x.fst, x.snd))
    (fun _ _ h ↦ DoublePlaced.ext (congrArg Prod.fst h) (congrArg Prod.snd h))
    rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance [AddCommGroup A] : AddCommGroup (DoublePlaced p A γ) :=
  Function.Injective.addCommGroup (fun x : DoublePlaced p A γ ↦ (x.fst, x.snd))
    (fun _ _ h ↦ DoublePlaced.ext (congrArg Prod.fst h) (congrArg Prod.snd h))
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance [Monoid R] [AddCommMonoid A] [DistribMulAction R A] :
    DistribMulAction R (DoublePlaced p A γ) :=
  Function.Injective.distribMulAction
    ⟨⟨fun x : DoublePlaced p A γ ↦ (x.fst, x.snd), rfl⟩, fun _ _ ↦ rfl⟩
    (fun _ _ h ↦ DoublePlaced.ext (congrArg Prod.fst h) (congrArg Prod.snd h)) fun _ _ ↦ rfl

instance [Semiring R] [AddCommMonoid A] [Module R A] : Module R (DoublePlaced p A γ) :=
  Function.Injective.module R
    ⟨⟨fun x : DoublePlaced p A γ ↦ (x.fst, x.snd), rfl⟩, fun _ _ ↦ rfl⟩
    (fun _ _ h ↦ DoublePlaced.ext (congrArg Prod.fst h) (congrArg Prod.snd h)) fun _ _ ↦ rfl

instance [AddCommGroupWithOne A] : AddCommGroupWithOne (DoublePlaced p A γ) where
  __ := (inferInstance : AddCommGroup (DoublePlaced p A γ))
  one := 1
  natCast_zero := by ext <;> simp
  natCast_succ n := by ext <;> simp
  intCast_ofNat n := by ext <;> simp
  intCast_negSucc n := by ext <;> simp [Int.cast_negSucc]

instance [Nontrivial A] : Nontrivial (DoublePlaced p A γ) := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne A
  exact ⟨⟨⟨a, a⟩, ⟨b, a⟩, fun h ↦ hab (congrArg fst h)⟩⟩

instance [AddCommGroup A] [StarAddMonoid A] : StarAddMonoid (DoublePlaced p A γ) where
  star_involutive x := by ext <;> simp
  star_add x y := by ext <;> simp [add_comm]

instance [One A] [AddGroup A] [Star A] [IsStarOne A] :
    IsStarOne (DoublePlaced p A γ) where
  star_one := DoublePlaced.ext star_one_eq neg_zero

instance [Monoid R] [AddCommGroup A] [Star A] [DistribMulAction R A]
    [StructurableAlgebra.IsLinearStar R A] :
    StructurableAlgebra.IsLinearStar R (DoublePlaced p A γ) where
  star_smul r x := by ext <;> simp

/-- Canonical `R`-linear coordinate equivalence `DoublePlaced p A γ ≃ₗ[R] PaperLib.ConwaySmith A`
identifying the underlying `A × A` `R`-module structure of the placed Cayley–Dickson double with
that of the Conway–Smith double (their multiplications are distinct: placed doubling at `(p, γ)`
versus the Conway–Smith modified doubling product). -/
@[expose] def linearEquivConwaySmith (p : Placement) (R A : Type*) (γ : A) [Semiring R]
    [AddCommMonoid A] [Module R A] : DoublePlaced p A γ ≃ₗ[R] ConwaySmith A where
  toFun x := ⟨x.fst, x.snd⟩
  invFun y := ⟨y.fst, y.snd⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =] theorem linearEquivConwaySmith_apply [Semiring R] [AddCommMonoid A] [Module R A]
    (x : DoublePlaced p A γ) : linearEquivConwaySmith p R A γ x = ⟨x.fst, x.snd⟩ := rfl

@[simp, grind =] theorem linearEquivConwaySmith_symm_apply [Semiring R] [AddCommMonoid A]
    [Module R A] (y : ConwaySmith A) :
    (linearEquivConwaySmith p R A γ).symm y = ⟨y.fst, y.snd⟩ := rfl

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
/-- Coordinate identification `DoublePlaced p A γ ≃ₗ[R] A × A`, factored onto
`PaperLib.ConwaySmith.linearEquivProd` via `linearEquivConwaySmith`. Note that `DoublePlaced p A γ`
and `PaperLib.ConwaySmith A` carry distinct multiplications and share only their underlying `A × A`
`R`-module coordinate structure. -/
abbrev linearEquivProd (p : Placement) (R A : Type*) (γ : A) [Semiring R] [AddCommMonoid A]
    [Module R A] : DoublePlaced p A γ ≃ₗ[R] A × A :=
  (linearEquivConwaySmith p R A γ).trans (ConwaySmith.linearEquivProd R A)

@[grind =] theorem linearEquivProd_apply [Semiring R] [AddCommMonoid A] [Module R A]
    (x : DoublePlaced p A γ) : linearEquivProd p R A γ x = (x.fst, x.snd) := rfl

@[grind =] theorem linearEquivProd_symm_apply [Semiring R] [AddCommMonoid A] [Module R A]
    (q : A × A) : (linearEquivProd p R A γ).symm q = ⟨q.1, q.2⟩ := rfl

instance [Semiring R] [AddCommMonoid A] [Module R A] [Module.Free R A] :
    Module.Free R (DoublePlaced p A γ) :=
  Module.Free.of_equiv (linearEquivConwaySmith p R A γ).symm

instance [Semiring R] [AddCommMonoid A] [Module R A] [Module.Finite R A] :
    Module.Finite R (DoublePlaced p A γ) :=
  Module.Finite.equiv (linearEquivConwaySmith p R A γ).symm

/-- Doubling doubles the `R`-rank of a free `R`-module. -/
theorem finrank_eq [Semiring R] [StrongRankCondition R] [AddCommMonoid A] [Module R A]
    [Module.Free R A] : Module.finrank R (DoublePlaced p A γ) = 2 * Module.finrank R A := by
  rw [(linearEquivConwaySmith p R A γ).finrank_eq, ConwaySmith.finrank_eq R A]

end Additive

section Ring

variable {R A : Type*} {p : Placement} {γ : A} [NonAssocRing A] [StarAddMonoid A]

/-- Multiplication on `DoublePlaced p A γ`:
`(a₁, a₂) * (b₁, b₂) = (a₁ * b₁ + placementTerm p γ (star b₂) a₂, a₂ * star b₁ + b₂ * a₁)`. -/
instance instMul : Mul (DoublePlaced p A γ) :=
  ⟨fun x y ↦
    ⟨x.fst * y.fst + placementTerm p γ (star y.snd) x.snd,
      x.snd * star y.fst + y.snd * x.fst⟩⟩

@[simp, grind =] theorem mul_fst (x y : DoublePlaced p A γ) :
    (x * y).fst = x.fst * y.fst + placementTerm p γ (star y.snd) x.snd := rfl

@[simp, grind =] theorem mul_snd (x y : DoublePlaced p A γ) :
    (x * y).snd = x.snd * star y.fst + y.snd * x.fst := rfl

instance instNonAssocRing [IsStarOne A] : NonAssocRing (DoublePlaced p A γ) where
  __ := (inferInstance : AddCommGroupWithOne (DoublePlaced p A γ))
  left_distrib x y z := by
    ext <;> simp [mul_add, add_mul, placementTerm_add_left] <;> abel
  right_distrib x y z := by
    ext <;> simp [mul_add, add_mul, placementTerm_add_right] <;> abel
  zero_mul x := by ext <;> simp [placementTerm_zero_right]
  mul_zero x := by ext <;> simp [placementTerm_zero_left]
  one_mul x := by ext <;> simp [placementTerm_zero_right]
  mul_one x := by ext <;> simp [placementTerm_zero_left]

instance instIsScalarTower [Monoid R] [DistribMulAction R A]
    [SMulCommClass R A A] [IsScalarTower R A A] :
    IsScalarTower R (DoublePlaced p A γ) (DoublePlaced p A γ) where
  smul_assoc r x y := by
    ext <;> simp [smul_mul_assoc, mul_smul_comm, placementTerm_smul_right, smul_add]

instance instSMulCommClass [Monoid R] [DistribMulAction R A]
    [SMulCommClass R A A] [IsScalarTower R A A] [StructurableAlgebra.IsLinearStar R A] :
    SMulCommClass R (DoublePlaced p A γ) (DoublePlaced p A γ) where
  smul_comm r x y := by
    ext <;> simp [mul_smul_comm, smul_mul_assoc, placementTerm_smul_left, smul_add]

end Ring

section Embeddings

/-- Canonical unital ring embedding `a ↦ ⟨a, 0⟩` into `DoublePlaced p A γ`. -/
@[expose] def inl (p : Placement) (A : Type*) (γ : A) [NonAssocRing A] [StarAddMonoid A]
    [IsStarOne A] : A →+* DoublePlaced p A γ where
  toFun a := ⟨a, 0⟩
  map_one' := rfl
  map_mul' a b := by ext <;> simp [placementTerm_zero_left]
  map_zero' := rfl
  map_add' a b := by ext <;> simp

end Embeddings

section InlSimp

variable {R A : Type*} {p : Placement} {γ : A} [NonAssocRing A] [StarAddMonoid A] [IsStarOne A]

@[simp, grind =] theorem inl_fst (a : A) : (inl p A γ a).fst = a := rfl

@[simp, grind =] theorem inl_snd (a : A) : (inl p A γ a).snd = 0 := rfl

/-- Injectivity of `inl`. -/
theorem inl_injective : Function.Injective (inl p A γ) := fun _ _ h ↦ congrArg fst h

@[simp, grind =] theorem inl_inj {a b : A} : inl p A γ a = inl p A γ b ↔ a = b :=
  inl_injective.eq_iff

@[simp, grind =] theorem star_inl (a : A) : star (inl p A γ a) = inl p A γ (star a) := by
  ext <;> simp

@[simp, grind =] theorem inl_smul [SMulZeroClass R A] (r : R) (a : A) :
    inl p A γ (r • a) = r • inl p A γ a := by ext <;> simp

end InlSimp

section InrDoubling

variable {R A : Type*} {p : Placement} {γ : A}

/-- Second-coordinate injection `a ↦ ⟨0, a⟩` into `DoublePlaced p A γ`. -/
@[expose] def inr (p : Placement) (A : Type*) (γ : A) [Zero A] (a : A) : DoublePlaced p A γ :=
  ⟨0, a⟩

@[simp, grind =] theorem inr_fst [Zero A] (a : A) : (inr p A γ a).fst = 0 := rfl

@[simp, grind =] theorem inr_snd [Zero A] (a : A) : (inr p A γ a).snd = a := rfl

@[simp, grind =] theorem inr_zero [Zero A] : inr p A γ (0 : A) = 0 := rfl

@[simp, grind =] theorem inr_add [AddZeroClass A] (a b : A) :
    inr p A γ (a + b) = inr p A γ a + inr p A γ b := by
  ext <;> simp

@[simp, grind =] theorem inr_neg [AddGroup A] (a : A) : inr p A γ (-a) = -inr p A γ a := by
  ext <;> simp

@[simp, grind =] theorem inr_smul [Zero A] [SMulZeroClass R A] (r : R) (a : A) :
    inr p A γ (r • a) = r • inr p A γ a := by ext <;> simp

@[simp, grind =] theorem star_inr [AddGroup A] [StarAddMonoid A] (a : A) :
    star (inr p A γ a) = -inr p A γ a := by ext <;> simp

/-- Injectivity of `inr`. -/
theorem inr_injective [Zero A] : Function.Injective (inr p A γ) := fun _ _ h ↦ congrArg snd h

@[simp, grind =] theorem inr_inj [Zero A] {a b : A} : inr p A γ a = inr p A γ b ↔ a = b :=
  inr_injective.eq_iff

/-- The doubling generator `⟨0, 1⟩` in `DoublePlaced p A γ`. -/
@[expose] def doublingUnit (p : Placement) (A : Type*) (γ : A) [Zero A] [One A] :
    DoublePlaced p A γ := ⟨0, 1⟩

@[simp, grind =] theorem doublingUnit_fst [Zero A] [One A] : (doublingUnit p A γ).fst = 0 := rfl

@[simp, grind =] theorem doublingUnit_snd [Zero A] [One A] : (doublingUnit p A γ).snd = 1 := rfl

end InrDoubling

section MultiplicationIdentities

variable {A : Type*} {p : Placement} {γ : A} [NonAssocRing A] [StarAddMonoid A]

@[simp, grind =] theorem doublingUnit_mul_self [IsStarOne A] :
    doublingUnit p A γ * doublingUnit p A γ = inl p A γ γ := by
  cases p <;> ext <;> simp

/-- Coordinate decomposition `x = inl x.fst + inr x.snd`. -/
theorem decomp_inl_inr [IsStarOne A] (x : DoublePlaced p A γ) :
    x = inl p A γ x.fst + inr p A γ x.snd := by
  ext <;> simp

/-- Graded multiplication `inl a * inr b = inr (b * a)`. -/
theorem inl_mul_inr [IsStarOne A] (a b : A) :
    inl p A γ a * inr p A γ b = inr p A γ (b * a) := by
  ext <;> simp [placementTerm_zero_right]

/-- Graded multiplication `inr b * inl a = inr (b * star a)`. -/
theorem inr_mul_inl [IsStarOne A] (b a : A) :
    inr p A γ b * inl p A γ a = inr p A γ (b * star a) := by
  ext <;> simp [placementTerm_zero_left]

/-- Graded multiplication `inr b * inr d = inl (placementTerm p γ (star d) b)`. -/
theorem inr_mul_inr [IsStarOne A] (b d : A) :
    inr p A γ b * inr p A γ d = inl p A γ (placementTerm p γ (star d) b) := by
  ext <;> simp

/-- When `γ` lies in the associative center of `A`, all three placement conventions `(L)`, `(M)`,
`(R)` yield the same ring structure. -/
@[expose] def equivLeftOfMemAssocCenter (hγ : γ ∈ NonAssocRing.assocCenter A) :
    DoublePlaced p A γ ≃+* Double A γ where
  toFun x := ⟨x.fst, x.snd⟩
  invFun x := ⟨x.fst, x.snd⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' x y := by
    ext <;> simp [placementTerm_eq_left_of_mem_assocCenter p hγ]
  map_add' _ _ := rfl

@[simp, grind =] theorem equivLeftOfMemAssocCenter_apply
    (hγ : γ ∈ NonAssocRing.assocCenter A) (x : DoublePlaced p A γ) :
    equivLeftOfMemAssocCenter hγ x = ⟨x.fst, x.snd⟩ := rfl

@[simp, grind =] theorem equivLeftOfMemAssocCenter_symm_apply {p : Placement}
    (hγ : γ ∈ NonAssocRing.assocCenter A) (x : Double A γ) :
    (equivLeftOfMemAssocCenter (p := p) hγ).symm x = ⟨x.fst, x.snd⟩ := rfl

end MultiplicationIdentities

section ScalarBridge

variable {R A : Type*} [CommRing R] [NonAssocRing A] [StarRing A]
  [Module R A] [IsScalarTower R A A] [SMulCommClass R A A]

/-- When the doubling parameter is a central scalar multiple `r • (1 : A)` with `r : R`,
`DoublePlaced p A (r • (1 : A))` is canonically ring-isomorphic to
`PaperLib.CayleyDickson.Double R A r`. -/
@[expose] def ringEquivTauCetiDouble (p : Placement) (r : R) :
    DoublePlaced p A (r • (1 : A)) ≃+* PaperLib.CayleyDickson.Double R A r where
  toFun x := ⟨x.fst, x.snd⟩
  invFun x := ⟨x.fst, x.snd⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' x y := by
    have hr : (r • (1 : A)) ∈ NonAssocRing.assocCenter A :=
      NonAssocRing.smul_mem_assocCenter r NonAssocRing.one_mem_assocCenter
    ext
    · simp [placementTerm_eq_left_of_mem_assocCenter p hr, smul_mul_assoc, one_mul]
    · simp [add_comm]
  map_add' _ _ := rfl

@[simp, grind =] theorem ringEquivTauCetiDouble_apply (p : Placement) (r : R)
    (x : DoublePlaced p A (r • (1 : A))) :
    ringEquivTauCetiDouble p r x = ⟨x.fst, x.snd⟩ := rfl

@[simp, grind =] theorem ringEquivTauCetiDouble_symm_apply (p : Placement) (r : R)
    (x : PaperLib.CayleyDickson.Double R A r) :
    (ringEquivTauCetiDouble p r).symm x = ⟨x.fst, x.snd⟩ := rfl

end ScalarBridge

section Obstructions

variable {A : Type*} {p : Placement} {γ : A}

/-- Anti-multiplicativity of `star` on `DoublePlaced p A γ` when `A` is a `StarRing` and
`γ ∈ NonAssocRing.assocCenter A` is fixed by `star`. -/
@[expose, instance_reducible]
def starRingOfMemAssocCenter [NonAssocRing A] [StarRing A]
    (hγ : γ ∈ NonAssocRing.assocCenter A) (hstar : star γ = γ) :
    StarRing (DoublePlaced p A γ) where
  __ := (inferInstance : StarAddMonoid (DoublePlaced p A γ))
  star_mul x y := by
    have hcomm := (NonAssocRing.mem_assocCenter_iff.mp hγ).2
    ext
    · simp only [star_fst, star_snd, mul_fst, star_add, star_mul,
        placementTerm_eq_left_of_mem_assocCenter p hγ, star_star, hstar, star_neg, neg_mul,
        mul_neg, neg_neg]
      rw [hcomm]
    · simp only [star_snd, star_fst, mul_snd, neg_add_rev, star_star, neg_mul, add_comm]

/-- Failure of third-power-associativity on `doublingUnit p A γ` whenever `star γ ≠ γ`. -/
theorem doublingUnit_mul_sq_ne_sq_mul_doublingUnit [NonAssocRing A] [StarAddMonoid A]
    [IsStarOne A] (hγ : star γ ≠ γ) :
    let u := doublingUnit p A γ
    (u * u) * u ≠ u * (u * u) := by
  intro u h
  have hsnd := congrArg snd h
  simp only [u, doublingUnit_mul_self, mul_snd, inl_fst, inl_snd, doublingUnit_fst,
    doublingUnit_snd, zero_mul, star_zero, one_mul, zero_add, add_zero] at hsnd
  exact hγ hsnd.symm

/-- Whenever `star γ ≠ γ`, `DoublePlaced p A γ` is not third-power-associative. -/
theorem not_isThirdPowerAssociative [NonAssocRing A] [StarAddMonoid A] [IsStarOne A]
    (hγ : star γ ≠ γ) : ¬ IsThirdPowerAssociative (DoublePlaced p A γ) :=
  fun h ↦ doublingUnit_mul_sq_ne_sq_mul_doublingUnit hγ (h.mul_self_assoc _)

/-- Whenever `star γ ≠ γ`, `DoublePlaced p A γ` is not flexible. -/
theorem not_isFlexible [NonAssocRing A] [StarAddMonoid A] [IsStarOne A] (hγ : star γ ≠ γ) :
    ¬ IsFlexible (DoublePlaced p A γ) :=
  fun h ↦ not_isThirdPowerAssociative hγ (@IsFlexible.toIsThirdPowerAssociative _ _ h)

/-- Whenever `star γ ≠ γ`, multiplication on `DoublePlaced p A γ` is not associative. -/
theorem not_associative [NonAssocRing A] [StarAddMonoid A] [IsStarOne A] (hγ : star γ ≠ γ) :
    ¬ Std.Associative ((· * ·) : DoublePlaced p A γ → DoublePlaced p A γ → DoublePlaced p A γ) :=
  fun h ↦ not_isFlexible hγ (@Semigroup.toIsFlexible _
    { (inferInstance : NonAssocRing (DoublePlaced p A γ)) with mul_assoc := h.assoc })

end Obstructions

section FieldAndNucleus

private lemma assocCenter_of_commRing {E : Type*} [CommRing E] {γ : E} :
    γ ∈ NonAssocRing.assocCenter E :=
  NonAssocRing.mem_assocCenter_iff.mpr
    ⟨NonAssocRing.mem_nucleus_iff.mpr
      ⟨NonAssocRing.mem_leftNucleus_iff.mpr fun _ _ ↦ by simp [associator_apply, mul_assoc],
       NonAssocRing.mem_middleNucleus_iff.mpr fun _ _ ↦ by simp [associator_apply, mul_assoc],
       NonAssocRing.mem_rightNucleus_iff.mpr fun _ _ ↦ by simp [associator_apply, mul_assoc]⟩,
      fun u ↦ mul_comm γ u⟩

/-- Over any field `E` with involution `star`, `DoublePlaced p E γ` has no zero divisors whenever
`star γ ≠ γ`. -/
theorem noZeroDivisors_of_star_ne {E : Type*} [Field E] [StarRing E] {p : Placement} {γ : E}
    (hγ : star γ ≠ γ) : NoZeroDivisors (DoublePlaced p E γ) where
  eq_zero_or_eq_zero_of_mul_eq_zero {x y} hxy := by
    by_contra hne
    push Not at hne
    obtain ⟨hx, hy⟩ := hne
    have h1 : x.fst * y.fst + γ * (star y.snd * x.snd) = 0 := by
      have hf := congrArg fst hxy
      simpa only [mul_fst, zero_fst, placementTerm_eq_left_of_mem_assocCenter p
        assocCenter_of_commRing] using hf
    have h2 : x.snd * star y.fst + y.snd * x.fst = 0 := by
      simpa only [mul_snd, zero_snd] using congrArg snd hxy
    by_cases hx2 : x.snd = 0
    · have hx1 : x.fst ≠ 0 := fun h0 ↦ hx (DoublePlaced.ext h0 hx2)
      rw [hx2, mul_zero, mul_zero, add_zero] at h1
      rw [hx2, zero_mul, zero_add] at h2
      exact hy (DoublePlaced.ext ((mul_eq_zero.mp h1).resolve_left hx1)
        ((mul_eq_zero.mp h2).resolve_right hx1))
    · by_cases hy2 : y.snd = 0
      · have hy1 : y.fst ≠ 0 := fun h0 ↦ hy (DoublePlaced.ext h0 hy2)
        have hsy1 : star y.fst ≠ 0 := star_ne_zero.mpr hy1
        rw [hy2, star_zero, zero_mul, mul_zero, add_zero] at h1
        rw [hy2, zero_mul, add_zero] at h2
        exact hx (DoublePlaced.ext ((mul_eq_zero.mp h1).resolve_right hy1)
          ((mul_eq_zero.mp h2).resolve_right hsy1))
      · have hnorm2 : y.snd * star y.snd ≠ 0 := mul_ne_zero hy2 (star_ne_zero.mpr hy2)
        have hmul_eq : γ * (y.snd * star y.snd) * x.snd = (y.fst * star y.fst) * x.snd := by
          have hy2x1 : y.snd * x.fst = -(x.snd * star y.fst) := eq_neg_of_add_eq_zero_right h2
          calc
            γ * (y.snd * star y.snd) * x.snd = y.snd * (γ * (star y.snd * x.snd)) := by ring
            _ = y.snd * (-(x.fst * y.fst)) := by rw [eq_neg_of_add_eq_zero_right h1]
            _ = -((y.snd * x.fst) * y.fst) := by ring
            _ = -(-(x.snd * star y.fst) * y.fst) := by rw [hy2x1]
            _ = (y.fst * star y.fst) * x.snd := by ring
        have hγ_norm : γ * (y.snd * star y.snd) = y.fst * star y.fst :=
          mul_right_cancel₀ hx2 hmul_eq
        have hstar_norm := congrArg star hγ_norm
        simp only [star_mul, star_star] at hstar_norm
        have hγ_star : star γ * (y.snd * star y.snd) = γ * (y.snd * star y.snd) := by
          calc
            star γ * (y.snd * star y.snd) = (y.snd * star y.snd) * star γ := by ring
            _ = y.fst * star y.fst := by rw [← hstar_norm]
            _ = γ * (y.snd * star y.snd) := hγ_norm.symm
        exact hγ (mul_right_cancel₀ hnorm2 hγ_star)

/-- Over any field `K`, if `E` is a finite-dimensional `K`-algebra that is a field with
`K`-linear involution `star`, then `DoublePlaced p E γ` is a nonassociative division ring whenever
`star γ ≠ γ`. -/
theorem isDivisionRing_of_star_ne {K E : Type*} [Field K] [Field E] [StarRing E] [Algebra K E]
    [FiniteDimensional K E] [StructurableAlgebra.IsLinearStar K E] {p : Placement} {γ : E}
    (hγ : star γ ≠ γ) : NonAssocRing.IsDivisionRing (DoublePlaced p E γ) := by
  have _ : NoZeroDivisors (DoublePlaced p E γ) := noZeroDivisors_of_star_ne hγ
  exact (NonAssocRing.isDivisionRing_iff_noZeroDivisors (F := K)
    (A := DoublePlaced p E γ)).mpr ‹_›

section Nucleus

variable {E : Type*} [CommRing E] [StarRing E] {p : Placement} {γ : E}

/-- Every element of the commutative base ring `E` embeds via `inl` into the total nucleus of
`DoublePlaced p E γ`. -/
theorem inl_mem_nucleus (a : E) : inl p E γ a ∈ NonAssocRing.nucleus (DoublePlaced p E γ) := by
  rw [NonAssocRing.mem_nucleus_iff, NonAssocRing.mem_leftNucleus_iff,
    NonAssocRing.mem_middleNucleus_iff, NonAssocRing.mem_rightNucleus_iff]
  refine ⟨fun x y ↦ ?_, fun x y ↦ ?_, fun x y ↦ ?_⟩ <;>
  · ext <;>
    · simp only [associator_apply, zero_fst, zero_snd, sub_fst, sub_snd, mul_fst, mul_snd,
        inl_fst, inl_snd, star_zero,
        placementTerm_eq_left_of_mem_assocCenter p assocCenter_of_commRing,
        mul_zero, zero_mul, add_zero, zero_add]
      try (simp only [star_mul, star_star])
      ring

private lemma mem_nucleus_iff_of_doublingUnit {S : Set (DoublePlaced p E γ)}
    (hmem : ∀ a : E, inl p E γ a ∈ S)
    (hsnd : ∀ x ∈ S, x.snd = 0) {x : DoublePlaced p E γ} : x ∈ S ↔ x.snd = 0 := by
  refine ⟨hsnd x, fun hx0 ↦ ?_⟩
  have hxeq : x = inl p E γ x.fst := DoublePlaced.ext rfl hx0
  rw [hxeq]
  exact hmem x.fst

/-- Characterization of the left nucleus of `DoublePlaced p E γ` when `γ - star γ` is regular. -/
theorem mem_leftNucleus_iff_snd_eq_zero (hreg : IsRegular (γ - star γ))
    {x : DoublePlaced p E γ} : x ∈ NonAssocRing.leftNucleus (DoublePlaced p E γ) ↔ x.snd = 0 := by
  refine mem_nucleus_iff_of_doublingUnit
    (fun a ↦ NonAssocRing.nucleus_le_leftNucleus (inl_mem_nucleus a)) (fun y hy ↦ ?_)
  have h := congrArg snd (NonAssocRing.mem_leftNucleus_iff.mp hy
    (doublingUnit p E γ) (doublingUnit p E γ))
  simp only [associator_apply, zero_snd, sub_snd, mul_snd, mul_fst, doublingUnit_fst,
    doublingUnit_snd, zero_mul, mul_zero, zero_add, add_zero, one_mul,
    placementTerm_eq_left_of_mem_assocCenter p assocCenter_of_commRing, mul_one,
    star_one, star_zero] at h
  have hmul : (γ - star γ) * y.snd = 0 := by
    calc (γ - star γ) * y.snd = γ * y.snd - y.snd * star γ := by ring
      _ = 0 := h
  exact hreg.left (by simpa only [mul_zero] using hmul)

/-- Characterization of the middle nucleus of `DoublePlaced p E γ` when `γ - star γ` is regular.
-/
theorem mem_middleNucleus_iff_snd_eq_zero (hreg : IsRegular (γ - star γ))
    {x : DoublePlaced p E γ} :
    x ∈ NonAssocRing.middleNucleus (DoublePlaced p E γ) ↔ x.snd = 0 := by
  refine mem_nucleus_iff_of_doublingUnit
    (fun a ↦ NonAssocRing.nucleus_le_middleNucleus (inl_mem_nucleus a)) (fun y hy ↦ ?_)
  have h := congrArg snd (NonAssocRing.mem_middleNucleus_iff.mp hy
    (doublingUnit p E γ) (doublingUnit p E γ))
  simp only [associator_apply, zero_snd, sub_snd, mul_snd, mul_fst, doublingUnit_fst,
    doublingUnit_snd, zero_mul, mul_zero, zero_add, add_zero, one_mul,
    placementTerm_eq_left_of_mem_assocCenter p assocCenter_of_commRing, mul_one,
    star_one, star_zero, star_mul] at h
  have hmul : (γ - star γ) * star y.snd = 0 := by
    calc (γ - star γ) * star y.snd = γ * star y.snd - star y.snd * star γ := by ring
      _ = 0 := h
  exact star_eq_zero.mp (hreg.left (by simpa only [mul_zero] using hmul))

/-- Characterization of the right nucleus of `DoublePlaced p E γ` when `γ - star γ` is regular. -/
theorem mem_rightNucleus_iff_snd_eq_zero (hreg : IsRegular (γ - star γ))
    {x : DoublePlaced p E γ} : x ∈ NonAssocRing.rightNucleus (DoublePlaced p E γ) ↔ x.snd = 0 := by
  refine mem_nucleus_iff_of_doublingUnit
    (fun a ↦ NonAssocRing.nucleus_le_rightNucleus (inl_mem_nucleus a)) (fun y hy ↦ ?_)
  have h := congrArg snd (NonAssocRing.mem_rightNucleus_iff.mp hy
    (doublingUnit p E γ) (doublingUnit p E γ))
  simp only [associator_apply, zero_snd, sub_snd, mul_snd, mul_fst, doublingUnit_fst,
    doublingUnit_snd, zero_mul, mul_zero, zero_add, add_zero, one_mul,
    placementTerm_eq_left_of_mem_assocCenter p assocCenter_of_commRing, mul_one,
    star_one, star_zero, star_mul, star_star] at h
  have hmul : (γ - star γ) * y.snd = 0 := by
    calc (γ - star γ) * y.snd = y.snd * γ - y.snd * star γ := by ring
      _ = 0 := h
  exact hreg.left (by simpa only [mul_zero] using hmul)

/-- Characterization of the total nucleus of `DoublePlaced p E γ` when `γ - star γ` is regular. -/
theorem mem_nucleus_iff_snd_eq_zero (hreg : IsRegular (γ - star γ)) {x : DoublePlaced p E γ} :
    x ∈ NonAssocRing.nucleus (DoublePlaced p E γ) ↔ x.snd = 0 := by
  rw [NonAssocRing.mem_nucleus_iff, mem_leftNucleus_iff_snd_eq_zero hreg,
    mem_middleNucleus_iff_snd_eq_zero hreg, mem_rightNucleus_iff_snd_eq_zero hreg, and_self,
    and_self]

/-- Canonical ring isomorphism identifying `NonAssocRing.nucleus (DoublePlaced p E γ)` with `E`
whenever `γ - star γ` is regular. -/
@[expose] def nucleusRingEquiv (hreg : IsRegular (γ - star γ)) :
    NonAssocRing.nucleus (DoublePlaced p E γ) ≃+* E where
  toFun x := x.1.fst
  invFun a := ⟨inl p E γ a, inl_mem_nucleus a⟩
  left_inv x := Subtype.ext <| DoublePlaced.ext rfl ((mem_nucleus_iff_snd_eq_zero hreg).mp x.2).symm
  right_inv _ := rfl
  map_mul' x y := by
    have hx := (mem_nucleus_iff_snd_eq_zero hreg).mp x.2
    have hy := (mem_nucleus_iff_snd_eq_zero hreg).mp y.2
    change (x.1 * y.1).fst = x.1.fst * y.1.fst
    simp [hx, hy, placementTerm_zero_right]
  map_add' _ _ := rfl

@[simp, grind =] theorem nucleusRingEquiv_apply (hreg : IsRegular (γ - star γ))
    (x : NonAssocRing.nucleus (DoublePlaced p E γ)) :
    (nucleusRingEquiv (p := p) hreg) x = x.1.fst := rfl

@[simp, grind =] theorem nucleusRingEquiv_symm_apply (hreg : IsRegular (γ - star γ)) (a : E) :
    ((nucleusRingEquiv (p := p) hreg).symm a : DoublePlaced p E γ) = inl p E γ a := rfl

/-- Over a commutative ring `K` with `[Algebra K E]`, canonical `K`-algebra isomorphism identifying
`NonAssocRing.nucleusSubalgebra K (DoublePlaced p E γ)` with `E` when `γ - star γ` is regular. -/
@[expose] def nucleusSubalgebraAlgEquiv (K : Type*) [CommRing K] [Algebra K E]
    [StructurableAlgebra.IsLinearStar K E] (hreg : IsRegular (γ - star γ)) :
    NonAssocRing.nucleusSubalgebra K (DoublePlaced p E γ) ≃ₐ[K] E where
  toFun x := x.1.fst
  invFun a := ⟨inl p E γ a, NonAssocRing.mem_nucleusSubalgebra_iff.mpr (inl_mem_nucleus a)⟩
  left_inv x := Subtype.ext <| DoublePlaced.ext rfl
    ((mem_nucleus_iff_snd_eq_zero hreg).mp
      (NonAssocRing.mem_nucleusSubalgebra_iff.mp x.2)).symm
  right_inv _ := rfl
  map_mul' x y := by
    have hx := (mem_nucleus_iff_snd_eq_zero hreg).mp
      (NonAssocRing.mem_nucleusSubalgebra_iff.mp x.2)
    have hy := (mem_nucleus_iff_snd_eq_zero hreg).mp
      (NonAssocRing.mem_nucleusSubalgebra_iff.mp y.2)
    change (x.1 * y.1).fst = x.1.fst * y.1.fst
    simp [hx, hy, placementTerm_zero_right]
  map_add' _ _ := rfl
  commutes' r := by
    change ((algebraMap K (NonAssocRing.nucleusSubalgebra K (DoublePlaced p E γ)) r :
      DoublePlaced p E γ).fst) = algebraMap K E r
    rw [NonAssocRing.coe_algebraMap_nucleusSubalgebra, smul_fst, one_fst,
      Algebra.algebraMap_eq_smul_one]

@[simp, grind =] theorem nucleusSubalgebraAlgEquiv_apply (K : Type*) [CommRing K] [Algebra K E]
    [StructurableAlgebra.IsLinearStar K E] (hreg : IsRegular (γ - star γ))
    (x : NonAssocRing.nucleusSubalgebra K (DoublePlaced p E γ)) :
    (nucleusSubalgebraAlgEquiv K (p := p) hreg) x = x.1.fst := rfl

end Nucleus

end FieldAndNucleus

end DoublePlaced

end CayleyDickson.Placed

end -- public section

end PaperLib
