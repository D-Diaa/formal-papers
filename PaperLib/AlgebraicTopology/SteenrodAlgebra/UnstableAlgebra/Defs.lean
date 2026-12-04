module

public import PaperLib.AlgebraicTopology.SteenrodAlgebra.ClassifyingCohomology
public import Mathlib.Algebra.DirectSum.Algebra
public import Mathlib.CategoryTheory.Category.Basic
public import Mathlib.FieldTheory.Finite.Basic

/-!
# Unstable Steenrod Algebras, Their Category, and Canonical Objects

Building on `PaperLib.AlgebraicTopology.SteenrodAlgebra.Defs` and
`PaperLib.AlgebraicTopology.SteenrodAlgebra.ClassifyingCohomology`, this module develops the
foundational algebraic and categorical definitions for unstable algebras over the mod-$p$ Steenrod
algebra:
1. The `Prop`-valued mixin `AlgebraicTopology.IsUnstableSteenrodAlgebra` extending
   `IsReducedPowerAlgebra` with graded commutativity, the bundled category
   `AlgebraicTopology.UnstableAlgebraCat` ($\mathcal{K}_p$) and its morphisms
   `AlgebraicTopology.UnstableAlgebraHom`, the automatic `DirectSum.GAlgebra (ZMod p)` instance,
   and the external direct-sum functor `AlgebraicTopology.UnstableAlgebraHom.toDirectSumAlgHom`.
2. Canonical `[Nontrivial]` objects in `UnstableAlgebraCat p` for every prime $p$: classifying-space
   cohomology `AlgebraicTopology.UnstableAlgebraCat.classifyingCohomology` and the degree-$0$
   ground algebra `AlgebraicTopology.groundUnstableAlgebra`.

## Main declarations

- `AlgebraicTopology.IsUnstableSteenrodAlgebra`, `AlgebraicTopology.UnstableAlgebraCat`,
  `AlgebraicTopology.UnstableAlgebraHom`, `AlgebraicTopology.instCategoryUnstableAlgebraCat`,
  `AlgebraicTopology.UnstableAlgebraHom.toDirectSumAlgHom`: unstable Steenrod algebras
  $\mathcal{K}_p$, morphisms, category structure, and external direct-sum algebra bridge.
- `AlgebraicTopology.UnstableAlgebraCat.classifyingCohomology`,
  `AlgebraicTopology.groundUnstableAlgebra`: canonical classifying-space and ground unstable
  algebras for every prime $p$.
-/

@[expose] public section

namespace AlgebraicTopology

open CategoryTheory
open scoped DirectSum

/-! ### Part 1: Unstable Steenrod Algebras and Their Category -/

section UnstableSteenrodAlgebra

universe u

private lemma intCast_zmod_surjective (p : ℕ) :
    Function.Surjective (Int.cast : ℤ → ZMod p) := by
  intro r
  rcases p with _ | p
  · exact ⟨r, rfl⟩
  · exact ⟨r.val, by simp⟩

private lemma map_zmod_smul {p : ℕ} {M N : Type*} [AddCommGroup M] [Module (ZMod p) M]
    [AddCommGroup N] [Module (ZMod p) N] (f : M →+ N) (r : ZMod p) (x : M) :
    f (r • x) = r • f x := by
  obtain ⟨z, rfl⟩ := intCast_zmod_surjective p r
  rw [Int.cast_smul_eq_zsmul, map_zsmul, Int.cast_smul_eq_zsmul]

private lemma gMulHom_smul_left {p : ℕ} {A : ℕ → Type u}
    [∀ n, AddCommGroup (A n)] [∀ n, Module (ZMod p) (A n)] [DirectSum.GRing A]
    {m n : ℕ} (r : ZMod p) (x : A m) (y : A n) :
    DirectSum.gMulHom A (r • x) y = r • DirectSum.gMulHom A x y :=
  map_zmod_smul ((DirectSum.gMulHom A).flip y) r x

private lemma gMulHom_smul_right {p : ℕ} {A : ℕ → Type u}
    [∀ n, AddCommGroup (A n)] [∀ n, Module (ZMod p) (A n)] [DirectSum.GRing A]
    {m n : ℕ} (r : ZMod p) (x : A m) (y : A n) :
    DirectSum.gMulHom A x (r • y) = r • DirectSum.gMulHom A x y :=
  map_zmod_smul (DirectSum.gMulHom A x) r y

private lemma sigma_mk_eq_of_eq_rec {α : ℕ → Type*} {i j : ℕ} (h : i = j)
    {a : α i} {b : α j} (hab : h ▸ a = b) :
    GradedMonoid.mk i a = GradedMonoid.mk j b := by
  subst h
  exact congrArg (GradedMonoid.mk i) hab

private lemma sigma_mk_eq_self {α : ℕ → Type u} {n : ℕ} {x y : α n}
    (h : GradedMonoid.mk n x = GradedMonoid.mk n y) : x = y :=
  eq_of_heq (Sigma.mk.inj h).2

private lemma sigma_mk_smul_of_eq {p : ℕ} {A : ℕ → Type u}
    [∀ n, AddCommGroup (A n)] [∀ n, Module (ZMod p) (A n)]
    {i j : ℕ} {x : A i} {y : A j} (r : ZMod p)
    (h : GradedMonoid.mk i x = GradedMonoid.mk j y) :
    GradedMonoid.mk i (r • x) = GradedMonoid.mk j (r • y) := by
  cases h
  rfl

/-- Mixin predicate characterizing an unstable Steenrod algebra at parameter $p \in \mathbb{N}$ on
an $\mathbb{N}$-graded ring $A$ of $\mathbb{Z}/p\mathbb{Z}$-modules: `IsReducedPowerAlgebra p A`
together with graded commutativity $x \smile y = (-1)^{mn} y \smile x$. -/
class IsUnstableSteenrodAlgebra (p : ℕ) (A : ℕ → Type u)
    [∀ n, AddCommGroup (A n)] [∀ n, Module (ZMod p) (A n)]
    [DirectSum.GRing A] [ReducedPowerOps p A] : Prop
    extends IsReducedPowerAlgebra p A where
  /-- Graded commutativity of homogeneous multiplication across degrees $m$ and $n$. -/
  gMul_comm : ∀ (m n : ℕ) (x : A m) (y : A n),
    gradedCastAddEquiv (add_comm m n) (DirectSum.gMulHom A x y) =
      (-1 : ℤ) ^ (m * n) • DirectSum.gMulHom A y x

/-- Axiomatic characterization of `AlgebraicTopology.IsUnstableSteenrodAlgebra`. -/
@[grind =]
theorem isUnstableSteenrodAlgebra_iff (p : ℕ) (A : ℕ → Type u)
    [∀ n, AddCommGroup (A n)] [∀ n, Module (ZMod p) (A n)]
    [DirectSum.GRing A] [ReducedPowerOps p A] :
    IsUnstableSteenrodAlgebra p A ↔
      IsReducedPowerAlgebra p A ∧
        ∀ (m n : ℕ) (x : A m) (y : A n),
          gradedCastAddEquiv (add_comm m n) (DirectSum.gMulHom A x y) =
            (-1 : ℤ) ^ (m * n) • DirectSum.gMulHom A y x :=
  ⟨fun h ↦ ⟨h.toIsReducedPowerAlgebra, h.gMul_comm⟩,
   fun ⟨h₁, h₂⟩ ↦ { toIsReducedPowerAlgebra := h₁, gMul_comm := h₂ }⟩

/-- Bundled object of the category $\mathcal{K}_p$ of unstable Steenrod algebras at parameter
$p \in \mathbb{N}$. -/
structure UnstableAlgebraCat (p : ℕ) : Type (u + 1) where
  /-- Underlying $\mathbb{N}$-graded type family of homogeneous components. -/
  carrier : ℕ → Type u
  /-- Degreewise additive commutative group structure on `carrier`. -/
  [instAddCommGroup : ∀ n, AddCommGroup (carrier n)]
  /-- Degreewise $\mathbb{Z}/p\mathbb{Z}$-module structure on `carrier`. -/
  [instModule : ∀ n, Module (ZMod p) (carrier n)]
  /-- Graded unital ring structure on `carrier`. -/
  [instGRing : DirectSum.GRing carrier]
  /-- Steenrod reduced power and Bockstein operations on `carrier`. -/
  [instReducedPowerOps : ReducedPowerOps p carrier]
  /-- Unstable Steenrod algebra axioms and graded commutativity on `carrier`. -/
  [instIsUnstableSteenrodAlgebra : IsUnstableSteenrodAlgebra p carrier]

attribute [instance] UnstableAlgebraCat.instAddCommGroup UnstableAlgebraCat.instModule
  UnstableAlgebraCat.instGRing UnstableAlgebraCat.instReducedPowerOps
  UnstableAlgebraCat.instIsUnstableSteenrodAlgebra

namespace UnstableAlgebraCat

/-- Bundle an $\mathbb{N}$-graded unstable Steenrod algebra into `UnstableAlgebraCat p`. -/
@[implicit_reducible]
def of (p : ℕ) (A : ℕ → Type u) [∀ n, AddCommGroup (A n)] [∀ n, Module (ZMod p) (A n)]
    [DirectSum.GRing A] [ReducedPowerOps p A] [IsUnstableSteenrodAlgebra p A] :
    UnstableAlgebraCat.{u} p where
  carrier := A

/-- Definitional unfolding of `UnstableAlgebraCat.of`. -/
lemma of_def (p : ℕ) (A : ℕ → Type u) [∀ n, AddCommGroup (A n)] [∀ n, Module (ZMod p) (A n)]
    [DirectSum.GRing A] [ReducedPowerOps p A] [IsUnstableSteenrodAlgebra p A] :
    of p A = ⟨A⟩ := rfl

@[simp, grind =]
lemma of_carrier (p : ℕ) (A : ℕ → Type u) [∀ n, AddCommGroup (A n)] [∀ n, Module (ZMod p) (A n)]
    [DirectSum.GRing A] [ReducedPowerOps p A] [IsUnstableSteenrodAlgebra p A] :
    (of p A).carrier = A := rfl

private lemma gMul_one_left {p : ℕ} (A : UnstableAlgebraCat.{u} p) (n : ℕ) (x : A.carrier n) :
    GradedMonoid.mk (0 + n) (DirectSum.gMulHom A.carrier GradedMonoid.GOne.one x) =
      GradedMonoid.mk n x := by
  have h1 : GradedMonoid.mk 0 (GradedMonoid.GOne.one : A.carrier 0) * GradedMonoid.mk n x =
      GradedMonoid.mk n x := one_mul (GradedMonoid.mk n x)
  rwa [GradedMonoid.mk_mul_mk] at h1

private lemma gMul_one_right {p : ℕ} (A : UnstableAlgebraCat.{u} p) (n : ℕ) (x : A.carrier n) :
    GradedMonoid.mk (n + 0) (DirectSum.gMulHom A.carrier x GradedMonoid.GOne.one) =
      GradedMonoid.mk n x := by
  have h1 : GradedMonoid.mk n x * GradedMonoid.mk 0 (GradedMonoid.GOne.one : A.carrier 0) =
      GradedMonoid.mk n x := mul_one (GradedMonoid.mk n x)
  rwa [GradedMonoid.mk_mul_mk] at h1

/-- Canonical `DirectSum.GAlgebra (ZMod p)` structure on any `A : UnstableAlgebraCat p`, promoting
`⨁ n, A.carrier n` to a `ZMod p`-algebra. -/
instance instGAlgebra {p : ℕ} (A : UnstableAlgebraCat.{u} p) :
    DirectSum.GAlgebra (ZMod p) A.carrier where
  toFun :=
    { toFun := fun r ↦ r • (GradedMonoid.GOne.one : A.carrier 0)
      map_zero' := zero_smul _ _
      map_add' := fun r s ↦ add_smul r s _ }
  map_one := one_smul _ _
  map_mul r s := by
    change GradedMonoid.mk 0 ((r * s) • GradedMonoid.GOne.one) =
      GradedMonoid.mk 0
        (DirectSum.gMulHom A.carrier (r • GradedMonoid.GOne.one) (s • GradedMonoid.GOne.one))
    rw [gMulHom_smul_left, gMulHom_smul_right,
      sigma_mk_eq_self (gMul_one_left A 0 GradedMonoid.GOne.one), mul_smul]
  commutes r := by
    rintro ⟨n, x⟩
    change GradedMonoid.mk 0 (r • GradedMonoid.GOne.one) * GradedMonoid.mk n x =
      GradedMonoid.mk n x * GradedMonoid.mk 0 (r • GradedMonoid.GOne.one)
    rw [GradedMonoid.mk_mul_mk, GradedMonoid.mk_mul_mk]
    change GradedMonoid.mk (0 + n) (DirectSum.gMulHom A.carrier (r • _) x) =
      GradedMonoid.mk (n + 0) (DirectSum.gMulHom A.carrier x (r • _))
    rw [gMulHom_smul_left, gMulHom_smul_right]
    exact (sigma_mk_smul_of_eq r (gMul_one_left A n x)).trans
      (sigma_mk_smul_of_eq r (gMul_one_right A n x)).symm
  smul_def r := by
    rintro ⟨n, x⟩
    change GradedMonoid.mk n (r • x) =
      GradedMonoid.mk 0 (r • GradedMonoid.GOne.one) * GradedMonoid.mk n x
    rw [GradedMonoid.mk_mul_mk]
    change _ = GradedMonoid.mk (0 + n) (DirectSum.gMulHom A.carrier (r • _) x)
    rw [gMulHom_smul_left]
    exact (sigma_mk_smul_of_eq r (gMul_one_left A n x)).symm

/-- $\mathbb{Z}/p\mathbb{Z}$-linearity of $\mathcal{P}^k_n$ on `A : UnstableAlgebraCat p`. -/
@[simp, grind =]
theorem reducedPower_smul {p : ℕ} (A : UnstableAlgebraCat.{u} p) (k n : ℕ)
    (r : ZMod p) (x : A.carrier n) :
    reducedPower (p := p) k n (r • x) = r • reducedPower (p := p) k n x :=
  map_zmod_smul (reducedPower (p := p) k n) r x

/-- $\mathbb{Z}/p\mathbb{Z}$-linearity of the Bockstein differential $d_{1,n}$ on
`A : UnstableAlgebraCat p`. -/
@[simp, grind =]
theorem bockstein_smul {p : ℕ} (A : UnstableAlgebraCat.{u} p) (n : ℕ)
    (r : ZMod p) (x : A.carrier n) :
    bockstein (p := p) n (r • x) = r • bockstein (p := p) n x :=
  map_zmod_smul (bockstein (p := p) n) r x

/-- The $k$-th Steenrod reduced power on `A` bundled as a `ZMod p`-linear map. -/
def reducedPowerLinear {p : ℕ} (A : UnstableAlgebraCat.{u} p) (k n : ℕ) :
    A.carrier n →ₗ[ZMod p] A.carrier (n + 2 * k * (p - 1)) where
  toAddHom := (reducedPower (p := p) k n).toAddHom
  map_smul' := A.reducedPower_smul k n

@[simp, grind =]
lemma reducedPowerLinear_apply {p : ℕ} (A : UnstableAlgebraCat.{u} p) (k n : ℕ)
    (x : A.carrier n) :
    A.reducedPowerLinear k n x = reducedPower (p := p) k n x := rfl

/-- The Bockstein differential on `A` bundled as a `ZMod p`-linear map. -/
def bocksteinLinear {p : ℕ} (A : UnstableAlgebraCat.{u} p) (n : ℕ) :
    A.carrier n →ₗ[ZMod p] A.carrier (n + 1) where
  toAddHom := (bockstein (p := p) n).toAddHom
  map_smul' := A.bockstein_smul n

@[simp, grind =]
lemma bocksteinLinear_apply {p : ℕ} (A : UnstableAlgebraCat.{u} p) (n : ℕ)
    (x : A.carrier n) :
    A.bocksteinLinear n x = bockstein (p := p) n x := rfl

/-- Graded commutativity in the external direct sum ring `⨁ n, A.carrier n`. -/
theorem of_mul_of_comm {p : ℕ} (A : UnstableAlgebraCat.{u} p) (m n : ℕ)
    (x : A.carrier m) (y : A.carrier n) :
    DirectSum.of A.carrier m x * DirectSum.of A.carrier n y =
      (-1 : ℤ) ^ (m * n) • (DirectSum.of A.carrier n y * DirectSum.of A.carrier m x) := by
  rw [DirectSum.of_mul_of, DirectSum.of_mul_of, ← map_zsmul (DirectSum.of A.carrier (n + m))]
  apply DirectSum.of_eq_of_gradedMonoid_eq
  have hcomm := IsUnstableSteenrodAlgebra.gMul_comm (p := p) (A := A.carrier) m n x y
  rw [gradedCastAddEquiv_apply] at hcomm
  exact sigma_mk_eq_of_eq_rec (add_comm m n) hcomm

/-- Positive powers of a homogeneous generator `DirectSum.of A.carrier d x` equal `gCupPow`. -/
theorem of_pow_succ {p : ℕ} (A : UnstableAlgebraCat.{u} p) (d : ℕ) (x : A.carrier d) (r : ℕ) :
    (DirectSum.of A.carrier d x) ^ (r + 1) =
      DirectSum.of A.carrier (d + d * r) (gCupPow d x r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, ih, DirectSum.of_mul_of, gCupPow_succ]
    exact DirectSum.of_eq_of_gradedMonoid_eq (sigma_mk_eq_of_eq_rec (cupPowDegree_eq d r) rfl)

/-- A homogeneous element `x : A.carrier d` is nilpotent in `⨁ n, A.carrier n` if and only if
some iterated cup power `gCupPow d x r` vanishes. -/
@[grind =]
theorem isNilpotent_of_iff_exists_gCupPow_eq_zero {p : ℕ} (A : UnstableAlgebraCat.{u} p)
    (d : ℕ) (x : A.carrier d) :
    _root_.IsNilpotent (DirectSum.of A.carrier d x) ↔ ∃ r : ℕ, gCupPow d x r = 0 := by
  refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun ⟨r, hr⟩ ↦ ⟨r + 1, by rw [A.of_pow_succ, hr, map_zero]⟩⟩
  rcases k with _ | r
  · rw [pow_zero] at hk
    have hx : DirectSum.of A.carrier d x = 0 := by
      rw [← one_mul (DirectSum.of A.carrier d x), hk, zero_mul]
    exact ⟨0, by simpa using congrArg (fun z : ⨁ n, A.carrier n ↦ z d) hx⟩
  · rw [A.of_pow_succ] at hk
    exact ⟨r, by simpa using congrArg (fun z : ⨁ n, A.carrier n ↦ z (d + d * r)) hk⟩

end UnstableAlgebraCat

/-- Morphism of unstable Steenrod algebras $A \to B$ at parameter $p \in \mathbb{N}$: a family of
degreewise $\mathbb{Z}/p\mathbb{Z}$-linear maps preserving the multiplicative identity, cup
products, Steenrod reduced powers, and Bockstein differentials. -/
@[ext]
structure UnstableAlgebraHom (p : ℕ) (A B : UnstableAlgebraCat.{u} p) : Type u where
  /-- Degreewise $\mathbb{Z}/p\mathbb{Z}$-linear maps $A_n \to B_n$. -/
  toLinearMap : ∀ n : ℕ, A.carrier n →ₗ[ZMod p] B.carrier n
  /-- Preservation of the multiplicative identity in degree $0$. -/
  map_one' : toLinearMap 0 GradedMonoid.GOne.one = GradedMonoid.GOne.one
  /-- Preservation of homogeneous cup multiplication across all degrees. -/
  map_mul' : ∀ (m n : ℕ) (x : A.carrier m) (y : A.carrier n),
    toLinearMap (m + n) (DirectSum.gMulHom A.carrier x y) =
      DirectSum.gMulHom B.carrier (toLinearMap m x) (toLinearMap n y)
  /-- Intertwining of all Steenrod reduced power operations $\mathcal{P}^k_n$. -/
  map_reducedPower' : ∀ (k n : ℕ) (x : A.carrier n),
    toLinearMap (n + 2 * k * (p - 1)) (reducedPower (p := p) k n x) =
      reducedPower (p := p) k n (toLinearMap n x)
  /-- Intertwining of all Bockstein differentials $d_{1,n}$. -/
  map_bockstein' : ∀ (n : ℕ) (x : A.carrier n),
    toLinearMap (n + 1) (bockstein (p := p) n x) =
      bockstein (p := p) n (toLinearMap n x)

namespace UnstableAlgebraHom

variable {p : ℕ} {A B C : UnstableAlgebraCat.{u} p}

@[simp, grind =]
theorem map_one (f : UnstableAlgebraHom p A B) :
    f.toLinearMap 0 GradedMonoid.GOne.one = GradedMonoid.GOne.one :=
  f.map_one'

@[simp, grind =]
theorem map_gMul (f : UnstableAlgebraHom p A B) (m n : ℕ)
    (x : A.carrier m) (y : A.carrier n) :
    f.toLinearMap (m + n) (GradedMonoid.GMul.mul x y) =
      GradedMonoid.GMul.mul (f.toLinearMap m x) (f.toLinearMap n y) :=
  f.map_mul' m n x y

theorem map_gMulHom (f : UnstableAlgebraHom p A B) (m n : ℕ)
    (x : A.carrier m) (y : A.carrier n) :
    f.toLinearMap (m + n) (DirectSum.gMulHom A.carrier x y) =
      DirectSum.gMulHom B.carrier (f.toLinearMap m x) (f.toLinearMap n y) :=
  f.map_mul' m n x y

@[simp, grind =]
theorem map_reducedPower (f : UnstableAlgebraHom p A B) (k n : ℕ) (x : A.carrier n) :
    f.toLinearMap (n + 2 * k * (p - 1)) (reducedPower (p := p) k n x) =
      reducedPower (p := p) k n (f.toLinearMap n x) :=
  f.map_reducedPower' k n x

@[simp, grind =]
theorem map_bockstein (f : UnstableAlgebraHom p A B) (n : ℕ) (x : A.carrier n) :
    f.toLinearMap (n + 1) (bockstein (p := p) n x) =
      bockstein (p := p) n (f.toLinearMap n x) :=
  f.map_bockstein' n x

/-- Identity morphism of an unstable Steenrod algebra. -/
protected def id (A : UnstableAlgebraCat.{u} p) : UnstableAlgebraHom p A A where
  toLinearMap _ := LinearMap.id
  map_one' := rfl
  map_mul' _ _ _ _ := rfl
  map_reducedPower' _ _ _ := rfl
  map_bockstein' _ _ := rfl

@[simp, grind =]
lemma id_toLinearMap (A : UnstableAlgebraCat.{u} p) (n : ℕ) :
    (UnstableAlgebraHom.id A).toLinearMap n = LinearMap.id := rfl

/-- Composition of morphisms of unstable Steenrod algebras. -/
protected def comp (g : UnstableAlgebraHom p B C) (f : UnstableAlgebraHom p A B) :
    UnstableAlgebraHom p A C where
  toLinearMap n := (g.toLinearMap n).comp (f.toLinearMap n)
  map_one' := by simp
  map_mul' m n x y := by simp
  map_reducedPower' k n x := by simp
  map_bockstein' n x := by simp

@[simp, grind =]
lemma comp_toLinearMap (g : UnstableAlgebraHom p B C) (f : UnstableAlgebraHom p A B) (n : ℕ) :
    (g.comp f).toLinearMap n = (g.toLinearMap n).comp (f.toLinearMap n) := rfl

end UnstableAlgebraHom

/-- Large category structure on `UnstableAlgebraCat.{u} p`. -/
instance instCategoryUnstableAlgebraCat (p : ℕ) : Category (UnstableAlgebraCat.{u} p) where
  Hom A B := UnstableAlgebraHom p A B
  id := UnstableAlgebraHom.id
  comp f g := g.comp f
  id_comp _ := by ext; rfl
  comp_id _ := by ext; rfl
  assoc _ _ _ := by ext; rfl

namespace UnstableAlgebraHom

variable {p : ℕ} {A B C : UnstableAlgebraCat.{u} p}

@[ext]
theorem hom_ext {f g : A ⟶ B} (h : ∀ n x, f.toLinearMap n x = g.toLinearMap n x) :
    f = g :=
  UnstableAlgebraHom.ext (funext fun n ↦ LinearMap.ext (h n))

@[simp, grind =]
lemma cat_id_toLinearMap (A : UnstableAlgebraCat.{u} p) (n : ℕ) :
    (𝟙 A : A ⟶ A).toLinearMap n = LinearMap.id := rfl

@[simp, grind =]
lemma cat_comp_toLinearMap (f : A ⟶ B) (g : B ⟶ C) (n : ℕ) :
    (f ≫ g).toLinearMap n = (g.toLinearMap n).comp (f.toLinearMap n) := rfl

/-- Compatibility of `toLinearMap` with degree equality transport. -/
lemma toLinearMap_eq_rec (f : A ⟶ B) {m n : ℕ} (h : m = n) (x : A.carrier m) :
    f.toLinearMap n (h ▸ x) = h ▸ f.toLinearMap m x := by
  subst h
  rfl

/-- Every morphism of unstable Steenrod algebras preserves iterated graded cup powers `gCupPow`. -/
@[simp, grind =]
theorem map_gCupPow (f : A ⟶ B) (n : ℕ) (x : A.carrier n) (r : ℕ) :
    f.toLinearMap (n + n * r) (gCupPow n x r) = gCupPow n (f.toLinearMap n x) r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [gCupPow_succ, gCupPow_succ, f.toLinearMap_eq_rec, f.map_gMulHom, ih]

/-- Induced `ZMod p`-algebra homomorphism `(⨁ n, A.carrier n) →ₐ[ZMod p] (⨁ n, B.carrier n)`
associated to a morphism `f : A ⟶ B` in `UnstableAlgebraCat p`. -/
def toDirectSumAlgHom (f : A ⟶ B) :
    (⨁ n, A.carrier n) →ₐ[ZMod p] (⨁ n, B.carrier n) :=
  DirectSum.toAlgebra (ZMod p) A.carrier
    (fun n ↦ (DirectSum.lof (ZMod p) ℕ B.carrier n).comp (f.toLinearMap n))
    (by
      change DirectSum.of B.carrier 0 (f.toLinearMap 0 GradedMonoid.GOne.one) = 1
      rw [f.map_one]
      rfl)
    (fun {i j} xi xj ↦ by
      change DirectSum.of B.carrier (i + j)
          (f.toLinearMap (i + j) (GradedMonoid.GMul.mul xi xj)) =
        DirectSum.of B.carrier i (f.toLinearMap i xi) *
          DirectSum.of B.carrier j (f.toLinearMap j xj)
      rw [f.map_gMul, DirectSum.of_mul_of])

@[simp, grind =]
theorem toDirectSumAlgHom_of (f : A ⟶ B) (n : ℕ) (x : A.carrier n) :
    f.toDirectSumAlgHom (DirectSum.of A.carrier n x) =
      DirectSum.of B.carrier n (f.toLinearMap n x) :=
  DirectSum.toAddMonoid_of
    (fun i ↦ ((DirectSum.lof (ZMod p) ℕ B.carrier i).comp (f.toLinearMap i)).toAddMonoidHom) n x

/-- Degree-$m$ projection of `f.toDirectSumAlgHom z` equals `f.toLinearMap m (z m)`. -/
@[simp, grind =]
theorem toDirectSumAlgHom_apply_grade (f : A ⟶ B) (z : ⨁ n, A.carrier n) (m : ℕ) :
    f.toDirectSumAlgHom z m = f.toLinearMap m (z m) := by
  induction z using DirectSum.induction_on with
  | zero => simp
  | of i xi =>
    rw [f.toDirectSumAlgHom_of]
    by_cases h : i = m
    · subst h
      simp
    · rw [DirectSum.of_eq_of_ne i m _ (Ne.symm h), DirectSum.of_eq_of_ne i m _ (Ne.symm h),
        map_zero]
  | add x y ihx ihy => simp [ihx, ihy]

@[simp]
theorem toDirectSumAlgHom_id (A : UnstableAlgebraCat.{u} p) :
    toDirectSumAlgHom (𝟙 A) = AlgHom.id (ZMod p) (⨁ n, A.carrier n) := by
  ext n x
  simp [DirectSum.lof_eq_of]

@[simp]
theorem toDirectSumAlgHom_comp (f : A ⟶ B) (g : B ⟶ C) :
    toDirectSumAlgHom (f ≫ g) = (toDirectSumAlgHom g).comp (toDirectSumAlgHom f) := by
  ext n x
  simp [DirectSum.lof_eq_of]

/-- Degreewise injective morphisms in `UnstableAlgebraCat p` are categorical monomorphisms. -/
theorem mono_of_injective (f : A ⟶ B) (hinj : ∀ n, Function.Injective (f.toLinearMap n)) :
    Mono f where
  right_cancellation _ _ h := by
    ext n x
    exact hinj n (congrArg (fun φ : _ ⟶ B ↦ φ.toLinearMap n x) h)

/-- A morphism `f : A ⟶ B` in `UnstableAlgebraCat p` is an isomorphism if and only if every
degree-$n$ component `f.toLinearMap n` is bijective. -/
theorem isIso_iff_bijective (f : A ⟶ B) :
    IsIso f ↔ ∀ n, Function.Bijective (f.toLinearMap n) := by
  refine ⟨fun _ n ↦ ⟨fun x y hxy ↦ ?_, fun y ↦ ⟨(inv f).toLinearMap n y, ?_⟩⟩, fun hbij ↦ ?_⟩
  · have hx := congrArg (fun φ : A ⟶ A ↦ φ.toLinearMap n x) (IsIso.hom_inv_id f)
    have hy := congrArg (fun φ : A ⟶ A ↦ φ.toLinearMap n y) (IsIso.hom_inv_id f)
    simp only [cat_comp_toLinearMap, LinearMap.comp_apply, cat_id_toLinearMap,
      LinearMap.id_apply] at hx hy
    rw [← hx, hxy, hy]
  · have h := congrArg (fun φ : B ⟶ B ↦ φ.toLinearMap n y) (IsIso.inv_hom_id f)
    simp only [cat_comp_toLinearMap, LinearMap.comp_apply, cat_id_toLinearMap,
      LinearMap.id_apply] at h
    exact h
  · let e : ∀ n, A.carrier n ≃ₗ[ZMod p] B.carrier n :=
      fun n ↦ LinearEquiv.ofBijective (f.toLinearMap n) (hbij n)
    have happ : ∀ n y, f.toLinearMap n ((e n).symm y) = y := fun n y ↦ (e n).apply_symm_apply y
    refine ⟨⟨{
      toLinearMap := fun n ↦ (e n).symm.toLinearMap
      map_one' := (hbij 0).1 (by rw [LinearEquiv.coe_toLinearMap, happ, f.map_one])
      map_mul' := fun m n x y ↦ (hbij (m + n)).1 (by
        rw [LinearEquiv.coe_toLinearMap, happ]
        change _ = f.toLinearMap (m + n) (GradedMonoid.GMul.mul ((e m).symm x) ((e n).symm y))
        rw [f.map_gMul, happ, happ]
        rfl)
      map_reducedPower' := fun k n x ↦ (hbij (n + 2 * k * (p - 1))).1 (by
        rw [LinearEquiv.coe_toLinearMap, happ, f.map_reducedPower, LinearEquiv.coe_toLinearMap,
          happ])
      map_bockstein' := fun n x ↦ (hbij (n + 1)).1 (by
        rw [LinearEquiv.coe_toLinearMap, happ, f.map_bockstein, LinearEquiv.coe_toLinearMap,
          happ])
    }, by ext n x; exact (e n).symm_apply_apply x,
       by ext n y; exact (e n).apply_symm_apply y⟩⟩

end UnstableAlgebraHom

end UnstableSteenrodAlgebra

/-! ### Part 2: Canonical Classifying-Space and Ground Unstable Algebras -/

section CanonicalObjects

/-- Degreewise `ZMod p`-module structure on `ClassifyingCohomology p`. -/
instance ClassifyingCohomology.instModuleZMod (p n : ℕ) :
    Module (ZMod p) (ClassifyingCohomology p n) :=
  inferInstanceAs (Module (ZMod p) (ZMod p))

/-- For every prime $p$, `ClassifyingCohomology p` satisfies `IsUnstableSteenrodAlgebra p`. -/
instance ClassifyingCohomology.instIsUnstableSteenrodAlgebra (p : ℕ) [Fact p.Prime] :
    IsUnstableSteenrodAlgebra p (ClassifyingCohomology p) where
  gMul_comm m n x y := by
    apply ClassifyingCohomology.ext
    rw [gradedCastAddEquiv_apply, ClassifyingCohomology.toZMod_eq_rec p, map_zsmul, zsmul_eq_mul,
      ClassifyingCohomology.toZMod_gMulHom, ClassifyingCohomology.toZMod_gMulHom,
      Int.cast_pow, Int.cast_neg, Int.cast_one]
    by_cases hodd : m % 2 = 1 ∧ n % 2 = 1
    · simp [hodd]
    · have hnm : ¬ (n % 2 = 1 ∧ m % 2 = 1) := fun h ↦ hodd ⟨h.2, h.1⟩
      have heven : Even (m * n) := by
        rcases Nat.mod_two_eq_zero_or_one m with hm | hm
        · exact (Nat.even_iff.mpr hm).mul_right n
        · rcases Nat.mod_two_eq_zero_or_one n with hn | hn
          · exact (Nat.even_iff.mpr hn).mul_left m
          · exact False.elim (hodd ⟨hm, hn⟩)
      simp [hodd, hnm, heven.neg_one_pow, mul_comm]

/-- Canonical object $H^\bullet(B\mathbb{Z}/p\mathbb{Z}; \mathbb{Z}/p\mathbb{Z})$ in
`UnstableAlgebraCat.{0} p` for every prime $p$. -/
@[implicit_reducible]
def UnstableAlgebraCat.classifyingCohomology (p : ℕ) [Fact p.Prime] :
    UnstableAlgebraCat.{0} p :=
  UnstableAlgebraCat.of p (ClassifyingCohomology p)

@[simp, grind =]
lemma UnstableAlgebraCat.classifyingCohomology_carrier (p : ℕ) [Fact p.Prime] :
    (UnstableAlgebraCat.classifyingCohomology p).carrier = ClassifyingCohomology p := rfl

/-- Nontriviality of every degree-$n$ component of `UnstableAlgebraCat.classifyingCohomology p`. -/
instance UnstableAlgebraCat.instNontrivialClassifyingCohomology (p n : ℕ) [hp : Fact p.Prime] :
    Nontrivial ((UnstableAlgebraCat.classifyingCohomology p).carrier n) :=
  have : Fact (1 < p) := ⟨hp.out.one_lt⟩
  inferInstanceAs (Nontrivial (ClassifyingCohomology p n))

section GroundCarrier

universe u

/-- Carrier of the ground unstable algebra: `ULift.{u} (ZMod p)` in degree $0$ and `PUnit.{u + 1}`
in all positive degrees. -/
def GroundUnstableCarrier (p : ℕ) : ℕ → Type u
  | 0 => ULift.{u} (ZMod p)
  | _ + 1 => PUnit.{u + 1}

namespace GroundUnstableCarrier

instance instAddCommGroup (p : ℕ) : ∀ n, AddCommGroup (GroundUnstableCarrier.{u} p n)
  | 0 =>
    { add := fun x y ↦ ⟨x.down + y.down⟩
      add_assoc := fun _ _ _ ↦ ULift.ext (add_assoc _ _ _)
      zero := ⟨0⟩
      zero_add := fun _ ↦ ULift.ext (zero_add _)
      add_zero := fun _ ↦ ULift.ext (add_zero _)
      nsmul := fun k x ↦ ⟨k • x.down⟩
      nsmul_zero := fun _ ↦ ULift.ext (zero_nsmul _)
      nsmul_succ := fun _ _ ↦ ULift.ext (succ_nsmul _ _)
      neg := fun x ↦ ⟨-x.down⟩
      sub := fun x y ↦ ⟨x.down - y.down⟩
      sub_eq_add_neg := fun _ _ ↦ ULift.ext (sub_eq_add_neg _ _)
      zsmul := fun z x ↦ ⟨z • x.down⟩
      zsmul_zero' := fun _ ↦ ULift.ext (zero_zsmul _)
      zsmul_succ' := fun _ _ ↦ ULift.ext (SubNegMonoid.zsmul_succ' _ _)
      zsmul_neg' := fun _ _ ↦ ULift.ext (SubNegMonoid.zsmul_neg' _ _)
      neg_add_cancel := fun _ ↦ ULift.ext (neg_add_cancel _)
      add_comm := fun _ _ ↦ ULift.ext (add_comm _ _) }
  | _ + 1 => inferInstanceAs (AddCommGroup PUnit.{u + 1})

instance instSubsingletonSucc (p n : ℕ) :
    Subsingleton (GroundUnstableCarrier.{u} p (n + 1)) :=
  inferInstanceAs (Subsingleton PUnit.{u + 1})

theorem subsingleton_of_pos {p n : ℕ} (hn : 0 < n) :
    Subsingleton (GroundUnstableCarrier.{u} p n) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  infer_instance

instance instNontrivialZero (p : ℕ) [Fact (1 < p)] :
    Nontrivial (GroundUnstableCarrier.{u} p 0) :=
  ⟨⟨⟨0⟩, ⟨1⟩, fun h ↦ zero_ne_one (congrArg ULift.down h)⟩⟩

instance instModuleZMod (p : ℕ) : ∀ n, Module (ZMod p) (GroundUnstableCarrier.{u} p n)
  | 0 =>
    { smul := fun r x ↦ ⟨r * x.down⟩
      one_smul := fun _ ↦ ULift.ext (one_mul _)
      mul_smul := fun _ _ _ ↦ ULift.ext (mul_assoc _ _ _)
      smul_zero := fun _ ↦ ULift.ext (mul_zero _)
      smul_add := fun _ _ _ ↦ ULift.ext (mul_add _ _ _)
      add_smul := fun _ _ _ ↦ ULift.ext (add_mul _ _ _)
      zero_smul := fun _ ↦ ULift.ext (zero_mul _) }
  | _ + 1 =>
    { smul := fun _ _ ↦ PUnit.unit
      one_smul := fun _ ↦ rfl
      mul_smul := fun _ _ _ ↦ rfl
      smul_zero := fun _ ↦ rfl
      smul_add := fun _ _ _ ↦ rfl
      add_smul := fun _ _ _ ↦ rfl
      zero_smul := fun _ ↦ rfl }

instance instGOne (p : ℕ) : GradedMonoid.GOne (GroundUnstableCarrier.{u} p) where
  one := ⟨1⟩

instance instGNonUnitalNonAssocSemiring (p : ℕ) :
    DirectSum.GNonUnitalNonAssocSemiring (GroundUnstableCarrier.{u} p) where
  mul {m n} :=
    match m, n with
    | 0, 0 => fun x y ↦ ⟨x.down * y.down⟩
    | 0, _ + 1 => fun _ _ ↦ 0
    | _ + 1, _ => fun _ _ ↦ 0
  mul_zero {i j} _ := by
    cases i <;> cases j
    · exact ULift.ext (mul_zero _)
    all_goals exact (subsingleton_of_pos (by omega)).elim _ _
  zero_mul {i j} _ := by
    cases i <;> cases j
    · exact ULift.ext (zero_mul _)
    all_goals exact (subsingleton_of_pos (by omega)).elim _ _
  mul_add {i j} _ _ _ := by
    cases i <;> cases j
    · exact ULift.ext (mul_add _ _ _)
    all_goals exact (subsingleton_of_pos (by omega)).elim _ _
  add_mul {i j} _ _ _ := by
    cases i <;> cases j
    · exact ULift.ext (add_mul _ _ _)
    all_goals exact (subsingleton_of_pos (by omega)).elim _ _

private lemma mk_pos_eq {p u' v' : ℕ} {x : GroundUnstableCarrier.{u} p u'}
    {y : GroundUnstableCarrier.{u} p v'} (h : u' = v') (hpos : 0 < u') :
    GradedMonoid.mk u' x = GradedMonoid.mk v' y := by
  subst h
  exact congrArg (GradedMonoid.mk u') ((subsingleton_of_pos hpos).elim x y)

instance instGMonoid (p : ℕ) : GradedMonoid.GMonoid (GroundUnstableCarrier.{u} p) where
  one_mul := by
    rintro ⟨n, x⟩
    change GradedMonoid.mk 0 GradedMonoid.GOne.one * GradedMonoid.mk n x = GradedMonoid.mk n x
    rw [GradedMonoid.mk_mul_mk]
    cases n with
    | zero => exact congrArg (GradedMonoid.mk 0) (ULift.ext (one_mul _))
    | succ k => exact mk_pos_eq (zero_add (k + 1)) (by omega)
  mul_one := by
    rintro ⟨m, x⟩
    change GradedMonoid.mk m x * GradedMonoid.mk 0 GradedMonoid.GOne.one = GradedMonoid.mk m x
    rw [GradedMonoid.mk_mul_mk]
    cases m with
    | zero => exact congrArg (GradedMonoid.mk 0) (ULift.ext (mul_one _))
    | succ k => exact mk_pos_eq (add_zero (k + 1)) (by omega)
  mul_assoc := by
    rintro ⟨i, x⟩ ⟨j, y⟩ ⟨k, z⟩
    change (GradedMonoid.mk i x * GradedMonoid.mk j y) * GradedMonoid.mk k z =
      GradedMonoid.mk i x * (GradedMonoid.mk j y * GradedMonoid.mk k z)
    simp only [GradedMonoid.mk_mul_mk]
    cases i <;> cases j <;> cases k
    · exact congrArg (GradedMonoid.mk 0) (ULift.ext (mul_assoc _ _ _))
    all_goals exact mk_pos_eq (add_assoc _ _ _) (by omega)

instance instGRing (p : ℕ) : DirectSum.GRing (GroundUnstableCarrier.{u} p) where
  natCast k := ⟨k⟩
  natCast_zero := ULift.ext Nat.cast_zero
  natCast_succ k := ULift.ext (Nat.cast_succ k)
  intCast z := ⟨z⟩
  intCast_ofNat k := ULift.ext (Int.cast_natCast k)
  intCast_negSucc_ofNat k := ULift.ext (Int.cast_negSucc k)

instance instReducedPowerOps (p : ℕ) : ReducedPowerOps p (GroundUnstableCarrier.{u} p) where
  reducedPower
    | 0, 0 => (gradedCastAddEquiv (zeroReducedPowerDegree_eq p 0).symm).toAddMonoidHom
    | _ + 1, 0 => 0
    | _, _ + 1 => 0
  bockstein _ := 0

private lemma zeroCupPowDeg (r : ℕ) : 0 + 0 * r = 0 := by omega

private lemma cast_gMulHom_zero {p m n : ℕ} (hm : m = 0) (hn : n = 0)
    (x : GroundUnstableCarrier.{u} p m) (y : GroundUnstableCarrier.{u} p n) :
    (gradedCastAddEquiv (by omega : m + n = 0)
      (DirectSum.gMulHom (GroundUnstableCarrier.{u} p) x y)).down =
    (gradedCastAddEquiv hm x).down * (gradedCastAddEquiv hn y).down := by
  subst hm
  subst hn
  rfl

private lemma cast_reducedPower_zero_zero (p : ℕ) (z : GroundUnstableCarrier.{u} p 0) :
    gradedCastAddEquiv (zeroReducedPowerDegree_eq p 0) (reducedPower (p := p) 0 0 z) = z := by
  change gradedCastAddEquiv _ (gradedCastAddEquiv _ z) = z
  rw [gradedCastAddEquiv_trans, gradedCastAddEquiv_refl]

private lemma gCupPow_zero_deg (p : ℕ) (x : GroundUnstableCarrier.{u} p 0) (r : ℕ) :
    (gradedCastAddEquiv (zeroCupPowDeg r) (gCupPow 0 x r)).down = x.down ^ (r + 1) := by
  induction r with
  | zero =>
    rw [gCupPow_zero, gradedCastAddEquiv_refl, pow_one]
  | succ r ih =>
    rw [gCupPow_succ, ← gradedCastAddEquiv_apply (cupPowDegree_eq 0 r), gradedCastAddEquiv_trans,
      cast_gMulHom_zero (zeroCupPowDeg r) rfl, ih, gradedCastAddEquiv_refl, ← pow_succ]

instance instIsReducedPowerAlgebra (p : ℕ) [hp : Fact p.Prime] :
    IsReducedPowerAlgebra p (GroundUnstableCarrier.{u} p) where
  reducedPower_zero
    | 0, x => by
      rw [← gradedCastAddEquiv_apply, cast_reducedPower_zero_zero]
    | _ + 1, _ => (subsingleton_of_pos (by omega)).elim _ _
  reducedPower_two_mul
    | 0, x => by
      apply (gradedCastAddEquiv (zeroReducedPowerDegree_eq p 0)).injective
      apply ULift.ext
      rw [cast_reducedPower_zero_zero]
      have hR := gCupPow_zero_deg.{u} p x (p - 1)
      rw [Nat.sub_add_cancel hp.out.pos, ZMod.pow_card] at hR
      exact hR.symm
    | _ + 1, _ => (subsingleton_of_pos (by omega)).elim _ _
  reducedPower_eq_zero_of_lt n k _ hlt := by
    have hp1 : 1 ≤ p - 1 := by have := hp.out.two_le; omega
    have hk2 : 2 ≤ 2 * k := by omega
    have hpos : 0 < n + 2 * k * (p - 1) := by
      have : 2 ≤ (2 * k) * (p - 1) := Nat.mul_le_mul hk2 hp1
      omega
    exact (subsingleton_of_pos hpos).elim _ _
  reducedPower_mul m n k x y := by
    rcases k with _ | k
    · rcases m with _ | m <;> rcases n with _ | n
      · rw [Finset.sum_range_one, gCartanTerm_of_le p 0 0 0 0 x y le_rfl]
        apply (gradedCastAddEquiv (zeroReducedPowerDegree_eq p 0)).injective
        apply ULift.ext
        rw [cast_reducedPower_zero_zero,
          ← gradedCastAddEquiv_apply (cartanDegree_eq p 0 0 0 0 le_rfl),
          gradedCastAddEquiv_trans,
          cast_gMulHom_zero (zeroReducedPowerDegree_eq p 0) (zeroReducedPowerDegree_eq p 0),
          cast_reducedPower_zero_zero, cast_reducedPower_zero_zero]
        rfl
      all_goals exact (subsingleton_of_pos (by omega)).elim _ _
    · have hp1 : 1 ≤ p - 1 := by have := hp.out.two_le; omega
      have hk2 : 2 ≤ 2 * (k + 1) := by omega
      have hpos : 0 < (m + n) + 2 * (k + 1) * (p - 1) := by
        have : 2 ≤ (2 * (k + 1)) * (p - 1) := Nat.mul_le_mul hk2 hp1
        omega
      exact (subsingleton_of_pos hpos).elim _ _
  bockstein_bockstein _ _ := (subsingleton_of_pos (by omega)).elim _ _

instance instIsUnstableSteenrodAlgebra (p : ℕ) [Fact p.Prime] :
    IsUnstableSteenrodAlgebra p (GroundUnstableCarrier.{u} p) where
  gMul_comm m n x y := by
    rcases m with _ | m <;> rcases n with _ | n
    · simp only [zero_mul, pow_zero, one_zsmul, gradedCastAddEquiv_refl]
      exact ULift.ext (mul_comm x.down y.down)
    all_goals exact (subsingleton_of_pos (by omega)).elim _ _

end GroundUnstableCarrier

/-- The ground unstable Steenrod algebra $\mathbb{Z}/p\mathbb{Z}$ concentrated in degree $0$. -/
@[implicit_reducible]
def groundUnstableAlgebra (p : ℕ) [Fact p.Prime] : UnstableAlgebraCat.{u} p :=
  UnstableAlgebraCat.of p (GroundUnstableCarrier.{u} p)

@[simp, grind =]
lemma groundUnstableAlgebra_carrier (p : ℕ) [Fact p.Prime] :
    (groundUnstableAlgebra.{u} p).carrier = GroundUnstableCarrier.{u} p := rfl

/-- Nontriviality of the degree-$0$ component of `groundUnstableAlgebra p`. -/
instance instNontrivialGroundUnstableAlgebraZero (p : ℕ) [hp : Fact p.Prime] :
    Nontrivial ((groundUnstableAlgebra.{u} p).carrier 0) :=
  have : Fact (1 < p) := ⟨hp.out.one_lt⟩
  inferInstanceAs (Nontrivial (GroundUnstableCarrier.{u} p 0))

end GroundCarrier

end CanonicalObjects

end AlgebraicTopology
