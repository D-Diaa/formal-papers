module

public import Mathlib.Algebra.Algebra.Pi
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra

import TauCeti.Algebra.BigOperators.Finprod

/-!
# Finitary Incidence Algebras and Incidence Bimodules

Let $(X, \le)$ be an arbitrary partially ordered set and let $R$ be a semiring or ring. When $X$
is not locally finite, unrestricted convolution sums over intervals $[x, y]$ need not terminate.
Following Khripchenko and Novikov, this file constructs the *finitary incidence algebra*
$FI(X, R)$ (`PaperLib.FinitaryIncidenceAlgebra R X`) as the carrier of interval functions in
`IncidenceAlgebra R X` whose strict off-diagonal support on every closed interval $[x, y]$ is
finite, equips $FI(X, R)$ with its associative convolution algebra structure, equips the full
incidence space $I(X, M)$ (`IncidenceAlgebra M X`) with its canonical
$(FI(X, R), FI(X, R))$-bimodule actions, proves the vertex-idempotent sandwiching and matrix-unit
identities, and establishes the isomorphism $FI(X, R) \simeq I(X, R)$ when $X$ is locally finite.

## Main declarations

- Carrier and off-diagonal support: `PaperLib.FinitaryIncidenceAlgebra`,
  `PaperLib.FinitaryIncidenceAlgebra.offDiagSupport`,
  `PaperLib.FinitaryIncidenceAlgebra.finite_offDiagSupport`,
  `PaperLib.FinitaryIncidenceAlgebra.toIncidenceAlgebraAddMonoidHom`,
  `PaperLib.FinitaryIncidenceAlgebra.toIncidenceAlgebraLinearMap`.
- Diagonal elements, Kronecker delta, and matrix units: `PaperLib.FinitaryIncidenceAlgebra.diag`,
  `PaperLib.IncidenceAlgebra.delta`, `PaperLib.FinitaryIncidenceAlgebra.single`,
  `PaperLib.FinitaryIncidenceAlgebra.stdUnit`, `PaperLib.FinitaryIncidenceAlgebra.vertexIdem`.
- Convolution algebra and incidence bimodule structure:
  `PaperLib.FinitaryIncidenceAlgebra.diagRingHom`, `PaperLib.FinitaryIncidenceAlgebra.diagAlgHom`,
  `PaperLib.FinitaryIncidenceAlgebra.toIncidenceAlgebraLeftLinearMap`,
  `PaperLib.FinitaryIncidenceAlgebra.toIncidenceAlgebraRightLinearMap`,
  `PaperLib.FinitaryIncidenceAlgebra.toIncidenceAlgebra_mul_eq_smul`,
  `PaperLib.FinitaryIncidenceAlgebra.toIncidenceAlgebra_mul_eq_op_smul`,
  `PaperLib.FinitaryIncidenceAlgebra.op_vertexIdem_smul_vertexIdem_smul`,
  `PaperLib.FinitaryIncidenceAlgebra.stdUnit_mul_stdUnit`.
- Locally finite bridge: `PaperLib.FinitaryIncidenceAlgebra.ofIncidenceAlgebra`,
  `PaperLib.FinitaryIncidenceAlgebra.ringEquivIncidenceAlgebra`,
  `PaperLib.FinitaryIncidenceAlgebra.linearEquivIncidenceAlgebra`,
  `PaperLib.FinitaryIncidenceAlgebra.equivIncidenceAlgebra`.
-/

public section

open Function Set

namespace PaperLib

/-! ### 1. Carrier, Coercion, Extensionality, and Off-Diagonal Support -/

/-- The finitary incidence algebra $FI(X, R)$ over a partially ordered set $X$ with coefficients
in $R$, consisting of elements of `IncidenceAlgebra R X` whose strict off-diagonal support on
every closed interval $[x, y]$ is finite. -/
structure FinitaryIncidenceAlgebra (R X : Type*) [Zero R] [PartialOrder X] extends
    IncidenceAlgebra R X where
  /-- On every closed interval $[x, y]$, only finitely many pairs $(u, v)$ with
  $x \le u < v \le y$ have nonzero entry. -/
  finite_offDiagSupport' (x y : X) :
    {p : X × X | x ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ y ∧ toIncidenceAlgebra p.1 p.2 ≠ 0}.Finite

/-- Canonical inclusion $\iota : FI(X, R) \hookrightarrow I(X, R)$ into the incidence space. -/
add_decl_doc FinitaryIncidenceAlgebra.toIncidenceAlgebra

namespace FinitaryIncidenceAlgebra

section Carrier

variable {R X : Type*} [Zero R] [PartialOrder X]

/-- Coercion of elements of `FinitaryIncidenceAlgebra R X` to two-variable functions `X → X → R`. -/
instance instFunLike : FunLike (FinitaryIncidenceAlgebra R X) X (X → R) where
  coe f := f.toIncidenceAlgebra
  coe_injective f g h := by cases f; cases g; congr; exact DFunLike.coe_injective h

@[simp, grind =] theorem toIncidenceAlgebra_apply (f : FinitaryIncidenceAlgebra R X) (x y : X) :
    f.toIncidenceAlgebra x y = f x y := rfl

theorem coe_toIncidenceAlgebra (f : FinitaryIncidenceAlgebra R X) :
    (f.toIncidenceAlgebra : X → X → R) = f := rfl

@[simp] theorem mk_apply (f : IncidenceAlgebra R X) (hf) (x y : X) :
    (mk f hf : FinitaryIncidenceAlgebra R X) x y = f x y := rfl

/-- The canonical inclusion `toIncidenceAlgebra` is injective. -/
theorem toIncidenceAlgebra_injective :
    Injective (toIncidenceAlgebra : FinitaryIncidenceAlgebra R X → IncidenceAlgebra R X) := by
  intro f g h; cases f; cases g; congr

@[simp] theorem toIncidenceAlgebra_inj {f g : FinitaryIncidenceAlgebra R X} :
    f.toIncidenceAlgebra = g.toIncidenceAlgebra ↔ f = g :=
  toIncidenceAlgebra_injective.eq_iff

/-- An element of `FinitaryIncidenceAlgebra R X` vanishes on pairs `(x, y)` with `¬ x ≤ y`. -/
theorem apply_eq_zero_of_not_le {x y : X} (h : ¬ x ≤ y) (f : FinitaryIncidenceAlgebra R X) :
    f x y = 0 :=
  f.toIncidenceAlgebra.apply_eq_zero_of_not_le h

/-- If `f x y ≠ 0` for `f : FinitaryIncidenceAlgebra R X`, then `x ≤ y`. -/
theorem le_of_ne_zero {f : FinitaryIncidenceAlgebra R X} {x y : X} (h : f x y ≠ 0) : x ≤ y :=
  f.toIncidenceAlgebra.le_of_ne_zero h

/-- Two elements of `FinitaryIncidenceAlgebra R X` are equal iff they agree on all pairs `a ≤ b`. -/
@[ext]
theorem ext {f g : FinitaryIncidenceAlgebra R X} (h : ∀ a b, a ≤ b → f a b = g a b) : f = g :=
  toIncidenceAlgebra_injective (IncidenceAlgebra.ext h)

/-- Strict off-diagonal support $\mathrm{supp}_{<}(f; x, y)$ of `f` on $[x, y]$, consisting of
all pairs $(u, v) \in X \times X$ with $x \le u < v \le y$ and $f(u, v) \ne 0$. -/
@[expose] def offDiagSupport (f : FinitaryIncidenceAlgebra R X) (x y : X) : Set (X × X) :=
  {p : X × X | x ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ y ∧ f p.1 p.2 ≠ 0}

theorem offDiagSupport_def (f : FinitaryIncidenceAlgebra R X) (x y : X) :
    f.offDiagSupport x y = {p : X × X | x ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ y ∧ f p.1 p.2 ≠ 0} := rfl

@[grind =]
theorem mem_offDiagSupport_iff {f : FinitaryIncidenceAlgebra R X} {x y : X} {p : X × X} :
    p ∈ f.offDiagSupport x y ↔ x ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ y ∧ f p.1 p.2 ≠ 0 := Iff.rfl

/-- Every element of `FinitaryIncidenceAlgebra R X` has finite strict off-diagonal support on
every interval $[x, y]$. -/
theorem finite_offDiagSupport (f : FinitaryIncidenceAlgebra R X) (x y : X) :
    (f.offDiagSupport x y).Finite :=
  f.finite_offDiagSupport' x y

/-- Strict off-diagonal support is monotone under enlarging the ambient interval. -/
theorem offDiagSupport_mono {x y u v : X} (f : FinitaryIncidenceAlgebra R X)
    (hxu : x ≤ u) (hvy : v ≤ y) :
    f.offDiagSupport u v ⊆ f.offDiagSupport x y :=
  fun _ hp ↦ ⟨hxu.trans hp.1, hp.2.1, hp.2.2.1.trans hvy, hp.2.2.2⟩

/-- When `¬ x < y`, the strict off-diagonal support on `[x, y]` is empty. -/
theorem offDiagSupport_eq_empty_of_not_lt {x y : X} (f : FinitaryIncidenceAlgebra R X)
    (h : ¬ x < y) : f.offDiagSupport x y = ∅ := by
  ext ⟨u, v⟩
  simp only [mem_offDiagSupport_iff, mem_empty_iff_false, iff_false, not_and]
  exact fun hxu huv hvy _ ↦ h (lt_of_le_of_lt hxu (lt_of_lt_of_le huv hvy))

end Carrier

/-! ### 2. Additive and Ground-Scalar Structure -/

section Zero

variable {R X : Type*} [Zero R] [PartialOrder X]

/-- Zero element of `FinitaryIncidenceAlgebra R X`. -/
instance instZero : Zero (FinitaryIncidenceAlgebra R X) :=
  ⟨⟨0, fun _ _ ↦ by simp [IncidenceAlgebra.zero_apply]⟩⟩

/-- `FinitaryIncidenceAlgebra R X` is inhabited by `0`. -/
instance instInhabited : Inhabited (FinitaryIncidenceAlgebra R X) := ⟨0⟩

@[simp] theorem toIncidenceAlgebra_zero :
    (0 : FinitaryIncidenceAlgebra R X).toIncidenceAlgebra = 0 := rfl

@[simp, grind =] theorem zero_apply (x y : X) : (0 : FinitaryIncidenceAlgebra R X) x y = 0 := rfl

@[simp] theorem offDiagSupport_zero (x y : X) :
    (0 : FinitaryIncidenceAlgebra R X).offDiagSupport x y = ∅ := by
  ext; simp [mem_offDiagSupport_iff]

/-- `FinitaryIncidenceAlgebra R X` is a subsingleton when `R` is a subsingleton. -/
instance instSubsingleton [Subsingleton R] : Subsingleton (FinitaryIncidenceAlgebra R X) :=
  ⟨fun _ _ ↦ ext fun _ _ _ ↦ Subsingleton.elim _ _⟩

/-- `FinitaryIncidenceAlgebra R X` is a subsingleton when `X` is empty. -/
instance instSubsingletonOfIsEmpty [IsEmpty X] : Subsingleton (FinitaryIncidenceAlgebra R X) :=
  ⟨fun _ _ ↦ ext fun a ↦ isEmptyElim a⟩

end Zero

section Add

variable {R X : Type*} [AddZeroClass R] [PartialOrder X]

/-- Pointwise addition on `FinitaryIncidenceAlgebra R X`. -/
instance instAdd : Add (FinitaryIncidenceAlgebra R X) where
  add f g :=
    ⟨f.toIncidenceAlgebra + g.toIncidenceAlgebra, fun x y ↦
      ((f.finite_offDiagSupport x y).union (g.finite_offDiagSupport x y)).subset fun p hp ↦ by
        rcases hp with ⟨hxp, hlt, hpy, hne⟩
        by_contra hmem
        simp only [mem_union, mem_offDiagSupport_iff, not_or, not_and, not_not] at hmem
        exact hne (by simp [IncidenceAlgebra.add_apply, hmem.1 hxp hlt hpy, hmem.2 hxp hlt hpy])⟩

@[simp] theorem toIncidenceAlgebra_add (f g : FinitaryIncidenceAlgebra R X) :
    (f + g).toIncidenceAlgebra = f.toIncidenceAlgebra + g.toIncidenceAlgebra := rfl

@[simp, grind =] theorem add_apply (f g : FinitaryIncidenceAlgebra R X) (x y : X) :
    (f + g) x y = f x y + g x y := rfl

end Add

section SMul

variable {M R X : Type*} [Zero R] [PartialOrder X]

/-- Pointwise scalar action of `M` on `FinitaryIncidenceAlgebra R X`. -/
instance instSMulZeroClass [SMulZeroClass M R] :
    SMulZeroClass M (FinitaryIncidenceAlgebra R X) where
  smul c f :=
    ⟨c • f.toIncidenceAlgebra, fun x y ↦
      (f.finite_offDiagSupport x y).subset fun p hp ↦
        ⟨hp.1, hp.2.1, hp.2.2.1, fun h0 ↦
          hp.2.2.2 (by simp [IncidenceAlgebra.constSMul_apply, h0])⟩⟩
  smul_zero c := by ext; exact smul_zero c

@[simp] theorem toIncidenceAlgebra_smul [SMulZeroClass M R] (c : M)
    (f : FinitaryIncidenceAlgebra R X) :
    (c • f).toIncidenceAlgebra = c • f.toIncidenceAlgebra := rfl

@[simp, grind =] theorem smul_apply [SMulZeroClass M R] (c : M)
    (f : FinitaryIncidenceAlgebra R X) (x y : X) : (c • f) x y = c • f x y := rfl

/-- `SMulWithZero` instance on `FinitaryIncidenceAlgebra R X` from pointwise scalar
multiplication. -/
instance instSMulWithZero [Zero M] [SMulWithZero M R] :
    SMulWithZero M (FinitaryIncidenceAlgebra R X) :=
  toIncidenceAlgebra_injective.smulWithZero
    ⟨toIncidenceAlgebra, toIncidenceAlgebra_zero⟩ toIncidenceAlgebra_smul

end SMul

section AddMonoid

variable {R X : Type*} [PartialOrder X]

/-- `AddMonoid` structure on `FinitaryIncidenceAlgebra R X`. -/
instance instAddMonoid [AddMonoid R] : AddMonoid (FinitaryIncidenceAlgebra R X) :=
  toIncidenceAlgebra_injective.addMonoid _ toIncidenceAlgebra_zero toIncidenceAlgebra_add
    fun _ _ ↦ rfl

/-- `AddCommMonoid` structure on `FinitaryIncidenceAlgebra R X`. -/
instance instAddCommMonoid [AddCommMonoid R] : AddCommMonoid (FinitaryIncidenceAlgebra R X) :=
  toIncidenceAlgebra_injective.addCommMonoid _ toIncidenceAlgebra_zero toIncidenceAlgebra_add
    fun _ _ ↦ rfl

end AddMonoid

section AddGroup

variable {R X : Type*} [AddGroup R] [PartialOrder X]

/-- Pointwise negation on `FinitaryIncidenceAlgebra R X`. -/
instance instNeg : Neg (FinitaryIncidenceAlgebra R X) where
  neg f :=
    ⟨-f.toIncidenceAlgebra, fun x y ↦
      (f.finite_offDiagSupport x y).subset fun p hp ↦
        ⟨hp.1, hp.2.1, hp.2.2.1, fun h0 ↦ hp.2.2.2 (by simp [IncidenceAlgebra.neg_apply, h0])⟩⟩

/-- Pointwise subtraction on `FinitaryIncidenceAlgebra R X`. -/
instance instSub : Sub (FinitaryIncidenceAlgebra R X) where
  sub f g :=
    ⟨f.toIncidenceAlgebra - g.toIncidenceAlgebra, fun x y ↦
      ((f.finite_offDiagSupport x y).union (g.finite_offDiagSupport x y)).subset fun p hp ↦ by
        rcases hp with ⟨hxp, hlt, hpy, hne⟩
        by_contra hmem
        simp only [mem_union, mem_offDiagSupport_iff, not_or, not_and, not_not] at hmem
        exact hne (by simp [IncidenceAlgebra.sub_apply, hmem.1 hxp hlt hpy, hmem.2 hxp hlt hpy])⟩

@[simp] theorem toIncidenceAlgebra_neg (f : FinitaryIncidenceAlgebra R X) :
    (-f).toIncidenceAlgebra = -f.toIncidenceAlgebra := rfl

@[simp, grind =] theorem neg_apply (f : FinitaryIncidenceAlgebra R X) (x y : X) :
    (-f) x y = -f x y := rfl

@[simp] theorem toIncidenceAlgebra_sub (f g : FinitaryIncidenceAlgebra R X) :
    (f - g).toIncidenceAlgebra = f.toIncidenceAlgebra - g.toIncidenceAlgebra := rfl

@[simp, grind =] theorem sub_apply (f g : FinitaryIncidenceAlgebra R X) (x y : X) :
    (f - g) x y = f x y - g x y := rfl

/-- `AddGroup` structure on `FinitaryIncidenceAlgebra R X`. -/
instance instAddGroup : AddGroup (FinitaryIncidenceAlgebra R X) :=
  toIncidenceAlgebra_injective.addGroup _ toIncidenceAlgebra_zero toIncidenceAlgebra_add
    toIncidenceAlgebra_neg toIncidenceAlgebra_sub (fun _ _ ↦ rfl) fun _ _ ↦ rfl

end AddGroup

/-- `AddCommGroup` structure on `FinitaryIncidenceAlgebra R X`. -/
instance instAddCommGroup {R X : Type*} [AddCommGroup R] [PartialOrder X] :
    AddCommGroup (FinitaryIncidenceAlgebra R X) :=
  toIncidenceAlgebra_injective.addCommGroup _ toIncidenceAlgebra_zero toIncidenceAlgebra_add
    toIncidenceAlgebra_neg toIncidenceAlgebra_sub (fun _ _ ↦ rfl) fun _ _ ↦ rfl

section Module

variable {K S R X : Type*} [PartialOrder X]

/-- `DistribMulAction` of `K` on `FinitaryIncidenceAlgebra R X`. -/
instance instDistribMulAction [Monoid K] [AddMonoid R] [DistribMulAction K R] :
    DistribMulAction K (FinitaryIncidenceAlgebra R X) where
  __ := instSMulZeroClass
  one_smul f := ext fun x y _ ↦ one_smul K (f x y)
  mul_smul c d f := ext fun x y _ ↦ mul_smul c d (f x y)
  smul_add c f g := ext fun x y _ ↦ smul_add c (f x y) (g x y)

/-- `Module` structure of `K` on `FinitaryIncidenceAlgebra R X`. -/
instance instModule [Semiring K] [AddCommMonoid R] [Module K R] :
    Module K (FinitaryIncidenceAlgebra R X) :=
  toIncidenceAlgebra_injective.module K
    ⟨⟨toIncidenceAlgebra, toIncidenceAlgebra_zero⟩, toIncidenceAlgebra_add⟩
    toIncidenceAlgebra_smul

/-- Ground scalar tower on `FinitaryIncidenceAlgebra R X`. -/
instance instIsScalarTower [Zero R] [SMul K S] [SMulZeroClass K R] [SMulZeroClass S R]
    [IsScalarTower K S R] : IsScalarTower K S (FinitaryIncidenceAlgebra R X) where
  smul_assoc c s f := ext fun x y _ ↦ smul_assoc c s (f x y)

/-- Commuting ground scalar actions on `FinitaryIncidenceAlgebra R X`. -/
instance instSMulCommClass [Zero R] [SMulZeroClass K R] [SMulZeroClass S R]
    [SMulCommClass K S R] : SMulCommClass K S (FinitaryIncidenceAlgebra R X) where
  smul_comm c s f := ext fun x y _ ↦ smul_comm c s (f x y)

/-- Central ground scalar action on `FinitaryIncidenceAlgebra R X`. -/
instance instIsCentralScalar [Zero R] [SMulZeroClass K R] [SMulZeroClass Kᵐᵒᵖ R]
    [IsCentralScalar K R] : IsCentralScalar K (FinitaryIncidenceAlgebra R X) where
  op_smul_eq_smul c f := ext fun x y _ ↦ op_smul_eq_smul c (f x y)

/-- Canonical inclusion $FI(X, R) \hookrightarrow I(X, R)$ bundled as an additive monoid
homomorphism. -/
@[expose] def toIncidenceAlgebraAddMonoidHom [AddCommMonoid R] :
    FinitaryIncidenceAlgebra R X →+ IncidenceAlgebra R X where
  toFun := toIncidenceAlgebra
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp, grind =]
theorem toIncidenceAlgebraAddMonoidHom_apply [AddCommMonoid R] (f : FinitaryIncidenceAlgebra R X) :
    toIncidenceAlgebraAddMonoidHom f = f.toIncidenceAlgebra := rfl

/-- Canonical inclusion $FI(X, R) \hookrightarrow I(X, R)$ bundled as a $K$-linear map. -/
@[expose] def toIncidenceAlgebraLinearMap (K : Type*) [Semiring K] [AddCommMonoid R] [Module K R] :
    FinitaryIncidenceAlgebra R X →ₗ[K] IncidenceAlgebra R X where
  toFun := toIncidenceAlgebra
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =]
theorem toIncidenceAlgebraLinearMap_apply (K : Type*) [Semiring K] [AddCommMonoid R] [Module K R]
    (f : FinitaryIncidenceAlgebra R X) :
    toIncidenceAlgebraLinearMap K f = f.toIncidenceAlgebra := rfl

end Module

/-! ### 3. Diagonal Elements, Kronecker Delta, and Standard Matrix Units -/

section DiagAndUnits

variable {R X : Type*} [PartialOrder X]

/-- The diagonal element $\mathrm{diag}(d) \in FI(X, R)$ associated to $d : X \to R$, taking
value $d(x)$ at $(x, x)$ and $0$ off the diagonal. -/
@[expose] noncomputable def diag [Zero R] (d : X → R) : FinitaryIncidenceAlgebra R X where
  toFun x y := by classical exact if x = y then d x else 0
  eq_zero_of_not_le' _ _ hab := by classical exact ite_eq_right fun h ↦ hab h.le
  finite_offDiagSupport' _ _ := finite_empty.subset fun _ hp ↦ by
    classical exact hp.2.2.2 (ite_eq_right hp.2.1.ne)

theorem diag_apply [Zero R] (d : X → R) (x y : X) [Decidable (x = y)] :
    diag d x y = if x = y then d x else 0 := by
  dsimp [diag]; congr

@[simp, grind =] theorem diag_apply_self [Zero R] (d : X → R) (x : X) : diag d x x = d x := by
  classical rw [diag_apply, ite_eq_left rfl]

theorem diag_apply_of_ne [Zero R] (d : X → R) {x y : X} (h : x ≠ y) : diag d x y = 0 := by
  classical rw [diag_apply, ite_eq_right h]

@[simp] theorem offDiagSupport_diag [Zero R] (d : X → R) (x y : X) :
    (diag d).offDiagSupport x y = ∅ := by
  ext ⟨u, v⟩
  simp only [mem_offDiagSupport_iff, mem_empty_iff_false, iff_false, not_and]
  exact fun _ huv _ ↦ not_not.mpr (diag_apply_of_ne d huv.ne)

/-- `diag` is unconditionally injective. -/
theorem diag_injective [Zero R] : Injective (diag : (X → R) → FinitaryIncidenceAlgebra R X) :=
  fun _ _ h ↦ funext fun x ↦ by
    simpa using congrArg (fun f : FinitaryIncidenceAlgebra R X ↦ f x x) h

@[simp] theorem diag_zero [Zero R] : diag (0 : X → R) = 0 := by
  ext x y _; classical simp [diag_apply]

@[simp] theorem diag_add [AddZeroClass R] (d₁ d₂ : X → R) : diag (d₁ + d₂) = diag d₁ + diag d₂ := by
  ext x y _; classical by_cases h : x = y <;> simp [diag_apply, h]

@[simp] theorem diag_neg [AddGroup R] (d : X → R) : diag (-d) = -diag d := by
  ext x y _; classical by_cases h : x = y <;> simp [diag_apply, h]

@[simp] theorem diag_sub [AddGroup R] (d₁ d₂ : X → R) : diag (d₁ - d₂) = diag d₁ - diag d₂ := by
  ext x y _; classical by_cases h : x = y <;> simp [diag_apply, h]

@[simp] theorem diag_smul {M : Type*} [Zero R] [SMulZeroClass M R] (c : M) (d : X → R) :
    diag (c • d) = c • diag d := by
  ext x y _; classical by_cases h : x = y <;> simp [diag_apply, h]

/-- Multiplicative identity $\delta = \mathrm{diag}(x \mapsto 1)$ of
`FinitaryIncidenceAlgebra R X`. -/
noncomputable instance instOne [Zero R] [One R] : One (FinitaryIncidenceAlgebra R X) :=
  ⟨diag fun _ ↦ 1⟩

theorem one_def [Zero R] [One R] : (1 : FinitaryIncidenceAlgebra R X) = diag fun _ ↦ 1 := rfl

@[simp] theorem diag_one [Zero R] [One R] : diag (1 : X → R) = 1 := rfl

theorem one_apply [Zero R] [One R] (x y : X) [Decidable (x = y)] :
    (1 : FinitaryIncidenceAlgebra R X) x y = if x = y then 1 else 0 :=
  diag_apply (fun _ ↦ 1) x y

@[simp, grind =] theorem one_apply_self [Zero R] [One R] (x : X) :
    (1 : FinitaryIncidenceAlgebra R X) x x = 1 := diag_apply_self (fun _ ↦ 1) x

theorem one_apply_of_ne [Zero R] [One R] {x y : X} (h : x ≠ y) :
    (1 : FinitaryIncidenceAlgebra R X) x y = 0 := diag_apply_of_ne (fun _ ↦ 1) h

@[simp] theorem offDiagSupport_one [Zero R] [One R] (x y : X) :
    (1 : FinitaryIncidenceAlgebra R X).offDiagSupport x y = ∅ :=
  offDiagSupport_diag (fun _ ↦ 1) x y

/-- `FinitaryIncidenceAlgebra R X` is nontrivial whenever `R` is nontrivial and `X` is nonempty. -/
instance instNontrivial [Zero R] [Nontrivial R] [Nonempty X] :
    Nontrivial (FinitaryIncidenceAlgebra R X) := by
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨a, b, hab⟩ := exists_pair_ne R
  refine ⟨diag (fun _ ↦ a), diag (fun _ ↦ b), fun h ↦ hab ?_⟩
  simpa using congrArg (fun f : FinitaryIncidenceAlgebra R X ↦ f x x) h

/-- Single-entry finitary element supported on `(x, y)` when `x ≤ y`, with entry `r` at `(x, y)`
and `0` elsewhere (and identically `0` when `¬ x ≤ y`). -/
@[expose] noncomputable def single [Zero R] (x y : X) (r : R) : FinitaryIncidenceAlgebra R X where
  toFun u v := by classical exact if x ≤ y ∧ u = x ∧ v = y then r else 0
  eq_zero_of_not_le' _ _ huv := by
    classical exact ite_eq_right fun ⟨hxy, hux, hvy⟩ ↦ huv (hux ▸ hvy ▸ hxy)
  finite_offDiagSupport' _ _ := (finite_singleton (x, y)).subset fun p hp ↦ by
    classical
    have hne : (if x ≤ y ∧ p.1 = x ∧ p.2 = y then r else 0) ≠ 0 := hp.2.2.2
    split_ifs at hne with h
    · exact Prod.ext h.2.1 h.2.2
    · exact absurd rfl hne

theorem single_apply [Zero R] (x y : X) (r : R) (u v : X)
    [Decidable (x ≤ y ∧ u = x ∧ v = y)] :
    single x y r u v = if x ≤ y ∧ u = x ∧ v = y then r else 0 := by
  dsimp [single]; congr

theorem single_apply_of_le [Zero R] {x y : X} (hxy : x ≤ y) (r : R) (u v : X)
    [Decidable (u = x ∧ v = y)] :
    single x y r u v = if u = x ∧ v = y then r else 0 := by
  classical simp [single_apply, hxy]

@[simp, grind =]
theorem single_apply_self [Zero R] {x y : X} (hxy : x ≤ y) (r : R) :
    single x y r x y = r := by
  classical simp [single_apply, hxy]

@[simp]
theorem single_eq_zero_of_not_le [Zero R] {x y : X} (hxy : ¬ x ≤ y) (r : R) :
    single x y r = 0 := by
  ext u v _; classical simp [single_apply, hxy]

theorem single_apply_of_ne [Zero R] {x y u v : X} (r : R) (h : (u, v) ≠ (x, y)) :
    single x y r u v = 0 := by
  classical rw [single_apply, ite_eq_right]; rintro ⟨_, rfl, rfl⟩; exact h rfl

theorem single_apply_of_ne_left [Zero R] {x y u v : X} (r : R) (h : u ≠ x) :
    single x y r u v = 0 :=
  single_apply_of_ne r fun hp ↦ h (congrArg Prod.fst hp)

theorem single_apply_of_ne_right [Zero R] {x y u v : X} (r : R) (h : v ≠ y) :
    single x y r u v = 0 :=
  single_apply_of_ne r fun hp ↦ h (congrArg Prod.snd hp)

@[simp, grind =]
theorem single_zero [Zero R] (x y : X) : single x y (0 : R) = 0 := by
  ext u v _; classical simp [single_apply]

theorem single_add [AddZeroClass R] (x y : X) (r s : R) :
    single x y (r + s) = single x y r + single x y s := by
  ext u v _; classical by_cases h : x ≤ y ∧ u = x ∧ v = y <;> simp [single_apply, h]

theorem single_neg [AddGroup R] (x y : X) (r : R) :
    single x y (-r) = -single x y r := by
  ext u v _; classical by_cases h : x ≤ y ∧ u = x ∧ v = y <;> simp [single_apply, h]

theorem single_sub [AddGroup R] (x y : X) (r s : R) :
    single x y (r - s) = single x y r - single x y s := by
  ext u v _; classical by_cases h : x ≤ y ∧ u = x ∧ v = y <;> simp [single_apply, h]

theorem smul_single {M : Type*} [Zero R] [SMulZeroClass M R] (c : M) (x y : X) (r : R) :
    c • single x y r = single x y (c • r) := by
  ext u v _; classical by_cases h : x ≤ y ∧ u = x ∧ v = y <;> simp [single_apply, h]

/-- Standard matrix unit $e_{xy} \in FI(X, R)$, equal to `1` at `(x, y)` when `x ≤ y` and `0`
elsewhere. -/
@[expose] noncomputable def stdUnit [Zero R] [One R] (x y : X) : FinitaryIncidenceAlgebra R X :=
  single x y 1

theorem stdUnit_def [Zero R] [One R] (x y : X) :
    (stdUnit x y : FinitaryIncidenceAlgebra R X) = single x y 1 := rfl

theorem stdUnit_apply [Zero R] [One R] (x y u v : X)
    [Decidable (x ≤ y ∧ u = x ∧ v = y)] :
    (stdUnit x y : FinitaryIncidenceAlgebra R X) u v =
      if x ≤ y ∧ u = x ∧ v = y then 1 else 0 :=
  single_apply x y 1 u v

@[simp, grind =]
theorem stdUnit_apply_self [Zero R] [One R] {x y : X} (hxy : x ≤ y) :
    (stdUnit x y : FinitaryIncidenceAlgebra R X) x y = 1 :=
  single_apply_self hxy 1

theorem stdUnit_same_apply_self [Zero R] [One R] (x : X) :
    (stdUnit x x : FinitaryIncidenceAlgebra R X) x x = 1 :=
  stdUnit_apply_self le_rfl

@[simp]
theorem stdUnit_eq_zero_of_not_le [Zero R] [One R] {x y : X} (hxy : ¬ x ≤ y) :
    (stdUnit x y : FinitaryIncidenceAlgebra R X) = 0 :=
  single_eq_zero_of_not_le hxy 1

theorem stdUnit_apply_of_ne [Zero R] [One R] {x y u v : X} (h : (u, v) ≠ (x, y)) :
    (stdUnit x y : FinitaryIncidenceAlgebra R X) u v = 0 :=
  single_apply_of_ne 1 h

theorem stdUnit_apply_of_ne_left [Zero R] [One R] {x y u v : X} (h : u ≠ x) :
    (stdUnit x y : FinitaryIncidenceAlgebra R X) u v = 0 :=
  single_apply_of_ne_left 1 h

theorem stdUnit_apply_of_ne_right [Zero R] [One R] {x y u v : X} (h : v ≠ y) :
    (stdUnit x y : FinitaryIncidenceAlgebra R X) u v = 0 :=
  single_apply_of_ne_right 1 h

@[simp]
theorem smul_stdUnit_eq_single [MulZeroOneClass R] (r : R) (x y : X) :
    r • (stdUnit x y : FinitaryIncidenceAlgebra R X) = single x y r := by
  rw [stdUnit_def, smul_single, smul_eq_mul, mul_one]

/-- Diagonal vertex idempotent $e_x := e_{xx} \in FI(X, R)$ at a vertex $x \in X$. -/
noncomputable abbrev vertexIdem [Zero R] [One R] (x : X) : FinitaryIncidenceAlgebra R X :=
  stdUnit x x

theorem vertexIdem_apply_self [Zero R] [One R] (x : X) :
    (vertexIdem x : FinitaryIncidenceAlgebra R X) x x = 1 :=
  stdUnit_same_apply_self x

theorem vertexIdem_apply_of_ne [Zero R] [One R] {x u v : X} (h : (u, v) ≠ (x, x)) :
    (vertexIdem x : FinitaryIncidenceAlgebra R X) u v = 0 :=
  stdUnit_apply_of_ne h

end DiagAndUnits

end FinitaryIncidenceAlgebra

namespace IncidenceAlgebra

/-- Kronecker delta element $\delta \in I(X, R)$, defined without `[DecidableEq X]` via the
inclusion of `1 : FinitaryIncidenceAlgebra R X`. -/
@[expose]
noncomputable def delta (R X : Type*) [Zero R] [One R] [PartialOrder X] :
    _root_.IncidenceAlgebra R X :=
  (1 : FinitaryIncidenceAlgebra R X).toIncidenceAlgebra

theorem delta_def (R X : Type*) [Zero R] [One R] [PartialOrder X] :
    delta R X = (1 : FinitaryIncidenceAlgebra R X).toIncidenceAlgebra := rfl

theorem delta_apply {R X : Type*} [Zero R] [One R] [PartialOrder X] (x y : X)
    [Decidable (x = y)] : delta R X x y = if x = y then 1 else 0 :=
  FinitaryIncidenceAlgebra.one_apply x y

@[simp, grind =]
theorem delta_apply_self {R X : Type*} [Zero R] [One R] [PartialOrder X] (x : X) :
    delta R X x x = 1 :=
  FinitaryIncidenceAlgebra.one_apply_self x

theorem delta_apply_of_ne {R X : Type*} [Zero R] [One R] [PartialOrder X] {x y : X}
    (h : x ≠ y) : delta R X x y = 0 :=
  FinitaryIncidenceAlgebra.one_apply_of_ne h

/-- Under `[DecidableEq X]`, `PaperLib.IncidenceAlgebra.delta R X` coincides with `1`. -/
theorem delta_eq_one {R X : Type*} [Zero R] [One R] [PartialOrder X] [DecidableEq X] :
    delta R X = 1 := by
  ext x y _; rw [delta_apply, _root_.IncidenceAlgebra.one_apply]

/-- Pointwise central ground scalar action on `IncidenceAlgebra M X`. -/
instance instIsCentralScalarRight {K M X : Type*} [Zero M] [LE X]
    [SMulZeroClass K M] [SMulZeroClass Kᵐᵒᵖ M] [IsCentralScalar K M] :
    IsCentralScalar K (_root_.IncidenceAlgebra M X) where
  op_smul_eq_smul c m := _root_.IncidenceAlgebra.ext fun x y _ ↦ op_smul_eq_smul c (m x y)

end IncidenceAlgebra

namespace FinitaryIncidenceAlgebra

theorem toIncidenceAlgebra_one {R X : Type*} [Zero R] [One R] [PartialOrder X] :
    (1 : FinitaryIncidenceAlgebra R X).toIncidenceAlgebra = IncidenceAlgebra.delta R X := rfl

/-! ### 4. Finite-Support Lemmas, Convolution Algebra, and Bimodule Structure -/

section FiniteSupport

variable {R M X : Type*} [Zero R] [PartialOrder X]

/-- For `f : FinitaryIncidenceAlgebra R X` and `x, y : X`, only finitely many `z` in `[x, y]`
satisfy `f x z ≠ 0`. -/
theorem finite_Icc_ne_zero_right (f : FinitaryIncidenceAlgebra R X) (x y : X) :
    {z : X | x ≤ z ∧ z ≤ y ∧ f x z ≠ 0}.Finite := by
  refine ((finite_singleton x).union ((f.finite_offDiagSupport x y).image Prod.snd)).subset ?_
  rintro z ⟨hxz, hzy, hne⟩
  rcases eq_or_lt_of_le hxz with rfl | hlt
  · exact Or.inl rfl
  · exact Or.inr ⟨(x, z), ⟨le_rfl, hlt, hzy, hne⟩, rfl⟩

/-- For `f : FinitaryIncidenceAlgebra R X` and `x, y : X`, only finitely many `z` in `[x, y]`
satisfy `f z y ≠ 0`. -/
theorem finite_Icc_ne_zero_left (f : FinitaryIncidenceAlgebra R X) (x y : X) :
    {z : X | x ≤ z ∧ z ≤ y ∧ f z y ≠ 0}.Finite := by
  refine ((finite_singleton y).union ((f.finite_offDiagSupport x y).image Prod.fst)).subset ?_
  rintro z ⟨hxz, hzy, hne⟩
  rcases eq_or_lt_of_le hzy with rfl | hlt
  · exact Or.inl rfl
  · exact Or.inr ⟨(z, y), ⟨hxz, hlt, le_rfl, hne⟩, rfl⟩

/-- Left convolution summands `z ↦ f x z • m z y` have finite support for any
`f : FinitaryIncidenceAlgebra R X` and `m : IncidenceAlgebra M X`. -/
theorem finite_support_smul [Zero M] [SMulWithZero R M] (f : FinitaryIncidenceAlgebra R X)
    (m : IncidenceAlgebra M X) (x y : X) :
    {z : X | f x z • m z y ≠ 0}.Finite := by
  refine (f.finite_Icc_ne_zero_right x y).subset fun z hz ↦ ?_
  have hfxz : f x z ≠ 0 := fun h0 ↦ hz (by rw [h0, zero_smul])
  have hmzy : m z y ≠ 0 := fun h0 ↦ hz (by rw [h0, smul_zero])
  exact ⟨f.le_of_ne_zero hfxz, m.le_of_ne_zero hmzy, hfxz⟩

/-- Right convolution summands `z ↦ MulOpposite.op (f z y) • m x z` have finite support for any
`f : FinitaryIncidenceAlgebra R X` and `m : IncidenceAlgebra M X`. -/
theorem finite_support_op_smul [Zero M] [SMulWithZero Rᵐᵒᵖ M] (f : FinitaryIncidenceAlgebra R X)
    (m : IncidenceAlgebra M X) (x y : X) :
    {z : X | MulOpposite.op (f z y) • m x z ≠ 0}.Finite := by
  refine (f.finite_Icc_ne_zero_left x y).subset fun z hz ↦ ?_
  have hfzy : f z y ≠ 0 := fun h0 ↦ hz (by rw [h0, MulOpposite.op_zero, zero_smul])
  have hmxz : m x z ≠ 0 := fun h0 ↦ hz (by rw [h0, smul_zero])
  exact ⟨m.le_of_ne_zero hmxz, f.le_of_ne_zero hfzy, hfzy⟩

private theorem finite_double_right {S : Type*} [Zero S] (f : FinitaryIncidenceAlgebra R X)
    (g : FinitaryIncidenceAlgebra S X) (x y : X) :
    {p : X × X | x ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ y ∧ f x p.1 ≠ 0 ∧ g p.1 p.2 ≠ 0}.Finite := by
  let A := {z : X | x ≤ z ∧ z ≤ y ∧ f x z ≠ 0}
  have hA : A.Finite := f.finite_Icc_ne_zero_right x y
  refine (hA.prod (hA.union ((g.finite_offDiagSupport x y).image Prod.snd))).subset ?_
  rintro ⟨z, w⟩ ⟨hxz, hzw, hwy, hfxz, hgzw⟩
  have hzw' : z ≤ w := hzw
  have hzA : z ∈ A := ⟨hxz, hzw'.trans hwy, hfxz⟩
  rcases eq_or_lt_of_le hzw' with rfl | hlt
  · exact ⟨hzA, Or.inl hzA⟩
  · exact ⟨hzA, Or.inr ⟨(z, w), ⟨hxz, hlt, hwy, hgzw⟩, rfl⟩⟩

private theorem finite_double_left {S : Type*} [Zero S] (f : FinitaryIncidenceAlgebra R X)
    (g : FinitaryIncidenceAlgebra S X) (x y : X) :
    {p : X × X | x ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ y ∧ f p.1 p.2 ≠ 0 ∧ g p.2 y ≠ 0}.Finite := by
  let C := {w : X | x ≤ w ∧ w ≤ y ∧ g w y ≠ 0}
  have hC : C.Finite := g.finite_Icc_ne_zero_left x y
  refine ((hC.union ((f.finite_offDiagSupport x y).image Prod.fst)).prod hC).subset ?_
  rintro ⟨z, w⟩ ⟨hxz, hzw, hwy, hfzw, hgwy⟩
  have hzw' : z ≤ w := hzw
  have hwC : w ∈ C := ⟨hxz.trans hzw', hwy, hgwy⟩
  rcases eq_or_lt_of_le hzw' with rfl | hlt
  · exact ⟨Or.inl hwC, hwC⟩
  · exact ⟨Or.inr ⟨(z, w), ⟨hxz, hlt, hwy, hfzw⟩, rfl⟩, hwC⟩

end FiniteSupport

section Mul

variable {R X : Type*} [PartialOrder X]

/-- Convolution multiplication $(f * g)(x, y) = \sum_{z} f(x, z) g(z, y)$ on
`FinitaryIncidenceAlgebra R X`. -/
noncomputable instance instMul [NonUnitalNonAssocSemiring R] :
    Mul (FinitaryIncidenceAlgebra R X) where
  mul f g :=
    { toFun x y := ∑ᶠ z : X, f x z * g z y
      eq_zero_of_not_le' x y hxy := finsum_eq_zero_of_forall_eq_zero fun z ↦ by
        by_contra hne
        exact hxy ((f.le_of_ne_zero (left_ne_zero_of_mul hne)).trans
          (g.le_of_ne_zero (right_ne_zero_of_mul hne)))
      finite_offDiagSupport' x y := by
        let S₁ := f.offDiagSupport x y
        let S₂ := g.offDiagSupport x y
        have hfin : (S₁ ∪ S₂ ∪ (Prod.fst '' S₁) ×ˢ (Prod.snd '' S₂)).Finite :=
          ((f.finite_offDiagSupport x y).union (g.finite_offDiagSupport x y)).union
            (((f.finite_offDiagSupport x y).image Prod.fst).prod
              ((g.finite_offDiagSupport x y).image Prod.snd))
        refine hfin.subset ?_
        rintro ⟨u, v⟩ ⟨hxu, huv, hvy, hsum⟩
        have hsum' : (∑ᶠ z : X, f u z * g z v) ≠ 0 := hsum
        have hex : ∃ z : X, f u z * g z v ≠ 0 := by
          by_contra! hall; exact hsum' (finsum_eq_zero_of_forall_eq_zero hall)
        obtain ⟨z, hfz⟩ := hex
        have hfuz : f u z ≠ 0 := left_ne_zero_of_mul hfz
        have hgzv : g z v ≠ 0 := right_ne_zero_of_mul hfz
        have huz : u ≤ z := f.le_of_ne_zero hfuz
        have hzv : z ≤ v := g.le_of_ne_zero hgzv
        rcases eq_or_lt_of_le huz with rfl | hlt₁
        · exact Or.inl (Or.inr ⟨hxu, huv, hvy, hgzv⟩)
        · rcases eq_or_lt_of_le hzv with rfl | hlt₂
          · exact Or.inl (Or.inl ⟨hxu, hlt₁, hvy, hfuz⟩)
          · exact Or.inr ⟨⟨(u, z), ⟨hxu, hlt₁, hzv.trans hvy, hfuz⟩, rfl⟩,
              ⟨(z, v), ⟨hxu.trans huz, hlt₂, hvy, hgzv⟩, rfl⟩⟩ }

theorem mul_apply [NonUnitalNonAssocSemiring R] (f g : FinitaryIncidenceAlgebra R X)
    (x y : X) : (f * g) x y = ∑ᶠ z : X, f x z * g z y := rfl

/-- Convolution product written as a finite sum over the closed interval `Set.Icc x y`. -/
theorem mul_apply_eq_finsum_Icc [NonUnitalNonAssocSemiring R]
    (f g : FinitaryIncidenceAlgebra R X) (x y : X) :
    (f * g) x y = ∑ᶠ z ∈ Set.Icc x y, f x z * g z y := by
  rw [mul_apply, ← finsum_mem_univ]; symm
  refine finsum_mem_inter_support_eq' (fun z ↦ f x z * g z y) (Set.Icc x y) Set.univ fun z hz ↦ ?_
  rw [mem_support] at hz
  simp only [mem_Icc, mem_univ, iff_true]
  exact ⟨f.le_of_ne_zero (left_ne_zero_of_mul hz), g.le_of_ne_zero (right_ne_zero_of_mul hz)⟩

/-- Convolution summands `z ↦ f x z * g z y` have finite support. -/
theorem finite_support_mul [MulZeroClass R] (f g : FinitaryIncidenceAlgebra R X) (x y : X) :
    {z : X | f x z * g z y ≠ 0}.Finite :=
  finite_support_smul f g.toIncidenceAlgebra x y

@[simp, grind =]
theorem mul_apply_self [NonUnitalNonAssocSemiring R] (f g : FinitaryIncidenceAlgebra R X)
    (x : X) : (f * g) x x = f x x * g x x := by
  rw [mul_apply]
  refine finsum_eq_single _ x fun z hz ↦ ?_
  by_contra hne
  exact hz (le_antisymm (g.le_of_ne_zero (right_ne_zero_of_mul hne))
    (f.le_of_ne_zero (left_ne_zero_of_mul hne)))

theorem diag_mul_apply [NonUnitalNonAssocSemiring R] (d : X → R)
    (f : FinitaryIncidenceAlgebra R X) (x y : X) :
    (diag d * f) x y = d x * f x y := by
  rw [mul_apply, finsum_eq_single _ x]
  · rw [diag_apply_self]
  · intro z hz; simp [diag_apply_of_ne d hz.symm]

theorem mul_diag_apply [NonUnitalNonAssocSemiring R] (f : FinitaryIncidenceAlgebra R X)
    (d : X → R) (x y : X) :
    (f * diag d) x y = f x y * d y := by
  rw [mul_apply, finsum_eq_single _ y]
  · rw [diag_apply_self]
  · intro z hz; simp [diag_apply_of_ne d hz]

@[simp]
theorem diag_mul [NonUnitalNonAssocSemiring R] (d₁ d₂ : X → R) :
    diag d₁ * diag d₂ = diag (d₁ * d₂) := by
  ext x y _; rw [diag_mul_apply]; classical simp [diag_apply]

/-- Associative unital `Semiring` structure on `FinitaryIncidenceAlgebra R X`. -/
noncomputable instance instSemiring [Semiring R] : Semiring (FinitaryIncidenceAlgebra R X) where
  __ := instAddCommMonoid
  natCast n := diag fun _ ↦ (n : R)
  natCast_zero := by ext x y _; classical simp [diag_apply]
  natCast_succ n := by ext x y _; classical by_cases h : x = y <;> simp [one_def, diag_apply, h]
  zero_mul f := ext fun x y _ ↦ by simp [mul_apply]
  mul_zero f := ext fun x y _ ↦ by simp [mul_apply]
  left_distrib f g h := ext fun x y _ ↦ by
    simp only [mul_apply, add_apply, mul_add]
    exact finsum_add_distrib (finite_support_mul f g x y) (finite_support_mul f h x y)
  right_distrib f g h := ext fun x y _ ↦ by
    simp only [mul_apply, add_apply, add_mul]
    exact finsum_add_distrib (finite_support_mul f h x y) (finite_support_mul g h x y)
  one_mul f := ext fun x y _ ↦ by rw [one_def, diag_mul_apply, one_mul]
  mul_one f := ext fun x y _ ↦ by rw [one_def, mul_diag_apply, mul_one]
  mul_assoc f g h := ext fun x y _ ↦ by
    simp only [mul_apply]
    have hl : ∀ w : X, (∑ᶠ z : X, f x z * g z w) * h w y = ∑ᶠ z : X, f x z * g z w * h w y :=
      fun w ↦ finsum_mul' _ (h w y) (finite_support_mul f g x w)
    have hr : ∀ z : X, f x z * (∑ᶠ w : X, g z w * h w y) = ∑ᶠ w : X, f x z * (g z w * h w y) :=
      fun z ↦ mul_finsum' _ (f x z) (finite_support_mul g h z y)
    simp_rw [hl, hr, ← mul_assoc]
    have hjoint : HasFiniteSupport (uncurry fun z w : X ↦ f x z * g z w * h w y) := by
      refine (finite_double_right f g x y).subset ?_
      rintro ⟨z, w⟩ hne
      have hne' : f x z * g z w * h w y ≠ 0 := hne
      have hfg : f x z * g z w ≠ 0 := left_ne_zero_of_mul hne'
      have hfxz : f x z ≠ 0 := left_ne_zero_of_mul hfg
      have hgzw : g z w ≠ 0 := right_ne_zero_of_mul hfg
      exact ⟨f.le_of_ne_zero hfxz, g.le_of_ne_zero hgzw,
        h.le_of_ne_zero (right_ne_zero_of_mul hne'), hfxz, hgzw⟩
    exact (TauCeti.finsum_comm hjoint).symm

@[simp, grind =]
theorem pow_apply_self [Semiring R] (f : FinitaryIncidenceAlgebra R X) (n : ℕ) (x : X) :
    (f ^ n) x x = f x x ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, mul_apply_self, ih, pow_succ]

theorem natCast_eq_diag [Semiring R] (n : ℕ) :
    (n : FinitaryIncidenceAlgebra R X) = diag fun _ ↦ (n : R) := rfl

/-- Associative unital `Ring` structure on `FinitaryIncidenceAlgebra R X`. -/
noncomputable instance instRing [Ring R] : Ring (FinitaryIncidenceAlgebra R X) where
  __ := instSemiring
  __ := instAddCommGroup
  intCast z := diag fun _ ↦ (z : R)
  intCast_ofNat _ := by ext x y _; classical simp [natCast_eq_diag, diag_apply]
  intCast_negSucc n := by
    ext x y _
    classical
    by_cases h : x = y <;> simp [natCast_eq_diag, one_apply, diag_apply, h, Int.cast_negSucc]

theorem intCast_eq_diag [Ring R] (z : ℤ) :
    (z : FinitaryIncidenceAlgebra R X) = diag fun _ ↦ (z : R) := rfl

/-- `diag` bundled as a ring homomorphism `(X → R) →+* FinitaryIncidenceAlgebra R X`. -/
@[expose]
noncomputable def diagRingHom [Semiring R] : (X → R) →+* FinitaryIncidenceAlgebra R X where
  toFun := diag
  map_one' := rfl
  map_mul' d₁ d₂ := (diag_mul d₁ d₂).symm
  map_zero' := diag_zero
  map_add' := diag_add

@[simp, grind =]
theorem diagRingHom_apply [Semiring R] (d : X → R) : diagRingHom d = diag d := rfl

/-- `Algebra K` structure on `FinitaryIncidenceAlgebra R X` for any associative `K`-algebra `R`. -/
noncomputable instance instAlgebra {K : Type*} [CommSemiring K] [Semiring R] [Algebra K R] :
    Algebra K (FinitaryIncidenceAlgebra R X) where
  smul := (· • ·)
  algebraMap := diagRingHom.comp (RingHom.pi fun _ ↦ algebraMap K R)
  commutes' c f := ext fun x y _ ↦ by
    change (diag (fun _ : X ↦ algebraMap K R c) * f) x y =
      (f * diag (fun _ : X ↦ algebraMap K R c)) x y
    rw [diag_mul_apply, mul_diag_apply, Algebra.commutes]
  smul_def' c f := ext fun x y _ ↦ by
    change c • f x y = (diag (fun _ : X ↦ algebraMap K R c) * f) x y
    rw [diag_mul_apply, Algebra.smul_def]

theorem algebraMap_eq_diag {K : Type*} [CommSemiring K] [Semiring R] [Algebra K R] (c : K) :
    algebraMap K (FinitaryIncidenceAlgebra R X) c = diag fun _ ↦ algebraMap K R c := rfl

@[simp]
theorem algebraMap_apply_self {K : Type*} [CommSemiring K] [Semiring R] [Algebra K R]
    (c : K) (x : X) :
    algebraMap K (FinitaryIncidenceAlgebra R X) c x x = algebraMap K R c :=
  diag_apply_self _ x

theorem algebraMap_apply_of_ne {K : Type*} [CommSemiring K] [Semiring R] [Algebra K R]
    (c : K) {x y : X} (h : x ≠ y) :
    algebraMap K (FinitaryIncidenceAlgebra R X) c x y = 0 :=
  diag_apply_of_ne _ h

/-- `diag` bundled as a $K$-algebra homomorphism `(X → R) →ₐ[K] FinitaryIncidenceAlgebra R X`. -/
@[expose] noncomputable def diagAlgHom (K : Type*) [CommSemiring K] [Semiring R] [Algebra K R] :
    (X → R) →ₐ[K] FinitaryIncidenceAlgebra R X where
  __ := diagRingHom
  commutes' _ := rfl

@[simp, grind =]
theorem diagAlgHom_apply (K : Type*) [CommSemiring K] [Semiring R] [Algebra K R] (d : X → R) :
    diagAlgHom K d = diag d := rfl

@[simp]
theorem coe_diagAlgHom (K : Type*) [CommSemiring K] [Semiring R] [Algebra K R] :
    ((diagAlgHom K : (X → R) →ₐ[K] FinitaryIncidenceAlgebra R X) :
      (X → R) →+* FinitaryIncidenceAlgebra R X) = diagRingHom := rfl

end Mul

section Bimodule

variable {K R M X : Type*} [PartialOrder X]

/-- Left convolution action of `FinitaryIncidenceAlgebra R X` on `IncidenceAlgebra M X`:
$(f \cdot m)(x, y) = \sum_{z} f(x, z) \cdot m(z, y)$. -/
noncomputable instance instSMulIncidenceAlgebra [Zero R] [AddCommMonoid M] [SMulWithZero R M] :
    SMul (FinitaryIncidenceAlgebra R X) (IncidenceAlgebra M X) where
  smul f m :=
    { toFun x y := ∑ᶠ z : X, f x z • m z y
      eq_zero_of_not_le' x y hxy := finsum_eq_zero_of_forall_eq_zero fun z ↦ by
        by_contra hne
        exact hxy ((f.le_of_ne_zero fun h0 ↦ hne (by rw [h0, zero_smul])).trans
          (m.le_of_ne_zero fun h0 ↦ hne (by rw [h0, smul_zero]))) }

theorem smul_incidenceAlgebra_apply [Zero R] [AddCommMonoid M] [SMulWithZero R M]
    (f : FinitaryIncidenceAlgebra R X) (m : IncidenceAlgebra M X) (x y : X) :
    (f • m) x y = ∑ᶠ z : X, f x z • m z y := rfl

/-- Left convolution action written as a finite sum over `Set.Icc x y`. -/
theorem smul_incidenceAlgebra_apply_eq_finsum_Icc [Zero R] [AddCommMonoid M] [SMulWithZero R M]
    (f : FinitaryIncidenceAlgebra R X) (m : IncidenceAlgebra M X) (x y : X) :
    (f • m) x y = ∑ᶠ z ∈ Set.Icc x y, f x z • m z y := by
  rw [smul_incidenceAlgebra_apply, ← finsum_mem_univ]; symm
  refine finsum_mem_inter_support_eq' (fun z ↦ f x z • m z y) (Set.Icc x y) Set.univ fun z hz ↦ ?_
  rw [mem_support] at hz
  simp only [mem_Icc, mem_univ, iff_true]
  exact ⟨f.le_of_ne_zero fun h0 ↦ hz (by rw [h0, zero_smul]),
    m.le_of_ne_zero fun h0 ↦ hz (by rw [h0, smul_zero])⟩

@[simp, grind =]
theorem smul_incidenceAlgebra_apply_self [Zero R] [AddCommMonoid M] [SMulWithZero R M]
    (f : FinitaryIncidenceAlgebra R X) (m : IncidenceAlgebra M X) (x : X) :
    (f • m) x x = f x x • m x x := by
  rw [smul_incidenceAlgebra_apply]
  refine finsum_eq_single _ x fun z hz ↦ ?_
  by_contra hne
  exact hz (le_antisymm (m.le_of_ne_zero fun h0 ↦ hne (by rw [h0, smul_zero]))
    (f.le_of_ne_zero fun h0 ↦ hne (by rw [h0, zero_smul])))

/-- Right convolution action of `FinitaryIncidenceAlgebra R X`
(via `(FinitaryIncidenceAlgebra R X)ᵐᵒᵖ`) on `IncidenceAlgebra M X`:
$(m \cdot f)(x, y) = \sum_{z} m(x, z) \cdot f(z, y)$. -/
noncomputable instance instSMulOpIncidenceAlgebra [Zero R] [AddCommMonoid M]
    [SMulWithZero Rᵐᵒᵖ M] : SMul (FinitaryIncidenceAlgebra R X)ᵐᵒᵖ (IncidenceAlgebra M X) where
  smul f m :=
    { toFun x y := ∑ᶠ z : X, MulOpposite.op (f.unop z y) • m x z
      eq_zero_of_not_le' x y hxy := finsum_eq_zero_of_forall_eq_zero fun z ↦ by
        by_contra hne
        exact hxy ((m.le_of_ne_zero fun h0 ↦ hne (by rw [h0, smul_zero])).trans
          (f.unop.le_of_ne_zero fun h0 ↦ hne (by rw [h0, MulOpposite.op_zero, zero_smul]))) }

theorem op_smul_incidenceAlgebra_apply [Zero R] [AddCommMonoid M] [SMulWithZero Rᵐᵒᵖ M]
    (f : FinitaryIncidenceAlgebra R X) (m : IncidenceAlgebra M X) (x y : X) :
    (MulOpposite.op f • m) x y = ∑ᶠ z : X, MulOpposite.op (f z y) • m x z := rfl

/-- Right convolution action written as a finite sum over `Set.Icc x y`. -/
theorem op_smul_incidenceAlgebra_apply_eq_finsum_Icc [Zero R] [AddCommMonoid M]
    [SMulWithZero Rᵐᵒᵖ M] (f : FinitaryIncidenceAlgebra R X) (m : IncidenceAlgebra M X)
    (x y : X) :
    (MulOpposite.op f • m) x y = ∑ᶠ z ∈ Set.Icc x y, MulOpposite.op (f z y) • m x z := by
  rw [op_smul_incidenceAlgebra_apply, ← finsum_mem_univ]; symm
  refine finsum_mem_inter_support_eq' (fun z ↦ MulOpposite.op (f z y) • m x z)
    (Set.Icc x y) Set.univ fun z hz ↦ ?_
  rw [mem_support] at hz
  simp only [mem_Icc, mem_univ, iff_true]
  exact ⟨m.le_of_ne_zero fun h0 ↦ hz (by rw [h0, smul_zero]),
    f.le_of_ne_zero fun h0 ↦ hz (by rw [h0, MulOpposite.op_zero, zero_smul])⟩

@[simp, grind =]
theorem op_smul_incidenceAlgebra_apply_self [Zero R] [AddCommMonoid M] [SMulWithZero Rᵐᵒᵖ M]
    (f : FinitaryIncidenceAlgebra R X) (m : IncidenceAlgebra M X) (x : X) :
    (MulOpposite.op f • m) x x = MulOpposite.op (f x x) • m x x := by
  rw [op_smul_incidenceAlgebra_apply]
  refine finsum_eq_single _ x fun z hz ↦ ?_
  by_contra hne
  exact hz (le_antisymm
    (f.le_of_ne_zero fun h0 ↦ hne (by rw [h0, MulOpposite.op_zero, zero_smul]))
    (m.le_of_ne_zero fun h0 ↦ hne (by rw [h0, smul_zero])))

/-- Left action of a diagonal element `diag d` scales row `x` by `d x`. -/
theorem diag_smul_apply [Zero R] [AddCommMonoid M] [SMulWithZero R M] (d : X → R)
    (m : IncidenceAlgebra M X) (x y : X) :
    (diag d • m) x y = d x • m x y := by
  rw [smul_incidenceAlgebra_apply, finsum_eq_single _ x]
  · rw [diag_apply_self]
  · intro z hz; simp [diag_apply_of_ne d hz.symm]

/-- Right action of a diagonal element `diag d` scales column `y` by `MulOpposite.op (d y)`. -/
theorem op_diag_smul_apply [Zero R] [AddCommMonoid M] [SMulWithZero Rᵐᵒᵖ M] (d : X → R)
    (m : IncidenceAlgebra M X) (x y : X) :
    (MulOpposite.op (diag d) • m) x y = MulOpposite.op (d y) • m x y := by
  rw [op_smul_incidenceAlgebra_apply, finsum_eq_single _ y]
  · rw [diag_apply_self]
  · intro z hz; simp [diag_apply_of_ne d hz]

/-- Left `Module` structure of `FinitaryIncidenceAlgebra R X` on `IncidenceAlgebra M X`. -/
noncomputable instance instModuleIncidenceAlgebra [Semiring R] [AddCommMonoid M] [Module R M] :
    Module (FinitaryIncidenceAlgebra R X) (IncidenceAlgebra M X) where
  one_smul m := IncidenceAlgebra.ext fun x y _ ↦ by rw [one_def, diag_smul_apply, one_smul]
  mul_smul f g m := IncidenceAlgebra.ext fun x y _ ↦ by
    simp only [smul_incidenceAlgebra_apply, mul_apply]
    have hl : ∀ w : X, (∑ᶠ z : X, f x z * g z w) • m w y = ∑ᶠ z : X, (f x z * g z w) • m w y :=
      fun w ↦ finsum_smul' (finite_support_mul f g x w) (m w y)
    have hr : ∀ z : X, f x z • (∑ᶠ w : X, g z w • m w y) = ∑ᶠ w : X, f x z • (g z w • m w y) :=
      fun z ↦ smul_finsum' (f x z) (finite_support_smul g m z y)
    simp_rw [hl, hr, mul_smul]
    have hjoint : HasFiniteSupport (uncurry fun z w : X ↦ f x z • g z w • m w y) := by
      refine (finite_double_right f g x y).subset ?_
      rintro ⟨z, w⟩ hne
      have hne' : f x z • g z w • m w y ≠ 0 := hne
      have hfxz : f x z ≠ 0 := fun h0 ↦ hne' (by rw [h0, zero_smul])
      have hgm : g z w • m w y ≠ 0 := fun h0 ↦ hne' (by rw [h0, smul_zero])
      have hgzw : g z w ≠ 0 := fun h0 ↦ hgm (by rw [h0, zero_smul])
      exact ⟨f.le_of_ne_zero hfxz, g.le_of_ne_zero hgzw,
        m.le_of_ne_zero fun h0 ↦ hgm (by rw [h0, smul_zero]), hfxz, hgzw⟩
    exact (TauCeti.finsum_comm hjoint).symm
  smul_zero _ := IncidenceAlgebra.ext fun _ _ _ ↦ by
    simp [smul_incidenceAlgebra_apply, IncidenceAlgebra.zero_apply]
  smul_add f m₁ m₂ := IncidenceAlgebra.ext fun x y _ ↦ by
    simp only [smul_incidenceAlgebra_apply, IncidenceAlgebra.add_apply, smul_add]
    exact finsum_add_distrib (finite_support_smul f m₁ x y) (finite_support_smul f m₂ x y)
  add_smul f g m := IncidenceAlgebra.ext fun x y _ ↦ by
    simp only [smul_incidenceAlgebra_apply, IncidenceAlgebra.add_apply, add_apply, add_smul]
    exact finsum_add_distrib (finite_support_smul f m x y) (finite_support_smul g m x y)
  zero_smul _ := IncidenceAlgebra.ext fun _ _ _ ↦ by simp [smul_incidenceAlgebra_apply]

/-- Right `Module` structure of `(FinitaryIncidenceAlgebra R X)ᵐᵒᵖ` on `IncidenceAlgebra M X`. -/
noncomputable instance instModuleOpIncidenceAlgebra [Semiring R] [AddCommMonoid M]
    [Module Rᵐᵒᵖ M] : Module (FinitaryIncidenceAlgebra R X)ᵐᵒᵖ (IncidenceAlgebra M X) where
  one_smul m := IncidenceAlgebra.ext fun x y _ ↦ by
    rw [← MulOpposite.op_one, one_def, op_diag_smul_apply, MulOpposite.op_one, one_smul]
  mul_smul g f m := by
    induction g using MulOpposite.rec' with | h g =>
    induction f using MulOpposite.rec' with | h f =>
    refine IncidenceAlgebra.ext fun x y _ ↦ ?_
    rw [← MulOpposite.op_mul]
    simp only [op_smul_incidenceAlgebra_apply, mul_apply]
    have hl : ∀ z : X, MulOpposite.op (∑ᶠ w : X, f z w * g w y) • m x z =
        ∑ᶠ w : X, MulOpposite.op (f z w * g w y) • m x z := fun z ↦ by
      have hop : MulOpposite.op (∑ᶠ w : X, f z w * g w y) =
          ∑ᶠ w : X, MulOpposite.op (f z w * g w y) :=
        ({ toFun := (MulOpposite.op : R → Rᵐᵒᵖ), map_zero' := rfl,
           map_add' := fun _ _ ↦ rfl } : R →+ Rᵐᵒᵖ).map_finsum (finite_support_mul f g z y)
      have hsup : HasFiniteSupport (fun w : X ↦ MulOpposite.op (f z w * g w y)) :=
        (finite_support_mul f g z y).subset fun _ hw h0 ↦ hw (by simp [h0])
      rw [hop]
      exact finsum_smul' hsup (m x z)
    have hr : ∀ w : X, MulOpposite.op (g w y) • (∑ᶠ z : X, MulOpposite.op (f z w) • m x z) =
        ∑ᶠ z : X, MulOpposite.op (g w y) • (MulOpposite.op (f z w) • m x z) :=
      fun w ↦ smul_finsum' (MulOpposite.op (g w y)) (finite_support_op_smul f m x w)
    simp_rw [hl, hr, MulOpposite.op_mul, mul_smul]
    have hjoint : HasFiniteSupport
        (uncurry fun z w : X ↦ MulOpposite.op (g w y) • (MulOpposite.op (f z w) • m x z)) := by
      refine (finite_double_left f g x y).subset ?_
      rintro ⟨z, w⟩ hne
      have hne' : MulOpposite.op (g w y) • (MulOpposite.op (f z w) • m x z) ≠ 0 := hne
      have hgwy : g w y ≠ 0 := fun h0 ↦ hne' (by rw [h0, MulOpposite.op_zero, zero_smul])
      have hfm : MulOpposite.op (f z w) • m x z ≠ 0 := fun h0 ↦ hne' (by rw [h0, smul_zero])
      have hfzw : f z w ≠ 0 := fun h0 ↦ hfm (by rw [h0, MulOpposite.op_zero, zero_smul])
      exact ⟨m.le_of_ne_zero fun h0 ↦ hfm (by rw [h0, smul_zero]),
        f.le_of_ne_zero hfzw, g.le_of_ne_zero hgwy, hfzw, hgwy⟩
    exact TauCeti.finsum_comm hjoint
  smul_zero f := by
    induction f using MulOpposite.rec' with | h f =>
    exact IncidenceAlgebra.ext fun _ _ _ ↦ by
      simp [op_smul_incidenceAlgebra_apply, IncidenceAlgebra.zero_apply]
  smul_add f m₁ m₂ := by
    induction f using MulOpposite.rec' with | h f =>
    exact IncidenceAlgebra.ext fun x y _ ↦ by
      simp only [op_smul_incidenceAlgebra_apply, IncidenceAlgebra.add_apply, smul_add]
      exact finsum_add_distrib (finite_support_op_smul f m₁ x y) (finite_support_op_smul f m₂ x y)
  add_smul f g m := by
    induction f using MulOpposite.rec' with | h f =>
    induction g using MulOpposite.rec' with | h g =>
    refine IncidenceAlgebra.ext fun x y _ ↦ ?_
    rw [← MulOpposite.op_add, op_smul_incidenceAlgebra_apply]
    simp only [IncidenceAlgebra.add_apply, op_smul_incidenceAlgebra_apply, add_apply,
      MulOpposite.op_add, add_smul]
    exact finsum_add_distrib (finite_support_op_smul f m x y) (finite_support_op_smul g m x y)
  zero_smul m := IncidenceAlgebra.ext fun x y _ ↦ by
    rw [← MulOpposite.op_zero, op_smul_incidenceAlgebra_apply]
    simp [IncidenceAlgebra.zero_apply]

/-- Left and right convolution actions of `FinitaryIncidenceAlgebra R X` on `IncidenceAlgebra M X`
commute whenever `R` and `Rᵐᵒᵖ` commute on `M` (`(R, R)`-bimodule associativity). -/
instance instSMulCommClassIncidenceAlgebra [Semiring R] [AddCommMonoid M] [Module R M]
    [Module Rᵐᵒᵖ M] [SMulCommClass R Rᵐᵒᵖ M] :
    SMulCommClass (FinitaryIncidenceAlgebra R X) (FinitaryIncidenceAlgebra R X)ᵐᵒᵖ
      (IncidenceAlgebra M X) where
  smul_comm f g m := by
    induction g using MulOpposite.rec' with | h g =>
    refine IncidenceAlgebra.ext fun x y _ ↦ ?_
    simp only [smul_incidenceAlgebra_apply, op_smul_incidenceAlgebra_apply]
    have hl : ∀ z : X, f x z • (∑ᶠ w : X, MulOpposite.op (g w y) • m z w) =
        ∑ᶠ w : X, f x z • (MulOpposite.op (g w y) • m z w) :=
      fun z ↦ smul_finsum' (f x z) (finite_support_op_smul g m z y)
    have hr : ∀ w : X, MulOpposite.op (g w y) • (∑ᶠ z : X, f x z • m z w) =
        ∑ᶠ z : X, MulOpposite.op (g w y) • (f x z • m z w) :=
      fun w ↦ smul_finsum' (MulOpposite.op (g w y)) (finite_support_smul f m x w)
    simp_rw [hl, hr, smul_comm (f x _) (MulOpposite.op (g _ y))]
    have hjoint : HasFiniteSupport
        (uncurry fun z w : X ↦ MulOpposite.op (g w y) • (f x z • m z w)) := by
      refine ((f.finite_Icc_ne_zero_right x y).prod (g.finite_Icc_ne_zero_left x y)).subset ?_
      rintro ⟨z, w⟩ hne
      have hne' : MulOpposite.op (g w y) • (f x z • m z w) ≠ 0 := hne
      have hgwy : g w y ≠ 0 := fun h0 ↦ hne' (by rw [h0, MulOpposite.op_zero, zero_smul])
      have hfm : f x z • m z w ≠ 0 := fun h0 ↦ hne' (by rw [h0, smul_zero])
      have hfxz : f x z ≠ 0 := fun h0 ↦ hfm (by rw [h0, zero_smul])
      have hxz : x ≤ z := f.le_of_ne_zero hfxz
      have hzw : z ≤ w := m.le_of_ne_zero fun h0 ↦ hfm (by rw [h0, smul_zero])
      exact ⟨⟨hxz, hzw.trans (g.le_of_ne_zero hgwy), hfxz⟩,
        ⟨hxz.trans hzw, g.le_of_ne_zero hgwy, hgwy⟩⟩
    exact TauCeti.finsum_comm hjoint

/-- Symmetric `SMulCommClass` instance between right and left convolution actions. -/
instance instSMulCommClassOpIncidenceAlgebra [Semiring R] [AddCommMonoid M] [Module R M]
    [Module Rᵐᵒᵖ M] [SMulCommClass R Rᵐᵒᵖ M] :
    SMulCommClass (FinitaryIncidenceAlgebra R X)ᵐᵒᵖ (FinitaryIncidenceAlgebra R X)
      (IncidenceAlgebra M X) :=
  SMulCommClass.symm _ _ _

/-- Ground scalar tower for the left convolution action on `IncidenceAlgebra M X`. -/
instance instIsScalarTowerIncidenceAlgebra [Zero R] [AddCommMonoid M] [SMulZeroClass K R]
    [DistribSMul K M] [SMulWithZero R M] [IsScalarTower K R M] :
    IsScalarTower K (FinitaryIncidenceAlgebra R X) (IncidenceAlgebra M X) where
  smul_assoc c f m := IncidenceAlgebra.ext fun x y _ ↦ by
    simp only [smul_incidenceAlgebra_apply, smul_apply, smul_assoc,
      IncidenceAlgebra.constSMul_apply]
    exact (smul_finsum' c (finite_support_smul f m x y)).symm

/-- Ground scalar tower for the right convolution action on `IncidenceAlgebra M X`. -/
instance instIsScalarTowerOpIncidenceAlgebra [Zero R] [AddCommMonoid M] [SMulZeroClass K R]
    [DistribSMul K M] [SMulWithZero Rᵐᵒᵖ M] [IsScalarTower K Rᵐᵒᵖ M] :
    IsScalarTower K (FinitaryIncidenceAlgebra R X)ᵐᵒᵖ (IncidenceAlgebra M X) where
  smul_assoc c f m := by
    induction f using MulOpposite.rec' with | h f =>
    refine IncidenceAlgebra.ext fun x y _ ↦ ?_
    rw [← MulOpposite.op_smul, op_smul_incidenceAlgebra_apply]
    simp only [IncidenceAlgebra.constSMul_apply, op_smul_incidenceAlgebra_apply, smul_apply,
      MulOpposite.op_smul, smul_assoc]
    exact (smul_finsum' c (finite_support_op_smul f m x y)).symm

/-- Ground scalar multiplication commutes with the left convolution action on
`IncidenceAlgebra M X`. -/
instance instSMulCommClassScalarIncidenceAlgebra [Zero R] [AddCommMonoid M] [DistribSMul K M]
    [SMulWithZero R M] [SMulCommClass K R M] :
    SMulCommClass K (FinitaryIncidenceAlgebra R X) (IncidenceAlgebra M X) where
  smul_comm c f m := IncidenceAlgebra.ext fun x y _ ↦ by
    simp only [smul_incidenceAlgebra_apply, IncidenceAlgebra.constSMul_apply, ← smul_comm c]
    exact smul_finsum' c (finite_support_smul f m x y)

/-- Symmetric `SMulCommClass` between left convolution and ground scalars. -/
instance instSMulCommClassIncidenceAlgebraScalar [Zero R] [AddCommMonoid M] [DistribSMul K M]
    [SMulWithZero R M] [SMulCommClass K R M] :
    SMulCommClass (FinitaryIncidenceAlgebra R X) K (IncidenceAlgebra M X) :=
  SMulCommClass.symm _ _ _

/-- Ground scalar multiplication commutes with the right convolution action on
`IncidenceAlgebra M X`. -/
instance instSMulCommClassScalarOpIncidenceAlgebra [Zero R] [AddCommMonoid M] [DistribSMul K M]
    [SMulWithZero Rᵐᵒᵖ M] [SMulCommClass K Rᵐᵒᵖ M] :
    SMulCommClass K (FinitaryIncidenceAlgebra R X)ᵐᵒᵖ (IncidenceAlgebra M X) where
  smul_comm c f m := by
    induction f using MulOpposite.rec' with | h f =>
    refine IncidenceAlgebra.ext fun x y _ ↦ ?_
    simp only [op_smul_incidenceAlgebra_apply, IncidenceAlgebra.constSMul_apply, ← smul_comm c]
    exact smul_finsum' c (finite_support_op_smul f m x y)

/-- Symmetric `SMulCommClass` between right convolution and ground scalars. -/
instance instSMulCommClassOpIncidenceAlgebraScalar [Zero R] [AddCommMonoid M] [DistribSMul K M]
    [SMulWithZero Rᵐᵒᵖ M] [SMulCommClass K Rᵐᵒᵖ M] :
    SMulCommClass (FinitaryIncidenceAlgebra R X)ᵐᵒᵖ K (IncidenceAlgebra M X) :=
  SMulCommClass.symm _ _ _

/-- The canonical inclusion $\iota : FI(X, R) \hookrightarrow I(X, R)$ intertwines multiplication
with left convolution. -/
theorem toIncidenceAlgebra_mul_eq_smul [NonUnitalNonAssocSemiring R]
    (f g : FinitaryIncidenceAlgebra R X) :
    (f * g).toIncidenceAlgebra = f • g.toIncidenceAlgebra := rfl

/-- The canonical inclusion $\iota : FI(X, R) \hookrightarrow I(X, R)$ intertwines multiplication
with right convolution. -/
theorem toIncidenceAlgebra_mul_eq_op_smul [Semiring R] (f g : FinitaryIncidenceAlgebra R X) :
    (f * g).toIncidenceAlgebra = MulOpposite.op g • f.toIncidenceAlgebra := by
  ext x y _; simp [mul_apply, op_smul_incidenceAlgebra_apply]

/-- Canonical inclusion $\iota : FI(X, R) \hookrightarrow I(X, R)$ bundled as a left
`FinitaryIncidenceAlgebra R X`-linear map. -/
@[expose] noncomputable def toIncidenceAlgebraLeftLinearMap [Semiring R] :
    FinitaryIncidenceAlgebra R X →ₗ[FinitaryIncidenceAlgebra R X] IncidenceAlgebra R X where
  toFun := toIncidenceAlgebra
  map_add' _ _ := rfl
  map_smul' := toIncidenceAlgebra_mul_eq_smul

@[simp, grind =]
theorem toIncidenceAlgebraLeftLinearMap_apply [Semiring R] (f : FinitaryIncidenceAlgebra R X) :
    toIncidenceAlgebraLeftLinearMap f = f.toIncidenceAlgebra := rfl

/-- Canonical inclusion $\iota : FI(X, R) \hookrightarrow I(X, R)$ bundled as a right
`FinitaryIncidenceAlgebra R X`-linear map (linear over `(FinitaryIncidenceAlgebra R X)ᵐᵒᵖ`). -/
@[expose] noncomputable def toIncidenceAlgebraRightLinearMap [Semiring R] :
    FinitaryIncidenceAlgebra R X →ₗ[(FinitaryIncidenceAlgebra R X)ᵐᵒᵖ] IncidenceAlgebra R X where
  toFun := toIncidenceAlgebra
  map_add' _ _ := rfl
  map_smul' g f := by
    induction g using MulOpposite.rec' with | h g =>
    exact toIncidenceAlgebra_mul_eq_op_smul f g

@[simp, grind =]
theorem toIncidenceAlgebraRightLinearMap_apply [Semiring R] (f : FinitaryIncidenceAlgebra R X) :
    toIncidenceAlgebraRightLinearMap f = f.toIncidenceAlgebra := rfl

@[simp]
theorem smul_delta [Semiring R] (f : FinitaryIncidenceAlgebra R X) :
    f • IncidenceAlgebra.delta R X = f.toIncidenceAlgebra := by
  rw [IncidenceAlgebra.delta_def, ← toIncidenceAlgebra_mul_eq_smul, mul_one]

@[simp]
theorem op_smul_delta [Semiring R] (f : FinitaryIncidenceAlgebra R X) :
    MulOpposite.op f • IncidenceAlgebra.delta R X = f.toIncidenceAlgebra := by
  rw [IncidenceAlgebra.delta_def, ← toIncidenceAlgebra_mul_eq_op_smul, one_mul]

/-- Left action of `stdUnit x y` (for `x ≤ y`) on `m : IncidenceAlgebra M X`. -/
theorem stdUnit_smul_apply [Semiring R] [AddCommMonoid M] [Module R M] {x y : X} (hxy : x ≤ y)
    (m : IncidenceAlgebra M X) (u v : X) [Decidable (u = x)] :
    ((stdUnit x y : FinitaryIncidenceAlgebra R X) • m) u v = if u = x then m y v else 0 := by
  rw [smul_incidenceAlgebra_apply]
  split_ifs with hux
  · subst hux
    rw [finsum_eq_single _ y]
    · rw [stdUnit_apply_self hxy, one_smul]
    · intro z hz; rw [stdUnit_apply_of_ne_right hz, zero_smul]
  · exact finsum_eq_zero_of_forall_eq_zero fun z ↦ by rw [stdUnit_apply_of_ne_left hux, zero_smul]

/-- Right action of `stdUnit x y` (for `x ≤ y`) on `m : IncidenceAlgebra M X`. -/
theorem op_stdUnit_smul_apply [Semiring R] [AddCommMonoid M] [Module Rᵐᵒᵖ M] {x y : X}
    (hxy : x ≤ y) (m : IncidenceAlgebra M X) (u v : X) [Decidable (v = y)] :
    (MulOpposite.op (stdUnit x y : FinitaryIncidenceAlgebra R X) • m) u v =
      if v = y then m u x else 0 := by
  rw [op_smul_incidenceAlgebra_apply]
  split_ifs with hvy
  · subst hvy
    rw [finsum_eq_single _ x]
    · rw [stdUnit_apply_self hxy, MulOpposite.op_one, one_smul]
    · intro z hz; rw [stdUnit_apply_of_ne_left hz, MulOpposite.op_zero, zero_smul]
  · exact finsum_eq_zero_of_forall_eq_zero fun z ↦ by
      rw [stdUnit_apply_of_ne_right hvy, MulOpposite.op_zero, zero_smul]

/-- Left action of a vertex idempotent $e_x$ on `m : IncidenceAlgebra M X`:
$(e_x \cdot m)(u, v) = \delta_{u, x} m(x, v)$. -/
theorem vertexIdem_smul_apply [Semiring R] [AddCommMonoid M] [Module R M] (x : X)
    (m : IncidenceAlgebra M X) (u v : X) [Decidable (u = x)] :
    ((vertexIdem x : FinitaryIncidenceAlgebra R X) • m) u v = if u = x then m x v else 0 :=
  stdUnit_smul_apply le_rfl m u v

theorem vertexIdem_smul_apply_self [Semiring R] [AddCommMonoid M] [Module R M] (x : X)
    (m : IncidenceAlgebra M X) (v : X) :
    ((vertexIdem x : FinitaryIncidenceAlgebra R X) • m) x v = m x v := by
  classical rw [vertexIdem_smul_apply, ite_eq_left rfl]

theorem vertexIdem_smul_apply_of_ne [Semiring R] [AddCommMonoid M] [Module R M] {x u : X}
    (h : u ≠ x) (m : IncidenceAlgebra M X) (v : X) :
    ((vertexIdem x : FinitaryIncidenceAlgebra R X) • m) u v = 0 := by
  classical rw [vertexIdem_smul_apply, ite_eq_right h]

/-- Right action of a vertex idempotent $e_y$ on `m : IncidenceAlgebra M X`:
$(m \cdot e_y)(u, v) = \delta_{v, y} m(u, y)$. -/
theorem op_vertexIdem_smul_apply [Semiring R] [AddCommMonoid M] [Module Rᵐᵒᵖ M] (y : X)
    (m : IncidenceAlgebra M X) (u v : X) [Decidable (v = y)] :
    (MulOpposite.op (vertexIdem y : FinitaryIncidenceAlgebra R X) • m) u v =
      if v = y then m u y else 0 :=
  op_stdUnit_smul_apply le_rfl m u v

theorem op_vertexIdem_smul_apply_self [Semiring R] [AddCommMonoid M] [Module Rᵐᵒᵖ M] (y : X)
    (m : IncidenceAlgebra M X) (u : X) :
    (MulOpposite.op (vertexIdem y : FinitaryIncidenceAlgebra R X) • m) u y = m u y := by
  classical rw [op_vertexIdem_smul_apply, ite_eq_left rfl]

theorem op_vertexIdem_smul_apply_of_ne [Semiring R] [AddCommMonoid M] [Module Rᵐᵒᵖ M] {y v : X}
    (h : v ≠ y) (m : IncidenceAlgebra M X) (u : X) :
    (MulOpposite.op (vertexIdem y : FinitaryIncidenceAlgebra R X) • m) u v = 0 := by
  classical rw [op_vertexIdem_smul_apply, ite_eq_right h]

/-- Sandwiching an element `m : IncidenceAlgebra M X` between vertex idempotents $e_x$ and $e_y$
isolates the single finitary entry `single x y (m x y)`. -/
theorem op_vertexIdem_smul_vertexIdem_smul [Semiring R] [AddCommMonoid M] [Module R M]
    [Module Rᵐᵒᵖ M] (x y : X) (m : IncidenceAlgebra M X) :
    MulOpposite.op (vertexIdem y : FinitaryIncidenceAlgebra R X) •
      ((vertexIdem x : FinitaryIncidenceAlgebra R X) • m) =
        (single x y (m x y)).toIncidenceAlgebra := by
  ext u v huv
  classical
  by_cases hux : u = x <;> by_cases hvy : v = y
  · subst hux hvy; simp [op_vertexIdem_smul_apply, vertexIdem_smul_apply, huv]
  · simp [op_vertexIdem_smul_apply, single_apply, hvy]
  · simp [op_vertexIdem_smul_apply, vertexIdem_smul_apply, single_apply, hux]
  · simp [op_vertexIdem_smul_apply, single_apply, hvy]

/-- Symmetric sandwiching identity with left action applied after right action. -/
theorem vertexIdem_smul_op_vertexIdem_smul [Semiring R] [AddCommMonoid M] [Module R M]
    [Module Rᵐᵒᵖ M] (x y : X) (m : IncidenceAlgebra M X) :
    (vertexIdem x : FinitaryIncidenceAlgebra R X) •
      (MulOpposite.op (vertexIdem y : FinitaryIncidenceAlgebra R X) • m) =
        (single x y (m x y)).toIncidenceAlgebra := by
  ext u v huv
  classical
  by_cases hux : u = x <;> by_cases hvy : v = y
  · subst hux hvy; simp [vertexIdem_smul_apply, op_vertexIdem_smul_apply, huv]
  · simp [vertexIdem_smul_apply, op_vertexIdem_smul_apply, single_apply, hvy]
  · simp [vertexIdem_smul_apply, single_apply, hux]
  · simp [vertexIdem_smul_apply, single_apply, hux]

/-- Sandwiching identity in `IncidenceAlgebra R X` expressed via `m x y • stdUnit x y`:
$e_x \cdot m \cdot e_y = \iota(m(x, y) e_{xy})$. -/
theorem op_vertexIdem_smul_vertexIdem_smul_eq_smul_stdUnit [Semiring R] (x y : X)
    (m : IncidenceAlgebra R X) :
    MulOpposite.op (vertexIdem y : FinitaryIncidenceAlgebra R X) •
      ((vertexIdem x : FinitaryIncidenceAlgebra R X) • m) =
        (m x y • stdUnit x y).toIncidenceAlgebra := by
  rw [op_vertexIdem_smul_vertexIdem_smul, smul_stdUnit_eq_single]

/-- Left multiplication by `stdUnit x y` (`x ≤ y`) in `FinitaryIncidenceAlgebra R X`. -/
theorem stdUnit_mul_apply [Semiring R] {x y : X} (hxy : x ≤ y)
    (f : FinitaryIncidenceAlgebra R X) (u v : X) [Decidable (u = x)] :
    ((stdUnit x y : FinitaryIncidenceAlgebra R X) * f) u v = if u = x then f y v else 0 := by
  rw [← toIncidenceAlgebra_apply, toIncidenceAlgebra_mul_eq_smul, stdUnit_smul_apply hxy,
    toIncidenceAlgebra_apply]

/-- Right multiplication by `stdUnit x y` (`x ≤ y`) in `FinitaryIncidenceAlgebra R X`. -/
theorem mul_stdUnit_apply [Semiring R] {x y : X} (hxy : x ≤ y)
    (f : FinitaryIncidenceAlgebra R X) (u v : X) [Decidable (v = y)] :
    (f * (stdUnit x y : FinitaryIncidenceAlgebra R X)) u v = if v = y then f u x else 0 := by
  rw [← toIncidenceAlgebra_apply, toIncidenceAlgebra_mul_eq_op_smul, op_stdUnit_smul_apply hxy,
    toIncidenceAlgebra_apply]

/-- Sandwiching an element `f : FinitaryIncidenceAlgebra R X` between $e_x$ and $e_y$ yields
`f x y • stdUnit x y`. -/
theorem vertexIdem_mul_mul_vertexIdem [Semiring R] (x y : X)
    (f : FinitaryIncidenceAlgebra R X) :
    (vertexIdem x : FinitaryIncidenceAlgebra R X) * f * vertexIdem y = f x y • stdUnit x y := by
  apply toIncidenceAlgebra_injective
  rw [toIncidenceAlgebra_mul_eq_op_smul, toIncidenceAlgebra_mul_eq_smul]
  exact op_vertexIdem_smul_vertexIdem_smul_eq_smul_stdUnit x y f.toIncidenceAlgebra

/-- Standard matrix unit multiplication rule: for $x \le y$ and $z \le w$,
$e_{xy} * e_{zw} = \delta_{y, z} e_{xw}$. -/
theorem stdUnit_mul_stdUnit [Semiring R] {x y z w : X} [Decidable (y = z)]
    (hxy : x ≤ y) (hzw : z ≤ w) :
    (stdUnit x y : FinitaryIncidenceAlgebra R X) * stdUnit z w =
      if y = z then stdUnit x w else 0 := by
  ext u v _
  classical
  rw [stdUnit_mul_apply hxy]
  by_cases hyz : y = z <;> by_cases hux : u = x
  · subst hyz hux
    simp [stdUnit_def, single_apply_of_le hzw, single_apply_of_le (hxy.trans hzw)]
  · simp [hyz, hux, stdUnit_apply_of_ne_left hux]
  · simp [hyz, hux, stdUnit_apply_of_ne_left hyz]
  · simp [hyz, hux]

@[simp]
theorem stdUnit_mul_stdUnit_same [Semiring R] {x y w : X} (hxy : x ≤ y) (hyw : y ≤ w) :
    (stdUnit x y : FinitaryIncidenceAlgebra R X) * stdUnit y w = stdUnit x w := by
  classical rw [stdUnit_mul_stdUnit hxy hyw, ite_eq_left rfl]

theorem stdUnit_mul_stdUnit_of_ne [Semiring R] {x y z w : X} (hyz : y ≠ z) :
    (stdUnit x y : FinitaryIncidenceAlgebra R X) * stdUnit z w = 0 := by
  by_cases hxy : x ≤ y
  · by_cases hzw : z ≤ w
    · classical rw [stdUnit_mul_stdUnit hxy hzw, ite_eq_right hyz]
    · rw [stdUnit_eq_zero_of_not_le hzw, mul_zero]
  · rw [stdUnit_eq_zero_of_not_le hxy, zero_mul]

/-- Every vertex idempotent $e_x$ satisfies $e_x * e_x = e_x$. -/
theorem isIdempotentElem_vertexIdem [Semiring R] (x : X) :
    IsIdempotentElem (vertexIdem x : FinitaryIncidenceAlgebra R X) :=
  stdUnit_mul_stdUnit_same le_rfl le_rfl

end Bimodule

/-! ### 5. Locally Finite Poset Bridge -/

section LocallyFinite

variable {R X : Type*} [PartialOrder X] [LocallyFiniteOrder X]

/-- On a locally finite partial order, every element of `IncidenceAlgebra R X` has finite strict
off-diagonal support on every closed interval $[x, y]$. -/
theorem finite_offDiagSupport_of_locallyFiniteOrder [Zero R] (m : IncidenceAlgebra R X)
    (x y : X) :
    {p : X × X | x ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ y ∧ m p.1 p.2 ≠ 0}.Finite := by
  refine ((Finset.Icc x y).finite_toSet.prod (Finset.Icc x y).finite_toSet).subset ?_
  rintro ⟨u, v⟩ ⟨hxu, huv, hvy, -⟩
  exact ⟨Finset.mem_Icc.mpr ⟨hxu, huv.le.trans hvy⟩, Finset.mem_Icc.mpr ⟨hxu.trans huv.le, hvy⟩⟩

/-- When `X` is locally finite, lifts any `m : IncidenceAlgebra R X` to
`FinitaryIncidenceAlgebra R X`. -/
@[expose]
def ofIncidenceAlgebra [Zero R] (m : IncidenceAlgebra R X) : FinitaryIncidenceAlgebra R X :=
  ⟨m, finite_offDiagSupport_of_locallyFiniteOrder m⟩

theorem ofIncidenceAlgebra_def [Zero R] (m : IncidenceAlgebra R X) :
    ofIncidenceAlgebra m = ⟨m, finite_offDiagSupport_of_locallyFiniteOrder m⟩ := rfl

@[simp, grind =]
theorem ofIncidenceAlgebra_apply [Zero R] (m : IncidenceAlgebra R X) (x y : X) :
    ofIncidenceAlgebra m x y = m x y := rfl

@[simp]
theorem toIncidenceAlgebra_ofIncidenceAlgebra [Zero R] (m : IncidenceAlgebra R X) :
    (ofIncidenceAlgebra m).toIncidenceAlgebra = m := rfl

@[simp]
theorem ofIncidenceAlgebra_toIncidenceAlgebra [Zero R] (f : FinitaryIncidenceAlgebra R X) :
    ofIncidenceAlgebra f.toIncidenceAlgebra = f := rfl

/-- When `X` is locally finite, `toIncidenceAlgebra` is surjective. -/
theorem toIncidenceAlgebra_surjective [Zero R] :
    Surjective (toIncidenceAlgebra : FinitaryIncidenceAlgebra R X → IncidenceAlgebra R X) :=
  fun m ↦ ⟨ofIncidenceAlgebra m, rfl⟩

/-- When `X` is locally finite, convolution in `FinitaryIncidenceAlgebra R X` agrees with the
finite sum over `Finset.Icc x y`. -/
theorem mul_apply_eq_sum_Icc [NonUnitalNonAssocSemiring R]
    (f g : FinitaryIncidenceAlgebra R X) (x y : X) :
    (f * g) x y = ∑ z ∈ Finset.Icc x y, f x z * g z y := by
  rw [mul_apply]
  refine finsum_eq_finsetSum_of_support_subset _ fun z hz ↦ ?_
  rw [mem_support] at hz
  rw [Finset.coe_Icc, mem_Icc]
  exact ⟨f.le_of_ne_zero (left_ne_zero_of_mul hz), g.le_of_ne_zero (right_ne_zero_of_mul hz)⟩

@[simp]
theorem toIncidenceAlgebra_mul [NonUnitalNonAssocSemiring R]
    (f g : FinitaryIncidenceAlgebra R X) :
    (f * g).toIncidenceAlgebra = f.toIncidenceAlgebra * g.toIncidenceAlgebra := by
  ext x y _; exact mul_apply_eq_sum_Icc f g x y

/-- Ring isomorphism $FI(X, R) \simeq_{+\ast} I(X, R)$ for any locally finite poset $X$ and
semiring $R$ (requiring neither `[DecidableEq X]` nor commutativity of $R$). -/
@[expose] noncomputable def ringEquivIncidenceAlgebra [Semiring R] :
    FinitaryIncidenceAlgebra R X ≃+* IncidenceAlgebra R X where
  toFun := toIncidenceAlgebra
  invFun := ofIncidenceAlgebra
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' := toIncidenceAlgebra_mul
  map_add' _ _ := rfl

@[simp, grind =]
theorem ringEquivIncidenceAlgebra_apply [Semiring R] (f : FinitaryIncidenceAlgebra R X) :
    ringEquivIncidenceAlgebra f = f.toIncidenceAlgebra := rfl

@[simp, grind =]
theorem ringEquivIncidenceAlgebra_symm_apply [Semiring R] (m : IncidenceAlgebra R X) :
    ringEquivIncidenceAlgebra.symm m = ofIncidenceAlgebra m := rfl

/-- $K$-linear isomorphism $FI(X, R) \simeq_K I(X, R)$ when $X$ is locally finite. -/
@[expose] def linearEquivIncidenceAlgebra (K : Type*) [Semiring K] [AddCommMonoid R] [Module K R] :
    FinitaryIncidenceAlgebra R X ≃ₗ[K] IncidenceAlgebra R X where
  toFun := toIncidenceAlgebra
  invFun := ofIncidenceAlgebra
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =]
theorem linearEquivIncidenceAlgebra_apply (K : Type*) [Semiring K] [AddCommMonoid R] [Module K R]
    (f : FinitaryIncidenceAlgebra R X) :
    linearEquivIncidenceAlgebra K f = f.toIncidenceAlgebra := rfl

@[simp, grind =]
theorem linearEquivIncidenceAlgebra_symm_apply (K : Type*) [Semiring K] [AddCommMonoid R]
    [Module K R] (m : IncidenceAlgebra R X) :
    (linearEquivIncidenceAlgebra K).symm m = ofIncidenceAlgebra m := rfl

/-- $K$-algebra isomorphism $FI(X, R) \simeq_K I(X, R)$ when $X$ is locally finite. -/
@[expose] noncomputable def equivIncidenceAlgebra (K : Type*) [CommSemiring K] [CommSemiring R]
    [Algebra K R] [DecidableEq X] :
    FinitaryIncidenceAlgebra R X ≃ₐ[K] IncidenceAlgebra R X where
  __ := ringEquivIncidenceAlgebra
  commutes' c := by
    ext x y _
    change (algebraMap K (FinitaryIncidenceAlgebra R X) c).toIncidenceAlgebra x y = _
    rw [toIncidenceAlgebra_apply, algebraMap_eq_diag, diag_apply]
    simp [Algebra.algebraMap_eq_smul_one, IncidenceAlgebra.constSMul_apply, smul_ite]

@[simp, grind =]
theorem equivIncidenceAlgebra_apply (K : Type*) [CommSemiring K] [CommSemiring R] [Algebra K R]
    [DecidableEq X] (f : FinitaryIncidenceAlgebra R X) :
    equivIncidenceAlgebra K f = f.toIncidenceAlgebra := rfl

@[simp, grind =]
theorem equivIncidenceAlgebra_symm_apply (K : Type*) [CommSemiring K] [CommSemiring R]
    [Algebra K R] [DecidableEq X] (m : IncidenceAlgebra R X) :
    (equivIncidenceAlgebra K (R := R) (X := X)).symm m = ofIncidenceAlgebra m := rfl

end LocallyFinite

end FinitaryIncidenceAlgebra

end PaperLib
