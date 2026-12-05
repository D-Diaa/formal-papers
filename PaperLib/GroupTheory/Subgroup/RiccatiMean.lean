module

public import PaperLib.GroupTheory.Subgroup.TwistedSubgroup
public import Mathlib.Analysis.CStarAlgebra.CStarMatrix
public import TauCeti.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.GeometricMean

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group

/-!
# Riccati Solvability, Kubo–Ando Geometric Means, and Bures–Wasserstein Sums on Twisted Subgroups

This module extends `PaperLib.GroupTheory.Subgroup.TwistedSubgroup` with Bruck's core operation,
anti-fixed and strictly positive $C^*$-unit twisted subgroups, Kiechle's Riccati solvability
characterization of square-bijective ($2$-divisible) twisted subgroups, the algebraic Kubo–Ando
geometric mean, and the algebraic Bures–Wasserstein sum on ring units:

1. **Bruck's core operation and core constructors**: `PaperLib.Group.coreOp`
   ($(x, y) \mapsto x y^{-1} x$), its unit, idempotent, left-involutive, inversion, left
   self-distributive, and homomorphism laws, `PaperLib.TwistedSubgroup.ofMulInvMul`,
   `PaperLib.TwistedSubgroup.antiFixed`, and `PaperLib.CStarAlgebra.strictPosTwistedSubgroup`.
2. **Square-bijective twisted subgroups, Riccati equations, and geometric means**: the squaring map
   `PaperLib.TwistedSubgroup.sqMap`, bijective-squaring predicate
   `PaperLib.TwistedSubgroup.IsSqBijective`, principal square roots
   `PaperLib.TwistedSubgroup.sqrt`, quadratic products `PaperLib.TwistedSubgroup.quadProd`, the
   algebraic Kubo–Ando geometric mean `PaperLib.TwistedSubgroup.geomMean`, Kiechle's Riccati
   characterization `PaperLib.TwistedSubgroup.isSqBijective_iff_forall_existsUnique_riccati`,
   commutativity `PaperLib.TwistedSubgroup.geomMean_comm`, inversion, swap, and square identities,
   abelian collapse, and agreement with `CFC.sqrt` and `TauCeti.geometricMean` on unital
   $C^*$-algebras.
3. **Algebraic Bures–Wasserstein sum (`PaperLib.TwistedSubgroup.buresSum`)**: four-term expansion
   via $x^{-1} \# y$ (`PaperLib.TwistedSubgroup.buresSum_eq_add_geomMean`), unconditional
   commutativity (`PaperLib.TwistedSubgroup.buresSum_comm`), diagonal evaluation, and
   commutative-ring collapse $(x^{1/2} + y^{1/2})^2$.
4. **Concrete positive and sharpness witnesses**: positive real units in $\mathbb{R}^\times$,
   non-commuting strictly positive matrices in $M_2(\mathbb{C})$ whose product leaves the twisted
   subgroup, finite non-subgroup involutions in $\mathfrak{S}_3$, and $\mathbb{Z}^\times$ sharpness.

## Main declarations

- `PaperLib.Group.coreOp`, `PaperLib.Group.coreOp_coreOp`, `PaperLib.TwistedSubgroup.ofMulInvMul`,
  `PaperLib.TwistedSubgroup.antiFixed`, `PaperLib.CStarAlgebra.strictPosTwistedSubgroup`.
- `PaperLib.TwistedSubgroup.sqMap`, `PaperLib.TwistedSubgroup.IsSqBijective`,
  `PaperLib.TwistedSubgroup.sqrt`, `PaperLib.TwistedSubgroup.quadProd`,
  `PaperLib.TwistedSubgroup.geomMean`,
  `PaperLib.TwistedSubgroup.isSqBijective_iff_forall_existsUnique_riccati`,
  `PaperLib.TwistedSubgroup.geomMean_comm`,
  `PaperLib.CStarAlgebra.isSqBijective_strictPosTwistedSubgroup`,
  `PaperLib.CStarAlgebra.coe_sqrt_strictPosTwistedSubgroup`,
  `PaperLib.CStarAlgebra.coe_geomMean_strictPosTwistedSubgroup`.
- `PaperLib.TwistedSubgroup.buresSum`, `PaperLib.TwistedSubgroup.buresSum_eq_add_geomMean`,
  `PaperLib.TwistedSubgroup.buresSum_comm`,
  `PaperLib.TwistedSubgroup.buresSum_eq_sq_add_sqrt_of_commRing`.
- `PaperLib.Real.posUnitsTwistedSubgroup`, `PaperLib.Real.isSqBijective_posUnitsTwistedSubgroup`,
  `PaperLib.CStarMatrix.exists_mul_ne_and_mul_notMem_strictPosTwistedSubgroup_fin_two`,
  `PaperLib.TwistedSubgroup.exists_mul_notMem_antiFixed_id_perm_fin_three`,
  `PaperLib.TwistedSubgroup.not_isSqBijective_top_intUnits`,
  `PaperLib.TwistedSubgroup.not_exists_riccati_top_intUnits`.
-/

public section

namespace PaperLib

/-! ### 1. Bruck's core operation, core constructor, anti-fixed loci, and $C^*$-units -/

namespace Group

section CoreOp

variable {G : Type*} [Group G]

/-- Bruck's core operation $x \boxplus y = x y^{-1} x$ on a group $G$. -/
@[expose] def coreOp (x y : G) : G := x * y⁻¹ * x

lemma coreOp_def (x y : G) : coreOp x y = x * y⁻¹ * x := rfl

/-- Evaluating `PaperLib.Group.coreOp` at $1$ on the right gives $x^2$. -/
@[simp, grind =] lemma coreOp_one_right (x : G) : coreOp x 1 = x ^ 2 := by simp [coreOp, sq]

/-- Evaluating `PaperLib.Group.coreOp` at $1$ on the left gives $y^{-1}$. -/
@[simp, grind =] lemma coreOp_one_left (y : G) : coreOp 1 y = y⁻¹ := by simp [coreOp]

/-- Idempotence of `PaperLib.Group.coreOp`: $x \boxplus x = x$. -/
@[simp, grind =] lemma coreOp_self (x : G) : coreOp x x = x := by simp [coreOp]

/-- Left involutivity of `PaperLib.Group.coreOp`: $x \boxplus (x \boxplus y) = y$. -/
@[simp, grind =] lemma coreOp_coreOp_self_left (x y : G) : coreOp x (coreOp x y) = y := by
  simp [coreOp, mul_assoc]

/-- Inversion distributes over `PaperLib.Group.coreOp`:
$(x \boxplus y)^{-1} = x^{-1} \boxplus y^{-1}$. -/
theorem coreOp_inv (x y : G) : (coreOp x y)⁻¹ = coreOp x⁻¹ y⁻¹ := by simp [coreOp, mul_assoc]

/-- Left self-distributivity of Bruck's core operation:
$x \boxplus (y \boxplus z) = (x \boxplus y) \boxplus (x \boxplus z)$. -/
theorem coreOp_coreOp (x y z : G) :
    coreOp x (coreOp y z) = coreOp (coreOp x y) (coreOp x z) := by
  simp only [coreOp]; group

/-- Group homomorphisms preserve Bruck's core operation. -/
theorem map_coreOp {G' F : Type*} [Group G'] [FunLike F G G'] [MonoidHomClass F G G']
    (f : F) (x y : G) : f (coreOp x y) = coreOp (f x) (f y) := by
  simp [coreOp, map_mul, map_inv]

end CoreOp

end Group

namespace TwistedSubgroup

section CoreConstructors

variable {G : Type*} [Group G]

/-- Construct a `TwistedSubgroup G` from $1 \in s$ and closure under $(a, b) \mapsto a b^{-1} a$. -/
@[expose] def ofMulInvMul (s : Set G) (hone : (1 : G) ∈ s)
    (hmul : ∀ ⦃a b : G⦄, a ∈ s → b ∈ s → a * b⁻¹ * a ∈ s) : TwistedSubgroup G where
  carrier := s
  one_mem' := hone
  inv_mem' {a} ha := by simpa using hmul hone ha
  twisted_mem' {a b} ha hb := by
    have hbinv : b⁻¹ ∈ s := by simpa using hmul hone hb
    simpa using hmul ha hbinv

@[simp, norm_cast] lemma coe_ofMulInvMul (s : Set G) (hone : (1 : G) ∈ s)
    (hmul : ∀ ⦃a b : G⦄, a ∈ s → b ∈ s → a * b⁻¹ * a ∈ s) :
    (ofMulInvMul s hone hmul : Set G) = s := rfl

@[simp, grind =] lemma mem_ofMulInvMul {s : Set G} {hone : (1 : G) ∈ s}
    {hmul : ∀ ⦃a b : G⦄, a ∈ s → b ∈ s → a * b⁻¹ * a ∈ s} {x : G} :
    x ∈ ofMulInvMul s hone hmul ↔ x ∈ s := Iff.rfl

/-- Closure of `S : TwistedSubgroup G` under `PaperLib.Group.coreOp`. -/
theorem coreOp_mem (S : TwistedSubgroup G) {a b : G} (ha : a ∈ S) (hb : b ∈ S) :
    Group.coreOp a b ∈ S := S.mul_inv_mul_mem ha hb

/-- The anti-fixed locus $\{g \in G \mid \alpha(g) = g^{-1}\}$ of a group endomorphism
$\alpha : G \to G$, bundled as a twisted subgroup of $G$. -/
@[expose] def antiFixed (α : G →* G) : TwistedSubgroup G :=
  ofMulInvMul {g : G | α g = g⁻¹} (by simp) fun a b ha hb ↦ by
    change α (a * b⁻¹ * a) = (a * b⁻¹ * a)⁻¹
    have ha' : α a = a⁻¹ := ha; have hb' : α b = b⁻¹ := hb
    rw [map_mul, map_mul, map_inv, ha', hb', inv_inv]; group

@[simp, norm_cast] lemma coe_antiFixed (α : G →* G) :
    (antiFixed α : Set G) = {g : G | α g = g⁻¹} := rfl

@[simp, grind =] lemma mem_antiFixed {α : G →* G} {g : G} :
    g ∈ antiFixed α ↔ α g = g⁻¹ := Iff.rfl

end CoreConstructors

end TwistedSubgroup

namespace CStarAlgebra

/-- In any unital $C^*$-algebra $A$ equipped with its spectral order, the set of strictly positive
units $\{u \in A^\times \mid \mathrm{IsStrictlyPositive}\,(u : A)\}$ forms a twisted subgroup of
$A^\times$. -/
@[expose] def strictPosTwistedSubgroup (A : Type*) [_root_.CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] : TwistedSubgroup Aˣ :=
  TwistedSubgroup.ofMulInvMul {u : Aˣ | IsStrictlyPositive (u : A)} (by simp) fun u v hu hv ↦ by
    change IsStrictlyPositive (((u * v⁻¹ * u : Aˣ) : A))
    rw [Units.val_mul, Units.val_mul]
    have hv_inv : IsStrictlyPositive ((↑v⁻¹ : A)) := by
      rw [← Ring.inverse_unit v]; exact hv.ringInverse
    exact IsStrictlyPositive.conjugate_of_isUnit_of_isSelfAdjoint
      (↑v⁻¹ : A) (u : A) u.isUnit hu.isSelfAdjoint hv_inv

section StrictPosAPI
variable {A : Type*} [_root_.CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
@[simp, norm_cast] lemma coe_strictPosTwistedSubgroup :
    (strictPosTwistedSubgroup A : Set Aˣ) = {u : Aˣ | IsStrictlyPositive (u : A)} := rfl

@[simp, grind =] lemma mem_strictPosTwistedSubgroup {u : Aˣ} :
    u ∈ strictPosTwistedSubgroup A ↔ IsStrictlyPositive (u : A) := Iff.rfl
end StrictPosAPI

end CStarAlgebra

/-! ### 2. Square-bijective twisted subgroups, Riccati equations, and geometric means -/

namespace TwistedSubgroup

section SqBijective

variable {G : Type*} [Group G] (S : TwistedSubgroup G)

/-- The squaring map $x \mapsto x^2$ on a twisted subgroup $S$. -/
@[expose] def sqMap (x : S) : S := ⟨(x : G) ^ 2, S.sq_mem x.2⟩

lemma sqMap_def (x : S) : sqMap S x = ⟨(x : G) ^ 2, S.sq_mem x.2⟩ := rfl

@[simp, grind =] lemma coe_sqMap (x : S) : (sqMap S x : G) = (x : G) ^ 2 := rfl

@[simp, grind =] lemma sqMap_one : sqMap S 1 = 1 := Subtype.ext (one_pow 2)

/-- The inversion map $x \mapsto x^{-1}$ on a twisted subgroup $S$. -/
@[expose] def invElem (x : S) : S := ⟨(x : G)⁻¹, S.inv_mem x.2⟩

lemma invElem_def (x : S) : invElem S x = ⟨(x : G)⁻¹, S.inv_mem x.2⟩ := rfl

@[simp, grind =] lemma coe_invElem (x : S) : (invElem S x : G) = (x : G)⁻¹ := rfl

@[simp, grind =] lemma invElem_invElem (x : S) : invElem S (invElem S x) = x :=
  Subtype.ext (inv_inv (x : G))

@[simp, grind =] lemma invElem_one : invElem S 1 = 1 := Subtype.ext inv_one

/-- A twisted subgroup $S$ has *bijective squaring* (is *$2$-divisible*) if the squaring map
$x \mapsto x^2$ on $S$ is bijective. -/
@[expose] def IsSqBijective : Prop := Function.Bijective (sqMap S)

lemma isSqBijective_def : IsSqBijective S = Function.Bijective (sqMap S) := rfl

/-- Explicit unfolding equivalence for `PaperLib.TwistedSubgroup.IsSqBijective`. -/
lemma isSqBijective_iff : IsSqBijective S ↔ Function.Bijective (sqMap S) := Iff.rfl

/-- Squaring bundled as a self-equivalence of $S$ when $S$ has bijective squaring. -/
@[expose] noncomputable def sqEquiv (hS : IsSqBijective S) : S ≃ S :=
  Equiv.ofBijective (sqMap S) hS

lemma sqEquiv_def (hS : IsSqBijective S) :
    sqEquiv S hS = Equiv.ofBijective (sqMap S) hS := rfl

@[simp, grind =] lemma sqEquiv_apply (hS : IsSqBijective S) (x : S) :
    sqEquiv S hS x = sqMap S x := rfl

/-- The unique principal square root $x^{1/2} \in S$ of $x \in S$ in a square-bijective twisted
subgroup. -/
@[expose] noncomputable def sqrt (hS : IsSqBijective S) (x : S) : S := (sqEquiv S hS).symm x

lemma sqrt_def (hS : IsSqBijective S) (x : S) : sqrt S hS x = (sqEquiv S hS).symm x := rfl

@[simp, grind =] lemma sqMap_sqrt (hS : IsSqBijective S) (x : S) :
    sqMap S (sqrt S hS x) = x := (sqEquiv S hS).apply_symm_apply x

/-- Squaring `PaperLib.TwistedSubgroup.sqrt S hS x` in $G$ recovers $x$. -/
@[simp, grind =] theorem sq_sqrt (hS : IsSqBijective S) (x : S) : (sqrt S hS x : G) ^ 2 = x :=
  congrArg Subtype.val (sqMap_sqrt S hS x)

/-- Multiplying `PaperLib.TwistedSubgroup.sqrt S hS x` by itself in $G$ recovers $x$. -/
@[simp, grind =] theorem sqrt_mul_self (hS : IsSqBijective S) (x : S) :
    (sqrt S hS x : G) * (sqrt S hS x : G) = x := by rw [← sq, sq_sqrt S hS x]

@[simp, grind =] lemma sqrt_sqMap (hS : IsSqBijective S) (x : S) :
    sqrt S hS (sqMap S x) = x := (sqEquiv S hS).symm_apply_apply x

/-- The principal square root of $x^2 \in S$ is $x$. -/
@[simp, grind =] theorem sqrt_sq (hS : IsSqBijective S) (x : S) :
    sqrt S hS ⟨(x : G) ^ 2, S.sq_mem x.2⟩ = x := sqrt_sqMap S hS x

/-- Characterization of the principal square root in a square-bijective twisted subgroup:
`PaperLib.TwistedSubgroup.sqrt S hS x = y` if and only if `(y : G) ^ 2 = x`. -/
theorem sqrt_eq_iff (hS : IsSqBijective S) {x y : S} :
    sqrt S hS x = y ↔ (y : G) ^ 2 = x := by
  rw [sqrt_def, Equiv.symm_apply_eq, sqEquiv_apply, Subtype.ext_iff, coe_sqMap, eq_comm]

/-- The principal square root of $1 \in S$ is $1$. -/
@[simp, grind =] theorem sqrt_one (hS : IsSqBijective S) : sqrt S hS 1 = 1 :=
  (sqrt_eq_iff S hS).mpr (one_pow 2)

/-- Principal square roots commute with `PaperLib.TwistedSubgroup.invElem` inside $S$. -/
theorem sqrt_invElem (hS : IsSqBijective S) (x : S) :
    sqrt S hS (invElem S x) = invElem S (sqrt S hS x) := by
  rw [sqrt_eq_iff S hS, coe_invElem, coe_invElem, sq, ← mul_inv_rev, sqrt_mul_self S hS x]

/-- Coercion form of inversion compatibility for principal square roots:
$(x^{-1})^{1/2} = (x^{1/2})^{-1}$. -/
@[simp, grind =] theorem coe_sqrt_invElem (hS : IsSqBijective S) (x : S) :
    (sqrt S hS (invElem S x) : G) = (sqrt S hS x : G)⁻¹ :=
  congrArg Subtype.val (sqrt_invElem S hS x)

/-- The quadratic product $Q_S(x, y) = x^{1/2} y x^{1/2}$ on a square-bijective twisted
subgroup $S$. -/
@[expose] noncomputable def quadProd (hS : IsSqBijective S) (x y : S) : S :=
  ⟨(sqrt S hS x : G) * y * (sqrt S hS x : G), S.twisted_mem (sqrt S hS x).2 y.2⟩

lemma quadProd_def (hS : IsSqBijective S) (x y : S) :
    quadProd S hS x y =
      ⟨(sqrt S hS x : G) * y * (sqrt S hS x : G), S.twisted_mem (sqrt S hS x).2 y.2⟩ := rfl

@[simp, grind =] lemma coe_quadProd (hS : IsSqBijective S) (x y : S) :
    (quadProd S hS x y : G) = (sqrt S hS x : G) * y * (sqrt S hS x : G) := rfl

/-- The algebraic Kubo–Ando geometric mean
$a \# b = a^{1/2} (a^{-1/2} b a^{-1/2})^{1/2} a^{1/2}$ on a square-bijective twisted subgroup
$S$. -/
@[expose] noncomputable def geomMean (hS : IsSqBijective S) (a b : S) : S :=
  ⟨(sqrt S hS a : G) * (sqrt S hS ⟨(sqrt S hS a : G)⁻¹ * b * (sqrt S hS a : G)⁻¹,
    S.twisted_mem (S.inv_mem (sqrt S hS a).2) b.2⟩ : G) * (sqrt S hS a : G),
    S.twisted_mem (sqrt S hS a).2 (sqrt S hS _).2⟩

lemma geomMean_def (hS : IsSqBijective S) (a b : S) :
    geomMean S hS a b = ⟨(sqrt S hS a : G) * (sqrt S hS ⟨(sqrt S hS a : G)⁻¹ * b *
      (sqrt S hS a : G)⁻¹, S.twisted_mem (S.inv_mem (sqrt S hS a).2) b.2⟩ : G) *
      (sqrt S hS a : G), S.twisted_mem (sqrt S hS a).2 (sqrt S hS _).2⟩ := rfl

lemma coe_geomMean (hS : IsSqBijective S) (a b : S) :
    (geomMean S hS a b : G) = (sqrt S hS a : G) * (sqrt S hS ⟨(sqrt S hS a : G)⁻¹ * b *
      (sqrt S hS a : G)⁻¹, S.twisted_mem (S.inv_mem (sqrt S hS a).2) b.2⟩ : G) *
      (sqrt S hS a : G) := rfl

/-- The algebraic geometric mean $a \# b$ solves the Riccati equation $x a^{-1} x = b$. -/
@[simp, grind =] theorem geomMean_riccati (hS : IsSqBijective S) (a b : S) :
    (geomMean S hS a b : G) * (a : G)⁻¹ * (geomMean S hS a b : G) = b := by
  set r : G := (sqrt S hS a : G)
  set c : S := ⟨r⁻¹ * b * r⁻¹, S.twisted_mem (S.inv_mem (sqrt S hS a).2) b.2⟩
  have ha_inv : (a : G)⁻¹ = r⁻¹ * r⁻¹ := by rw [← sqrt_mul_self S hS a, mul_inv_rev]
  have hc_sq : (sqrt S hS c : G) * (sqrt S hS c : G) = r⁻¹ * b * r⁻¹ := sqrt_mul_self S hS c
  calc (geomMean S hS a b : G) * (a : G)⁻¹ * (geomMean S hS a b : G)
      = (r * (sqrt S hS c : G) * r) * (r⁻¹ * r⁻¹) * (r * (sqrt S hS c : G) * r) := by
          rw [coe_geomMean, ha_inv]
    _ = r * ((sqrt S hS c : G) * (sqrt S hS c : G)) * r := by group
    _ = r * (r⁻¹ * b * r⁻¹) * r := by rw [hc_sq]
    _ = b := by group

/-- Uniqueness and characterization of the Riccati solution: for $x, a, b \in S$,
$x = a \# b$ if and only if $x a^{-1} x = b$ in $G$. -/
theorem eq_geomMean_iff_riccati (hS : IsSqBijective S) {a b x : S} :
    x = geomMean S hS a b ↔ (x : G) * (a : G)⁻¹ * (x : G) = b := by
  refine ⟨fun h ↦ h ▸ geomMean_riccati S hS a b, fun hx ↦ ?_⟩
  set r : G := (sqrt S hS a : G)
  set c : S := ⟨r⁻¹ * b * r⁻¹, S.twisted_mem (S.inv_mem (sqrt S hS a).2) b.2⟩
  let u : S := ⟨r⁻¹ * x * r⁻¹, S.twisted_mem (S.inv_mem (sqrt S hS a).2) x.2⟩
  have ha_inv : (a : G)⁻¹ = r⁻¹ * r⁻¹ := by rw [← sqrt_mul_self S hS a, mul_inv_rev]
  have hu_sq : (u : G) ^ 2 = c := by
    calc (u : G) ^ 2 = (r⁻¹ * x * r⁻¹) * (r⁻¹ * x * r⁻¹) := sq _
      _ = r⁻¹ * ((x : G) * (r⁻¹ * r⁻¹) * (x : G)) * r⁻¹ := by group
      _ = r⁻¹ * b * r⁻¹ := by rw [← ha_inv, hx]
  have hu_eq : sqrt S hS c = u := (sqrt_eq_iff S hS).mpr hu_sq
  apply Subtype.ext
  calc (x : G) = r * (u : G) * r := by simp [u]; group
    _ = r * (sqrt S hS c : G) * r := by rw [hu_eq]
    _ = (geomMean S hS a b : G) := (coe_geomMean S hS a b).symm

/-- Kiechle's Riccati characterization of bijective squaring: a twisted subgroup $S \subseteq G$
has bijective squaring if and only if for all $a, b \in S$, the Riccati equation $x a^{-1} x = b$
has a unique solution $x \in S$. -/
theorem isSqBijective_iff_forall_existsUnique_riccati :
    IsSqBijective S ↔ ∀ a b : S, ∃! x : S, (x : G) * (a : G)⁻¹ * (x : G) = b := by
  refine ⟨fun hS a b ↦ ⟨geomMean S hS a b, geomMean_riccati S hS a b,
      fun x hx ↦ (eq_geomMean_iff_riccati S hS).mpr hx⟩, fun h ↦ ?_⟩
  rw [isSqBijective_iff, Function.bijective_iff_existsUnique]
  intro b
  obtain ⟨x, hx, huniq⟩ := h 1 b
  refine ⟨x, Subtype.ext (by simpa [sq] using hx), fun y hy ↦ huniq y ?_⟩
  have hy' : (y : G) ^ 2 = b := congrArg Subtype.val hy
  simpa [sq] using hy'

/-- Idempotence of the algebraic geometric mean: $a \# a = a$. -/
@[simp, grind =] theorem geomMean_self (hS : IsSqBijective S) (a : S) :
    geomMean S hS a a = a := ((eq_geomMean_iff_riccati S hS).mpr (by group)).symm

/-- Left unit specialization of the algebraic geometric mean: $1 \# b = b^{1/2}$. -/
@[simp, grind =] theorem geomMean_one_left (hS : IsSqBijective S) (b : S) :
    geomMean S hS 1 b = sqrt S hS b :=
  ((eq_geomMean_iff_riccati S hS).mpr (by simp [sqrt_mul_self S hS b])).symm

/-- Right unit specialization of the algebraic geometric mean: $a \# 1 = a^{1/2}$. -/
@[simp, grind =] theorem geomMean_one_right (hS : IsSqBijective S) (a : S) :
    geomMean S hS a 1 = sqrt S hS a := by
  symm
  rw [eq_geomMean_iff_riccati S hS, OneMemClass.coe_one, ← sqrt_mul_self S hS a]; group

/-- Symmetry (commutativity) of the algebraic Kubo–Ando geometric mean: $a \# b = b \# a$. -/
theorem geomMean_comm (hS : IsSqBijective S) (a b : S) :
    geomMean S hS a b = geomMean S hS b a := by
  rw [eq_geomMean_iff_riccati S hS]
  set m : G := (geomMean S hS a b : G)
  have hm : m * (a : G)⁻¹ * m = b := geomMean_riccati S hS a b
  have hb_inv : (b : G)⁻¹ = m⁻¹ * a * m⁻¹ := by rw [← hm]; group
  rw [hb_inv]; group

/-- Inversion equivariance of `PaperLib.TwistedSubgroup.geomMean` inside $S$:
$(a^{-1}) \# (b^{-1}) = (a \# b)^{-1}$. -/
theorem geomMean_invElem (hS : IsSqBijective S) (a b : S) :
    geomMean S hS (invElem S a) (invElem S b) = invElem S (geomMean S hS a b) := by
  symm
  rw [eq_geomMean_iff_riccati S hS, coe_invElem, coe_invElem, coe_invElem,
    ← geomMean_riccati S hS a b]; group

/-- Coerced inversion equivariance: $((a^{-1}) \# (b^{-1}) : G) = (a \# b : G)^{-1}$. -/
@[simp, grind =] theorem coe_geomMean_invElem (hS : IsSqBijective S) (a b : S) :
    (geomMean S hS (invElem S a) (invElem S b) : G) = (geomMean S hS a b : G)⁻¹ :=
  congrArg Subtype.val (geomMean_invElem S hS a b)

/-- Swapping the inverted left argument inverts the geometric mean:
$(y^{-1} \# x : G) = (x^{-1} \# y : G)^{-1}$. -/
theorem coe_geomMean_invElem_left_swap (hS : IsSqBijective S) (x y : S) :
    (geomMean S hS (invElem S y) x : G) = (geomMean S hS (invElem S x) y : G)⁻¹ := by
  rw [← coe_geomMean_invElem S hS (invElem S x) y, invElem_invElem, geomMean_comm S hS x]

/-- Transport Riccati identity: $(x^{-1} \# y) x (x^{-1} \# y) = y$. -/
@[simp, grind =] theorem geomMean_invElem_left_riccati (hS : IsSqBijective S) (x y : S) :
    (geomMean S hS (invElem S x) y : G) * (x : G) * (geomMean S hS (invElem S x) y : G) = y := by
  simpa using geomMean_riccati S hS (invElem S x) y

/-- Quadratic-product sandwich representation of $x^{-1} \# y$:
$(x^{-1} \# y : G) = x^{-1/2} (x^{1/2} y x^{1/2})^{1/2} x^{-1/2}$. -/
theorem coe_geomMean_invElem_eq_quadProd (hS : IsSqBijective S) (x y : S) :
    (geomMean S hS (invElem S x) y : G) =
      (sqrt S hS x : G)⁻¹ * (sqrt S hS (quadProd S hS x y) : G) * (sqrt S hS x : G)⁻¹ := by
  set r : G := (sqrt S hS x : G)
  set q : S := sqrt S hS (quadProd S hS x y)
  let w : S := ⟨r⁻¹ * (q : G) * r⁻¹, S.twisted_mem (S.inv_mem (sqrt S hS x).2) q.2⟩
  suffices h : w = geomMean S hS (invElem S x) y from (congrArg Subtype.val h).symm
  rw [eq_geomMean_iff_riccati S hS, coe_invElem, inv_inv]
  have hx_sq : (x : G) = r * r := (sqrt_mul_self S hS x).symm
  have hq_sq : (q : G) * (q : G) = r * y * r := sqrt_mul_self S hS (quadProd S hS x y)
  calc (w : G) * (x : G) * (w : G)
      = (r⁻¹ * (q : G) * r⁻¹) * (r * r) * (r⁻¹ * (q : G) * r⁻¹) := by rw [hx_sq]
    _ = r⁻¹ * ((q : G) * (q : G)) * r⁻¹ := by group
    _ = r⁻¹ * (r * y * r) * r⁻¹ := by rw [hq_sq]
    _ = y := by group

/-- Cross-term swap identity: $x (x^{-1} \# y) = (y^{-1} \# x) y$. -/
theorem mul_geomMean_invElem_eq (hS : IsSqBijective S) (x y : S) :
    (x : G) * (geomMean S hS (invElem S x) y : G) =
      (geomMean S hS (invElem S y) x : G) * (y : G) := by
  rw [coe_geomMean_invElem_left_swap S hS x y, ← geomMean_invElem_left_riccati S hS x y]; group

/-- Right-multiplied cross-term swap identity: $(x^{-1} \# y) x = y (y^{-1} \# x)$. -/
theorem geomMean_invElem_mul_eq (hS : IsSqBijective S) (x y : S) :
    (geomMean S hS (invElem S x) y : G) * (x : G) =
      (y : G) * (geomMean S hS (invElem S y) x : G) := (mul_geomMean_invElem_eq S hS y x).symm

/-- Square of $x (x^{-1} \# y)$ in $G$: $(x (x^{-1} \# y))^2 = x y$. -/
theorem sq_mul_geomMean_invElem (hS : IsSqBijective S) (x y : S) :
    ((x : G) * (geomMean S hS (invElem S x) y : G)) ^ 2 = (x : G) * y := by
  calc ((x : G) * (geomMean S hS (invElem S x) y : G)) ^ 2
      = (x : G) * ((geomMean S hS (invElem S x) y : G) * (x : G) *
          (geomMean S hS (invElem S x) y : G)) := by rw [sq]; group
    _ = (x : G) * y := by rw [geomMean_invElem_left_riccati S hS x y]

/-- Square of $(x^{-1} \# y) x$ in $G$: $((x^{-1} \# y) x)^2 = y x$. -/
theorem sq_geomMean_invElem_mul (hS : IsSqBijective S) (x y : S) :
    ((geomMean S hS (invElem S x) y : G) * (x : G)) ^ 2 = (y : G) * x := by
  calc ((geomMean S hS (invElem S x) y : G) * (x : G)) ^ 2
      = ((geomMean S hS (invElem S x) y : G) * (x : G) *
          (geomMean S hS (invElem S x) y : G)) * (x : G) := by rw [sq]; group
    _ = (y : G) * x := by rw [geomMean_invElem_left_riccati S hS x y]

end SqBijective

section CommGroup

variable {G : Type*} [CommGroup G] (S : TwistedSubgroup G)

/-- Every square-bijective twisted subgroup of an abelian group is closed under multiplication. -/
theorem mul_mem_of_commGroup (hS : IsSqBijective S) {a b : G} (ha : a ∈ S) (hb : b ∈ S) :
    a * b ∈ S := by
  let r : S := sqrt S hS ⟨a, ha⟩
  have hconj : (r : G) * b * (r : G) ∈ S := S.twisted_mem r.2 hb
  have heq : (r : G) * b * (r : G) = a * b := by
    calc (r : G) * b * (r : G) = ((r : G) * (r : G)) * b := by ac_rfl
      _ = a * b := by rw [sqrt_mul_self S hS ⟨a, ha⟩]
  exact heq ▸ hconj

/-- A square-bijective twisted subgroup of an abelian group promoted to a `Subgroup G`. -/
@[expose] def toSubgroupOfCommGroup (hS : IsSqBijective S) : Subgroup G :=
  S.toSubgroup (mul_mem_of_commGroup S hS)

@[simp] lemma mem_toSubgroupOfCommGroup {hS : IsSqBijective S} {g : G} :
    g ∈ toSubgroupOfCommGroup S hS ↔ g ∈ S := Iff.rfl

/-- In an abelian group, the algebraic geometric mean on a square-bijective twisted subgroup
collapses to $a^{1/2} b^{1/2}$. -/
theorem coe_geomMean_of_commGroup (hS : IsSqBijective S) (a b : S) :
    (geomMean S hS a b : G) = (sqrt S hS a : G) * (sqrt S hS b : G) := by
  let p : S := ⟨(sqrt S hS a : G) * (sqrt S hS b : G),
    mul_mem_of_commGroup S hS (sqrt S hS a).2 (sqrt S hS b).2⟩
  suffices h : p = geomMean S hS a b from (congrArg Subtype.val h).symm
  rw [eq_geomMean_iff_riccati S hS]
  calc (p : G) * (a : G)⁻¹ * (p : G)
      = ((sqrt S hS a : G) * (sqrt S hS a : G)) * (a : G)⁻¹ *
          ((sqrt S hS b : G) * (sqrt S hS b : G)) := by
          change ((sqrt S hS a : G) * (sqrt S hS b : G)) * (a : G)⁻¹ *
            ((sqrt S hS a : G) * (sqrt S hS b : G)) = _
          ac_rfl
    _ = (a : G) * (a : G)⁻¹ * (b : G) := by rw [sqrt_mul_self S hS a, sqrt_mul_self S hS b]
    _ = b := by simp

end CommGroup

end TwistedSubgroup

/-! ### 3. Realization on strictly positive units of a unital $C^*$-algebra -/

namespace CStarAlgebra

/-- In any unital $C^*$-algebra $A$, the twisted subgroup
`PaperLib.CStarAlgebra.strictPosTwistedSubgroup A` of strictly positive units has bijective
squaring. -/
theorem isSqBijective_strictPosTwistedSubgroup (A : Type*) [_root_.CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] : TwistedSubgroup.IsSqBijective (strictPosTwistedSubgroup A) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨u, hu⟩ ⟨v, hv⟩ hsq
    have hval : (u : A) ^ 2 = (v : A) ^ 2 := by
      simpa [Units.val_pow_eq_pow_val] using
        congrArg (fun z : strictPosTwistedSubgroup A ↦ ((z : Aˣ) : A)) hsq
    exact Subtype.ext (Units.ext ((CFC.sq_eq_sq_iff (u : A) (v : A) hu.nonneg hv.nonneg).mp hval))
  · rintro ⟨y, hy⟩
    have hsp : IsStrictlyPositive (CFC.sqrt (y : A)) := hy.sqrt (y : A)
    let u : Aˣ := hsp.isUnit.unit
    have hu_val : (u : A) = CFC.sqrt (y : A) := IsUnit.unit_spec hsp.isUnit
    have hu_mem : u ∈ strictPosTwistedSubgroup A := by
      rw [mem_strictPosTwistedSubgroup, hu_val]; exact hsp
    refine ⟨⟨u, hu_mem⟩, Subtype.ext (Units.ext ?_)⟩
    change ((u ^ 2 : Aˣ) : A) = (y : A)
    rw [Units.val_pow_eq_pow_val, hu_val, CFC.sq_sqrt (y : A) hy.nonneg]

section SqBijectiveStrictPos

variable {A : Type*} [_root_.CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- On `PaperLib.CStarAlgebra.strictPosTwistedSubgroup A`, the twisted-subgroup principal square
root agrees in $A$ with `CFC.sqrt`. -/
@[simp, grind =] theorem coe_sqrt_strictPosTwistedSubgroup (x : strictPosTwistedSubgroup A) :
    (((TwistedSubgroup.sqrt (strictPosTwistedSubgroup A)
      (isSqBijective_strictPosTwistedSubgroup A) x : Aˣ) : A)) = CFC.sqrt ((x : Aˣ) : A) := by
  symm
  refine (CFC.sqrt_eq_iff ((x : Aˣ) : A) _ x.2.nonneg
    ((TwistedSubgroup.sqrt (strictPosTwistedSubgroup A)
      (isSqBijective_strictPosTwistedSubgroup A) x).2.nonneg)).mpr ?_
  rw [← Units.val_mul,
    TwistedSubgroup.sqrt_mul_self (strictPosTwistedSubgroup A)
      (isSqBijective_strictPosTwistedSubgroup A) x]

/-- On `PaperLib.CStarAlgebra.strictPosTwistedSubgroup A`, the algebraic Kubo–Ando geometric mean
agrees in $A$ with `TauCeti.geometricMean`. -/
@[simp, grind =] theorem coe_geomMean_strictPosTwistedSubgroup
    (a b : strictPosTwistedSubgroup A) :
    (((TwistedSubgroup.geomMean (strictPosTwistedSubgroup A)
      (isSqBijective_strictPosTwistedSubgroup A) a b : Aˣ) : A)) =
        TauCeti.geometricMean ((a : Aˣ) : A) ((b : Aˣ) : A) := by
  let hS := isSqBijective_strictPosTwistedSubgroup A
  let m := TwistedSubgroup.geomMean (strictPosTwistedSubgroup A) hS a b
  refine TauCeti.eq_geometricMean_of_mul_ringInverse_mul ?_ a.2 m.2.nonneg
  rw [Ring.inverse_unit (a : Aˣ), ← Units.val_mul, ← Units.val_mul,
    TwistedSubgroup.geomMean_riccati (strictPosTwistedSubgroup A) hS a b]

end SqBijectiveStrictPos

end CStarAlgebra

/-! ### 4. Algebraic Bures–Wasserstein sum on ring units -/

namespace TwistedSubgroup

section BuresSum

variable {R : Type*} [Ring R] (S : TwistedSubgroup Rˣ)

/-- The algebraic Bures–Wasserstein sum
$x \circ_S y = x^{-1/2} (x + (x^{1/2} y x^{1/2})^{1/2})^2 x^{-1/2} \in R$ on a square-bijective
twisted subgroup $S \subseteq R^\times$ of the units of a unital ring $R$. -/
@[expose] noncomputable def buresSum (hS : IsSqBijective S) (x y : S) : R :=
  ↑(sqrt S hS x : Rˣ)⁻¹ * ((x : Rˣ) + ((sqrt S hS (quadProd S hS x y) : S) : Rˣ) : R) ^ 2 *
    ↑(sqrt S hS x : Rˣ)⁻¹

lemma buresSum_def (hS : IsSqBijective S) (x y : S) :
    buresSum S hS x y = ↑(sqrt S hS x : Rˣ)⁻¹ *
      ((x : Rˣ) + ((sqrt S hS (quadProd S hS x y) : S) : Rˣ) : R) ^ 2 *
      ↑(sqrt S hS x : Rˣ)⁻¹ := rfl

/-- Four-term expansion of the algebraic Bures–Wasserstein sum in terms of the Kubo–Ando geometric
mean: $x \circ_S y = x + y + x (x^{-1} \# y) + (x^{-1} \# y) x$. -/
theorem buresSum_eq_add_geomMean (hS : IsSqBijective S) (x y : S) :
    buresSum S hS x y = (x : Rˣ) + (y : Rˣ) +
      (x : Rˣ) * ((geomMean S hS (invElem S x) y : S) : Rˣ) +
      ((geomMean S hS (invElem S x) y : S) : Rˣ) * (x : Rˣ) := by
  set r : Rˣ := (sqrt S hS x : Rˣ)
  set q : Rˣ := (sqrt S hS (quadProd S hS x y) : Rˣ)
  set w : Rˣ := (geomMean S hS (invElem S x) y : Rˣ)
  have hx_sq : (x : Rˣ) = r * r := (sqrt_mul_self S hS x).symm
  have hq_sq : q * q = r * (y : Rˣ) * r := sqrt_mul_self S hS (quadProd S hS x y)
  have hw_eq : w = r⁻¹ * q * r⁻¹ := coe_geomMean_invElem_eq_quadProd S hS x y
  have h1 : (↑r⁻¹ : R) * (x : Rˣ) * (x : Rˣ) * (↑r⁻¹ : R) = (x : Rˣ) := by
    norm_cast; rw [hx_sq]; group
  have h2 : (↑r⁻¹ : R) * q * q * (↑r⁻¹ : R) = (y : Rˣ) := by
    norm_cast
    calc r⁻¹ * q * q * r⁻¹ = r⁻¹ * (q * q) * r⁻¹ := by group
      _ = r⁻¹ * (r * (y : Rˣ) * r) * r⁻¹ := by rw [hq_sq]
      _ = (y : Rˣ) := by group
  have h3 : (↑r⁻¹ : R) * (x : Rˣ) * q * (↑r⁻¹ : R) = (x : Rˣ) * w := by
    norm_cast; rw [hx_sq, hw_eq]; group
  have h4 : (↑r⁻¹ : R) * q * (x : Rˣ) * (↑r⁻¹ : R) = w * (x : Rˣ) := by
    norm_cast; rw [hx_sq, hw_eq]; group
  have hexp : buresSum S hS x y =
      (↑r⁻¹ : R) * (x : Rˣ) * (x : Rˣ) * (↑r⁻¹ : R) +
        (↑r⁻¹ : R) * (x : Rˣ) * q * (↑r⁻¹ : R) +
        (↑r⁻¹ : R) * q * (x : Rˣ) * (↑r⁻¹ : R) +
        (↑r⁻¹ : R) * q * q * (↑r⁻¹ : R) := by
    rw [buresSum_def, sq]; simp only [mul_add, add_mul, mul_assoc]; abel
  rw [hexp, h1, h2, h3, h4]; abel

/-- Unconditional commutativity of the algebraic Bures–Wasserstein sum on any square-bijective
twisted subgroup of $R^\times$ in any unital ring $R$: $x \circ_S y = y \circ_S x$. -/
theorem buresSum_comm (hS : IsSqBijective S) (x y : S) :
    buresSum S hS x y = buresSum S hS y x := by
  rw [buresSum_eq_add_geomMean S hS x y, buresSum_eq_add_geomMean S hS y x]
  have hswap1 : ((x : Rˣ) : R) * ((geomMean S hS (invElem S x) y : Rˣ) : R) =
      ((geomMean S hS (invElem S y) x : Rˣ) : R) * ((y : Rˣ) : R) := by
    exact_mod_cast mul_geomMean_invElem_eq S hS x y
  have hswap2 : ((geomMean S hS (invElem S x) y : Rˣ) : R) * ((x : Rˣ) : R) =
      ((y : Rˣ) : R) * ((geomMean S hS (invElem S y) x : Rˣ) : R) := by
    exact_mod_cast geomMean_invElem_mul_eq S hS x y
  rw [hswap1, hswap2]; abel

/-- Diagonal evaluation of the algebraic Bures–Wasserstein sum: $x \circ_S x = 4 \cdot x$. -/
@[simp, grind =] theorem buresSum_self (hS : IsSqBijective S) (x : S) :
    buresSum S hS x x = (4 : ℕ) • ((x : Rˣ) : R) := by
  have hinv_self : geomMean S hS (invElem S x) x = 1 :=
    ((eq_geomMean_iff_riccati S hS).mpr (by simp)).symm
  rw [buresSum_eq_add_geomMean S hS x x, hinv_self]
  simp only [OneMemClass.coe_one, Units.val_one, mul_one, one_mul]
  calc ((x : Rˣ) : R) + (x : Rˣ) + (x : Rˣ) + (x : Rˣ)
      = (2 : ℕ) • ((x : Rˣ) : R) + (2 : ℕ) • ((x : Rˣ) : R) := by rw [two_nsmul, add_assoc]
    _ = (4 : ℕ) • ((x : Rˣ) : R) := by rw [← add_nsmul]

end BuresSum

section BuresSumCommRing

variable {R : Type*} [CommRing R] (S : TwistedSubgroup Rˣ)

/-- Over a commutative ring $R$, the algebraic Bures–Wasserstein sum collapses to
$(x^{1/2} + y^{1/2})^2$. -/
theorem buresSum_eq_sq_add_sqrt_of_commRing (hS : IsSqBijective S) (x y : S) :
    buresSum S hS x y = (((sqrt S hS x : Rˣ) : R) + ((sqrt S hS y : Rˣ) : R)) ^ 2 := by
  set rx : Rˣ := (sqrt S hS x : Rˣ)
  set ry : Rˣ := (sqrt S hS y : Rˣ)
  have hx_sq : ((x : Rˣ) : R) = (rx : R) * (rx : R) := by
    exact_mod_cast (sqrt_mul_self S hS x).symm
  have hy_sq : ((y : Rˣ) : R) = (ry : R) * (ry : R) := by
    exact_mod_cast (sqrt_mul_self S hS y).symm
  have hgm : (geomMean S hS (invElem S x) y : Rˣ) = rx⁻¹ * ry := by
    rw [coe_geomMean_of_commGroup S hS (invElem S x) y, coe_sqrt_invElem S hS x]
  have hrx_sq : (x : Rˣ) = rx * rx := (sqrt_mul_self S hS x).symm
  have hprod :
      ((x : Rˣ) : R) * ((geomMean S hS (invElem S x) y : Rˣ) : R) = (rx : R) * (ry : R) := by
    have hunit : (x : Rˣ) * (geomMean S hS (invElem S x) y : Rˣ) = rx * ry := by
      rw [hgm, hrx_sq]; group
    exact_mod_cast hunit
  rw [buresSum_eq_add_geomMean S hS x y,
    mul_comm (((geomMean S hS (invElem S x) y : S) : Rˣ) : R) ((x : Rˣ) : R),
    hprod, hx_sq, hy_sq]; ring

end BuresSumCommRing

end TwistedSubgroup

/-! ### 5. Concrete positive realizations and sharpness counterexamples -/

namespace Real

/-- The twisted subgroup $\{u \in \mathbb{R}^\times \mid 0 < (u : \mathbb{R})\}$ of strictly
positive real units. -/
@[expose] def posUnitsTwistedSubgroup : TwistedSubgroup ℝˣ :=
  TwistedSubgroup.ofMulInvMul {u : ℝˣ | 0 < (u : ℝ)} (by simp) fun u v hu hv ↦ by
    change 0 < ((u * v⁻¹ * u : ℝˣ) : ℝ)
    rw [Units.val_mul, Units.val_mul, Units.val_inv_eq_inv_val]
    have hu' : 0 < (u : ℝ) := hu; have hv' : 0 < (v : ℝ) := hv; positivity

@[simp, grind =] lemma mem_posUnitsTwistedSubgroup {u : ℝˣ} :
    u ∈ posUnitsTwistedSubgroup ↔ 0 < (u : ℝ) := Iff.rfl

/-- The positive real units `PaperLib.Real.posUnitsTwistedSubgroup` form a square-bijective twisted
subgroup of $\mathbb{R}^\times$. -/
theorem isSqBijective_posUnitsTwistedSubgroup :
    TwistedSubgroup.IsSqBijective posUnitsTwistedSubgroup := by
  refine ⟨?_, ?_⟩
  · rintro ⟨u, hu⟩ ⟨v, hv⟩ hsq
    have hval : (u : ℝ) ^ 2 = (v : ℝ) ^ 2 := by
      simpa [Units.val_pow_eq_pow_val] using
        congrArg (fun z : posUnitsTwistedSubgroup ↦ ((z : ℝˣ) : ℝ)) hsq
    have hu0 : 0 ≤ (u : ℝ) := le_of_lt hu; have hv0 : 0 ≤ (v : ℝ) := le_of_lt hv
    exact Subtype.ext (Units.ext (by nlinarith [sq_nonneg ((u : ℝ) - (v : ℝ))]))
  · rintro ⟨v, hv⟩
    have hv_pos : 0 < (v : ℝ) := hv
    let r : ℝˣ := Units.mk0 (_root_.Real.sqrt (v : ℝ)) (ne_of_gt (_root_.Real.sqrt_pos.mpr hv_pos))
    exact ⟨⟨r, _root_.Real.sqrt_pos.mpr hv_pos⟩,
      Subtype.ext (Units.ext (_root_.Real.sq_sqrt (le_of_lt hv_pos)))⟩

@[simp, grind =] lemma coe_sqrt_posUnitsTwistedSubgroup (x : posUnitsTwistedSubgroup) :
    (((TwistedSubgroup.sqrt posUnitsTwistedSubgroup isSqBijective_posUnitsTwistedSubgroup x : ℝˣ) :
      ℝ)) = _root_.Real.sqrt ((x : ℝˣ) : ℝ) := by
  set r := TwistedSubgroup.sqrt posUnitsTwistedSubgroup isSqBijective_posUnitsTwistedSubgroup x
  have hr_sq : ((r : ℝˣ) : ℝ) ^ 2 = ((x : ℝˣ) : ℝ) := by
    exact_mod_cast TwistedSubgroup.sq_sqrt posUnitsTwistedSubgroup
      isSqBijective_posUnitsTwistedSubgroup x
  rw [← hr_sq, _root_.Real.sqrt_sq (le_of_lt r.2)]

/-- On `PaperLib.Real.posUnitsTwistedSubgroup`, the algebraic Kubo–Ando geometric mean recovers
$\sqrt{a b}$. -/
theorem coe_geomMean_posUnitsTwistedSubgroup (a b : posUnitsTwistedSubgroup) :
    (((TwistedSubgroup.geomMean posUnitsTwistedSubgroup isSqBijective_posUnitsTwistedSubgroup a b :
      ℝˣ) : ℝ)) = _root_.Real.sqrt (((a : ℝˣ) : ℝ) * ((b : ℝˣ) : ℝ)) := by
  have hgm :
      (((TwistedSubgroup.geomMean posUnitsTwistedSubgroup
          isSqBijective_posUnitsTwistedSubgroup a b : ℝˣ) : ℝ)) =
        (((TwistedSubgroup.sqrt posUnitsTwistedSubgroup
            isSqBijective_posUnitsTwistedSubgroup a : ℝˣ) : ℝ)) *
          (((TwistedSubgroup.sqrt posUnitsTwistedSubgroup
              isSqBijective_posUnitsTwistedSubgroup b : ℝˣ) : ℝ)) := by
    exact_mod_cast TwistedSubgroup.coe_geomMean_of_commGroup posUnitsTwistedSubgroup
      isSqBijective_posUnitsTwistedSubgroup a b
  rw [hgm, coe_sqrt_posUnitsTwistedSubgroup, coe_sqrt_posUnitsTwistedSubgroup,
    ← _root_.Real.sqrt_mul (le_of_lt a.2)]

/-- On `PaperLib.Real.posUnitsTwistedSubgroup`, the algebraic Bures–Wasserstein sum evaluates to
$(\sqrt{x} + \sqrt{y})^2$. -/
theorem buresSum_posUnitsTwistedSubgroup (x y : posUnitsTwistedSubgroup) :
    TwistedSubgroup.buresSum posUnitsTwistedSubgroup isSqBijective_posUnitsTwistedSubgroup x y =
      (_root_.Real.sqrt ((x : ℝˣ) : ℝ) + _root_.Real.sqrt ((y : ℝˣ) : ℝ)) ^ 2 := by
  rw [TwistedSubgroup.buresSum_eq_sq_add_sqrt_of_commRing posUnitsTwistedSubgroup
    isSqBijective_posUnitsTwistedSubgroup x y,
    coe_sqrt_posUnitsTwistedSubgroup, coe_sqrt_posUnitsTwistedSubgroup]

end Real

namespace CStarMatrix

open scoped ComplexOrder

/-- Explicit non-abelian witness in $M_2(\mathbb{C})$: the square-bijective twisted subgroup
`PaperLib.CStarAlgebra.strictPosTwistedSubgroup (CStarMatrix (Fin 2) (Fin 2) ℂ)` contains two
strictly positive units $u, v$ that do not commute ($u v \neq v u$) and whose product $u v$ does
not belong to the twisted subgroup, proving that a square-bijective twisted subgroup need not be a
subgroup. -/
theorem exists_mul_ne_and_mul_notMem_strictPosTwistedSubgroup_fin_two :
    ∃ u v : CStarAlgebra.strictPosTwistedSubgroup (_root_.CStarMatrix (Fin 2) (Fin 2) ℂ),
      (u : (_root_.CStarMatrix (Fin 2) (Fin 2) ℂ)ˣ) * v ≠ v * u ∧
        (u : (_root_.CStarMatrix (Fin 2) (Fin 2) ℂ)ˣ) * v ∉
          CStarAlgebra.strictPosTwistedSubgroup (_root_.CStarMatrix (Fin 2) (Fin 2) ℂ) := by
  let w₁ : (_root_.CStarMatrix (Fin 2) (Fin 2) ℂ)ˣ :=
    { val := _root_.CStarMatrix.ofMatrix (Matrix.of fun i j : Fin 2 ↦
        if i = j then (if i = 0 then (1 : ℂ) else 2) else 0)
      inv := _root_.CStarMatrix.ofMatrix (Matrix.of fun i j : Fin 2 ↦
        if i = j then (if i = 0 then (1 : ℂ) else (2⁻¹ : ℂ)) else 0)
      val_inv := by
        ext i j; fin_cases i <;> fin_cases j <;>
          norm_num [_root_.CStarMatrix.mul_apply, Fin.sum_univ_two]
      inv_val := by
        ext i j; fin_cases i <;> fin_cases j <;>
          norm_num [_root_.CStarMatrix.mul_apply, Fin.sum_univ_two] }
  let w₂ : (_root_.CStarMatrix (Fin 2) (Fin 2) ℂ)ˣ :=
    { val := _root_.CStarMatrix.ofMatrix (Matrix.of fun i j : Fin 2 ↦
        if i = j then (1 : ℂ) else if i = 0 ∧ j = 1 then 1 else 0)
      inv := _root_.CStarMatrix.ofMatrix (Matrix.of fun i j : Fin 2 ↦
        if i = j then (1 : ℂ) else if i = 0 ∧ j = 1 then -1 else 0)
      val_inv := by
        ext i j; fin_cases i <;> fin_cases j <;>
          norm_num [_root_.CStarMatrix.mul_apply, Fin.sum_univ_two]
      inv_val := by
        ext i j; fin_cases i <;> fin_cases j <;>
          norm_num [_root_.CStarMatrix.mul_apply, Fin.sum_univ_two] }
  let u₀ : (_root_.CStarMatrix (Fin 2) (Fin 2) ℂ)ˣ := star w₁ * w₁
  let v₀ : (_root_.CStarMatrix (Fin 2) (Fin 2) ℂ)ˣ := star w₂ * w₂
  have hu₀ : u₀ ∈ CStarAlgebra.strictPosTwistedSubgroup (_root_.CStarMatrix (Fin 2) (Fin 2) ℂ) := by
    rw [CStarAlgebra.mem_strictPosTwistedSubgroup]
    exact u₀.isUnit.isStrictlyPositive (by
      change 0 ≤ star (w₁ : _root_.CStarMatrix (Fin 2) (Fin 2) ℂ) * w₁
      exact star_mul_self_nonneg _)
  have hv₀ : v₀ ∈ CStarAlgebra.strictPosTwistedSubgroup (_root_.CStarMatrix (Fin 2) (Fin 2) ℂ) := by
    rw [CStarAlgebra.mem_strictPosTwistedSubgroup]
    exact v₀.isUnit.isStrictlyPositive (by
      change 0 ≤ star (w₂ : _root_.CStarMatrix (Fin 2) (Fin 2) ℂ) * w₂
      exact star_mul_self_nonneg _)
  have hne_val :
      (u₀ : _root_.CStarMatrix (Fin 2) (Fin 2) ℂ) * v₀ ≠ v₀ * u₀ := by
    intro hcomm
    have hentry := congrArg (fun M : _root_.CStarMatrix (Fin 2) (Fin 2) ℂ ↦ M 0 1) hcomm
    norm_num [u₀, v₀, w₁, w₂, _root_.CStarMatrix.mul_apply, _root_.CStarMatrix.star_apply,
      Fin.sum_univ_two] at hentry
    have htwo : (starRingEnd ℂ) 2 = 2 := by
      rw [show (2 : ℂ) = 1 + 1 by norm_num, map_add, map_one]
    rw [htwo] at hentry
    norm_num at hentry
  refine ⟨⟨u₀, hu₀⟩, ⟨v₀, hv₀⟩, fun h ↦ hne_val (congrArg Units.val h), ?_⟩
  rw [CStarAlgebra.mem_strictPosTwistedSubgroup]
  intro hsp
  have hstar : star (((u₀ * v₀ : (_root_.CStarMatrix (Fin 2) (Fin 2) ℂ)ˣ) :
      _root_.CStarMatrix (Fin 2) (Fin 2) ℂ)) =
        (v₀ : _root_.CStarMatrix (Fin 2) (Fin 2) ℂ) * u₀ := by
    rw [Units.val_mul, star_mul, hu₀.isSelfAdjoint.star_eq, hv₀.isSelfAdjoint.star_eq]
  have heq : (u₀ : _root_.CStarMatrix (Fin 2) (Fin 2) ℂ) * v₀ = v₀ * u₀ := by
    calc (u₀ : _root_.CStarMatrix (Fin 2) (Fin 2) ℂ) * v₀
        = (((u₀ * v₀ : (_root_.CStarMatrix (Fin 2) (Fin 2) ℂ)ˣ) :
            _root_.CStarMatrix (Fin 2) (Fin 2) ℂ)) :=
          (Units.val_mul u₀ v₀).symm
      _ = star (((u₀ * v₀ : (_root_.CStarMatrix (Fin 2) (Fin 2) ℂ)ˣ) :
          _root_.CStarMatrix (Fin 2) (Fin 2) ℂ)) := hsp.isSelfAdjoint.star_eq.symm
      _ = (v₀ : _root_.CStarMatrix (Fin 2) (Fin 2) ℂ) * u₀ := hstar
  exact hne_val heq

end CStarMatrix

namespace TwistedSubgroup

/-- Finite non-subgroup witness: in $\mathfrak{S}_3 = \mathrm{Perm}(\mathrm{Fin}\,3)$, the
anti-fixed involution locus `antiFixed (MonoidHom.id (Equiv.Perm (Fin 3)))` contains two
transpositions whose product is a $3$-cycle and lies outside the twisted subgroup. -/
theorem exists_mul_notMem_antiFixed_id_perm_fin_three :
    ∃ σ τ : Equiv.Perm (Fin 3),
      σ ∈ antiFixed (MonoidHom.id (Equiv.Perm (Fin 3))) ∧
        τ ∈ antiFixed (MonoidHom.id (Equiv.Perm (Fin 3))) ∧
        σ * τ ∉ antiFixed (MonoidHom.id (Equiv.Perm (Fin 3))) := by
  refine ⟨Equiv.swap 0 1, Equiv.swap 1 2, by simp [mem_antiFixed], by simp [mem_antiFixed], ?_⟩
  rw [mem_antiFixed, MonoidHom.id_apply]; intro h
  have h0 := Equiv.Perm.ext_iff.mp h 0; revert h0; decide

/-- Sharpness witness on $\mathbb{Z}^\times$: the full twisted subgroup
$(\top : \mathrm{TwistedSubgroup}\,\mathbb{Z}^\times)$ does not have bijective squaring. -/
theorem not_isSqBijective_top_intUnits : ¬ IsSqBijective (⊤ : TwistedSubgroup ℤˣ) := by
  intro hS
  have hsq : sqMap (⊤ : TwistedSubgroup ℤˣ) ⟨1, trivial⟩ =
      sqMap (⊤ : TwistedSubgroup ℤˣ) ⟨-1, trivial⟩ := by apply Subtype.ext; decide
  have h1 : (1 : ℤˣ) = -1 := congrArg Subtype.val (hS.injective hsq); revert h1; decide

/-- Sharpness witness for Riccati solvability on $\mathbb{Z}^\times$: the Riccati equation
$x \cdot 1^{-1} \cdot x = -1$ has no solution
$x \in (\top : \mathrm{TwistedSubgroup}\,\mathbb{Z}^\times)$. -/
theorem not_exists_riccati_top_intUnits :
    ¬ ∃ x : (⊤ : TwistedSubgroup ℤˣ), (x : ℤˣ) * (1 : ℤˣ)⁻¹ * (x : ℤˣ) = (-1 : ℤˣ) := by
  rintro ⟨⟨u, _⟩, hu⟩; change u * (1 : ℤˣ)⁻¹ * u = (-1 : ℤˣ) at hu
  rcases Int.units_eq_one_or u with rfl | rfl <;> revert hu <;> decide

end TwistedSubgroup

end PaperLib
