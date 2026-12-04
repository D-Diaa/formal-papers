module

public import PaperLib.Order.Lattice.InvolutionLattice
public import Mathlib.Order.Hom.Bounded

/-!
# Involutive Stone Algebras and Perfect Paradefinite Algebras

This module develops the equational theory, term-equivalence, and homomorphism theory of
**involutive Stone algebras** (Cignoli and Sagastume) and **perfect paradefinite algebras**
(Gomes, Esteva, Godo, and Marcos).

## Main definitions and results

* `Order.InvolutiveStoneAlgebra`: a De Morgan algebra equipped with a modal possibility operator
  `∇` (`nabla`) satisfying `(IS1)`–`(IS4)`, together with its equational calculus and Stone
  pseudocomplement `pcompl x = inv (nabla x)`.
* `Order.PerfectParadefiniteAlgebra`: a De Morgan algebra equipped with a consistency operator
  `∘` (`cons`) satisfying `(PP1)`–`(PP5)`, together with `nablaOfCons`, `delta`, `pcompl`, and
  the pointwise product instance `Order.PerfectParadefiniteAlgebra.instPi`.
* Term-equivalence between `Order.InvolutiveStoneAlgebra` and `Order.PerfectParadefiniteAlgebra`
  via `Order.PerfectParadefiniteAlgebra.toInvolutiveStoneAlgebra`,
  `Order.InvolutiveStoneAlgebra.toPerfectParadefiniteAlgebra`,
  `Order.InvolutiveStoneAlgebra.nablaOfCons_consOfNabla`, and
  `Order.PerfectParadefiniteAlgebra.consOfNabla_nablaOfCons`.
* Bundled homomorphisms `Order.InvolutiveStoneHom` and `Order.PerfectParadefiniteHom`.

## Axioms

All results in this module rely solely on standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Order

open InvolutionLattice

/-! ### Section 1: Involutive Stone Algebras -/

/-- An **involutive Stone algebra** (Cignoli–Sagastume) is a De Morgan algebra `L` equipped with
a unary possibility operator `nabla : L → L` satisfying:
- `(IS1)` `nabla ⊥ = ⊥`,
- `(IS2)` `x ⊓ nabla x = x`,
- `(IS3)` `nabla (x ⊓ y) = nabla x ⊓ nabla y`,
- `(IS4)` `InvolutionLattice.inv (nabla x) ⊓ nabla x = ⊥`. -/
class InvolutiveStoneAlgebra (L : Type*) extends InvolutionLattice.DeMorganAlgebra L where
  /-- The Stone possibility operator `∇`. -/
  nabla : L → L
  /-- `(IS1)`: `∇ ⊥ = ⊥`. -/
  nabla_bot : nabla ⊥ = ⊥
  /-- `(IS2)`: `x ⊓ ∇ x = x`. -/
  inf_nabla_self : ∀ x : L, x ⊓ nabla x = x
  /-- `(IS3)`: `∇` distributes over binary meets. -/
  nabla_inf : ∀ x y : L, nabla (x ⊓ y) = nabla x ⊓ nabla y
  /-- `(IS4)`: `~(∇ x) ⊓ ∇ x = ⊥`. -/
  inv_nabla_inf_nabla : ∀ x : L, InvolutionLattice.inv (nabla x) ⊓ nabla x = ⊥

namespace InvolutiveStoneAlgebra

attribute [simp] nabla_bot inf_nabla_self nabla_inf inv_nabla_inf_nabla

section

variable {L : Type*} [InvolutiveStoneAlgebra L]

/-- Every element is bounded above by `nabla x`. -/
theorem le_nabla (x : L) : x ≤ nabla x :=
  inf_eq_left.mp (inf_nabla_self x)

/-- `nabla` fixes the top element. -/
@[simp]
theorem nabla_top : nabla (⊤ : L) = ⊤ :=
  top_le_iff.mp (le_nabla ⊤)

/-- `nabla` is monotone. -/
theorem nabla_mono : Monotone (@nabla L _) := by
  intro a b hab
  have h : nabla a = nabla a ⊓ nabla b := by
    rw [← nabla_inf, inf_eq_left.mpr hab]
  exact inf_eq_left.mp h.symm

/-- Dual complementation law `~(∇ x) ⊔ ∇ x = ⊤`. -/
@[simp]
theorem inv_nabla_sup_nabla (x : L) :
    InvolutionLattice.inv (nabla x) ⊔ nabla x = ⊤ := by
  have h := congrArg InvolutionLattice.inv (inv_nabla_inf_nabla x)
  rw [InvolutionLattice.inv_inf, InvolutionLattice.inv_inv, InvolutionLattice.inv_bot,
    sup_comm] at h
  exact h

/-- `nabla` fixes `~(∇ x)`. -/
@[simp]
theorem nabla_inv_nabla (x : L) :
    nabla (InvolutionLattice.inv (nabla x)) = InvolutionLattice.inv (nabla x) := by
  set u := InvolutionLattice.inv (nabla x)
  set v := nabla x
  have huv : u ⊓ v = ⊥ := inv_nabla_inf_nabla x
  have huv' : u ⊔ v = ⊤ := inv_nabla_sup_nabla x
  have hnv : nabla u ⊓ v = ⊥ := by
    apply le_bot_iff.mp
    calc
      nabla u ⊓ v ≤ nabla u ⊓ nabla v := inf_le_inf_left _ (le_nabla v)
      _ = nabla (u ⊓ v) := (nabla_inf u v).symm
      _ = ⊥ := by rw [huv, nabla_bot]
  calc
    nabla u = nabla u ⊓ ⊤ := (inf_top_eq _).symm
    _ = nabla u ⊓ (u ⊔ v) := by rw [huv']
    _ = (nabla u ⊓ u) ⊔ (nabla u ⊓ v) := inf_sup_left _ _ _
    _ = u ⊔ ⊥ := by rw [inf_comm (nabla u) u, inf_nabla_self u, hnv]
    _ = u := sup_bot_eq u

/-- `nabla` is idempotent. -/
@[simp]
theorem nabla_nabla (x : L) : nabla (nabla x) = nabla x := by
  have h := nabla_inv_nabla (InvolutionLattice.inv (nabla x))
  rw [nabla_inv_nabla x, InvolutionLattice.inv_inv] at h
  exact h

/-- `nabla` distributes over binary joins. -/
@[simp]
theorem nabla_sup (x y : L) : nabla (x ⊔ y) = nabla x ⊔ nabla y := by
  apply le_antisymm
  · set u := InvolutionLattice.inv (nabla x ⊔ nabla y)
    have hu_eq : u = InvolutionLattice.inv (nabla x) ⊓ InvolutionLattice.inv (nabla y) :=
      InvolutionLattice.inv_sup _ _
    have hnu : nabla u = u := by
      rw [hu_eq, nabla_inf, nabla_inv_nabla, nabla_inv_nabla]
    have hux : u ⊓ x = ⊥ := le_bot_iff.mp <| by
      rw [hu_eq]
      calc
        (InvolutionLattice.inv (nabla x) ⊓ InvolutionLattice.inv (nabla y)) ⊓ x
          ≤ InvolutionLattice.inv (nabla x) ⊓ nabla x :=
            inf_le_inf inf_le_left (le_nabla x)
        _ = ⊥ := inv_nabla_inf_nabla x
    have huy : u ⊓ y = ⊥ := le_bot_iff.mp <| by
      rw [hu_eq]
      calc
        (InvolutionLattice.inv (nabla x) ⊓ InvolutionLattice.inv (nabla y)) ⊓ y
          ≤ InvolutionLattice.inv (nabla y) ⊓ nabla y :=
            inf_le_inf inf_le_right (le_nabla y)
        _ = ⊥ := inv_nabla_inf_nabla y
    have huxy : u ⊓ (x ⊔ y) = ⊥ := by
      rw [inf_sup_left, hux, huy, sup_bot_eq]
    have hnu_xy : u ⊓ nabla (x ⊔ y) = ⊥ := by
      calc
        u ⊓ nabla (x ⊔ y) = nabla u ⊓ nabla (x ⊔ y) := by rw [hnu]
        _ = nabla (u ⊓ (x ⊔ y)) := (nabla_inf u (x ⊔ y)).symm
        _ = ⊥ := by rw [huxy, nabla_bot]
    have htop : u ⊔ (nabla x ⊔ nabla y) = ⊤ := by
      rw [hu_eq, sup_inf_right]
      have h1 : InvolutionLattice.inv (nabla x) ⊔ (nabla x ⊔ nabla y) = ⊤ := by
        rw [← sup_assoc, inv_nabla_sup_nabla, top_sup_eq]
      have h2 : InvolutionLattice.inv (nabla y) ⊔ (nabla x ⊔ nabla y) = ⊤ := by
        rw [sup_left_comm, inv_nabla_sup_nabla, sup_top_eq]
      rw [h1, h2, top_inf_eq]
    calc
      nabla (x ⊔ y) = nabla (x ⊔ y) ⊓ ⊤ := (inf_top_eq _).symm
      _ = nabla (x ⊔ y) ⊓ (u ⊔ (nabla x ⊔ nabla y)) := by rw [htop]
      _ = (nabla (x ⊔ y) ⊓ u) ⊔ (nabla (x ⊔ y) ⊓ (nabla x ⊔ nabla y)) := inf_sup_left _ _ _
      _ = ⊥ ⊔ (nabla (x ⊔ y) ⊓ (nabla x ⊔ nabla y)) := by rw [inf_comm, hnu_xy]
      _ = nabla (x ⊔ y) ⊓ (nabla x ⊔ nabla y) := bot_sup_eq _
      _ ≤ nabla x ⊔ nabla y := inf_le_right
  · exact sup_le (nabla_mono le_sup_left) (nabla_mono le_sup_right)

/-- `nabla x = ⊥` if and only if `x = ⊥`. -/
@[simp]
theorem nabla_eq_bot_iff (x : L) : nabla x = ⊥ ↔ x = ⊥ :=
  ⟨fun h ↦ le_bot_iff.mp ((le_nabla x).trans h.le), fun h ↦ by rw [h, nabla_bot]⟩

/-- The Stone pseudocomplement `x* := ~(∇ x)` in an involutive Stone algebra. -/
def pcompl (x : L) : L :=
  InvolutionLattice.inv (nabla x)

/-- Defining formula for `InvolutiveStoneAlgebra.pcompl`. -/
theorem pcompl_def (x : L) : pcompl x = InvolutionLattice.inv (nabla x) := by
  rfl

/-- An element is disjoint from its pseudocomplement. -/
@[simp]
theorem inf_pcompl_eq_bot (x : L) : x ⊓ pcompl x = ⊥ :=
  le_bot_iff.mp <| by
    rw [pcompl_def, inf_comm]
    exact (inf_le_inf_left _ (le_nabla x)).trans (inv_nabla_inf_nabla x).le

/-- Galois characterization of the pseudocomplement: `y ≤ pcompl x ↔ x ⊓ y = ⊥`. -/
theorem le_pcompl_iff_inf_eq_bot (x y : L) : y ≤ pcompl x ↔ x ⊓ y = ⊥ := by
  constructor
  · intro hy
    exact le_bot_iff.mp <| (inf_le_inf_left x hy).trans (inf_pcompl_eq_bot x).le
  · intro hxy
    have hny : y ⊓ nabla x = ⊥ := le_bot_iff.mp <| by
      calc
        y ⊓ nabla x ≤ nabla y ⊓ nabla x := inf_le_inf_right _ (le_nabla y)
        _ = nabla (y ⊓ x) := (nabla_inf y x).symm
        _ = ⊥ := by rw [inf_comm, hxy, nabla_bot]
    rw [pcompl_def]
    calc
      y = y ⊓ ⊤ := (inf_top_eq y).symm
      _ = y ⊓ (InvolutionLattice.inv (nabla x) ⊔ nabla x) := by rw [inv_nabla_sup_nabla]
      _ = (y ⊓ InvolutionLattice.inv (nabla x)) ⊔ (y ⊓ nabla x) := inf_sup_left _ _ _
      _ = (y ⊓ InvolutionLattice.inv (nabla x)) ⊔ ⊥ := by rw [hny]
      _ = y ⊓ InvolutionLattice.inv (nabla x) := sup_bot_eq _
      _ ≤ InvolutionLattice.inv (nabla x) := inf_le_right

/-- Stone equation `x* ⊔ x** = ⊤`. -/
@[simp]
theorem pcompl_sup_pcompl_pcompl (x : L) : pcompl x ⊔ pcompl (pcompl x) = ⊤ := by
  rw [pcompl_def, pcompl_def, nabla_inv_nabla, InvolutionLattice.inv_inv, inv_nabla_sup_nabla]

end

end InvolutiveStoneAlgebra

/-! ### Section 2: Perfect Paradefinite Algebras and Term-Equivalence -/

/-- A **perfect paradefinite algebra** (Gomes–Esteva–Godo–Marcos) is a De Morgan algebra `L`
equipped with a consistency operator `cons : L → L` satisfying `(PP1)`–`(PP5)`. -/
class PerfectParadefiniteAlgebra (L : Type*) extends InvolutionLattice.DeMorganAlgebra L where
  /-- The consistency operator `∘`. -/
  cons : L → L
  /-- `(PP1)`: `∘(∘ x) = ⊤`. -/
  cons_cons : ∀ x : L, cons (cons x) = ⊤
  /-- `(PP2)`: `∘(~x) = ∘ x`. -/
  cons_inv : ∀ x : L, cons (InvolutionLattice.inv x) = cons x
  /-- `(PP3)`: `∘ ⊤ = ⊤`. -/
  cons_top : cons ⊤ = ⊤
  /-- `(PP4)`: `x ⊓ ~x ⊓ ∘ x = ⊥`. -/
  inf_inv_inf_cons : ∀ x : L, x ⊓ InvolutionLattice.inv x ⊓ cons x = ⊥
  /-- `(PP5)`: consistency of a meet. -/
  cons_inf : ∀ x y : L,
    cons (x ⊓ y) =
      (cons x ⊔ cons y) ⊓ (cons x ⊔ InvolutionLattice.inv y) ⊓
        (cons y ⊔ InvolutionLattice.inv x)

namespace PerfectParadefiniteAlgebra

attribute [simp] cons_cons cons_inv cons_top inf_inv_inf_cons

section

variable {L : Type*} [PerfectParadefiniteAlgebra L]

/-- Consistency of the bottom element is `⊤`. -/
@[simp]
theorem cons_bot : cons (⊥ : L) = ⊤ := by
  rw [← InvolutionLattice.inv_top, cons_inv, cons_top]

/-- Every consistency value `cons x` is disjoint from its involution `inv (cons x)`. -/
@[simp]
theorem cons_inf_inv_cons (x : L) :
    cons x ⊓ InvolutionLattice.inv (cons x) = ⊥ := by
  have h := inf_inv_inf_cons (cons x)
  rw [cons_cons, inf_top_eq] at h
  exact h

/-- Every consistency value `cons x` joins with `inv (cons x)` to `⊤`. -/
@[simp]
theorem cons_sup_inv_cons (x : L) :
    cons x ⊔ InvolutionLattice.inv (cons x) = ⊤ := by
  have h := congrArg InvolutionLattice.inv (cons_inf_inv_cons x)
  rw [InvolutionLattice.inv_inf, InvolutionLattice.inv_inv, InvolutionLattice.inv_bot,
    sup_comm] at h
  exact h

/-- Consistency of a join `x ⊔ y`. -/
theorem cons_sup (x y : L) :
    cons (x ⊔ y) =
      (cons x ⊔ cons y) ⊓ (cons x ⊔ y) ⊓ (cons y ⊔ x) := by
  rw [← cons_inv (x ⊔ y), InvolutionLattice.inv_sup, cons_inf,
    cons_inv, cons_inv, InvolutionLattice.inv_inv, InvolutionLattice.inv_inv]

/-- Possibility operator `∇ x := x ⊔ ~(∘ x)` derived from consistency. -/
def nablaOfCons (x : L) : L :=
  x ⊔ InvolutionLattice.inv (cons x)

/-- Defining formula for `PerfectParadefiniteAlgebra.nablaOfCons`. -/
theorem nablaOfCons_def (x : L) : nablaOfCons x = x ⊔ InvolutionLattice.inv (cons x) := by
  rfl

/-- Necessity operator `Δ x := x ⊓ ∘ x` derived from consistency. -/
def delta (x : L) : L :=
  x ⊓ cons x

/-- Defining formula for `PerfectParadefiniteAlgebra.delta`. -/
theorem delta_def (x : L) : delta x = x ⊓ cons x := by
  rfl

/-- Pseudocomplement `x* := ~x ⊓ ∘ x` in a perfect paradefinite algebra. -/
def pcompl (x : L) : L :=
  InvolutionLattice.inv x ⊓ cons x

/-- Defining formula for `PerfectParadefiniteAlgebra.pcompl`. -/
theorem pcompl_def (x : L) : pcompl x = InvolutionLattice.inv x ⊓ cons x := by
  rfl

/-- `pcompl x` agrees with `inv (nablaOfCons x)`. -/
theorem pcompl_eq_inv_nabla (x : L) :
    pcompl x = InvolutionLattice.inv (nablaOfCons x) := by
  rw [pcompl_def, nablaOfCons_def, InvolutionLattice.inv_sup, InvolutionLattice.inv_inv]

/-- `delta x` agrees with `inv (nablaOfCons (inv x))`. -/
theorem delta_eq_inv_nabla_inv (x : L) :
    delta x = InvolutionLattice.inv (nablaOfCons (InvolutionLattice.inv x)) := by
  rw [delta_def, nablaOfCons_def, cons_inv, InvolutionLattice.inv_sup,
    InvolutionLattice.inv_inv, InvolutionLattice.inv_inv]

end

/-- Every perfect paradefinite algebra carries a canonical involutive Stone algebra structure via
`nablaOfCons`. -/
@[expose, instance_reducible]
def toInvolutiveStoneAlgebra (L : Type*) [PerfectParadefiniteAlgebra L] :
    InvolutiveStoneAlgebra L where
  nabla := @nablaOfCons L _
  nabla_bot := by
    rw [nablaOfCons_def, cons_bot, InvolutionLattice.inv_top, bot_sup_eq]
  inf_nabla_self x := by
    rw [nablaOfCons_def, inf_sup_self]
  nabla_inf x y := by
    rw [nablaOfCons_def, nablaOfCons_def, nablaOfCons_def, cons_inf,
      InvolutionLattice.inv_inf, InvolutionLattice.inv_inf,
      InvolutionLattice.inv_sup, InvolutionLattice.inv_sup, InvolutionLattice.inv_sup,
      InvolutionLattice.inv_inv, InvolutionLattice.inv_inv,
      inf_sup_right, inf_sup_left, inf_sup_left]
    simp only [sup_assoc, sup_comm, sup_left_comm, inf_comm]
  inv_nabla_inf_nabla x := by
    rw [← pcompl_eq_inv_nabla, pcompl_def, nablaOfCons_def, inf_sup_left]
    have h1 : (InvolutionLattice.inv x ⊓ cons x) ⊓ x = ⊥ := by
      calc
        (InvolutionLattice.inv x ⊓ cons x) ⊓ x = x ⊓ InvolutionLattice.inv x ⊓ cons x := by ac_rfl
        _ = ⊥ := inf_inv_inf_cons x
    have h2 : (InvolutionLattice.inv x ⊓ cons x) ⊓ InvolutionLattice.inv (cons x) = ⊥ := by
      rw [inf_assoc, cons_inf_inv_cons, inf_bot_eq]
    rw [h1, h2, sup_bot_eq]

section

variable {L : Type*} [PerfectParadefiniteAlgebra L]

/-- Evaluating `nabla` on `toInvolutiveStoneAlgebra` recovers `nablaOfCons`. -/
@[simp]
theorem nabla_toInvolutiveStoneAlgebra (x : L) :
    @InvolutiveStoneAlgebra.nabla L (toInvolutiveStoneAlgebra L) x = nablaOfCons x := by
  rfl

/-- Round-trip identity: recovering `cons` from `nablaOfCons`. -/
@[simp]
theorem consOfNabla_nablaOfCons (x : L) :
    InvolutionLattice.inv (nablaOfCons x) ⊔
      InvolutionLattice.inv (nablaOfCons (InvolutionLattice.inv x)) = cons x := by
  rw [← pcompl_eq_inv_nabla, ← delta_eq_inv_nabla_inv, pcompl_def, delta_def, ← inf_sup_right]
  have htop : InvolutionLattice.inv x ⊔ x ⊔ InvolutionLattice.inv (cons x) = ⊤ := by
    have h := congrArg InvolutionLattice.inv (inf_inv_inf_cons x)
    rw [InvolutionLattice.inv_inf, InvolutionLattice.inv_inf, InvolutionLattice.inv_inv,
      InvolutionLattice.inv_bot, sup_comm (InvolutionLattice.inv x) x] at h
    simpa [sup_comm, sup_left_comm, sup_assoc] using h
  calc
    (InvolutionLattice.inv x ⊔ x) ⊓ cons x
      = ((InvolutionLattice.inv x ⊔ x) ⊓ cons x) ⊔
          (InvolutionLattice.inv (cons x) ⊓ cons x) := by
            rw [inf_comm (InvolutionLattice.inv (cons x)), cons_inf_inv_cons, sup_bot_eq]
    _ = (InvolutionLattice.inv x ⊔ x ⊔ InvolutionLattice.inv (cons x)) ⊓ cons x :=
        (inf_sup_right _ _ _).symm
    _ = ⊤ ⊓ cons x := by rw [htop]
    _ = cons x := top_inf_eq _

/-- `cons x` splits as `delta x ⊔ pcompl x`. -/
theorem cons_eq_delta_sup_pcompl (x : L) : cons x = delta x ⊔ pcompl x := by
  rw [delta_eq_inv_nabla_inv, pcompl_eq_inv_nabla, sup_comm, consOfNabla_nablaOfCons]

/-- Galois characterization of `pcompl` in a perfect paradefinite algebra. -/
theorem le_pcompl_iff_inf_eq_bot (x y : L) : y ≤ pcompl x ↔ x ⊓ y = ⊥ := by
  rw [pcompl_eq_inv_nabla]
  exact @InvolutiveStoneAlgebra.le_pcompl_iff_inf_eq_bot L (toInvolutiveStoneAlgebra L) x y

/-- Stone equation `x* ⊔ x** = ⊤` in a perfect paradefinite algebra. -/
@[simp]
theorem pcompl_sup_pcompl_pcompl (x : L) : pcompl x ⊔ pcompl (pcompl x) = ⊤ := by
  let _ : InvolutiveStoneAlgebra L := toInvolutiveStoneAlgebra L
  have h := InvolutiveStoneAlgebra.pcompl_sup_pcompl_pcompl x
  rw [InvolutiveStoneAlgebra.pcompl_def, InvolutiveStoneAlgebra.pcompl_def,
    nabla_toInvolutiveStoneAlgebra, nabla_toInvolutiveStoneAlgebra] at h
  rw [pcompl_eq_inv_nabla, pcompl_eq_inv_nabla]
  exact h

/-- `nablaOfCons` maps `⊥` to `⊥`. -/
@[simp]
theorem nablaOfCons_bot : nablaOfCons (⊥ : L) = ⊥ :=
  @InvolutiveStoneAlgebra.nabla_bot L (toInvolutiveStoneAlgebra L)

/-- `nablaOfCons` maps `⊤` to `⊤`. -/
@[simp]
theorem nablaOfCons_top : nablaOfCons (⊤ : L) = ⊤ :=
  @InvolutiveStoneAlgebra.nabla_top L (toInvolutiveStoneAlgebra L)

/-- Every element is bounded above by `nablaOfCons x`. -/
theorem le_nablaOfCons (x : L) : x ≤ nablaOfCons x :=
  @InvolutiveStoneAlgebra.le_nabla L (toInvolutiveStoneAlgebra L) x

/-- `nablaOfCons` distributes over binary meets. -/
@[simp]
theorem nablaOfCons_inf (x y : L) :
    nablaOfCons (x ⊓ y) = nablaOfCons x ⊓ nablaOfCons y :=
  @InvolutiveStoneAlgebra.nabla_inf L (toInvolutiveStoneAlgebra L) x y

/-- `nablaOfCons` distributes over binary joins. -/
@[simp]
theorem nablaOfCons_sup (x y : L) :
    nablaOfCons (x ⊔ y) = nablaOfCons x ⊔ nablaOfCons y :=
  @InvolutiveStoneAlgebra.nabla_sup L (toInvolutiveStoneAlgebra L) x y

/-- `delta x ≤ x`. -/
theorem delta_le (x : L) : delta x ≤ x :=
  inf_le_left

/-- `delta ⊤ = ⊤`. -/
@[simp]
theorem delta_top : delta (⊤ : L) = ⊤ := by
  rw [delta_def, cons_top, top_inf_eq]

/-- `delta ⊥ = ⊥`. -/
@[simp]
theorem delta_bot : delta (⊥ : L) = ⊥ := by
  rw [delta_def, bot_inf_eq]

/-- `delta` distributes over binary meets. -/
@[simp]
theorem delta_inf (x y : L) : delta (x ⊓ y) = delta x ⊓ delta y := by
  rw [delta_eq_inv_nabla_inv, delta_eq_inv_nabla_inv, delta_eq_inv_nabla_inv,
    InvolutionLattice.inv_inf, nablaOfCons_sup, InvolutionLattice.inv_sup]

/-- `delta` distributes over binary joins. -/
@[simp]
theorem delta_sup (x y : L) : delta (x ⊔ y) = delta x ⊔ delta y := by
  rw [delta_eq_inv_nabla_inv, delta_eq_inv_nabla_inv, delta_eq_inv_nabla_inv,
    InvolutionLattice.inv_sup, nablaOfCons_inf, InvolutionLattice.inv_inf]

/-- `delta x = ⊤` if and only if `x = ⊤`. -/
@[simp]
theorem delta_eq_top_iff (x : L) : delta x = ⊤ ↔ x = ⊤ :=
  ⟨fun h ↦ top_le_iff.mp (h.symm.le.trans (delta_le x)), fun h ↦ by rw [h, delta_top]⟩

/-- `delta (cons x) = cons x`. -/
@[simp]
theorem delta_cons (x : L) : delta (cons x) = cons x := by
  rw [delta_def, cons_cons, inf_top_eq]

/-- `nablaOfCons (cons x) = cons x`. -/
@[simp]
theorem nablaOfCons_cons (x : L) : nablaOfCons (cons x) = cons x := by
  rw [nablaOfCons_def, cons_cons, InvolutionLattice.inv_top, sup_bot_eq]

/-- `delta x` and `inv (delta x)` are complementary. -/
@[simp]
theorem delta_inf_inv_delta (x : L) :
    delta x ⊓ InvolutionLattice.inv (delta x) = ⊥ := by
  rw [delta_eq_inv_nabla_inv, InvolutionLattice.inv_inv]
  exact @InvolutiveStoneAlgebra.inv_nabla_inf_nabla L (toInvolutiveStoneAlgebra L)
    (InvolutionLattice.inv x)

/-- `delta x ⊔ inv (delta x) = ⊤`. -/
@[simp]
theorem delta_sup_inv_delta (x : L) :
    delta x ⊔ InvolutionLattice.inv (delta x) = ⊤ := by
  rw [delta_eq_inv_nabla_inv, InvolutionLattice.inv_inv]
  exact @InvolutiveStoneAlgebra.inv_nabla_sup_nabla L (toInvolutiveStoneAlgebra L)
    (InvolutionLattice.inv x)

/-- `nablaOfCons x ⊓ inv (nablaOfCons x) = ⊥`. -/
@[simp]
theorem nablaOfCons_inf_inv_nablaOfCons (x : L) :
    nablaOfCons x ⊓ InvolutionLattice.inv (nablaOfCons x) = ⊥ := by
  rw [inf_comm]
  exact @InvolutiveStoneAlgebra.inv_nabla_inf_nabla L (toInvolutiveStoneAlgebra L) x

/-- `nablaOfCons x ⊔ inv (nablaOfCons x) = ⊤`. -/
@[simp]
theorem nablaOfCons_sup_inv_nablaOfCons (x : L) :
    nablaOfCons x ⊔ InvolutionLattice.inv (nablaOfCons x) = ⊤ := by
  rw [sup_comm]
  exact @InvolutiveStoneAlgebra.inv_nabla_sup_nabla L (toInvolutiveStoneAlgebra L) x

end

/-- Pointwise `PerfectParadefiniteAlgebra` structure on an indexed product `∀ i, π i`. -/
instance instPi {ι : Type*} {π : ι → Type*} [∀ i, PerfectParadefiniteAlgebra (π i)] :
    PerfectParadefiniteAlgebra (∀ i, π i) where
  __ := (inferInstance : DistribLattice (∀ i, π i))
  __ := (inferInstance : BoundedOrder (∀ i, π i))
  inv f i := InvolutionLattice.inv (f i)
  inv_antitone _ _ h i := InvolutionLattice.inv_antitone (h i)
  inv_inv f := funext fun i ↦ InvolutionLattice.inv_inv (f i)
  cons f i := cons (f i)
  cons_cons f := funext fun i ↦ cons_cons (f i)
  cons_inv f := funext fun i ↦ cons_inv (f i)
  cons_top := funext fun _ ↦ cons_top
  inf_inv_inf_cons f := funext fun i ↦ inf_inv_inf_cons (f i)
  cons_inf f g := funext fun i ↦ cons_inf (f i) (g i)

/-- Pointwise evaluation of `cons` on an indexed product `∀ i, π i`. -/
@[simp]
theorem pi_cons_apply {ι : Type*} {π : ι → Type*}
    [∀ i, PerfectParadefiniteAlgebra (π i)] (f : ∀ i, π i) (i : ι) :
    cons f i = cons (f i) := by
  rfl

/-- Pointwise evaluation of `InvolutionLattice.inv` on an indexed product of perfect paradefinite
algebras. -/
@[simp]
theorem pi_inv_apply {ι : Type*} {π : ι → Type*}
    [∀ i, PerfectParadefiniteAlgebra (π i)] (f : ∀ i, π i) (i : ι) :
    InvolutionLattice.inv f i = InvolutionLattice.inv (f i) := by
  rfl

/-- Pointwise `PerfectParadefiniteAlgebra` structure on a binary product `L₁ × L₂`. -/
instance instProd {L₁ L₂ : Type*} [PerfectParadefiniteAlgebra L₁]
    [PerfectParadefiniteAlgebra L₂] : PerfectParadefiniteAlgebra (L₁ × L₂) where
  __ := (inferInstance : DistribLattice (L₁ × L₂))
  __ := (inferInstance : BoundedOrder (L₁ × L₂))
  inv p := (InvolutionLattice.inv p.1, InvolutionLattice.inv p.2)
  inv_antitone _ _ h := ⟨InvolutionLattice.inv_antitone h.1, InvolutionLattice.inv_antitone h.2⟩
  inv_inv p := Prod.ext (InvolutionLattice.inv_inv p.1) (InvolutionLattice.inv_inv p.2)
  cons p := (cons p.1, cons p.2)
  cons_cons p := Prod.ext (cons_cons p.1) (cons_cons p.2)
  cons_inv p := Prod.ext (cons_inv p.1) (cons_inv p.2)
  cons_top := Prod.ext cons_top cons_top
  inf_inv_inf_cons p := Prod.ext (inf_inv_inf_cons p.1) (inf_inv_inf_cons p.2)
  cons_inf p q := Prod.ext (cons_inf p.1 q.1) (cons_inf p.2 q.2)

/-- First projection of `cons` on a product `L₁ × L₂`. -/
@[simp]
theorem prod_cons_fst {L₁ L₂ : Type*} [PerfectParadefiniteAlgebra L₁]
    [PerfectParadefiniteAlgebra L₂] (p : L₁ × L₂) :
    (cons p).1 = cons p.1 := by
  rfl

/-- Second projection of `cons` on a product `L₁ × L₂`. -/
@[simp]
theorem prod_cons_snd {L₁ L₂ : Type*} [PerfectParadefiniteAlgebra L₁]
    [PerfectParadefiniteAlgebra L₂] (p : L₁ × L₂) :
    (cons p).2 = cons p.2 := by
  rfl

/-- First projection of `InvolutionLattice.inv` on a product of perfect paradefinite algebras. -/
@[simp]
theorem prod_inv_fst {L₁ L₂ : Type*} [PerfectParadefiniteAlgebra L₁]
    [PerfectParadefiniteAlgebra L₂] (p : L₁ × L₂) :
    (InvolutionLattice.inv p).1 = InvolutionLattice.inv p.1 := by
  rfl

/-- Second projection of `InvolutionLattice.inv` on a product of perfect paradefinite algebras. -/
@[simp]
theorem prod_inv_snd {L₁ L₂ : Type*} [PerfectParadefiniteAlgebra L₁]
    [PerfectParadefiniteAlgebra L₂] (p : L₁ × L₂) :
    (InvolutionLattice.inv p).2 = InvolutionLattice.inv p.2 := by
  rfl

end PerfectParadefiniteAlgebra

namespace InvolutiveStoneAlgebra

section

variable {L : Type*} [InvolutiveStoneAlgebra L]

/-- Consistency operator `∘ x := ~(∇ x) ⊔ ~(∇ (~x))` derived from `nabla`. -/
def consOfNabla (x : L) : L :=
  InvolutionLattice.inv (nabla x) ⊔ InvolutionLattice.inv (nabla (InvolutionLattice.inv x))

/-- Defining formula for `InvolutiveStoneAlgebra.consOfNabla`. -/
theorem consOfNabla_def (x : L) :
    consOfNabla x =
      InvolutionLattice.inv (nabla x) ⊔
        InvolutionLattice.inv (nabla (InvolutionLattice.inv x)) := by
  rfl

private theorem consOfNabla_inf_inv_eq (y : L) :
    consOfNabla y ⊓ InvolutionLattice.inv y = InvolutionLattice.inv (nabla y) := by
  rw [consOfNabla_def, inf_sup_right]
  have h1 : InvolutionLattice.inv (nabla y) ⊓ InvolutionLattice.inv y =
      InvolutionLattice.inv (nabla y) :=
    inf_eq_left.mpr (InvolutionLattice.inv_antitone (le_nabla y))
  have h2 : InvolutionLattice.inv (nabla (InvolutionLattice.inv y)) ⊓
      InvolutionLattice.inv y = ⊥ :=
    le_bot_iff.mp <| (inf_le_inf_left _ (le_nabla (InvolutionLattice.inv y))).trans
      (inv_nabla_inf_nabla (InvolutionLattice.inv y)).le
  rw [h1, h2, sup_bot_eq]

end

/-- Every involutive Stone algebra carries a canonical perfect paradefinite algebra structure via
`consOfNabla`. -/
@[expose, instance_reducible]
def toPerfectParadefiniteAlgebra (L : Type*) [InvolutiveStoneAlgebra L] :
    PerfectParadefiniteAlgebra L where
  cons := @consOfNabla L _
  cons_cons x := by
    have hnc : nabla (consOfNabla x) = consOfNabla x := by
      rw [consOfNabla_def, nabla_sup, nabla_inv_nabla, nabla_inv_nabla]
    have hnic : nabla (InvolutionLattice.inv (consOfNabla x)) =
        InvolutionLattice.inv (consOfNabla x) := by
      rw [consOfNabla_def, InvolutionLattice.inv_sup, InvolutionLattice.inv_inv,
        InvolutionLattice.inv_inv, nabla_inf, nabla_nabla, nabla_nabla]
    rw [consOfNabla_def, hnc, hnic, InvolutionLattice.inv_inv, consOfNabla_def,
      InvolutionLattice.inv_sup, InvolutionLattice.inv_inv, InvolutionLattice.inv_inv,
      sup_inf_right]
    have h1 : nabla x ⊔ (InvolutionLattice.inv (nabla x) ⊔
        InvolutionLattice.inv (nabla (InvolutionLattice.inv x))) = ⊤ := by
      rw [← sup_assoc, sup_comm (nabla x), inv_nabla_sup_nabla, top_sup_eq]
    have h2 : nabla (InvolutionLattice.inv x) ⊔ (InvolutionLattice.inv (nabla x) ⊔
        InvolutionLattice.inv (nabla (InvolutionLattice.inv x))) = ⊤ := by
      rw [sup_left_comm, sup_comm (nabla (InvolutionLattice.inv x)), inv_nabla_sup_nabla,
        sup_top_eq]
    rw [h1, h2, top_inf_eq]
  cons_inv x := by
    rw [consOfNabla_def, consOfNabla_def, InvolutionLattice.inv_inv, sup_comm]
  cons_top := by
    rw [consOfNabla_def, nabla_top, InvolutionLattice.inv_top, nabla_bot,
      InvolutionLattice.inv_bot, bot_sup_eq]
  inf_inv_inf_cons x := by
    rw [consOfNabla_def, inf_sup_left]
    have h1 : x ⊓ InvolutionLattice.inv x ⊓ InvolutionLattice.inv (nabla x) = ⊥ :=
      le_bot_iff.mp <| by
        calc
          x ⊓ InvolutionLattice.inv x ⊓ InvolutionLattice.inv (nabla x)
            ≤ InvolutionLattice.inv (nabla x) ⊓ nabla x :=
              le_inf inf_le_right (inf_le_left.trans (inf_le_left.trans (le_nabla x)))
          _ = ⊥ := inv_nabla_inf_nabla x
    have h2 : x ⊓ InvolutionLattice.inv x ⊓
        InvolutionLattice.inv (nabla (InvolutionLattice.inv x)) = ⊥ :=
      le_bot_iff.mp <| by
        calc
          x ⊓ InvolutionLattice.inv x ⊓
              InvolutionLattice.inv (nabla (InvolutionLattice.inv x))
            ≤ InvolutionLattice.inv (nabla (InvolutionLattice.inv x)) ⊓
                nabla (InvolutionLattice.inv x) :=
              le_inf inf_le_right
                (inf_le_left.trans (inf_le_right.trans (le_nabla (InvolutionLattice.inv x))))
          _ = ⊥ := inv_nabla_inf_nabla (InvolutionLattice.inv x)
    rw [h1, h2, sup_bot_eq]
  cons_inf x y := by
    have hlhs : consOfNabla (x ⊓ y) =
        (consOfNabla x ⊔ InvolutionLattice.inv (nabla y)) ⊓
          (consOfNabla y ⊔ InvolutionLattice.inv (nabla x)) := by
      rw [consOfNabla_def, nabla_inf, InvolutionLattice.inv_inf, InvolutionLattice.inv_inf,
        nabla_sup, InvolutionLattice.inv_sup, sup_inf_left]
      simp only [consOfNabla_def]
      ac_rfl
    have hfx : (consOfNabla x ⊔ consOfNabla y) ⊓
        (consOfNabla x ⊔ InvolutionLattice.inv y) =
        consOfNabla x ⊔ InvolutionLattice.inv (nabla y) := by
      rw [← sup_inf_left, consOfNabla_inf_inv_eq]
    have hfy : (consOfNabla x ⊔ consOfNabla y) ⊓
        (consOfNabla y ⊔ InvolutionLattice.inv x) =
        consOfNabla y ⊔ InvolutionLattice.inv (nabla x) := by
      rw [sup_comm (consOfNabla x) (consOfNabla y), ← sup_inf_left, consOfNabla_inf_inv_eq]
    rw [hlhs, ← hfx, ← hfy]
    ac_rfl

section

variable {L : Type*} [InvolutiveStoneAlgebra L]

/-- Evaluating `cons` on `toPerfectParadefiniteAlgebra` recovers `consOfNabla`. -/
@[simp]
theorem cons_toPerfectParadefiniteAlgebra (x : L) :
    @PerfectParadefiniteAlgebra.cons L (toPerfectParadefiniteAlgebra L) x = consOfNabla x := by
  rfl

/-- Round-trip identity: recovering `nabla` from `consOfNabla`. -/
@[simp]
theorem nablaOfCons_consOfNabla (x : L) :
    x ⊔ InvolutionLattice.inv (consOfNabla x) = nabla x := by
  rw [consOfNabla_def, InvolutionLattice.inv_sup, InvolutionLattice.inv_inv,
    InvolutionLattice.inv_inv, sup_inf_left, sup_eq_right.mpr (le_nabla x)]
  have htop : x ⊔ nabla (InvolutionLattice.inv x) = ⊤ := by
    have hbot : InvolutionLattice.inv x ⊓
        InvolutionLattice.inv (nabla (InvolutionLattice.inv x)) = ⊥ :=
      le_bot_iff.mp <| by
        rw [inf_comm]
        exact (inf_le_inf_left _ (le_nabla (InvolutionLattice.inv x))).trans
          (inv_nabla_inf_nabla (InvolutionLattice.inv x)).le
    have h := congrArg InvolutionLattice.inv hbot
    rw [InvolutionLattice.inv_inf, InvolutionLattice.inv_inv, InvolutionLattice.inv_inv,
      InvolutionLattice.inv_bot] at h
    exact h
  rw [htop, inf_top_eq]

end

/-- Pointwise `InvolutiveStoneAlgebra` structure on an indexed product `∀ i, π i`. -/
instance instPi {ι : Type*} {π : ι → Type*} [∀ i, InvolutiveStoneAlgebra (π i)] :
    InvolutiveStoneAlgebra (∀ i, π i) where
  __ := (inferInstance : DistribLattice (∀ i, π i))
  __ := (inferInstance : BoundedOrder (∀ i, π i))
  inv f i := InvolutionLattice.inv (f i)
  inv_antitone _ _ h i := InvolutionLattice.inv_antitone (h i)
  inv_inv f := funext fun i ↦ InvolutionLattice.inv_inv (f i)
  nabla f i := nabla (f i)
  nabla_bot := funext fun _ ↦ nabla_bot
  inf_nabla_self f := funext fun i ↦ inf_nabla_self (f i)
  nabla_inf f g := funext fun i ↦ nabla_inf (f i) (g i)
  inv_nabla_inf_nabla f := funext fun i ↦ inv_nabla_inf_nabla (f i)

/-- Pointwise evaluation of `nabla` on an indexed product `∀ i, π i`. -/
@[simp]
theorem pi_nabla_apply {ι : Type*} {π : ι → Type*}
    [∀ i, InvolutiveStoneAlgebra (π i)] (f : ∀ i, π i) (i : ι) :
    nabla f i = nabla (f i) := by
  rfl

/-- Pointwise evaluation of `InvolutionLattice.inv` on an indexed product of involutive Stone
algebras. -/
@[simp]
theorem pi_inv_apply {ι : Type*} {π : ι → Type*}
    [∀ i, InvolutiveStoneAlgebra (π i)] (f : ∀ i, π i) (i : ι) :
    InvolutionLattice.inv f i = InvolutionLattice.inv (f i) := by
  rfl

/-- Pointwise `InvolutiveStoneAlgebra` structure on a binary product `L₁ × L₂`. -/
instance instProd {L₁ L₂ : Type*} [InvolutiveStoneAlgebra L₁] [InvolutiveStoneAlgebra L₂] :
    InvolutiveStoneAlgebra (L₁ × L₂) where
  __ := (inferInstance : DistribLattice (L₁ × L₂))
  __ := (inferInstance : BoundedOrder (L₁ × L₂))
  inv p := (InvolutionLattice.inv p.1, InvolutionLattice.inv p.2)
  inv_antitone _ _ h := ⟨InvolutionLattice.inv_antitone h.1, InvolutionLattice.inv_antitone h.2⟩
  inv_inv p := Prod.ext (InvolutionLattice.inv_inv p.1) (InvolutionLattice.inv_inv p.2)
  nabla p := (nabla p.1, nabla p.2)
  nabla_bot := Prod.ext nabla_bot nabla_bot
  inf_nabla_self p := Prod.ext (inf_nabla_self p.1) (inf_nabla_self p.2)
  nabla_inf p q := Prod.ext (nabla_inf p.1 q.1) (nabla_inf p.2 q.2)
  inv_nabla_inf_nabla p := Prod.ext (inv_nabla_inf_nabla p.1) (inv_nabla_inf_nabla p.2)

/-- First projection of `nabla` on a product `L₁ × L₂`. -/
@[simp]
theorem prod_nabla_fst {L₁ L₂ : Type*} [InvolutiveStoneAlgebra L₁] [InvolutiveStoneAlgebra L₂]
    (p : L₁ × L₂) : (nabla p).1 = nabla p.1 := by
  rfl

/-- Second projection of `nabla` on a product `L₁ × L₂`. -/
@[simp]
theorem prod_nabla_snd {L₁ L₂ : Type*} [InvolutiveStoneAlgebra L₁] [InvolutiveStoneAlgebra L₂]
    (p : L₁ × L₂) : (nabla p).2 = nabla p.2 := by
  rfl

/-- First projection of `InvolutionLattice.inv` on a product of involutive Stone algebras. -/
@[simp]
theorem prod_inv_fst {L₁ L₂ : Type*} [InvolutiveStoneAlgebra L₁] [InvolutiveStoneAlgebra L₂]
    (p : L₁ × L₂) : (InvolutionLattice.inv p).1 = InvolutionLattice.inv p.1 := by
  rfl

/-- Second projection of `InvolutionLattice.inv` on a product of involutive Stone algebras. -/
@[simp]
theorem prod_inv_snd {L₁ L₂ : Type*} [InvolutiveStoneAlgebra L₁] [InvolutiveStoneAlgebra L₂]
    (p : L₁ × L₂) : (InvolutionLattice.inv p).2 = InvolutionLattice.inv p.2 := by
  rfl

end InvolutiveStoneAlgebra

/-! ### Section 3: Homomorphisms -/

/-- A homomorphism of involutive Stone algebras is a bounded lattice homomorphism preserving
`InvolutionLattice.inv` and `InvolutiveStoneAlgebra.nabla`. -/
structure InvolutiveStoneHom (A B : Type*) [InvolutiveStoneAlgebra A]
    [InvolutiveStoneAlgebra B] extends BoundedLatticeHom A B where
  /-- Preservation of De Morgan involution. -/
  map_inv' : ∀ a : A, toFun (InvolutionLattice.inv a) = InvolutionLattice.inv (toFun a)
  /-- Preservation of the Stone possibility operator `∇`. -/
  map_nabla' : ∀ a : A,
    toFun (InvolutiveStoneAlgebra.nabla a) = InvolutiveStoneAlgebra.nabla (toFun a)

namespace InvolutiveStoneHom

section

variable {A B C : Type*} [InvolutiveStoneAlgebra A] [InvolutiveStoneAlgebra B]
  [InvolutiveStoneAlgebra C]

instance instFunLike : FunLike (InvolutiveStoneHom A B) A B where
  coe f := f.toFun
  coe_injective f g h := by
    cases f; cases g
    congr
    exact DFunLike.coe_injective h

instance instBoundedLatticeHomClass :
    BoundedLatticeHomClass (InvolutiveStoneHom A B) A B where
  map_sup f := f.map_sup'
  map_inf f := f.map_inf'
  map_top f := f.map_top'
  map_bot f := f.map_bot'

/-- Extensionality for involutive Stone algebra homomorphisms. -/
@[ext]
theorem ext {f g : InvolutiveStoneHom A B} (h : ∀ a, f a = g a) : f = g :=
  DFunLike.ext f g h

/-- `InvolutiveStoneHom` preserves De Morgan involution. -/
@[simp]
theorem map_inv (f : InvolutiveStoneHom A B) (a : A) :
    f (InvolutionLattice.inv a) = InvolutionLattice.inv (f a) :=
  f.map_inv' a

/-- `InvolutiveStoneHom` preserves `nabla`. -/
@[simp]
theorem map_nabla (f : InvolutiveStoneHom A B) (a : A) :
    f (InvolutiveStoneAlgebra.nabla a) = InvolutiveStoneAlgebra.nabla (f a) :=
  f.map_nabla' a

end

/-- Identity homomorphism of an involutive Stone algebra. -/
def id (A : Type*) [InvolutiveStoneAlgebra A] : InvolutiveStoneHom A A where
  toBoundedLatticeHom := BoundedLatticeHom.id A
  map_inv' _ := rfl
  map_nabla' _ := rfl

section

variable {A B C : Type*} [InvolutiveStoneAlgebra A] [InvolutiveStoneAlgebra B]
  [InvolutiveStoneAlgebra C]

/-- Evaluating `InvolutiveStoneHom.id` returns the argument. -/
@[simp]
theorem id_apply (a : A) : id A a = a := by
  rfl

/-- Composition of involutive Stone algebra homomorphisms. -/
def comp (g : InvolutiveStoneHom B C) (f : InvolutiveStoneHom A B) :
    InvolutiveStoneHom A C where
  toBoundedLatticeHom := g.toBoundedLatticeHom.comp f.toBoundedLatticeHom
  map_inv' a := by
    change g (f (InvolutionLattice.inv a)) = InvolutionLattice.inv (g (f a))
    rw [f.map_inv, g.map_inv]
  map_nabla' a := by
    change g (f (InvolutiveStoneAlgebra.nabla a)) = InvolutiveStoneAlgebra.nabla (g (f a))
    rw [f.map_nabla, g.map_nabla]

/-- Evaluating a composition of involutive Stone homomorphisms. -/
@[simp]
theorem comp_apply (g : InvolutiveStoneHom B C) (f : InvolutiveStoneHom A B) (a : A) :
    g.comp f a = g (f a) := by
  rfl

end

end InvolutiveStoneHom

/-- A homomorphism of perfect paradefinite algebras is a bounded lattice homomorphism preserving
`InvolutionLattice.inv` and `PerfectParadefiniteAlgebra.cons`. -/
structure PerfectParadefiniteHom (A B : Type*) [PerfectParadefiniteAlgebra A]
    [PerfectParadefiniteAlgebra B] extends BoundedLatticeHom A B where
  /-- Preservation of De Morgan involution. -/
  map_inv' : ∀ a : A, toFun (InvolutionLattice.inv a) = InvolutionLattice.inv (toFun a)
  /-- Preservation of the consistency operator `∘`. -/
  map_cons' : ∀ a : A,
    toFun (PerfectParadefiniteAlgebra.cons a) = PerfectParadefiniteAlgebra.cons (toFun a)

namespace PerfectParadefiniteHom

section

variable {A B C : Type*} [PerfectParadefiniteAlgebra A] [PerfectParadefiniteAlgebra B]
  [PerfectParadefiniteAlgebra C]

instance instFunLike : FunLike (PerfectParadefiniteHom A B) A B where
  coe f := f.toFun
  coe_injective f g h := by
    cases f; cases g
    congr
    exact DFunLike.coe_injective h

instance instBoundedLatticeHomClass :
    BoundedLatticeHomClass (PerfectParadefiniteHom A B) A B where
  map_sup f := f.map_sup'
  map_inf f := f.map_inf'
  map_top f := f.map_top'
  map_bot f := f.map_bot'

/-- Extensionality for perfect paradefinite algebra homomorphisms. -/
@[ext]
theorem ext {f g : PerfectParadefiniteHom A B} (h : ∀ a, f a = g a) : f = g :=
  DFunLike.ext f g h

/-- `PerfectParadefiniteHom` preserves De Morgan involution. -/
@[simp]
theorem map_inv (f : PerfectParadefiniteHom A B) (a : A) :
    f (InvolutionLattice.inv a) = InvolutionLattice.inv (f a) :=
  f.map_inv' a

/-- `PerfectParadefiniteHom` preserves `cons`. -/
@[simp]
theorem map_cons (f : PerfectParadefiniteHom A B) (a : A) :
    f (PerfectParadefiniteAlgebra.cons a) = PerfectParadefiniteAlgebra.cons (f a) :=
  f.map_cons' a

/-- `PerfectParadefiniteHom` preserves `delta`. -/
@[simp]
theorem map_delta (f : PerfectParadefiniteHom A B) (a : A) :
    f (PerfectParadefiniteAlgebra.delta a) = PerfectParadefiniteAlgebra.delta (f a) := by
  rw [PerfectParadefiniteAlgebra.delta_def, PerfectParadefiniteAlgebra.delta_def,
    map_inf, map_cons]

/-- `PerfectParadefiniteHom` preserves `nablaOfCons`. -/
@[simp]
theorem map_nablaOfCons (f : PerfectParadefiniteHom A B) (a : A) :
    f (PerfectParadefiniteAlgebra.nablaOfCons a) =
      PerfectParadefiniteAlgebra.nablaOfCons (f a) := by
  rw [PerfectParadefiniteAlgebra.nablaOfCons_def, PerfectParadefiniteAlgebra.nablaOfCons_def,
    map_sup, map_inv, map_cons]

end

/-- Identity homomorphism of a perfect paradefinite algebra. -/
def id (A : Type*) [PerfectParadefiniteAlgebra A] : PerfectParadefiniteHom A A where
  toBoundedLatticeHom := BoundedLatticeHom.id A
  map_inv' _ := rfl
  map_cons' _ := rfl

section

variable {A B C : Type*} [PerfectParadefiniteAlgebra A] [PerfectParadefiniteAlgebra B]
  [PerfectParadefiniteAlgebra C]

/-- Evaluating `PerfectParadefiniteHom.id` returns the argument. -/
@[simp]
theorem id_apply (a : A) : id A a = a := by
  rfl

/-- Composition of perfect paradefinite algebra homomorphisms. -/
def comp (g : PerfectParadefiniteHom B C) (f : PerfectParadefiniteHom A B) :
    PerfectParadefiniteHom A C where
  toBoundedLatticeHom := g.toBoundedLatticeHom.comp f.toBoundedLatticeHom
  map_inv' a := by
    change g (f (InvolutionLattice.inv a)) = InvolutionLattice.inv (g (f a))
    rw [f.map_inv, g.map_inv]
  map_cons' a := by
    change g (f (PerfectParadefiniteAlgebra.cons a)) =
      PerfectParadefiniteAlgebra.cons (g (f a))
    rw [f.map_cons, g.map_cons]

/-- Evaluating a composition of perfect paradefinite homomorphisms. -/
@[simp]
theorem comp_apply (g : PerfectParadefiniteHom B C) (f : PerfectParadefiniteHom A B) (a : A) :
    g.comp f a = g (f a) := by
  rfl

/-- Tupling a family of homomorphisms into a product perfect paradefinite algebra. -/
def pi {ι : Type*} {π : ι → Type*} [∀ i, PerfectParadefiniteAlgebra (π i)]
    (f : ∀ i, PerfectParadefiniteHom A (π i)) : PerfectParadefiniteHom A (∀ i, π i) where
  toFun a i := f i a
  map_sup' a b := funext fun i ↦ map_sup (f i) a b
  map_inf' a b := funext fun i ↦ map_inf (f i) a b
  map_top' := funext fun i ↦ map_top (f i)
  map_bot' := funext fun i ↦ map_bot (f i)
  map_inv' a := funext fun i ↦ map_inv (f i) a
  map_cons' a := funext fun i ↦ map_cons (f i) a

/-- Evaluating `PerfectParadefiniteHom.pi` at an element and index. -/
@[simp]
theorem pi_apply {ι : Type*} {π : ι → Type*} [∀ i, PerfectParadefiniteAlgebra (π i)]
    (f : ∀ i, PerfectParadefiniteHom A (π i)) (a : A) (i : ι) :
    pi f a i = f i a := by
  rfl

end

end PerfectParadefiniteHom

end Order
