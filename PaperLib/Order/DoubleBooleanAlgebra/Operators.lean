module

public import PaperLib.Order.DoubleBooleanAlgebra.Basic
public import Mathlib.Order.BooleanAlgebra.Set

/-!
# Topological Double Boolean Algebras and Operators

This module develops interior and closure operators on double Boolean algebras
(`DoubleBooleanOperators`), their dual operators `dualI` and `dualC`, topological double Boolean
algebras (`IsTopologicalDBA`), operator-preserving homomorphisms and isomorphisms
(`DoubleBooleanOpHom` and `DoubleBooleanOpIso`), and concrete canonical constructions and
separation witnesses.

All operator structures are kept as non-conflicting mixins over `[DoubleBooleanAlgebra D]`,
orthogonal to `[IsPure D]` and `[IsContextual D]`, and concrete operator constructors are provided
as `@[instance_reducible] def`s rather than global instances to avoid typeclass diamonds.

## Main declarations

- `Order.DoubleBooleanAlgebra.DoubleBooleanOperators`,
  `Order.DoubleBooleanAlgebra.DoubleBooleanOperators.ext`: interior (`opI`) and closure (`opC`)
  operators on a double Boolean algebra with derived idempotence and boundary identities.
- `Order.DoubleBooleanAlgebra.dualI`, `Order.DoubleBooleanAlgebra.dualC`: dual operators
  $\mathbf{I}^d(x) := \neg \mathbf{I}(\neg x)$ and
  $\mathbf{C}^d(x) := \lrcorner \mathbf{C}(\lrcorner x)$, with monotonicity, involution, and
  De Morgan calculus.
- `Order.DoubleBooleanAlgebra.IsTopologicalDBA`: topological interior and closure axioms and their
  dual counterparts (`dualI_dualI`, `dualC_dualC`, `inf_self_dbaLE_dualI`, `dualC_dbaLE_sup_self`).
- `Order.DoubleBooleanAlgebra.DoubleBooleanOpHom`,
  `Order.DoubleBooleanAlgebra.DoubleBooleanOpIso`: homomorphisms and isomorphisms of double
  Boolean algebras with operators.
- `Order.DoubleBooleanAlgebra.trivialProjectionOperators`,
  `Order.DoubleBooleanAlgebra.booleanAlgebraOperators`,
  `Order.DoubleBooleanAlgebra.indiscreteSetOperators`: canonical operator constructions together
  with non-trivial topological, non-identity, pure, non-Boolean, non-pure, and non-topological
  separation witnesses.
-/

public section

namespace Order

namespace DoubleBooleanAlgebra

open scoped DoubleBooleanAlgebra

/-! ### Operators on double Boolean algebras -/

/-- Interior and closure operators $(\mathbf{I}, \mathbf{C})$ on a double Boolean algebra `D`.
Implemented as a mixin class over `[DoubleBooleanAlgebra D]` to avoid typeclass diamonds. -/
class DoubleBooleanOperators (D : Type*) [DoubleBooleanAlgebra D] where
  /-- Interior-like operator $\mathbf{I} : D \to D$. -/
  opI : D → D
  /-- Closure-like operator $\mathbf{C} : D \to D$. -/
  opC : D → D
  /-- Monotonicity of $\mathbf{I}$ with respect to `⊑`. -/
  opI_mono : ∀ ⦃x y : D⦄, x ⊑ y → opI x ⊑ opI y
  /-- Monotonicity of $\mathbf{C}$ with respect to `⊑`. -/
  opC_mono : ∀ ⦃x y : D⦄, x ⊑ y → opC x ⊑ opC y
  /-- Axiom (1a): $\mathbf{I}(x \sqcap y) = \mathbf{I}(x) \sqcap \mathbf{I}(y)$. -/
  opI_inf : ∀ x y : D, opI (x ⊓ y) = opI x ⊓ opI y
  /-- Axiom (1b): $\mathbf{C}(x \sqcup y) = \mathbf{C}(x) \sqcup \mathbf{C}(y)$. -/
  opC_sup : ∀ x y : D, opC (x ⊔ y) = opC x ⊔ opC y
  /-- Axiom (2a): $\mathbf{I}(\neg\bot) = \neg\bot$. -/
  opI_neg_bot : opI (neg (⊥ : D)) = neg (⊥ : D)
  /-- Axiom (2b): $\mathbf{C}(\lrcorner\top) = \lrcorner\top$. -/
  opC_opp_top : opC (opp (⊤ : D)) = opp (⊤ : D)
  /-- Axiom (3a): $\mathbf{I}(x \sqcap x) = \mathbf{I}(x)$. -/
  opI_inf_self : ∀ x : D, opI (x ⊓ x) = opI x
  /-- Axiom (3b): $\mathbf{C}(x \sqcup x) = \mathbf{C}(x)$. -/
  opC_sup_self : ∀ x : D, opC (x ⊔ x) = opC x

export DoubleBooleanOperators (opI opC opI_mono opC_mono opI_inf opC_sup opI_neg_bot opC_opp_top
  opI_inf_self opC_sup_self)

attribute [grind =] opI_neg_bot opC_opp_top
attribute [simp, grind =] opI_inf_self opC_sup_self

/-- Two `DoubleBooleanOperators` structures on the same `DoubleBooleanAlgebra` coincide when
their operations `opI` and `opC` agree pointwise. -/
@[ext] theorem DoubleBooleanOperators.ext {D : Type*} [DoubleBooleanAlgebra D] :
    ∀ {A B : DoubleBooleanOperators D},
      (∀ x : D, @opI D _ A x = @opI D _ B x) →
      (∀ x : D, @opC D _ A x = @opC D _ B x) → A = B
  | ⟨i₁, c₁, _, _, _, _, _, _, _, _⟩, ⟨i₂, c₂, _, _, _, _, _, _, _, _⟩, hi, hc => by
    have h1 : i₁ = i₂ := funext hi
    have h2 : c₁ = c₂ := funext hc
    subst h1 h2
    rfl

section OperatorsCalculus

variable {D : Type*} [DoubleBooleanAlgebra D] [DoubleBooleanOperators D]

/-- Values of $\mathbf{I}$ are meet-idempotent: $\mathbf{I}(x) \sqcap \mathbf{I}(x) =
\mathbf{I}(x)$. -/
@[simp, grind =] theorem opI_idem_inf (x : D) : opI x ⊓ opI x = opI x := by
  rw [← opI_inf x x, opI_inf_self]

/-- Values of $\mathbf{C}$ are join-idempotent: $\mathbf{C}(x) \sqcup \mathbf{C}(x) =
\mathbf{C}(x)$. -/
@[simp, grind =] theorem opC_idem_sup (x : D) : opC x ⊔ opC x = opC x := by
  rw [← opC_sup x x, opC_sup_self]

/-- Action of $\mathbf{I}$ on $\top$: $\mathbf{I}(\top) = \neg\bot$. -/
@[simp, grind =] theorem opI_top : opI (⊤ : D) = neg ⊥ := by
  calc opI (⊤ : D) = opI (⊤ ⊓ ⊤) := (opI_inf_self ⊤).symm
    _ = opI (neg ⊥) := by rw [neg_bot]
    _ = neg ⊥ := opI_neg_bot

/-- Action of $\mathbf{C}$ on $\bot$: $\mathbf{C}(\bot) = \lrcorner\top$. -/
@[simp, grind =] theorem opC_bot : opC (⊥ : D) = opp ⊤ := by
  calc opC (⊥ : D) = opC (⊥ ⊔ ⊥) := (opC_sup_self ⊥).symm
    _ = opC (opp ⊤) := by rw [opp_top]
    _ = opp ⊤ := opC_opp_top

/-- Action of $\mathbf{I}$ on $\top \sqcap \top$:
$\mathbf{I}(\top \sqcap \top) = \top \sqcap \top$. -/
@[grind =] theorem opI_top_inf_top : opI ((⊤ : D) ⊓ ⊤) = ⊤ ⊓ ⊤ := by
  rw [opI_inf_self, opI_top, neg_bot]

/-- Action of $\mathbf{C}$ on $\bot \sqcup \bot$:
$\mathbf{C}(\bot \sqcup \bot) = \bot \sqcup \bot$. -/
@[grind =] theorem opC_bot_sup_bot : opC ((⊥ : D) ⊔ ⊥) = ⊥ ⊔ ⊥ := by
  rw [opC_sup_self, opC_bot, opp_top]

/-! ### Dual operators $\mathbf{I}^d$ and $\mathbf{C}^d$ -/

/-- The dual interior operator $\mathbf{I}^d(x) := \neg\mathbf{I}(\neg x)$. -/
@[expose] def dualI (x : D) : D := neg (opI (neg x))

/-- Unfolding lemma for `dualI`. -/
theorem dualI_def (x : D) : dualI x = neg (opI (neg x)) := rfl

/-- The dual closure operator $\mathbf{C}^d(x) := \lrcorner\mathbf{C}(\lrcorner x)$. -/
@[expose] def dualC (x : D) : D := opp (opC (opp x))

/-- Unfolding lemma for `dualC`. -/
theorem dualC_def (x : D) : dualC x = opp (opC (opp x)) := rfl

/-- Values of $\mathbf{I}^d$ are meet-idempotent:
$\mathbf{I}^d(x) \sqcap \mathbf{I}^d(x) = \mathbf{I}^d(x)$. -/
@[simp, grind =] theorem dualI_idem_inf (x : D) : dualI x ⊓ dualI x = dualI x := by
  rw [dualI_def, neg_inf_neg_self]

/-- Values of $\mathbf{C}^d$ are join-idempotent:
$\mathbf{C}^d(x) \sqcup \mathbf{C}^d(x) = \mathbf{C}^d(x)$. -/
@[simp, grind =] theorem dualC_idem_sup (x : D) : dualC x ⊔ dualC x = dualC x := by
  rw [dualC_def, opp_sup_opp_self]

/-- Intertwining of $\mathbf{I}$ and $\neg$: $\mathbf{I}(\neg x) = \neg\mathbf{I}^d(x)$. -/
theorem opI_neg (x : D) : opI (neg x) = neg (dualI x) := by
  rw [dualI_def, neg_neg_eq_inf_self, opI_idem_inf]

/-- Intertwining of $\mathbf{I}^d$ and $\neg$: $\mathbf{I}^d(\neg x) = \neg\mathbf{I}(x)$. -/
theorem dualI_neg (x : D) : dualI (neg x) = neg (opI x) := by
  rw [dualI_def, neg_neg_eq_inf_self, opI_inf_self]

/-- Recovering $\mathbf{I}$ from $\mathbf{I}^d$: $\neg\mathbf{I}^d(\neg x) = \mathbf{I}(x)$. -/
theorem neg_dualI_neg (x : D) : neg (dualI (neg x)) = opI x := by
  rw [dualI_neg, neg_neg_eq_inf_self, opI_idem_inf]

/-- Intertwining of $\mathbf{C}$ and $\lrcorner$:
$\mathbf{C}(\lrcorner x) = \lrcorner\mathbf{C}^d(x)$. -/
theorem opC_opp (x : D) : opC (opp x) = opp (dualC x) := by
  rw [dualC_def, opp_opp_eq_sup_self, opC_idem_sup]

/-- Intertwining of $\mathbf{C}^d$ and $\lrcorner$:
$\mathbf{C}^d(\lrcorner x) = \lrcorner\mathbf{C}(x)$. -/
theorem dualC_opp (x : D) : dualC (opp x) = opp (opC x) := by
  rw [dualC_def, opp_opp_eq_sup_self, opC_sup_self]

/-- Recovering $\mathbf{C}$ from $\mathbf{C}^d$:
$\lrcorner\mathbf{C}^d(\lrcorner x) = \mathbf{C}(x)$. -/
theorem opp_dualC_opp (x : D) : opp (dualC (opp x)) = opC x := by
  rw [dualC_opp, opp_opp_eq_sup_self, opC_idem_sup]

/-- Monotonicity of $\mathbf{I}^d$ with respect to `⊑`. -/
theorem dualI_mono : ∀ ⦃x y : D⦄, x ⊑ y → dualI x ⊑ dualI y := by
  intro x y hxy
  have hneg : neg y ⊑ neg x := ((dbaLE_iff_neg_and_opp x y).mp hxy).1
  have hop : opI (neg y) ⊑ opI (neg x) := opI_mono hneg
  rw [dualI_def, dualI_def]
  exact ((dbaLE_iff_neg_and_opp (opI (neg y)) (opI (neg x))).mp hop).1

/-- Monotonicity of $\mathbf{C}^d$ with respect to `⊑`. -/
theorem dualC_mono : ∀ ⦃x y : D⦄, x ⊑ y → dualC x ⊑ dualC y := by
  intro x y hxy
  have hopp : opp y ⊑ opp x := ((dbaLE_iff_neg_and_opp x y).mp hxy).2
  have hop : opC (opp y) ⊑ opC (opp x) := opC_mono hopp
  rw [dualC_def, dualC_def]
  exact ((dbaLE_iff_neg_and_opp (opC (opp y)) (opC (opp x))).mp hop).2

/-- $\mathbf{I}^d$ respects the meet-projection: $\mathbf{I}^d(x \sqcap x) = \mathbf{I}^d(x)$. -/
@[simp, grind =] theorem dualI_inf_self (x : D) : dualI (x ⊓ x) = dualI x := by
  rw [dualI_def, neg_inf_self, dualI_def]

/-- $\mathbf{C}^d$ respects the join-projection: $\mathbf{C}^d(x \sqcup x) = \mathbf{C}^d(x)$. -/
@[simp, grind =] theorem dualC_sup_self (x : D) : dualC (x ⊔ x) = dualC x := by
  rw [dualC_def, opp_sup_self, dualC_def]

/-- $\mathbf{I}^d$ distributes over derived Boolean join `bSup`. -/
theorem dualI_bSup (x y : D) : dualI (bSup x y) = bSup (dualI x) (dualI y) := by
  rw [dualI_def, neg_bSup, opI_inf, bSup_def, ← opI_neg, ← opI_neg]

/-- $\mathbf{C}^d$ distributes over derived Boolean meet `bInf`. -/
theorem dualC_bInf (x y : D) : dualC (bInf x y) = bInf (dualC x) (dualC y) := by
  rw [dualC_def, opp_bInf, opC_sup, bInf_def, ← opC_opp, ← opC_opp]

/-- $\mathbf{I}^d$ fixes $\bot$: $\mathbf{I}^d(\bot) = \bot$. -/
@[simp, grind =] theorem dualI_bot : dualI (⊥ : D) = ⊥ := by
  rw [dualI_def, opI_neg_bot, neg_neg_eq_inf_self, inf_bot]

/-- $\mathbf{C}^d$ fixes $\top$: $\mathbf{C}^d(\top) = \top$. -/
@[simp, grind =] theorem dualC_top : dualC (⊤ : D) = ⊤ := by
  rw [dualC_def, opC_opp_top, opp_opp_eq_sup_self, sup_top]

end OperatorsCalculus

/-! ### Topological double Boolean algebras -/

/-- A double Boolean algebra with operators is **topological** if $\mathbf{I}$ is a contractive
idempotent interior operator ($\mathbf{I}(x) \sqsubseteq x$, $\mathbf{I}(\mathbf{I}(x)) =
\mathbf{I}(x)$) and $\mathbf{C}$ is an extensive idempotent closure operator
($x \sqsubseteq \mathbf{C}(x)$, $\mathbf{C}(\mathbf{C}(x)) = \mathbf{C}(x)$). -/
class IsTopologicalDBA (D : Type*) [DoubleBooleanAlgebra D] [DoubleBooleanOperators D] :
    Prop where
  /-- Contraction axiom (4a): $\mathbf{I}(x) \sqsubseteq x$. -/
  opI_dbaLE : ∀ x : D, opI x ⊑ x
  /-- Extensivity axiom (4b): $x \sqsubseteq \mathbf{C}(x)$. -/
  dbaLE_opC : ∀ x : D, x ⊑ opC x
  /-- Idempotence axiom (5a): $\mathbf{I}(\mathbf{I}(x)) = \mathbf{I}(x)$. -/
  opI_opI : ∀ x : D, opI (opI x) = opI x
  /-- Idempotence axiom (5b): $\mathbf{C}(\mathbf{C}(x)) = \mathbf{C}(x)$. -/
  opC_opC : ∀ x : D, opC (opC x) = opC x

export IsTopologicalDBA (opI_dbaLE dbaLE_opC opI_opI opC_opC)

attribute [simp, grind =] opI_opI opC_opC

section Topological

variable {D : Type*} [DoubleBooleanAlgebra D] [DoubleBooleanOperators D] [IsTopologicalDBA D]

/-- Idempotence of the dual interior operator: $\mathbf{I}^d(\mathbf{I}^d(x)) =
\mathbf{I}^d(x)$. -/
@[simp, grind =] theorem dualI_dualI (x : D) : dualI (dualI x) = dualI x := by
  rw [dualI_def, ← opI_neg, opI_opI, dualI_def]

/-- Idempotence of the dual closure operator: $\mathbf{C}^d(\mathbf{C}^d(x)) =
\mathbf{C}^d(x)$. -/
@[simp, grind =] theorem dualC_dualC (x : D) : dualC (dualC x) = dualC x := by
  rw [dualC_def, ← opC_opp, opC_opC, dualC_def]

/-- Dual extensivity on meet-parts: $x \sqcap x \sqsubseteq \mathbf{I}^d(x)$. -/
theorem inf_self_dbaLE_dualI (x : D) : x ⊓ x ⊑ dualI x := by
  have h : opI (neg x) ⊑ neg x := opI_dbaLE (neg x)
  rw [← neg_neg_eq_inf_self x, dualI_def]
  exact ((dbaLE_iff_neg_and_opp _ _).mp h).1

/-- Dual contraction on join-parts: $\mathbf{C}^d(x) \sqsubseteq x \sqcup x$. -/
theorem dualC_dbaLE_sup_self (x : D) : dualC x ⊑ x ⊔ x := by
  have h : opp x ⊑ opC (opp x) := dbaLE_opC (opp x)
  rw [← opp_opp_eq_sup_self x, dualC_def]
  exact ((dbaLE_iff_neg_and_opp _ _).mp h).2

/-- $\mathbf{I}(x)$ lies below the meet-projection $x \sqcap x$. -/
theorem opI_dbaLE_inf_self (x : D) : opI x ⊑ x ⊓ x := by
  rw [← opI_inf_self x]
  exact opI_dbaLE (x ⊓ x)

/-- The join-projection $x \sqcup x$ lies below $\mathbf{C}(x)$. -/
theorem sup_self_dbaLE_opC (x : D) : x ⊔ x ⊑ opC x := by
  rw [← opC_sup_self x]
  exact dbaLE_opC (x ⊔ x)

/-- Comparison between $\mathbf{I}(x)$ and $\mathbf{I}^d(x)$:
$\mathbf{I}(x) \sqsubseteq \mathbf{I}^d(x)$. -/
theorem opI_dbaLE_dualI (x : D) : opI x ⊑ dualI x :=
  dbaLE_trans (opI_dbaLE_inf_self x) (inf_self_dbaLE_dualI x)

/-- Comparison between $\mathbf{C}^d(x)$ and $\mathbf{C}(x)$:
$\mathbf{C}^d(x) \sqsubseteq \mathbf{C}(x)$. -/
theorem dualC_dbaLE_opC (x : D) : dualC x ⊑ opC x :=
  dbaLE_trans (dualC_dbaLE_sup_self x) (sup_self_dbaLE_opC x)

/-- In a topological DBA, $\mathbf{I}(\bot) = \bot$. -/
@[simp, grind =] theorem opI_bot : opI (⊥ : D) = ⊥ := by
  have h := (opI_dbaLE (⊥ : D)).1
  rw [inf_bot, opI_idem_inf] at h
  exact h.symm

/-- In a topological DBA, $\mathbf{C}(\top) = \top$. -/
@[simp, grind =] theorem opC_top : opC (⊤ : D) = ⊤ := by
  have h := (dbaLE_opC (⊤ : D)).2
  rw [top_sup, opC_idem_sup] at h
  exact h.symm

/-- In a topological DBA, $\mathbf{I}^d(\top) = \neg\bot$. -/
theorem dualI_top : dualI (⊤ : D) = neg ⊥ := by
  rw [dualI_def, neg_top, opI_bot]

/-- In a topological DBA, $\mathbf{C}^d(\bot) = \lrcorner\top$. -/
theorem dualC_bot : dualC (⊥ : D) = opp ⊤ := by
  rw [dualC_def, opp_bot, opC_top]

/-- In a topological DBA, $\mathbf{I}^d(\top) = \top \sqcap \top$. -/
@[simp, grind =] theorem dualI_top_eq_top_inf_top : dualI (⊤ : D) = ⊤ ⊓ ⊤ := by
  rw [dualI_top, neg_bot]

/-- In a topological DBA, $\mathbf{C}^d(\bot) = \bot \sqcup \bot$. -/
@[simp, grind =] theorem dualC_bot_eq_bot_sup_bot : dualC (⊥ : D) = ⊥ ⊔ ⊥ := by
  rw [dualC_bot, opp_top]

/-- For meet-idempotent elements in a topological DBA, $x \sqsubseteq \mathbf{I}^d(x)$. -/
theorem dbaLE_dualI_of_inf_self {x : D} (hx : x ⊓ x = x) : x ⊑ dualI x := by
  simpa only [hx] using inf_self_dbaLE_dualI x

/-- For join-idempotent elements in a topological DBA, $\mathbf{C}^d(x) \sqsubseteq x$. -/
theorem dualC_dbaLE_of_sup_self {x : D} (hx : x ⊔ x = x) : dualC x ⊑ x := by
  simpa only [hx] using dualC_dbaLE_sup_self x

/-- In a pure topological DBA, every element satisfies $x \sqsubseteq \mathbf{I}^d(x)$ or
$\mathbf{C}^d(x) \sqsubseteq x$. -/
theorem dbaLE_dualI_or_dualC_dbaLE [IsPure D] (x : D) : x ⊑ dualI x ∨ dualC x ⊑ x :=
  (IsPure.inf_self_or_sup_self x).imp dbaLE_dualI_of_inf_self dualC_dbaLE_of_sup_self

end Topological

/-! ### Homomorphisms and isomorphisms of DBAs with operators -/

/-- A homomorphism of double Boolean algebras with operators preserving `opI` and `opC`
in addition to the six DBA primitives. -/
structure DoubleBooleanOpHom (D M : Type*) [DoubleBooleanAlgebra D] [DoubleBooleanOperators D]
    [DoubleBooleanAlgebra M] [DoubleBooleanOperators M] extends DoubleBooleanHom D M where
  /-- Preservation of $\mathbf{I}$. -/
  map_opI' : ∀ x : D, toFun (opI x) = opI (toFun x)
  /-- Preservation of $\mathbf{C}$. -/
  map_opC' : ∀ x : D, toFun (opC x) = opC (toFun x)

namespace DoubleBooleanOpHom

section Basic

variable {D M N : Type*} [DoubleBooleanAlgebra D] [DoubleBooleanOperators D]
  [DoubleBooleanAlgebra M] [DoubleBooleanOperators M]
  [DoubleBooleanAlgebra N] [DoubleBooleanOperators N]

/-- `FunLike` instance coercing `DoubleBooleanOpHom D M` to `D → M`. -/
instance instFunLike : FunLike (DoubleBooleanOpHom D M) D M where
  coe f := f.toFun
  coe_injective f g h := by
    cases f
    cases g
    congr
    exact DFunLike.coe_injective h

/-- Coercion to `DoubleBooleanHom D M` is injective. -/
theorem toDoubleBooleanHom_injective :
    Function.Injective (toDoubleBooleanHom : DoubleBooleanOpHom D M → DoubleBooleanHom D M) := by
  rintro ⟨f, _, _⟩ ⟨g, _, _⟩ rfl
  rfl

@[simp, grind =] theorem coe_toDoubleBooleanHom (f : DoubleBooleanOpHom D M) :
    (f.toDoubleBooleanHom : D → M) = f := rfl

@[simp, grind =] theorem toDoubleBooleanHom_apply (f : DoubleBooleanOpHom D M) (x : D) :
    f.toDoubleBooleanHom x = f x := rfl

@[simp, grind =] theorem toFun_eq_coe (f : DoubleBooleanOpHom D M) : f.toFun = f := rfl

@[simp, grind =] theorem coe_mk (f : DoubleBooleanHom D M) (hi hc) (x : D) :
    (⟨f, hi, hc⟩ : DoubleBooleanOpHom D M) x = f x := rfl

/-- Two operator-preserving DBA homomorphisms are equal iff they agree pointwise. -/
@[ext] theorem ext {f g : DoubleBooleanOpHom D M} (h : ∀ x : D, f x = g x) : f = g :=
  DFunLike.ext f g h

@[simp, grind =] theorem map_inf (f : DoubleBooleanOpHom D M) (x y : D) :
    f (x ⊓ y) = f x ⊓ f y := f.toDoubleBooleanHom.map_inf x y

@[simp, grind =] theorem map_sup (f : DoubleBooleanOpHom D M) (x y : D) :
    f (x ⊔ y) = f x ⊔ f y := f.toDoubleBooleanHom.map_sup x y

@[simp, grind =] theorem map_neg (f : DoubleBooleanOpHom D M) (x : D) :
    f (neg x) = neg (f x) := f.toDoubleBooleanHom.map_neg x

@[simp, grind =] theorem map_opp (f : DoubleBooleanOpHom D M) (x : D) :
    f (opp x) = opp (f x) := f.toDoubleBooleanHom.map_opp x

@[simp, grind =] theorem map_top (f : DoubleBooleanOpHom D M) : f ⊤ = ⊤ :=
  f.toDoubleBooleanHom.map_top

@[simp, grind =] theorem map_bot (f : DoubleBooleanOpHom D M) : f ⊥ = ⊥ :=
  f.toDoubleBooleanHom.map_bot

@[simp, grind =] theorem map_bSup (f : DoubleBooleanOpHom D M) (x y : D) :
    f (bSup x y) = bSup (f x) (f y) := f.toDoubleBooleanHom.map_bSup x y

@[simp, grind =] theorem map_bInf (f : DoubleBooleanOpHom D M) (x y : D) :
    f (bInf x y) = bInf (f x) (f y) := f.toDoubleBooleanHom.map_bInf x y

@[simp, grind =] theorem map_opI (f : DoubleBooleanOpHom D M) (x : D) :
    f (opI x) = opI (f x) := f.map_opI' x

@[simp, grind =] theorem map_opC (f : DoubleBooleanOpHom D M) (x : D) :
    f (opC x) = opC (f x) := f.map_opC' x

@[simp, grind =] theorem map_dualI (f : DoubleBooleanOpHom D M) (x : D) :
    f (dualI x) = dualI (f x) := by
  rw [dualI_def, dualI_def, map_neg, map_opI, map_neg]

@[simp, grind =] theorem map_dualC (f : DoubleBooleanOpHom D M) (x : D) :
    f (dualC x) = dualC (f x) := by
  rw [dualC_def, dualC_def, map_opp, map_opC, map_opp]

/-- Every operator-preserving DBA homomorphism preserves Wille's quasi-order `⊑`. -/
theorem map_dbaLE (f : DoubleBooleanOpHom D M) {x y : D} (h : x ⊑ y) : f x ⊑ f y :=
  f.toDoubleBooleanHom.map_dbaLE h

variable (D) in
/-- The identity homomorphism of double Boolean algebras with operators. -/
@[expose] def id : DoubleBooleanOpHom D D where
  __ := DoubleBooleanHom.id D
  map_opI' _ := rfl
  map_opC' _ := rfl

@[simp, grind =] theorem id_apply (x : D) : id D x = x := rfl

/-- Composition of homomorphisms of double Boolean algebras with operators. -/
@[expose] def comp (g : DoubleBooleanOpHom M N) (f : DoubleBooleanOpHom D M) :
    DoubleBooleanOpHom D N where
  __ := g.toDoubleBooleanHom.comp f.toDoubleBooleanHom
  map_opI' x := by
    change g (f (opI x)) = opI (g (f x))
    rw [map_opI, map_opI]
  map_opC' x := by
    change g (f (opC x)) = opC (g (f x))
    rw [map_opC, map_opC]

@[simp, grind =] theorem comp_apply (g : DoubleBooleanOpHom M N) (f : DoubleBooleanOpHom D M)
    (x : D) : (g.comp f) x = g (f x) := rfl

end Basic

end DoubleBooleanOpHom

/-- An isomorphism of double Boolean algebras with operators. -/
structure DoubleBooleanOpIso (D M : Type*) [DoubleBooleanAlgebra D] [DoubleBooleanOperators D]
    [DoubleBooleanAlgebra M] [DoubleBooleanOperators M] extends DoubleBooleanIso D M where
  /-- Preservation of $\mathbf{I}$. -/
  map_opI' : ∀ x : D, toFun (opI x) = opI (toFun x)
  /-- Preservation of $\mathbf{C}$. -/
  map_opC' : ∀ x : D, toFun (opC x) = opC (toFun x)

namespace DoubleBooleanOpIso

section Basic

variable {D M N : Type*} [DoubleBooleanAlgebra D] [DoubleBooleanOperators D]
  [DoubleBooleanAlgebra M] [DoubleBooleanOperators M]
  [DoubleBooleanAlgebra N] [DoubleBooleanOperators N]

/-- `EquivLike` instance on `DoubleBooleanOpIso D M`. -/
instance instEquivLike : EquivLike (DoubleBooleanOpIso D M) D M where
  coe e := e.toFun
  inv e := e.invFun
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' := by
    rintro ⟨⟨⟨f₁, g₁, _, _⟩, _, _, _, _, _, _⟩, _, _⟩
      ⟨⟨⟨f₂, g₂, _, _⟩, _, _, _, _, _, _⟩, _, _⟩ h₁ h₂
    congr

/-- Coercion to `DoubleBooleanIso D M` is injective. -/
theorem toDoubleBooleanIso_injective :
    Function.Injective (toDoubleBooleanIso : DoubleBooleanOpIso D M → DoubleBooleanIso D M) := by
  rintro ⟨e₁, _, _⟩ ⟨e₂, _, _⟩ rfl
  rfl

@[simp, grind =] theorem coe_toDoubleBooleanIso (e : DoubleBooleanOpIso D M) :
    (e.toDoubleBooleanIso : D → M) = e := rfl

@[simp, grind =] theorem toDoubleBooleanIso_apply (e : DoubleBooleanOpIso D M) (x : D) :
    e.toDoubleBooleanIso x = e x := rfl

@[simp, grind =] theorem toEquiv_apply (e : DoubleBooleanOpIso D M) (x : D) :
    e.toEquiv x = e x := rfl

/-- Two operator-preserving DBA isomorphisms are equal iff they agree pointwise. -/
@[ext] theorem ext {e₁ e₂ : DoubleBooleanOpIso D M} (h : ∀ x : D, e₁ x = e₂ x) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

@[simp, grind =] theorem map_inf (e : DoubleBooleanOpIso D M) (x y : D) :
    e (x ⊓ y) = e x ⊓ e y := e.toDoubleBooleanIso.map_inf x y

@[simp, grind =] theorem map_sup (e : DoubleBooleanOpIso D M) (x y : D) :
    e (x ⊔ y) = e x ⊔ e y := e.toDoubleBooleanIso.map_sup x y

@[simp, grind =] theorem map_neg (e : DoubleBooleanOpIso D M) (x : D) :
    e (neg x) = neg (e x) := e.toDoubleBooleanIso.map_neg x

@[simp, grind =] theorem map_opp (e : DoubleBooleanOpIso D M) (x : D) :
    e (opp x) = opp (e x) := e.toDoubleBooleanIso.map_opp x

@[simp, grind =] theorem map_top (e : DoubleBooleanOpIso D M) : e ⊤ = ⊤ :=
  e.toDoubleBooleanIso.map_top

@[simp, grind =] theorem map_bot (e : DoubleBooleanOpIso D M) : e ⊥ = ⊥ :=
  e.toDoubleBooleanIso.map_bot

@[simp, grind =] theorem map_opI (e : DoubleBooleanOpIso D M) (x : D) :
    e (opI x) = opI (e x) := e.map_opI' x

@[simp, grind =] theorem map_opC (e : DoubleBooleanOpIso D M) (x : D) :
    e (opC x) = opC (e x) := e.map_opC' x

/-- Underlying `DoubleBooleanOpHom` of a `DoubleBooleanOpIso`. -/
@[expose] def toHom (e : DoubleBooleanOpIso D M) : DoubleBooleanOpHom D M where
  __ := e.toDoubleBooleanIso.toHom
  map_opI' := e.map_opI'
  map_opC' := e.map_opC'

@[simp, grind =] theorem toHom_apply (e : DoubleBooleanOpIso D M) (x : D) : e.toHom x = e x := rfl

@[simp, grind =] theorem map_dualI (e : DoubleBooleanOpIso D M) (x : D) :
    e (dualI x) = dualI (e x) := e.toHom.map_dualI x

@[simp, grind =] theorem map_dualC (e : DoubleBooleanOpIso D M) (x : D) :
    e (dualC x) = dualC (e x) := e.toHom.map_dualC x

variable (D) in
/-- The identity isomorphism of double Boolean algebras with operators. -/
@[expose] def refl : DoubleBooleanOpIso D D where
  __ := DoubleBooleanIso.refl D
  map_opI' _ := rfl
  map_opC' _ := rfl

@[simp, grind =] theorem refl_apply (x : D) : refl D x = x := rfl

/-- The inverse isomorphism of a `DoubleBooleanOpIso`. -/
@[expose] def symm (e : DoubleBooleanOpIso D M) : DoubleBooleanOpIso M D where
  __ := DoubleBooleanIso.symm e.toDoubleBooleanIso
  map_opI' x := EquivLike.injective e <| by
    have hr : ∀ m, e (e.invFun m) = m := e.right_inv
    change e (e.invFun (opI x)) = e (opI (e.invFun x))
    rw [map_opI, hr, hr]
  map_opC' x := EquivLike.injective e <| by
    have hr : ∀ m, e (e.invFun m) = m := e.right_inv
    change e (e.invFun (opC x)) = e (opC (e.invFun x))
    rw [map_opC, hr, hr]

@[simp, grind =] theorem symm_apply_apply (e : DoubleBooleanOpIso D M) (x : D) :
    symm e (e x) = x := e.left_inv x

@[simp, grind =] theorem apply_symm_apply (e : DoubleBooleanOpIso D M) (y : M) :
    e (symm e y) = y := e.right_inv y

@[simp, grind =] theorem symm_symm (e : DoubleBooleanOpIso D M) :
    symm (symm e) = e := rfl

/-- Composition of isomorphisms of double Boolean algebras with operators. -/
@[expose] def trans (e₁ : DoubleBooleanOpIso D M) (e₂ : DoubleBooleanOpIso M N) :
    DoubleBooleanOpIso D N where
  __ := DoubleBooleanIso.trans e₁.toDoubleBooleanIso e₂.toDoubleBooleanIso
  map_opI' x := by
    change e₂ (e₁ (opI x)) = opI (e₂ (e₁ x))
    rw [map_opI, map_opI]
  map_opC' x := by
    change e₂ (e₁ (opC x)) = opC (e₂ (e₁ x))
    rw [map_opC, map_opC]

@[simp, grind =] theorem trans_apply (e₁ : DoubleBooleanOpIso D M) (e₂ : DoubleBooleanOpIso M N)
    (x : D) : trans e₁ e₂ x = e₂ (e₁ x) := rfl

/-- Construct a `DoubleBooleanOpIso` from a bijective `DoubleBooleanOpHom`. -/
@[expose] noncomputable def ofBijective (f : DoubleBooleanOpHom D M) (hf : Function.Bijective f) :
    DoubleBooleanOpIso D M where
  __ := DoubleBooleanIso.ofBijective f.toDoubleBooleanHom hf
  map_opI' := f.map_opI
  map_opC' := f.map_opC

@[simp, grind =] theorem ofBijective_apply (f : DoubleBooleanOpHom D M)
    (hf : Function.Bijective f) (x : D) : ofBijective f hf x = f x := rfl

@[simp, grind =] theorem map_dbaLE_iff (e : DoubleBooleanOpIso D M) (x y : D) :
    e x ⊑ e y ↔ x ⊑ y :=
  e.toDoubleBooleanIso.map_dbaLE_iff x y

end Basic

end DoubleBooleanOpIso

/-! ### Canonical constructions and separation witnesses -/

/-- The canonical projection operators on any double Boolean algebra `D`, defined by
$\mathbf{I}(x) := x \sqcap x$ and $\mathbf{C}(x) := x \sqcup x$. Registered as an
`@[instance_reducible] def` (not a global instance) to avoid typeclass diamonds. -/
@[expose, instance_reducible]
def trivialProjectionOperators (D : Type*) [DoubleBooleanAlgebra D] : DoubleBooleanOperators D where
  opI x := x ⊓ x
  opC x := x ⊔ x
  opI_mono _ _ h := inf_dbaLE_inf h h
  opC_mono _ _ h := sup_dbaLE_sup h h
  opI_inf x y := by
    rw [inf_idem_inf]
    calc x ⊓ y = (x ⊓ x) ⊓ y := (inf_self_inf x y).symm
      _ = (x ⊓ x) ⊓ (y ⊓ y) := (inf_inf_self (x ⊓ x) y).symm
  opC_sup x y := by
    rw [sup_idem_sup]
    calc x ⊔ y = (x ⊔ x) ⊔ y := (sup_self_sup x y).symm
      _ = (x ⊔ x) ⊔ (y ⊔ y) := (sup_sup_self (x ⊔ x) y).symm
  opI_neg_bot := neg_inf_neg_self ⊥
  opC_opp_top := opp_sup_opp_self ⊤
  opI_inf_self x := inf_self_idem x
  opC_sup_self x := sup_self_idem x

@[simp, grind =] theorem trivialProjectionOperators_opI {D : Type*} [DoubleBooleanAlgebra D]
    (x : D) : @opI D _ (trivialProjectionOperators D) x = x ⊓ x := rfl

@[simp, grind =] theorem trivialProjectionOperators_opC {D : Type*} [DoubleBooleanAlgebra D]
    (x : D) : @opC D _ (trivialProjectionOperators D) x = x ⊔ x := rfl

@[simp, grind =] theorem trivialProjectionOperators_dualI {D : Type*} [DoubleBooleanAlgebra D]
    (x : D) : @dualI D _ (trivialProjectionOperators D) x = x ⊓ x := by
  let _ : DoubleBooleanOperators D := trivialProjectionOperators D
  rw [dualI_def, trivialProjectionOperators_opI, neg_inf_neg_self, neg_neg_eq_inf_self]

@[simp, grind =] theorem trivialProjectionOperators_dualC {D : Type*} [DoubleBooleanAlgebra D]
    (x : D) : @dualC D _ (trivialProjectionOperators D) x = x ⊔ x := by
  let _ : DoubleBooleanOperators D := trivialProjectionOperators D
  rw [dualC_def, trivialProjectionOperators_opC, opp_sup_opp_self, opp_opp_eq_sup_self]

/-- The canonical projection operators `(x ↦ x ⊓ x, x ↦ x ⊔ x)` make any double Boolean
algebra into a topological double Boolean algebra. -/
theorem isTopologicalDBA_trivialProjectionOperators (D : Type*) [DoubleBooleanAlgebra D] :
    @IsTopologicalDBA D _ (trivialProjectionOperators D) :=
  let _ : DoubleBooleanOperators D := trivialProjectionOperators D
  { opI_dbaLE := fun x ↦ inf_dbaLE_left x x
    dbaLE_opC := fun x ↦ dbaLE_sup_left x x
    opI_opI := inf_self_idem
    opC_opC := sup_self_idem }

/-- The identity operators `(id, id)` on a `BooleanAlgebra B` viewed as a double Boolean
algebra via `BooleanAlgebra.toDoubleBooleanAlgebra`. Registered as an
`@[instance_reducible] def` (not a global instance) to avoid typeclass diamonds. -/
@[expose, instance_reducible]
def booleanAlgebraOperators (B : Type*) [BooleanAlgebra B] :
    @DoubleBooleanOperators B BooleanAlgebra.toDoubleBooleanAlgebra :=
  let _ : DoubleBooleanAlgebra B := BooleanAlgebra.toDoubleBooleanAlgebra
  { opI := fun x ↦ x
    opC := fun x ↦ x
    opI_mono := fun _ _ h ↦ h
    opC_mono := fun _ _ h ↦ h
    opI_inf := fun _ _ ↦ rfl
    opC_sup := fun _ _ ↦ rfl
    opI_neg_bot := rfl
    opC_opp_top := rfl
    opI_inf_self := fun x ↦ inf_idem x
    opC_sup_self := fun x ↦ sup_idem x }

@[simp, grind =] theorem booleanAlgebraOperators_opI {B : Type*} [BooleanAlgebra B] (x : B) :
    @opI B BooleanAlgebra.toDoubleBooleanAlgebra (booleanAlgebraOperators B) x = x := rfl

@[simp, grind =] theorem booleanAlgebraOperators_opC {B : Type*} [BooleanAlgebra B] (x : B) :
    @opC B BooleanAlgebra.toDoubleBooleanAlgebra (booleanAlgebraOperators B) x = x := rfl

/-- The identity operators make every `BooleanAlgebra` into a topological DBA. -/
theorem isTopologicalDBA_booleanAlgebraOperators (B : Type*) [BooleanAlgebra B] :
    @IsTopologicalDBA B BooleanAlgebra.toDoubleBooleanAlgebra (booleanAlgebraOperators B) :=
  let _ : DoubleBooleanAlgebra B := BooleanAlgebra.toDoubleBooleanAlgebra
  let _ : DoubleBooleanOperators B := booleanAlgebraOperators B
  { opI_dbaLE := fun x ↦ dbaLE_refl x
    dbaLE_opC := fun x ↦ dbaLE_refl x
    opI_opI := fun _ ↦ rfl
    opC_opC := fun _ ↦ rfl }

/-- The indiscrete topological operators on the Boolean algebra `Set α`:
$\mathbf{I}(A) = \mathrm{univ}$ if $A = \mathrm{univ}$ and $\emptyset$ otherwise, and
$\mathbf{C}(A) = \emptyset$ if $A = \emptyset$ and $\mathrm{univ}$ otherwise. Registered as
an `@[instance_reducible] def` (not a global instance) to avoid typeclass diamonds. -/
@[expose, instance_reducible]
noncomputable def indiscreteSetOperators (α : Type*) :
    @DoubleBooleanOperators (Set α) BooleanAlgebra.toDoubleBooleanAlgebra :=
  let _ : DoubleBooleanAlgebra (Set α) := BooleanAlgebra.toDoubleBooleanAlgebra
  { opI := fun A ↦ @ite _ (A = Set.univ) (Classical.propDecidable _) Set.univ ∅
    opC := fun A ↦ @ite _ (A = ∅) (Classical.propDecidable _) ∅ Set.univ
    opI_mono := fun A B hAB ↦ by
      classical
      rw [BooleanAlgebra.dbaLE_iff_le] at hAB ⊢
      by_cases hA : A = Set.univ
      · have hB : B = Set.univ := Set.eq_univ_of_univ_subset (hA ▸ hAB)
        simp [hA, hB]
      · simp [hA]
    opC_mono := fun A B hAB ↦ by
      classical
      rw [BooleanAlgebra.dbaLE_iff_le] at hAB ⊢
      by_cases hB : B = ∅
      · have hA : A = ∅ := Set.subset_empty_iff.mp (hB ▸ hAB)
        simp [hA, hB]
      · simp [hB]
    opI_inf := fun A B ↦ by
      classical
      have hinter : A ∩ B = Set.univ ↔ A = Set.univ ∧ B = Set.univ :=
        ⟨fun h ↦ ⟨Set.eq_univ_of_univ_subset (h ▸ Set.inter_subset_left),
          Set.eq_univ_of_univ_subset (h ▸ Set.inter_subset_right)⟩,
         fun ⟨h1, h2⟩ ↦ by rw [h1, h2, Set.univ_inter]⟩
      change @ite _ (A ∩ B = Set.univ) (Classical.propDecidable _) Set.univ (∅ : Set α) =
        @ite _ (A = Set.univ) (Classical.propDecidable _) Set.univ (∅ : Set α) ∩
          @ite _ (B = Set.univ) (Classical.propDecidable _) Set.univ (∅ : Set α)
      by_cases hA : A = Set.univ <;> by_cases hB : B = Set.univ <;> simp [hinter, hA, hB]
    opC_sup := fun A B ↦ by
      classical
      have hunion : A ∪ B = (∅ : Set α) ↔ A = ∅ ∧ B = ∅ :=
        ⟨fun h ↦ ⟨Set.subset_empty_iff.mp (h ▸ Set.subset_union_left),
          Set.subset_empty_iff.mp (h ▸ Set.subset_union_right)⟩,
         fun ⟨h1, h2⟩ ↦ by rw [h1, h2, Set.empty_union]⟩
      change @ite _ (A ∪ B = ∅) (Classical.propDecidable _) (∅ : Set α) Set.univ =
        @ite _ (A = ∅) (Classical.propDecidable _) (∅ : Set α) Set.univ ∪
          @ite _ (B = ∅) (Classical.propDecidable _) (∅ : Set α) Set.univ
      by_cases hA : A = ∅ <;> by_cases hB : B = ∅ <;> simp [hunion, hA, hB]
    opI_neg_bot := by
      classical
      change @ite _ ((∅ : Set α)ᶜ = Set.univ) (Classical.propDecidable _) Set.univ ∅ =
        (∅ : Set α)ᶜ
      simp
    opC_opp_top := by
      classical
      change @ite _ ((Set.univ : Set α)ᶜ = ∅) (Classical.propDecidable _) ∅ Set.univ =
        (Set.univ : Set α)ᶜ
      simp
    opI_inf_self := fun A ↦ by
      classical
      change @ite _ (A ∩ A = Set.univ) (Classical.propDecidable _) Set.univ ∅ =
        @ite _ (A = Set.univ) (Classical.propDecidable _) Set.univ ∅
      rw [Set.inter_self]
    opC_sup_self := fun A ↦ by
      classical
      change @ite _ (A ∪ A = ∅) (Classical.propDecidable _) ∅ Set.univ =
        @ite _ (A = ∅) (Classical.propDecidable _) ∅ Set.univ
      rw [Set.union_self] }

/-- On `Set.univ`, `indiscreteSetOperators α` evaluates `opI` to `Set.univ`. -/
theorem indiscreteSetOperators_opI_of_eq_univ (α : Type*) {A : Set α} (hA : A = Set.univ) :
    @opI (Set α) BooleanAlgebra.toDoubleBooleanAlgebra (indiscreteSetOperators α) A =
      Set.univ := by
  change @ite _ (A = Set.univ) (Classical.propDecidable _) Set.univ ∅ = Set.univ
  exact ite_eq_left_iff.mpr fun h ↦ False.elim (h hA)

/-- On any proper subset `A ≠ Set.univ`, `indiscreteSetOperators α` evaluates `opI` to `∅`. -/
theorem indiscreteSetOperators_opI_of_ne_univ (α : Type*) {A : Set α} (hA : A ≠ Set.univ) :
    @opI (Set α) BooleanAlgebra.toDoubleBooleanAlgebra (indiscreteSetOperators α) A = ∅ := by
  change @ite _ (A = Set.univ) (Classical.propDecidable _) Set.univ ∅ = ∅
  exact ite_eq_right_iff.mpr fun h ↦ False.elim (hA h)

/-- On `∅`, `indiscreteSetOperators α` evaluates `opC` to `∅`. -/
theorem indiscreteSetOperators_opC_of_eq_empty (α : Type*) {A : Set α} (hA : A = ∅) :
    @opC (Set α) BooleanAlgebra.toDoubleBooleanAlgebra (indiscreteSetOperators α) A = ∅ := by
  change @ite _ (A = ∅) (Classical.propDecidable _) ∅ Set.univ = ∅
  exact ite_eq_left_iff.mpr fun h ↦ False.elim (h hA)

/-- On any nonempty subset `A ≠ ∅`, `indiscreteSetOperators α` evaluates `opC` to `Set.univ`. -/
theorem indiscreteSetOperators_opC_of_ne_empty (α : Type*) {A : Set α} (hA : A ≠ ∅) :
    @opC (Set α) BooleanAlgebra.toDoubleBooleanAlgebra (indiscreteSetOperators α) A =
      Set.univ := by
  change @ite _ (A = ∅) (Classical.propDecidable _) ∅ Set.univ = Set.univ
  exact ite_eq_right_iff.mpr fun h ↦ False.elim (hA h)

/-- The indiscrete operators on `Set α` satisfy `IsTopologicalDBA`. -/
theorem isTopologicalDBA_indiscreteSetOperators (α : Type*) :
    @IsTopologicalDBA (Set α) BooleanAlgebra.toDoubleBooleanAlgebra (indiscreteSetOperators α) :=
  let _ : DoubleBooleanAlgebra (Set α) := BooleanAlgebra.toDoubleBooleanAlgebra
  let _ : DoubleBooleanOperators (Set α) := indiscreteSetOperators α
  { opI_dbaLE := fun A ↦ by
      classical
      rw [BooleanAlgebra.dbaLE_iff_le]
      by_cases hA : A = Set.univ
      · rw [indiscreteSetOperators_opI_of_eq_univ α hA, hA]
      · rw [indiscreteSetOperators_opI_of_ne_univ α hA]; exact Set.empty_subset A
    dbaLE_opC := fun A ↦ by
      classical
      rw [BooleanAlgebra.dbaLE_iff_le]
      by_cases hA : A = ∅
      · rw [indiscreteSetOperators_opC_of_eq_empty α hA, hA]
      · rw [indiscreteSetOperators_opC_of_ne_empty α hA]; exact Set.subset_univ A
    opI_opI := fun A ↦ by
      classical
      by_cases hA : A = Set.univ
      · rw [indiscreteSetOperators_opI_of_eq_univ α hA,
          indiscreteSetOperators_opI_of_eq_univ α rfl]
      · rw [indiscreteSetOperators_opI_of_ne_univ α hA]
        by_cases he : (∅ : Set α) = Set.univ
        · rw [indiscreteSetOperators_opI_of_eq_univ α he, he]
        · exact indiscreteSetOperators_opI_of_ne_univ α he
    opC_opC := fun A ↦ by
      classical
      by_cases hA : A = ∅
      · rw [indiscreteSetOperators_opC_of_eq_empty α hA,
          indiscreteSetOperators_opC_of_eq_empty α rfl]
      · rw [indiscreteSetOperators_opC_of_ne_empty α hA]
        by_cases hu : (Set.univ : Set α) = ∅
        · rw [indiscreteSetOperators_opC_of_eq_empty α hu, hu]
        · exact indiscreteSetOperators_opC_of_ne_empty α hu }

/-- Nontrivial pure topological DBA witness on `Bool`. -/
theorem exists_nontrivial_pure_topologicalDBA_bool :
    ∃ (D : DoubleBooleanAlgebra Bool) (ops : @DoubleBooleanOperators Bool D),
      Nontrivial Bool ∧ @IsPure Bool D ∧ @IsTopologicalDBA Bool D ops :=
  ⟨BooleanAlgebra.toDoubleBooleanAlgebra, booleanAlgebraOperators Bool, inferInstance,
    BooleanAlgebra.isPure_toDoubleBooleanAlgebra, isTopologicalDBA_booleanAlgebraOperators Bool⟩

/-- Concrete nontrivial, pure, non-identity topological DBA witness on `Set Bool` using the
indiscrete topology, where both $\mathbf{I}$ and $\mathbf{C}$ differ from the identity. -/
theorem exists_nontrivial_pure_topologicalDBA_nonIdentity :
    ∃ (D : DoubleBooleanAlgebra (Set Bool)) (ops : @DoubleBooleanOperators (Set Bool) D),
      Nontrivial (Set Bool) ∧ @IsPure (Set Bool) D ∧ @IsTopologicalDBA (Set Bool) D ops ∧
      (∃ A : Set Bool, @opI (Set Bool) D ops A ≠ A) ∧
      (∃ A : Set Bool, @opC (Set Bool) D ops A ≠ A) := by
  refine ⟨BooleanAlgebra.toDoubleBooleanAlgebra, indiscreteSetOperators Bool,
    ⟨⟨∅, Set.univ, Set.empty_ne_univ⟩⟩, BooleanAlgebra.isPure_toDoubleBooleanAlgebra,
    isTopologicalDBA_indiscreteSetOperators Bool, ⟨{true}, ?_⟩, ⟨{true}, ?_⟩⟩
  · have hne : ({true} : Set Bool) ≠ Set.univ := fun h ↦ by
      have : false ∈ ({true} : Set Bool) := h ▸ Set.mem_univ false
      simp at this
    rw [indiscreteSetOperators_opI_of_ne_univ Bool hne]
    intro h
    have : true ∈ (∅ : Set Bool) := h ▸ Set.mem_singleton true
    exact this
  · have hne : ({true} : Set Bool) ≠ ∅ := Set.singleton_ne_empty true
    rw [indiscreteSetOperators_opC_of_ne_empty Bool hne]
    intro h
    have : false ∈ ({true} : Set Bool) := h ▸ Set.mem_univ false
    simp at this

/-- Nontrivial non-Boolean pure topological DBA witness via `trivialProjectionOperators`. -/
theorem exists_nontrivial_nonBoolean_pure_topologicalDBA :
    ∃ (α : Type) (D : DoubleBooleanAlgebra α) (ops : @DoubleBooleanOperators α D),
      Nontrivial α ∧
      @Top.top α D.toTop ≠ @Bot.bot α D.toBot ∧
      @Min.min α D.toMin (@Top.top α D.toTop) (@Top.top α D.toTop) ≠ @Top.top α D.toTop ∧
      @IsPure α D ∧
      @IsTopologicalDBA α D ops := by
  rcases exists_nontrivial_pure_not_fullyContextual with ⟨α, D, hn, htb, htt, hp, _⟩
  exact ⟨α, D, @trivialProjectionOperators α D, hn, htb, htt, hp,
    @isTopologicalDBA_trivialProjectionOperators α D⟩

/-- Nontrivial non-pure topological DBA witness via `trivialProjectionOperators`. -/
theorem exists_nontrivial_nonPure_topologicalDBA :
    ∃ (D : DoubleBooleanAlgebra (Bool × Bool)) (ops : @DoubleBooleanOperators (Bool × Bool) D),
      Nontrivial (Bool × Bool) ∧
      @Top.top _ D.toTop ≠ @Bot.bot _ D.toBot ∧
      @IsFullyContextual (Bool × Bool) D ∧
      ¬ @IsPure (Bool × Bool) D ∧
      @IsTopologicalDBA (Bool × Bool) D ops := by
  rcases exists_nontrivial_fullyContextual_not_pure with ⟨D, hn, htb, hfc, hnp⟩
  exact ⟨D, @trivialProjectionOperators (Bool × Bool) D, hn, htb, hfc, hnp,
    @isTopologicalDBA_trivialProjectionOperators (Bool × Bool) D⟩

/-- Nontrivial separation witness showing that `DoubleBooleanOperators` does not imply
`IsTopologicalDBA`: on `Bool`, the constant operators $\mathbf{I}(x) = \mathrm{true}$ and
$\mathbf{C}(x) = \mathrm{false}$ satisfy all `DoubleBooleanOperators` axioms yet fail both
contraction and extensivity. -/
theorem exists_nontrivial_doubleBooleanOperators_not_topologicalDBA :
    ∃ (D : DoubleBooleanAlgebra Bool) (ops : @DoubleBooleanOperators Bool D),
      Nontrivial Bool ∧ ¬ @IsTopologicalDBA Bool D ops := by
  let _ : DoubleBooleanAlgebra Bool := BooleanAlgebra.toDoubleBooleanAlgebra
  let ops : DoubleBooleanOperators Bool :=
    { opI := fun _ ↦ true
      opC := fun _ ↦ false
      opI_mono := fun _ _ _ ↦ (BooleanAlgebra.dbaLE_iff_le true true).mpr le_rfl
      opC_mono := fun _ _ _ ↦ (BooleanAlgebra.dbaLE_iff_le false false).mpr le_rfl
      opI_inf := fun _ _ ↦ rfl
      opC_sup := fun _ _ ↦ rfl
      opI_neg_bot := rfl
      opC_opp_top := rfl
      opI_inf_self := fun _ ↦ rfl
      opC_sup_self := fun _ ↦ rfl }
  refine ⟨BooleanAlgebra.toDoubleBooleanAlgebra, ops, inferInstance, fun htop ↦ ?_⟩
  have h : @dbaLE Bool BooleanAlgebra.toDoubleBooleanAlgebra
      (@opI Bool BooleanAlgebra.toDoubleBooleanAlgebra ops false) false :=
    @IsTopologicalDBA.opI_dbaLE Bool BooleanAlgebra.toDoubleBooleanAlgebra ops htop false
  rw [BooleanAlgebra.dbaLE_iff_le] at h
  exact Bool.noConfusion (le_antisymm h (Bool.false_le _))

end DoubleBooleanAlgebra

end Order
