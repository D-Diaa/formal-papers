module

public import PaperLib.Combinatorics.Ramsey.InfiniteRamsey
public import PaperLib.GroupTheory.Semigroup.Monogenic
public import PaperLib.GroupTheory.Semigroup.NilRadical
public import PaperLib.GroupTheory.Semigroup.ReesQuotient
public import PaperLib.GroupTheory.Semigroup.Stability
public import PaperLib.GroupTheory.Semigroup.StrongSemilattice

import Mathlib.Data.Nat.Nth

/-!
# Shevrin's Classification of Infinite Semigroups

Every infinite semigroup contains an infinite subsemigroup belonging to one of eight
canonical classes:
1. the infinite monogenic semigroup `Multiplicative ℕ+`;
2. an infinite periodic group;
3. the countably infinite left-zero semigroup `LeftZeroSemigroup ℕ`;
4. the countably infinite right-zero semigroup `RightZeroSemigroup ℕ`;
5. the increasing natural-number meet-semilattice `InfSemigroup ℕ` ($(\mathbb{N}, \min)$);
6. the decreasing natural-number meet-semilattice `InfSemigroup ℕᵒᵈ` ($(\mathbb{N}, \max)$);
7. an infinite subsemigroup $U$ whose product set $U^2 = \{x y \mid x, y \in U\}$ is finite;
8. the countably infinite fan semilattice `FanSemilattice ℕ` ($e_i^2 = e_i$, $e_i e_j = 0$ for
   $i \ne j$).

## Main declarations

- `Semigroup.FanSemilattice`, `AddSemigroup.AddFanSemilattice`: countably or arbitrarily indexed
  fan semilattices (zero-semilattices in which distinct leaves multiply/add to the absorbing hub).
- `Semigroup.shevrin_infinite_semigroup`: Shevrin's eight-fold classification theorem for
  arbitrary infinite semigroups.
- `AddSemigroup.IsPeriodic`, `AddSemigroup.AddLeftZeroSemigroup`,
  `AddSemigroup.AddRightZeroSemigroup`, `AddSemigroup.InfAddSemigroup`,
  `AddSemigroup.shevrin_infinite_addSemigroup`: additive counterparts and Shevrin's classification
  for infinite additive semigroups.
-/

@[expose] public section

namespace AddSemigroup

/-- An additive semigroup $S$ is *periodic* if every monogenic additive subsemigroup
$\langle x \rangle \subseteq S$ is finite. -/
def IsPeriodic (S : Type*) [AddSemigroup S] : Prop :=
  ∀ x : S, Finite ↥(AddSubsemigroup.closure ({x} : Set S))

/-- Definitional unfolding of `AddSemigroup.IsPeriodic`. -/
lemma isPeriodic_def (S : Type*) [AddSemigroup S] :
    IsPeriodic S = ∀ x : S, Finite ↥(AddSubsemigroup.closure ({x} : Set S)) := rfl

/-- Characterization of `AddSemigroup.IsPeriodic`. -/
theorem isPeriodic_iff {S : Type*} [AddSemigroup S] :
    IsPeriodic S ↔ ∀ x : S, Finite ↥(AddSubsemigroup.closure ({x} : Set S)) := Iff.rfl

/-- Wrapper equipping any type `α` with the left-zero additive semigroup addition `x + y = x`. -/
@[ext] structure AddLeftZeroSemigroup (α : Type*) where
  /-- The underlying element of `α`. -/
  val : α
  deriving DecidableEq

namespace AddLeftZeroSemigroup

/-- Canonical bijection `AddLeftZeroSemigroup α ≃ α`. -/
def equiv (α : Type*) : AddLeftZeroSemigroup α ≃ α := ⟨val, mk, fun ⟨_⟩ ↦ rfl, fun _ ↦ rfl⟩

@[simp, grind =] theorem equiv_apply {α : Type*} (x : AddLeftZeroSemigroup α) :
    equiv α x = x.val := rfl

@[simp, grind =] theorem equiv_symm_apply {α : Type*} (a : α) : (equiv α).symm a = ⟨a⟩ := rfl

/-- Additive semigroup structure on `AddLeftZeroSemigroup α` with `x + y = x`. -/
instance instAddSemigroup (α : Type*) : AddSemigroup (AddLeftZeroSemigroup α) where
  add x _ := x; add_assoc _ _ _ := rfl

@[simp, grind =] theorem add_eq {α : Type*} (x y : AddLeftZeroSemigroup α) : x + y = x := rfl

instance instFinite {α : Type*} [Finite α] : Finite (AddLeftZeroSemigroup α) :=
  Finite.of_equiv α (equiv α).symm

instance instNonempty {α : Type*} [Nonempty α] : Nonempty (AddLeftZeroSemigroup α) :=
  Nonempty.map mk ‹Nonempty α›

instance instNontrivial {α : Type*} [Nontrivial α] : Nontrivial (AddLeftZeroSemigroup α) :=
  let ⟨a, b, hab⟩ := exists_pair_ne α; ⟨⟨⟨a⟩, ⟨b⟩, fun h ↦ hab (congrArg val h)⟩⟩
end AddLeftZeroSemigroup

/-- Wrapper equipping any type `α` with the right-zero additive semigroup addition `x + y = y`. -/
@[ext] structure AddRightZeroSemigroup (α : Type*) where
  /-- The underlying element of `α`. -/
  val : α
  deriving DecidableEq

namespace AddRightZeroSemigroup

/-- Canonical bijection `AddRightZeroSemigroup α ≃ α`. -/
def equiv (α : Type*) : AddRightZeroSemigroup α ≃ α := ⟨val, mk, fun ⟨_⟩ ↦ rfl, fun _ ↦ rfl⟩

@[simp, grind =] theorem equiv_apply {α : Type*} (x : AddRightZeroSemigroup α) :
    equiv α x = x.val := rfl

@[simp, grind =] theorem equiv_symm_apply {α : Type*} (a : α) : (equiv α).symm a = ⟨a⟩ := rfl

/-- Additive semigroup structure on `AddRightZeroSemigroup α` with `x + y = y`. -/
instance instAddSemigroup (α : Type*) : AddSemigroup (AddRightZeroSemigroup α) where
  add _ y := y; add_assoc _ _ _ := rfl

@[simp, grind =] theorem add_eq {α : Type*} (x y : AddRightZeroSemigroup α) : x + y = y := rfl

instance instFinite {α : Type*} [Finite α] : Finite (AddRightZeroSemigroup α) :=
  Finite.of_equiv α (equiv α).symm

instance instNonempty {α : Type*} [Nonempty α] : Nonempty (AddRightZeroSemigroup α) :=
  Nonempty.map mk ‹Nonempty α›

instance instNontrivial {α : Type*} [Nontrivial α] : Nontrivial (AddRightZeroSemigroup α) :=
  let ⟨a, b, hab⟩ := exists_pair_ne α; ⟨⟨⟨a⟩, ⟨b⟩, fun h ↦ hab (congrArg val h)⟩⟩

end AddRightZeroSemigroup

/-- Wrapper equipping a type `Y` with the binary meet addition `a + b = ⟨a.val ⊓ b.val⟩`. -/
@[ext] structure InfAddSemigroup (Y : Type*) where
  /-- The underlying element of `Y`. -/
  val : Y

namespace InfAddSemigroup

instance instNonempty {Y : Type*} [Nonempty Y] : Nonempty (InfAddSemigroup Y) :=
  Nonempty.map InfAddSemigroup.mk ‹Nonempty Y›

instance instNontrivial {Y : Type*} [Nontrivial Y] : Nontrivial (InfAddSemigroup Y) :=
  let ⟨a, b, hab⟩ := exists_pair_ne Y; ⟨⟨⟨a⟩, ⟨b⟩, fun h ↦ hab (congrArg val h)⟩⟩

section SemilatticeInf
variable {Y : Type*} [SemilatticeInf Y]

/-- Commutative additive semigroup structure on `InfAddSemigroup Y` given by binary meet. -/
instance instAddCommSemigroup : AddCommSemigroup (InfAddSemigroup Y) where
  add a b := ⟨a.val ⊓ b.val⟩
  add_assoc a b c := InfAddSemigroup.ext (inf_assoc a.val b.val c.val)
  add_comm a b := InfAddSemigroup.ext (inf_comm a.val b.val)

@[simp, grind =] lemma add_val (a b : InfAddSemigroup Y) : (a + b).val = a.val ⊓ b.val := rfl

/-- Every element of `InfAddSemigroup Y` satisfies `a + a = a`. -/
theorem add_self_eq (a : InfAddSemigroup Y) : a + a = a := InfAddSemigroup.ext (inf_idem a.val)

end SemilatticeInf

end InfAddSemigroup

/-- An *additive fan semilattice* over an index type $\alpha$: a star-shaped additive semilattice
consisting of an absorbing central `hub` element and pairwise orthogonal idempotent `leaf a`
elements ($a \in \alpha$) satisfying `leaf a + leaf a = leaf a` and `leaf a + leaf b = hub`
for $a \ne b$. -/
inductive AddFanSemilattice.{u} (α : Type u) : Type u
  | hub : AddFanSemilattice α
  | leaf : α → AddFanSemilattice α

/-- Addition on `AddFanSemilattice α`: `hub` is absorbing and `leaf a + leaf b` equals
`leaf a` if $a = b$ and `hub` otherwise. -/
noncomputable def AddFanSemilattice.add {α : Type*} :
    AddFanSemilattice α → AddFanSemilattice α → AddFanSemilattice α
  | .hub, _ => .hub
  | _, .hub => .hub
  | .leaf a, .leaf b => by classical exact if a = b then .leaf a else .hub

end AddSemigroup

attribute [to_additive existing] Semigroup.IsPeriodic
attribute [to_additive existing AddSemigroup.AddLeftZeroSemigroup] Semigroup.LeftZeroSemigroup
attribute [to_additive existing] Semigroup.LeftZeroSemigroup.instSemigroup
attribute [to_additive existing AddSemigroup.AddRightZeroSemigroup] Semigroup.RightZeroSemigroup
attribute [to_additive existing] Semigroup.RightZeroSemigroup.instSemigroup
attribute [to_additive existing] Semigroup.InfSemigroup
attribute [to_additive existing] Semigroup.InfSemigroup.instCommSemigroup

namespace Semigroup

/-! ### 1. Fan Semilattices -/

/-- A *fan semilattice* over an index type $\alpha$: a star-shaped semilattice consisting of an
absorbing central `hub` element and pairwise orthogonal idempotent `leaf a` elements
($a \in \alpha$) satisfying `leaf a * leaf a = leaf a` and `leaf a * leaf b = hub` for
$a \ne b$. -/
@[to_additive existing AddSemigroup.AddFanSemilattice]
inductive FanSemilattice.{u} (α : Type u) : Type u
  | hub : FanSemilattice α
  | leaf : α → FanSemilattice α

namespace FanSemilattice

/-- `FanSemilattice.leaf` is injective. -/
@[to_additive]
theorem leaf_injective {α : Type*} : Function.Injective (leaf : α → FanSemilattice α) :=
  fun _ _ h ↦ FanSemilattice.leaf.inj h

/-- `hub` is distinct from `leaf a`. -/
@[to_additive (attr := simp)]
theorem hub_ne_leaf {α : Type*} (a : α) : (hub : FanSemilattice α) ≠ leaf a := nofun

/-- `leaf a` is distinct from `hub`. -/
@[to_additive (attr := simp)]
theorem leaf_ne_hub {α : Type*} (a : α) : leaf a ≠ (hub : FanSemilattice α) := nofun

/-- Multiplication on `FanSemilattice α`: `hub` is absorbing and `leaf a * leaf b` equals
`leaf a` if $a = b$ and `hub` otherwise. -/
@[to_additive existing]
noncomputable def mul {α : Type*} : FanSemilattice α → FanSemilattice α → FanSemilattice α
  | hub, _ => hub
  | _, hub => hub
  | leaf a, leaf b => by classical exact if a = b then leaf a else hub

/-- Commutative semigroup structure on `FanSemilattice α`. -/
@[to_additive]
noncomputable instance instCommSemigroup (α : Type*) : CommSemigroup (FanSemilattice α) where
  mul := mul
  mul_assoc a b c := by
    classical
    cases a with
    | hub => cases b <;> cases c <;> rfl
    | leaf x =>
      cases b with
      | hub => cases c <;> rfl
      | leaf y =>
        cases c with
        | hub => change mul (mul (leaf x) (leaf y)) hub = hub; cases mul (leaf x) (leaf y) <;> rfl
        | leaf z =>
          change mul (mul (leaf x) (leaf y)) (leaf z) = mul (leaf x) (mul (leaf y) (leaf z))
          simp only [mul]
          by_cases hxy : x = y <;> by_cases hyz : y = z
          · subst hxy hyz; simp
          · subst hxy; simp [hyz]
          · subst hyz; simp [hxy]
          · simp [hxy, hyz]
  mul_comm a b := by
    classical
    cases a with
    | hub => cases b <;> rfl
    | leaf x =>
      cases b with
      | hub => rfl
      | leaf y =>
        change mul (leaf x) (leaf y) = mul (leaf y) (leaf x)
        simp only [mul]
        by_cases hxy : x = y
        · subst hxy; simp
        · have hyx : y ≠ x := Ne.symm hxy
          simp [hxy, hyx]

/-- `hub` is a left absorbing zero in `FanSemilattice α`. -/
@[to_additive (attr := simp, grind =)]
theorem hub_mul {α : Type*} (x : FanSemilattice α) : hub * x = hub := by
  cases x <;> rfl

/-- `hub` is a right absorbing zero in `FanSemilattice α`. -/
@[to_additive (attr := simp, grind =)]
theorem mul_hub {α : Type*} (x : FanSemilattice α) : x * hub = hub := by
  cases x <;> rfl

/-- Every leaf in `FanSemilattice α` is idempotent: `leaf a * leaf a = leaf a`. -/
@[to_additive (attr := grind =)]
theorem leaf_mul_self {α : Type*} (a : α) : leaf a * leaf a = leaf a := by
  change mul (leaf a) (leaf a) = leaf a
  classical
  simp [mul]

/-- Distinct leaves in `FanSemilattice α` multiply to `hub`. -/
@[to_additive (attr := simp, grind =)]
theorem leaf_mul_leaf_of_ne {α : Type*} {a b : α} (h : a ≠ b) :
    leaf a * leaf b = hub := by
  change mul (leaf a) (leaf b) = hub
  classical
  simp [mul, h]

/-- Every element of `FanSemilattice α` is idempotent ($x^2 = x$). -/
@[to_additive (attr := simp, grind =)]
theorem mul_self_eq {α : Type*} (x : FanSemilattice α) : x * x = x := by
  cases x with
  | hub => exact hub_mul hub
  | leaf a => exact leaf_mul_self a

/-- Every element of `FanSemilattice α` satisfies `IsIdempotentElem x`. -/
theorem isIdempotentElem {α : Type*} (x : FanSemilattice α) : IsIdempotentElem x :=
  mul_self_eq x

/-- `FanSemilattice α` is infinite whenever `α` is infinite. -/
@[to_additive]
instance instInfinite {α : Type*} [Infinite α] : Infinite (FanSemilattice α) :=
  Infinite.of_injective leaf leaf_injective

/-- `FanSemilattice α` is nontrivial whenever `α` is nonempty. -/
@[to_additive]
instance instNontrivial {α : Type*} [Nonempty α] : Nontrivial (FanSemilattice α) :=
  let ⟨a⟩ := ‹Nonempty α›
  ⟨⟨hub, leaf a, hub_ne_leaf a⟩⟩

end FanSemilattice

/-! ### 2. Structural Reductions for Infinite Periodic Semigroups -/

section ShevrinProof

private def ShevrinConclusion.{u} (S : Type u) [Semigroup S] : Prop :=
  (∃ U : Subsemigroup S, Nonempty (Multiplicative ℕ+ ≃* U)) ∨
  (∃ (U : Subsemigroup S) (G : Type u) (_ : Group G),
    Infinite G ∧ IsPeriodic G ∧ Nonempty (G ≃* U)) ∨
  (∃ U : Subsemigroup S, Nonempty (LeftZeroSemigroup ℕ ≃* U)) ∨
  (∃ U : Subsemigroup S, Nonempty (RightZeroSemigroup ℕ ≃* U)) ∨
  (∃ U : Subsemigroup S, Nonempty (InfSemigroup ℕ ≃* U)) ∨
  (∃ U : Subsemigroup S, Nonempty (InfSemigroup ℕᵒᵈ ≃* U)) ∨
  (∃ U : Subsemigroup S, Infinite U ∧ {z : S | ∃ x ∈ U, ∃ y ∈ U, x * y = z}.Finite) ∨
  (∃ U : Subsemigroup S, Nonempty (FanSemilattice ℕ ≃* U))

private lemma exists_subsemigroup_mulEquiv_of_injective {T S : Type*} [Semigroup T] [Semigroup S]
    (φ : T →ₙ* S) (hφ : Function.Injective φ) : ∃ U : Subsemigroup S, Nonempty (T ≃* U) := by
  let U : Subsemigroup S :=
    { carrier := Set.range φ
      mul_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a * b, map_mul φ a b⟩ }
  refine ⟨U, ⟨MulEquiv.ofBijective
    ({ toFun := fun t ↦ ⟨φ t, t, rfl⟩
       map_mul' := fun a b ↦ Subtype.ext (map_mul φ a b) } : T →ₙ* U)
    ⟨fun _ _ h ↦ hφ (congrArg Subtype.val h), fun ⟨_, t, rfl⟩ ↦ ⟨t, rfl⟩⟩⟩⟩

private lemma shevrin_of_subsemigroup.{u} {S : Type u} [Semigroup S] (W : Subsemigroup S)
    (hW : ShevrinConclusion W) : ShevrinConclusion S := by
  let emb : W →ₙ* S := ⟨Subtype.val, fun _ _ ↦ rfl⟩
  have hemb : Function.Injective emb := Subtype.val_injective
  rcases hW with ⟨U', ⟨e⟩⟩ | ⟨U', G, hGrp, hInf, hPer, ⟨e⟩⟩ | ⟨U', ⟨e⟩⟩ | ⟨U', ⟨e⟩⟩ |
    ⟨U', ⟨e⟩⟩ | ⟨U', ⟨e⟩⟩ | ⟨U', hInf, hFin⟩ | ⟨U', ⟨e⟩⟩
  · exact Or.inl (exists_subsemigroup_mulEquiv_of_injective
      (emb.comp ((⟨Subtype.val, fun _ _ ↦ rfl⟩ : U' →ₙ* W).comp e.toMulHom))
      (hemb.comp (Subtype.val_injective.comp e.injective)))
  · obtain ⟨U, ⟨e'⟩⟩ := exists_subsemigroup_mulEquiv_of_injective
      (emb.comp ((⟨Subtype.val, fun _ _ ↦ rfl⟩ : U' →ₙ* W).comp e.toMulHom))
      (hemb.comp (Subtype.val_injective.comp e.injective))
    exact Or.inr (Or.inl ⟨U, G, hGrp, hInf, hPer, ⟨e'⟩⟩)
  · exact Or.inr (Or.inr (Or.inl (exists_subsemigroup_mulEquiv_of_injective
      (emb.comp ((⟨Subtype.val, fun _ _ ↦ rfl⟩ : U' →ₙ* W).comp e.toMulHom))
      (hemb.comp (Subtype.val_injective.comp e.injective)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (exists_subsemigroup_mulEquiv_of_injective
      (emb.comp ((⟨Subtype.val, fun _ _ ↦ rfl⟩ : U' →ₙ* W).comp e.toMulHom))
      (hemb.comp (Subtype.val_injective.comp e.injective))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (exists_subsemigroup_mulEquiv_of_injective
      (emb.comp ((⟨Subtype.val, fun _ _ ↦ rfl⟩ : U' →ₙ* W).comp e.toMulHom))
      (hemb.comp (Subtype.val_injective.comp e.injective)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (exists_subsemigroup_mulEquiv_of_injective
      (emb.comp ((⟨Subtype.val, fun _ _ ↦ rfl⟩ : U' →ₙ* W).comp e.toMulHom))
      (hemb.comp (Subtype.val_injective.comp e.injective))))))))
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))))
    let U : Subsemigroup S :=
      { carrier := Subtype.val '' (U' : Set W)
        mul_mem' := by
          rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
          exact ⟨x * y, U'.mul_mem hx hy, rfl⟩ }
    let e : U' ≃ U :=
      { toFun := fun x ↦ ⟨(x.1 : S), x.1, x.2, rfl⟩
        invFun := fun y ↦ ⟨y.2.choose, y.2.choose_spec.1⟩
        left_inv := fun x ↦ Subtype.ext (Subtype.ext
          ((⟨(x.1 : S), x.1, x.2, rfl⟩ : U).2.choose_spec.2))
        right_inv := fun y ↦ Subtype.ext y.2.choose_spec.2 }
    have : Infinite U := Infinite.of_injective e e.injective
    refine ⟨U, inferInstance, (hFin.image Subtype.val).subset ?_⟩
    rintro _ ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨x * y, ⟨x, hx, y, hy, rfl⟩, rfl⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (exists_subsemigroup_mulEquiv_of_injective
        (emb.comp ((⟨Subtype.val, fun _ _ ↦ rfl⟩ : U' →ₙ* W).comp e.toMulHom))
        (hemb.comp (Subtype.val_injective.comp e.injective)))))))))

private lemma isPeriodic_mulOpposite {S : Type*} [Semigroup S] (hPer : IsPeriodic S) :
    IsPeriodic Sᵐᵒᵖ := fun x ↦
  Set.finite_coe_iff.mpr (((Set.finite_coe_iff.mp (hPer x.unop)).image MulOpposite.op).subset
    fun y hy ↦ Subsemigroup.closure_induction (fun z hz ↦ ⟨z.unop,
      Subsemigroup.subset_closure (congrArg MulOpposite.unop hz), MulOpposite.op_unop z⟩)
      (fun u v _ _ ⟨u₀, hu₀, (hu : MulOpposite.op u₀ = u)⟩
        ⟨v₀, hv₀, (hv : MulOpposite.op v₀ = v)⟩ ↦
        ⟨v₀ * u₀, Subsemigroup.mul_mem _ hv₀ hu₀, by rw [← hu, ← hv]; rfl⟩) hy)

private lemma shevrin_of_mulOpposite.{u} {S : Type u} [Semigroup S]
    (hOp : ShevrinConclusion Sᵐᵒᵖ) : ShevrinConclusion S := by
  let toOpSub : Subsemigroup Sᵐᵒᵖ → Subsemigroup S := fun U' ↦
    { carrier := MulOpposite.unop '' (U' : Set Sᵐᵒᵖ)
      mul_mem' := by rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩; exact ⟨y * x, U'.mul_mem hy hx, rfl⟩ }
  let opEquiv : ∀ U' : Subsemigroup Sᵐᵒᵖ, (U')ᵐᵒᵖ ≃* toOpSub U' := fun U' ↦
    MulEquiv.ofBijective
      ({ toFun := fun x ↦ ⟨x.unop.1.unop, x.unop.1, x.unop.2, rfl⟩
         map_mul' := fun _ _ ↦ rfl } : (U')ᵐᵒᵖ →ₙ* toOpSub U')
      ⟨fun a b h ↦ MulOpposite.unop_injective (Subtype.ext (MulOpposite.unop_injective
        (congrArg Subtype.val h))),
       fun ⟨_, x, hx, rfl⟩ ↦ ⟨MulOpposite.op ⟨x, hx⟩, rfl⟩⟩
  let liftComm : ∀ {T : Type} [CommSemigroup T] (U' : Subsemigroup Sᵐᵒᵖ),
      (T ≃* U') → ∃ U : Subsemigroup S, Nonempty (T ≃* U) := fun U' e ↦
    ⟨toOpSub U', ⟨
      { toFun := fun a ↦ opEquiv U' (MulOpposite.op (e a))
        invFun := fun b ↦ e.symm ((opEquiv U').symm b).unop
        left_inv := fun a ↦ by simp
        right_inv := fun b ↦ by simp
        map_mul' := fun a b ↦ by
          rw [mul_comm a b, map_mul]
          exact map_mul (opEquiv U') (MulOpposite.op (e a)) (MulOpposite.op (e b)) }⟩⟩
  rcases hOp with ⟨U', ⟨e⟩⟩ | ⟨U', G, hGrp, hInf, hPer, ⟨e⟩⟩ | ⟨U', ⟨e⟩⟩ | ⟨U', ⟨e⟩⟩ |
    ⟨U', ⟨e⟩⟩ | ⟨U', ⟨e⟩⟩ | ⟨U', hInf, hFin⟩ | ⟨U', ⟨e⟩⟩
  · exact Or.inl (liftComm U' e)
  · refine Or.inr (Or.inl ⟨toOpSub U', Gᵐᵒᵖ, inferInstance,
      Infinite.of_injective (MulOpposite.op : G → Gᵐᵒᵖ) MulOpposite.op_injective,
      isPeriodic_mulOpposite hPer, ⟨
      { toFun := fun a ↦ opEquiv U' (MulOpposite.op (e a.unop))
        invFun := fun b ↦ MulOpposite.op (e.symm ((opEquiv U').symm b).unop)
        left_inv := fun a ↦ by simp
        right_inv := fun b ↦ by simp
        map_mul' := fun a b ↦ by
          change opEquiv U' (MulOpposite.op (e (b.unop * a.unop))) =
            opEquiv U' (MulOpposite.op (e a.unop)) * opEquiv U' (MulOpposite.op (e b.unop))
          rw [map_mul]
          exact map_mul (opEquiv U') (MulOpposite.op (e a.unop)) (MulOpposite.op (e b.unop)) }⟩⟩)
  · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨toOpSub U', ⟨
      { toFun := fun a ↦ opEquiv U' (MulOpposite.op (e ⟨a.val⟩))
        invFun := fun b ↦ ⟨(e.symm ((opEquiv U').symm b).unop).val⟩
        left_inv := fun ⟨a⟩ ↦ by simp
        right_inv := fun b ↦ by
          dsimp only
          have heq : (⟨(e.symm ((opEquiv U').symm b).unop).val⟩ : LeftZeroSemigroup ℕ) =
              e.symm ((opEquiv U').symm b).unop := LeftZeroSemigroup.ext rfl
          rw [heq]; simp
        map_mul' := fun ⟨a⟩ ⟨b⟩ ↦ by
          have hm : e ⟨b⟩ * e ⟨a⟩ = e ⟨b⟩ := by rw [← map_mul]; rfl
          change opEquiv U' (MulOpposite.op (e ⟨b⟩)) =
            opEquiv U' (MulOpposite.op (e ⟨a⟩)) * opEquiv U' (MulOpposite.op (e ⟨b⟩))
          rw [← map_mul, ← MulOpposite.op_mul, hm] }⟩⟩)))
  · refine Or.inr (Or.inr (Or.inl ⟨toOpSub U', ⟨
      { toFun := fun a ↦ opEquiv U' (MulOpposite.op (e ⟨a.val⟩))
        invFun := fun b ↦ ⟨(e.symm ((opEquiv U').symm b).unop).val⟩
        left_inv := fun ⟨a⟩ ↦ by simp
        right_inv := fun b ↦ by
          dsimp only
          have heq : (⟨(e.symm ((opEquiv U').symm b).unop).val⟩ : RightZeroSemigroup ℕ) =
              e.symm ((opEquiv U').symm b).unop := RightZeroSemigroup.ext rfl
          rw [heq]; simp
        map_mul' := fun ⟨a⟩ ⟨b⟩ ↦ by
          have hm : e ⟨b⟩ * e ⟨a⟩ = e ⟨a⟩ := by rw [← map_mul]; rfl
          change opEquiv U' (MulOpposite.op (e ⟨a⟩)) =
            opEquiv U' (MulOpposite.op (e ⟨a⟩)) * opEquiv U' (MulOpposite.op (e ⟨b⟩))
          rw [← map_mul, ← MulOpposite.op_mul, hm] }⟩⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (liftComm U' e)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (liftComm U' e))))))
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))))
    let φ : U' ≃ toOpSub U' :=
      { toFun := fun u ↦ opEquiv U' (MulOpposite.op u)
        invFun := fun b ↦ ((opEquiv U').symm b).unop
        left_inv := fun u ↦ by simp
        right_inv := fun b ↦ by simp }
    refine ⟨toOpSub U', Infinite.of_injective φ φ.injective,
      (hFin.image MulOpposite.unop).subset ?_⟩
    rintro _ ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨y * x, ⟨y, hy, x, hx, rfl⟩, rfl⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (liftComm U' e)))))))

private lemma exists_fanSemilattice_of_uniform_idem {S : Type*} [Semigroup S]
    {y : ℕ → S} (hy_inj : Function.Injective y) (hy_idem : ∀ n : ℕ, y n * y n = y n)
    {d₁ d₂ : S} (hy_pair : ∀ {i j : ℕ}, i < j → y i * y j = d₁ ∧ y j * y i = d₂)
    (hd1_ne : ∀ n : ℕ, d₁ ≠ y (n + 1)) :
    ∃ U : Subsemigroup S, Nonempty (FanSemilattice ℕ ≃* U) := by
  let v : ℕ → S := fun n ↦ y (n + 1)
  have hv_inj : Function.Injective v := fun _ _ h ↦ Nat.succ.inj (hy_inj h)
  have hv_idem : ∀ n : ℕ, v n * v n = v n := fun n ↦ hy_idem (n + 1)
  have hv_pair : ∀ {i j : ℕ}, i < j → v i * v j = d₁ ∧ v j * v i = d₂ :=
    fun hij ↦ hy_pair (Nat.succ_lt_succ hij)
  have hd1_v : ∀ n : ℕ, d₁ * v n = d₁ := fun n ↦ by
    calc d₁ * v n = (y 0 * y (n + 1)) * y (n + 1) := by rw [(hy_pair (Nat.zero_lt_succ n)).1]
      _ = y 0 * (y (n + 1) * y (n + 1)) := mul_assoc _ _ _
      _ = y 0 * y (n + 1) := by rw [hy_idem]
      _ = d₁ := (hy_pair (Nat.zero_lt_succ n)).1
  have hv_d1 : ∀ n : ℕ, v n * d₁ = d₁ := fun n ↦ by
    calc v n * d₁ = y (n + 1) * (y (n + 2) * y (n + 3)) := by
          rw [(hy_pair (by omega : n + 2 < n + 3)).1]
      _ = (y (n + 1) * y (n + 2)) * y (n + 3) := (mul_assoc _ _ _).symm
      _ = d₁ * y (n + 3) := by rw [(hy_pair (by omega : n + 1 < n + 2)).1]
      _ = d₁ := hd1_v (n + 2)
  have hd1_idem : d₁ * d₁ = d₁ := by
    calc d₁ * d₁ = (v 0 * v 1) * d₁ := by rw [(hv_pair (by omega : 0 < 1)).1]
      _ = v 0 * (v 1 * d₁) := mul_assoc _ _ _
      _ = v 0 * d₁ := by rw [hv_d1 1]
      _ = d₁ := hv_d1 0
  have hv_d2 : ∀ n : ℕ, v n * d₂ = d₂ := fun n ↦ by
    calc v n * d₂ = y (n + 1) * (y (n + 1) * y 0) := by rw [(hy_pair (Nat.zero_lt_succ n)).2]
      _ = (y (n + 1) * y (n + 1)) * y 0 := (mul_assoc _ _ _).symm
      _ = y (n + 1) * y 0 := by rw [hy_idem]
      _ = d₂ := (hy_pair (Nat.zero_lt_succ n)).2
  have hd2_v : ∀ n : ℕ, d₂ * v n = d₂ := fun n ↦ by
    calc d₂ * v n = (y (n + 3) * y (n + 2)) * y (n + 1) := by
          rw [(hy_pair (by omega : n + 2 < n + 3)).2]
      _ = y (n + 3) * (y (n + 2) * y (n + 1)) := mul_assoc _ _ _
      _ = y (n + 3) * d₂ := by rw [(hy_pair (by omega : n + 1 < n + 2)).2]
      _ = y (n + 3) * (y (n + 3) * y 0) := by rw [(hy_pair (Nat.zero_lt_succ (n + 2))).2]
      _ = (y (n + 3) * y (n + 3)) * y 0 := (mul_assoc _ _ _).symm
      _ = y (n + 3) * y 0 := by rw [hy_idem]
      _ = d₂ := (hy_pair (Nat.zero_lt_succ (n + 2))).2
  have hd1_eq_d2 : d₁ = d₂ := by
    calc d₁ = d₁ * d₂ := by rw [← (hv_pair (by omega : 0 < 1)).2, ← mul_assoc, hd1_v 1, hd1_v 0]
      _ = d₂ := by rw [← (hv_pair (by omega : 0 < 1)).1, mul_assoc, hv_d2 1, hv_d2 0]
  let φ : FanSemilattice ℕ →ₙ* S :=
    { toFun := fun a ↦ match a with | .hub => d₁ | .leaf n => v n
      map_mul' := fun a b ↦ by
        cases a with
        | hub => cases b with | hub => exact hd1_idem.symm | leaf n => exact (hd1_v n).symm
        | leaf m =>
          cases b with
          | hub => exact (hv_d1 m).symm
          | leaf n =>
            by_cases hmn : m = n
            · subst hmn; simp [hv_idem]
            · simp only [FanSemilattice.leaf_mul_leaf_of_ne hmn]
              rcases lt_or_gt_of_ne hmn with hlt | hgt
              · exact (hv_pair hlt).1.symm
              · exact hd1_eq_d2.trans (hv_pair hgt).2.symm }
  refine exists_subsemigroup_mulEquiv_of_injective φ fun a b hab ↦ ?_
  cases a with
  | hub => cases b with | hub => rfl | leaf n => exact absurd hab (hd1_ne n)
  | leaf m =>
    cases b with
    | hub => exact absurd hab.symm (hd1_ne m)
    | leaf n => exact congrArg FanSemilattice.leaf (hv_inj hab)

private lemma exists_rightZero_of_mul_eq_right {S : Type*} [Semigroup S]
    {w : ℕ → S} (hw_inf : (Set.range w).Infinite) (hw_mul : ∀ m n : ℕ, w m * w n = w n) :
    ∃ U : Subsemigroup S, Nonempty (RightZeroSemigroup ℕ ≃* U) := by
  classical
  let f0 : ℕ ↪ Set.range w := @Infinite.natEmbedding _ (Set.infinite_coe_iff.mpr hw_inf)
  let g : ℕ → ℕ := fun n ↦ (f0 n).2.choose
  have hg_eq : ∀ n : ℕ, w (g n) = (f0 n).1 := fun n ↦ (f0 n).2.choose_spec
  have hg_inj : Function.Injective (fun n ↦ w (g n)) := fun _ _ h ↦
    f0.injective (Subtype.ext ((hg_eq _).symm.trans (h.trans (hg_eq _))))
  exact exists_subsemigroup_mulEquiv_of_injective
    ({ toFun := fun a ↦ w (g a.val), map_mul' := fun _ _ ↦ (hw_mul _ _).symm } :
      RightZeroSemigroup ℕ →ₙ* S)
    (fun _ _ h ↦ RightZeroSemigroup.ext (hg_inj h))

private lemma shevrin_of_r_le_sequence {S : Type*} [Semigroup S]
    {x : ℕ → S} (hx_inj : Function.Injective x) (hx_idem : ∀ n : ℕ, x n * x n = x n)
    (hx_rle : ∀ {m n : ℕ}, m ≤ n → x n * x m = x m) : ShevrinConclusion S := by
  classical
  let u : ℕ → S := Nat.rec (x 0) (fun n acc ↦ acc * x (n + 1))
  have hxu : ∀ k n : ℕ, x k * u n = u n := by
    intro k n; induction n with
    | zero => exact hx_rle (Nat.zero_le k)
    | succ r ih => change x k * (u r * x (r + 1)) = u r * x (r + 1); rw [← mul_assoc, ih]
  have huu : ∀ m n : ℕ, u m * u n = u n := by
    intro m n; induction m with
    | zero => exact hxu 0 n
    | succ r ih => change (u r * x (r + 1)) * u n = u n; rw [mul_assoc, hxu (r + 1) n, ih]
  by_cases hu_inf : (Set.range u).Infinite
  · exact Or.inr (Or.inr (Or.inr (Or.inl (exists_rightZero_of_mul_eq_right hu_inf huu))))
  · have hfin_u : Finite (Set.range u) := (Set.not_infinite.mp hu_inf).to_subtype
    let f1 : ℕ → Set.range u := fun n ↦ ⟨u n, ⟨n, rfl⟩⟩
    obtain ⟨⟨z, hz_mem⟩, hfib⟩ := @Finite.exists_infinite_fiber ℕ (Set.range u) _ hfin_u f1
    let I : Set ℕ := {n : ℕ | u n = z}
    have hI_inf : I.Infinite := by
      have : Infinite (f1 ⁻¹' {⟨z, hz_mem⟩}) := hfib
      have hsub_inj : Function.Injective (Subtype.val : (f1 ⁻¹' {⟨z, hz_mem⟩}) → ℕ) :=
        Subtype.val_injective
      exact (Set.infinite_range_of_injective hsub_inj).mono
        (by rintro _ ⟨w, rfl⟩; exact congrArg Subtype.val w.2)
    let g : ℕ → ℕ := Nat.nth (· ∈ I)
    have hg_eq : ∀ n : ℕ, u (g n) = z := fun n ↦ Nat.nth_mem_of_infinite hI_inf n
    have hg_strict : StrictMono g := Nat.nth_strictMono hI_inf
    let v : ℕ → S := fun n ↦ x (g n + 1)
    have hv_inj : Function.Injective v := fun _ _ h ↦ hg_strict.injective (Nat.succ.inj (hx_inj h))
    have hzv : ∀ n : ℕ, z * v n = u (g n + 1) := fun n ↦ by rw [← hg_eq n]
    have hzv_mul : ∀ m n : ℕ, (z * v m) * (z * v n) = z * v n := fun m n ↦
      calc (z * v m) * (z * v n) = u (g m + 1) * u (g n + 1) := by rw [hzv m, hzv n]
        _ = u (g n + 1) := huu (g m + 1) (g n + 1)
        _ = z * v n := (hzv n).symm
    by_cases hzv_inf : (Set.range (fun n : ℕ ↦ (z * v n : S))).Infinite
    · exact Or.inr (Or.inr (Or.inr (Or.inl (exists_rightZero_of_mul_eq_right hzv_inf hzv_mul))))
    · have hfin_zv : Finite (Set.range (fun n : ℕ ↦ (z * v n : S))) :=
        (Set.not_infinite.mp hzv_inf).to_subtype
      let f2 : ℕ → Set.range (fun n : ℕ ↦ (z * v n : S)) := fun n ↦ ⟨z * v n, ⟨n, rfl⟩⟩
      obtain ⟨⟨z', hz'_mem⟩, hfib2⟩ :=
        @Finite.exists_infinite_fiber ℕ (Set.range (fun n : ℕ ↦ (z * v n : S))) _ hfin_zv f2
      let J : Set ℕ := {n : ℕ | z * v n = z'}
      have hJ_inf : J.Infinite := by
        have : Infinite (f2 ⁻¹' {⟨z', hz'_mem⟩}) := hfib2
        have hsub_inj : Function.Injective (Subtype.val : (f2 ⁻¹' {⟨z', hz'_mem⟩}) → ℕ) :=
          Subtype.val_injective
        exact (Set.infinite_range_of_injective hsub_inj).mono
          (by rintro _ ⟨w, rfl⟩; exact congrArg Subtype.val w.2)
      let h : ℕ → ℕ := Nat.nth (· ∈ J)
      have hh_strict : StrictMono h := Nat.nth_strictMono hJ_inf
      obtain ⟨y, hy_inj, hy_idem, hy_rle⟩ : ∃ y : ℕ → S,
          Function.Injective y ∧ (∀ k : ℕ, y k * y k = y k) ∧
            (∀ {i j : ℕ}, i ≤ j → y j * y i = y i) :=
        ⟨fun k ↦ v (h k), fun _ _ h ↦ hh_strict.injective (hv_inj h), fun _ ↦ hx_idem _,
          fun hij ↦ hx_rle (Nat.succ_le_succ (hg_strict.monotone (hh_strict.monotone hij)))⟩
      let col : {e : Finset ℕ // e.card = 3} → Bool := fun e ↦
        have hne : e.1.Nonempty := Finset.card_pos.mp (by omega)
        let i := e.1.min' hne
        have hne' : (e.1.erase i).Nonempty := by
          rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.min'_mem _ hne), e.2]; omega
        let j := (e.1.erase i).min' hne'
        let k := e.1.max' hne
        decide (y i * y j = y i * y k)
      obtain ⟨M, b, hM_inf, hM_mono⟩ := Finset.exists_infinite_isUniformMono_univ 3 col
      obtain ⟨q, hq_mem, hq_strict⟩ : ∃ q : ℕ → ℕ, (∀ n : ℕ, q n ∈ M) ∧ StrictMono q :=
        ⟨Nat.nth (· ∈ M), fun n ↦ Nat.nth_mem_of_infinite hM_inf n, Nat.nth_strictMono hM_inf⟩
      let y' : ℕ → S := fun n ↦ y (q n)
      have hy'_inj : Function.Injective y' := hy_inj.comp hq_strict.injective
      have hy'_idem : ∀ n : ℕ, y' n * y' n = y' n := fun n ↦ hy_idem (q n)
      have hy'_rle : ∀ {i j : ℕ}, i ≤ j → y' j * y' i = y' i :=
        fun hij ↦ hy_rle (hq_strict.monotone hij)
      have hy'_tri : ∀ {i j k : ℕ}, i < j → j < k → decide (y' i * y' j = y' i * y' k) = b := by
        intro i j k hij hjk
        have hiq : q i < q j := hq_strict hij
        have hjq : q j < q k := hq_strict hjk
        let s : Finset ℕ := {q i, q j, q k}
        have hs_card : s.card = 3 := by
          dsimp only [s]
          rw [Finset.card_insert_of_notMem (by simp; omega),
            Finset.card_insert_of_notMem (by simp; omega), Finset.card_singleton]
        have hs_sub : (s : Set ℕ) ⊆ M := by
          intro x hx
          simp only [s, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
            Set.mem_singleton_iff] at hx
          rcases hx with rfl | rfl | rfl <;> exact hq_mem _
        have hcol_s := Finset.isUniformMono_iff.mp (hM_mono s hs_sub) s hs_card Set.Subset.rfl
        have hs_ne : s.Nonempty := ⟨q i, by simp [s]⟩
        have hs_min : s.min' hs_ne = q i := le_antisymm (Finset.min'_le _ _ (by simp [s]))
          (Finset.le_min' _ _ _ fun x hx ↦ by
            simp only [s, Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl <;> omega)
        have hs_max : s.max' hs_ne = q k := le_antisymm
          (Finset.max'_le _ _ _ fun x hx ↦ by
            simp only [s, Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl <;> omega)
          (Finset.le_max' _ _ (by simp [s]))
        have hs_er : s.erase (q i) = {q j, q k} := by
          ext x; simp only [s, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]; omega
        have hs_ne' : (s.erase (s.min' hs_ne)).Nonempty := ⟨q j, by rw [hs_min, hs_er]; simp⟩
        have hs_mid : (s.erase (s.min' hs_ne)).min' hs_ne' = q j := by
          apply le_antisymm
          · refine Finset.min'_le _ _ ?_; rw [hs_min, hs_er]; simp
          · refine Finset.le_min' _ _ _ fun x hx ↦ ?_
            rw [hs_min, hs_er] at hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> omega
        have hcol_eq : col ⟨s, hs_card⟩ = decide (y' i * y' j = y' i * y' k) := by
          dsimp only [col]
          have h1 : y (s.min' _) = y' i := congrArg y hs_min
          have h2 : y ((s.erase (s.min' _)).min' _) = y' j := congrArg y hs_mid
          have h3 : y (s.max' _) = y' k := congrArg y hs_max
          rw [h1, h2, h3]
        exact hcol_eq.symm.trans hcol_s
      cases b with
      | false =>
        let w : ℕ → S := fun n ↦ y' 0 * y' (n + 1)
        have hw_inj : Function.Injective w := by
          intro m n hmn
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact absurd (of_decide_eq_false (hy'_tri (Nat.zero_lt_succ m)
              (Nat.succ_lt_succ hlt))) (not_not.mpr hmn)
          · exact absurd (of_decide_eq_false (hy'_tri (Nat.zero_lt_succ n)
              (Nat.succ_lt_succ hgt))) (not_not.mpr hmn.symm)
        have hw_mul : ∀ m n : ℕ, w m * w n = w n := fun m n ↦
          calc (y' 0 * y' (m + 1)) * (y' 0 * y' (n + 1))
              = ((y' 0 * y' (m + 1)) * y' 0) * y' (n + 1) := (mul_assoc _ _ _).symm
            _ = (y' 0 * (y' (m + 1) * y' 0)) * y' (n + 1) := by rw [mul_assoc (y' 0)]
            _ = (y' 0 * y' 0) * y' (n + 1) := by rw [hy'_rle (Nat.zero_le _)]
            _ = y' 0 * y' (n + 1) := by rw [hy'_idem 0]
        exact Or.inr (Or.inr (Or.inr (Or.inl
          (exists_rightZero_of_mul_eq_right (Set.infinite_range_of_injective hw_inj) hw_mul))))
      | true =>
        let d : ℕ → S := fun i ↦ y' i * y' (i + 1)
        have hd_eq : ∀ {i j : ℕ}, i < j → y' i * y' j = d i := fun {i j} hij ↦ by
          rcases eq_or_lt_of_le (Nat.succ_le_of_lt hij) with rfl | hgt
          · rfl
          · exact (of_decide_eq_true (hy'_tri (Nat.lt_succ_self i) hgt)).symm
        have hd_idem : ∀ i : ℕ, d i * d i = d i := fun i ↦
          calc (y' i * y' (i + 1)) * (y' i * y' (i + 1))
              = ((y' i * y' (i + 1)) * y' i) * y' (i + 1) := (mul_assoc _ _ _).symm
            _ = (y' i * (y' (i + 1) * y' i)) * y' (i + 1) := by rw [mul_assoc (y' i)]
            _ = (y' i * y' i) * y' (i + 1) := by rw [hy'_rle (Nat.le_succ i)]
            _ = y' i * y' (i + 1) := by rw [hy'_idem i]
        have hd_lt : ∀ {i j : ℕ}, i < j → d i * d j = d i ∧ d j * d i = d i := fun {i j} hij ↦
          ⟨calc d i * d j = (y' i * y' j) * (y' j * y' (j + 1)) := by rw [hd_eq hij]
              _ = ((y' i * y' j) * y' j) * y' (j + 1) := (mul_assoc _ _ _).symm
              _ = (y' i * (y' j * y' j)) * y' (j + 1) := by rw [mul_assoc (y' i)]
              _ = (y' i * y' j) * y' (j + 1) := by rw [hy'_idem j]
              _ = d i * y' (j + 1) := by rw [hd_eq hij]
              _ = (y' i * y' (j + 1)) * y' (j + 1) := by rw [hd_eq (by omega : i < j + 1)]
              _ = y' i * (y' (j + 1) * y' (j + 1)) := mul_assoc _ _ _
              _ = y' i * y' (j + 1) := by rw [hy'_idem (j + 1)]
              _ = d i := hd_eq (by omega : i < j + 1),
           calc d j * d i = (y' j * y' (j + 1)) * (y' i * y' j) := by rw [hd_eq hij]
              _ = ((y' j * y' (j + 1)) * y' i) * y' j := (mul_assoc _ _ _).symm
              _ = (y' j * (y' (j + 1) * y' i)) * y' j := by rw [mul_assoc (y' j)]
              _ = (y' j * y' i) * y' j := by rw [hy'_rle (by omega : i ≤ j + 1)]
              _ = y' i * y' j := by rw [hy'_rle (le_of_lt hij)]
              _ = d i := hd_eq hij⟩
        have hd_ne_of_lt_succ : ∀ {i j : ℕ}, i + 1 < j → d i ≠ d j := by
          intro i j hij h_eq
          have hdj_yj : d j * y' j = y' j :=
            calc (y' j * y' (j + 1)) * y' j = y' j * (y' (j + 1) * y' j) := mul_assoc _ _ _
              _ = y' j * y' j := by rw [hy'_rle (Nat.le_succ j)]
              _ = y' j := hy'_idem j
          have hdi_yj : d i * y' j = d i :=
            calc d i * y' j = (y' i * y' (j + 1)) * y' j := by rw [hd_eq (by omega : i < j + 1)]
              _ = y' i * (y' (j + 1) * y' j) := mul_assoc _ _ _
              _ = y' i * y' j := by rw [hy'_rle (Nat.le_succ j)]
              _ = d i := hd_eq (by omega : i < j)
          have hdi_eq_yj : d i = y' j := by rw [← hdi_yj, h_eq, hdj_yj]
          have hdi_yi1 : d i * y' (i + 1) = d i :=
            calc (y' i * y' (i + 1)) * y' (i + 1)
                = y' i * (y' (i + 1) * y' (i + 1)) := mul_assoc _ _ _
              _ = y' i * y' (i + 1) := by rw [hy'_idem (i + 1)]
          have hyj_eq : y' j = y' (i + 1) :=
            calc y' j = d i := hdi_eq_yj.symm
              _ = d i * y' (i + 1) := hdi_yi1.symm
              _ = y' j * y' (i + 1) := by rw [hdi_eq_yj]
              _ = y' (i + 1) := hy'_rle (by omega : i + 1 ≤ j)
          have : j = i + 1 := hy'_inj hyj_eq
          omega
        let d' : ℕ → S := fun n ↦ d (2 * n)
        have hd'_inj : Function.Injective d' := by
          intro m n hmn
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact hd_ne_of_lt_succ (by omega : 2 * m + 1 < 2 * n) hmn
          · exact hd_ne_of_lt_succ (by omega : 2 * n + 1 < 2 * m) hmn.symm
        have hd'_inf : ∀ i j : ℕ, d' (i ⊓ j) = d' i * d' j := fun i j ↦ by
          rcases lt_trichotomy i j with hlt | rfl | hgt
          · rw [min_eq_left (le_of_lt hlt)]; exact (hd_lt (by omega : 2 * i < 2 * j)).1.symm
          · rw [min_self]; exact (hd_idem (2 * i)).symm
          · rw [min_eq_right (le_of_lt hgt)]; exact (hd_lt (by omega : 2 * j < 2 * i)).2.symm
        obtain ⟨U, ⟨e⟩⟩ := exists_subsemigroup_mulEquiv_of_injective
          ({ toFun := fun a : InfSemigroup ℕ ↦ d' a.val
             map_mul' := fun a b ↦ hd'_inf a.val b.val } : InfSemigroup ℕ →ₙ* S)
          (fun _ _ h ↦ InfSemigroup.ext (hd'_inj h))
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨U, ⟨e⟩⟩))))

private lemma exists_strictMono_injective_of_infinite_range {S : Type*} (f : ℕ → S)
    (hf : (Set.range f).Infinite) : ∃ φ : ℕ → ℕ, StrictMono φ ∧ Function.Injective (f ∘ φ) := by
  classical
  let M : Set ℕ := {k : ℕ | ∀ j < k, f j ≠ f k}
  have hsub : Set.range f ⊆ f '' M := by
    rintro _ ⟨k, rfl⟩
    have hex : ∃ m : ℕ, f m = f k := ⟨k, rfl⟩
    let m := Nat.find hex
    exact ⟨m, fun j hjm hfj ↦ Nat.find_min hex hjm (hfj.trans (Nat.find_spec hex)),
      Nat.find_spec hex⟩
  have hM_inf : M.Infinite := fun hfin ↦ hf ((hfin.image f).subset hsub)
  refine ⟨Nat.nth (· ∈ M), Nat.nth_strictMono hM_inf, fun a b hab ↦ ?_⟩
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · exact absurd hab (Nat.nth_mem_of_infinite hM_inf b _ (Nat.nth_strictMono hM_inf hlt))
  · rfl
  · exact absurd hab.symm (Nat.nth_mem_of_infinite hM_inf a _ (Nat.nth_strictMono hM_inf hgt))

private lemma finite_range_ppow_of_isPeriodic' {S : Type*} [Semigroup S]
    (hPer : IsPeriodic S) (x : S) : (Set.range (fun n : ℕ+ ↦ ppow x n)).Finite := by
  have : Finite ↥(Subsemigroup.closure ({x} : Set S)) := hPer x
  refine (Set.toFinite (Subsemigroup.closure ({x} : Set S) : Set S)).subset ?_
  rintro _ ⟨n, rfl⟩
  exact PNat.recOn n (Subsemigroup.subset_closure rfl) fun _ ih ↦ by
    dsimp only; rw [ppow_succ]; exact Subsemigroup.mul_mem _ ih (Subsemigroup.subset_closure rfl)

private lemma shevrin_of_mul_eq_right_seq.{u} {S : Type u} [Semigroup S]
    (hPer : IsPeriodic S) {z w : ℕ → S} (hz_inj : Function.Injective z)
    (hzw : ∀ m n : ℕ, z m * z n = w n) : ShevrinConclusion S := by
  classical
  let u : ℕ+ → ℕ → S := fun k n ↦ ppow (z n) k
  have hu_one : ∀ n : ℕ, u 1 n = z n := fun _ ↦ ppow_one _
  have hu_succ : ∀ (k : ℕ+) (n : ℕ), u (k + 1) n = u k n * z n := fun k n ↦ ppow_succ (z n) k
  have hu_one_add : ∀ (b : ℕ+) (m n : ℕ), u 1 m * u b n = u (1 + b) n := by
    intro b; induction b using PNat.recOn with
    | one =>
      intro m n
      calc u 1 m * u 1 n = z m * z n := by rw [hu_one, hu_one]
        _ = w n := hzw m n
        _ = z n * z n := (hzw n n).symm
        _ = u (1 + 1) n := by rw [hu_succ, hu_one]
    | succ r ih =>
      intro m n
      have h1r : (1 + r) + 1 = 1 + (r + 1) := add_assoc 1 r 1
      calc u 1 m * u (r + 1) n = u 1 m * (u r n * z n) := by rw [hu_succ]
        _ = (u 1 m * u r n) * z n := (mul_assoc _ _ _).symm
        _ = u (1 + r) n * z n := by rw [ih m n]
        _ = u ((1 + r) + 1) n := (hu_succ (1 + r) n).symm
        _ = u (1 + (r + 1)) n := by rw [h1r]
  have hu_add : ∀ (a b : ℕ+) (m n : ℕ), u a m * u b n = u (a + b) n := by
    intro a; induction a using PNat.recOn with
    | one => exact hu_one_add
    | succ a ih =>
      intro b m n
      have hab : (a + 1) + b = a + (1 + b) := add_assoc a 1 b
      calc u (a + 1) m * u b n = (u a m * z m) * u b n := by rw [hu_succ]
        _ = u a m * (u 1 m * u b n) := by rw [mul_assoc, hu_one]
        _ = u a m * u (1 + b) n := by rw [hu_one_add b m n]
        _ = u (a + (1 + b)) n := ih (1 + b) m n
        _ = u ((a + 1) + b) n := by rw [hab]
  have hu_repr : ∀ (k : ℕ+) (n : ℕ), u (k + 1) n = ppow (z 0) k * z n := fun k n ↦ by
    induction k using PNat.recOn with
    | one =>
      calc u (1 + 1) n = u 1 0 * u 1 n := (hu_add 1 1 0 n).symm
        _ = ppow (z 0) 1 * z n := by rw [ppow_one, hu_one 0, hu_one n]
    | succ r ih =>
      calc u ((r + 1) + 1) n = u (r + 1) n * z n := hu_succ (r + 1) n
        _ = (ppow (z 0) r * z n) * z n := by rw [ih]
        _ = ppow (z 0) r * (u 1 n * u 1 n) := by rw [mul_assoc, hu_one n]
        _ = ppow (z 0) r * (u 1 0 * u 1 n) := by rw [hu_add 1 1 n n, hu_add 1 1 0 n]
        _ = (ppow (z 0) r * z 0) * z n := by rw [hu_one 0, hu_one n, mul_assoc]
        _ = ppow (z 0) (r + 1) * z n := by rw [ppow_succ]
  have hu_shift : ∀ (d : ℕ+) (c : ℕ+) (n : ℕ), u (d + c) n = ppow (z 0) d * u c n := fun d c n ↦ by
    induction d using PNat.recOn with
    | one =>
      calc u (1 + c) n = u 1 0 * u c n := (hu_add 1 c 0 n).symm
        _ = ppow (z 0) 1 * u c n := by rw [ppow_one, hu_one 0]
    | succ r ih =>
      have hrc : (r + 1) + c = (r + c) + 1 := by rw [add_assoc, add_comm 1 c, ← add_assoc]
      calc u ((r + 1) + c) n = u ((r + c) + 1) n := by rw [hrc]
        _ = u (r + c) n * z n := hu_succ (r + c) n
        _ = (ppow (z 0) r * u c n) * z n := by rw [ih]
        _ = ppow (z 0) r * (u c n * u 1 n) := by rw [mul_assoc, hu_one n]
        _ = ppow (z 0) r * u (c + 1) n := by rw [hu_add c 1 n n]
        _ = ppow (z 0) r * u (1 + c) n := by rw [add_comm c 1]
        _ = ppow (z 0) r * (u 1 0 * u c n) := by rw [hu_add 1 c 0 n]
        _ = (ppow (z 0) r * z 0) * u c n := by rw [hu_one 0, mul_assoc]
        _ = ppow (z 0) (r + 1) * u c n := by rw [ppow_succ]
  have hnot_inj : ¬ Function.Injective (ppow (z 0)) :=
    finite_closure_singleton_iff_not_injective_ppow.mp (hPer (z 0))
  obtain ⟨a₀, b₀, hab₀, hne₀⟩ := Function.not_injective_iff.mp hnot_inj
  have hex_mr : ∃ m₀ r₀ : ℕ+, ppow (z 0) m₀ = ppow (z 0) (m₀ + r₀) := by
    rcases lt_or_gt_of_ne hne₀ with hlt | hgt
    · have hlt' : (a₀ : ℕ) < (b₀ : ℕ) := hlt
      let r₀ : ℕ+ := ⟨(b₀ : ℕ) - (a₀ : ℕ), Nat.sub_pos_of_lt hlt'⟩
      have har : a₀ + r₀ = b₀ := PNat.eq (by rw [PNat.add_coe, PNat.mk_coe]; omega)
      exact ⟨a₀, r₀, har ▸ hab₀⟩
    · have hgt' : (b₀ : ℕ) < (a₀ : ℕ) := hgt
      let r₀ : ℕ+ := ⟨(a₀ : ℕ) - (b₀ : ℕ), Nat.sub_pos_of_lt hgt'⟩
      have hbr : b₀ + r₀ = a₀ := PNat.eq (by rw [PNat.add_coe, PNat.mk_coe]; omega)
      exact ⟨b₀, r₀, hbr ▸ hab₀.symm⟩
  obtain ⟨m₀, r₀, hmr₀⟩ := hex_mr
  let q : ℕ+ := ⟨(m₀ : ℕ) + 2, by omega⟩
  let M : ℕ+ := q * r₀
  have hM_ge : (m₀ : ℕ) + 2 ≤ (M : ℕ) := by
    rw [PNat.mul_coe]; exact Nat.le_mul_of_pos_right _ r₀.pos
  have hM_idem_mul : ∀ m n : ℕ, u M m * u M n = u M n := by
    intro m n
    rw [hu_add M M m n]
    let d : ℕ+ := ⟨(M : ℕ) - 1, by omega⟩
    have hd_coe : (d : ℕ) = (M : ℕ) - 1 := rfl
    have hd1 : d + 1 = M := PNat.eq (by rw [PNat.add_coe, PNat.one_coe, hd_coe]; omega)
    have hdM1 : M + M = (d + M) + 1 := PNat.eq (by
      rw [PNat.add_coe, PNat.add_coe, PNat.add_coe, PNat.one_coe, hd_coe]; omega)
    rw [hdM1, hu_repr (d + M) n]
    have hd_ge : m₀ ≤ d := (PNat.coe_le_coe _ _).mp (by omega)
    rw [ppow_add_mul_eq_of_le hmr₀ hd_ge q, ← hu_repr d n, hd1]
  by_cases hM_inf : (Set.range (u M)).Infinite
  · exact Or.inr (Or.inr (Or.inr (Or.inl (exists_rightZero_of_mul_eq_right hM_inf hM_idem_mul))))
  · have hex_k : ∃ k : ℕ, ∃ hk : 0 < k, (Set.range (u ⟨k, hk⟩)).Finite :=
      ⟨(M : ℕ), M.pos, Set.not_infinite.mp hM_inf⟩
    let k₀ := Nat.find hex_k
    obtain ⟨hk₀_pos, hk₀_fin⟩ := Nat.find_spec hex_k
    have hk₀_ne_one : k₀ ≠ 1 := by
      intro h1
      have hpn : (⟨k₀, hk₀_pos⟩ : ℕ+) = 1 := Subtype.ext h1
      have hfin1 : (Set.range (u 1)).Finite := hpn ▸ hk₀_fin
      have hrange : Set.range (u 1) = Set.range z := by ext x; simp [hu_one]
      exact Set.infinite_range_of_injective hz_inj (hrange ▸ hfin1)
    let d : ℕ+ := ⟨k₀ - 1, by omega⟩
    have hd_coe : (d : ℕ) = k₀ - 1 := rfl
    have hd_inf : (Set.range (u d)).Infinite := fun hfin ↦
      Nat.find_min hex_k (by change (d : ℕ) < k₀; omega) ⟨d.pos, hfin⟩
    let kPN : ℕ+ := ⟨k₀, hk₀_pos⟩
    have hkPN_coe : (kPN : ℕ) = k₀ := rfl
    have hk_eq : d + 1 = kPN :=
      PNat.eq (by rw [PNat.add_coe, PNat.one_coe, hd_coe, hkPN_coe]; omega)
    have h2d_fin : (Set.range (u (d + d))).Finite := by
      by_cases hd1 : (d : ℕ) = 1
      · have hd_one : d = 1 := PNat.eq hd1
        have h2d_k : d + d = kPN := by rw [← hk_eq, hd_one]
        rwa [h2d_k]
      · let c : ℕ+ := ⟨(d : ℕ) - 1, by omega⟩
        have hc_coe : (c : ℕ) = (d : ℕ) - 1 := rfl
        have hck : c + kPN = d + d := PNat.eq (by
          rw [PNat.add_coe, PNat.add_coe, hc_coe, hkPN_coe, hd_coe]; omega)
        refine (hk₀_fin.image (fun s : S ↦ ppow (z 0) c * s)).subset ?_
        rintro _ ⟨n, rfl⟩
        exact ⟨u kPN n, ⟨n, rfl⟩, by rw [← hck, hu_shift c kPN n]⟩
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))))
    refine exists_infinite_subsemigroup_mul_finite_of_finite_sq_set
      (finite_range_ppow_of_isPeriodic' hPer) hd_inf (h2d_fin.subset ?_)
    rintro _ ⟨_, ⟨m, rfl⟩, _, ⟨n, rfl⟩, rfl⟩
    exact ⟨n, (hu_add d d m n).symm⟩

private lemma shevrin_of_mul_eq_left_of_lt.{u} {S : Type u} [Semigroup S]
    (hPer : IsPeriodic S) {a : ℕ → S} (ha_inj : Function.Injective a)
    (ha_lt : ∀ {m n : ℕ}, m < n → a m * a n = a m) : ShevrinConclusion S := by
  classical
  let r : ℕ → ℕ+ := fun k ↦ (hPer.exists_isIdempotentElem_ppow (a k)).choose
  let e : ℕ → S := fun k ↦ ppow (a k) (r k)
  have he_idem : ∀ k : ℕ, e k * e k = e k :=
    fun k ↦ (hPer.exists_isIdempotentElem_ppow (a k)).choose_spec
  have hpow_a : ∀ {k m : ℕ}, k < m → ∀ j : ℕ+, ppow (a k) j * a m = ppow (a k) j := by
    intro k m hkm j
    induction j using PNat.recOn with
    | one => exact ha_lt hkm
    | succ l _ => rw [ppow_succ, mul_assoc, ha_lt hkm]
  have hpow_pow : ∀ {k m : ℕ}, k < m → ∀ j l : ℕ+, ppow (a k) j * ppow (a m) l = ppow (a k) j := by
    intro k m hkm j l
    induction l using PNat.recOn with
    | one => exact hpow_a hkm j
    | succ s ih => rw [ppow_succ, ← mul_assoc, ih, hpow_a hkm j]
  by_cases he_inf : (Set.range e).Infinite
  · obtain ⟨β, hβ_strict, he'_inj⟩ := exists_strictMono_injective_of_infinite_range e he_inf
    let eOp : ℕ → Sᵐᵒᵖ := fun k ↦ MulOpposite.op (e (β k))
    have heOp_inj : Function.Injective eOp := fun _ _ h ↦ he'_inj (MulOpposite.op_injective h)
    have heOp_idem : ∀ k : ℕ, eOp k * eOp k = eOp k := fun k ↦ congrArg MulOpposite.op (he_idem _)
    have heOp_rle : ∀ {m n : ℕ}, m ≤ n → eOp n * eOp m = eOp m := by
      intro m n hmn
      rcases eq_or_lt_of_le hmn with rfl | hlt
      · exact heOp_idem m
      · exact congrArg MulOpposite.op (hpow_pow (hβ_strict hlt) (r (β m)) (r (β n)))
    exact shevrin_of_mulOpposite (shevrin_of_r_le_sequence heOp_inj heOp_idem heOp_rle)
  · have hfin_e : Finite (Set.range e) := (Set.not_infinite.mp he_inf).to_subtype
    let f : ℕ → Set.range e := fun k ↦ ⟨e k, ⟨k, rfl⟩⟩
    obtain ⟨⟨e₀, he₀_mem⟩, hfib⟩ := Finite.exists_infinite_fiber f
    let I : Set ℕ := {k : ℕ | e k = e₀}
    have hI_inf : I.Infinite := by
      have : Infinite (f ⁻¹' {⟨e₀, he₀_mem⟩}) := hfib
      have hsub_inj : Function.Injective (Subtype.val : (f ⁻¹' {⟨e₀, he₀_mem⟩}) → ℕ) :=
        Subtype.val_injective
      exact (Set.infinite_range_of_injective hsub_inj).mono
        (by rintro _ ⟨w, rfl⟩; exact congrArg Subtype.val w.2)
    let α : ℕ → ℕ := Nat.nth (· ∈ I)
    have hα_eq : ∀ n : ℕ, e (α n) = e₀ := fun n ↦ Nat.nth_mem_of_infinite hI_inf n
    have hα_strict : StrictMono α := Nat.nth_strictMono hI_inf
    let c : ℕ → S := fun n ↦ a (α (n + 1))
    have hc_inj : Function.Injective c := fun _ _ h ↦
      Nat.succ.inj (hα_strict.injective (ha_inj h))
    have he₀_c : ∀ n : ℕ, e₀ * c n = e₀ := fun n ↦ by
      rw [← hα_eq 0]; exact hpow_a (hα_strict (Nat.zero_lt_succ n)) (r (α 0))
    have hc_e₀ : ∀ n : ℕ, c n * e₀ = c n := fun n ↦ by
      rw [← hα_eq (n + 2)]
      exact hpow_pow (hα_strict (Nat.lt_succ_self (n + 1))) 1 (r (α (n + 2)))
    have hc_mul : ∀ m n : ℕ, c m * c n = c m := fun m n ↦ by
      calc c m * c n = (c m * e₀) * c n := by rw [hc_e₀ m]
        _ = c m * (e₀ * c n) := mul_assoc _ _ _
        _ = c m * e₀ := by rw [he₀_c n]
        _ = c m := hc_e₀ m
    exact Or.inr (Or.inr (Or.inl (exists_subsemigroup_mulEquiv_of_injective
      ({ toFun := fun u ↦ c u.val, map_mul' := fun _ _ ↦ (hc_mul _ _).symm } :
        LeftZeroSemigroup ℕ →ₙ* S)
      (fun _ _ h ↦ LeftZeroSemigroup.ext (hc_inj h)))))

private lemma shevrin_of_idem_seq_left_inf.{u} {S : Type u} [Semigroup S]
    (hPer : IsPeriodic S)
    (hFinBelow : ∀ e : S, IsIdempotentElem e →
      {f : S | IsIdempotentElem f ∧ e * f = f ∧ f * e = f}.Finite)
    {x : ℕ → S} (hx_idem : ∀ n : ℕ, x n * x n = x n)
    (hInf : (Set.range (fun k : ℕ ↦ x 0 * x (k + 1))).Infinite) :
    ShevrinConclusion S := by
  classical
  let z : ℕ → S := fun k ↦ x 0 * x (k + 1)
  let u : ℕ → S := fun k ↦ z k * x 0
  by_cases hu_inf : (Set.range u).Infinite
  · let W₀ : Subsemigroup S :=
      { carrier := {y : S | x 0 * y = y ∧ y * x 0 = y}
        mul_mem' := fun ha hb ↦ ⟨by rw [← mul_assoc, ha.1], by rw [mul_assoc, hb.2]⟩ }
    have hW₀_inf : (W₀ : Set S).Infinite := hu_inf.mono (by
      rintro _ ⟨k, rfl⟩
      refine ⟨?_, ?_⟩
      · change x 0 * ((x 0 * x (k + 1)) * x 0) = (x 0 * x (k + 1)) * x 0
        rw [← mul_assoc, ← mul_assoc, hx_idem 0]
      · change ((x 0 * x (k + 1)) * x 0) * x 0 = (x 0 * x (k + 1)) * x 0
        rw [mul_assoc, hx_idem 0])
    have : Infinite W₀ := hW₀_inf.to_subtype
    have hEW₀ : {f : W₀ | IsIdempotentElem f}.Finite :=
      ((hFinBelow (x 0) (hx_idem 0)).preimage Subtype.val_injective.injOn).subset
        fun f hf ↦ ⟨Subtype.ext_iff.mp hf, f.2.1, f.2.2⟩
    by_cases hH : ∃ e : W₀, IsIdempotentElem e ∧ (greenHClass e).Infinite
    · obtain ⟨e, he, hHe_inf⟩ := hH
      let U' : Subsemigroup W₀ :=
        { carrier := greenHClass e
          mul_mem' :=
            let ⟨_, _, _, _, hm, _⟩ := isSubgroupSet_greenHClass_of_isIdempotentElem he
            fun ha hb ↦ hm _ ha _ hb }
      exact shevrin_of_subsemigroup W₀ (Or.inr (Or.inl
        ⟨U', U', greenHClassGroup he, hHe_inf.to_subtype,
          (hPer.subsemigroup W₀).subsemigroup U', ⟨MulEquiv.refl U'⟩⟩))
    · have hHW₀ : ∀ e : W₀, IsIdempotentElem e → (greenHClass e).Finite :=
        fun e he ↦ Set.not_infinite.mp fun hinf ↦ hH ⟨e, he, hinf⟩
      obtain ⟨T, hT_inf, hT_fin⟩ :=
        (hPer.subsemigroup W₀).exists_infinite_mul_finite_of_finite_idempotents hEW₀ hHW₀
      exact shevrin_of_subsemigroup W₀
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨T, hT_inf, hT_fin⟩)))))))
  · obtain ⟨ψ, hψ_strict, hz₁_inj⟩ := exists_strictMono_injective_of_infinite_range z hInf
    have hu₁_fin : (Set.range (u ∘ ψ)).Finite :=
      (Set.not_infinite.mp hu_inf).subset (by rintro _ ⟨k, rfl⟩; exact ⟨ψ k, rfl⟩)
    have : Finite (Set.range (u ∘ ψ)) := hu₁_fin.to_subtype
    let f : ℕ → Set.range (u ∘ ψ) := fun n ↦ ⟨u (ψ n), ⟨n, rfl⟩⟩
    obtain ⟨⟨d, hd_mem⟩, hfib⟩ := Finite.exists_infinite_fiber f
    let I : Set ℕ := {n : ℕ | u (ψ n) = d}
    have hI_inf : I.Infinite := by
      have : Infinite (f ⁻¹' {⟨d, hd_mem⟩}) := hfib
      have hsub_inj : Function.Injective (Subtype.val : (f ⁻¹' {⟨d, hd_mem⟩}) → ℕ) :=
        Subtype.val_injective
      exact (Set.infinite_range_of_injective hsub_inj).mono
        (by rintro _ ⟨w, rfl⟩; exact congrArg Subtype.val w.2)
    let φ : ℕ → ℕ := Nat.nth (· ∈ I)
    have hφ_eq : ∀ n : ℕ, u (ψ (φ n)) = d := fun n ↦ Nat.nth_mem_of_infinite hI_inf n
    have hφ_strict : StrictMono φ := Nat.nth_strictMono hI_inf
    let z' : ℕ → S := fun n ↦ z (ψ (φ n))
    let w : ℕ → S := fun n ↦ d * x (ψ (φ n) + 1)
    have hz'_inj : Function.Injective z' := hz₁_inj.comp hφ_strict.injective
    have hzw : ∀ m n : ℕ, z' m * z' n = w n := fun m n ↦ by
      change (z (ψ (φ m))) * (x 0 * x (ψ (φ n) + 1)) = d * x (ψ (φ n) + 1)
      rw [← mul_assoc]; exact congrArg (· * x (ψ (φ n) + 1)) (hφ_eq m)
    exact shevrin_of_mul_eq_right_seq hPer hz'_inj hzw

private lemma shevrin_of_fin_below.{u} {S : Type u} [Semigroup S]
    (hPer : IsPeriodic S) (hE : {e : S | IsIdempotentElem e}.Infinite)
    (hFinBelow : ∀ e : S, IsIdempotentElem e →
      {f : S | IsIdempotentElem f ∧ e * f = f ∧ f * e = f}.Finite) :
    ShevrinConclusion S := by
  classical
  let f0 : ℕ ↪ {e : S | IsIdempotentElem e} := @Infinite.natEmbedding _ hE.to_subtype
  let x : ℕ → S := fun n ↦ (f0 n).1
  have hx_inj : Function.Injective x := fun _ _ h ↦ f0.injective (Subtype.ext h)
  have hx_idem : ∀ n : ℕ, x n * x n = x n := fun n ↦ (f0 n).2
  by_cases hLeftInf : ∃ i : ℕ, (Set.range (fun k : ℕ ↦ x i * x (i + k + 1))).Infinite
  · obtain ⟨i, hi⟩ := hLeftInf
    exact shevrin_of_idem_seq_left_inf hPer hFinBelow (fun k ↦ hx_idem (i + k)) hi
  by_cases hRightInf : ∃ i : ℕ, (Set.range (fun k : ℕ ↦ x (i + k + 1) * x i)).Infinite
  · obtain ⟨i, hi⟩ := hRightInf
    have hFinBelowOp : ∀ e : Sᵐᵒᵖ, IsIdempotentElem e →
        {f : Sᵐᵒᵖ | IsIdempotentElem f ∧ e * f = f ∧ f * e = f}.Finite := fun e he ↦
      ((hFinBelow e.unop (congrArg MulOpposite.unop he)).image MulOpposite.op).subset
        (by
          rintro f ⟨hf, hef, hfe⟩
          exact ⟨f.unop, ⟨congrArg MulOpposite.unop hf, congrArg MulOpposite.unop hfe,
            congrArg MulOpposite.unop hef⟩, MulOpposite.op_unop f⟩)
    have hOpRange : (Set.range (fun k : ℕ ↦
        MulOpposite.op (x i) * MulOpposite.op (x (i + k + 1)))).Infinite := by
      refine (hi.image MulOpposite.op_injective.injOn).mono ?_
      rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
      exact ⟨k, rfl⟩
    exact shevrin_of_mulOpposite (shevrin_of_idem_seq_left_inf (isPeriodic_mulOpposite hPer)
      hFinBelowOp (fun k ↦ congrArg MulOpposite.op (hx_idem (i + k))) hOpRange)
  · have hFinR : ∀ i : ℕ, (Set.range (fun k : ℕ ↦ x i * x (i + k + 1))).Finite :=
      fun i ↦ Set.not_infinite.mp fun hinf ↦ hLeftInf ⟨i, hinf⟩
    have hFinL : ∀ i : ℕ, (Set.range (fun k : ℕ ↦ x (i + k + 1) * x i)).Finite :=
      fun i ↦ Set.not_infinite.mp fun hinf ↦ hRightInf ⟨i, hinf⟩
    let State : Type _ := {p : ℕ × Set ℕ // p.2.Infinite ∧ ∀ j ∈ p.2, p.1 < j}
    have hStep : ∀ st : State, ∃ c₁ c₂ : S, ∃ st' : State,
        st.1.1 < st'.1.1 ∧ st'.1.1 ∈ st.1.2 ∧ st'.1.2 ⊆ st.1.2 ∧
        ∀ j ∈ insert st'.1.1 st'.1.2, x st.1.1 * x j = c₁ ∧ x j * x st.1.1 = c₂ := by
      intro st
      let i := st.1.1
      let I := st.1.2
      let R := Set.range (fun k : ℕ ↦ x i * x (i + k + 1))
      let L := Set.range (fun k : ℕ ↦ x (i + k + 1) * x i)
      have : Finite R := (hFinR i).to_subtype
      have : Finite L := (hFinL i).to_subtype
      have : Infinite I := st.2.1.to_subtype
      let g : I → R × L := fun j ↦
        have hj : i < j.1 := st.2.2 j.1 j.2
        have hj_eq : i + (j.1 - i - 1) + 1 = j.1 := by omega
        (⟨x i * x j.1, j.1 - i - 1, by dsimp only; rw [hj_eq]⟩,
         ⟨x j.1 * x i, j.1 - i - 1, by dsimp only; rw [hj_eq]⟩)
      obtain ⟨⟨⟨c₁, hc₁⟩, ⟨c₂, hc₂⟩⟩, hfib⟩ := Finite.exists_infinite_fiber g
      let I' : Set ℕ := {j ∈ I | x i * x j = c₁ ∧ x j * x i = c₂}
      have hI'_inf : I'.Infinite := by
        have : Infinite (g ⁻¹' {(⟨c₁, hc₁⟩, ⟨c₂, hc₂⟩)}) := hfib
        have hinj_nat : Function.Injective
            (fun w : (g ⁻¹' {(⟨c₁, hc₁⟩, ⟨c₂, hc₂⟩)}) ↦ (w.1 : ℕ)) :=
          fun a b h ↦ Subtype.ext (Subtype.ext h)
        exact (Set.infinite_range_of_injective hinj_nat).mono
          (by
            rintro _ ⟨w, rfl⟩
            exact ⟨w.1.2, congrArg (fun p : R × L ↦ p.1.1) w.2,
              congrArg (fun p : R × L ↦ p.2.1) w.2⟩)
      let i' := Nat.find hI'_inf.nonempty
      have hi'_mem : i' ∈ I' := Nat.find_spec hI'_inf.nonempty
      refine ⟨c₁, c₂, ⟨(i', I' \ {i'}), hI'_inf.sdiff (Set.finite_singleton i'), fun j hj ↦ ?_⟩,
        st.2.2 i' hi'_mem.1, hi'_mem.1, fun j hj ↦ hj.1.1, fun j hj ↦ ?_⟩
      · have hle : i' ≤ j := Nat.find_min' hI'_inf.nonempty hj.1
        exact lt_of_le_of_ne hle (Ne.symm hj.2)
      · rcases hj with rfl | hj'
        · exact hi'_mem.2
        · exact hj'.1.2
    let st₀ : State := ⟨(0, Set.Ioi (0 : ℕ)), Set.Ioi_infinite (0 : ℕ), fun _ hj ↦ hj⟩
    let seq : ℕ → State := Nat.rec st₀ (fun _ st ↦ (hStep st).choose_spec.choose_spec.choose)
    let c₁ : ℕ → S := fun n ↦ (hStep (seq n)).choose
    let c₂ : ℕ → S := fun n ↦ (hStep (seq n)).choose_spec.choose
    let ψ : ℕ → ℕ := fun n ↦ (seq n).1.1
    have hψ_lt : ∀ n : ℕ, ψ n < ψ (n + 1) :=
      fun n ↦ (hStep (seq n)).choose_spec.choose_spec.choose_spec.1
    have hψ_mem : ∀ n : ℕ, ψ (n + 1) ∈ (seq n).1.2 :=
      fun n ↦ (hStep (seq n)).choose_spec.choose_spec.choose_spec.2.1
    have hψ_strict : StrictMono ψ := strictMono_nat_of_lt_succ hψ_lt
    have hseq_sub : ∀ {m n : ℕ}, m ≤ n → (seq n).1.2 ⊆ (seq m).1.2 := by
      intro m n hmn
      induction hmn with
      | refl => exact Set.Subset.rfl
      | step _ ih =>
        exact ((hStep (seq _)).choose_spec.choose_spec.choose_spec.2.2.1).trans ih
    have hpair : ∀ {n m : ℕ}, n < m → x (ψ n) * x (ψ m) = c₁ n ∧ x (ψ m) * x (ψ n) = c₂ n := by
      intro n m hnm
      have hspec := (hStep (seq n)).choose_spec.choose_spec.choose_spec.2.2.2
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hnm) with rfl | hgt
      · exact hspec (ψ (n + 1)) (Or.inl rfl)
      · have hm1 : (m - 1) + 1 = m := by omega
        have hmem : ψ m ∈ (seq (n + 1)).1.2 :=
          hseq_sub (by omega : n + 1 ≤ m - 1) (hm1 ▸ hψ_mem (m - 1))
        exact hspec (ψ m) (Or.inr hmem)
    let y : ℕ → S := fun n ↦ x (ψ n)
    have hy_inj : Function.Injective y := hx_inj.comp hψ_strict.injective
    have hy_idem : ∀ n : ℕ, y n * y n = y n := fun n ↦ hx_idem (ψ n)
    have hy_pair : ∀ {n m : ℕ}, n < m → y n * y m = c₁ n ∧ y m * y n = c₂ n := hpair
    by_cases hc1_inf : (Set.range c₁).Infinite
    · obtain ⟨θ, hθ_strict, hc1'_inj⟩ := exists_strictMono_injective_of_infinite_range c₁ hc1_inf
      refine shevrin_of_mul_eq_left_of_lt hPer hc1'_inj fun {k m} hkm ↦ ?_
      have h1 : c₁ (θ k) = y (θ k) * y (θ m) := (hy_pair (hθ_strict hkm)).1.symm
      have h2 : c₁ (θ m) = y (θ m) * y (θ m + 1) := (hy_pair (Nat.lt_succ_self (θ m))).1.symm
      have h3 : c₁ (θ k) = y (θ k) * y (θ m + 1) :=
        (hy_pair (Nat.lt_succ_of_lt (hθ_strict hkm))).1.symm
      calc c₁ (θ k) * c₁ (θ m) = (y (θ k) * y (θ m)) * (y (θ m) * y (θ m + 1)) := by rw [h1, h2]
        _ = y (θ k) * ((y (θ m) * y (θ m)) * y (θ m + 1)) := by simp only [mul_assoc]
        _ = (y (θ k) * y (θ m)) * y (θ m + 1) := by rw [hy_idem (θ m), mul_assoc]
        _ = c₁ (θ k) * y (θ m + 1) := by rw [← h1]
        _ = y (θ k) * (y (θ m + 1) * y (θ m + 1)) := by rw [h3, mul_assoc]
        _ = c₁ (θ k) := by rw [hy_idem (θ m + 1), ← h3]
    by_cases hc2_inf : (Set.range c₂).Infinite
    · obtain ⟨θ, hθ_strict, hc2'_inj⟩ := exists_strictMono_injective_of_infinite_range c₂ hc2_inf
      let c2Op : ℕ → Sᵐᵒᵖ := fun k ↦ MulOpposite.op (c₂ (θ k))
      have hc2Op_inj : Function.Injective c2Op := fun _ _ h ↦ hc2'_inj (MulOpposite.op_injective h)
      refine shevrin_of_mulOpposite (shevrin_of_mul_eq_left_of_lt (isPeriodic_mulOpposite hPer)
        hc2Op_inj fun {k m} hkm ↦ ?_)
      apply MulOpposite.unop_injective
      change c₂ (θ m) * c₂ (θ k) = c₂ (θ k)
      have h1 : c₂ (θ k) = y (θ m) * y (θ k) := (hy_pair (hθ_strict hkm)).2.symm
      have h2 : c₂ (θ m) = y (θ m + 1) * y (θ m) := (hy_pair (Nat.lt_succ_self (θ m))).2.symm
      have h3 : c₂ (θ k) = y (θ m + 1) * y (θ k) :=
        (hy_pair (Nat.lt_succ_of_lt (hθ_strict hkm))).2.symm
      calc c₂ (θ m) * c₂ (θ k) = (y (θ m + 1) * y (θ m)) * (y (θ m) * y (θ k)) := by rw [h1, h2]
        _ = y (θ m + 1) * ((y (θ m) * y (θ m)) * y (θ k)) := by simp only [mul_assoc]
        _ = y (θ m + 1) * (y (θ m) * y (θ k)) := by rw [hy_idem (θ m)]
        _ = y (θ m + 1) * c₂ (θ k) := by rw [← h1]
        _ = (y (θ m + 1) * y (θ m + 1)) * y (θ k) := by rw [h3, ← mul_assoc]
        _ = c₂ (θ k) := by rw [hy_idem (θ m + 1), ← h3]
    · have hc1_fin : (Set.range c₁).Finite := Set.not_infinite.mp hc1_inf
      have hc2_fin : (Set.range c₂).Finite := Set.not_infinite.mp hc2_inf
      have hpair_fin : (Set.range (fun n : ℕ ↦ (c₁ n, c₂ n))).Finite :=
        (hc1_fin.prod hc2_fin).subset (by rintro _ ⟨n, rfl⟩; exact ⟨⟨n, rfl⟩, ⟨n, rfl⟩⟩)
      have : Finite (Set.range (fun n : ℕ ↦ (c₁ n, c₂ n))) := hpair_fin.to_subtype
      let f : ℕ → Set.range (fun n : ℕ ↦ (c₁ n, c₂ n)) := fun n ↦ ⟨(c₁ n, c₂ n), ⟨n, rfl⟩⟩
      obtain ⟨⟨⟨d₁, d₂⟩, hd_mem⟩, hfib⟩ := Finite.exists_infinite_fiber f
      let J : Set ℕ := {n : ℕ | c₁ n = d₁ ∧ c₂ n = d₂}
      have hJ_inf : J.Infinite := by
        have : Infinite (f ⁻¹' {⟨(d₁, d₂), hd_mem⟩}) := hfib
        have hsub_inj : Function.Injective
            (Subtype.val : (f ⁻¹' {⟨(d₁, d₂), hd_mem⟩}) → ℕ) := Subtype.val_injective
        exact (Set.infinite_range_of_injective hsub_inj).mono
          (by
            rintro _ ⟨w, rfl⟩
            exact ⟨congrArg (fun p : S × S ↦ p.1) (congrArg Subtype.val w.2),
              congrArg (fun p : S × S ↦ p.2) (congrArg Subtype.val w.2)⟩)
      let γ : ℕ → ℕ := Nat.nth (· ∈ J)
      have hγ_mem : ∀ n : ℕ, γ n ∈ J := fun n ↦ Nat.nth_mem_of_infinite hJ_inf n
      have hγ_strict : StrictMono γ := Nat.nth_strictMono hJ_inf
      let y' : ℕ → S := fun n ↦ y (γ n)
      have hy'_inj : Function.Injective y' := hy_inj.comp hγ_strict.injective
      have hy'_idem : ∀ n : ℕ, y' n * y' n = y' n := fun n ↦ hy_idem (γ n)
      have hy'_pair : ∀ {i j : ℕ}, i < j → y' i * y' j = d₁ ∧ y' j * y' i = d₂ := fun hij ↦ by
        obtain ⟨h1, h2⟩ := hy_pair (hγ_strict hij)
        exact ⟨h1.trans (hγ_mem _).1, h2.trans (hγ_mem _).2⟩
      by_cases hd1_ne : ∀ n : ℕ, d₁ ≠ y' (n + 1)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (exists_fanSemilattice_of_uniform_idem hy'_inj hy'_idem hy'_pair hd1_ne)))))))
      · push Not at hd1_ne
        obtain ⟨n₀, hn₀⟩ := hd1_ne
        let y'' : ℕ → S := fun k ↦ y' (k + n₀ + 2)
        have hy''_inj : Function.Injective y'' := fun _ _ h ↦ by have := hy'_inj h; omega
        have hy''_idem : ∀ k : ℕ, y'' k * y'' k = y'' k := fun k ↦ hy'_idem (k + n₀ + 2)
        have hy''_pair : ∀ {i j : ℕ}, i < j → y'' i * y'' j = d₁ ∧ y'' j * y'' i = d₂ :=
          fun hij ↦ hy'_pair (by omega)
        have hd1_ne' : ∀ k : ℕ, d₁ ≠ y'' (k + 1) := fun k heq ↦ by
          have := hy'_inj (hn₀.symm.trans heq); omega
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (exists_fanSemilattice_of_uniform_idem hy''_inj hy''_idem hy''_pair hd1_ne')))))))

private lemma shevrin_of_infinite_idempotents.{u} {S : Type u} [Semigroup S]
    (hPer : IsPeriodic S) (hE : {e : S | IsIdempotentElem e}.Infinite) :
    ShevrinConclusion S := by
  classical
  let belowIdem : S → Set S := fun e ↦ {f : S | IsIdempotentElem f ∧ e * f = f ∧ f * e = f}
  let P : S → Prop := fun e ↦ (belowIdem e).Infinite
  by_cases hAllExtend : ∀ e : S, IsIdempotentElem e → P e →
      ∃ f : S, IsIdempotentElem f ∧ f ≠ e ∧ e * f = f ∧ f * e = f ∧ P f
  · by_cases hexP : ∃ e₀ : S, IsIdempotentElem e₀ ∧ P e₀
    · obtain ⟨e₀, he₀, hPe₀⟩ := hexP
      let State := {e : S // IsIdempotentElem e ∧ P e}
      let st₀ : State := ⟨e₀, he₀, hPe₀⟩
      let step : State → State := fun st ↦
        let h := hAllExtend st.1 st.2.1 st.2.2
        ⟨h.choose, h.choose_spec.1, h.choose_spec.2.2.2.2⟩
      let seq : ℕ → State := Nat.rec st₀ (fun _ st ↦ step st)
      let e : ℕ → S := fun n ↦ (seq n).1
      have he_idem : ∀ n : ℕ, e n * e n = e n := fun n ↦ (seq n).2.1
      have he_succ : ∀ n : ℕ, e (n + 1) ≠ e n ∧ e n * e (n + 1) = e (n + 1) ∧
          e (n + 1) * e n = e (n + 1) := fun n ↦ by
        have h := (hAllExtend (seq n).1 (seq n).2.1 (seq n).2.2).choose_spec
        exact ⟨h.2.1, h.2.2.1, h.2.2.2.1⟩
      have he_le : ∀ {i j : ℕ}, i ≤ j → e i * e j = e j ∧ e j * e i = e j := by
        intro i j hij
        induction hij with
        | refl => exact ⟨he_idem i, he_idem i⟩
        | @step k _ ih =>
          obtain ⟨_, hk1, hk2⟩ := he_succ k
          exact ⟨by rw [← hk1, ← mul_assoc, ih.1], by rw [← hk2, mul_assoc, ih.2]⟩
      have he_inj : Function.Injective e := by
        intro i j hij
        rcases lt_trichotomy i j with hlt | rfl | hgt
        · obtain ⟨_, _, h1⟩ := he_succ i
          obtain ⟨h2, _⟩ := he_le (Nat.succ_le_of_lt hlt)
          have hcontra : e (i + 1) = e i := by
            calc e (i + 1) = e (i + 1) * e i := h1.symm
              _ = e (i + 1) * e j := by rw [hij]
              _ = e j := h2
              _ = e i := hij.symm
          exact absurd hcontra (he_succ i).1
        · rfl
        · obtain ⟨_, _, h1⟩ := he_succ j
          obtain ⟨h2, _⟩ := he_le (Nat.succ_le_of_lt hgt)
          have hcontra : e (j + 1) = e j := by
            calc e (j + 1) = e (j + 1) * e j := h1.symm
              _ = e (j + 1) * e i := by rw [← hij]
              _ = e i := h2
              _ = e j := hij
          exact absurd hcontra (he_succ j).1
      let φ : InfSemigroup ℕᵒᵈ →ₙ* S :=
        { toFun := fun a ↦ e (OrderDual.ofDual a.val)
          map_mul' := fun a b ↦ by
            change e (OrderDual.ofDual (a.val ⊓ b.val)) =
              e (OrderDual.ofDual a.val) * e (OrderDual.ofDual b.val)
            let m := OrderDual.ofDual a.val
            let n := OrderDual.ofDual b.val
            rcases le_total m n with hmn | hnm
            · have hmax : OrderDual.ofDual (a.val ⊓ b.val) = n := max_eq_right hmn
              rw [hmax, (he_le hmn).1]
            · have hmax : OrderDual.ofDual (a.val ⊓ b.val) = m := max_eq_left hnm
              rw [hmax, (he_le hnm).2] }
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        (exists_subsemigroup_mulEquiv_of_injective φ fun a b hab ↦
          InfSemigroup.ext (OrderDual.ofDual.injective (he_inj hab))))))))
    · push Not at hexP
      exact shevrin_of_fin_below hPer hE fun e he ↦ Set.not_infinite.mp (hexP e he)
  · push Not at hAllExtend
    obtain ⟨e₀, he₀, hPe₀, hNoChild⟩ := hAllExtend
    let W₀ : Subsemigroup S :=
      { carrier := {y : S | e₀ * y = y ∧ y * e₀ = y}
        mul_mem' := fun ha hb ↦ ⟨by rw [← mul_assoc, ha.1], by rw [mul_assoc, hb.2]⟩ }
    have hW₀_inf : (W₀ : Set S).Infinite := hPe₀.mono fun _ (hf : _ ∈ belowIdem e₀) ↦ hf.2
    have : Infinite W₀ := hW₀_inf.to_subtype
    let e₀' : W₀ := ⟨e₀, he₀.eq, he₀.eq⟩
    have he₀' : IsIdempotentElem e₀' := Subtype.ext he₀.eq
    have he₀'_id : ∀ y : W₀, e₀' * y = y ∧ y * e₀' = y :=
      fun y ↦ ⟨Subtype.ext y.2.1, Subtype.ext y.2.2⟩
    by_cases hH₀_inf : (greenHClass e₀').Infinite
    · let U' : Subsemigroup W₀ :=
        { carrier := greenHClass e₀'
          mul_mem' :=
            let ⟨_, _, _, _, hm, _⟩ := isSubgroupSet_greenHClass_of_isIdempotentElem he₀'
            fun ha hb ↦ hm _ ha _ hb }
      exact shevrin_of_subsemigroup W₀ (Or.inr (Or.inl
        ⟨U', U', greenHClassGroup he₀', hH₀_inf.to_subtype,
          (hPer.subsemigroup W₀).subsemigroup U', ⟨MulEquiv.refl U'⟩⟩))
    · have hH₀_fin : (greenHClass e₀').Finite := Set.not_infinite.mp hH₀_inf
      have hStW₀ : IsStable W₀ := isStable_of_isPeriodic (hPer.subsemigroup W₀)
      have hJ_imp : ∀ w : W₀, GreenJ e₀' w → w ∈ greenHClass e₀' := fun w hJw ↦ by
        have hLw : GreenL (w * e₀') e₀' := hStW₀.2 ((he₀'_id w).2.symm ▸ hJw.symm)
        have hRw : GreenR (e₀' * w) e₀' := hStW₀.1 ((he₀'_id w).1.symm ▸ hJw.symm)
        rw [(he₀'_id w).2] at hLw; rw [(he₀'_id w).1] at hRw
        exact ⟨hLw, hRw⟩
      let J : Subsemigroup W₀ :=
        { carrier := (greenHClass e₀')ᶜ
          mul_mem' := by
            intro s w _ hw hsw
            apply hw
            refine hJ_imp w ⟨(hsw : GreenH (s * w) e₀').1.2.greenJLE.trans (greenJLE_mul_left s w),
              ⟨WithOne.coe w, 1, by rw [mul_one, ← WithOne.coe_mul, (he₀'_id w).2]⟩⟩ }
      have hEJ_inf : {f : J | IsIdempotentElem f}.Infinite := by
        have hsub : belowIdem e₀ \ {e₀} ⊆
            Subtype.val '' (Subtype.val '' {f : J | IsIdempotentElem f}) := by
          intro f ⟨hf, hfne⟩
          have hfW : f ∈ W₀ := hf.2
          have hfJ : (⟨f, hfW⟩ : W₀) ∈ J := fun hfH ↦ hfne (congrArg Subtype.val
            (eq_of_mem_greenHClass_of_isIdempotentElem he₀' hfH (Subtype.ext hf.1)))
          exact ⟨⟨f, hfW⟩, ⟨⟨⟨f, hfW⟩, hfJ⟩, Subtype.ext (Subtype.ext hf.1), rfl⟩, rfl⟩
        intro hfin
        exact (hPe₀.sdiff (Set.finite_singleton e₀)) (((hfin.image _).image _).subset hsub)
      have : Infinite {f : J | IsIdempotentElem f} :=
        @Set.Infinite.to_subtype J {f : J | IsIdempotentElem f} hEJ_inf
      have : Infinite J :=
        Infinite.of_injective (Subtype.val : {f : J | IsIdempotentElem f} → J) Subtype.val_injective
      have hFinBelowJ : ∀ e : J, IsIdempotentElem e →
          {f : J | IsIdempotentElem f ∧ e * f = f ∧ f * e = f}.Finite := fun e he ↦ by
        have he_ne : (e : W₀) ≠ e₀' := fun h ↦ e.2 (h ▸ mem_greenHClass_self e₀')
        have he_ne_S : (e.1 : S) ≠ e₀ := fun h ↦ he_ne (Subtype.ext h)
        have hPe_not : ¬ P (e.1 : S) :=
          hNoChild (e.1 : S) (Subtype.ext_iff.mp (Subtype.ext_iff.mp he))
            he_ne_S e.1.2.1 e.1.2.2
        have hfinS : (belowIdem (e.1 : S)).Finite := Set.not_infinite.mp hPe_not
        refine (hfinS.preimage (Subtype.val_injective.comp Subtype.val_injective).injOn).subset ?_
        rintro f ⟨hf, hef, hfe⟩
        exact ⟨Subtype.ext_iff.mp (Subtype.ext_iff.mp hf),
          congrArg (fun u : J ↦ u.1.1) hef, congrArg (fun u : J ↦ u.1.1) hfe⟩
      exact shevrin_of_subsemigroup W₀ (shevrin_of_subsemigroup J
        (shevrin_of_fin_below ((hPer.subsemigroup W₀).subsemigroup J) hEJ_inf hFinBelowJ))

end ShevrinProof

/-- **Shevrin's Classification of Infinite Semigroups**: every infinite semigroup $S$ contains a
countably infinite subsemigroup belonging to one of eight canonical classes:
1. the infinite monogenic semigroup `Multiplicative ℕ+`;
2. an infinite periodic group;
3. the countably infinite left-zero semigroup `LeftZeroSemigroup ℕ`;
4. the countably infinite right-zero semigroup `RightZeroSemigroup ℕ`;
5. the increasing natural-number meet-semilattice `InfSemigroup ℕ`;
6. the decreasing natural-number meet-semilattice `InfSemigroup ℕᵒᵈ`;
7. an infinite subsemigroup $U$ whose product set $U^2 = \{x y \mid x, y \in U\}$ is finite;
8. the countably infinite fan semilattice `FanSemilattice ℕ`. -/
theorem shevrin_infinite_semigroup.{u} (S : Type u) [Semigroup S] [Infinite S] :
    (∃ U : Subsemigroup S, Nonempty (Multiplicative ℕ+ ≃* U)) ∨
    (∃ (U : Subsemigroup S) (G : Type u) (_ : Group G),
      Infinite G ∧ IsPeriodic G ∧ Nonempty (G ≃* U)) ∨
    (∃ U : Subsemigroup S, Nonempty (LeftZeroSemigroup ℕ ≃* U)) ∨
    (∃ U : Subsemigroup S, Nonempty (RightZeroSemigroup ℕ ≃* U)) ∨
    (∃ U : Subsemigroup S, Nonempty (InfSemigroup ℕ ≃* U)) ∨
    (∃ U : Subsemigroup S, Nonempty (InfSemigroup ℕᵒᵈ ≃* U)) ∨
    (∃ U : Subsemigroup S, Infinite U ∧ {z : S | ∃ x ∈ U, ∃ y ∈ U, x * y = z}.Finite) ∨
    (∃ U : Subsemigroup S, Nonempty (FanSemilattice ℕ ≃* U)) := by
  by_cases hPer : IsPeriodic S
  · by_cases hE : {e : S | IsIdempotentElem e}.Infinite
    · exact shevrin_of_infinite_idempotents hPer hE
    · have hE_fin : {e : S | IsIdempotentElem e}.Finite := Set.not_infinite.mp hE
      by_cases hH : ∃ e : S, IsIdempotentElem e ∧ (greenHClass e).Infinite
      · obtain ⟨e, he, hHe_inf⟩ := hH
        let U : Subsemigroup S :=
          { carrier := greenHClass e
            mul_mem' :=
              let ⟨_, _, _, _, hm, _⟩ := isSubgroupSet_greenHClass_of_isIdempotentElem he
              fun ha hb ↦ hm _ ha _ hb }
        exact Or.inr (Or.inl ⟨U, U, greenHClassGroup he, hHe_inf.to_subtype,
          hPer.subsemigroup U, ⟨MulEquiv.refl U⟩⟩)
      · have hH_fin : ∀ e : S, IsIdempotentElem e → (greenHClass e).Finite :=
          fun e he ↦ Set.not_infinite.mp fun hinf ↦ hH ⟨e, he, hinf⟩
        obtain ⟨T, hT_inf, hT_fin⟩ :=
          hPer.exists_infinite_mul_finite_of_finite_idempotents hE_fin hH_fin
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨T, hT_inf, hT_fin⟩))))))
  · obtain ⟨x, hx⟩ := not_forall.mp hPer
    have hinj : Function.Injective (ppow x) := by
      by_contra hnot
      let _ : Finite (Subsemigroup.closure ({x} : Set S)) :=
        finite_closure_singleton_iff_not_injective_ppow.mpr hnot
      exact hx (Set.toFinite _)
    exact Or.inl ⟨Subsemigroup.closure ({x} : Set S), ⟨closureSingletonMulEquivPNat hinj⟩⟩

end Semigroup

namespace AddSemigroup

private lemma isPeriodic_additive {G : Type*} [Semigroup G] (hPer : Semigroup.IsPeriodic G) :
    IsPeriodic (Additive G) := fun x ↦ by
  have hsub : (AddSubsemigroup.closure ({x} : Set (Additive G)) : Set (Additive G)) ⊆
      Additive.ofMul '' (Subsemigroup.closure ({x.toMul} : Set G) : Set G) := by
    intro y hy
    refine AddSubsemigroup.closure_induction
      (fun z hz ↦ ⟨x.toMul, Subsemigroup.subset_closure rfl,
        (Set.mem_singleton_iff.mp hz).symm ▸ ofMul_toMul x⟩)
      (fun a b _ _ ⟨u, hu, hua⟩ ⟨v, hv, hvb⟩ ↦ ⟨u * v,
        Subsemigroup.mul_mem _ hu hv, by rw [← hua, ← hvb]; rfl⟩) hy
  exact ((Set.finite_coe_iff.mp (hPer x.toMul)).image Additive.ofMul |>.subset hsub).to_subtype

/-- **Shevrin's Classification of Infinite Additive Semigroups**: every infinite additive semigroup
$S$ contains a countably infinite additive subsemigroup belonging to one of eight canonical
classes. -/
theorem shevrin_infinite_addSemigroup.{u} (S : Type u) [AddSemigroup S] [Infinite S] :
    (∃ U : AddSubsemigroup S, Nonempty (Additive (Multiplicative ℕ+) ≃+ U)) ∨
    (∃ (U : AddSubsemigroup S) (G : Type u) (_ : AddGroup G),
      Infinite G ∧ IsPeriodic G ∧ Nonempty (G ≃+ U)) ∨
    (∃ U : AddSubsemigroup S, Nonempty (AddLeftZeroSemigroup ℕ ≃+ U)) ∨
    (∃ U : AddSubsemigroup S, Nonempty (AddRightZeroSemigroup ℕ ≃+ U)) ∨
    (∃ U : AddSubsemigroup S, Nonempty (InfAddSemigroup ℕ ≃+ U)) ∨
    (∃ U : AddSubsemigroup S, Nonempty (InfAddSemigroup ℕᵒᵈ ≃+ U)) ∨
    (∃ U : AddSubsemigroup S, Infinite U ∧ {z : S | ∃ x ∈ U, ∃ y ∈ U, x + y = z}.Finite) ∨
    (∃ U : AddSubsemigroup S, Nonempty (AddFanSemilattice ℕ ≃+ U)) := by
  let M := Multiplicative S
  have : Infinite M := Infinite.of_injective Multiplicative.ofAdd Multiplicative.ofAdd.injective
  let toAddSub : Subsemigroup M → AddSubsemigroup S := fun U ↦
    { carrier := Multiplicative.toAdd '' (U : Set M)
      add_mem' := by
        rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
        exact ⟨x * y, U.mul_mem hx hy, rfl⟩ }
  let mulAddEquiv : ∀ U : Subsemigroup M, Multiplicative (toAddSub U) ≃* U := fun U ↦
    MulEquiv.ofBijective
      ({ toFun := fun a ↦ ⟨Multiplicative.ofAdd a.toAdd.1, by
           rcases a.toAdd.2 with ⟨x, hx, hx_eq⟩
           have hxeq : x = Multiplicative.ofAdd a.toAdd.1 :=
             Multiplicative.toAdd.injective (hx_eq.trans (toAdd_ofAdd _).symm)
           exact hxeq ▸ hx⟩
         map_mul' := fun _ _ ↦ Subtype.ext rfl } : Multiplicative (toAddSub U) →ₙ* U)
      ⟨fun a b h ↦ by
         have h1 : Multiplicative.ofAdd a.toAdd.1 = Multiplicative.ofAdd b.toAdd.1 :=
           congrArg (fun u : U ↦ u.1) h
         exact Multiplicative.toAdd.injective (Subtype.ext (Multiplicative.ofAdd.injective h1)),
       fun u ↦ ⟨Multiplicative.ofAdd ⟨Multiplicative.toAdd u.1, u.1, u.2, rfl⟩,
         Subtype.ext rfl⟩⟩
  let liftAdd0 {A T : Type} [AddSemigroup A] [Semigroup T]
      (f : A → T) (g : T → A) (hfg : ∀ a, g (f a) = a) (hgf : ∀ t, f (g t) = t)
      (hmap : ∀ a b, f (a + b) = f a * f b) (U : Subsemigroup M) (e : T ≃* U) :
      A ≃+ toAddSub U :=
    { toFun := fun a ↦ ((mulAddEquiv U).symm (e (f a))).toAdd
      invFun := fun b ↦ g (e.symm (mulAddEquiv U (Multiplicative.ofAdd b)))
      left_inv := fun a ↦ by simp [hfg]
      right_inv := fun b ↦ by simp [hgf]
      map_add' := fun a b ↦ by
        rw [hmap, map_mul, map_mul, toAdd_mul] }
  rcases Semigroup.shevrin_infinite_semigroup M with
    ⟨U, ⟨e⟩⟩ | ⟨U, G, hGrp, hInf, hPer, ⟨e⟩⟩ | ⟨U, ⟨e⟩⟩ | ⟨U, ⟨e⟩⟩ |
    ⟨U, ⟨e⟩⟩ | ⟨U, ⟨e⟩⟩ | ⟨U, hInf, hFin⟩ | ⟨U, ⟨e⟩⟩
  · exact Or.inl ⟨toAddSub U, ⟨liftAdd0 (A := Additive (Multiplicative ℕ+))
      (T := Multiplicative ℕ+) (fun a ↦ a.toMul) (fun t ↦ Additive.ofMul t)
      (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) U e⟩⟩
  · refine Or.inr (Or.inl ⟨toAddSub U, Additive G, inferInstance,
      Infinite.of_injective Additive.ofMul Additive.ofMul.injective,
      isPeriodic_additive hPer, ⟨
      { toFun := fun a ↦ ((mulAddEquiv U).symm (e a.toMul)).toAdd
        invFun := fun b ↦ Additive.ofMul (e.symm (mulAddEquiv U (Multiplicative.ofAdd b)))
        left_inv := fun a ↦ by simp
        right_inv := fun b ↦ by simp
        map_add' := fun a b ↦ by
          change ((mulAddEquiv U).symm (e (a.toMul * b.toMul))).toAdd = _
          rw [map_mul, map_mul, toAdd_mul] }⟩⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨toAddSub U, ⟨liftAdd0 (A := AddLeftZeroSemigroup ℕ)
      (T := Semigroup.LeftZeroSemigroup ℕ) (fun a ↦ ⟨a.val⟩) (fun t ↦ ⟨t.val⟩)
      (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) U e⟩⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨toAddSub U, ⟨liftAdd0 (A := AddRightZeroSemigroup ℕ)
      (T := Semigroup.RightZeroSemigroup ℕ) (fun a ↦ ⟨a.val⟩) (fun t ↦ ⟨t.val⟩)
      (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) U e⟩⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨toAddSub U, ⟨liftAdd0 (A := InfAddSemigroup ℕ)
      (T := Semigroup.InfSemigroup ℕ) (fun a ↦ ⟨a.val⟩) (fun t ↦ ⟨t.val⟩)
      (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) U e⟩⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨toAddSub U, ⟨liftAdd0
      (A := InfAddSemigroup ℕᵒᵈ) (T := Semigroup.InfSemigroup ℕᵒᵈ)
      (fun a ↦ ⟨a.val⟩) (fun t ↦ ⟨t.val⟩) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) U e⟩⟩)))))
  · let ψ : U ≃ toAddSub U :=
      { toFun := fun u ↦ ((mulAddEquiv U).symm u).toAdd
        invFun := fun b ↦ mulAddEquiv U (Multiplicative.ofAdd b)
        left_inv := fun u ↦ by dsimp only; rw [ofAdd_toAdd, MulEquiv.apply_symm_apply]
        right_inv := fun b ↦ by dsimp only; rw [MulEquiv.symm_apply_apply, toAdd_ofAdd] }
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨toAddSub U, Infinite.of_injective ψ ψ.injective,
       (hFin.image Multiplicative.toAdd).subset ?_⟩))))))
    rintro _ ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨x * y, ⟨x, hx, y, hy, rfl⟩, rfl⟩
  · let toFan : AddFanSemilattice ℕ → Semigroup.FanSemilattice ℕ
      | .hub => .hub
      | .leaf n => .leaf n
    let ofFan : Semigroup.FanSemilattice ℕ → AddFanSemilattice ℕ
      | .hub => .hub
      | .leaf n => .leaf n
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨toAddSub U, ⟨liftAdd0
      (A := AddFanSemilattice ℕ) (T := Semigroup.FanSemilattice ℕ) toFan ofFan
      (fun a ↦ by cases a <;> rfl) (fun t ↦ by cases t <;> rfl)
      (fun a b ↦ by
        cases a with
        | hub => cases b <;> rfl
        | leaf m =>
          cases b with | hub => rfl | leaf n => by_cases hmn : m = n <;> simp [hmn, toFan])
      U e⟩⟩))))))

end AddSemigroup
