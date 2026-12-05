module

public import PaperLib.Order.BooleanAlgebra.ImplicationAlgebra

/-!
# Semi-Boolean Algebras and Abbott's Equivalence with Implication Algebras

This module develops J. C. Abbott's theory of *semi-Boolean algebras*—join-semilattices with a
greatest element $\top$ in which every principal filter $\uparrow z = \mathrm{Set.Ici}\ z$ carries
a `BooleanAlgebra` structure compatible with the ambient partial order—and establishes their
canonical bijection with nonempty `ImplicationAlgebra` structures on the same carrier.

Deliberately, `SemiBooleanAlgebra` extends `SemilatticeSup` and `OrderTop`, while all conversions
between `BooleanAlgebra`, `SemiBooleanAlgebra`, and `ImplicationAlgebra` (`toImplicationAlgebra`,
`iciImplicationAlgebra`, `BooleanAlgebra.toSemiBooleanAlgebra`,
`ImplicationAlgebra.toSemiBooleanAlgebra`) are `@[instance_reducible] def`s rather than global
instances so that these algebraic structures coexist on the same carrier without typeclass
diamonds.

## Main declarations

- `SemiBooleanAlgebra`, `SemiBooleanAlgebra.ext`: Typeclass of semi-Boolean algebras and
  order-determined extensionality.
- Principal-filter compatibility & relative operations: `iciBooleanAlgebra_coe_sup`,
  `iciBooleanAlgebra_coe_top`, `iciBooleanAlgebra_coe_bot`, `relCompl`, `relInf`,
  `relCompl_unique`, and nested principal-filter coherence `relCompl_of_le`.
- Abbott's implication polynomial & conversions: `SemiBooleanAlgebra.imp`,
  `SemiBooleanAlgebra.imp_eq_relCompl_sup`, `SemiBooleanAlgebra.toImplicationAlgebra`,
  `SemiBooleanAlgebra.iciImplicationAlgebra` (the principal-filter implication algebra
  $(x, y) \mapsto x^{\mathrm{c}_z} \sqcup y = (x \sqcup y)^{\mathrm{c}_y}$), and
  `SemiBooleanAlgebra.not_implicationAlgebra_relNor_of_ne_top` (showing that the relative NOR
  $(x \sqcup y)^{\mathrm{c}_z}$ fails contraction whenever $z \ne \top$).
- Bridge from `BooleanAlgebra`: `BooleanAlgebra.iciBooleanAlgebra`,
  `BooleanAlgebra.toSemiBooleanAlgebra`, and triangle commutativity lemmas.
- Bridge from `ImplicationAlgebra`: `ImplicationAlgebra.toSemiBooleanAlgebra` and strict round-trip
  `ImplicationAlgebra.toImplicationAlgebra_toSemiBooleanAlgebra`.
- Round-trip identities & bijection: `toSemiBooleanAlgebra_toImplicationAlgebra_eq`, componentwise
  round-trip lemmas, and `SemiBooleanAlgebra.equivImplicationAlgebra`.
- Witnesses: `exists_nontrivial_semiBooleanAlgebra`,
  `exists_nontrivial_semiBooleanAlgebra_no_bot`, `not_nonempty_empty`,
  `exists_nontrivial_not_semiBooleanAlgebra`.
-/

public section

/-! ### Definition and order-determined extensionality -/

/-- A **semi-Boolean algebra** (in the sense of Abbott) is a join-semilattice with greatest
element $\top$ in which every principal filter $\uparrow z = \mathrm{Set.Ici}\ z$ carries a
`BooleanAlgebra` structure whose order relation agrees with the ambient partial order on `A`. -/
class SemiBooleanAlgebra (A : Type*) extends SemilatticeSup A, OrderTop A where
  /-- The `BooleanAlgebra` structure on the principal filter `Set.Ici z`. -/
  iciBooleanAlgebra : ∀ z : A, BooleanAlgebra (Set.Ici z)
  /-- The order of `iciBooleanAlgebra z` agrees with the ambient partial order on `A`. -/
  iciBooleanAlgebra_le_iff : ∀ (z : A) (x y : Set.Ici z),
    @LE.le _ (iciBooleanAlgebra z).toLE x y ↔ x.1 ≤ y.1

namespace SemiBooleanAlgebra

private theorem distribLattice_ext {α : Type*} {D₁ D₂ : DistribLattice α}
    (h : ∀ x y : α, @LE.le α D₁.toLE x y ↔ @LE.le α D₂.toLE x y) : D₁ = D₂ := by
  have hl : D₁.toLattice = D₂.toLattice := Lattice.ext h
  cases D₁; cases D₂; dsimp at hl; subst hl; rfl

private theorem booleanAlgebra_ext_le {α : Type*} :
    ∀ {B₁ B₂ : BooleanAlgebra α},
      (∀ x y : α, @LE.le α B₁.toLE x y ↔ @LE.le α B₂.toLE x y) → B₁ = B₂
  | { toDistribLattice := dl₁, toCompl := ⟨f₁⟩, toSDiff := ⟨sd₁⟩, toHImp := ⟨hi₁⟩,
      toTop := ⟨top₁⟩, toBot := ⟨bot₁⟩, inf_compl_le_bot := ic₁, top_le_sup_compl := tc₁,
      le_top := lt₁, bot_le := bl₁, sdiff_eq := sde₁, himp_eq := hie₁ },
    { toDistribLattice := dl₂, toCompl := ⟨f₂⟩, toSDiff := ⟨sd₂⟩, toHImp := ⟨hi₂⟩,
      toTop := ⟨top₂⟩, toBot := ⟨bot₂⟩, inf_compl_le_bot := ic₂, top_le_sup_compl := tc₂,
      le_top := lt₂, bot_le := bl₂, sdiff_eq := sde₂, himp_eq := hie₂ }, h => by
    have hdl : dl₁ = dl₂ := distribLattice_ext h
    subst hdl
    let _ : DistribLattice α := dl₁
    have htop : top₁ = top₂ := le_antisymm (lt₂ top₁) (lt₁ top₂)
    have hbot : bot₁ = bot₂ := le_antisymm (bl₁ bot₂) (bl₂ bot₁)
    subst htop hbot
    have hf : f₁ = f₂ := by
      funext x
      have step (g₁ g₂ : α → α) (hg₁ : ∀ a, a ⊓ g₁ a ≤ bot₁) (hg₂ : ∀ a, top₁ ≤ a ⊔ g₂ a) :
          g₁ x ≤ g₂ x :=
        calc g₁ x ≤ g₁ x ⊓ top₁ := le_inf le_rfl (lt₁ _)
          _ ≤ g₁ x ⊓ (x ⊔ g₂ x) := inf_le_inf_left (g₁ x) (hg₂ x)
          _ = (g₁ x ⊓ x) ⊔ (g₁ x ⊓ g₂ x) := inf_sup_left _ _ _
          _ ≤ bot₁ ⊔ g₂ x := sup_le_sup (by rw [inf_comm]; exact hg₁ x) inf_le_right
          _ = g₂ x := sup_eq_right.mpr (bl₁ _)
      exact le_antisymm (step f₁ f₂ ic₁ tc₂) (step f₂ f₁ ic₂ tc₁)
    subst hf
    have hsd : sd₁ = sd₂ := funext fun x ↦ funext fun y ↦ (sde₁ x y).trans (sde₂ x y).symm
    have hhi : hi₁ = hi₂ := funext fun x ↦ funext fun y ↦ (hie₁ x y).trans (hie₂ x y).symm
    subst hsd hhi
    rfl

/-- Two `SemiBooleanAlgebra` structures on the same carrier coincide whenever their underlying
order relations agree pointwise. -/
@[ext] theorem ext {A : Type*} :
    ∀ {S₁ S₂ : SemiBooleanAlgebra A},
      (∀ x y : A, @LE.le A S₁.toLE x y ↔ @LE.le A S₂.toLE x y) → S₁ = S₂
  | { toSemilatticeSup := sl₁, toOrderTop := ot₁, iciBooleanAlgebra := ba₁,
      iciBooleanAlgebra_le_iff := hle₁ },
    { toSemilatticeSup := sl₂, toOrderTop := ot₂, iciBooleanAlgebra := ba₂,
      iciBooleanAlgebra_le_iff := hle₂ }, h => by
    have hs : sl₁ = sl₂ := SemilatticeSup.ext h
    subst hs
    have hot : ot₁ = ot₂ :=
      @Subsingleton.elim _ (@OrderTop.instSubsingleton A sl₁.toPartialOrder) _ _
    subst hot
    have hba : ba₁ = ba₂ :=
      funext fun z ↦ booleanAlgebra_ext_le fun x y ↦ (hle₁ z x y).trans (hle₂ z x y).symm
    subst hba
    rfl

/-! ### Principal-filter compatibility, relative complement, and relative meet -/

section Basic

variable {A : Type*} [SemiBooleanAlgebra A]

private theorem ici_le_iff {z : A} (x y : Set.Ici z) :
    @LE.le _ (iciBooleanAlgebra z).toLE x y ↔ x.1 ≤ y.1 :=
  iciBooleanAlgebra_le_iff z x y

/-- Binary join inside `iciBooleanAlgebra z` agrees with the ambient join on `A`. -/
@[simp, grind =] theorem iciBooleanAlgebra_coe_sup {z : A} (x y : Set.Ici z) :
    (@Max.max _ (iciBooleanAlgebra z).toMax x y).1 = x.1 ⊔ y.1 := by
  apply le_antisymm
  · let w : Set.Ici z := ⟨x.1 ⊔ y.1, le_trans x.2 le_sup_left⟩
    exact (ici_le_iff _ w).mp (@sup_le _ (iciBooleanAlgebra z).toSemilatticeSup x y w
      ((ici_le_iff x w).mpr le_sup_left) ((ici_le_iff y w).mpr le_sup_right))
  · exact sup_le
      ((ici_le_iff x _).mp (@le_sup_left _ (iciBooleanAlgebra z).toSemilatticeSup x y))
      ((ici_le_iff y _).mp (@le_sup_right _ (iciBooleanAlgebra z).toSemilatticeSup x y))

/-- The top element of `iciBooleanAlgebra z` is the ambient greatest element $\top$. -/
@[simp] theorem iciBooleanAlgebra_coe_top (z : A) :
    (@Top.top _ (iciBooleanAlgebra z).toTop).1 = ⊤ :=
  le_antisymm le_top <|
    (ici_le_iff ⟨⊤, le_top⟩ _).mp (@BooleanAlgebra.le_top _ (iciBooleanAlgebra z) ⟨⊤, le_top⟩)

/-- The bottom element of `iciBooleanAlgebra z` is the base point $z$. -/
@[simp] theorem iciBooleanAlgebra_coe_bot (z : A) :
    (@Bot.bot _ (iciBooleanAlgebra z).toBot).1 = z :=
  le_antisymm
    ((ici_le_iff _ ⟨z, le_rfl⟩).mp (@BooleanAlgebra.bot_le _ (iciBooleanAlgebra z) ⟨z, le_rfl⟩))
    (@Bot.bot _ (iciBooleanAlgebra z).toBot).2

/-- The relative complement of `x` in the principal filter $\uparrow z$:
$x^{\mathrm{c}_z} := (x \sqcup z)'_z$. Totalized unconditionally via `x ⊔ z` so that when
$z \le x$ it evaluates to the Boolean complement of $x$ in $\uparrow z$. -/
@[expose] def relCompl (z x : A) : A :=
  (@Compl.compl _ (iciBooleanAlgebra z).toCompl ⟨x ⊔ z, le_sup_right⟩).1

/-- Definitional formula for `SemiBooleanAlgebra.relCompl`. -/
theorem relCompl_def (z x : A) :
    relCompl z x = (@Compl.compl _ (iciBooleanAlgebra z).toCompl ⟨x ⊔ z, le_sup_right⟩).1 := rfl

/-- Evaluation of `iciBooleanAlgebra z` complementation in terms of `relCompl`. -/
@[simp, grind =] theorem iciBooleanAlgebra_coe_compl {z : A} (x : Set.Ici z) :
    (@Compl.compl _ (iciBooleanAlgebra z).toCompl x).1 = relCompl z x.1 := by
  have hx : (⟨x.1 ⊔ z, le_sup_right⟩ : Set.Ici z) = x := Subtype.ext (sup_eq_left.mpr x.2)
  exact congrArg (fun u ↦ (@Compl.compl _ (iciBooleanAlgebra z).toCompl u).1) hx.symm

/-- Every relative complement $x^{\mathrm{c}_z}$ lies in the principal filter $\uparrow z$. -/
theorem le_relCompl (z x : A) : z ≤ relCompl z x :=
  (@Compl.compl _ (iciBooleanAlgebra z).toCompl ⟨x ⊔ z, le_sup_right⟩).2

/-- Joining with the base point $z$ does not alter `relCompl z`. -/
@[simp, grind =] theorem relCompl_sup_self (z x : A) : relCompl z (x ⊔ z) = relCompl z x := by
  have h : (⟨(x ⊔ z) ⊔ z, le_sup_right⟩ : Set.Ici z) = ⟨x ⊔ z, le_sup_right⟩ :=
    Subtype.ext (by dsimp only; rw [sup_assoc, sup_idem])
  exact congrArg (fun u ↦ (@Compl.compl _ (iciBooleanAlgebra z).toCompl u).1) h

/-- The relative complement of $z$ in $\uparrow z$ is $\top$. -/
@[simp, grind =] theorem relCompl_self (z : A) : relCompl z z = ⊤ := by
  let _ : BooleanAlgebra (Set.Ici z) := iciBooleanAlgebra z
  have h : (⟨z ⊔ z, le_sup_right⟩ : Set.Ici z) = ⊥ :=
    Subtype.ext (by dsimp only; rw [iciBooleanAlgebra_coe_bot, sup_idem])
  rw [relCompl_def, h, compl_bot, iciBooleanAlgebra_coe_top]

/-- The relative complement of $\top$ in $\uparrow z$ is $z$. -/
@[simp, grind =] theorem relCompl_top (z : A) : relCompl z ⊤ = z := by
  let _ : BooleanAlgebra (Set.Ici z) := iciBooleanAlgebra z
  have h : (⟨⊤ ⊔ z, le_sup_right⟩ : Set.Ici z) = ⊤ :=
    Subtype.ext (by dsimp only; rw [iciBooleanAlgebra_coe_top, top_sup_eq])
  rw [relCompl_def, h, compl_top, iciBooleanAlgebra_coe_bot]

/-- Excluded middle for relative complement: $x \sqcup x^{\mathrm{c}_z} = \top$. -/
@[simp, grind =] theorem sup_relCompl (z x : A) : x ⊔ relCompl z x = ⊤ := by
  let _ : BooleanAlgebra (Set.Ici z) := iciBooleanAlgebra z
  let u : Set.Ici z := ⟨x ⊔ z, le_sup_right⟩
  have h : (u ⊔ uᶜ).1 = ⊤ := by rw [sup_compl_eq_top, iciBooleanAlgebra_coe_top]
  rw [iciBooleanAlgebra_coe_sup] at h
  calc x ⊔ relCompl z x = x ⊔ (z ⊔ relCompl z x) := by rw [sup_eq_right.mpr (le_relCompl z x)]
    _ = (x ⊔ z) ⊔ relCompl z x := (sup_assoc _ _ _).symm
    _ = ⊤ := h

/-- Commuted excluded middle for relative complement: $x^{\mathrm{c}_z} \sqcup x = \top$. -/
@[simp, grind =] theorem relCompl_sup (z x : A) : relCompl z x ⊔ x = ⊤ := by
  rw [sup_comm, sup_relCompl]

/-- Double relative complement equals joining with $z$:
$(x^{\mathrm{c}_z})^{\mathrm{c}_z} = x \sqcup z$. -/
theorem relCompl_relCompl_eq_sup (z x : A) : relCompl z (relCompl z x) = x ⊔ z := by
  let _ : BooleanAlgebra (Set.Ici z) := iciBooleanAlgebra z
  let u : Set.Ici z := ⟨x ⊔ z, le_sup_right⟩
  have h1 : (⟨relCompl z x ⊔ z, le_sup_right⟩ : Set.Ici z) = uᶜ :=
    Subtype.ext (sup_eq_left.mpr (le_relCompl z x))
  rw [relCompl_def, h1, compl_compl]

/-- Involution of relative complement on $\uparrow z$: if $z \le x$, then
$(x^{\mathrm{c}_z})^{\mathrm{c}_z} = x$. -/
theorem relCompl_relCompl_of_le {z x : A} (hzx : z ≤ x) : relCompl z (relCompl z x) = x := by
  rw [relCompl_relCompl_eq_sup, sup_eq_left.mpr hzx]

/-- Antitonicity of relative complement: $x \le y$ implies
$y^{\mathrm{c}_z} \le x^{\mathrm{c}_z}$. -/
theorem relCompl_anti {z x y : A} (hxy : x ≤ y) : relCompl z y ≤ relCompl z x := by
  let _ : BooleanAlgebra (Set.Ici z) := iciBooleanAlgebra z
  let u : Set.Ici z := ⟨x ⊔ z, le_sup_right⟩
  let v : Set.Ici z := ⟨y ⊔ z, le_sup_right⟩
  have huv : @LE.le _ (iciBooleanAlgebra z).toLE u v :=
    (ici_le_iff u v).mpr (sup_le_sup_right hxy z)
  exact (ici_le_iff vᶜ uᶜ).mp (compl_le_compl huv)

/-- On $\uparrow z$, relative complement reverses the order as an equivalence. -/
theorem relCompl_le_relCompl_iff {z x y : A} (hzx : z ≤ x) (hzy : z ≤ y) :
    relCompl z y ≤ relCompl z x ↔ x ≤ y :=
  ⟨fun h ↦ by
    have h' := relCompl_anti (z := z) h
    rwa [relCompl_relCompl_of_le hzx, relCompl_relCompl_of_le hzy] at h',
   relCompl_anti⟩

/-- The relative meet of `x` and `y` in the principal filter $\uparrow z$:
$x \sqcap_z y := (x \sqcup z) \sqcap_{\uparrow z} (y \sqcup z)$. -/
@[expose] def relInf (z x y : A) : A :=
  (@Min.min _ (iciBooleanAlgebra z).toMin ⟨x ⊔ z, le_sup_right⟩ ⟨y ⊔ z, le_sup_right⟩).1

/-- Definitional formula for `SemiBooleanAlgebra.relInf`. -/
theorem relInf_def (z x y : A) :
    relInf z x y =
      (@Min.min _ (iciBooleanAlgebra z).toMin ⟨x ⊔ z, le_sup_right⟩ ⟨y ⊔ z, le_sup_right⟩).1 := rfl

/-- Evaluation of `iciBooleanAlgebra z` binary meet in terms of `relInf`. -/
@[simp, grind =] theorem iciBooleanAlgebra_coe_inf {z : A} (x y : Set.Ici z) :
    (@Min.min _ (iciBooleanAlgebra z).toMin x y).1 = relInf z x.1 y.1 := by
  have hx : (⟨x.1 ⊔ z, le_sup_right⟩ : Set.Ici z) = x := Subtype.ext (sup_eq_left.mpr x.2)
  have hy : (⟨y.1 ⊔ z, le_sup_right⟩ : Set.Ici z) = y := Subtype.ext (sup_eq_left.mpr y.2)
  exact congrArg Subtype.val
    (congrArg₂ (@Min.min _ (iciBooleanAlgebra z).toMin) hx.symm hy.symm)

/-- Every relative meet $x \sqcap_z y$ lies in the principal filter $\uparrow z$. -/
theorem le_relInf_self (z x y : A) : z ≤ relInf z x y :=
  (@Min.min _ (iciBooleanAlgebra z).toMin ⟨x ⊔ z, le_sup_right⟩ ⟨y ⊔ z, le_sup_right⟩).2

/-- Commutativity of relative meet: $x \sqcap_z y = y \sqcap_z x$. -/
theorem relInf_comm (z x y : A) : relInf z x y = relInf z y x :=
  congrArg Subtype.val (@inf_comm _ (iciBooleanAlgebra z).toSemilatticeInf _ _)

/-- Left lower bound for relative meet on $\uparrow z$: if $z \le x$, then $x \sqcap_z y \le x$. -/
theorem relInf_le_left {z x : A} (hzx : z ≤ x) (y : A) : relInf z x y ≤ x :=
  le_trans ((ici_le_iff _ _).mp (@inf_le_left _ (iciBooleanAlgebra z).toSemilatticeInf
    ⟨x ⊔ z, le_sup_right⟩ ⟨y ⊔ z, le_sup_right⟩)) (sup_le le_rfl hzx)

/-- Right lower bound for relative meet on $\uparrow z$: if $z \le y$, then $x \sqcap_z y \le y$. -/
theorem relInf_le_right {z y : A} (x : A) (hzy : z ≤ y) : relInf z x y ≤ y := by
  rw [relInf_comm]; exact relInf_le_left hzy x

/-- Greatest lower bound property for relative meet: $w \le x$ and $w \le y$ imply
$w \le x \sqcap_z y$. -/
theorem le_relInf {z w x y : A} (hwx : w ≤ x) (hwy : w ≤ y) : w ≤ relInf z x y := by
  let u : Set.Ici z := ⟨w ⊔ z, le_sup_right⟩
  let vx : Set.Ici z := ⟨x ⊔ z, le_sup_right⟩
  let vy : Set.Ici z := ⟨y ⊔ z, le_sup_right⟩
  have hu := @le_inf _ (iciBooleanAlgebra z).toSemilatticeInf u vx vy
    ((ici_le_iff u vx).mpr (sup_le_sup_right hwx z))
    ((ici_le_iff u vy).mpr (sup_le_sup_right hwy z))
  exact le_trans le_sup_left ((ici_le_iff u _).mp hu)

/-- De Morgan expression for relative meet:
$x \sqcap_z y = (x^{\mathrm{c}_z} \sqcup y^{\mathrm{c}_z})^{\mathrm{c}_z}$. -/
theorem relInf_eq_relCompl_sup_relCompl (z x y : A) :
    relInf z x y = relCompl z (relCompl z x ⊔ relCompl z y) := by
  let _ : BooleanAlgebra (Set.Ici z) := iciBooleanAlgebra z
  let ux : Set.Ici z := ⟨x ⊔ z, le_sup_right⟩
  let uy : Set.Ici z := ⟨y ⊔ z, le_sup_right⟩
  have hB : ux ⊓ uy = (uxᶜ ⊔ uyᶜ)ᶜ := by rw [compl_sup, compl_compl, compl_compl]
  have hv := congrArg Subtype.val hB
  rw [iciBooleanAlgebra_coe_compl, iciBooleanAlgebra_coe_sup,
    iciBooleanAlgebra_coe_compl, iciBooleanAlgebra_coe_compl] at hv
  change relInf z x y = relCompl z (relCompl z (x ⊔ z) ⊔ relCompl z (y ⊔ z)) at hv
  rwa [relCompl_sup_self, relCompl_sup_self] at hv

/-- Non-contradiction for relative complement: $x \sqcap_z x^{\mathrm{c}_z} = z$. -/
@[simp, grind =] theorem relInf_relCompl (z x : A) : relInf z x (relCompl z x) = z := by
  let _ : BooleanAlgebra (Set.Ici z) := iciBooleanAlgebra z
  let u : Set.Ici z := ⟨x ⊔ z, le_sup_right⟩
  have h1 : (⟨relCompl z x ⊔ z, le_sup_right⟩ : Set.Ici z) = uᶜ :=
    Subtype.ext (sup_eq_left.mpr (le_relCompl z x))
  rw [relInf_def, h1, inf_compl_eq_bot, iciBooleanAlgebra_coe_bot]

/-- Commuted non-contradiction for relative complement: $x^{\mathrm{c}_z} \sqcap_z x = z$. -/
@[simp, grind =] theorem relCompl_relInf_self (z x : A) : relInf z (relCompl z x) x = z := by
  rw [relInf_comm, relInf_relCompl]

private theorem booleanAlgebra_compl_unique {α : Type*} [BooleanAlgebra α] {x c : α}
    (hsup : x ⊔ c = ⊤) (hinf : x ⊓ c = ⊥) : c = xᶜ :=
  le_antisymm
    (calc c = c ⊓ (x ⊔ xᶜ) := by rw [sup_compl_eq_top, inf_top_eq]
      _ = (c ⊓ x) ⊔ (c ⊓ xᶜ) := inf_sup_left _ _ _
      _ = c ⊓ xᶜ := by rw [inf_comm c x, hinf, bot_sup_eq]
      _ ≤ xᶜ := inf_le_right)
    (calc xᶜ = xᶜ ⊓ (x ⊔ c) := by rw [hsup, inf_top_eq]
      _ = (xᶜ ⊓ x) ⊔ (xᶜ ⊓ c) := inf_sup_left _ _ _
      _ = xᶜ ⊓ c := by rw [compl_inf_eq_bot, bot_sup_eq]
      _ ≤ c := inf_le_right)

/-- Uniqueness of relative complements inside $\uparrow z$: if $z \le x$, $z \le c$,
$x \sqcup c = \top$, and $x \sqcap_z c = z$, then $c = x^{\mathrm{c}_z}$. -/
theorem relCompl_unique {z x c : A} (hzx : z ≤ x) (hzc : z ≤ c)
    (hsup : x ⊔ c = ⊤) (hinf : relInf z x c = z) : c = relCompl z x := by
  let _ : BooleanAlgebra (Set.Ici z) := iciBooleanAlgebra z
  let ux : Set.Ici z := ⟨x, hzx⟩
  let uc : Set.Ici z := ⟨c, hzc⟩
  have heq : uc = uxᶜ := @booleanAlgebra_compl_unique _ (iciBooleanAlgebra z) ux uc
    (Subtype.ext (by rw [iciBooleanAlgebra_coe_sup, iciBooleanAlgebra_coe_top]; exact hsup))
    (Subtype.ext (by rw [iciBooleanAlgebra_coe_inf, iciBooleanAlgebra_coe_bot]; exact hinf))
  have hv := congrArg Subtype.val heq
  rwa [iciBooleanAlgebra_coe_compl] at hv

private theorem booleanAlgebra_le_of_le_and_le_compl_sup {α : Type*} [BooleanAlgebra α]
    {u w y : α} (huw : u ≤ w) (huc : u ≤ wᶜ ⊔ y) : u ≤ y :=
  calc u ≤ w ⊓ (wᶜ ⊔ y) := le_inf huw huc
    _ = (w ⊓ wᶜ) ⊔ (w ⊓ y) := inf_sup_left _ _ _
    _ = w ⊓ y := by rw [inf_compl_eq_bot, bot_sup_eq]
    _ ≤ y := inf_le_right

/-- **Nested principal-filter coherence**: if $z \le y \le w$, the complement of $w$ in
$\uparrow y$ equals $w^{\mathrm{c}_z} \sqcup y$. -/
theorem relCompl_of_le {z y w : A} (hzy : z ≤ y) (hyw : y ≤ w) :
    relCompl y w = relCompl z w ⊔ y := by
  symm
  refine relCompl_unique hyw le_sup_right ?_ ?_
  · calc w ⊔ (relCompl z w ⊔ y) = (w ⊔ relCompl z w) ⊔ y := (sup_assoc _ _ _).symm
      _ = ⊤ ⊔ y := by rw [sup_relCompl]
      _ = ⊤ := top_sup_eq _
  · apply le_antisymm _ (le_relInf_self y w (relCompl z w ⊔ y))
    let _ : BooleanAlgebra (Set.Ici z) := iciBooleanAlgebra z
    let uw : Set.Ici z := ⟨w, le_trans hzy hyw⟩
    let uy : Set.Ici z := ⟨y, hzy⟩
    let uu : Set.Ici z :=
      ⟨relInf y w (relCompl z w ⊔ y), le_trans hzy (le_relInf_self y w (relCompl z w ⊔ y))⟩
    have huw : @LE.le _ (iciBooleanAlgebra z).toLE uu uw :=
      (ici_le_iff uu uw).mpr (relInf_le_left hyw _)
    have huc : @LE.le _ (iciBooleanAlgebra z).toLE uu (uwᶜ ⊔ uy) := by
      refine (ici_le_iff uu _).mpr ?_
      rw [iciBooleanAlgebra_coe_sup, iciBooleanAlgebra_coe_compl]
      exact relInf_le_right w le_sup_right
    exact (ici_le_iff uu uy).mp
      (@booleanAlgebra_le_of_le_and_le_compl_sup _ (iciBooleanAlgebra z) uu uw uy huw huc)

/-- In $\uparrow z$, joining with $y \ge z$ absorbs $y$ into the complement:
$(x \sqcup y)^{\mathrm{c}_z} \sqcup y = x^{\mathrm{c}_z} \sqcup y$. -/
theorem relCompl_sup_of_le {z y : A} (hzy : z ≤ y) (x : A) :
    relCompl z (x ⊔ y) ⊔ y = relCompl z x ⊔ y := by
  let _ : BooleanAlgebra (Set.Ici z) := iciBooleanAlgebra z
  let ux : Set.Ici z := ⟨x ⊔ z, le_sup_right⟩
  let uy : Set.Ici z := ⟨y, hzy⟩
  have hB : (ux ⊔ uy)ᶜ ⊔ uy = uxᶜ ⊔ uy := by
    rw [compl_sup, sup_inf_right, compl_sup_eq_top, inf_top_eq]
  have hv := congrArg Subtype.val hB
  rw [iciBooleanAlgebra_coe_sup, iciBooleanAlgebra_coe_compl, iciBooleanAlgebra_coe_sup,
    iciBooleanAlgebra_coe_sup, iciBooleanAlgebra_coe_compl] at hv
  have hxy : (x ⊔ z) ⊔ y = x ⊔ y := by rw [sup_assoc, sup_eq_right.mpr hzy]
  change relCompl z ((x ⊔ z) ⊔ y) ⊔ y = relCompl z (x ⊔ z) ⊔ y at hv
  rwa [hxy, relCompl_sup_self] at hv

/-! ### Abbott's implication polynomial and induced implication algebras -/

/-- Abbott's implication polynomial on a semi-Boolean algebra:
$x \cdot y := (x \sqcup y)^{\mathrm{c}_y}$, the Boolean complement of $x \sqcup y$ in the
principal filter $\uparrow y$. -/
@[expose] def imp (x y : A) : A := relCompl y (x ⊔ y)

/-- Definitional formula for `SemiBooleanAlgebra.imp`: $x \cdot y = (x \sqcup y)^{\mathrm{c}_y}$. -/
theorem imp_def (x y : A) : imp x y = relCompl y (x ⊔ y) := rfl

/-- `SemiBooleanAlgebra.imp` coincides with `relCompl y x` via totalization. -/
theorem imp_eq_relCompl (x y : A) : imp x y = relCompl y x := relCompl_sup_self y x

/-- Weakening law: $y \le x \cdot y$ for all $x, y \in A$. -/
theorem le_imp (x y : A) : y ≤ imp x y := le_relCompl y (x ⊔ y)

/-- Diagonal evaluation: $x \cdot x = \top$. -/
@[simp, grind =] theorem imp_self (x : A) : imp x x = ⊤ := by rw [imp_eq_relCompl, relCompl_self]

/-- Right absorption by $\top$: $x \cdot \top = \top$. -/
@[simp, grind =] theorem imp_top (x : A) : imp x ⊤ = ⊤ := by rw [imp_def, sup_top_eq, relCompl_self]

/-- Left identity law for $\top$: $\top \cdot x = x$. -/
@[simp, grind =] theorem top_imp (x : A) : imp ⊤ x = x := by rw [imp_def, top_sup_eq, relCompl_top]

/-- Fundamental material-implication formula above any lower bound $z \le y$:
$x \cdot y = x^{\mathrm{c}_z} \sqcup y$ for all $x \in A$. -/
theorem imp_eq_relCompl_sup {z y : A} (hzy : z ≤ y) (x : A) : imp x y = relCompl z x ⊔ y := by
  rw [imp_def, relCompl_of_le hzy le_sup_right, relCompl_sup_of_le hzy x]

/-- Contraction law for `SemiBooleanAlgebra.imp`: $(x \cdot y) \cdot x = x$. -/
theorem imp_contraction (x y : A) : imp (imp x y) x = x := by
  have htop : imp x y ⊔ x = ⊤ :=
    calc imp x y ⊔ x = (imp x y ⊔ y) ⊔ x := by rw [sup_eq_left.mpr (le_imp x y)]
      _ = imp x y ⊔ (x ⊔ y) := by rw [sup_assoc, sup_comm y x]
      _ = relCompl y (x ⊔ y) ⊔ (x ⊔ y) := rfl
      _ = ⊤ := relCompl_sup y (x ⊔ y)
  rw [imp_def, htop, relCompl_top]

/-- Derived join evaluation: $(x \cdot y) \cdot y = x \sqcup y$. -/
theorem imp_imp_eq_sup (x y : A) : imp (imp x y) y = x ⊔ y := by
  rw [imp_eq_relCompl, imp_def, relCompl_relCompl_of_le le_sup_right]

/-- Quasi-commutativity law: $(x \cdot y) \cdot y = (y \cdot x) \cdot x$. -/
theorem imp_quasi_comm (x y : A) : imp (imp x y) y = imp (imp y x) x := by
  rw [imp_imp_eq_sup, imp_imp_eq_sup, sup_comm]

/-- Exchange law: $x \cdot (y \cdot z) = y \cdot (x \cdot z)$. -/
theorem imp_exchange (x y z : A) : imp x (imp y z) = imp y (imp x z) := by
  rw [imp_eq_relCompl_sup (le_imp y z) x, imp_eq_relCompl_sup (le_imp x z) y,
    imp_eq_relCompl y z, imp_eq_relCompl x z, sup_comm]

/-- Order characterization via `SemiBooleanAlgebra.imp`: $x \cdot y = \top$ iff $x \le y$. -/
theorem imp_eq_top_iff (x y : A) : imp x y = ⊤ ↔ x ≤ y :=
  ⟨fun h ↦ by
    have hs := imp_imp_eq_sup x y
    rw [h, top_imp] at hs
    exact sup_eq_right.mp hs.symm,
   fun hxy ↦ by rw [imp_def, sup_eq_right.mpr hxy, relCompl_self]⟩

/-- Every `SemiBooleanAlgebra` induces an `ImplicationAlgebra` via Abbott's polynomial
$x \cdot y := (x \sqcup y)^{\mathrm{c}_y}$. Registered as an `@[instance_reducible] def` (not a
global instance) to avoid typeclass diamonds. -/
@[expose, instance_reducible]
def toImplicationAlgebra : ImplicationAlgebra A where
  imp := imp
  imp_contraction := imp_contraction
  imp_quasi_comm := imp_quasi_comm
  imp_exchange := imp_exchange

/-- Evaluation of `ImplicationAlgebra.imp` on `SemiBooleanAlgebra.toImplicationAlgebra`. -/
@[simp, grind =] theorem toImplicationAlgebra_imp (x y : A) :
    @ImplicationAlgebra.imp A toImplicationAlgebra x y = imp x y := rfl

/-- On `SemiBooleanAlgebra.toImplicationAlgebra`, `ImplicationAlgebra.impLe` coincides with $\le$.
(Tagged `@[grind =]` rather than `@[simp]` to stay `simpNF`-clean with `impLe_iff`.) -/
@[grind =] theorem toImplicationAlgebra_impLe_iff (x y : A) :
    @ImplicationAlgebra.impLe A toImplicationAlgebra x y ↔ x ≤ y := by
  rw [@ImplicationAlgebra.impLe_iff A toImplicationAlgebra, toImplicationAlgebra_imp,
    toImplicationAlgebra_imp, imp_self, imp_eq_top_iff]

/-- On `SemiBooleanAlgebra.toImplicationAlgebra`, `impSup` coincides with $\sqcup$. -/
@[simp, grind =] theorem toImplicationAlgebra_impSup (x y : A) :
    @ImplicationAlgebra.impSup A toImplicationAlgebra x y = x ⊔ y := by
  rw [@ImplicationAlgebra.impSup_def A toImplicationAlgebra, toImplicationAlgebra_imp,
    toImplicationAlgebra_imp, imp_imp_eq_sup]

/-- On `SemiBooleanAlgebra.toImplicationAlgebra`, `impCompl` coincides with `relCompl`. -/
@[simp, grind =] theorem toImplicationAlgebra_impCompl (z x : A) :
    @ImplicationAlgebra.impCompl A toImplicationAlgebra z x = relCompl z x := by
  rw [@ImplicationAlgebra.impCompl_def A toImplicationAlgebra, toImplicationAlgebra_imp,
    imp_eq_relCompl]

/-- On `SemiBooleanAlgebra.toImplicationAlgebra`, `impInf` coincides with `relInf`. -/
@[simp, grind =] theorem toImplicationAlgebra_impInf (z x y : A) :
    @ImplicationAlgebra.impInf A toImplicationAlgebra z x y = relInf z x y := by
  rw [@ImplicationAlgebra.impInf_eq_impCompl_impSup_impCompl A toImplicationAlgebra,
    toImplicationAlgebra_impCompl, toImplicationAlgebra_impSup,
    toImplicationAlgebra_impCompl, toImplicationAlgebra_impCompl,
    relInf_eq_relCompl_sup_relCompl]

/-- On `SemiBooleanAlgebra.toImplicationAlgebra`, `ImplicationAlgebra.topElem` equals $\top$. -/
@[simp, grind =] theorem toImplicationAlgebra_topElem :
    @ImplicationAlgebra.topElem A toImplicationAlgebra ⟨⊤⟩ = ⊤ := by
  have h := @ImplicationAlgebra.imp_self A toImplicationAlgebra ⟨⊤⟩ ⊤
  rw [toImplicationAlgebra_imp, imp_self] at h
  exact h.symm

/-- Every principal filter `Set.Ici z` of a semi-Boolean algebra carries an `ImplicationAlgebra`
structure under $(x, y) \mapsto (x \sqcup y)^{\mathrm{c}_y} = x^{\mathrm{c}_z} \sqcup y$,
coinciding with `BooleanAlgebra.toImplicationAlgebra` on `iciBooleanAlgebra z`. -/
@[expose, instance_reducible]
def iciImplicationAlgebra (z : A) : ImplicationAlgebra (Set.Ici z) where
  imp x y := ⟨relCompl z x.1 ⊔ y.1, le_trans y.2 le_sup_right⟩
  imp_contraction x y := Subtype.ext <| by
    change relCompl z (relCompl z x.1 ⊔ y.1) ⊔ x.1 = x.1
    rw [← imp_eq_relCompl_sup x.2, ← imp_eq_relCompl_sup y.2, imp_contraction]
  imp_quasi_comm x y := Subtype.ext <| by
    change relCompl z (relCompl z x.1 ⊔ y.1) ⊔ y.1 = relCompl z (relCompl z y.1 ⊔ x.1) ⊔ x.1
    rw [← imp_eq_relCompl_sup y.2, ← imp_eq_relCompl_sup y.2,
      ← imp_eq_relCompl_sup x.2, ← imp_eq_relCompl_sup x.2, imp_quasi_comm]
  imp_exchange x y w := Subtype.ext <| by
    change relCompl z x.1 ⊔ (relCompl z y.1 ⊔ w.1) = relCompl z y.1 ⊔ (relCompl z x.1 ⊔ w.1)
    rw [sup_left_comm]

/-- Evaluation of `iciImplicationAlgebra z` in terms of `relCompl z`. -/
@[simp, grind =] theorem iciImplicationAlgebra_imp_coe (z : A) (x y : Set.Ici z) :
    (@ImplicationAlgebra.imp _ (iciImplicationAlgebra z) x y).1 = relCompl z x.1 ⊔ y.1 := rfl

/-- On `Set.Ici z`, `iciImplicationAlgebra z` agrees with `SemiBooleanAlgebra.imp`. -/
theorem iciImplicationAlgebra_imp_coe_eq_imp (z : A) (x y : Set.Ici z) :
    (@ImplicationAlgebra.imp _ (iciImplicationAlgebra z) x y).1 = imp x.1 y.1 :=
  (imp_eq_relCompl_sup y.2 x.1).symm

/-- `iciImplicationAlgebra z` coincides strictly with `BooleanAlgebra.toImplicationAlgebra`
applied to `iciBooleanAlgebra z`. -/
theorem iciImplicationAlgebra_eq_toImplicationAlgebra (z : A) :
    iciImplicationAlgebra z =
      @BooleanAlgebra.toImplicationAlgebra (Set.Ici z) (iciBooleanAlgebra z) := by
  refine ImplicationAlgebra.ext fun x y ↦ Subtype.ext ?_
  rw [iciImplicationAlgebra_imp_coe,
    @BooleanAlgebra.toImplicationAlgebra_imp (Set.Ici z) (iciBooleanAlgebra z),
    iciBooleanAlgebra_coe_sup, iciBooleanAlgebra_coe_compl]

/-- Whenever $z \ne \top$, the relative NOR operation $(x, y) \mapsto (x \sqcup y)^{\mathrm{c}_z}$
on $\uparrow z$ fails contraction at $x = y = \top$, and hence does not define an
`ImplicationAlgebra` on `Set.Ici z`. -/
theorem not_implicationAlgebra_relNor_of_ne_top {z : A} (hz : z ≠ ⊤) :
    ¬ ∃ I : ImplicationAlgebra (Set.Ici z),
      ∀ x y : Set.Ici z,
        (@ImplicationAlgebra.imp _ I x y).1 = relCompl z (x.1 ⊔ y.1) := by
  rintro ⟨I, hI⟩
  let t : Set.Ici z := ⟨⊤, le_top⟩
  have hc := congrArg Subtype.val (@ImplicationAlgebra.imp_contraction _ I t t)
  rw [hI, hI] at hc
  simp only [t, sup_idem, relCompl_top, sup_top_eq] at hc
  exact hz hc

end Basic

end SemiBooleanAlgebra

/-! ### Bridge from `BooleanAlgebra` -/

namespace BooleanAlgebra

variable {B : Type*} [BooleanAlgebra B]

/-- The canonical `BooleanAlgebra` structure on the principal filter `Set.Ici z` of a
`BooleanAlgebra` $B$, with relative complement $x^{\mathrm{c}_z} = x^{\mathrm{c}} \sqcup z$. -/
@[expose, instance_reducible]
def iciBooleanAlgebra (z : B) : BooleanAlgebra (Set.Ici z) where
  __ := Subtype.partialOrder (· ∈ Set.Ici z)
  sup x y := ⟨x.1 ⊔ y.1, le_trans x.2 le_sup_left⟩
  le_sup_left _ _ := le_sup_left
  le_sup_right _ _ := le_sup_right
  sup_le _ _ _ := sup_le
  inf x y := ⟨x.1 ⊓ y.1, le_inf x.2 y.2⟩
  inf_le_left _ _ := inf_le_left
  inf_le_right _ _ := inf_le_right
  le_inf _ _ _ := le_inf
  le_sup_inf x y w := @le_sup_inf B _ x.1 y.1 w.1
  compl x := ⟨x.1ᶜ ⊔ z, le_sup_right⟩
  bot := ⟨z, le_rfl⟩
  bot_le x := x.2
  top := ⟨⊤, _root_.le_top⟩
  le_top _ := _root_.le_top
  sdiff x y := ⟨x.1 ⊓ (y.1ᶜ ⊔ z), le_inf x.2 le_sup_right⟩
  himp x y := ⟨y.1 ⊔ (x.1ᶜ ⊔ z), le_trans y.2 le_sup_left⟩
  inf_compl_le_bot x := by
    change x.1 ⊓ (x.1ᶜ ⊔ z) ≤ z
    rw [inf_sup_left, inf_compl_eq_bot, bot_sup_eq]; exact inf_le_right
  top_le_sup_compl x := by
    change ⊤ ≤ x.1 ⊔ (x.1ᶜ ⊔ z)
    rw [← sup_assoc, sup_compl_eq_top, top_sup_eq]
  sdiff_eq _ _ := rfl
  himp_eq _ _ := rfl

/-- Every `BooleanAlgebra` induces a `SemiBooleanAlgebra` sharing its `SemilatticeSup` and
`OrderTop` definitionally. Registered as an `@[instance_reducible] def` (not a global instance)
to avoid typeclass diamonds. -/
@[expose, instance_reducible]
def toSemiBooleanAlgebra : SemiBooleanAlgebra B where
  __ := (inferInstance : SemilatticeSup B)
  __ := (inferInstance : OrderTop B)
  iciBooleanAlgebra := iciBooleanAlgebra
  iciBooleanAlgebra_le_iff _ _ _ := Iff.rfl

/-- Evaluation of `SemiBooleanAlgebra.relCompl` on `BooleanAlgebra.toSemiBooleanAlgebra`. -/
@[simp, grind =] theorem toSemiBooleanAlgebra_relCompl (z x : B) :
    @SemiBooleanAlgebra.relCompl B toSemiBooleanAlgebra z x = xᶜ ⊔ z := by
  change (x ⊔ z)ᶜ ⊔ z = xᶜ ⊔ z
  rw [compl_sup, sup_inf_right, compl_sup_eq_top, inf_top_eq]

/-- Evaluation of `SemiBooleanAlgebra.relInf` on `BooleanAlgebra.toSemiBooleanAlgebra`. -/
@[simp, grind =] theorem toSemiBooleanAlgebra_relInf (z x y : B) :
    @SemiBooleanAlgebra.relInf B toSemiBooleanAlgebra z x y = (x ⊓ y) ⊔ z := by
  change (x ⊔ z) ⊓ (y ⊔ z) = (x ⊓ y) ⊔ z
  rw [← sup_inf_right]

/-- Evaluation of `SemiBooleanAlgebra.imp` on `BooleanAlgebra.toSemiBooleanAlgebra`. -/
@[simp, grind =] theorem toSemiBooleanAlgebra_imp (x y : B) :
    @SemiBooleanAlgebra.imp B toSemiBooleanAlgebra x y = xᶜ ⊔ y := by
  rw [@SemiBooleanAlgebra.imp_eq_relCompl B toSemiBooleanAlgebra, toSemiBooleanAlgebra_relCompl]

/-- Compatibility triangle: converting a `BooleanAlgebra` to an `ImplicationAlgebra` via
`SemiBooleanAlgebra` agrees strictly with `BooleanAlgebra.toImplicationAlgebra`. -/
theorem toImplicationAlgebra_toSemiBooleanAlgebra_eq :
    @SemiBooleanAlgebra.toImplicationAlgebra B toSemiBooleanAlgebra = toImplicationAlgebra := by
  refine ImplicationAlgebra.ext fun x y ↦ ?_
  rw [@SemiBooleanAlgebra.toImplicationAlgebra_imp B toSemiBooleanAlgebra,
    toSemiBooleanAlgebra_imp, toImplicationAlgebra_imp]

end BooleanAlgebra

/-! ### Bridge from `ImplicationAlgebra` and strict round-trip equivalence -/

namespace ImplicationAlgebra

variable {A : Type*} [ImplicationAlgebra A] [Nonempty A]

/-- Every nonempty `ImplicationAlgebra` induces a `SemiBooleanAlgebra` whose underlying
join-semilattice and top element are `toSemilatticeSup` and `toOrderTop`, and whose principal
filters carry `ImplicationAlgebra.iciBooleanAlgebra`. Registered as an `@[instance_reducible] def`
(not a global instance) to avoid typeclass diamonds. -/
@[expose, instance_reducible]
noncomputable def toSemiBooleanAlgebra : SemiBooleanAlgebra A where
  __ := toSemilatticeSup
  __ := toOrderTop
  iciBooleanAlgebra := iciBooleanAlgebra
  iciBooleanAlgebra_le_iff _ x y :=
    (iciBooleanAlgebra_le_iff_impLe x y).trans (toPartialOrder_le_iff x.1 y.1).symm

/-- Order characterization of `ImplicationAlgebra.toSemiBooleanAlgebra`. -/
@[grind =] theorem toSemiBooleanAlgebra_le_iff (x y : A) :
    @LE.le A toSemiBooleanAlgebra.toLE x y ↔ impLe x y := toPartialOrder_le_iff x y

/-- Join evaluation of `ImplicationAlgebra.toSemiBooleanAlgebra`. -/
@[simp, grind =] theorem toSemiBooleanAlgebra_sup (x y : A) :
    @Max.max A toSemiBooleanAlgebra.toMax x y = impSup x y := toSemilatticeSup_sup x y

/-- Top element of `ImplicationAlgebra.toSemiBooleanAlgebra`. -/
@[simp, grind =] theorem toSemiBooleanAlgebra_top :
    @Top.top A toSemiBooleanAlgebra.toTop = topElem A := toOrderTop_top

/-- Principal-filter Boolean algebra of `ImplicationAlgebra.toSemiBooleanAlgebra`. -/
theorem toSemiBooleanAlgebra_iciBooleanAlgebra (z : A) :
    @SemiBooleanAlgebra.iciBooleanAlgebra A toSemiBooleanAlgebra z = iciBooleanAlgebra z := rfl

/-- Evaluation of `SemiBooleanAlgebra.relCompl` on `ImplicationAlgebra.toSemiBooleanAlgebra`. -/
@[simp, grind =] theorem toSemiBooleanAlgebra_relCompl (z x : A) :
    @SemiBooleanAlgebra.relCompl A toSemiBooleanAlgebra z x = impCompl z x := by
  rw [@SemiBooleanAlgebra.relCompl_def A toSemiBooleanAlgebra,
    toSemiBooleanAlgebra_iciBooleanAlgebra, iciBooleanAlgebra_coe_compl]
  dsimp only
  rw [toSemiBooleanAlgebra_sup, impCompl_impSup_self]

/-- Evaluation of `SemiBooleanAlgebra.relInf` on `ImplicationAlgebra.toSemiBooleanAlgebra`. -/
@[simp, grind =] theorem toSemiBooleanAlgebra_relInf (z x y : A) :
    @SemiBooleanAlgebra.relInf A toSemiBooleanAlgebra z x y = impInf z x y := by
  rw [@SemiBooleanAlgebra.relInf_def A toSemiBooleanAlgebra,
    toSemiBooleanAlgebra_iciBooleanAlgebra, iciBooleanAlgebra_coe_inf]
  dsimp only
  rw [toSemiBooleanAlgebra_sup, toSemiBooleanAlgebra_sup, impInf_eq_impCompl_impSup_impCompl,
    impCompl_impSup_self, impCompl_impSup_self, ← impInf_eq_impCompl_impSup_impCompl]

/-- Evaluation of `SemiBooleanAlgebra.imp` on `ImplicationAlgebra.toSemiBooleanAlgebra`. -/
@[simp, grind =] theorem toSemiBooleanAlgebra_imp (x y : A) :
    @SemiBooleanAlgebra.imp A toSemiBooleanAlgebra x y = imp x y := by
  rw [@SemiBooleanAlgebra.imp_eq_relCompl A toSemiBooleanAlgebra,
    toSemiBooleanAlgebra_relCompl, impCompl_def]

/-- Round-trip identity: converting a nonempty `ImplicationAlgebra` to a `SemiBooleanAlgebra` and
back recovers the exact original `ImplicationAlgebra`. -/
theorem toImplicationAlgebra_toSemiBooleanAlgebra :
    @SemiBooleanAlgebra.toImplicationAlgebra A toSemiBooleanAlgebra = ‹ImplicationAlgebra A› := by
  refine ImplicationAlgebra.ext fun x y ↦ ?_
  rw [@SemiBooleanAlgebra.toImplicationAlgebra_imp A toSemiBooleanAlgebra,
    toSemiBooleanAlgebra_imp]

end ImplicationAlgebra

namespace SemiBooleanAlgebra

variable {A : Type*} [SemiBooleanAlgebra A]

/-- Componentwise round-trip order agreement. -/
theorem toSemiBooleanAlgebra_toImplicationAlgebra_impLe_iff (x y : A) :
    @LE.le A (@ImplicationAlgebra.toSemiBooleanAlgebra A toImplicationAlgebra ⟨⊤⟩).toLE x y ↔
      x ≤ y := by
  rw [@ImplicationAlgebra.toSemiBooleanAlgebra_le_iff A toImplicationAlgebra ⟨⊤⟩,
    toImplicationAlgebra_impLe_iff]

/-- Componentwise round-trip join agreement. -/
theorem toSemiBooleanAlgebra_toImplicationAlgebra_sup (x y : A) :
    @Max.max A (@ImplicationAlgebra.toSemiBooleanAlgebra A toImplicationAlgebra ⟨⊤⟩).toMax x y =
      x ⊔ y := by
  rw [@ImplicationAlgebra.toSemiBooleanAlgebra_sup A toImplicationAlgebra ⟨⊤⟩,
    toImplicationAlgebra_impSup]

/-- Componentwise round-trip top agreement. -/
theorem toSemiBooleanAlgebra_toImplicationAlgebra_top :
    @Top.top A (@ImplicationAlgebra.toSemiBooleanAlgebra A toImplicationAlgebra ⟨⊤⟩).toTop = ⊤ := by
  rw [@ImplicationAlgebra.toSemiBooleanAlgebra_top A toImplicationAlgebra ⟨⊤⟩,
    toImplicationAlgebra_topElem]

/-- Componentwise round-trip relative complement agreement. -/
theorem toSemiBooleanAlgebra_toImplicationAlgebra_relCompl (z x : A) :
    @relCompl A (@ImplicationAlgebra.toSemiBooleanAlgebra A toImplicationAlgebra ⟨⊤⟩) z x =
      relCompl z x := by
  rw [@ImplicationAlgebra.toSemiBooleanAlgebra_relCompl A toImplicationAlgebra ⟨⊤⟩,
    toImplicationAlgebra_impCompl]

/-- Componentwise round-trip relative meet agreement. -/
theorem toSemiBooleanAlgebra_toImplicationAlgebra_relInf (z x y : A) :
    @relInf A (@ImplicationAlgebra.toSemiBooleanAlgebra A toImplicationAlgebra ⟨⊤⟩) z x y =
      relInf z x y := by
  rw [@ImplicationAlgebra.toSemiBooleanAlgebra_relInf A toImplicationAlgebra ⟨⊤⟩,
    toImplicationAlgebra_impInf]

/-- Round-trip identity: converting a `SemiBooleanAlgebra` to an `ImplicationAlgebra` and back
recovers the exact original `SemiBooleanAlgebra` structure. -/
theorem toSemiBooleanAlgebra_toImplicationAlgebra_eq :
    @ImplicationAlgebra.toSemiBooleanAlgebra A toImplicationAlgebra ⟨⊤⟩ =
      ‹SemiBooleanAlgebra A› :=
  SemiBooleanAlgebra.ext toSemiBooleanAlgebra_toImplicationAlgebra_impLe_iff

/-- Abbott's canonical bijection between `SemiBooleanAlgebra` structures and `ImplicationAlgebra`
structures on any nonempty carrier `A`. -/
@[expose]
noncomputable def equivImplicationAlgebra (A : Type*) [Nonempty A] :
    SemiBooleanAlgebra A ≃ ImplicationAlgebra A where
  toFun S := @toImplicationAlgebra A S
  invFun I := @ImplicationAlgebra.toSemiBooleanAlgebra A I ‹Nonempty A›
  left_inv S := by
    let _ : SemiBooleanAlgebra A := S
    exact SemiBooleanAlgebra.ext fun x y ↦ by
      rw [@ImplicationAlgebra.toSemiBooleanAlgebra_le_iff A toImplicationAlgebra ‹Nonempty A›,
        toImplicationAlgebra_impLe_iff]
  right_inv I := @ImplicationAlgebra.toImplicationAlgebra_toSemiBooleanAlgebra A I ‹Nonempty A›

/-- Forward evaluation of `SemiBooleanAlgebra.equivImplicationAlgebra`. -/
@[simp, grind =] theorem equivImplicationAlgebra_apply {A : Type*} [Nonempty A]
    (S : SemiBooleanAlgebra A) :
    equivImplicationAlgebra A S = @toImplicationAlgebra A S := rfl

/-- Inverse evaluation of `SemiBooleanAlgebra.equivImplicationAlgebra`. -/
@[simp, grind =] theorem equivImplicationAlgebra_symm_apply {A : Type*} [Nonempty A]
    (I : ImplicationAlgebra A) :
    (equivImplicationAlgebra A).symm I =
      @ImplicationAlgebra.toSemiBooleanAlgebra A I ‹Nonempty A› := rfl

end SemiBooleanAlgebra

namespace BooleanAlgebra

variable {B : Type*} [BooleanAlgebra B]

/-- Compatibility triangle: converting a `BooleanAlgebra` to a `SemiBooleanAlgebra` via
`ImplicationAlgebra` agrees strictly with `BooleanAlgebra.toSemiBooleanAlgebra`. -/
theorem toSemiBooleanAlgebra_toImplicationAlgebra_eq :
    @ImplicationAlgebra.toSemiBooleanAlgebra B toImplicationAlgebra ⟨⊥⟩ =
      toSemiBooleanAlgebra :=
  SemiBooleanAlgebra.ext fun x y ↦ by
    rw [@ImplicationAlgebra.toSemiBooleanAlgebra_le_iff B toImplicationAlgebra ⟨⊥⟩,
      toImplicationAlgebra_impLe_iff]

end BooleanAlgebra

/-! ### Positive, non-Boolean, empty, and negative separation witnesses -/

namespace SemiBooleanAlgebra

/-- Positive nontrivial witness: `Bool` carries a `SemiBooleanAlgebra` structure agreeing with
its standard order and having nontrivial relative complementation. -/
theorem exists_nontrivial_semiBooleanAlgebra :
    ∃ S : SemiBooleanAlgebra Bool,
      Nontrivial Bool ∧
      (∀ x y : Bool, @LE.le Bool S.toLE x y ↔ x ≤ y) ∧
      @relCompl Bool S false true = false :=
  ⟨BooleanAlgebra.toSemiBooleanAlgebra, inferInstance, fun _ _ ↦ Iff.rfl, by decide⟩

/-- The empty type admits no `SemiBooleanAlgebra` structure because every semi-Boolean algebra
has a greatest element $\top$. -/
theorem not_nonempty_empty : ¬ Nonempty (SemiBooleanAlgebra Empty) :=
  fun ⟨S⟩ ↦ (@Top.top Empty S.toTop).elim

private def optionBoolImp (x y : Option Bool) : Option Bool :=
  if x = y ∨ y = none then none else y

@[instance_reducible]
private def optionBoolImplicationAlgebra : ImplicationAlgebra (Option Bool) where
  imp := optionBoolImp
  imp_contraction x y := by
    rcases x with _ | (_ | _) <;> rcases y with _ | (_ | _) <;> rfl
  imp_quasi_comm x y := by
    rcases x with _ | (_ | _) <;> rcases y with _ | (_ | _) <;> rfl
  imp_exchange x y z := by
    rcases x with _ | (_ | _) <;> rcases y with _ | (_ | _) <;> rcases z with _ | (_ | _) <;> rfl

/-- Positive non-Boolean witness: the three-element poset `Option Bool` with greatest element
`none` and two incomparable minimal elements `some false` and `some true` carries a
`SemiBooleanAlgebra` structure with no least element, showing that `SemiBooleanAlgebra` is
strictly more general than `BooleanAlgebra`. -/
theorem exists_nontrivial_semiBooleanAlgebra_no_bot :
    ∃ S : SemiBooleanAlgebra (Option Bool),
      Nontrivial (Option Bool) ∧
      ¬ ∃ b : Option Bool, ∀ x : Option Bool, @LE.le _ S.toLE b x := by
  let I := optionBoolImplicationAlgebra
  refine ⟨@ImplicationAlgebra.toSemiBooleanAlgebra _ I ⟨none⟩,
    ⟨⟨none, some false, by decide⟩⟩, ?_⟩
  rintro ⟨b, hb⟩
  have hf := (@ImplicationAlgebra.impLe_iff _ I b (some false)).mp
    ((@ImplicationAlgebra.toSemiBooleanAlgebra_le_iff _ I ⟨none⟩ b (some false)).mp
      (hb (some false)))
  have ht := (@ImplicationAlgebra.impLe_iff _ I b (some true)).mp
    ((@ImplicationAlgebra.toSemiBooleanAlgebra_le_iff _ I ⟨none⟩ b (some true)).mp
      (hb (some true)))
  change optionBoolImp b (some false) = optionBoolImp (some false) (some false) at hf
  change optionBoolImp b (some true) = optionBoolImp (some true) (some true) at ht
  rcases b with _ | (_ | _) <;> simp [optionBoolImp] at hf ht

/-- Negative nontrivial witness: the three-element chain `Fin 3` ($0 < 1 < 2$) is a nontrivial
bounded join-semilattice that admits no `SemiBooleanAlgebra` structure compatible with its
standard order, because `1` has no complement in the principal filter $\uparrow 0 = \{0, 1, 2\}$. -/
theorem exists_nontrivial_not_semiBooleanAlgebra :
    Nontrivial (Fin 3) ∧
    ¬ ∃ S : SemiBooleanAlgebra (Fin 3), ∀ x y : Fin 3, @LE.le (Fin 3) S.toLE x y ↔ x ≤ y := by
  refine ⟨⟨⟨0, 1, by decide⟩⟩, ?_⟩
  rintro ⟨S, hS⟩
  let c : Fin 3 := @relCompl (Fin 3) S 0 1
  have h1c : @Max.max (Fin 3) S.toMax 1 c = @Top.top (Fin 3) S.toTop := @sup_relCompl (Fin 3) S 0 1
  have h2le : ∀ w : Fin 3, @LE.le (Fin 3) S.toLE (@Max.max (Fin 3) S.toMax 1 c) w →
      (2 : Fin 3) ≤ w := fun w hw ↦
    (hS 2 w).mp (@le_trans (Fin 3) S.toPreorder 2 (@Top.top (Fin 3) S.toTop) w
      (@le_top (Fin 3) S.toLE S.toOrderTop 2) (h1c ▸ hw))
  have hc_cases : c ≤ (1 : Fin 3) ∨ c = ⟨2, by decide⟩ := by
    match c with
    | ⟨0, _⟩ => exact Or.inl (Nat.zero_le 1)
    | ⟨1, _⟩ => exact Or.inl (Nat.le_refl 1)
    | ⟨2, _⟩ => exact Or.inr rfl
  rcases hc_cases with hc | hc
  · have hle : @LE.le (Fin 3) S.toLE (@Max.max (Fin 3) S.toMax 1 c) 1 :=
      @sup_le (Fin 3) S.toSemilatticeSup 1 c 1 ((hS 1 1).mpr (by decide)) ((hS c 1).mpr hc)
    exact absurd (h2le 1 hle) (by decide)
  · have h1le : @LE.le (Fin 3) S.toLE 1 (@relInf (Fin 3) S 0 1 c) :=
      @le_relInf (Fin 3) S 0 1 1 c ((hS 1 1).mpr (by decide))
        ((hS 1 c).mpr (by rw [hc]; decide))
    have hmeet : @relInf (Fin 3) S 0 1 c = 0 := @relInf_relCompl (Fin 3) S 0 1
    rw [hmeet] at h1le
    exact absurd ((hS 1 0).mp h1le) (by decide)

end SemiBooleanAlgebra
