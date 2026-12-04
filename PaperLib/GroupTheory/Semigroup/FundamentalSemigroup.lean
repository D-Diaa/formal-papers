module

public import PaperLib.GroupTheory.Semigroup.Fundamental
public import PaperLib.GroupTheory.Semigroup.GreenRelations

/-!
# Fundamental Semigroups

A semigroup $S$ is *fundamental* (also called *$\mathcal{H}$-reduced*) if the only multiplicative
congruence on $S$ contained in Green's $\mathcal{H}$-relation is the equality congruence $\bot$.
This module defines `Semigroup.IsFundamental` for arbitrary semigroups, proves its basic structural
properties (combinatorial semigroups, subsingletons, opposite semigroups, multiplicative
equivalences, and nontrivial groups), and identifies it with `InverseSemigroup.IsFundamental` on
every inverse semigroup.

## Main declarations

- `Semigroup.IsFundamental`, `Semigroup.isFundamental_def`, `Semigroup.isFundamental_iff`:
  fundamental semigroups via congruences contained in Green's $\mathcal{H}$-relation.
- `Semigroup.IsCombinatorial.isFundamental`: every combinatorial ($\mathcal{H}$-trivial) semigroup
  is fundamental.
- `Semigroup.isFundamental_of_subsingleton`: every subsingleton semigroup is fundamental.
- `Semigroup.isFundamental_op_iff`: invariance under passing to the opposite semigroup `Sᵐᵒᵖ`.
- `Semigroup.not_isFundamental_of_group`: no nontrivial group is fundamental.
- `MulEquiv.isFundamental_iff`: invariance under multiplicative equivalences.
- `InverseSemigroup.isFundamental_iff_semigroupIsFundamental`: equivalence with Munn's
  idempotent-separating congruence characterization on inverse semigroups.

## Implementation notes

All proofs use only standard Lean axioms.
-/

public section

namespace Semigroup

/-- A semigroup $S$ is *fundamental* if every multiplicative congruence contained in Green's
$\mathcal{H}$-relation is the equality congruence $\bot$. -/
@[expose] def IsFundamental (S : Type*) [Semigroup S] : Prop :=
  ∀ c : Con S, (∀ ⦃a b : S⦄, c a b → GreenH a b) → c = ⊥

/-- Definitional unfolding of `Semigroup.IsFundamental`. -/
lemma isFundamental_def (S : Type*) [Semigroup S] :
    IsFundamental S = ∀ c : Con S, (∀ ⦃a b : S⦄, c a b → GreenH a b) → c = ⊥ :=
  rfl

/-- Characterization of `Semigroup.IsFundamental`. -/
@[simp, grind =] theorem isFundamental_iff {S : Type*} [Semigroup S] :
    IsFundamental S ↔ ∀ c : Con S, (∀ ⦃a b : S⦄, c a b → GreenH a b) → c = ⊥ :=
  Iff.rfl

/-- Every combinatorial ($\mathcal{H}$-trivial) semigroup is fundamental. -/
theorem IsCombinatorial.isFundamental {S : Type*} [Semigroup S] (hS : IsCombinatorial S) :
    IsFundamental S :=
  fun _ hc ↦ le_bot_iff.mp fun _ _ hab ↦ hS (hc hab)

/-- Every subsingleton semigroup is fundamental. -/
theorem isFundamental_of_subsingleton {S : Type*} [Semigroup S] [Subsingleton S] :
    IsFundamental S :=
  fun _ _ ↦ le_bot_iff.mp fun _ _ _ ↦ Subsingleton.elim _ _

/-- Passing to `MulOpposite` preserves and reflects `Semigroup.IsFundamental`. -/
theorem isFundamental_op_iff {S : Type*} [Semigroup S] :
    IsFundamental Sᵐᵒᵖ ↔ IsFundamental S := by
  let opCon : Con S → Con Sᵐᵒᵖ := fun c ↦
    { r := fun x y ↦ c x.unop y.unop
      iseqv := ⟨fun x ↦ c.refl x.unop, fun h ↦ c.symm h, fun h₁ h₂ ↦ c.trans h₁ h₂⟩
      mul' := fun h₁ h₂ ↦ c.mul h₂ h₁ }
  let unopCon : Con Sᵐᵒᵖ → Con S := fun c ↦
    { r := fun x y ↦ c (MulOpposite.op x) (MulOpposite.op y)
      iseqv := ⟨fun x ↦ c.refl _, fun h ↦ c.symm h, fun h₁ h₂ ↦ c.trans h₁ h₂⟩
      mul' := fun h₁ h₂ ↦ c.mul h₂ h₁ }
  refine ⟨fun h c hc ↦ le_bot_iff.mp fun a b hab ↦ ?_,
    fun h c hc ↦ le_bot_iff.mp fun a b hab ↦ ?_⟩
  · have hbot : opCon c = ⊥ := h (opCon c) fun x y hxy ↦ by
      simpa only [MulOpposite.op_unop] using greenH_op_iff.mpr (hc hxy)
    have hrel : opCon c (MulOpposite.op a) (MulOpposite.op b) := hab
    rw [hbot] at hrel
    exact MulOpposite.op_injective hrel
  · have hbot : unopCon c = ⊥ := h (unopCon c) fun x y hxy ↦ greenH_op_iff.mp (hc hxy)
    have hrel : unopCon c a.unop b.unop := by
      change c (MulOpposite.op a.unop) (MulOpposite.op b.unop)
      simpa only [MulOpposite.op_unop] using hab
    rw [hbot] at hrel
    exact MulOpposite.unop_injective hrel

/-- No nontrivial group is a fundamental semigroup. -/
theorem not_isFundamental_of_group (G : Type*) [Group G] [Nontrivial G] :
    ¬ IsFundamental G := fun h ↦ by
  have htop : (⊤ : Con G) = ⊥ := h ⊤ fun a b _ ↦ Group.greenH a b
  obtain ⟨a, b, hab⟩ := exists_pair_ne G
  have hrel : (⊤ : Con G) a b := trivial
  rw [htop] at hrel
  exact hab hrel

end Semigroup

namespace MulEquiv

/-- Multiplicative equivalences preserve and reflect `Semigroup.IsFundamental`. -/
theorem isFundamental_iff {S T : Type*} [Semigroup S] [Semigroup T] (e : S ≃* T) :
    Semigroup.IsFundamental S ↔ Semigroup.IsFundamental T := by
  refine ⟨fun hS d hd ↦ le_bot_iff.mp fun a b hab ↦ ?_,
    fun hT c hc ↦ le_bot_iff.mp fun a b hab ↦ ?_⟩
  · let cS : Con S :=
      { r := fun x y ↦ d (e x) (e y)
        iseqv := ⟨fun x ↦ d.refl (e x), fun h ↦ d.symm h, fun h₁ h₂ ↦ d.trans h₁ h₂⟩
        mul' := fun h₁ h₂ ↦ by rw [e.map_mul, e.map_mul]; exact d.mul h₁ h₂ }
    have hbot : cS = ⊥ := hS cS fun x y hxy ↦ e.greenH_iff.mp (hd hxy)
    have hrel : cS (e.symm a) (e.symm b) := by
      change d (e (e.symm a)) (e (e.symm b))
      simpa only [apply_symm_apply] using hab
    rw [hbot] at hrel
    exact e.symm.injective hrel
  · let cT : Con T :=
      { r := fun x y ↦ c (e.symm x) (e.symm y)
        iseqv := ⟨fun x ↦ c.refl (e.symm x), fun h ↦ c.symm h, fun h₁ h₂ ↦ c.trans h₁ h₂⟩
        mul' := fun h₁ h₂ ↦ by rw [e.symm.map_mul, e.symm.map_mul]; exact c.mul h₁ h₂ }
    have hbot : cT = ⊥ := hT cT fun x y hxy ↦ e.symm.greenH_iff.mp (hc hxy)
    have hrel : cT (e a) (e b) := by
      change c (e.symm (e a)) (e.symm (e b))
      simpa only [symm_apply_apply] using hab
    rw [hbot] at hrel
    exact e.injective hrel

end MulEquiv

namespace InverseSemigroup

/-- On any inverse semigroup, Munn's notion of fundamentality agrees with
`Semigroup.IsFundamental`. -/
theorem isFundamental_iff_semigroupIsFundamental (S : Type*) [InverseSemigroup S] :
    InverseSemigroup.IsFundamental S ↔ Semigroup.IsFundamental S :=
  InverseSemigroup.isFundamental_iff_forall_le_greenH_eq_bot

end InverseSemigroup

end
