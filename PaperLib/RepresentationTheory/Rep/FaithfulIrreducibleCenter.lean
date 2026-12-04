module

public import PaperLib.RepresentationTheory.Rep.EquivariantEndomorphism
public import Mathlib.Basic.Real.Basic

import TauCeti.RepresentationTheory.Subrepresentation

/-!
# Faithful Irreducible Representations, Central Cyclicity, and Quotient-Conjugate Invariants

Over an arbitrary field `K` (without algebraic closure or finite-dimensionality assumptions),
Schur's division-ring structure on `ρ.endSubring` makes its center `Subring.center ρ.endSubring`
a commutative integral domain. The action of `Subgroup.center G` lands inside the unit group
`(Subring.center ρ.endSubring)ˣ`, yielding a canonical homomorphism
`ρ.centerToEndCenterUnits : Subgroup.center G →* (Subring.center ρ.endSubring)ˣ` whose kernel
is the pullback of `MonoidHom.ker ρ`.

Whenever `Subgroup.center G` is finite (in particular for any finite group `G`), every finite
subgroup of units of an integral domain is cyclic, giving three structural consequences:

1. **Schur's central cyclicity theorem over arbitrary fields**: if `ρ : Representation K G V` is
   irreducible and faithful (equivalently `MonoidHom.ker ρ = ⊥`, or merely
   `Subgroup.center G ⊓ MonoidHom.ker ρ = ⊥`), then `Subgroup.center G` is cyclic.
2. **Non-cyclic center obstruction and central quotient inflation**: if
   `¬ IsCyclic (Subgroup.center G)`, then every irreducible `K`-representation `ρ` satisfies
   `Subgroup.center G ⊓ MonoidHom.ker ρ ≠ ⊥` and therefore inflates from an irreducible
   representation `ρ.quotientOfLeKer hZ` of the proper central quotient `G ⧸ Z`.
3. **Invariants under kernel extension and quotient conjugacy**: over any commutative ring `k`,
   restricting `ρ` to a subgroup `H ≤ G` has the same invariant submodule as restricting to
   `H ⊔ N` for any `N ≤ MonoidHom.ker ρ`, conjugation by `g : G` induces a canonical `k`-linear
   isomorphism between `H`-invariants and `(g H g⁻¹)`-invariants, and subgroups with conjugate
   images in `G ⧸ N` have linearly isomorphic invariant submodules and equal `Module.finrank`.

## Main declarations

* `Representation.apply_mem_endSubring_of_mem_center`,
  `Representation.apply_mem_center_endSubring`, `Representation.centerToEndCenterUnits`,
  `Representation.ker_centerToEndCenterUnits`,
  `Representation.centerToEndCenterUnits_injective_iff`: action of `Subgroup.center G` in the
  center units of `ρ.endSubring`.
* `Representation.quotientOfLeKer`, `Representation.quotientOfLeKer_def`,
  `Representation.quotientOfLeKer_mk`, `Representation.quotientOfLeKer_comp_mk`,
  `Representation.ker_quotientOfLeKer`, `Representation.injective_quotientOfLeKer_iff`,
  `Representation.isIrreducible_quotientOfLeKer_iff`: descent of representations along normal
  subgroups contained in `MonoidHom.ker ρ`.
* `Representation.IsIrreducible.isDomain_center_endSubring`,
  `Representation.IsIrreducible.isCyclic_center_of_center_inf_ker_eq_bot`,
  `Representation.IsIrreducible.isCyclic_center_of_faithful`,
  `Representation.IsIrreducible.isCyclic_center_of_ker_eq_bot`,
  `Representation.IsIrreducible.center_inf_ker_ne_bot_of_not_isCyclic_center`,
  `Representation.IsIrreducible.exists_nontrivial_central_quotient_inflation`: field-independent
  Schur central cyclicity and non-cyclic center inflation obstruction.
* `Representation.invariants_restrict_eq_sup_of_le_ker`,
  `Representation.invariants_quotientOfLeKer_restrict`,
  `Representation.invariantsRestrictConjLinearEquiv`,
  `Representation.rank_invariants_restrict_conj`,
  `Representation.finrank_invariants_restrict_conj`,
  `Representation.rank_invariants_eq_of_quotient_conj`,
  `Representation.finrank_invariants_eq_of_quotient_conj`: invariants of inflated representations
  and conjugate quotient images.
* `Representation.injective_zmodFourRotation`,
  `Representation.isCyclic_center_multiplicative_zmodFour`,
  `Representation.not_isCyclic_center_kleinFour`,
  `Representation.not_faithful_of_isIrreducible_kleinFour`,
  `Representation.not_exists_faithful_isIrreducible_kleinFour_real`,
  `Representation.not_exists_faithful_isIrreducible_kleinFour_rat`: nontrivial positive and
  negative witnesses over `ℚ` and `ℝ`.
-/

public section

namespace Representation

/-! ### Central endomorphisms and center-to-units homomorphism -/

section CentralEndomorphisms

variable {R G V : Type*} [Ring R] [Group G] [AddCommGroup V] [Module R V]

/-- Every central group element `z ∈ Subgroup.center G` acts via a `G`-equivariant endomorphism
`ρ z ∈ ρ.endSubring`. -/
theorem apply_mem_endSubring_of_mem_center (ρ : Representation R G V) {z : G}
    (hz : z ∈ Subgroup.center G) : ρ z ∈ ρ.endSubring := by
  rw [mem_endSubring_iff]
  intro g
  change ρ z * ρ g = ρ g * ρ z
  rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.mp hz g]

/-- Every central group element `z ∈ Subgroup.center G` acts in the center
`Subring.center ρ.endSubring` of the equivariant endomorphism subring. -/
theorem apply_mem_center_endSubring (ρ : Representation R G V) {z : G}
    (hz : z ∈ Subgroup.center G) :
    (⟨ρ z, ρ.apply_mem_endSubring_of_mem_center hz⟩ : ρ.endSubring) ∈
      Subring.center ρ.endSubring := by
  rw [Subring.mem_center_iff]
  intro f
  exact Subtype.ext (mem_endSubring_iff.mp f.2 z)

/-- The canonical group homomorphism `Subgroup.center G →* (Subring.center ρ.endSubring)ˣ` sending
each central element `z ∈ Subgroup.center G` to the invertible central endomorphism `ρ z`. -/
def centerToEndCenterUnits (ρ : Representation R G V) :
    Subgroup.center G →* (Subring.center ρ.endSubring)ˣ where
  toFun z :=
    { val := ⟨⟨ρ z.1, ρ.apply_mem_endSubring_of_mem_center z.2⟩,
        ρ.apply_mem_center_endSubring z.2⟩
      inv := ⟨⟨ρ z⁻¹.1, ρ.apply_mem_endSubring_of_mem_center z⁻¹.2⟩,
        ρ.apply_mem_center_endSubring z⁻¹.2⟩
      val_inv := Subtype.ext <| Subtype.ext <| by
        change ρ z.1 * ρ z.1⁻¹ = 1
        rw [← map_mul, mul_inv_cancel, map_one]
      inv_val := Subtype.ext <| Subtype.ext <| by
        change ρ z.1⁻¹ * ρ z.1 = 1
        rw [← map_mul, inv_mul_cancel, map_one] }
  map_one' := Units.ext <| Subtype.ext <| Subtype.ext <| map_one ρ
  map_mul' z₁ z₂ := Units.ext <| Subtype.ext <| Subtype.ext <| map_mul ρ z₁.1 z₂.1

/-- Underlying `Module.End` evaluation of `Representation.centerToEndCenterUnits`. -/
@[simp, grind =] theorem coe_centerToEndCenterUnits_apply (ρ : Representation R G V)
    (z : Subgroup.center G) :
    (((ρ.centerToEndCenterUnits z : Subring.center ρ.endSubring) : ρ.endSubring) :
      Module.End R V) = ρ z.1 := (rfl)

/-- The kernel of `ρ.centerToEndCenterUnits` is `MonoidHom.ker ρ` pulled back to
`Subgroup.center G`. -/
theorem ker_centerToEndCenterUnits (ρ : Representation R G V) :
    ρ.centerToEndCenterUnits.ker = (MonoidHom.ker ρ).subgroupOf (Subgroup.center G) := by
  ext z
  rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, MonoidHom.mem_ker]
  constructor
  · intro hz
    exact congrArg (fun u : (Subring.center ρ.endSubring)ˣ ↦
      (((u : Subring.center ρ.endSubring) : ρ.endSubring) : Module.End R V)) hz
  · intro hz
    exact Units.ext <| Subtype.ext <| Subtype.ext hz

/-- `ρ.centerToEndCenterUnits` is injective if and only if
`Subgroup.center G ⊓ MonoidHom.ker ρ = ⊥`. -/
theorem centerToEndCenterUnits_injective_iff (ρ : Representation R G V) :
    Function.Injective ρ.centerToEndCenterUnits ↔ Subgroup.center G ⊓ MonoidHom.ker ρ = ⊥ := by
  rw [← MonoidHom.ker_eq_bot_iff, ker_centerToEndCenterUnits, eq_bot_iff, eq_bot_iff]
  constructor
  · intro h g hg
    have hz : (⟨g, hg.1⟩ : Subgroup.center G) ∈ (⊥ : Subgroup (Subgroup.center G)) := h hg.2
    exact Subgroup.mem_bot.mpr (congrArg Subtype.val (Subgroup.mem_bot.mp hz))
  · intro h z hz
    exact Subgroup.mem_bot.mpr (Subtype.ext (Subgroup.mem_bot.mp (h ⟨z.2, hz⟩)))

end CentralEndomorphisms

/-! ### Descent of representations along normal subgroups in the kernel -/

section QuotientOfLeKer

variable {R G V : Type*} [Semiring R] [Group G] [AddCommMonoid V] [Module R V]

/-- Descent of a representation `ρ : Representation R G V` to `G ⧸ N` along a normal subgroup
`N ≤ MonoidHom.ker ρ`. -/
def quotientOfLeKer (ρ : Representation R G V) {N : Subgroup G} [N.Normal]
    (hN : N ≤ MonoidHom.ker ρ) : Representation R (G ⧸ N) V :=
  QuotientGroup.lift N ρ hN

/-- Definitional characterization of `Representation.quotientOfLeKer` via `QuotientGroup.lift`. -/
theorem quotientOfLeKer_def (ρ : Representation R G V) {N : Subgroup G} [N.Normal]
    (hN : N ≤ MonoidHom.ker ρ) :
    ρ.quotientOfLeKer hN = QuotientGroup.lift N ρ hN := (rfl)

/-- Evaluating `ρ.quotientOfLeKer hN` on a coset `(g : G ⧸ N)` recovers `ρ g`. -/
@[simp, grind =] theorem quotientOfLeKer_mk (ρ : Representation R G V) {N : Subgroup G} [N.Normal]
    (hN : N ≤ MonoidHom.ker ρ) (g : G) :
    ρ.quotientOfLeKer hN (g : G ⧸ N) = ρ g := (rfl)

/-- Inflating `ρ.quotientOfLeKer hN` along `QuotientGroup.mk' N` recovers `ρ`. -/
@[simp, grind =] theorem quotientOfLeKer_comp_mk (ρ : Representation R G V) {N : Subgroup G}
    [N.Normal] (hN : N ≤ MonoidHom.ker ρ) :
    (ρ.quotientOfLeKer hN).comp (QuotientGroup.mk' N) = ρ := (rfl)

/-- The kernel of `ρ.quotientOfLeKer hN` is the image of `MonoidHom.ker ρ` in `G ⧸ N`. -/
theorem ker_quotientOfLeKer (ρ : Representation R G V) {N : Subgroup G} [N.Normal]
    (hN : N ≤ MonoidHom.ker ρ) :
    MonoidHom.ker (ρ.quotientOfLeKer hN) = (MonoidHom.ker ρ).map (QuotientGroup.mk' N) :=
  QuotientGroup.ker_lift N ρ hN

/-- The descended representation `ρ.quotientOfLeKer hN` is faithful if and only if
`N = MonoidHom.ker ρ`. -/
theorem injective_quotientOfLeKer_iff (ρ : Representation R G V) {N : Subgroup G} [N.Normal]
    (hN : N ≤ MonoidHom.ker ρ) :
    Function.Injective (ρ.quotientOfLeKer hN) ↔ N = MonoidHom.ker ρ :=
  QuotientGroup.injective_lift_iff (HN := hN)

end QuotientOfLeKer

section QuotientIrreducible

variable {K G V : Type*} [Field K] [Group G] [AddCommGroup V] [Module K V]

/-- A descended representation `ρ.quotientOfLeKer hN` is irreducible if and only if `ρ` is
irreducible. -/
@[simp] theorem isIrreducible_quotientOfLeKer_iff (ρ : Representation K G V) {N : Subgroup G}
    [N.Normal] (hN : N ≤ MonoidHom.ker ρ) :
    (ρ.quotientOfLeKer hN).IsIrreducible ↔ ρ.IsIrreducible := by
  rw [← MonoidHom.isIrreducible_comp_surjective_iff (QuotientGroup.mk' N)
    (QuotientGroup.mk'_surjective N), quotientOfLeKer_comp_mk]

end QuotientIrreducible

/-! ### Schur's central cyclicity theorem and non-cyclic center inflation -/

section SchurCyclicity

variable {K G V : Type*} [Field K] [Group G] [AddCommGroup V] [Module K V]

/-- For an irreducible representation `ρ` over a field `K`, the center `Subring.center ρ.endSubring`
of its equivariant endomorphism subring is an integral domain. -/
theorem IsIrreducible.isDomain_center_endSubring {ρ : Representation K G V}
    (hρ : ρ.IsIrreducible) : IsDomain (Subring.center ρ.endSubring) := by
  have _ : ρ.IsIrreducible := hρ
  have hD := hρ.divisionRingEndSubring
  have _ : Nontrivial ρ.endSubring := hD.toNontrivial
  have _ : Nontrivial (Subring.center ρ.endSubring) :=
    ⟨⟨0, 1, fun h ↦ zero_ne_one (congrArg Subtype.val h)⟩⟩
  have _ : NoZeroDivisors (Subring.center ρ.endSubring) :=
    ⟨fun {a b} hab ↦ by
      by_contra h
      push Not at h
      have ha : (a.1 : Module.End K V) ≠ 0 :=
        fun h0 ↦ h.1 (Subtype.ext (Subtype.ext h0))
      have hinj := (IsIrreducible.bijective_of_mem_endSubring a.1.2 ha).injective
      refine h.2 (Subtype.ext (Subtype.ext (LinearMap.ext fun v ↦ hinj ?_)))
      have h0 : (a.1 : Module.End K V) ((b.1 : Module.End K V) v) = 0 :=
        LinearMap.congr_fun (congrArg (fun x : Subring.center ρ.endSubring ↦ x.1.1) hab) v
      simpa using h0⟩
  exact NoZeroDivisors.to_isDomain (Subring.center ρ.endSubring)

variable [Finite (Subgroup.center G)]

/-- If `ρ : Representation K G V` is irreducible over a field `K` and acts faithfully on the finite
center `Subgroup.center G` (i.e., `Subgroup.center G ⊓ MonoidHom.ker ρ = ⊥`), then
`Subgroup.center G` is cyclic. -/
theorem IsIrreducible.isCyclic_center_of_center_inf_ker_eq_bot {ρ : Representation K G V}
    (hρ : ρ.IsIrreducible) (hinf : Subgroup.center G ⊓ MonoidHom.ker ρ = ⊥) :
    IsCyclic (Subgroup.center G) := by
  have _ : IsDomain (Subring.center ρ.endSubring) := hρ.isDomain_center_endSubring
  let φ : Subgroup.center G →* Subring.center ρ.endSubring :=
    (Units.coeHom (Subring.center ρ.endSubring)).comp ρ.centerToEndCenterUnits
  have hφ : Function.Injective φ :=
    Units.val_injective.comp ((ρ.centerToEndCenterUnits_injective_iff).mpr hinf)
  exact isCyclic_of_injective_ringHom φ hφ

/-- **Schur's central cyclicity theorem (kernel form)**: if a group `G` with finite center admits an
irreducible representation `ρ` over a field `K` with `MonoidHom.ker ρ = ⊥`, then `Subgroup.center G`
is cyclic. -/
theorem IsIrreducible.isCyclic_center_of_ker_eq_bot {ρ : Representation K G V}
    (hρ : ρ.IsIrreducible) (hker : MonoidHom.ker ρ = ⊥) :
    IsCyclic (Subgroup.center G) :=
  hρ.isCyclic_center_of_center_inf_ker_eq_bot (by rw [hker, inf_bot_eq])

/-- **Schur's central cyclicity theorem**: if a group `G` with finite center (in particular, any
finite group `G`) admits a faithful irreducible representation over any field `K`, then
`Subgroup.center G` is cyclic. -/
theorem IsIrreducible.isCyclic_center_of_faithful {ρ : Representation K G V}
    (hρ : ρ.IsIrreducible) (hfaith : Function.Injective ρ) :
    IsCyclic (Subgroup.center G) :=
  hρ.isCyclic_center_of_ker_eq_bot ((MonoidHom.ker_eq_bot_iff ρ).mpr hfaith)

/-- **Non-cyclic center obstruction**: if `G` has finite non-cyclic center, then every irreducible
representation `ρ` of `G` over any field `K` has nontrivial central kernel
`Subgroup.center G ⊓ MonoidHom.ker ρ ≠ ⊥`. -/
theorem IsIrreducible.center_inf_ker_ne_bot_of_not_isCyclic_center {ρ : Representation K G V}
    (hρ : ρ.IsIrreducible) (hnc : ¬ IsCyclic (Subgroup.center G)) :
    Subgroup.center G ⊓ MonoidHom.ker ρ ≠ ⊥ :=
  fun hinf ↦ hnc (hρ.isCyclic_center_of_center_inf_ker_eq_bot hinf)

/-- **Central quotient inflation**: if `G` has finite non-cyclic center, then every irreducible
representation `ρ` of `G` over any field `K` inflates from an irreducible representation
`ρ.quotientOfLeKer hZ` of a proper central quotient `G ⧸ Z` with `Z ≠ ⊥` and
`Z ≤ Subgroup.center G`. -/
theorem IsIrreducible.exists_nontrivial_central_quotient_inflation {ρ : Representation K G V}
    (hρ : ρ.IsIrreducible) (hnc : ¬ IsCyclic (Subgroup.center G)) :
    ∃ (Z : Subgroup G) (_ : Z.Normal) (hZ : Z ≤ MonoidHom.ker ρ),
      Z ≠ ⊥ ∧ Z ≤ Subgroup.center G ∧
        (ρ.quotientOfLeKer hZ).IsIrreducible ∧
        (ρ.quotientOfLeKer hZ).comp (QuotientGroup.mk' Z) = ρ := by
  let Z : Subgroup G := Subgroup.center G ⊓ MonoidHom.ker ρ
  have hZ_center : Z ≤ Subgroup.center G := inf_le_left
  have hZ_ker : Z ≤ MonoidHom.ker ρ := inf_le_right
  have hZ_norm : Z.Normal := Subgroup.normal_of_le_center hZ_center
  exact ⟨Z, hZ_norm, hZ_ker, hρ.center_inf_ker_ne_bot_of_not_isCyclic_center hnc,
    hZ_center, (isIrreducible_quotientOfLeKer_iff ρ hZ_ker).mpr hρ,
    ρ.quotientOfLeKer_comp_mk hZ_ker⟩

end SchurCyclicity

/-! ### Invariants of inflated representations and conjugate quotient images -/

section InvariantsQuotientConj

variable {k G V : Type*} [CommRing k] [Group G] [AddCommGroup V] [Module k V]

/-- Extending a subgroup `H ≤ G` by any subgroup `N ≤ MonoidHom.ker ρ` does not change the
submodule of invariant vectors. -/
theorem invariants_restrict_eq_sup_of_le_ker (ρ : Representation k G V) {N : Subgroup G}
    (hN : N ≤ MonoidHom.ker ρ) (H : Subgroup G) :
    invariants (ρ.comp H.subtype) = invariants (ρ.comp (H ⊔ N).subtype) := by
  ext v
  simp only [mem_invariants, MonoidHom.comp_apply, Subgroup.coe_subtype, Subtype.forall]
  refine ⟨fun hv g hg ↦ ?_, fun hv h hh ↦ hv h (Subgroup.mem_sup_left hh)⟩
  let stab : Subgroup G :=
    { carrier := {x : G | ρ x v = v}
      one_mem' := by simp
      mul_mem' := fun {a b} ha hb ↦ by
        change ρ (a * b) v = v
        rw [map_mul, mul_apply_eq_comp, hb, ha]
      inv_mem' := fun {a} ha ↦ by
        change ρ a⁻¹ v = v
        calc
          ρ a⁻¹ v = ρ a⁻¹ (ρ a v) := congrArg (ρ a⁻¹) ha.symm
          _ = ρ (a⁻¹ * a) v := by rw [map_mul, mul_apply_eq_comp]
          _ = v := by simp }
  have hle : H ⊔ N ≤ stab := sup_le hv fun n hn ↦ by
    change ρ n v = v
    rw [MonoidHom.mem_ker.mp (hN hn), one_apply_eq_self]
  exact hle hg

/-- For a normal subgroup `N ≤ MonoidHom.ker ρ` and any subgroup `H ≤ G`, the invariants of
`ρ.quotientOfLeKer hN` restricted to `H.map (QuotientGroup.mk' N)` coincide with the
`H`-invariants of `ρ`. -/
theorem invariants_quotientOfLeKer_restrict (ρ : Representation k G V) {N : Subgroup G} [N.Normal]
    (hN : N ≤ MonoidHom.ker ρ) (H : Subgroup G) :
    invariants ((ρ.quotientOfLeKer hN).comp (H.map (QuotientGroup.mk' N)).subtype) =
      invariants (ρ.comp H.subtype) := by
  ext v
  simp only [mem_invariants, MonoidHom.comp_apply, Subgroup.coe_subtype, Subtype.forall,
    Subgroup.mem_map]
  constructor
  · intro hv h hh
    simpa [QuotientGroup.mk'_apply] using hv (QuotientGroup.mk' N h) ⟨h, hh, rfl⟩
  · rintro hv _ ⟨h, hh, rfl⟩
    simpa [QuotientGroup.mk'_apply] using hv h hh

/-- Conjugation by `g : G` restricts `ρ g` to a `k`-linear equivalence between the `H`-invariants
and the `(H.map (MulAut.conj g))`-invariants of `ρ`. -/
def invariantsRestrictConjLinearEquiv (ρ : Representation k G V) (g : G) (H : Subgroup G) :
    invariants (ρ.comp H.subtype) ≃ₗ[k]
      invariants (ρ.comp (H.map (MulAut.conj g : G →* G)).subtype) where
  toFun v := ⟨ρ g v.1, by
    rw [mem_invariants]
    rintro ⟨x, h, hh, rfl⟩
    change ρ (g * h * g⁻¹) (ρ g v.1) = ρ g v.1
    rw [← mul_apply_eq_comp, ← map_mul, mul_assoc, mul_assoc, inv_mul_cancel, mul_one,
      map_mul, mul_apply_eq_comp]
    have hv := (mem_invariants _ _).mp v.2 ⟨h, hh⟩
    exact congrArg (ρ g) hv⟩
  invFun w := ⟨ρ g⁻¹ w.1, by
    rw [mem_invariants]
    rintro ⟨h, hh⟩
    change ρ h (ρ g⁻¹ w.1) = ρ g⁻¹ w.1
    have hw := (mem_invariants _ _).mp w.2 ⟨g * h * g⁻¹, h, hh, rfl⟩
    change ρ (g * h * g⁻¹) w.1 = w.1 at hw
    calc
      ρ h (ρ g⁻¹ w.1) = ρ (g⁻¹ * (g * h * g⁻¹)) w.1 := by
        rw [← mul_apply_eq_comp, ← map_mul]
        group
      _ = ρ g⁻¹ (ρ (g * h * g⁻¹) w.1) := by rw [map_mul, mul_apply_eq_comp]
      _ = ρ g⁻¹ w.1 := congrArg (ρ g⁻¹) hw⟩
  left_inv v := Subtype.ext <| by
    change ρ g⁻¹ (ρ g v.1) = v.1
    rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self]
  right_inv w := Subtype.ext <| by
    change ρ g (ρ g⁻¹ w.1) = w.1
    rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]
  map_add' v₁ v₂ := Subtype.ext <| map_add (ρ g) v₁.1 v₂.1
  map_smul' c v := Subtype.ext <| map_smul (ρ g) c v.1

/-- Pointwise evaluation of `Representation.invariantsRestrictConjLinearEquiv`. -/
@[simp, grind =] theorem coe_invariantsRestrictConjLinearEquiv_apply
    (ρ : Representation k G V) (g : G) (H : Subgroup G) (v : invariants (ρ.comp H.subtype)) :
    (ρ.invariantsRestrictConjLinearEquiv g H v : V) = ρ g v.1 := (rfl)

/-- Pointwise evaluation of the inverse of `Representation.invariantsRestrictConjLinearEquiv`. -/
@[simp, grind =] theorem coe_invariantsRestrictConjLinearEquiv_symm_apply
    (ρ : Representation k G V) (g : G) (H : Subgroup G)
    (w : invariants (ρ.comp (H.map (MulAut.conj g : G →* G)).subtype)) :
    ((ρ.invariantsRestrictConjLinearEquiv g H).symm w : V) = ρ g⁻¹ w.1 := (rfl)

/-- Conjugate subgroups have invariant submodules of the same `Module.rank`. -/
theorem rank_invariants_restrict_conj (ρ : Representation k G V) (g : G) (H : Subgroup G) :
    Module.rank k (invariants (ρ.comp (H.map (MulAut.conj g : G →* G)).subtype)) =
      Module.rank k (invariants (ρ.comp H.subtype)) :=
  (ρ.invariantsRestrictConjLinearEquiv g H).rank_eq.symm

/-- Conjugate subgroups have invariant submodules of the same `Module.finrank`. -/
theorem finrank_invariants_restrict_conj (ρ : Representation k G V) (g : G) (H : Subgroup G) :
    Module.finrank k (invariants (ρ.comp (H.map (MulAut.conj g : G →* G)).subtype)) =
      Module.finrank k (invariants (ρ.comp H.subtype)) :=
  (ρ.invariantsRestrictConjLinearEquiv g H).finrank_eq.symm

/-- If `N ≤ MonoidHom.ker ρ` is normal and two subgroups `H, K ≤ G` have conjugate images in the
quotient `G ⧸ N`, then their invariant submodules have the same `Module.rank`. -/
theorem rank_invariants_eq_of_quotient_conj (ρ : Representation k G V)
    {N : Subgroup G} [N.Normal] (hN : N ≤ MonoidHom.ker ρ) {H K : Subgroup G}
    (hconj : ∃ q : G ⧸ N,
      (H.map (QuotientGroup.mk' N)).map (MulAut.conj q : (G ⧸ N) →* (G ⧸ N)) =
        K.map (QuotientGroup.mk' N)) :
    Module.rank k (invariants (ρ.comp H.subtype)) =
      Module.rank k (invariants (ρ.comp K.subtype)) := by
  obtain ⟨q, hq⟩ := hconj
  rw [← invariants_quotientOfLeKer_restrict ρ hN H,
    ← invariants_quotientOfLeKer_restrict ρ hN K, ← hq]
  exact ((ρ.quotientOfLeKer hN).invariantsRestrictConjLinearEquiv q
    (H.map (QuotientGroup.mk' N))).rank_eq

/-- If `N ≤ MonoidHom.ker ρ` is normal and two subgroups `H, K ≤ G` have conjugate images in the
quotient `G ⧸ N`, then their invariant submodules have the same `Module.finrank`. -/
theorem finrank_invariants_eq_of_quotient_conj (ρ : Representation k G V)
    {N : Subgroup G} [N.Normal] (hN : N ≤ MonoidHom.ker ρ) {H K : Subgroup G}
    (hconj : ∃ q : G ⧸ N,
      (H.map (QuotientGroup.mk' N)).map (MulAut.conj q : (G ⧸ N) →* (G ⧸ N)) =
        K.map (QuotientGroup.mk' N)) :
    Module.finrank k (invariants (ρ.comp H.subtype)) =
      Module.finrank k (invariants (ρ.comp K.subtype)) := by
  obtain ⟨q, hq⟩ := hconj
  rw [← invariants_quotientOfLeKer_restrict ρ hN H,
    ← invariants_quotientOfLeKer_restrict ρ hN K, ← hq]
  exact ((ρ.quotientOfLeKer hN).invariantsRestrictConjLinearEquiv q
    (H.map (QuotientGroup.mk' N))).finrank_eq

end InvariantsQuotientConj

/-! ### Concrete nontrivial witnesses -/

section Witnesses

private theorem zmodFour_eq_zero_of_rotMapRat_pow (a : ZMod 4)
    (h : (rotMapRat ^ a.val) (1, 0) = (1, 0)) : a = 0 := by
  fin_cases a
  · rfl
  · change rotMapRat (1, 0) = (1, 0) at h
    simp at h
  · change rotMapRat (rotMapRat (1, 0)) = (1, 0) at h
    simp at h
    norm_num at h
  · change rotMapRat (rotMapRat (rotMapRat (1, 0))) = (1, 0) at h
    simp at h

/-- `Representation.zmodFourRotation` is a faithful `ℚ`-linear representation of
`Multiplicative (ZMod 4)`. -/
theorem injective_zmodFourRotation : Function.Injective zmodFourRotation := by
  rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
  intro g hg
  have h10 : zmodFourRotation g (1, 0) = (1, 0) := by
    rw [MonoidHom.mem_ker.mp hg, one_apply_eq_self]
  have ha : Multiplicative.toAdd g = 0 :=
    zmodFour_eq_zero_of_rotMapRat_pow (Multiplicative.toAdd g)
      (by simpa [zmodFourRotation_def] using h10)
  exact Subgroup.mem_bot.mpr (by simpa using congrArg Multiplicative.ofAdd ha)

/-- Active positive witness over `ℚ`: applying Schur's central cyclicity theorem to the faithful
irreducible `ℚ`-representation `Representation.zmodFourRotation` yields
`IsCyclic (Subgroup.center (Multiplicative (ZMod 4)))`. -/
theorem isCyclic_center_multiplicative_zmodFour :
    IsCyclic (Subgroup.center (Multiplicative (ZMod 4))) :=
  isIrreducible_zmodFourRotation.isCyclic_center_of_faithful injective_zmodFourRotation

/-- The Klein four-group `Multiplicative (ZMod 2 × ZMod 2)` has non-cyclic center. -/
theorem not_isCyclic_center_kleinFour :
    ¬ IsCyclic (Subgroup.center (Multiplicative (ZMod 2 × ZMod 2))) := by
  intro hcyc
  let eqvTop : Subgroup.center (Multiplicative (ZMod 2 × ZMod 2)) ≃*
      Multiplicative (ZMod 2 × ZMod 2) :=
    (MulEquiv.subgroupCongr Subgroup.center_eq_top).trans Subgroup.topEquiv
  have hcycG : IsCyclic (Multiplicative (ZMod 2 × ZMod 2)) :=
    isCyclic_of_surjective eqvTop eqvTop.surjective
  obtain ⟨g, hg⟩ := hcycG
  have hpow : ∀ x : Multiplicative (ZMod 2 × ZMod 2), x ^ 2 = 1 := by decide
  have hord : orderOf g ≤ 2 := orderOf_le_of_pow_eq_one (by decide) (hpow g)
  have htop : Subgroup.zpowers g = ⊤ := eq_top_iff.mpr fun x _ ↦ hg x
  have hcard : Fintype.card (Multiplicative (ZMod 2 × ZMod 2)) ≤ 2 := by
    rw [← Nat.card_eq_fintype_card,
      ← Subgroup.card_top (G := Multiplicative (ZMod 2 × ZMod 2)), ← htop, Nat.card_zpowers]
    exact hord
  have h4 : Fintype.card (Multiplicative (ZMod 2 × ZMod 2)) = 4 := by decide
  omega

/-- The Klein four-group `Multiplicative (ZMod 2 × ZMod 2)` admits no faithful irreducible
representation over any field `K` (without finite-dimensionality or algebraic closure). -/
theorem not_faithful_of_isIrreducible_kleinFour {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] {ρ : Representation K (Multiplicative (ZMod 2 × ZMod 2)) V}
    (hρ : ρ.IsIrreducible) : ¬ Function.Injective ρ :=
  fun hfaith ↦ not_isCyclic_center_kleinFour (hρ.isCyclic_center_of_faithful hfaith)

/-- Concrete negative witness over `ℝ`: `Multiplicative (ZMod 2 × ZMod 2)` admits no faithful
irreducible `ℝ`-representation. -/
theorem not_exists_faithful_isIrreducible_kleinFour_real :
    ¬ ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℝ V)
      (ρ : Representation ℝ (Multiplicative (ZMod 2 × ZMod 2)) V),
      ρ.IsIrreducible ∧ Function.Injective ρ := by
  rintro ⟨_, _, _, _, hρ, hfaith⟩
  exact not_faithful_of_isIrreducible_kleinFour hρ hfaith

/-- Concrete negative witness over `ℚ`: `Multiplicative (ZMod 2 × ZMod 2)` admits no faithful
irreducible `ℚ`-representation. -/
theorem not_exists_faithful_isIrreducible_kleinFour_rat :
    ¬ ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℚ V)
      (ρ : Representation ℚ (Multiplicative (ZMod 2 × ZMod 2)) V),
      ρ.IsIrreducible ∧ Function.Injective ρ := by
  rintro ⟨_, _, _, _, hρ, hfaith⟩
  exact not_faithful_of_isIrreducible_kleinFour hρ hfaith

end Witnesses

end Representation
