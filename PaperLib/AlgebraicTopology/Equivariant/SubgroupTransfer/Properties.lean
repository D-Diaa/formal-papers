module

public import PaperLib.AlgebraicTopology.Equivariant.SubgroupTransfer.Basic
public import Mathlib.Order.Closure

import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Structural Properties of Transfer Systems: Saturation, Disklikeness, Tulip Systems, and Complexity

This module develops structural invariants and subclasses of categorical and equivariant subgroup
transfer systems, following Rubin (*Combinatorial $N_\infty$ operads*),
Balchin–Barnes–Roitzheim, and Adamyk–Balchin–Barrero–Scheirer–Wisdom–Zapata Castro:

1. **Saturation and saturated hulls**: upward domain-closure predicate `IsSaturated` and saturated
   closure operator `hull` on `LatticeTransfer P` and `SubgroupTransfer G`, with the explicit
   one-step formula `O.hull K H ↔ K ≤ H ∧ ∃ L ≤ K, O L H`.
2. **Disklike systems and normal top-transfer core**: disklike generation predicate `IsDisklike`,
   closure of top transfers under binary meets, Rubin's pullback characterization
   `isDisklike_iff_forall_exists_top`, the normal top-transfer core `SubgroupTransfer.minTopSource`
   ($N_{\mathcal{O}}$), finite-group realization `rel_minTopSource_top`, and the infinite-group
   sharpness counterexample `intNontrivialTransfer` on `Multiplicative ℤ`.
3. **Tulip transfer systems and generating complexity**: the tulip `G`-transfer system
   `SubgroupTransfer.tulip G`, characterization of when `tulip G` is disklike (no proper nontrivial
   subgroups, or prime group order for finite nontrivial `G`), generating sets and minimal
   generating bases, transfer system complexity `SubgroupTransfer.complexity`, and group complexity
   `SubgroupTransfer.groupComplexity`.
4. **Separation witnesses**: disklikeness without saturation for `sigma3TranspositionTransfer` on
   $\Sigma_3 = \mathrm{Perm}(\mathrm{Fin}\;3)$, and saturation without disklikeness on
   $C_6 = \mathrm{Multiplicative}(\mathrm{ZMod}\;6)$ via both `zmod6TwoTransfer` and
   `SubgroupTransfer.tulip (Multiplicative (ZMod 6))`.

## Main declarations

- `PaperLib.AlgebraicTopology.LatticeTransfer.IsSaturated`,
  `PaperLib.AlgebraicTopology.LatticeTransfer.hull`,
  `PaperLib.AlgebraicTopology.LatticeTransfer.hull_apply_iff`,
  `PaperLib.AlgebraicTopology.SubgroupTransfer.IsSaturated`,
  `PaperLib.AlgebraicTopology.SubgroupTransfer.hull`,
  `PaperLib.AlgebraicTopology.SubgroupTransfer.hull_apply_iff`,
  `PaperLib.AlgebraicTopology.SubgroupTransfer.hullClosureOperator`: saturation predicates,
  saturated hull closure operators, and explicit one-step hull formulas.
- `PaperLib.AlgebraicTopology.LatticeTransfer.IsDisklike`,
  `PaperLib.AlgebraicTopology.LatticeTransfer.isDisklike_iff_forall_exists_top`,
  `PaperLib.AlgebraicTopology.SubgroupTransfer.IsDisklike`,
  `PaperLib.AlgebraicTopology.SubgroupTransfer.isDisklike_iff_forall_exists_top`: disklike transfer
  systems and Rubin's pullback characterization.
- `PaperLib.AlgebraicTopology.SubgroupTransfer.minTopSource`,
  `PaperLib.AlgebraicTopology.SubgroupTransfer.instNormalMinTopSource`,
  `PaperLib.AlgebraicTopology.SubgroupTransfer.rel_minTopSource_top`,
  `PaperLib.AlgebraicTopology.intNontrivialTransfer`,
  `PaperLib.AlgebraicTopology.minTopSource_intNontrivialTransfer`,
  `PaperLib.AlgebraicTopology.not_intNontrivialTransfer_minTopSource_top`: normal top-transfer core
  $N_{\mathcal{O}}$, finite realization, and infinite-group sharpness counterexample.
- `PaperLib.AlgebraicTopology.SubgroupTransfer.tulip`,
  `PaperLib.AlgebraicTopology.SubgroupTransfer.isDisklike_tulip_iff`,
  `PaperLib.AlgebraicTopology.SubgroupTransfer.isDisklike_tulip_iff_prime_card`,
  `PaperLib.AlgebraicTopology.SubgroupTransfer.IsGeneratingSet`,
  `PaperLib.AlgebraicTopology.SubgroupTransfer.IsMinimalGeneratingSet`,
  `PaperLib.AlgebraicTopology.SubgroupTransfer.complexity`,
  `PaperLib.AlgebraicTopology.SubgroupTransfer.groupComplexity`: tulip transfer system, generating
  bases, and complexity invariants.
- `PaperLib.AlgebraicTopology.isDisklike_sigma3TranspositionTransfer`,
  `PaperLib.AlgebraicTopology.not_isSaturated_sigma3TranspositionTransfer`,
  `PaperLib.AlgebraicTopology.zmod6TwoTransfer`,
  `PaperLib.AlgebraicTopology.isSaturated_zmod6TwoTransfer`,
  `PaperLib.AlgebraicTopology.not_isDisklike_zmod6TwoTransfer`,
  `PaperLib.AlgebraicTopology.not_isDisklike_tulip_zmod6`,
  `PaperLib.AlgebraicTopology.tulip_zmod6_apply_iff`,
  `PaperLib.AlgebraicTopology.complexity_tulip_zmod6`: bidirectional separation of saturation
  and disklikeness, and explicit characterization and complexity of `tulip` on $C_6$.

## References

- J. Rubin, *Combinatorial $N_\infty$ operads*, Algebraic & Geometric Topology **21** (2021),
  3513–3568. DOI: `10.2140/agt.2021.21.3513`.
- S. Balchin, D. Barnes, and C. Roitzheim, *$N_\infty$-operads and associahedra*, Pacific
  Journal of Mathematics **315** (2021), 285–304. DOI: `10.2140/pjm.2021.315.285`.
- K. Adamyk, S. Balchin, M. Barrero, S. Scheirer, N. Wisdom, and S. Zapata Castro, on minimal
  generating bases and generating complexity of equivariant transfer systems.
-/

public section

namespace PaperLib.AlgebraicTopology

/-! ### 1. Saturation and Saturated Hull on `LatticeTransfer` and `SubgroupTransfer` -/

namespace LatticeTransfer

section Saturation
variable {P : Type*} [SemilatticeInf P]

/-- A categorical transfer system `O` on `P` is saturated (upward domain-closed) if `x ≤ y ≤ z` and
`O x z` imply `O y z`. -/
def IsSaturated (O : LatticeTransfer P) : Prop := ∀ ⦃x y z : P⦄, x ≤ y → y ≤ z → O x z → O y z

/-- Definitional unfolding of `LatticeTransfer.IsSaturated`. -/
theorem isSaturated_def (O : LatticeTransfer P) :
    O.IsSaturated ↔ ∀ ⦃x y z : P⦄, x ≤ y → y ≤ z → O x z → O y z := by rfl

/-- The bottom categorical transfer system `⊥` is saturated. -/
@[simp] theorem isSaturated_bot : (⊥ : LatticeTransfer P).IsSaturated := by
  intro x y z hxy hyz hxz
  exact (bot_apply y z).mpr (le_antisymm hyz (((bot_apply x z).mp hxz) ▸ hxy))

/-- The top categorical transfer system `⊤` is saturated. -/
@[simp] theorem isSaturated_top : (⊤ : LatticeTransfer P).IsSaturated := fun _ _ _ _ hyz _ ↦ hyz

/-- Binary meets preserve saturation on `LatticeTransfer P`. -/
theorem IsSaturated.inf {O₁ O₂ : LatticeTransfer P}
    (h₁ : O₁.IsSaturated) (h₂ : O₂.IsSaturated) : (O₁ ⊓ O₂).IsSaturated :=
  fun _ _ _ hxy hyz hxz ↦ ⟨h₁ hxy hyz hxz.1, h₂ hxy hyz hxz.2⟩

/-- Arbitrary infima preserve saturation on `LatticeTransfer P`. -/
theorem isSaturated_sInf {S : Set (LatticeTransfer P)} (hS : ∀ O ∈ S, O.IsSaturated) :
    (sInf S).IsSaturated := fun _ _ _ hxy hyz hxz ↦ ⟨hyz, fun O hO ↦ hS O hO hxy hyz (hxz.2 O hO)⟩

/-- The saturated hull of a categorical transfer system `O` (infimum of saturated systems `≥ O`). -/
def hull (O : LatticeTransfer P) : LatticeTransfer P :=
  sInf { T : LatticeTransfer P | O ≤ T ∧ T.IsSaturated }

/-- Definitional unfolding of `LatticeTransfer.hull`. -/
theorem hull_def (O : LatticeTransfer P) :
    O.hull = sInf { T : LatticeTransfer P | O ≤ T ∧ T.IsSaturated } := by rfl

/-- Every categorical transfer system is contained in its saturated hull. -/
theorem le_hull (O : LatticeTransfer P) : O ≤ O.hull := le_sInf fun _ hT ↦ hT.1

/-- The saturated hull `O.hull` is saturated. -/
theorem isSaturated_hull (O : LatticeTransfer P) : O.hull.IsSaturated :=
  isSaturated_sInf fun _ hT ↦ hT.2

/-- Minimality of `O.hull` among saturated categorical transfer systems containing `O`. -/
theorem hull_le {O T : LatticeTransfer P} (hle : O ≤ T) (hT : T.IsSaturated) : O.hull ≤ T :=
  sInf_le ⟨hle, hT⟩

/-- Monotonicity of `LatticeTransfer.hull`. -/
theorem hull_mono {O₁ O₂ : LatticeTransfer P} (h : O₁ ≤ O₂) : O₁.hull ≤ O₂.hull :=
  hull_le (h.trans O₂.le_hull) O₂.isSaturated_hull

/-- Idempotence of `LatticeTransfer.hull`. -/
@[simp] theorem hull_idem (O : LatticeTransfer P) : O.hull.hull = O.hull :=
  le_antisymm (hull_le le_rfl O.isSaturated_hull) O.hull.le_hull

/-- A categorical transfer system equals its saturated hull if and only if it is saturated. -/
@[simp] theorem hull_eq_self_iff {O : LatticeTransfer P} : O.hull = O ↔ O.IsSaturated :=
  ⟨fun h ↦ h ▸ O.isSaturated_hull, fun h ↦ le_antisymm (hull_le le_rfl h) O.le_hull⟩

/-- Explicit one-step formula for the saturated hull on a meet-semilattice: `O.hull x y` holds if
and only if `x ≤ y` and `O z y` for some `z ≤ x`. -/
theorem hull_apply_iff (O : LatticeTransfer P) (x y : P) :
    O.hull x y ↔ x ≤ y ∧ ∃ z ≤ x, O z y := by
  let S : LatticeTransfer P :=
    { rel := { p | p.1 ≤ p.2 ∧ ∃ c ≤ p.1, O c p.2 }
      le_of_rel := fun h ↦ h.1
      refl := fun a ↦ ⟨le_rfl, a, le_rfl, O.refl_apply a⟩
      res := fun {a b d} ⟨_, c, hca, hcb⟩ hd ↦
        ⟨inf_le_right, c ⊓ d, inf_le_inf_right d hca, O.res_of_le hcb hd⟩
      trans := fun {a b d} ⟨hab, c₁, hc₁a, hc₁b⟩ ⟨hbd, c₂, hc₂b, hc₂d⟩ ↦
        ⟨hab.trans hbd, c₁ ⊓ c₂, inf_le_left.trans hc₁a,
          O.trans_apply (O.res_of_le hc₁b hc₂b) hc₂d⟩ }
  have hS_sat : S.IsSaturated := fun u v w huv hvw ⟨_, c, hcu, hcw⟩ ↦ ⟨hvw, c, hcu.trans huv, hcw⟩
  have hle_S : O.hull ≤ S := hull_le (fun a b hab ↦ ⟨O.le_of_apply hab, a, le_rfl, hab⟩) hS_sat
  have hS_le : S ≤ O.hull := fun a b ⟨hab, c, hca, hcb⟩ ↦
    O.isSaturated_hull hca hab (O.le_hull hcb)
  exact ⟨fun h ↦ hle_S h, fun h ↦ hS_le h⟩

/-- `LatticeTransfer.hull` bundled as a `ClosureOperator` on `LatticeTransfer P`. -/
def hullClosureOperator : ClosureOperator (LatticeTransfer P) :=
  ClosureOperator.ofPred hull IsSaturated le_hull isSaturated_hull fun _ _ ↦ hull_le

/-- Definitional unfolding of `LatticeTransfer.hullClosureOperator`. -/
theorem hullClosureOperator_def :
    (hullClosureOperator : ClosureOperator (LatticeTransfer P)) =
      ClosureOperator.ofPred hull IsSaturated le_hull isSaturated_hull fun _ _ ↦ hull_le := by rfl

/-- Evaluating `LatticeTransfer.hullClosureOperator` at `O` yields `O.hull`. -/
@[simp, grind =] theorem hullClosureOperator_apply (O : LatticeTransfer P) :
    hullClosureOperator O = O.hull := by rfl

end Saturation

/-! ### 2. Disklike Categorical Transfer Systems -/

section Disklike
variable {P : Type*} [SemilatticeInf P] [OrderTop P]

/-- A categorical transfer system `O` on a topped meet-semilattice `P` is disklike if it is
generated by a collection of transfers with target `⊤`. -/
def IsDisklike (O : LatticeTransfer P) : Prop :=
  ∃ B : P → P → Prop, (∀ ⦃x y⦄, B x y → x ≤ y ∧ y = ⊤) ∧ LatticeTransfer.generate B = O

/-- Definitional unfolding of `LatticeTransfer.IsDisklike`. -/
theorem isDisklike_def (O : LatticeTransfer P) :
    O.IsDisklike ↔
      ∃ B : P → P → Prop, (∀ ⦃x y⦄, B x y → x ≤ y ∧ y = ⊤) ∧ LatticeTransfer.generate B = O := by
  rfl

/-- Top transfers in `O : LatticeTransfer P` are closed under binary meets: if `O x ⊤` and `O y ⊤`,
then `O (x ⊓ y) ⊤`. -/
theorem rel_inf_top (O : LatticeTransfer P) {x y : P} (hx : O x ⊤) (hy : O y ⊤) : O (x ⊓ y) ⊤ :=
  O.trans_apply (O.res_of_le hx le_top) hy

/-- Rubin's characterization of disklikeness for categorical transfer systems: `O` is disklike if
and only if every transfer `O x y` is the pullback `x = m ⊓ y` of a top transfer `O m ⊤`. -/
theorem isDisklike_iff_forall_exists_top (O : LatticeTransfer P) :
    O.IsDisklike ↔ ∀ ⦃x y : P⦄, O x y → ∃ m : P, O m ⊤ ∧ x = m ⊓ y := by
  refine ⟨?_, ?_⟩
  · rintro ⟨B, hB, hgen⟩
    let D : LatticeTransfer P :=
      { rel := { p | O p.1 p.2 ∧ ∃ m : P, O m ⊤ ∧ p.1 = m ⊓ p.2 }
        le_of_rel := fun h ↦ O.le_of_apply h.1
        refl := fun a ↦ ⟨O.refl_apply a, ⊤, O.refl_apply ⊤, (top_inf_eq a).symm⟩
        res := fun {a b c} ⟨hOab, m, hm, hEq⟩ hc ↦
          ⟨O.res_of_le hOab hc, m, hm, by
            dsimp only at hEq ⊢; rw [hEq, inf_assoc, inf_eq_right.mpr hc]⟩
        trans := fun {a b c} ⟨hOab, m₁, hm₁, hEq₁⟩ ⟨hObc, m₂, hm₂, hEq₂⟩ ↦
          ⟨O.trans_apply hOab hObc, m₁ ⊓ m₂, O.rel_inf_top hm₁ hm₂,
            by dsimp only at hEq₁ hEq₂ ⊢; rw [hEq₁, hEq₂, inf_assoc]⟩ }
    have hle : O ≤ D := by
      rw [← hgen]
      refine (generate_le_iff fun _ _ hab ↦ (hB hab).1).mpr fun a b hab ↦ ?_
      rcases hB hab with ⟨_, rfl⟩
      have haO : O a ⊤ := hgen ▸ generate_of_le hab le_top
      exact ⟨haO, a, haO, (inf_top_eq a).symm⟩
    exact fun a b hab ↦ (hle hab).2
  · intro h
    refine ⟨fun x y ↦ O x ⊤ ∧ y = ⊤, fun _ _ hxy ↦ ⟨hxy.2 ▸ le_top, hxy.2⟩, le_antisymm ?_ ?_⟩
    · refine (generate_le_iff fun _ _ hxy ↦ hxy.2 ▸ le_top).mpr ?_
      rintro x _ ⟨hx, rfl⟩; exact hx
    · intro x y hxy
      obtain ⟨m, hm, rfl⟩ := h hxy
      exact (generate _).res_of_le (generate_of_le ⟨hm, rfl⟩ le_top) le_top

/-- The bottom categorical transfer system `⊥` is disklike. -/
@[simp] theorem isDisklike_bot : (⊥ : LatticeTransfer P).IsDisklike := by
  rw [isDisklike_iff_forall_exists_top]
  intro x y hxy; exact ⟨⊤, refl_apply _ ⊤, ((bot_apply x y).mp hxy) ▸ (top_inf_eq y).symm⟩

/-- The top categorical transfer system `⊤` is disklike. -/
@[simp] theorem isDisklike_top : (⊤ : LatticeTransfer P).IsDisklike := by
  rw [isDisklike_iff_forall_exists_top]
  exact fun x y hxy ↦
    ⟨x, (top_apply x ⊤).mpr le_top, (inf_eq_left.mpr ((top_apply x y).mp hxy)).symm⟩

end Disklike

end LatticeTransfer

/-! ### 3. Saturation, Hull, Disklikeness, and Normal Core on `SubgroupTransfer` -/

namespace SubgroupTransfer

section Saturation
variable {G : Type*} [Group G]

/-- An equivariant `G`-transfer system `O` is saturated if `L ≤ K ≤ H` and `O L H` imply `O K H`. -/
def IsSaturated (O : SubgroupTransfer G) : Prop :=
  ∀ ⦃L K H : Subgroup G⦄, L ≤ K → K ≤ H → O L H → O K H

/-- Definitional unfolding of `SubgroupTransfer.IsSaturated`. -/
theorem isSaturated_def (O : SubgroupTransfer G) :
    O.IsSaturated ↔ ∀ ⦃L K H : Subgroup G⦄, L ≤ K → K ≤ H → O L H → O K H := by rfl

/-- Saturation of `O : SubgroupTransfer G` agrees with saturation of `O.toLatticeTransfer`. -/
theorem isSaturated_iff_toLatticeTransfer (O : SubgroupTransfer G) :
    O.IsSaturated ↔ O.toLatticeTransfer.IsSaturated := by
  simp only [isSaturated_def, LatticeTransfer.isSaturated_def, toLatticeTransfer_apply]

/-- The trivial `G`-transfer system `⊥` is saturated. -/
@[simp] theorem isSaturated_bot : (⊥ : SubgroupTransfer G).IsSaturated := by
  intro L K H hLK hKH hLH
  exact (bot_apply K H).mpr (le_antisymm hKH (((bot_apply L H).mp hLH) ▸ hLK))

/-- The complete `G`-transfer system `⊤` is saturated. -/
@[simp] theorem isSaturated_top : (⊤ : SubgroupTransfer G).IsSaturated := fun _ _ _ _ hKH _ ↦ hKH

/-- Binary meets preserve saturation on `SubgroupTransfer G`. -/
theorem IsSaturated.inf {O₁ O₂ : SubgroupTransfer G}
    (h₁ : O₁.IsSaturated) (h₂ : O₂.IsSaturated) : (O₁ ⊓ O₂).IsSaturated :=
  fun _ _ _ hLK hKH hLH ↦ ⟨h₁ hLK hKH hLH.1, h₂ hLK hKH hLH.2⟩

/-- Arbitrary infima preserve saturation on `SubgroupTransfer G`. -/
theorem isSaturated_sInf {S : Set (SubgroupTransfer G)} (hS : ∀ O ∈ S, O.IsSaturated) :
    (sInf S).IsSaturated := fun _ _ _ hLK hKH hLH ↦ ⟨hKH, fun O hO ↦ hS O hO hLK hKH (hLH.2 O hO)⟩

/-- The saturated hull of a `G`-transfer system `O` (infimum of saturated `G`-systems `≥ O`). -/
def hull (O : SubgroupTransfer G) : SubgroupTransfer G :=
  sInf { T : SubgroupTransfer G | O ≤ T ∧ T.IsSaturated }

/-- Definitional unfolding of `SubgroupTransfer.hull`. -/
theorem hull_def (O : SubgroupTransfer G) :
    O.hull = sInf { T : SubgroupTransfer G | O ≤ T ∧ T.IsSaturated } := by rfl

/-- Every `G`-transfer system is contained in its saturated hull. -/
theorem le_hull (O : SubgroupTransfer G) : O ≤ O.hull := le_sInf fun _ hT ↦ hT.1

/-- The saturated hull `O.hull` is saturated. -/
theorem isSaturated_hull (O : SubgroupTransfer G) : O.hull.IsSaturated :=
  isSaturated_sInf fun _ hT ↦ hT.2

/-- Minimality of `O.hull` among saturated `G`-transfer systems containing `O`. -/
theorem hull_le {O T : SubgroupTransfer G} (hle : O ≤ T) (hT : T.IsSaturated) : O.hull ≤ T :=
  sInf_le ⟨hle, hT⟩

/-- Monotonicity of `SubgroupTransfer.hull`. -/
theorem hull_mono {O₁ O₂ : SubgroupTransfer G} (h : O₁ ≤ O₂) : O₁.hull ≤ O₂.hull :=
  hull_le (h.trans O₂.le_hull) O₂.isSaturated_hull

/-- Idempotence of `SubgroupTransfer.hull`. -/
@[simp] theorem hull_idem (O : SubgroupTransfer G) : O.hull.hull = O.hull :=
  le_antisymm (hull_le le_rfl O.isSaturated_hull) O.hull.le_hull

/-- A `G`-transfer system equals its saturated hull if and only if it is saturated. -/
@[simp] theorem hull_eq_self_iff {O : SubgroupTransfer G} : O.hull = O ↔ O.IsSaturated :=
  ⟨fun h ↦ h ▸ O.isSaturated_hull, fun h ↦ le_antisymm (hull_le le_rfl h) O.le_hull⟩

/-- Explicit one-step formula for the equivariant saturated hull: `O.hull K H` holds if and only if
`K ≤ H` and `O L H` for some `L ≤ K`. -/
theorem hull_apply_iff (O : SubgroupTransfer G) (K H : Subgroup G) :
    O.hull K H ↔ K ≤ H ∧ ∃ L ≤ K, O L H := by
  let S : SubgroupTransfer G :=
    { rel := { p | p.1 ≤ p.2 ∧ ∃ C ≤ p.1, O C p.2 }
      le_of_rel := fun h ↦ h.1
      refl := fun A ↦ ⟨le_rfl, A, le_rfl, O.refl_apply A⟩
      conj := fun g ⟨hAB, C, hCA, hCB⟩ ↦
        ⟨PaperLib.Subgroup.conjMap_le_conjMap_iff.mpr hAB, PaperLib.Subgroup.conjMap g C,
          PaperLib.Subgroup.conjMap_le_conjMap_iff.mpr hCA, O.conj_apply g hCB⟩
      res := fun ⟨_, C, hCA, hCB⟩ hD ↦
        ⟨inf_le_right, C ⊓ _, inf_le_inf_right _ hCA, O.res_of_le hCB hD⟩
      trans := fun ⟨hAB, C₁, hC₁A, hC₁B⟩ ⟨hBD, C₂, hC₂B, hC₂D⟩ ↦
        ⟨hAB.trans hBD, C₁ ⊓ C₂, inf_le_left.trans hC₁A,
          O.trans_apply (O.res_of_le hC₁B hC₂B) hC₂D⟩ }
  have hS_sat : S.IsSaturated := fun I A B hIA hAB ⟨_, C, hCI, hCB⟩ ↦ ⟨hAB, C, hCI.trans hIA, hCB⟩
  have hle_S : O.hull ≤ S := hull_le (fun A B hAB ↦ ⟨O.le_of_apply hAB, A, le_rfl, hAB⟩) hS_sat
  have hS_le : S ≤ O.hull := fun A B ⟨hAB, C, hCA, hCB⟩ ↦
    O.isSaturated_hull hCA hAB (O.le_hull hCB)
  exact ⟨fun h ↦ hle_S h, fun h ↦ hS_le h⟩

/-- Compatibility of `SubgroupTransfer.hull` with `SubgroupTransfer.toLatticeTransfer`. -/
theorem toLatticeTransfer_hull (O : SubgroupTransfer G) :
    O.hull.toLatticeTransfer = O.toLatticeTransfer.hull := by
  ext K H
  simp only [toLatticeTransfer_apply, hull_apply_iff, LatticeTransfer.hull_apply_iff]

/-- `SubgroupTransfer.hull` bundled as an order-theoretic `ClosureOperator` on
`SubgroupTransfer G`. -/
def hullClosureOperator : ClosureOperator (SubgroupTransfer G) :=
  ClosureOperator.ofPred hull IsSaturated le_hull isSaturated_hull fun _ _ ↦ hull_le

/-- Definitional unfolding of `SubgroupTransfer.hullClosureOperator`. -/
theorem hullClosureOperator_def :
    (hullClosureOperator : ClosureOperator (SubgroupTransfer G)) =
      ClosureOperator.ofPred hull IsSaturated le_hull isSaturated_hull fun _ _ ↦ hull_le := by rfl

/-- Evaluating `SubgroupTransfer.hullClosureOperator` at `O` yields `O.hull`. -/
@[simp, grind =] theorem hullClosureOperator_apply (O : SubgroupTransfer G) :
    hullClosureOperator O = O.hull := by rfl

/-- Closed elements of `SubgroupTransfer.hullClosureOperator` are the saturated `G`-transfer
systems. -/
theorem isClosed_hullClosureOperator_iff {O : SubgroupTransfer G} :
    hullClosureOperator.IsClosed O ↔ O.IsSaturated := by rfl

end Saturation

section Disklike
variable {G : Type*} [Group G]

/-- A `G`-transfer system `O` is disklike if it is generated by a collection of subgroup transfers
with target `⊤`. -/
def IsDisklike (O : SubgroupTransfer G) : Prop :=
  ∃ B : Subgroup G → Subgroup G → Prop,
    (∀ ⦃K H⦄, B K H → K ≤ H ∧ H = ⊤) ∧ SubgroupTransfer.generate B = O

/-- Definitional unfolding of `SubgroupTransfer.IsDisklike`. -/
theorem isDisklike_def (O : SubgroupTransfer G) :
    O.IsDisklike ↔
      ∃ B : Subgroup G → Subgroup G → Prop,
        (∀ ⦃K H⦄, B K H → K ≤ H ∧ H = ⊤) ∧ SubgroupTransfer.generate B = O := by rfl

/-- Top transfers in `O : SubgroupTransfer G` are closed under subgroup intersections: if `O H ⊤`
and `O K ⊤`, then `O (H ⊓ K) ⊤`. -/
theorem rel_inf_top (O : SubgroupTransfer G) {H K : Subgroup G} (hH : O H ⊤) (hK : O K ⊤) :
    O (H ⊓ K) ⊤ :=
  O.trans_apply (O.res_of_le hH le_top) hK

/-- Rubin's characterization of disklikeness for equivariant `G`-transfer systems: `O` is disklike
if and only if every transfer `O K H` is the restriction `K = M ⊓ H` of a top transfer `O M ⊤`. -/
theorem isDisklike_iff_forall_exists_top (O : SubgroupTransfer G) :
    O.IsDisklike ↔ ∀ ⦃K H : Subgroup G⦄, O K H → ∃ M : Subgroup G, O M ⊤ ∧ K = M ⊓ H := by
  refine ⟨?_, ?_⟩
  · rintro ⟨B, hB, hgen⟩
    let D : SubgroupTransfer G :=
      { rel := { p | O p.1 p.2 ∧ ∃ M : Subgroup G, O M ⊤ ∧ p.1 = M ⊓ p.2 }
        le_of_rel := fun h ↦ O.le_of_apply h.1
        refl := fun A ↦ ⟨O.refl_apply A, ⊤, O.refl_apply ⊤, (top_inf_eq A).symm⟩
        conj := fun g ⟨hOAC, M, hM, hEq⟩ ↦
          ⟨O.conj_apply g hOAC, PaperLib.Subgroup.conjMap g M, by simpa using O.conj_apply g hM,
            by dsimp only at hEq ⊢; rw [hEq, PaperLib.Subgroup.conjMap_inf]⟩
        res := fun {A C L} ⟨hOAC, M, hM, hEq⟩ hL ↦
          ⟨O.res_of_le hOAC hL, M, hM,
            by dsimp only at hEq ⊢; rw [hEq, inf_assoc, inf_eq_right.mpr hL]⟩
        trans := fun {A C E} ⟨hOAC, M₁, hM₁, hEq₁⟩ ⟨hOCE, M₂, hM₂, hEq₂⟩ ↦
          ⟨O.trans_apply hOAC hOCE, M₁ ⊓ M₂, O.rel_inf_top hM₁ hM₂,
            by dsimp only at hEq₁ hEq₂ ⊢; rw [hEq₁, hEq₂, inf_assoc]⟩ }
    have hle : O ≤ D := by
      rw [← hgen]
      refine (generate_le_iff fun _ _ hAC ↦ (hB hAC).1).mpr fun A C hAC ↦ ?_
      rcases hB hAC with ⟨_, rfl⟩
      have hAO : O A ⊤ := hgen ▸ generate_of_le hAC le_top
      exact ⟨hAO, A, hAO, (inf_top_eq A).symm⟩
    exact fun K H hKH ↦ (hle hKH).2
  · intro h
    refine ⟨fun K H ↦ O K ⊤ ∧ H = ⊤, fun _ _ hKH ↦ ⟨hKH.2 ▸ le_top, hKH.2⟩, le_antisymm ?_ ?_⟩
    · refine (generate_le_iff fun _ _ hKH ↦ hKH.2 ▸ le_top).mpr ?_
      rintro K _ ⟨hK, rfl⟩; exact hK
    · intro K H hKH
      obtain ⟨M, hM, rfl⟩ := h hKH
      exact (generate _).res_of_le (generate_of_le ⟨hM, rfl⟩ le_top) le_top

/-- An equivariant `G`-transfer system `O` is disklike in `SubgroupTransfer G` if and only if
`O.toLatticeTransfer` is disklike in `LatticeTransfer (Subgroup G)`. -/
theorem isDisklike_iff_toLatticeTransfer (O : SubgroupTransfer G) :
    O.IsDisklike ↔ O.toLatticeTransfer.IsDisklike := by
  simp only [isDisklike_iff_forall_exists_top, LatticeTransfer.isDisklike_iff_forall_exists_top,
    toLatticeTransfer_apply]

/-- The trivial `G`-transfer system `⊥` is disklike. -/
@[simp] theorem isDisklike_bot : (⊥ : SubgroupTransfer G).IsDisklike := by
  rw [isDisklike_iff_forall_exists_top]
  intro K H hKH; exact ⟨⊤, refl_apply _ ⊤, ((bot_apply K H).mp hKH) ▸ (top_inf_eq H).symm⟩

/-- The complete `G`-transfer system `⊤` is disklike. -/
@[simp] theorem isDisklike_top : (⊤ : SubgroupTransfer G).IsDisklike := by
  rw [isDisklike_iff_forall_exists_top]
  exact fun K H hKH ↦
    ⟨K, (top_apply K ⊤).mpr le_top, (inf_eq_left.mpr ((top_apply K H).mp hKH)).symm⟩

/-- The minimal top-transfer subgroup (normal top-transfer core $N_{\mathcal{O}}$) of a `G`-transfer
system `O`, defined as the intersection of all subgroups `H ≤ G` transferring to `⊤`. -/
def minTopSource (O : SubgroupTransfer G) : Subgroup G := sInf { H : Subgroup G | O H ⊤ }

/-- Definitional unfolding of `SubgroupTransfer.minTopSource`. -/
theorem minTopSource_def (O : SubgroupTransfer G) :
    O.minTopSource = sInf { H : Subgroup G | O H ⊤ } := by rfl

/-- `O.minTopSource` is contained in every subgroup `H` satisfying `O H ⊤`. -/
theorem minTopSource_le_of_top {O : SubgroupTransfer G} {H : Subgroup G} (h : O H ⊤) :
    O.minTopSource ≤ H := sInf_le h

/-- For any group `G` and `O : SubgroupTransfer G`, the top-transfer core `O.minTopSource` is a
normal subgroup of `G`. -/
instance instNormalMinTopSource (O : SubgroupTransfer G) : O.minTopSource.Normal where
  conj_mem n hn g := by
    rw [minTopSource_def, Subgroup.mem_sInf] at hn ⊢
    intro H hH
    have hconj : O (PaperLib.Subgroup.conjMap g⁻¹ H) ⊤ := by simpa using O.conj_apply g⁻¹ hH
    have hmem : n ∈ PaperLib.Subgroup.conjMap g⁻¹ H := hn (PaperLib.Subgroup.conjMap g⁻¹ H) hconj
    rwa [PaperLib.Subgroup.mem_conjMap, inv_inv] at hmem

/-- When `G` is finite, the normal core `O.minTopSource` itself transfers to `⊤` in `O`. -/
theorem rel_minTopSource_top [Finite G] (O : SubgroupTransfer G) : O O.minTopSource ⊤ := by
  classical
  have : Finite (Subgroup G) := Finite.of_injective SetLike.coe SetLike.coe_injective
  let S : Set (Subgroup G) := { H : Subgroup G | O H ⊤ }
  have hSfin : S.Finite := Set.toFinite S
  have hFinInf : ∀ F : Finset (Subgroup G), (∀ H ∈ F, O H ⊤) → O (F.inf id) ⊤ := by
    intro F
    induction F using Finset.induction_on with
    | empty => intro _; simp
    | insert H F _ ih =>
      intro hF; rw [Finset.inf_insert]
      exact O.rel_inf_top (hF H (Finset.mem_insert_self H F))
        (ih fun K hK ↦ hF K (Finset.mem_insert_of_mem hK))
  have hEq : O.minTopSource = hSfin.toFinset.inf id :=
    le_antisymm (Finset.le_inf fun H hH ↦ sInf_le (hSfin.mem_toFinset.mp hH))
      (le_sInf fun H hH ↦ Finset.inf_le (hSfin.mem_toFinset.mpr hH))
  rw [hEq]
  exact hFinInf hSfin.toFinset fun H hH ↦ hSfin.mem_toFinset.mp hH

/-- For a finite group `G`, `O.minTopSource = ⊥` if and only if `O ⊥ ⊤`. -/
theorem minTopSource_eq_bot_iff [Finite G] (O : SubgroupTransfer G) :
    O.minTopSource = ⊥ ↔ O ⊥ ⊤ :=
  ⟨fun h ↦ h ▸ O.rel_minTopSource_top,
    fun h ↦ _root_.eq_bot_iff.mpr (O.minTopSource_le_of_top h)⟩

end Disklike

/-! ### 4. Tulip Transfer System and Generating Complexity -/

section TulipAndComplexity

/-- The tulip `G`-transfer system $\mathrm{Tu}(G)$, consisting of all subgroup inclusions among
proper subgroups `K ≤ H < ⊤` together with the top identity arrow `⊤ → ⊤`. -/
def tulip (G : Type*) [Group G] : SubgroupTransfer G where
  rel := { p | p.1 ≤ p.2 ∧ (p.2 < ⊤ ∨ p.1 = ⊤) }
  le_of_rel h := h.1
  refl H := ⟨le_rfl, lt_or_eq_of_le le_top⟩
  conj {K H} g h := by
    refine ⟨PaperLib.Subgroup.conjMap_le_conjMap_iff.mpr h.1, ?_⟩
    rcases h.2 with hHlt | rfl
    · refine Or.inl (lt_of_le_of_ne le_top fun hEq ↦ hHlt.ne ?_)
      rw [← PaperLib.Subgroup.conjMap_top g] at hEq
      exact PaperLib.Subgroup.conjMap_inj.mp hEq
    · exact Or.inr (PaperLib.Subgroup.conjMap_top g)
  res {K H L} h hL := by
    refine ⟨inf_le_right, ?_⟩
    rcases h.2 with hHlt | rfl
    · exact Or.inl (lt_of_le_of_lt hL hHlt)
    · rcases lt_or_eq_of_le (le_top : L ≤ ⊤) with hLlt | rfl
      · exact Or.inl hLlt
      · exact Or.inr (top_inf_eq ⊤)
  trans {L K H} h₁ h₂ := by
    refine ⟨h₁.1.trans h₂.1, ?_⟩
    rcases h₂.2 with hHlt | rfl
    · exact Or.inl hHlt
    · exact Or.inr (h₁.2.resolve_left (lt_irrefl ⊤))

section GroupVar
variable {G : Type*} [Group G]

/-- Pointwise evaluation of `SubgroupTransfer.tulip G`. -/
@[grind =] theorem tulip_apply (K H : Subgroup G) :
    tulip G K H ↔ K ≤ H ∧ (H < ⊤ ∨ K = ⊤) := by rfl

/-- For every group `G`, the tulip transfer system `tulip G` is saturated. -/
theorem isSaturated_tulip : (tulip G).IsSaturated := by
  intro L K H hLK hKH hLH
  have hLH' := (tulip_apply L H).mp hLH
  exact (tulip_apply K H).mpr
    ⟨hKH, hLH'.2.elim Or.inl fun hLtop ↦ Or.inr (top_le_iff.mp (hLtop ▸ hLK))⟩

/-- For a nontrivial group `G`, `tulip G` is strictly smaller than `⊤` (`⊥ → ⊤` is absent). -/
theorem tulip_ne_top [Nontrivial G] : tulip G ≠ ⊤ := by
  intro hEq
  have hbot_top : tulip G ⊥ ⊤ := by rw [hEq, top_apply]; exact bot_le
  have hbot_eq_top : (⊥ : Subgroup G) = ⊤ := (tulip_apply ⊥ ⊤ |>.mp hbot_top).2.resolve_left
    (lt_irrefl ⊤)
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  exact hg (Subgroup.mem_bot.mp (hbot_eq_top.symm ▸ Subgroup.mem_top g))

/-- On a trivial group `[Subsingleton G]`, `tulip G` coincides with `⊤`. -/
theorem tulip_eq_top_of_subsingleton [Subsingleton G] : tulip G = ⊤ := by
  refine eq_top_iff.mpr fun K H hKH ↦ ⟨hKH, Or.inr ?_⟩
  ext x; simp [Subsingleton.elim x 1]

/-- `tulip G` is disklike if and only if `G` has no proper nontrivial subgroups. -/
theorem isDisklike_tulip_iff :
    (tulip G).IsDisklike ↔ ∀ H : Subgroup G, H = ⊥ ∨ H = ⊤ := by
  refine ⟨fun hd H ↦ ?_, fun hsub ↦ ?_⟩
  · rcases lt_or_eq_of_le (le_top : H ≤ ⊤) with hHlt | rfl
    · obtain ⟨M, hMtop, hEq⟩ :=
        (isDisklike_iff_forall_exists_top (tulip G)).mp hd ⟨bot_le, Or.inl hHlt⟩
      have hM : M = ⊤ := (tulip_apply M ⊤ |>.mp hMtop).2.resolve_left (lt_irrefl ⊤)
      rw [hM, top_inf_eq] at hEq
      exact Or.inl hEq.symm
    · exact Or.inr rfl
  · suffices tulip G = ⊥ by rw [this]; exact isDisklike_bot
    refine eq_bot_iff.mpr fun K H hKH ↦ ?_
    rcases (tulip_apply K H |>.mp hKH).2 with hHlt | rfl
    · have hHbot : H = ⊥ := (hsub H).resolve_right hHlt.ne
      exact (le_bot_iff.mp (hHbot ▸ hKH.1)).trans hHbot.symm
    · exact (top_le_iff.mp hKH.1).symm

/-- For a nontrivial group `G`, `tulip G` is disklike if and only if `Nat.card G` is prime. -/
theorem isDisklike_tulip_iff_prime_card [Nontrivial G] :
    (tulip G).IsDisklike ↔ Nat.Prime (Nat.card G) := by
  rw [isDisklike_tulip_iff]
  refine ⟨fun hsub ↦ ?_, fun hp ↦ ?_⟩
  · obtain ⟨g, hg⟩ := exists_ne (1 : G)
    have hz : Subgroup.zpowers g = ⊤ :=
      (hsub (Subgroup.zpowers g)).resolve_left (Subgroup.zpowers_ne_bot.mpr hg)
    have : IsMulCommutative G := ⟨⟨fun a b ↦ by
      obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hz ▸ Subgroup.mem_top a)
      obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hz ▸ Subgroup.mem_top b)
      rw [← zpow_add, ← zpow_add, add_comm]⟩⟩
    have hsimple : IsSimpleGroup G :=
      { toNontrivial := inferInstance, eq_bot_or_eq_top_of_normal := fun H _ ↦ hsub H }
    exact Group.is_simple_iff_prime_card.mp hsimple
  · have : Fact (Nat.card G).Prime := ⟨hp⟩
    exact fun H ↦ H.eq_bot_or_eq_top_of_prime_card

/-- A subset `B ⊆ Subgroup G × Subgroup G` is a generating set for `O : SubgroupTransfer G` if
every pair `(K, H) ∈ B` satisfies `K ≤ H` and `SubgroupTransfer.generate` on `B` equals `O`. -/
def IsGeneratingSet (O : SubgroupTransfer G) (B : Set (Subgroup G × Subgroup G)) : Prop :=
  (∀ p ∈ B, p.1 ≤ p.2) ∧ SubgroupTransfer.generate (fun K H ↦ (K, H) ∈ B) = O

/-- Definitional unfolding of `SubgroupTransfer.IsGeneratingSet`. -/
theorem isGeneratingSet_def (O : SubgroupTransfer G) (B : Set (Subgroup G × Subgroup G)) :
    O.IsGeneratingSet B ↔
      (∀ p ∈ B, p.1 ≤ p.2) ∧ SubgroupTransfer.generate (fun K H ↦ (K, H) ∈ B) = O := by rfl

/-- Every `O : SubgroupTransfer G` is generated by the set of all pairs `(K, H)` in `O`. -/
theorem isGeneratingSet_setOf_apply (O : SubgroupTransfer G) :
    O.IsGeneratingSet { p : Subgroup G × Subgroup G | O p.1 p.2 } :=
  ⟨fun _ hp ↦ O.le_of_apply hp,
    le_antisymm ((generate_le_iff fun _ _ h ↦ O.le_of_apply h).mpr fun _ _ h ↦ h)
      (le_generate_of_le fun _ _ h ↦ h)⟩

/-- A subset `B ⊆ Subgroup G × Subgroup G` is an inclusion-minimal generating set (minimal
generating basis) for `O` if `B` generates `O` and removing any single pair breaks generation. -/
def IsMinimalGeneratingSet (O : SubgroupTransfer G) (B : Set (Subgroup G × Subgroup G)) : Prop :=
  O.IsGeneratingSet B ∧ ∀ p ∈ B, ¬ O.IsGeneratingSet (B \ {p})

/-- Definitional unfolding of `SubgroupTransfer.IsMinimalGeneratingSet`. -/
theorem isMinimalGeneratingSet_def (O : SubgroupTransfer G) (B : Set (Subgroup G × Subgroup G)) :
    O.IsMinimalGeneratingSet B ↔
      O.IsGeneratingSet B ∧ ∀ p ∈ B, ¬ O.IsGeneratingSet (B \ {p}) := by rfl

/-- No minimal generating set of `O : SubgroupTransfer G` contains a reflexive pair `(H, H)`. -/
theorem not_fst_eq_snd_of_mem_isMinimalGeneratingSet {O : SubgroupTransfer G}
    {B : Set (Subgroup G × Subgroup G)} (hB : O.IsMinimalGeneratingSet B)
    {p : Subgroup G × Subgroup G} (hp : p ∈ B) : p.1 ≠ p.2 := by
  intro hEq
  refine hB.2 p hp ⟨fun q hq ↦ hB.1.1 q hq.1, ?_⟩
  rw [← hB.1.2]
  refine le_antisymm (generate_mono fun _ _ h ↦ h.1) ?_
  refine (generate_le_iff fun K H hKH ↦ hB.1.1 (K, H) hKH).mpr fun K H hKH ↦ ?_
  by_cases hKp : (K, H) = p
  · have hKH_eq : K = H := (congrArg Prod.fst hKp).trans (hEq.trans (congrArg Prod.snd hKp).symm)
    exact hKH_eq ▸ (generate _).refl_apply K
  · exact generate_of_le ⟨hKH, hKp⟩ (hB.1.1 (K, H) hKH)

/-- Over a finite group `G`, every generating set `B` of `O : SubgroupTransfer G` contains an
inclusion-minimal generating set `B₀ ⊆ B`. -/
theorem exists_isMinimalGeneratingSet_subset [Finite G] {O : SubgroupTransfer G}
    {B : Set (Subgroup G × Subgroup G)} (hB : O.IsGeneratingSet B) :
    ∃ B₀ ⊆ B, O.IsMinimalGeneratingSet B₀ := by
  classical
  have : Finite (Subgroup G) := Finite.of_injective SetLike.coe SetLike.coe_injective
  suffices ∀ n : ℕ, ∀ C : Set (Subgroup G × Subgroup G),
      C.ncard = n → O.IsGeneratingSet C → ∃ B₀ ⊆ C, O.IsMinimalGeneratingSet B₀ from
    this B.ncard B rfl hB
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro C hCcard hC
    by_cases hmin : ∀ p ∈ C, ¬ O.IsGeneratingSet (C \ {p})
    · exact ⟨C, Set.Subset.rfl, hC, hmin⟩
    · push Not at hmin
      obtain ⟨p, hpC, hCp⟩ := hmin
      have hlt : (C \ {p}).ncard < n := by
        have hpos : 0 < C.ncard := (Set.ncard_pos (Set.toFinite C)).mpr ⟨p, hpC⟩
        have hdiff := Set.ncard_sdiff_singleton_of_mem hpC
        omega
      obtain ⟨B₀, hB₀sub, hB₀min⟩ := ih (C \ {p}).ncard hlt (C \ {p}) rfl hCp
      exact ⟨B₀, hB₀sub.trans Set.sdiff_subset, hB₀min⟩

/-- Over a finite group `G`, every `O : SubgroupTransfer G` admits at least one minimal generating
set. -/
theorem exists_isMinimalGeneratingSet [Finite G] (O : SubgroupTransfer G) :
    ∃ B : Set (Subgroup G × Subgroup G), O.IsMinimalGeneratingSet B :=
  let ⟨B₀, _, hB₀⟩ := exists_isMinimalGeneratingSet_subset O.isGeneratingSet_setOf_apply
  ⟨B₀, hB₀⟩

/-- Generating complexity `c(O)` of a `G`-transfer system `O`, defined as the minimum cardinality
among all finite minimal generating bases of `O` (and `0` if none exists). -/
noncomputable def complexity (O : SubgroupTransfer G) : ℕ :=
  sInf { n : ℕ | ∃ B, B.Finite ∧ O.IsMinimalGeneratingSet B ∧ B.ncard = n }

/-- Definitional unfolding of `SubgroupTransfer.complexity`. -/
theorem complexity_def (O : SubgroupTransfer G) :
    O.complexity = sInf { n : ℕ | ∃ B, B.Finite ∧ O.IsMinimalGeneratingSet B ∧ B.ncard = n } := by
  rfl

/-- `O.complexity` is at most the cardinality `B.ncard` of any generating set `B` of `O`. -/
theorem complexity_le_of_isGeneratingSet [Finite G] {O : SubgroupTransfer G}
    {B : Set (Subgroup G × Subgroup G)} (hB : O.IsGeneratingSet B) : O.complexity ≤ B.ncard := by
  have : Finite (Subgroup G) := Finite.of_injective SetLike.coe SetLike.coe_injective
  obtain ⟨B₀, hsub, hmin⟩ := exists_isMinimalGeneratingSet_subset hB
  have hle₁ : O.complexity ≤ B₀.ncard :=
    csInf_le (OrderBot.bddBelow _) ⟨B₀, Set.toFinite B₀, hmin, rfl⟩
  exact hle₁.trans (Set.ncard_le_ncard hsub (Set.toFinite B))

/-- Equivalent characterization of `O.complexity` as the minimum cardinality over all generating
sets of `O`. -/
theorem complexity_eq_sInf_isGeneratingSet [Finite G] (O : SubgroupTransfer G) :
    O.complexity = sInf { n : ℕ | ∃ B, O.IsGeneratingSet B ∧ B.ncard = n } := by
  have : Finite (Subgroup G) := Finite.of_injective SetLike.coe SetLike.coe_injective
  obtain ⟨B_min, hB_min⟩ := O.exists_isMinimalGeneratingSet
  have hS₁ : { n : ℕ | ∃ B, B.Finite ∧ O.IsMinimalGeneratingSet B ∧ B.ncard = n }.Nonempty :=
    ⟨B_min.ncard, B_min, Set.toFinite B_min, hB_min, rfl⟩
  have hS₂ : { n : ℕ | ∃ B, O.IsGeneratingSet B ∧ B.ncard = n }.Nonempty :=
    ⟨B_min.ncard, B_min, hB_min.1, rfl⟩
  refine le_antisymm (le_csInf hS₂ ?_) (by
    rw [complexity_def]; refine le_csInf hS₁ ?_
    rintro n ⟨B, _, hB, rfl⟩; exact csInf_le (OrderBot.bddBelow _) ⟨B, hB.1, rfl⟩)
  rintro n ⟨B, hB, rfl⟩; exact complexity_le_of_isGeneratingSet hB

/-- The trivial `G`-transfer system `⊥` has generating complexity `0`. -/
@[simp] theorem complexity_bot : (⊥ : SubgroupTransfer G).complexity = 0 := by
  have hempty : (⊥ : SubgroupTransfer G).IsMinimalGeneratingSet ∅ :=
    ⟨⟨by simp, le_antisymm ((generate_le_iff (by simp)).mpr (by simp)) bot_le⟩, by simp⟩
  have hle : (⊥ : SubgroupTransfer G).complexity ≤ (∅ : Set (Subgroup G × Subgroup G)).ncard :=
    csInf_le (OrderBot.bddBelow _) ⟨∅, Set.finite_empty, hempty, rfl⟩
  rw [Set.ncard_empty] at hle; exact Nat.eq_zero_of_le_zero hle

/-- A `G`-transfer system on a finite group `G` has complexity `0` if and only if it equals `⊥`. -/
theorem complexity_eq_zero_iff [Finite G] {O : SubgroupTransfer G} :
    O.complexity = 0 ↔ O = ⊥ := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ h ▸ complexity_bot⟩
  have : Finite (Subgroup G) := Finite.of_injective SetLike.coe SetLike.coe_injective
  obtain ⟨B_min, hB_min⟩ := O.exists_isMinimalGeneratingSet
  have hmem : O.complexity ∈ { n : ℕ | ∃ B, B.Finite ∧ O.IsMinimalGeneratingSet B ∧ B.ncard = n } :=
    Nat.sInf_mem ⟨B_min.ncard, B_min, Set.toFinite B_min, hB_min, rfl⟩
  rw [h0] at hmem; obtain ⟨B, _, hB, hB0⟩ := hmem
  rw [← hB.1.2, (Set.ncard_eq_zero (s := B)).mp hB0]
  exact le_antisymm ((generate_le_iff (by simp)).mpr (by simp)) bot_le

end GroupVar

/-- Group transfer complexity `c(G)` of a group `G`, defined as the supremum (maximum for finite
`G`) of `O.complexity` over all `O : SubgroupTransfer G`. -/
noncomputable def groupComplexity (G : Type*) [Group G] : ℕ :=
  sSup (Set.range (complexity (G := G)))

/-- Definitional unfolding of `SubgroupTransfer.groupComplexity`. -/
theorem groupComplexity_def (G : Type*) [Group G] :
    groupComplexity G = sSup (Set.range (complexity (G := G))) := by rfl

/-- For every `O : SubgroupTransfer G` on a finite group `G`, `O.complexity ≤ groupComplexity G`. -/
theorem complexity_le_groupComplexity {G : Type*} [Group G] [Finite G] (O : SubgroupTransfer G) :
    O.complexity ≤ groupComplexity G :=
  le_csSup (Set.finite_range _).bddAbove (Set.mem_range_self O)

/-- For every finite group `G`, some `G`-transfer system attains `groupComplexity G`. -/
theorem exists_complexity_eq_groupComplexity (G : Type*) [Group G] [Finite G] :
    ∃ O : SubgroupTransfer G, O.complexity = groupComplexity G :=
  Set.mem_range.mp <| Nat.sSup_mem (Set.range_nonempty _) (Set.finite_range _).bddAbove

end TulipAndComplexity

end SubgroupTransfer

/-! ### 5. Infinite-Group Counterexample and Concrete Separation Witnesses -/

section CounterexamplesAndSeparations

/-- Transfer system on `Multiplicative ℤ` consisting of `⊥ → ⊥` together with all inclusions `K ≤ H`
among nontrivial subgroups `K ≠ ⊥`. -/
def intNontrivialTransfer : SubgroupTransfer (Multiplicative ℤ) where
  rel := { p | p.1 ≤ p.2 ∧ (p.1 = ⊥ → p.2 = ⊥) }
  le_of_rel h := h.1
  refl _ := ⟨le_rfl, id⟩
  conj g h := by
    refine ⟨PaperLib.Subgroup.conjMap_le_conjMap_iff.mpr h.1, fun hKbot ↦ ?_⟩
    rw [← PaperLib.Subgroup.conjMap_bot g] at hKbot ⊢
    exact congrArg (PaperLib.Subgroup.conjMap g) (h.2 (PaperLib.Subgroup.conjMap_inj.mp hKbot))
  res {K H L} h hL := by
    refine ⟨inf_le_right, fun hKL_bot ↦ ?_⟩
    by_contra hL_ne
    have hK_ne : K ≠ ⊥ := fun hK ↦ hL_ne (le_bot_iff.mp (h.2 hK ▸ hL))
    have hex : ∀ {M : Subgroup (Multiplicative ℤ)}, M ≠ ⊥ → ∃ z ∈ M, z ≠ 1 := by
      intro M hM; by_contra! hall
      exact hM (_root_.eq_bot_iff.mpr fun z hz ↦ Subgroup.mem_bot.mpr (hall z hz))
    obtain ⟨x, hxK, hx1⟩ := hex hK_ne
    obtain ⟨y, hyL, hy1⟩ := hex hL_ne
    let a : ℤ := Multiplicative.toAdd x
    let b : ℤ := Multiplicative.toAdd y
    have ha : a ≠ 0 := fun h0 ↦ hx1 (Multiplicative.toAdd.injective h0)
    have hb : b ≠ 0 := fun h0 ↦ hy1 (Multiplicative.toAdd.injective h0)
    let w : Multiplicative ℤ := Multiplicative.ofAdd (a * b)
    have hwK : w ∈ K := by
      have hw_eq : w = x ^ b := by
        change Multiplicative.ofAdd (a * b) = (Multiplicative.ofAdd a) ^ b
        rw [← ofAdd_zsmul, zsmul_eq_mul, Int.cast_id, mul_comm]
      exact hw_eq ▸ zpow_mem hxK b
    have hwL : w ∈ L := by
      have hw_eq : w = y ^ a := by
        change Multiplicative.ofAdd (a * b) = (Multiplicative.ofAdd b) ^ a
        rw [← ofAdd_zsmul, zsmul_eq_mul, Int.cast_id]
      exact hw_eq ▸ zpow_mem hyL a
    have hw_mem_bot : w ∈ (⊥ : Subgroup (Multiplicative ℤ)) :=
      hKL_bot ▸ Subgroup.mem_inf.mpr ⟨hwK, hwL⟩
    exact mul_ne_zero ha hb (Multiplicative.ofAdd.injective (Subgroup.mem_bot.mp hw_mem_bot))
  trans h₁ h₂ := ⟨h₁.1.trans h₂.1, fun hL ↦ h₂.2 (h₁.2 hL)⟩

/-- Pointwise evaluation of `PaperLib.AlgebraicTopology.intNontrivialTransfer`. -/
@[grind =] theorem intNontrivialTransfer_apply (K H : Subgroup (Multiplicative ℤ)) :
    intNontrivialTransfer K H ↔ K ≤ H ∧ (K = ⊥ → H = ⊥) := by rfl

/-- `intNontrivialTransfer` is a disklike transfer system on `Multiplicative ℤ`. -/
theorem isDisklike_intNontrivialTransfer : intNontrivialTransfer.IsDisklike := by
  rw [SubgroupTransfer.isDisklike_iff_forall_exists_top]
  intro K H hKH
  obtain ⟨hKH, hbot⟩ := (intNontrivialTransfer_apply K H).mp hKH
  by_cases hK : K = ⊥
  · rw [hK, hbot hK]; exact ⟨⊤, ⟨le_rfl, id⟩, (top_inf_eq ⊥).symm⟩
  · exact ⟨K, ⟨le_top, fun hEq ↦ absurd hEq hK⟩, (inf_eq_left.mpr hKH).symm⟩

/-- The normal top-transfer core of `intNontrivialTransfer` is the trivial subgroup `⊥`. -/
@[simp] theorem minTopSource_intNontrivialTransfer : intNontrivialTransfer.minTopSource = ⊥ := by
  refine eq_bot_iff.mpr fun x hx ↦ Subgroup.mem_bot.mpr ?_
  by_contra hx1
  let n : ℤ := Multiplicative.toAdd x
  have hn : n ≠ 0 := fun h0 ↦ hx1 (Multiplicative.toAdd.injective h0)
  let H : Subgroup (Multiplicative ℤ) := Subgroup.zpowers (Multiplicative.ofAdd (2 * n))
  have hH_ne : H ≠ ⊥ := Subgroup.zpowers_ne_bot.mpr fun h1 ↦ by
    have h2n : 2 * n = 0 := Multiplicative.ofAdd.injective h1; omega
  have hH_top : intNontrivialTransfer H ⊤ := ⟨le_top, fun hbot ↦ absurd hbot hH_ne⟩
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp
    (intNontrivialTransfer.minTopSource_le_of_top hH_top hx)
  have hmul : k * (2 * n) = n := by
    have hk' : Multiplicative.ofAdd (k • (2 * n)) = Multiplicative.ofAdd n := by rwa [ofAdd_zsmul]
    simpa [zsmul_eq_mul] using Multiplicative.ofAdd.injective hk'
  have hfactor : (2 * k - 1) * n = 0 := by
    calc (2 * k - 1) * n = k * (2 * n) - n := by rw [sub_mul, one_mul, mul_assoc, mul_left_comm 2]
    _ = 0 := sub_eq_zero.mpr hmul
  exact (mul_eq_zero.mp hfactor).elim (fun _ ↦ by omega) hn

/-- Sharpness of `[Finite G]` in `SubgroupTransfer.rel_minTopSource_top`: on `Multiplicative ℤ`,
`intNontrivialTransfer.minTopSource` does not transfer to `⊤`. -/
theorem not_intNontrivialTransfer_minTopSource_top :
    ¬ intNontrivialTransfer intNontrivialTransfer.minTopSource ⊤ := by
  rw [minTopSource_intNontrivialTransfer, intNontrivialTransfer_apply]
  rintro ⟨_, hbot⟩
  have hmem : Multiplicative.ofAdd (1 : ℤ) ∈ (⊥ : Subgroup (Multiplicative ℤ)) :=
    hbot rfl ▸ Subgroup.mem_top _
  have h10 : (1 : ℤ) = 0 := Multiplicative.ofAdd.injective (Subgroup.mem_bot.mp hmem)
  omega

/-- `sigma3TranspositionTransfer` is disklike (generated by `⟨(0 1)⟩ → ⊤`). -/
theorem isDisklike_sigma3TranspositionTransfer : sigma3TranspositionTransfer.IsDisklike :=
  ⟨fun K H ↦ K = sigma3SwapSubgroup ∧ H = ⊤,
    fun _ _ ⟨_, hH⟩ ↦ ⟨hH ▸ le_top, hH⟩, sigma3TranspositionTransfer_def.symm⟩

/-- `sigma3TranspositionTransfer` is not saturated: `⊥ ≤ alternatingGroup (Fin 3) ≤ ⊤` and `⊥ → ⊤`
is a transfer, whereas `alternatingGroup (Fin 3) → ⊤` is not. -/
theorem not_isSaturated_sigma3TranspositionTransfer :
    ¬ sigma3TranspositionTransfer.IsSaturated :=
  fun hsat ↦ not_sigma3TranspositionTransfer_alternating_top
    (hsat bot_le le_top sigma3TranspositionTransfer_bot_top)

/-- `sigma3TranspositionTransfer` has generating complexity `1`. -/
theorem complexity_sigma3TranspositionTransfer : sigma3TranspositionTransfer.complexity = 1 := by
  have hgen : sigma3TranspositionTransfer.IsGeneratingSet {(sigma3SwapSubgroup, ⊤)} := by
    refine ⟨?_, ?_⟩
    · rintro ⟨K, H⟩ hp
      rw [Set.mem_singleton_iff, Prod.mk.injEq] at hp; exact hp.2 ▸ le_top
    · rw [sigma3TranspositionTransfer_def]; congr 1; funext K H; simp [Prod.mk.injEq]
  have hle1 : sigma3TranspositionTransfer.complexity ≤ 1 := by
    simpa using SubgroupTransfer.complexity_le_of_isGeneratingSet hgen
  have hne_bot : sigma3TranspositionTransfer ≠ ⊥ := by
    intro hEq
    have hbt : (⊥ : SubgroupTransfer (Equiv.Perm (Fin 3))) ⊥ ⊤ :=
      hEq ▸ sigma3TranspositionTransfer_bot_top
    have hbt' : (⊥ : Subgroup (Equiv.Perm (Fin 3))) = ⊤ := (SubgroupTransfer.bot_apply ⊥ ⊤).mp hbt
    have hmem : Equiv.swap (0 : Fin 3) 1 ∈ (⊥ : Subgroup (Equiv.Perm (Fin 3))) :=
      hbt'.symm ▸ Subgroup.mem_top _
    exact absurd (Subgroup.mem_bot.mp hmem) (by decide)
  have hne0 : sigma3TranspositionTransfer.complexity ≠ 0 :=
    mt SubgroupTransfer.complexity_eq_zero_iff.mp hne_bot
  omega

/-- The transfer system on $C_6 = \mathrm{Multiplicative}(\mathrm{ZMod}\;6)$ generated by the single
bottom-to-order-2 transfer `⊥ → ⟨ofAdd 3⟩`. -/
def zmod6TwoTransfer : SubgroupTransfer (Multiplicative (ZMod 6)) :=
  SubgroupTransfer.generate
    (fun K H ↦ K = ⊥ ∧ H = Subgroup.zpowers (Multiplicative.ofAdd (3 : ZMod 6)))

/-- Definitional unfolding of `PaperLib.AlgebraicTopology.zmod6TwoTransfer`. -/
theorem zmod6TwoTransfer_def :
    zmod6TwoTransfer =
      SubgroupTransfer.generate
        (fun K H ↦ K = ⊥ ∧ H = Subgroup.zpowers (Multiplicative.ofAdd (3 : ZMod 6))) := by rfl

private lemma mem_zpowers_ofAdd_three_zmod6 {x : Multiplicative (ZMod 6)}
    (hx : x ∈ Subgroup.zpowers (Multiplicative.ofAdd (3 : ZMod 6))) :
    x = 1 ∨ x = Multiplicative.ofAdd (3 : ZMod 6) := by
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
  have hsq : (Multiplicative.ofAdd (3 : ZMod 6)) ^ (2 : ℤ) = 1 := by
    change Multiplicative.ofAdd ((2 : ℤ) • (3 : ZMod 6)) = Multiplicative.ofAdd 0; decide
  rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · left; have h2m : m + m = 2 * m := by omega
    rw [h2m, zpow_mul, hsq, one_zpow]
  · right; rw [zpow_add, zpow_mul, hsq, one_zpow, one_mul, zpow_one]

private lemma eq_bot_or_eq_zpowers_ofAdd_three_of_le
    {L : Subgroup (Multiplicative (ZMod 6))}
    (hL : L ≤ Subgroup.zpowers (Multiplicative.ofAdd (3 : ZMod 6))) :
    L = ⊥ ∨ L = Subgroup.zpowers (Multiplicative.ofAdd (3 : ZMod 6)) := by
  by_cases hmem : Multiplicative.ofAdd (3 : ZMod 6) ∈ L
  · exact Or.inr (le_antisymm hL (Subgroup.zpowers_le.mpr hmem))
  · refine Or.inl (eq_bot_iff.mpr fun x hx ↦ Subgroup.mem_bot.mpr ?_)
    exact (mem_zpowers_ofAdd_three_zmod6 (hL hx)).resolve_right fun hx3 ↦ hmem (hx3 ▸ hx)

private lemma zpowers_ofAdd_three_ne_bot :
    Subgroup.zpowers (Multiplicative.ofAdd (3 : ZMod 6)) ≠ ⊥ :=
  Subgroup.zpowers_ne_bot.mpr fun h1 ↦
    absurd (Multiplicative.ofAdd.injective h1 : (3 : ZMod 6) = 0) (by decide)

private lemma zpowers_ofAdd_three_ne_top :
    Subgroup.zpowers (Multiplicative.ofAdd (3 : ZMod 6)) ≠ ⊤ := by
  intro htop
  have hmem : Multiplicative.ofAdd (1 : ZMod 6) ∈
      Subgroup.zpowers (Multiplicative.ofAdd (3 : ZMod 6)) := htop ▸ Subgroup.mem_top _
  rcases mem_zpowers_ofAdd_three_zmod6 hmem with h10 | h13
  · exact absurd (Multiplicative.ofAdd.injective h10 : (1 : ZMod 6) = 0) (by decide)
  · exact absurd (Multiplicative.ofAdd.injective h13 : (1 : ZMod 6) = 3) (by decide)

/-- Pointwise characterization of `zmod6TwoTransfer`: its transfers are precisely the diagonal pairs
`K = H` and the single non-reflexive pair `(⊥, ⟨ofAdd 3⟩)`. -/
@[grind =] theorem zmod6TwoTransfer_apply_iff
    (K H : Subgroup (Multiplicative (ZMod 6))) :
    zmod6TwoTransfer K H ↔
      K = H ∨ (K = ⊥ ∧ H = Subgroup.zpowers (Multiplicative.ofAdd (3 : ZMod 6))) := by
  let C₂ : Subgroup (Multiplicative (ZMod 6)) :=
    Subgroup.zpowers (Multiplicative.ofAdd (3 : ZMod 6))
  let T : SubgroupTransfer (Multiplicative (ZMod 6)) :=
    { rel := { p | p.1 = p.2 ∨ (p.1 = ⊥ ∧ p.2 = C₂) }
      le_of_rel := fun h ↦ by
        simp only [Set.mem_ofPred_eq] at h
        exact h.elim Eq.le fun ⟨hA, _⟩ ↦ hA ▸ bot_le
      refl := fun _ ↦ Or.inl rfl
      conj := fun g h ↦ by
        have hconjA (A : Subgroup (Multiplicative (ZMod 6))) :
            PaperLib.Subgroup.conjMap g A = A := by
          ext x; rw [PaperLib.Subgroup.mem_conjMap]
          have hgx : g⁻¹ * x * g = x := by rw [mul_comm g⁻¹ x, mul_assoc, inv_mul_cancel, mul_one]
          rw [hgx]
        rwa [hconjA, hconjA]
      res := fun {A B L} h hL ↦ by
        simp only [Set.mem_ofPred_eq] at h ⊢
        rcases h with rfl | ⟨rfl, rfl⟩
        · exact Or.inl (inf_eq_right.mpr hL)
        · rcases eq_bot_or_eq_zpowers_ofAdd_three_of_le hL with rfl | rfl
          · exact Or.inl (bot_inf_eq ⊥)
          · exact Or.inr ⟨bot_inf_eq C₂, rfl⟩
      trans := fun {A B D} h₁ h₂ ↦ by
        simp only [Set.mem_ofPred_eq] at h₁ h₂ ⊢
        rcases h₁ with rfl | ⟨rfl, rfl⟩
        · exact h₂
        · rcases h₂ with rfl | ⟨hC₂_bot, _⟩
          · exact Or.inr ⟨rfl, rfl⟩
          · exact absurd hC₂_bot zpowers_ofAdd_three_ne_bot }
  have hle : zmod6TwoTransfer ≤ T := by
    rw [zmod6TwoTransfer_def]
    refine (SubgroupTransfer.generate_le_iff fun _ _ ⟨hA, _⟩ ↦ hA ▸ bot_le).mpr ?_
    rintro _ _ ⟨rfl, rfl⟩; exact Or.inr ⟨rfl, rfl⟩
  refine ⟨fun h ↦ hle h, ?_⟩
  rintro (rfl | ⟨rfl, rfl⟩)
  · exact zmod6TwoTransfer.refl_apply K
  · rw [zmod6TwoTransfer_def]; exact SubgroupTransfer.generate_of_le ⟨rfl, rfl⟩ bot_le

/-- `zmod6TwoTransfer` on `Multiplicative (ZMod 6)` is saturated. -/
theorem isSaturated_zmod6TwoTransfer : zmod6TwoTransfer.IsSaturated := by
  intro L K H hLK hKH hLH
  have hLH' := (zmod6TwoTransfer_apply_iff L H).mp hLH
  refine (zmod6TwoTransfer_apply_iff K H).mpr ?_
  rcases hLH' with rfl | ⟨rfl, rfl⟩
  · exact Or.inl (le_antisymm hKH hLK)
  · exact (eq_bot_or_eq_zpowers_ofAdd_three_of_le hKH).elim
      (fun hK ↦ hK ▸ Or.inr ⟨rfl, rfl⟩) (fun hK ↦ hK ▸ Or.inl rfl)

/-- `zmod6TwoTransfer` on `Multiplicative (ZMod 6)` is not disklike (separating saturation from
disklikeness). -/
theorem not_isDisklike_zmod6TwoTransfer : ¬ zmod6TwoTransfer.IsDisklike := by
  intro hd
  let C₂ : Subgroup (Multiplicative (ZMod 6)) :=
    Subgroup.zpowers (Multiplicative.ofAdd (3 : ZMod 6))
  have hbotC₂ : zmod6TwoTransfer ⊥ C₂ := (zmod6TwoTransfer_apply_iff ⊥ C₂).mpr (Or.inr ⟨rfl, rfl⟩)
  obtain ⟨M, hMtop, hEq⟩ :=
    (SubgroupTransfer.isDisklike_iff_forall_exists_top zmod6TwoTransfer).mp hd hbotC₂
  rcases (zmod6TwoTransfer_apply_iff M ⊤).mp hMtop with rfl | ⟨_, htopC₂⟩
  · rw [top_inf_eq] at hEq; exact zpowers_ofAdd_three_ne_bot hEq.symm
  · exact zpowers_ofAdd_three_ne_top htopC₂.symm

/-- The tulip transfer system `SubgroupTransfer.tulip (Multiplicative (ZMod 6))` is saturated yet
not disklike because `Nat.card (Multiplicative (ZMod 6)) = 6` is composite. -/
theorem not_isDisklike_tulip_zmod6 :
    ¬ (SubgroupTransfer.tulip (Multiplicative (ZMod 6))).IsDisklike := by
  have : Nontrivial (Multiplicative (ZMod 6)) :=
    ⟨⟨Multiplicative.ofAdd 0, Multiplicative.ofAdd 1, by decide⟩⟩
  rw [SubgroupTransfer.isDisklike_tulip_iff_prime_card]
  have hcard : Nat.card (Multiplicative (ZMod 6)) = 6 := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  rw [hcard]; decide

private lemma mem_zpowers_ofAdd_two_zmod6 {x : Multiplicative (ZMod 6)}
    (hx : x ∈ Subgroup.zpowers (Multiplicative.ofAdd (2 : ZMod 6))) :
    x = 1 ∨ x = Multiplicative.ofAdd (2 : ZMod 6) ∨ x = Multiplicative.ofAdd (4 : ZMod 6) := by
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
  have hcube : (Multiplicative.ofAdd (2 : ZMod 6)) ^ (3 : ℤ) = 1 := by
    change Multiplicative.ofAdd ((3 : ℤ) • (2 : ZMod 6)) = Multiplicative.ofAdd 0; decide
  have hk : k = 3 * (k / 3) + k % 3 := by omega
  have hmod : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
  rw [hk, zpow_add, zpow_mul, hcube, one_zpow, one_mul]
  rcases hmod with h0 | h1 | h2
  · left; rw [h0, zpow_zero]
  · right; left; rw [h1, zpow_one]
  · right; right; rw [h2]
    change Multiplicative.ofAdd ((2 : ℤ) • (2 : ZMod 6)) = Multiplicative.ofAdd 4; decide

private lemma eq_bot_or_eq_zpowers_ofAdd_two_of_le
    {L : Subgroup (Multiplicative (ZMod 6))}
    (hL : L ≤ Subgroup.zpowers (Multiplicative.ofAdd (2 : ZMod 6))) :
    L = ⊥ ∨ L = Subgroup.zpowers (Multiplicative.ofAdd (2 : ZMod 6)) := by
  by_cases hmem : Multiplicative.ofAdd (2 : ZMod 6) ∈ L
  · exact Or.inr (le_antisymm hL (Subgroup.zpowers_le.mpr hmem))
  · refine Or.inl (eq_bot_iff.mpr fun x hx ↦ Subgroup.mem_bot.mpr ?_)
    rcases mem_zpowers_ofAdd_two_zmod6 (hL hx) with rfl | rfl | rfl
    · rfl
    · exact absurd hx hmem
    · have hinv : (Multiplicative.ofAdd (4 : ZMod 6))⁻¹ = Multiplicative.ofAdd (2 : ZMod 6) := by
        change Multiplicative.ofAdd (-(4 : ZMod 6)) = Multiplicative.ofAdd 2; decide
      exact absurd (hinv ▸ inv_mem hx) hmem

private lemma zpowers_ofAdd_two_ne_bot :
    Subgroup.zpowers (Multiplicative.ofAdd (2 : ZMod 6)) ≠ ⊥ :=
  Subgroup.zpowers_ne_bot.mpr fun h1 ↦
    absurd (Multiplicative.ofAdd.injective h1 : (2 : ZMod 6) = 0) (by decide)

private lemma zpowers_ofAdd_two_ne_top :
    Subgroup.zpowers (Multiplicative.ofAdd (2 : ZMod 6)) ≠ ⊤ := by
  intro htop
  have hmem : Multiplicative.ofAdd (1 : ZMod 6) ∈
      Subgroup.zpowers (Multiplicative.ofAdd (2 : ZMod 6)) := htop ▸ Subgroup.mem_top _
  rcases mem_zpowers_ofAdd_two_zmod6 hmem with h10 | h12 | h14
  · exact absurd (Multiplicative.ofAdd.injective h10 : (1 : ZMod 6) = 0) (by decide)
  · exact absurd (Multiplicative.ofAdd.injective h12 : (1 : ZMod 6) = 2) (by decide)
  · exact absurd (Multiplicative.ofAdd.injective h14 : (1 : ZMod 6) = 4) (by decide)

private lemma zpowers_ofAdd_three_ne_two :
    Subgroup.zpowers (Multiplicative.ofAdd (3 : ZMod 6)) ≠
      Subgroup.zpowers (Multiplicative.ofAdd (2 : ZMod 6)) := by
  intro hEq
  have hmem : Multiplicative.ofAdd (3 : ZMod 6) ∈
      Subgroup.zpowers (Multiplicative.ofAdd (2 : ZMod 6)) :=
    hEq ▸ Subgroup.mem_zpowers _
  rcases mem_zpowers_ofAdd_two_zmod6 hmem with h30 | h32 | h34
  · exact absurd (Multiplicative.ofAdd.injective h30 : (3 : ZMod 6) = 0) (by decide)
  · exact absurd (Multiplicative.ofAdd.injective h32 : (3 : ZMod 6) = 2) (by decide)
  · exact absurd (Multiplicative.ofAdd.injective h34 : (3 : ZMod 6) = 4) (by decide)

private lemma subgroup_zmod6_cases (H : Subgroup (Multiplicative (ZMod 6))) :
    H = ⊥ ∨ H = Subgroup.zpowers (Multiplicative.ofAdd (3 : ZMod 6)) ∨
      H = Subgroup.zpowers (Multiplicative.ofAdd (2 : ZMod 6)) ∨ H = ⊤ := by
  let g₁ : Multiplicative (ZMod 6) := Multiplicative.ofAdd (1 : ZMod 6)
  let g₂ : Multiplicative (ZMod 6) := Multiplicative.ofAdd (2 : ZMod 6)
  let g₃ : Multiplicative (ZMod 6) := Multiplicative.ofAdd (3 : ZMod 6)
  let g₄ : Multiplicative (ZMod 6) := Multiplicative.ofAdd (4 : ZMod 6)
  let g₅ : Multiplicative (ZMod 6) := Multiplicative.ofAdd (5 : ZMod 6)
  have hmem_cases : ∀ x : Multiplicative (ZMod 6),
      x = 1 ∨ x = g₁ ∨ x = g₂ ∨ x = g₃ ∨ x = g₄ ∨ x = g₅ := by
    intro x
    have hval : ∀ a : ZMod 6, a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 := by decide
    rcases hval (Multiplicative.toAdd x) with h | h | h | h | h | h
    · exact Or.inl (Multiplicative.toAdd.injective h)
    · exact Or.inr (Or.inl (Multiplicative.toAdd.injective h))
    · exact Or.inr (Or.inr (Or.inl (Multiplicative.toAdd.injective h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (Multiplicative.toAdd.injective h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Multiplicative.toAdd.injective h)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Multiplicative.toAdd.injective h)))))
  have hg₂ : g₂ = g₁ * g₁ := by
    change Multiplicative.ofAdd (2 : ZMod 6) = Multiplicative.ofAdd (1 + 1); decide
  have hg₃ : g₃ = g₁ * g₂ := by
    change Multiplicative.ofAdd (3 : ZMod 6) = Multiplicative.ofAdd (1 + 2); decide
  have hg₄ : g₄ = g₂⁻¹ := by
    change Multiplicative.ofAdd (4 : ZMod 6) = Multiplicative.ofAdd (-(2 : ZMod 6)); decide
  have hg₅ : g₅ = g₁⁻¹ := by
    change Multiplicative.ofAdd (5 : ZMod 6) = Multiplicative.ofAdd (-(1 : ZMod 6)); decide
  have hg₂₃ : g₂ * g₃ = g₅ := by
    change Multiplicative.ofAdd ((2 : ZMod 6) + 3) = Multiplicative.ofAdd 5; decide
  by_cases h1 : g₁ ∈ H
  · right; right; right
    refine eq_top_iff.mpr fun x _ ↦ ?_
    have h2 : g₂ ∈ H := hg₂ ▸ mul_mem h1 h1
    rcases hmem_cases x with rfl | rfl | rfl | rfl | rfl | rfl
    · exact one_mem H
    · exact h1
    · exact h2
    · exact hg₃ ▸ mul_mem h1 h2
    · exact hg₄ ▸ inv_mem h2
    · exact hg₅ ▸ inv_mem h1
  · have h5 : g₅ ∉ H := fun h5' ↦ h1 (by simpa [hg₅] using inv_mem h5')
    by_cases h2 : g₂ ∈ H
    · have h3 : g₃ ∉ H := fun h3' ↦ h5 (hg₂₃ ▸ mul_mem h2 h3')
      right; right; left
      refine le_antisymm (fun x hx ↦ ?_) (Subgroup.zpowers_le.mpr h2)
      rcases hmem_cases x with rfl | rfl | rfl | rfl | rfl | rfl
      · exact one_mem _
      · exact absurd hx h1
      · exact Subgroup.mem_zpowers g₂
      · exact absurd hx h3
      · exact hg₄ ▸ inv_mem (Subgroup.mem_zpowers g₂)
      · exact absurd hx h5
    · have h4 : g₄ ∉ H := fun h4' ↦ h2 (by simpa [hg₄] using inv_mem h4')
      by_cases h3 : g₃ ∈ H
      · right; left
        refine le_antisymm (fun x hx ↦ ?_) (Subgroup.zpowers_le.mpr h3)
        rcases hmem_cases x with rfl | rfl | rfl | rfl | rfl | rfl
        · exact one_mem _
        · exact absurd hx h1
        · exact absurd hx h2
        · exact Subgroup.mem_zpowers g₃
        · exact absurd hx h4
        · exact absurd hx h5
      · left
        refine eq_bot_iff.mpr fun x hx ↦ Subgroup.mem_bot.mpr ?_
        rcases hmem_cases x with rfl | rfl | rfl | rfl | rfl | rfl
        · rfl
        · exact absurd hx h1
        · exact absurd hx h2
        · exact absurd hx h3
        · exact absurd hx h4
        · exact absurd hx h5

/-- Explicit pointwise characterization of `SubgroupTransfer.tulip (Multiplicative (ZMod 6))`:
its transfers are the diagonal pairs `K = H` together with `(⊥, ⟨ofAdd 3⟩)` and `(⊥, ⟨ofAdd 2⟩)`. -/
theorem tulip_zmod6_apply_iff (K H : Subgroup (Multiplicative (ZMod 6))) :
    SubgroupTransfer.tulip (Multiplicative (ZMod 6)) K H ↔
      K = H ∨
        (K = ⊥ ∧
          (H = Subgroup.zpowers (Multiplicative.ofAdd (3 : ZMod 6)) ∨
            H = Subgroup.zpowers (Multiplicative.ofAdd (2 : ZMod 6)))) := by
  let C₂ : Subgroup (Multiplicative (ZMod 6)) :=
    Subgroup.zpowers (Multiplicative.ofAdd (3 : ZMod 6))
  let C₃ : Subgroup (Multiplicative (ZMod 6)) :=
    Subgroup.zpowers (Multiplicative.ofAdd (2 : ZMod 6))
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨hKH, hHlt | rfl⟩ := (SubgroupTransfer.tulip_apply K H).mp h
    · rcases subgroup_zmod6_cases H with rfl | rfl | rfl | rfl
      · exact Or.inl (le_bot_iff.mp hKH)
      · rcases eq_bot_or_eq_zpowers_ofAdd_three_of_le hKH with rfl | rfl
        · exact Or.inr ⟨rfl, Or.inl rfl⟩
        · exact Or.inl rfl
      · rcases eq_bot_or_eq_zpowers_ofAdd_two_of_le hKH with rfl | rfl
        · exact Or.inr ⟨rfl, Or.inr rfl⟩
        · exact Or.inl rfl
      · exact absurd hHlt (lt_irrefl ⊤)
    · exact Or.inl (top_le_iff.mp hKH).symm
  · rintro (rfl | ⟨rfl, rfl | rfl⟩)
    · exact (SubgroupTransfer.tulip (Multiplicative (ZMod 6))).refl_apply K
    · exact (SubgroupTransfer.tulip_apply ⊥ C₂).mpr
        ⟨bot_le, Or.inl (lt_of_le_of_ne le_top zpowers_ofAdd_three_ne_top)⟩
    · exact (SubgroupTransfer.tulip_apply ⊥ C₃).mpr
        ⟨bot_le, Or.inl (lt_of_le_of_ne le_top zpowers_ofAdd_two_ne_top)⟩

/-- The tulip transfer system on $C_6 = \mathrm{Multiplicative}(\mathrm{ZMod}\;6)$ has generating
complexity `2` (minimally generated by `{(⊥, C₂), (⊥, C₃)}`). -/
theorem complexity_tulip_zmod6 :
    (SubgroupTransfer.tulip (Multiplicative (ZMod 6))).complexity = 2 := by
  let G := Multiplicative (ZMod 6)
  let C₂ : Subgroup G := Subgroup.zpowers (Multiplicative.ofAdd (3 : ZMod 6))
  let C₃ : Subgroup G := Subgroup.zpowers (Multiplicative.ofAdd (2 : ZMod 6))
  let Tu := SubgroupTransfer.tulip G
  have hgen2 : Tu.IsGeneratingSet ({(⊥, C₂), (⊥, C₃)} : Set (Subgroup G × Subgroup G)) := by
    refine ⟨?_, le_antisymm ?_ ?_⟩
    · rintro ⟨K, H⟩ (h | h)
      · rw [Prod.mk.injEq] at h; exact h.1 ▸ bot_le
      · rw [Set.mem_singleton_iff, Prod.mk.injEq] at h; exact h.1 ▸ bot_le
    · refine (SubgroupTransfer.generate_le_iff fun K H h ↦ ?_).mpr fun K H h ↦ ?_
      · rcases h with h | h
        · rw [Prod.mk.injEq] at h; exact h.1 ▸ bot_le
        · rw [Set.mem_singleton_iff, Prod.mk.injEq] at h; exact h.1 ▸ bot_le
      · rcases h with h | h
        · rw [Prod.mk.injEq] at h; rw [h.1, h.2]
          exact (tulip_zmod6_apply_iff ⊥ C₂).mpr (Or.inr ⟨rfl, Or.inl rfl⟩)
        · rw [Set.mem_singleton_iff, Prod.mk.injEq] at h; rw [h.1, h.2]
          exact (tulip_zmod6_apply_iff ⊥ C₃).mpr (Or.inr ⟨rfl, Or.inr rfl⟩)
    · intro K H hKH
      rcases (tulip_zmod6_apply_iff K H).mp hKH with rfl | ⟨rfl, rfl | rfl⟩
      · exact (SubgroupTransfer.generate _).refl_apply K
      · exact SubgroupTransfer.generate_of_le (Or.inl rfl) bot_le
      · exact SubgroupTransfer.generate_of_le (Or.inr rfl) bot_le
  have hle2 : Tu.complexity ≤ 2 := by
    have hcard : ({(⊥, C₂), (⊥, C₃)} : Set (Subgroup G × Subgroup G)).ncard ≤ 2 := by
      have hne : ((⊥, C₂) : Subgroup G × Subgroup G) ≠ (⊥, C₃) :=
        fun h ↦ zpowers_ofAdd_three_ne_two (congrArg Prod.snd h)
      rw [Set.ncard_pair hne]
    exact (SubgroupTransfer.complexity_le_of_isGeneratingSet hgen2).trans hcard
  have hge2 : 2 ≤ Tu.complexity := by
    by_contra hlt
    have : Finite (Subgroup G) := Finite.of_injective SetLike.coe SetLike.coe_injective
    obtain ⟨B_min, hB_min⟩ := Tu.exists_isMinimalGeneratingSet
    have hmem : Tu.complexity ∈
        { n : ℕ | ∃ B, B.Finite ∧ Tu.IsMinimalGeneratingSet B ∧ B.ncard = n } :=
      Nat.sInf_mem ⟨B_min.ncard, B_min, Set.toFinite B_min, hB_min, rfl⟩
    obtain ⟨B, hBfin, hBmin, hBcard⟩ := hmem
    have hB_lt : B.ncard < 2 := by omega
    have hcases : B.ncard = 0 ∨ B.ncard = 1 := by omega
    rcases hcases with h0 | h1
    · have hTu_bot : Tu = ⊥ :=
        SubgroupTransfer.complexity_eq_zero_iff.mp (hBcard.symm.trans h0)
      have hbotC₂ : (⊥ : SubgroupTransfer G) ⊥ C₂ :=
        hTu_bot ▸ (tulip_zmod6_apply_iff ⊥ C₂).mpr (Or.inr ⟨rfl, Or.inl rfl⟩)
      exact zpowers_ofAdd_three_ne_bot ((SubgroupTransfer.bot_apply ⊥ C₂).mp hbotC₂).symm
    · obtain ⟨⟨K, H⟩, rfl⟩ := Set.ncard_eq_one.mp h1
      have hKH_le : K ≤ H := hBmin.1.1 (K, H) (Set.mem_singleton _)
      have hKH_Tu : Tu K H :=
        hBmin.1.2 ▸ SubgroupTransfer.generate_of_le (Set.mem_singleton _) hKH_le
      rcases (tulip_zmod6_apply_iff K H).mp hKH_Tu with rfl | ⟨rfl, rfl | rfl⟩
      · exact SubgroupTransfer.not_fst_eq_snd_of_mem_isMinimalGeneratingSet
          hBmin (Set.mem_singleton _) rfl
      · have hEq2 : Tu = zmod6TwoTransfer := by
          rw [← hBmin.1.2, zmod6TwoTransfer_def]
          congr 1; funext A D; simp [Prod.mk.injEq]
        have hbotC₃ : zmod6TwoTransfer ⊥ C₃ :=
          hEq2 ▸ (tulip_zmod6_apply_iff ⊥ C₃).mpr (Or.inr ⟨rfl, Or.inr rfl⟩)
        rcases (zmod6TwoTransfer_apply_iff ⊥ C₃).mp hbotC₃ with hbot | ⟨_, hC₃C₂⟩
        · exact zpowers_ofAdd_two_ne_bot hbot.symm
        · exact zpowers_ofAdd_three_ne_two hC₃C₂.symm
      · let T₃ : SubgroupTransfer G :=
          { rel := { p | p.1 = p.2 ∨ (p.1 = ⊥ ∧ p.2 = C₃) }
            le_of_rel := fun h ↦ by
              simp only [Set.mem_ofPred_eq] at h
              exact h.elim Eq.le fun ⟨hA, _⟩ ↦ hA ▸ bot_le
            refl := fun _ ↦ Or.inl rfl
            conj := fun g h ↦ by
              have hconjA (A : Subgroup G) : PaperLib.Subgroup.conjMap g A = A := by
                ext x; rw [PaperLib.Subgroup.mem_conjMap]
                have hgx : g⁻¹ * x * g = x := by
                  rw [mul_comm g⁻¹ x, mul_assoc, inv_mul_cancel, mul_one]
                rw [hgx]
              rwa [hconjA, hconjA]
            res := fun {A B L} h hL ↦ by
              simp only [Set.mem_ofPred_eq] at h ⊢
              rcases h with rfl | ⟨rfl, rfl⟩
              · exact Or.inl (inf_eq_right.mpr hL)
              · rcases eq_bot_or_eq_zpowers_ofAdd_two_of_le hL with rfl | rfl
                · exact Or.inl (bot_inf_eq ⊥)
                · exact Or.inr ⟨bot_inf_eq C₃, rfl⟩
            trans := fun {A B D} h₁ h₂ ↦ by
              simp only [Set.mem_ofPred_eq] at h₁ h₂ ⊢
              rcases h₁ with rfl | ⟨rfl, rfl⟩
              · exact h₂
              · rcases h₂ with rfl | ⟨hC₃_bot, _⟩
                · exact Or.inr ⟨rfl, rfl⟩
                · exact absurd hC₃_bot zpowers_ofAdd_two_ne_bot }
        have hTu_le : Tu ≤ T₃ := by
          rw [← hBmin.1.2]
          refine (SubgroupTransfer.generate_le_iff fun A D h ↦ ?_).mpr fun A D h ↦ ?_
          · rw [Set.mem_singleton_iff, Prod.mk.injEq] at h; exact h.1 ▸ bot_le
          · rw [Set.mem_singleton_iff, Prod.mk.injEq] at h; exact Or.inr h
        have hbotC₂ : T₃ ⊥ C₂ :=
          hTu_le ((tulip_zmod6_apply_iff ⊥ C₂).mpr (Or.inr ⟨rfl, Or.inl rfl⟩))
        rcases hbotC₂ with hbot | ⟨_, hC₂C₃⟩
        · exact zpowers_ofAdd_three_ne_bot hbot.symm
        · exact zpowers_ofAdd_three_ne_two hC₂C₃
  exact le_antisymm hle2 hge2

end CounterexamplesAndSeparations

end PaperLib.AlgebraicTopology
