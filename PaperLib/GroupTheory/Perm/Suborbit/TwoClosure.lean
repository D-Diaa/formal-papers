module

public import PaperLib.GroupTheory.Perm.Suborbit.Derangement
public import Mathlib.GroupTheory.SpecificGroups.Alternating

import Mathlib.GroupTheory.GroupAction.MultipleTransitivity
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Perm.Fin

/-!
# The $2$-Closure of a Group Action, Wielandt's Block-Splitting Lemma, and $2$-Closed Criteria

For a group action `MulAction G Ω`, the module `PaperLib.GroupTheory.Perm.Suborbit.TwoClosure`
develops the **$2$-closure** `PaperLib.MulAction.twoClosure G Ω` (Wielandt, 1969), the largest
subgroup of `Equiv.Perm Ω` preserving every $G$-orbit on $\Omega \times \Omega$:
\[
  G^{(2),\Omega} = \{\sigma \in \mathrm{Sym}(\Omega) \mid \forall x, y \in \Omega,\,
    \exists g \in G,\, g \cdot x = \sigma(x) \land g \cdot y = \sigma(y)\}.
\]
An action is **$2$-closed** (`PaperLib.MulAction.IsTwoClosed G Ω`) when
`(MulAction.toPermHom G Ω).range = PaperLib.MulAction.twoClosure G Ω`. This module develops the
API for `twoClosure` and `IsTwoClosed`, Wielandt's piecewise pasting lemma, the existence of
prime-order derangements in `twoClosure G Ω` when `G` has a subgroup of order $p^2$ with orbits of
size $p$, and concrete witnesses on `Fin 3` and `Fin 4`, all proved under standard Lean axioms.

## Main definitions

- `PaperLib.MulAction.twoClosure`: the $2$-closure subgroup
  $G^{(2),\Omega} \le \mathrm{Sym}(\Omega)$ of a group action.
- `PaperLib.MulAction.IsTwoClosed`: predicate asserting that `(MulAction.toPermHom G Ω).range =
  PaperLib.MulAction.twoClosure G Ω`.

## Main results

- `PaperLib.MulAction.mem_twoClosure_iff`, `PaperLib.MulAction.twoClosure_def`,
  `PaperLib.MulAction.mem_twoClosure_iff_orbitRel`,
  `PaperLib.MulAction.toPermHom_range_le_twoClosure`, `PaperLib.MulAction.le_twoClosure`,
  `PaperLib.MulAction.isPretransitive_twoClosure`,
  `PaperLib.MulAction.orbitRel_twoClosure_prod_iff`, `PaperLib.MulAction.twoClosure_idem`,
  `PaperLib.MulAction.le_twoClosure_of_orbitRel_le`,
  `PaperLib.MulAction.twoClosure_eq_of_range_eq`, `PaperLib.MulAction.twoClosure_congr`: closure
  properties and equivariance of `twoClosure`.
- `PaperLib.MulAction.isTwoClosed_def`, `PaperLib.MulAction.isTwoClosed_iff`,
  `PaperLib.MulAction.isTwoClosed_subgroup_iff`, `PaperLib.MulAction.isTwoClosed_twoClosure`,
  `PaperLib.MulAction.isTwoClosed_perm`, `PaperLib.MulAction.isTwoClosed_top`,
  `PaperLib.MulAction.isTwoClosed_congr`, `PaperLib.MulAction.isTwoClosed_of_isCancelSMul`:
  characterizations of $2$-closed actions and $2$-closedness of free actions.
- `PaperLib.MulAction.mem_twoClosure_of_piecewise`,
  `PaperLib.MulAction.exists_prime_order_derangement_in_twoClosure_of_normal_card_sq`,
  `PaperLib.MulAction.exists_prime_order_derangement_of_isTwoClosed_of_normal_card_sq`:
  Wielandt's piecewise pasting lemma and prime-order derangement existence theorem.
- `PaperLib.MulAction.isTwoClosed_perm_fin_three`,
  `PaperLib.MulAction.isTwoClosed_zpowers_finRotate_four`,
  `PaperLib.MulAction.not_isTwoClosed_alternatingGroup_fin_four`: concrete witnesses.

## References

- H. Wielandt, *Permutation groups through invariant relations and invariant functions*,
  Department of Mathematics, The Ohio State University, 1969.
- J. D. Dixon and B. Mortimer, *Permutation Groups*, Springer, 1996,
  doi:10.1007/978-1-4612-0731-3.
- P. J. Cameron, M. Giudici, G. A. Jones, W. M. Kantor, M. H. Klin, D. Marušič, and L. A. Nowitz,
  *Transitive Permutation Groups Without Semiregular Subgroups*, J. London Math. Soc. (2002),
  doi:10.1112/s0024610702003484.
-/

public section

namespace PaperLib.MulAction

open _root_.MulAction

/-! ### 1. Definition and Basic API of `PaperLib.MulAction.twoClosure` -/

section TwoClosure

/-- The `$2$-closure` `G^{(2),\Omega}` of a `G`-action on `Ω`, defined as the subgroup of
`Equiv.Perm Ω` consisting of permutations agreeing with elements of `G` on every pair of points. -/
def twoClosure (G Ω : Type*) [Group G] [MulAction G Ω] : Subgroup (Equiv.Perm Ω) where
  carrier := {σ : Equiv.Perm Ω | ∀ x y : Ω, ∃ g : G, g • x = σ x ∧ g • y = σ y}
  one_mem' x y := ⟨1, one_smul G x, one_smul G y⟩
  mul_mem' {σ τ} hσ hτ x y := by
    obtain ⟨g₁, hg₁x, hg₁y⟩ := hτ x y
    obtain ⟨g₂, hg₂x, hg₂y⟩ := hσ (τ x) (τ y)
    exact ⟨g₂ * g₁, by rw [mul_smul, hg₁x, hg₂x, Equiv.Perm.mul_apply],
      by rw [mul_smul, hg₁y, hg₂y, Equiv.Perm.mul_apply]⟩
  inv_mem' {σ} hσ x y := by
    obtain ⟨g, hgx, hgy⟩ := hσ (σ⁻¹ x) (σ⁻¹ y)
    exact ⟨g⁻¹, by rw [inv_smul_eq_iff, hgx, Equiv.Perm.inv_def, Equiv.apply_symm_apply],
      by rw [inv_smul_eq_iff, hgy, Equiv.Perm.inv_def, Equiv.apply_symm_apply]⟩

/-- A permutation belongs to `twoClosure G Ω` if and only if on every pair `(x, y)` it agrees with
some `g : G`. -/
@[grind =]
theorem mem_twoClosure_iff {G Ω : Type*} [Group G] [MulAction G Ω] {σ : Equiv.Perm Ω} :
    σ ∈ twoClosure G Ω ↔ ∀ x y : Ω, ∃ g : G, g • x = σ x ∧ g • y = σ y :=
  Iff.rfl

/-- Set-level unfolding of `PaperLib.MulAction.twoClosure`. -/
theorem twoClosure_def (G Ω : Type*) [Group G] [MulAction G Ω] :
    (twoClosure G Ω : Set (Equiv.Perm Ω)) =
      {σ : Equiv.Perm Ω | ∀ x y : Ω, ∃ g : G, g • x = σ x ∧ g • y = σ y} :=
  Set.ext fun _ ↦ mem_twoClosure_iff

/-- A permutation belongs to `twoClosure G Ω` if and only if for every `(x, y) : Ω × Ω`,
`(σ x, σ y)` lies in the same `G`-orbit on `Ω × Ω` as `(x, y)`. -/
theorem mem_twoClosure_iff_orbitRel {G Ω : Type*} [Group G] [MulAction G Ω] {σ : Equiv.Perm Ω} :
    σ ∈ twoClosure G Ω ↔ ∀ x y : Ω, orbitRel G (Ω × Ω) (σ x, σ y) (x, y) := by
  simp only [mem_twoClosure_iff, orbitRel_apply, mem_orbit_iff, Prod.smul_mk, Prod.mk.injEq]

/-- The permutation representation image `(toPermHom G Ω).range` is contained in `twoClosure G Ω`.
-/
theorem toPermHom_range_le_twoClosure (G Ω : Type*) [Group G] [MulAction G Ω] :
    (toPermHom G Ω).range ≤ twoClosure G Ω := by
  rintro _ ⟨g, rfl⟩ x y
  exact ⟨g, rfl, rfl⟩

/-- Any subgroup `H ≤ Equiv.Perm Ω` is contained in its own `2`-closure `twoClosure H Ω`. -/
theorem le_twoClosure (Ω : Type*) (H : Subgroup (Equiv.Perm Ω)) :
    H ≤ twoClosure H Ω := fun σ hσ _ _ ↦ ⟨⟨σ, hσ⟩, rfl, rfl⟩

/-- The `2`-closure `twoClosure G Ω` is pretransitive on `Ω` whenever `G` is pretransitive on `Ω`.
-/
theorem isPretransitive_twoClosure (G Ω : Type*) [Group G] [MulAction G Ω]
    [IsPretransitive G Ω] : IsPretransitive (twoClosure G Ω) Ω :=
  ⟨fun x y ↦ let ⟨g, hg⟩ := exists_smul_eq G x y
    ⟨⟨toPermHom G Ω g, toPermHom_range_le_twoClosure G Ω ⟨g, rfl⟩⟩, hg⟩⟩

/-- `twoClosure G Ω` has the exact same orbit equivalence relation on `Ω × Ω` as `G`. -/
theorem orbitRel_twoClosure_prod_iff (G Ω : Type*) [Group G] [MulAction G Ω]
    (p q : Ω × Ω) :
    orbitRel (twoClosure G Ω) (Ω × Ω) p q ↔ orbitRel G (Ω × Ω) p q := by
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨σ, hσ⟩, rfl⟩
    obtain ⟨g, hgx, hgy⟩ := mem_twoClosure_iff.mp hσ q.1 q.2
    exact ⟨g, Prod.ext hgx hgy⟩
  · rintro ⟨g, rfl⟩
    exact ⟨⟨toPermHom G Ω g, toPermHom_range_le_twoClosure G Ω ⟨g, rfl⟩⟩, rfl⟩

/-- The `2`-closure operator is idempotent: `twoClosure (twoClosure G Ω) Ω = twoClosure G Ω`. -/
@[simp]
theorem twoClosure_idem (G Ω : Type*) [Group G] [MulAction G Ω] :
    twoClosure (twoClosure G Ω) Ω = twoClosure G Ω := by
  ext σ
  simp only [mem_twoClosure_iff]
  refine ⟨fun h x y ↦ ?_, fun h x y ↦ ⟨⟨σ, h⟩, rfl, rfl⟩⟩
  obtain ⟨⟨τ, hτ⟩, hx, hy⟩ := h x y
  obtain ⟨g, hgx, hgy⟩ := hτ x y
  exact ⟨g, hgx.trans hx, hgy.trans hy⟩

/-- If `K ≤ Equiv.Perm Ω` preserves every `G`-orbit on `Ω × Ω`, then `K ≤ twoClosure G Ω`. -/
theorem le_twoClosure_of_orbitRel_le {G Ω : Type*} [Group G] [MulAction G Ω]
    {K : Subgroup (Equiv.Perm Ω)}
    (hK : ∀ σ ∈ K, ∀ x y : Ω, orbitRel G (Ω × Ω) (σ x, σ y) (x, y)) :
    K ≤ twoClosure G Ω :=
  fun _ hσ ↦ mem_twoClosure_iff_orbitRel.mpr (hK _ hσ)

/-- Two actions with the same image in `Equiv.Perm Ω` have the same `2`-closure. -/
theorem twoClosure_eq_of_range_eq {G H Ω : Type*} [Group G] [Group H]
    [MulAction G Ω] [MulAction H Ω] (hr : (toPermHom G Ω).range = (toPermHom H Ω).range) :
    twoClosure G Ω = twoClosure H Ω := by
  ext σ
  simp only [mem_twoClosure_iff]
  refine forall₂_congr fun x y ↦ ?_
  constructor <;> rintro ⟨u, hux, huy⟩
  · obtain ⟨v, hv⟩ : toPermHom G Ω u ∈ (toPermHom H Ω).range := hr ▸ ⟨u, rfl⟩
    exact ⟨v, (DFunLike.congr_fun hv x).trans hux, (DFunLike.congr_fun hv y).trans huy⟩
  · obtain ⟨v, hv⟩ : toPermHom H Ω u ∈ (toPermHom G Ω).range := hr.symm ▸ ⟨u, rfl⟩
    exact ⟨v, (DFunLike.congr_fun hv x).trans hux, (DFunLike.congr_fun hv y).trans huy⟩

/-- Transporting a `Group` action along a surjective homomorphism and an equivariant bijection
`eΩ : Ω ≃ Ω'` conjugates `twoClosure G Ω` onto `twoClosure H Ω'` via `Equiv.permCongrHom eΩ`. -/
theorem twoClosure_congr {G H Ω Ω' : Type*} [Group G] [Group H] [MulAction G Ω] [MulAction H Ω']
    {φ : G → H} (hφ : Function.Surjective φ) (eΩ : Ω ≃ Ω')
    (he : ∀ (g : G) (x : Ω), eΩ (g • x) = φ g • eΩ x) :
    (twoClosure G Ω).map eΩ.permCongrHom.toMonoidHom = twoClosure H Ω' := by
  ext τ
  simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, mem_twoClosure_iff]
  refine ⟨?_, fun hτ ↦ ?_⟩
  · rintro ⟨σ, hσ, rfl⟩ x' y'
    obtain ⟨g, hgx, hgy⟩ := hσ (eΩ.symm x') (eΩ.symm y')
    refine ⟨φ g, ?_, ?_⟩
    · rw [← eΩ.apply_symm_apply x', ← he g (eΩ.symm x'), hgx]
      simp [Equiv.permCongrHom_coe, Equiv.permCongr_apply]
    · rw [← eΩ.apply_symm_apply y', ← he g (eΩ.symm y'), hgy]
      simp [Equiv.permCongrHom_coe, Equiv.permCongr_apply]
  · refine ⟨eΩ.symm.permCongrHom τ, fun x y ↦ ?_, ?_⟩
    · obtain ⟨h, hhx, hhy⟩ := hτ (eΩ x) (eΩ y)
      obtain ⟨g, rfl⟩ := hφ h
      refine ⟨g, eΩ.injective ?_, eΩ.injective ?_⟩
      · rw [he, hhx]; simp [Equiv.permCongrHom_coe, Equiv.permCongr_apply]
      · rw [he, hhy]; simp [Equiv.permCongrHom_coe, Equiv.permCongr_apply]
    · ext x'; change eΩ (eΩ.symm (τ (eΩ (eΩ.symm x')))) = τ x'; simp

end TwoClosure

/-! ### 2. `PaperLib.MulAction.IsTwoClosed` and Regular Actions -/

section IsTwoClosed

/-- A group action `MulAction G Ω` is **$2$-closed** if the permutation image
`(toPermHom G Ω).range` equals its $2$-closure `twoClosure G Ω`. -/
def IsTwoClosed (G Ω : Type*) [Group G] [MulAction G Ω] : Prop :=
  (toPermHom G Ω).range = twoClosure G Ω

/-- Definitional unfolding of `PaperLib.MulAction.IsTwoClosed`. -/
theorem isTwoClosed_def (G Ω : Type*) [Group G] [MulAction G Ω] :
    IsTwoClosed G Ω ↔ (toPermHom G Ω).range = twoClosure G Ω :=
  Iff.rfl

/-- Elementwise characterization of `PaperLib.MulAction.IsTwoClosed`. -/
theorem isTwoClosed_iff (G Ω : Type*) [Group G] [MulAction G Ω] :
    IsTwoClosed G Ω ↔ ∀ σ ∈ twoClosure G Ω, ∃ g : G, toPermHom G Ω g = σ := by
  rw [isTwoClosed_def, le_antisymm_iff, and_iff_right (toPermHom_range_le_twoClosure G Ω)]
  exact ⟨fun h σ hσ ↦ h hσ, fun h σ hσ ↦ h σ hσ⟩

/-- A subgroup `H ≤ Equiv.Perm Ω` is `2`-closed on `Ω` if and only if `H = twoClosure H Ω`. -/
theorem isTwoClosed_subgroup_iff (Ω : Type*) (H : Subgroup (Equiv.Perm Ω)) :
    IsTwoClosed H Ω ↔ H = twoClosure H Ω := by
  have hrange : (toPermHom H Ω).range = H := by
    ext σ
    refine ⟨?_, fun hσ ↦ ⟨⟨σ, hσ⟩, rfl⟩⟩
    rintro ⟨⟨τ, hτ⟩, rfl⟩
    exact hτ
  rw [isTwoClosed_def, hrange]

/-- The `2`-closure `twoClosure G Ω` is always `2`-closed on `Ω`. -/
theorem isTwoClosed_twoClosure (G Ω : Type*) [Group G] [MulAction G Ω] :
    IsTwoClosed (twoClosure G Ω) Ω :=
  (isTwoClosed_subgroup_iff Ω (twoClosure G Ω)).mpr (twoClosure_idem G Ω).symm

/-- The full symmetric group `Equiv.Perm Ω` is `2`-closed on `Ω`. -/
theorem isTwoClosed_perm (Ω : Type*) : IsTwoClosed (Equiv.Perm Ω) Ω := by
  rw [isTwoClosed_iff]
  exact fun σ _ ↦ ⟨σ, rfl⟩

/-- The top subgroup `(⊤ : Subgroup (Equiv.Perm Ω))` is `2`-closed on `Ω`. -/
theorem isTwoClosed_top (Ω : Type*) : IsTwoClosed (⊤ : Subgroup (Equiv.Perm Ω)) Ω := by
  rw [isTwoClosed_subgroup_iff]
  ext σ
  simp only [Subgroup.mem_top, mem_twoClosure_iff, Subgroup.smul_def, Equiv.Perm.smul_def,
    true_iff]
  exact fun _ _ ↦ ⟨⟨σ, trivial⟩, rfl, rfl⟩

/-- Invariance of `PaperLib.MulAction.IsTwoClosed` along an equivariant bijection `eΩ : Ω ≃ Ω'` and
a surjective group homomorphism `φ : G →* H`. -/
theorem isTwoClosed_congr {G H Ω Ω' : Type*} [Group G] [Group H] [MulAction G Ω] [MulAction H Ω']
    (φ : G →* H) (hφ : Function.Surjective φ) (eΩ : Ω ≃ Ω')
    (he : ∀ (g : G) (x : Ω), eΩ (g • x) = φ g • eΩ x) :
    IsTwoClosed G Ω ↔ IsTwoClosed H Ω' := by
  have hrange : (toPermHom G Ω).range.map eΩ.permCongrHom.toMonoidHom =
      (toPermHom H Ω').range := by
    ext τ
    simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MonoidHom.mem_range]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨g, rfl⟩, rfl⟩
      refine ⟨φ g, Equiv.ext fun x' ↦ ?_⟩
      change φ g • x' = eΩ (g • eΩ.symm x')
      rw [← eΩ.apply_symm_apply x', ← he g (eΩ.symm x'), eΩ.apply_symm_apply]
    · rintro ⟨h, rfl⟩
      obtain ⟨g, rfl⟩ := hφ h
      refine ⟨toPermHom G Ω g, ⟨g, rfl⟩, Equiv.ext fun x' ↦ ?_⟩
      change eΩ (g • eΩ.symm x') = φ g • x'
      rw [he, eΩ.apply_symm_apply]
  rw [isTwoClosed_def, isTwoClosed_def, ← hrange, ← twoClosure_congr hφ eΩ he]
  exact (Subgroup.map_injective eΩ.permCongrHom.injective).eq_iff.symm

/-- Every free group action (in particular, every regular group action) is `2`-closed. -/
theorem isTwoClosed_of_isCancelSMul (G Ω : Type*) [Group G] [MulAction G Ω]
    [IsCancelSMul G Ω] : IsTwoClosed G Ω := by
  rw [isTwoClosed_iff]
  intro σ hσ
  by_cases hne : Nonempty Ω
  · obtain ⟨x⟩ := hne
    obtain ⟨g, hgx, _⟩ := mem_twoClosure_iff.mp hσ x x
    refine ⟨g, Equiv.ext fun y ↦ ?_⟩
    obtain ⟨g', hg'x, hg'y⟩ := mem_twoClosure_iff.mp hσ x y
    have hgg' : g = g' := IsCancelSMul.right_cancel g g' x (hgx.trans hg'x.symm)
    rw [toPermHom_apply, toPerm_apply, hgg', hg'y]
  · have _ : IsEmpty Ω := not_nonempty_iff.mp hne
    exact ⟨1, Equiv.ext fun x ↦ (IsEmpty.false x).elim⟩

end IsTwoClosed

/-! ### 3. Wielandt's Block-Splitting Lemma and Prime-Order Derangements from $p^2$ Normal
Subgroups -/

section WielandtAndNormalCardSq

/-- **Wielandt's piecewise pasting lemma**: if `σ : Equiv.Perm Ω` acts by elements of a subgroup
`N ≤ G` on every pair of points in the same `N`-orbit and agrees with some `g : G` on every pair
of points in distinct `N`-orbits, then `σ ∈ twoClosure G Ω`. -/
theorem mem_twoClosure_of_piecewise {G Ω : Type*} [Group G] [MulAction G Ω]
    {σ : Equiv.Perm Ω} {N : Subgroup G}
    (hSame : ∀ x y : Ω, orbitRel N Ω x y → ∃ n : N, (n : G) • x = σ x ∧ (n : G) • y = σ y)
    (hDiff : ∀ x y : Ω, ¬ orbitRel N Ω x y → ∃ g : G, g • x = σ x ∧ g • y = σ y) :
    σ ∈ twoClosure G Ω := by
  intro x y
  by_cases hxy : orbitRel N Ω x y
  · obtain ⟨n, hnx, hny⟩ := hSame x y hxy
    exact ⟨n, hnx, hny⟩
  · exact hDiff x y hxy

private lemma stabilizer_subgroup_eq_of_isMulCommutative {G Ω : Type*} [Group G] [MulAction G Ω]
    {N : Subgroup G} [IsMulCommutative N] (n : N) (α : Ω) :
    stabilizer N ((n : G) • α) = stabilizer N α := by
  ext m
  simp only [mem_stabilizer_iff, Subgroup.smul_def]
  have hmn : (m : G) * (n : G) = (n : G) * (m : G) := congrArg Subtype.val (mul_comm' m n)
  rw [← mul_smul, hmn, mul_smul, smul_left_cancel_iff]

private lemma stabilizer_subgroup_eq_of_mem_orbit {G Ω : Type*} [Group G] [MulAction G Ω]
    {N : Subgroup G} [IsMulCommutative N] {x y : Ω} (hxy : orbitRel N Ω x y) :
    stabilizer N x = stabilizer N y := by
  obtain ⟨n, rfl⟩ := hxy
  exact stabilizer_subgroup_eq_of_isMulCommutative n y

private noncomputable def pickOffSubgroup {H : Type*} [Group H]
    (K : Subgroup H) (hK : K ≠ ⊤) : H :=
  (show ∃ h : H, h ∉ K by
    by_contra hall; push Not at hall
    exact hK (eq_top_iff.mpr fun h _ ↦ hall h)).choose

private lemma pickOffSubgroup_notMem {H : Type*} [Group H]
    (K : Subgroup H) (hK : K ≠ ⊤) : pickOffSubgroup K hK ∉ K :=
  (show ∃ h : H, h ∉ K by
    by_contra hall; push Not at hall
    exact hK (eq_top_iff.mpr fun h _ ↦ hall h)).choose_spec

private lemma pickOffSubgroup_eq_of_eq {H : Type*} [Group H]
    {K₁ K₂ : Subgroup H} (h₁ : K₁ ≠ ⊤) (h₂ : K₂ ≠ ⊤) (heq : K₁ = K₂) :
    pickOffSubgroup K₁ h₁ = pickOffSubgroup K₂ h₂ := by
  subst heq; rfl

private lemma stabilizer_ne_top_of_card_orbit_eq_prime {N Ω : Type*} [Group N] [MulAction N Ω]
    {p : ℕ} (hp : p.Prime) (α : Ω) (horb : Nat.card (orbit N α) = p) :
    stabilizer N α ≠ ⊤ := by
  intro htop
  have h1 : (stabilizer N α).index = 1 := Subgroup.index_eq_one.mpr htop
  rw [index_stabilizer, ← Nat.card_coe_set_eq, horb] at h1
  exact hp.ne_one h1

private lemma inf_stabilizer_eq_bot_of_notMem_orbit {N Ω : Type*} [Group N] [MulAction N Ω]
    {p : ℕ} (hp : p.Prime) [Finite N] (hN : Nat.card N = p ^ 2)
    {x y : Ω} (hx : Nat.card (orbit N x) = p) (hy : Nat.card (orbit N y) = p)
    (hne : stabilizer N x ≠ stabilizer N y) :
    stabilizer N x ⊓ stabilizer N y = ⊥ := by
  have hcard_stab (z : Ω) (hz : Nat.card (orbit N z) = p) :
      Nat.card (stabilizer N z) = p := by
    have hidx : (stabilizer N z).index = p := by rw [index_stabilizer, ← Nat.card_coe_set_eq, hz]
    have hmul := (stabilizer N z).card_mul_index
    rw [hidx, hN, sq] at hmul
    exact Nat.eq_of_mul_eq_mul_right hp.pos hmul
  have hdvd : Nat.card ↥(stabilizer N x ⊓ stabilizer N y) ∣ p := by
    rw [← hcard_stab x hx]
    exact Subgroup.card_dvd_of_le inf_le_left
  rcases (Nat.dvd_prime hp).mp hdvd with hbot | htop
  · exact Subgroup.card_eq_one.mp hbot
  · have h_eq_x : stabilizer N x ⊓ stabilizer N y = stabilizer N x :=
      Subgroup.eq_of_le_of_card_ge inf_le_left (by rw [htop, hcard_stab x hx])
    have h_eq_y : stabilizer N x ⊓ stabilizer N y = stabilizer N y :=
      Subgroup.eq_of_le_of_card_ge inf_le_right (by rw [htop, hcard_stab y hy])
    exact (hne (h_eq_x.symm.trans h_eq_y)).elim

/-- **Wielandt's blockwise prime-order derangement theorem**: suppose `G` acts on `Ω` (with
`Nonempty Ω`), and `N` is a finite subgroup of `G` (not required normal in `G`) of cardinality
`p ^ 2` for a prime `p` such that every `N`-orbit on `Ω` has cardinality `p`. Then
`twoClosure G Ω` contains a derangement `τ` of order `p` (constructed piecewise on each `N`-orbit
as `α ↦ n_{N_α} • α` where `n_K ∈ N \ K` depends only on the point stabilizer `K = N_α`). -/
theorem exists_prime_order_derangement_in_twoClosure_of_normal_card_sq
    {G Ω : Type*} [Group G] [MulAction G Ω] [Nonempty Ω]
    {N : Subgroup G} {p : ℕ} (hp : p.Prime)
    (hN : Nat.card N = p ^ 2) (horb : ∀ α : Ω, Nat.card (orbit N α) = p) :
    ∃ τ ∈ twoClosure G Ω, orderOf τ = p ∧ IsDerangement Ω τ := by
  have hfinN : Finite N := Nat.finite_of_card_ne_zero (hN ▸ pow_ne_zero 2 hp.ne_zero)
  have hp_fact : Fact p.Prime := ⟨hp⟩
  have hcommN : IsMulCommutative N := IsPGroup.isMulCommutative_of_card_eq_prime_sq hN
  let pick (α : Ω) : N :=
    pickOffSubgroup (stabilizer N α) (stabilizer_ne_top_of_card_orbit_eq_prime hp α (horb α))
  have hpick_notMem (α : Ω) : pick α ∉ stabilizer N α :=
    pickOffSubgroup_notMem (stabilizer N α) (stabilizer_ne_top_of_card_orbit_eq_prime hp α (horb α))
  have hpick_const {α β : Ω} (hst : stabilizer N α = stabilizer N β) : pick α = pick β :=
    pickOffSubgroup_eq_of_eq _ _ hst
  have hpick_orbit {α β : Ω} (h : orbitRel N Ω α β) : pick α = pick β :=
    hpick_const (stabilizer_subgroup_eq_of_mem_orbit h)
  have hpick_smul (n : N) (α : Ω) : pick ((n : G) • α) = pick α :=
    hpick_const (stabilizer_subgroup_eq_of_isMulCommutative n α)
  let f : Ω → Ω := fun α ↦ (pick α : G) • α
  have hf_pow (k : ℕ) (α : Ω) : f^[k] α = ((pick α : G) ^ k) • α := by
    induction k generalizing α with
    | zero => simp [f]
    | succ k ih =>
        rw [Function.iterate_succ_apply', ih α]
        have hpick_k : pick (((pick α : G) ^ k) • α) = pick α :=
          hpick_smul ((pick α) ^ k) α
        change ((pick (((pick α : G) ^ k) • α) : G)) • (((pick α : G) ^ k) • α) =
          ((pick α : G) ^ (k + 1)) • α
        rw [hpick_k, ← mul_smul, ← pow_succ']
  have hstab_idx (α : Ω) : (stabilizer N α).index = p := by
    rw [index_stabilizer, ← Nat.card_coe_set_eq, horb α]
  have hpick_pow_mem (α : Ω) : (pick α) ^ p ∈ stabilizer N α := by
    have _ : (stabilizer N α).Normal := Subgroup.normal_of_isMulCommutative _
    rw [← hstab_idx α]
    exact Subgroup.pow_index_mem (stabilizer N α) (pick α)
  have hf_p (α : Ω) : f^[p] α = α := by
    rw [hf_pow p α]
    have hm := mem_stabilizer_iff.mp (hpick_pow_mem α)
    simpa [Subgroup.smul_def, Subgroup.coe_pow] using hm
  have hsucc : (p - 1).succ = p := Nat.sub_add_cancel hp.one_le
  let τ : Equiv.Perm Ω :=
    { toFun := f
      invFun := f^[p - 1]
      left_inv := fun α ↦ by rw [← Function.iterate_succ_apply f (p - 1) α, hsucc, hf_p]
      right_inv := fun α ↦ by rw [← Function.iterate_succ_apply' f (p - 1) α, hsucc, hf_p] }
  have hτ_apply (α : Ω) : τ α = (pick α : G) • α := rfl
  have hτ_pow_p : τ ^ p = 1 := by
    ext α; change (τ ^ p) α = α; rw [Equiv.Perm.coe_pow]; exact hf_p α
  have hτ_der : IsDerangement Ω τ := fun α hα ↦ by
    change τ α = α at hα; rw [hτ_apply] at hα
    exact hpick_notMem α (mem_stabilizer_iff.mpr hα)
  have hτ_ne_one : τ ≠ 1 := by
    obtain ⟨α₀⟩ := ‹Nonempty Ω›; intro h1; exact hτ_der α₀ (by simp [h1])
  have hτ_order : orderOf τ = p := orderOf_eq_prime hτ_pow_p hτ_ne_one
  have hτ_mem : τ ∈ twoClosure G Ω := by
    refine mem_twoClosure_of_piecewise (N := N) (fun x y hxy ↦ ?_) (fun x y _hxy ↦ ?_)
    · exact ⟨pick x, (hτ_apply x).symm, by rw [hτ_apply, hpick_orbit hxy]⟩
    · by_cases hst : stabilizer N x = stabilizer N y
      · exact ⟨(pick x : G), (hτ_apply x).symm, by rw [hτ_apply, hpick_const hst]⟩
      · have hinf : stabilizer N x ⊓ stabilizer N y = ⊥ :=
          inf_stabilizer_eq_bot_of_notMem_orbit hp hN (horb x) (horb y) hst
        have _ : (stabilizer N x).Normal := Subgroup.normal_of_isMulCommutative _
        have _ : (stabilizer N y).Normal := Subgroup.normal_of_isMulCommutative _
        let φ : N →* (N ⧸ stabilizer N x) × (N ⧸ stabilizer N y) :=
          (QuotientGroup.mk' (stabilizer N x)).prod (QuotientGroup.mk' (stabilizer N y))
        have hker : φ.ker = ⊥ := by
          rw [MonoidHom.ker_prod, QuotientGroup.ker_mk', QuotientGroup.ker_mk', hinf]
        have hinj : Function.Injective φ := (MonoidHom.ker_eq_bot_iff φ).mp hker
        have hcard_prod : Nat.card ((N ⧸ stabilizer N x) × (N ⧸ stabilizer N y)) = p ^ 2 := by
          rw [Nat.card_prod, ← Subgroup.index_eq_card, ← Subgroup.index_eq_card,
            hstab_idx x, hstab_idx y, sq]
        have hsurj : Function.Surjective φ := by
          let _ : Fintype N := Fintype.ofFinite N
          let _ : Fintype ((N ⧸ stabilizer N x) × (N ⧸ stabilizer N y)) := Fintype.ofFinite _
          have heq_ft : Fintype.card N =
              Fintype.card ((N ⧸ stabilizer N x) × (N ⧸ stabilizer N y)) := by
            simpa only [Nat.card_eq_fintype_card] using hN.trans hcard_prod.symm
          exact (Finite.injective_iff_surjective_of_equiv (Fintype.equivOfCardEq heq_ft)).mp hinj
        obtain ⟨n, hn⟩ := hsurj (QuotientGroup.mk (pick x), QuotientGroup.mk (pick y))
        have hnx : (n : N)⁻¹ * pick x ∈ stabilizer N x :=
          QuotientGroup.eq.mp (congrArg Prod.fst hn)
        have hny : (n : N)⁻¹ * pick y ∈ stabilizer N y :=
          QuotientGroup.eq.mp (congrArg Prod.snd hn)
        have hnx' : (n : G) • x = (pick x : G) • x := by
          have h1 := mem_stabilizer_iff.mp hnx
          simp only [Subgroup.smul_def, Subgroup.coe_mul, Subgroup.coe_inv] at h1
          rw [mul_smul, inv_smul_eq_iff] at h1; exact h1.symm
        have hny' : (n : G) • y = (pick y : G) • y := by
          have h1 := mem_stabilizer_iff.mp hny
          simp only [Subgroup.smul_def, Subgroup.coe_mul, Subgroup.coe_inv] at h1
          rw [mul_smul, inv_smul_eq_iff] at h1; exact h1.symm
        exact ⟨n, hnx'.trans (hτ_apply x).symm, hny'.trans (hτ_apply y).symm⟩
  exact ⟨τ, hτ_mem, hτ_order, hτ_der⟩

/-- Corollary for `2`-closed faithful actions: under the hypotheses of
`exists_prime_order_derangement_in_twoClosure_of_normal_card_sq`, if `IsTwoClosed G Ω` and
`FaithfulSMul G Ω`, then `G` itself contains a derangement of order `p`. -/
theorem exists_prime_order_derangement_of_isTwoClosed_of_normal_card_sq
    {G Ω : Type*} [Group G] [MulAction G Ω] [FaithfulSMul G Ω] [Nonempty Ω]
    (h2 : IsTwoClosed G Ω) {N : Subgroup G} {p : ℕ} (hp : p.Prime)
    (hN : Nat.card N = p ^ 2) (horb : ∀ α : Ω, Nat.card (orbit N α) = p) :
    ∃ g : G, orderOf g = p ∧ IsDerangement Ω g := by
  obtain ⟨τ, hτmem, hτord, hτder⟩ :=
    exists_prime_order_derangement_in_twoClosure_of_normal_card_sq hp hN horb
  obtain ⟨g, hg⟩ := (isTwoClosed_iff G Ω).mp h2 τ hτmem
  have hgord : orderOf g = p := by
    have hinj : Function.Injective (toPermHom G Ω) := toPerm_injective
    rw [← orderOf_injective (toPermHom G Ω) hinj g, hg, hτord]
  have hgder : IsDerangement Ω g := fun α hα ↦ by
    apply hτder α
    rw [Equiv.Perm.smul_def, ← hg, toPermHom_apply, toPerm_apply]
    exact hα
  exact ⟨g, hgord, hgder⟩

end WielandtAndNormalCardSq

/-! ### 4. Concrete Witnesses -/

section ConcreteWitnesses

/-- The full symmetric group `Equiv.Perm (Fin 3)` acting naturally on `Fin 3` is `2`-closed. -/
theorem isTwoClosed_perm_fin_three : IsTwoClosed (Equiv.Perm (Fin 3)) (Fin 3) :=
  isTwoClosed_perm (Fin 3)

/-- The regular cyclic subgroup `Subgroup.zpowers (finRotate 4)` acting on `Fin 4` is `2`-closed. -/
theorem isTwoClosed_zpowers_finRotate_four :
    IsTwoClosed (Subgroup.zpowers (finRotate 4)) (Fin 4) := by
  have hpow : ∀ (k : ℕ) (hk : k < 4), (finRotate 4 ^ k) 0 = ⟨k, hk⟩ := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, ih (Nat.lt_of_succ_lt hk)]
        have hlast : (⟨k, Nat.lt_of_succ_lt hk⟩ : Fin 4) ≠ Fin.last 3 := by
          intro h
          have hv := congrArg Fin.val h
          simp at hv
          omega
        apply Fin.ext
        rw [coe_finRotate_of_ne_last hlast]
  have hpow4 : finRotate 4 ^ 4 = 1 := by
    ext x; fin_cases x <;> decide
  have hord4 : orderOf (finRotate 4) = 4 := by
    refine Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one hpow4) ?_
    have hpos : 0 < orderOf (finRotate 4) := orderOf_pos (finRotate 4)
    have hn : orderOf (finRotate 4) ≤ 4 :=
      Nat.le_of_dvd (by decide) (orderOf_dvd_of_pow_eq_one hpow4)
    have hnot : ∀ m ∈ ({1, 2, 3} : Finset ℕ), orderOf (finRotate 4) ≠ m := by
      intro m hm h
      have hp0 := congrArg (fun σ : Equiv.Perm (Fin 4) ↦ σ 0) (pow_orderOf_eq_one (finRotate 4))
      rw [h] at hp0
      rcases by simpa using hm with rfl | rfl | rfl <;> exact absurd hp0 (by decide)
    have h1 := hnot 1 (by simp)
    have h2 := hnot 2 (by simp)
    have h3 := hnot 3 (by simp)
    omega
  have hcancel : IsCancelSMul (Subgroup.zpowers (finRotate 4)) (Fin 4) := by
    rw [isCancelSMul_iff_eq_one_of_smul_eq]
    rintro ⟨g, hg⟩ x hx
    change g x = x at hx
    rcases Subgroup.mem_zpowers_iff.mp hg with ⟨k, rfl⟩
    let m : ℕ := x.val
    have hm : (finRotate 4 ^ m) 0 = x := hpow m x.isLt
    have h0 : (finRotate 4 ^ k) 0 = 0 := by
      have hc : (finRotate 4 ^ m) ((finRotate 4 ^ k) 0) = (finRotate 4 ^ m) 0 := by
        rw [← Equiv.Perm.mul_apply, ← zpow_natCast, ← zpow_add, add_comm, zpow_add,
          Equiv.Perm.mul_apply, zpow_natCast, hm]
        exact hx
      exact (finRotate 4 ^ m).injective hc
    have hk_mod : (finRotate 4 ^ k) = (finRotate 4) ^ (k % 4 : ℤ) := by
      have hzm := (zpow_mod_orderOf (finRotate 4) k).symm
      rwa [hord4] at hzm
    let r : ℕ := (k % 4).toNat
    have hr_lt : r < 4 := by omega
    have hr_eq : (r : ℤ) = k % 4 := Int.toNat_of_nonneg (Int.emod_nonneg k (by decide))
    have h0r : (finRotate 4 ^ r) 0 = 0 := by
      rw [← zpow_natCast, hr_eq, ← hk_mod]
      exact h0
    rw [hpow r hr_lt] at h0r
    have hr0 : r = 0 := congrArg Fin.val h0r
    have hk1 : finRotate 4 ^ k = 1 := by rw [hk_mod, ← hr_eq, hr0, Nat.cast_zero, zpow_zero]
    exact Subtype.ext hk1
  exact isTwoClosed_of_isCancelSMul _ _

/-- The alternating group `alternatingGroup (Fin 4)` acting naturally on `Fin 4` is NOT `2`-closed:
`alternatingGroup (Fin 4)` is `2`-transitive on `Fin 4`, so its `2`-closure is all of
`Equiv.Perm (Fin 4)`, which strictly contains `alternatingGroup (Fin 4)`. -/
theorem not_isTwoClosed_alternatingGroup_fin_four :
    ¬ IsTwoClosed (alternatingGroup (Fin 4)) (Fin 4) := by
  intro h2
  rw [isTwoClosed_subgroup_iff] at h2
  have h2tr : IsMultiplyPretransitive (alternatingGroup (Fin 4)) (Fin 4) 2 := by
    have h := alternatingGroup.isMultiplyPretransitive (Fin 4)
    simpa [Nat.card_fin] using h
  have hswap_mem : Equiv.swap (0 : Fin 4) 1 ∈ twoClosure (alternatingGroup (Fin 4)) (Fin 4) := by
    intro x y
    by_cases hxy : x = y
    · subst hxy
      have _ : IsPretransitive (alternatingGroup (Fin 4)) (Fin 4) :=
        isPretransitive_of_is_two_pretransitive (h2 := h2tr)
      obtain ⟨g, hgx⟩ := exists_smul_eq (alternatingGroup (Fin 4)) x (Equiv.swap (0 : Fin 4) 1 x)
      exact ⟨g, hgx, hgx⟩
    · have hne : Equiv.swap (0 : Fin 4) 1 x ≠ Equiv.swap (0 : Fin 4) 1 y :=
        (Equiv.swap (0 : Fin 4) 1).injective.ne hxy
      obtain ⟨g, hgx, hgy⟩ := (is_two_pretransitive_iff.mp h2tr) hxy hne
      exact ⟨g, hgx, hgy⟩
  rw [← h2, Equiv.Perm.mem_alternatingGroup] at hswap_mem
  have hsign := Equiv.Perm.sign_swap (x := (0 : Fin 4)) (y := 1) (by decide)
  rw [hswap_mem] at hsign
  exact absurd hsign (by decide)

end ConcreteWitnesses

end PaperLib.MulAction
