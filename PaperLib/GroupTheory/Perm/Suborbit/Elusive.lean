module

public import PaperLib.GroupTheory.FiniteSimpleGroup.PrimitiveSocle
public import PaperLib.GroupTheory.Perm.Suborbit.TwoClosure

import Mathlib.Algebra.IsPrimePow
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.Sylow
import Mathlib.Tactic.FinCases
import PaperLib.GroupTheory.Perm.Suborbit.CameronCohen
import TauCeti.GroupTheory.GroupAction.FinRotate
import TauCeti.RepresentationTheory.FrobeniusGroup.Basic

/-!
# Elusive Permutation Actions, Fixity, and the Polycirculant Conjecture

In `PaperLib.GroupTheory.Perm.Suborbit.Elusive`, a faithful transitive action of a group `G` on a
nontrivial set `Ω` is **elusive** (`PaperLib.MulAction.IsElusive G Ω`) if `G` contains no
derangement of prime order. The **polycirculant conjecture**
(`PaperLib.MulAction.PolycirculantConjecture`, Klin 1995) asserts that no finite $2$-closed group
action is elusive, equivalently that every finite $2$-closed transitive permutation group of degree
at least $2$ contains a fixed-point-free element of prime order (a semiregular element of prime
order).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.MulAction.IsElusive`: elusive permutation action predicate.
- `PaperLib.MulAction.PolycirculantConjecture`: the Klin–Marušič polycirculant conjecture.
- `PaperLib.MulAction.HasFixity`, `PaperLib.MulAction.fixity`: maximum fixed-point count among
  nonidentity elements (with `fixity` totalized to `0` when undefined).

## Main results

- `PaperLib.MulAction.isElusive_def`, `PaperLib.MulAction.isElusive_iff`,
  `PaperLib.MulAction.isElusive_congr`, `PaperLib.MulAction.polycirculantConjecture_def`: basic
  API and equivariant invariance of elusive actions.
- `PaperLib.MulAction.hasFixity_def`, `PaperLib.MulAction.hasFixity_iff`,
  `PaperLib.MulAction.fixity_def`, `PaperLib.MulAction.hasFixity_fixity`,
  `PaperLib.MulAction.hasFixity_zero_iff_isRegular`,
  `PaperLib.MulAction.hasFixity_one_iff_isFrobeniusAction`,
  `PaperLib.MulAction.not_isElusive_of_hasFixity_zero`,
  `PaperLib.MulAction.not_isElusive_of_isFrobeniusAction`: fixity, regularity/Frobenius bridges,
  and non-elusiveness results (via `TauCeti.frobeniusKernelSubgroup`).
- `PaperLib.MulAction.dvd_natCard_stabilizer_iff_dvd_natCard_of_isElusive`,
  `PaperLib.MulAction.not_isPrimePow_natCard_of_isElusive`,
  `PaperLib.MulAction.exists_mulEquiv_orbit_equiv_of_normal`,
  `PaperLib.MulAction.natCard_orbit_normal_eq`, `PaperLib.MulAction.natCard_stabilizer_normal_eq`,
  `PaperLib.MulAction.stabilizer_normal_eq_bot_iff`,
  `PaperLib.MulAction.stabilizer_subgroup_ne_bot_of_isElusive_of_normal`,
  `PaperLib.MulAction.not_isCancelSMul_of_isElusive_of_normal`,
  `PaperLib.MulAction.not_isCyclic_of_isElusive_of_normal`,
  `PaperLib.MulAction.natCard_mul_sub_one_le_of_stabilizer_card`,
  `PaperLib.MulAction.natCard_mul_minFac_sub_one_le_of_stabilizer_ne_bot`: structural criteria
  (Giudici–Morgan–Potočnik–Verret, Arezoomand–Abdollahi–Spiga, Dixon–Mortimer) and Saxl–Shalev
  double-counting bounds.
- Generalized abelian Wielandt block-splitting theorem in `PaperLib.MulAction`:
  `exists_prime_order_derangement_in_twoClosure_of_isMulCommutative_of_card_orbit_eq_prime` and
  `exists_prime_order_derangement_of_isTwoClosed_of_isMulCommutative_of_card_orbit_eq_prime`
  (prime-order derangements in `twoClosure` and `IsTwoClosed` actions).
- `PaperLib.MulAction.hasFixity_zpowers_finRotate_four`,
  `PaperLib.MulAction.not_isElusive_zpowers_finRotate_four`,
  `PaperLib.MulAction.hasFixity_perm_fin_three`,
  `PaperLib.MulAction.not_isElusive_perm_fin_three`, `PaperLib.MulAction.hasFixity_perm_fin_four`:
  concrete benchmark witnesses.

## References

- P. J. Cameron, M. Giudici, G. A. Jones, W. M. Kantor, M. H. Klin, D. Marušič, and L. A. Nowitz,
  *Transitive Permutation Groups Without Semiregular Subgroups*, J. London Math. Soc. (2002),
  doi:10.1112/s0024610702003484.
- J. Saxl and A. Shalev, *The Fixity of Permutation Groups*, J. Algebra (1995),
  doi:10.1006/jabr.1995.1171.
- M. Giudici, L. Morgan, P. Potočnik, and G. Verret, *Elusive groups of automorphisms of digraphs
  of small valency*, European J. Combin. (2014), doi:10.1016/j.ejc.2014.11.004.
- J. D. Dixon and B. Mortimer, *Permutation Groups*, Springer, 1996,
  doi:10.1007/978-1-4612-0731-3.
- H. Wielandt, *Finite Permutation Groups*, Academic Press, 1964, ISBN `978-0-12-749650-4`.
- M. Arezoomand, *Fixity of elusive groups and the polycirculant conjecture*, arXiv:2102.11900.
-/

public section

namespace PaperLib.MulAction

open Function
open _root_.MulAction

/-! ### 1. Elusive Actions and the Polycirculant Conjecture -/

section ElusiveAndConjecture

/-- A group action of `G` on `Ω` is **elusive** if it is faithful and pretransitive on a
nontrivial set `Ω`, and no element of `G` of prime order acts as a derangement on `Ω`. -/
def IsElusive (G Ω : Type*) [Group G] [MulAction G Ω] : Prop :=
  FaithfulSMul G Ω ∧ Nontrivial Ω ∧ IsPretransitive G Ω ∧
    ∀ g : G, (orderOf g).Prime → ¬ IsDerangement Ω g

/-- Definitional characterization of `PaperLib.MulAction.IsElusive`. -/
theorem isElusive_def (G Ω : Type*) [Group G] [MulAction G Ω] :
    IsElusive G Ω =
      (FaithfulSMul G Ω ∧ Nontrivial Ω ∧ IsPretransitive G Ω ∧
        ∀ g : G, (orderOf g).Prime → ¬ IsDerangement Ω g) :=
  propext Iff.rfl

/-- Logical characterization of `PaperLib.MulAction.IsElusive`. -/
@[grind =]
theorem isElusive_iff (G Ω : Type*) [Group G] [MulAction G Ω] :
    IsElusive G Ω ↔
      FaithfulSMul G Ω ∧ Nontrivial Ω ∧ IsPretransitive G Ω ∧
        ∀ g : G, (orderOf g).Prime → ¬ IsDerangement Ω g :=
  Iff.rfl

/-- An elusive action is faithful. -/
theorem IsElusive.faithfulSMul {G Ω : Type*} [Group G] [MulAction G Ω]
    (h : IsElusive G Ω) : FaithfulSMul G Ω :=
  h.1

/-- The carrier of an elusive action is nontrivial. -/
theorem IsElusive.nontrivial {G Ω : Type*} [Group G] [MulAction G Ω]
    (h : IsElusive G Ω) : Nontrivial Ω :=
  h.2.1

/-- An elusive action is pretransitive. -/
theorem IsElusive.isPretransitive {G Ω : Type*} [Group G] [MulAction G Ω]
    (h : IsElusive G Ω) : IsPretransitive G Ω :=
  h.2.2.1

/-- No element of prime order in an elusive action is a derangement. -/
theorem IsElusive.not_isDerangement_of_prime_orderOf {G Ω : Type*} [Group G] [MulAction G Ω]
    (h : IsElusive G Ω) {g : G} (hg : (orderOf g).Prime) : ¬ IsDerangement Ω g :=
  h.2.2.2 g hg

/-- Every element of prime order in an elusive action fixes at least one point of `Ω`. -/
theorem IsElusive.exists_smul_eq_of_prime_orderOf {G Ω : Type*} [Group G] [MulAction G Ω]
    (h : IsElusive G Ω) {g : G} (hg : (orderOf g).Prime) : ∃ ω : Ω, g • ω = ω := by
  have hnot := h.not_isDerangement_of_prime_orderOf hg
  rw [isDerangement_def] at hnot
  push Not at hnot
  exact hnot

/-- The acting group of an elusive action is nontrivial. -/
theorem IsElusive.nontrivial_group {G Ω : Type*} [Group G] [MulAction G Ω]
    (h : IsElusive G Ω) : Nontrivial G := by
  have _ : Nontrivial Ω := h.nontrivial
  have _ : IsPretransitive G Ω := h.isPretransitive
  obtain ⟨x, y, hxy⟩ := exists_pair_ne Ω
  obtain ⟨g, rfl⟩ := exists_smul_eq G x y
  exact ⟨⟨g, 1, fun hg ↦ hxy (by rw [hg, one_smul])⟩⟩

/-- Every group acting elusively on a finite set is finite. -/
theorem IsElusive.finite_group {G Ω : Type*} [Group G] [MulAction G Ω] [Finite Ω]
    (h : IsElusive G Ω) : Finite G := by
  have _ : FaithfulSMul G Ω := h.faithfulSMul
  exact Finite.of_injective (toPermHom G Ω) toPerm_injective

private lemma isElusive_imp_of_equiv {G H Ω Ω' : Type*} [Group G] [Group H]
    [MulAction G Ω] [MulAction H Ω'] (eG : G ≃* H) (eΩ : Ω ≃ Ω')
    (he : ∀ (g : G) (ω : Ω), eΩ (g • ω) = eG g • eΩ ω) (h : IsElusive G Ω) :
    IsElusive H Ω' := by
  have _ : FaithfulSMul G Ω := h.faithfulSMul
  have _ : Nontrivial Ω := h.nontrivial
  have _ : IsPretransitive G Ω := h.isPretransitive
  have hfaith : FaithfulSMul H Ω' := ⟨fun {h₁ h₂} hh ↦ by
    apply eG.symm.injective
    refine eq_of_smul_eq_smul (α := Ω) fun ω ↦ eΩ.injective ?_
    rw [he, he, eG.apply_symm_apply, eG.apply_symm_apply, hh (eΩ ω)]⟩
  have hnt : Nontrivial Ω' := by
    obtain ⟨x, y, hxy⟩ := exists_pair_ne Ω
    exact ⟨⟨eΩ x, eΩ y, fun h ↦ hxy (eΩ.injective h)⟩⟩
  have htr : IsPretransitive H Ω' := ⟨fun x' y' ↦ by
    obtain ⟨g, hg⟩ := exists_smul_eq G (eΩ.symm x') (eΩ.symm y')
    refine ⟨eG g, ?_⟩
    rw [← eΩ.apply_symm_apply x', ← he, hg, eΩ.apply_symm_apply]⟩
  refine ⟨hfaith, hnt, htr, fun h₀ hh₀ hder ↦ ?_⟩
  have hord : (orderOf (eG.symm h₀)).Prime := by rwa [eG.symm.orderOf_eq]
  refine h.not_isDerangement_of_prime_orderOf hord ?_
  refine (isDerangement_congr eΩ fun ω ↦ ?_).mpr hder
  rw [he, eG.apply_symm_apply]

/-- Invariance of `PaperLib.MulAction.IsElusive` along a group isomorphism `eG : G ≃* H` and an
equivariant bijection `eΩ : Ω ≃ Ω'`. -/
theorem isElusive_congr {G H Ω Ω' : Type*} [Group G] [Group H] [MulAction G Ω] [MulAction H Ω']
    (eG : G ≃* H) (eΩ : Ω ≃ Ω') (he : ∀ (g : G) (ω : Ω), eΩ (g • ω) = eG g • eΩ ω) :
    IsElusive G Ω ↔ IsElusive H Ω' := by
  refine ⟨isElusive_imp_of_equiv eG eΩ he, isElusive_imp_of_equiv eG.symm eΩ.symm fun h ω' ↦ ?_⟩
  apply eΩ.injective
  rw [eΩ.apply_symm_apply, he, eG.apply_symm_apply, eΩ.apply_symm_apply]

/-- **The Polycirculant Conjecture** (Klin, 1995): no finite $2$-closed group action is
elusive; equivalently, every finite $2$-closed transitive permutation group of degree at least $2$
contains a derangement of prime order. -/
def PolycirculantConjecture.{u, v} : Prop :=
  ∀ (G : Type u) (Ω : Type v) [Group G] [MulAction G Ω] [Finite G] [Finite Ω],
    IsTwoClosed G Ω → ¬ IsElusive G Ω

/-- Definitional characterization of `PaperLib.MulAction.PolycirculantConjecture`. -/
theorem polycirculantConjecture_def.{u, v} :
    PolycirculantConjecture.{u, v} ↔
      ∀ (G : Type u) (Ω : Type v) [Group G] [MulAction G Ω] [Finite G] [Finite Ω],
        IsTwoClosed G Ω → ¬ IsElusive G Ω :=
  Iff.rfl

end ElusiveAndConjecture

/-! ### 2. Fixity, Regularity, and Frobenius Non-Elusiveness -/

section Fixity

/-- `HasFixity G Ω f` asserts that `f : ℕ` is the maximum number of fixed points among all
nonidentity elements of `G` acting on `Ω` (with each fixed-point set finite and `f` attained). -/
def HasFixity (G Ω : Type*) [Group G] [MulAction G Ω] (f : ℕ) : Prop :=
  (∃ g : G, g ≠ 1 ∧ (fixedBy Ω g).Finite ∧ (fixedBy Ω g).ncard = f) ∧
    ∀ g : G, g ≠ 1 → (fixedBy Ω g).Finite ∧ (fixedBy Ω g).ncard ≤ f

/-- Definitional equality unfolding `PaperLib.MulAction.HasFixity`. -/
theorem hasFixity_def (G Ω : Type*) [Group G] [MulAction G Ω] (f : ℕ) :
    HasFixity G Ω f =
      ((∃ g : G, g ≠ 1 ∧ (fixedBy Ω g).Finite ∧ (fixedBy Ω g).ncard = f) ∧
        ∀ g : G, g ≠ 1 → (fixedBy Ω g).Finite ∧ (fixedBy Ω g).ncard ≤ f) :=
  propext Iff.rfl

/-- Logical characterization of `PaperLib.MulAction.HasFixity`. -/
@[grind =]
theorem hasFixity_iff (G Ω : Type*) [Group G] [MulAction G Ω] (f : ℕ) :
    HasFixity G Ω f ↔
      (∃ g : G, g ≠ 1 ∧ (fixedBy Ω g).Finite ∧ (fixedBy Ω g).ncard = f) ∧
        ∀ g : G, g ≠ 1 → (fixedBy Ω g).Finite ∧ (fixedBy Ω g).ncard ≤ f :=
  Iff.rfl

/-- Uniqueness of the fixity value when `HasFixity G Ω f` holds. -/
theorem HasFixity.unique {G Ω : Type*} [Group G] [MulAction G Ω] {f₁ f₂ : ℕ}
    (h₁ : HasFixity G Ω f₁) (h₂ : HasFixity G Ω f₂) : f₁ = f₂ := by
  obtain ⟨g₁, hg₁, _, hcard₁⟩ := h₁.1
  obtain ⟨g₂, hg₂, _, hcard₂⟩ := h₂.1
  exact le_antisymm (hcard₁ ▸ (h₂.2 g₁ hg₁).2) (hcard₂ ▸ (h₁.2 g₂ hg₂).2)

/-- Any action possessing a fixity has a nontrivial acting group. -/
theorem HasFixity.nontrivial_group {G Ω : Type*} [Group G] [MulAction G Ω] {f : ℕ}
    (h : HasFixity G Ω f) : Nontrivial G := by
  obtain ⟨g, hg, _⟩ := h.1
  exact ⟨⟨g, 1, hg⟩⟩

/-- Existence of a nonidentity element attaining the fixity. -/
theorem HasFixity.exists_ncard_fixedBy_eq {G Ω : Type*} [Group G] [MulAction G Ω] {f : ℕ}
    (h : HasFixity G Ω f) : ∃ g : G, g ≠ 1 ∧ (fixedBy Ω g).Finite ∧ (fixedBy Ω g).ncard = f :=
  h.1

/-- Every nonidentity element fixes at most `f` points when `HasFixity G Ω f` holds. -/
theorem HasFixity.ncard_fixedBy_le {G Ω : Type*} [Group G] [MulAction G Ω] {f : ℕ}
    (h : HasFixity G Ω f) {g : G} (hg : g ≠ 1) : (fixedBy Ω g).ncard ≤ f :=
  (h.2 g hg).2

/-- Every nonidentity element has a finite fixed-point set when `HasFixity G Ω f` holds. -/
theorem HasFixity.finite_fixedBy {G Ω : Type*} [Group G] [MulAction G Ω] {f : ℕ}
    (h : HasFixity G Ω f) {g : G} (hg : g ≠ 1) : (fixedBy Ω g).Finite :=
  (h.2 g hg).1

/-- For a faithful action on a finite set `Ω` admitting a fixity, `0 < Nat.card Ω`. -/
theorem HasFixity.natCard_pos {G Ω : Type*} [Group G] [MulAction G Ω] [Finite Ω]
    [FaithfulSMul G Ω] {f : ℕ} (h : HasFixity G Ω f) : 0 < Nat.card Ω := by
  obtain ⟨g, hg, _⟩ := h.1
  have hne : ∃ ω : Ω, g • ω ≠ ω := by
    by_contra hall; push Not at hall
    exact hg (eq_of_smul_eq_smul (α := Ω) fun ω ↦ (hall ω).trans (one_smul G ω).symm)
  obtain ⟨ω, _⟩ := hne
  have _ : Nonempty Ω := ⟨ω⟩
  exact Nat.card_pos

private lemma ncard_fixedBy_le_natCard_sub_two {G Ω : Type*} [Group G] [MulAction G Ω]
    [Finite Ω] [FaithfulSMul G Ω] {g : G} (hg : g ≠ 1) :
    (fixedBy Ω g).ncard ≤ Nat.card Ω - 2 := by
  let _ : Fintype Ω := Fintype.ofFinite Ω
  have hne : ∃ ω : Ω, g • ω ≠ ω := by
    by_contra hall; push Not at hall
    exact hg (eq_of_smul_eq_smul (α := Ω) fun ω ↦ (hall ω).trans (one_smul G ω).symm)
  obtain ⟨ω, hω⟩ := hne
  have hω_not : ω ∉ fixedBy Ω g := fun hx ↦ hω (mem_fixedBy.mp hx)
  have hgω_not : g • ω ∉ fixedBy Ω g := fun hx ↦
    hω (smul_left_cancel g (mem_fixedBy.mp hx))
  have hpair_sub : ({ω, g • ω} : Set Ω) ⊆ (fixedBy Ω g)ᶜ := fun z hz ↦ by
    rcases Set.mem_insert_iff.mp hz with rfl | hgz
    · exact hω_not
    · exact Set.mem_singleton_iff.mp hgz ▸ hgω_not
  have hpair_card : ({ω, g • ω} : Set Ω).ncard = 2 := by
    rw [Set.ncard_insert_of_notMem (by simpa using hω.symm), Set.ncard_singleton]
  have hcompl_ge : 2 ≤ ((fixedBy Ω g)ᶜ).ncard :=
    hpair_card ▸ Set.ncard_le_ncard hpair_sub (Set.toFinite _)
  have hsum := Set.ncard_add_ncard_compl (fixedBy Ω g)
  rw [Nat.card_eq_fintype_card] at hsum ⊢
  omega

/-- For a faithful action on a finite set `Ω`, the fixity is strictly less than `Nat.card Ω`. -/
theorem HasFixity.lt_natCard_of_faithfulSMul {G Ω : Type*} [Group G] [MulAction G Ω] [Finite Ω]
    [FaithfulSMul G Ω] {f : ℕ} (h : HasFixity G Ω f) : f < Nat.card Ω := by
  have hpos := h.natCard_pos
  obtain ⟨g, hg, _, hgf⟩ := h.1
  have hle := ncard_fixedBy_le_natCard_sub_two (Ω := Ω) hg
  omega

private lemma fixedBy_image_eq {G H Ω Ω' : Type*} [Group G] [Group H]
    [MulAction G Ω] [MulAction H Ω'] (eG : G ≃* H) (eΩ : Ω ≃ Ω')
    (he : ∀ (g : G) (ω : Ω), eΩ (g • ω) = eG g • eΩ ω) (g : G) :
    eΩ '' fixedBy Ω g = fixedBy Ω' (eG g) := by
  ext y
  simp only [Set.mem_image, mem_fixedBy]
  refine ⟨?_, fun hy ↦ ⟨eΩ.symm y, eΩ.injective ?_, eΩ.apply_symm_apply y⟩⟩
  · rintro ⟨x, hx, rfl⟩
    rw [← he, hx]
  · rw [he, eΩ.apply_symm_apply, hy]

/-- Invariance of `PaperLib.MulAction.HasFixity` along a group isomorphism `eG : G ≃* H` and an
equivariant bijection `eΩ : Ω ≃ Ω'`. -/
theorem HasFixity.congr {G H Ω Ω' : Type*} [Group G] [Group H] [MulAction G Ω] [MulAction H Ω']
    (eG : G ≃* H) (eΩ : Ω ≃ Ω') (he : ∀ (g : G) (ω : Ω), eΩ (g • ω) = eG g • eΩ ω) {f : ℕ}
    (h : HasFixity G Ω f) : HasFixity H Ω' f := by
  refine ⟨?_, fun h' hh' ↦ ?_⟩
  · obtain ⟨g, hg, hfin, hcard⟩ := h.1
    refine ⟨eG g, eG.map_ne_one_iff.mpr hg, ?_, ?_⟩
    · rw [← fixedBy_image_eq eG eΩ he g]
      exact hfin.image eΩ
    · rw [← fixedBy_image_eq eG eΩ he g, Set.ncard_image_of_injective _ eΩ.injective, hcard]
  · obtain ⟨g, rfl⟩ := eG.surjective h'
    have hg : g ≠ 1 := (eG.map_ne_one_iff).mp hh'
    rw [← fixedBy_image_eq eG eΩ he g, Set.ncard_image_of_injective _ eΩ.injective]
    exact ⟨(h.finite_fixedBy hg).image eΩ, h.ncard_fixedBy_le hg⟩

/-- The **fixity** of a group action `MulAction G Ω`, defined as the unique `f : ℕ` satisfying
`HasFixity G Ω f`, and totalized to `0` when no such `f` exists (for example, when `G` is trivial
or when some nonidentity element fixes infinitely many points). -/
noncomputable def fixity (G Ω : Type*) [Group G] [MulAction G Ω] : ℕ := by
  classical exact if h : ∃ f : ℕ, HasFixity G Ω f then h.choose else 0

/-- Definitional unfolding of `PaperLib.MulAction.fixity`. -/
theorem fixity_def (G Ω : Type*) [Group G] [MulAction G Ω] :
    fixity G Ω = @dite ℕ (∃ f : ℕ, HasFixity G Ω f) (Classical.propDecidable _)
      (fun h ↦ h.choose) (fun _ ↦ 0) := by
  rw [fixity]

/-- Whenever `HasFixity G Ω f` holds, `fixity G Ω = f`. -/
theorem HasFixity.fixity_eq {G Ω : Type*} [Group G] [MulAction G Ω] {f : ℕ}
    (h : HasFixity G Ω f) : fixity G Ω = f := by
  rw [fixity_def]
  split_ifs with hex
  · exact hex.choose_spec.unique h
  · exact False.elim (hex ⟨f, h⟩)

/-- Every action of a finite nontrivial group on a finite set admits a well-defined fixity. -/
theorem exists_hasFixity_of_finite (G Ω : Type*) [Group G] [MulAction G Ω]
    [Finite G] [Finite Ω] [Nontrivial G] : ∃ f : ℕ, HasFixity G Ω f := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  let S : Finset G := Finset.univ.erase 1
  obtain ⟨g₀, hg₀⟩ := exists_ne (1 : G)
  have hS : S.Nonempty := ⟨g₀, Finset.mem_erase.mpr ⟨hg₀, Finset.mem_univ g₀⟩⟩
  obtain ⟨g, hgS, hgmax⟩ := Finset.exists_max_image S (fun x : G ↦ (fixedBy Ω x).ncard) hS
  refine ⟨(fixedBy Ω g).ncard,
    ⟨g, (Finset.mem_erase.mp hgS).1, Set.toFinite _, rfl⟩,
    fun x hx ↦ ⟨Set.toFinite _, hgmax x (Finset.mem_erase.mpr ⟨hx, Finset.mem_univ x⟩)⟩⟩

/-- For any finite nontrivial group acting on a finite set, `HasFixity G Ω (fixity G Ω)` holds. -/
theorem hasFixity_fixity (G Ω : Type*) [Group G] [MulAction G Ω]
    [Finite G] [Finite Ω] [Nontrivial G] : HasFixity G Ω (fixity G Ω) := by
  obtain ⟨f, hf⟩ := exists_hasFixity_of_finite G Ω
  rwa [hf.fixity_eq]

/-- A transitive action of a nontrivial group on a finite nonempty set has fixity `0` if and only
if it is regular (`_root_.MulAction.IsRegular`). -/
theorem hasFixity_zero_iff_isRegular (G Ω : Type*) [Group G] [MulAction G Ω]
    [Finite Ω] [Nonempty Ω] [Nontrivial G] [IsPretransitive G Ω] :
    HasFixity G Ω 0 ↔ IsRegular G Ω := by
  refine ⟨fun h ↦ ⟨inferInstance, inferInstance, ?_⟩, fun hreg ↦ ?_⟩
  · rw [isSemiregular_iff_eq_one_of_smul_eq]
    intro g ω hω
    by_contra hg1
    have h0 : (fixedBy Ω g).ncard = 0 := Nat.le_zero.mp (h.ncard_fixedBy_le hg1)
    have hemp : fixedBy Ω g = ∅ := (Set.ncard_eq_zero (Set.toFinite _)).mp h0
    have hmem : ω ∈ fixedBy Ω g := mem_fixedBy.mpr hω
    rw [hemp] at hmem
    exact hmem
  · obtain ⟨g₀, hg₀⟩ := exists_ne (1 : G)
    have hbot : ∀ g : G, g ≠ 1 → fixedBy Ω g = ∅ := fun g hg ↦
      Set.eq_empty_iff_forall_notMem.mpr fun ω hω ↦
        hg ((isSemiregular_iff_eq_one_of_smul_eq G Ω).mp hreg.isSemiregular g ω (mem_fixedBy.mp hω))
    refine ⟨⟨g₀, hg₀, Set.toFinite _, by simp [hbot g₀ hg₀]⟩,
      fun g hg ↦ ⟨Set.toFinite _, by simp [hbot g hg]⟩⟩

/-- A faithful transitive action on a finite nontrivial set has fixity `1` if and only if it is
a Frobenius permutation action (`PaperLib.MulAction.IsFrobeniusAction`). -/
theorem hasFixity_one_iff_isFrobeniusAction (G Ω : Type*) [Group G] [MulAction G Ω]
    [Finite Ω] [Nontrivial Ω] [IsPretransitive G Ω] [FaithfulSMul G Ω] :
    HasFixity G Ω 1 ↔ IsFrobeniusAction G Ω := by
  refine ⟨fun h ↦ ?_, fun hF ↦ ?_⟩
  · obtain ⟨g, hg1, _, hcard1⟩ := h.1
    obtain ⟨α, hα⟩ := Set.ncard_eq_one.mp hcard1
    have hgα : g ∈ stabilizer G α := mem_stabilizer_iff.mpr (mem_fixedBy.mp (hα ▸ rfl))
    have hstab : stabilizer G α ≠ ⊥ := fun hbot ↦ hg1 (Subgroup.mem_bot.mp (hbot ▸ hgα))
    refine ⟨inferInstance, inferInstance, inferInstance, ⟨α, hstab⟩, fun {x a b} hab hxa hxb ↦ ?_⟩
    by_contra hx1
    have hle := h.ncard_fixedBy_le hx1
    have h2 : 2 ≤ (fixedBy Ω x).ncard := by
      have hsub : ({a, b} : Set Ω) ⊆ fixedBy Ω x := fun z hz ↦ by
        rcases Set.mem_insert_iff.mp hz with rfl | hbz
        · exact mem_fixedBy.mpr hxa
        · exact Set.mem_singleton_iff.mp hbz ▸ mem_fixedBy.mpr hxb
      have hc : ({a, b} : Set Ω).ncard = 2 := by
        rw [Set.ncard_insert_of_notMem (by simpa using hab), Set.ncard_singleton]
      exact hc ▸ Set.ncard_le_ncard hsub (Set.toFinite _)
    omega
  · obtain ⟨α, hstab⟩ := hF.exists_stabilizer_ne_bot
    obtain ⟨⟨g, hgα⟩, hg1⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hstab
    have hg1' : g ≠ 1 := Subtype.coe_ne_coe.mpr hg1
    have hfix_g : fixedBy Ω g = {α} := by
      ext β
      simp only [mem_fixedBy, Set.mem_singleton_iff]
      refine ⟨fun hβ ↦ ?_, fun hβ ↦ hβ ▸ mem_stabilizer_iff.mp hgα⟩
      by_contra hne
      exact hg1' (hF.eq_one_of_smul_eq_of_ne hne hβ (mem_stabilizer_iff.mp hgα))
    refine ⟨⟨g, hg1', Set.toFinite _, by rw [hfix_g, Set.ncard_singleton]⟩, fun x hx ↦ ?_⟩
    refine ⟨Set.toFinite _, (Set.ncard_le_one (Set.toFinite _)).mpr ?_⟩
    intro a ha b hb
    by_contra hab
    exact hx (hF.eq_one_of_smul_eq_of_ne hab (mem_fixedBy.mp ha) (mem_fixedBy.mp hb))

/-- Any group action on a finite set with fixity `0` is not elusive (every prime-order element
is a derangement). -/
theorem not_isElusive_of_hasFixity_zero {G Ω : Type*} [Group G] [MulAction G Ω] [Finite Ω]
    (h : HasFixity G Ω 0) : ¬ IsElusive G Ω := by
  intro hel
  have _ : Finite G := hel.finite_group
  have _ : Nontrivial G := h.nontrivial_group
  have h1 : 1 < Nat.card G := Finite.one_lt_card
  set p := (Nat.card G).minFac
  have hp : p.Prime := Nat.minFac_prime h1.ne'
  have _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨g, hord⟩ := exists_prime_orderOf_dvd_card' p (Nat.minFac_dvd (Nat.card G))
  have hg1 : g ≠ 1 := by
    intro h1g
    rw [h1g, orderOf_one] at hord
    exact hp.ne_one hord.symm
  have hnc : (fixedBy Ω g).ncard = 0 := Nat.le_zero.mp (h.ncard_fixedBy_le hg1)
  have hder : IsDerangement Ω g := isDerangement_ncard_iff.mpr hnc
  exact hel.not_isDerangement_of_prime_orderOf (hord ▸ hp) hder

/-- Every Frobenius permutation action on a finite set is not elusive: by Frobenius's theorem, the
Frobenius kernel `TauCeti.frobeniusKernelSubgroup` is a nontrivial finite normal subgroup consisting
of the identity together with the derangements of the action, so any prime-order element of the
kernel is a prime-order derangement. -/
theorem not_isElusive_of_isFrobeniusAction {G Ω : Type*} [Group G] [MulAction G Ω] [Finite Ω]
    (hF : IsFrobeniusAction G Ω) : ¬ IsElusive G Ω := by
  intro hel
  have _ := hF
  have _ : Finite G := IsFrobeniusAction.finite_group G Ω
  have _ : Nontrivial Ω := hF.nontrivial
  have _ : IsPretransitive G Ω := hF.isPretransitive
  obtain ⟨α⟩ : Nonempty Ω := inferInstance
  have hComp : TauCeti.IsFrobeniusComplement (stabilizer G α) :=
    (isFrobeniusAction_iff_isFrobeniusComplement_stabilizer α).mp hF
  have hTI : TauCeti.IsTISubgroup (stabilizer G α) := hComp.isTISubgroup
  let K : Subgroup G := TauCeti.frobeniusKernelSubgroup hTI
  have hKne : K ≠ ⊥ := TauCeti.frobeniusKernelSubgroup_ne_bot hTI hComp.ne_top
  obtain ⟨k₀, hk₀⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hKne
  have _ : Nontrivial K := ⟨⟨k₀, 1, hk₀⟩⟩
  have hK1 : 1 < Nat.card K := Finite.one_lt_card
  set p := (Nat.card K).minFac
  have hp : p.Prime := Nat.minFac_prime hK1.ne'
  have _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨k, hordk⟩ := exists_prime_orderOf_dvd_card' p (Nat.minFac_dvd (Nat.card K))
  have hk1 : (k : G) ≠ 1 := by
    intro h1
    have h1' : k = 1 := Subtype.ext h1
    rw [h1', orderOf_one] at hordk
    exact hp.ne_one hordk.symm
  have hordg : orderOf (k : G) = p := (Subgroup.orderOf_coe k).trans hordk
  have hk_ker : (k : G) ∈ TauCeti.frobeniusKernel (stabilizer G α) := by
    rw [← TauCeti.coe_frobeniusKernelSubgroup hTI]
    exact k.2
  rw [← IsFrobeniusAction.insert_one_derangementSet_eq_frobeniusKernel (G := G) α,
    Set.mem_insert_iff] at hk_ker
  have hder : IsDerangement Ω (k : G) := mem_derangementSet_iff.mp (hk_ker.resolve_left hk1)
  exact hel.not_isDerangement_of_prime_orderOf (hordg ▸ hp) hder

end Fixity

/-! ### 3. Prime Divisors, Prime-Power Degrees, and Normal Subgroups -/

section StructuralLemmas

/-- **Giudici–Morgan–Potočnik–Verret**: in a finite elusive action of `G` on `Ω`, a prime `p`
divides `Nat.card (stabilizer G α)` if and only if `p` divides `Nat.card G`. -/
theorem dvd_natCard_stabilizer_iff_dvd_natCard_of_isElusive {G Ω : Type*} [Group G]
    [MulAction G Ω] [Finite Ω] (h : IsElusive G Ω) (α : Ω) {p : ℕ} (hp : p.Prime) :
    p ∣ Nat.card (stabilizer G α) ↔ p ∣ Nat.card G := by
  refine ⟨fun hdiv ↦ hdiv.trans (Subgroup.card_subgroup_dvd_card (stabilizer G α)), fun hdiv ↦ ?_⟩
  have _ : Finite G := h.finite_group
  have _ : IsPretransitive G Ω := h.isPretransitive
  have _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨g, hord⟩ := exists_prime_orderOf_dvd_card' p hdiv
  obtain ⟨β, hβ⟩ := h.exists_smul_eq_of_prime_orderOf (hord ▸ hp)
  have hgβ : g ∈ stabilizer G β := mem_stabilizer_iff.mpr hβ
  have hord_stab : orderOf (⟨g, hgβ⟩ : stabilizer G β) = p :=
    (Subgroup.orderOf_coe (⟨g, hgβ⟩ : stabilizer G β)).symm.trans hord
  have hdvdβ : p ∣ Nat.card (stabilizer G β) :=
    hord_stab ▸ orderOf_dvd_natCard (x := (⟨g, hgβ⟩ : stabilizer G β))
  obtain ⟨u, hu⟩ := exists_smul_eq G α β
  have heq : Nat.card (stabilizer G α) = Nat.card (stabilizer G β) :=
    Nat.card_congr (stabilizerEquivStabilizer hu.symm).toEquiv
  rwa [heq]

/-- **Arezoomand–Abdollahi–Spiga**: no finite elusive action has prime-power degree `Nat.card Ω`.
Equivalently, any faithful transitive action on a finite set of prime-power cardinality admits a
derangement of prime order (lying in the center of a Sylow `p`-subgroup). -/
theorem not_isPrimePow_natCard_of_isElusive {G Ω : Type*} [Group G] [MulAction G Ω] [Finite Ω]
    (h : IsElusive G Ω) : ¬ IsPrimePow (Nat.card Ω) := by
  intro hpow
  obtain ⟨p, k, hp, _hk_pos, hcardΩ⟩ := (isPrimePow_nat_iff _).mp hpow
  have _ : Fact p.Prime := ⟨hp⟩
  have _ : Finite G := h.finite_group
  have _ : FaithfulSMul G Ω := h.faithfulSMul
  have _ : Nontrivial Ω := h.nontrivial
  have _ : IsPretransitive G Ω := h.isPretransitive
  obtain ⟨α⟩ : Nonempty Ω := inferInstance
  let P : Sylow p G := Classical.arbitrary (Sylow p G)
  have hP_trans : IsPretransitive P Ω := by
    let H : Subgroup G := (P : Subgroup G) ⊓ stabilizer G α
    have hidx_eq : H.relIndex (P : Subgroup G) * (P : Subgroup G).index =
        H.relIndex (stabilizer G α) * (stabilizer G α).index := by
      rw [Subgroup.relIndex_mul_index (inf_le_left : H ≤ P),
        Subgroup.relIndex_mul_index (inf_le_right : H ≤ stabilizer G α)]
    have hstab_idx : (stabilizer G α).index = p ^ k := by
      rw [index_stabilizer_of_transitive G α, hcardΩ]
    have hdvd_mul : p ^ k ∣ H.relIndex (P : Subgroup G) * (P : Subgroup G).index := by
      rw [hidx_eq, hstab_idx]
      exact dvd_mul_left _ _
    have hcop : Nat.Coprime (p ^ k) (P : Subgroup G).index :=
      (hp.coprime_iff_not_dvd.mpr P.not_dvd_index).pow_left _
    have hdvd_rel : p ^ k ∣ H.relIndex (P : Subgroup G) :=
      hcop.dvd_of_dvd_mul_right hdvd_mul
    have hH_sub : H.subgroupOf (P : Subgroup G) = stabilizer P α := by
      ext ⟨x, hx⟩
      simp [H, mem_stabilizer_iff, Subgroup.smul_def]
    have horb_ncard : (orbit P α : Set Ω).ncard = H.relIndex (P : Subgroup G) := by
      rw [← Nat.card_coe_set_eq, Subgroup.relIndex, hH_sub, index_stabilizer,
        Nat.card_coe_set_eq]
    have horb_pos : 0 < (orbit P α : Set Ω).ncard := by
      have _ : Nonempty (orbit P α) := ⟨⟨α, mem_orbit_self α⟩⟩
      rw [← Nat.card_coe_set_eq]
      exact Nat.card_pos
    have horb_eq : (orbit P α : Set Ω).ncard = Nat.card Ω := by
      refine le_antisymm (Set.ncard_le_card (orbit P α)) ?_
      rw [← hcardΩ]
      exact Nat.le_of_dvd horb_pos (horb_ncard ▸ hdvd_rel)
    have horb_univ : (orbit P α : Set Ω) = Set.univ :=
      Set.eq_of_subset_of_ncard_le (Set.subset_univ _) (by simpa using horb_eq.ge) (Set.toFinite _)
    refine ⟨fun x y ↦ ?_⟩
    have hx : x ∈ orbit P α := horb_univ ▸ Set.mem_univ x
    have hy : y ∈ orbit P α := horb_univ ▸ Set.mem_univ y
    obtain ⟨u, rfl⟩ := hx
    obtain ⟨v, rfl⟩ := hy
    exact ⟨v * u⁻¹, by rw [mul_smul, inv_smul_smul]⟩
  have _ : Nontrivial P := by
    obtain ⟨x, y, hxy⟩ := exists_pair_ne Ω
    obtain ⟨g, rfl⟩ := exists_smul_eq P x y
    exact ⟨⟨g, 1, fun hg ↦ hxy (by rw [hg, one_smul])⟩⟩
  have _ : Nontrivial (Subgroup.center P) := P.isPGroup.center_nontrivial
  have hc1 : 1 < Nat.card (Subgroup.center P) := Finite.one_lt_card
  have hcz_pg : IsPGroup p (Subgroup.center P) := P.isPGroup.to_subgroup _
  have hcz_dvd : p ∣ Nat.card (Subgroup.center P) := by
    obtain ⟨m, hm⟩ := hcz_pg.exists_card_eq
    have hm0 : m ≠ 0 := fun h0 ↦ by rw [h0, pow_zero] at hm; omega
    rw [hm]
    exact dvd_pow_self p hm0
  obtain ⟨z, hzord⟩ := exists_prime_orderOf_dvd_card' p hcz_dvd
  let g : G := ((z : P) : G)
  have hgord : orderOf g = p := by
    have h1 : orderOf (z : P) = p := (Subgroup.orderOf_coe z).trans hzord
    exact (Subgroup.orderOf_coe (z : P)).trans h1
  obtain ⟨ω, hω⟩ := h.exists_smul_eq_of_prime_orderOf (hgord ▸ hp)
  have hfix_all : ∀ β : Ω, g • β = β := fun β ↦ by
    obtain ⟨u, rfl⟩ := exists_smul_eq P ω β
    have hcomm : (u : G) * g = g * (u : G) := by
      have hz_comm : (u : P) * (z : P) = (z : P) * (u : P) :=
        Subgroup.mem_center_iff.mp z.2 (u : P)
      exact congrArg Subtype.val hz_comm
    change g • ((u : G) • ω) = (u : G) • ω
    rw [← mul_smul, ← hcomm, mul_smul, hω]
  have hg1 : g = 1 := eq_of_smul_eq_smul (α := Ω) fun β ↦ (hfix_all β).trans (one_smul G β).symm
  rw [hg1, orderOf_one] at hgord
  exact hp.ne_one hgord.symm

/-- **Dixon–Mortimer** orbit-action equivariance for normal subgroups: if `N` is a normal subgroup
of `G` and `G` acts pretransitively on `Ω`, then for any `α, β : Ω`, conjugation by an element
`g : G` with `g • α = β` induces an isomorphism `eG : N ≃* N` and a bijection
`eΩ : orbit N α ≃ orbit N β` intertwining the `N`-actions. -/
theorem exists_mulEquiv_orbit_equiv_of_normal {G Ω : Type*} [Group G] [MulAction G Ω]
    (N : Subgroup G) [N.Normal] [IsPretransitive G Ω] (α β : Ω) :
    ∃ (eG : N ≃* N) (eΩ : orbit N α ≃ orbit N β),
      ∀ (n : N) (x : orbit N α), eΩ (n • x) = eG n • eΩ x := by
  obtain ⟨g, hg⟩ := exists_smul_eq G α β
  let eG : N ≃* N := MulAut.conjNormal g
  have hmap_mem : ∀ {x : Ω}, x ∈ orbit N α → g • x ∈ orbit N β := by
    rintro x ⟨n, rfl⟩
    refine ⟨eG n, ?_⟩
    change (g * (n : G) * g⁻¹) • β = g • ((n : G) • α)
    rw [← hg, ← mul_smul, ← mul_smul, mul_assoc, mul_assoc, inv_mul_cancel, mul_one]
  have hinv_mem : ∀ {y : Ω}, y ∈ orbit N β → g⁻¹ • y ∈ orbit N α := by
    rintro y ⟨n, rfl⟩
    refine ⟨eG.symm n, ?_⟩
    have hval : ((eG.symm n : N) : G) = g⁻¹ * (n : G) * g := by
      have h1 : g * ((eG.symm n : N) : G) * g⁻¹ = (n : G) :=
        congrArg Subtype.val (eG.apply_symm_apply n)
      rw [← h1]
      simp only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one]
    change ((eG.symm n : N) : G) • α = g⁻¹ • ((n : G) • β)
    rw [hval, ← hg, ← mul_smul, ← mul_smul, mul_assoc]
  let eΩ : orbit N α ≃ orbit N β :=
    { toFun := fun x ↦ ⟨g • x.1, hmap_mem x.2⟩
      invFun := fun y ↦ ⟨g⁻¹ • y.1, hinv_mem y.2⟩
      left_inv := fun x ↦ Subtype.ext (inv_smul_smul g x.1)
      right_inv := fun y ↦ Subtype.ext (smul_inv_smul g y.1) }
  refine ⟨eG, eΩ, fun n x ↦ Subtype.ext ?_⟩
  change g • ((n : G) • (x : Ω)) = (g * (n : G) * g⁻¹) • (g • (x : Ω))
  rw [← mul_smul, ← mul_smul, mul_assoc, mul_assoc, inv_mul_cancel, mul_one]

/-- In a pretransitive action of `G` on `Ω`, all orbits of a normal subgroup `N ⊴ G` have equal
cardinality. -/
theorem natCard_orbit_normal_eq {G Ω : Type*} [Group G] [MulAction G Ω]
    {N : Subgroup G} [N.Normal] [IsPretransitive G Ω] (α β : Ω) :
    Nat.card (orbit N α) = Nat.card (orbit N β) := by
  obtain ⟨_, eΩ, _⟩ := exists_mulEquiv_orbit_equiv_of_normal N α β
  exact Nat.card_congr eΩ

/-- In a pretransitive action of `G` on `Ω`, all point stabilizers in a normal subgroup `N ⊴ G`
have equal cardinality. -/
theorem natCard_stabilizer_normal_eq {G Ω : Type*} [Group G] [MulAction G Ω]
    {N : Subgroup G} [N.Normal] [IsPretransitive G Ω] (α β : Ω) :
    Nat.card (stabilizer N α) = Nat.card (stabilizer N β) := by
  obtain ⟨g, rfl⟩ := exists_smul_eq G α β
  let eG : N ≃* N := MulAut.conjNormal g
  have hmem : ∀ n : N, n ∈ stabilizer N α ↔ eG n ∈ stabilizer N (g • α) := fun n ↦ by
    simp only [mem_stabilizer_iff, Subgroup.smul_def]
    change (n : G) • α = α ↔ (g * (n : G) * g⁻¹) • (g • α) = g • α
    rw [← mul_smul, mul_assoc (g * (n : G)), inv_mul_cancel, mul_one, mul_smul,
      smul_left_cancel_iff]
  exact Nat.card_congr (eG.toEquiv.subtypeEquiv hmem)

/-- In a pretransitive action of `G` on `Ω`, triviality of a point stabilizer in a normal
subgroup `N ⊴ G` is independent of the basepoint. -/
theorem stabilizer_normal_eq_bot_iff {G Ω : Type*} [Group G] [MulAction G Ω]
    {N : Subgroup G} [N.Normal] [IsPretransitive G Ω] (α β : Ω) :
    stabilizer N α = ⊥ ↔ stabilizer N β = ⊥ := by
  obtain ⟨g, rfl⟩ := exists_smul_eq G α β
  have hiff : ∀ γ₁ γ₂ : Ω, (∃ u : G, u • γ₁ = γ₂) → stabilizer N γ₁ = ⊥ → stabilizer N γ₂ = ⊥ := by
    rintro γ₁ γ₂ ⟨u, rfl⟩ hbot
    refine (Subgroup.eq_bot_iff_forall _).mpr fun n hn ↦ ?_
    have hconj : (MulAut.conjNormal u).symm n ∈ stabilizer N γ₁ := by
      rw [mem_stabilizer_iff, Subgroup.smul_def] at hn ⊢
      have hval : (((MulAut.conjNormal u).symm n : N) : G) = u⁻¹ * (n : G) * u := by
        have h1 : u * (((MulAut.conjNormal u).symm n : N) : G) * u⁻¹ = (n : G) :=
          congrArg Subtype.val ((MulAut.conjNormal u).apply_symm_apply n)
        rw [← h1]
        simp only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one]
      rw [hval, mul_smul, mul_smul, hn, inv_smul_smul]
    have h1 : (MulAut.conjNormal u).symm n = 1 := Subgroup.mem_bot.mp (hbot ▸ hconj)
    exact (MulAut.conjNormal u).symm.injective (h1.trans (map_one _).symm)
  exact ⟨hiff α (g • α) ⟨g, rfl⟩, hiff (g • α) α ⟨g⁻¹, inv_smul_smul g α⟩⟩

/-- **Arezoomand–Abdollahi–Spiga**: in a finite elusive action of `G` on `Ω`, every nontrivial
normal subgroup `N ⊴ G` has nontrivial point stabilizer at every point `α : Ω`. -/
theorem stabilizer_subgroup_ne_bot_of_isElusive_of_normal {G Ω : Type*} [Group G] [MulAction G Ω]
    [Finite Ω] (h : IsElusive G Ω) {N : Subgroup G} [N.Normal] (hN : N ≠ ⊥) (α : Ω) :
    stabilizer N α ≠ ⊥ := by
  have _ : Finite G := h.finite_group
  have _ : IsPretransitive G Ω := h.isPretransitive
  obtain ⟨n₀, hn₀⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hN
  have _ : Nontrivial N := ⟨⟨n₀, 1, hn₀⟩⟩
  have h1 : 1 < Nat.card N := Finite.one_lt_card
  set p := (Nat.card N).minFac
  have hp : p.Prime := Nat.minFac_prime h1.ne'
  have _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨n, hord⟩ := exists_prime_orderOf_dvd_card' p (Nat.minFac_dvd (Nat.card N))
  have hordG : orderOf (n : G) = p := (Subgroup.orderOf_coe n).trans hord
  obtain ⟨β, hβ⟩ := h.exists_smul_eq_of_prime_orderOf (hordG ▸ hp)
  have hn1 : n ≠ 1 := by
    intro h1n
    rw [h1n, orderOf_one] at hord
    exact hp.ne_one hord.symm
  have hstabβ : stabilizer N β ≠ ⊥ := fun hbot ↦
    hn1 (Subgroup.mem_bot.mp (hbot ▸ mem_stabilizer_iff.mpr hβ))
  rwa [ne_eq, stabilizer_normal_eq_bot_iff (N := N) α β]

/-- **Arezoomand–Abdollahi–Spiga**: in a finite elusive action of `G` on `Ω`, no nontrivial normal
subgroup `N ⊴ G` acts freely on `Ω`. -/
theorem not_isCancelSMul_of_isElusive_of_normal {G Ω : Type*} [Group G] [MulAction G Ω] [Finite Ω]
    (h : IsElusive G Ω) {N : Subgroup G} [N.Normal] (hN : N ≠ ⊥) : ¬ IsCancelSMul N Ω := by
  intro hcancel
  have _ : Nontrivial Ω := h.nontrivial
  obtain ⟨α⟩ : Nonempty Ω := inferInstance
  exact stabilizer_subgroup_ne_bot_of_isElusive_of_normal h hN α (IsCancelSMul.stabilizer_eq_bot α)

/-- **Arezoomand–Abdollahi–Spiga**: in a finite elusive action of `G` on `Ω`, no nontrivial normal
subgroup `N ⊴ G` is cyclic. -/
theorem not_isCyclic_of_isElusive_of_normal {G Ω : Type*} [Group G] [MulAction G Ω] [Finite Ω]
    (h : IsElusive G Ω) {N : Subgroup G} [N.Normal] (hN : N ≠ ⊥) : ¬ IsCyclic N := by
  intro hcyc
  have _ : Finite G := h.finite_group
  have _ : FaithfulSMul G Ω := h.faithfulSMul
  have _ : IsPretransitive G Ω := h.isPretransitive
  obtain ⟨n₀, hn₀⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hN
  have _ : Nontrivial N := ⟨⟨n₀, 1, hn₀⟩⟩
  have h1 : 1 < Nat.card N := Finite.one_lt_card
  set p := (Nat.card N).minFac
  have hp : p.Prime := Nat.minFac_prime h1.ne'
  have _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨x, hord⟩ := exists_prime_orderOf_dvd_card' p (Nat.minFac_dvd (Nat.card N))
  have hordG : orderOf (x : G) = p := (Subgroup.orderOf_coe x).trans hord
  obtain ⟨α, hα⟩ := h.exists_smul_eq_of_prime_orderOf (hordG ▸ hp)
  have hzp_le : Subgroup.zpowers x ≤ stabilizer N α :=
    Subgroup.zpowers_le.mpr (mem_stabilizer_iff.mpr hα)
  have hp_dvd_α : p ∣ Nat.card (stabilizer N α) := by
    rw [← hord, ← Nat.card_zpowers x]
    exact Subgroup.card_dvd_of_le hzp_le
  have hle_all : ∀ β : Ω, Subgroup.zpowers x ≤ stabilizer N β := fun β ↦ by
    have hp_dvd_β : p ∣ Nat.card (stabilizer N β) := by
      rwa [natCard_stabilizer_normal_eq β α]
    rw [IsCyclic.subgroup_le_iff_card_dvd, Nat.card_zpowers, hord]
    exact hp_dvd_β
  have hx_fix_all : ∀ β : Ω, (x : G) • β = β := fun β ↦
    mem_stabilizer_iff.mp (hle_all β (Subgroup.mem_zpowers x))
  have hx1 : (x : G) = 1 :=
    eq_of_smul_eq_smul (α := Ω) fun β ↦ (hx_fix_all β).trans (one_smul G β).symm
  rw [hx1, orderOf_one] at hordG
  exact hp.ne_one hordG.symm

end StructuralLemmas

/-! ### 4. Double-Counting Inequalities and Abelian Wielandt Block-Splitting -/

section DoubleCountingAndWielandt

private lemma sum_natCard_stabilizer_sub_one_le {H Ω : Type*} [Group H] [MulAction H Ω]
    [Finite H] [Fintype Ω] {f : ℕ} (hfix : ∀ h : H, h ≠ 1 → (fixedBy Ω h).ncard ≤ f) :
    ∑ α : Ω, (Nat.card (stabilizer H α) - 1) ≤ f * (Nat.card H - 1) := by
  classical
  let _ : Fintype H := Fintype.ofFinite H
  have hsum_eq : ∑ α : Ω, (Nat.card (stabilizer H α) - 1) =
      ∑ h ∈ Finset.univ.erase (1 : H), (fixedBy Ω h).ncard := by
    have hL : ∀ α : Ω, Nat.card (stabilizer H α) - 1 =
        ∑ h ∈ Finset.univ.erase (1 : H), if h • α = α then 1 else 0 := fun α ↦ by
      rw [← Finset.card_filter]
      have hfilt : Finset.filter (fun h : H ↦ h • α = α) (Finset.univ.erase (1 : H)) =
          (Finset.univ.filter (fun h : H ↦ h ∈ stabilizer H α)).erase 1 := by
        ext h
        simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and,
          mem_stabilizer_iff]
        tauto
      rw [hfilt, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, one_mem _⟩)]
      have hcard : (Finset.univ.filter (fun h : H ↦ h ∈ stabilizer H α)).card =
          Nat.card (stabilizer H α) := by
        rw [Nat.card_eq_fintype_card,
          Fintype.card_of_subtype (Finset.univ.filter (fun h : H ↦ h ∈ stabilizer H α))
            (fun _ ↦ by simp)]
      rw [hcard]
    have hR : ∀ h : H, (fixedBy Ω h).ncard = ∑ α : Ω, if h • α = α then 1 else 0 := fun h ↦ by
      rw [← Finset.card_filter, Set.ncard_eq_toFinset_card']
      congr 1
      ext α
      simp [mem_fixedBy]
    simp_rw [hL, hR]
    exact Finset.sum_comm
  rw [hsum_eq]
  have hle : ∑ h ∈ Finset.univ.erase (1 : H), (fixedBy Ω h).ncard ≤
      ∑ _h ∈ Finset.univ.erase (1 : H), f :=
    Finset.sum_le_sum fun h hh ↦ hfix h (Finset.mem_erase.mp hh).1
  refine hle.trans ?_
  rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, ← Nat.card_eq_fintype_card, mul_comm]

/-- **Saxl–Shalev** uniform-stabilizer double-counting inequality: if every nonidentity element of
a finite group `H` acting on a finite set `Ω` fixes at most `f` points and every point stabilizer
has cardinality `k`, then `Nat.card Ω * (k - 1) ≤ f * (Nat.card H - 1)`. -/
theorem natCard_mul_sub_one_le_of_stabilizer_card {H Ω : Type*} [Group H] [MulAction H Ω]
    [Finite H] [Finite Ω] {f k : ℕ}
    (hfix : ∀ h : H, h ≠ 1 → (fixedBy Ω h).ncard ≤ f)
    (hstab : ∀ α : Ω, Nat.card (stabilizer H α) = k) :
    Nat.card Ω * (k - 1) ≤ f * (Nat.card H - 1) := by
  let _ : Fintype Ω := Fintype.ofFinite Ω
  have h := sum_natCard_stabilizer_sub_one_le hfix
  simp_rw [hstab, Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card] at h
  exact h

/-- **Saxl–Shalev** prime-divisor double-counting inequality: if `H ≤ G` is a nontrivial finite
subgroup such that every nonidentity element of `H` fixes at most `f` points of a finite set `Ω`
and every point stabilizer `stabilizer H α` is nontrivial, then
`Nat.card Ω * ((Nat.card H).minFac - 1) ≤ f * (Nat.card H - 1)`. -/
theorem natCard_mul_minFac_sub_one_le_of_stabilizer_ne_bot {G Ω : Type*} [Group G]
    [MulAction G Ω] {H : Subgroup G} [Finite H] [Finite Ω] (hH : H ≠ ⊥) {f : ℕ}
    (hfix : ∀ h : H, h ≠ 1 → (fixedBy Ω h).ncard ≤ f)
    (hstab : ∀ α : Ω, stabilizer H α ≠ ⊥) :
    Nat.card Ω * ((Nat.card H).minFac - 1) ≤ f * (Nat.card H - 1) := by
  let _ : Fintype Ω := Fintype.ofFinite Ω
  obtain ⟨h₀, hh₀⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hH
  have _ : Nontrivial H := ⟨⟨h₀, 1, hh₀⟩⟩
  have hterm : ∀ α : Ω, (Nat.card H).minFac - 1 ≤ Nat.card (stabilizer H α) - 1 := fun α ↦ by
    obtain ⟨s₀, hs₀⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp (hstab α)
    have _ : Nontrivial (stabilizer H α) := ⟨⟨s₀, 1, hs₀⟩⟩
    have h1 : 1 < Nat.card (stabilizer H α) := Finite.one_lt_card
    set q := (Nat.card (stabilizer H α)).minFac
    have hq_prime : q.Prime := Nat.minFac_prime h1.ne'
    have hq_dvd_stab : q ∣ Nat.card (stabilizer H α) := Nat.minFac_dvd _
    have hq_le_stab : q ≤ Nat.card (stabilizer H α) := Nat.minFac_le (by omega)
    have hstab_dvd_H : Nat.card (stabilizer H α) ∣ Nat.card H :=
      Subgroup.card_subgroup_dvd_card (stabilizer H α)
    have hmin_le_q : (Nat.card H).minFac ≤ q :=
      Nat.minFac_le_of_dvd hq_prime.two_le (hq_dvd_stab.trans hstab_dvd_H)
    exact Nat.sub_le_sub_right (hmin_le_q.trans hq_le_stab) 1
  calc
    Nat.card Ω * ((Nat.card H).minFac - 1)
        = ∑ _α : Ω, ((Nat.card H).minFac - 1) := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card]
    _ ≤ ∑ α : Ω, (Nat.card (stabilizer H α) - 1) := Finset.sum_le_sum fun α _ ↦ hterm α
    _ ≤ f * (Nat.card H - 1) := sum_natCard_stabilizer_sub_one_le hfix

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

private lemma surj_quotient_prod_of_ne_prime_index {N : Type*} [Group N]
    [Finite N] {p : ℕ} (hp : p.Prime) {K₁ K₂ : Subgroup N} [K₁.Normal] [K₂.Normal]
    (h1 : K₁.index = p) (h2 : K₂.index = p) (hne : K₁ ≠ K₂) :
    Function.Surjective
      ((QuotientGroup.mk' K₁).prod (QuotientGroup.mk' K₂)) := by
  have hnle12 : ¬ K₁ ≤ K₂ := by
    intro hle
    have hmul : K₁.relIndex K₂ * K₂.index = K₁.index := Subgroup.relIndex_mul_index hle
    rw [h1, h2] at hmul
    have hrel : K₁.relIndex K₂ = 1 :=
      Nat.eq_of_mul_eq_mul_right hp.pos (hmul.trans (one_mul p).symm)
    exact hne (le_antisymm hle (Subgroup.relIndex_eq_one.mp hrel))
  have hnle21 : ¬ K₂ ≤ K₁ := by
    intro hle
    have hmul : K₂.relIndex K₁ * K₁.index = K₂.index := Subgroup.relIndex_mul_index hle
    rw [h1, h2] at hmul
    have hrel : K₂.relIndex K₁ = 1 :=
      Nat.eq_of_mul_eq_mul_right hp.pos (hmul.trans (one_mul p).symm)
    exact hne (le_antisymm (Subgroup.relIndex_eq_one.mp hrel) hle)
  obtain ⟨a, ha1, ha2⟩ := IsConcreteLE.not_le_iff_exists.mp hnle12
  obtain ⟨b, hb2, hb1⟩ := IsConcreteLE.not_le_iff_exists.mp hnle21
  have hgen1 : Subgroup.zpowers (QuotientGroup.mk b : N ⧸ K₁) = ⊤ := by
    have hq1_card : Nat.card (N ⧸ K₁) = p := by rw [← Subgroup.index_eq_card, h1]
    have hqb_ne : (QuotientGroup.mk b : N ⧸ K₁) ≠ 1 := by
      rwa [Ne, QuotientGroup.eq_one_iff]
    have hord_dvd : orderOf (QuotientGroup.mk b : N ⧸ K₁) ∣ p := by
      rw [← hq1_card]
      exact orderOf_dvd_natCard (x := (QuotientGroup.mk b : N ⧸ K₁))
    have hord_eq : orderOf (QuotientGroup.mk b : N ⧸ K₁) = p :=
      (Nat.dvd_prime hp).mp hord_dvd |>.resolve_left (orderOf_eq_one_iff.not.mpr hqb_ne)
    apply Subgroup.eq_top_of_card_eq
    rw [Nat.card_zpowers, hord_eq, hq1_card]
  have hgen2 : Subgroup.zpowers (QuotientGroup.mk a : N ⧸ K₂) = ⊤ := by
    have hq2_card : Nat.card (N ⧸ K₂) = p := by rw [← Subgroup.index_eq_card, h2]
    have hqa_ne : (QuotientGroup.mk a : N ⧸ K₂) ≠ 1 := by
      rwa [Ne, QuotientGroup.eq_one_iff]
    have hord_dvd : orderOf (QuotientGroup.mk a : N ⧸ K₂) ∣ p := by
      rw [← hq2_card]
      exact orderOf_dvd_natCard (x := (QuotientGroup.mk a : N ⧸ K₂))
    have hord_eq : orderOf (QuotientGroup.mk a : N ⧸ K₂) = p :=
      (Nat.dvd_prime hp).mp hord_dvd |>.resolve_left (orderOf_eq_one_iff.not.mpr hqa_ne)
    apply Subgroup.eq_top_of_card_eq
    rw [Nat.card_zpowers, hord_eq, hq2_card]
  rintro ⟨q₁, q₂⟩
  have hq₁ : q₁ ∈ Subgroup.zpowers (QuotientGroup.mk b : N ⧸ K₁) := hgen1 ▸ Subgroup.mem_top q₁
  have hq₂ : q₂ ∈ Subgroup.zpowers (QuotientGroup.mk a : N ⧸ K₂) := hgen2 ▸ Subgroup.mem_top q₂
  obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.mp hq₁
  obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp hq₂
  refine ⟨b ^ i * a ^ j, Prod.ext ?_ ?_⟩
  · change (QuotientGroup.mk' K₁) (b ^ i * a ^ j) = q₁
    have ha_one : (QuotientGroup.mk' K₁) (a ^ j) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr (K₁.zpow_mem ha1 j)
    rw [map_mul, ha_one, mul_one]
    change (QuotientGroup.mk b : N ⧸ K₁) ^ i = q₁
    exact hi
  · change (QuotientGroup.mk' K₂) (b ^ i * a ^ j) = q₂
    have hb_one : (QuotientGroup.mk' K₂) (b ^ i) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr (K₂.zpow_mem hb2 i)
    rw [map_mul, hb_one, one_mul]
    change (QuotientGroup.mk a : N ⧸ K₂) ^ j = q₂
    exact hj

/-- **Arezoomand–Abdollahi–Spiga generalized abelian Wielandt block-splitting theorem**: if `G`
acts on a nonempty set `Ω` and `N ≤ G` is a finite abelian subgroup (not assumed normal in `G`)
every orbit of which on `Ω` has prime cardinality `p`, then `twoClosure G Ω` contains a derangement
of order `p`. -/
theorem exists_prime_order_derangement_in_twoClosure_of_isMulCommutative_of_card_orbit_eq_prime
    {G Ω : Type*} [Group G] [MulAction G Ω] [Nonempty Ω] {N : Subgroup G}
    [IsMulCommutative N] {p : ℕ} (hp : p.Prime) (hfinN : Finite N)
    (horb : ∀ α : Ω, Nat.card (orbit N α) = p) :
    ∃ τ ∈ twoClosure G Ω, orderOf τ = p ∧ IsDerangement Ω τ := by
  have _ : Finite N := hfinN
  have _ : Fact p.Prime := ⟨hp⟩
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
      · have _ : (stabilizer N x).Normal := Subgroup.normal_of_isMulCommutative _
        have _ : (stabilizer N y).Normal := Subgroup.normal_of_isMulCommutative _
        have hsurj := surj_quotient_prod_of_ne_prime_index hp (hstab_idx x) (hstab_idx y) hst
        obtain ⟨n, hn⟩ := hsurj (QuotientGroup.mk (pick x), QuotientGroup.mk (pick y))
        have hnx : n⁻¹ * pick x ∈ stabilizer N x := QuotientGroup.eq.mp (congrArg Prod.fst hn)
        have hny : n⁻¹ * pick y ∈ stabilizer N y := QuotientGroup.eq.mp (congrArg Prod.snd hn)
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

/-- Corollary for $2$-closed faithful actions: under the hypotheses of the generalized abelian
Wielandt block-splitting theorem, if `IsTwoClosed G Ω` and `FaithfulSMul G Ω`, then `G` itself
contains a derangement of order `p`. -/
theorem exists_prime_order_derangement_of_isTwoClosed_of_isMulCommutative_of_card_orbit_eq_prime
    {G Ω : Type*} [Group G] [MulAction G Ω] [FaithfulSMul G Ω] [Nonempty Ω]
    (h2 : IsTwoClosed G Ω) {N : Subgroup G} [IsMulCommutative N] {p : ℕ}
    (hp : p.Prime) (hfinN : Finite N) (horb : ∀ α : Ω, Nat.card (orbit N α) = p) :
    ∃ g : G, orderOf g = p ∧ IsDerangement Ω g := by
  obtain ⟨τ, hτmem, hτord, hτder⟩ :=
    exists_prime_order_derangement_in_twoClosure_of_isMulCommutative_of_card_orbit_eq_prime
      hp hfinN horb
  obtain ⟨g, hg⟩ := (isTwoClosed_iff G Ω).mp h2 τ hτmem
  have hgord : orderOf g = p := by
    have hinj : Function.Injective (toPermHom G Ω) := toPerm_injective
    rw [← orderOf_injective (toPermHom G Ω) hinj g, hg, hτord]
  have hgder : IsDerangement Ω g := fun α hα ↦ by
    apply hτder α
    rw [Equiv.Perm.smul_def, ← hg, toPermHom_apply, toPerm_apply]
    exact hα
  exact ⟨g, hgord, hgder⟩

end DoubleCountingAndWielandt

/-! ### 5. Concrete Witnesses -/

section ConcreteWitnesses

/-- The regular cyclic subgroup `Subgroup.zpowers (finRotate 4)` acting on `Fin 4` has fixity `0`.
-/
theorem hasFixity_zpowers_finRotate_four :
    HasFixity (Subgroup.zpowers (finRotate 4)) (Fin 4) 0 := by
  have _ : IsPretransitive (Subgroup.zpowers (finRotate 4)) (Fin 4) :=
    TauCeti.isPretransitive_of_finRotate_mem (Subgroup.mem_zpowers (finRotate 4))
  have hreg : IsRegular (Subgroup.zpowers (finRotate 4)) (Fin 4) :=
    isRegular_of_isPretransitive_of_isMulCommutative
  have _ : Nontrivial (Subgroup.zpowers (finRotate 4)) := by
    refine ⟨⟨⟨finRotate 4, Subgroup.mem_zpowers _⟩, 1, fun h ↦ ?_⟩⟩
    exact absurd (Equiv.congr_fun (congrArg Subtype.val h) (0 : Fin 4)) (by decide)
  exact (hasFixity_zero_iff_isRegular _ _).mpr hreg

/-- The regular cyclic subgroup `Subgroup.zpowers (finRotate 4)` acting on `Fin 4` is not elusive.
-/
theorem not_isElusive_zpowers_finRotate_four :
    ¬ IsElusive (Subgroup.zpowers (finRotate 4)) (Fin 4) :=
  not_isElusive_of_hasFixity_zero hasFixity_zpowers_finRotate_four

/-- The Frobenius action of `Equiv.Perm (Fin 3)` on `Fin 3` has fixity `1`. -/
theorem hasFixity_perm_fin_three : HasFixity (Equiv.Perm (Fin 3)) (Fin 3) 1 := by
  have _ : IsPretransitive (Equiv.Perm (Fin 3)) (Fin 3) :=
    isFrobeniusAction_perm_fin_three.isPretransitive
  exact (hasFixity_one_iff_isFrobeniusAction _ _).mpr isFrobeniusAction_perm_fin_three

/-- The Frobenius action of `Equiv.Perm (Fin 3)` on `Fin 3` is not elusive. -/
theorem not_isElusive_perm_fin_three : ¬ IsElusive (Equiv.Perm (Fin 3)) (Fin 3) :=
  not_isElusive_of_isFrobeniusAction isFrobeniusAction_perm_fin_three

/-- The natural action of `Equiv.Perm (Fin 4)` on `Fin 4` has fixity `2`. -/
theorem hasFixity_perm_fin_four : HasFixity (Equiv.Perm (Fin 4)) (Fin 4) 2 := by
  refine ⟨⟨Equiv.swap (0 : Fin 4) 1, by decide, Set.toFinite _, ?_⟩, fun g hg ↦
    ⟨Set.toFinite _, ?_⟩⟩
  · have hfix : fixedBy (Fin 4) (Equiv.swap (0 : Fin 4) 1) = ({2, 3} : Set (Fin 4)) := by
      ext x
      fin_cases x <;> decide
    rw [hfix, Set.ncard_insert_of_notMem (by decide), Set.ncard_singleton]
  · have hle := ncard_fixedBy_le_natCard_sub_two (Ω := Fin 4) hg
    rwa [Nat.card_fin] at hle

end ConcreteWitnesses

end PaperLib.MulAction
