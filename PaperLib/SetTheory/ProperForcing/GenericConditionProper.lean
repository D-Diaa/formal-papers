module

public import PaperLib.SetTheory.Cardinal.ClubFilter
public import PaperLib.SetTheory.Forcing.CohenCollapse
public import PaperLib.SetTheory.IteratedProperForcing.CountableClub
public import PaperLib.SetTheory.IteratedProperForcing.ProperPoset

/-!
# Generic Conditions, Club Equivalence on `[ω₁]^{≤ ℵ₀}`, and Properness Characterizations

This module extends the canonical theory of countable-subset clubs (`Set.CountableSubset.IsClub`),
ordinal club filters (`IsClub`), and proper forcing (`Forcing.IsProper`) under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), following Baumgartner (1984), Shelah (1998,
Ch. I–III), and Jech (2003, Ch. 8 & 31).

## Main definitions

- `PaperLib.Set.CountableSubset.diagInterList`: finite-tuple diagonal intersection of a
  list-indexed family of subsets of `[X]^{≤ ℵ₀}`.
- `PaperLib.Set.CountableSubset.ordIio`: initial-segment embedding `α ↦ {β < α}` from `ω₁` into
  `[ω₁]^{≤ ℵ₀}`.
- `PaperLib.Forcing.IsProperPoset`: canonical properness predicate extending `Forcing.IsProper`.
- `PaperLib.Forcing.IsMasterForFamily`: master condition predicate for an indexed family of subsets
  of a forcing preorder.
- `PaperLib.Forcing.CollapseOmegaOne` and `PaperLib.Forcing.collapseTotalCoverClub`: the Lévy
  collapse `Col(ω, ω₁)` and its total-cover Boolean club in `RegularOpenAlgebra CollapseOmegaOne`.

## Main results

1. **Finite-tuple diagonal intersection and club/stationary equivalence between `ω₁` and
   `[ω₁]^{≤ ℵ₀}` (`PaperLib.Set.CountableSubset`)**:
   - `PaperLib.Set.CountableSubset.IsClub.diagInterList` and
     `PaperLib.Set.CountableSubset.diagInterList_mem_clubFilter`: diagonal intersection indexed by
     finite lists preserves clubs and club-filter membership on `[X]^{≤ ℵ₀}`.
   - `PaperLib.Set.CountableSubset.isClub_range_ordIio` (Jech, Lemma 8.21): the initial-segment
     embedding `α ↦ {β < α}` embeds `ω₁` into `[ω₁]^{≤ ℵ₀}` with club range.
   - `PaperLib.Set.CountableSubset.isClub_preimage_ordIio`,
     `PaperLib.Set.CountableSubset.isClub_image_ordIio_of_isClub`,
     `PaperLib.Set.CountableSubset.isStationary_image_ordIio_iff`, and
     `PaperLib.Set.CountableSubset.isStationary_preimage_ordIio_iff`: exact equivalence of club and
     stationary subsets between `ω₁` and `[ω₁]^{≤ ℵ₀}`.
2. **Master generic conditions and Baumgartner–Shelah properness equivalences
   (`PaperLib.Forcing`)**:
   - `PaperLib.Forcing.isMasterForFamily_iff_toRegularOpen_le`: Boolean-algebra characterization of
     indexed master conditions in `RegularOpenAlgebra P`.
   - `PaperLib.Forcing.isProperPoset_iff_forall_dense_master`,
     `PaperLib.Forcing.isProperPoset_iff_forall_predense_master`,
     `PaperLib.Forcing.isProperPoset_iff_forall_maxAntichain_master`, and
     `PaperLib.Forcing.isProperPoset_iff_skolem_master`: characterizations via clubs of master
     conditions for arbitrary dense families, predense families, maximal antichains, and Skolem
     closures.
   - `PaperLib.Forcing.isProperPoset_tfae`: five-way equivalence unifying `IsProperPoset`,
     dense-family master clubs, maximal-antichain master clubs, Shelah's properness game
     (`HasWinningProperStrategy`), and stationary preservation against Boolean clubs.
3. **Explicit stationary destruction by the Lévy collapse `Col(ω, ω₁)` (`PaperLib.Forcing`)**:
   - `PaperLib.Forcing.isBooleanCountable_const_top_collapseOmegaOne` and
     `PaperLib.Forcing.isBooleanClub_collapseTotalCoverClub`: the constant-`⊤` Boolean subset of
     `ω₁` is Boolean-countable in `Col(ω, ω₁)`, making `collapseTotalCoverClub` a Boolean club.
   - `PaperLib.Forcing.collapseOmegaOne_destroys_stationary_countableSubset` and
     `PaperLib.Forcing.nontrivial_and_not_isProperPoset_collapseOmegaOne`: `Col(ω, ω₁)` destroys
     every stationary subset of `[ω₁]^{≤ ℵ₀}` and is therefore nontrivial and non-proper.

## References

- J. E. Baumgartner, *Applications of the Proper Forcing Axiom*, in: Handbook of Set-Theoretic
  Topology, North-Holland, 1984, pp. 913–959. DOI: 10.1016/B978-0-444-86580-9.50024-0.
- T. Jech, *Set Theory*, 3rd Millennium Edition, Springer, 2003, Chapters 8 and 31.
  DOI: 10.1007/3-540-44761-X.
- S. Shelah, *Proper Forcing*, Lecture Notes in Mathematics 940, Springer, 1982.
  DOI: 10.1007/978-3-662-21543-2.
- S. Shelah, *Proper and Improper Forcing*, 2nd ed., Perspectives in Mathematical Logic, Springer,
  1998, Chapters I–III. DOI: 10.1007/978-3-662-12831-2.
-/

public section

open scoped Cardinal

universe u v

/-! ### Part 1: Finite-tuple diagonal intersection and club equivalence on `[ω₁]^{≤ ℵ₀}` -/

namespace PaperLib.Set.CountableSubset

open _root_.Set (CountableSubset)
open _root_.Set.CountableSubset hiding IsClub IsStationary

section DiagInterList

variable {X : Type u}

/-- Finite-tuple diagonal intersection of a list-indexed family
`C : List X → Set (CountableSubset X)`, consisting of all countable subsets `a` belonging to `C u`
for every finite list `u` of elements of `a`. -/
def diagInterList (C : List X → Set (CountableSubset X)) : Set (CountableSubset X) :=
  {a | ∀ u : List X, (∀ x ∈ u, x ∈ a) → a ∈ C u}

/-- Definitional equation for `diagInterList`. -/
theorem diagInterList_def (C : List X → Set (CountableSubset X)) :
    diagInterList C = {a | ∀ u : List X, (∀ x ∈ u, x ∈ a) → a ∈ C u} := by rfl

/-- Membership characterization for `diagInterList`. -/
@[grind =]
theorem mem_diagInterList_iff {C : List X → Set (CountableSubset X)} {a : CountableSubset X} :
    a ∈ diagInterList C ↔ ∀ u : List X, (∀ x ∈ u, x ∈ a) → a ∈ C u := by rfl

/-- Pointwise inclusion of list-indexed families implies inclusion of their diagonal
intersections. -/
theorem diagInterList_mono {C D : List X → Set (CountableSubset X)} (h : ∀ u, C u ⊆ D u) :
    diagInterList C ⊆ diagInterList D :=
  fun _ ha u hu ↦ h u (ha u hu)

private lemma exists_stage_mem_list {f : ℕ → CountableSubset X} (hf : Monotone f) :
    ∀ u : List X, (∀ x ∈ u, x ∈ omegaSup f) → ∃ N : ℕ, ∀ x ∈ u, x ∈ f N
  | [], _ => ⟨0, fun _ hx ↦ by cases hx⟩
  | x :: v, hxv => by
      obtain ⟨n₁, hn₁⟩ := mem_omegaSup_iff.mp (hxv x (List.mem_cons_self ..))
      obtain ⟨n₂, hn₂⟩ := exists_stage_mem_list hf v fun y hy ↦
        hxv y (List.mem_cons_of_mem x hy)
      refine ⟨max n₁ n₂, fun y hy ↦ ?_⟩
      rcases List.mem_cons.mp hy with rfl | hyv
      · exact hf (le_max_left n₁ n₂) hn₁
      · exact hf (le_max_right n₁ n₂) (hn₂ y hyv)

/-- Finite-tuple diagonal intersection preserves `ω`-chain closure. -/
theorem IsOmegaChainClosed.diagInterList {C : List X → Set (CountableSubset X)}
    (hC : ∀ u, IsOmegaChainClosed (C u)) : IsOmegaChainClosed (diagInterList C) := by
  intro f hf hmem u hu
  obtain ⟨N, hN⟩ := exists_stage_mem_list hf u hu
  have hshift : omegaSup f = omegaSup (fun k ↦ f (N + k)) :=
    (omegaSup_comp_strictMono hf (fun a b hab ↦ Nat.add_lt_add_left hab N)).symm
  rw [hshift]
  refine hC u (fun k ↦ f (N + k)) (fun a b hab ↦ hf (Nat.add_le_add_left hab N)) fun k ↦ ?_
  exact hmem (N + k) u fun x hx ↦ hf (Nat.le_add_right N k) (hN x hx)

/-- Finite-tuple diagonal intersection preserves clubs on `[X]^{≤ ℵ₀}`. -/
theorem IsClub.diagInterList {C : List X → Set (CountableSubset X)}
    (hC : ∀ u, _root_.Set.CountableSubset.IsClub (C u)) :
    _root_.Set.CountableSubset.IsClub (diagInterList C) := by
  classical
  refine ⟨IsOmegaChainClosed.diagInterList fun u ↦ (hC u).isOmegaChainClosed, fun a ↦ ?_⟩
  have hstep_ex : ∀ b : CountableSubset X,
      ∃ b' : CountableSubset X, b ≤ b' ∧ ∀ u : List X, (∀ x ∈ u, x ∈ b) → b' ∈ C u := by
    intro b
    have : Countable {u : List X // ∀ x ∈ u, x ∈ b} := (countable_tuples_in b).to_subtype
    have hclub :
        _root_.Set.CountableSubset.IsClub (⋂ u : {u : List X // ∀ x ∈ u, x ∈ b}, C u.1) :=
      _root_.Set.CountableSubset.IsClub.iInter_countable fun u ↦ hC u.1
    obtain ⟨b', hb'mem, hbb'⟩ := hclub.isCofinal b
    refine ⟨b', hbb', fun u hu ↦ ?_⟩
    exact Set.mem_iInter.mp hb'mem ⟨u, hu⟩
  let step : CountableSubset X → CountableSubset X := fun b ↦ Classical.choose (hstep_ex b)
  have hstep_le : ∀ b, b ≤ step b := fun b ↦ (Classical.choose_spec (hstep_ex b)).1
  have hstep_mem : ∀ b (u : List X), (∀ x ∈ u, x ∈ b) → step b ∈ C u :=
    fun b ↦ (Classical.choose_spec (hstep_ex b)).2
  let f : ℕ → CountableSubset X := fun n ↦ step^[n] a
  have hf_mono : Monotone f := monotone_nat_of_le_succ fun n ↦ by
    dsimp only [f]
    rw [Function.iterate_succ_apply']
    exact hstep_le _
  refine ⟨omegaSup f, fun u hu ↦ ?_, le_omegaSup f 0⟩
  obtain ⟨N, hN⟩ := exists_stage_mem_list hf_mono u hu
  have hshift : omegaSup f = omegaSup (fun k ↦ f (N + 1 + k)) :=
    (omegaSup_comp_strictMono hf_mono (fun i j hij ↦ Nat.add_lt_add_left hij (N + 1))).symm
  rw [hshift]
  refine (hC u).isOmegaChainClosed (fun k ↦ f (N + 1 + k))
    (fun i j hij ↦ hf_mono (Nat.add_le_add_left hij (N + 1))) fun k ↦ ?_
  have heq : f (N + 1 + k) = step (f (N + k)) := by
    have hidx : N + 1 + k = (N + k) + 1 := by omega
    rw [hidx]
    exact Function.iterate_succ_apply' step (N + k) a
  rw [heq]
  exact hstep_mem (f (N + k)) u fun x hx ↦ hf_mono (Nat.le_add_right N k) (hN x hx)

/-- Finite-tuple diagonal intersection preserves membership in the club filter on `[X]^{≤ ℵ₀}`. -/
theorem diagInterList_mem_clubFilter {C : List X → Set (CountableSubset X)}
    (hC : ∀ u, C u ∈ clubFilter X) : diagInterList C ∈ clubFilter X := by
  choose D hD_club hD_sub using fun u ↦ mem_clubFilter_iff.mp (hC u)
  exact mem_clubFilter_iff.mpr ⟨diagInterList D, IsClub.diagInterList hD_club,
    diagInterList_mono hD_sub⟩

end DiagInterList

section OrdIio

private noncomputable def omegaOneToTypeEquiv :
    (Cardinal.aleph 1 : Cardinal.{u}).ord.ToType ≃o Set.Iio (Ordinal.omega 1 : Ordinal.{u}) where
  toFun a :=
    ⟨((Ordinal.ToType.mk (o := (Cardinal.aleph 1 : Cardinal.{u}).ord)).symm a).1,
      (Cardinal.ord_aleph 1) ▸
        ((Ordinal.ToType.mk (o := (Cardinal.aleph 1 : Cardinal.{u}).ord)).symm a).2⟩
  invFun x := Ordinal.ToType.mk ⟨x.1, (Cardinal.ord_aleph 1).symm ▸ x.2⟩
  left_inv a := by simp
  right_inv x := by ext; simp
  map_rel_iff' :=
    (Ordinal.ToType.mk (o := (Cardinal.aleph 1 : Cardinal.{u}).ord)).symm.le_iff_le

private lemma exists_gt_of_countable_omegaOne
    {U : Set (Set.Iio (Ordinal.omega 1 : Ordinal.{u}))} (hU : U.Countable) :
    ∃ δ : Set.Iio (Ordinal.omega 1 : Ordinal.{u}), ∀ α ∈ U, α < δ := by
  let e := omegaOneToTypeEquiv.{u}
  let V : Set (Cardinal.aleph 1 : Cardinal.{u}).ord.ToType := e ⁻¹' U
  have hV : V.Countable := hU.preimage e.injective
  have hlt : #V < Order.cof (Cardinal.aleph 1 : Cardinal.{u}).ord.ToType := by
    rw [← Ordinal.cof_type, Ordinal.type_toType, Cardinal.isRegular_aleph_one.cof_ord]
    exact (Cardinal.le_aleph0_iff_set_countable.mpr hV).trans_lt Cardinal.aleph0_lt_aleph_one
  have hnc : ¬ IsCofinal V := fun hcof ↦ not_le_of_gt hlt (Order.cof_le hcof)
  rw [IsCofinal] at hnc
  push Not at hnc
  obtain ⟨δ, hδ⟩ := hnc
  exact ⟨e δ, fun α hα ↦ by
    have hlt' : e.symm α < δ := hδ (e.symm α) (by simpa [V] using hα)
    simpa using e.strictMono hlt'⟩

/-- Every initial segment `{β | β < α}` of `ω₁` is countable. -/
theorem countable_Iio_omegaOne (α : Set.Iio (Ordinal.omega 1 : Ordinal.{u})) :
    ({β : Set.Iio (Ordinal.omega 1 : Ordinal.{u}) | β < α}).Countable := by
  let e := omegaOneToTypeEquiv.{u}
  have hlt : #(Set.Iio (e.symm α)) < Cardinal.aleph 1 := by
    have h := Cardinal.mk_Iio_lt (e.symm α) (by rw [Cardinal.mk_ord_toType, Ordinal.type_toType])
    rwa [Cardinal.mk_ord_toType] at h
  have hcnt : (Set.Iio (e.symm α)).Countable :=
    Cardinal.le_aleph0_iff_set_countable.mp (Cardinal.lt_aleph_one_iff.mp hlt)
  have heq : {β : Set.Iio (Ordinal.omega 1 : Ordinal.{u}) | β < α} =
      e '' Set.Iio (e.symm α) := by
    ext β
    constructor
    · intro hβ
      refine ⟨e.symm β, ?_, e.apply_symm_apply β⟩
      exact e.symm.strictMono hβ
    · rintro ⟨γ, hγ, rfl⟩
      simpa using e.strictMono hγ
  rw [heq]
  exact hcnt.image e

/-- The initial-segment embedding `α ↦ {β < α}` from `ω₁` into `[ω₁]^{≤ ℵ₀}`. -/
def ordIio (α : Set.Iio (Ordinal.omega 1 : Ordinal.{u})) :
    CountableSubset (Set.Iio (Ordinal.omega 1 : Ordinal.{u})) :=
  ⟨{β | β < α}, countable_Iio_omegaOne α⟩

/-- Definitional equation for `ordIio`. -/
theorem ordIio_def (α : Set.Iio (Ordinal.omega 1 : Ordinal.{u})) :
    ordIio α = ⟨{β | β < α}, countable_Iio_omegaOne α⟩ := by rfl

/-- Membership characterization for `ordIio`. -/
@[simp, grind =]
theorem mem_ordIio_iff {α β : Set.Iio (Ordinal.omega 1 : Ordinal.{u})} :
    β ∈ ordIio α ↔ β < α := by rfl

/-- Underlying set of `ordIio α`. -/
@[simp]
theorem coe_ordIio (α : Set.Iio (Ordinal.omega 1 : Ordinal.{u})) :
    (ordIio α : Set (Set.Iio (Ordinal.omega 1 : Ordinal.{u}))) = Set.Iio α := by rfl

/-- `ordIio` is monotone. -/
theorem ordIio_mono : Monotone (ordIio.{u}) :=
  fun _ _ hab _ hβ ↦ lt_of_lt_of_le hβ hab

/-- `ordIio` is strictly monotone. -/
theorem ordIio_strictMono : StrictMono (ordIio.{u}) := by
  intro α β hαβ
  refine lt_of_le_of_ne (ordIio_mono hαβ.le) fun heq ↦ ?_
  have hmem : α ∈ ordIio α := heq ▸ hαβ
  exact lt_irrefl α hmem

/-- `ordIio` is injective. -/
theorem ordIio_injective : Function.Injective (ordIio.{u}) :=
  ordIio_strictMono.injective

/-- Order-embedding characterization for `ordIio`. -/
@[simp, grind =]
theorem ordIio_le_iff {α β : Set.Iio (Ordinal.omega 1 : Ordinal.{u})} :
    ordIio α ≤ ordIio β ↔ α ≤ β :=
  ordIio_strictMono.le_iff_le

/-- Strict order-embedding characterization for `ordIio`. -/
@[simp, grind =]
theorem ordIio_lt_iff {α β : Set.Iio (Ordinal.omega 1 : Ordinal.{u})} :
    ordIio α < ordIio β ↔ α < β :=
  ordIio_strictMono.lt_iff_lt

private lemma exists_isLUB_range_omegaOne
    (g : ℕ → Set.Iio (Ordinal.omega 1 : Ordinal.{u})) :
    ∃ α : Set.Iio (Ordinal.omega 1 : Ordinal.{u}), IsLUB (Set.range g) α := by
  obtain ⟨δ, hδ⟩ := exists_gt_of_countable_omegaOne (Set.countable_range g)
  have hbdd : BddAbove (Set.range fun n ↦ (g n).1) :=
    ⟨δ.1, by rintro _ ⟨n, rfl⟩; exact (hδ (g n) ⟨n, rfl⟩).le⟩
  have hsup_le : (⨆ n, (g n).1) ≤ δ.1 := ciSup_le fun n ↦ (hδ (g n) ⟨n, rfl⟩).le
  refine ⟨⟨⨆ n, (g n).1, lt_of_le_of_lt hsup_le δ.2⟩, ⟨?_, ?_⟩⟩
  · rintro _ ⟨n, rfl⟩
    exact le_ciSup hbdd n
  · intro β hβ
    exact Subtype.coe_le_coe.mp (ciSup_le fun n ↦ Subtype.coe_le_coe.mpr (hβ ⟨n, rfl⟩))

/-- If `α` is the least upper bound of `Set.range f` in `ω₁`, then `ordIio α` equals
`omegaSup (fun n ↦ ordIio (f n))`. -/
theorem ordIio_eq_omegaSup_of_isLUB
    {f : ℕ → Set.Iio (Ordinal.omega 1 : Ordinal.{u})}
    {α : Set.Iio (Ordinal.omega 1 : Ordinal.{u})} (hα : IsLUB (Set.range f) α) :
    ordIio α = omegaSup (fun n ↦ ordIio (f n)) := by
  ext β
  rw [mem_ordIio_iff, mem_omegaSup_iff]
  constructor
  · intro hβα
    by_contra hnot
    simp only [mem_ordIio_iff, not_exists, not_lt] at hnot
    have hle : α ≤ β := hα.2 (by rintro _ ⟨n, rfl⟩; exact hnot n)
    exact not_lt_of_ge hle hβα
  · rintro ⟨n, hβn⟩
    exact lt_of_lt_of_le (mem_ordIio_iff.mp hβn) (hα.1 ⟨n, rfl⟩)

/-- Every `ω`-sequence `f : ℕ → Set.Iio (Ordinal.omega 1)` has a supremum `α < ω₁` whose
initial-segment image equals `omegaSup (fun n ↦ ordIio (f n))`. -/
theorem ordIio_iSup (f : ℕ → Set.Iio (Ordinal.omega 1 : Ordinal.{u})) :
    ∃ α : Set.Iio (Ordinal.omega 1 : Ordinal.{u}),
      IsLUB (Set.range f) α ∧ ordIio α = omegaSup (fun n ↦ ordIio (f n)) := by
  obtain ⟨α, hα⟩ := exists_isLUB_range_omegaOne f
  exact ⟨α, hα, ordIio_eq_omegaSup_of_isLUB hα⟩

/-- **Jech, Lemma 8.21**: the range of the initial-segment embedding `ordIio` is a club in
`[ω₁]^{≤ ℵ₀}`. -/
theorem isClub_range_ordIio :
    _root_.Set.CountableSubset.IsClub (Set.range (ordIio.{u})) := by
  refine ⟨fun f _ hmem ↦ ?_, fun a ↦ ?_⟩
  · choose g hg using hmem
    obtain ⟨α, _, hα⟩ := ordIio_iSup g
    refine ⟨α, ?_⟩
    rw [hα]
    congr 1
    funext n
    exact hg n
  · obtain ⟨δ, hδ⟩ := exists_gt_of_countable_omegaOne (countable_coe a)
    exact ⟨ordIio δ, ⟨δ, rfl⟩, fun β hβ ↦ hδ β hβ⟩

/-- The preimage under `ordIio` of any club in `[ω₁]^{≤ ℵ₀}` is a club in `ω₁`. -/
theorem isClub_preimage_ordIio
    {𝒞 : Set (CountableSubset (Set.Iio (Ordinal.omega 1 : Ordinal.{u})))}
    (h𝒞 : _root_.Set.CountableSubset.IsClub 𝒞) : _root_.IsClub (ordIio ⁻¹' 𝒞) := by
  refine ⟨fun s hs hne _ α hα ↦ ?_, fun α₀ ↦ ?_⟩
  · by_cases hmem : α ∈ s
    · exact hs hmem
    · have hs_sub : s ⊆ {β | β < α} := fun β hβ ↦
        lt_of_le_of_ne (hα.1 hβ) (fun heq ↦ hmem (heq ▸ hβ))
      have hs_cnt : s.Countable := (countable_Iio_omegaOne α).mono hs_sub
      obtain ⟨e, he⟩ := hs_cnt.exists_eq_range hne
      let g : ℕ → Set.Iio (Ordinal.omega 1 : Ordinal.{u}) :=
        Nat.rec (e 0) fun n prev ↦ max prev (e (n + 1))
      have hg_mono : Monotone g := monotone_nat_of_le_succ fun n ↦ le_max_left _ _
      have hg_mem : ∀ n, g n ∈ s := fun n ↦ by
        induction n with
        | zero => exact he ▸ Set.mem_range_self 0
        | succ n ih =>
            change max (g n) (e (n + 1)) ∈ s
            rcases le_total (g n) (e (n + 1)) with h | h
            · rw [max_eq_right h]; exact he ▸ Set.mem_range_self (n + 1)
            · rw [max_eq_left h]; exact ih
      have he_le_g : ∀ n, e n ≤ g n := fun n ↦ by
        cases n with
        | zero => exact le_rfl
        | succ n => exact le_max_right _ _
      have hα_lub : IsLUB (Set.range g) α := by
        refine ⟨by rintro _ ⟨n, rfl⟩; exact hα.1 (hg_mem n), fun β hβ ↦ hα.2 fun x hx ↦ ?_⟩
        obtain ⟨n, rfl⟩ : x ∈ Set.range e := he ▸ hx
        exact (he_le_g n).trans (hβ ⟨n, rfl⟩)
      change ordIio α ∈ 𝒞
      rw [ordIio_eq_omegaSup_of_isLUB hα_lub]
      exact h𝒞.isOmegaChainClosed (fun n ↦ ordIio (g n))
        (fun i j hij ↦ ordIio_mono (hg_mono hij)) fun n ↦ hs (hg_mem n)
  · have hinter : _root_.Set.CountableSubset.IsClub (𝒞 ∩ Set.range ordIio) :=
      h𝒞.inter isClub_range_ordIio
    obtain ⟨b, ⟨hb𝒞, ⟨α, rfl⟩⟩, hle⟩ := hinter.isCofinal (ordIio α₀)
    exact ⟨α, hb𝒞, ordIio_le_iff.mp hle⟩

/-- The image under `ordIio` of any club in `ω₁` is a club in `[ω₁]^{≤ ℵ₀}`. -/
theorem isClub_image_ordIio_of_isClub
    {C : Set (Set.Iio (Ordinal.omega 1 : Ordinal.{u}))}
    (hC : _root_.IsClub C) : _root_.Set.CountableSubset.IsClub (ordIio '' C) := by
  refine ⟨fun f _ hmem ↦ ?_, fun a ↦ ?_⟩
  · choose g hgC hg using hmem
    obtain ⟨α, hα_lub, hα_eq⟩ := ordIio_iSup g
    have hαC : α ∈ C := hC.isLUB_mem (t := Set.range g)
      (by rintro _ ⟨n, rfl⟩; exact hgC n) ⟨g 0, 0, rfl⟩ hα_lub
    refine ⟨α, hαC, ?_⟩
    rw [hα_eq]
    congr 1
    funext n
    exact hg n
  · obtain ⟨_, ⟨α₀, rfl⟩, haα₀⟩ := isClub_range_ordIio.isCofinal a
    obtain ⟨α, hαC, hα₀α⟩ := hC.isCofinal α₀
    exact ⟨ordIio α, ⟨α, hαC, rfl⟩, haα₀.trans (ordIio_mono hα₀α)⟩

/-- A subset `S ⊆ ω₁` is stationary in `ω₁` if and only if its initial-segment image `ordIio '' S`
is stationary in `[ω₁]^{≤ ℵ₀}`. -/
theorem isStationary_image_ordIio_iff
    {S : Set (Set.Iio (Ordinal.omega 1 : Ordinal.{u}))} :
    _root_.Set.CountableSubset.IsStationary (ordIio '' S) ↔ _root_.IsStationary S := by
  constructor
  · intro hS C hC
    obtain ⟨_, ⟨α, hαS, rfl⟩, ⟨β, hβC, hEq⟩⟩ := hS (ordIio '' C) (isClub_image_ordIio_of_isClub hC)
    have hαβ : α = β := ordIio_injective hEq.symm
    exact ⟨α, hαS, hαβ ▸ hβC⟩
  · intro hS 𝒞 h𝒞
    obtain ⟨α, hαS, hα𝒞⟩ := hS (isClub_preimage_ordIio h𝒞)
    exact ⟨ordIio α, ⟨α, hαS, rfl⟩, hα𝒞⟩

/-- A subset `𝒮 ⊆ [ω₁]^{≤ ℵ₀}` is stationary if and only if `ordIio ⁻¹' 𝒮` is stationary in
`ω₁`. -/
theorem isStationary_preimage_ordIio_iff
    {𝒮 : Set (CountableSubset (Set.Iio (Ordinal.omega 1 : Ordinal.{u})))} :
    _root_.Set.CountableSubset.IsStationary 𝒮 ↔ _root_.IsStationary (ordIio ⁻¹' 𝒮) := by
  rw [← isStationary_image_ordIio_iff]
  have heq : ordIio '' (ordIio ⁻¹' 𝒮) = 𝒮 ∩ Set.range ordIio := Set.image_preimage_eq_inter_range
  rw [heq]
  exact ⟨fun h𝒮 ↦ h𝒮.inter_isClub isClub_range_ordIio, fun h ↦ h.mono Set.inter_subset_left⟩

end OrdIio

end PaperLib.Set.CountableSubset

/-! ### Part 2: Master generic conditions and Baumgartner–Shelah properness equivalences -/

namespace PaperLib.Forcing

open _root_.Forcing

section MasterForFamily

/-- Properness of a forcing preorder `P`, extending the canonical `Forcing.IsProper` predicate. -/
abbrev IsProperPoset (P : Type u) [Preorder P] : Prop := IsProper P

/-- Definitional equation for `IsProperPoset`. -/
theorem isProperPoset_def (P : Type u) [Preorder P] : IsProperPoset P = IsProper P := rfl

/-- Equivalence characterization for `IsProperPoset`. -/
theorem isProperPoset_iff (P : Type u) [Preorder P] : IsProperPoset P ↔ IsProper P := Iff.rfl

variable {P : Type u} [Preorder P] {I : Type v}

/-- A condition `q : P` is **master for an indexed family** `(D i)_{i ∈ J}` over `M : Set P` if
`q` is `(M, D i)`-master (i.e. `D i ∩ M` is predense below `q`) for every `i ∈ J`. -/
def IsMasterForFamily (M : Set P) (D : I → Set P) (J : Set I) (q : P) : Prop :=
  ∀ i ∈ J, IsMasterFor M (D i) q

/-- Definitional equation for `IsMasterForFamily`. -/
theorem isMasterForFamily_def (M : Set P) (D : I → Set P) (J : Set I) (q : P) :
    IsMasterForFamily M D J q = ∀ i ∈ J, IsMasterFor M (D i) q := by rfl

/-- Characterization of `IsMasterForFamily`. -/
@[grind =]
theorem isMasterForFamily_iff {M : Set P} {D : I → Set P} {J : Set I} {q : P} :
    IsMasterForFamily M D J q ↔ ∀ i ∈ J, IsMasterFor M (D i) q := by rfl

/-- `IsMasterForFamily M D J q` coincides with `IsMasterCondition M (D '' J) q`. -/
theorem isMasterForFamily_iff_isMasterCondition {M : Set P} {D : I → Set P} {J : Set I} {q : P} :
    IsMasterForFamily M D J q ↔ IsMasterCondition M (D '' J) q := by
  constructor
  · rintro h _ ⟨i, hi, rfl⟩
    exact h i hi
  · intro h i hi
    exact h (D i) ⟨i, hi, rfl⟩

/-- Strengthening a master condition for a family preserves mastery. -/
theorem IsMasterForFamily.mono_cond {M : Set P} {D : I → Set P} {J : Set I} {q q' : P}
    (hle : q' ≤ q) (h : IsMasterForFamily M D J q) : IsMasterForFamily M D J q' :=
  fun i hi ↦ (h i hi).mono_cond hle

/-- Enlarging the model environment `M` preserves mastery for a family. -/
theorem IsMasterForFamily.mono_env {M M' : Set P} {D : I → Set P} {J : Set I} {q : P}
    (hMM' : M ⊆ M') (h : IsMasterForFamily M D J q) : IsMasterForFamily M' D J q :=
  fun i hi ↦ (h i hi).mono_env hMM'

/-- Shrinking the index set `J` preserves mastery for a family. -/
theorem IsMasterForFamily.mono_index {M : Set P} {D : I → Set P} {J J' : Set I} {q : P}
    (hJJ' : J' ⊆ J) (h : IsMasterForFamily M D J q) : IsMasterForFamily M D J' q :=
  fun i hi ↦ h i (hJJ' hi)

/-- Pointwise enlargement of the sets `D i` preserves mastery for a family. -/
theorem IsMasterForFamily.mono_family {M : Set P} {D D' : I → Set P} {J : Set I} {q : P}
    (hDD' : ∀ i ∈ J, D i ⊆ D' i) (h : IsMasterForFamily M D J q) :
    IsMasterForFamily M D' J q :=
  fun i hi ↦ (h i hi).mono (Set.inter_subset_inter_left M (hDD' i hi))

/-- **Boolean-algebra characterization of master conditions**: `q` is `(M, D, J)`-master if and
only if `toRegularOpen q ≤ ⨅ i ∈ J, ⨆ d ∈ D i ∩ M, toRegularOpen d` in `RegularOpenAlgebra P`. -/
theorem isMasterForFamily_iff_toRegularOpen_le {M : Set P} {D : I → Set P} {J : Set I} {q : P} :
    IsMasterForFamily M D J q ↔
      toRegularOpen q ≤ ⨅ i ∈ J, ⨆ d ∈ D i ∩ M, toRegularOpen d := by
  rw [isMasterForFamily_iff, le_iInf₂_iff]
  exact forall₂_congr fun i _ ↦ isPredenseBelow_iff_toRegularOpen_le_biSup

end MasterForFamily

section ProperCharacterizations

private lemma isDense_lowerClosure_of_isPredense {P : Type u} [Preorder P] {S : Set P}
    (hS : IsPredense S) : IsDense (lowerClosure S : Set P) := by
  intro p
  obtain ⟨s, hsS, r, hrp, hrs⟩ := hS p
  exact ⟨r, hrp, s, hsS, hrs⟩

private lemma isPredense_of_isMaxAntichain {P : Type u} [Preorder P] {A : Set P}
    (hA : IsMaxAntichain (Compat (P := P)) A) : IsPredense A := by
  intro p
  by_cases hpA : p ∈ A
  · exact ⟨p, hpA, Compat.refl p⟩
  · by_contra hnot
    push Not at hnot
    have hant : IsAntichain (Compat (P := P)) (insert p A) :=
      hA.1.insert (fun a ha _ hcp ↦ hnot a ha hcp.symm) fun a ha _ hcp ↦ hnot a ha hcp
    have heq : A = insert p A := hA.2 hant (Set.subset_insert p A)
    exact hpA (heq ▸ Set.mem_insert p A)

/-- Universe-polymorphic predense-family master club: every proper poset `P` admits a club of
countable subsets with master conditions for any `I`-indexed family of predense subsets. -/
theorem IsProper.exists_club_predense_master_univ {P : Type u} [Preorder P] [IsProper P]
    (I : Type v) (S : I → Set P) (hS : ∀ i, IsPredense (S i)) :
    ∃ 𝒞 : Set (Set.CountableSubset (I ⊕ P)), Set.CountableSubset.IsClub 𝒞 ∧
      ∀ Z ∈ 𝒞, ∀ p : P, Sum.inr p ∈ Z → ∃ q ≤ p,
        IsMasterForFamily (Sum.inr ⁻¹' (Z : Set (I ⊕ P))) S
          (Sum.inl ⁻¹' (Z : Set (I ⊕ P))) q := by
  classical
  let D : I → Set P := fun i ↦ (lowerClosure (S i) : Set P)
  have hD_dense : ∀ i, IsDense (D i) := fun i ↦ isDense_lowerClosure_of_isPredense (hS i)
  have hD_low : ∀ i, IsLowerSet (D i) := fun i ↦ (lowerClosure (S i)).lower'
  obtain ⟨𝒞₁, h𝒞₁_club, h𝒞₁_master⟩ :=
    _root_.Forcing.IsProper.exists_club_master_univ I D hD_dense hD_low
  let h : List (I ⊕ P) → Set.CountableSubset (I ⊕ P)
    | [Sum.inl i, Sum.inr r] =>
        if hr : ∃ s ∈ S i, r ≤ s then
          Set.CountableSubset.singleton (Sum.inr (Classical.choose hr))
        else ⊥
    | _ => ⊥
  refine ⟨𝒞₁ ∩ Set.CountableSubset.skolemClosedSet h,
    h𝒞₁_club.inter (Set.CountableSubset.isClub_skolemClosedSet h), ?_⟩
  intro Z ⟨hZ₁, hZ₂⟩ p hpZ
  obtain ⟨q, hqp, hq_master⟩ := h𝒞₁_master Z hZ₁ p hpZ
  refine ⟨q, hqp, fun i hiZ r hrq ↦ ?_⟩
  obtain ⟨t, ⟨htD, htZ⟩, ⟨u, hur, hut⟩⟩ :=
    hq_master (D i) ⟨i, hiZ, rfl⟩ r hrq
  have hex : ∃ s ∈ S i, t ≤ s := htD
  let s : P := Classical.choose hex
  have hsS : s ∈ S i := (Classical.choose_spec hex).1
  have hts : t ≤ s := (Classical.choose_spec hex).2
  have hlist : ∀ x ∈ ([Sum.inl i, Sum.inr t] : List (I ⊕ P)), x ∈ Z := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact hiZ
    · rcases List.mem_cons.mp hx' with rfl | hx''
      · exact htZ
      · cases hx''
  have hsZ : Sum.inr s ∈ Z := by
    have hle : h [Sum.inl i, Sum.inr t] ≤ Z := hZ₂ [Sum.inl i, Sum.inr t] hlist
    have hsin : Sum.inr s ∈ h [Sum.inl i, Sum.inr t] := by
      dsimp only [h]
      split_ifs
      exact Set.CountableSubset.mem_singleton_iff.mpr rfl
    exact hle hsin
  exact ⟨s, ⟨hsS, hsZ⟩, ⟨u, hur, hut.trans hts⟩⟩

/-- **Master condition characterization for arbitrary dense families**: dropping the `IsLowerSet`
hypothesis from `IsProper` yields an equivalent characterization. -/
theorem isProperPoset_iff_forall_dense_master (P : Type u) [Preorder P] :
    IsProperPoset P ↔
      ∀ (I : Type u) (D : I → Set P), (∀ i, IsDense (D i)) →
        ∃ 𝒞 : Set (Set.CountableSubset (I ⊕ P)), Set.CountableSubset.IsClub 𝒞 ∧
          ∀ Z ∈ 𝒞, ∀ p : P, Sum.inr p ∈ Z → ∃ q ≤ p,
            IsMasterForFamily (Sum.inr ⁻¹' (Z : Set (I ⊕ P))) D
              (Sum.inl ⁻¹' (Z : Set (I ⊕ P))) q := by
  constructor
  · intro hP I D hD
    have : IsProper P := hP
    exact IsProper.exists_club_predense_master_univ I D fun i ↦ (hD i).isPredense
  · intro h
    refine ⟨fun I D hD _ ↦ ?_⟩
    obtain ⟨𝒞, h𝒞_club, h𝒞⟩ := h I D hD
    refine ⟨𝒞, h𝒞_club, fun Z hZ p hpZ ↦ ?_⟩
    obtain ⟨q, hqp, hq⟩ := h𝒞 Z hZ p hpZ
    exact ⟨q, hqp, isMasterForFamily_iff_isMasterCondition.mp hq⟩

/-- **Master condition characterization for predense families**: `P` is proper if and only if every
indexed family of predense subsets admits a club of countable subsets with master conditions. -/
theorem isProperPoset_iff_forall_predense_master (P : Type u) [Preorder P] :
    IsProperPoset P ↔
      ∀ (I : Type u) (S : I → Set P), (∀ i, IsPredense (S i)) →
        ∃ 𝒞 : Set (Set.CountableSubset (I ⊕ P)), Set.CountableSubset.IsClub 𝒞 ∧
          ∀ Z ∈ 𝒞, ∀ p : P, Sum.inr p ∈ Z → ∃ q ≤ p,
            IsMasterForFamily (Sum.inr ⁻¹' (Z : Set (I ⊕ P))) S
              (Sum.inl ⁻¹' (Z : Set (I ⊕ P))) q := by
  constructor
  · intro hP I S hS
    have : IsProper P := hP
    exact IsProper.exists_club_predense_master_univ I S hS
  · intro h
    rw [isProperPoset_iff_forall_dense_master]
    exact fun I D hD ↦ h I D fun i ↦ (hD i).isPredense

/-- **Master condition characterization for maximal antichains**: `P` is proper if and only if
every indexed family of maximal antichains admits a club of countable subsets with master
conditions. -/
theorem isProperPoset_iff_forall_maxAntichain_master (P : Type u) [Preorder P] :
    IsProperPoset P ↔
      ∀ (I : Type u) (A : I → Set P), (∀ i, IsMaxAntichain (Compat (P := P)) (A i)) →
        ∃ 𝒞 : Set (Set.CountableSubset (I ⊕ P)), Set.CountableSubset.IsClub 𝒞 ∧
          ∀ Z ∈ 𝒞, ∀ p : P, Sum.inr p ∈ Z → ∃ q ≤ p,
            IsMasterForFamily (Sum.inr ⁻¹' (Z : Set (I ⊕ P))) A
              (Sum.inl ⁻¹' (Z : Set (I ⊕ P))) q := by
  constructor
  · intro hP I A hA
    have : IsProper P := hP
    exact IsProper.exists_club_predense_master_univ I A fun i ↦ isPredense_of_isMaxAntichain (hA i)
  · intro h
    rw [isProperPoset_iff_forall_dense_master]
    intro I D hD
    choose A hAD hA_max using fun i ↦ (hD i).exists_maxAntichain_subset
    obtain ⟨𝒞, h𝒞_club, h𝒞⟩ := h I A hA_max
    refine ⟨𝒞, h𝒞_club, fun Z hZ p hpZ ↦ ?_⟩
    obtain ⟨q, hqp, hq⟩ := h𝒞 Z hZ p hpZ
    exact ⟨q, hqp, hq.mono_family fun i _ ↦ hAD i⟩

/-- **Skolem-hull master condition characterization** (via Kueker's theorem): `P` is proper if and
only if every indexed family of dense subsets admits a Skolem function `h` whose closed countable
subsets all admit master strengthenings. -/
theorem isProperPoset_iff_skolem_master (P : Type u) [Preorder P] :
    IsProperPoset P ↔
      ∀ (I : Type u) (D : I → Set P), (∀ i, IsDense (D i)) →
        ∃ h : List (I ⊕ P) → Set.CountableSubset (I ⊕ P),
          ∀ Z ∈ Set.CountableSubset.skolemClosedSet h, ∀ p : P, Sum.inr p ∈ Z → ∃ q ≤ p,
            IsMasterForFamily (Sum.inr ⁻¹' (Z : Set (I ⊕ P))) D
              (Sum.inl ⁻¹' (Z : Set (I ⊕ P))) q := by
  rw [isProperPoset_iff_forall_dense_master]
  constructor
  · intro hP I D hD
    obtain ⟨𝒞, h𝒞_club, h𝒞⟩ := hP I D hD
    obtain ⟨h, hh_sub⟩ := Set.CountableSubset.exists_skolemClosedSet_subset_of_isClub h𝒞_club
    exact ⟨h, fun Z hZ ↦ h𝒞 Z (hh_sub hZ)⟩
  · intro hP I D hD
    obtain ⟨h, hh⟩ := hP I D hD
    exact ⟨Set.CountableSubset.skolemClosedSet h, Set.CountableSubset.isClub_skolemClosedSet h, hh⟩

/-- **Five-way Baumgartner–Shelah equivalence of properness** uniting `IsProperPoset`, arbitrary
dense-family master clubs, maximal-antichain master clubs, winning strategies in Shelah's
properness game, and preservation of stationary subsets of `[X]^{≤ ℵ₀}` against Boolean clubs. -/
theorem isProperPoset_tfae (P : Type u) [Preorder P] :
    List.TFAE
      [ IsProperPoset P
      , ∀ (I : Type u) (D : I → Set P), (∀ i, IsDense (D i)) →
          ∃ 𝒞 : Set (Set.CountableSubset (I ⊕ P)), Set.CountableSubset.IsClub 𝒞 ∧
            ∀ Z ∈ 𝒞, ∀ p : P, Sum.inr p ∈ Z → ∃ q ≤ p,
              IsMasterForFamily (Sum.inr ⁻¹' (Z : Set (I ⊕ P))) D
                (Sum.inl ⁻¹' (Z : Set (I ⊕ P))) q
      , ∀ (I : Type u) (A : I → Set P), (∀ i, IsMaxAntichain (Compat (P := P)) (A i)) →
          ∃ 𝒞 : Set (Set.CountableSubset (I ⊕ P)), Set.CountableSubset.IsClub 𝒞 ∧
            ∀ Z ∈ 𝒞, ∀ p : P, Sum.inr p ∈ Z → ∃ q ≤ p,
              IsMasterForFamily (Sum.inr ⁻¹' (Z : Set (I ⊕ P))) A
                (Sum.inl ⁻¹' (Z : Set (I ⊕ P))) q
      , ∀ p₀ : P, HasWinningProperStrategy P p₀
      , ∀ (X : Type u) (𝒮 : Set (Set.CountableSubset X)), Set.CountableSubset.IsStationary 𝒮 →
          ∀ (Φ : (X → RegularOpenAlgebra P) → RegularOpenAlgebra P), IsBooleanClub Φ →
            ∀ p : P, ∃ q ≤ p, ∃ a ∈ 𝒮,
              toRegularOpen q ≤ Φ (bvCheckSet (RegularOpenAlgebra P) (a : Set X)) ] := by
  tfae_have 1 ↔ 2 := isProperPoset_iff_forall_dense_master P
  tfae_have 1 ↔ 3 := isProperPoset_iff_forall_maxAntichain_master P
  tfae_have 1 ↔ 4 := isProper_iff_forall_hasWinningProperStrategy
  tfae_have 1 ↔ 5 := isProper_iff_preserves_stationary
  tfae_finish

end ProperCharacterizations

/-! ### Part 3: Explicit `Col(ω, ω₁)` destruction of stationary subsets of `[ω₁]^{≤ ℵ₀}` -/

section CollapseOmegaOne

/-- The Lévy collapse `Col(ω, ω₁)` adjoining a generic surjection from `ℕ` onto `ω₁`. -/
abbrev CollapseOmegaOne : Type (u + 1) :=
  LevyCollapse (Set.Iio (Ordinal.omega 1 : Ordinal.{u}))

/-- The Boolean club predicate on `[ω₁]^{≤ ℵ₀}` in `RegularOpenAlgebra CollapseOmegaOne` assigning
to a Boolean subset `μ` the Boolean truth value `⨅ α, μ α` that `μ` covers all of `ω₁`. -/
def collapseTotalCoverClub :
    (Set.Iio (Ordinal.omega 1 : Ordinal.{u}) → RegularOpenAlgebra CollapseOmegaOne.{u}) →
      RegularOpenAlgebra CollapseOmegaOne.{u} :=
  fun μ ↦ ⨅ α, μ α

/-- Definitional equation for `collapseTotalCoverClub`. -/
theorem collapseTotalCoverClub_def :
    collapseTotalCoverClub.{u} = fun μ ↦ ⨅ α, μ α := by rfl

/-- Evaluation formula for `collapseTotalCoverClub`. -/
@[simp, grind =]
theorem collapseTotalCoverClub_apply
    (μ : Set.Iio (Ordinal.omega 1 : Ordinal.{u}) → RegularOpenAlgebra CollapseOmegaOne.{u}) :
    collapseTotalCoverClub μ = ⨅ α, μ α := by rfl

private lemma isBooleanCountable_const_top_levyCollapse (X : Type v) :
    IsBooleanCountable (fun _ : X ↦ (⊤ : RegularOpenAlgebra (LevyCollapse X))) := by
  classical
  let s : ℕ → X → LevyCollapse X := fun n x ↦ AddPoset.single Cardinal.one_lt_aleph0 n x
  let W : ℕ → Set (RegularOpenAlgebra (LevyCollapse X)) :=
    fun n ↦ Set.range fun x : X ↦ toRegularOpen (s n x)
  let g : ∀ n, W n → X := fun _ w ↦ Classical.choose w.2
  have hsingle_eq : ∀ {n : ℕ} {x y : X}, Compat (s n x) (s n y) → x = y := by
    intro n x y hcompat
    have hfn := fn_eq_of_compat hcompat n
      (AddPoset.mem_dom_single_self Cardinal.one_lt_aleph0 n x)
      (AddPoset.mem_dom_single_self Cardinal.one_lt_aleph0 n y)
    rwa [AddPoset.fn_single_self, AddPoset.fn_single_self] at hfn
  have hdisj : ∀ n, (W n).Pairwise Disjoint := by
    rintro n _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hne
    rw [disjoint_toRegularOpen_iff]
    intro hcompat
    exact hne (congrArg (fun z ↦ toRegularOpen (s n z)) (hsingle_eq hcompat))
  have hg_val : ∀ n (x : X), g n ⟨toRegularOpen (s n x), ⟨x, rfl⟩⟩ = x := by
    intro n x
    have heq : toRegularOpen (s n (g n ⟨toRegularOpen (s n x), ⟨x, rfl⟩⟩)) =
        toRegularOpen (s n x) :=
      Classical.choose_spec (⟨x, rfl⟩ : toRegularOpen (s n x) ∈ W n)
    have hcompat : Compat (s n (g n ⟨toRegularOpen (s n x), ⟨x, rfl⟩⟩)) (s n x) := by
      by_contra hnc
      have hd : Disjoint (toRegularOpen (s n (g n ⟨toRegularOpen (s n x), ⟨x, rfl⟩⟩)))
          (toRegularOpen (s n x)) := disjoint_toRegularOpen_iff.mpr hnc
      rw [heq] at hd
      exact toRegularOpen_ne_bot (s n x) (disjoint_self.mp hd)
    exact hsingle_eq hcompat
  refine ⟨W, g, hdisj, fun x ↦ ?_⟩
  rw [← biSup_toRegularOpen_eq_top_of_isDense (isDense_levyRangeSet x)]
  refine iSup₂_le fun p hp ↦ ?_
  obtain ⟨n, hn, hfn⟩ := mem_levyRangeSet_iff.mp hp
  have hp_le : p ≤ s n x :=
    (AddPoset.le_single_iff Cardinal.one_lt_aleph0).mpr ⟨hn, hfn⟩
  refine (toRegularOpen.monotone hp_le).trans ?_
  exact le_iSup_of_le n
    (le_iSup₂_of_le ⟨toRegularOpen (s n x), ⟨x, rfl⟩⟩ (hg_val n x) le_rfl)

/-- In `RegularOpenAlgebra CollapseOmegaOne`, the constant-`⊤` Boolean subset of `ω₁` is
Boolean-countable because `Col(ω, ω₁)` forces `ω₁` to be countable. -/
theorem isBooleanCountable_const_top_collapseOmegaOne :
    IsBooleanCountable (fun _ : Set.Iio (Ordinal.omega 1 : Ordinal.{u}) ↦
      (⊤ : RegularOpenAlgebra CollapseOmegaOne.{u})) :=
  isBooleanCountable_const_top_levyCollapse (Set.Iio (Ordinal.omega 1 : Ordinal.{u}))

/-- `collapseTotalCoverClub` is a Boolean club on `[ω₁]^{≤ ℵ₀}` in
`RegularOpenAlgebra CollapseOmegaOne`. -/
theorem isBooleanClub_collapseTotalCoverClub :
    IsBooleanClub (collapseTotalCoverClub.{u}) := by
  refine ⟨fun μ ν ↦ ?_, fun μ _ ↦ ?_, fun μ _ ↦ ?_⟩
  · refine le_iInf fun α ↦ ?_
    have h1 : bvSetEq μ ν ⊓ (⨅ β, μ β) ≤ (μ α ⇨ ν α) ⊓ μ α := by
      refine inf_le_inf ?_ (iInf_le μ α)
      exact inf_le_left.trans (iInf_le (fun β ↦ μ β ⇨ ν β) α)
    exact h1.trans (le_himp_iff.mp le_rfl)
  · refine inf_le_right.trans ((iInf_le (fun n ↦ collapseTotalCoverClub (μ n)) 0).trans ?_)
    exact iInf_mono fun α ↦ le_iSup (fun n ↦ μ n α) 0
  · exact ⟨fun _ ↦ ⊤, isBooleanCountable_const_top_collapseOmegaOne,
      bvSub_eq_top_iff.mpr fun _ ↦ le_top, iInf_top⟩

/-- Every ground countable subset `a ∈ [ω₁]^{≤ ℵ₀}` misses some countable ordinal `α < ω₁` and
hence has truth value `⊥` in `collapseTotalCoverClub`. -/
theorem collapseTotalCoverClub_bvCheckSet_eq_bot
    (a : Set.CountableSubset (Set.Iio (Ordinal.omega 1 : Ordinal.{u}))) :
    collapseTotalCoverClub (bvCheckSet (RegularOpenAlgebra CollapseOmegaOne.{u}) (a : Set _)) =
      ⊥ := by
  obtain ⟨δ, hδ⟩ := PaperLib.Set.CountableSubset.isClub_range_ordIio.isCofinal a
  obtain ⟨α, rfl⟩ := hδ.1
  have hnotMem : α ∉ (a : Set (Set.Iio (Ordinal.omega 1 : Ordinal.{u}))) := fun hα ↦
    lt_irrefl α (hδ.2 hα)
  refine le_bot_iff.mp ?_
  calc
    collapseTotalCoverClub (bvCheckSet (RegularOpenAlgebra CollapseOmegaOne.{u}) (a : Set _))
        ≤ bvCheckSet (RegularOpenAlgebra CollapseOmegaOne.{u}) (a : Set _) α := iInf_le _ α
    _ = ⊥ := bvCheckSet_of_notMem hnotMem

/-- **Explicit stationary destruction by `Col(ω, ω₁)`**: for any stationary subset
`𝒮 ⊆ [ω₁]^{≤ ℵ₀}`, `𝒮` is nonempty, every `a ∈ 𝒮` evaluates to `⊥` under the Boolean club
`collapseTotalCoverClub`, and no condition of `CollapseOmegaOne` forces any `a ∈ 𝒮` into
`collapseTotalCoverClub`. -/
theorem collapseOmegaOne_destroys_stationary_countableSubset
    (𝒮 : Set (Set.CountableSubset (Set.Iio (Ordinal.omega 1 : Ordinal.{u}))))
    (h𝒮 : Set.CountableSubset.IsStationary 𝒮) :
    (∃ a ∈ 𝒮, collapseTotalCoverClub
        (bvCheckSet (RegularOpenAlgebra CollapseOmegaOne.{u}) (a : Set _)) = ⊥) ∧
      (∀ a ∈ 𝒮, collapseTotalCoverClub
        (bvCheckSet (RegularOpenAlgebra CollapseOmegaOne.{u}) (a : Set _)) = ⊥) ∧
      ∀ p : CollapseOmegaOne.{u}, ¬ ∃ q ≤ p, ∃ a ∈ 𝒮,
        toRegularOpen q ≤ collapseTotalCoverClub
          (bvCheckSet (RegularOpenAlgebra CollapseOmegaOne.{u}) (a : Set _)) := by
  obtain ⟨a₀, ha₀⟩ := h𝒮.nonempty
  refine ⟨⟨a₀, ha₀, collapseTotalCoverClub_bvCheckSet_eq_bot a₀⟩,
    fun a _ ↦ collapseTotalCoverClub_bvCheckSet_eq_bot a, ?_⟩
  rintro p ⟨q, _, a, _, hle⟩
  rw [collapseTotalCoverClub_bvCheckSet_eq_bot a] at hle
  exact toRegularOpen_ne_bot q (le_bot_iff.mp hle)

private lemma nonempty_Iio_omegaOne :
    Nonempty (Set.Iio (Ordinal.omega 1 : Ordinal.{u})) := by
  have hlim : Order.IsSuccLimit (Ordinal.omega 1 : Ordinal.{u}) :=
    (Cardinal.ord_aleph 1) ▸ Cardinal.isSuccLimit_ord (Cardinal.aleph0_le_aleph 1)
  exact ⟨⟨0, hlim.bot_lt⟩⟩

/-- **Non-properness of `Col(ω, ω₁)`**: `CollapseOmegaOne` is nontrivial and not proper,
witnessed explicitly by its destruction of the stationary club `Set.range ordIio` in
`[ω₁]^{≤ ℵ₀}`. -/
theorem nontrivial_and_not_isProperPoset_collapseOmegaOne :
    Nontrivial CollapseOmegaOne.{u} ∧ ¬ IsProperPoset CollapseOmegaOne.{u} := by
  have : Nonempty (Set.Iio (Ordinal.omega 1 : Ordinal.{u})) := nonempty_Iio_omegaOne
  refine ⟨inferInstance, fun hProp ↦ ?_⟩
  have hpres := isProper_iff_preserves_stationary.mp hProp
    (Set.Iio (Ordinal.omega 1 : Ordinal.{u}))
    (Set.range PaperLib.Set.CountableSubset.ordIio)
    PaperLib.Set.CountableSubset.isClub_range_ordIio.isStationary
    collapseTotalCoverClub
    isBooleanClub_collapseTotalCoverClub
    (⊤ : CollapseOmegaOne.{u})
  have hdest := (collapseOmegaOne_destroys_stationary_countableSubset
    (Set.range PaperLib.Set.CountableSubset.ordIio)
    PaperLib.Set.CountableSubset.isClub_range_ordIio.isStationary).2.2
    (⊤ : CollapseOmegaOne.{u})
  exact hdest hpres

end CollapseOmegaOne

end PaperLib.Forcing
