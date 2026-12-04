module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.Multiset.Bind
public import Mathlib.Data.Nat.PrimeFin

/-!
# Cofinite Satake Agreement, Cross-Degree Rank Rigidity, and Strong Multiplicity One

Place-indexed cofinite agreement (`AgreeCofinitely`), unramified place selection and constant
rigidity over infinite place types, abstract Satake parameter families (`SatakeFamily`) and
effective isobaric Satake multisets (`isobaricSatake`), automatic cross-degree rank equality under
cofinite Satake agreement (`isobaricTotalDegree_eq_of_agreeCofinitely`), multiplicative bilinearity
and cofinite matching of local multiset Rankin–Selberg inverse Euler factors
(`multisetRankinDenom`), Jacquet–Shalika Isobaric Uniqueness and Strong Multiplicity One from
cofinite pole-order extraction (`agreeCofinitely_isobaricSatake_iff_eq`,
`agreeCofinitely_localSatake_iff_eq`), three concrete arithmetic `SatakeFamily` realizations over
`ℕ` and `Nat.Primes`, and a finite-place counterexample on `Fin 3` establishing sharpness of
`[Infinite Place]`.

## Main declarations

- `Automorphic.CofiniteSatakeRigidity.AgreeCofinitely`,
  `Automorphic.CofiniteSatakeRigidity.agreeCofinitelySetoid`,
  `Automorphic.CofiniteSatakeRigidity.agreeCofinitely_iff_exists_finset`,
  `Automorphic.CofiniteSatakeRigidity.eq_of_agreeCofinitely_of_eq_outside`
- `Automorphic.CofiniteSatakeRigidity.SatakeFamily`,
  `Automorphic.CofiniteSatakeRigidity.isobaricBadLocus`,
  `Automorphic.CofiniteSatakeRigidity.isobaricSatake`,
  `Automorphic.CofiniteSatakeRigidity.isobaricTotalDegree`,
  `Automorphic.CofiniteSatakeRigidity.isobaricDual`,
  `Automorphic.CofiniteSatakeRigidity.isobaricTotalDegree_eq_of_agreeCofinitely`
- `Automorphic.CofiniteSatakeRigidity.multisetRankinDenom`,
  `Automorphic.CofiniteSatakeRigidity.isobaricRankinFamily`,
  `Automorphic.CofiniteSatakeRigidity.multisetRankinDenom_isobaricSatake_left`,
  `Automorphic.CofiniteSatakeRigidity.exists_finset_multisetRankinDenom_eq_of_agreeCofinitely`,
  `Automorphic.CofiniteSatakeRigidity.agreeCofinitely_isobaricSatake_iff_eq`,
  `Automorphic.CofiniteSatakeRigidity.agreeCofinitely_localSatake_iff_eq`
- `Automorphic.CofiniteSatakeRigidity.quadCharSatakeFamily`,
  `Automorphic.CofiniteSatakeRigidity.quadCharPoleOrderOutside`,
  `Automorphic.CofiniteSatakeRigidity.quadChar_agreeCofinitely_isobaricSatake_iff_eq`,
  `Automorphic.CofiniteSatakeRigidity.multiRankPrimeSatakeFamily`,
  `Automorphic.CofiniteSatakeRigidity.ramifiedConductorSatakeFamily`,
  `Automorphic.CofiniteSatakeRigidity.finitePlaceSatakeFamily`,
  `Automorphic.CofiniteSatakeRigidity.finitePlace_counterexample_cross_degree`
-/

@[expose] public section

open scoped BigOperators

namespace Automorphic.CofiniteSatakeRigidity

/-! ### 1. Cofinite Agreement of Place Assignments and Infinite-Place Rigidity -/

section CofiniteAgreement

/-- Two place-indexed assignments `f, g : Place → α` agree cofinitely if `{v | f v ≠ g v}` is
finite. -/
def AgreeCofinitely {Place α : Type*} (f g : Place → α) : Prop :=
  {v : Place | f v ≠ g v}.Finite
/-- Definitional unfolding of `AgreeCofinitely`. -/
theorem agreeCofinitely_def {Place α : Type*} (f g : Place → α) :
    AgreeCofinitely f g = {v : Place | f v ≠ g v}.Finite := rfl
/-- Characterization of `AgreeCofinitely` via finiteness of `{v | f v ≠ g v}`. -/
theorem agreeCofinitely_iff {Place α : Type*} {f g : Place → α} :
    AgreeCofinitely f g ↔ {v : Place | f v ≠ g v}.Finite := Iff.rfl
/-- Reflexivity of `AgreeCofinitely`: any assignment agrees cofinitely with itself. -/
@[scoped simp] theorem AgreeCofinitely.refl {Place α : Type*} (f : Place → α) :
    AgreeCofinitely f f := Set.finite_empty.subset fun _ hv => hv rfl
/-- Pointwise equal functions agree cofinitely. -/
theorem AgreeCofinitely.of_eq {Place α : Type*} {f g : Place → α} (h : f = g) :
    AgreeCofinitely f g := h ▸ AgreeCofinitely.refl f
/-- Functions satisfying `∀ v, f v = g v` agree cofinitely. -/
theorem AgreeCofinitely.of_forall_eq {Place α : Type*} {f g : Place → α}
    (h : ∀ v : Place, f v = g v) : AgreeCofinitely f g := AgreeCofinitely.of_eq (funext h)
/-- Symmetry of `AgreeCofinitely`. -/
theorem AgreeCofinitely.symm {Place α : Type*} {f g : Place → α}
    (h : AgreeCofinitely f g) : AgreeCofinitely g f := h.subset fun _ hv => Ne.symm hv
/-- Symmetric `Iff` form of `AgreeCofinitely`. -/
theorem agreeCofinitely_comm {Place α : Type*} {f g : Place → α} :
    AgreeCofinitely f g ↔ AgreeCofinitely g f := ⟨AgreeCofinitely.symm, AgreeCofinitely.symm⟩
/-- Transitivity of `AgreeCofinitely` via inclusion into the union of disagreement loci. -/
theorem AgreeCofinitely.trans {Place α : Type*} {f g k : Place → α}
    (hfg : AgreeCofinitely f g) (hgk : AgreeCofinitely g k) : AgreeCofinitely f k := by
  refine (hfg.union hgk).subset fun v hv => ?_
  by_cases hfv : f v = g v
  · exact Or.inr fun hgv => hv (hfv.trans hgv)
  · exact Or.inl hfv
/-- `AgreeCofinitely` is an equivalence relation on `Place → α`. -/
theorem equivalence_agreeCofinitely (Place α : Type*) : Equivalence (@AgreeCofinitely Place α) :=
  ⟨AgreeCofinitely.refl, AgreeCofinitely.symm, AgreeCofinitely.trans⟩
/-- The `Setoid` on `Place → α` induced by cofinite agreement. -/
def agreeCofinitelySetoid (Place α : Type*) : Setoid (Place → α) where
  r := AgreeCofinitely
  iseqv := equivalence_agreeCofinitely Place α
/-- Left congruence of `AgreeCofinitely` along cofinite agreement. -/
theorem AgreeCofinitely.congr_left {Place α : Type*} {f₁ f₂ g : Place → α}
    (hf : AgreeCofinitely f₁ f₂) : AgreeCofinitely f₁ g ↔ AgreeCofinitely f₂ g :=
  ⟨fun h => hf.symm.trans h, fun h => hf.trans h⟩
/-- Right congruence of `AgreeCofinitely` along cofinite agreement. -/
theorem AgreeCofinitely.congr_right {Place α : Type*} {f g₁ g₂ : Place → α}
    (hg : AgreeCofinitely g₁ g₂) : AgreeCofinitely f g₁ ↔ AgreeCofinitely f g₂ :=
  ⟨fun h => h.trans hg, fun h => h.trans hg.symm⟩
/-- Extracting an explicit `Finset Place` outside which `f` and `g` coincide pointwise. -/
theorem AgreeCofinitely.exists_finset_eq {Place α : Type*} {f g : Place → α}
    (h : AgreeCofinitely f g) : ∃ S : Finset Place, ∀ v : Place, v ∉ S → f v = g v := by
  refine ⟨h.toFinset, fun v hv => ?_⟩
  by_contra hne
  exact hv (h.mem_toFinset.mpr hne)
/-- Pointwise agreement outside a finite `Finset Place` implies `AgreeCofinitely`. -/
theorem AgreeCofinitely.of_eq_outside_finset {Place α : Type*} {f g : Place → α}
    (S : Finset Place) (hS : ∀ v : Place, v ∉ S → f v = g v) : AgreeCofinitely f g := by
  refine S.finite_toSet.subset fun v hv => ?_
  by_contra hvS
  exact hv (hS v hvS)
/-- Finite-witness equivalence: `AgreeCofinitely f g` holds iff `f` and `g` agree outside some
`S : Finset Place`. -/
theorem agreeCofinitely_iff_exists_finset {Place α : Type*} {f g : Place → α} :
    AgreeCofinitely f g ↔ ∃ S : Finset Place, ∀ v : Place, v ∉ S → f v = g v :=
  ⟨AgreeCofinitely.exists_finset_eq, fun ⟨S, hS⟩ => AgreeCofinitely.of_eq_outside_finset S hS⟩
/-- Combining a given finite bad set `S₀` with a cofinite-agreement witness into a single
`Finset Place` containing `S₀`. -/
theorem exists_common_finset_of_agreeCofinitely {Place α : Type*}
    {f g : Place → α} (h : AgreeCofinitely f g) (S₀ : Finset Place) :
    ∃ S : Finset Place, S₀ ⊆ S ∧ ∀ v : Place, v ∉ S → f v = g v := by
  classical
  obtain ⟨S₁, hS₁⟩ := h.exists_finset_eq
  exact ⟨S₀ ∪ S₁, Finset.subset_union_left,
    fun v hv => hS₁ v fun hv₁ => hv (Finset.mem_union_right S₀ hv₁)⟩
/-- Place-indexed unary operations preserve `AgreeCofinitely`. -/
theorem AgreeCofinitely.compPlace {Place α β : Type*} (H : Place → α → β)
    {f g : Place → α} (hfg : AgreeCofinitely f g) :
    AgreeCofinitely (fun v => H v (f v)) (fun v => H v (g v)) :=
  hfg.subset fun v hv heq => hv (congrArg (H v) heq)
/-- Postcomposition `h ∘ f` preserves `AgreeCofinitely`. -/
theorem AgreeCofinitely.comp {Place α β : Type*} (h : α → β) {f g : Place → α}
    (hfg : AgreeCofinitely f g) : AgreeCofinitely (h ∘ f) (h ∘ g) :=
  hfg.compPlace fun _ x => h x
/-- Binary pointwise operations preserve `AgreeCofinitely`. -/
theorem AgreeCofinitely.map₂ {Place α β γ : Type*} (op : α → β → γ)
    {f₁ g₁ : Place → α} {f₂ g₂ : Place → β}
    (h₁ : AgreeCofinitely f₁ g₁) (h₂ : AgreeCofinitely f₂ g₂) :
    AgreeCofinitely (fun v => op (f₁ v) (f₂ v)) (fun v => op (g₁ v) (g₂ v)) := by
  refine (h₁.union h₂).subset fun v hv => ?_
  by_cases hv₁ : f₁ v = g₁ v
  · exact Or.inr fun hv₂ => hv (congr_arg₂ op hv₁ hv₂)
  · exact Or.inl hv₁
/-- Pointwise addition preserves `AgreeCofinitely`. -/
theorem AgreeCofinitely.add {Place α : Type*} [Add α] {f₁ g₁ f₂ g₂ : Place → α}
    (h₁ : AgreeCofinitely f₁ g₁) (h₂ : AgreeCofinitely f₂ g₂) :
    AgreeCofinitely (fun v => f₁ v + f₂ v) (fun v => g₁ v + g₂ v) :=
  AgreeCofinitely.map₂ (· + ·) h₁ h₂
/-- Pointwise multiplication preserves `AgreeCofinitely`. -/
theorem AgreeCofinitely.mul {Place α : Type*} [Mul α] {f₁ g₁ f₂ g₂ : Place → α}
    (h₁ : AgreeCofinitely f₁ g₁) (h₂ : AgreeCofinitely f₂ g₂) :
    AgreeCofinitely (fun v => f₁ v * f₂ v) (fun v => g₁ v * g₂ v) :=
  AgreeCofinitely.map₂ (· * ·) h₁ h₂
/-- Pointwise `ℕ`-scalar multiplication preserves `AgreeCofinitely`. -/
theorem AgreeCofinitely.nsmul {Place α : Type*} [AddMonoid α] (m : ℕ) {f g : Place → α}
    (hfg : AgreeCofinitely f g) : AgreeCofinitely (fun v => m • f v) (fun v => m • g v) :=
  hfg.comp fun x => m • x
/-- Finite sums over a `Finset` preserve `AgreeCofinitely`. -/
theorem AgreeCofinitely.finset_sum {Place ι α : Type*} [AddCommMonoid α] (s : Finset ι)
    {f g : ι → Place → α} (h : ∀ i ∈ s, AgreeCofinitely (f i) (g i)) :
    AgreeCofinitely (fun v => ∑ i ∈ s, f i v) (fun v => ∑ i ∈ s, g i v) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact AgreeCofinitely.refl _
  | @insert a s ha ih =>
    simpa only [Finset.sum_insert ha] using (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
/-- Finite products over a `Finset` preserve `AgreeCofinitely`. -/
theorem AgreeCofinitely.finset_prod {Place ι α : Type*} [CommMonoid α] (s : Finset ι)
    {f g : ι → Place → α} (h : ∀ i ∈ s, AgreeCofinitely (f i) (g i)) :
    AgreeCofinitely (fun v => ∏ i ∈ s, f i v) (fun v => ∏ i ∈ s, g i v) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact AgreeCofinitely.refl _
  | @insert a s ha ih =>
    simpa only [Finset.prod_insert ha] using (h a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
/-- Over `[Infinite Place]`, every `S : Finset Place` misses at least one place `v ∉ S`. -/
theorem exists_notMem_of_infinite {Place : Type*} [Infinite Place] (S : Finset Place) :
    ∃ v : Place, v ∉ S := Infinite.exists_notMem_finset S
/-- Over `[Infinite Place]`, the complement `{v | v ∉ S}` of any `Finset Place` is infinite. -/
theorem infinite_compl_finset {Place : Type*} [Infinite Place] (S : Finset Place) :
    {v : Place | v ∉ S}.Infinite := by
  refine (Set.infinite_univ.sdiff S.finite_toSet).mono ?_
  intro v hv
  exact hv.2
/-- Over `[Infinite Place]`, if `AgreeCofinitely f g`, then for every `S : Finset Place` there
exists an unramified place `v ∉ S` at which `f v = g v`. -/
theorem exists_good_place_of_agreeCofinitely {Place α : Type*} [Infinite Place]
    {f g : Place → α} (hfg : AgreeCofinitely f g) (S : Finset Place) :
    ∃ v : Place, v ∉ S ∧ f v = g v := by
  obtain ⟨v, _, hv_not⟩ := (Set.infinite_univ.sdiff (S.finite_toSet.union hfg)).nonempty
  refine ⟨v, fun hvS => hv_not (Or.inl hvS), ?_⟩
  by_contra hne
  exact hv_not (Or.inr hne)
/-- Over `[Infinite Place]`, if `AgreeCofinitely f g`, then for any `S₁, S₂ : Finset Place` there
exists `v` outside both `S₁` and `S₂` with `f v = g v`. -/
theorem exists_good_place_outside_pair {Place α : Type*} [Infinite Place]
    {f g : Place → α} (hfg : AgreeCofinitely f g) (S₁ S₂ : Finset Place) :
    ∃ v : Place, v ∉ S₁ ∧ v ∉ S₂ ∧ f v = g v := by
  have hfin := (S₁.finite_toSet.union S₂.finite_toSet).union hfg
  obtain ⟨v, _, hv_not⟩ := (Set.infinite_univ.sdiff hfin).nonempty
  refine ⟨v, fun h₁ => hv_not (Or.inl (Or.inl h₁)), fun h₂ => hv_not (Or.inl (Or.inr h₂)), ?_⟩
  by_contra hne
  exact hv_not (Or.inr hne)
/-- Over `[Infinite Place]`, cofinite agreement implies that `{v | f v = g v}` is `Set.Infinite`. -/
theorem infinite_setOf_eq_of_agreeCofinitely {Place α : Type*} [Infinite Place]
    {f g : Place → α} (hfg : AgreeCofinitely f g) : {v : Place | f v = g v}.Infinite := by
  refine (Set.infinite_univ.sdiff hfg).mono ?_
  intro v hv
  change f v = g v
  by_contra hne
  exact hv.2 hne
/-- Constant-outside-finite-set rigidity over `[Infinite Place]`: if `f` equals `d₁` outside `S₁`,
`g` equals `d₂` outside `S₂`, and `AgreeCofinitely f g`, then `d₁ = d₂`. -/
theorem eq_of_agreeCofinitely_of_eq_outside {Place α : Type*} [Infinite Place]
    {f g : Place → α} {d₁ d₂ : α} (S₁ S₂ : Finset Place)
    (hf : ∀ v : Place, v ∉ S₁ → f v = d₁) (hg : ∀ v : Place, v ∉ S₂ → g v = d₂)
    (hfg : AgreeCofinitely f g) : d₁ = d₂ := by
  obtain ⟨v, hv₁, hv₂, heq⟩ := exists_good_place_outside_pair hfg S₁ S₂
  exact (hf v hv₁).symm.trans (heq.trans (hg v hv₂))
/-- Over `[Infinite Place]`, constant assignments agree cofinitely iff their values coincide. -/
@[scoped simp] theorem agreeCofinitely_const_iff_eq {Place α : Type*} [Infinite Place]
    {d₁ d₂ : α} : AgreeCofinitely (fun _ : Place => d₁) (fun _ : Place => d₂) ↔ d₁ = d₂ :=
  ⟨eq_of_agreeCofinitely_of_eq_outside ∅ ∅ (fun _ _ => rfl) (fun _ _ => rfl),
    fun h => h ▸ AgreeCofinitely.refl _⟩
/-- Distinct constants never agree cofinitely over `[Infinite Place]`. -/
theorem not_agreeCofinitely_const_of_ne {Place α : Type*} [Infinite Place] {d₁ d₂ : α}
    (hne : d₁ ≠ d₂) : ¬ AgreeCofinitely (fun _ : Place => d₁) (fun _ : Place => d₂) := by
  rwa [agreeCofinitely_const_iff_eq]
/-- On a finite place type `[Finite Place]`, every pair of assignments agrees cofinitely. -/
theorem agreeCofinitely_of_finite {Place α : Type*} [Finite Place] (f g : Place → α) :
    AgreeCofinitely f g := Set.toFinite _

end CofiniteAgreement

/-! ### 2. Satake Families, Effective Isobaric Multisets, and Cross-Degree Rank Rigidity -/

section SatakeFamilyAndIsobaric

/-- A family of constituent representations indexed by `ι` over places `Place`, assigning to each
constituent `π : ι` a positive Euler degree `degreeOf π`, a contragredient involution `dualOf π`,
a finite ramified locus `badLocus π`, and local Satake multisets `localSatake π v : Multiset ℂ`
satisfying unramified cardinality, non-vanishing, and complex-conjugate duality laws. -/
structure SatakeFamily (Place ι : Type*) [DecidableEq Place] [DecidableEq ι] where
  /-- Rank / Euler degree `n ≥ 1` of each constituent `π : ι`. -/
  degreeOf : ι → ℕ
  /-- Positivity `0 < degreeOf π` of every constituent rank. -/
  degreeOf_pos : ∀ π : ι, 0 < degreeOf π
  /-- Contragredient involution `π ↦ π^∨` on constituent indices. -/
  dualOf : ι → ι
  /-- Involutivity `dualOf (dualOf π) = π` of the contragredient map. -/
  dualOf_involutive : Function.Involutive dualOf
  /-- Finite set of ramified places `badLocus π` of each constituent `π : ι`. -/
  badLocus : ι → Finset Place
  /-- Local Satake parameter multiset `localSatake π v` in `ℂ` at place `v`. -/
  localSatake : ι → Place → Multiset ℂ
  /-- At every unramified place `v ∉ badLocus π`, `localSatake π v` has cardinality `degreeOf π`. -/
  card_localSatake : ∀ (π : ι) (v : Place), v ∉ badLocus π → (localSatake π v).card = degreeOf π
  /-- At every unramified place `v ∉ badLocus π`, all Satake parameters are nonzero. -/
  zero_not_mem_localSatake : ∀ (π : ι) (v : Place), v ∉ badLocus π → (0 : ℂ) ∉ localSatake π v
  /-- At every unramified place `v ∉ badLocus π`, the contragredient Satake multiset is obtained by
  elementwise complex conjugation. -/
  dual_localSatake :
    ∀ (π : ι) (v : Place), v ∉ badLocus π →
      localSatake (dualOf π) v = (localSatake π v).map (starRingEnd ℂ)
  /-- A constituent and its contragredient have the same finite ramified locus. -/
  badLocus_dual : ∀ π : ι, badLocus (dualOf π) = badLocus π

variable {Place ι : Type*} [DecidableEq Place] [DecidableEq ι]

/-- Applying `dualOf` twice returns the original constituent. -/
@[scoped simp] theorem SatakeFamily.dualOf_dualOf (F : SatakeFamily Place ι) (π : ι) :
    F.dualOf (F.dualOf π) = π := F.dualOf_involutive π
/-- `F.dualOf` is injective. -/
theorem SatakeFamily.dualOf_injective (F : SatakeFamily Place ι) : Function.Injective F.dualOf :=
  F.dualOf_involutive.injective
/-- `F.dualOf` is surjective. -/
theorem SatakeFamily.dualOf_surjective (F : SatakeFamily Place ι) : Function.Surjective F.dualOf :=
  F.dualOf_involutive.surjective
/-- `F.dualOf` is bijective. -/
theorem SatakeFamily.dualOf_bijective (F : SatakeFamily Place ι) : Function.Bijective F.dualOf :=
  F.dualOf_involutive.bijective
/-- Equality after `F.dualOf` is equivalent to equality of constituents. -/
@[scoped simp] theorem SatakeFamily.dualOf_eq_iff (F : SatakeFamily Place ι) {π₁ π₂ : ι} :
    F.dualOf π₁ = F.dualOf π₂ ↔ π₁ = π₂ := F.dualOf_injective.eq_iff
/-- Every constituent degree is nonzero. -/
theorem SatakeFamily.degreeOf_ne_zero (F : SatakeFamily Place ι) (π : ι) : F.degreeOf π ≠ 0 :=
  (F.degreeOf_pos π).ne'
/-- At every unramified place `v ∉ F.badLocus π`, `F.localSatake π v` is nonempty (`≠ 0`). -/
theorem SatakeFamily.localSatake_ne_zero (F : SatakeFamily Place ι) (π : ι) (v : Place)
    (hv : v ∉ F.badLocus π) : F.localSatake π v ≠ 0 := by
  intro hzero
  have hcard := F.card_localSatake π v hv
  rw [hzero, Multiset.card_zero] at hcard
  exact F.degreeOf_ne_zero π hcard.symm
/-- At every unramified place `v ∉ F.badLocus π`, `(F.localSatake π v).prod` is nonzero. -/
theorem SatakeFamily.prod_localSatake_ne_zero (F : SatakeFamily Place ι) (π : ι) (v : Place)
    (hv : v ∉ F.badLocus π) : (F.localSatake π v).prod ≠ 0 :=
  fun hprod => F.zero_not_mem_localSatake π v hv (Multiset.prod_eq_zero_iff.mp hprod)
/-- Conjugating `F.localSatake (F.dualOf π) v` at an unramified place recovers
`F.localSatake π v`. -/
theorem SatakeFamily.map_conj_localSatake_dual (F : SatakeFamily Place ι) (π : ι) (v : Place)
    (hv : v ∉ F.badLocus π) :
    (F.localSatake (F.dualOf π) v).map (starRingEnd ℂ) = F.localSatake π v := by
  rw [F.dual_localSatake π v hv, Multiset.map_map]
  have hid : ((starRingEnd ℂ : ℂ → ℂ) ∘ (starRingEnd ℂ : ℂ → ℂ)) = id :=
    funext fun z => RCLike.conj_conj z
  rw [hid, Multiset.map_id]
/-- Over `[Infinite Place]`, every constituent and its contragredient automatically have equal
degree `F.degreeOf (F.dualOf π) = F.degreeOf π`. -/
@[scoped simp] theorem SatakeFamily.degreeOf_dual [Infinite Place] (F : SatakeFamily Place ι)
    (π : ι) : F.degreeOf (F.dualOf π) = F.degreeOf π := by
  obtain ⟨v, hv⟩ := exists_notMem_of_infinite (F.badLocus π)
  have hv_dual : v ∉ F.badLocus (F.dualOf π) := by rwa [F.badLocus_dual]
  rw [← F.card_localSatake (F.dualOf π) v hv_dual, F.dual_localSatake π v hv, Multiset.card_map,
    F.card_localSatake π v hv]
/-- Combined ramified locus `⋃_{π ∈ P.support} F.badLocus π` of an isobaric sum `P : ι →₀ ℕ`. -/
def isobaricBadLocus (F : SatakeFamily Place ι) (P : ι →₀ ℕ) : Finset Place :=
  P.support.biUnion F.badLocus
/-- Definitional unfolding of `isobaricBadLocus`. -/
theorem isobaricBadLocus_def (F : SatakeFamily Place ι) (P : ι →₀ ℕ) :
    isobaricBadLocus F P = P.support.biUnion F.badLocus := rfl
/-- Membership characterization for `isobaricBadLocus`. -/
@[scoped simp] theorem mem_isobaricBadLocus_iff (F : SatakeFamily Place ι) (P : ι →₀ ℕ)
    (v : Place) : v ∈ isobaricBadLocus F P ↔ ∃ π ∈ P.support, v ∈ F.badLocus π :=
  Finset.mem_biUnion
/-- If `v ∉ isobaricBadLocus F P`, then `v ∉ F.badLocus π` for every `π ∈ P.support`. -/
theorem notMem_badLocus_of_notMem_isobaricBadLocus {F : SatakeFamily Place ι} {P : ι →₀ ℕ}
    {v : Place} (hv : v ∉ isobaricBadLocus F P) {π : ι} (hπ : π ∈ P.support) :
    v ∉ F.badLocus π := fun hvπ => hv (Finset.mem_biUnion.mpr ⟨π, hπ, hvπ⟩)
/-- For every active constituent `π ∈ P.support`, `F.badLocus π ⊆ isobaricBadLocus F P`. -/
theorem badLocus_subset_isobaricBadLocus (F : SatakeFamily Place ι) (P : ι →₀ ℕ) {π : ι}
    (hπ : π ∈ P.support) : F.badLocus π ⊆ isobaricBadLocus F P :=
  Finset.subset_biUnion_of_mem F.badLocus hπ
/-- The empty isobaric sum `0` has empty ramified locus. -/
@[scoped simp] theorem isobaricBadLocus_zero (F : SatakeFamily Place ι) :
    isobaricBadLocus F 0 = ∅ := by simp [isobaricBadLocus]
/-- For `m ≠ 0`, the ramified locus of `Finsupp.single π m` is `F.badLocus π`. -/
theorem isobaricBadLocus_single_of_ne_zero (F : SatakeFamily Place ι) (π : ι) {m : ℕ}
    (hm : m ≠ 0) : isobaricBadLocus F (Finsupp.single π m) = F.badLocus π := by
  have hsup : (Finsupp.single π m).support = {π} := by
    ext x
    simp [hm, eq_comm]
  rw [isobaricBadLocus, hsup, Finset.singleton_biUnion]
/-- The ramified locus of `Finsupp.single π 1` equals `F.badLocus π`. -/
@[scoped simp] theorem isobaricBadLocus_single_one (F : SatakeFamily Place ι) (π : ι) :
    isobaricBadLocus F (Finsupp.single π 1) = F.badLocus π :=
  isobaricBadLocus_single_of_ne_zero F π one_ne_zero
/-- The ramified locus of `P₁ + P₂` lies in `isobaricBadLocus F P₁ ∪ isobaricBadLocus F P₂`. -/
theorem isobaricBadLocus_add_subset (F : SatakeFamily Place ι) (P₁ P₂ : ι →₀ ℕ) :
    isobaricBadLocus F (P₁ + P₂) ⊆ isobaricBadLocus F P₁ ∪ isobaricBadLocus F P₂ := by
  intro v hv
  rcases Finset.mem_biUnion.mp hv with ⟨π, hπ, hvπ⟩
  rcases Finset.mem_union.mp (Finsupp.support_add hπ) with h₁ | h₂
  · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨π, h₁, hvπ⟩)
  · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨π, h₂, hvπ⟩)
/-- Local Satake parameter multiset of an effective isobaric sum `P : ι →₀ ℕ` at place `v`,
formed as the multiplicity-weighted multiset sum `∑ π, P(π) • F.localSatake π v`. -/
noncomputable def isobaricSatake (F : SatakeFamily Place ι) (P : ι →₀ ℕ) (v : Place) :
    Multiset ℂ := P.sum fun π m => m • F.localSatake π v
/-- Definitional unfolding of `isobaricSatake`. -/
theorem isobaricSatake_def (F : SatakeFamily Place ι) (P : ι →₀ ℕ) (v : Place) :
    isobaricSatake F P v = P.sum fun π m => m • F.localSatake π v := rfl
/-- Explicit `Finset.sum` expansion of `isobaricSatake` over `P.support`. -/
theorem isobaricSatake_eq_sum_support (F : SatakeFamily Place ι) (P : ι →₀ ℕ) (v : Place) :
    isobaricSatake F P v = ∑ π ∈ P.support, P π • F.localSatake π v := rfl
/-- The empty isobaric sum `0` has empty Satake multiset at every place. -/
@[scoped simp] theorem isobaricSatake_zero (F : SatakeFamily Place ι) (v : Place) :
    isobaricSatake F 0 v = 0 := by simp [isobaricSatake]
/-- Satake multiset of `Finsupp.single π m` at place `v`. -/
@[scoped simp] theorem isobaricSatake_single (F : SatakeFamily Place ι) (π : ι) (m : ℕ)
    (v : Place) : isobaricSatake F (Finsupp.single π m) v = m • F.localSatake π v := by
  simp [isobaricSatake]
/-- Satake multiset of a single constituent `Finsupp.single π 1` equals `F.localSatake π v`. -/
@[scoped simp] theorem isobaricSatake_single_one (F : SatakeFamily Place ι) (π : ι) (v : Place) :
    isobaricSatake F (Finsupp.single π 1) v = F.localSatake π v := by simp [isobaricSatake]
/-- Additivity of `isobaricSatake` with respect to isobaric direct sums `P₁ + P₂`. -/
@[scoped simp] theorem isobaricSatake_add (F : SatakeFamily Place ι) (P₁ P₂ : ι →₀ ℕ) (v : Place) :
    isobaricSatake F (P₁ + P₂) v = isobaricSatake F P₁ v + isobaricSatake F P₂ v :=
  Finsupp.sum_add_index' (fun _ => zero_nsmul _) (fun _ m₁ m₂ => add_nsmul _ m₁ m₂)
/-- Scalar multiplicity compatibility of `isobaricSatake`. -/
@[scoped simp] theorem isobaricSatake_nsmul (F : SatakeFamily Place ι) (k : ℕ) (P : ι →₀ ℕ)
    (v : Place) : isobaricSatake F (k • P) v = k • isobaricSatake F P v := by
  induction k with
  | zero => simp [isobaricSatake_zero]
  | succ k ih => rw [succ_nsmul, isobaricSatake_add, ih, succ_nsmul]
/-- Total Euler rank `∑ π, P(π) * F.degreeOf π` of an effective isobaric sum `P : ι →₀ ℕ`. -/
def isobaricTotalDegree (F : SatakeFamily Place ι) (P : ι →₀ ℕ) : ℕ :=
  P.sum fun π m => m * F.degreeOf π
/-- Definitional unfolding of `isobaricTotalDegree`. -/
theorem isobaricTotalDegree_def (F : SatakeFamily Place ι) (P : ι →₀ ℕ) :
    isobaricTotalDegree F P = P.sum fun π m => m * F.degreeOf π := rfl
/-- Explicit `Finset.sum` expansion of `isobaricTotalDegree` over `P.support`. -/
theorem isobaricTotalDegree_eq_sum_support (F : SatakeFamily Place ι) (P : ι →₀ ℕ) :
    isobaricTotalDegree F P = ∑ π ∈ P.support, P π * F.degreeOf π := rfl
/-- Total degree of the zero isobaric sum is `0`. -/
@[scoped simp] theorem isobaricTotalDegree_zero (F : SatakeFamily Place ι) :
    isobaricTotalDegree F 0 = 0 := by simp [isobaricTotalDegree]
/-- Total degree of `Finsupp.single π m` is `m * F.degreeOf π`. -/
@[scoped simp] theorem isobaricTotalDegree_single (F : SatakeFamily Place ι) (π : ι) (m : ℕ) :
    isobaricTotalDegree F (Finsupp.single π m) = m * F.degreeOf π := by simp [isobaricTotalDegree]
/-- Total degree of a single constituent `Finsupp.single π 1` is `F.degreeOf π`. -/
@[scoped simp] theorem isobaricTotalDegree_single_one (F : SatakeFamily Place ι) (π : ι) :
    isobaricTotalDegree F (Finsupp.single π 1) = F.degreeOf π := by simp [isobaricTotalDegree]
/-- Additivity of `isobaricTotalDegree` on `P₁ + P₂`. -/
@[scoped simp] theorem isobaricTotalDegree_add (F : SatakeFamily Place ι) (P₁ P₂ : ι →₀ ℕ) :
    isobaricTotalDegree F (P₁ + P₂) = isobaricTotalDegree F P₁ + isobaricTotalDegree F P₂ :=
  Finsupp.sum_add_index' (fun _ => Nat.zero_mul _) (fun _ m₁ m₂ => Nat.add_mul m₁ m₂ _)
/-- `ℕ`-scalar compatibility of `isobaricTotalDegree`. -/
@[scoped simp] theorem isobaricTotalDegree_nsmul (F : SatakeFamily Place ι) (k : ℕ)
    (P : ι →₀ ℕ) : isobaricTotalDegree F (k • P) = k * isobaricTotalDegree F P := by
  induction k with
  | zero => simp [isobaricTotalDegree_zero]
  | succ k ih => rw [succ_nsmul, isobaricTotalDegree_add, ih, Nat.succ_mul]
/-- Because every constituent has positive degree, `isobaricTotalDegree F P = 0` iff `P = 0`. -/
@[scoped simp] theorem isobaricTotalDegree_eq_zero_iff (F : SatakeFamily Place ι) (P : ι →₀ ℕ) :
    isobaricTotalDegree F P = 0 ↔ P = 0 := by
  rw [isobaricTotalDegree_eq_sum_support, Finset.sum_eq_zero_iff]
  constructor
  · intro h
    ext π
    by_cases hπ : π ∈ P.support
    · rcases mul_eq_zero.mp (h π hπ) with hm | hd
      · exact hm
      · exact False.elim (F.degreeOf_ne_zero π hd)
    · exact Finsupp.notMem_support_iff.mp hπ
  · rintro rfl π hπ
    simp at hπ
/-- `0 < isobaricTotalDegree F P` iff `P ≠ 0`. -/
theorem isobaricTotalDegree_pos_iff (F : SatakeFamily Place ι) (P : ι →₀ ℕ) :
    0 < isobaricTotalDegree F P ↔ P ≠ 0 := by
  rw [Nat.pos_iff_ne_zero, not_iff_not, isobaricTotalDegree_eq_zero_iff]
/-- At every place `v ∉ isobaricBadLocus F P`, `(isobaricSatake F P v).card` equals
`isobaricTotalDegree F P`. -/
theorem card_isobaricSatake (F : SatakeFamily Place ι) (P : ι →₀ ℕ) (v : Place)
    (hv : v ∉ isobaricBadLocus F P) :
    (isobaricSatake F P v).card = isobaricTotalDegree F P := by
  rw [isobaricSatake_eq_sum_support, isobaricTotalDegree_eq_sum_support, Multiset.card_sum]
  refine Finset.sum_congr rfl fun π hπ => ?_
  rw [Multiset.card_nsmul,
    F.card_localSatake π v (notMem_badLocus_of_notMem_isobaricBadLocus hv hπ)]
/-- At every place `v ∉ isobaricBadLocus F P`, `(0 : ℂ)` is not in `isobaricSatake F P v`. -/
theorem zero_not_mem_isobaricSatake (F : SatakeFamily Place ι) (P : ι →₀ ℕ) (v : Place)
    (hv : v ∉ isobaricBadLocus F P) : (0 : ℂ) ∉ isobaricSatake F P v := by
  rw [isobaricSatake_eq_sum_support, Multiset.mem_sum]
  rintro ⟨π, hπ, hmem⟩
  exact F.zero_not_mem_localSatake π v
    (notMem_badLocus_of_notMem_isobaricBadLocus hv hπ) (Multiset.mem_nsmul.mp hmem).2
/-- At every place `v ∉ isobaricBadLocus F P`, `(isobaricSatake F P v).prod ≠ 0`. -/
theorem prod_isobaricSatake_ne_zero (F : SatakeFamily Place ι) (P : ι →₀ ℕ) (v : Place)
    (hv : v ∉ isobaricBadLocus F P) : (isobaricSatake F P v).prod ≠ 0 :=
  fun hprod => zero_not_mem_isobaricSatake F P v hv (Multiset.prod_eq_zero_iff.mp hprod)
/-- Contragredient of an effective isobaric sum `P : ι →₀ ℕ`, transporting multiplicities along
`F.dualOf`. -/
noncomputable def isobaricDual (F : SatakeFamily Place ι) (P : ι →₀ ℕ) : ι →₀ ℕ :=
  P.mapDomain F.dualOf
/-- Definitional unfolding of `isobaricDual`. -/
theorem isobaricDual_def (F : SatakeFamily Place ι) (P : ι →₀ ℕ) :
    isobaricDual F P = P.mapDomain F.dualOf := rfl
/-- Multiplicity evaluation `isobaricDual F P π = P (F.dualOf π)`. -/
@[scoped simp] theorem isobaricDual_apply (F : SatakeFamily Place ι) (P : ι →₀ ℕ) (π : ι) :
    isobaricDual F P π = P (F.dualOf π) := by
  have hkey : isobaricDual F P (F.dualOf (F.dualOf π)) = P (F.dualOf π) :=
    Finsupp.mapDomain_apply_of_injective F.dualOf_injective P (F.dualOf π)
  simpa only [F.dualOf_dualOf] using hkey
/-- `isobaricDual` maps `0` to `0`. -/
@[scoped simp] theorem isobaricDual_zero (F : SatakeFamily Place ι) :
    isobaricDual F 0 = 0 := by simp [isobaricDual]
/-- `isobaricDual` is additive on effective isobaric sums. -/
@[scoped simp] theorem isobaricDual_add (F : SatakeFamily Place ι) (P₁ P₂ : ι →₀ ℕ) :
    isobaricDual F (P₁ + P₂) = isobaricDual F P₁ + isobaricDual F P₂ := Finsupp.mapDomain_add
/-- `isobaricDual` maps `Finsupp.single π m` to `Finsupp.single (F.dualOf π) m`. -/
@[scoped simp] theorem isobaricDual_single (F : SatakeFamily Place ι) (π : ι) (m : ℕ) :
    isobaricDual F (Finsupp.single π m) = Finsupp.single (F.dualOf π) m := Finsupp.mapDomain_single
/-- `isobaricDual` is an involution on `ι →₀ ℕ`. -/
@[scoped simp] theorem isobaricDual_involutive (F : SatakeFamily Place ι) (P : ι →₀ ℕ) :
    isobaricDual F (isobaricDual F P) = P := by
  ext π
  simp [isobaricDual_apply, F.dualOf_dualOf]
/-- Exact `Finset.map` identity for the support of `isobaricDual F P`. -/
theorem support_isobaricDual_eq_map (F : SatakeFamily Place ι) (P : ι →₀ ℕ) :
    (isobaricDual F P).support = P.support.map ⟨F.dualOf, F.dualOf_injective⟩ :=
  Finsupp.support_mapDomain_embedding ⟨F.dualOf, F.dualOf_injective⟩ P
/-- Support membership characterization for `isobaricDual`. -/
theorem support_isobaricDual (F : SatakeFamily Place ι) (P : ι →₀ ℕ) (π : ι) :
    π ∈ (isobaricDual F P).support ↔ F.dualOf π ∈ P.support := by
  simp [Finsupp.mem_support_iff, isobaricDual_apply]
/-- An isobaric sum and its contragredient have the exact same ramified locus. -/
@[scoped simp] theorem isobaricBadLocus_dual (F : SatakeFamily Place ι) (P : ι →₀ ℕ) :
    isobaricBadLocus F (isobaricDual F P) = isobaricBadLocus F P := by
  ext v
  simp only [mem_isobaricBadLocus_iff, support_isobaricDual]
  exact ⟨fun ⟨π, hπ, hv⟩ => ⟨F.dualOf π, hπ, by rwa [F.badLocus_dual]⟩,
    fun ⟨π, hπ, hv⟩ => ⟨F.dualOf π, by simpa only [F.dualOf_dualOf] using hπ,
      by rwa [F.badLocus_dual]⟩⟩

private theorem multiset_map_finset_sum {α β γ : Type*} (g : β → γ) (s : Finset α)
    (f : α → Multiset β) : (∑ x ∈ s, f x).map g = ∑ x ∈ s, (f x).map g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Multiset.map_add, ih, Finset.sum_insert ha]
/-- At every unramified place `v ∉ isobaricBadLocus F P`, the contragredient isobaric Satake
multiset equals `(isobaricSatake F P v).map (starRingEnd ℂ)`. -/
theorem isobaricSatake_dual (F : SatakeFamily Place ι) (P : ι →₀ ℕ) (v : Place)
    (hv : v ∉ isobaricBadLocus F P) :
    isobaricSatake F (isobaricDual F P) v = (isobaricSatake F P v).map (starRingEnd ℂ) := by
  rw [isobaricSatake_eq_sum_support, support_isobaricDual_eq_map, Finset.sum_map]
  rw [isobaricSatake_eq_sum_support, multiset_map_finset_sum]
  refine Finset.sum_congr rfl fun π hπ => ?_
  dsimp only [Function.Embedding.coeFn_mk]
  rw [isobaricDual_apply, F.dualOf_dualOf,
    F.dual_localSatake π v (notMem_badLocus_of_notMem_isobaricBadLocus hv hπ), Multiset.map_nsmul]
/-- Over `[Infinite Place]`, `isobaricDual` preserves `isobaricTotalDegree`. -/
@[scoped simp] theorem isobaricTotalDegree_dual [Infinite Place] (F : SatakeFamily Place ι)
    (P : ι →₀ ℕ) : isobaricTotalDegree F (isobaricDual F P) = isobaricTotalDegree F P := by
  rw [isobaricTotalDegree_eq_sum_support, support_isobaricDual_eq_map, Finset.sum_map,
    isobaricTotalDegree_eq_sum_support]
  refine Finset.sum_congr rfl fun π _ => ?_
  dsimp only [Function.Embedding.coeFn_mk]
  rw [isobaricDual_apply, F.dualOf_dualOf, F.degreeOf_dual]
/-- Cofinite Satake agreement is preserved under `isobaricDual`. -/
theorem AgreeCofinitely.isobaricDual (F : SatakeFamily Place ι) {P₁ P₂ : ι →₀ ℕ}
    (h : AgreeCofinitely (isobaricSatake F P₁) (isobaricSatake F P₂)) :
    AgreeCofinitely (isobaricSatake F (isobaricDual F P₁))
      (isobaricSatake F (isobaricDual F P₂)) := by
  obtain ⟨S₀, hS₀⟩ := h.exists_finset_eq
  refine AgreeCofinitely.of_eq_outside_finset
    (S₀ ∪ isobaricBadLocus F P₁ ∪ isobaricBadLocus F P₂) fun v hv => ?_
  have hv₀ : v ∉ S₀ := fun hm => hv (Finset.mem_union_left _ (Finset.mem_union_left _ hm))
  have hv₁ : v ∉ isobaricBadLocus F P₁ := fun hm =>
    hv (Finset.mem_union_left _ (Finset.mem_union_right _ hm))
  have hv₂ : v ∉ isobaricBadLocus F P₂ := fun hm => hv (Finset.mem_union_right _ hm)
  rw [isobaricSatake_dual F P₁ v hv₁, isobaricSatake_dual F P₂ v hv₂, hS₀ v hv₀]

/-- **Cross-Degree Cofinite Rank Equality**: over `[Infinite Place]`, if two effective isobaric
sums `P₁` and `P₂` agree cofinitely in their Satake multisets, then their total Euler degrees are
automatically equal (`isobaricTotalDegree F P₁ = isobaricTotalDegree F P₂`). -/
theorem isobaricTotalDegree_eq_of_agreeCofinitely [Infinite Place] (F : SatakeFamily Place ι)
    {P₁ P₂ : ι →₀ ℕ} (h : AgreeCofinitely (isobaricSatake F P₁) (isobaricSatake F P₂)) :
    isobaricTotalDegree F P₁ = isobaricTotalDegree F P₂ :=
  eq_of_agreeCofinitely_of_eq_outside (isobaricBadLocus F P₁) (isobaricBadLocus F P₂)
    (card_isobaricSatake F P₁) (card_isobaricSatake F P₂) (h.comp Multiset.card)
/-- Over `[Infinite Place]`, cofinite Satake agreement between `P₁` and `P₂` forces
`P₁ = 0 ↔ P₂ = 0`. -/
theorem eq_zero_iff_of_agreeCofinitely_isobaricSatake [Infinite Place] (F : SatakeFamily Place ι)
    {P₁ P₂ : ι →₀ ℕ} (h : AgreeCofinitely (isobaricSatake F P₁) (isobaricSatake F P₂)) :
    P₁ = 0 ↔ P₂ = 0 := by
  rw [← isobaricTotalDegree_eq_zero_iff F P₁, ← isobaricTotalDegree_eq_zero_iff F P₂,
    isobaricTotalDegree_eq_of_agreeCofinitely F h]
/-- Single-constituent cross-degree rank rigidity via `Finsupp.single π 1`. -/
theorem degreeOf_eq_of_agreeCofinitely_single [Infinite Place] (F : SatakeFamily Place ι)
    {π₁ π₂ : ι}
    (h : AgreeCofinitely (isobaricSatake F (Finsupp.single π₁ 1))
      (isobaricSatake F (Finsupp.single π₂ 1))) :
    F.degreeOf π₁ = F.degreeOf π₂ := by
  simpa only [isobaricTotalDegree_single_one] using isobaricTotalDegree_eq_of_agreeCofinitely F h

/-- **Cross-Rank Constituent Rigidity (`GL_n` vs `GL_m`)**: over `[Infinite Place]`, if two single
constituents `π₁` and `π₂` have cofinitely agreeing local Satake multisets, then their ranks
coincide (`F.degreeOf π₁ = F.degreeOf π₂`). -/
theorem SatakeFamily.degreeOf_eq_of_agreeCofinitely [Infinite Place] (F : SatakeFamily Place ι)
    {π₁ π₂ : ι} (h : AgreeCofinitely (F.localSatake π₁) (F.localSatake π₂)) :
    F.degreeOf π₁ = F.degreeOf π₂ := by
  apply degreeOf_eq_of_agreeCofinitely_single F
  have h₁ : isobaricSatake F (Finsupp.single π₁ 1) = F.localSatake π₁ :=
    funext (isobaricSatake_single_one F π₁)
  have h₂ : isobaricSatake F (Finsupp.single π₂ 1) = F.localSatake π₂ :=
    funext (isobaricSatake_single_one F π₂)
  rwa [h₁, h₂]
/-- Constituents of distinct ranks (`F.degreeOf π₁ ≠ F.degreeOf π₂`) can never agree cofinitely
over `[Infinite Place]`. -/
theorem SatakeFamily.not_agreeCofinitely_of_degreeOf_ne [Infinite Place] (F : SatakeFamily Place ι)
    {π₁ π₂ : ι} (hne : F.degreeOf π₁ ≠ F.degreeOf π₂) :
    ¬ AgreeCofinitely (F.localSatake π₁) (F.localSatake π₂) :=
  fun h => hne (F.degreeOf_eq_of_agreeCofinitely h)

end SatakeFamilyAndIsobaric

/-! ### 3. Local Rankin–Selberg Factors, Cofinite Matching, and Strong Multiplicity One -/

section RankinSelbergAndStrongMultiplicityOne

/-- Local multiset Rankin–Selberg inverse Euler factor
`∏_{(α, β) ∈ A ×ˢ B} (1 - α * β * X)` for Satake multisets `A, B : Multiset ℂ`. -/
noncomputable def multisetRankinDenom (A B : Multiset ℂ) (X : ℂ) : ℂ :=
  ((A.product B).map fun p => 1 - p.1 * p.2 * X).prod

private theorem multisetRankinDenom_eq_sprod (A B : Multiset ℂ) (X : ℂ) :
    multisetRankinDenom A B X = ((A ×ˢ B).map fun p => 1 - p.1 * p.2 * X).prod := rfl
/-- Definitional unfolding of `multisetRankinDenom`. -/
theorem multisetRankinDenom_def (A B : Multiset ℂ) (X : ℂ) :
    multisetRankinDenom A B X = ((A.product B).map fun p => 1 - p.1 * p.2 * X).prod := rfl
/-- Left empty-multiset identity `multisetRankinDenom 0 B X = 1`. -/
@[scoped simp] theorem multisetRankinDenom_zero_left (B : Multiset ℂ) (X : ℂ) :
    multisetRankinDenom 0 B X = 1 := by simp [multisetRankinDenom_eq_sprod]
/-- Right empty-multiset identity `multisetRankinDenom A 0 X = 1`. -/
@[scoped simp] theorem multisetRankinDenom_zero_right (A : Multiset ℂ) (X : ℂ) :
    multisetRankinDenom A 0 X = 1 := by simp [multisetRankinDenom_eq_sprod]
/-- Constant-term normalization `multisetRankinDenom A B 0 = 1`. -/
@[scoped simp] theorem multisetRankinDenom_eval_zero (A B : Multiset ℂ) :
    multisetRankinDenom A B 0 = 1 := by simp [multisetRankinDenom_eq_sprod]
/-- Rank-`(1 × 1)` evaluation `multisetRankinDenom {α} {β} X = 1 - α * β * X`. -/
@[scoped simp] theorem multisetRankinDenom_singleton_singleton (α β X : ℂ) :
    multisetRankinDenom {α} {β} X = 1 - α * β * X := by simp [multisetRankinDenom_eq_sprod]
/-- Left multiset additivity: `multisetRankinDenom (A₁ + A₂) B X` factors into the product of
`multisetRankinDenom A₁ B X` and `multisetRankinDenom A₂ B X`. -/
theorem multisetRankinDenom_add_left (A₁ A₂ B : Multiset ℂ) (X : ℂ) :
    multisetRankinDenom (A₁ + A₂) B X =
      multisetRankinDenom A₁ B X * multisetRankinDenom A₂ B X := by
  simp only [multisetRankinDenom_eq_sprod, Multiset.add_product, Multiset.map_add,
    Multiset.prod_add]
/-- Right multiset additivity: `multisetRankinDenom A (B₁ + B₂) X` factors into the product of
`multisetRankinDenom A B₁ X` and `multisetRankinDenom A B₂ X`. -/
theorem multisetRankinDenom_add_right (A B₁ B₂ : Multiset ℂ) (X : ℂ) :
    multisetRankinDenom A (B₁ + B₂) X =
      multisetRankinDenom A B₁ X * multisetRankinDenom A B₂ X := by
  simp only [multisetRankinDenom_eq_sprod, Multiset.product_add, Multiset.map_add,
    Multiset.prod_add]
/-- Left `cons` expansion for `multisetRankinDenom`. -/
theorem multisetRankinDenom_cons_left (α : ℂ) (A B : Multiset ℂ) (X : ℂ) :
    multisetRankinDenom (α ::ₘ A) B X =
      multisetRankinDenom {α} B X * multisetRankinDenom A B X := by
  rw [← Multiset.singleton_add, multisetRankinDenom_add_left]
/-- Right `cons` expansion for `multisetRankinDenom`. -/
theorem multisetRankinDenom_cons_right (A : Multiset ℂ) (β : ℂ) (B : Multiset ℂ) (X : ℂ) :
    multisetRankinDenom A (β ::ₘ B) X =
      multisetRankinDenom A {β} X * multisetRankinDenom A B X := by
  rw [← Multiset.singleton_add, multisetRankinDenom_add_right]
/-- Left singleton formula `multisetRankinDenom {α} B X = (B.map (fun β => 1 - α * β * X)).prod`. -/
theorem multisetRankinDenom_singleton_left (α : ℂ) (B : Multiset ℂ) (X : ℂ) :
    multisetRankinDenom {α} B X = (B.map fun β => 1 - α * β * X).prod := by
  induction B using Multiset.induction_on with
  | empty => simp [multisetRankinDenom_zero_right]
  | cons β B ih =>
    rw [multisetRankinDenom_cons_right, multisetRankinDenom_singleton_singleton, ih,
      Multiset.map_cons, Multiset.prod_cons]
/-- Right singleton formula
`multisetRankinDenom A {β} X = (A.map (fun α => 1 - α * β * X)).prod`. -/
theorem multisetRankinDenom_singleton_right (A : Multiset ℂ) (β X : ℂ) :
    multisetRankinDenom A {β} X = (A.map fun α => 1 - α * β * X).prod := by
  induction A using Multiset.induction_on with
  | empty => simp [multisetRankinDenom_zero_left]
  | cons α A ih =>
    rw [multisetRankinDenom_cons_left, multisetRankinDenom_singleton_singleton, ih,
      Multiset.map_cons, Multiset.prod_cons]
/-- Left `ℕ`-multiplicity power law for `multisetRankinDenom`. -/
@[scoped simp] theorem multisetRankinDenom_nsmul_left (n : ℕ) (A B : Multiset ℂ) (X : ℂ) :
    multisetRankinDenom (n • A) B X = (multisetRankinDenom A B X) ^ n := by
  induction n with
  | zero => simp [multisetRankinDenom_zero_left]
  | succ n ih => rw [succ_nsmul, multisetRankinDenom_add_left, ih, pow_succ]
/-- Right `ℕ`-multiplicity power law for `multisetRankinDenom`. -/
@[scoped simp] theorem multisetRankinDenom_nsmul_right (A : Multiset ℂ) (n : ℕ) (B : Multiset ℂ)
    (X : ℂ) : multisetRankinDenom A (n • B) X = (multisetRankinDenom A B X) ^ n := by
  induction n with
  | zero => simp [multisetRankinDenom_zero_right]
  | succ n ih => rw [succ_nsmul, multisetRankinDenom_add_right, ih, pow_succ]
/-- Symmetry `multisetRankinDenom A B X = multisetRankinDenom B A X`. -/
theorem multisetRankinDenom_comm (A B : Multiset ℂ) (X : ℂ) :
    multisetRankinDenom A B X = multisetRankinDenom B A X := by
  induction A using Multiset.induction_on with
  | empty => simp [multisetRankinDenom_zero_left, multisetRankinDenom_zero_right]
  | cons α A ihA =>
    rw [multisetRankinDenom_cons_left, multisetRankinDenom_cons_right, ihA]
    congr 1
    rw [multisetRankinDenom_singleton_left, multisetRankinDenom_singleton_right]
    congr 1
    exact Multiset.map_congr rfl fun β _ => by ring

private theorem starRingEnd_multisetRankinDenom_singleton (α : ℂ) (B : Multiset ℂ) (X : ℂ) :
    starRingEnd ℂ (multisetRankinDenom {α} B X) =
      multisetRankinDenom {starRingEnd ℂ α} (B.map (starRingEnd ℂ)) (starRingEnd ℂ X) := by
  induction B using Multiset.induction_on with
  | empty => simp [multisetRankinDenom_zero_right]
  | cons β B ihB =>
    rw [Multiset.map_cons, multisetRankinDenom_cons_right, multisetRankinDenom_cons_right,
      map_mul, ihB]
    congr 1
    simp [multisetRankinDenom_singleton_singleton]
/-- Compatibility of `multisetRankinDenom` with complex conjugation `starRingEnd ℂ`. -/
theorem starRingEnd_multisetRankinDenom (A B : Multiset ℂ) (X : ℂ) :
    starRingEnd ℂ (multisetRankinDenom A B X) =
      multisetRankinDenom (A.map (starRingEnd ℂ)) (B.map (starRingEnd ℂ)) (starRingEnd ℂ X) := by
  induction A using Multiset.induction_on with
  | empty => simp [multisetRankinDenom_zero_left]
  | cons α A ihA =>
    rw [Multiset.map_cons, multisetRankinDenom_cons_left, multisetRankinDenom_cons_left, map_mul,
      starRingEnd_multisetRankinDenom_singleton, ihA]
/-- Exact root/pole locus: `multisetRankinDenom A B X = 0` iff `α * β * X = 1` for some
`α ∈ A` and `β ∈ B`. -/
theorem multisetRankinDenom_eq_zero_iff (A B : Multiset ℂ) (X : ℂ) :
    multisetRankinDenom A B X = 0 ↔ ∃ α ∈ A, ∃ β ∈ B, α * β * X = 1 := by
  rw [multisetRankinDenom_eq_sprod, Multiset.prod_eq_zero_iff, Multiset.mem_map]
  constructor
  · rintro ⟨⟨α, β⟩, hp, hzero⟩
    rcases Multiset.mem_product.mp hp with ⟨hα, hβ⟩
    have hsub : (1 : ℂ) - α * β * X = 0 := hzero
    exact ⟨α, hα, β, hβ, (sub_eq_zero.mp hsub).symm⟩
  · rintro ⟨α, hα, β, hβ, hmul⟩
    exact ⟨(α, β), Multiset.mem_product.mpr ⟨hα, hβ⟩, sub_eq_zero.mpr hmul.symm⟩
/-- Pointwise non-vanishing criterion for `multisetRankinDenom`. -/
theorem multisetRankinDenom_ne_zero_of_forall (A B : Multiset ℂ) (X : ℂ)
    (h : ∀ α ∈ A, ∀ β ∈ B, α * β * X ≠ 1) : multisetRankinDenom A B X ≠ 0 := by
  intro hzero
  rcases (multisetRankinDenom_eq_zero_iff A B X).mp hzero with ⟨α, hα, β, hβ, heq⟩
  exact h α hα β hβ heq
/-- Tempered open-disk non-vanishing: if `‖α‖ ≤ 1` on `A`, `‖β‖ ≤ 1` on `B`, and `‖X‖ < 1`, then
`multisetRankinDenom A B X ≠ 0`. -/
theorem multisetRankinDenom_ne_zero_of_norm_le_one (A B : Multiset ℂ) (X : ℂ)
    (hA : ∀ α ∈ A, ‖α‖ ≤ 1) (hB : ∀ β ∈ B, ‖β‖ ≤ 1) (hX : ‖X‖ < 1) :
    multisetRankinDenom A B X ≠ 0 := by
  refine multisetRankinDenom_ne_zero_of_forall A B X fun α hα β hβ heq => ?_
  have hαβ : ‖α‖ * ‖β‖ ≤ 1 := by
    calc
      ‖α‖ * ‖β‖ ≤ 1 * 1 := mul_le_mul (hA α hα) (hB β hβ) (norm_nonneg β) zero_le_one
      _ = 1 := one_mul 1
  have hnorm : ‖α * β * X‖ ≤ ‖X‖ := by
    rw [norm_mul, norm_mul]
    calc
      ‖α‖ * ‖β‖ * ‖X‖ ≤ 1 * ‖X‖ := mul_le_mul_of_nonneg_right hαβ (norm_nonneg X)
      _ = ‖X‖ := one_mul _
  have hone : (1 : ℝ) ≤ ‖X‖ := by simpa [heq] using hnorm
  exact (not_lt_of_ge hone) hX
/-- Kronecker-delta pole-sum identity in `ℤ`: summing `(m : ℤ) * (if π = τ then 1 else 0)` over
`P : ι →₀ ℕ` extracts the exact multiplicity `(P τ : ℤ)`. -/
@[scoped simp] theorem finsupp_kronecker_pole_sum {ι : Type*} [DecidableEq ι]
    (P : ι →₀ ℕ) (τ : ι) :
    P.sum (fun π m => (m : ℤ) * if π = τ then 1 else 0) = (P τ : ℤ) := by
  rw [Finsupp.sum]
  by_cases hτ : τ ∈ P.support
  · rw [Finset.sum_eq_single τ]
    · simp
    · exact fun π _ hne => by simp [hne]
    · exact fun hnot => False.elim (hnot hτ)
  · rw [Finsupp.notMem_support_iff.mp hτ, Nat.cast_zero]
    refine Finset.sum_eq_zero fun π hπ => ?_
    have hne : π ≠ τ := fun heq => hτ (heq ▸ hπ)
    simp [hne]

section WithSatakeFamily

variable {Place ι : Type*} [DecidableEq Place] [DecidableEq ι]

/-- Left isobaric Euler factorization: the local Rankin–Selberg denominator of an effective
isobaric sum `P` factors as `∏ π, (multisetRankinDenom (F.localSatake π v) B X) ^ P(π)`. -/
theorem multisetRankinDenom_isobaricSatake_left (F : SatakeFamily Place ι) (P : ι →₀ ℕ)
    (v : Place) (B : Multiset ℂ) (X : ℂ) :
    multisetRankinDenom (isobaricSatake F P v) B X =
      P.prod fun π m => (multisetRankinDenom (F.localSatake π v) B X) ^ m := by
  rw [isobaricSatake_eq_sum_support, Finsupp.prod]
  have hsum : ∀ (s : Finset ι) (m : ι → ℕ),
      multisetRankinDenom (∑ π ∈ s, m π • F.localSatake π v) B X =
        ∏ π ∈ s, (multisetRankinDenom (F.localSatake π v) B X) ^ m π := by
    intro s m
    induction s using Finset.induction_on with
    | empty => simp [multisetRankinDenom_zero_left]
    | @insert π s hπ ih =>
      rw [Finset.sum_insert hπ, multisetRankinDenom_add_left, multisetRankinDenom_nsmul_left, ih,
        Finset.prod_insert hπ]
  exact hsum P.support P
/-- Right isobaric Euler factorization for `multisetRankinDenom`. -/
theorem multisetRankinDenom_isobaricSatake_right (F : SatakeFamily Place ι) (A : Multiset ℂ)
    (P : ι →₀ ℕ) (v : Place) (X : ℂ) :
    multisetRankinDenom A (isobaricSatake F P v) X =
      P.prod fun π m => (multisetRankinDenom A (F.localSatake π v) X) ^ m := by
  rw [multisetRankinDenom_comm, multisetRankinDenom_isobaricSatake_left]
  refine Finset.prod_congr rfl fun π _ => ?_
  dsimp only
  rw [multisetRankinDenom_comm]
/-- Place-indexed local Rankin–Selberg inverse Euler family of an effective isobaric sum `P`
twisted by `F.dualOf τ`. -/
noncomputable def isobaricRankinFamily (F : SatakeFamily Place ι) (P : ι →₀ ℕ) (τ : ι)
    (v : Place) (X : ℂ) : ℂ :=
  multisetRankinDenom (isobaricSatake F P v) (F.localSatake (F.dualOf τ) v) X
/-- Definitional unfolding of `isobaricRankinFamily`. -/
theorem isobaricRankinFamily_def (F : SatakeFamily Place ι) (P : ι →₀ ℕ) (τ : ι)
    (v : Place) (X : ℂ) :
    isobaricRankinFamily F P τ v X =
      multisetRankinDenom (isobaricSatake F P v) (F.localSatake (F.dualOf τ) v) X := rfl
/-- `isobaricRankinFamily` of the zero isobaric sum is identically `1`. -/
@[scoped simp] theorem isobaricRankinFamily_zero (F : SatakeFamily Place ι) (τ : ι) (v : Place)
    (X : ℂ) : isobaricRankinFamily F 0 τ v X = 1 := by
  rw [isobaricRankinFamily, isobaricSatake_zero, multisetRankinDenom_zero_left]
/-- `isobaricRankinFamily` converts `P₁ + P₂` into pointwise products of local denominators. -/
theorem isobaricRankinFamily_add (F : SatakeFamily Place ι) (P₁ P₂ : ι →₀ ℕ) (τ : ι)
    (v : Place) (X : ℂ) :
    isobaricRankinFamily F (P₁ + P₂) τ v X =
      isobaricRankinFamily F P₁ τ v X * isobaricRankinFamily F P₂ τ v X := by
  rw [isobaricRankinFamily, isobaricSatake_add, multisetRankinDenom_add_left]
  rfl
/-- `isobaricRankinFamily` on a single constituent `Finsupp.single π 1`. -/
@[scoped simp] theorem isobaricRankinFamily_single_one (F : SatakeFamily Place ι) (π τ : ι)
    (v : Place) (X : ℂ) :
    isobaricRankinFamily F (Finsupp.single π 1) τ v X =
      multisetRankinDenom (F.localSatake π v) (F.localSatake (F.dualOf τ) v) X := by
  rw [isobaricRankinFamily, isobaricSatake_single_one]
/-- Constituent-wise product decomposition of `isobaricRankinFamily`. -/
theorem isobaricRankinFamily_eq_finsupp_prod (F : SatakeFamily Place ι) (P : ι →₀ ℕ) (τ : ι)
    (v : Place) (X : ℂ) :
    isobaricRankinFamily F P τ v X =
      P.prod fun π m =>
        (multisetRankinDenom (F.localSatake π v) (F.localSatake (F.dualOf τ) v) X) ^ m :=
  multisetRankinDenom_isobaricSatake_left F P v (F.localSatake (F.dualOf τ) v) X
/-- At any place `v` unramified for both `P` and `τ`, `isobaricRankinFamily` satisfies exact
Hermitian conjugation duality between `(P, τ)` and `(isobaricDual F P, F.dualOf τ)`. -/
theorem isobaricRankinFamily_dual_unramified (F : SatakeFamily Place ι) (P : ι →₀ ℕ) (τ : ι)
    (v : Place) (hvP : v ∉ isobaricBadLocus F P) (hvτ : v ∉ F.badLocus τ) (X : ℂ) :
    isobaricRankinFamily F (isobaricDual F P) (F.dualOf τ) v (starRingEnd ℂ X) =
      starRingEnd ℂ (isobaricRankinFamily F P τ v X) := by
  rw [isobaricRankinFamily, F.dualOf_dualOf, isobaricSatake_dual F P v hvP]
  rw [isobaricRankinFamily, starRingEnd_multisetRankinDenom, F.map_conj_localSatake_dual τ v hvτ]
/-- Cofinite Satake agreement between `P₁` and `P₂` implies cofinite agreement of their local
Rankin–Selberg denominator functions against `F.dualOf τ`. -/
theorem agreeCofinitely_isobaricRankinFamily (F : SatakeFamily Place ι) {P₁ P₂ : ι →₀ ℕ}
    (h : AgreeCofinitely (isobaricSatake F P₁) (isobaricSatake F P₂)) (τ : ι) :
    AgreeCofinitely (isobaricRankinFamily F P₁ τ) (isobaricRankinFamily F P₂ τ) :=
  h.compPlace fun v A X => multisetRankinDenom A (F.localSatake (F.dualOf τ) v) X

/-- **Cofinite Local Rankin–Selberg Factor Equality Outside `S_total`**: if `isobaricSatake F P₁`
and `isobaricSatake F P₂` agree cofinitely, then for every test constituent `τ : ι` there exists a
finite exceptional set `S : Finset Place` containing `isobaricBadLocus F P₁`,
`isobaricBadLocus F P₂`, and `F.badLocus τ` outside which the local Rankin–Selberg inverse factors
coincide identically in `X : ℂ`. -/
theorem exists_finset_multisetRankinDenom_eq_of_agreeCofinitely
    (F : SatakeFamily Place ι) {P₁ P₂ : ι →₀ ℕ}
    (h : AgreeCofinitely (isobaricSatake F P₁) (isobaricSatake F P₂)) (τ : ι) :
    ∃ S : Finset Place,
      isobaricBadLocus F P₁ ⊆ S ∧ isobaricBadLocus F P₂ ⊆ S ∧ F.badLocus τ ⊆ S ∧
      ∀ v : Place, v ∉ S → ∀ X : ℂ,
        multisetRankinDenom (isobaricSatake F P₁ v) (F.localSatake (F.dualOf τ) v) X =
          multisetRankinDenom (isobaricSatake F P₂ v) (F.localSatake (F.dualOf τ) v) X := by
  obtain ⟨S₀, hS₀⟩ := h.exists_finset_eq
  let S := S₀ ∪ isobaricBadLocus F P₁ ∪ isobaricBadLocus F P₂ ∪ F.badLocus τ
  refine ⟨S, ?_, ?_, Finset.subset_union_right, fun v hv X => ?_⟩
  · intro v hv
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hv))
  · exact fun v hv => Finset.mem_union_left _ (Finset.mem_union_right _ hv)
  · have hv₀ : v ∉ S₀ := fun hm =>
      hv (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hm)))
    rw [hS₀ v hv₀]
/-- Multiplicity-extraction lemma: under any cofinite pole-order functional `poleOrderOutside`
respecting agreement outside finite sets and assigning the diagonal Rankin–Selberg pole order to
each constituent, cofinite Satake agreement forces `P₁ τ = P₂ τ` for any test constituent `τ`. -/
theorem multiplicity_eq_of_agreeCofinitely_isobaricSatake
    (F : SatakeFamily Place ι) (poleOrderOutside : Finset Place → (Place → ℂ → ℂ) → ℤ)
    (hcongr : ∀ (S : Finset Place) (L₁ L₂ : Place → ℂ → ℂ),
      (∀ v : Place, v ∉ S → L₁ v = L₂ v) → poleOrderOutside S L₁ = poleOrderOutside S L₂)
    (hpole : ∀ (P : ι →₀ ℕ) (σ : ι) (S : Finset Place),
      isobaricBadLocus F P ⊆ S → F.badLocus σ ⊆ S →
        poleOrderOutside S (fun v X =>
          multisetRankinDenom (isobaricSatake F P v) (F.localSatake (F.dualOf σ) v) X) =
          P.sum fun π m => (m : ℤ) * if π = σ then 1 else 0)
    {P₁ P₂ : ι →₀ ℕ} (h : AgreeCofinitely (isobaricSatake F P₁) (isobaricSatake F P₂))
    (τ : ι) : P₁ τ = P₂ τ := by
  obtain ⟨S, hS₁, hS₂, hSτ, heq⟩ := exists_finset_multisetRankinDenom_eq_of_agreeCofinitely F h τ
  have heq_pole :
      poleOrderOutside S (fun v X =>
        multisetRankinDenom (isobaricSatake F P₁ v) (F.localSatake (F.dualOf τ) v) X) =
      poleOrderOutside S (fun v X =>
        multisetRankinDenom (isobaricSatake F P₂ v) (F.localSatake (F.dualOf τ) v) X) :=
    hcongr S _ _ fun v hv => funext (heq v hv)
  rw [hpole P₁ τ S hS₁ hSτ, hpole P₂ τ S hS₂ hSτ, finsupp_kronecker_pole_sum,
    finsupp_kronecker_pole_sum] at heq_pole
  exact Int.ofNat.inj heq_pole

/-- **Jacquet–Shalika Isobaric Uniqueness Theorem**: given a cofinite Rankin–Selberg pole-extraction
law `poleOrderOutside`, two effective isobaric sums have cofinitely agreeing Satake multisets if and
only if they are equal (`P₁ = P₂`). -/
theorem agreeCofinitely_isobaricSatake_iff_eq
    (F : SatakeFamily Place ι) (poleOrderOutside : Finset Place → (Place → ℂ → ℂ) → ℤ)
    (hcongr : ∀ (S : Finset Place) (L₁ L₂ : Place → ℂ → ℂ),
      (∀ v : Place, v ∉ S → L₁ v = L₂ v) → poleOrderOutside S L₁ = poleOrderOutside S L₂)
    (hpole : ∀ (P : ι →₀ ℕ) (τ : ι) (S : Finset Place),
      isobaricBadLocus F P ⊆ S → F.badLocus τ ⊆ S →
        poleOrderOutside S (fun v X =>
          multisetRankinDenom (isobaricSatake F P v) (F.localSatake (F.dualOf τ) v) X) =
          P.sum fun π m => (m : ℤ) * if π = τ then 1 else 0)
    {P₁ P₂ : ι →₀ ℕ} :
    AgreeCofinitely (isobaricSatake F P₁) (isobaricSatake F P₂) ↔ P₁ = P₂ :=
  ⟨fun h => Finsupp.ext fun τ =>
      multiplicity_eq_of_agreeCofinitely_isobaricSatake F poleOrderOutside hcongr hpole h τ,
    fun h => h ▸ AgreeCofinitely.refl _⟩

/-- **Strong Multiplicity One for Single Constituents**: under a cofinite Rankin–Selberg
pole-extraction law `poleOrderOutside`, `AgreeCofinitely (F.localSatake π₁) (F.localSatake π₂)`
holds if and only if `π₁ = π₂`. -/
theorem agreeCofinitely_localSatake_iff_eq
    (F : SatakeFamily Place ι) (poleOrderOutside : Finset Place → (Place → ℂ → ℂ) → ℤ)
    (hcongr : ∀ (S : Finset Place) (L₁ L₂ : Place → ℂ → ℂ),
      (∀ v : Place, v ∉ S → L₁ v = L₂ v) → poleOrderOutside S L₁ = poleOrderOutside S L₂)
    (hpole : ∀ (P : ι →₀ ℕ) (τ : ι) (S : Finset Place),
      isobaricBadLocus F P ⊆ S → F.badLocus τ ⊆ S →
        poleOrderOutside S (fun v X =>
          multisetRankinDenom (isobaricSatake F P v) (F.localSatake (F.dualOf τ) v) X) =
          P.sum fun π m => (m : ℤ) * if π = τ then 1 else 0)
    {π₁ π₂ : ι} :
    AgreeCofinitely (F.localSatake π₁) (F.localSatake π₂) ↔ π₁ = π₂ := by
  constructor
  · intro h
    have h₁ : isobaricSatake F (Finsupp.single π₁ 1) = F.localSatake π₁ :=
      funext (isobaricSatake_single_one F π₁)
    have h₂ : isobaricSatake F (Finsupp.single π₂ 1) = F.localSatake π₂ :=
      funext (isobaricSatake_single_one F π₂)
    have hiso : AgreeCofinitely (isobaricSatake F (Finsupp.single π₁ 1))
        (isobaricSatake F (Finsupp.single π₂ 1)) := by rwa [h₁, h₂]
    have hsingle := (agreeCofinitely_isobaricSatake_iff_eq F poleOrderOutside hcongr hpole).mp hiso
    exact Finsupp.single_left_injective one_ne_zero hsingle
  · exact fun h => h ▸ AgreeCofinitely.refl _

end WithSatakeFamily

end RankinSelbergAndStrongMultiplicityOne

/-! ### 4. Concrete Arithmetic Satake Families and Finite-Place Sharpness -/

section ConcreteFamiliesAndSharpness

/-! #### 4.1 Rank-1 Quadratic-Character Satake Family over `ℕ` -/

/-- Sign eigenvalue `1` (`b = false`) or `(-1)^v` (`b = true`) at place `v : ℕ`. -/
def quadCharSign (b : Bool) (v : ℕ) : ℂ := if b then (-1 : ℂ) ^ v else 1
/-- Non-vanishing of `quadCharSign b v` for all `b : Bool` and `v : ℕ`. -/
theorem quadCharSign_ne_zero (b : Bool) (v : ℕ) : quadCharSign b v ≠ 0 := by
  cases b
  · simp [quadCharSign]
  · simp [quadCharSign]
/-- Real-valuedness (`starRingEnd ℂ`-invariance) of `quadCharSign b v`. -/
theorem starRingEnd_quadCharSign (b : Bool) (v : ℕ) :
    starRingEnd ℂ (quadCharSign b v) = quadCharSign b v := by
  cases b
  · simp [quadCharSign]
  · simp [quadCharSign]
/-- Evaluation of `quadCharSign` at odd places `2 * k + 1`. -/
theorem quadCharSign_odd (b : Bool) (k : ℕ) :
    quadCharSign b (2 * k + 1) = if b then -1 else 1 := by
  cases b
  · simp [quadCharSign]
  · simp [quadCharSign, pow_add, pow_mul]
/-- Concrete everywhere-unramified rank-`1` quadratic-character `SatakeFamily` over `ℕ`. -/
def quadCharSatakeFamily : SatakeFamily ℕ Bool where
  degreeOf _ := 1
  degreeOf_pos _ := Nat.zero_lt_one
  dualOf b := b
  dualOf_involutive _ := rfl
  badLocus _ := ∅
  localSatake b v := {quadCharSign b v}
  card_localSatake _ _ _ := Multiset.card_singleton _
  zero_not_mem_localSatake b v _ hmem :=
    quadCharSign_ne_zero b v (Multiset.mem_singleton.mp hmem).symm
  dual_localSatake _ _ _ := by simp [Multiset.map_singleton, starRingEnd_quadCharSign]
  badLocus_dual _ := rfl
/-- Canonical odd natural number `2 * (S.sup id + 1) + 1` lying strictly outside `S : Finset ℕ`. -/
def oddPlaceOutside (S : Finset ℕ) : ℕ := 2 * (S.sup id + 1) + 1
/-- `oddPlaceOutside S` never belongs to `S`. -/
theorem oddPlaceOutside_notMem (S : Finset ℕ) : oddPlaceOutside S ∉ S := by
  intro hmem
  have hle : oddPlaceOutside S ≤ S.sup id := Finset.le_sup (f := id) hmem
  dsimp only [oddPlaceOutside] at hle
  omega
/-- At `v = oddPlaceOutside S` and `X = -2`, the square of the local Rankin–Selberg denominator
for `quadCharSatakeFamily` evaluates to `(9 : ℂ) ^ (P τ)`, isolating `P τ` independently of
`P (!τ)`. -/
theorem quadChar_rankin_eval_neg_two_sq (P : Bool →₀ ℕ) (τ : Bool) (S : Finset ℕ) :
    (multisetRankinDenom
        (isobaricSatake quadCharSatakeFamily P (oddPlaceOutside S))
        (quadCharSatakeFamily.localSatake (quadCharSatakeFamily.dualOf τ) (oddPlaceOutside S))
        (-2)) ^ 2 = (9 : ℂ) ^ (P τ) := by
  have hsum : P = Finsupp.single false (P false) + Finsupp.single true (P true) := by
    ext b
    cases b
    · simp
    · simp
  conv_lhs => rw [hsum]
  rw [isobaricSatake_add, isobaricSatake_single, isobaricSatake_single,
    multisetRankinDenom_add_left, multisetRankinDenom_nsmul_left, multisetRankinDenom_nsmul_left]
  have hf :
      multisetRankinDenom (quadCharSatakeFamily.localSatake false (oddPlaceOutside S))
        (quadCharSatakeFamily.localSatake (quadCharSatakeFamily.dualOf τ) (oddPlaceOutside S))
        (-2) = if τ then -1 else 3 := by
    change multisetRankinDenom {quadCharSign false (oddPlaceOutside S)}
      {quadCharSign τ (oddPlaceOutside S)} (-2) = if τ then -1 else 3
    rw [multisetRankinDenom_singleton_singleton]
    dsimp only [oddPlaceOutside]
    rw [quadCharSign_odd, quadCharSign_odd]
    cases τ
    · norm_num
    · norm_num
  have ht :
      multisetRankinDenom (quadCharSatakeFamily.localSatake true (oddPlaceOutside S))
        (quadCharSatakeFamily.localSatake (quadCharSatakeFamily.dualOf τ) (oddPlaceOutside S))
        (-2) = if τ then 3 else -1 := by
    change multisetRankinDenom {quadCharSign true (oddPlaceOutside S)}
      {quadCharSign τ (oddPlaceOutside S)} (-2) = if τ then 3 else -1
    rw [multisetRankinDenom_singleton_singleton]
    dsimp only [oddPlaceOutside]
    rw [quadCharSign_odd, quadCharSign_odd]
    cases τ
    · norm_num
    · norm_num
  rw [hf, ht]
  cases τ
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm (P false) 2, mul_comm (P true) 2, pow_mul, pow_mul]
    norm_num
  · simp only [↓reduceIte]
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm (P false) 2, mul_comm (P true) 2, pow_mul, pow_mul]
    norm_num

private theorem nine_pow_complex_injective : Function.Injective fun n : ℕ => (9 : ℂ) ^ n := by
  intro m n hmn
  have hnat : ((9 ^ m : ℕ) : ℂ) = ((9 ^ n : ℕ) : ℂ) := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using hmn
  exact Nat.pow_right_injective (by decide : 2 ≤ 9) (Nat.cast_injective hnat)
/-- Explicit `0`-axiom cofinite pole-extraction functional for `quadCharSatakeFamily`, reading off
the unique exponent `n` in `(L (oddPlaceOutside S) (-2))^2 = 9^n` outside `S`. -/
noncomputable def quadCharPoleOrderOutside (S : Finset ℕ) (L : ℕ → ℂ → ℂ) : ℤ := by
  classical
  exact if h : ∃ n : ℕ, (L (oddPlaceOutside S) (-2)) ^ 2 = (9 : ℂ) ^ n
    then (Nat.find h : ℤ) else 0
/-- `quadCharPoleOrderOutside` depends only on the values of `L` outside `S`. -/
theorem quadCharPoleOrderOutside_congr (S : Finset ℕ) (L₁ L₂ : ℕ → ℂ → ℂ)
    (h : ∀ v : ℕ, v ∉ S → L₁ v = L₂ v) :
    quadCharPoleOrderOutside S L₁ = quadCharPoleOrderOutside S L₂ := by
  classical
  have hv : L₁ (oddPlaceOutside S) = L₂ (oddPlaceOutside S) := h _ (oddPlaceOutside_notMem S)
  simp only [quadCharPoleOrderOutside, hv]
/-- `quadCharPoleOrderOutside` satisfies the exact diagonal Rankin–Selberg pole law for
`quadCharSatakeFamily`. -/
theorem quadCharPoleOrderOutside_pole_law (P : Bool →₀ ℕ) (τ : Bool) (S : Finset ℕ)
    (_hP : isobaricBadLocus quadCharSatakeFamily P ⊆ S)
    (_hτ : quadCharSatakeFamily.badLocus τ ⊆ S) :
    quadCharPoleOrderOutside S
      (fun v X =>
        multisetRankinDenom (isobaricSatake quadCharSatakeFamily P v)
          (quadCharSatakeFamily.localSatake (quadCharSatakeFamily.dualOf τ) v) X) =
      P.sum fun π m => (m : ℤ) * if π = τ then 1 else 0 := by
  classical
  rw [finsupp_kronecker_pole_sum]
  have heval := quadChar_rankin_eval_neg_two_sq P τ S
  have hex : ∃ n : ℕ,
      (multisetRankinDenom
          (isobaricSatake quadCharSatakeFamily P (oddPlaceOutside S))
          (quadCharSatakeFamily.localSatake (quadCharSatakeFamily.dualOf τ) (oddPlaceOutside S))
          (-2)) ^ 2 = (9 : ℂ) ^ n := ⟨P τ, heval⟩
  simp only [quadCharPoleOrderOutside, hex, ↓reduceDIte]
  have hcomb : (9 : ℂ) ^ Nat.find hex = (9 : ℂ) ^ P τ := (Nat.find_spec hex).symm.trans heval
  exact congrArg Nat.cast (nine_pow_complex_injective hcomb)
/-- Unconditional Isobaric Uniqueness for `quadCharSatakeFamily`. -/
theorem quadChar_agreeCofinitely_isobaricSatake_iff_eq {P₁ P₂ : Bool →₀ ℕ} :
    AgreeCofinitely (isobaricSatake quadCharSatakeFamily P₁)
      (isobaricSatake quadCharSatakeFamily P₂) ↔ P₁ = P₂ :=
  agreeCofinitely_isobaricSatake_iff_eq quadCharSatakeFamily quadCharPoleOrderOutside
    quadCharPoleOrderOutside_congr
    (fun P τ S hP hτ => quadCharPoleOrderOutside_pole_law P τ S hP hτ)
/-- Unconditional Strong Multiplicity One for `quadCharSatakeFamily`. -/
theorem quadChar_agreeCofinitely_localSatake_iff_eq {π₁ π₂ : Bool} :
    AgreeCofinitely (quadCharSatakeFamily.localSatake π₁)
      (quadCharSatakeFamily.localSatake π₂) ↔ π₁ = π₂ :=
  agreeCofinitely_localSatake_iff_eq quadCharSatakeFamily quadCharPoleOrderOutside
    quadCharPoleOrderOutside_congr
    (fun P τ S hP hτ => quadCharPoleOrderOutside_pole_law P τ S hP hτ)
/-- The trivial character (`false`) and parity sign character (`true`) do not agree cofinitely. -/
theorem quadChar_not_agreeCofinitely_false_true :
    ¬ AgreeCofinitely (quadCharSatakeFamily.localSatake false)
      (quadCharSatakeFamily.localSatake true) := by
  rw [quadChar_agreeCofinitely_localSatake_iff_eq]
  decide

/-! #### 4.2 Multi-Rank (`GL_1`, `GL_2`, `GL_3`) Satake Family over `Nat.Primes` -/

/-- Local Satake multisets of ranks `1`, `2`, and `3` at prime place `p : Nat.Primes`:
`0 ↦ {1}`, `1 ↦ {I, -I}`, and `2 ↦ {1, p * I, -(p * I)}`. -/
noncomputable def multiRankSatakeMultiset (i : Fin 3) (p : Nat.Primes) : Multiset ℂ :=
  match i.1 with
  | 0 => {1}
  | 1 => {Complex.I, -Complex.I}
  | _ => {1, (p.1 : ℂ) * Complex.I, -((p.1 : ℂ) * Complex.I)}
/-- Cardinality `(multiRankSatakeMultiset i p).card = i.1 + 1` at every prime `p`. -/
theorem card_multiRankSatakeMultiset (i : Fin 3) (p : Nat.Primes) :
    (multiRankSatakeMultiset i p).card = i.1 + 1 := by
  rcases i with ⟨val, hlt⟩
  match val with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
/-- Nonzero Satake eigenvalues `(0 : ℂ) ∉ multiRankSatakeMultiset i p` at every prime `p`. -/
theorem zero_not_mem_multiRankSatakeMultiset (i : Fin 3) (p : Nat.Primes) :
    (0 : ℂ) ∉ multiRankSatakeMultiset i p := by
  have hp_ne : (p : ℕ) ≠ 0 := p.2.ne_zero
  rcases i with ⟨val, hlt⟩
  match val with
  | 0 => simp [multiRankSatakeMultiset]
  | 1 => simp [multiRankSatakeMultiset, Complex.I_ne_zero, Complex.I_ne_zero.symm]
  | 2 => simp [multiRankSatakeMultiset, hp_ne, Complex.I_ne_zero]

/-- Self-duality under `starRingEnd ℂ` of `multiRankSatakeMultiset i p`. -/
theorem map_conj_multiRankSatakeMultiset (i : Fin 3) (p : Nat.Primes) :
    (multiRankSatakeMultiset i p).map (starRingEnd ℂ) = multiRankSatakeMultiset i p := by
  have hI : starRingEnd ℂ Complex.I = -Complex.I := Complex.ext (by simp) (by simp)
  rcases i with ⟨val, hlt⟩
  match val with
  | 0 =>
    change ({1} : Multiset ℂ).map (starRingEnd ℂ) = {1}
    rw [Multiset.map_singleton, map_one]
  | 1 =>
    change (Complex.I ::ₘ {-Complex.I}).map (starRingEnd ℂ) = Complex.I ::ₘ {-Complex.I}
    rw [Multiset.map_cons, Multiset.map_singleton, map_neg, hI, neg_neg]
    exact Multiset.pair_comm (-Complex.I) Complex.I
  | 2 =>
    change (1 ::ₘ ((p.1 : ℂ) * Complex.I) ::ₘ {-((p.1 : ℂ) * Complex.I)}).map (starRingEnd ℂ) =
      1 ::ₘ ((p.1 : ℂ) * Complex.I) ::ₘ {-((p.1 : ℂ) * Complex.I)}
    rw [Multiset.map_cons, Multiset.map_cons, Multiset.map_singleton, map_one, map_neg, map_mul,
      map_natCast, hI, mul_neg, neg_neg]
    exact congrArg (1 ::ₘ ·) (Multiset.pair_comm _ _)

/-- Concrete multi-rank (`GL_1`, `GL_2`, `GL_3`) `SatakeFamily` indexed by `Fin 3` over the
infinite type `Nat.Primes` of prime numbers. -/
noncomputable def multiRankPrimeSatakeFamily : SatakeFamily Nat.Primes (Fin 3) where
  degreeOf i := i.1 + 1
  degreeOf_pos i := Nat.succ_pos i.1
  dualOf i := i
  dualOf_involutive _ := rfl
  badLocus _ := ∅
  localSatake := multiRankSatakeMultiset
  card_localSatake i p _ := card_multiRankSatakeMultiset i p
  zero_not_mem_localSatake i p _ := zero_not_mem_multiRankSatakeMultiset i p
  dual_localSatake i p _ := (map_conj_multiRankSatakeMultiset i p).symm
  badLocus_dual _ := rfl

/-- Over `Nat.Primes`, two constituents of `multiRankPrimeSatakeFamily` agree cofinitely iff they
are equal, by Euclid's infinitude of primes and cross-degree rank rigidity. -/
theorem multiRankPrime_agreeCofinitely_localSatake_iff_eq {i j : Fin 3} :
    AgreeCofinitely (multiRankPrimeSatakeFamily.localSatake i)
      (multiRankPrimeSatakeFamily.localSatake j) ↔ i = j :=
  ⟨fun h => Fin.ext (Nat.succ.inj (multiRankPrimeSatakeFamily.degreeOf_eq_of_agreeCofinitely h)),
    fun h => h ▸ AgreeCofinitely.refl _⟩
/-- Distinct rank constituents in `multiRankPrimeSatakeFamily` never agree cofinitely. -/
theorem multiRankPrime_not_agreeCofinitely_of_ne {i j : Fin 3} (hij : i ≠ j) :
    ¬ AgreeCofinitely (multiRankPrimeSatakeFamily.localSatake i)
      (multiRankPrimeSatakeFamily.localSatake j) := by
  rwa [multiRankPrime_agreeCofinitely_localSatake_iff_eq]

/-- Isobaric rank matching `1 + 2 = 3`: `single 2 1` (`GL_3`) and `single 0 1 + single 1 1`
(`GL_1 ⊞ GL_2`) both have `isobaricTotalDegree = 3`. -/
theorem multiRankPrime_isobaric_gl3_eq_gl1_add_gl2_degree :
    isobaricTotalDegree multiRankPrimeSatakeFamily (Finsupp.single 2 1) = 3 ∧
      isobaricTotalDegree multiRankPrimeSatakeFamily
        (Finsupp.single 0 1 + Finsupp.single 1 1) = 3 := by
  rw [isobaricTotalDegree_add, isobaricTotalDegree_single_one, isobaricTotalDegree_single_one,
    isobaricTotalDegree_single_one]
  exact ⟨rfl, rfl⟩

/-! #### 4.3 Ramified-Conductor Satake Family over `ℕ` with `badLocus π = Finset.range π` -/

/-- Concrete `SatakeFamily` over `(ℕ, ℕ)` with ramified locus `badLocus π = Finset.range π`
for `π ≥ 1`, degenerate `{0}` local multiset at ramified places `v < π`, and `(π + 1)`-fold
real Satake multiset `Multiset.replicate (π + 1) (v + 1)` outside `Finset.range π`. -/
def ramifiedConductorSatakeFamily : SatakeFamily ℕ ℕ where
  degreeOf π := π + 1
  degreeOf_pos π := Nat.succ_pos π
  dualOf π := π
  dualOf_involutive _ := rfl
  badLocus π := Finset.range π
  localSatake π v := if v < π then {0} else Multiset.replicate (π + 1) ((v + 1 : ℕ) : ℂ)
  card_localSatake π v hv := by
    have hnotlt : ¬ v < π := by simpa only [Finset.mem_range] using hv
    simp [hnotlt]
  zero_not_mem_localSatake π v hv hmem := by
    have hnotlt : ¬ v < π := by simpa only [Finset.mem_range] using hv
    simp only [hnotlt, ↓reduceIte, Multiset.mem_replicate] at hmem
    exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero v) hmem.2.symm
  dual_localSatake π v hv := by
    have hnotlt : ¬ v < π := by simpa only [Finset.mem_range] using hv
    simp [hnotlt]
  badLocus_dual _ := rfl

/-- The ramified locus of `ramifiedConductorSatakeFamily` at `π` is `Finset.range π`. -/
@[scoped simp] theorem ramifiedConductor_badLocus_eq_range (π : ℕ) :
    ramifiedConductorSatakeFamily.badLocus π = Finset.range π := rfl
/-- For every `π ≥ 1`, `ramifiedConductorSatakeFamily.badLocus π` is non-empty. -/
theorem ramifiedConductor_badLocus_nonempty {π : ℕ} (hπ : 1 ≤ π) :
    (ramifiedConductorSatakeFamily.badLocus π).Nonempty := ⟨0, Finset.mem_range.mpr hπ⟩

/-- At any ramified place `v ∈ ramifiedConductorSatakeFamily.badLocus π`, `(0 : ℂ)` occurs in
`localSatake π v`, demonstrating that `v ∉ badLocus π` is indispensable. -/
theorem ramifiedConductor_zero_mem_at_bad_place {π v : ℕ}
    (hv : v ∈ ramifiedConductorSatakeFamily.badLocus π) :
    (0 : ℂ) ∈ ramifiedConductorSatakeFamily.localSatake π v := by
  have hlt : v < π := Finset.mem_range.mp hv
  simp [ramifiedConductorSatakeFamily, hlt]

/-- At any ramified place `v ∈ badLocus π` with `1 ≤ π`, the local Satake cardinality drops
strictly below `degreeOf π` (`1 < π + 1`). -/
theorem ramifiedConductor_card_drop_at_bad_place {π v : ℕ} (hπ : 1 ≤ π)
    (hv : v ∈ ramifiedConductorSatakeFamily.badLocus π) :
    (ramifiedConductorSatakeFamily.localSatake π v).card ≠
      ramifiedConductorSatakeFamily.degreeOf π := by
  have hlt : v < π := Finset.mem_range.mp hv
  simp only [ramifiedConductorSatakeFamily, hlt, ↓reduceIte, Multiset.card_singleton]
  omega

/-- Despite arbitrarily large finite ramified loci `Finset.range π`, cofinite Satake agreement on
`ramifiedConductorSatakeFamily` over `ℕ` uniquely determines `π`. -/
theorem ramifiedConductor_agreeCofinitely_localSatake_iff_eq {π₁ π₂ : ℕ} :
    AgreeCofinitely (ramifiedConductorSatakeFamily.localSatake π₁)
      (ramifiedConductorSatakeFamily.localSatake π₂) ↔ π₁ = π₂ :=
  ⟨fun h => Nat.succ.inj (ramifiedConductorSatakeFamily.degreeOf_eq_of_agreeCofinitely h),
    fun h => h ▸ AgreeCofinitely.refl _⟩

/-! #### 4.4 Finite-Place Sharpness Counterexample on `Place = Fin 3` -/

/-- Everywhere-unramified `SatakeFamily` over the **finite** 3-element place type `Place = Fin 3`
whose two constituents `false` and `true` have distinct degrees `1` and `2`. -/
def finitePlaceSatakeFamily : SatakeFamily (Fin 3) Bool where
  degreeOf b := if b then 2 else 1
  degreeOf_pos b := Bool.rec Nat.zero_lt_one (Nat.zero_lt_succ 1) b
  dualOf b := b
  dualOf_involutive _ := rfl
  badLocus _ := ∅
  localSatake b _ := if b then {1, 1} else {1}
  card_localSatake b _ _ := Bool.rec rfl rfl b
  zero_not_mem_localSatake b _ _ := by
    cases b
    · simp
    · simp
  dual_localSatake b _ _ := by
    cases b
    · simp
    · simp
  badLocus_dual _ := rfl

/-- Over `Fin 3`, the rank-`1` constituent `false` and rank-`2` constituent `true` of
`finitePlaceSatakeFamily` agree cofinitely because every subset of `Fin 3` is finite. -/
theorem finitePlace_agreeCofinitely_false_true :
    AgreeCofinitely (finitePlaceSatakeFamily.localSatake false)
      (finitePlaceSatakeFamily.localSatake true) := agreeCofinitely_of_finite _ _

/-- **Sharpness of `[Infinite Place]`**: on the finite place type `Fin 3`, two distinct
everywhere-unramified constituents `false ≠ true` satisfy `degreeOf false = 1 ≠ 2 = degreeOf true`
while still satisfying `AgreeCofinitely`, refuting cross-degree rank rigidity without
`[Infinite Place]`. -/
theorem finitePlace_counterexample_cross_degree :
    false ≠ true ∧
      finitePlaceSatakeFamily.degreeOf false = 1 ∧
      finitePlaceSatakeFamily.degreeOf true = 2 ∧
      finitePlaceSatakeFamily.degreeOf false ≠ finitePlaceSatakeFamily.degreeOf true ∧
      AgreeCofinitely (finitePlaceSatakeFamily.localSatake false)
        (finitePlaceSatakeFamily.localSatake true) :=
  ⟨Bool.false_ne_true, rfl, rfl, by decide, finitePlace_agreeCofinitely_false_true⟩

/-- Existential form of the finite-place cross-degree counterexample on `Fin 3`. -/
theorem exists_finitePlace_cross_degree_agreeCofinitely :
    ∃ (F : SatakeFamily (Fin 3) Bool) (π₁ π₂ : Bool),
      π₁ ≠ π₂ ∧ F.degreeOf π₁ = 1 ∧ F.degreeOf π₂ = 2 ∧
      AgreeCofinitely (F.localSatake π₁) (F.localSatake π₂) :=
  ⟨finitePlaceSatakeFamily, false, true, Bool.false_ne_true, rfl, rfl,
    finitePlace_agreeCofinitely_false_true⟩

end ConcreteFamiliesAndSharpness

end Automorphic.CofiniteSatakeRigidity
