/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Topology.Algebra.IsUniformGroup.Basic
public import Mathlib.Topology.Algebra.Nonarchimedean.Basic
public import Mathlib.Topology.Algebra.UniformFilterBasis

/-!
# Descending Subgroup Filtration Completions

Completeness predicates for descending subgroup filtrations `F : ℕ → AddSubgroup M`, the
inverse-limit completion `AddSubgroup.FiltrationCompletion`, its nonarchimedean complete Hausdorff
group topology and uniformity, functoriality, universal lifting, a quotient completeness bridge,
and concrete witnesses on `ℤ`. All results are proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `AddSubgroup.IsFiltrationHausdorff`, `AddSubgroup.IsFiltrationPrecomplete`,
  `AddSubgroup.IsFiltrationComplete`: separatedness, Cauchy precompleteness, and completeness for
  subgroup filtrations `F : ℕ → AddSubgroup M`.
* `AddSubgroup.filtrationCompletionSubgroup`, `AddSubgroup.FiltrationCompletion`: the subgroup of
  compatible sequences in `∀ n, M ⧸ F n` and the resulting inverse-limit completion.
* `AddSubgroup.FiltrationCompletion.proj`, `AddSubgroup.FiltrationCompletion.toCompletion`,
  `AddSubgroup.FiltrationCompletion.kerProj`: level projections, canonical homomorphism from `M`,
  and filtration kernels on `FiltrationCompletion`.
* `AddSubgroup.equivFiltrationCompletion`: algebraic isomorphism `M ≃+ FiltrationCompletion F hF`
  for a complete filtration.
* `AddSubgroup.FiltrationCompletion.addGroupFilterBasis`,
  `AddSubgroup.FiltrationCompletion.quotKerProjEquiv`, `AddSubgroup.FiltrationCompletion.map`,
  `AddSubgroup.FiltrationCompletion.lift`: group filter basis inducing the completion topology,
  quotient identification `FiltrationCompletion F hF ⧸ kerProj n ≃+ M ⧸ F n`, functoriality, and
  the universal lift into any complete filtration.

## Main results

* `AddSubgroup.isFiltrationComplete_of_addEquiv`: invariance of filtration completeness under
  filtration-preserving additive group isomorphisms.
* `AddSubgroup.FiltrationCompletion.toCompletion_injective_iff`,
  `AddSubgroup.FiltrationCompletion.toCompletion_surjective_iff`,
  `AddSubgroup.FiltrationCompletion.toCompletion_bijective_iff`: algebraic equivalences relating
  `toCompletion` to Hausdorffness, precompleteness, and completeness of `F`.
* `AddSubgroup.FiltrationCompletion.hasBasis_nhds_zero_kerProj`,
  `AddSubgroup.FiltrationCompletion.instNonarchimedeanAddGroup`,
  `AddSubgroup.FiltrationCompletion.instFirstCountableTopology`,
  `AddSubgroup.FiltrationCompletion.instT2Space`,
  `AddSubgroup.FiltrationCompletion.instCompleteSpace`,
  `AddSubgroup.FiltrationCompletion.denseRange_toCompletion`,
  `AddSubgroup.FiltrationCompletion.instIsFiltrationCompleteKerProj`: topological and uniform
  properties of `FiltrationCompletion`, dense image of `M`, and completeness of `(kerProj n)`.
* `AddSubgroup.FiltrationCompletion.uniformContinuous_map`,
  `AddSubgroup.FiltrationCompletion.continuous_map`,
  `AddSubgroup.FiltrationCompletion.lift_toCompletion`,
  `AddSubgroup.FiltrationCompletion.lift_mem_of_mem_kerProj`,
  `AddSubgroup.FiltrationCompletion.lift_unique`: uniform continuity of `map` and existence and
  uniqueness of universal lifts.
* `QuotientAddGroup.hasBasis_nhds_zero_map`,
  `QuotientAddGroup.isFiltrationComplete_of_basis`: Bourbaki quotient completeness bridge for
  closed subgroups of complete first-countable uniform abelian groups.
* `AddSubgroup.isFiltrationHausdorff_zmultiples_two_pow`,
  `AddSubgroup.not_isFiltrationPrecomplete_zmultiples_two_pow`,
  `AddSubgroup.not_isFiltrationHausdorff_top_int`,
  `AddSubgroup.nontrivial_filtrationCompletion_zmultiples_two_pow`,
  `AddSubgroup.completeSpace_filtrationCompletion_zmultiples_two_pow`: positive and negative
  witnesses on `ℤ` and its `2`-adic completion.

## References

* N. Bourbaki, *Elements of Mathematics. General Topology. Part 1*, Hermann, Paris; Addison-Wesley,
  Reading, MA, 1966, `Zbl 0301.54001`, `MR205210`.
* L. Ribes and P. Zalesskii, *Profinite Groups*, Springer-Verlag, Berlin, 2010.
* A. V. Arhangel'skii and M. Tkachenko, *Topological Groups and Related Structures*, Atlantis
  Press, 2008, `doi:10.2991/978-94-91216-35-0`.

## Tags

subgroup filtration, inverse limit, completion, nonarchimedean topological group, Bourbaki
-/

open Filter Set Topology
open scoped Uniformity

public section

namespace AddSubgroup

section Predicates
universe u v
variable {M : Type u} [AddCommGroup M]

/-- A filtration `F : ℕ → AddSubgroup M` is *Hausdorff* if `⋂ n, F n = {0}`. -/
@[expose]
def IsFiltrationHausdorff (F : ℕ → AddSubgroup M) : Prop :=
  ∀ x : M, (∀ n : ℕ, x ∈ F n) → x = 0

/-- Definitional expansion of `AddSubgroup.IsFiltrationHausdorff`. -/
lemma isFiltrationHausdorff_def (F : ℕ → AddSubgroup M) :
    IsFiltrationHausdorff F = ∀ x : M, (∀ n : ℕ, x ∈ F n) → x = 0 := rfl

/-- Characterization of `AddSubgroup.IsFiltrationHausdorff`. -/
theorem isFiltrationHausdorff_iff (F : ℕ → AddSubgroup M) :
    IsFiltrationHausdorff F ↔ ∀ x : M, (∀ n : ℕ, x ∈ F n) → x = 0 := Iff.rfl

/-- In a Hausdorff filtration, elements congruent modulo every `F n` are equal. -/
theorem IsFiltrationHausdorff.eq_of_sub_mem {F : ℕ → AddSubgroup M}
    (hF : IsFiltrationHausdorff F) {x y : M} (h : ∀ n : ℕ, x - y ∈ F n) : x = y :=
  sub_eq_zero.mp (hF (x - y) h)

/-- A filtration `F : ℕ → AddSubgroup M` is *precomplete* if every `F`-Cauchy sequence
converges. -/
@[expose]
def IsFiltrationPrecomplete (F : ℕ → AddSubgroup M) : Prop :=
  ∀ s : ℕ → M, (∀ {m n : ℕ}, m ≤ n → s n - s m ∈ F m) →
    ∃ L : M, ∀ n : ℕ, L - s n ∈ F n

/-- Definitional expansion of `AddSubgroup.IsFiltrationPrecomplete`. -/
lemma isFiltrationPrecomplete_def (F : ℕ → AddSubgroup M) :
    IsFiltrationPrecomplete F = (∀ s : ℕ → M,
      (∀ {m n : ℕ}, m ≤ n → s n - s m ∈ F m) → ∃ L : M, ∀ n : ℕ, L - s n ∈ F n) := rfl

/-- Characterization of `AddSubgroup.IsFiltrationPrecomplete`. -/
theorem isFiltrationPrecomplete_iff (F : ℕ → AddSubgroup M) :
    IsFiltrationPrecomplete F ↔ ∀ s : ℕ → M,
      (∀ {m n : ℕ}, m ≤ n → s n - s m ∈ F m) → ∃ L : M, ∀ n : ℕ, L - s n ∈ F n := Iff.rfl

/-- A sequence `F : ℕ → AddSubgroup M` is *complete* if it is Hausdorff and precomplete. -/
class IsFiltrationComplete (F : ℕ → AddSubgroup M) : Prop where
  /-- The filtration has trivial intersection. -/
  haus : IsFiltrationHausdorff F
  /-- Every filtration-Cauchy sequence has a limit. -/
  prec : IsFiltrationPrecomplete F

/-- Characterization of `AddSubgroup.IsFiltrationComplete`. -/
theorem isFiltrationComplete_iff (F : ℕ → AddSubgroup M) :
    IsFiltrationComplete F ↔ IsFiltrationHausdorff F ∧ IsFiltrationPrecomplete F :=
  ⟨fun h ↦ ⟨h.haus, h.prec⟩, fun h ↦ ⟨h.1, h.2⟩⟩

/-- Unfolded characterization of `AddSubgroup.IsFiltrationComplete`. -/
lemma isFiltrationComplete_def (F : ℕ → AddSubgroup M) :
    IsFiltrationComplete F ↔ (∀ x : M, (∀ n : ℕ, x ∈ F n) → x = 0) ∧ (∀ s : ℕ → M,
      (∀ {m n : ℕ}, m ≤ n → s n - s m ∈ F m) → ∃ L : M, ∀ n : ℕ, L - s n ∈ F n) :=
  isFiltrationComplete_iff F

/-- Transfer `IsFiltrationHausdorff` along an `AddEquiv` preserving filtration membership. -/
theorem isFiltrationHausdorff_of_addEquiv {N : Type v} [AddCommGroup N]
    {F : ℕ → AddSubgroup M} {G : ℕ → AddSubgroup N} (e : M ≃+ N)
    (hF : IsFiltrationHausdorff F) (hFG : ∀ n x, x ∈ F n ↔ e x ∈ G n) :
    IsFiltrationHausdorff G := fun y hy ↦ by
  simpa using congrArg e (hF (e.symm y) fun n ↦ (hFG n (e.symm y)).mpr (by simpa using hy n))

/-- Transfer `IsFiltrationPrecomplete` along an `AddEquiv` preserving filtration membership. -/
theorem isFiltrationPrecomplete_of_addEquiv {N : Type v} [AddCommGroup N]
    {F : ℕ → AddSubgroup M} {G : ℕ → AddSubgroup N} (e : M ≃+ N)
    (hF : IsFiltrationPrecomplete F) (hFG : ∀ n x, x ∈ F n ↔ e x ∈ G n) :
    IsFiltrationPrecomplete G := fun s hs ↦ by
  obtain ⟨L, hL⟩ := hF (fun n ↦ e.symm (s n)) fun {m n} hmn ↦
    (hFG m _).mpr (by simpa [map_sub] using hs hmn)
  exact ⟨e L, fun n ↦ by simpa [map_sub] using (hFG n (L - e.symm (s n))).mp (hL n)⟩

/-- Transfer `IsFiltrationComplete` along an `AddEquiv` preserving filtration membership. -/
theorem isFiltrationComplete_of_addEquiv {N : Type v} [AddCommGroup N]
    {F : ℕ → AddSubgroup M} {G : ℕ → AddSubgroup N} (e : M ≃+ N)
    [IsFiltrationComplete F] (hFG : ∀ n x, x ∈ F n ↔ e x ∈ G n) : IsFiltrationComplete G :=
  ⟨isFiltrationHausdorff_of_addEquiv e IsFiltrationComplete.haus hFG,
    isFiltrationPrecomplete_of_addEquiv e IsFiltrationComplete.prec hFG⟩
end Predicates

section Completion
universe u v
variable {M : Type u} [AddCommGroup M]

/-- The subgroup of `∀ n, M ⧸ F n` of sequences compatible with transition maps along `hF`. -/
@[expose]
def filtrationCompletionSubgroup (F : ℕ → AddSubgroup M) (hF : Antitone F) :
    AddSubgroup (∀ n, M ⧸ F n) where
  carrier := { x : ∀ n, M ⧸ F n | ∀ {m n : ℕ} (h : m ≤ n),
    QuotientAddGroup.map (F n) (F m) (AddMonoidHom.id M) (hF h) (x n) = x m }
  zero_mem' := fun {_ _ _} ↦ map_zero _
  add_mem' := fun ha hb _ _ h ↦ by simp only [Pi.add_apply, map_add, ha h, hb h]
  neg_mem' := fun ha _ _ h ↦ by simp only [Pi.neg_apply, map_neg, ha h]

/-- Membership characterization for `filtrationCompletionSubgroup`. -/
lemma mem_filtrationCompletionSubgroup_iff {F : ℕ → AddSubgroup M} {hF : Antitone F}
    {x : ∀ n, M ⧸ F n} : x ∈ filtrationCompletionSubgroup F hF ↔
      ∀ {m n : ℕ} (h : m ≤ n),
        QuotientAddGroup.map (F n) (F m) (AddMonoidHom.id M) (hF h) (x n) = x m := Iff.rfl

/-- The completion of `M` with respect to an antitone sequence `F : ℕ → AddSubgroup M`. -/
abbrev FiltrationCompletion (F : ℕ → AddSubgroup M) (hF : Antitone F) :=
  ↥(filtrationCompletionSubgroup F hF)

namespace FiltrationCompletion
variable {F : ℕ → AddSubgroup M} {hF : Antitone F}

/-- The canonical projection `FiltrationCompletion F hF →+ M ⧸ F n`. -/
@[expose]
def proj (n : ℕ) : FiltrationCompletion F hF →+ M ⧸ F n :=
  (Pi.evalAddMonoidHom (fun n ↦ M ⧸ F n) n).comp (filtrationCompletionSubgroup F hF).subtype

/-- Evaluation of `proj n`. -/
theorem proj_apply (n : ℕ) (x : FiltrationCompletion F hF) : proj n x = x.1 n := rfl

/-- Compatibility of `proj` with quotient transition maps. -/
@[simp]
theorem proj_compatible {m n : ℕ} (h : m ≤ n) (x : FiltrationCompletion F hF) :
    QuotientAddGroup.map (F n) (F m) (AddMonoidHom.id M) (hF h) (proj n x) = proj m x := x.2 h

/-- Elements of `FiltrationCompletion F hF` are determined by all their projections. -/
@[ext]
theorem ext {x y : FiltrationCompletion F hF} (h : ∀ n : ℕ, proj n x = proj n y) : x = y :=
  Subtype.ext (funext h)

/-- Canonical homomorphism `M →+ FiltrationCompletion F hF`. -/
@[expose]
def toCompletion : M →+ FiltrationCompletion F hF where
  toFun a := ⟨fun n ↦ (a : M ⧸ F n), fun {_ _ _} ↦ rfl⟩
  map_zero' := ext fun _ ↦ rfl
  map_add' _ _ := ext fun _ ↦ rfl

/-- Evaluating `proj n` on `toCompletion a` yields the coset of `a`. -/
@[simp, grind =]
theorem proj_toCompletion (n : ℕ) (a : M) :
    proj n (toCompletion (F := F) (hF := hF) a) = (a : M ⧸ F n) := rfl

/-- Every projection `proj n` is surjective. -/
theorem proj_surjective (n : ℕ) : Function.Surjective (proj (F := F) (hF := hF) n) := fun q ↦ by
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective q
  exact ⟨toCompletion a, rfl⟩

/-- The `n`-th filtration kernel `(proj n).ker` on `FiltrationCompletion F hF`. -/
@[expose]
def kerProj (n : ℕ) : AddSubgroup (FiltrationCompletion F hF) := (proj (F := F) (hF := hF) n).ker

/-- Membership in `kerProj n` means vanishing under `proj n`. -/
@[simp, grind =]
theorem mem_kerProj_iff (n : ℕ) (x : FiltrationCompletion F hF) :
    x ∈ kerProj n ↔ proj n x = 0 := Iff.rfl

/-- The filtration kernels `kerProj` form a descending sequence of subgroups. -/
theorem antitone_kerProj : Antitone (kerProj (F := F) (hF := hF)) := fun _ _ hmn x hx ↦ by
  rw [mem_kerProj_iff] at hx ⊢
  rw [← proj_compatible hmn x, hx, map_zero]

/-- `toCompletion a` lies in `kerProj n` if and only if `a ∈ F n`. -/
theorem toCompletion_mem_kerProj_iff (n : ℕ) (a : M) :
    toCompletion (F := F) (hF := hF) a ∈ kerProj n ↔ a ∈ F n := by
  simp [mem_kerProj_iff, QuotientAddGroup.eq_zero_iff]

/-- The kernel of `toCompletion` equals `⨅ n, F n`. -/
theorem ker_toCompletion : (toCompletion (F := F) (hF := hF)).ker = ⨅ n : ℕ, F n := by
  ext a
  simp [AddSubgroup.mem_iInf, QuotientAddGroup.eq_zero_iff, FiltrationCompletion.ext_iff]

/-- `toCompletion` is injective if and only if `F` is Hausdorff. -/
theorem toCompletion_injective_iff :
    Function.Injective (toCompletion (F := F) (hF := hF)) ↔ IsFiltrationHausdorff F := by
  rw [injective_iff_map_eq_zero]
  exact ⟨fun h x hx ↦ h x (ext fun n ↦ (QuotientAddGroup.eq_zero_iff _).mpr (hx n)),
    fun h x hx ↦ h x fun n ↦ (QuotientAddGroup.eq_zero_iff _).mp (congrArg (proj n) hx)⟩

/-- Precompleteness of `F` implies surjectivity of `toCompletion`. -/
theorem toCompletion_surjective_of_isFiltrationPrecomplete (hprec : IsFiltrationPrecomplete F) :
    Function.Surjective (toCompletion (F := F) (hF := hF)) := fun x ↦ by
  choose s hs using fun n ↦ QuotientAddGroup.mk_surjective (proj n x)
  obtain ⟨L, hL⟩ := hprec s fun {m n} hmn ↦ by
    rw [← QuotientAddGroup.eq_iff_sub_mem]
    have hcomp := proj_compatible hmn x
    rwa [← hs n, ← hs m] at hcomp
  refine ⟨L, ext fun n ↦ ?_⟩
  rw [proj_toCompletion, ← hs n, QuotientAddGroup.eq_iff_sub_mem]
  exact hL n

/-- `toCompletion` is surjective if and only if `F` is precomplete. -/
theorem toCompletion_surjective_iff :
    Function.Surjective (toCompletion (F := F) (hF := hF)) ↔ IsFiltrationPrecomplete F := by
  refine ⟨fun hsurj s hs ↦ ?_, toCompletion_surjective_of_isFiltrationPrecomplete⟩
  let x : FiltrationCompletion F hF := ⟨fun n ↦ (s n : M ⧸ F n), fun {m n} hmn ↦
    QuotientAddGroup.eq_iff_sub_mem.mpr (hs hmn)⟩
  obtain ⟨L, hL⟩ := hsurj x
  exact ⟨L, fun n ↦ QuotientAddGroup.eq_iff_sub_mem.mp (congrArg (proj n) hL)⟩

/-- `toCompletion` is bijective if and only if `F` is complete. -/
theorem toCompletion_bijective_iff :
    Function.Bijective (toCompletion (F := F) (hF := hF)) ↔ IsFiltrationComplete F := by
  rw [Function.Bijective, toCompletion_injective_iff, toCompletion_surjective_iff,
    isFiltrationComplete_iff]
end FiltrationCompletion

/-- Canonical isomorphism `M ≃+ FiltrationCompletion F hF` for a complete filtration. -/
@[expose]
noncomputable def equivFiltrationCompletion (F : ℕ → AddSubgroup M) (hF : Antitone F)
    [IsFiltrationComplete F] : M ≃+ FiltrationCompletion F hF :=
  AddEquiv.ofBijective FiltrationCompletion.toCompletion
    (FiltrationCompletion.toCompletion_bijective_iff.mpr inferInstance)

/-- Applying `equivFiltrationCompletion` agrees with `FiltrationCompletion.toCompletion`. -/
@[simp]
theorem equivFiltrationCompletion_apply (F : ℕ → AddSubgroup M) (hF : Antitone F)
    [IsFiltrationComplete F] (a : M) :
    equivFiltrationCompletion F hF a = FiltrationCompletion.toCompletion a := rfl

/-- Applying `toCompletion` to `(equivFiltrationCompletion F hF).symm x` gives `x`. -/
@[simp]
theorem toCompletion_equivFiltrationCompletion_symm (F : ℕ → AddSubgroup M) (hF : Antitone F)
    [IsFiltrationComplete F] (x : FiltrationCompletion F hF) :
    FiltrationCompletion.toCompletion ((equivFiltrationCompletion F hF).symm x) = x :=
  (equivFiltrationCompletion F hF).apply_symm_apply x

namespace FiltrationCompletion
variable {F : ℕ → AddSubgroup M} {hF : Antitone F}

/-- The `AddGroupFilterBasis` on `FiltrationCompletion F hF` generated by `kerProj n`. -/
@[expose, instance_reducible]
def addGroupFilterBasis : AddGroupFilterBasis (FiltrationCompletion F hF) where
  sets := { U | ∃ n : ℕ, U = (kerProj (F := F) (hF := hF) n : Set _) }
  nonempty := ⟨_, 0, rfl⟩
  inter_sets := by
    rintro _ _ ⟨m, rfl⟩ ⟨n, rfl⟩
    exact ⟨_, ⟨max m n, rfl⟩, Set.subset_inter
      (antitone_kerProj (le_max_left m n)) (antitone_kerProj (le_max_right m n))⟩
  zero' := by rintro _ ⟨n, rfl⟩; exact (kerProj n).zero_mem
  add' := by
    rintro _ ⟨n, rfl⟩
    exact ⟨_, ⟨n, rfl⟩, fun _ ⟨_, ha, _, hb, h⟩ ↦ h ▸ (kerProj n).add_mem ha hb⟩
  neg' := by rintro _ ⟨n, rfl⟩; exact ⟨_, ⟨n, rfl⟩, fun _ hx ↦ (kerProj n).neg_mem hx⟩
  conj' := by
    rintro x₀ _ ⟨n, rfl⟩
    exact ⟨_, ⟨n, rfl⟩, fun x hx ↦ by simpa [add_assoc, add_neg_cancel_comm] using hx⟩

/-- Membership characterization for `addGroupFilterBasis`. -/
theorem mem_addGroupFilterBasis_iff {U : Set (FiltrationCompletion F hF)} :
    U ∈ addGroupFilterBasis (F := F) (hF := hF) ↔
      ∃ n : ℕ, U = (kerProj (F := F) (hF := hF) n : Set _) := Iff.rfl

/-- The linear group topology on `FiltrationCompletion F hF` induced by `addGroupFilterBasis`. -/
@[instance_reducible]
instance (priority := 200) instTopologicalSpace : TopologicalSpace (FiltrationCompletion F hF) :=
  (addGroupFilterBasis (F := F) (hF := hF)).topology

/-- `FiltrationCompletion F hF` is a topological additive group. -/
instance (priority := 200) instIsTopologicalAddGroup :
    IsTopologicalAddGroup (FiltrationCompletion F hF) :=
  (addGroupFilterBasis (F := F) (hF := hF)).isTopologicalAddGroup

/-- The canonical right uniformity on `FiltrationCompletion F hF`. -/
@[instance_reducible]
instance (priority := 200) instUniformSpace : UniformSpace (FiltrationCompletion F hF) :=
  IsTopologicalAddGroup.rightUniformSpace (FiltrationCompletion F hF)

/-- `FiltrationCompletion F hF` is a uniform additive group. -/
instance (priority := 200) instIsUniformAddGroup : IsUniformAddGroup (FiltrationCompletion F hF) :=
  isUniformAddGroup_of_addCommGroup

/-- Neighborhoods of `0` in `FiltrationCompletion F hF` have basis `kerProj n`. -/
theorem hasBasis_nhds_zero_kerProj : (𝓝 (0 : FiltrationCompletion F hF)).HasBasis
    (fun _ : ℕ ↦ True) (fun n ↦ (kerProj (F := F) (hF := hF) n : Set _)) :=
  ⟨fun s ↦ by
    rw [(addGroupFilterBasis (F := F) (hF := hF)).nhds_zero_hasBasis.mem_iff]
    refine ⟨fun ⟨_, hV, hVs⟩ ↦ ?_, fun ⟨n, _, hn⟩ ↦ ?_⟩
    · obtain ⟨n, hn⟩ := mem_addGroupFilterBasis_iff.mp hV; exact ⟨n, trivial, hn ▸ hVs⟩
    · exact ⟨(kerProj (F := F) (hF := hF) n : Set _), ⟨n, rfl⟩, by simpa using hn⟩⟩

/-- Each filtration kernel `kerProj n` is open in `FiltrationCompletion F hF`. -/
theorem kerProj_isOpen (n : ℕ) :
    IsOpen (kerProj (F := F) (hF := hF) n : Set (FiltrationCompletion F hF)) :=
  AddSubgroup.isOpen_of_mem_nhds _ (hasBasis_nhds_zero_kerProj.mem_of_mem trivial)

/-- Each filtration kernel `kerProj n` is closed in `FiltrationCompletion F hF`. -/
theorem kerProj_isClosed (n : ℕ) :
    IsClosed (kerProj (F := F) (hF := hF) n : Set (FiltrationCompletion F hF)) :=
  AddSubgroup.isClosed_of_isOpen _ (kerProj_isOpen n)

/-- `FiltrationCompletion F hF` is a nonarchimedean additive group. -/
instance instNonarchimedeanAddGroup : NonarchimedeanAddGroup (FiltrationCompletion F hF) where
  is_nonarchimedean _ hU := by
    obtain ⟨n, -, hn⟩ := hasBasis_nhds_zero_kerProj.mem_iff.mp hU
    exact ⟨⟨kerProj n, kerProj_isOpen n⟩, hn⟩

/-- The neighborhood filter of `0` in `FiltrationCompletion F hF` is countably generated. -/
instance instNhdsZeroIsCountablyGenerated :
    (𝓝 (0 : FiltrationCompletion F hF)).IsCountablyGenerated :=
  hasBasis_nhds_zero_kerProj.isCountablyGenerated

/-- `FiltrationCompletion F hF` is first countable. -/
instance instFirstCountableTopology : FirstCountableTopology (FiltrationCompletion F hF) := by
  have _instCG : (𝓤 (FiltrationCompletion F hF)).IsCountablyGenerated :=
    IsUniformAddGroup.uniformity_countably_generated
  exact UniformSpace.firstCountableTopology _

/-- `FiltrationCompletion F hF` is Hausdorff. -/
instance instT2Space : T2Space (FiltrationCompletion F hF) := by
  rw [(addGroupFilterBasis (F := F) (hF := hF)).t2Space_iff_sInter_subset rfl]
  intro x hx
  rw [Set.mem_singleton_iff]
  ext n
  exact hx _ ⟨n, rfl⟩

/-- Every element of `FiltrationCompletion F hF` is approximated in `kerProj n` by `M`. -/
theorem forall_exists_sub_toCompletion_mem_kerProj (x : FiltrationCompletion F hF) (n : ℕ) :
    ∃ m : M, x - toCompletion (F := F) (hF := hF) m ∈ kerProj n := by
  obtain ⟨m, hm⟩ := QuotientAddGroup.mk_surjective (proj n x)
  exact ⟨m, by rw [mem_kerProj_iff, map_sub, proj_toCompletion, hm, sub_self]⟩

/-- The image of `toCompletion` is dense in `FiltrationCompletion F hF`. -/
theorem denseRange_toCompletion : DenseRange (toCompletion (F := F) (hF := hF)) := by
  refine dense_iff_inter_open.mpr fun U hU ⟨x, hxU⟩ ↦ ?_
  have hU0 : (fun y ↦ x + y) ⁻¹' U ∈ 𝓝 (0 : FiltrationCompletion F hF) :=
    (continuous_const_add x).continuousAt.preimage_mem_nhds (by simpa using hU.mem_nhds hxU)
  obtain ⟨n, -, hn⟩ := hasBasis_nhds_zero_kerProj.mem_iff.mp hU0
  obtain ⟨m, hm⟩ := forall_exists_sub_toCompletion_mem_kerProj x n
  have hneg : toCompletion (F := F) (hF := hF) m - x ∈ kerProj n := by
    rw [← neg_sub]
    exact (kerProj n).neg_mem hm
  exact ⟨toCompletion m, by simpa using hn hneg, m, rfl⟩

/-- `FiltrationCompletion F hF` is complete as a uniform space. -/
instance instCompleteSpace : CompleteSpace (FiltrationCompletion F hF) where
  complete {ℱ} hℱ := by
    -- Step 1: Choose `kerProj n`-small sets `S n ∈ ℱ` and points `x n ∈ S n`.
    have hC := (addGroupFilterBasis (F := F) (hF := hF)).cauchy_iff.mp hℱ
    choose S hSmem hSdiff using fun n ↦ hC.2 (kerProj (F := F) (hF := hF) n : Set _) ⟨n, rfl⟩
    choose x hxS using fun n ↦ hℱ.1.nonempty_of_mem (hSmem n)
    refine ⟨⟨fun n ↦ proj n (x n), fun {m n} h ↦ ?_⟩, fun U hU ↦ ?_⟩
    -- Step 2: Check compatibility of `(proj n (x n))` using `z ∈ S m ∩ S n`.
    · obtain ⟨z, hzm, hzn⟩ := hℱ.1.nonempty_of_mem (Filter.inter_mem (hSmem m) (hSmem n))
      have hzm' : proj m z = proj m (x m) :=
        sub_eq_zero.mp (by simpa [← map_sub] using hSdiff m (x m) (hxS m) z hzm)
      have hzn' : proj n z = proj n (x n) :=
        sub_eq_zero.mp (by simpa [← map_sub] using hSdiff n (x n) (hxS n) z hzn)
      dsimp only
      rw [← hzn', proj_compatible h z, hzm']
    -- Step 3: Show `ℱ` converges to `⟨fun n ↦ proj n (x n), _⟩`.
    · obtain ⟨V, hV, hVU⟩ :=
        ((addGroupFilterBasis (F := F) (hF := hF)).nhds_hasBasis _).mem_iff.mp hU
      obtain ⟨n, rfl⟩ := mem_addGroupFilterBasis_iff.mp hV
      refine Filter.mem_of_superset (hSmem n) fun y hy ↦ hVU ⟨y - _, ?_, add_sub_cancel _ y⟩
      simpa [mem_kerProj_iff, sub_eq_zero, proj_apply] using hSdiff n (x n) (hxS n) y hy

/-- The kernel filtration `kerProj` on `FiltrationCompletion F hF` is complete. -/
instance instIsFiltrationCompleteKerProj : IsFiltrationComplete (kerProj (F := F) (hF := hF)) where
  haus _ hx := ext fun n ↦ hx n
  prec s hs := ⟨⟨fun n ↦ proj n (s n), fun h ↦ by
    rw [proj_compatible h (s _)]
    exact sub_eq_zero.mp (by simpa [← map_sub] using hs h)⟩,
    fun n ↦ by simp [mem_kerProj_iff, proj_apply]⟩

/-- `(FiltrationCompletion F hF) ⧸ kerProj n` is canonically isomorphic to `M ⧸ F n`. -/
@[expose]
noncomputable def quotKerProjEquiv (n : ℕ) :
    (FiltrationCompletion F hF) ⧸ kerProj (F := F) (hF := hF) n ≃+ M ⧸ F n :=
  QuotientAddGroup.quotientKerEquivOfSurjective (proj n) (proj_surjective n)

/-- Applying `quotKerProjEquiv n` to a quotient class computes `proj n`. -/
@[simp]
theorem quotKerProjEquiv_mk (n : ℕ) (x : FiltrationCompletion F hF) :
    quotKerProjEquiv (F := F) (hF := hF) n (x : (FiltrationCompletion F hF) ⧸ kerProj n) =
      proj n x := rfl

/-- Applying `(quotKerProjEquiv n).symm` to `(a : M ⧸ F n)` gives `toCompletion a`. -/
@[simp]
theorem quotKerProjEquiv_symm_mk (n : ℕ) (a : M) :
    (quotKerProjEquiv (F := F) (hF := hF) n).symm (a : M ⧸ F n) =
      (toCompletion (F := F) (hF := hF) a : (FiltrationCompletion F hF) ⧸ kerProj n) := by
  apply (quotKerProjEquiv n).injective
  simp

/-- Functoriality of `FiltrationCompletion`: `f : M →+ N` with `F n ≤ (G n).comap f` induces
`FiltrationCompletion F hF →+ FiltrationCompletion G hG`. -/
@[expose]
def map {N : Type v} [AddCommGroup N] {G : ℕ → AddSubgroup N} {hG : Antitone G}
    (f : M →+ N) (hf : ∀ n, F n ≤ (G n).comap f) :
    FiltrationCompletion F hF →+ FiltrationCompletion G hG where
  toFun x := ⟨fun n ↦ QuotientAddGroup.map (F n) (G n) f (hf n) (proj n x), fun {m n} hmn ↦ by
    have h1 := QuotientAddGroup.map_map (F n) (G n) (G m) f (AddMonoidHom.id N) (hf n) (hG hmn)
      (by simpa using (hf n).trans (comap_mono (hG hmn))) (proj n x)
    have h2 := QuotientAddGroup.map_map (F n) (F m) (G m) (AddMonoidHom.id M) f (hF hmn) (hf m)
      (by simpa using (hF hmn).trans (hf m)) (proj n x)
    have hid : (AddMonoidHom.id N).comp f = f.comp (AddMonoidHom.id M) := rfl
    rw [h1]
    simp_rw [hid] at h1 ⊢
    rw [← h2, proj_compatible hmn x]⟩
  map_zero' := ext fun n ↦ by simp [proj_apply]
  map_add' x y := ext fun n ↦ by simp [proj_apply]

/-- Projection of `FiltrationCompletion.map` at level `n`. -/
@[simp, grind =]
theorem proj_map {N : Type v} [AddCommGroup N] {G : ℕ → AddSubgroup N} {hG : Antitone G}
    (f : M →+ N) (hf : ∀ n, F n ≤ (G n).comap f) (n : ℕ) (x : FiltrationCompletion F hF) :
    proj n (map (F := F) (hF := hF) (G := G) (hG := hG) f hf x) =
      QuotientAddGroup.map (F n) (G n) f (hf n) (proj n x) := rfl

/-- `FiltrationCompletion.map` is uniformly continuous. -/
theorem uniformContinuous_map {N : Type v} [AddCommGroup N] {G : ℕ → AddSubgroup N}
    {hG : Antitone G} (f : M →+ N) (hf : ∀ n, F n ≤ (G n).comap f) :
    UniformContinuous (map (F := F) (hF := hF) (G := G) (hG := hG) f hf) := by
  refine uniformContinuous_of_continuousAt_zero _ ?_
  rw [ContinuousAt, map_zero, hasBasis_nhds_zero_kerProj.tendsto_iff hasBasis_nhds_zero_kerProj]
  refine fun n _ ↦ ⟨n, trivial, fun x hx ↦ ?_⟩
  rw [SetLike.mem_coe, mem_kerProj_iff] at hx ⊢
  simp [hx]

/-- `FiltrationCompletion.map` is continuous. -/
@[continuity, fun_prop]
theorem continuous_map {N : Type v} [AddCommGroup N] {G : ℕ → AddSubgroup N} {hG : Antitone G}
    (f : M →+ N) (hf : ∀ n, F n ≤ (G n).comap f) :
    Continuous (map (F := F) (hF := hF) (G := G) (hG := hG) f hf) :=
  (uniformContinuous_map f hf).continuous

/-- `FiltrationCompletion.map` commutes with `toCompletion`. -/
@[simp]
theorem map_toCompletion {N : Type v} [AddCommGroup N] {G : ℕ → AddSubgroup N} {hG : Antitone G}
    (f : M →+ N) (hf : ∀ n, F n ≤ (G n).comap f) (a : M) :
    map (F := F) (hF := hF) (G := G) (hG := hG) f hf (toCompletion a) = toCompletion (f a) := by
  ext n
  simp

/-- `FiltrationCompletion.map` sends the identity homomorphism to the identity. -/
@[simp]
theorem map_id :
    map (F := F) (hF := hF) (G := F) (hG := hF) (AddMonoidHom.id M) (fun _ ↦ (comap_id _).ge) =
      AddMonoidHom.id (FiltrationCompletion F hF) := by
  ext x n
  rw [proj_map, QuotientAddGroup.map_id, AddMonoidHom.id_apply, AddMonoidHom.id_apply]

/-- `FiltrationCompletion.map` respects composition of homomorphisms. -/
theorem map_comp {N : Type v} [AddCommGroup N] {P : Type*} [AddCommGroup P]
    {G : ℕ → AddSubgroup N} {hG : Antitone G} {H : ℕ → AddSubgroup P} {hH : Antitone H}
    (f : M →+ N) (hf : ∀ n, F n ≤ (G n).comap f)
    (g : N →+ P) (hg : ∀ n, G n ≤ (H n).comap g) :
    (map (F := G) (hF := hG) (G := H) (hG := hH) g hg).comp
        (map (F := F) (hF := hF) (G := G) (hG := hG) f hf) =
      map (F := F) (hF := hF) (G := H) (hG := hH) (g.comp f)
        (fun n ↦ (hf n).trans (comap_mono (hg n))) := by
  ext x n
  simp only [AddMonoidHom.comp_apply, proj_map]
  exact QuotientAddGroup.map_map (F n) (G n) (H n) f g (hf n) (hg n)
    ((hf n).trans (comap_mono (hg n))) (proj n x)
end FiltrationCompletion
end Completion
end AddSubgroup

namespace AddSubgroup.FiltrationCompletion
universe u v
variable {M : Type u} [AddCommGroup M] {F : ℕ → AddSubgroup M} {hF : Antitone F}

private def LiftProp {N : Type v} [AddCommGroup N] (G : ℕ → AddSubgroup N)
    (f : M →+ N) (x : FiltrationCompletion F hF) (L : N) : Prop :=
  ∀ n : ℕ, ∀ m : M, x - toCompletion m ∈ kerProj n → L - f m ∈ G n

private theorem exists_liftProp {N : Type v} [AddCommGroup N] (G : ℕ → AddSubgroup N)
    [IsFiltrationComplete G] (f : M →+ N) (hf : ∀ n, F n ≤ (G n).comap f)
    (x : FiltrationCompletion F hF) : ∃ L : N, LiftProp (F := F) (hF := hF) G f x L := by
  choose s hs using fun n ↦ forall_exists_sub_toCompletion_mem_kerProj x n
  obtain ⟨L, hL⟩ := IsFiltrationComplete.prec (F := G) (fun n ↦ f (s n)) fun {m n} hmn ↦ by
    have hsub : toCompletion (F := F) (hF := hF) (s n - s m) ∈ kerProj m := by
      simpa [map_sub] using (kerProj m).sub_mem (hs m) (antitone_kerProj hmn (hs n))
    rw [toCompletion_mem_kerProj_iff] at hsub
    simpa [map_sub] using hf m hsub
  refine ⟨L, fun n m hm ↦ ?_⟩
  have hsub : toCompletion (F := F) (hF := hF) (s n - m) ∈ kerProj n := by
    simpa [map_sub] using (kerProj n).sub_mem hm (hs n)
  rw [toCompletion_mem_kerProj_iff] at hsub
  simpa [map_sub, sub_add_sub_cancel] using (G n).add_mem (hL n) (hf n hsub)

private theorem unique_liftProp {N : Type v} [AddCommGroup N] (G : ℕ → AddSubgroup N)
    [IsFiltrationComplete G] (f : M →+ N) (x : FiltrationCompletion F hF)
    {L₁ L₂ : N} (h₁ : LiftProp (F := F) (hF := hF) G f x L₁)
    (h₂ : LiftProp (F := F) (hF := hF) G f x L₂) : L₁ = L₂ := by
  refine (IsFiltrationComplete.haus (F := G)).eq_of_sub_mem fun n ↦ ?_
  obtain ⟨m, hm⟩ := forall_exists_sub_toCompletion_mem_kerProj x n
  simpa [sub_sub_sub_cancel_right] using (G n).sub_mem (h₁ n m hm) (h₂ n m hm)

/-- Universal property of `FiltrationCompletion F hF`: a homomorphism `f : M →+ N` sending `F n`
into `G n` with `[IsFiltrationComplete G]` lifts uniquely to `FiltrationCompletion F hF →+ N`. -/
noncomputable def lift {N : Type v} [AddCommGroup N] (G : ℕ → AddSubgroup N)
    [IsFiltrationComplete G] (f : M →+ N) (hf : ∀ n, F n ≤ (G n).comap f) :
    FiltrationCompletion F hF →+ N where
  toFun x := (exists_liftProp G f hf x).choose
  map_zero' := unique_liftProp G f 0 (exists_liftProp G f hf 0).choose_spec fun n m hm ↦ by
    have hm' : toCompletion (F := F) (hF := hF) m ∈ kerProj n := by
      simpa using (kerProj n).neg_mem hm
    rw [toCompletion_mem_kerProj_iff] at hm'
    simpa [map_neg] using (G n).neg_mem (hf n hm')
  map_add' x y := by
    -- Step 1: Approximate `x` and `y` modulo `kerProj n` and combine via `LiftProp`.
    set Lx := (exists_liftProp G f hf x).choose
    set Ly := (exists_liftProp G f hf y).choose
    refine unique_liftProp G f (x + y) (exists_liftProp G f hf (x + y)).choose_spec
      fun n m hm ↦ ?_
    obtain ⟨a, ha⟩ := forall_exists_sub_toCompletion_mem_kerProj x n
    obtain ⟨b, hb⟩ := forall_exists_sub_toCompletion_mem_kerProj y n
    have hsub : toCompletion (F := F) (hF := hF) (m - (a + b)) ∈ kerProj n := by
      have h2 := (kerProj n).sub_mem ((kerProj n).add_mem ha hb) hm
      simpa [map_add, map_sub, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using h2
    rw [toCompletion_mem_kerProj_iff] at hsub
    -- Step 2: Subtract the approximation error `f (m - (a + b)) ∈ G n`.
    have hsum := (G n).sub_mem ((G n).add_mem ((exists_liftProp G f hf x).choose_spec n a ha)
      ((exists_liftProp G f hf y).choose_spec n b hb)) (hf n hsub)
    rwa [show (Lx - f a) + (Ly - f b) - f (m - (a + b)) = Lx + Ly - f m by
      rw [map_sub, map_add]
      abel] at hsum

private theorem lift_spec {N : Type v} [AddCommGroup N] (G : ℕ → AddSubgroup N)
    [IsFiltrationComplete G] (f : M →+ N) (hf : ∀ n, F n ≤ (G n).comap f)
    (x : FiltrationCompletion F hF) : LiftProp (F := F) (hF := hF) G f x (lift G f hf x) :=
  (exists_liftProp G f hf x).choose_spec

/-- The universal lift `lift G f hf` agrees with `f` on `toCompletion`. -/
@[simp]
theorem lift_toCompletion {N : Type v} [AddCommGroup N] (G : ℕ → AddSubgroup N)
    [IsFiltrationComplete G] (f : M →+ N) (hf : ∀ n, F n ≤ (G n).comap f) (a : M) :
    lift (F := F) (hF := hF) G f hf (toCompletion a) = f a := by
  refine unique_liftProp G f (toCompletion a) (lift_spec G f hf (toCompletion a)) fun n m hm ↦ ?_
  have hmem : toCompletion (F := F) (hF := hF) (a - m) ∈ kerProj n := by simpa [map_sub] using hm
  rw [toCompletion_mem_kerProj_iff] at hmem
  simpa [map_sub] using hf n hmem

/-- `lift G f hf` maps `kerProj n` into `G n`. -/
theorem lift_mem_of_mem_kerProj {N : Type v} [AddCommGroup N] (G : ℕ → AddSubgroup N)
    [IsFiltrationComplete G] (f : M →+ N) (hf : ∀ n, F n ≤ (G n).comap f)
    {n : ℕ} {x : FiltrationCompletion F hF} (hx : x ∈ kerProj n) :
    lift (F := F) (hF := hF) G f hf x ∈ G n := by
  simpa using lift_spec G f hf x n 0 (by simpa using hx)

/-- Uniqueness of the universal lift `lift G f hf`. -/
theorem lift_unique {N : Type v} [AddCommGroup N] (G : ℕ → AddSubgroup N)
    [IsFiltrationComplete G] (f : M →+ N) (hf : ∀ n, F n ≤ (G n).comap f)
    (g : FiltrationCompletion F hF →+ N)
    (hg_comp : g.comp (toCompletion (F := F) (hF := hF)) = f)
    (hg_ker : ∀ n, kerProj (F := F) (hF := hF) n ≤ (G n).comap g) :
    g = lift (F := F) (hF := hF) G f hf := by
  ext x
  refine (IsFiltrationComplete.haus (F := G)).eq_of_sub_mem fun n ↦ ?_
  obtain ⟨m, hm⟩ := forall_exists_sub_toCompletion_mem_kerProj x n
  have h1 : g x - f m ∈ G n := by
    rw [← hg_comp]
    simpa [map_sub] using hg_ker n hm
  simpa [sub_sub_sub_cancel_right] using (G n).sub_mem h1 (lift_spec G f hf x n m hm)
end AddSubgroup.FiltrationCompletion

namespace QuotientAddGroup
variable {G : Type*} [AddCommGroup G] [UniformSpace G] [IsUniformAddGroup G]

/-- Under a countable neighborhood basis `U` of `0` by subgroups, the image subgroups
`n ↦ (U n).map (mk' K)` form a neighborhood basis of `0` in `G ⧸ K`. -/
theorem hasBasis_nhds_zero_map (K : AddSubgroup G) (U : ℕ → AddSubgroup G)
    (hU_basis : (𝓝 (0 : G)).HasBasis (fun _ : ℕ ↦ True) (fun n ↦ (U n : Set G))) :
    (𝓝 (0 : G ⧸ K)).HasBasis (fun _ : ℕ ↦ True)
      (fun n ↦ ((U n).map (mk' K) : Set (G ⧸ K))) := by
  simpa [← QuotientAddGroup.nhds_eq K 0, AddSubgroup.coe_map]
    using hU_basis.map ((↑) : G → G ⧸ K)

/-- The neighborhood filter of `0` in `G ⧸ K` is countably generated when `G` has a countable
subgroup neighborhood basis of `0`. -/
theorem isCountablyGenerated_nhds_zero_of_basis (K : AddSubgroup G) (U : ℕ → AddSubgroup G)
    (hU_basis : (𝓝 (0 : G)).HasBasis (fun _ : ℕ ↦ True) (fun n ↦ (U n : Set G))) :
    (𝓝 (0 : G ⧸ K)).IsCountablyGenerated :=
  (hasBasis_nhds_zero_map K U hU_basis).isCountablyGenerated

/-- **Bourbaki quotient completeness bridge.** If `G` is a complete, first-countable uniform
abelian group with a descending neighborhood basis `U : ℕ → AddSubgroup G` of `0`, and `K` is a
closed subgroup of `G`, then `n ↦ (U n).map (mk' K)` on `G ⧸ K` is `IsFiltrationComplete`. -/
theorem isFiltrationComplete_of_basis [CompleteSpace G] [FirstCountableTopology G]
    (K : AddSubgroup G) (hK : IsClosed (K : Set G)) (U : ℕ → AddSubgroup G)
    (hU_anti : Antitone U)
    (hU_basis : (𝓝 (0 : G)).HasBasis (fun _ : ℕ ↦ True) (fun n ↦ (U n : Set G))) :
    AddSubgroup.IsFiltrationComplete (fun n ↦ (U n).map (mk' K)) := by
  let V : ℕ → AddSubgroup (G ⧸ K) := fun n ↦ (U n).map (mk' K)
  have hV_basis := hasBasis_nhds_zero_map K U hU_basis
  have hV_closed : ∀ n : ℕ, IsClosed (V n : Set (G ⧸ K)) := fun n ↦
    AddSubgroup.isClosed_of_isOpen _ (AddSubgroup.isOpen_of_mem_nhds _
      (hV_basis.mem_of_mem trivial))
  refine ⟨fun x hx ↦ ?_, fun s hs ↦ ?_⟩
  -- Step 1: Deduce Hausdorffness of `V` from closedness of `K`.
  · obtain ⟨g, rfl⟩ := QuotientAddGroup.mk_surjective x
    have hg : g ∈ closure (K : Set G) := by
      rw [mem_closure_iff_nhds_zero]
      intro W hW
      obtain ⟨n, -, hn⟩ := hU_basis.mem_iff.mp hW
      obtain ⟨u, hu, hu_eq⟩ := hx n
      rw [QuotientAddGroup.coe_mk'] at hu_eq
      refine ⟨g - u, QuotientAddGroup.eq_iff_sub_mem.mp hu_eq.symm, ?_⟩
      simpa [sub_sub_cancel] using hn ((U n).neg_mem hu)
    rw [hK.closure_eq] at hg
    exact (QuotientAddGroup.eq_zero_iff g).mpr hg
  -- Step 2: Deduce precompleteness of `V` from right-uniform completeness of `G ⧸ K`.
  · let _instUnif : UniformSpace (G ⧸ K) := IsTopologicalAddGroup.rightUniformSpace (G ⧸ K)
    have _instUnifGrp : IsUniformAddGroup (G ⧸ K) := isUniformAddGroup_of_addCommGroup
    have _instComp : CompleteSpace (G ⧸ K) := QuotientAddGroup.completeSpace_right G K
    have _instClosed : IsClosed (K : Set G) := hK
    have _instT2 : T2Space (G ⧸ K) := inferInstance
    have hV_anti : Antitone V := fun m n hmn ↦ AddSubgroup.map_mono (hU_anti hmn)
    have h𝓤 : (𝓤 (G ⧸ K)).HasBasis (fun _ : ℕ ↦ True)
        (fun n ↦ (fun p : (G ⧸ K) × (G ⧸ K) ↦ p.2 - p.1) ⁻¹' (V n : Set _)) := by
      rw [uniformity_eq_comap_nhds_zero]
      exact hV_basis.comap _
    have hs_cauchy : CauchySeq s := by
      rw [h𝓤.cauchySeq_iff]
      intro n _
      refine ⟨n, fun a ha b hb ↦ ?_⟩
      rcases le_total a b with hab | hba
      · exact hV_anti ha (hs hab)
      · change s b - s a ∈ V n
        rw [← neg_sub]
        exact hV_anti hb ((V b).neg_mem (hs hba))
    obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hs_cauchy
    refine ⟨L, fun n ↦ (hV_closed n).mem_of_tendsto (hL.sub tendsto_const_nhds) ?_⟩
    filter_upwards [Filter.eventually_ge_atTop n] with m hm
    exact hs hm
end QuotientAddGroup

namespace AddSubgroup

/-- The descending `2`-adic filtration `n ↦ zmultiples (2 ^ n)` on `ℤ`. -/
theorem antitone_zmultiples_two_pow :
    Antitone (fun n : ℕ ↦ AddSubgroup.zmultiples ((2 : ℤ) ^ n)) := fun m n hmn _ ⟨k, hk⟩ ↦
  ⟨k * (2 : ℤ) ^ (n - m), by rw [← hk]; simp [mul_assoc, ← pow_add, Nat.sub_add_cancel hmn]⟩

/-- Negative witness: `n ↦ zmultiples (2 ^ n)` on `ℤ` is Hausdorff. -/
theorem isFiltrationHausdorff_zmultiples_two_pow :
    IsFiltrationHausdorff (fun n : ℕ ↦ AddSubgroup.zmultiples ((2 : ℤ) ^ n)) := by
  intro x hx
  by_contra hne
  set m := x.natAbs
  have hdvd : (2 : ℕ) ^ m ∣ m := by
    obtain ⟨k, hk⟩ := (AddSubgroup.mem_zmultiples_iff).mp (hx m)
    rw [smul_eq_mul] at hk
    exact Int.natCast_dvd.mp ⟨k, by rw [← hk, mul_comm]; push_cast; rfl⟩
  exact absurd (Nat.le_of_dvd (Int.natAbs_pos.mpr hne) hdvd) (Nat.not_le_of_gt Nat.lt_two_pow_self)

/-- Negative witness: `n ↦ zmultiples (2 ^ n)` on `ℤ` is not precomplete. -/
theorem not_isFiltrationPrecomplete_zmultiples_two_pow :
    ¬ IsFiltrationPrecomplete (fun n : ℕ ↦ AddSubgroup.zmultiples ((2 : ℤ) ^ n)) := by
  intro hprec
  -- Step 1: Define the `2`-adic partial sums of `∑ 4^k` and prove `3 * s n + 1 = 4^n`.
  let s : ℕ → ℤ := fun n ↦ ∑ k ∈ Finset.range n, (4 : ℤ) ^ k
  have hs_id : ∀ n : ℕ, 3 * s n + 1 = (4 : ℤ) ^ n := fun n ↦ by
    induction n with
    | zero => simp [s]
    | succ n ih =>
      simp only [s, Finset.sum_range_succ, pow_succ'] at ih ⊢
      omega
  -- Step 2: Verify `s` is Cauchy for `n ↦ zmultiples (2 ^ n)`.
  have hs_cauchy :
      ∀ {m n : ℕ}, m ≤ n → s n - s m ∈ AddSubgroup.zmultiples ((2 : ℤ) ^ m) := by
    intro m n hmn
    induction n, hmn using Nat.le_induction with
    | base => simp
    | succ n hmn ih =>
      have hstep : (4 : ℤ) ^ n ∈ AddSubgroup.zmultiples ((2 : ℤ) ^ m) := by
        rw [AddSubgroup.mem_zmultiples_iff]
        obtain ⟨d, hd⟩ := pow_dvd_pow (2 : ℤ) hmn
        refine ⟨d * (2 : ℤ) ^ n, ?_⟩
        rw [smul_eq_mul, show (4 : ℤ) ^ n = (2 : ℤ) ^ n * (2 : ℤ) ^ n by
          rw [show (4 : ℤ) = 2 * 2 from rfl, mul_pow], hd]
        simp [mul_comm, mul_left_comm]
      rw [show s (n + 1) - s m = (s n - s m) + (4 : ℤ) ^ n by
        simp only [s, Finset.sum_range_succ]
        omega]
      exact AddSubgroup.add_mem _ ih hstep
  -- Step 3: Show any limit `L : ℤ` forces `3 * L + 1 ∈ ⋂ n, zmultiples (2 ^ n)`,
  -- contradicting `3 * L + 1 ≠ 0`.
  obtain ⟨L, hL⟩ := hprec s hs_cauchy
  have hdiv : ∀ n : ℕ, 3 * L + 1 ∈ AddSubgroup.zmultiples ((2 : ℤ) ^ n) := fun n ↦ by
    have h2 : (4 : ℤ) ^ n ∈ AddSubgroup.zmultiples ((2 : ℤ) ^ n) :=
      AddSubgroup.mem_zmultiples_iff.mpr
        ⟨(2 : ℤ) ^ n, by rw [smul_eq_mul, ← mul_pow, show (2 : ℤ) * 2 = 4 from rfl]⟩
    have hsum := AddSubgroup.add_mem _ (AddSubgroup.nsmul_mem _ (hL n) 3) h2
    rwa [show 3 • (L - s n) + (4 : ℤ) ^ n = 3 * L + 1 by
      have := hs_id n
      simp only [nsmul_eq_mul]
      omega] at hsum
  have hzero : 3 * L + 1 = 0 := isFiltrationHausdorff_zmultiples_two_pow (3 * L + 1) hdiv
  omega

/-- Negative witness: the constant filtration `n ↦ ⊤` on `ℤ` fails `IsFiltrationHausdorff`. -/
theorem not_isFiltrationHausdorff_top_int :
    ¬ IsFiltrationHausdorff (fun _ : ℕ ↦ (⊤ : AddSubgroup ℤ)) :=
  fun h ↦ one_ne_zero (h 1 fun _ ↦ trivial)

/-- Positive witness: the `2`-adic completion of `ℤ` is nontrivial. -/
theorem nontrivial_filtrationCompletion_zmultiples_two_pow :
    Nontrivial (FiltrationCompletion
      (fun n : ℕ ↦ AddSubgroup.zmultiples ((2 : ℤ) ^ n)) antitone_zmultiples_two_pow) := by
  refine ⟨⟨FiltrationCompletion.toCompletion (1 : ℤ), 0, fun h ↦ ?_⟩⟩
  have hmem : (1 : ℤ) ∈ AddSubgroup.zmultiples ((2 : ℤ) ^ 1) := by
    have h1 := congrArg (FiltrationCompletion.proj 1) h
    rwa [FiltrationCompletion.proj_toCompletion, map_zero, QuotientAddGroup.eq_zero_iff] at h1
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp hmem
  rw [pow_one, smul_eq_mul] at hk
  omega

/-- Positive witness: the `2`-adic completion of `ℤ` is complete, Hausdorff, and has complete
kernel filtration. -/
theorem completeSpace_filtrationCompletion_zmultiples_two_pow :
    CompleteSpace (FiltrationCompletion
        (fun n : ℕ ↦ AddSubgroup.zmultiples ((2 : ℤ) ^ n)) antitone_zmultiples_two_pow) ∧
      T2Space (FiltrationCompletion
        (fun n : ℕ ↦ AddSubgroup.zmultiples ((2 : ℤ) ^ n)) antitone_zmultiples_two_pow) ∧
      IsFiltrationComplete (FiltrationCompletion.kerProj
        (F := fun n : ℕ ↦ AddSubgroup.zmultiples ((2 : ℤ) ^ n))
        (hF := antitone_zmultiples_two_pow)) :=
  ⟨inferInstance, inferInstance, inferInstance⟩

end AddSubgroup

end
