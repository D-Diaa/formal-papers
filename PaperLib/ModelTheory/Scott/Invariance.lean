module

public import TauCeti.ModelTheory.Scott.Height

import TauCeti.ModelTheory.Scott.CompleteGraphSum
import TauCeti.ModelTheory.Scott.ExtensionPair
import TauCeti.ModelTheory.Scott.Finite
import TauCeti.ModelTheory.Scott.PureSet

/-!
# Isomorphism Invariance, Finite-Subset Orbit Ranks, and Rank Dichotomies

This module develops cross-universe ordinal-lift invariance and isomorphism invariance for internal
and external back-and-forth stabilization, tuple orbit ranks (`TauCeti.orbitRank`), least internal
stabilization ordinals (`TauCeti.selfStabilizationOrdinal`), internal Scott ranks
(`TauCeti.internalScottRank`), and external Scott heights (`TauCeti.scottHeight`). It further
establishes coordinate-range invariance of tuple orbit ranks and the resulting finite-subset orbit
rank (`FirstOrder.Language.finsetOrbitRank`), the successor–limit dichotomy relating
`TauCeti.internalScottRank` and `TauCeti.selfStabilizationOrdinal`, the six-way equivalence
characterizing structures of internal Scott rank `1` via the self-extension property
(`FirstOrder.Language.IsExtensionPair`) and countable atomic homogeneity, and the universal lower
bound `1 ≤ TauCeti.scottHeight` for countable structures.

## Main declarations

- `FirstOrder.Language.SelfStabilizesCompletely.lift_iff`,
  `FirstOrder.Language.StabilizesCompletely.lift_iff`,
  `FirstOrder.Language.bfEquiv_of_forall`,
  `FirstOrder.Language.bfEquiv_forall_iff_forall_universe`,
  `FirstOrder.Language.bfEquiv_forall_iff_forall_universe_of_small`,
  `FirstOrder.Language.mem_orbitStable_iff_forall_universe`,
  `FirstOrder.Language.mem_orbitStable_iff_forall_universe_of_small`: ordinal-lift invariance of
  internal and external stabilization and universe-lifting characterizations of all-level
  back-and-forth equivalence and orbit stability.
- `FirstOrder.Language.Equiv.lift_orbitRank_comp`,
  `FirstOrder.Language.orbitRank_eq_of_bfEquiv_orbitRank`,
  `FirstOrder.Language.Equiv.lift_selfStabilizationOrdinal_eq`,
  `FirstOrder.Language.Equiv.lift_internalScottRank_eq`,
  `FirstOrder.Language.Equiv.lift_scottHeight_eq`: cross-universe isomorphism invariance of
  internal and external Scott invariants (complementing the same-universe and internal-stabilization
  invariance lemmas imported from `TauCeti.ModelTheory.Scott`), and orbit-rank invariance across
  back-and-forth equivalence at the orbit rank in countable structures.
- `FirstOrder.Language.zero_mem_orbitStable_elim0`, `FirstOrder.Language.orbitRank_elim0`,
  `FirstOrder.Language.orbitStable_eq_of_range_eq`, `FirstOrder.Language.orbitRank_eq_of_range_eq`,
  `FirstOrder.Language.orbitStable_comp_of_surjective`,
  `FirstOrder.Language.orbitRank_comp_of_surjective`, `FirstOrder.Language.orbitRank_comp_equiv`,
  `FirstOrder.Language.finsetOrbitRank`, `FirstOrder.Language.finsetOrbitRank_def`,
  `FirstOrder.Language.finsetOrbitRank_empty`, `FirstOrder.Language.finsetOrbitRank_eq_orbitRank`,
  `FirstOrder.Language.selfStabilizationOrdinal_eq_iSup_finsetOrbitRank`,
  `FirstOrder.Language.internalScottRank_eq_iSup_finsetOrbitRank`: coordinate-range invariance of
  tuple orbit ranks, finite-subset orbit ranks without decidable equality, and finite-subset
  supremum formulas.
- `FirstOrder.Language.internalScottRank_eq_selfStabilizationOrdinal_or_add_one`,
  `FirstOrder.Language.internalScottRank_eq_selfStabilizationOrdinal_add_one_iff`,
  `FirstOrder.Language.internalScottRank_eq_selfStabilizationOrdinal_iff`,
  `FirstOrder.Language.isSuccLimit_of_internalScottRank_eq_selfStabilizationOrdinal`,
  `FirstOrder.Language.infinite_of_internalScottRank_eq_selfStabilizationOrdinal`,
  `FirstOrder.Language.internalScottRank_eq_selfStabilizationOrdinal_add_one_of_finite`: the
  successor–limit dichotomy for internal Scott rank, limit-ordinal and infinitude consequences in
  the unattained case, and successor attainment on finite structures.
- `FirstOrder.Language.internalScottRank_eq_one_iff_le_one`,
  `FirstOrder.Language.internalScottRank_eq_one_iff_forall_orbitRank_eq_zero`,
  `FirstOrder.Language.selfStabilizationOrdinal_eq_zero_iff_selfStabilizesCompletely_zero`,
  `FirstOrder.Language.internalScottRank_eq_one_iff_selfStabilizationOrdinal_eq_zero`,
  `FirstOrder.Language.internalScottRank_eq_one_iff_isExtensionPair`,
  `FirstOrder.Language.internalScottRank_eq_one_tfae`,
  `FirstOrder.Language.internalScottRank_eq_one_iff_sameAtomicType_iff_exists_equiv`,
  `FirstOrder.Language.exists_nontrivial_internalScottRank_eq_one`,
  `FirstOrder.Language.exists_nontrivial_internalScottRank_ne_one`: characterizations of internal
  Scott rank one, countable atomic homogeneity, and nontrivial finite positive and negative
  witnesses.
- `FirstOrder.Language.one_le_scottHeight`, `FirstOrder.Language.scottHeight_eq_one_of_isEmpty`:
  universal lower bound `1 ≤ scottHeight M` on countable structures and exact value `1` on empty
  structures.
-/

@[expose] public section

universe u v w w' o o'

namespace FirstOrder.Language

open FirstOrder TauCeti Fin SimpleGraph
open scoped Ordinal

section UniverseIndependence

variable {L : Language.{u, v}} [L.IsRelational]
variable {M : Type w} [L.Structure M]

/-- Internal stabilization of `M` at `α` is preserved and reflected under lifting `α` to any
ordinal universe. -/
theorem SelfStabilizesCompletely.lift_iff {α : Ordinal.{o}} :
    SelfStabilizesCompletely (L := L) M (Ordinal.lift.{o'} α) ↔
      SelfStabilizesCompletely (L := L) M α := by
  simp only [selfStabilizesCompletely_def, ← Ordinal.lift_add_one, BFEquiv.lift]

/-- External stabilization of `M` at `α` is preserved and reflected under lifting `α` to any
ordinal universe. -/
theorem StabilizesCompletely.lift_iff {α : Ordinal.{o}} :
    StabilizesCompletely (L := L) M (Ordinal.lift.{o'} α) ↔
      StabilizesCompletely (L := L) M α := by
  simp only [stabilizesCompletely_def, ← Ordinal.lift_add_one, BFEquiv.lift]

/-- If two tuples in `M` are back-and-forth equivalent at every ordinal in the universe of `M`,
then they are back-and-forth equivalent at every ordinal in any universe. -/
theorem bfEquiv_of_forall {n : ℕ} {a b : Fin n → M}
    (h : ∀ β : Ordinal.{w}, BFEquiv (L := L) β n a b) (γ : Ordinal.{o}) :
    BFEquiv (L := L) γ n a b := by
  let α₀ : Ordinal.{max w o} := Ordinal.lift.{o} (selfStabilizationOrdinal (L := L) M)
  have hs : SelfStabilizesCompletely (L := L) M α₀ :=
    SelfStabilizesCompletely.lift_iff.mpr
      (selfStabilizesCompletely_selfStabilizationOrdinal (L := L) M)
  have hab₀ : BFEquiv (L := L) α₀ n a b :=
    (BFEquiv.lift _ a b).mpr (h (selfStabilizationOrdinal (L := L) M))
  let γ' : Ordinal.{max w o} := Ordinal.lift.{w} γ
  have hab' : BFEquiv (L := L) γ' n a b := hs.bfEquiv_of_bfEquiv hab₀
  exact (BFEquiv.lift γ a b).mp hab'

/-- All-level back-and-forth equivalence of two tuples inside `M : Type w` across ordinals in
universe `w` is equivalent to back-and-forth equivalence across ordinals in any common higher
universe `max w o`. -/
theorem bfEquiv_forall_iff_forall_universe {n : ℕ} {a b : Fin n → M} :
    (∀ β : Ordinal.{w}, BFEquiv (L := L) β n a b) ↔
      ∀ β : Ordinal.{max w o}, BFEquiv (L := L) β n a b :=
  ⟨fun h β ↦ bfEquiv_of_forall h β,
    fun h β ↦ (BFEquiv.lift β a b).mp (h (Ordinal.lift.{o} β))⟩

/-- When `M` is `o`-small, all-level back-and-forth equivalence of two tuples inside `M` across
ordinals in the universe of `M` is equivalent to back-and-forth equivalence across ordinals in
universe `o`. -/
theorem bfEquiv_forall_iff_forall_universe_of_small [Small.{o} M] {n : ℕ} {a b : Fin n → M} :
    (∀ β : Ordinal.{w}, BFEquiv (L := L) β n a b) ↔
      ∀ β : Ordinal.{o}, BFEquiv (L := L) β n a b := by
  refine ⟨fun h β ↦ bfEquiv_of_forall h β, fun h β ↦ ?_⟩
  let e : M ≃ Shrink.{o} M := equivShrink.{o} M
  let _ : L.Structure (Shrink.{o} M) := e.inducedStructure
  let f : M ≃[L] Shrink.{o} M := e.inducedStructureEquiv
  have h' : ∀ γ : Ordinal.{o}, BFEquiv (L := L) γ n (f ∘ a) (f ∘ b) := fun γ ↦
    (f.bfEquiv γ a).symm.trans ((h γ).trans (f.bfEquiv γ b))
  have hβ : BFEquiv (L := L) β n (f ∘ a) (f ∘ b) := bfEquiv_of_forall h' β
  exact (f.bfEquiv β a).trans (hβ.trans (f.bfEquiv β b).symm)

/-- Membership of `α` in `orbitStable a` is equivalent to upgrading `α`-equivalence with `a` to
back-and-forth equivalence at every ordinal in any higher universe `max w o`. -/
theorem mem_orbitStable_iff_forall_universe {n : ℕ} {a : Fin n → M} {α : Ordinal.{w}} :
    α ∈ orbitStable (L := L) a ↔
      ∀ b : Fin n → M, BFEquiv (L := L) α n a b →
        ∀ β : Ordinal.{max w o}, BFEquiv (L := L) β n a b := by
  simp only [mem_orbitStable_iff, bfEquiv_forall_iff_forall_universe.{u, v, w, o}]

/-- When `M` is `o`-small, membership of `α` in `orbitStable a` is equivalent to upgrading
`α`-equivalence with `a` to back-and-forth equivalence at every ordinal in universe `o`. -/
theorem mem_orbitStable_iff_forall_universe_of_small [Small.{o} M] {n : ℕ} {a : Fin n → M}
    {α : Ordinal.{w}} :
    α ∈ orbitStable (L := L) a ↔
      ∀ b : Fin n → M, BFEquiv (L := L) α n a b →
        ∀ β : Ordinal.{o}, BFEquiv (L := L) β n a b := by
  simp only [mem_orbitStable_iff, bfEquiv_forall_iff_forall_universe_of_small.{u, v, w, o}]

end UniverseIndependence

end FirstOrder.Language

namespace FirstOrder.Language.Equiv

open TauCeti
open FirstOrder.Language (SelfStabilizesCompletely.lift_iff StabilizesCompletely.lift_iff
  bfEquiv_of_forall)

section CrossUniverse

variable {L : Language.{u, v}} [L.IsRelational]
variable {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]

private theorem lift_orbitRank_comp_le (e : M ≃[L] N) {n : ℕ} (a : Fin n → M) :
    Ordinal.lift.{w'} (orbitRank (L := L) a) ≤ Ordinal.lift.{w} (orbitRank (L := L) (e ∘ a)) := by
  by_contra! hlt
  rw [Ordinal.lt_lift_iff] at hlt
  obtain ⟨δ, hδ, hlift⟩ := hlt
  have hmemN := orbitRank_mem_orbitStable (L := L) (e ∘ a)
  have hmemM : δ ∈ orbitStable (L := L) a := by
    rw [mem_orbitStable_iff]
    intro b hab β
    have hab' : BFEquiv (L := L) (orbitRank (L := L) (e ∘ a)) n (e ∘ a) (e ∘ b) := by
      rw [← BFEquiv.lift (orbitRank (L := L) (e ∘ a)) (e ∘ a) (e ∘ b), ← hlift]
      have hab_lift : BFEquiv (L := L) (Ordinal.lift.{w'} δ) n a b :=
        (BFEquiv.lift δ a b).mpr hab
      exact (e.bfEquiv _ a).symm.trans (hab_lift.trans (e.bfEquiv _ b))
    have hall := (mem_orbitStable_iff (e ∘ a) _).mp hmemN (e ∘ b) hab'
    have hβ : BFEquiv (L := L) β n (e ∘ a) (e ∘ b) := bfEquiv_of_forall hall β
    exact (e.bfEquiv β a).trans (hβ.trans (e.bfEquiv β b).symm)
  exact (orbitRank_le a hmemM).not_gt hδ

/-- An `L`-isomorphism between structures in possibly distinct universes preserves tuple orbit
ranks after lifting to their common universe. -/
theorem lift_orbitRank_comp (e : M ≃[L] N) {n : ℕ} (a : Fin n → M) :
    Ordinal.lift.{w'} (orbitRank (L := L) a) = Ordinal.lift.{w} (orbitRank (L := L) (e ∘ a)) := by
  apply le_antisymm (lift_orbitRank_comp_le e a)
  have h := lift_orbitRank_comp_le e.symm (e ∘ a)
  have he : e.symm ∘ (e ∘ a) = a := funext fun i ↦ e.symm_apply_apply (a i)
  rwa [he] at h

private theorem lift_selfStabilizationOrdinal_le (e : M ≃[L] N) :
    Ordinal.lift.{w'} (selfStabilizationOrdinal (L := L) M) ≤
      Ordinal.lift.{w} (selfStabilizationOrdinal (L := L) N) := by
  by_contra! hlt
  rw [Ordinal.lt_lift_iff] at hlt
  obtain ⟨δ, hδ, hlift⟩ := hlt
  have hsN : SelfStabilizesCompletely (L := L) N
      (Ordinal.lift.{w} (selfStabilizationOrdinal (L := L) N)) :=
    SelfStabilizesCompletely.lift_iff.mpr
      (selfStabilizesCompletely_selfStabilizationOrdinal (L := L) N)
  rw [← hlift, ← e.selfStabilizesCompletely_iff, SelfStabilizesCompletely.lift_iff] at hsN
  exact (selfStabilizationOrdinal_le M hsN).not_gt hδ

/-- An `L`-isomorphism between structures in possibly distinct universes preserves the least
internal stabilization ordinal after lifting to their common universe. -/
theorem lift_selfStabilizationOrdinal_eq (e : M ≃[L] N) :
    Ordinal.lift.{w'} (selfStabilizationOrdinal (L := L) M) =
      Ordinal.lift.{w} (selfStabilizationOrdinal (L := L) N) :=
  le_antisymm (lift_selfStabilizationOrdinal_le e) (lift_selfStabilizationOrdinal_le e.symm)

private theorem lift_internalScottRank_le (e : M ≃[L] N) :
    Ordinal.lift.{w'} (internalScottRank (L := L) M) ≤
      Ordinal.lift.{w} (internalScottRank (L := L) N) := by
  by_contra! hlt
  rw [Ordinal.lt_lift_iff] at hlt
  obtain ⟨δ, hδ, hlift⟩ := hlt
  have hM : internalScottRank (L := L) M ≤ δ := by
    rw [internalScottRank_le_iff]
    intro n a
    rw [← Ordinal.lift_lt.{w'}, e.lift_orbitRank_comp a, hlift, Ordinal.lift_lt]
    exact orbitRank_lt_internalScottRank (e ∘ a)
  exact hM.not_gt hδ

/-- An `L`-isomorphism between structures in possibly distinct universes preserves the internal
Scott rank after lifting to their common universe. -/
theorem lift_internalScottRank_eq (e : M ≃[L] N) :
    Ordinal.lift.{w'} (internalScottRank (L := L) M) =
      Ordinal.lift.{w} (internalScottRank (L := L) N) :=
  le_antisymm (lift_internalScottRank_le e) (lift_internalScottRank_le e.symm)

private theorem lift_scottHeight_le (e : M ≃[L] N) :
    Ordinal.lift.{w'} (scottHeight (L := L) M) ≤
      Ordinal.lift.{w} (scottHeight (L := L) N) := by
  by_contra! hlt
  rw [Ordinal.lt_lift_iff] at hlt
  obtain ⟨δ, hδ, hlift⟩ := hlt
  have hsN : StabilizesCompletely (L := L) N (Ordinal.lift.{w} (scottHeight (L := L) N)) :=
    StabilizesCompletely.lift_iff.mpr (stabilizesCompletely_scottHeight (L := L) N)
  rw [← hlift, ← e.stabilizesCompletely_iff, StabilizesCompletely.lift_iff] at hsN
  exact (scottHeight_le hsN).not_gt hδ

/-- An `L`-isomorphism between structures in possibly distinct universes preserves the external
Scott height after lifting to their common universe. -/
theorem lift_scottHeight_eq (e : M ≃[L] N) :
    Ordinal.lift.{w'} (scottHeight (L := L) M) =
      Ordinal.lift.{w} (scottHeight (L := L) N) :=
  le_antisymm (lift_scottHeight_le e) (lift_scottHeight_le e.symm)

end CrossUniverse

end FirstOrder.Language.Equiv

namespace FirstOrder.Language

open FirstOrder TauCeti Fin SimpleGraph
open scoped Ordinal

section CountableOrbitRank

variable {L : Language.{u, v}} [L.IsRelational]
variable {M : Type w} [L.Structure M] [Countable M]

/-- In a countable relational structure, if `a` and `b` are back-and-forth equivalent at the orbit
rank of `a`, then `a` and `b` have the same orbit rank. -/
theorem orbitRank_eq_of_bfEquiv_orbitRank {n : ℕ} {a b : Fin n → M}
    (h : BFEquiv (L := L) (orbitRank (L := L) a) n a b) :
    orbitRank (L := L) a = orbitRank (L := L) b := by
  obtain ⟨σ, rfl⟩ := (bfEquiv_orbitRank_iff_exists_equiv_comp_eq a b).mp h
  exact (σ.orbitRank_comp a).symm

end CountableOrbitRank

section RangeInvariance

variable {L : Language.{u, v}} [L.IsRelational]
variable {M : Type w} [L.Structure M]

/-- Zero is orbit-stable for the unique empty tuple `Fin.elim0 : Fin 0 → M`. -/
theorem zero_mem_orbitStable_elim0 :
    (0 : Ordinal.{w}) ∈ orbitStable (L := L) (Fin.elim0 : Fin 0 → M) := by
  rw [mem_orbitStable_iff]
  intro b _ β
  exact Subsingleton.elim (Fin.elim0 : Fin 0 → M) b ▸ BFEquiv.refl β Fin.elim0

/-- The orbit rank of the empty tuple `Fin.elim0 : Fin 0 → M` is `0`. -/
theorem orbitRank_elim0 : orbitRank (L := L) (Fin.elim0 : Fin 0 → M) = 0 :=
  le_antisymm (orbitRank_le Fin.elim0 zero_mem_orbitStable_elim0) bot_le

private theorem orbitStable_subset_of_range_eq {n m : ℕ} {a : Fin n → M} {a' : Fin m → M}
    (h : Set.range a = Set.range a') :
    orbitStable (L := L) a ⊆ orbitStable (L := L) a' := by
  have hf : ∀ i : Fin n, ∃ j : Fin m, a' j = a i := fun i ↦
    Set.mem_range.mp (h ▸ Set.mem_range_self i)
  have hg : ∀ j : Fin m, ∃ i : Fin n, a i = a' j := fun j ↦
    Set.mem_range.mp (h.symm ▸ Set.mem_range_self j)
  choose f hf using hf
  choose g hg using hg
  have hcomp_a : a' ∘ f = a := funext hf
  have hcomp_a' : a ∘ g = a' := funext hg
  intro α hα
  rw [mem_orbitStable_iff] at hα ⊢
  intro b' hab' β
  have hab_f : BFEquiv (L := L) α n a (b' ∘ f) := hcomp_a ▸ hab'.comp f
  have hβ_fg : BFEquiv (L := L) β m a' ((b' ∘ f) ∘ g) :=
    hcomp_a' ▸ (hα (b' ∘ f) hab_f β).comp g
  have hb'_fg : (b' ∘ f) ∘ g = b' := by
    ext j
    exact (hab'.sameAtomicType.eq_iff (f (g j)) j).mp ((hf (g j)).trans (hg j))
  rwa [hb'_fg] at hβ_fg

/-- Two finite tuples in `M` with equal coordinate ranges have equal sets of orbit-stable
ordinals. -/
theorem orbitStable_eq_of_range_eq {n m : ℕ} {a : Fin n → M} {a' : Fin m → M}
    (h : Set.range a = Set.range a') :
    orbitStable (L := L) a = orbitStable (L := L) a' :=
  Set.Subset.antisymm (orbitStable_subset_of_range_eq h) (orbitStable_subset_of_range_eq h.symm)

/-- Two finite tuples in `M` with equal coordinate ranges have equal orbit ranks. -/
theorem orbitRank_eq_of_range_eq {n m : ℕ} {a : Fin n → M} {a' : Fin m → M}
    (h : Set.range a = Set.range a') :
    orbitRank (L := L) a = orbitRank (L := L) a' := by
  rw [orbitRank_def, orbitRank_def, orbitStable_eq_of_range_eq h]

/-- Reindexing a tuple along a surjective map `Fin m → Fin n` preserves its set of orbit-stable
ordinals. -/
theorem orbitStable_comp_of_surjective {n m : ℕ} (a : Fin n → M) {g : Fin m → Fin n}
    (hg : Function.Surjective g) :
    orbitStable (L := L) (a ∘ g) = orbitStable (L := L) a :=
  orbitStable_eq_of_range_eq (by rw [Set.range_comp, hg.range_eq, Set.image_univ])

/-- Reindexing a tuple along a surjective map `Fin m → Fin n` preserves its orbit rank. -/
theorem orbitRank_comp_of_surjective {n m : ℕ} (a : Fin n → M) {g : Fin m → Fin n}
    (hg : Function.Surjective g) :
    orbitRank (L := L) (a ∘ g) = orbitRank (L := L) a :=
  orbitRank_eq_of_range_eq (by rw [Set.range_comp, hg.range_eq, Set.image_univ])

/-- Reindexing a tuple along a bijection `Fin m ≃ Fin n` preserves its orbit rank. -/
theorem orbitRank_comp_equiv {n m : ℕ} (a : Fin n → M) (σ : Fin m ≃ Fin n) :
    orbitRank (L := L) (a ∘ σ) = orbitRank (L := L) a :=
  orbitRank_comp_of_surjective a σ.surjective

/-- The orbit rank of a finite subset `F : Finset M`, defined as the tuple orbit rank of an
enumeration of `F` of length `F.card` (independent of enumeration by range invariance). -/
noncomputable def finsetOrbitRank (F : Finset M) : Ordinal.{w} :=
  orbitRank (L := L) (fun i : Fin F.card ↦ (F.equivFin.symm i : M))

/-- Explicit tuple-enumeration formula for `finsetOrbitRank`. -/
theorem finsetOrbitRank_def (F : Finset M) :
    finsetOrbitRank (L := L) F =
      orbitRank (L := L) (fun i : Fin F.card ↦ (F.equivFin.symm i : M)) :=
  rfl

/-- The orbit rank of the empty finite subset `∅ : Finset M` is `0`. -/
@[simp, grind =]
theorem finsetOrbitRank_empty : finsetOrbitRank (L := L) (∅ : Finset M) = 0 := by
  rw [finsetOrbitRank_def]
  have h : Set.range (fun i : Fin (∅ : Finset M).card ↦ ((∅ : Finset M).equivFin.symm i : M)) =
      Set.range (Fin.elim0 : Fin 0 → M) := by
    ext x
    simp
  rw [orbitRank_eq_of_range_eq h, orbitRank_elim0]

/-- If the underlying set of `F : Finset M` coincides with the range of a finite tuple `a`, then
`finsetOrbitRank F` equals `orbitRank a`. -/
theorem finsetOrbitRank_eq_orbitRank {n : ℕ} {F : Finset M} {a : Fin n → M}
    (hF : (F : Set M) = Set.range a) :
    finsetOrbitRank (L := L) F = orbitRank (L := L) a := by
  rw [finsetOrbitRank_def]
  apply orbitRank_eq_of_range_eq
  rw [← hF]
  ext x
  simp only [Set.mem_range, Finset.mem_coe]
  refine ⟨fun ⟨i, hi⟩ ↦ hi ▸ (F.equivFin.symm i).2, fun hx ↦ ⟨F.equivFin ⟨x, hx⟩, ?_⟩⟩
  simp

variable (M) in
/-- The least internal stabilization ordinal of `M` equals the supremum of `finsetOrbitRank F` over
all finite subsets `F : Finset M`. -/
theorem selfStabilizationOrdinal_eq_iSup_finsetOrbitRank :
    selfStabilizationOrdinal (L := L) M = ⨆ F : Finset M, finsetOrbitRank (L := L) F := by
  classical
  rw [selfStabilizationOrdinal_eq_iSup_orbitRank]
  apply le_antisymm
  · refine Ordinal.iSup_le fun p ↦ ?_
    let F : Finset M := Finset.univ.image p.2
    have hF : (F : Set M) = Set.range p.2 := by simp [F]
    rw [← finsetOrbitRank_eq_orbitRank hF]
    exact Ordinal.le_iSup (fun F : Finset M ↦ finsetOrbitRank (L := L) F) F
  · refine Ordinal.iSup_le fun F ↦ ?_
    rw [finsetOrbitRank_def]
    exact Ordinal.le_iSup (fun p : Σ n, Fin n → M ↦ orbitRank (L := L) p.2)
      ⟨F.card, fun i ↦ (F.equivFin.symm i : M)⟩

variable (M) in
/-- The internal Scott rank of `M` equals the supremum of `finsetOrbitRank F + 1` over all finite
subsets `F : Finset M`. -/
theorem internalScottRank_eq_iSup_finsetOrbitRank :
    internalScottRank (L := L) M = ⨆ F : Finset M, finsetOrbitRank (L := L) F + 1 := by
  classical
  rw [internalScottRank_def]
  apply le_antisymm
  · refine Ordinal.iSup_le fun p ↦ ?_
    let F : Finset M := Finset.univ.image p.2
    have hF : (F : Set M) = Set.range p.2 := by simp [F]
    rw [← finsetOrbitRank_eq_orbitRank hF]
    exact Ordinal.le_iSup (fun F : Finset M ↦ finsetOrbitRank (L := L) F + 1) F
  · refine Ordinal.iSup_le fun F ↦ ?_
    rw [finsetOrbitRank_def]
    exact Ordinal.le_iSup (fun p : Σ n, Fin n → M ↦ orbitRank (L := L) p.2 + 1)
      ⟨F.card, fun i ↦ (F.equivFin.symm i : M)⟩

end RangeInvariance

section Dichotomy

variable {L : Language.{u, v}} [L.IsRelational]
variable {M : Type w} [L.Structure M]

/-- For every relational structure `M`, the internal Scott rank is either equal to the least
internal stabilization ordinal or equal to its successor. -/
theorem internalScottRank_eq_selfStabilizationOrdinal_or_add_one :
    internalScottRank (L := L) M = selfStabilizationOrdinal (L := L) M ∨
      internalScottRank (L := L) M = selfStabilizationOrdinal (L := L) M + 1 := by
  rcases le_or_gt (internalScottRank (L := L) M) (selfStabilizationOrdinal (L := L) M) with h | h
  · exact Or.inl (le_antisymm h selfStabilizationOrdinal_le_internalScottRank)
  · exact Or.inr (le_antisymm internalScottRank_le_succ_selfStabilizationOrdinal
      (Order.add_one_le_iff.mpr h))

/-- The internal Scott rank of `M` equals `selfStabilizationOrdinal M` if and only if every finite
tuple in `M` has orbit rank strictly below `selfStabilizationOrdinal M`. -/
theorem internalScottRank_eq_selfStabilizationOrdinal_iff :
    internalScottRank (L := L) M = selfStabilizationOrdinal (L := L) M ↔
      ∀ (n : ℕ) (a : Fin n → M), orbitRank (L := L) a < selfStabilizationOrdinal (L := L) M := by
  rw [← internalScottRank_le_iff]
  exact ⟨le_of_eq, fun h ↦ le_antisymm h selfStabilizationOrdinal_le_internalScottRank⟩

/-- The internal Scott rank of `M` equals `selfStabilizationOrdinal M + 1` if and only if some
finite tuple in `M` attains orbit rank `selfStabilizationOrdinal M`. -/
theorem internalScottRank_eq_selfStabilizationOrdinal_add_one_iff :
    internalScottRank (L := L) M = selfStabilizationOrdinal (L := L) M + 1 ↔
      ∃ (n : ℕ) (a : Fin n → M), orbitRank (L := L) a = selfStabilizationOrdinal (L := L) M := by
  constructor
  · intro h
    by_contra! hne
    have hlt : ∀ (n : ℕ) (a : Fin n → M),
        orbitRank (L := L) a < selfStabilizationOrdinal (L := L) M :=
      fun n a ↦ (orbitRank_le_selfStabilizationOrdinal a).lt_of_ne (hne n a)
    have heq := internalScottRank_eq_selfStabilizationOrdinal_iff.mpr hlt
    exact (lt_add_one (selfStabilizationOrdinal (L := L) M)).ne (heq ▸ h)
  · rintro ⟨n, a, ha⟩
    apply le_antisymm internalScottRank_le_succ_selfStabilizationOrdinal
    rw [← ha, Order.add_one_le_iff]
    exact orbitRank_lt_internalScottRank a

/-- Whenever `internalScottRank M = selfStabilizationOrdinal M`, the internal Scott rank is a
successor-limit ordinal. -/
theorem isSuccLimit_of_internalScottRank_eq_selfStabilizationOrdinal
    (h : internalScottRank (L := L) M = selfStabilizationOrdinal (L := L) M) :
    Order.IsSuccLimit (internalScottRank (L := L) M) := by
  have hpos : 0 < internalScottRank (L := L) M :=
    Order.one_le_iff_pos.mp one_le_internalScottRank
  rw [Ordinal.isSuccLimit_iff, Order.isSuccPrelimit_iff_succ_lt]
  refine ⟨hpos.ne', fun γ hγ ↦ ?_⟩
  by_contra! hle
  have hlt_all : ∀ (n : ℕ) (a : Fin n → M), orbitRank (L := L) a ≤ γ := by
    intro n a
    have ha := (internalScottRank_eq_selfStabilizationOrdinal_iff.mp h) n a
    rw [← h] at ha
    exact Order.le_of_lt_succ (ha.trans_le hle)
  have hstab : selfStabilizationOrdinal (L := L) M ≤ γ := by
    rw [selfStabilizationOrdinal_eq_iSup_orbitRank]
    exact Ordinal.iSup_le fun p ↦ hlt_all p.1 p.2
  exact (h ▸ hγ).not_ge hstab

/-- Whenever `internalScottRank M = selfStabilizationOrdinal M`, the underlying carrier `M` is
infinite. -/
theorem infinite_of_internalScottRank_eq_selfStabilizationOrdinal
    (h : internalScottRank (L := L) M = selfStabilizationOrdinal (L := L) M) :
    Infinite M := by
  by_contra hfin
  rw [not_infinite_iff_finite] at hfin
  have hlim := isSuccLimit_of_internalScottRank_eq_selfStabilizationOrdinal h
  have hge : ω ≤ internalScottRank (L := L) M := Ordinal.omega0_le_of_isSuccLimit hlim
  exact (internalScottRank_lt_omega0 M).not_ge hge

/-- Every finite relational structure satisfies
`internalScottRank M = selfStabilizationOrdinal M + 1`. -/
theorem internalScottRank_eq_selfStabilizationOrdinal_add_one_of_finite [Finite M] :
    internalScottRank (L := L) M = selfStabilizationOrdinal (L := L) M + 1 := by
  rcases internalScottRank_eq_selfStabilizationOrdinal_or_add_one (L := L) (M := M) with h | h
  · exact False.elim (not_infinite_iff_finite.mpr ‹Finite M›
      (infinite_of_internalScottRank_eq_selfStabilizationOrdinal h))
  · exact h

end Dichotomy

section RankOne

variable {L : Language.{u, v}} [L.IsRelational]
variable {M : Type w} [L.Structure M]

/-- Since `1 ≤ internalScottRank M` unconditionally, having internal Scott rank `1` is equivalent
to having internal Scott rank at most `1`. -/
theorem internalScottRank_eq_one_iff_le_one :
    internalScottRank (L := L) M = 1 ↔ internalScottRank (L := L) M ≤ 1 :=
  ⟨le_of_eq, fun h ↦ le_antisymm h one_le_internalScottRank⟩

/-- A relational structure has internal Scott rank `1` if and only if every finite tuple has orbit
rank `0`. -/
theorem internalScottRank_eq_one_iff_forall_orbitRank_eq_zero :
    internalScottRank (L := L) M = 1 ↔ ∀ (n : ℕ) (a : Fin n → M), orbitRank (L := L) a = 0 := by
  simp only [internalScottRank_eq_one_iff_le_one, internalScottRank_le_iff, Order.lt_one_iff]

/-- The least internal stabilization ordinal of `M` is `0` if and only if `M` stabilizes internally
at `0`. -/
theorem selfStabilizationOrdinal_eq_zero_iff_selfStabilizesCompletely_zero :
    selfStabilizationOrdinal (L := L) M = 0 ↔
      SelfStabilizesCompletely (L := L) M (0 : Ordinal.{w}) := by
  rw [← selfStabilizationOrdinal_le_iff]
  exact ⟨le_of_eq, fun h ↦ le_antisymm h bot_le⟩

/-- A relational structure has internal Scott rank `1` if and only if its least internal
stabilization ordinal is `0`. -/
theorem internalScottRank_eq_one_iff_selfStabilizationOrdinal_eq_zero :
    internalScottRank (L := L) M = 1 ↔ selfStabilizationOrdinal (L := L) M = 0 := by
  rw [internalScottRank_eq_one_iff_forall_orbitRank_eq_zero,
    selfStabilizationOrdinal_eq_iSup_orbitRank, Ordinal.iSup_eq_zero_iff, Sigma.forall]

/-- A relational structure `M` has internal Scott rank `1` if and only if `(M, M)` is an
`L`-extension pair (`L.IsExtensionPair M M`). -/
theorem internalScottRank_eq_one_iff_isExtensionPair :
    internalScottRank (L := L) M = 1 ↔ L.IsExtensionPair M M := by
  refine ⟨fun h ↦ ?_, IsExtensionPair.internalScottRank_eq_one⟩
  have hs0 : SelfStabilizesCompletely (L := L) M (0 : Ordinal.{w}) :=
    selfStabilizationOrdinal_eq_zero_iff_selfStabilizesCompletely_zero.mp
      (internalScottRank_eq_one_iff_selfStabilizationOrdinal_eq_zero.mp h)
  rw [selfStabilizesCompletely_def] at hs0
  rw [isExtensionPair_iff_forall_exists_snoc]
  intro n a b hab x
  have h1 : BFEquiv (L := L) (1 : Ordinal.{w}) n a b := by
    simpa using (hs0 n a b).mp (BFEquiv.zero.mpr hab)
  exact ((BFEquiv.one a b).mp h1).2.1 x

/-- Six-way `List.TFAE` characterization of relational structures of internal Scott rank `1`,
without cardinality or nonemptiness assumptions. -/
theorem internalScottRank_eq_one_tfae :
    List.TFAE
      [internalScottRank (L := L) M = 1,
        internalScottRank (L := L) M ≤ 1,
        selfStabilizationOrdinal (L := L) M = 0,
        SelfStabilizesCompletely (L := L) M (0 : Ordinal.{w}),
        ∀ (n : ℕ) (a : Fin n → M), orbitRank (L := L) a = 0,
        L.IsExtensionPair M M] := by
  tfae_have 1 ↔ 2 := internalScottRank_eq_one_iff_le_one
  tfae_have 1 ↔ 3 := internalScottRank_eq_one_iff_selfStabilizationOrdinal_eq_zero
  tfae_have 3 ↔ 4 := selfStabilizationOrdinal_eq_zero_iff_selfStabilizesCompletely_zero
  tfae_have 1 ↔ 5 := internalScottRank_eq_one_iff_forall_orbitRank_eq_zero
  tfae_have 1 ↔ 6 := internalScottRank_eq_one_iff_isExtensionPair
  tfae_finish

/-- For a countable relational structure `M`, `internalScottRank M = 1` if and only if `M` is
atomically homogeneous: finite tuples of equal length have the same atomic type precisely when some
automorphism of `M` carries one to the other. -/
theorem internalScottRank_eq_one_iff_sameAtomicType_iff_exists_equiv [Countable M] :
    internalScottRank (L := L) M = 1 ↔
      ∀ (n : ℕ) (a b : Fin n → M),
        (SameAtomicType (L := L) a b ↔ ∃ σ : M ≃[L] M, σ ∘ a = b) := by
  rw [internalScottRank_eq_one_iff_forall_orbitRank_eq_zero]
  constructor
  · intro h n a b
    have hr := bfEquiv_orbitRank_iff_exists_equiv_comp_eq (L := L) a b
    rwa [h n a, BFEquiv.zero] at hr
  · intro h n a
    apply le_antisymm _ bot_le
    apply orbitRank_le
    rw [mem_orbitStable_iff_of_countable]
    intro b hab
    exact (h n a b).mp (BFEquiv.zero.mp hab)

/-- Nontrivial finite positive witness: there exists a nontrivial finite relational structure whose
internal Scott rank equals `1` (witnessed by `Bool` in the empty language). -/
theorem exists_nontrivial_internalScottRank_eq_one :
    ∃ (L : Language.{0, 0}) (_ : L.IsRelational) (M : Type) (_ : L.Structure M)
      (_ : Nontrivial M) (_ : Finite M),
      internalScottRank (L := L) M = 1 := by
  let S : Language.empty.Structure Bool := Language.emptyStructure
  exact ⟨Language.empty, inferInstance, Bool, S, inferInstance, inferInstance,
    @internalScottRank_empty Bool S⟩

/-- Nontrivial finite negative witness: there exists a nontrivial finite relational structure whose
internal Scott rank is not `1` (witnessed by `K₂ ⊔ K₃` on `Fin 2 ⊕ Fin 3`, which has internal Scott
rank `3`). -/
theorem exists_nontrivial_internalScottRank_ne_one :
    ∃ (L : Language.{0, 0}) (_ : L.IsRelational) (M : Type) (_ : L.Structure M)
      (_ : Nontrivial M) (_ : Finite M),
      internalScottRank (L := L) M ≠ 1 := by
  let S : Language.graph.Structure (Fin 2 ⊕ Fin 3) :=
    (completeGraph (Fin 2) ⊕g completeGraph (Fin 3)).structure
  refine ⟨Language.graph, inferInstance, Fin 2 ⊕ Fin 3, S,
    ⟨Sum.inl 0, Sum.inr 0, by simp⟩, inferInstance, ?_⟩
  have h3 : @internalScottRank Language.graph _ (Fin 2 ⊕ Fin 3) S = 3 :=
    internalScottRank_completeGraph_two_sum_three
  rw [h3]
  intro h
  have hlt : (1 : Ordinal.{0}) < 3 := by
    calc (1 : Ordinal.{0}) < 1 + 1 := lt_add_one 1
      _ = 2 := one_add_one_eq_two
      _ < 2 + 1 := lt_add_one 2
      _ = 3 := (Nat.cast_add_one 2).symm
  exact hlt.ne' h

end RankOne

section HeightLowerBound

variable {L : Language.{u, v}} [L.IsRelational]
variable {M : Type w} [L.Structure M]

/-- Constant-map relational pullback structure on a carrier `N` induced from a fixed element
`m₀ : M`, agreeing with `M` on all nullary relations. -/
@[instance_reducible]
private def constPullbackStructure (N : Type) (m₀ : M) : L.Structure N where
  funMap f _ := isEmptyElim f
  RelMap r _ := Structure.RelMap (M := M) r (fun _ ↦ m₀)

private theorem nonempty_equiv_constPullback_of_scottHeight_eq_zero [Countable M]
    (hlt : scottHeight (L := L) M = 0) (N : Type) [Countable N] (m₀ : M) :
    Nonempty (M ≃ N) := by
  let _ : L.Structure N := constPullbackStructure N m₀
  have h : Nonempty (M ≃[L] N) := by
    rw [nonempty_equiv_iff_bfEquiv_scottHeight (L := L) (M := M) (N := N), hlt,
      BFEquiv.zero, TauCeti.sameAtomicType_iff]
    refine ⟨fun i ↦ i.elim0, fun {k} r f ↦ ?_⟩
    cases k with
    | zero =>
      change Structure.RelMap (M := M) r (elim0 ∘ f) ↔
        Structure.RelMap (M := M) r (fun _ ↦ m₀)
      exact iff_of_eq (congrArg (Structure.RelMap (M := M) r) (Subsingleton.elim _ _))
    | succ k => exact (f 0).elim0
  exact h.map fun e ↦ e.toEquiv

/-- Every countable relational structure `M` (including when `M` is empty) has external Scott
height at least `1`. -/
theorem one_le_scottHeight [Countable M] : 1 ≤ scottHeight (L := L) M := by
  by_contra hlt
  rw [not_le, Order.lt_one_iff] at hlt
  by_cases hM : Nonempty M
  · obtain ⟨m₀⟩ := hM
    obtain ⟨e1⟩ := nonempty_equiv_constPullback_of_scottHeight_eq_zero hlt Unit m₀
    obtain ⟨e2⟩ := nonempty_equiv_constPullback_of_scottHeight_eq_zero hlt Bool m₀
    have hcard : Unit ≃ Bool := e1.symm.trans e2
    exact Bool.false_ne_true (hcard.symm.injective (Subsingleton.elim _ _))
  · rw [not_nonempty_iff] at hM
    let _ : L.Structure Unit :=
      { funMap := fun f _ ↦ isEmptyElim f
        RelMap := fun {k} r _ ↦
          match k, r with
          | 0, r => Structure.RelMap (M := M) r Fin.elim0
          | _ + 1, _ => False }
    have h1 : Nonempty (M ≃[L] Unit) := by
      rw [nonempty_equiv_iff_bfEquiv_scottHeight (L := L) (M := M) (N := Unit), hlt,
        BFEquiv.zero, TauCeti.sameAtomicType_iff]
      refine ⟨fun i ↦ i.elim0, fun {k} r f ↦ ?_⟩
      cases k with
      | zero =>
        change Structure.RelMap (M := M) r (elim0 ∘ f) ↔
          Structure.RelMap (M := M) r Fin.elim0
        exact iff_of_eq (congrArg (Structure.RelMap (M := M) r) (Subsingleton.elim _ _))
      | succ k => exact (f 0).elim0
    obtain ⟨e1⟩ := h1
    exact isEmptyElim (e1.symm ())

/-- Every empty relational structure has external Scott height equal to `1`. -/
theorem scottHeight_eq_one_of_isEmpty [IsEmpty M] : scottHeight (L := L) M = 1 := by
  apply le_antisymm _ one_le_scottHeight
  apply scottHeight_le
  rw [stabilizesCompletely_def]
  intro N _ _ n a b hab
  cases n with
  | zero =>
    have hback := ((BFEquiv.one a b).mp hab).2.2
    have hN : IsEmpty N := ⟨fun y ↦ let ⟨x, _⟩ := hback y; isEmptyElim x⟩
    exact (BFEquiv.add_one 1 a b).mpr
      ⟨hab, fun x ↦ isEmptyElim x, fun y ↦ isEmptyElim y⟩
  | succ n => exact isEmptyElim (a 0)

end HeightLowerBound

end FirstOrder.Language
