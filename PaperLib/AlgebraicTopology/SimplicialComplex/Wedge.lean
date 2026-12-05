module

public import PaperLib.AlgebraicTopology.SimplicialComplex.LocallyInjective
public import TauCeti.AlgebraicTopology.SimplicialComplex.CombinatorialManifold.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.Pure

import TauCeti.AlgebraicTopology.SimplicialComplex.CombinatorialManifold.Map
import TauCeti.AlgebraicTopology.SimplicialComplex.Join.Combinatorial
import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Stellar.Pure

/-!
# Simplicial Wedges, Seed Complexes, and Minimal Non-Face Color Sequences

Develops the simplicial wedge `K.wedge v` (doubling `v` into twins `some v`, `none`), proves the
edge-subdivision = suspension identity and preservation of purity and combinatorial spheres,
characterizes minimal finite non-faces of wedges, proves the seedness criterion via explicit
unwedging, and develops MNF color sequences for simplicial isomorphism testing.

## Main declarations

- `SimplicialEquiv.map_eq`, `ofMapEq`, `nonempty_simplicialEquiv_iff_exists_map_eq`,
  `SimplicialEquiv.isMinimalNonFace_iff`, `isCombinatorialSphere_iff`,
  `map_eq_iff_forall_isMinimalNonFace_iff`.
- `PreAbstractSimplicialComplex.wedge`, `AbstractSimplicialComplex.wedge`, `mem_wedge_iff`,
  `link_wedge_none`, `link_wedge_some`, `wedgeSuspensionEquiv`,
  `stellarSubdivision_wedge_eq_map_join`, `isPure_wedge`, `IsCombinatorialSphere.wedge`.
- `AbstractSimplicialComplex.toPre_isMinimalNonFace_iff`, `isMinimalNonFace_wedge_iff`,
  `IsWedgePair`, `IsSeedCondition`, `unwedge`, `unwedgeEquiv`,
  `map_unwedge_wedge_eq`, `isSeedCondition_iff_not_exists_wedge`.
- `mnfFinset`, `mnfColorSeq`, `mnfColorList`, `mnfColorSeq_map`, `map_mnfColorSeq_univ_eq`,
  `exists_equiv_map_eq_iff_exists_colorSeq_mnf_bij`, and nontrivial `Fin 2`/`Fin 3` witnesses.
-/

public section

universe u
open Finset

namespace PreAbstractSimplicialComplex

/-! ### 1. Simplicial equivalence bridges -/

section SimplicialEquivBridge
variable {α β : Type*} {K : PreAbstractSimplicialComplex α} {L : PreAbstractSimplicialComplex β}

private lemma map_symm_map (e : α ≃ β) (τ : Finset β) :
    (τ.map e.symm.toEmbedding).map e.toEmbedding = τ := by ext y; simp

private lemma mem_map_equiv_iff [DecidableEq β] (e : α ≃ β) {τ : Finset β} :
    τ ∈ K.map e ↔ τ.map e.symm.toEmbedding ∈ K := by
  rw [mem_map_iff]
  refine ⟨fun ⟨σ, hσ, h⟩ ↦ ?_, fun h ↦ ⟨τ.map e.symm.toEmbedding, h, by
    ext y; simp only [mem_image, mem_map_equiv]
    exact ⟨fun ⟨_, ha, h'⟩ ↦ h' ▸ ha,
      fun hy ↦ ⟨e.symm y, by simpa using hy, e.apply_symm_apply y⟩⟩⟩⟩
  rwa [show τ.map e.symm.toEmbedding = σ from by
    ext x; rw [mem_map_equiv, ← h, mem_image]
    exact ⟨fun ⟨_, ha, h'⟩ ↦ e.injective h' ▸ ha, fun hx ↦ ⟨x, hx, rfl⟩⟩]

/-- A simplicial equivalence `e : K.SimplicialEquiv L` identifies `K.map e` with `L`. -/
theorem SimplicialEquiv.map_eq [DecidableEq β] (e : SimplicialEquiv K L) : K.map e = L :=
  SetLike.ext fun _ ↦ by
    rw [show K.map e = K.map e.toEquiv from rfl, mem_map_equiv_iff e.toEquiv, ← e.map_mem_iff,
      map_symm_map]

/-- Construct a `SimplicialEquiv K L` from a bijection `e : α ≃ β` satisfying `K.map e = L`. -/
def SimplicialEquiv.ofMapEq [DecidableEq β] (e : α ≃ β) (h : K.map e = L) :
    SimplicialEquiv K L where
  toEquiv := e
  map_mem_iff' σ := by
    rw [← h, mem_map_iff, map_eq_image]
    exact ⟨fun ⟨_, hτ, hEq⟩ ↦ image_injective e.injective hEq ▸ hτ, fun hσ ↦ ⟨σ, hσ, rfl⟩⟩

lemma SimplicialEquiv.ofMapEq_def [DecidableEq β] (e : α ≃ β) (h : K.map e = L) :
    (SimplicialEquiv.ofMapEq e h).toEquiv = e := (rfl)

@[simp, grind =] lemma SimplicialEquiv.ofMapEq_apply [DecidableEq β] (e : α ≃ β) (h : K.map e = L)
    (x : α) : SimplicialEquiv.ofMapEq e h x = e x := (rfl)

@[simp, grind =] lemma SimplicialEquiv.ofMapEq_symm_apply [DecidableEq β] (e : α ≃ β)
    (h : K.map e = L) (y : β) : (SimplicialEquiv.ofMapEq e h).symm y = e.symm y := (rfl)

/-- Existence of `SimplicialEquiv K L` is equivalent to `∃ e : α ≃ β, K.map e = L`. -/
theorem nonempty_simplicialEquiv_iff_exists_map_eq [DecidableEq β] :
    Nonempty (SimplicialEquiv K L) ↔ ∃ e : α ≃ β, K.map e = L :=
  ⟨fun ⟨e⟩ ↦ ⟨e.toEquiv, e.map_eq⟩, fun ⟨e, h⟩ ↦ ⟨SimplicialEquiv.ofMapEq e h⟩⟩

/-- A simplicial equivalence preserves and reflects minimal finite non-faces. -/
@[simp, grind =] theorem SimplicialEquiv.isMinimalNonFace_iff (e : SimplicialEquiv K L)
    (S : Finset α) : L.IsMinimalNonFace (S.map e.toEquiv.toEmbedding) ↔ K.IsMinimalNonFace S := by
  rw [PreAbstractSimplicialComplex.isMinimalNonFace_iff,
    PreAbstractSimplicialComplex.isMinimalNonFace_iff, map_nonempty, e.map_mem_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun h T hT hTS ↦ (e.map_mem_iff T).mp (h (map_nonempty.mpr hT) (map_ssubset_map.mpr hTS)),
     fun h U hU hUS ↦ ?_⟩
  have hTU := map_symm_map e.toEquiv U
  exact hTU ▸ (e.map_mem_iff _).mpr (h (map_nonempty.mpr hU) (map_ssubset_map.mp (hTU.symm ▸ hUS)))

/-- A simplicial equivalence preserves and reflects combinatorial `n`-spheres. -/
theorem SimplicialEquiv.isCombinatorialSphere_iff [DecidableEq α] [DecidableEq β]
    (e : SimplicialEquiv K L) (n : ℕ) : L.IsCombinatorialSphere n ↔ K.IsCombinatorialSphere n :=
  ⟨fun hL ↦ e.symm.map_eq ▸ hL.map e.symm e.symm.toEquiv.injective,
   fun hK ↦ e.map_eq ▸ hK.map e e.toEquiv.injective⟩

/-- A bijection `e : α ≃ β` satisfies `K.map e = L` iff it preserves and reflects minimal finite
non-faces. -/
theorem map_eq_iff_forall_isMinimalNonFace_iff [DecidableEq β] (e : α ≃ β) :
    K.map e = L ↔
      ∀ S : Finset α, K.IsMinimalNonFace S ↔ L.IsMinimalNonFace (S.map e.toEmbedding) := by
  refine ⟨fun h S ↦ ((SimplicialEquiv.ofMapEq e h).isMinimalNonFace_iff S).symm, fun hmnf ↦ ?_⟩
  refine (SimplicialEquiv.mk e fun σ ↦ ⟨fun hσ ↦ by_contra fun hnot ↦ ?_,
    fun hσ ↦ by_contra fun hnot ↦ ?_⟩).map_eq
  · obtain ⟨T, hTs, hTm⟩ :=
      exists_subset_isMinimalNonFace (map_nonempty.mp (L.isRelLowerSet_faces hσ).1) hnot
    have hU := isMinimalNonFace_iff.mp ((hmnf T).mp hTm)
    exact hU.2.1 ((L.isRelLowerSet_faces hσ).2 (map_subset_map.mpr hTs) hU.1)
  · obtain ⟨U, hUs, hUm⟩ :=
      exists_subset_isMinimalNonFace (map_nonempty.mpr (K.isRelLowerSet_faces hσ).1) hnot
    have hTU := map_symm_map e U; have hT := isMinimalNonFace_iff.mp ((hmnf _).mpr (hTU.symm ▸ hUm))
    exact hT.2.1 ((K.isRelLowerSet_faces hσ).2 (map_subset_map.mp (hTU.symm ▸ hUs)) hT.1)
end SimplicialEquivBridge

/-! ### 2. The simplicial wedge construction -/

section Wedge
variable {ι : Type*} [DecidableEq ι]

private lemma image_elim_image_some (v : ι) (σ : Finset ι) :
    (σ.image some).image (Option.elim' v id) = σ := by ext u; simp [image_image]

private lemma image_elim_insert_none_image_some (v : ι) {σ : Finset ι} (hv : v ∈ σ) :
    (insert none (σ.image some)).image (Option.elim' v id) = σ := by
  rw [image_insert, Option.elim'_none, image_elim_image_some, insert_eq_of_mem hv]

private lemma erase_twin_image_some (v : ι) {σ : Finset ι} (hv : v ∉ σ) :
    (((σ.image some).erase none).erase (some v)).image (Option.elim' v id) = σ := by
  have h1 : none ∉ σ.image some := by simp
  have h2 : some v ∉ σ.image some := by simp [hv]
  rw [erase_eq_of_notMem h1, erase_eq_of_notMem h2, image_elim_image_some]

private lemma image_some_image_elim_of_notMem_none (v : ι) {ρ : Finset (Option ι)}
    (hnone : none ∉ ρ) : (ρ.image (Option.elim' v id)).image some = ρ := by
  ext (_ | u); · simp [hnone]
  · simp only [mem_image, Option.some.injEq]
    exact ⟨fun ⟨_, ⟨y, hy, rfl⟩, h⟩ ↦ by cases y with
      | none => exact absurd hy hnone | some _ => exact h ▸ hy,
      fun hu ↦ ⟨u, ⟨some u, hu, rfl⟩, rfl⟩⟩

private lemma eq_insert_none_image_some_elim (v : ι) {S : Finset (Option ι)}
    (h1 : some v ∈ S) (h2 : none ∈ S) :
    S = insert none ((S.image (Option.elim' v id)).image some) := by
  ext (_ | u); · simp [h2]
  · simp only [mem_insert, Option.some_ne_none, false_or, mem_image, Option.some.injEq]
    by_cases huv : u = v
    · exact ⟨fun _ ↦ ⟨v, ⟨none, h2, rfl⟩, huv.symm⟩, fun _ ↦ huv ▸ h1⟩
    · exact ⟨fun hu ↦ ⟨u, ⟨some u, hu, rfl⟩, rfl⟩, fun ⟨_, ⟨y, hyS, rfl⟩, h⟩ ↦ by
        cases y with | none => exact absurd h.symm huv | some _ => exact h ▸ hyS⟩

/-- The **simplicial wedge** `K.wedge v` of `K` at vertex `v`, doubling `v` into twins
`some v` and `none` on `Option ι`. -/
def wedge (K : PreAbstractSimplicialComplex ι) (v : ι) :
    PreAbstractSimplicialComplex (Option ι) where
  faces := {τ : Finset (Option ι) | τ.Nonempty ∧
    if some v ∈ τ ∧ none ∈ τ then τ.image (Option.elim' v id) ∈ K
    else ((some v ∈ τ ∨ none ∈ τ) → ({v} : Finset ι) ∈ K) ∧
      (((τ.erase none).erase (some v)).image (Option.elim' v id) = ∅ ∨
        ((τ.erase none).erase (some v)).image (Option.elim' v id) ∈ K)}
  isRelLowerSet_faces := by
    rintro τ ⟨hτne, hτ⟩; refine ⟨hτne, fun {σ} hστ hσne ↦ ⟨hσne, ?_⟩⟩
    by_cases hτb : some v ∈ τ ∧ none ∈ τ
    · rw [ite_eq_left hτb] at hτ
      by_cases hσb : some v ∈ σ ∧ none ∈ σ
      · rw [ite_eq_left hσb]; exact (K.isRelLowerSet_faces hτ).2 (image_mono _ hστ) (hσne.image _)
      · rw [ite_eq_right hσb]
        exact ⟨fun _ ↦ singleton_mem_of_mem hτ (mem_image.mpr ⟨none, hτb.2, rfl⟩),
          (eq_empty_or_nonempty _).imp_right fun hρ ↦ (K.isRelLowerSet_faces hτ).2
            (image_mono _ (((erase_subset _ _).trans (erase_subset _ _)).trans hστ)) hρ⟩
    · rw [ite_eq_right hτb] at hτ; rw [ite_eq_right fun ⟨h1, h2⟩ ↦ hτb ⟨hστ h1, hστ h2⟩]
      have hsub : ((σ.erase none).erase (some v)).image (Option.elim' v id) ⊆
          ((τ.erase none).erase (some v)).image (Option.elim' v id) :=
        image_mono _ (erase_subset_erase _ (erase_subset_erase _ hστ))
      exact ⟨fun h ↦ hτ.1 (h.imp (fun h1 ↦ hστ h1) fun h2 ↦ hστ h2),
        hτ.2.elim (fun h0 ↦ Or.inl (subset_empty.mp (hsub.trans (subset_of_eq h0)))) fun hm ↦
          (eq_empty_or_nonempty _).imp_right fun hρ ↦ (K.isRelLowerSet_faces hm).2 hsub hρ⟩

lemma wedge_def (K : PreAbstractSimplicialComplex ι) (v : ι) :
    (K.wedge v).faces = {τ : Finset (Option ι) | τ.Nonempty ∧
      if some v ∈ τ ∧ none ∈ τ then τ.image (Option.elim' v id) ∈ K
      else ((some v ∈ τ ∨ none ∈ τ) → ({v} : Finset ι) ∈ K) ∧
        (((τ.erase none).erase (some v)).image (Option.elim' v id) = ∅ ∨
          ((τ.erase none).erase (some v)).image (Option.elim' v id) ∈ K)} := (rfl)

@[simp, grind =] theorem mem_wedge_iff {K : PreAbstractSimplicialComplex ι} {v : ι}
    {τ : Finset (Option ι)} :
    τ ∈ K.wedge v ↔ τ.Nonempty ∧
      if some v ∈ τ ∧ none ∈ τ then τ.image (Option.elim' v id) ∈ K
      else ((some v ∈ τ ∨ none ∈ τ) → ({v} : Finset ι) ∈ K) ∧
        (((τ.erase none).erase (some v)).image (Option.elim' v id) = ∅ ∨
          ((τ.erase none).erase (some v)).image (Option.elim' v id) ∈ K) := (Iff.rfl)

@[grind =] theorem singleton_mem_wedge_iff {K : PreAbstractSimplicialComplex ι} {v : ι}
    (x : Option ι) :
    ({x} : Finset (Option ι)) ∈ K.wedge v ↔ ({Option.elim' v id x} : Finset ι) ∈ K := by
  rcases x with _ | u; · simp [mem_wedge_iff]
  · by_cases huv : u = v; · subst huv; simp [mem_wedge_iff]
    · have h1 : some v ∉ ({some u} : Finset (Option ι)) := by simp [Ne.symm huv]
      have h2 : none ∉ ({some u} : Finset (Option ι)) := by simp
      simp [mem_wedge_iff, h1, h2]

@[grind =] theorem pair_twin_mem_wedge_iff {K : PreAbstractSimplicialComplex ι} {v : ι} :
    ({some v, none} : Finset (Option ι)) ∈ K.wedge v ↔ ({v} : Finset ι) ∈ K := by
  simp [mem_wedge_iff]

/-- If `{v} ∈ K`, then the twin edge `{some v, none}` is a face of `K.wedge v`. -/
theorem pair_twin_mem_wedge {K : PreAbstractSimplicialComplex ι} {v : ι}
    (hv : ({v} : Finset ι) ∈ K) : ({some v, none} : Finset (Option ι)) ∈ K.wedge v :=
  pair_twin_mem_wedge_iff.mpr hv

private lemma insert_none_image_some_mem_wedge {K : PreAbstractSimplicialComplex ι} {v : ι}
    (hv : ({v} : Finset ι) ∈ K) {σ : Finset ι} (hσ : σ ∈ K) :
    insert none (σ.image some) ∈ K.wedge v := by
  rw [mem_wedge_iff]; refine ⟨insert_nonempty _ _, ?_⟩
  by_cases hvσ : v ∈ σ
  · rw [ite_eq_left ⟨mem_insert_of_mem (mem_image_of_mem some hvσ), mem_insert_self _ _⟩,
      image_elim_insert_none_image_some v hvσ]; exact hσ
  · rw [ite_eq_right (by simp [hvσ]), erase_insert (by simp),
      erase_eq_of_notMem (by simp [hvσ]), image_elim_image_some]; exact ⟨fun _ ↦ hv, Or.inr hσ⟩

/-- Swapping the twin vertices `some v` and `none` fixes `K.wedge v`. -/
@[simp] theorem map_swap_wedge (K : PreAbstractSimplicialComplex ι) (v : ι) :
    (K.wedge v).map (Equiv.swap (some v) none) = K.wedge v := by
  let s := Equiv.swap (some v) none
  have helim : ∀ τ : Finset (Option ι),
      (τ.image s).image (Option.elim' v id) = τ.image (Option.elim' v id) := fun τ ↦ by
    rw [image_image]; refine image_congr fun x _ ↦ ?_
    rcases x with _ | u; · simp [s, Equiv.swap_apply_right]
    · by_cases huv : u = v; · subst huv; simp [s, Equiv.swap_apply_left]
      · rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne
          (fun h ↦ huv (Option.some_injective _ h)) (Option.some_ne_none u)]
  have herase : ∀ τ : Finset (Option ι),
      ((τ.image s).erase none).erase (some v) = (τ.erase none).erase (some v) := fun τ ↦ by
    ext x; simp only [mem_erase, mem_image]
    exact ⟨fun ⟨h1, h2, _, hy, h⟩ ↦
      ⟨h1, h2, s.injective (h.trans (Equiv.swap_apply_of_ne_of_ne h1 h2).symm) ▸ hy⟩,
      fun ⟨h1, h2, hx⟩ ↦ ⟨h1, h2, x, hx, Equiv.swap_apply_of_ne_of_ne h1 h2⟩⟩
  refine SetLike.ext fun τ ↦ ?_
  have hmap : τ.map s.symm.toEmbedding = τ.image s := by rw [Equiv.symm_swap, map_eq_image]; rfl
  have h1 : some v ∈ τ.image s ↔ none ∈ τ := by
    rw [← hmap, mem_map_equiv]; simp [s, Equiv.swap_apply_left]
  have h2 : none ∈ τ.image s ↔ some v ∈ τ := by
    rw [← hmap, mem_map_equiv]; simp [s, Equiv.swap_apply_right]
  rw [mem_map_equiv_iff, hmap, mem_wedge_iff, mem_wedge_iff]
  simp only [image_nonempty, helim, herase, h1, h2, and_comm, or_comm]

/-- If `{v} ∈ K`, the link of `none` in `K.wedge v` is `K.map some`. -/
theorem link_wedge_none {K : PreAbstractSimplicialComplex ι} {v : ι}
    (hv : ({v} : Finset ι) ∈ K) : link (K.wedge v) {none} = K.map some := by
  refine SetLike.ext fun ρ ↦ ?_
  rw [mem_link_nonempty, mem_map_iff, disjoint_singleton_right, union_singleton]
  refine ⟨fun ⟨hρne, hnone, hins⟩ ↦
      ⟨ρ.image (Option.elim' v id), ?_, image_some_image_elim_of_notMem_none v hnone⟩,
    fun ⟨_, hσ, hEq⟩ ↦ hEq ▸
      ⟨(K.isRelLowerSet_faces hσ).1.image some, by simp, insert_none_image_some_mem_wedge hv hσ⟩⟩
  rw [mem_wedge_iff] at hins
  by_cases hvρ : some v ∈ ρ
  · rw [ite_eq_left ⟨mem_insert_of_mem hvρ, mem_insert_self none ρ⟩] at hins
    have hvimg : v ∈ ρ.image (Option.elim' v id) := mem_image.mpr ⟨some v, hvρ, rfl⟩
    exact (show (insert none ρ).image (Option.elim' v id) = ρ.image (Option.elim' v id) by
      rw [image_insert, Option.elim'_none, insert_eq_of_mem hvimg]) ▸ hins.2
  · rw [ite_eq_right (by simp [hvρ]), erase_insert hnone, erase_eq_of_notMem hvρ] at hins
    exact hins.2.2.resolve_left (hρne.image _).ne_empty

/-- If `{v} ∈ K`, the link of `some v` in `K.wedge v` is `K` relabeled by `v ↦ none`,
`u ↦ some u` (`u ≠ v`). -/
theorem link_wedge_some {K : PreAbstractSimplicialComplex ι} {v : ι}
    (hv : ({v} : Finset ι) ∈ K) :
    link (K.wedge v) {some v} = K.map (fun u ↦ if u = v then none else some u) := by
  have hswap : (link (K.wedge v) {none}).map (Equiv.swap (some v) none) =
      link (K.wedge v) {some v} := SetLike.ext fun ρ ↦ by
    rw [mem_map_equiv_iff, mem_link_nonempty, mem_link_nonempty, map_nonempty,
      disjoint_singleton_right, disjoint_singleton_right,
      show none ∉ ρ.map (Equiv.swap (some v) none).symm.toEmbedding ↔ some v ∉ ρ by
        rw [mem_map_equiv]; simp [Equiv.swap_apply_right],
      show ρ.map (Equiv.swap (some v) none).symm.toEmbedding ∪ {none} =
          (ρ ∪ {some v}).map (Equiv.swap (some v) none).symm.toEmbedding by
        ext x; simp [mem_map_equiv],
      ← mem_map_equiv_iff (Equiv.swap (some v) none), map_swap_wedge]
  rw [← hswap, link_wedge_none hv, map_map]; congr 1; ext u
  by_cases huv : u = v; · subst huv; simp [Equiv.swap_apply_left]
  · rw [Function.comp_apply, ite_eq_right huv, Equiv.swap_apply_of_ne_of_ne
      (fun h ↦ huv (Option.some_injective _ h)) (Option.some_ne_none u)]
end Wedge
end PreAbstractSimplicialComplex

namespace AbstractSimplicialComplex
section Wedge
variable {ι : Type*} [DecidableEq ι]

/-- The **simplicial wedge** of an `AbstractSimplicialComplex` at vertex `v`. -/
def wedge (K : AbstractSimplicialComplex ι) (v : ι) : AbstractSimplicialComplex (Option ι) :=
  PreAbstractSimplicialComplex.toAbstractSimplicialComplex (Option ι)
    (K.toPreAbstractSimplicialComplex.wedge v) fun x ↦
      (PreAbstractSimplicialComplex.singleton_mem_wedge_iff x).mpr
        (K.singleton_mem (Option.elim' v id x))

lemma wedge_def (K : AbstractSimplicialComplex ι) (v : ι) :
    K.wedge v = PreAbstractSimplicialComplex.toAbstractSimplicialComplex (Option ι)
      (K.toPreAbstractSimplicialComplex.wedge v) (fun x ↦
        (PreAbstractSimplicialComplex.singleton_mem_wedge_iff x).mpr
          (K.singleton_mem (Option.elim' v id x))) := (rfl)

@[simp, grind =] theorem wedge_toPreAbstractSimplicialComplex
    (K : AbstractSimplicialComplex ι) (v : ι) :
    (K.wedge v).toPreAbstractSimplicialComplex = K.toPreAbstractSimplicialComplex.wedge v := (rfl)

@[simp, grind =] theorem mem_wedge_iff {K : AbstractSimplicialComplex ι} {v : ι}
    {τ : Finset (Option ι)} :
    τ ∈ K.wedge v ↔ τ.Nonempty ∧
      if some v ∈ τ ∧ none ∈ τ then τ.image (Option.elim' v id) ∈ K
      else ((τ.erase none).erase (some v)).image (Option.elim' v id) = ∅ ∨
        ((τ.erase none).erase (some v)).image (Option.elim' v id) ∈ K := by
  rw [← mem_toPreAbstractSimplicialComplex, wedge_toPreAbstractSimplicialComplex,
    PreAbstractSimplicialComplex.mem_wedge_iff]
  refine and_congr_right fun _ ↦ ?_; split_ifs; · exact Iff.rfl
  · exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun _ ↦ K.singleton_mem v, h⟩⟩

/-- The twin edge `{some v, none}` is always a face of `K.wedge v`. -/
theorem pair_twin_mem_wedge (K : AbstractSimplicialComplex ι) (v : ι) :
    ({some v, none} : Finset (Option ι)) ∈ K.wedge v :=
  PreAbstractSimplicialComplex.pair_twin_mem_wedge (K.singleton_mem v)
end Wedge
end AbstractSimplicialComplex

/-! ### 3. Edge-subdivision = suspension identity, purity, and combinatorial spheres -/

namespace PreAbstractSimplicialComplex
section WedgeSphere
variable {ι : Type*} [DecidableEq ι]

/-- Vertex bijection `Bool ⊕ ι ≃ Option (Option ι)` matching `∂Δ¹ ∗ K` with starring
`{some (some v), some none}` in `(K.wedge v).map some` at `none`. -/
def wedgeSuspensionEquiv (v : ι) : Bool ⊕ ι ≃ Option (Option ι) where
  toFun
    | Sum.inl false => some none
    | Sum.inl true => some (some v)
    | Sum.inr u => if u = v then none else some (some u)
  invFun
    | none => Sum.inr v
    | some none => Sum.inl false
    | some (some u) => if u = v then Sum.inl true else Sum.inr u
  left_inv
    | Sum.inl false => rfl
    | Sum.inl true => by simp
    | Sum.inr u => by by_cases huv : u = v <;> simp [huv]
  right_inv
    | none => by simp
    | some none => rfl
    | some (some u) => by by_cases huv : u = v <;> simp [huv]

lemma wedgeSuspensionEquiv_def (v : ι) (x : Bool ⊕ ι) :
    wedgeSuspensionEquiv v x = match x with
      | Sum.inl false => some none | Sum.inl true => some (some v)
      | Sum.inr u => if u = v then none else some (some u) := (rfl)

@[simp, grind =] lemma wedgeSuspensionEquiv_inl_false (v : ι) :
    wedgeSuspensionEquiv v (Sum.inl false) = some none := (rfl)

@[simp, grind =] lemma wedgeSuspensionEquiv_inl_true (v : ι) :
    wedgeSuspensionEquiv v (Sum.inl true) = some (some v) := (rfl)

@[simp, grind =] lemma wedgeSuspensionEquiv_inr (v u : ι) :
    wedgeSuspensionEquiv v (Sum.inr u) = if u = v then none else some (some u) := (rfl)

@[simp, grind =] lemma wedgeSuspensionEquiv_symm_none (v : ι) :
    (wedgeSuspensionEquiv v).symm none = Sum.inr v := (rfl)

@[simp, grind =] lemma wedgeSuspensionEquiv_symm_some_none (v : ι) :
    (wedgeSuspensionEquiv v).symm (some none) = Sum.inl false := (rfl)

@[simp, grind =] lemma wedgeSuspensionEquiv_symm_some_some (v u : ι) :
    (wedgeSuspensionEquiv v).symm (some (some u)) = if u = v then Sum.inl true else Sum.inr u :=
  (rfl)

/-- **Edge-subdivision = suspension identity**: starring `{some (some v), some none}` in
`(K.wedge v).map some` at `none` equals `join (simplexBoundary {false, true}) K` relabeled by
`wedgeSuspensionEquiv v`. -/
theorem stellarSubdivision_wedge_eq_map_join {K : PreAbstractSimplicialComplex ι} {v : ι}
    (hv : ({v} : Finset ι) ∈ K) :
    stellarSubdivision ((K.wedge v).map some)
      ({some (some v), some none} : Finset (Option (Option ι))) none =
    (join (simplexBoundary ({false, true} : Finset Bool)) K).map (wedgeSuspensionEquiv v) := by
  let e := wedgeSuspensionEquiv v
  refine SetLike.ext fun τ ↦ ?_; rw [mem_map_equiv_iff, mem_join_iff]
  set σ := τ.map e.symm.toEmbedding
  have hfalse : false ∈ σ.toLeft ↔ some none ∈ τ := by simp [σ, mem_toLeft, mem_map_equiv, e]
  have htrue : true ∈ σ.toLeft ↔ some (some v) ∈ τ := by simp [σ, mem_toLeft, mem_map_equiv, e]
  have hvmem : v ∈ σ.toRight ↔ none ∈ τ := by simp [σ, mem_toRight, mem_map_equiv, e]
  have humem : ∀ u, u ≠ v → (u ∈ σ.toRight ↔ some (some u) ∈ τ) := fun u huv ↦ by
    simp [σ, mem_toRight, mem_map_equiv, e, huv]
  have hS : (σ.toLeft = ∅ ∨ σ.toLeft ∈ simplexBoundary ({false, true} : Finset Bool)) ↔
      ¬ ({some (some v), some none} : Finset (Option (Option ι))) ⊆ τ := by
    rw [show ({false, true} : Finset Bool) = univ by decide, mem_simplexBoundary,
      Finset.ssubset_iff_subset_ne, insert_subset_iff, singleton_subset_iff, ← htrue, ← hfalse,
      ← show σ.toLeft ≠ univ ↔ ¬ (true ∈ σ.toLeft ∧ false ∈ σ.toLeft) from
        ⟨fun h ⟨ht, hf⟩ ↦ h (eq_univ_iff_forall.mpr fun b ↦ by cases b <;> assumption),
         fun h heq ↦ h (heq ▸ ⟨mem_univ _, mem_univ _⟩)⟩]
    rcases σ.toLeft.eq_empty_or_nonempty with h0 | hne
    · simp only [h0, true_or, true_iff, ne_eq]; decide
    · simp only [hne.ne_empty, false_or, hne, subset_univ, true_and]
  by_cases hnone : none ∈ τ
  · rw [mem_stellarSubdivision_iff]
    simp only [hnone, not_true_eq_false, false_and, false_or, true_and]
    rw [show ({some (some v), some none} : Finset (Option (Option ι))) ⊆ τ.erase none ↔
        ({some (some v), some none} : Finset (Option (Option ι))) ⊆ τ by simp [insert_subset_iff],
      ← hS]
    have hvR : v ∈ σ.toRight := hvmem.mpr hnone
    have hσne : σ.Nonempty := map_nonempty.mpr ⟨none, hnone⟩
    have hRne : σ.toRight ≠ ∅ := nonempty_iff_ne_empty.mp ⟨v, hvR⟩
    simp only [hσne, true_and, hRne, false_or]; refine and_congr_right fun _ ↦ ?_
    let ρ : Finset (Option ι) := insert none (σ.toRight.image some)
    have himg : ρ.image some = τ.erase none ∪ {some (some v), some none} := by
      ext (_ | _ | u); · simp [ρ]
      · simp [ρ]
      · by_cases huv : u = v; · subst huv; simp [ρ, image_image, mem_toRight.mp hvR]
        · simpa [ρ, image_image, huv] using humem u huv
    rw [mem_map_iff]
    refine ⟨fun ⟨η, hη, hηeq⟩ ↦ ?_, fun hRK ↦ ⟨ρ, insert_none_image_some_mem_wedge hv hRK, himg⟩⟩
    rw [image_injective (Option.some_injective _) (hηeq.trans himg.symm), mem_wedge_iff,
      ite_eq_left ⟨mem_insert_of_mem (mem_image_of_mem some hvR), mem_insert_self _ _⟩,
      image_elim_insert_none_image_some v hvR] at hη; exact hη.2
  · rw [mem_stellarSubdivision_iff_of_notMem hnone, ← hS]
    have hvR : v ∉ σ.toRight := fun h ↦ hnone (hvmem.mp h)
    let ρ : Finset (Option ι) := τ.preimage some (Option.some_injective _).injOn
    have hρsome : ρ.image some = τ := by ext (_ | y) <;> simp [ρ, hnone]
    have hρne : ρ.Nonempty ↔ σ.Nonempty := by
      rw [← image_nonempty (f := some), hρsome, ← map_nonempty (f := e.symm.toEmbedding)]
    have hρbase : ((ρ.erase none).erase (some v)).image (Option.elim' v id) = σ.toRight := by
      ext u; simp only [mem_image, mem_erase, ρ, mem_preimage]
      refine ⟨fun ⟨x, ⟨hx1, hx2, hxτ⟩, hxu⟩ ↦ ?_, fun hu ↦
        ⟨some u, ⟨by simp [show u ≠ v from fun h ↦ hvR (h ▸ hu)], Option.some_ne_none u,
          (humem u (fun h ↦ hvR (h ▸ hu))).mp hu⟩, rfl⟩⟩
      rcases x with _ | w; · exact absurd rfl hx2
      · simp only [Option.elim'_some, id_eq] at hxu; subst hxu
        exact (humem w (fun h ↦ hx1 (congrArg some h))).mpr hxτ
    have hnb : (σ.toLeft = ∅ ∨ σ.toLeft ∈ simplexBoundary ({false, true} : Finset Bool)) →
        ¬ (some v ∈ ρ ∧ none ∈ ρ) := fun hL ⟨h1, h2⟩ ↦ hS.mp hL
      (insert_subset_iff.mpr ⟨mem_preimage.mp h1, singleton_subset_iff.mpr (mem_preimage.mp h2)⟩)
    rw [mem_map_iff]
    refine ⟨fun ⟨⟨η, hη, hηeq⟩, hL⟩ ↦ ?_, fun ⟨hσne, hL, hR⟩ ↦ ⟨⟨ρ, ?_, hρsome⟩, hL⟩⟩
    · rw [image_injective (Option.some_injective _) (hηeq.trans hρsome.symm), mem_wedge_iff,
        ite_eq_right (hnb hL), hρbase] at hη; exact ⟨hρne.mp hη.1, hL, hη.2.2⟩
    · rw [mem_wedge_iff, ite_eq_right (hnb hL), hρbase]; exact ⟨hρne.mpr hσne, fun _ ↦ hv, hR⟩

/-- If `K` is pure of dimension `d` and `{v} ∈ K`, then `K.wedge v` is pure of dimension `d + 1`. -/
theorem isPure_wedge {K : PreAbstractSimplicialComplex ι} {v : ι} {d : ℕ}
    (hK : K.IsPure d) (hv : ({v} : Finset ι) ∈ K) : (K.wedge v).IsPure (d + 1) := by
  have hnot : ({none} : Finset (Option (Option ι))) ∉ (K.wedge v).map some := fun h ↦ by
    obtain ⟨_, _, hσ⟩ := mem_map_iff.mp h
    obtain ⟨_, -, hx⟩ := mem_image.mp (hσ ▸ mem_singleton_self none); exact Option.some_ne_none _ hx
  have hpair : ({some (some v), some none} : Finset (Option (Option ι))) ∈ (K.wedge v).map some :=
    mem_map_iff.mpr ⟨{some v, none}, pair_twin_mem_wedge hv, by simp⟩
  rw [← isPure_map_iff some (Option.some_injective _),
    ← isPure_stellarSubdivision_iff hpair hnot, stellarSubdivision_wedge_eq_map_join hv,
    isPure_map_iff _ (wedgeSuspensionEquiv v).injective, isPure_iff]
  intro σ hσ; obtain ⟨_, hL, hR⟩ := mem_join_iff.mp hσ
  obtain ⟨b, hb⟩ : ∃ b : Bool, σ.toLeft ⊆ {b} := hL.elim (fun h0 ↦ ⟨false, h0 ▸ empty_subset _⟩)
    fun hm ↦ let ⟨b, hb⟩ := (mem_simplexBoundary.mp hm).1; ⟨b, fun c hc ↦ by_contra fun hcb ↦
      (mem_simplexBoundary.mp hm).2.ne (Subset.antisymm (fun x _ ↦ by cases x <;> simp) fun x _ ↦ by
        cases x <;> cases b <;> cases c <;> simp_all)⟩
  obtain ⟨η, hη, hRsub, hc⟩ : ∃ η ∈ K, σ.toRight ⊆ η ∧ η.card = d + 1 :=
    hR.elim (fun h0 ↦ let ⟨η, hη, _, hc⟩ := hK.exists_coface hv; ⟨η, hη, h0 ▸ empty_subset _, hc⟩)
      (hK.exists_coface ·)
  refine ⟨({b} : Finset Bool).disjSum η, mem_join_iff.mpr
    ⟨⟨Sum.inl b, mem_disjSum.mpr (Or.inl ⟨b, mem_singleton_self b, rfl⟩)⟩,
     Or.inr (by rw [toLeft_disjSum, mem_simplexBoundary]; exact ⟨singleton_nonempty b, by
       cases b <;> decide⟩), Or.inr (by simpa [toRight_disjSum] using hη)⟩,
    fun x hx ↦ ?_, by simp [card_disjSum, hc]; omega⟩
  rcases x with c | u
  · exact mem_disjSum.mpr (Or.inl ⟨c, hb (mem_toLeft.mpr hx), rfl⟩)
  · exact mem_disjSum.mpr (Or.inr ⟨u, hRsub (mem_toRight.mpr hx), rfl⟩)

private lemma image_swap_eq_self {γ : Type*} [DecidableEq γ] {a b : γ} {s : Finset γ}
    (ha : a ∉ s) (hb : b ∉ s) : s.image (Equiv.swap a b) = s :=
  (image_congr fun _ hx ↦ Equiv.swap_apply_of_ne_of_ne
    (ne_of_mem_of_not_mem hx ha) (ne_of_mem_of_not_mem hx hb)).trans image_id

private theorem stellarEquivalent_map_swap_of_notMem {γ : Type*} [DecidableEq γ]
    {K : PreAbstractSimplicialComplex γ} {a b : γ} (hb : ({b} : Finset γ) ∉ K) :
    StellarEquivalent K (K.map (Equiv.swap a b)) := by
  by_cases ha : ({a} : Finset γ) ∈ K
  · have hnotK : ∀ {s : Finset γ}, a ∈ s → s.image (Equiv.swap a b) ∉ K := fun ha' hK ↦
      hb (singleton_mem_of_mem hK (mem_image.mpr ⟨a, ha', Equiv.swap_apply_left a b⟩))
    have hsub : stellarSubdivision K {a} b = K.map (Equiv.swap a b) := SetLike.ext fun τ ↦ by
      rw [mem_map_equiv_iff, show τ.map (Equiv.swap a b).symm.toEmbedding = τ.image (Equiv.swap a b)
        from by rw [Equiv.symm_swap, map_eq_image]; rfl]
      by_cases hbτ : b ∈ τ
      · rw [← insert_erase hbτ, insert_mem_stellarSubdivision_iff (notMem_erase b τ),
          singleton_subset_iff, union_singleton]
        by_cases haτ : a ∈ τ.erase b
        · exact ⟨fun h ↦ absurd haτ h.1, fun hK ↦ absurd hK (hnotK (mem_insert_of_mem haτ))⟩
        · rw [image_insert, Equiv.swap_apply_right, image_swap_eq_self haτ (notMem_erase b τ)]
          simp [haτ]
      · rw [mem_stellarSubdivision_iff_of_notMem hbτ, singleton_subset_iff]
        by_cases haτ : a ∈ τ
        · exact ⟨fun h ↦ absurd haτ h.2, fun hK ↦ absurd hK (hnotK haτ)⟩
        · rw [image_swap_eq_self haτ hbτ]; simp [haτ]
    exact hsub ▸ stellarEquivalent_stellarSubdivision ha hb
  · rw [show K.map (Equiv.swap a b) = K from SetLike.ext fun τ ↦ by
      rw [mem_map_iff]
      refine ⟨fun ⟨σ, hσ, hEq⟩ ↦ ?_, fun hτ ↦ ⟨τ, hτ, image_swap_eq_self
        (notMem_of_singleton_notMem ha hτ) (notMem_of_singleton_notMem hb hτ)⟩⟩
      rw [image_swap_eq_self (notMem_of_singleton_notMem ha hσ)
        (notMem_of_singleton_notMem hb hσ)] at hEq; exact hEq ▸ hσ]

private theorem stellarEquivalent_map_of_disjoint {α γ : Type*} [DecidableEq γ]
    {K : PreAbstractSimplicialComplex α} {V : Finset α} (hV : ∀ σ ∈ K, σ ⊆ V) {f g : α → γ}
    (hf : Set.InjOn f (V : Set α)) (hg : Set.InjOn g (V : Set α))
    (hdis : Disjoint (V.image g) (V.image f)) : StellarEquivalent (K.map f) (K.map g) := by
  classical
  suffices ∀ S ⊆ V, ∀ f₁ : α → γ, Set.InjOn f₁ (V : Set α) → (∀ x ∈ V, x ∉ S → f₁ x = g x) →
      Disjoint (S.image g) (V.image f₁) → StellarEquivalent (K.map f₁) (K.map g) from
    this V Subset.rfl f hf (fun _ _ h ↦ absurd ‹_› h) hdis
  intro S; induction S using Finset.induction with
  | empty =>
    intro _ f₁ _ heq _
    rw [show K.map f₁ = K.map g from SetLike.ext fun τ ↦ by
      simp only [mem_map_iff]; exact exists_congr fun σ ↦ and_congr_right fun hσ ↦
        iff_of_eq (congrArg (· = τ) (image_congr fun x hx ↦ heq x (hV σ hσ hx) (notMem_empty x)))]
  | insert a S' ha ih =>
    intro hSV f₁ hf₁ heq hdis'
    have haV : a ∈ V := hSV (mem_insert_self a S')
    have hga : g a ∉ V.image f₁ :=
      disjoint_left.mp hdis' (mem_image_of_mem g (mem_insert_self a S'))
    have hfresh : ({g a} : Finset γ) ∉ K.map f₁ := fun hmem ↦ by
      obtain ⟨σ, hσ, hσeq⟩ := mem_map_iff.mp hmem
      obtain ⟨x, hxσ, hfx⟩ := mem_image.mp (hσeq ▸ mem_singleton_self (g a))
      exact hga (mem_image.mpr ⟨x, hV σ hσ hxσ, hfx⟩)
    let s := Equiv.swap (f₁ a) (g a); let f₂ : α → γ := s ∘ f₁
    have hf₂ : ∀ {x}, x ∈ V → x ≠ a → f₂ x = f₁ x := fun {x} hx hxa ↦
      Equiv.swap_apply_of_ne_of_ne (fun h ↦ hxa (hf₁ hx haV h))
        (fun h ↦ hga (h ▸ mem_image_of_mem f₁ hx))
    have hdis₂ : Disjoint (S'.image g) (V.image f₂) := disjoint_left.mpr fun _ hz1 hz2 ↦ by
      obtain ⟨x, hxS', rfl⟩ := mem_image.mp hz1; obtain ⟨y, hyV, hfy⟩ := mem_image.mp hz2
      by_cases hya : y = a
      · subst hya; simp only [f₂, Function.comp_apply, s, Equiv.swap_apply_left] at hfy
        exact ha (hg haV (hSV (mem_insert_of_mem hxS')) hfy ▸ hxS')
      · rw [hf₂ hyV hya] at hfy
        exact disjoint_left.mp hdis' (mem_image_of_mem g (mem_insert_of_mem hxS'))
          (hfy ▸ mem_image_of_mem f₁ hyV)
    exact ((map_map f₁ s : (K.map f₁).map s = K.map f₂) ▸
      stellarEquivalent_map_swap_of_notMem hfresh).trans
      (ih ((subset_insert a S').trans hSV) f₂ (s.injective.comp_injOn hf₁) (fun x hx hxS' ↦ by
        by_cases hxa : x = a; · subst hxa; simp [f₂, s]
        · rw [hf₂ hx hxa]; exact heq x hx (by simp [hxa, hxS'])) hdis₂)

private theorem stellarEquivalent_map_of_finite_faces {α β : Type*} [DecidableEq β]
    {K : PreAbstractSimplicialComplex α} (hfin : K.faces.Finite) (f g : α ↪ β ⊕ ℕ) :
    StellarEquivalent (K.map f) (K.map g) := by
  classical
  let V : Finset α := hfin.toFinset.biUnion id
  have hV : ∀ σ ∈ K, σ ⊆ V := fun σ hσ x hx ↦ mem_biUnion.mpr ⟨σ, hfin.mem_toFinset.mpr hσ, hx⟩
  let N := ((V.image f ∪ V.image g).toRight.sup id) + 1; let eV := V.equivFin
  let h : α → β ⊕ ℕ := fun x ↦ if hx : x ∈ V then Sum.inr (N + (eV ⟨x, hx⟩ : ℕ)) else Sum.inr 0
  have hh : Set.InjOn h (V : Set α) := fun x hx y hy hxy ↦ by
    simp only [h, mem_coe.mp hx, mem_coe.mp hy, ↓reduceDIte, Sum.inr.injEq, add_right_inj] at hxy
    exact congrArg Subtype.val (eV.injective (Fin.ext hxy))
  have hdis : ∀ (k : α ↪ β ⊕ ℕ), V.image k ⊆ V.image f ∪ V.image g →
      Disjoint (V.image h) (V.image k) := fun k hk ↦ disjoint_left.mpr fun _ hz1 hz2 ↦ by
    obtain ⟨x, hxV, rfl⟩ := mem_image.mp hz1; simp only [h, hxV, ↓reduceDIte] at hz2
    have hle := le_sup (f := id) (mem_toRight.mpr (hk hz2)); dsimp only [id_eq] at hle; omega
  exact (stellarEquivalent_map_of_disjoint hV f.injective.injOn hh (hdis f subset_union_left)).trans
    (stellarEquivalent_map_of_disjoint hV g.injective.injOn hh (hdis g subset_union_right)).symm

private theorem stellarEquivalent_of_upToRelabeling_of_finite_faces {α β : Type*}
    [DecidableEq α] [DecidableEq β] {K L : PreAbstractSimplicialComplex β}
    (h : StellarEquivalentUpToRelabeling K L) (hfin : K.faces.Finite) (φ : β ⊕ ℕ ↪ α ⊕ ℕ) :
    StellarEquivalent (K.map (φ ∘ Sum.inl)) (L.map (φ ∘ Sum.inl)) := by
  refine (h.induction_on (P := fun A B ↦ (A.faces.Finite ↔ B.faces.Finite) ∧
      (A.faces.Finite → StellarEquivalent (A.map (φ ∘ Sum.inl)) (B.map (φ ∘ Sum.inl))))
    (fun A B f g he ↦ ?_) (fun _ ↦ ⟨Iff.rfl, fun _ ↦ .refl _⟩)
    (fun _ _ ih ↦ ⟨ih.1.symm, fun hB ↦ (ih.2 (ih.1.mpr hB)).symm⟩)
    (fun _ _ _ ih₁ ih₂ ↦ ⟨ih₁.1.trans ih₂.1, fun hA ↦ (ih₁.2 hA).trans (ih₂.2 (ih₁.1.mp hA))⟩)).2
    hfin
  have hiff : A.faces.Finite ↔ B.faces.Finite := by
    rw [← finite_faces_map_iff_of_injective f f.injective, he.finite_faces_iff,
      finite_faces_map_iff_of_injective g g.injective]
  have hmid : StellarEquivalent (A.map (φ ∘ f)) (B.map (φ ∘ g)) := by
    simpa only [map_map] using he.map φ φ.injective
  exact ⟨hiff, fun hAfin ↦ (stellarEquivalent_map_of_finite_faces hAfin
    (Function.Embedding.inl.trans φ) (f.trans φ)).trans (hmid.trans
      (stellarEquivalent_map_of_finite_faces (hiff.mp hAfin)
        (g.trans φ) (Function.Embedding.inl.trans φ)))⟩

private lemma map_simplexBoundary_univ_eq {γ δ : Type*} [DecidableEq δ] {m : ℕ}
    (S : Finset γ) (e : Fin m ≃ S) (k : γ ↪ δ) :
    (simplexBoundary (univ : Finset (Fin m))).map
        (⟨fun i ↦ k (e i).1, fun _ _ h ↦ e.injective (Subtype.ext (k.injective h))⟩ : Fin m ↪ δ) =
      (simplexBoundary S).map k := by
  rw [map_simplexBoundary, map_simplexBoundary]; congr 1; ext z; simp only [mem_image, mem_univ,
    true_and]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨(e i).1, (e i).2, hi⟩, fun ⟨x, hx, h⟩ ↦
    ⟨e.symm ⟨x, hx⟩, by change k (e (e.symm ⟨x, hx⟩)).1 = z; rw [e.apply_symm_apply]; exact h⟩⟩

/-- **Combinatorial sphere preservation under wedging**: if `K` is a combinatorial `n`-sphere and
`{v} ∈ K`, then `K.wedge v` is a combinatorial `(n + 1)`-sphere. -/
theorem IsCombinatorialSphere.wedge {K : PreAbstractSimplicialComplex ι} {v : ι} {n : ℕ}
    (hK : K.IsCombinatorialSphere n) (hv : ({v} : Finset ι) ∈ K) :
    (K.wedge v).IsCombinatorialSphere (n + 1) := by
  obtain ⟨V, hVcard, _⟩ := isCombinatorialSphere_iff.mp hK
  have hJ : (PreAbstractSimplicialComplex.join (simplexBoundary ({false, true} : Finset Bool))
      K).IsCombinatorialSphere (n + 1) := by
    simpa only [zero_add] using
      (isCombinatorialSphere_simplexBoundary (V := ({false, true} : Finset Bool)) (n := 0)
        (by decide)).join hK
  obtain ⟨U, hUcard, hJU⟩ := isCombinatorialSphere_iff.mp hJ
  let ψFun : Option (Option ι) → Option ι ⊕ ℕ := fun | none => Sum.inr 0 | some x => Sum.inl x
  let ψ : Option (Option ι) ↪ Option ι ⊕ ℕ :=
    ⟨ψFun, by rintro (_ | _) (_ | _) h <;> cases h <;> rfl⟩
  let φ : (Bool ⊕ ι) ⊕ ℕ ↪ Option ι ⊕ ℕ :=
    ⟨fun | Sum.inl x => ψFun (wedgeSuspensionEquiv v x) | Sum.inr k => Sum.inr (k + 1), by
      rintro (x | k) (y | l) h
      · exact congrArg Sum.inl ((wedgeSuspensionEquiv v).injective (ψ.injective h))
      · cases hx : wedgeSuspensionEquiv v x <;> simp [ψFun, hx] at h
      · cases hy : wedgeSuspensionEquiv v y <;> simp [ψFun, hy] at h
      · exact congrArg Sum.inr (Nat.succ.inj (Sum.inr.inj h))⟩
  have hstep1 : StellarEquivalent ((K.wedge v).map Sum.inl)
      ((PreAbstractSimplicialComplex.join (simplexBoundary ({false, true} : Finset Bool)) K).map
        (φ ∘ Sum.inl)) := by
    have h1 := congrArg (fun C ↦ C.map ψ) (stellarSubdivision_wedge_eq_map_join hv)
    rw [map_stellarSubdivision ψ ψ.injective, map_map, map_map,
      show ({some (some v), some none} : Finset (Option (Option ι))).image ψ =
        {Sum.inl (some v), Sum.inl none} by rw [image_insert, image_singleton]; rfl,
      show ψ none = Sum.inr 0 from rfl,
      show (ψ : Option (Option ι) → Option ι ⊕ ℕ) ∘ Option.some = Sum.inl from rfl,
      show (ψ : Option (Option ι) → Option ι ⊕ ℕ) ∘ wedgeSuspensionEquiv v = φ ∘ Sum.inl from rfl]
      at h1
    rw [← h1]; refine stellarEquivalent_stellarSubdivision
      (mem_map_iff.mpr ⟨{some v, none}, pair_twin_mem_wedge hv, by simp⟩) fun hmem ↦ ?_
    obtain ⟨_, _, hσeq⟩ := mem_map_iff.mp hmem
    obtain ⟨_, -, hx⟩ := mem_image.mp (hσeq ▸ mem_singleton_self (Sum.inr 0))
    exact Sum.inl_ne_inr hx
  let W : Finset (Option ι) := insert none (V.image some)
  have hWcard : W.card = n + 1 + 2 := by
    rw [card_insert_of_notMem (by simp),
      card_image_of_injective _ (Option.some_injective ι), hVcard]
  have hstep3 : StellarEquivalent ((simplexBoundary U).map (φ ∘ Sum.inl))
      ((simplexBoundary W).map Sum.inl) := by
    change StellarEquivalent ((simplexBoundary U).map ⇑(Function.Embedding.inl.trans φ))
      ((simplexBoundary W).map ⇑Function.Embedding.inl)
    rw [← map_simplexBoundary_univ_eq (m := n + 1 + 2) U
        (Fintype.equivFinOfCardEq (by simp [hUcard])).symm (Function.Embedding.inl.trans φ),
      ← map_simplexBoundary_univ_eq (m := n + 1 + 2) W
        (Fintype.equivFinOfCardEq (by simp [hWcard])).symm Function.Embedding.inl]
    exact stellarEquivalent_map_of_finite_faces (finite_faces_simplexBoundary _) _ _
  exact isCombinatorialSphere_iff.mpr ⟨W, hWcard,
    StellarEquivalentUpToRelabeling.of_common_relabeling Function.Embedding.inl
      Function.Embedding.inl (hstep1.trans
        ((stellarEquivalent_of_upToRelabeling_of_finite_faces hJU hJ.finite_faces φ).trans
          hstep3))⟩
end WedgeSphere

/-! ### 4. Minimal non-faces of wedges, wedge pairs, and the seedness criterion -/

section MinimalNonFaceAndSeed
variable {ι : Type*} [DecidableEq ι]

private lemma image_some_mem_wedge_iff {K : PreAbstractSimplicialComplex ι} {v : ι}
    {σ : Finset ι} (hv : v ∉ σ) : σ.image some ∈ K.wedge v ↔ σ ∈ K := by
  rw [mem_wedge_iff, ite_eq_right (by simp), erase_twin_image_some v hv]
  exact ⟨fun ⟨hne, _, h⟩ ↦ h.resolve_left (image_nonempty.mp hne).ne_empty,
    fun h ↦ ⟨(K.isRelLowerSet_faces h).1.image some, fun hbad ↦ by simp [hv] at hbad, Or.inr h⟩⟩

/-- Characterization of minimal finite non-faces of `K.wedge v` when `{v} ∈ K`. -/
theorem isMinimalNonFace_wedge_iff {K : PreAbstractSimplicialComplex ι} {v : ι}
    (hv : ({v} : Finset ι) ∈ K) {S : Finset (Option ι)} :
    (K.wedge v).IsMinimalNonFace S ↔
      (some v ∉ S ∧ none ∉ S ∧ ∃ T, K.IsMinimalNonFace T ∧ v ∉ T ∧ S = T.image some) ∨
      (some v ∈ S ∧ none ∈ S ∧
        ∃ T, K.IsMinimalNonFace T ∧ v ∈ T ∧ S = insert none (T.image some)) := by
  constructor
  · intro hS; obtain ⟨hSne, hSnot, hprop⟩ := isMinimalNonFace_iff.mp hS
    by_cases hboth : some v ∈ S ∧ none ∈ S
    · have hSform := eq_insert_none_image_some_elim v hboth.1 hboth.2
      have hvS : v ∈ S.image (Option.elim' v id) := mem_image.mpr ⟨none, hboth.2, rfl⟩
      refine Or.inr ⟨hboth.1, hboth.2, S.image (Option.elim' v id), isMinimalNonFace_iff.mpr
        ⟨hSne.image _,
          fun hK ↦ hSnot (mem_wedge_iff.mpr ⟨hSne, by rw [ite_eq_left hboth]; exact hK⟩),
          fun T' hT'ne hT'S ↦ ?_⟩, hvS, hSform⟩
      by_cases hvT' : v ∈ T'
      · have hS'm := hprop (insert_nonempty _ _) (by
          rw [hSform]; refine Finset.ssubset_iff_subset_ne.mpr
            ⟨insert_subset_insert none (image_subset_image hT'S.subset), fun hEq ↦ hT'S.ne ?_⟩
          have hImg := congrArg (image (Option.elim' v id)) hEq
          rwa [image_elim_insert_none_image_some v hvT',
            image_elim_insert_none_image_some v hvS] at hImg)
        rw [mem_wedge_iff, ite_eq_left ⟨mem_insert_of_mem (mem_image_of_mem some hvT'),
          mem_insert_self _ _⟩, image_elim_insert_none_image_some v hvT'] at hS'm; exact hS'm.2
      · exact (image_some_mem_wedge_iff hvT').mp (hprop (hT'ne.image some) (by
          rw [hSform]; refine Finset.ssubset_iff_subset_ne.mpr
            ⟨(image_subset_image hT'S.subset).trans (subset_insert none _), fun hEq ↦ ?_⟩
          have : none ∈ T'.image some := hEq ▸ mem_insert_self _ _; simp at this))
    · let S₀ := (S.erase none).erase (some v); let T := S₀.image (Option.elim' v id)
      have hTne : T.Nonempty := nonempty_iff_ne_empty.mpr fun h0 ↦
        hSnot (mem_wedge_iff.mpr ⟨hSne, by rw [ite_eq_right hboth]; exact ⟨fun _ ↦ hv, Or.inl h0⟩⟩)
      have hTnot : T ∉ K := fun hTK ↦
        hSnot (mem_wedge_iff.mpr ⟨hSne, by rw [ite_eq_right hboth]; exact ⟨fun _ ↦ hv, Or.inr hTK⟩⟩)
      have hS₀eq : S₀ = S := by_contra fun hne ↦ by
        have hS₀m := hprop (image_nonempty.mp hTne)
          (Finset.ssubset_iff_subset_ne.mpr ⟨(erase_subset _ _).trans (erase_subset _ _), hne⟩)
        rw [mem_wedge_iff, ite_eq_right (by simp [S₀]), erase_eq_of_notMem (by simp [S₀]),
          erase_eq_of_notMem (by simp [S₀])] at hS₀m
        exact hTnot (hS₀m.2.2.resolve_left hTne.ne_empty)
      have hnone : none ∉ S := hS₀eq ▸ by simp [S₀]
      have hvT : v ∉ T := by
        simp only [T, mem_image, S₀, mem_erase, not_exists, not_and]
        rintro (_ | _) ⟨h1, h2, _⟩ hxv; · exact h2 rfl
        · exact h1 (congrArg some hxv)
      have hST : S = T.image some := by
        simpa only [T, hS₀eq] using (image_some_image_elim_of_notMem_none v hnone).symm
      refine Or.inl ⟨hS₀eq ▸ notMem_erase (some v) _, hnone, T,
        isMinimalNonFace_iff.mpr ⟨hTne, hTnot, fun T' hT'ne hT'T ↦
          (image_some_mem_wedge_iff (fun h ↦ hvT (hT'T.subset h))).mp (hprop (hT'ne.image some)
            (hST.symm ▸ (image_ssubset_image (Option.some_injective _)).mpr hT'T))⟩, hvT, hST⟩
  · rintro (⟨_, hnone, T, hTmin, hvT, rfl⟩ | ⟨hsv, hnone, T, hTmin, hvT, rfl⟩)
    · obtain ⟨hTne, hTnot, hTprop⟩ := isMinimalNonFace_iff.mp hTmin
      refine isMinimalNonFace_iff.mpr ⟨hTne.image some, mt (image_some_mem_wedge_iff hvT).mp hTnot,
        fun R hRne hRS ↦ ?_⟩
      have hRimg := image_some_image_elim_of_notMem_none v (fun h ↦ hnone (hRS.subset h))
      have hRsub : R.image (Option.elim' v id) ⊂ T :=
        (image_ssubset_image (Option.some_injective _)).mp (hRimg.symm ▸ hRS)
      exact hRimg ▸ (image_some_mem_wedge_iff (fun h ↦ hvT (hRsub.subset h))).mpr
        (hTprop (hRne.image _) hRsub)
    · obtain ⟨_, hTnot, hTprop⟩ := isMinimalNonFace_iff.mp hTmin
      refine isMinimalNonFace_iff.mpr ⟨insert_nonempty _ _, fun hmem ↦ ?_, fun R hRne hRS ↦ ?_⟩
      · rw [mem_wedge_iff, ite_eq_left ⟨hsv, hnone⟩,
          image_elim_insert_none_image_some v hvT] at hmem; exact hTnot hmem.2
      · rw [mem_wedge_iff]; refine ⟨hRne, ?_⟩
        have hRsubT : R.image (Option.elim' v id) ⊆ T := fun u hu ↦ by
          obtain ⟨y, hyR, rfl⟩ := mem_image.mp hu
          rcases mem_insert.mp (hRS.subset hyR) with rfl | hyT; · exact hvT
          · obtain ⟨w, hwT, rfl⟩ := mem_image.mp hyT; exact hwT
        by_cases hRb : some v ∈ R ∧ none ∈ R
        · rw [ite_eq_left hRb]
          exact hTprop (hRne.image _) (Finset.ssubset_iff_subset_ne.mpr
            ⟨hRsubT, fun hEq ↦ hRS.ne (by rw [eq_insert_none_image_some_elim v hRb.1 hRb.2, hEq])⟩)
        · rw [ite_eq_right hRb]; refine ⟨fun _ ↦ hv, ?_⟩
          rcases eq_empty_or_nonempty (((R.erase none).erase (some v)).image (Option.elim' v id))
            with hρ0 | hρne; · exact Or.inl hρ0
          · refine Or.inr (hTprop hρne (Finset.ssubset_iff_subset_ne.mpr
              ⟨(image_mono _ ((erase_subset _ _).trans (erase_subset _ _))).trans hRsubT,
                fun hEq ↦ ?_⟩))
            obtain ⟨_ | _, hy, hyv⟩ := mem_image.mp (hEq.symm ▸ hvT)
            · exact (mem_erase.mp (mem_erase.mp hy).2).1 rfl
            · exact (mem_erase.mp hy).1 (congrArg some hyv)

/-- Two distinct vertices `v, w` form a **wedge pair** of `K` if `{v, w} ∈ K` and every minimal
finite non-face of `K` either contains both `v` and `w` or contains neither. -/
def IsWedgePair (K : PreAbstractSimplicialComplex ι) (v w : ι) : Prop :=
  v ≠ w ∧ ({v, w} : Finset ι) ∈ K ∧
    ∀ ⦃σ : Finset ι⦄, K.IsMinimalNonFace σ → ({v, w} ⊆ σ ∨ (v ∉ σ ∧ w ∉ σ))

lemma isWedgePair_def (K : PreAbstractSimplicialComplex ι) (v w : ι) :
    K.IsWedgePair v w = (v ≠ w ∧ ({v, w} : Finset ι) ∈ K ∧
      ∀ ⦃σ : Finset ι⦄, K.IsMinimalNonFace σ → ({v, w} ⊆ σ ∨ (v ∉ σ ∧ w ∉ σ))) := (rfl)

@[simp, grind =] lemma isWedgePair_iff {K : PreAbstractSimplicialComplex ι} {v w : ι} :
    K.IsWedgePair v w ↔ v ≠ w ∧ ({v, w} : Finset ι) ∈ K ∧
      ∀ ⦃σ : Finset ι⦄, K.IsMinimalNonFace σ → ({v, w} ⊆ σ ∨ (v ∉ σ ∧ w ∉ σ)) := (Iff.rfl)

/-- Being a wedge pair is symmetric in the two vertices. -/
theorem IsWedgePair.symm {K : PreAbstractSimplicialComplex ι} {v w : ι}
    (h : K.IsWedgePair v w) : K.IsWedgePair w v := by
  obtain ⟨hne, hedge, hmnf⟩ := isWedgePair_iff.mp h
  exact isWedgePair_iff.mpr ⟨hne.symm, pair_comm v w ▸ hedge, fun _ hσ ↦
    (hmnf hσ).imp (fun hsub ↦ pair_comm v w ▸ hsub) fun ⟨hv, hw⟩ ↦ ⟨hw, hv⟩⟩

/-- A simplicial equivalence preserves and reflects wedge pairs. -/
theorem SimplicialEquiv.isWedgePair_iff {κ : Type*} [DecidableEq κ]
    {K : PreAbstractSimplicialComplex ι} {L : PreAbstractSimplicialComplex κ}
    (e : SimplicialEquiv K L) {v w : ι} : L.IsWedgePair (e v) (e w) ↔ K.IsWedgePair v w := by
  rw [PreAbstractSimplicialComplex.isWedgePair_iff, PreAbstractSimplicialComplex.isWedgePair_iff]
  have hedge : ({e v, e w} : Finset κ) ∈ L ↔ ({v, w} : Finset ι) ∈ K := by
    rw [← show ({v, w} : Finset ι).image e = {e v, e w} by simp, e.image_mem_iff]
  refine and_congr e.toEquiv.injective.ne_iff (and_congr hedge ⟨fun h σ hσ ↦ ?_, fun h τ hτ ↦ ?_⟩)
  · rcases h ((e.isMinimalNonFace_iff σ).mpr hσ) with hsub | ⟨hv, hw⟩
    · rw [insert_subset_iff, singleton_subset_iff, mem_map_equiv, mem_map_equiv] at hsub
      exact Or.inl (insert_subset_iff.mpr
        ⟨by simpa only [← SimplicialEquiv.coe_toEquiv, Equiv.symm_apply_apply] using hsub.1,
         singleton_subset_iff.mpr
           (by simpa only [← SimplicialEquiv.coe_toEquiv, Equiv.symm_apply_apply] using hsub.2)⟩)
    · exact Or.inr ⟨fun h1 ↦ hv (mem_map_of_mem _ h1), fun h2 ↦ hw (mem_map_of_mem _ h2)⟩
  · have hστ := map_symm_map e.toEquiv τ
    rcases h ((e.isMinimalNonFace_iff _).mp (hστ.symm ▸ hτ)) with hsub | ⟨hv, hw⟩
    · rw [insert_subset_iff, singleton_subset_iff] at hsub
      exact Or.inl (insert_subset_iff.mpr ⟨hστ ▸ mem_map_of_mem e.toEquiv.toEmbedding hsub.1,
        singleton_subset_iff.mpr (hστ ▸ mem_map_of_mem e.toEquiv.toEmbedding hsub.2)⟩)
    · exact Or.inr ⟨fun h1 ↦ hv (by simpa using h1), fun h2 ↦ hw (by simpa using h2)⟩

/-- A precomplex `K` satisfies the **seed condition** if it has no wedge pairs. -/
def IsSeedCondition (K : PreAbstractSimplicialComplex ι) : Prop := ∀ v w : ι, ¬ K.IsWedgePair v w

lemma isSeedCondition_def (K : PreAbstractSimplicialComplex ι) :
    K.IsSeedCondition = (∀ v w : ι, ¬ K.IsWedgePair v w) := (rfl)

@[simp, grind =] lemma isSeedCondition_iff {K : PreAbstractSimplicialComplex ι} :
    K.IsSeedCondition ↔ ∀ v w : ι, ¬ K.IsWedgePair v w := (Iff.rfl)

/-- A simplicial equivalence preserves and reflects the seed condition. -/
theorem SimplicialEquiv.isSeedCondition_iff {κ : Type*} [DecidableEq κ]
    {K : PreAbstractSimplicialComplex ι} {L : PreAbstractSimplicialComplex κ}
    (e : SimplicialEquiv K L) : L.IsSeedCondition ↔ K.IsSeedCondition := by
  simp only [PreAbstractSimplicialComplex.isSeedCondition_iff]
  exact ⟨fun h v w hvw ↦ h (e v) (e w) (e.isWedgePair_iff.mpr hvw),
    fun h x y hxy ↦ h (e.symm x) (e.symm y) (e.isWedgePair_iff.mp (by simpa using hxy))⟩
end MinimalNonFaceAndSeed
end PreAbstractSimplicialComplex

namespace AbstractSimplicialComplex

/-- Minimal finite non-faces of `K.toPreAbstractSimplicialComplex` coincide with those of `K`. -/
theorem toPre_isMinimalNonFace_iff {ι : Type*} {K : AbstractSimplicialComplex ι}
    {S : Finset ι} :
    K.toPreAbstractSimplicialComplex.IsMinimalNonFace S ↔ K.IsMinimalNonFace S := by
  rw [PreAbstractSimplicialComplex.isMinimalNonFace_iff, isMinimalNonFace_iff]; rfl

section SeednessTheorem
variable {ι : Type u} [DecidableEq ι]

/-- Characterization of minimal finite non-faces of `K.wedge v`. -/
theorem isMinimalNonFace_wedge_iff {K : AbstractSimplicialComplex ι} {v : ι}
    {S : Finset (Option ι)} :
    (K.wedge v).IsMinimalNonFace S ↔
      (some v ∉ S ∧ none ∉ S ∧ ∃ T, K.IsMinimalNonFace T ∧ v ∉ T ∧ S = T.image some) ∨
      (some v ∈ S ∧ none ∈ S ∧
        ∃ T, K.IsMinimalNonFace T ∧ v ∈ T ∧ S = insert none (T.image some)) := by
  rw [← toPre_isMinimalNonFace_iff, wedge_toPreAbstractSimplicialComplex,
    PreAbstractSimplicialComplex.isMinimalNonFace_wedge_iff (K.singleton_mem v)]
  simp only [toPre_isMinimalNonFace_iff]

/-- Two distinct vertices `v, w` form a **wedge pair** of `K : AbstractSimplicialComplex ι`. -/
def IsWedgePair (K : AbstractSimplicialComplex ι) (v w : ι) : Prop :=
  K.toPreAbstractSimplicialComplex.IsWedgePair v w

lemma isWedgePair_def (K : AbstractSimplicialComplex ι) (v w : ι) :
    K.IsWedgePair v w = K.toPreAbstractSimplicialComplex.IsWedgePair v w := (rfl)

@[simp, grind =] lemma isWedgePair_iff {K : AbstractSimplicialComplex ι} {v w : ι} :
    K.IsWedgePair v w ↔ v ≠ w ∧ ({v, w} : Finset ι) ∈ K ∧
      ∀ ⦃σ : Finset ι⦄, K.IsMinimalNonFace σ → ({v, w} ⊆ σ ∨ (v ∉ σ ∧ w ∉ σ)) := by
  rw [isWedgePair_def, PreAbstractSimplicialComplex.isWedgePair_iff]
  simp only [mem_toPreAbstractSimplicialComplex, toPre_isMinimalNonFace_iff]

/-- An `AbstractSimplicialComplex` satisfies the **seed condition** if it has no wedge pairs. -/
def IsSeedCondition (K : AbstractSimplicialComplex ι) : Prop := ∀ v w : ι, ¬ K.IsWedgePair v w

lemma isSeedCondition_def (K : AbstractSimplicialComplex ι) :
    K.IsSeedCondition = (∀ v w : ι, ¬ K.IsWedgePair v w) := (rfl)

@[simp, grind =] lemma isSeedCondition_iff {K : AbstractSimplicialComplex ι} :
    K.IsSeedCondition ↔ ∀ v w : ι, ¬ K.IsWedgePair v w := (Iff.rfl)

/-- `K : AbstractSimplicialComplex ι` satisfies `IsSeedCondition` iff its precomplex does. -/
theorem toPreAbstractSimplicialComplex_isSeedCondition_iff {K : AbstractSimplicialComplex ι} :
    K.toPreAbstractSimplicialComplex.IsSeedCondition ↔ K.IsSeedCondition := by
  simp only [PreAbstractSimplicialComplex.isSeedCondition_iff, isSeedCondition_iff, isWedgePair_def]

private lemma insert_mem_of_isWedgePair {K : AbstractSimplicialComplex ι} {v w : ι}
    (hvw : K.IsWedgePair v w) {η : Finset ι} (hη : η ∈ K) (hvη : v ∉ η) : insert w η ∈ K := by
  obtain ⟨hne, -, hmnf⟩ := isWedgePair_iff.mp hvw; by_contra hnot
  obtain ⟨M, hMsub, hMmin⟩ := exists_subset_isMinimalNonFace (insert_nonempty w η) hnot
  have hwM : w ∈ M := by_contra fun hwM ↦ (isMinimalNonFace_iff.mp hMmin).2.1
    ((K.isRelLowerSet_faces hη).2
      (fun x hx ↦ (mem_insert.mp (hMsub hx)).resolve_left fun h ↦ hwM (h ▸ hx))
      (isMinimalNonFace_iff.mp hMmin).1)
  rcases hmnf hMmin with hsub | ⟨_, hnotw⟩
  · rcases mem_insert.mp (hMsub (hsub (mem_insert_self v {w}))) with hEq | hv_in
    · exact hne hEq
    · exact hvη hv_in
  · exact hnotw hwM

/-- Given a wedge pair `v, w` of `K`, the **unwedged complex** `K.unwedge hvw` on
`{x : ι // x ≠ w}` is the restriction of `link K {w}` to `{x : ι // x ≠ w}`. -/
def unwedge (K : AbstractSimplicialComplex ι) {v w : ι} (hvw : K.IsWedgePair v w) :
    AbstractSimplicialComplex {x : ι // x ≠ w} where
  faces := {σ : Finset {x : ι // x ≠ w} |
    σ.image Subtype.val ∈ PreAbstractSimplicialComplex.link K.toPreAbstractSimplicialComplex {w}}
  isRelLowerSet_faces := fun _ hσ ↦ by
    have hr :=
      (PreAbstractSimplicialComplex.link K.toPreAbstractSimplicialComplex {w}).isRelLowerSet_faces
        hσ
    exact ⟨image_nonempty.mp hr.1, fun {τ} hτσ hτ ↦ hr.2 (image_mono _ hτσ) (hτ.image _)⟩
  singleton_mem x := by
    rw [Set.mem_ofPred_eq, image_singleton, PreAbstractSimplicialComplex.mem_link_nonempty]
    refine ⟨singleton_nonempty _, disjoint_singleton.mpr x.2, ?_⟩; rw [union_singleton]
    by_cases hxv : x.1 = v
    · simpa [pair_comm, hxv] using (isWedgePair_iff.mp hvw).2.1
    · exact insert_mem_of_isWedgePair hvw (K.singleton_mem x.1) (by simp [Ne.symm hxv])

lemma unwedge_def (K : AbstractSimplicialComplex ι) {v w : ι} (hvw : K.IsWedgePair v w) :
    (K.unwedge hvw).faces = {σ : Finset {x : ι // x ≠ w} |
      σ.image Subtype.val ∈
        PreAbstractSimplicialComplex.link K.toPreAbstractSimplicialComplex {w}} := (rfl)

@[simp, grind =] theorem mem_unwedge_iff {K : AbstractSimplicialComplex ι} {v w : ι}
    (hvw : K.IsWedgePair v w) {σ : Finset {x : ι // x ≠ w}} :
    σ ∈ K.unwedge hvw ↔ σ.Nonempty ∧ insert w (σ.image Subtype.val) ∈ K := by
  change σ.image Subtype.val ∈
    PreAbstractSimplicialComplex.link K.toPreAbstractSimplicialComplex {w} ↔ _
  rw [PreAbstractSimplicialComplex.mem_link_nonempty, image_nonempty, disjoint_singleton_right,
    union_singleton]
  have hw : w ∉ σ.image Subtype.val := by simp
  simp [hw]

/-- Canonical bijection `Option {x : ι // x ≠ w} ≃ ι` sending `none ↦ w`, `some ⟨x, _⟩ ↦ x`. -/
def unwedgeEquiv (w : ι) : Option {x : ι // x ≠ w} ≃ ι where
  toFun | none => w | some x => x.1
  invFun y := if h : y = w then none else some ⟨y, h⟩
  left_inv | none => by simp | some x => by simp [x.2]
  right_inv y := by by_cases h : y = w <;> simp [h]

lemma unwedgeEquiv_def (w : ι) (x : Option {x : ι // x ≠ w}) :
    unwedgeEquiv w x = match x with | none => w | some y => y.1 := (rfl)

@[simp, grind =] lemma unwedgeEquiv_none (w : ι) : unwedgeEquiv w none = w := (rfl)

@[simp, grind =] lemma unwedgeEquiv_some (w : ι) (x : {x : ι // x ≠ w}) :
    unwedgeEquiv w (some x) = x.1 := (rfl)

@[simp, grind =] lemma unwedgeEquiv_symm_self (w : ι) : (unwedgeEquiv w).symm w = none := by
  simp [unwedgeEquiv]

@[simp, grind =] lemma unwedgeEquiv_symm_of_ne {w y : ι} (hy : y ≠ w) :
    (unwedgeEquiv w).symm y = some ⟨y, hy⟩ := by simp [unwedgeEquiv, hy]

/-- **Explicit unwedging decomposition**: if `v, w` is a wedge pair of `K`, then `K` is isomorphic
via `unwedgeEquiv w` to `(K.unwedge hvw).wedge ⟨v, _⟩`. -/
theorem map_unwedge_wedge_eq {K : AbstractSimplicialComplex ι} {v w : ι}
    (hvw : K.IsWedgePair v w) :
    ((K.unwedge hvw).wedge ⟨v, (isWedgePair_iff.mp hvw).1⟩).toPreAbstractSimplicialComplex.map
      (unwedgeEquiv w) = K.toPreAbstractSimplicialComplex := by
  have hne : v ≠ w := (isWedgePair_iff.mp hvw).1
  have hedge : ({v, w} : Finset ι) ∈ K := (isWedgePair_iff.mp hvw).2.1
  let e := unwedgeEquiv w; let u : {x : ι // x ≠ w} := ⟨v, hne⟩
  refine SetLike.ext fun η ↦ ?_
  rw [PreAbstractSimplicialComplex.mem_map_equiv_iff, mem_toPreAbstractSimplicialComplex,
    mem_toPreAbstractSimplicialComplex, mem_wedge_iff]
  set τ := η.map e.symm.toEmbedding
  have hmem : ∀ z, z ∈ τ ↔ e z ∈ η := fun z ↦ by simp [τ, mem_map_equiv]
  have hτne : τ.Nonempty ↔ η.Nonempty := map_nonempty
  by_cases hboth : some u ∈ τ ∧ none ∈ τ
  · rw [ite_eq_left hboth, mem_unwedge_iff]
    rw [show insert w ((τ.image (Option.elim' u id)).image Subtype.val) = η by
      ext y; simp only [mem_insert, mem_image, hmem]
      refine ⟨fun h ↦ ?_, fun hyη ↦ ?_⟩
      · rcases h with rfl | ⟨_, ⟨z, hzη, rfl⟩, hyz⟩; · exact (hmem none).mp hboth.2
        · rcases z with _ | b; · exact hyz ▸ (hmem (some u)).mp hboth.1
          · exact hyz ▸ hzη
      · by_cases hyw : y = w; · exact Or.inl hyw
        · exact Or.inr ⟨⟨y, hyw⟩, ⟨some ⟨y, hyw⟩, hyη, rfl⟩, rfl⟩]
    exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨hτne.mpr (K.isRelLowerSet_faces h).1,
      (hτne.mpr (K.isRelLowerSet_faces h).1).image _, h⟩⟩
  · rw [ite_eq_right hboth]
    set ρ := ((τ.erase none).erase (some u)).image (Option.elim' u id)
    set η₀ := (η.erase w).erase v
    have hρimg : ρ.image Subtype.val = η₀ := by
      ext y; simp only [ρ, η₀, mem_image, mem_erase, hmem]
      refine ⟨fun ⟨_, ⟨z, ⟨hz1, hz2, hzη⟩, rfl⟩, hyz⟩ ↦ ?_, fun ⟨hyv, hyw, hyη⟩ ↦
        ⟨⟨y, hyw⟩, ⟨some ⟨y, hyw⟩, ⟨by simp [u, hyv], Option.some_ne_none _, hyη⟩, rfl⟩, rfl⟩⟩
      rcases z with _ | b; · exact absurd rfl hz2
      · subst hyz; exact ⟨fun h ↦ hz1 (congrArg some (Subtype.ext h)), b.2, hzη⟩
    have hρne : ρ = ∅ ↔ η₀ = ∅ := by rw [← image_eq_empty (f := Subtype.val), hρimg]
    rw [mem_unwedge_iff, hρimg, hρne]
    constructor
    · rintro ⟨hne', h0 | ⟨hρne', hins⟩⟩
      · exact (K.isRelLowerSet_faces hedge).2 (fun y hy ↦ by_contra fun hnot ↦ notMem_empty y (h0 ▸
          mem_erase.mpr ⟨fun h ↦ hnot (by simp [h]),
            mem_erase.mpr ⟨fun h ↦ hnot (by simp [h]), hy⟩⟩)) (hτne.mp hne')
      · have hη₀K : η₀ ∈ K := (K.isRelLowerSet_faces hins).2 (subset_insert w η₀)
          (by rw [← hρimg, image_nonempty]; exact hρne')
        by_cases hwη : w ∈ η
        · have hvη : v ∉ η := fun hv' ↦ hboth ⟨(hmem (some u)).mpr hv', (hmem none).mpr hwη⟩
          exact (show insert w η₀ = η by
            rw [show η₀ = η.erase w from erase_eq_of_notMem (by simp [hvη]), insert_erase hwη]) ▸
            hins
        · by_cases hvη : v ∈ η
          · have hvw_s : K.IsWedgePair w v :=
              (isWedgePair_def K w v).symm ▸ PreAbstractSimplicialComplex.IsWedgePair.symm hvw
            exact (show insert v η₀ = η by
              rw [show η₀ = η.erase v by simp only [η₀, erase_eq_of_notMem hwη],
                insert_erase hvη]) ▸ insert_mem_of_isWedgePair hvw_s hη₀K
              (fun h ↦ notMem_erase w η (mem_of_mem_erase h))
          · exact (show η₀ = η by
              simp only [η₀, erase_eq_of_notMem hwη, erase_eq_of_notMem hvη]) ▸ hη₀K
    · intro hηK; refine ⟨hτne.mpr (K.isRelLowerSet_faces hηK).1, ?_⟩
      rcases eq_empty_or_nonempty η₀ with h0 | h0ne; · exact Or.inl h0
      · exact Or.inr ⟨nonempty_iff_ne_empty.mpr (mt hρne.mp h0ne.ne_empty),
          insert_mem_of_isWedgePair hvw
            ((K.isRelLowerSet_faces hηK).2 ((erase_subset _ _).trans (erase_subset _ _)) h0ne)
            (notMem_erase v _)⟩

/-- **Seedness Theorem**: `K` satisfies `IsSeedCondition` iff it is not isomorphic to a simplicial
wedge of any abstract simplicial complex. -/
theorem isSeedCondition_iff_not_exists_wedge {K : AbstractSimplicialComplex ι} :
    K.IsSeedCondition ↔
      ¬ ∃ (κ : Type u) (_ : DecidableEq κ) (L : AbstractSimplicialComplex κ) (u : κ)
        (e : Option κ ≃ ι),
        (L.wedge u).toPreAbstractSimplicialComplex.map e = K.toPreAbstractSimplicialComplex := by
  refine ⟨fun hseed ⟨κ, _, L, u, e, hmap⟩ ↦ ?_, fun hnot v w hvw ↦ hnot
    ⟨{x : ι // x ≠ w}, inferInstance, K.unwedge hvw, ⟨v, (isWedgePair_iff.mp hvw).1⟩,
      unwedgeEquiv w, map_unwedge_wedge_eq hvw⟩⟩
  have hwp : (L.wedge u).toPreAbstractSimplicialComplex.IsWedgePair (some u) none := by
    refine PreAbstractSimplicialComplex.isWedgePair_iff.mpr
      ⟨Option.some_ne_none u, L.pair_twin_mem_wedge u, fun σ hσ ↦ ?_⟩
    rcases (isMinimalNonFace_wedge_iff (K := L) (v := u)).mp (toPre_isMinimalNonFace_iff.mp hσ)
      with ⟨hsv, hnone, -⟩ | ⟨hsv, hnone, -⟩
    · exact Or.inr ⟨hsv, hnone⟩
    · exact Or.inl (insert_subset_iff.mpr ⟨hsv, singleton_subset_iff.mpr hnone⟩)
  exact hseed (e (some u)) (e none)
    ((PreAbstractSimplicialComplex.SimplicialEquiv.ofMapEq e hmap).isWedgePair_iff.mpr hwp)
end SeednessTheorem

/-! ### 5. Minimal non-face color sequences and isomorphism testing -/

section ColorSequences
variable {ι : Type*}

/-- The finite set of all minimal finite non-faces of `K : AbstractSimplicialComplex ι`. -/
noncomputable def mnfFinset [Fintype ι] (K : AbstractSimplicialComplex ι) : Finset (Finset ι) :=
  @Finset.filter _ K.IsMinimalNonFace (Classical.decPred _) univ

lemma mnfFinset_def [Fintype ι] (K : AbstractSimplicialComplex ι) :
    K.mnfFinset = @Finset.filter _ K.IsMinimalNonFace (Classical.decPred _) univ := (rfl)

@[simp, grind =] lemma mem_mnfFinset_iff [Fintype ι] {K : AbstractSimplicialComplex ι}
    {S : Finset ι} : S ∈ K.mnfFinset ↔ K.IsMinimalNonFace S := by simp [mnfFinset_def]

/-- The **minimal non-face color sequence** of a vertex `v` in `K`: the multiset of cardinalities
`σ.card` of minimal non-faces `σ ∈ K.mnfFinset` containing `v`. -/
noncomputable def mnfColorSeq [Fintype ι] (K : AbstractSimplicialComplex ι) (v : ι) : Multiset ℕ :=
  (@Finset.filter _ (fun σ : Finset ι ↦ v ∈ σ) (Classical.decPred _) K.mnfFinset).val.map card

lemma mnfColorSeq_def [Fintype ι] (K : AbstractSimplicialComplex ι) (v : ι) :
    K.mnfColorSeq v =
      (@Finset.filter _ (fun σ : Finset ι ↦ v ∈ σ) (Classical.decPred _) K.mnfFinset).val.map
        card := (rfl)

@[simp, grind =] lemma mem_mnfColorSeq_iff [Fintype ι] {K : AbstractSimplicialComplex ι}
    {v : ι} {k : ℕ} :
    k ∈ K.mnfColorSeq v ↔ ∃ S : Finset ι, K.IsMinimalNonFace S ∧ v ∈ S ∧ S.card = k := by
  simp only [mnfColorSeq_def, Multiset.mem_map, mem_val, mem_filter, mem_mnfFinset_iff]
  exact ⟨fun ⟨S, ⟨h1, h2⟩, h3⟩ ↦ ⟨S, h1, h2, h3⟩, fun ⟨S, h1, h2, h3⟩ ↦ ⟨S, ⟨h1, h2⟩, h3⟩⟩

/-- The sorted list representation of `K.mnfColorSeq v` in nondecreasing order. -/
noncomputable def mnfColorList [Fintype ι] (K : AbstractSimplicialComplex ι) (v : ι) : List ℕ :=
  (K.mnfColorSeq v).sort (· ≤ ·)

lemma mnfColorList_def [Fintype ι] (K : AbstractSimplicialComplex ι) (v : ι) :
    K.mnfColorList v = (K.mnfColorSeq v).sort (· ≤ ·) := (rfl)

@[simp, grind =] lemma coe_mnfColorList [Fintype ι] (K : AbstractSimplicialComplex ι) (v : ι) :
    (K.mnfColorList v : Multiset ℕ) = K.mnfColorSeq v := Multiset.sort_eq _ _

/-- `K.mnfColorList v` is sorted in nondecreasing order. -/
theorem mnfColorList_pairwise [Fintype ι] (K : AbstractSimplicialComplex ι) (v : ι) :
    (K.mnfColorList v).Pairwise (· ≤ ·) := Multiset.pairwise_sort _ _

/-- Two vertices have equal sorted color lists iff they have equal color multisets. -/
theorem mnfColorList_eq_iff {α β : Type*} [Fintype α] [Fintype β]
    {K : AbstractSimplicialComplex α} {L : AbstractSimplicialComplex β} {v : α} {w : β} :
    K.mnfColorList v = L.mnfColorList w ↔ K.mnfColorSeq v = L.mnfColorSeq w :=
  ⟨fun h ↦ by rw [← coe_mnfColorList, ← coe_mnfColorList, h],
   fun h ↦ by rw [mnfColorList_def, mnfColorList_def, h]⟩

/-- Any simplicial equivalence `e` with `K.map e = L` preserves `mnfColorSeq`. -/
theorem mnfColorSeq_map {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    {K : AbstractSimplicialComplex α} {L : AbstractSimplicialComplex β} (e : α ≃ β)
    (h : K.toPreAbstractSimplicialComplex.map e = L.toPreAbstractSimplicialComplex) (v : α) :
    L.mnfColorSeq (e v) = K.mnfColorSeq v := by
  have hmnf := (PreAbstractSimplicialComplex.map_eq_iff_forall_isMinimalNonFace_iff e).mp h
  let A := @Finset.filter _ (fun σ : Finset α ↦ v ∈ σ) (Classical.decPred _) K.mnfFinset
  let B := @Finset.filter _ (fun τ : Finset β ↦ e v ∈ τ) (Classical.decPred _) L.mnfFinset
  let emb : Finset α ↪ Finset β := ⟨fun S ↦ S.map e.toEmbedding, map_injective _⟩
  have hBA : B = A.map emb := by
    ext τ
    simp only [B, A, emb, mem_filter, mem_mnfFinset_iff, mem_map, Function.Embedding.coeFn_mk]
    refine ⟨fun ⟨hτmin, hev⟩ ↦ ?_, fun ⟨S, ⟨hSmin, hvS⟩, hS⟩ ↦ hS ▸
      ⟨toPre_isMinimalNonFace_iff.mp ((hmnf S).mp (toPre_isMinimalNonFace_iff.mpr hSmin)),
        mem_map_of_mem e.toEmbedding hvS⟩⟩
    have hSτ := PreAbstractSimplicialComplex.map_symm_map e τ
    exact ⟨τ.map e.symm.toEmbedding, ⟨toPre_isMinimalNonFace_iff.mp ((hmnf _).mpr
      (toPre_isMinimalNonFace_iff.mpr (hSτ.symm ▸ hτmin))), by simpa using hev⟩, hSτ⟩
  change B.val.map card = A.val.map card
  rw [hBA, map_val, Multiset.map_map]; exact Multiset.map_congr rfl fun _ _ ↦ card_map e.toEmbedding

/-- Any simplicial equivalence `e` with `K.map e = L` preserves `mnfColorList`. -/
theorem mnfColorList_map {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    {K : AbstractSimplicialComplex α} {L : AbstractSimplicialComplex β} (e : α ≃ β)
    (h : K.toPreAbstractSimplicialComplex.map e = L.toPreAbstractSimplicialComplex) (v : α) :
    L.mnfColorList (e v) = K.mnfColorList v := mnfColorList_eq_iff.mpr (mnfColorSeq_map e h v)

/-- Any simplicial equivalence `e` with `K.map e = L` preserves the multiset of vertex color
sequences. -/
theorem map_mnfColorSeq_univ_eq {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    {K : AbstractSimplicialComplex α} {L : AbstractSimplicialComplex β} (e : α ≃ β)
    (h : K.toPreAbstractSimplicialComplex.map e = L.toPreAbstractSimplicialComplex) :
    univ.val.map L.mnfColorSeq = univ.val.map K.mnfColorSeq := by
  have huniv : (univ : Finset β) = (univ : Finset α).map e.toEmbedding := by
    ext y; simp only [mem_univ, mem_map, true_and, true_iff]; exact ⟨e.symm y, by simp⟩
  rw [huniv, map_val, Multiset.map_map]
  exact Multiset.map_congr rfl fun v _ ↦ mnfColorSeq_map e h v

/-- **Color-sequence isomorphism criterion**: two finite abstract simplicial complexes are
isomorphic iff there exists a vertex bijection preserving `mnfColorSeq` and inducing a bijection on
minimal finite non-faces. -/
theorem exists_equiv_map_eq_iff_exists_colorSeq_mnf_bij
    {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    {K : AbstractSimplicialComplex α} {L : AbstractSimplicialComplex β} :
    (∃ e : α ≃ β, K.toPreAbstractSimplicialComplex.map e = L.toPreAbstractSimplicialComplex) ↔
      ∃ e : α ≃ β, (∀ v, L.mnfColorSeq (e v) = K.mnfColorSeq v) ∧
        ∀ S : Finset α, K.IsMinimalNonFace S ↔ L.IsMinimalNonFace (S.map e.toEmbedding) :=
  ⟨fun ⟨e, h⟩ ↦ ⟨e, mnfColorSeq_map e h, fun S ↦ by
      rw [← toPre_isMinimalNonFace_iff, ← toPre_isMinimalNonFace_iff]
      exact (PreAbstractSimplicialComplex.map_eq_iff_forall_isMinimalNonFace_iff e).mp h S⟩,
   fun ⟨e, _, hmnf⟩ ↦ ⟨e,
      (PreAbstractSimplicialComplex.map_eq_iff_forall_isMinimalNonFace_iff e).mpr fun S ↦ by
        rw [toPre_isMinimalNonFace_iff, toPre_isMinimalNonFace_iff]; exact hmnf S⟩⟩
end ColorSequences

/-! ### 6. Nontrivial witnesses (`S⁰` on `Fin 2` and `∂Δ²` on `Fin 3`) -/

section Witnesses

/-- The unique minimal finite non-face of `standardSuccSimplexBoundary n` is `univ`. -/
theorem isMinimalNonFace_standardSuccSimplexBoundary_iff {n : ℕ} {S : Finset (Fin (n + 2))} :
    (standardSuccSimplexBoundary n).IsMinimalNonFace S ↔ S = univ := by
  rw [isMinimalNonFace_iff]
  exact ⟨fun ⟨hSne, hSnot, _⟩ ↦ by_contra fun hne ↦ hSnot (mem_standardSuccSimplexBoundary_iff.mpr
      ⟨hSne, Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ S, hne⟩⟩),
    fun h ↦ h ▸ ⟨univ_nonempty, fun h' ↦ (mem_standardSuccSimplexBoundary_iff.mp h').2.ne rfl,
      fun _ hTne hT ↦ mem_standardSuccSimplexBoundary_iff.mpr ⟨hTne, hT⟩⟩⟩

/-- `S⁰ = standardSuccSimplexBoundary 0` on `Fin 2` satisfies the seed condition. -/
theorem isSeedCondition_standardSuccSimplexBoundary_zero :
    (standardSuccSimplexBoundary 0).IsSeedCondition := fun _ _ hvw ↦ by
  obtain ⟨hne, hedge, -⟩ := isWedgePair_iff.mp hvw
  have hcard := card_lt_card (mem_standardSuccSimplexBoundary_iff.mp hedge).2
  rw [card_pair hne, card_univ, Fintype.card_fin] at hcard; omega

/-- `simplexBoundary {0, 1}` on `Fin 2` satisfies the seed condition. -/
theorem isSeedCondition_simplexBoundary_pair_fin_two :
    (PreAbstractSimplicialComplex.simplexBoundary ({0, 1} : Finset (Fin 2))).IsSeedCondition := by
  rw [show ({0, 1} : Finset (Fin 2)) = univ by decide,
    ← standardSuccSimplexBoundary_toPreAbstractSimplicialComplex 0,
    toPreAbstractSimplicialComplex_isSeedCondition_iff]
  exact isSeedCondition_standardSuccSimplexBoundary_zero

/-- The vertices `0` and `1` form a wedge pair of `∂Δ² = standardSuccSimplexBoundary 1` on
`Fin 3`. -/
theorem isWedgePair_standardSuccSimplexBoundary_one :
    (standardSuccSimplexBoundary 1).IsWedgePair 0 1 :=
  isWedgePair_iff.mpr ⟨by decide, mem_standardSuccSimplexBoundary_iff.mpr ⟨by decide, by decide⟩,
    fun _ hσ ↦ Or.inl (by
      rw [isMinimalNonFace_standardSuccSimplexBoundary_iff.mp hσ]; exact subset_univ _)⟩

/-- `∂Δ² = standardSuccSimplexBoundary 1` on `Fin 3` does NOT satisfy the seed condition. -/
theorem not_isSeedCondition_standardSuccSimplexBoundary_one :
    ¬ (standardSuccSimplexBoundary 1).IsSeedCondition :=
  fun h ↦ h 0 1 isWedgePair_standardSuccSimplexBoundary_one

/-- `simplexBoundary {0, 1, 2}` on `Fin 3` does NOT satisfy the seed condition. -/
theorem not_isSeedCondition_simplexBoundary_triple_fin_three :
    ¬ (PreAbstractSimplicialComplex.simplexBoundary
      ({0, 1, 2} : Finset (Fin 3))).IsSeedCondition := by
  rw [show ({0, 1, 2} : Finset (Fin 3)) = univ by decide,
    ← standardSuccSimplexBoundary_toPreAbstractSimplicialComplex 1,
    toPreAbstractSimplicialComplex_isSeedCondition_iff]
  exact not_isSeedCondition_standardSuccSimplexBoundary_one

/-- `∂Δ²` on `Fin 3` is isomorphic to `(S⁰).wedge 0`. -/
theorem wedge_standardSuccSimplexBoundary_zero_map_eq :
    ∃ e : Option (Fin 2) ≃ Fin 3,
      ((standardSuccSimplexBoundary 0).wedge 0).toPreAbstractSimplicialComplex.map e =
        (standardSuccSimplexBoundary 1).toPreAbstractSimplicialComplex := by
  let e : Option (Fin 2) ≃ Fin 3 :=
    { toFun := fun | none => 2 | some 0 => 0 | some 1 => 1
      invFun := fun | 0 => some 0 | 1 => some 1 | 2 => none
      left_inv := fun | none => rfl | some 0 => rfl | some 1 => rfl
      right_inv := fun | 0 => rfl | 1 => rfl | 2 => rfl }
  refine ⟨e, (PreAbstractSimplicialComplex.map_eq_iff_forall_isMinimalNonFace_iff e).mpr fun S ↦ ?_⟩
  rw [toPre_isMinimalNonFace_iff, toPre_isMinimalNonFace_iff, isMinimalNonFace_wedge_iff]
  simp only [isMinimalNonFace_standardSuccSimplexBoundary_iff, exists_eq_left, mem_univ,
    not_true_eq_false, false_and, and_false, false_or, true_and]
  rw [show insert (none : Option (Fin 2)) ((univ : Finset (Fin 2)).image some) = univ by decide]
  refine ⟨fun ⟨_, _, hS⟩ ↦ ?_, fun hEq ↦ ?_⟩
  · subst hS; ext y; simp only [mem_map, mem_univ, true_and, iff_true]; exact ⟨e.symm y, by simp⟩
  · have hS : S = univ := by
      ext x; simpa using (hEq.symm ▸ mem_univ (e x) : e x ∈ S.map e.toEmbedding)
    subst hS; exact ⟨mem_univ _, mem_univ _, rfl⟩

/-- Every vertex of `standardSuccSimplexBoundary n` has MNF color sequence `{n + 2}`. -/
theorem mnfColorSeq_standardSuccSimplexBoundary (n : ℕ) (v : Fin (n + 2)) :
    (standardSuccSimplexBoundary n).mnfColorSeq v = {n + 2} := by
  have hfilt : @Finset.filter _ (fun σ : Finset (Fin (n + 2)) ↦ v ∈ σ) (Classical.decPred _)
      (standardSuccSimplexBoundary n).mnfFinset = {univ} := by
    ext S; simp only [mem_filter, mem_mnfFinset_iff,
      isMinimalNonFace_standardSuccSimplexBoundary_iff, mem_singleton, and_iff_left_iff_imp]
    rintro rfl; exact mem_univ v
  rw [mnfColorSeq_def, hfilt]; simp
end Witnesses
end AbstractSimplicialComplex
