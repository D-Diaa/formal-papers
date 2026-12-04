module

public import Mathlib.Topology.LocallyConstant.Basic
public import Mathlib.Topology.Maps.Proper.Basic
public import TauCeti.Data.Sym.Family
public import TauCeti.Data.Sym.Pi
public import TauCeti.Topology.Sym.Disjoint

import TauCeti.Data.Fin.Sum
import TauCeti.Topology.Homeomorph.SetCongr
import TauCeti.Topology.Sym.Family
import TauCeti.Topology.Sym.Pi

/-!
# Incidence Loci, Hit Multiplicity, and Subspace Products on Symmetric Powers

For a topological space `α` and degree `n : ℕ`, this module develops the topological calculus of
incidence loci, subset hit multiplicities, closed-family concatenations, and open or closed
subspace products on the `n`-th symmetric power `Sym α n` (building on
`TauCeti.Topology.Sym.{Basic,Disjoint,Family,Pi}`).

1. **Universal and existential incidence loci**: closedness, compactness, and clopenness of
   `{s : Sym α n | ∀ a ∈ s, a ∈ K}` (complementing `Sym.isOpen_setOf_forall_mem`), together with
   openness and closedness of `{s : Sym α n | ∃ a ∈ s, a ∈ U}`.
2. **Decidability-free subset hit multiplicity (`PaperLib.Sym.hitCount`)**: for an arbitrary subset
   `S : Set α` without `[DecidableEq α]` or `[DecidablePred (· ∈ S)]`, `PaperLib.Sym.hitCount S w`
   counts how many entries of `w : Sym α n` (with multiplicity) lie in `S`. Its superlevel and
   sublevel loci are open or closed whenever `S` is open or closed (upper/lower semicontinuity),
   and `PaperLib.Sym.hitCount S` is locally constant with clopen fibers whenever `S` is clopen.
3. **Closed-family concatenations and non-compact subspace products**: properness, closedness, and
   closed-embedding upgrades of `Sym.sumSubtype` and `fun x : ∀ i, ↥(A i) ↦ Sym.ofFn fun i ↦ x i`
   for closed families without compactness or `T2Space` assumptions, together with the open and
   closed product homeomorphisms `PaperLib.Sym.piHomeomorphOfIsOpen` and
   `PaperLib.Sym.piHomeomorphOfIsClosed` refining `Sym.piHomeomorph`.

## Main declarations

- `PaperLib.Sym.isClosed_setOf_forall_mem`, `PaperLib.Sym.isCompact_setOf_forall_mem`,
  `PaperLib.Sym.isClopen_setOf_forall_mem`, `PaperLib.Sym.isOpen_setOf_exists_mem`,
  `PaperLib.Sym.isClosed_setOf_exists_mem`: universal and existential incidence loci on `Sym α n`.
- `PaperLib.Sym.hitCount`, `PaperLib.Sym.hitCount_def`, `PaperLib.Sym.hitCount_eq_card_filter`,
  `PaperLib.Sym.hitCount_ofFn`, `PaperLib.Sym.hitCount_empty`, `PaperLib.Sym.hitCount_univ`,
  `PaperLib.Sym.hitCount_nil`, `PaperLib.Sym.hitCount_cons_of_mem`,
  `PaperLib.Sym.hitCount_cons_of_notMem`, `PaperLib.Sym.hitCount_replicate_of_mem`,
  `PaperLib.Sym.hitCount_replicate_of_notMem`, `PaperLib.Sym.hitCount_le`,
  `PaperLib.Sym.hitCount_add_hitCount_compl`, `PaperLib.Sym.hitCount_mono`,
  `PaperLib.Sym.hitCount_append`, `PaperLib.Sym.hitCount_map`, `PaperLib.Sym.hitCount_pos_iff`,
  `PaperLib.Sym.hitCount_eq_zero_iff`, `PaperLib.Sym.hitCount_eq_self_iff`: decidability-free
  subset hit multiplicity and its algebraic/combinatorial API.
- `PaperLib.Sym.isOpen_setOf_le_hitCount`, `PaperLib.Sym.isClosed_setOf_hitCount_le`,
  `PaperLib.Sym.isClosed_setOf_le_hitCount`, `PaperLib.Sym.isOpen_setOf_hitCount_le`,
  `PaperLib.Sym.isClopen_setOf_hitCount_eq`, `PaperLib.Sym.isLocallyConstant_hitCount`:
  topological semicontinuity and clopen local constancy of `PaperLib.Sym.hitCount`.
- `PaperLib.Sym.isProperMap_sumSubtype`, `PaperLib.Sym.isClosedMap_sumSubtype`,
  `PaperLib.Sym.isClosedEmbedding_sumSubtype`: properness, closed-map property, and closed
  embedding of concatenations along closed families.
- `PaperLib.Sym.isOpen_pi`, `PaperLib.Sym.piHomeomorphOfIsOpen`,
  `PaperLib.Sym.piHomeomorphOfIsOpen_def`, `PaperLib.Sym.coe_piHomeomorphOfIsOpen_apply`,
  `PaperLib.Sym.piHomeomorphOfIsOpen_symm_apply`: openness of `Sym.pi A` and homeomorphism
  `(∀ i, ↥(A i)) ≃ₜ ↥(Sym.pi A)` for pairwise disjoint open sets.
- `PaperLib.Sym.isProperMap_ofFn_subtypeVal`, `PaperLib.Sym.isClosedMap_ofFn_subtypeVal`,
  `PaperLib.Sym.isClosedEmbedding_ofFn_subtypeVal_of_isClosed`,
  `PaperLib.Sym.piHomeomorphOfIsClosed`, `PaperLib.Sym.piHomeomorphOfIsClosed_def`,
  `PaperLib.Sym.coe_piHomeomorphOfIsClosed_apply`,
  `PaperLib.Sym.piHomeomorphOfIsClosed_symm_apply`: properness, closed embedding, and product
  homeomorphism `(∀ i, ↥(A i)) ≃ₜ ↥(Sym.pi A)` for pairwise disjoint closed sets without
  compactness.
- `PaperLib.Sym.exists_disjoint_noncompact_closed_rays_int`: non-vacuity witness on `ℤ` exhibiting
  pairwise disjoint non-compact closed rays whose unordered product embeds closedly into `Sym ℤ 2`
  with locally constant hit multiplicity.
-/

public section

open Topology
open _root_.Sym

namespace PaperLib.Sym

/-! ### Universal and existential incidence loci -/

section IncidenceLoci

variable {α : Type*} {n : ℕ}

/-- The unordered `n`-tuples all of whose points belong to `S` form the image of `Set.univ.pi`
under `Sym.ofFn`. -/
private lemma setOf_forall_mem_eq_image_univ_pi (S : Set α) :
    {s : Sym α n | ∀ a ∈ s, a ∈ S} = ofFn '' Set.univ.pi (fun _ : Fin n ↦ S) := by
  ext s
  simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_univ_pi]
  constructor
  · intro hs
    obtain ⟨f, rfl⟩ := ofFn_surjective s
    exact ⟨f, fun i ↦ hs (f i) (mem_ofFn.2 ⟨i, rfl⟩), rfl⟩
  · rintro ⟨f, hf, rfl⟩ a ha
    obtain ⟨i, rfl⟩ := mem_ofFn.1 ha
    exact hf i

variable [TopologicalSpace α]

/-- If `K : Set α` is closed, then the locus `{s : Sym α n | ∀ a ∈ s, a ∈ K}` of unordered
`n`-tuples supported in `K` is closed in `Sym α n`. -/
theorem isClosed_setOf_forall_mem {K : Set α} (hK : IsClosed K) :
    IsClosed {s : Sym α n | ∀ a ∈ s, a ∈ K} := by
  rw [setOf_forall_mem_eq_image_univ_pi]
  exact isClosedMap_ofFn _ (isClosed_set_pi fun _ _ ↦ hK)

/-- If `K : Set α` is compact, then the locus `{s : Sym α n | ∀ a ∈ s, a ∈ K}` of unordered
`n`-tuples supported in `K` is compact in `Sym α n`. -/
theorem isCompact_setOf_forall_mem {K : Set α} (hK : IsCompact K) :
    IsCompact {s : Sym α n | ∀ a ∈ s, a ∈ K} := by
  rw [setOf_forall_mem_eq_image_univ_pi]
  exact (isCompact_univ_pi fun _ ↦ hK).image continuous_ofFn

/-- If `S : Set α` is clopen, then `{s : Sym α n | ∀ a ∈ s, a ∈ S}` is clopen in `Sym α n`. -/
theorem isClopen_setOf_forall_mem {S : Set α} (hS : IsClopen S) :
    IsClopen {s : Sym α n | ∀ a ∈ s, a ∈ S} :=
  ⟨isClosed_setOf_forall_mem hS.isClosed, isOpen_setOf_forall_mem hS.isOpen⟩

/-- If `U : Set α` is open, then the existential incidence locus `{s : Sym α n | ∃ a ∈ s, a ∈ U}`
of unordered `n`-tuples meeting `U` is open in `Sym α n`. -/
theorem isOpen_setOf_exists_mem {U : Set α} (hU : IsOpen U) :
    IsOpen {s : Sym α n | ∃ a ∈ s, a ∈ U} := by
  have hcompl : {s : Sym α n | ∃ a ∈ s, a ∈ U} = {s : Sym α n | ∀ a ∈ s, a ∈ Uᶜ}ᶜ := by
    ext s
    simp
  rw [hcompl]
  exact (isClosed_setOf_forall_mem hU.isClosed_compl).isOpen_compl

/-- If `K : Set α` is closed, then the existential incidence locus `{s : Sym α n | ∃ a ∈ s, a ∈ K}`
of unordered `n`-tuples meeting `K` is closed in `Sym α n`. -/
theorem isClosed_setOf_exists_mem {K : Set α} (hK : IsClosed K) :
    IsClosed {s : Sym α n | ∃ a ∈ s, a ∈ K} := by
  have hcompl : {s : Sym α n | ∃ a ∈ s, a ∈ K} = {s : Sym α n | ∀ a ∈ s, a ∈ Kᶜ}ᶜ := by
    ext s
    simp
  rw [hcompl]
  exact (isOpen_setOf_forall_mem hK.isOpen_compl).isClosed_compl

end IncidenceLoci

/-! ### Decidability-free subset hit multiplicity -/

section HitCount

variable {α β : Type*} {n m : ℕ}

/-- The number of entries of an unordered `n`-tuple `w : Sym α n` (counted with multiplicity)
belonging to a subset `S : Set α`, defined without decidability assumptions on `α` or `S`. -/
noncomputable def hitCount (S : Set α) (w : Sym α n) : ℕ := by
  classical exact Multiset.card (Multiset.filter (· ∈ S) (w : Multiset α))

/-- Definitional unfolding lemma for `PaperLib.Sym.hitCount`. -/
theorem hitCount_def (S : Set α) (w : Sym α n) :
    hitCount S w = by
      classical exact Multiset.card (Multiset.filter (· ∈ S) (w : Multiset α)) :=
  (rfl)

/-- When membership in `S` is decidable, `hitCount S w` agrees with the cardinality of the filtered
underlying multiset `Multiset.filter (· ∈ S) (w : Multiset α)`. -/
@[simp, grind =]
theorem hitCount_eq_card_filter {S : Set α} [DecidablePred (· ∈ S)] (w : Sym α n) :
    hitCount S w = Multiset.card (Multiset.filter (· ∈ S) (w : Multiset α)) := by
  rw [hitCount_def]
  congr!

/-- On an ordered presentation `Sym.ofFn f`, the subset hit multiplicity `hitCount S` counts the
indices `i : Fin n` with `f i ∈ S`. -/
@[simp, grind =]
theorem hitCount_ofFn (S : Set α) (f : Fin n → α) :
    hitCount S (ofFn f) = Nat.card {i : Fin n // f i ∈ S} := by
  classical
  have hmap : (ofFn f : Multiset α) = Multiset.map f (Finset.univ : Finset (Fin n)).val := by
    rw [coe_ofFn, Fin.univ_val_map]
  rw [hitCount_eq_card_filter, hmap, Multiset.filter_map, Multiset.card_map,
    ← Finset.filter_val, ← Finset.card_def, ← Fintype.card_subtype, Nat.card_eq_fintype_card]
  rfl

/-- No entry of an unordered tuple belongs to the empty set. -/
@[simp high]
theorem hitCount_empty (w : Sym α n) : hitCount ∅ w = 0 := by
  simp

/-- Every entry of an unordered `n`-tuple belongs to `Set.univ`. -/
@[simp high]
theorem hitCount_univ (w : Sym α n) : hitCount Set.univ w = n := by
  simp

/-- The empty unordered tuple `Sym.nil` has zero hits in every subset. -/
@[simp]
theorem hitCount_nil (S : Set α) : hitCount S (Sym.nil : Sym α 0) = 0 := by
  classical
  simp

/-- Adjoining a point `a ∈ S` increments `PaperLib.Sym.hitCount S` by `1`. -/
theorem hitCount_cons_of_mem {S : Set α} {a : α} (ha : a ∈ S) (w : Sym α n) :
    hitCount S (a ::ₛ w) = hitCount S w + 1 := by
  classical
  rw [hitCount_eq_card_filter, hitCount_eq_card_filter, Sym.coe_cons,
    Multiset.filter_cons_of_pos _ ha, Multiset.card_cons]

/-- Adjoining a point `a ∉ S` leaves `PaperLib.Sym.hitCount S` unchanged. -/
theorem hitCount_cons_of_notMem {S : Set α} {a : α} (ha : a ∉ S) (w : Sym α n) :
    hitCount S (a ::ₛ w) = hitCount S w := by
  classical
  rw [hitCount_eq_card_filter, hitCount_eq_card_filter, Sym.coe_cons,
    Multiset.filter_cons_of_neg _ ha]

/-- Replicating a point `a ∈ S` `n` times yields hit multiplicity `n`. -/
theorem hitCount_replicate_of_mem {S : Set α} {a : α} (ha : a ∈ S) (n : ℕ) :
    hitCount S (Sym.replicate n a) = n := by
  classical
  rw [hitCount_eq_card_filter, Sym.coe_replicate,
    Multiset.filter_eq_self.2 fun b hb ↦ (Multiset.eq_of_mem_replicate hb).symm ▸ ha,
    Multiset.card_replicate]

/-- Replicating a point `a ∉ S` `n` times yields hit multiplicity `0`. -/
theorem hitCount_replicate_of_notMem {S : Set α} {a : α} (ha : a ∉ S) (n : ℕ) :
    hitCount S (Sym.replicate n a) = 0 := by
  classical
  rw [hitCount_eq_card_filter, Sym.coe_replicate,
    Multiset.filter_eq_nil.2 fun b hb ↦ (Multiset.eq_of_mem_replicate hb).symm ▸ ha,
    Multiset.card_zero]

/-- The hit multiplicity of any subset in an unordered `n`-tuple is at most `n`. -/
theorem hitCount_le (S : Set α) (w : Sym α n) : hitCount S w ≤ n := by
  classical
  simpa only [hitCount_eq_card_filter, w.card_coe] using
    Multiset.card_le_card (Multiset.filter_le (· ∈ S) (w : Multiset α))

/-- The hit multiplicities of a subset `S` and its complement `Sᶜ` in `w : Sym α n` sum to `n`. -/
theorem hitCount_add_hitCount_compl (S : Set α) (w : Sym α n) :
    hitCount S w + hitCount Sᶜ w = n := by
  classical
  have hcompl : Multiset.filter (· ∈ Sᶜ) (w : Multiset α) =
      Multiset.filter (fun a ↦ a ∉ S) (w : Multiset α) := rfl
  rw [hitCount_eq_card_filter, hitCount_eq_card_filter, hcompl, ← Multiset.card_add,
    Multiset.filter_add_not, w.card_coe]

/-- `PaperLib.Sym.hitCount` is monotone with respect to subset inclusion. -/
theorem hitCount_mono {S T : Set α} (hST : S ⊆ T) (w : Sym α n) :
    hitCount S w ≤ hitCount T w := by
  classical
  rw [hitCount_eq_card_filter, hitCount_eq_card_filter]
  exact Multiset.card_le_card (Multiset.monotone_filter_right (w : Multiset α) fun _ ha ↦ hST ha)

/-- `PaperLib.Sym.hitCount S` is additive under `Sym.append`. -/
@[simp]
theorem hitCount_append (S : Set α) (w₁ : Sym α n) (w₂ : Sym α m) :
    hitCount S (w₁.append w₂) = hitCount S w₁ + hitCount S w₂ := by
  classical
  rw [hitCount_eq_card_filter, hitCount_eq_card_filter, hitCount_eq_card_filter,
    Sym.coe_append, Multiset.filter_add, Multiset.card_add]

/-- Mapping an unordered tuple by `f : α → β` pulls `PaperLib.Sym.hitCount` back along
`f ⁻¹' S`. -/
@[simp]
theorem hitCount_map (f : α → β) (S : Set β) (w : Sym α n) :
    hitCount S (Sym.map f w) = hitCount (f ⁻¹' S) w := by
  classical
  rw [hitCount_eq_card_filter, hitCount_eq_card_filter, Sym.coe_map, Multiset.filter_map,
    Multiset.card_map]
  rfl

/-- An unordered tuple has positive hit multiplicity in `S` if and only if at least one of its
points belongs to `S`. -/
theorem hitCount_pos_iff {S : Set α} {w : Sym α n} :
    0 < hitCount S w ↔ ∃ a ∈ w, a ∈ S := by
  classical
  rw [hitCount_eq_card_filter, Multiset.card_pos_iff_exists_mem]
  simp only [Multiset.mem_filter, Sym.mem_coe]

/-- An unordered tuple has zero hit multiplicity in `S` if and only if none of its points belongs
to `S`. -/
theorem hitCount_eq_zero_iff {S : Set α} {w : Sym α n} :
    hitCount S w = 0 ↔ ∀ a ∈ w, a ∉ S := by
  classical
  rw [hitCount_eq_card_filter, Multiset.card_eq_zero, Multiset.filter_eq_nil]
  simp only [Sym.mem_coe]

/-- An unordered `n`-tuple has hit multiplicity `n` in `S` if and only if all of its points belong
to `S`. -/
theorem hitCount_eq_self_iff {S : Set α} {w : Sym α n} :
    hitCount S w = n ↔ ∀ a ∈ w, a ∈ S := by
  have hsum := hitCount_add_hitCount_compl S w
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h0 : hitCount Sᶜ w = 0 := by omega
    simpa only [hitCount_eq_zero_iff, Set.mem_compl_iff, not_not] using h0
  · have h0 : hitCount Sᶜ w = 0 :=
      hitCount_eq_zero_iff.2 fun a ha ↦ not_not.2 (h a ha)
    omega

end HitCount

/-! ### Semicontinuity and clopen constancy of `PaperLib.Sym.hitCount` -/

section Semicontinuity

variable {α : Type*} [TopologicalSpace α] {n : ℕ}

/-- Lower semicontinuity of open hit multiplicity: if `U : Set α` is open, then for every `k : ℕ`
the superlevel locus `{w : Sym α n | k ≤ hitCount U w}` is open in `Sym α n`. -/
theorem isOpen_setOf_le_hitCount {U : Set α} (hU : IsOpen U) (k : ℕ) :
    IsOpen {w : Sym α n | k ≤ hitCount U w} := by
  rw [← isQuotientMap_ofFn.isCoinducing.isOpen_preimage]
  have hpre : (ofFn : (Fin n → α) → Sym α n) ⁻¹' {w : Sym α n | k ≤ hitCount U w} =
      ⋃ (I : Finset (Fin n)) (_ : k ≤ I.card), (I : Set (Fin n)).pi fun _ ↦ U := by
    classical
    ext f
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, hitCount_ofFn,
      Nat.card_eq_fintype_card, Fintype.card_subtype, Set.mem_iUnion, Set.mem_pi,
      Finset.mem_coe]
    constructor
    · intro hk
      exact ⟨Finset.univ.filter fun i ↦ f i ∈ U, hk, fun i hi ↦ (Finset.mem_filter.1 hi).2⟩
    · rintro ⟨I, hk, hI⟩
      exact hk.trans
        (Finset.card_le_card fun i hi ↦ Finset.mem_filter.2 ⟨Finset.mem_univ i, hI i hi⟩)
  rw [hpre]
  exact isOpen_iUnion fun I ↦ isOpen_iUnion fun _ ↦ isOpen_set_pi I.finite_toSet fun _ _ ↦ hU

/-- If `U : Set α` is open, then for every `k : ℕ` the sublevel locus
`{w : Sym α n | hitCount U w ≤ k}` is closed in `Sym α n`. -/
theorem isClosed_setOf_hitCount_le {U : Set α} (hU : IsOpen U) (k : ℕ) :
    IsClosed {w : Sym α n | hitCount U w ≤ k} := by
  have hcompl :
      {w : Sym α n | hitCount U w ≤ k} = {w : Sym α n | k + 1 ≤ hitCount U w}ᶜ := by
    ext w
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq]
    omega
  rw [hcompl]
  exact (isOpen_setOf_le_hitCount hU (k + 1)).isClosed_compl

/-- Upper semicontinuity of closed hit multiplicity: if `K : Set α` is closed, then for every
`k : ℕ` the superlevel locus `{w : Sym α n | k ≤ hitCount K w}` is closed in `Sym α n`. -/
theorem isClosed_setOf_le_hitCount {K : Set α} (hK : IsClosed K) (k : ℕ) :
    IsClosed {w : Sym α n | k ≤ hitCount K w} := by
  by_cases hkn : k ≤ n
  · have hcompl :
        {w : Sym α n | k ≤ hitCount K w} = {w : Sym α n | hitCount Kᶜ w ≤ n - k} := by
      ext w
      simp only [Set.mem_ofPred_eq]
      have hsum := hitCount_add_hitCount_compl K w
      omega
    rw [hcompl]
    exact isClosed_setOf_hitCount_le hK.isOpen_compl (n - k)
  · have hempty : {w : Sym α n | k ≤ hitCount K w} = ∅ := by
      ext w
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      have hsum := hitCount_add_hitCount_compl K w
      omega
    rw [hempty]
    exact isClosed_empty

/-- If `K : Set α` is closed, then for every `k : ℕ` the sublevel locus
`{w : Sym α n | hitCount K w ≤ k}` is open in `Sym α n`. -/
theorem isOpen_setOf_hitCount_le {K : Set α} (hK : IsClosed K) (k : ℕ) :
    IsOpen {w : Sym α n | hitCount K w ≤ k} := by
  have hcompl :
      {w : Sym α n | hitCount K w ≤ k} = {w : Sym α n | k + 1 ≤ hitCount K w}ᶜ := by
    ext w
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq]
    omega
  rw [hcompl]
  exact (isClosed_setOf_le_hitCount hK (k + 1)).isOpen_compl

/-- If `S : Set α` is clopen, then for every `k : ℕ` the exact hit-multiplicity stratum
`{w : Sym α n | hitCount S w = k}` is clopen in `Sym α n`. -/
theorem isClopen_setOf_hitCount_eq {S : Set α} (hS : IsClopen S) (k : ℕ) :
    IsClopen {w : Sym α n | hitCount S w = k} := by
  have heq : {w : Sym α n | hitCount S w = k} =
      {w : Sym α n | k ≤ hitCount S w} ∩ {w : Sym α n | hitCount S w ≤ k} := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
    omega
  rw [heq]
  exact ⟨(isClosed_setOf_le_hitCount hS.isClosed k).inter (isClosed_setOf_hitCount_le hS.isOpen k),
    (isOpen_setOf_le_hitCount hS.isOpen k).inter (isOpen_setOf_hitCount_le hS.isClosed k)⟩

/-- If `S : Set α` is clopen, then `fun w : Sym α n ↦ hitCount S w` is locally constant on
`Sym α n`. -/
theorem isLocallyConstant_hitCount {S : Set α} (hS : IsClopen S) :
    IsLocallyConstant (fun w : Sym α n ↦ hitCount S w) :=
  IsLocallyConstant.iff_isOpen_fiber.2 fun k ↦ (isClopen_setOf_hitCount_eq hS k).isOpen

end Semicontinuity

/-! ### Properness of `ofFn`, closed-family concatenations, and subspace products -/

/-- The quotient map `Sym.ofFn : (Fin n → α) → Sym α n` is proper, being continuous and closed with
finite (hence compact) permutation-orbit fibers. -/
private lemma isProperMap_ofFn_aux {α : Type*} [TopologicalSpace α] {n : ℕ} :
    IsProperMap (ofFn : (Fin n → α) → Sym α n) := by
  rw [isProperMap_iff_isClosedMap_and_compact_fibers]
  refine ⟨continuous_ofFn, isClosedMap_ofFn, fun w ↦ ?_⟩
  obtain ⟨f, rfl⟩ := ofFn_surjective w
  have hfib : ofFn ⁻¹' {ofFn f} = Set.range fun σ : Equiv.Perm (Fin n) ↦ f ∘ σ := by
    ext g
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_range, eq_comm (a := ofFn g),
      ofFn_eq_ofFn_iff]
  rw [hfib]
  exact Set.Finite.isCompact (Set.finite_range _)

section SumSubtypeClosed

variable {α : Type*} [TopologicalSpace α] {ι : Type*} [Fintype ι] {K : ι → Set α} {m : ι → ℕ}
  {n : ℕ}

/-- Regrouping ordered tuples valued in members of a family `K : ι → Set α` along a sigma-index
equivalence `e : (Σ i, Fin (m i)) ≃ Fin n`. -/
private def regroupClosed (K : ι → Set α) (m : ι → ℕ) (e : (Σ i, Fin (m i)) ≃ Fin n)
    (f : ∀ i, Fin (m i) → K i) (j : Fin n) : α :=
  (f (e.symm j).1 (e.symm j).2 : α)

omit [Fintype ι] in
private theorem isProperMap_regroupClosed (hK : ∀ i, IsClosed (K i))
    (e : (Σ i, Fin (m i)) ≃ Fin n) :
    IsProperMap (regroupClosed K m e) := by
  let R : (∀ i, Fin (m i) → K i) ≃ₜ (∀ j : Fin n, ↥(K (e.symm j).1)) :=
    TauCeti.piSigmaHomeomorph (fun i _ ↦ ↥(K i)) e
  have hfun : regroupClosed K m e =
      (fun g : (∀ j : Fin n, ↥(K (e.symm j).1)) ↦ fun j : Fin n ↦ (g j : α)) ∘ R := by
    funext f j
    simp only [regroupClosed, R, Function.comp_apply, TauCeti.piSigmaHomeomorph_apply]
  rw [hfun]
  exact (IsProperMap.pi_map fun j ↦ (hK (e.symm j).1).isProperMap_subtypeVal).comp R.isProperMap

/-- For a finite family of closed subsets `K : ι → Set α`, concatenating unordered tuples via
`Sym.sumSubtype K m hn` is a proper map. -/
theorem isProperMap_sumSubtype (hK : ∀ i, IsClosed (K i)) (hn : ∑ i, m i = n) :
    IsProperMap (sumSubtype K m hn) := by
  obtain ⟨e⟩ := TauCeti.nonempty_sigmaFinEquiv hn
  let Q : (∀ i, Fin (m i) → K i) → (∀ i, Sym (K i) (m i)) :=
    Pi.map fun i ↦ (ofFn : (Fin (m i) → K i) → Sym (K i) (m i))
  have hQcont : Continuous Q := Continuous.piMap fun _ ↦ continuous_ofFn
  have hQsurj : Function.Surjective Q := Function.Surjective.piMap fun _ ↦ ofFn_surjective
  have hcomp : sumSubtype K m hn ∘ Q = ofFn ∘ regroupClosed K m e :=
    funext fun f ↦ sumSubtype_ofFn hn e f
  refine isProperMap_of_comp_of_surj hQcont (continuous_sumSubtype hn) ?_ hQsurj
  rw [hcomp]
  exact isProperMap_ofFn_aux.comp (isProperMap_regroupClosed hK e)

/-- For a finite family of closed subsets `K : ι → Set α`, concatenating unordered tuples via
`Sym.sumSubtype K m hn` is a closed map. -/
theorem isClosedMap_sumSubtype (hK : ∀ i, IsClosed (K i)) (hn : ∑ i, m i = n) :
    IsClosedMap (sumSubtype K m hn) :=
  (isProperMap_sumSubtype hK hn).isClosedMap

/-- For a pairwise disjoint finite family of closed subsets `K : ι → Set α`, concatenating
unordered tuples via `Sym.sumSubtype K m hn` is a closed embedding into `Sym α n`, without
compactness or `T2Space` assumptions. -/
theorem isClosedEmbedding_sumSubtype (hK : ∀ i, IsClosed (K i))
    (h : Pairwise (Function.onFun Disjoint K)) (hn : ∑ i, m i = n) :
    IsClosedEmbedding (sumSubtype K m hn) :=
  .of_continuous_injective_isClosedMap (continuous_sumSubtype hn) (sumSubtype_injective h hn)
    (isClosedMap_sumSubtype hK hn)

end SumSubtypeClosed

section PiOpenClosed

variable {α : Type*} [TopologicalSpace α] {n : ℕ} {A : Fin n → Set α}

/-- If every member of `A : Fin n → Set α` is open, then `Sym.pi A` is open in `Sym α n`. -/
theorem isOpen_pi (hA : ∀ i, IsOpen (A i)) : IsOpen (Sym.pi A) := by
  rw [pi_eq_image_univ_pi]
  exact isOpenMap_ofFn _ (isOpen_set_pi Set.finite_univ fun i _ ↦ hA i)

/-- For a pairwise disjoint family of open sets `A : Fin n → Set α`, `Sym.pi A` is homeomorphic to
the product `∀ i, ↥(A i)` via ordered-tuple parametrization. -/
noncomputable def piHomeomorphOfIsOpen (hA : ∀ i, IsOpen (A i))
    (h : Pairwise (Function.onFun Disjoint A)) : (∀ i, ↥(A i)) ≃ₜ ↥(Sym.pi A) :=
  ((isOpenEmbedding_ofFn_map (fun i ↦ (Subtype.val : ↥(A i) → α))
    (fun i ↦ (hA i).isOpenEmbedding_subtypeVal)
    (by simpa only [Subtype.range_coe] using h)).isEmbedding.toHomeomorph).trans
      (Homeomorph.setCongr (pi_eq_range A).symm)

/-- Definitional unfolding lemma for `PaperLib.Sym.piHomeomorphOfIsOpen`. -/
theorem piHomeomorphOfIsOpen_def (hA : ∀ i, IsOpen (A i))
    (h : Pairwise (Function.onFun Disjoint A)) :
    piHomeomorphOfIsOpen hA h =
      ((isOpenEmbedding_ofFn_map (fun i ↦ (Subtype.val : ↥(A i) → α))
        (fun i ↦ (hA i).isOpenEmbedding_subtypeVal)
        (by simpa only [Subtype.range_coe] using h)).isEmbedding.toHomeomorph).trans
          (Homeomorph.setCongr (pi_eq_range A).symm) :=
  (rfl)

/-- Coercing `PaperLib.Sym.piHomeomorphOfIsOpen hA h x` to `Sym α n` evaluates to
`ofFn fun i ↦ (x i : α)`. -/
@[simp, grind =]
theorem coe_piHomeomorphOfIsOpen_apply (hA : ∀ i, IsOpen (A i))
    (h : Pairwise (Function.onFun Disjoint A)) (x : ∀ i, ↥(A i)) :
    (piHomeomorphOfIsOpen hA h x : Sym α n) = ofFn fun i ↦ (x i : α) := by
  simp only [piHomeomorphOfIsOpen_def, Homeomorph.trans_apply, Homeomorph.setCongr_apply,
    IsEmbedding.toHomeomorph_apply_coe]

/-- The inverse of `PaperLib.Sym.piHomeomorphOfIsOpen` agrees with `(Sym.piEquiv h).symm`. -/
@[simp, grind =]
theorem piHomeomorphOfIsOpen_symm_apply (hA : ∀ i, IsOpen (A i))
    (h : Pairwise (Function.onFun Disjoint A)) (w : ↥(Sym.pi A)) :
    (piHomeomorphOfIsOpen hA h).symm w = (piEquiv h).symm w := by
  apply ofFn_subtypeVal_injective h
  calc (ofFn fun i ↦ (((piHomeomorphOfIsOpen hA h).symm w i : ↥(A i)) : α))
      = (piHomeomorphOfIsOpen hA h ((piHomeomorphOfIsOpen hA h).symm w) : Sym α n) :=
          (coe_piHomeomorphOfIsOpen_apply hA h _).symm
    _ = (w : Sym α n) := congrArg Subtype.val ((piHomeomorphOfIsOpen hA h).apply_symm_apply w)
    _ = (piEquiv h ((piEquiv h).symm w) : Sym α n) :=
          (congrArg Subtype.val ((piEquiv h).apply_symm_apply w)).symm
    _ = ofFn fun i ↦ (((piEquiv h).symm w i : ↥(A i)) : α) := coe_piEquiv_apply h _

/-- For a family of closed sets `A : Fin n → Set α`, the ordered-tuple parametrization
`fun x : ∀ i, ↥(A i) ↦ ofFn fun i ↦ (x i : α)` is a proper map. -/
theorem isProperMap_ofFn_subtypeVal (hA : ∀ i, IsClosed (A i)) :
    IsProperMap (fun x : ∀ i, ↥(A i) ↦ ofFn fun i ↦ (x i : α)) :=
  isProperMap_ofFn_aux.comp (IsProperMap.pi_map fun i ↦ (hA i).isProperMap_subtypeVal)

/-- For a family of closed sets `A : Fin n → Set α`, the ordered-tuple parametrization
`fun x : ∀ i, ↥(A i) ↦ ofFn fun i ↦ (x i : α)` is a closed map. -/
theorem isClosedMap_ofFn_subtypeVal (hA : ∀ i, IsClosed (A i)) :
    IsClosedMap (fun x : ∀ i, ↥(A i) ↦ ofFn fun i ↦ (x i : α)) :=
  (isProperMap_ofFn_subtypeVal hA).isClosedMap

/-- For a pairwise disjoint family of closed sets `A : Fin n → Set α`, the ordered-tuple
parametrization `fun x : ∀ i, ↥(A i) ↦ ofFn fun i ↦ (x i : α)` is a closed embedding into
`Sym α n`, without requiring compactness of `A i` or `T2Space α` (generalizing
`Sym.isClosedEmbedding_ofFn_subtypeVal`). -/
theorem isClosedEmbedding_ofFn_subtypeVal_of_isClosed (hA : ∀ i, IsClosed (A i))
    (h : Pairwise (Function.onFun Disjoint A)) :
    IsClosedEmbedding (fun x : ∀ i, ↥(A i) ↦ ofFn fun i ↦ (x i : α)) :=
  .of_continuous_injective_isClosedMap continuous_ofFn_subtypeVal (ofFn_subtypeVal_injective h)
    (isClosedMap_ofFn_subtypeVal hA)

/-- For a pairwise disjoint family of closed sets `A : Fin n → Set α`, `Sym.pi A` is homeomorphic
to the product `∀ i, ↥(A i)` via ordered-tuple parametrization, without compactness or `T2Space`
hypotheses (generalizing `Sym.piHomeomorph`). -/
noncomputable def piHomeomorphOfIsClosed (hA : ∀ i, IsClosed (A i))
    (h : Pairwise (Function.onFun Disjoint A)) : (∀ i, ↥(A i)) ≃ₜ ↥(Sym.pi A) :=
  ((isClosedEmbedding_ofFn_subtypeVal_of_isClosed hA h).isEmbedding.toHomeomorph).trans
    (Homeomorph.setCongr (pi_eq_range A).symm)

/-- Definitional unfolding lemma for `PaperLib.Sym.piHomeomorphOfIsClosed`. -/
theorem piHomeomorphOfIsClosed_def (hA : ∀ i, IsClosed (A i))
    (h : Pairwise (Function.onFun Disjoint A)) :
    piHomeomorphOfIsClosed hA h =
      ((isClosedEmbedding_ofFn_subtypeVal_of_isClosed hA h).isEmbedding.toHomeomorph).trans
        (Homeomorph.setCongr (pi_eq_range A).symm) :=
  (rfl)

/-- Coercing `PaperLib.Sym.piHomeomorphOfIsClosed hA h x` to `Sym α n` evaluates to
`ofFn fun i ↦ (x i : α)`. -/
@[simp, grind =]
theorem coe_piHomeomorphOfIsClosed_apply (hA : ∀ i, IsClosed (A i))
    (h : Pairwise (Function.onFun Disjoint A)) (x : ∀ i, ↥(A i)) :
    (piHomeomorphOfIsClosed hA h x : Sym α n) = ofFn fun i ↦ (x i : α) := by
  simp only [piHomeomorphOfIsClosed_def, Homeomorph.trans_apply, Homeomorph.setCongr_apply,
    IsEmbedding.toHomeomorph_apply_coe]

/-- The inverse of `PaperLib.Sym.piHomeomorphOfIsClosed` agrees with `(Sym.piEquiv h).symm`. -/
@[simp, grind =]
theorem piHomeomorphOfIsClosed_symm_apply (hA : ∀ i, IsClosed (A i))
    (h : Pairwise (Function.onFun Disjoint A)) (w : ↥(Sym.pi A)) :
    (piHomeomorphOfIsClosed hA h).symm w = (piEquiv h).symm w := by
  apply ofFn_subtypeVal_injective h
  calc (ofFn fun i ↦ (((piHomeomorphOfIsClosed hA h).symm w i : ↥(A i)) : α))
      = (piHomeomorphOfIsClosed hA h ((piHomeomorphOfIsClosed hA h).symm w) : Sym α n) :=
          (coe_piHomeomorphOfIsClosed_apply hA h _).symm
    _ = (w : Sym α n) := congrArg Subtype.val ((piHomeomorphOfIsClosed hA h).apply_symm_apply w)
    _ = (piEquiv h ((piEquiv h).symm w) : Sym α n) :=
          (congrArg Subtype.val ((piEquiv h).apply_symm_apply w)).symm
    _ = ofFn fun i ↦ (((piEquiv h).symm w i : ↥(A i)) : α) := coe_piEquiv_apply h _

end PiOpenClosed

/-! ### Non-vacuity witness -/

/-- Non-vacuity witness on `ℤ`: the two infinite rays `Set.Iic (-1)` and `Set.Ici 1` form a
pairwise disjoint family of closed, non-compact subsets of `ℤ` whose unordered product embeds as a
closed subspace of `Sym ℤ 2` (outside compact-set `Sym.isClosedEmbedding_ofFn_subtypeVal`),
and on which `hitCount (Set.Ici 1)` takes distinct locally constant values (`1` on
`ofFn ![-1, 1]` vs `2` on `Sym.replicate 2 1`). -/
theorem exists_disjoint_noncompact_closed_rays_int :
    ∃ A : Fin 2 → Set ℤ,
      (∀ i, IsClosed (A i)) ∧
      (∀ i, ¬IsCompact (A i)) ∧
      Pairwise (Function.onFun Disjoint A) ∧
      IsClosedEmbedding (fun x : ∀ i, ↥(A i) ↦ ofFn fun i ↦ (x i : ℤ)) ∧
      IsLocallyConstant (fun w : Sym ℤ 2 ↦ hitCount (A 1) w) ∧
      (∃ w ∈ Sym.pi A, hitCount (A 1) w = 1) ∧
      (∃ w : Sym ℤ 2, w ∉ Sym.pi A ∧ hitCount (A 1) w = 2) := by
  let A : Fin 2 → Set ℤ := ![Set.Iic (-1 : ℤ), Set.Ici (1 : ℤ)]
  have hclosed : ∀ i, IsClosed (A i) := fun _ ↦ isClosed_discrete _
  have hclopen1 : IsClopen (A 1) := isClopen_discrete _
  have hnoncomp : ∀ i, ¬IsCompact (A i) := by
    intro i hcomp
    fin_cases i
    · obtain ⟨N, hN⟩ := hcomp.finite_of_discrete.bddBelow
      have hle : N ≤ min (-1) (N - 1) := hN (min_le_left (-1) (N - 1))
      omega
    · obtain ⟨M, hM⟩ := hcomp.finite_of_discrete.bddAbove
      have hle : max 1 (M + 1) ≤ M := hM (le_max_left 1 (M + 1))
      omega
  have hdisj : Pairwise (Function.onFun Disjoint A) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact Set.disjoint_left.2 fun z (hz1 : z ≤ -1) (hz2 : 1 ≤ z) ↦ by omega
    · exact Set.disjoint_left.2 fun z (hz1 : 1 ≤ z) (hz2 : z ≤ -1) ↦ by omega
    · exact absurd rfl hij
  refine ⟨A, hclosed, hnoncomp, hdisj,
    isClosedEmbedding_ofFn_subtypeVal_of_isClosed hclosed hdisj,
    isLocallyConstant_hitCount hclopen1, ?_, ?_⟩
  · refine ⟨ofFn ![-1, 1], ofFn_mem_pi fun i ↦ by fin_cases i <;> simp [A], ?_⟩
    have hcons : ofFn ![-1, (1 : ℤ)] = (-1 : ℤ) ::ₛ (1 : ℤ) ::ₛ Sym.nil := by
      have h1 : ![-1, (1 : ℤ)] = Fin.cons (-1) (Fin.cons 1 Fin.elim0) := by
        ext i
        fin_cases i <;> rfl
      rw [h1, ofFn_cons, ofFn_cons]
      congr 2
      exact Subsingleton.elim _ _
    rw [hcons, hitCount_cons_of_notMem (by simp [A]), hitCount_cons_of_mem (by simp [A]),
      hitCount_nil]
  · refine ⟨Sym.replicate 2 1, ?_, hitCount_replicate_of_mem (by simp [A]) 2⟩
    intro hmem
    obtain ⟨x, hx, heq⟩ := mem_pi_iff.1 hmem
    have hx0 : x 0 = 1 :=
      (Sym.eq_replicate_iff.1 heq) (x 0) (mem_ofFn.2 ⟨0, rfl⟩)
    have hle : x 0 ≤ -1 := hx 0
    omega

end PaperLib.Sym
