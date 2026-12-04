module

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Lattice.Nat

/-!
# Neighbor Bootstrap Percolation: Closure and Percolation Number

This file develops the foundations of $r$-neighbor bootstrap percolation on arbitrary and finite
simple graphs over Mathlib's `SimpleGraph`.

Given a simple graph `G` on a vertex type `V` and a threshold `r : ℕ`, the synchronous one-step
infection operator $\mathcal{B}_{G, r}(A) = A \cup \{v \in V \mid |N_G(v) \cap A| \ge r\}$ is
iterated to obtain the $r$-bootstrap closure $\mathrm{cl}_{G, r}(A)$. A subset `A` is
$r$-percolating if $\mathrm{cl}_{G, r}(A) = V$, and for finite graphs the $r$-percolation number
$m(G, r)$ is the minimum cardinality of an $r$-percolating set.

## Main definitions

- `PaperLib.SimpleGraph.percolationStep`: the synchronous one-step $r$-bootstrap operator
  $\mathcal{B}_{G, r}(A)$, defined via `Set.encard` without finiteness assumptions.
- `PaperLib.SimpleGraph.percolationClosure`: the $r$-bootstrap closure $\mathrm{cl}_{G, r}(A)$
  as the union of all finite iterates of `percolationStep`.
- `PaperLib.SimpleGraph.IsPercolatingSet`: predicate asserting $\mathrm{cl}_{G, r}(A) = V$.
- `PaperLib.SimpleGraph.percolationStepFinset`: computable `Finset` one-step update operator on a
  finite decidable graph, together with `PaperLib.SimpleGraph.instDecidableIsPercolatingSetCoe`.
- `PaperLib.SimpleGraph.percolationNumber`: the minimum cardinality $m(G, r)$ of an
  $r$-percolating set in a finite graph `G`.
- `PaperLib.SimpleGraph.IsMinPercolatingSet`: predicate asserting that `A` is an $r$-percolating
  set of cardinality $m(G, r)$.

## Main results

- `PaperLib.SimpleGraph.percolationStep_percolationClosure`,
  `PaperLib.SimpleGraph.percolationClosure_idem`,
  `PaperLib.SimpleGraph.percolationClosure_subset_of_subset`: fixed-point, idempotence, and
  substitution laws for bootstrap closure on arbitrary graphs.
- `PaperLib.SimpleGraph.mem_percolationClosure_of_three_neighbors`: three-neighbor propagation
  lemma for $3$-neighbor bootstrap percolation.
- `PaperLib.SimpleGraph.percolationStep_iterate_natCard_eq_percolationClosure`: finite
  stabilization in at most `Nat.card V` steps.
- `PaperLib.SimpleGraph.isPercolatingSet_coe_iff_iterate_card_eq_univ`: computational
  characterization of finset percolation via `percolationStepFinset`.
- `PaperLib.SimpleGraph.exists_isPercolatingSet_card_eq_percolationNumber`,
  `PaperLib.SimpleGraph.exists_isMinPercolatingSet`: attainment of the percolation number.
- `PaperLib.SimpleGraph.min_le_percolationNumber`: universal lower bound
  $\min(r, |V|) \le m(G, r)$.
- `PaperLib.SimpleGraph.Iso.image_percolationClosure`,
  `PaperLib.SimpleGraph.Iso.percolationNumber_eq`: equivariance and invariance under graph
  isomorphisms.

## References

- J. Chalupa, P. L. Leath, and G. R. Reich, *Bootstrap percolation on a Bethe lattice*,
  J. Phys. C: Solid State Phys. **12** (1979), L31–L35. DOI: `10.1088/0022-3719/12/1/008`.
- R. Morris, *Minimal percolating sets in bootstrap percolation*,
  Electron. J. Combin. **16** (2009), #R2. DOI: `10.37236/91`.
- A. E. Holroyd, *Sharp metastability threshold for two-dimensional bootstrap percolation*,
  Probab. Theory Related Fields **125** (2003), 195–224. DOI: `10.1007/s00440-002-0239-x`.
- B. Bollobás, *Modern Graph Theory*, Springer, 1998. DOI: `10.1007/978-1-4612-0619-4`.
- B. Bollobás and O. Riordan, *Percolation*, Cambridge University Press, 2006.
  DOI: `10.1017/cbo9781139167383`.
- G. Grimmett, *Percolation*, 2nd ed., Springer, 1999. DOI: `10.1007/978-3-662-03981-6`.

## Tags

graph theory, bootstrap percolation, closure operator, percolation number
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### 1. One-Step Operator and Bootstrap Closure -/

section BootstrapClosure

variable {V W : Type*}

/-- One synchronous step $\mathcal{B}_{G, r}(A)$ of $r$-neighbor bootstrap percolation on `G`:
every vertex in `A` remains infected, and every vertex having at least `r` infected neighbors
becomes infected. -/
noncomputable def percolationStep (G : SimpleGraph V) (r : ℕ) (A : Set V) : Set V :=
  A ∪ {v : V | (r : ℕ∞) ≤ (G.neighborSet v ∩ A).encard}

lemma percolationStep_def (G : SimpleGraph V) (r : ℕ) (A : Set V) :
    percolationStep G r A = A ∪ {v : V | (r : ℕ∞) ≤ (G.neighborSet v ∩ A).encard} := by rfl

@[simp, grind =]
lemma mem_percolationStep (G : SimpleGraph V) (r : ℕ) (A : Set V) (v : V) :
    v ∈ percolationStep G r A ↔ v ∈ A ∨ (r : ℕ∞) ≤ (G.neighborSet v ∩ A).encard := Iff.rfl

lemma subset_percolationStep (G : SimpleGraph V) (r : ℕ) (A : Set V) :
    A ⊆ percolationStep G r A :=
  Set.subset_union_left

@[gcongr]
lemma percolationStep_mono {G : SimpleGraph V} {r : ℕ} {A B : Set V} (hAB : A ⊆ B) :
    percolationStep G r A ⊆ percolationStep G r B := fun _ hv ↦
  hv.imp (fun h ↦ hAB h) fun hr ↦
    hr.trans (Set.encard_le_encard (Set.inter_subset_inter_right _ hAB))

lemma percolationStep_mono_graph {G G' : SimpleGraph V} (hGG' : G ≤ G') (r : ℕ) (A : Set V) :
    percolationStep G r A ⊆ percolationStep G' r A := fun _ hv ↦
  hv.imp id fun hr ↦ hr.trans (Set.encard_le_encard
    (Set.inter_subset_inter_left _ fun _ hw ↦ hGG' hw))

lemma percolationStep_anti_threshold (G : SimpleGraph V) {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) (A : Set V) :
    percolationStep G r₂ A ⊆ percolationStep G r₁ A := fun _ hv ↦
  (mem_percolationStep G r₂ A _).mp hv |>.imp id fun h ↦ le_trans (Nat.cast_le.mpr hr) h

@[simp]
lemma percolationStep_zero (G : SimpleGraph V) (A : Set V) :
    percolationStep G 0 A = Set.univ := by
  ext v; simp [mem_percolationStep]

@[simp]
lemma percolationStep_univ (G : SimpleGraph V) (r : ℕ) :
    percolationStep G r Set.univ = Set.univ :=
  Set.eq_univ_of_univ_subset (subset_percolationStep G r Set.univ)

lemma percolationStep_empty_of_pos (G : SimpleGraph V) {r : ℕ} (hr : 0 < r) :
    percolationStep G r ∅ = ∅ := by
  ext v; simp [Nat.ne_of_gt hr]

lemma percolationStep_eq_self_of_encard_lt (G : SimpleGraph V) {r : ℕ} {A : Set V}
    (hA : A.encard < r) : percolationStep G r A = A := by
  refine Set.Subset.antisymm (fun v hv ↦ hv.elim id fun hr ↦ False.elim ?_)
    (subset_percolationStep G r A)
  exact not_lt_of_ge (hr.trans (Set.encard_le_encard Set.inter_subset_right)) hA

lemma Iso.image_percolationStep {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (r : ℕ) (A : Set V) : e '' percolationStep G r A = percolationStep H r (e '' A) := by
  ext w; obtain ⟨v, rfl⟩ := e.surjective w
  simp only [e.injective.mem_set_image, mem_percolationStep, ← e.image_neighborSet,
    ← Set.image_inter e.injective, e.injective.encard_image]

/-- The **$r$-bootstrap closure** $\mathrm{cl}_{G, r}(A)$ of `A` in `G`: the union of all finite
iterates of `PaperLib.SimpleGraph.percolationStep`. -/
noncomputable def percolationClosure (G : SimpleGraph V) (r : ℕ) (A : Set V) : Set V :=
  ⋃ t : ℕ, (percolationStep G r)^[t] A

lemma percolationClosure_def (G : SimpleGraph V) (r : ℕ) (A : Set V) :
    percolationClosure G r A = ⋃ t : ℕ, (percolationStep G r)^[t] A := by rfl

@[simp, grind =]
lemma mem_percolationClosure (G : SimpleGraph V) (r : ℕ) (A : Set V) (v : V) :
    v ∈ percolationClosure G r A ↔ ∃ t : ℕ, v ∈ (percolationStep G r)^[t] A :=
  Set.mem_iUnion

lemma percolationStep_iterate_mono (G : SimpleGraph V) (r : ℕ) (A : Set V) {m n : ℕ}
    (hmn : m ≤ n) : (percolationStep G r)^[m] A ⊆ (percolationStep G r)^[n] A := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  clear hmn
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc, Function.iterate_succ_apply']
    exact ih.trans (subset_percolationStep G r _)

lemma subset_percolationClosure (G : SimpleGraph V) (r : ℕ) (A : Set V) :
    A ⊆ percolationClosure G r A :=
  Set.subset_iUnion (fun t ↦ (percolationStep G r)^[t] A) 0

lemma percolationStep_subset_percolationClosure (G : SimpleGraph V) (r : ℕ) (A : Set V) :
    percolationStep G r A ⊆ percolationClosure G r A :=
  Set.subset_iUnion (fun t ↦ (percolationStep G r)^[t] A) 1

lemma percolationStep_iterate_subset_percolationClosure (G : SimpleGraph V) (r : ℕ) (A : Set V)
    (t : ℕ) : (percolationStep G r)^[t] A ⊆ percolationClosure G r A :=
  Set.subset_iUnion (fun n ↦ (percolationStep G r)^[n] A) t

@[gcongr]
lemma percolationClosure_mono {G : SimpleGraph V} {r : ℕ} {A B : Set V} (hAB : A ⊆ B) :
    percolationClosure G r A ⊆ percolationClosure G r B :=
  Set.iUnion_mono fun t ↦ Nat.rec hAB (fun _ ih ↦ by
    simp only [Function.iterate_succ_apply']; exact percolationStep_mono ih) t

lemma percolationClosure_mono_graph {G G' : SimpleGraph V} (hGG' : G ≤ G') (r : ℕ) (A : Set V) :
    percolationClosure G r A ⊆ percolationClosure G' r A :=
  Set.iUnion_mono fun t ↦ Nat.rec Set.Subset.rfl (fun _ ih ↦ by
    simp only [Function.iterate_succ_apply']
    exact (percolationStep_mono ih).trans (percolationStep_mono_graph hGG' r _)) t

lemma percolationClosure_anti_threshold (G : SimpleGraph V) {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) (A : Set V) :
    percolationClosure G r₂ A ⊆ percolationClosure G r₁ A :=
  Set.iUnion_mono fun t ↦ Nat.rec Set.Subset.rfl (fun _ ih ↦ by
    simp only [Function.iterate_succ_apply']
    exact (percolationStep_mono ih).trans (percolationStep_anti_threshold G hr _)) t

@[simp]
lemma percolationClosure_zero (G : SimpleGraph V) (A : Set V) :
    percolationClosure G 0 A = Set.univ :=
  Set.eq_univ_of_univ_subset
    ((percolationStep_zero G A).symm ▸ percolationStep_subset_percolationClosure G 0 A)

@[simp]
lemma percolationClosure_univ (G : SimpleGraph V) (r : ℕ) :
    percolationClosure G r Set.univ = Set.univ :=
  Set.eq_univ_of_univ_subset (subset_percolationClosure G r Set.univ)

lemma percolationClosure_empty_of_pos (G : SimpleGraph V) {r : ℕ} (hr : 0 < r) :
    percolationClosure G r ∅ = ∅ :=
  Set.iUnion_eq_empty.mpr fun t ↦ Nat.rec rfl (fun _ ih ↦ by
    rw [Function.iterate_succ_apply', ih, percolationStep_empty_of_pos G hr]) t

lemma percolationClosure_eq_self_of_encard_lt (G : SimpleGraph V) {r : ℕ} {A : Set V}
    (hA : A.encard < r) : percolationClosure G r A = A := by
  have hiter : ∀ t : ℕ, (percolationStep G r)^[t] A = A := fun t ↦ Nat.rec rfl (fun _ ih ↦ by
    rw [Function.iterate_succ_apply', ih, percolationStep_eq_self_of_encard_lt G hA]) t
  ext v; simp [mem_percolationClosure, hiter]

/-- For every graph `G` (possibly infinite), threshold `r`, and set `A`, the bootstrap closure
`percolationClosure G r A` is a fixed point of `percolationStep G r`. -/
@[simp]
theorem percolationStep_percolationClosure (G : SimpleGraph V) (r : ℕ) (A : Set V) :
    percolationStep G r (percolationClosure G r A) = percolationClosure G r A := by
  classical
  refine Set.Subset.antisymm (fun v hv ↦ hv.elim id fun hcard ↦ ?_)
    (subset_percolationStep G r _)
  obtain ⟨f, hfmem, hfinj⟩ := (Set.le_encard_iff_exists_fin_injective _ r).mp hcard
  have htex : ∀ i : Fin r, ∃ t : ℕ, f i ∈ (percolationStep G r)^[t] A :=
    fun i ↦ (mem_percolationClosure G r A (f i)).mp (hfmem i).2
  let t : Fin r → ℕ := fun i ↦ Classical.choose (htex i)
  let T : ℕ := Finset.univ.sup t
  have hfT : ∀ i : Fin r, f i ∈ G.neighborSet v ∩ (percolationStep G r)^[T] A := fun i ↦
    ⟨(hfmem i).1, percolationStep_iterate_mono G r A (Finset.le_sup (Finset.mem_univ i))
      (Classical.choose_spec (htex i))⟩
  have hcardT : (r : ℕ∞) ≤ (G.neighborSet v ∩ (percolationStep G r)^[T] A).encard :=
    (Set.le_encard_iff_exists_fin_injective _ r).mpr ⟨f, hfT, hfinj⟩
  exact percolationStep_iterate_subset_percolationClosure G r A (T + 1)
    ((Function.iterate_succ_apply' (percolationStep G r) T A).symm ▸ Or.inr hcardT)

/-- The bootstrap closure operator is idempotent on arbitrary graphs. -/
@[simp]
theorem percolationClosure_idem (G : SimpleGraph V) (r : ℕ) (A : Set V) :
    percolationClosure G r (percolationClosure G r A) = percolationClosure G r A := by
  have hiter : ∀ t : ℕ,
      (percolationStep G r)^[t] (percolationClosure G r A) = percolationClosure G r A :=
    fun t ↦ Nat.rec rfl (fun _ ih ↦ by
      rw [Function.iterate_succ_apply', ih, percolationStep_percolationClosure G r A]) t
  ext v; simp [mem_percolationClosure, hiter]

/-- **Substitution principle**: if `A` is contained in the closure of `B`, then the closure of
`A` is contained in the closure of `B`. -/
theorem percolationClosure_subset_of_subset {G : SimpleGraph V} {r : ℕ} {A B : Set V}
    (hAB : A ⊆ percolationClosure G r B) :
    percolationClosure G r A ⊆ percolationClosure G r B :=
  (percolationClosure_mono hAB).trans_eq (percolationClosure_idem G r B)

/-- In $3$-neighbor bootstrap percolation, if a vertex `v` has three distinct neighbors `w₁`,
`w₂`, `w₃` already belonging to `percolationClosure G 3 A`, then `v` also belongs to
`percolationClosure G 3 A`. -/
theorem mem_percolationClosure_of_three_neighbors {G : SimpleGraph V} {A : Set V}
    {v w₁ w₂ w₃ : V} (h12 : w₁ ≠ w₂) (h13 : w₁ ≠ w₃) (h23 : w₂ ≠ w₃)
    (ha₁ : G.Adj v w₁) (ha₂ : G.Adj v w₂) (ha₃ : G.Adj v w₃)
    (hm₁ : w₁ ∈ percolationClosure G 3 A) (hm₂ : w₂ ∈ percolationClosure G 3 A)
    (hm₃ : w₃ ∈ percolationClosure G 3 A) : v ∈ percolationClosure G 3 A := by
  rw [← percolationStep_percolationClosure G 3 A, mem_percolationStep]
  refine Or.inr ?_
  have hsub : ({w₁, w₂, w₃} : Set V) ⊆ G.neighborSet v ∩ percolationClosure G 3 A := by
    intro w hw
    rcases hw with rfl | rfl | rfl
    · exact ⟨ha₁, hm₁⟩
    · exact ⟨ha₂, hm₂⟩
    · exact ⟨ha₃, hm₃⟩
  have h3 : ({w₁, w₂, w₃} : Set V).encard = 3 := by
    rw [Set.encard_insert_of_notMem (by simp [h12, h13]), Set.encard_pair h23]
    rfl
  exact h3.symm.le.trans (Set.encard_le_encard hsub)

lemma Iso.image_percolationClosure {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (r : ℕ) (A : Set V) :
    e '' percolationClosure G r A = percolationClosure H r (e '' A) := by
  have hiter : ∀ t : ℕ,
      e '' ((percolationStep G r)^[t] A) = (percolationStep H r)^[t] (e '' A) :=
    fun t ↦ Nat.rec rfl (fun _ ih ↦ by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        Iso.image_percolationStep e, ih]) t
  simp [percolationClosure, Set.image_iUnion, hiter]

/-- On a finite graph, the bootstrap percolation process stabilizes in at most `Nat.card V`
rounds. -/
theorem percolationStep_iterate_natCard_eq_percolationClosure [Finite V]
    (G : SimpleGraph V) (r : ℕ) (A : Set V) :
    (percolationStep G r)^[Nat.card V] A = percolationClosure G r A := by
  refine Set.Subset.antisymm
    (percolationStep_iterate_subset_percolationClosure G r A (Nat.card V)) ?_
  by_cases hstab : ∃ k < Nat.card V,
      (percolationStep G r)^[k + 1] A = (percolationStep G r)^[k] A
  · obtain ⟨k, hklt, hk⟩ := hstab
    have hconst : ∀ {m : ℕ}, k ≤ m →
        (percolationStep G r)^[m] A = (percolationStep G r)^[k] A := by
      intro m hm; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm; clear hm
      induction d with
      | zero => simp
      | succ d ih =>
        rw [← Nat.add_assoc, Function.iterate_succ_apply', ih]
        simpa [Function.iterate_succ_apply'] using hk
    rw [hconst hklt.le]
    exact Set.iUnion_subset fun n ↦ (le_total n k).elim
      (percolationStep_iterate_mono G r A) fun hkn ↦ (hconst hkn).subset
  · push Not at hstab
    have hgrow : ∀ k ≤ Nat.card V, k ≤ ((percolationStep G r)^[k] A).ncard := by
      intro k hk; induction k with
      | zero => exact Nat.zero_le _
      | succ k ih =>
        have hsub : (percolationStep G r)^[k] A ⊆ (percolationStep G r)^[k + 1] A :=
          (Function.iterate_succ_apply' _ k A).symm ▸ subset_percolationStep G r _
        have hlt := Set.ncard_lt_ncard (hsub.ssubset_of_ne (Ne.symm (hstab k hk))) (Set.toFinite _)
        exact Nat.succ_le_of_lt ((ih (Nat.le_of_succ_le hk)).trans_lt hlt)
    rw [Set.eq_of_subset_of_ncard_le (s := (percolationStep G r)^[Nat.card V] A) (Set.subset_univ _)
      ((Set.ncard_univ V).symm ▸ hgrow (Nat.card V) le_rfl) (Set.toFinite _)]
    exact Set.subset_univ _

end BootstrapClosure

/-! ### 2. Percolating Sets and Finset Bridge -/

section PercolatingSet

variable {V W : Type*}

/-- A vertex subset `A` is an **$r$-percolating set** in `G` if its $r$-bootstrap closure
is all of `Set.univ`. -/
def IsPercolatingSet (G : SimpleGraph V) (r : ℕ) (A : Set V) : Prop :=
  percolationClosure G r A = Set.univ

lemma isPercolatingSet_def (G : SimpleGraph V) (r : ℕ) (A : Set V) :
    IsPercolatingSet G r A = (percolationClosure G r A = Set.univ) := by rfl

@[simp, grind =]
lemma isPercolatingSet_iff (G : SimpleGraph V) (r : ℕ) (A : Set V) :
    IsPercolatingSet G r A ↔ percolationClosure G r A = Set.univ := Iff.rfl

lemma isPercolatingSet_univ (G : SimpleGraph V) (r : ℕ) : IsPercolatingSet G r Set.univ := by simp

lemma isPercolatingSet_zero (G : SimpleGraph V) (A : Set V) : IsPercolatingSet G 0 A := by simp

lemma isPercolatingSet_empty_iff (G : SimpleGraph V) (r : ℕ) :
    IsPercolatingSet G r ∅ ↔ r = 0 ∨ IsEmpty V := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp
  · rw [isPercolatingSet_iff, percolationClosure_empty_of_pos G hr, eq_comm, Set.univ_eq_empty_iff]
    simp [hr.ne']

lemma IsPercolatingSet.mono {G : SimpleGraph V} {r : ℕ} {A B : Set V}
    (hA : IsPercolatingSet G r A) (hAB : A ⊆ B) : IsPercolatingSet G r B :=
  Set.eq_univ_of_univ_subset (hA ▸ percolationClosure_mono hAB)

lemma IsPercolatingSet.of_le {G G' : SimpleGraph V} {r : ℕ} {A : Set V}
    (hA : IsPercolatingSet G r A) (hGG' : G ≤ G') : IsPercolatingSet G' r A :=
  Set.eq_univ_of_univ_subset (hA ▸ percolationClosure_mono_graph hGG' r A)

lemma IsPercolatingSet.of_le_threshold {G : SimpleGraph V} {r₁ r₂ : ℕ} {A : Set V}
    (hA : IsPercolatingSet G r₂ A) (hr : r₁ ≤ r₂) : IsPercolatingSet G r₁ A :=
  Set.eq_univ_of_univ_subset (hA ▸ percolationClosure_anti_threshold G hr A)

lemma IsPercolatingSet.of_subset_percolationClosure {G : SimpleGraph V} {r : ℕ} {A B : Set V}
    (hA : IsPercolatingSet G r A) (hAB : A ⊆ percolationClosure G r B) : IsPercolatingSet G r B :=
  Set.eq_univ_of_univ_subset (hA ▸ percolationClosure_subset_of_subset hAB)

lemma Iso.isPercolatingSet_image_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (r : ℕ) (A : Set V) : IsPercolatingSet H r (e '' A) ↔ IsPercolatingSet G r A := by
  rw [isPercolatingSet_iff, isPercolatingSet_iff, ← Iso.image_percolationClosure e r A]
  refine ⟨fun h ↦ Set.eq_univ_iff_forall.mpr fun v ↦
      e.injective.mem_set_image.mp (h ▸ Set.mem_univ (e v)),
    fun h ↦ by rw [h, Set.image_univ, e.surjective.range_eq]⟩

/-- Positive witness for `PaperLib.SimpleGraph.IsPercolatingSet` on a nontrivial vertex type. -/
theorem exists_nontrivial_isPercolatingSet [Nontrivial V] (G : SimpleGraph V) (r : ℕ) :
    ∃ A : Set V, A.Nontrivial ∧ IsPercolatingSet G r A :=
  let ⟨x, y, hxy⟩ := exists_pair_ne V
  ⟨Set.univ, ⟨x, Set.mem_univ x, y, Set.mem_univ y, hxy⟩, isPercolatingSet_univ G r⟩

/-- Negative witness for `PaperLib.SimpleGraph.IsPercolatingSet` on a nontrivial vertex type
(`0 < r`). -/
theorem exists_nontrivial_not_isPercolatingSet [Nontrivial V] (G : SimpleGraph V) {r : ℕ}
    (hr : 0 < r) : ∃ A : Set V, ¬ IsPercolatingSet G r A :=
  ⟨∅, by rw [isPercolatingSet_empty_iff]; simp [hr.ne', not_isEmpty_of_nonempty]⟩

end PercolatingSet

section FinsetBridge

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Computable `Finset` one-step $r$-bootstrap operator on a finite decidable graph. -/
@[expose]
def percolationStepFinset (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℕ) (S : Finset V) :
    Finset V :=
  S ∪ Finset.univ.filter fun v : V ↦ r ≤ (G.neighborFinset v ∩ S).card

lemma percolationStepFinset_def (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℕ) (S : Finset V) :
    percolationStepFinset G r S =
      S ∪ Finset.univ.filter fun v : V ↦ r ≤ (G.neighborFinset v ∩ S).card := rfl

@[simp, norm_cast]
lemma coe_percolationStepFinset (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℕ) (S : Finset V) :
    (percolationStepFinset G r S : Set V) = percolationStep G r (S : Set V) := by
  ext v
  simp only [percolationStepFinset_def, Finset.coe_union, Finset.coe_filter, Finset.mem_coe,
    Finset.mem_univ, true_and, Set.mem_union, Set.mem_ofPred_eq, mem_percolationStep]
  refine or_congr_right ?_
  rw [← Nat.cast_le (α := ℕ∞), ← Set.encard_coe_eq_coe_finsetCard, Finset.coe_inter,
    coe_neighborFinset]

@[simp, grind =]
lemma mem_percolationStepFinset (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℕ)
    (S : Finset V) (v : V) :
    v ∈ percolationStepFinset G r S ↔ v ∈ S ∨ r ≤ (G.neighborFinset v ∩ S).card := by
  simp [percolationStepFinset_def]

@[norm_cast]
lemma coe_percolationStepFinset_iterate (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℕ)
    (S : Finset V) (t : ℕ) :
    ((percolationStepFinset G r)^[t] S : Set V) = (percolationStep G r)^[t] (S : Set V) := by
  induction t generalizing S with
  | zero => rfl
  | succ t ih => simp only [Function.iterate_succ_apply, ih, coe_percolationStepFinset]

/-- Iterating `PaperLib.SimpleGraph.percolationStepFinset` `Fintype.card V` times computes the
$r$-bootstrap closure of a finset. -/
theorem percolationStepFinset_iterate_card_eq (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℕ)
    (S : Finset V) :
    ((percolationStepFinset G r)^[Fintype.card V] S : Set V) =
      percolationClosure G r (S : Set V) := by
  rw [coe_percolationStepFinset_iterate, ← Nat.card_eq_fintype_card,
    percolationStep_iterate_natCard_eq_percolationClosure G r (S : Set V)]

/-- A finset `S` is $r$-percolating in `G` iff iterating
`PaperLib.SimpleGraph.percolationStepFinset` `Fintype.card V` times yields `Finset.univ`. -/
theorem isPercolatingSet_coe_iff_iterate_card_eq_univ (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : ℕ) (S : Finset V) :
    IsPercolatingSet G r (S : Set V) ↔
      (percolationStepFinset G r)^[Fintype.card V] S = Finset.univ := by
  rw [isPercolatingSet_iff, ← percolationStepFinset_iterate_card_eq G r S, ← Finset.coe_univ,
    Finset.coe_inj]

/-- Decidability of `PaperLib.SimpleGraph.IsPercolatingSet` for a finset in a finite decidable
graph. -/
instance instDecidableIsPercolatingSetCoe (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : ℕ) (S : Finset V) : Decidable (IsPercolatingSet G r (S : Set V)) :=
  decidable_of_iff' ((percolationStepFinset G r)^[Fintype.card V] S = Finset.univ)
    (isPercolatingSet_coe_iff_iterate_card_eq_univ G r S)

end FinsetBridge

/-! ### 3. Percolation Number and Minimum Percolating Sets -/

section PercolationNumber

variable {V W : Type*}

/-- The **$r$-percolation number** $m(G, r)$ of a finite graph `G`: the minimum cardinality of an
$r$-percolating set in `G`. Because `Finset.univ` always $r$-percolates, the infimum is taken over
a nonempty set of natural numbers. -/
noncomputable def percolationNumber [Fintype V] (G : SimpleGraph V) (r : ℕ) : ℕ :=
  sInf {k | k ≤ Fintype.card V ∧ ∃ S : Finset V, IsPercolatingSet G r (S : Set V) ∧ S.card = k}

lemma percolationNumber_def [Fintype V] (G : SimpleGraph V) (r : ℕ) :
    percolationNumber G r =
      sInf {k | ∃ S : Finset V, IsPercolatingSet G r (S : Set V) ∧ S.card = k} := by
  rw [percolationNumber]; congr 1; ext k
  exact ⟨fun ⟨_, h⟩ ↦ h, fun ⟨S, hS, hc⟩ ↦ ⟨hc ▸ S.card_le_univ, S, hS, hc⟩⟩

/-- Every finite graph admits a percolating finset attaining
`PaperLib.SimpleGraph.percolationNumber`. -/
theorem exists_isPercolatingSet_card_eq_percolationNumber [Fintype V] (G : SimpleGraph V) (r : ℕ) :
    ∃ S : Finset V, IsPercolatingSet G r (S : Set V) ∧ S.card = percolationNumber G r := by
  rw [percolationNumber_def]
  exact Nat.sInf_mem (s := {k | ∃ S : Finset V, IsPercolatingSet G r (S : Set V) ∧ S.card = k})
    ⟨Fintype.card V, Finset.univ, by simp, Finset.card_univ⟩

/-- Every finite graph admits a percolating set whose `Set.ncard` equals
`PaperLib.SimpleGraph.percolationNumber`. -/
theorem exists_isPercolatingSet_ncard_eq_percolationNumber [Fintype V] (G : SimpleGraph V)
    (r : ℕ) : ∃ A : Set V, IsPercolatingSet G r A ∧ A.ncard = percolationNumber G r := by
  obtain ⟨S, hS, hcard⟩ := exists_isPercolatingSet_card_eq_percolationNumber G r
  exact ⟨(S : Set V), hS, by simpa using hcard⟩

lemma percolationNumber_le_of_isPercolatingSet [Fintype V] {G : SimpleGraph V} {r : ℕ}
    {S : Finset V} (hS : IsPercolatingSet G r (S : Set V)) :
    percolationNumber G r ≤ S.card := by
  rw [percolationNumber_def]; exact Nat.sInf_le ⟨S, hS, rfl⟩

lemma percolationNumber_le_of_isPercolatingSet_ncard [Fintype V] {G : SimpleGraph V} {r : ℕ}
    {A : Set V} (hA : IsPercolatingSet G r A) : percolationNumber G r ≤ A.ncard := by
  classical
  have hS : IsPercolatingSet G r (((Set.toFinite A).toFinset : Finset V) : Set V) := by
    simpa using hA
  simpa [Set.ncard_eq_toFinset_card A (Set.toFinite A)] using
    percolationNumber_le_of_isPercolatingSet hS

lemma percolationNumber_le_card [Fintype V] (G : SimpleGraph V) (r : ℕ) :
    percolationNumber G r ≤ Fintype.card V :=
  (percolationNumber_le_of_isPercolatingSet (G := G) (S := Finset.univ) (by simp)).trans_eq
    Finset.card_univ

lemma le_percolationNumber_iff [Fintype V] {G : SimpleGraph V} {r k : ℕ} :
    k ≤ percolationNumber G r ↔ ∀ A : Set V, IsPercolatingSet G r A → k ≤ A.ncard := by
  refine ⟨fun hk A hA ↦ hk.trans (percolationNumber_le_of_isPercolatingSet_ncard hA), fun h ↦ ?_⟩
  obtain ⟨A, hA, hcard⟩ := exists_isPercolatingSet_ncard_eq_percolationNumber G r
  exact hcard ▸ h A hA

lemma percolationNumber_eq_iff [Fintype V] {G : SimpleGraph V} {r k : ℕ} :
    percolationNumber G r = k ↔
      (∃ A : Set V, IsPercolatingSet G r A ∧ A.ncard = k) ∧
        ∀ A : Set V, IsPercolatingSet G r A → k ≤ A.ncard := by
  refine ⟨fun h ↦ ?_, fun ⟨⟨A, hA, hcard⟩, hle⟩ ↦ le_antisymm ?_ ?_⟩
  · subst h
    exact ⟨exists_isPercolatingSet_ncard_eq_percolationNumber G r,
      le_percolationNumber_iff.mp le_rfl⟩
  · exact hcard ▸ percolationNumber_le_of_isPercolatingSet_ncard hA
  · exact le_percolationNumber_iff.mpr hle

@[simp]
lemma percolationNumber_of_isEmpty [Fintype V] [IsEmpty V] (G : SimpleGraph V) (r : ℕ) :
    percolationNumber G r = 0 :=
  Nat.eq_zero_of_le_zero (percolationNumber_le_card G r |>.trans_eq Fintype.card_eq_zero)

@[simp]
lemma percolationNumber_zero_eq_zero [Fintype V] (G : SimpleGraph V) :
    percolationNumber G 0 = 0 :=
  Nat.eq_zero_of_le_zero
    ((percolationNumber_le_of_isPercolatingSet (G := G) (S := ∅) (by simp)).trans_eq
      Finset.card_empty)

lemma percolationNumber_anti [Fintype V] {G G' : SimpleGraph V} (hGG' : G ≤ G') (r : ℕ) :
    percolationNumber G' r ≤ percolationNumber G r := by
  obtain ⟨S, hS, hcard⟩ := exists_isPercolatingSet_card_eq_percolationNumber G r
  exact hcard ▸ percolationNumber_le_of_isPercolatingSet (hS.of_le hGG')

lemma percolationNumber_mono_threshold [Fintype V] (G : SimpleGraph V) {r₁ r₂ : ℕ}
    (hr : r₁ ≤ r₂) : percolationNumber G r₁ ≤ percolationNumber G r₂ := by
  obtain ⟨S, hS, hcard⟩ := exists_isPercolatingSet_card_eq_percolationNumber G r₂
  exact hcard ▸ percolationNumber_le_of_isPercolatingSet (hS.of_le_threshold hr)

lemma Iso.percolationNumber_eq [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (r : ℕ) : percolationNumber G r = percolationNumber H r := by
  rw [percolationNumber_def, percolationNumber_def]; congr 1; ext k
  refine ⟨fun ⟨S, hS, hc⟩ ↦ ⟨S.map e.toEquiv.toEmbedding, ?_, by simpa using hc⟩,
    fun ⟨T, hT, hc⟩ ↦ ⟨T.map e.symm.toEquiv.toEmbedding, ?_, by simpa using hc⟩⟩
  · simpa [Finset.coe_map] using (Iso.isPercolatingSet_image_iff e r (S : Set V)).mpr hS
  · simpa [Finset.coe_map] using (Iso.isPercolatingSet_image_iff e.symm r (T : Set W)).mpr hT

/-- Every finite graph satisfies the universal lower bound $\min(r, |V|) \le m(G, r)$, since any
subset of cardinality strictly less than `r` is already a fixed point of `percolationStep`. -/
lemma min_le_percolationNumber [Fintype V] (G : SimpleGraph V) (r : ℕ) :
    min r (Fintype.card V) ≤ percolationNumber G r := by
  refine le_percolationNumber_iff.mpr fun A hA ↦ ?_
  by_contra! hlt
  have hlt_r : A.encard < r := by
    rw [← (Set.toFinite A).cast_ncard_eq, Nat.cast_lt]
    exact lt_of_lt_of_le hlt (min_le_left _ _)
  have huniv : A = Set.univ := by
    rw [← percolationClosure_eq_self_of_encard_lt G hlt_r]; exact hA
  have hcard : A.ncard = Fintype.card V := by
    rw [huniv, Set.ncard_univ, Nat.card_eq_fintype_card]
  exact not_le_of_gt (lt_of_lt_of_le hlt (min_le_right _ _)) hcard.ge

/-- A subset `A` is a **minimum $r$-percolating set** of a finite graph `G` if `A` $r$-percolates
in `G` and `A.ncard = percolationNumber G r`. -/
def IsMinPercolatingSet [Fintype V] (G : SimpleGraph V) (r : ℕ) (A : Set V) : Prop :=
  IsPercolatingSet G r A ∧ A.ncard = percolationNumber G r

lemma isMinPercolatingSet_def [Fintype V] (G : SimpleGraph V) (r : ℕ) (A : Set V) :
    IsMinPercolatingSet G r A = (IsPercolatingSet G r A ∧ A.ncard = percolationNumber G r) := by
  rfl

@[simp, grind =]
lemma isMinPercolatingSet_iff [Fintype V] (G : SimpleGraph V) (r : ℕ) (A : Set V) :
    IsMinPercolatingSet G r A ↔ IsPercolatingSet G r A ∧ A.ncard = percolationNumber G r :=
  Iff.rfl

lemma IsMinPercolatingSet.isPercolatingSet [Fintype V] {G : SimpleGraph V} {r : ℕ} {A : Set V}
    (hA : IsMinPercolatingSet G r A) : IsPercolatingSet G r A := hA.1

lemma IsMinPercolatingSet.ncard_eq [Fintype V] {G : SimpleGraph V} {r : ℕ} {A : Set V}
    (hA : IsMinPercolatingSet G r A) : A.ncard = percolationNumber G r := hA.2

lemma IsMinPercolatingSet.ncard_le [Fintype V] {G : SimpleGraph V} {r : ℕ} {A B : Set V}
    (hA : IsMinPercolatingSet G r A) (hB : IsPercolatingSet G r B) : A.ncard ≤ B.ncard :=
  hA.ncard_eq.trans_le (percolationNumber_le_of_isPercolatingSet_ncard hB)

/-- Every finite graph admits a minimum $r$-percolating set. -/
theorem exists_isMinPercolatingSet [Fintype V] (G : SimpleGraph V) (r : ℕ) :
    ∃ A : Set V, IsMinPercolatingSet G r A :=
  exists_isPercolatingSet_ncard_eq_percolationNumber G r

lemma Iso.isMinPercolatingSet_image_iff [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (r : ℕ) (A : Set V) :
    IsMinPercolatingSet H r (e '' A) ↔ IsMinPercolatingSet G r A := by
  simp only [isMinPercolatingSet_iff, Iso.isPercolatingSet_image_iff e,
    Set.ncard_image_of_injective A e.injective, Iso.percolationNumber_eq e]

end PercolationNumber

end PaperLib.SimpleGraph
