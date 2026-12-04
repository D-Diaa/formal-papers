module

public import PaperLib.Geometry.SpherePacking.ContactNumber

/-!
# Greedy Sphere Packing Sequences and List Contact Counting

Metric and combinatorial foundations for greedy contact-maximizing sphere packing sequences on
ambient candidate sets, their invariance under isometries, and a computable contact-counting
bridge for injectively encoded coordinate lists.

## Main declarations

- `IsGreedyContactStep`, `isGreedyContactStep_def`, `isGreedyContactStep_iff`,
  `IsGreedyContactStep.mem_grid`, `IsGreedyContactStep.notMem_placed`,
  `IsGreedyContactStep.contactDegree_le`, `isGreedyContactStep_empty_iff`,
  `isGreedyContactStep_image_isometryEquiv_iff`, `IsGreedyContactStep.image_isometryEquiv`,
  `isGreedyContactStep_image_linearIsometryEquiv_iff`,
  `IsGreedyContactStep.image_linearIsometryEquiv`,
  `exists_isGreedyContactStep`, `exists_not_isGreedyContactStep`
- `IsGreedyPackingSeq`, `isGreedyPackingSeq_def`, `isGreedyPackingSeq_iff`,
  `isGreedyPackingSeq_nil`, `isGreedyPackingSeq_singleton`,
  `isGreedyPackingSeq_append_singleton`, `IsGreedyPackingSeq.take`,
  `IsGreedyPackingSeq.nodup`, `IsGreedyPackingSeq.nodup_take`,
  `IsGreedyPackingSeq.setOf_mem_subset`, `IsGreedyPackingSeq.setOf_mem_take_subset`,
  `IsGreedyPackingSeq.finite_setOf_mem`, `IsGreedyPackingSeq.finite_setOf_mem_take`,
  `IsGreedyPackingSeq.ncard_setOf_mem`, `IsGreedyPackingSeq.ncard_setOf_mem_take`,
  `IsGreedyPackingSeq.isSpherePacking_setOf_mem`,
  `IsGreedyPackingSeq.isSpherePacking_setOf_mem_take`,
  `IsGreedyPackingSeq.contactNumber_le_subsetMaxContactNumber`,
  `IsGreedyPackingSeq.contactNumber_take_le_subsetMaxContactNumber`,
  `isGreedyPackingSeq_map_isometryEquiv_iff`, `IsGreedyPackingSeq.map_isometryEquiv`,
  `isGreedyPackingSeq_map_linearIsometryEquiv_iff`, `IsGreedyPackingSeq.map_linearIsometryEquiv`,
  `exists_isGreedyPackingSeq`, `exists_not_isGreedyPackingSeq`
- `listContactDegree`, `listContactDegree_def`, `listContactDegree_nil`,
  `listContactDegree_cons`, `listContactDegree_append`, `listContactDegree_append_singleton`,
  `listContactCount`, `listContactCount_def`, `listContactCount_nil`, `listContactCount_cons`,
  `listContactCount_append_singleton`, `contactDegree_image_setOf_mem_nodup`,
  `contactDegree_setOf_mem_map_nodup`, `contactNumber_image_setOf_mem_nodup`,
  `contactNumber_setOf_mem_map_nodup`, `isGreedyPackingSeq_map_iff`
-/

@[expose] public section

namespace EuclideanGeometry

/-! ### Greedy contact steps -/

section GreedyContactStep

variable {E E' : Type*} [PseudoMetricSpace E] [PseudoMetricSpace E']

private theorem contactNeighbors_image_isometryEquiv (e : E ≃ᵢ E') (r : ℝ) (S : Set E) (x : E) :
    contactNeighbors r (e '' S) (e x) = e '' contactNeighbors r S x := by
  ext y
  simp only [mem_contactNeighbors_iff, Set.mem_image]
  constructor
  · rintro ⟨⟨z, hzS, rfl⟩, hne, hd⟩
    exact ⟨z, ⟨hzS, fun h ↦ hne (congrArg e h), by rwa [e.dist_eq] at hd⟩, rfl⟩
  · rintro ⟨z, ⟨hzS, hne, hd⟩, rfl⟩
    exact ⟨⟨z, hzS, rfl⟩, e.injective.ne hne, by rw [e.dist_eq, hd]⟩

private theorem contactDegree_image_isometryEquiv (e : E ≃ᵢ E') (r : ℝ) (S : Set E) (x : E) :
    contactDegree r (e '' S) (e x) = contactDegree r S x := by
  rw [contactDegree_def, contactDegree_def, contactNeighbors_image_isometryEquiv e,
    Set.ncard_image_of_injective _ e.injective]

/-- In a pseudo-metric space `E`, `x` is a greedy contact step from placed centers `S` in the
ambient candidate set `G` at radius `r` if `x ∈ G \ S` and `x` maximizes `contactDegree r S`
among all unplaced candidates `y ∈ G \ S`. -/
def IsGreedyContactStep (r : ℝ) (G S : Set E) (x : E) : Prop :=
  x ∈ G ∧ x ∉ S ∧ ∀ y ∈ G, y ∉ S → contactDegree r S y ≤ contactDegree r S x

theorem isGreedyContactStep_def (r : ℝ) (G S : Set E) (x : E) :
    IsGreedyContactStep r G S x =
      (x ∈ G ∧ x ∉ S ∧ ∀ y ∈ G, y ∉ S → contactDegree r S y ≤ contactDegree r S x) :=
  rfl

@[simp, grind =]
theorem isGreedyContactStep_iff {r : ℝ} {G S : Set E} {x : E} :
    IsGreedyContactStep r G S x ↔
      x ∈ G ∧ x ∉ S ∧ ∀ y ∈ G, y ∉ S → contactDegree r S y ≤ contactDegree r S x :=
  Iff.rfl

theorem IsGreedyContactStep.mem_grid {r : ℝ} {G S : Set E} {x : E}
    (h : IsGreedyContactStep r G S x) : x ∈ G :=
  h.1

theorem IsGreedyContactStep.notMem_placed {r : ℝ} {G S : Set E} {x : E}
    (h : IsGreedyContactStep r G S x) : x ∉ S :=
  h.2.1

theorem IsGreedyContactStep.contactDegree_le {r : ℝ} {G S : Set E} {x y : E}
    (h : IsGreedyContactStep r G S x) (hyG : y ∈ G) (hyS : y ∉ S) :
    contactDegree r S y ≤ contactDegree r S x :=
  h.2.2 y hyG hyS

/-- From an empty set of placed centers, every candidate `x ∈ G` is a greedy contact step. -/
theorem isGreedyContactStep_empty_iff {r : ℝ} {G : Set E} {x : E} :
    IsGreedyContactStep r G ∅ x ↔ x ∈ G := by
  rw [isGreedyContactStep_iff]
  refine ⟨fun h ↦ h.1, fun hx ↦ ⟨hx, Set.notMem_empty x, fun _ _ _ ↦ ?_⟩⟩
  simp only [contactDegree_empty, le_refl]

/-- Isometric equivalences preserve and reflect greedy contact steps. -/
theorem isGreedyContactStep_image_isometryEquiv_iff (e : E ≃ᵢ E') {r : ℝ} {G S : Set E} {x : E} :
    IsGreedyContactStep r (e '' G) (e '' S) (e x) ↔ IsGreedyContactStep r G S x := by
  simp only [isGreedyContactStep_iff, e.injective.mem_set_image]
  constructor
  · rintro ⟨hxG, hxS, hmax⟩
    refine ⟨hxG, hxS, fun y hyG hyS ↦ ?_⟩
    have hle := hmax (e y) ⟨y, hyG, rfl⟩ (by rwa [e.injective.mem_set_image])
    rwa [contactDegree_image_isometryEquiv e, contactDegree_image_isometryEquiv e] at hle
  · rintro ⟨hxG, hxS, hmax⟩
    refine ⟨hxG, hxS, ?_⟩
    rintro _ ⟨y, hyG, rfl⟩ hyS
    rw [e.injective.mem_set_image] at hyS
    rw [contactDegree_image_isometryEquiv e, contactDegree_image_isometryEquiv e]
    exact hmax y hyG hyS

/-- Isometric equivalences map greedy contact steps to greedy contact steps. -/
theorem IsGreedyContactStep.image_isometryEquiv {r : ℝ} {G S : Set E} {x : E}
    (h : IsGreedyContactStep r G S x) (e : E ≃ᵢ E') :
    IsGreedyContactStep r (e '' G) (e '' S) (e x) :=
  (isGreedyContactStep_image_isometryEquiv_iff e).mpr h

/-- Linear isometric equivalences preserve and reflect greedy contact steps. -/
theorem isGreedyContactStep_image_linearIsometryEquiv_iff {F F' : Type*}
    [SeminormedAddCommGroup F] [NormedSpace ℝ F] [SeminormedAddCommGroup F'] [NormedSpace ℝ F']
    (e : F ≃ₗᵢ[ℝ] F') {r : ℝ} {G S : Set F} {x : F} :
    IsGreedyContactStep r (e '' G) (e '' S) (e x) ↔ IsGreedyContactStep r G S x :=
  isGreedyContactStep_image_isometryEquiv_iff e.toIsometryEquiv

/-- Linear isometric equivalences map greedy contact steps to greedy contact steps. -/
theorem IsGreedyContactStep.image_linearIsometryEquiv {F F' : Type*}
    [SeminormedAddCommGroup F] [NormedSpace ℝ F] [SeminormedAddCommGroup F'] [NormedSpace ℝ F']
    {r : ℝ} {G S : Set F} {x : F} (h : IsGreedyContactStep r G S x) (e : F ≃ₗᵢ[ℝ] F') :
    IsGreedyContactStep r (e '' G) (e '' S) (e x) :=
  (isGreedyContactStep_image_linearIsometryEquiv_iff e).mpr h

private theorem contactDegree_singleton_real_zero_two :
    contactDegree 1 ({(0 : ℝ)} : Set ℝ) 2 = 1 := by
  have hnb : contactNeighbors 1 ({(0 : ℝ)} : Set ℝ) 2 = {0} := by
    ext z
    rw [mem_contactNeighbors_iff, Set.mem_singleton_iff]
    refine ⟨fun h ↦ h.1, ?_⟩
    rintro rfl
    refine ⟨rfl, by norm_num, ?_⟩
    rw [Real.dist_eq]
    norm_num
  rw [contactDegree_def, hnb, Set.ncard_singleton]

private theorem contactDegree_singleton_real_zero_five :
    contactDegree 1 ({(0 : ℝ)} : Set ℝ) 5 = 0 := by
  have hnb : contactNeighbors 1 ({(0 : ℝ)} : Set ℝ) 5 = ∅ := by
    ext z
    rw [mem_contactNeighbors_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
    rintro ⟨rfl, _, hd⟩
    rw [Real.dist_eq] at hd
    norm_num at hd
  rw [contactDegree_def, hnb, Set.ncard_empty]

private theorem isGreedyContactStep_real_two :
    IsGreedyContactStep 1 ({0, 2, 5} : Set ℝ) {0} 2 := by
  rw [isGreedyContactStep_iff]
  refine ⟨by simp, by norm_num, ?_⟩
  rintro z (rfl | rfl | rfl) hz
  · exact False.elim (hz (Set.mem_singleton 0))
  · exact le_rfl
  · rw [contactDegree_singleton_real_zero_two, contactDegree_singleton_real_zero_five]
    exact Nat.zero_le 1

/-- Positive non-vacuity witness for `IsGreedyContactStep` on `ℝ` with a competing unplaced
candidate in `G \ S`. -/
theorem exists_isGreedyContactStep :
    ∃ (G S : Set ℝ) (x y : ℝ), x ≠ y ∧ y ∈ G ∧ y ∉ S ∧ IsGreedyContactStep 1 G S x :=
  ⟨{0, 2, 5}, {0}, 2, 5, by norm_num, by simp, by norm_num, isGreedyContactStep_real_two⟩

/-- Negative non-tautology witness for `IsGreedyContactStep` on `ℝ`: an unplaced candidate
`x ∈ G \ S` with strictly smaller contact degree fails `IsGreedyContactStep`. -/
theorem exists_not_isGreedyContactStep :
    ∃ (G S : Set ℝ) (x : ℝ), x ∈ G ∧ x ∉ S ∧ ¬ IsGreedyContactStep 1 G S x := by
  refine ⟨{0, 2, 5}, {0}, 5, by simp, by norm_num, ?_⟩
  rw [isGreedyContactStep_iff]
  rintro ⟨_, _, hmax⟩
  have hle := hmax 2 (by simp) (by norm_num)
  rw [contactDegree_singleton_real_zero_two, contactDegree_singleton_real_zero_five] at hle
  omega

end GreedyContactStep

/-! ### Greedy sphere packing sequences -/

section GreedyPackingSeq

variable {E E' : Type*} [PseudoMetricSpace E] [PseudoMetricSpace E']

private theorem ncard_setOf_mem_of_nodup {α : Type*} {l : List α} (hl : l.Nodup) :
    { a : α | a ∈ l }.ncard = l.length := by
  classical
  have hcoe : ((l.toFinset : Finset α) : Set α) = { a : α | a ∈ l } := by
    ext a
    simp
  rw [← hcoe, Set.ncard_coe_finset, List.toFinset_card_of_nodup hl]

/-- A finite list `L` of centers in a pseudo-metric space `E` is a greedy sphere packing sequence
in `G` at radius `r` if each entry `L[i]` is a greedy contact step with respect to the prefix
`{ z | z ∈ L.take i.1 }`. -/
def IsGreedyPackingSeq (r : ℝ) (G : Set E) (L : List E) : Prop :=
  ∀ i : Fin L.length, IsGreedyContactStep r G { z : E | z ∈ L.take i.1 } L[i]

theorem isGreedyPackingSeq_def (r : ℝ) (G : Set E) (L : List E) :
    IsGreedyPackingSeq r G L =
      (∀ i : Fin L.length, IsGreedyContactStep r G { z : E | z ∈ L.take i.1 } L[i]) :=
  rfl

theorem isGreedyPackingSeq_iff {r : ℝ} {G : Set E} {L : List E} :
    IsGreedyPackingSeq r G L ↔
      ∀ i : Fin L.length, IsGreedyContactStep r G { z : E | z ∈ L.take i.1 } L[i] :=
  Iff.rfl

@[simp]
theorem isGreedyPackingSeq_nil (r : ℝ) (G : Set E) : IsGreedyPackingSeq r G [] :=
  fun i ↦ Fin.elim0 i

@[simp, grind =]
theorem isGreedyPackingSeq_singleton {r : ℝ} {G : Set E} {x : E} :
    IsGreedyPackingSeq r G [x] ↔ x ∈ G := by
  rw [isGreedyPackingSeq_iff]
  constructor
  · intro h
    exact (h ⟨0, by simp⟩).mem_grid
  · intro hx ⟨i, hi⟩
    have hi0 : i = 0 := by simpa using hi
    subst hi0
    have hemp : { z : E | z ∈ ([x] : List E).take 0 } = (∅ : Set E) := by
      ext z
      simp
    simp only [Fin.getElem_fin, List.getElem_cons_zero, hemp, isGreedyContactStep_empty_iff]
    exact hx

@[simp, grind =]
theorem isGreedyPackingSeq_append_singleton {r : ℝ} {G : Set E} {L : List E} {x : E} :
    IsGreedyPackingSeq r G (L ++ [x]) ↔
      IsGreedyPackingSeq r G L ∧ IsGreedyContactStep r G { z : E | z ∈ L } x := by
  rw [isGreedyPackingSeq_iff, isGreedyPackingSeq_iff]
  constructor
  · intro h
    refine ⟨fun ⟨i, hi⟩ ↦ ?_, ?_⟩
    · have hi' : i < (L ++ [x]).length := by rw [List.length_append]; omega
      have hstep := h ⟨i, hi'⟩
      have htake : (L ++ [x]).take i = L.take i := List.take_append_of_le_length hi.le
      have hget : (L ++ [x])[i]'hi' = L[i] := List.getElem_append_left hi
      simpa only [Fin.getElem_fin, htake, hget] using hstep
    · have hlast : L.length < (L ++ [x]).length := by simp
      have hstep := h ⟨L.length, hlast⟩
      have htake : (L ++ [x]).take L.length = L := by simp
      have hget : (L ++ [x])[L.length]'hlast = x := by simp
      simpa only [Fin.getElem_fin, htake, hget] using hstep
  · rintro ⟨hL, hx⟩ ⟨i, hi⟩
    rw [List.length_append, List.length_singleton] at hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
    · have hstep := hL ⟨i, hlt⟩
      have htake : (L ++ [x]).take i = L.take i := List.take_append_of_le_length hlt.le
      have hget : (L ++ [x])[i] = L[i] := List.getElem_append_left hlt
      simpa only [Fin.getElem_fin, htake, hget] using hstep
    · have htake : (L ++ [x]).take L.length = L := by simp
      have hget : (L ++ [x])[L.length] = x := by simp
      simpa only [Fin.getElem_fin, htake, hget] using hx

/-- Prefix reconstruction: every prefix `L.take n` of a greedy packing sequence in `G` is again
a greedy packing sequence in `G`. -/
theorem IsGreedyPackingSeq.take {r : ℝ} {G : Set E} {L : List E}
    (hL : IsGreedyPackingSeq r G L) (n : ℕ) : IsGreedyPackingSeq r G (L.take n) := by
  rw [isGreedyPackingSeq_iff] at hL ⊢
  intro ⟨i, hi⟩
  rw [List.length_take] at hi
  have hiL : i < L.length := Nat.lt_of_lt_of_le hi (Nat.min_le_right n L.length)
  have hin : i < n := Nat.lt_of_lt_of_le hi (Nat.min_le_left n L.length)
  have hstep := hL ⟨i, hiL⟩
  have htake : (L.take n).take i = L.take i := by
    rw [List.take_take, Nat.min_eq_left hin.le]
  have hget : (L.take n)[i] = L[i] := List.getElem_take
  simpa only [Fin.getElem_fin, htake, hget] using hstep

/-- Every greedy packing sequence has pairwise distinct entries. -/
theorem IsGreedyPackingSeq.nodup {r : ℝ} {G : Set E} {L : List E}
    (hL : IsGreedyPackingSeq r G L) : L.Nodup := by
  induction L using List.reverseRecOn with
  | nil => exact List.nodup_nil
  | append_singleton xs x ih =>
    rw [isGreedyPackingSeq_append_singleton] at hL
    rw [List.nodup_append]
    refine ⟨ih hL.1, List.nodup_singleton x, fun a ha b hb hab ↦ ?_⟩
    subst hab
    rw [List.mem_singleton] at hb
    subst hb
    exact hL.2.notMem_placed ha

/-- Every prefix of a greedy packing sequence has pairwise distinct entries. -/
theorem IsGreedyPackingSeq.nodup_take {r : ℝ} {G : Set E} {L : List E}
    (hL : IsGreedyPackingSeq r G L) (n : ℕ) : (L.take n).Nodup :=
  (hL.take n).nodup

/-- Every center appearing in a greedy packing sequence in `G` lies in `G`. -/
theorem IsGreedyPackingSeq.setOf_mem_subset {r : ℝ} {G : Set E} {L : List E}
    (hL : IsGreedyPackingSeq r G L) : { x : E | x ∈ L } ⊆ G := by
  intro x hx
  rw [Set.mem_ofPred_eq, List.mem_iff_getElem] at hx
  rcases hx with ⟨i, hi, rfl⟩
  exact (isGreedyPackingSeq_iff.mp hL ⟨i, hi⟩).mem_grid

/-- Every center appearing in a prefix of a greedy packing sequence in `G` lies in `G`. -/
theorem IsGreedyPackingSeq.setOf_mem_take_subset {r : ℝ} {G : Set E} {L : List E}
    (hL : IsGreedyPackingSeq r G L) (n : ℕ) : { x : E | x ∈ L.take n } ⊆ G :=
  (hL.take n).setOf_mem_subset

/-- The set of centers of a greedy packing sequence `L` has cardinality `L.length`. -/
theorem IsGreedyPackingSeq.ncard_setOf_mem {r : ℝ} {G : Set E} {L : List E}
    (hL : IsGreedyPackingSeq r G L) : { x : E | x ∈ L }.ncard = L.length :=
  ncard_setOf_mem_of_nodup hL.nodup

/-- For `n ≤ L.length`, the first `n` centers of a greedy packing sequence have cardinality `n`. -/
theorem IsGreedyPackingSeq.ncard_setOf_mem_take {r : ℝ} {G : Set E} {L : List E}
    (hL : IsGreedyPackingSeq r G L) {n : ℕ} (hn : n ≤ L.length) :
    { x : E | x ∈ L.take n }.ncard = n := by
  rw [(hL.take n).ncard_setOf_mem, List.length_take_of_le hn]

/-- The set of centers of a greedy packing sequence is finite. -/
theorem IsGreedyPackingSeq.finite_setOf_mem {r : ℝ} {G : Set E} {L : List E}
    (hL : IsGreedyPackingSeq r G L) : { x : E | x ∈ L }.Finite := by
  cases L with
  | nil => simp
  | cons _ _ => exact Set.finite_of_ncard_ne_zero (by rw [hL.ncard_setOf_mem]; simp)

/-- The set of centers of any prefix of a greedy packing sequence is finite. -/
theorem IsGreedyPackingSeq.finite_setOf_mem_take {r : ℝ} {G : Set E} {L : List E}
    (hL : IsGreedyPackingSeq r G L) (n : ℕ) : { x : E | x ∈ L.take n }.Finite :=
  (hL.take n).finite_setOf_mem

/-- If the ambient set `G` is a radius-`r` sphere packing, then the centers of any greedy packing
sequence in `G` form a radius-`r` sphere packing. -/
theorem IsGreedyPackingSeq.isSpherePacking_setOf_mem {r : ℝ} {G : Set E}
    (hG : IsSpherePacking r G) {L : List E} (hL : IsGreedyPackingSeq r G L) :
    IsSpherePacking r { x : E | x ∈ L } :=
  hG.mono hL.setOf_mem_subset

/-- If the ambient set `G` is a radius-`r` sphere packing, then the centers of any prefix of a
greedy packing sequence in `G` form a radius-`r` sphere packing. -/
theorem IsGreedyPackingSeq.isSpherePacking_setOf_mem_take {r : ℝ} {G : Set E}
    (hG : IsSpherePacking r G) {L : List E} (hL : IsGreedyPackingSeq r G L) (n : ℕ) :
    IsSpherePacking r { x : E | x ∈ L.take n } :=
  (hL.take n).isSpherePacking_setOf_mem hG

/-- The contact number of a greedy packing sequence inside a radius-`r` packing `G` is bounded
above by `subsetMaxContactNumber G r L.length`. -/
theorem IsGreedyPackingSeq.contactNumber_le_subsetMaxContactNumber {r : ℝ} {G : Set E}
    (hG : IsSpherePacking r G) {L : List E} (hL : IsGreedyPackingSeq r G L) :
    contactNumber r { x : E | x ∈ L } ≤ subsetMaxContactNumber G r L.length :=
  EuclideanGeometry.contactNumber_le_subsetMaxContactNumber hL.setOf_mem_subset
    hL.finite_setOf_mem hL.ncard_setOf_mem (hL.isSpherePacking_setOf_mem hG)

/-- For `n ≤ L.length`, the contact number of the `n`-center prefix of a greedy packing sequence
inside a radius-`r` packing `G` is bounded above by `subsetMaxContactNumber G r n`. -/
theorem IsGreedyPackingSeq.contactNumber_take_le_subsetMaxContactNumber {r : ℝ} {G : Set E}
    (hG : IsSpherePacking r G) {L : List E} (hL : IsGreedyPackingSeq r G L) {n : ℕ}
    (hn : n ≤ L.length) :
    contactNumber r { x : E | x ∈ L.take n } ≤ subsetMaxContactNumber G r n := by
  simpa only [List.length_take_of_le hn] using
    (hL.take n).contactNumber_le_subsetMaxContactNumber hG

/-- Isometric equivalences preserve and reflect greedy packing sequences. -/
theorem isGreedyPackingSeq_map_isometryEquiv_iff (e : E ≃ᵢ E') {r : ℝ} {G : Set E} {L : List E} :
    IsGreedyPackingSeq r (e '' G) (L.map e) ↔ IsGreedyPackingSeq r G L := by
  rw [isGreedyPackingSeq_iff, isGreedyPackingSeq_iff]
  have htake : ∀ i : ℕ, { z : E' | z ∈ (L.map e).take i } = e '' { z : E | z ∈ L.take i } := by
    intro i
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_image, ← List.map_take, List.mem_map]
  constructor
  · intro h ⟨i, hi⟩
    have hi' : i < (L.map e).length := by simpa using hi
    have hstep := h ⟨i, hi'⟩
    have hget : (L.map e)[i]'hi' = e L[i] := by simp
    rw [Fin.getElem_fin, htake i, hget, isGreedyContactStep_image_isometryEquiv_iff] at hstep
    exact hstep
  · intro h ⟨i, hi⟩
    have hiL : i < L.length := by simpa using hi
    have hstep := h ⟨i, hiL⟩
    have hget : (L.map e)[i]'hi = e L[i] := by simp
    rw [Fin.getElem_fin, htake i, hget, isGreedyContactStep_image_isometryEquiv_iff]
    exact hstep

/-- Isometric equivalences map greedy packing sequences to greedy packing sequences. -/
theorem IsGreedyPackingSeq.map_isometryEquiv {r : ℝ} {G : Set E} {L : List E}
    (hL : IsGreedyPackingSeq r G L) (e : E ≃ᵢ E') :
    IsGreedyPackingSeq r (e '' G) (L.map e) :=
  (isGreedyPackingSeq_map_isometryEquiv_iff e).mpr hL

/-- Linear isometric equivalences preserve and reflect greedy packing sequences. -/
theorem isGreedyPackingSeq_map_linearIsometryEquiv_iff {F F' : Type*}
    [SeminormedAddCommGroup F] [NormedSpace ℝ F] [SeminormedAddCommGroup F'] [NormedSpace ℝ F']
    (e : F ≃ₗᵢ[ℝ] F') {r : ℝ} {G : Set F} {L : List F} :
    IsGreedyPackingSeq r (e '' G) (L.map e) ↔ IsGreedyPackingSeq r G L :=
  isGreedyPackingSeq_map_isometryEquiv_iff e.toIsometryEquiv

/-- Linear isometric equivalences map greedy packing sequences to greedy packing sequences. -/
theorem IsGreedyPackingSeq.map_linearIsometryEquiv {F F' : Type*}
    [SeminormedAddCommGroup F] [NormedSpace ℝ F] [SeminormedAddCommGroup F'] [NormedSpace ℝ F']
    {r : ℝ} {G : Set F} {L : List F} (hL : IsGreedyPackingSeq r G L) (e : F ≃ₗᵢ[ℝ] F') :
    IsGreedyPackingSeq r (e '' G) (L.map e) :=
  (isGreedyPackingSeq_map_linearIsometryEquiv_iff e).mpr hL

/-- Positive non-vacuity witness for `IsGreedyPackingSeq` of length `2` on `ℝ`. -/
theorem exists_isGreedyPackingSeq :
    ∃ (G : Set ℝ) (L : List ℝ), L.length = 2 ∧ IsGreedyPackingSeq 1 G L := by
  refine ⟨{0, 2, 5}, [0, 2], rfl, ?_⟩
  have hsplit : ([0, 2] : List ℝ) = [0] ++ [2] := rfl
  rw [hsplit, isGreedyPackingSeq_append_singleton, isGreedyPackingSeq_singleton]
  have hset : { z : ℝ | z ∈ ([0] : List ℝ) } = ({0} : Set ℝ) := by
    ext z
    simp
  rw [hset]
  exact ⟨by simp, isGreedyContactStep_real_two⟩

/-- Negative non-tautology witness for `IsGreedyPackingSeq` on `ℝ`: a duplicate-free sequence of
candidates in `G` that fails the greedy contact-degree condition. -/
theorem exists_not_isGreedyPackingSeq :
    ∃ (G : Set ℝ) (L : List ℝ),
      (∀ x ∈ L, x ∈ G) ∧ L.Nodup ∧ ¬ IsGreedyPackingSeq 1 G L := by
  refine ⟨{0, 2, 5}, [0, 5], ?_, by simp, ?_⟩
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl <;> simp
  · have hsplit : ([0, 5] : List ℝ) = [0] ++ [5] := rfl
    rw [hsplit, isGreedyPackingSeq_append_singleton]
    rintro ⟨_, hstep⟩
    have hset : { z : ℝ | z ∈ ([0] : List ℝ) } = ({0} : Set ℝ) := by
      ext z
      simp
    rw [hset, isGreedyContactStep_iff] at hstep
    have hle := hstep.2.2 2 (by simp) (by norm_num)
    rw [contactDegree_singleton_real_zero_two, contactDegree_singleton_real_zero_five] at hle
    omega

end GreedyPackingSeq

/-! ### Computable list contact-counting bridge -/

section ListContactBridge

/-- Computable local contact-degree counter on a list `l` with respect to a boolean touching
relation `touch`. -/
def listContactDegree {α : Type*} (touch : α → α → Bool) (l : List α) (x : α) : ℕ :=
  l.countP (fun y ↦ touch x y)

theorem listContactDegree_def {α : Type*} (touch : α → α → Bool) (l : List α) (x : α) :
    listContactDegree touch l x = l.countP (fun y ↦ touch x y) :=
  rfl

@[simp, grind =]
theorem listContactDegree_nil {α : Type*} (touch : α → α → Bool) (x : α) :
    listContactDegree touch [] x = 0 :=
  rfl

@[simp, grind =]
theorem listContactDegree_cons {α : Type*} (touch : α → α → Bool) (a : α) (l : List α) (x : α) :
    listContactDegree touch (a :: l) x =
      (if touch x a then 1 else 0) + listContactDegree touch l x := by
  rw [listContactDegree_def, listContactDegree_def, List.countP_cons, Nat.add_comm]

theorem listContactDegree_append {α : Type*} (touch : α → α → Bool) (l₁ l₂ : List α) (x : α) :
    listContactDegree touch (l₁ ++ l₂) x =
      listContactDegree touch l₁ x + listContactDegree touch l₂ x := by
  rw [listContactDegree_def, listContactDegree_def, listContactDegree_def, List.countP_append]

theorem listContactDegree_append_singleton {α : Type*} (touch : α → α → Bool)
    (l : List α) (a x : α) :
    listContactDegree touch (l ++ [a]) x =
      listContactDegree touch l x + if touch x a then 1 else 0 := by
  rw [listContactDegree_append, listContactDegree_cons, listContactDegree_nil, Nat.add_zero]

/-- Computable unordered contact counter on a list `l` with respect to a boolean touching
relation `touch`. -/
def listContactCount {α : Type*} (touch : α → α → Bool) : List α → ℕ
  | [] => 0
  | x :: xs => listContactDegree touch xs x + listContactCount touch xs

theorem listContactCount_def {α : Type*} (touch : α → α → Bool) (l : List α) :
    listContactCount touch l =
      match l with
      | [] => 0
      | x :: xs => listContactDegree touch xs x + listContactCount touch xs := by
  cases l <;> rfl

@[simp, grind =]
theorem listContactCount_nil {α : Type*} (touch : α → α → Bool) :
    listContactCount touch ([] : List α) = 0 :=
  rfl

@[simp, grind =]
theorem listContactCount_cons {α : Type*} (touch : α → α → Bool) (x : α) (xs : List α) :
    listContactCount touch (x :: xs) =
      listContactDegree touch xs x + listContactCount touch xs :=
  rfl

/-- Appending a new element `x` to `l` increases `listContactCount` by `listContactDegree touch l x`
whenever `touch` is symmetric. -/
theorem listContactCount_append_singleton {α : Type*} {touch : α → α → Bool}
    (hsym : ∀ a b, touch a b = touch b a) (l : List α) (x : α) :
    listContactCount touch (l ++ [x]) =
      listContactCount touch l + listContactDegree touch l x := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.cons_append, listContactCount_cons, listContactDegree_append,
      listContactDegree_cons, listContactDegree_nil, ih, hsym a x]
    omega

private theorem contactNumber_insert_of_notMem {E : Type*} [PseudoMetricSpace E]
    {r : ℝ} {S : Set E} (hS : S.Finite) {x : E} (hx : x ∉ S) :
    contactNumber r (insert x S) = contactNumber r S + contactDegree r S x := by
  let B : Set (Sym2 E) := (fun y : E ↦ s(x, y)) '' contactNeighbors r S x
  have hunion : contactPairs r (insert x S) = contactPairs r S ∪ B := by
    ext e
    simp only [mem_contactPairs_iff, Set.mem_union, Set.mem_image, mem_contactNeighbors_iff, B]
    constructor
    · rintro ⟨a, ha, b, hb, hab, hd, rfl⟩
      rcases Set.mem_insert_iff.mp ha with rfl | haS <;>
        rcases Set.mem_insert_iff.mp hb with rfl | hbS
      · exact absurd rfl hab
      · exact Or.inr ⟨b, ⟨hbS, hab.symm, hd⟩, rfl⟩
      · exact Or.inr ⟨a, ⟨haS, hab, by rw [dist_comm, hd]⟩, Sym2.eq_swap⟩
      · exact Or.inl ⟨a, haS, b, hbS, hab, hd, rfl⟩
    · rintro (⟨a, ha, b, hb, hab, hd, rfl⟩ | ⟨y, ⟨hyS, hyx, hd⟩, rfl⟩)
      · exact ⟨a, Set.mem_insert_of_mem x ha, b, Set.mem_insert_of_mem x hb, hab, hd, rfl⟩
      · exact ⟨x, Set.mem_insert x S, y, Set.mem_insert_of_mem x hyS, hyx.symm, hd, rfl⟩
  have hdisj : Disjoint (contactPairs r S) B := by
    rw [Set.disjoint_left]
    rintro _ ⟨a, haS, b, hbS, _, _, rfl⟩ ⟨y, _, heq⟩
    rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact hx haS
    · exact hx hbS
  have hmk_inj : Function.Injective (fun y : E ↦ s(x, y)) := by
    intro y₁ y₂ heq
    rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨rfl, rfl⟩
    · exact h
    · rfl
  have hBfin : B.Finite := (hS.subset (contactNeighbors_subset r S x)).image _
  rw [contactNumber_apply, hunion, Set.ncard_union_eq hdisj (finite_contactPairs hS) hBfin,
    ← contactNumber_apply, Set.ncard_image_of_injective _ hmk_inj, ← contactDegree_def]

private theorem contactDegree_image_setOf_mem_aux {α E : Type*} [PseudoMetricSpace E]
    {r : ℝ} {f : α → E} (hf : Function.Injective f) {touch : α → α → Bool}
    (htouch : ∀ a b, touch a b = true ↔ dist (f a) (f b) = 2 * r)
    {l : List α} (hl : l.Nodup) {x : α}
    (hneq : ∀ a ∈ l, dist (f x) (f a) = 2 * r → f a ≠ f x) :
    contactDegree r (f '' { a : α | a ∈ l }) (f x) = listContactDegree touch l x := by
  have hnb :
      contactNeighbors r (f '' { a : α | a ∈ l }) (f x) =
        f '' { a : α | a ∈ l.filter (fun y ↦ touch x y) } := by
    ext z
    simp only [mem_contactNeighbors_iff, Set.mem_image, Set.mem_ofPred_eq, List.mem_filter]
    constructor
    · rintro ⟨⟨a, ha, rfl⟩, _, hd⟩
      exact ⟨a, ⟨ha, (htouch x a).mpr hd⟩, rfl⟩
    · rintro ⟨a, ⟨ha, ht⟩, rfl⟩
      have hd : dist (f x) (f a) = 2 * r := (htouch x a).mp ht
      exact ⟨⟨a, ha, rfl⟩, hneq a ha hd, hd⟩
  rw [contactDegree_def, hnb, Set.ncard_image_of_injective _ hf,
    ncard_setOf_mem_of_nodup (hl.filter _), ← List.countP_eq_length_filter, ← listContactDegree_def]

/-- Injective-encoding bridge for `contactDegree`: for `r > 0`, an injective map `f : α → E`
into a pseudo-metric space, a boolean touching relation characterizing distance `2 * r`, and a
duplicate-free list `l`, `contactDegree` against `f '' { a | a ∈ l }` equals
`listContactDegree touch l x`. -/
theorem contactDegree_image_setOf_mem_nodup {α E : Type*} [PseudoMetricSpace E]
    {r : ℝ} (hr : 0 < r) {f : α → E} (hf : Function.Injective f) {touch : α → α → Bool}
    (htouch : ∀ a b, touch a b = true ↔ dist (f a) (f b) = 2 * r)
    {l : List α} (hl : l.Nodup) (x : α) :
    contactDegree r (f '' { a : α | a ∈ l }) (f x) = listContactDegree touch l x :=
  contactDegree_image_setOf_mem_aux hf htouch hl fun _ _ hd heq ↦ by
    rw [heq, dist_self] at hd
    linarith

/-- Mapped-list form of `contactDegree_image_setOf_mem_nodup`. -/
theorem contactDegree_setOf_mem_map_nodup {α E : Type*} [PseudoMetricSpace E]
    {r : ℝ} (hr : 0 < r) {f : α → E} (hf : Function.Injective f) {touch : α → α → Bool}
    (htouch : ∀ a b, touch a b = true ↔ dist (f a) (f b) = 2 * r)
    {l : List α} (hl : l.Nodup) (x : α) :
    contactDegree r { z : E | z ∈ l.map f } (f x) = listContactDegree touch l x := by
  have hset : { z : E | z ∈ l.map f } = f '' { a : α | a ∈ l } := by
    ext z
    simp
  rw [hset]
  exact contactDegree_image_setOf_mem_nodup hr hf htouch hl x

/-- Injective-encoding bridge for `contactNumber`: for an injective map `f : α → E` into a
pseudo-metric space, a boolean touching relation characterizing distance `2 * r`, and a
duplicate-free list `l`, `contactNumber r (f '' { a | a ∈ l })` equals
`listContactCount touch l`. -/
theorem contactNumber_image_setOf_mem_nodup {α E : Type*} [PseudoMetricSpace E] {r : ℝ}
    {f : α → E} (hf : Function.Injective f) {touch : α → α → Bool}
    (htouch : ∀ a b, touch a b = true ↔ dist (f a) (f b) = 2 * r)
    {l : List α} (hl : l.Nodup) :
    contactNumber r (f '' { a : α | a ∈ l }) = listContactCount touch l := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rcases List.nodup_cons.mp hl with ⟨hx, hxs⟩
    have hins : f '' { a : α | a ∈ x :: xs } = insert (f x) (f '' { a : α | a ∈ xs }) := by
      ext z
      simp [eq_comm]
    have hnotMem : f x ∉ f '' { a : α | a ∈ xs } := by
      rwa [hf.mem_set_image]
    have hfin : (f '' { a : α | a ∈ xs }).Finite := xs.finite_toSet.image f
    rw [hins, contactNumber_insert_of_notMem hfin hnotMem, ih hxs, listContactCount_cons,
      Nat.add_comm]
    congr 1
    exact contactDegree_image_setOf_mem_aux hf htouch hxs fun a ha _ heq ↦
      hx (hf heq ▸ ha)

/-- Mapped-list form of `contactNumber_image_setOf_mem_nodup`. -/
theorem contactNumber_setOf_mem_map_nodup {α E : Type*} [PseudoMetricSpace E] {r : ℝ}
    {f : α → E} (hf : Function.Injective f) {touch : α → α → Bool}
    (htouch : ∀ a b, touch a b = true ↔ dist (f a) (f b) = 2 * r)
    {l : List α} (hl : l.Nodup) :
    contactNumber r { z : E | z ∈ l.map f } = listContactCount touch l := by
  have hset : { z : E | z ∈ l.map f } = f '' { a : α | a ∈ l } := by
    ext z
    simp
  rw [hset]
  exact contactNumber_image_setOf_mem_nodup hf htouch hl

private theorem nodup_of_forall_getElem_notMem_take {α : Type*} {l : List α}
    (h : ∀ i : Fin l.length, l[i] ∉ l.take i.1) : l.Nodup := by
  rw [List.nodup_iff_injective_getElem]
  intro ⟨i, hi⟩ ⟨j, hj⟩ hij
  dsimp only at hij
  by_contra hne
  rcases Nat.lt_or_gt_of_ne (fun heq : i = j ↦ hne (Fin.ext heq)) with hlt | hlt
  · have hi' : i < (l.take j).length := by simp; omega
    have hmem : (l.take j)[i]'hi' ∈ l.take j := List.getElem_mem hi'
    rw [List.getElem_take, hij] at hmem
    exact h ⟨j, hj⟩ hmem
  · have hj' : j < (l.take i).length := by simp; omega
    have hmem : (l.take i)[j]'hj' ∈ l.take i := List.getElem_mem hj'
    rw [List.getElem_take, ← hij] at hmem
    exact h ⟨i, hi⟩ hmem

/-- Coordinate-to-geometric greedy equivalence: when `f : α → E` is an injective encoding of the
ambient candidate set `G = Set.range f` into a pseudo-metric space `E` and `touch` characterizes
distance `2 * r`, `l.map f` is a greedy packing sequence in `G` at radius `r` if and only if each
entry `l[i]` is fresh and maximizes `listContactDegree touch (l.take i.1)` among all unused
coordinates `q ∉ l.take i.1`. -/
theorem isGreedyPackingSeq_map_iff {α E : Type*} [PseudoMetricSpace E] {r : ℝ} {G : Set E}
    {f : α → E} (hf : Function.Injective f) (hG : Set.range f = G) {touch : α → α → Bool}
    (htouch : ∀ a b, touch a b = true ↔ dist (f a) (f b) = 2 * r) (l : List α) :
    IsGreedyPackingSeq r G (l.map f) ↔
      ∀ i : Fin l.length, l[i] ∉ l.take i.1 ∧
        ∀ q : α, q ∉ l.take i.1 →
          listContactDegree touch (l.take i.1) q ≤
            listContactDegree touch (l.take i.1) l[i] := by
  have htake : ∀ i : ℕ, { z : E | z ∈ (l.map f).take i } = f '' { a : α | a ∈ l.take i } := by
    intro i
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_image, ← List.map_take, List.mem_map]
  constructor
  · intro hL
    have hl_nodup : l.Nodup := (List.nodup_map_iff hf).mp hL.nodup
    intro ⟨i, hi⟩
    have hi' : i < (l.map f).length := by simpa using hi
    have hstep := isGreedyPackingSeq_iff.mp hL ⟨i, hi'⟩
    have hget : (l.map f)[i]'hi' = f l[i] := by simp
    rw [Fin.getElem_fin, htake i, hget] at hstep
    have hnot : l[i] ∉ l.take i := fun hm ↦ hstep.notMem_placed ⟨l[i], hm, rfl⟩
    refine ⟨hnot, fun q hq ↦ ?_⟩
    have hle := hstep.contactDegree_le (y := f q) (hG ▸ ⟨q, rfl⟩) (by rwa [hf.mem_set_image])
    rw [contactDegree_image_setOf_mem_aux (x := q) hf htouch hl_nodup.take
        (fun a ha _ heq ↦ hq (hf heq ▸ ha)),
      contactDegree_image_setOf_mem_aux (x := l[i]) hf htouch hl_nodup.take
        (fun a ha _ heq ↦ hnot (hf heq ▸ ha))] at hle
    exact hle
  · intro h
    have hl_nodup : l.Nodup := nodup_of_forall_getElem_notMem_take fun i ↦ (h i).1
    rw [isGreedyPackingSeq_iff]
    intro ⟨i, hi⟩
    have hiL : i < l.length := by simpa using hi
    have hget : (l.map f)[i]'hi = f l[i] := by simp
    rcases h ⟨i, hiL⟩ with ⟨hnot, hmax⟩
    rw [Fin.getElem_fin, htake i, hget, isGreedyContactStep_iff]
    refine ⟨hG ▸ ⟨l[i], rfl⟩, by rwa [hf.mem_set_image], fun y hyG hyS ↦ ?_⟩
    rcases hG ▸ hyG with ⟨q, rfl⟩
    have hq : q ∉ l.take i := by rwa [hf.mem_set_image] at hyS
    rw [contactDegree_image_setOf_mem_aux (x := q) hf htouch hl_nodup.take
        (fun a ha _ heq ↦ hq (hf heq ▸ ha)),
      contactDegree_image_setOf_mem_aux (x := l[i]) hf htouch hl_nodup.take
        (fun a ha _ heq ↦ hnot (hf heq ▸ ha))]
    exact hmax q hq

end ListContactBridge

end EuclideanGeometry
