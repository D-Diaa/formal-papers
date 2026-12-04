module

public import PaperLib.Combinatorics.Ramsey.ConnectedCycle.CycleSegments

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Step Subpart Multiplicities, Bridge Slices, and Chunk-Segment Assembly

Combinatorial step helpers for `CycleGlue`:

1. **Request-multiplicity and pool-intersection bounds (`ccCard_mod_fiber_le`,
   `ccMult_reqStep_le`, `ccMult_reqPerm_le`, `ccCard_biUnion_inter_pool_le`,
   `ccCard_sdiff_ge_of_inter_le`, `ccCard_commit_inter_pool_le`)**: fiber multiplicities at most `8`
   (rolling step) and `4` (bridge draw), plus committed-segment pool intersection accounting.
2. **Bridge prefix/interior/suffix slices (`ccBrLeft`, `ccBrMid`, `ccBrRight`,
   `ccTupleStart_bridge_eq`, `ccTupleEnd_bridge_eq`, `ccBrLeftMid_disjoint_brRight`)**: endpoint
   invariance and disjointness on `Fin (4 * k - 2) → Finset V`.
3. **Chunk assembly and segment invariants (`ccAssembleChunkFromBridges`, `ccBuildSeg_props`,
   `ccMem_edges_of_image_eq`)**: packages chunk/segment properties and pointwise edge-image
   congruence.

## Main declarations

- `Combinatorics.ccCard_mod_fiber_le`, `Combinatorics.ccMult_reqStep_le`,
  `Combinatorics.ccMult_reqPerm_le`
- `Combinatorics.ccCard_biUnion_inter_pool_le`, `Combinatorics.ccCard_sdiff_ge_of_inter_le`,
  `Combinatorics.ccCard_commit_inter_pool_le`
- `Combinatorics.ccBrLeft`, `Combinatorics.ccBrMid`, `Combinatorics.ccBrRight`,
  `Combinatorics.ccTupleStart_bridge_eq`, `Combinatorics.ccTupleEnd_bridge_eq`,
  `Combinatorics.ccBrLeftMid_disjoint_brRight`
- `Combinatorics.ccAssembleChunkFromBridges`, `Combinatorics.ccBuildSeg_props`,
  `Combinatorics.ccMem_edges_of_image_eq`
-/

@[expose] public section

open Finset

namespace Combinatorics

open TauCeti TauCeti.UniformHypergraph TauCeti.HypergraphComplex

section StepMultiplicities

private lemma eq_of_add_mod_eq_local {k a b c : ℕ} (hb : b < k) (hc : c < k)
    (h : (a + b) % k = (a + c) % k) : b = c := by
  have hk_pos : 0 < k := by omega
  have h1 : (a + b) % k = (a % k + b) % k := by rw [Nat.add_mod, Nat.mod_eq_of_lt hb]
  have h2 : (a + c) % k = (a % k + c) % k := by rw [Nat.add_mod, Nat.mod_eq_of_lt hc]
  have hlt : a % k < k := Nat.mod_lt a hk_pos
  rw [h1, h2] at h
  generalize a % k = r at h hlt
  by_cases hs1 : r + b < k
  · rw [Nat.mod_eq_of_lt hs1] at h
    by_cases hs2 : r + c < k
    · rw [Nat.mod_eq_of_lt hs2] at h
      omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h
      omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h
    by_cases hs2 : r + c < k
    · rw [Nat.mod_eq_of_lt hs2] at h
      omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h
      omega

/-- At most `c` indices in `Fin len` (`len ≤ c * k`) map into a single cluster `i` along a periodic
traversal of an injective `k`-tuple `w`. -/
lemma ccCard_mod_fiber_le {k t a len c : ℕ} (hk : 1 ≤ k) (hlen : len ≤ c * k)
    {w : Fin k → Fin t} (hw_inj : Function.Injective w) (i : Fin t) :
    #((univ : Finset (Fin len)).filter
      (fun idx ↦ w ⟨(a + idx.1) % k, Nat.mod_lt _ hk⟩ = i)) ≤ c := by
  by_cases hi : i ∈ univ.image w
  · rcases mem_image.mp hi with ⟨r₀, _, rfl⟩
    set F := (univ : Finset (Fin len)).filter
      (fun idx ↦ w ⟨(a + idx.1) % k, Nat.mod_lt _ hk⟩ = w r₀)
    have hinj_div : Set.InjOn (fun idx : Fin len ↦ idx.1 / k) (F : Set (Fin len)) := by
      intro x₁ hx₁ x₂ hx₂ hq
      dsimp only at hq
      have hm1 : (a + x₁.1) % k = r₀.1 := congrArg Fin.val (hw_inj (mem_filter.mp hx₁).2)
      have hm2 : (a + x₂.1) % k = r₀.1 := congrArg Fin.val (hw_inj (mem_filter.mp hx₂).2)
      have hd1 := (Nat.div_add_mod x₁.1 k).symm
      have hd2 := (Nat.div_add_mod x₂.1 k).symm
      have hr1 : x₁.1 % k < k := Nat.mod_lt x₁.1 hk
      have hr2 : x₂.1 % k < k := Nat.mod_lt x₂.1 hk
      have heq_mod : (a + x₁.1 % k) % k = (a + x₂.1 % k) % k := by
        have e1 : a + x₁.1 = (a + x₁.1 % k) + (x₁.1 / k) * k := by
          have hc_mul := mul_comm k (x₁.1 / k)
          omega
        have e2 : a + x₂.1 = (a + x₂.1 % k) + (x₂.1 / k) * k := by
          have hc_mul := mul_comm k (x₂.1 / k)
          omega
        rw [e1, Nat.add_mul_mod_self_right] at hm1
        rw [e2, Nat.add_mul_mod_self_right] at hm2
        exact hm1.trans hm2.symm
      have hrem_eq : x₁.1 % k = x₂.1 % k := eq_of_add_mod_eq_local hr1 hr2 heq_mod
      rw [hq, hrem_eq] at hd1
      exact Fin.ext (hd1.trans hd2.symm)
    have hsub : F.image (fun idx : Fin len ↦ idx.1 / k) ⊆ range c := by
      intro q hq
      rcases mem_image.mp hq with ⟨idx, _, rfl⟩
      have hlt : idx.1 < k * c := by
        have hc_mul := mul_comm c k
        have hi_lt := idx.2
        omega
      exact mem_range.mpr (Nat.div_lt_of_lt_mul hlt)
    calc #F = #(F.image (fun idx : Fin len ↦ idx.1 / k)) := (card_image_of_injOn hinj_div).symm
      _ ≤ #(range c) := card_le_card hsub
      _ = c := card_range c
  · have hemp : (univ : Finset (Fin len)).filter
        (fun idx ↦ w ⟨(a + idx.1) % k, Nat.mod_lt _ hk⟩ = i) = ∅ := by
      refine filter_eq_empty_iff.mpr fun idx _ hEq ↦ ?_
      exact hi (hEq ▸ mem_image_of_mem w (mem_univ _))
    rw [hemp, card_empty]
    exact Nat.zero_le c

private lemma pool_disjoint_of_ne {t P_num : ℕ} {V : Type*}
    {P : Fin t → Finset V} (hP_disj : Pairwise fun i₁ i₂ : Fin t ↦ Disjoint (P i₁) (P i₂))
    {Pool : Fin P_num → Fin t → Finset V}
    (hPool_sub : ∀ (p : Fin P_num) (i : Fin t), Pool p i ⊆ P i)
    (hPool_disj : ∀ i : Fin t, Pairwise fun p₁ p₂ : Fin P_num ↦ Disjoint (Pool p₁ i) (Pool p₂ i))
    {q₁ q₂ : Fin P_num × Fin t} (hne : q₁ ≠ q₂) :
    Disjoint (Pool q₁.1 q₁.2) (Pool q₂.1 q₂.2) := by
  by_cases hi : q₁.2 = q₂.2
  · have hp : q₁.1 ≠ q₂.1 := fun hp_eq ↦ hne (Prod.ext hp_eq hi)
    rw [hi]
    exact hPool_disj q₂.2 hp
  · exact Disjoint.mono (hPool_sub _ _) (hPool_sub _ _) (hP_disj hi)

/-- Bounding `#((univ.biUnion Q) ∩ Pool p i)` from request fiber multiplicity `≤ C`. -/
lemma ccCard_biUnion_inter_pool_le {t P_num A n_step C : ℕ} {V : Type*} [DecidableEq V]
    {P : Fin t → Finset V} (hP_disj : Pairwise fun i₁ i₂ : Fin t ↦ Disjoint (P i₁) (P i₂))
    {Pool : Fin P_num → Fin t → Finset V}
    (hPool_sub : ∀ (p : Fin P_num) (i : Fin t), Pool p i ⊆ P i)
    (hPool_disj : ∀ i : Fin t, Pairwise fun p₁ p₂ : Fin P_num ↦ Disjoint (Pool p₁ i) (Pool p₂ i))
    {req : Fin A → Fin P_num × Fin t} {Q : Fin A → Finset V}
    (hQ_sub : ∀ z : Fin A, Q z ⊆ Pool (req z).1 (req z).2)
    (hQ_card : ∀ z : Fin A, #(Q z) = n_step)
    {p : Fin P_num} {i : Fin t}
    (hmult : #((univ : Finset (Fin A)).filter (fun z ↦ req z = (p, i))) ≤ C) :
    #((univ.biUnion Q) ∩ Pool p i) ≤ C * n_step := by
  let F := (univ : Finset (Fin A)).filter (fun z ↦ req z = (p, i))
  have hsub : (univ.biUnion Q) ∩ Pool p i ⊆ F.biUnion Q := by
    intro v hv
    obtain ⟨hvQ, hvP⟩ := mem_inter.mp hv
    rcases mem_biUnion.mp hvQ with ⟨z, _, hvQz⟩
    by_cases hreq : req z = (p, i)
    · exact mem_biUnion.mpr ⟨z, mem_filter.mpr ⟨mem_univ z, hreq⟩, hvQz⟩
    · have hdisj := pool_disjoint_of_ne hP_disj hPool_sub hPool_disj hreq
      exact (Finset.disjoint_left.mp hdisj (hQ_sub z hvQz) hvP).elim
  calc #((univ.biUnion Q) ∩ Pool p i)
      ≤ #(F.biUnion Q) := card_le_card hsub
    _ ≤ ∑ z ∈ F, #(Q z) := card_biUnion_le
    _ = ∑ _z ∈ F, n_step := sum_congr rfl fun z _ ↦ hQ_card z
    _ = #F * n_step := by rw [sum_const, smul_eq_mul]
    _ ≤ C * n_step := Nat.mul_le_mul_right n_step hmult

/-- Rolling-step subpart request (chunk interior of size `s * k - 2 * (k - 1)` plus bridge of size
`4 * k - 2`) hits any `(pool, cluster)` pair at most `8` times (`s ∈ {3, 4}`). -/
lemma ccMult_reqStep_le {k t P_num s : ℕ} (hk : 3 ≤ k) (hs : s = 3 ∨ s = 4)
    {w₁ w₂ : Fin k → Fin t} (hw₁ : Function.Injective w₁) (hw₂ : Function.Injective w₂)
    (p₁ p₂ : Fin P_num) (q : Fin P_num × Fin t) :
    #((univ : Finset (Fin ((s * k - 2 * (k - 1)) + (4 * k - 2)))).filter (fun z ↦
      (if _h1 : z.1 < s * k - 2 * (k - 1) then
        (p₁, w₁ ⟨((k - 1) + z.1) % k, Nat.mod_lt _ (by omega)⟩)
      else
        (if z.1 - (s * k - 2 * (k - 1)) < 3 * k - 1 then p₁ else p₂,
          ccBridgeCluster hk w₁ w₂ ⟨z.1 - (s * k - 2 * (k - 1)), by omega⟩)) = q)) ≤ 8 := by
  let M_int := s * k - 2 * (k - 1)
  let req : Fin (M_int + (4 * k - 2)) → Fin P_num × Fin t := fun z ↦
    if _h1 : z.1 < M_int then
      (p₁, w₁ ⟨((k - 1) + z.1) % k, Nat.mod_lt _ (by omega)⟩)
    else
      let b : Fin (4 * k - 2) := ⟨z.1 - M_int, by omega⟩
      (if b.1 < 3 * k - 1 then p₁ else p₂, ccBridgeCluster hk w₁ w₂ b)
  change #((univ : Finset (Fin (M_int + (4 * k - 2)))).filter (fun z ↦ req z = q)) ≤ 8
  have hMint_ub : M_int ≤ 4 * k := by
    rcases hs with rfl | rfl
    · omega
    · omega
  let S_all := (univ : Finset (Fin (M_int + (4 * k - 2)))).filter (fun z ↦ req z = q)
  let S₁ := S_all.filter (fun z ↦ z.1 < M_int)
  let S₂ := S_all.filter (fun z ↦ ¬ (z.1 < M_int) ∧ z.1 - M_int < 3 * k - 1)
  let S₃ := S_all.filter (fun z ↦ ¬ (z.1 < M_int) ∧ ¬ (z.1 - M_int < 3 * k - 1))
  have hsub_u : S_all ⊆ S₁ ∪ (S₂ ∪ S₃) := by
    intro z hz
    by_cases h1 : z.1 < M_int
    · exact mem_union_left _ (mem_filter.mpr ⟨hz, h1⟩)
    · by_cases h2 : z.1 - M_int < 3 * k - 1
      · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hz, h1, h2⟩))
      · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hz, h1, h2⟩))
  have h1_le : #S₁ ≤ 4 := by
    let F₁ := (univ : Finset (Fin M_int)).filter
      (fun idx ↦ w₁ ⟨((k - 1) + idx.1) % k, Nat.mod_lt _ (by omega)⟩ = q.2)
    let toF₁ : Fin (M_int + (4 * k - 2)) → Fin M_int := fun z ↦
      if h : z.1 < M_int then ⟨z.1, h⟩
      else ⟨0, by
        rcases hs with rfl | rfl
        · omega
        · omega⟩
    have hinj : Set.InjOn toF₁ (S₁ : Set _) := by
      intro z₁ hz₁ z₂ hz₂ hEq
      have hlt1 : z₁.1 < M_int := (mem_filter.mp hz₁).2
      have hlt2 : z₂.1 < M_int := (mem_filter.mp hz₂).2
      dsimp [toF₁] at hEq
      simp only [hlt1, hlt2, ↓reduceDIte] at hEq
      exact Fin.ext (congrArg (Fin.val : Fin M_int → ℕ) hEq)
    have himg : S₁.image toF₁ ⊆ F₁ := by
      intro idx hidx
      rcases mem_image.mp hidx with ⟨z, hz, rfl⟩
      obtain ⟨hzS, hlt⟩ := mem_filter.mp hz
      have hreq := (mem_filter.mp hzS).2
      dsimp [req, toF₁] at hreq ⊢
      simp only [hlt, ↓reduceDIte] at hreq ⊢
      exact mem_filter.mpr ⟨mem_univ _, congrArg Prod.snd hreq⟩
    calc #S₁ = #(S₁.image toF₁) := (card_image_of_injOn hinj).symm
      _ ≤ #F₁ := card_le_card himg
      _ ≤ 4 := ccCard_mod_fiber_le (by omega) hMint_ub hw₁ q.2
  have h2_le : #S₂ ≤ 3 := by
    let F₂ := (univ : Finset (Fin (3 * k - 1))).filter
      (fun idx ↦ w₁ ⟨(1 + idx.1) % k, Nat.mod_lt _ (by omega)⟩ = q.2)
    let toF₂ : Fin (M_int + (4 * k - 2)) → Fin (3 * k - 1) := fun z ↦
      if h : z.1 - M_int < 3 * k - 1 then ⟨z.1 - M_int, h⟩ else ⟨0, by omega⟩
    have hinj : Set.InjOn toF₂ (S₂ : Set _) := by
      intro z₁ hz₁ z₂ hz₂ hEq
      obtain ⟨_, hn1, hlt1⟩ := mem_filter.mp hz₁
      obtain ⟨_, hn2, hlt2⟩ := mem_filter.mp hz₂
      dsimp [toF₂] at hEq
      simp only [hlt1, hlt2, ↓reduceDIte] at hEq
      have hv := congrArg (Fin.val : Fin (3 * k - 1) → ℕ) hEq
      dsimp only at hv
      exact Fin.ext (by omega)
    have himg : S₂.image toF₂ ⊆ F₂ := by
      intro idx hidx
      rcases mem_image.mp hidx with ⟨z, hz, rfl⟩
      obtain ⟨hzS, hn1, hlt2⟩ := mem_filter.mp hz
      have hreq := (mem_filter.mp hzS).2
      dsimp [req, ccBridgeCluster_apply, toF₂] at hreq ⊢
      simp only [hn1, ↓reduceDIte, hlt2, ↓reduceIte] at hreq ⊢
      have heq2 : w₁ ⟨(z.1 - M_int + 1) % k, Nat.mod_lt _ (by omega)⟩ = q.2 :=
        congrArg Prod.snd hreq
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      have hfin : (⟨(1 + (z.1 - M_int)) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) =
          ⟨(z.1 - M_int + 1) % k, Nat.mod_lt _ (by omega)⟩ :=
        Fin.ext (by rw [Nat.add_comm])
      rwa [hfin]
    calc #S₂ = #(S₂.image toF₂) := (card_image_of_injOn hinj).symm
      _ ≤ #F₂ := card_le_card himg
      _ ≤ 3 := ccCard_mod_fiber_le (by omega) (by omega : 3 * k - 1 ≤ 3 * k) hw₁ q.2
  have h3_le : #S₃ ≤ 1 := by
    let F₃ := (univ : Finset (Fin (k - 1))).filter
      (fun idx ↦ w₂ ⟨(0 + idx.1) % k, Nat.mod_lt _ (by omega)⟩ = q.2)
    let toF₃ : Fin (M_int + (4 * k - 2)) → Fin (k - 1) := fun z ↦
      if h : z.1 - M_int - (3 * k - 1) < k - 1 then ⟨z.1 - M_int - (3 * k - 1), h⟩
      else ⟨0, by omega⟩
    have hinj : Set.InjOn toF₃ (S₃ : Set _) := by
      intro z₁ hz₁ z₂ hz₂ hEq
      obtain ⟨_, hn1, hn2⟩ := mem_filter.mp hz₁
      obtain ⟨_, hm1, hm2⟩ := mem_filter.mp hz₂
      have hb1 : z₁.1 - M_int - (3 * k - 1) < k - 1 := by
        have _ := z₁.2
        omega
      have hb2 : z₂.1 - M_int - (3 * k - 1) < k - 1 := by
        have _ := z₂.2
        omega
      dsimp [toF₃] at hEq
      simp only [hb1, hb2, ↓reduceDIte] at hEq
      have hv := congrArg (Fin.val : Fin (k - 1) → ℕ) hEq
      dsimp only at hv
      exact Fin.ext (by omega)
    have himg : S₃.image toF₃ ⊆ F₃ := by
      intro idx hidx
      rcases mem_image.mp hidx with ⟨z, hz, rfl⟩
      obtain ⟨hzS, hn1, hn2⟩ := mem_filter.mp hz
      have hb : z.1 - M_int - (3 * k - 1) < k - 1 := by
        have _ := z.2
        omega
      have hreq := (mem_filter.mp hzS).2
      dsimp [req, ccBridgeCluster_apply, toF₃] at hreq ⊢
      simp only [hn1, ↓reduceDIte, hn2, ↓reduceIte, hb] at hreq ⊢
      have heq2 := congrArg Prod.snd hreq
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      have hmod : (0 + (z.1 - M_int - (3 * k - 1))) % k = z.1 - M_int - (3 * k - 1) := by
        rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
      have hfin : (⟨(0 + (z.1 - M_int - (3 * k - 1))) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) =
          ⟨z.1 - M_int - (3 * k - 1), by omega⟩ := Fin.ext hmod
      rwa [hfin]
    calc #S₃ = #(S₃.image toF₃) := (card_image_of_injOn hinj).symm
      _ ≤ #F₃ := card_le_card himg
      _ ≤ 1 := ccCard_mod_fiber_le (by omega) (by omega : k - 1 ≤ 1 * k) hw₂ q.2
  calc #S_all ≤ #(S₁ ∪ (S₂ ∪ S₃)) := card_le_card hsub_u
    _ ≤ #S₁ + #(S₂ ∪ S₃) := card_union_le _ _
    _ ≤ #S₁ + (#S₂ + #S₃) := Nat.add_le_add_left (card_union_le _ _) _
    _ ≤ 4 + (3 + 1) := by omega
    _ = 8 := rfl

/-- Bridge subpart request (`Fin (4 * k - 2)`) hits any `(pool, cluster)` pair at most `4` times. -/
lemma ccMult_reqPerm_le {k t P_num : ℕ} (hk : 3 ≤ k)
    {w₀ wL : Fin k → Fin t} (hw₀ : Function.Injective w₀) (hwL : Function.Injective wL)
    (p₀ pL : Fin P_num) (q : Fin P_num × Fin t) :
    #((univ : Finset (Fin (4 * k - 2))).filter (fun z ↦
      (if z.1 < 3 * k - 1 then
        (pL, ccBridgeCluster hk wL w₀ z)
      else
        (p₀, ccBridgeCluster hk wL w₀ z)) = q)) ≤ 4 := by
  let req : Fin (4 * k - 2) → Fin P_num × Fin t := fun z ↦
    if z.1 < 3 * k - 1 then
      (pL, ccBridgeCluster hk wL w₀ z)
    else
      (p₀, ccBridgeCluster hk wL w₀ z)
  change #((univ : Finset (Fin (4 * k - 2))).filter (fun z ↦ req z = q)) ≤ 4
  let S_all := (univ : Finset (Fin (4 * k - 2))).filter (fun z ↦ req z = q)
  let S₁ := S_all.filter (fun z ↦ z.1 < 3 * k - 1)
  let S₂ := S_all.filter (fun z ↦ ¬ (z.1 < 3 * k - 1))
  have hsub_u : S_all ⊆ S₁ ∪ S₂ := fun z hz ↦ by
    by_cases h : z.1 < 3 * k - 1
    · exact mem_union_left _ (mem_filter.mpr ⟨hz, h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hz, h⟩)
  have h1_le : #S₁ ≤ 3 := by
    let F₁ := (univ : Finset (Fin (3 * k - 1))).filter
      (fun idx ↦ wL ⟨(1 + idx.1) % k, Nat.mod_lt _ (by omega)⟩ = q.2)
    let toF₁ : Fin (4 * k - 2) → Fin (3 * k - 1) := fun z ↦
      if h : z.1 < 3 * k - 1 then ⟨z.1, h⟩ else ⟨0, by omega⟩
    have hinj : Set.InjOn toF₁ (S₁ : Set _) := by
      intro z₁ hz₁ z₂ hz₂ hEq
      have hlt1 := (mem_filter.mp hz₁).2
      have hlt2 := (mem_filter.mp hz₂).2
      dsimp [toF₁] at hEq
      simp only [hlt1, hlt2, ↓reduceDIte] at hEq
      exact Fin.ext (congrArg (Fin.val : Fin (3 * k - 1) → ℕ) hEq)
    have himg : S₁.image toF₁ ⊆ F₁ := by
      intro idx hidx
      rcases mem_image.mp hidx with ⟨z, hz, rfl⟩
      obtain ⟨hzS, hlt⟩ := mem_filter.mp hz
      have hreq := (mem_filter.mp hzS).2
      dsimp [req, ccBridgeCluster_apply, toF₁] at hreq ⊢
      simp only [hlt, ↓reduceIte, ↓reduceDIte] at hreq ⊢
      have heq2 : wL ⟨(z.1 + 1) % k, Nat.mod_lt _ (by omega)⟩ = q.2 :=
        congrArg Prod.snd hreq
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      have hfin : (⟨(1 + z.1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) =
          ⟨(z.1 + 1) % k, Nat.mod_lt _ (by omega)⟩ :=
        Fin.ext (by rw [Nat.add_comm])
      rwa [hfin]
    calc #S₁ = #(S₁.image toF₁) := (card_image_of_injOn hinj).symm
      _ ≤ #F₁ := card_le_card himg
      _ ≤ 3 := ccCard_mod_fiber_le (by omega) (by omega : 3 * k - 1 ≤ 3 * k) hwL q.2
  have h2_le : #S₂ ≤ 1 := by
    let F₂ := (univ : Finset (Fin (k - 1))).filter
      (fun idx ↦ w₀ ⟨(0 + idx.1) % k, Nat.mod_lt _ (by omega)⟩ = q.2)
    let toF₂ : Fin (4 * k - 2) → Fin (k - 1) := fun z ↦
      if h : z.1 - (3 * k - 1) < k - 1 then ⟨z.1 - (3 * k - 1), h⟩ else ⟨0, by omega⟩
    have hinj : Set.InjOn toF₂ (S₂ : Set _) := by
      intro z₁ hz₁ z₂ hz₂ hEq
      have hn1 := (mem_filter.mp hz₁).2
      have hn2 := (mem_filter.mp hz₂).2
      have hb1 : z₁.1 - (3 * k - 1) < k - 1 := by
        have _ := z₁.2
        omega
      have hb2 : z₂.1 - (3 * k - 1) < k - 1 := by
        have _ := z₂.2
        omega
      dsimp [toF₂] at hEq
      simp only [hb1, hb2, ↓reduceDIte] at hEq
      have hv := congrArg (Fin.val : Fin (k - 1) → ℕ) hEq
      dsimp only at hv
      exact Fin.ext (by omega)
    have himg : S₂.image toF₂ ⊆ F₂ := by
      intro idx hidx
      rcases mem_image.mp hidx with ⟨z, hz, rfl⟩
      obtain ⟨hzS, hn1⟩ := mem_filter.mp hz
      have hb : z.1 - (3 * k - 1) < k - 1 := by
        have _ := z.2
        omega
      have hreq := (mem_filter.mp hzS).2
      dsimp [req, ccBridgeCluster_apply, toF₂] at hreq ⊢
      simp only [hn1, ↓reduceIte, hb, ↓reduceDIte] at hreq ⊢
      have heq2 := congrArg Prod.snd hreq
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      have hmod : (0 + (z.1 - (3 * k - 1))) % k = z.1 - (3 * k - 1) := by
        rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
      have hfin : (⟨(0 + (z.1 - (3 * k - 1))) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) =
          ⟨z.1 - (3 * k - 1), by omega⟩ := Fin.ext hmod
      rwa [hfin]
    calc #S₂ = #(S₂.image toF₂) := (card_image_of_injOn hinj).symm
      _ ≤ #F₂ := card_le_card himg
      _ ≤ 1 := ccCard_mod_fiber_le (by omega) (by omega : k - 1 ≤ 1 * k) hw₀ q.2
  calc #S_all ≤ #(S₁ ∪ S₂) := card_le_card hsub_u
    _ ≤ #S₁ + #S₂ := card_union_le _ _
    _ ≤ 3 + 1 := by omega
    _ = 4 := rfl

/-- Lower bound on `#(S \ U)` from `A + B ≤ #S` and `#(U ∩ S) ≤ A`. -/
lemma ccCard_sdiff_ge_of_inter_le {V : Type*} [DecidableEq V]
    {S U : Finset V} {A B : ℕ} (hAB : A + B ≤ #S) (hinter : #(U ∩ S) ≤ A) :
    B ≤ #(S \ U) := by
  have h1 := card_sdiff_add_card_inter S U
  rw [inter_comm] at h1
  omega

/-- Bounds `#((Commit ∪ im v_ch) ∩ Pool p i)` across committed segments `0 .. m - 1` and active
chunk `m` by `∑ u' ∈ univ.filter (poolOf · = p), (s_step u' + 2)`. -/
lemma ccCard_commit_inter_pool_le {k t K P_num : ℕ}
    {V : Type*} [DecidableEq V]
    {P : Fin t → Finset V} (hP_disj : Pairwise fun i₁ i₂ : Fin t ↦ Disjoint (P i₁) (P i₂))
    {Pool : Fin P_num → Fin t → Finset V}
    (hPool_sub : ∀ (p : Fin P_num) (i : Fin t), Pool p i ⊆ P i)
    (hPool_disj : ∀ i : Fin t, Pairwise fun p₁ p₂ : Fin P_num ↦ Disjoint (Pool p₁ i) (Pool p₂ i))
    {s_step : Fin K → ℕ} {poolOf : Fin K → Fin P_num}
    {m : ℕ} (hm : m < K)
    (seg : ∀ j (_hj : j < m), Fin ((s_step ⟨j, by omega⟩ + 2) * k) → V)
    (hseg_pool : ∀ j (hj : j < m),
      univ.image (seg j hj) ⊆ univ.biUnion (Pool (poolOf ⟨j, by omega⟩)))
    (hseg_cl : ∀ j (hj : j < m) (i : Fin t),
      #(univ.image (seg j hj) ∩ P i) ≤ s_step ⟨j, by omega⟩ + 2)
    {v_ch : Fin (s_step ⟨m, hm⟩ * k) → V}
    (hv_pool : univ.image v_ch ⊆ univ.biUnion (Pool (poolOf ⟨m, hm⟩)))
    (hv_cl : ∀ i : Fin t, #(univ.image v_ch ∩ P i) ≤ s_step ⟨m, hm⟩)
    (p : Fin P_num) (i : Fin t) :
    #((((range m).attach.biUnion
      (fun x ↦ univ.image (seg x.1 (mem_range.mp x.2)))) ∪ univ.image v_ch) ∩ Pool p i) ≤
      ∑ u' ∈ univ.filter (fun u' : Fin K ↦ poolOf u' = p), (s_step u' + 2) := by
  let Commit := (range m).attach.biUnion
    (fun x ↦ univ.image (seg x.1 (mem_range.mp x.2)))
  change #((Commit ∪ univ.image v_ch) ∩ Pool p i) ≤
    ∑ u' ∈ univ.filter (fun u' : Fin K ↦ poolOf u' = p), (s_step u' + 2)
  have hpiece_seg : ∀ (x : {j // j ∈ range m}),
      #(univ.image (seg x.1 (mem_range.mp x.2)) ∩ Pool p i) ≤
        if poolOf ⟨x.1, (mem_range.mp x.2).trans hm⟩ = p then
          s_step ⟨x.1, (mem_range.mp x.2).trans hm⟩ + 2
        else 0 := by
    intro x
    let u_x : Fin K := ⟨x.1, (mem_range.mp x.2).trans hm⟩
    by_cases hp : poolOf u_x = p
    · simp only [u_x, hp, ↓reduceIte]
      exact (card_le_card (inter_subset_inter_left (hPool_sub p i))).trans
        (hseg_cl x.1 (mem_range.mp x.2) i)
    · simp only [u_x, hp, ↓reduceIte]
      have hemp : univ.image (seg x.1 (mem_range.mp x.2)) ∩ Pool p i = ∅ := by
        refine eq_empty_iff_forall_notMem.mpr fun v hv ↦ ?_
        obtain ⟨hvS, hvP⟩ := mem_inter.mp hv
        rcases mem_biUnion.mp (hseg_pool x.1 (mem_range.mp x.2) hvS) with ⟨i₂, _, hvP₂⟩
        have hne : (poolOf u_x, i₂) ≠ (p, i) := fun hEq ↦ hp (congrArg Prod.fst hEq)
        exact Finset.disjoint_left.mp (pool_disjoint_of_ne hP_disj hPool_sub hPool_disj hne)
          hvP₂ hvP
      rw [hemp, card_empty]
  have hpiece_ch : #(univ.image v_ch ∩ Pool p i) ≤
      if poolOf ⟨m, hm⟩ = p then s_step ⟨m, hm⟩ + 2 else 0 := by
    by_cases hp : poolOf ⟨m, hm⟩ = p
    · simp only [hp, ↓reduceIte]
      exact (card_le_card (inter_subset_inter_left (hPool_sub p i))).trans
        ((hv_cl i).trans (Nat.le_add_right _ 2))
    · simp only [hp, ↓reduceIte]
      have hemp : univ.image v_ch ∩ Pool p i = ∅ := by
        refine eq_empty_iff_forall_notMem.mpr fun v hv ↦ ?_
        obtain ⟨hvS, hvP⟩ := mem_inter.mp hv
        rcases mem_biUnion.mp (hv_pool hvS) with ⟨i₂, _, hvP₂⟩
        have hne : (poolOf ⟨m, hm⟩, i₂) ≠ (p, i) := fun hEq ↦ hp (congrArg Prod.fst hEq)
        exact Finset.disjoint_left.mp (pool_disjoint_of_ne hP_disj hPool_sub hPool_disj hne)
          hvP₂ hvP
      rw [hemp, card_empty]
  let wt : Fin K → ℕ := fun u' ↦ if poolOf u' = p then s_step u' + 2 else 0
  let emb : {j // j ∈ range m} ↪ Fin K :=
    ⟨fun x ↦ ⟨x.1, (mem_range.mp x.2).trans hm⟩,
      fun x₁ x₂ hEq ↦ Subtype.ext (congrArg Fin.val hEq)⟩
  have hnot_mem : (⟨m, hm⟩ : Fin K) ∉ (range m).attach.map emb := by
    intro hmem
    rcases mem_map.mp hmem with ⟨x, _, hEq⟩
    have hv : x.1 = m := congrArg (Fin.val : Fin K → ℕ) hEq
    have hx := mem_range.mp x.2
    omega
  have hCommit_le : #(Commit ∩ Pool p i) ≤ ∑ x ∈ (range m).attach, wt (emb x) := by
    rw [biUnion_inter]
    exact card_biUnion_le.trans (sum_le_sum fun x _ ↦ hpiece_seg x)
  calc #((Commit ∪ univ.image v_ch) ∩ Pool p i)
      = #((Commit ∩ Pool p i) ∪ (univ.image v_ch ∩ Pool p i)) := by rw [union_inter_distrib_right]
    _ ≤ #(Commit ∩ Pool p i) + #(univ.image v_ch ∩ Pool p i) := card_union_le _ _
    _ ≤ (∑ x ∈ (range m).attach, wt (emb x)) + wt ⟨m, hm⟩ := Nat.add_le_add hCommit_le hpiece_ch
    _ = (∑ u' ∈ (range m).attach.map emb, wt u') + wt ⟨m, hm⟩ := by rw [sum_map]
    _ = ∑ u' ∈ insert ⟨m, hm⟩ ((range m).attach.map emb), wt u' := by
        rw [sum_insert hnot_mem, add_comm]
    _ ≤ ∑ u' : Fin K, wt u' := sum_le_sum_of_subset (subset_univ _)
    _ = ∑ u' ∈ univ.filter (fun u' : Fin K ↦ poolOf u' = p), (s_step u' + 2) := by
        dsimp [wt]
        rw [← sum_filter]

end StepMultiplicities

section BridgeSlices

/-- Left `(k - 1)`-prefix of a bridge part family `Q : Fin (4 * k - 2) → Finset V`. -/
def ccBrLeft {k : ℕ} (_hk : 3 ≤ k) {V : Type*}
    (Q : Fin (4 * k - 2) → Finset V) (r : Fin (k - 1)) : Finset V :=
  Q ⟨r.1, by
    have _ := r.2
    omega⟩

/-- Pointwise formula for `ccBrLeft hk Q r`. -/
@[grind =] lemma ccBrLeft_apply {k : ℕ} (hk : 3 ≤ k) {V : Type*}
    (Q : Fin (4 * k - 2) → Finset V) (r : Fin (k - 1)) :
    ccBrLeft hk Q r = Q ⟨r.1, by
      have _ := r.2
      omega⟩ :=
  rfl

/-- Middle `2 * k`-interior of a bridge part family `Q : Fin (4 * k - 2) → Finset V`. -/
def ccBrMid {k : ℕ} (_hk : 3 ≤ k) {V : Type*}
    (Q : Fin (4 * k - 2) → Finset V) (b : Fin ((4 * k - 2) - 2 * (k - 1))) : Finset V :=
  Q ⟨(k - 1) + b.1, by
    have _ := b.2
    omega⟩

/-- Pointwise formula for `ccBrMid hk Q b`. -/
@[simp, grind =] lemma ccBrMid_apply {k : ℕ} (hk : 3 ≤ k) {V : Type*}
    (Q : Fin (4 * k - 2) → Finset V) (b : Fin ((4 * k - 2) - 2 * (k - 1))) :
    ccBrMid hk Q b = Q ⟨(k - 1) + b.1, by
      have _ := b.2
      omega⟩ :=
  rfl

/-- Right `(k - 1)`-suffix of a bridge part family `Q : Fin (4 * k - 2) → Finset V`. -/
def ccBrRight {k : ℕ} (_hk : 3 ≤ k) {V : Type*}
    (Q : Fin (4 * k - 2) → Finset V) (r : Fin (k - 1)) : Finset V :=
  Q ⟨(4 * k - 2) - (k - 1) + r.1, by
    have _ := r.2
    omega⟩

/-- Pointwise formula for `ccBrRight hk Q r`. -/
@[grind =] lemma ccBrRight_apply {k : ℕ} (hk : 3 ≤ k) {V : Type*}
    (Q : Fin (4 * k - 2) → Finset V) (r : Fin (k - 1)) :
    ccBrRight hk Q r = Q ⟨(4 * k - 2) - (k - 1) + r.1, by
      have _ := r.2
      omega⟩ :=
  rfl

private lemma ccAssembleParts_bridge_eq {k : ℕ} (hk : 3 ≤ k) {V : Type*}
    (Q : Fin (4 * k - 2) → Finset V) :
    ccAssembleParts hk (by omega : 3 * k ≤ 4 * k - 2)
      (ccBrLeft hk Q) (ccBrMid hk Q) (ccBrRight hk Q) = Q := by
  funext z
  dsimp [ccAssembleParts_apply, ccBrLeft, ccBrMid, ccBrRight]
  split_ifs with h1 h2
  · rfl
  · congr 1
    apply Fin.ext
    dsimp only
    omega
  · congr 1
    apply Fin.ext
    dsimp only
    omega

/-- `ccTupleStart` on a bridge `Q : Fin (4 * k - 2) → Finset V` equals `ccSupportedTuples J` on
`ccBrLeft hk Q`. -/
lemma ccTupleStart_bridge_eq {k : ℕ} (hk : 3 ≤ k) {V : Type*} [DecidableEq V]
    (J : HypergraphComplex k V) {Q : Fin (4 * k - 2) → Finset V}
    (hdisj : Pairwise fun z₁ z₂ ↦ Disjoint (Q z₁) (Q z₂)) :
    ccTupleStart (by omega : k - 1 ≤ 4 * k - 2) (subpartComplex J Q) Q =
      ccSupportedTuples J (ccBrLeft hk Q) := by
  have heq := ccAssembleParts_bridge_eq hk Q
  have hdisj' : Pairwise fun z₁ z₂ ↦
      Disjoint (ccAssembleParts hk (by omega : 3 * k ≤ 4 * k - 2)
        (ccBrLeft hk Q) (ccBrMid hk Q) (ccBrRight hk Q) z₁)
      (ccAssembleParts hk (by omega : 3 * k ≤ 4 * k - 2)
        (ccBrLeft hk Q) (ccBrMid hk Q) (ccBrRight hk Q) z₂) := by
    rw [heq]
    exact hdisj
  have hst := ccTupleStart_subpart_assemble hk (by omega : 3 * k ≤ 4 * k - 2) J hdisj'
  rwa [heq] at hst

/-- `ccTupleEnd` on a bridge `Q : Fin (4 * k - 2) → Finset V` equals `ccSupportedTuples J` on
`ccBrRight hk Q`. -/
lemma ccTupleEnd_bridge_eq {k : ℕ} (hk : 3 ≤ k) {V : Type*} [DecidableEq V]
    (J : HypergraphComplex k V) {Q : Fin (4 * k - 2) → Finset V}
    (hdisj : Pairwise fun z₁ z₂ ↦ Disjoint (Q z₁) (Q z₂)) :
    ccTupleEnd (by omega : k - 1 ≤ 4 * k - 2) (subpartComplex J Q) Q =
      ccSupportedTuples J (ccBrRight hk Q) := by
  have heq := ccAssembleParts_bridge_eq hk Q
  have hdisj' : Pairwise fun z₁ z₂ ↦
      Disjoint (ccAssembleParts hk (by omega : 3 * k ≤ 4 * k - 2)
        (ccBrLeft hk Q) (ccBrMid hk Q) (ccBrRight hk Q) z₁)
      (ccAssembleParts hk (by omega : 3 * k ≤ 4 * k - 2)
        (ccBrLeft hk Q) (ccBrMid hk Q) (ccBrRight hk Q) z₂) := by
    rw [heq]
    exact hdisj
  have hen := ccTupleEnd_subpart_assemble hk (by omega : 3 * k ≤ 4 * k - 2) J hdisj'
  rwa [heq] at hen

/-- `ccBrLeft ∪ ccBrMid` is disjoint from `ccBrRight` whenever `Q` has pairwise disjoint parts. -/
lemma ccBrLeftMid_disjoint_brRight {k : ℕ} (hk : 3 ≤ k) {V : Type*} [DecidableEq V]
    {Q : Fin (4 * k - 2) → Finset V}
    (hdisj : Pairwise fun z₁ z₂ ↦ Disjoint (Q z₁) (Q z₂)) :
    Disjoint (univ.biUnion (ccBrLeft hk Q) ∪ univ.biUnion (ccBrMid hk Q))
      (univ.biUnion (ccBrRight hk Q)) := by
  refine Finset.disjoint_left.mpr fun v hvL hvR ↦ ?_
  rcases mem_biUnion.mp hvR with ⟨r₂, _, hvr₂⟩
  rcases mem_union.mp hvL with hv1 | hv2
  · rcases mem_biUnion.mp hv1 with ⟨r₁, _, hvr₁⟩
    have hne : (⟨r₁.1, by
        have _ := r₁.2
        omega⟩ : Fin (4 * k - 2)) ≠
        ⟨(4 * k - 2) - (k - 1) + r₂.1, by
          have _ := r₂.2
          omega⟩ := by
      intro hEq
      have hv := congrArg (Fin.val : Fin (4 * k - 2) → ℕ) hEq
      dsimp only at hv
      have _ := r₁.2
      omega
    exact Finset.disjoint_left.mp (hdisj hne) hvr₁ hvr₂
  · rcases mem_biUnion.mp hv2 with ⟨b, _, hvb⟩
    have hne : (⟨(k - 1) + b.1, by
        have _ := b.2
        omega⟩ : Fin (4 * k - 2)) ≠
        ⟨(4 * k - 2) - (k - 1) + r₂.1, by
          have _ := r₂.2
          omega⟩ := by
      intro hEq
      have hv := congrArg (Fin.val : Fin (4 * k - 2) → ℕ) hEq
      dsimp only at hv
      have _ := b.2
      omega
    exact Finset.disjoint_left.mp (hdisj hne) hvb hvr₂

end BridgeSlices

section ChunkAndSegmentAssembly

/-- Assembles the `s * k`-part chunk family from `ccBrRight hk Q_L`, `Mid`, and `ccBrLeft hk Q_R`
and verifies pairwise disjointness, `ccChunkCluster` pool membership, and union containment. -/
lemma ccAssembleChunkFromBridges {k t P_num s n_step : ℕ} (hk : 3 ≤ k) (hs3 : 3 ≤ s)
    {V : Type*} [DecidableEq V]
    {Pool : Fin P_num → Fin t → Finset V} {p p_prev p_next : Fin P_num}
    {w w_prev w_next : Fin k → Fin t}
    {Q_L Q_R : Fin (4 * k - 2) → Finset V}
    {Mid : Fin (s * k - 2 * (k - 1)) → Finset V}
    (hQL_disj : Pairwise fun z₁ z₂ ↦ Disjoint (Q_L z₁) (Q_L z₂))
    (hMid_disj : Pairwise fun b₁ b₂ ↦ Disjoint (Mid b₁) (Mid b₂))
    (hQR_disj : Pairwise fun z₁ z₂ ↦ Disjoint (Q_R z₁) (Q_R z₂))
    (hXM_disj : Disjoint (univ.biUnion (ccBrRight hk Q_L)) (univ.biUnion Mid))
    (hXY_disj : Disjoint (univ.biUnion (ccBrRight hk Q_L)) (univ.biUnion (ccBrLeft hk Q_R)))
    (hMY_disj : Disjoint (univ.biUnion Mid) (univ.biUnion (ccBrLeft hk Q_R)))
    (hQL_card : ∀ z, #(Q_L z) = n_step)
    (hMid_card : ∀ b, #(Mid b) = n_step)
    (hQR_card : ∀ z, #(Q_R z) = n_step)
    (hQL_sub : ∀ z : Fin (4 * k - 2),
      Q_L z ⊆ Pool (if z.1 < 3 * k - 1 then p_prev else p) (ccBridgeCluster hk w_prev w z))
    (hMid_sub : ∀ b : Fin (s * k - 2 * (k - 1)),
      Mid b ⊆ Pool p (w ⟨((k - 1) + b.1) % k, Nat.mod_lt _ (by omega)⟩))
    (hQR_sub : ∀ z : Fin (4 * k - 2),
      Q_R z ⊆ Pool (if z.1 < 3 * k - 1 then p else p_next) (ccBridgeCluster hk w w_next z)) :
    let hM : 3 * k ≤ s * k := Nat.mul_le_mul_right k hs3
    let Q := ccAssembleParts hk hM (ccBrRight hk Q_L) Mid (ccBrLeft hk Q_R)
    Pairwise (fun z₁ z₂ ↦ Disjoint (Q z₁) (Q z₂)) ∧
      (∀ z : Fin (s * k), Q z ⊆ Pool p (ccChunkCluster hk w (s * k) z)) ∧
      (∀ z : Fin (s * k), #(Q z) = n_step) ∧
      (∀ z : Fin (s * k), z.1 < s * k - (k - 1) →
        Q z ⊆ univ.biUnion (ccBrRight hk Q_L) ∪ univ.biUnion Mid) ∧
      univ.biUnion Q ⊆ univ.biUnion (ccBrRight hk Q_L) ∪
        (univ.biUnion Mid ∪ univ.biUnion (ccBrLeft hk Q_R)) := by
  dsimp only
  set hM : 3 * k ≤ s * k := Nat.mul_le_mul_right k hs3
  set Q := ccAssembleParts hk hM (ccBrRight hk Q_L) Mid (ccBrLeft hk Q_R)
  let X := ccBrRight hk Q_L
  let Y := ccBrLeft hk Q_R
  have hX_disj : Pairwise fun r₁ r₂ ↦ Disjoint (X r₁) (X r₂) :=
    fun _ _ hne ↦ hQL_disj fun hEq ↦ hne (Fin.ext (by
      have hv := congrArg (Fin.val : Fin (4 * k - 2) → ℕ) hEq
      dsimp only at hv
      omega))
  have hY_disj : Pairwise fun r₁ r₂ ↦ Disjoint (Y r₁) (Y r₂) :=
    fun _ _ hne ↦ hQR_disj fun hEq ↦ hne (Fin.ext
      (congrArg (Fin.val : Fin (4 * k - 2) → ℕ) hEq))
  have hX_sub : ∀ r : Fin (k - 1), X r ⊆ Pool p (w ⟨r.1, by
      have _ := r.2
      omega⟩) := by
    intro r₀
    have hs := hQL_sub ⟨(4 * k - 2) - (k - 1) + r₀.1, by
      have _ := r₀.2
      omega⟩
    dsimp [ccBridgeCluster_apply] at hs
    have hn : ¬ ((4 * k - 2) - (k - 1) + r₀.1 < 3 * k - 1) := by omega
    simp only [hn, ↓reduceIte] at hs
    have hidx : (⟨(4 * k - 2) - (k - 1) + r₀.1 - (3 * k - 1), by
        have _ := r₀.2
        omega⟩ : Fin k) = ⟨r₀.1, by
          have _ := r₀.2
          omega⟩ := Fin.ext (by
      dsimp only
      omega)
    rwa [hidx] at hs
  have hY_sub : ∀ r : Fin (k - 1), Y r ⊆ Pool p (w ⟨r.1 + 1, by
      have _ := r.2
      omega⟩) := by
    intro r₀
    have hs := hQR_sub ⟨r₀.1, by
      have _ := r₀.2
      omega⟩
    have hlt : r₀.1 < 3 * k - 1 := by
      have _ := r₀.2
      omega
    dsimp [ccBridgeCluster_apply] at hs
    simp only [hlt, ↓reduceIte] at hs
    have hmod : (r₀.1 + 1) % k = r₀.1 + 1 := Nat.mod_eq_of_lt (by
      have _ := r₀.2
      omega)
    have hidx : (⟨(r₀.1 + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) =
        ⟨r₀.1 + 1, by
          have _ := r₀.2
          omega⟩ := Fin.ext hmod
    rwa [hidx] at hs
  refine ⟨fun z₁ z₂ hne ↦ ?_, fun z ↦ ?_, fun z ↦ ?_, fun z hz_lt ↦ ?_, fun v hv ↦ ?_⟩
  · dsimp [Q, ccAssembleParts_apply]
    split_ifs with h1a h2a h1b h2b h2b2
    · exact hX_disj fun hEq ↦ hne (Fin.ext (congrArg (Fin.val : Fin (k - 1) → ℕ) hEq))
    · exact Disjoint.mono (subset_biUnion_of_mem X (mem_univ _))
        (subset_biUnion_of_mem Y (mem_univ _)) hXY_disj
    · exact Disjoint.mono (subset_biUnion_of_mem X (mem_univ _))
        (subset_biUnion_of_mem Mid (mem_univ _)) hXM_disj
    · exact (Disjoint.mono (subset_biUnion_of_mem X (mem_univ _))
        (subset_biUnion_of_mem Y (mem_univ _)) hXY_disj).symm
    · refine hY_disj fun hEq ↦ hne ?_
      have hv := congrArg (Fin.val : Fin (k - 1) → ℕ) hEq
      dsimp only at hv
      exact Fin.ext (by omega)
    · exact (Disjoint.mono (subset_biUnion_of_mem Mid (mem_univ _))
        (subset_biUnion_of_mem Y (mem_univ _)) hMY_disj).symm
    · exact (Disjoint.mono (subset_biUnion_of_mem X (mem_univ _))
        (subset_biUnion_of_mem Mid (mem_univ _)) hXM_disj).symm
    · exact Disjoint.mono (subset_biUnion_of_mem Mid (mem_univ _))
        (subset_biUnion_of_mem Y (mem_univ _)) hMY_disj
    · refine hMid_disj fun hEq ↦ hne ?_
      have hv := congrArg (Fin.val : Fin (s * k - 2 * (k - 1)) → ℕ) hEq
      dsimp only at hv
      exact Fin.ext (by omega)
  · dsimp [Q, ccAssembleParts_apply, ccChunkCluster_apply]
    split_ifs with h1 h2
    · have hmod : z.1 % k = z.1 := Nat.mod_eq_of_lt (by omega)
      have hs := hX_sub ⟨z.1, h1⟩
      have hw_eq : (⟨z.1, by omega⟩ : Fin k) = ⟨z.1 % k, Nat.mod_lt _ (by omega)⟩ :=
        Fin.ext hmod.symm
      rwa [hw_eq] at hs
    · have hs := hY_sub ⟨z.1 - (s * k - (k - 1)), by omega⟩
      have hsk : k ≤ s * k := Nat.le_mul_of_pos_left k (by omega)
      have hmul : s * k = k + (s - 1) * k := by
        have h1 : (s - 1 + 1) * k = (s - 1) * k + k := by ring
        have h2 : s - 1 + 1 = s := by omega
        rw [h2] at h1
        omega
      have hz_eq : z.1 = (z.1 - (s * k - (k - 1)) + 1) + (s - 1) * k := by omega
      have hlt_k : z.1 - (s * k - (k - 1)) + 1 < k := by
        have _ := z.2
        omega
      have hmod : z.1 % k = z.1 - (s * k - (k - 1)) + 1 := by
        conv_lhs => rw [hz_eq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt_k]
      have hw_eq : (⟨z.1 - (s * k - (k - 1)) + 1, by omega⟩ : Fin k) =
          ⟨z.1 % k, Nat.mod_lt _ (by omega)⟩ := Fin.ext hmod.symm
      rwa [hw_eq] at hs
    · have hs := hMid_sub ⟨z.1 - (k - 1), by omega⟩
      have heq_add : (k - 1) + (z.1 - (k - 1)) = z.1 := by omega
      have hw_eq : (⟨((k - 1) + (z.1 - (k - 1))) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) =
          ⟨z.1 % k, Nat.mod_lt _ (by omega)⟩ := Fin.ext (by rw [heq_add])
      rwa [hw_eq] at hs
  · dsimp [Q, ccAssembleParts_apply]
    split_ifs
    · exact hQL_card _
    · exact hQR_card _
    · exact hMid_card _
  · dsimp [Q, ccAssembleParts_apply]
    have hn2 : ¬ (s * k - (k - 1) ≤ z.1) := by omega
    simp only [hn2, ↓reduceDIte]
    split_ifs with h1
    · exact (subset_biUnion_of_mem X (mem_univ _)).trans subset_union_left
    · exact (subset_biUnion_of_mem Mid (mem_univ _)).trans subset_union_right
  · rcases mem_biUnion.mp hv with ⟨z, _, hvQ⟩
    dsimp [Q, ccAssembleParts_apply] at hvQ
    split_ifs at hvQ with h1 h2
    · exact mem_union_left _ (mem_biUnion.mpr ⟨_, mem_univ _, hvQ⟩)
    · exact mem_union_right _ (mem_union_right _ (mem_biUnion.mpr ⟨_, mem_univ _, hvQ⟩))
    · exact mem_union_right _ (mem_union_left _ (mem_biUnion.mpr ⟨_, mem_univ _, hvQ⟩))

/-- Packages injectivity, vertex support, pool containment, cluster-intersection bound `s + 2`,
left-prefix identity, and cyclic window hyperedges for `ccBuildSeg hk v_ch v_br`. -/
lemma ccBuildSeg_props {k t P_num s : ℕ} (hk : 3 ≤ k) (hs3 : 3 ≤ s)
    {V : Type*} [DecidableEq V] {G : UniformHypergraph k V}
    {P : Fin t → Finset V} (hP_disj : Pairwise fun i₁ i₂ : Fin t ↦ Disjoint (P i₁) (P i₂))
    {Pool : Fin P_num → Fin t → Finset V}
    (hPool_sub : ∀ (p : Fin P_num) (i : Fin t), Pool p i ⊆ P i)
    {p : Fin P_num} {w w₂ : Fin k → Fin t} (hw_inj : Function.Injective w)
    {Q_br : Fin (4 * k - 2) → Finset V}
    (hQbr_disj : Pairwise fun z₁ z₂ ↦ Disjoint (Q_br z₁) (Q_br z₂))
    (hQbr_left_pool : ∀ z : Fin (4 * k - 2), z.1 < 3 * k - 1 →
      Q_br z ⊆ Pool p (ccBridgeCluster hk w w₂ z))
    (hQbr_right_P : ∀ z : Fin (4 * k - 2), ¬ (z.1 < 3 * k - 1) →
      Q_br z ⊆ P (ccBridgeCluster hk w w₂ z))
    {v_ch : Fin (s * k) → V} {v_br : Fin (4 * k - 2) → V} {nextPref : Fin (k - 1) → V}
    (hv_ch_inj : Function.Injective v_ch)
    (hv_ch_pool : ∀ z : Fin (s * k), v_ch z ∈ Pool p (ccChunkCluster hk w (s * k) z))
    (hv_ch_edges : ∀ e ∈ (tightPath k (s * k)).edges, e.image v_ch ∈ G.edges)
    (hv_ch_disj : ∀ z : Fin (s * k), z.1 < s * k - (k - 1) → v_ch z ∉ univ.biUnion Q_br)
    (hv_br_mem : ∀ z : Fin (4 * k - 2), v_br z ∈ Q_br z)
    (hv_br_edges : ∀ e ∈ (tightPath k (4 * k - 2)).edges, e.image v_br ∈ G.edges)
    (hleft : ∀ r : Fin (k - 1),
      v_ch (ccEndIdx (by
        have h1 : k ≤ s * k := Nat.le_mul_of_pos_left k (by omega)
        omega : k - 1 ≤ s * k) r) =
        v_br (ccStartIdx (by omega : k - 1 ≤ 4 * k - 2) r))
    (hright : ∀ r : Fin (k - 1),
      v_br (ccEndIdx (by omega : k - 1 ≤ 4 * k - 2) r) = nextPref r) :
    let seg := ccBuildSeg hk v_ch v_br
    Function.Injective seg ∧
      univ.image seg ⊆ univ.image v_ch ∪ univ.biUnion (ccBrMid hk Q_br) ∧
      univ.image seg ⊆ univ.biUnion (Pool p) ∧
      (∀ i : Fin t, #(univ.image seg ∩ P i) ≤ s + 2) ∧
      (∀ r : Fin (k - 1), seg ⟨r.1, by
        have h1 : k ≤ (s + 2) * k := Nat.le_mul_of_pos_left k (by omega)
        have _ := r.2
        omega⟩ = v_ch ⟨r.1, by
        have h1 : k ≤ s * k := Nat.le_mul_of_pos_left k (by omega)
        have _ := r.2
        omega⟩) ∧
      (∀ (a : ℕ) (_ha : a < (s + 2) * k),
        (univ.image fun r : Fin k ↦
          if h : a + r.1 < (s + 2) * k then
            seg ⟨a + r.1, h⟩
          else
            nextPref ⟨a + r.1 - (s + 2) * k, by
              have _ := r.2
              omega⟩) ∈ G.edges) := by
  dsimp only
  set seg := ccBuildSeg hk v_ch v_br
  have h2k : (s + 2) * k = s * k + 2 * k := by ring
  have hsk : k ≤ s * k := Nat.le_mul_of_pos_left k (by omega)
  have hv_br_inj : Function.Injective v_br := injective_of_mem_disjoint_parts hQbr_disj hv_br_mem
  have hv_ch_P : ∀ z : Fin (s * k), v_ch z ∈ P (ccChunkCluster hk w (s * k) z) :=
    fun z ↦ hPool_sub _ _ (hv_ch_pool z)
  have hv_br_P : ∀ z : Fin (4 * k - 2), v_br z ∈ P (ccBridgeCluster hk w w₂ z) := by
    intro z
    by_cases hlt : z.1 < 3 * k - 1
    · exact hPool_sub _ _ (hQbr_left_pool z hlt (hv_br_mem z))
    · exact hQbr_right_P z hlt (hv_br_mem z)
  refine ⟨?_, ?_, ?_, fun i ↦ ?_, fun r ↦ ?_, fun a ha ↦ ?_⟩
  · intro j₁ j₂ hEq
    dsimp [seg, ccBuildSeg_apply] at hEq
    split_ifs at hEq with h1 h2 h2'
    · exact Fin.ext (congrArg (Fin.val : Fin (s * k) → ℕ) (hv_ch_inj hEq))
    · exfalso
      have hmem_br : v_br ⟨(k - 1) + (j₂.1 - s * k), by omega⟩ ∈
          Q_br ⟨(k - 1) + (j₂.1 - s * k), by omega⟩ := hv_br_mem _
      by_cases hj1_end : j₁.1 < s * k - (k - 1)
      · exact hv_ch_disj ⟨j₁.1, h1⟩ hj1_end
          (hEq ▸ mem_biUnion.mpr ⟨_, mem_univ _, hmem_br⟩)
      · let r : Fin (k - 1) := ⟨j₁.1 - (s * k - (k - 1)), by omega⟩
        have hch_eq : (⟨j₁.1, h1⟩ : Fin (s * k)) =
            ccEndIdx (by omega : k - 1 ≤ s * k) r := by
          apply Fin.ext
          dsimp [ccEndIdx_apply, r]
          omega
        rw [hch_eq, hleft r] at hEq
        have hidx_eq := congrArg (Fin.val : Fin (4 * k - 2) → ℕ) (hv_br_inj hEq)
        dsimp [ccStartIdx_apply, r] at hidx_eq
        omega
    · exfalso
      have hmem_br : v_br ⟨(k - 1) + (j₁.1 - s * k), by omega⟩ ∈
          Q_br ⟨(k - 1) + (j₁.1 - s * k), by omega⟩ := hv_br_mem _
      by_cases hj2_end : j₂.1 < s * k - (k - 1)
      · exact hv_ch_disj ⟨j₂.1, h2'⟩ hj2_end
          (hEq.symm ▸ mem_biUnion.mpr ⟨_, mem_univ _, hmem_br⟩)
      · let r : Fin (k - 1) := ⟨j₂.1 - (s * k - (k - 1)), by omega⟩
        have hch_eq : (⟨j₂.1, h2'⟩ : Fin (s * k)) =
            ccEndIdx (by omega : k - 1 ≤ s * k) r := by
          apply Fin.ext
          dsimp [ccEndIdx_apply, r]
          omega
        rw [hch_eq, hleft r] at hEq
        have hidx_eq := congrArg (Fin.val : Fin (4 * k - 2) → ℕ) (hv_br_inj hEq)
        dsimp [ccStartIdx_apply, r] at hidx_eq
        omega
    · have hv := congrArg (Fin.val : Fin (4 * k - 2) → ℕ) (hv_br_inj hEq)
      dsimp only at hv
      exact Fin.ext (by omega)
  · intro v hv
    rcases mem_image.mp hv with ⟨j, _, rfl⟩
    dsimp [seg, ccBuildSeg_apply]
    split_ifs with hlt
    · exact mem_union_left _ (mem_image_of_mem _ (mem_univ _))
    · refine mem_union_right _ (mem_biUnion.mpr ⟨⟨j.1 - s * k, by
        have _ := j.2
        omega⟩, mem_univ _, ?_⟩)
      exact hv_br_mem _
  · intro v hv
    rcases mem_image.mp hv with ⟨j, _, rfl⟩
    dsimp [seg, ccBuildSeg_apply]
    split_ifs with hlt
    · exact mem_biUnion.mpr ⟨_, mem_univ _, hv_ch_pool ⟨j.1, hlt⟩⟩
    · have hlt_br : (k - 1) + (j.1 - s * k) < 3 * k - 1 := by
        have _ := j.2
        omega
      exact mem_biUnion.mpr ⟨_, mem_univ _,
        hQbr_left_pool ⟨(k - 1) + (j.1 - s * k), by
          have _ := j.2
          omega⟩ hlt_br (hv_br_mem _)⟩
  · exact card_image_ccBuildSeg_inter_le hk hP_disj hw_inj hv_ch_P hv_br_P i
  · have hlt : r.1 < s * k := by
      have _ := r.2
      omega
    dsimp [seg, ccBuildSeg_apply]
    simp only [hlt, ↓reduceDIte]
  · exact ccBuildSeg_window hk hs3 hv_ch_edges hv_br_edges hleft hright a ha

/-- Pointwise equality of `Fin k → V` maps transfers edge membership of `univ.image`. -/
lemma ccMem_edges_of_image_eq {k : ℕ} {V : Type*} [DecidableEq V]
    {G : UniformHypergraph k V} {f g : Fin k → V}
    (hg : univ.image g ∈ G.edges) (hfg : ∀ r : Fin k, f r = g r) :
    univ.image f ∈ G.edges := by
  have heq : f = g := funext hfg
  rwa [heq]

end ChunkAndSegmentAssembly

end Combinatorics
