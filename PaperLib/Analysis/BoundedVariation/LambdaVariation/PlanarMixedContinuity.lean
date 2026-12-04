module

public import PaperLib.Analysis.BoundedVariation.LambdaVariation.Basic
import PaperLib.Analysis.BoundedVariation.LambdaVariation.HarmonicThinning

/-!
# Planar Mixed Continuity in Harmonic Variation

This module proves Dragoshanskiĭ's planar mixed-variation continuity theorem in dimension two:
if $f \in BV_H(T^2)$ has vanishing shifted one-dimensional harmonic variations along both
coordinate slices, then its shifted mixed harmonic variations over $\{0, 1\}$ converge to $0$
along both coordinates (`tendsto_shiftedIndexSetVariation_pair_of_slice_tendsto`).

All results are proved under standard Lean axioms.
-/

public section
noncomputable section

namespace LambdaVariation

open Set Filter Topology BigOperators Finset
open scoped ENNReal

/-! ## Coordinate Swap and Index-Set Variation Identities -/

private def swapIdx : Fin 2 ≃ Fin 2 := Equiv.swap 0 1

private theorem swapIdx_zero : swapIdx 0 = 1 := by simp [swapIdx]

private theorem swapIdx_one : swapIdx 1 = 0 := by simp [swapIdx]

private theorem swapIdx_invol (i : Fin 2) : swapIdx (swapIdx i) = i := by
  fin_cases i <;> simp [swapIdx]

private def swapFun (f : (Fin 2 → ℝ) → ℝ) : (Fin 2 → ℝ) → ℝ :=
  fun x ↦ f (fun i ↦ x (swapIdx i))

private theorem swapFun_swapFun (f : (Fin 2 → ℝ) → ℝ) : swapFun (swapFun f) = f := by
  funext x
  dsimp [swapFun]
  congr 1
  ext i
  exact congrArg x (swapIdx_invol i)

private theorem mem_map_swapIdx_iff {α : Finset (Fin 2)} {j : Fin 2} :
    j ∈ α.map swapIdx.toEmbedding ↔ swapIdx j ∈ α := by
  simp only [Finset.mem_map, Equiv.coe_toEmbedding]
  exact ⟨fun ⟨i, hi, hij⟩ ↦ by simpa [← hij, swapIdx_invol] using hi,
    fun h ↦ ⟨swapIdx j, h, swapIdx_invol j⟩⟩

private theorem cornerPoint_map_swapIdx (α β : Finset (Fin 2)) (a b x : Fin 2 → ℝ) :
    cornerPoint (α.map swapIdx.toEmbedding) (β.map swapIdx.toEmbedding)
        (fun i ↦ a (swapIdx i)) (fun i ↦ b (swapIdx i)) (fun i ↦ x (swapIdx i)) =
      fun i ↦ cornerPoint α β a b x (swapIdx i) := by
  ext i
  by_cases hiα : swapIdx i ∈ α
  · have hiα' : i ∈ α.map swapIdx.toEmbedding := mem_map_swapIdx_iff.mpr hiα
    by_cases hiβ : swapIdx i ∈ β
    · have hiβ' : i ∈ β.map swapIdx.toEmbedding := mem_map_swapIdx_iff.mpr hiβ
      rw [cornerPoint_apply_of_mem_of_mem hiα' hiβ', cornerPoint_apply_of_mem_of_mem hiα hiβ]
    · have hiβ' : i ∉ β.map swapIdx.toEmbedding := fun h ↦ hiβ (mem_map_swapIdx_iff.mp h)
      rw [cornerPoint_apply_of_mem_of_notMem hiα' hiβ',
        cornerPoint_apply_of_mem_of_notMem hiα hiβ]
  · have hiα' : i ∉ α.map swapIdx.toEmbedding := fun h ↦ hiα (mem_map_swapIdx_iff.mp h)
    rw [cornerPoint_apply_of_notMem hiα', cornerPoint_apply_of_notMem hiα]

private theorem mixedDiff_swapFun (f : (Fin 2 → ℝ) → ℝ) (α : Finset (Fin 2))
    (a b x : Fin 2 → ℝ) :
    mixedDiff (swapFun f) α a b x =
      mixedDiff f (α.map swapIdx.toEmbedding) (fun i ↦ a (swapIdx i))
        (fun i ↦ b (swapIdx i)) (fun i ↦ x (swapIdx i)) := by
  rw [mixedDiff_def, mixedDiff_def]
  let φ : Finset (Fin 2) → Finset (Fin 2) := fun β ↦ β.map swapIdx.toEmbedding
  have hpow : (α.map swapIdx.toEmbedding).powerset = α.powerset.image φ := by
    ext γ
    simp only [Finset.mem_powerset, Finset.mem_image]
    constructor
    · intro hγ
      refine ⟨γ.map swapIdx.toEmbedding, fun i hi ↦ ?_, ?_⟩
      · rw [mem_map_swapIdx_iff] at hi
        have h1 := mem_map_swapIdx_iff.mp (hγ hi)
        rwa [swapIdx_invol] at h1
      · ext i
        simp only [φ]
        rw [mem_map_swapIdx_iff, mem_map_swapIdx_iff, swapIdx_invol]
    · rintro ⟨β, hβ, rfl⟩ i hi
      rw [mem_map_swapIdx_iff] at hi ⊢
      exact hβ hi
  have hinj : Set.InjOn φ (α.powerset : Set (Finset (Fin 2))) := by
    intro β₁ _ β₂ _ heq
    ext i
    have hmem : swapIdx i ∈ φ β₁ ↔ swapIdx i ∈ φ β₂ := by rw [heq]
    simpa only [φ, mem_map_swapIdx_iff, swapIdx_invol] using hmem
  rw [hpow, Finset.sum_image hinj]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  have hcard : (α.map swapIdx.toEmbedding).card - (φ β).card = α.card - β.card := by
    simp [φ]
  rw [hcard, swapFun, cornerPoint_map_swapIdx]

private theorem mixedDiff_congr_endpoints (f : (Fin 2 → ℝ) → ℝ) (α : Finset (Fin 2))
    {u₁ u₂ v₁ v₂ : Fin 2 → ℝ} (hu : ∀ i ∈ α, u₁ i = u₂ i) (hv : ∀ i ∈ α, v₁ i = v₂ i)
    (x : Fin 2 → ℝ) :
    mixedDiff f α u₁ v₁ x = mixedDiff f α u₂ v₂ x := by
  rw [mixedDiff_def, mixedDiff_def]
  refine Finset.sum_congr rfl fun β _ ↦ congrArg _ <| congrArg f <| funext fun i ↦ ?_
  by_cases hiα : i ∈ α
  · by_cases hiβ : i ∈ β
    · rw [cornerPoint_apply_of_mem_of_mem hiα hiβ, cornerPoint_apply_of_mem_of_mem hiα hiβ,
        hv i hiα]
    · rw [cornerPoint_apply_of_mem_of_notMem hiα hiβ,
        cornerPoint_apply_of_mem_of_notMem hiα hiβ, hu i hiα]
  · rw [cornerPoint_apply_of_notMem hiα, cornerPoint_apply_of_notMem hiα]

private theorem indexSetVariation_swapFun_le (Λ : Fin 2 → ℕ → ℝ) (α : Finset (Fin 2))
    (f : (Fin 2 → ℝ) → ℝ) :
    indexSetVariation Λ α (swapFun f) ≤
      indexSetVariation (fun i ↦ Λ (swapIdx i)) (α.map swapIdx.toEmbedding) f := by
  rw [indexSetVariation_def]
  refine iSup₂_le fun x hx ↦ ?_
  rw [sliceVariation_def]
  refine iSup_le fun m ↦ iSup_le fun a ↦ iSup_le fun b ↦ iSup_le fun hab ↦ ?_
  let m' : Fin 2 → ℕ := fun i ↦ m (swapIdx i)
  let a' : ∀ i : Fin 2, Fin (m' i) → ℝ := fun i ↦ a (swapIdx i)
  let b' : ∀ i : Fin 2, Fin (m' i) → ℝ := fun i ↦ b (swapIdx i)
  have hab' : ∀ i, IsTorusIntervalFamily (m' i) (a' i) (b' i) := fun i ↦ hab (swapIdx i)
  have hx' : (fun i ↦ x (swapIdx i)) ∈ torusCube 2 :=
    mem_torusCube_iff.mpr fun i ↦ mem_torusCube_iff.mp hx (swapIdx i)
  refine le_trans (le_of_eq ?_)
    (variationFiniteSum_le_indexSetVariation (fun i ↦ Λ (swapIdx i))
      (α.map swapIdx.toEmbedding) f hab' hx')
  rw [variationFiniteSum_def, variationFiniteSum_def]
  let ψ : (Fin 2 → ℕ) → (Fin 2 → ℕ) := fun g i ↦ g (swapIdx i)
  have hbox : boxIndexFinset (α.map swapIdx.toEmbedding) m' = (boxIndexFinset α m).image ψ := by
    ext g'
    simp only [mem_boxIndexFinset_iff, Finset.mem_image]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun i ↦ g' (swapIdx i), ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩, ?_⟩
      · have hmem : swapIdx i ∈ α.map swapIdx.toEmbedding := by
          rw [mem_map_swapIdx_iff, swapIdx_invol]; exact hi
        simpa [m', swapIdx_invol] using h1 (swapIdx i) hmem
      · have hnmem : swapIdx i ∉ α.map swapIdx.toEmbedding := by
          rw [mem_map_swapIdx_iff, swapIdx_invol]; exact hi
        exact h2 (swapIdx i) hnmem
      · ext i; simp [ψ, swapIdx_invol]
    · rintro ⟨g, ⟨h1, h2⟩, rfl⟩
      refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
      · exact h1 (swapIdx i) (mem_map_swapIdx_iff.mp hi)
      · exact h2 (swapIdx i) (fun h ↦ hi (mem_map_swapIdx_iff.mpr h))
  have hinj : Set.InjOn ψ (boxIndexFinset α m : Set (Fin 2 → ℕ)) := by
    intro g₁ _ g₂ _ heq
    ext i
    have h := congrFun heq (swapIdx i)
    simpa [ψ, swapIdx_invol] using h
  rw [hbox, Finset.sum_image hinj]
  refine Finset.sum_congr rfl fun g hg ↦ ?_
  have hg_lt := (mem_boxIndexFinset_iff.mp hg).1
  have hmix :
      mixedDiff f (α.map swapIdx.toEmbedding) (selectEndpoint a' (ψ g)) (selectEndpoint b' (ψ g))
          (fun i ↦ x (swapIdx i)) =
        mixedDiff (swapFun f) α (selectEndpoint a g) (selectEndpoint b g) x := by
    rw [mixedDiff_swapFun]
    refine mixedDiff_congr_endpoints f (α.map swapIdx.toEmbedding) ?_ ?_ _
    · intro i hi
      have hlt : g (swapIdx i) < m (swapIdx i) := hg_lt (swapIdx i) (mem_map_swapIdx_iff.mp hi)
      have hlt' : ψ g i < m' i := hlt
      rw [selectEndpoint_apply_of_lt a' (ψ g) hlt', selectEndpoint_apply_of_lt a g hlt]
    · intro i hi
      have hlt : g (swapIdx i) < m (swapIdx i) := hg_lt (swapIdx i) (mem_map_swapIdx_iff.mp hi)
      have hlt' : ψ g i < m' i := hlt
      rw [selectEndpoint_apply_of_lt b' (ψ g) hlt', selectEndpoint_apply_of_lt b g hlt]
  have hprod : (∏ j ∈ α.map swapIdx.toEmbedding, |Λ (swapIdx j) (ψ g j + 1)|) =
      ∏ j ∈ α, |Λ j (g j + 1)| := by
    rw [Finset.prod_map]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp [ψ, swapIdx_invol]
  rw [hmix, hprod]

private theorem indexSetVariation_swapFun (Λ : Fin 2 → ℕ → ℝ) (α : Finset (Fin 2))
    (f : (Fin 2 → ℝ) → ℝ) :
    indexSetVariation Λ α (swapFun f) =
      indexSetVariation (fun i ↦ Λ (swapIdx i)) (α.map swapIdx.toEmbedding) f := by
  refine le_antisymm (indexSetVariation_swapFun_le Λ α f) ?_
  have hback := indexSetVariation_swapFun_le (fun i ↦ Λ (swapIdx i))
    (α.map swapIdx.toEmbedding) (swapFun f)
  have hΛ : (fun i ↦ Λ (swapIdx (swapIdx i))) = Λ := funext fun i ↦ by rw [swapIdx_invol]
  have hα : (α.map swapIdx.toEmbedding).map swapIdx.toEmbedding = α := by
    ext i
    rw [mem_map_swapIdx_iff, mem_map_swapIdx_iff, swapIdx_invol]
  rwa [hΛ, hα, swapFun_swapFun] at hback

private theorem mem_bvH_swapFun {f : (Fin 2 → ℝ) → ℝ} (hf : f ∈ BVH 2) :
    swapFun f ∈ BVH 2 := by
  rw [mem_bvH_iff, mem_bvLambda_iff_forall_nonempty] at hf ⊢
  intro α hα
  rw [indexSetVariation_swapFun]
  exact hf (α.map swapIdx.toEmbedding) hα.map

private theorem map_swapIdx_zero :
    ({0} : Finset (Fin 2)).map swapIdx.toEmbedding = {1} := by
  ext i
  rw [mem_map_swapIdx_iff]
  fin_cases i <;> simp [swapIdx]

private theorem map_swapIdx_pair :
    ({0, 1} : Finset (Fin 2)).map swapIdx.toEmbedding = {0, 1} := by
  ext i
  rw [mem_map_swapIdx_iff]
  fin_cases i <;> simp [swapIdx]

private theorem update_comp_swapIdx_zero (g : ℕ → ℝ) :
    (fun i : Fin 2 ↦ Function.update (fun _ ↦ harmonicSeq) 0 g (swapIdx i)) =
      Function.update (fun _ ↦ harmonicSeq) 1 g := by
  ext i s
  fin_cases i <;> simp [swapIdx_zero, swapIdx_one]

private theorem shiftedIndexSetVariation_swapFun_zero (n : ℕ) (f : (Fin 2 → ℝ) → ℝ) :
    shiftedIndexSetVariation (fun _ ↦ harmonicSeq) {0} 0 n (swapFun f) =
      shiftedIndexSetVariation (fun _ ↦ harmonicSeq) {1} 1 n f := by
  rw [shiftedIndexSetVariation_def, shiftedIndexSetVariation_def, indexSetVariation_swapFun,
    map_swapIdx_zero, update_comp_swapIdx_zero]

private theorem shiftedIndexSetVariation_swapFun_pair (n : ℕ) (f : (Fin 2 → ℝ) → ℝ) :
    shiftedIndexSetVariation (fun _ ↦ harmonicSeq) {0, 1} 0 n (swapFun f) =
      shiftedIndexSetVariation (fun _ ↦ harmonicSeq) {0, 1} 1 n f := by
  rw [shiftedIndexSetVariation_def, shiftedIndexSetVariation_def, indexSetVariation_swapFun,
    map_swapIdx_pair, update_comp_swapIdx_zero]

/-! ## Monotonicity, Finiteness, and 1D/2D Harmonic Sum Identities -/

private theorem shiftedIndexSetVariation_anti {α : Finset (Fin 2)} {k : Fin 2}
    {n₁ n₂ : ℕ} (hn₁ : 1 ≤ n₁) (hle : n₁ ≤ n₂) (f : (Fin 2 → ℝ) → ℝ) :
    shiftedIndexSetVariation (fun _ ↦ harmonicSeq) α k n₂ f ≤
      shiftedIndexSetVariation (fun _ ↦ harmonicSeq) α k n₁ f := by
  rw [shiftedIndexSetVariation_def, shiftedIndexSetVariation_def,
    indexSetVariation_def, indexSetVariation_def]
  refine iSup₂_le fun x hx ↦ ?_
  refine le_trans ?_ (le_biSup (fun y ↦ sliceVariation _ α f y) hx)
  rw [sliceVariation_def, sliceVariation_def]
  refine iSup_le fun m ↦ iSup_le fun a ↦ iSup_le fun b ↦ iSup_le fun hab ↦ ?_
  refine le_trans ?_
    (le_iSup_of_le m <| le_iSup_of_le a <| le_iSup_of_le b <| le_iSup_of_le hab le_rfl)
  rw [variationFiniteSum_def, variationFiniteSum_def]
  refine Finset.sum_le_sum fun g _ ↦ ENNReal.ofReal_le_ofReal ?_
  refine div_le_div_of_nonneg_left (abs_nonneg _) ?_ ?_
  · refine Finset.prod_pos fun j _ ↦ abs_pos.mpr ?_
    by_cases hj : j = k
    · subst hj
      simp only [Function.update_self, shiftSeq_apply, harmonicSeq_apply]
      exact Nat.cast_ne_zero.mpr (by omega)
    · simp only [Function.update_of_ne hj, harmonicSeq_apply]
      exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero (g j))
  · refine Finset.prod_le_prod₀ (fun j _ ↦ abs_nonneg _) fun j _ ↦ ?_
    by_cases hj : j = k
    · subst hj
      simp only [Function.update_self, shiftSeq_apply, harmonicSeq_apply]
      have hpos₁ : (0 : ℝ) ≤ ((n₁ + (g j + 1) - 1 : ℕ) : ℝ) := by positivity
      have hpos₂ : (0 : ℝ) ≤ ((n₂ + (g j + 1) - 1 : ℕ) : ℝ) := by positivity
      rw [abs_of_nonneg hpos₁, abs_of_nonneg hpos₂]
      exact_mod_cast (by omega : n₁ + (g j + 1) - 1 ≤ n₂ + (g j + 1) - 1)
    · simp [hj]

private theorem shiftedIndexSetVariation_one (α : Finset (Fin 2)) (k : Fin 2)
    (f : (Fin 2 → ℝ) → ℝ) :
    shiftedIndexSetVariation (fun _ ↦ harmonicSeq) α k 1 f =
      indexSetVariation (fun _ ↦ harmonicSeq) α f := by
  rw [shiftedIndexSetVariation_def]
  have hup : Function.update (fun _ : Fin 2 ↦ harmonicSeq) k (shiftSeq harmonicSeq 1) =
      fun _ ↦ harmonicSeq := by
    ext j s
    by_cases hj : j = k
    · subst hj; rw [Function.update_self, shiftSeq_one]
    · simp [hj]
  rw [hup]

private theorem shiftedIndexSetVariation_le_totalVariationIso {f : (Fin 2 → ℝ) → ℝ}
    {α : Finset (Fin 2)} (hα : α.Nonempty) (k : Fin 2) {n : ℕ} (hn : 1 ≤ n) :
    shiftedIndexSetVariation (fun _ ↦ harmonicSeq) α k n f ≤
      totalVariationIso 2 harmonicSeq f := by
  calc
    shiftedIndexSetVariation (fun _ ↦ harmonicSeq) α k n f
      ≤ shiftedIndexSetVariation (fun _ ↦ harmonicSeq) α k 1 f :=
        shiftedIndexSetVariation_anti le_rfl hn f
    _ = indexSetVariation (fun _ ↦ harmonicSeq) α f :=
        shiftedIndexSetVariation_one α k f
    _ ≤ totalVariationIso 2 harmonicSeq f := by
        rw [totalVariationIso_def, totalVariation_def]
        exact Finset.single_le_sum
          (fun α _ ↦ zero_le (a := indexSetVariation (fun _ ↦ harmonicSeq) α f))
          (mem_nonemptyIndexSets_iff.mpr hα)

private theorem totalVariationIso_lt_top {f : (Fin 2 → ℝ) → ℝ} (hf : f ∈ BVH 2) :
    totalVariationIso 2 harmonicSeq f < ⊤ :=
  mem_bvLambda_iff.mp (mem_bvH_iff.mp hf)

private theorem shiftedIndexSetVariation_lt_top {f : (Fin 2 → ℝ) → ℝ} (hf : f ∈ BVH 2)
    {α : Finset (Fin 2)} (hα : α.Nonempty) (k : Fin 2) {n : ℕ} (hn : 1 ≤ n) :
    shiftedIndexSetVariation (fun _ ↦ harmonicSeq) α k n f < ⊤ :=
  (shiftedIndexSetVariation_le_totalVariationIso hα k hn).trans_lt (totalVariationIso_lt_top hf)

private def pairWeight (f : (Fin 2 → ℝ) → ℝ) {p q : ℕ}
    (a b : Fin p → ℝ) (c d : Fin q → ℝ) (i : Fin p) (j : Fin q) : ℝ :=
  |mixedDiff f {0, 1} ![a i, c j] ![b i, d j] 0|

private theorem pairWeight_nonneg (f : (Fin 2 → ℝ) → ℝ) {p q : ℕ}
    (a b : Fin p → ℝ) (c d : Fin q → ℝ) (i : Fin p) (j : Fin q) :
    0 ≤ pairWeight f a b c d i j :=
  abs_nonneg _

private theorem mixedDiff_pair_eq (f : (Fin 2 → ℝ) → ℝ) (u v x : Fin 2 → ℝ) :
    mixedDiff f {0, 1} u v x =
      (f ![v 0, v 1] - f ![u 0, v 1]) - (f ![v 0, u 1] - f ![u 0, u 1]) := by
  have h01 : ({0, 1} : Finset (Fin 2)) = insert 0 {1} := rfl
  have hnot : (0 : Fin 2) ∉ ({1} : Finset (Fin 2)) := by decide
  rw [h01, mixedDiff_insert f hnot u v x, mixedDiff_singleton, mixedDiff_singleton]
  have hup (α β : ℝ) : Function.update (Function.update x 0 α) 1 β = ![α, β] := by
    ext i; fin_cases i <;> simp
  rw [hup (v 0) (v 1), hup (v 0) (u 1), hup (u 0) (v 1), hup (u 0) (u 1)]
  ring

private theorem pairWeight_eq_abs_diff (f : (Fin 2 → ℝ) → ℝ) {p q : ℕ}
    (a b : Fin p → ℝ) (c d : Fin q → ℝ) (i : Fin p) (j : Fin q) :
    pairWeight f a b c d i j =
      |(f ![b i, d j] - f ![a i, d j]) - (f ![b i, c j] - f ![a i, c j])| := by
  dsimp [pairWeight]
  rw [mixedDiff_pair_eq]
  simp

private theorem pairWeight_swapFun (f : (Fin 2 → ℝ) → ℝ) {p q : ℕ}
    (a b : Fin p → ℝ) (c d : Fin q → ℝ) (i : Fin p) (j : Fin q) :
    pairWeight (swapFun f) c d a b j i = pairWeight f a b c d i j := by
  rw [pairWeight_eq_abs_diff, pairWeight_eq_abs_diff]
  have heq (u v : ℝ) : swapFun f ![u, v] = f ![v, u] := by
    dsimp [swapFun]
    congr 1
    ext r
    fin_cases r <;> simp [swapIdx_zero, swapIdx_one]
  rw [heq (d j) (b i), heq (c j) (b i), heq (d j) (a i), heq (c j) (a i)]
  congr 1
  ring

private def pairDims (p q : ℕ) : Fin 2 → ℕ
  | ⟨0, _⟩ => p
  | ⟨1, _⟩ => q

private def pairEndpoints {p q : ℕ} (u : Fin p → ℝ) (v : Fin q → ℝ) :
    ∀ r : Fin 2, Fin (pairDims p q r) → ℝ
  | ⟨0, _⟩ => u
  | ⟨1, _⟩ => v

private theorem variationFiniteSum_pair_eq (f : (Fin 2 → ℝ) → ℝ) {N M : ℕ}
    (hN : 1 ≤ N) (hM : 1 ≤ M) (m : Fin 2 → ℕ)
    (a b : ∀ r : Fin 2, Fin (m r) → ℝ) (x : Fin 2 → ℝ) :
    variationFiniteSum ![shiftSeq harmonicSeq N, shiftSeq harmonicSeq M] {0, 1} f m a b x =
      ENNReal.ofReal (weightedHarmonicSum2D N M (pairWeight f (a 0) (b 0) (a 1) (b 1))) := by
  rw [variationFiniteSum_def, weightedHarmonicSum2D_def]
  let emb : Fin (m 0) × Fin (m 1) → (Fin 2 → ℕ) := fun ⟨i, j⟩ ↦ ![i.val, j.val]
  have hbox : boxIndexFinset ({0, 1} : Finset (Fin 2)) m = Finset.univ.image emb := by
    ext g
    simp only [mem_boxIndexFinset_iff, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h1, _⟩
      refine ⟨⟨⟨g 0, h1 0 (by simp)⟩, ⟨g 1, h1 1 (by simp)⟩⟩, ?_⟩
      ext r; fin_cases r <;> rfl
    · rintro ⟨⟨i, j⟩, rfl⟩
      refine ⟨fun r _ ↦ ?_, fun r hr ↦ ?_⟩
      · fin_cases r <;> simp [emb, i.isLt, j.isLt]
      · fin_cases r <;> simp at hr
  have hinj : Set.InjOn emb (Finset.univ : Finset (Fin (m 0) × Fin (m 1))) := by
    rintro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ heq
    have h0 : i₁.val = i₂.val := by simpa [emb] using congrFun heq 0
    have h1 : j₁.val = j₂.val := by simpa [emb] using congrFun heq 1
    exact Prod.ext (Fin.ext h0) (Fin.ext h1)
  rw [hbox, Finset.sum_image hinj, Fintype.sum_prod_type]
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    div_nonneg (pairWeight_nonneg _ _ _ _ _ _ _) (by positivity))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦
    div_nonneg (pairWeight_nonneg _ _ _ _ _ _ _) (by positivity))]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsel (e : ∀ r : Fin 2, Fin (m r) → ℝ) :
      selectEndpoint e (emb (i, j)) = ![e 0 i, e 1 j] := by
    ext r
    fin_cases r
    · exact selectEndpoint_apply_of_lt e (emb (i, j)) (j := 0) i.isLt
    · exact selectEndpoint_apply_of_lt e (emb (i, j)) (j := 1) j.isLt
  have hmix :
      |mixedDiff f {0, 1} (selectEndpoint a (emb (i, j))) (selectEndpoint b (emb (i, j))) x| =
        pairWeight f (a 0) (b 0) (a 1) (b 1) i j := by
    rw [hsel a, hsel b, mixedDiff_pair_eq, pairWeight_eq_abs_diff]
    simp
  have hprod :
      (∏ r ∈ ({0, 1} : Finset (Fin 2)),
        |![shiftSeq harmonicSeq N, shiftSeq harmonicSeq M] r (emb (i, j) r + 1)|) =
        ((N + i.val : ℕ) : ℝ) * ((M + j.val : ℕ) : ℝ) := by
    rw [Finset.prod_pair (by decide : (0 : Fin 2) ≠ 1)]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, emb, shiftSeq_apply, harmonicSeq_apply]
    have hN' : ((N + (i.val + 1) - 1 : ℕ) : ℝ) = ((N + i.val : ℕ) : ℝ) := by
      exact_mod_cast (by omega : N + (i.val + 1) - 1 = N + i.val)
    have hM' : ((M + (j.val + 1) - 1 : ℕ) : ℝ) = ((M + j.val : ℕ) : ℝ) := by
      exact_mod_cast (by omega : M + (j.val + 1) - 1 = M + j.val)
    rw [hN', hM', abs_of_pos (by exact_mod_cast (by omega : 0 < N + i.val)),
      abs_of_pos (by exact_mod_cast (by omega : 0 < M + j.val))]
  rw [hmix, hprod]

private theorem weightedHarmonicSum2D_pair_le_shifted {f : (Fin 2 → ℝ) → ℝ}
    (hf : f ∈ BVH 2) {N p q : ℕ} (hN : 1 ≤ N) {a b : Fin p → ℝ} {c d : Fin q → ℝ}
    (ha : IsTorusIntervalFamily p a b) (hc : IsTorusIntervalFamily q c d) :
    weightedHarmonicSum2D N 1 (pairWeight f a b c d) ≤
      (shiftedIndexSetVariation (fun _ ↦ harmonicSeq) {0, 1} 0 N f).toReal := by
  have hfin : shiftedIndexSetVariation (fun _ ↦ harmonicSeq) {0, 1} 0 N f < ⊤ :=
    shiftedIndexSetVariation_lt_top hf (Finset.insert_nonempty 0 {1}) 0 hN
  have hfam : ∀ r : Fin 2,
      IsTorusIntervalFamily (pairDims p q r) (pairEndpoints a c r) (pairEndpoints b d r) := by
    intro r
    fin_cases r
    · exact ha
    · exact hc
  have hΛ : ![shiftSeq harmonicSeq N, shiftSeq harmonicSeq 1] =
      Function.update (fun _ : Fin 2 ↦ harmonicSeq) 0 (shiftSeq harmonicSeq N) := by
    ext r s
    fin_cases r <;> simp
  have hvar := variationFiniteSum_le_indexSetVariation
    (Function.update (fun _ : Fin 2 ↦ harmonicSeq) 0 (shiftSeq harmonicSeq N))
    ({0, 1} : Finset (Fin 2)) f hfam (zero_mem_torusCube 2)
  rw [← hΛ, variationFiniteSum_pair_eq f hN le_rfl] at hvar
  rw [hΛ, ← shiftedIndexSetVariation_def] at hvar
  have hto := ENNReal.toReal_mono hfin.ne hvar
  exact (ENNReal.toReal_ofReal (weightedHarmonicSum2D_nonneg N 1
    (pairWeight_nonneg f a b c d))).symm.trans_le hto

private theorem weightedHarmonicSum2D_pair_le_total {f : (Fin 2 → ℝ) → ℝ}
    (hf : f ∈ BVH 2) {N M p q : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M)
    {a b : Fin p → ℝ} {c d : Fin q → ℝ}
    (ha : IsTorusIntervalFamily p a b) (hc : IsTorusIntervalFamily q c d) :
    weightedHarmonicSum2D N M (pairWeight f a b c d) ≤
      (totalVariationIso 2 harmonicSeq f).toReal := by
  have h1 : weightedHarmonicSum2D N M (pairWeight f a b c d) ≤
      weightedHarmonicSum2D 1 1 (pairWeight f a b c d) :=
    weightedHarmonicSum2D_anti le_rfl le_rfl hN hM (pairWeight_nonneg _ _ _ _ _)
  have h2 := weightedHarmonicSum2D_pair_le_shifted hf le_rfl ha hc
  have h3 : (shiftedIndexSetVariation (fun _ ↦ harmonicSeq) {0, 1} 0 1 f).toReal ≤
      (totalVariationIso 2 harmonicSeq f).toReal :=
    ENNReal.toReal_mono (totalVariationIso_lt_top hf).ne
      (shiftedIndexSetVariation_le_totalVariationIso (Finset.insert_nonempty 0 {1}) 0 le_rfl)
  exact h1.trans (h2.trans h3)

private theorem exists_pair_gt_of_lt_shifted {f : (Fin 2 → ℝ) → ℝ} (hf : f ∈ BVH 2)
    {N : ℕ} (hN : 1 ≤ N) {t : ℝ} (ht0 : 0 ≤ t)
    (ht : t < (shiftedIndexSetVariation (fun _ ↦ harmonicSeq) {0, 1} 0 N f).toReal) :
    ∃ (p q : ℕ) (a b : Fin p → ℝ) (c d : Fin q → ℝ),
      IsTorusIntervalFamily p a b ∧ IsTorusIntervalFamily q c d ∧
      t < weightedHarmonicSum2D N 1 (pairWeight f a b c d) := by
  have hfin : shiftedIndexSetVariation (fun _ ↦ harmonicSeq) {0, 1} 0 N f < ⊤ :=
    shiftedIndexSetVariation_lt_top hf (Finset.insert_nonempty 0 {1}) 0 hN
  by_contra hcon
  push Not at hcon
  have hle : shiftedIndexSetVariation (fun _ ↦ harmonicSeq) {0, 1} 0 N f ≤ ENNReal.ofReal t := by
    rw [shiftedIndexSetVariation_def, indexSetVariation_def]
    refine iSup₂_le fun x _ ↦ ?_
    rw [sliceVariation_def]
    refine iSup_le fun m ↦ iSup_le fun a ↦ iSup_le fun b ↦ iSup_le fun hab ↦ ?_
    have hΛ : Function.update (fun _ : Fin 2 ↦ harmonicSeq) 0 (shiftSeq harmonicSeq N) =
        ![shiftSeq harmonicSeq N, shiftSeq harmonicSeq 1] := by
      ext r s
      fin_cases r <;> simp
    rw [hΛ, variationFiniteSum_pair_eq f hN le_rfl]
    exact ENNReal.ofReal_le_ofReal (hcon (m 0) (m 1) (a 0) (b 0) (a 1) (b 1) (hab 0) (hab 1))
  rw [← ENNReal.ofReal_toReal hfin.ne] at hle
  linarith [(ENNReal.ofReal_le_ofReal_iff ht0).mp hle]

private def sliceDims0 (p : ℕ) : Fin 2 → ℕ
  | ⟨0, _⟩ => p
  | ⟨1, _⟩ => 0

private def sliceFamily0 {p : ℕ} (u : Fin p → ℝ) :
    ∀ r : Fin 2, Fin (sliceDims0 p r) → ℝ
  | ⟨0, _⟩ => u
  | ⟨1, _⟩ => Fin.elim0

private theorem slice0_sum_le (f : (Fin 2 → ℝ) → ℝ) (hf : f ∈ BVH 2)
    {N p : ℕ} (hN : 1 ≤ N) {a b : Fin p → ℝ} (ha : IsTorusIntervalFamily p a b)
    {y : ℝ} (hy : y ∈ torusInterval) :
    (∑ i : Fin p, |f ![b i, y] - f ![a i, y]| / ((N + i.val : ℕ) : ℝ)) ≤
      (shiftedIndexSetVariation (fun _ ↦ harmonicSeq) {0} 0 N f).toReal := by
  have hfin : shiftedIndexSetVariation (fun _ ↦ harmonicSeq) {0} 0 N f < ⊤ :=
    shiftedIndexSetVariation_lt_top hf (Finset.singleton_nonempty 0) 0 hN
  have hfam : ∀ r : Fin 2,
      IsTorusIntervalFamily (sliceDims0 p r) (sliceFamily0 a r) (sliceFamily0 b r) := by
    intro r
    fin_cases r
    · exact ha
    · exact isTorusIntervalFamily_zero Fin.elim0 Fin.elim0
  have hx : (![0, y] : Fin 2 → ℝ) ∈ torusCube 2 := by
    rw [mem_torusCube_iff]
    intro r
    fin_cases r
    · exact ⟨le_rfl, by positivity⟩
    · exact mem_torusInterval_iff.mp hy
  have hvar := variationFiniteSum_le_indexSetVariation
    (Function.update (fun _ : Fin 2 ↦ harmonicSeq) 0 (shiftSeq harmonicSeq N))
    ({0} : Finset (Fin 2)) f hfam hx
  rw [← shiftedIndexSetVariation_def] at hvar
  have heval :
      variationFiniteSum
        (Function.update (fun _ : Fin 2 ↦ harmonicSeq) 0 (shiftSeq harmonicSeq N))
        ({0} : Finset (Fin 2)) f (sliceDims0 p) (sliceFamily0 a) (sliceFamily0 b) ![0, y] =
      ENNReal.ofReal (∑ i : Fin p, |f ![b i, y] - f ![a i, y]| / ((N + i.val : ℕ) : ℝ)) := by
    rw [variationFiniteSum_def, ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity)]
    let emb : Fin p → (Fin 2 → ℕ) := fun i ↦ ![i.val, 0]
    have hbox : boxIndexFinset ({0} : Finset (Fin 2)) (sliceDims0 p) = Finset.univ.image emb := by
      ext g
      simp only [mem_boxIndexFinset_iff, Finset.mem_singleton, Finset.mem_image,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨⟨g 0, h1 0 rfl⟩, ?_⟩
        ext r
        fin_cases r
        · rfl
        · exact (h2 1 (by decide)).symm
      · rintro ⟨i, rfl⟩
        refine ⟨fun r hr ↦ ?_, fun r hr ↦ ?_⟩
        · have hr0 : r = 0 := hr; subst hr0; exact i.isLt
        · fin_cases r
          · exact absurd rfl hr
          · rfl
    have hinj : Set.InjOn emb (Finset.univ : Finset (Fin p)) := by
      intro i₁ _ i₂ _ heq
      exact Fin.ext (by simpa [emb] using congrFun heq 0)
    rw [hbox, Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.prod_singleton, Function.update_self, shiftSeq_apply, harmonicSeq_apply,
      mixedDiff_singleton, selectEndpoint_apply_of_lt _ _ (j := 0) i.isLt,
      selectEndpoint_apply_of_lt _ _ (j := 0) i.isLt]
    have hup (t : ℝ) : Function.update (![0, y] : Fin 2 → ℝ) 0 t = ![t, y] := by
      ext r; fin_cases r <;> rfl
    have hidx : ((N + (emb i 0 + 1) - 1 : ℕ) : ℝ) = ((N + i.val : ℕ) : ℝ) := by
      exact_mod_cast (by omega : N + (i.val + 1) - 1 = N + i.val)
    have ha_eq : sliceFamily0 a 0 ⟨emb i 0, i.isLt⟩ = a i := congrArg a (Fin.ext rfl)
    have hb_eq : sliceFamily0 b 0 ⟨emb i 0, i.isLt⟩ = b i := congrArg b (Fin.ext rfl)
    rw [hup, hup, ha_eq, hb_eq, hidx,
      abs_of_pos (a := ((N + i.val : ℕ) : ℝ)) (by exact_mod_cast (by omega : 0 < N + i.val))]
  rw [heval] at hvar
  have hto := ENNReal.toReal_mono hfin.ne hvar
  rwa [ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ ↦ by positivity)] at hto

private theorem pairWeight_row_sum_le (f : (Fin 2 → ℝ) → ℝ) (hf : f ∈ BVH 2)
    {N p q : ℕ} (hN : 1 ≤ N) {a b : Fin p → ℝ} {c d : Fin q → ℝ}
    (ha : IsTorusIntervalFamily p a b) (hc : IsTorusIntervalFamily q c d) (j : Fin q) :
    (∑ i : Fin p, pairWeight f a b c d i j / ((N + i.val : ℕ) : ℝ)) ≤
      2 * (shiftedIndexSetVariation (fun _ ↦ harmonicSeq) {0} 0 N f).toReal := by
  have hcj : c j ∈ torusInterval := by
    have h := (isTorusIntervalFamily_iff.mp hc).1 j
    exact mem_torusInterval_iff.mpr ⟨h.1, h.2.1.le.trans h.2.2⟩
  have hdj : d j ∈ torusInterval := by
    have h := (isTorusIntervalFamily_iff.mp hc).1 j
    exact mem_torusInterval_iff.mpr ⟨h.1.trans h.2.1.le, h.2.2⟩
  have h1 :
      (∑ i : Fin p, pairWeight f a b c d i j / ((N + i.val : ℕ) : ℝ)) ≤
        (∑ i : Fin p, |f ![b i, d j] - f ![a i, d j]| / ((N + i.val : ℕ) : ℝ)) +
          ∑ i : Fin p, |f ![b i, c j] - f ![a i, c j]| / ((N + i.val : ℕ) : ℝ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [pairWeight_eq_abs_diff, ← add_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact abs_sub _ _
  have hd := slice0_sum_le f hf hN ha hdj
  have hc' := slice0_sum_le f hf hN ha hcj
  linarith

private theorem pairWeight_col_sum_le (f : (Fin 2 → ℝ) → ℝ) (hf : f ∈ BVH 2)
    {M p q : ℕ} (hM : 1 ≤ M) {a b : Fin p → ℝ} {c d : Fin q → ℝ}
    (ha : IsTorusIntervalFamily p a b) (hc : IsTorusIntervalFamily q c d) (i : Fin p) :
    (∑ j : Fin q, pairWeight f a b c d i j / ((M + j.val : ℕ) : ℝ)) ≤
      2 * (shiftedIndexSetVariation (fun _ ↦ harmonicSeq) {1} 1 M f).toReal := by
  have hrow := pairWeight_row_sum_le (swapFun f) (mem_bvH_swapFun hf) hM hc ha i
  have hsum :
      (∑ j : Fin q, pairWeight f a b c d i j / ((M + j.val : ℕ) : ℝ)) =
        ∑ j : Fin q, pairWeight (swapFun f) c d a b j i / ((M + j.val : ℕ) : ℝ) :=
    Finset.sum_congr rfl fun j _ ↦ by rw [pairWeight_swapFun]
  rw [hsum, ← shiftedIndexSetVariation_swapFun_zero]
  exact hrow

/-! ## Tail-Push Lemma -/

private theorem emb_ge_add {q M : ℕ} {S : Finset (Fin q)}
    (hS : ∀ j ∈ S, M - 1 ≤ j.val) (t : Fin S.card) :
    M - 1 + t.val ≤ ((S.orderEmbOfFin rfl) t).val := by
  obtain ⟨k, hk⟩ := t
  induction k with
  | zero =>
    have hmem := Finset.orderEmbOfFin_mem S rfl ⟨0, hk⟩
    simpa using hS _ hmem
  | succ k ih =>
    have hk' : k < S.card := Nat.lt_of_succ_lt hk
    have hlt := (S.orderEmbOfFin rfl).strictMono
      (a := ⟨k, hk'⟩) (b := ⟨k + 1, hk⟩) (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k))
    have hstep := ih hk'
    dsimp only at hstep hlt ⊢
    omega

private theorem tailPush_pair {f : (Fin 2 → ℝ) → ℝ} (hf : f ∈ BVH 2)
    (hslice0 :
      Tendsto (fun n : ℕ ↦ shiftedIndexSetVariation (fun _ ↦ harmonicSeq) {0} 0 n f)
        atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε)
    (hgt : ∀ n : ℕ, 1 ≤ n →
      ε < (shiftedIndexSetVariation (fun _ ↦ harmonicSeq) {0, 1} 0 n f).toReal)
    {N M : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M) :
    ∃ (p q : ℕ) (a b : Fin p → ℝ) (c d : Fin q → ℝ),
      IsTorusIntervalFamily p a b ∧ IsTorusIntervalFamily q c d ∧
      ε / 2 < weightedHarmonicSum2D N M (pairWeight f a b c d) := by
  let H : ℝ := ∑ k ∈ Finset.range (M - 1), 1 / ((k + 1 : ℕ) : ℝ)
  have hH_nn : 0 ≤ H := Finset.sum_nonneg fun _ _ ↦ by positivity
  have ht0 :
      Tendsto (fun n : ℕ ↦ (shiftedIndexSetVariation (fun _ ↦ harmonicSeq) {0} 0 n f).toReal)
        atTop (𝓝 0) := by
    have h := (ENNReal.continuousAt_toReal (by simp : (0 : ℝ≥0∞) ≠ ⊤)).tendsto.comp hslice0
    simpa only [Function.comp_def, ENNReal.toReal_zero] using h
  have htmul :
      Tendsto
        (fun n : ℕ ↦
          H * (2 * (shiftedIndexSetVariation (fun _ ↦ harmonicSeq) {0} 0 n f).toReal))
        atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul (tendsto_const_nhds.mul ht0)
  have hev := (htmul.eventually (gt_mem_nhds (half_pos hε))).and (Filter.eventually_ge_atTop N)
  rcases hev.exists with ⟨N', hN'lt, hNN'⟩
  have hN'1 : 1 ≤ N' := hN.trans hNN'
  rcases exists_pair_gt_of_lt_shifted hf hN'1 hε.le (hgt N' hN'1) with
    ⟨p, q, a, b, c, d, ha, hc, hsum⟩
  let W := pairWeight f a b c d
  let T : Fin p → Fin q → ℝ :=
    fun i j ↦ W i j / (((N' + i.val : ℕ) : ℝ) * ((1 + j.val : ℕ) : ℝ))
  let Jhead : Finset (Fin q) := Finset.univ.filter (fun j ↦ j.val < M - 1)
  let Jtail : Finset (Fin q) := Finset.univ.filter (fun j ↦ M - 1 ≤ j.val)
  have hdisj : Disjoint Jhead Jtail := Finset.disjoint_left.mpr fun j h1 h2 ↦ by
    simp only [Jhead, Jtail, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    omega
  have hunion : Jhead ∪ Jtail = Finset.univ := by
    ext j
    simp only [Jhead, Jtail, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      iff_true]
    exact lt_or_ge j.val (M - 1)
  have hsplit : weightedHarmonicSum2D N' 1 W =
      (∑ j ∈ Jhead, ∑ i : Fin p, T i j) + ∑ j ∈ Jtail, ∑ i : Fin p, T i j := by
    rw [weightedHarmonicSum2D_def, Finset.sum_comm, ← hunion, Finset.sum_union hdisj]
  have hhead_le : (∑ j ∈ Jhead, ∑ i : Fin p, T i j) < ε / 2 := by
    let S0 := (shiftedIndexSetVariation (fun _ ↦ harmonicSeq) {0} 0 N' f).toReal
    have hrow : ∀ j ∈ Jhead,
        (∑ i : Fin p, T i j) ≤ (1 / ((j.val + 1 : ℕ) : ℝ)) * (2 * S0) := fun j _ ↦ by
      have hfactor : (∑ i : Fin p, T i j) =
          (1 / ((j.val + 1 : ℕ) : ℝ)) *
            ∑ i : Fin p, W i j / ((N' + i.val : ℕ) : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp only [T]
        have hj1 : ((1 + j.val : ℕ) : ℝ) = ((j.val + 1 : ℕ) : ℝ) := by
          exact_mod_cast Nat.add_comm 1 j.val
        rw [hj1, div_mul_eq_div_div, mul_comm, one_div, div_eq_mul_inv]
      rw [hfactor]
      exact mul_le_mul_of_nonneg_left (pairWeight_row_sum_le f hf hN'1 ha hc j) (by positivity)
    have hsum_head : (∑ j ∈ Jhead, ∑ i : Fin p, T i j) ≤
        (∑ j ∈ Jhead, 1 / ((j.val + 1 : ℕ) : ℝ)) * (2 * S0) := by
      calc
        _ ≤ ∑ j ∈ Jhead, (1 / ((j.val + 1 : ℕ) : ℝ)) * (2 * S0) := Finset.sum_le_sum hrow
        _ = _ := (Finset.sum_mul _ _ _).symm
    have hrange : (∑ j ∈ Jhead, 1 / ((j.val + 1 : ℕ) : ℝ)) ≤ H := by
      rw [← Finset.sum_image (f := fun k : ℕ ↦ 1 / ((k + 1 : ℕ) : ℝ))
        (fun i _ j _ hij ↦ Fin.ext hij)]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ by positivity)
      intro k hk
      rcases Finset.mem_image.mp hk with ⟨j, hj, rfl⟩
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
    have hmul : (∑ j ∈ Jhead, 1 / ((j.val + 1 : ℕ) : ℝ)) * (2 * S0) ≤ H * (2 * S0) :=
      mul_le_mul_of_nonneg_right hrange (mul_nonneg (by norm_num) ENNReal.toReal_nonneg)
    exact (hsum_head.trans hmul).trans_lt hN'lt
  let ey := Jtail.orderEmbOfFin rfl
  let c' : Fin Jtail.card → ℝ := fun t ↦ c (ey t)
  let d' : Fin Jtail.card → ℝ := fun t ↦ d (ey t)
  have hc' : IsTorusIntervalFamily Jtail.card c' d' := hc.restrict Jtail
  have htail_le : (∑ j ∈ Jtail, ∑ i : Fin p, T i j) ≤
      weightedHarmonicSum2D N M (pairWeight f a b c' d') := by
    have himg : Jtail = Finset.univ.image ey := by
      ext j
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨fun hj ↦ by
          have hj' : j ∈ (Jtail : Set (Fin q)) := Finset.mem_coe.mpr hj
          rwa [← Finset.range_orderEmbOfFin Jtail rfl] at hj',
        fun ⟨t, ht⟩ ↦ ht ▸ Finset.orderEmbOfFin_mem Jtail rfl t⟩
    conv_lhs => rw [himg, Finset.sum_image (fun _ _ _ _ h ↦ ey.injective h), Finset.sum_comm]
    rw [weightedHarmonicSum2D_def]
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun t _ ↦ ?_
    have hge : M - 1 + t.val ≤ (ey t).val :=
      emb_ge_add (fun j hj ↦ (Finset.mem_filter.mp hj).2) t
    have hden_pos : 0 < ((N + i.val : ℕ) : ℝ) * ((M + t.val : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_pos (by omega : 0 < N + i.val) (by omega : 0 < M + t.val)
    have hden_le : ((N + i.val : ℕ) : ℝ) * ((M + t.val : ℕ) : ℝ) ≤
        ((N' + i.val : ℕ) : ℝ) * ((1 + (ey t).val : ℕ) : ℝ) := by
      have h1 : ((N + i.val : ℕ) : ℝ) ≤ ((N' + i.val : ℕ) : ℝ) := by
        exact_mod_cast (by omega : N + i.val ≤ N' + i.val)
      have h2 : ((M + t.val : ℕ) : ℝ) ≤ ((1 + (ey t).val : ℕ) : ℝ) := by
        exact_mod_cast (by omega : M + t.val ≤ 1 + (ey t).val)
      exact mul_le_mul h1 h2 (by positivity) (by positivity)
    exact div_le_div_of_nonneg_left (pairWeight_nonneg f a b c d i (ey t)) hden_pos hden_le
  refine ⟨p, Jtail.card, a, b, c', d', ha, hc', ?_⟩
  rw [hsplit] at hsum
  linarith

/-! ## Inductive Prefix Disjointification and Planar Mixed Continuity -/

private theorem disjointFromFamily_append_left {m₁ m₂ m : ℕ}
    {a₁ b₁ : Fin m₁ → ℝ} {a₂ b₂ : Fin m₂ → ℝ} {a b : Fin m → ℝ}
    (h₁ : DisjointFromFamily a₁ b₁ a b) (h₂ : DisjointFromFamily a₂ b₂ a b) :
    DisjointFromFamily (Fin.append a₁ a₂) (Fin.append b₁ b₂) a b := by
  rw [disjointFromFamily_iff] at h₁ h₂ ⊢
  intro i j
  refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i
  · simpa [Fin.append_left] using h₁ i₁ j
  · simpa [Fin.append_right] using h₂ i₂ j

private theorem disjointFromFamily_restrict_right {m₀ m : ℕ}
    {a₀ b₀ : Fin m₀ → ℝ} {a b : Fin m → ℝ}
    (h : DisjointFromFamily a₀ b₀ a b) (S : Finset (Fin m)) :
    DisjointFromFamily a₀ b₀
      (fun r ↦ a (S.orderEmbOfFin rfl r)) (fun r ↦ b (S.orderEmbOfFin rfl r)) :=
  disjointFromFamily_iff.mpr fun i r ↦ (disjointFromFamily_iff.mp h) i (S.orderEmbOfFin rfl r)

private theorem crossing_x_sum_le {f : (Fin 2 → ℝ) → ℝ} (hf : f ∈ BVH 2)
    {C : ℝ} (hC : (totalVariationIso 2 harmonicSeq f).toReal ≤ C)
    {n p p_n q_n : ℕ} (hn : 1 ≤ n)
    {a' b' : Fin p → ℝ} {a_n b_n : Fin p_n → ℝ} {c_n d_n : Fin q_n → ℝ}
    (ha_n : IsTorusIntervalFamily p_n a_n b_n) (hc_n : IsTorusIntervalFamily q_n c_n d_n) :
    (∑ i ∈ crossingSet a' b' a_n b_n, ∑ j : Fin q_n,
      pairWeight f a_n b_n c_n d_n i j /
        (((n + i.val : ℕ) : ℝ) * ((n + j.val : ℕ) : ℝ))) ≤
      (2 * (p : ℝ)) * (2 * C / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hC0 : 0 ≤ C := ENNReal.toReal_nonneg.trans hC
  have hrow : ∀ i ∈ crossingSet a' b' a_n b_n,
      (∑ j : Fin q_n, pairWeight f a_n b_n c_n d_n i j /
        (((n + i.val : ℕ) : ℝ) * ((n + j.val : ℕ) : ℝ))) ≤ 2 * C / (n : ℝ) := fun i _ ↦ by
    have hfactor :
        (∑ j : Fin q_n, pairWeight f a_n b_n c_n d_n i j /
          (((n + i.val : ℕ) : ℝ) * ((n + j.val : ℕ) : ℝ))) =
        (1 / ((n + i.val : ℕ) : ℝ)) *
          ∑ j : Fin q_n, pairWeight f a_n b_n c_n d_n i j / ((n + j.val : ℕ) : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    have hcol :
        (∑ j : Fin q_n, pairWeight f a_n b_n c_n d_n i j / ((n + j.val : ℕ) : ℝ)) ≤ 2 * C := by
      have h1 := pairWeight_col_sum_le f hf hn ha_n hc_n i
      have h2 : (shiftedIndexSetVariation (fun _ ↦ harmonicSeq) {1} 1 n f).toReal ≤ C :=
        (ENNReal.toReal_mono (totalVariationIso_lt_top hf).ne
          (shiftedIndexSetVariation_le_totalVariationIso
            (Finset.singleton_nonempty 1) 1 hn)).trans hC
      linarith
    have hinv : (1 / ((n + i.val : ℕ) : ℝ)) ≤ 1 / (n : ℝ) :=
      one_div_le_one_div_of_le hn_pos (by exact_mod_cast Nat.le_add_right n i.val)
    rw [hfactor]
    calc
      (1 / ((n + i.val : ℕ) : ℝ)) *
          ∑ j : Fin q_n, pairWeight f a_n b_n c_n d_n i j / ((n + j.val : ℕ) : ℝ)
        ≤ (1 / (n : ℝ)) * (2 * C) :=
          mul_le_mul hinv hcol
            (Finset.sum_nonneg fun j _ ↦ div_nonneg (pairWeight_nonneg _ _ _ _ _ _ _)
              (by positivity))
            (by positivity)
      _ = 2 * C / (n : ℝ) := by ring
  have hcard : ((crossingSet a' b' a_n b_n).card : ℝ) ≤ 2 * (p : ℝ) := by
    exact_mod_cast card_crossingSet_le a' b' ha_n
  calc
    _ ≤ ∑ _i ∈ crossingSet a' b' a_n b_n, (2 * C / (n : ℝ)) := Finset.sum_le_sum hrow
    _ = ((crossingSet a' b' a_n b_n).card : ℝ) * (2 * C / (n : ℝ)) := by simp
    _ ≤ (2 * (p : ℝ)) * (2 * C / (n : ℝ)) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)

private theorem crossing_y_sum_le {f : (Fin 2 → ℝ) → ℝ} (hf : f ∈ BVH 2)
    {C : ℝ} (hC : (totalVariationIso 2 harmonicSeq f).toReal ≤ C)
    {n p_n q q_n : ℕ} (hn : 1 ≤ n)
    {a_n b_n : Fin p_n → ℝ} {c' d' : Fin q → ℝ} {c_n d_n : Fin q_n → ℝ}
    (ha_n : IsTorusIntervalFamily p_n a_n b_n) (hc_n : IsTorusIntervalFamily q_n c_n d_n)
    (Nx : Finset (Fin p_n)) :
    (∑ i ∈ Nx, ∑ j ∈ crossingSet c' d' c_n d_n,
      pairWeight f a_n b_n c_n d_n i j /
        (((n + i.val : ℕ) : ℝ) * ((n + j.val : ℕ) : ℝ))) ≤
      (2 * (q : ℝ)) * (2 * C / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hC0 : 0 ≤ C := ENNReal.toReal_nonneg.trans hC
  have hsub :
      (∑ i ∈ Nx, ∑ j ∈ crossingSet c' d' c_n d_n,
        pairWeight f a_n b_n c_n d_n i j /
          (((n + i.val : ℕ) : ℝ) * ((n + j.val : ℕ) : ℝ))) ≤
      ∑ j ∈ crossingSet c' d' c_n d_n, ∑ i : Fin p_n,
        pairWeight f a_n b_n c_n d_n i j /
          (((n + i.val : ℕ) : ℝ) * ((n + j.val : ℕ) : ℝ)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun j _ ↦ Finset.sum_le_univ_sum_of_nonneg fun i ↦ ?_
    exact div_nonneg (pairWeight_nonneg _ _ _ _ _ _ _) (by positivity)
  have hcol : ∀ j ∈ crossingSet c' d' c_n d_n,
      (∑ i : Fin p_n, pairWeight f a_n b_n c_n d_n i j /
        (((n + i.val : ℕ) : ℝ) * ((n + j.val : ℕ) : ℝ))) ≤ 2 * C / (n : ℝ) := fun j _ ↦ by
    have hfactor :
        (∑ i : Fin p_n, pairWeight f a_n b_n c_n d_n i j /
          (((n + i.val : ℕ) : ℝ) * ((n + j.val : ℕ) : ℝ))) =
        (1 / ((n + j.val : ℕ) : ℝ)) *
          ∑ i : Fin p_n, pairWeight f a_n b_n c_n d_n i j / ((n + i.val : ℕ) : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    have hrow :
        (∑ i : Fin p_n, pairWeight f a_n b_n c_n d_n i j / ((n + i.val : ℕ) : ℝ)) ≤ 2 * C := by
      have h1 := pairWeight_row_sum_le f hf hn ha_n hc_n j
      have h2 : (shiftedIndexSetVariation (fun _ ↦ harmonicSeq) {0} 0 n f).toReal ≤ C :=
        (ENNReal.toReal_mono (totalVariationIso_lt_top hf).ne
          (shiftedIndexSetVariation_le_totalVariationIso
            (Finset.singleton_nonempty 0) 0 hn)).trans hC
      linarith
    have hinv : (1 / ((n + j.val : ℕ) : ℝ)) ≤ 1 / (n : ℝ) :=
      one_div_le_one_div_of_le hn_pos (by exact_mod_cast Nat.le_add_right n j.val)
    rw [hfactor]
    calc
      (1 / ((n + j.val : ℕ) : ℝ)) *
          ∑ i : Fin p_n, pairWeight f a_n b_n c_n d_n i j / ((n + i.val : ℕ) : ℝ)
        ≤ (1 / (n : ℝ)) * (2 * C) :=
          mul_le_mul hinv hrow
            (Finset.sum_nonneg fun i _ ↦ div_nonneg (pairWeight_nonneg _ _ _ _ _ _ _)
              (by positivity))
            (by positivity)
      _ = 2 * C / (n : ℝ) := by ring
  have hcard : ((crossingSet c' d' c_n d_n).card : ℝ) ≤ 2 * (q : ℝ) := by
    exact_mod_cast card_crossingSet_le c' d' hc_n
  calc
    _ ≤ ∑ j ∈ crossingSet c' d' c_n d_n, ∑ i : Fin p_n,
          pairWeight f a_n b_n c_n d_n i j /
            (((n + i.val : ℕ) : ℝ) * ((n + j.val : ℕ) : ℝ)) := hsub
    _ ≤ ∑ _j ∈ crossingSet c' d' c_n d_n, (2 * C / (n : ℝ)) := Finset.sum_le_sum hcol
    _ = ((crossingSet c' d' c_n d_n).card : ℝ) * (2 * C / (n : ℝ)) := by simp
    _ ≤ (2 * (q : ℝ)) * (2 * C / (n : ℝ)) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)

private theorem disjointify_at_step {f : (Fin 2 → ℝ) → ℝ} (hf : f ∈ BVH 2)
    {C : ℝ} (hC : (totalVariationIso 2 harmonicSeq f).toReal ≤ C)
    {δ θ : ℝ} (hδ : 0 < δ)
    {R P Q p q p_n q_n n : ℕ} (hn : 1 ≤ n)
    {a b : Fin P → ℝ} {c d : Fin Q → ℝ}
    {a' b' : Fin p → ℝ} {c' d' : Fin q → ℝ}
    (ha' : IsTorusIntervalFamily p a' b') (hc' : IsTorusIntervalFamily q c' d')
    (σx : Fin p → Fin R) (σy : Fin q → Fin R) (G : Finset (Fin R × Fin R))
    (hG : 2 * (R : ℝ) * (C / δ) < (G.card : ℝ))
    {a_n b_n : Fin p_n → ℝ} {c_n d_n : Fin q_n → ℝ}
    (ha_n : IsTorusIntervalFamily p_n a_n b_n) (hc_n : IsTorusIntervalFamily q_n c_n d_n)
    (hdisj_a : DisjointFromFamily a b a_n b_n) (hdisj_c : DisjointFromFamily c d c_n d_n)
    (hcx_lt : (2 * (p : ℝ)) * (2 * C / (n : ℝ)) < δ)
    (hcy_lt : (2 * (q : ℝ)) * (2 * C / (n : ℝ)) < δ)
    (hgt : θ + 4 * δ < weightedHarmonicSum2D n n (pairWeight f a_n b_n c_n d_n)) :
    ∃ pair ∈ G, ∃ (p'' q'' : ℕ) (a'' b'' : Fin p'' → ℝ) (c'' d'' : Fin q'' → ℝ),
      IsTorusIntervalFamily p'' a'' b'' ∧ IsTorusIntervalFamily q'' c'' d'' ∧
      DisjointFromFamily a b a'' b'' ∧ DisjointFromFamily c d c'' d'' ∧
      DisjointFromFamily
        (fun r ↦ a' ((Finset.univ.filter (fun i ↦ σx i = pair.1)).orderEmbOfFin rfl r))
        (fun r ↦ b' ((Finset.univ.filter (fun i ↦ σx i = pair.1)).orderEmbOfFin rfl r))
        a'' b'' ∧
      DisjointFromFamily
        (fun t ↦ c' ((Finset.univ.filter (fun j ↦ σy j = pair.2)).orderEmbOfFin rfl t))
        (fun t ↦ d' ((Finset.univ.filter (fun j ↦ σy j = pair.2)).orderEmbOfFin rfl t))
        c'' d'' ∧
      θ < weightedHarmonicSum2D n n (pairWeight f a'' b'' c'' d'') := by
  let W := pairWeight f a_n b_n c_n d_n
  let T : Fin p_n → Fin q_n → ℝ :=
    fun i j ↦ W i j / (((n + i.val : ℕ) : ℝ) * ((n + j.val : ℕ) : ℝ))
  have hT_nn : ∀ i j, 0 ≤ T i j := fun i j ↦
    div_nonneg (pairWeight_nonneg _ _ _ _ _ _ _) (by positivity)
  let Cx := crossingSet a' b' a_n b_n
  let Cy := crossingSet c' d' c_n d_n
  let Nx := Finset.univ \ Cx
  let Ny := Finset.univ \ Cy
  have hW_bd : weightedHarmonicSum2D n n W ≤ C :=
    (weightedHarmonicSum2D_pair_le_total hf hn hn ha_n hc_n).trans hC
  have hsplit_x : weightedHarmonicSum2D n n W =
      (∑ i ∈ Cx, ∑ j : Fin q_n, T i j) + ∑ i ∈ Nx, ∑ j : Fin q_n, T i j := by
    rw [weightedHarmonicSum2D_def, ← Finset.sum_union disjoint_sdiff_self_right]
    congr 1; ext i; simp [Nx]
  have hsplit_y : (∑ i ∈ Nx, ∑ j : Fin q_n, T i j) =
      (∑ i ∈ Nx, ∑ j ∈ Cy, T i j) + ∑ i ∈ Nx, ∑ j ∈ Ny, T i j := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_union disjoint_sdiff_self_right]
    congr 1; ext j; simp [Ny]
  have hCx_lt : (∑ i ∈ Cx, ∑ j : Fin q_n, T i j) < δ :=
    (crossing_x_sum_le hf hC hn ha_n hc_n).trans_lt hcx_lt
  have hCy_lt : (∑ i ∈ Nx, ∑ j ∈ Cy, T i j) < δ :=
    (crossing_y_sum_le hf hC hn ha_n hc_n Nx).trans_lt hcy_lt
  have hNxNy : θ + 2 * δ < ∑ i ∈ Nx, ∑ j ∈ Ny, T i j := by
    rw [hsplit_x, hsplit_y] at hgt
    linarith
  let Bx : Fin R → Finset (Fin p_n) := colorBucket a' b' σx a_n b_n
  let By : Fin R → Finset (Fin q_n) := colorBucket c' d' σy c_n d_n
  let lossX : Fin R → ℝ := fun cx ↦ ∑ i ∈ Bx cx, ∑ j ∈ Ny, T i j
  let lossY : Fin R → ℝ := fun cy ↦ ∑ i ∈ Nx, ∑ j ∈ By cy, T i j
  have hx0 : ∀ cx, 0 ≤ lossX cx := fun _ ↦
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hT_nn i j
  have hy0 : ∀ cy, 0 ≤ lossY cy := fun _ ↦
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hT_nn i j
  have hxSum : ∑ cx : Fin R, lossX cx ≤ C := by
    have hdisj := pairwiseDisjoint_colorBucket ha' σx ha_n
    calc
      ∑ cx : Fin R, ∑ i ∈ Bx cx, ∑ j ∈ Ny, T i j
        = ∑ i ∈ Finset.univ.biUnion Bx, ∑ j ∈ Ny, T i j :=
          (Finset.sum_biUnion (fun c₁ hc₁ c₂ hc₂ hne ↦ hdisj hc₁ hc₂ hne)).symm
      _ ≤ ∑ i : Fin p_n, ∑ j ∈ Ny, T i j :=
          Finset.sum_le_univ_sum_of_nonneg fun i ↦ Finset.sum_nonneg fun j _ ↦ hT_nn i j
      _ ≤ ∑ i : Fin p_n, ∑ j : Fin q_n, T i j :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_univ_sum_of_nonneg fun j ↦ hT_nn i j
      _ = weightedHarmonicSum2D n n W := (weightedHarmonicSum2D_def n n W).symm
      _ ≤ C := hW_bd
  have hySum : ∑ cy : Fin R, lossY cy ≤ C := by
    have hdisj := pairwiseDisjoint_colorBucket hc' σy hc_n
    have hcomm : ∑ cy : Fin R, lossY cy = ∑ cy : Fin R, ∑ j ∈ By cy, ∑ i ∈ Nx, T i j :=
      Finset.sum_congr rfl fun cy _ ↦ Finset.sum_comm
    rw [hcomm]
    calc
      ∑ cy : Fin R, ∑ j ∈ By cy, ∑ i ∈ Nx, T i j
        = ∑ j ∈ Finset.univ.biUnion By, ∑ i ∈ Nx, T i j :=
          (Finset.sum_biUnion (fun c₁ hc₁ c₂ hc₂ hne ↦ hdisj hc₁ hc₂ hne)).symm
      _ ≤ ∑ j : Fin q_n, ∑ i ∈ Nx, T i j :=
          Finset.sum_le_univ_sum_of_nonneg fun j ↦ Finset.sum_nonneg fun i _ ↦ hT_nn i j
      _ ≤ ∑ j : Fin q_n, ∑ i : Fin p_n, T i j :=
          Finset.sum_le_sum fun j _ ↦ Finset.sum_le_univ_sum_of_nonneg fun i ↦ hT_nn i j
      _ = ∑ i : Fin p_n, ∑ j : Fin q_n, T i j := Finset.sum_comm
      _ = weightedHarmonicSum2D n n W := (weightedHarmonicSum2D_def n n W).symm
      _ ≤ C := hW_bd
  rcases pigeonhole_avoidance_2d G hx0 hy0 hδ hxSum hySum hG with
    ⟨pair, hpairG, hlossX, hlossY⟩
  let Sx_surv : Finset (Fin p_n) := Nx \ Bx pair.1
  let Sy_surv : Finset (Fin q_n) := Ny \ By pair.2
  have hBx_sub : Bx pair.1 ⊆ Nx := fun i hi ↦
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (mem_colorBucket_iff.mp hi).1⟩
  have hBy_sub : By pair.2 ⊆ Ny := fun j hj ↦
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (mem_colorBucket_iff.mp hj).1⟩
  have hsurv_x : (∑ i ∈ Nx, ∑ j ∈ Ny, T i j) =
      lossX pair.1 + ∑ i ∈ Sx_surv, ∑ j ∈ Ny, T i j := by
    have hun : Bx pair.1 ∪ Sx_surv = Nx := Finset.union_sdiff_of_subset hBx_sub
    conv_lhs => rw [← hun, Finset.sum_union disjoint_sdiff_self_right]
  have hsurv_y : (∑ i ∈ Sx_surv, ∑ j ∈ Ny, T i j) =
      (∑ i ∈ Sx_surv, ∑ j ∈ By pair.2, T i j) + ∑ i ∈ Sx_surv, ∑ j ∈ Sy_surv, T i j := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hun : By pair.2 ∪ Sy_surv = Ny := Finset.union_sdiff_of_subset hBy_sub
    conv_lhs => rw [← hun, Finset.sum_union disjoint_sdiff_self_right]
  have hrem_y : (∑ i ∈ Sx_surv, ∑ j ∈ By pair.2, T i j) ≤ lossY pair.2 := by
    refine Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset ?_
    intro i _ _; exact Finset.sum_nonneg fun j _ ↦ hT_nn i j
  have hsurv_gt : θ < ∑ i ∈ Sx_surv, ∑ j ∈ Sy_surv, T i j := by linarith
  let ex := Sx_surv.orderEmbOfFin rfl
  let ey := Sy_surv.orderEmbOfFin rfl
  let a'' : Fin Sx_surv.card → ℝ := fun r ↦ a_n (ex r)
  let b'' : Fin Sx_surv.card → ℝ := fun r ↦ b_n (ex r)
  let c'' : Fin Sy_surv.card → ℝ := fun t ↦ c_n (ey t)
  let d'' : Fin Sy_surv.card → ℝ := fun t ↦ d_n (ey t)
  have hrestrict := weightedHarmonicSum2D_restrict_ge hn hn (W := W)
    (pairWeight_nonneg f a_n b_n c_n d_n) Sx_surv Sy_surv
  exact ⟨pair, hpairG, Sx_surv.card, Sy_surv.card, a'', b'', c'', d'',
    ha_n.restrict Sx_surv, hc_n.restrict Sy_surv,
    disjointFromFamily_restrict_right hdisj_a Sx_surv,
    disjointFromFamily_restrict_right hdisj_c Sy_surv,
    disjointFromFamily_colorSdiff a' b' σx a_n b_n pair.1,
    disjointFromFamily_colorSdiff c' d' σy c_n d_n pair.2,
    hsurv_gt.trans_le hrestrict⟩

private def GoodPairPrefix (f : (Fin 2 → ℝ) → ℝ) (ε : ℝ) (s : ℕ) : Prop :=
  ∃ (P Q : ℕ) (a b : Fin P → ℝ) (c d : Fin Q → ℝ),
    IsTorusIntervalFamily P a b ∧ IsTorusIntervalFamily Q c d ∧
    (ε / 16) * (s : ℝ) ≤ weightedHarmonicSum2D 1 1 (pairWeight f a b c d) ∧
    ∀ N M : ℕ, 1 ≤ N → 1 ≤ M →
      ∃ (p q : ℕ) (a' b' : Fin p → ℝ) (c' d' : Fin q → ℝ),
        IsTorusIntervalFamily p a' b' ∧ IsTorusIntervalFamily q c' d' ∧
        DisjointFromFamily a b a' b' ∧ DisjointFromFamily c d c' d' ∧
        ε / 4 + ε / (4 : ℝ) ^ (s + 1) < weightedHarmonicSum2D N M (pairWeight f a' b' c' d')

private theorem goodPairPrefix_zero {f : (Fin 2 → ℝ) → ℝ} (hf : f ∈ BVH 2)
    (hslice0 :
      Tendsto (fun n : ℕ ↦ shiftedIndexSetVariation (fun _ ↦ harmonicSeq) {0} 0 n f)
        atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε)
    (hgt : ∀ n : ℕ, 1 ≤ n →
      ε < (shiftedIndexSetVariation (fun _ ↦ harmonicSeq) {0, 1} 0 n f).toReal) :
    GoodPairPrefix f ε 0 := by
  refine ⟨0, 0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0,
    isTorusIntervalFamily_zero _ _, isTorusIntervalFamily_zero _ _, ?_, ?_⟩
  · simp [weightedHarmonicSum2D_nonneg]
  · intro N M hN hM
    rcases tailPush_pair hf hslice0 hε hgt hN hM with
      ⟨p, q, a', b', c', d', ha', hc', hsum⟩
    refine ⟨p, q, a', b', c', d', ha', hc',
      disjointFromFamily_iff.mpr (fun i _ ↦ Fin.elim0 i),
      disjointFromFamily_iff.mpr (fun i _ ↦ Fin.elim0 i), ?_⟩
    have hconst : ε / 4 + ε / (4 : ℝ) ^ (0 + 1) = ε / 2 := by ring
    rwa [hconst]

private theorem exists_freq_of_forall_ge {ι : Type*} (G : Finset ι) (P : ι → ℕ → Prop)
    (n₀ : ℕ) (h : ∀ n : ℕ, n₀ ≤ n → ∃ x ∈ G, P x n) :
    ∃ x ∈ G, ∀ K : ℕ, ∃ n : ℕ, K ≤ n ∧ P x n := by
  classical
  by_contra hcon
  push Not at hcon
  let Kof : ι → ℕ := fun x ↦ if hx : x ∈ G then Classical.choose (hcon x hx) else 0
  let M : ℕ := max n₀ (G.sup Kof)
  rcases h M (le_max_left n₀ _) with ⟨x, hxG, hxM⟩
  have hKle : Kof x ≤ M := (Finset.le_sup hxG).trans (le_max_right n₀ _)
  have hspec : ∀ n : ℕ, Kof x ≤ n → ¬ P x n := by
    have h0 := Classical.choose_spec (hcon x hxG)
    simpa [Kof, hxG] using h0
  exact hspec M hKle hxM

private theorem goodPairPrefix_succ {f : (Fin 2 → ℝ) → ℝ} (hf : f ∈ BVH 2)
    {ε : ℝ} (hε : 0 < ε) (s : ℕ) (hs : GoodPairPrefix f ε s) :
    GoodPairPrefix f ε (s + 1) := by
  rcases hs with ⟨P, Q, a, b, c, d, ha, hc, hsum_s, hnext⟩
  let C : ℝ := (totalVariationIso 2 harmonicSeq f).toReal + 1
  have hC_ge : (totalVariationIso 2 harmonicSeq f).toReal ≤ C := by dsimp [C]; linarith
  have hC_pos : 0 < C := by
    dsimp [C]; linarith [ENNReal.toReal_nonneg (a := totalVariationIso 2 harmonicSeq f)]
  let Ns : ℕ := P + 1
  let Ms : ℕ := Q + 1
  have hNs : 1 ≤ Ns := Nat.succ_pos P
  have hMs : 1 ≤ Ms := Nat.succ_pos Q
  let δ : ℝ := ε / (4 : ℝ) ^ (s + 3)
  have hδ : 0 < δ := by positivity
  let R : ℕ := Nat.ceil (4 * C * (2 * C / δ + 1) / (ε / 4)) + 1
  have hR : 1 ≤ R := Nat.succ_pos _
  have hR_pos : (0 : ℝ) < R := by exact_mod_cast hR
  have hR_ineq : 2 * (R : ℝ) * (C / δ) < ((R : ℝ) ^ 2 * (ε / 4)) / (2 * C) := by
    have hceil : 4 * C * (2 * C / δ + 1) / (ε / 4) < (R : ℝ) :=
      lt_of_le_of_lt (Nat.le_ceil _) (by dsimp [R]; push_cast; linarith)
    have h1 : 4 * C * (2 * C / δ + 1) < (R : ℝ) * (ε / 4) :=
      (div_lt_iff₀ (by positivity : 0 < ε / 4)).mp hceil
    have h2 : 4 * C * (2 * C / δ) < (R : ℝ) * (ε / 4) := by
      have : 4 * C * (2 * C / δ) < 4 * C * (2 * C / δ + 1) := by nlinarith
      linarith
    have h3 : 4 * C * (C / δ) * (R : ℝ) < (R : ℝ) ^ 2 * (ε / 4) := by
      have hlt : 4 * C * (C / δ) < 4 * C * (2 * C / δ) := by
        rw [show 4 * C * (2 * C / δ) = 2 * (4 * C * (C / δ)) by ring]
        linarith [mul_pos (by positivity : (0 : ℝ) < 4 * C) (div_pos hC_pos hδ)]
      nlinarith
    rw [lt_div_iff₀ (by positivity : 0 < 2 * C)]
    nlinarith
  rcases hnext (R * Ns) (R * Ms) (Nat.mul_pos hR hNs) (Nat.mul_pos hR hMs) with
    ⟨p, q, a', b', c', d', ha', hc', hdisj_a', hdisj_c', hgt'⟩
  have hgt_eps4 : ε / 4 < weightedHarmonicSum2D (R * Ns) (R * Ms) (pairWeight f a' b' c' d') := by
    have hpos : 0 < ε / (4 : ℝ) ^ (s + 1) := by positivity
    linarith
  have hbd : ∀ (Tx : Finset (Fin p)) (Ty : Finset (Fin q)),
      weightedHarmonicSum2D Ns Ms
        (fun r t ↦ pairWeight f a' b' c' d' (Tx.orderEmbOfFin rfl r) (Ty.orderEmbOfFin rfl t)) ≤
        C := fun Tx Ty ↦
    (weightedHarmonicSum2D_pair_le_total hf hNs hMs (ha'.restrict Tx) (hc'.restrict Ty)).trans
      hC_ge
  rcases coloring_selection_2d hNs hMs hR (pairWeight_nonneg f a' b' c' d')
    (by positivity : 0 < ε / 4) hC_pos hgt_eps4 hbd with ⟨σx, σy, G, hG_wt, hG_card⟩
  have hG_avoid : 2 * (R : ℝ) * (C / δ) < (G.card : ℝ) := hR_ineq.trans_le hG_card
  let n₀ : ℕ := Nat.ceil (4 * C * ((p : ℝ) + (q : ℝ) + 1) / δ) + 1
  have hn₀ : 1 ≤ n₀ := Nat.succ_pos _
  let θ : ℝ := ε / 4 + ε / (4 : ℝ) ^ (s + 2)
  have hstep_n : ∀ n : ℕ, n₀ ≤ n → ∃ pair ∈ G,
      ∃ (p'' q'' : ℕ) (a'' b'' : Fin p'' → ℝ) (c'' d'' : Fin q'' → ℝ),
        IsTorusIntervalFamily p'' a'' b'' ∧ IsTorusIntervalFamily q'' c'' d'' ∧
        DisjointFromFamily a b a'' b'' ∧ DisjointFromFamily c d c'' d'' ∧
        DisjointFromFamily
          (fun r ↦ a' ((Finset.univ.filter (fun i ↦ σx i = pair.1)).orderEmbOfFin rfl r))
          (fun r ↦ b' ((Finset.univ.filter (fun i ↦ σx i = pair.1)).orderEmbOfFin rfl r))
          a'' b'' ∧
        DisjointFromFamily
          (fun t ↦ c' ((Finset.univ.filter (fun j ↦ σy j = pair.2)).orderEmbOfFin rfl t))
          (fun t ↦ d' ((Finset.univ.filter (fun j ↦ σy j = pair.2)).orderEmbOfFin rfl t))
          c'' d'' ∧
        θ < weightedHarmonicSum2D n n (pairWeight f a'' b'' c'' d'') := by
    intro n hn_ge
    have hn1 : 1 ≤ n := hn₀.trans hn_ge
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
    have hn_ceil : 4 * C * ((p : ℝ) + (q : ℝ) + 1) / δ < (n : ℝ) := by
      have h1 : 4 * C * ((p : ℝ) + (q : ℝ) + 1) / δ < (n₀ : ℝ) :=
        lt_of_le_of_lt (Nat.le_ceil _) (by dsimp [n₀]; push_cast; linarith)
      have h2 : (n₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge
      linarith
    have hmul_n : 4 * C * ((p : ℝ) + (q : ℝ) + 1) < (n : ℝ) * δ :=
      (div_lt_iff₀ hδ).mp hn_ceil
    have hcx_lt : (2 * (p : ℝ)) * (2 * C / (n : ℝ)) < δ := by
      rw [show (2 * (p : ℝ)) * (2 * C / (n : ℝ)) = 4 * C * (p : ℝ) / (n : ℝ) by ring,
        div_lt_iff₀ hn_pos]
      have : 4 * C * (p : ℝ) < 4 * C * ((p : ℝ) + (q : ℝ) + 1) := by nlinarith
      linarith
    have hcy_lt : (2 * (q : ℝ)) * (2 * C / (n : ℝ)) < δ := by
      rw [show (2 * (q : ℝ)) * (2 * C / (n : ℝ)) = 4 * C * (q : ℝ) / (n : ℝ) by ring,
        div_lt_iff₀ hn_pos]
      have : 4 * C * (q : ℝ) < 4 * C * ((p : ℝ) + (q : ℝ) + 1) := by nlinarith
      linarith
    rcases hnext n n hn1 hn1 with ⟨p_n, q_n, a_n, b_n, c_n, d_n, ha_n, hc_n, hda_n, hdc_n, hgt_n⟩
    have hθ_lt : θ + 4 * δ < weightedHarmonicSum2D n n (pairWeight f a_n b_n c_n d_n) := by
      have heq : θ + 4 * δ = ε / 4 + 2 * (ε / (4 : ℝ) ^ (s + 2)) := by
        dsimp only [θ, δ]
        rw [show s + 3 = (s + 2) + 1 by omega, pow_succ]
        ring
      have hpow : 2 * (ε / (4 : ℝ) ^ (s + 2)) < ε / (4 : ℝ) ^ (s + 1) := by
        rw [show s + 2 = (s + 1) + 1 by omega, pow_succ]
        have hpos : 0 < ε / (4 : ℝ) ^ (s + 1) := by positivity
        linarith [show 2 * (ε / ((4 : ℝ) ^ (s + 1) * 4)) = (ε / (4 : ℝ) ^ (s + 1)) / 2 by ring]
      linarith
    exact disjointify_at_step hf hC_ge hδ hn1 ha' hc' σx σy G hG_avoid ha_n hc_n hda_n hdc_n
      hcx_lt hcy_lt hθ_lt
  rcases exists_freq_of_forall_ge G
    (fun pair n ↦ ∃ (p'' q'' : ℕ) (a'' b'' : Fin p'' → ℝ) (c'' d'' : Fin q'' → ℝ),
      IsTorusIntervalFamily p'' a'' b'' ∧ IsTorusIntervalFamily q'' c'' d'' ∧
      DisjointFromFamily a b a'' b'' ∧ DisjointFromFamily c d c'' d'' ∧
      DisjointFromFamily
        (fun r ↦ a' ((Finset.univ.filter (fun i ↦ σx i = pair.1)).orderEmbOfFin rfl r))
        (fun r ↦ b' ((Finset.univ.filter (fun i ↦ σx i = pair.1)).orderEmbOfFin rfl r))
        a'' b'' ∧
      DisjointFromFamily
        (fun t ↦ c' ((Finset.univ.filter (fun j ↦ σy j = pair.2)).orderEmbOfFin rfl t))
        (fun t ↦ d' ((Finset.univ.filter (fun j ↦ σy j = pair.2)).orderEmbOfFin rfl t))
        c'' d'' ∧
      θ < weightedHarmonicSum2D n n (pairWeight f a'' b'' c'' d''))
    n₀ hstep_n with ⟨pair, hpairG, hfreq⟩
  let Sx := Finset.univ.filter (fun i : Fin p ↦ σx i = pair.1)
  let Sy := Finset.univ.filter (fun j : Fin q ↦ σy j = pair.2)
  let ex := Sx.orderEmbOfFin rfl
  let ey := Sy.orderEmbOfFin rfl
  let B' : Fin Sx.card → ℝ := fun r ↦ a' (ex r)
  let B'' : Fin Sx.card → ℝ := fun r ↦ b' (ex r)
  let C' : Fin Sy.card → ℝ := fun t ↦ c' (ey t)
  let C'' : Fin Sy.card → ℝ := fun t ↦ d' (ey t)
  refine ⟨P + Sx.card, Q + Sy.card, Fin.append a B', Fin.append b B'',
    Fin.append c C', Fin.append d C'',
    IsTorusIntervalFamily.append ha (ha'.restrict Sx)
      (disjointFromFamily_restrict_right hdisj_a' Sx),
    IsTorusIntervalFamily.append hc (hc'.restrict Sy)
      (disjointFromFamily_restrict_right hdisj_c' Sy),
    ?_, ?_⟩
  · have hblk := weightedHarmonicSum2D_block_ge
      (pairWeight f (Fin.append a B') (Fin.append b B'') (Fin.append c C') (Fin.append d C''))
      (pairWeight_nonneg f _ _ _ _)
    have hleft :
        (fun i j ↦ pairWeight f (Fin.append a B') (Fin.append b B'')
          (Fin.append c C') (Fin.append d C'') (Fin.castAdd Sx.card i) (Fin.castAdd Sy.card j)) =
        pairWeight f a b c d := by
      ext i j
      simp only [pairWeight, Fin.append_left]
    have hright :
        (fun i j ↦ pairWeight f (Fin.append a B') (Fin.append b B'')
          (Fin.append c C') (Fin.append d C'') (Fin.natAdd P i) (Fin.natAdd Q j)) =
        pairWeight f B' B'' C' C'' := by
      ext i j
      simp only [pairWeight, Fin.append_right]
    rw [hleft, hright] at hblk
    have htail : ε / 16 ≤ weightedHarmonicSum2D Ns Ms (pairWeight f B' B'' C' C'') := by
      have hwt := hG_wt pair hpairG
      have heps : ε / 16 ≤ (ε / 4) / 2 := by linarith
      exact heps.trans hwt
    have hcast : ((s + 1 : ℕ) : ℝ) = (s : ℝ) + 1 := by push_cast; rfl
    rw [hcast]
    dsimp only [Ns, Ms] at htail
    linarith
  · intro N M hN hM
    rcases hfreq (max N M) with
      ⟨n, hn_max, p'', q'', a'', b'', c'', d'', ha'', hc'', hda, hdc, hdB, hdC, hgt''⟩
    have hnN : N ≤ n := (le_max_left N M).trans hn_max
    have hnM : M ≤ n := (le_max_right N M).trans hn_max
    have hanti := weightedHarmonicSum2D_anti hN hM hnN hnM (pairWeight_nonneg f a'' b'' c'' d'')
    refine ⟨p'', q'', a'', b'', c'', d'', ha'', hc'',
      disjointFromFamily_append_left hda hdB, disjointFromFamily_append_left hdc hdC, ?_⟩
    exact hgt''.trans_le hanti

private theorem tendsto_shiftedIndexSetVariation_pair_zero_of_slice_tendsto
    {f : (Fin 2 → ℝ) → ℝ} (hf : f ∈ BVH 2)
    (hslice0 :
      Tendsto (fun n : ℕ ↦ shiftedIndexSetVariation (fun _ ↦ harmonicSeq) {0} 0 n f)
        atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ shiftedIndexSetVariation (fun _ ↦ harmonicSeq) {0, 1} 0 n f)
      atTop (𝓝 0) := by
  by_contra hnot
  let u : ℕ → ℝ := fun k ↦
    (shiftedIndexSetVariation (fun _ ↦ harmonicSeq) {0, 1} 0 (k + 1) f).toReal
  have hu_anti : Antitone u := fun k₁ k₂ hle ↦
    ENNReal.toReal_mono
      (shiftedIndexSetVariation_lt_top hf (Finset.insert_nonempty 0 {1}) 0
        (Nat.succ_pos k₁)).ne
      (shiftedIndexSetVariation_anti (Nat.succ_pos k₁) (Nat.succ_le_succ hle) f)
  let L : ℝ := ⨅ k : ℕ, u k
  have hL_nn : 0 ≤ L := le_ciInf fun _ ↦ ENNReal.toReal_nonneg
  have hu_tendsto : Tendsto u atTop (𝓝 L) :=
    tendsto_atTop_ciInf hu_anti ⟨0, by rintro _ ⟨_, rfl⟩; exact ENNReal.toReal_nonneg⟩
  have hL_pos : 0 < L := by
    refine lt_of_le_of_ne hL_nn (fun h0 ↦ hnot ?_)
    have hu0 : Tendsto u atTop (𝓝 0) := by simpa [← h0] using hu_tendsto
    have henn : Tendsto (fun k : ℕ ↦
        shiftedIndexSetVariation (fun _ ↦ harmonicSeq) {0, 1} 0 (k + 1) f)
        atTop (𝓝 0) := by
      have hc := (ENNReal.continuous_ofReal.tendsto 0).comp hu0
      rw [ENNReal.ofReal_zero] at hc
      exact hc.congr fun k ↦ ENNReal.ofReal_toReal
        (shiftedIndexSetVariation_lt_top hf (Finset.insert_nonempty 0 {1}) 0
          (Nat.succ_pos k)).ne
    exact (tendsto_add_atTop_iff_nat 1).mp henn
  let ε : ℝ := L / 2
  have hε : 0 < ε := half_pos hL_pos
  have hgt : ∀ n : ℕ, 1 ≤ n →
      ε < (shiftedIndexSetVariation (fun _ ↦ harmonicSeq) {0, 1} 0 n f).toReal := fun n hn ↦ by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have hLle : L ≤ u k := ciInf_le ⟨0, by rintro _ ⟨_, rfl⟩; exact ENNReal.toReal_nonneg⟩ k
    dsimp only [ε]
    linarith
  have hpref : ∀ s : ℕ, GoodPairPrefix f ε s := fun s ↦ by
    induction s with
    | zero => exact goodPairPrefix_zero hf hslice0 hε hgt
    | succ s ih => exact goodPairPrefix_succ hf hε s ih
  let C : ℝ := (totalVariationIso 2 harmonicSeq f).toReal
  let K : ℕ := Nat.ceil (16 * C / ε) + 1
  rcases hpref K with ⟨P, Q, a, b, c, d, ha, hc, hsum, _⟩
  have hK : 16 * C / ε < (K : ℝ) :=
    lt_of_le_of_lt (Nat.le_ceil _) (by dsimp [K]; push_cast; linarith)
  have hC_lt : C < (ε / 16) * (K : ℝ) := by
    have := (div_lt_iff₀ hε).mp hK
    linarith
  have hle_C : weightedHarmonicSum2D 1 1 (pairWeight f a b c d) ≤ C :=
    weightedHarmonicSum2D_pair_le_total hf le_rfl le_rfl ha hc
  linarith

/-- Dragoshanskiĭ's 2D mixed-variation continuity theorem: if $f \in BV_H(T^2)$ has vanishing
shifted 1D harmonic variations along both coordinate slices, then its shifted mixed harmonic
variations over $\{0, 1\}$ converge to $0$ along either coordinate. -/
theorem tendsto_shiftedIndexSetVariation_pair_of_slice_tendsto
    {f : (Fin 2 → ℝ) → ℝ} (hf : f ∈ BVH 2)
    (hslice : ∀ i : Fin 2,
      Tendsto (fun n : ℕ ↦ shiftedIndexSetVariation (fun _ ↦ harmonicSeq) {i} i n f)
        atTop (𝓝 0))
    (k : Fin 2) :
    Tendsto (fun n : ℕ ↦ shiftedIndexSetVariation (fun _ ↦ harmonicSeq) {0, 1} k n f)
      atTop (𝓝 0) := by
  fin_cases k
  · exact tendsto_shiftedIndexSetVariation_pair_zero_of_slice_tendsto hf (hslice 0)
  · change Tendsto (fun n : ℕ ↦ shiftedIndexSetVariation (fun _ ↦ harmonicSeq) {0, 1} 1 n f)
      atTop (𝓝 0)
    have hswap := tendsto_shiftedIndexSetVariation_pair_zero_of_slice_tendsto
      (mem_bvH_swapFun hf)
      (by simpa only [shiftedIndexSetVariation_swapFun_zero] using hslice 1)
    simpa only [shiftedIndexSetVariation_swapFun_pair] using hswap

end LambdaVariation

end
end
