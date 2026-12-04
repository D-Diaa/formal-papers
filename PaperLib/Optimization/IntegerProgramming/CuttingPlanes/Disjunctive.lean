/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.IntegerProgramming.CuttingPlanes.LClosure

/-!
# Disjunctive, Split, Lift-and-Project, Mixed-Integer Chvátal, and Plus-Cut Closures

Disjunctive and cutting-plane closure operators on real coordinate spaces `ι → ℝ` in
`namespace PaperLib.Optimization.CuttingPlanes`, building on `lReduction` and `lClosure` from
`PaperLib.Optimization.IntegerProgramming.CuttingPlanes.LClosure`:

1. **Split closure**: for an integer normal `π : ι → ℤ` and threshold `π₀ : ℤ`, `splitStrip π π₀`
   is the closed convex strip `{x | π₀ ≤ π ⬝ᵥ x ≤ π₀ + 1}`, lattice-free on `mixedIntPoints I`
   whenever `π ≠ 0` and `π` is supported on `I` (`isLatticeFreeOn_splitStrip`). The split
   relaxation `splitRelaxation K π π₀` equals `lReduction (splitStrip π π₀) K` for `π ≠ 0`, and
   for convex `K` the split closure `splitClosure I K` coincides with `lClosure (splitFamily I) K`
   (`splitClosure_eq_lClosure`), preserves `K ∩ mixedIntPoints I`, and commutes with convex faces
   for both single-step and iterated closures `iterSplitClosure` (`splitClosure_convexFace`,
   `iterSplitClosure_convexFace`).
2. **Lift-and-project closure**: coordinate strips `lpStrip i = {x | 0 ≤ x i ∧ x i ≤ 1}` are
   lattice-free on `mixedIntPoints I` for `i ∈ I` (`isLatticeFreeOn_lpStrip`). Under the 0–1 box
   condition `∀ x ∈ K, ∀ i ∈ I, 0 ≤ x i ∧ x i ≤ 1`, `lpClosure I K` equals
   `lClosure (lpFamily I) K` (`lpClosure_eq_lClosure`), every iterated closure
   `iterLpClosure I k K` contains `mixedIntegerHull I K`
   (`mixedIntegerHull_subset_iterLpClosure`), and both `lpClosure` and `iterLpClosure` commute with
   convex faces (`lpClosure_convexFace`, `iterLpClosure_convexFace`).
3. **Mixed-integer Chvátal and `+`-cut closures**: `IsMixedIntChvatalIneq` and
   `mixedIntChvatalClosure` formalize nonnegative-multiplier Chvátal cuts supported on `I` for
   `A.halfspacePolyhedron b`, containing `mixedIntegerHull I (A.halfspacePolyhedron b)`
   (`mixedIntegerHull_subset_mixedIntChvatalClosure`). `plusCutExpr`, `IsPlusCut`, and
   `plusCutClosure` formalize `+`-cuts over `[0, 1]^ι` with `O(log |ι|)` auxiliary coordinates,
   containing `integerHull P` (`integerHull_subset_plusCutClosure`).
4. **Non-vacuity witnesses on `Fin 2 → ℝ`**: concrete convex polytope witnesses showing strict
   tightening and face commutation for `splitClosure`, `lpClosure`, `lpClosure_convexFace`, and
   `plusCutClosure`.

## Main declarations

- `splitStrip`, `mem_splitStrip_iff`, `convex_splitStrip`, `isClosed_splitStrip`,
  `interior_splitStrip`, `isLatticeFreeOn_splitStrip`
- `splitRelaxation`, `splitRelaxation_def`, `convex_splitRelaxation`,
  `splitRelaxation_subset_of_convex`, `splitRelaxation_zero`, `lReduction_splitStrip_eq`
- `splitFamily`, `mem_splitFamily_iff`, `isLatticeFreeOn_of_mem_splitFamily`
- `splitClosure`, `mem_splitClosure_iff`, `splitClosure_subset`,
  `convex_splitClosure`, `splitClosure_eq_iInter`, `splitClosure_eq_lClosure`,
  `splitClosure_inter_mixedIntPoints_eq`
- `iterSplitClosure`, `iterSplitClosure_zero`, `iterSplitClosure_succ`, `iterSplitClosure_subset`,
  `convex_iterSplitClosure`, `splitClosure_convexFace`, `iterSplitClosure_convexFace`
- `lpStrip`, `mem_lpStrip_iff`, `interior_lpStrip`, `isLatticeFreeOn_lpStrip`
- `lpFamily`, `mem_lpFamily_iff`
- `lpClosure`, `mem_lpClosure_iff`, `lpClosure_subset`, `convex_lpClosure`,
  `lpClosure_eq_iInter_of_nonempty`, `lReduction_lpStrip_eq`, `lpClosure_eq_lClosure`
- `iterLpClosure`, `iterLpClosure_zero`, `iterLpClosure_succ`, `iterLpClosure_subset`,
  `convex_iterLpClosure`, `mixedIntegerHull_subset_iterLpClosure`,
  `lpClosure_convexFace`, `iterLpClosure_convexFace`
- `IsMixedIntChvatalIneq`, `isMixedIntChvatalIneq_iff`,
  `mixedIntChvatalClosure`, `mem_mixedIntChvatalClosure_iff`,
  `mixedIntChvatalClosure_subset`, `convex_mixedIntChvatalClosure`,
  `mixedIntegerHull_subset_mixedIntChvatalClosure`
- `plusCutExpr`, `plusCutExpr_def`, `plusCutExpr_int_of_binary`, `IsPlusCut`,
  `isPlusCut_iff`, `plusCutClosure`, `mem_plusCutClosure_iff`,
  `plusCutClosure_subset`, `convex_plusCutClosure`, `integerHull_subset_plusCutClosure`
-/

public section

open Set
open scoped Matrix

namespace PaperLib.Optimization.CuttingPlanes

/-! ### Private Helpers -/

section Helpers

private def dotCLM {ι : Type*} [Fintype ι] (π : ι → ℤ) : StrongDual ℝ (ι → ℝ) :=
  ∑ i : ι, (π i : ℝ) • ContinuousLinearMap.proj i

private lemma dotCLM_apply {ι : Type*} [Fintype ι] (π : ι → ℤ) (x : ι → ℝ) :
    dotCLM π x = (fun i ↦ (π i : ℝ)) ⬝ᵥ x := by
  simp [dotCLM, dotProduct]

private lemma dotCLM_ne_zero {ι : Type*} [Fintype ι] {π : ι → ℤ} (hπ : π ≠ 0) :
    dotCLM π ≠ 0 := by
  classical
  intro h0; apply hπ; ext j
  have hsingle := DFunLike.congr_fun h0 (Pi.single j (1 : ℝ))
  have heval : (dotCLM π) (Pi.single j (1 : ℝ)) = (π j : ℝ) := by
    rw [dotCLM_apply, dotProduct_single, mul_one]
  rw [heval, zero_apply] at hsingle
  exact Int.cast_eq_zero.mp hsingle

private lemma dotProduct_intCast_of_mem_mixedIntPoints {ι : Type*} [Fintype ι] {I : Set ι}
    {π : ι → ℤ} (hsupp : ∀ j ∉ I, π j = 0) {x : ι → ℝ} (hx : x ∈ mixedIntPoints I) :
    ∃ k : ℤ, (fun j ↦ (π j : ℝ)) ⬝ᵥ x = (k : ℝ) := by
  classical
  have hxI := mem_mixedIntPoints_iff.mp hx
  let z : ι → ℤ := fun j ↦ if hj : j ∈ I then Classical.choose (hxI j hj) else 0
  refine ⟨∑ j : ι, π j * z j, ?_⟩
  simp only [dotProduct, Int.cast_sum, Int.cast_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj : j ∈ I
  · have hz : (z j : ℝ) = x j := by simpa [z, hj] using Classical.choose_spec (hxI j hj)
    rw [hz]
  · simp [hsupp j hj]

private lemma isConvexFace_inter_of_subset {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {K K' F : Set E} (hK' : Convex ℝ K') (hsub : K' ⊆ K) (hF : Set.IsConvexFace K F) :
    Set.IsConvexFace K' (K' ∩ F) := by
  rw [Set.isConvexFace_iff] at hF ⊢
  exact ⟨hK'.inter hF.1, inter_subset_left,
    fun x hx y hy z hz hseg ↦ ⟨hx, hF.2.2 (hsub hx) (hsub hy) hz.2 hseg⟩⟩

end Helpers

/-! ### 1. Split Closure -/

section SplitClosure

variable {ι : Type*} [Fintype ι]

/-- The split strip `{x | π₀ ≤ π ⬝ᵥ x ∧ π ⬝ᵥ x ≤ π₀ + 1}` associated with an integer vector
`π : ι → ℤ` and integer threshold `π₀ : ℤ`. -/
def splitStrip (π : ι → ℤ) (π₀ : ℤ) : Set (ι → ℝ) :=
  {x | (π₀ : ℝ) ≤ (fun i ↦ (π i : ℝ)) ⬝ᵥ x ∧ (fun i ↦ (π i : ℝ)) ⬝ᵥ x ≤ (π₀ : ℝ) + 1}


@[grind =]
lemma mem_splitStrip_iff {π : ι → ℤ} {π₀ : ℤ} {x : ι → ℝ} :
    x ∈ splitStrip π π₀ ↔
      (π₀ : ℝ) ≤ (fun i ↦ (π i : ℝ)) ⬝ᵥ x ∧ (fun i ↦ (π i : ℝ)) ⬝ᵥ x ≤ (π₀ : ℝ) + 1 := by
        exact Iff.rfl

private lemma splitStrip_eq_inter (π : ι → ℤ) (π₀ : ℤ) :
    splitStrip π π₀ =
      negSupportingHalfspace (dotCLM π) (π₀ : ℝ) ∩
        (dotCLM π).supportingHalfspace ((π₀ : ℝ) + 1) := by
  ext x
  simp only [mem_splitStrip_iff, mem_inter_iff, mem_negSupportingHalfspace_iff,
    ContinuousLinearMap.mem_supportingHalfspace_iff, dotCLM_apply]

/-- Every `splitStrip` is convex. -/
theorem convex_splitStrip (π : ι → ℤ) (π₀ : ℤ) : Convex ℝ (splitStrip π π₀) := by
  rw [splitStrip_eq_inter]
  exact (convex_negSupportingHalfspace _ _).inter ((dotCLM π).convex_supportingHalfspace _)

/-- Every `splitStrip` is closed. -/
theorem isClosed_splitStrip (π : ι → ℤ) (π₀ : ℤ) : IsClosed (splitStrip π π₀) := by
  rw [splitStrip_eq_inter]
  exact (isClosed_negSupportingHalfspace _ _).inter ((dotCLM π).isClosed_supportingHalfspace _)

/-- For nonzero `π : ι → ℤ`, the topological interior of `splitStrip π π₀` is the open strip
`{x | (π₀ : ℝ) < π ⬝ᵥ x ∧ π ⬝ᵥ x < (π₀ : ℝ) + 1}`. -/
theorem interior_splitStrip {π : ι → ℤ} (hπ : π ≠ 0) (π₀ : ℤ) :
    interior (splitStrip π π₀) =
      {x | (π₀ : ℝ) < (fun i ↦ (π i : ℝ)) ⬝ᵥ x ∧ (fun i ↦ (π i : ℝ)) ⬝ᵥ x < (π₀ : ℝ) + 1} := by
  have hdot : dotCLM π ≠ 0 := dotCLM_ne_zero hπ
  rw [splitStrip_eq_inter, interior_inter, interior_negSupportingHalfspace hdot (π₀ : ℝ),
    ContinuousLinearMap.interior_supportingHalfspace hdot ((π₀ : ℝ) + 1)]
  ext x; simp only [mem_inter_iff, mem_ofPred_eq, dotCLM_apply]

/-- A split strip `splitStrip π π₀` with `π ≠ 0` supported on `I` is lattice-free on
`mixedIntPoints I`. -/
theorem isLatticeFreeOn_splitStrip {I : Set ι} {π : ι → ℤ} (hπ : π ≠ 0)
    (hsupp : ∀ j ∉ I, π j = 0) (π₀ : ℤ) :
    Optimization.LatticeFree.IsLatticeFreeOn (mixedIntPoints I) (splitStrip π π₀) := by
  rw [Optimization.LatticeFree.isLatticeFreeOn_iff, interior_splitStrip hπ π₀, disjoint_left]
  rintro x ⟨hxlo, hxhi⟩ hxI
  obtain ⟨k, hk⟩ := dotProduct_intCast_of_mem_mixedIntPoints hsupp hxI
  rw [hk] at hxlo hxhi
  have hklo : π₀ < k := by exact_mod_cast hxlo
  have hkhi : k < π₀ + 1 := by exact_mod_cast hxhi
  omega

/-- The elementary split relaxation (split cut) of `K` associated with `(π, π₀)`. -/
def splitRelaxation (K : Set (ι → ℝ)) (π : ι → ℤ) (π₀ : ℤ) : Set (ι → ℝ) :=
  convexHull ℝ ((K ∩ {x | (fun i ↦ (π i : ℝ)) ⬝ᵥ x ≤ (π₀ : ℝ)}) ∪
    (K ∩ {x | (π₀ : ℝ) + 1 ≤ (fun i ↦ (π i : ℝ)) ⬝ᵥ x}))

lemma splitRelaxation_def (K : Set (ι → ℝ)) (π : ι → ℤ) (π₀ : ℤ) :
    splitRelaxation K π π₀ =
      convexHull ℝ ((K ∩ {x | (fun i ↦ (π i : ℝ)) ⬝ᵥ x ≤ (π₀ : ℝ)}) ∪
        (K ∩ {x | (π₀ : ℝ) + 1 ≤ (fun i ↦ (π i : ℝ)) ⬝ᵥ x})) := by rfl

/-- Every `splitRelaxation` is convex. -/
theorem convex_splitRelaxation (K : Set (ι → ℝ)) (π : ι → ℤ) (π₀ : ℤ) :
    Convex ℝ (splitRelaxation K π π₀) := convex_convexHull ℝ _

/-- For a convex set `K`, every split relaxation `splitRelaxation K π π₀` is contained in `K`. -/
theorem splitRelaxation_subset_of_convex {K : Set (ι → ℝ)} (hK : Convex ℝ K) (π : ι → ℤ)
    (π₀ : ℤ) : splitRelaxation K π π₀ ⊆ K :=
  convexHull_min (union_subset inter_subset_left inter_subset_left) hK

/-- For a convex set `K`, the zero-normal split relaxation `splitRelaxation K 0 π₀` leaves `K`
unchanged for every `π₀ : ℤ`. -/
theorem splitRelaxation_zero {K : Set (ι → ℝ)} (hK : Convex ℝ K) (π₀ : ℤ) :
    splitRelaxation K 0 π₀ = K := by
  have hunion :
      (K ∩ {x | (fun i ↦ ((0 : ι → ℤ) i : ℝ)) ⬝ᵥ x ≤ (π₀ : ℝ)}) ∪
        (K ∩ {x | (π₀ : ℝ) + 1 ≤ (fun i ↦ ((0 : ι → ℤ) i : ℝ)) ⬝ᵥ x}) = K := by
    rcases le_or_gt (0 : ℤ) π₀ with hnn | hneg
    · have h0 : (0 : ℝ) ≤ (π₀ : ℝ) := by exact_mod_cast hnn
      have h1 : ¬ (π₀ : ℝ) + 1 ≤ (0 : ℝ) := by linarith
      ext x; simp [h0, h1]
    · have h0 : ¬ (0 : ℝ) ≤ (π₀ : ℝ) := by exact_mod_cast hneg.not_ge
      have h1 : (π₀ : ℝ) + 1 ≤ (0 : ℝ) := by exact_mod_cast (by omega : π₀ + 1 ≤ 0)
      ext x; simp [h0, h1]
  rw [splitRelaxation_def, hunion, hK.convexHull_eq]

/-- For nonzero `π : ι → ℤ`, the `L`-reduction `lReduction (splitStrip π π₀) K` coincides with
`splitRelaxation K π π₀`. -/
theorem lReduction_splitStrip_eq (K : Set (ι → ℝ)) {π : ι → ℤ} (hπ : π ≠ 0) (π₀ : ℤ) :
    lReduction (splitStrip π π₀) K = splitRelaxation K π π₀ := by
  rw [lReduction_def, splitRelaxation_def, interior_splitStrip hπ π₀]
  congr 1; ext x
  simp only [mem_sdiff, mem_ofPred_eq, not_and_or, not_lt, mem_union, mem_inter_iff]
  exact ⟨fun ⟨hxK, hx⟩ ↦ hx.elim (fun h ↦ Or.inl ⟨hxK, h⟩) (fun h ↦ Or.inr ⟨hxK, h⟩),
    fun h ↦ h.elim (fun ⟨hxK, h⟩ ↦ ⟨hxK, Or.inl h⟩) (fun ⟨hxK, h⟩ ↦ ⟨hxK, Or.inr h⟩)⟩

/-- The family of split strips `splitStrip π π₀` with `π ≠ 0` supported on `I`. -/
def splitFamily (I : Set ι) : Set (Set (ι → ℝ)) :=
  {L | ∃ (π : ι → ℤ) (π₀ : ℤ), π ≠ 0 ∧ (∀ j ∉ I, π j = 0) ∧ L = splitStrip π π₀}


@[grind =]
lemma mem_splitFamily_iff {I : Set ι} {L : Set (ι → ℝ)} :
    L ∈ splitFamily I ↔
      ∃ (π : ι → ℤ) (π₀ : ℤ), π ≠ 0 ∧ (∀ j ∉ I, π j = 0) ∧ L = splitStrip π π₀ := by exact Iff.rfl

/-- Every member of `splitFamily I` is lattice-free on `mixedIntPoints I`. -/
theorem isLatticeFreeOn_of_mem_splitFamily {I : Set ι} {L : Set (ι → ℝ)}
    (hL : L ∈ splitFamily I) :
    Optimization.LatticeFree.IsLatticeFreeOn (mixedIntPoints I) L := by
  rcases mem_splitFamily_iff.mp hL with ⟨π, π₀, hπ, hsupp, rfl⟩
  exact isLatticeFreeOn_splitStrip hπ hsupp π₀

/-- The split closure of `K` with respect to integer-constrained coordinates `I`. -/
def splitClosure (I : Set ι) (K : Set (ι → ℝ)) : Set (ι → ℝ) :=
  K ∩ ⋂ (π : ι → ℤ) (_ : ∀ j ∉ I, π j = 0) (π₀ : ℤ), splitRelaxation K π π₀


@[grind =]
lemma mem_splitClosure_iff {I : Set ι} {K : Set (ι → ℝ)} {x : ι → ℝ} :
    x ∈ splitClosure I K ↔
      x ∈ K ∧ ∀ π : ι → ℤ, (∀ j ∉ I, π j = 0) → ∀ π₀ : ℤ, x ∈ splitRelaxation K π π₀ := by
  simp only [splitClosure, mem_inter_iff, mem_iInter]

/-- The split closure of `K` is contained in `K`. -/
theorem splitClosure_subset (I : Set ι) (K : Set (ι → ℝ)) : splitClosure I K ⊆ K :=
  inter_subset_left

/-- The split closure of a convex set is convex. -/
theorem convex_splitClosure (I : Set ι) {K : Set (ι → ℝ)} (hK : Convex ℝ K) :
    Convex ℝ (splitClosure I K) :=
  hK.inter (convex_iInter fun _ ↦ convex_iInter fun _ ↦ convex_iInter fun _ ↦
    convex_splitRelaxation _ _ _)

/-- For convex `K`, `splitClosure I K` equals the bare intersection of split relaxations over
integer normals supported on `I` (since `π = 0` witnesses `K` itself). -/
theorem splitClosure_eq_iInter (I : Set ι) {K : Set (ι → ℝ)} (hK : Convex ℝ K) :
    splitClosure I K = ⋂ (π : ι → ℤ) (_ : ∀ j ∉ I, π j = 0) (π₀ : ℤ), splitRelaxation K π π₀ := by
  refine inter_eq_right.mpr ?_
  have hsub : (⋂ (π : ι → ℤ) (_ : ∀ j ∉ I, π j = 0) (π₀ : ℤ), splitRelaxation K π π₀) ⊆
      splitRelaxation K 0 0 :=
    iInter_subset_of_subset 0 (iInter_subset_of_subset (fun _ _ ↦ rfl) (iInter_subset _ 0))
  simpa only [splitRelaxation_zero hK 0] using hsub

/-- For convex `K`, `splitClosure I K` coincides with `lClosure (splitFamily I) K`. -/
theorem splitClosure_eq_lClosure (I : Set ι) {K : Set (ι → ℝ)} (hK : Convex ℝ K) :
    splitClosure I K = lClosure (splitFamily I) K := by
  ext x
  simp only [mem_splitClosure_iff, mem_lClosure_iff, mem_splitFamily_iff]
  refine and_congr_right fun hxK ↦ ⟨fun h L ⟨π, π₀, hπ, hsupp, hL⟩ ↦ ?_, fun h π hsupp π₀ ↦ ?_⟩
  · rw [hL, lReduction_splitStrip_eq K hπ π₀]
    exact h π hsupp π₀
  · by_cases hπ : π = 0
    · subst hπ
      rw [splitRelaxation_zero hK π₀]
      exact hxK
    · rw [← lReduction_splitStrip_eq K hπ π₀]
      exact h (splitStrip π π₀) ⟨π, π₀, hπ, hsupp, rfl⟩

/-- For convex `K`, `splitClosure I K` has the exact same mixed-integer points as `K`. -/
theorem splitClosure_inter_mixedIntPoints_eq (I : Set ι) {K : Set (ι → ℝ)} (hK : Convex ℝ K) :
    splitClosure I K ∩ mixedIntPoints I = K ∩ mixedIntPoints I := by
  rw [splitClosure_eq_lClosure I hK]
  exact lClosure_inter_mixedIntPoints_eq hK fun _ hL ↦ isLatticeFreeOn_of_mem_splitFamily hL

/-- The `t`-step iterated split closure of `K` with respect to `I`. -/
def iterSplitClosure (I : Set ι) : ℕ → Set (ι → ℝ) → Set (ι → ℝ)
  | 0, K => K
  | t + 1, K => splitClosure I (iterSplitClosure I t K)

@[simp] theorem iterSplitClosure_zero (I : Set ι) (K : Set (ι → ℝ)) :
    iterSplitClosure I 0 K = K := by rfl

/-- Successor identity for `iterSplitClosure`. -/
theorem iterSplitClosure_succ (I : Set ι) (t : ℕ) (K : Set (ι → ℝ)) :
    iterSplitClosure I (t + 1) K = splitClosure I (iterSplitClosure I t K) := by rfl

/-- Every iterated split closure of `K` is contained in `K`. -/
theorem iterSplitClosure_subset (I : Set ι) (t : ℕ) (K : Set (ι → ℝ)) :
    iterSplitClosure I t K ⊆ K := by
  induction t with
  | zero => exact Subset.rfl
  | succ t ih => exact (splitClosure_subset I _).trans ih

/-- Every iterated split closure of a convex set is convex. -/
theorem convex_iterSplitClosure (I : Set ι) {K : Set (ι → ℝ)} (hK : Convex ℝ K) (t : ℕ) :
    Convex ℝ (iterSplitClosure I t K) := by
  induction t with
  | zero => exact hK
  | succ t ih => exact convex_splitClosure I ih

/-- `splitClosure I` commutes with every convex face `F` of a convex set `K`. -/
theorem splitClosure_convexFace (I : Set ι) {K F : Set (ι → ℝ)} (hK : Convex ℝ K)
    (hF : Set.IsConvexFace K F) : splitClosure I F = splitClosure I K ∩ F := by
  rw [splitClosure_eq_lClosure I hF.convex, splitClosure_eq_lClosure I hK]
  exact lClosure_convexFace (splitFamily I) hK hF

/-- Every iterated split closure commutes with every convex face `F` of a convex set `K`. -/
theorem iterSplitClosure_convexFace (I : Set ι) {K F : Set (ι → ℝ)} (hK : Convex ℝ K)
    (hF : Set.IsConvexFace K F) (t : ℕ) :
    iterSplitClosure I t F = iterSplitClosure I t K ∩ F := by
  induction t with
  | zero => exact (inter_eq_right.mpr hF.subset).symm
  | succ t ih =>
    rw [iterSplitClosure_succ, iterSplitClosure_succ, ih]
    let Kt := iterSplitClosure I t K
    have hKt_conv : Convex ℝ Kt := convex_iterSplitClosure I hK t
    have hKt_face : Set.IsConvexFace Kt (Kt ∩ F) :=
      isConvexFace_inter_of_subset hKt_conv (iterSplitClosure_subset I t K) hF
    rw [splitClosure_convexFace I hKt_conv hKt_face, ← inter_assoc,
      inter_eq_left.mpr (splitClosure_subset I Kt)]

end SplitClosure

/-! ### 2. Lift-and-Project Closure -/

section LiftAndProjectClosure

variable {ι : Type*}

/-- The coordinate lift-and-project strip `{x | 0 ≤ x i ∧ x i ≤ 1}` in `ι → ℝ`. -/
def lpStrip (i : ι) : Set (ι → ℝ) :=
  {x | 0 ≤ x i ∧ x i ≤ 1}

@[grind =] lemma mem_lpStrip_iff {i : ι} {x : ι → ℝ} :
    x ∈ lpStrip i ↔ 0 ≤ x i ∧ x i ≤ 1 := by exact Iff.rfl

private lemma lpStrip_eq_inter (i : ι) :
    lpStrip i =
      negSupportingHalfspace (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i) 0 ∩
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).supportingHalfspace 1 := by
  ext x
  simp only [mem_lpStrip_iff, mem_inter_iff, mem_negSupportingHalfspace_iff,
    ContinuousLinearMap.mem_supportingHalfspace_iff, ContinuousLinearMap.proj_apply]

/-- The topological interior of `lpStrip i` is `{x | 0 < x i ∧ x i < 1}`. -/
theorem interior_lpStrip (i : ι) :
    interior (lpStrip i) = {x | 0 < x i ∧ x i < 1} := by
  let p : StrongDual ℝ (ι → ℝ) := ContinuousLinearMap.proj i
  have hp : p ≠ 0 := fun h0 ↦ by
    have h1 : p (fun _ ↦ (1 : ℝ)) = 0 := by simp [h0]
    simp [p] at h1
  rw [lpStrip_eq_inter, interior_inter, interior_negSupportingHalfspace hp 0,
    ContinuousLinearMap.interior_supportingHalfspace hp 1]
  ext x; simp only [mem_inter_iff, mem_ofPred_eq, p, ContinuousLinearMap.proj_apply]

/-- Every coordinate strip `lpStrip i` with `i ∈ I` is lattice-free on `mixedIntPoints I`. -/
theorem isLatticeFreeOn_lpStrip {I : Set ι} {i : ι} (hi : i ∈ I) :
    Optimization.LatticeFree.IsLatticeFreeOn (mixedIntPoints I) (lpStrip i) := by
  rw [Optimization.LatticeFree.isLatticeFreeOn_iff, interior_lpStrip i, disjoint_left]
  rintro x ⟨hx0, hx1⟩ hxI
  obtain ⟨z, hz⟩ := mem_mixedIntPoints_iff.mp hxI i hi
  have hz0 : (0 : ℤ) < z := by exact_mod_cast hz ▸ hx0
  have hz1 : z < (1 : ℤ) := by exact_mod_cast hz ▸ hx1
  omega

/-- The family of coordinate strips `lpStrip i` for `i ∈ I`. -/
def lpFamily (I : Set ι) : Set (Set (ι → ℝ)) := lpStrip '' I

@[grind =] lemma mem_lpFamily_iff {I : Set ι} {L : Set (ι → ℝ)} :
    L ∈ lpFamily I ↔ ∃ i ∈ I, lpStrip i = L := by exact Iff.rfl

/-- The Balas–Ceria–Cornuéjols lift-and-project closure of `K` with respect to `I`. -/
def lpClosure (I : Set ι) (K : Set (ι → ℝ)) : Set (ι → ℝ) :=
  K ∩ ⋂ i ∈ I, convexHull ℝ ((K ∩ {x | x i = 0}) ∪ (K ∩ {x | x i = 1}))


@[grind =]
lemma mem_lpClosure_iff {I : Set ι} {K : Set (ι → ℝ)} {x : ι → ℝ} :
    x ∈ lpClosure I K ↔
      x ∈ K ∧ ∀ i ∈ I, x ∈ convexHull ℝ ((K ∩ {x | x i = 0}) ∪ (K ∩ {x | x i = 1})) := by
  simp only [lpClosure, mem_inter_iff, mem_iInter₂]

/-- The lift-and-project closure of `K` is contained in `K`. -/
theorem lpClosure_subset (I : Set ι) (K : Set (ι → ℝ)) : lpClosure I K ⊆ K := inter_subset_left

/-- The lift-and-project closure of a convex set is convex. -/
theorem convex_lpClosure (I : Set ι) {K : Set (ι → ℝ)} (hK : Convex ℝ K) :
    Convex ℝ (lpClosure I K) :=
  hK.inter (convex_iInter fun _ ↦ convex_iInter fun _ ↦ convex_convexHull ℝ _)

/-- For convex `K` and nonempty `I`, `lpClosure I K` reduces to the indexed intersection over
`i ∈ I`. -/
theorem lpClosure_eq_iInter_of_nonempty {I : Set ι} {K : Set (ι → ℝ)} (hK : Convex ℝ K)
    (hI : I.Nonempty) :
    lpClosure I K = ⋂ i ∈ I, convexHull ℝ ((K ∩ {x | x i = 0}) ∪ (K ∩ {x | x i = 1})) := by
  obtain ⟨i₀, hi₀⟩ := hI
  refine inter_eq_right.mpr ((iInter₂_subset i₀ hi₀).trans ?_)
  exact convexHull_min (union_subset inter_subset_left inter_subset_left) hK

/-- When every point of `K` satisfies `0 ≤ x i ≤ 1`, `lReduction (lpStrip i) K` equals the
elementary lift-and-project disjunction `convexHull ℝ ((K ∩ {x | x i = 0}) ∪ (K ∩ {x | x i = 1}))`.
-/
theorem lReduction_lpStrip_eq {K : Set (ι → ℝ)} {i : ι} (hK : ∀ x ∈ K, 0 ≤ x i ∧ x i ≤ 1) :
    lReduction (lpStrip i) K = convexHull ℝ ((K ∩ {x | x i = 0}) ∪ (K ∩ {x | x i = 1})) := by
  rw [lReduction_def, interior_lpStrip i]
  congr 1
  ext x
  simp only [mem_sdiff, mem_ofPred_eq, not_and_or, not_lt, mem_union, mem_inter_iff]
  constructor
  · rintro ⟨hxK, hle | hge⟩
    · exact Or.inl ⟨hxK, le_antisymm hle (hK x hxK).1⟩
    · exact Or.inr ⟨hxK, le_antisymm (hK x hxK).2 hge⟩
  · rintro (⟨hxK, hx0⟩ | ⟨hxK, hx1⟩)
    · exact ⟨hxK, Or.inl hx0.le⟩
    · exact ⟨hxK, Or.inr hx1.ge⟩

/-- When `K` lies in `[0, 1]` on all coordinates `i ∈ I`, `lpClosure I K` coincides with
`lClosure (lpFamily I) K`. -/
theorem lpClosure_eq_lClosure {I : Set ι} {K : Set (ι → ℝ)}
    (hK : ∀ x ∈ K, ∀ i ∈ I, 0 ≤ x i ∧ x i ≤ 1) :
    lpClosure I K = lClosure (lpFamily I) K := by
  ext x
  simp only [mem_lpClosure_iff, mem_lClosure_iff, mem_lpFamily_iff]
  refine and_congr_right fun _ ↦ ⟨fun h L ⟨i, hi, hL⟩ ↦ ?_, fun h i hi ↦ ?_⟩
  · rw [← hL, lReduction_lpStrip_eq fun y hy ↦ hK y hy i hi]
    exact h i hi
  · rw [← lReduction_lpStrip_eq fun y hy ↦ hK y hy i hi]
    exact h (lpStrip i) ⟨i, hi, rfl⟩

/-- The `k`-step iterated lift-and-project closure of `K` with respect to `I`. -/
def iterLpClosure (I : Set ι) : ℕ → Set (ι → ℝ) → Set (ι → ℝ)
  | 0, K => K
  | k + 1, K => lpClosure I (iterLpClosure I k K)

@[simp] theorem iterLpClosure_zero (I : Set ι) (K : Set (ι → ℝ)) :
    iterLpClosure I 0 K = K := by rfl

/-- Successor identity for `iterLpClosure`. -/
theorem iterLpClosure_succ (I : Set ι) (k : ℕ) (K : Set (ι → ℝ)) :
    iterLpClosure I (k + 1) K = lpClosure I (iterLpClosure I k K) := by rfl

/-- Every iterated lift-and-project closure of `K` is contained in `K`. -/
theorem iterLpClosure_subset (I : Set ι) (k : ℕ) (K : Set (ι → ℝ)) :
    iterLpClosure I k K ⊆ K := by
  induction k with
  | zero => exact Subset.rfl
  | succ k ih => exact (lpClosure_subset I _).trans ih

/-- Every iterated lift-and-project closure of a convex set is convex. -/
theorem convex_iterLpClosure (I : Set ι) {K : Set (ι → ℝ)} (hK : Convex ℝ K) (k : ℕ) :
    Convex ℝ (iterLpClosure I k K) := by
  induction k with
  | zero => exact hK
  | succ k ih => exact convex_lpClosure I ih

/-- Under `Convex ℝ K` and the 0–1 box bound on `I`, every iterated lift-and-project closure
`iterLpClosure I k K` contains `mixedIntegerHull I K`. -/
theorem mixedIntegerHull_subset_iterLpClosure {I : Set ι} {K : Set (ι → ℝ)} (hK : Convex ℝ K)
    (h01 : ∀ x ∈ K, ∀ i ∈ I, 0 ≤ x i ∧ x i ≤ 1) (k : ℕ) :
    mixedIntegerHull I K ⊆ iterLpClosure I k K := by
  have hinter : ∀ m, iterLpClosure I m K ∩ mixedIntPoints I = K ∩ mixedIntPoints I := fun m ↦ by
    induction m with
    | zero => rfl
    | succ m ih =>
      let Km := iterLpClosure I m K
      have hKm_01 : ∀ x ∈ Km, ∀ i ∈ I, 0 ≤ x i ∧ x i ≤ 1 := fun x hx ↦
        h01 x (iterLpClosure_subset I m K hx)
      rw [iterLpClosure_succ, lpClosure_eq_lClosure hKm_01,
        lClosure_inter_mixedIntPoints_eq (convex_iterLpClosure I hK m)]
      · exact ih
      · rintro _ ⟨i, hi, rfl⟩; exact isLatticeFreeOn_lpStrip hi
  rw [mixedIntegerHull_def, ← hinter k]
  exact convexHull_min inter_subset_left (convex_iterLpClosure I hK k)

/-- Under `Convex ℝ K` and the 0–1 box bound on `I`, `lpClosure I` commutes with every convex face
`F` of `K`. -/
theorem lpClosure_convexFace {I : Set ι} {K F : Set (ι → ℝ)} (hK : Convex ℝ K)
    (h01 : ∀ x ∈ K, ∀ i ∈ I, 0 ≤ x i ∧ x i ≤ 1) (hF : Set.IsConvexFace K F) :
    lpClosure I F = lpClosure I K ∩ F := by
  have hF01 : ∀ x ∈ F, ∀ i ∈ I, 0 ≤ x i ∧ x i ≤ 1 := fun x hx ↦ h01 x (hF.subset hx)
  rw [lpClosure_eq_lClosure hF01, lpClosure_eq_lClosure h01]
  exact lClosure_convexFace (lpFamily I) hK hF

/-- Under `Convex ℝ K` and the 0–1 box bound on `I`, every iterated lift-and-project closure
`iterLpClosure I k` commutes with every convex face `F` of `K`. -/
theorem iterLpClosure_convexFace {I : Set ι} {K F : Set (ι → ℝ)} (hK : Convex ℝ K)
    (h01 : ∀ x ∈ K, ∀ i ∈ I, 0 ≤ x i ∧ x i ≤ 1) (hF : Set.IsConvexFace K F) (k : ℕ) :
    iterLpClosure I k F = iterLpClosure I k K ∩ F := by
  induction k with
  | zero => exact (inter_eq_right.mpr hF.subset).symm
  | succ k ih =>
    rw [iterLpClosure_succ, iterLpClosure_succ, ih]
    let Kk := iterLpClosure I k K
    have hKk_conv : Convex ℝ Kk := convex_iterLpClosure I hK k
    have hKk_01 : ∀ x ∈ Kk, ∀ i ∈ I, 0 ≤ x i ∧ x i ≤ 1 := fun x hx ↦
      h01 x (iterLpClosure_subset I k K hx)
    have hKk_face : Set.IsConvexFace Kk (Kk ∩ F) :=
      isConvexFace_inter_of_subset hKk_conv (iterLpClosure_subset I k K) hF
    rw [lpClosure_convexFace hKk_conv hKk_01 hKk_face, ← inter_assoc,
      inter_eq_left.mpr (lpClosure_subset I Kk)]

end LiftAndProjectClosure

/-! ### 3. Mixed-Integer Chvátal and Plus-Cut Closures -/

section MixedIntChvatal

variable {m ι : Type*} [Fintype m]

/-- Predicate for `(π, π₀)` to be a mixed-integer Chvátal–Gomory inequality for `A *ᵥ x ≤ b`
with integer-constrained coordinates `I`. -/
def IsMixedIntChvatalIneq (A : Matrix m ι ℝ) (b : m → ℝ) (I : Set ι) (π : ι → ℤ) (π₀ : ℤ) :
    Prop :=
  ∃ u : m → ℝ, (∀ i, 0 ≤ u i) ∧ Aᵀ *ᵥ u = (fun j ↦ (π j : ℝ)) ∧
    (∀ j ∉ I, (Aᵀ *ᵥ u) j = 0) ∧ (⌊u ⬝ᵥ b⌋ : ℤ) ≤ π₀


@[grind =]
lemma isMixedIntChvatalIneq_iff {A : Matrix m ι ℝ} {b : m → ℝ} {I : Set ι} {π : ι → ℤ}
    {π₀ : ℤ} :
    IsMixedIntChvatalIneq A b I π π₀ ↔
      ∃ u : m → ℝ, (∀ i, 0 ≤ u i) ∧ Aᵀ *ᵥ u = (fun j ↦ (π j : ℝ)) ∧
        (∀ j ∉ I, (Aᵀ *ᵥ u) j = 0) ∧ (⌊u ⬝ᵥ b⌋ : ℤ) ≤ π₀ := by exact Iff.rfl

section Closure

variable [Fintype ι]

/-- The mixed-integer Chvátal closure of `A.halfspacePolyhedron b` with respect to
integer-constrained coordinates `I`. -/
def mixedIntChvatalClosure (A : Matrix m ι ℝ) (b : m → ℝ) (I : Set ι) : Set (ι → ℝ) :=
  A.halfspacePolyhedron b ∩
    ⋂ (π : ι → ℤ) (π₀ : ℤ) (_ : IsMixedIntChvatalIneq A b I π π₀),
      {x | (fun j ↦ (π j : ℝ)) ⬝ᵥ x ≤ (π₀ : ℝ)}


@[grind =]
lemma mem_mixedIntChvatalClosure_iff {A : Matrix m ι ℝ} {b : m → ℝ} {I : Set ι} {x : ι → ℝ} :
    x ∈ mixedIntChvatalClosure A b I ↔
      x ∈ A.halfspacePolyhedron b ∧
        ∀ (π : ι → ℤ) (π₀ : ℤ), IsMixedIntChvatalIneq A b I π π₀ →
          (fun j ↦ (π j : ℝ)) ⬝ᵥ x ≤ (π₀ : ℝ) := by
  simp only [mixedIntChvatalClosure, mem_inter_iff, mem_iInter, mem_ofPred_eq]

/-- `mixedIntChvatalClosure A b I` is contained in `A.halfspacePolyhedron b`. -/
theorem mixedIntChvatalClosure_subset (A : Matrix m ι ℝ) (b : m → ℝ) (I : Set ι) :
    mixedIntChvatalClosure A b I ⊆ A.halfspacePolyhedron b := inter_subset_left

/-- `mixedIntChvatalClosure A b I` is convex. -/
theorem convex_mixedIntChvatalClosure (A : Matrix m ι ℝ) (b : m → ℝ) (I : Set ι) :
    Convex ℝ (mixedIntChvatalClosure A b I) := by
  refine (A.convex_halfspacePolyhedron b).inter ?_
  refine convex_iInter fun π ↦ convex_iInter fun π₀ ↦ convex_iInter fun _ ↦ ?_
  intro x hx y hy a b₀ ha hb₀ hab
  simp only [mem_ofPred_eq, dotProduct_add, dotProduct_smul, smul_eq_mul] at hx hy ⊢
  calc a * ((fun j ↦ (π j : ℝ)) ⬝ᵥ x) + b₀ * ((fun j ↦ (π j : ℝ)) ⬝ᵥ y)
      ≤ a * (π₀ : ℝ) + b₀ * (π₀ : ℝ) :=
        add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb₀)
    _ = (a + b₀) * (π₀ : ℝ) := by ring
    _ = (π₀ : ℝ) := by rw [hab, one_mul]

/-- The mixed-integer hull of `A.halfspacePolyhedron b` is contained in
`mixedIntChvatalClosure A b I`. -/
theorem mixedIntegerHull_subset_mixedIntChvatalClosure (A : Matrix m ι ℝ) (b : m → ℝ)
    (I : Set ι) :
    mixedIntegerHull I (A.halfspacePolyhedron b) ⊆ mixedIntChvatalClosure A b I := by
  rw [mixedIntegerHull_def]
  refine convexHull_min (fun x ⟨hxQ, hxI⟩ ↦ mem_mixedIntChvatalClosure_iff.mpr ⟨hxQ, ?_⟩)
    (convex_mixedIntChvatalClosure A b I)
  rintro π π₀ hcut
  obtain ⟨u, hu, hAu, hsupp, hfloor⟩ := isMixedIntChvatalIneq_iff.mp hcut
  have hπsupp : ∀ j ∉ I, π j = 0 := fun j hj ↦ by
    have h0 := congrFun hAu j
    rw [hsupp j hj] at h0
    exact Int.cast_eq_zero.mp h0.symm
  obtain ⟨k, hk⟩ := dotProduct_intCast_of_mem_mixedIntPoints hπsupp hxI
  have hpair : (Aᵀ *ᵥ u) ⬝ᵥ x = u ⬝ᵥ (A *ᵥ x) := by
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hAx : A *ᵥ x ≤ b := Matrix.mem_halfspacePolyhedron_iff.mp hxQ
  have hle_ub : (k : ℝ) ≤ u ⬝ᵥ b := by
    rw [← hk, ← hAu, hpair]
    exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hAx i) (hu i)
  have hle_π₀ : k ≤ π₀ := (Int.le_floor.mpr hle_ub).trans hfloor
  rw [hk]
  exact_mod_cast hle_π₀

end Closure

end MixedIntChvatal

section PlusCuts

/-- The linear expression `∑ i ∈ I, x i + ∑ i ∈ Iall \ I, (1 - x i)` appearing in `+`-cuts. -/
def plusCutExpr {ι : Type*} [DecidableEq ι] (I Iall : Finset ι) (x : ι → ℝ) : ℝ :=
  (∑ i ∈ I, x i) + ∑ i ∈ Iall \ I, (1 - x i)

lemma plusCutExpr_def {ι : Type*} [DecidableEq ι] (I Iall : Finset ι) (x : ι → ℝ) :
    plusCutExpr I Iall x = (∑ i ∈ I, x i) + ∑ i ∈ Iall \ I, (1 - x i) := by rfl

/-- On any binary vector `x : ι → ℝ`, `plusCutExpr I Iall x` takes an integer value. -/
theorem plusCutExpr_int_of_binary {ι : Type*} [DecidableEq ι] (I Iall : Finset ι) {x : ι → ℝ}
    (hx : ∀ i, x i = 0 ∨ x i = 1) :
    ∃ k : ℤ, plusCutExpr I Iall x = (k : ℝ) := by
  classical
  let d : ι → ℤ := fun i ↦ if x i = 0 then 0 else 1
  have hd : ∀ i, x i = (d i : ℝ) := fun i ↦ by rcases hx i with h0 | h1 <;> simp [d, *]
  refine ⟨(∑ i ∈ I, d i) + ∑ i ∈ Iall \ I, (1 - d i), ?_⟩
  rw [plusCutExpr_def]; push_cast; congr 1
  · exact Finset.sum_congr rfl fun i _ ↦ hd i
  · exact Finset.sum_congr rfl fun i _ ↦ by rw [hd i]

private lemma plusCutExpr_filter_eq_zero {ι : Type*} [DecidableEq ι] (Jall : Finset ι)
    {x : ι → ℝ} (hx : ∀ j ∈ Jall, x j = 0 ∨ x j = 1) :
    plusCutExpr (Jall.filter (fun j ↦ x j = 0)) Jall x = 0 := by
  rw [plusCutExpr_def]
  have h1 : (∑ j ∈ Jall.filter (fun j ↦ x j = 0), x j) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ (Finset.mem_filter.mp hj).2
  have h2 : (∑ j ∈ Jall \ Jall.filter (fun j ↦ x j = 0), (1 - x j)) = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    obtain ⟨hj_mem, hj_not⟩ := Finset.mem_sdiff.mp hj
    have hj1 : x j = 1 := (hx j hj_mem).resolve_left fun h0 ↦
      hj_not (Finset.mem_filter.mpr ⟨hj_mem, h0⟩)
    linarith
  rw [h1, h2, add_zero]

private lemma plusCutExpr_combo {ι : Type*} [DecidableEq ι] (I Iall : Finset ι)
    {x y : ι → ℝ} {a b : ℝ} (hab : a + b = 1) :
    plusCutExpr I Iall (a • x + b • y) =
      a * plusCutExpr I Iall x + b * plusCutExpr I Iall y := by
  rw [plusCutExpr_def, plusCutExpr_def, plusCutExpr_def]
  have h1 : (∑ i ∈ I, (a • x + b • y) i) =
      (∑ i ∈ I, a * x i) + ∑ i ∈ I, b * y i := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; exact Finset.sum_add_distrib
  have h2 : (∑ i ∈ Iall \ I, (1 - (a • x + b • y) i)) =
      (∑ i ∈ Iall \ I, a * (1 - x i)) + ∑ i ∈ Iall \ I, b * (1 - y i) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc 1 - (a * x i + b * y i) = (a + b) - (a * x i + b * y i) := by rw [hab]
      _ = a * (1 - x i) + b * (1 - y i) := by ring
  rw [h1, h2, mul_add, mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  ring

/-- Predicate for `(I, Iall)` to define a valid `+`-cut for `P`: `I ⊆ Iall` and there exists an
auxiliary coordinate finset `Jall` disjoint from `Iall` of cardinality at most
`Nat.clog 2 (Fintype.card ι)` such that `plusCutExpr I Iall x + plusCutExpr J Jall x` is bounded
below by some `ε > 0` on `P` for every `J ⊆ Jall`. -/
def IsPlusCut {ι : Type*} [Fintype ι] [DecidableEq ι] (P : Set (ι → ℝ)) (I Iall : Finset ι) :
    Prop :=
  I ⊆ Iall ∧
    ∃ Jall : Finset ι,
      Jall.card ≤ Nat.clog 2 (Fintype.card ι) ∧
      Disjoint Iall Jall ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ J ⊆ Jall, ∀ x ∈ P, ε ≤ plusCutExpr I Iall x + plusCutExpr J Jall x


@[grind =]
lemma isPlusCut_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {P : Set (ι → ℝ)}
    {I Iall : Finset ι} :
    IsPlusCut P I Iall ↔
      I ⊆ Iall ∧
        ∃ Jall : Finset ι, Jall.card ≤ Nat.clog 2 (Fintype.card ι) ∧ Disjoint Iall Jall ∧
          ∃ ε : ℝ, 0 < ε ∧ ∀ J ⊆ Jall, ∀ x ∈ P,
            ε ≤ plusCutExpr I Iall x + plusCutExpr J Jall x := by
  exact Iff.rfl

/-- The `+`-cut closure of `P`: `P` intersected with `{x | 1 ≤ plusCutExpr I Iall x}` over all valid
`+`-cuts `(I, Iall)`. -/
def plusCutClosure {ι : Type*} [Fintype ι] [DecidableEq ι] (P : Set (ι → ℝ)) : Set (ι → ℝ) :=
  P ∩ ⋂ (I : Finset ι) (Iall : Finset ι) (_ : IsPlusCut P I Iall), {x | 1 ≤ plusCutExpr I Iall x}


@[grind =]
lemma mem_plusCutClosure_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {P : Set (ι → ℝ)}
    {x : ι → ℝ} :
    x ∈ plusCutClosure P ↔
      x ∈ P ∧ ∀ I Iall : Finset ι, IsPlusCut P I Iall → 1 ≤ plusCutExpr I Iall x := by
  simp only [plusCutClosure, mem_inter_iff, mem_iInter, mem_ofPred_eq]

/-- `plusCutClosure P` is contained in `P`. -/
theorem plusCutClosure_subset {ι : Type*} [Fintype ι] [DecidableEq ι] (P : Set (ι → ℝ)) :
    plusCutClosure P ⊆ P := inter_subset_left

/-- `plusCutClosure P` is convex whenever `P` is convex. -/
theorem convex_plusCutClosure {ι : Type*} [Fintype ι] [DecidableEq ι] {P : Set (ι → ℝ)}
    (hP : Convex ℝ P) :
    Convex ℝ (plusCutClosure P) := by
  refine hP.inter (convex_iInter fun I ↦ convex_iInter fun Iall ↦ convex_iInter fun _ ↦ ?_)
  intro x hx y hy a b ha hb hab
  rw [mem_ofPred_eq, plusCutExpr_combo I Iall hab]
  nlinarith [mem_ofPred_eq.mp hx, mem_ofPred_eq.mp hy]

/-- For a convex subset `P` of `[0, 1]^ι`, `integerHull P` is contained in `plusCutClosure P`. -/
theorem integerHull_subset_plusCutClosure {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Set (ι → ℝ)} (hP : Convex ℝ P) (h01 : ∀ x ∈ P, ∀ i, 0 ≤ x i ∧ x i ≤ 1) :
    integerHull P ⊆ plusCutClosure P := by
  rw [integerHull_def]
  refine convexHull_min (fun x ⟨hxP, hxint⟩ ↦ mem_plusCutClosure_iff.mpr ⟨hxP, ?_⟩)
    (convex_plusCutClosure hP)
  have hxbin : ∀ i, x i = 0 ∨ x i = 1 := fun i ↦ by
    obtain ⟨z, hz⟩ := mem_intPoints_iff.mp hxint i
    have h01i := h01 x hxP i
    have hz0 : (0 : ℤ) ≤ z := by exact_mod_cast hz ▸ h01i.1
    have hz1 : z ≤ (1 : ℤ) := by exact_mod_cast hz ▸ h01i.2
    have h01z : z = 0 ∨ z = 1 := by omega
    rcases h01z with rfl | rfl
    · exact Or.inl (by simpa using hz.symm)
    · exact Or.inr (by simpa using hz.symm)
  rintro I Iall hcut
  obtain ⟨_, Jall, _, _, ε, hε_pos, hε_le⟩ := isPlusCut_iff.mp hcut
  let J : Finset ι := Jall.filter (fun j ↦ x j = 0)
  have hplus := hε_le J (Finset.filter_subset _ _) x hxP
  rw [plusCutExpr_filter_eq_zero Jall (fun j _ ↦ hxbin j), add_zero] at hplus
  have hpos : 0 < plusCutExpr I Iall x := hε_pos.trans_le hplus
  obtain ⟨k, hk⟩ := plusCutExpr_int_of_binary I Iall hxbin
  rw [hk] at hpos ⊢
  have hk_pos : (0 : ℤ) < k := by exact_mod_cast hpos
  have hk_ge : (1 : ℤ) ≤ k := by omega
  exact_mod_cast hk_ge

end PlusCuts

/-! ### 4. Non-Vacuity Witnesses on `Fin 2 → ℝ` -/

section Witnesses

private noncomputable def witnessRows : Fin 5 → Fin 2 → ℝ
  | 0 => ![-1, 0] | 1 => ![1, 0] | 2 => ![0, -1] | 3 => ![0, 1] | 4 => ![1, 1]

private noncomputable def witnessRhs : Fin 5 → ℝ
  | 0 | 2 => 0 | 1 | 3 => 1 | 4 => 3 / 2

private noncomputable def witnessPolytope : Set (Fin 2 → ℝ) :=
  {x | 0 ≤ x 0 ∧ x 0 ≤ 1 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1 ∧ x 0 + x 1 ≤ 3 / 2}

private lemma mem_witnessPolytope_iff_halfspaceInter (x : Fin 2 → ℝ) :
    x ∈ witnessPolytope ↔ x ∈ Optimization.LatticeFree.halfspaceInter witnessRows witnessRhs := by
  rw [Optimization.LatticeFree.mem_halfspaceInter_iff]
  refine ⟨fun ⟨h0, h1, h2, h3, h4⟩ i ↦ ?_, fun h ↦ ?_⟩
  · fin_cases i <;> simp [witnessRows, witnessRhs, dotProduct, Fin.sum_univ_two] <;> linarith
  · have hi0 := h 0; have hi1 := h 1; have hi2 := h 2; have hi3 := h 3; have hi4 := h 4
    simp only [witnessRows, witnessRhs, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one] at hi0 hi1 hi2 hi3 hi4
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

private lemma isPolytope_witnessPolytope : Convex.IsPolytope witnessPolytope := by
  have heq : witnessPolytope = Optimization.LatticeFree.halfspaceInter witnessRows witnessRhs :=
    Set.ext mem_witnessPolytope_iff_halfspaceInter
  have hbdd : Bornology.IsBounded witnessPolytope := by
    refine (Metric.isBounded_closedBall (x := (0 : Fin 2 → ℝ)) (r := 1)).subset fun x hx ↦ ?_
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i; fin_cases i
    · change ‖x 0‖ ≤ 1; rw [Real.norm_eq_abs, abs_le]; exact ⟨by linarith [hx.1], hx.2.1⟩
    · change ‖x 1‖ ≤ 1; rw [Real.norm_eq_abs, abs_le]; exact ⟨by linarith [hx.2.2.1], hx.2.2.2.1⟩
  have hcomp : IsCompact witnessPolytope := Metric.isCompact_of_isClosed_isBounded
    (heq ▸ Optimization.LatticeFree.isClosed_halfspaceInter witnessRows witnessRhs) hbdd
  have hne : witnessPolytope.Nonempty := ⟨![0, 0], by simp [witnessPolytope]; norm_num⟩
  exact (Convex.isCompactPolyhedron_iff_nonempty_and_isPolytope.mp ⟨hne, hcomp,
    heq ▸ Optimization.LatticeFree.isConvexPolyhedron_halfspaceInter witnessRows witnessRhs⟩).2

private lemma convex_witnessPolytope : Convex ℝ witnessPolytope := isPolytope_witnessPolytope.convex

private lemma witnessPolytope_box : ∀ x ∈ witnessPolytope, ∀ i : Fin 2, 0 ≤ x i ∧ x i ≤ 1 := by
  intro x hx i; fin_cases i <;> [exact ⟨hx.1, hx.2.1⟩; exact ⟨hx.2.2.1, hx.2.2.2.1⟩]

private lemma two_thirds_notMem_splitClosure_witnessPolytope :
    (![2 / 3, 2 / 3] : Fin 2 → ℝ) ∉ splitClosure (Set.univ : Set (Fin 2)) witnessPolytope := by
  intro hmem
  have hrel := (mem_splitClosure_iff.mp hmem).2 ![1, 1] (fun _ hj ↦ absurd (mem_univ _) hj) 1
  have hhalf_conv : Convex ℝ {z : Fin 2 → ℝ | z 0 + z 1 ≤ 1} := fun x hx y hy a b _ _ _ ↦ by
    simp only [mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx hy ⊢; nlinarith
  have hsub :
      (witnessPolytope ∩ {x | (fun i ↦ ((![1, 1] : Fin 2 → ℤ) i : ℝ)) ⬝ᵥ x ≤ (1 : ℤ)}) ∪
        (witnessPolytope ∩ {x | (1 : ℤ) + 1 ≤ (fun i ↦ ((![1, 1] : Fin 2 → ℤ) i : ℝ)) ⬝ᵥ x}) ⊆
      {z : Fin 2 → ℝ | z 0 + z 1 ≤ 1} := by
    rintro x (⟨_, hx1⟩ | ⟨hxK, hx2⟩)
    · simpa [dotProduct, Fin.sum_univ_two] using hx1
    · simp only [mem_ofPred_eq, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Int.cast_one, one_mul] at hx2; linarith [hxK.2.2.2.2]
  have hq_le : (![2 / 3, 2 / 3] : Fin 2 → ℝ) 0 + (![2 / 3, 2 / 3] : Fin 2 → ℝ) 1 ≤ 1 :=
    convexHull_min hsub hhalf_conv hrel
  norm_num at hq_le

/-- Concrete polytope witness on `Fin 2 → ℝ` for `splitClosure`: on the clipped unit square
`K = {x | 0 ≤ x 0 ≤ 1, 0 ≤ x 1 ≤ 1, x 0 + x 1 ≤ 3/2}`, `splitClosure univ K` is strictly
smaller than `K` (`![2 / 3, 2 / 3]` is cut off by the split `x 0 + x 1 ≤ 1 ∨ 2 ≤ x 0 + x 1`), while
preserving all integer points of `K`. -/
private theorem exists_polytope_splitClosure_witness_fin_two :
    ∃ K : Set (Fin 2 → ℝ), Convex.IsPolytope K ∧ splitClosure (Set.univ : Set (Fin 2)) K ≠ K ∧
      splitClosure (Set.univ : Set (Fin 2)) K ∩ mixedIntPoints Set.univ =
        K ∩ mixedIntPoints Set.univ := by
  have hqK : (![2 / 3, 2 / 3] : Fin 2 → ℝ) ∈ witnessPolytope := by
    simp [witnessPolytope]; norm_num
  exact ⟨witnessPolytope, isPolytope_witnessPolytope,
    fun heq ↦ two_thirds_notMem_splitClosure_witnessPolytope (heq.symm ▸ hqK),
    splitClosure_inter_mixedIntPoints_eq Set.univ convex_witnessPolytope⟩

/-- Concrete polytope witness on `Fin 2 → ℝ` for `lpClosure`: on the clipped unit square `K`,
`lpClosure univ K` strictly removes the fractional vertex `![1, 1 / 2]` while containing
`integerHull K` and `![2 / 3, 2 / 3]` (showing `splitClosure univ K ≠ lpClosure univ K`). -/
private theorem exists_polytope_lpClosure_witness_fin_two :
    ∃ K : Set (Fin 2 → ℝ), Convex.IsPolytope K ∧ (∀ x ∈ K, ∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧
      lpClosure (Set.univ : Set (Fin 2)) K ≠ K ∧
      splitClosure (Set.univ : Set (Fin 2)) K ≠ lpClosure (Set.univ : Set (Fin 2)) K ∧
      integerHull K ⊆ lpClosure (Set.univ : Set (Fin 2)) K := by
  let p : Fin 2 → ℝ := ![1, 1 / 2]
  have hpK : p ∈ witnessPolytope := by simp [witnessPolytope, p]; norm_num
  have hp_not : p ∉ lpClosure (Set.univ : Set (Fin 2)) witnessPolytope := fun hmem ↦ by
    have hrel := (mem_lpClosure_iff.mp hmem).2 1 (mem_univ 1)
    have hhalf_conv : Convex ℝ {z : Fin 2 → ℝ | 2 * z 0 + z 1 ≤ 2} := fun x hx y hy a b _ _ _ ↦ by
      simp only [mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx hy ⊢; nlinarith
    have hsub : (witnessPolytope ∩ {x : Fin 2 → ℝ | x 1 = 0}) ∪
        (witnessPolytope ∩ {x : Fin 2 → ℝ | x 1 = 1}) ⊆ {z : Fin 2 → ℝ | 2 * z 0 + z 1 ≤ 2} := by
      rintro x (⟨hxK, hx0⟩ | ⟨hxK, hx1⟩)
      · have hx0' : x 1 = 0 := hx0; rw [mem_ofPred_eq, hx0']; linarith [hxK.2.1]
      · have hx1' : x 1 = 1 := hx1; rw [mem_ofPred_eq, hx1']; linarith [hxK.2.2.2.2]
    have hp_le : 2 * p 0 + p 1 ≤ 2 := convexHull_min hsub hhalf_conv hrel
    simp only [p, Matrix.cons_val_zero, Matrix.cons_val_one] at hp_le; norm_num at hp_le
  have hsep_split_lp : splitClosure (Set.univ : Set (Fin 2)) witnessPolytope ≠
      lpClosure (Set.univ : Set (Fin 2)) witnessPolytope := by
    let q : Fin 2 → ℝ := ![2 / 3, 2 / 3]
    have hq_lp : q ∈ lpClosure (Set.univ : Set (Fin 2)) witnessPolytope := by
      refine mem_lpClosure_iff.mpr ⟨by simp [witnessPolytope, q]; norm_num, fun i _ ↦ ?_⟩
      fin_cases i
      · rw [show q = (1 / 3 : ℝ) • ![0, 1] + (2 / 3 : ℝ) • ![1, 1 / 2] by
          ext j; fin_cases j <;> norm_num [q]]
        exact (convex_convexHull ℝ _)
          (subset_convexHull ℝ _ (Or.inl ⟨by simp [witnessPolytope]; norm_num, rfl⟩))
          (subset_convexHull ℝ _ (Or.inr ⟨by simp [witnessPolytope]; norm_num, rfl⟩))
          (by norm_num) (by norm_num) (by norm_num)
      · rw [show q = (1 / 3 : ℝ) • ![1, 0] + (2 / 3 : ℝ) • ![1 / 2, 1] by
          ext j; fin_cases j <;> norm_num [q]]
        exact (convex_convexHull ℝ _)
          (subset_convexHull ℝ _ (Or.inl ⟨by simp [witnessPolytope]; norm_num, rfl⟩))
          (subset_convexHull ℝ _ (Or.inr ⟨by simp [witnessPolytope]; norm_num, rfl⟩))
          (by norm_num) (by norm_num) (by norm_num)
    exact fun heq ↦ two_thirds_notMem_splitClosure_witnessPolytope (heq ▸ hq_lp)
  have hint_sub :
      integerHull witnessPolytope ⊆ lpClosure (Set.univ : Set (Fin 2)) witnessPolytope := by
    have h1 : lpClosure (Set.univ : Set (Fin 2)) witnessPolytope =
        iterLpClosure (Set.univ : Set (Fin 2)) 1 witnessPolytope := rfl
    rw [← mixedIntegerHull_univ, h1]
    exact mixedIntegerHull_subset_iterLpClosure convex_witnessPolytope
      (fun x hx i _ ↦ witnessPolytope_box x hx i) 1
  exact ⟨witnessPolytope, isPolytope_witnessPolytope, witnessPolytope_box,
    fun heq ↦ hp_not (heq.symm ▸ hpK), hsep_split_lp, hint_sub⟩

/-- Concrete polytope witness on `Fin 2 → ℝ` for `lpClosure_convexFace`: for the proper 1-face
`F = witnessPolytope ∩ {x | x 0 = 1}` of `witnessPolytope`, `lpClosure univ F ≠ F` and
`lpClosure univ F = lpClosure univ witnessPolytope ∩ F`. -/
private theorem exists_polytope_lpClosure_convexFace_witness_fin_two :
    ∃ K F : Set (Fin 2 → ℝ), Convex.IsPolytope K ∧ Set.IsConvexFace K F ∧
      F.Nonempty ∧ F ≠ K ∧ (∀ x ∈ K, ∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧
      lpClosure (Set.univ : Set (Fin 2)) F ≠ F ∧
      lpClosure (Set.univ : Set (Fin 2)) F = lpClosure (Set.univ : Set (Fin 2)) K ∩ F := by
  let F : Set (Fin 2 → ℝ) := witnessPolytope ∩ {x | x 0 = 1}
  have hFface : Set.IsConvexFace witnessPolytope F := by
    rw [Set.isConvexFace_iff]
    refine ⟨convex_witnessPolytope.inter ?_, inter_subset_left, ?_⟩
    · intro x hx y hy a b _ _ hab
      simp only [mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx hy ⊢
      rw [hx, hy]; nlinarith
    · rintro x hxK y hyK z hzF ⟨a, b, ha, hb, hab, hmix⟩
      have hz0 : z 0 = 1 := hzF.2
      have h0 : a * x 0 + b * y 0 = 1 := by
        have hmix0 := congrFun hmix 0
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hz0] at hmix0; exact hmix0
      exact ⟨hxK, by change x 0 = 1; nlinarith [hxK.2.1, hyK.2.1]⟩
  have hFne : F.Nonempty := ⟨![1, 0], ⟨by simp [witnessPolytope]; norm_num, rfl⟩⟩
  have hFneK : F ≠ witnessPolytope := fun heq ↦ by
    have h0 : (![0, 0] : Fin 2 → ℝ) ∈ F := heq ▸ (by simp [witnessPolytope]; norm_num)
    simp [F] at h0
  have hF_tight : lpClosure (Set.univ : Set (Fin 2)) F ≠ F := fun heq ↦ by
    let p : Fin 2 → ℝ := ![1, 1 / 2]
    have hpF : p ∈ F := ⟨by simp [witnessPolytope, p]; norm_num, rfl⟩
    have hrel := (mem_lpClosure_iff.mp (heq.symm ▸ hpF)).2 1 (mem_univ 1)
    have h1_empty : F ∩ {x : Fin 2 → ℝ | x 1 = 1} = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      rintro x ⟨⟨hxK, hx0⟩, hx1⟩
      have hx0' : x 0 = 1 := hx0; have hx1' : x 1 = 1 := hx1; linarith [hxK.2.2.2.2]
    rw [h1_empty, union_empty] at hrel
    have h0_conv : Convex ℝ {z : Fin 2 → ℝ | z 1 = 0} := fun x hx y hy a b _ _ _ ↦ by
      simp only [mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx hy ⊢
      rw [hx, hy]; ring
    have hp0 : p 1 = 0 := convexHull_min inter_subset_right h0_conv hrel
    simp [p] at hp0
  exact ⟨witnessPolytope, F, isPolytope_witnessPolytope, hFface, hFne, hFneK, witnessPolytope_box,
    hF_tight, lpClosure_convexFace convex_witnessPolytope
      (fun x hx i _ ↦ witnessPolytope_box x hx i) hFface⟩

/-- Concrete polytope witness on `Fin 2 → ℝ` for `plusCutClosure`: on the polytope
`P = {x ∈ [0, 1]^2 | 1/2 ≤ x 0 + x 1 ∧ 1/2 ≤ x 0 + (1 - x 1)}`, `{0}` is a valid `+`-cut
using `Jall = {1}`, strictly tightening `P` by excluding `![0, 1 / 2]` while containing
`integerHull P`. -/
private theorem exists_polytope_plusCutClosure_witness_fin_two :
    ∃ P : Set (Fin 2 → ℝ), Convex ℝ P ∧ (∀ x ∈ P, ∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧
      plusCutClosure P ≠ P ∧ integerHull P ⊆ plusCutClosure P := by
  let P : Set (Fin 2 → ℝ) :=
    {x | 0 ≤ x 0 ∧ x 0 ≤ 1 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1 ∧ 1 / 2 ≤ x 0 + x 1 ∧ 1 / 2 ≤ x 0 + (1 - x 1)}
  have hPconv : Convex ℝ P := fun x hx y hy a b ha hb hab ↦ by
    simp only [P, mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx hy ⊢
    have h1 : 1 - (a * x 1 + b * y 1) = a * (1 - x 1) + b * (1 - y 1) := by
      calc 1 - (a * x 1 + b * y 1) = (a + b) - (a * x 1 + b * y 1) := by rw [hab]
        _ = a * (1 - x 1) + b * (1 - y 1) := by ring
    exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith,
      by rw [h1]; nlinarith⟩
  have h01 : ∀ x ∈ P, ∀ i : Fin 2, 0 ≤ x i ∧ x i ≤ 1 := fun x hx i ↦ by
    fin_cases i <;> [exact ⟨hx.1, hx.2.1⟩; exact ⟨hx.2.2.1, hx.2.2.2.1⟩]
  have hcut : IsPlusCut P ({0} : Finset (Fin 2)) ({0} : Finset (Fin 2)) := by
    refine ⟨Finset.Subset.rfl, ({1} : Finset (Fin 2)), ?_, by simp, 1 / 2, by norm_num, ?_⟩
    · simp only [Finset.card_singleton, Fintype.card_fin]; decide
    · intro J hJ x hx
      rcases Finset.subset_singleton_iff.mp hJ with rfl | rfl
      · simp only [plusCutExpr_def, Finset.sum_singleton, Finset.sdiff_self, Finset.sum_empty,
          add_zero, Finset.sdiff_empty]; linarith [hx.2.2.2.2.2]
      · simp only [plusCutExpr_def, Finset.sum_singleton, Finset.sdiff_self, Finset.sum_empty,
          add_zero]; linarith [hx.2.2.2.2.1]
  have hqP : (![0, 1 / 2] : Fin 2 → ℝ) ∈ P := by
    simp only [P, mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  have hq_not : (![0, 1 / 2] : Fin 2 → ℝ) ∉ plusCutClosure P := fun hmem ↦ by
    have hle := (mem_plusCutClosure_iff.mp hmem).2 {0} {0} hcut
    simp only [plusCutExpr_def, Finset.sum_singleton, Finset.sdiff_self, Finset.sum_empty,
      add_zero, Matrix.cons_val_zero] at hle
    norm_num at hle
  exact ⟨P, hPconv, h01, fun heq ↦ hq_not (heq.symm ▸ hqP),
    integerHull_subset_plusCutClosure hPconv h01⟩

end Witnesses

end PaperLib.Optimization.CuttingPlanes
