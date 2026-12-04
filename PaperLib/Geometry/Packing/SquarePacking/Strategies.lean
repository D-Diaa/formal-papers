module

public import PaperLib.Geometry.Packing.SquarePacking.Basic

/-!
# Packing Strategies, Chain Bounds, and Linear-Form Strategy Certificates

Combinatorial and convex-analytic theory of axis-parallel square packing strategies on finite
tuples and on `ell2DecCone`, together with axis-separation/overlap predicates, chain bounds,
strategy deletion, continuity, positive-side reduction, Abel's prefix-sum criterion, and a
decidable linear-coordinate certificate engine for uniform packing strategies.

## Main declarations

- Cones and `ℓ²` bridges: `decNonnegCone`, `convex_decNonnegCone`, `isClosed_decNonnegCone`,
  `zero_mem_decNonnegCone`, `decNonnegCone_add_mem`, `decNonnegCone_smul_mem`, `strictDecPosCone`,
  `strictDecPosCone_subset_decNonnegCone`, `isOpen_strictDecPosCone`, `closure_strictDecPosCone_eq`,
  `prefixVec`, `zeroPadSeq`, `zeroPadLp`, `zeroPadLp_mem_ell2DecCone`, `optSquareSide_zeroPadLp`,
  `optSideStar`, `optSideN`, `optSideN_eq_optSquareSide_prefixVec`, `optSideN_mono_n`,
  `optSideN_le_optSideStar`, `optSideN_smul_nonneg`
- Axis separation, overlap, and chain bounds: `IsXDisjoint`, `IsXOverlap`, `IsYDisjoint`,
  `IsYOverlap`, `isXOverlap_iff_not_isXDisjoint`, `isYOverlap_iff_not_isYDisjoint`,
  `isXDisjoint_of_not_isXOverlap`, `isYDisjoint_of_not_isYOverlap`, `isYDisjoint_of_isXOverlap`,
  `isXDisjoint_of_isYOverlap`, `sum_le_of_xDisjoint`, `sum_le_of_yDisjoint`,
  `add_le_optSquareSide_two`, `add_le_optSideN_two`, `add_le_optSideStar_two`
- Strategies, deletion, representation, and positive-side reduction: `IsStrictOrderBool`,
  `IsPackingStrategyRel`, `PackingStrategy`, `IsStrategyChain`, `strategyChains`, `strategyCost`,
  `convexOn_strategyCost`, `convexOn_strategyCost_ell2DecCone`, `continuous_strategyCost`,
  `strategyCost_smul_nonneg`, `strategyCost_add_le`, `IsCompleteStrategyFamily`,
  `isCompleteStrategyFamily_iff_inf'`, `FollowsStrategy`, `PackingStrategy.deleteLast`,
  `strategyCost_deleteLast`, `packingStrategyOfPacking`,
  `isStrategyChain_packingStrategyOfPacking_iff`, `hasPacking_following_iff_strategyCost_le`,
  `optSquareSide_eq_inf_strategyCost`, `optSideN_eq_inf_strategyCost`,
  `continuousOn_optSquareSide_nonneg`, `le_optSquareSide_of_pos`, `eq_optSquareSide_of_pos`,
  `le_optSideN_of_pos`, `eq_optSideN_of_pos`
- Abel prefix-sum test and linear-coordinate certificates: `sum_mul_eq_prefixSum_mul_sub`,
  `sum_mul_nonneg_of_antitone`, `exists_strategy_of_uniform_coords`,
  `exists_strategy_cost_eq_of_uniform_coords`, `LinCoord`, `LinCoord.eval`, `prefixSumsNonneg`,
  `certifiesNonneg`, `eval_nonneg_of_certifiesNonneg`, `uniformRelH`, `verifyUniformCoords`,
  `verifyChainSubset`, `isAxisParallelSquarePacking_of_verifyUniformCoords`,
  `exists_strategy_of_verifyUniformCoords`

## References

- R. Tyrrell Rockafellar, *Convex Analysis*, Princeton University Press, 1970,
  doi:10.1515/9781400873173.
- Peter Brass, William Moser, and János Pach, *Research Problems in Discrete Geometry*,
  Springer New York, 2005, doi:10.1007/0-387-29929-7.
- J. W. Moon and L. Moser, *Some packing and covering theorems*,
  Colloquium Mathematicum 17(1) (1967), 103–110, doi:10.4064/cm-17-1-103-110.
- A. Meir and L. Moser, *On packing of squares and cubes*,
  Journal of Combinatorial Theory 5(2) (1968), 126–134, doi:10.1016/s0021-9800(68)80047-x.
- Marc M. Paulhus, *An Algorithm for Packing Squares*,
  Journal of Combinatorial Theory, Series A 82(2) (1998), 147–157, doi:10.1006/jcta.1997.2836.
- Stefan Hougardy, *On packing squares into a rectangle*,
  Computational Geometry 44(8) (2011), 456–463, doi:10.1016/j.comgeo.2011.05.001.
-/

public section

namespace PaperLib.EuclideanGeometry

open Filter Topology

/-! ### Finite decreasing cones and `ℓ²` bridges -/

section ConesAndBridges

/-- The closed convex cone of nonincreasing nonnegative vectors in `Fin n → ℝ`. -/
@[expose] def decNonnegCone (n : ℕ) : Set (Fin n → ℝ) := {v | Antitone v ∧ ∀ i, 0 ≤ v i}
theorem decNonnegCone_def (n : ℕ) :
    decNonnegCone n = {v : Fin n → ℝ | Antitone v ∧ ∀ i, 0 ≤ v i} := rfl
@[grind =] theorem mem_decNonnegCone_iff {n : ℕ} {v : Fin n → ℝ} :
    v ∈ decNonnegCone n ↔ Antitone v ∧ ∀ i, 0 ≤ v i := Iff.rfl

/-- The zero vector belongs to `decNonnegCone n`. -/
theorem zero_mem_decNonnegCone (n : ℕ) : (0 : Fin n → ℝ) ∈ decNonnegCone n :=
  ⟨fun _ _ _ ↦ le_rfl, fun _ ↦ le_rfl⟩

/-- `decNonnegCone n` is closed under vector addition. -/
theorem decNonnegCone_add_mem {n : ℕ} {v w : Fin n → ℝ}
    (hv : v ∈ decNonnegCone n) (hw : w ∈ decNonnegCone n) : v + w ∈ decNonnegCone n :=
  ⟨fun _ _ h ↦ add_le_add (hv.1 h) (hw.1 h), fun i ↦ add_nonneg (hv.2 i) (hw.2 i)⟩

/-- `decNonnegCone n` is closed under nonnegative scalar multiplication. -/
theorem decNonnegCone_smul_mem {n : ℕ} {c : ℝ} (hc : 0 ≤ c) {v : Fin n → ℝ}
    (hv : v ∈ decNonnegCone n) : c • v ∈ decNonnegCone n :=
  ⟨fun _ _ h ↦ mul_le_mul_of_nonneg_left (hv.1 h) hc, fun i ↦ mul_nonneg hc (hv.2 i)⟩

/-- `decNonnegCone n` is a convex subset of `Fin n → ℝ`. -/
theorem convex_decNonnegCone (n : ℕ) : Convex ℝ (decNonnegCone n) :=
  fun _ hv _ hw _ _ ha hb _ ↦
    decNonnegCone_add_mem (decNonnegCone_smul_mem ha hv) (decNonnegCone_smul_mem hb hw)

/-- `decNonnegCone n` is a closed subset of `Fin n → ℝ`. -/
theorem isClosed_decNonnegCone (n : ℕ) : IsClosed (decNonnegCone n) := by
  rw [show decNonnegCone n =
      (⋂ i : Fin n, ⋂ j : Fin n, ⋂ (_ : i ≤ j), {v : Fin n → ℝ | v j ≤ v i}) ∩
        (⋂ i : Fin n, {v : Fin n → ℝ | 0 ≤ v i}) by
    ext v; simp [mem_decNonnegCone_iff, Set.mem_ofPred_eq, Antitone]]
  exact (isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
      isClosed_le (continuous_apply j) (continuous_apply i)).inter
    (isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i))

/-- The open cone of strictly decreasing positive vectors in `Fin n → ℝ`. -/
@[expose] def strictDecPosCone (n : ℕ) : Set (Fin n → ℝ) := {v | StrictAnti v ∧ ∀ i, 0 < v i}
theorem strictDecPosCone_def (n : ℕ) :
    strictDecPosCone n = {v : Fin n → ℝ | StrictAnti v ∧ ∀ i, 0 < v i} := rfl
@[grind =] theorem mem_strictDecPosCone_iff {n : ℕ} {v : Fin n → ℝ} :
    v ∈ strictDecPosCone n ↔ StrictAnti v ∧ ∀ i, 0 < v i := Iff.rfl

/-- Every strictly decreasing positive vector lies in `decNonnegCone n`. -/
theorem strictDecPosCone_subset_decNonnegCone (n : ℕ) : strictDecPosCone n ⊆ decNonnegCone n :=
  fun _ hv ↦ ⟨hv.1.antitone, fun i ↦ (hv.2 i).le⟩

/-- `strictDecPosCone n` is an open subset of `Fin n → ℝ`. -/
theorem isOpen_strictDecPosCone (n : ℕ) : IsOpen (strictDecPosCone n) := by
  rw [show strictDecPosCone n =
      (⋂ i : Fin n, ⋂ j : Fin n, ⋂ (_ : i < j), {v : Fin n → ℝ | v j < v i}) ∩
        (⋂ i : Fin n, {v : Fin n → ℝ | 0 < v i}) by
    ext v; simp [mem_strictDecPosCone_iff, Set.mem_ofPred_eq, StrictAnti]]
  exact (isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦
      isOpen_iInter_of_finite fun _ ↦ isOpen_lt (continuous_apply j) (continuous_apply i)).inter
    (isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const (continuous_apply i))

/-- The topological closure of `strictDecPosCone n` equals `decNonnegCone n`. -/
theorem closure_strictDecPosCone_eq (n : ℕ) :
    closure (strictDecPosCone n) = decNonnegCone n := by
  refine Set.Subset.antisymm
    (closure_minimal (strictDecPosCone_subset_decNonnegCone n) (isClosed_decNonnegCone n)) ?_
  intro v hv
  let u : ℕ → Fin n → ℝ := fun k i ↦ v i + ((n - i.1 : ℕ) : ℝ) * (1 / ((k : ℝ) + 1))
  have hu_mem : ∀ k : ℕ, u k ∈ strictDecPosCone n := fun k ↦ by
    have hk_pos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
    · have hmul := mul_lt_mul_of_pos_right
        (Nat.cast_lt (α := ℝ).mpr (show n - j.1 < n - i.1 by omega)) hk_pos
      dsimp only [u]; linarith [hv.1 hij.le]
    · have hmul := mul_pos (Nat.cast_pos (α := ℝ).mpr (show 0 < n - i.1 by omega)) hk_pos
      dsimp only [u]; linarith [hv.2 i]
  have h0 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  exact mem_closure_of_tendsto
    (tendsto_pi_nhds.mpr fun i ↦ by
      simpa [u] using tendsto_const_nhds.add (tendsto_const_nhds.mul h0))
    (Eventually.of_forall hu_mem)

/-- Extract the length-`n` prefix vector of a sequence `s : ℕ → ℝ`. -/
@[expose] def prefixVec (n : ℕ) (s : ℕ → ℝ) : Fin n → ℝ := fun i ↦ s i
theorem prefixVec_def (n : ℕ) (s : ℕ → ℝ) : prefixVec n s = fun i : Fin n ↦ s i := rfl
@[grind =] theorem prefixVec_apply (n : ℕ) (s : ℕ → ℝ) (i : Fin n) :
    prefixVec n s i = s i := rfl

/-- Restricting any `s ∈ ell2DecCone` to its first `n` coordinates lands in `decNonnegCone n`. -/
theorem prefixVec_mem_decNonnegCone (n : ℕ) {s : lp (fun _ : ℕ ↦ ℝ) 2} (hs : s ∈ ell2DecCone) :
    prefixVec n (s : ℕ → ℝ) ∈ decNonnegCone n := ⟨fun _ _ h ↦ hs.1 h, fun i ↦ hs.2 i⟩

/-- Pad a finite vector `v : Fin n → ℝ` with zeros to obtain a sequence `ℕ → ℝ`. -/
@[expose] def zeroPadSeq {n : ℕ} (v : Fin n → ℝ) : ℕ → ℝ :=
  fun i ↦ if h : i < n then v ⟨i, h⟩ else 0
theorem zeroPadSeq_def {n : ℕ} (v : Fin n → ℝ) :
    zeroPadSeq v = fun i ↦ if h : i < n then v ⟨i, h⟩ else 0 := rfl
@[grind =] theorem zeroPadSeq_apply {n : ℕ} (v : Fin n → ℝ) (i : ℕ) :
    zeroPadSeq v i = if h : i < n then v ⟨i, h⟩ else 0 := rfl
@[simp, grind =] theorem prefixVec_zeroPadSeq {n : ℕ} (v : Fin n → ℝ) :
    prefixVec n (zeroPadSeq v) = v := by
  ext i; simp [prefixVec_apply, zeroPadSeq_apply, i.isLt]
theorem truncateSeq_zeroPadSeq {n : ℕ} (v : Fin n → ℝ) :
    truncateSeq n (zeroPadSeq v) = zeroPadSeq v := by
  ext i; by_cases h : i < n <;> simp [truncateSeq_apply, zeroPadSeq_apply, h]

/-- Zero-padding any finite vector produces an element of `ℓ²(ℕ, ℝ)`. -/
theorem memℓp_zeroPadSeq {n : ℕ} (v : Fin n → ℝ) : Memℓp (zeroPadSeq v) 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
  refine summable_of_ne_finset_zero (s := Finset.range n) fun i hi ↦ ?_
  simp [zeroPadSeq_apply, not_lt.mpr (not_lt.mp (by simpa [Finset.mem_range] using hi))]

/-- Embed a finite vector `v : Fin n → ℝ` into `ℓ²(ℕ, ℝ)` by zero-padding. -/
@[expose] def zeroPadLp {n : ℕ} (v : Fin n → ℝ) : lp (fun _ : ℕ ↦ ℝ) 2 :=
  ⟨zeroPadSeq v, memℓp_zeroPadSeq v⟩
theorem zeroPadLp_def {n : ℕ} (v : Fin n → ℝ) :
    zeroPadLp v = ⟨zeroPadSeq v, memℓp_zeroPadSeq v⟩ := rfl
@[grind =] theorem zeroPadLp_apply {n : ℕ} (v : Fin n → ℝ) (i : ℕ) :
    zeroPadLp v i = if h : i < n then v ⟨i, h⟩ else 0 := rfl
theorem zeroPadLp_coe {n : ℕ} (v : Fin n → ℝ) : (zeroPadLp v : ℕ → ℝ) = zeroPadSeq v := rfl

/-- Zero-padding embeds `decNonnegCone n` into `ell2DecCone`. -/
theorem zeroPadLp_mem_ell2DecCone {n : ℕ} {v : Fin n → ℝ} (hv : v ∈ decNonnegCone n) :
    zeroPadLp v ∈ ell2DecCone := by
  refine ⟨fun i j hij ↦ ?_, fun i ↦ by by_cases hi : i < n <;> simp [zeroPadLp_apply, hi, hv.2]⟩
  by_cases hj : j < n
  · have hi : i < n := lt_of_le_of_lt hij hj
    simp only [zeroPadLp_apply, hi, hj, ↓reduceDIte]
    exact hv.1 (show (⟨i, hi⟩ : Fin n) ≤ ⟨j, hj⟩ from hij)
  · by_cases hi : i < n <;> simp [zeroPadLp_apply, hi, hj, hv.2]

/-- Zero-padding a finite tuple into `ℓ²(ℕ, ℝ)` preserves its optimal square-packing side. -/
theorem optSquareSide_zeroPadLp {n : ℕ} (v : Fin n → ℝ) :
    optSquareSide (zeroPadLp v : ℕ → ℝ) = optSquareSide v := by
  rw [zeroPadLp_coe, ← truncateSeq_zeroPadSeq v, optSquareSide_truncateSeq_eq_fin]
  congr 1; exact prefixVec_zeroPadSeq v

/-- Optimal square-packing side `L*(s)` for `s ∈ ℓ²(ℕ, ℝ)`. -/
@[expose] noncomputable def optSideStar (s : lp (fun _ : ℕ ↦ ℝ) 2) : ℝ :=
  optSquareSide (s : ℕ → ℝ)
theorem optSideStar_def (s : lp (fun _ : ℕ ↦ ℝ) 2) :
    optSideStar s = optSquareSide (s : ℕ → ℝ) := rfl
@[simp, grind =] theorem optSideStar_zeroPadLp {n : ℕ} (v : Fin n → ℝ) :
    optSideStar (zeroPadLp v) = optSquareSide v := optSquareSide_zeroPadLp v

/-- Optimal square-packing side `L_n*(s)` of the `n`-term truncation of `s ∈ ℓ²(ℕ, ℝ)`. -/
@[expose] noncomputable def optSideN (n : ℕ) (s : lp (fun _ : ℕ ↦ ℝ) 2) : ℝ :=
  optSquareSide (truncateSeq n (s : ℕ → ℝ))
theorem optSideN_def (n : ℕ) (s : lp (fun _ : ℕ ↦ ℝ) 2) :
    optSideN n s = optSquareSide (truncateSeq n (s : ℕ → ℝ)) := rfl
@[simp, grind =] theorem optSideN_zeroPadLp {n : ℕ} (v : Fin n → ℝ) :
    optSideN n (zeroPadLp v) = optSquareSide v := by
  rw [optSideN_def, zeroPadLp_coe, truncateSeq_zeroPadSeq, ← zeroPadLp_coe,
    optSquareSide_zeroPadLp]

/-- `optSideN n s` equals the finite optimal square-packing side of the length-`n` prefix of `s`. -/
theorem optSideN_eq_optSquareSide_prefixVec (n : ℕ) (s : lp (fun _ : ℕ ↦ ℝ) 2) :
    optSideN n s = optSquareSide (prefixVec n (s : ℕ → ℝ)) :=
  optSquareSide_truncateSeq_eq_fin n (s : ℕ → ℝ)

/-- Monotonicity of `optSideN m s` in the truncation length `m ≤ n` on `ell2DecCone`. -/
theorem optSideN_mono_n {m n : ℕ} (hmn : m ≤ n) {s : lp (fun _ : ℕ ↦ ℝ) 2}
    (hs : s ∈ ell2DecCone) : optSideN m s ≤ optSideN n s :=
  monotone_optSquareSide_truncateSeq (s : ℕ → ℝ) hs.2 hmn

/-- Every finite truncation side `optSideN n s` is at most `optSideStar s` on `ell2DecCone`. -/
theorem optSideN_le_optSideStar {n : ℕ} {s : lp (fun _ : ℕ ↦ ℝ) 2} (hs : s ∈ ell2DecCone) :
    optSideN n s ≤ optSideStar s := by
  have hsum : Summable (fun i : ℕ ↦ (s i) ^ 2) :=
    ((lp.memℓp s).summable (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)).congr
      fun i ↦ by simp [Real.norm_eq_abs, sq_abs]
  linarith [optSquareSide_sub_truncateSeq_nonneg n hs.2 hsum, optSideN_def n s, optSideStar_def s]

/-- Nonnegative homogeneity of `optSideN n` on `ell2DecCone`. -/
theorem optSideN_smul_nonneg {n : ℕ} {c : ℝ} (hc : 0 ≤ c) {s : lp (fun _ : ℕ ↦ ℝ) 2}
    (hs : s ∈ ell2DecCone) : optSideN n (c • s) = c * optSideN n s := by
  rw [optSideN_eq_optSquareSide_prefixVec, optSideN_eq_optSquareSide_prefixVec,
    show prefixVec n ((c • s : lp (fun _ : ℕ ↦ ℝ) 2) : ℕ → ℝ) =
      fun i ↦ c * prefixVec n (s : ℕ → ℝ) i by ext i; simp [prefixVec_apply]]
  exact optSquareSide_smul_nonneg_of_finite hc fun i ↦ hs.2 i

end ConesAndBridges

/-! ### Axis separation, overlap, and the chain inequality -/

section SeparationAndChains

variable {ι : Type*}

/-- Two squares `i, j` are x-disjoint when `x i + s i ≤ x j` or `x j + s j ≤ x i`. -/
@[expose] def IsXDisjoint (s x : ι → ℝ) (i j : ι) : Prop :=
  x i + s i ≤ x j ∨ x j + s j ≤ x i
theorem isXDisjoint_def (s x : ι → ℝ) (i j : ι) :
    IsXDisjoint s x i j = (x i + s i ≤ x j ∨ x j + s j ≤ x i) := rfl
@[grind =] theorem isXDisjoint_iff {s x : ι → ℝ} {i j : ι} :
    IsXDisjoint s x i j ↔ x i + s i ≤ x j ∨ x j + s j ≤ x i := Iff.rfl
/-- Symmetry of `IsXDisjoint`. -/
theorem IsXDisjoint.symm {s x : ι → ℝ} {i j : ι} (h : IsXDisjoint s x i j) :
    IsXDisjoint s x j i := Or.symm h

/-- Two squares `i, j` x-overlap when `x i < x j + s j` and `x j < x i + s i`. -/
@[expose] def IsXOverlap (s x : ι → ℝ) (i j : ι) : Prop :=
  x i < x j + s j ∧ x j < x i + s i
theorem isXOverlap_def (s x : ι → ℝ) (i j : ι) :
    IsXOverlap s x i j = (x i < x j + s j ∧ x j < x i + s i) := rfl
@[grind =] theorem isXOverlap_iff {s x : ι → ℝ} {i j : ι} :
    IsXOverlap s x i j ↔ x i < x j + s j ∧ x j < x i + s i := Iff.rfl
/-- Symmetry of `IsXOverlap`. -/
theorem IsXOverlap.symm {s x : ι → ℝ} {i j : ι} (h : IsXOverlap s x i j) :
    IsXOverlap s x j i := ⟨h.2, h.1⟩

/-- Two squares `i, j` are y-disjoint when `y i + s i ≤ y j` or `y j + s j ≤ y i`. -/
@[expose] def IsYDisjoint (s y : ι → ℝ) (i j : ι) : Prop :=
  y i + s i ≤ y j ∨ y j + s j ≤ y i
theorem isYDisjoint_def (s y : ι → ℝ) (i j : ι) :
    IsYDisjoint s y i j = (y i + s i ≤ y j ∨ y j + s j ≤ y i) := rfl
@[grind =] theorem isYDisjoint_iff {s y : ι → ℝ} {i j : ι} :
    IsYDisjoint s y i j ↔ y i + s i ≤ y j ∨ y j + s j ≤ y i := Iff.rfl
/-- Symmetry of `IsYDisjoint`. -/
theorem IsYDisjoint.symm {s y : ι → ℝ} {i j : ι} (h : IsYDisjoint s y i j) :
    IsYDisjoint s y j i := Or.symm h

/-- Two squares `i, j` y-overlap when `y i < y j + s j` and `y j < y i + s i`. -/
@[expose] def IsYOverlap (s y : ι → ℝ) (i j : ι) : Prop :=
  y i < y j + s j ∧ y j < y i + s i
theorem isYOverlap_def (s y : ι → ℝ) (i j : ι) :
    IsYOverlap s y i j = (y i < y j + s j ∧ y j < y i + s i) := rfl
@[grind =] theorem isYOverlap_iff {s y : ι → ℝ} {i j : ι} :
    IsYOverlap s y i j ↔ y i < y j + s j ∧ y j < y i + s i := Iff.rfl
/-- Symmetry of `IsYOverlap`. -/
theorem IsYOverlap.symm {s y : ι → ℝ} {i j : ι} (h : IsYOverlap s y i j) :
    IsYOverlap s y j i := ⟨h.2, h.1⟩

/-- `IsXOverlap` is the negation of `IsXDisjoint`. -/
theorem isXOverlap_iff_not_isXDisjoint {s x : ι → ℝ} {i j : ι} :
    IsXOverlap s x i j ↔ ¬ IsXDisjoint s x i j := by
  simp [isXOverlap_iff, isXDisjoint_iff, not_or, not_le, and_comm]

/-- `IsYOverlap` is the negation of `IsYDisjoint`. -/
theorem isYOverlap_iff_not_isYDisjoint {s y : ι → ℝ} {i j : ι} :
    IsYOverlap s y i j ↔ ¬ IsYDisjoint s y i j := by
  simp [isYOverlap_iff, isYDisjoint_iff, not_or, not_le, and_comm]

/-- Absence of x-overlap implies x-disjointness. -/
theorem isXDisjoint_of_not_isXOverlap {s x : ι → ℝ} {i j : ι} (h : ¬ IsXOverlap s x i j) :
    IsXDisjoint s x i j := by by_contra hd; exact h (isXOverlap_iff_not_isXDisjoint.mpr hd)

/-- Absence of y-overlap implies y-disjointness. -/
theorem isYDisjoint_of_not_isYOverlap {s y : ι → ℝ} {i j : ι} (h : ¬ IsYOverlap s y i j) :
    IsYDisjoint s y i j := by by_contra hd; exact h (isYOverlap_iff_not_isYDisjoint.mpr hd)

/-- Distinct x-overlapping positive squares in an axis-parallel packing must be y-disjoint. -/
theorem isYDisjoint_of_isXOverlap {s x y : ι → ℝ} {L : ℝ}
    (hpack : IsAxisParallelSquarePacking s L x y) {i j : ι}
    (hij : i ≠ j) (hi : 0 < s i) (hj : 0 < s j) (hx : IsXOverlap s x i j) :
    IsYDisjoint s y i j := by
  have hnx := isXOverlap_iff_not_isXDisjoint.mp hx
  rcases hpack.2.2 i j hij hi hj with h | h | h | h
  · exact absurd (Or.inl h) hnx
  · exact absurd (Or.inr h) hnx
  · exact Or.inl h
  · exact Or.inr h

/-- Distinct y-overlapping positive squares in an axis-parallel packing must be x-disjoint. -/
theorem isXDisjoint_of_isYOverlap {s x y : ι → ℝ} {L : ℝ}
    (hpack : IsAxisParallelSquarePacking s L x y) {i j : ι}
    (hij : i ≠ j) (hi : 0 < s i) (hj : 0 < s j) (hy : IsYOverlap s y i j) :
    IsXDisjoint s x i j := isYDisjoint_of_isXOverlap hpack.swap_axes hij hi hj hy

private lemma sum_le_of_interval_disjoint (s x : ι → ℝ) :
    ∀ (k : ℕ) (F : Finset ι) (B : ℝ), F.card = k → 0 ≤ B →
      (∀ i ∈ F, 0 < s i ∧ 0 ≤ x i ∧ x i + s i ≤ B) →
      (∀ i ∈ F, ∀ j ∈ F, i ≠ j → IsXDisjoint s x i j) → ∑ i ∈ F, s i ≤ B := by
  classical
  intro k; induction k with
  | zero => intro F B hcard hB _ _; rw [Finset.card_eq_zero.mp hcard, Finset.sum_empty]; exact hB
  | succ k ih =>
    intro F B hcard _ hbox hsep
    obtain ⟨m, hmF, hmax⟩ := F.exists_max_image x (Finset.card_pos.mp (by omega))
    obtain ⟨_, hmx0, hmxB⟩ := hbox m hmF
    have hcard_er : (F.erase m).card = k := by have := Finset.card_erase_of_mem hmF; omega
    have hih := ih (F.erase m) (x m) hcard_er hmx0 (fun j hj ↦ by
      obtain ⟨hjne, hjF⟩ := Finset.mem_erase.mp hj
      obtain ⟨hjs_pos, hjx0, _⟩ := hbox j hjF
      rcases hsep j hjF m hmF hjne with hjm | hmj
      · exact ⟨hjs_pos, hjx0, hjm⟩
      · linarith [hmax j hjF]) fun i hi j hj hij ↦
        hsep i (Finset.mem_of_mem_erase hi) j (Finset.mem_of_mem_erase hj) hij
    linarith [Finset.add_sum_erase F s hmF]

/-- Horizontal chain inequality for pairwise x-disjoint nonnegative squares in `[0, L]^2`. -/
theorem sum_le_of_xDisjoint {s : ι → ℝ} {L : ℝ} {x y : ι → ℝ}
    (hpack : IsAxisParallelSquarePacking s L x y) {I : Finset ι} (hs : ∀ i ∈ I, 0 ≤ s i)
    (hx : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → 0 < s i → 0 < s j → IsXDisjoint s x i j) :
    ∑ i ∈ I, s i ≤ L := by
  classical
  let Ipos : Finset ι := I.filter fun i ↦ 0 < s i
  have hsum : ∑ i ∈ I, s i = ∑ i ∈ Ipos, s i := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun i hi ↦ ?_
    by_cases hpos : 0 < s i <;> [simp [hpos]; simp [le_antisymm (not_lt.mp hpos) (hs i hi)]]
  rw [hsum]
  refine sum_le_of_interval_disjoint s x Ipos.card Ipos L rfl hpack.nonneg
    (fun i hi ↦ ?_) (fun i hi j hj hij ↦
      hx i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1 hij
        (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2)
  obtain ⟨hx0, hxL, _, _⟩ := hpack.2.1 i (Finset.mem_filter.mp hi).2
  exact ⟨(Finset.mem_filter.mp hi).2, hx0, hxL⟩

/-- Vertical chain inequality for pairwise y-disjoint nonnegative squares in `[0, L]^2`. -/
theorem sum_le_of_yDisjoint {s : ι → ℝ} {L : ℝ} {x y : ι → ℝ}
    (hpack : IsAxisParallelSquarePacking s L x y) {I : Finset ι} (hs : ∀ i ∈ I, 0 ≤ s i)
    (hy : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → 0 < s i → 0 < s j → IsYDisjoint s y i j) :
    ∑ i ∈ I, s i ≤ L := sum_le_of_xDisjoint hpack.swap_axes hs hy

/-- For `n ≥ 2` and any nonnegative vector `s : Fin n → ℝ`, `s 0 + s 1 ≤ optSquareSide s`. -/
theorem add_le_optSquareSide_two {n : ℕ} (hn : 2 ≤ n) {s : Fin n → ℝ} (hs : ∀ i, 0 ≤ s i) :
    s ⟨0, by omega⟩ + s ⟨1, by omega⟩ ≤ optSquareSide s := by
  obtain ⟨x, y, hpack⟩ := hasAxisParallelSquarePacking_optSquareSide_finite hs
  let i0 : Fin n := ⟨0, by omega⟩; let i1 : Fin n := ⟨1, by omega⟩
  rcases (hs i0).eq_or_lt with h0 | h0pos
  · linarith [hpack.le_side i1]
  · rcases (hs i1).eq_or_lt with h1 | h1pos
    · linarith [hpack.le_side i0]
    · obtain ⟨hx0, hx0L, hy0, hy0L⟩ := hpack.2.1 i0 h0pos
      obtain ⟨hx1, hx1L, hy1, hy1L⟩ := hpack.2.1 i1 h1pos
      rcases hpack.2.2 i0 i1 (by simp [i0, i1, Fin.ext_iff]) h0pos h1pos with h | h | h | h <;>
        linarith

/-- For `n ≥ 2` and `s ∈ ell2DecCone`, `s 0 + s 1 ≤ optSideN n s`. -/
theorem add_le_optSideN_two {n : ℕ} (hn : 2 ≤ n) {s : lp (fun _ : ℕ ↦ ℝ) 2}
    (hs : s ∈ ell2DecCone) : s 0 + s 1 ≤ optSideN n s := by
  rw [optSideN_eq_optSquareSide_prefixVec]; exact add_le_optSquareSide_two hn fun i ↦ hs.2 i

/-- For `s ∈ ell2DecCone`, `s 0 + s 1 ≤ optSideStar s`. -/
theorem add_le_optSideStar_two {s : lp (fun _ : ℕ ↦ ℝ) 2} (hs : s ∈ ell2DecCone) :
    s 0 + s 1 ≤ optSideStar s :=
  (add_le_optSideN_two (le_refl 2) hs).trans (optSideN_le_optSideStar hs)

end SeparationAndChains

/-! ### Packing strategies, deletion, representation, and positive-side reduction -/

section StrategiesAndRepresentation

/-- A Boolean relation on `Fin n` is a strict partial order when it is irreflexive and
transitive. -/
@[expose] def IsStrictOrderBool {n : ℕ} (r : Fin n → Fin n → Bool) : Prop :=
  (∀ i, r i i = false) ∧ (∀ i j k, r i j = true → r j k = true → r i k = true)
theorem isStrictOrderBool_def {n : ℕ} (r : Fin n → Fin n → Bool) :
    IsStrictOrderBool r =
      ((∀ i, r i i = false) ∧ (∀ i j k, r i j = true → r j k = true → r i k = true)) := rfl
@[grind =] theorem isStrictOrderBool_iff {n : ℕ} {r : Fin n → Fin n → Bool} :
    IsStrictOrderBool r ↔
      (∀ i, r i i = false) ∧ (∀ i j k, r i j = true → r j k = true → r i k = true) := Iff.rfl
/-- Decidability of `IsStrictOrderBool` on `Fin n`. -/
instance instDecidableIsStrictOrderBool {n : ℕ} (r : Fin n → Fin n → Bool) :
    Decidable (IsStrictOrderBool r) := decidable_of_iff' _ isStrictOrderBool_iff

/-- A pair `(h, v)` of Boolean relations on `Fin n` defines a packing strategy when both are strict
partial orders and every pair of distinct indices is comparable in at least one order. -/
@[expose] def IsPackingStrategyRel {n : ℕ} (h v : Fin n → Fin n → Bool) : Prop :=
  IsStrictOrderBool h ∧ IsStrictOrderBool v ∧
    ∀ i j : Fin n, i ≠ j → h i j = true ∨ h j i = true ∨ v i j = true ∨ v j i = true
theorem isPackingStrategyRel_def {n : ℕ} (h v : Fin n → Fin n → Bool) :
    IsPackingStrategyRel h v =
      (IsStrictOrderBool h ∧ IsStrictOrderBool v ∧
        ∀ i j : Fin n, i ≠ j → h i j = true ∨ h j i = true ∨ v i j = true ∨ v j i = true) := rfl
@[grind =] theorem isPackingStrategyRel_iff {n : ℕ} {h v : Fin n → Fin n → Bool} :
    IsPackingStrategyRel h v ↔
      IsStrictOrderBool h ∧ IsStrictOrderBool v ∧
        ∀ i j : Fin n, i ≠ j → h i j = true ∨ h j i = true ∨ v i j = true ∨ v j i = true := Iff.rfl
/-- Decidability of `IsPackingStrategyRel` on `Fin n`. -/
instance instDecidableIsPackingStrategyRel {n : ℕ} (h v : Fin n → Fin n → Bool) :
    Decidable (IsPackingStrategyRel h v) := decidable_of_iff' _ isPackingStrategyRel_iff

/-- A packing strategy on `n` squares: a pair `(horiz, vert)` of Boolean strict partial orders on
`Fin n` such that every pair of distinct indices is comparable in at least one order. -/
@[ext]
structure PackingStrategy (n : ℕ) where
  /-- Horizontal strict partial order `i ≺_h j` encoded as a Boolean relation. -/
  horiz : Fin n → Fin n → Bool
  /-- Vertical strict partial order `i ≺_v j` encoded as a Boolean relation. -/
  vert : Fin n → Fin n → Bool
  /-- Validity of the horizontal and vertical strict partial orders. -/
  rel_isPackingStrategy : IsPackingStrategyRel horiz vert

/-- Decidable equality on `PackingStrategy n`. -/
instance instDecidableEqPackingStrategy (n : ℕ) : DecidableEq (PackingStrategy n) :=
  fun σ τ ↦ decidable_of_iff (σ.horiz = τ.horiz ∧ σ.vert = τ.vert)
    ⟨fun ⟨hh, hv⟩ ↦ PackingStrategy.ext hh hv, fun h ↦ ⟨h ▸ rfl, h ▸ rfl⟩⟩

/-- Finiteness of the type of all packing strategies on `n` squares. -/
instance instFintypePackingStrategy (n : ℕ) : Fintype (PackingStrategy n) :=
  Fintype.ofEquiv
    {p : (Fin n → Fin n → Bool) × (Fin n → Fin n → Bool) // IsPackingStrategyRel p.1 p.2}
    { toFun := fun p ↦ ⟨p.1.1, p.1.2, p.2⟩
      invFun := fun σ ↦ ⟨(σ.horiz, σ.vert), σ.rel_isPackingStrategy⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }

/-- Default horizontal-chain packing strategy on `Fin n`. -/
instance instInhabitedPackingStrategy (n : ℕ) : Inhabited (PackingStrategy n) :=
  ⟨⟨fun i j ↦ decide (i < j), fun _ _ ↦ false, by
    refine ⟨⟨fun _ ↦ by simp, fun _ _ _ hij hjk ↦ ?_⟩,
      ⟨fun _ ↦ rfl, fun _ _ _ h _ ↦ by simp at h⟩, fun i j hij ↦ ?_⟩
    · simp only [decide_eq_true_eq] at hij hjk ⊢; exact hij.trans hjk
    · exact (lt_or_gt_of_ne hij).imp (fun h ↦ by simp [h]) (fun h ↦ Or.inl (by simp [h]))⟩⟩

@[simp, grind =] theorem PackingStrategy.horiz_irrefl {n : ℕ} (σ : PackingStrategy n) (i : Fin n) :
    σ.horiz i i = false := σ.rel_isPackingStrategy.1.1 i
theorem PackingStrategy.horiz_trans {n : ℕ} (σ : PackingStrategy n) {i j k : Fin n}
    (hij : σ.horiz i j = true) (hjk : σ.horiz j k = true) : σ.horiz i k = true :=
  σ.rel_isPackingStrategy.1.2 i j k hij hjk
@[simp, grind =] theorem PackingStrategy.vert_irrefl {n : ℕ} (σ : PackingStrategy n) (i : Fin n) :
    σ.vert i i = false := σ.rel_isPackingStrategy.2.1.1 i
theorem PackingStrategy.vert_trans {n : ℕ} (σ : PackingStrategy n) {i j k : Fin n}
    (hij : σ.vert i j = true) (hjk : σ.vert j k = true) : σ.vert i k = true :=
  σ.rel_isPackingStrategy.2.1.2 i j k hij hjk
theorem PackingStrategy.comparable {n : ℕ} (σ : PackingStrategy n) {i j : Fin n} (hij : i ≠ j) :
    σ.horiz i j = true ∨ σ.horiz j i = true ∨ σ.vert i j = true ∨ σ.vert j i = true :=
  σ.rel_isPackingStrategy.2.2 i j hij

/-- A chain of a packing strategy `σ` is a nonempty subset of `Fin n` totally ordered by either
`σ.horiz` or `σ.vert`. -/
@[expose] def IsStrategyChain {n : ℕ} (σ : PackingStrategy n) (I : Finset (Fin n)) : Prop :=
  I.Nonempty ∧
    ((∀ i ∈ I, ∀ j ∈ I, i ≠ j → σ.horiz i j = true ∨ σ.horiz j i = true) ∨
      (∀ i ∈ I, ∀ j ∈ I, i ≠ j → σ.vert i j = true ∨ σ.vert j i = true))
theorem isStrategyChain_def {n : ℕ} (σ : PackingStrategy n) (I : Finset (Fin n)) :
    IsStrategyChain σ I =
      (I.Nonempty ∧
        ((∀ i ∈ I, ∀ j ∈ I, i ≠ j → σ.horiz i j = true ∨ σ.horiz j i = true) ∨
          (∀ i ∈ I, ∀ j ∈ I, i ≠ j → σ.vert i j = true ∨ σ.vert j i = true))) := rfl
@[grind =] theorem isStrategyChain_iff {n : ℕ} {σ : PackingStrategy n} {I : Finset (Fin n)} :
    IsStrategyChain σ I ↔
      I.Nonempty ∧
        ((∀ i ∈ I, ∀ j ∈ I, i ≠ j → σ.horiz i j = true ∨ σ.horiz j i = true) ∨
          (∀ i ∈ I, ∀ j ∈ I, i ≠ j → σ.vert i j = true ∨ σ.vert j i = true)) := Iff.rfl
/-- Decidability of `IsStrategyChain`. -/
instance instDecidableIsStrategyChain {n : ℕ} (σ : PackingStrategy n)
    (I : Finset (Fin n)) : Decidable (IsStrategyChain σ I) :=
      decidable_of_iff' _ isStrategyChain_iff

/-- The finite set `𝒞(σ)` of all chains of a packing strategy `σ`. -/
@[expose] def strategyChains {n : ℕ} (σ : PackingStrategy n) : Finset (Finset (Fin n)) :=
  Finset.univ.filter (IsStrategyChain σ)
theorem strategyChains_def {n : ℕ} (σ : PackingStrategy n) :
    strategyChains σ = Finset.univ.filter (IsStrategyChain σ) := rfl
@[simp, grind =] theorem mem_strategyChains_iff {n : ℕ} {σ : PackingStrategy n}
    {I : Finset (Fin n)} : I ∈ strategyChains σ ↔ IsStrategyChain σ I := by simp [strategyChains]

theorem singleton_mem_strategyChains {n : ℕ} (σ : PackingStrategy n) (i : Fin n) :
    {i} ∈ strategyChains σ :=
  mem_strategyChains_iff.mpr ⟨Finset.singleton_nonempty i, Or.inl fun a ha b hb hab ↦ by
    simp only [Finset.mem_singleton] at ha hb; exact (hab (ha.trans hb.symm)).elim⟩

theorem strategyChains_nonempty {n : ℕ} (hn : 0 < n) (σ : PackingStrategy n) :
    (strategyChains σ).Nonempty := ⟨{⟨0, hn⟩}, singleton_mem_strategyChains σ ⟨0, hn⟩⟩

/-- The cost `ℓ_σ(v) = max_{I ∈ 𝒞(σ)} ∑_{i ∈ I} v_i` of a packing strategy `σ` at `v : Fin n → ℝ`
(with `0` when `n = 0`). -/
@[expose] def strategyCost {n : ℕ} (σ : PackingStrategy n) (v : Fin n → ℝ) : ℝ :=
  if h : 0 < n then (strategyChains σ).sup' (strategyChains_nonempty h σ) (fun I ↦ ∑ i ∈ I, v i)
  else 0
theorem strategyCost_def {n : ℕ} (σ : PackingStrategy n) (v : Fin n → ℝ) :
    strategyCost σ v =
      if h : 0 < n then (strategyChains σ).sup' (strategyChains_nonempty h σ) (fun I ↦ ∑ i ∈ I, v i)
      else 0 := rfl

theorem sum_le_strategyCost_of_mem_chains {n : ℕ} {σ : PackingStrategy n} {I : Finset (Fin n)}
    (hI : I ∈ strategyChains σ) (v : Fin n → ℝ) : ∑ i ∈ I, v i ≤ strategyCost σ v := by
  obtain ⟨i₀, _⟩ := (mem_strategyChains_iff.mp hI).1
  rw [strategyCost_def, dite_eq_left (Nat.lt_of_le_of_lt (Nat.zero_le _) i₀.isLt)]
  exact Finset.le_sup' (fun J : Finset (Fin n) ↦ ∑ i ∈ J, v i) hI

theorem strategyCost_le_iff {n : ℕ} (hn : 0 < n) (σ : PackingStrategy n) (v : Fin n → ℝ) (L : ℝ) :
    strategyCost σ v ≤ L ↔ ∀ I ∈ strategyChains σ, ∑ i ∈ I, v i ≤ L := by
  rw [strategyCost_def, dite_eq_left hn, Finset.sup'_le_iff]

theorem strategyCost_nonneg {n : ℕ} (σ : PackingStrategy n) {v : Fin n → ℝ} (hv : ∀ i, 0 ≤ v i) :
    0 ≤ strategyCost σ v := by
  by_cases hn : 0 < n
  · exact (hv ⟨0, hn⟩).trans
      (by simpa using sum_le_strategyCost_of_mem_chains (singleton_mem_strategyChains σ ⟨0, hn⟩) v)
  · simp [strategyCost_def, hn]

/-- Subadditivity of `strategyCost σ` on `Fin n → ℝ`. -/
theorem strategyCost_add_le {n : ℕ} (σ : PackingStrategy n) (v w : Fin n → ℝ) :
    strategyCost σ (v + w) ≤ strategyCost σ v + strategyCost σ w := by
  by_cases hn : 0 < n
  · rw [strategyCost_le_iff hn]; intro I hI; simp only [Pi.add_apply, Finset.sum_add_distrib]
    exact add_le_add (sum_le_strategyCost_of_mem_chains hI v)
      (sum_le_strategyCost_of_mem_chains hI w)
  · simp [strategyCost_def, hn]

/-- Nonnegative homogeneity of `strategyCost σ` on `Fin n → ℝ`. -/
theorem strategyCost_smul_nonneg {n : ℕ} (σ : PackingStrategy n) {c : ℝ} (hc : 0 ≤ c)
    (v : Fin n → ℝ) : strategyCost σ (c • v) = c * strategyCost σ v := by
  by_cases hn : 0 < n
  · refine le_antisymm ((strategyCost_le_iff hn σ _ _).mpr fun I hI ↦ ?_) ?_
    · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (sum_le_strategyCost_of_mem_chains hI v) hc
    · obtain ⟨I, hI, heq⟩ := Finset.exists_mem_eq_sup' (strategyChains_nonempty hn σ)
        (fun J ↦ ∑ i ∈ J, v i)
      rw [strategyCost_def, dite_eq_left hn, heq, Finset.mul_sum]
      simpa [Pi.smul_apply, smul_eq_mul] using sum_le_strategyCost_of_mem_chains hI (c • v)
  · simp [strategyCost_def, hn]

@[simp, grind =] theorem strategyCost_zero {n : ℕ} (σ : PackingStrategy n) :
    strategyCost σ 0 = 0 := by
  simpa using strategyCost_smul_nonneg σ le_rfl (0 : Fin n → ℝ)

/-- Global convexity of `strategyCost σ` on `Fin n → ℝ`. -/
theorem convexOn_strategyCost {n : ℕ} (σ : PackingStrategy n) :
    ConvexOn ℝ Set.univ (strategyCost σ) :=
  ⟨convex_univ, fun _ _ _ _ a b ha hb _ ↦ by
    simp only [smul_eq_mul]
    exact (strategyCost_add_le σ _ _).trans_eq <| by
      rw [strategyCost_smul_nonneg σ ha, strategyCost_smul_nonneg σ hb]⟩

/-- Convexity of the lifted strategy cost `s ↦ strategyCost σ (prefixVec n s)` on `ell2DecCone`. -/
theorem convexOn_strategyCost_ell2DecCone {n : ℕ} (σ : PackingStrategy n) :
    ConvexOn ℝ ell2DecCone
      (fun s : lp (fun _ : ℕ ↦ ℝ) 2 ↦ strategyCost σ (prefixVec n (s : ℕ → ℝ))) := by
  refine ⟨convex_ell2DecCone, fun s _ t _ a b ha hb hab ↦ ?_⟩
  have hpre : prefixVec n ((a • s + b • t : lp (fun _ : ℕ ↦ ℝ) 2) : ℕ → ℝ) =
      a • prefixVec n (s : ℕ → ℝ) + b • prefixVec n (t : ℕ → ℝ) := by
    ext i
    simp only [prefixVec_apply, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
  dsimp only; rw [hpre]
  simpa only [smul_eq_mul] using (convexOn_strategyCost σ).2
    (Set.mem_univ (prefixVec n (s : ℕ → ℝ))) (Set.mem_univ (prefixVec n (t : ℕ → ℝ))) ha hb hab

private lemma continuous_finset_sup' {α β : Type*} [TopologicalSpace β] (S : Finset α)
    (hS : S.Nonempty) (f : α → β → ℝ) (hf : ∀ a ∈ S, Continuous (f a)) :
    Continuous (fun x ↦ S.sup' hS (f · x)) := by
  classical
  induction S using Finset.induction with
  | empty => exact absurd rfl hS.ne_empty
  | @insert a T ha ih =>
    rcases T.eq_empty_or_nonempty with rfl | hT
    · simpa using hf a (Finset.mem_singleton_self a)
    · simp only [Finset.sup'_insert hT]
      exact (hf a (Finset.mem_insert_self a T)).max
        (ih hT fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma continuous_sum_finset {α : Type*} (I : Finset α) :
    Continuous (fun v : α → ℝ ↦ ∑ i ∈ I, v i) := by
  classical
  induction I using Finset.induction with
  | empty => simpa using continuous_const
  | @insert a T ha ih =>
    rw [show (fun v : α → ℝ ↦ ∑ i ∈ insert a T, v i) = fun v ↦ v a + ∑ i ∈ T, v i
      from funext fun v ↦ Finset.sum_insert ha]
    exact (continuous_apply a).add ih

/-- Continuity of `strategyCost σ` on `Fin n → ℝ`. -/
theorem continuous_strategyCost {n : ℕ} (σ : PackingStrategy n) : Continuous (strategyCost σ) := by
  by_cases hn : 0 < n
  · rw [show strategyCost σ = fun v ↦
        (strategyChains σ).sup' (strategyChains_nonempty hn σ) (fun I ↦ ∑ i ∈ I, v i)
      from funext fun _ ↦ dite_eq_left hn]
    exact continuous_finset_sup' _ _ _ fun I _ ↦ continuous_sum_finset I
  · rw [show strategyCost σ = fun _ ↦ 0 from funext fun _ ↦ dite_eq_right hn]
    exact continuous_const

/-- A finite family `S` of packing strategies on `n` squares is complete if it achieves
`optSquareSide v` as a minimum over `S` for every `v ∈ decNonnegCone n`. -/
@[expose] def IsCompleteStrategyFamily {n : ℕ} (S : Finset (PackingStrategy n)) : Prop :=
  ∀ v ∈ decNonnegCone n,
    (∀ σ ∈ S, optSquareSide v ≤ strategyCost σ v) ∧ ∃ σ ∈ S, strategyCost σ v = optSquareSide v
theorem isCompleteStrategyFamily_def {n : ℕ} (S : Finset (PackingStrategy n)) :
    IsCompleteStrategyFamily S =
      (∀ v ∈ decNonnegCone n,
        (∀ σ ∈ S, optSquareSide v ≤ strategyCost σ v) ∧
          ∃ σ ∈ S, strategyCost σ v = optSquareSide v) := rfl
@[grind =] theorem isCompleteStrategyFamily_iff {n : ℕ} {S : Finset (PackingStrategy n)} :
    IsCompleteStrategyFamily S ↔
      ∀ v ∈ decNonnegCone n,
        (∀ σ ∈ S, optSquareSide v ≤ strategyCost σ v) ∧
          ∃ σ ∈ S, strategyCost σ v = optSquareSide v := Iff.rfl

/-- Characterization of `IsCompleteStrategyFamily` via `Finset.inf'`. -/
theorem isCompleteStrategyFamily_iff_inf' {n : ℕ} {S : Finset (PackingStrategy n)}
    (hS : S.Nonempty) :
    IsCompleteStrategyFamily S ↔
      ∀ v ∈ decNonnegCone n, S.inf' hS (fun σ ↦ strategyCost σ v) = optSquareSide v := by
  refine ⟨fun h v hv ↦ ?_, fun h v hv ↦ ⟨fun σ hσS ↦ (h v hv) ▸ Finset.inf'_le _ hσS, ?_⟩⟩
  · obtain ⟨hge, σ, hσS, hσeq⟩ := h v hv
    exact le_antisymm (hσeq ▸ Finset.inf'_le _ hσS) (Finset.le_inf' _ _ hge)
  · obtain ⟨σ, hσS, hmin⟩ := Finset.exists_mem_eq_inf' hS (fun τ ↦ strategyCost τ v)
    exact ⟨σ, hσS, hmin.symm.trans (h v hv)⟩

/-- A placement `(x, y)` of squares with side lengths `s` follows strategy `σ` if every positive
pair ordered by `σ.horiz` (resp. `σ.vert`) satisfies horizontal (resp. vertical) separation. -/
@[expose] def FollowsStrategy {n : ℕ} (σ : PackingStrategy n) (s x y : Fin n → ℝ) : Prop :=
  (∀ i j, 0 < s i → 0 < s j → σ.horiz i j = true → x i + s i ≤ x j) ∧
    (∀ i j, 0 < s i → 0 < s j → σ.vert i j = true → y i + s i ≤ y j)
theorem followsStrategy_def {n : ℕ} (σ : PackingStrategy n) (s x y : Fin n → ℝ) :
    FollowsStrategy σ s x y =
      ((∀ i j, 0 < s i → 0 < s j → σ.horiz i j = true → x i + s i ≤ x j) ∧
        (∀ i j, 0 < s i → 0 < s j → σ.vert i j = true → y i + s i ≤ y j)) := rfl
@[grind =] theorem followsStrategy_iff {n : ℕ} {σ : PackingStrategy n} {s x y : Fin n → ℝ} :
    FollowsStrategy σ s x y ↔
      (∀ i j, 0 < s i → 0 < s j → σ.horiz i j = true → x i + s i ≤ x j) ∧
        (∀ i j, 0 < s i → 0 < s j → σ.vert i j = true → y i + s i ≤ y j) := Iff.rfl

/-- Delete the last square from a packing strategy on `n + 1` squares by restricting `horiz` and
`vert` along `Fin.castSucc`. -/
@[expose] def PackingStrategy.deleteLast {n : ℕ} (σ : PackingStrategy (n + 1)) :
    PackingStrategy n where
  horiz i j := σ.horiz i.castSucc j.castSucc
  vert i j := σ.vert i.castSucc j.castSucc
  rel_isPackingStrategy :=
    ⟨⟨fun i ↦ σ.horiz_irrefl i.castSucc, fun _ _ _ hij hjk ↦ σ.horiz_trans hij hjk⟩,
     ⟨fun i ↦ σ.vert_irrefl i.castSucc, fun _ _ _ hij hjk ↦ σ.vert_trans hij hjk⟩,
     fun _ _ hij ↦ σ.comparable ((Fin.castSucc_injective n).ne hij)⟩

theorem PackingStrategy.deleteLast_def {n : ℕ} (σ : PackingStrategy (n + 1)) :
    σ.deleteLast =
      ⟨fun i j ↦ σ.horiz i.castSucc j.castSucc, fun i j ↦ σ.vert i.castSucc j.castSucc,
       σ.deleteLast.rel_isPackingStrategy⟩ := rfl
@[simp, grind =] theorem PackingStrategy.deleteLast_horiz {n : ℕ} (σ : PackingStrategy (n + 1))
    (i j : Fin n) : σ.deleteLast.horiz i j = σ.horiz i.castSucc j.castSucc := rfl
@[simp, grind =] theorem PackingStrategy.deleteLast_vert {n : ℕ} (σ : PackingStrategy (n + 1))
    (i j : Fin n) : σ.deleteLast.vert i j = σ.vert i.castSucc j.castSucc := rfl

/-- Deleting the last square from `σ : PackingStrategy (n + 1)` matches evaluating `strategyCost σ`
at `Fin.snoc v 0` for any nonnegative `v : Fin n → ℝ`. -/
theorem strategyCost_deleteLast {n : ℕ} (σ : PackingStrategy (n + 1)) {v : Fin n → ℝ}
    (hv : ∀ i, 0 ≤ v i) : strategyCost σ.deleteLast v = strategyCost σ (Fin.snoc v 0) := by
  let w : Fin (n + 1) → ℝ := Fin.snoc v 0
  change strategyCost σ.deleteLast v = strategyCost σ w
  by_cases hn : 0 < n
  · refine le_antisymm ((strategyCost_le_iff hn σ.deleteLast _ _).mpr fun I hI ↦ ?_)
      ((strategyCost_le_iff (Nat.succ_pos n) σ _ _).mpr fun J hJ ↦ ?_)
    · obtain ⟨hIne, hIord⟩ := mem_strategyChains_iff.mp hI
      let J : Finset (Fin (n + 1)) := I.map ⟨Fin.castSucc, Fin.castSucc_injective n⟩
      have hJ : J ∈ strategyChains σ := mem_strategyChains_iff.mpr ⟨hIne.map, hIord.imp
        (fun hhor a ha b hb hab ↦ by
          obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp ha; obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hb
          exact hhor i hi j hj fun h ↦ hab (congrArg Fin.castSucc h))
        (fun hver a ha b hb hab ↦ by
          obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp ha; obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hb
          exact hver i hi j hj fun h ↦ hab (congrArg Fin.castSucc h))⟩
      exact (show ∑ k ∈ J, w k = ∑ i ∈ I, v i by simp [J, w]) ▸
        sum_le_strategyCost_of_mem_chains hJ w
    · let I : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ i.castSucc ∈ J
      have hsum_eq : ∑ k ∈ J, w k = ∑ i ∈ I, v i := by
        let f : Fin (n + 1) → ℝ := fun k ↦ if k ∈ J then w k else 0
        have h1 : ∑ k ∈ J, w k = ∑ k : Fin (n + 1), f k := by simp [f]
        have h2 : f (Fin.last n) = 0 := by simp [f, w]
        rw [h1, Fin.sum_univ_castSucc, h2, add_zero]
        simp [show ∀ i : Fin n, f i.castSucc = if i.castSucc ∈ J then v i else 0 from
          fun _ ↦ by simp [f, w], I, Finset.sum_filter]
      rw [hsum_eq]
      by_cases hIne : I.Nonempty
      · exact sum_le_strategyCost_of_mem_chains (mem_strategyChains_iff.mpr ⟨hIne,
          (mem_strategyChains_iff.mp hJ).2.imp
            (fun hhor i hi j hj hij ↦ hhor i.castSucc (Finset.mem_filter.mp hi).2 j.castSucc
              (Finset.mem_filter.mp hj).2 ((Fin.castSucc_injective n).ne hij))
            (fun hver i hi j hj hij ↦ hver i.castSucc (Finset.mem_filter.mp hi).2 j.castSucc
              (Finset.mem_filter.mp hj).2 ((Fin.castSucc_injective n).ne hij))⟩) v
      · rw [Finset.not_nonempty_iff_eq_empty.mp hIne, Finset.sum_empty]
        exact strategyCost_nonneg σ.deleteLast hv
  · obtain rfl := Nat.eq_zero_of_not_pos hn
    rw [show w = 0 by ext k; simp [w, Fin.snoc], strategyCost_zero]; simp [strategyCost_def]

/-- Packing strategy on `Fin n` canonically induced by a concrete axis-parallel square packing
`hpack` with strictly positive side lengths `hs : ∀ i, 0 < s i`. -/
@[expose] noncomputable def packingStrategyOfPacking {n : ℕ} {s : Fin n → ℝ} {L : ℝ}
    {x y : Fin n → ℝ} (hpack : IsAxisParallelSquarePacking s L x y) (hs : ∀ i, 0 < s i) :
    PackingStrategy n := by
  classical
  refine ⟨fun i j ↦ decide (x i + s i ≤ x j), fun i j ↦ decide (y i + s i ≤ y j),
    ⟨⟨fun i ↦ ?_, fun i j k hij hjk ↦ ?_⟩, ⟨fun i ↦ ?_, fun i j k hij hjk ↦ ?_⟩, fun i j hij ↦ ?_⟩⟩
  · simp only [decide_eq_false_iff_not, not_le]; linarith [hs i]
  · simp only [decide_eq_true_eq] at hij hjk ⊢; linarith [hs j]
  · simp only [decide_eq_false_iff_not, not_le]; linarith [hs i]
  · simp only [decide_eq_true_eq] at hij hjk ⊢; linarith [hs j]
  · simp only [decide_eq_true_eq]; exact hpack.2.2 i j hij (hs i) (hs j)

theorem packingStrategyOfPacking_def {n : ℕ} {s : Fin n → ℝ} {L : ℝ} {x y : Fin n → ℝ}
    (hpack : IsAxisParallelSquarePacking s L x y) (hs : ∀ i, 0 < s i) :
    (∀ i j, (packingStrategyOfPacking hpack hs).horiz i j = true ↔ x i + s i ≤ x j) ∧
      (∀ i j, (packingStrategyOfPacking hpack hs).vert i j = true ↔ y i + s i ≤ y j) := by
  classical
  exact ⟨fun i j ↦ by simp [packingStrategyOfPacking], fun i j ↦ by simp [packingStrategyOfPacking]⟩
@[simp, grind =] theorem packingStrategyOfPacking_horiz_iff {n : ℕ} {s : Fin n → ℝ} {L : ℝ}
    {x y : Fin n → ℝ} (hpack : IsAxisParallelSquarePacking s L x y) (hs : ∀ i, 0 < s i)
    (i j : Fin n) : (packingStrategyOfPacking hpack hs).horiz i j = true ↔ x i + s i ≤ x j :=
  (packingStrategyOfPacking_def hpack hs).1 i j
@[simp, grind =] theorem packingStrategyOfPacking_vert_iff {n : ℕ} {s : Fin n → ℝ} {L : ℝ}
    {x y : Fin n → ℝ} (hpack : IsAxisParallelSquarePacking s L x y) (hs : ∀ i, 0 < s i)
    (i j : Fin n) : (packingStrategyOfPacking hpack hs).vert i j = true ↔ y i + s i ≤ y j :=
  (packingStrategyOfPacking_def hpack hs).2 i j

/-- A nonempty `I : Finset (Fin n)` is a chain of `packingStrategyOfPacking hpack hs` if and only
if `I` is pairwise x-disjoint or pairwise y-disjoint. -/
theorem isStrategyChain_packingStrategyOfPacking_iff {n : ℕ} {s : Fin n → ℝ} {L : ℝ}
    {x y : Fin n → ℝ} (hpack : IsAxisParallelSquarePacking s L x y) (hs : ∀ i, 0 < s i)
    {I : Finset (Fin n)} (hI : I.Nonempty) :
    IsStrategyChain (packingStrategyOfPacking hpack hs) I ↔
      (∀ i ∈ I, ∀ j ∈ I, i ≠ j → IsXDisjoint s x i j) ∨
        (∀ i ∈ I, ∀ j ∈ I, i ≠ j → IsYDisjoint s y i j) := by
  simp [isStrategyChain_iff, hI, isXDisjoint_iff, isYDisjoint_iff]

private def chainsEndingAt {n : ℕ} (r : Fin n → Fin n → Bool) (j : Fin n) :
    Finset (Finset (Fin n)) :=
  Finset.univ.filter fun I ↦ j ∈ I ∧ (∀ i ∈ I, i ≠ j → r i j = true) ∧
    (∀ a ∈ I, ∀ b ∈ I, a ≠ b → r a b = true ∨ r b a = true)

private lemma singleton_mem_chainsEndingAt {n : ℕ} (r : Fin n → Fin n → Bool) (j : Fin n) :
    {j} ∈ chainsEndingAt r j := by
  simp only [chainsEndingAt, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨Finset.mem_singleton_self j, fun _ hi hne ↦ (hne (Finset.mem_singleton.mp hi)).elim,
    fun _ ha _ hb hab ↦
      (hab ((Finset.mem_singleton.mp ha).trans (Finset.mem_singleton.mp hb).symm)).elim⟩

private lemma chainsEndingAt_nonempty {n : ℕ} (r : Fin n → Fin n → Bool) (j : Fin n) :
    (chainsEndingAt r j).Nonempty := ⟨{j}, singleton_mem_chainsEndingAt r j⟩

private def longestPredSum {n : ℕ} (r : Fin n → Fin n → Bool) (v : Fin n → ℝ) (j : Fin n) : ℝ :=
  (chainsEndingAt r j).sup' (chainsEndingAt_nonempty r j) (fun I ↦ ∑ i ∈ I.erase j, v i)

private lemma longestPredSum_nonneg {n : ℕ} (r : Fin n → Fin n → Bool) (v : Fin n → ℝ)
    (j : Fin n) : 0 ≤ longestPredSum r v j := by
  have hle : ∑ i ∈ ({j} : Finset (Fin n)).erase j, v i ≤ longestPredSum r v j :=
    Finset.le_sup' (s := chainsEndingAt r j)
      (f := fun I : Finset (Fin n) ↦ ∑ i ∈ I.erase j, v i) (singleton_mem_chainsEndingAt r j)
  simpa using hle

private lemma longestPredSum_add_le {n : ℕ} {r : Fin n → Fin n → Bool} {v : Fin n → ℝ} {L : ℝ}
    (j : Fin n) (hbound : ∀ I ∈ chainsEndingAt r j, ∑ i ∈ I, v i ≤ L) :
    longestPredSum r v j + v j ≤ L := by
  have hle : longestPredSum r v j ≤ L - v j :=
    (Finset.sup'_le_iff (chainsEndingAt_nonempty r j) _).mpr fun I hI ↦ by
      linarith [Finset.sum_erase_add I v (Finset.mem_filter.mp hI).2.1, hbound I hI]
  linarith

private lemma longestPredSum_sep {n : ℕ} {r : Fin n → Fin n → Bool} (hr : IsStrictOrderBool r)
    (v : Fin n → ℝ) {i j : Fin n} (hij : r i j = true) :
    longestPredSum r v i + v i ≤ longestPredSum r v j := by
  have hle : longestPredSum r v i ≤ longestPredSum r v j - v i := by
    refine (Finset.sup'_le_iff (chainsEndingAt_nonempty r i) _).mpr fun I hI ↦ ?_
    obtain ⟨hiI, hIend, hItot⟩ := (Finset.mem_filter.mp hI).2
    have hto_j : ∀ k ∈ I, r k j = true := fun k hkI ↦
      if hki : k = i then hki ▸ hij else hr.2 k i j (hIend k hkI hki) hij
    have hjnot : j ∉ I := fun hjI ↦ by have hjj := hto_j j hjI; rw [hr.1 j] at hjj; simp at hjj
    have hIns : insert j I ∈ chainsEndingAt r j := by
      simp only [chainsEndingAt, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨Finset.mem_insert_self j I,
        fun k hk hkj ↦ hto_j k ((Finset.mem_insert.mp hk).resolve_left hkj), fun a ha b hb hab ↦ ?_⟩
      rcases Finset.mem_insert.mp ha with rfl | haI <;>
        rcases Finset.mem_insert.mp hb with rfl | hbI
      · exact (hab rfl).elim
      · exact Or.inr (hto_j b hbI)
      · exact Or.inl (hto_j a haI)
      · exact hItot a haI b hbI hab
    have hsup : ∑ k ∈ (insert j I).erase j, v k ≤ longestPredSum r v j :=
      Finset.le_sup' (s := chainsEndingAt r j)
        (f := fun J : Finset (Fin n) ↦ ∑ k ∈ J.erase j, v k) hIns
    rw [Finset.erase_insert hjnot] at hsup; linarith [Finset.sum_erase_add I v hiI]
  linarith

/-- Criterion to pack following a strategy: for `n ≥ 1` and nonnegative `v : Fin n → ℝ`, `v` packs
in `[0, L]^2` following `σ` if and only if `strategyCost σ v ≤ L`. -/
theorem hasPacking_following_iff_strategyCost_le {n : ℕ} (hn : 0 < n) (σ : PackingStrategy n)
    {v : Fin n → ℝ} (hv : ∀ i, 0 ≤ v i) (L : ℝ) :
    (∃ x y, IsAxisParallelSquarePacking v L x y ∧ FollowsStrategy σ v x y) ↔
      strategyCost σ v ≤ L := by
  refine ⟨fun ⟨x, y, hpack, hfol⟩ ↦ (strategyCost_le_iff hn σ v L).mpr fun I hI ↦ ?_, fun hL ↦ ?_⟩
  · rcases (mem_strategyChains_iff.mp hI).2 with hhor | hver
    · exact sum_le_of_xDisjoint hpack (fun i _ ↦ hv i) fun i hi j hj hij hvi hvj ↦
        (hhor i hi j hj hij).imp (hfol.1 i j hvi hvj) (hfol.1 j i hvj hvi)
    · exact sum_le_of_yDisjoint hpack (fun i _ ↦ hv i) fun i hi j hj hij hvi hvj ↦
        (hver i hi j hj hij).imp (hfol.2 i j hvi hvj) (hfol.2 j i hvj hvi)
  · refine ⟨longestPredSum σ.horiz v, longestPredSum σ.vert v,
      ⟨(strategyCost_nonneg σ hv).trans hL, fun j _ ↦ ?_, fun i j hij _ _ ↦ ?_⟩,
      ⟨fun _ _ _ _ h ↦ longestPredSum_sep σ.rel_isPackingStrategy.1 v h,
        fun _ _ _ _ h ↦ longestPredSum_sep σ.rel_isPackingStrategy.2.1 v h⟩⟩
    · refine ⟨longestPredSum_nonneg σ.horiz v j, longestPredSum_add_le j fun I hI ↦ ?_,
        longestPredSum_nonneg σ.vert v j, longestPredSum_add_le j fun I hI ↦ ?_⟩
      · obtain ⟨hjI, _, hItot⟩ := (Finset.mem_filter.mp hI).2
        exact (sum_le_strategyCost_of_mem_chains
          (mem_strategyChains_iff.mpr ⟨⟨j, hjI⟩, Or.inl hItot⟩) v).trans hL
      · obtain ⟨hjI, _, hItot⟩ := (Finset.mem_filter.mp hI).2
        exact (sum_le_strategyCost_of_mem_chains
          (mem_strategyChains_iff.mpr ⟨⟨j, hjI⟩, Or.inr hItot⟩) v).trans hL
    · exact (σ.comparable hij).imp (longestPredSum_sep σ.rel_isPackingStrategy.1 v) fun h ↦
        h.imp (longestPredSum_sep σ.rel_isPackingStrategy.1 v) fun h' ↦
          h'.imp (longestPredSum_sep σ.rel_isPackingStrategy.2.1 v)
            (longestPredSum_sep σ.rel_isPackingStrategy.2.1 v)

/-- For `n ≥ 1` and nonnegative `v : Fin n → ℝ`, `optSquareSide v ≤ strategyCost σ v`. -/
theorem optSquareSide_le_strategyCost {n : ℕ} (hn : 0 < n) (σ : PackingStrategy n)
    {v : Fin n → ℝ} (hv : ∀ i, 0 ≤ v i) : optSquareSide v ≤ strategyCost σ v := by
  obtain ⟨x, y, hpack, _⟩ :=
    (hasPacking_following_iff_strategyCost_le hn σ hv (strategyCost σ v)).mpr le_rfl
  exact optSquareSide_le_of_hasAxisParallelSquarePacking ⟨x, y, hpack⟩

/-- Strategy representation theorem: for `n ≥ 1` and nonnegative `v : Fin n → ℝ`,
`optSquareSide v` equals the minimum of `strategyCost σ v` over all `σ : PackingStrategy n`. -/
theorem optSquareSide_eq_inf_strategyCost {n : ℕ} (hn : 0 < n) {v : Fin n → ℝ}
    (hv : ∀ i, 0 ≤ v i) :
    optSquareSide v =
      Finset.univ.inf' Finset.univ_nonempty (fun σ : PackingStrategy n ↦ strategyCost σ v) := by
  refine le_antisymm (Finset.le_inf' _ _ fun σ _ ↦ optSquareSide_le_strategyCost hn σ hv) ?_
  obtain ⟨x, y, hpack⟩ := hasAxisParallelSquarePacking_optSquareSide_finite hv
  classical
  let hRel : Fin n → Fin n → Bool := fun i j ↦
    decide ((0 < v i ∧ 0 < v j ∧ x i + v i ≤ x j) ∨ (0 < v i ∧ v j = 0) ∨
      (v i = 0 ∧ v j = 0 ∧ i < j))
  let vRel : Fin n → Fin n → Bool := fun i j ↦ decide (0 < v i ∧ 0 < v j ∧ y i + v i ≤ y j)
  have hvalid : IsPackingStrategyRel hRel vRel := by
    refine ⟨⟨fun i ↦ ?_, fun i j k hij hjk ↦ ?_⟩,
      ⟨fun i ↦ ?_, fun i j k hij hjk ↦ ?_⟩, fun i j hij ↦ ?_⟩
    · simp only [hRel, decide_eq_false_iff_not, not_or, not_and, not_le, not_lt]
      exact ⟨fun h _ ↦ by linarith, fun h ↦ h.ne', fun _ _ ↦ le_rfl⟩
    · simp only [hRel, decide_eq_true_eq] at hij hjk ⊢
      rcases hij with ⟨hi, hj, hxij⟩ | ⟨hi, hj0⟩ | ⟨hi0, hj0, hltij⟩ <;>
        rcases hjk with ⟨hj', hk, hxjk⟩ | ⟨hj', hk0⟩ | ⟨_hj0', hk0, hltjk⟩
      all_goals first | exact Or.inl ⟨hi, hk, by linarith⟩ | exact Or.inr (Or.inl ⟨hi, hk0⟩) |
        exact Or.inr (Or.inr ⟨hi0, hk0, hltij.trans hltjk⟩) | linarith
    · simp only [vRel, decide_eq_false_iff_not, not_and, not_le]; intro h _; linarith
    · simp only [vRel, decide_eq_true_eq] at hij hjk ⊢; exact ⟨hij.1, hjk.2.1, by linarith⟩
    · simp only [hRel, vRel, decide_eq_true_eq]
      rcases (hv i).eq_or_lt with hi0 | hi <;> rcases (hv j).eq_or_lt with hj0 | hj
      · exact (lt_or_gt_of_ne hij).imp (fun hlt ↦ Or.inr (Or.inr ⟨hi0.symm, hj0.symm, hlt⟩))
          fun hgt ↦ Or.inl (Or.inr (Or.inr ⟨hj0.symm, hi0.symm, hgt⟩))
      · exact Or.inr (Or.inl (Or.inr (Or.inl ⟨hj, hi0.symm⟩)))
      · exact Or.inl (Or.inr (Or.inl ⟨hi, hj0.symm⟩))
      · have := hpack.2.2 i j hij hi hj; tauto
  let σ : PackingStrategy n := ⟨hRel, vRel, hvalid⟩
  have hfol : FollowsStrategy σ v x y :=
    ⟨fun i j hi hj hh ↦ by
      change hRel i j = true at hh; simp only [hRel, decide_eq_true_eq] at hh
      rcases hh with ⟨_, _, hx⟩ | ⟨_, hj0⟩ | ⟨hi0, _, _⟩ <;> linarith,
     fun i j _ _ hv' ↦ by
      change vRel i j = true at hv'; simp only [vRel, decide_eq_true_eq] at hv'; exact hv'.2.2⟩
  exact (Finset.inf'_le _ (Finset.mem_univ σ)).trans
    ((hasPacking_following_iff_strategyCost_le hn σ hv _).mp ⟨x, y, hpack, hfol⟩)

/-- Strategy representation formula for `optSideN n s` on `ell2DecCone` (`n ≥ 1`). -/
theorem optSideN_eq_inf_strategyCost {n : ℕ} (hn : 0 < n) {s : lp (fun _ : ℕ ↦ ℝ) 2}
    (hs : s ∈ ell2DecCone) :
    optSideN n s = Finset.univ.inf' Finset.univ_nonempty
      (fun σ : PackingStrategy n ↦ strategyCost σ (prefixVec n (s : ℕ → ℝ))) := by
  rw [optSideN_eq_optSquareSide_prefixVec]
  exact optSquareSide_eq_inf_strategyCost hn fun i ↦ hs.2 i

private lemma continuous_finset_inf' {α β : Type*} [TopologicalSpace β] (S : Finset α)
    (hS : S.Nonempty) (f : α → β → ℝ) (hf : ∀ a ∈ S, Continuous (f a)) :
    Continuous (fun x ↦ S.inf' hS (f · x)) := by
  classical
  induction S using Finset.induction with
  | empty => exact absurd rfl hS.ne_empty
  | @insert a T ha ih =>
    rcases T.eq_empty_or_nonempty with rfl | hT
    · simpa using hf a (Finset.mem_singleton_self a)
    · simp only [Finset.inf'_insert hT]
      exact (hf a (Finset.mem_insert_self a T)).min
        (ih hT fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

/-- Continuity of `optSquareSide` on `{v : Fin n → ℝ | ∀ i, 0 ≤ v i}`. -/
theorem continuousOn_optSquareSide_nonneg (n : ℕ) :
    ContinuousOn (optSquareSide : (Fin n → ℝ) → ℝ) {v | ∀ i, 0 ≤ v i} := by
  by_cases hn : 0 < n
  · exact (continuous_finset_inf' Finset.univ Finset.univ_nonempty
      (fun σ : PackingStrategy n ↦ strategyCost σ)
      (fun σ _ ↦ continuous_strategyCost σ)).continuousOn.congr fun _ hv ↦
      optSquareSide_eq_inf_strategyCost hn hv
  · obtain rfl := Nat.eq_zero_of_not_pos hn
    exact continuous_const.continuousOn.congr fun v _ ↦ by
      rw [show v = fun _ ↦ 0 from funext fun i ↦ i.elim0, optSquareSide_zero]

private lemma exists_strictDecPos_seq {n : ℕ} {v : Fin n → ℝ} (hv : v ∈ decNonnegCone n) :
    ∃ u : ℕ → Fin n → ℝ, (∀ k, u k ∈ strictDecPosCone n) ∧
      Tendsto u atTop (𝓝[decNonnegCone n] v) := by
  have hv_cl : v ∈ closure (strictDecPosCone n) := by rwa [closure_strictDecPosCone_eq n]
  obtain ⟨u, hu_mem, hu_tendsto⟩ := mem_closure_iff_seq_limit.mp hv_cl
  exact ⟨u, hu_mem, tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within u hu_tendsto
    (Eventually.of_forall fun k ↦ strictDecPosCone_subset_decNonnegCone n (hu_mem k))⟩

/-- Positive-side reduction (lower bound) on `decNonnegCone n`. -/
theorem le_optSquareSide_of_pos {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hf : ContinuousOn f (decNonnegCone n))
    (hle : ∀ v ∈ decNonnegCone n, (∀ i, 0 < v i) → f v ≤ optSquareSide v) :
    ∀ v ∈ decNonnegCone n, f v ≤ optSquareSide v := fun v hv ↦ by
  obtain ⟨u, hu_mem, hwithin⟩ := exists_strictDecPos_seq hv
  have hcont : ContinuousOn (optSquareSide : (Fin n → ℝ) → ℝ) (decNonnegCone n) :=
    (continuousOn_optSquareSide_nonneg n).mono fun _ hw ↦ hw.2
  exact le_of_tendsto_of_tendsto ((hf v hv).tendsto.comp hwithin)
    ((hcont v hv).tendsto.comp hwithin) (Eventually.of_forall fun k ↦
      hle (u k) (strictDecPosCone_subset_decNonnegCone n (hu_mem k)) (hu_mem k).2)

/-- Positive-side reduction (equality) on `decNonnegCone n`. -/
theorem eq_optSquareSide_of_pos {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hf : ContinuousOn f (decNonnegCone n))
    (heq : ∀ v ∈ decNonnegCone n, (∀ i, 0 < v i) → optSquareSide v = f v) :
    ∀ v ∈ decNonnegCone n, optSquareSide v = f v := fun v hv ↦ by
  obtain ⟨u, hu_mem, hwithin⟩ := exists_strictDecPos_seq hv
  have hcont : ContinuousOn (optSquareSide : (Fin n → ℝ) → ℝ) (decNonnegCone n) :=
    (continuousOn_optSquareSide_nonneg n).mono fun _ hw ↦ hw.2
  exact tendsto_nhds_unique (((hcont v hv).tendsto.comp hwithin).congr fun k ↦
    heq (u k) (strictDecPosCone_subset_decNonnegCone n (hu_mem k)) (hu_mem k).2)
    ((hf v hv).tendsto.comp hwithin)

/-- Positive-side reduction for `optSideN` (lower bound) on `ell2DecCone` (`n ≥ 1`). -/
theorem le_optSideN_of_pos {n : ℕ} (hn : 0 < n) {f : (Fin n → ℝ) → ℝ}
    (hf : ContinuousOn f (decNonnegCone n))
    (hle : ∀ s ∈ ell2DecCone, 0 < s (n - 1) → f (prefixVec n (s : ℕ → ℝ)) ≤ optSideN n s) :
    ∀ s ∈ ell2DecCone, f (prefixVec n (s : ℕ → ℝ)) ≤ optSideN n s := fun s hs ↦ by
  rw [optSideN_eq_optSquareSide_prefixVec]
  refine le_optSquareSide_of_pos hf (fun v hv hv_pos ↦ ?_) _ (prefixVec_mem_decNonnegCone n hs)
  have hlt : n - 1 < n := by omega
  have h := hle (zeroPadLp v) (zeroPadLp_mem_ell2DecCone hv)
    (by simp [zeroPadLp_apply, hlt, hv_pos ⟨n - 1, hlt⟩])
  rwa [optSideN_zeroPadLp, zeroPadLp_coe, prefixVec_zeroPadSeq] at h

/-- Positive-side reduction for `optSideN` (equality) on `ell2DecCone` (`n ≥ 1`). -/
theorem eq_optSideN_of_pos {n : ℕ} (hn : 0 < n) {f : (Fin n → ℝ) → ℝ}
    (hf : ContinuousOn f (decNonnegCone n))
    (heq : ∀ s ∈ ell2DecCone, 0 < s (n - 1) → optSideN n s = f (prefixVec n (s : ℕ → ℝ))) :
    ∀ s ∈ ell2DecCone, optSideN n s = f (prefixVec n (s : ℕ → ℝ)) := fun s hs ↦ by
  rw [optSideN_eq_optSquareSide_prefixVec]
  refine eq_optSquareSide_of_pos hf (fun v hv hv_pos ↦ ?_) _ (prefixVec_mem_decNonnegCone n hs)
  have hlt : n - 1 < n := by omega
  have h := heq (zeroPadLp v) (zeroPadLp_mem_ell2DecCone hv)
    (by simp [zeroPadLp_apply, hlt, hv_pos ⟨n - 1, hlt⟩])
  rwa [optSideN_zeroPadLp, zeroPadLp_coe, prefixVec_zeroPadSeq] at h

end StrategiesAndRepresentation

/-! ### Abel prefix-sum test and linear-coordinate strategy certificates -/

section AbelAndCertificates

private lemma sum_telescope_tail (n : ℕ) (v : Fin n → ℝ) (i : Fin n) :
    ∑ k : Fin n,
      (if i ≤ k then v k - (if h : k.1 + 1 < n then v ⟨k.1 + 1, h⟩ else 0) else 0) = v i := by
  let w : ℕ → ℝ := fun m ↦ if h : m < n then v ⟨m, h⟩ else 0
  have hconv : (∑ k : Fin n,
      (if i ≤ k then v k - (if h : k.1 + 1 < n then v ⟨k.1 + 1, h⟩ else 0) else 0)) =
      ∑ k ∈ Finset.range n, (if i.1 ≤ k then w k - w (k + 1) else 0) := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hiff : i ≤ k ↔ i.1 ≤ k.1 := Fin.le_iff_val_le_val
    by_cases hik : i.1 ≤ k.1 <;> simp [w, k.isLt, hiff, hik]
  have htel : ∀ m, i.1 ≤ m →
      ∑ k ∈ Finset.range m, (if i.1 ≤ k then w k - w (k + 1) else 0) = w i.1 - w m := by
    intro m hm; induction hm with
    | refl =>
      rw [Finset.sum_eq_zero fun k hk ↦ ite_eq_right (not_le.mpr (Finset.mem_range.mp hk)),
        sub_self]
    | @step m hm ih =>
      have hm' : i.1 ≤ m := hm
      rw [Finset.sum_range_succ, ih, ite_eq_left hm']; ring
  rw [hconv, htel n i.isLt.le]; simp [w, i.isLt]

/-- Abel summation identity for finite vectors:
`∑ i, c i * v i = ∑ k, (∑_{i ≤ k} c i) * (v k - v_{k+1})` with convention `v_n = 0`. -/
theorem sum_mul_eq_prefixSum_mul_sub (n : ℕ) (c v : Fin n → ℝ) :
    ∑ i : Fin n, c i * v i =
      ∑ k : Fin n, (∑ i : Fin n, if i ≤ k then c i else 0) *
        (v k - if h : k.1 + 1 < n then v ⟨k.1 + 1, h⟩ else 0) := by
  symm
  calc
    ∑ k : Fin n, (∑ i : Fin n, if i ≤ k then c i else 0) *
        (v k - if h : k.1 + 1 < n then v ⟨k.1 + 1, h⟩ else 0)
        = ∑ i : Fin n, ∑ k : Fin n,
            (if i ≤ k then c i else 0) *
              (v k - if h : k.1 + 1 < n then v ⟨k.1 + 1, h⟩ else 0) := by
          rw [← Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_mul ..
    _ = ∑ i : Fin n, c i * ∑ k : Fin n,
            (if i ≤ k then v k - (if h : k.1 + 1 < n then v ⟨k.1 + 1, h⟩ else 0) else 0) :=
          Finset.sum_congr rfl fun i _ ↦ by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun k _ ↦ by by_cases h : i ≤ k <;> simp [h]
    _ = ∑ i : Fin n, c i * v i := Finset.sum_congr rfl fun i _ ↦ by rw [sum_telescope_tail]

/-- Abel prefix-sum test: if every prefix sum `∑_{i ≤ k} c i` is nonnegative, then
`0 ≤ ∑ i, c i * v i` for every nonincreasing nonnegative vector `v : Fin n → ℝ`. -/
theorem sum_mul_nonneg_of_antitone {n : ℕ} {c v : Fin n → ℝ}
    (hv_anti : Antitone v) (hv_nn : ∀ i, 0 ≤ v i)
    (hc : ∀ k : Fin n, 0 ≤ ∑ i : Fin n, if i ≤ k then c i else 0) :
    0 ≤ ∑ i : Fin n, c i * v i := by
  rw [sum_mul_eq_prefixSum_mul_sub]
  refine Finset.sum_nonneg fun k _ ↦ mul_nonneg (hc k) ?_
  by_cases h : k.1 + 1 < n
  · rw [dite_eq_left h]
    exact sub_nonneg.mpr (hv_anti (show k ≤ ⟨k.1 + 1, h⟩ by simp [Fin.le_iff_val_le_val]))
  · rw [dite_eq_right h, sub_zero]; exact hv_nn k

/-- Uniform coordinates induce a packing strategy on `decNonnegCone n`. -/
theorem exists_strategy_of_uniform_coords {n : ℕ} (hn : 0 < n) (g : (Fin n → ℝ) → ℝ)
    (hg : ∀ v ∈ decNonnegCone n, 0 ≤ g v) (x y : (Fin n → ℝ) → ℝ → Fin n → ℝ)
    (hcont : ∀ v ∈ decNonnegCone n, ∀ L, g v ≤ L →
      ∀ i, 0 ≤ x v L i ∧ x v L i + v i ≤ L ∧ 0 ≤ y v L i ∧ y v L i + v i ≤ L)
    (hpair : ∀ i j : Fin n, i ≠ j →
      (∀ v ∈ decNonnegCone n, ∀ L, g v ≤ L → x v L i + v i ≤ x v L j) ∨
      (∀ v ∈ decNonnegCone n, ∀ L, g v ≤ L → x v L j + v j ≤ x v L i) ∨
      (∀ v ∈ decNonnegCone n, ∀ L, g v ≤ L → y v L i + v i ≤ y v L j) ∨
      (∀ v ∈ decNonnegCone n, ∀ L, g v ≤ L → y v L j + v j ≤ y v L i)) :
    ∃ σ : PackingStrategy n,
      (∀ v ∈ decNonnegCone n, strategyCost σ v ≤ g v) ∧
      (∀ i j, σ.horiz i j = true ↔
        ∀ v ∈ decNonnegCone n, ∀ L, g v ≤ L → x v L i + v i ≤ x v L j) ∧
      (∀ i j, σ.vert i j = true ↔
        ∀ v ∈ decNonnegCone n, ∀ L, g v ≤ L → y v L i + v i ≤ y v L j) := by
  classical
  let hRel : Fin n → Fin n → Bool :=
    fun i j ↦ decide (∀ v ∈ decNonnegCone n, ∀ L, g v ≤ L → x v L i + v i ≤ x v L j)
  let vRel : Fin n → Fin n → Bool :=
    fun i j ↦ decide (∀ v ∈ decNonnegCone n, ∀ L, g v ≤ L → y v L i + v i ≤ y v L j)
  have hones : (fun _ : Fin n ↦ (1 : ℝ)) ∈ decNonnegCone n :=
    ⟨fun _ _ _ ↦ le_rfl, fun _ ↦ zero_le_one⟩
  have hvalid : IsPackingStrategyRel hRel vRel := by
    refine ⟨⟨fun i ↦ ?_, fun i j k hij hjk ↦ ?_⟩,
      ⟨fun i ↦ ?_, fun i j k hij hjk ↦ ?_⟩, fun i j hij ↦ ?_⟩
    · simp only [hRel, decide_eq_false_iff_not]; intro h
      linarith [h (fun _ ↦ 1) hones (g fun _ ↦ 1) le_rfl]
    · simp only [hRel, decide_eq_true_eq] at hij hjk ⊢
      exact fun v hv L hL ↦ by linarith [hij v hv L hL, hjk v hv L hL, hv.2 j]
    · simp only [vRel, decide_eq_false_iff_not]; intro h
      linarith [h (fun _ ↦ 1) hones (g fun _ ↦ 1) le_rfl]
    · simp only [vRel, decide_eq_true_eq] at hij hjk ⊢
      exact fun v hv L hL ↦ by linarith [hij v hv L hL, hjk v hv L hL, hv.2 j]
    · simp only [hRel, vRel, decide_eq_true_eq]; exact hpair i j hij
  let σ : PackingStrategy n := ⟨hRel, vRel, hvalid⟩
  have hh : ∀ i j, σ.horiz i j = true ↔
      ∀ v ∈ decNonnegCone n, ∀ L, g v ≤ L → x v L i + v i ≤ x v L j := fun i j ↦ by simp [σ, hRel]
  have hv_iff : ∀ i j, σ.vert i j = true ↔
      ∀ v ∈ decNonnegCone n, ∀ L, g v ≤ L → y v L i + v i ≤ y v L j := fun i j ↦ by simp [σ, vRel]
  refine ⟨σ, fun v hv ↦
    (hasPacking_following_iff_strategyCost_le hn σ hv.2 (g v)).mp ?_, hh, hv_iff⟩
  refine ⟨x v (g v), y v (g v), ⟨hg v hv, fun i _ ↦ hcont v hv (g v) le_rfl i,
    fun i j hij _ _ ↦ ?_⟩, ⟨fun i j _ _ h ↦ (hh i j).mp h v hv (g v) le_rfl,
      fun i j _ _ h ↦ (hv_iff i j).mp h v hv (g v) le_rfl⟩⟩
  rcases hpair i j hij with h | h | h | h
  · exact Or.inl (h v hv (g v) le_rfl)
  · exact Or.inr (Or.inl (h v hv (g v) le_rfl))
  · exact Or.inr (Or.inr (Or.inl (h v hv (g v) le_rfl)))
  · exact Or.inr (Or.inr (Or.inr (h v hv (g v) le_rfl)))

/-- Exact cost evaluation for uniform coordinates when `g` equals the supremum over a nonempty
family `𝒞₀` of uniform chains. -/
theorem exists_strategy_cost_eq_of_uniform_coords {n : ℕ} (hn : 0 < n)
    (g : (Fin n → ℝ) → ℝ) (x y : (Fin n → ℝ) → ℝ → Fin n → ℝ)
    (𝒞₀ : Finset (Finset (Fin n))) (h𝒞₀ : 𝒞₀.Nonempty)
    (hcont : ∀ v ∈ decNonnegCone n, ∀ L, g v ≤ L →
      ∀ i, 0 ≤ x v L i ∧ x v L i + v i ≤ L ∧ 0 ≤ y v L i ∧ y v L i + v i ≤ L)
    (hpair : ∀ i j : Fin n, i ≠ j →
      (∀ v ∈ decNonnegCone n, ∀ L, g v ≤ L → x v L i + v i ≤ x v L j) ∨
      (∀ v ∈ decNonnegCone n, ∀ L, g v ≤ L → x v L j + v j ≤ x v L i) ∨
      (∀ v ∈ decNonnegCone n, ∀ L, g v ≤ L → y v L i + v i ≤ y v L j) ∨
      (∀ v ∈ decNonnegCone n, ∀ L, g v ≤ L → y v L j + v j ≤ y v L i))
    (hchains : ∀ I ∈ 𝒞₀, I.Nonempty ∧
      ((∀ i ∈ I, ∀ j ∈ I, i ≠ j →
          (∀ v ∈ decNonnegCone n, ∀ L, g v ≤ L → x v L i + v i ≤ x v L j) ∨
          (∀ v ∈ decNonnegCone n, ∀ L, g v ≤ L → x v L j + v j ≤ x v L i)) ∨
        (∀ i ∈ I, ∀ j ∈ I, i ≠ j →
          (∀ v ∈ decNonnegCone n, ∀ L, g v ≤ L → y v L i + v i ≤ y v L j) ∨
          (∀ v ∈ decNonnegCone n, ∀ L, g v ≤ L → y v L j + v j ≤ y v L i))))
    (hg_eq : ∀ v ∈ decNonnegCone n, g v = 𝒞₀.sup' h𝒞₀ (fun I ↦ ∑ i ∈ I, v i)) :
    ∃ σ : PackingStrategy n, ∀ v ∈ decNonnegCone n, strategyCost σ v = g v := by
  have hg_nn : ∀ v ∈ decNonnegCone n, 0 ≤ g v := fun v hv ↦ by
    rw [hg_eq v hv]; obtain ⟨I₀, hI₀⟩ := h𝒞₀
    exact (Finset.sum_nonneg fun i _ ↦ hv.2 i).trans (Finset.le_sup' (fun I ↦ ∑ i ∈ I, v i) hI₀)
  obtain ⟨σ, hle, hh, hv_iff⟩ := exists_strategy_of_uniform_coords hn g hg_nn x y hcont hpair
  refine ⟨σ, fun v hv ↦ le_antisymm (hle v hv) ?_⟩
  rw [hg_eq v hv, Finset.sup'_le_iff]; intro I hI
  obtain ⟨hIne, hIord⟩ := hchains I hI
  refine sum_le_strategyCost_of_mem_chains (mem_strategyChains_iff.mpr ⟨hIne, ?_⟩) v
  exact hIord.imp (fun hhor i hi j hj hij ↦ (hhor i hi j hj hij).imp (hh i j).mpr (hh j i).mpr)
    fun hver i hi j hj hij ↦ (hver i hi j hj hij).imp (hv_iff i j).mpr (hv_iff j i).mpr

/-- Formal integer-coefficient linear coordinate expression `coeffL * L + ∑ i, coeffS i * v i`
in the container side `L` and square side lengths `v : Fin n → ℝ`. -/
@[ext]
structure LinCoord (n : ℕ) where
  /-- Integer coefficient of the container side `L`. -/
  coeffL : ℤ
  /-- Integer coefficients of the side lengths `v 0, ..., v (n - 1)`. -/
  coeffS : Fin n → ℤ
  deriving DecidableEq

/-- Evaluate a `LinCoord n` expression at side lengths `v : Fin n → ℝ` and container side `L`. -/
@[expose] def LinCoord.eval {n : ℕ} (e : LinCoord n) (v : Fin n → ℝ) (L : ℝ) : ℝ :=
  (e.coeffL : ℝ) * L + ∑ i : Fin n, (e.coeffS i : ℝ) * v i
theorem LinCoord.eval_def {n : ℕ} (e : LinCoord n) (v : Fin n → ℝ) (L : ℝ) :
    e.eval v L = (e.coeffL : ℝ) * L + ∑ i : Fin n, (e.coeffS i : ℝ) * v i := rfl

/-- The identically zero linear coordinate expression `0`. -/
@[expose] def LinCoord.zero {n : ℕ} : LinCoord n := ⟨0, fun _ ↦ 0⟩
theorem LinCoord.zero_def {n : ℕ} : (LinCoord.zero : LinCoord n) = ⟨0, fun _ ↦ 0⟩ := rfl
@[simp, grind =] theorem LinCoord.eval_zero {n : ℕ} (v : Fin n → ℝ) (L : ℝ) :
    (LinCoord.zero : LinCoord n).eval v L = 0 := by simp [LinCoord.eval_def, LinCoord.zero_def]

/-- The linear coordinate expression representing the container side `L`. -/
@[expose] def LinCoord.ofL {n : ℕ} : LinCoord n := ⟨1, fun _ ↦ 0⟩
theorem LinCoord.ofL_def {n : ℕ} : (LinCoord.ofL : LinCoord n) = ⟨1, fun _ ↦ 0⟩ := rfl
@[simp, grind =] theorem LinCoord.eval_ofL {n : ℕ} (v : Fin n → ℝ) (L : ℝ) :
    (LinCoord.ofL : LinCoord n).eval v L = L := by simp [LinCoord.eval_def, LinCoord.ofL_def]

/-- The linear coordinate expression representing the `i`-th square side `v i`. -/
@[expose] def LinCoord.ofS {n : ℕ} (i : Fin n) : LinCoord n :=
  ⟨0, fun j ↦ if j = i then 1 else 0⟩
theorem LinCoord.ofS_def {n : ℕ} (i : Fin n) :
    LinCoord.ofS i = ⟨0, fun j ↦ if j = i then 1 else 0⟩ := rfl
@[simp, grind =] theorem LinCoord.eval_ofS {n : ℕ} (i : Fin n) (v : Fin n → ℝ) (L : ℝ) :
    (LinCoord.ofS i).eval v L = v i := by simp [LinCoord.eval_def, LinCoord.ofS_def]

/-- Sum of two linear coordinate expressions. -/
@[expose] def LinCoord.add {n : ℕ} (e₁ e₂ : LinCoord n) : LinCoord n :=
  ⟨e₁.coeffL + e₂.coeffL, fun i ↦ e₁.coeffS i + e₂.coeffS i⟩
theorem LinCoord.add_def {n : ℕ} (e₁ e₂ : LinCoord n) :
    e₁.add e₂ = ⟨e₁.coeffL + e₂.coeffL, fun i ↦ e₁.coeffS i + e₂.coeffS i⟩ := rfl
@[simp, grind =] theorem LinCoord.eval_add {n : ℕ} (e₁ e₂ : LinCoord n) (v : Fin n → ℝ) (L : ℝ) :
    (e₁.add e₂).eval v L = e₁.eval v L + e₂.eval v L := by
  simp only [LinCoord.eval_def, LinCoord.add_def, Int.cast_add, add_mul, Finset.sum_add_distrib]
  ring

/-- Difference of two linear coordinate expressions. -/
@[expose] def LinCoord.sub {n : ℕ} (e₁ e₂ : LinCoord n) : LinCoord n :=
  ⟨e₁.coeffL - e₂.coeffL, fun i ↦ e₁.coeffS i - e₂.coeffS i⟩
theorem LinCoord.sub_def {n : ℕ} (e₁ e₂ : LinCoord n) :
    e₁.sub e₂ = ⟨e₁.coeffL - e₂.coeffL, fun i ↦ e₁.coeffS i - e₂.coeffS i⟩ := rfl
@[simp, grind =] theorem LinCoord.eval_sub {n : ℕ} (e₁ e₂ : LinCoord n) (v : Fin n → ℝ) (L : ℝ) :
    (e₁.sub e₂).eval v L = e₁.eval v L - e₂.eval v L := by
  simp only [LinCoord.eval_def, LinCoord.sub_def, Int.cast_sub, sub_mul, Finset.sum_sub_distrib]
  ring

/-- Boolean check that all prefix sums `∑_{i ≤ k} c i` of `c : Fin n → ℤ` are nonnegative. -/
@[expose] def prefixSumsNonneg {n : ℕ} (c : Fin n → ℤ) : Bool :=
  decide (∀ k : Fin n, 0 ≤ ∑ i : Fin n with i ≤ k, c i)
theorem prefixSumsNonneg_def {n : ℕ} (c : Fin n → ℤ) :
    prefixSumsNonneg c = decide (∀ k : Fin n, 0 ≤ ∑ i : Fin n with i ≤ k, c i) := rfl
@[grind =] theorem prefixSumsNonneg_eq_true_iff {n : ℕ} {c : Fin n → ℤ} :
    prefixSumsNonneg c = true ↔ ∀ k : Fin n, 0 ≤ ∑ i : Fin n with i ≤ k, c i := decide_eq_true_iff

private lemma sum_cast_mul_nonneg_of_prefixSumsNonneg {n : ℕ} {c : Fin n → ℤ}
    (hc : prefixSumsNonneg c = true) {v : Fin n → ℝ} (hv : v ∈ decNonnegCone n) :
    0 ≤ ∑ i : Fin n, (c i : ℝ) * v i := by
  refine sum_mul_nonneg_of_antitone hv.1 hv.2 fun k ↦ ?_
  have hk : (0 : ℝ) ≤ ((∑ i : Fin n with i ≤ k, c i : ℤ) : ℝ) := by
    exact_mod_cast (prefixSumsNonneg_eq_true_iff.mp hc) k
  rwa [Int.cast_sum, Finset.sum_filter] at hk

/-- Boolean certificate checking that `0 ≤ e.eval v L` on `decNonnegCone n` whenever
`∀ t ∈ terms, ∑ i, t i * v i ≤ L`, using Abel's prefix-sum criterion. -/
@[expose] def certifiesNonneg {n : ℕ} (terms : List (Fin n → ℤ)) (e : LinCoord n) : Bool :=
  decide (0 ≤ e.coeffL) &&
    (if e.coeffL == 0 then prefixSumsNonneg e.coeffS
     else terms.any fun t ↦ prefixSumsNonneg (fun i ↦ e.coeffL * t i + e.coeffS i))
theorem certifiesNonneg_def {n : ℕ} (terms : List (Fin n → ℤ)) (e : LinCoord n) :
    certifiesNonneg terms e =
      (decide (0 ≤ e.coeffL) &&
        (if e.coeffL == 0 then prefixSumsNonneg e.coeffS
         else terms.any fun t ↦ prefixSumsNonneg (fun i ↦ e.coeffL * t i + e.coeffS i))) := rfl
@[grind =] theorem certifiesNonneg_eq_true_iff {n : ℕ} {terms : List (Fin n → ℤ)}
    {e : LinCoord n} :
    certifiesNonneg terms e = true ↔
      0 ≤ e.coeffL ∧
        (if e.coeffL = 0 then prefixSumsNonneg e.coeffS = true
         else ∃ t ∈ terms, prefixSumsNonneg (fun i ↦ e.coeffL * t i + e.coeffS i) = true) := by
  rw [certifiesNonneg_def, Bool.and_eq_true, decide_eq_true_eq]
  by_cases h0 : e.coeffL = 0 <;> simp [h0, List.any_eq_true]

/-- Soundness of `certifiesNonneg` on `decNonnegCone n`. -/
theorem eval_nonneg_of_certifiesNonneg {n : ℕ} {terms : List (Fin n → ℤ)} {e : LinCoord n}
    (hcert : certifiesNonneg terms e = true) {v : Fin n → ℝ} (hv : v ∈ decNonnegCone n)
    {L : ℝ} (hL : ∀ t ∈ terms, ∑ i : Fin n, (t i : ℝ) * v i ≤ L) :
    0 ≤ e.eval v L := by
  obtain ⟨hcL, hbody⟩ := certifiesNonneg_eq_true_iff.mp hcert
  by_cases h0 : e.coeffL = 0
  · rw [ite_eq_left h0] at hbody; rw [LinCoord.eval_def, h0, Int.cast_zero, zero_mul, zero_add]
    exact sum_cast_mul_nonneg_of_prefixSumsNonneg hbody hv
  · rw [ite_eq_right h0] at hbody; obtain ⟨t, ht_mem, hpref⟩ := hbody
    have hsum_nn := sum_cast_mul_nonneg_of_prefixSumsNonneg hpref hv
    have hsplit : ∑ i : Fin n, (((e.coeffL * t i + e.coeffS i : ℤ) : ℝ) * v i) =
        (e.coeffL : ℝ) * (∑ i : Fin n, (t i : ℝ) * v i) +
          ∑ i : Fin n, (e.coeffS i : ℝ) * v i := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by push_cast; ring
    have hcL_real : (0 : ℝ) ≤ (e.coeffL : ℝ) := by exact_mod_cast hcL
    have hmul := mul_le_mul_of_nonneg_left (hL t ht_mem) hcL_real
    rw [LinCoord.eval_def]; linarith

/-- Certified uniform axis separation relation `x_i + v_i ≤ x_j` between distinct indices `i, j`. -/
@[expose] def uniformRelH {n : ℕ} (terms : List (Fin n → ℤ)) (x : Fin n → LinCoord n)
    (i j : Fin n) : Bool :=
  (i != j) && certifiesNonneg terms ((x j).sub ((x i).add (LinCoord.ofS i)))
theorem uniformRelH_def {n : ℕ} (terms : List (Fin n → ℤ)) (x : Fin n → LinCoord n)
    (i j : Fin n) :
    uniformRelH terms x i j =
      ((i != j) && certifiesNonneg terms ((x j).sub ((x i).add (LinCoord.ofS i)))) := rfl
@[grind =] theorem uniformRelH_eq_true_iff {n : ℕ} {terms : List (Fin n → ℤ)}
    {x : Fin n → LinCoord n} {i j : Fin n} :
    uniformRelH terms x i j = true ↔
      i ≠ j ∧ certifiesNonneg terms ((x j).sub ((x i).add (LinCoord.ofS i))) = true := by
  simp [uniformRelH_def, bne_iff_ne]

private lemma sep_of_uniformRelH {n : ℕ} {terms : List (Fin n → ℤ)} {x : Fin n → LinCoord n}
    {i j : Fin n} (hrel : uniformRelH terms x i j = true) {v : Fin n → ℝ}
    (hv : v ∈ decNonnegCone n) {L : ℝ} (hL : ∀ t ∈ terms, ∑ k : Fin n, (t k : ℝ) * v k ≤ L) :
    (x i).eval v L + v i ≤ (x j).eval v L := by
  have hnn := eval_nonneg_of_certifiesNonneg (uniformRelH_eq_true_iff.mp hrel).2 hv hL
  simp only [LinCoord.eval_sub, LinCoord.eval_add, LinCoord.eval_ofS] at hnn; linarith

/-- Decidable certificate checking that linear coordinate tables `(x, y)` satisfy containment in
`[0, L]^2` and pairwise axis separation on `decNonnegCone n` under linear bounds `terms`. -/
@[expose] def verifyUniformCoords {n : ℕ} (terms : List (Fin n → ℤ))
    (x y : Fin n → LinCoord n) : Bool :=
  (List.finRange n).all (fun i ↦
    certifiesNonneg terms (x i) &&
    certifiesNonneg terms (LinCoord.ofL.sub ((x i).add (LinCoord.ofS i))) &&
    certifiesNonneg terms (y i) &&
    certifiesNonneg terms (LinCoord.ofL.sub ((y i).add (LinCoord.ofS i)))) &&
  (List.finRange n).all (fun i ↦ (List.finRange n).all fun j ↦
    (i == j) || uniformRelH terms x i j || uniformRelH terms x j i ||
      uniformRelH terms y i j || uniformRelH terms y j i)
theorem verifyUniformCoords_def {n : ℕ} (terms : List (Fin n → ℤ)) (x y : Fin n → LinCoord n) :
    verifyUniformCoords terms x y =
      ((List.finRange n).all (fun i ↦
        certifiesNonneg terms (x i) &&
        certifiesNonneg terms (LinCoord.ofL.sub ((x i).add (LinCoord.ofS i))) &&
        certifiesNonneg terms (y i) &&
        certifiesNonneg terms (LinCoord.ofL.sub ((y i).add (LinCoord.ofS i)))) &&
      (List.finRange n).all (fun i ↦ (List.finRange n).all fun j ↦
        (i == j) || uniformRelH terms x i j || uniformRelH terms x j i ||
          uniformRelH terms y i j || uniformRelH terms y j i)) := rfl
@[grind =] theorem verifyUniformCoords_eq_true_iff {n : ℕ} {terms : List (Fin n → ℤ)}
    {x y : Fin n → LinCoord n} :
    verifyUniformCoords terms x y = true ↔
      (∀ i : Fin n,
        certifiesNonneg terms (x i) = true ∧
        certifiesNonneg terms (LinCoord.ofL.sub ((x i).add (LinCoord.ofS i))) = true ∧
        certifiesNonneg terms (y i) = true ∧
        certifiesNonneg terms (LinCoord.ofL.sub ((y i).add (LinCoord.ofS i))) = true) ∧
      (∀ i j : Fin n, i ≠ j →
        uniformRelH terms x i j = true ∨ uniformRelH terms x j i = true ∨
          uniformRelH terms y i j = true ∨ uniformRelH terms y j i = true) := by
  simp only [verifyUniformCoords_def, Bool.and_eq_true, List.all_eq_true, List.mem_finRange,
    forall_true_left, Bool.or_eq_true, beq_iff_eq]
  refine and_congr (forall_congr' fun _ ↦ by tauto)
    ⟨fun h i j hij ↦ by have := h i j; tauto, fun h i j ↦ ?_⟩
  by_cases hij : i = j <;> [exact Or.inl (Or.inl (Or.inl (Or.inl hij))); (have := h i j hij; tauto)]

/-- Decidable certificate checking that a list `I` of indices is duplicate-free, nonempty, and
pairwise ordered either horizontally by `uniformRelH terms x` or vertically by
`uniformRelH terms y`. -/
@[expose] def verifyChainSubset {n : ℕ} (terms : List (Fin n → ℤ)) (x y : Fin n → LinCoord n)
    (I : List (Fin n)) : Bool :=
  decide I.Nodup && !I.isEmpty &&
    ((I.all fun i ↦ I.all fun j ↦ (i == j) || uniformRelH terms x i j || uniformRelH terms x j i) ||
     (I.all fun i ↦ I.all fun j ↦ (i == j) || uniformRelH terms y i j || uniformRelH terms y j i))
theorem verifyChainSubset_def {n : ℕ} (terms : List (Fin n → ℤ)) (x y : Fin n → LinCoord n)
    (I : List (Fin n)) :
    verifyChainSubset terms x y I =
      (decide I.Nodup && !I.isEmpty &&
        ((I.all fun i ↦ I.all fun j ↦
            (i == j) || uniformRelH terms x i j || uniformRelH terms x j i) ||
         (I.all fun i ↦ I.all fun j ↦
            (i == j) || uniformRelH terms y i j || uniformRelH terms y j i))) := rfl
@[grind =] theorem verifyChainSubset_eq_true_iff {n : ℕ} {terms : List (Fin n → ℤ)}
    {x y : Fin n → LinCoord n} {I : List (Fin n)} :
    verifyChainSubset terms x y I = true ↔
      I.Nodup ∧ I ≠ [] ∧
        ((∀ i ∈ I, ∀ j ∈ I, i ≠ j →
            uniformRelH terms x i j = true ∨ uniformRelH terms x j i = true) ∨
         (∀ i ∈ I, ∀ j ∈ I, i ≠ j →
            uniformRelH terms y i j = true ∨ uniformRelH terms y j i = true)) := by
  simp only [verifyChainSubset_def, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    decide_eq_true_eq, Bool.or_eq_true, List.all_eq_true, beq_iff_eq, and_assoc]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ or_congr ?_ ?_ <;>
    (refine ⟨fun h i hi j hj hij ↦ by have := h i hi j hj; tauto, fun h i hi j hj ↦ ?_⟩
     by_cases hij : i = j <;> [exact Or.inl (Or.inl hij); (have := h i hi j hj hij; tauto)])

private lemma cont_of_verifyUniformCoords {n : ℕ} {terms : List (Fin n → ℤ)}
    {x y : Fin n → LinCoord n} (hver : verifyUniformCoords terms x y = true)
    {v : Fin n → ℝ} (hv : v ∈ decNonnegCone n) {L : ℝ}
    (hL : ∀ t ∈ terms, ∑ k : Fin n, (t k : ℝ) * v k ≤ L) (i : Fin n) :
    0 ≤ (x i).eval v L ∧ (x i).eval v L + v i ≤ L ∧
      0 ≤ (y i).eval v L ∧ (y i).eval v L + v i ≤ L := by
  obtain ⟨hx0, hxL, hy0, hyL⟩ := (verifyUniformCoords_eq_true_iff.mp hver).1 i
  have h1 := eval_nonneg_of_certifiesNonneg hx0 hv hL
  have h2 := eval_nonneg_of_certifiesNonneg hxL hv hL
  have h3 := eval_nonneg_of_certifiesNonneg hy0 hv hL
  have h4 := eval_nonneg_of_certifiesNonneg hyL hv hL
  simp only [LinCoord.eval_sub, LinCoord.eval_ofL, LinCoord.eval_add, LinCoord.eval_ofS] at h2 h4
  exact ⟨h1, by linarith, h3, by linarith⟩

/-- Master packing theorem for linear-coordinate certificates on `decNonnegCone n`. -/
theorem isAxisParallelSquarePacking_of_verifyUniformCoords {n : ℕ} {terms : List (Fin n → ℤ)}
    {x y : Fin n → LinCoord n} (hver : verifyUniformCoords terms x y = true) (hn : 0 < n)
    {v : Fin n → ℝ} (hv : v ∈ decNonnegCone n) {L : ℝ}
    (hL : ∀ t ∈ terms, ∑ i : Fin n, (t i : ℝ) * v i ≤ L) :
    IsAxisParallelSquarePacking v L (fun i ↦ (x i).eval v L) (fun i ↦ (y i).eval v L) := by
  have hc0 := cont_of_verifyUniformCoords hver hv hL ⟨0, hn⟩
  refine ⟨by linarith [hv.2 ⟨0, hn⟩, hc0.1, hc0.2.1],
    fun i _ ↦ cont_of_verifyUniformCoords hver hv hL i, fun i j hij _ _ ↦ ?_⟩
  rcases (verifyUniformCoords_eq_true_iff.mp hver).2 i j hij with h | h | h | h
  · exact Or.inl (sep_of_uniformRelH h hv hL)
  · exact Or.inr (Or.inl (sep_of_uniformRelH h hv hL))
  · exact Or.inr (Or.inr (Or.inl (sep_of_uniformRelH h hv hL)))
  · exact Or.inr (Or.inr (Or.inr (sep_of_uniformRelH h hv hL)))

/-- Master strategy theorem for linear-coordinate certificates: yields `σ : PackingStrategy n` with
`strategyCost σ v ≤ g v` and `∑ i ∈ I.toFinset, v i ≤ strategyCost σ v` for every certified chain
`I ∈ chains` and every `v ∈ decNonnegCone n`. -/
theorem exists_strategy_of_verifyUniformCoords {n : ℕ} {terms : List (Fin n → ℤ)}
    {x y : Fin n → LinCoord n} (hver : verifyUniformCoords terms x y = true) (hn : 0 < n)
    {g : (Fin n → ℝ) → ℝ}
    (hterms : ∀ v ∈ decNonnegCone n, ∀ t ∈ terms, ∑ i : Fin n, (t i : ℝ) * v i ≤ g v)
    (hg : ∀ v ∈ decNonnegCone n, 0 ≤ g v)
    {chains : List (List (Fin n))} (hchains : ∀ I ∈ chains, verifyChainSubset terms x y I = true) :
    ∃ σ : PackingStrategy n, ∀ v ∈ decNonnegCone n,
      strategyCost σ v ≤ g v ∧ ∀ I ∈ chains, ∑ i ∈ I.toFinset, v i ≤ strategyCost σ v := by
  have hbound : ∀ v ∈ decNonnegCone n, ∀ L, g v ≤ L →
      ∀ t ∈ terms, ∑ i : Fin n, (t i : ℝ) * v i ≤ L :=
    fun v hv _ hL t ht ↦ (hterms v hv t ht).trans hL
  obtain ⟨σ, hcost, hh, hv_rel⟩ := exists_strategy_of_uniform_coords hn g hg
    (fun v L i ↦ (x i).eval v L) (fun v L i ↦ (y i).eval v L)
    (fun v hv L hL i ↦ cont_of_verifyUniformCoords hver hv (hbound v hv L hL) i)
    (fun i j hij ↦ by
      rcases (verifyUniformCoords_eq_true_iff.mp hver).2 i j hij with h | h | h | h
      · exact Or.inl fun v hv L hL ↦ sep_of_uniformRelH h hv (hbound v hv L hL)
      · exact Or.inr (Or.inl fun v hv L hL ↦ sep_of_uniformRelH h hv (hbound v hv L hL))
      · exact Or.inr (Or.inr (Or.inl fun v hv L hL ↦ sep_of_uniformRelH h hv (hbound v hv L hL)))
      · exact Or.inr (Or.inr (Or.inr fun v hv L hL ↦ sep_of_uniformRelH h hv (hbound v hv L hL))))
  refine ⟨σ, fun v hv ↦ ⟨hcost v hv, fun I hImem ↦ ?_⟩⟩
  obtain ⟨_, hne_list, hIord⟩ := verifyChainSubset_eq_true_iff.mp (hchains I hImem)
  obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil I hne_list
  refine sum_le_strategyCost_of_mem_chains
    (mem_strategyChains_iff.mpr ⟨⟨a, List.mem_toFinset.mpr ha⟩, ?_⟩) v
  rcases hIord with hhor | hver_c
  · exact Or.inl fun i hi j hj hij ↦
      (hhor i (List.mem_toFinset.mp hi) j (List.mem_toFinset.mp hj) hij).imp
        (fun h ↦ (hh i j).mpr fun w hw L hL ↦ sep_of_uniformRelH h hw (hbound w hw L hL))
        (fun h ↦ (hh j i).mpr fun w hw L hL ↦ sep_of_uniformRelH h hw (hbound w hw L hL))
  · exact Or.inr fun i hi j hj hij ↦
      (hver_c i (List.mem_toFinset.mp hi) j (List.mem_toFinset.mp hj) hij).imp
        (fun h ↦ (hv_rel i j).mpr fun w hw L hL ↦ sep_of_uniformRelH h hw (hbound w hw L hL))
        (fun h ↦ (hv_rel j i).mpr fun w hw L hL ↦ sep_of_uniformRelH h hw (hbound w hw L hL))

end AbelAndCertificates

/-! ### Concrete non-vacuity witnesses -/

section Witnesses

/-- Non-vacuity and sharpness witness on `Fin 2 → ℝ`: `(2, 1) ∈ strictDecPosCone 2`, whereas
`(1, 1) ∉ strictDecPosCone 2`. -/
private theorem strictDecPosCone_two_witness :
    (![(2 : ℝ), 1] ∈ strictDecPosCone 2) ∧ (![(1 : ℝ), 1] ∉ strictDecPosCone 2) := by
  refine ⟨⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩, fun h ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp_all
  · fin_cases i <;> norm_num
  · have hlt := h.1 (show (0 : Fin 2) < 1 by decide); norm_num at hlt

/-- Non-vacuity witness for packing strategies on `Fin 2`: the default horizontal strategy has
cost `3` at `(2, 1)`, whereas the empty relation pair is not a valid packing strategy. -/
private theorem packingStrategy_two_witness :
    strategyCost (default : PackingStrategy 2) ![2, 1] = 3 ∧
      ¬ IsPackingStrategyRel (fun _ _ : Fin 2 ↦ false) (fun _ _ : Fin 2 ↦ false) := by
  refine ⟨le_antisymm ?_ ?_, fun h ↦ by have hcmp := h.2.2 0 1 (by decide); simp at hcmp⟩
  · rw [strategyCost_le_iff (by decide : 0 < 2)]; intro I _
    exact (Finset.sum_le_univ_sum_of_nonneg fun i ↦ by fin_cases i <;> norm_num).trans_eq
      (by norm_num [Fin.sum_univ_two])
  · have hmem : (Finset.univ : Finset (Fin 2)) ∈ strategyChains (default : PackingStrategy 2) := by
      rw [mem_strategyChains_iff]; refine ⟨Finset.univ_nonempty, Or.inl fun i _ j _ hij ↦ ?_⟩
      exact (lt_or_gt_of_ne hij).imp (fun hlt ↦ by change decide (i < j) = true; simp [hlt])
        fun hgt ↦ by change decide (j < i) = true; simp [hgt]
    have hle := sum_le_strategyCost_of_mem_chains hmem (![(2 : ℝ), 1])
    rw [Fin.sum_univ_two] at hle
    linarith [show (![(2 : ℝ), 1]) 0 = 2 from rfl, show (![(2 : ℝ), 1]) 1 = 1 from rfl]

end Witnesses

attribute [irreducible] strategyCost

end PaperLib.EuclideanGeometry
