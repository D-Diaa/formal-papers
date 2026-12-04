module

public import PaperLib.Statistics.HighDimensional.LocalEntropy.ConstraintBalls
public import Mathlib.Data.Set.Card

import Mathlib.InformationTheory.Hamming

/-!
# Local Metric Entropy of Sparse Vector Sets and Large-Radius $\ell_1$ Balls

Geometric properties, subspace-union local packing upper bounds, block-Hamming Gilbert–Varshamov
lower bounds for `s`-sparse vectors in `EuclideanSpace ℝ (Fin n)`, and the resulting matching
large-radius local metric entropy lower bound for `l1ClosedBall n R`. All results are proved under
standard Lean axioms.

## Main declarations

- `PaperLib.ProbabilityTheory.sparseVectorSet`,
  `PaperLib.ProbabilityTheory.sparseVectorSet_def`,
  `PaperLib.ProbabilityTheory.mem_sparseVectorSet_iff`,
  `PaperLib.ProbabilityTheory.zero_mem_sparseVectorSet`,
  `PaperLib.ProbabilityTheory.smul_mem_sparseVectorSet`,
  `PaperLib.ProbabilityTheory.sparseVectorSet_mono`,
  `PaperLib.ProbabilityTheory.sparseVectorSet_eq_univ_of_le`.
- `PaperLib.ProbabilityTheory.isStarShaped_sparseVectorSet`,
  `PaperLib.ProbabilityTheory.isClosed_sparseVectorSet`,
  `PaperLib.ProbabilityTheory.not_isBounded_sparseVectorSet`,
  `PaperLib.ProbabilityTheory.not_convex_sparseVectorSet`,
  `PaperLib.ProbabilityTheory.isStarShaped_sparseVectorSet_inter_closedBall`,
  `PaperLib.ProbabilityTheory.isClosed_sparseVectorSet_inter_closedBall`,
  `PaperLib.ProbabilityTheory.isBounded_sparseVectorSet_inter_closedBall`,
  `PaperLib.ProbabilityTheory.diam_sparseVectorSet_inter_closedBall`.
- `PaperLib.ProbabilityTheory.localMetricEntropy_sparseVectorSet_le`,
  `PaperLib.ProbabilityTheory.localMetricEntropy_sparseVectorSet_inter_closedBall_le`.
- `PaperLib.ProbabilityTheory.le_localMetricEntropy_sparseVectorSet_inter_closedBall`,
  `PaperLib.ProbabilityTheory.le_localMetricEntropy_sparseVectorSet`.
- `PaperLib.ProbabilityTheory.sparseVectorSet_inter_closedBall_subset_l1ClosedBall`,
  `PaperLib.ProbabilityTheory.le_localMetricEntropy_l1ClosedBall_of_div_sqrt_lt`,
  `PaperLib.ProbabilityTheory.localMetricEntropy_l1ClosedBall_bounds_of_div_sqrt_lt`.
-/

public section

noncomputable section

open Filter Metric Set
open scoped ENNReal NNReal Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. Carrier and Geometry of `s`-Sparse Vector Sets -/

section Geometry

/-- The set of `s`-sparse vectors `{x ∈ ℝ^n | |{i | x i ≠ 0}| ≤ s}` in
`EuclideanSpace ℝ (Fin n)`. -/
def sparseVectorSet (n s : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ({i : Fin n | x i ≠ 0}).ncard ≤ s}

/-- Definitional expansion of `PaperLib.ProbabilityTheory.sparseVectorSet`. -/
theorem sparseVectorSet_def (n s : ℕ) :
    sparseVectorSet n s =
      {x : EuclideanSpace ℝ (Fin n) | ({i : Fin n | x i ≠ 0}).ncard ≤ s} := by rfl

/-- Membership characterization for `PaperLib.ProbabilityTheory.sparseVectorSet`. -/
@[simp, grind =]
theorem mem_sparseVectorSet_iff {n s : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ sparseVectorSet n s ↔ ({i : Fin n | x i ≠ 0}).ncard ≤ s := by rfl

private lemma mem_sparseVectorSet_iff_exists_finset {n s : ℕ}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ sparseVectorSet n s ↔ ∃ I : Finset (Fin n), I.card ≤ s ∧ ∀ i ∉ I, x i = 0 := by
  classical
  constructor
  · intro hx
    let I : Finset (Fin n) := Finset.univ.filter fun i ↦ x i ≠ 0
    have hcoe : (I : Set (Fin n)) = {i : Fin n | x i ≠ 0} := by
      ext i
      simp [I]
    refine ⟨I, ?_, ?_⟩
    · rw [← Set.ncard_coe_finset, hcoe]
      exact hx
    · intro i hi
      by_contra hne
      exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
  · rintro ⟨I, hcard, hzero⟩
    rw [mem_sparseVectorSet_iff]
    have hsub : {i : Fin n | x i ≠ 0} ⊆ (I : Set (Fin n)) := by
      intro i hi
      by_contra hnot
      exact hi (hzero i hnot)
    exact (Set.ncard_le_ncard hsub I.finite_toSet).trans (by simpa using hcard)

/-- The zero vector belongs to `sparseVectorSet n s` for all `n, s : ℕ`. -/
theorem zero_mem_sparseVectorSet (n s : ℕ) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈ sparseVectorSet n s := by
  simp [mem_sparseVectorSet_iff]

/-- `sparseVectorSet n s` is closed under scalar multiplication. -/
theorem smul_mem_sparseVectorSet {n s : ℕ} (t : ℝ) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ sparseVectorSet n s) :
    t • x ∈ sparseVectorSet n s := by
  rw [mem_sparseVectorSet_iff] at hx ⊢
  have hsub : {i : Fin n | (t • x) i ≠ 0} ⊆ {i : Fin n | x i ≠ 0} := by
    intro i hi hxi
    apply hi
    simp [PiLp.smul_apply, hxi]
  exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans hx

/-- `sparseVectorSet n s` is monotone in the sparsity level `s`. -/
theorem sparseVectorSet_mono {n s₁ s₂ : ℕ} (hs : s₁ ≤ s₂) :
    sparseVectorSet n s₁ ⊆ sparseVectorSet n s₂ :=
  fun _ hx ↦ hx.trans hs

/-- When `n ≤ s`, `sparseVectorSet n s` equals the entire ambient space `Set.univ`. -/
theorem sparseVectorSet_eq_univ_of_le {n s : ℕ} (hns : n ≤ s) :
    sparseVectorSet n s = Set.univ := by
  ext x
  simp only [mem_sparseVectorSet_iff, mem_univ, iff_true]
  calc ({i : Fin n | x i ≠ 0}).ncard
      ≤ (Set.univ : Set (Fin n)).ncard := Set.ncard_le_ncard (subset_univ _) (Set.toFinite _)
    _ = n := by simp
    _ ≤ s := hns

/-- `sparseVectorSet n s` is star-shaped (with star center `0`). -/
theorem isStarShaped_sparseVectorSet (n s : ℕ) :
    IsStarShaped (sparseVectorSet n s) := by
  rw [isStarShaped_iff]
  refine ⟨0, zero_mem_sparseVectorSet n s, fun x hx a b _ _ _ ↦ ?_⟩
  simpa using smul_mem_sparseVectorSet b hx

/-- `sparseVectorSet n s` is closed in `EuclideanSpace ℝ (Fin n)` as a finite union of coordinate
subspaces. -/
theorem isClosed_sparseVectorSet (n s : ℕ) :
    IsClosed (sparseVectorSet n s) := by
  classical
  let Fset : Finset (Finset (Fin n)) :=
    (Finset.univ : Finset (Fin n)).powerset.filter fun I ↦ I.card ≤ s
  have heq : sparseVectorSet n s =
      ⋃ I ∈ Fset, ⋂ i ∈ Iᶜ, {x : EuclideanSpace ℝ (Fin n) | x i = 0} := by
    ext x
    rw [mem_sparseVectorSet_iff_exists_finset]
    simp only [Fset, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and,
      mem_iUnion, mem_iInter, Finset.mem_compl, mem_ofPred_eq, exists_prop]
  rw [heq]
  refine Fset.finite_toSet.isClosed_biUnion fun I _ ↦ isClosed_biInter fun i _ ↦ ?_
  exact isClosed_eq (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i) continuous_const

private lemma single_mem_sparseVectorSet {n s : ℕ} (hs : 1 ≤ s) (i : Fin n) (t : ℝ) :
    PiLp.single 2 i t ∈ sparseVectorSet n s := by
  rw [mem_sparseVectorSet_iff_exists_finset]
  refine ⟨{i}, by simpa using hs, fun j hj ↦ ?_⟩
  have hji : j ≠ i := Finset.notMem_singleton.mp hj
  simp [hji]

/-- For `1 ≤ n` and `1 ≤ s`, the unconstrained `s`-sparse set `sparseVectorSet n s` is
unbounded. -/
theorem not_isBounded_sparseVectorSet {n s : ℕ} (hn : 1 ≤ n) (hs : 1 ≤ s) :
    ¬ Bornology.IsBounded (sparseVectorSet n s) := by
  intro hb
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hb
  let i₀ : Fin n := ⟨0, hn⟩
  let v : EuclideanSpace ℝ (Fin n) := (max R 0 + 1) • PiLp.single 2 i₀ (1 : ℝ)
  have hv_mem : v ∈ sparseVectorSet n s :=
    smul_mem_sparseVectorSet _ (single_mem_sparseVectorSet hs i₀ 1)
  have hv_ball : v ∈ Metric.closedBall 0 R := hR hv_mem
  rw [mem_closedBall_zero_iff] at hv_ball
  have hnorm : ‖v‖ = max R 0 + 1 := by
    have hpos : 0 ≤ max R 0 + 1 := by positivity
    simp [v, norm_smul, Real.norm_eq_abs, abs_of_nonneg hpos]
  linarith [le_max_left R 0]

/-- Whenever `1 ≤ s < n`, `sparseVectorSet n s` is not convex. -/
theorem not_convex_sparseVectorSet {n s : ℕ} (hs : 1 ≤ s) (hsn : s < n) :
    ¬ Convex ℝ (sparseVectorSet n s) := by
  classical
  intro hconv
  let embI : Fin s ↪ Fin n := ⟨Fin.castLE hsn.le, Fin.castLE_injective hsn.le⟩
  let I₁ : Finset (Fin n) := (Finset.univ : Finset (Fin s)).map embI
  have hcard_I₁ : I₁.card = s := by simp [I₁]
  let i_s : Fin n := ⟨s, hsn⟩
  have his_notMem : i_s ∉ I₁ := by
    simp only [I₁, embI, Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk,
      not_exists]
    intro j hj
    have hval := congr_arg Fin.val hj
    exact Nat.ne_of_lt j.2 hval
  let x : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i ↦ if i ∈ I₁ then (1 : ℝ) else 0
  let y : EuclideanSpace ℝ (Fin n) := PiLp.single 2 i_s (1 : ℝ)
  have hx : x ∈ sparseVectorSet n s := by
    rw [mem_sparseVectorSet_iff_exists_finset]
    exact ⟨I₁, hcard_I₁.le, fun i hi ↦ by simp [x, hi]⟩
  have hy : y ∈ sparseVectorSet n s := single_mem_sparseVectorSet hs i_s 1
  have hz : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y ∈ sparseVectorSet n s :=
    hconv hx hy (by norm_num) (by norm_num) (by norm_num)
  rw [mem_sparseVectorSet_iff] at hz
  let J : Finset (Fin n) := insert i_s I₁
  have hJ_card : J.card = s + 1 := by
    rw [Finset.card_insert_of_notMem his_notMem, hcard_I₁]
  have hJ_sub : (J : Set (Fin n)) ⊆
      {i : Fin n | ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) i ≠ 0} := by
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi₁
    · simp only [mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, x, y, his_notMem,
        ↓reduceIte, PiLp.single_eq_same]
      norm_num
    · have hne : i ≠ i_s := fun h ↦ his_notMem (h ▸ hi₁)
      simp only [mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, x, y, hi₁,
        ↓reduceIte, PiLp.single_apply, hne]
      norm_num
  have hle : s + 1 ≤ ({i : Fin n | ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) i ≠ 0}).ncard := by
    calc s + 1
        = (J : Set (Fin n)).ncard := by rw [Set.ncard_coe_finset, hJ_card]
      _ ≤ ({i : Fin n | ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) i ≠ 0}).ncard :=
          Set.ncard_le_ncard hJ_sub (Set.toFinite _)
  omega

/-- For `0 ≤ R`, the bounded `s`-sparse set `sparseVectorSet n s ∩ Metric.closedBall 0 R` is
star-shaped (with center `0`). -/
theorem isStarShaped_sparseVectorSet_inter_closedBall (n s : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    IsStarShaped (sparseVectorSet n s ∩ Metric.closedBall 0 R) := by
  rw [isStarShaped_iff]
  refine ⟨0, ⟨zero_mem_sparseVectorSet n s, by simp [hR]⟩, ?_⟩
  rintro x ⟨hx_sp, hx_ball⟩ a b ha hb hab
  rw [smul_zero, zero_add]
  refine ⟨smul_mem_sparseVectorSet b hx_sp, ?_⟩
  rw [mem_closedBall_zero_iff] at hx_ball ⊢
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hb]
  have hb1 : b ≤ 1 := by linarith
  calc b * ‖x‖
      ≤ b * R := mul_le_mul_of_nonneg_left hx_ball hb
    _ ≤ 1 * R := mul_le_mul_of_nonneg_right hb1 hR
    _ = R := one_mul R

/-- `sparseVectorSet n s ∩ Metric.closedBall 0 R` is closed in `EuclideanSpace ℝ (Fin n)`. -/
theorem isClosed_sparseVectorSet_inter_closedBall (n s : ℕ) (R : ℝ) :
    IsClosed (sparseVectorSet n s ∩ Metric.closedBall 0 R) :=
  (isClosed_sparseVectorSet n s).inter Metric.isClosed_closedBall

/-- `sparseVectorSet n s ∩ Metric.closedBall 0 R` is bounded in `EuclideanSpace ℝ (Fin n)`. -/
theorem isBounded_sparseVectorSet_inter_closedBall (n s : ℕ) (R : ℝ) :
    Bornology.IsBounded (sparseVectorSet n s ∩ Metric.closedBall 0 R) :=
  Metric.isBounded_closedBall.subset inter_subset_right

/-- For `1 ≤ n`, `1 ≤ s`, and `0 ≤ R`, the diameter of
`sparseVectorSet n s ∩ Metric.closedBall 0 R` is `2 * R`. -/
theorem diam_sparseVectorSet_inter_closedBall {n s : ℕ} (hn : 1 ≤ n) (hs : 1 ≤ s) {R : ℝ}
    (hR : 0 ≤ R) :
    Metric.diam (sparseVectorSet n s ∩ Metric.closedBall 0 R) = 2 * R := by
  refine le_antisymm ?_ ?_
  · exact (Metric.diam_mono inter_subset_right Metric.isBounded_closedBall).trans
      (Metric.diam_closedBall hR)
  · let i₀ : Fin n := ⟨0, hn⟩
    let e₀ : EuclideanSpace ℝ (Fin n) := PiLp.single 2 i₀ (1 : ℝ)
    have he₀ : ‖e₀‖ = 1 := by simp [e₀]
    let y : EuclideanSpace ℝ (Fin n) := R • e₀
    let z : EuclideanSpace ℝ (Fin n) := -(R • e₀)
    have hy : y ∈ sparseVectorSet n s ∩ Metric.closedBall 0 R := by
      refine ⟨smul_mem_sparseVectorSet R (single_mem_sparseVectorSet hs i₀ 1), ?_⟩
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg hR, he₀, mul_one]
    have hz : z ∈ sparseVectorSet n s ∩ Metric.closedBall 0 R := by
      have hz_eq : z = (-R) • e₀ := by simp [z, neg_smul]
      refine ⟨hz_eq ▸ smul_mem_sparseVectorSet (-R) (single_mem_sparseVectorSet hs i₀ 1), ?_⟩
      rw [mem_closedBall_zero_iff]
      simp [z, norm_smul, Real.norm_eq_abs, abs_of_nonneg hR, he₀]
    have hdist : dist y z = 2 * R := by
      have hsub : y - z = (2 * R) • e₀ := by simp only [y, z]; module
      rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), he₀,
        mul_one]
    rw [← hdist]
    exact Metric.dist_le_diam_of_mem (isBounded_sparseVectorSet_inter_closedBall n s R) hy hz

end Geometry

/-! ### 2. Subspace-Union Local Metric Entropy Upper Bound -/

section UpperBound

private lemma nat_choose_le_exp_mul_div_pow_sparse {N m : ℕ} (hm : 1 ≤ m) :
    (N.choose m : ℝ) ≤ (Real.exp 1 * (N : ℝ) / (m : ℝ)) ^ m := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hdesc : (m.factorial : ℝ) * (N.choose m : ℝ) ≤ (N : ℝ) ^ m := by
    exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose N m ▸ Nat.descFactorial_le_pow N m)
  have hexp : (m : ℝ) ^ m ≤ (Real.exp 1) ^ m * (m.factorial : ℝ) := by
    have h1 := (div_le_iff₀ (by exact_mod_cast Nat.factorial_pos m)).mp
      (Real.pow_div_factorial_le_exp (m : ℝ) hm_pos.le m)
    rwa [show Real.exp (m : ℝ) = (Real.exp 1) ^ m by
      rw [← mul_one (m : ℝ), Real.exp_nat_mul]] at h1
  rw [div_pow, le_div_iff₀ (by positivity), mul_pow]
  calc (N.choose m : ℝ) * (m : ℝ) ^ m
      ≤ (N.choose m : ℝ) * ((Real.exp 1) ^ m * (m.factorial : ℝ)) :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = (Real.exp 1) ^ m * ((m.factorial : ℝ) * (N.choose m : ℝ)) := by ring
    _ ≤ (Real.exp 1) ^ m * (N : ℝ) ^ m := mul_le_mul_of_nonneg_left hdesc (by positivity)

private lemma le_of_sq_le_sq_nonneg {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) :
    a ≤ b := by nlinarith

private lemma eq_of_sq_eq_sq_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 2 = b ^ 2) :
    a = b := by nlinarith

private def coordRestrict {n : ℕ} (I : Finset (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ I :=
  WithLp.toLp 2 fun j : I ↦ x j.1

private lemma dist_coordRestrict_le {n : ℕ} (I : Finset (Fin n))
    (x y : EuclideanSpace ℝ (Fin n)) :
    dist (coordRestrict I x) (coordRestrict I y) ≤ dist x y := by
  refine le_of_sq_le_sq_nonneg dist_nonneg ?_
  rw [dist_eq_norm, dist_eq_norm, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  have hsum : ∑ j : I, ‖(coordRestrict I x - coordRestrict I y) j‖ ^ 2 =
      ∑ i ∈ I, ‖(x - y) i‖ ^ 2 := by
    simp only [coordRestrict, PiLp.sub_apply]
    exact Finset.sum_coe_sort I fun i ↦ ‖x i - y i‖ ^ 2
  rw [hsum]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ I) fun _ _ _ ↦ sq_nonneg _

private lemma dist_coordRestrict_eq_of_support {n : ℕ} (I : Finset (Fin n))
    {x y : EuclideanSpace ℝ (Fin n)} (hx : ∀ i ∉ I, x i = 0) (hy : ∀ i ∉ I, y i = 0) :
    dist (coordRestrict I x) (coordRestrict I y) = dist x y := by
  refine eq_of_sq_eq_sq_nonneg dist_nonneg dist_nonneg ?_
  rw [dist_eq_norm, dist_eq_norm, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  have hsum : ∑ j : I, ‖(coordRestrict I x - coordRestrict I y) j‖ ^ 2 =
      ∑ i ∈ I, ‖(x - y) i‖ ^ 2 := by
    simp only [coordRestrict, PiLp.sub_apply]
    exact Finset.sum_coe_sort I fun i ↦ ‖x i - y i‖ ^ 2
  rw [hsum]
  refine Finset.sum_subset (Finset.subset_univ I) fun i _ hi ↦ ?_
  simp [PiLp.sub_apply, hx i hi, hy i hi]

/-- Upper bound on the local metric entropy of `sparseVectorSet n s` for `1 ≤ s ≤ n`, `0 ≤ c`,
and all `r : ℝ`. -/
theorem localMetricEntropy_sparseVectorSet_le {n s : ℕ} (hs : 1 ≤ s) (hsn : s ≤ n) (r : ℝ)
    {c : ℝ} (hc : 0 ≤ c) :
    localMetricEntropy (sparseVectorSet n s) r c ≤
      (s : ℝ) * Real.log (Real.exp 1 * (1 + 2 * c) * n / s) := by
  classical
  have hs_pos : (0 : ℝ) < s := by exact_mod_cast hs
  have hns_div : 1 ≤ (n : ℝ) / (s : ℝ) := (one_le_div hs_pos).mpr (by exact_mod_cast hsn)
  have hexp1 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have harg_ge_one : 1 ≤ Real.exp 1 * (1 + 2 * c) * n / s := by
    have heq : Real.exp 1 * (1 + 2 * c) * n / s =
        Real.exp 1 * (1 + 2 * c) * ((n : ℝ) / (s : ℝ)) := by ring
    rw [heq]
    have h12c : 1 ≤ 1 + 2 * c := by linarith
    have h1 : 1 ≤ Real.exp 1 * (1 + 2 * c) := one_le_mul_of_one_le_of_one_le hexp1 h12c
    exact one_le_mul_of_one_le_of_one_le h1 hns_div
  have hrhs_nonneg : 0 ≤ (s : ℝ) * Real.log (Real.exp 1 * (1 + 2 * c) * n / s) :=
    mul_nonneg hs_pos.le (Real.log_nonneg harg_ge_one)
  rcases le_or_gt r 0 with hr | hr
  · simpa [localMetricEntropy_of_nonpos hr] using hrhs_nonneg
  · by_cases hc1 : 1 < c
    · have hc0 : 0 < c := zero_lt_one.trans hc1
      have hne : (sparseVectorSet n s).Nonempty := ⟨0, zero_mem_sparseVectorSet n s⟩
      have hfin := localPackingNumber_ne_top (sparseVectorSet n s) hr hc0
      obtain ⟨ν, _, P, hP_sub, hP_pack, hP_ne, hP_card⟩ :=
        exists_localPacking_eq_localPackingNumber_euclidean hne hr hc0
      rw [localMetricEntropy_eq_log hne hr hc1 hfin, ← hP_card, ENat.toNat_natCast]
      let Sset : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard s
      have hP_cov : P ⊆ Sset.biUnion fun I ↦ P.filter fun x ↦ ∀ i ∉ I, x i = 0 := by
        intro x hxP
        have hx_sp : x ∈ sparseVectorSet n s := (hP_sub hxP).1
        obtain ⟨I₀, hI₀_card, hI₀_zero⟩ := mem_sparseVectorSet_iff_exists_finset.mp hx_sp
        have huniv_card : s ≤ Fintype.card (Fin n) := by simpa using hsn
        obtain ⟨I, hI₀_sub, hI_card⟩ := Finset.exists_superset_card_eq hI₀_card huniv_card
        refine Finset.mem_biUnion.mpr
          ⟨I, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ I, hI_card⟩, ?_⟩
        refine Finset.mem_filter.mpr ⟨hxP, fun i hi ↦ hI₀_zero i fun hi₀ ↦ hi (hI₀_sub hi₀)⟩
      have hcard_sum : P.card ≤ ∑ I ∈ Sset, (P.filter fun x ↦ ∀ i ∉ I, x i = 0).card :=
        (Finset.card_le_card hP_cov).trans Finset.card_biUnion_le
      have hpiece : ∀ I ∈ Sset,
          ((P.filter fun x ↦ ∀ i ∉ I, x i = 0).card : ℝ) ≤ (1 + 2 * c) ^ s := by
        intro I hI
        have hI_card : I.card = s := (Finset.mem_powersetCard.mp hI).2
        let P_I := P.filter fun x ↦ ∀ i ∉ I, x i = 0
        have hinj : Set.InjOn (coordRestrict I) (P_I : Set (EuclideanSpace ℝ (Fin n))) := by
          intro x hx y hy hxy
          have hx0 : ∀ i ∉ I, x i = 0 := (Finset.mem_filter.mp hx).2
          have hy0 : ∀ i ∉ I, y i = 0 := (Finset.mem_filter.mp hy).2
          have hd := dist_coordRestrict_eq_of_support I hx0 hy0
          rw [hxy, dist_self] at hd
          exact dist_eq_zero.mp hd.symm
        let Q_I : Finset (EuclideanSpace ℝ I) := P_I.image (coordRestrict I)
        have hQ_card : Q_I.card = P_I.card := Finset.card_image_of_injOn hinj
        have hQ_pack : IsClosedPacking (r / c) (Q_I : Set (EuclideanSpace ℝ I)) := by
          rw [isClosedPacking_iff]
          intro u hu v hv huv
          rcases Finset.mem_image.mp hu with ⟨x, hx, rfl⟩
          rcases Finset.mem_image.mp hv with ⟨y, hy, rfl⟩
          have hxy : x ≠ y := fun h ↦ huv (congr_arg _ h)
          have hx0 : ∀ i ∉ I, x i = 0 := (Finset.mem_filter.mp hx).2
          have hy0 : ∀ i ∉ I, y i = 0 := (Finset.mem_filter.mp hy).2
          rw [dist_coordRestrict_eq_of_support I hx0 hy0]
          exact (isClosedPacking_iff.mp hP_pack)
            (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1 hxy
        have hQ_ball : (Q_I : Set (EuclideanSpace ℝ I)) ⊆
            Metric.closedBall (coordRestrict I ν) r := by
          intro u hu
          rcases Finset.mem_image.mp hu with ⟨x, hx, rfl⟩
          have hx_ball : x ∈ Metric.closedBall ν r := (hP_sub (Finset.mem_filter.mp hx).1).2
          rw [mem_closedBall] at hx_ball ⊢
          exact (dist_coordRestrict_le I x ν).trans hx_ball
        have hbound := hQ_pack.card_le_of_subset_closedBall hr.le (div_pos hr hc0) hQ_ball
        have hfinrank : Module.finrank ℝ (EuclideanSpace ℝ I) = s := by
          rw [finrank_euclideanSpace, Fintype.card_coe, hI_card]
        have hratio : 1 + 2 * r / (r / c) = 1 + 2 * c := by field_simp [hr.ne', hc0.ne']
        rw [hQ_card, hfinrank, hratio] at hbound
        exact hbound
      have hcard_Sset : Sset.card = n.choose s := by
        simp [Sset, Finset.card_powersetCard]
      have hP_real_le : (P.card : ℝ) ≤ (Real.exp 1 * (1 + 2 * c) * n / s) ^ s := by
        calc (P.card : ℝ)
            ≤ ∑ I ∈ Sset, ((P.filter fun x ↦ ∀ i ∉ I, x i = 0).card : ℝ) := by
              exact_mod_cast hcard_sum
          _ ≤ ∑ _I ∈ Sset, (1 + 2 * c) ^ s := Finset.sum_le_sum hpiece
          _ = (n.choose s : ℝ) * (1 + 2 * c) ^ s := by
              simp [hcard_Sset]
          _ ≤ (Real.exp 1 * (n : ℝ) / (s : ℝ)) ^ s * (1 + 2 * c) ^ s :=
              mul_le_mul_of_nonneg_right (nat_choose_le_exp_mul_div_pow_sparse hs) (by positivity)
          _ = (Real.exp 1 * (1 + 2 * c) * n / s) ^ s := by
              rw [← mul_pow]
              congr 1
              ring
      have hP_pos : (0 : ℝ) < P.card := Nat.cast_pos.mpr hP_ne.card_pos
      have hlog := Real.log_le_log hP_pos hP_real_le
      rwa [Real.log_pow] at hlog
    · rw [localMetricEntropy_def]
      simpa [hc1] using hrhs_nonneg

/-- Upper bound on the local metric entropy of the bounded `s`-sparse set
`sparseVectorSet n s ∩ Metric.closedBall 0 R` for `1 ≤ s ≤ n`, `0 ≤ c`, and all `R, r : ℝ`. -/
theorem localMetricEntropy_sparseVectorSet_inter_closedBall_le {n s : ℕ} (hs : 1 ≤ s)
    (hsn : s ≤ n) (R r : ℝ) {c : ℝ} (hc : 0 ≤ c) :
    localMetricEntropy (sparseVectorSet n s ∩ Metric.closedBall 0 R) r c ≤
      (s : ℝ) * Real.log (Real.exp 1 * (1 + 2 * c) * n / s) :=
  (localMetricEntropy_mono_set inter_subset_left r c).trans
    (localMetricEntropy_sparseVectorSet_le hs hsn r hc)

end UpperBound

/-! ### 3. Block-Hamming Gilbert–Varshamov Packing Lower Bound -/

section LowerBound

private lemma exp_one_bounds_sparse : (8 / 3 : ℝ) ≤ Real.exp 1 ∧ Real.exp 1 ≤ 3 := by
  refine ⟨?_, ?_⟩
  · have h4 := Real.sum_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ 1) 4
    norm_num [Finset.sum_range_succ, Nat.factorial] at h4
    exact h4
  · have h1 : (5 / 6 : ℝ) ≤ Real.exp (-1 / 6 : ℝ) := by
      linarith [Real.add_one_le_exp (-1 / 6 : ℝ)]
    have h2 : (5 / 6 : ℝ) ^ 6 ≤ (Real.exp (-1 / 6 : ℝ)) ^ 6 :=
      pow_le_pow_left₀ (by positivity) h1 6
    rw [← Real.exp_nat_mul] at h2
    have h3 : (6 : ℕ) * (-1 / 6 : ℝ) = -1 := by norm_num
    rw [h3, Real.exp_neg] at h2
    have h5 : (1 / 3 : ℝ) ≤ (Real.exp 1)⁻¹ := (by norm_num : (1 / 3 : ℝ) ≤ (5 / 6) ^ 6).trans h2
    have hexp : 0 < Real.exp 1 := Real.exp_pos 1
    have h6 := mul_le_mul_of_nonneg_right h5 hexp.le
    rw [inv_mul_cancel₀ hexp.ne'] at h6
    linarith

private lemma exists_block_hamming_code {s b : ℕ} (hb : 8 ≤ b) :
    ∃ C : Finset (Fin s → Fin b),
      C.Nonempty ∧
      (C : Set (Fin s → Fin b)).Pairwise (fun f g ↦ s / 2 < hammingDist f g) ∧
      b ^ (s - s / 2) ≤ C.card * 2 ^ s := by
  classical
  let Ω := Fin s → Fin b
  let Pset : Finset (Finset Ω) :=
    (Finset.univ : Finset Ω).powerset.filter fun C : Finset Ω ↦
      (C : Set Ω).Pairwise fun f g ↦ s / 2 < hammingDist f g
  have hPset_ne : Pset.Nonempty := ⟨∅, by simp [Pset]⟩
  obtain ⟨C, hC_mem, hC_max⟩ := Finset.exists_max_image Pset Finset.card hPset_ne
  have hC_pair : (C : Set Ω).Pairwise fun f g ↦ s / 2 < hammingDist f g :=
    (Finset.mem_filter.mp hC_mem).2
  have hC_cov : ∀ g : Ω, ∃ f ∈ C, hammingDist f g ≤ s / 2 := by
    intro g
    by_contra! hgt
    have hg_notMem : g ∉ C := by
      intro hgC
      have h0 := hgt g hgC
      simp at h0
    have hins_pair : ((insert g C : Finset Ω) : Set Ω).Pairwise
        fun f₁ f₂ ↦ s / 2 < hammingDist f₁ f₂ := by
      rw [Finset.coe_insert, Set.pairwise_insert]
      refine ⟨hC_pair, fun f hf _ ↦ ⟨?_, hgt f hf⟩⟩
      have hfg := hgt f hf
      rwa [hammingDist_comm] at hfg
    have hins_mem : insert g C ∈ Pset :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hins_pair⟩
    have hle := hC_max (insert g C) hins_mem
    rw [Finset.card_insert_of_notMem hg_notMem] at hle
    omega
  have hb_pos : 0 < b := by omega
  have hC_ne : C.Nonempty := by
    obtain ⟨f, hf, _⟩ := hC_cov (fun _ ↦ ⟨0, hb_pos⟩)
    exact ⟨f, hf⟩
  have hball_le : ∀ f : Ω,
      (Finset.univ.filter fun g : Ω ↦ hammingDist f g ≤ s / 2).card ≤ 2 ^ s * b ^ (s / 2) := by
    intro f
    let t := s / 2
    let Dset : Finset (Finset (Fin s)) := (Finset.univ : Finset (Fin s)).powersetCard t
    have hsub : (Finset.univ.filter fun g : Ω ↦ hammingDist f g ≤ t) ⊆
        Dset.biUnion fun D ↦ Finset.univ.filter fun g : Ω ↦ ∀ i ∉ D, g i = f i := by
      intro g hg
      have hdist : (Finset.univ.filter fun i : Fin s ↦ f i ≠ g i).card ≤ t := by
        simpa [hammingDist] using (Finset.mem_filter.mp hg).2
      have ht_le : t ≤ Fintype.card (Fin s) := by simp [t]; omega
      obtain ⟨D, hD_sup, hD_card⟩ := Finset.exists_superset_card_eq hdist ht_le
      refine Finset.mem_biUnion.mpr
        ⟨D, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ D, hD_card⟩, ?_⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ g, fun i hi ↦ ?_⟩
      by_contra hne
      exact hi (hD_sup (Finset.mem_filter.mpr ⟨Finset.mem_univ i, Ne.symm hne⟩))
    have hfiber : ∀ D ∈ Dset,
        (Finset.univ.filter fun g : Ω ↦ ∀ i ∉ D, g i = f i).card ≤ b ^ t := by
      intro D hD
      have hD_card : D.card = t := (Finset.mem_powersetCard.mp hD).2
      let resD : Ω → (D → Fin b) := fun g j ↦ g j.1
      have hinj : Set.InjOn resD
          ((Finset.univ.filter fun g : Ω ↦ ∀ i ∉ D, g i = f i) : Set Ω) := by
        intro g₁ hg₁ g₂ hg₂ heq
        funext i
        by_cases hi : i ∈ D
        · exact congr_fun heq ⟨i, hi⟩
        · have h1 := (Finset.mem_filter.mp hg₁).2 i hi
          have h2 := (Finset.mem_filter.mp hg₂).2 i hi
          rw [h1, h2]
      calc (Finset.univ.filter fun g : Ω ↦ ∀ i ∉ D, g i = f i).card
          = ((Finset.univ.filter fun g : Ω ↦ ∀ i ∉ D, g i = f i).image resD).card :=
            (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.univ : Finset (D → Fin b)).card :=
            Finset.card_le_card (Finset.subset_univ _)
        _ = b ^ t := by
            rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, hD_card]
    have hDset_card : Dset.card ≤ 2 ^ s := by
      have hDset_sub : Dset ⊆ (Finset.univ : Finset (Fin s)).powerset :=
        fun D hD ↦ Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp hD).1
      calc Dset.card
          ≤ (Finset.univ : Finset (Fin s)).powerset.card := Finset.card_le_card hDset_sub
        _ = 2 ^ s := by simp
    calc (Finset.univ.filter fun g : Ω ↦ hammingDist f g ≤ t).card
        ≤ ∑ D ∈ Dset, (Finset.univ.filter fun g : Ω ↦ ∀ i ∉ D, g i = f i).card :=
          (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      _ ≤ ∑ _D ∈ Dset, b ^ t := Finset.sum_le_sum hfiber
      _ = Dset.card * b ^ t := by simp
      _ ≤ 2 ^ s * b ^ t := Nat.mul_le_mul_right _ hDset_card
  have huniv_sub : (Finset.univ : Finset Ω) ⊆
      C.biUnion fun f ↦ Finset.univ.filter fun g : Ω ↦ hammingDist f g ≤ s / 2 := by
    intro g _
    obtain ⟨f, hf, hfg⟩ := hC_cov g
    exact Finset.mem_biUnion.mpr ⟨f, hf, Finset.mem_filter.mpr ⟨Finset.mem_univ g, hfg⟩⟩
  have hvol : b ^ s ≤ C.card * (2 ^ s * b ^ (s / 2)) := by
    calc b ^ s
        = (Finset.univ : Finset Ω).card := by
            simp [Ω, Fintype.card_fin]
      _ ≤ ∑ f ∈ C, (Finset.univ.filter fun g : Ω ↦ hammingDist f g ≤ s / 2).card :=
          (Finset.card_le_card huniv_sub).trans Finset.card_biUnion_le
      _ ≤ ∑ _f ∈ C, (2 ^ s * b ^ (s / 2)) := Finset.sum_le_sum fun f _ ↦ hball_le f
      _ = C.card * (2 ^ s * b ^ (s / 2)) := by simp
  have hpow_split : b ^ (s - s / 2) * b ^ (s / 2) = b ^ s := by
    rw [← pow_add, Nat.sub_add_cancel (Nat.div_le_self s 2)]
  have hmul_le : b ^ (s - s / 2) * b ^ (s / 2) ≤ (C.card * 2 ^ s) * b ^ (s / 2) := by
    linarith [hpow_split, hvol]
  exact ⟨C, hC_ne, hC_pair, Nat.le_of_mul_le_mul_right hmul_le (pow_pos hb_pos _)⟩

private def blockIdx {n s b : ℕ} (hsb : s * b ≤ n) (i : Fin s) (k : Fin b) : Fin n :=
  ⟨i.1 * b + k.1, by
    have h1 : i.1 + 1 ≤ s := i.2
    have h2 : i.1 * b + k.1 < (i.1 + 1) * b := by
      have hk : k.1 < b := k.2
      linarith
    exact h2.trans_le ((Nat.mul_le_mul_right b h1).trans hsb)⟩

private lemma blockIdx_eq_iff {n s b : ℕ} (hsb : s * b ≤ n) {i₁ i₂ : Fin s} {k₁ k₂ : Fin b} :
    blockIdx hsb i₁ k₁ = blockIdx hsb i₂ k₂ ↔ i₁ = i₂ ∧ k₁ = k₂ := by
  refine ⟨fun heq ↦ ?_, fun ⟨hi, hk⟩ ↦ by rw [hi, hk]⟩
  have hval : i₁.1 * b + k₁.1 = i₂.1 * b + k₂.1 := congr_arg Fin.val heq
  have hi : i₁ = i₂ := by
    ext
    rcases lt_trichotomy i₁.1 i₂.1 with hlt | heq_i | hgt
    · have h1 : (i₁.1 + 1) * b ≤ i₂.1 * b := Nat.mul_le_mul_right b hlt
      have hk₁ : k₁.1 < b := k₁.2
      linarith
    · exact heq_i
    · have h1 : (i₂.1 + 1) * b ≤ i₁.1 * b := Nat.mul_le_mul_right b hgt
      have hk₂ : k₂.1 < b := k₂.2
      linarith
  subst hi
  refine ⟨rfl, ?_⟩
  ext
  omega

private def blockSparseVec {n s b : ℕ} (hsb : s * b ≤ n) (amp : ℝ) (f : Fin s → Fin b) :
    EuclideanSpace ℝ (Fin n) :=
  ∑ i : Fin s, amp • PiLp.single 2 (blockIdx hsb i (f i)) (1 : ℝ)

private lemma blockSparseVec_apply {n s b : ℕ} (hsb : s * b ≤ n) (amp : ℝ)
    (f : Fin s → Fin b) (j : Fin n) :
    blockSparseVec hsb amp f j =
      ∑ i : Fin s, if j = blockIdx hsb i (f i) then amp else 0 := by
  dsimp only [blockSparseVec]
  change WithLp.ofLp (∑ i : Fin s,
    (amp • PiLp.single 2 (blockIdx hsb i (f i)) (1 : ℝ) : EuclideanSpace ℝ (Fin n))) j = _
  simp [Pi.single_apply]

private lemma blockSparseVec_apply_eq {n s b : ℕ} (hsb : s * b ≤ n) (amp : ℝ)
    (f : Fin s → Fin b) (i : Fin s) :
    blockSparseVec hsb amp f (blockIdx hsb i (f i)) = amp := by
  rw [blockSparseVec_apply, Finset.sum_eq_single i]
  · simp
  · intro i' _ hi'
    have hne : blockIdx hsb i (f i) ≠ blockIdx hsb i' (f i') :=
      fun h ↦ hi' ((blockIdx_eq_iff hsb).mp h).1.symm
    simp [hne]
  · simp

private lemma blockSparseVec_apply_of_forall_ne {n s b : ℕ} (hsb : s * b ≤ n) (amp : ℝ)
    (f : Fin s → Fin b) {j : Fin n} (hj : ∀ i : Fin s, j ≠ blockIdx hsb i (f i)) :
    blockSparseVec hsb amp f j = 0 := by
  rw [blockSparseVec_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  simp [hj i]

private lemma exp_mul_div_pow_le_pow_ten {n s M : ℕ} (hs : 1 ≤ s) (hsn : 8 * s ≤ n)
    (hcard : (n / s) ^ (s - s / 2) ≤ M * 2 ^ s) :
    (1 / 10 : ℝ) * (s : ℝ) * Real.log (Real.exp 1 * n / s) ≤ Real.log (M : ℝ) := by
  let b : ℕ := n / s
  have hb : 8 ≤ b := (Nat.le_div_iff_mul_le hs).mpr hsn
  have hs_pos : (0 : ℝ) < s := by exact_mod_cast hs
  have hb_real : (8 : ℝ) ≤ b := by exact_mod_cast hb
  have hbs_nat : b ^ s ≤ M ^ 2 * 4 ^ s := by
    have hsq_nat : (b ^ (s - s / 2)) ^ 2 ≤ (M * 2 ^ s) ^ 2 := Nat.pow_le_pow_left hcard 2
    have h2s : s ≤ 2 * (s - s / 2) := by omega
    have hb1 : 1 ≤ b := by omega
    have hpow4 : (2 ^ s) ^ 2 = 4 ^ s := by
      rw [← pow_mul, mul_comm s 2, pow_mul]
      norm_num
    calc b ^ s
        ≤ b ^ (2 * (s - s / 2)) := Nat.pow_le_pow_right hb1 h2s
      _ = (b ^ (s - s / 2)) ^ 2 := by rw [← pow_mul, mul_comm]
      _ ≤ (M * 2 ^ s) ^ 2 := hsq_nat
      _ = M ^ 2 * 4 ^ s := by rw [mul_pow, hpow4]
  have hb4_pow : ((b : ℝ) / 4) ^ s ≤ (M : ℝ) ^ 2 := by
    rw [div_pow, div_le_iff₀ (by positivity)]
    exact_mod_cast hbs_nat
  have hM_pos : (0 : ℝ) < M := by
    have hpos_pow : 0 < ((b : ℝ) / 4) ^ s := by positivity
    have hM2 : 0 < (M : ℝ) ^ 2 := hpos_pow.trans_le hb4_pow
    rcases Nat.eq_zero_or_pos M with rfl | hM
    · simp at hM2
    · exact_mod_cast hM
  have hbase_le : Real.exp 1 * (n : ℝ) / (s : ℝ) ≤ ((b : ℝ) / 4) ^ 5 := by
    have hn_lt : n < (b + 1) * s := by
      have hmod : n % s < s := Nat.mod_lt n hs
      have hdiv : s * b + n % s = n := Nat.div_add_mod n s
      linarith
    have hns_le : (n : ℝ) / (s : ℝ) ≤ (b : ℝ) + 1 := by
      rw [div_le_iff₀ hs_pos]
      have hcast : (n : ℝ) ≤ ((b + 1) * s : ℕ) := by exact_mod_cast hn_lt.le
      push_cast at hcast
      exact hcast
    have hb98 : (b : ℝ) + 1 ≤ (9 / 8 : ℝ) * (b : ℝ) := by linarith
    have hexp3 : Real.exp 1 ≤ 3 := exp_one_bounds_sparse.2
    have hu_ge : (2 : ℝ) ≤ (b : ℝ) / 4 := by linarith
    have hu4 : (16 : ℝ) ≤ ((b : ℝ) / 4) ^ 4 := by
      calc (16 : ℝ)
          = (2 : ℝ) ^ 4 := by norm_num
        _ ≤ ((b : ℝ) / 4) ^ 4 := pow_le_pow_left₀ (by positivity) hu_ge 4
    have h4b : 4 * (b : ℝ) ≤ ((b : ℝ) / 4) ^ 5 := by
      calc 4 * (b : ℝ)
          = 16 * ((b : ℝ) / 4) := by ring
        _ ≤ ((b : ℝ) / 4) ^ 4 * ((b : ℝ) / 4) :=
            mul_le_mul_of_nonneg_right hu4 (by positivity)
        _ = ((b : ℝ) / 4) ^ 5 := by ring
    calc Real.exp 1 * (n : ℝ) / (s : ℝ)
        = Real.exp 1 * ((n : ℝ) / (s : ℝ)) := mul_div_assoc _ _ _
      _ ≤ 3 * ((9 / 8 : ℝ) * (b : ℝ)) :=
          mul_le_mul hexp3 (hns_le.trans hb98) (by positivity) (by positivity)
      _ ≤ 4 * (b : ℝ) := by linarith
      _ ≤ ((b : ℝ) / 4) ^ 5 := h4b
  have hpow10 : (Real.exp 1 * (n : ℝ) / (s : ℝ)) ^ s ≤ (M : ℝ) ^ 10 := by
    calc (Real.exp 1 * (n : ℝ) / (s : ℝ)) ^ s
        ≤ (((b : ℝ) / 4) ^ 5) ^ s := pow_le_pow_left₀ (by positivity) hbase_le s
      _ = (((b : ℝ) / 4) ^ s) ^ 5 := by rw [← pow_mul, mul_comm, pow_mul]
      _ ≤ ((M : ℝ) ^ 2) ^ 5 := pow_le_pow_left₀ (by positivity) hb4_pow 5
      _ = (M : ℝ) ^ 10 := by rw [← pow_mul]
  have hn_pos : (0 : ℝ) < n := by
    have : 1 ≤ n := by omega
    exact_mod_cast this
  have hlog := Real.log_le_log (by positivity) hpow10
  rw [Real.log_pow, Real.log_pow] at hlog
  push_cast at hlog
  linarith

/-- Block-Hamming Gilbert–Varshamov lower bound on the local metric entropy of the bounded
`s`-sparse set `sparseVectorSet n s ∩ Metric.closedBall 0 R` for `1 ≤ s`, `8 * s ≤ n`,
`0 < r ≤ R`, and `1 < c`. -/
theorem le_localMetricEntropy_sparseVectorSet_inter_closedBall {n s : ℕ} (hs : 1 ≤ s)
    (hsn : 8 * s ≤ n) {R r c : ℝ} (hr : 0 < r) (hrR : r ≤ R) (hc : 1 < c) :
    (1 / 10 : ℝ) * (s : ℝ) * Real.log (Real.exp 1 * n / s) ≤
      localMetricEntropy (sparseVectorSet n s ∩ Metric.closedBall 0 R) r c := by
  classical
  let b : ℕ := n / s
  have hb : 8 ≤ b := (Nat.le_div_iff_mul_le hs).mpr hsn
  have hsb : s * b ≤ n := Nat.mul_div_le n s
  obtain ⟨C, hC_ne, hC_pair, hC_card⟩ := exists_block_hamming_code (s := s) hb
  have hs_pos : (0 : ℝ) < s := by exact_mod_cast hs
  let amp : ℝ := r / Real.sqrt s
  have hamp_sq : amp ^ 2 = r ^ 2 / (s : ℝ) := by
    dsimp only [amp]
    rw [div_pow, Real.sq_sqrt hs_pos.le]
  let emb : (Fin s → Fin b) → EuclideanSpace ℝ (Fin n) := blockSparseVec hsb amp
  have hemb_sp : ∀ f : Fin s → Fin b, emb f ∈ sparseVectorSet n s := by
    intro f
    rw [mem_sparseVectorSet_iff_exists_finset]
    let I : Finset (Fin n) := (Finset.univ : Finset (Fin s)).image fun i ↦ blockIdx hsb i (f i)
    refine ⟨I, ?_, fun j hj ↦ ?_⟩
    · calc I.card
          ≤ (Finset.univ : Finset (Fin s)).card := Finset.card_image_le
        _ = s := by simp
    · refine blockSparseVec_apply_of_forall_ne hsb amp f fun i hjeq ↦ hj ?_
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hjeq.symm⟩
  have hemb_norm : ∀ f : Fin s → Fin b, ‖emb f‖ = r := by
    intro f
    let idxF : Fin s → Fin n := fun i ↦ blockIdx hsb i (f i)
    have hinj_idx : Function.Injective idxF := fun i₁ i₂ h ↦ ((blockIdx_eq_iff hsb).mp h).1
    refine eq_of_sq_eq_sq_nonneg (norm_nonneg _) hr.le ?_
    rw [PiLp.norm_sq_eq_of_L2]
    have hsub_sum : ∑ j : Fin n, ‖emb f j‖ ^ 2 =
        ∑ j ∈ (Finset.univ : Finset (Fin s)).image idxF, ‖emb f j‖ ^ 2 := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_).symm
      have hj0 : emb f j = 0 := blockSparseVec_apply_of_forall_ne hsb amp f fun i hjeq ↦
        hj (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hjeq.symm⟩)
      simp [hj0]
    rw [hsub_sum, Finset.sum_image fun i₁ _ i₂ _ h ↦ hinj_idx h]
    have hterm : ∀ i : Fin s, ‖emb f (idxF i)‖ ^ 2 = amp ^ 2 := fun i ↦ by
      simp [emb, idxF, blockSparseVec_apply_eq, Real.norm_eq_abs, sq_abs]
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hamp_sq,
      mul_div_cancel₀ _ hs_pos.ne']
  have hemb_dist_sq : ∀ {f g : Fin s → Fin b}, s / 2 < hammingDist f g →
      r ^ 2 ≤ dist (emb f) (emb g) ^ 2 := by
    intro f g hdist
    let D : Finset (Fin s) := Finset.univ.filter fun i ↦ f i ≠ g i
    have hD_card : s / 2 < D.card := by simpa [D, hammingDist] using hdist
    have hs_le_2D : s ≤ 2 * D.card := by omega
    let A₁ : Finset (Fin n) := D.image fun i ↦ blockIdx hsb i (f i)
    let A₂ : Finset (Fin n) := D.image fun i ↦ blockIdx hsb i (g i)
    have hdisj : Disjoint A₁ A₂ := by
      rw [Finset.disjoint_left]
      intro j hj₁ hj₂
      rcases Finset.mem_image.mp hj₁ with ⟨i₁, hi₁, rfl⟩
      rcases Finset.mem_image.mp hj₂ with ⟨i₂, _, heq⟩
      obtain ⟨rfl, hgf⟩ := (blockIdx_eq_iff hsb).mp heq
      exact (Finset.mem_filter.mp hi₁).2 hgf.symm
    have hinj₁ : Set.InjOn (fun i : Fin s ↦ blockIdx hsb i (f i)) (D : Set (Fin s)) :=
      fun i₁ _ i₂ _ h ↦ ((blockIdx_eq_iff hsb).mp h).1
    have hinj₂ : Set.InjOn (fun i : Fin s ↦ blockIdx hsb i (g i)) (D : Set (Fin s)) :=
      fun i₁ _ i₂ _ h ↦ ((blockIdx_eq_iff hsb).mp h).1
    have hval₁ : ∀ j ∈ A₁, ‖(emb f - emb g) j‖ ^ 2 = amp ^ 2 := by
      intro j hj
      rcases Finset.mem_image.mp hj with ⟨i, hiD, rfl⟩
      have hfg_i : f i ≠ g i := (Finset.mem_filter.mp hiD).2
      have h1 : emb f (blockIdx hsb i (f i)) = amp := blockSparseVec_apply_eq hsb amp f i
      have h2 : emb g (blockIdx hsb i (f i)) = 0 := by
        refine blockSparseVec_apply_of_forall_ne hsb amp g fun i' heq ↦ ?_
        obtain ⟨rfl, hfg⟩ := (blockIdx_eq_iff hsb).mp heq
        exact hfg_i hfg
      simp [PiLp.sub_apply, h1, h2, Real.norm_eq_abs, sq_abs]
    have hval₂ : ∀ j ∈ A₂, ‖(emb f - emb g) j‖ ^ 2 = amp ^ 2 := by
      intro j hj
      rcases Finset.mem_image.mp hj with ⟨i, hiD, rfl⟩
      have hfg_i : f i ≠ g i := (Finset.mem_filter.mp hiD).2
      have h1 : emb f (blockIdx hsb i (g i)) = 0 := by
        refine blockSparseVec_apply_of_forall_ne hsb amp f fun i' heq ↦ ?_
        obtain ⟨rfl, hgf⟩ := (blockIdx_eq_iff hsb).mp heq
        exact hfg_i hgf.symm
      have h2 : emb g (blockIdx hsb i (g i)) = amp := blockSparseVec_apply_eq hsb amp g i
      simp [PiLp.sub_apply, h1, h2, Real.norm_eq_abs, sq_abs]
    rw [dist_eq_norm, PiLp.norm_sq_eq_of_L2]
    calc r ^ 2
        = (s : ℝ) * amp ^ 2 := by rw [hamp_sq, mul_div_cancel₀ _ hs_pos.ne']
      _ ≤ (2 * (D.card : ℝ)) * amp ^ 2 := by
          gcongr
          exact_mod_cast hs_le_2D
      _ = (∑ j ∈ A₁, ‖(emb f - emb g) j‖ ^ 2) + ∑ j ∈ A₂, ‖(emb f - emb g) j‖ ^ 2 := by
          rw [Finset.sum_congr rfl hval₁, Finset.sum_congr rfl hval₂, Finset.sum_const,
            Finset.sum_const, Finset.card_image_of_injOn hinj₁, Finset.card_image_of_injOn hinj₂,
            nsmul_eq_mul]
          ring
      _ = ∑ j ∈ A₁ ∪ A₂, ‖(emb f - emb g) j‖ ^ 2 := (Finset.sum_union hdisj).symm
      _ ≤ ∑ j : Fin n, ‖(emb f - emb g) j‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _
  have hr2_pos : 0 < r ^ 2 := sq_pos_of_pos hr
  have hinj_C : Set.InjOn emb (C : Set (Fin s → Fin b)) := by
    intro f hf g hg heq
    by_contra hne
    have hsq := hemb_dist_sq (hC_pair hf hg hne)
    rw [heq, dist_self, zero_pow two_ne_zero] at hsq
    linarith
  let S : Finset (EuclideanSpace ℝ (Fin n)) := C.image emb
  have hS_card : S.card = C.card := Finset.card_image_of_injOn hinj_C
  let K : Set (EuclideanSpace ℝ (Fin n)) := sparseVectorSet n s ∩ Metric.closedBall 0 R
  have hR0 : 0 ≤ R := hr.le.trans hrR
  have h0_mem : (0 : EuclideanSpace ℝ (Fin n)) ∈ K :=
    ⟨zero_mem_sparseVectorSet n s, by simp [hR0]⟩
  have hS_sub : (S : Set (EuclideanSpace ℝ (Fin n))) ⊆ K ∩ Metric.closedBall 0 r := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨f, _, rfl⟩
    refine ⟨⟨hemb_sp f, ?_⟩, ?_⟩
    · rw [mem_closedBall_zero_iff, hemb_norm f]; exact hrR
    · rw [mem_closedBall_zero_iff, hemb_norm f]
  have hS_pack : IsClosedPacking (r / c) (S : Set (EuclideanSpace ℝ (Fin n))) := by
    rw [isClosedPacking_iff]
    intro x hx y hy hxy
    rcases Finset.mem_image.mp hx with ⟨f, hf, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨g, hg, rfl⟩
    have hfg : f ≠ g := fun h ↦ hxy (congr_arg _ h)
    have hrc_le : r / c ≤ r := div_le_self hr.le hc.le
    have hrc_nonneg : 0 ≤ r / c := by positivity
    exact le_of_sq_le_sq_nonneg dist_nonneg
      ((pow_le_pow_left₀ hrc_nonneg hrc_le 2).trans (hemb_dist_sq (hC_pair hf hg hfg)))
  have hc0 : 0 < c := zero_lt_one.trans hc
  have hfin := localPackingNumber_ne_top K hr hc0
  rw [localMetricEntropy_eq_log ⟨0, h0_mem⟩ hr hc hfin]
  have hpack_le : (C.card : ℕ∞) ≤ localPackingNumber K r c := by
    rw [← hS_card]
    exact (hS_pack.card_le_closedPackingNumber hS_sub).trans
      (closedPackingNumber_inter_closedBall_le_localPackingNumber h0_mem r c)
  have htoNat := ENat.toNat_le_toNat hpack_le hfin
  simp only [ENat.toNat_natCast] at htoNat
  have hC_pos : (0 : ℝ) < C.card := Nat.cast_pos.mpr hC_ne.card_pos
  exact (exp_mul_div_pow_le_pow_ten hs hsn hC_card).trans
    (Real.log_le_log hC_pos (by exact_mod_cast htoNat))

/-- Unconditional block-Hamming lower bound on the local metric entropy of `sparseVectorSet n s`
for `1 ≤ s`, `8 * s ≤ n`, `0 < r`, and `1 < c`. -/
theorem le_localMetricEntropy_sparseVectorSet {n s : ℕ} (hs : 1 ≤ s) (hsn : 8 * s ≤ n)
    {r c : ℝ} (hr : 0 < r) (hc : 1 < c) :
    (1 / 10 : ℝ) * (s : ℝ) * Real.log (Real.exp 1 * n / s) ≤
      localMetricEntropy (sparseVectorSet n s) r c :=
  (le_localMetricEntropy_sparseVectorSet_inter_closedBall hs hsn hr le_rfl hc).trans
    (localMetricEntropy_mono_set inter_subset_left r c)

-- Concrete two-sided local metric entropy check for `1`-sparse unit vectors in
-- `EuclideanSpace ℝ (Fin 8)` at `r = 1, c = 2`.
example :
    (1 / 10 : ℝ) * Real.log (8 * Real.exp 1) ≤
        localMetricEntropy
          (sparseVectorSet 8 1 ∩ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 8)) 1) 1 2 ∧
      localMetricEntropy
          (sparseVectorSet 8 1 ∩ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 8)) 1) 1 2 ≤
        Real.log (40 * Real.exp 1) := by
  refine ⟨?_, ?_⟩
  · have hlow := le_localMetricEntropy_sparseVectorSet_inter_closedBall
      (n := 8) (s := 1) (R := 1) (r := 1) (c := 2)
      le_rfl (by omega) zero_lt_one le_rfl one_lt_two
    have heq : Real.exp 1 * (8 : ℕ) / (1 : ℕ) = 8 * Real.exp 1 := by push_cast; ring
    rw [heq] at hlow
    simpa using hlow
  · have hup := localMetricEntropy_sparseVectorSet_inter_closedBall_le
      (n := 8) (s := 1) le_rfl (by omega) 1 1 (by norm_num : (0 : ℝ) ≤ 2)
    have heq : Real.exp 1 * (1 + 2 * (2 : ℝ)) * (8 : ℕ) / (1 : ℕ) = 40 * Real.exp 1 := by
      push_cast; ring
    rw [heq] at hup
    simpa using hup

end LowerBound

/-! ### 4. Cauchy–Schwarz Sparse Embedding and Large-Radius $\ell_1$ Lower Bound -/

section L1LargeRadius

private lemma sq_sum_le_card_mul_sum_sq_sparse {ι : Type*} (I : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ I, f i) ^ 2 ≤ (I.card : ℝ) * ∑ i ∈ I, f i ^ 2 := by
  have hnonneg : 0 ≤ ∑ i ∈ I, ∑ j ∈ I, (f i - f j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hexpand : ∑ i ∈ I, ∑ j ∈ I, (f i - f j) ^ 2 =
      2 * (I.card : ℝ) * (∑ i ∈ I, f i ^ 2) - 2 * (∑ i ∈ I, f i) ^ 2 := by
    have h1 : ∀ i ∈ I, ∑ j ∈ I, (f i - f j) ^ 2 =
        (I.card : ℝ) * f i ^ 2 - 2 * f i * (∑ j ∈ I, f j) + ∑ j ∈ I, f j ^ 2 := by
      intro i _
      calc ∑ j ∈ I, (f i - f j) ^ 2
          = ∑ j ∈ I, (f i ^ 2 - 2 * f i * f j + f j ^ 2) :=
            Finset.sum_congr rfl fun j _ ↦ by ring
        _ = (∑ _ ∈ I, f i ^ 2) - (∑ j ∈ I, 2 * f i * f j) + ∑ j ∈ I, f j ^ 2 := by
            rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
        _ = (I.card : ℝ) * f i ^ 2 - 2 * f i * (∑ j ∈ I, f j) + ∑ j ∈ I, f j ^ 2 := by
            simp only [Finset.sum_const, nsmul_eq_mul, mul_assoc, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    simp only [← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul]
    ring
  linarith

/-- By Cauchy–Schwarz on coordinates of support size at most `s`, whenever `0 ≤ R` and
`(s : ℝ) * r ^ 2 ≤ R ^ 2`, every `s`-sparse vector in `Metric.closedBall 0 r` lies in
`l1ClosedBall n R`. -/
theorem sparseVectorSet_inter_closedBall_subset_l1ClosedBall (n s : ℕ) {r R : ℝ}
    (hR : 0 ≤ R) (hsr : (s : ℝ) * r ^ 2 ≤ R ^ 2) :
    sparseVectorSet n s ∩ Metric.closedBall 0 r ⊆ l1ClosedBall n R := by
  rintro x ⟨hx_sp, hx_ball⟩
  rw [mem_closedBall_zero_iff] at hx_ball
  rw [mem_l1ClosedBall_iff]
  obtain ⟨I, hI_card, hI_zero⟩ := mem_sparseVectorSet_iff_exists_finset.mp hx_sp
  have hsum_eq : ∑ i : Fin n, ‖x i‖ = ∑ i ∈ I, ‖x i‖ := by
    refine (Finset.sum_subset (Finset.subset_univ I) fun i _ hi ↦ ?_).symm
    simp [hI_zero i hi]
  have hnorm_sq : ∑ i ∈ I, ‖x i‖ ^ 2 ≤ r ^ 2 := by
    calc ∑ i ∈ I, ‖x i‖ ^ 2
        ≤ ∑ i : Fin n, ‖x i‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ I) fun _ _ _ ↦ sq_nonneg _
      _ = ‖x‖ ^ 2 := by rw [PiLp.norm_sq_eq_of_L2]
      _ ≤ r ^ 2 := pow_le_pow_left₀ (norm_nonneg x) hx_ball 2
  have hsq : (∑ i : Fin n, ‖x i‖) ^ 2 ≤ R ^ 2 := by
    rw [hsum_eq]
    calc (∑ i ∈ I, ‖x i‖) ^ 2
        ≤ (I.card : ℝ) * ∑ i ∈ I, ‖x i‖ ^ 2 :=
          sq_sum_le_card_mul_sum_sq_sparse I fun i ↦ ‖x i‖
      _ ≤ (s : ℝ) * r ^ 2 :=
          mul_le_mul (by exact_mod_cast hI_card) hnorm_sq
            (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
      _ ≤ R ^ 2 := hsr
  exact le_of_sq_le_sq_nonneg hR hsq

/-- Large-radius lower bound on the local metric entropy of `l1ClosedBall n R` for `2 ≤ n`,
`0 < R`, `R / √n < r ≤ R`, and `1 < c`, matching Maurey's empirical upper bound up to universal
constants. -/
theorem le_localMetricEntropy_l1ClosedBall_of_div_sqrt_lt {n : ℕ} (hn : 2 ≤ n) {R r c : ℝ}
    (hR : 0 < R) (hr_gt : R / Real.sqrt n < r) (hr_le : r ≤ R) (hc : 1 < c) :
    (1 / 160 : ℝ) * (R ^ 2 / r ^ 2) * Real.log (Real.exp 1 * n * r ^ 2 / R ^ 2) ≤
      localMetricEntropy (l1ClosedBall n R) r c := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hr : 0 < r := (div_pos hR hsqrt_pos).trans hr_gt
  let q : ℝ := R ^ 2 / r ^ 2
  have hq_pos : 0 < q := by positivity
  have hq1 : 1 ≤ q := (one_le_div (sq_pos_of_pos hr)).mpr (pow_le_pow_left₀ hr.le hr_le 2)
  have hq_lt_n : q < (n : ℝ) := by
    have hR_lt : R < r * Real.sqrt n := (div_lt_iff₀ hsqrt_pos).mp hr_gt
    have hsq : R ^ 2 < (r * Real.sqrt n) ^ 2 := pow_lt_pow_left₀ hR_lt hR.le two_ne_zero
    rw [mul_pow, Real.sq_sqrt hn_pos.le] at hsq
    exact (div_lt_iff₀ (sq_pos_of_pos hr)).mpr (by linarith)
  have harg_eq : Real.exp 1 * (n : ℝ) * r ^ 2 / R ^ 2 = Real.exp 1 * (n : ℝ) / q := by
    dsimp only [q]
    field_simp [hR.ne', hr.ne']
  rw [harg_eq]
  have hexp_ge : (8 / 3 : ℝ) ≤ Real.exp 1 := exp_one_bounds_sparse.1
  have hexp_le : Real.exp 1 ≤ 3 := exp_one_bounds_sparse.2
  have harg_gt_one : 1 < Real.exp 1 * (n : ℝ) / q := by
    refine (one_lt_div hq_pos).mpr ?_
    have h83 : (n : ℝ) ≤ Real.exp 1 * (n : ℝ) := by
      have : 1 * (n : ℝ) ≤ (8 / 3 : ℝ) * (n : ℝ) := by linarith
      exact (one_mul (n : ℝ) ▸ this).trans (mul_le_mul_of_nonneg_right hexp_ge hn_pos.le)
    exact hq_lt_n.trans_le h83
  have hlog_pos : 0 ≤ Real.log (Real.exp 1 * (n : ℝ) / q) := Real.log_nonneg harg_gt_one.le
  by_cases hn8 : n < 8
  · have hbasis := log_two_mul_le_localMetricEntropy_l1ClosedBall (by omega : 1 ≤ n) hr hr_le hc
    have h2n : Real.exp 1 ≤ 2 * (n : ℝ) := by
      have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have hone_le_ent : 1 ≤ localMetricEntropy (l1ClosedBall n R) r c := by
      have h1 : (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      rw [h1]
      exact (Real.log_le_log (Real.exp_pos 1) h2n).trans hbasis
    have harg_le_exp4 : Real.exp 1 * (n : ℝ) / q ≤ Real.exp 4 := by
      have hn_le8 : (n : ℝ) ≤ 8 := by exact_mod_cast hn8.le
      have hdiv_le : Real.exp 1 * (n : ℝ) / q ≤ Real.exp 1 * (n : ℝ) :=
        div_le_self (by positivity) hq1
      have h24 : Real.exp 1 * (n : ℝ) ≤ 24 := by
        calc Real.exp 1 * (n : ℝ)
            ≤ 3 * 8 := mul_le_mul hexp_le hn_le8 hn_pos.le (by positivity)
          _ = 24 := by norm_num
      have hpow4 : (24 : ℝ) ≤ (Real.exp 1) ^ 4 := by
        calc (24 : ℝ)
            ≤ (8 / 3 : ℝ) ^ 4 := by norm_num
          _ ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ (by positivity) hexp_ge 4
      have hexp4_eq : (Real.exp 1) ^ 4 = Real.exp 4 := by
        rw [← Real.exp_nat_mul]; norm_num
      exact (hdiv_le.trans h24).trans (hpow4.trans_eq hexp4_eq)
    have hlog_le4 : Real.log (Real.exp 1 * (n : ℝ) / q) ≤ 4 := by
      simpa using Real.log_le_log (by positivity) harg_le_exp4
    have hq_le8 : q ≤ 8 := hq_lt_n.le.trans (by exact_mod_cast hn8.le)
    have hprod_le32 : q * Real.log (Real.exp 1 * (n : ℝ) / q) ≤ 32 := by
      calc q * Real.log (Real.exp 1 * (n : ℝ) / q)
          ≤ 8 * 4 := mul_le_mul hq_le8 hlog_le4 hlog_pos (by positivity)
        _ = 32 := by norm_num
    linarith
  · push Not at hn8
    let s : ℕ := min (n / 8) ⌊q⌋₊
    have hs1 : 1 ≤ s := le_min (by omega) (Nat.le_floor (by exact_mod_cast hq1))
    have hs_pos : (0 : ℝ) < s := by exact_mod_cast hs1
    have h8s : 8 * s ≤ n := by
      have : s ≤ n / 8 := min_le_left _ _
      omega
    have hs_le_q : (s : ℝ) ≤ q :=
      (Nat.cast_le.mpr (min_le_right _ _)).trans (Nat.floor_le hq_pos.le)
    have hsr : (s : ℝ) * r ^ 2 ≤ R ^ 2 := by
      calc (s : ℝ) * r ^ 2
          ≤ q * r ^ 2 := mul_le_mul_of_nonneg_right hs_le_q (sq_nonneg r)
        _ = R ^ 2 := div_mul_cancel₀ _ (sq_pos_of_pos hr).ne'
    have hsub : sparseVectorSet n s ∩ Metric.closedBall 0 r ⊆ l1ClosedBall n R :=
      sparseVectorSet_inter_closedBall_subset_l1ClosedBall n s hR.le hsr
    have hent : (1 / 10 : ℝ) * (s : ℝ) * Real.log (Real.exp 1 * n / s) ≤
        localMetricEntropy (l1ClosedBall n R) r c :=
      (le_localMetricEntropy_sparseVectorSet_inter_closedBall hs1 h8s hr le_rfl hc).trans
        (localMetricEntropy_mono_set hsub r c)
    have hq_le_16s : (1 / 16 : ℝ) * q ≤ (s : ℝ) := by
      rcases le_or_gt ⌊q⌋₊ (n / 8) with hfloor | hfloor
      · have hs_eq : s = ⌊q⌋₊ := min_eq_right hfloor
        have hlt_succ : q < (s : ℝ) + 1 := by
          rw [hs_eq]
          exact Nat.lt_floor_add_one q
        have hs_ge1 : (1 : ℝ) ≤ s := by exact_mod_cast hs1
        linarith
      · have hs_eq : s = n / 8 := min_eq_left hfloor.le
        have hn_le_16s : n ≤ 16 * s := by omega
        have hcast : (n : ℝ) ≤ 16 * (s : ℝ) := by exact_mod_cast hn_le_16s
        linarith
    have hlog_mono : Real.log (Real.exp 1 * (n : ℝ) / q) ≤
        Real.log (Real.exp 1 * (n : ℝ) / (s : ℝ)) := by
      refine Real.log_le_log (by positivity) ?_
      exact div_le_div_of_nonneg_left (by positivity) hs_pos hs_le_q
    calc (1 / 160 : ℝ) * q * Real.log (Real.exp 1 * (n : ℝ) / q)
        = (1 / 10 : ℝ) * ((1 / 16 : ℝ) * q) * Real.log (Real.exp 1 * (n : ℝ) / q) := by ring
      _ ≤ (1 / 10 : ℝ) * (s : ℝ) * Real.log (Real.exp 1 * (n : ℝ) / (s : ℝ)) := by
          refine mul_le_mul ?_ hlog_mono hlog_pos (by positivity)
          exact mul_le_mul_of_nonneg_left hq_le_16s (by positivity)
      _ ≤ localMetricEntropy (l1ClosedBall n R) r c := hent

/-- Two-sided local metric entropy bounds for `l1ClosedBall n R` in the large-radius regime
`2 ≤ n`, `0 < R`, `R / √n < r ≤ R`, and `1 < c`. -/
theorem localMetricEntropy_l1ClosedBall_bounds_of_div_sqrt_lt {n : ℕ} (hn : 2 ≤ n) {R r c : ℝ}
    (hR : 0 < R) (hr_gt : R / Real.sqrt n < r) (hr_le : r ≤ R) (hc : 1 < c) :
    (1 / 160 : ℝ) * (R ^ 2 / r ^ 2) * Real.log (Real.exp 1 * n * r ^ 2 / R ^ 2) ≤
        localMetricEntropy (l1ClosedBall n R) r c ∧
      localMetricEntropy (l1ClosedBall n R) r c ≤
        20 * c ^ 2 * (R ^ 2 / r ^ 2) * Real.log (Real.exp 1 * n * r ^ 2 / R ^ 2) :=
  ⟨le_localMetricEntropy_l1ClosedBall_of_div_sqrt_lt hn hR hr_gt hr_le hc,
    localMetricEntropy_l1ClosedBall_le_of_div_sqrt_lt n hR hr_gt hr_le hc⟩

-- Concrete two-sided local metric entropy check for `l1ClosedBall 9 2` in the nontrivial
-- large-radius regime `r = 1 ∈ (2 / √9, 2]` and `c = 2`.
example :
    (1 / 40 : ℝ) * Real.log ((9 / 4 : ℝ) * Real.exp 1) ≤
        localMetricEntropy (l1ClosedBall 9 2) 1 2 ∧
      localMetricEntropy (l1ClosedBall 9 2) 1 2 ≤
        320 * Real.log ((9 / 4 : ℝ) * Real.exp 1) := by
  have hr_gt : (2 : ℝ) / Real.sqrt (9 : ℕ) < 1 := by
    have hsqrt9 : Real.sqrt (9 : ℕ) = 3 := by
      have h9 : ((9 : ℕ) : ℝ) = (3 : ℝ) ^ 2 := by norm_num
      rw [h9, Real.sqrt_sq (by positivity)]
    rw [hsqrt9]
    norm_num
  obtain ⟨hlow, hup⟩ := localMetricEntropy_l1ClosedBall_bounds_of_div_sqrt_lt
    (n := 9) (R := 2) (r := 1) (c := 2)
    (by omega) (by norm_num) hr_gt (by norm_num) one_lt_two
  have harg : Real.exp 1 * (9 : ℕ) * (1 : ℝ) ^ 2 / (2 : ℝ) ^ 2 =
      (9 / 4 : ℝ) * Real.exp 1 := by
    push_cast; ring
  rw [harg] at hlow hup
  refine ⟨?_, ?_⟩
  · linarith
  · linarith

end L1LargeRadius

end PaperLib.ProbabilityTheory
