module

public import PaperLib.Combinatorics.SimpleGraph.BranchingNumber.Basic
public import PaperLib.Probability.ContactProcessPhaseTransition.RegularTree

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Branching Numbers of Canonical Trees and Realizability on $[1, \infty)$

This module computes exact branching numbers `SimpleGraph.IsTree.branchingNumber` for canonical
classes of locally finite rooted trees and proves that every real number $b \ge 1$ is realized:

1. **Spherically symmetric trees**: finiteness and vanishing branching number when some level has
   degree $0$, lower bounds from uniform splitting flows, upper bounds from level-cutset decay,
   Lyons' $\liminf$-formula $\mathrm{br}(T) = \liminf_{n \to \infty} (\prod_{i < n} d_i)^{1/n}$,
   and the exact $n$-th root limit formula.
2. **Homogeneous and periodic trees**: exact branching number $d$ for `SimpleGraph.homogeneousTree`,
   general periodic degree sequences, and exact formula $b^{1/p}$ for `SimpleGraph.periodicTree`.
3. **Regular trees**: child-count and level-cardinality formulas for arbitrary $d$-regular trees,
   exact branching number $d - 1$ for $d \ge 2$ (and $0$ for $d \le 1$), specialized to
   `SimpleGraph.regularTreeGraph`.
4. **Realizability of every $b \in [1, \infty)$**: an explicit Sturmian-type degree sequence
   `SimpleGraph.sturmianBranchingSeq` whose level sizes stay within a constant factor of $b^n$,
   yielding both a concrete spherically symmetric tree and an existential realizability theorem.
5. **Concrete witnesses**: binary tree ($2$), $6$-ary tree ($6$), `periodicTree 3 64` ($4$),
   `periodicTree 5 30` ($30^{1/5}$), and the $2$-regular and $3$-regular trees ($1$ and $2$).

## Main declarations

- Spherically symmetric trees: `SimpleGraph.finite_sphericallySymmetricVertex_of_exists_zero`,
  `SimpleGraph.branchingNumber_sphericallySymmetricTree_eq_zero_of_exists_zero`,
  `SimpleGraph.le_branchingNumber_sphericallySymmetricTree`,
  `SimpleGraph.branchingNumber_sphericallySymmetricTree_le_of_frequently_lt`,
  `SimpleGraph.branchingNumber_sphericallySymmetricTree_le_of_tendsto_zero`,
  `SimpleGraph.branchingNumber_sphericallySymmetricTree_le_of_le_mul_pow`,
  `SimpleGraph.branchingNumber_sphericallySymmetricTree_eq_of_bounds`,
  `SimpleGraph.branchingNumber_sphericallySymmetricTree_eq_liminf`,
  `SimpleGraph.branchingNumber_sphericallySymmetricTree_eq_of_tendsto`.
- Homogeneous and periodic trees: `SimpleGraph.branchingNumber_homogeneousTree`,
  `SimpleGraph.branchingNumber_sphericallySymmetricTree_of_periodic`,
  `SimpleGraph.branchingNumber_periodicTree`, `SimpleGraph.branchingNumber_periodicTree_zero`.
- Regular trees: `SimpleGraph.IsTree.card_childrenFinset_root_eq_degree`,
  `SimpleGraph.IsTree.card_childrenFinset_eq_degree_sub_one`,
  `SimpleGraph.IsTree.card_levelFinset_succ_of_isRegularOfDegree`,
  `SimpleGraph.IsTree.branchingNumber_eq_zero_of_isRegularOfDegree_le_one`,
  `SimpleGraph.IsTree.branchingNumber_eq_of_isRegularOfDegree`,
  `SimpleGraph.branchingNumber_regularTreeGraph_of_le_one`,
  `SimpleGraph.branchingNumber_regularTreeGraph`.
- Realizability on $[1, \infty)$: `SimpleGraph.sturmianLevelSize`,
  `SimpleGraph.sturmianLevelSize_def`, `SimpleGraph.sturmianBranchingSeq`,
  `SimpleGraph.sturmianBranchingSeq_def`, `SimpleGraph.one_le_sturmianBranchingSeq`,
  `SimpleGraph.prod_range_sturmianBranchingSeq`, `SimpleGraph.sturmianLevelSize_bounds`,
  `SimpleGraph.branchingNumber_sphericallySymmetricTree_sturmianBranchingSeq`,
  `SimpleGraph.exists_tree_branchingNumber_eq`.
- Concrete witnesses: `SimpleGraph.branchingNumber_homogeneousTree_two`,
  `SimpleGraph.branchingNumber_homogeneousTree_six`,
  `SimpleGraph.branchingNumber_periodicTree_three_64`,
  `SimpleGraph.branchingNumber_periodicTree_five_30`,
  `SimpleGraph.branchingNumber_regularTreeGraph_two`,
  `SimpleGraph.branchingNumber_regularTreeGraph_three`.
-/

@[expose] public section

open scoped ENNReal Topology

namespace SimpleGraph

/-! ### Branching Number of Spherically Symmetric Trees -/

section SphericallySymmetric

/-- If `deg n = 0` for some level `n`, then `SphericallySymmetricVertex deg` is finite. -/
theorem finite_sphericallySymmetricVertex_of_exists_zero {deg : ℕ → ℕ}
    (h : ∃ n : ℕ, deg n = 0) : Finite (SphericallySymmetricVertex deg) := by
  obtain ⟨n, hn⟩ := h
  refine Set.finite_univ_iff.mp
    (((isTree_sphericallySymmetricTree deg).ballFinset (.root deg) n).finite_toSet.subset
      fun v _ ↦ ?_)
  rw [Finset.mem_coe, IsTree.mem_ballFinset_iff, vertexLength_def,
    dist_root_sphericallySymmetricTree]
  by_contra hgt; have hlt := v.2 n (by omega); omega

/-- If some level has degree `0`, the spherically symmetric tree has branching number `0`. -/
theorem branchingNumber_sphericallySymmetricTree_eq_zero_of_exists_zero {deg : ℕ → ℕ}
    (h : ∃ n : ℕ, deg n = 0) (o : SphericallySymmetricVertex deg) :
    (isTree_sphericallySymmetricTree deg).branchingNumber o = 0 := by
  have : Finite (SphericallySymmetricVertex deg) :=
    finite_sphericallySymmetricVertex_of_exists_zero h
  exact (isTree_sphericallySymmetricTree deg).branchingNumber_eq_zero_of_finite o

private lemma prod_deg_pos {deg : ℕ → ℕ} (hdeg : ∀ n : ℕ, 0 < deg n) (n : ℕ) :
    (0 : ℝ) < ∏ i ∈ Finset.range n, (deg i : ℝ) :=
  Finset.prod_pos fun i _ ↦ Nat.cast_pos.mpr (hdeg i)

private lemma one_le_prod_deg {deg : ℕ → ℕ} (hdeg : ∀ n : ℕ, 0 < deg n) (n : ℕ) :
    (1 : ℝ) ≤ ∏ i ∈ Finset.range n, (deg i : ℝ) := by
  rw [← Nat.cast_prod]; exact_mod_cast Nat.succ_le_of_lt (Finset.prod_pos fun i _ ↦ hdeg i)

private lemma isLambdaFlow_sphericallySymmetricTree_uniform {deg : ℕ → ℕ}
    (hdeg : ∀ n : ℕ, 0 < deg n) {lam c : ℝ} (hlam : 0 < lam) (hc : 0 < c)
    (hbound : ∀ n : ℕ, c * lam ^ n ≤ ∏ i ∈ Finset.range n, (deg i : ℝ)) :
    (isTree_sphericallySymmetricTree deg).IsLambdaFlow (.root deg) lam
      (fun v ↦ c / ∏ i ∈ Finset.range v.1.length, (deg i : ℝ)) := fun v ↦ by
  have hprod_pos := prod_deg_pos hdeg v.1.length
  refine ⟨div_nonneg hc.le hprod_pos.le, ?_, ?_⟩
  · have hterm : ∀ w ∈ (isTree_sphericallySymmetricTree deg).childrenFinset (.root deg) v,
        c / ∏ i ∈ Finset.range w.1.length, (deg i : ℝ) =
          (c / ∏ i ∈ Finset.range v.1.length, (deg i : ℝ)) / (deg v.1.length : ℝ) := fun w hw ↦ by
      have hchild := (isTree_sphericallySymmetricTree deg).mem_childrenFinset_iff.mp hw
      have hlen : w.1.length = v.1.length + 1 := by
        simpa [dist_root_sphericallySymmetricTree] using
          ((isTree_sphericallySymmetricTree deg).isChild_iff_adj_and_dist_eq.mp hchild).2
      rw [hlen, Finset.prod_range_succ, div_div]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const,
      card_childrenFinset_sphericallySymmetricTree, nsmul_eq_mul]
    exact (mul_div_cancel₀ _ (Nat.cast_pos.mpr (hdeg v.1.length)).ne').symm
  · rw [dist_root_sphericallySymmetricTree, inv_pow, div_le_iff₀ hprod_pos, inv_mul_eq_div,
      le_div_iff₀ (pow_pos hlam _)]
    exact hbound v.1.length

/-- Lower bound on the branching number of `sphericallySymmetricTree deg`: if `0 < lam` and
`c * lam ^ n ≤ ∏ i < n, deg i` for some `c > 0` and all `n`, then `lam ≤ branchingNumber`. -/
theorem le_branchingNumber_sphericallySymmetricTree {deg : ℕ → ℕ}
    (hdeg : ∀ n : ℕ, 0 < deg n) {lam : ℝ} (hlam : 0 < lam)
    (hbound : ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, c * lam ^ n ≤ ∏ i ∈ Finset.range n, (deg i : ℝ))
    (o : SphericallySymmetricVertex deg) :
    ENNReal.ofReal lam ≤ (isTree_sphericallySymmetricTree deg).branchingNumber o := by
  rw [(isTree_sphericallySymmetricTree deg).branchingNumber_eq_of_root o (.root deg)]
  have : Infinite (SphericallySymmetricVertex deg) :=
    infinite_sphericallySymmetricVertex_of_pos hdeg
  by_cases h1 : 1 ≤ lam
  · obtain ⟨c, hc, hcb⟩ := hbound
    rw [IsTree.branchingNumber_def]
    refine le_iSup_of_le lam (le_iSup_of_le h1 (le_iSup_of_le ?_ le_rfl))
    exact ⟨fun v ↦ c / ∏ i ∈ Finset.range v.1.length, (deg i : ℝ),
      isLambdaFlow_sphericallySymmetricTree_uniform hdeg hlam hc hcb, by simpa using hc⟩
  · have hle1 : ENNReal.ofReal lam ≤ 1 := by
      simpa using ENNReal.ofReal_le_ofReal (le_of_not_ge h1)
    exact hle1.trans ((isTree_sphericallySymmetricTree deg).one_le_branchingNumber (.root deg))

private lemma sum_levelFinset_sphericallySymmetricTree (deg : ℕ → ℕ) (lam : ℝ) (n : ℕ) :
    ∑ v ∈ (isTree_sphericallySymmetricTree deg).levelFinset (.root deg) n,
      lam⁻¹ ^ (sphericallySymmetricTree deg).dist (.root deg) v =
      (∏ i ∈ Finset.range n, (deg i : ℝ)) / lam ^ n := by
  have hterm : ∀ v ∈ (isTree_sphericallySymmetricTree deg).levelFinset (.root deg) n,
      lam⁻¹ ^ (sphericallySymmetricTree deg).dist (.root deg) v = lam⁻¹ ^ n := fun v hv ↦ by
    rw [(isTree_sphericallySymmetricTree deg).mem_levelFinset_iff.mp hv]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_levelFinset_sphericallySymmetricTree,
    nsmul_eq_mul, Nat.cast_prod, inv_pow, div_eq_mul_inv]

/-- Upper bound on the branching number of `sphericallySymmetricTree deg` from arbitrarily small
normalized level sizes `(∏ i < n, deg i) / lam ^ n`. -/
theorem branchingNumber_sphericallySymmetricTree_le_of_frequently_lt {deg : ℕ → ℕ} {lam : ℝ}
    (hlam : 0 < lam)
    (hsmall : ∀ ε : ℝ, 0 < ε → ∃ n : ℕ, (∏ i ∈ Finset.range n, (deg i : ℝ)) / lam ^ n < ε)
    (o : SphericallySymmetricVertex deg) :
    (isTree_sphericallySymmetricTree deg).branchingNumber o ≤ ENNReal.ofReal lam := by
  rw [(isTree_sphericallySymmetricTree deg).branchingNumber_eq_of_root o (.root deg),
    IsTree.branchingNumber_def]
  refine iSup_le fun β ↦ iSup_le fun _ ↦ iSup_le fun ⟨f, hf, hpos⟩ ↦ ENNReal.ofReal_le_ofReal ?_
  by_contra hgt; push Not at hgt
  obtain ⟨n, hn⟩ := hsmall (f (.root deg)) hpos
  have hcut := hf.root_le_sum_cutset
    ((isTree_sphericallySymmetricTree deg).isMinimalCutset_levelFinset (.root deg) n)
  rw [sum_levelFinset_sphericallySymmetricTree] at hcut
  have hdiv : (∏ i ∈ Finset.range n, (deg i : ℝ)) / β ^ n ≤
      (∏ i ∈ Finset.range n, (deg i : ℝ)) / lam ^ n :=
    div_le_div_of_nonneg_left (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _)
      (pow_pos hlam n) (pow_le_pow_left₀ hlam.le hgt.le n)
  linarith

/-- Upper bound on the branching number of `sphericallySymmetricTree deg` when
`(∏ i < n, deg i) / lam ^ n → 0`. -/
theorem branchingNumber_sphericallySymmetricTree_le_of_tendsto_zero {deg : ℕ → ℕ} {lam : ℝ}
    (hlam : 0 < lam)
    (htend : Filter.Tendsto (fun n : ℕ ↦ (∏ i ∈ Finset.range n, (deg i : ℝ)) / lam ^ n)
      Filter.atTop (𝓝 0))
    (o : SphericallySymmetricVertex deg) :
    (isTree_sphericallySymmetricTree deg).branchingNumber o ≤ ENNReal.ofReal lam := by
  refine branchingNumber_sphericallySymmetricTree_le_of_frequently_lt hlam (fun ε hε ↦ ?_) o
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (htend.eventually (gt_mem_nhds hε))
  exact ⟨N, hN N le_rfl⟩

/-- Upper bound on the branching number of `sphericallySymmetricTree deg` from a geometric upper
bound `∏ i < n, deg i ≤ C * lam ^ n`. -/
theorem branchingNumber_sphericallySymmetricTree_le_of_le_mul_pow {deg : ℕ → ℕ} {lam : ℝ}
    (hlam : 0 < lam)
    (hbound : ∃ C : ℝ, ∀ n : ℕ, (∏ i ∈ Finset.range n, (deg i : ℝ)) ≤ C * lam ^ n)
    (o : SphericallySymmetricVertex deg) :
    (isTree_sphericallySymmetricTree deg).branchingNumber o ≤ ENNReal.ofReal lam := by
  obtain ⟨C, hC⟩ := hbound
  rw [(isTree_sphericallySymmetricTree deg).branchingNumber_eq_of_root o (.root deg),
    IsTree.branchingNumber_def]
  refine iSup_le fun β ↦ iSup_le fun _ ↦ iSup_le fun ⟨f, hf, hpos⟩ ↦ ENNReal.ofReal_le_ofReal ?_
  by_contra hgt; push Not at hgt
  have hβ_pos : 0 < β := hlam.trans hgt
  have htend : Filter.Tendsto (fun n : ℕ ↦ C * (lam / β) ^ n) Filter.atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hlam.le hβ_pos.le)
      ((div_lt_one hβ_pos).mpr hgt)).const_mul C
  have hle : ∀ n : ℕ, f (.root deg) ≤ C * (lam / β) ^ n := fun n ↦ by
    have hcut := hf.root_le_sum_cutset
      ((isTree_sphericallySymmetricTree deg).isMinimalCutset_levelFinset (.root deg) n)
    rw [sum_levelFinset_sphericallySymmetricTree] at hcut
    refine hcut.trans ?_; rw [div_pow, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (hC n) (pow_pos hβ_pos n).le
  linarith [ge_of_tendsto' htend hle]

/-- Exact branching number of `sphericallySymmetricTree deg` when the level sizes `∏ i < n, deg i`
are sandwiched between constant positive multiples of `b ^ n`. -/
theorem branchingNumber_sphericallySymmetricTree_eq_of_bounds {deg : ℕ → ℕ}
    (hdeg : ∀ n : ℕ, 0 < deg n) {b : ℝ} (hb : 0 < b)
    (hlo : ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, c * b ^ n ≤ ∏ i ∈ Finset.range n, (deg i : ℝ))
    (hhi : ∃ C : ℝ, ∀ n : ℕ, (∏ i ∈ Finset.range n, (deg i : ℝ)) ≤ C * b ^ n)
    (o : SphericallySymmetricVertex deg) :
    (isTree_sphericallySymmetricTree deg).branchingNumber o = ENNReal.ofReal b :=
  le_antisymm (branchingNumber_sphericallySymmetricTree_le_of_le_mul_pow hb hhi o)
    (le_branchingNumber_sphericallySymmetricTree hdeg hb hlo o)

private lemma exists_ofReal_between {a b : ℝ≥0∞} (hab : a < b) :
    ∃ x : ℝ, 0 < x ∧ a < ENNReal.ofReal x ∧ ENNReal.ofReal x < b := by
  have ha_ne : a ≠ ⊤ := ne_top_of_lt hab
  have ha_nonneg : 0 ≤ a.toReal := ENNReal.toReal_nonneg
  by_cases hb_top : b = ⊤
  · refine ⟨a.toReal + 1, by linarith, ?_, hb_top ▸ ENNReal.ofReal_lt_top⟩
    calc a = ENNReal.ofReal a.toReal := (ENNReal.ofReal_toReal ha_ne).symm
      _ < ENNReal.ofReal (a.toReal + 1) :=
          (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
  · have htoReal : a.toReal < b.toReal := (ENNReal.toReal_lt_toReal ha_ne hb_top).mpr hab
    refine ⟨(a.toReal + b.toReal) / 2, by linarith, ?_, ?_⟩
    · calc a = ENNReal.ofReal a.toReal := (ENNReal.ofReal_toReal ha_ne).symm
        _ < ENNReal.ofReal ((a.toReal + b.toReal) / 2) :=
            (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
    · calc ENNReal.ofReal ((a.toReal + b.toReal) / 2)
        _ < ENNReal.ofReal b.toReal :=
            (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
        _ = b := ENNReal.ofReal_toReal hb_top

private lemma exists_pos_mul_pow_le_of_eventually_rpow_le {deg : ℕ → ℕ}
    (hdeg : ∀ n : ℕ, 0 < deg n) {lam : ℝ} (hlam : 0 < lam)
    (hev : ∀ᶠ n : ℕ in Filter.atTop,
      lam ≤ (∏ i ∈ Finset.range n, (deg i : ℝ)) ^ ((n : ℝ)⁻¹)) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, c * lam ^ n ≤ ∏ i ∈ Finset.range n, (deg i : ℝ) := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
  let S : Finset ℝ := insert 1 ((Finset.range N).image fun n ↦
    (∏ i ∈ Finset.range n, (deg i : ℝ)) / lam ^ n)
  let c : ℝ := S.min' (Finset.insert_nonempty _ _)
  have hc_pos : 0 < c := by
    rw [Finset.lt_min'_iff]
    rintro x hx; rcases Finset.mem_insert.mp hx with rfl | hx_img
    · exact zero_lt_one
    · obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp hx_img
      exact div_pos (prod_deg_pos hdeg n) (pow_pos hlam n)
  have hc_le_one : c ≤ 1 := Finset.min'_le S 1 (Finset.mem_insert_self _ _)
  refine ⟨c, hc_pos, fun n ↦ ?_⟩
  by_cases hn : n < N
  · exact (le_div_iff₀ (pow_pos hlam n)).mp (Finset.min'_le S _
      (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr hn, rfl⟩)))
  · have hpow_le : lam ^ n ≤ ∏ i ∈ Finset.range n, (deg i : ℝ) := by
      by_cases hn0 : n = 0
      · subst hn0; simp
      · have hstep := Real.rpow_le_rpow hlam.le (hN n (le_of_not_gt hn)) (Nat.cast_nonneg n)
        rwa [← Real.rpow_mul (prod_deg_pos hdeg n).le, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn0),
          Real.rpow_one, Real.rpow_natCast] at hstep
    calc c * lam ^ n ≤ 1 * lam ^ n := mul_le_mul_of_nonneg_right hc_le_one (pow_nonneg hlam.le n)
      _ = lam ^ n := one_mul _
      _ ≤ ∏ i ∈ Finset.range n, (deg i : ℝ) := hpow_le

/-- **Lyons' $\liminf$ formula for spherically symmetric trees**: when every level has positive
branching degree, the branching number of `sphericallySymmetricTree deg` equals
$\liminf_{n \to \infty} (\prod_{i < n} \mathrm{deg}\,i)^{1/n}$ in `ℝ≥0∞`. -/
theorem branchingNumber_sphericallySymmetricTree_eq_liminf {deg : ℕ → ℕ}
    (hdeg : ∀ n : ℕ, 0 < deg n) (o : SphericallySymmetricVertex deg) :
    (isTree_sphericallySymmetricTree deg).branchingNumber o =
      Filter.liminf (fun n : ℕ ↦
        ENNReal.ofReal ((∏ i ∈ Finset.range n, (deg i : ℝ)) ^ ((n : ℝ)⁻¹))) Filter.atTop := by
  let u : ℕ → ℝ≥0∞ := fun n ↦
    ENNReal.ofReal ((∏ i ∈ Finset.range n, (deg i : ℝ)) ^ ((n : ℝ)⁻¹))
  let L : ℝ≥0∞ := Filter.liminf u Filter.atTop
  let br : ℝ≥0∞ := (isTree_sphericallySymmetricTree deg).branchingNumber o
  change br = L
  refine le_antisymm ?_ ?_
  · by_contra hlt; push Not at hlt
    obtain ⟨μ, hμ_pos, hLμ, hμbr⟩ := exists_ofReal_between hlt
    obtain ⟨β, hβ_pos, hμβ_of, hβbr⟩ := exists_ofReal_between hμbr
    have hμβ : μ < β := (ENNReal.ofReal_lt_ofReal_iff hβ_pos).mp hμβ_of
    have hfreq : ∃ᶠ n : ℕ in Filter.atTop, u n < ENNReal.ofReal μ :=
      Filter.frequently_lt_of_liminf_lt (f := Filter.atTop) (u := u) (b := ENNReal.ofReal μ)
        (by isBoundedDefault) hLμ
    have hbr_le : br ≤ ENNReal.ofReal β := by
      refine branchingNumber_sphericallySymmetricTree_le_of_frequently_lt hβ_pos (fun ε hε ↦ ?_) o
      have hev : ∀ᶠ n : ℕ in Filter.atTop, (μ / β) ^ n < ε :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hμ_pos.le hβ_pos.le)
          ((div_lt_one hβ_pos).mpr hμβ)).eventually (gt_mem_nhds hε)
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
      obtain ⟨n, hn_ge, hn_lt⟩ := Filter.frequently_atTop.mp hfreq (max N 1)
      have hn_pos : 0 < n := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right N 1) hn_ge)
      have hrpow_lt : (∏ i ∈ Finset.range n, (deg i : ℝ)) ^ ((n : ℝ)⁻¹) < μ :=
        (ENNReal.ofReal_lt_ofReal_iff hμ_pos).mp hn_lt
      have hprod_le : ∏ i ∈ Finset.range n, (deg i : ℝ) ≤ μ ^ n := by
        have hstep := Real.rpow_le_rpow
          (Real.rpow_nonneg (prod_deg_pos hdeg n).le _) hrpow_lt.le (Nat.cast_nonneg n)
        rwa [← Real.rpow_mul (prod_deg_pos hdeg n).le,
          inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn_pos.ne'), Real.rpow_one,
          Real.rpow_natCast] at hstep
      refine ⟨n, lt_of_le_of_lt ?_ (hN n (le_trans (le_max_left N 1) hn_ge))⟩
      rw [div_pow]; exact div_le_div_of_nonneg_right hprod_le (pow_pos hβ_pos n).le
    exact not_lt_of_ge hbr_le hβbr
  · by_contra hlt; push Not at hlt
    obtain ⟨lam, hlam_pos, hbr_lam, hlam_L⟩ := exists_ofReal_between hlt
    have hev : ∀ᶠ n : ℕ in Filter.atTop, ENNReal.ofReal lam < u n :=
      Filter.eventually_lt_of_lt_liminf hlam_L (by isBoundedDefault)
    have hev_real : ∀ᶠ n : ℕ in Filter.atTop,
        lam ≤ (∏ i ∈ Finset.range n, (deg i : ℝ)) ^ ((n : ℝ)⁻¹) :=
      hev.mono fun n hn ↦ ((ENNReal.ofReal_lt_ofReal_iff
        (Real.rpow_pos_of_pos (prod_deg_pos hdeg n) _)).mp hn).le
    exact not_lt_of_ge (le_branchingNumber_sphericallySymmetricTree hdeg hlam_pos
      (exists_pos_mul_pow_le_of_eventually_rpow_le hdeg hlam_pos hev_real) o) hbr_lam

/-- Exact branching number of `sphericallySymmetricTree deg` when the $n$-th roots
`(∏ i < n, deg i) ^ (1 / n)` converge to `b`. -/
theorem branchingNumber_sphericallySymmetricTree_eq_of_tendsto {deg : ℕ → ℕ}
    (hdeg : ∀ n : ℕ, 0 < deg n) {b : ℝ}
    (htend : Filter.Tendsto (fun n : ℕ ↦ (∏ i ∈ Finset.range n, (deg i : ℝ)) ^ ((n : ℝ)⁻¹))
      Filter.atTop (𝓝 b))
    (o : SphericallySymmetricVertex deg) :
    (isTree_sphericallySymmetricTree deg).branchingNumber o = ENNReal.ofReal b := by
  rw [branchingNumber_sphericallySymmetricTree_eq_liminf hdeg o]
  exact (ENNReal.continuous_ofReal.continuousAt.tendsto.comp htend).liminf_eq

end SphericallySymmetric

/-! ### Homogeneous and Periodic Trees -/

section HomogeneousAndPeriodic

/-- The homogeneous `d`-ary rooted tree has exact branching number `d` in `ℝ≥0∞` (including
`0` for the finite tree `d = 0`). -/
theorem branchingNumber_homogeneousTree (d : ℕ) (o : SphericallySymmetricVertex fun _ ↦ d) :
    (isTree_homogeneousTree d).branchingNumber o = (d : ℝ≥0∞) := by
  cases d with
  | zero =>
    rw [Nat.cast_zero]
    exact branchingNumber_sphericallySymmetricTree_eq_zero_of_exists_zero ⟨0, rfl⟩ o
  | succ k =>
    have heq := branchingNumber_sphericallySymmetricTree_eq_of_bounds
      (deg := fun _ ↦ k + 1) (fun _ ↦ Nat.succ_pos k) (Nat.cast_pos.mpr (Nat.succ_pos k))
      ⟨1, zero_lt_one, fun n ↦ by simp⟩ ⟨1, fun n ↦ by simp⟩ o
    rwa [ENNReal.ofReal_natCast] at heq

private lemma prod_range_periodic {deg : ℕ → ℕ} {p : ℕ}
    (hper : ∀ n : ℕ, deg (n + p) = deg n) (n : ℕ) :
    ∏ i ∈ Finset.range n, (deg i : ℝ) =
      (∏ i ∈ Finset.range p, (deg i : ℝ)) ^ (n / p) *
        ∏ i ∈ Finset.range (n % p), (deg i : ℝ) := by
  have hmod : ∀ m i : ℕ, deg (p * m + i) = deg i := fun m i ↦ by
    induction m with
    | zero => simp
    | succ m ihm => rw [mul_add, mul_one, add_right_comm, hper, ihm]
  have hshift : ∀ q : ℕ, ∏ i ∈ Finset.range (p * q), (deg i : ℝ) =
      (∏ i ∈ Finset.range p, (deg i : ℝ)) ^ q := fun q ↦ by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [mul_add, mul_one, Finset.prod_range_add, ih, pow_succ]
      exact congrArg _ (Finset.prod_congr rfl fun i _ ↦ by rw [hmod q i])
  conv_lhs => rw [← Nat.div_add_mod n p, Finset.prod_range_add]
  rw [hshift (n / p)]
  exact congrArg _ (Finset.prod_congr rfl fun i _ ↦ by rw [hmod (n / p) i])

/-- Exact branching number of any spherically symmetric tree with a `p`-periodic positive degree
sequence: `branchingNumber = (∏ i < p, deg i) ^ (1 / p)`. -/
theorem branchingNumber_sphericallySymmetricTree_of_periodic {deg : ℕ → ℕ}
    (hdeg : ∀ n : ℕ, 0 < deg n) {p : ℕ} (hp : 0 < p) (hper : ∀ n : ℕ, deg (n + p) = deg n)
    (o : SphericallySymmetricVertex deg) :
    (isTree_sphericallySymmetricTree deg).branchingNumber o =
      ENNReal.ofReal ((∏ i ∈ Finset.range p, (deg i : ℝ)) ^ ((p : ℝ)⁻¹)) := by
  let P : ℝ := ∏ i ∈ Finset.range p, (deg i : ℝ)
  have hP_ge1 : 1 ≤ P := one_le_prod_deg hdeg p
  have hP_pos : 0 < P := lt_of_lt_of_le zero_lt_one hP_ge1
  let b : ℝ := P ^ ((p : ℝ)⁻¹)
  have hb_ge1 : 1 ≤ b := Real.one_le_rpow hP_ge1 (inv_nonneg.mpr (Nat.cast_nonneg p))
  have hb_pos : 0 < b := lt_of_lt_of_le zero_lt_one hb_ge1
  have hbp : b ^ p = P := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hP_pos.le,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hp.ne'), Real.rpow_one]
  have hrem_le : ∀ r : ℕ, r < p → ∏ i ∈ Finset.range r, (deg i : ℝ) ≤ P := fun r hr ↦ by
    have hsplit : P = (∏ i ∈ Finset.range r, (deg i : ℝ)) *
        ∏ i ∈ Finset.range (p - r), (deg (r + i) : ℝ) := by
      dsimp only [P]; conv_lhs => rw [← Nat.add_sub_of_le hr.le, Finset.prod_range_add]
    have htail : 1 ≤ ∏ i ∈ Finset.range (p - r), (deg (r + i) : ℝ) := by
      rw [← Nat.cast_prod]
      exact_mod_cast Nat.succ_le_of_lt (Finset.prod_pos fun i _ ↦ hdeg (r + i))
    calc ∏ i ∈ Finset.range r, (deg i : ℝ)
      _ = (∏ i ∈ Finset.range r, (deg i : ℝ)) * 1 := (mul_one _).symm
      _ ≤ (∏ i ∈ Finset.range r, (deg i : ℝ)) *
            ∏ i ∈ Finset.range (p - r), (deg (r + i) : ℝ) :=
          mul_le_mul_of_nonneg_left htail (prod_deg_pos hdeg r).le
      _ = P := hsplit.symm
  have hb_pow_decomp : ∀ n : ℕ, b ^ n = P ^ (n / p) * b ^ (n % p) := fun n ↦ by
    conv_lhs => rw [← Nat.div_add_mod n p, pow_add, pow_mul, hbp]
  refine branchingNumber_sphericallySymmetricTree_eq_of_bounds hdeg hb_pos ?_ ?_ o
  · refine ⟨P⁻¹, inv_pos.mpr hP_pos, fun n ↦ ?_⟩
    rw [prod_range_periodic hper n, hb_pow_decomp n]
    have hbr_le : b ^ (n % p) ≤ P :=
      (pow_le_pow_right₀ hb_ge1 (Nat.mod_lt n hp).le).trans_eq hbp
    calc P⁻¹ * (P ^ (n / p) * b ^ (n % p))
      _ = P ^ (n / p) * (P⁻¹ * b ^ (n % p)) := by ring
      _ ≤ P ^ (n / p) * (P⁻¹ * P) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbr_le (inv_nonneg.mpr hP_pos.le))
            (pow_nonneg hP_pos.le _)
      _ = P ^ (n / p) * 1 := by rw [inv_mul_cancel₀ hP_pos.ne']
      _ ≤ P ^ (n / p) * ∏ i ∈ Finset.range (n % p), (deg i : ℝ) :=
          mul_le_mul_of_nonneg_left (one_le_prod_deg hdeg (n % p)) (pow_nonneg hP_pos.le _)
  · refine ⟨P, fun n ↦ ?_⟩
    rw [prod_range_periodic hper n, hb_pow_decomp n]
    calc P ^ (n / p) * ∏ i ∈ Finset.range (n % p), (deg i : ℝ)
      _ ≤ P ^ (n / p) * P :=
          mul_le_mul_of_nonneg_left (hrem_le (n % p) (Nat.mod_lt n hp)) (pow_nonneg hP_pos.le _)
      _ = P * (P ^ (n / p) * 1) := by ring
      _ ≤ P * (P ^ (n / p) * b ^ (n % p)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (one_le_pow₀ hb_ge1) (pow_nonneg hP_pos.le _)) hP_pos.le

/-- Exact branching number of `SimpleGraph.periodicTree p b` for positive period `p` and branching
factor `b`: `branchingNumber = b ^ (1 / p)`. -/
theorem branchingNumber_periodicTree {p b : ℕ} (hp : 0 < p) (hb : 0 < b)
    (o : SphericallySymmetricVertex fun n ↦ if n % p = 0 then b else 1) :
    (isTree_periodicTree p b).branchingNumber o = ENNReal.ofReal ((b : ℝ) ^ ((p : ℝ)⁻¹)) := by
  let deg : ℕ → ℕ := fun n ↦ if n % p = 0 then b else 1
  have hdeg : ∀ n : ℕ, 0 < deg n := fun n ↦ by dsimp only [deg]; split_ifs <;> omega
  have hper : ∀ n : ℕ, deg (n + p) = deg n := fun n ↦ by simp [deg, Nat.add_mod_right]
  have hprod : ∏ i ∈ Finset.range p, (deg i : ℝ) = (b : ℝ) := by
    rw [Finset.prod_eq_single 0]
    · simp [deg]
    · intro i hi hne
      have hmod : i % p ≠ 0 := by rw [Nat.mod_eq_of_lt (Finset.mem_range.mp hi)]; exact hne
      simp [deg, hmod]
    · intro h; exact (h (Finset.mem_range.mpr hp)).elim
  simpa [periodicTree_def, hprod] using
    branchingNumber_sphericallySymmetricTree_of_periodic hdeg hp hper o

/-- The degenerate periodic tree `periodicTree p 0` is finite and has branching number `0`. -/
theorem branchingNumber_periodicTree_zero (p : ℕ)
    (o : SphericallySymmetricVertex fun n ↦ if n % p = 0 then 0 else 1) :
    (isTree_periodicTree p 0).branchingNumber o = 0 := by
  simpa [periodicTree_def] using
    branchingNumber_sphericallySymmetricTree_eq_zero_of_exists_zero
      (deg := fun n ↦ if n % p = 0 then 0 else 1) ⟨0, by simp⟩ o

end HomogeneousAndPeriodic

/-! ### Branching Number of Regular Trees -/

section RegularTrees

variable {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]

/-- At the root `o` of a locally finite tree, the child count equals `G.degree o`. -/
theorem IsTree.card_childrenFinset_root_eq_degree (hG : G.IsTree) (o : V) :
    (hG.childrenFinset o o).card = G.degree o := by
  rw [← G.card_neighborFinset_eq_degree]
  congr 1
  ext w
  rw [hG.mem_childrenFinset_iff, mem_neighborFinset, hG.isChild_iff_adj_and_dist_eq]
  refine ⟨fun h ↦ h.1, fun hadj ↦ ⟨hadj, ?_⟩⟩
  rw [dist_self, zero_add, dist_eq_one_iff_adj.mpr hadj]

/-- At any non-root vertex `v ≠ o` of a locally finite tree, the child count equals
`G.degree v - 1`. -/
theorem IsTree.card_childrenFinset_eq_degree_sub_one (hG : G.IsTree) {o v : V} (hv : v ≠ o) :
    (hG.childrenFinset o v).card = G.degree v - 1 := by
  classical
  have hnotmem : hG.treeParent o v ∉ hG.childrenFinset o v := by
    rw [hG.mem_childrenFinset_iff]
    intro hchild
    have h1 := (hG.isChild_iff_adj_and_dist_eq.mp hchild).2
    have h2 := hG.vertexLength_treeParent_add_one hv
    rw [vertexLength_def, vertexLength_def] at h2
    omega
  have hneigh : G.neighborFinset v = insert (hG.treeParent o v) (hG.childrenFinset o v) := by
    ext w
    rw [mem_neighborFinset, Finset.mem_insert, hG.mem_childrenFinset_iff]
    constructor
    · intro hadj
      rcases (hG.adj_iff_isChild_or_isChild (o := o)).mp hadj with hvw | hwv
      · exact Or.inr hvw
      · exact Or.inl (hwv.unique_parent (hG.isChild_treeParent hv))
    · rintro (rfl | hvw)
      · exact (hG.isChild_treeParent hv).adj.symm
      · exact hvw.adj
  have hcard : G.degree v = (hG.childrenFinset o v).card + 1 := by
    rw [← G.card_neighborFinset_eq_degree, hneigh, Finset.card_insert_of_notMem hnotmem]
  omega

/-- In a `d`-regular tree, level `n + 1` has exact cardinality `d * (d - 1) ^ n`. -/
theorem IsTree.card_levelFinset_succ_of_isRegularOfDegree (hG : G.IsTree) {d : ℕ}
    (hreg : G.IsRegularOfDegree d) (o : V) (n : ℕ) :
    (hG.levelFinset o (n + 1)).card = d * (d - 1) ^ n := by
  induction n with
  | zero =>
    rw [hG.card_levelFinset_succ, hG.levelFinset_zero, Finset.sum_singleton,
      hG.card_childrenFinset_root_eq_degree, hreg o, pow_zero, mul_one]
  | succ n ih =>
    rw [hG.card_levelFinset_succ, pow_succ, ← mul_assoc, ← ih]
    calc ∑ w ∈ hG.levelFinset o (n + 1), (hG.childrenFinset o w).card
      _ = ∑ _w ∈ hG.levelFinset o (n + 1), (d - 1) :=
          Finset.sum_congr rfl fun w hw ↦ by
            have hne : w ≠ o := fun h ↦ by
              have hd := hG.mem_levelFinset_iff.mp hw
              rw [h, dist_self] at hd; omega
            rw [hG.card_childrenFinset_eq_degree_sub_one hne, hreg w]
      _ = (hG.levelFinset o (n + 1)).card * (d - 1) := by
          rw [Finset.sum_const, smul_eq_mul]

/-- Every `d`-regular tree with `d ≤ 1` has branching number `0`. -/
theorem IsTree.branchingNumber_eq_zero_of_isRegularOfDegree_le_one (hG : G.IsTree) {d : ℕ}
    (hreg : G.IsRegularOfDegree d) (hd : d ≤ 1) (o : V) :
    hG.branchingNumber o = 0 := by
  rw [hG.branchingNumber_def]
  refine le_antisymm (iSup_le fun _ ↦ iSup_le fun _ ↦ iSup_le fun ⟨f, hf, hpos⟩ ↦ ?_) bot_le
  have hcard : (hG.levelFinset o 2).card = 0 := by
    rw [hG.card_levelFinset_succ_of_isRegularOfDegree hreg o 1]
    have : d - 1 = 0 := by omega
    simp [this]
  have hempty : hG.levelFinset o 2 = ∅ := Finset.card_eq_zero.mp hcard
  have hzero : f o = 0 := by
    rw [← hf.sum_levelFinset_eq_root 2, hempty, Finset.sum_empty]
  linarith

/-- **Exact branching number of a $d$-regular tree ($d \ge 2$)**: every `d`-regular tree has
branching number `d - 1` (independent of the root `o`). -/
theorem IsTree.branchingNumber_eq_of_isRegularOfDegree (hG : G.IsTree) {d : ℕ}
    (hreg : G.IsRegularOfDegree d) (hd : 2 ≤ d) (o : V) :
    hG.branchingNumber o = ((d - 1 : ℕ) : ℝ≥0∞) := by
  classical
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hd1_pos : (0 : ℝ) < (d - 1 : ℕ) := Nat.cast_pos.mpr (by omega)
  have hd1_ge1 : (1 : ℝ) ≤ (d - 1 : ℕ) := by exact_mod_cast (show 1 ≤ d - 1 by omega)
  have hd1_le_d : ((d - 1 : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.sub_le d 1
  have hdist_pos : ∀ {v : V}, v ≠ o → 0 < G.dist o v := fun {v} hv ↦ by
    by_contra h0; exact hv (hG.connected.dist_eq_zero_iff.mp (by omega)).symm
  refine le_antisymm ?_ ?_
  · rw [hG.branchingNumber_def]
    refine iSup_le fun β ↦ iSup_le fun _ ↦ iSup_le fun ⟨f, hf, hpos⟩ ↦ ?_
    have hβ_le : β ≤ ((d - 1 : ℕ) : ℝ) := by
      by_contra hgt; push Not at hgt
      have hβ_pos : 0 < β := hd1_pos.trans hgt
      have htend : Filter.Tendsto (fun n : ℕ ↦ ((d : ℝ) / β) * (((d - 1 : ℕ) : ℝ) / β) ^ n)
          Filter.atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hd1_pos.le hβ_pos.le)
          ((div_lt_one hβ_pos).mpr hgt)).const_mul ((d : ℝ) / β)
      have hle : ∀ n : ℕ, f o ≤ ((d : ℝ) / β) * (((d - 1 : ℕ) : ℝ) / β) ^ n := fun n ↦ by
        have hcut := hf.root_le_sum_cutset (hG.isMinimalCutset_levelFinset o (n + 1))
        have hterm : ∀ v ∈ hG.levelFinset o (n + 1), β⁻¹ ^ G.dist o v = β⁻¹ ^ (n + 1) :=
          fun v hv ↦ by rw [hG.mem_levelFinset_iff.mp hv]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const,
          hG.card_levelFinset_succ_of_isRegularOfDegree hreg o n, nsmul_eq_mul, Nat.cast_mul,
          Nat.cast_pow] at hcut
        refine hcut.trans_eq ?_; rw [div_pow, inv_pow, pow_succ']; field_simp [hβ_pos.ne']
      linarith [ge_of_tendsto' htend hle]
    simpa [ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal hβ_le
  · let f : V → ℝ := fun v ↦
      if v = o then 1 else ((d : ℝ) * ((d - 1 : ℕ) : ℝ) ^ (G.dist o v - 1))⁻¹
    have hf : hG.IsLambdaFlow o ((d - 1 : ℕ) : ℝ) f := fun v ↦ by
      refine ⟨?_, ?_, ?_⟩
      · dsimp only [f]; split_ifs
        · exact zero_le_one
        · exact inv_nonneg.mpr (mul_nonneg hd_pos.le (pow_nonneg hd1_pos.le _))
      · by_cases hv : v = o
        · subst v
          have hterm : ∀ w ∈ hG.childrenFinset o o, f w = (d : ℝ)⁻¹ := fun w hw ↦ by
            have hchild := hG.mem_childrenFinset_iff.mp hw
            have hdw : G.dist o w = 1 := by
              have h := (hG.isChild_iff_adj_and_dist_eq.mp hchild).2
              rwa [dist_self, zero_add] at h
            simp [f, hchild.ne_root, hdw]
          rw [Finset.sum_congr rfl hterm, Finset.sum_const,
            hG.card_childrenFinset_root_eq_degree, hreg o, nsmul_eq_mul,
            mul_inv_cancel₀ hd_pos.ne']
          simp [f]
        · have hdv_pos := hdist_pos hv
          have hterm : ∀ w ∈ hG.childrenFinset o v,
              f w = f v * ((d - 1 : ℕ) : ℝ)⁻¹ := fun w hw ↦ by
            have hchild := hG.mem_childrenFinset_iff.mp hw
            have hdw : G.dist o w - 1 = (G.dist o v - 1) + 1 := by
              have h := (hG.isChild_iff_adj_and_dist_eq.mp hchild).2; omega
            simp only [f, hv, hchild.ne_root, ↓reduceIte, hdw, pow_succ, ← mul_assoc, mul_inv]
          rw [Finset.sum_congr rfl hterm, Finset.sum_const,
            hG.card_childrenFinset_eq_degree_sub_one hv, hreg v, nsmul_eq_mul,
            mul_left_comm, mul_inv_cancel₀ hd1_pos.ne', mul_one]
      · dsimp only [f]; split_ifs with hv
        · subst v; simp
        · have hpow_eq : ((d - 1 : ℕ) : ℝ) ^ G.dist o v =
              ((d - 1 : ℕ) : ℝ) * ((d - 1 : ℕ) : ℝ) ^ (G.dist o v - 1) := by
            conv_lhs => rw [← Nat.sub_add_cancel (hdist_pos hv), pow_succ']
          rw [inv_pow, hpow_eq]
          exact inv_anti₀ (mul_pos hd1_pos (pow_pos hd1_pos _))
            (mul_le_mul_of_nonneg_right hd1_le_d (pow_nonneg hd1_pos.le _))
    rw [hG.branchingNumber_def]
    refine le_iSup_of_le ((d - 1 : ℕ) : ℝ)
      (le_iSup_of_le hd1_ge1 (le_iSup_of_le ⟨f, hf, by simp [f]⟩ ?_))
    rw [ENNReal.ofReal_natCast]

/-- For `d ≤ 1`, the canonical `d`-regular tree `regularTreeGraph d` has branching number `0`. -/
theorem branchingNumber_regularTreeGraph_of_le_one {d : ℕ} (hd : d ≤ 1)
    (o : RegularTreeVertex d) :
    (isTree_regularTreeGraph d).branchingNumber o = 0 :=
  (isTree_regularTreeGraph d).branchingNumber_eq_zero_of_isRegularOfDegree_le_one
    (isRegularOfDegree_regularTreeGraph d) hd o

/-- For every `d ≥ 2` and any root `o`, the canonical `d`-regular tree `regularTreeGraph d` has
exact branching number `d - 1`. -/
theorem branchingNumber_regularTreeGraph {d : ℕ} (hd : 2 ≤ d) (o : RegularTreeVertex d) :
    (isTree_regularTreeGraph d).branchingNumber o = ((d - 1 : ℕ) : ℝ≥0∞) :=
  (isTree_regularTreeGraph d).branchingNumber_eq_of_isRegularOfDegree
    (isRegularOfDegree_regularTreeGraph d) hd o

end RegularTrees

/-! ### Realizability of Every Real Branching Number $b \in [1, \infty)$ -/

section Realizability

/-- Auxiliary cumulative level-size sequence for `SimpleGraph.sturmianBranchingSeq`: starting from
`a₀ = 1`, each step multiplies by `k + 1` (where `k = max 1 ⌊b⌋`) whenever the result stays at most
`b ^ (n + 1)`, and by `k` otherwise. -/
noncomputable def sturmianLevelSize (b : ℝ) : ℕ → ℕ
  | 0 => 1
  | n + 1 =>
      let a := sturmianLevelSize b n
      let k := max 1 (Nat.floor b)
      if ((a * (k + 1) : ℕ) : ℝ) ≤ b ^ (n + 1) then a * (k + 1) else a * k

/-- Definitional pattern-match unfolding of `SimpleGraph.sturmianLevelSize`. -/
theorem sturmianLevelSize_def (b : ℝ) (n : ℕ) :
    sturmianLevelSize b n = match n with
      | 0 => 1
      | m + 1 =>
          let a := sturmianLevelSize b m
          let k := max 1 (Nat.floor b)
          if ((a * (k + 1) : ℕ) : ℝ) ≤ b ^ (m + 1) then a * (k + 1) else a * k := by
  cases n <;> rfl

@[simp, grind =]
theorem sturmianLevelSize_zero (b : ℝ) : sturmianLevelSize b 0 = 1 := rfl

/-- Explicit Sturmian-type degree sequence realizing any real branching number `b ≥ 1`: at level
`n`, every vertex branches into `max 1 ⌊b⌋ + 1` children if the resulting level-`(n + 1)` size does
not exceed `b ^ (n + 1)`, and `max 1 ⌊b⌋` children otherwise. -/
noncomputable def sturmianBranchingSeq (b : ℝ) (n : ℕ) : ℕ :=
  let k := max 1 (Nat.floor b)
  if ((sturmianLevelSize b n * (k + 1) : ℕ) : ℝ) ≤ b ^ (n + 1) then k + 1 else k

/-- Definitional unfolding of `SimpleGraph.sturmianBranchingSeq`. -/
theorem sturmianBranchingSeq_def (b : ℝ) (n : ℕ) :
    sturmianBranchingSeq b n =
      let k := max 1 (Nat.floor b)
      if ((sturmianLevelSize b n * (k + 1) : ℕ) : ℝ) ≤ b ^ (n + 1) then k + 1 else k := rfl

@[simp, grind =]
theorem sturmianLevelSize_succ (b : ℝ) (n : ℕ) :
    sturmianLevelSize b (n + 1) = sturmianLevelSize b n * sturmianBranchingSeq b n := by
  simp only [sturmianLevelSize, sturmianBranchingSeq]
  split_ifs <;> rfl

/-- Every entry of `sturmianBranchingSeq b` is at least `1`. -/
theorem one_le_sturmianBranchingSeq (b : ℝ) (n : ℕ) : 1 ≤ sturmianBranchingSeq b n := by
  rw [sturmianBranchingSeq_def]
  dsimp only
  split_ifs <;> omega

/-- The product of the first `n` branching degrees of `sturmianBranchingSeq b` equals
`sturmianLevelSize b n`. -/
theorem prod_range_sturmianBranchingSeq (b : ℝ) (n : ℕ) :
    ∏ i ∈ Finset.range n, sturmianBranchingSeq b i = sturmianLevelSize b n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.prod_range_succ, ih, sturmianLevelSize_succ]

/-- For every `b ≥ 1`, `sturmianLevelSize b n` lies in `[b ^ n * (⌊b⌋ / (⌊b⌋ + 1)), b ^ n]`. -/
theorem sturmianLevelSize_bounds {b : ℝ} (hb : 1 ≤ b) (n : ℕ) :
    b ^ n * ((Nat.floor b : ℝ) / ((Nat.floor b : ℝ) + 1)) ≤ (sturmianLevelSize b n : ℝ) ∧
      (sturmianLevelSize b n : ℝ) ≤ b ^ n := by
  have hk_ge1 : 1 ≤ Nat.floor b := Nat.le_floor (by simpa using hb)
  have hk_max : max 1 (Nat.floor b) = Nat.floor b := max_eq_right hk_ge1
  have hk_le_b : (Nat.floor b : ℝ) ≤ b := Nat.floor_le (by linarith)
  have hb_lt_k1 : b < (Nat.floor b : ℝ) + 1 := Nat.lt_floor_add_one b
  have hk_pos : (0 : ℝ) < Nat.floor b := Nat.cast_pos.mpr hk_ge1
  have hk1_pos : (0 : ℝ) < (Nat.floor b : ℝ) + 1 := by linarith
  have hb_pos : 0 < b := lt_of_lt_of_le zero_lt_one hb
  induction n with
  | zero =>
    simp only [sturmianLevelSize_zero, Nat.cast_one, pow_zero, one_mul, le_refl, and_true]
    exact (div_le_one hk1_pos).mpr (by linarith)
  | succ n ih =>
    rw [sturmianLevelSize_succ, sturmianBranchingSeq_def, hk_max]
    dsimp only
    split_ifs with hle
    · refine ⟨?_, by simpa [Nat.cast_mul, Nat.cast_add] using hle⟩
      have hmul : b ^ n * (Nat.floor b : ℝ) ≤
          ((sturmianLevelSize b n * (Nat.floor b + 1) : ℕ) : ℝ) := by
        push_cast
        have h1 := mul_le_mul_of_nonneg_right ih.1 hk1_pos.le
        rwa [mul_assoc, div_mul_cancel₀ _ hk1_pos.ne'] at h1
      calc b ^ (n + 1) * ((Nat.floor b : ℝ) / ((Nat.floor b : ℝ) + 1))
        _ = (b ^ n * (Nat.floor b : ℝ)) * (b / ((Nat.floor b : ℝ) + 1)) := by
            rw [pow_succ]; ring
        _ ≤ (b ^ n * (Nat.floor b : ℝ)) * 1 :=
            mul_le_mul_of_nonneg_left ((div_le_one hk1_pos).mpr hb_lt_k1.le)
              (mul_nonneg (pow_nonneg hb_pos.le n) hk_pos.le)
        _ = b ^ n * (Nat.floor b : ℝ) := mul_one _
        _ ≤ ((sturmianLevelSize b n * (Nat.floor b + 1) : ℕ) : ℝ) := hmul
    · push Not at hle
      have hlt : b ^ (n + 1) < (sturmianLevelSize b n : ℝ) * ((Nat.floor b : ℝ) + 1) := by
        simpa [Nat.cast_mul, Nat.cast_add] using hle
      refine ⟨?_, ?_⟩
      · push_cast
        have hdiv : b ^ (n + 1) / ((Nat.floor b : ℝ) + 1) ≤ (sturmianLevelSize b n : ℝ) :=
          (div_le_iff₀ hk1_pos).mpr hlt.le
        calc b ^ (n + 1) * ((Nat.floor b : ℝ) / ((Nat.floor b : ℝ) + 1))
          _ = (b ^ (n + 1) / ((Nat.floor b : ℝ) + 1)) * (Nat.floor b : ℝ) := by ring
          _ ≤ (sturmianLevelSize b n : ℝ) * (Nat.floor b : ℝ) :=
              mul_le_mul_of_nonneg_right hdiv hk_pos.le
      · push_cast
        calc (sturmianLevelSize b n : ℝ) * (Nat.floor b : ℝ)
          _ ≤ b ^ n * b := mul_le_mul ih.2 hk_le_b hk_pos.le (pow_nonneg hb_pos.le n)
          _ = b ^ (n + 1) := (pow_succ b n).symm

/-- For every real `b ≥ 1`, the spherically symmetric tree with degree sequence
`sturmianBranchingSeq b` has exact branching number `ENNReal.ofReal b`. -/
theorem branchingNumber_sphericallySymmetricTree_sturmianBranchingSeq {b : ℝ} (hb : 1 ≤ b)
    (o : SphericallySymmetricVertex (sturmianBranchingSeq b)) :
    (isTree_sphericallySymmetricTree (sturmianBranchingSeq b)).branchingNumber o =
      ENNReal.ofReal b := by
  have hdeg : ∀ n : ℕ, 0 < sturmianBranchingSeq b n := fun n ↦
    lt_of_lt_of_le zero_lt_one (one_le_sturmianBranchingSeq b n)
  have hb_pos : 0 < b := lt_of_lt_of_le zero_lt_one hb
  have hk_ge1 : 1 ≤ Nat.floor b := Nat.le_floor (by simpa using hb)
  have hk_pos : (0 : ℝ) < Nat.floor b := Nat.cast_pos.mpr hk_ge1
  have hk1_pos : (0 : ℝ) < (Nat.floor b : ℝ) + 1 := by linarith
  have hprod : ∀ n : ℕ, ∏ i ∈ Finset.range n, (sturmianBranchingSeq b i : ℝ) =
      (sturmianLevelSize b n : ℝ) := fun n ↦ by
    rw [← Nat.cast_prod, prod_range_sturmianBranchingSeq]
  refine branchingNumber_sphericallySymmetricTree_eq_of_bounds hdeg hb_pos ?_ ?_ o
  · refine ⟨(Nat.floor b : ℝ) / ((Nat.floor b : ℝ) + 1), div_pos hk_pos hk1_pos, fun n ↦ ?_⟩
    rw [hprod n, mul_comm]
    exact (sturmianLevelSize_bounds hb n).1
  · refine ⟨1, fun n ↦ ?_⟩
    rw [hprod n, one_mul]
    exact (sturmianLevelSize_bounds hb n).2

/-- **Realizability of all real branching numbers in $[1, \infty)$**: for every `b : ℝ` with
`1 ≤ b`, there exists an infinite locally finite rooted tree `(G, o)` with exact branching number
`ENNReal.ofReal b`. -/
theorem exists_tree_branchingNumber_eq {b : ℝ} (hb : 1 ≤ b) :
    ∃ (V : Type) (G : SimpleGraph V) (_ : G.LocallyFinite) (_ : Infinite V)
      (hG : G.IsTree) (o : V), hG.branchingNumber o = ENNReal.ofReal b :=
  ⟨SphericallySymmetricVertex (sturmianBranchingSeq b),
    sphericallySymmetricTree (sturmianBranchingSeq b),
    instLocallyFiniteSphericallySymmetricTree (sturmianBranchingSeq b),
    infinite_sphericallySymmetricVertex_of_pos
      (fun n ↦ lt_of_lt_of_le zero_lt_one (one_le_sturmianBranchingSeq b n)),
    isTree_sphericallySymmetricTree (sturmianBranchingSeq b),
    .root (sturmianBranchingSeq b),
    branchingNumber_sphericallySymmetricTree_sturmianBranchingSeq hb _⟩

end Realizability

/-! ### Concrete Witnesses -/

section ConcreteWitnesses

/-- The rooted binary tree `homogeneousTree 2` has exact branching number `2`. -/
theorem branchingNumber_homogeneousTree_two :
    (isTree_homogeneousTree 2).branchingNumber (.root _) = 2 := by
  simpa using branchingNumber_homogeneousTree 2 (.root _)

/-- The rooted `6`-ary tree `homogeneousTree 6` has exact branching number `6`. -/
theorem branchingNumber_homogeneousTree_six :
    (isTree_homogeneousTree 6).branchingNumber (.root _) = 6 := by
  simpa using branchingNumber_homogeneousTree 6 (.root _)

/-- The period-`3` tree `periodicTree 3 64` (degrees `64, 1, 1, ...`) has exact branching number
`64 ^ (1 / 3) = 4`. -/
theorem branchingNumber_periodicTree_three_64 :
    (isTree_periodicTree 3 64).branchingNumber (.root _) = 4 := by
  rw [branchingNumber_periodicTree (by omega) (by omega)]
  have h64 : ((64 : ℕ) : ℝ) ^ ((3 : ℕ) : ℝ)⁻¹ = (4 : ℝ) := by
    have hpow : ((64 : ℕ) : ℝ) = (4 : ℝ) ^ (3 : ℕ) := by norm_num
    rw [hpow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4)]
    norm_num
  rw [h64]
  norm_num

/-- The period-`5` tree `periodicTree 5 30` (degrees `30, 1, 1, 1, 1, ...`) has exact branching
number `30 ^ (1 / 5)`. -/
theorem branchingNumber_periodicTree_five_30 :
    (isTree_periodicTree 5 30).branchingNumber (.root _) =
      ENNReal.ofReal ((30 : ℝ) ^ ((5 : ℝ)⁻¹)) := by
  simpa using branchingNumber_periodicTree (p := 5) (b := 30) (by omega) (by omega) (.root _)

/-- The canonical `2`-regular tree `regularTreeGraph 2` (isomorphic to `intLineGraph`) has exact
branching number `1`. -/
theorem branchingNumber_regularTreeGraph_two :
    (isTree_regularTreeGraph 2).branchingNumber (regularTreeRoot 2) = 1 := by
  simpa using branchingNumber_regularTreeGraph (d := 2) le_rfl (regularTreeRoot 2)

/-- The canonical `3`-regular tree `regularTreeGraph 3` has exact branching number `2`. -/
theorem branchingNumber_regularTreeGraph_three :
    (isTree_regularTreeGraph 3).branchingNumber (regularTreeRoot 3) = 2 := by
  simpa using branchingNumber_regularTreeGraph (d := 3) (by omega) (regularTreeRoot 3)

end ConcreteWitnesses

end SimpleGraph
