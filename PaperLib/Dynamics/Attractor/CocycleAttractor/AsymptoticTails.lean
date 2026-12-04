module

public import PaperLib.Dynamics.Attractor.CocycleAttractor.Cocycle

import TauCeti.Analysis.Normed.Lp.Reflexive
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact

/-!
# $\ell^2$ Precompactness and Asymptotic Tails for Cocycles

This module establishes the Lusternik--Sobolev compactness criterion in $\ell^2$, introduces the
asymptotic tails property for continuous cocycles valued in $\ell^2(\mathbb{Z})$, proves that a
bounded absorbing set together with asymptotic tails implies asymptotic compactness of the
skew-product semigroup, and provides concrete positive and negative witnesses:

1. **Lusternik--Sobolev compactness criterion
   (`PaperLib.lp.totallyBounded_iff_isBounded_and_tail_lt`,
   `PaperLib.lp.isCompact_closure_iff_isBounded_and_tail_lt`, `PaperLib.lp.totallyBounded_int_iff`,
   `PaperLib.lp.isCompact_closure_int_iff`)**: characterization of total boundedness and relative
   compactness in $\ell^2(\iota, \mathbb{R})$ by norm boundedness and uniform small tails,
   together with the $\mathbb{Z}$-indexed cutoff $|i| \ge N$ and tail-extraction corollaries for
   compact sets.
2. **Asymptotic tails property (`PaperLib.Dynamics.HasAsymptoticTails`)**: uniform decay of the
   $\ell^2$ tail $\sum_{|i| \ge k} |\varphi_i(t, v, y)|^2 < \varepsilon$ for $t \ge L$, $v \in K$,
   and $y \in Y$.
3. **Asymptotic compactness from asymptotic tails
   (`PaperLib.Dynamics.isCocycleAsymptoticallyCompact_of_hasAsymptoticTails`)**: over a nonempty
   compact metric base flow $(Y, \mathbb{R}, \sigma)$, any continuous cocycle on
   $\ell^2(\mathbb{Z})$ admitting a bounded absorbing set $K$ on which it has asymptotic tails is
   asymptotically compact, hence admits a compact global attractor
   (`PaperLib.Dynamics.exists_isCocycleCompactGlobalAttractor_of_hasAsymptoticTails`).
4. **Concrete witnesses**: compactness of the $\ell^2(\mathbb{Z})$ Hilbert cube
   $\{x \mid \forall i,\, |x_i| \le 2^{-|i|}\}$, boundedness and failure of total boundedness for
   the standard basis vectors $\{e_n \mid n \in \mathbb{Z}\}$, and positive/negative
   `PaperLib.Dynamics.HasAsymptoticTails` witnesses.

## Main declarations

- `PaperLib.lp.norm_sq_eq_tsum`, `PaperLib.lp.tsum_compl_sq_eq_norm_sq_sub_sum`,
  `PaperLib.lp.tsum_compl_sq_eq_tsum_ite`, `PaperLib.lp.tsum_compl_sq_eq_norm_sub_sum_single_sq`
- `PaperLib.lp.totallyBounded_iff_isBounded_and_tail_lt`,
  `PaperLib.lp.isCompact_closure_iff_isBounded_and_tail_lt`, `PaperLib.lp.totallyBounded_int_iff`,
  `PaperLib.lp.isCompact_closure_int_iff`, `PaperLib.lp.exists_tail_lt_of_isCompact_closure_int`,
  `PaperLib.lp.exists_tail_lt_of_isCompact_int`
- `PaperLib.Dynamics.HasAsymptoticTails`, `PaperLib.Dynamics.hasAsymptoticTails_def`,
  `PaperLib.Dynamics.hasAsymptoticTails_iff`, `PaperLib.Dynamics.hasAsymptoticTails_iff_abs`,
  `PaperLib.Dynamics.HasAsymptoticTails.mono_set`, `PaperLib.Dynamics.hasAsymptoticTails_empty`
- `PaperLib.Dynamics.isCocycleAsymptoticallyCompact_of_hasAsymptoticTails`,
  `PaperLib.Dynamics.exists_isCocycleCompactGlobalAttractor_of_hasAsymptoticTails`
- `PaperLib.lp.isCompact_hilbertCube_int`, `PaperLib.lp.isBounded_range_single_int`,
  `PaperLib.lp.not_totallyBounded_range_single_int`,
  `PaperLib.lp.not_isCompact_closure_range_single_int`
- `PaperLib.Dynamics.hasAsymptoticTails_expContractionFlow_unit`,
  `PaperLib.Dynamics.not_hasAsymptoticTails_const_unit_closedBall`

## References

- P. W. Bates, K. Lu, and B. Wang, *Attractors for lattice dynamical systems*, International
  Journal of Bifurcation and Chaos (2001). DOI: `10.1142/s0218127401002031`.
- B. Wang, *Attractors for reaction-diffusion equations in unbounded domains*, Physica D:
  Nonlinear Phenomena (1999). DOI: `10.1016/s0167-2789(98)00304-2`.
- P. E. Kloeden and M. Rasmussen, *Nonautonomous Dynamical Systems*, Mathematical Surveys and
  Monographs, vol. 176, American Mathematical Society, 2011. DOI: `10.1090/surv/176`.
- V. V. Chepyzhov and M. I. Vishik, *Attractors for Equations of Mathematical Physics*,
  Colloquium Publications, vol. 49, American Mathematical Society, 2002. DOI: `10.1090/coll/049`.
-/

public section

/-! ### Lusternik--Sobolev compactness criterion in `ℓ²` -/

namespace PaperLib.lp

open Set Filter Topology Bornology Metric

section L2TailFormulas

private lemma summable_sq {ι : Type*} (x : lp (fun _ : ι ↦ ℝ) 2) :
    Summable fun i : ι ↦ (x i) ^ 2 := by
  simpa [Real.rpow_two, sq_abs] using (lp.memℓp x).summable (by norm_num)

/-- In $\ell^2(\iota, \mathbb{R})$, the squared norm equals the sum of squared coordinates. -/
lemma norm_sq_eq_tsum {ι : Type*} (x : lp (fun _ : ι ↦ ℝ) 2) :
    ‖x‖ ^ 2 = ∑' i : ι, (x i) ^ 2 := by
  simpa [Real.rpow_two, sq_abs] using lp.norm_rpow_eq_tsum (by norm_num) x

/-- In $\ell^2(\iota, \mathbb{R})$, the tail sum outside a finite set $s \subseteq \iota$ equals
$\|x\|^2 - \sum_{i \in s} x_i^2$. -/
lemma tsum_compl_sq_eq_norm_sq_sub_sum {ι : Type*} (x : lp (fun _ : ι ↦ ℝ) 2) (s : Finset ι) :
    (∑' i : {i : ι // i ∉ s}, (x i) ^ 2) = ‖x‖ ^ 2 - ∑ i ∈ s, (x i) ^ 2 := by
  have hadd : (∑ i ∈ s, (x i) ^ 2) + (∑' i : {i : ι // i ∉ s}, (x i) ^ 2) =
      ∑' i : ι, (x i) ^ 2 :=
    (summable_sq x).sum_add_tsum_subtype_compl s
  rw [norm_sq_eq_tsum]
  linarith

/-- Equivalence between the subtype tail sum over `{i : ι // i ∉ s}` and the indicator tail sum
over `ι`. -/
lemma tsum_compl_sq_eq_tsum_ite {ι : Type*} [DecidableEq ι]
    (x : lp (fun _ : ι ↦ ℝ) 2) (s : Finset ι) :
    (∑' i : {i : ι // i ∉ s}, (x i) ^ 2) =
      ∑' i : ι, if i ∈ s then 0 else (x i) ^ 2 := by
  have hsub : (∑' i : {i : ι // i ∉ s}, (x i) ^ 2) =
      ∑' i : ((s : Set ι)ᶜ : Set ι), (x i) ^ 2 := rfl
  rw [hsub, tsum_subtype ((s : Set ι)ᶜ) (fun i : ι ↦ (x i) ^ 2)]
  refine tsum_congr fun i ↦ ?_
  by_cases hi : i ∈ s <;> simp [hi]

/-- In $\ell^2(\iota, \mathbb{R})$, the tail sum outside $s$ equals the squared norm of the
projection onto the complement of $s$. -/
lemma tsum_compl_sq_eq_norm_sub_sum_single_sq {ι : Type*} [DecidableEq ι]
    (x : lp (fun _ : ι ↦ ℝ) 2) (s : Finset ι) :
    (∑' i : {i : ι // i ∉ s}, (x i) ^ 2) = ‖x - ∑ i ∈ s, lp.single 2 i (x i)‖ ^ 2 := by
  rw [tsum_compl_sq_eq_norm_sq_sub_sum]
  simpa [Real.rpow_two, sq_abs] using (lp.norm_compl_sum_single (by norm_num) x s).symm

end L2TailFormulas

section LusternikSobolev

private lemma summable_compl_sq {ι : Type*} (x : lp (fun _ : ι ↦ ℝ) 2) (s : Finset ι) :
    Summable fun i : {i : ι // i ∉ s} ↦ (x i) ^ 2 :=
  (summable_sq x).subtype _

private lemma tsum_compl_sq_le_norm_sq {ι : Type*} (x : lp (fun _ : ι ↦ ℝ) 2) (s : Finset ι) :
    (∑' i : {i : ι // i ∉ s}, (x i) ^ 2) ≤ ‖x‖ ^ 2 := by
  rw [tsum_compl_sq_eq_norm_sq_sub_sum]
  exact sub_le_self _ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

private lemma tsum_compl_sq_mono {ι : Type*} (x : lp (fun _ : ι ↦ ℝ) 2)
    {s₁ s₂ : Finset ι} (hsub : s₁ ⊆ s₂) :
    (∑' i : {i : ι // i ∉ s₂}, (x i) ^ 2) ≤ ∑' i : {i : ι // i ∉ s₁}, (x i) ^ 2 := by
  rw [tsum_compl_sq_eq_norm_sq_sub_sum, tsum_compl_sq_eq_norm_sq_sub_sum]
  exact sub_le_sub_left (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _) _

/-- **Lusternik--Sobolev compactness criterion (total boundedness form)**: a subset $B$ of
$\ell^2(\iota, \mathbb{R})$ is totally bounded if and only if $B$ is bounded and has uniform small
tails outside finite index subsets $s \subseteq \iota$. -/
theorem totallyBounded_iff_isBounded_and_tail_lt {ι : Type*}
    {B : Set (lp (fun _ : ι ↦ ℝ) 2)} :
    TotallyBounded B ↔ Bornology.IsBounded B ∧
      ∀ ε > 0, ∃ s : Finset ι, ∀ x ∈ B, (∑' i : {i : ι // i ∉ s}, (x i) ^ 2) < ε := by
  classical
  constructor
  · intro hB
    refine ⟨hB.isBounded, fun ε hε ↦ ?_⟩
    rcases B.eq_empty_or_nonempty with rfl | _
    · exact ⟨∅, fun _ hx ↦ False.elim hx⟩
    have hδ : 0 < Real.sqrt (ε / 4) := Real.sqrt_pos.mpr (by positivity)
    rcases Metric.totallyBounded_iff.mp hB (Real.sqrt (ε / 4)) hδ with ⟨t, ht_fin, ht_cov⟩
    have h_each : ∀ w ∈ t, ∃ s_w : Finset ι,
        (∑' i : {i : ι // i ∉ s_w}, (w i) ^ 2) < ε / 4 := fun w _ ↦ by
      have htend : Tendsto (fun s : Finset ι ↦ ∑' i : {i : ι // i ∉ s}, (w i) ^ 2)
          atTop (𝓝 0) :=
        tendsto_tsum_compl_atTop_zero (fun i ↦ (w i) ^ 2)
      exact (htend.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 4))).exists
    let F : Finset (lp (fun _ : ι ↦ ℝ) 2) := ht_fin.toFinset
    choose s_w hs_w using fun w : F ↦ h_each w.1 (ht_fin.mem_toFinset.mp w.2)
    let s : Finset ι := F.attach.sup s_w
    refine ⟨s, fun x hx ↦ ?_⟩
    rcases mem_iUnion₂.mp (ht_cov hx) with ⟨w, hwt, hxw⟩
    rw [Metric.mem_ball, dist_eq_norm] at hxw
    have hxw_sq : ‖x - w‖ ^ 2 < ε / 4 := by
      have hsq : ‖x - w‖ ^ 2 < (Real.sqrt (ε / 4)) ^ 2 :=
        pow_lt_pow_left₀ hxw (norm_nonneg _) two_ne_zero
      rwa [Real.sq_sqrt (by positivity)] at hsq
    have hw_mem : w ∈ F := ht_fin.mem_toFinset.mpr hwt
    let w_sub : F := ⟨w, hw_mem⟩
    have hsub : s_w w_sub ⊆ s := Finset.le_sup (f := s_w) (Finset.mem_attach F w_sub)
    have hw_tail : (∑' i : {i : ι // i ∉ s}, (w i) ^ 2) < ε / 4 :=
      (tsum_compl_sq_mono w hsub).trans_lt (hs_w w_sub)
    have hle_pt : ∀ i : {i : ι // i ∉ s},
        (x i.1) ^ 2 ≤ 2 * ((x - w) i.1) ^ 2 + 2 * (w i.1) ^ 2 := fun i ↦ by
      have hcoord : (x - w) i.1 = x i.1 - w i.1 := rfl
      rw [hcoord]
      nlinarith [sq_nonneg (x i.1 - 2 * w i.1)]
    have hsum_rhs : Summable fun i : {i : ι // i ∉ s} ↦
        2 * ((x - w) i.1) ^ 2 + 2 * (w i.1) ^ 2 :=
      ((summable_compl_sq (x - w) s).mul_left 2).add ((summable_compl_sq w s).mul_left 2)
    have htsum_le : (∑' i : {i : ι // i ∉ s}, (x i.1) ^ 2) ≤
        2 * (∑' i : {i : ι // i ∉ s}, ((x - w) i.1) ^ 2) +
          2 * (∑' i : {i : ι // i ∉ s}, (w i.1) ^ 2) := by
      calc
        (∑' i : {i : ι // i ∉ s}, (x i.1) ^ 2)
            ≤ ∑' i : {i : ι // i ∉ s}, (2 * ((x - w) i.1) ^ 2 + 2 * (w i.1) ^ 2) :=
          (summable_compl_sq x s).tsum_le_tsum hle_pt hsum_rhs
        _ = (∑' i : {i : ι // i ∉ s}, 2 * ((x - w) i.1) ^ 2) +
              (∑' i : {i : ι // i ∉ s}, 2 * (w i.1) ^ 2) :=
          ((summable_compl_sq (x - w) s).mul_left 2).tsum_add
            ((summable_compl_sq w s).mul_left 2)
        _ = 2 * (∑' i : {i : ι // i ∉ s}, ((x - w) i.1) ^ 2) +
              2 * (∑' i : {i : ι // i ∉ s}, (w i.1) ^ 2) := by
          rw [tsum_mul_left, tsum_mul_left]
    have hx_compl : (∑' i : {i : ι // i ∉ s}, ((x - w) i.1) ^ 2) ≤ ‖x - w‖ ^ 2 :=
      tsum_compl_sq_le_norm_sq (x - w) s
    linarith
  · rintro ⟨hB_bdd, htails⟩
    rw [Metric.totallyBounded_iff]
    intro ε hε
    rcases B.eq_empty_or_nonempty with rfl | _
    · exact ⟨∅, finite_empty, by simp⟩
    rcases hB_bdd.exists_norm_le with ⟨R, hR⟩
    rcases htails ((ε / 2) ^ 2) (by positivity) with ⟨s, hs⟩
    let proj : (s → ℝ) → lp (fun _ : ι ↦ ℝ) 2 :=
      fun c ↦ ∑ i : s, lp.single 2 i.1 (c i)
    have hproj_cont : Continuous proj :=
      continuous_finsetSum Finset.univ fun i _ ↦
        (lp.isometry_single i.1).continuous.comp (continuous_apply i)
    let cube : Set (s → ℝ) := Set.pi univ fun _ : s ↦ Set.Icc (-R) R
    have hcube_compact : IsCompact cube := isCompact_univ_pi fun _ ↦ isCompact_Icc
    have hC_tb : TotallyBounded (proj '' cube) := (hcube_compact.image hproj_cont).totallyBounded
    rcases Metric.totallyBounded_iff.mp hC_tb (ε / 2) (half_pos hε) with ⟨t, ht_fin, ht_cov⟩
    refine ⟨t, ht_fin, fun x hx ↦ ?_⟩
    let c : s → ℝ := fun i ↦ x i.1
    have hc_mem : c ∈ cube := fun i _ ↦ by
      change x i.1 ∈ Set.Icc (-R) R
      rw [Set.mem_Icc, ← abs_le]
      exact (lp.norm_apply_le_norm (by norm_num) x i.1).trans (hR x hx)
    have hpx_eq : proj c = ∑ i ∈ s, lp.single 2 i (x i) := by
      change (∑ i : s, lp.single 2 i.1 (x i.1)) = ∑ i ∈ s, lp.single 2 i (x i)
      exact Finset.sum_coe_sort s (fun i ↦ lp.single 2 i (x i))
    have hdist_px : dist x (proj c) < ε / 2 := by
      rw [dist_eq_norm, hpx_eq]
      have hsq : ‖x - ∑ i ∈ s, lp.single 2 i (x i)‖ ^ 2 < (ε / 2) ^ 2 := by
        rw [← tsum_compl_sq_eq_norm_sub_sum_single_sq]
        exact hs x hx
      exact (pow_lt_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hsq
    rcases mem_iUnion₂.mp (ht_cov ⟨c, hc_mem, rfl⟩) with ⟨y, hyt, hcy⟩
    refine mem_iUnion₂.mpr ⟨y, hyt, ?_⟩
    rw [Metric.mem_ball] at hcy ⊢
    exact (dist_triangle x (proj c) y).trans_lt (by linarith)

/-- **Lusternik--Sobolev compactness criterion (compact closure form)**: a subset $B$ of
$\ell^2(\iota, \mathbb{R})$ has compact closure if and only if $B$ is bounded and has uniform small
tails outside finite index subsets $s \subseteq \iota$. -/
theorem isCompact_closure_iff_isBounded_and_tail_lt {ι : Type*}
    {B : Set (lp (fun _ : ι ↦ ℝ) 2)} :
    IsCompact (closure B) ↔ Bornology.IsBounded B ∧
      ∀ ε > 0, ∃ s : Finset ι, ∀ x ∈ B, (∑' i : {i : ι // i ∉ s}, (x i) ^ 2) < ε := by
  rw [isCompact_iff_totallyBounded_isComplete, and_iff_left isClosed_closure.isComplete,
    totallyBounded_closure, totallyBounded_iff_isBounded_and_tail_lt]

private lemma mem_Ioo_neg_natCast_iff {k : ℕ} {i : ℤ} :
    i ∈ Finset.Ioo (-(k : ℤ)) (k : ℤ) ↔ i.natAbs < k := by
  rw [Finset.mem_Ioo, ← abs_lt, ← Int.natCast_natAbs, Int.ofNat_lt]

private lemma tsum_compl_Ioo_int_eq (x : lp (fun _ : ℤ ↦ ℝ) 2) (k : ℕ) :
    (∑' i : {i : ℤ // i ∉ Finset.Ioo (-(k : ℤ)) (k : ℤ)}, (x i) ^ 2) =
      ∑' i : ℤ, if k ≤ i.natAbs then (x i) ^ 2 else 0 := by
  rw [tsum_compl_sq_eq_tsum_ite]
  refine tsum_congr fun i ↦ ?_
  by_cases hi : k ≤ i.natAbs
  · have hnot : i ∉ Finset.Ioo (-(k : ℤ)) (k : ℤ) := by
      rw [mem_Ioo_neg_natCast_iff]
      exact not_lt_of_ge hi
    simp [hi, hnot]
  · have hmem : i ∈ Finset.Ioo (-(k : ℤ)) (k : ℤ) := by
      rw [mem_Ioo_neg_natCast_iff]
      exact lt_of_not_ge hi
    simp [hi, hmem]

/-- Specialization of the Lusternik--Sobolev total boundedness criterion to $\ell^2(\mathbb{Z})$
with symmetric tail cutoffs $|i| \ge N$. -/
theorem totallyBounded_int_iff {B : Set (lp (fun _ : ℤ ↦ ℝ) 2)} :
    TotallyBounded B ↔ Bornology.IsBounded B ∧
      ∀ ε > 0, ∃ N : ℕ, ∀ x ∈ B, (∑' i : ℤ, if N ≤ i.natAbs then (x i) ^ 2 else 0) < ε := by
  rw [totallyBounded_iff_isBounded_and_tail_lt]
  refine and_congr_right fun _ ↦ ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ ?_⟩
  · rcases h ε hε with ⟨s, hs⟩
    let N : ℕ := s.sup Int.natAbs + 1
    refine ⟨N, fun x hx ↦ ?_⟩
    rw [← tsum_compl_Ioo_int_eq]
    refine (tsum_compl_sq_mono x fun i hi ↦ ?_).trans_lt (hs x hx)
    rw [mem_Ioo_neg_natCast_iff]
    exact Nat.lt_succ_of_le (Finset.le_sup (f := Int.natAbs) hi)
  · rcases h ε hε with ⟨N, hN⟩
    refine ⟨Finset.Ioo (-(N : ℤ)) (N : ℤ), fun x hx ↦ ?_⟩
    rw [tsum_compl_Ioo_int_eq]
    exact hN x hx

/-- Specialization of the Lusternik--Sobolev compact-closure criterion to $\ell^2(\mathbb{Z})$ with
symmetric tail cutoffs $|i| \ge N$. -/
theorem isCompact_closure_int_iff {B : Set (lp (fun _ : ℤ ↦ ℝ) 2)} :
    IsCompact (closure B) ↔ Bornology.IsBounded B ∧
      ∀ ε > 0, ∃ N : ℕ, ∀ x ∈ B, (∑' i : ℤ, if N ≤ i.natAbs then (x i) ^ 2 else 0) < ε := by
  rw [isCompact_iff_totallyBounded_isComplete, and_iff_left isClosed_closure.isComplete,
    totallyBounded_closure, totallyBounded_int_iff]

/-- Every set $B \subseteq \ell^2(\mathbb{Z})$ with compact closure has uniformly small symmetric
tails $|i| \ge N$. -/
lemma exists_tail_lt_of_isCompact_closure_int {B : Set (lp (fun _ : ℤ ↦ ℝ) 2)}
    (hB : IsCompact (closure B)) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ x ∈ B, (∑' i : ℤ, if N ≤ i.natAbs then (x i) ^ 2 else 0) < ε :=
  (isCompact_closure_int_iff.mp hB).2 ε hε

/-- Every compact set $K \subseteq \ell^2(\mathbb{Z})$ has uniformly small symmetric tails
$|i| \ge N$. -/
lemma exists_tail_lt_of_isCompact_int {K : Set (lp (fun _ : ℤ ↦ ℝ) 2)}
    (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ x ∈ K, (∑' i : ℤ, if N ≤ i.natAbs then (x i) ^ 2 else 0) < ε :=
  exists_tail_lt_of_isCompact_closure_int (hK.isClosed.closure_eq.symm ▸ hK) hε

end LusternikSobolev

end PaperLib.lp

/-! ### Asymptotic tails and asymptotic compactness of cocycles in `ℓ²(ℤ)` -/

namespace PaperLib.Dynamics

open Set Filter Topology Bornology Metric

section AsymptoticTailsDef

/-- A cocycle $\varphi : \mathbb{R} \to \ell^2(\mathbb{Z}) \to Y \to \ell^2(\mathbb{Z})$ satisfies
the asymptotic tails property on $K \subseteq \ell^2(\mathbb{Z})$ if for every $\varepsilon > 0$
there exist $L > 0$ and $k \in \mathbb{N}$ such that
$\sum_{|i| \ge k} |\varphi_i(t, v, y)|^2 < \varepsilon$ for all $t \ge L$, $v \in K$, and
$y \in Y$. -/
def HasAsymptoticTails {Y : Type*}
    (φ : ℝ → lp (fun _ : ℤ ↦ ℝ) 2 → Y → lp (fun _ : ℤ ↦ ℝ) 2)
    (K : Set (lp (fun _ : ℤ ↦ ℝ) 2)) : Prop :=
  ∀ ε > 0, ∃ L > 0, ∃ k : ℕ, ∀ t ≥ L, ∀ v ∈ K, ∀ y : Y,
    (∑' i : ℤ, if k ≤ i.natAbs then (φ t v y i) ^ 2 else 0) < ε

/-- Definitional equality for `PaperLib.Dynamics.HasAsymptoticTails`. -/
lemma hasAsymptoticTails_def {Y : Type*}
    (φ : ℝ → lp (fun _ : ℤ ↦ ℝ) 2 → Y → lp (fun _ : ℤ ↦ ℝ) 2)
    (K : Set (lp (fun _ : ℤ ↦ ℝ) 2)) :
    HasAsymptoticTails φ K = (∀ ε > 0, ∃ L > 0, ∃ k : ℕ, ∀ t ≥ L, ∀ v ∈ K, ∀ y : Y,
      (∑' i : ℤ, if k ≤ i.natAbs then (φ t v y i) ^ 2 else 0) < ε) := by rfl

/-- Unfolding characterization of `PaperLib.Dynamics.HasAsymptoticTails`. -/
@[grind =]
lemma hasAsymptoticTails_iff {Y : Type*}
    {φ : ℝ → lp (fun _ : ℤ ↦ ℝ) 2 → Y → lp (fun _ : ℤ ↦ ℝ) 2}
    {K : Set (lp (fun _ : ℤ ↦ ℝ) 2)} :
    HasAsymptoticTails φ K ↔ ∀ ε > 0, ∃ L > 0, ∃ k : ℕ, ∀ t ≥ L, ∀ v ∈ K, ∀ y : Y,
      (∑' i : ℤ, if k ≤ i.natAbs then (φ t v y i) ^ 2 else 0) < ε := Iff.rfl

/-- Equivalent formulation of `PaperLib.Dynamics.HasAsymptoticTails` using
$|i| \ge (k : \mathbb{Z})$. -/
lemma hasAsymptoticTails_iff_abs {Y : Type*}
    {φ : ℝ → lp (fun _ : ℤ ↦ ℝ) 2 → Y → lp (fun _ : ℤ ↦ ℝ) 2}
    {K : Set (lp (fun _ : ℤ ↦ ℝ) 2)} :
    HasAsymptoticTails φ K ↔ ∀ ε > 0, ∃ L > 0, ∃ k : ℕ, ∀ t ≥ L, ∀ v ∈ K, ∀ y : Y,
      (∑' i : ℤ, if (k : ℤ) ≤ |i| then (φ t v y i) ^ 2 else 0) < ε := by
  simp only [hasAsymptoticTails_iff, ← Int.natCast_natAbs, Int.ofNat_le]

/-- Monotonicity of `PaperLib.Dynamics.HasAsymptoticTails` in the subset $K$. -/
lemma HasAsymptoticTails.mono_set {Y : Type*}
    {φ : ℝ → lp (fun _ : ℤ ↦ ℝ) 2 → Y → lp (fun _ : ℤ ↦ ℝ) 2}
    {K₁ K₂ : Set (lp (fun _ : ℤ ↦ ℝ) 2)}
    (h : HasAsymptoticTails φ K₂) (hsub : K₁ ⊆ K₂) : HasAsymptoticTails φ K₁ := by
  intro ε hε
  rcases h ε hε with ⟨L, hL, k, hk⟩
  exact ⟨L, hL, k, fun t ht v hv y ↦ hk t ht v (hsub hv) y⟩

/-- Every cocycle satisfies `PaperLib.Dynamics.HasAsymptoticTails` on the empty set. -/
lemma hasAsymptoticTails_empty {Y : Type*}
    (φ : ℝ → lp (fun _ : ℤ ↦ ℝ) 2 → Y → lp (fun _ : ℤ ↦ ℝ) 2) :
    HasAsymptoticTails φ ∅ :=
  fun _ _ ↦ ⟨1, zero_lt_one, 0, fun _ _ _ hv ↦ False.elim hv⟩

end AsymptoticTailsDef

section AsymptoticCompactnessOfTails

open _root_.Dynamics.Semigroup _root_.PaperLib.Dynamics.Semigroup

private lemma summable_ite_sq_int (k : ℕ) (x : lp (fun _ : ℤ ↦ ℝ) 2) :
    Summable fun i : ℤ ↦ if k ≤ i.natAbs then (x i) ^ 2 else 0 := by
  refine (lp.summable_sq x).of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity) fun i ↦ ?_
  split_ifs
  · exact le_rfl
  · exact sq_nonneg _

private lemma tsum_tail_sub_le {x y : lp (fun _ : ℤ ↦ ℝ) 2} {k₁ k₂ k : ℕ}
    (hk₁ : k₁ ≤ k) (hk₂ : k₂ ≤ k) :
    (∑' i : ℤ, if k ≤ i.natAbs then ((x - y) i) ^ 2 else 0) ≤
      2 * (∑' i : ℤ, if k₁ ≤ i.natAbs then (x i) ^ 2 else 0) +
        2 * (∑' i : ℤ, if k₂ ≤ i.natAbs then (y i) ^ 2 else 0) := by
  have hx := summable_ite_sq_int k₁ x
  have hy := summable_ite_sq_int k₂ y
  have hle : ∀ i : ℤ, (if k ≤ i.natAbs then ((x - y) i) ^ 2 else 0) ≤
      2 * (if k₁ ≤ i.natAbs then (x i) ^ 2 else 0) +
        2 * (if k₂ ≤ i.natAbs then (y i) ^ 2 else 0) := fun i ↦ by
    by_cases hik : k ≤ i.natAbs
    · have hik₁ : k₁ ≤ i.natAbs := hk₁.trans hik
      have hik₂ : k₂ ≤ i.natAbs := hk₂.trans hik
      have hcoord : (x - y) i = x i - y i := rfl
      simp only [hik, ↓reduceIte, hik₁, hik₂, hcoord]
      nlinarith [sq_nonneg (x i + y i)]
    · simp only [hik, ↓reduceIte]
      positivity
  calc
    (∑' i : ℤ, if k ≤ i.natAbs then ((x - y) i) ^ 2 else 0)
        ≤ ∑' i : ℤ, (2 * (if k₁ ≤ i.natAbs then (x i) ^ 2 else 0) +
            2 * (if k₂ ≤ i.natAbs then (y i) ^ 2 else 0)) :=
      (summable_ite_sq_int k (x - y)).tsum_le_tsum hle ((hx.mul_left 2).add (hy.mul_left 2))
    _ = 2 * (∑' i : ℤ, if k₁ ≤ i.natAbs then (x i) ^ 2 else 0) +
          2 * (∑' i : ℤ, if k₂ ≤ i.natAbs then (y i) ^ 2 else 0) := by
      rw [(hx.mul_left 2).tsum_add (hy.mul_left 2), tsum_mul_left, tsum_mul_left]

private lemma norm_sq_eq_sum_Ioo_add_tsum_tail (z : lp (fun _ : ℤ ↦ ℝ) 2) (k : ℕ) :
    ‖z‖ ^ 2 = (∑ i ∈ Finset.Ioo (-(k : ℤ)) (k : ℤ), (z i) ^ 2) +
      ∑' i : ℤ, if k ≤ i.natAbs then (z i) ^ 2 else 0 := by
  rw [← lp.tsum_compl_Ioo_int_eq, lp.tsum_compl_sq_eq_norm_sq_sub_sum]
  ring

private lemma tendsto_of_weak_of_tail
    {z : ℕ → lp (fun _ : ℤ ↦ ℝ) 2} {w : lp (fun _ : ℤ ↦ ℝ) 2}
    (hweak : Tendsto (fun n ↦ toWeakSpace ℝ (lp (fun _ : ℤ ↦ ℝ) 2) (z n))
      atTop (𝓝 (toWeakSpace ℝ (lp (fun _ : ℤ ↦ ℝ) 2) w)))
    (htail : ∀ ε > 0, ∃ k : ℕ, ∀ᶠ n in atTop,
      (∑' i : ℤ, if k ≤ i.natAbs then (z n i) ^ 2 else 0) < ε) :
    Tendsto z atTop (𝓝 w) := by
  have hcoord : ∀ i : ℤ, Tendsto (fun n ↦ z n i) atTop (𝓝 (w i)) := fun i ↦ by
    let f_i : StrongDual ℝ (lp (fun _ : ℤ ↦ ℝ) 2) :=
      lp.evalCLM ℝ (fun _ : ℤ ↦ ℝ) 2 i
    have hcont : Continuous (fun v : WeakSpace ℝ (lp (fun _ : ℤ ↦ ℝ) 2) ↦
        (topDualPairing ℝ (lp (fun _ : ℤ ↦ ℝ) 2)).flip v f_i) :=
      WeakBilin.eval_continuous (topDualPairing ℝ (lp (fun _ : ℤ ↦ ℝ) 2)).flip f_i
    have hval : ∀ v : lp (fun _ : ℤ ↦ ℝ) 2,
        (topDualPairing ℝ (lp (fun _ : ℤ ↦ ℝ) 2)).flip
          (toWeakSpace ℝ (lp (fun _ : ℤ ↦ ℝ) 2) v) f_i = v i := fun _ ↦ rfl
    simpa only [Function.comp_def, hval] using (hcont.continuousAt.tendsto.comp hweak)
  rw [Metric.tendsto_nhds]
  intro ε hε
  rcases htail (ε ^ 2 / 8) (by positivity) with ⟨k₁, hk₁_ev⟩
  rcases lp.exists_tail_lt_of_isCompact_int (isCompact_singleton (x := w)) (by positivity :
      0 < ε ^ 2 / 8) with ⟨k₂, hk₂⟩
  have hw_tail : (∑' i : ℤ, if k₂ ≤ i.natAbs then (w i) ^ 2 else 0) < ε ^ 2 / 8 :=
    hk₂ w rfl
  let k : ℕ := max k₁ k₂
  have hfin_lim : Tendsto
      (fun n ↦ ∑ i ∈ Finset.Ioo (-(k : ℤ)) (k : ℤ), ((z n - w) i) ^ 2)
      atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∑ _i ∈ Finset.Ioo (-(k : ℤ)) (k : ℤ), (0 : ℝ) := by simp
    rw [h0]
    refine tendsto_finsetSum _ fun i _ ↦ ?_
    have hsub0 : Tendsto (fun n ↦ ((z n i - w i) : ℝ) ^ 2) atTop (𝓝 ((w i - w i) ^ 2)) :=
      ((hcoord i).sub tendsto_const_nhds).pow 2
    simpa [sub_self] using hsub0
  have hfin_ev : ∀ᶠ n in atTop,
      (∑ i ∈ Finset.Ioo (-(k : ℤ)) (k : ℤ), ((z n - w) i) ^ 2) < ε ^ 2 / 2 :=
    hfin_lim.eventually (gt_mem_nhds (by positivity))
  filter_upwards [hk₁_ev, hfin_ev] with n hn_tail hn_fin
  have htail_diff : (∑' i : ℤ, if k ≤ i.natAbs then ((z n - w) i) ^ 2 else 0) < ε ^ 2 / 2 := by
    refine (tsum_tail_sub_le (le_max_left k₁ k₂) (le_max_right k₁ k₂)).trans_lt ?_
    linarith
  have hnorm_sq : ‖z n - w‖ ^ 2 < ε ^ 2 := by
    rw [norm_sq_eq_sum_Ioo_add_tsum_tail (z n - w) k]
    linarith
  rw [dist_eq_norm]
  exact (pow_lt_pow_iff_left₀ (norm_nonneg _) hε.le two_ne_zero).mp hnorm_sq

private lemma isBounded_fst_image_of_prod {W Y : Type*} [PseudoMetricSpace W] [PseudoMetricSpace Y]
    {B : Set (W × Y)} (hB : IsBounded B) : IsBounded (Prod.fst '' B) := by
  rcases Metric.isBounded_iff.mp hB with ⟨C, hC⟩
  exact Metric.isBounded_iff.mpr ⟨C, fun _ ⟨p, hp, hpx⟩ _ ⟨q, hq, hqy⟩ ↦
    hpx ▸ hqy ▸ (le_max_left (dist p.1 q.1) (dist p.2 q.2)).trans (hC hp hq)⟩

/-- Over a nonempty compact metric base flow $(Y, \mathbb{R}, \sigma)$, any continuous cocycle on
$\ell^2(\mathbb{Z})$ that admits a bounded absorbing set $K \subseteq \ell^2(\mathbb{Z})$ on
which it satisfies `PaperLib.Dynamics.HasAsymptoticTails` is asymptotically compact. -/
theorem isCocycleAsymptoticallyCompact_of_hasAsymptoticTails
    {Y : Type*} [MetricSpace Y] [CompactSpace Y] [Nonempty Y]
    {σ : Flow ℝ Y} {φ : ℝ → lp (fun _ : ℤ ↦ ℝ) 2 → Y → lp (fun _ : ℤ ↦ ℝ) 2}
    (hφ : IsCocycle (lp (fun _ : ℤ ↦ ℝ) 2) σ φ)
    {K : Set (lp (fun _ : ℤ ↦ ℝ) 2)} (hK_bdd : Bornology.IsBounded K)
    (hK_abs : ∀ B : Set (lp (fun _ : ℤ ↦ ℝ) 2), Bornology.IsBounded B →
      ∃ L > 0, ∀ t ≥ L, ∀ u ∈ B, ∀ y : Y, φ t u y ∈ K)
    (htails : HasAsymptoticTails φ K) :
    IsCocycleAsymptoticallyCompact φ σ := by
  rw [isCocycleAsymptoticallyCompact_iff, isForwardInvariantAsymptoticallyCompact_iff]
  intro B hB_bdd _ _
  rcases B.eq_empty_or_nonempty with rfl | hB_ne
  · exact ⟨{(0, Classical.arbitrary Y)}, singleton_nonempty _, isCompact_singleton,
      uniformlyAttracts_empty _ _⟩
  let S := skewProductSemigroup φ σ
  have hB_fst_bdd : Bornology.IsBounded (Prod.fst '' B) := isBounded_fst_image_of_prod hB_bdd
  rcases hK_abs (Prod.fst '' B) hB_fst_bdd with ⟨L₁, hL₁_pos, hL₁_abs⟩
  rcases hK_bdd.subset_closedBall 0 with ⟨R, hR⟩
  have h_refl : Function.Surjective
      (NormedSpace.inclusionInDoubleDual ℝ (lp (fun _ : ℤ ↦ ℝ) 2)) :=
    lp.surjective_inclusionInDoubleDual (𝕜 := ℝ) (ι := ℤ) (by norm_num) (by norm_num)
  have h_wseq : IsSeqCompact
      (toWeakSpace ℝ (lp (fun _ : ℤ ↦ ℝ) 2) ''
        closedBall (0 : lp (fun _ : ℤ ↦ ℝ) 2) R) :=
    TauCeti.isSeqCompact_toWeakSpace_of_isCompact
      (TauCeti.isCompact_toWeakSpace_closedBall h_refl 0 R)
  have h_seq : ∀ (t : ℕ → ℝ), Tendsto t atTop atTop →
      ∀ (x : ℕ → lp (fun _ : ℤ ↦ ℝ) 2 × Y), (∀ n, x n ∈ B) →
        ∃ a : lp (fun _ : ℤ ↦ ℝ) 2 × Y, ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
          Tendsto (fun n ↦ S (t (ψ n)) (x (ψ n))) atTop (𝓝 a) := by
    intro t ht x hx
    rcases eventually_atTop.mp (ht.eventually (eventually_ge_atTop L₁)) with ⟨N₀, hN₀⟩
    let v : ℕ → lp (fun _ : ℤ ↦ ℝ) 2 := fun n ↦ φ (t (n + N₀)) (x (n + N₀)).1 (x (n + N₀)).2
    have hv_ball : ∀ n : ℕ, toWeakSpace ℝ (lp (fun _ : ℤ ↦ ℝ) 2) (v n) ∈
        toWeakSpace ℝ (lp (fun _ : ℤ ↦ ℝ) 2) '' closedBall (0 : lp (fun _ : ℤ ↦ ℝ) 2) R :=
      fun n ↦ ⟨v n, hR (hL₁_abs (t (n + N₀)) (hN₀ _ (Nat.le_add_left N₀ n))
        (x (n + N₀)).1 ⟨x (n + N₀), hx _, rfl⟩ (x (n + N₀)).2), rfl⟩
    rcases h_wseq hv_ball with ⟨_, ⟨w, _, rfl⟩, ψ₁, hψ₁_mono, hψ₁_lim⟩
    rcases isCompact_univ.isSeqCompact (fun n : ℕ ↦ mem_univ (σ (t (ψ₁ n + N₀)) (x (ψ₁ n + N₀)).2))
        with ⟨y_lim, _, ψ₂, hψ₂_mono, hψ₂_lim⟩
    let ψ : ℕ → ℕ := fun n ↦ ψ₁ (ψ₂ n) + N₀
    have hψ_mono : StrictMono ψ := fun m n hmn ↦
      Nat.add_lt_add_right (hψ₁_mono (hψ₂_mono hmn)) N₀
    have hweak : Tendsto
        (fun n ↦ toWeakSpace ℝ (lp (fun _ : ℤ ↦ ℝ) 2) (φ (t (ψ n)) (x (ψ n)).1 (x (ψ n)).2))
        atTop (𝓝 (toWeakSpace ℝ (lp (fun _ : ℤ ↦ ℝ) 2) w)) :=
      hψ₁_lim.comp hψ₂_mono.tendsto_atTop
    have ht_ψ : Tendsto (fun n ↦ t (ψ n)) atTop atTop := ht.comp hψ_mono.tendsto_atTop
    have htail : ∀ ε > 0, ∃ k : ℕ, ∀ᶠ n in atTop,
        (∑' i : ℤ, if k ≤ i.natAbs then (φ (t (ψ n)) (x (ψ n)).1 (x (ψ n)).2 i) ^ 2 else 0) <
          ε := by
      intro ε hε
      rcases htails ε hε with ⟨L₂, hL₂_pos, k, hk⟩
      refine ⟨k, ?_⟩
      filter_upwards [ht_ψ.eventually (eventually_ge_atTop (L₁ + L₂))] with n hn
      have hts : L₂ ≤ t (ψ n) - L₁ := by linarith
      have hsub_add : t (ψ n) = (t (ψ n) - L₁) + L₁ := by ring
      have h_cocycle : φ (t (ψ n)) (x (ψ n)).1 (x (ψ n)).2 =
          φ (t (ψ n) - L₁) (φ L₁ (x (ψ n)).1 (x (ψ n)).2) (σ L₁ (x (ψ n)).2) := by
        conv_lhs => rw [hsub_add]
        exact hφ.map_add (hL₂_pos.le.trans hts) hL₁_pos.le _ _
      rw [h_cocycle]
      exact hk (t (ψ n) - L₁) hts _
        (hL₁_abs L₁ le_rfl (x (ψ n)).1 ⟨x (ψ n), hx _, rfl⟩ (x (ψ n)).2) _
    have hfst_lim : Tendsto (fun n ↦ φ (t (ψ n)) (x (ψ n)).1 (x (ψ n)).2) atTop (𝓝 w) :=
      tendsto_of_weak_of_tail hweak htail
    have hsnd_lim : Tendsto (fun n ↦ σ (t (ψ n)) (x (ψ n)).2) atTop (𝓝 y_lim) :=
      hψ₂_lim
    refine ⟨(w, y_lim), ψ, hψ_mono, ?_⟩
    simpa only [S, skewProductSemigroup_apply] using hfst_lim.prodMk_nhds hsnd_lim
  have hω_attr : UniformlyAttracts S (omegaLimit atTop S B) B :=
    uniformlyAttracts_omegaLimit_of_seq_compact h_seq
  exact ⟨omegaLimit atTop S B, hω_attr.nonempty_of_nonempty hB_ne,
    isCompact_omegaLimit_of_seq_compact h_seq, hω_attr⟩

/-- Combining dissipativity with `PaperLib.Dynamics.HasAsymptoticTails` on the absorbing set
yields a cocycle compact global attractor with compact union and nonempty fibers. -/
theorem exists_isCocycleCompactGlobalAttractor_of_hasAsymptoticTails
    {Y : Type*} [MetricSpace Y] [CompactSpace Y] [Nonempty Y]
    (σ : Flow ℝ Y) {φ : ℝ → lp (fun _ : ℤ ↦ ℝ) 2 → Y → lp (fun _ : ℤ ↦ ℝ) 2}
    (hφ : IsCocycle (lp (fun _ : ℤ ↦ ℝ) 2) σ φ)
    {K : Set (lp (fun _ : ℤ ↦ ℝ) 2)} (hK_bdd : Bornology.IsBounded K)
    (hK_abs : ∀ B : Set (lp (fun _ : ℤ ↦ ℝ) 2), Bornology.IsBounded B →
      ∃ L > 0, ∀ t ≥ L, ∀ u ∈ B, ∀ y : Y, φ t u y ∈ K)
    (htails : HasAsymptoticTails φ K) :
    ∃ I : Y → Set (lp (fun _ : ℤ ↦ ℝ) 2),
      IsCocycleCompactGlobalAttractor φ σ I ∧
      (∀ y, (I y).Nonempty) ∧
      IsCompact (⋃ y, I y) ∧
      ∀ M : Set (lp (fun _ : ℤ ↦ ℝ) 2), Bornology.IsBounded M →
        Tendsto (fun t ↦ ⨆ y : Y, hausdorffESemidist ((fun u ↦ φ t u y) '' M) (⋃ z, I z))
          atTop (𝓝 0) := by
  have hdiss : IsDissipativeCocycle φ := isDissipativeCocycle_iff.mpr ⟨K, hK_bdd, hK_abs⟩
  have hac : IsCocycleAsymptoticallyCompact φ σ :=
    isCocycleAsymptoticallyCompact_of_hasAsymptoticTails hφ hK_bdd hK_abs htails
  rcases exists_isCocycleCompactGlobalAttractor_of_isDissipative_of_isAsymptoticallyCompact
      σ hφ hdiss hac with ⟨I, hI, hI_ne, hI_compact, hI_attr⟩
  exact ⟨I, hI, hI_ne ⟨0⟩, hI_compact, hI_attr⟩

end AsymptoticCompactnessOfTails

end PaperLib.Dynamics

/-! ### Concrete $\ell^2(\mathbb{Z})$ compactness and asymptotic-tails witnesses -/

section Witnesses

open Set Filter Topology Bornology Metric

namespace PaperLib.lp

private lemma summable_inv_four_pow_natAbs :
    Summable fun i : ℤ ↦ ((4 : ℝ)⁻¹) ^ i.natAbs := by
  rw [summable_int_iff_summable_nat_and_neg]
  have hnat : Summable fun n : ℕ ↦ ((4 : ℝ)⁻¹) ^ n :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  refine ⟨hnat, ?_⟩
  simpa [Int.natAbs_neg, Int.natAbs_natCast] using hnat

private lemma sq_le_inv_four_pow_natAbs {x : lp (fun _ : ℤ ↦ ℝ) 2}
    (hx : ∀ i : ℤ, |x i| ≤ (2 : ℝ)⁻¹ ^ i.natAbs) (i : ℤ) :
    (x i) ^ 2 ≤ ((4 : ℝ)⁻¹) ^ i.natAbs := by
  calc
    (x i) ^ 2 = |x i| ^ 2 := (sq_abs (x i)).symm
    _ ≤ ((2 : ℝ)⁻¹ ^ i.natAbs) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hx i) 2
    _ = ((4 : ℝ)⁻¹) ^ i.natAbs := by
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num

/-- Positive witness: the Hilbert cube $\{x \in \ell^2(\mathbb{Z}) \mid \forall i,\, |x_i| \le
2^{-|i|}\}$ is compact in $\ell^2(\mathbb{Z})$. -/
theorem isCompact_hilbertCube_int :
    IsCompact {x : lp (fun _ : ℤ ↦ ℝ) 2 | ∀ i : ℤ, |x i| ≤ (2 : ℝ)⁻¹ ^ i.natAbs} := by
  let H : Set (lp (fun _ : ℤ ↦ ℝ) 2) :=
    {x : lp (fun _ : ℤ ↦ ℝ) 2 | ∀ i : ℤ, |x i| ≤ (2 : ℝ)⁻¹ ^ i.natAbs}
  have hH_eq : H = ⋂ i : ℤ, {x : lp (fun _ : ℤ ↦ ℝ) 2 | |x i| ≤ (2 : ℝ)⁻¹ ^ i.natAbs} := by
    ext x
    simp [H]
  have hH_closed : IsClosed H := by
    rw [hH_eq]
    refine isClosed_iInter fun i ↦ ?_
    have hcont : Continuous fun x : lp (fun _ : ℤ ↦ ℝ) 2 ↦ |x i| :=
      continuous_abs.comp (lp.evalCLM ℝ (fun _ : ℤ ↦ ℝ) 2 i).continuous
    exact isClosed_le hcont continuous_const
  change IsCompact H
  rw [← hH_closed.closure_eq, lp.isCompact_closure_int_iff]
  have hsum : Summable fun i : ℤ ↦ ((4 : ℝ)⁻¹) ^ i.natAbs := summable_inv_four_pow_natAbs
  constructor
  · let C : ℝ := ∑' i : ℤ, ((4 : ℝ)⁻¹) ^ i.natAbs
    refine Metric.isBounded_iff_subset_closedBall 0 |>.mpr ⟨Real.sqrt C, fun x hx ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hnorm_sq : ‖x‖ ^ 2 ≤ C := by
      rw [lp.norm_sq_eq_tsum]
      exact (lp.summable_sq x).tsum_le_tsum (sq_le_inv_four_pow_natAbs hx) hsum
    exact Real.le_sqrt_of_sq_le hnorm_sq
  · intro ε hε
    have htend : Tendsto (fun s : Finset ℤ ↦
        ∑' i : {i : ℤ // i ∉ s}, ((4 : ℝ)⁻¹) ^ i.1.natAbs) atTop (𝓝 0) :=
      tendsto_tsum_compl_atTop_zero fun i : ℤ ↦ ((4 : ℝ)⁻¹) ^ i.natAbs
    rcases (htend.eventually (gt_mem_nhds hε)).exists with ⟨s, hs⟩
    let N : ℕ := s.sup Int.natAbs + 1
    refine ⟨N, fun x hx ↦ ?_⟩
    have hsub_sum : Summable fun i : ℤ ↦ if N ≤ i.natAbs then ((4 : ℝ)⁻¹) ^ i.natAbs else 0 :=
      hsum.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity) fun i ↦ by
        split_ifs
        · exact le_rfl
        · positivity
    have hx_sub_sum : Summable fun i : ℤ ↦ if N ≤ i.natAbs then (x i) ^ 2 else 0 :=
      (lp.summable_sq x).of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity) fun i ↦ by
        split_ifs
        · exact le_rfl
        · exact sq_nonneg _
    have hle_tail : (∑' i : ℤ, if N ≤ i.natAbs then (x i) ^ 2 else 0) ≤
        ∑' i : ℤ, if N ≤ i.natAbs then ((4 : ℝ)⁻¹) ^ i.natAbs else 0 := by
      refine hx_sub_sum.tsum_le_tsum (fun i ↦ ?_) hsub_sum
      split_ifs
      · exact sq_le_inv_four_pow_natAbs hx i
      · exact le_rfl
    have h_dom_tail : (∑' i : ℤ, if N ≤ i.natAbs then ((4 : ℝ)⁻¹) ^ i.natAbs else 0) ≤
        ∑' i : {i : ℤ // i ∉ s}, ((4 : ℝ)⁻¹) ^ i.1.natAbs := by
      have h_eq_ite : (∑' i : {i : ℤ // i ∉ s}, ((4 : ℝ)⁻¹) ^ i.1.natAbs) =
          ∑' i : ℤ, if i ∈ s then 0 else ((4 : ℝ)⁻¹) ^ i.natAbs := by
        have hsub : (∑' i : {i : ℤ // i ∉ s}, ((4 : ℝ)⁻¹) ^ i.1.natAbs) =
            ∑' i : ((s : Set ℤ)ᶜ : Set ℤ), ((4 : ℝ)⁻¹) ^ i.1.natAbs := rfl
        rw [hsub, tsum_subtype ((s : Set ℤ)ᶜ) (fun i : ℤ ↦ ((4 : ℝ)⁻¹) ^ i.natAbs)]
        refine tsum_congr fun i ↦ ?_
        by_cases hi : i ∈ s <;> simp [hi]
      have h_ite_sum : Summable fun i : ℤ ↦ if i ∈ s then 0 else ((4 : ℝ)⁻¹) ^ i.natAbs :=
        hsum.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity) fun i ↦ by
          split_ifs
          · positivity
          · exact le_rfl
      rw [h_eq_ite]
      refine hsub_sum.tsum_le_tsum (fun i ↦ ?_) h_ite_sum
      by_cases hi : i ∈ s
      · have hnot : ¬ N ≤ i.natAbs :=
          not_le_of_gt (Nat.lt_succ_of_le (Finset.le_sup (f := Int.natAbs) hi))
        simp [hi, hnot]
      · by_cases hN : N ≤ i.natAbs <;> simp [hi, hN]
    exact hle_tail.trans_lt (h_dom_tail.trans_lt hs)

/-- The standard basis set $\{e_n \mid n \in \mathbb{Z}\}$ is bounded in $\ell^2(\mathbb{Z})$. -/
theorem isBounded_range_single_int :
    Bornology.IsBounded (Set.range fun n : ℤ ↦ lp.single (E := fun _ : ℤ ↦ ℝ) 2 n (1 : ℝ)) := by
  refine Metric.isBounded_iff_subset_closedBall 0 |>.mpr ⟨1, ?_⟩
  rintro _ ⟨n, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right, lp.norm_single (by norm_num)]
  norm_num

/-- Negative witness: the standard basis set $\{e_n \mid n \in \mathbb{Z}\}$ in
$\ell^2(\mathbb{Z})$ fails uniform tail decay and is not totally bounded. -/
theorem not_totallyBounded_range_single_int :
    ¬ TotallyBounded (Set.range fun n : ℤ ↦ lp.single (E := fun _ : ℤ ↦ ℝ) 2 n (1 : ℝ)) := by
  rw [lp.totallyBounded_int_iff]
  rintro ⟨_, htails⟩
  rcases htails (1 / 2) (by norm_num) with ⟨N, hN⟩
  have hsingle := hN (lp.single (E := fun _ : ℤ ↦ ℝ) 2 (N : ℤ) (1 : ℝ)) ⟨(N : ℤ), rfl⟩
  have hval : (∑' i : ℤ, if N ≤ i.natAbs then
      (lp.single (E := fun _ : ℤ ↦ ℝ) 2 (N : ℤ) (1 : ℝ) i) ^ 2 else 0) = 1 := by
    rw [tsum_eq_single (N : ℤ)]
    · simp [lp.single_apply]
    · intro i hi
      simp [lp.single_apply, Pi.single_eq_of_ne hi]
  linarith

/-- Negative witness: the standard basis set $\{e_n \mid n \in \mathbb{Z}\}$ does not have
compact closure in $\ell^2(\mathbb{Z})$. -/
theorem not_isCompact_closure_range_single_int :
    ¬ IsCompact (closure
      (Set.range fun n : ℤ ↦ lp.single (E := fun _ : ℤ ↦ ℝ) 2 n (1 : ℝ))) := by
  rw [isCompact_iff_totallyBounded_isComplete, and_iff_left isClosed_closure.isComplete,
    totallyBounded_closure]
  exact not_totallyBounded_range_single_int

end PaperLib.lp

namespace PaperLib.Dynamics

open _root_.Dynamics.Semigroup _root_.PaperLib.Dynamics.Semigroup

/-- Positive witness: for $\gamma > 0$, the exponential contraction cocycle over $Y = \mathrm{Unit}$
satisfies `PaperLib.Dynamics.HasAsymptoticTails` on every bounded subset
$K \subseteq \ell^2(\mathbb{Z})$. -/
theorem hasAsymptoticTails_expContractionFlow_unit {γ : ℝ} (hγ : 0 < γ)
    {K : Set (lp (fun _ : ℤ ↦ ℝ) 2)} (hK_bdd : Bornology.IsBounded K) :
    HasAsymptoticTails
      (fun t (u : lp (fun _ : ℤ ↦ ℝ) 2) (_ : Unit) ↦ expContractionFlow γ t u) K := by
  rw [hasAsymptoticTails_iff]
  intro ε hε
  rcases hK_bdd.exists_norm_le with ⟨R, hR⟩
  have hlim : Tendsto (fun t : ℝ ↦ (max R 0) ^ 2 * Real.exp (-(2 * γ) * t)) atTop (𝓝 0) :=
    tendsto_const_mul_exp_neg_mul_atTop_nhds_zero (by positivity) ((max R 0) ^ 2)
  rcases eventually_atTop.mp (hlim.eventually (gt_mem_nhds hε)) with ⟨T, hT⟩
  refine ⟨max T 1, lt_of_lt_of_le zero_lt_one (le_max_right T 1), 0, fun t ht v hv _ ↦ ?_⟩
  have hnorm_le :
      ‖expContractionFlow γ t v‖ ^ 2 ≤ (max R 0) ^ 2 * Real.exp (-(2 * γ) * t) := by
    rw [norm_expContractionFlow, mul_pow, mul_comm, ← Real.exp_nat_mul]
    have hexp_eq : ((2 : ℕ) : ℝ) * (-γ * t) = -(2 * γ) * t := by push_cast; ring
    rw [hexp_eq]
    have hv_R : ‖v‖ ≤ max R 0 := (hR v hv).trans (le_max_left R 0)
    have hv_sq : ‖v‖ ^ 2 ≤ (max R 0) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hv_R 2
    exact mul_le_mul_of_nonneg_right hv_sq (Real.exp_pos _).le
  have htsum_le : (∑' i : ℤ, if 0 ≤ i.natAbs then (expContractionFlow γ t v i) ^ 2 else 0) ≤
      ‖expContractionFlow γ t v‖ ^ 2 := by
    rw [lp.norm_sq_eq_tsum]
    refine le_of_eq (tsum_congr fun i ↦ ?_)
    simp
  exact htsum_le.trans_lt (hnorm_le.trans_lt (hT t ((le_max_left T 1).trans ht)))

/-- Negative witness: the stationary cocycle $(t, u, y) \mapsto u$ over $Y = \mathrm{Unit}$ fails
`PaperLib.Dynamics.HasAsymptoticTails` on the closed unit ball
$\overline{B}(0, 1) \subseteq \ell^2(\mathbb{Z})$. -/
theorem not_hasAsymptoticTails_const_unit_closedBall :
    ¬ HasAsymptoticTails (fun (_ : ℝ) (u : lp (fun _ : ℤ ↦ ℝ) 2) (_ : Unit) ↦ u)
      (Metric.closedBall (0 : lp (fun _ : ℤ ↦ ℝ) 2) 1) := by
  rw [hasAsymptoticTails_iff]
  push Not
  refine ⟨1 / 2, by norm_num, fun L _ k ↦
    ⟨L, le_rfl, lp.single (E := fun _ : ℤ ↦ ℝ) 2 (k : ℤ) (1 : ℝ), ?_, (), ?_⟩⟩
  · rw [Metric.mem_closedBall, dist_zero_right, lp.norm_single (by norm_num)]
    norm_num
  · have hval : (∑' i : ℤ, if k ≤ i.natAbs then
        (lp.single (E := fun _ : ℤ ↦ ℝ) 2 (k : ℤ) (1 : ℝ) i) ^ 2 else 0) = 1 := by
      rw [tsum_eq_single (k : ℤ)]
      · simp [lp.single_apply]
      · intro i hi
        simp [lp.single_apply, Pi.single_eq_of_ne hi]
    linarith

end PaperLib.Dynamics

end Witnesses
