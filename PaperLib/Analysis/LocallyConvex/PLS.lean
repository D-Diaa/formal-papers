module

public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import PaperLib.Analysis.LocallyConvex.SequentialWebConstructions
public import PaperLib.Analysis.LocallyConvex.StrictInductive.FinsuppRealization
public import TauCeti.Analysis.LocallyConvex.FinalTopology

import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.Topology.Algebra.IsUniformGroup.Defs
import PaperLib.Analysis.LocallyConvex.InductiveSeminorms
import PaperLib.Analysis.LocallyConvex.SilvaSpace

/-!
# DFS-Spaces, PLS-Spaces, and Tight Web Permanence

This module formalizes normed-space and Fréchet-space tight Robertson webs, **DFS-spaces**
(Silva spaces / duals of Fréchet–Schwartz spaces, defined as Hausdorff countable locally convex
inductive limits of sequences of real Banach spaces with compact connecting operators; `[Sil]`,
`[Kom, Sec. 4]`, `[Dom, Sec. 1]`), and **PLS-spaces** (projective limits of countable spectra of
DFS-spaces, characterized as closed linear subspaces of countable products of Hausdorff locally
convex DFS-spaces; `[Dom, Def. 1.1, p. 52]`), together with their completeness, convenience,
tight Robertson webs, and sequential webs.

## Main declarations

- `PaperLib.RobertsonWeb.ofNormedSpace`, `PaperLib.RobertsonWeb.ofNormedSpace_sets`,
  `PaperLib.RobertsonWeb.ofNormedSpace_isOrdered_and_isTight`,
  `PaperLib.RobertsonWeb.ofNormedSpace_isSequential`: the canonical dyadic closed-ball Robertson
  web on a real normed space, which is ordered and sequential, and tight when complete.
- `PaperLib.exists_layer_indep_tight_robertsonWeb_of_frechet`: layer-independent tight Robertson
  webs on Fréchet spaces.
- `PaperLib.IsDFSSpace`, `PaperLib.isDFSSpace_iff`, `PaperLib.IsDFSSpace.isTopologicalAddGroup`,
  `PaperLib.IsDFSSpace.continuousSMul`, `PaperLib.IsDFSSpace.locallyConvexSpace`,
  `PaperLib.IsDFSSpace.completeSpace`, `PaperLib.IsDFSSpace.convenientSpace`,
  `PaperLib.IsDFSSpace.exists_tight_robertsonWeb`, `PaperLib.IsDFSSpace.hasSequentialWeb`,
  `PaperLib.IsDFSSpace.isPLSSpace`: DFS-spaces and their completeness, convenience, ordered tight
  webs, sequential webs (via Silva step-lifting and sequentially retractive inductive limits),
  and inclusion in PLS-spaces.
- `PaperLib.IsPLSSpace`, `PaperLib.isPLSSpace_iff`, `PaperLib.IsPLSSpace.completeSpace`,
  `PaperLib.IsPLSSpace.convenientSpace`, `PaperLib.IsPLSSpace.exists_tight_robertsonWeb`,
  `PaperLib.IsPLSSpace.hasSequentialWeb_of_hasMackeyConvergenceCondition`: PLS-spaces, their
  completeness, convenience, ordered tight Robertson webs, and sequential webs under the Mackey
  convergence condition.
- `PaperLib.isDFSSpace_real`, `PaperLib.isPLSSpace_pi_nat_real`,
  `PaperLib.isDFSSpace_finsupp_nat_real`, `PaperLib.isPLSSpace_finsupp_nat_real`:
  finite-dimensional and infinite-dimensional non-metrizable witnesses on `ℝ`, `ℕ → ℝ`,
  and `ℕ →₀ ℝ`.

## References

- `[Sil]` J. Sebastião e Silva, *Su certe classi di spazi localmente convessi importanti per le
  applicazioni*, Rend. Mat. e Appl. (5) 14 (1955), 388–410.
- `[Kom]` H. Komatsu, *Projective and injective limits of weakly compact sequences of locally
  convex spaces*, J. Math. Soc. Japan 19 (1967), 366–383, DOI `10.2969/jmsj/01930366`.
- `[TG]` T. E. Gilsdorf, *Sequential webs, Mackey convergence and locally convex spaces*,
  Internat. J. Math. Math. Sci. 16 (1993), 473–484.
- `[Dom]` P. Domański, *Classical PLS-spaces: spaces of distributions, real analytic functions and
  their relatives*, Banach Center Publications 64 (2004), 51–70, DOI `10.4064/bc64-0-5`.
-/

public section

open Filter Function Set Topology
open scoped BigOperators Pointwise Uniformity

namespace PaperLib

section NormedSpaceWeb

/-- On any real normed space `X`, setting `sets k t = Metric.closedBall (0 : X) ((1 / 2 : ℝ) ^ k)`
defines an absolutely convex Robertson web. -/
@[expose] noncomputable def RobertsonWeb.ofNormedSpace (X : Type*) [NormedAddCommGroup X]
    [NormedSpace ℝ X] : RobertsonWeb X where
  sets k _ := Metric.closedBall (0 : X) ((1 / 2 : ℝ) ^ k)
  absConvex _ _ := ⟨balanced_closedBall_zero, convex_closedBall (0 : X) _⟩
  add_subset k _ _ := by
    rintro _ ⟨x, hx, y, hy, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hx hy ⊢
    calc ‖x + y‖ ≤ ‖x‖ + ‖y‖ := norm_add_le x y
      _ ≤ (1 / 2 : ℝ) ^ (k + 1) + (1 / 2 : ℝ) ^ (k + 1) := add_le_add hx hy
      _ = (1 / 2 : ℝ) ^ k := by rw [pow_succ']; ring
  absorbent_zero :=
    (absorbent_nhds_zero
      (Metric.closedBall_mem_nhds (0 : X) (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ 0))).mono
      (subset_iUnion (fun _ : ℕ ↦ Metric.closedBall (0 : X) ((1 / 2 : ℝ) ^ 0)) 0)
  absorbsIn_succ k _ x _ := by
    obtain ⟨r, hr_pos, hr⟩ :=
      (absorbent_iff_absorbsIn_univ.mp
        (absorbent_nhds_zero
          (Metric.closedBall_mem_nhds (0 : X)
            (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ (k + 1))))) x (mem_univ x)
    refine ⟨r, hr_pos, fun c hc ↦ ?_⟩
    obtain ⟨y, hy, hyx⟩ := hr c hc
    exact ⟨y, mem_iUnion.mpr ⟨0, hy⟩, hyx⟩

/-- Evaluation of `(RobertsonWeb.ofNormedSpace X).sets`. -/
@[simp, grind =] theorem RobertsonWeb.ofNormedSpace_sets (X : Type*) [NormedAddCommGroup X]
    [NormedSpace ℝ X] (k : ℕ) (t : Fin (k + 1) → ℕ) :
    (RobertsonWeb.ofNormedSpace X).sets k t = Metric.closedBall (0 : X) ((1 / 2 : ℝ) ^ k) :=
  rfl

/-- On any real Banach space `X`, `RobertsonWeb.ofNormedSpace X` is ordered and tight. -/
theorem RobertsonWeb.ofNormedSpace_isOrdered_and_isTight (X : Type*) [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] :
    (RobertsonWeb.ofNormedSpace X).IsOrdered ∧ (RobertsonWeb.ofNormedSpace X).IsTight := by
  refine ⟨fun _ _ _ _ ↦ Subset.rfl, fun s x hx ↦ ?_⟩
  have hnorm : ∀ n : ℕ, ‖x n‖ ≤ (1 / 2 : ℝ) ^ n := fun n ↦ by
    simpa [RobertsonWeb.strand_apply] using hx n
  have hgeom_base : Summable (fun r : ℕ ↦ (1 / 2 : ℝ) ^ r) :=
    summable_geometric_of_lt_one (by positivity) (by norm_num)
  have hsum_norm : ∀ m : ℕ, Summable (fun r : ℕ ↦ ‖x (m + r)‖) := fun m ↦ by
    refine (hgeom_base.mul_left ((1 / 2 : ℝ) ^ m)).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      fun r ↦ ?_
    rw [← pow_add]
    exact hnorm (m + r)
  refine ⟨fun m ↦ ∑' r : ℕ, x (m + r), fun m ↦ (hsum_norm m).of_norm.hasSum, fun k ↦ ?_⟩
  simp only [RobertsonWeb.strand_apply, RobertsonWeb.ofNormedSpace_sets, Metric.mem_closedBall,
    dist_zero_right]
  have hgeom : Summable (fun r : ℕ ↦ (1 / 2 : ℝ) ^ (k + 2) * (1 / 2 : ℝ) ^ r) :=
    hgeom_base.mul_left ((1 / 2 : ℝ) ^ (k + 2))
  calc ‖∑' r : ℕ, x (k + 2 + r)‖
      ≤ ∑' r : ℕ, ‖x (k + 2 + r)‖ := norm_tsum_le_tsum_norm (hsum_norm (k + 2))
    _ ≤ ∑' r : ℕ, ((1 / 2 : ℝ) ^ (k + 2) * (1 / 2 : ℝ) ^ r) := by
        refine Summable.tsum_le_tsum (fun r ↦ ?_) (hsum_norm (k + 2)) hgeom
        rw [← pow_add]
        exact hnorm (k + 2 + r)
    _ = (1 / 2 : ℝ) ^ (k + 2) * (1 - 1 / 2 : ℝ)⁻¹ := by
        rw [Summable.tsum_mul_left ((1 / 2 : ℝ) ^ (k + 2)) hgeom_base,
          tsum_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by positivity) (by norm_num)]
    _ ≤ (1 / 2 : ℝ) ^ k := by
        rw [pow_succ', pow_succ']
        nlinarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k by positivity]

/-- On any real normed space `X`, `RobertsonWeb.ofNormedSpace X` is sequential. -/
theorem RobertsonWeb.ofNormedSpace_isSequential (X : Type*) [NormedAddCommGroup X]
    [NormedSpace ℝ X] : (RobertsonWeb.ofNormedSpace X).IsSequential := by
  refine ⟨fun U hU s ↦ ?_, fun x hx ↦ ⟨fun _ ↦ 0, fun k ↦ ?_⟩⟩
  · obtain ⟨ε, hε, hball⟩ := Metric.nhds_basis_ball.mem_iff.mp hU
    obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
    exact ⟨K, (Metric.closedBall_subset_ball hK).trans hball⟩
  · exact eventually_atTop.mp
      (hx.eventually_mem
        (Metric.closedBall_mem_nhds (0 : X) (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ k)))

end NormedSpaceWeb

section FrechetWebAndHelpers

private lemma absConvex_half_smul_subset_pls {E : Type*} [AddCommGroup E] [Module ℝ E]
    {s : Set E} (hs : AbsConvex ℝ s) : (1 / 2 : ℝ) • s + (1 / 2 : ℝ) • s ⊆ s := by
  rintro _ ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
  exact hs.2 hx hy (by positivity) (by positivity) (by norm_num)

private lemma absConvex_inter_neg_pls {E : Type*} [AddCommGroup E] [Module ℝ E] {C : Set E}
    (hC0 : (0 : E) ∈ C) (hCc : Convex ℝ C) : AbsConvex ℝ (C ∩ -C) := by
  refine ⟨balanced_iff_smul_mem.mpr fun a ha x ⟨hx1, hx2⟩ ↦ ?_, hCc.inter hCc.neg⟩
  rw [Real.norm_eq_abs, abs_le] at ha
  rcases le_total 0 a with ha0 | ha0
  · refine ⟨?_, ?_⟩
    · simpa using hCc hx1 hC0 ha0 (sub_nonneg.mpr ha.2) (add_sub_cancel a 1)
    · rw [Set.mem_neg, ← smul_neg]
      simpa using hCc hx2 hC0 ha0 (sub_nonneg.mpr ha.2) (add_sub_cancel a 1)
  · have hneg0 : 0 ≤ -a := neg_nonneg.mpr ha0
    have hneg1 : -a ≤ 1 := by linarith
    refine ⟨?_, ?_⟩
    · have heq : a • x = (-a) • (-x) + (1 - (-a)) • (0 : E) := by simp [smul_neg]
      rw [heq]; exact hCc hx2 hC0 hneg0 (sub_nonneg.mpr hneg1) (add_sub_cancel (-a) 1)
    · rw [Set.mem_neg]
      have heq : -(a • x) = (-a) • x + (1 - (-a)) • (0 : E) := by simp [neg_smul]
      rw [heq]; exact hCc hx1 hC0 hneg0 (sub_nonneg.mpr hneg1) (add_sub_cancel (-a) 1)

private lemma exists_seq_absConvex_nhds_basis_pls {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [LocallyConvexSpace ℝ E] [FirstCountableTopology E] :
    ∃ V : ℕ → Set E, (∀ k, AbsConvex ℝ (V k)) ∧ (∀ k, V k ∈ 𝓝 (0 : E)) ∧
      (∀ k, V (k + 1) + V (k + 1) ⊆ V k) ∧ HasBasis (𝓝 (0 : E)) (fun _ : ℕ ↦ True) V := by
  obtain ⟨U, hU_basis, -⟩ := IsTopologicalAddGroup.exists_antitone_basis_nhds_zero E
  have hC_ex : ∀ k : ℕ, ∃ C : Set E, C ∈ 𝓝 (0 : E) ∧ Convex ℝ C ∧ C ⊆ U k := fun k ↦ by
    obtain ⟨C, ⟨hC1, hC2⟩, hC3⟩ :=
      (LocallyConvexSpace.convex_basis_zero ℝ E).mem_iff.mp (hU_basis.mem_of_mem trivial)
    exact ⟨C, hC1, hC2, hC3⟩
  choose C hC_mem hC_conv hC_sub using hC_ex
  let D : ℕ → Set E := fun k ↦ C k ∩ -C k
  have hD_abs : ∀ k, AbsConvex ℝ (D k) := fun k ↦
    absConvex_inter_neg_pls (mem_of_mem_nhds (hC_mem k)) (hC_conv k)
  have hD_mem : ∀ k, D k ∈ 𝓝 (0 : E) := fun k ↦
    inter_mem (hC_mem k) (continuous_neg.continuousAt.preimage_mem_nhds (by simpa using hC_mem k))
  let V : ℕ → Set E := Nat.rec (D 0) fun k prev ↦ (1 / 2 : ℝ) • (prev ∩ D (k + 1))
  have hV_abs : ∀ k, AbsConvex ℝ (V k) := Nat.rec (hD_abs 0) fun k ih ↦
    ⟨(ih.1.inter (hD_abs (k + 1)).1).smul (1 / 2), (ih.2.inter (hD_abs (k + 1)).2).smul (1 / 2)⟩
  have hV_mem : ∀ k, V k ∈ 𝓝 (0 : E) := Nat.rec (hD_mem 0) fun k ih ↦
    (set_smul_mem_nhds_zero_iff (by norm_num : (1 / 2 : ℝ) ≠ 0)).mpr (inter_mem ih (hD_mem (k + 1)))
  have hV_add : ∀ k, V (k + 1) + V (k + 1) ⊆ V k := fun k ↦
    (add_subset_add (smul_set_mono inter_subset_left)
      (smul_set_mono inter_subset_left)).trans (absConvex_half_smul_subset_pls (hV_abs k))
  have hV_sub_D : ∀ k, V k ⊆ D k := fun k ↦ by
    cases k with
    | zero => exact Subset.rfl
    | succ k =>
      refine (smul_set_mono inter_subset_right).trans ?_
      rintro _ ⟨y, hy, rfl⟩
      exact (hD_abs (k + 1)).1.smul_mem (by norm_num) hy
  refine ⟨V, hV_abs, hV_mem, hV_add, ⟨fun W ↦ ⟨fun hW ↦ ?_, fun ⟨k, _, hkW⟩ ↦
    mem_of_superset (hV_mem k) hkW⟩⟩⟩
  obtain ⟨k, hkW⟩ := hU_basis.mem_iff.mp hW
  exact ⟨k, trivial, (hV_sub_D k).trans (inter_subset_left.trans ((hC_sub k).trans hkW))⟩

private lemma finset_range_sum_mem_of_add_subset {E : Type*} [AddCommGroup E]
    {V : ℕ → Set E} (hV0 : ∀ k, (0 : E) ∈ V k) (hV_add : ∀ k, V (k + 1) + V (k + 1) ⊆ V k) :
    ∀ (d j : ℕ) (y : ℕ → E), (∀ r, y r ∈ V (j + 1 + r)) →
      ∑ r ∈ Finset.range d, y r ∈ V j := by
  intro d
  induction d with
  | zero => intro j _ _; simp [hV0 j]
  | succ d ih =>
    intro j y hy
    rw [Finset.sum_range_succ']
    have hy0 : y 0 ∈ V (j + 1) := by simpa using hy 0
    have htail : ∑ r ∈ Finset.range d, y (r + 1) ∈ V (j + 1) :=
      ih (j + 1) (fun r ↦ y (r + 1)) fun r ↦ by
        have hr := hy (r + 1)
        have hidx : j + 1 + (r + 1) = j + 1 + 1 + r := by omega
        rwa [hidx] at hr
    exact hV_add j (Set.add_mem_add htail hy0)

private lemma finset_sum_mem_of_disjoint_range {E : Type*} [AddCommGroup E]
    {V : ℕ → Set E} (hV0 : ∀ k, (0 : E) ∈ V k) (hV_add : ∀ k, V (k + 1) + V (k + 1) ⊆ V k)
    {K : ℕ} {z : ℕ → E} (hz : ∀ r, z r ∈ V r)
    {F : Finset ℕ} (hF : ∀ r ∈ F, K + 1 ≤ r) :
    ∑ r ∈ F, z r ∈ V K := by
  classical
  let N : ℕ := F.sup id + 1
  have hFN : ∀ r ∈ F, r - (K + 1) < N := fun r hr ↦ by
    have hle : r ≤ F.sup id := Finset.le_sup (f := id) hr
    omega
  let y : ℕ → E := fun j ↦ if (K + 1 + j) ∈ F then z (K + 1 + j) else 0
  have hy_mem : ∀ j, y j ∈ V (K + 1 + j) := fun j ↦ by
    dsimp only [y]
    split_ifs
    · exact hz (K + 1 + j)
    · exact hV0 (K + 1 + j)
  have hsum_eq : ∑ j ∈ Finset.range N, y j = ∑ r ∈ F, z r := by
    dsimp only [y]
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun j _ ↦ K + 1 + j) (fun j hj ↦ (Finset.mem_filter.mp hj).2)
      (fun j₁ _ j₂ _ h ↦ by omega) (fun r hr ↦ ⟨r - (K + 1), ?_, by have := hF r hr; omega⟩)
      (fun _ _ ↦ rfl)
    rw [Finset.mem_filter, Finset.mem_range]
    have hsub_add : K + 1 + (r - (K + 1)) = r := by have := hF r hr; omega
    exact ⟨hFN r hr, by rwa [hsub_add]⟩
  rw [← hsum_eq]
  exact finset_range_sum_mem_of_add_subset hV0 hV_add N K y hy_mem

/-- Every Fréchet locally convex real space (complete, first-countable, uniform additive group,
locally convex) admits a layer-independent tight Robertson web. -/
theorem exists_layer_indep_tight_robertsonWeb_of_frechet {E : Type*} [AddCommGroup E]
    [Module ℝ E] [UniformSpace E] [IsUniformAddGroup E] [ContinuousSMul ℝ E]
    [LocallyConvexSpace ℝ E] [CompleteSpace E] [FirstCountableTopology E] :
    ∃ W : RobertsonWeb E, (∀ k r s, W.sets k r = W.sets k s) ∧ W.IsTight := by
  classical
  obtain ⟨V, hV_abs, hV_mem, hV_add, hV_basis⟩ := exists_seq_absConvex_nhds_basis_pls (E := E)
  have hV0 : ∀ k, (0 : E) ∈ V k := fun k ↦ mem_of_mem_nhds (hV_mem k)
  have hV_anti : Antitone V := antitone_nat_of_succ_le fun j y hy ↦ by
    simpa [hV0 (j + 1)] using hV_add j (Set.add_mem_add hy (hV0 (j + 1)))
  let W : RobertsonWeb E :=
    { sets := fun k _ ↦ V k
      absConvex := fun k _ ↦ hV_abs k
      add_subset := fun k _ _ ↦ hV_add k
      absorbent_zero := (absorbent_nhds_zero (hV_mem 0)).mono
        (subset_iUnion (fun _ : ℕ ↦ V 0) 0)
      absorbsIn_succ := fun k _ x _ ↦ by
        obtain ⟨r, hr_pos, hr⟩ :=
          (absorbent_iff_absorbsIn_univ.mp (absorbent_nhds_zero (hV_mem (k + 1)))) x (mem_univ x)
        refine ⟨r, hr_pos, fun c hc ↦ ?_⟩
        obtain ⟨y, hy, hyx⟩ := hr c hc
        exact ⟨y, mem_iUnion.mpr ⟨0, hy⟩, hyx⟩ }
  refine ⟨W, fun _ _ _ ↦ rfl, fun s x hx ↦ ?_⟩
  have hxV : ∀ k, x k ∈ V k := fun k ↦ hx k
  have hhasSum : ∀ m : ℕ, ∃ vm : E, HasSum (fun r : ℕ ↦ x (m + r)) vm := fun m ↦ by
    have hcauchy : CauchySeq (fun F : Finset ℕ ↦ ∑ r ∈ F, x (m + r)) := by
      rw [CauchySeq, cauchy_iff]
      refine ⟨by infer_instance, fun U hU ↦ ?_⟩
      rw [uniformity_eq_comap_nhds_zero, Filter.mem_comap] at hU
      rcases hU with ⟨U₀, hU₀, hU₀_sub⟩
      obtain ⟨K, _, hKV⟩ := hV_basis.mem_iff.mp hU₀
      let s₀ : Finset ℕ := Finset.range (K + 2)
      refine ⟨(fun F : Finset ℕ ↦ ∑ r ∈ F, x (m + r)) '' {F : Finset ℕ | s₀ ⊆ F},
        Filter.image_mem_map (Filter.mem_atTop s₀), ?_⟩
      rintro ⟨y₁, y₂⟩ ⟨⟨F₁, hF₁, rfl⟩, ⟨F₂, hF₂, rfl⟩⟩
      refine hU₀_sub (hKV ?_)
      have hsplit : (∑ r ∈ F₂, x (m + r)) - (∑ r ∈ F₁, x (m + r)) =
          (∑ r ∈ F₂ \ s₀, x (m + r)) + -(∑ r ∈ F₁ \ s₀, x (m + r)) := by
        rw [← Finset.sum_sdiff hF₂, ← Finset.sum_sdiff hF₁]
        abel
      dsimp only
      rw [hsplit]
      have hmem₁ : ∑ r ∈ F₁ \ s₀, x (m + r) ∈ V (K + 1) :=
        finset_sum_mem_of_disjoint_range hV0 hV_add
          (fun r ↦ hV_anti (by omega) (hxV (m + r)))
          (fun r hr ↦ by
            have hnot : r ∉ s₀ := (Finset.mem_sdiff.mp hr).2
            simp only [s₀, Finset.mem_range, not_lt] at hnot
            exact hnot)
      have hmem₂ : ∑ r ∈ F₂ \ s₀, x (m + r) ∈ V (K + 1) :=
        finset_sum_mem_of_disjoint_range hV0 hV_add
          (fun r ↦ hV_anti (by omega) (hxV (m + r)))
          (fun r hr ↦ by
            have hnot : r ∉ s₀ := (Finset.mem_sdiff.mp hr).2
            simp only [s₀, Finset.mem_range, not_lt] at hnot
            exact hnot)
      have hneg₁ : -(∑ r ∈ F₁ \ s₀, x (m + r)) ∈ V (K + 1) := by
        simpa using (hV_abs (K + 1)).1.smul_mem (a := (-1 : ℝ)) (by simp) hmem₁
      exact hV_add K (Set.add_mem_add hmem₂ hneg₁)
    exact cauchySeq_tendsto_of_complete hcauchy
  choose v hv using hhasSum
  refine ⟨v, hv, fun k ↦ ?_⟩
  have hcl : v (k + 2) ∈ closure (V (k + 1)) :=
    mem_closure_of_tendsto (hv (k + 2)).tendsto_sum_nat
      (Eventually.of_forall fun n ↦ finset_range_sum_mem_of_add_subset hV0 hV_add n (k + 1)
        (fun r ↦ x (k + 2 + r)) fun r ↦ by
          have hidx : k + 1 + 1 + r = k + 2 + r := by omega
          rw [hidx]; exact hxV (k + 2 + r))
  have hnhds : v (k + 2) +ᵥ V (k + 1) ∈ 𝓝 (v (k + 2)) := by
    simpa using vadd_mem_nhds_vadd (v (k + 2)) (hV_mem (k + 1))
  obtain ⟨_, ⟨a, ha, rfl⟩, hya⟩ := mem_closure_iff_nhds.mp hcl _ hnhds
  dsimp only at hya
  have hnega : -a ∈ V (k + 1) := by
    simpa using (hV_abs (k + 1)).1.smul_mem (a := (-1 : ℝ)) (by simp) ha
  have heq : v (k + 2) = (v (k + 2) + a) + (-a) := by abel
  rw [heq]
  exact hV_add k (Set.add_mem_add hya hnega)

private def robertsonWebMapCLE {E F : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] (e : E ≃L[ℝ] F) (W : RobertsonWeb E) :
    RobertsonWeb F where
  sets k t := e '' W.sets k t
  absConvex k t :=
    ⟨fun c hc _ ⟨_, ⟨y, hy, rfl⟩, hcy⟩ ↦
        ⟨c • y, (W.absConvex k t).1.smul_mem hc hy, by dsimp only at hcy; rw [← hcy, e.map_smul]⟩,
      (W.absConvex k t).2.linear_image e.toLinearMap⟩
  add_subset k t n _ := fun ⟨_, ⟨x₁, hx₁, h₁⟩, _, ⟨x₂, hx₂, h₂⟩, hadd⟩ ↦
    ⟨x₁ + x₂, W.add_subset k t n (Set.add_mem_add hx₁ hx₂),
      by dsimp only at h₁ h₂ hadd; rw [← hadd, ← h₁, ← h₂, map_add]⟩
  absorbent_zero x := by
    obtain ⟨r, hr_pos, hr⟩ :=
      (absorbent_iff_absorbsIn_univ.mp W.absorbent_zero) (e.symm x) (mem_univ (e.symm x))
    refine Absorbs.of_norm ⟨r, fun c hc z hz ↦ ?_⟩
    rw [mem_singleton_iff.mp hz]
    obtain ⟨y, hy, hyx⟩ := hr c hc
    dsimp only at hyx
    obtain ⟨n₀, hn₀⟩ := mem_iUnion.mp hy
    refine ⟨e y, mem_iUnion.mpr ⟨n₀, mem_image_of_mem _ hn₀⟩, ?_⟩
    change c • e y = x
    rw [← e.map_smul, hyx, e.apply_symm_apply]
  absorbsIn_succ k t x hx := by
    rcases hx with ⟨y, hy, rfl⟩
    obtain ⟨r, hr_pos, hr⟩ := W.absorbsIn_succ k t y hy
    refine ⟨r, hr_pos, fun c hc ↦ ?_⟩
    obtain ⟨z, hz, hzy⟩ := hr c hc
    dsimp only at hzy
    obtain ⟨n, hn⟩ := mem_iUnion.mp hz
    exact ⟨e z, mem_iUnion.mpr ⟨n, mem_image_of_mem _ hn⟩,
      (e.map_smul c z).symm.trans (congrArg e hzy)⟩

private lemma robertsonWebMapCLE_isOrdered {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    (e : E ≃L[ℝ] F) {W : RobertsonWeb E} (hW : W.IsOrdered) :
    (robertsonWebMapCLE e W).IsOrdered :=
  fun k r s hrs ↦ image_mono (hW k r s hrs)

private lemma robertsonWebMapCLE_isTight {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    (e : E ≃L[ℝ] F) {W : RobertsonWeb E} (hW : W.IsTight) :
    (robertsonWebMapCLE e W).IsTight := by
  intro s y hy
  have hy_pre : ∀ k, e.symm (y k) ∈ W.strand s k := fun k ↦ by
    rcases hy k with ⟨x, hx, hxy⟩
    rw [← hxy, e.symm_apply_apply]
    exact hx
  obtain ⟨v, hv_sum, hv_mem⟩ := hW s (fun k ↦ e.symm (y k)) hy_pre
  refine ⟨fun m ↦ e (v m), fun m ↦ ?_, fun k ↦ ⟨v (k + 2), hv_mem k, rfl⟩⟩
  simpa [Function.comp_def, e.apply_symm_apply] using
    (hv_sum m).map e.toAddMonoidHom e.continuous

private lemma mem_sets_cast_pls {E : Type*} (S : ∀ k : ℕ, (Fin (k + 1) → ℕ) → Set E)
    {k₁ k₂ : ℕ} (hk : k₁ = k₂) {f₁ : Fin (k₁ + 1) → ℕ} {f₂ : Fin (k₂ + 1) → ℕ}
    (hf : ∀ (i : ℕ) (h₁ : i < k₁ + 1) (h₂ : i < k₂ + 1), f₁ ⟨i, h₁⟩ = f₂ ⟨i, h₂⟩)
    {x : E} (hx : x ∈ S k₁ f₁) : x ∈ S k₂ f₂ := by
  subst hk
  have hfeq : f₁ = f₂ := funext fun ⟨i, hi⟩ ↦ hf i hi hi
  rwa [← hfeq]

private def robertsonWebPiNatOrdered {E : ℕ → Type*} [∀ j, AddCommGroup (E j)]
    [∀ j, Module ℝ (E j)] [∀ j, TopologicalSpace (E j)] (W : ∀ j : ℕ, RobertsonWeb (E j))
    (hW_ord : ∀ j, (W j).IsOrdered) : RobertsonWeb (∀ j : ℕ, E j) where
  sets k t := {x : ∀ j : ℕ, E j | ∀ (j : ℕ) (hj : j ≤ k),
    x j ∈ (W j).sets (k - j) (fun i : Fin (k - j + 1) ↦ t ⟨j + i.1, by omega⟩)}
  absConvex k t :=
    ⟨balanced_iff_smul_mem.mpr fun c hc x hx j hj ↦
        ((W j).absConvex (k - j) _).1.smul_mem hc (hx j hj),
      fun x hx y hy a b ha hb hab j hj ↦
        ((W j).absConvex (k - j) _).2 (hx j hj) (hy j hj) ha hb hab⟩
  add_subset k t n := by
    rintro _ ⟨x, hx, y, hy, rfl⟩ j hj
    let t_j : Fin (k - j + 1) → ℕ := fun i ↦ t ⟨j + i.1, by omega⟩
    let s_j : Fin (k + 1 - j + 1) → ℕ :=
      fun i ↦ Fin.snoc (α := fun _ ↦ ℕ) t n ⟨j + i.1, by omega⟩
    have hmem : ∀ {z : ∀ m : ℕ, E m},
        z j ∈ (W j).sets (k + 1 - j) s_j →
        z j ∈ (W j).sets ((k - j) + 1) (Fin.snoc (α := fun _ ↦ ℕ) t_j n) :=
      fun {z} hz ↦ mem_sets_cast_pls (W j).sets (by omega) (fun i _ h₂ ↦ by
        rcases lt_or_eq_of_le (Nat.le_of_lt_succ h₂) with hi | hi
        · have hfin : (⟨j + i, by omega⟩ : Fin (k + 2)) = Fin.castSucc ⟨j + i, by omega⟩ := rfl
          have hcast : (⟨i, h₂⟩ : Fin (k - j + 1 + 1)) = Fin.castSucc ⟨i, hi⟩ := rfl
          dsimp only [s_j]
          rw [hfin, Fin.snoc_castSucc (α := fun _ ↦ ℕ), hcast,
            Fin.snoc_castSucc (α := fun _ ↦ ℕ)]
        · have hlast2 : (⟨j + i, by omega⟩ : Fin (k + 2)) = Fin.last (k + 1) :=
            Fin.ext (by change j + i = k + 1; omega)
          have hlast : (⟨i, h₂⟩ : Fin (k - j + 1 + 1)) = Fin.last (k - j + 1) := Fin.ext hi
          dsimp only [s_j]
          rw [hlast2, Fin.snoc_last (α := fun _ ↦ ℕ), hlast, Fin.snoc_last (α := fun _ ↦ ℕ)]) hz
    exact (W j).add_subset (k - j) t_j n
      (Set.add_mem_add (hmem (hx j (by omega))) (hmem (hy j (by omega))))
  absorbent_zero x := by
    obtain ⟨r, hr_pos, hr⟩ :=
      (absorbent_iff_absorbsIn_univ.mp (W 0).absorbent_zero) (x 0) (mem_univ (x 0))
    refine Absorbs.of_norm ⟨r, fun c hc z hz ↦ ?_⟩
    rw [mem_singleton_iff.mp hz]
    obtain ⟨y₀, hy₀, hy₀_eq⟩ := hr c hc
    dsimp only at hy₀_eq
    obtain ⟨m₀, hm₀⟩ := mem_iUnion.mp hy₀
    have hc0 : c ≠ 0 := norm_pos_iff.mp (hr_pos.trans_le hc)
    let y : ∀ j : ℕ, E j := fun j ↦ if h : j = 0 then h ▸ y₀ else c⁻¹ • x j
    refine ⟨y, mem_iUnion.mpr ⟨m₀, fun j hj ↦ ?_⟩, ?_⟩
    · obtain rfl : j = 0 := by omega
      simp only [y, ↓reduceDIte]
      exact mem_sets_cast_pls (W 0).sets (by omega)
        (fun i _ _ ↦ by
          obtain rfl : i = 0 := by omega
          rfl) hm₀
    · ext j
      rcases eq_or_ne j 0 with rfl | hj0
      · simp [y, hy₀_eq]
      · simp [y, hj0, smul_smul, mul_inv_cancel₀ hc0, one_smul]
  absorbsIn_succ k t x hx := by
    have hr₁_ex : ∀ j : Fin (k + 1), ∃ r : ℝ, 0 < r ∧ ∀ c : ℝ, r ≤ ‖c‖ →
        x j.1 ∈ c • (⋃ m : ℕ, (W j.1).sets ((k - j.1) + 1)
          (Fin.snoc (fun i : Fin (k - j.1 + 1) ↦ t ⟨j.1 + i.1, by omega⟩) m)) :=
      fun j ↦ (W j.1).absorbsIn_succ (k - j.1) _ (x j.1) (hx j.1 (by omega))
    choose r₁ hr₁_pos hr₁ using hr₁_ex
    obtain ⟨r₂, hr₂_pos, hr₂⟩ := (absorbent_iff_absorbsIn_univ.mp (W (k + 1)).absorbent_zero)
      (x (k + 1)) (mem_univ (x (k + 1)))
    let r : ℝ := 1 + r₂ + ∑ j : Fin (k + 1), r₁ j
    have hr_pos : 0 < r := by
      have : 0 ≤ ∑ j : Fin (k + 1), r₁ j := Finset.sum_nonneg fun j _ ↦ (hr₁_pos j).le
      linarith
    refine ⟨r, hr_pos, fun c hc ↦ ?_⟩
    have hc0 : c ≠ 0 := norm_pos_iff.mp (hr_pos.trans_le hc)
    have hm₁_ex : ∀ j : Fin (k + 1), ∃ m : ℕ,
        c⁻¹ • x j.1 ∈ (W j.1).sets ((k - j.1) + 1)
          (Fin.snoc (fun i : Fin (k - j.1 + 1) ↦ t ⟨j.1 + i.1, by omega⟩) m) :=
      fun j ↦ by
        have hle : r₁ j ≤ ‖c‖ := by
          have := Finset.single_le_sum (fun i _ ↦ (hr₁_pos i).le) (Finset.mem_univ j)
          linarith
        obtain ⟨z, hz, hzx⟩ := hr₁ j c hle
        dsimp only at hzx
        obtain ⟨m, hm⟩ := mem_iUnion.mp hz
        exact ⟨m, by rwa [← hzx, inv_smul_smul₀ hc0]⟩
    choose m₁ hm₁ using hm₁_ex
    obtain ⟨z₂, hz₂, hz₂x⟩ := hr₂ c (by
      have : 0 ≤ ∑ j : Fin (k + 1), r₁ j := Finset.sum_nonneg fun j _ ↦ (hr₁_pos j).le
      linarith)
    dsimp only at hz₂x
    obtain ⟨m₂, hm₂⟩ := mem_iUnion.mp hz₂
    have hz₂_inv : c⁻¹ • x (k + 1) ∈ (W (k + 1)).sets 0 (fun _ ↦ m₂) := by
      rwa [← hz₂x, inv_smul_smul₀ hc0]
    let n : ℕ := max m₂ (Finset.univ.sup m₁)
    refine ⟨c⁻¹ • x, mem_iUnion.mpr ⟨n, fun j hj ↦ ?_⟩, smul_inv_smul₀ hc0 x⟩
    rcases eq_or_lt_of_le hj with rfl | hj_lt
    · have hm₂_le : (fun _ : Fin 1 ↦ m₂) ≤ (fun _ : Fin 1 ↦ n) := fun _ ↦ le_max_left m₂ _
      exact mem_sets_cast_pls (W (k + 1)).sets (by omega) (fun i _ _ ↦ by
        obtain rfl : i = 0 := by omega
        have hlast : (⟨k + 1 + 0, by omega⟩ : Fin (k + 2)) = Fin.last (k + 1) := Fin.ext rfl
        rw [hlast, Fin.snoc_last (α := fun _ ↦ ℕ)])
        ((hW_ord (k + 1) 0 (fun _ ↦ m₂) (fun _ ↦ n) hm₂_le) hz₂_inv)
    · have hk_eq : k - (⟨j, hj_lt⟩ : Fin (k + 1)).1 + 1 = k + 1 - j := by dsimp only; omega
      let f₁ : Fin (k - j + 1 + 1) → ℕ :=
        Fin.snoc (α := fun _ ↦ ℕ) (fun r : Fin (k - j + 1) ↦ t ⟨j + r.1, by omega⟩)
          (m₁ ⟨j, hj_lt⟩)
      let f₂ : Fin (k - j + 1 + 1) → ℕ := fun i ↦ Fin.snoc (α := fun _ ↦ ℕ) t n ⟨j + i.1, by omega⟩
      have hm₁_le : f₁ ≤ f₂ := fun i ↦ by
        rcases lt_or_eq_of_le (Nat.le_of_lt_succ i.2) with hi | hi
        · have hi1 : j + i.1 < k + 1 := by omega
          have h1 : f₁ i = t ⟨j + i.1, hi1⟩ := by
            have hcast : i = Fin.castSucc ⟨i.1, hi⟩ := Fin.ext rfl
            dsimp only [f₁]
            conv_lhs => rw [hcast, Fin.snoc_castSucc (α := fun _ ↦ ℕ)]
          have h2 : f₂ i = t ⟨j + i.1, hi1⟩ := by
            have hfin : (⟨j + i.1, by omega⟩ : Fin (k + 2)) = Fin.castSucc ⟨j + i.1, hi1⟩ := rfl
            dsimp only [f₂]; rw [hfin, Fin.snoc_castSucc (α := fun _ ↦ ℕ)]
          rw [h1, h2]
        · have h1 : f₁ i = m₁ ⟨j, hj_lt⟩ := by
            have hlast : i = Fin.last (k - j + 1) := Fin.ext hi
            dsimp only [f₁]; conv_lhs => rw [hlast, Fin.snoc_last (α := fun _ ↦ ℕ)]
          have h2 : f₂ i = n := by
            have hlast2 : (⟨j + i.1, by omega⟩ : Fin (k + 2)) = Fin.last (k + 1) :=
              Fin.ext (by change j + i.1 = k + 1; omega)
            dsimp only [f₂]; rw [hlast2, Fin.snoc_last (α := fun _ ↦ ℕ)]
          rw [h1, h2]
          exact (Finset.le_sup (f := m₁) (Finset.mem_univ ⟨j, hj_lt⟩)).trans (le_max_right m₂ _)
      exact mem_sets_cast_pls (W j).sets hk_eq (fun i _ _ ↦ rfl)
        ((hW_ord j (k - j + 1) f₁ f₂ hm₁_le) (hm₁ ⟨j, hj_lt⟩))

private lemma robertsonWebPiNatOrdered_isOrdered {E : ℕ → Type*} [∀ j, AddCommGroup (E j)]
    [∀ j, Module ℝ (E j)] [∀ j, TopologicalSpace (E j)] (W : ∀ j : ℕ, RobertsonWeb (E j))
    (hW_ord : ∀ j, (W j).IsOrdered) :
    (robertsonWebPiNatOrdered W hW_ord).IsOrdered := fun k r s hrs x hx j hj ↦
  hW_ord j (k - j) _ _ (fun i ↦ hrs ⟨j + i.1, by omega⟩) (hx j hj)

private lemma robertsonWebPiNatOrdered_isTight {E : ℕ → Type*} [∀ j, AddCommGroup (E j)]
    [∀ j, Module ℝ (E j)] [∀ j, TopologicalSpace (E j)] [∀ j, IsTopologicalAddGroup (E j)]
    {W : ∀ j : ℕ, RobertsonWeb (E j)} (hW_ord : ∀ j, (W j).IsOrdered)
    (hW : ∀ j, (W j).IsTight) :
    (robertsonWebPiNatOrdered W hW_ord).IsTight := by
  intro s x hx
  have hcoord : ∀ j : ℕ, ∃ v_j : ℕ → E j,
      (∀ m, HasSum (fun r ↦ x (j + (m + r)) j) (v_j m)) ∧
        ∀ d : ℕ, v_j (d + 2) ∈ (W j).strand (fun i ↦ s (j + i)) d := fun j ↦ by
    refine hW j (fun i ↦ s (j + i)) (fun d ↦ x (j + d) j) fun d ↦ ?_
    exact mem_sets_cast_pls (W j).sets (by omega)
      (f₂ := fun i ↦ s (j + i.1)) (fun i _ _ ↦ rfl) (hx (j + d) j (by omega))
  choose v_j hv_sum hv_mem using hcoord
  let v : ℕ → (∀ j : ℕ, E j) := fun m j ↦
    if j ≤ m then v_j j (m - j) else (∑ r ∈ Finset.range (j - m), x (m + r) j) + v_j j 0
  have hpi : ∀ (f : ℕ → ∀ j, E j) (g : ∀ j, E j),
      HasSum f g ↔ ∀ j, HasSum (fun r ↦ f r j) (g j) := fun f g ↦ by
    simp only [HasSum, tendsto_pi_nhds, Finset.sum_apply]
  refine ⟨v, fun m ↦ (hpi _ _).mpr fun j ↦ ?_, fun k j hj ↦ ?_⟩
  · by_cases hjm : j ≤ m
    · simp only [v, ite_eq_left hjm]
      have hidx : ∀ r, m + r = j + (m - j + r) := fun r ↦ by omega
      simp_rw [hidx]
      exact hv_sum j (m - j)
    · simp only [v, ite_eq_right hjm]
      rw [add_comm, ← hasSum_nat_add_iff (j - m)]
      have hidx : ∀ r, m + (r + (j - m)) = j + (0 + r) := fun r ↦ by omega
      simp_rw [hidx]
      exact hv_sum j 0
  · have hjk2 : j ≤ k + 2 := by omega
    simp only [v, ite_eq_left hjk2]
    have hidx : k + 2 - j = (k - j) + 2 := by omega
    rw [hidx]
    exact mem_sets_cast_pls (W j).sets (by omega)
      (f₂ := fun i ↦ s (j + i.1)) (fun i _ _ ↦ rfl) (hv_mem j (k - j))

private lemma comapSubmodule_isOrdered {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] {W : RobertsonWeb E} (hW : W.IsOrdered) (L : Submodule ℝ E) :
    (W.comapSubmodule L).IsOrdered :=
  fun k r s hrs ↦ preimage_mono (hW k r s hrs)

private lemma completeSpace_of_isClosedEmbedding_addMonoidHom {E F : Type*}
    [AddCommGroup E] [UniformSpace E] [IsUniformAddGroup E]
    [AddCommGroup F] [UniformSpace F] [IsUniformAddGroup F] [CompleteSpace F]
    (f : E →+ F) (hf_cont : Continuous f) (hf_emb : Topology.IsClosedEmbedding f) :
    CompleteSpace E := by
  have _ : UniformContinuous f := uniformContinuous_of_continuousAt_zero f hf_cont.continuousAt
  have hui : IsUniformInducing f := AddMonoidHom.isUniformInducing_of_isInducing hf_emb.isInducing
  exact (completeSpace_iff_isComplete_range hui).mpr hf_emb.isClosed_range.isComplete

end FrechetWebAndHelpers

section DFSSpace

universe u

/-- A real topological vector space `D` is a **DFS-space** (`IsDFSSpace D`, Silva space / strong
dual of a Fréchet–Schwartz space) if `D` is Hausdorff and is the locally convex inductive limit
(`TauCeti.finalLocallyConvexTopology`) of a sequence of real Banach spaces `(B n)` with compact
connecting operators `T n : B n →L[ℝ] B (n + 1)` (`[Sil]`, `[Kom, Sec. 4]`, `[Dom, Sec. 1]`). -/
class IsDFSSpace (D : Type u) [AddCommGroup D] [Module ℝ D] [tD : TopologicalSpace D] : Prop where
  /-- Every DFS-space is Hausdorff (`T2Space`). -/
  t2Space : T2Space D
  /-- Representation of `D` as a countable compact locally convex inductive limit of Banach
  spaces. -/
  exists_compactInductiveLimit :
    ∃ (B : ℕ → Type u) (_ : ∀ n, NormedAddCommGroup (B n))
      (_ : ∀ n, NormedSpace ℝ (B n)) (_ : ∀ n, CompleteSpace (B n))
      (T : ∀ n, B n →L[ℝ] B (n + 1)) (ι : ∀ n, B n →L[ℝ] D),
      (∀ n, IsCompactOperator (T n)) ∧
      (∀ n, (ι (n + 1)).comp (T n) = ι n) ∧
      (⋃ n : ℕ, Set.range (ι n)) = Set.univ ∧
      tD = TauCeti.finalLocallyConvexTopology (fun n ↦ (ι n).toLinearMap)

/-- Characterization of `IsDFSSpace D`. -/
theorem isDFSSpace_iff {D : Type u} [AddCommGroup D] [Module ℝ D] [tD : TopologicalSpace D] :
    IsDFSSpace D ↔
      T2Space D ∧
      ∃ (B : ℕ → Type u) (_ : ∀ n, NormedAddCommGroup (B n))
        (_ : ∀ n, NormedSpace ℝ (B n)) (_ : ∀ n, CompleteSpace (B n))
        (T : ∀ n, B n →L[ℝ] B (n + 1)) (ι : ∀ n, B n →L[ℝ] D),
        (∀ n, IsCompactOperator (T n)) ∧
        (∀ n, (ι (n + 1)).comp (T n) = ι n) ∧
        (⋃ n : ℕ, Set.range (ι n)) = Set.univ ∧
        tD = TauCeti.finalLocallyConvexTopology (fun n ↦ (ι n).toLinearMap) :=
  ⟨fun h ↦ ⟨h.t2Space, h.exists_compactInductiveLimit⟩, fun ⟨ht2, h⟩ ↦ ⟨ht2, h⟩⟩

/-- Every DFS-space is a topological additive group. -/
theorem IsDFSSpace.isTopologicalAddGroup {D : Type*} [AddCommGroup D] [Module ℝ D]
    [tD : TopologicalSpace D] [hD : IsDFSSpace D] : IsTopologicalAddGroup D := by
  obtain ⟨_, _, _, _, _, ι, _, _, _, htD⟩ := hD.exists_compactInductiveLimit
  rw [htD]; infer_instance

/-- Scalar multiplication by `ℝ` is continuous on every DFS-space. -/
theorem IsDFSSpace.continuousSMul {D : Type*} [AddCommGroup D] [Module ℝ D]
    [tD : TopologicalSpace D] [hD : IsDFSSpace D] : ContinuousSMul ℝ D := by
  obtain ⟨_, _, _, _, _, ι, _, _, _, htD⟩ := hD.exists_compactInductiveLimit
  rw [htD]; infer_instance

/-- Every DFS-space is locally convex over `ℝ`. -/
theorem IsDFSSpace.locallyConvexSpace {D : Type*} [AddCommGroup D] [Module ℝ D]
    [tD : TopologicalSpace D] [hD : IsDFSSpace D] : LocallyConvexSpace ℝ D := by
  obtain ⟨_, _, _, _, _, ι, _, _, _, htD⟩ := hD.exists_compactInductiveLimit
  rw [htD]; infer_instance

private lemma nhds_zero_of_finalLocallyConvexTopology {D : Type*} [AddCommGroup D] [Module ℝ D]
    [tD : TopologicalSpace D]
    {B : ℕ → Type*} [∀ n, NormedAddCommGroup (B n)] [∀ n, NormedSpace ℝ (B n)]
    (ι : ∀ n, B n →L[ℝ] D) (hcov : (⋃ n : ℕ, Set.range (ι n)) = Set.univ)
    (htD : tD = TauCeti.finalLocallyConvexTopology (fun n ↦ (ι n).toLinearMap))
    {V : Set D} (hV_abs : AbsConvex ℝ V) (hV_pre : ∀ n, ι n ⁻¹' V ∈ 𝓝 (0 : B n)) :
    V ∈ 𝓝 (0 : D) := by
  have hV_absorbent : Absorbent ℝ V := fun x ↦ by
    obtain ⟨n, y, rfl⟩ := mem_iUnion.mp (hcov.symm ▸ mem_univ x)
    obtain ⟨r, _, hr⟩ := (absorbent_nhds_zero (𝕜 := ℝ) (hV_pre n) y).exists_pos
    refine Absorbs.of_norm ⟨r, fun c hc z hz ↦ ?_⟩
    rw [mem_singleton_iff.mp hz]
    obtain ⟨w, hw, hwy⟩ := hr c hc (mem_singleton y)
    dsimp only at hwy
    exact ⟨ι n w, hw, by dsimp only; rw [← (ι n).map_smul, hwy]⟩
  let p : Seminorm ℝ D := gaugeSeminorm hV_abs.1 hV_abs.2 hV_absorbent
  have hp_cont : Continuous p := by
    rw [htD, TauCeti.FinalLocallyConvexTopology.continuous_seminorm_iff_real]
    intro n
    refine Seminorm.continuous' (r := 1) (Filter.mem_of_superset (hV_pre n) fun y hy ↦ ?_)
    rw [Seminorm.mem_closedBall_zero, Seminorm.comp_apply]
    exact gauge_le_one_of_mem hy
  refine Filter.mem_of_superset (Seminorm.ball_mem_nhds hp_cont one_pos) ?_
  rw [Seminorm.ball_zero_eq]
  exact setOfPred_gauge_lt_one_subset_self hV_abs.2 hV_absorbent.zero_mem hV_absorbent

/-- Every uniform DFS-space is complete. -/
theorem IsDFSSpace.completeSpace {D : Type*} [AddCommGroup D] [Module ℝ D]
    [UniformSpace D] [IsUniformAddGroup D] [hD : IsDFSSpace D] : CompleteSpace D := by
  classical
  have _ : IsTopologicalAddGroup D := IsDFSSpace.isTopologicalAddGroup
  have _ : ContinuousSMul ℝ D := IsDFSSpace.continuousSMul
  have _ : LocallyConvexSpace ℝ D := IsDFSSpace.locallyConvexSpace
  obtain ⟨B, _, _, _, T, ι, hT, hι, hcov, htD⟩ := hD.exists_compactInductiveLimit
  let M : ∀ j : ℕ, Set (B (j + 1)) := fun j ↦ closure (T j '' Metric.closedBall (0 : B j) 1)
  have hM_comp : ∀ j, IsCompact (M j) := fun j ↦ by
    obtain ⟨C₀, hC₀_comp, hTC₀⟩ := (hT j).image_closedBall_subset_compact 1
    exact hC₀_comp.of_isClosed_subset isClosed_closure (closure_minimal hTC₀ hC₀_comp.isClosed)
  have hM_bal : ∀ j, Balanced ℝ (M j) := fun j ↦
    (balanced_closedBall_zero.image (T j).toLinearMap).closure
  have hM_conv : ∀ j, Convex ℝ (M j) := fun j ↦
    ((convex_closedBall (0 : B j) 1).linear_image (T j).toLinearMap).closure
  have hM_zero : ∀ j, (0 : B (j + 1)) ∈ M j := fun j ↦
    subset_closure ⟨0, Metric.mem_closedBall_self zero_le_one, map_zero (T j)⟩
  let K : ℕ → Set D := fun j ↦ ι (j + 1) '' M j
  have hK_comp : ∀ j, IsCompact (K j) := fun j ↦ (hM_comp j).image (ι (j + 1)).continuous
  have hK_bal : ∀ j, Balanced ℝ (K j) := fun j ↦ (hM_bal j).image (ι (j + 1)).toLinearMap
  have hK_conv : ∀ j, Convex ℝ (K j) := fun j ↦ (hM_conv j).linear_image (ι (j + 1)).toLinearMap
  have hK_zero : ∀ j, (0 : D) ∈ K j := fun j ↦ ⟨0, hM_zero j, map_zero (ι (j + 1))⟩
  have hK_ball : ∀ j, ι j '' Metric.closedBall (0 : B j) 1 ⊆ K j := by
    rintro j _ ⟨y, hy, rfl⟩
    exact ⟨T j y, subset_closure ⟨y, hy, rfl⟩, congr_arg (fun f : B j →L[ℝ] D ↦ f y) (hι j)⟩
  let C : ℕ → Set D := Nat.rec (K 0) fun j prev ↦ prev + K (j + 1)
  have hC_comp : ∀ j, IsCompact (C j) := fun j ↦ by
    induction j with
    | zero => exact hK_comp 0
    | succ j ih => exact ih.add (hK_comp (j + 1))
  have hC_bal : ∀ j, Balanced ℝ (C j) := fun j ↦ by
    induction j with
    | zero => exact hK_bal 0
    | succ j ih => exact ih.add (hK_bal (j + 1))
  have hC_conv : ∀ j, Convex ℝ (C j) := fun j ↦ by
    induction j with
    | zero => exact hK_conv 0
    | succ j ih => exact ih.add (hK_conv (j + 1))
  have hC_zero : ∀ j, (0 : D) ∈ C j := fun j ↦ by
    induction j with
    | zero => exact hK_zero 0
    | succ j ih => exact ⟨0, ih, 0, hK_zero (j + 1), zero_add 0⟩
  have hC_mono : Monotone C := monotone_nat_of_le_succ fun j x hx ↦
    ⟨x, hx, 0, hK_zero (j + 1), add_zero x⟩
  have hK_sub_C : ∀ j, K j ⊆ C j := fun j ↦ by
    cases j with
    | zero => exact Subset.rfl
    | succ j => exact fun x hx ↦ ⟨0, hC_zero j, x, hx, zero_add x⟩
  let Dset : ℕ → Set D := fun m ↦ ((m : ℝ) + 1) • C m
  have hD_comp : ∀ m, IsCompact (Dset m) := fun m ↦ (hC_comp m).smul ((m : ℝ) + 1)
  have hD_cover : (⋃ m : ℕ, Dset m) = Set.univ := by
    refine eq_univ_iff_forall.mpr fun y ↦ ?_
    obtain ⟨k, z, rfl⟩ := mem_iUnion.mp (hcov.symm ▸ mem_univ y)
    let R : ℕ := Nat.ceil ‖z‖
    let m : ℕ := max k R
    have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hz_le : ‖z‖ ≤ (m : ℝ) + 1 := by
      have hR : ‖z‖ ≤ R := Nat.le_ceil ‖z‖
      have hmR : (R : ℝ) ≤ m := by exact_mod_cast le_max_right k R
      linarith
    have hz_smul : z ∈ ((m : ℝ) + 1) • Metric.closedBall (0 : B k) 1 := by
      refine ⟨((m : ℝ) + 1)⁻¹ • z, ?_, smul_inv_smul₀ hm_pos.ne' z⟩
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity)]
      rw [inv_mul_le_iff₀ hm_pos]
      simpa using hz_le
    rcases hz_smul with ⟨w, hw, hzw⟩
    change ((m : ℝ) + 1) • w = z at hzw
    refine mem_iUnion.mpr ⟨m, ι k w, ?_, by dsimp only; rw [← (ι k).map_smul, hzw]⟩
    exact hC_mono (le_max_left k R) (hK_sub_C k (hK_ball k ⟨w, hw, rfl⟩))
  refine ⟨fun {ℱ} hℱ ↦ ?_⟩
  by_cases htrace : ∃ m : ℕ, ∀ V ∈ 𝓝 (0 : D), Dset m + V ∈ ℱ
  · obtain ⟨m, hm⟩ := htrace
    let ℱ' : Filter D := Filter.map (fun p : D × D ↦ p.1 + p.2) (ℱ ×ˢ 𝓝 (0 : D))
    have hℱ'_cauchy : Cauchy ℱ' := (hℱ.prod cauchy_nhds).map uniformContinuous_add
    have hℱ_le : ℱ ≤ ℱ' := fun s hs ↦ by
      rw [Filter.mem_map, Filter.mem_prod_iff] at hs
      rcases hs with ⟨A, hA, V, hV, hAV⟩
      exact Filter.mem_of_superset hA fun a ha ↦ by
        simpa using hAV (mk_mem_prod ha (mem_of_mem_nhds hV))
    have hne : (ℱ' ⊓ 𝓟 (Dset m)).NeBot := by
      rw [Filter.inf_principal_neBot_iff]
      intro M hM
      rw [Filter.mem_map, Filter.mem_prod_iff] at hM
      rcases hM with ⟨A, hA, V, hV, hAV⟩
      have hnegV : -V ∈ 𝓝 (0 : D) :=
        continuous_neg.continuousAt.preimage_mem_nhds (by simpa using hV)
      rcases hℱ.1.nonempty_of_mem (inter_mem hA (hm (-V) hnegV)) with ⟨a, ha, d, hd, w, hw, hdw⟩
      have hwV : -w ∈ V := Set.mem_neg.mp hw
      have hadd_eq : a + -w = d := by change d + w = a at hdw; rw [← hdw]; abel
      exact ⟨d, hadd_eq ▸ hAV (mk_mem_prod ha hwV), hd⟩
    obtain ⟨x, _, hx_cl⟩ := (hD_comp m) (f := ℱ' ⊓ 𝓟 (Dset m)) inf_le_right
    exact ⟨x, hℱ_le.trans (le_nhds_of_cauchy_adhp hℱ'_cauchy (hx_cl.mono inf_le_left))⟩
  · push Not at htrace
    have hex_V : ∀ m : ℕ, ∃ V : Set D, V ∈ 𝓝 (0 : D) ∧ AbsConvex ℝ V ∧ Dset m + V ∉ ℱ :=
      fun m ↦ by
        obtain ⟨V₀, hV₀_nhds, hV₀_not⟩ := htrace m
        obtain ⟨V, ⟨hV_nhds, hV_abs⟩, hVV₀⟩ := (nhds_hasBasis_absConvex ℝ D).mem_iff.mp hV₀_nhds
        exact ⟨V, hV_nhds, hV_abs, fun hmem ↦ hV₀_not (Filter.mem_of_superset hmem
          (Set.add_subset_add_left hVV₀))⟩
    let U₀ : ℕ → { V : Set D // V ∈ 𝓝 (0 : D) ∧ AbsConvex ℝ V } := fun m ↦
      ⟨(hex_V m).choose, (hex_V m).choose_spec.1, (hex_V m).choose_spec.2.1⟩
    let V : ℕ → { V : Set D // V ∈ 𝓝 (0 : D) ∧ AbsConvex ℝ V } := Nat.rec (U₀ 0) fun m prev ↦
      ⟨prev.1 ∩ (U₀ (m + 1)).1, inter_mem prev.2.1 (U₀ (m + 1)).2.1,
        prev.2.2.inter (U₀ (m + 1)).2.2⟩
    have hV_anti : Antitone (fun m ↦ (V m).1) := antitone_nat_of_succ_le fun _ ↦ inter_subset_left
    have hV_not : ∀ m : ℕ, Dset m + (V m).1 ∉ ℱ := fun m hmem ↦ by
      have hsub : (V m).1 ⊆ (U₀ m).1 := by
        cases m with | zero => exact Subset.rfl | succ m => exact inter_subset_right
      exact (hex_V m).choose_spec.2.2 (Filter.mem_of_superset hmem (Set.add_subset_add_left hsub))
    let W : ℕ → Set D := Nat.rec ((1 / 2 : ℝ) • ((V 0).1 ∩ C 0)) fun m prev ↦
      prev + ((1 / 2 : ℝ) ^ (m + 2)) • ((V m).1 ∩ C (m + 1))
    have hW_abs : ∀ m : ℕ, AbsConvex ℝ (W m) := fun m ↦ by
      induction m with
      | zero =>
        have h : AbsConvex ℝ ((V 0).1 ∩ C 0) :=
          ⟨(V 0).2.2.1.inter (hC_bal 0), (V 0).2.2.2.inter (hC_conv 0)⟩
        exact ⟨h.1.smul _, h.2.smul _⟩
      | succ m ih =>
        have h : AbsConvex ℝ ((V m).1 ∩ C (m + 1)) :=
          ⟨(V m).2.2.1.inter (hC_bal (m + 1)), (V m).2.2.2.inter (hC_conv (m + 1))⟩
        exact ⟨ih.1.add (h.1.smul _), ih.2.add (h.2.smul _)⟩
    have hW_zero : ∀ m : ℕ, (0 : D) ∈ W m := fun m ↦ by
      induction m with
      | zero => exact ⟨0, ⟨mem_of_mem_nhds (V 0).2.1, hC_zero 0⟩, smul_zero _⟩
      | succ m ih =>
        exact ⟨0, ih, 0, ⟨0, ⟨mem_of_mem_nhds (V m).2.1, hC_zero (m + 1)⟩, smul_zero _⟩,
          zero_add 0⟩
    have hW_mono : Monotone W := monotone_nat_of_le_succ fun m x hx ↦
      ⟨x, hx, 0, ⟨0, ⟨mem_of_mem_nhds (V m).2.1, hC_zero (m + 1)⟩, smul_zero _⟩, add_zero x⟩
    have hW_nhds : ∀ m : ℕ, ι m ⁻¹' W m ∈ 𝓝 (0 : B m) := fun m ↦ by
      cases m with
      | zero =>
        have hpre : ι 0 ⁻¹' (V 0).1 ∈ 𝓝 (0 : B 0) :=
          (ι 0).continuous.continuousAt.preimage_mem_nhds (by simpa using (V 0).2.1)
        obtain ⟨r, hr_pos, hr⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hpre
        let δ : ℝ := min r 1
        have hδ_pos : 0 < δ := lt_min hr_pos one_pos
        refine Metric.nhds_basis_closedBall.mem_iff.mpr ⟨(1 / 2 : ℝ) * δ, by positivity, ?_⟩
        intro y hy
        rw [mem_preimage]
        have hy' : (2 : ℝ) • y ∈ Metric.closedBall (0 : B 0) δ := by
          rw [Metric.mem_closedBall, dist_zero_right] at hy ⊢
          rw [norm_smul, Real.norm_of_nonneg (by positivity)]
          linarith
        refine ⟨ι 0 ((2 : ℝ) • y), ⟨hr (Metric.closedBall_subset_closedBall (min_le_left r 1) hy'),
          hK_sub_C 0 (hK_ball 0 ⟨(2 : ℝ) • y,
            Metric.closedBall_subset_closedBall (min_le_right r 1) hy', rfl⟩)⟩, ?_⟩
        dsimp only
        rw [(ι 0).map_smul, smul_smul, show (1 / 2 : ℝ) * (2 : ℝ) = 1 by norm_num, one_smul]
      | succ m =>
        have hpre : ι (m + 1) ⁻¹' (V m).1 ∈ 𝓝 (0 : B (m + 1)) :=
          (ι (m + 1)).continuous.continuousAt.preimage_mem_nhds (by simpa using (V m).2.1)
        obtain ⟨r, hr_pos, hr⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hpre
        let δ : ℝ := min r 1
        have hδ_pos : 0 < δ := lt_min hr_pos one_pos
        let c : ℝ := (1 / 2 : ℝ) ^ (m + 2)
        have hc_pos : 0 < c := by positivity
        refine Metric.nhds_basis_closedBall.mem_iff.mpr ⟨c * δ, by positivity, ?_⟩
        intro y hy
        rw [mem_preimage]
        have hy' : c⁻¹ • y ∈ Metric.closedBall (0 : B (m + 1)) δ := by
          rw [Metric.mem_closedBall, dist_zero_right] at hy ⊢
          rw [norm_smul, Real.norm_of_nonneg (by positivity)]
          exact (mul_le_mul_of_nonneg_left hy (by positivity)).trans (by
            rw [← mul_assoc, inv_mul_cancel₀ hc_pos.ne', one_mul])
        refine ⟨0, hW_zero m, c • ι (m + 1) (c⁻¹ • y),
          ⟨ι (m + 1) (c⁻¹ • y), ⟨hr (Metric.closedBall_subset_closedBall (min_le_left r 1) hy'),
            hK_sub_C (m + 1) (hK_ball (m + 1) ⟨c⁻¹ • y,
              Metric.closedBall_subset_closedBall (min_le_right r 1) hy', rfl⟩)⟩, rfl⟩, ?_⟩
        dsimp only
        rw [zero_add, (ι (m + 1)).map_smul, smul_smul, mul_inv_cancel₀ hc_pos.ne', one_smul]
    let W_union : Set D := ⋃ m : ℕ, W m
    have hWu_abs : AbsConvex ℝ W_union := by
      refine ⟨balanced_iUnion fun m ↦ (hW_abs m).1, ?_⟩
      rintro x hx y hy a b ha hb hab
      rcases mem_iUnion.mp hx with ⟨m₁, hx₁⟩
      rcases mem_iUnion.mp hy with ⟨m₂, hy₂⟩
      exact mem_iUnion.mpr ⟨max m₁ m₂, (hW_abs (max m₁ m₂)).2
        (hW_mono (le_max_left m₁ m₂) hx₁) (hW_mono (le_max_right m₁ m₂) hy₂) ha hb hab⟩
    have hWu_nhds : W_union ∈ 𝓝 (0 : D) :=
      nhds_zero_of_finalLocallyConvexTopology ι hcov htD hWu_abs fun m ↦
        Filter.mem_of_superset (hW_nhds m) (preimage_mono (subset_iUnion W m))
    have hW_sub_C : ∀ j : ℕ, W j ⊆ (1 - (1 / 2 : ℝ) ^ (j + 1)) • C j := fun j ↦ by
      induction j with
      | zero =>
        rintro _ ⟨x, hx, rfl⟩
        exact ⟨x, hx.2, by norm_num⟩
      | succ j ih =>
        rintro _ ⟨a, ha, b, ⟨y, hy, rfl⟩, rfl⟩
        rcases ih ha with ⟨c₀, hc₀, rfl⟩
        have hsub : (1 - (1 / 2 : ℝ) ^ (j + 1)) • c₀ + ((1 / 2 : ℝ) ^ (j + 2)) • y ∈
            (1 - (1 / 2 : ℝ) ^ (j + 2)) • C (j + 1) := by
          have hadd_smul := (hC_conv (j + 1)).add_smul
            (show (0 : ℝ) ≤ 1 - (1 / 2 : ℝ) ^ (j + 1) by
              linarith [pow_le_one₀ (by positivity : (0 : ℝ) ≤ 1 / 2)
                (by norm_num : (1 / 2 : ℝ) ≤ 1) (n := j + 1)])
            (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (j + 2))
          have hsum_eq : (1 - (1 / 2 : ℝ) ^ (j + 1)) + (1 / 2 : ℝ) ^ (j + 2) =
              1 - (1 / 2 : ℝ) ^ (j + 1 + 1) := by rw [pow_succ]; ring
          rw [hsum_eq] at hadd_smul
          rw [hadd_smul]
          exact Set.add_mem_add ⟨c₀, hC_mono (Nat.le_succ j) hc₀, rfl⟩ ⟨y, hy.2, rfl⟩
        exact hsub
    have hW_sub_add : ∀ k d : ℕ,
        W (k + d) ⊆ C k + (1 - (1 / 2 : ℝ) ^ (k + d + 1)) • (V k).1 := fun k d ↦ by
      induction d with
      | zero =>
        intro x hx
        rcases hW_sub_C k hx with ⟨c₀, hc₀, rfl⟩
        have hc₀' : (1 - (1 / 2 : ℝ) ^ (k + 1)) • c₀ ∈ C k :=
          (hC_bal k).smul_mem (by
            rw [Real.norm_of_nonneg] <;>
              linarith [pow_le_one₀ (by positivity : (0 : ℝ) ≤ 1 / 2)
                (by norm_num : (1 / 2 : ℝ) ≤ 1) (n := k + 1),
                show (0 : ℝ) < (1 / 2 : ℝ) ^ (k + 1) by positivity]) hc₀
        exact ⟨(1 - (1 / 2 : ℝ) ^ (k + 1)) • c₀, hc₀', 0,
          ⟨0, mem_of_mem_nhds (V k).2.1, smul_zero _⟩, add_zero _⟩
      | succ d ih =>
        rintro _ ⟨a, ha, b, ⟨y, hy, rfl⟩, rfl⟩
        rcases ih ha with ⟨s, hs, v, hv, hsv⟩
        have hadd_smul := (V k).2.2.2.add_smul
          (show (0 : ℝ) ≤ 1 - (1 / 2 : ℝ) ^ (k + d + 1) by
            linarith [pow_le_one₀ (by positivity : (0 : ℝ) ≤ 1 / 2)
              (by norm_num : (1 / 2 : ℝ) ≤ 1) (n := k + d + 1)])
          (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (k + d + 2))
        have hsum_eq : (1 - (1 / 2 : ℝ) ^ (k + d + 1)) + (1 / 2 : ℝ) ^ (k + d + 2) =
            1 - (1 / 2 : ℝ) ^ (k + (d + 1) + 1) := by rw [← Nat.add_assoc k d 1, pow_succ]; ring
        rw [hsum_eq] at hadd_smul
        have hy_Vk : ((1 / 2 : ℝ) ^ (k + d + 2)) • y ∈ ((1 / 2 : ℝ) ^ (k + d + 2)) • (V k).1 :=
          ⟨y, hV_anti (Nat.le_add_right k d) hy.1, rfl⟩
        have hw_mem : v + ((1 / 2 : ℝ) ^ (k + d + 2)) • y ∈
            (1 - (1 / 2 : ℝ) ^ (k + (d + 1) + 1)) • (V k).1 := by
          rw [hadd_smul]
          exact Set.add_mem_add hv hy_Vk
        exact ⟨s, hs, v + ((1 / 2 : ℝ) ^ (k + d + 2)) • y, hw_mem, by
          change s + v = a at hsv; change s + (v + _) = a + _; rw [← add_assoc, hsv]; rfl⟩
    have hWu_sub : ∀ k : ℕ, W_union ⊆ C k + (V k).1 := fun k x hx ↦ by
      rcases mem_iUnion.mp hx with ⟨m, hm⟩
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (le_max_left k m)
      have hm_max := hW_sub_add k d (hd ▸ hW_mono (le_max_right k m) hm)
      rcases hm_max with ⟨s, hs, _, ⟨v, hv, rfl⟩, rfl⟩
      refine ⟨s, hs, (1 - (1 / 2 : ℝ) ^ (k + d + 1)) • v, ?_, rfl⟩
      refine (V k).2.2.1.smul_mem ?_ hv
      rw [Real.norm_of_nonneg] <;>
        linarith [pow_le_one₀ (by positivity : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
          (n := k + d + 1), show (0 : ℝ) < (1 / 2 : ℝ) ^ (k + d + 1) by positivity]
    have hentourage : {p : D × D | p.2 - p.1 ∈ W_union} ∈ 𝓤 D := by
      rw [uniformity_eq_comap_nhds_zero D]; exact Filter.preimage_mem_comap hWu_nhds
    obtain ⟨A, hA_mem, hA_sub⟩ := (cauchy_iff.mp hℱ).2 _ hentourage
    obtain ⟨y, hyA⟩ := hℱ.1.nonempty_of_mem hA_mem
    obtain ⟨m, hy_m⟩ := mem_iUnion.mp (hD_cover.symm ▸ mem_univ y)
    let k : ℕ := m + 1
    refine False.elim (hV_not k (Filter.mem_of_superset hA_mem fun x hxA ↦ ?_))
    rcases hWu_sub k (hA_sub (mk_mem_prod hyA hxA)) with ⟨s, hs, v, hv, hsv⟩
    change s + v = x - y at hsv
    rcases hy_m with ⟨y₀, hy₀, rfl⟩
    have hyc : ((m : ℝ) + 1) • y₀ + s ∈ Dset k := by
      have hadd := (hC_conv k).add_smul (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1) zero_le_one
      have hsum : ((m : ℝ) + 1) + 1 = ((k : ℝ) + 1) := by dsimp [k]; push_cast; ring
      rw [hsum] at hadd
      dsimp only [Dset]
      rw [hadd]
      exact Set.add_mem_add ⟨y₀, hC_mono (Nat.le_succ m) hy₀, rfl⟩ ⟨s, hs, one_smul ℝ s⟩
    exact ⟨((m : ℝ) + 1) • y₀ + s, hyc, v, hv, by
      dsimp only; rw [add_assoc, hsv, add_sub_cancel]⟩

/-- Every uniform DFS-space is a `ConvenientSpace`. -/
theorem IsDFSSpace.convenientSpace {D : Type*} [AddCommGroup D] [Module ℝ D]
    [UniformSpace D] [IsUniformAddGroup D] [IsDFSSpace D] : ConvenientSpace D :=
  have _ : ContinuousSMul ℝ D := IsDFSSpace.continuousSMul
  have _ : CompleteSpace D := IsDFSSpace.completeSpace
  CompleteSpace.convenientSpace

private lemma set_single_subset_finset_sum_pls {E : Type*} [AddCommMonoid E]
    (f : ℕ → Set E) (hf0 : ∀ j, (0 : E) ∈ f j) {m : ℕ} {s : Finset ℕ} (hm : m ∈ s) :
    f m ⊆ ∑ j ∈ s, f j := by
  classical
  have h0 : ∀ t : Finset ℕ, (0 : E) ∈ ∑ j ∈ t, f j := fun t ↦ by
    induction t using Finset.induction_on with
    | empty => simp
    | insert a t ha ih => rw [Finset.sum_insert ha]; exact ⟨0, hf0 a, 0, ih, zero_add 0⟩
  induction s using Finset.induction_on with
  | empty => simp at hm
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    rcases Finset.mem_insert.mp hm with rfl | hms
    · exact fun x hx ↦ ⟨x, hx, 0, h0 s, add_zero x⟩
    · exact fun x hx ↦ ⟨0, hf0 a, x, ih hms hx, zero_add x⟩

private lemma mem_finset_range_sum_pls {E : Type*} [AddCommMonoid E]
    (f : ℕ → Set E) : ∀ (N : ℕ) {x : E}, x ∈ ∑ j ∈ Finset.range N, f j →
      ∃ g : Fin N → E, (∀ j, g j ∈ f j.1) ∧ x = ∑ j : Fin N, g j
  | 0, x, hx => by
    simp only [Finset.range_zero, Finset.sum_empty] at hx
    rcases hx with rfl; exact ⟨Fin.elim0, fun j ↦ j.elim0, by simp⟩
  | N + 1, x, hx => by
    rw [Finset.sum_range_succ] at hx
    rcases hx with ⟨a, ha, b, hb, rfl⟩
    obtain ⟨g, hg, rfl⟩ := mem_finset_range_sum_pls f N ha
    refine ⟨Fin.snoc g b, Fin.lastCases (by simpa) (fun j ↦ by simpa using hg j), ?_⟩
    rw [Fin.sum_univ_castSucc]; simp

/-- Every DFS-space admits an ordered tight Robertson web, constructed directly from its defining
countable Banach spectrum (`W.sets k t = ∑ j ∈ Finset.range (t 0 + 1), ι j '' closedBall 0 2⁻ᵏ`). -/
theorem IsDFSSpace.exists_tight_robertsonWeb {D : Type*} [AddCommGroup D] [Module ℝ D]
    [TopologicalSpace D] [hD : IsDFSSpace D] :
    ∃ W : RobertsonWeb D, W.IsOrdered ∧ W.IsTight := by
  classical
  obtain ⟨B, _, _, _, T, ι, _, _, hcov, _⟩ := hD.exists_compactInductiveLimit
  let term : ℕ → ℕ → Set D := fun j k ↦ ι j '' Metric.closedBall (0 : B j) ((1 / 2 : ℝ) ^ k)
  have hterm_abs : ∀ j k, AbsConvex ℝ (term j k) := fun j k ↦
    ⟨fun c hc _ ⟨_, ⟨y, hy, rfl⟩, hcy⟩ ↦
        ⟨c • y, balanced_closedBall_zero.smul_mem hc hy,
          by dsimp only at hcy; rw [← hcy, (ι j).map_smul]⟩,
      (convex_closedBall (0 : B j) _).linear_image (ι j).toLinearMap⟩
  have hterm_zero : ∀ j k, (0 : D) ∈ term j k := fun j k ↦
    ⟨0, Metric.mem_closedBall_self (by positivity), map_zero (ι j)⟩
  let W : RobertsonWeb D :=
    { sets := fun k t ↦ ∑ j ∈ Finset.range (t 0 + 1), term j k
      absConvex := fun k t ↦ by
        induction (Finset.range (t 0 + 1)) using Finset.induction_on with
        | empty =>
          rw [Finset.sum_empty]
          exact ⟨balanced_zero, convex_singleton (0 : D)⟩
        | insert a s ha ih =>
          rw [Finset.sum_insert ha]
          exact ⟨(hterm_abs a k).1.add ih.1, (hterm_abs a k).2.add ih.2⟩
      add_subset := fun k t n ↦ by
        have h0 : Fin.snoc (α := fun _ ↦ ℕ) t n 0 = t 0 :=
          Fin.snoc_castSucc (α := fun _ ↦ ℕ) n t (0 : Fin (k + 1))
        rw [h0]
        induction (Finset.range (t 0 + 1)) using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha]
          have hrearr : (term a (k + 1) + ∑ j ∈ s, term j (k + 1)) +
              (term a (k + 1) + ∑ j ∈ s, term j (k + 1)) =
              (term a (k + 1) + term a (k + 1)) +
                (∑ j ∈ s, term j (k + 1) + ∑ j ∈ s, term j (k + 1)) := by abel
          rw [hrearr]
          refine add_subset_add ?_ ih
          rintro _ ⟨_, ⟨y₁, hy₁, rfl⟩, _, ⟨y₂, hy₂, rfl⟩, rfl⟩
          dsimp only
          rw [← map_add]
          refine mem_image_of_mem _ ?_
          rw [Metric.mem_closedBall, dist_zero_right] at hy₁ hy₂ ⊢
          calc ‖y₁ + y₂‖ ≤ ‖y₁‖ + ‖y₂‖ := norm_add_le y₁ y₂
            _ ≤ (1 / 2 : ℝ) ^ (k + 1) + (1 / 2 : ℝ) ^ (k + 1) := add_le_add hy₁ hy₂
            _ = (1 / 2 : ℝ) ^ k := by rw [pow_succ']; ring
      absorbent_zero := fun x ↦ by
        obtain ⟨m, y, rfl⟩ := mem_iUnion.mp (hcov.symm ▸ mem_univ x)
        obtain ⟨r, _, hr⟩ := (absorbent_iff_absorbsIn_univ.mp
          (absorbent_nhds_zero
            (Metric.closedBall_mem_nhds (0 : B m) (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ 0))))
          y (mem_univ y)
        refine Absorbs.of_norm ⟨r, fun c hc z hz ↦ ?_⟩
        rw [mem_singleton_iff.mp hz]
        obtain ⟨u, hu, hu_eq⟩ := hr c hc
        dsimp only at hu_eq
        refine ⟨ι m u, mem_iUnion.mpr ⟨m, ?_⟩, ?_⟩
        · exact set_single_subset_finset_sum_pls (term · 0) (hterm_zero · 0)
            (Finset.mem_range.mpr (Nat.lt_succ_self m)) (mem_image_of_mem _ hu)
        · dsimp only
          rw [← (ι m).map_smul, hu_eq]
      absorbsIn_succ := fun k t x hx ↦ by
        have h0 : Fin.snoc (α := fun _ ↦ ℕ) t 0 0 = t 0 :=
          Fin.snoc_castSucc (α := fun _ ↦ ℕ) 0 t (0 : Fin (k + 1))
        have hex : ∀ s : Finset ℕ, ∀ x ∈ ∑ j ∈ s, term j k,
            ∃ r : ℝ, 0 < r ∧ ∀ c : ℝ, r ≤ ‖c‖ → x ∈ c • ∑ j ∈ s, term j (k + 1) := by
          intro s
          induction s using Finset.induction_on with
          | empty =>
            intro x hx
            rw [Finset.sum_empty] at hx
            subst hx
            exact ⟨1, one_pos, fun c _ ↦ ⟨0, by simp, smul_zero c⟩⟩
          | insert a s ha ih =>
            intro x hx
            rw [Finset.sum_insert ha] at hx
            rcases hx with ⟨_, ⟨y, _, rfl⟩, w, hw, rfl⟩
            obtain ⟨r₁, hr₁, h₁⟩ := (absorbent_iff_absorbsIn_univ.mp
              (absorbent_nhds_zero
                (Metric.closedBall_mem_nhds (0 : B a)
                  (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ (k + 1)))))
              y (mem_univ y)
            obtain ⟨r₂, hr₂, h₂⟩ := ih w hw
            refine ⟨max r₁ r₂, lt_max_iff.mpr (Or.inl hr₁), fun c hc ↦ ?_⟩
            obtain ⟨u₁, hu₁, hu₁_eq⟩ := h₁ c ((le_max_left r₁ r₂).trans hc)
            obtain ⟨u₂, hu₂, hu₂_eq⟩ := h₂ c ((le_max_right r₁ r₂).trans hc)
            dsimp only at hu₁_eq hu₂_eq
            rw [Finset.sum_insert ha]
            refine ⟨ι a u₁ + u₂, add_mem_add (mem_image_of_mem _ hu₁) hu₂, ?_⟩
            dsimp only
            rw [smul_add, ← (ι a).map_smul, hu₁_eq, hu₂_eq]
        rcases hex (Finset.range (t 0 + 1)) x hx with ⟨r, hr_pos, hr⟩
        refine ⟨r, hr_pos, fun c hc ↦ ?_⟩
        obtain ⟨z, hz, hz_eq⟩ := hr c hc
        refine ⟨z, mem_iUnion.mpr ⟨0, ?_⟩, hz_eq⟩
        rwa [h0] }
  have hW_ord : W.IsOrdered := fun k r s hrs ↦ by
    have hsum_mono : Monotone fun N ↦ ∑ j ∈ Finset.range N, term j k :=
      monotone_nat_of_le_succ fun N x hx ↦ by
        rw [Finset.sum_range_succ]; exact ⟨x, hx, 0, hterm_zero N k, add_zero x⟩
    exact hsum_mono (Nat.add_le_add_right (hrs 0) 1)
  refine ⟨W, hW_ord, fun s x hx ↦ ?_⟩
  let N : ℕ := s 0 + 1
  have hx_sum : ∀ k, ∃ y : ∀ j : Fin N, B j.1,
      (∀ j, ‖y j‖ ≤ (1 / 2 : ℝ) ^ k) ∧ x k = ∑ j : Fin N, ι j.1 (y j) := fun k ↦ by
    have hxk := hx k
    change x k ∈ ∑ j ∈ Finset.range N, term j k at hxk
    obtain ⟨g, hg, hsum⟩ := mem_finset_range_sum_pls (term · k) N hxk
    have hg_ex : ∀ j : Fin N, ∃ y : B j.1,
        ‖y‖ ≤ (1 / 2 : ℝ) ^ k ∧ ι j.1 y = g j := fun j ↦ by
      obtain ⟨y, hy, hyg⟩ := hg j
      rw [Metric.mem_closedBall, dist_zero_right] at hy
      exact ⟨y, hy, hyg⟩
    choose y hy_norm hy_eq using hg_ex
    exact ⟨y, hy_norm, hsum.trans (Finset.sum_congr rfl fun j _ ↦ (hy_eq j).symm)⟩
  choose y hy_norm hy_eq using hx_sum
  have hgeom_base : Summable (fun r : ℕ ↦ (1 / 2 : ℝ) ^ r) :=
    summable_geometric_of_lt_one (by positivity) (by norm_num)
  have hsum_norm : ∀ (j : Fin N) (m : ℕ), Summable (fun r : ℕ ↦ ‖y (m + r) j‖) := fun j m ↦ by
    refine (hgeom_base.mul_left ((1 / 2 : ℝ) ^ m)).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      fun r ↦ ?_
    rw [← pow_add]
    exact hy_norm (m + r) j
  let z : ∀ j : Fin N, ℕ → B j.1 := fun j m ↦ ∑' r : ℕ, y (m + r) j
  have hz_sum : ∀ (j : Fin N) (m : ℕ), HasSum (fun r : ℕ ↦ y (m + r) j) (z j m) :=
    fun j m ↦ (hsum_norm j m).of_norm.hasSum
  have hz_norm : ∀ (j : Fin N) (k : ℕ), ‖z j (k + 2)‖ ≤ (1 / 2 : ℝ) ^ k := fun j k ↦ by
    have hgeom : Summable (fun r : ℕ ↦ (1 / 2 : ℝ) ^ (k + 2) * (1 / 2 : ℝ) ^ r) :=
      hgeom_base.mul_left ((1 / 2 : ℝ) ^ (k + 2))
    calc ‖∑' r : ℕ, y (k + 2 + r) j‖
        ≤ ∑' r : ℕ, ‖y (k + 2 + r) j‖ := norm_tsum_le_tsum_norm (hsum_norm j (k + 2))
      _ ≤ ∑' r : ℕ, ((1 / 2 : ℝ) ^ (k + 2) * (1 / 2 : ℝ) ^ r) := by
          refine Summable.tsum_le_tsum (fun r ↦ ?_) (hsum_norm j (k + 2)) hgeom
          rw [← pow_add]
          exact hy_norm (k + 2 + r) j
      _ = (1 / 2 : ℝ) ^ (k + 2) * (1 - 1 / 2 : ℝ)⁻¹ := by
          rw [Summable.tsum_mul_left ((1 / 2 : ℝ) ^ (k + 2)) hgeom_base,
            tsum_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by positivity) (by norm_num)]
      _ ≤ (1 / 2 : ℝ) ^ k := by
          rw [pow_succ', pow_succ']
          nlinarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k by positivity]
  have _ : ContinuousAdd D := IsDFSSpace.isTopologicalAddGroup.toContinuousAdd
  let v : ℕ → D := fun m ↦ ∑ j : Fin N, ι j.1 (z j m)
  refine ⟨v, fun m ↦ ?_, fun k ↦ ?_⟩
  · have h_each : ∀ j : Fin N, HasSum (fun r : ℕ ↦ ι j.1 (y (m + r) j)) (ι j.1 (z j m)) :=
      fun j ↦ (hz_sum j m).map (ι j.1).toAddMonoidHom (ι j.1).continuous
    have h_sum : ∀ (M : ℕ) (hM : M ≤ N),
        HasSum (fun r : ℕ ↦ ∑ j : Fin M, ι j.1 (y (m + r) ⟨j.1, lt_of_lt_of_le j.2 hM⟩))
          (∑ j : Fin M, ι j.1 (z ⟨j.1, lt_of_lt_of_le j.2 hM⟩ m)) := by
      intro M
      induction M with
      | zero => intro _; simp [hasSum_zero]
      | succ M ih =>
        intro hM
        simp only [Fin.sum_univ_castSucc]
        exact (ih (Nat.le_of_succ_le hM)).add (h_each ⟨M, hM⟩)
    exact (h_sum N le_rfl).congr_fun fun r ↦ by rw [hy_eq (m + r)]
  · change ∑ j : Fin N, ι j.1 (z j (k + 2)) ∈ ∑ j ∈ Finset.range N, term j k
    have hsum_mem : ∀ (M : ℕ) (hM : M ≤ N),
        ∑ j : Fin M, ι j.1 (z ⟨j.1, lt_of_lt_of_le j.2 hM⟩ (k + 2)) ∈
          ∑ j ∈ Finset.range M, term j k := by
      intro M
      induction M with
      | zero => intro _; simp
      | succ M ih =>
        intro hM
        rw [Fin.sum_univ_castSucc, Finset.sum_range_succ]
        refine Set.add_mem_add (ih (Nat.le_of_succ_le hM)) ?_
        exact ⟨z ⟨M, hM⟩ (k + 2), by
          rw [Metric.mem_closedBall, dist_zero_right]
          exact hz_norm ⟨M, hM⟩ k, rfl⟩
    exact hsum_mem N le_rfl

/-- Every DFS-space has a sequential Robertson web (proved via Silva step-lifting and Gilsdorf's
Proposition 9 for sequentially retractive inductive limits, without assuming first-countability). -/
theorem IsDFSSpace.hasSequentialWeb {D : Type*} [AddCommGroup D] [Module ℝ D]
    [TopologicalSpace D] [hD : IsDFSSpace D] : HasSequentialWeb D := by
  classical
  have _ : T2Space D := hD.t2Space
  have _ : IsTopologicalAddGroup D := IsDFSSpace.isTopologicalAddGroup
  have _ : ContinuousSMul ℝ D := IsDFSSpace.continuousSMul
  have _ : LocallyConvexSpace ℝ D := IsDFSSpace.locallyConvexSpace
  have _ : SeparatingDual ℝ D := inferInstance
  obtain ⟨B, _, _, _, T, ι, hT, hι, hcov, htD⟩ := hD.exists_compactInductiveLimit
  let K : ∀ n, Submodule ℝ (B n) := fun n ↦ LinearMap.ker (ι n).toLinearMap
  have hK_closed : ∀ n, IsClosed (K n : Set (B n)) := fun n ↦
    isClosed_singleton.preimage (ι n).continuous
  let Q : ℕ → Type _ := fun n ↦ B n ⧸ K n
  let _ : ∀ n, NormedAddCommGroup (Q n) := fun n ↦ let _ := hK_closed n; inferInstance
  let _ : ∀ n, NormedSpace ℝ (Q n) := fun n ↦ let _ := hK_closed n; inferInstance
  let q : ∀ n, B n →L[ℝ] Q n := fun n ↦ let _ := hK_closed n; (K n).mkQL
  have hcont_liftQ : ∀ (n : ℕ) {G : Type _} [AddCommGroup G] [Module ℝ G] [TopologicalSpace G]
      [IsTopologicalAddGroup G] (f : B n →L[ℝ] G) (hf : K n ≤ LinearMap.ker f.toLinearMap),
      Continuous ((K n).liftQ f.toLinearMap hf) := fun n G _ _ _ _ f hf ↦ by
    let g := (K n).liftQ f.toLinearMap hf
    refine continuous_of_continuousAt_zero g ?_
    rw [ContinuousAt, map_zero, Filter.tendsto_def]
    intro U hU
    have hpre : f ⁻¹' U ∈ 𝓝 (0 : B n) :=
      f.continuous.continuousAt.preimage_mem_nhds (by simpa using hU)
    obtain ⟨r, hr_pos, hr⟩ := Metric.nhds_basis_ball.mem_iff.mp hpre
    refine Filter.mem_of_superset (Metric.ball_mem_nhds (0 : Q n) (half_pos hr_pos)) fun y hy ↦ ?_
    rw [Metric.mem_ball, dist_zero_right] at hy
    obtain ⟨x, rfl, hx_norm⟩ := Submodule.Quotient.norm_mk_lt y (half_pos hr_pos)
    change f x ∈ U
    exact hr (by rw [Metric.mem_ball, dist_zero_right]; linarith)
  let T' : ∀ n, Q n →L[ℝ] Q (n + 1) := fun n ↦
    { toLinearMap := (K n).liftQ ((q (n + 1)).toLinearMap.comp (T n).toLinearMap) fun x hx ↦ by
        rw [LinearMap.mem_ker, LinearMap.comp_apply]
        change q (n + 1) (T n x) = 0
        rw [Submodule.mkQL_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        rw [LinearMap.mem_ker] at hx
        change ι (n + 1) (T n x) = 0
        have hcomp : ι (n + 1) (T n x) = ι n x :=
          congr_arg (fun f : B n →L[ℝ] D ↦ f x) (hι n)
        rw [hcomp]
        exact hx
      cont := hcont_liftQ n ((q (n + 1)).comp (T n)) _ }
  let ι' : ∀ n, Q n →L[ℝ] D := fun n ↦
    { toLinearMap := (K n).liftQ (ι n).toLinearMap fun _ hx ↦ hx
      cont := hcont_liftQ n (ι n) _ }
  have hT'_comp : ∀ n, IsCompactOperator (T' n) := fun n ↦ by
    obtain ⟨C, hC_comp, hTC⟩ := (hT n).image_closedBall_subset_compact 2
    refine ⟨q (n + 1) '' C, hC_comp.image (q (n + 1)).continuous,
      Filter.mem_of_superset (Metric.closedBall_mem_nhds (0 : Q n) one_pos) fun y hy ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hy
    obtain ⟨x, rfl, hx_norm⟩ := Submodule.Quotient.norm_mk_lt y one_pos
    refine ⟨T n x, hTC ⟨x, ?_, rfl⟩, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    linarith
  have hι'_compat : ∀ n, (ι' (n + 1)).comp (T' n) = ι' n := fun n ↦ by
    ext y
    induction y using Submodule.Quotient.induction_on with | H x =>
    change ι' (n + 1) (T' n (q n x)) = ι' n (q n x)
    have h1 : T' n (q n x) = q (n + 1) (T n x) := rfl
    have h2 : ι' (n + 1) (q (n + 1) (T n x)) = ι (n + 1) (T n x) := rfl
    have h3 : ι' n (q n x) = ι n x := rfl
    rw [h1, h2, h3]
    exact congr_arg (fun f : B n →L[ℝ] D ↦ f x) (hι n)
  have hι'_inj : ∀ n, Function.Injective (ι' n) := fun n ↦ by
    change Function.Injective (ι' n).toLinearMap
    dsimp only [ι']
    rw [← LinearMap.ker_eq_bot]
    exact Submodule.ker_liftQ_eq_bot (K n) (ι n).toLinearMap le_rfl le_rfl
  have hι'_cov : ∀ x : D, ∃ n, ∃ y, ι' n y = x := fun x ↦ by
    obtain ⟨n, z, rfl⟩ := mem_iUnion.mp (hcov.symm ▸ mem_univ x)
    exact ⟨n, q n z, rfl⟩
  have hι'_final : ∀ ψ : D →ₗ[ℝ] ℝ, (∀ n, Continuous (ψ ∘ ι' n)) → Continuous ψ := fun ψ hψ ↦ by
    change @Continuous D ℝ inferInstance inferInstance ψ
    rw [htD, TauCeti.FinalLocallyConvexTopology.continuous_iff_continuous_comp]
    intro n
    have hcomp : ψ ∘ (ι n).toLinearMap = (ψ ∘ ι' n) ∘ q n := rfl
    rw [hcomp]
    exact (hψ n).comp (q n).continuous
  have hseq : IsSeqRetractiveInductive ι' := by
    refine ⟨eq_univ_iff_forall.mpr fun x ↦ ?_, fun u hu ↦ ?_⟩
    · obtain ⟨n, y, hy⟩ := hι'_cov x
      exact mem_iUnion.mpr ⟨n, y, hy⟩
    · obtain ⟨j, v, y, hv, hvu, hy0⟩ :=
        (_root_.LocallyConvex.tendsto_iff_exists_tendsto_step
          hT'_comp hι'_compat hι'_inj hι'_cov hι'_final).mp hu
      have hy_zero : y = 0 := hι'_inj j (hy0.trans (map_zero (ι' j)).symm)
      rw [hy_zero] at hv
      exact ⟨j, v, hv, hvu⟩
  exact HasSequentialWeb.of_seqRetractiveInductive ι' hseq

end DFSSpace

section PLSSpace

universe u

/-- A real topological vector space `P` is a **PLS-space** (`IsPLSSpace P`, `[Dom, Def. 1.1,
p. 52]`) if there exist a sequence of Hausdorff locally convex DFS-spaces `D : ℕ → Type u` and a
continuous `ℝ`-linear closed topological embedding `f : P →L[ℝ] (∀ j : ℕ, D j)`. -/
class IsPLSSpace (P : Type u) [AddCommGroup P] [Module ℝ P] [TopologicalSpace P] : Prop where
  /-- Closed linear topological embedding of `P` into a countable product of DFS-spaces. -/
  exists_closedEmbedding :
    ∃ (D : ℕ → Type u) (_ : ∀ j, AddCommGroup (D j)) (_ : ∀ j, Module ℝ (D j))
      (_ : ∀ j, TopologicalSpace (D j)) (_ : ∀ j, IsTopologicalAddGroup (D j))
      (_ : ∀ j, ContinuousSMul ℝ (D j)) (_ : ∀ j, LocallyConvexSpace ℝ (D j))
      (_ : ∀ j, T2Space (D j)) (_ : ∀ j, IsDFSSpace (D j))
      (f : P →L[ℝ] (∀ j : ℕ, D j)), Topology.IsClosedEmbedding f

/-- Characterization of `IsPLSSpace P`. -/
theorem isPLSSpace_iff {P : Type u} [AddCommGroup P] [Module ℝ P] [TopologicalSpace P] :
    IsPLSSpace P ↔
      ∃ (D : ℕ → Type u) (_ : ∀ j, AddCommGroup (D j)) (_ : ∀ j, Module ℝ (D j))
        (_ : ∀ j, TopologicalSpace (D j)) (_ : ∀ j, IsTopologicalAddGroup (D j))
        (_ : ∀ j, ContinuousSMul ℝ (D j)) (_ : ∀ j, LocallyConvexSpace ℝ (D j))
        (_ : ∀ j, T2Space (D j)) (_ : ∀ j, IsDFSSpace (D j))
        (f : P →L[ℝ] (∀ j : ℕ, D j)), Topology.IsClosedEmbedding f :=
  ⟨fun h ↦ h.exists_closedEmbedding, fun h ↦ ⟨h⟩⟩

/-- Every DFS-space is a PLS-space (via the diagonal closed embedding `D →L[ℝ] (ℕ → D)`). -/
theorem IsDFSSpace.isPLSSpace {D : Type u} [AddCommGroup D] [Module ℝ D] [TopologicalSpace D]
    [hD : IsDFSSpace D] : IsPLSSpace D := by
  have _ : T2Space D := hD.t2Space
  have _ : IsTopologicalAddGroup D := IsDFSSpace.isTopologicalAddGroup
  have _ : ContinuousSMul ℝ D := IsDFSSpace.continuousSMul
  have _ : LocallyConvexSpace ℝ D := IsDFSSpace.locallyConvexSpace
  let f : D →L[ℝ] (ℕ → D) := ContinuousLinearMap.pi fun _ : ℕ ↦ ContinuousLinearMap.id ℝ D
  have h_inj : Function.Injective f := fun x y hxy ↦ congr_fun hxy 0
  have h_ind : Topology.IsInducing f :=
    Topology.IsInducing.of_comp f.continuous (continuous_apply 0) IsInducing.id
  have h_closed : IsClosed (Set.range f) := by
    have hr : Set.range f = ⋂ n : ℕ, {g : ℕ → D | g n = g 0} := by
      ext g
      simp only [Set.mem_range, Set.mem_iInter, Set.mem_ofPred_eq]
      exact ⟨fun ⟨_, hx⟩ n ↦ hx ▸ rfl, fun hg ↦ ⟨g 0, funext fun n ↦ (hg n).symm⟩⟩
    rw [hr]
    exact isClosed_iInter fun n ↦ isClosed_eq (continuous_apply n) (continuous_apply 0)
  exact ⟨⟨fun _ ↦ D, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, fun _ ↦ hD, f, ⟨⟨h_ind, h_inj⟩, h_closed⟩⟩⟩

/-- Every uniform PLS-space is complete. -/
theorem IsPLSSpace.completeSpace {P : Type*} [AddCommGroup P] [Module ℝ P]
    [UniformSpace P] [IsUniformAddGroup P] [IsPLSSpace P] : CompleteSpace P := by
  obtain ⟨D, _, _, _, _, _, _, _, _, f, hf⟩ := IsPLSSpace.exists_closedEmbedding (P := P)
  let _ : ∀ j, UniformSpace (D j) := fun j ↦ IsTopologicalAddGroup.rightUniformSpace (D j)
  have _ : ∀ j, IsUniformAddGroup (D j) := fun _ ↦ isUniformAddGroup_of_addCommGroup
  have _ : ∀ j, CompleteSpace (D j) := fun _ ↦ IsDFSSpace.completeSpace
  exact completeSpace_of_isClosedEmbedding_addMonoidHom f.toAddMonoidHom f.continuous hf

/-- Every uniform PLS-space is a `ConvenientSpace`. -/
theorem IsPLSSpace.convenientSpace {P : Type*} [AddCommGroup P] [Module ℝ P]
    [UniformSpace P] [IsUniformAddGroup P] [IsPLSSpace P] : ConvenientSpace P := by
  obtain ⟨D, _, _, _, _, _, _, _, _, f, hf⟩ := IsPLSSpace.exists_closedEmbedding (P := P)
  have _ : ContinuousSMul ℝ P := by
    refine ContinuousSMul.mk ?_
    rw [hf.isInducing.continuous_iff]
    have hcomp : f ∘ (fun p : ℝ × P ↦ p.1 • p.2) = fun p : ℝ × P ↦ p.1 • f p.2 :=
      funext fun p ↦ f.map_smul p.1 p.2
    rw [hcomp]
    exact continuous_fst.smul (f.continuous.comp continuous_snd)
  have _ : CompleteSpace P := IsPLSSpace.completeSpace
  exact CompleteSpace.convenientSpace

/-- Every PLS-space admits an ordered tight Robertson web. -/
theorem IsPLSSpace.exists_tight_robertsonWeb {P : Type*} [AddCommGroup P] [Module ℝ P]
    [TopologicalSpace P] [IsPLSSpace P] :
    ∃ W : RobertsonWeb P, W.IsOrdered ∧ W.IsTight := by
  obtain ⟨D, _, _, _, _, _, _, _, _, f, hf⟩ := IsPLSSpace.exists_closedEmbedding (P := P)
  choose W_j hW_ord hW_tight using fun j : ℕ ↦
    IsDFSSpace.exists_tight_robertsonWeb (D := D j)
  let W_pi := robertsonWebPiNatOrdered W_j hW_ord
  have hW_pi_ord : W_pi.IsOrdered := robertsonWebPiNatOrdered_isOrdered W_j hW_ord
  have hW_pi_tight : W_pi.IsTight := robertsonWebPiNatOrdered_isTight hW_ord hW_tight
  let L : Submodule ℝ (∀ j : ℕ, D j) := LinearMap.range f.toLinearMap
  have hL_closed : IsClosed (L : Set (∀ j : ℕ, D j)) := hf.isClosed_range
  let W_L := W_pi.comapSubmodule L
  have hW_L_ord : W_L.IsOrdered := comapSubmodule_isOrdered hW_pi_ord L
  have hW_L_tight : W_L.IsTight := RobertsonWeb.comapSubmodule_isTight hW_pi_tight L hL_closed
  let e : P ≃L[ℝ] L :=
    { toFun := fun x ↦ ⟨f x, LinearMap.mem_range_self f.toLinearMap x⟩
      invFun := fun y ↦ y.2.choose
      map_add' := fun x₁ x₂ ↦ Subtype.ext (f.map_add x₁ x₂)
      map_smul' := fun c x ↦ Subtype.ext (f.map_smul c x)
      left_inv := fun x ↦ hf.injective (LinearMap.mem_range_self f.toLinearMap x).choose_spec
      right_inv := fun y ↦ Subtype.ext y.2.choose_spec
      continuous_toFun := f.continuous.subtype_mk _
      continuous_invFun := by
        rw [hf.isInducing.continuous_iff]
        exact continuous_subtype_val.congr fun y ↦ y.2.choose_spec.symm }
  exact ⟨robertsonWebMapCLE e.symm W_L, robertsonWebMapCLE_isOrdered e.symm hW_L_ord,
    robertsonWebMapCLE_isTight e.symm hW_L_tight⟩

/-- Every Hausdorff locally convex PLS-space satisfying the Mackey convergence condition has a
sequential Robertson web. -/
theorem IsPLSSpace.hasSequentialWeb_of_hasMackeyConvergenceCondition {P : Type*}
    [AddCommGroup P] [Module ℝ P] [TopologicalSpace P] [IsTopologicalAddGroup P]
    [ContinuousSMul ℝ P] [LocallyConvexSpace ℝ P] [T2Space P]
    [IsPLSSpace P] [HasMackeyConvergenceCondition P] :
    HasSequentialWeb P := by
  let _ : UniformSpace P := IsTopologicalAddGroup.rightUniformSpace P
  have _ : IsUniformAddGroup P := isUniformAddGroup_of_addCommGroup
  have _ : CompleteSpace P := IsPLSSpace.completeSpace
  have _ : ConvenientSpace P := CompleteSpace.convenientSpace
  obtain ⟨W, _, hW_tight⟩ := IsPLSSpace.exists_tight_robertsonWeb (P := P)
  exact HasSequentialWeb.of_tightWeb_of_convenientSpace_of_mackeyConvergence W hW_tight

end PLSSpace

section NonVacuityWitnesses

/-- The real line `ℝ` is a DFS-space (witnessed by the constant Banach spectrum `ℝ` with identity
connecting maps). -/
theorem isDFSSpace_real : IsDFSSpace ℝ := by
  let B : ℕ → Type := fun _ ↦ ℝ
  let T : ∀ n, B n →L[ℝ] B (n + 1) := fun _ ↦ ContinuousLinearMap.id ℝ ℝ
  let ι : ∀ n, B n →L[ℝ] ℝ := fun _ ↦ ContinuousLinearMap.id ℝ ℝ
  have ht : (inferInstance : TopologicalSpace ℝ) =
      TauCeti.finalLocallyConvexTopology (fun n ↦ (ι n).toLinearMap) :=
    le_antisymm
      (continuous_id_iff_le.mp
        (TauCeti.FinalLocallyConvexTopology.continuous (fun n ↦ (ι n).toLinearMap) 0))
      (continuous_id_iff_le.mp <|
        (TauCeti.FinalLocallyConvexTopology.continuous_iff_continuous_comp
          (fun n ↦ (ι n).toLinearMap) (LinearMap.id : ℝ →ₗ[ℝ] ℝ)).mpr fun _ ↦ continuous_id)
  exact ⟨inferInstance, ⟨B, inferInstance, inferInstance, inferInstance, T, ι,
    fun _ ↦ isCompactOperator_id, fun _ ↦ rfl,
    eq_univ_iff_forall.mpr fun x ↦ mem_iUnion.mpr ⟨0, x, rfl⟩, ht⟩⟩

/-- The countable product `ℕ → ℝ` is a PLS-space. -/
theorem isPLSSpace_pi_nat_real : IsPLSSpace (ℕ → ℝ) :=
  ⟨⟨fun _ ↦ ℝ, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, fun _ ↦ isDFSSpace_real,
    ContinuousLinearMap.id ℝ (ℕ → ℝ), Topology.IsClosedEmbedding.id⟩⟩

/-- The countable locally convex direct sum `ℕ →₀ ℝ` (equipped with the strict inductive topology
of its finite-dimensional prefix subspaces) is a DFS-space. -/
theorem isDFSSpace_finsupp_nat_real :
    let _ := _root_.LocallyConvex.strictInductiveTopology
      LocallyConvex.finsuppSupportedLt LocallyConvex.finsuppSupportedLtTopology
    IsDFSSpace (ℕ →₀ ℝ) := by
  let t := _root_.LocallyConvex.strictInductiveTopology
    LocallyConvex.finsuppSupportedLt LocallyConvex.finsuppSupportedLtTopology
  have hS := LocallyConvex.isStrictInductiveSystem_finsuppSupportedLt
  have ht2 : @T2Space (ℕ →₀ ℝ) t := (LocallyConvex.dieudonneSchwartz_finsupp_nat_real).2.1
  let B : ℕ → Type := fun n ↦ (Fin n → ℝ)
  let T : ∀ n, B n →L[ℝ] B (n + 1) := fun n ↦
    { toFun := fun v i ↦ if h : i.1 < n then v ⟨i.1, h⟩ else 0
      map_add' := fun u v ↦ funext fun i ↦ by
        change (if h : i.1 < n then u ⟨i.1, h⟩ + v ⟨i.1, h⟩ else 0) =
          (if h : i.1 < n then u ⟨i.1, h⟩ else 0) + (if h : i.1 < n then v ⟨i.1, h⟩ else 0)
        split_ifs <;> simp
      map_smul' := fun c v ↦ funext fun i ↦ by
        change (if h : i.1 < n then c * v ⟨i.1, h⟩ else 0) =
          c * if h : i.1 < n then v ⟨i.1, h⟩ else 0
        split_ifs <;> simp
      cont := continuous_pi fun i ↦ by
        split_ifs <;> [exact continuous_apply _; exact continuous_const] }
  let ι_lin : ∀ n, B n →ₗ[ℝ] (ℕ →₀ ℝ) := fun n ↦
    (LocallyConvex.finsuppSupportedLt n).subtype.comp
      ((LocallyConvex.finsuppSupportedLtEquivFin n).symm.toLinearMap)
  have hι_cont : ∀ n, @Continuous (B n) (ℕ →₀ ℝ) inferInstance t (ι_lin n) := fun n ↦ by
    let _ := LocallyConvex.finsuppSupportedLtTopology n
    have hsub : @Continuous (LocallyConvex.finsuppSupportedLt n) (ℕ →₀ ℝ)
        (LocallyConvex.finsuppSupportedLtTopology n) t
        (LocallyConvex.finsuppSupportedLt n).subtype :=
      @_root_.LocallyConvex.strictInductiveTopology_continuous_subtype ℝ (ℕ →₀ ℝ) _ _ _ _ _
        LocallyConvex.finsuppSupportedLt LocallyConvex.finsuppSupportedLtTopology n
    exact hsub.comp (LocallyConvex.finsuppSupportedLtCLE n).symm.continuous
  have ht_eq : t = TauCeti.finalLocallyConvexTopology ι_lin := by
    let tF := TauCeti.finalLocallyConvexTopology ι_lin
    have _ : @IsTopologicalAddGroup (ℕ →₀ ℝ) tF _ :=
      TauCeti.FinalLocallyConvexTopology.instIsTopologicalAddGroup_tauCeti _
    have _ : @ContinuousSMul ℝ (ℕ →₀ ℝ) _ _ tF :=
      TauCeti.FinalLocallyConvexTopology.instContinuousSMulReal_tauCeti _
    have _ : @LocallyConvexSpace ℝ (ℕ →₀ ℝ) _ _ _ _ tF :=
      TauCeti.FinalLocallyConvexTopology.instLocallyConvexSpaceReal_tauCeti _
    refine le_antisymm ?_ ((TauCeti.FinalLocallyConvexTopology.le_iff ι_lin t).mpr hι_cont)
    rw [_root_.LocallyConvex.strictInductiveTopology_le_iff
      (S := LocallyConvex.finsuppSupportedLt) (τ := LocallyConvex.finsuppSupportedLtTopology) tF]
    intro n
    let _ := LocallyConvex.finsuppSupportedLtTopology n
    have hcont_ι : @Continuous (B n) (ℕ →₀ ℝ) inferInstance tF (ι_lin n) :=
      TauCeti.FinalLocallyConvexTopology.continuous ι_lin n
    exact (hcont_ι.comp (LocallyConvex.finsuppSupportedLtCLE n).continuous).congr fun v ↦ by
      change (LocallyConvex.finsuppSupportedLt n).subtype
        ((LocallyConvex.finsuppSupportedLtCLE n).symm (LocallyConvex.finsuppSupportedLtCLE n v)) =
        (LocallyConvex.finsuppSupportedLt n).subtype v
      rw [(LocallyConvex.finsuppSupportedLtCLE n).symm_apply_apply v]
  let _ : TopologicalSpace (ℕ →₀ ℝ) := t
  let ι : ∀ n, B n →L[ℝ] (ℕ →₀ ℝ) := fun n ↦ ⟨ι_lin n, hι_cont n⟩
  have hT_comp : ∀ n, IsCompactOperator (T n) := fun n ↦
    ⟨Metric.closedBall (0 : B (n + 1)) ‖T n‖, isCompact_closedBall (0 : B (n + 1)) ‖T n‖,
      Filter.mem_of_superset (Metric.closedBall_mem_nhds (0 : B n) one_pos) fun v hv ↦ by
        change T n v ∈ Metric.closedBall (0 : B (n + 1)) ‖T n‖
        rw [Metric.mem_closedBall, dist_zero_right] at hv ⊢
        exact ((T n).le_opNorm v).trans (mul_le_of_le_one_right (norm_nonneg _) hv)⟩
  have hι_compat : ∀ n, (ι (n + 1)).comp (T n) = ι n := fun n ↦ by
    ext v k
    change ((LocallyConvex.finsuppSupportedLtEquivFin (n + 1)).symm (T n v) : ℕ →₀ ℝ) k =
      ((LocallyConvex.finsuppSupportedLtEquivFin n).symm v : ℕ →₀ ℝ) k
    by_cases hk : k < n
    · have hk1 : k < n + 1 := Nat.lt_succ_of_lt hk
      rw [LocallyConvex.finsuppSupportedLtEquivFin_symm_apply_coe (n + 1) _ ⟨k, hk1⟩,
        LocallyConvex.finsuppSupportedLtEquivFin_symm_apply_coe n v ⟨k, hk⟩]
      change (if h : k < n then v ⟨k, h⟩ else 0) = v ⟨k, hk⟩
      split_ifs; rfl
    · by_cases hk1 : k < n + 1
      · rw [LocallyConvex.finsuppSupportedLtEquivFin_symm_apply_coe (n + 1) _ ⟨k, hk1⟩,
          LocallyConvex.finsuppSupportedLtEquivFin_symm_apply_of_le n v (not_lt.mp hk)]
        change (if h : k < n then v ⟨k, h⟩ else 0) = 0
        split_ifs; rfl
      · rw [LocallyConvex.finsuppSupportedLtEquivFin_symm_apply_of_le (n + 1) _ (not_lt.mp hk1),
          LocallyConvex.finsuppSupportedLtEquivFin_symm_apply_of_le n v (not_lt.mp hk)]
  have hcov : (⋃ n : ℕ, Set.range (ι n)) = Set.univ := by
    refine eq_univ_iff_forall.mpr fun x ↦ ?_
    obtain ⟨n, hn⟩ := hS.exists_mem x
    refine mem_iUnion.mpr ⟨n, LocallyConvex.finsuppSupportedLtEquivFin n ⟨x, hn⟩, ?_⟩
    ext k; simp [ι, ι_lin]
  exact ⟨ht2, ⟨B, inferInstance, inferInstance, inferInstance, T, ι, hT_comp, hι_compat, hcov,
    ht_eq⟩⟩

/-- The countable locally convex direct sum `ℕ →₀ ℝ` is a PLS-space. -/
theorem isPLSSpace_finsupp_nat_real :
    let _ := _root_.LocallyConvex.strictInductiveTopology
      LocallyConvex.finsuppSupportedLt LocallyConvex.finsuppSupportedLtTopology
    IsPLSSpace (ℕ →₀ ℝ) := by
  let _ := _root_.LocallyConvex.strictInductiveTopology
    LocallyConvex.finsuppSupportedLt LocallyConvex.finsuppSupportedLtTopology
  have _ : IsDFSSpace (ℕ →₀ ℝ) := isDFSSpace_finsupp_nat_real
  exact IsDFSSpace.isPLSSpace

/-- Infinite-dimensional non-metrizable non-vacuity witness: `ℕ →₀ ℝ` with the locally convex
direct sum topology is an infinite-dimensional Hausdorff complete DFS-space and PLS-space that is
neither first-countable nor metrizable, yet still admits a sequential Robertson web. -/
example :
    let t := _root_.LocallyConvex.strictInductiveTopology
      LocallyConvex.finsuppSupportedLt LocallyConvex.finsuppSupportedLtTopology
    ¬ FiniteDimensional ℝ (ℕ →₀ ℝ) ∧
      @IsDFSSpace (ℕ →₀ ℝ) _ _ t ∧
      @IsPLSSpace (ℕ →₀ ℝ) _ _ t ∧
      ¬ @FirstCountableTopology (ℕ →₀ ℝ) t ∧
      ¬ @TopologicalSpace.MetrizableSpace (ℕ →₀ ℝ) t ∧
      @HasSequentialWeb (ℕ →₀ ℝ) _ _ t := by
  let t := _root_.LocallyConvex.strictInductiveTopology
    LocallyConvex.finsuppSupportedLt LocallyConvex.finsuppSupportedLtTopology
  let _ : TopologicalSpace (ℕ →₀ ℝ) := t
  have hds := LocallyConvex.dieudonneSchwartz_finsupp_nat_real
  have hinf : ¬ FiniteDimensional ℝ (ℕ →₀ ℝ) := by
    intro hfin
    have hli : LinearIndependent ℝ (fun n : ℕ ↦ Finsupp.single n (1 : ℝ)) :=
      Finsupp.linearIndependent_single_one ℝ ℕ
    have hle := (hli.comp (Fin.val : Fin (Module.finrank ℝ (ℕ →₀ ℝ) + 1) → ℕ)
      Fin.val_injective).fintype_card_le_finrank
    simp only [Fintype.card_fin] at hle
    omega
  exact ⟨hinf, isDFSSpace_finsupp_nat_real, isPLSSpace_finsupp_nat_real,
    hds.2.2.2.2.2.2.2.2.1, hds.2.2.2.2.2.2.2.2.2,
    @IsDFSSpace.hasSequentialWeb _ _ _ t isDFSSpace_finsupp_nat_real⟩

end NonVacuityWitnesses

end PaperLib

end
