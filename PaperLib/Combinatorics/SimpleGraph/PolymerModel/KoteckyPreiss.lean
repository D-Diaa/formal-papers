module

public import PaperLib.Combinatorics.SimpleGraph.PolymerModel.Basic
public import PaperLib.Combinatorics.SimpleGraph.PolymerModel.TreeDecomposition
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import PaperLib.Combinatorics.SimpleGraph.PolymerModel.Penrose
import PaperLib.Combinatorics.SimpleGraph.PolymerModel.PinnedTreeBound
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Kotecký–Preiss Criterion and Cluster Expansion of `log Ξ`

Analytic convergence theory for the cluster expansion of an abstract polymer model on a finite
incompatibility graph `G : SimpleGraph P`. Combining Penrose's order-free spanning-tree bound on
the Ursell function with the inductive pinned tuple tree-majorant inequality and Mayer's
connected-component factorization, this module establishes the Kotecký–Preiss cluster expansion
theorem, its size-graded regrouping, and the single-polymer `1 / e` sharpness benchmark.

## Main declarations

- **Pinned cluster partial-sum bound**:
  `PaperLib.SimpleGraph.pinned_cluster_partial_sum_le`.
- **Absolute summability & pinned tail bound**:
  `PaperLib.SimpleGraph.summable_abs_clusterWeight_mul_exp`,
  `PaperLib.SimpleGraph.summable_abs_clusterWeight`,
  `PaperLib.SimpleGraph.summable_clusterWeight`,
  `PaperLib.SimpleGraph.tsum_abs_clusterWeight_mul_exp_le`.
- **Cluster expansion of `log Ξ`**:
  `PaperLib.SimpleGraph.exp_tsum_clusterWeight_eq_polymerPartitionFun`,
  `PaperLib.SimpleGraph.log_polymerPartitionFun_eq_tsum_clusterWeight`,
  `PaperLib.SimpleGraph.log_polymerPartitionFun_eq_tsum_length`.
- **Size-graded cluster expansion**:
  `PaperLib.SimpleGraph.finite_polymerCluster_size_eq`,
  `PaperLib.SimpleGraph.summable_finsum_abs_clusterWeight_size`,
  `PaperLib.SimpleGraph.log_polymerPartitionFun_eq_tsum_size`,
  `PaperLib.SimpleGraph.log_polymerPartitionFun_eq_tsum_size_nat`.
- **Single-polymer sharpness & non-convergence**:
  `PaperLib.SimpleGraph.single_polymer_kp_holds`,
  `PaperLib.PolymerModel.single_polymer_log_eq_tsum_pow`,
  `PaperLib.SimpleGraph.not_summable_single_polymer_two`.
-/

public section

open scoped Nat BigOperators

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### 1. Pinned Cluster Partial-Sum Bound -/

section PinnedClusterBound

private lemma pinned_cluster_length_succ_le {P : Type*} [Fintype P] (G : SimpleGraph P)
    (w g : P → ℝ) (m : ℕ) (γ₀ : P) :
    (((m + 1 : ℕ) : ℝ) *
      ∑ᶠ Γ ∈ {Γ : PolymerCluster G | Γ.length = m + 1 ∧
        Γ.tuple ⟨0, Γ.one_le_length⟩ = γ₀},
        |clusterWeight G w Γ| *
          Real.exp (∑ j : Fin Γ.length, g (Γ.tuple j))) ≤
      (1 / (m ! : ℝ)) *
        @Finset.sum {Γ : Fin (m + 1) → P // Γ 0 = γ₀} ℝ _
          (@Finset.univ _ (@Subtype.fintype _ _ (fun _ ↦ Classical.decEq P _ _) _)) fun Γ ↦
          ((spanningTreeFinset (incompGraph G Γ.1)).card : ℝ) *
            (∏ i : Fin (m + 1), |w (Γ.1 i)|) * Real.exp (∑ i : Fin (m + 1), g (Γ.1 i)) := by
  classical
  let S : Set (PolymerCluster G) :=
    {Γ : PolymerCluster G | Γ.length = m + 1 ∧ Γ.tuple ⟨0, Γ.one_le_length⟩ = γ₀}
  have hfin : S.Finite :=
    (finite_polymerCluster_length_le G (m + 1)).subset fun _ h ↦ h.1.le
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin, Finset.mul_sum, Finset.mul_sum]
  let ι : (Γ : PolymerCluster G) → Γ ∈ hfin.toFinset → {Δ : Fin (m + 1) → P // Δ 0 = γ₀} :=
    fun Γ hΓ ↦
      let hS := hfin.mem_toFinset.mp hΓ
      ⟨fun i ↦ Γ.tuple (i.cast hS.1.symm), by
        dsimp only
        have h0 : ((0 : Fin (m + 1)).cast hS.1.symm) = ⟨0, Γ.one_le_length⟩ := rfl
        rw [h0]
        exact hS.2⟩
  have hinj : ∀ (Γ₁ : PolymerCluster G) (h₁ : Γ₁ ∈ hfin.toFinset)
      (Γ₂ : PolymerCluster G) (h₂ : Γ₂ ∈ hfin.toFinset),
      ι Γ₁ h₁ = ι Γ₂ h₂ → Γ₁ = Γ₂ := by
    rintro ⟨k₁, t₁, hc₁⟩ h₁ ⟨k₂, t₂, hc₂⟩ h₂ hEq
    have hk₁ : k₁ = m + 1 := (hfin.mem_toFinset.mp h₁).1
    have hk₂ : k₂ = m + 1 := (hfin.mem_toFinset.mp h₂).1
    subst hk₁; subst hk₂
    have ht : t₁ = t₂ := Subtype.mk.inj hEq
    subst ht; rfl
  have hterm : ∀ (Γ : PolymerCluster G) (hΓ : Γ ∈ hfin.toFinset),
      (((m + 1 : ℕ) : ℝ) *
        (|clusterWeight G w Γ| * Real.exp (∑ j : Fin Γ.length, g (Γ.tuple j)))) ≤
      (1 / (m ! : ℝ)) *
        (((spanningTreeFinset (incompGraph G (ι Γ hΓ).1)).card : ℝ) *
          (∏ i : Fin (m + 1), |w ((ι Γ hΓ).1 i)|) *
          Real.exp (∑ i : Fin (m + 1), g ((ι Γ hΓ).1 i))) := by
    rintro ⟨k, t, hc⟩ hΓ
    have hk : k = m + 1 := (hfin.mem_toFinset.mp hΓ).1
    subst hk
    have hι : (ι ⟨m + 1, t, hc⟩ hΓ).1 = t := rfl
    rw [hι, clusterWeight_def, tupleClusterWeight_def]
    change (((m + 1 : ℕ) : ℝ) *
        (|ursell (incompGraph G t) * ∏ j : Fin (m + 1), w (t j)| *
          Real.exp (∑ j : Fin (m + 1), g (t j)))) ≤ _
    rw [abs_mul, Finset.abs_prod]
    have hurs := abs_ursell_le_card_spanningTreeFinset_div_factorial (incompGraph G t)
    rw [Fintype.card_fin] at hurs
    have hmul_urs : (((m + 1 : ℕ) : ℝ) * |ursell (incompGraph G t)|) ≤
        (1 / (m ! : ℝ)) * ((spanningTreeFinset (incompGraph G t)).card : ℝ) := by
      calc (((m + 1 : ℕ) : ℝ) * |ursell (incompGraph G t)|)
          ≤ ((m + 1 : ℕ) : ℝ) *
              (((spanningTreeFinset (incompGraph G t)).card : ℝ) / (((m + 1)! : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left hurs (Nat.cast_nonneg _)
        _ = (1 / (m ! : ℝ)) * ((spanningTreeFinset (incompGraph G t)).card : ℝ) := by
            rw [Nat.factorial_succ, Nat.cast_mul]
            have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
            have hmf : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
            field_simp
    have hnn : 0 ≤ (∏ i : Fin (m + 1), |w (t i)|) * Real.exp (∑ i : Fin (m + 1), g (t i)) :=
      mul_nonneg (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) (Real.exp_pos _).le
    calc (((m + 1 : ℕ) : ℝ) *
          (|ursell (incompGraph G t)| * (∏ i : Fin (m + 1), |w (t i)|) *
            Real.exp (∑ j : Fin (m + 1), g (t j))))
        = (((m + 1 : ℕ) : ℝ) * |ursell (incompGraph G t)|) *
            ((∏ i : Fin (m + 1), |w (t i)|) * Real.exp (∑ i : Fin (m + 1), g (t i))) := by ring
      _ ≤ ((1 / (m ! : ℝ)) * ((spanningTreeFinset (incompGraph G t)).card : ℝ)) *
            ((∏ i : Fin (m + 1), |w (t i)|) * Real.exp (∑ i : Fin (m + 1), g (t i))) :=
          mul_le_mul_of_nonneg_right hmul_urs hnn
      _ = (1 / (m ! : ℝ)) *
            (((spanningTreeFinset (incompGraph G t)).card : ℝ) *
              (∏ i : Fin (m + 1), |w (t i)|) * Real.exp (∑ i : Fin (m + 1), g (t i))) := by ring
  let T : Finset {Δ : Fin (m + 1) → P // Δ 0 = γ₀} :=
    hfin.toFinset.attach.image fun x ↦ ι x.1 x.2
  calc (∑ Γ ∈ hfin.toFinset,
        ((m + 1 : ℕ) : ℝ) *
          (|clusterWeight G w Γ| * Real.exp (∑ j : Fin Γ.length, g (Γ.tuple j))))
      ≤ ∑ Γ ∈ hfin.toFinset.attach, (1 / (m ! : ℝ)) *
          (((spanningTreeFinset (incompGraph G (ι Γ.1 Γ.2).1)).card : ℝ) *
            (∏ i : Fin (m + 1), |w ((ι Γ.1 Γ.2).1 i)|) *
            Real.exp (∑ i : Fin (m + 1), g ((ι Γ.1 Γ.2).1 i))) := by
        rw [← Finset.sum_attach hfin.toFinset]
        exact Finset.sum_le_sum fun x _ ↦ hterm x.1 x.2
    _ = ∑ Δ ∈ T, (1 / (m ! : ℝ)) *
          (((spanningTreeFinset (incompGraph G Δ.1)).card : ℝ) *
            (∏ i : Fin (m + 1), |w (Δ.1 i)|) *
            Real.exp (∑ i : Fin (m + 1), g (Δ.1 i))) := by
        symm
        exact Finset.sum_image fun x _ y _ hxy ↦ Subtype.ext (hinj x.1 x.2 y.1 y.2 hxy)
    _ ≤ ∑ Δ : {Δ : Fin (m + 1) → P // Δ 0 = γ₀}, (1 / (m ! : ℝ)) *
          (((spanningTreeFinset (incompGraph G Δ.1)).card : ℝ) *
            (∏ i : Fin (m + 1), |w (Δ.1 i)|) *
            Real.exp (∑ i : Fin (m + 1), g (Δ.1 i))) :=
        Finset.sum_le_univ_sum_of_nonneg fun Δ ↦
          mul_nonneg (by positivity)
            (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
              (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)) (Real.exp_pos _).le)

/-- **Pinned cluster partial-sum bound**: under the weighted Kotecký–Preiss inequality
`∑ γ' ∈ incompatFinset G γ, |w γ'| * exp (f γ' + g γ') ≤ f γ`, the length-weighted partial sum
of `|w(Γ)| * exp (∑ j, g(Γ_j))` over clusters `Γ` of length `1 ≤ k ≤ N` pinned at `Γ_0 = γ₀`
is bounded above by `|w γ₀| * exp (f γ₀ + g γ₀)`. -/
theorem pinned_cluster_partial_sum_le {P : Type*} [Fintype P] (G : SimpleGraph P)
    (w f g : P → ℝ)
    (hKP : ∀ γ : P, ∑ γ' ∈ incompatFinset G γ, |w γ'| * Real.exp (f γ' + g γ') ≤ f γ)
    (N : ℕ) (γ₀ : P) :
    (∑ k ∈ Finset.Icc 1 N, (k : ℝ) *
      ∑ᶠ Γ ∈ {Γ : PolymerCluster G | Γ.length = k ∧
        Γ.tuple ⟨0, Γ.one_le_length⟩ = γ₀},
        |clusterWeight G w Γ| *
          Real.exp (∑ j : Fin Γ.length, g (Γ.tuple j))) ≤
      |w γ₀| * Real.exp (f γ₀ + g γ₀) := by
  cases N with
  | zero =>
    have hemp : Finset.Icc 1 0 = ∅ := Finset.Icc_eq_empty (by decide)
    rw [hemp, Finset.sum_empty]
    exact mul_nonneg (abs_nonneg _) (Real.exp_pos _).le
  | succ N' =>
    have hreindex :
        (∑ k ∈ Finset.Icc 1 (N' + 1), (k : ℝ) *
          ∑ᶠ Γ ∈ {Γ : PolymerCluster G | Γ.length = k ∧
            Γ.tuple ⟨0, Γ.one_le_length⟩ = γ₀},
            |clusterWeight G w Γ| * Real.exp (∑ j : Fin Γ.length, g (Γ.tuple j))) =
        ∑ m ∈ Finset.range (N' + 1), ((m + 1 : ℕ) : ℝ) *
          ∑ᶠ Γ ∈ {Γ : PolymerCluster G | Γ.length = m + 1 ∧
            Γ.tuple ⟨0, Γ.one_le_length⟩ = γ₀},
            |clusterWeight G w Γ| * Real.exp (∑ j : Fin Γ.length, g (Γ.tuple j)) := by
      refine Finset.sum_bij (fun k _ ↦ k - 1)
        (fun k hk ↦ by simp only [Finset.mem_Icc] at hk; simp only [Finset.mem_range]; omega)
        (fun k₁ hk₁ k₂ hk₂ h ↦ by simp only [Finset.mem_Icc] at hk₁ hk₂; omega)
        (fun m hm ↦ ⟨m + 1, by
          simp only [Finset.mem_range] at hm; simp only [Finset.mem_Icc]; omega, by omega⟩)
        (fun k hk ↦ by
          have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
          rw [Nat.sub_add_cancel hk1])
    rw [hreindex]
    exact (Finset.sum_le_sum fun m _ ↦ pinned_cluster_length_succ_le G w g m γ₀).trans
      (pinned_tuple_partial_sum_weighted_le G w f g hKP N' γ₀)

end PinnedClusterBound

/-! ### 2. Absolute Summability and Pinned Tail Bound -/

section SummabilityAndTail

private lemma finset_sum_biUnion_le {ι α : Type*} [DecidableEq α]
    (s : Finset ι) (t : ι → Finset α) {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) :
    (∑ x ∈ s.biUnion t, f x) ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s' ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hunion := Finset.sum_union_inter (s₁ := t a) (s₂ := s'.biUnion t) (f := f)
    have hinter : 0 ≤ ∑ x ∈ t a ∩ s'.biUnion t, f x := Finset.sum_nonneg fun x _ ↦ hf x
    linarith

private def permPolymerCluster {P : Type*} (G : SimpleGraph P) {k : ℕ}
    (σ : Equiv.Perm (Fin k)) (Γ : PolymerCluster G) : PolymerCluster G :=
  if h : Γ.length = k then
    ⟨k, ⟨fun j ↦ Γ.tuple (h ▸ σ j), by
      rcases Γ with ⟨len, t, hc⟩
      change len = k at h; subst h
      exact isPolymerCluster_iff.mpr
        ((incompGraphPermIso G t σ).connected_iff.mpr (isPolymerCluster_iff.mp hc))⟩⟩
  else Γ

private lemma permPolymerCluster_inv {P : Type*} (G : SimpleGraph P) {k : ℕ}
    (σ : Equiv.Perm (Fin k)) (Γ : PolymerCluster G) :
    permPolymerCluster G σ.symm (permPolymerCluster G σ Γ) = Γ := by
  rcases Γ with ⟨len, t, hc⟩
  by_cases h : len = k
  · subst h
    have h1 : permPolymerCluster G σ ⟨len, t, hc⟩ =
        ⟨len, ⟨t ∘ σ, isPolymerCluster_iff.mpr
          ((incompGraphPermIso G t σ).connected_iff.mpr (isPolymerCluster_iff.mp hc))⟩⟩ :=
      dite_eq_left rfl
    rw [h1]
    have h2 : permPolymerCluster G σ.symm
        ⟨len, ⟨t ∘ σ, isPolymerCluster_iff.mpr
          ((incompGraphPermIso G t σ).connected_iff.mpr (isPolymerCluster_iff.mp hc))⟩⟩ =
        ⟨len, ⟨(t ∘ σ) ∘ σ.symm, _⟩⟩ := dite_eq_left rfl
    rw [h2]
    refine Sigma.ext rfl (heq_of_eq (Subtype.ext ?_))
    funext j; simp
  · have h1 : permPolymerCluster G σ ⟨len, t, hc⟩ = ⟨len, t, hc⟩ := dite_eq_right h
    have h2 : permPolymerCluster G σ.symm ⟨len, t, hc⟩ = ⟨len, t, hc⟩ := dite_eq_right h
    rw [h1, h2]

private lemma permPolymerCluster_weight_exp {P : Type*} (G : SimpleGraph P) (w g : P → ℝ)
    {k : ℕ} (σ : Equiv.Perm (Fin k)) {Γ : PolymerCluster G} (h : Γ.length = k) :
    let Γ' := permPolymerCluster G σ Γ
    |clusterWeight G w Γ'| * Real.exp (∑ j : Fin Γ'.length, g (Γ'.tuple j)) =
      |clusterWeight G w Γ| * Real.exp (∑ j : Fin Γ.length, g (Γ.tuple j)) := by
  rcases Γ with ⟨len, t, hc⟩
  change len = k at h; subst h
  dsimp only
  have h1 : permPolymerCluster G σ ⟨len, t, hc⟩ =
      ⟨len, ⟨t ∘ σ, isPolymerCluster_iff.mpr
        ((incompGraphPermIso G t σ).connected_iff.mpr (isPolymerCluster_iff.mp hc))⟩⟩ :=
    dite_eq_left rfl
  rw [h1]
  have hcw : clusterWeight G w
      ⟨len, ⟨t ∘ σ, isPolymerCluster_iff.mpr
        ((incompGraphPermIso G t σ).connected_iff.mpr (isPolymerCluster_iff.mp hc))⟩⟩ =
      clusterWeight G w ⟨len, t, hc⟩ := by
    rw [clusterWeight_def, tupleClusterWeight_def, clusterWeight_def, tupleClusterWeight_def]
    change ursell (incompGraph G (t ∘ σ)) * (∏ j : Fin len, w ((t ∘ σ) j)) =
      ursell (incompGraph G t) * (∏ j : Fin len, w (t j))
    rw [Iso.ursell_eq (incompGraphPermIso G t σ)]
    congr 1
    exact Equiv.prod_comp σ fun j ↦ w (t j)
  have hsum : (∑ j : Fin len, g ((t ∘ σ) j)) = ∑ j : Fin len, g (t j) :=
    Equiv.sum_comp σ fun j ↦ g (t j)
  rw [hcw]
  exact congrArg (|clusterWeight G w ⟨len, t, hc⟩| * Real.exp ·) hsum

private lemma coord_pinned_cluster_finsum_eq {P : Type*} [Finite P] (G : SimpleGraph P)
    (w g : P → ℝ) {k : ℕ} (hk : 1 ≤ k) (i : Fin k) (γ' : P) :
    (∑ᶠ Γ ∈ {Γ : PolymerCluster G | ∃ h : Γ.length = k, Γ.tuple (i.cast h.symm) = γ'},
      |clusterWeight G w Γ| * Real.exp (∑ j : Fin Γ.length, g (Γ.tuple j))) =
    ∑ᶠ Γ ∈ {Γ : PolymerCluster G | Γ.length = k ∧ Γ.tuple ⟨0, Γ.one_le_length⟩ = γ'},
      |clusterWeight G w Γ| * Real.exp (∑ j : Fin Γ.length, g (Γ.tuple j)) := by
  let S₁ : Set (PolymerCluster G) :=
    {Γ : PolymerCluster G | ∃ h : Γ.length = k, Γ.tuple (i.cast h.symm) = γ'}
  let S₂ : Set (PolymerCluster G) :=
    {Γ : PolymerCluster G | Γ.length = k ∧ Γ.tuple ⟨0, Γ.one_le_length⟩ = γ'}
  have hfin₁ : S₁.Finite := (finite_polymerCluster_length_le G k).subset fun _ ⟨h, _⟩ ↦ h.le
  have hfin₂ : S₂.Finite := (finite_polymerCluster_length_le G k).subset fun _ h ↦ h.1.le
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin₁, finsum_mem_eq_finite_toFinset_sum _ hfin₂]
  let σ : Equiv.Perm (Fin k) := Equiv.swap ⟨0, hk⟩ i
  refine Finset.sum_nbij' (permPolymerCluster G σ) (permPolymerCluster G σ.symm)
    (fun Γ hΓ ↦ ?_) (fun Γ hΓ ↦ ?_)
    (fun Γ _ ↦ permPolymerCluster_inv G σ Γ)
    (fun Γ _ ↦ permPolymerCluster_inv G σ.symm Γ)
    (fun Γ hΓ ↦ ?_)
  · rcases Γ with ⟨len, t, hc⟩
    obtain ⟨hlen, hti⟩ := hfin₁.mem_toFinset.mp hΓ
    change len = k at hlen; subst hlen
    rw [hfin₂.mem_toFinset]
    have h1 : permPolymerCluster G σ ⟨len, t, hc⟩ =
        ⟨len, ⟨t ∘ σ, isPolymerCluster_iff.mpr
          ((incompGraphPermIso G t σ).connected_iff.mpr (isPolymerCluster_iff.mp hc))⟩⟩ :=
      dite_eq_left rfl
    rw [h1]
    change _ = _ ∧ (t ∘ σ) ⟨0, hk⟩ = γ'
    change t i = γ' at hti
    exact ⟨rfl, by simpa [σ] using hti⟩
  · rcases Γ with ⟨len, t, hc⟩
    obtain ⟨hlen, ht0⟩ := hfin₂.mem_toFinset.mp hΓ
    change len = k at hlen; subst hlen
    rw [hfin₁.mem_toFinset]
    have h1 : permPolymerCluster G σ.symm ⟨len, t, hc⟩ =
        ⟨len, ⟨t ∘ σ.symm, isPolymerCluster_iff.mpr
          ((incompGraphPermIso G t σ.symm).connected_iff.mpr (isPolymerCluster_iff.mp hc))⟩⟩ :=
      dite_eq_left rfl
    rw [h1]
    refine ⟨rfl, ?_⟩
    have hswap : σ.symm i = ⟨0, hk⟩ := by simp [σ]
    change (t ∘ σ.symm) i = γ'
    change t ⟨0, hk⟩ = γ' at ht0
    simpa [Function.comp_apply, hswap] using ht0
  · obtain ⟨hlen, _⟩ := hfin₁.mem_toFinset.mp hΓ
    exact (permPolymerCluster_weight_exp G w g σ hlen).symm

private lemma incompat_cluster_length_finsum_le {P : Type*} [Fintype P] (G : SimpleGraph P)
    (w g : P → ℝ) {k : ℕ} (hk : 1 ≤ k) (γ₀ : P) :
    (∑ᶠ Γ ∈ {Γ : PolymerCluster G | Γ.length = k ∧ ClusterIncompatWith G Γ γ₀},
      |clusterWeight G w Γ| * Real.exp (∑ j : Fin Γ.length, g (Γ.tuple j))) ≤
    ∑ γ' ∈ incompatFinset G γ₀, (k : ℝ) *
      ∑ᶠ Γ ∈ {Γ : PolymerCluster G | Γ.length = k ∧ Γ.tuple ⟨0, Γ.one_le_length⟩ = γ'},
        |clusterWeight G w Γ| * Real.exp (∑ j : Fin Γ.length, g (Γ.tuple j)) := by
  classical
  let wt : PolymerCluster G → ℝ := fun Γ ↦
    |clusterWeight G w Γ| * Real.exp (∑ j : Fin Γ.length, g (Γ.tuple j))
  have hwt_nn : ∀ Γ, 0 ≤ wt Γ := fun _ ↦ mul_nonneg (abs_nonneg _) (Real.exp_pos _).le
  let S : Set (PolymerCluster G) :=
    {Γ : PolymerCluster G | Γ.length = k ∧ ClusterIncompatWith G Γ γ₀}
  have hfinS : S.Finite := (finite_polymerCluster_length_le G k).subset fun _ h ↦ h.1.le
  let F : Fin k × P → Set (PolymerCluster G) := fun p ↦
    {Γ : PolymerCluster G | ∃ h : Γ.length = k, Γ.tuple (p.1.cast h.symm) = p.2}
  have hfinF : ∀ p, (F p).Finite := fun p ↦
    (finite_polymerCluster_length_le G k).subset fun _ ⟨h, _⟩ ↦ h.le
  let idx : Finset (Fin k × P) := Finset.univ ×ˢ incompatFinset G γ₀
  have hsub : hfinS.toFinset ⊆ idx.biUnion (fun p ↦ (hfinF p).toFinset) := by
    intro Γ hΓ
    obtain ⟨hlen, hinc⟩ := hfinS.mem_toFinset.mp hΓ
    obtain ⟨j, hj⟩ := clusterIncompatWith_iff.mp hinc
    refine Finset.mem_biUnion.mpr ⟨(j.cast hlen, Γ.tuple j), ?_, ?_⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_univ _, mem_incompatFinset.mpr hj⟩
    · exact (hfinF _).mem_toFinset.mpr ⟨hlen, congrArg Γ.tuple (Fin.ext rfl)⟩
  rw [finsum_mem_eq_finite_toFinset_sum wt hfinS]
  calc (∑ Γ ∈ hfinS.toFinset, wt Γ)
      ≤ ∑ Γ ∈ idx.biUnion (fun p ↦ (hfinF p).toFinset), wt Γ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ hwt_nn _
    _ ≤ ∑ p ∈ idx, ∑ Γ ∈ (hfinF p).toFinset, wt Γ :=
        finset_sum_biUnion_le idx (fun p ↦ (hfinF p).toFinset) hwt_nn
    _ = ∑ i : Fin k, ∑ γ' ∈ incompatFinset G γ₀,
          ∑ᶠ Γ ∈ {Γ : PolymerCluster G | ∃ h : Γ.length = k, Γ.tuple (i.cast h.symm) = γ'},
            wt Γ := by
        rw [Finset.sum_product]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun γ' _ ↦ ?_
        exact (finsum_mem_eq_finite_toFinset_sum wt (hfinF (i, γ'))).symm
    _ = ∑ γ' ∈ incompatFinset G γ₀, (k : ℝ) *
          ∑ᶠ Γ ∈ {Γ : PolymerCluster G | Γ.length = k ∧ Γ.tuple ⟨0, Γ.one_le_length⟩ = γ'},
            wt Γ := by
        have hstep : ∀ (i : Fin k) (γ' : P),
            (∑ᶠ Γ ∈ {Γ : PolymerCluster G | ∃ h : Γ.length = k, Γ.tuple (i.cast h.symm) = γ'},
              wt Γ) =
            ∑ᶠ Γ ∈ {Γ : PolymerCluster G | Γ.length = k ∧ Γ.tuple ⟨0, Γ.one_le_length⟩ = γ'},
              wt Γ := fun i γ' ↦ coord_pinned_cluster_finsum_eq G w g hk i γ'
        simp_rw [hstep]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun γ' _ ↦ ?_
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **Weighted cluster absolute summability**: under the Kotecký–Preiss inequality
`∑ γ' ∈ incompatFinset G γ, |w γ'| * exp (f γ' + g γ') ≤ f γ`, the family
`Γ ↦ |w(Γ)| * exp (∑ j, g(Γ_j))` over `PolymerCluster G` is summable. -/
theorem summable_abs_clusterWeight_mul_exp {P : Type*} [Fintype P] (G : SimpleGraph P)
    (w f g : P → ℝ)
    (hKP : ∀ γ : P, ∑ γ' ∈ incompatFinset G γ, |w γ'| * Real.exp (f γ' + g γ') ≤ f γ) :
    Summable (fun Γ : PolymerCluster G ↦
      |clusterWeight G w Γ| * Real.exp (∑ j : Fin Γ.length, g (Γ.tuple j))) := by
  classical
  let wt : PolymerCluster G → ℝ := fun Γ ↦
    |clusterWeight G w Γ| * Real.exp (∑ j : Fin Γ.length, g (Γ.tuple j))
  have hwt_nn : ∀ Γ, 0 ≤ wt Γ := fun _ ↦ mul_nonneg (abs_nonneg _) (Real.exp_pos _).le
  refine summable_of_sum_le hwt_nn (c := ∑ γ₀ : P, |w γ₀| * Real.exp (f γ₀ + g γ₀)) fun u ↦ ?_
  let N := u.sup PolymerCluster.length
  let Pset : ℕ → P → Set (PolymerCluster G) := fun k γ₀ ↦
    {Γ : PolymerCluster G | Γ.length = k ∧ Γ.tuple ⟨0, Γ.one_le_length⟩ = γ₀}
  have hfinP : ∀ k γ₀, (Pset k γ₀).Finite := fun k _ ↦
    (finite_polymerCluster_length_le G k).subset fun _ h ↦ h.1.le
  let idx : Finset (ℕ × P) := Finset.Icc 1 N ×ˢ Finset.univ
  have hsub : u ⊆ idx.biUnion (fun p ↦ (hfinP p.1 p.2).toFinset) := by
    intro Γ hΓ
    refine Finset.mem_biUnion.mpr ⟨(Γ.length, Γ.tuple ⟨0, Γ.one_le_length⟩), ?_, ?_⟩
    · exact Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr ⟨Γ.one_le_length, Finset.le_sup (f := PolymerCluster.length) hΓ⟩,
          Finset.mem_univ _⟩
    · exact (hfinP _ _).mem_toFinset.mpr ⟨rfl, rfl⟩
  calc (∑ Γ ∈ u, wt Γ)
      ≤ ∑ Γ ∈ idx.biUnion (fun p ↦ (hfinP p.1 p.2).toFinset), wt Γ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ hwt_nn _
    _ ≤ ∑ p ∈ idx, ∑ Γ ∈ (hfinP p.1 p.2).toFinset, wt Γ :=
        finset_sum_biUnion_le idx (fun p ↦ (hfinP p.1 p.2).toFinset) hwt_nn
    _ = ∑ γ₀ : P, ∑ k ∈ Finset.Icc 1 N, ∑ᶠ Γ ∈ Pset k γ₀, wt Γ := by
        rw [Finset.sum_product, Finset.sum_comm]
        refine Finset.sum_congr rfl fun γ₀ _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
        exact (finsum_mem_eq_finite_toFinset_sum wt (hfinP k γ₀)).symm
    _ ≤ ∑ γ₀ : P, ∑ k ∈ Finset.Icc 1 N, (k : ℝ) * ∑ᶠ Γ ∈ Pset k γ₀, wt Γ := by
        refine Finset.sum_le_sum fun γ₀ _ ↦ Finset.sum_le_sum fun k hk ↦ ?_
        have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr (Finset.mem_Icc.mp hk).1
        have hnn : 0 ≤ ∑ᶠ Γ ∈ Pset k γ₀, wt Γ := by
          rw [finsum_mem_eq_finite_toFinset_sum wt (hfinP k γ₀)]
          exact Finset.sum_nonneg fun _ _ ↦ hwt_nn _
        exact le_mul_of_one_le_left hnn hk1
    _ ≤ ∑ γ₀ : P, |w γ₀| * Real.exp (f γ₀ + g γ₀) :=
        Finset.sum_le_sum fun γ₀ _ ↦ pinned_cluster_partial_sum_le G w f g hKP N γ₀

/-- **Absolute summability of cluster weights**: under `0 ≤ g` and the Kotecký–Preiss hypothesis,
`Γ ↦ |clusterWeight G w Γ|` is summable over `PolymerCluster G`. -/
theorem summable_abs_clusterWeight {P : Type*} [Fintype P] (G : SimpleGraph P)
    (w f g : P → ℝ) (hg : ∀ γ, 0 ≤ g γ)
    (hKP : ∀ γ : P, ∑ γ' ∈ incompatFinset G γ, |w γ'| * Real.exp (f γ' + g γ') ≤ f γ) :
    Summable (fun Γ : PolymerCluster G ↦ |clusterWeight G w Γ|) :=
  (summable_abs_clusterWeight_mul_exp G w f g hKP).of_nonneg_of_le (fun _ ↦ abs_nonneg _)
    fun Γ ↦ le_mul_of_one_le_right (abs_nonneg _)
      (Real.one_le_exp (Finset.sum_nonneg fun j _ ↦ hg (Γ.tuple j)))

/-- **Summability of cluster weights**: under `0 ≤ g` and the Kotecký–Preiss hypothesis,
`clusterWeight G w` is summable over `PolymerCluster G`. -/
theorem summable_clusterWeight {P : Type*} [Fintype P] (G : SimpleGraph P)
    (w f g : P → ℝ) (hg : ∀ γ, 0 ≤ g γ)
    (hKP : ∀ γ : P, ∑ γ' ∈ incompatFinset G γ, |w γ'| * Real.exp (f γ' + g γ') ≤ f γ) :
    Summable (clusterWeight G w) :=
  (summable_abs_clusterWeight G w f g hg hKP).of_norm

/-- **Kotecký–Preiss pinned cluster tail bound**: under
`∑ γ' ∈ incompatFinset G γ, |w γ'| * exp (f γ' + g γ') ≤ f γ`, for every polymer `γ₀ : P`,
the sum of `|w(Γ)| * exp (∑ j, g(Γ_j))` over all clusters `Γ` incompatible with `γ₀` is at
most `f γ₀`. -/
theorem tsum_abs_clusterWeight_mul_exp_le {P : Type*} [Fintype P] (G : SimpleGraph P)
    (w f g : P → ℝ)
    (hKP : ∀ γ : P, ∑ γ' ∈ incompatFinset G γ, |w γ'| * Real.exp (f γ' + g γ') ≤ f γ)
    (γ₀ : P) :
    (∑' Γ : {Γ : PolymerCluster G // ClusterIncompatWith G Γ γ₀},
      |clusterWeight G w Γ.1| *
        Real.exp (∑ j : Fin Γ.1.length, g (Γ.1.tuple j))) ≤ f γ₀ := by
  classical
  let wt : PolymerCluster G → ℝ := fun Γ ↦
    |clusterWeight G w Γ| * Real.exp (∑ j : Fin Γ.length, g (Γ.tuple j))
  have hwt_nn : ∀ Γ, 0 ≤ wt Γ := fun _ ↦ mul_nonneg (abs_nonneg _) (Real.exp_pos _).le
  refine Real.tsum_le_of_sum_le (fun x ↦ hwt_nn x.1) fun u ↦ ?_
  let N := u.sup fun x ↦ x.1.length
  let Sk : ℕ → Set (PolymerCluster G) := fun k ↦
    {Γ : PolymerCluster G | Γ.length = k ∧ ClusterIncompatWith G Γ γ₀}
  have hfinSk : ∀ k, (Sk k).Finite := fun k ↦
    (finite_polymerCluster_length_le G k).subset fun _ h ↦ h.1.le
  have hsub : u.image Subtype.val ⊆ (Finset.Icc 1 N).biUnion (fun k ↦ (hfinSk k).toFinset) := by
    intro Γ hΓ
    rcases Finset.mem_image.mp hΓ with ⟨x, hx, rfl⟩
    refine Finset.mem_biUnion.mpr ⟨x.1.length, ?_, ?_⟩
    · exact Finset.mem_Icc.mpr ⟨x.1.one_le_length, Finset.le_sup (f := fun y ↦ y.1.length) hx⟩
    · exact (hfinSk _).mem_toFinset.mpr ⟨rfl, x.2⟩
  calc (∑ x ∈ u, wt x.1)
      = ∑ Γ ∈ u.image Subtype.val, wt Γ :=
        (Finset.sum_image fun _ _ _ _ h ↦ Subtype.ext h).symm
    _ ≤ ∑ Γ ∈ (Finset.Icc 1 N).biUnion (fun k ↦ (hfinSk k).toFinset), wt Γ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ hwt_nn _
    _ ≤ ∑ k ∈ Finset.Icc 1 N, ∑ Γ ∈ (hfinSk k).toFinset, wt Γ :=
        finset_sum_biUnion_le (Finset.Icc 1 N) (fun k ↦ (hfinSk k).toFinset) hwt_nn
    _ = ∑ k ∈ Finset.Icc 1 N, ∑ᶠ Γ ∈ Sk k, wt Γ :=
        Finset.sum_congr rfl fun k _ ↦ (finsum_mem_eq_finite_toFinset_sum wt (hfinSk k)).symm
    _ ≤ ∑ k ∈ Finset.Icc 1 N, ∑ γ' ∈ incompatFinset G γ₀, (k : ℝ) *
          ∑ᶠ Γ ∈ {Γ : PolymerCluster G | Γ.length = k ∧ Γ.tuple ⟨0, Γ.one_le_length⟩ = γ'},
            wt Γ :=
        Finset.sum_le_sum fun k hk ↦
          incompat_cluster_length_finsum_le G w g (Finset.mem_Icc.mp hk).1 γ₀
    _ = ∑ γ' ∈ incompatFinset G γ₀, ∑ k ∈ Finset.Icc 1 N, (k : ℝ) *
          ∑ᶠ Γ ∈ {Γ : PolymerCluster G | Γ.length = k ∧ Γ.tuple ⟨0, Γ.one_le_length⟩ = γ'},
            wt Γ := Finset.sum_comm
    _ ≤ ∑ γ' ∈ incompatFinset G γ₀, |w γ'| * Real.exp (f γ' + g γ') :=
        Finset.sum_le_sum fun γ' _ ↦ pinned_cluster_partial_sum_le G w f g hKP N γ'
    _ ≤ f γ₀ := hKP γ₀

end SummabilityAndTail

/-! ### 3. Cluster Expansion of `log Ξ` and Fiberwise Regrouping -/

section ClusterExpansionLog

private lemma summable_tsum_fiberwise {α β : Type*} {f : α → ℝ} (hf : Summable f) (g : α → β) :
    (∑' y : β, ∑' x : g ⁻¹' {y}, f x.1) = ∑' x : α, f x := by
  apply HasSum.tsum_eq
  exact ((Equiv.sigmaFiberEquiv g).hasSum_iff.mpr hf.hasSum).sigma fun _ ↦
    (hf.comp_injective Subtype.val_injective).hasSum

private lemma summable_pi_prod_of_abs {α : Type*} {a : α → ℝ} (ha : Summable fun x ↦ |a x|)
    (r : ℕ) :
    (Summable fun xs : Fin r → α ↦ ∏ m : Fin r, |a (xs m)|) ∧
      (Summable fun xs : Fin r → α ↦ ∏ m : Fin r, a (xs m)) ∧
      (∑' xs : Fin r → α, ∏ m : Fin r, |a (xs m)|) = (∑' x : α, |a x|) ^ r ∧
      (∑' xs : Fin r → α, ∏ m : Fin r, a (xs m)) = (∑' x : α, a x) ^ r := by
  induction r with
  | zero =>
    refine ⟨hasSum_fintype _ |>.summable, hasSum_fintype _ |>.summable, ?_, ?_⟩ <;>
      simp [tsum_fintype]
  | succ r ih =>
    obtain ⟨ih_abs, ih_val, ih_tsum_abs, ih_tsum_val⟩ := ih
    let e : (α × (Fin r → α)) ≃ (Fin (r + 1) → α) := Fin.consEquiv fun _ ↦ α
    have hprod_abs : Summable fun p : α × (Fin r → α) ↦ |a p.1| * ∏ m : Fin r, |a (p.2 m)| :=
      Summable.mul_of_nonneg ha ih_abs (fun _ ↦ abs_nonneg _)
        (fun _ ↦ Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)
    have hprod_val : Summable fun p : α × (Fin r → α) ↦ a p.1 * ∏ m : Fin r, a (p.2 m) :=
      hprod_abs.of_norm_bounded fun p ↦ by
        rw [Real.norm_eq_abs, abs_mul, Finset.abs_prod]
    have heq_abs : ((fun xs : Fin (r + 1) → α ↦ ∏ m : Fin (r + 1), |a (xs m)|) ∘ e) =
        fun p ↦ |a p.1| * ∏ m : Fin r, |a (p.2 m)| :=
      funext fun p ↦ Fin.prod_univ_succ fun m ↦ |a (e p m)|
    have heq_val : ((fun xs : Fin (r + 1) → α ↦ ∏ m : Fin (r + 1), a (xs m)) ∘ e) =
        fun p ↦ a p.1 * ∏ m : Fin r, a (p.2 m) :=
      funext fun p ↦ Fin.prod_univ_succ fun m ↦ a (e p m)
    have hs_abs : Summable fun xs : Fin (r + 1) → α ↦ ∏ m : Fin (r + 1), |a (xs m)| := by
      rw [← e.summable_iff, heq_abs]
      exact hprod_abs
    have hs_val : Summable fun xs : Fin (r + 1) → α ↦ ∏ m : Fin (r + 1), a (xs m) := by
      rw [← e.summable_iff, heq_val]
      exact hprod_val
    have ha_val : Summable a := ha.of_norm_bounded fun x ↦ (Real.norm_eq_abs (a x)).le
    refine ⟨hs_abs, hs_val, ?_, ?_⟩
    · rw [← e.tsum_eq]
      change (∑' p : α × (Fin r → α), ((fun xs ↦ ∏ m, |a (xs m)|) ∘ e) p) = _
      rw [heq_abs, ← ha.tsum_mul_tsum ih_abs hprod_abs, ih_tsum_abs, pow_succ']
    · rw [← e.tsum_eq]
      change (∑' p : α × (Fin r → α), ((fun xs ↦ ∏ m, a (xs m)) ∘ e) p) = _
      rw [heq_val, ← ha_val.tsum_mul_tsum ih_val hprod_val, ih_tsum_val, pow_succ']

private lemma exp_tsum_eq_one_add_tsum_length {α : Type*} {a : α → ℝ}
    (ha : Summable fun x ↦ |a x|) (L : α → ℕ) (hL_pos : ∀ x, 1 ≤ L x)
    (hL_fin : ∀ r k : ℕ, {xs : Fin r → α | ∑ m : Fin r, L (xs m) = k}.Finite) :
    Real.exp (∑' x : α, a x) =
      1 + ∑' k : ℕ, if k = 0 then 0 else
        ∑ r ∈ Finset.Icc 1 k, (1 / (r ! : ℝ)) *
          ∑ᶠ xs ∈ {xs : Fin r → α | ∑ m : Fin r, L (xs m) = k},
            ∏ m : Fin r, a (xs m) := by
  classical
  let S : ℝ := ∑' x : α, a x
  let A : ℝ := ∑' x : α, |a x|
  have hexp_abs : Summable fun n : ℕ ↦ A ^ n / (n ! : ℝ) := Real.summable_pow_div_factorial A
  have hexp_S : Summable fun n : ℕ ↦ S ^ n / (n ! : ℝ) := Real.summable_pow_div_factorial S
  let term : (Σ r : {r : ℕ // 1 ≤ r}, (Fin r.1 → α)) → ℝ :=
    fun p ↦ (1 / (p.1.1 ! : ℝ)) * ∏ m : Fin p.1.1, a (p.2 m)
  let termAbs : (Σ r : {r : ℕ // 1 ≤ r}, (Fin r.1 → α)) → ℝ :=
    fun p ↦ (1 / (p.1.1 ! : ℝ)) * ∏ m : Fin p.1.1, |a (p.2 m)|
  have habs_dom : Summable termAbs := by
    refine (summable_sigma_of_nonneg (f := termAbs) fun p ↦
      mul_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg _))
        (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)).mpr
      ⟨fun r ↦ Summable.mul_left (1 / (r.1 ! : ℝ)) (summable_pi_prod_of_abs ha r.1).1, ?_⟩
    have htsum_r : (fun r : {r : ℕ // 1 ≤ r} ↦
        ∑' xs : Fin r.1 → α, (1 / (r.1 ! : ℝ)) * ∏ m : Fin r.1, |a (xs m)|) =
        fun r ↦ A ^ r.1 / (r.1 ! : ℝ) :=
      funext fun r ↦ by
        rw [tsum_mul_left, (summable_pi_prod_of_abs ha r.1).2.2.1, one_div_mul_eq_div]
    change Summable fun r : {r : ℕ // 1 ≤ r} ↦
      ∑' xs : Fin r.1 → α, (1 / (r.1 ! : ℝ)) * ∏ m : Fin r.1, |a (xs m)|
    rw [htsum_r]
    exact hexp_abs.comp_injective Subtype.val_injective
  have hsum_dom : Summable term :=
    habs_dom.of_norm_bounded fun p ↦ by
      simp only [term, termAbs, Real.norm_eq_abs, abs_mul, Finset.abs_prod]
      rw [abs_of_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg _))]
  have hslice_dom : ∀ r : {r : ℕ // 1 ≤ r}, Summable fun xs : Fin r.1 → α ↦ term ⟨r, xs⟩ :=
    fun r ↦ Summable.mul_left (1 / (r.1 ! : ℝ)) (summable_pi_prod_of_abs ha r.1).2.1
  have hwayA : Real.exp S = 1 + ∑' p, term p := by
    have hexp_eq : Real.exp S = ∑' n : ℕ, S ^ n / (n ! : ℝ) := by
      rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    rw [hexp_eq, hexp_S.tsum_eq_zero_add]
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
    congr 1
    rw [hsum_dom.tsum_sigma' hslice_dom]
    have hinner : ∀ r : {r : ℕ // 1 ≤ r},
        (∑' xs : Fin r.1 → α, term ⟨r, xs⟩) = S ^ r.1 / (r.1 ! : ℝ) := fun r ↦ by
      simp only [term]
      rw [tsum_mul_left, (summable_pi_prod_of_abs ha r.1).2.2.2, one_div_mul_eq_div]
    simp_rw [hinner]
    let ePos : ℕ ≃ {r : ℕ // 1 ≤ r} :=
      { toFun := fun n ↦ ⟨n + 1, Nat.succ_pos n⟩
        invFun := fun r ↦ r.1 - 1
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨r, hr⟩ ↦ Subtype.ext (Nat.sub_add_cancel hr) }
    exact ePos.tsum_eq fun r ↦ S ^ r.1 / (r.1 ! : ℝ)
  let totLen : (Σ r : {r : ℕ // 1 ≤ r}, (Fin r.1 → α)) → ℕ :=
    fun p ↦ ∑ m : Fin p.1.1, L (p.2 m)
  rw [hwayA, ← summable_tsum_fiberwise hsum_dom totLen]
  congr 1
  refine tsum_congr fun k ↦ ?_
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · simp only [↓reduceIte]
    have hemp : IsEmpty (totLen ⁻¹' {0}) := ⟨fun ⟨⟨⟨r, hr⟩, xs⟩, h0⟩ ↦ by
      change ∑ m : Fin r, L (xs m) = 0 at h0
      have h1 : 1 ≤ L (xs ⟨0, hr⟩) := hL_pos (xs ⟨0, hr⟩)
      have hle : L (xs ⟨0, hr⟩) ≤ ∑ m : Fin r, L (xs m) :=
        Finset.single_le_sum (f := fun m : Fin r ↦ L (xs m))
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (⟨0, hr⟩ : Fin r))
      omega⟩
    exact tsum_empty
  · rw [ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hk_pos.ne']
    let FinFib := Σ r : Finset.Icc 1 k, (hL_fin r.1 k).toFinset
    let eFib : FinFib ≃ totLen ⁻¹' {k} :=
      { toFun := fun ⟨⟨r, hr⟩, ⟨xs, hxs⟩⟩ ↦
          ⟨⟨⟨r, (Finset.mem_Icc.mp hr).1⟩, xs⟩, (hL_fin r k).mem_toFinset.mp hxs⟩
        invFun := fun ⟨⟨⟨r, hr⟩, xs⟩, hlen⟩ ↦
          have hr_le : r ≤ k := by
            calc r = ∑ _m : Fin r, 1 := by
                  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
              _ ≤ ∑ m : Fin r, L (xs m) := Finset.sum_le_sum fun m _ ↦ hL_pos (xs m)
              _ = k := hlen
          ⟨⟨r, Finset.mem_Icc.mpr ⟨hr, hr_le⟩⟩, ⟨xs, (hL_fin r k).mem_toFinset.mpr hlen⟩⟩
        left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl
        right_inv := fun ⟨⟨⟨_, _⟩, _⟩, _⟩ ↦ rfl }
    rw [← eFib.tsum_eq, tsum_fintype, Fintype.sum_sigma]
    have hinner_x : ∀ x : Finset.Icc 1 k,
        (∑ y : (hL_fin x.1 k).toFinset, term (eFib ⟨x, y⟩).1) =
          (1 / (x.1 ! : ℝ)) *
            ∑ᶠ xs ∈ {xs : Fin x.1 → α | ∑ m : Fin x.1, L (xs m) = k},
              ∏ m : Fin x.1, a (xs m) := by
      rintro ⟨r, _⟩
      rw [finsum_mem_eq_finite_toFinset_sum _ (hL_fin r k), Finset.mul_sum,
        ← Finset.sum_coe_sort (hL_fin r k).toFinset]
      rfl
    simp_rw [hinner_x]
    exact Finset.sum_coe_sort (Finset.Icc 1 k) fun r : ℕ ↦
      (1 / (r ! : ℝ)) *
        ∑ᶠ xs ∈ {xs : Fin r → α | ∑ m : Fin r, L (xs m) = k}, ∏ m : Fin r, a (xs m)

private lemma exp_tsum_clusterWeight_of_summable_abs {P : Type*} [Fintype P] (G : SimpleGraph P)
    (w : P → ℝ) (habssum : Summable fun Γ : PolymerCluster G ↦ |clusterWeight G w Γ|) :
    Real.exp (∑' Γ : PolymerCluster G, clusterWeight G w Γ) = polymerPartitionFun G w := by
  rw [exp_tsum_eq_one_add_tsum_length habssum PolymerCluster.length
    PolymerCluster.one_le_length (finite_pi_polymerCluster_sum_length_eq G)]
  have hsupp : ∀ k : ℕ, k ∉ Finset.Icc 1 (Fintype.card P) →
      (if k = 0 then (0 : ℝ) else
        ∑ r ∈ Finset.Icc 1 k, (1 / (r ! : ℝ)) *
          ∑ᶠ Γs ∈ {Γs : Fin r → PolymerCluster G | ∑ m : Fin r, (Γs m).length = k},
            ∏ m : Fin r, clusterWeight G w (Γs m)) = 0 := by
    intro k hk_not
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · simp
    · rw [ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hk_pos.ne']
      have hk1 : 1 ≤ k := hk_pos
      have hk_gt : Fintype.card P < k := by
        simp only [Finset.mem_Icc, not_and, not_le] at hk_not
        exact hk_not hk1
      rw [← component_factorization_sum_eq_mayer G w hk1]
      exact mayer_ordered_tuple_sum_eq_zero_of_lt G w hk_gt
  rw [tsum_eq_sum hsupp, component_factorization_sum_eq_indep G w]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  exact ite_eq_right_iff.mpr fun h0 ↦ absurd h0 (by omega)

private lemma tsum_fiber_finsum_eq {α : Type*} {a : α → ℝ} (ha : Summable fun x ↦ |a x|)
    (φ : α → ℕ) (hfin : ∀ m : ℕ, {x : α | φ x = m}.Finite) :
    (Summable fun m : ℕ ↦ ∑ᶠ x ∈ {x : α | φ x = m}, |a x|) ∧
      (∑' x : α, a x) = ∑' m : ℕ, ∑ᶠ x ∈ {x : α | φ x = m}, a x := by
  have hfib_eq : ∀ (g : α → ℝ) (m : ℕ),
      (∑' y : φ ⁻¹' {m}, g y.1) = ∑ᶠ x ∈ {x : α | φ x = m}, g x := by
    intro g m
    rw [finsum_mem_eq_finite_toFinset_sum g (hfin m)]
    let e : (hfin m).toFinset ≃ φ ⁻¹' {m} :=
      { toFun := fun x ↦ ⟨x.1, (hfin m).mem_toFinset.mp x.2⟩
        invFun := fun y ↦ ⟨y.1, (hfin m).mem_toFinset.mpr y.2⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    rw [← e.tsum_eq, tsum_fintype]
    exact Finset.sum_coe_sort (hfin m).toFinset g
  let eTot : (Σ m : ℕ, φ ⁻¹' {m}) ≃ α :=
    { toFun := fun p ↦ p.2.1
      invFun := fun x ↦ ⟨φ x, ⟨x, rfl⟩⟩
      left_inv := fun ⟨m, ⟨x, hx⟩⟩ ↦ by change φ x = m at hx; subst hx; rfl
      right_inv := fun _ ↦ rfl }
  have hsigma : Summable fun p : Σ m : ℕ, φ ⁻¹' {m} ↦ |a p.2.1| :=
    eTot.summable_iff.mpr ha
  have hm_sum : Summable fun m : ℕ ↦ ∑' y : φ ⁻¹' {m}, |a y.1| :=
    ((summable_sigma_of_nonneg (f := fun p : Σ m : ℕ, φ ⁻¹' {m} ↦ |a p.2.1|)
      fun _ ↦ abs_nonneg _).mp hsigma).2
  have hm_eq : (fun m : ℕ ↦ ∑' y : φ ⁻¹' {m}, |a y.1|) =
      fun m ↦ ∑ᶠ x ∈ {x : α | φ x = m}, |a x| :=
    funext (hfib_eq fun x ↦ |a x|)
  rw [hm_eq] at hm_sum
  refine ⟨hm_sum, ?_⟩
  rw [← summable_tsum_fiberwise ha.of_norm φ]
  exact tsum_congr (hfib_eq a)

private lemma tsum_fiber_finsum_succ_eq {α : Type*} {a : α → ℝ} (ha : Summable fun x ↦ |a x|)
    (φ : α → ℕ) (hpos : ∀ x : α, 1 ≤ φ x) (hfin : ∀ m : ℕ, {x : α | φ x = m}.Finite) :
    (Summable fun m : ℕ ↦ ∑ᶠ x ∈ {x : α | φ x = m + 1}, |a x|) ∧
      (∑' x : α, a x) = ∑' m : ℕ, ∑ᶠ x ∈ {x : α | φ x = m + 1}, a x := by
  obtain ⟨hsum_abs, htsum⟩ := tsum_fiber_finsum_eq ha φ hfin
  refine ⟨hsum_abs.comp_injective Nat.succ_injective, ?_⟩
  have hsum_val : Summable fun m : ℕ ↦ ∑ᶠ x ∈ {x : α | φ x = m}, a x := by
    refine hsum_abs.of_norm_bounded fun m ↦ ?_
    rw [Real.norm_eq_abs, finsum_mem_eq_finite_toFinset_sum a (hfin m),
      finsum_mem_eq_finite_toFinset_sum (fun x ↦ |a x|) (hfin m)]
    exact Finset.abs_sum_le_sum_abs a (hfin m).toFinset
  rw [htsum, hsum_val.tsum_eq_zero_add]
  have h0 : {x : α | φ x = 0} = ∅ := by
    ext x
    change φ x = 0 ↔ False
    simp only [iff_false]
    have hx := hpos x
    omega
  rw [h0, finsum_mem_empty, zero_add]

/-- **Exponential cluster expansion identity**: for nonnegative polymer weights `w`, nonnegative
`g`, and `f` satisfying the Kotecký–Preiss condition
`∑ γ' ∈ incompatFinset G γ, w γ' * exp (f γ' + g γ') ≤ f γ`,
`exp (∑' Γ, clusterWeight G w Γ) = polymerPartitionFun G w`. -/
theorem exp_tsum_clusterWeight_eq_polymerPartitionFun {P : Type*} [Fintype P] (G : SimpleGraph P)
    (w f g : P → ℝ) (hw : ∀ γ, 0 ≤ w γ) (hg : ∀ γ, 0 ≤ g γ)
    (hKP : ∀ γ : P, ∑ γ' ∈ incompatFinset G γ, w γ' * Real.exp (f γ' + g γ') ≤ f γ) :
    Real.exp (∑' Γ : PolymerCluster G, clusterWeight G w Γ) = polymerPartitionFun G w := by
  have hKP_abs : ∀ γ : P,
      ∑ γ' ∈ incompatFinset G γ, |w γ'| * Real.exp (f γ' + g γ') ≤ f γ :=
    fun γ ↦ by
      refine (Finset.sum_congr rfl fun γ' _ ↦ ?_).le.trans (hKP γ)
      rw [abs_of_nonneg (hw γ')]
  exact exp_tsum_clusterWeight_of_summable_abs G w
    (summable_abs_clusterWeight G w f g hg hKP_abs)

/-- **Kotecký–Preiss cluster expansion of `log Ξ`**: under `0 ≤ w`, `0 ≤ g`, and the
Kotecký–Preiss inequality, `log (polymerPartitionFun G w) = ∑' Γ, clusterWeight G w Γ`. -/
theorem log_polymerPartitionFun_eq_tsum_clusterWeight {P : Type*} [Fintype P] (G : SimpleGraph P)
    (w f g : P → ℝ) (hw : ∀ γ, 0 ≤ w γ) (hg : ∀ γ, 0 ≤ g γ)
    (hKP : ∀ γ : P, ∑ γ' ∈ incompatFinset G γ, w γ' * Real.exp (f γ' + g γ') ≤ f γ) :
    Real.log (polymerPartitionFun G w) = ∑' Γ : PolymerCluster G, clusterWeight G w Γ := by
  rw [← exp_tsum_clusterWeight_eq_polymerPartitionFun G w f g hw hg hKP, Real.log_exp]

/-- **Length-graded cluster expansion of `log Ξ`**: under `0 ≤ w`, `0 ≤ g`, and the
Kotecký–Preiss inequality,
`log (polymerPartitionFun G w) = ∑' k : ℕ, ∑ᶠ Γ ∈ {Γ | Γ.length = k + 1}, clusterWeight G w Γ`. -/
theorem log_polymerPartitionFun_eq_tsum_length {P : Type*} [Fintype P] (G : SimpleGraph P)
    (w f g : P → ℝ) (hw : ∀ γ, 0 ≤ w γ) (hg : ∀ γ, 0 ≤ g γ)
    (hKP : ∀ γ : P, ∑ γ' ∈ incompatFinset G γ, w γ' * Real.exp (f γ' + g γ') ≤ f γ) :
    Real.log (polymerPartitionFun G w) =
      ∑' k : ℕ, ∑ᶠ Γ ∈ {Γ : PolymerCluster G | Γ.length = k + 1}, clusterWeight G w Γ := by
  have hKP_abs : ∀ γ : P,
      ∑ γ' ∈ incompatFinset G γ, |w γ'| * Real.exp (f γ' + g γ') ≤ f γ :=
    fun γ ↦ (Finset.sum_congr rfl fun γ' _ ↦ by rw [abs_of_nonneg (hw γ')]).le.trans (hKP γ)
  rw [log_polymerPartitionFun_eq_tsum_clusterWeight G w f g hw hg hKP]
  exact (tsum_fiber_finsum_succ_eq (summable_abs_clusterWeight G w f g hg hKP_abs)
    PolymerCluster.length PolymerCluster.one_le_length
    (fun m ↦ (finite_polymerCluster_length_le G m).subset fun _ h ↦ h.le)).2

end ClusterExpansionLog

/-! ### 4. Size-Graded Cluster Expansion -/

section SizeGradedExpansion

/-- For a finite polymer set `P` and any order function `ord : P → ℕ` with `1 ≤ ord γ` for all
`γ`, there are only finitely many polymer clusters `Γ` of prescribed size `Γ.size ord = m`. -/
theorem finite_polymerCluster_size_eq {P : Type*} [Finite P] (G : SimpleGraph P) {ord : P → ℕ}
    (hord : ∀ γ, 1 ≤ ord γ) (m : ℕ) :
    {Γ : PolymerCluster G | Γ.size ord = m}.Finite :=
  (finite_polymerCluster_length_le G m).subset fun Γ hΓ ↦
    (Γ.length_le_size hord).trans hΓ.le

/-- **Summability of size-graded cluster absolute weights**: under `0 ≤ w`, `0 ≤ g`, `1 ≤ ord`,
and the Kotecký–Preiss inequality, the sequence
`m ↦ ∑ᶠ Γ ∈ {Γ | Γ.size ord = m + 1}, |clusterWeight G w Γ|` is summable. -/
theorem summable_finsum_abs_clusterWeight_size {P : Type*} [Fintype P] (G : SimpleGraph P)
    (w f g : P → ℝ) (hw : ∀ γ, 0 ≤ w γ) (hg : ∀ γ, 0 ≤ g γ)
    (hKP : ∀ γ : P, ∑ γ' ∈ incompatFinset G γ, w γ' * Real.exp (f γ' + g γ') ≤ f γ)
    {ord : P → ℕ} (hord : ∀ γ, 1 ≤ ord γ) :
    Summable (fun m : ℕ ↦
      ∑ᶠ Γ ∈ {Γ : PolymerCluster G | Γ.size ord = m + 1}, |clusterWeight G w Γ|) := by
  have hKP_abs : ∀ γ : P,
      ∑ γ' ∈ incompatFinset G γ, |w γ'| * Real.exp (f γ' + g γ') ≤ f γ :=
    fun γ ↦ (Finset.sum_congr rfl fun γ' _ ↦ by rw [abs_of_nonneg (hw γ')]).le.trans (hKP γ)
  exact (tsum_fiber_finsum_succ_eq (summable_abs_clusterWeight G w f g hg hKP_abs)
    (PolymerCluster.size ord) (fun Γ ↦ Γ.one_le_length.trans (Γ.length_le_size hord))
    (finite_polymerCluster_size_eq G hord)).1

/-- **Size-graded cluster expansion of `log Ξ` (`m ≥ 1` indexing)**: under `0 ≤ w`, `0 ≤ g`,
`1 ≤ ord`, and the Kotecký–Preiss inequality, `log (polymerPartitionFun G w)` equals
`∑' m : ℕ, ∑ᶠ Γ ∈ {Γ | Γ.size ord = m + 1}, clusterWeight G w Γ`. -/
theorem log_polymerPartitionFun_eq_tsum_size {P : Type*} [Fintype P] (G : SimpleGraph P)
    (w f g : P → ℝ) (hw : ∀ γ, 0 ≤ w γ) (hg : ∀ γ, 0 ≤ g γ)
    (hKP : ∀ γ : P, ∑ γ' ∈ incompatFinset G γ, w γ' * Real.exp (f γ' + g γ') ≤ f γ)
    {ord : P → ℕ} (hord : ∀ γ, 1 ≤ ord γ) :
    Real.log (polymerPartitionFun G w) =
      ∑' m : ℕ, ∑ᶠ Γ ∈ {Γ : PolymerCluster G | Γ.size ord = m + 1}, clusterWeight G w Γ := by
  have hKP_abs : ∀ γ : P,
      ∑ γ' ∈ incompatFinset G γ, |w γ'| * Real.exp (f γ' + g γ') ≤ f γ :=
    fun γ ↦ (Finset.sum_congr rfl fun γ' _ ↦ by rw [abs_of_nonneg (hw γ')]).le.trans (hKP γ)
  rw [log_polymerPartitionFun_eq_tsum_clusterWeight G w f g hw hg hKP]
  exact (tsum_fiber_finsum_succ_eq (summable_abs_clusterWeight G w f g hg hKP_abs)
    (PolymerCluster.size ord) (fun Γ ↦ Γ.one_le_length.trans (Γ.length_le_size hord))
    (finite_polymerCluster_size_eq G hord)).2

/-- **Size-graded cluster expansion of `log Ξ` (`0`-indexed)**: under `0 ≤ w`, `0 ≤ g`, `1 ≤ ord`,
and the Kotecký–Preiss inequality,
`log (polymerPartitionFun G w) = ∑' m : ℕ, ∑ᶠ Γ ∈ {Γ | Γ.size ord = m}, clusterWeight G w Γ`. -/
theorem log_polymerPartitionFun_eq_tsum_size_nat {P : Type*} [Fintype P] (G : SimpleGraph P)
    (w f g : P → ℝ) (hw : ∀ γ, 0 ≤ w γ) (hg : ∀ γ, 0 ≤ g γ)
    (hKP : ∀ γ : P, ∑ γ' ∈ incompatFinset G γ, w γ' * Real.exp (f γ' + g γ') ≤ f γ)
    {ord : P → ℕ} (hord : ∀ γ, 1 ≤ ord γ) :
    Real.log (polymerPartitionFun G w) =
      ∑' m : ℕ, ∑ᶠ Γ ∈ {Γ : PolymerCluster G | Γ.size ord = m}, clusterWeight G w Γ := by
  have hKP_abs : ∀ γ : P,
      ∑ γ' ∈ incompatFinset G γ, |w γ'| * Real.exp (f γ' + g γ') ≤ f γ :=
    fun γ ↦ (Finset.sum_congr rfl fun γ' _ ↦ by rw [abs_of_nonneg (hw γ')]).le.trans (hKP γ)
  rw [log_polymerPartitionFun_eq_tsum_clusterWeight G w f g hw hg hKP]
  exact (tsum_fiber_finsum_eq (summable_abs_clusterWeight G w f g hg hKP_abs)
    (PolymerCluster.size ord) (finite_polymerCluster_size_eq G hord)).2

end SizeGradedExpansion

/-! ### 5. Single-Polymer Sharpness and Non-Convergence Beyond `1 / e` -/

section SinglePolymerBenchmark

private lemma single_polymer_incompGraph_eq_top (k : ℕ) :
    incompGraph (⊥ : SimpleGraph Unit) (fun _ : Fin (k + 1) ↦ ()) =
      (⊤ : SimpleGraph (Fin (k + 1))) := by
  ext i j
  simp [incompGraph_adj]

private def singlePolymerCluster (k : ℕ) : PolymerCluster (⊥ : SimpleGraph Unit) :=
  ⟨k + 1, ⟨fun _ ↦ (), by
    rw [isPolymerCluster_iff, single_polymer_incompGraph_eq_top]
    exact connected_top⟩⟩

private lemma singlePolymerCluster_injective : Function.Injective singlePolymerCluster := by
  intro k₁ k₂ hEq
  have hlen : (singlePolymerCluster k₁).length = (singlePolymerCluster k₂).length :=
    congrArg PolymerCluster.length hEq
  simpa [singlePolymerCluster, PolymerCluster.length_def] using hlen

private lemma singlePolymerCluster_clusterWeight (lam : ℝ) (k : ℕ) :
    clusterWeight (⊥ : SimpleGraph Unit) (fun _ ↦ lam) (singlePolymerCluster k) =
      ((-1 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ)) * lam ^ (k + 1) := by
  rw [clusterWeight_def, tupleClusterWeight_def]
  change ursell (incompGraph (⊥ : SimpleGraph Unit) (fun _ : Fin (k + 1) ↦ ())) *
      (∏ _i : Fin (k + 1), lam) = _
  rw [single_polymer_incompGraph_eq_top, ursell_top, Fintype.card_fin, Nat.add_sub_cancel,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private lemma single_polymer_partitionFun_eq (lam : ℝ) :
    polymerPartitionFun (⊥ : SimpleGraph Unit) (fun _ ↦ lam) = 1 + lam := by
  have hcompat : compatibleFinsets (⊥ : SimpleGraph Unit) = {(∅ : Finset Unit), {()}} := by
    ext S
    simp only [mem_compatibleFinsets, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun _ ↦ ?_, fun _ ↦ fun _ _ _ _ _ h ↦ h⟩
    by_cases hmem : () ∈ S
    · right
      ext u; cases u; simpa using hmem
    · left
      ext u; cases u; simpa using hmem
  have hne : (∅ : Finset Unit) ≠ {()} := by
    intro h
    have hmem : () ∈ (∅ : Finset Unit) := h ▸ Finset.mem_singleton_self ()
    exact Finset.notMem_empty () hmem
  rw [polymerPartitionFun_def, hcompat, Finset.sum_pair hne, Finset.prod_empty,
    Finset.prod_singleton]

/-- **Single-polymer Kotecký–Preiss convergence up to `e⁻¹`**: on the single-polymer model
`(⊥ : SimpleGraph Unit)` with weight `0 ≤ lam ≤ exp (-1)`, choosing `f = 1` and `g = 0`
satisfies the Kotecký–Preiss criterion and expands `log (1 + lam)` as the cluster series. -/
theorem single_polymer_kp_holds {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam : lam ≤ Real.exp (-1)) :
    (∀ γ : Unit, ∑ _ ∈ incompatFinset (⊥ : SimpleGraph Unit) γ,
      lam * Real.exp ((1 : ℝ) + 0) ≤ 1) ∧
    Real.log (1 + lam) =
      ∑' Γ : PolymerCluster (⊥ : SimpleGraph Unit),
        clusterWeight (⊥ : SimpleGraph Unit) (fun _ ↦ lam) Γ := by
  have hKP : ∀ γ : Unit, ∑ _ ∈ incompatFinset (⊥ : SimpleGraph Unit) γ,
      lam * Real.exp ((1 : ℝ) + 0) ≤ 1 := by
    intro γ
    have hinc : incompatFinset (⊥ : SimpleGraph Unit) γ = {()} := by
      ext u; cases u; cases γ; simp
    rw [hinc, Finset.sum_singleton, add_zero]
    calc lam * Real.exp 1
        ≤ Real.exp (-1) * Real.exp 1 :=
          mul_le_mul_of_nonneg_right hlam (Real.exp_pos 1).le
      _ = Real.exp (-1 + 1) := (Real.exp_add (-1) 1).symm
      _ = 1 := by norm_num
  refine ⟨hKP, ?_⟩
  rw [← single_polymer_partitionFun_eq lam]
  exact log_polymerPartitionFun_eq_tsum_clusterWeight (⊥ : SimpleGraph Unit)
    (fun _ ↦ lam) (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ hlam0) (fun _ ↦ le_rfl) hKP

/-- **Single-polymer non-convergence at `lam = 2`**: on `(⊥ : SimpleGraph Unit)` with constant
weight `2`, the cluster weight family fails to be summable even though `Ξ = 3 > 0`. -/
theorem not_summable_single_polymer_two :
    ¬ Summable (clusterWeight (⊥ : SimpleGraph Unit) (fun _ ↦ (2 : ℝ))) := by
  intro hsum
  have hseq : Summable fun k : ℕ ↦
      |clusterWeight (⊥ : SimpleGraph Unit) (fun _ ↦ (2 : ℝ)) (singlePolymerCluster k)| :=
    (hsum.comp_injective singlePolymerCluster_injective).abs
  have htend : Filter.Tendsto
      (fun k : ℕ ↦
        |clusterWeight (⊥ : SimpleGraph Unit) (fun _ ↦ (2 : ℝ)) (singlePolymerCluster k)|)
      Filter.atTop (nhds 0) :=
    hseq.tendsto_atTop_zero
  have hge1 : ∀ k : ℕ,
      (1 : ℝ) ≤
        |clusterWeight (⊥ : SimpleGraph Unit) (fun _ ↦ (2 : ℝ)) (singlePolymerCluster k)| := by
    intro k
    rw [singlePolymerCluster_clusterWeight, abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow,
      abs_pow, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
      abs_of_pos (by positivity : (0 : ℝ) < ((k + 1 : ℕ) : ℝ)), one_div_mul_eq_div,
      one_le_div (by positivity : (0 : ℝ) < ((k + 1 : ℕ) : ℝ))]
    have hlt : k + 1 < 2 ^ (k + 1) := (k + 1).lt_two_pow_self
    exact_mod_cast hlt.le
  obtain ⟨k, hk⟩ := (htend.eventually (gt_mem_nhds zero_lt_one)).exists
  linarith [hge1 k]

end SinglePolymerBenchmark

end PaperLib.SimpleGraph

namespace PaperLib.PolymerModel

open _root_.SimpleGraph PaperLib.SimpleGraph

/-- **Single-polymer Mercator series recovery**: for `0 ≤ lam ≤ exp (-1)`, the length-graded
cluster expansion on `(⊥ : SimpleGraph Unit)` recovers
`log (1 + lam) = ∑' k : ℕ, (-1) ^ k / (k + 1) * lam ^ (k + 1)`. -/
theorem single_polymer_log_eq_tsum_pow {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam : lam ≤ Real.exp (-1)) :
    Real.log (1 + lam) =
      ∑' k : ℕ, ((-1 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ)) * lam ^ (k + 1) := by
  obtain ⟨hKP, _⟩ := PaperLib.SimpleGraph.single_polymer_kp_holds hlam0 hlam
  rw [← PaperLib.SimpleGraph.single_polymer_partitionFun_eq lam,
    log_polymerPartitionFun_eq_tsum_length (⊥ : SimpleGraph Unit)
      (fun _ ↦ lam) (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ hlam0) (fun _ ↦ le_rfl) hKP]
  refine tsum_congr fun k ↦ ?_
  have hfib : {Γ : PolymerCluster (⊥ : SimpleGraph Unit) | Γ.length = k + 1} =
      {PaperLib.SimpleGraph.singlePolymerCluster k} := by
    ext Γ
    change Γ.length = k + 1 ↔ Γ = PaperLib.SimpleGraph.singlePolymerCluster k
    refine ⟨fun hk ↦ ?_, fun hEq ↦ hEq ▸ rfl⟩
    rcases Γ with ⟨len, t, hc⟩
    change len = k + 1 at hk; subst hk
    have ht : t = fun _ ↦ () := funext fun _ ↦ Subsingleton.elim _ _
    subst ht; rfl
  rw [hfib, finsum_mem_singleton, PaperLib.SimpleGraph.singlePolymerCluster_clusterWeight]

end PaperLib.PolymerModel
