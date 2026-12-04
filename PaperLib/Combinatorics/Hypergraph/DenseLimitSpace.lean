module

public import PaperLib.Combinatorics.Hypergraph.HomClosureTuran
public import Mathlib.Data.Nat.Pairing
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.MetricSpace.Basic
public import TauCeti.Combinatorics.Hypergraph.HomDensity

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Order

/-!
# Dense Hypergraph Limit Space, Homomorphism Metric, and Extremal Subspaces

Compact metric limit space `DenseLimitSpace r` of dense `r`-uniform hypergraphs (realized in the
Hilbert cube `[0, 1]^ℕ` of homomorphism densities indexed by canonical bitset codes), together with
the homomorphism-density metric `dHom`, limit homomorphism densities `homDensityLimit`, limit edge
density `edgeDensityLimit`, canonical finite-hypergraph embeddings `finiteLimit`, extremal limit
subspaces `extremalSpace`, and continuous quantum `r`-graph statistics `QuantumStat`:

1. **Canonical enumeration and homomorphism-density vectors**: `enumFinHypergraph`,
   `indexOfFinHypergraph`, `oneEdgeGraph`, `oneEdgeIndex`, `graphHomDensityVec`, and
   `finiteHomDensitySet`.
2. **Dense hypergraph limit space and homomorphism metric**: `DenseLimitSpace`, `dHom`,
   `instMetricSpaceDenseLimitSpace`, `isInducing_denseLimitSpace_val`, and compactness
   `instCompactSpaceDenseLimitSpace`.
3. **Limit densities, finite embeddings, extremal spaces, and quantum statistics**:
   `homDensityLimit`, `edgeDensityLimit`, `finiteLimit`, `extremalSpace`, `isClosed_extremalSpace`,
   `QuantumStat`, and `QuantumStat.continuous_eval`.
4. **Non-vacuity and separation witnesses**: concrete 0-axiom separation of empty and complete
   2-graphs in `DenseLimitSpace 2` via `edgeDensityLimit`, `dHom`, `extremalSpace`, and
   `QuantumStat.eval`.

## Main declarations

- `Hypergraph.enumFinHypergraph`, `Hypergraph.indexOfFinHypergraph`, `Hypergraph.oneEdgeGraph`,
  `Hypergraph.oneEdgeIndex`, `Hypergraph.graphHomDensityVec`, `Hypergraph.finiteHomDensitySet`
- `Hypergraph.DenseLimitSpace`, `Hypergraph.DenseLimitSpace.val_injective`,
  `Hypergraph.mem_Icc_of_mem_denseLimitSpace`, `Hypergraph.instNonemptyDenseLimitSpace`
- `Hypergraph.dHom`, `Hypergraph.summable_dHom`, `Hypergraph.dHom_nonneg`, `Hypergraph.dHom_self`,
  `Hypergraph.dHom_comm`, `Hypergraph.dHom_triangle`, `Hypergraph.dHom_eq_zero_iff`
- `Hypergraph.instMetricSpaceDenseLimitSpace`, `Hypergraph.dist_eq_dHom`,
  `Hypergraph.isInducing_denseLimitSpace_val`, `Hypergraph.continuous_denseLimitSpace_val`,
  `Hypergraph.instCompactSpaceDenseLimitSpace`, `Hypergraph.continuous_dHom`,
  `Hypergraph.tendsto_dHom_iff`
- `Hypergraph.homDensityLimit`, `Hypergraph.homDensityLimit_enumFinHypergraph`,
  `Hypergraph.continuous_homDensityLimit`, `Hypergraph.tendsto_iff_forall_homDensityLimit`,
  `Hypergraph.edgeDensityLimit`, `Hypergraph.continuous_edgeDensityLimit`, `Hypergraph.finiteLimit`
- `Hypergraph.extremalSpace`, `Hypergraph.isClosed_extremalSpace`, `Hypergraph.QuantumStat`,
  `Hypergraph.QuantumStat.eval`, `Hypergraph.QuantumStat.continuous_eval`
-/

public section

open Finset Filter Topology TauCeti TauCeti.UniformHypergraph

namespace Hypergraph

/-! ### 1. Effective enumeration and homomorphism-density vectors -/

section Enumeration

private def mkHypergraphOfMask (r m mask : ℕ) : UniformHypergraph r (Fin m) where
  edges := (Finset.univ.powersetCard r).filter fun e ↦ mask.testBit (finsetBitCode e)
  edge_card _ he := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he).1).2

/-- Effective enumeration of finite `r`-uniform hypergraphs on `Fin m` via Cantor unpairing and
bitset codes. -/
def enumFinHypergraph (r n : ℕ) : Σ m : ℕ, UniformHypergraph r (Fin m) :=
  ⟨n.unpair.1, mkHypergraphOfMask r n.unpair.1 n.unpair.2⟩

/-- Definitional unfolding of `enumFinHypergraph`. -/
lemma enumFinHypergraph_def (r n : ℕ) :
    enumFinHypergraph r n = ⟨n.unpair.1,
      { edges := (Finset.univ.powersetCard r).filter fun e ↦ n.unpair.2.testBit (finsetBitCode e)
        edge_card := fun _ he ↦
          (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he).1).2 }⟩ := by rfl

/-- Vertex count of the `n`-th enumerated `r`-uniform hypergraph. -/
@[simp] lemma enumFinHypergraph_fst (r n : ℕ) : (enumFinHypergraph r n).1 = n.unpair.1 := by rfl

/-- Canonical natural-number index of a finite `r`-uniform hypergraph on `Fin m` in
`enumFinHypergraph r`. -/
def indexOfFinHypergraph (r : ℕ) (G : Σ m : ℕ, UniformHypergraph r (Fin m)) : ℕ :=
  Nat.pair G.1 (hypergraphBitCode G.2)

/-- Definitional unfolding of `indexOfFinHypergraph`. -/
lemma indexOfFinHypergraph_def (r : ℕ) (G : Σ m : ℕ, UniformHypergraph r (Fin m)) :
    indexOfFinHypergraph r G = Nat.pair G.1 (hypergraphBitCode G.2) := by rfl

/-- Right-inverse identity `enumFinHypergraph r (indexOfFinHypergraph r G) = G`. -/
@[simp] theorem enumFinHypergraph_indexOfFinHypergraph (r : ℕ)
    (G : Σ m : ℕ, UniformHypergraph r (Fin m)) :
    enumFinHypergraph r (indexOfFinHypergraph r G) = G := by
  rcases G with ⟨m, G⟩
  have hmk : mkHypergraphOfMask r m (hypergraphBitCode G) = G := by
    ext e
    simp only [mkHypergraphOfMask, Finset.mem_filter, Finset.mem_powersetCard,
      Finset.subset_univ, true_and, testBit_hypergraphBitCode, decide_eq_true_eq]
    exact ⟨fun h ↦ h.2, fun he ↦ ⟨G.edge_card e he, he⟩⟩
  have hp : ∀ p : ℕ × ℕ, p = (m, hypergraphBitCode G) →
      (⟨p.1, mkHypergraphOfMask r p.1 p.2⟩ : Σ k, UniformHypergraph r (Fin k)) = ⟨m, G⟩ := by
    rintro _ rfl
    exact congrArg (Sigma.mk m) hmk
  exact hp _ (Nat.unpair_pair _ _)

/-- Injectivity of `indexOfFinHypergraph r`. -/
theorem indexOfFinHypergraph_injective (r : ℕ) :
    Function.Injective (indexOfFinHypergraph r) :=
  fun _ _ h ↦ by simpa using congrArg (enumFinHypergraph r) h

/-- Surjectivity of `enumFinHypergraph r` onto all finite `r`-uniform hypergraphs on `Fin m`. -/
theorem enumFinHypergraph_surjective (r : ℕ) : Function.Surjective (enumFinHypergraph r) :=
  fun G ↦ ⟨indexOfFinHypergraph r G, enumFinHypergraph_indexOfFinHypergraph r G⟩

/-- The single-edge `r`-uniform hypergraph `K_r^{(r)}` on `Fin r`. -/
def oneEdgeGraph (r : ℕ) : UniformHypergraph r (Fin r) := complete r (Fin r)

/-- Definitional unfolding of `oneEdgeGraph`. -/
lemma oneEdgeGraph_def (r : ℕ) : oneEdgeGraph r = complete r (Fin r) := by rfl

/-- Canonical enumeration index of `⟨r, oneEdgeGraph r⟩`. -/
def oneEdgeIndex (r : ℕ) : ℕ := indexOfFinHypergraph r ⟨r, oneEdgeGraph r⟩

/-- Definitional unfolding of `oneEdgeIndex`. -/
lemma oneEdgeIndex_def (r : ℕ) :
    oneEdgeIndex r = indexOfFinHypergraph r ⟨r, oneEdgeGraph r⟩ := by rfl

/-- The homomorphism-density coordinate vector `(t(F_ℓ, G))_{ℓ ∈ ℕ}` of a finite `r`-uniform
hypergraph `G`. -/
def graphHomDensityVec (r : ℕ) (G : Σ m : ℕ, UniformHypergraph r (Fin m)) (ℓ : ℕ) : ℝ :=
  ((enumFinHypergraph r ℓ).2.homDensity G.2 : ℝ)

/-- Definitional unfolding of `graphHomDensityVec`. -/
lemma graphHomDensityVec_def (r : ℕ) (G : Σ m : ℕ, UniformHypergraph r (Fin m)) :
    graphHomDensityVec r G = fun ℓ ↦ ((enumFinHypergraph r ℓ).2.homDensity G.2 : ℝ) := by rfl

/-- Pointwise evaluation of `graphHomDensityVec`. -/
@[simp] lemma graphHomDensityVec_apply (r : ℕ) (G : Σ m : ℕ, UniformHypergraph r (Fin m))
    (ℓ : ℕ) :
    graphHomDensityVec r G ℓ = ((enumFinHypergraph r ℓ).2.homDensity G.2 : ℝ) := by rfl

/-- Every coordinate of `graphHomDensityVec r G` is nonnegative. -/
theorem graphHomDensityVec_nonneg (r : ℕ) (G : Σ m : ℕ, UniformHypergraph r (Fin m)) (ℓ : ℕ) :
    0 ≤ graphHomDensityVec r G ℓ :=
  Rat.cast_nonneg.mpr ((enumFinHypergraph r ℓ).2.homDensity_nonneg (H := G.2))

/-- Every coordinate of `graphHomDensityVec r G` is at most `1`. -/
theorem graphHomDensityVec_le_one (r : ℕ) (G : Σ m : ℕ, UniformHypergraph r (Fin m)) (ℓ : ℕ) :
    graphHomDensityVec r G ℓ ≤ 1 := by
  simpa [graphHomDensityVec_apply] using
    Rat.cast_le (K := ℝ).mpr ((enumFinHypergraph r ℓ).2.homDensity_le_one (H := G.2))

/-- Set of homomorphism-density vectors of nonempty finite `r`-uniform hypergraphs. -/
def finiteHomDensitySet (r : ℕ) : Set (ℕ → ℝ) :=
  {v : ℕ → ℝ | ∃ G : Σ m : ℕ, UniformHypergraph r (Fin m), 0 < G.1 ∧ v = graphHomDensityVec r G}

/-- Membership characterization for `finiteHomDensitySet`. -/
@[simp] lemma mem_finiteHomDensitySet_iff {r : ℕ} {v : ℕ → ℝ} :
    v ∈ finiteHomDensitySet r ↔
      ∃ G : Σ m : ℕ, UniformHypergraph r (Fin m), 0 < G.1 ∧ v = graphHomDensityVec r G := by
  rfl

end Enumeration

/-! ### 2. Dense hypergraph limit space and homomorphism-density metric -/

section MetricAndCompactness

/-- Dense `r`-uniform hypergraph limit space `𝔚_r`, realized as the closure of
`finiteHomDensitySet r` in `[0, 1]^ℕ`. -/
@[ext] structure DenseLimitSpace (r : ℕ) : Type where
  /-- Coordinate sequence of homomorphism densities `(t(F_ℓ, W))_{ℓ ∈ ℕ}`. -/
  val : ℕ → ℝ
  /-- Membership of the coordinate sequence in `closure (finiteHomDensitySet r)`. -/
  mem_closure : val ∈ closure (finiteHomDensitySet r)

/-- Injectivity of `DenseLimitSpace.val`. -/
lemma DenseLimitSpace.val_injective {r : ℕ} :
    Function.Injective (DenseLimitSpace.val (r := r)) :=
  fun _ _ h ↦ DenseLimitSpace.ext h

/-- Coordinate projection of a constructed `DenseLimitSpace r` point. -/
@[simp] lemma DenseLimitSpace.val_mk {r : ℕ} (v : ℕ → ℝ)
    (hv : v ∈ closure (finiteHomDensitySet r)) :
    ({ val := v, mem_closure := hv } : DenseLimitSpace r).val = v := by rfl

private lemma closure_finiteHomDensitySet_subset_pi_Icc (r : ℕ) :
    closure (finiteHomDensitySet r) ⊆ Set.univ.pi (fun _ : ℕ ↦ Set.Icc (0 : ℝ) 1) :=
  closure_minimal (fun _ ⟨G, _, hv⟩ ℓ _ ↦
    hv ▸ ⟨graphHomDensityVec_nonneg r G ℓ, graphHomDensityVec_le_one r G ℓ⟩)
    (isClosed_set_pi fun _ _ ↦ isClosed_Icc)

/-- Every coordinate of `W : DenseLimitSpace r` lies in `[0, 1]`. -/
theorem mem_Icc_of_mem_denseLimitSpace {r : ℕ} (W : DenseLimitSpace r) (ℓ : ℕ) :
    W.val ℓ ∈ Set.Icc (0 : ℝ) 1 :=
  closure_finiteHomDensitySet_subset_pi_Icc r W.mem_closure ℓ (Set.mem_univ ℓ)

/-- `DenseLimitSpace r` is nonempty, witnessed by the 1-vertex empty hypergraph. -/
instance instNonemptyDenseLimitSpace (r : ℕ) : Nonempty (DenseLimitSpace r) :=
  ⟨⟨graphHomDensityVec r ⟨1, empty r (Fin 1)⟩,
    subset_closure ⟨⟨1, empty r (Fin 1)⟩, Nat.one_pos, rfl⟩⟩⟩

/-- Homomorphism-density metric `d_hom(W, W') = ∑' ℓ, 2^(-(ℓ + 1)) * |W_ℓ - W'_ℓ|`. -/
noncomputable def dHom {r : ℕ} (W W' : DenseLimitSpace r) : ℝ :=
  ∑' ℓ : ℕ, (1 / 2 : ℝ) ^ (ℓ + 1) * |W.val ℓ - W'.val ℓ|

/-- Definitional unfolding of `dHom`. -/
lemma dHom_def {r : ℕ} (W W' : DenseLimitSpace r) :
    dHom W W' = ∑' ℓ : ℕ, (1 / 2 : ℝ) ^ (ℓ + 1) * |W.val ℓ - W'.val ℓ| := by rfl

private lemma abs_sub_le_one_dHom {r : ℕ} (W W' : DenseLimitSpace r) (ℓ : ℕ) :
    |W.val ℓ - W'.val ℓ| ≤ 1 := by
  have h1 := mem_Icc_of_mem_denseLimitSpace W ℓ
  have h2 := mem_Icc_of_mem_denseLimitSpace W' ℓ
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

private lemma summable_half_pow_succ : Summable (fun ℓ : ℕ ↦ (1 / 2 : ℝ) ^ (ℓ + 1)) := by
  simpa [pow_succ', div_eq_mul_inv] using summable_geometric_two' (1 : ℝ)

private lemma tsum_half_pow_succ : ∑' ℓ : ℕ, (1 / 2 : ℝ) ^ (ℓ + 1) = 1 := by
  simpa [pow_succ', div_eq_mul_inv] using (hasSum_geometric_two' (1 : ℝ)).tsum_eq

/-- The series defining `dHom W W'` is summable. -/
theorem summable_dHom {r : ℕ} (W W' : DenseLimitSpace r) :
    Summable (fun ℓ : ℕ ↦ (1 / 2 : ℝ) ^ (ℓ + 1) * |W.val ℓ - W'.val ℓ|) :=
  Summable.of_nonneg_of_le (fun _ ↦ by positivity)
    (fun ℓ ↦ (mul_le_mul_of_nonneg_left (abs_sub_le_one_dHom W W' ℓ) (by positivity)).trans_eq
      (mul_one _))
    summable_half_pow_succ

/-- Nonnegativity of `dHom`. -/
theorem dHom_nonneg {r : ℕ} (W W' : DenseLimitSpace r) : 0 ≤ dHom W W' :=
  tsum_nonneg fun _ ↦ by positivity

/-- Reflexivity `dHom W W = 0`. -/
@[simp] theorem dHom_self {r : ℕ} (W : DenseLimitSpace r) : dHom W W = 0 := by
  simp [dHom_def]

/-- Symmetry `dHom W W' = dHom W' W`. -/
theorem dHom_comm {r : ℕ} (W W' : DenseLimitSpace r) : dHom W W' = dHom W' W := by
  simp only [dHom_def, abs_sub_comm]

/-- Triangle inequality for `dHom`. -/
theorem dHom_triangle {r : ℕ} (W₁ W₂ W₃ : DenseLimitSpace r) :
    dHom W₁ W₃ ≤ dHom W₁ W₂ + dHom W₂ W₃ := by
  rw [dHom_def, dHom_def, dHom_def, ← (summable_dHom W₁ W₂).tsum_add (summable_dHom W₂ W₃)]
  exact (summable_dHom W₁ W₃).tsum_le_tsum (fun ℓ ↦ by
    linarith [mul_le_mul_of_nonneg_left (abs_sub_le (W₁.val ℓ) (W₂.val ℓ) (W₃.val ℓ))
      (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (ℓ + 1))])
    ((summable_dHom W₁ W₂).add (summable_dHom W₂ W₃))

/-- Separation of points for `dHom`. -/
@[simp] theorem dHom_eq_zero_iff {r : ℕ} {W W' : DenseLimitSpace r} :
    dHom W W' = 0 ↔ W = W' := by
  refine ⟨fun h ↦ DenseLimitSpace.ext (funext fun ℓ ↦ ?_), fun h ↦ h ▸ dHom_self W⟩
  have hℓ : (1 / 2 : ℝ) ^ (ℓ + 1) * |W.val ℓ - W'.val ℓ| = 0 :=
    le_antisymm
      (((summable_dHom W W').le_tsum ℓ fun _ _ ↦ by positivity).trans_eq (dHom_def W W' ▸ h))
      (by positivity)
  rcases mul_eq_zero.mp hℓ with hpow | habs
  · exact absurd hpow (by positivity)
  · exact sub_eq_zero.mp (abs_eq_zero.mp habs)

private lemma dHom_tail_le {r : ℕ} (W W' : DenseLimitSpace r) (N : ℕ) :
    dHom W W' ≤
      (∑ ℓ ∈ Finset.range N, (1 / 2 : ℝ) ^ (ℓ + 1) * |W.val ℓ - W'.val ℓ|) + (1 / 2 : ℝ) ^ N := by
  rw [dHom_def, ← (summable_dHom W W').sum_add_tsum_nat_add N]
  refine add_le_add le_rfl ?_
  have htsum : ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + N + 1) = (1 / 2 : ℝ) ^ N := by
    simp only [show ∀ k : ℕ, (1 / 2 : ℝ) ^ (k + N + 1) = (1 / 2 : ℝ) ^ N * (1 / 2 : ℝ) ^ (k + 1)
      from fun k ↦ by ring, tsum_mul_left, tsum_half_pow_succ, mul_one]
  exact (((summable_dHom W W').comp_injective fun _ _ h ↦ by omega).tsum_le_tsum
    (fun k ↦ (mul_le_mul_of_nonneg_left (abs_sub_le_one_dHom W W' (k + N))
      (by positivity)).trans_eq (mul_one _))
    (summable_half_pow_succ.comp_injective fun _ _ h ↦ by omega)).trans_eq htsum

private lemma denseLimitSpace_mem_nhds_iff {r : ℕ} (W : DenseLimitSpace r)
    (s : Set (DenseLimitSpace r)) :
    let : TopologicalSpace (DenseLimitSpace r) :=
      TopologicalSpace.induced DenseLimitSpace.val inferInstance
    s ∈ nhds W ↔ ∃ ε > 0, ∀ W', dHom W W' < ε → W' ∈ s := by
  let : TopologicalSpace (DenseLimitSpace r) :=
    TopologicalSpace.induced DenseLimitSpace.val inferInstance
  constructor
  · intro hs
    rcases (mem_nhds_induced DenseLimitSpace.val W s).mp hs with ⟨U, hU, hsub⟩
    rw [nhds_pi] at hU
    rcases Filter.mem_pi.mp hU with ⟨I, hIfin, u, hu, hIpi⟩
    choose δ hδpos hδsub using fun ℓ : ℕ ↦ Metric.mem_nhds_iff.mp (hu ℓ)
    let F := hIfin.toFinset
    by_cases hF : F.Nonempty
    · obtain ⟨ℓ₀, _, hmin⟩ := F.exists_min_image (fun ℓ ↦ (1 / 2 : ℝ) ^ (ℓ + 1) * δ ℓ) hF
      refine ⟨(1 / 2 : ℝ) ^ (ℓ₀ + 1) * δ ℓ₀, mul_pos (by positivity) (hδpos ℓ₀), fun W' hW' ↦
        hsub (hIpi fun ℓ hℓ ↦ hδsub ℓ ?_)⟩
      have hmul := ((summable_dHom W W').le_tsum ℓ fun _ _ ↦ by positivity).trans_lt
        (hW'.trans_le (hmin ℓ (hIfin.mem_toFinset.mpr hℓ)))
      simpa [Metric.mem_ball, Real.dist_eq, abs_sub_comm] using lt_of_mul_lt_mul_left hmul
        (by positivity)
    · exact ⟨1, one_pos, fun W' _ ↦ hsub (hIpi fun ℓ hℓ ↦ False.elim
        (hF ⟨ℓ, hIfin.mem_toFinset.mpr hℓ⟩))⟩
  · rintro ⟨ε, hε, hball⟩
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (half_pos hε) (by norm_num : (1 / 2 : ℝ) < 1)
    refine (mem_nhds_induced DenseLimitSpace.val W s).mpr
      ⟨(Finset.range N : Set ℕ).pi (fun ℓ ↦ Metric.ball (W.val ℓ) (ε / 2)),
        set_pi_mem_nhds (Finset.finite_toSet _) fun _ _ ↦ Metric.ball_mem_nhds _ (half_pos hε),
        fun W' hW' ↦ hball W' ((dHom_tail_le W W' N).trans_lt ?_)⟩
    have hsum : ∑ ℓ ∈ Finset.range N, (1 / 2 : ℝ) ^ (ℓ + 1) ≤ 1 :=
      (summable_half_pow_succ.sum_le_tsum _ fun _ _ ↦ by positivity).trans_eq tsum_half_pow_succ
    have hpref : ∑ ℓ ∈ Finset.range N, (1 / 2 : ℝ) ^ (ℓ + 1) * |W.val ℓ - W'.val ℓ| ≤ ε / 2 :=
      (Finset.sum_le_sum fun ℓ hℓ ↦ mul_le_mul_of_nonneg_left (by
        simpa [Real.dist_eq, abs_sub_comm] using (Metric.mem_ball.mp (hW' ℓ hℓ)).le)
        (by positivity)).trans (by rw [← Finset.sum_mul]; nlinarith)
    linarith

/-- Metric space structure on `DenseLimitSpace r` with distance `dHom` inducing the product
topology from `ℕ → ℝ`. -/
noncomputable instance instMetricSpaceDenseLimitSpace (r : ℕ) : MetricSpace (DenseLimitSpace r) :=
  @MetricSpace.ofDistTopology (DenseLimitSpace r)
    (TopologicalSpace.induced DenseLimitSpace.val inferInstance) dHom
    dHom_self dHom_comm dHom_triangle (fun s ↦ by
      let : TopologicalSpace (DenseLimitSpace r) :=
        TopologicalSpace.induced DenseLimitSpace.val inferInstance
      rw [isOpen_iff_mem_nhds]
      exact forall₂_congr fun W _ ↦ denseLimitSpace_mem_nhds_iff W s)
    (fun _ _ h ↦ dHom_eq_zero_iff.mp h)

/-- Identification of the metric distance on `DenseLimitSpace r` with `dHom`. -/
@[simp] lemma dist_eq_dHom {r : ℕ} (W W' : DenseLimitSpace r) : dist W W' = dHom W W' := by rfl

/-- The coordinate map `DenseLimitSpace.val` is a topological embedding inducing the topology of
`DenseLimitSpace r`. -/
theorem isInducing_denseLimitSpace_val (r : ℕ) :
    Topology.IsInducing (DenseLimitSpace.val (r := r)) :=
  ⟨rfl⟩

/-- Continuity of the coordinate map `DenseLimitSpace.val : DenseLimitSpace r → (ℕ → ℝ)`. -/
theorem continuous_denseLimitSpace_val (r : ℕ) : Continuous (DenseLimitSpace.val (r := r)) :=
  (isInducing_denseLimitSpace_val r).continuous

/-- Compactness of `DenseLimitSpace r` as a closed subspace of `[0, 1]^ℕ`. -/
instance instCompactSpaceDenseLimitSpace (r : ℕ) : CompactSpace (DenseLimitSpace r) := by
  refine ⟨?_⟩
  rw [(isInducing_denseLimitSpace_val r).isCompact_iff, Set.image_univ,
    show Set.range (DenseLimitSpace.val (r := r)) = closure (finiteHomDensitySet r) from
      Set.ext fun _ ↦ ⟨fun ⟨W, hW⟩ ↦ hW ▸ W.mem_closure, fun hv ↦ ⟨⟨_, hv⟩, rfl⟩⟩]
  exact (isCompact_univ_pi fun _ : ℕ ↦ isCompact_Icc).of_isClosed_subset isClosed_closure
    (closure_finiteHomDensitySet_subset_pi_Icc r)

/-- Continuity of `dHom` on `DenseLimitSpace r × DenseLimitSpace r`. -/
theorem continuous_dHom (r : ℕ) :
    Continuous (fun p : DenseLimitSpace r × DenseLimitSpace r ↦ dHom p.1 p.2) :=
  continuous_dist

/-- Characterization of convergence in `DenseLimitSpace r` in terms of `dHom`. -/
theorem tendsto_dHom_iff {r : ℕ} {α : Type*} {l : Filter α}
    {f : α → DenseLimitSpace r} {W : DenseLimitSpace r} :
    Tendsto f l (nhds W) ↔ Tendsto (fun a ↦ dHom (f a) W) l (nhds 0) :=
  tendsto_iff_dist_tendsto_zero

end MetricAndCompactness

/-! ### 3. Limit homomorphism densities, extremal spaces, and quantum statistics -/

section LimitDensities

/-- Limit homomorphism density `t(F, W)` of a finite `r`-uniform hypergraph `F` in `W`. -/
def homDensityLimit {r : ℕ} (W : DenseLimitSpace r)
    (F : Σ m : ℕ, UniformHypergraph r (Fin m)) : ℝ :=
  W.val (indexOfFinHypergraph r F)

/-- Definitional unfolding of `homDensityLimit`. -/
lemma homDensityLimit_def {r : ℕ} (W : DenseLimitSpace r)
    (F : Σ m : ℕ, UniformHypergraph r (Fin m)) :
    homDensityLimit W F = W.val (indexOfFinHypergraph r F) := by rfl

/-- Evaluation of `homDensityLimit` at the `ℓ`-th enumerated hypergraph agrees with `W.val ℓ`. -/
@[simp] theorem homDensityLimit_enumFinHypergraph {r : ℕ} (W : DenseLimitSpace r) (ℓ : ℕ) :
    homDensityLimit W (enumFinHypergraph r ℓ) = W.val ℓ := by
  have hsub : finiteHomDensitySet r ⊆
      {v : ℕ → ℝ | v (indexOfFinHypergraph r (enumFinHypergraph r ℓ)) = v ℓ} := by
    rintro v ⟨G, _, rfl⟩
    simp only [Set.mem_ofPred_eq, graphHomDensityVec_apply]
    exact congrArg (fun X : Σ m, UniformHypergraph r (Fin m) ↦ (X.2.homDensity G.2 : ℝ))
      (enumFinHypergraph_indexOfFinHypergraph r (enumFinHypergraph r ℓ))
  exact closure_minimal hsub (isClosed_eq (continuous_apply _) (continuous_apply _)) W.mem_closure

/-- Continuity of `W ↦ homDensityLimit W F` for every finite `r`-uniform hypergraph `F`. -/
theorem continuous_homDensityLimit (r : ℕ) (F : Σ m : ℕ, UniformHypergraph r (Fin m)) :
    Continuous (fun W : DenseLimitSpace r ↦ homDensityLimit W F) :=
  (continuous_apply (indexOfFinHypergraph r F)).comp (continuous_denseLimitSpace_val r)

/-- Convergence in `DenseLimitSpace r` holds if and only if every homomorphism density
converges. -/
theorem tendsto_iff_forall_homDensityLimit {r : ℕ} {α : Type*} {l : Filter α}
    {f : α → DenseLimitSpace r} {W : DenseLimitSpace r} :
    Tendsto f l (nhds W) ↔ ∀ F : Σ m : ℕ, UniformHypergraph r (Fin m),
      Tendsto (fun a ↦ homDensityLimit (f a) F) l (nhds (homDensityLimit W F)) := by
  rw [(isInducing_denseLimitSpace_val r).tendsto_nhds_iff, tendsto_pi_nhds]
  exact ⟨fun h F ↦ h (indexOfFinHypergraph r F), fun h ℓ ↦ by
    simpa only [Function.comp_apply, homDensityLimit_enumFinHypergraph] using
      h (enumFinHypergraph r ℓ)⟩

/-- Nonnegativity of `homDensityLimit`. -/
theorem homDensityLimit_nonneg {r : ℕ} (W : DenseLimitSpace r)
    (F : Σ m : ℕ, UniformHypergraph r (Fin m)) : 0 ≤ homDensityLimit W F :=
  (mem_Icc_of_mem_denseLimitSpace W (indexOfFinHypergraph r F)).1

/-- Upper bound `homDensityLimit W F ≤ 1`. -/
theorem homDensityLimit_le_one {r : ℕ} (W : DenseLimitSpace r)
    (F : Σ m : ℕ, UniformHypergraph r (Fin m)) : homDensityLimit W F ≤ 1 :=
  (mem_Icc_of_mem_denseLimitSpace W (indexOfFinHypergraph r F)).2

/-- Limit edge density `dens_r(W) = t(K_r^{(r)}, W)` of `W : DenseLimitSpace r`. -/
def edgeDensityLimit (r : ℕ) (W : DenseLimitSpace r) : ℝ :=
  homDensityLimit W ⟨r, oneEdgeGraph r⟩

/-- Definitional unfolding of `edgeDensityLimit`. -/
lemma edgeDensityLimit_def (r : ℕ) (W : DenseLimitSpace r) :
    edgeDensityLimit r W = homDensityLimit W ⟨r, oneEdgeGraph r⟩ := by rfl

/-- Continuity of `edgeDensityLimit r` on `DenseLimitSpace r`. -/
theorem continuous_edgeDensityLimit (r : ℕ) : Continuous (edgeDensityLimit r) :=
  continuous_homDensityLimit r ⟨r, oneEdgeGraph r⟩

/-- Canonical embedding of a nonempty finite `r`-uniform hypergraph `G` on `Fin m` into
`DenseLimitSpace r`. -/
def finiteLimit {r m : ℕ} (hm : 0 < m) (G : UniformHypergraph r (Fin m)) : DenseLimitSpace r :=
  ⟨graphHomDensityVec r ⟨m, G⟩, subset_closure (mem_finiteHomDensitySet_iff.mpr ⟨⟨m, G⟩, hm, rfl⟩)⟩

/-- Definitional unfolding of `finiteLimit`. -/
lemma finiteLimit_def {r m : ℕ} (hm : 0 < m) (G : UniformHypergraph r (Fin m)) :
    finiteLimit hm G =
      ⟨graphHomDensityVec r ⟨m, G⟩,
        subset_closure (mem_finiteHomDensitySet_iff.mpr ⟨⟨m, G⟩, hm, rfl⟩)⟩ := by rfl

/-- Coordinate sequence of `finiteLimit hm G`. -/
@[simp] lemma finiteLimit_val {r m : ℕ} (hm : 0 < m) (G : UniformHypergraph r (Fin m)) :
    (finiteLimit hm G).val = graphHomDensityVec r ⟨m, G⟩ := by rfl

/-- Homomorphism density of `F` in `finiteLimit hm G` equals the finite homomorphism density
`F.2.homDensity G`. -/
@[simp] theorem homDensityLimit_finiteLimit {r m : ℕ} (hm : 0 < m)
    (G : UniformHypergraph r (Fin m)) (F : Σ k : ℕ, UniformHypergraph r (Fin k)) :
    homDensityLimit (finiteLimit hm G) F = (F.2.homDensity G : ℝ) := by
  rw [homDensityLimit_def, finiteLimit_val, graphHomDensityVec_apply,
    enumFinHypergraph_indexOfFinHypergraph]

/-- Limit edge density of `finiteLimit hm G` equals `r! * #G.edges / m ^ r`. -/
theorem edgeDensityLimit_finiteLimit {r m : ℕ} (hm : 0 < m)
    (G : UniformHypergraph r (Fin m)) :
    edgeDensityLimit r (finiteLimit hm G) =
      (r.factorial : ℝ) * (#G.edges : ℝ) / (m : ℝ) ^ r := by
  rw [edgeDensityLimit_def, homDensityLimit_finiteLimit, oneEdgeGraph_def,
    homDensity_complete_left_of_card_eq (Fintype.card_fin r)]
  simp

/-- Extremal limit space `ℰ(ℱ) = {W ∈ 𝔚_r | ∀ F ∈ ℱ, t(F, W) = 0 ∧ dens_r(W) = π(ℱ)}`. -/
def extremalSpace (r : ℕ) (ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))) :
    Set (DenseLimitSpace r) :=
  {W | (∀ F ∈ ℱ, homDensityLimit W F = 0) ∧ edgeDensityLimit r W = turanDensity r ℱ}

/-- Membership characterization for `extremalSpace`. -/
@[simp] lemma mem_extremalSpace_iff {r : ℕ} {ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))}
    {W : DenseLimitSpace r} :
    W ∈ extremalSpace r ℱ ↔
      (∀ F ∈ ℱ, homDensityLimit W F = 0) ∧ edgeDensityLimit r W = turanDensity r ℱ := by rfl

/-- `extremalSpace r ℱ` is a closed (hence compact) subset of `DenseLimitSpace r`. -/
theorem isClosed_extremalSpace (r : ℕ) (ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))) :
    IsClosed (extremalSpace r ℱ) := by
  rw [show extremalSpace r ℱ = (⋂ F ∈ ℱ, {W | homDensityLimit W F = 0}) ∩
    {W | edgeDensityLimit r W = turanDensity r ℱ} from Set.ext fun _ ↦ by simp]
  exact (isClosed_biInter fun F _ ↦ isClosed_eq (continuous_homDensityLimit r F)
    continuous_const).inter (isClosed_eq (continuous_edgeDensityLimit r) continuous_const)

/-- A quantum `r`-graph statistic: a finite real linear combination of homomorphism densities. -/
structure QuantumStat (r : ℕ) : Type where
  /-- Weighted pattern terms `(c_i, F_i)`. -/
  terms : List (ℝ × Σ m : ℕ, UniformHypergraph r (Fin m))

/-- Evaluation of a quantum `r`-graph statistic on a dense limit `W : DenseLimitSpace r`. -/
def QuantumStat.eval {r : ℕ} (S : QuantumStat r) (W : DenseLimitSpace r) : ℝ :=
  (S.terms.map (fun p ↦ p.1 * homDensityLimit W p.2)).sum

/-- Definitional unfolding of `QuantumStat.eval`. -/
lemma QuantumStat.eval_def {r : ℕ} (S : QuantumStat r) (W : DenseLimitSpace r) :
    S.eval W = (S.terms.map (fun p ↦ p.1 * homDensityLimit W p.2)).sum := by rfl

/-- Every quantum `r`-graph statistic evaluates to a continuous function on `DenseLimitSpace r`. -/
theorem QuantumStat.continuous_eval {r : ℕ} (S : QuantumStat r) : Continuous S.eval := by
  change Continuous fun W : DenseLimitSpace r ↦
    (S.terms.map (fun p ↦ p.1 * homDensityLimit W p.2)).sum
  induction S.terms with
  | nil => simpa using continuous_const
  | cons hd tl ih =>
      simp only [List.map_cons, List.sum_cons]
      exact (continuous_const.mul (continuous_homDensityLimit r hd.2)).add ih

end LimitDensities

/-! ### 4. Non-vacuity and separation witnesses -/

section Witnesses

/-- Separation witness in `DenseLimitSpace 2`: the empty 2-graph and the single-edge 2-graph on
`Fin 2` have limit edge densities `0` and `1 / 2`, positive distance `dHom`, and are distinct. -/
theorem edgeDensityLimit_and_dHom_separation_witness :
    let W₀ : DenseLimitSpace 2 := finiteLimit (by decide : 0 < 2) (empty 2 (Fin 2))
    let W₁ : DenseLimitSpace 2 := finiteLimit (by decide : 0 < 2) (complete 2 (Fin 2))
    edgeDensityLimit 2 W₀ = 0 ∧ edgeDensityLimit 2 W₁ = 1 / 2 ∧
      0 < dHom W₀ W₁ ∧ W₀ ≠ W₁ := by
  intro W₀ W₁
  have h0 : edgeDensityLimit 2 W₀ = 0 := by
    rw [edgeDensityLimit_finiteLimit]
    simp
  have h1 : edgeDensityLimit 2 W₁ = 1 / 2 := by
    rw [edgeDensityLimit_finiteLimit]
    have hc : #(complete 2 (Fin 2)).edges = 1 := by
      rw [card_edges_complete, Fintype.card_fin]
      decide
    rw [hc]
    norm_num
  have hne : W₀ ≠ W₁ := fun h ↦ by
    have heq := congrArg (edgeDensityLimit 2) h
    linarith
  have hd : 0 < dHom W₀ W₁ :=
    lt_of_le_of_ne (dHom_nonneg W₀ W₁) (fun h ↦ hne (dHom_eq_zero_iff.mp h.symm))
  exact ⟨h0, h1, hd, hne⟩

/-- Separation witness for `extremalSpace` and `QuantumStat.eval`: for the single-edge forbidden
family `{K_2}`, the empty 2-graph limit lies in `extremalSpace 2 {K_2}` whereas the single-edge
limit does not, and a two-term quantum statistic separates them with opposite signs. -/
theorem extremalSpace_and_quantumStat_separation_witness :
    let W₀ : DenseLimitSpace 2 := finiteLimit (by decide : 0 < 2) (empty 2 (Fin 2))
    let W₁ : DenseLimitSpace 2 := finiteLimit (by decide : 0 < 2) (complete 2 (Fin 2))
    let ℱ : Set (Σ m : ℕ, UniformHypergraph 2 (Fin m)) := {⟨2, oneEdgeGraph 2⟩}
    let S : QuantumStat 2 := ⟨[(4, ⟨2, oneEdgeGraph 2⟩), (-1, ⟨1, empty 2 (Fin 1)⟩)]⟩
    W₀ ∈ extremalSpace 2 ℱ ∧ W₁ ∉ extremalSpace 2 ℱ ∧ S.eval W₀ < 0 ∧ 0 < S.eval W₁ := by
  intro W₀ W₁ ℱ S
  have htn : turanNumber 2 ℱ 2 = 0 := by
    rw [turanNumber_def]
    refine Nat.eq_zero_of_le_zero (Finset.sup_le fun H hH ↦ ?_)
    rw [mem_freeHypergraphs_iff, isFree_iff] at hH
    have hedges : H.edges = ∅ := by
      by_contra hne
      rcases Finset.nonempty_iff_ne_empty.mpr hne with ⟨e, he⟩
      rcases Finset.card_eq_two.mp (H.edge_card e he) with ⟨u, v, huv, rfl⟩
      let f : Fin 2 → Fin 2 := fun i ↦ if i = 0 then u else v
      have hfinj : Function.Injective f := fun a b hab ↦ by
        fin_cases a <;> fin_cases b <;> simp_all [f]
      refine hH ⟨2, oneEdgeGraph 2⟩ (Set.mem_singleton _)
        (embeds_iff.mpr ⟨f, isEmbed_iff.mpr ⟨hfinj, isHom_iff.mpr fun e' he' ↦ ?_⟩⟩)
      have he'u : e' = {0, 1} := (Finset.eq_univ_of_card e' (by
        simpa [oneEdgeGraph_def] using mem_edges_complete.mp he')).trans (by decide)
      subst he'u
      simpa [f, Finset.image_insert, Finset.image_singleton] using he
    simp [hedges]
  have htd : turanDensity 2 ℱ = 0 := by
    refine le_antisymm ?_ (turanDensity_nonneg 2 ℱ)
    have hle := turanDensity_le_turanNumber_div_choose ℱ (le_rfl : 2 ≤ 2)
    rw [htn] at hle
    simpa using hle
  have hW₀_edge : edgeDensityLimit 2 W₀ = 0 := by
    rw [edgeDensityLimit_finiteLimit]
    simp
  have hW₁_edge : edgeDensityLimit 2 W₁ = 1 / 2 := by
    rw [edgeDensityLimit_finiteLimit]
    have hc : #(complete 2 (Fin 2)).edges = 1 := by
      rw [card_edges_complete, Fintype.card_fin]
      decide
    rw [hc]
    norm_num
  have hW₀_mem : W₀ ∈ extremalSpace 2 ℱ := by
    rw [mem_extremalSpace_iff]
    refine ⟨fun F hF ↦ ?_, hW₀_edge.trans htd.symm⟩
    rw [Set.mem_singleton_iff.mp hF, ← edgeDensityLimit_def]
    exact hW₀_edge
  have hW₁_nmem : W₁ ∉ extremalSpace 2 ℱ := by
    rw [mem_extremalSpace_iff, hW₁_edge, htd]
    rintro ⟨_, h2⟩
    norm_num at h2
  have hhom_empty0 : homDensityLimit W₀ ⟨1, empty 2 (Fin 1)⟩ = 1 := by
    change homDensityLimit (finiteLimit (by decide : 0 < 2) (empty 2 (Fin 2)))
      ⟨1, empty 2 (Fin 1)⟩ = 1
    rw [homDensityLimit_finiteLimit]
    simp
  have hhom_empty1 : homDensityLimit W₁ ⟨1, empty 2 (Fin 1)⟩ = 1 := by
    change homDensityLimit (finiteLimit (by decide : 0 < 2) (complete 2 (Fin 2)))
      ⟨1, empty 2 (Fin 1)⟩ = 1
    rw [homDensityLimit_finiteLimit]
    simp
  have hS0 : S.eval W₀ < 0 := by
    rw [QuantumStat.eval_def]
    simp only [S, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      ← edgeDensityLimit_def, hW₀_edge, hhom_empty0]
    norm_num
  have hS1 : 0 < S.eval W₁ := by
    rw [QuantumStat.eval_def]
    simp only [S, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      ← edgeDensityLimit_def, hW₁_edge, hhom_empty1]
    norm_num
  exact ⟨hW₀_mem, hW₁_nmem, hS0, hS1⟩

end Witnesses

end Hypergraph
