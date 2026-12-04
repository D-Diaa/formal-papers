module

public import PaperLib.Dynamics.IteratedFunctionSystem.OpenSetCondition.StoppingWords
public import PaperLib.MeasureTheory.Geometric.PointwiseFrostman

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Countable One-Dimensional Similarity Iterated Function Systems

Foundational theory of countable one-dimensional contracting-similarity iterated function systems
(IIFS) $\Phi = \{\phi_i(x) = r_i x + a_i\}_{i \in \iota}$ on $\mathbb{R}$ with uniform contraction
bound $\sup_i r_i \le s < 1$ and bounded translations:

1. **Mauldin–Urbański limit set and Fernau attractor**: symbolic coding map
   `Dynamics.simCodingMap`, Mauldin–Urbański limit set
   `Dynamics.infiniteLimitSet` ($J_0 = \bigcup_{i \in \iota} \phi_i(J_0)$), Fernau compact
   attractor `Dynamics.infiniteAttractor` ($J = \overline{J_0} = \overline{\bigcup_{i \in \iota}
   \phi_i(J)}$), uniqueness of the Fernau attractor, and independence of the forward-invariant
   compact seed set.
2. **Finite-IFS approximation**: monotone exhaustion of `Dynamics.infiniteAttractor` by the
   Hutchinson attractors $F_n$ of finite prefixes $\{\phi_0, \dots, \phi_n\}$ in closure and
   Hausdorff distance.
3. **Mauldin–Urbański OSC dimension formula**: under `Dynamics.SatisfiesOSC`, summability
   $\sum_{i \in \iota} r_i \le 1$, exact Hausdorff dimension formula
   $\dim_{\mathrm{H}}(J_0) = \inf \{t \ge 0 : \sum_{i \in \iota} r_i^t \le 1\}$, and a concrete
   infinite geometric witness on $\mathbb{R}$.

## Main declarations

- `Dynamics.infiniteLimitSet`, `Dynamics.infiniteAttractor`,
  `Dynamics.iUnion_image_infiniteLimitSet`, `Dynamics.isCompact_infiniteAttractor`,
  `Dynamics.nonempty_infiniteAttractor`, `Dynamics.closure_iUnion_image_infiniteAttractor`,
  `Dynamics.eq_infiniteAttractor_of_closure_iUnion_eq`,
  `Dynamics.infiniteLimitSet_eq_iUnion_iInter`.
- `Dynamics.prefixAttractor`, `Dynamics.prefixAttractor_mono`,
  `Dynamics.prefixAttractor_subset_infiniteAttractor`,
  `Dynamics.closure_iUnion_prefixAttractor_eq`,
  `Dynamics.tendsto_hausdorffDist_prefixAttractor`.
- `Dynamics.tsum_ofReal_ratio_le_one_of_satisfiesOSC`, `Dynamics.dimH_infiniteLimitSet_le`,
  `Dynamics.dimH_infiniteLimitSet_eq_sInf`, `Dynamics.geomThirdIFS`,
  `Dynamics.dimH_infiniteLimitSet_geomThirdIFS`.
-/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

namespace Dynamics

/-! ### Section 1: Limit Set, Fernau Attractor, and Seed-Set Invariance -/

section Attractors

variable {ι : Type*}

/-- The Mauldin–Urbański limit set $J_0 = \{\pi_\Phi(\omega) : \omega \in \iota^{\mathbb{N}}\}$
of a family of real maps $\Phi = \{\phi_i\}_{i \in \iota}$. -/
noncomputable def infiniteLimitSet (ϕ : ι → ℝ → ℝ) : Set ℝ :=
  Set.range (simCodingMap ϕ)

/-- Definitional unfolding of `Dynamics.infiniteLimitSet`. -/
lemma infiniteLimitSet_def (ϕ : ι → ℝ → ℝ) :
    infiniteLimitSet ϕ = Set.range (simCodingMap ϕ) := rfl

/-- Characterization of membership in `Dynamics.infiniteLimitSet`. -/
@[simp, grind =]
lemma mem_infiniteLimitSet_iff {ϕ : ι → ℝ → ℝ} {x : ℝ} :
    x ∈ infiniteLimitSet ϕ ↔ ∃ ω : ℕ → ι, simCodingMap ϕ ω = x := Iff.rfl

/-- The Fernau attractor $J = \overline{J_0}$ of a family of real maps
$\Phi = \{\phi_i\}_{i \in \iota}$. -/
noncomputable def infiniteAttractor (ϕ : ι → ℝ → ℝ) : Set ℝ :=
  closure (infiniteLimitSet ϕ)

/-- Definitional unfolding of `Dynamics.infiniteAttractor`. -/
lemma infiniteAttractor_def (ϕ : ι → ℝ → ℝ) :
    infiniteAttractor ϕ = closure (infiniteLimitSet ϕ) := rfl

/-- Closure of `Dynamics.infiniteLimitSet` equals `Dynamics.infiniteAttractor`. -/
@[simp]
lemma closure_infiniteLimitSet (ϕ : ι → ℝ → ℝ) :
    closure (infiniteLimitSet ϕ) = infiniteAttractor ϕ := rfl

/-- The Mauldin–Urbański limit set is contained in the Fernau attractor. -/
lemma infiniteLimitSet_subset_infiniteAttractor (ϕ : ι → ℝ → ℝ) :
    infiniteLimitSet ϕ ⊆ infiniteAttractor ϕ := subset_closure

private lemma exists_norm_zero_le {ϕ : ι → ℝ → ℝ}
    (hbdd : Bornology.IsBounded (Set.range fun i ↦ ϕ i 0)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ i : ι, dist (ϕ i 0) 0 ≤ M := by
  obtain ⟨C, hC⟩ := hbdd.subset_closedBall 0
  refine ⟨max C 0, le_max_right _ _, fun i ↦ ?_⟩
  exact (mem_closedBall.mp (hC (mem_range_self i))).trans (le_max_left _ _)

private lemma wordProd_le_pow {r : ι → ℝ} (hr0 : ∀ i, 0 ≤ r i) {s : ℝ} (hs : ∀ i, r i ≤ s)
    (w : Word ι) : wordProd r w ≤ s ^ w.length := by
  induction w with
  | nil => simp
  | cons i u ih =>
    rw [wordProd_cons, List.length_cons, pow_succ']
    exact mul_le_mul (hs i) ih (wordProd_nonneg hr0 u) ((hr0 i).trans (hs i))

private lemma exists_wordMap_zero_cauchy_of_le {r : ι → ℝ} {ϕ : ι → ℝ → ℝ}
    (hsim : ∀ i, IsContractingSimilarity (r i) (ϕ i)) {s : ℝ} (hs1 : s < 1)
    (hs : ∀ i, r i ≤ s) (hbdd : Bornology.IsBounded (Set.range fun i ↦ ϕ i 0))
    (ω : ℕ → ι) :
    ∃ y : ℝ, Tendsto (fun n : ℕ ↦ wordMap ϕ (seqRestrict ω n) 0) atTop (𝓝 y) := by
  obtain ⟨M, _, hM⟩ := exists_norm_zero_le hbdd
  refine cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric s M hs1 fun n ↦ ?_)
  rw [seqRestrict_succ_append, wordMap_append, Function.comp_apply, wordMap_singleton,
    IsContractingSimilarity.dist_wordMap hsim]
  have hp := (wordProd_le_pow (fun i ↦ (hsim i).pos.le) hs (seqRestrict ω n)).trans_eq
    (by rw [length_seqRestrict])
  have hd : dist 0 (ϕ (ω n) 0) ≤ M := by rw [dist_comm]; exact hM (ω n)
  have hsn : 0 ≤ s ^ n := pow_nonneg ((hsim (ω n)).pos.le.trans (hs (ω n))) n
  exact (mul_le_mul hp hd dist_nonneg hsn).trans_eq (mul_comm _ _)

/-- For a uniformly contracting family of 1D similarities with bounded translations,
$\phi_{[\omega]_n}(x) \to \pi_\Phi(\omega)$ for every seed point $x \in \mathbb{R}$. -/
theorem tendsto_wordMap_simCodingMap_of_le {r : ι → ℝ} {ϕ : ι → ℝ → ℝ}
    (hsim : ∀ i, IsContractingSimilarity (r i) (ϕ i)) {s : ℝ} (hs1 : s < 1)
    (hs : ∀ i, r i ≤ s) (hbdd : Bornology.IsBounded (Set.range fun i ↦ ϕ i 0))
    (ω : ℕ → ι) (x : ℝ) :
    Tendsto (fun n : ℕ ↦ wordMap ϕ (seqRestrict ω n) x) atTop (𝓝 (simCodingMap ϕ ω)) := by
  have h0 : Tendsto (fun n : ℕ ↦ wordMap ϕ (seqRestrict ω n) 0) atTop (𝓝 (simCodingMap ϕ ω)) :=
    tendsto_nhds_limUnder (exists_wordMap_zero_cauchy_of_le hsim hs1 hs hbdd ω)
  have hs0 : 0 ≤ s := (hsim (ω 0)).pos.le.trans (hs (ω 0))
  have hdiff : Tendsto (fun n : ℕ ↦ dist (wordMap ϕ (seqRestrict ω n) x)
      (wordMap ϕ (seqRestrict ω n) 0)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hs0 hs1).mul_const (dist x 0))
      (fun _ ↦ dist_nonneg) fun n ↦ ?_
    rw [IsContractingSimilarity.dist_wordMap hsim, Real.dist_eq, sub_zero]
    exact mul_le_mul_of_nonneg_right
      ((wordProd_le_pow (fun i ↦ (hsim i).pos.le) hs (seqRestrict ω n)).trans_eq
        (by rw [length_seqRestrict])) (abs_nonneg x)
  exact tendsto_iff_dist_tendsto_zero.mpr <|
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hdiff.add (tendsto_iff_dist_tendsto_zero.mp h0))
      (fun _ ↦ dist_nonneg) fun n ↦ dist_triangle _ _ _

/-- Symbolic prepend equivariance $\pi_\Phi(i\omega) = \phi_i(\pi_\Phi(\omega))$ for countable
uniformly contracting similarity families. -/
theorem simCodingMap_seqPrepend_of_le {r : ι → ℝ} {ϕ : ι → ℝ → ℝ}
    (hsim : ∀ i, IsContractingSimilarity (r i) (ϕ i)) {s : ℝ} (hs1 : s < 1)
    (hs : ∀ i, r i ≤ s) (hbdd : Bornology.IsBounded (Set.range fun i ↦ ϕ i 0))
    (i : ι) (ω : ℕ → ι) :
    simCodingMap ϕ (seqPrepend i ω) = ϕ i (simCodingMap ϕ ω) := by
  have h1 := ((hsim i).continuous.tendsto _).comp
    (tendsto_wordMap_simCodingMap_of_le hsim hs1 hs hbdd ω 0)
  have h2 := (tendsto_wordMap_simCodingMap_of_le hsim hs1 hs hbdd (seqPrepend i ω) 0).comp
    (tendsto_add_atTop_nat 1)
  change Tendsto (fun n : ℕ ↦ wordMap ϕ (seqRestrict (seqPrepend i ω) (n + 1)) 0) atTop _ at h2
  rw [show (fun n : ℕ ↦ wordMap ϕ (seqRestrict (seqPrepend i ω) (n + 1)) 0) =
      fun n : ℕ ↦ ϕ i (wordMap ϕ (seqRestrict ω n) 0) by ext n; simp] at h2
  exact tendsto_nhds_unique h2 h1

/-- Symbolic word equivariance $\pi_\Phi(w\omega) = \phi_w(\pi_\Phi(\omega))$ for countable
uniformly contracting similarity families. -/
theorem simCodingMap_seqAppendWord_of_le {r : ι → ℝ} {ϕ : ι → ℝ → ℝ}
    (hsim : ∀ i, IsContractingSimilarity (r i) (ϕ i)) {s : ℝ} (hs1 : s < 1)
    (hs : ∀ i, r i ≤ s) (hbdd : Bornology.IsBounded (Set.range fun i ↦ ϕ i 0))
    (w : Word ι) (ω : ℕ → ι) :
    simCodingMap ϕ (seqAppendWord w ω) = wordMap ϕ w (simCodingMap ϕ ω) := by
  induction w with
  | nil => rfl
  | cons i u ih => simp [simCodingMap_seqPrepend_of_le hsim hs1 hs hbdd, ih]

/-- Mauldin–Urbański self-similarity of the limit set:
$J_0 = \bigcup_{i \in \iota} \phi_i(J_0)$. -/
theorem iUnion_image_infiniteLimitSet {r : ι → ℝ} {ϕ : ι → ℝ → ℝ}
    (hsim : ∀ i, IsContractingSimilarity (r i) (ϕ i)) {s : ℝ} (hs1 : s < 1)
    (hs : ∀ i, r i ≤ s) (hbdd : Bornology.IsBounded (Set.range fun i ↦ ϕ i 0)) :
    (⋃ i : ι, ϕ i '' infiniteLimitSet ϕ) = infiniteLimitSet ϕ := by
  ext x
  simp only [mem_iUnion, mem_image, mem_infiniteLimitSet_iff]
  constructor
  · rintro ⟨i, y, ⟨ω, rfl⟩, rfl⟩
    exact ⟨seqPrepend i ω, simCodingMap_seqPrepend_of_le hsim hs1 hs hbdd i ω⟩
  · rintro ⟨ω, rfl⟩
    refine ⟨ω 0, simCodingMap ϕ (seqShift ω), ⟨seqShift ω, rfl⟩, ?_⟩
    rw [← simCodingMap_seqPrepend_of_le hsim hs1 hs hbdd (ω 0) (seqShift ω)]
    congr 1; ext n; cases n <;> rfl

private lemma exists_forward_invariant_Icc {r : ι → ℝ} {ϕ : ι → ℝ → ℝ}
    (hsim : ∀ i, IsContractingSimilarity (r i) (ϕ i)) {s : ℝ} (hs1 : s < 1)
    (hs : ∀ i, r i ≤ s) (hbdd : Bornology.IsBounded (Set.range fun i ↦ ϕ i 0)) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ i : ι, MapsTo (ϕ i) (Icc (-R) R) (Icc (-R) R) := by
  obtain ⟨M, hM0, hM⟩ := exists_norm_zero_le hbdd
  have h1s : 0 < 1 - s := sub_pos.mpr hs1
  refine ⟨M / (1 - s), div_nonneg hM0 h1s.le, fun i x hx ↦ ?_⟩
  have hr0 : 0 ≤ r i := (hsim i).pos.le
  have hs0 : 0 ≤ s := hr0.trans (hs i)
  have hdist : dist (ϕ i x) 0 ≤ M / (1 - s) := by
    calc dist (ϕ i x) 0
        ≤ dist (ϕ i x) (ϕ i 0) + dist (ϕ i 0) 0 := dist_triangle _ _ _
      _ = r i * dist x 0 + dist (ϕ i 0) 0 := by rw [(hsim i).dist_eq x 0]
      _ ≤ s * (M / (1 - s)) + M := by
          gcongr
          · exact hs i
          · rw [Real.dist_eq, sub_zero, abs_le]; exact hx
          · exact hM i
      _ = M / (1 - s) := by field_simp; ring
  rw [Real.dist_eq, sub_zero, abs_le] at hdist
  exact hdist

/-- The Fernau attractor `Dynamics.infiniteAttractor ϕ` is bounded. -/
lemma isBounded_infiniteAttractor {r : ι → ℝ} {ϕ : ι → ℝ → ℝ}
    (hsim : ∀ i, IsContractingSimilarity (r i) (ϕ i)) {s : ℝ} (hs1 : s < 1)
    (hs : ∀ i, r i ≤ s) (hbdd : Bornology.IsBounded (Set.range fun i ↦ ϕ i 0)) :
    Bornology.IsBounded (infiniteAttractor ϕ) := by
  obtain ⟨R, _, hR⟩ := exists_forward_invariant_Icc hsim hs1 hs hbdd
  have hsub : infiniteLimitSet ϕ ⊆ Icc (-R) R := by
    rintro _ ⟨ω, rfl⟩
    refine isClosed_Icc.mem_of_tendsto (tendsto_wordMap_simCodingMap_of_le hsim hs1 hs hbdd ω 0)
      (Eventually.of_forall fun n ↦ ?_)
    have h0 : (0 : ℝ) ∈ Icc (-R) R := ⟨by linarith [show 0 ≤ R by linarith], by linarith⟩
    induction seqRestrict ω n with
    | nil => exact h0
    | cons i w ih => exact hR i ih
  exact (Metric.isBounded_Icc (-R) R).subset (closure_minimal hsub isClosed_Icc)

/-- The Fernau attractor `Dynamics.infiniteAttractor ϕ` is compact. -/
theorem isCompact_infiniteAttractor {r : ι → ℝ} {ϕ : ι → ℝ → ℝ}
    (hsim : ∀ i, IsContractingSimilarity (r i) (ϕ i)) {s : ℝ} (hs1 : s < 1)
    (hs : ∀ i, r i ≤ s) (hbdd : Bornology.IsBounded (Set.range fun i ↦ ϕ i 0)) :
    IsCompact (infiniteAttractor ϕ) :=
  Metric.isCompact_of_isClosed_isBounded isClosed_closure
    (isBounded_infiniteAttractor hsim hs1 hs hbdd)

/-- Whenever `ι` is nonempty, `Dynamics.infiniteAttractor ϕ` is nonempty. -/
theorem nonempty_infiniteAttractor [Nonempty ι] (ϕ : ι → ℝ → ℝ) :
    (infiniteAttractor ϕ).Nonempty :=
  ⟨simCodingMap ϕ (fun _ ↦ Classical.arbitrary ι), subset_closure ⟨_, rfl⟩⟩

/-- Fernau's attractor fixed-point equation:
$J = \overline{\bigcup_{i \in \iota} \phi_i(J)}$. -/
theorem closure_iUnion_image_infiniteAttractor {r : ι → ℝ} {ϕ : ι → ℝ → ℝ}
    (hsim : ∀ i, IsContractingSimilarity (r i) (ϕ i)) {s : ℝ} (hs1 : s < 1)
    (hs : ∀ i, r i ≤ s) (hbdd : Bornology.IsBounded (Set.range fun i ↦ ϕ i 0)) :
    closure (⋃ i : ι, ϕ i '' infiniteAttractor ϕ) = infiniteAttractor ϕ := by
  refine le_antisymm ?_ ?_
  · refine closure_minimal (iUnion_subset fun i ↦ ?_) isClosed_closure
    have hsub : ϕ i '' infiniteLimitSet ϕ ⊆ infiniteAttractor ϕ :=
      (subset_iUnion (fun j ↦ ϕ j '' infiniteLimitSet ϕ) i).trans
        ((iUnion_image_infiniteLimitSet hsim hs1 hs hbdd).subset.trans subset_closure)
    exact (image_closure_subset_closure_image (hsim i).continuous).trans
      (closure_minimal hsub isClosed_closure)
  · calc infiniteAttractor ϕ
        = closure (infiniteLimitSet ϕ) := rfl
      _ = closure (⋃ i : ι, ϕ i '' infiniteLimitSet ϕ) := by
          rw [iUnion_image_infiniteLimitSet hsim hs1 hs hbdd]
      _ ⊆ closure (⋃ i : ι, ϕ i '' infiniteAttractor ϕ) :=
          closure_mono (iUnion_mono fun i : ι ↦ image_mono subset_closure)

private lemma subset_closure_iUnion_wordMap {ϕ : ι → ℝ → ℝ}
    (hcont : ∀ i, Continuous (ϕ i)) {K : Set ℝ}
    (hK : closure (⋃ i : ι, ϕ i '' K) = K) (n : ℕ) :
    K ⊆ closure (⋃ w : {w : Word ι // w.length = n}, wordMap ϕ w.1 '' K) := by
  induction n with
  | zero =>
    intro x hx
    refine subset_closure (mem_iUnion.mpr ⟨⟨[], rfl⟩, x, hx, rfl⟩)
  | succ n ih =>
    intro x hx
    have hx' : x ∈ closure (⋃ i : ι, ϕ i '' K) := by rwa [hK]
    rw [Metric.mem_closure_iff] at hx' ⊢
    intro ε hε
    obtain ⟨y, hy, hxy⟩ := hx' (ε / 2) (half_pos hε)
    rcases mem_iUnion.mp hy with ⟨i, z, hzK, rfl⟩
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp ((hcont i).continuousAt (x := z))
      (ε / 2) (half_pos hε)
    obtain ⟨w, hw, hyw⟩ := Metric.mem_closure_iff.mp (ih hzK) δ hδ
    simp only [mem_iUnion, mem_image] at hw
    rcases hw with ⟨⟨w', hlen⟩, u, huK, rfl⟩
    refine ⟨wordMap ϕ (i :: w') u, mem_iUnion.mpr ⟨⟨i :: w', by simp [hlen]⟩, u, huK, rfl⟩, ?_⟩
    rw [wordMap_cons, Function.comp_apply]
    rw [dist_comm] at hyw
    have hfi : dist (ϕ i z) (ϕ i (wordMap ϕ w' u)) < ε / 2 := by
      rw [dist_comm]; exact hball hyw
    exact (dist_triangle x (ϕ i z) _).trans_lt (by linarith)

/-- Uniqueness of the Fernau attractor: any nonempty compact set $K \subseteq \mathbb{R}$
satisfying $\overline{\bigcup_{i \in \iota} \phi_i(K)} = K$ equals
`Dynamics.infiniteAttractor ϕ`. -/
theorem eq_infiniteAttractor_of_closure_iUnion_eq [Nonempty ι] {r : ι → ℝ} {ϕ : ι → ℝ → ℝ}
    (hsim : ∀ i, IsContractingSimilarity (r i) (ϕ i)) {s : ℝ} (hs1 : s < 1)
    (hs : ∀ i, r i ≤ s) (hbdd : Bornology.IsBounded (Set.range fun i ↦ ϕ i 0))
    {K : Set ℝ} (hKc : IsCompact K) (hKne : K.Nonempty)
    (hK : closure (⋃ i : ι, ϕ i '' K) = K) :
    K = infiniteAttractor ϕ := by
  have hmaps : ∀ w : Word ι, MapsTo (wordMap ϕ w) K K := fun w ↦ by
    induction w with
    | nil => exact mapsTo_id K
    | cons i u ih =>
      intro x hx
      exact hK ▸ subset_closure (mem_iUnion.mpr ⟨i, wordMap ϕ u x, ih hx, rfl⟩)
  refine le_antisymm ?_ ?_
  · obtain ⟨ω₀⟩ := (inferInstance : Nonempty (ℕ → ι))
    obtain ⟨z₀, hz₀⟩ := hKne
    have hlim_sub : infiniteLimitSet ϕ ⊆ K := by
      rintro _ ⟨ω, rfl⟩
      exact hKc.isClosed.mem_of_tendsto
        (tendsto_wordMap_simCodingMap_of_le hsim hs1 hs hbdd ω z₀)
        (Eventually.of_forall fun n ↦ hmaps (seqRestrict ω n) hz₀)
    have hJ_sub : infiniteAttractor ϕ ⊆ K := closure_minimal hlim_sub hKc.isClosed
    have hs0 : 0 ≤ s := (hsim (Classical.arbitrary ι)).pos.le.trans (hs (Classical.arbitrary ι))
    intro x hx
    change x ∈ closure (infiniteLimitSet ϕ)
    rw [Metric.mem_closure_iff]
    intro ε hε
    let D := diam K + 1
    have hD : 0 < D := by positivity
    have htend : Tendsto (fun n : ℕ ↦ s ^ n * D) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hs0 hs1).mul_const D
    obtain ⟨n, hn⟩ := (htend.eventually (gt_mem_nhds (half_pos hε))).exists
    obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.mp
      (subset_closure_iUnion_wordMap (fun i ↦ (hsim i).continuous) hK n hx)
      (ε / 2) (half_pos hε)
    simp only [mem_iUnion, mem_image] at hy
    obtain ⟨w', ⟨u, huK, hu_eq⟩⟩ := hy
    subst hu_eq
    obtain ⟨w, hlen⟩ := w'
    refine ⟨simCodingMap ϕ (seqAppendWord w ω₀),
      mem_infiniteLimitSet_iff.mpr ⟨seqAppendWord w ω₀, rfl⟩, ?_⟩
    rw [simCodingMap_seqAppendWord_of_le hsim hs1 hs hbdd w ω₀]
    have hp := (wordProd_le_pow (fun i ↦ (hsim i).pos.le) hs w).trans_eq
      (congrArg (s ^ ·) hlen)
    have hdu : dist u (simCodingMap ϕ ω₀) ≤ D :=
      (dist_le_diam_of_mem hKc.isBounded huK (hlim_sub ⟨ω₀, rfl⟩)).trans (by linarith)
    have hd2 : dist (wordMap ϕ w u) (wordMap ϕ w (simCodingMap ϕ ω₀)) < ε / 2 := by
      rw [IsContractingSimilarity.dist_wordMap hsim]
      exact (mul_le_mul hp hdu dist_nonneg (pow_nonneg hs0 n)).trans_lt hn
    exact (dist_triangle x (wordMap ϕ w u) _).trans_lt (by linarith)
  · obtain ⟨x₀, hx₀⟩ := hKne
    refine closure_minimal ?_ hKc.isClosed
    rintro _ ⟨ω, rfl⟩
    exact hKc.isClosed.mem_of_tendsto (tendsto_wordMap_simCodingMap_of_le hsim hs1 hs hbdd ω x₀)
      (Eventually.of_forall fun n ↦ hmaps (seqRestrict ω n) hx₀)

/-- Seed-set independence for `Dynamics.infiniteLimitSet`: for any nonempty compact set
$I \subseteq \mathbb{R}$ mapped into itself by every $\phi_i$,
$J_0 = \bigcup_{\omega \in \iota^{\mathbb{N}}} \bigcap_{n \in \mathbb{N}} \phi_{[\omega]_n}(I)$. -/
theorem infiniteLimitSet_eq_iUnion_iInter {r : ι → ℝ} {ϕ : ι → ℝ → ℝ}
    (hsim : ∀ i, IsContractingSimilarity (r i) (ϕ i)) {s : ℝ} (hs1 : s < 1)
    (hs : ∀ i, r i ≤ s) (hbdd : Bornology.IsBounded (Set.range fun i ↦ ϕ i 0))
    {I : Set ℝ} (hIc : IsCompact I) (hIne : I.Nonempty) (hI : ∀ i, MapsTo (ϕ i) I I) :
    infiniteLimitSet ϕ =
      ⋃ ω : ℕ → ι, ⋂ n : ℕ, wordMap ϕ (seqRestrict ω n) '' I := by
  have hmaps : ∀ w : Word ι, MapsTo (wordMap ϕ w) I I := fun w ↦ by
    induction w with
    | nil => exact mapsTo_id I
    | cons i u ih => exact (hI i).comp ih
  ext x
  simp only [mem_infiniteLimitSet_iff, mem_iUnion, mem_iInter, mem_image]
  constructor
  · rintro ⟨ω, rfl⟩
    refine ⟨ω, fun n ↦ ?_⟩
    have htail : simCodingMap ϕ (seqShift^[n] ω) ∈ I := by
      obtain ⟨y₀, hy₀⟩ := hIne
      exact hIc.isClosed.mem_of_tendsto
        (tendsto_wordMap_simCodingMap_of_le hsim hs1 hs hbdd (seqShift^[n] ω) y₀)
        (Eventually.of_forall fun m ↦ hmaps _ hy₀)
    refine ⟨simCodingMap ϕ (seqShift^[n] ω), htail, ?_⟩
    rw [← simCodingMap_seqAppendWord_of_le hsim hs1 hs hbdd (seqRestrict ω n) (seqShift^[n] ω),
      seqAppendWord_seqRestrict_seqShift]
  · rintro ⟨ω, hx⟩
    refine ⟨ω, ?_⟩
    have hs0 : 0 ≤ s := (hsim (ω 0)).pos.le.trans (hs (ω 0))
    have hlim : Tendsto (fun n : ℕ ↦ wordMap ϕ (seqRestrict ω n) (hx n).choose) atTop (𝓝 x) := by
      have hconst : (fun n : ℕ ↦ wordMap ϕ (seqRestrict ω n) (hx n).choose) = fun _ ↦ x :=
        funext fun n ↦ (hx n).choose_spec.2
      rw [hconst]; exact tendsto_const_nhds
    have hlim2 :
        Tendsto (fun n : ℕ ↦ wordMap ϕ (seqRestrict ω n) (hx n).choose) atTop
          (𝓝 (simCodingMap ϕ ω)) := by
      have h0 := tendsto_wordMap_simCodingMap_of_le hsim hs1 hs hbdd ω 0
      refine tendsto_iff_dist_tendsto_zero.mpr <| tendsto_of_tendsto_of_tendsto_of_le_of_le
        tendsto_const_nhds (by
          have hd : Tendsto (fun n : ℕ ↦ s ^ n * (diam I + dist 0 (hx 0).choose)) atTop (𝓝 0) :=
            by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hs0 hs1).mul_const _
          simpa using hd.add (tendsto_iff_dist_tendsto_zero.mp h0))
        (fun _ ↦ dist_nonneg) fun n ↦ ?_
      refine (dist_triangle _ (wordMap ϕ (seqRestrict ω n) 0) _).trans (add_le_add ?_ le_rfl)
      rw [IsContractingSimilarity.dist_wordMap hsim]
      have hp := (wordProd_le_pow (fun i ↦ (hsim i).pos.le) hs (seqRestrict ω n)).trans_eq
        (by rw [length_seqRestrict])
      have hdz : dist (hx n).choose 0 ≤ diam I + |(hx 0).choose| := by
        calc dist (hx n).choose 0
            ≤ dist (hx n).choose (hx 0).choose + dist (hx 0).choose 0 := dist_triangle _ _ _
          _ ≤ diam I + |(hx 0).choose| := by
              rw [Real.dist_eq (hx 0).choose 0, sub_zero]
              exact add_le_add
                (dist_le_diam_of_mem hIc.isBounded (hx n).choose_spec.1 (hx 0).choose_spec.1)
                le_rfl
      exact mul_le_mul hp hdz dist_nonneg (pow_nonneg hs0 n)
    exact tendsto_nhds_unique hlim2 hlim

end Attractors

/-! ### Section 2: Finite-IFS Approximation of Fernau Attractors -/

section FiniteApproximation

/-- The Hutchinson attractor $F_n$ of the first $n + 1$ maps $\{\phi_0, \dots, \phi_n\}$ of a
countable contracting-similarity family indexed by $\mathbb{N}$. -/
noncomputable def prefixAttractor {r : ℕ → ℝ} (ϕ : ℕ → ℝ → ℝ)
    (hsim : ∀ i, IsContractingSimilarity (r i) (ϕ i)) (n : ℕ) : Set ℝ :=
  ((isHyperbolicIFSWith_of_isContractingSimilarity
    (fun k : Fin (n + 1) ↦ hsim k.1)).attractor : Set ℝ)

/-- Every `Dynamics.prefixAttractor ϕ hsim n` is contained in
`Dynamics.infiniteAttractor ϕ`. -/
theorem prefixAttractor_subset_infiniteAttractor {r : ℕ → ℝ} {ϕ : ℕ → ℝ → ℝ}
    (hsim : ∀ i, IsContractingSimilarity (r i) (ϕ i)) {s : ℝ} (hs1 : s < 1)
    (hs : ∀ i, r i ≤ s) (hbdd : Bornology.IsBounded (Set.range fun i ↦ ϕ i 0)) (n : ℕ) :
    prefixAttractor ϕ hsim n ⊆ infiniteAttractor ϕ := by
  dsimp only [prefixAttractor]
  rw [IsHyperbolicIFSWith.attractor_eq]
  refine attractor_subset_of_mapsTo
    (isHyperbolicIFS_of_isContractingSimilarity (fun k : Fin (n + 1) ↦ hsim k.1))
    isClosed_closure (nonempty_infiniteAttractor ϕ) fun k x hx ↦ ?_
  rw [← closure_iUnion_image_infiniteAttractor hsim hs1 hs hbdd]
  exact subset_closure (mem_iUnion.mpr ⟨k.1, x, hx, rfl⟩)

/-- The finite-prefix attractors `Dynamics.prefixAttractor ϕ hsim n` are monotone in $n$. -/
theorem prefixAttractor_mono {r : ℕ → ℝ} {ϕ : ℕ → ℝ → ℝ}
    (hsim : ∀ i, IsContractingSimilarity (r i) (ϕ i)) {m n : ℕ} (hmn : m ≤ n) :
    prefixAttractor ϕ hsim m ⊆ prefixAttractor ϕ hsim n := by
  dsimp only [prefixAttractor]
  let hhyp_m := isHyperbolicIFSWith_of_isContractingSimilarity (fun k : Fin (m + 1) ↦ hsim k.1)
  let hhyp_n := isHyperbolicIFSWith_of_isContractingSimilarity (fun k : Fin (n + 1) ↦ hsim k.1)
  change (hhyp_m.attractor : Set ℝ) ⊆ (hhyp_n.attractor : Set ℝ)
  rw [hhyp_m.attractor_eq, hhyp_n.attractor_eq]
  refine attractor_subset_of_mapsTo hhyp_m.isHyperbolicIFS
    hhyp_n.isHyperbolicIFS.attractor.isCompact.isClosed
    hhyp_n.isHyperbolicIFS.attractor.nonempty fun k x hx ↦ ?_
  let k' : Fin (n + 1) := ⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.add_le_add_right hmn 1)⟩
  exact image_attractor_subset hhyp_n.isHyperbolicIFS k' (mem_image_of_mem _ hx)

/-- The closure of $\bigcup_{n \in \mathbb{N}} F_n$ equals `Dynamics.infiniteAttractor ϕ`. -/
theorem closure_iUnion_prefixAttractor_eq {r : ℕ → ℝ} {ϕ : ℕ → ℝ → ℝ}
    (hsim : ∀ i, IsContractingSimilarity (r i) (ϕ i)) {s : ℝ} (hs1 : s < 1)
    (hs : ∀ i, r i ≤ s) (hbdd : Bornology.IsBounded (Set.range fun i ↦ ϕ i 0)) :
    closure (⋃ n : ℕ, prefixAttractor ϕ hsim n) = infiniteAttractor ϕ := by
  refine le_antisymm ?_ ?_
  · exact closure_minimal
      (iUnion_subset (prefixAttractor_subset_infiniteAttractor hsim hs1 hs hbdd))
      isClosed_closure
  · refine closure_minimal ?_ isClosed_closure
    rintro _ ⟨ω, rfl⟩
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨R, hR0, hR⟩ := exists_forward_invariant_Icc hsim hs1 hs hbdd
    have hs0 : 0 ≤ s := (hsim 0).pos.le.trans (hs 0)
    have htend : Tendsto (fun k : ℕ ↦ s ^ k * (2 * R + 1)) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hs0 hs1).mul_const (2 * R + 1)
    obtain ⟨k, hk⟩ := (htend.eventually (gt_mem_nhds hε)).exists
    let N : ℕ := (Finset.range k).sup ω
    let ω' : ℕ → Fin (N + 1) := fun m ↦
      if hm : m < k then ⟨ω m, Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_range.mpr hm))⟩
      else ⟨0, Nat.zero_lt_succ N⟩
    have hseq_eq : ∀ (f g : ℕ → ℕ) (m : ℕ), (∀ j < m, f j = g j) →
        seqRestrict f m = seqRestrict g m := fun f g m ↦ by
      induction m generalizing f g with
      | zero => intro _; rfl
      | succ m ih =>
        intro h
        rw [seqRestrict_succ, seqRestrict_succ, h 0 (Nat.zero_lt_succ m),
          ih (seqShift f) (seqShift g) fun j hj ↦ h (j + 1) (Nat.succ_lt_succ hj)]
    have hpref : seqRestrict (fun m ↦ (ω' m).1) k = seqRestrict ω k :=
      hseq_eq _ _ k fun m hm ↦ by simp [ω', hm]
    let x := simCodingMap (fun j : Fin (N + 1) ↦ ϕ j.1) ω'
    have hx_mem : x ∈ prefixAttractor ϕ hsim N := by
      rw [prefixAttractor, ← range_simCodingMap_eq_attractor (fun j : Fin (N + 1) ↦ hsim j.1)]
      exact ⟨ω', rfl⟩
    refine ⟨x, mem_iUnion.mpr ⟨N, hx_mem⟩, ?_⟩
    have hx_eq : x = simCodingMap ϕ (fun m ↦ (ω' m).1) := by
      dsimp only [x]
      rw [simCodingMap_def, simCodingMap_def]
      congr 1; ext m
      have hgen : ∀ (τ : ℕ → Fin (N + 1)),
          wordMap (fun j : Fin (N + 1) ↦ ϕ j.1) (seqRestrict τ m) 0 =
            wordMap ϕ (seqRestrict (fun t ↦ (τ t).1) m) 0 := by
        induction m with
        | zero => intro _; rfl
        | succ m ih =>
          intro τ
          simp only [seqRestrict_succ, wordMap_cons, Function.comp_apply]
          exact congrArg (ϕ (τ 0).1) (ih (seqShift τ))
      exact hgen ω'
    have hx1 :
        simCodingMap ϕ ω = wordMap ϕ (seqRestrict ω k) (simCodingMap ϕ (seqShift^[k] ω)) := by
      conv_lhs => rw [← seqAppendWord_seqRestrict_seqShift ω k,
        simCodingMap_seqAppendWord_of_le hsim hs1 hs hbdd]
    have hx2 : x = wordMap ϕ (seqRestrict ω k)
        (simCodingMap ϕ (seqShift^[k] (fun m ↦ (ω' m).1))) := by
      rw [hx_eq]
      conv_lhs => rw [← seqAppendWord_seqRestrict_seqShift (fun m ↦ (ω' m).1) k,
        simCodingMap_seqAppendWord_of_le hsim hs1 hs hbdd, hpref]
    rw [hx1, hx2, IsContractingSimilarity.dist_wordMap hsim]
    have hIcc : ∀ τ : ℕ → ℕ, simCodingMap ϕ τ ∈ Icc (-R) R := fun τ ↦ by
      refine isClosed_Icc.mem_of_tendsto (tendsto_wordMap_simCodingMap_of_le hsim hs1 hs hbdd τ 0)
        (Eventually.of_forall fun m ↦ ?_)
      have h0 : (0 : ℝ) ∈ Icc (-R) R := ⟨by linarith, by linarith⟩
      induction seqRestrict τ m with
      | nil => exact h0
      | cons i u ih => exact hR i ih
    have h1 := hIcc (seqShift^[k] ω)
    have h2 := hIcc (seqShift^[k] (fun m ↦ (ω' m).1))
    have hdist : dist (simCodingMap ϕ (seqShift^[k] ω))
        (simCodingMap ϕ (seqShift^[k] (fun m ↦ (ω' m).1))) ≤ 2 * R + 1 := by
      rw [Real.dist_eq, abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    have hp := (wordProd_le_pow (fun i ↦ (hsim i).pos.le) hs (seqRestrict ω k)).trans_eq
      (by rw [length_seqRestrict])
    exact (mul_le_mul hp hdist dist_nonneg (pow_nonneg hs0 k)).trans_lt hk

/-- Convergence of the finite-prefix attractors `Dynamics.prefixAttractor ϕ hsim n` to
`Dynamics.infiniteAttractor ϕ` in Hausdorff distance. -/
theorem tendsto_hausdorffDist_prefixAttractor {r : ℕ → ℝ} {ϕ : ℕ → ℝ → ℝ}
    (hsim : ∀ i, IsContractingSimilarity (r i) (ϕ i)) {s : ℝ} (hs1 : s < 1)
    (hs : ∀ i, r i ≤ s) (hbdd : Bornology.IsBounded (Set.range fun i ↦ ϕ i 0)) :
    Tendsto (fun n : ℕ ↦ Metric.hausdorffDist (prefixAttractor ϕ hsim n) (infiniteAttractor ϕ))
      atTop (𝓝 0) := by
  refine tendsto_iff_dist_tendsto_zero.mpr (Metric.tendsto_atTop.mpr fun ε hε ↦ ?_)
  have hc := isCompact_infiniteAttractor hsim hs1 hs hbdd
  have hcl := closure_iUnion_prefixAttractor_eq hsim hs1 hs hbdd
  obtain ⟨t, ht_fin, ht_cov⟩ := hc.elim_nhds_subcover (fun x ↦ ball x (ε / 4))
    fun x _ ↦ ball_mem_nhds x (by positivity)
  have hex : ∀ x ∈ t, ∃ N : ℕ, ∃ y ∈ prefixAttractor ϕ hsim N, dist x y < ε / 4 := fun x hx ↦ by
    have hxJ : x ∈ closure (⋃ n, prefixAttractor ϕ hsim n) := hcl.symm ▸ ht_fin x hx
    obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.mp hxJ (ε / 4) (by positivity)
    rcases mem_iUnion.mp hy with ⟨N, hyN⟩
    exact ⟨N, y, hyN, hxy⟩
  choose N y hyN hxy using fun x : t ↦ hex x.1 x.2
  let M : ℕ := Finset.univ.sup (fun x : t ↦ N x)
  refine ⟨M, fun n hn ↦ ?_⟩
  have hhd : Metric.hausdorffDist (prefixAttractor ϕ hsim n) (infiniteAttractor ϕ) ≤ ε / 2 := by
    refine Metric.hausdorffDist_le_of_mem_dist (r := ε / 2) (by positivity)
      (fun a ha ↦ ?_) (fun b hb ↦ ?_)
    · exact ⟨a, prefixAttractor_subset_infiniteAttractor hsim hs1 hs hbdd n ha,
        by simp only [dist_self]; positivity⟩
    · obtain ⟨x, hxt, hbx⟩ := mem_iUnion₂.mp (ht_cov hb)
      let x' : t := ⟨x, hxt⟩
      have hy_mem : y x' ∈ prefixAttractor ϕ hsim n :=
        prefixAttractor_mono hsim ((Finset.le_sup (Finset.mem_univ x')).trans hn) (hyN x')
      have hdist_le : dist b (y x') ≤ ε / 2 :=
        (dist_triangle b x (y x')).trans (by linarith [mem_ball.mp hbx, hxy x'])
      exact ⟨y x', hy_mem, hdist_le⟩
  simp only [Real.dist_eq, sub_zero, abs_of_nonneg Metric.hausdorffDist_nonneg]
  linarith

end FiniteApproximation

/-! ### Section 3: Open Set Condition and Mauldin–Urbański Dimension Formula -/

section DimensionFormula

variable {ι : Type*}

private lemma volume_sim_image {r : ℝ} {ϕ : ℝ → ℝ} (hsim : IsContractingSimilarity r ϕ)
    (O : Set ℝ) :
    volume (ϕ '' O) = ENNReal.ofReal r * volume O := by
  have h := IsContractingSimilarity.volume_wordMap_image (fun _ : Unit ↦ hsim) [()] O
  rw [wordMap_singleton, wordProd_singleton] at h
  exact h

/-- For any countable contracting-similarity IFS satisfying `Dynamics.SatisfiesOSC`,
$\sum_{i \in \iota} r_i \le 1$. -/
theorem tsum_ofReal_ratio_le_one_of_satisfiesOSC [Countable ι] {r : ι → ℝ} {ϕ : ι → ℝ → ℝ}
    (hsim : ∀ i, IsContractingSimilarity (r i) (ϕ i)) (hosc : SatisfiesOSC ϕ) :
    (∑' i : ι, ENNReal.ofReal (r i)) ≤ 1 := by
  obtain ⟨O, hOo, hOb, hOne, hOsub, hOdisj⟩ := hosc
  have himg_meas : ∀ i : ι, MeasurableSet (ϕ i '' O) := fun i ↦ by
    have ho := IsContractingSimilarity.isOpen_wordMap_image (fun _ : Unit ↦ hsim i) [()] hOo
    rw [wordMap_singleton] at ho
    exact ho.measurableSet
  have hvol_pos : 0 < volume O := hOo.measure_pos volume hOne
  have hvol_top : volume O ≠ ⊤ := hOb.measure_lt_top.ne
  have hsum_le : (∑' i : ι, ENNReal.ofReal (r i)) * volume O ≤ 1 * volume O := by
    rw [one_mul, ← ENNReal.tsum_mul_right]
    calc (∑' i : ι, ENNReal.ofReal (r i) * volume O)
        = ∑' i : ι, volume (ϕ i '' O) := tsum_congr fun i ↦ (volume_sim_image (hsim i) O).symm
      _ = volume (⋃ i : ι, ϕ i '' O) := (measure_iUnion hOdisj himg_meas).symm
      _ ≤ volume O := measure_mono (iUnion_subset hOsub)
  have hsum_top : (∑' i : ι, ENNReal.ofReal (r i)) ≠ ⊤ :=
    (ENNReal.lt_top_of_mul_ne_top_left
      (ne_top_of_le_ne_top hvol_top (by simpa using hsum_le)) hvol_pos.ne').ne
  lift (∑' i : ι, ENNReal.ofReal (r i)) to ℝ≥0 using hsum_top with x
  lift volume O to ℝ≥0 using hvol_top with v
  have hv0 : 0 < v := ENNReal.coe_pos.mp hvol_pos
  exact ENNReal.coe_le_coe.mpr
    (le_of_mul_le_mul_right (by simpa [← ENNReal.coe_mul] using hsum_le) hv0)

private lemma wordProd_rpow_sum_le (r : ι → ℝ) (hr0 : ∀ i, 0 ≤ r i) (t : ℝ)
    (n : ℕ) :
    (∑' w : {w : Word ι // w.length = n}, ENNReal.ofReal (wordProd r w.1 ^ t)) ≤
      (∑' i : ι, ENNReal.ofReal (r i ^ t)) ^ n := by
  induction n with
  | zero =>
    have huniq : ∀ w : {w : Word ι // w.length = 0}, w = ⟨[], rfl⟩ := fun w ↦
      Subtype.ext (List.length_eq_zero_iff.mp w.2)
    rw [tsum_eq_single ⟨[], rfl⟩ fun w hw ↦ absurd (huniq w) hw]
    simp
  | succ n ih =>
    let e : ι × {w : Word ι // w.length = n} ≃ {w : Word ι // w.length = n + 1} :=
      { toFun := fun ⟨i, w⟩ ↦ ⟨i :: w.1, by simp [w.2]⟩
        invFun := fun ⟨w, hw⟩ ↦ match w, hw with
          | i :: u, hw' => ⟨i, ⟨u, Nat.succ.inj hw'⟩⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨_ :: _, _⟩ ↦ rfl }
    rw [← e.tsum_eq, tsum_prod']
    have hterm : ∀ i : ι,
        (∑' w : {w : Word ι // w.length = n}, ENNReal.ofReal (wordProd r (e (i, w)).1 ^ t)) =
          ENNReal.ofReal (r i ^ t) *
            ∑' w : {w : Word ι // w.length = n}, ENNReal.ofReal (wordProd r w.1 ^ t) := fun i ↦ by
      rw [← ENNReal.tsum_mul_left]
      refine tsum_congr fun w ↦ ?_
      change ENNReal.ofReal (wordProd r (i :: w.1) ^ t) =
        ENNReal.ofReal (r i ^ t) * ENNReal.ofReal (wordProd r w.1 ^ t)
      rw [wordProd_cons, Real.mul_rpow (hr0 i) (wordProd_nonneg hr0 w.1),
        ENNReal.ofReal_mul (Real.rpow_nonneg (hr0 i) t)]
    simp_rw [hterm, ENNReal.tsum_mul_right, pow_succ']
    gcongr

/-- Upper bound in Mauldin–Urbański's dimension formula: if
$\sum_{i \in \iota} r_i^t \le 1$ ($t \in \mathbb{R}_{\ge 0}$), then
$\dim_{\mathrm{H}}(J_0) \le t$. -/
theorem dimH_infiniteLimitSet_le [Countable ι] [Nonempty ι] {r : ι → ℝ} {ϕ : ι → ℝ → ℝ}
    (hsim : ∀ i, IsContractingSimilarity (r i) (ϕ i)) {s : ℝ} (hs1 : s < 1)
    (hs : ∀ i, r i ≤ s) (hbdd : Bornology.IsBounded (Set.range fun i ↦ ϕ i 0))
    {t : ℝ≥0} (ht : (∑' i : ι, ENNReal.ofReal (r i ^ (t : ℝ))) ≤ 1) :
    dimH (infiniteLimitSet ϕ) ≤ t := by
  by_cases ht0 : t = 0
  · subst ht0
    simp only [NNReal.coe_zero, Real.rpow_zero, ENNReal.ofReal_one, ENNReal.coe_zero,
      nonpos_iff_eq_zero] at ht ⊢
    by_cases hsub : Subsingleton ι
    · obtain ⟨i₀⟩ := (inferInstance : Nonempty ι)
      have huniq : infiniteLimitSet ϕ = {simCodingMap ϕ (fun _ ↦ i₀)} := by
        ext x; simp only [mem_infiniteLimitSet_iff, mem_singleton_iff]
        constructor
        · rintro ⟨ω, rfl⟩; congr 1; ext n; exact Subsingleton.elim _ _
        · rintro rfl; exact ⟨_, rfl⟩
      rw [huniq, dimH_singleton]
    · rw [not_subsingleton_iff_nontrivial] at hsub
      classical
      obtain ⟨i, j, hij⟩ := exists_pair_ne ι
      have h2 : (2 : ℝ≥0∞) ≤ ∑' _ : ι, (1 : ℝ≥0∞) := by
        calc (2 : ℝ≥0∞) = (1 : ℝ≥0∞) + 1 := by norm_num
          _ ≤ ∑ k ∈ ({i, j} : Finset ι), (1 : ℝ≥0∞) := by rw [Finset.sum_pair hij]
          _ ≤ ∑' _ : ι, (1 : ℝ≥0∞) := sum_le_tsum {i, j}
      exact absurd (h2.trans ht) (by norm_num)
  · have ht_pos : (0 : ℝ) < (t : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht0)
    have hJc := isCompact_infiniteAttractor hsim hs1 hs hbdd
    let J := infiniteAttractor ϕ
    let C : ℝ≥0∞ := ENNReal.ofReal (diam J) ^ (t : ℝ)
    have hC_ne_top : C ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top
    have hμ : μH[(t : ℝ)] (infiniteLimitSet ϕ) ≤ C := by
      rw [Measure.hausdorffMeasure_apply]
      refine iSup₂_le fun δ hδ ↦ ?_
      have hs0 : 0 ≤ s := (hsim (Classical.arbitrary ι)).pos.le.trans (hs (Classical.arbitrary ι))
      let D := diam J + 1
      have hD : 0 < D := by positivity
      let δ₀ : ℝ := if δ = ⊤ then 1 else δ.toReal
      have hδ₀_pos : 0 < δ₀ := by
        dsimp only [δ₀]; split_ifs with h
        · exact zero_lt_one
        · exact ENNReal.toReal_pos hδ.ne' h
      have htend : Tendsto (fun n : ℕ ↦ s ^ n * D) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hs0 hs1).mul_const D
      obtain ⟨n, hn⟩ := (htend.eventually (gt_mem_nhds hδ₀_pos)).exists
      have hδn : ENNReal.ofReal (s ^ n * D) ≤ δ := by
        dsimp only [δ₀] at hn
        split_ifs at hn with h
        · rw [h]; exact le_top
        · rw [← ENNReal.ofReal_toReal h]
          exact ENNReal.ofReal_le_ofReal hn.le
      classical
      obtain ⟨f, hf⟩ := Countable.exists_injective_nat {w : Word ι // w.length = n}
      let B : ℕ → Set ℝ := fun k ↦ if h : ∃ w, f w = k then wordMap ϕ h.choose.1 '' J else ∅
      have hcov : infiniteLimitSet ϕ ⊆ ⋃ k : ℕ, B k := by
        rintro _ ⟨ω, rfl⟩
        let w : {w : Word ι // w.length = n} := ⟨seqRestrict ω n, length_seqRestrict ω n⟩
        have hex : ∃ u, f u = f w := ⟨w, rfl⟩
        refine mem_iUnion.mpr ⟨f w, ?_⟩
        have hBk : B (f w) = wordMap ϕ (Classical.choose hex).1 '' J := dite_eq_left hex
        rw [hBk, hf (Classical.choose_spec hex)]
        refine ⟨simCodingMap ϕ (seqShift^[n] ω), subset_closure ⟨_, rfl⟩, ?_⟩
        rw [← simCodingMap_seqAppendWord_of_le hsim hs1 hs hbdd (seqRestrict ω n) (seqShift^[n] ω),
          seqAppendWord_seqRestrict_seqShift]
      have hdiam : ∀ k : ℕ, ediam (B k) ≤ δ := fun k ↦ by
        by_cases hk : ∃ w, f w = k
        · have hBk : B k = wordMap ϕ (Classical.choose hk).1 '' J := dite_eq_left hk
          rw [hBk]
          refine (ediam_le fun x hx y hy ↦ ?_).trans hδn
          rcases hx with ⟨a, ha, rfl⟩; rcases hy with ⟨b, hb, rfl⟩
          rw [edist_dist, IsContractingSimilarity.dist_wordMap hsim]
          refine ENNReal.ofReal_le_ofReal (mul_le_mul
            ((wordProd_le_pow (fun i ↦ (hsim i).pos.le) hs hk.choose.1).trans
              (le_of_eq (congrArg (s ^ ·) hk.choose.2)))
            ((dist_le_diam_of_mem hJc.isBounded ha hb).trans (by linarith))
            dist_nonneg (pow_nonneg hs0 n))
        · have hBk : B k = ∅ := dite_eq_right hk
          rw [hBk, ediam_empty]
          exact zero_le
      refine (iInf₂_le B hcov).trans ((iInf_le _ hdiam).trans ?_)
      have hed_le : ∀ w : {w : Word ι // w.length = n},
          ediam (wordMap ϕ w.1 '' J) ^ (t : ℝ) ≤
            C * ENNReal.ofReal (wordProd r w.1 ^ (t : ℝ)) := fun w ↦ by
        have hed_real : ediam (wordMap ϕ w.1 '' J) ≤ ENNReal.ofReal (wordProd r w.1 * diam J) := by
          refine ediam_le fun x hx y hy ↦ ?_
          rcases hx with ⟨a, ha, rfl⟩; rcases hy with ⟨b, hb, rfl⟩
          rw [edist_dist, IsContractingSimilarity.dist_wordMap hsim]
          exact ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_left (dist_le_diam_of_mem hJc.isBounded ha hb)
              (wordProd_nonneg (fun i ↦ (hsim i).pos.le) w.1))
        calc ediam (wordMap ϕ w.1 '' J) ^ (t : ℝ)
            ≤ ENNReal.ofReal (wordProd r w.1 * diam J) ^ (t : ℝ) :=
              ENNReal.rpow_le_rpow hed_real (by positivity)
          _ = ENNReal.ofReal (diam J * wordProd r w.1) ^ (t : ℝ) := by rw [mul_comm]
          _ = C * ENNReal.ofReal (wordProd r w.1 ^ (t : ℝ)) := by
              rw [ENNReal.ofReal_mul diam_nonneg,
                ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
                ENNReal.ofReal_rpow_of_nonneg
                  (wordProd_nonneg (fun i ↦ (hsim i).pos.le) w.1) (by positivity)]
      have hterm_le : ∀ k : ℕ,
          (⨆ (_ : (B k).Nonempty), ediam (B k) ^ (t : ℝ)) ≤
            ∑' w : {w : Word ι // w.length = n},
              if f w = k then C * ENNReal.ofReal (wordProd r w.1 ^ (t : ℝ)) else 0 := fun k ↦ by
        by_cases hk : ∃ w, f w = k
        · have hBk : B k = wordMap ϕ (Classical.choose hk).1 '' J := dite_eq_left hk
          rw [hBk]
          refine iSup_le fun _ ↦ (hed_le hk.choose).trans_eq ?_
          rw [tsum_eq_single hk.choose fun w hw ↦ by
            split_ifs with h
            · exact absurd (hf (h.trans hk.choose_spec.symm)) hw
            · rfl]
          split_ifs with h
          · rfl
          · exact absurd hk.choose_spec h
        · have hBk : B k = ∅ := dite_eq_right hk
          rw [hBk]
          refine iSup_le fun hne ↦ False.elim (hne.ne_empty rfl)
      calc (∑' k : ℕ, ⨆ (_ : (B k).Nonempty), ediam (B k) ^ (t : ℝ))
          ≤ ∑' k : ℕ, ∑' w : {w : Word ι // w.length = n},
              if f w = k then C * ENNReal.ofReal (wordProd r w.1 ^ (t : ℝ)) else 0 :=
            tsum_le_tsum hterm_le
        _ = ∑' w : {w : Word ι // w.length = n}, ∑' k : ℕ,
              if f w = k then C * ENNReal.ofReal (wordProd r w.1 ^ (t : ℝ)) else 0 :=
            tsum_comm
        _ = ∑' w : {w : Word ι // w.length = n}, C * ENNReal.ofReal (wordProd r w.1 ^ (t : ℝ)) :=
            tsum_congr fun w ↦ by
              rw [tsum_eq_single (f w) fun k hk ↦ by
                split_ifs with h
                · exact absurd h.symm hk
                · rfl]
              split_ifs with h
              · rfl
              · exact absurd rfl h
        _ = C * ∑' w : {w : Word ι // w.length = n}, ENNReal.ofReal (wordProd r w.1 ^ (t : ℝ)) :=
            ENNReal.tsum_mul_left
        _ ≤ C * (∑' i : ι, ENNReal.ofReal (r i ^ (t : ℝ))) ^ n :=
            mul_right_mono (wordProd_rpow_sum_le r (fun i ↦ (hsim i).pos.le) (t : ℝ) n)
        _ ≤ C * 1 ^ n := mul_right_mono ((pow_le_one' ht n).trans_eq (one_pow n).symm)
        _ = C := by simp
    exact dimH_le_of_hausdorffMeasure_ne_top (lt_of_le_of_lt hμ hC_ne_top.lt_top).ne

private lemma ofReal_le_dimH_finite_sim_osc [Fintype ι] [Nonempty ι] {r : ι → ℝ}
    {S : ι → ℝ → ℝ} (hsim : ∀ i, IsContractingSimilarity (r i) (S i))
    (hosc : SatisfiesOSC S) {s : ℝ} (hs0 : 0 < s) (hsum : ∑ i : ι, r i ^ s = 1) :
    ENNReal.ofReal s ≤ dimH ((isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor :
      Set ℝ) := by
  let hhyp := isHyperbolicIFSWith_of_isContractingSimilarity hsim
  let K : Set ℝ := (hhyp.attractor : Set ℝ)
  obtain ⟨O, hOo, hOb, hOne, hOsub, hOdisj⟩ := hosc
  obtain ⟨M₀, hM₀⟩ := hOb.subset_closedBall 0
  let s_max := Finset.univ.sup' Finset.univ_nonempty r
  have hs_max_lt : s_max < 1 := sup_r_lt_one fun i ↦ (hsim i).lt_one
  let C₀ := Finset.univ.sup' Finset.univ_nonempty fun i ↦ dist (S i 0) 0
  have hC₀_nn : 0 ≤ C₀ := dist_nonneg.trans (Finset.le_sup' (fun i ↦ dist (S i 0) 0)
    (Finset.mem_univ (Classical.arbitrary ι)))
  let R : ℝ := max (max M₀ 1) (C₀ / (1 - s_max))
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one ((le_max_right M₀ 1).trans (le_max_left _ _))
  let a : ℝ := -R
  let b : ℝ := R
  have hab : a < b := by linarith
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have hmap_ab : ∀ i : ι, MapsTo (S i) (Icc a b) (Icc a b) := fun i x hx ↦ by
    have h1s : 0 < 1 - s_max := sub_pos.mpr hs_max_lt
    have hCR : C₀ / (1 - s_max) ≤ R := le_max_right _ _
    have hs_max_nn : 0 ≤ s_max := (hsim i).pos.le.trans (Finset.le_sup' r (Finset.mem_univ i))
    have hdx : dist x 0 ≤ R := by rw [Real.dist_eq, sub_zero, abs_le]; exact hx
    have hd : dist (S i x) 0 ≤ R := by
      calc dist (S i x) 0
          ≤ dist (S i x) (S i 0) + dist (S i 0) 0 := dist_triangle _ _ _
        _ = r i * dist x 0 + dist (S i 0) 0 := by rw [(hsim i).dist_eq x 0]
        _ ≤ s_max * R + C₀ := add_le_add
            (mul_le_mul (Finset.le_sup' r (Finset.mem_univ i)) hdx dist_nonneg hs_max_nn)
            (Finset.le_sup' (fun j ↦ dist (S j 0) 0) (Finset.mem_univ i))
        _ ≤ s_max * R + (1 - s_max) * R :=
            add_le_add le_rfl ((div_le_iff₀' h1s).mp hCR)
        _ = R := by ring
    rw [Real.dist_eq, sub_zero, abs_le] at hd
    exact hd
  let hhomeo : ℝ ≃ₜ ℝ :=
    { toFun := fun x ↦ (x - a) / (b - a)
      invFun := fun y ↦ a + (b - a) * y
      left_inv := fun x ↦ by field_simp [hba_pos.ne']; ring
      right_inv := fun y ↦ by field_simp [hba_pos.ne']; ring
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hhomeo_lip : LipschitzWith ⟨(b - a)⁻¹, inv_nonneg.mpr hba_pos.le⟩ hhomeo := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    change dist (hhomeo x) (hhomeo y) ≤ (b - a)⁻¹ * dist x y
    rw [Real.dist_eq, Real.dist_eq]
    simp only [hhomeo, Homeomorph.homeomorph_mk_coe, Equiv.coe_fn_mk]
    rw [show (x - a) / (b - a) - (y - a) / (b - a) = (b - a)⁻¹ * (x - y) by ring, abs_mul,
      abs_of_pos (inv_pos.mpr hba_pos)]
  let S' : ι → ℝ → ℝ := fun i y ↦ hhomeo (S i (hhomeo.symm y))
  have hsim' : ∀ i, IsContractingSimilarity (r i) (S' i) := fun i ↦
    ⟨(hsim i).pos, (hsim i).lt_one, fun x y ↦ by
      simp only [S', Real.dist_eq, hhomeo, Homeomorph.homeomorph_mk_coe, Equiv.coe_fn_mk,
        Homeomorph.homeomorph_mk_coe_symm, Equiv.coe_fn_symm_mk]
      have hd : |S i (a + (b - a) * x) - S i (a + (b - a) * y)| =
          r i * |(a + (b - a) * x) - (a + (b - a) * y)| := by
        simpa [Real.dist_eq] using (hsim i).dist_eq (a + (b - a) * x) (a + (b - a) * y)
      rw [show (S i (a + (b - a) * x) - a) / (b - a) - (S i (a + (b - a) * y) - a) / (b - a) =
        (S i (a + (b - a) * x) - S i (a + (b - a) * y)) / (b - a) by ring, abs_div,
        abs_of_pos hba_pos, hd, show (a + (b - a) * x) - (a + (b - a) * y) =
        (b - a) * (x - y) by ring, abs_mul, abs_of_pos hba_pos]
      field_simp [hba_pos.ne']⟩
  let hhyp' := isHyperbolicIFSWith_of_isContractingSimilarity hsim'
  have hK_eq : hhomeo '' K = (hhyp'.attractor : Set ℝ) := by
    have hiUnion : (⋃ i : ι, S i '' (hhyp.isHyperbolicIFS.attractor : Set ℝ)) =
        (hhyp.isHyperbolicIFS.attractor : Set ℝ) :=
      iUnion_image_attractor hhyp.isHyperbolicIFS
    dsimp only [K]
    rw [hhyp.attractor_eq, hhyp'.attractor_eq]
    exact congrArg SetLike.coe (map_homeomorph_attractor_eq hhomeo hiUnion
      (fun _ _ ↦ rfl) hhyp'.isHyperbolicIFS)
  have he_Iab : hhomeo '' Icc a b = Icc (0 : ℝ) 1 := by
    ext y
    simp only [mem_image, mem_Icc, hhomeo, Homeomorph.homeomorph_mk_coe, Equiv.coe_fn_mk]
    constructor
    · rintro ⟨x, ⟨hxa, hxb⟩, rfl⟩
      exact ⟨div_nonneg (by linarith) hba_pos.le, (div_le_one hba_pos).mpr (by linarith)⟩
    · rintro ⟨hy0, hy1⟩
      refine ⟨a + (b - a) * y, ⟨by nlinarith, by nlinarith⟩, ?_⟩
      field_simp [hba_pos.ne']; ring
  have hmap' : ∀ i, MapsTo (S' i) (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1) := fun i y hy ↦ by
    rw [← he_Iab] at hy ⊢
    rcases hy with ⟨x, hx, rfl⟩
    exact ⟨S i x, hmap_ab i hx, by simp [S']⟩
  have hosc' : SatisfiesOSC S' := by
    refine ⟨hhomeo '' O, hhomeo.isOpen_image.mpr hOo, ?_, hOne.image hhomeo, ?_, ?_⟩
    · refine (isBounded_Icc (0 : ℝ) 1).subset ?_
      rw [← he_Iab]
      refine image_mono fun x hx ↦ ?_
      have hd := mem_closedBall.mp (hM₀ hx)
      rw [Real.dist_eq, sub_zero, abs_le] at hd
      have hMR : M₀ ≤ R := (le_max_left M₀ 1).trans (le_max_left _ _)
      exact ⟨by linarith, by linarith⟩
    · intro i
      rw [show S' i '' (hhomeo '' O) = hhomeo '' (S i '' O) by
        rw [← image_comp]; ext y; simp [S']]
      exact image_mono (hOsub i)
    · intro i j hij
      rw [show S' i '' (hhomeo '' O) = hhomeo '' (S i '' O) by
          rw [← image_comp]; ext y; simp [S'],
        show S' j '' (hhomeo '' O) = hhomeo '' (S j '' O) by
          rw [← image_comp]; ext y; simp [S']]
      exact Set.disjoint_image_of_injective hhomeo.injective (hOdisj hij)
  obtain ⟨A, _, hFrost⟩ :=
    exists_isFrostmanMeasure_naturalSelfSimilarMeasure hsim' hmap' hs0 hsum hosc'
  let μ := naturalSelfSimilarMeasure S' r s
  have hμ_prob := isProbabilityMeasure_naturalSelfSimilarMeasure hsim' hsum
  have hK'_meas : MeasurableSet (hhyp'.attractor : Set ℝ) :=
    hhyp'.attractor.isCompact.measurableSet
  have hμ_K' : μ (hhyp'.attractor : Set ℝ) = 1 := by
    have htot := measure_add_measure_compl hK'_meas (μ := μ)
    rw [measure_univ, naturalSelfSimilarMeasure_attractor_compl hsim' s, add_zero] at htot
    exact htot
  have hμ_pos : μ (hhyp'.attractor : Set ℝ) ≠ 0 := by rw [hμ_K']; exact one_ne_zero
  have hdimK' : ENNReal.ofReal s ≤ dimH (hhyp'.attractor : Set ℝ) :=
    hFrost.ofReal_le_dimH hμ_pos
  calc ENNReal.ofReal s
      ≤ dimH (hhyp'.attractor : Set ℝ) := hdimK'
    _ = dimH (hhomeo '' K) := by rw [hK_eq]
    _ ≤ dimH K := hhomeo_lip.dimH_image_le K

/-- **Mauldin–Urbański Dimension Formula** for a countable 1D contracting-similarity IFS
satisfying the Open Set Condition:
$\dim_{\mathrm{H}}(J_0) = \inf \{ t \in \mathbb{R}_{\ge 0} : \sum_{i \in \iota} r_i^t \le 1 \}$. -/
theorem dimH_infiniteLimitSet_eq_sInf [Countable ι] [Nonempty ι] {r : ι → ℝ} {ϕ : ι → ℝ → ℝ}
    (hsim : ∀ i, IsContractingSimilarity (r i) (ϕ i)) {s : ℝ} (hs1 : s < 1)
    (hs : ∀ i, r i ≤ s) (hbdd : Bornology.IsBounded (Set.range fun i ↦ ϕ i 0))
    (hosc : SatisfiesOSC ϕ) :
    dimH (infiniteLimitSet ϕ) =
      ⨅ (t : ℝ≥0) (_ : (∑' i : ι, ENNReal.ofReal (r i ^ (t : ℝ))) ≤ 1), (t : ℝ≥0∞) := by
  refine le_antisymm (le_iInf₂ fun t ht ↦ dimH_infiniteLimitSet_le hsim hs1 hs hbdd ht) ?_
  by_contra! hlt
  obtain ⟨u, hu_dim, hu_inf⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hlt
  obtain ⟨t, hut, ht_inf⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hu_inf
  have ht_pos : (0 : ℝ) < (t : ℝ) :=
    NNReal.coe_pos.mpr (ENNReal.coe_lt_coe.mp (zero_le.trans_lt hut))
  have h1_le_inf :
      (⨅ (q : ℝ≥0) (_ : (∑' i : ι, ENNReal.ofReal (r i ^ (q : ℝ))) ≤ 1), (q : ℝ≥0∞)) ≤ 1 := by
    refine iInf₂_le 1 ?_
    simpa using tsum_ofReal_ratio_le_one_of_satisfiesOSC hsim hosc
  have ht_lt_one : (t : ℝ) < 1 := by
    have hlt1 : (t : ℝ≥0∞) < 1 := ht_inf.trans_le h1_le_inf
    exact_mod_cast hlt1
  have hgt_one : 1 < ∑' i : ι, ENNReal.ofReal (r i ^ (t : ℝ)) := by
    by_contra! hle
    exact ht_inf.not_ge (iInf₂_le t hle)
  rw [tsum_eq_iSup_sum, lt_iSup_iff] at hgt_one
  obtain ⟨F, hF⟩ := hgt_one
  have hF_ne : F.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty] at hF
    exact not_lt_of_ge zero_le_one hF
  have : Nonempty F := ⟨⟨hF_ne.choose, hF_ne.choose_spec⟩⟩
  have hcont_sum : ∀ S : Finset ι, Continuous (fun x : ℝ ↦ ∑ i ∈ S, r i ^ x) := fun S ↦ by
    classical
    induction S using Finset.induction_on with
    | empty => simp [continuous_const]
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (Continuous.rpow continuous_const continuous_id
        fun _ ↦ Or.inl (hsim a).pos.ne').add ih
  let g : ℝ → ℝ := fun x ↦ ∑ i ∈ F, r i ^ x
  have hg_cont : Continuous g := hcont_sum F
  have hgt : 1 < g (t : ℝ) := by
    have hcoe : (1 : ℝ≥0∞) < ENNReal.ofReal (g (t : ℝ)) := by
      simpa [g, ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ Real.rpow_nonneg (hsim i).pos.le _)]
        using hF
    exact (ENNReal.ofReal_lt_ofReal_iff (Finset.sum_pos (fun i _ ↦
      Real.rpow_pos_of_pos (hsim i).pos _) hF_ne)).mp (by simpa using hcoe)
  have hg1 : g 1 ≤ 1 := by
    have hsum1 : (∑ i ∈ F, ENNReal.ofReal (r i)) ≤ 1 :=
      (sum_le_tsum F).trans (tsum_ofReal_ratio_le_one_of_satisfiesOSC hsim hosc)
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ (hsim i).pos.le)] at hsum1
    have h1' : g 1 = ∑ i ∈ F, r i := by simp [g]
    rw [h1']
    exact (ENNReal.ofReal_le_one).mp hsum1
  obtain ⟨s_F, hs_F_mem, hs_F_eq⟩ := intermediate_value_Icc' ht_lt_one.le hg_cont.continuousOn
    ⟨hg1, hgt.le⟩
  have hs_F_pos : 0 < s_F := lt_of_lt_of_le ht_pos hs_F_mem.1
  let r_F : F → ℝ := fun i ↦ r i.1
  let ϕ_F : F → ℝ → ℝ := fun i ↦ ϕ i.1
  have hsim_F : ∀ i : F, IsContractingSimilarity (r_F i) (ϕ_F i) := fun i ↦ hsim i.1
  have hosc_F : SatisfiesOSC ϕ_F := by
    obtain ⟨O, hOo, hOb, hOne, hOsub, hOdisj⟩ := hosc
    exact ⟨O, hOo, hOb, hOne, fun i ↦ hOsub i.1, fun i j hij ↦
      hOdisj (fun h ↦ hij (Subtype.ext h))⟩
  have hsum_F : ∑ i : F, r_F i ^ s_F = 1 :=
    (Finset.sum_coe_sort F (fun i ↦ r i ^ s_F)).trans hs_F_eq
  have hdim_F := ofReal_le_dimH_finite_sim_osc hsim_F hosc_F hs_F_pos hsum_F
  have hsub_F :
      ((isHyperbolicIFSWith_of_isContractingSimilarity hsim_F).attractor : Set ℝ) ⊆
        infiniteLimitSet ϕ := by
    intro x hx
    rw [← range_simCodingMap_eq_attractor hsim_F] at hx
    obtain ⟨ω, rfl⟩ := hx
    refine ⟨fun n ↦ (ω n).1, ?_⟩
    have htend1 := tendsto_wordMap_zero_simCodingMap hsim_F ω
    have htend2 := tendsto_wordMap_simCodingMap_of_le hsim hs1 hs hbdd (fun n ↦ (ω n).1) 0
    have heq : (fun n : ℕ ↦ wordMap ϕ_F (seqRestrict ω n) 0) =
        fun n : ℕ ↦ wordMap ϕ (seqRestrict (fun m ↦ (ω m).1) n) 0 := by
      ext n
      have hgen : ∀ (τ : ℕ → F),
          wordMap ϕ_F (seqRestrict τ n) 0 =
            wordMap ϕ (seqRestrict (fun m ↦ (τ m).1) n) 0 := by
        induction n with
        | zero => intro _; rfl
        | succ n ih =>
          intro τ
          simp only [seqRestrict_succ, wordMap_cons, Function.comp_apply]
          exact congrArg (ϕ (τ 0).1) (ih (seqShift τ))
      exact hgen ω
    rw [heq] at htend1
    exact (tendsto_nhds_unique htend1 htend2).symm
  have hle_dim : (t : ℝ≥0∞) ≤ dimH (infiniteLimitSet ϕ) := by
    calc (t : ℝ≥0∞)
        = ENNReal.ofReal (t : ℝ) := ENNReal.ofReal_coe_nnreal.symm
      _ ≤ ENNReal.ofReal s_F := ENNReal.ofReal_le_ofReal hs_F_mem.1
      _ ≤ dimH ((isHyperbolicIFSWith_of_isContractingSimilarity hsim_F).attractor : Set ℝ) :=
          hdim_F
      _ ≤ dimH (infiniteLimitSet ϕ) := dimH_mono hsub_F
  exact (hut.trans_le hle_dim).not_gt hu_dim

end DimensionFormula

/-! ### Section 4: Concrete Infinite Geometric Witness -/

section Witness

/-- Concrete infinite contracting-similarity IFS on $\mathbb{R}$ given by
$\phi_n(x) = 3^{-(n + 1)} x + \frac{1 - 3^{-n}}{2}$ ($n \in \mathbb{N}$), which satisfies the
Open Set Condition on $(0, 1)$ and has Hausdorff dimension $\frac{\log 2}{\log 3}$. -/
noncomputable def geomThirdIFS (n : ℕ) (x : ℝ) : ℝ :=
  x / 3 ^ (n + 1) + (1 - 1 / 3 ^ n) / 2

/-- Definitional unfolding of `Dynamics.geomThirdIFS`. -/
lemma geomThirdIFS_def (n : ℕ) (x : ℝ) :
    geomThirdIFS n x = x / 3 ^ (n + 1) + (1 - 1 / 3 ^ n) / 2 := rfl

private lemma isContractingSimilarity_geomThirdIFS (n : ℕ) :
    IsContractingSimilarity ((3 : ℝ)⁻¹ ^ (n + 1)) (geomThirdIFS n) := by
  refine ⟨by positivity, pow_lt_one₀ (by positivity) (by norm_num) (Nat.succ_ne_zero n),
    fun x y ↦ ?_⟩
  rw [Real.dist_eq, Real.dist_eq, geomThirdIFS_def, geomThirdIFS_def]
  rw [show x / 3 ^ (n + 1) + (1 - 1 / 3 ^ n) / 2 -
    (y / 3 ^ (n + 1) + (1 - 1 / 3 ^ n) / 2) = (3 : ℝ)⁻¹ ^ (n + 1) * (x - y) by
      rw [inv_pow]; ring,
    abs_mul, abs_of_pos (by positivity)]

private lemma satisfiesOSC_geomThirdIFS : SatisfiesOSC geomThirdIFS := by
  refine ⟨Ioo (0 : ℝ) 1, isOpen_Ioo, isBounded_Ioo 0 1, ⟨1 / 2, by norm_num⟩, ?_, ?_⟩
  · rintro n _ ⟨x, hx, rfl⟩
    rw [geomThirdIFS_def, mem_Ioo]
    have hpow : (1 : ℝ) ≤ 3 ^ n := one_le_pow₀ (by norm_num)
    have hpow_pos : (0 : ℝ) < 3 ^ n := by positivity
    constructor
    · exact add_pos_of_pos_of_nonneg (div_pos hx.1 (by positivity : (0 : ℝ) < 3 ^ (n + 1)))
        (div_nonneg (sub_nonneg.mpr (div_le_one_of_le₀ hpow hpow_pos.le)) zero_le_two)
    · have hlt : x / 3 ^ (n + 1) + (1 - 1 / (3 : ℝ) ^ n) / 2 <
          (1 - 1 / (3 : ℝ) ^ (n + 1)) / 2 := by
        rw [pow_succ]; field_simp; linarith [hx.2]
      have hle : (1 - 1 / (3 : ℝ) ^ (n + 1)) / 2 < 1 := by
        have : (0 : ℝ) < 1 / (3 : ℝ) ^ (n + 1) := by positivity
        linarith
      exact hlt.trans hle
  · intro m n hmn
    wlog hlt : m < n generalizing m n
    · exact (this hmn.symm (lt_of_le_of_ne (not_lt.mp hlt) hmn.symm)).symm
    rw [disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hy_eq⟩
    have hm1 : m + 1 ≤ n := hlt
    have hpow_le : (3 : ℝ) ^ (m + 1) ≤ 3 ^ n := pow_le_pow_right₀ (by norm_num) hm1
    have hx_hi : geomThirdIFS m x < (1 - 1 / (3 : ℝ) ^ (m + 1)) / 2 := by
      rw [geomThirdIFS_def, pow_succ]; field_simp; linarith [hx.2]
    have hy_lo : (1 - 1 / (3 : ℝ) ^ n) / 2 < geomThirdIFS n y := by
      rw [geomThirdIFS_def]; linarith [div_pos hy.1 (by positivity : (0 : ℝ) < 3 ^ (n + 1))]
    have hmid : (1 - 1 / (3 : ℝ) ^ (m + 1)) / 2 ≤ (1 - 1 / (3 : ℝ) ^ n) / 2 := by
      have hinv : (1 : ℝ) / 3 ^ n ≤ 1 / 3 ^ (m + 1) :=
        one_div_le_one_div_of_le (by positivity) hpow_le
      linarith
    linarith [hx_hi, hy_lo, hmid, hy_eq]

/-- Hausdorff dimension of the Mauldin–Urbański limit set of `Dynamics.geomThirdIFS` equals
$\frac{\log 2}{\log 3}$. -/
theorem dimH_infiniteLimitSet_geomThirdIFS :
    dimH (infiniteLimitSet geomThirdIFS) = ENNReal.ofReal (Real.log 2 / Real.log 3) := by
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  let s₀ : ℝ≥0 := ⟨Real.log 2 / Real.log 3, div_nonneg hlog2 hlog3.le⟩
  have hs₀_coe : (s₀ : ℝ) = Real.log 2 / Real.log 3 := rfl
  have hbdd : Bornology.IsBounded (Set.range fun n : ℕ ↦ geomThirdIFS n 0) := by
    refine Metric.isBounded_iff.mpr ⟨2, ?_⟩
    rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩
    have hm0 : 0 ≤ geomThirdIFS m 0 := by
      rw [geomThirdIFS_def, zero_div, zero_add]
      have : (1 : ℝ) / 3 ^ m ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity)
      linarith
    have hm1 : geomThirdIFS m 0 ≤ 1 := by
      rw [geomThirdIFS_def, zero_div, zero_add]
      have : (0 : ℝ) ≤ 1 / 3 ^ m := by positivity
      linarith
    have hn0 : 0 ≤ geomThirdIFS n 0 := by
      rw [geomThirdIFS_def, zero_div, zero_add]
      have : (1 : ℝ) / 3 ^ n ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity)
      linarith
    have hn1 : geomThirdIFS n 0 ≤ 1 := by
      rw [geomThirdIFS_def, zero_div, zero_add]
      have : (0 : ℝ) ≤ 1 / 3 ^ n := by positivity
      linarith
    rw [Real.dist_eq, abs_le]; constructor <;> linarith
  have hs1 : (1 / 3 : ℝ) < 1 := by norm_num
  have hs : ∀ n : ℕ, (3 : ℝ)⁻¹ ^ (n + 1) ≤ 1 / 3 := fun n ↦
    (pow_le_of_le_one (by norm_num) (by norm_num) (Nat.succ_ne_zero n)).trans_eq (by norm_num)
  rw [dimH_infiniteLimitSet_eq_sInf isContractingSimilarity_geomThirdIFS hs1 hs hbdd
    satisfiesOSC_geomThirdIFS]
  have hrpow : ∀ (t : ℝ≥0) (n : ℕ),
      ((3 : ℝ)⁻¹ ^ (n + 1)) ^ (t : ℝ) = ((3 : ℝ) ^ (-(t : ℝ))) ^ (n + 1) := fun t n ↦ by
    rw [← Real.rpow_natCast ((3 : ℝ)⁻¹) (n + 1), ← Real.rpow_mul (by norm_num),
      Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num),
      show -(((n + 1 : ℕ) : ℝ) * (t : ℝ)) = -(t : ℝ) * ((n + 1 : ℕ) : ℝ) by ring,
      Real.rpow_mul (by norm_num), Real.rpow_natCast]
  have hbase_s₀ : (3 : ℝ) ^ (-(s₀ : ℝ)) = 1 / 2 := by
    rw [hs₀_coe, Real.rpow_neg (by norm_num), Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3),
      mul_div_cancel₀ _ hlog3.ne', Real.exp_log (by norm_num)]
    norm_num
  have hsum_half_real : Summable (fun n : ℕ ↦ ((1 / 2 : ℝ) ^ (n + 1))) :=
    (summable_geometric_two.mul_left (1 / 2)).congr fun n ↦ by rw [pow_succ']
  have hval_half_real : (∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1)) = 1 := by
    rw [show (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) = fun n : ℕ ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n by
        ext n; rw [pow_succ'], tsum_mul_left, tsum_geometric_two]
    norm_num
  have htsum_s₀ : (∑' n : ℕ, ENNReal.ofReal (((3 : ℝ)⁻¹ ^ (n + 1)) ^ (s₀ : ℝ))) = 1 := by
    simp_rw [hrpow, hbase_s₀]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity) hsum_half_real, hval_half_real,
      ENNReal.ofReal_one]
  refine le_antisymm ?_ (le_iInf₂ fun t ht ↦ ?_)
  · exact (iInf₂_le s₀ htsum_s₀.le).trans_eq ENNReal.ofReal_coe_nnreal.symm
  · rw [← ENNReal.ofReal_coe_nnreal (p := t), ENNReal.ofReal_le_ofReal_iff t.coe_nonneg]
    by_contra! hlt_t
    have hbase_gt : (1 / 2 : ℝ) < (3 : ℝ) ^ (-(t : ℝ)) := by
      rw [← hbase_s₀]
      exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (neg_lt_neg hlt_t)
    have hterm_ge : ∀ n : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + 1)) ≤
        ENNReal.ofReal (((3 : ℝ)⁻¹ ^ (n + 1)) ^ (t : ℝ)) := fun n ↦ by
      rw [hrpow]
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by norm_num) hbase_gt.le (n + 1))
    have hsum_half_enn : (∑' n : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + 1))) = 1 := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity) hsum_half_real,
        hval_half_real, ENNReal.ofReal_one]
    have hsum_gt : (1 : ℝ≥0∞) < ∑' n : ℕ, ENNReal.ofReal (((3 : ℝ)⁻¹ ^ (n + 1)) ^ (t : ℝ)) := by
      by_cases ht0 : t = 0
      · subst ht0
        simp only [NNReal.coe_zero, Real.rpow_zero, ENNReal.ofReal_one]
        calc (1 : ℝ≥0∞) < (1 : ℝ≥0∞) + 1 := by norm_num
          _ = ∑ k ∈ ({0, 1} : Finset ℕ), (1 : ℝ≥0∞) := by rw [Finset.sum_pair (by decide)]
          _ ≤ ∑' _ : ℕ, (1 : ℝ≥0∞) := sum_le_tsum {0, 1}
      · have ht_pos : (0 : ℝ) < (t : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht0)
        set q : ℝ := (3 : ℝ) ^ (-(t : ℝ))
        have hq_nn : 0 ≤ q := by positivity
        have hq_lt1 : q < 1 :=
          Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr ht_pos)
        have hsum_q : Summable (fun n : ℕ ↦ q ^ (n + 1)) :=
          (summable_geometric_of_lt_one hq_nn hq_lt1).mul_left q |>.congr fun n ↦ by
            rw [pow_succ']
        have hreal_lt : (1 : ℝ) < ∑' n : ℕ, q ^ (n + 1) := by
          rw [← hval_half_real, hsum_half_real.tsum_eq_zero_add, hsum_q.tsum_eq_zero_add]
          have h0 : (1 / 2 : ℝ) ^ (0 + 1) < q ^ (0 + 1) := by simpa [q] using hbase_gt
          have htail : (∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1 + 1)) ≤ ∑' n : ℕ, q ^ (n + 1 + 1) :=
            Summable.tsum_le_tsum (fun n ↦ pow_le_pow_left₀ (by norm_num) hbase_gt.le (n + 1 + 1))
              ((summable_geometric_two.mul_left (1 / 4)).congr fun n ↦ by ring)
              ((summable_geometric_of_lt_one hq_nn hq_lt1).mul_left (q ^ 2) |>.congr fun n ↦ by
                ring)
          linarith
        simp_rw [hrpow]
        change (1 : ℝ≥0∞) < ∑' n : ℕ, ENNReal.ofReal (q ^ (n + 1))
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity) hsum_q, ← ENNReal.ofReal_one]
        exact (ENNReal.ofReal_lt_ofReal_iff (lt_trans zero_lt_one hreal_lt)).mpr hreal_lt
    exact (ht.trans_lt hsum_gt).false

end Witness

end Dynamics

