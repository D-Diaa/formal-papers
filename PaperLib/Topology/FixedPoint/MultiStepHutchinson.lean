module

public import PaperLib.Topology.FixedPoint.MultiStepContraction
public import Mathlib.Topology.MetricSpace.Closeds

/-!
# Multi-Step Hutchinson Union Operators and Hyperspace Attractors

This module develops bounded-set diameter contraction bounds for multi-step $\varphi$-contractions,
Hausdorff distance contraction estimates for Cartesian product images and indexed unions, and the
Mihail–Miculescu / Strobin–Swaczyna generalized Hutchinson–Barnsley fixed-point theorem for
multivalued multi-step union operators on `TopologicalSpace.NonemptyCompacts`.

## Main declarations

- `IsMultiStepPhiContraction.diam_image_pi_le`: diameter contraction bound for Cartesian products of
  bounded sets under a multi-step $\varphi$-contraction.
- `Set.multiStepHutchinsonOp`, `Metric.hausdorffDist_multiStepHutchinsonOp_le`: set-level multi-step
  Hutchinson union operator and its Hausdorff $\Phi$-contraction bound.
- `TopologicalSpace.NonemptyCompacts.multiStepHutchinsonOp`,
  `TopologicalSpace.NonemptyCompacts.isMultiStepPhiContraction_multiStepHutchinsonOp`,
  `TopologicalSpace.NonemptyCompacts.multiStepAttractor`,
  `TopologicalSpace.NonemptyCompacts.existsUnique_fixedPoint_multiStepHutchinsonOp`,
  `TopologicalSpace.NonemptyCompacts.tendsto_presicSeq_multiStepHutchinsonOp`: the multivalued
  multi-step Hutchinson union operator on `TopologicalSpace.NonemptyCompacts` and its unique
  nonempty compact attractor.
-/

@[expose] public section

section DiameterAndSetHutchinsonOp

open Set Filter
open scoped Topology

/-- **Bounded-Set Diameter Contraction Bound**: if $T : (\mathrm{Fin}\,m \to X) \to X$ is a
multi-step $\varphi$-contraction on a pseudometric space $X$ and $(D_i)_{i \in \mathrm{Fin}\,m}$ is
a tuple of bounded subsets of $X$ whose diameters are all at most $r \ge 0$, then the image
$T(\prod_i D_i)$ satisfies $\mathrm{diam}\bigl(T(\prod_i D_i)\bigr) \le \varphi(r)$. -/
theorem IsMultiStepPhiContraction.diam_image_pi_le {X : Type*} [PseudoMetricSpace X] {m : ℕ}
    {φ : ℝ → ℝ} {T : (Fin m → X) → X} (hT : IsMultiStepPhiContraction φ T)
    {D : Fin m → Set X} (hD_bdd : ∀ i, Bornology.IsBounded (D i)) {r : ℝ} (hr : 0 ≤ r)
    (hD_le : ∀ i, Metric.diam (D i) ≤ r) :
    Metric.diam (T '' Set.pi Set.univ D) ≤ φ r := by
  refine Metric.diam_le_of_forall_dist_le (hT.isComparisonFunction.apply_nonneg hr) ?_
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  exact hT.dist_le_of_forall_dist_le hr fun i ↦
    (Metric.dist_le_diam_of_mem (hD_bdd i) (hx i trivial) (hy i trivial)).trans (hD_le i)

/-- **Explicit Maximum-Diameter Contraction Bound**: for $m \ge 1$ and bounded subsets
$D_0, \dots, D_{m-1} \subseteq X$,
$\mathrm{diam}\bigl(T(\prod_i D_i)\bigr) \le \varphi\bigl(\max_{i \in \mathrm{Fin}\,m}
\mathrm{diam}(D_i)\bigr)$. -/
theorem IsMultiStepPhiContraction.diam_image_pi_le_sup' {X : Type*} [PseudoMetricSpace X] {m : ℕ}
    [NeZero m] {φ : ℝ → ℝ} {T : (Fin m → X) → X} (hT : IsMultiStepPhiContraction φ T)
    {D : Fin m → Set X} (hD_bdd : ∀ i, Bornology.IsBounded (D i)) :
    Metric.diam (T '' Set.pi Set.univ D) ≤
      φ (Finset.univ.sup' Finset.univ_nonempty (fun i : Fin m ↦ Metric.diam (D i))) := by
  have hr : 0 ≤ Finset.univ.sup' Finset.univ_nonempty (fun i : Fin m ↦ Metric.diam (D i)) :=
    Metric.diam_nonneg.trans
      (Finset.le_sup' (fun i : Fin m ↦ Metric.diam (D i)) (Finset.mem_univ 0))
  exact hT.diam_image_pi_le hD_bdd hr fun i ↦
    Finset.le_sup' (fun j : Fin m ↦ Metric.diam (D j)) (Finset.mem_univ i)

/-- Specialized diameter contraction bound for a constant tuple of copies of a single bounded
subset $D \subseteq X$: $\mathrm{diam}\bigl(T(D^m)\bigr) \le \varphi(\mathrm{diam}(D))$. -/
lemma IsMultiStepPhiContraction.diam_image_pi_const_le {X : Type*} [PseudoMetricSpace X] {m : ℕ}
    {φ : ℝ → ℝ} {T : (Fin m → X) → X} (hT : IsMultiStepPhiContraction φ T)
    {D : Set X} (hD_bdd : Bornology.IsBounded D) :
    Metric.diam (T '' Set.pi Set.univ (fun _ : Fin m ↦ D)) ≤ φ (Metric.diam D) :=
  hT.diam_image_pi_le (fun _ ↦ hD_bdd) Metric.diam_nonneg (fun _ ↦ le_rfl)

/-- **Hausdorff Distance Contraction for a Single Multi-Step Map**: if $T : (\mathrm{Fin}\,m \to X)
\to X$ is a multi-step $\varphi$-contraction on a pseudometric space $X$ and $(A_i), (B_i)$ are
tuples of nonempty compact subsets of $X$ with $d_{\mathrm{H}}(A_i, B_i) \le r$ ($r \ge 0$) for all
$i$, then $d_{\mathrm{H}}\bigl(T(\prod_i A_i), T(\prod_i B_i)\bigr) \le \varphi(r)$. -/
theorem IsMultiStepPhiContraction.hausdorffDist_image_pi_le {X : Type*} [PseudoMetricSpace X]
    {m : ℕ} {φ : ℝ → ℝ} {T : (Fin m → X) → X} (hT : IsMultiStepPhiContraction φ T)
    {A B : Fin m → Set X} (hA : ∀ i, IsCompact (A i)) (hB : ∀ i, IsCompact (B i))
    (hA_ne : ∀ i, (A i).Nonempty) (hB_ne : ∀ i, (B i).Nonempty)
    {r : ℝ} (hr : 0 ≤ r) (hdist : ∀ i, Metric.hausdorffDist (A i) (B i) ≤ r) :
    Metric.hausdorffDist (T '' Set.pi Set.univ A) (T '' Set.pi Set.univ B) ≤ φ r := by
  have hfin : ∀ i, Metric.hausdorffEDist (A i) (B i) ≠ ⊤ := fun i ↦
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
      (hA_ne i) (hB_ne i) (hA i).isBounded (hB i).isBounded
  refine Metric.hausdorffDist_le_of_mem_dist (hT.isComparisonFunction.apply_nonneg hr) ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    have hex : ∀ i : Fin m, ∃ y ∈ B i, dist (x i) y ≤ r := fun i ↦ by
      obtain ⟨y, hy, hxy⟩ := (hB i).exists_infDist_eq_dist (hB_ne i) (x i)
      exact ⟨y, hy,
        (hxy.symm.le.trans (Metric.infDist_le_hausdorffDist_of_mem (hx i trivial) (hfin i))).trans
          (hdist i)⟩
    choose y hy_mem hy_dist using hex
    exact ⟨T y, ⟨y, fun i _ ↦ hy_mem i, rfl⟩, hT.dist_le_of_forall_dist_le hr hy_dist⟩
  · rintro _ ⟨y, hy, rfl⟩
    have hex : ∀ i : Fin m, ∃ x ∈ A i, dist x (y i) ≤ r := fun i ↦ by
      obtain ⟨x, hx, hyx⟩ := (hA i).exists_infDist_eq_dist (hA_ne i) (y i)
      have hfin' : Metric.hausdorffEDist (B i) (A i) ≠ ⊤ :=
        Metric.hausdorffEDist_comm (s := B i) (t := A i) ▸ hfin i
      have hle : dist (y i) x ≤ r :=
        (hyx.symm.le.trans (Metric.infDist_le_hausdorffDist_of_mem (hy i trivial) hfin')).trans
          (Metric.hausdorffDist_comm (s := A i) (t := B i) ▸ hdist i)
      exact ⟨x, hx, dist_comm x (y i) ▸ hle⟩
    choose x hx_mem hx_dist using hex
    refine ⟨T x, ⟨x, fun i _ ↦ hx_mem i, rfl⟩, ?_⟩
    rw [dist_comm]
    exact hT.dist_le_of_forall_dist_le hr hx_dist

/-- **Bounded-Set Hausdorff Distance Contraction under Right-Continuity**: if $\varphi$ is
right-continuous at $r \ge 0$ within $[r, \infty)$, then the Hausdorff contraction bound
$d_{\mathrm{H}}\bigl(T(\prod_i A_i), T(\prod_i B_i)\bigr) \le \varphi(r)$ holds for arbitrary
nonempty bounded subsets $A_i, B_i \subseteq X$ without assuming compactness. -/
theorem IsMultiStepPhiContraction.hausdorffDist_image_pi_le_of_continuousWithinAt
    {X : Type*} [PseudoMetricSpace X] {m : ℕ} {φ : ℝ → ℝ} {T : (Fin m → X) → X}
    (hT : IsMultiStepPhiContraction φ T)
    {A B : Fin m → Set X} (hA_ne : ∀ i, (A i).Nonempty) (hB_ne : ∀ i, (B i).Nonempty)
    (hA_bdd : ∀ i, Bornology.IsBounded (A i)) (hB_bdd : ∀ i, Bornology.IsBounded (B i))
    {r : ℝ} (hr : 0 ≤ r) (hcont : ContinuousWithinAt φ (Ici r) r)
    (hdist : ∀ i, Metric.hausdorffDist (A i) (B i) ≤ r) :
    Metric.hausdorffDist (T '' Set.pi Set.univ A) (T '' Set.pi Set.univ B) ≤ φ r := by
  have hfin : ∀ i, Metric.hausdorffEDist (A i) (B i) ≠ ⊤ := fun i ↦
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
      (hA_ne i) (hB_ne i) (hA_bdd i) (hB_bdd i)
  have hseq : Tendsto (fun n : ℕ ↦ r + 1 / ((n : ℝ) + 1)) atTop (𝓝[≥] r) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · simpa using (tendsto_const_nhds (x := r)).add tendsto_one_div_add_atTop_nhds_zero_nat
    · exact Eventually.of_forall fun n ↦ le_add_of_nonneg_right (by positivity)
  have hφ_seq : Tendsto (fun n : ℕ ↦ φ (r + 1 / ((n : ℝ) + 1))) atTop (𝓝 (φ r)) :=
    hcont.tendsto.comp hseq
  refine ge_of_tendsto hφ_seq (Eventually.of_forall fun n ↦ ?_)
  have hε : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  have hrε : 0 ≤ r + 1 / ((n : ℝ) + 1) := add_nonneg hr hε.le
  refine Metric.hausdorffDist_le_of_mem_dist (hT.isComparisonFunction.apply_nonneg hrε) ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    have hex : ∀ i : Fin m, ∃ y ∈ B i, dist (x i) y ≤ r + 1 / ((n : ℝ) + 1) := fun i ↦ by
      obtain ⟨y, hy, hxy⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt (hx i trivial)
        (lt_of_le_of_lt (hdist i) (lt_add_of_pos_right r hε)) (hfin i)
      exact ⟨y, hy, hxy.le⟩
    choose y hy_mem hy_dist using hex
    exact ⟨T y, ⟨y, fun i _ ↦ hy_mem i, rfl⟩, hT.dist_le_of_forall_dist_le hrε hy_dist⟩
  · rintro _ ⟨y, hy, rfl⟩
    have hex : ∀ i : Fin m, ∃ x ∈ A i, dist x (y i) ≤ r + 1 / ((n : ℝ) + 1) := fun i ↦ by
      obtain ⟨x, hx, hxy⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt' (hy i trivial)
        (lt_of_le_of_lt (hdist i) (lt_add_of_pos_right r hε)) (hfin i)
      exact ⟨x, hx, hxy.le⟩
    choose x hx_mem hx_dist using hex
    refine ⟨T x, ⟨x, fun i _ ↦ hx_mem i, rfl⟩, ?_⟩
    rw [dist_comm]
    exact hT.dist_le_of_forall_dist_le hrε hx_dist

/-- Set-level multi-step Hutchinson union operator
$\mathcal{F}(K_0, \dots, K_{m-1}) = \bigcup_{i \in \iota} f_i(K_0 \times \dots \times K_{m-1})$
associated with an indexed family of $m$-ary operators $f : \iota \to (\mathrm{Fin}\,m \to X) \to
X$. -/
def Set.multiStepHutchinsonOp {ι X : Type*} {m : ℕ} (f : ι → (Fin m → X) → X)
    (K : Fin m → Set X) : Set X :=
  ⋃ i : ι, f i '' Set.pi Set.univ K

/-- Unfolding identity for `Set.multiStepHutchinsonOp f`. -/
lemma Set.multiStepHutchinsonOp_def {ι X : Type*} {m : ℕ} (f : ι → (Fin m → X) → X) :
    Set.multiStepHutchinsonOp f = fun K : Fin m → Set X ↦ ⋃ i : ι, f i '' Set.pi Set.univ K := rfl

/-- Evaluation formula for `Set.multiStepHutchinsonOp f K`. -/
@[simp, grind =]
lemma Set.multiStepHutchinsonOp_apply {ι X : Type*} {m : ℕ} (f : ι → (Fin m → X) → X)
    (K : Fin m → Set X) :
    Set.multiStepHutchinsonOp f K = ⋃ i : ι, f i '' Set.pi Set.univ K := rfl

/-- Membership characterization for `Set.multiStepHutchinsonOp f K`. -/
@[grind =]
lemma Set.mem_multiStepHutchinsonOp_iff {ι X : Type*} {m : ℕ} {f : ι → (Fin m → X) → X}
    {K : Fin m → Set X} {z : X} :
    z ∈ Set.multiStepHutchinsonOp f K ↔ ∃ i : ι, ∃ x : Fin m → X, (∀ r, x r ∈ K r) ∧ f i x = z := by
  simp

/-- Each component image $f_i(\prod_r K_r)$ is contained in `Set.multiStepHutchinsonOp f K`. -/
lemma Set.image_pi_subset_multiStepHutchinsonOp {ι X : Type*} {m : ℕ} (f : ι → (Fin m → X) → X)
    (K : Fin m → Set X) (i : ι) :
    f i '' Set.pi Set.univ K ⊆ Set.multiStepHutchinsonOp f K :=
  subset_iUnion (fun j ↦ f j '' Set.pi Set.univ K) i

/-- Monotonicity of `Set.multiStepHutchinsonOp f` under coordinatewise inclusion. -/
lemma Set.multiStepHutchinsonOp_mono {ι X : Type*} {m : ℕ} (f : ι → (Fin m → X) → X)
    {K L : Fin m → Set X} (hKL : ∀ r, K r ⊆ L r) :
    Set.multiStepHutchinsonOp f K ⊆ Set.multiStepHutchinsonOp f L :=
  iUnion_mono fun _ ↦ image_mono (Set.pi_mono fun r _ ↦ hKL r)

/-- Hausdorff distance bound for an indexed union of nonempty bounded sets: if $S_i, T_i \subseteq
X$ are nonempty and bounded with $d_{\mathrm{H}}(S_i, T_i) \le c$ ($c \ge 0$) for every $i : \iota$,
then $d_{\mathrm{H}}(\bigcup_i S_i, \bigcup_i T_i) \le c$. -/
theorem Metric.hausdorffDist_iUnion_le_of_le {ι X : Type*} [PseudoMetricSpace X]
    {S T : ι → Set X} (hS_ne : ∀ i, (S i).Nonempty)
    (hT_ne : ∀ i, (T i).Nonempty) (hS_bdd : ∀ i, Bornology.IsBounded (S i))
    (hT_bdd : ∀ i, Bornology.IsBounded (T i)) {c : ℝ} (hc : 0 ≤ c)
    (hle : ∀ i, Metric.hausdorffDist (S i) (T i) ≤ c) :
    Metric.hausdorffDist (⋃ i, S i) (⋃ i, T i) ≤ c := by
  have hed : ∀ i, Metric.hausdorffEDist (S i) (T i) ≤ ENNReal.ofReal c := fun i ↦ by
    have hfin : Metric.hausdorffEDist (S i) (T i) ≠ ⊤ :=
      Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
        (hS_ne i) (hT_ne i) (hS_bdd i) (hT_bdd i)
    rw [← ENNReal.ofReal_toReal hfin]
    exact ENNReal.ofReal_le_ofReal (hle i)
  have hu : Metric.hausdorffEDist (⋃ i, S i) (⋃ i, T i) ≤ ENNReal.ofReal c :=
    Metric.hausdorffEDist_iUnion_le.trans (iSup_le hed)
  simpa only [Metric.hausdorffDist, ENNReal.toReal_ofReal hc] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top hu

/-- **Set-Level Multi-Step Union Hausdorff Contraction**: for a nonempty finite family of
multi-step $\varphi_i$-contractions $f_i : (\mathrm{Fin}\,m \to X) \to X$ on a pseudometric space
$X$ and nonempty compact subsets $A_r, B_r \subseteq X$ with $d_{\mathrm{H}}(A_r, B_r) \le t$
($t \ge 0$), $d_{\mathrm{H}}(\mathcal{F}(A), \mathcal{F}(B)) \le
(\mathrm{supComparison}\,\varphi)(t)$. -/
theorem Metric.hausdorffDist_multiStepHutchinsonOp_le {ι X : Type*} [PseudoMetricSpace X]
    [Finite ι] [Nonempty ι] {m : ℕ} {φ : ι → ℝ → ℝ} {f : ι → (Fin m → X) → X}
    (hf : ∀ i, IsMultiStepPhiContraction (φ i) (f i))
    {A B : Fin m → Set X} (hA : ∀ r, IsCompact (A r)) (hB : ∀ r, IsCompact (B r))
    (hA_ne : ∀ r, (A r).Nonempty) (hB_ne : ∀ r, (B r).Nonempty)
    {t : ℝ} (ht : 0 ≤ t) (hdist : ∀ r, Metric.hausdorffDist (A r) (B r) ≤ t) :
    Metric.hausdorffDist (Set.multiStepHutchinsonOp f A) (Set.multiStepHutchinsonOp f B) ≤
      supComparison φ t := by
  have hS_ne : ∀ i, (f i '' Set.pi Set.univ A).Nonempty :=
    fun i ↦ (Set.univ_pi_nonempty_iff.mpr hA_ne).image (f i)
  have hT_ne : ∀ i, (f i '' Set.pi Set.univ B).Nonempty :=
    fun i ↦ (Set.univ_pi_nonempty_iff.mpr hB_ne).image (f i)
  have hS_bdd : ∀ i, Bornology.IsBounded (f i '' Set.pi Set.univ A) :=
    fun i ↦ ((isCompact_univ_pi hA).image (hf i).continuous).isBounded
  have hT_bdd : ∀ i, Bornology.IsBounded (f i '' Set.pi Set.univ B) :=
    fun i ↦ ((isCompact_univ_pi hB).image (hf i).continuous).isBounded
  have hΦ := IsComparisonFunction.supComparison fun i ↦ (hf i).isComparisonFunction
  refine Metric.hausdorffDist_iUnion_le_of_le hS_ne hT_ne hS_bdd hT_bdd (hΦ.apply_nonneg ht)
    fun i ↦ ?_
  exact ((hf i).hausdorffDist_image_pi_le hA hB hA_ne hB_ne ht hdist).trans
    (le_supComparison φ i t)

end DiameterAndSetHutchinsonOp

section NonemptyCompactsMultiStepAttractor

open Set Filter
open scoped Topology NNReal

namespace TopologicalSpace.NonemptyCompacts

/-- The multi-step Hutchinson union operator
$\mathcal{F} : (\mathrm{Fin}\,m \to \mathcal{K}(X)) \to \mathcal{K}(X)$ mapping a tuple of nonempty
compact subsets $(K_0, \dots, K_{m-1})$ to $\bigcup_{i \in \iota} f_i(K_0 \times \dots \times
K_{m-1}) \in \mathcal{K}(X)$ for a nonempty finite family of continuous $m$-ary operators. -/
def multiStepHutchinsonOp {ι X : Type*} [TopologicalSpace X] [Finite ι] [Nonempty ι] {m : ℕ}
    (f : ι → (Fin m → X) → X) (hf : ∀ i, Continuous (f i))
    (K : Fin m → NonemptyCompacts X) : NonemptyCompacts X where
  carrier := Set.multiStepHutchinsonOp f (fun r ↦ (K r : Set X))
  isCompact' := isCompact_iUnion fun i ↦
    (isCompact_univ_pi fun r ↦ (K r).isCompact).image (hf i)
  nonempty' :=
    let ⟨i₀⟩ := ‹Nonempty ι›
    ((Set.univ_pi_nonempty_iff.mpr fun r ↦ (K r).nonempty).image (f i₀)).mono
      (Set.image_pi_subset_multiStepHutchinsonOp f (fun r ↦ (K r : Set X)) i₀)

/-- Underlying carrier set of `multiStepHutchinsonOp f hf K`. -/
lemma multiStepHutchinsonOp_def {ι X : Type*} [TopologicalSpace X] [Finite ι] [Nonempty ι] {m : ℕ}
    (f : ι → (Fin m → X) → X) (hf : ∀ i, Continuous (f i))
    (K : Fin m → NonemptyCompacts X) :
    (multiStepHutchinsonOp f hf K : Set X) =
      Set.multiStepHutchinsonOp f (fun r ↦ (K r : Set X)) := rfl

/-- Explicit union formula for the underlying set of `multiStepHutchinsonOp f hf K`. -/
@[simp, norm_cast, grind =]
lemma coe_multiStepHutchinsonOp {ι X : Type*} [TopologicalSpace X] [Finite ι] [Nonempty ι] {m : ℕ}
    (f : ι → (Fin m → X) → X) (hf : ∀ i, Continuous (f i))
    (K : Fin m → NonemptyCompacts X) :
    (multiStepHutchinsonOp f hf K : Set X) =
      ⋃ i : ι, f i '' Set.pi Set.univ (fun r ↦ (K r : Set X)) := rfl

/-- Membership characterization for `multiStepHutchinsonOp f hf K`. -/
@[simp, grind =]
lemma mem_multiStepHutchinsonOp_iff {ι X : Type*} [TopologicalSpace X] [Finite ι] [Nonempty ι]
    {m : ℕ} {f : ι → (Fin m → X) → X} {hf : ∀ i, Continuous (f i)}
    {K : Fin m → NonemptyCompacts X} {z : X} :
    z ∈ multiStepHutchinsonOp f hf K ↔
      ∃ i : ι, ∃ x : Fin m → X, (∀ r, x r ∈ K r) ∧ f i x = z := by
  simp [← SetLike.mem_coe]

/-- Over a `Fintype` index set, `multiStepHutchinsonOp f hf K` equals the finite supremum in
`NonemptyCompacts X` of the individual component images. -/
lemma multiStepHutchinsonOp_eq_sup' {ι X : Type*} [TopologicalSpace X] [Fintype ι] [Nonempty ι]
    {m : ℕ} (f : ι → (Fin m → X) → X) (hf : ∀ i, Continuous (f i))
    (K : Fin m → NonemptyCompacts X) :
    multiStepHutchinsonOp f hf K =
      Finset.univ.sup' Finset.univ_nonempty fun i ↦
        ⟨⟨f i '' Set.pi Set.univ (fun r ↦ (K r : Set X)),
          (isCompact_univ_pi fun r ↦ (K r).isCompact).image (hf i)⟩,
          (Set.univ_pi_nonempty_iff.mpr fun r ↦ (K r).nonempty).image (f i)⟩ := by
  have hmem : ∀ (s : Finset ι) (hs : s.Nonempty) (g : ι → NonemptyCompacts X) (z : X),
      z ∈ s.sup' hs g ↔ ∃ i ∈ s, z ∈ g i := by
    classical
    intro s hs g z
    induction hs using Finset.Nonempty.cons_induction with
    | singleton a => simp
    | cons a t hat ht ih =>
      rw [Finset.sup'_cons ht, ← SetLike.mem_coe, NonemptyCompacts.coe_sup]
      simp [SetLike.mem_coe, ih]
  refine NonemptyCompacts.ext (Set.ext fun z ↦ ?_)
  rw [SetLike.mem_coe, SetLike.mem_coe, mem_multiStepHutchinsonOp_iff, hmem]
  simp [← SetLike.mem_coe]

/-- Monotonicity of `multiStepHutchinsonOp f hf` with respect to coordinatewise inclusion. -/
lemma multiStepHutchinsonOp_mono {ι X : Type*} [TopologicalSpace X] [Finite ι] [Nonempty ι] {m : ℕ}
    (f : ι → (Fin m → X) → X) (hf : ∀ i, Continuous (f i))
    {K L : Fin m → NonemptyCompacts X} (hKL : ∀ r, K r ≤ L r) :
    multiStepHutchinsonOp f hf K ≤ multiStepHutchinsonOp f hf L :=
  Set.multiStepHutchinsonOp_mono f hKL

/-- If each $K_r \le S$ and every $f_i$ maps $S^m$ into $S$, then
`multiStepHutchinsonOp f hf K ≤ S`. -/
lemma multiStepHutchinsonOp_le_of_mapsTo {ι X : Type*} [TopologicalSpace X] [Finite ι] [Nonempty ι]
    {m : ℕ} (f : ι → (Fin m → X) → X) (hf : ∀ i, Continuous (f i))
    {K : Fin m → NonemptyCompacts X} {S : NonemptyCompacts X} (hK : ∀ r, K r ≤ S)
    (hmaps : ∀ i, MapsTo (f i) (Set.pi Set.univ fun _ : Fin m ↦ (S : Set X)) (S : Set X)) :
    multiStepHutchinsonOp f hf K ≤ S := by
  refine (multiStepHutchinsonOp_mono f hf hK).trans ?_
  exact iUnion_subset fun i ↦ (hmaps i).image_subset

/-- **Hyperspace Multi-Step $\varphi$-Contraction Theorem**: if $(f_i)_{i \in \iota}$ is a nonempty
finite family of multi-step $\varphi_i$-contractions on a metric space $X$, then
`TopologicalSpace.NonemptyCompacts.multiStepHutchinsonOp` is a multi-step $\Phi$-contraction on
`TopologicalSpace.NonemptyCompacts` over $X$ with $\Phi = \mathrm{supComparison}\,\varphi$. -/
theorem isMultiStepPhiContraction_multiStepHutchinsonOp {ι X : Type*} [MetricSpace X]
    [Finite ι] [Nonempty ι] {m : ℕ} {φ : ι → ℝ → ℝ} {f : ι → (Fin m → X) → X}
    (hf : ∀ i, IsMultiStepPhiContraction (φ i) (f i)) :
    IsMultiStepPhiContraction (supComparison φ)
      (multiStepHutchinsonOp f (fun i ↦ (hf i).continuous)) := by
  refine isMultiStepPhiContraction_iff.mpr
    ⟨IsComparisonFunction.supComparison (fun i ↦ (hf i).isComparisonFunction), fun K L ↦ ?_⟩
  rw [NonemptyCompacts.dist_eq]
  exact Metric.hausdorffDist_multiStepHutchinsonOp_le hf
    (fun r ↦ (K r).isCompact) (fun r ↦ (L r).isCompact)
    (fun r ↦ (K r).nonempty) (fun r ↦ (L r).nonempty)
    dist_nonneg (fun r ↦ by rw [← NonemptyCompacts.dist_eq]; exact dist_le_pi_dist K L r)

/-- If $(f_i)_{i \in \iota}$ is a nonempty finite family of generalized Matkowski contractions of
order $m$ on a metric space $X$, then `TopologicalSpace.NonemptyCompacts.multiStepHutchinsonOp` is
a generalized Matkowski contraction of order $m$ on `TopologicalSpace.NonemptyCompacts` over $X$.
-/
theorem isGenMatkowskiContraction_multiStepHutchinsonOp {ι X : Type*} [MetricSpace X]
    [Finite ι] [Nonempty ι] {m : ℕ} {f : ι → (Fin m → X) → X}
    (hf : ∀ i, IsGenMatkowskiContraction (f i)) :
    IsGenMatkowskiContraction (multiStepHutchinsonOp f (fun i ↦ (hf i).continuous)) :=
  let hφ : ∀ i, IsMultiStepPhiContraction (isGenMatkowskiContraction_iff.mp (hf i)).choose (f i) :=
    fun i ↦ (isGenMatkowskiContraction_iff.mp (hf i)).choose_spec
  (isMultiStepPhiContraction_multiStepHutchinsonOp hφ).isGenMatkowskiContraction

/-- **Generalized Hutchinson–Barnsley Fixed-Point Theorem** (Mihail–Miculescu / Strobin–Swaczyna):
for any nonempty finite family of generalized Matkowski contractions of order $m$ on a nonempty
complete metric space $X$, `TopologicalSpace.NonemptyCompacts.multiStepHutchinsonOp` admits a
unique Prešić fixed point $A_{\mathcal{F}} \in \mathcal{K}(X)$ satisfying
$\mathcal{F}(A_{\mathcal{F}}, \dots, A_{\mathcal{F}}) = A_{\mathcal{F}}$. -/
theorem existsUnique_fixedPoint_multiStepHutchinsonOp {ι X : Type*} [MetricSpace X]
    [CompleteSpace X] [Nonempty X] [Finite ι] [Nonempty ι] {m : ℕ}
    {f : ι → (Fin m → X) → X} (hf : ∀ i, IsGenMatkowskiContraction (f i)) :
    ∃! A : NonemptyCompacts X,
      IsPresicFixedPoint (multiStepHutchinsonOp f (fun i ↦ (hf i).continuous)) A :=
  (isGenMatkowskiContraction_multiStepHutchinsonOp hf).existsUnique_isPresicFixedPoint

/-- Distinguished nonempty compact attractor $A_{\mathcal{F}} \in \mathcal{K}(X)$ of a nonempty
finite family of generalized Matkowski contractions on a nonempty complete metric space. -/
noncomputable def multiStepAttractor {ι X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X]
    [Finite ι] [Nonempty ι] {m : ℕ} {f : ι → (Fin m → X) → X}
    (hf : ∀ i, IsGenMatkowskiContraction (f i)) : NonemptyCompacts X :=
  (existsUnique_fixedPoint_multiStepHutchinsonOp hf).choose

/-- Unfolding identity for `multiStepAttractor hf`. -/
lemma multiStepAttractor_def {ι X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X]
    [Finite ι] [Nonempty ι] {m : ℕ} {f : ι → (Fin m → X) → X}
    (hf : ∀ i, IsGenMatkowskiContraction (f i)) :
    multiStepAttractor hf = (existsUnique_fixedPoint_multiStepHutchinsonOp hf).choose := rfl

/-- `TopologicalSpace.NonemptyCompacts.multiStepAttractor` is a Prešić fixed point of
`TopologicalSpace.NonemptyCompacts.multiStepHutchinsonOp`. -/
theorem isPresicFixedPoint_multiStepAttractor {ι X : Type*} [MetricSpace X] [CompleteSpace X]
    [Nonempty X] [Finite ι] [Nonempty ι] {m : ℕ} {f : ι → (Fin m → X) → X}
    (hf : ∀ i, IsGenMatkowskiContraction (f i)) :
    IsPresicFixedPoint (multiStepHutchinsonOp f (fun i ↦ (hf i).continuous))
      (multiStepAttractor hf) :=
  (existsUnique_fixedPoint_multiStepHutchinsonOp hf).choose_spec.1

/-- Self-similarity equation for `multiStepAttractor hf` in `NonemptyCompacts X`. -/
@[simp, grind =]
lemma multiStepHutchinsonOp_const_multiStepAttractor {ι X : Type*} [MetricSpace X] [CompleteSpace X]
    [Nonempty X] [Finite ι] [Nonempty ι] {m : ℕ} {f : ι → (Fin m → X) → X}
    (hf : ∀ i, IsGenMatkowskiContraction (f i)) :
    multiStepHutchinsonOp f (fun i ↦ (hf i).continuous) (fun _ ↦ multiStepAttractor hf) =
      multiStepAttractor hf :=
  isPresicFixedPoint_iff.mp (isPresicFixedPoint_multiStepAttractor hf)

/-- Set-level self-similarity of `TopologicalSpace.NonemptyCompacts.multiStepAttractor`:
$\bigcup_{i \in \iota} f_i(A_{\mathcal{F}} \times \dots \times A_{\mathcal{F}}) = A_{\mathcal{F}}$.
-/
@[simp]
theorem iUnion_image_pi_multiStepAttractor {ι X : Type*} [MetricSpace X] [CompleteSpace X]
    [Nonempty X] [Finite ι] [Nonempty ι] {m : ℕ} {f : ι → (Fin m → X) → X}
    (hf : ∀ i, IsGenMatkowskiContraction (f i)) :
    (⋃ i : ι, f i '' Set.pi Set.univ (fun _ : Fin m ↦ (multiStepAttractor hf : Set X))) =
      (multiStepAttractor hf : Set X) :=
  congrArg SetLike.coe (multiStepHutchinsonOp_const_multiStepAttractor hf)

/-- Uniqueness characterization of `TopologicalSpace.NonemptyCompacts.multiStepAttractor`. -/
theorem eq_multiStepAttractor_of_isPresicFixedPoint {ι X : Type*} [MetricSpace X] [CompleteSpace X]
    [Nonempty X] [Finite ι] [Nonempty ι] {m : ℕ} {f : ι → (Fin m → X) → X}
    (hf : ∀ i, IsGenMatkowskiContraction (f i)) {A : NonemptyCompacts X}
    (hA : IsPresicFixedPoint (multiStepHutchinsonOp f (fun i ↦ (hf i).continuous)) A) :
    A = multiStepAttractor hf :=
  (existsUnique_fixedPoint_multiStepHutchinsonOp hf).choose_spec.2 A hA

/-- Diagonal iteration convergence on `TopologicalSpace.NonemptyCompacts`: for every
$K_0 \in \mathcal{K}(X)$, the diagonal iterates $\tilde{\mathcal{F}}^{[k]}(K_0)$ converge in
Hausdorff distance to `TopologicalSpace.NonemptyCompacts.multiStepAttractor`. -/
theorem tendsto_iterate_presicDiag_multiStepHutchinsonOp {ι X : Type*} [MetricSpace X]
    [CompleteSpace X] [Nonempty X] [Finite ι] [Nonempty ι] {m : ℕ} {f : ι → (Fin m → X) → X}
    (hf : ∀ i, IsGenMatkowskiContraction (f i)) (K₀ : NonemptyCompacts X) :
    Tendsto
      (fun k ↦ (presicDiag (multiStepHutchinsonOp f (fun i ↦ (hf i).continuous)))^[k] K₀)
      atTop (𝓝 (multiStepAttractor hf)) := by
  obtain ⟨Φ, hΦ⟩ :=
    isGenMatkowskiContraction_iff.mp (isGenMatkowskiContraction_multiStepHutchinsonOp hf)
  rw [hΦ.eq_fixedPoint_of_isPresicFixedPoint (isPresicFixedPoint_multiStepAttractor hf)]
  exact hΦ.tendsto_iterate_presicDiag K₀

/-- **Multi-Step Hyperspace Convergence**: for $m \ge 1$ and every initial $m$-tuple
$K : \mathrm{Fin}\,m \to \mathcal{K}(X)$, the $m$-step sequence
$K_{k+m} = \mathcal{F}(K_k, \dots, K_{k+m-1})$ (`presicSeq`) converges in Hausdorff distance to
`TopologicalSpace.NonemptyCompacts.multiStepAttractor`. -/
theorem tendsto_presicSeq_multiStepHutchinsonOp {ι X : Type*} [MetricSpace X] [CompleteSpace X]
    [Nonempty X] [Finite ι] [Nonempty ι] {m : ℕ} [NeZero m] {f : ι → (Fin m → X) → X}
    (hf : ∀ i, IsGenMatkowskiContraction (f i)) (K : Fin m → NonemptyCompacts X) :
    Tendsto (presicSeq (multiStepHutchinsonOp f (fun i ↦ (hf i).continuous)) K)
      atTop (𝓝 (multiStepAttractor hf)) :=
  (isGenMatkowskiContraction_multiStepHutchinsonOp hf).tendsto_presicSeq
    (isPresicFixedPoint_multiStepAttractor hf) K

/-- Subset invariance along `presicSeq` on `TopologicalSpace.NonemptyCompacts`: if every initial
compact set $K_r \subseteq A_{\mathcal{F}}$ ($r < m$), then every $m$-step iterate satisfies
$K_n \subseteq A_{\mathcal{F}}$. -/
theorem presicSeq_le_multiStepAttractor {ι X : Type*} [MetricSpace X]
    [CompleteSpace X] [Nonempty X] [Finite ι] [Nonempty ι] {m : ℕ} [NeZero m]
    {f : ι → (Fin m → X) → X} (hf : ∀ i, IsGenMatkowskiContraction (f i))
    {K : Fin m → NonemptyCompacts X} (hK : ∀ r, K r ≤ multiStepAttractor hf) (n : ℕ) :
    presicSeq (multiStepHutchinsonOp f (fun i ↦ (hf i).continuous)) K n ≤
      multiStepAttractor hf := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hlt : n < m
    · rw [presicSeq_of_lt _ K hlt]
      exact hK ⟨n, hlt⟩
    · let k : ℕ := n - m
      have hk_eq : k + m = n := by omega
      rw [← hk_eq, presicSeq_add_right]
      refine (multiStepHutchinsonOp_mono f (fun i ↦ (hf i).continuous) fun r ↦ ?_).trans
        (multiStepHutchinsonOp_const_multiStepAttractor hf).le
      exact ih (k + r.val) (by have := r.isLt; omega)

/-- Quantitative generalized Banach convergence rate on `TopologicalSpace.NonemptyCompacts`: if
every $f_i$ is $q$-Lipschitz with $q < 1$ on $\mathrm{Fin}\,m \to X$ ($m \ge 1$), then for every
initial tuple $K : \mathrm{Fin}\,m \to \mathcal{K}(X)$ and $n \in \mathbb{N}$,
$d_{\mathrm{H}}(K_n, A_{\mathcal{F}}) \le q^{\lfloor n / m \rfloor} M(K, A_{\mathcal{F}})$. -/
theorem dist_presicSeq_le_of_lipschitzWith {ι X : Type*} [MetricSpace X]
    [CompleteSpace X] [Nonempty X] [Finite ι] [Nonempty ι] {m : ℕ} [NeZero m]
    {q : ℝ≥0} {f : ι → (Fin m → X) → X} (hf : ∀ i, LipschitzWith q (f i)) (hq : q < 1)
    (K : Fin m → NonemptyCompacts X) (n : ℕ) :
    dist (presicSeq (multiStepHutchinsonOp f (fun i ↦ (hf i).continuous)) K n)
      (multiStepAttractor fun i ↦ (hf i).isGenMatkowskiContraction hq) ≤
        (q : ℝ) ^ (n / m) *
          multiStepInitDist K (multiStepAttractor fun i ↦ (hf i).isGenMatkowskiContraction hq) := by
  have hOp : IsMultiStepPhiContraction (fun t ↦ (q : ℝ) * t)
      (multiStepHutchinsonOp f (fun i ↦ (hf i).continuous)) := by
    have hsup := isMultiStepPhiContraction_multiStepHutchinsonOp
      (φ := fun _ : ι ↦ fun t ↦ (q : ℝ) * t) fun i ↦ (hf i).isMultiStepPhiContraction hq
    have heq : supComparison (fun _ : ι ↦ fun t ↦ (q : ℝ) * t) = fun t ↦ (q : ℝ) * t :=
      funext fun t ↦ supComparison_const _ t
    rwa [heq] at hsup
  have hA_eq :
      multiStepAttractor (fun i ↦ (hf i).isGenMatkowskiContraction hq) = hOp.fixedPoint :=
    hOp.eq_fixedPoint_of_isPresicFixedPoint
      (isPresicFixedPoint_multiStepAttractor fun i ↦ (hf i).isGenMatkowskiContraction hq)
  rw [hA_eq]
  simpa only [const_mul_iterate] using hOp.dist_presicSeq_fixedPoint_le K n

/-- Nonlinear two-step hyperspace witness on `TopologicalSpace.NonemptyCompacts` over $\mathbb{R}$:
the Hutchinson union operator induced by `absDivMultiStepMap` is a multi-step
`ratComparison`-contraction on $\mathcal{K}(\mathbb{R})$. -/
theorem isMultiStepPhiContraction_absDivMultiStepMap :
    IsMultiStepPhiContraction ratComparison
      (multiStepHutchinsonOp (fun _ : Fin 1 ↦ absDivMultiStepMap)
        (fun _ ↦ _root_.isMultiStepPhiContraction_absDivMultiStepMap.continuous)) := by
  have hsup := isMultiStepPhiContraction_multiStepHutchinsonOp
    (φ := fun _ : Fin 1 ↦ ratComparison)
    (fun _ ↦ _root_.isMultiStepPhiContraction_absDivMultiStepMap)
  have heq : supComparison (fun _ : Fin 1 ↦ ratComparison) = ratComparison :=
    funext fun t ↦ supComparison_const ratComparison t
  rwa [heq] at hsup

end TopologicalSpace.NonemptyCompacts

end NonemptyCompactsMultiStepAttractor
