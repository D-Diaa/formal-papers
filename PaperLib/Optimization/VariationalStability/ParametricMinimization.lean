module

public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Parametric Minimization Stability under Uniform Convergence

This module develops parametric minimization stability (Berge / Bank–Guddat–Klatte–Kummer–Tammer
stability) on pseudometric and metric spaces, structured cleanly into quantitative $(\varepsilon,
\delta)$ perturbation estimates and general filter convergence under uniform convergence on a
compact containment set `K ⊆ U`:

- **One-sided excess distance, minimizer sets, and minimum values** (`oneSidedDist`, `argminSet`,
  `minVal`): directed real excess $e(A, B) = \sup_{x \in A} \mathrm{dist}(x, B)$, exact
  global minimizer set $\mathrm{argmin}_U(f) = \{u \in U \mid \forall v \in U,\ f(u) \le f(v)\}$,
  and optimal value $v^*(U, f) = \inf_{u \in U} f(u)$, together with Hausdorff-distance
  identities (`hausdorffDist_eq_max_oneSidedDist`, `hausdorffDist_singleton_eq_oneSidedDist`),
  closedness and level-set characterization of minimizers (`isClosed_argminSet`,
  `argminSet_eq_setOf_eq_sInf`), and subset invariance when $\mathrm{argmin}_U(f) \subseteq K
  \subseteq U$ (`minVal_eq_minVal_subset`, `argminSet_eq_argminSet_subset`).
- **Quantitative $(\varepsilon, \delta)$ perturbation stability**: uniform optimal-value bound
  (`abs_minVal_sub_le_of_forall_abs_sub_le`), pointwise distance-to-minimizers stability
  (`exists_pos_forall_infDist_argminSet_lt`), one-sided excess stability
  (`exists_pos_oneSidedDist_argminSet_le`), and unique-minimizer Hausdorff stability
  (`exists_pos_hausdorffDist_argminSet_singleton_le`). These quantitative estimates directly
  support both almost-sure and in-probability stochastic convergence arguments.
- **Filter stability under uniform convergence**: for any filter `l : Filter ι` and family
  `fSeq : ι → α → ℝ` converging uniformly to `f` on `K`, convergence of minimum values
  (`tendsto_minVal_of_tendstoUniformlyOn`), vanishing one-sided excess distance
  (`tendsto_oneSidedDist_argminSet_of_tendstoUniformlyOn`), and under uniqueness
  `argminSet U f = {u₀}` both Hausdorff convergence
  (`tendsto_hausdorffDist_argminSet_of_tendstoUniformlyOn_unique`) and convergence of minimizer
  selections (`tendsto_of_mem_argminSet_of_tendstoUniformlyOn_unique`).

## Main declarations

- `VariationalAnalysis.oneSidedDist`, `VariationalAnalysis.oneSidedDist_def`,
  `VariationalAnalysis.oneSidedDist_empty_left`, `VariationalAnalysis.oneSidedDist_nonneg`,
  `VariationalAnalysis.oneSidedDist_le_of_forall_infDist_le`,
  `VariationalAnalysis.infDist_le_oneSidedDist`,
  `VariationalAnalysis.hausdorffDist_eq_max_oneSidedDist`,
  `VariationalAnalysis.hausdorffDist_singleton_eq_oneSidedDist`.
- `VariationalAnalysis.argminSet`, `VariationalAnalysis.argminSet_def`,
  `VariationalAnalysis.mem_argminSet_iff`, `VariationalAnalysis.argminSet_subset`,
  `VariationalAnalysis.argminSet_eq_setOf_eq_sInf`, `VariationalAnalysis.isClosed_argminSet`.
- `VariationalAnalysis.minVal`, `VariationalAnalysis.minVal_def`,
  `VariationalAnalysis.minVal_eq_of_mem_argminSet`, `VariationalAnalysis.minVal_le_of_mem`,
  `VariationalAnalysis.minVal_eq_minVal_subset`,
  `VariationalAnalysis.argminSet_eq_argminSet_subset`.
- `VariationalAnalysis.abs_minVal_sub_le_of_forall_abs_sub_le`,
  `VariationalAnalysis.exists_pos_forall_infDist_argminSet_lt`,
  `VariationalAnalysis.exists_pos_oneSidedDist_argminSet_le`,
  `VariationalAnalysis.exists_pos_hausdorffDist_argminSet_singleton_le`.
- `VariationalAnalysis.tendsto_minVal_of_tendstoUniformlyOn`,
  `VariationalAnalysis.tendsto_oneSidedDist_argminSet_of_tendstoUniformlyOn`,
  `VariationalAnalysis.tendsto_hausdorffDist_argminSet_of_tendstoUniformlyOn_unique`,
  `VariationalAnalysis.tendsto_of_mem_argminSet_of_tendstoUniformlyOn_unique`.
-/

public section

open Filter Set
open scoped Topology

namespace VariationalAnalysis

/-! ### One-Sided Excess Distance -/

section OneSidedDist

variable {α : Type*} [PseudoMetricSpace α]

/-- One-sided excess distance $e(A, B) = \sup_{x \in A} \mathrm{dist}(x, B)$ from `A` to `B`
in a pseudometric space. -/
@[expose] noncomputable def oneSidedDist (A B : Set α) : ℝ :=
  sSup ((fun x ↦ Metric.infDist x B) '' A)

/-- Definitional equality for `oneSidedDist`. -/
theorem oneSidedDist_def (A B : Set α) :
    oneSidedDist A B = sSup ((fun x ↦ Metric.infDist x B) '' A) := rfl

/-- The one-sided excess distance from the empty set to any set is `0`. -/
@[simp, grind =]
theorem oneSidedDist_empty_left (B : Set α) : oneSidedDist (∅ : Set α) B = 0 := by
  simp [oneSidedDist_def]

/-- The one-sided excess distance from any set to the empty set is `0` (matching the real-valued
totalization `Metric.infDist x ∅ = 0`). -/
@[simp, grind =]
theorem oneSidedDist_empty_right (A : Set α) : oneSidedDist A (∅ : Set α) = 0 := by
  rw [oneSidedDist_def]
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp
  · have himg : (fun x ↦ Metric.infDist x (∅ : Set α)) '' A = {0} := by
      ext r
      simp only [mem_image, Metric.infDist_empty, mem_singleton_iff]
      exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun hr ↦ let ⟨x, hx⟩ := hA; ⟨x, hx, hr.symm⟩⟩
    rw [himg, csSup_singleton]

/-- The one-sided excess distance from a singleton `{x}` to `B` equals `Metric.infDist x B`. -/
@[simp, grind =]
theorem oneSidedDist_singleton_left (x : α) (B : Set α) :
    oneSidedDist {x} B = Metric.infDist x B := by
  simp [oneSidedDist_def]

/-- The one-sided excess distance from any set to itself vanishes. -/
@[simp, grind =]
theorem oneSidedDist_self (A : Set α) : oneSidedDist A A = 0 := by
  rw [oneSidedDist_def]
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp
  · have himg : (fun x ↦ Metric.infDist x A) '' A = {0} := by
      ext r
      simp only [mem_image, mem_singleton_iff]
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact Metric.infDist_zero_of_mem hx
      · rintro rfl
        obtain ⟨x, hx⟩ := hA
        exact ⟨x, hx, Metric.infDist_zero_of_mem hx⟩
    rw [himg, csSup_singleton]

/-- The one-sided excess distance is always nonnegative. -/
theorem oneSidedDist_nonneg (A B : Set α) : 0 ≤ oneSidedDist A B := by
  rw [oneSidedDist_def]
  exact Real.sSup_nonneg (by rintro _ ⟨x, _, rfl⟩; exact Metric.infDist_nonneg)

/-- If `0 ≤ r` and every `x ∈ A` satisfies `Metric.infDist x B ≤ r`, then
`oneSidedDist A B ≤ r`. -/
theorem oneSidedDist_le_of_forall_infDist_le {A B : Set α} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ x ∈ A, Metric.infDist x B ≤ r) : oneSidedDist A B ≤ r := by
  rw [oneSidedDist_def]
  exact Real.sSup_le (by rintro _ ⟨x, hx, rfl⟩; exact h x hx) hr

private lemma bddAbove_infDist_image {A : Set α} (hA : Bornology.IsBounded A) (B : Set α) :
    BddAbove ((fun x ↦ Metric.infDist x B) '' A) := by
  rcases B.eq_empty_or_nonempty with rfl | ⟨y, hy⟩
  · refine ⟨0, ?_⟩
    rintro _ ⟨x, _, rfl⟩
    simp
  · obtain ⟨r, hr⟩ := hA.subset_closedBall y
    refine ⟨r, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact (Metric.infDist_le_dist_of_mem hy).trans (hr hx)

/-- If `A` is bounded and `x ∈ A`, then `Metric.infDist x B ≤ oneSidedDist A B`. -/
theorem infDist_le_oneSidedDist {A B : Set α} (hA : Bornology.IsBounded A) {x : α} (hx : x ∈ A) :
    Metric.infDist x B ≤ oneSidedDist A B := by
  rw [oneSidedDist_def]
  exact le_csSup (bddAbove_infDist_image hA B) ⟨x, hx, rfl⟩

/-- For nonempty bounded subsets `A` and `B` of a pseudometric space, `Metric.hausdorffDist A B`
equals `max (oneSidedDist A B) (oneSidedDist B A)`. -/
theorem hausdorffDist_eq_max_oneSidedDist {A B : Set α} (hA : A.Nonempty) (hB : B.Nonempty)
    (hAb : Bornology.IsBounded A) (hBb : Bornology.IsBounded B) :
    Metric.hausdorffDist A B = max (oneSidedDist A B) (oneSidedDist B A) := by
  refine le_antisymm ?_ ?_
  · refine Metric.hausdorffDist_le_of_infDist
      ((oneSidedDist_nonneg A B).trans (le_max_left _ _)) ?_ ?_
    · exact fun x hx ↦ (infDist_le_oneSidedDist hAb hx).trans (le_max_left _ _)
    · exact fun y hy ↦ (infDist_le_oneSidedDist hBb hy).trans (le_max_right _ _)
  · have hfinAB : Metric.hausdorffEDist A B ≠ ⊤ :=
      Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded hA hB hAb hBb
    have hfinBA : Metric.hausdorffEDist B A ≠ ⊤ := by
      rwa [Metric.hausdorffEDist_comm]
    refine max_le ?_ ?_
    · exact oneSidedDist_le_of_forall_infDist_le Metric.hausdorffDist_nonneg
        (fun x hx ↦ Metric.infDist_le_hausdorffDist_of_mem hx hfinAB)
    · refine oneSidedDist_le_of_forall_infDist_le Metric.hausdorffDist_nonneg fun y hy ↦ ?_
      rw [Metric.hausdorffDist_comm]
      exact Metric.infDist_le_hausdorffDist_of_mem hy hfinBA

/-- For any nonempty bounded subset `A` of a pseudometric space and any point `u₀`, the Hausdorff
distance `Metric.hausdorffDist A {u₀}` coincides with the one-sided excess
`oneSidedDist A {u₀}`. -/
theorem hausdorffDist_singleton_eq_oneSidedDist {A : Set α} {u₀ : α} (hA : A.Nonempty)
    (hAb : Bornology.IsBounded A) :
    Metric.hausdorffDist A {u₀} = oneSidedDist A {u₀} := by
  rw [hausdorffDist_eq_max_oneSidedDist hA (singleton_nonempty u₀) hAb
    Bornology.isBounded_singleton]
  refine max_eq_left ?_
  rw [oneSidedDist_singleton_left]
  obtain ⟨x, hx⟩ := hA
  calc
    Metric.infDist u₀ A ≤ dist u₀ x := Metric.infDist_le_dist_of_mem hx
    _ = dist x u₀ := dist_comm u₀ x
    _ = Metric.infDist x {u₀} := (Metric.infDist_singleton).symm
    _ ≤ oneSidedDist A {u₀} := infDist_le_oneSidedDist hAb hx

end OneSidedDist

/-! ### Minimizer Sets and Minimum Values -/

section ArgminAndMinVal

variable {α : Type*}

/-- Set of global minimizers of `f : α → ℝ` over a feasible subset `U : Set α`. -/
@[expose] def argminSet (U : Set α) (f : α → ℝ) : Set α :=
  {u ∈ U | ∀ v ∈ U, f u ≤ f v}

/-- Definitional equality for `argminSet`. -/
theorem argminSet_def (U : Set α) (f : α → ℝ) :
    argminSet U f = {u ∈ U | ∀ v ∈ U, f u ≤ f v} := rfl

/-- Membership characterization for `argminSet`. -/
@[grind =]
theorem mem_argminSet_iff {U : Set α} {f : α → ℝ} {u : α} :
    u ∈ argminSet U f ↔ u ∈ U ∧ ∀ v ∈ U, f u ≤ f v := Iff.rfl

/-- The minimizer set over the empty feasible set is empty. -/
@[simp, grind =]
theorem argminSet_empty (f : α → ℝ) : argminSet (∅ : Set α) f = ∅ := by
  ext u
  simp [mem_argminSet_iff]

/-- Every minimizer of `f` over `U` belongs to `U`. -/
theorem argminSet_subset (U : Set α) (f : α → ℝ) : argminSet U f ⊆ U :=
  fun _ hu ↦ hu.1

/-- Optimal (infimal) value `sInf (f '' U)` of `f : α → ℝ` over `U : Set α`. -/
@[expose] noncomputable def minVal (U : Set α) (f : α → ℝ) : ℝ :=
  sInf (f '' U)

/-- Definitional equality for `minVal`. -/
theorem minVal_def (U : Set α) (f : α → ℝ) : minVal U f = sInf (f '' U) := rfl

/-- If `u` minimizes `f` on `U`, then `minVal U f = f u`. -/
theorem minVal_eq_of_mem_argminSet {U : Set α} {f : α → ℝ} {u : α} (hu : u ∈ argminSet U f) :
    minVal U f = f u := by
  rw [minVal_def]
  refine le_antisymm ?_ ?_
  · refine csInf_le ?_ ⟨u, hu.1, rfl⟩
    refine ⟨f u, ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    exact hu.2 v hv
  · refine le_csInf ⟨f u, ⟨u, hu.1, rfl⟩⟩ ?_
    rintro _ ⟨v, hv, rfl⟩
    exact hu.2 v hv

/-- If `f` attains its minimum on `U`, then `minVal U f ≤ f u` for every `u ∈ U`. -/
theorem minVal_le_of_mem {U : Set α} {f : α → ℝ} (hne : (argminSet U f).Nonempty) {u : α}
    (hu : u ∈ U) : minVal U f ≤ f u := by
  obtain ⟨u₀, hu₀⟩ := hne
  rw [minVal_eq_of_mem_argminSet hu₀]
  exact hu₀.2 u hu

/-- Whenever `argminSet U f` is nonempty, it equals the level set `{u ∈ U | f u = sInf (f '' U)}`.
-/
theorem argminSet_eq_setOf_eq_sInf {U : Set α} {f : α → ℝ} (hne : (argminSet U f).Nonempty) :
    argminSet U f = {u ∈ U | f u = sInf (f '' U)} := by
  ext u
  constructor
  · intro hu
    exact ⟨hu.1, (minVal_eq_of_mem_argminSet hu).symm⟩
  · rintro ⟨huU, hfu⟩
    refine ⟨huU, fun v hv ↦ ?_⟩
    rw [hfu, ← minVal_def]
    exact minVal_le_of_mem hne hv

/-- If `argminSet U f` is nonempty and contained in `K ⊆ U`, then restricting the feasible set
from `U` to `K` leaves `minVal` unchanged. -/
theorem minVal_eq_minVal_subset {U K : Set α} {f : α → ℝ} (hne : (argminSet U f).Nonempty)
    (hsub : argminSet U f ⊆ K) (hKU : K ⊆ U) : minVal U f = minVal K f := by
  obtain ⟨u₀, hu₀⟩ := hne
  have hu₀K : u₀ ∈ argminSet K f := ⟨hsub hu₀, fun v hv ↦ hu₀.2 v (hKU hv)⟩
  rw [minVal_eq_of_mem_argminSet hu₀, minVal_eq_of_mem_argminSet hu₀K]

/-- If `argminSet U f` is nonempty and contained in `K ⊆ U`, then restricting the feasible set
from `U` to `K` leaves `argminSet` unchanged. -/
theorem argminSet_eq_argminSet_subset {U K : Set α} {f : α → ℝ} (hne : (argminSet U f).Nonempty)
    (hsub : argminSet U f ⊆ K) (hKU : K ⊆ U) : argminSet U f = argminSet K f := by
  ext u
  constructor
  · intro hu
    exact ⟨hsub hu, fun v hv ↦ hu.2 v (hKU hv)⟩
  · intro hu
    obtain ⟨u₀, hu₀⟩ := hne
    refine ⟨hKU hu.1, fun v hv ↦ ?_⟩
    exact (hu.2 u₀ (hsub hu₀)).trans (hu₀.2 v hv)

/-- If `U` is closed in a topological space and `f` is continuous on `U`, then `argminSet U f` is
closed. -/
theorem isClosed_argminSet [TopologicalSpace α] {U : Set α} {f : α → ℝ} (hU : IsClosed U)
    (hf : ContinuousOn f U) : IsClosed (argminSet U f) := by
  rcases (argminSet U f).eq_empty_or_nonempty with hemp | hne
  · rw [hemp]
    exact isClosed_empty
  · rw [argminSet_eq_setOf_eq_sInf hne]
    exact hf.preimage_isClosed_of_isClosed hU isClosed_singleton

/-- A continuous real-valued function on a nonempty compact set attains its minimum. -/
theorem argminSet_nonempty_of_isCompact [TopologicalSpace α] {U : Set α} {f : α → ℝ}
    (hne : U.Nonempty) (hU : IsCompact U) (hf : ContinuousOn f U) : (argminSet U f).Nonempty := by
  obtain ⟨u, hu, hmin⟩ := hU.exists_isMinOn hne hf
  exact ⟨u, hu, hmin⟩

end ArgminAndMinVal

/-! ### Quantitative Perturbation Stability -/

section PerturbationStability

/-- Quantitative optimal-value stability: if both `f` and `g` attain their minima over `U` inside
`K` and `|g u - f u| ≤ δ` for all `u ∈ K`, then `|minVal U g - minVal U f| ≤ δ`. -/
theorem abs_minVal_sub_le_of_forall_abs_sub_le {α : Type*} {U K : Set α} {f g : α → ℝ} {δ : ℝ}
    (hf_ne : (argminSet U f).Nonempty) (hf_sub : argminSet U f ⊆ K)
    (hg_ne : (argminSet U g).Nonempty) (hg_sub : argminSet U g ⊆ K)
    (hfg : ∀ u ∈ K, |g u - f u| ≤ δ) :
    |minVal U g - minVal U f| ≤ δ := by
  obtain ⟨uf, huf⟩ := hf_ne
  obtain ⟨ug, hug⟩ := hg_ne
  rw [minVal_eq_of_mem_argminSet huf, minVal_eq_of_mem_argminSet hug, abs_le]
  have hufK : |g uf - f uf| ≤ δ := hfg uf (hf_sub huf)
  have hugK : |g ug - f ug| ≤ δ := hfg ug (hg_sub hug)
  have h1 : g ug ≤ g uf := hug.2 uf huf.1
  have h2 : f uf ≤ f ug := huf.2 ug hug.1
  rw [abs_le] at hufK hugK
  constructor <;> linarith

variable {α : Type*} [PseudoMetricSpace α]

/-- Quantitative upper-hemicontinuity of minimizers: if `K ⊆ U` is compact, `f` is continuous on
`K`, and `argminSet U f` is nonempty and contained in `K`, then for every `ε > 0` there exists
`δ > 0` such that any `g : α → ℝ` with `argminSet U g ⊆ K` and `|g u - f u| < δ` on `K` has every
minimizer within distance `< ε` of `argminSet U f`. -/
theorem exists_pos_forall_infDist_argminSet_lt {U K : Set α} {f : α → ℝ}
    (hKU : K ⊆ U) (hK : IsCompact K) (hf : ContinuousOn f K)
    (hf_ne : (argminSet U f).Nonempty) (hf_sub : argminSet U f ⊆ K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ g : α → ℝ, argminSet U g ⊆ K → (∀ u ∈ K, |g u - f u| < δ) →
      ∀ u ∈ argminSet U g, Metric.infDist u (argminSet U f) < ε := by
  let A : Set α := K ∩ {u : α | ε ≤ Metric.infDist u (argminSet U f)}
  rcases A.eq_empty_or_nonempty with hA_empty | hA_ne
  · refine ⟨1, zero_lt_one, fun g hg_sub _ u hu ↦ ?_⟩
    by_contra hnot
    have hmem : u ∈ A := ⟨hg_sub hu, le_of_not_gt hnot⟩
    rw [hA_empty] at hmem
    exact hmem
  · have hA_compact : IsCompact A :=
      hK.inter_right (isClosed_le continuous_const (Metric.continuous_infDist_pt (argminSet U f)))
    obtain ⟨uStar, huStarA, huStar_min⟩ :=
      hA_compact.exists_isMinOn hA_ne (hf.mono inter_subset_left)
    have hval_lt : minVal U f < f uStar := by
      have hle : minVal U f ≤ f uStar := minVal_le_of_mem hf_ne (hKU huStarA.1)
      refine lt_of_le_of_ne hle ?_
      intro heq
      have huStar_argmin : uStar ∈ argminSet U f := by
        refine ⟨hKU huStarA.1, fun v hv ↦ ?_⟩
        rw [← heq]
        exact minVal_le_of_mem hf_ne hv
      have hdist0 : Metric.infDist uStar (argminSet U f) = 0 :=
        Metric.infDist_zero_of_mem huStar_argmin
      have hge : ε ≤ Metric.infDist uStar (argminSet U f) := huStarA.2
      linarith
    let δ : ℝ := (f uStar - minVal U f) / 2
    have hδ_pos : 0 < δ := half_pos (sub_pos.2 hval_lt)
    refine ⟨δ, hδ_pos, fun g hg_sub hfg u hu ↦ ?_⟩
    obtain ⟨uf, huf⟩ := hf_ne
    have hufK : |g uf - f uf| < δ := hfg uf (hf_sub huf)
    have huK : |g u - f u| < δ := hfg u (hg_sub hu)
    have hgu_le : g u ≤ g uf := hu.2 uf huf.1
    have hval_uf : minVal U f = f uf := minVal_eq_of_mem_argminSet huf
    rw [abs_lt] at hufK huK
    have hfu_lt : f u < f uStar := by
      dsimp only [δ] at hufK huK
      linarith
    by_contra hnot
    have hmem : u ∈ A := ⟨hg_sub hu, le_of_not_gt hnot⟩
    have hle : f uStar ≤ f u := huStar_min hmem
    linarith

/-- Quantitative one-sided excess stability: under the hypotheses of
`exists_pos_forall_infDist_argminSet_lt`, for every `ε > 0` there exists `δ > 0` such that any
`g : α → ℝ` with `argminSet U g ⊆ K` and `|g u - f u| < δ` on `K` satisfies
`oneSidedDist (argminSet U g) (argminSet U f) ≤ ε`. -/
theorem exists_pos_oneSidedDist_argminSet_le {U K : Set α} {f : α → ℝ}
    (hKU : K ⊆ U) (hK : IsCompact K) (hf : ContinuousOn f K)
    (hf_ne : (argminSet U f).Nonempty) (hf_sub : argminSet U f ⊆ K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ g : α → ℝ, argminSet U g ⊆ K → (∀ u ∈ K, |g u - f u| < δ) →
      oneSidedDist (argminSet U g) (argminSet U f) ≤ ε := by
  obtain ⟨δ, hδ, hstep⟩ :=
    exists_pos_forall_infDist_argminSet_lt hKU hK hf hf_ne hf_sub hε
  refine ⟨δ, hδ, fun g hg_sub hfg ↦ ?_⟩
  exact oneSidedDist_le_of_forall_infDist_le hε.le
    (fun u hu ↦ (hstep g hg_sub hfg u hu).le)

/-- Quantitative Hausdorff stability under a unique minimizer: if `K ⊆ U` is compact, `f` is
continuous on `K`, and `argminSet U f = {u₀} ⊆ K`, then for every `ε > 0` there exists `δ > 0`
such that any `g : α → ℝ` with nonempty `argminSet U g ⊆ K` and `|g u - f u| < δ` on `K`
satisfies `Metric.hausdorffDist (argminSet U g) (argminSet U f) ≤ ε`. -/
theorem exists_pos_hausdorffDist_argminSet_singleton_le {U K : Set α} {f : α → ℝ} {u₀ : α}
    (hKU : K ⊆ U) (hK : IsCompact K) (hf : ContinuousOn f K)
    (hf_eq : argminSet U f = {u₀}) (hf_sub : argminSet U f ⊆ K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ g : α → ℝ, (argminSet U g).Nonempty → argminSet U g ⊆ K →
      (∀ u ∈ K, |g u - f u| < δ) →
      Metric.hausdorffDist (argminSet U g) (argminSet U f) ≤ ε := by
  have hf_ne : (argminSet U f).Nonempty := by
    rw [hf_eq]
    exact singleton_nonempty u₀
  obtain ⟨δ, hδ, hstep⟩ :=
    exists_pos_oneSidedDist_argminSet_le hKU hK hf hf_ne hf_sub hε
  refine ⟨δ, hδ, fun g hg_ne hg_sub hfg ↦ ?_⟩
  have hgb : Bornology.IsBounded (argminSet U g) := hK.isBounded.subset hg_sub
  rw [hf_eq, hausdorffDist_singleton_eq_oneSidedDist hg_ne hgb, ← hf_eq]
  exact hstep g hg_sub hfg

end PerturbationStability

/-! ### Filter Parametric Minimization Stability under Uniform Convergence -/

section FilterStability

/-- Optimal-value convergence along any filter `l`: if `argminSet U f` is nonempty and contained
in `K`, `fSeq → f` uniformly on `K` along `l`, and `argminSet U (fSeq i)` is eventually nonempty
and contained in `K`, then `minVal U (fSeq i) → minVal U f` along `l`. -/
theorem tendsto_minVal_of_tendstoUniformlyOn {α ι : Type*} {U K : Set α} {f : α → ℝ}
    {fSeq : ι → α → ℝ} {l : Filter ι}
    (hf_ne : (argminSet U f).Nonempty) (hf_sub : argminSet U f ⊆ K)
    (hunif : TendstoUniformlyOn fSeq f l K)
    (hevent : ∀ᶠ i in l, (argminSet U (fSeq i)).Nonempty ∧ argminSet U (fSeq i) ⊆ K) :
    Tendsto (fun i ↦ minVal U (fSeq i)) l (𝓝 (minVal U f)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hclose : ∀ᶠ i in l, ∀ u ∈ K, dist (f u) (fSeq i u) < ε / 2 :=
    (Metric.tendstoUniformlyOn_iff.1 hunif) (ε / 2) (half_pos hε)
  filter_upwards [hevent, hclose] with i ⟨hi_ne, hi_sub⟩ hi_close
  rw [Real.dist_eq]
  have hbound : ∀ u ∈ K, |fSeq i u - f u| ≤ ε / 2 := fun u hu ↦ by
    have hlt := hi_close u hu
    rw [Real.dist_eq, abs_sub_comm] at hlt
    exact hlt.le
  exact (abs_minVal_sub_le_of_forall_abs_sub_le hf_ne hf_sub hi_ne hi_sub hbound).trans_lt
    (half_lt_self hε)

variable {α ι : Type*} [PseudoMetricSpace α]

/-- One-sided excess convergence of minimizers along any filter `l`: if `K ⊆ U` is compact, `f` is
continuous on `K`, `argminSet U f` is nonempty and contained in `K`, `fSeq → f` uniformly on `K`
along `l`, and `argminSet U (fSeq i) ⊆ K` eventually, then
`oneSidedDist (argminSet U (fSeq i)) (argminSet U f) → 0` along `l`. -/
theorem tendsto_oneSidedDist_argminSet_of_tendstoUniformlyOn {U K : Set α} {f : α → ℝ}
    {fSeq : ι → α → ℝ} {l : Filter ι}
    (hKU : K ⊆ U) (hK : IsCompact K) (hf : ContinuousOn f K)
    (hf_ne : (argminSet U f).Nonempty) (hf_sub : argminSet U f ⊆ K)
    (hunif : TendstoUniformlyOn fSeq f l K)
    (hevent : ∀ᶠ i in l, argminSet U (fSeq i) ⊆ K) :
    Tendsto (fun i ↦ oneSidedDist (argminSet U (fSeq i)) (argminSet U f)) l (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hstep⟩ :=
    exists_pos_oneSidedDist_argminSet_le hKU hK hf hf_ne hf_sub (half_pos hε)
  have hclose : ∀ᶠ i in l, ∀ u ∈ K, dist (f u) (fSeq i u) < δ :=
    (Metric.tendstoUniformlyOn_iff.1 hunif) δ hδ
  filter_upwards [hevent, hclose] with i hi_sub hi_close
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (oneSidedDist_nonneg _ _)]
  have hbound : ∀ u ∈ K, |fSeq i u - f u| < δ := fun u hu ↦ by
    have hlt := hi_close u hu
    rwa [Real.dist_eq, abs_sub_comm] at hlt
  exact (hstep (fSeq i) hi_sub hbound).trans_lt (half_lt_self hε)

/-- Full Hausdorff-distance convergence of minimizers under uniqueness: if `K ⊆ U` is compact,
`f` is continuous on `K`, `argminSet U f = {u₀} ⊆ K`, `fSeq → f` uniformly on `K` along `l`, and
`argminSet U (fSeq i)` is eventually nonempty and contained in `K`, then
`Metric.hausdorffDist (argminSet U (fSeq i)) (argminSet U f) → 0` along `l`. -/
theorem tendsto_hausdorffDist_argminSet_of_tendstoUniformlyOn_unique {U K : Set α} {f : α → ℝ}
    {u₀ : α} {fSeq : ι → α → ℝ} {l : Filter ι}
    (hKU : K ⊆ U) (hK : IsCompact K) (hf : ContinuousOn f K)
    (hf_eq : argminSet U f = {u₀}) (hf_sub : argminSet U f ⊆ K)
    (hunif : TendstoUniformlyOn fSeq f l K)
    (hevent : ∀ᶠ i in l, (argminSet U (fSeq i)).Nonempty ∧ argminSet U (fSeq i) ⊆ K) :
    Tendsto (fun i ↦ Metric.hausdorffDist (argminSet U (fSeq i)) (argminSet U f)) l (𝓝 0) := by
  have hf_ne : (argminSet U f).Nonempty := by
    rw [hf_eq]
    exact singleton_nonempty u₀
  have h1s : Tendsto (fun i ↦ oneSidedDist (argminSet U (fSeq i)) (argminSet U f)) l (𝓝 0) :=
    tendsto_oneSidedDist_argminSet_of_tendstoUniformlyOn hKU hK hf hf_ne hf_sub hunif
      (hevent.mono fun _ h ↦ h.2)
  refine h1s.congr' ?_
  filter_upwards [hevent] with i ⟨hi_ne, hi_sub⟩
  have hib : Bornology.IsBounded (argminSet U (fSeq i)) := hK.isBounded.subset hi_sub
  rw [hf_eq, hausdorffDist_singleton_eq_oneSidedDist hi_ne hib]

/-- Convergence of any selection of minimizers under a unique limit minimizer `u₀`: if `K ⊆ U` is
compact, `f` is continuous on `K`, `argminSet U f = {u₀} ⊆ K`, `fSeq → f` uniformly on `K` along
`l`, `argminSet U (fSeq i) ⊆ K` eventually, and `uSeq i ∈ argminSet U (fSeq i)` eventually, then
`uSeq → u₀` along `l`. -/
theorem tendsto_of_mem_argminSet_of_tendstoUniformlyOn_unique {U K : Set α} {f : α → ℝ} {u₀ : α}
    {fSeq : ι → α → ℝ} {uSeq : ι → α} {l : Filter ι}
    (hKU : K ⊆ U) (hK : IsCompact K) (hf : ContinuousOn f K)
    (hf_eq : argminSet U f = {u₀}) (hf_sub : argminSet U f ⊆ K)
    (hunif : TendstoUniformlyOn fSeq f l K)
    (hevent_sub : ∀ᶠ i in l, argminSet U (fSeq i) ⊆ K)
    (hevent_mem : ∀ᶠ i in l, uSeq i ∈ argminSet U (fSeq i)) :
    Tendsto uSeq l (𝓝 u₀) := by
  have hf_ne : (argminSet U f).Nonempty := by
    rw [hf_eq]
    exact singleton_nonempty u₀
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hstep⟩ :=
    exists_pos_forall_infDist_argminSet_lt hKU hK hf hf_ne hf_sub hε
  have hclose : ∀ᶠ i in l, ∀ u ∈ K, dist (f u) (fSeq i u) < δ :=
    (Metric.tendstoUniformlyOn_iff.1 hunif) δ hδ
  filter_upwards [hevent_sub, hevent_mem, hclose] with i hi_sub hi_mem hi_close
  have hbound : ∀ u ∈ K, |fSeq i u - f u| < δ := fun u hu ↦ by
    have hlt := hi_close u hu
    rwa [Real.dist_eq, abs_sub_comm] at hlt
  have hlt := hstep (fSeq i) hi_sub hbound (uSeq i) hi_mem
  rwa [hf_eq, Metric.infDist_singleton] at hlt

end FilterStability

end VariationalAnalysis
