module

public import PaperLib.Topology.FixedPoint.ComparisonFunction
public import PaperLib.Topology.MetricSpace.RegularSemimetric

import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Sequences
public import PaperLib.Topology.MetricSpace.SemimetricPacking

/-!
# Normal Semimetric Spaces, Boundedness, and Bessenyei–Páles Fixed Points

This module develops normal semimetrics (`Metric.IsNormalSemimetric`), semimetric balls,
semimetric interior (`Metric.semimetricInterior`), extended-real semimetric diameter
(`Metric.semimetricDiam`), semimetric boundedness (`Metric.IsSemimetricBounded`) and total
boundedness (`Metric.IsSemimetricTotallyBounded`), sequential closure and compactness in regular
semimetric spaces, right-continuous Matkowski–Rus comparison functions
(`Metric.IsRightContinuousComparisonFunction`), and the Bessenyei–Páles fixed-point theorem
(`Metric.existsUnique_fixedPt_of_isSemimetricPhiContraction`).

## Main declarations

- `Metric.semimetricBall`, `Metric.semimetricClosedBall`, `Metric.semimetricInterior`,
  `Metric.isOpen_semimetricInterior`, `Metric.semimetricInterior_eq_interior`,
  `Metric.exists_semimetricBall_subset_semimetricInterior`: semimetric balls, interior operator,
  openness of semimetric interior, and nested ball inclusion in regular semimetric spaces.
- `Metric.semimetricDiam`, `Metric.semimetricDiam_dist`: extended-real diameter of subsets in a
  semimetric space and exact agreement with `Metric.ediam` on pseudometric spaces.
- `Metric.mem_closure_semimetricTopology_iff_seq`, `Metric.isClosed_semimetricTopology_iff_seq`,
  `Metric.isCompact_semimetricTopology_iff_isSeqCompact`: sequential closure and sequential
  compactness in regular semimetric spaces.
- `Metric.IsNormalSemimetric`, `Metric.IsSemimetricBounded`, `Metric.IsSemimetricTotallyBounded`,
  `Metric.isSemimetricBounded_iff_semimetricDiam_lt_top`,
  `Metric.isCompact_iff_isClosed_and_isSemimetricTotallyBounded`: normality, equivalence between
  ball-boundedness and finite diameter, and Heine–Borel characterization of compactness.
- `Metric.IsRightContinuousComparisonFunction`, `Metric.IsRightContinuousComparisonFunction.max`,
  `Metric.isRightContinuousComparisonFunction_sup`, `Metric.IsSemimetricPhiContraction`,
  `Metric.IsSemimetricPhiContraction.continuous`,
  `Metric.existsUnique_fixedPt_of_isSemimetricPhiContraction`: right-continuous comparison
  functions closed under finite suprema, continuity of semimetric $\varphi$-contractions, and the
  Bessenyei–Páles fixed-point theorem.
- `Metric.isNormalSemimetric_sqSemimetric`, `Metric.not_isNormalSemimetric_hubSemimetric`,
  `Metric.farUnitSemimetric`, `Metric.isSemimetric_farUnitSemimetric`,
  `Metric.isRegularSemimetric_farUnitSemimetric`, `Metric.isSemimetricComplete_farUnitSemimetric`,
  `Metric.not_isNormalSemimetric_farUnitSemimetric`: positive and sharpness witnesses separating
  semimetrics, regular complete semimetrics, and normal semimetrics.
-/

@[expose] public section

open Filter Set Topology TopologicalSpace
open scoped ENNReal NNReal

namespace Metric

/-! ### Semimetric balls, interior, and diameter -/

section BallsAndDiameter

variable {X : Type*}

/-- Membership characterization for `Metric.semimetricBall`. -/
theorem mem_semimetricBall_iff {c : X → X → ℝ} {x y : X} {r : ℝ} :
    y ∈ semimetricBall c x r ↔ c x y < r := Iff.rfl

/-- Every center belongs to its own positive-radius semimetric ball. -/
theorem mem_semimetricBall_self {c : X → X → ℝ} (hc : IsSemimetric c) (x : X) {r : ℝ}
    (hr : 0 < r) : x ∈ semimetricBall c x r := by
  simpa [hc.self x] using hr

/-- Monotonicity of `Metric.semimetricBall` in the radius. -/
theorem semimetricBall_mono' {c : X → X → ℝ} (x : X) {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    semimetricBall c x r₁ ⊆ semimetricBall c x r₂ :=
  fun _ hy ↦ lt_of_lt_of_le hy hr

/-- Closed semimetric ball $\overline{B}_c(x, r) = \{y \in X \mid c(x, y) \le r\}$. -/
def semimetricClosedBall (c : X → X → ℝ) (x : X) (r : ℝ) : Set X :=
  {y | c x y ≤ r}

/-- Equational unfolding of `Metric.semimetricClosedBall`. -/
theorem semimetricClosedBall_def (c : X → X → ℝ) (x : X) (r : ℝ) :
    semimetricClosedBall c x r = {y | c x y ≤ r} := rfl

/-- Membership characterization for `Metric.semimetricClosedBall`. -/
@[simp, grind =]
theorem mem_semimetricClosedBall_iff {c : X → X → ℝ} {x y : X} {r : ℝ} :
    y ∈ semimetricClosedBall c x r ↔ c x y ≤ r := Iff.rfl

/-- Open semimetric balls are contained in closed semimetric balls of the same radius. -/
theorem semimetricBall_subset_semimetricClosedBall (c : X → X → ℝ) (x : X) (r : ℝ) :
    semimetricBall c x r ⊆ semimetricClosedBall c x r :=
  fun _ hy ↦ mem_semimetricClosedBall_iff.mpr (le_of_lt (mem_semimetricBall_iff.mp hy))

/-- On a pseudometric space, `Metric.semimetricClosedBall dist x r` equals `Metric.closedBall x r`.
-/
theorem semimetricClosedBall_dist [PseudoMetricSpace X] (x : X) (r : ℝ) :
    semimetricClosedBall (dist : X → X → ℝ) x r = Metric.closedBall x r := by
  ext y; simp [dist_comm]

/-- Semimetric interior $\mathrm{int}_c(A) = \{x \in A \mid \exists \varepsilon > 0,\;
B_c(x, \varepsilon) \subseteq A\}$. -/
def semimetricInterior (c : X → X → ℝ) (A : Set X) : Set X :=
  {x ∈ A | ∃ ε > 0, semimetricBall c x ε ⊆ A}

/-- Equational unfolding of `Metric.semimetricInterior`. -/
theorem semimetricInterior_def (c : X → X → ℝ) (A : Set X) :
    semimetricInterior c A = {x ∈ A | ∃ ε > 0, semimetricBall c x ε ⊆ A} := rfl

/-- Membership characterization for `Metric.semimetricInterior`. -/
@[simp, grind =]
theorem mem_semimetricInterior_iff {c : X → X → ℝ} {A : Set X} {x : X} :
    x ∈ semimetricInterior c A ↔ x ∈ A ∧ ∃ ε > 0, semimetricBall c x ε ⊆ A := Iff.rfl

/-- The semimetric interior of $A$ is contained in $A$. -/
theorem semimetricInterior_subset (c : X → X → ℝ) (A : Set X) :
    semimetricInterior c A ⊆ A :=
  fun _ hx ↦ hx.1

/-- In a regular semimetric space, `Metric.semimetricInterior c A` is open in
`Metric.semimetricTopology c`. -/
theorem isOpen_semimetricInterior {c : X → X → ℝ} (hc : IsRegularSemimetric c) (A : Set X) :
    @IsOpen X (semimetricTopology c) (semimetricInterior c A) := by
  rw [isOpen_semimetricTopology_iff]
  rintro x ⟨_, ε, hε, hsub⟩
  obtain ⟨δ, hδ, htri⟩ := hc.exists_lt hε
  refine ⟨δ, hδ, fun y hy ↦ ⟨hsub ?_, δ, hδ, fun z hz ↦ hsub (htri x y z hy hz)⟩⟩
  exact htri x y y hy (mem_semimetricBall_self hc.isSemimetric y hδ)

/-- In a regular semimetric space, `Metric.semimetricInterior c A` coincides with the topological
interior of $A$ in `Metric.semimetricTopology c`. -/
theorem semimetricInterior_eq_interior {c : X → X → ℝ} (hc : IsRegularSemimetric c) (A : Set X) :
    semimetricInterior c A = @interior X (semimetricTopology c) A := by
  let _ : TopologicalSpace X := semimetricTopology c
  refine le_antisymm
    (interior_maximal (semimetricInterior_subset c A) (isOpen_semimetricInterior hc A)) ?_
  intro x hx
  obtain ⟨r, hr, hsub⟩ := (isOpen_semimetricTopology_iff.mp isOpen_interior) x hx
  exact ⟨interior_subset hx, r, hr, hsub.trans interior_subset⟩

/-- Kocsis–Páles nested ball lemma: in a regular semimetric space, for every $r > 0$ there exists
$\delta > 0$ such that $B_c(x, \delta) \subseteq \mathrm{int}_c(B_c(x, r))$ for all $x \in X$. -/
theorem exists_semimetricBall_subset_semimetricInterior {c : X → X → ℝ}
    (hc : IsRegularSemimetric c) {r : ℝ} (hr : 0 < r) :
    ∃ δ > 0, ∀ x : X, semimetricBall c x δ ⊆ semimetricInterior c (semimetricBall c x r) := by
  obtain ⟨δ, hδ, htri⟩ := hc.exists_lt hr
  refine ⟨δ, hδ, fun x y hy ↦ ⟨?_, δ, hδ, fun z hz ↦ htri x y z hy hz⟩⟩
  exact htri x y y hy (mem_semimetricBall_self hc.isSemimetric y hδ)

/-- Extended-real semimetric diameter $\mathrm{diam}_c(H) =
\sup_{x, y \in H} \mathrm{ofReal}(c(x, y)) \in [0, \infty]$. -/
noncomputable def semimetricDiam (c : X → X → ℝ) (H : Set X) : ℝ≥0∞ :=
  ⨆ x ∈ H, ⨆ y ∈ H, ENNReal.ofReal (c x y)

/-- Equational unfolding of `Metric.semimetricDiam`. -/
theorem semimetricDiam_def (c : X → X → ℝ) (H : Set X) :
    semimetricDiam c H = ⨆ x ∈ H, ⨆ y ∈ H, ENNReal.ofReal (c x y) := rfl

/-- The semimetric diameter of the empty set is $0$. -/
@[simp]
theorem semimetricDiam_empty (c : X → X → ℝ) : semimetricDiam c ∅ = 0 := by
  simp [semimetricDiam_def]

/-- The semimetric diameter of any singleton $\{x\}$ is $0$ for a semimetric $c$. -/
theorem semimetricDiam_singleton {c : X → X → ℝ} (hc : IsSemimetric c) (x : X) :
    semimetricDiam c {x} = 0 := by
  simp [semimetricDiam_def, hc.self x]

/-- Monotonicity of `Metric.semimetricDiam` with respect to set inclusion. -/
theorem semimetricDiam_mono {c : X → X → ℝ} {A B : Set X} (h : A ⊆ B) :
    semimetricDiam c A ≤ semimetricDiam c B :=
  iSup₂_le fun x hx ↦ iSup₂_le fun y hy ↦
    le_iSup₂_of_le x (h hx) (le_iSup₂_of_le y (h hy) le_rfl)

/-- Every pairwise distance in $H$ is bounded above by `Metric.semimetricDiam c H`. -/
theorem ofReal_le_semimetricDiam {c : X → X → ℝ} {H : Set X} {x y : X} (hx : x ∈ H) (hy : y ∈ H) :
    ENNReal.ofReal (c x y) ≤ semimetricDiam c H :=
  le_iSup₂_of_le x hx (le_iSup₂_of_le y hy le_rfl)

/-- Upper-bound characterization of `Metric.semimetricDiam`. -/
theorem semimetricDiam_le_iff {c : X → X → ℝ} {H : Set X} {d : ℝ≥0∞} :
    semimetricDiam c H ≤ d ↔ ∀ x ∈ H, ∀ y ∈ H, ENNReal.ofReal (c x y) ≤ d :=
  ⟨fun h _ hx _ hy ↦ (ofReal_le_semimetricDiam hx hy).trans h,
    fun h ↦ iSup₂_le fun _ hx ↦ iSup₂_le fun _ hy ↦ h _ hx _ hy⟩

/-- Any subset contained in a semimetric ball of radius $r$ has diameter at most $\Phi_c(r, r)$. -/
theorem semimetricDiam_le_triangleModulus_of_subset_ball {c : X → X → ℝ}
    (hcomm : ∀ x y, c x y = c y x) {H : Set X} {x₀ : X} {r : ℝ}
    (hH : H ⊆ semimetricBall c x₀ r) :
    semimetricDiam c H ≤ semimetricTriangleModulus c r r := by
  refine semimetricDiam_le_iff.mpr fun x hx y hy ↦ ?_
  have hx' : c x x₀ ≤ r := by rw [hcomm]; exact (hH hx).le
  have hy' : c x₀ y ≤ r := (hH hy).le
  exact ofReal_le_semimetricTriangleModulus hx' hy'

/-- On a pseudometric space, `Metric.semimetricDiam dist H` equals `Metric.ediam H`. -/
theorem semimetricDiam_dist [PseudoMetricSpace X] (H : Set X) :
    semimetricDiam (dist : X → X → ℝ) H = ediam H :=
  le_antisymm
    (semimetricDiam_le_iff.mpr fun _ hx _ hy ↦ by
      rw [← edist_dist]; exact edist_le_ediam_of_mem hx hy)
    (ediam_le fun _ hx _ hy ↦ by
      rw [edist_dist]; exact ofReal_le_semimetricDiam hx hy)

end BallsAndDiameter

/-! ### Sequential closure and compactness in regular semimetric spaces -/

section SequentialTopology

variable {X : Type*}

/-- In a regular semimetric space, topological closure in `Metric.semimetricTopology c` coincides
with sequential $c$-limit closure. -/
theorem mem_closure_semimetricTopology_iff_seq {c : X → X → ℝ} (hc : IsRegularSemimetric c)
    {H : Set X} {x : X} :
    x ∈ @closure X (semimetricTopology c) H ↔
      ∃ u : ℕ → X, (∀ n, u n ∈ H) ∧ Tendsto (fun n ↦ c (u n) x) atTop (𝓝 0) := by
  let _ : MetricSpace X := hc.toMetricSpace
  have htop : (inferInstance : TopologicalSpace X) = semimetricTopology c :=
    hc.toTopologicalSpace_toMetricSpace
  rw [← htop, mem_closure_iff_seq_limit]
  refine ⟨fun ⟨u, huH, hux⟩ ↦ ⟨u, huH, ?_⟩, fun ⟨u, huH, huc⟩ ↦ ⟨u, huH, ?_⟩⟩
  · have hcomm : (fun n ↦ c (u n) x) = fun n ↦ c x (u n) :=
      funext fun n ↦ hc.isSemimetric.comm (u n) x
    rw [hcomm]
    have hux' : Tendsto u atTop (@nhds X (semimetricTopology c) x) := by rwa [← htop]
    exact (tendsto_semimetricTopology_iff hc).mp hux'
  · have hcomm : (fun n ↦ c x (u n)) = fun n ↦ c (u n) x :=
      funext fun n ↦ hc.isSemimetric.comm x (u n)
    have hux' : Tendsto u atTop (@nhds X (semimetricTopology c) x) :=
      (tendsto_semimetricTopology_iff hc).mpr (hcomm ▸ huc)
    rwa [htop]

/-- In a regular semimetric space, a set is closed in `Metric.semimetricTopology c` if and only if
it is sequentially closed with respect to $c$-convergence. -/
theorem isClosed_semimetricTopology_iff_seq {c : X → X → ℝ} (hc : IsRegularSemimetric c)
    {H : Set X} :
    @IsClosed X (semimetricTopology c) H ↔
      ∀ u : ℕ → X, (∀ n, u n ∈ H) → ∀ x : X, Tendsto (fun n ↦ c (u n) x) atTop (𝓝 0) → x ∈ H := by
  let _ : TopologicalSpace X := semimetricTopology c
  rw [← closure_eq_iff_isClosed]
  refine ⟨fun hcl u hu x hx ↦ ?_, fun hseq ↦ Subset.antisymm (fun x hx ↦ ?_) subset_closure⟩
  · rw [← hcl]
    exact (mem_closure_semimetricTopology_iff_seq hc).mpr ⟨u, hu, hx⟩
  · obtain ⟨u, hu, hux⟩ := (mem_closure_semimetricTopology_iff_seq hc).mp hx
    exact hseq u hu x hux

/-- In a regular semimetric space, compactness and sequential compactness in
`Metric.semimetricTopology c` coincide. -/
theorem isCompact_semimetricTopology_iff_isSeqCompact {c : X → X → ℝ}
    (hc : IsRegularSemimetric c) {H : Set X} :
    @IsCompact X (semimetricTopology c) H ↔ @IsSeqCompact X (semimetricTopology c) H := by
  let _ : MetricSpace X := hc.toMetricSpace
  have htop : (inferInstance : TopologicalSpace X) = semimetricTopology c :=
    hc.toTopologicalSpace_toMetricSpace
  rw [← htop]
  exact isCompact_iff_isSeqCompact

end SequentialTopology

/-! ### Normal semimetrics, boundedness, and total boundedness -/

section NormalAndBounded

variable {X : Type*}

/-- A binary function $c : X \to X \to \mathbb{R}$ is a *normal semimetric* if its two-step
triangle modulus $\Phi_c(r_1, r_2)$ is finite ($< \infty$) for all $r_1, r_2 \in \mathbb{R}$. -/
def IsNormalSemimetric (c : X → X → ℝ) : Prop :=
  ∀ r₁ r₂ : ℝ, semimetricTriangleModulus c r₁ r₂ < ⊤

/-- Equational unfolding of `Metric.IsNormalSemimetric`. -/
theorem isNormalSemimetric_def (c : X → X → ℝ) :
    IsNormalSemimetric c = (∀ r₁ r₂ : ℝ, semimetricTriangleModulus c r₁ r₂ < ⊤) := rfl

/-- Logical characterization of `Metric.IsNormalSemimetric`. -/
@[simp, grind =]
theorem isNormalSemimetric_iff {c : X → X → ℝ} :
    IsNormalSemimetric c ↔ ∀ r₁ r₂ : ℝ, semimetricTriangleModulus c r₁ r₂ < ⊤ := Iff.rfl

/-- Characterization of `Metric.IsNormalSemimetric` on nonnegative parameters. -/
theorem isNormalSemimetric_iff_ne_top {c : X → X → ℝ} (hnonneg : ∀ x y, 0 ≤ c x y) :
    IsNormalSemimetric c ↔ ∀ r₁ ≥ 0, ∀ r₂ ≥ 0, semimetricTriangleModulus c r₁ r₂ ≠ ⊤ := by
  refine ⟨fun h r₁ _ r₂ _ ↦ (h r₁ r₂).ne, fun h r₁ r₂ ↦ ?_⟩
  by_cases hr₁ : r₁ < 0
  · simp [semimetricTriangleModulus_eq_zero_of_neg_left hnonneg hr₁ r₂]
  · by_cases hr₂ : r₂ < 0
    · simp [semimetricTriangleModulus_eq_zero_of_neg_right hnonneg r₁ hr₂]
    · exact lt_top_iff_ne_top.mpr (h r₁ (not_lt.mp hr₁) r₂ (not_lt.mp hr₂))

variable (X) in
/-- Every metric `dist` on a metric space $X$ is a normal semimetric. -/
theorem isNormalSemimetric_dist [MetricSpace X] : IsNormalSemimetric (dist : X → X → ℝ) := by
  intro r₁ r₂
  rw [semimetricTriangleModulus_def]
  refine lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_top : ENNReal.ofReal (max r₁ 0 + max r₂ 0) < ⊤)
  refine iSup_le fun x ↦ iSup_le fun y ↦ iSup_le fun z ↦ iSup_le fun hxy ↦ iSup_le fun hyz ↦ ?_
  have hle : dist x z ≤ max r₁ 0 + max r₂ 0 :=
    (dist_triangle x y z).trans (add_le_add (hxy.trans (le_max_left _ _))
      (hyz.trans (le_max_left _ _)))
  exact ENNReal.ofReal_le_ofReal hle

/-- A subset $H \subseteq X$ is *$c$-bounded* if $H \subseteq B_c(x_0, r_0)$ for some $x_0 \in X$
and $r_0 > 0$. -/
def IsSemimetricBounded (c : X → X → ℝ) (H : Set X) : Prop :=
  ∃ x₀ : X, ∃ r₀ : ℝ, 0 < r₀ ∧ H ⊆ semimetricBall c x₀ r₀

/-- Equational unfolding of `Metric.IsSemimetricBounded`. -/
theorem isSemimetricBounded_def (c : X → X → ℝ) (H : Set X) :
    IsSemimetricBounded c H = (∃ x₀ : X, ∃ r₀ : ℝ, 0 < r₀ ∧ H ⊆ semimetricBall c x₀ r₀) := rfl

/-- Logical characterization of `Metric.IsSemimetricBounded`. -/
@[simp, grind =]
theorem isSemimetricBounded_iff {c : X → X → ℝ} {H : Set X} :
    IsSemimetricBounded c H ↔ ∃ x₀ : X, ∃ r₀ : ℝ, 0 < r₀ ∧ H ⊆ semimetricBall c x₀ r₀ :=
  Iff.rfl

/-- Bessenyei–Pénzes boundedness characterization: in a normal semimetric space, a nonempty
subset $H$ is $c$-bounded if and only if $\mathrm{diam}_c(H) < \infty$. -/
theorem isSemimetricBounded_iff_semimetricDiam_lt_top {c : X → X → ℝ} (hc : IsSemimetric c)
    (hnorm : IsNormalSemimetric c) {H : Set X} (hH : H.Nonempty) :
    IsSemimetricBounded c H ↔ semimetricDiam c H < ⊤ := by
  refine ⟨fun ⟨x₀, r₀, _, hsub⟩ ↦ ?_, fun hdiam ↦ ?_⟩
  · exact (semimetricDiam_le_triangleModulus_of_subset_ball hc.comm hsub).trans_lt (hnorm r₀ r₀)
  · obtain ⟨x₀, hx₀⟩ := hH
    refine ⟨x₀, (semimetricDiam c H).toReal + 1, by positivity, fun y hy ↦ ?_⟩
    have hle : ENNReal.ofReal (c x₀ y) ≤ semimetricDiam c H := ofReal_le_semimetricDiam hx₀ hy
    have hreal : c x₀ y ≤ (semimetricDiam c H).toReal :=
      (ENNReal.ofReal_le_iff_le_toReal hdiam.ne).mp hle
    exact lt_add_of_le_of_pos hreal zero_lt_one

/-- Every $c$-bounded set in a normal semimetric space has finite semimetric diameter. -/
theorem semimetricDiam_lt_top_of_isSemimetricBounded {c : X → X → ℝ} (hc : IsSemimetric c)
    (hnorm : IsNormalSemimetric c) {H : Set X} (hH : IsSemimetricBounded c H) :
    semimetricDiam c H < ⊤ := by
  rcases H.eq_empty_or_nonempty with rfl | hne
  · simp
  · exact (isSemimetricBounded_iff_semimetricDiam_lt_top hc hnorm hne).mp hH

/-- A subset $H \subseteq X$ is *$c$-totally bounded* if for every $\varepsilon > 0$ there exists a
finite subset $F \subseteq H$ such that $H \subseteq \bigcup_{x \in F} B_c(x, \varepsilon)$. -/
def IsSemimetricTotallyBounded (c : X → X → ℝ) (H : Set X) : Prop :=
  ∀ ε > 0, ∃ s : Finset X, (∀ x ∈ s, x ∈ H) ∧ H ⊆ ⋃ x ∈ s, semimetricBall c x ε

/-- Equational unfolding of `Metric.IsSemimetricTotallyBounded`. -/
theorem isSemimetricTotallyBounded_def (c : X → X → ℝ) (H : Set X) :
    IsSemimetricTotallyBounded c H =
      (∀ ε > 0, ∃ s : Finset X, (∀ x ∈ s, x ∈ H) ∧ H ⊆ ⋃ x ∈ s, semimetricBall c x ε) := rfl

/-- Logical characterization of `Metric.IsSemimetricTotallyBounded`. -/
@[simp, grind =]
theorem isSemimetricTotallyBounded_iff {c : X → X → ℝ} {H : Set X} :
    IsSemimetricTotallyBounded c H ↔
      ∀ ε > 0, ∃ s : Finset X, (∀ x ∈ s, x ∈ H) ∧ H ⊆ ⋃ x ∈ s, semimetricBall c x ε :=
  Iff.rfl

/-- In a regular semimetric space, $c$-total boundedness coincides with uniform `TotallyBounded`
with respect to the Chittenden–Frink metrization. -/
theorem isSemimetricTotallyBounded_iff_totallyBounded {c : X → X → ℝ}
    (hc : IsRegularSemimetric c) {H : Set X} :
    IsSemimetricTotallyBounded c H ↔ @TotallyBounded X hc.toMetricSpace.toUniformSpace H := by
  classical
  let _ : MetricSpace X := hc.toMetricSpace
  rw [Metric.totallyBounded_iff]
  obtain ⟨h12, h21⟩ := areUniformlyEquiv_iff.mp hc.areUniformlyEquiv_toMetricSpace
  refine ⟨fun htb ε hε ↦ ?_, fun htb ε hε ↦ ?_⟩
  · obtain ⟨δ, hδ, hδ_imp⟩ := h12 ε hε
    obtain ⟨s, hsH, hcov⟩ := htb δ hδ
    refine ⟨(s : Set X), s.finite_toSet, fun y hy ↦ ?_⟩
    obtain ⟨x, hxs, hxy⟩ := mem_iUnion₂.mp (hcov hy)
    exact mem_iUnion₂.mpr ⟨x, Finset.mem_coe.mp hxs,
      by rw [Metric.mem_ball, dist_comm]; exact hδ_imp x y hxy⟩
  · obtain ⟨δ, hδ, hδ_imp⟩ := h21 ε hε
    obtain ⟨t, ht_fin, hcov⟩ := htb (δ / 2) (half_pos hδ)
    let t' := ht_fin.toFinset.filter fun y ↦ (H ∩ Metric.ball y (δ / 2)).Nonempty
    let pick : X → X := fun y ↦
      if h : (H ∩ Metric.ball y (δ / 2)).Nonempty then h.some else y
    refine ⟨t'.image pick, fun x hx ↦ ?_, fun y hy ↦ ?_⟩
    · obtain ⟨y, hy_mem, rfl⟩ := Finset.mem_image.mp hx
      have hne : (H ∩ Metric.ball y (δ / 2)).Nonempty := (Finset.mem_filter.mp hy_mem).2
      simpa [pick, hne] using hne.some_mem.1
    · obtain ⟨z, hzt, hyz⟩ := mem_iUnion₂.mp (hcov hy)
      have hne : (H ∩ Metric.ball z (δ / 2)).Nonempty := ⟨y, hy, hyz⟩
      have hz_mem : z ∈ t' := Finset.mem_filter.mpr ⟨ht_fin.mem_toFinset.mpr hzt, hne⟩
      have hpick_mem : pick z ∈ H ∩ Metric.ball z (δ / 2) := by
        simpa [pick, hne] using hne.some_mem
      have hdist_lt : dist y (pick z) < δ := by
        calc dist y (pick z) ≤ dist y z + dist z (pick z) := dist_triangle _ _ _
          _ = dist y z + dist (pick z) z := by rw [dist_comm z (pick z)]
          _ < δ / 2 + δ / 2 := add_lt_add hyz hpick_mem.2
          _ = δ := add_halves δ
      exact mem_iUnion₂.mpr ⟨pick z, Finset.mem_image_of_mem pick hz_mem, hδ_imp (pick z) y
        (by rwa [dist_comm] at hdist_lt)⟩

/-- In a normal semimetric space, every nonempty $c$-totally bounded set is $c$-bounded. -/
theorem IsSemimetricTotallyBounded.isSemimetricBounded {c : X → X → ℝ}
    (hnorm : IsNormalSemimetric c) {H : Set X} (hH : H.Nonempty)
    (htb : IsSemimetricTotallyBounded c H) : IsSemimetricBounded c H := by
  obtain ⟨s, _, hcov⟩ := htb 1 zero_lt_one
  obtain ⟨y₀, hy₀⟩ := hH
  obtain ⟨x₀, hx₀s, _⟩ := mem_iUnion₂.mp (hcov hy₀)
  have hs_ne : s.Nonempty := ⟨x₀, hx₀s⟩
  let M : ℝ := s.sup' hs_ne fun x ↦ c x₀ x
  have hmod : semimetricTriangleModulus c M 1 < ⊤ := hnorm M 1
  refine ⟨x₀, (semimetricTriangleModulus c M 1).toReal + 1, by positivity, fun y hy ↦ ?_⟩
  obtain ⟨x, hxs, hxy⟩ := mem_iUnion₂.mp (hcov hy)
  have hx₀x : c x₀ x ≤ M := Finset.le_sup' (fun z ↦ c x₀ z) hxs
  have hle : ENNReal.ofReal (c x₀ y) ≤ semimetricTriangleModulus c M 1 :=
    ofReal_le_semimetricTriangleModulus hx₀x hxy.le
  exact lt_add_of_le_of_pos ((ENNReal.ofReal_le_iff_le_toReal hmod.ne).mp hle) zero_lt_one

/-- Bessenyei–Pénzes compactness characterization: in a complete regular semimetric space, a set
is compact if and only if it is closed and $c$-totally bounded. -/
theorem isCompact_iff_isClosed_and_isSemimetricTotallyBounded {c : X → X → ℝ}
    (hc : IsRegularSemimetric c) (hcomp : IsSemimetricComplete c) {H : Set X} :
    @IsCompact X (semimetricTopology c) H ↔
      @IsClosed X (semimetricTopology c) H ∧ IsSemimetricTotallyBounded c H := by
  let _ : MetricSpace X := hc.toMetricSpace
  have htop : (inferInstance : TopologicalSpace X) = semimetricTopology c :=
    hc.toTopologicalSpace_toMetricSpace
  have _ : CompleteSpace X :=
    completeSpace_of_isSemimetricComplete hcomp hc.areUniformlyEquiv_toMetricSpace
  rw [← htop, isCompact_iff_totallyBounded_isComplete,
    isSemimetricTotallyBounded_iff_totallyBounded hc]
  exact ⟨fun ⟨htb, hcomp'⟩ ↦ ⟨hcomp'.isClosed, htb⟩, fun ⟨hcl, htb⟩ ↦ ⟨htb, hcl.isComplete⟩⟩

/-- Every compact set in a regular normal semimetric space has finite semimetric diameter. -/
theorem semimetricDiam_lt_top_of_isCompact {c : X → X → ℝ} (hc : IsRegularSemimetric c)
    (hnorm : IsNormalSemimetric c) {H : Set X} (hK : @IsCompact X (semimetricTopology c) H) :
    semimetricDiam c H < ⊤ := by
  rcases H.eq_empty_or_nonempty with rfl | hne
  · simp
  · let _ : MetricSpace X := hc.toMetricSpace
    have hK' : @IsCompact X hc.toMetricSpace.toUniformSpace.toTopologicalSpace H :=
      hc.toTopologicalSpace_toMetricSpace ▸ hK
    have htb : IsSemimetricTotallyBounded c H :=
      (isSemimetricTotallyBounded_iff_totallyBounded hc).mpr hK'.totallyBounded
    exact semimetricDiam_lt_top_of_isSemimetricBounded hc.isSemimetric hnorm
      (htb.isSemimetricBounded hnorm hne)

end NormalAndBounded

/-! ### Right-continuous comparison functions and Bessenyei–Páles fixed-point theorem -/

section FixedPoint

variable {X : Type*}

/-- A real function $\varphi : \mathbb{R} \to \mathbb{R}$ is a *right-continuous comparison
function* if it is a Matkowski–Rus comparison function (`IsComparisonFunction`) and is
right-continuous at every $t \ge 0$. -/
def IsRightContinuousComparisonFunction (φ : ℝ → ℝ) : Prop :=
  IsComparisonFunction φ ∧ ∀ t ≥ 0, ContinuousWithinAt φ (Ici t) t

/-- Equational unfolding of `Metric.IsRightContinuousComparisonFunction`. -/
theorem isRightContinuousComparisonFunction_def (φ : ℝ → ℝ) :
    IsRightContinuousComparisonFunction φ =
      (IsComparisonFunction φ ∧ ∀ t ≥ 0, ContinuousWithinAt φ (Ici t) t) := rfl

/-- Logical characterization of `Metric.IsRightContinuousComparisonFunction`. -/
@[simp, grind =]
theorem isRightContinuousComparisonFunction_iff {φ : ℝ → ℝ} :
    IsRightContinuousComparisonFunction φ ↔
      IsComparisonFunction φ ∧ ∀ t ≥ 0, ContinuousWithinAt φ (Ici t) t := Iff.rfl

/-- Every right-continuous comparison function is a Matkowski–Rus comparison function. -/
theorem IsRightContinuousComparisonFunction.isComparisonFunction {φ : ℝ → ℝ}
    (hφ : IsRightContinuousComparisonFunction φ) : IsComparisonFunction φ := hφ.1

/-- The pointwise maximum of two right-continuous comparison functions is a right-continuous
comparison function. -/
theorem IsRightContinuousComparisonFunction.max {φ₁ φ₂ : ℝ → ℝ}
    (h₁ : IsRightContinuousComparisonFunction φ₁)
    (h₂ : IsRightContinuousComparisonFunction φ₂) :
    IsRightContinuousComparisonFunction (fun t ↦ Max.max (φ₁ t) (φ₂ t)) := by
  set φ : ℝ → ℝ := fun t ↦ Max.max (φ₁ t) (φ₂ t)
  have hmaps : MapsTo φ (Ici 0) (Ici 0) :=
    fun t ht ↦ le_max_of_le_left (h₁.1.mapsTo ht)
  have hmono : MonotoneOn φ (Ici 0) := fun x hx y hy hxy ↦
    max_le_max (h₁.1.monotoneOn hx hy hxy) (h₂.1.monotoneOn hx hy hxy)
  have hrc : ∀ t ≥ 0, ContinuousWithinAt φ (Ici t) t :=
    fun t ht ↦ (h₁.2 t ht).max (h₂.2 t ht)
  refine ⟨⟨hmaps, hmono, fun t ht ↦ ?_⟩, hrc⟩
  let u : ℕ → ℝ := fun n ↦ (φ^[n]) t
  have hu_nonneg : ∀ n, 0 ≤ u n := fun n ↦ (hmaps.iterate n) (le_of_lt ht)
  have hu_anti : Antitone u := antitone_nat_of_succ_le fun n ↦ by
    change (φ^[n + 1]) t ≤ (φ^[n]) t
    rw [Function.iterate_succ_apply']
    have hn : 0 ≤ (φ^[n]) t := hu_nonneg n
    exact max_le (h₁.1.apply_le_self hn) (h₂.1.apply_le_self hn)
  have hbdd : BddBelow (range u) := ⟨0, by rintro _ ⟨n, rfl⟩; exact hu_nonneg n⟩
  have htend : Tendsto u atTop (𝓝 (⨅ n, u n)) := tendsto_atTop_ciInf hu_anti hbdd
  set L : ℝ := ⨅ n, u n
  have hL_nonneg : 0 ≤ L := le_ciInf hu_nonneg
  have hL_le : ∀ n, L ≤ u n := fun n ↦ ciInf_le hbdd n
  have hrc_L : Tendsto (fun n ↦ φ (u n)) atTop (𝓝 (φ L)) :=
    (hrc L hL_nonneg).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htend
      (Eventually.of_forall hL_le))
  have hshift : Tendsto (fun n ↦ φ (u n)) atTop (𝓝 L) := by
    have heq : (fun n ↦ φ (u n)) = fun n ↦ u (n + 1) :=
      funext fun n ↦ (Function.iterate_succ_apply' φ n t).symm
    rw [heq]
    exact (tendsto_add_atTop_iff_nat 1).mpr htend
  have hφL : φ L = L := tendsto_nhds_unique hrc_L hshift
  rcases hL_nonneg.eq_or_lt with hL0 | hLpos
  · rwa [← hL0] at htend
  · exfalso
    have hlt : φ L < L := max_lt (h₁.1.apply_lt_self hLpos) (h₂.1.apply_lt_self hLpos)
    linarith

/-- Finite nonempty suprema of right-continuous comparison functions are right-continuous
comparison functions. -/
theorem isRightContinuousComparisonFunction_sup {ι : Type*} [Fintype ι] [Nonempty ι]
    {φ : ι → ℝ → ℝ} (hφ : ∀ i, IsRightContinuousComparisonFunction (φ i)) :
    IsRightContinuousComparisonFunction
      (fun t ↦ Finset.univ.sup' Finset.univ_nonempty fun i ↦ φ i t) := by
  have haux : ∀ s : Finset ι, (hs : s.Nonempty) →
      IsRightContinuousComparisonFunction (fun t ↦ s.sup' hs fun i ↦ φ i t) := by
    intro s hs
    induction hs using Finset.Nonempty.cons_induction with
    | singleton a => simpa using hφ a
    | cons a s ha hs ih =>
      have heq :
          (fun t ↦ (Finset.cons a s ha).sup' (Finset.cons_nonempty ha) fun i ↦ φ i t) =
            fun t ↦ Max.max (φ a t) (s.sup' hs fun i ↦ φ i t) := by
        ext t; exact Finset.sup'_cons hs (fun i ↦ φ i t)
      rw [heq]
      exact (hφ a).max ih
  exact haux Finset.univ Finset.univ_nonempty

/-- For $0 \le c < 1$, linear scaling $t \mapsto c t$ is a right-continuous comparison function. -/
theorem isRightContinuousComparisonFunction_const_mul {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) :
    IsRightContinuousComparisonFunction (fun t ↦ c * t) :=
  ⟨isComparisonFunction_const_mul hc0 hc1,
    fun _ _ ↦ (continuous_const.mul continuous_id).continuousWithinAt⟩

/-- A self-map $T : X \to X$ is a *semimetric $\varphi$-contraction* with respect to $c$ if
$\varphi$ is a Matkowski–Rus comparison function and $c(T x, T y) \le \varphi(c(x, y))$ for all
$x, y \in X$. -/
def IsSemimetricPhiContraction (c : X → X → ℝ) (φ : ℝ → ℝ) (T : X → X) : Prop :=
  IsComparisonFunction φ ∧ ∀ x y : X, c (T x) (T y) ≤ φ (c x y)

/-- Equational unfolding of `Metric.IsSemimetricPhiContraction`. -/
theorem isSemimetricPhiContraction_def (c : X → X → ℝ) (φ : ℝ → ℝ) (T : X → X) :
    IsSemimetricPhiContraction c φ T =
      (IsComparisonFunction φ ∧ ∀ x y : X, c (T x) (T y) ≤ φ (c x y)) := rfl

/-- Logical characterization of `Metric.IsSemimetricPhiContraction`. -/
@[simp, grind =]
theorem isSemimetricPhiContraction_iff {c : X → X → ℝ} {φ : ℝ → ℝ} {T : X → X} :
    IsSemimetricPhiContraction c φ T ↔
      IsComparisonFunction φ ∧ ∀ x y : X, c (T x) (T y) ≤ φ (c x y) := Iff.rfl

/-- Every semimetric $\varphi$-contraction is continuous in `Metric.semimetricTopology c`. -/
theorem IsSemimetricPhiContraction.continuous {c : X → X → ℝ} (hc : IsSemimetric c)
    {φ : ℝ → ℝ} {T : X → X} (hT : IsSemimetricPhiContraction c φ T) :
    @Continuous X X (semimetricTopology c) (semimetricTopology c) T := by
  let _ : TopologicalSpace X := semimetricTopology c
  rw [continuous_def]
  intro U hU
  rw [isOpen_semimetricTopology_iff] at hU ⊢
  intro x hx
  obtain ⟨r, hr, hsub⟩ := hU (T x) hx
  refine ⟨r, hr, fun y (hy : c x y < r) ↦ hsub ?_⟩
  change c (T x) (T y) < r
  exact (hT.2 x y).trans_lt ((hT.1.apply_le_self (hc.nonneg x y)).trans_lt hy)

private lemma exists_chain_bound_of_isRegularSemimetric {c : X → X → ℝ}
    (hc : IsRegularSemimetric c) :
    ∀ p : ℕ, ∀ ε > 0, ∃ θ > 0, ∀ u : ℕ → X, (∀ i < p, c (u i) (u (i + 1)) < θ) →
      c (u 0) (u p) < ε := by
  intro p
  induction p with
  | zero =>
    intro ε hε
    exact ⟨1, zero_lt_one, fun u _ ↦ by simpa [hc.isSemimetric.self (u 0)] using hε⟩
  | succ k ih =>
    intro ε hε
    obtain ⟨δ, hδ, htri⟩ := hc.exists_lt hε
    obtain ⟨θ₀, hθ₀, hchain⟩ := ih δ hδ
    refine ⟨min θ₀ δ, lt_min hθ₀ hδ, fun u hu ↦ ?_⟩
    have h0k : c (u 0) (u k) < δ :=
      hchain u fun i hi ↦ (hu i (Nat.lt_succ_of_lt hi)).trans_le (min_le_left _ _)
    have hkk : c (u k) (u (k + 1)) < δ :=
      (hu k (Nat.lt_succ_self k)).trans_le (min_le_right _ _)
    exact htri (u 0) (u k) (u (k + 1)) h0k hkk

/-- **Bessenyei–Páles Fixed-Point Theorem**: every semimetric $\varphi$-contraction on a
nonempty $c$-complete regular semimetric space admits a unique fixed point. -/
theorem existsUnique_fixedPt_of_isSemimetricPhiContraction {c : X → X → ℝ} [Nonempty X]
    (hc : IsRegularSemimetric c) (hcomp : IsSemimetricComplete c) {φ : ℝ → ℝ} {T : X → X}
    (hT : IsSemimetricPhiContraction c φ T) : ∃! x : X, Function.IsFixedPt T x := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  let x : ℕ → X := fun n ↦ (T^[n]) x₀
  have hiter_le : ∀ n : ℕ, ∀ y z : X, c ((T^[n]) y) ((T^[n]) z) ≤ (φ^[n]) (c y z) := by
    intro n y z
    induction n with
    | zero => simp
    | succ k ih =>
      simp only [Function.iterate_succ_apply']
      exact (hT.2 _ _).trans
        (hT.1.monotoneOn (hc.isSemimetric.nonneg _ _)
          (hT.1.iterate_nonneg k (hc.isSemimetric.nonneg y z)) ih)
  have hstep_tend : Tendsto (fun n : ℕ ↦ c (x n) (x (n + 1))) atTop (𝓝 0) := by
    have hle : ∀ n : ℕ, c (x n) (x (n + 1)) ≤ (φ^[n]) (c x₀ (T x₀)) := fun n ↦ by
      have hcomm : (T^[n + 1]) x₀ = (T^[n]) (T x₀) := Function.iterate_succ_apply T n x₀
      change c ((T^[n]) x₀) ((T^[n + 1]) x₀) ≤ _
      rw [hcomm]
      exact hiter_le n x₀ (T x₀)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (hT.1.tendsto_iterate_of_nonneg (hc.isSemimetric.nonneg x₀ (T x₀)))
      (fun n ↦ hc.isSemimetric.nonneg (x n) (x (n + 1))) hle
  have hcauchy : IsSemimetricCauchy c x := by
    rw [isSemimetricCauchy_iff_le hc.isSemimetric.comm]
    intro ε hε
    obtain ⟨δ₀, hδ₀, htri_ε⟩ := hc.exists_lt hε
    set δ : ℝ := min δ₀ ε
    have hδ : 0 < δ := lt_min hδ₀ hε
    obtain ⟨η₀, hη₀, htri_δ⟩ := hc.exists_lt hδ
    set η : ℝ := min η₀ δ
    have hη : 0 < η := lt_min hη₀ hδ
    have hη_le_δ : η ≤ δ := min_le_right _ _
    obtain ⟨p, hp⟩ := ((hT.1.tendsto_iterate_of_pos hδ).eventually (Iio_mem_nhds hη)).exists
    have hp_pos : 0 < p := Nat.pos_of_ne_zero fun hp0 ↦ by
      simp only [hp0, Function.iterate_zero, id_eq] at hp
      linarith
    obtain ⟨θ, hθ, hchain⟩ := exists_chain_bound_of_isRegularSemimetric hc p η hη
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hstep_tend θ hθ
    have hstep_small : ∀ n ≥ N, c (x n) (x (n + 1)) < θ := fun n hn ↦ by
      have hd := hN n hn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hc.isSemimetric.nonneg _ _)] at hd
      exact hd
    have hshort : ∀ n ≥ N, ∀ k ≤ p, c (x n) (x (n + k)) < η := by
      intro n hn k hkp
      let u : ℕ → X := fun i ↦ x (n + min i k)
      have hu_step : ∀ i < p, c (u i) (u (i + 1)) < θ := by
        intro i _
        by_cases hik : i < k
        · have h1 : min i k = i := min_eq_left hik.le
          have h2 : min (i + 1) k = i + 1 := min_eq_left hik
          dsimp [u]
          rw [h1, h2, ← add_assoc]
          exact hstep_small (n + i) (by omega)
        · have h1 : min i k = k := min_eq_right (not_lt.mp hik)
          have h2 : min (i + 1) k = k := min_eq_right (by omega)
          dsimp [u]
          rw [h1, h2, hc.isSemimetric.self]
          exact hθ
      have hres := hchain u hu_step
      have hu0 : u 0 = x n := by simp [u]
      have hup : u p = x (n + k) := by simp [u, min_eq_right hkp]
      rwa [hu0, hup] at hres
    have hfromN : ∀ k : ℕ, ∀ n ≥ N, c (x n) (x (n + k)) < δ := by
      intro k
      induction k using Nat.strongRecOn with
      | ind k ih =>
        intro n hn
        by_cases hkp : k ≤ p
        · exact (hshort n hn k hkp).trans_le hη_le_δ
        · obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = p + m := ⟨k - p, by omega⟩
          have hm_lt : m < p + m := by omega
          have h1 : c (x n) (x (n + p)) < η₀ :=
            (hshort n hn p le_rfl).trans_le (min_le_left _ _)
          have h2_le : c (x (n + p)) (x (n + p + m)) ≤ (φ^[p]) (c (x n) (x (n + m))) := by
            have heq1 : x (n + p) = (T^[p]) (x n) := by
              dsimp [x]; rw [Nat.add_comm n p, Function.iterate_add_apply]
            have heq2 : x (n + p + m) = (T^[p]) (x (n + m)) := by
              dsimp [x]; rw [show n + p + m = p + (n + m) by omega, Function.iterate_add_apply]
            rw [heq1, heq2]
            exact hiter_le p (x n) (x (n + m))
          have hnm_lt : c (x n) (x (n + m)) < δ := ih m hm_lt n hn
          have hmono_p : (φ^[p]) (c (x n) (x (n + m))) ≤ (φ^[p]) δ :=
            hT.1.monotoneOn_iterate p (hc.isSemimetric.nonneg _ _) hδ.le hnm_lt.le
          have h2 : c (x (n + p)) (x (n + p + m)) < η₀ :=
            ((h2_le.trans hmono_p).trans_lt hp).trans_le (min_le_left _ _)
          rw [← Nat.add_assoc]
          exact htri_δ (x n) (x (n + p)) (x (n + p + m)) h1 h2
    refine ⟨N, fun m n hm hmn ↦ ?_⟩
    obtain ⟨km, rfl⟩ : ∃ km : ℕ, m = N + km := ⟨m - N, by omega⟩
    obtain ⟨kn, rfl⟩ : ∃ kn : ℕ, n = N + kn := ⟨n - N, by omega⟩
    have hm_lt : c (x (N + km)) (x N) < δ₀ := by
      rw [hc.isSemimetric.comm]
      exact (hfromN km N le_rfl).trans_le (min_le_left _ _)
    have hn_lt : c (x N) (x (N + kn)) < δ₀ :=
      (hfromN kn N le_rfl).trans_le (min_le_left _ _)
    exact htri_ε (x (N + km)) (x N) (x (N + kn)) hm_lt hn_lt
  obtain ⟨x_star, hx_star⟩ := isSemimetricComplete_iff.mp hcomp x hcauchy
  let _ : TopologicalSpace X := semimetricTopology c
  have _ : T2Space X := t2Space_semimetricTopology hc
  have hx_tend : Tendsto x atTop (𝓝 x_star) :=
    (tendsto_semimetricTopology_iff hc).mpr hx_star
  have hTx_tend : Tendsto (fun n ↦ T (x n)) atTop (𝓝 (T x_star)) :=
    (hT.continuous hc.isSemimetric).continuousAt.tendsto.comp hx_tend
  have hshift_tend : Tendsto (fun n ↦ T (x n)) atTop (𝓝 x_star) := by
    have heq : (fun n ↦ T (x n)) = fun n ↦ x (n + 1) :=
      funext fun n ↦ (Function.iterate_succ_apply' T n x₀).symm
    rw [heq]
    exact (tendsto_add_atTop_iff_nat 1).mpr hx_tend
  have hfix : Function.IsFixedPt T x_star := tendsto_nhds_unique hTx_tend hshift_tend
  refine ⟨x_star, hfix, fun y hy ↦ ?_⟩
  have hconst : Tendsto (fun _ : ℕ ↦ c x_star y) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (hT.1.tendsto_iterate_of_nonneg (hc.isSemimetric.nonneg x_star y))
      (fun _ ↦ hc.isSemimetric.nonneg x_star y) fun n ↦ ?_
    have hfx : (T^[n]) x_star = x_star := hfix.iterate n
    have hfy : (T^[n]) y = y := hy.iterate n
    calc c x_star y = c ((T^[n]) x_star) ((T^[n]) y) := by rw [hfx, hfy]
      _ ≤ (φ^[n]) (c x_star y) := hiter_le n x_star y
  exact (hc.isSemimetric.eq_of_eq_zero
    (tendsto_nhds_unique (tendsto_const_nhds (x := c x_star y)) hconst)).symm

end FixedPoint

/-! ### Positive and sharpness witnesses -/

section Witnesses

/-- The squared Euclidean semimetric `Metric.sqSemimetric` on $\mathbb{R}$ is a normal
semimetric. -/
theorem isNormalSemimetric_sqSemimetric : IsNormalSemimetric sqSemimetric := by
  intro r₁ r₂
  rw [semimetricTriangleModulus_def]
  let M : ℝ := 2 * (max r₁ 0 + max r₂ 0)
  refine lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_top : ENNReal.ofReal M < ⊤)
  refine iSup_le fun x ↦ iSup_le fun y ↦ iSup_le fun z ↦ iSup_le fun hxy ↦ iSup_le fun hyz ↦ ?_
  rw [sqSemimetric_apply] at hxy hyz ⊢
  have h1 : |x - y| ^ 2 ≤ max r₁ 0 := by rw [sq_abs]; exact hxy.trans (le_max_left _ _)
  have h2 : |y - z| ^ 2 ≤ max r₂ 0 := by rw [sq_abs]; exact hyz.trans (le_max_left _ _)
  have h3 : |x - z| ^ 2 ≤ 2 * (|x - y| ^ 2 + |y - z| ^ 2) := by
    have htri : |x - z| ≤ |x - y| + |y - z| := by
      simpa [sub_add_sub_cancel] using abs_add_le (x - y) (y - z)
    nlinarith [abs_nonneg (x - z), abs_nonneg (x - y), abs_nonneg (y - z),
      sq_nonneg (|x - y| - |y - z|)]
  have hle : |x - z| ^ 2 ≤ M := by dsimp [M]; linarith
  rw [sq_abs] at hle
  exact ENNReal.ofReal_le_ofReal hle

/-- `Metric.hubSemimetric` is not normal on $\mathbb{R}$. -/
theorem not_isNormalSemimetric_hubSemimetric : ¬ IsNormalSemimetric hubSemimetric := by
  intro hnorm
  have hfin : semimetricTriangleModulus hubSemimetric 1 1 < ⊤ := hnorm 1 1
  obtain ⟨N, hN⟩ := exists_nat_gt (semimetricTriangleModulus hubSemimetric 1 1).toReal
  let R : ℝ := max 2 (N + 1)
  have hR_ge2 : 2 ≤ R := le_max_left _ _
  have hR_pos : 0 < R := by linarith
  have h1 : hubSemimetric R 0 ≤ 1 := by
    rw [hubSemimetric_apply]
    split_ifs with h0 hcond
    · linarith
    · rw [sub_zero, abs_of_pos hR_pos]
      exact inv_le_one_of_one_le₀ (by linarith)
    · exfalso; refine hcond (Or.inr ⟨rfl, ?_⟩); rw [abs_of_pos hR_pos]; linarith
  have h2 : hubSemimetric 0 (-R) ≤ 1 := by
    rw [hubSemimetric_apply]
    split_ifs with h0 hcond
    · linarith
    · rw [show 0 - -R = R by ring, abs_of_pos hR_pos]
      exact inv_le_one_of_one_le₀ (by linarith)
    · exfalso; refine hcond (Or.inl ⟨rfl, ?_⟩); rw [abs_neg, abs_of_pos hR_pos]; linarith
  have h3 : hubSemimetric R (-R) = 2 * R := by
    rw [hubSemimetric_apply]
    split_ifs with h0 hcond
    · linarith
    · exfalso; rcases hcond with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
    · rw [show R - -R = 2 * R by ring, abs_of_pos (by linarith)]
  have hmod := ofReal_le_semimetricTriangleModulus h1 h2
  have hreal : hubSemimetric R (-R) ≤ (semimetricTriangleModulus hubSemimetric 1 1).toReal :=
    (ENNReal.ofReal_le_iff_le_toReal hfin.ne).mp hmod
  have hR_gt_N : (N : ℝ) < R := lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
  linarith

/-- A discrete regular complete semimetric on $\mathbb{R}$ that fails normality: equal to $0$ on
the diagonal, $1$ between $0$ and any point with $|y| \ge 1$, and $|x - y| + 1$ otherwise. -/
noncomputable def farUnitSemimetric (x y : ℝ) : ℝ :=
  if x = y then 0
  else if (x = 0 ∧ 1 ≤ |y|) ∨ (y = 0 ∧ 1 ≤ |x|) then 1
  else |x - y| + 1

/-- Equational unfolding of `Metric.farUnitSemimetric`. -/
theorem farUnitSemimetric_def (x y : ℝ) :
    farUnitSemimetric x y =
      if x = y then 0
      else if (x = 0 ∧ 1 ≤ |y|) ∨ (y = 0 ∧ 1 ≤ |x|) then 1
      else |x - y| + 1 := rfl

/-- Evaluation lemma for `Metric.farUnitSemimetric`. -/
@[simp, grind =]
theorem farUnitSemimetric_apply (x y : ℝ) :
    farUnitSemimetric x y =
      if x = y then 0
      else if (x = 0 ∧ 1 ≤ |y|) ∨ (y = 0 ∧ 1 ≤ |x|) then 1
      else |x - y| + 1 := rfl

/-- `Metric.farUnitSemimetric` is a genuine semimetric on $\mathbb{R}$. -/
theorem isSemimetric_farUnitSemimetric : IsSemimetric farUnitSemimetric := by
  rw [isSemimetric_iff]
  refine ⟨fun x y ↦ ?_, fun x y ↦ ?_, fun x y ↦ ?_⟩
  · rw [farUnitSemimetric_apply]; split_ifs <;> positivity
  · rw [farUnitSemimetric_apply]
    by_cases hxy : x = y
    · simp [hxy]
    · split_ifs
      · exact ⟨fun h0 ↦ by norm_num at h0, fun h ↦ False.elim (hxy h)⟩
      · exact ⟨fun h0 ↦ by linarith [abs_nonneg (x - y)], fun h ↦ False.elim (hxy h)⟩
  · by_cases hxy : x = y
    · subst hxy; rfl
    · have hyx : y ≠ x := Ne.symm hxy
      simp only [farUnitSemimetric_apply, hxy, hyx, ↓reduceIte, abs_sub_comm x y]
      by_cases hcond : (x = 0 ∧ 1 ≤ |y|) ∨ (y = 0 ∧ 1 ≤ |x|)
      · have hcond' : (y = 0 ∧ 1 ≤ |x|) ∨ (x = 0 ∧ 1 ≤ |y|) := hcond.symm; simp [hcond, hcond']
      · have hcond' : ¬ ((y = 0 ∧ 1 ≤ |x|) ∨ (x = 0 ∧ 1 ≤ |y|)) := fun h ↦ hcond h.symm
        simp [hcond, hcond']

private lemma eq_of_farUnitSemimetric_lt_one {x y : ℝ} (h : farUnitSemimetric x y < 1) : x = y := by
  by_contra hxy
  rw [farUnitSemimetric_apply] at h
  split_ifs at h
  · linarith
  · linarith [abs_nonneg (x - y)]

/-- `Metric.farUnitSemimetric` is a regular semimetric on $\mathbb{R}$. -/
theorem isRegularSemimetric_farUnitSemimetric : IsRegularSemimetric farUnitSemimetric := by
  rw [isRegularSemimetric_iff]
  exact ⟨isSemimetric_farUnitSemimetric, fun ε hε ↦ ⟨1, zero_lt_one, fun x y z hxy hyz ↦ by
    have h1 := eq_of_farUnitSemimetric_lt_one hxy
    have h2 := eq_of_farUnitSemimetric_lt_one hyz
    subst h1 h2
    simpa [isSemimetric_farUnitSemimetric.self x] using hε⟩⟩

/-- `Metric.farUnitSemimetric` is complete on $\mathbb{R}$. -/
theorem isSemimetricComplete_farUnitSemimetric : IsSemimetricComplete farUnitSemimetric := by
  rw [isSemimetricComplete_iff]
  intro u hu
  obtain ⟨N, hN⟩ := isSemimetricCauchy_iff.mp hu 1 zero_lt_one
  refine ⟨u N, tendsto_atTop_nhds.mpr fun U hU hUo ↦ ⟨N, fun n hn ↦ ?_⟩⟩
  have heq : u N = u n := eq_of_farUnitSemimetric_lt_one (hN le_rfl hn)
  rw [← heq, isSemimetric_farUnitSemimetric.self]
  exact hU

/-- `Metric.farUnitSemimetric` is not normal on $\mathbb{R}$, separating complete regular
semimetric spaces from normal semimetric spaces. -/
theorem not_isNormalSemimetric_farUnitSemimetric : ¬ IsNormalSemimetric farUnitSemimetric := by
  intro hnorm
  have hfin : semimetricTriangleModulus farUnitSemimetric 1 1 < ⊤ := hnorm 1 1
  obtain ⟨N, hN⟩ := exists_nat_gt (semimetricTriangleModulus farUnitSemimetric 1 1).toReal
  let R : ℝ := max 2 (N + 1)
  have hR_ge2 : 2 ≤ R := le_max_left _ _
  have hR_pos : 0 < R := by linarith
  have h1 : farUnitSemimetric R 0 ≤ 1 := by
    rw [farUnitSemimetric_apply]
    split_ifs with h0 hcond
    · linarith
    · exact le_rfl
    · exfalso; refine hcond (Or.inr ⟨rfl, ?_⟩); rw [abs_of_pos hR_pos]; linarith
  have h2 : farUnitSemimetric 0 (-R) ≤ 1 := by
    rw [farUnitSemimetric_apply]
    split_ifs with h0 hcond
    · linarith
    · exact le_rfl
    · exfalso; refine hcond (Or.inl ⟨rfl, ?_⟩); rw [abs_neg, abs_of_pos hR_pos]; linarith
  have h3 : farUnitSemimetric R (-R) = 2 * R + 1 := by
    rw [farUnitSemimetric_apply]
    split_ifs with h0 hcond
    · linarith
    · exfalso; rcases hcond with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
    · rw [show R - -R = 2 * R by ring, abs_of_pos (by linarith)]
  have hmod := ofReal_le_semimetricTriangleModulus h1 h2
  have hreal : farUnitSemimetric R (-R) ≤
      (semimetricTriangleModulus farUnitSemimetric 1 1).toReal :=
    (ENNReal.ofReal_le_iff_le_toReal hfin.ne).mp hmod
  have hR_gt_N : (N : ℝ) < R := lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
  linarith

end Witnesses

end Metric
