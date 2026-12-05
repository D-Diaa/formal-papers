module

public import PaperLib.Topology.MetricSpace.WeakMetric

/-!
# Symmetric Premetrics, Directional Continuity, Topology Generation, and Countable Suprema

This module develops symmetric premetrics, pseudometrics, and metric distance functions on top of
`QuasiUniformity.IsPremetric` and `QuasiUniformity.IsQuasiPseudometric`; closed forward balls and
left, right, separate, and joint continuity of premetrics (right-continuity characterization via
open and closed balls, four-way `List.TFAE` equivalence for pseudometrics, and `Homeomorph`
transport); premetric-generated topologies (neighborhood criteria, `Homeomorph` invariance, $T_1$
separation, and Künzi's theorem); and the countable truncated supremum `countableSupPremetric`
together with dyadic scaling `dyadicScalePremetric`.

## Main declarations

- `IsSymmetricPremetric`, `IsPseudometric`, `IsMetricDist`: symmetric premetrics, pseudometrics,
  metric distance functions, `dist` instances, `Metric.symmetrizeDist` bridge, and equivalence
  with symmetric `Metric.IsWeakMetric`.
- `HasClosedBalls`, `IsRightContinuousPremetric`, `IsLeftContinuousPremetric`,
  `IsSeparatelyContinuousPremetric`, `IsContinuousPremetric`: closed balls, directional and joint
  continuity, `isRightContinuousPremetric_iff_hasOpenBalls_and_hasClosedBalls`,
  `IsPseudometric.continuous_tfae`, and `Homeomorph` transport.
- `GeneratesPremetricTopology`, `GeneratesSinglePremetricTopology`,
  `generatesPremetricTopology_iff_forall_nhds`, `generatesSinglePremetricTopology_iff_forall_nhds`,
  `generatesPremetricTopology_congr`,
  `IsQuasiPseudometric.isWeakMetric_iff_t1Space_of_generatesSinglePremetricTopology`,
  `IsPseudometric.isMetricDist_iff_t1Space_of_generatesSinglePremetricTopology`,
  `exists_quasiPseudometric_family_generatesPremetricTopology`: topology generation, $T_1$
  separation, and Künzi's theorem.
- `countableSupPremetric`, `dyadicScalePremetric`: countable truncated supremum and dyadic scaling
  preserving metric axioms, ball regularity, continuity, and single-premetric topology generation.
-/

@[expose] public section

namespace QuasiUniformity

section MetricGeneralizations

variable {X : Type*}

/-- A binary function $d : X \to X \to \mathbb{R}$ is a *symmetric premetric* if it is a
premetric satisfying $d(x, y) = d(y, x)$ for all $x, y \in X$. -/
def IsSymmetricPremetric (d : X → X → ℝ) : Prop := IsPremetric d ∧ ∀ x y, d x y = d y x

lemma isSymmetricPremetric_def (d : X → X → ℝ) :
    IsSymmetricPremetric d = (IsPremetric d ∧ ∀ x y, d x y = d y x) := rfl

@[simp, grind =] lemma isSymmetricPremetric_iff {d : X → X → ℝ} :
    IsSymmetricPremetric d ↔ IsPremetric d ∧ ∀ x y, d x y = d y x := Iff.rfl

lemma IsSymmetricPremetric.isPremetric {d : X → X → ℝ} (hd : IsSymmetricPremetric d) :
    IsPremetric d := hd.1

lemma IsSymmetricPremetric.symm {d : X → X → ℝ} (hd : IsSymmetricPremetric d) (x y : X) :
    d x y = d y x := hd.2 x y

/-- A symmetric premetric coincides with its dual: $d^* = d$. -/
theorem IsSymmetricPremetric.dualPremetric_eq {d : X → X → ℝ} (hd : IsSymmetricPremetric d) :
    dualPremetric d = d := funext fun x ↦ funext fun y ↦ hd.symm y x

/-- A binary function $d : X \to X \to \mathbb{R}$ is a *pseudometric* if it is a symmetric
quasi-pseudometric. -/
def IsPseudometric (d : X → X → ℝ) : Prop := IsQuasiPseudometric d ∧ ∀ x y, d x y = d y x

lemma isPseudometric_def (d : X → X → ℝ) :
    IsPseudometric d = (IsQuasiPseudometric d ∧ ∀ x y, d x y = d y x) := rfl

@[simp, grind =] lemma isPseudometric_iff {d : X → X → ℝ} :
    IsPseudometric d ↔ IsQuasiPseudometric d ∧ ∀ x y, d x y = d y x := Iff.rfl

lemma IsPseudometric.isQuasiPseudometric {d : X → X → ℝ} (hd : IsPseudometric d) :
    IsQuasiPseudometric d := hd.1

lemma IsPseudometric.isSymmetricPremetric {d : X → X → ℝ} (hd : IsPseudometric d) :
    IsSymmetricPremetric d := ⟨hd.1.isPremetric, hd.2⟩

lemma IsPseudometric.symm {d : X → X → ℝ} (hd : IsPseudometric d) (x y : X) :
    d x y = d y x := hd.2 x y

variable (X) in
/-- On any pseudometric space $X$, `dist` is a pseudometric. -/
theorem isPseudometric_dist [PseudoMetricSpace X] : IsPseudometric (dist : X → X → ℝ) :=
  ⟨isQuasiPseudometric_dist X, dist_comm⟩

/-- The symmetrization `Metric.symmetrizeDist d` of any quasi-pseudometric is a pseudometric. -/
theorem isPseudometric_symmetrizeDist {d : X → X → ℝ} (hd : IsQuasiPseudometric d) :
    IsPseudometric (Metric.symmetrizeDist d) :=
  ⟨Metric.isQuasiPseudometric_symmetrizeDist hd, Metric.symmetrizeDist_comm d⟩

/-- A binary function $d : X \to X \to \mathbb{R}$ is a *metric distance function* if it is a
point-separating pseudometric ($d(x, y) = 0 \implies x = y$). -/
def IsMetricDist (d : X → X → ℝ) : Prop := IsPseudometric d ∧ ∀ ⦃x y⦄, d x y = 0 → x = y

lemma isMetricDist_def (d : X → X → ℝ) :
    IsMetricDist d = (IsPseudometric d ∧ ∀ ⦃x y⦄, d x y = 0 → x = y) := rfl

@[simp, grind =] lemma isMetricDist_iff {d : X → X → ℝ} :
    IsMetricDist d ↔ IsPseudometric d ∧ ∀ ⦃x y⦄, d x y = 0 → x = y := Iff.rfl

lemma IsMetricDist.isPseudometric {d : X → X → ℝ} (hd : IsMetricDist d) : IsPseudometric d := hd.1

lemma IsMetricDist.eq_of_eq_zero {d : X → X → ℝ} (hd : IsMetricDist d) {x y : X}
    (h : d x y = 0) : x = y := hd.2 h

lemma IsMetricDist.isWeakMetric {d : X → X → ℝ} (hd : IsMetricDist d) : Metric.IsWeakMetric d :=
  ⟨hd.1.isQuasiPseudometric, hd.2⟩

/-- A binary function is a metric distance function if and only if it is a symmetric weak metric. -/
theorem isMetricDist_iff_isWeakMetric_and_symm {d : X → X → ℝ} :
    IsMetricDist d ↔ Metric.IsWeakMetric d ∧ ∀ x y, d x y = d y x :=
  ⟨fun hd ↦ ⟨hd.isWeakMetric, hd.1.symm⟩, fun ⟨hw, hs⟩ ↦ ⟨⟨hw.isQuasiPseudometric, hs⟩, hw.2⟩⟩

variable (X) in
/-- On any metric space $X$, `dist` is a metric distance function. -/
theorem isMetricDist_dist [MetricSpace X] : IsMetricDist (dist : X → X → ℝ) :=
  ⟨isPseudometric_dist X, fun _ _ h ↦ eq_of_dist_eq_zero h⟩

end MetricGeneralizations

section ClosedBallsAndContinuity

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- On a topological space $X$, $d : X \to X \to \mathbb{R}$ *has closed forward balls* if
$\overline{B}^+_d(x, \varepsilon)$ is closed in $X$ for all $x \in X$ and $\varepsilon > 0$. -/
def HasClosedBalls (d : X → X → ℝ) : Prop :=
  ∀ x : X, ∀ ε : ℝ, 0 < ε → IsClosed (forwardClosedBall d x ε)

lemma hasClosedBalls_def (d : X → X → ℝ) :
    HasClosedBalls d = (∀ x : X, ∀ ε : ℝ, 0 < ε → IsClosed (forwardClosedBall d x ε)) := rfl

@[simp, grind =] lemma hasClosedBalls_iff {d : X → X → ℝ} :
    HasClosedBalls d ↔ ∀ x : X, ∀ ε : ℝ, 0 < ε → IsClosed (forwardClosedBall d x ε) := Iff.rfl

/-- If $d$ has closed forward balls of positive radius, then $\overline{B}^+_d(x, 0)$ is closed. -/
theorem HasClosedBalls.isClosed_forwardClosedBall_zero {d : X → X → ℝ} (hd : HasClosedBalls d)
    (x : X) : IsClosed (forwardClosedBall d x 0) := by
  have heq : forwardClosedBall d x 0 = ⋂ n : ℕ, forwardClosedBall d x (1 / ((n : ℝ) + 1)) := by
    ext y; simp only [mem_forwardClosedBall, Set.mem_iInter]
    refine ⟨fun hy n ↦ hy.trans (by positivity), fun hy ↦ ?_⟩
    by_contra hlt; push Not at hlt
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hlt; linarith [hy n]
  rw [heq]; exact isClosed_iInter fun n ↦ hd x (1 / ((n : ℝ) + 1)) (by positivity)

/-- If $d$ has closed forward balls, then $\overline{B}^+_d(x, \varepsilon)$ is closed for
$\varepsilon \ge 0$. -/
theorem HasClosedBalls.isClosed_forwardClosedBall_of_nonneg {d : X → X → ℝ}
    (hd : HasClosedBalls d) (x : X) {ε : ℝ} (hε : 0 ≤ ε) :
    IsClosed (forwardClosedBall d x ε) :=
  hε.eq_or_lt.elim (fun h ↦ h ▸ hd.isClosed_forwardClosedBall_zero x) (hd x ε)

/-- Right continuity of $d : X \to X \to \mathbb{R}$: $y \mapsto d(x, y)$ is continuous for all
$x \in X$. -/
def IsRightContinuousPremetric (d : X → X → ℝ) : Prop := ∀ x : X, Continuous (fun y ↦ d x y)

lemma isRightContinuousPremetric_def (d : X → X → ℝ) :
    IsRightContinuousPremetric d = (∀ x : X, Continuous (fun y ↦ d x y)) := rfl

@[simp, grind =] lemma isRightContinuousPremetric_iff {d : X → X → ℝ} :
    IsRightContinuousPremetric d ↔ ∀ x : X, Continuous (fun y ↦ d x y) := Iff.rfl

/-- Left continuity of $d : X \to X \to \mathbb{R}$: $x \mapsto d(x, y)$ is continuous for all
$y \in X$. -/
def IsLeftContinuousPremetric (d : X → X → ℝ) : Prop := ∀ y : X, Continuous (fun x ↦ d x y)

lemma isLeftContinuousPremetric_def (d : X → X → ℝ) :
    IsLeftContinuousPremetric d = (∀ y : X, Continuous (fun x ↦ d x y)) := rfl

@[simp, grind =] lemma isLeftContinuousPremetric_iff {d : X → X → ℝ} :
    IsLeftContinuousPremetric d ↔ ∀ y : X, Continuous (fun x ↦ d x y) := Iff.rfl

/-- Separate continuity of $d : X \to X \to \mathbb{R}$: left- and right-continuous. -/
def IsSeparatelyContinuousPremetric (d : X → X → ℝ) : Prop :=
  IsLeftContinuousPremetric d ∧ IsRightContinuousPremetric d

lemma isSeparatelyContinuousPremetric_def (d : X → X → ℝ) :
    IsSeparatelyContinuousPremetric d =
      (IsLeftContinuousPremetric d ∧ IsRightContinuousPremetric d) := rfl

@[simp, grind =] lemma isSeparatelyContinuousPremetric_iff {d : X → X → ℝ} :
    IsSeparatelyContinuousPremetric d ↔
      IsLeftContinuousPremetric d ∧ IsRightContinuousPremetric d := Iff.rfl

/-- Joint continuity of $d : X \to X \to \mathbb{R}$ on $X \times X$. -/
def IsContinuousPremetric (d : X → X → ℝ) : Prop := Continuous (fun p : X × X ↦ d p.1 p.2)

lemma isContinuousPremetric_def (d : X → X → ℝ) :
    IsContinuousPremetric d = Continuous (fun p : X × X ↦ d p.1 p.2) := rfl

@[simp, grind =] lemma isContinuousPremetric_iff {d : X → X → ℝ} :
    IsContinuousPremetric d ↔ Continuous (fun p : X × X ↦ d p.1 p.2) := Iff.rfl

/-- Joint continuity implies separate continuity. -/
theorem IsContinuousPremetric.isSeparatelyContinuousPremetric {d : X → X → ℝ}
    (hd : IsContinuousPremetric d) : IsSeparatelyContinuousPremetric d :=
  ⟨fun _ ↦ hd.comp (continuous_id.prodMk continuous_const),
   fun _ ↦ hd.comp (continuous_const.prodMk continuous_id)⟩

/-- Left continuity of $d$ is equivalent to right continuity of its dual $d^*$. -/
theorem isLeftContinuousPremetric_iff_dualPremetric {d : X → X → ℝ} :
    IsLeftContinuousPremetric d ↔ IsRightContinuousPremetric (dualPremetric d) := Iff.rfl

/-- Every right-continuous function has open forward balls. -/
theorem IsRightContinuousPremetric.hasOpenBalls {d : X → X → ℝ}
    (hd : IsRightContinuousPremetric d) : HasOpenBalls d :=
  hasOpenBalls_iff.mpr fun x _ _ ↦ isOpen_Iio.preimage (hd x)

/-- Every right-continuous function has closed forward balls. -/
theorem IsRightContinuousPremetric.hasClosedBalls {d : X → X → ℝ}
    (hd : IsRightContinuousPremetric d) : HasClosedBalls d :=
  hasClosedBalls_iff.mpr fun x _ _ ↦ isClosed_Iic.preimage (hd x)

/-- A premetric $d$ is right-continuous iff it has both open and closed forward balls. -/
theorem isRightContinuousPremetric_iff_hasOpenBalls_and_hasClosedBalls {d : X → X → ℝ}
    (hd : IsPremetric d) : IsRightContinuousPremetric d ↔ HasOpenBalls d ∧ HasClosedBalls d := by
  refine ⟨fun hrc ↦ ⟨hrc.hasOpenBalls, hrc.hasClosedBalls⟩, fun ⟨hopen, hclosed⟩ x ↦ ?_⟩
  rw [continuous_iff_continuousAt]; intro y; rw [ContinuousAt, tendsto_order]
  refine ⟨fun a ha ↦ ?_, fun b hb ↦
    (hasOpenBalls_iff.mp hopen x b ((hd.nonneg x y).trans_lt hb)).mem_nhds hb⟩
  rcases lt_or_ge a 0 with hneg | hnonneg
  · exact Filter.Eventually.of_forall fun z ↦ hneg.trans_le (hd.nonneg x z)
  · have hopen_gt : IsOpen {z : X | a < d x z} := by
      simpa only [Set.compl_def, mem_forwardClosedBall, not_le] using
        (hclosed.isClosed_forwardClosedBall_of_nonneg x hnonneg).isOpen_compl
    exact hopen_gt.mem_nhds ha

/-- For a pseudometric $d$ on a topological space $X$, joint continuity, left continuity, right
continuity, and openness of forward balls are equivalent. -/
theorem IsPseudometric.continuous_tfae {d : X → X → ℝ} (hd : IsPseudometric d) :
    [IsContinuousPremetric d, IsLeftContinuousPremetric d,
      IsRightContinuousPremetric d, HasOpenBalls d].TFAE := by
  tfae_have 1 → 2 := fun h ↦ h.isSeparatelyContinuousPremetric.1
  tfae_have 2 → 3 := fun h x ↦ by simpa only [hd.symm x] using h x
  tfae_have 3 → 4 := IsRightContinuousPremetric.hasOpenBalls
  tfae_have 4 → 1 := fun hopen ↦ continuous_iff_continuousAt.mpr fun ⟨x₀, y₀⟩ ↦ by
    rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
    have hUV := (hasOpenBalls_iff.mp hopen x₀ (ε / 2) (half_pos hε)).prod
      (hasOpenBalls_iff.mp hopen y₀ (ε / 2) (half_pos hε))
    have hmem : (x₀, y₀) ∈ forwardOpenBall d x₀ (ε / 2) ×ˢ forwardOpenBall d y₀ (ε / 2) := by
      simp [hd.isQuasiPseudometric.isPremetric.self, half_pos hε]
    refine Filter.mem_of_superset (hUV.mem_nhds hmem) fun ⟨x, y⟩ ⟨hx, hy⟩ ↦ ?_
    change dist (d x y) (d x₀ y₀) < ε; rw [Real.dist_eq, abs_lt]
    rw [mem_forwardOpenBall] at hx hy
    have h1 := hd.isQuasiPseudometric.triangle x x₀ y
    have h4 := hd.isQuasiPseudometric.triangle x y y₀
    rw [hd.symm x x₀] at h1; rw [hd.symm y y₀] at h4
    constructor <;> linarith [hd.isQuasiPseudometric.triangle x₀ y₀ y,
      hd.isQuasiPseudometric.triangle x₀ x y₀]
  tfae_finish

/-- A pseudometric is jointly continuous if and only if it has open forward balls. -/
theorem IsPseudometric.isContinuousPremetric_iff_hasOpenBalls {d : X → X → ℝ}
    (hd : IsPseudometric d) : IsContinuousPremetric d ↔ HasOpenBalls d := hd.continuous_tfae.out 1 4

/-- A pseudometric is jointly continuous if and only if it is right-continuous. -/
theorem IsPseudometric.isContinuousPremetric_iff_isRightContinuousPremetric {d : X → X → ℝ}
    (hd : IsPseudometric d) : IsContinuousPremetric d ↔ IsRightContinuousPremetric d :=
  hd.continuous_tfae.out 1 3

/-- A pseudometric is jointly continuous if and only if it is left-continuous. -/
theorem IsPseudometric.isContinuousPremetric_iff_isLeftContinuousPremetric {d : X → X → ℝ}
    (hd : IsPseudometric d) : IsContinuousPremetric d ↔ IsLeftContinuousPremetric d :=
  hd.continuous_tfae.out 1 2

/-- A pseudometric is right-continuous if and only if it has open forward balls. -/
theorem IsPseudometric.isRightContinuousPremetric_iff_hasOpenBalls {d : X → X → ℝ}
    (hd : IsPseudometric d) : IsRightContinuousPremetric d ↔ HasOpenBalls d :=
  hd.continuous_tfae.out 3 4

/-- Transport of `HasOpenBalls` along a homeomorphism. -/
theorem hasOpenBalls_comp_homeomorph_iff (e : X ≃ₜ Y) {d : Y → Y → ℝ} :
    HasOpenBalls (fun x₁ x₂ ↦ d (e x₁) (e x₂)) ↔ HasOpenBalls d :=
  ⟨fun h y ε hε ↦ (show forwardOpenBall d y ε =
      e.symm ⁻¹' forwardOpenBall (fun x₁ x₂ ↦ d (e x₁) (e x₂)) (e.symm y) ε by ext z; simp) ▸
      e.symm.isOpen_preimage.mpr (hasOpenBalls_iff.mp h (e.symm y) ε hε),
   fun h x ε hε ↦ e.isOpen_preimage.mpr (hasOpenBalls_iff.mp h (e x) ε hε)⟩

/-- Transport of `HasClosedBalls` along a homeomorphism. -/
theorem hasClosedBalls_comp_homeomorph_iff (e : X ≃ₜ Y) {d : Y → Y → ℝ} :
    HasClosedBalls (fun x₁ x₂ ↦ d (e x₁) (e x₂)) ↔ HasClosedBalls d :=
  ⟨fun h y ε hε ↦ (show forwardClosedBall d y ε =
      e.symm ⁻¹' forwardClosedBall (fun x₁ x₂ ↦ d (e x₁) (e x₂)) (e.symm y) ε by ext z; simp) ▸
      e.symm.isClosed_preimage.mpr (hasClosedBalls_iff.mp h (e.symm y) ε hε),
   fun h x ε hε ↦ e.isClosed_preimage.mpr (hasClosedBalls_iff.mp h (e x) ε hε)⟩

/-- Transport of `IsRightContinuousPremetric` along a homeomorphism. -/
theorem isRightContinuousPremetric_comp_homeomorph_iff (e : X ≃ₜ Y) {d : Y → Y → ℝ} :
    IsRightContinuousPremetric (fun x₁ x₂ ↦ d (e x₁) (e x₂)) ↔ IsRightContinuousPremetric d :=
  ⟨fun h y ↦ (show (fun z ↦ d y z) = (fun x₂ ↦ d (e (e.symm y)) (e x₂)) ∘ e.symm by ext z; simp) ▸
      (h (e.symm y)).comp e.symm.continuous,
   fun h x ↦ (h (e x)).comp e.continuous⟩

/-- Transport of `IsLeftContinuousPremetric` along a homeomorphism. -/
theorem isLeftContinuousPremetric_comp_homeomorph_iff (e : X ≃ₜ Y) {d : Y → Y → ℝ} :
    IsLeftContinuousPremetric (fun x₁ x₂ ↦ d (e x₁) (e x₂)) ↔ IsLeftContinuousPremetric d :=
  isRightContinuousPremetric_comp_homeomorph_iff e (d := dualPremetric d)

/-- Transport of `IsSeparatelyContinuousPremetric` along a homeomorphism. -/
theorem isSeparatelyContinuousPremetric_comp_homeomorph_iff (e : X ≃ₜ Y) {d : Y → Y → ℝ} :
    IsSeparatelyContinuousPremetric (fun x₁ x₂ ↦ d (e x₁) (e x₂)) ↔
      IsSeparatelyContinuousPremetric d :=
  and_congr (isLeftContinuousPremetric_comp_homeomorph_iff e)
    (isRightContinuousPremetric_comp_homeomorph_iff e)

/-- Transport of `IsContinuousPremetric` along a homeomorphism. -/
theorem isContinuousPremetric_comp_homeomorph_iff (e : X ≃ₜ Y) {d : Y → Y → ℝ} :
    IsContinuousPremetric (fun x₁ x₂ ↦ d (e x₁) (e x₂)) ↔ IsContinuousPremetric d :=
  ⟨fun h ↦ isContinuousPremetric_iff.mpr <| (show (fun q : Y × Y ↦ d q.1 q.2) =
      (fun p : X × X ↦ d (e p.1) (e p.2)) ∘ (e.symm.prodCongr e.symm) by ext ⟨_, _⟩; simp) ▸
      h.comp (e.symm.prodCongr e.symm).continuous,
   fun h ↦ h.comp (e.prodCongr e).continuous⟩

end ClosedBallsAndContinuity

section TopologyGeneration

variable {X Y : Type*}

/-- A family $\mathcal{D}$ of binary functions on $(X, \tau)$ *generates the topology* if $\tau$ is
generated by the subbase $\{B^+_d(x, \varepsilon) \mid d \in \mathcal{D},\ x \in X,\
\varepsilon > 0\}$. -/
def GeneratesPremetricTopology [TopologicalSpace X] (𝒟 : Set (X → X → ℝ)) : Prop :=
  ‹TopologicalSpace X› =
    TopologicalSpace.generateFrom
      {U : Set X | ∃ d ∈ 𝒟, ∃ x : X, ∃ ε : ℝ, 0 < ε ∧ U = forwardOpenBall d x ε}

lemma generatesPremetricTopology_def [TopologicalSpace X] (𝒟 : Set (X → X → ℝ)) :
    GeneratesPremetricTopology 𝒟 =
      (‹TopologicalSpace X› =
        TopologicalSpace.generateFrom
          {U : Set X | ∃ d ∈ 𝒟, ∃ x : X, ∃ ε : ℝ, 0 < ε ∧ U = forwardOpenBall d x ε}) := rfl

@[simp, grind =] lemma generatesPremetricTopology_iff [TopologicalSpace X] {𝒟 : Set (X → X → ℝ)} :
    GeneratesPremetricTopology 𝒟 ↔
      ‹TopologicalSpace X› =
        TopologicalSpace.generateFrom
          {U : Set X | ∃ d ∈ 𝒟, ∃ x : X, ∃ ε : ℝ, 0 < ε ∧ U = forwardOpenBall d x ε} := Iff.rfl

/-- A single function $d$ on $(X, \tau)$ *generates the topology* if $\{d\}$ generates $\tau$. -/
def GeneratesSinglePremetricTopology [TopologicalSpace X] (d : X → X → ℝ) : Prop :=
  GeneratesPremetricTopology ({d} : Set (X → X → ℝ))

lemma generatesSinglePremetricTopology_def [TopologicalSpace X] (d : X → X → ℝ) :
    GeneratesSinglePremetricTopology d = GeneratesPremetricTopology ({d} : Set (X → X → ℝ)) := rfl

@[simp, grind =] lemma generatesSinglePremetricTopology_iff [TopologicalSpace X] {d : X → X → ℝ} :
    GeneratesSinglePremetricTopology d ↔ GeneratesPremetricTopology ({d} : Set (X → X → ℝ)) :=
  Iff.rfl

/-- Every member of a topology-generating family has open forward balls. -/
theorem GeneratesPremetricTopology.hasOpenBalls [TopologicalSpace X] {𝒟 : Set (X → X → ℝ)}
    (h𝒟 : GeneratesPremetricTopology 𝒟) {d : X → X → ℝ} (hd : d ∈ 𝒟) : HasOpenBalls d :=
  hasOpenBalls_iff.mpr fun x ε hε ↦ by
    rw [generatesPremetricTopology_iff.mp h𝒟]
    exact TopologicalSpace.isOpen_generateFrom_of_mem ⟨d, hd, x, ε, hε, rfl⟩

/-- Sufficient neighborhood criterion for a family of premetrics with open balls to generate the
topology of $X$. -/
theorem generatesPremetricTopology_of_forall_nhds [TopologicalSpace X] {𝒟 : Set (X → X → ℝ)}
    (hpre : ∀ d ∈ 𝒟, IsPremetric d) (hopen : ∀ d ∈ 𝒟, HasOpenBalls d)
    (hnhds : ∀ x : X, ∀ V ∈ nhds x,
      ∃ F : Set (X → X → ℝ), F ⊆ 𝒟 ∧ F.Finite ∧ ∃ ε : ℝ, 0 < ε ∧
        (⋂ d ∈ F, forwardOpenBall d x ε) ⊆ V) :
    GeneratesPremetricTopology 𝒟 := by
  let 𝒮 : Set (Set X) :=
    {U : Set X | ∃ d ∈ 𝒟, ∃ x : X, ∃ ε : ℝ, 0 < ε ∧ U = forwardOpenBall d x ε}
  refine le_antisymm ?_ fun W hW ↦
    (@isOpen_iff_forall_mem_open X (TopologicalSpace.generateFrom 𝒮) W).mpr fun x hx ↦ ?_
  · rw [TopologicalSpace.le_generateFrom_iff_subset_isOpen]
    rintro U ⟨d, hd, x, ε, hε, rfl⟩; exact hasOpenBalls_iff.mp (hopen d hd) x ε hε
  · obtain ⟨F, hF𝒟, hFfin, ε, hε, hsub⟩ := hnhds x W (hW.mem_nhds hx)
    refine ⟨⋂ d ∈ F, forwardOpenBall d x ε, hsub,
      @Set.Finite.isOpen_biInter X (X → X → ℝ) (TopologicalSpace.generateFrom 𝒮) F
        (fun d ↦ forwardOpenBall d x ε) hFfin fun d hdF ↦
        TopologicalSpace.isOpen_generateFrom_of_mem ⟨d, hF𝒟 hdF, x, ε, hε, rfl⟩,
      Set.mem_iInter₂.mpr fun d hdF ↦ by
        simpa only [mem_forwardOpenBall, (hpre d (hF𝒟 hdF)).self x] using hε⟩

/-- Neighborhood characterization of topology generation by a family of quasi-pseudometrics with
open forward balls. -/
theorem generatesPremetricTopology_iff_forall_nhds [TopologicalSpace X] {𝒟 : Set (X → X → ℝ)}
    (hqp : ∀ d ∈ 𝒟, IsQuasiPseudometric d) (hopen : ∀ d ∈ 𝒟, HasOpenBalls d) :
    GeneratesPremetricTopology 𝒟 ↔
      ∀ x : X, ∀ V ∈ nhds x,
        ∃ F : Set (X → X → ℝ), F ⊆ 𝒟 ∧ F.Finite ∧ ∃ ε : ℝ, 0 < ε ∧
          (⋂ d ∈ F, forwardOpenBall d x ε) ⊆ V := by
  refine ⟨fun hgen x V hV ↦ ?_,
    generatesPremetricTopology_of_forall_nhds (fun d hd ↦ (hqp d hd).isPremetric) hopen⟩
  have hbasis := TopologicalSpace.isTopologicalBasis_of_subbasis
    (generatesPremetricTopology_iff.mp hgen)
  obtain ⟨W, hWV, hWopen, hxW⟩ := mem_nhds_iff.mp hV
  obtain ⟨_, ⟨t, ⟨htfin, ht𝒮⟩, rfl⟩, hxt, htW⟩ := hbasis.isOpen_iff.mp hWopen x hxW
  suffices h : ∃ F : Set (X → X → ℝ), F ⊆ 𝒟 ∧ F.Finite ∧ ∃ ε : ℝ, 0 < ε ∧
      (⋂ d ∈ F, forwardOpenBall d x ε) ⊆ ⋂₀ t by
    obtain ⟨F, hF𝒟, hFfin, ε, hε, hFsub⟩ := h
    exact ⟨F, hF𝒟, hFfin, ε, hε, hFsub.trans (htW.trans hWV)⟩
  clear htW hWV hWopen hxW W hV V
  induction t, htfin using Set.Finite.induction_on with
  | empty => exact ⟨∅, Set.empty_subset 𝒟, Set.finite_empty, 1, zero_lt_one, by simp⟩
  | @insert U t' _ _ ih =>
    obtain ⟨d, hd𝒟, z, r, _, rfl⟩ := ht𝒮 (Set.mem_insert U t')
    have hxU : x ∈ forwardOpenBall d z r := hxt _ (Set.mem_insert _ t')
    obtain ⟨F', hF'𝒟, hF'fin, ε', hε', hF'sub⟩ := ih ((Set.subset_insert _ t').trans ht𝒮)
      (Set.mem_sInter.mpr fun S hS ↦ hxt S (Set.mem_insert_of_mem _ hS))
    refine ⟨insert d F', Set.insert_subset hd𝒟 hF'𝒟, hF'fin.insert d,
      min (r - d z x) ε', lt_min (sub_pos.mpr (mem_forwardOpenBall.mp hxU)) hε', fun y hy ↦ ?_⟩
    rw [Set.sInter_insert]
    refine ⟨?_, hF'sub (Set.mem_iInter₂.mpr fun d' hd' ↦ mem_forwardOpenBall.mpr
      (lt_of_lt_of_le (mem_forwardOpenBall.mp (Set.mem_iInter₂.mp hy d'
        (Set.mem_insert_of_mem d hd'))) (min_le_right _ _)))⟩
    have hxy := mem_forwardOpenBall.mp (Set.mem_iInter₂.mp hy d (Set.mem_insert d F'))
    have htri := (hqp d hd𝒟).triangle z x y
    exact mem_forwardOpenBall.mpr (by linarith [min_le_left (r - d z x) ε'])

/-- Neighborhood characterization of topology generation by a single quasi-pseudometric with open
forward balls. -/
theorem generatesSinglePremetricTopology_iff_forall_nhds [TopologicalSpace X] {d : X → X → ℝ}
    (hd : IsQuasiPseudometric d) (hopen : HasOpenBalls d) :
    GeneratesSinglePremetricTopology d ↔
      ∀ x : X, ∀ V ∈ nhds x, ∃ ε : ℝ, 0 < ε ∧ forwardOpenBall d x ε ⊆ V := by
  rw [generatesSinglePremetricTopology_iff,
    generatesPremetricTopology_iff_forall_nhds
      (fun _ hd' ↦ (Set.mem_singleton_iff.mp hd') ▸ hd)
      (fun _ hd' ↦ (Set.mem_singleton_iff.mp hd') ▸ hopen)]
  refine ⟨fun h x V hV ↦ ?_, fun h x V hV ↦ ?_⟩
  · obtain ⟨F, hFsub, -, ε, hε, hsub⟩ := h x V hV
    exact ⟨ε, hε, fun y hy ↦ hsub (Set.mem_iInter₂.mpr fun d' hd' ↦ by
      rwa [Set.mem_singleton_iff.mp (hFsub hd')])⟩
  · obtain ⟨ε, hε, hsub⟩ := h x V hV
    exact ⟨{d}, Set.Subset.rfl, Set.finite_singleton d, ε, hε, by simpa using hsub⟩

/-- A quasi-pseudometric generates the topology of $X$ iff that topology equals
`Metric.weakMetricTopology d`. -/
theorem generatesSinglePremetricTopology_iff_eq_weakMetricTopology [t : TopologicalSpace X]
    {d : X → X → ℝ} (hd : IsQuasiPseudometric d) :
    GeneratesSinglePremetricTopology d ↔ t = Metric.weakMetricTopology d := by
  constructor
  · intro hgen
    have hopen := hgen.hasOpenBalls (Set.mem_singleton d)
    have hnhds := (generatesSinglePremetricTopology_iff_forall_nhds hd hopen).mp hgen
    ext s; rw [Metric.isOpen_weakMetricTopology_iff, isOpen_iff_mem_nhds]
    refine ⟨fun hs x hx ↦ hnhds x s (hs x hx), fun hs x hx ↦ ?_⟩
    obtain ⟨r, hr, hsub⟩ := hs x hx
    exact Filter.mem_of_superset ((hasOpenBalls_iff.mp hopen x r hr).mem_nhds
      (by simpa only [mem_forwardOpenBall, hd.isPremetric.self x] using hr)) hsub
  · intro ht; subst ht
    exact (@generatesSinglePremetricTopology_iff_forall_nhds X (Metric.weakMetricTopology d) d hd
      (Metric.hasOpenBalls_weakMetricTopology hd)).mpr fun _ _ hV ↦
      (Metric.mem_nhds_weakMetricTopology_iff hd).mp hV

/-- On any pseudometric space $X$, `dist` generates the topology as a single premetric. -/
theorem generatesSinglePremetricTopology_dist [PseudoMetricSpace X] :
    GeneratesSinglePremetricTopology (dist : X → X → ℝ) :=
  (generatesSinglePremetricTopology_iff_eq_weakMetricTopology (isQuasiPseudometric_dist X)).mpr
    Metric.weakMetricTopology_dist.symm

private lemma generatesPremetricTopology_pullback [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) {𝒟 : Set (Y → Y → ℝ)} (h𝒟 : GeneratesPremetricTopology 𝒟) :
    GeneratesPremetricTopology ((fun d x₁ x₂ ↦ d (e x₁) (e x₂)) '' 𝒟) := by
  let 𝒮Y : Set (Set Y) :=
    {V : Set Y | ∃ d ∈ 𝒟, ∃ y : Y, ∃ ε : ℝ, 0 < ε ∧ V = forwardOpenBall d y ε}
  let 𝒮X : Set (Set X) :=
    {U : Set X | ∃ d' ∈ (fun d x₁ x₂ ↦ d (e x₁) (e x₂)) '' 𝒟,
      ∃ x : X, ∃ ε : ℝ, 0 < ε ∧ U = forwardOpenBall d' x ε}
  refine le_antisymm ?_ fun U hU ↦ ?_
  · rw [TopologicalSpace.le_generateFrom_iff_subset_isOpen]
    rintro U ⟨_, ⟨d, hd, rfl⟩, x, ε, hε, rfl⟩
    exact (hasOpenBalls_iff.mp (h𝒟.hasOpenBalls hd) (e x) ε hε).preimage e.continuous
  · have hpre : ∀ V : Set Y, TopologicalSpace.GenerateOpen 𝒮Y V →
        TopologicalSpace.GenerateOpen 𝒮X (e ⁻¹' V) := fun V hV ↦ by
      induction hV with
      | basic V hV =>
        obtain ⟨d, hd, y, ε, hε, rfl⟩ := hV
        exact TopologicalSpace.GenerateOpen.basic _
          ⟨_, ⟨d, hd, rfl⟩, e.symm y, ε, hε, by ext x; simp [mem_forwardOpenBall]⟩
      | univ => simpa only [Set.preimage_univ] using TopologicalSpace.GenerateOpen.univ
      | inter _ _ _ _ ih₁ ih₂ => exact TopologicalSpace.GenerateOpen.inter _ _ ih₁ ih₂
      | sUnion S _ ih =>
        rw [Set.preimage_sUnion, ← Set.sUnion_image]
        exact TopologicalSpace.GenerateOpen.sUnion _ fun _ ⟨s, hs, hEq⟩ ↦ hEq ▸ ih s hs
    have hgenV : TopologicalSpace.GenerateOpen 𝒮Y (e.symm ⁻¹' U) :=
      (generatesPremetricTopology_iff.mp h𝒟) ▸ hU.preimage e.symm.continuous
    have heq : e ⁻¹' (e.symm ⁻¹' U) = U := by ext x; simp
    exact heq ▸ hpre _ hgenV

/-- Transport of `GeneratesPremetricTopology` along a homeomorphism. -/
theorem generatesPremetricTopology_congr [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (𝒟 : Set (Y → Y → ℝ)) :
    GeneratesPremetricTopology ((fun d x₁ x₂ ↦ d (e x₁) (e x₂)) '' 𝒟) ↔
      GeneratesPremetricTopology 𝒟 := by
  refine ⟨fun hX ↦ ?_, generatesPremetricTopology_pullback e⟩
  have h := generatesPremetricTopology_pullback e.symm hX
  have heq : (fun d y₁ y₂ ↦ d (e.symm y₁) (e.symm y₂)) ''
      ((fun d x₁ x₂ ↦ d (e x₁) (e x₂)) '' 𝒟) = 𝒟 := by
    ext d; simp only [Set.mem_image]
    refine ⟨?_, fun hd ↦ ⟨_, ⟨d, hd, rfl⟩, by ext y₁ y₂; simp⟩⟩
    rintro ⟨_, ⟨d', hd', rfl⟩, rfl⟩; convert hd' using 1; ext y₁ y₂; simp
  rwa [heq] at h

/-- Transport of `GeneratesSinglePremetricTopology` along a homeomorphism. -/
theorem generatesSinglePremetricTopology_congr [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (d : Y → Y → ℝ) :
    GeneratesSinglePremetricTopology (fun x₁ x₂ ↦ d (e x₁) (e x₂)) ↔
      GeneratesSinglePremetricTopology d := by
  simpa only [generatesSinglePremetricTopology_iff, Set.image_singleton] using
    generatesPremetricTopology_congr e {d}

/-- When a quasi-pseudometric $d$ generates the topology of $X$, $d$ is a weak metric iff $X$ is
$T_1$. -/
theorem IsQuasiPseudometric.isWeakMetric_iff_t1Space_of_generatesSinglePremetricTopology
    [TopologicalSpace X] {d : X → X → ℝ} (hd : IsQuasiPseudometric d)
    (hgen : GeneratesSinglePremetricTopology d) :
    Metric.IsWeakMetric d ↔ T1Space X := by
  have hopen := hgen.hasOpenBalls (Set.mem_singleton d)
  have hnhds := (generatesSinglePremetricTopology_iff_forall_nhds hd hopen).mp hgen
  refine ⟨fun hweak ↦ t1Space_iff_exists_open.mpr fun x y hxy ↦ ?_, fun ht1 ↦ ⟨hd, fun x y h0 ↦ ?_⟩⟩
  · have hpos := hweak.pos_of_ne hxy
    exact ⟨forwardOpenBall d x (d x y), hasOpenBalls_iff.mp hopen x (d x y) hpos,
      by simpa only [mem_forwardOpenBall, hd.isPremetric.self x] using hpos,
      by simp only [mem_forwardOpenBall, lt_self_iff_false, not_false_eq_true]⟩
  · by_contra hne
    have hmem : ({y}ᶜ : Set X) ∈ nhds x :=
      (@isClosed_singleton X _ ht1 y).isOpen_compl.mem_nhds hne
    obtain ⟨ε, hε, hsub⟩ := hnhds x ({y}ᶜ) hmem
    exact hsub (by simpa only [mem_forwardOpenBall, h0] using hε) rfl

/-- When a pseudometric $d$ generates the topology of $X$, $d$ is a metric distance function iff
$X$ is $T_1$. -/
theorem IsPseudometric.isMetricDist_iff_t1Space_of_generatesSinglePremetricTopology
    [TopologicalSpace X] {d : X → X → ℝ} (hd : IsPseudometric d)
    (hgen : GeneratesSinglePremetricTopology d) :
    IsMetricDist d ↔ T1Space X := by
  rw [isMetricDist_iff_isWeakMetric_and_symm, and_iff_left hd.symm]
  exact hd.isQuasiPseudometric.isWeakMetric_iff_t1Space_of_generatesSinglePremetricTopology hgen

private noncomputable def pervinIndicatorQP (U : Set X) (x y : X) : ℝ :=
  by classical exact if x ∈ U ∧ y ∉ U then 1 else 0

private lemma isQuasiPseudometric_pervinIndicatorQP (U : Set X) :
    IsQuasiPseudometric (pervinIndicatorQP U) := by
  classical
  refine ⟨⟨fun _ _ ↦ by dsimp [pervinIndicatorQP]; split_ifs <;> norm_num,
    fun _ ↦ by simp [pervinIndicatorQP]⟩, fun x y z ↦ ?_⟩
  dsimp [pervinIndicatorQP]; by_cases hy : y ∈ U <;> split_ifs <;> simp_all

private lemma hasOpenBalls_pervinIndicatorQP [TopologicalSpace X] {U : Set X} (hU : IsOpen U) :
    HasOpenBalls (pervinIndicatorQP U) := by
  classical
  refine hasOpenBalls_iff.mpr fun x ε hε ↦ ?_
  by_cases h : ε ≤ 1 ∧ x ∈ U
  · have : forwardOpenBall (pervinIndicatorQP U) x ε = U := by
      ext y; simp only [mem_forwardOpenBall, pervinIndicatorQP, h.2, true_and]
      by_cases hy : y ∈ U <;> simp [hy, hε, not_lt.mpr h.1]
    rw [this]; exact hU
  · have : forwardOpenBall (pervinIndicatorQP U) x ε = Set.univ := by
      ext y; simp only [mem_forwardOpenBall, Set.mem_univ, iff_true, pervinIndicatorQP]
      push Not at h; split_ifs with hxy <;> [exact lt_of_not_ge fun hle ↦ h hle hxy.1; exact hε]
    rw [this]; exact isOpen_univ

/-- Künzi's theorem: every topological space $(X, \tau)$ is generated by a family of
quasi-pseudometrics on $X$. -/
theorem exists_quasiPseudometric_family_generatesPremetricTopology (X : Type*)
    [TopologicalSpace X] :
    ∃ 𝒟 : Set (X → X → ℝ), (∀ d ∈ 𝒟, IsQuasiPseudometric d) ∧ GeneratesPremetricTopology 𝒟 := by
  let 𝒟 : Set (X → X → ℝ) := {d | ∃ U : Set X, IsOpen U ∧ d = pervinIndicatorQP U}
  have hqp : ∀ d ∈ 𝒟, IsQuasiPseudometric d := fun _ ⟨U, _, h⟩ ↦
    h ▸ isQuasiPseudometric_pervinIndicatorQP U
  refine ⟨𝒟, hqp, generatesPremetricTopology_of_forall_nhds (fun d hd ↦ (hqp d hd).isPremetric)
    (fun _ ⟨_, hU, h⟩ ↦ h ▸ hasOpenBalls_pervinIndicatorQP hU) fun x V hV ↦ ?_⟩
  obtain ⟨U, hUV, hUopen, hxU⟩ := mem_nhds_iff.mp hV
  refine ⟨{pervinIndicatorQP U}, Set.singleton_subset_iff.mpr ⟨U, hUopen, rfl⟩,
    Set.finite_singleton _, 1 / 2, by norm_num, fun y hy ↦ hUV ?_⟩
  have hlt := mem_forwardOpenBall.mp (Set.mem_iInter₂.mp hy (pervinIndicatorQP U) rfl)
  by_contra hyU; have h1 : pervinIndicatorQP U x y = 1 := by simp [pervinIndicatorQP, hxU, hyU]
  linarith

end TopologyGeneration

section CountableSupAndDyadicScale

variable {X : Type*}

/-- The countable truncated supremum
$d(x, y) = \sup_{n \in \mathbb{N}} \min\bigl(d_n(x, y),\, 2^{-(n+1)}\bigr)$ of a sequence of
binary functions $d_n : X \to X \to \mathbb{R}$. -/
noncomputable def countableSupPremetric (seq : ℕ → X → X → ℝ) (x y : X) : ℝ :=
  ⨆ n : ℕ, min (seq n x y) ((1 : ℝ) / (2 : ℝ) ^ (n + 1))

lemma countableSupPremetric_def (seq : ℕ → X → X → ℝ) (x y : X) :
    countableSupPremetric seq x y = ⨆ n : ℕ, min (seq n x y) ((1 : ℝ) / (2 : ℝ) ^ (n + 1)) := rfl

private lemma inv_two_pow_succ_antitone {m n : ℕ} (hmn : m ≤ n) :
    (1 : ℝ) / (2 : ℝ) ^ (n + 1) ≤ (1 : ℝ) / (2 : ℝ) ^ (m + 1) :=
  one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (Nat.succ_le_succ hmn))

private lemma exists_inv_two_pow_succ_lt {r : ℝ} (hr : 0 < r) :
    ∃ N : ℕ, (1 : ℝ) / (2 : ℝ) ^ (N + 1) < r := by
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hr
  exact ⟨N, lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity)
    (by exact_mod_cast (Nat.lt_two_pow_self (n := N + 1)).le)) hN⟩

/-- The sequence $n \mapsto \min(d_n(x, y), 2^{-(n+1)})$ is bounded above (by $1/2$). -/
theorem bddAbove_range_min_inv_two_pow (seq : ℕ → X → X → ℝ) (x y : X) :
    BddAbove (Set.range fun n : ℕ ↦ min (seq n x y) ((1 : ℝ) / (2 : ℝ) ^ (n + 1))) :=
  ⟨1 / 2, fun _ ⟨n, h⟩ ↦ h ▸ (min_le_right _ _).trans
    (by simpa using inv_two_pow_succ_antitone (Nat.zero_le n))⟩

/-- Each truncated term is bounded above by `countableSupPremetric seq x y`. -/
theorem min_le_countableSupPremetric (seq : ℕ → X → X → ℝ) (n : ℕ) (x y : X) :
    min (seq n x y) ((1 : ℝ) / (2 : ℝ) ^ (n + 1)) ≤ countableSupPremetric seq x y :=
  le_ciSup (bddAbove_range_min_inv_two_pow seq x y) n

/-- Nonnegativity of `countableSupPremetric` when every term $d_n$ is nonnegative. -/
theorem countableSupPremetric_nonneg {seq : ℕ → X → X → ℝ} (hnonneg : ∀ n x y, 0 ≤ seq n x y)
    (x y : X) : 0 ≤ countableSupPremetric seq x y :=
  (le_min (hnonneg 0 x y) (by positivity)).trans (min_le_countableSupPremetric seq 0 x y)

/-- Uniform upper bound `countableSupPremetric seq x y ≤ 1 / 2`. -/
theorem countableSupPremetric_le_one_half (seq : ℕ → X → X → ℝ) (x y : X) :
    countableSupPremetric seq x y ≤ 1 / 2 :=
  ciSup_le fun n ↦ (min_le_right _ _).trans
    (by simpa using inv_two_pow_succ_antitone (Nat.zero_le n))

/-- Range inclusion `countableSupPremetric seq x y ∈ [0, 1 / 2]` for nonnegative sequences. -/
theorem countableSupPremetric_mem_Icc {seq : ℕ → X → X → ℝ} (hnonneg : ∀ n x y, 0 ≤ seq n x y)
    (x y : X) : countableSupPremetric seq x y ∈ Set.Icc (0 : ℝ) (1 / 2) :=
  ⟨countableSupPremetric_nonneg hnonneg x y, countableSupPremetric_le_one_half seq x y⟩

/-- Upper-bound characterization for `countableSupPremetric`. -/
theorem countableSupPremetric_le_iff {seq : ℕ → X → X → ℝ} {x y : X} {r : ℝ} :
    countableSupPremetric seq x y ≤ r ↔
      ∀ n : ℕ, min (seq n x y) ((1 : ℝ) / (2 : ℝ) ^ (n + 1)) ≤ r :=
  ciSup_le_iff (bddAbove_range_min_inv_two_pow seq x y)

/-- Strict upper-bound characterization for `countableSupPremetric` at any threshold $r > 0$. -/
theorem countableSupPremetric_lt_iff {seq : ℕ → X → X → ℝ} {x y : X} {r : ℝ} (hr : 0 < r) :
    countableSupPremetric seq x y < r ↔
      ∀ n : ℕ, min (seq n x y) ((1 : ℝ) / (2 : ℝ) ^ (n + 1)) < r := by
  refine ⟨fun h n ↦ lt_of_le_of_lt (min_le_countableSupPremetric seq n x y) h, fun h ↦ ?_⟩
  obtain ⟨N, hN⟩ := exists_inv_two_pow_succ_lt hr
  let S : Finset ℝ := insert ((1 : ℝ) / (2 : ℝ) ^ (N + 1))
    ((Finset.range N).image fun n ↦ min (seq n x y) ((1 : ℝ) / (2 : ℝ) ^ (n + 1)))
  have hSlt : S.max' (Finset.insert_nonempty _ _) < r :=
    (Finset.max'_lt_iff S _).mpr fun a ha ↦ (Finset.mem_insert.mp ha).elim (fun h' ↦ h' ▸ hN)
      fun hmem ↦ let ⟨n, _, hn⟩ := Finset.mem_image.mp hmem; hn ▸ h n
  refine lt_of_le_of_lt (countableSupPremetric_le_iff.mpr fun n ↦ (lt_or_ge n N).elim
    (fun hlt ↦ Finset.le_max' S _ (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hlt))))
    fun hge ↦ ((min_le_right _ _).trans (inv_two_pow_succ_antitone hge)).trans
      (Finset.le_max' S _ (Finset.mem_insert_self _ _))) hSlt

private lemma countableSupPremetric_lt_iff_finset {seq : ℕ → X → X → ℝ} {x y : X} {r : ℝ}
    (hr : 0 < r) {N : ℕ} (hN : (1 : ℝ) / (2 : ℝ) ^ (N + 1) < r) :
    countableSupPremetric seq x y < r ↔
      ∀ n ∈ (Finset.range N).filter (fun n ↦ r ≤ (1 : ℝ) / (2 : ℝ) ^ (n + 1)),
        seq n x y < r := by
  rw [countableSupPremetric_lt_iff hr]
  refine ⟨fun h n hn ↦ (min_lt_iff.mp (h n)).resolve_right
    (not_lt_of_ge (Finset.mem_filter.mp hn).2), fun h n ↦ ?_⟩
  rcases lt_or_ge ((1 : ℝ) / (2 : ℝ) ^ (n + 1)) r with hlt | hge
  · exact min_lt_of_right_lt hlt
  · have hnN : n < N := by
      by_contra hgeN; push Not at hgeN; linarith [inv_two_pow_succ_antitone hgeN]
    exact min_lt_of_left_lt (h n (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hnN, hge⟩))

/-- `countableSupPremetric` preserves `IsPremetric`. -/
theorem isPremetric_countableSupPremetric {seq : ℕ → X → X → ℝ}
    (hseq : ∀ n, IsPremetric (seq n)) : IsPremetric (countableSupPremetric seq) :=
  ⟨countableSupPremetric_nonneg fun n x y ↦ (hseq n).nonneg x y, fun x ↦ le_antisymm
    (countableSupPremetric_le_iff.mpr fun n ↦ (min_le_left _ _).trans ((hseq n).self x).le)
    (countableSupPremetric_nonneg (fun n x y ↦ (hseq n).nonneg x y) x x)⟩

/-- `countableSupPremetric` preserves `IsQuasiPseudometric`. -/
theorem isQuasiPseudometric_countableSupPremetric {seq : ℕ → X → X → ℝ}
    (hseq : ∀ n, IsQuasiPseudometric (seq n)) :
    IsQuasiPseudometric (countableSupPremetric seq) :=
  ⟨isPremetric_countableSupPremetric fun n ↦ (hseq n).isPremetric, fun x y z ↦
    countableSupPremetric_le_iff.mpr fun n ↦ by
      set c : ℝ := (1 : ℝ) / (2 : ℝ) ^ (n + 1)
      have h1 := min_le_countableSupPremetric seq n x y
      have h2 := min_le_countableSupPremetric seq n y z
      have hnn1 : 0 ≤ min (seq n x y) c := le_min ((hseq n).isPremetric.nonneg x y) (by positivity)
      have hnn2 : 0 ≤ min (seq n y z) c := le_min ((hseq n).isPremetric.nonneg y z) (by positivity)
      rcases le_total c (seq n x y) with hxy | hxy
      · rw [min_eq_right hxy] at h1; linarith [min_le_right (seq n x z) c]
      · rcases le_total c (seq n y z) with hyz | hyz
        · rw [min_eq_right hyz] at h2; linarith [min_le_right (seq n x z) c]
        · rw [min_eq_left hxy] at h1; rw [min_eq_left hyz] at h2
          linarith [min_le_left (seq n x z) c, (hseq n).triangle x y z]⟩

/-- `countableSupPremetric` preserves `IsPseudometric`. -/
theorem isPseudometric_countableSupPremetric {seq : ℕ → X → X → ℝ}
    (hseq : ∀ n, IsPseudometric (seq n)) : IsPseudometric (countableSupPremetric seq) :=
  ⟨isQuasiPseudometric_countableSupPremetric fun n ↦ (hseq n).isQuasiPseudometric, fun x y ↦ by
    simp only [countableSupPremetric_def]; congr 1; ext n; rw [(hseq n).symm x y]⟩

/-- For a sequence of pseudometrics, `countableSupPremetric seq` is a metric distance function iff
the family separates points. -/
theorem isMetricDist_countableSupPremetric_iff {seq : ℕ → X → X → ℝ}
    (hseq : ∀ n, IsPseudometric (seq n)) :
    IsMetricDist (countableSupPremetric seq) ↔ ∀ ⦃x y : X⦄, (∀ n, seq n x y = 0) → x = y := by
  have hps := isPseudometric_countableSupPremetric hseq
  rw [isMetricDist_iff, and_iff_right hps]
  have hzero : ∀ x y : X, countableSupPremetric seq x y = 0 ↔ ∀ n, seq n x y = 0 := fun x y ↦
    ⟨fun h n ↦ le_antisymm
      ((min_le_iff.mp ((min_le_countableSupPremetric seq n x y).trans_eq h)).resolve_right
        (not_le_of_gt (by positivity)))
      ((hseq n).isQuasiPseudometric.isPremetric.nonneg x y),
     fun h ↦ le_antisymm
      (countableSupPremetric_le_iff.mpr fun n ↦ (min_le_left _ _).trans_eq (h n))
      (hps.isQuasiPseudometric.isPremetric.nonneg x y)⟩
  exact ⟨fun h x y hxy ↦ h ((hzero x y).mpr hxy), fun h x y hxy ↦ h ((hzero x y).mp hxy)⟩

/-- `countableSupPremetric` preserves `HasOpenBalls`. -/
theorem hasOpenBalls_countableSupPremetric [TopologicalSpace X] {seq : ℕ → X → X → ℝ}
    (hopen : ∀ n, HasOpenBalls (seq n)) : HasOpenBalls (countableSupPremetric seq) := by
  refine hasOpenBalls_iff.mpr fun x ε hε ↦ ?_
  obtain ⟨N, hN⟩ := exists_inv_two_pow_succ_lt hε
  let S : Finset ℕ := (Finset.range N).filter (fun n ↦ ε ≤ (1 : ℝ) / (2 : ℝ) ^ (n + 1))
  have heq : forwardOpenBall (countableSupPremetric seq) x ε =
      ⋂ n ∈ S, forwardOpenBall (seq n) x ε := by
    ext y; simp only [mem_forwardOpenBall, Set.mem_iInter]
    exact countableSupPremetric_lt_iff_finset hε hN
  exact heq ▸ S.finite_toSet.isOpen_biInter fun n _ ↦ hasOpenBalls_iff.mp (hopen n) x ε hε

/-- `countableSupPremetric` preserves `HasClosedBalls`. -/
theorem hasClosedBalls_countableSupPremetric [TopologicalSpace X] {seq : ℕ → X → X → ℝ}
    (hclosed : ∀ n, HasClosedBalls (seq n)) : HasClosedBalls (countableSupPremetric seq) := by
  refine hasClosedBalls_iff.mpr fun x ε hε ↦ ?_
  have heq : forwardClosedBall (countableSupPremetric seq) x ε =
      ⋂ n : ℕ, {y : X | min (seq n x y) ((1 : ℝ) / (2 : ℝ) ^ (n + 1)) ≤ ε} := by
    ext y; simp only [mem_forwardClosedBall, Set.mem_iInter, Set.mem_ofPred_eq]
    exact countableSupPremetric_le_iff
  rw [heq]; refine isClosed_iInter fun n ↦ (le_or_gt ((1 : ℝ) / (2 : ℝ) ^ (n + 1)) ε).elim
    (fun hle ↦ (show {y : X | min (seq n x y) ((1 : ℝ) / (2 : ℝ) ^ (n + 1)) ≤ ε} = Set.univ by
      ext y; exact ⟨fun _ ↦ trivial, fun _ ↦ (min_le_right _ _).trans hle⟩) ▸ isClosed_univ)
    fun hlt ↦ (show {y : X | min (seq n x y) ((1 : ℝ) / (2 : ℝ) ^ (n + 1)) ≤ ε} =
      forwardClosedBall (seq n) x ε by
      ext y; simp only [Set.mem_ofPred_eq, mem_forwardClosedBall, min_le_iff]
      exact ⟨fun h ↦ h.resolve_right (not_le_of_gt hlt), Or.inl⟩) ▸
      hasClosedBalls_iff.mp (hclosed n) x ε hε

/-- `countableSupPremetric` preserves right continuity for sequences of premetrics. -/
theorem isRightContinuousPremetric_countableSupPremetric [TopologicalSpace X]
    {seq : ℕ → X → X → ℝ} (hpre : ∀ n, IsPremetric (seq n))
    (hrc : ∀ n, IsRightContinuousPremetric (seq n)) :
    IsRightContinuousPremetric (countableSupPremetric seq) :=
  (isRightContinuousPremetric_iff_hasOpenBalls_and_hasClosedBalls
    (isPremetric_countableSupPremetric hpre)).mpr
    ⟨hasOpenBalls_countableSupPremetric fun n ↦ (hrc n).hasOpenBalls,
     hasClosedBalls_countableSupPremetric fun n ↦ (hrc n).hasClosedBalls⟩

/-- `countableSupPremetric` preserves joint continuity for sequences of premetrics. -/
theorem isContinuousPremetric_countableSupPremetric [TopologicalSpace X]
    {seq : ℕ → X → X → ℝ} (hpre : ∀ n, IsPremetric (seq n))
    (hcont : ∀ n, IsContinuousPremetric (seq n)) :
    IsContinuousPremetric (countableSupPremetric seq) := by
  rw [isContinuousPremetric_iff, continuous_iff_continuousAt]
  rintro ⟨x₀, y₀⟩; rw [ContinuousAt, tendsto_order]
  refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · obtain ⟨n, hn⟩ := (lt_ciSup_iff (bddAbove_range_min_inv_two_pow seq x₀ y₀)).mp ha
    have hopen : IsOpen {p : X × X | a < min (seq n p.1 p.2) ((1 : ℝ) / (2 : ℝ) ^ (n + 1))} :=
      isOpen_Ioi.preimage ((hcont n).min continuous_const)
    exact Filter.mem_of_superset (hopen.mem_nhds hn) fun p hp ↦
      lt_of_lt_of_le hp (min_le_countableSupPremetric seq n p.1 p.2)
  · have hbpos : 0 < b :=
      (countableSupPremetric_nonneg (fun n x y ↦ (hpre n).nonneg x y) x₀ y₀).trans_lt hb
    obtain ⟨N, hN⟩ := exists_inv_two_pow_succ_lt hbpos
    let S : Finset ℕ := (Finset.range N).filter (fun n ↦ b ≤ (1 : ℝ) / (2 : ℝ) ^ (n + 1))
    have heq : {p : X × X | countableSupPremetric seq p.1 p.2 < b} =
        ⋂ n ∈ S, {p : X × X | seq n p.1 p.2 < b} := by
      ext p; simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      exact countableSupPremetric_lt_iff_finset hbpos hN
    exact (heq ▸ S.finite_toSet.isOpen_biInter fun n _ ↦ isOpen_Iio.preimage (hcont n)).mem_nhds hb

/-- If a countable sequence of quasi-pseudometrics generates the topology of $X$, then its
countable truncated supremum generates the same topology as a single quasi-pseudometric. -/
theorem generatesSinglePremetricTopology_countableSupPremetric [TopologicalSpace X]
    {seq : ℕ → X → X → ℝ} (hqp : ∀ n, IsQuasiPseudometric (seq n))
    (hgen : GeneratesPremetricTopology (Set.range seq)) :
    GeneratesSinglePremetricTopology (countableSupPremetric seq) := by
  have hopen_seq : ∀ n, HasOpenBalls (seq n) := fun n ↦ hgen.hasOpenBalls ⟨n, rfl⟩
  have hnhds := (generatesPremetricTopology_iff_forall_nhds
    (by rintro _ ⟨n, rfl⟩; exact hqp n) (by rintro _ ⟨n, rfl⟩; exact hopen_seq n)).mp hgen
  refine (generatesSinglePremetricTopology_iff_forall_nhds
    (isQuasiPseudometric_countableSupPremetric hqp)
    (hasOpenBalls_countableSupPremetric hopen_seq)).mpr fun x V hV ↦ ?_
  obtain ⟨F, hFsub, hFfin, δ, hδ, hsub⟩ := hnhds x V hV
  have hbound : ∃ N : ℕ, ∀ d ∈ F, ∃ n < N, seq n = d := by
    clear hsub hδ δ hV V x
    induction F, hFfin using Set.Finite.induction_on with
    | empty => exact ⟨0, fun _ hd ↦ False.elim hd⟩
    | @insert d F' _ _ ih =>
      obtain ⟨N', hN'⟩ := ih ((Set.subset_insert d F').trans hFsub)
      obtain ⟨k, rfl⟩ := hFsub (Set.mem_insert d F')
      refine ⟨max (k + 1) N', fun d' hd' ↦ (Set.mem_insert_iff.mp hd').elim
        (fun h' ↦ ⟨k, lt_of_lt_of_le (Nat.lt_succ_self k) (le_max_left _ _), h'.symm⟩)
        fun hd'F' ↦ let ⟨n, hn, hEq⟩ := hN' d' hd'F'
          ⟨n, lt_of_lt_of_le hn (le_max_right _ _), hEq⟩⟩
  obtain ⟨N, hN⟩ := hbound
  refine ⟨min δ ((1 : ℝ) / (2 : ℝ) ^ (N + 1)), lt_min hδ (by positivity), fun y hy ↦
    hsub (Set.mem_iInter₂.mpr fun d hdF ↦ ?_)⟩
  obtain ⟨n, hnN, rfl⟩ := hN d hdF
  have hlt := lt_of_le_of_lt (min_le_countableSupPremetric seq n x y) (mem_forwardOpenBall.mp hy)
  have hpow := inv_two_pow_succ_antitone hnN.le
  rcases min_lt_iff.mp hlt with h1 | h2
  · exact mem_forwardOpenBall.mpr (lt_of_lt_of_le h1 (min_le_left _ _))
  · linarith [min_le_right δ ((1 : ℝ) / (2 : ℝ) ^ (N + 1))]

/-- Dyadic scaling $2^{-n} d(x, y)$ of a binary function $d : X \to X \to \mathbb{R}$. -/
noncomputable def dyadicScalePremetric (n : ℕ) (d : X → X → ℝ) (x y : X) : ℝ := d x y / (2 : ℝ) ^ n

lemma dyadicScalePremetric_def (n : ℕ) (d : X → X → ℝ) :
    dyadicScalePremetric n d = fun x y ↦ d x y / (2 : ℝ) ^ n := rfl

@[simp, grind =] lemma dyadicScalePremetric_apply (n : ℕ) (d : X → X → ℝ) (x y : X) :
    dyadicScalePremetric n d x y = d x y / (2 : ℝ) ^ n := rfl

/-- If $d(x, y) \in [0, M]$, then `dyadicScalePremetric n d x y ∈ [0, M / 2 ^ n]`. -/
theorem dyadicScalePremetric_mem_Icc {n : ℕ} {d : X → X → ℝ} {x y : X} {M : ℝ}
    (h : d x y ∈ Set.Icc 0 M) : dyadicScalePremetric n d x y ∈ Set.Icc 0 (M / (2 : ℝ) ^ n) :=
  ⟨div_nonneg h.1 (by positivity), div_le_div_of_nonneg_right h.2 (by positivity)⟩

/-- `dyadicScalePremetric` preserves `IsPremetric`. -/
theorem isPremetric_dyadicScalePremetric {d : X → X → ℝ} (hd : IsPremetric d) (n : ℕ) :
    IsPremetric (dyadicScalePremetric n d) :=
  ⟨fun x y ↦ div_nonneg (hd.nonneg x y) (by positivity),
   fun x ↦ by simp [dyadicScalePremetric_apply, hd.self x]⟩

/-- `dyadicScalePremetric` preserves `IsQuasiPseudometric`. -/
theorem isQuasiPseudometric_dyadicScalePremetric {d : X → X → ℝ} (hd : IsQuasiPseudometric d)
    (n : ℕ) : IsQuasiPseudometric (dyadicScalePremetric n d) :=
  ⟨isPremetric_dyadicScalePremetric hd.isPremetric n, fun x y z ↦ by
    simp only [dyadicScalePremetric_apply, ← add_div]
    exact div_le_div_of_nonneg_right (hd.triangle x y z) (by positivity)⟩

/-- Scaling identity for forward open balls of `dyadicScalePremetric`. -/
@[simp, grind =]
theorem forwardOpenBall_dyadicScalePremetric (n : ℕ) (d : X → X → ℝ) (x : X) (ε : ℝ) :
    forwardOpenBall (dyadicScalePremetric n d) x ε = forwardOpenBall d x (ε * (2 : ℝ) ^ n) := by
  ext y; simp only [mem_forwardOpenBall, dyadicScalePremetric_apply,
    div_lt_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)]

/-- `dyadicScalePremetric` preserves `HasOpenBalls`. -/
theorem hasOpenBalls_dyadicScalePremetric [TopologicalSpace X] {d : X → X → ℝ}
    (hd : HasOpenBalls d) (n : ℕ) : HasOpenBalls (dyadicScalePremetric n d) :=
  hasOpenBalls_iff.mpr fun x ε hε ↦
    (forwardOpenBall_dyadicScalePremetric n d x ε).symm ▸
      hasOpenBalls_iff.mp hd x (ε * (2 : ℝ) ^ n) (mul_pos hε (by positivity))

/-- `dyadicScalePremetric` preserves right continuity. -/
theorem isRightContinuousPremetric_dyadicScalePremetric [TopologicalSpace X] {d : X → X → ℝ}
    (hd : IsRightContinuousPremetric d) (n : ℕ) :
    IsRightContinuousPremetric (dyadicScalePremetric n d) := fun x ↦ (hd x).div_const ((2 : ℝ) ^ n)

end CountableSupAndDyadicScale

section NonVacuityAndSeparation

/-- Squared Euclidean distance $(x, y) \mapsto (x - y)^2$ on $\mathbb{R}$ is a symmetric
premetric. -/
theorem isSymmetricPremetric_sq_sub_real : IsSymmetricPremetric (fun x y : ℝ ↦ (x - y) ^ 2) :=
  ⟨isPremetric_sq_sub_real, fun x y ↦ by ring⟩

/-- Lawvere's hemimetric $(x, y) \mapsto \max(y - x, 0)$ on $\mathbb{R}$ is not symmetric. -/
theorem not_isSymmetricPremetric_max_sub_zero_real :
    ¬ IsSymmetricPremetric (fun x y : ℝ ↦ max (y - x) 0) := fun h ↦ by
  have h01 := h.symm 0 1; norm_num at h01

/-- The zero function on $\mathbb{R}$ is a pseudometric. -/
theorem isPseudometric_zero_real : IsPseudometric (fun _ _ : ℝ ↦ (0 : ℝ)) :=
  ⟨⟨⟨fun _ _ ↦ le_rfl, fun _ ↦ rfl⟩, fun _ _ _ ↦ by norm_num⟩, fun _ _ ↦ rfl⟩

/-- The zero function on $\mathbb{R}$ fails point separation and is not a metric distance. -/
theorem not_isMetricDist_zero_real : ¬ IsMetricDist (fun _ _ : ℝ ↦ (0 : ℝ)) :=
  fun h ↦ zero_ne_one (h.eq_of_eq_zero rfl)

/-- On $\mathbb{R}$ with its Euclidean topology, `dist` is jointly continuous. -/
theorem isContinuousPremetric_dist_real : IsContinuousPremetric (dist : ℝ → ℝ → ℝ) :=
  (isPseudometric_dist ℝ).isContinuousPremetric_iff_hasOpenBalls.mpr hasOpenBalls_dist_real

/-- On $\mathbb{R}$ with its Euclidean topology, `dist` has closed forward balls. -/
theorem hasClosedBalls_dist_real : HasClosedBalls (dist : ℝ → ℝ → ℝ) :=
  isContinuousPremetric_dist_real.isSeparatelyContinuousPremetric.2.hasClosedBalls

/-- The Pervin indicator quasi-pseudometric for $(0, \infty)$ on $\mathbb{R}$ has open forward
balls yet fails `HasClosedBalls`, `IsRightContinuousPremetric`, and `IsLeftContinuousPremetric`,
showing sharpness of symmetry in `IsPseudometric.continuous_tfae`. -/
theorem exists_quasiPseudometric_hasOpenBalls_not_hasClosedBalls_real :
    ∃ d : ℝ → ℝ → ℝ, IsQuasiPseudometric d ∧ HasOpenBalls d ∧ ¬ HasClosedBalls d ∧
      ¬ IsRightContinuousPremetric d ∧ ¬ IsLeftContinuousPremetric d := by
  let d := pervinIndicatorQP (Set.Ioi (0 : ℝ))
  have hnot_closed : ¬ HasClosedBalls d := fun hclosed ↦ by
    have hball : forwardClosedBall d 1 (1 / 2) = Set.Ioi (0 : ℝ) := by
      ext y; simp only [mem_forwardClosedBall, Set.mem_Ioi, d, pervinIndicatorQP]
      by_cases hy : (0 : ℝ) < y <;> norm_num [hy]
    have hcl := hball ▸ hasClosedBalls_iff.mp hclosed 1 (1 / 2) (by norm_num)
    have h0cl : (0 : ℝ) ∈ closure (Set.Ioi (0 : ℝ)) := by rw [closure_Ioi]; exact le_rfl
    have h0mem : (0 : ℝ) ∈ Set.Ioi (0 : ℝ) := hcl.closure_eq ▸ h0cl
    exact lt_irrefl (0 : ℝ) h0mem
  have hnot_lc : ¬ IsLeftContinuousPremetric d := fun hlc ↦ by
    have hop : IsOpen {x : ℝ | d x 0 < 1 / 2} := isOpen_Iio.preimage (hlc 0)
    have heq : {x : ℝ | d x 0 < 1 / 2} = Set.Iic (0 : ℝ) := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_Iic, d, pervinIndicatorQP, Set.mem_Ioi]
      by_cases hx : 0 < x <;> norm_num [hx, not_le.mpr, le_of_not_gt]
    obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp (heq ▸ hop) 0 (le_rfl : (0 : ℝ) ≤ 0)
    have hmem : δ / 2 ∈ Metric.ball (0 : ℝ) δ := by
      rw [Metric.mem_ball, Real.dist_0_eq_abs, abs_of_pos (half_pos hδ)]; linarith
    have : δ / 2 ≤ 0 := hsub hmem; linarith
  exact ⟨d, isQuasiPseudometric_pervinIndicatorQP _, hasOpenBalls_pervinIndicatorQP isOpen_Ioi,
    hnot_closed, fun hrc ↦ hnot_closed hrc.hasClosedBalls, hnot_lc⟩

/-- On Euclidean $\mathbb{R}$, the zero pseudometric does not generate the Euclidean topology. -/
theorem not_generatesSinglePremetricTopology_zero_real :
    ¬ GeneratesSinglePremetricTopology (fun _ _ : ℝ ↦ (0 : ℝ)) := fun hgen ↦ by
  have hnhds := (generatesSinglePremetricTopology_iff_forall_nhds
    isPseudometric_zero_real.isQuasiPseudometric (hgen.hasOpenBalls (Set.mem_singleton _))).mp hgen
  obtain ⟨ε, hε, hsub⟩ := hnhds 0 (Set.Ioo (-1 : ℝ) 1) (isOpen_Ioo.mem_nhds (by norm_num))
  have h2 : (2 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := hsub (by simpa only [mem_forwardOpenBall] using hε)
  norm_num at h2

end NonVacuityAndSeparation

end QuasiUniformity
