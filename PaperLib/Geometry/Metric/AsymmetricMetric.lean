module

public import PaperLib.Topology.MetricSpace.QuasiMetric.Wilson
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Extended Asymmetric Metrics, Forward Topology, and the Asymmetric Hopf–Rinow Theorem

Extended asymmetric metrics (quasi-emetrics) $d : X \to X \to [0, \infty]$ in
`namespace PaperLib.Metric`, forward/backward balls, the forward-ball topology, ambient topology
compatibility and symmetrized metrizability, forward completeness, the asymmetric
Hopf–Rinow–Cohn-Vossen theorem for locally compact asymmetric length spaces, and the logarithmic
benchmark length metric on $(0, \infty)$.

## Main definitions

- `PaperLib.Metric.IsAsymmetricEMetric`, `PaperLib.Metric.forwardEBall`,
  `PaperLib.Metric.forwardAsymmetricESphere`, `PaperLib.Metric.forwardEClosedBall`,
  `PaperLib.Metric.backwardEBall`.
- `PaperLib.Metric.forwardTopology`, `PaperLib.Metric.IsTopologyCompatibleAsymmetricEMetric`.
- `PaperLib.Metric.IsForwardBounded`, `PaperLib.EMetric.IsForwardCauchySeq`,
  `PaperLib.Metric.IsForwardComplete`, `PaperLib.Metric.IsAsymmetricLengthMetric`.
- `PaperLib.Metric.posLogAsymmetricEDist`.

## Main results

- `PaperLib.Metric.subsingleton_of_forall_add_le`,
  `PaperLib.Metric.not_forall_add_le_of_isAsymmetricEMetric`.
- `PaperLib.Metric.tendsto_forwardTopology_iff`,
  `PaperLib.Metric.IsTopologyCompatibleAsymmetricEMetric.t2Space`,
  `PaperLib.Metric.IsTopologyCompatibleAsymmetricEMetric.metrizableSpace`.
- `PaperLib.Metric.isForwardComplete_tfae`: the asymmetric Hopf–Rinow–Cohn-Vossen theorem.
- `PaperLib.Metric.isAsymmetricLengthMetric_posLogAsymmetricEDist`,
  `PaperLib.Metric.isForwardComplete_posLogAsymmetricEDist`,
  `PaperLib.Metric.not_isForwardComplete_swap_posLogAsymmetricEDist`.

## References

- D. Bao, S.-S. Chern, Z. Shen, *An Introduction to Riemann–Finsler Geometry*, Springer, 2000.
  DOI: 10.1007/978-1-4612-1268-3.
- D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, American Mathematical Society,
  2001. DOI: 10.1090/gsm/033.
- A. C. G. Mennucci, *On Asymmetric Distances*, Analysis and Geometry in Metric Spaces, 2013.
  DOI: 10.2478/agms-2013-0004.
- H. Busemann, *Local Metric Geometry*, Transactions of the American Mathematical Society, 1944.
  DOI: 10.1090/s0002-9947-1944-0010976-2.
-/

public section

open Filter Set
open scoped Topology ENNReal

namespace PaperLib

namespace Metric

/-! ### Extended Asymmetric Metrics and Forward/Backward Balls -/

section AsymmetricEMetric
variable {X : Type*}

/-- An extended function $d : X \to X \to [0, \infty]$ is an *extended asymmetric metric*
(quasi-emetric) if $d(x, y) = 0 \iff x = y$ and $d(x, z) \le d(x, y) + d(y, z)$ for all
$x, y, z \in X$. Symmetry $d(x, y) = d(y, x)$ is not assumed. -/
@[expose]
def IsAsymmetricEMetric (d : X → X → ℝ≥0∞) : Prop :=
  (∀ x y, d x y = 0 ↔ x = y) ∧ ∀ x y z, d x z ≤ d x y + d y z

lemma isAsymmetricEMetric_def (d : X → X → ℝ≥0∞) :
    IsAsymmetricEMetric d = ((∀ x y, d x y = 0 ↔ x = y) ∧ ∀ x y z, d x z ≤ d x y + d y z) := rfl

@[grind =] lemma isAsymmetricEMetric_iff {d : X → X → ℝ≥0∞} :
    IsAsymmetricEMetric d ↔ (∀ x y, d x y = 0 ↔ x = y) ∧ ∀ x y z, d x z ≤ d x y + d y z := Iff.rfl

section Projections
variable {d : X → X → ℝ≥0∞}
/-- Point-separation equivalence $d(x, y) = 0 \iff x = y$ for an extended asymmetric metric. -/
lemma IsAsymmetricEMetric.eq_zero_iff (hd : IsAsymmetricEMetric d) {x y : X} :
    d x y = 0 ↔ x = y := hd.1 x y

lemma IsAsymmetricEMetric.eq_of_eq_zero (hd : IsAsymmetricEMetric d) {x y : X} (h : d x y = 0) :
    x = y := hd.eq_zero_iff.1 h

/-- Every point has zero distance to itself under an extended asymmetric metric. -/
lemma IsAsymmetricEMetric.self_eq_zero (hd : IsAsymmetricEMetric d) (x : X) : d x x = 0 :=
  hd.eq_zero_iff.2 rfl

/-- Distinct points have strictly positive forward distance under an extended asymmetric metric. -/
lemma IsAsymmetricEMetric.pos_of_ne (hd : IsAsymmetricEMetric d) {x y : X} (hxy : x ≠ y) :
    0 < d x y := pos_iff_ne_zero.2 fun h ↦ hxy (hd.eq_of_eq_zero h)

/-- Forward triangle inequality $d(x, z) \le d(x, y) + d(y, z)$. -/
lemma IsAsymmetricEMetric.triangle (hd : IsAsymmetricEMetric d) (x y z : X) :
    d x z ≤ d x y + d y z := hd.2 x y z

/-- The transpose $(x, y) \mapsto d(y, x)$ of an extended asymmetric metric is again one. -/
theorem IsAsymmetricEMetric.swap (hd : IsAsymmetricEMetric d) :
    IsAsymmetricEMetric (fun x y ↦ d y x) :=
  ⟨fun _ _ ↦ hd.eq_zero_iff.trans eq_comm, fun x y z ↦ (hd.triangle z y x).trans_eq (add_comm _ _)⟩
end Projections

/-- On any extended metric space $X$, `edist` is an extended asymmetric metric. -/
theorem isAsymmetricEMetric_edist [EMetricSpace X] :
    IsAsymmetricEMetric (edist : X → X → ℝ≥0∞) := by
  simp [isAsymmetricEMetric_iff, edist_triangle]

/-- Sharpness of the triangle direction: point separation and superadditivity
$d(x, y) + d(y, z) \le d(x, z)$ force $X$ to be a subsingleton. -/
theorem subsingleton_of_forall_add_le {d : X → X → ℝ≥0∞} (hzero : ∀ x y, d x y = 0 ↔ x = y)
    (hsup : ∀ x y z, d x y + d y z ≤ d x z) : Subsingleton X :=
  ⟨fun x y ↦ (hzero x y).1 <| nonpos_iff_eq_zero.1 <|
    le_self_add.trans ((hsup x y x).trans_eq ((hzero x x).2 rfl))⟩

/-- On a nontrivial type $X$, no extended asymmetric metric satisfies superadditivity. -/
theorem not_forall_add_le_of_isAsymmetricEMetric [Nontrivial X] {d : X → X → ℝ≥0∞}
    (hd : IsAsymmetricEMetric d) : ¬ ∀ x y z : X, d x y + d y z ≤ d x z :=
  fun hsup ↦ not_subsingleton X (subsingleton_of_forall_add_le hd.1 hsup)

/-- Concrete separation witness on $\mathbb{R}$: `edist` does not satisfy superadditivity. -/
theorem not_forall_edist_add_le_real : ¬ ∀ x y z : ℝ, edist x y + edist y z ≤ edist x z :=
  not_forall_add_le_of_isAsymmetricEMetric isAsymmetricEMetric_edist

/-- Open forward ball $B^+_d(x, r) = \{y \in X \mid d(x, y) < r\}$. -/
@[expose]
def forwardEBall (d : X → X → ℝ≥0∞) (x : X) (r : ℝ≥0∞) : Set X := {y | d x y < r}

/-- Forward sphere $S^+_d(x, r) = \{y \in X \mid d(x, y) = r\}$. -/
@[expose]
def forwardAsymmetricESphere (d : X → X → ℝ≥0∞) (x : X) (r : ℝ≥0∞) : Set X := {y | d x y = r}

/-- Closed forward ball $\overline{B}^+_d(x, r) = \{y \in X \mid d(x, y) \le r\}$. -/
@[expose]
def forwardEClosedBall (d : X → X → ℝ≥0∞) (x : X) (r : ℝ≥0∞) : Set X := {y | d x y ≤ r}

/-- Open backward ball $B^-_d(x, r) = \{y \in X \mid d(y, x) < r\}$. -/
@[expose]
def backwardEBall (d : X → X → ℝ≥0∞) (x : X) (r : ℝ≥0∞) : Set X := {y | d y x < r}

lemma forwardEBall_def (d : X → X → ℝ≥0∞) (x : X) (r : ℝ≥0∞) :
    forwardEBall d x r = {y | d x y < r} := rfl

lemma forwardAsymmetricESphere_def (d : X → X → ℝ≥0∞) (x : X) (r : ℝ≥0∞) :
    forwardAsymmetricESphere d x r = {y | d x y = r} := rfl

lemma forwardEClosedBall_def (d : X → X → ℝ≥0∞) (x : X) (r : ℝ≥0∞) :
    forwardEClosedBall d x r = {y | d x y ≤ r} := rfl

lemma backwardEBall_def (d : X → X → ℝ≥0∞) (x : X) (r : ℝ≥0∞) :
    backwardEBall d x r = {y | d y x < r} := rfl

section BallLemmas
variable {d : X → X → ℝ≥0∞} {x y : X} {r r₁ r₂ : ℝ≥0∞}
@[simp, grind =] lemma mem_forwardEBall : y ∈ forwardEBall d x r ↔ d x y < r := Iff.rfl

@[simp, grind =] lemma mem_forwardAsymmetricESphere :
    y ∈ forwardAsymmetricESphere d x r ↔ d x y = r := Iff.rfl

@[simp, grind =] lemma mem_forwardEClosedBall : y ∈ forwardEClosedBall d x r ↔ d x y ≤ r := Iff.rfl

@[simp, grind =] lemma mem_backwardEBall : y ∈ backwardEBall d x r ↔ d y x < r := Iff.rfl

/-- The center $x$ belongs to $B^+_d(x, r)$ whenever $r > 0$. -/
theorem self_mem_forwardEBall (hd : IsAsymmetricEMetric d) (hr : 0 < r) : x ∈ forwardEBall d x r :=
  by simpa [hd.self_eq_zero x] using hr

theorem self_mem_backwardEBall (hd : IsAsymmetricEMetric d) (hr : 0 < r) :
    x ∈ backwardEBall d x r := by simpa [hd.self_eq_zero x] using hr

theorem self_mem_forwardEClosedBall (hd : IsAsymmetricEMetric d) (x : X) (r : ℝ≥0∞) :
    x ∈ forwardEClosedBall d x r := by simp [hd.self_eq_zero x]

lemma forwardEBall_mono (h : r₁ ≤ r₂) : forwardEBall d x r₁ ⊆ forwardEBall d x r₂ :=
  fun _ hy ↦ mem_forwardEBall.2 ((mem_forwardEBall.1 hy).trans_le h)

lemma backwardEBall_mono (h : r₁ ≤ r₂) : backwardEBall d x r₁ ⊆ backwardEBall d x r₂ :=
  fun _ hy ↦ mem_backwardEBall.2 ((mem_backwardEBall.1 hy).trans_le h)

lemma forwardEClosedBall_mono (h : r₁ ≤ r₂) :
    forwardEClosedBall d x r₁ ⊆ forwardEClosedBall d x r₂ :=
  fun _ hy ↦ mem_forwardEClosedBall.2 ((mem_forwardEClosedBall.1 hy).trans h)

lemma forwardEBall_subset_forwardEClosedBall : forwardEBall d x r ⊆ forwardEClosedBall d x r :=
  fun _ hy ↦ mem_forwardEClosedBall.2 (mem_forwardEBall.1 hy).le

lemma forwardEClosedBall_subset_forwardEBall (h : r₁ < r₂) :
    forwardEClosedBall d x r₁ ⊆ forwardEBall d x r₂ :=
  fun _ hy ↦ mem_forwardEBall.2 ((mem_forwardEClosedBall.1 hy).trans_lt h)
end BallLemmas

/-- Decomposition $\overline{B}^+_d(x, r) = B^+_d(x, r) \cup S^+_d(x, r)$. -/
theorem forwardEBall_union_forwardAsymmetricESphere_eq_forwardEClosedBall (d : X → X → ℝ≥0∞) (x : X)
    (r : ℝ≥0∞) :
    forwardEBall d x r ∪ forwardAsymmetricESphere d x r = forwardEClosedBall d x r := by
  ext y; simp [le_iff_lt_or_eq]
end AsymmetricEMetric

/-! ### Forward-Ball Topology and Ambient Topology Compatibility -/

section ForwardTopology
variable {X : Type*}

/-- Forward-ball topology of an extended asymmetric metric $d$, in which $U \subseteq X$ is open
iff every $x \in U$ admits $r > 0$ with $B^+_d(x, r) \subseteq U$. -/
@[instance_reducible]
def forwardTopology (d : X → X → ℝ≥0∞) (hd : IsAsymmetricEMetric d) : TopologicalSpace X where
  IsOpen U := ∀ x ∈ U, ∃ r : ℝ≥0∞, x ∈ forwardEBall d x r ∧ forwardEBall d x r ⊆ U
  isOpen_univ _ _ := ⟨1, self_mem_forwardEBall hd zero_lt_one, subset_univ _⟩
  isOpen_inter U V hU hV x hx := by
    obtain ⟨r₁, hx₁, hsub₁⟩ := hU x hx.1
    obtain ⟨r₂, hx₂, hsub₂⟩ := hV x hx.2
    exact ⟨min r₁ r₂,
      mem_forwardEBall.2 (lt_min (mem_forwardEBall.1 hx₁) (mem_forwardEBall.1 hx₂)),
      subset_inter ((forwardEBall_mono (min_le_left r₁ r₂)).trans hsub₁)
        ((forwardEBall_mono (min_le_right r₁ r₂)).trans hsub₂)⟩
  isOpen_sUnion S hS x := fun ⟨U, hUS, hxU⟩ ↦
    let ⟨r, hxr, hsub⟩ := hS U hUS x hxU; ⟨r, hxr, hsub.trans (subset_sUnion_of_mem hUS)⟩

/-- Open-set characterization for `PaperLib.Metric.forwardTopology`. -/
theorem isOpen_forwardTopology_iff {d : X → X → ℝ≥0∞} {hd : IsAsymmetricEMetric d}
    {U : Set X} :
    @IsOpen X (forwardTopology d hd) U ↔ ∀ x ∈ U, ∃ r : ℝ≥0∞, 0 < r ∧ forwardEBall d x r ⊆ U := by
  change (∀ x ∈ U, ∃ r : ℝ≥0∞, x ∈ forwardEBall d x r ∧ forwardEBall d x r ⊆ U) ↔ _
  simp [hd.self_eq_zero]

/-- Every open forward ball $B^+_d(x, r)$ is open in `PaperLib.Metric.forwardTopology d hd`. -/
theorem isOpen_forwardEBall_forwardTopology {d : X → X → ℝ≥0∞} (hd : IsAsymmetricEMetric d)
    (x : X) (r : ℝ≥0∞) : @IsOpen X (forwardTopology d hd) (forwardEBall d x r) := by
  rw [isOpen_forwardTopology_iff]; intro y hy; rw [mem_forwardEBall] at hy
  rcases eq_or_ne r ⊤ with rfl | _
  · exact ⟨1, zero_lt_one, fun z hz ↦ mem_forwardEBall.2 <|
      (hd.triangle x y z).trans_lt (ENNReal.add_lt_top.2 ⟨hy, hz.trans ENNReal.one_lt_top⟩)⟩
  · exact ⟨r - d x y, tsub_pos_of_lt hy, fun z hz ↦ mem_forwardEBall.2 <|
      (hd.triangle x y z).trans_lt
        ((ENNReal.add_lt_add_left (ne_top_of_lt hy) hz).trans_eq (add_tsub_cancel_of_le hy.le))⟩

/-- Forward-ball neighborhood basis at $x$ in `PaperLib.Metric.forwardTopology d hd`. -/
theorem nhds_forwardTopology_hasBasis {d : X → X → ℝ≥0∞} (hd : IsAsymmetricEMetric d) (x : X) :
    (@nhds X (forwardTopology d hd) x).HasBasis (fun r : ℝ≥0∞ ↦ 0 < r)
      (fun r ↦ forwardEBall d x r) := by
  let τ : TopologicalSpace X := forwardTopology d hd
  refine Filter.hasBasis_iff.2 fun s ↦ (@_root_.mem_nhds_iff X τ).trans
    ⟨fun ⟨U, hUs, hUo, hxU⟩ ↦ ?_, fun ⟨r, hr, hsub⟩ ↦
      ⟨forwardEBall d x r, hsub, isOpen_forwardEBall_forwardTopology hd x r,
        self_mem_forwardEBall hd hr⟩⟩
  obtain ⟨r, hr, hsub⟩ := (isOpen_forwardTopology_iff (hd := hd)).1 hUo x hxU
  exact ⟨r, hr, hsub.trans hUs⟩

/-- Countable neighborhood basis $\{B^+_d(x, 1 / (n + 1))\}$ in
`PaperLib.Metric.forwardTopology d hd`. -/
theorem nhds_forwardTopology_hasBasis_inv_succ {d : X → X → ℝ≥0∞} (hd : IsAsymmetricEMetric d)
    (x : X) : (@nhds X (forwardTopology d hd) x).HasBasis (fun _ : ℕ ↦ True)
      (fun n : ℕ ↦ forwardEBall d x (1 / ((n : ℝ≥0∞) + 1))) := by
  refine (nhds_forwardTopology_hasBasis hd x).to_hasBasis (fun r hr ↦ ?_) fun n _ ↦ ?_
  · obtain ⟨k, hk⟩ := ENNReal.exists_inv_nat_lt hr.ne'
    have hk0 : k ≠ 0 := by rintro rfl; simp at hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
    exact ⟨m, trivial, forwardEBall_mono (by simpa [one_div, Nat.cast_add] using hk.le)⟩
  · refine ⟨1 / ((n : ℝ≥0∞) + 1), ?_, Subset.rfl⟩
    rw [one_div, ENNReal.inv_pos]
    exact ENNReal.add_ne_top.2 ⟨ENNReal.natCast_ne_top n, ENNReal.one_ne_top⟩

/-- The forward-ball topology of any extended asymmetric metric is first countable. -/
theorem firstCountableTopology_forwardTopology {d : X → X → ℝ≥0∞} (hd : IsAsymmetricEMetric d) :
    @FirstCountableTopology X (forwardTopology d hd) :=
  @FirstCountableTopology.mk X (forwardTopology d hd) fun x ↦
    (nhds_forwardTopology_hasBasis_inv_succ hd x).isCountablyGenerated

/-- The forward-ball topology of any extended asymmetric metric is a $T_1$ space. -/
theorem t1Space_forwardTopology {d : X → X → ℝ≥0∞} (hd : IsAsymmetricEMetric d) :
    @T1Space X (forwardTopology d hd) := by
  let τ : TopologicalSpace X := forwardTopology d hd
  refine @T1Space.mk X τ fun x ↦ ?_
  rw [← @isOpen_compl_iff X {x} τ, isOpen_forwardTopology_iff]
  refine fun y hy ↦ ⟨d y x, hd.pos_of_ne (mem_compl_singleton_iff.1 hy), fun z hz ↦ ?_⟩
  rw [mem_compl_singleton_iff]; rintro rfl; exact (mem_forwardEBall.1 hz).false

/-- Convergence equivalence in `forwardTopology d hd`: $u \to x$ iff $d(x, u(k)) \to 0$. -/
theorem tendsto_forwardTopology_iff {ι : Type*} {d : X → X → ℝ≥0∞} (hd : IsAsymmetricEMetric d)
    {l : Filter ι} {u : ι → X} {x : X} :
    Tendsto u l (@nhds X (forwardTopology d hd) x) ↔ Tendsto (fun k ↦ d x (u k)) l (𝓝 0) := by
  change _ ↔ Tendsto (fun k ↦ d x (u k)) l (𝓝 ⊥)
  rw [(nhds_forwardTopology_hasBasis hd x).tendsto_right_iff,
    (nhds_bot_basis (α := ℝ≥0∞)).tendsto_right_iff]
  rfl

end ForwardTopology

section AmbientTopology
variable {X : Type*} [TopologicalSpace X]

private lemma exists_pos_ofReal_le {R : ℝ≥0∞} (hR : 0 < R) :
    ∃ r : ℝ, 0 < r ∧ ENNReal.ofReal r ≤ R := by
  have hm_ne : min R 1 ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
  refine ⟨(min R 1).toReal, ENNReal.toReal_pos (lt_min hR zero_lt_one).ne' hm_ne, ?_⟩
  rw [ENNReal.ofReal_toReal hm_ne]; exact min_le_left R 1

/-- An extended asymmetric metric $d$ on $X$ is *topology-compatible* if both finite-radius forward
balls and finite-radius backward balls form neighborhood bases at every point $x \in X$. -/
@[expose]
def IsTopologyCompatibleAsymmetricEMetric (d : X → X → ℝ≥0∞) : Prop :=
  IsAsymmetricEMetric d ∧
    (∀ x : X, (𝓝 x).HasBasis (fun r : ℝ ↦ 0 < r) (fun r ↦ forwardEBall d x (ENNReal.ofReal r))) ∧
    (∀ x : X, (𝓝 x).HasBasis (fun r : ℝ ↦ 0 < r) (fun r ↦ backwardEBall d x (ENNReal.ofReal r)))

lemma isTopologyCompatibleAsymmetricEMetric_def (d : X → X → ℝ≥0∞) :
    IsTopologyCompatibleAsymmetricEMetric d = (IsAsymmetricEMetric d ∧
      (∀ x : X, (𝓝 x).HasBasis (fun r : ℝ ↦ 0 < r) (fun r ↦ forwardEBall d x (ENNReal.ofReal r))) ∧
      (∀ x : X, (𝓝 x).HasBasis (fun r : ℝ ↦ 0 < r)
        (fun r ↦ backwardEBall d x (ENNReal.ofReal r)))) := rfl

section CompatibleAPI
variable {d : X → X → ℝ≥0∞}

@[grind =] lemma isTopologyCompatibleAsymmetricEMetric_iff :
    IsTopologyCompatibleAsymmetricEMetric d ↔ IsAsymmetricEMetric d ∧
      (∀ x : X, (𝓝 x).HasBasis (fun r : ℝ ↦ 0 < r) (fun r ↦ forwardEBall d x (ENNReal.ofReal r))) ∧
      (∀ x : X, (𝓝 x).HasBasis (fun r : ℝ ↦ 0 < r)
        (fun r ↦ backwardEBall d x (ENNReal.ofReal r))) := Iff.rfl

lemma IsTopologyCompatibleAsymmetricEMetric.isAsymmetricEMetric
    (hd : IsTopologyCompatibleAsymmetricEMetric d) : IsAsymmetricEMetric d := hd.1

lemma IsTopologyCompatibleAsymmetricEMetric.hasBasis_forwardEBall
    (hd : IsTopologyCompatibleAsymmetricEMetric d) (x : X) :
    (𝓝 x).HasBasis (fun r : ℝ ↦ 0 < r) (fun r ↦ forwardEBall d x (ENNReal.ofReal r)) := hd.2.1 x

lemma IsTopologyCompatibleAsymmetricEMetric.hasBasis_backwardEBall
    (hd : IsTopologyCompatibleAsymmetricEMetric d) (x : X) :
    (𝓝 x).HasBasis (fun r : ℝ ↦ 0 < r) (fun r ↦ backwardEBall d x (ENNReal.ofReal r)) := hd.2.2 x

/-- Symmetry of `IsTopologyCompatibleAsymmetricEMetric` under $(x, y) \mapsto d(y, x)$. -/
theorem IsTopologyCompatibleAsymmetricEMetric.swap (hd : IsTopologyCompatibleAsymmetricEMetric d) :
    IsTopologyCompatibleAsymmetricEMetric (fun x y ↦ d y x) :=
  ⟨hd.isAsymmetricEMetric.swap, hd.hasBasis_backwardEBall, hd.hasBasis_forwardEBall⟩

/-- Every open forward ball $B^+_d(x, r)$ is open under `IsTopologyCompatibleAsymmetricEMetric`. -/
theorem IsTopologyCompatibleAsymmetricEMetric.isOpen_forwardEBall
    (hd : IsTopologyCompatibleAsymmetricEMetric d) (x : X) (r : ℝ≥0∞) :
    IsOpen (forwardEBall d x r) := by
  rw [isOpen_iff_mem_nhds]; intro y hy
  obtain ⟨R, hR, hsub⟩ := (isOpen_forwardTopology_iff (hd := hd.isAsymmetricEMetric)).1
    (isOpen_forwardEBall_forwardTopology hd.isAsymmetricEMetric x r) y hy
  obtain ⟨δ, hδ, hle⟩ := exists_pos_ofReal_le hR
  exact Filter.mem_of_superset ((hd.hasBasis_forwardEBall y).mem_of_mem hδ)
    ((forwardEBall_mono hle).trans hsub)

/-- Every open backward ball $B^-_d(x, r)$ is open under `IsTopologyCompatibleAsymmetricEMetric`. -/
theorem IsTopologyCompatibleAsymmetricEMetric.isOpen_backwardEBall
    (hd : IsTopologyCompatibleAsymmetricEMetric d) (x : X) (r : ℝ≥0∞) :
    IsOpen (backwardEBall d x r) := hd.swap.isOpen_forwardEBall x r

/-- Closed forward balls $\overline{B}^+_d(x, r)$ are closed under topology compatibility. -/
theorem IsTopologyCompatibleAsymmetricEMetric.isClosed_forwardEClosedBall
    (hd : IsTopologyCompatibleAsymmetricEMetric d) (x : X) (r : ℝ≥0∞) :
    IsClosed (forwardEClosedBall d x r) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]; intro y hy
  have hgt : r < d x y := not_le.1 hy
  have hr_top : r ≠ ⊤ := ne_top_of_lt hgt
  obtain ⟨δ, hδ, hle⟩ := exists_pos_ofReal_le (tsub_pos_of_lt hgt)
  refine Filter.mem_of_superset ((hd.hasBasis_backwardEBall y).mem_of_mem hδ) fun z hz hzx ↦ ?_
  have hsum_lt : d x z + d z y < d x y := by
    rcases eq_or_ne (d x y) ⊤ with hdxy_top | _
    · rw [hdxy_top]
      exact ENNReal.add_lt_top.2 ⟨lt_of_le_of_lt hzx hr_top.lt_top, hz.trans ENNReal.ofReal_lt_top⟩
    · exact (add_le_add_left hzx (d z y)).trans_lt <| (ENNReal.add_lt_add_left hr_top hz).trans_le
        ((add_le_add_right hle r).trans_eq (add_tsub_cancel_of_le hgt.le))
  exact (lt_of_le_of_lt (hd.isAsymmetricEMetric.triangle x z y) hsum_lt).false

/-- Every space carrying a topology-compatible extended asymmetric metric is Hausdorff ($T_2$). -/
theorem IsTopologyCompatibleAsymmetricEMetric.t2Space
    (hd : IsTopologyCompatibleAsymmetricEMetric d) : T2Space X := by
  rw [t2Space_iff]; intro x y hxy
  obtain ⟨δ, hδ, hle⟩ := exists_pos_ofReal_le (hd.isAsymmetricEMetric.pos_of_ne hxy)
  have hr : 0 < δ / 2 := half_pos hδ
  refine ⟨forwardEBall d x (ENNReal.ofReal (δ / 2)), backwardEBall d y (ENNReal.ofReal (δ / 2)),
    hd.isOpen_forwardEBall x _, hd.isOpen_backwardEBall y _,
    self_mem_forwardEBall hd.isAsymmetricEMetric (ENNReal.ofReal_pos.2 hr),
    self_mem_backwardEBall hd.isAsymmetricEMetric (ENNReal.ofReal_pos.2 hr),
    disjoint_left.2 fun z hxz hzy ↦ ?_⟩
  have hsum : ENNReal.ofReal (δ / 2) + ENNReal.ofReal (δ / 2) = ENNReal.ofReal δ := by
    rw [← ENNReal.ofReal_add hr.le hr.le, add_halves]
  exact ((hd.isAsymmetricEMetric.triangle x z y).trans_lt
    (((ENNReal.add_lt_add hxz hzy).trans_eq hsum).trans_le hle)).false

private lemma nhds_zero_ennreal_hasBasis_ofReal :
    (𝓝 (0 : ℝ≥0∞)).HasBasis (fun r : ℝ ↦ 0 < r) (fun r ↦ Iio (ENNReal.ofReal r)) :=
  (nhds_bot_basis (α := ℝ≥0∞)).to_hasBasis
    (fun _ hR ↦ let ⟨r, hr, hle⟩ := exists_pos_ofReal_le hR; ⟨r, hr, Iio_subset_Iio hle⟩)
    fun r hr ↦ ⟨ENNReal.ofReal r, ENNReal.ofReal_pos.2 hr, Subset.rfl⟩

/-- Forward-distance convergence characterization: $u(k) \to x$ iff $d(x, u(k)) \to 0$. -/
theorem IsTopologyCompatibleAsymmetricEMetric.tendsto_nhds_iff_forward {ι : Type*}
    (hd : IsTopologyCompatibleAsymmetricEMetric d) {l : Filter ι} {u : ι → X} {x : X} :
    Tendsto u l (𝓝 x) ↔ Tendsto (fun k ↦ d x (u k)) l (𝓝 0) := by
  rw [(hd.hasBasis_forwardEBall x).tendsto_right_iff,
    nhds_zero_ennreal_hasBasis_ofReal.tendsto_right_iff]; rfl

/-- Backward-distance convergence characterization: $u(k) \to x$ iff $d(u(k), x) \to 0$. -/
theorem IsTopologyCompatibleAsymmetricEMetric.tendsto_nhds_iff_backward {ι : Type*}
    (hd : IsTopologyCompatibleAsymmetricEMetric d) {l : Filter ι} {u : ι → X} {x : X} :
    Tendsto u l (𝓝 x) ↔ Tendsto (fun k ↦ d (u k) x) l (𝓝 0) := hd.swap.tendsto_nhds_iff_forward

/-- Metrizability of $X$ via $d_{\mathrm{sym}}(x, y) = d(x, y) + d(y, x)$ when $d < \top$. -/
theorem IsTopologyCompatibleAsymmetricEMetric.metrizableSpace
    (hd : IsTopologyCompatibleAsymmetricEMetric d) (hfin : ∀ x y : X, d x y < ⊤) :
    TopologicalSpace.MetrizableSpace X := by
  let dSym : X → X → ℝ := fun x y ↦ (d x y).toReal + (d y x).toReal
  have htri1 : ∀ a b c : X, (d a c).toReal ≤ (d a b).toReal + (d b c).toReal := fun a b c ↦ by
    rw [← ENNReal.toReal_add (hfin a b).ne (hfin b c).ne]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨(hfin a b).ne, (hfin b c).ne⟩)
      (hd.isAsymmetricEMetric.triangle a b c)
  have hd_self : ∀ x : X, dSym x x = 0 := fun x ↦ by
    simp [dSym, hd.isAsymmetricEMetric.self_eq_zero x]
  have hd_tri : ∀ x y z : X, dSym x z ≤ dSym x y + dSym y z := fun x y z ↦ by
    dsimp only [dSym]; linarith [htri1 x y z, htri1 z y x]
  have hd_open : ∀ s : Set X, IsOpen s ↔ ∀ x ∈ s, ∃ ε > 0, ∀ y, dSym x y < ε → y ∈ s := by
    intro s; rw [isOpen_iff_mem_nhds]; refine ⟨fun hs x hx ↦ ?_, fun hs x hx ↦ ?_⟩
    · obtain ⟨ε, hε, hsub⟩ := (hd.hasBasis_forwardEBall x).mem_iff.1 (hs x hx)
      refine ⟨ε, hε, fun y hy ↦ hsub ?_⟩
      rw [mem_forwardEBall, ← ENNReal.ofReal_toReal (hfin x y).ne]
      exact (ENNReal.ofReal_lt_ofReal_iff hε).2
        (by dsimp only [dSym] at hy; linarith [ENNReal.toReal_nonneg (a := d y x)])
    · obtain ⟨ε, hε, hsub⟩ := hs x hx
      refine Filter.mem_of_superset (Filter.inter_mem
        ((hd.hasBasis_forwardEBall x).mem_of_mem (half_pos hε))
        ((hd.hasBasis_backwardEBall x).mem_of_mem (half_pos hε))) fun y hy ↦ hsub y ?_
      dsimp only [dSym]
      linarith [ENNReal.toReal_lt_of_lt_ofReal hy.1, ENNReal.toReal_lt_of_lt_ofReal hy.2]
  have hd_eq : ∀ x y : X, dSym x y = 0 → x = y := fun x y h0 ↦ by
    have hxy0 : (d x y).toReal = 0 := by
      dsimp only [dSym] at h0
      linarith [ENNReal.toReal_nonneg (a := d x y), ENNReal.toReal_nonneg (a := d y x)]
    exact hd.isAsymmetricEMetric.eq_of_eq_zero
      (((ENNReal.toReal_eq_zero_iff (d x y)).1 hxy0).resolve_right (hfin x y).ne)
  let m : MetricSpace X :=
    MetricSpace.ofDistTopology dSym hd_self (fun _ _ ↦ add_comm _ _) hd_tri hd_open hd_eq
  have : TopologicalSpace.PseudoMetrizableSpace X :=
    @UniformSpace.pseudoMetrizableSpace X m.toUniformSpace
      (@_root_.EMetric.instIsCountablyGeneratedUniformity X m.toPseudoEMetricSpace)
  have : T2Space X := hd.t2Space; exact inferInstance
end CompatibleAPI
end AmbientTopology
end Metric

/-! ### Forward Boundedness, Forward Completeness, and Asymmetric Hopf–Rinow Theorem -/

section ForwardCompleteness
namespace Metric
/-- Forward boundedness $s \subseteq B^+_d(x, r)$ for some center $x \in X$ and $r > 0$. -/
@[expose]
def IsForwardBounded {X : Type*} (d : X → X → ℝ≥0∞) (s : Set X) : Prop :=
  ∃ (x : X) (r : ℝ), 0 < r ∧ s ⊆ forwardEBall d x (ENNReal.ofReal r)

lemma isForwardBounded_def {X : Type*} (d : X → X → ℝ≥0∞) (s : Set X) :
    IsForwardBounded d s = (∃ (x : X) (r : ℝ), 0 < r ∧ s ⊆ forwardEBall d x (ENNReal.ofReal r)) :=
  rfl

@[grind =] lemma isForwardBounded_iff {X : Type*} {d : X → X → ℝ≥0∞} {s : Set X} :
    IsForwardBounded d s ↔ ∃ (x : X) (r : ℝ), 0 < r ∧ s ⊆ forwardEBall d x (ENNReal.ofReal r) :=
  Iff.rfl

end Metric

namespace EMetric

/-- Extended forward Cauchy condition $\forall \varepsilon > 0,\; \exists N,\;
\forall N \le i \le j,\; d(u_i, u_j) < \mathrm{ofReal}(\varepsilon)$ for an `ℝ≥0∞`-valued
asymmetric distance `d` (extended counterpart to `_root_.Metric.IsForwardCauchySeq`). -/
@[expose]
def IsForwardCauchySeq {X : Type*} (d : X → X → ℝ≥0∞) (u : ℕ → X) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ i ≥ N, ∀ j ≥ i, d (u i) (u j) < ENNReal.ofReal ε

/-- Definitional unfolding of `PaperLib.EMetric.IsForwardCauchySeq`. -/
lemma isForwardCauchySeq_def {X : Type*} (d : X → X → ℝ≥0∞) (u : ℕ → X) :
    IsForwardCauchySeq d u =
      (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ i ≥ N, ∀ j ≥ i, d (u i) (u j) < ENNReal.ofReal ε) := rfl

/-- Unfolding equivalence for `PaperLib.EMetric.IsForwardCauchySeq`. -/
@[grind =]
lemma isForwardCauchySeq_iff {X : Type*} {d : X → X → ℝ≥0∞} {u : ℕ → X} :
    IsForwardCauchySeq d u ↔
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ i ≥ N, ∀ j ≥ i, d (u i) (u j) < ENNReal.ofReal ε := Iff.rfl

/-- Compatibility between `PaperLib.EMetric.IsForwardCauchySeq` and
`PaperLib.Metric.IsForwardCauchySeq` for any real-valued asymmetric distance `d : X → X → ℝ` lifted
via `ENNReal.ofReal`. -/
@[simp]
theorem isForwardCauchySeq_ofReal_iff {X : Type*} {d : X → X → ℝ} {u : ℕ → X} :
    IsForwardCauchySeq (fun x y ↦ ENNReal.ofReal (d x y)) u ↔
      PaperLib.Metric.IsForwardCauchySeq d u := by
  simp only [isForwardCauchySeq_iff, PaperLib.Metric.isForwardCauchySeq_iff]
  refine forall₂_congr fun ε hε ↦ exists_congr fun N ↦ ?_
  constructor
  · exact fun h m n hm hmn ↦ (ENNReal.ofReal_lt_ofReal_iff hε).mp (h m hm n hmn)
  · exact fun h i hi j hij ↦ (ENNReal.ofReal_lt_ofReal_iff hε).mpr (h i j hi hij)

end EMetric

namespace Metric

/-- Every forward Cauchy sequence has forward-bounded range whenever $d$ takes finite values. -/
theorem isForwardBounded_range_of_isForwardCauchySeq {X : Type*} {d : X → X → ℝ≥0∞}
    (hfin : ∀ x y : X, d x y < ⊤) {u : ℕ → X} (hu : EMetric.IsForwardCauchySeq d u) :
    IsForwardBounded d (range u) := by
  obtain ⟨N, hN⟩ := hu 1 zero_lt_one
  set S : ℝ := ∑ j ∈ Finset.range N, (d (u N) (u j)).toReal
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
  refine ⟨u N, 1 + S, by linarith, ?_⟩
  rintro _ ⟨j, rfl⟩; rw [mem_forwardEBall]
  rcases lt_or_ge j N with hj | hj
  · have hj_le : (d (u N) (u j)).toReal ≤ S :=
      Finset.single_le_sum (f := fun i ↦ (d (u N) (u i)).toReal)
        (fun _ _ ↦ ENNReal.toReal_nonneg) (Finset.mem_range.2 hj)
    rw [← ENNReal.ofReal_toReal (hfin (u N) (u j)).ne]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)
  · exact (hN N le_rfl j hj).trans_le (ENNReal.ofReal_le_ofReal (by linarith))

section TopologicalCompleteness
variable {X : Type*} [TopologicalSpace X]
/-- Forward completeness: every forward Cauchy sequence converges in $X$. -/
@[expose]
def IsForwardComplete (d : X → X → ℝ≥0∞) : Prop :=
  ∀ u : ℕ → X, EMetric.IsForwardCauchySeq d u → ∃ x : X, Tendsto u atTop (𝓝 x)

lemma isForwardComplete_def (d : X → X → ℝ≥0∞) :
    IsForwardComplete d =
      (∀ u : ℕ → X, EMetric.IsForwardCauchySeq d u → ∃ x : X, Tendsto u atTop (𝓝 x)) :=
  rfl

@[grind =] lemma isForwardComplete_iff {d : X → X → ℝ≥0∞} :
    IsForwardComplete d ↔
      ∀ u : ℕ → X, EMetric.IsForwardCauchySeq d u → ∃ x : X, Tendsto u atTop (𝓝 x) :=
  Iff.rfl

/-- Closures of forward-bounded sets are forward bounded under topology compatibility. -/
theorem IsForwardBounded.closure {d : X → X → ℝ≥0∞} (hd : IsTopologyCompatibleAsymmetricEMetric d)
    {s : Set X} (hs : IsForwardBounded d s) : IsForwardBounded d (_root_.closure s) := by
  obtain ⟨x, r, hr, hsub⟩ := hs
  exact ⟨x, r + 1, by linarith,
    (closure_minimal (hsub.trans forwardEBall_subset_forwardEClosedBall)
      (hd.isClosed_forwardEClosedBall x (ENNReal.ofReal r))).trans
      (forwardEClosedBall_subset_forwardEBall
        ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)))⟩

/-- A forward Cauchy sequence with a convergent subsequence converges to the same limit. -/
theorem tendsto_of_isForwardCauchySeq_of_subseq {d : X → X → ℝ≥0∞}
    (hd : IsTopologyCompatibleAsymmetricEMetric d) {u : ℕ → X} (hu : EMetric.IsForwardCauchySeq d u)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {y : X} (hy : Tendsto (u ∘ φ) atTop (𝓝 y)) :
    Tendsto u atTop (𝓝 y) := by
  rw [(hd.hasBasis_forwardEBall y).tendsto_right_iff] at hy ⊢; intro ε hε
  obtain ⟨N, hN⟩ := hu (ε / 2) (half_pos hε)
  obtain ⟨K, hK⟩ := eventually_atTop.1 (hy (ε / 2) (half_pos hε))
  set k : ℕ := max K N; refine eventually_atTop.2 ⟨φ k, fun j hj ↦ ?_⟩
  have hsum : ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) = ENNReal.ofReal ε := by
    rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves]
  exact (hd.isAsymmetricEMetric.triangle y (u (φ k)) (u j)).trans_lt
    ((ENNReal.add_lt_add (hK k (le_max_left K N))
      (hN (φ k) ((le_max_right K N).trans (hφ.id_le k)) j hj)).trans_eq hsum)

/-- An *asymmetric length metric* on $X$ is a finite, jointly continuous, topology-compatible
extended asymmetric metric admitting $L$-Lipschitz connecting paths whenever $d(x, y) < L$. -/
@[expose]
def IsAsymmetricLengthMetric (d : X → X → ℝ≥0∞) : Prop :=
  IsTopologyCompatibleAsymmetricEMetric d ∧ (∀ x y : X, d x y < ⊤) ∧
    Continuous (fun p : X × X ↦ d p.1 p.2) ∧
    ∀ (x y : X) (L : ℝ), (d x y).toReal < L →
      ∃ γ : ℝ → X, ContinuousOn γ (Icc 0 1) ∧ γ 0 = x ∧ γ 1 = y ∧
        ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, s ≤ t →
          d (γ s) (γ t) ≤ ENNReal.ofReal ((t - s) * L)

lemma isAsymmetricLengthMetric_def (d : X → X → ℝ≥0∞) :
    IsAsymmetricLengthMetric d = (IsTopologyCompatibleAsymmetricEMetric d ∧ (∀ x y : X, d x y < ⊤) ∧
      Continuous (fun p : X × X ↦ d p.1 p.2) ∧ ∀ (x y : X) (L : ℝ), (d x y).toReal < L →
        ∃ γ : ℝ → X, ContinuousOn γ (Icc 0 1) ∧ γ 0 = x ∧ γ 1 = y ∧
          ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, s ≤ t →
            d (γ s) (γ t) ≤ ENNReal.ofReal ((t - s) * L)) := rfl

@[grind =] lemma isAsymmetricLengthMetric_iff {d : X → X → ℝ≥0∞} :
    IsAsymmetricLengthMetric d ↔ IsTopologyCompatibleAsymmetricEMetric d ∧ (∀ x y : X, d x y < ⊤) ∧
      Continuous (fun p : X × X ↦ d p.1 p.2) ∧ ∀ (x y : X) (L : ℝ), (d x y).toReal < L →
        ∃ γ : ℝ → X, ContinuousOn γ (Icc 0 1) ∧ γ 0 = x ∧ γ 1 = y ∧
          ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, s ≤ t →
            d (γ s) (γ t) ≤ ENNReal.ofReal ((t - s) * L) := Iff.rfl

lemma IsAsymmetricLengthMetric.isTopologyCompatibleAsymmetricEMetric {d : X → X → ℝ≥0∞}
    (hd : IsAsymmetricLengthMetric d) : IsTopologyCompatibleAsymmetricEMetric d := hd.1

lemma IsAsymmetricLengthMetric.lt_top {d : X → X → ℝ≥0∞} (hd : IsAsymmetricLengthMetric d)
    (x y : X) : d x y < ⊤ := hd.2.1 x y

lemma IsAsymmetricLengthMetric.continuous {d : X → X → ℝ≥0∞} (hd : IsAsymmetricLengthMetric d) :
    Continuous (fun p : X × X ↦ d p.1 p.2) := hd.2.2.1

lemma IsAsymmetricLengthMetric.exists_curve_of_toReal_lt {d : X → X → ℝ≥0∞}
    (hd : IsAsymmetricLengthMetric d) {x y : X} {L : ℝ} (hL : (d x y).toReal < L) :
    ∃ γ : ℝ → X, ContinuousOn γ (Icc 0 1) ∧ γ 0 = x ∧ γ 1 = y ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, s ≤ t →
        d (γ s) (γ t) ≤ ENNReal.ofReal ((t - s) * L) := hd.2.2.2 x y L hL

private lemma tendsto_const_div_nat_add_zero (c a : ℝ) :
    Tendsto (fun n : ℕ ↦ c / ((n : ℝ) + a)) atTop (𝓝 0) := by
  have hden := tendsto_atTop_add_const_right atTop a tendsto_natCast_atTop_atTop
  have hmul : Tendsto (fun n : ℕ ↦ c * ((n : ℝ) + a)⁻¹) atTop (𝓝 (c * 0)) :=
    tendsto_const_nhds.mul hden.inv_tendsto_atTop
  rw [mul_zero] at hmul; exact hmul.congr fun _ ↦ (div_eq_mul_inv _ _).symm

private lemma exists_pos_isCompact_forwardEClosedBall [LocallyCompactSpace X] {d : X → X → ℝ≥0∞}
    (hd : IsTopologyCompatibleAsymmetricEMetric d) (x : X) :
    ∃ r > 0, IsCompact (forwardEClosedBall d x (ENNReal.ofReal r)) := by
  have : T2Space X := hd.t2Space
  obtain ⟨K, hK_nhds, _, hK_comp⟩ := LocallyCompactSpace.local_compact_nhds x univ Filter.univ_mem
  obtain ⟨r, hr_pos, hr_sub⟩ := (hd.hasBasis_forwardEBall x).mem_iff.1 hK_nhds
  exact ⟨r / 2, half_pos hr_pos, hK_comp.of_isClosed_subset (hd.isClosed_forwardEClosedBall x _)
    ((forwardEClosedBall_subset_forwardEBall
      ((ENNReal.ofReal_lt_ofReal_iff hr_pos).2 (half_lt_self hr_pos))).trans hr_sub)⟩

private lemma isCompact_forwardEClosedBall_csSup {d : X → X → ℝ≥0∞}
    (hd : IsAsymmetricLengthMetric d) (hcomp : IsForwardComplete d) (x₀ : X) {S : Set ℝ}
    (hS_def : S = {r : ℝ | 0 < r ∧ IsCompact (forwardEClosedBall d x₀ (ENNReal.ofReal r))})
    (hS_ne : S.Nonempty) (hS_bdd : BddAbove S) :
    IsCompact (forwardEClosedBall d x₀ (ENNReal.ofReal (sSup S))) := by
  classical
  have htc := hd.isTopologyCompatibleAsymmetricEMetric
  have : TopologicalSpace.MetrizableSpace X := htc.metrizableSpace hd.lt_top
  set R := sSup S
  obtain ⟨r₀, hr₀S⟩ := hS_ne
  have hr₀_pos : 0 < r₀ := by rw [hS_def, mem_ofPred_eq] at hr₀S; exact hr₀S.1
  have hR_pos : 0 < R := hr₀_pos.trans_le (le_csSup hS_bdd hr₀S)
  have hlt_comp : ∀ r < R, IsCompact (forwardEClosedBall d x₀ (ENNReal.ofReal r)) := fun r hr ↦ by
    obtain ⟨s, hsS, hs_gt⟩ := exists_lt_of_lt_csSup ⟨r₀, hr₀S⟩ hr
    rw [hS_def, mem_ofPred_eq] at hsS
    exact hsS.2.of_isClosed_subset (htc.isClosed_forwardEClosedBall x₀ _)
      (forwardEClosedBall_mono (ENNReal.ofReal_le_ofReal hs_gt.le))
  rw [isCompact_iff_isSeqCompact]; intro y hy
  let Lseq : ℕ → ℝ := fun n ↦ R + (R / 2) / ((n : ℝ) + 2)
  have hy_lt : ∀ n : ℕ, (d x₀ (y n)).toReal < Lseq n := fun n ↦ by
    have hle : (d x₀ (y n)).toReal ≤ R := by
      simpa [ENNReal.toReal_ofReal hR_pos.le] using ENNReal.toReal_mono ENNReal.ofReal_ne_top (hy n)
    dsimp only [Lseq]; linarith [show 0 < (R / 2) / ((n : ℝ) + 2) by positivity]
  choose γ _ hγ0 hγ1 hγ_lip using fun n ↦ hd.exists_curve_of_toReal_lt (hy_lt n)
  let t : ℕ → ℝ := fun m ↦ 1 - 1 / ((m : ℝ) + 2)
  have ht_Icc : ∀ m, t m ∈ Icc (0 : ℝ) 1 := fun m ↦
    ⟨sub_nonneg.2 (div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) m]) (by positivity)),
      sub_le_self 1 (by positivity)⟩
  have ht_mono : Monotone t := fun _ _ hm ↦ by dsimp only [t]; gcongr
  let rSeq : ℕ → ℝ := fun m ↦ R - (R / 2) / ((m : ℝ) + 2)
  let p : ℕ → ℕ → X := fun m n ↦ if m ≤ n then γ n (t m) else x₀
  have hp_mem : ∀ m n, p m n ∈ forwardEClosedBall d x₀ (ENNReal.ofReal (rSeq m)) := by
    intro m n; dsimp only [p]; split_ifs with hmn
    · have hd0 := hγ_lip n 0 (left_mem_Icc.2 zero_le_one) (t m) (ht_Icc m) (ht_Icc m).1
      rw [hγ0 n, sub_zero] at hd0; refine hd0.trans (ENNReal.ofReal_le_ofReal ?_)
      have hprod : t m * ((R / 2) / ((n : ℝ) + 2)) ≤ (R / 2) / ((m : ℝ) + 2) :=
        (mul_le_of_le_one_left (by positivity) (ht_Icc m).2).trans (by gcongr)
      have hm2_ne : (m : ℝ) + 2 ≠ 0 := by positivity
      have hident : t m * R + (R / 2) / ((m : ℝ) + 2) = rSeq m := by
        dsimp only [t, rSeq]; field_simp; ring
      dsimp only [Lseq]; linarith
    · exact self_mem_forwardEClosedBall htc.isAsymmetricEMetric x₀ _
  obtain ⟨z, -, Φ, hΦ_mono, hz_lim⟩ :=
    (isCompact_univ_pi fun m ↦ hlt_comp (rSeq m) (sub_lt_self R (by positivity))).isSeqCompact
      (x := fun n m ↦ p m n) (fun n m _ ↦ hp_mem m n)
  have hγ_lim : ∀ m, Tendsto (fun k ↦ γ (Φ k) (t m)) atTop (𝓝 (z m)) := fun m ↦
    (tendsto_pi_nhds.1 hz_lim m).congr'
      (eventually_atTop.2 ⟨m, fun k hk ↦ by simp [p, hk.trans (hΦ_mono.id_le k)]⟩)
  have hz_dist : ∀ i j, i ≤ j → d (z i) (z j) ≤ ENNReal.ofReal ((t j - t i) * R) := fun i j hij ↦ by
    have hlim_lhs : Tendsto (fun k ↦ d (γ (Φ k) (t i)) (γ (Φ k) (t j))) atTop (𝓝 (d (z i) (z j))) :=
      hd.continuous.tendsto (z i, z j) |>.comp ((hγ_lim i).prodMk_nhds (hγ_lim j))
    have hinv_zero : Tendsto (fun k : ℕ ↦ (R / 2) / ((Φ k : ℝ) + 2)) atTop (𝓝 0) :=
      (tendsto_const_div_nat_add_zero (R / 2) 2).comp hΦ_mono.tendsto_atTop
    have hlim_rhs : Tendsto (fun k : ℕ ↦ ENNReal.ofReal ((t j - t i) * Lseq (Φ k))) atTop
        (𝓝 (ENNReal.ofReal ((t j - t i) * R))) := by
      refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
      simpa only [Lseq, add_zero] using tendsto_const_nhds.mul (tendsto_const_nhds.add hinv_zero)
    exact le_of_tendsto_of_tendsto hlim_lhs hlim_rhs (Eventually.of_forall fun k ↦
      hγ_lip (Φ k) (t i) (ht_Icc i) (t j) (ht_Icc j) (ht_mono hij))
  have hz_cauchy : EMetric.IsForwardCauchySeq d z := fun ε hε ↦ by
    obtain ⟨N, hN⟩ := eventually_atTop.1
      ((tendsto_const_div_nat_add_zero R 2).eventually_lt_const hε)
    refine ⟨N, fun i hi j hj ↦ (hz_dist i j hj).trans_lt ((ENNReal.ofReal_lt_ofReal_iff hε).2 ?_)⟩
    refine (mul_le_mul_of_nonneg_right (by linarith [(ht_Icc j).2] : t j - t i ≤ 1 / ((i : ℝ) + 2))
      hR_pos.le).trans_lt ?_
    rw [one_div_mul_eq_div]; exact hN i hi
  obtain ⟨zStar, hzStar⟩ := hcomp z hz_cauchy
  have hy_sub_lim : Tendsto (y ∘ Φ) atTop (𝓝 zStar) := by
    rw [(htc.hasBasis_forwardEBall zStar).tendsto_right_iff]; intro ε hε
    have hε3 : 0 < ε / 3 := by positivity
    obtain ⟨m, hd_zStar_zm, htail_bound⟩ :=
      ((((htc.hasBasis_forwardEBall zStar).tendsto_right_iff.1 hzStar) (ε / 3) hε3).and
        ((tendsto_const_div_nat_add_zero (2 * R) 2).eventually_lt_const hε3)).exists
    obtain ⟨K, hK⟩ := eventually_atTop.1
      (((htc.hasBasis_forwardEBall (z m)).tendsto_right_iff.1 (hγ_lim m)) (ε / 3) hε3)
    refine eventually_atTop.2 ⟨K, fun k hk ↦ ?_⟩
    have hd_end : d (γ (Φ k) (t m)) (y (Φ k)) < ENNReal.ofReal (ε / 3) := by
      have hlip := hγ_lip (Φ k) (t m) (ht_Icc m) 1 (right_mem_Icc.2 zero_le_one) (ht_Icc m).2
      rw [hγ1 (Φ k)] at hlip; refine hlip.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hε3).2 ?_)
      have hL_le : Lseq (Φ k) ≤ 2 * R := by
        have hq : (R / 2) / ((Φ k : ℝ) + 2) ≤ R / 2 :=
          div_le_self (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) (Φ k)])
        dsimp only [Lseq]; linarith
      exact ((mul_le_mul_of_nonneg_left hL_le (sub_nonneg.2 (ht_Icc m).2)).trans_eq
        (by dsimp only [t]; ring)).trans_lt htail_bound
    have hsum : ENNReal.ofReal (ε / 3) + (ENNReal.ofReal (ε / 3) + ENNReal.ofReal (ε / 3)) =
        ENNReal.ofReal ε := by
      rw [← ENNReal.ofReal_add hε3.le hε3.le, ← ENNReal.ofReal_add hε3.le (by positivity)]
      congr 1; ring
    have htri1 := htc.isAsymmetricEMetric.triangle zStar (z m) (y (Φ k))
    have htri2 := htc.isAsymmetricEMetric.triangle (z m) (γ (Φ k) (t m)) (y (Φ k))
    exact (htri1.trans (add_le_add_right htri2 _)).trans_lt
      ((ENNReal.add_lt_add hd_zStar_zm (ENNReal.add_lt_add (hK k hk) hd_end)).trans_eq hsum)
  exact ⟨zStar, (htc.isClosed_forwardEClosedBall x₀ _).mem_of_tendsto hy_sub_lim
    (Eventually.of_forall fun k ↦ hy (Φ k)), Φ, hΦ_mono, hy_sub_lim⟩

/-- **Asymmetric Hopf–Rinow–Cohn-Vossen Theorem**: on any locally compact topological space $X$
equipped with an asymmetric length metric $d$ and any basepoint $x_0 \in X$, forward completeness,
compactness of all closed forward-bounded subsets, compactness of $\overline{B^+_d(x_0, r)}$ for
all $r > 0$, and compactness of $\overline{B^+_d(x, r)}$ for all $x \in X$ and $r > 0$ are
equivalent. -/
theorem isForwardComplete_tfae [LocallyCompactSpace X] {d : X → X → ℝ≥0∞}
    (hd : IsAsymmetricLengthMetric d) (x₀ : X) :
    List.TFAE
      [IsForwardComplete d,
       ∀ s : Set X, IsClosed s → IsForwardBounded d s → IsCompact s,
       ∀ r : ℝ, 0 < r → IsCompact (closure (forwardEBall d x₀ (ENNReal.ofReal r))),
       ∀ (x : X) (r : ℝ), 0 < r → IsCompact (closure (forwardEBall d x (ENNReal.ofReal r)))] := by
  classical
  have htc : IsTopologyCompatibleAsymmetricEMetric d := hd.isTopologyCompatibleAsymmetricEMetric
  have : TopologicalSpace.MetrizableSpace X := htc.metrizableSpace hd.lt_top
  tfae_have 2 → 4 := fun h x r hr ↦
    h _ isClosed_closure (IsForwardBounded.closure htc ⟨x, r, hr, Subset.rfl⟩)
  tfae_have 4 → 3 := fun h r hr ↦ h x₀ r hr
  tfae_have 3 → 2 := by
    intro h s hs_cl ⟨x, r, hr_pos, hs_sub⟩
    set R : ℝ := (d x₀ x).toReal + r
    refine (h R (add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg hr_pos)).of_isClosed_subset hs_cl
      fun y hy ↦ subset_closure (mem_forwardEBall.2 ?_)
    have hsum := (ENNReal.ofReal_add (p := (d x₀ x).toReal) ENNReal.toReal_nonneg hr_pos.le).symm
    rw [ENNReal.ofReal_toReal (hd.lt_top x₀ x).ne] at hsum
    exact (htc.isAsymmetricEMetric.triangle x₀ x y).trans_lt
      ((ENNReal.add_lt_add_left (hd.lt_top x₀ x).ne (hs_sub hy)).trans_eq hsum)
  tfae_have 2 → 1 := by
    intro h u hu
    have hcomp_cl : IsCompact (closure (range u)) :=
      h _ isClosed_closure ((isForwardBounded_range_of_isForwardCauchySeq hd.lt_top hu).closure htc)
    obtain ⟨y, _, φ, hφ, hy⟩ := hcomp_cl.isSeqCompact fun n ↦ subset_closure (mem_range_self n)
    exact ⟨y, tendsto_of_isForwardCauchySeq_of_subseq htc hu hφ hy⟩
  tfae_have 1 → 3 := by
    intro hcomp r _
    set S : Set ℝ := {s : ℝ | 0 < s ∧ IsCompact (forwardEClosedBall d x₀ (ENNReal.ofReal s))}
      with hS_def
    obtain ⟨r₀, hr₀_pos, hr₀_comp⟩ := exists_pos_isCompact_forwardEClosedBall htc x₀
    have hr₀S : r₀ ∈ S := ⟨hr₀_pos, hr₀_comp⟩
    have hnot_bdd : ¬ BddAbove S := by
      intro hS_bdd
      set R := sSup S
      have hR_pos : 0 < R := hr₀_pos.trans_le (le_csSup hS_bdd hr₀S)
      have hR_comp := isCompact_forwardEClosedBall_csSup hd hcomp x₀ hS_def ⟨r₀, hr₀S⟩ hS_bdd
      choose sLoc hsLoc_pos hsLoc_comp using
        fun w ↦ exists_pos_isCompact_forwardEClosedBall htc w
      let ρ : X → ℝ := fun w ↦ sLoc w / 2
      have hρ_pos : ∀ w, 0 < ρ w := fun w ↦ half_pos (hsLoc_pos w)
      obtain ⟨F, -, hF_cov⟩ := hR_comp.elim_nhds_subcover
        (fun w ↦ forwardEBall d w (ENNReal.ofReal (ρ w)))
        fun w _ ↦ (htc.hasBasis_forwardEBall w).mem_of_mem (hρ_pos w)
      have hF_ne : F.Nonempty := by
        obtain ⟨w, hwF, -⟩ :=
          mem_iUnion₂.1 (hF_cov (self_mem_forwardEClosedBall htc.isAsymmetricEMetric x₀ _))
        exact ⟨w, hwF⟩
      let η : ℝ := F.inf' hF_ne ρ
      have hη_pos : 0 < η := (Finset.lt_inf'_iff hF_ne).2 fun w _ ↦ hρ_pos w
      have hsub_union : forwardEClosedBall d x₀ (ENNReal.ofReal (R + η / 3)) ⊆
          ⋃ w ∈ F, forwardEClosedBall d w (ENNReal.ofReal (sLoc w)) := by
        intro y hy
        rcases le_or_gt (d x₀ y) (ENNReal.ofReal R) with hy_in | _
        · obtain ⟨w, hwF, hyw⟩ := mem_iUnion₂.1 (hF_cov hy_in)
          refine mem_iUnion₂.2 ⟨w, hwF, forwardEBall_subset_forwardEClosedBall ?_⟩
          exact forwardEBall_mono
            (ENNReal.ofReal_le_ofReal (by dsimp [ρ]; linarith [hsLoc_pos w])) hyw
        · set L' := R + 2 * η / 3 with hL'_def
          have hL'_pos : 0 < L' := by positivity
          have hy_lt_L' : (d x₀ y).toReal < L' := by
            have hle : (d x₀ y).toReal ≤ R + η / 3 := by
              simpa [ENNReal.toReal_ofReal (by positivity : 0 ≤ R + η / 3)] using
                ENNReal.toReal_mono ENNReal.ofReal_ne_top hy
            rw [hL'_def]; linarith
          obtain ⟨g, -, hg0, hg1, hg_lip⟩ := hd.exists_curve_of_toReal_lt hy_lt_L'
          set uStar : ℝ := R / L'
          have huStar_I : uStar ∈ Icc (0 : ℝ) 1 :=
            ⟨div_nonneg hR_pos.le hL'_pos.le, (div_le_one hL'_pos).2 (by rw [hL'_def]; linarith)⟩
          have hd0 : d x₀ (g uStar) ≤ ENNReal.ofReal R := by
            have hd_step := hg_lip 0 (left_mem_Icc.2 zero_le_one) uStar huStar_I huStar_I.1
            rwa [hg0, sub_zero, show uStar * L' = R from div_mul_cancel₀ R hL'_pos.ne'] at hd_step
          have hd1 : d (g uStar) y ≤ ENNReal.ofReal (2 * η / 3) := by
            have hmul : (1 - uStar) * L' = 2 * η / 3 := by
              dsimp only [uStar, L']; have := hL'_pos.ne'; field_simp; ring
            simpa [hg1, hmul] using hg_lip uStar huStar_I 1 (right_mem_Icc.2 zero_le_one) huStar_I.2
          obtain ⟨w, hwF, hgw⟩ := mem_iUnion₂.1 (hF_cov hd0)
          refine mem_iUnion₂.2 ⟨w, hwF, mem_forwardEClosedBall.2 ?_⟩
          exact (htc.isAsymmetricEMetric.triangle w (g uStar) y).trans <|
            (add_le_add (mem_forwardEBall.1 hgw).le hd1).trans <|
              (ENNReal.ofReal_add (hρ_pos w).le (by positivity)).symm.le.trans <|
                ENNReal.ofReal_le_ofReal
                  (by have := Finset.inf'_le ρ hwF; dsimp [ρ] at this ⊢; linarith [hsLoc_pos w])
      have hbig_comp : IsCompact (forwardEClosedBall d x₀ (ENNReal.ofReal (R + η / 3))) :=
        (F.finite_toSet.isCompact_biUnion fun w _ ↦ hsLoc_comp w).of_isClosed_subset
          (htc.isClosed_forwardEClosedBall x₀ _) hsub_union
      linarith [le_csSup hS_bdd (⟨by positivity, hbig_comp⟩ : R + η / 3 ∈ S)]
    obtain ⟨s, hsS, hs_gt⟩ := not_bddAbove_iff.1 hnot_bdd r
    exact hsS.2.of_isClosed_subset isClosed_closure
      ((closure_minimal forwardEBall_subset_forwardEClosedBall
        (htc.isClosed_forwardEClosedBall x₀ _)).trans
        (forwardEClosedBall_mono (ENNReal.ofReal_le_ofReal hs_gt.le)))
  tfae_finish

end TopologicalCompleteness
end Metric
end ForwardCompleteness

/-! ### Concrete Asymmetric Length-Metric Benchmark on $(0, \infty)$ -/

namespace Metric
section PosLogBenchmark
private noncomputable def posLogRealDist (x y : Ioi (0 : ℝ)) : ℝ :=
  |y.1 - x.1| + max 0 (Real.log (x.1 / y.1))

private lemma posLogRealDist_nonneg (x y : Ioi (0 : ℝ)) : 0 ≤ posLogRealDist x y :=
  add_nonneg (abs_nonneg _) (le_max_left 0 _)

private lemma posLogRealDist_eq_sub_log (x y : Ioi (0 : ℝ)) :
    posLogRealDist x y = |y.1 - x.1| + max 0 (Real.log x.1 - Real.log y.1) := by
  rw [posLogRealDist, Real.log_div x.2.ne' y.2.ne']

/-- Asymmetric extended distance $d(x, y) = |y - x| + \max(0, \log(x / y))$ on $(0, \infty)$. -/
@[expose]
noncomputable def posLogAsymmetricEDist (x y : Ioi (0 : ℝ)) : ℝ≥0∞ :=
  ENNReal.ofReal (|y.1 - x.1| + max 0 (Real.log (x.1 / y.1)))

lemma posLogAsymmetricEDist_def (x y : Ioi (0 : ℝ)) :
    posLogAsymmetricEDist x y = ENNReal.ofReal (|y.1 - x.1| + max 0 (Real.log (x.1 / y.1))) := rfl

@[simp, grind =] lemma posLogAsymmetricEDist_apply (x y : Ioi (0 : ℝ)) :
    posLogAsymmetricEDist x y = ENNReal.ofReal (|y.1 - x.1| + max 0 (Real.log (x.1 / y.1))) := rfl

/-- Genuine asymmetry of `PaperLib.Metric.posLogAsymmetricEDist`: $d(2, 1) \ne d(1, 2)$ on
$(0, \infty)$. -/
theorem posLogAsymmetricEDist_two_one_ne_one_two :
    posLogAsymmetricEDist ⟨2, zero_lt_two⟩ ⟨1, zero_lt_one⟩ ≠
      posLogAsymmetricEDist ⟨1, zero_lt_one⟩ ⟨2, zero_lt_two⟩ := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h21 : |(1 : ℝ) - 2| + max 0 (Real.log ((2 : ℝ) / 1)) = 1 + Real.log 2 := by
    rw [show (1 : ℝ) - 2 = -1 by norm_num, abs_neg, abs_one, div_one, max_eq_right hlog2.le]
  have h12 : |(2 : ℝ) - 1| + max 0 (Real.log ((1 : ℝ) / 2)) = 1 := by
    rw [show (2 : ℝ) - 1 = 1 by norm_num, abs_one,
      max_eq_left (Real.log_nonpos (by norm_num) (by norm_num)), add_zero]
  rw [posLogAsymmetricEDist_apply, posLogAsymmetricEDist_apply, h21, h12]
  exact (((ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)).ne).symm

/-- `PaperLib.Metric.posLogAsymmetricEDist` is an extended asymmetric metric on $(0, \infty)$. -/
theorem isAsymmetricEMetric_posLogAsymmetricEDist :
    IsAsymmetricEMetric posLogAsymmetricEDist := by
  refine ⟨fun x y ↦ ?_, fun x y z ↦ ?_⟩
  · change ENNReal.ofReal (posLogRealDist x y) = 0 ↔ x = y; rw [ENNReal.ofReal_eq_zero]
    refine ⟨fun hle ↦ Subtype.ext ?_, fun hxy ↦ ?_⟩
    · dsimp only [posLogRealDist] at hle
      have habs : |y.1 - x.1| ≤ 0 := by linarith [le_max_left 0 (Real.log (x.1 / y.1))]
      linarith [abs_nonneg (y.1 - x.1), sub_eq_zero.1 (abs_nonpos_iff.1 habs)]
    · subst hxy; simp [posLogRealDist, div_self x.2.ne']
  · change ENNReal.ofReal (posLogRealDist x z) ≤
        ENNReal.ofReal (posLogRealDist x y) + ENNReal.ofReal (posLogRealDist y z)
    rw [← ENNReal.ofReal_add (posLogRealDist_nonneg x y) (posLogRealDist_nonneg y z)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [posLogRealDist_eq_sub_log, posLogRealDist_eq_sub_log, posLogRealDist_eq_sub_log]
    have habs : |z.1 - x.1| ≤ |y.1 - x.1| + |z.1 - y.1| := by
      simpa [show (z.1 - y.1) + (y.1 - x.1) = z.1 - x.1 by ring, add_comm] using
        abs_add_le (z.1 - y.1) (y.1 - x.1)
    have hmax : max 0 (Real.log x.1 - Real.log z.1) ≤
        max 0 (Real.log x.1 - Real.log y.1) + max 0 (Real.log y.1 - Real.log z.1) :=
      max_le (add_nonneg (le_max_left 0 _) (le_max_left 0 _))
        (by linarith [le_max_right 0 (Real.log x.1 - Real.log y.1),
          le_max_right 0 (Real.log y.1 - Real.log z.1)])
    linarith

private lemma continuous_posLogAsymmetricEDist :
    Continuous (fun p : Ioi (0 : ℝ) × Ioi (0 : ℝ) ↦ posLogAsymmetricEDist p.1 p.2) := by
  have hx : Continuous (fun p : Ioi (0 : ℝ) × Ioi (0 : ℝ) ↦ p.1.1) :=
    continuous_subtype_val.comp continuous_fst
  have hy : Continuous (fun p : Ioi (0 : ℝ) × Ioi (0 : ℝ) ↦ p.2.1) :=
    continuous_subtype_val.comp continuous_snd
  have hlog : Continuous (fun p : Ioi (0 : ℝ) × Ioi (0 : ℝ) ↦ Real.log (p.1.1 / p.2.1)) :=
    (hx.div hy fun p ↦ p.2.2.ne').log fun p ↦ div_ne_zero p.1.2.ne' p.2.2.ne'
  exact ENNReal.continuous_ofReal.comp ((hy.sub hx).abs.add (continuous_const.max hlog))

private lemma hasBasis_forwardEBall_of_dist_le {Y : Type*} [MetricSpace Y] {d : Y → Y → ℝ≥0∞}
    (hd : IsAsymmetricEMetric d) (hcont : Continuous (fun p : Y × Y ↦ d p.1 p.2))
    (hge : ∀ x y : Y, ENNReal.ofReal (dist y x) ≤ d x y) (x : Y) :
    (𝓝 x).HasBasis (fun r : ℝ ↦ 0 < r) (fun r ↦ forwardEBall d x (ENNReal.ofReal r)) := by
  rw [Filter.hasBasis_iff]; refine fun U ↦ ⟨fun hU ↦ ?_, fun ⟨r, hr, hsub⟩ ↦ ?_⟩
  · obtain ⟨r, hr, hball⟩ := _root_.Metric.nhds_basis_ball.mem_iff.1 hU
    exact ⟨r, hr, fun y hy ↦ hball <| _root_.Metric.mem_ball.2 <|
      (ENNReal.ofReal_lt_ofReal_iff hr).1 ((hge x y).trans_lt hy)⟩
  · exact Filter.mem_of_superset ((isOpen_Iio.preimage
      (hcont.comp (continuous_const.prodMk continuous_id))).mem_nhds
      (self_mem_forwardEBall hd (ENNReal.ofReal_pos.2 hr))) hsub

/-- `posLogAsymmetricEDist` is compatible with the Euclidean subtype topology on $(0, \infty)$. -/
theorem isTopologyCompatibleAsymmetricEMetric_posLogAsymmetricEDist :
    IsTopologyCompatibleAsymmetricEMetric posLogAsymmetricEDist := by
  refine ⟨isAsymmetricEMetric_posLogAsymmetricEDist,
    hasBasis_forwardEBall_of_dist_le isAsymmetricEMetric_posLogAsymmetricEDist
      continuous_posLogAsymmetricEDist fun x y ↦ ENNReal.ofReal_le_ofReal ?_,
    hasBasis_forwardEBall_of_dist_le isAsymmetricEMetric_posLogAsymmetricEDist.swap
      (continuous_posLogAsymmetricEDist.comp continuous_swap)
      fun x y ↦ ENNReal.ofReal_le_ofReal ?_⟩
  · change |y.1 - x.1| ≤ _; linarith [le_max_left 0 (Real.log (x.1 / y.1))]
  · change |y.1 - x.1| ≤ _; rw [abs_sub_comm]; linarith [le_max_left 0 (Real.log (y.1 / x.1))]

private noncomputable def posLogPotential (u : ℝ) : ℝ := u + Real.log u

private lemma strictMonoOn_posLogPotential : StrictMonoOn posLogPotential (Ioi 0) :=
  fun _ ha _ _ hab ↦ add_lt_add hab (Real.log_lt_log ha hab)

private def lerpClamp (a b t : ℝ) : ℝ := (1 - max 0 (min 1 t)) * a + max 0 (min 1 t) * b

private lemma continuous_lerpClamp (a b : ℝ) : Continuous (lerpClamp a b) := by
  have hc : Continuous (fun t : ℝ ↦ max 0 (min 1 t)) :=
    continuous_const.max (continuous_const.min continuous_id)
  exact ((continuous_const.sub hc).mul continuous_const).add (hc.mul continuous_const)

private lemma lerpClamp_of_mem (a b : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    lerpClamp a b t = (1 - t) * a + t * b := by
  simp [lerpClamp, min_eq_right ht.2, max_eq_right ht.1]

private lemma lerpClamp_mem_Icc {a b : ℝ} (hab : a ≤ b) (t : ℝ) : lerpClamp a b t ∈ Icc a b := by
  have h0 : 0 ≤ max 0 (min 1 t) := le_max_left 0 _
  have h1 : max 0 (min 1 t) ≤ 1 := max_le zero_le_one (min_le_left 1 t)
  dsimp only [lerpClamp]; exact ⟨by nlinarith, by nlinarith⟩

/-- `PaperLib.Metric.posLogAsymmetricEDist` is an asymmetric length metric on $(0, \infty)$. -/
theorem isAsymmetricLengthMetric_posLogAsymmetricEDist :
    IsAsymmetricLengthMetric posLogAsymmetricEDist := by
  refine ⟨isTopologyCompatibleAsymmetricEMetric_posLogAsymmetricEDist,
    fun _ _ ↦ ENNReal.ofReal_lt_top, continuous_posLogAsymmetricEDist, fun x y L hL ↦ ?_⟩
  rw [show (posLogAsymmetricEDist x y).toReal = posLogRealDist x y from
    ENNReal.toReal_ofReal (posLogRealDist_nonneg x y)] at hL
  rcases le_total x.1 y.1 with hxy | hyx
  · let γ : ℝ → Ioi (0 : ℝ) := fun t ↦
      ⟨lerpClamp x.1 y.1 t, mem_Ioi.2 ((mem_Ioi.1 x.2).trans_le (lerpClamp_mem_Icc hxy t).1)⟩
    refine ⟨γ, (Continuous.subtype_mk (continuous_lerpClamp x.1 y.1) _).continuousOn,
      Subtype.ext (by simp [γ, lerpClamp]), Subtype.ext (by simp [γ, lerpClamp]),
      fun s hs t ht hst ↦ ?_⟩
    have hmono : (γ s).1 ≤ (γ t).1 := by
      change lerpClamp x.1 y.1 s ≤ lerpClamp x.1 y.1 t
      rw [lerpClamp_of_mem _ _ hs, lerpClamp_of_mem _ _ ht]; nlinarith
    have hxy_dist : posLogRealDist x y = y.1 - x.1 := by
      rw [posLogRealDist, abs_of_nonneg (sub_nonneg.2 hxy),
        max_eq_left (Real.log_nonpos (div_nonneg x.2.le y.2.le) ((div_le_one y.2).2 hxy)), add_zero]
    rw [posLogAsymmetricEDist_apply, max_eq_left
      (Real.log_nonpos (div_nonneg (γ s).2.le (γ t).2.le) ((div_le_one (γ t).2).2 hmono)),
      add_zero, abs_of_nonneg (sub_nonneg.2 hmono)]
    refine ENNReal.ofReal_le_ofReal ?_
    change lerpClamp x.1 y.1 t - lerpClamp x.1 y.1 s ≤ (t - s) * L
    rw [lerpClamp_of_mem _ _ hs, lerpClamp_of_mem _ _ ht]; nlinarith [hL, hst, hxy_dist]
  · have hsub_Ioi : Icc y.1 x.1 ⊆ Ioi 0 := fun _ hu ↦ y.2.trans_le hu.1
    have hΦ_cont : ContinuousOn posLogPotential (Icc y.1 x.1) :=
      (continuousOn_id.add (Real.continuousOn_log.mono fun _ hu ↦ ne_of_gt hu)).mono hsub_Ioi
    have hΦ_strict : StrictMonoOn posLogPotential (Icc y.1 x.1) :=
      strictMonoOn_posLogPotential.mono hsub_Ioi
    have himg : posLogPotential '' Icc y.1 x.1 = Icc (posLogPotential y.1) (posLogPotential x.1) :=
      hΦ_cont.image_Icc_of_monotoneOn hyx hΦ_strict.monotoneOn
    let iso : Icc y.1 x.1 ≃o Icc (posLogPotential y.1) (posLogPotential x.1) :=
      (hΦ_strict.orderIso _ _).trans (Set.orderIsoOfEq _ _ himg)
    have hΦ_le : posLogPotential y.1 ≤ posLogPotential x.1 :=
      hΦ_strict.monotoneOn (left_mem_Icc.2 hyx) (right_mem_Icc.2 hyx) hyx
    let target : ℝ → Icc (posLogPotential y.1) (posLogPotential x.1) := fun t ↦
      ⟨lerpClamp (posLogPotential y.1) (posLogPotential x.1) (1 - t),
        lerpClamp_mem_Icc hΦ_le (1 - t)⟩
    have htarget_cont : Continuous target := Continuous.subtype_mk
      ((continuous_lerpClamp _ _).comp (continuous_const.sub continuous_id)) _
    let γ : ℝ → Ioi (0 : ℝ) := fun t ↦ ⟨(iso.symm (target t)).1, hsub_Ioi (iso.symm (target t)).2⟩
    have hγ_cont : Continuous γ :=
      Continuous.subtype_mk (continuous_subtype_val.comp (iso.symm.continuous.comp htarget_cont)) _
    have hΦ_γ : ∀ t, posLogPotential (γ t).1 = (target t).1 := fun t ↦ by
      change (iso (iso.symm (target t))).1 = (target t).1; rw [iso.apply_symm_apply]
    refine ⟨γ, hγ_cont.continuousOn,
      Subtype.ext (strictMonoOn_posLogPotential.injOn (γ 0).2 x.2
        (by simpa [target, lerpClamp] using hΦ_γ 0)),
      Subtype.ext (strictMonoOn_posLogPotential.injOn (γ 1).2 y.2
        (by simpa [target, lerpClamp] using hΦ_γ 1)), fun s hs t ht hst ↦ ?_⟩
    have hs1 : 1 - s ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.2 hs.2, sub_le_self 1 hs.1⟩
    have ht1 : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.2 ht.2, sub_le_self 1 ht.1⟩
    have htar_le : target t ≤ target s := by
      change (target t).1 ≤ (target s).1; dsimp only [target]
      rw [lerpClamp_of_mem _ _ ht1, lerpClamp_of_mem _ _ hs1]; nlinarith [hst, hΦ_le]
    have hγ_anti : (γ t).1 ≤ (γ s).1 := iso.symm.monotone htar_le
    have hyx_dist : posLogRealDist x y = posLogPotential x.1 - posLogPotential y.1 := by
      rw [posLogRealDist_eq_sub_log, abs_of_nonpos (sub_nonpos.2 hyx), neg_sub,
        max_eq_right (sub_nonneg.2 (Real.log_le_log y.2 hyx))]; dsimp only [posLogPotential]; ring
    rw [posLogAsymmetricEDist_apply,
      max_eq_right (Real.log_nonneg ((one_le_div (γ t).2).2 hγ_anti)),
      Real.log_div (γ s).2.ne' (γ t).2.ne', abs_of_nonpos (sub_nonpos.2 hγ_anti), neg_sub]
    refine ENNReal.ofReal_le_ofReal ?_
    have hpot_diff : ((γ s).1 - (γ t).1) + (Real.log (γ s).1 - Real.log (γ t).1) =
        (target s).1 - (target t).1 := by
      rw [← hΦ_γ s, ← hΦ_γ t]; dsimp only [posLogPotential]; ring
    rw [hpot_diff]; dsimp only [target]
    rw [lerpClamp_of_mem _ _ hs1, lerpClamp_of_mem _ _ ht1]; nlinarith [hL, hst, hyx_dist]

/-- `PaperLib.Metric.posLogAsymmetricEDist` is forward complete on $(0, \infty)$. -/
theorem isForwardComplete_posLogAsymmetricEDist :
    IsForwardComplete posLogAsymmetricEDist := by
  intro u hu
  have hcauchy : CauchySeq (fun k : ℕ ↦ (u k).1) := by
    rw [_root_.Metric.cauchySeq_iff]; intro ε hε; obtain ⟨N, hN⟩ := hu ε hε
    refine ⟨N, fun i hi j hj ↦ ?_⟩
    wlog hij : i ≤ j generalizing i j
    · rw [dist_comm]; exact this j hj i hi (le_of_not_ge hij)
    have hlt := (ENNReal.ofReal_lt_ofReal_iff hε).1 (hN i hi j hij)
    rw [Real.dist_eq, abs_sub_comm]; linarith [le_max_left 0 (Real.log ((u i).1 / (u j).1)), hlt]
  obtain ⟨c, hc⟩ := cauchySeq_tendsto_of_complete hcauchy
  obtain ⟨N, hN⟩ := hu 1 zero_lt_one
  have hge_floor : ∀ᶠ j in atTop, (u N).1 / Real.exp 1 ≤ (u j).1 := by
    refine eventually_atTop.2 ⟨N, fun j hj ↦ ?_⟩
    have hlt1 := (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).1 (hN N le_rfl j hj)
    have hlog_lt : Real.log ((u N).1 / (u j).1) < 1 := by
      linarith [le_max_right 0 (Real.log ((u N).1 / (u j).1)), abs_nonneg ((u j).1 - (u N).1)]
    have hexp_lt : (u N).1 / (u j).1 < Real.exp 1 := by
      rw [← Real.exp_log (div_pos (u N).2 (u j).2)]; exact Real.exp_lt_exp.2 hlog_lt
    exact (div_le_iff₀ (Real.exp_pos 1)).2 (by linarith [(div_lt_iff₀ (u j).2).1 hexp_lt])
  exact ⟨⟨c, (div_pos (u N).2 (Real.exp_pos 1)).trans_le (ge_of_tendsto hc hge_floor)⟩,
    tendsto_subtype_rng.2 hc⟩

/-- Closed forward-bounded subsets of $(0, \infty)$ under `posLogAsymmetricEDist` are compact. -/
theorem isCompact_of_isClosed_of_isForwardBounded_posLogAsymmetricEDist {s : Set (Ioi (0 : ℝ))}
    (hs_closed : IsClosed s) (hs_bdd : IsForwardBounded posLogAsymmetricEDist s) :
    IsCompact s := by
  have : LocallyCompactSpace (Ioi (0 : ℝ)) := isOpen_Ioi.locallyCompactSpace
  have h12 :=
    (isForwardComplete_tfae isAsymmetricLengthMetric_posLogAsymmetricEDist ⟨1, zero_lt_one⟩).out 1 2
  exact h12.1 isForwardComplete_posLogAsymmetricEDist s hs_closed hs_bdd

/-- $u_k = 1 / (k + 1)$ is forward Cauchy for $(x, y) \mapsto d(y, x)$ on $(0, \infty)$. -/
theorem isForwardCauchySeq_swap_posLogAsymmetricEDist_inv_succ :
    EMetric.IsForwardCauchySeq (fun x y ↦ posLogAsymmetricEDist y x)
      (fun k : ℕ ↦ (⟨1 / ((k : ℝ) + 1), mem_Ioi.2 (by positivity)⟩ : Ioi (0 : ℝ))) := by
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((tendsto_const_div_nat_add_zero 1 1).eventually_lt_const hε)
  refine ⟨N, fun i hi j hj ↦ ?_⟩
  have hij_le : 1 / ((j : ℝ) + 1) ≤ 1 / ((i : ℝ) + 1) := by gcongr
  have hlog_nonpos : Real.log ((1 / ((j : ℝ) + 1)) / (1 / ((i : ℝ) + 1))) ≤ 0 :=
    Real.log_nonpos (by positivity) ((div_le_one (by positivity)).2 hij_le)
  dsimp only; rw [posLogAsymmetricEDist_apply, max_eq_left hlog_nonpos, add_zero,
    abs_of_nonneg (sub_nonneg.2 hij_le)]
  have hj_nonneg : (0 : ℝ) ≤ 1 / ((j : ℝ) + 1) := by positivity
  exact (ENNReal.ofReal_lt_ofReal_iff hε).2 (by linarith [hN i hi])

/-- The transpose metric $(x, y) \mapsto \mathrm{posLogAsymmetricEDist}(y, x)$ on $(0, \infty)$ is
not forward complete. -/
theorem not_isForwardComplete_swap_posLogAsymmetricEDist :
    ¬ IsForwardComplete (fun x y : Ioi (0 : ℝ) ↦ posLogAsymmetricEDist y x) := by
  intro hcomp; obtain ⟨x, hx⟩ := hcomp _ isForwardCauchySeq_swap_posLogAsymmetricEDist_inv_succ
  exact x.2.ne' (tendsto_nhds_unique (continuous_subtype_val.tendsto x |>.comp hx)
    (tendsto_const_div_nat_add_zero 1 1))
end PosLogBenchmark
end Metric
end PaperLib
end
