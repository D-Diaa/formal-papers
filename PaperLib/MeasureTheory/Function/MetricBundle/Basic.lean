module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.NullMeasurable

import Mathlib.Analysis.Real.Cardinality
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
import Mathlib.SetTheory.Cardinal.Continuum

/-!
# Metric Bundles, $L^p$-Direct Integrals, and $L^p$-Continuum Products

This module develops the topological and measure-theoretic foundations of metric bundles and their
$L^p$-direct integrals:
- **Metric bundles (`MetricBundle`)**: continuous surjections $\pi : E \to \Omega$ with fiberwise
  metrics compatible with the subspace topology and local fiberwise-isometric trivializations
  $\Phi_U : \pi^{-1}(U) \simeq_t U \times X$ onto a typical metric fiber $(X, d_X)$, together with
  the canonical trivial bundle `MetricBundle.trivial`, measurability of the fiberwise distance
  function (`MetricBundle.IsMeasurable`), and $\mu$-measurable sections
  (`MetricBundle.IsMeasurableSection`).
- **$L^p$-direct integrals (`LpDirectIntegral`) and $L^p$-continuum products (`LpContinuumProd`)**:
  for $p \in [1, \infty)$, metric spaces of $\mu$-almost-everywhere equivalence classes of
  $\mu$-measurable sections (resp. maps into $X$) at finite $L^p$-distance from a base section
  $s_0$ (resp. base map $f_0$), with canonical isometric equivalences identifying the $L^p$-direct
  integral of the trivial bundle with `LpContinuumProd` and identifying
  `LpContinuumProd Ω μ Y p 0` with the classical Bochner space
  `MeasureTheory.Lp Y (ENNReal.ofReal p) μ` for any separable normed additive group $Y$.
- **Nontrivial witnesses and sharpness**: positive witnesses on trivial bundles over $\mathbb{R}$
  and a negative witness on a discrete non-separable typical fiber (Nedoma's pathology) showing
  that separability of the typical fiber cannot be dropped from `MetricBundle.IsMeasurable`.

## Main definitions

- `PaperLib.MeasureTheory.MetricBundle`, `PaperLib.MeasureTheory.MetricBundle.fiberDist`,
  `PaperLib.MeasureTheory.MetricBundle.pairDist`, `PaperLib.MeasureTheory.MetricBundle.trivial`,
  `PaperLib.MeasureTheory.MetricBundle.fiberwiseDist`,
  `PaperLib.MeasureTheory.MetricBundle.IsMeasurable`,
  `PaperLib.MeasureTheory.MetricBundle.IsMeasurableSection`.
- `PaperLib.MeasureTheory.LpDirectIntegral`, `PaperLib.MeasureTheory.LpDirectIntegral.mk`,
  `PaperLib.MeasureTheory.LpDirectIntegral.mkOfSection`,
  `PaperLib.MeasureTheory.LpDirectIntegral.base`,
  `PaperLib.MeasureTheory.LpDirectIntegral.instMetricSpace`.
- `PaperLib.MeasureTheory.LpContinuumProd`, `PaperLib.MeasureTheory.LpContinuumProd.mk`,
  `PaperLib.MeasureTheory.LpContinuumProd.base`,
  `PaperLib.MeasureTheory.LpContinuumProd.instMetricSpace`,
  `PaperLib.MeasureTheory.LpContinuumProd.isometryEquivLpDirectIntegralTrivial`,
  `PaperLib.MeasureTheory.LpContinuumProd.isometryEquivLp`.

## Main results

- `PaperLib.MeasureTheory.isMeasurable_trivial_real`,
  `PaperLib.MeasureTheory.not_isMeasurable_trivial_real_discrete_setReal`,
  `PaperLib.MeasureTheory.isMeasurableSection_trivial_zero_real`,
  `PaperLib.MeasureTheory.not_isMeasurableSection_trivial_shift_real`,
  `PaperLib.MeasureTheory.nontrivial_lpDirectIntegral_trivial_real`.

## References

- A. Naor and L. Silberman, *Poincaré inequalities, embeddings, and wild groups*,
  Compos. Math. **147** (2011), 1546–1572, doi:10.1112/s0010437x11005343.
- V. I. Bogachev, *Measure Theory. Vol. I, II*, Springer, 2007,
  doi:10.1007/978-3-540-34514-5.
- A. S. Kechris, *Classical Descriptive Set Theory*, Springer, 1995,
  doi:10.1007/978-1-4612-4190-4.
-/

public section

open Filter Function Set TopologicalSpace Topology
open _root_.MeasureTheory
open scoped ENNReal MeasureTheory

namespace PaperLib.MeasureTheory

/-- Lift `[Fact (1 ≤ p)]` in `ℝ` to `[Fact (1 ≤ ENNReal.ofReal p)]` in `ℝ≥0∞`. -/
theorem fact_one_le_ofReal {p : ℝ} [hp : Fact (1 ≤ p)] : Fact (1 ≤ ENNReal.ofReal p) :=
  ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp.out⟩

local instance instFactOneLeOfReal {p : ℝ} [Fact (1 ≤ p)] : Fact (1 ≤ ENNReal.ofReal p) :=
  fact_one_le_ofReal

/-! ### Metric Bundles, Fiberwise Distance, and Measurable Sections -/

/-- A *metric bundle* over a topological space $\Omega$ with typical metric fiber $(X, d_X)$ is a
continuous surjective map $\pi : E \to \Omega$ equipped with a metric $d_z$ on each fiber
$E_z := \pi^{-1}(z)$ inducing the subspace topology, together with local homeomorphic
trivializations $\Phi_U : \pi^{-1}(U) \simeq_t U \times X$ over an open cover of $\Omega$ that
preserve base points and restrict to isometries $(E_z, d_z) \to (X, d_X)$ on every fiber
$z \in U$. -/
structure MetricBundle (Ω E X : Type*) [TopologicalSpace Ω] [TopologicalSpace E]
    [MetricSpace X] where
  /-- The bundle projection $\pi : E \to \Omega$. -/
  proj : E → Ω
  /-- Continuity of the bundle projection. -/
  continuous_proj : Continuous proj
  /-- Surjectivity of the bundle projection. -/
  surjective_proj : Surjective proj
  /-- The metric structure on each fiber $\pi^{-1}(z)$. -/
  fiberMetric : ∀ z : Ω, MetricSpace {u : E // proj u = z}
  /-- Each fiber metric induces the subspace topology inherited from `E`. -/
  fiberMetric_topology_eq :
    ∀ z : Ω, (fiberMetric z).toUniformSpace.toTopologicalSpace = instTopologicalSpaceSubtype
  /-- Existence of fiberwise-isometric local trivializations around every base point. -/
  localTriv : ∀ z : Ω, ∃ (U : Set Ω), IsOpen U ∧ z ∈ U ∧
    ∃ (Φ : proj ⁻¹' U ≃ₜ U × X),
      (∀ u, (Φ u).1.1 = proj u.1) ∧
      ∀ (z' : Ω) (hz' : z' ∈ U),
        @Isometry {u : E // proj u = z'} X (fiberMetric z').toPseudoEMetricSpace _
          (fun u ↦ (Φ ⟨u.1, by change proj u.1 ∈ U; rw [u.2]; exact hz'⟩).2)

namespace MetricBundle

section Basic

variable {Ω E X : Type*} [TopologicalSpace Ω] [TopologicalSpace E] [MetricSpace X]
variable (B : MetricBundle Ω E X)

/-- The distance between two points `u, v` in the fiber $\pi^{-1}(z)$ of a metric bundle `B`. -/
def fiberDist (z : Ω) (u v : {u : E // B.proj u = z}) : ℝ :=
  @dist _ (B.fiberMetric z).toPseudoMetricSpace.toDist u v

/-- Equational unfolding of `MetricBundle.fiberDist`. -/
theorem fiberDist_def (z : Ω) (u v : {u : E // B.proj u = z}) :
    B.fiberDist z u v = @dist _ (B.fiberMetric z).toPseudoMetricSpace.toDist u v := by
  rfl

@[simp, grind =]
theorem fiberDist_self (z : Ω) (u : {u : E // B.proj u = z}) : B.fiberDist z u u = 0 :=
  @dist_self _ (B.fiberMetric z).toPseudoMetricSpace u

/-- Fiberwise distance is nonnegative. -/
theorem fiberDist_nonneg (z : Ω) (u v : {u : E // B.proj u = z}) : 0 ≤ B.fiberDist z u v :=
  @dist_nonneg _ (B.fiberMetric z).toPseudoMetricSpace u v

/-- Fiberwise distance is symmetric. -/
theorem fiberDist_comm (z : Ω) (u v : {u : E // B.proj u = z}) :
    B.fiberDist z u v = B.fiberDist z v u :=
  @dist_comm _ (B.fiberMetric z).toPseudoMetricSpace u v

/-- Triangle inequality for the fiberwise distance. -/
theorem fiberDist_triangle (z : Ω) (u v w : {u : E // B.proj u = z}) :
    B.fiberDist z u w ≤ B.fiberDist z u v + B.fiberDist z v w :=
  @dist_triangle _ (B.fiberMetric z).toPseudoMetricSpace u v w

@[simp, grind =]
theorem fiberDist_eq_zero (z : Ω) (u v : {u : E // B.proj u = z}) :
    B.fiberDist z u v = 0 ↔ u = v :=
  @dist_eq_zero _ (B.fiberMetric z) u v

/-- Totalized fiberwise distance on pairs of points in `E`: equals `B.fiberDist` when `u` and `v`
lie in the same fiber, and `0` otherwise. -/
noncomputable def pairDist (u v : E) : ℝ :=
  @dite ℝ (B.proj u = B.proj v) (Classical.propDecidable _)
    (fun h ↦ B.fiberDist (B.proj u) ⟨u, rfl⟩ ⟨v, h.symm⟩) (fun _ ↦ 0)

/-- Equational unfolding of `MetricBundle.pairDist`. -/
theorem pairDist_def (u v : E) :
    B.pairDist u v =
      @dite ℝ (B.proj u = B.proj v) (Classical.propDecidable _)
        (fun h ↦ B.fiberDist (B.proj u) ⟨u, rfl⟩ ⟨v, h.symm⟩) (fun _ ↦ 0) := by
  rfl

/-- On points lying in the same fiber $\pi^{-1}(z)$, `pairDist` agrees with `fiberDist`. -/
theorem pairDist_eq_fiberDist {z : Ω} {u v : E} (hu : B.proj u = z) (hv : B.proj v = z) :
    B.pairDist u v = B.fiberDist z ⟨u, hu⟩ ⟨v, hv⟩ := by
  have huv : B.proj u = B.proj v := hu.trans hv.symm
  rw [pairDist, dite_eq_left huv]
  subst hu
  rfl

@[simp, grind =]
theorem pairDist_self (u : E) : B.pairDist u u = 0 := by
  rw [B.pairDist_eq_fiberDist rfl rfl, B.fiberDist_self]

/-- `pairDist` is always nonnegative. -/
theorem pairDist_nonneg (u v : E) : 0 ≤ B.pairDist u v := by
  rw [pairDist]
  split_ifs with h
  · exact B.fiberDist_nonneg _ _ _
  · exact le_rfl

/-- `pairDist` is symmetric. -/
theorem pairDist_comm (u v : E) : B.pairDist u v = B.pairDist v u := by
  by_cases h : B.proj u = B.proj v
  · rw [B.pairDist_eq_fiberDist rfl h.symm, B.pairDist_eq_fiberDist h.symm rfl, B.fiberDist_comm]
  · rw [pairDist, dite_eq_right h, pairDist, dite_eq_right (Ne.symm h)]

/-- Triangle inequality for `pairDist` when three points lie in the same fiber. -/
theorem pairDist_triangle_of_eq {z : Ω} {u v w : E} (hu : B.proj u = z) (hv : B.proj v = z)
    (hw : B.proj w = z) : B.pairDist u w ≤ B.pairDist u v + B.pairDist v w := by
  rw [B.pairDist_eq_fiberDist hu hw, B.pairDist_eq_fiberDist hu hv, B.pairDist_eq_fiberDist hv hw]
  exact B.fiberDist_triangle z ⟨u, hu⟩ ⟨v, hv⟩ ⟨w, hw⟩

/-- On points in the same fiber, `pairDist u v = 0` iff `u = v`. -/
theorem pairDist_eq_zero_iff_of_eq {u v : E} (h : B.proj u = B.proj v) :
    B.pairDist u v = 0 ↔ u = v := by
  rw [B.pairDist_eq_fiberDist rfl h.symm, B.fiberDist_eq_zero, Subtype.mk.injEq]

/-- The fiberwise distance function $\delta : E \times_\Omega E \to \mathbb{R}$,
$\delta(u, v) = d_{\pi(u)}(u, v)$. -/
def fiberwiseDist (p : {p : E × E // B.proj p.1 = B.proj p.2}) : ℝ :=
  B.fiberDist (B.proj p.1.1) ⟨p.1.1, rfl⟩ ⟨p.1.2, p.2.symm⟩

/-- Equational unfolding of `MetricBundle.fiberwiseDist`. -/
theorem fiberwiseDist_def (p : {p : E × E // B.proj p.1 = B.proj p.2}) :
    B.fiberwiseDist p = B.fiberDist (B.proj p.1.1) ⟨p.1.1, rfl⟩ ⟨p.1.2, p.2.symm⟩ := by
  rfl

/-- A metric bundle `B` is *measurable* if its fiberwise distance function
$\delta : E \times_\Omega E \to \mathbb{R}$ is measurable with respect to the restriction of the
product Borel $\sigma$-algebra $\mathcal{B}(E) \otimes \mathcal{B}(E)$ to $E \times_\Omega E$. -/
class IsMeasurable : Prop where
  /-- Measurability of `B.fiberwiseDist` with respect to the subspace $\sigma$-algebra of
  `borel E × borel E`. -/
  measurable_fiberwiseDist :
    @Measurable {p : E × E // B.proj p.1 = B.proj p.2} ℝ
      (@Subtype.instMeasurableSpace (E × E) _ (@Prod.instMeasurableSpace E E (borel E) (borel E)))
      inferInstance B.fiberwiseDist

/-- Equational unfolding of `MetricBundle.IsMeasurable`. -/
theorem isMeasurable_iff :
    B.IsMeasurable ↔
      @Measurable {p : E × E // B.proj p.1 = B.proj p.2} ℝ
        (@Subtype.instMeasurableSpace (E × E) _ (@Prod.instMeasurableSpace E E (borel E) (borel E)))
        inferInstance B.fiberwiseDist :=
  ⟨fun h ↦ h.measurable_fiberwiseDist, fun h ↦ ⟨h⟩⟩

/-- A section $s : \Omega \to E$ of a metric bundle `B` is *$\mu$-measurable* if $\pi(s(z)) = z$
for all $z \in \Omega$ and $s$ is $\mu$-null-measurable with respect to the Borel $\sigma$-algebra
$\mathcal{B}(E)$ (equivalently, $s^{-1}(U)$ is $\mu$-measurable for every open $U \subseteq E$). -/
@[expose] def IsMeasurableSection [MeasurableSpace Ω] (μ : Measure Ω) (s : Ω → E) : Prop :=
  (∀ z : Ω, B.proj (s z) = z) ∧ @NullMeasurable Ω E _ (borel E) s μ

/-- Equational unfolding of `MetricBundle.IsMeasurableSection`. -/
theorem isMeasurableSection_def [MeasurableSpace Ω] (μ : Measure Ω) (s : Ω → E) :
    B.IsMeasurableSection μ s =
      ((∀ z : Ω, B.proj (s z) = z) ∧ @NullMeasurable Ω E _ (borel E) s μ) :=
  rfl

/-- Characterization of `IsMeasurableSection` via preimages of open subsets of `E`. -/
theorem isMeasurableSection_iff_isOpen [MeasurableSpace Ω] {μ : Measure Ω} {s : Ω → E} :
    B.IsMeasurableSection μ s ↔
      (∀ z : Ω, B.proj (s z) = z) ∧ ∀ U : Set E, IsOpen U → NullMeasurableSet (s ⁻¹' U) μ := by
  let _ : MeasurableSpace E := borel E
  have : OpensMeasurableSpace E := ⟨le_rfl⟩
  refine and_congr_right fun _ ↦ ⟨fun hs U hU ↦ hs hU.measurableSet, fun hs ↦ ?_⟩
  exact @nullMeasurable_generateFrom Ω E _ s μ {U : Set E | IsOpen U} hs

/-- A measurable section satisfies $\pi(s(z)) = z$ for all $z$. -/
theorem IsMeasurableSection.proj_apply [MeasurableSpace Ω] {μ : Measure Ω} {s : Ω → E}
    (hs : B.IsMeasurableSection μ s) (z : Ω) : B.proj (s z) = z :=
  hs.1 z

/-- A measurable section is null-measurable into `(E, borel E)`. -/
theorem IsMeasurableSection.nullMeasurable [MeasurableSpace Ω] {μ : Measure Ω} {s : Ω → E}
    (hs : B.IsMeasurableSection μ s) : @NullMeasurable Ω E _ (borel E) s μ :=
  hs.2

/-- If `B` is a measurable metric bundle and `s, t` are $\mu$-measurable sections, then
$z \mapsto d_z(s(z), t(z))$ is $\mu$-null-measurable. -/
theorem IsMeasurableSection.nullMeasurable_fiberDist [MeasurableSpace Ω] [hB : B.IsMeasurable]
    {μ : Measure Ω} {s t : Ω → E} (hs : B.IsMeasurableSection μ s)
    (ht : B.IsMeasurableSection μ t) :
    NullMeasurable (fun z ↦ B.fiberDist z ⟨s z, hs.1 z⟩ ⟨t z, ht.1 z⟩) μ := by
  let mE : MeasurableSpace E := borel E
  have hs' : @Measurable (NullMeasurableSpace Ω μ) E _ mE s := hs.2.measurable'
  have ht' : @Measurable (NullMeasurableSpace Ω μ) E _ mE t := ht.2.measurable'
  have hpair : @Measurable (NullMeasurableSpace Ω μ) {p : E × E // B.proj p.1 = B.proj p.2} _
      inferInstance (fun z ↦ ⟨(s z, t z), (hs.1 z).trans (ht.1 z).symm⟩) :=
    (hs'.prodMk ht').subtype_mk
  have hcomp : @Measurable (NullMeasurableSpace Ω μ) ℝ _ inferInstance
      (fun z ↦ B.fiberwiseDist ⟨(s z, t z), (hs.1 z).trans (ht.1 z).symm⟩) :=
    hB.measurable_fiberwiseDist.comp hpair
  have heq : (fun z ↦ B.fiberwiseDist ⟨(s z, t z), (hs.1 z).trans (ht.1 z).symm⟩) =
      fun z ↦ B.fiberDist z ⟨s z, hs.1 z⟩ ⟨t z, ht.1 z⟩ := by
    funext z
    simp only [fiberwiseDist]
    have haux : ∀ (z₁ z₂ : Ω) (h₁ : B.proj (s z) = z₁) (h₂ : B.proj (t z) = z₁)
        (h₃ : B.proj (s z) = z₂) (h₄ : B.proj (t z) = z₂),
        B.fiberDist z₁ ⟨s z, h₁⟩ ⟨t z, h₂⟩ = B.fiberDist z₂ ⟨s z, h₃⟩ ⟨t z, h₄⟩ := by
      rintro z₁ z₂ rfl h₂ rfl h₄; rfl
    exact haux (B.proj (s z)) z rfl _ (hs.1 z) (ht.1 z)
  exact heq ▸ hcomp

/-- If `B` is a measurable metric bundle and `s, t` are $\mu$-measurable sections, then
$z \mapsto d_z(s(z), t(z))$ is strongly $\mu$-a.e. measurable. -/
theorem IsMeasurableSection.aestronglyMeasurable_fiberDist [MeasurableSpace Ω] [B.IsMeasurable]
    {μ : Measure Ω} {s t : Ω → E} (hs : B.IsMeasurableSection μ s)
    (ht : B.IsMeasurableSection μ t) :
    AEStronglyMeasurable (fun z ↦ B.fiberDist z ⟨s z, hs.1 z⟩ ⟨t z, ht.1 z⟩) μ :=
  aestronglyMeasurable_iff_nullMeasurable_separable.mpr
    ⟨hs.nullMeasurable_fiberDist B ht, Set.univ, IsSeparable.of_separableSpace Set.univ,
      Eventually.of_forall fun _ ↦ Set.mem_univ _⟩

/-- If `B` is a measurable metric bundle and `s, t` are $\mu$-measurable sections, then
$z \mapsto \mathrm{pairDist}(s(z), t(z))$ is strongly $\mu$-a.e. measurable. -/
theorem IsMeasurableSection.aestronglyMeasurable_pairDist [MeasurableSpace Ω] [B.IsMeasurable]
    {μ : Measure Ω} {s t : Ω → E} (hs : B.IsMeasurableSection μ s)
    (ht : B.IsMeasurableSection μ t) :
    AEStronglyMeasurable (fun z ↦ B.pairDist (s z) (t z)) μ := by
  have heq : (fun z ↦ B.pairDist (s z) (t z)) =
      fun z ↦ B.fiberDist z ⟨s z, hs.1 z⟩ ⟨t z, ht.1 z⟩ := by
    funext z
    exact B.pairDist_eq_fiberDist (hs.1 z) (ht.1 z)
  rw [heq]
  exact hs.aestronglyMeasurable_fiberDist B ht

end Basic

section Trivial

variable (Ω X : Type*) [TopologicalSpace Ω] [MetricSpace X]

/-- The canonical trivial metric bundle $\Omega \times X \to \Omega$ with fiber metric inherited
from $(X, d_X)$ (requiring `[Nonempty X]` for surjectivity of the projection). -/
def trivial [Nonempty X] : MetricBundle Ω (Ω × X) X where
  proj := Prod.fst
  continuous_proj := continuous_fst
  surjective_proj := fun z ↦ let ⟨x₀⟩ := ‹Nonempty X›; ⟨(z, x₀), rfl⟩
  fiberMetric := fun _ ↦ MetricSpace.induced (fun u : {u : Ω × X // u.1 = _} ↦ u.1.2)
    (fun ⟨⟨_, _⟩, ha⟩ ⟨⟨_, _⟩, hb⟩ hxy ↦ by
      simp only [Subtype.mk.injEq, Prod.mk.injEq] at hxy ⊢
      exact ⟨ha.trans hb.symm, hxy⟩)
    inferInstance
  fiberMetric_topology_eq := fun z ↦ by
    change TopologicalSpace.induced (fun u : {u : Ω × X // u.1 = z} ↦ u.1.2) inferInstance =
      instTopologicalSpaceSubtype
    let e : {u : Ω × X // u.1 = z} ≃ₜ X :=
      { toFun := fun u ↦ u.1.2
        invFun := fun x ↦ ⟨(z, x), rfl⟩
        left_inv := fun ⟨⟨a, x⟩, ha⟩ ↦ by subst ha; rfl
        right_inv := fun _ ↦ rfl
        continuous_toFun := continuous_snd.comp continuous_subtype_val
        continuous_invFun := Continuous.subtype_mk (continuous_const.prodMk continuous_id) _ }
    exact e.isInducing.eq_induced.symm
  localTriv := fun z ↦ ⟨Set.univ, isOpen_univ, Set.mem_univ z,
    { toFun := fun u ↦ (⟨u.1.1, Set.mem_univ _⟩, u.1.2)
      invFun := fun p ↦ ⟨(p.1.1, p.2), Set.mem_univ _⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      continuous_toFun :=
        (Continuous.subtype_mk (continuous_fst.comp continuous_subtype_val) _).prodMk
          (continuous_snd.comp continuous_subtype_val)
      continuous_invFun := Continuous.subtype_mk
        ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd) _ },
    fun _ ↦ rfl,
    fun z' _ ↦
      @Isometry.of_dist_eq _ _
        (MetricSpace.induced (fun u : {u : Ω × X // u.1 = z'} ↦ u.1.2) _
          inferInstance).toPseudoMetricSpace
        _ _ fun _ _ ↦ rfl⟩

@[simp, grind =]
theorem trivial_proj [Nonempty X] : (trivial Ω X).proj = (Prod.fst : Ω × X → Ω) := by
  rfl

@[simp, grind =]
theorem fiberDist_trivial [Nonempty X] (z : Ω)
    (u v : {u : Ω × X // (trivial Ω X).proj u = z}) :
    (trivial Ω X).fiberDist z u v = dist u.1.2 v.1.2 := by
  rfl

/-- For the trivial bundle $\Omega \times X \to \Omega$, `pairDist` on points in the same fiber
equals `dist` in the second coordinate. -/
theorem pairDist_trivial_of_fst_eq [Nonempty X] {u v : Ω × X} (h : u.1 = v.1) :
    (trivial Ω X).pairDist u v = dist u.2 v.2 :=
  (trivial Ω X).pairDist_eq_fiberDist (z := u.1) rfl h.symm

/-- Every trivial metric bundle with separable typical fiber is measurable. -/
instance isMeasurable_trivial [Nonempty X] [SeparableSpace X] :
    (trivial Ω X).IsMeasurable where
  measurable_fiberwiseDist := by
    let mEX : MeasurableSpace (Ω × X) := borel (Ω × X)
    let mX : MeasurableSpace X := borel X
    have : BorelSpace X := ⟨rfl⟩
    have : SecondCountableTopology X := UniformSpace.secondCountable_of_separable X
    have hdist : @Measurable (X × X) ℝ (@Prod.instMeasurableSpace X X mX mX) inferInstance
        (fun p ↦ dist p.1 p.2) := by
      have : BorelSpace (X × X) := Prod.borelSpace
      exact continuous_dist.measurable
    have hsnd : @Measurable (Ω × X) X mEX mX Prod.snd :=
      @Continuous.borel_measurable (Ω × X) X _ _ Prod.snd continuous_snd
    have hmap : @Measurable {p : (Ω × X) × (Ω × X) // p.1.1 = p.2.1} (X × X)
        (@Subtype.instMeasurableSpace _ _ (@Prod.instMeasurableSpace _ _ mEX mEX))
        (@Prod.instMeasurableSpace X X mX mX)
        (fun p ↦ (p.1.1.2, p.1.2.2)) :=
      (hsnd.comp (measurable_fst.comp measurable_subtype_coe)).prodMk
        (hsnd.comp (measurable_snd.comp measurable_subtype_coe))
    exact hdist.comp hmap

/-- For a separable metric space `X` and a Borel space `Ω`, a section `z ↦ (z, f z)` of the
trivial bundle $\Omega \times X \to \Omega$ is $\mu$-measurable iff `f : Ω → X` is
$\mu$-null-measurable with respect to `borel X`. -/
theorem isMeasurableSection_trivial_iff [Nonempty X] [SeparableSpace X]
    [MeasurableSpace Ω] [BorelSpace Ω] {μ : Measure Ω} {f : Ω → X} :
    (trivial Ω X).IsMeasurableSection μ (fun z ↦ (z, f z)) ↔
      @NullMeasurable Ω X _ (borel X) f μ := by
  let mX : MeasurableSpace X := borel X
  have : BorelSpace X := ⟨rfl⟩
  have : SecondCountableTopology X := UniformSpace.secondCountable_of_separable X
  have : BorelSpace (Ω × X) := Prod.borelSpace
  have hprod : borel (Ω × X) = @Prod.instMeasurableSpace Ω X _ mX :=
    (‹BorelSpace (Ω × X)›.measurable_eq).symm
  rw [isMeasurableSection_def, hprod]
  refine ⟨fun h ↦ ?_, fun hf ↦ ⟨fun _ ↦ rfl, ?_⟩⟩
  · have hm : @Measurable (NullMeasurableSpace Ω μ) (Ω × X) _ (@Prod.instMeasurableSpace Ω X _ mX)
        (fun z ↦ (z, f z)) := h.2.measurable'
    exact measurable_snd.comp hm
  · have hid : @Measurable (NullMeasurableSpace Ω μ) Ω _ _ id :=
      measurable_id.nullMeasurable.measurable'
    exact hid.prodMk hf.measurable'

end Trivial

end MetricBundle

/-! ### $L^p$-Direct Integrals of Measurable Metric Bundles -/

section LpDirectIntegral

variable {Ω E X : Type*} [TopologicalSpace Ω] [TopologicalSpace E] [MetricSpace X]
variable [MeasurableSpace Ω]

/-- Membership predicate for representatives of elements in the $L^p$-direct integral
$L^p_{s_0}(\Omega, \mu, E)$: a $\mu$-measurable section $s : \Omega \to E$ such that $s_0$ is a
section $\mu$-a.e. and $z \mapsto d_z(s(z), s_0(z))$ has finite $L^p$-norm. -/
@[expose] def LpDirectIntegral.Mem (B : MetricBundle Ω E X) (μ : Measure Ω) (p : ℝ) (s₀ s : Ω → E) :
    Prop :=
  B.IsMeasurableSection μ s ∧ (∀ᵐ z ∂μ, B.proj (s₀ z) = z) ∧
    eLpNorm (fun z ↦ B.pairDist (s z) (s₀ z)) (ENNReal.ofReal p) μ < ⊤

/-- Equational unfolding of `LpDirectIntegral.Mem`. -/
theorem LpDirectIntegral.mem_def (B : MetricBundle Ω E X) (μ : Measure Ω) (p : ℝ)
    (s₀ s : Ω → E) :
    LpDirectIntegral.Mem B μ p s₀ s =
      (B.IsMeasurableSection μ s ∧ (∀ᵐ z ∂μ, B.proj (s₀ z) = z) ∧
        eLpNorm (fun z ↦ B.pairDist (s z) (s₀ z)) (ENNReal.ofReal p) μ < ⊤) :=
  rfl

/-- Setoid of $\mu$-almost-everywhere equality on representatives of `LpDirectIntegral`. -/
@[expose] def LpDirectIntegral.setoid (B : MetricBundle Ω E X) (μ : Measure Ω) (p : ℝ)
    (s₀ : Ω → E) :
    Setoid {s : Ω → E // LpDirectIntegral.Mem B μ p s₀ s} where
  r s t := s.1 =ᵐ[μ] t.1
  iseqv := ⟨fun _ ↦ EventuallyEq.rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- The $L^p$-direct integral $L^p_{s_0}(\Omega, \mu, E)$ of a metric bundle `B` over
$(\Omega, \mu)$ based at $s_0$: equivalence classes modulo $\mu$-a.e. equality of $\mu$-measurable
sections at finite $L^p$-distance from $s_0$. -/
@[expose] def LpDirectIntegral (B : MetricBundle Ω E X) (μ : Measure Ω) (p : ℝ) (s₀ : Ω → E) :
    Type _ :=
  Quotient (LpDirectIntegral.setoid B μ p s₀)

namespace LpDirectIntegral

variable {B : MetricBundle Ω E X} {μ : Measure Ω} {p : ℝ} {s₀ : Ω → E}

/-- Construct an element of `LpDirectIntegral B μ p s₀` from a representative section `s`
satisfying `LpDirectIntegral.Mem`. -/
@[expose] def mk (s : Ω → E) (hs : LpDirectIntegral.Mem B μ p s₀ s) : LpDirectIntegral B μ p s₀ :=
  Quotient.mk (LpDirectIntegral.setoid B μ p s₀) ⟨s, hs⟩

/-- Construct an element of `LpDirectIntegral B μ p s₀` directly from a $\mu$-measurable section
`s`, a base section `s₀`, and finiteness of the $L^p$-norm of $z \mapsto d_z(s(z), s_0(z))$. -/
def mkOfSection (s : Ω → E) (hs : B.IsMeasurableSection μ s) (hs₀ : ∀ z, B.proj (s₀ z) = z)
    (hfin : eLpNorm (fun z ↦ B.fiberDist z ⟨s z, hs.1 z⟩ ⟨s₀ z, hs₀ z⟩) (ENNReal.ofReal p) μ < ⊤) :
    LpDirectIntegral B μ p s₀ :=
  mk s ⟨hs, Eventually.of_forall hs₀, by
    have heq : (fun z ↦ B.pairDist (s z) (s₀ z)) =
        fun z ↦ B.fiberDist z ⟨s z, hs.1 z⟩ ⟨s₀ z, hs₀ z⟩ := by
      funext z; exact B.pairDist_eq_fiberDist (hs.1 z) (hs₀ z)
    rwa [heq]⟩

/-- The equivalence class `[s₀]` of the base section itself in `LpDirectIntegral B μ p s₀`. -/
def base (hs₀ : B.IsMeasurableSection μ s₀) : LpDirectIntegral B μ p s₀ :=
  mk s₀ ⟨hs₀, Eventually.of_forall hs₀.1, by
    simp only [MetricBundle.pairDist_self, eLpNorm_fun_zero, ENNReal.zero_lt_top]⟩

@[simp, grind =]
theorem mk_eq_mk_iff {s t : Ω → E} (hs : LpDirectIntegral.Mem B μ p s₀ s)
    (ht : LpDirectIntegral.Mem B μ p s₀ t) :
    mk s hs = mk t ht ↔ s =ᵐ[μ] t :=
  Quotient.eq (r := LpDirectIntegral.setoid B μ p s₀)

/-- Induction principle for `LpDirectIntegral`. -/
@[elab_as_elim]
theorem ind {motive : LpDirectIntegral B μ p s₀ → Prop}
    (h : ∀ (s : Ω → E) (hs : LpDirectIntegral.Mem B μ p s₀ s), motive (mk s hs))
    (x : LpDirectIntegral B μ p s₀) : motive x :=
  Quotient.ind (fun ⟨s, hs⟩ ↦ h s hs) x

private lemma eLpNorm_pairDist_lt_top [B.IsMeasurable] [hp : Fact (1 ≤ p)]
    {s t : Ω → E} (hs : LpDirectIntegral.Mem B μ p s₀ s) (ht : LpDirectIntegral.Mem B μ p s₀ t) :
    eLpNorm (fun z ↦ B.pairDist (s z) (t z)) (ENNReal.ofReal p) μ < ⊤ := by
  have h1p : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hp.out
  have hle : ∀ᵐ z ∂μ, ‖B.pairDist (s z) (t z)‖ ≤
      ‖B.pairDist (s z) (s₀ z) + B.pairDist (t z) (s₀ z)‖ := by
    filter_upwards [hs.2.1] with z hz
    have hst : 0 ≤ B.pairDist (s z) (t z) := B.pairDist_nonneg _ _
    have hsum : 0 ≤ B.pairDist (s z) (s₀ z) + B.pairDist (t z) (s₀ z) :=
      add_nonneg (B.pairDist_nonneg _ _) (B.pairDist_nonneg _ _)
    rw [Real.norm_of_nonneg hst, Real.norm_of_nonneg hsum, B.pairDist_comm (t z) (s₀ z)]
    exact B.pairDist_triangle_of_eq (hs.1.1 z) hz (ht.1.1 z)
  have hmono : eLpNorm (fun z ↦ B.pairDist (s z) (t z)) (ENNReal.ofReal p) μ ≤
      eLpNorm (fun z ↦ B.pairDist (s z) (s₀ z) + B.pairDist (t z) (s₀ z))
        (ENNReal.ofReal p) μ :=
    eLpNorm_mono_ae (hs.1.aestronglyMeasurable_pairDist B ht.1) hle
  have hadd : eLpNorm (fun z ↦ B.pairDist (s z) (s₀ z) + B.pairDist (t z) (s₀ z))
        (ENNReal.ofReal p) μ ≤
      eLpNorm (fun z ↦ B.pairDist (s z) (s₀ z)) (ENNReal.ofReal p) μ +
        eLpNorm (fun z ↦ B.pairDist (t z) (s₀ z)) (ENNReal.ofReal p) μ :=
    eLpNorm_add_le h1p
  exact (hmono.trans hadd).trans_lt (ENNReal.add_lt_top.mpr ⟨hs.2.2, ht.2.2⟩)

/-- The $L^p$-metric on `LpDirectIntegral B μ p s₀` for a measurable metric bundle `B` and
`1 ≤ p`: $d([s], [t]) = \bigl(\int_\Omega d_z(s(z), t(z))^p \, d\mu(z)\bigr)^{1/p}$. -/
noncomputable instance instMetricSpace [B.IsMeasurable] [hp : Fact (1 ≤ p)] :
    MetricSpace (LpDirectIntegral B μ p s₀) where
  dist := Quotient.lift₂
    (fun s t ↦ (eLpNorm (fun z ↦ B.pairDist (s.1 z) (t.1 z)) (ENNReal.ofReal p) μ).toReal)
    (fun _ _ _ _ hs ht ↦ congrArg ENNReal.toReal <| eLpNorm_congr_ae <| by
      filter_upwards [hs, ht] with z hsz htz; rw [hsz, htz])
  dist_self := fun x ↦ ind (fun s _ ↦ by
    change (eLpNorm (fun z ↦ B.pairDist (s z) (s z)) (ENNReal.ofReal p) μ).toReal = 0
    simp only [MetricBundle.pairDist_self, eLpNorm_fun_zero, ENNReal.toReal_zero]) x
  dist_comm := fun x y ↦ ind (fun s _ ↦ ind (fun t _ ↦ by
    change (eLpNorm (fun z ↦ B.pairDist (s z) (t z)) (ENNReal.ofReal p) μ).toReal =
      (eLpNorm (fun z ↦ B.pairDist (t z) (s z)) (ENNReal.ofReal p) μ).toReal
    simp_rw [B.pairDist_comm]) y) x
  dist_triangle := fun x y z ↦ ind (fun s hs ↦ ind (fun t ht ↦ ind (fun u hu ↦ by
    change (eLpNorm (fun w ↦ B.pairDist (s w) (u w)) (ENNReal.ofReal p) μ).toReal ≤
      (eLpNorm (fun w ↦ B.pairDist (s w) (t w)) (ENNReal.ofReal p) μ).toReal +
        (eLpNorm (fun w ↦ B.pairDist (t w) (u w)) (ENNReal.ofReal p) μ).toReal
    have h1p : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal hp.out
    have hst_fin : eLpNorm (fun w ↦ B.pairDist (s w) (t w)) (ENNReal.ofReal p) μ ≠ ⊤ :=
      (eLpNorm_pairDist_lt_top hs ht).ne
    have htu_fin : eLpNorm (fun w ↦ B.pairDist (t w) (u w)) (ENNReal.ofReal p) μ ≠ ⊤ :=
      (eLpNorm_pairDist_lt_top ht hu).ne
    rw [← ENNReal.toReal_add hst_fin htu_fin]
    refine ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hst_fin, htu_fin⟩) ?_
    have hle : ∀ w, ‖B.pairDist (s w) (u w)‖ ≤
        ‖B.pairDist (s w) (t w) + B.pairDist (t w) (u w)‖ := fun w ↦ by
      rw [Real.norm_of_nonneg (B.pairDist_nonneg _ _),
        Real.norm_of_nonneg (add_nonneg (B.pairDist_nonneg _ _) (B.pairDist_nonneg _ _))]
      exact B.pairDist_triangle_of_eq (hs.1.1 w) (ht.1.1 w) (hu.1.1 w)
    exact (eLpNorm_mono_ae (hs.1.aestronglyMeasurable_pairDist B hu.1)
      (Eventually.of_forall hle)).trans (eLpNorm_add_le h1p)) z) y) x
  eq_of_dist_eq_zero := fun {x y} hxy ↦ ind (fun s hs ↦ ind (fun t ht hdist ↦ by
    change (eLpNorm (fun w ↦ B.pairDist (s w) (t w)) (ENNReal.ofReal p) μ).toReal = 0 at hdist
    have hfin : eLpNorm (fun w ↦ B.pairDist (s w) (t w)) (ENNReal.ofReal p) μ ≠ ⊤ :=
      (eLpNorm_pairDist_lt_top hs ht).ne
    have hzero : eLpNorm (fun w ↦ B.pairDist (s w) (t w)) (ENNReal.ofReal p) μ = 0 :=
      (ENNReal.toReal_eq_zero_iff _).mp hdist |>.resolve_right hfin
    have hp0 : ENNReal.ofReal p ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (lt_of_lt_of_le zero_lt_one hp.out)).ne'
    have hae : (fun w ↦ B.pairDist (s w) (t w)) =ᵐ[μ] 0 :=
      (eLpNorm_eq_zero_iff hp0).mp hzero
    refine (mk_eq_mk_iff hs ht).mpr ?_
    filter_upwards [hae] with w hw
    exact (B.pairDist_eq_zero_iff_of_eq ((hs.1.1 w).trans (ht.1.1 w).symm)).mp hw) y) x hxy

/-- Explicit formula for the metric distance between two classes in `LpDirectIntegral`. -/
theorem dist_mk [B.IsMeasurable] [Fact (1 ≤ p)] {s t : Ω → E}
    (hs : LpDirectIntegral.Mem B μ p s₀ s) (ht : LpDirectIntegral.Mem B μ p s₀ t) :
    dist (mk s hs) (mk t ht) =
      (eLpNorm (fun z ↦ B.fiberDist z ⟨s z, hs.1.1 z⟩ ⟨t z, ht.1.1 z⟩)
        (ENNReal.ofReal p) μ).toReal := by
  change (eLpNorm (fun z ↦ B.pairDist (s z) (t z)) (ENNReal.ofReal p) μ).toReal = _
  have heq : (fun z ↦ B.pairDist (s z) (t z)) =
      fun z ↦ B.fiberDist z ⟨s z, hs.1.1 z⟩ ⟨t z, ht.1.1 z⟩ := by
    funext z; exact B.pairDist_eq_fiberDist (hs.1.1 z) (ht.1.1 z)
  rw [heq]

/-- The $p$-th power of the distance in `LpDirectIntegral` equals the Lebesgue integral of
$d_z(s(z), t(z))^p$. -/
theorem dist_mk_eq_lintegral [B.IsMeasurable] [hp : Fact (1 ≤ p)] {s t : Ω → E}
    (hs : LpDirectIntegral.Mem B μ p s₀ s) (ht : LpDirectIntegral.Mem B μ p s₀ t) :
    ENNReal.ofReal (dist (mk s hs) (mk t ht)) =
      (∫⁻ z, ENNReal.ofReal (B.fiberDist z ⟨s z, hs.1.1 z⟩ ⟨t z, ht.1.1 z⟩) ^ p ∂μ) ^ (1 / p) := by
  rw [dist_mk]
  have hfin : eLpNorm (fun z ↦ B.fiberDist z ⟨s z, hs.1.1 z⟩ ⟨t z, ht.1.1 z⟩)
      (ENNReal.ofReal p) μ ≠ ⊤ := by
    have heq : (fun z ↦ B.pairDist (s z) (t z)) =
        fun z ↦ B.fiberDist z ⟨s z, hs.1.1 z⟩ ⟨t z, ht.1.1 z⟩ := by
      funext z; exact B.pairDist_eq_fiberDist (hs.1.1 z) (ht.1.1 z)
    rw [← heq]
    exact (eLpNorm_pairDist_lt_top hs ht).ne
  rw [ENNReal.ofReal_toReal hfin]
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp.out
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.ofReal_ne_top
    (hs.1.aestronglyMeasurable_fiberDist B ht.1), ENNReal.toReal_ofReal hp_pos.le]
  congr 1
  refine lintegral_congr fun z ↦ ?_
  rw [Real.eNorm_eq_ofReal (B.fiberDist_nonneg _ _ _)]

end LpDirectIntegral

end LpDirectIntegral

/-! ### $L^p$-Continuum Products and Bochner Space Identification -/

section LpContinuumProd

/-- Membership predicate for representatives of elements in the $L^p$-continuum product
$L^p_{f_0}(\Omega, \mu, X)$: a $\mu$-null-measurable map $f : \Omega \to X$ (w.r.t. `borel X`)
with $z \mapsto d_X(f(z), f_0(z))$ in $L^p(\mu)$. -/
@[expose] def LpContinuumProd.Mem (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) (X : Type*)
    [MetricSpace X] (p : ℝ) (f₀ f : Ω → X) : Prop :=
  @NullMeasurable Ω X _ (borel X) f μ ∧
    eLpNorm (fun z ↦ dist (f z) (f₀ z)) (ENNReal.ofReal p) μ < ⊤

/-- Equational unfolding of `LpContinuumProd.Mem`. -/
theorem LpContinuumProd.mem_def (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) (X : Type*)
    [MetricSpace X] (p : ℝ) (f₀ f : Ω → X) :
    LpContinuumProd.Mem Ω μ X p f₀ f =
      (@NullMeasurable Ω X _ (borel X) f μ ∧
        eLpNorm (fun z ↦ dist (f z) (f₀ z)) (ENNReal.ofReal p) μ < ⊤) :=
  rfl

/-- Setoid of $\mu$-almost-everywhere equality on representatives of `LpContinuumProd`. -/
@[expose] def LpContinuumProd.setoid (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) (X : Type*)
    [MetricSpace X] (p : ℝ) (f₀ : Ω → X) :
    Setoid {f : Ω → X // LpContinuumProd.Mem Ω μ X p f₀ f} where
  r f g := f.1 =ᵐ[μ] g.1
  iseqv := ⟨fun _ ↦ EventuallyEq.rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- The $L^p$-continuum product $L^p_{f_0}(\Omega, \mu, X)$ of a metric space $(X, d_X)$ over
$(\Omega, \mu)$ based at $f_0$. -/
@[expose] def LpContinuumProd (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) (X : Type*)
    [MetricSpace X] (p : ℝ) (f₀ : Ω → X) : Type _ :=
  Quotient (LpContinuumProd.setoid Ω μ X p f₀)

namespace LpContinuumProd

variable {Ω X : Type*} [MeasurableSpace Ω] [MetricSpace X] {μ : Measure Ω} {p : ℝ} {f₀ : Ω → X}

/-- Construct an element of `LpContinuumProd Ω μ X p f₀` from a representative `f`. -/
@[expose] def mk (f : Ω → X) (hf : LpContinuumProd.Mem Ω μ X p f₀ f) :
    LpContinuumProd Ω μ X p f₀ :=
  Quotient.mk (LpContinuumProd.setoid Ω μ X p f₀) ⟨f, hf⟩

/-- The equivalence class `[f₀]` of the base map in `LpContinuumProd Ω μ X p f₀`. -/
def base (hf₀ : @NullMeasurable Ω X _ (borel X) f₀ μ) : LpContinuumProd Ω μ X p f₀ :=
  mk f₀ ⟨hf₀, by simp only [dist_self, eLpNorm_fun_zero, ENNReal.zero_lt_top]⟩

@[simp, grind =]
theorem mk_eq_mk_iff {f g : Ω → X} (hf : LpContinuumProd.Mem Ω μ X p f₀ f)
    (hg : LpContinuumProd.Mem Ω μ X p f₀ g) :
    mk f hf = mk g hg ↔ f =ᵐ[μ] g :=
  Quotient.eq (r := LpContinuumProd.setoid Ω μ X p f₀)

/-- Induction principle for `LpContinuumProd`. -/
@[elab_as_elim]
theorem ind {motive : LpContinuumProd Ω μ X p f₀ → Prop}
    (h : ∀ (f : Ω → X) (hf : LpContinuumProd.Mem Ω μ X p f₀ f), motive (mk f hf))
    (x : LpContinuumProd Ω μ X p f₀) : motive x :=
  Quotient.ind (fun ⟨f, hf⟩ ↦ h f hf) x

/-- For a separable metric space `X` and two null-measurable maps `f, g : Ω → X`, the pairwise
distance $z \mapsto d_X(f(z), g(z))$ is strongly $\mu$-a.e. measurable. -/
theorem aestronglyMeasurable_dist [SeparableSpace X] {f g : Ω → X}
    (hf : @NullMeasurable Ω X _ (borel X) f μ) (hg : @NullMeasurable Ω X _ (borel X) g μ) :
    AEStronglyMeasurable (fun z ↦ dist (f z) (g z)) μ := by
  let mX : MeasurableSpace X := borel X
  have : BorelSpace X := ⟨rfl⟩
  have : SecondCountableTopology X := UniformSpace.secondCountable_of_separable X
  have : BorelSpace (X × X) := Prod.borelSpace
  have hdist : @Measurable (X × X) ℝ (@Prod.instMeasurableSpace X X mX mX) inferInstance
      (fun q ↦ dist q.1 q.2) := continuous_dist.measurable
  have hnm : NullMeasurable (fun z ↦ dist (f z) (g z)) μ :=
    hdist.comp (hf.measurable'.prodMk hg.measurable')
  exact aestronglyMeasurable_iff_nullMeasurable_separable.mpr
    ⟨hnm, Set.univ, IsSeparable.of_separableSpace Set.univ,
      Eventually.of_forall fun _ ↦ Set.mem_univ _⟩

private lemma eLpNorm_dist_lt_top [SeparableSpace X] [hp : Fact (1 ≤ p)]
    {f g : Ω → X} (hf : LpContinuumProd.Mem Ω μ X p f₀ f)
    (hg : LpContinuumProd.Mem Ω μ X p f₀ g) :
    eLpNorm (fun z ↦ dist (f z) (g z)) (ENNReal.ofReal p) μ < ⊤ := by
  have h1p : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hp.out
  have hle : ∀ z, ‖dist (f z) (g z)‖ ≤ ‖dist (f z) (f₀ z) + dist (g z) (f₀ z)‖ := fun z ↦ by
    rw [Real.norm_of_nonneg dist_nonneg,
      Real.norm_of_nonneg (add_nonneg dist_nonneg dist_nonneg), dist_comm (g z) (f₀ z)]
    exact dist_triangle _ _ _
  exact ((eLpNorm_mono_ae (aestronglyMeasurable_dist hf.1 hg.1)
    (Eventually.of_forall hle)).trans (eLpNorm_add_le h1p)).trans_lt
    (ENNReal.add_lt_top.mpr ⟨hf.2, hg.2⟩)

/-- The $L^p$-metric on `LpContinuumProd Ω μ X p f₀` for a separable metric space `X` and `1 ≤ p`.
-/
noncomputable instance instMetricSpace [SeparableSpace X] [hp : Fact (1 ≤ p)] :
    MetricSpace (LpContinuumProd Ω μ X p f₀) where
  dist := Quotient.lift₂
    (fun f g ↦ (eLpNorm (fun z ↦ dist (f.1 z) (g.1 z)) (ENNReal.ofReal p) μ).toReal)
    (fun _ _ _ _ hf hg ↦ congrArg ENNReal.toReal <| eLpNorm_congr_ae <| by
      filter_upwards [hf, hg] with z hfz hgz; rw [hfz, hgz])
  dist_self := fun x ↦ ind (fun f _ ↦ by
    change (eLpNorm (fun z ↦ dist (f z) (f z)) (ENNReal.ofReal p) μ).toReal = 0
    simp only [dist_self, eLpNorm_fun_zero, ENNReal.toReal_zero]) x
  dist_comm := fun x y ↦ ind (fun f _ ↦ ind (fun g _ ↦ by
    change (eLpNorm (fun z ↦ dist (f z) (g z)) (ENNReal.ofReal p) μ).toReal =
      (eLpNorm (fun z ↦ dist (g z) (f z)) (ENNReal.ofReal p) μ).toReal
    simp_rw [dist_comm]) y) x
  dist_triangle := fun x y z ↦ ind (fun f hf ↦ ind (fun g hg ↦ ind (fun h hh ↦ by
    change (eLpNorm (fun w ↦ dist (f w) (h w)) (ENNReal.ofReal p) μ).toReal ≤
      (eLpNorm (fun w ↦ dist (f w) (g w)) (ENNReal.ofReal p) μ).toReal +
        (eLpNorm (fun w ↦ dist (g w) (h w)) (ENNReal.ofReal p) μ).toReal
    have h1p : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal hp.out
    have hfg_fin : eLpNorm (fun w ↦ dist (f w) (g w)) (ENNReal.ofReal p) μ ≠ ⊤ :=
      (eLpNorm_dist_lt_top hf hg).ne
    have hgh_fin : eLpNorm (fun w ↦ dist (g w) (h w)) (ENNReal.ofReal p) μ ≠ ⊤ :=
      (eLpNorm_dist_lt_top hg hh).ne
    rw [← ENNReal.toReal_add hfg_fin hgh_fin]
    refine ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfg_fin, hgh_fin⟩) ?_
    have hle : ∀ w, ‖dist (f w) (h w)‖ ≤ ‖dist (f w) (g w) + dist (g w) (h w)‖ := fun w ↦ by
      rw [Real.norm_of_nonneg dist_nonneg,
        Real.norm_of_nonneg (add_nonneg dist_nonneg dist_nonneg)]
      exact dist_triangle _ _ _
    exact (eLpNorm_mono_ae (aestronglyMeasurable_dist hf.1 hh.1)
      (Eventually.of_forall hle)).trans (eLpNorm_add_le h1p)) z) y) x
  eq_of_dist_eq_zero := fun {x y} hxy ↦ ind (fun f hf ↦ ind (fun g hg hdist ↦ by
    change (eLpNorm (fun w ↦ dist (f w) (g w)) (ENNReal.ofReal p) μ).toReal = 0 at hdist
    have hfin : eLpNorm (fun w ↦ dist (f w) (g w)) (ENNReal.ofReal p) μ ≠ ⊤ :=
      (eLpNorm_dist_lt_top hf hg).ne
    have hzero : eLpNorm (fun w ↦ dist (f w) (g w)) (ENNReal.ofReal p) μ = 0 :=
      (ENNReal.toReal_eq_zero_iff _).mp hdist |>.resolve_right hfin
    have hp0 : ENNReal.ofReal p ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (lt_of_lt_of_le zero_lt_one hp.out)).ne'
    have hae : (fun w ↦ dist (f w) (g w)) =ᵐ[μ] 0 := (eLpNorm_eq_zero_iff hp0).mp hzero
    refine (mk_eq_mk_iff hf hg).mpr ?_
    filter_upwards [hae] with w hw
    exact dist_eq_zero.mp hw) y) x hxy

/-- Explicit formula for the metric distance between two classes in `LpContinuumProd`. -/
theorem dist_mk [SeparableSpace X] [Fact (1 ≤ p)] {f g : Ω → X}
    (hf : LpContinuumProd.Mem Ω μ X p f₀ f) (hg : LpContinuumProd.Mem Ω μ X p f₀ g) :
    dist (mk f hf) (mk g hg) =
      (eLpNorm (fun z ↦ dist (f z) (g z)) (ENNReal.ofReal p) μ).toReal :=
  rfl

/-- The `eLpNorm` of the pairwise distance between representatives in `LpContinuumProd` is finite
and equals `ENNReal.ofReal (dist (mk f hf) (mk g hg))`. -/
theorem ofReal_dist_mk [SeparableSpace X] [Fact (1 ≤ p)] {f g : Ω → X}
    (hf : LpContinuumProd.Mem Ω μ X p f₀ f) (hg : LpContinuumProd.Mem Ω μ X p f₀ g) :
    ENNReal.ofReal (dist (mk f hf) (mk g hg)) =
      eLpNorm (fun z ↦ dist (f z) (g z)) (ENNReal.ofReal p) μ := by
  rw [dist_mk, ENNReal.ofReal_toReal (eLpNorm_dist_lt_top hf hg).ne]

/-- Membership transfer from `LpContinuumProd` to `LpDirectIntegral` of the trivial bundle. -/
theorem mem_trivial_of_mem [TopologicalSpace Ω] [BorelSpace Ω] [Nonempty X] [SeparableSpace X]
    {f : Ω → X} (hf : LpContinuumProd.Mem Ω μ X p f₀ f) :
    LpDirectIntegral.Mem (MetricBundle.trivial Ω X) μ p (fun z ↦ (z, f₀ z))
      (fun z ↦ (z, f z)) := by
  refine ⟨(MetricBundle.isMeasurableSection_trivial_iff Ω X).mpr hf.1,
    Eventually.of_forall fun _ ↦ rfl, ?_⟩
  have heq : (fun z ↦ (MetricBundle.trivial Ω X).pairDist (z, f z) (z, f₀ z)) =
      fun z ↦ dist (f z) (f₀ z) := by
    funext z; exact MetricBundle.pairDist_trivial_of_fst_eq Ω X rfl
  rw [heq]
  exact hf.2

/-- Membership transfer from `LpDirectIntegral` of the trivial bundle to `LpContinuumProd`. -/
theorem mem_of_mem_trivial [TopologicalSpace Ω] [BorelSpace Ω] [Nonempty X] [SeparableSpace X]
    {s : Ω → Ω × X}
    (hs : LpDirectIntegral.Mem (MetricBundle.trivial Ω X) μ p (fun z ↦ (z, f₀ z)) s) :
    LpContinuumProd.Mem Ω μ X p f₀ (fun z ↦ (s z).2) := by
  refine ⟨(MetricBundle.isMeasurableSection_trivial_iff Ω X).mp ?_, ?_⟩
  · have hsec : (fun z ↦ (z, (s z).2)) = s := by
      funext z; exact Prod.ext (hs.1.1 z).symm rfl
    rw [hsec]
    exact hs.1
  · have heq : (fun z ↦ dist (s z).2 (f₀ z)) =
        fun z ↦ (MetricBundle.trivial Ω X).pairDist (s z) (z, f₀ z) := by
      funext z
      exact (MetricBundle.pairDist_trivial_of_fst_eq Ω X (u := s z) (v := (z, f₀ z))
        (hs.1.1 z)).symm
    rw [heq]
    exact hs.2.2

/-- Canonical isometric equivalence between the $L^p$-continuum product $L^p_{f_0}(\Omega, \mu, X)$
and the $L^p$-direct integral $L^p_{z \mapsto (z, f_0(z))}(\Omega, \mu, \Omega \times X)$ of the
trivial metric bundle over a Borel space $\Omega$ with separable typical fiber $X$. -/
noncomputable def isometryEquivLpDirectIntegralTrivial [TopologicalSpace Ω] [BorelSpace Ω]
    [Nonempty X] [SeparableSpace X] [Fact (1 ≤ p)] :
    LpContinuumProd Ω μ X p f₀ ≃ᵢ
      LpDirectIntegral (MetricBundle.trivial Ω X) μ p (fun z ↦ (z, f₀ z)) where
  toFun := Quotient.lift
    (fun f ↦ LpDirectIntegral.mk (fun z ↦ (z, f.1 z)) (mem_trivial_of_mem f.2))
    (fun _ _ hfg ↦ (LpDirectIntegral.mk_eq_mk_iff _ _).mpr <| by
      filter_upwards [hfg] with z hz; rw [hz])
  invFun := Quotient.lift
    (fun s ↦ mk (fun z ↦ (s.1 z).2) (mem_of_mem_trivial s.2))
    (fun _ _ hst ↦ (mk_eq_mk_iff _ _).mpr <| by
      filter_upwards [hst] with z hz; exact congrArg Prod.snd hz)
  left_inv := fun x ↦ ind (fun f hf ↦ (mk_eq_mk_iff _ _).mpr EventuallyEq.rfl) x
  right_inv := fun y ↦ LpDirectIntegral.ind (fun s hs ↦ (LpDirectIntegral.mk_eq_mk_iff _ _).mpr <|
    Eventually.of_forall fun z ↦ Prod.ext (hs.1.1 z).symm rfl) y
  isometry_toFun := Isometry.of_dist_eq fun x y ↦ ind (fun f hf ↦ ind (fun g hg ↦ by
    change dist (LpDirectIntegral.mk (fun z ↦ (z, f z)) (mem_trivial_of_mem hf))
      (LpDirectIntegral.mk (fun z ↦ (z, g z)) (mem_trivial_of_mem hg)) = dist (mk f hf) (mk g hg)
    rw [LpDirectIntegral.dist_mk, dist_mk]
    rfl) y) x

@[simp]
theorem isometryEquivLpDirectIntegralTrivial_mk [TopologicalSpace Ω] [BorelSpace Ω]
    [Nonempty X] [SeparableSpace X] [Fact (1 ≤ p)]
    (f : Ω → X) (hf : LpContinuumProd.Mem Ω μ X p f₀ f) :
    isometryEquivLpDirectIntegralTrivial (μ := μ) (p := p) (f₀ := f₀) (mk f hf) =
      LpDirectIntegral.mk (fun z ↦ (z, f z)) (mem_trivial_of_mem hf) := by
  rfl

/-- For a separable normed additive group $Y$, membership in the zero-based $L^p$-continuum product
$L^p_0(\Omega, \mu, Y)$ is equivalent to `MemLp f (ENNReal.ofReal p) μ`. -/
theorem mem_zero_iff_memLp {Y : Type*} [NormedAddCommGroup Y] [SeparableSpace Y]
    (f : Ω → Y) :
    LpContinuumProd.Mem Ω μ Y p 0 f ↔ MemLp f (ENNReal.ofReal p) μ := by
  let mY : MeasurableSpace Y := borel Y
  have : BorelSpace Y := ⟨rfl⟩
  have hdist0 : (fun z ↦ dist (f z) ((0 : Ω → Y) z)) = fun z ↦ ‖f z‖ := by
    funext z; exact dist_zero_right (f z)
  rw [mem_def, memLp_iff, hdist0]
  refine ⟨fun ⟨hnm, hfin⟩ ↦ ?_, fun hmem ↦ ?_⟩
  · have hasm : AEStronglyMeasurable f μ :=
      aestronglyMeasurable_iff_nullMeasurable_separable.mpr
        ⟨hnm, Set.univ, IsSeparable.of_separableSpace Set.univ,
          Eventually.of_forall fun _ ↦ Set.mem_univ _⟩
    rwa [← eLpNorm_norm f hasm]
  · have hasm : AEStronglyMeasurable f μ := MemLp.aestronglyMeasurable hmem
    refine ⟨(aestronglyMeasurable_iff_nullMeasurable_separable.mp hasm).1, ?_⟩
    rw [eLpNorm_norm f hasm]
    exact hmem

/-- Canonical isometric equivalence between the zero-based $L^p$-continuum product
$L^p_0(\Omega, \mu, Y)$ and the classical Bochner space `MeasureTheory.Lp Y (ENNReal.ofReal p) μ`
for any separable normed additive commutative group $Y$ and $1 \le p$. -/
noncomputable def isometryEquivLp {Y : Type*} [NormedAddCommGroup Y] [SeparableSpace Y]
    [Fact (1 ≤ p)] :
    LpContinuumProd Ω μ Y p 0 ≃ᵢ _root_.MeasureTheory.Lp Y (ENNReal.ofReal p) μ where
  toFun := Quotient.lift
    (fun f ↦ ((mem_zero_iff_memLp f.1).mp f.2).toLp f.1)
    (fun _ _ hfg ↦ (MemLp.toLp_eq_toLp_iff _ _).mpr hfg)
  invFun := fun y ↦ mk (y : Ω → Y) ((mem_zero_iff_memLp (y : Ω → Y)).mpr (Lp.memLp y))
  left_inv := fun x ↦ ind
    (fun f hf ↦ (mk_eq_mk_iff _ _).mpr (((mem_zero_iff_memLp f).mp hf).coeFn_toLp)) x
  right_inv := fun y ↦ Lp.toLp_coeFn y (Lp.memLp y)
  isometry_toFun := Isometry.of_dist_eq fun x y ↦ ind (fun f hf ↦ ind (fun g hg ↦ by
    change dist (((mem_zero_iff_memLp f).mp hf).toLp f) (((mem_zero_iff_memLp g).mp hg).toLp g) =
      dist (mk f hf) (mk g hg)
    have hf_mem : MemLp f (ENNReal.ofReal p) μ := (mem_zero_iff_memLp f).mp hf
    have hg_mem : MemLp g (ENNReal.ofReal p) μ := (mem_zero_iff_memLp g).mp hg
    rw [dist_mk, dist_eq_norm, Lp.norm_def]
    congr 1
    have hsub : (↑(hf_mem.toLp f - hg_mem.toLp g) : Ω → Y) =ᵐ[μ] f - g :=
      (Lp.coeFn_sub _ _).trans (hf_mem.coeFn_toLp.sub hg_mem.coeFn_toLp)
    rw [eLpNorm_congr_ae hsub, ← eLpNorm_norm (f - g)
      (hf_mem.aestronglyMeasurable.sub hg_mem.aestronglyMeasurable)]
    congr 1
    funext z
    simp [Pi.sub_apply, dist_eq_norm]) y) x

@[simp]
theorem isometryEquivLp_mk {Y : Type*} [NormedAddCommGroup Y] [SeparableSpace Y]
    [Fact (1 ≤ p)] (f : Ω → Y) (hf : LpContinuumProd.Mem Ω μ Y p 0 f) :
    (isometryEquivLp (Ω := Ω) (μ := μ) (p := p) (mk f hf) : Ω → Y) =ᵐ[μ] f :=
  ((mem_zero_iff_memLp f).mp hf).coeFn_toLp

end LpContinuumProd

end LpContinuumProd

/-! ### Nontrivial Witnesses and Sharpness of Fiber Separability -/

section Witnesses

/-- Positive witness for `MetricBundle.IsMeasurable`: the trivial bundle
$\mathbb{R} \times \mathbb{R} \to \mathbb{R}$ is measurable. -/
theorem isMeasurable_trivial_real : (MetricBundle.trivial ℝ ℝ).IsMeasurable :=
  inferInstance

/-- Positive witness for `MetricBundle.IsMeasurableSection`: the zero section $x \mapsto (x, 0)$
of $\mathbb{R} \times \mathbb{R} \to \mathbb{R}$ is measurable with respect to `Measure.dirac 0`. -/
theorem isMeasurableSection_trivial_zero_real :
    (MetricBundle.trivial ℝ ℝ).IsMeasurableSection (Measure.dirac (0 : ℝ))
      (fun x : ℝ ↦ (x, (0 : ℝ))) :=
  (MetricBundle.isMeasurableSection_trivial_iff ℝ ℝ).mpr measurable_const.nullMeasurable

/-- Negative witness for `MetricBundle.IsMeasurableSection`: the shifted map $x \mapsto (x + 1, 0)$
is not a section of $\mathbb{R} \times \mathbb{R} \to \mathbb{R}$. -/
theorem not_isMeasurableSection_trivial_shift_real :
    ¬ (MetricBundle.trivial ℝ ℝ).IsMeasurableSection (Measure.dirac (0 : ℝ))
      (fun x : ℝ ↦ (x + 1, (0 : ℝ))) := fun h ↦ by
  have h0 := h.1 (0 : ℝ)
  simp only [MetricBundle.trivial_proj] at h0
  norm_num at h0

/-- Nontriviality witness for `LpDirectIntegral`: the $L^2$-direct integral of the trivial bundle
$\mathbb{R} \times \mathbb{R} \to \mathbb{R}$ over $(\mathbb{R}, \delta_0)$ is nontrivial. -/
theorem nontrivial_lpDirectIntegral_trivial_real :
    Nontrivial (LpDirectIntegral (MetricBundle.trivial ℝ ℝ) (Measure.dirac (0 : ℝ)) 2
      (fun x : ℝ ↦ (x, (0 : ℝ)))) := by
  have : Fact ((1 : ℝ) ≤ 2) := ⟨by norm_num⟩
  have h0 : (MetricBundle.trivial ℝ ℝ).IsMeasurableSection (Measure.dirac (0 : ℝ))
      (fun x : ℝ ↦ (x, (0 : ℝ))) := isMeasurableSection_trivial_zero_real
  have h1 : (MetricBundle.trivial ℝ ℝ).IsMeasurableSection (Measure.dirac (0 : ℝ))
      (fun x : ℝ ↦ (x, (1 : ℝ))) :=
    (MetricBundle.isMeasurableSection_trivial_iff ℝ ℝ).mpr measurable_const.nullMeasurable
  let x₀ := LpDirectIntegral.base (p := 2) h0
  let x₁ := LpDirectIntegral.mkOfSection (p := 2) (s₀ := fun x : ℝ ↦ (x, (0 : ℝ)))
    (fun x : ℝ ↦ (x, (1 : ℝ))) h1 (fun _ ↦ rfl) (by
      have heq : (fun x : ℝ ↦ (MetricBundle.trivial ℝ ℝ).fiberDist x ⟨(x, 1), rfl⟩ ⟨(x, 0), rfl⟩) =
          fun _ : ℝ ↦ (1 : ℝ) := by
        funext x; rw [MetricBundle.fiberDist_trivial]; norm_num [Real.dist_eq]
      rw [heq]
      exact (memLp_const (1 : ℝ)).eLpNorm_lt_top)
  refine ⟨⟨x₀, x₁, fun h ↦ ?_⟩⟩
  have hae : (fun x : ℝ ↦ (x, (0 : ℝ))) =ᵐ[Measure.dirac (0 : ℝ)] fun x : ℝ ↦ (x, (1 : ℝ)) :=
    (LpDirectIntegral.mk_eq_mk_iff _ _).mp h
  have hzero : Measure.dirac (0 : ℝ) {x : ℝ | (x, (0 : ℝ)) ≠ (x, (1 : ℝ))} = 0 := ae_iff.mp hae
  have hset : {x : ℝ | (x, (0 : ℝ)) ≠ (x, (1 : ℝ))} = Set.univ := by
    ext x; simp
  rw [hset, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_of_mem (Set.mem_univ _)]
    at hzero
  exact one_ne_zero hzero

private lemma not_measurableSet_diag_prod_top {α : Type}
    (hcard : Cardinal.continuum < Cardinal.mk α) :
    ¬ @MeasurableSet (α × α) (@Prod.instMeasurableSpace α α ⊤ ⊤) {p : α × α | p.1 = p.2} := by
  classical
  have hgen : ∀ S : Set (α × α),
      @MeasurableSet (α × α) (@Prod.instMeasurableSpace α α ⊤ ⊤) S →
      ∃ (A B : ℕ → Set α),
        @MeasurableSet (α × α)
          (MeasurableSpace.generateFrom (Set.range fun n ↦ A n ×ˢ B n)) S := by
    intro S hS
    let m : MeasurableSpace (α × α) :=
      { MeasurableSet' := fun T ↦ ∃ (A B : ℕ → Set α),
          @MeasurableSet (α × α)
            (MeasurableSpace.generateFrom (Set.range fun n ↦ A n ×ˢ B n)) T
        measurableSet_empty := ⟨fun _ ↦ ∅, fun _ ↦ ∅,
          @MeasurableSet.empty (α × α) (MeasurableSpace.generateFrom _)⟩
        measurableSet_compl := fun T ⟨A, B, hT⟩ ↦ ⟨A, B, hT.compl⟩
        measurableSet_iUnion := fun f hf ↦ by
          choose A B hAB using hf
          let e : ℕ × ℕ ≃ ℕ := Nat.pairEquiv
          refine ⟨fun k ↦ A (e.symm k).1 (e.symm k).2, fun k ↦ B (e.symm k).1 (e.symm k).2, ?_⟩
          refine @MeasurableSet.iUnion _ _ _ _ _ fun i ↦ ?_
          refine MeasurableSpace.generateFrom_mono ?_ _ (hAB i)
          rintro _ ⟨j, rfl⟩
          exact ⟨e (i, j), by simp only [Equiv.symm_apply_apply]⟩ }
    have hle : @Prod.instMeasurableSpace α α ⊤ ⊤ ≤ m := by
      refine sup_le ?_ ?_
      · intro T hT
        rcases hT with ⟨U, -, rfl⟩
        refine ⟨fun _ ↦ U, fun _ ↦ Set.univ,
          MeasurableSpace.measurableSet_generateFrom ⟨0, by ext ⟨a, b⟩; simp⟩⟩
      · intro T hT
        rcases hT with ⟨V, -, rfl⟩
        refine ⟨fun _ ↦ Set.univ, fun _ ↦ V,
          MeasurableSpace.measurableSet_generateFrom ⟨0, by ext ⟨a, b⟩; simp⟩⟩
    exact hle S hS
  intro hdiag
  rcases hgen _ hdiag with ⟨A, B, hAB⟩
  let sig : α → (ℕ → Bool) := fun a n ↦ decide (a ∈ A n)
  have hnot_inj : ¬ Injective sig := fun hinj ↦ by
    have hle : Cardinal.mk α ≤ Cardinal.mk (ℕ → Bool) := Cardinal.mk_le_of_injective hinj
    have hmk : Cardinal.mk (ℕ → Bool) = Cardinal.continuum := by
      rw [Cardinal.mk_pi, Cardinal.prod_const, Cardinal.mk_bool, Cardinal.mk_denumerable]
      simp [Cardinal.two_power_aleph0]
    exact hcard.not_ge (hmk ▸ hle)
  unfold Injective at hnot_inj
  push Not at hnot_inj
  rcases hnot_inj with ⟨a₁, a₂, hsig, hne⟩
  have hA_eq : ∀ n : ℕ, a₁ ∈ A n ↔ a₂ ∈ A n := fun n ↦ by
    have := congrFun hsig n
    simpa only [sig, decide_eq_decide] using this
  have hind : ∀ T : Set (α × α),
      @MeasurableSet (α × α)
        (MeasurableSpace.generateFrom (Set.range fun n ↦ A n ×ˢ B n)) T →
      ((a₁, a₁) ∈ T ↔ (a₂, a₁) ∈ T) := by
    intro T hT
    induction hT with
    | basic T hT =>
      rcases hT with ⟨n, rfl⟩
      simp only [mem_prod, hA_eq n]
    | empty => simp
    | compl T _ ih => simp only [mem_compl_iff, ih]
    | iUnion f _ ih => simp only [mem_iUnion, ih]
  have hcontra := (hind _ hAB).mp (rfl : a₁ = a₁)
  exact hne hcontra.symm

/-- Discrete `0`-`1` metric space on any type `α` (inducing the discrete topology `⊥`). -/
@[expose, instance_reducible]
noncomputable def discreteZeroOneMetricSpace (α : Type*) : MetricSpace α :=
  @MetricSpace.ofDistTopology α ⊥
    (fun a b ↦ @ite ℝ (a = b) (Classical.propDecidable _) 0 1)
    (fun _ ↦ by simp)
    (fun a b ↦ by split_ifs <;> simp_all [eq_comm])
    (fun a b c ↦ by split_ifs <;> norm_num; simp_all)
    (fun s ↦ by
      refine ⟨fun _ a ha ↦ ⟨1 / 2, by norm_num, fun b hb ↦ ?_⟩, fun _ ↦ trivial⟩
      by_cases hab : a = b
      · exact hab ▸ ha
      · rw [ite_eq_right hab] at hb
        linarith)
    (fun {a b} h ↦ by by_contra hne; rw [ite_eq_right hne] at h; norm_num at h)

/-- Negative sharpness witness (Nedoma's pathology): for the non-separable discrete metric space
`Set ℝ` (of cardinality $2^{\mathfrak{c}} > \mathfrak{c}$), the trivial metric bundle over
$\mathbb{R}$ is not measurable. This shows that separability of the typical fiber cannot be
dropped from `MetricBundle.isMeasurable_trivial`. -/
theorem not_isMeasurable_trivial_real_discrete_setReal :
    let _ : MetricSpace (Set ℝ) := discreteZeroOneMetricSpace (Set ℝ)
    ¬ (MetricBundle.trivial ℝ (Set ℝ)).IsMeasurable := by
  intro mSet hmeas
  have hborel_top : borel (Set ℝ) = ⊤ := by
    let _ : MeasurableSpace (Set ℝ) := borel (Set ℝ)
    have : OpensMeasurableSpace (Set ℝ) := ⟨le_rfl⟩
    ext s
    exact ⟨fun _ ↦ trivial, fun _ ↦ IsOpen.measurableSet (s := s) trivial⟩
  let ι : Set ℝ × Set ℝ → {p : (ℝ × Set ℝ) × (ℝ × Set ℝ) // p.1.1 = p.2.1} :=
    fun q ↦ ⟨((0, q.1), (0, q.2)), rfl⟩
  have hι_meas : @Measurable (Set ℝ × Set ℝ) {p : (ℝ × Set ℝ) × (ℝ × Set ℝ) // p.1.1 = p.2.1}
      (@Prod.instMeasurableSpace (Set ℝ) (Set ℝ) ⊤ ⊤)
      (@Subtype.instMeasurableSpace _ _
        (@Prod.instMeasurableSpace (ℝ × Set ℝ) (ℝ × Set ℝ)
          (borel (ℝ × Set ℝ)) (borel (ℝ × Set ℝ)))) ι := by
    have h0 : @Measurable (Set ℝ) (ℝ × Set ℝ) ⊤ (borel (ℝ × Set ℝ)) (fun a ↦ ((0 : ℝ), a)) := by
      rw [← hborel_top]
      exact (continuous_const.prodMk continuous_id).borel_measurable
    exact ((h0.comp measurable_fst).prodMk (h0.comp measurable_snd)).subtype_mk
  have hdist_meas := hmeas.measurable_fiberwiseDist.comp hι_meas
  have hpre : (fun q : Set ℝ × Set ℝ ↦ (MetricBundle.trivial ℝ (Set ℝ)).fiberwiseDist (ι q)) ⁻¹'
      ({0} : Set ℝ) = {q : Set ℝ × Set ℝ | q.1 = q.2} := by
    ext ⟨a, b⟩
    simp only [mem_preimage, mem_singleton_iff, mem_ofPred_eq, MetricBundle.fiberwiseDist, ι,
      MetricBundle.fiberDist_trivial]
    change (@ite ℝ (a = b) (Classical.propDecidable _) 0 1) = 0 ↔ a = b
    split_ifs <;> simp_all
  have hdiag : @MeasurableSet (Set ℝ × Set ℝ) (@Prod.instMeasurableSpace (Set ℝ) (Set ℝ) ⊤ ⊤)
      {q : Set ℝ × Set ℝ | q.1 = q.2} := by
    rw [← hpre]
    exact hdist_meas (measurableSet_singleton (0 : ℝ))
  have hcard : Cardinal.continuum < Cardinal.mk (Set ℝ) := by
    rw [Cardinal.mk_set, Cardinal.mk_real]
    exact Cardinal.cantor Cardinal.continuum
  exact not_measurableSet_diag_prod_top hcard hdiag

end Witnesses

end PaperLib.MeasureTheory
