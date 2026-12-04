module

public import PaperLib.Topology.SurfaceMappingClass.CurveSystem.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Invariant Closed Curves and the Polar Graph Transform

Topological definitions of invariant closed curves and attracting or repelling invariant closed
curves in $\mathbb{R} \times \mathbb{R}$ (built on `TopologicalSpace.IsSimpleClosedCurve`),
local homeomorphic conjugacy transfer theorems, polar graphs, and the polar graph transform
fixed-point and annular attraction theorems proved via Banach's contraction principle.

## Main declarations

- `PaperLib.Dynamics.NeimarkSacker.IsInvariantClosedCurve`,
  `PaperLib.Dynamics.NeimarkSacker.IsAttractingInvariantClosedCurve`,
  `PaperLib.Dynamics.NeimarkSacker.IsRepellingInvariantClosedCurve`: topological definitions of
  invariant closed curves and their attracting/repelling basins in $\mathbb{R} \times \mathbb{R}$.
- `PaperLib.Dynamics.NeimarkSacker.IsRepellingInvariantClosedCurve.of_local_inv`,
  `PaperLib.Dynamics.NeimarkSacker.isAttractingInvariantClosedCurve_of_conj_on`,
  `PaperLib.Dynamics.NeimarkSacker.isRepellingInvariantClosedCurve_of_conj_on`,
  `PaperLib.Dynamics.NeimarkSacker.IsAttractingInvariantClosedCurve.of_homeomorph`,
  `PaperLib.Dynamics.NeimarkSacker.IsRepellingInvariantClosedCurve.of_homeomorph`: local inverse
  and topological conjugacy transfer theorems.
- `PaperLib.Dynamics.NeimarkSacker.polarToCart`, `PaperLib.Dynamics.NeimarkSacker.polarGraph`,
  `PaperLib.Dynamics.NeimarkSacker.openAnnulus`,
  `PaperLib.Dynamics.NeimarkSacker.isSimpleClosedCurve_polarGraph`,
  `PaperLib.Dynamics.NeimarkSacker.isCompact_polarGraph`: polar graph curves and open annuli.
- `PaperLib.Dynamics.NeimarkSacker.periodicLipGraphSet`,
  `PaperLib.Dynamics.NeimarkSacker.exists_invariant_polarGraph_of_graphTransform`,
  `PaperLib.Dynamics.NeimarkSacker.exists_polarGraph_attracting_openAnnulus`,
  `PaperLib.Dynamics.NeimarkSacker.exists_isAttractingInvariantClosedCurve_of_polarMap`,
  `PaperLib.Dynamics.NeimarkSacker.isAttractingInvariantClosedCurve_modelPolar`: polar graph
  transform fixed-point theorem, geometric annular attraction theorem, and concrete witness.
-/

public section

namespace PaperLib.Dynamics.NeimarkSacker

open Set Function Filter Topology Metric
open TopologicalSpace (IsSimpleClosedCurve)
open scoped NNReal BoundedContinuousFunction

/-! ### Invariant closed curves in `ℝ × ℝ` -/

section InvariantClosedCurve

/-- A subset $\Gamma \subseteq \mathbb{R} \times \mathbb{R}$ is an invariant closed curve for
$F : \mathbb{R} \times \mathbb{R} \to \mathbb{R} \times \mathbb{R}$ if it is a simple closed curve
satisfying $F(\Gamma) = \Gamma$. -/
@[expose] def IsInvariantClosedCurve (F : ℝ × ℝ → ℝ × ℝ) (Γ : Set (ℝ × ℝ)) : Prop :=
  IsSimpleClosedCurve Γ ∧ F '' Γ = Γ

lemma isInvariantClosedCurve_def (F : ℝ × ℝ → ℝ × ℝ) (Γ : Set (ℝ × ℝ)) :
    IsInvariantClosedCurve F Γ ↔ IsSimpleClosedCurve Γ ∧ F '' Γ = Γ := Iff.rfl

@[simp, grind =]
lemma isInvariantClosedCurve_iff (F : ℝ × ℝ → ℝ × ℝ) (Γ : Set (ℝ × ℝ)) :
    IsInvariantClosedCurve F Γ ↔ IsSimpleClosedCurve Γ ∧ F '' Γ = Γ := Iff.rfl

/-- An invariant closed curve $\Gamma$ for $F$ is attracting if there exists a forward-invariant
open neighborhood $U \supseteq \Gamma$ such that $\mathrm{dist}(F^n(x), \Gamma) \to 0$ as
$n \to \infty$ for every $x \in U$. -/
@[expose] def IsAttractingInvariantClosedCurve (F : ℝ × ℝ → ℝ × ℝ) (Γ : Set (ℝ × ℝ)) : Prop :=
  IsInvariantClosedCurve F Γ ∧
    ∃ U : Set (ℝ × ℝ), IsOpen U ∧ Γ ⊆ U ∧ Set.MapsTo F U U ∧
      ∀ x ∈ U, Tendsto (fun n ↦ Metric.infDist (F^[n] x) Γ) atTop (𝓝 0)

lemma isAttractingInvariantClosedCurve_def (F : ℝ × ℝ → ℝ × ℝ) (Γ : Set (ℝ × ℝ)) :
    IsAttractingInvariantClosedCurve F Γ ↔
      IsInvariantClosedCurve F Γ ∧
        ∃ U : Set (ℝ × ℝ), IsOpen U ∧ Γ ⊆ U ∧ Set.MapsTo F U U ∧
          ∀ x ∈ U, Tendsto (fun n ↦ Metric.infDist (F^[n] x) Γ) atTop (𝓝 0) := Iff.rfl

@[grind =]
lemma isAttractingInvariantClosedCurve_iff (F : ℝ × ℝ → ℝ × ℝ) (Γ : Set (ℝ × ℝ)) :
    IsAttractingInvariantClosedCurve F Γ ↔
      IsInvariantClosedCurve F Γ ∧
        ∃ U : Set (ℝ × ℝ), IsOpen U ∧ Γ ⊆ U ∧ Set.MapsTo F U U ∧
          ∀ x ∈ U, Tendsto (fun n ↦ Metric.infDist (F^[n] x) Γ) atTop (𝓝 0) := Iff.rfl

/-- An invariant closed curve $\Gamma$ for $F$ is repelling if there exist an open neighborhood
$U \supseteq \Gamma$ and a local inverse $G : \mathbb{R} \times \mathbb{R} \to \mathbb{R} \times
\mathbb{R}$ mapping $U$ into $U$ such that $F \circ G = \mathrm{id}$ and $G \circ F = \mathrm{id}$
on $U$ and $\mathrm{dist}(G^n(x), \Gamma) \to 0$ as $n \to \infty$ for every $x \in U$. -/
@[expose] def IsRepellingInvariantClosedCurve (F : ℝ × ℝ → ℝ × ℝ) (Γ : Set (ℝ × ℝ)) : Prop :=
  IsInvariantClosedCurve F Γ ∧
    ∃ U : Set (ℝ × ℝ), IsOpen U ∧ Γ ⊆ U ∧
      ∃ G : ℝ × ℝ → ℝ × ℝ, Set.MapsTo G U U ∧
        (∀ x ∈ U, F (G x) = x) ∧ (∀ x ∈ U, G (F x) = x) ∧
        (∀ x ∈ U, Tendsto (fun n ↦ Metric.infDist (G^[n] x) Γ) atTop (𝓝 0))

lemma isRepellingInvariantClosedCurve_def (F : ℝ × ℝ → ℝ × ℝ) (Γ : Set (ℝ × ℝ)) :
    IsRepellingInvariantClosedCurve F Γ ↔
      IsInvariantClosedCurve F Γ ∧
        ∃ U : Set (ℝ × ℝ), IsOpen U ∧ Γ ⊆ U ∧
          ∃ G : ℝ × ℝ → ℝ × ℝ, Set.MapsTo G U U ∧
            (∀ x ∈ U, F (G x) = x) ∧ (∀ x ∈ U, G (F x) = x) ∧
            (∀ x ∈ U, Tendsto (fun n ↦ Metric.infDist (G^[n] x) Γ) atTop (𝓝 0)) := Iff.rfl

@[grind =]
lemma isRepellingInvariantClosedCurve_iff (F : ℝ × ℝ → ℝ × ℝ) (Γ : Set (ℝ × ℝ)) :
    IsRepellingInvariantClosedCurve F Γ ↔
      IsInvariantClosedCurve F Γ ∧
        ∃ U : Set (ℝ × ℝ), IsOpen U ∧ Γ ⊆ U ∧
          ∃ G : ℝ × ℝ → ℝ × ℝ, Set.MapsTo G U U ∧
            (∀ x ∈ U, F (G x) = x) ∧ (∀ x ∈ U, G (F x) = x) ∧
            (∀ x ∈ U, Tendsto (fun n ↦ Metric.infDist (G^[n] x) Γ) atTop (𝓝 0)) := Iff.rfl

/-- If $G$ is a local inverse of $F$ on an open neighborhood $U$ of a simple closed curve $\Gamma$
with $G(\Gamma) = \Gamma$, $G(U) \subseteq U$, and $\mathrm{dist}(G^n(x), \Gamma) \to 0$ on $U$,
then $\Gamma$ is a repelling invariant closed curve for $F$. -/
theorem IsRepellingInvariantClosedCurve.of_local_inv {F G : ℝ × ℝ → ℝ × ℝ} {Γ U : Set (ℝ × ℝ)}
    (hΓ : IsSimpleClosedCurve Γ) (hGΓ : G '' Γ = Γ) (hU : IsOpen U) (hΓU : Γ ⊆ U)
    (hGU : Set.MapsTo G U U) (hFG : ∀ x ∈ U, F (G x) = x) (hGF : ∀ x ∈ U, G (F x) = x)
    (hattr : ∀ x ∈ U, Tendsto (fun n ↦ Metric.infDist (G^[n] x) Γ) atTop (𝓝 0)) :
    IsRepellingInvariantClosedCurve F Γ := by
  refine ⟨⟨hΓ, ?_⟩, U, hU, hΓU, G, hGU, hFG, hGF, hattr⟩
  ext y
  constructor
  · rintro ⟨x, hxΓ, rfl⟩
    rcases (hGΓ.symm ▸ hxΓ : x ∈ G '' Γ) with ⟨z, hzΓ, rfl⟩
    rwa [hFG z (hΓU hzΓ)]
  · intro hyΓ
    exact ⟨G y, hGΓ ▸ Set.mem_image_of_mem G hyΓ, hFG y (hΓU hyΓ)⟩

end InvariantClosedCurve

/-! ### Local topological conjugacy transfer -/

section LocalConjugacy

private lemma isSimpleClosedCurve_image_of_local_homeo {Φ Ψ : ℝ × ℝ → ℝ × ℝ}
    {V W Γ : Set (ℝ × ℝ)} (hΦ : ContinuousOn Φ V) (hΨ : ContinuousOn Ψ W)
    (hΦVW : Set.MapsTo Φ V W) (hleft : Set.LeftInvOn Ψ Φ V) (hright : Set.RightInvOn Ψ Φ W)
    (hΓV : Γ ⊆ V) (hΓ : IsSimpleClosedCurve Γ) :
    IsSimpleClosedCurve (Φ '' Γ) := by
  rcases hΓ with ⟨e⟩
  have hΦΓW : Φ '' Γ ⊆ W := fun y ⟨x, hx, hxy⟩ ↦ hxy ▸ hΦVW (hΓV hx)
  let eΓ : Γ ≃ₜ (Φ '' Γ) :=
    { toFun := fun x ↦ ⟨Φ x.1, Set.mem_image_of_mem Φ x.2⟩
      invFun := fun y ↦ ⟨Ψ y.1, by
        rcases y.2 with ⟨x, hx, hxy⟩
        simpa only [← hxy, hleft (hΓV hx)] using hx⟩
      left_inv := fun x ↦ Subtype.ext (hleft (hΓV x.2))
      right_inv := fun y ↦ Subtype.ext (hright (hΦΓW y.2))
      continuous_toFun :=
        Continuous.subtype_mk (hΦ.comp_continuous continuous_subtype_val fun x ↦ hΓV x.2)
          (fun x ↦ Set.mem_image_of_mem Φ x.2)
      continuous_invFun :=
        Continuous.subtype_mk (hΨ.comp_continuous continuous_subtype_val fun y ↦ hΦΓW y.2)
          (fun y ↦ by
            rcases y.2 with ⟨x, hx, hxy⟩
            simpa only [Function.comp_apply, ← hxy, hleft (hΓV hx)] using hx) }
  exact ⟨e.trans eΓ⟩

private lemma tendsto_infDist_image_of_continuousOn {Φ : ℝ × ℝ → ℝ × ℝ} {V Γ : Set (ℝ × ℝ)}
    {seq : ℕ → ℝ × ℝ} (hΦ : ContinuousOn Φ V) (hV : IsOpen V) (hΓV : Γ ⊆ V)
    (hΓcomp : IsCompact Γ) (hΓne : Γ.Nonempty)
    (hseq : Tendsto (fun n ↦ Metric.infDist (seq n) Γ) atTop (𝓝 0)) :
    Tendsto (fun n ↦ Metric.infDist (Φ (seq n)) (Φ '' Γ)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let O : Set (ℝ × ℝ) := V ∩ Φ ⁻¹' Metric.thickening ε (Φ '' Γ)
  have hO_open : IsOpen O := hΦ.isOpen_inter_preimage hV Metric.isOpen_thickening
  have hΓO : Γ ⊆ O := fun x hx ↦
    ⟨hΓV hx, Metric.self_subset_thickening hε (Φ '' Γ) (Set.mem_image_of_mem Φ hx)⟩
  rcases hΓcomp.exists_thickening_subset_open hO_open hΓO with ⟨δ, hδ, hthick⟩
  rcases (Metric.tendsto_atTop.mp hseq) δ hδ with ⟨N, hN⟩
  refine ⟨N, fun n hn ↦ ?_⟩
  have hdist_lt : Metric.infDist (seq n) Γ < δ := by
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg] using hN n hn
  have hΦ_thick : Φ (seq n) ∈ Metric.thickening ε (Φ '' Γ) :=
    (hthick ((Metric.mem_thickening_iff_infDist_lt hΓne).mpr hdist_lt)).2
  have hlt : Metric.infDist (Φ (seq n)) (Φ '' Γ) < ε :=
    (Metric.mem_thickening_iff_infDist_lt (hΓne.image Φ)).mp hΦ_thick
  simpa only [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg] using hlt

private lemma iterate_conj_on {F F' Φ Ψ : ℝ × ℝ → ℝ × ℝ} {U V W : Set (ℝ × ℝ)}
    (hUV : U ⊆ V) (hΦVW : Set.MapsTo Φ V W) (hleft : Set.LeftInvOn Ψ Φ V)
    (hFU : Set.MapsTo F U U) (hconj : ∀ y ∈ W, F' y = Φ (F (Ψ y)))
    {x : ℝ × ℝ} (hx : x ∈ U) :
    ∀ n : ℕ, F'^[n] (Φ x) = Φ (F^[n] x) := by
  intro n
  induction n with
  | zero => rfl
  | succ k ih =>
    have hFkU : F^[k] x ∈ U := hFU.iterate k hx
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
      hconj _ (hΦVW (hUV hFkU)), hleft (hUV hFkU)]

private lemma isOpen_image_of_local_homeo {Φ Ψ : ℝ × ℝ → ℝ × ℝ} {V W U : Set (ℝ × ℝ)}
    (hW : IsOpen W) (hΨ : ContinuousOn Ψ W) (hΦVW : Set.MapsTo Φ V W)
    (hleft : Set.LeftInvOn Ψ Φ V) (hright : Set.RightInvOn Ψ Φ W)
    (hU : IsOpen U) (hUV : U ⊆ V) :
    IsOpen (Φ '' U) := by
  have hΦU_eq : Φ '' U = W ∩ Ψ ⁻¹' U := by
    ext y
    exact ⟨fun ⟨x, hxU, hxy⟩ ↦ hxy ▸
        ⟨hΦVW (hUV hxU), by simpa only [Set.mem_preimage, hleft (hUV hxU)] using hxU⟩,
      fun ⟨hyW, hyU⟩ ↦ ⟨Ψ y, hyU, hright hyW⟩⟩
  rw [hΦU_eq]
  exact hΨ.isOpen_inter_preimage hW hU

/-- **Local conjugacy transfer for attracting invariant closed curves**: if $\Phi, \Psi$ are
inverse homeomorphisms between open sets $V, W \subseteq \mathbb{R} \times \mathbb{R}$,
$U \subseteq V$ is an open forward-invariant attracting neighborhood of a simple closed curve
$\Gamma \subseteq U$ for $F$, and $F'(y) = \Phi(F(\Psi(y)))$ on $W$, then $\Phi(\Gamma)$ is an
attracting invariant closed curve for $F'$ with open basin $\Phi(U)$. -/
theorem isAttractingInvariantClosedCurve_of_conj_on {F F' Φ Ψ : ℝ × ℝ → ℝ × ℝ}
    {V W U Γ : Set (ℝ × ℝ)} (hV : IsOpen V) (hW : IsOpen W)
    (hΦ : ContinuousOn Φ V) (hΨ : ContinuousOn Ψ W)
    (hΦVW : Set.MapsTo Φ V W) (hleft : Set.LeftInvOn Ψ Φ V) (hright : Set.RightInvOn Ψ Φ W)
    (hU : IsOpen U) (hUV : U ⊆ V) (hΓU : Γ ⊆ U)
    (hΓ : IsSimpleClosedCurve Γ) (hFΓ : F '' Γ = Γ) (hFU : Set.MapsTo F U U)
    (hattr : ∀ x ∈ U, Tendsto (fun n ↦ Metric.infDist (F^[n] x) Γ) atTop (𝓝 0))
    (hconj : ∀ y ∈ W, F' y = Φ (F (Ψ y))) :
    IsAttractingInvariantClosedCurve F' (Φ '' Γ) := by
  have hΓV : Γ ⊆ V := hΓU.trans hUV
  have hF'Γ : F' '' (Φ '' Γ) = Φ '' Γ := by
    ext z
    constructor
    · rintro ⟨y, ⟨x, hxΓ, rfl⟩, rfl⟩
      rw [hconj _ (hΦVW (hΓV hxΓ)), hleft (hΓV hxΓ)]
      exact Set.mem_image_of_mem Φ (hFΓ ▸ Set.mem_image_of_mem F hxΓ)
    · rintro ⟨x, hxΓ, rfl⟩
      rcases (hFΓ.symm ▸ hxΓ : x ∈ F '' Γ) with ⟨w, hwΓ, rfl⟩
      exact ⟨Φ w, Set.mem_image_of_mem Φ hwΓ, by rw [hconj _ (hΦVW (hΓV hwΓ)), hleft (hΓV hwΓ)]⟩
  have hF'ΦU : Set.MapsTo F' (Φ '' U) (Φ '' U) := by
    rintro y ⟨x, hxU, rfl⟩
    rw [hconj _ (hΦVW (hUV hxU)), hleft (hUV hxU)]
    exact Set.mem_image_of_mem Φ (hFU hxU)
  refine ⟨⟨isSimpleClosedCurve_image_of_local_homeo hΦ hΨ hΦVW hleft hright hΓV hΓ, hF'Γ⟩,
    Φ '' U, isOpen_image_of_local_homeo hW hΨ hΦVW hleft hright hU hUV,
    Set.image_mono hΓU, hF'ΦU, ?_⟩
  rintro y ⟨x, hxU, rfl⟩
  have hiter := iterate_conj_on hUV hΦVW hleft hFU hconj hxU
  exact (tendsto_infDist_image_of_continuousOn hΦ hV hΓV hΓ.isCompact hΓ.nonempty
    (hattr x hxU)).congr fun n ↦ by rw [hiter n]

/-- **Local conjugacy transfer for repelling invariant closed curves**: under inverse local
homeomorphisms $\Phi, \Psi$ between open sets $V, W$ and an open neighborhood $U \subseteq V$ of
$\Gamma$ carrying an attracting local inverse $G$ of $F$ with $F(U) \subseteq V$, the conjugate
map $F'(y) = \Phi(F(\Psi(y)))$ on $W$ has $\Phi(\Gamma)$ as a repelling invariant closed curve
with repelling neighborhood $\Phi(U)$. -/
theorem isRepellingInvariantClosedCurve_of_conj_on {F G F' Φ Ψ : ℝ × ℝ → ℝ × ℝ}
    {V W U Γ : Set (ℝ × ℝ)} (hV : IsOpen V) (hW : IsOpen W)
    (hΦ : ContinuousOn Φ V) (hΨ : ContinuousOn Ψ W)
    (hΦVW : Set.MapsTo Φ V W) (hleft : Set.LeftInvOn Ψ Φ V) (hright : Set.RightInvOn Ψ Φ W)
    (hU : IsOpen U) (hUV : U ⊆ V) (hΓU : Γ ⊆ U)
    (hΓ : IsSimpleClosedCurve Γ) (hGΓ : G '' Γ = Γ) (hGU : Set.MapsTo G U U)
    (hFUV : Set.MapsTo F U V) (hFG : ∀ x ∈ U, F (G x) = x) (hGF : ∀ x ∈ U, G (F x) = x)
    (hattr : ∀ x ∈ U, Tendsto (fun n ↦ Metric.infDist (G^[n] x) Γ) atTop (𝓝 0))
    (hconj : ∀ y ∈ W, F' y = Φ (F (Ψ y))) :
    IsRepellingInvariantClosedCurve F' (Φ '' Γ) := by
  let G' : ℝ × ℝ → ℝ × ℝ := fun y ↦ Φ (G (Ψ y))
  have hG'_attr : IsAttractingInvariantClosedCurve G' (Φ '' Γ) :=
    isAttractingInvariantClosedCurve_of_conj_on hV hW hΦ hΨ hΦVW hleft hright
      hU hUV hΓU hΓ hGΓ hGU hattr (fun _ _ ↦ rfl)
  have hG'ΦU : Set.MapsTo G' (Φ '' U) (Φ '' U) := by
    rintro y ⟨x, hxU, rfl⟩
    change Φ (G (Ψ (Φ x))) ∈ Φ '' U
    rw [hleft (hUV hxU)]
    exact Set.mem_image_of_mem Φ (hGU hxU)
  have hF'G' : ∀ y ∈ Φ '' U, F' (G' y) = y := by
    rintro y ⟨x, hxU, rfl⟩
    have hGy : G' (Φ x) = Φ (G x) := by
      change Φ (G (Ψ (Φ x))) = Φ (G x)
      rw [hleft (hUV hxU)]
    rw [hGy, hconj _ (hΦVW (hUV (hGU hxU))), hleft (hUV (hGU hxU)), hFG x hxU]
  have hG'F' : ∀ y ∈ Φ '' U, G' (F' y) = y := by
    rintro y ⟨x, hxU, rfl⟩
    have hF'x : F' (Φ x) = Φ (F x) := by
      rw [hconj _ (hΦVW (hUV hxU)), hleft (hUV hxU)]
    rw [hF'x]
    change Φ (G (Ψ (Φ (F x)))) = Φ x
    rw [hleft (hFUV hxU), hGF x hxU]
  have hG'_tend : ∀ y ∈ Φ '' U,
      Tendsto (fun n ↦ Metric.infDist (G'^[n] y) (Φ '' Γ)) atTop (𝓝 0) := by
    rintro y ⟨x, hxU, rfl⟩
    have hiter := iterate_conj_on hUV hΦVW hleft hGU (fun _ _ ↦ rfl) hxU
    exact (tendsto_infDist_image_of_continuousOn hΦ hV (hΓU.trans hUV) hΓ.isCompact hΓ.nonempty
      (hattr x hxU)).congr fun n ↦ by rw [hiter n]
  exact IsRepellingInvariantClosedCurve.of_local_inv hG'_attr.1.1 hG'_attr.1.2
    (isOpen_image_of_local_homeo hW hΨ hΦVW hleft hright hU hUV)
    (Set.image_mono hΓU) hG'ΦU hF'G' hG'F' hG'_tend

/-- Global homeomorphic conjugacy preserves attracting invariant closed curves. -/
theorem IsAttractingInvariantClosedCurve.of_homeomorph {F F' : ℝ × ℝ → ℝ × ℝ} {Γ : Set (ℝ × ℝ)}
    (Φ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) (h : IsAttractingInvariantClosedCurve F Γ)
    (hconj : ∀ y, F' y = Φ (F (Φ.symm y))) :
    IsAttractingInvariantClosedCurve F' (Φ '' Γ) := by
  rcases h with ⟨⟨hΓ, hFΓ⟩, U, hU, hΓU, hFU, hattr⟩
  exact isAttractingInvariantClosedCurve_of_conj_on isOpen_univ isOpen_univ
    Φ.continuous.continuousOn Φ.symm.continuous.continuousOn
    (mapsTo_univ _ _) (fun x _ ↦ Φ.symm_apply_apply x)
    (fun y _ ↦ Φ.apply_symm_apply y) hU (subset_univ U) hΓU hΓ hFΓ hFU hattr
    (fun y _ ↦ hconj y)

/-- Global homeomorphic conjugacy preserves repelling invariant closed curves. -/
theorem IsRepellingInvariantClosedCurve.of_homeomorph {F F' : ℝ × ℝ → ℝ × ℝ} {Γ : Set (ℝ × ℝ)}
    (Φ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) (h : IsRepellingInvariantClosedCurve F Γ)
    (hconj : ∀ y, F' y = Φ (F (Φ.symm y))) :
    IsRepellingInvariantClosedCurve F' (Φ '' Γ) := by
  rcases h with ⟨⟨hΓ, hFΓ⟩, U, hU, hΓU, G, hGU, hFG, hGF, hattr⟩
  have hGΓ : G '' Γ = Γ := by
    ext z
    constructor
    · rintro ⟨x, hxΓ, rfl⟩
      rcases (hFΓ.symm ▸ hxΓ : x ∈ F '' Γ) with ⟨w, hwΓ, rfl⟩
      rwa [hGF w (hΓU hwΓ)]
    · intro hzΓ
      exact ⟨F z, hFΓ ▸ Set.mem_image_of_mem F hzΓ, hGF z (hΓU hzΓ)⟩
  exact isRepellingInvariantClosedCurve_of_conj_on isOpen_univ isOpen_univ
    Φ.continuous.continuousOn Φ.symm.continuous.continuousOn
    (mapsTo_univ _ _) (fun x _ ↦ Φ.symm_apply_apply x)
    (fun y _ ↦ Φ.apply_symm_apply y) hU (subset_univ U) hΓU hΓ hGΓ hGU (mapsTo_univ _ _)
    hFG hGF hattr (fun y _ ↦ hconj y)

end LocalConjugacy

/-! ### Polar coordinates, polar graphs, and open annuli -/

section PolarGraphs

/-- Polar-to-Cartesian coordinate map $(r, \theta) \mapsto (r \cos \theta, r \sin \theta)$. -/
@[expose] noncomputable def polarToCart (r θ : ℝ) : ℝ × ℝ :=
  (r * Real.cos θ, r * Real.sin θ)

lemma polarToCart_def (r θ : ℝ) :
    polarToCart r θ = (r * Real.cos θ, r * Real.sin θ) := rfl

@[simp, grind =]
lemma polarToCart_fst (r θ : ℝ) : (polarToCart r θ).1 = r * Real.cos θ := rfl

@[simp, grind =]
lemma polarToCart_snd (r θ : ℝ) : (polarToCart r θ).2 = r * Real.sin θ := rfl

@[simp, grind =]
lemma polarToCart_add_two_pi (r θ : ℝ) :
    polarToCart r (θ + 2 * Real.pi) = polarToCart r θ := by
  simp only [polarToCart, Real.cos_add_two_pi, Real.sin_add_two_pi]

@[simp, grind =]
lemma polarToCart_add_int_mul_two_pi (r θ : ℝ) (k : ℤ) :
    polarToCart r (θ + k * (2 * Real.pi)) = polarToCart r θ := by
  simp only [polarToCart, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

lemma polarToCart_radius_sq (r θ : ℝ) :
    (polarToCart r θ).1 ^ 2 + (polarToCart r θ).2 ^ 2 = r ^ 2 := by
  calc
    (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2
        = r ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
    _ = r ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]

/-- Euclidean radius of `polarToCart r θ` equals `|r|`. -/
lemma sqrt_polarToCart_sq (r θ : ℝ) :
    Real.sqrt ((polarToCart r θ).1 ^ 2 + (polarToCart r θ).2 ^ 2) = |r| := by
  rw [polarToCart_radius_sq, Real.sqrt_sq_eq_abs]

lemma polarToCart_eq_iff_of_pos {r₁ r₂ θ₁ θ₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    polarToCart r₁ θ₁ = polarToCart r₂ θ₂ ↔
      r₁ = r₂ ∧ ∃ k : ℤ, θ₁ = θ₂ + k * (2 * Real.pi) := by
  constructor
  · intro h
    have hsq : r₁ ^ 2 = r₂ ^ 2 := by
      have h1 := congrArg (fun p : ℝ × ℝ ↦ p.1 ^ 2 + p.2 ^ 2) h
      simpa only [polarToCart_radius_sq] using h1
    have hr : r₁ = r₂ := by nlinarith
    subst hr
    have hcos : Real.cos θ₁ = Real.cos θ₂ :=
      mul_left_cancel₀ hr₁.ne' (by simpa only [polarToCart_fst] using congrArg Prod.fst h)
    have hsin : Real.sin θ₁ = Real.sin θ₂ :=
      mul_left_cancel₀ hr₁.ne' (by simpa only [polarToCart_snd] using congrArg Prod.snd h)
    have hexp : Circle.exp θ₁ = Circle.exp θ₂ := by
      apply Circle.ext
      simp only [Circle.coe_exp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        hcos, hsin]
    exact ⟨rfl, Circle.exp_eq_exp.mp hexp⟩
  · rintro ⟨rfl, k, rfl⟩
    exact polarToCart_add_int_mul_two_pi r₁ θ₂ k

lemma polarToCart_exists (p : ℝ × ℝ) :
    ∃ θ : ℝ, p = polarToCart (Real.sqrt (p.1 ^ 2 + p.2 ^ 2)) θ := by
  let z : ℂ := ⟨p.1, p.2⟩
  have hz_norm : ‖z‖ = Real.sqrt (p.1 ^ 2 + p.2 ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_apply]
    simp [z, sq]
  refine ⟨Complex.arg z, Prod.ext ?_ ?_⟩
  · simp only [polarToCart_fst, ← hz_norm, Complex.norm_mul_cos_arg]; rfl
  · simp only [polarToCart_snd, ← hz_norm, Complex.norm_mul_sin_arg]; rfl

/-- The polar graph $\Gamma_u = \{(u(\theta)\cos\theta, u(\theta)\sin\theta) \mid \theta \in
\mathbb{R}\}$ associated to a radial function $u : \mathbb{R} \to \mathbb{R}$. -/
@[expose] noncomputable def polarGraph (u : ℝ → ℝ) : Set (ℝ × ℝ) :=
  Set.range (fun θ ↦ polarToCart (u θ) θ)

lemma polarGraph_def (u : ℝ → ℝ) :
    polarGraph u = Set.range (fun θ ↦ polarToCart (u θ) θ) := rfl

@[grind =]
lemma mem_polarGraph_iff {u : ℝ → ℝ} {p : ℝ × ℝ} :
    p ∈ polarGraph u ↔ ∃ θ : ℝ, polarToCart (u θ) θ = p := Iff.rfl

/-- The open annulus $\{p \in \mathbb{R} \times \mathbb{R} \mid r_1 < \sqrt{p_1^2 + p_2^2} <
r_2\}$. -/
@[expose] noncomputable def openAnnulus (r₁ r₂ : ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | r₁ < Real.sqrt (p.1 ^ 2 + p.2 ^ 2) ∧ Real.sqrt (p.1 ^ 2 + p.2 ^ 2) < r₂}

lemma openAnnulus_def (r₁ r₂ : ℝ) :
    openAnnulus r₁ r₂ =
      {p : ℝ × ℝ | r₁ < Real.sqrt (p.1 ^ 2 + p.2 ^ 2) ∧ Real.sqrt (p.1 ^ 2 + p.2 ^ 2) < r₂} :=
  rfl

@[simp, grind =]
lemma mem_openAnnulus_iff {r₁ r₂ : ℝ} {p : ℝ × ℝ} :
    p ∈ openAnnulus r₁ r₂ ↔
      r₁ < Real.sqrt (p.1 ^ 2 + p.2 ^ 2) ∧ Real.sqrt (p.1 ^ 2 + p.2 ^ 2) < r₂ := Iff.rfl

/-- The open annulus `openAnnulus r₁ r₂` is an open subset of $\mathbb{R} \times \mathbb{R}$. -/
theorem isOpen_openAnnulus (r₁ r₂ : ℝ) : IsOpen (openAnnulus r₁ r₂) := by
  have hcont : Continuous (fun p : ℝ × ℝ ↦ Real.sqrt (p.1 ^ 2 + p.2 ^ 2)) := by fun_prop
  exact (isOpen_lt continuous_const hcont).inter (isOpen_lt hcont continuous_const)

private lemma periodic_add_int_mul {u : ℝ → ℝ} {T : ℝ} (hu : Function.Periodic u T) (θ : ℝ)
    (k : ℤ) : u (θ + k * T) = u θ := by
  simpa only [zsmul_eq_mul] using hu.int_mul k θ

/-- Every continuous $2\pi$-periodic positive radial graph `polarGraph u` is a simple closed curve
in $\mathbb{R} \times \mathbb{R}$. -/
theorem isSimpleClosedCurve_polarGraph {u : ℝ → ℝ} (hu_cont : Continuous u)
    (hu_per : Function.Periodic u (2 * Real.pi)) (hu_pos : ∀ θ, 0 < u θ) :
    IsSimpleClosedCurve (polarGraph u) := by
  let g : ℝ → ℝ × ℝ := fun θ ↦ polarToCart (u θ) θ
  have hg_cont : Continuous g := by unfold g polarToCart; fun_prop
  let f : AddCircle (2 * Real.pi) → polarGraph u :=
    Quotient.lift (fun θ ↦ ⟨g θ, ⟨θ, rfl⟩⟩) fun θ₁ θ₂ hrel ↦ by
      apply Subtype.ext
      rcases AddSubgroup.mem_zmultiples_iff.mp
        ((QuotientAddGroup.leftRel_apply).mp hrel) with ⟨k, hk⟩
      have hθ₂ : θ₂ = θ₁ + k * (2 * Real.pi) := by rw [zsmul_eq_mul] at hk; linarith
      change polarToCart (u θ₁) θ₁ = polarToCart (u θ₂) θ₂
      rw [hθ₂, periodic_add_int_mul hu_per θ₁ k, polarToCart_add_int_mul_two_pi]
  have hf_bij : Function.Bijective f := by
    constructor
    · intro a b hab
      induction a using QuotientAddGroup.induction_on with
      | H θ₁ =>
        induction b using QuotientAddGroup.induction_on with
        | H θ₂ =>
          rcases (polarToCart_eq_iff_of_pos (hu_pos θ₁) (hu_pos θ₂)).mp
            (congrArg Subtype.val hab) with ⟨_, k, hθ⟩
          rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
          exact ⟨-k, by rw [zsmul_eq_mul]; push_cast; linarith⟩
    · rintro ⟨p, θ, rfl⟩
      exact ⟨(θ : AddCircle (2 * Real.pi)), rfl⟩
  have : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  exact ⟨AddCircle.homeomorphCircle'.symm.trans <|
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hf_bij)
      (continuous_quot_lift _ (hg_cont.subtype_mk _))⟩

/-- Every continuous $2\pi$-periodic positive radial graph `polarGraph u` is compact. -/
theorem isCompact_polarGraph {u : ℝ → ℝ} (hu_cont : Continuous u)
    (hu_per : Function.Periodic u (2 * Real.pi)) (hu_pos : ∀ θ, 0 < u θ) :
    IsCompact (polarGraph u) :=
  (isSimpleClosedCurve_polarGraph hu_cont hu_per hu_pos).isCompact

end PolarGraphs

/-! ### Polar graph transform fixed-point theorem -/

section PolarGraphTransform

/-- The set of $2\pi$-periodic $L$-Lipschitz bounded continuous functions
$\mathbb{R} \to \mathbb{R}$ taking values in $[r_1, r_2]$. -/
@[expose] def periodicLipGraphSet (r₁ r₂ L : ℝ) : Set (ℝ →ᵇ ℝ) :=
  {u : ℝ →ᵇ ℝ |
    Function.Periodic (⇑u) (2 * Real.pi) ∧
    (∀ θ : ℝ, u θ ∈ Set.Icc r₁ r₂) ∧
    (∀ θ₁ θ₂ : ℝ, |u θ₁ - u θ₂| ≤ L * |θ₁ - θ₂|)}

lemma periodicLipGraphSet_def (r₁ r₂ L : ℝ) :
    periodicLipGraphSet r₁ r₂ L =
      {u : ℝ →ᵇ ℝ |
        Function.Periodic (⇑u) (2 * Real.pi) ∧
        (∀ θ : ℝ, u θ ∈ Set.Icc r₁ r₂) ∧
        (∀ θ₁ θ₂ : ℝ, |u θ₁ - u θ₂| ≤ L * |θ₁ - θ₂|)} := rfl

@[grind =]
lemma mem_periodicLipGraphSet_iff {r₁ r₂ L : ℝ} {u : ℝ →ᵇ ℝ} :
    u ∈ periodicLipGraphSet r₁ r₂ L ↔
      Function.Periodic (⇑u) (2 * Real.pi) ∧
      (∀ θ : ℝ, u θ ∈ Set.Icc r₁ r₂) ∧
      (∀ θ₁ θ₂ : ℝ, |u θ₁ - u θ₂| ≤ L * |θ₁ - θ₂|) := Iff.rfl

/-- `periodicLipGraphSet r₁ r₂ L` is closed in `ℝ →ᵇ ℝ`. -/
theorem isClosed_periodicLipGraphSet (r₁ r₂ L : ℝ) :
    IsClosed (periodicLipGraphSet r₁ r₂ L) := by
  have heval : ∀ θ : ℝ, Continuous (fun u : ℝ →ᵇ ℝ ↦ u θ) :=
    fun θ ↦ (BoundedContinuousFunction.lipschitz_eval_const θ).continuous
  have h1 : IsClosed {u : ℝ →ᵇ ℝ | Function.Periodic (⇑u) (2 * Real.pi)} := by
    have heq : {u : ℝ →ᵇ ℝ | Function.Periodic (⇑u) (2 * Real.pi)} =
        ⋂ θ : ℝ, {u : ℝ →ᵇ ℝ | u (θ + 2 * Real.pi) = u θ} := by ext u; simp [Function.Periodic]
    exact heq ▸ isClosed_iInter fun θ ↦ isClosed_eq (heval _) (heval _)
  have h2 : IsClosed {u : ℝ →ᵇ ℝ | ∀ θ : ℝ, u θ ∈ Set.Icc r₁ r₂} := by
    have heq : {u : ℝ →ᵇ ℝ | ∀ θ : ℝ, u θ ∈ Set.Icc r₁ r₂} =
        ⋂ θ : ℝ, (fun u : ℝ →ᵇ ℝ ↦ u θ) ⁻¹' Set.Icc r₁ r₂ := by ext u; simp
    exact heq ▸ isClosed_iInter fun θ ↦ isClosed_Icc.preimage (heval θ)
  have h3 : IsClosed {u : ℝ →ᵇ ℝ | ∀ θ₁ θ₂ : ℝ, |u θ₁ - u θ₂| ≤ L * |θ₁ - θ₂|} := by
    have heq : {u : ℝ →ᵇ ℝ | ∀ θ₁ θ₂ : ℝ, |u θ₁ - u θ₂| ≤ L * |θ₁ - θ₂|} =
        ⋂ θ₁ : ℝ, ⋂ θ₂ : ℝ, {u : ℝ →ᵇ ℝ | |u θ₁ - u θ₂| ≤ L * |θ₁ - θ₂|} := by ext u; simp
    exact heq ▸ isClosed_iInter fun θ₁ ↦ isClosed_iInter fun θ₂ ↦
      isClosed_le (((heval θ₁).sub (heval θ₂)).abs) continuous_const
  exact h1.inter (h2.inter h3)

/-- `periodicLipGraphSet r₁ r₂ L` is complete in `ℝ →ᵇ ℝ`. -/
theorem isComplete_periodicLipGraphSet (r₁ r₂ L : ℝ) :
    IsComplete (periodicLipGraphSet r₁ r₂ L) :=
  (isClosed_periodicLipGraphSet r₁ r₂ L).isComplete

private lemma const_mem_periodicLipGraphSet {r₁ r₂ L : ℝ} (hr : r₁ ≤ r₂) (hL : 0 ≤ L) :
    BoundedContinuousFunction.const ℝ r₁ ∈ periodicLipGraphSet r₁ r₂ L := by
  refine ⟨fun _ ↦ rfl, fun _ ↦ ⟨le_rfl, hr⟩, fun θ₁ θ₂ ↦ ?_⟩
  simp only [BoundedContinuousFunction.const_apply, sub_self, abs_zero]
  exact mul_nonneg hL (abs_nonneg _)

private lemma continuous_of_lip_bound {f : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hlip : ∀ x y : ℝ, |f x - f y| ≤ L * |x - y|) : Continuous f := by
  rw [Metric.continuous_iff]
  intro x₀ ε hε
  refine ⟨ε / L, div_pos hε hL, fun x hx ↦ ?_⟩
  rw [Real.dist_eq] at hx ⊢
  calc |f x - f x₀| ≤ L * |x - x₀| := hlip x x₀
    _ < L * (ε / L) := mul_lt_mul_of_pos_left hx hL
    _ = ε := mul_div_cancel₀ ε hL.ne'

private lemma continuous_theta_of_graph {Θ : ℝ × ℝ → ℝ} {r₁ r₂ L_θr : ℝ}
    (hΘ_cont : ∀ r ∈ Set.Icc r₁ r₂, Continuous (fun θ ↦ Θ (r, θ)))
    (hΘ_lip_r : ∀ r₁' ∈ Set.Icc r₁ r₂, ∀ r₂' ∈ Set.Icc r₁ r₂, ∀ θ,
      |Θ (r₁', θ) - Θ (r₂', θ)| ≤ L_θr * |r₁' - r₂'|)
    {u : ℝ → ℝ} (hu_cont : Continuous u) (hu_mem : ∀ θ, u θ ∈ Set.Icc r₁ r₂) :
    Continuous (fun θ ↦ Θ (u θ, θ)) := by
  rw [Metric.continuous_iff]
  intro θ₀ ε hε
  rcases Metric.continuousAt_iff.mp (hΘ_cont (u θ₀) (hu_mem θ₀)).continuousAt (ε / 2)
    (half_pos hε) with ⟨δ₁, hδ₁, h1⟩
  have hMpos : 0 < max L_θr 0 + 1 := by positivity
  rcases Metric.continuousAt_iff.mp hu_cont.continuousAt (ε / (2 * (max L_θr 0 + 1)))
    (by positivity) with ⟨δ₂, hδ₂, h2⟩
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun θ hθ ↦ ?_⟩
  have hA : |Θ (u θ, θ) - Θ (u θ₀, θ)| ≤ L_θr * |u θ - u θ₀| :=
    hΘ_lip_r (u θ) (hu_mem θ) (u θ₀) (hu_mem θ₀) θ
  have hB : |Θ (u θ₀, θ) - Θ (u θ₀, θ₀)| < ε / 2 := by
    simpa only [Real.dist_eq] using h1 (lt_of_lt_of_le hθ (min_le_left _ _))
  have hu_lt : |u θ - u θ₀| < ε / (2 * (max L_θr 0 + 1)) := by
    simpa only [Real.dist_eq] using h2 (lt_of_lt_of_le hθ (min_le_right _ _))
  have hA_lt : |Θ (u θ, θ) - Θ (u θ₀, θ)| < ε / 2 := by
    have hL_le : L_θr ≤ max L_θr 0 + 1 := by linarith [le_max_left L_θr 0]
    have hmul1 := mul_le_mul_of_nonneg_right hL_le (abs_nonneg (u θ - u θ₀))
    have hmul2 := mul_lt_mul_of_pos_left hu_lt hMpos
    have hcancel : (max L_θr 0 + 1) * (ε / (2 * (max L_θr 0 + 1))) = ε / 2 := by
      field_simp [hMpos.ne']
    linarith
  have htri : |Θ (u θ, θ) - Θ (u θ₀, θ₀)| ≤
      |Θ (u θ, θ) - Θ (u θ₀, θ)| + |Θ (u θ₀, θ) - Θ (u θ₀, θ₀)| := by
    simpa only [sub_add_sub_cancel] using
      abs_add_le (Θ (u θ, θ) - Θ (u θ₀, θ)) (Θ (u θ₀, θ) - Θ (u θ₀, θ₀))
  rw [Real.dist_eq]
  linarith

private lemma graph_angle_mono_bound {Θ : ℝ × ℝ → ℝ} {r₁ r₂ m_θ L_θr L : ℝ}
    (hΘ_mono : ∀ r ∈ Set.Icc r₁ r₂, ∀ θ₁ θ₂, θ₁ ≤ θ₂ →
      m_θ * (θ₂ - θ₁) ≤ Θ (r, θ₂) - Θ (r, θ₁))
    (hΘ_lip_r : ∀ r₁' ∈ Set.Icc r₁ r₂, ∀ r₂' ∈ Set.Icc r₁ r₂, ∀ θ,
      |Θ (r₁', θ) - Θ (r₂', θ)| ≤ L_θr * |r₁' - r₂'|)
    (hL_θr : 0 ≤ L_θr)
    {u : ℝ → ℝ} (hu_mem : ∀ θ, u θ ∈ Set.Icc r₁ r₂)
    (hu_lip : ∀ θ₁ θ₂, |u θ₁ - u θ₂| ≤ L * |θ₁ - θ₂|)
    {θ₁ θ₂ : ℝ} (hθ : θ₁ ≤ θ₂) :
    (m_θ - L_θr * L) * (θ₂ - θ₁) ≤ Θ (u θ₂, θ₂) - Θ (u θ₁, θ₁) := by
  have h1 := hΘ_mono (u θ₂) (hu_mem θ₂) θ₁ θ₂ hθ
  have h2 := hΘ_lip_r (u θ₂) (hu_mem θ₂) (u θ₁) (hu_mem θ₁) θ₁
  have h3 : |u θ₂ - u θ₁| ≤ L * (θ₂ - θ₁) := by
    simpa only [abs_of_nonneg (sub_nonneg.mpr hθ)] using hu_lip θ₂ θ₁
  have h4 : -(L_θr * (L * (θ₂ - θ₁))) ≤ Θ (u θ₂, θ₁) - Θ (u θ₁, θ₁) :=
    (abs_le.mp (h2.trans (mul_le_mul_of_nonneg_left h3 hL_θr))).1
  linarith

private lemma graph_angle_equiv {Θ : ℝ × ℝ → ℝ} {r₁ r₂ m_θ L_θr L : ℝ}
    (hΘ_per : ∀ r ∈ Set.Icc r₁ r₂, ∀ θ, Θ (r, θ + 2 * Real.pi) = Θ (r, θ) + 2 * Real.pi)
    (hΘ_mono : ∀ r ∈ Set.Icc r₁ r₂, ∀ θ₁ θ₂, θ₁ ≤ θ₂ →
      m_θ * (θ₂ - θ₁) ≤ Θ (r, θ₂) - Θ (r, θ₁))
    (hΘ_cont : ∀ r ∈ Set.Icc r₁ r₂, Continuous (fun θ ↦ Θ (r, θ)))
    (hΘ_lip_r : ∀ r₁' ∈ Set.Icc r₁ r₂, ∀ r₂' ∈ Set.Icc r₁ r₂, ∀ θ,
      |Θ (r₁', θ) - Θ (r₂', θ)| ≤ L_θr * |r₁' - r₂'|)
    (hL_θr : 0 ≤ L_θr) (h_cone_pos : 0 < m_θ - L_θr * L)
    {u : ℝ → ℝ} (hu_cont : Continuous u) (hu_per : Function.Periodic u (2 * Real.pi))
    (hu_mem : ∀ θ, u θ ∈ Set.Icc r₁ r₂)
    (hu_lip : ∀ θ₁ θ₂, |u θ₁ - u θ₂| ≤ L * |θ₁ - θ₂|) :
    let g : ℝ → ℝ := fun θ ↦ Θ (u θ, θ)
    ∃ e : ℝ ≃ₜ ℝ,
      (∀ θ, e θ = g θ) ∧
      (∀ θ, e (θ + 2 * Real.pi) = e θ + 2 * Real.pi) ∧
      (∀ φ, e.symm (φ + 2 * Real.pi) = e.symm φ + 2 * Real.pi) ∧
      (∀ φ₁ φ₂, |e.symm φ₁ - e.symm φ₂| ≤ (m_θ - L_θr * L)⁻¹ * |φ₁ - φ₂|) := by
  intro g
  have hg_cont : Continuous g := continuous_theta_of_graph hΘ_cont hΘ_lip_r hu_cont hu_mem
  have hg_mono : ∀ θ₁ θ₂, θ₁ ≤ θ₂ → (m_θ - L_θr * L) * (θ₂ - θ₁) ≤ g θ₂ - g θ₁ :=
    fun θ₁ θ₂ hθ ↦ graph_angle_mono_bound hΘ_mono hΘ_lip_r hL_θr hu_mem hu_lip hθ
  have hg_strict : StrictMono g := fun θ₁ θ₂ hθ ↦ by
    linarith [hg_mono θ₁ θ₂ hθ.le, mul_pos h_cone_pos (sub_pos.mpr hθ)]
  have hg_surj : Function.Surjective g := by
    intro y
    let c : ℝ := m_θ - L_θr * L
    have hc : 0 < c := h_cone_pos
    let M : ℝ := |y - g 0| / c + 1
    have hM : 0 ≤ M := by dsimp [M]; positivity
    have hcM : c * M = |y - g 0| + c := by dsimp [M]; field_simp [hc.ne']
    have hlo : g (-M) ≤ y := by
      have h1 := hg_mono (-M) 0 (by linarith)
      have h3 : g 0 - y ≤ |y - g 0| := by rw [abs_sub_comm]; exact le_abs_self _
      linarith
    have hhi : y ≤ g M := by
      have h1 := hg_mono 0 M hM
      linarith [le_abs_self (y - g 0)]
    exact intermediate_value_univ (-M) M hg_cont ⟨hlo, hhi⟩
  let eOrd : ℝ ≃o ℝ := StrictMono.orderIsoOfSurjective g hg_strict hg_surj
  let e : ℝ ≃ₜ ℝ := eOrd.toHomeomorph
  have he_apply : ∀ θ, e θ = g θ := fun _ ↦ rfl
  have he_per : ∀ θ, e (θ + 2 * Real.pi) = e θ + 2 * Real.pi := fun θ ↦ by
    change Θ (u (θ + 2 * Real.pi), θ + 2 * Real.pi) = Θ (u θ, θ) + 2 * Real.pi
    rw [hu_per θ, hΘ_per (u θ) (hu_mem θ) θ]
  refine ⟨e, he_apply, he_per, fun φ ↦ e.injective (by rw [e.apply_symm_apply, he_per,
      e.apply_symm_apply]), fun φ₁ φ₂ ↦ ?_⟩
  have hpair : ∀ a b : ℝ, a ≤ b → (m_θ - L_θr * L) * (e.symm b - e.symm a) ≤ b - a :=
    fun a b hab ↦ by
      have hsymm_le : e.symm a ≤ e.symm b := eOrd.symm.monotone hab
      simpa only [← he_apply, e.apply_symm_apply] using hg_mono (e.symm a) (e.symm b) hsymm_le
  rcases le_total φ₁ φ₂ with hle | hle
  · have hsymm_le : e.symm φ₁ ≤ e.symm φ₂ := eOrd.symm.monotone hle
    rw [abs_sub_comm (e.symm φ₁), abs_of_nonneg (sub_nonneg.mpr hsymm_le),
      abs_sub_comm φ₁, abs_of_nonneg (sub_nonneg.mpr hle), ← div_eq_inv_mul,
      le_div_iff₀ h_cone_pos]
    linarith [hpair φ₁ φ₂ hle]
  · have hsymm_le : e.symm φ₂ ≤ e.symm φ₁ := eOrd.symm.monotone hle
    rw [abs_of_nonneg (sub_nonneg.mpr hsymm_le), abs_of_nonneg (sub_nonneg.mpr hle),
      ← div_eq_inv_mul, le_div_iff₀ h_cone_pos]
    linarith [hpair φ₂ φ₁ hle]

/-- **Polar graph transform fixed-point theorem**: given radial and angular maps
$(R, \Theta)$ on the closed cylinder $[r_1, r_2] \times \mathbb{R}$ commuting with
$\theta \mapsto \theta + 2\pi$ and satisfying radial trapping, Lipschitz bounds, angular
monotonicity, cone invariance, and contraction of the graph transform, there exists a
$2\pi$-periodic $L$-Lipschitz radial graph $u : \mathbb{R} \to [r_1, r_2]$ such that
$u(\Theta(u(\theta), \theta)) = R(u(\theta), \theta)$ for every $\theta \in \mathbb{R}$ and
$\theta \mapsto \Theta(u(\theta), \theta)$ is a strictly increasing homeomorphism of
$\mathbb{R}$ commuting with $+ 2\pi$. -/
theorem exists_invariant_polarGraph_of_graphTransform
    {R Θ : ℝ × ℝ → ℝ} {r₁ r₂ κ_r L_rθ m_θ L_θr L : ℝ}
    (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂)
    (hκ_r : 0 ≤ κ_r) (hL_rθ : 0 ≤ L_rθ) (hL_θr : 0 ≤ L_θr) (hL : 0 < L)
    (hR_per : ∀ r ∈ Set.Icc r₁ r₂, ∀ θ, R (r, θ + 2 * Real.pi) = R (r, θ))
    (hΘ_per : ∀ r ∈ Set.Icc r₁ r₂, ∀ θ, Θ (r, θ + 2 * Real.pi) = Θ (r, θ) + 2 * Real.pi)
    (hR_maps : ∀ r ∈ Set.Icc r₁ r₂, ∀ θ, R (r, θ) ∈ Set.Icc r₁ r₂)
    (hR_lip : ∀ r₁' ∈ Set.Icc r₁ r₂, ∀ r₂' ∈ Set.Icc r₁ r₂, ∀ θ₁ θ₂,
      |R (r₁', θ₁) - R (r₂', θ₂)| ≤ κ_r * |r₁' - r₂'| + L_rθ * |θ₁ - θ₂|)
    (hΘ_mono : ∀ r ∈ Set.Icc r₁ r₂, ∀ θ₁ θ₂, θ₁ ≤ θ₂ →
      m_θ * (θ₂ - θ₁) ≤ Θ (r, θ₂) - Θ (r, θ₁))
    (hΘ_cont : ∀ r ∈ Set.Icc r₁ r₂, Continuous (fun θ ↦ Θ (r, θ)))
    (hΘ_lip_r : ∀ r₁' ∈ Set.Icc r₁ r₂, ∀ r₂' ∈ Set.Icc r₁ r₂, ∀ θ,
      |Θ (r₁', θ) - Θ (r₂', θ)| ≤ L_θr * |r₁' - r₂'|)
    (h_cone_pos : 0 < m_θ - L_θr * L)
    (h_cone_inv : (κ_r * L + L_rθ) / (m_θ - L_θr * L) ≤ L)
    (h_contr : κ_r + (κ_r * L + L_rθ) * L_θr / (m_θ - L_θr * L) < 1) :
    ∃ u : ℝ → ℝ,
      Function.Periodic u (2 * Real.pi) ∧
      (∀ θ, u θ ∈ Set.Icc r₁ r₂) ∧
      (∀ θ₁ θ₂, |u θ₁ - u θ₂| ≤ L * |θ₁ - θ₂|) ∧
      (∀ θ, u (Θ (u θ, θ)) = R (u θ, θ)) ∧
      (∃ e : ℝ ≃ₜ ℝ, (∀ θ, e θ = Θ (u θ, θ)) ∧
        (∀ θ, e (θ + 2 * Real.pi) = e θ + 2 * Real.pi)) := by
  have : CompleteSpace (periodicLipGraphSet r₁ r₂ L) :=
    (isComplete_periodicLipGraphSet r₁ r₂ L).completeSpace_coe
  have : Nonempty (periodicLipGraphSet r₁ r₂ L) := ⟨⟨BoundedContinuousFunction.const ℝ r₁,
    const_mem_periodicLipGraphSet hr₁₂.le hL.le⟩⟩
  let eOf : periodicLipGraphSet r₁ r₂ L → ℝ ≃ₜ ℝ := fun u ↦
    Classical.choose (graph_angle_equiv hΘ_per hΘ_mono hΘ_cont hΘ_lip_r hL_θr h_cone_pos
      u.1.continuous u.2.1 u.2.2.1 u.2.2.2)
  have heOf_spec : ∀ u : periodicLipGraphSet r₁ r₂ L,
      (∀ θ, eOf u θ = Θ (u.1 θ, θ)) ∧
      (∀ θ, eOf u (θ + 2 * Real.pi) = eOf u θ + 2 * Real.pi) ∧
      (∀ φ, (eOf u).symm (φ + 2 * Real.pi) = (eOf u).symm φ + 2 * Real.pi) ∧
      (∀ φ₁ φ₂, |(eOf u).symm φ₁ - (eOf u).symm φ₂| ≤ (m_θ - L_θr * L)⁻¹ * |φ₁ - φ₂|) :=
    fun u ↦ Classical.choose_spec
      (graph_angle_equiv hΘ_per hΘ_mono hΘ_cont hΘ_lip_r hL_θr h_cone_pos
        u.1.continuous u.2.1 u.2.2.1 u.2.2.2)
  have hT_lip : ∀ u : periodicLipGraphSet r₁ r₂ L, ∀ φ₁ φ₂ : ℝ,
      |R (u.1 ((eOf u).symm φ₁), (eOf u).symm φ₁) -
        R (u.1 ((eOf u).symm φ₂), (eOf u).symm φ₂)| ≤ L * |φ₁ - φ₂| := by
    intro u φ₁ φ₂
    let θ₁ := (eOf u).symm φ₁
    let θ₂ := (eOf u).symm φ₂
    have h4 : |R (u.1 θ₁, θ₁) - R (u.1 θ₂, θ₂)| ≤ (κ_r * L + L_rθ) * |θ₁ - θ₂| := by
      linarith [hR_lip (u.1 θ₁) (u.2.2.1 θ₁) (u.1 θ₂) (u.2.2.1 θ₂) θ₁ θ₂,
        mul_le_mul_of_nonneg_left (u.2.2.2 θ₁ θ₂) hκ_r]
    have h5 : (κ_r * L + L_rθ) * |θ₁ - θ₂| ≤
        ((κ_r * L + L_rθ) / (m_θ - L_θr * L)) * |φ₁ - φ₂| := by
      calc (κ_r * L + L_rθ) * |θ₁ - θ₂|
          ≤ (κ_r * L + L_rθ) * ((m_θ - L_θr * L)⁻¹ * |φ₁ - φ₂|) :=
            mul_le_mul_of_nonneg_left ((heOf_spec u).2.2.2 φ₁ φ₂) (by positivity)
        _ = ((κ_r * L + L_rθ) / (m_θ - L_θr * L)) * |φ₁ - φ₂| := by rw [div_eq_mul_inv, mul_assoc]
    exact h4.trans (h5.trans (mul_le_mul_of_nonneg_right h_cone_inv (abs_nonneg _)))
  let T : periodicLipGraphSet r₁ r₂ L → periodicLipGraphSet r₁ r₂ L := fun u ↦
    ⟨BoundedContinuousFunction.ofNormedAddCommGroup
      (fun φ ↦ R (u.1 ((eOf u).symm φ), (eOf u).symm φ))
      (continuous_of_lip_bound hL (hT_lip u)) r₂
      (fun φ ↦ by
        have hmem := hR_maps (u.1 ((eOf u).symm φ)) (u.2.2.1 _) ((eOf u).symm φ)
        rw [Real.norm_eq_abs, abs_of_nonneg (hr₁.le.trans hmem.1)]
        exact hmem.2),
      ⟨fun φ ↦ by
        change R (u.1 ((eOf u).symm (φ + 2 * Real.pi)), (eOf u).symm (φ + 2 * Real.pi)) =
          R (u.1 ((eOf u).symm φ), (eOf u).symm φ)
        rw [(heOf_spec u).2.2.1 φ, u.2.1 _, hR_per (u.1 _) (u.2.2.1 _) _],
       fun φ ↦ hR_maps (u.1 _) (u.2.2.1 _) _,
       fun φ₁ φ₂ ↦ hT_lip u φ₁ φ₂⟩⟩
  let q : ℝ := κ_r + (κ_r * L + L_rθ) * L_θr / (m_θ - L_θr * L)
  have hT_contr : ContractingWith ⟨q, by dsimp [q]; positivity⟩ T := by
    refine ⟨Subtype.mk_lt_mk.mpr h_contr, lipschitzWith_iff_dist_le_mul.mpr fun u v ↦ ?_⟩
    change dist (T u).1 (T v).1 ≤ q * dist u.1 v.1
    rw [dist_eq_norm, dist_eq_norm, BoundedContinuousFunction.norm_le (by dsimp [q]; positivity)]
    intro φ
    rw [sub_apply]
    change |R (u.1 ((eOf u).symm φ), (eOf u).symm φ) -
      R (v.1 ((eOf v).symm φ), (eOf v).symm φ)| ≤ q * ‖u.1 - v.1‖
    let θ₁ := (eOf u).symm φ
    let θ₂ := (eOf v).symm φ
    have heq₁ : Θ (u.1 θ₁, θ₁) = φ := by rw [← (heOf_spec u).1 θ₁]; exact (eOf u).apply_symm_apply φ
    have heq₂ : Θ (v.1 θ₂, θ₂) = φ := by rw [← (heOf_spec v).1 θ₂]; exact (eOf v).apply_symm_apply φ
    have hnorm_θ₂ : |u.1 θ₂ - v.1 θ₂| ≤ ‖u.1 - v.1‖ := by
      simpa only [Real.norm_eq_abs, sub_apply] using (u.1 - v.1).norm_coe_le_norm θ₂
    have hΘ_diff : |Θ (u.1 θ₁, θ₁) - Θ (u.1 θ₂, θ₂)| ≤ L_θr * ‖u.1 - v.1‖ := by
      have hsub : Θ (u.1 θ₁, θ₁) - Θ (u.1 θ₂, θ₂) = Θ (v.1 θ₂, θ₂) - Θ (u.1 θ₂, θ₂) := by
        rw [heq₁, heq₂]
      rw [hsub]
      exact (hΘ_lip_r (v.1 θ₂) (v.2.2.1 θ₂) (u.1 θ₂) (u.2.2.1 θ₂) θ₂).trans
        (mul_le_mul_of_nonneg_left (abs_sub_comm (v.1 θ₂) _ ▸ hnorm_θ₂) hL_θr)
    have hθ_bound : |θ₁ - θ₂| ≤ (L_θr / (m_θ - L_θr * L)) * ‖u.1 - v.1‖ := by
      have h1 : (m_θ - L_θr * L) * |θ₁ - θ₂| ≤ |Θ (u.1 θ₁, θ₁) - Θ (u.1 θ₂, θ₂)| := by
        rcases le_total θ₁ θ₂ with hle | hle
        · rw [abs_sub_comm θ₁, abs_of_nonneg (sub_nonneg.mpr hle), abs_sub_comm]
          exact (graph_angle_mono_bound hΘ_mono hΘ_lip_r hL_θr u.2.2.1 u.2.2.2 hle).trans
            (le_abs_self _)
        · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
          exact (graph_angle_mono_bound hΘ_mono hΘ_lip_r hL_θr u.2.2.1 u.2.2.2 hle).trans
            (le_abs_self _)
      rw [div_mul_eq_mul_div, le_div_iff₀ h_cone_pos]
      linarith [h1.trans hΘ_diff]
    have hu_diff : |u.1 θ₁ - v.1 θ₂| ≤ L * |θ₁ - θ₂| + ‖u.1 - v.1‖ := by
      have htri : |u.1 θ₁ - v.1 θ₂| ≤ |u.1 θ₁ - u.1 θ₂| + |u.1 θ₂ - v.1 θ₂| := by
        simpa only [sub_add_sub_cancel] using abs_add_le (u.1 θ₁ - u.1 θ₂) (u.1 θ₂ - v.1 θ₂)
      linarith [u.2.2.2 θ₁ θ₂]
    have hstep2 : (κ_r * L + L_rθ) * |θ₁ - θ₂| ≤
        ((κ_r * L + L_rθ) * L_θr / (m_θ - L_θr * L)) * ‖u.1 - v.1‖ := by
      calc (κ_r * L + L_rθ) * |θ₁ - θ₂|
          ≤ (κ_r * L + L_rθ) * ((L_θr / (m_θ - L_θr * L)) * ‖u.1 - v.1‖) :=
            mul_le_mul_of_nonneg_left hθ_bound (by positivity)
        _ = ((κ_r * L + L_rθ) * L_θr / (m_θ - L_θr * L)) * ‖u.1 - v.1‖ := by ring
    dsimp [q]
    linarith [hR_lip (u.1 θ₁) (u.2.2.1 θ₁) (v.1 θ₂) (v.2.2.1 θ₂) θ₁ θ₂,
      mul_le_mul_of_nonneg_left hu_diff hκ_r]
  let uStar : periodicLipGraphSet r₁ r₂ L := hT_contr.fixedPoint T
  refine ⟨⇑uStar.1, uStar.2.1, uStar.2.2.1, uStar.2.2.2, fun θ ↦ ?_,
    ⟨eOf uStar, (heOf_spec uStar).1, (heOf_spec uStar).2.1⟩⟩
  have hval : (T uStar).1 (eOf uStar θ) = uStar.1 (eOf uStar θ) := by
    rw [hT_contr.fixedPoint_isFixedPt]
  have h1 : (T uStar).1 (eOf uStar θ) = R (uStar.1 θ, θ) := by
    change R (uStar.1 ((eOf uStar).symm (eOf uStar θ)), (eOf uStar).symm (eOf uStar θ)) =
      R (uStar.1 θ, θ)
    rw [(eOf uStar).symm_apply_apply]
  rw [← (heOf_spec uStar).1 θ, ← hval, h1]

/-! ### Geometric annular attraction for polar maps -/

private lemma polarToCart_dist_le_same_angle (r₁ r₂ θ : ℝ) :
    dist (polarToCart r₁ θ) (polarToCart r₂ θ) ≤ |r₁ - r₂| := by
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, polarToCart_fst, polarToCart_fst,
    polarToCart_snd, polarToCart_snd]
  have hfst : |r₁ * Real.cos θ - r₂ * Real.cos θ| ≤ |r₁ - r₂| := by
    rw [← sub_mul, abs_mul]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (Real.abs_cos_le_one θ) (abs_nonneg _)
  have hsnd : |r₁ * Real.sin θ - r₂ * Real.sin θ| ≤ |r₁ - r₂| := by
    rw [← sub_mul, abs_mul]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (Real.abs_sin_le_one θ) (abs_nonneg _)
  exact max_le hfst hsnd

/-- **Polar graph transform with explicit attracting open annulus**: under the hypotheses of
`exists_invariant_polarGraph_of_graphTransform` together with strict radial trapping
$R(r, \theta) \in (r_1, r_2)$ and radial-graph contraction $\kappa_r + L L_{\theta r} < 1$, any
planar map $F : \mathbb{R} \times \mathbb{R} \to \mathbb{R} \times \mathbb{R}$ represented by
$(R, \Theta)$ on the closed annulus $[r_1, r_2]$ admits a $2\pi$-periodic $L$-Lipschitz invariant
polar curve $\Gamma = \mathrm{polarGraph}(u) \subseteq \mathrm{openAnnulus}(r_1, r_2)$ such that
$\mathrm{openAnnulus}(r_1, r_2)$ is forward-invariant under $F$ and every orbit in
$\mathrm{openAnnulus}(r_1, r_2)$ converges to $\Gamma$ in distance. -/
theorem exists_polarGraph_attracting_openAnnulus
    {F : ℝ × ℝ → ℝ × ℝ} {R Θ : ℝ × ℝ → ℝ} {r₁ r₂ κ_r L_rθ m_θ L_θr L : ℝ}
    (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂)
    (hκ_r : 0 ≤ κ_r) (hL_rθ : 0 ≤ L_rθ) (hL_θr : 0 ≤ L_θr) (hL : 0 < L)
    (hR_per : ∀ r ∈ Set.Icc r₁ r₂, ∀ θ, R (r, θ + 2 * Real.pi) = R (r, θ))
    (hΘ_per : ∀ r ∈ Set.Icc r₁ r₂, ∀ θ, Θ (r, θ + 2 * Real.pi) = Θ (r, θ) + 2 * Real.pi)
    (hR_strict : ∀ r ∈ Set.Icc r₁ r₂, ∀ θ, R (r, θ) ∈ Set.Ioo r₁ r₂)
    (hR_lip : ∀ r₁' ∈ Set.Icc r₁ r₂, ∀ r₂' ∈ Set.Icc r₁ r₂, ∀ θ₁ θ₂,
      |R (r₁', θ₁) - R (r₂', θ₂)| ≤ κ_r * |r₁' - r₂'| + L_rθ * |θ₁ - θ₂|)
    (hΘ_mono : ∀ r ∈ Set.Icc r₁ r₂, ∀ θ₁ θ₂, θ₁ ≤ θ₂ →
      m_θ * (θ₂ - θ₁) ≤ Θ (r, θ₂) - Θ (r, θ₁))
    (hΘ_cont : ∀ r ∈ Set.Icc r₁ r₂, Continuous (fun θ ↦ Θ (r, θ)))
    (hΘ_lip_r : ∀ r₁' ∈ Set.Icc r₁ r₂, ∀ r₂' ∈ Set.Icc r₁ r₂, ∀ θ,
      |Θ (r₁', θ) - Θ (r₂', θ)| ≤ L_θr * |r₁' - r₂'|)
    (h_cone_pos : 0 < m_θ - L_θr * L)
    (h_cone_inv : (κ_r * L + L_rθ) / (m_θ - L_θr * L) ≤ L)
    (h_contr : κ_r + (κ_r * L + L_rθ) * L_θr / (m_θ - L_θr * L) < 1)
    (h_attr : κ_r + L * L_θr < 1)
    (hF_polar : ∀ r ∈ Set.Icc r₁ r₂, ∀ θ,
      F (polarToCart r θ) = polarToCart (R (r, θ)) (Θ (r, θ))) :
    ∃ u : ℝ → ℝ,
      Function.Periodic u (2 * Real.pi) ∧
      (∀ θ, u θ ∈ Set.Ioo r₁ r₂) ∧
      (∀ θ₁ θ₂, |u θ₁ - u θ₂| ≤ L * |θ₁ - θ₂|) ∧
      IsSimpleClosedCurve (polarGraph u) ∧
      F '' polarGraph u = polarGraph u ∧
      polarGraph u ⊆ openAnnulus r₁ r₂ ∧
      Set.MapsTo F (openAnnulus r₁ r₂) (openAnnulus r₁ r₂) ∧
      (∀ x ∈ openAnnulus r₁ r₂,
        Tendsto (fun n ↦ Metric.infDist (F^[n] x) (polarGraph u)) atTop (𝓝 0)) := by
  have hR_maps : ∀ r ∈ Set.Icc r₁ r₂, ∀ θ, R (r, θ) ∈ Set.Icc r₁ r₂ :=
    fun r hr θ ↦ Set.Ioo_subset_Icc_self (hR_strict r hr θ)
  rcases exists_invariant_polarGraph_of_graphTransform hr₁ hr₁₂ hκ_r hL_rθ hL_θr hL
    hR_per hΘ_per hR_maps hR_lip hΘ_mono hΘ_cont hΘ_lip_r h_cone_pos h_cone_inv h_contr with
    ⟨u, hu_per, hu_Icc, hu_lip, hu_inv, e, he_eq, _⟩
  have hu_Ioo : ∀ θ, u θ ∈ Set.Ioo r₁ r₂ := fun φ ↦ by
    let θ := e.symm φ
    have hθφ : Θ (u θ, θ) = φ := by rw [← he_eq θ]; exact e.apply_symm_apply φ
    have hinv := hu_inv θ
    rw [hθφ] at hinv
    exact hinv ▸ hR_strict (u θ) (hu_Icc θ) θ
  have hu_pos : ∀ θ, 0 < u θ := fun θ ↦ hr₁.trans (hu_Ioo θ).1
  have hFΓ : F '' polarGraph u = polarGraph u := by
    ext p
    constructor
    · rintro ⟨q, ⟨θ, rfl⟩, rfl⟩
      rw [hF_polar (u θ) (hu_Icc θ) θ, ← hu_inv θ]
      exact ⟨Θ (u θ, θ), rfl⟩
    · rintro ⟨φ, rfl⟩
      let θ := e.symm φ
      have hθφ : Θ (u θ, θ) = φ := by rw [← he_eq θ]; exact e.apply_symm_apply φ
      exact ⟨polarToCart (u θ) θ, ⟨θ, rfl⟩, by
        rw [hF_polar (u θ) (hu_Icc θ) θ, ← hu_inv θ, hθφ]⟩
  have hΓ_sub : polarGraph u ⊆ openAnnulus r₁ r₂ := fun p ⟨θ, hθ⟩ ↦ by
    rw [← hθ, mem_openAnnulus_iff, sqrt_polarToCart_sq, abs_of_pos (hu_pos θ)]
    exact hu_Ioo θ
  have hF_ann : Set.MapsTo F (openAnnulus r₁ r₂) (openAnnulus r₁ r₂) := fun p hp ↦ by
    rcases polarToCart_exists p with ⟨θ, hp_eq⟩
    have hr_Icc : Real.sqrt (p.1 ^ 2 + p.2 ^ 2) ∈ Set.Icc r₁ r₂ := Set.Ioo_subset_Icc_self hp
    rw [hp_eq, hF_polar _ hr_Icc θ, mem_openAnnulus_iff, sqrt_polarToCart_sq]
    have hR_Ioo := hR_strict _ hr_Icc θ
    rwa [abs_of_pos (hr₁.trans hR_Ioo.1)]
  let ρ : ℝ := κ_r + L * L_θr
  have hρ_nonneg : 0 ≤ ρ := by dsimp [ρ]; positivity
  have h_one_step : ∀ r ∈ Set.Icc r₁ r₂, ∀ θ : ℝ,
      |R (r, θ) - u (Θ (r, θ))| ≤ ρ * |r - u θ| := fun r hr θ ↦ by
    have h1 : |R (r, θ) - R (u θ, θ)| ≤ κ_r * |r - u θ| := by
      simpa only [sub_self, abs_zero, mul_zero, add_zero] using
        hR_lip r hr (u θ) (hu_Icc θ) θ θ
    have h3 : |u (Θ (r, θ)) - u (Θ (u θ, θ))| ≤ L * (L_θr * |r - u θ|) :=
      (hu_lip _ _).trans (mul_le_mul_of_nonneg_left (hΘ_lip_r r hr (u θ) (hu_Icc θ) θ) hL.le)
    have htri : |R (r, θ) - u (Θ (r, θ))| ≤
        |R (r, θ) - R (u θ, θ)| + |u (Θ (r, θ)) - u (Θ (u θ, θ))| := by
      rw [hu_inv θ, abs_sub_comm (u (Θ (r, θ)))]
      simpa only [sub_add_sub_cancel] using
        abs_add_le (R (r, θ) - R (u θ, θ)) (R (u θ, θ) - u (Θ (r, θ)))
    dsimp [ρ]
    linarith
  refine ⟨u, hu_per, hu_Ioo, hu_lip,
    isSimpleClosedCurve_polarGraph (continuous_of_lip_bound hL hu_lip) hu_per hu_pos,
    hFΓ, hΓ_sub, hF_ann, fun x hx ↦ ?_⟩
  rcases polarToCart_exists x with ⟨θ₀, hx_eq⟩
  let r₀ : ℝ := Real.sqrt (x.1 ^ 2 + x.2 ^ 2)
  have hr₀ : r₀ ∈ Set.Icc r₁ r₂ := Set.Ioo_subset_Icc_self hx
  let step : ℝ × ℝ → ℝ × ℝ := fun p ↦ (R p, Θ p)
  let seq : ℕ → ℝ × ℝ := fun n ↦ step^[n] (r₀, θ₀)
  have hseq_succ : ∀ k : ℕ, seq (k + 1) = (R (seq k), Θ (seq k)) := fun k ↦ by
    simpa only [seq, step] using Function.iterate_succ_apply' step k (r₀, θ₀)
  have hseq_mem : ∀ n : ℕ, (seq n).1 ∈ Set.Icc r₁ r₂ := fun n ↦ by
    induction n with
    | zero => exact hr₀
    | succ k ih => rw [hseq_succ k]; exact hR_maps (seq k).1 ih (seq k).2
  have hseq_F : ∀ n : ℕ, F^[n] x = polarToCart (seq n).1 (seq n).2 := fun n ↦ by
    induction n with
    | zero => exact hx_eq
    | succ k ih => rw [Function.iterate_succ_apply', ih, hF_polar _ (hseq_mem k) _, hseq_succ k]
  have hseq_gap : ∀ n : ℕ, |(seq n).1 - u (seq n).2| ≤ ρ ^ n * |r₀ - u θ₀| := fun n ↦ by
    induction n with
    | zero => simp [seq]
    | succ k ih =>
      rw [hseq_succ k]
      calc |R (seq k) - u (Θ (seq k))|
          ≤ ρ * |(seq k).1 - u (seq k).2| := h_one_step (seq k).1 (hseq_mem k) (seq k).2
        _ ≤ ρ * (ρ ^ k * |r₀ - u θ₀|) := mul_le_mul_of_nonneg_left ih hρ_nonneg
        _ = ρ ^ (k + 1) * |r₀ - u θ₀| := by rw [pow_succ', mul_assoc]
  have hbound : ∀ n : ℕ, Metric.infDist (F^[n] x) (polarGraph u) ≤ ρ ^ n * |r₀ - u θ₀| :=
    fun n ↦ by
      rw [hseq_F n]
      have hmem : polarToCart (u (seq n).2) (seq n).2 ∈ polarGraph u := ⟨(seq n).2, rfl⟩
      exact (Metric.infDist_le_dist_of_mem hmem).trans
        ((polarToCart_dist_le_same_angle _ _ _).trans (hseq_gap n))
  have hgeom : Tendsto (fun n ↦ ρ ^ n * |r₀ - u θ₀|) atTop (𝓝 (0 * |r₀ - u θ₀|)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hρ_nonneg h_attr).mul_const _
  rw [zero_mul] at hgeom
  exact squeeze_zero (fun _ ↦ Metric.infDist_nonneg) hbound hgeom

/-- **Attracting invariant closed curve theorem for polar maps**: under the hypotheses of
`exists_polarGraph_attracting_openAnnulus`, there exists a $2\pi$-periodic $L$-Lipschitz
function $u : \mathbb{R} \to (r_1, r_2)$ such that `polarGraph u` is an attracting invariant
closed curve for $F$. -/
theorem exists_isAttractingInvariantClosedCurve_of_polarMap
    {F : ℝ × ℝ → ℝ × ℝ} {R Θ : ℝ × ℝ → ℝ} {r₁ r₂ κ_r L_rθ m_θ L_θr L : ℝ}
    (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂)
    (hκ_r : 0 ≤ κ_r) (hL_rθ : 0 ≤ L_rθ) (hL_θr : 0 ≤ L_θr) (hL : 0 < L)
    (hR_per : ∀ r ∈ Set.Icc r₁ r₂, ∀ θ, R (r, θ + 2 * Real.pi) = R (r, θ))
    (hΘ_per : ∀ r ∈ Set.Icc r₁ r₂, ∀ θ, Θ (r, θ + 2 * Real.pi) = Θ (r, θ) + 2 * Real.pi)
    (hR_strict : ∀ r ∈ Set.Icc r₁ r₂, ∀ θ, R (r, θ) ∈ Set.Ioo r₁ r₂)
    (hR_lip : ∀ r₁' ∈ Set.Icc r₁ r₂, ∀ r₂' ∈ Set.Icc r₁ r₂, ∀ θ₁ θ₂,
      |R (r₁', θ₁) - R (r₂', θ₂)| ≤ κ_r * |r₁' - r₂'| + L_rθ * |θ₁ - θ₂|)
    (hΘ_mono : ∀ r ∈ Set.Icc r₁ r₂, ∀ θ₁ θ₂, θ₁ ≤ θ₂ →
      m_θ * (θ₂ - θ₁) ≤ Θ (r, θ₂) - Θ (r, θ₁))
    (hΘ_cont : ∀ r ∈ Set.Icc r₁ r₂, Continuous (fun θ ↦ Θ (r, θ)))
    (hΘ_lip_r : ∀ r₁' ∈ Set.Icc r₁ r₂, ∀ r₂' ∈ Set.Icc r₁ r₂, ∀ θ,
      |Θ (r₁', θ) - Θ (r₂', θ)| ≤ L_θr * |r₁' - r₂'|)
    (h_cone_pos : 0 < m_θ - L_θr * L)
    (h_cone_inv : (κ_r * L + L_rθ) / (m_θ - L_θr * L) ≤ L)
    (h_contr : κ_r + (κ_r * L + L_rθ) * L_θr / (m_θ - L_θr * L) < 1)
    (h_attr : κ_r + L * L_θr < 1)
    (hF_polar : ∀ r ∈ Set.Icc r₁ r₂, ∀ θ,
      F (polarToCart r θ) = polarToCart (R (r, θ)) (Θ (r, θ))) :
    ∃ u : ℝ → ℝ,
      Function.Periodic u (2 * Real.pi) ∧
      (∀ θ, u θ ∈ Set.Ioo r₁ r₂) ∧
      (∀ θ₁ θ₂, |u θ₁ - u θ₂| ≤ L * |θ₁ - θ₂|) ∧
      IsAttractingInvariantClosedCurve F (polarGraph u) := by
  rcases exists_polarGraph_attracting_openAnnulus hr₁ hr₁₂ hκ_r hL_rθ hL_θr hL
    hR_per hΘ_per hR_strict hR_lip hΘ_mono hΘ_cont hΘ_lip_r h_cone_pos h_cone_inv h_contr
    h_attr hF_polar with
    ⟨u, hu_per, hu_Ioo, hu_lip, hΓ_curve, hFΓ, hΓ_sub, hF_ann, hattr⟩
  exact ⟨u, hu_per, hu_Ioo, hu_lip,
    ⟨⟨hΓ_curve, hFΓ⟩, openAnnulus r₁ r₂, isOpen_openAnnulus r₁ r₂, hΓ_sub, hF_ann, hattr⟩⟩

/-- **Concrete intended-domain non-vacuity witness**: for any rotation angle
$\omega \in \mathbb{R}$, the radial contraction-rotation map
$(x, y) \mapsto \frac{1 + r}{2 r} R_\omega(x, y)$ (where $r = \sqrt{x^2 + y^2}$, equivalently
$(r, \theta) \mapsto (\frac{1 + r}{2}, \theta + \omega)$) satisfies all hypotheses of
`exists_isAttractingInvariantClosedCurve_of_polarMap` on the annulus $[\frac{1}{2}, \frac{3}{2}]$
and admits an attracting invariant closed curve. -/
theorem isAttractingInvariantClosedCurve_modelPolar (ω : ℝ) :
    let F : ℝ × ℝ → ℝ × ℝ := fun p ↦
      let r := Real.sqrt (p.1 ^ 2 + p.2 ^ 2)
      let c := (1 + r) / (2 * r)
      (c * (p.1 * Real.cos ω - p.2 * Real.sin ω), c * (p.1 * Real.sin ω + p.2 * Real.cos ω))
    ∃ u : ℝ → ℝ,
      Function.Periodic u (2 * Real.pi) ∧
      (∀ θ, u θ ∈ Set.Ioo (1 / 2 : ℝ) (3 / 2)) ∧
      (∀ θ₁ θ₂, |u θ₁ - u θ₂| ≤ 1 * |θ₁ - θ₂|) ∧
      IsAttractingInvariantClosedCurve F (polarGraph u) := by
  intro F
  let R : ℝ × ℝ → ℝ := fun p ↦ (1 + p.1) / 2
  let Θ : ℝ × ℝ → ℝ := fun p ↦ p.2 + ω
  refine exists_isAttractingInvariantClosedCurve_of_polarMap (R := R) (Θ := Θ)
    (r₁ := 1 / 2) (r₂ := 3 / 2) (κ_r := 1 / 2) (L_rθ := 0) (m_θ := 1) (L_θr := 0) (L := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ by dsimp [Θ]; ring)
    (fun r hr _ ↦ ⟨by dsimp [R]; linarith [hr.1], by dsimp [R]; linarith [hr.2]⟩)
    (fun r₁' _ r₂' _ _ _ ↦ by
      dsimp [R]
      rw [show (1 + r₁') / 2 - (1 + r₂') / 2 = (1 / 2 : ℝ) * (r₁' - r₂') by ring,
        abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      linarith)
    (fun _ _ _ _ _ ↦ by dsimp [Θ]; linarith)
    (fun _ _ ↦ continuous_id.add continuous_const)
    (fun _ _ _ _ _ ↦ by dsimp [Θ]; simp)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun r hr θ ↦ ?_)
  have hr_pos : 0 < r := lt_of_lt_of_le (by norm_num) hr.1
  dsimp [F, R, Θ, polarToCart]
  rw [show (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 by
      calc (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2
          = r ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
        _ = r ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one],
    Real.sqrt_sq hr_pos.le, Real.cos_add, Real.sin_add]
  apply Prod.ext
  · field_simp [hr_pos.ne']
  · field_simp [hr_pos.ne']; ring

end PolarGraphTransform

end PaperLib.Dynamics.NeimarkSacker
