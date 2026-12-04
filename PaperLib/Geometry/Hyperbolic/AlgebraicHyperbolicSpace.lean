module

public import PaperLib.Geometry.Group.HyperbolicBoundaryAction
public import PaperLib.Geometry.Hyperbolic.ConvexHull
public import PaperLib.Geometry.Hyperbolic.KleinBall
public import PaperLib.Geometry.Metric.CATNegOne
public import PaperLib.Geometry.Metric.EquivariantGH.Ultralimit
public import PaperLib.Geometry.Metric.GeodesicConvexHull
public import PaperLib.Geometry.Metric.StrongHyperbolicity
public import PaperLib.Topology.GeodesicQuasiIsometry
public import PaperLib.Topology.MetricSpace.GromovBoundary.Compactification
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Data.Set.Card
public import Mathlib.SetTheory.Cardinal.Basic
public import TauCeti.Topology.MetricSpace.Isometry.Group
import PaperLib.Geometry.Hyperbolic.HorosphericalSupport

/-!
# Algebraic Real Hyperbolic Spaces, Totally Geodesic Subspaces, and Isometric Representations

Cardinal-dimensional real hyperbolic spaces $\mathbf{H}^\kappa$ modeled as the Lorentzian upper
hyperboloid `PaperLib.Geometry.Hyperbolic.HyperboloidSpace (Metric.HilbertSpaceOfCardinal κ)` over
  $\ell^2(\kappa)$,
together with closed totally geodesic subspaces, total subsets, minimal/irreducible/neutral/
elementary isometric representations, the geodesic $1$-skeleton, the hyperbolic convex core, and
the infimum joint displacement length. All results use only standard Lean axioms.

## Main declarations

- `Metric.HilbertSpaceOfCardinal`, `Metric.AlgebraicHyperbolicSpace`,
  `Metric.SeparableAlgebraicHyperbolicSpace`, `Metric.FiniteAlgebraicHyperbolicSpace`,
  `Metric.AlgebraicHyperbolicSpace.origin`: cardinal-dimensional real Hilbert spaces and
  $\mathbf{H}^\kappa$, $\mathbf{H}^\omega$, $\mathbf{H}^n$.
- `Metric.IsClosedTotallyGeodesicHyperboloid`, `Metric.IsTotalHyperboloid`,
  `Metric.span_hyperboloidSpace_univ_eq_top`,
  `Metric.isTotalHyperboloid_iff_forall_closedTotallyGeodesic`: closed totally geodesic subspaces,
  geodesic convexity, and totality in `PaperLib.Geometry.Hyperbolic.HyperboloidSpace E`.
- `Metric.IsMinimalHyperbolicRep`, `Metric.IsNeutralIsomRep`, `Metric.IsElementaryIsomRep`,
  `Metric.IsIrreducibleHyperbolicRep`: minimality, neutrality, elementarity, and irreducibility.
- `Metric.geodesicOneSkeleton`, `Metric.hyperbolicConvexCore`, `Metric.infDisplacement`:
  geodesic $1$-skeleton, hyperbolic convex core, and infimum joint displacement.
-/

public section
open PaperLib.Geometry.Hyperbolic
open PaperLib.Geometry.Hyperbolic.Hyperboloid

open Set
open scoped InnerProductSpace Pointwise

namespace Metric

/-! ### Cardinal-Dimensional Hilbert Spaces and Algebraic Real Hyperbolic Spaces -/

section Spaces
universe u

/-- The real Hilbert space $\ell^2(\kappa)$ of orthonormal Hilbert dimension $\kappa$. -/
abbrev HilbertSpaceOfCardinal (κ : Cardinal.{u}) : Type u := lp (fun _ : κ.out ↦ ℝ) 2

/-- The algebraic real hyperbolic space $\mathbf{H}^\kappa$ of cardinal dimension $\kappa$,
modeled as the Lorentzian upper hyperboloid over $\ell^2(\kappa)$. -/
abbrev AlgebraicHyperbolicSpace (κ : Cardinal.{u}) : Type u :=
  PaperLib.Geometry.Hyperbolic.HyperboloidSpace (HilbertSpaceOfCardinal κ)

/-- The separable infinite-dimensional real hyperbolic space $\mathbf{H}^\omega$. -/
abbrev SeparableAlgebraicHyperbolicSpace : Type := AlgebraicHyperbolicSpace Cardinal.aleph0

/-- The finite-dimensional real hyperbolic space $\mathbf{H}^n$ of dimension $n$. -/
abbrev FiniteAlgebraicHyperbolicSpace (n : ℕ) : Type :=
  PaperLib.Geometry.Hyperbolic.HyperboloidSpace (EuclideanSpace ℝ (Fin n))

/-- The canonical timelike basepoint $(1, 0)$ of `Metric.AlgebraicHyperbolicSpace κ`. -/
noncomputable def AlgebraicHyperbolicSpace.origin (κ : Cardinal.{u}) :
    AlgebraicHyperbolicSpace κ := PaperLib.Geometry.Hyperbolic.HyperboloidSpace.origin

/-- Definitional equality for `Metric.AlgebraicHyperbolicSpace.origin`. -/
theorem AlgebraicHyperbolicSpace.origin_def (κ : Cardinal.{u}) :
    AlgebraicHyperbolicSpace.origin κ = PaperLib.Geometry.Hyperbolic.HyperboloidSpace.origin := by
      rfl

/-- Every hyperboloid space `PaperLib.Geometry.Hyperbolic.HyperboloidSpace E` is nonempty,
  witnessed by `origin`. -/
theorem nonempty_hyperboloidSpace (E : Type*) [NormedAddCommGroup E] :
    Nonempty (PaperLib.Geometry.Hyperbolic.HyperboloidSpace E) :=
      ⟨PaperLib.Geometry.Hyperbolic.HyperboloidSpace.origin⟩

/-- Every algebraic real hyperbolic space $\mathbf{H}^\kappa$ is nonempty. -/
theorem nonempty_algebraicHyperbolicSpace (κ : Cardinal.{u}) :
    Nonempty (AlgebraicHyperbolicSpace κ) := ⟨AlgebraicHyperbolicSpace.origin κ⟩

/-- Every algebraic real hyperbolic space $\mathbf{H}^\kappa$ is a geodesic metric space. -/
theorem isGeodesicSpace_algebraicHyperbolicSpace (κ : Cardinal.{u}) :
    TauCeti.IsGeodesicSpace (AlgebraicHyperbolicSpace κ) := inferInstance

/-- Every algebraic real hyperbolic space $\mathbf{H}^\kappa$ is a $\mathrm{CAT}(-1)$ space. -/
theorem isCATNegOneSpace_algebraicHyperbolicSpace (κ : Cardinal.{u}) :
    IsCATNegOneSpace (AlgebraicHyperbolicSpace κ) := inferInstance

/-- Every algebraic real hyperbolic space $\mathbf{H}^\kappa$ is Gromov hyperbolic. -/
theorem isGromovHyperbolic_algebraicHyperbolicSpace (κ : Cardinal.{u}) :
    IsGromovHyperbolic (AlgebraicHyperbolicSpace κ) := inferInstance

/-- The hyperboloid space over a subsingleton normed space is a subsingleton. -/
theorem subsingleton_hyperboloidSpace {E : Type*} [NormedAddCommGroup E] [Subsingleton E] :
    Subsingleton (PaperLib.Geometry.Hyperbolic.HyperboloidSpace E) := by
  refine ⟨fun p q ↦ PaperLib.Geometry.Hyperbolic.HyperboloidSpace.ext ?_⟩
  have hp2 : (p.toHyperboloid : ℝ × E).2 = 0 := Subsingleton.elim _ _
  have hq2 : (q.toHyperboloid : ℝ × E).2 = 0 := Subsingleton.elim _ _
  have hp1 : (p.toHyperboloid : ℝ × E).1 = 1 := by
    have hsq := p.time_sq; rw [hp2, norm_zero, zero_pow two_ne_zero, add_zero] at hsq
    nlinarith [p.time_pos]
  have hq1 : (q.toHyperboloid : ℝ × E).1 = 1 := by
    have hsq := q.time_sq; rw [hq2, norm_zero, zero_pow two_ne_zero, add_zero] at hsq
    nlinarith [q.time_pos]
  exact Prod.ext (hp1.trans hq1.symm) (hp2.trans hq2.symm)

/-- The zero-dimensional Hilbert space $\ell^2(0)$ is a subsingleton. -/
theorem subsingleton_hilbertSpaceOfCardinal_zero :
    Subsingleton (HilbertSpaceOfCardinal (0 : Cardinal.{u})) := by
  have hempty : IsEmpty (0 : Cardinal.{u}).out :=
    Cardinal.mk_eq_zero_iff.mp (Cardinal.mk_out (0 : Cardinal.{u}))
  exact ⟨fun _ _ ↦ by ext i; exact hempty.elim i⟩

/-- The zero-dimensional algebraic hyperbolic space $\mathbf{H}^0$ is a subsingleton. -/
theorem subsingleton_algebraicHyperbolicSpace_zero :
    Subsingleton (AlgebraicHyperbolicSpace (0 : Cardinal.{u})) :=
  have := subsingleton_hilbertSpaceOfCardinal_zero.{u}; subsingleton_hyperboloidSpace

/-- For every nonzero cardinal $\kappa$, the Hilbert space $\ell^2(\kappa)$ is nontrivial. -/
theorem nontrivial_hilbertSpaceOfCardinal {κ : Cardinal.{u}} (hκ : κ ≠ 0) :
    Nontrivial (HilbertSpaceOfCardinal κ) := by
  classical
  obtain ⟨i₀⟩ := Cardinal.mk_ne_zero_iff.mp (by rwa [Cardinal.mk_out])
  refine ⟨lp.single 2 i₀ (1 : ℝ), 0, fun h ↦ ?_⟩
  have hval := congrArg (fun f : HilbertSpaceOfCardinal κ ↦ f i₀) h
  simp [lp.single_apply] at hval

/-- For every nonzero cardinal $\kappa$, the hyperbolic space $\mathbf{H}^\kappa$ is nontrivial. -/
theorem nontrivial_algebraicHyperbolicSpace {κ : Cardinal.{u}} (hκ : κ ≠ 0) :
    Nontrivial (AlgebraicHyperbolicSpace κ) :=
  have := nontrivial_hilbertSpaceOfCardinal hκ;
    PaperLib.Geometry.Hyperbolic.HyperboloidSpace.instNontrivial

/-- The one-dimensional algebraic hyperbolic space $\mathbf{H}^1$ is nontrivial. -/
theorem nontrivial_algebraicHyperbolicSpace_one :
    Nontrivial (AlgebraicHyperbolicSpace (1 : Cardinal.{u})) :=
  nontrivial_algebraicHyperbolicSpace one_ne_zero

/-- The separable infinite-dimensional hyperbolic space $\mathbf{H}^\omega$ is nontrivial. -/
theorem nontrivial_separableAlgebraicHyperbolicSpace :
    Nontrivial SeparableAlgebraicHyperbolicSpace :=
  nontrivial_algebraicHyperbolicSpace Cardinal.aleph0_ne_zero
end Spaces

/-! ### Closed Totally Geodesic Subspaces and Total Subsets -/

section TotallyGeodesic
section Normed
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A subset of `PaperLib.Geometry.Hyperbolic.HyperboloidSpace E` is a *closed totally geodesic
  subspace* if it is the
intersection of the hyperboloid with a closed real linear subspace of $\mathbb{R} \times E$. -/
def IsClosedTotallyGeodesicHyperboloid (S : Set (PaperLib.Geometry.Hyperbolic.HyperboloidSpace E))
  : Prop :=
  ∃ W : Submodule ℝ (ℝ × E),
    IsClosed (W : Set (ℝ × E)) ∧ S = {p | (p.toHyperboloid : ℝ × E) ∈ W}

/-- Definitional equality for `Metric.IsClosedTotallyGeodesicHyperboloid`. -/
theorem isClosedTotallyGeodesicHyperboloid_def (S : Set
  (PaperLib.Geometry.Hyperbolic.HyperboloidSpace E)) :
    IsClosedTotallyGeodesicHyperboloid S =
      (∃ W : Submodule ℝ (ℝ × E),
        IsClosed (W : Set (ℝ × E)) ∧ S = {p | (p.toHyperboloid : ℝ × E) ∈ W}) := by rfl

/-- Characterization of closed totally geodesic subspaces of
  `PaperLib.Geometry.Hyperbolic.HyperboloidSpace E`. -/
@[simp, grind =]
theorem isClosedTotallyGeodesicHyperboloid_iff {S : Set
  (PaperLib.Geometry.Hyperbolic.HyperboloidSpace E)} :
    IsClosedTotallyGeodesicHyperboloid S ↔
      ∃ W : Submodule ℝ (ℝ × E),
        IsClosed (W : Set (ℝ × E)) ∧ S = {p | (p.toHyperboloid : ℝ × E) ∈ W} := by rfl

/-- The whole hyperboloid space `Set.univ` is a closed totally geodesic subspace. -/
theorem isClosedTotallyGeodesicHyperboloid_univ :
    IsClosedTotallyGeodesicHyperboloid (Set.univ : Set
      (PaperLib.Geometry.Hyperbolic.HyperboloidSpace E)) :=
  ⟨⊤, isClosed_univ, by ext p; simp⟩

/-- The empty subset of `PaperLib.Geometry.Hyperbolic.HyperboloidSpace E` is a closed totally
  geodesic subspace. -/
theorem isClosedTotallyGeodesicHyperboloid_empty :
    IsClosedTotallyGeodesicHyperboloid (∅ : Set (PaperLib.Geometry.Hyperbolic.HyperboloidSpace E))
      := by
  refine ⟨⊥, by simp, ?_⟩
  ext p
  simp only [mem_empty_iff_false, mem_ofPred_eq, Submodule.mem_bot, false_iff]
  intro h0
  have ht : (p.toHyperboloid : ℝ × E).1 = 0 := congrArg Prod.fst h0
  linarith [p.time_pos]

/-- An arbitrary indexed intersection of closed totally geodesic subspaces is closed and totally
geodesic. -/
theorem isClosedTotallyGeodesicHyperboloid_iInter {ι : Sort*}
    {S : ι → Set (PaperLib.Geometry.Hyperbolic.HyperboloidSpace E)}
    (hS : ∀ i, IsClosedTotallyGeodesicHyperboloid (S i)) :
    IsClosedTotallyGeodesicHyperboloid (⋂ i, S i) := by
  choose W hW_closed hW_eq using hS
  refine ⟨⨅ i, W i, by rw [Submodule.coe_iInf]; exact isClosed_iInter hW_closed, ?_⟩
  ext p; simp only [mem_iInter, mem_ofPred_eq, Submodule.mem_iInf]
  exact forall_congr' fun i ↦ by rw [hW_eq i]; rfl

/-- The intersection of two closed totally geodesic subspaces is closed and totally geodesic. -/
theorem IsClosedTotallyGeodesicHyperboloid.inter {S₁ S₂ : Set
  (PaperLib.Geometry.Hyperbolic.HyperboloidSpace E)}
    (h₁ : IsClosedTotallyGeodesicHyperboloid S₁) (h₂ : IsClosedTotallyGeodesicHyperboloid S₂) :
    IsClosedTotallyGeodesicHyperboloid (S₁ ∩ S₂) := by
  rcases h₁ with ⟨W₁, hW₁, rfl⟩; rcases h₂ with ⟨W₂, hW₂, rfl⟩
  exact ⟨W₁ ⊓ W₂, hW₁.inter hW₂, by ext p; simp⟩

/-- The singleton `{PaperLib.Geometry.Hyperbolic.HyperboloidSpace.origin}` is a closed totally
  geodesic subspace. -/
theorem isClosedTotallyGeodesicHyperboloid_singleton_origin :
    IsClosedTotallyGeodesicHyperboloid
      ({PaperLib.Geometry.Hyperbolic.HyperboloidSpace.origin} : Set
        (PaperLib.Geometry.Hyperbolic.HyperboloidSpace E)) := by
  refine ⟨LinearMap.ker (LinearMap.snd ℝ ℝ E), isClosed_singleton.preimage continuous_snd, ?_⟩
  ext p; simp only [mem_singleton_iff, mem_ofPred_eq, LinearMap.mem_ker, LinearMap.snd_apply]
  refine ⟨fun h ↦ h ▸ PaperLib.Geometry.Hyperbolic.HyperboloidSpace.snd_origin, fun hp2 ↦ ?_⟩
  apply PaperLib.Geometry.Hyperbolic.HyperboloidSpace.ext; rw
    [PaperLib.Geometry.Hyperbolic.HyperboloidSpace.val_origin]
  have hsq := p.time_sq; rw [hp2, norm_zero, zero_pow two_ne_zero, add_zero] at hsq
  exact Prod.ext (by nlinarith [p.time_pos]) hp2

/-- A subset of `PaperLib.Geometry.Hyperbolic.HyperboloidSpace E` is *total* if the closed real
  linear span of its
ambient position vectors in $\mathbb{R} \times E$ is the entire space $\mathbb{R} \times E$. -/
def IsTotalHyperboloid (S : Set (PaperLib.Geometry.Hyperbolic.HyperboloidSpace E)) : Prop :=
  (Submodule.span ℝ ((fun p : PaperLib.Geometry.Hyperbolic.HyperboloidSpace E ↦
    (p.toHyperboloid : ℝ × E)) '' S)).topologicalClosure = ⊤

/-- Definitional equality for `Metric.IsTotalHyperboloid`. -/
theorem isTotalHyperboloid_def (S : Set (PaperLib.Geometry.Hyperbolic.HyperboloidSpace E)) :
    IsTotalHyperboloid S =
      ((Submodule.span ℝ ((fun p : PaperLib.Geometry.Hyperbolic.HyperboloidSpace E ↦
        (p.toHyperboloid : ℝ × E)) '' S)).topologicalClosure = ⊤) := by rfl

/-- Characterization of total subsets of `PaperLib.Geometry.Hyperbolic.HyperboloidSpace E`. -/
@[simp, grind =] theorem isTotalHyperboloid_iff {S : Set
  (PaperLib.Geometry.Hyperbolic.HyperboloidSpace E)} :
    IsTotalHyperboloid S ↔
      (Submodule.span ℝ ((fun p : PaperLib.Geometry.Hyperbolic.HyperboloidSpace E ↦
        (p.toHyperboloid : ℝ × E)) '' S)).topologicalClosure = ⊤ := by rfl

/-- Totality is monotone with respect to set inclusion. -/
theorem IsTotalHyperboloid.mono {S T : Set (PaperLib.Geometry.Hyperbolic.HyperboloidSpace E)} (hST
  : S ⊆ T)
    (hS : IsTotalHyperboloid S) : IsTotalHyperboloid T := by
  rw [isTotalHyperboloid_iff] at hS ⊢; refine top_unique ?_; rw [← hS]
  exact Submodule.topologicalClosure_mono (Submodule.span_mono (image_mono hST))

omit [NormedSpace ℝ E] in
private lemma sqrt_one_add_norm_sq_mem_hyperboloid (v : E) :
    (Real.sqrt (1 + ‖v‖ ^ 2), v) ∈ TauCeti.hyperboloid E := by
  rw [TauCeti.mem_hyperboloid, TauCeti.minkowskiNormSq_def]
  have hpos : 0 < 1 + ‖v‖ ^ 2 := by positivity
  refine ⟨Real.sqrt_pos.mpr hpos, ?_⟩; rw [Real.sq_sqrt hpos.le]; ring

/-- The ambient position vectors of all points of `PaperLib.Geometry.Hyperbolic.HyperboloidSpace
  E` linearly span
$\mathbb{R} \times E$. -/
theorem span_hyperboloidSpace_univ_eq_top :
    Submodule.span ℝ ((fun p : PaperLib.Geometry.Hyperbolic.HyperboloidSpace E ↦
      (p.toHyperboloid : ℝ × E)) '' Set.univ) = ⊤ := by
  refine eq_top_iff.mpr fun ⟨a, v⟩ _ ↦ ?_
  set p₀ : PaperLib.Geometry.Hyperbolic.HyperboloidSpace E :=
    PaperLib.Geometry.Hyperbolic.HyperboloidSpace.origin
  set pv : PaperLib.Geometry.Hyperbolic.HyperboloidSpace E :=
    PaperLib.Geometry.Hyperbolic.HyperboloidSpace.ofHyperboloid
    ⟨(Real.sqrt (1 + ‖v‖ ^ 2), v), sqrt_one_add_norm_sq_mem_hyperboloid v⟩
  have hp₀ : ((1 : ℝ), (0 : E)) ∈ Submodule.span ℝ
      ((fun p : PaperLib.Geometry.Hyperbolic.HyperboloidSpace E ↦ (p.toHyperboloid : ℝ × E)) ''
        Set.univ) :=
    Submodule.subset_span ⟨p₀, mem_univ p₀,
      PaperLib.Geometry.Hyperbolic.HyperboloidSpace.val_origin⟩
  have hpv : (Real.sqrt (1 + ‖v‖ ^ 2), v) ∈ Submodule.span ℝ
      ((fun p : PaperLib.Geometry.Hyperbolic.HyperboloidSpace E ↦ (p.toHyperboloid : ℝ × E)) ''
        Set.univ) :=
    Submodule.subset_span ⟨pv, mem_univ pv, rfl⟩
  have hdecomp : (a, v) = (Real.sqrt (1 + ‖v‖ ^ 2), v) +
      (a - Real.sqrt (1 + ‖v‖ ^ 2)) • ((1 : ℝ), (0 : E)) := by ext <;> simp
  rw [hdecomp]; exact Submodule.add_mem _ hpv (Submodule.smul_mem _ _ hp₀)

/-- The entire hyperboloid space `Set.univ` is total. -/
theorem isTotalHyperboloid_univ :
    IsTotalHyperboloid (Set.univ : Set (PaperLib.Geometry.Hyperbolic.HyperboloidSpace E)) := by
  rw [isTotalHyperboloid_iff, span_hyperboloidSpace_univ_eq_top]
  exact eq_top_iff.mpr (Submodule.le_topologicalClosure _)

/-- A subset of `PaperLib.Geometry.Hyperbolic.HyperboloidSpace E` is total if and only if the only
  closed totally
geodesic subspace containing it is `Set.univ`. -/
theorem isTotalHyperboloid_iff_forall_closedTotallyGeodesic
    {S : Set (PaperLib.Geometry.Hyperbolic.HyperboloidSpace E)} :
    IsTotalHyperboloid S ↔
      ∀ T : Set (PaperLib.Geometry.Hyperbolic.HyperboloidSpace E),
        IsClosedTotallyGeodesicHyperboloid T → S ⊆ T → T = Set.univ := by
  constructor
  · intro hS T hT hST; rcases hT with ⟨W, hW_closed, rfl⟩
    have hspan : Submodule.span ℝ ((fun p : PaperLib.Geometry.Hyperbolic.HyperboloidSpace E ↦
        (p.toHyperboloid : ℝ × E)) '' S) ≤ W :=
      Submodule.span_le.mpr fun _ ⟨p, hp, hpeq⟩ ↦ hpeq ▸ hST hp
    have htop : (⊤ : Submodule ℝ (ℝ × E)) ≤ W := by
      rw [← hS, ← hW_closed.submodule_topologicalClosure_eq]
      exact Submodule.topologicalClosure_mono hspan
    ext p; simp only [mem_ofPred_eq, mem_univ, iff_true]; exact htop trivial
  · intro h
    set M : Submodule ℝ (ℝ × E) := Submodule.span ℝ
      ((fun p : PaperLib.Geometry.Hyperbolic.HyperboloidSpace E ↦ (p.toHyperboloid : ℝ × E)) '' S)
    have hT : IsClosedTotallyGeodesicHyperboloid
        {p : PaperLib.Geometry.Hyperbolic.HyperboloidSpace E | (p.toHyperboloid : ℝ × E) ∈
          M.topologicalClosure} :=
      ⟨M.topologicalClosure, M.isClosed_topologicalClosure, rfl⟩
    have hST : S ⊆ {p : PaperLib.Geometry.Hyperbolic.HyperboloidSpace E |
        (p.toHyperboloid : ℝ × E) ∈ M.topologicalClosure} :=
      fun p hp ↦ Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨p, hp, rfl⟩)
    have huniv := h _ hT hST
    rw [isTotalHyperboloid_iff]; refine eq_top_iff.mpr ?_
    rw [← span_hyperboloidSpace_univ_eq_top (E := E)]
    refine Submodule.span_le.mpr fun _ ⟨p, _, hpeq⟩ ↦ hpeq ▸ ?_
    have hp : p ∈ {q : PaperLib.Geometry.Hyperbolic.HyperboloidSpace E |
        (q.toHyperboloid : ℝ × E) ∈ M.topologicalClosure} := by rw [huniv]; exact mem_univ p
    exact hp
end Normed

section InnerProduct
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Every closed totally geodesic subspace of `PaperLib.Geometry.Hyperbolic.HyperboloidSpace E` is
  closed in the
hyperbolic metric topology. -/
theorem IsClosedTotallyGeodesicHyperboloid.isClosed
    {S : Set (PaperLib.Geometry.Hyperbolic.HyperboloidSpace E)} (hS :
      IsClosedTotallyGeodesicHyperboloid S) :
    IsClosed S := by
  rcases hS with ⟨W, hW_closed, rfl⟩
  exact hW_closed.preimage
    (continuous_subtype_val.comp TauCeti.Hyperboloid.continuous_toHyperboloid)

/-- Every closed totally geodesic subspace of `PaperLib.Geometry.Hyperbolic.HyperboloidSpace E` is
  closed under
intrinsic hyperbolic midpoints. -/
theorem IsClosedTotallyGeodesicHyperboloid.midpoint_mem
    {S : Set (PaperLib.Geometry.Hyperbolic.HyperboloidSpace E)} (hS :
      IsClosedTotallyGeodesicHyperboloid S)
    {p q : PaperLib.Geometry.Hyperbolic.HyperboloidSpace E} (hp : p ∈ S) (hq : q ∈ S) :
    PaperLib.Geometry.Hyperbolic.HyperboloidSpace.midpoint p q ∈ S := by
  rcases hS with ⟨W, _, rfl⟩
  change ((PaperLib.Geometry.Hyperbolic.HyperboloidSpace.midpoint p q).toHyperboloid : ℝ × E) ∈ W
  rw [PaperLib.Geometry.Hyperbolic.HyperboloidSpace.val_midpoint, TauCeti.hyperboloidNormalize_def]
  exact W.smul_mem _ (W.add_mem hp hq)

/-- Every closed totally geodesic subspace of `PaperLib.Geometry.Hyperbolic.HyperboloidSpace E` is
  geodesically convex
along all minimizing geodesic segments. -/
theorem IsClosedTotallyGeodesicHyperboloid.isGeodesicallyConvex
    {S : Set (PaperLib.Geometry.Hyperbolic.HyperboloidSpace E)} (hS :
      IsClosedTotallyGeodesicHyperboloid S) :
    IsGeodesicallyConvex S := by
  rcases hS with ⟨W, _, rfl⟩; rw [isGeodesicallyConvex_iff]; intro γ x y hγ hx hy t ht
  by_cases hxy : x = y
  · subst hxy; rwa [hγ.eqOn (TauCeti.isGeodesicSegment_const x) ht]
  · set L := dist x y
    have hL : 0 < L := dist_pos.mpr hxy
    have hsh : 0 < Real.sinh L := Real.sinh_pos_iff.mpr hL
    have hlxy : TauCeti.lorentzForm (x.toHyperboloid : ℝ × E) y.toHyperboloid =
        -Real.cosh L := by linarith [PaperLib.Geometry.Hyperbolic.HyperboloidSpace.cosh_dist x y]
    let w := TauCeti.Hyperboloid.tangentProjection x.toHyperboloid y.toHyperboloid
    have hw_sq : TauCeti.lorentzForm (w : ℝ × E) w = Real.sinh L ^ 2 := by
      have h1 := TauCeti.Hyperboloid.lorentzForm_tangentProjection_self
        x.toHyperboloid y.toHyperboloid
      rw [TauCeti.Hyperboloid.lorentzForm_self_eq_neg_one, hlxy, neg_sq] at h1
      change TauCeti.lorentzForm
        (TauCeti.Hyperboloid.tangentProjection x.toHyperboloid y.toHyperboloid : ℝ × E)
        (TauCeti.Hyperboloid.tangentProjection x.toHyperboloid y.toHyperboloid) = _
      linarith [Real.cosh_sq_sub_sinh_sq L]
    let v : TauCeti.Hyperboloid.tangent x.toHyperboloid := (Real.sinh L)⁻¹ • w
    have hv : TauCeti.lorentzForm (v : ℝ × E) v = 1 := by
      change TauCeti.lorentzForm ((Real.sinh L)⁻¹ • (w : ℝ × E))
        ((Real.sinh L)⁻¹ • (w : ℝ × E)) = 1
      simp only [map_smul, smul_apply, smul_eq_mul, hw_sq]; field_simp [hsh.ne']
    let σ : ℝ → PaperLib.Geometry.Hyperbolic.HyperboloidSpace E :=
      fun s ↦ PaperLib.Geometry.Hyperbolic.HyperboloidSpace.geodesicLine x v hv (s * L)
    have hσ : TauCeti.IsGeodesicSegment σ x y := by
      refine ⟨by simp only [σ, zero_mul,
        PaperLib.Geometry.Hyperbolic.HyperboloidSpace.geodesicLine_zero], ?_,
        fun s _ u _ ↦ by
          simp only [σ, PaperLib.Geometry.Hyperbolic.HyperboloidSpace.dist_geodesicLine, ←
            sub_mul, abs_mul,
            abs_of_pos hL, L]⟩
      apply PaperLib.Geometry.Hyperbolic.HyperboloidSpace.ext
      simp only [σ, one_mul, PaperLib.Geometry.Hyperbolic.HyperboloidSpace.val_geodesicLine]
      change Real.cosh L • (x.toHyperboloid : ℝ × E) +
          Real.sinh L • ((Real.sinh L)⁻¹ • (w : ℝ × E)) = (y.toHyperboloid : ℝ × E)
      rw [smul_smul, mul_inv_cancel₀ hsh.ne', one_smul,
        show (w : ℝ × E) = _ from TauCeti.Hyperboloid.coe_tangentProjection _ _, hlxy, neg_smul]
      abel
    change ((γ t).toHyperboloid : ℝ × E) ∈ W; rw [hγ.eqOn hσ ht]
    simp only [σ, PaperLib.Geometry.Hyperbolic.HyperboloidSpace.val_geodesicLine]
    change Real.cosh (t * L) • (x.toHyperboloid : ℝ × E) +
        Real.sinh (t * L) • ((Real.sinh L)⁻¹ • (w : ℝ × E)) ∈ W
    have hw_mem : (w : ℝ × E) ∈ W := by
      rw [show (w : ℝ × E) = _ from TauCeti.Hyperboloid.coe_tangentProjection _ _]
      exact W.add_mem hy (W.smul_mem _ hx)
    exact W.add_mem (W.smul_mem _ hx) (W.smul_mem _ (W.smul_mem _ hw_mem))
end InnerProduct
end TotallyGeodesic

/-! ### Minimal, Irreducible, Neutral, and Elementary Isometric Representations -/

section Representations

section MinimalAndIrreducible
variable {Γ E : Type*} [Group Γ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- An isometric representation $\rho : \Gamma \to \mathrm{Isom}(\mathrm{HyperboloidSpace}(E))$ is
*minimal* if the only nonempty $\rho(\Gamma)$-invariant closed totally geodesic subspace is the
whole space. -/
def IsMinimalHyperbolicRep
    (ρ : Γ →* (PaperLib.Geometry.Hyperbolic.HyperboloidSpace E ≃ᵢ
      PaperLib.Geometry.Hyperbolic.HyperboloidSpace E)) : Prop :=
  ∀ S : Set (PaperLib.Geometry.Hyperbolic.HyperboloidSpace E),
    S.Nonempty → IsClosedTotallyGeodesicHyperboloid S → (∀ γ, ρ γ '' S ⊆ S) → S = Set.univ

/-- Definitional equality for `Metric.IsMinimalHyperbolicRep`. -/
theorem isMinimalHyperbolicRep_def
    (ρ : Γ →* (PaperLib.Geometry.Hyperbolic.HyperboloidSpace E ≃ᵢ
      PaperLib.Geometry.Hyperbolic.HyperboloidSpace E)) :
    IsMinimalHyperbolicRep ρ =
      (∀ S : Set (PaperLib.Geometry.Hyperbolic.HyperboloidSpace E), S.Nonempty →
        IsClosedTotallyGeodesicHyperboloid S → (∀ γ, ρ γ '' S ⊆ S) → S = Set.univ) := by rfl

/-- Characterization of minimal isometric representations on
  `PaperLib.Geometry.Hyperbolic.HyperboloidSpace E`. -/
@[simp, grind =] theorem isMinimalHyperbolicRep_iff
    {ρ : Γ →* (PaperLib.Geometry.Hyperbolic.HyperboloidSpace E ≃ᵢ
      PaperLib.Geometry.Hyperbolic.HyperboloidSpace E)} :
    IsMinimalHyperbolicRep ρ ↔
      ∀ S : Set (PaperLib.Geometry.Hyperbolic.HyperboloidSpace E), S.Nonempty →
        IsClosedTotallyGeodesicHyperboloid S → (∀ γ, ρ γ '' S ⊆ S) → S = Set.univ := by rfl

/-- Any $\rho(\Gamma)$-invariant closed totally geodesic subspace containing a point with a total
orbit must be the entire space. -/
theorem eq_univ_of_isClosedTotallyGeodesic_of_isTotalHyperboloid_orbit
    {ρ : Γ →* (PaperLib.Geometry.Hyperbolic.HyperboloidSpace E ≃ᵢ
      PaperLib.Geometry.Hyperbolic.HyperboloidSpace E)}
    {S : Set (PaperLib.Geometry.Hyperbolic.HyperboloidSpace E)} (hS :
      IsClosedTotallyGeodesicHyperboloid S)
    (hinv : ∀ γ, ρ γ '' S ⊆ S) {o : PaperLib.Geometry.Hyperbolic.HyperboloidSpace E} (ho : o ∈ S)
    (htot : IsTotalHyperboloid (Set.range fun γ : Γ ↦ ρ γ o)) : S = Set.univ :=
  (isTotalHyperboloid_iff_forall_closedTotallyGeodesic.mp htot) S hS
    fun _ ⟨γ, hγ⟩ ↦ hγ ▸ hinv γ ⟨o, ho, rfl⟩

/-- If every orbit of $\rho$ is total in `PaperLib.Geometry.Hyperbolic.HyperboloidSpace E`, then
  $\rho$ is minimal. -/
theorem IsMinimalHyperbolicRep.of_forall_isTotalHyperboloid_orbit
    {ρ : Γ →* (PaperLib.Geometry.Hyperbolic.HyperboloidSpace E ≃ᵢ
      PaperLib.Geometry.Hyperbolic.HyperboloidSpace E)}
    (h : ∀ o : PaperLib.Geometry.Hyperbolic.HyperboloidSpace E,
      IsTotalHyperboloid (Set.range fun γ : Γ ↦ ρ γ o)) : IsMinimalHyperbolicRep ρ :=
  fun _ ⟨o, ho⟩ hS hinv ↦
    eq_univ_of_isClosedTotallyGeodesic_of_isTotalHyperboloid_orbit hS hinv ho (h o)

/-- An isometric representation $\rho : \Gamma \to \mathrm{Isom}(\mathrm{HyperboloidSpace}(E))$ is
*irreducible* if it is minimal and fixes no point of the Gromov boundary. -/
def IsIrreducibleHyperbolicRep
    (ρ : Γ →* (PaperLib.Geometry.Hyperbolic.HyperboloidSpace E ≃ᵢ
      PaperLib.Geometry.Hyperbolic.HyperboloidSpace E)) : Prop :=
  IsMinimalHyperbolicRep ρ ∧
    ∀ ξ : Metric.GromovBoundary (PaperLib.Geometry.Hyperbolic.HyperboloidSpace.origin (E := E)),
      ∃ γ : Γ, (ρ γ) • ξ ≠ ξ

/-- Definitional equality for `Metric.IsIrreducibleHyperbolicRep`. -/
theorem isIrreducibleHyperbolicRep_def
    (ρ : Γ →* (PaperLib.Geometry.Hyperbolic.HyperboloidSpace E ≃ᵢ
      PaperLib.Geometry.Hyperbolic.HyperboloidSpace E)) :
    IsIrreducibleHyperbolicRep ρ =
      (IsMinimalHyperbolicRep ρ ∧
        ∀ ξ : Metric.GromovBoundary (PaperLib.Geometry.Hyperbolic.HyperboloidSpace.origin (E := E)),
          ∃ γ : Γ, (ρ γ) • ξ ≠ ξ) := by rfl

/-- Characterization of irreducible isometric representations on
  `PaperLib.Geometry.Hyperbolic.HyperboloidSpace E`. -/
@[simp, grind =] theorem isIrreducibleHyperbolicRep_iff
    {ρ : Γ →* (PaperLib.Geometry.Hyperbolic.HyperboloidSpace E ≃ᵢ
      PaperLib.Geometry.Hyperbolic.HyperboloidSpace E)} :
    IsIrreducibleHyperbolicRep ρ ↔
      IsMinimalHyperbolicRep ρ ∧
        ∀ ξ : Metric.GromovBoundary (PaperLib.Geometry.Hyperbolic.HyperboloidSpace.origin (E := E)),
          ∃ γ : Γ, (ρ γ) • ξ ≠ ξ := by rfl

/-- Every irreducible hyperbolic representation is minimal. -/
theorem IsIrreducibleHyperbolicRep.isMinimal
    {ρ : Γ →* (PaperLib.Geometry.Hyperbolic.HyperboloidSpace E ≃ᵢ
      PaperLib.Geometry.Hyperbolic.HyperboloidSpace E)}
    (h : IsIrreducibleHyperbolicRep ρ) : IsMinimalHyperbolicRep ρ := h.1

/-- An irreducible hyperbolic representation moves every point of the Gromov boundary. -/
theorem IsIrreducibleHyperbolicRep.exists_smul_ne
    {ρ : Γ →* (PaperLib.Geometry.Hyperbolic.HyperboloidSpace E ≃ᵢ
      PaperLib.Geometry.Hyperbolic.HyperboloidSpace E)}
    (h : IsIrreducibleHyperbolicRep ρ)
    (ξ : Metric.GromovBoundary (PaperLib.Geometry.Hyperbolic.HyperboloidSpace.origin (E := E))) :
    ∃ γ : Γ, (ρ γ) • ξ ≠ ξ := h.2 ξ
end MinimalAndIrreducible

section Neutral
variable {Γ X : Type*} [Group Γ] [PseudoMetricSpace X]

/-- An isometric representation $\rho : \Gamma \to \mathrm{Isom}(X)$ is *neutral* if every
element has zero stable translation length. -/
def IsNeutralIsomRep (ρ : Γ →* (X ≃ᵢ X)) : Prop :=
  ∀ γ : Γ, Metric.stableTranslationLength (ρ γ) = 0

/-- Definitional equality for `Metric.IsNeutralIsomRep`. -/
theorem isNeutralIsomRep_def (ρ : Γ →* (X ≃ᵢ X)) :
    IsNeutralIsomRep ρ = (∀ γ : Γ, Metric.stableTranslationLength (ρ γ) = 0) := by rfl

/-- Characterization of neutral isometric representations. -/
@[simp, grind =] theorem isNeutralIsomRep_iff {ρ : Γ →* (X ≃ᵢ X)} :
    IsNeutralIsomRep ρ ↔ ∀ γ : Γ, Metric.stableTranslationLength (ρ γ) = 0 := by rfl

/-- An isometric representation with a global fixed point in $X$ is neutral. -/
theorem IsNeutralIsomRep.of_fixedPoint {ρ : Γ →* (X ≃ᵢ X)}
    (hfix : ∃ x : X, ∀ γ : Γ, ρ γ x = x) : IsNeutralIsomRep ρ := by
  obtain ⟨x, hx⟩ := hfix; intro γ
  refine le_antisymm ?_ (Metric.stableTranslationLength_nonneg (ρ γ))
  rw [Metric.stableTranslationLength_eq_at x (ρ γ)]
  simpa [hx γ] using Metric.stableTranslationLengthAt_le_div x (ρ γ) Nat.zero_lt_one

/-- The trivial isometric representation is neutral. -/
theorem isNeutralIsomRep_one : IsNeutralIsomRep (1 : Γ →* (X ≃ᵢ X)) :=
  fun _ ↦ Metric.stableTranslationLength_one
end Neutral

section Elementary
variable {Γ X : Type*} [Group Γ] [MetricSpace X] [IsGromovHyperbolic X]

/-- An isometric representation $\rho : \Gamma \to \mathrm{Isom}(X)$ on a Gromov hyperbolic metric
space is *elementary* if it fixes a point of $X$ or preserves a nonempty finite subset of
cardinality at most $2$ in the Gromov boundary. -/
def IsElementaryIsomRep (ρ : Γ →* (X ≃ᵢ X)) : Prop :=
  (∃ x : X, ∀ γ : Γ, ρ γ x = x) ∨
    (∃ o : X, ∃ S : Set (Metric.GromovBoundary o),
      S.Nonempty ∧ S.Finite ∧ S.ncard ≤ 2 ∧ ∀ γ : Γ, ∀ ξ ∈ S, (ρ γ) • ξ ∈ S)

/-- Definitional equality for `Metric.IsElementaryIsomRep`. -/
theorem isElementaryIsomRep_def (ρ : Γ →* (X ≃ᵢ X)) :
    IsElementaryIsomRep ρ =
      ((∃ x : X, ∀ γ : Γ, ρ γ x = x) ∨
        (∃ o : X, ∃ S : Set (Metric.GromovBoundary o),
          S.Nonempty ∧ S.Finite ∧ S.ncard ≤ 2 ∧ ∀ γ : Γ, ∀ ξ ∈ S, (ρ γ) • ξ ∈ S)) := by rfl

/-- Characterization of elementary isometric representations on a Gromov hyperbolic space. -/
@[simp, grind =] theorem isElementaryIsomRep_iff {ρ : Γ →* (X ≃ᵢ X)} :
    IsElementaryIsomRep ρ ↔
      (∃ x : X, ∀ γ : Γ, ρ γ x = x) ∨
        (∃ o : X, ∃ S : Set (Metric.GromovBoundary o),
          S.Nonempty ∧ S.Finite ∧ S.ncard ≤ 2 ∧ ∀ γ : Γ, ∀ ξ ∈ S, (ρ γ) • ξ ∈ S) := by rfl

/-- An isometric representation with a global fixed point is elementary. -/
theorem IsElementaryIsomRep.of_fixedPoint {ρ : Γ →* (X ≃ᵢ X)}
    (hfix : ∃ x : X, ∀ γ : Γ, ρ γ x = x) : IsElementaryIsomRep ρ := Or.inl hfix

/-- An isometric representation with a global fixed point in the Gromov boundary is elementary. -/
theorem IsElementaryIsomRep.of_boundaryFix {ρ : Γ →* (X ≃ᵢ X)} (o : X)
    (ξ : Metric.GromovBoundary o) (hξ : ∀ γ : Γ, (ρ γ) • ξ = ξ) : IsElementaryIsomRep ρ := by
  refine Or.inr ⟨o, {ξ}, singleton_nonempty ξ, finite_singleton ξ, by simp, fun γ η hη ↦ ?_⟩
  rw [mem_singleton_iff] at hη ⊢; rw [hη, hξ γ]

/-- An isometric representation preserving a two-point subset of the Gromov boundary is
elementary. -/
theorem IsElementaryIsomRep.of_boundaryPair {ρ : Γ →* (X ≃ᵢ X)} (o : X)
    (ξ η : Metric.GromovBoundary o)
    (hpair : ∀ γ : Γ, (ρ γ) • ξ ∈ ({ξ, η} : Set (Metric.GromovBoundary o)) ∧
      (ρ γ) • η ∈ ({ξ, η} : Set (Metric.GromovBoundary o))) : IsElementaryIsomRep ρ := by
  refine Or.inr ⟨o, {ξ, η}, ⟨ξ, mem_insert ξ {η}⟩, (finite_singleton η).insert ξ, ?_,
    fun γ ζ hζ ↦ ?_⟩
  · calc ({ξ, η} : Set (Metric.GromovBoundary o)).ncard
        ≤ ({η} : Set (Metric.GromovBoundary o)).ncard + 1 := Set.ncard_insert_le ξ {η}
      _ = 2 := by simp
  · rcases mem_insert_iff.mp hζ with rfl | hζ'
    · exact (hpair γ).1
    · rw [mem_singleton_iff.mp hζ']; exact (hpair γ).2

/-- An isometric representation with no global fixed point in $X$ and no nonempty finite invariant
subset of cardinality at most $2$ in any Gromov boundary is not elementary. -/
theorem not_isElementaryIsomRep_of_no_fixed_of_no_finite_boundary {ρ : Γ →* (X ≃ᵢ X)}
    (hnoX : ∀ x : X, ∃ γ : Γ, ρ γ x ≠ x)
    (hnoB : ∀ (o : X) (S : Set (Metric.GromovBoundary o)),
      S.Nonempty → S.Finite → S.ncard ≤ 2 → ∃ γ : Γ, ∃ ξ ∈ S, (ρ γ) • ξ ∉ S) :
    ¬ IsElementaryIsomRep ρ := by
  rintro (⟨x, hx⟩ | ⟨o, S, hne, hfin, hcard, hinv⟩)
  · obtain ⟨γ, hγ⟩ := hnoX x; exact hγ (hx γ)
  · obtain ⟨γ, ξ, hξ, hnot⟩ := hnoB o S hne hfin hcard; exact hnot (hinv γ ξ hξ)
end Elementary
end Representations

/-! ### Geodesic 1-Skeleton, Convex Core, and Infimum Displacement Length -/

section SkeletonCoreDisplacement

section GeodesicOneSkeleton
variable {X : Type*} [PseudoMetricSpace X]

/-- The geodesic $1$-skeleton of a subset $S \subseteq X$: the union of images of all
constant-speed minimizing geodesic segments joining pairs of points of $S$, identified with
`Metric.geodesicJoin`. -/
abbrev geodesicOneSkeleton (S : Set X) : Set X := Metric.geodesicJoin S

/-- Membership characterization for `Metric.geodesicOneSkeleton`. -/
theorem mem_geodesicOneSkeleton_iff {S : Set X} {z : X} :
    z ∈ geodesicOneSkeleton S ↔
      ∃ x ∈ S, ∃ y ∈ S, ∃ γ : ℝ → X,
        TauCeti.IsGeodesicSegment γ x y ∧ ∃ t ∈ Icc (0 : ℝ) 1, γ t = z := by
  rw [mem_geodesicJoin_iff]
  exact ⟨fun ⟨x, y, γ, t, hx, hy, hγ, ht, h⟩ ↦ ⟨x, hx, y, hy, γ, hγ, t, ht, h⟩,
    fun ⟨x, hx, y, hy, γ, hγ, t, ht, h⟩ ↦ ⟨x, y, γ, t, hx, hy, hγ, ht, h⟩⟩

/-- Every subset is contained in its geodesic $1$-skeleton. -/
theorem subset_geodesicOneSkeleton (S : Set X) : S ⊆ geodesicOneSkeleton S :=
  subset_geodesicJoin S

/-- The geodesic $1$-skeleton of $S$ is contained in the closed geodesic convex hull of $S$. -/
theorem geodesicOneSkeleton_subset_closedGeodesicConvexHull (S : Set X) :
    geodesicOneSkeleton S ⊆ closedGeodesicConvexHull S := by
  intro z hz
  rcases mem_geodesicOneSkeleton_iff.mp hz with ⟨x, hx, y, hy, γ, hγ, t, ht, rfl⟩
  exact (isGeodesicallyConvex_iff.mp (isGeodesicallyConvex_closedGeodesicConvexHull S)) hγ
    (subset_closedGeodesicConvexHull S hx) (subset_closedGeodesicConvexHull S hy) t ht

/-- Monotonicity of `Metric.geodesicOneSkeleton`. -/
theorem geodesicOneSkeleton_mono {S T : Set X} (hST : S ⊆ T) :
    geodesicOneSkeleton S ⊆ geodesicOneSkeleton T :=
  geodesicJoin_mono hST

/-- The geodesic $1$-skeleton of the empty set is empty. -/
@[simp] theorem geodesicOneSkeleton_empty : geodesicOneSkeleton (∅ : Set X) = ∅ := by
  ext z; simp [mem_geodesicOneSkeleton_iff]

/-- The geodesic $1$-skeleton coincides with `Metric.geodesicJoin`. -/
theorem geodesicOneSkeleton_eq_geodesicJoin (S : Set X) :
    geodesicOneSkeleton S = geodesicJoin S := rfl
end GeodesicOneSkeleton

section ConvexCore
variable {Γ X : Type*} [Group Γ] [MetricSpace X]

/-- The hyperbolic convex core of an isometric representation $\rho : \Gamma \to \mathrm{Isom}(X)$,
defined as the minimal nonempty $\rho(\Gamma)$-invariant closed geodesically convex subset of $X$
(and $\emptyset$ if $\rho$ has trivial image). -/
noncomputable def hyperbolicConvexCore (ρ : Γ →* (X ≃ᵢ X)) : Set X :=
  minInvariantClosedConvexHull (X := X) ρ.range

/-- Definitional equality for `Metric.hyperbolicConvexCore`. -/
theorem hyperbolicConvexCore_def (ρ : Γ →* (X ≃ᵢ X)) :
    hyperbolicConvexCore ρ = minInvariantClosedConvexHull (X := X) ρ.range := by rfl

/-- The hyperbolic convex core of an isometric representation is closed. -/
theorem isClosed_hyperbolicConvexCore (ρ : Γ →* (X ≃ᵢ X)) :
    IsClosed (hyperbolicConvexCore ρ) := isClosed_minInvariantClosedConvexHull ρ.range

/-- The hyperbolic convex core of an isometric representation is geodesically convex. -/
theorem isGeodesicallyConvex_hyperbolicConvexCore (ρ : Γ →* (X ≃ᵢ X)) :
    IsGeodesicallyConvex (hyperbolicConvexCore ρ) :=
  isGeodesicallyConvex_minInvariantClosedConvexHull ρ.range

/-- The hyperbolic convex core is contained in every nonempty $\rho(\Gamma)$-invariant closed
geodesically convex subset of $X$. -/
theorem hyperbolicConvexCore_subset_of_invariant (ρ : Γ →* (X ≃ᵢ X)) {C : Set X}
    (hne : C.Nonempty) (hC : IsClosed C) (hconv : IsGeodesicallyConvex C)
    (hinv : ∀ γ : Γ, ρ γ '' C ⊆ C) : hyperbolicConvexCore ρ ⊆ C := by
  refine minInvariantClosedConvexHull_subset hne hC hconv ?_
  rintro _ ⟨γ, rfl⟩; simpa only [IsometryEquiv.smul_def] using hinv γ

/-- The hyperbolic convex core is $\rho(\Gamma)$-invariant. -/
theorem image_hyperbolicConvexCore_eq (ρ : Γ →* (X ≃ᵢ X)) (γ : Γ) :
    ρ γ '' hyperbolicConvexCore ρ = hyperbolicConvexCore ρ := by
  have h := smul_minInvariantClosedConvexHull_eq (X := X) (Γ := ρ.range)
    (γ := ρ γ) (MonoidHom.mem_range.mpr ⟨γ, rfl⟩)
  rw [hyperbolicConvexCore_def]; simpa only [← Set.image_smul, IsometryEquiv.smul_def] using h
end ConvexCore

section InfDisplacement
variable {X : Type*} [PseudoMetricSpace X]

/-- The infimum joint displacement length
$\inf_{x \in X} \sup_{g \in S} d(x, g(x))$ of a finite set $S$ of self-isometries of $X$. -/
noncomputable def infDisplacement (S : Finset (X ≃ᵢ X)) : ℝ :=
  sInf (Set.range fun x : X ↦
    sSup ((fun g : X ≃ᵢ X ↦ dist x (g x)) '' (S : Set (X ≃ᵢ X))))

/-- Definitional equality for `Metric.infDisplacement`. -/
theorem infDisplacement_def (S : Finset (X ≃ᵢ X)) :
    infDisplacement S =
      sInf (Set.range fun x : X ↦
        sSup ((fun g : X ≃ᵢ X ↦ dist x (g x)) '' (S : Set (X ≃ᵢ X)))) := by rfl

private lemma sSup_disp_nonneg (S : Finset (X ≃ᵢ X)) (x : X) :
    0 ≤ sSup ((fun g : X ≃ᵢ X ↦ dist x (g x)) '' (S : Set (X ≃ᵢ X))) := by
  by_cases hS : S.Nonempty
  · obtain ⟨g, hg⟩ := hS
    exact le_trans dist_nonneg (le_csSup (S.finite_toSet.image _).bddAbove ⟨g, hg, rfl⟩)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS]; simp

/-- The infimum displacement length of any finite set of isometries is nonnegative. -/
theorem infDisplacement_nonneg (S : Finset (X ≃ᵢ X)) : 0 ≤ infDisplacement S := by
  rw [infDisplacement_def]
  exact Real.sInf_nonneg fun r ⟨x, hx⟩ ↦ hx ▸ sSup_disp_nonneg S x

/-- The infimum displacement length is bounded above by the joint displacement at any point $x$. -/
theorem infDisplacement_le_at (S : Finset (X ≃ᵢ X)) (x : X) :
    infDisplacement S ≤
      sSup ((fun g : X ≃ᵢ X ↦ dist x (g x)) '' (S : Set (X ≃ᵢ X))) := by
  rw [infDisplacement_def]
  exact csInf_le ⟨0, fun r ⟨y, hy⟩ ↦ hy ▸ sSup_disp_nonneg S y⟩ (mem_range_self x)

/-- The infimum displacement length of the empty set of isometries is zero. -/
@[simp] theorem infDisplacement_empty : infDisplacement (∅ : Finset (X ≃ᵢ X)) = 0 := by
  rw [infDisplacement_def]
  by_cases hX : Nonempty X
  · obtain ⟨x₀⟩ := hX
    have hrange : (Set.range fun x : X ↦
        sSup ((fun g : X ≃ᵢ X ↦ dist x (g x)) '' ((∅ : Finset (X ≃ᵢ X)) : Set (X ≃ᵢ X)))) =
        {0} := by
      ext r
      simp only [Finset.coe_empty, image_empty, Real.sSup_empty, mem_range, mem_singleton_iff]
      exact ⟨fun ⟨_, h⟩ ↦ h.symm, fun h ↦ ⟨x₀, h.symm⟩⟩
    rw [hrange, csInf_singleton]
  · have : IsEmpty X := not_nonempty_iff.mp hX
    rw [Set.range_eq_empty, Real.sInf_empty]

/-- If a finite set of isometries admits a common fixed point, its infimum displacement is zero. -/
theorem infDisplacement_eq_zero_of_fixedPoint {S : Finset (X ≃ᵢ X)} {x : X}
    (hx : ∀ g ∈ S, g x = x) : infDisplacement S = 0 := by
  refine le_antisymm ?_ (infDisplacement_nonneg S)
  refine le_trans (infDisplacement_le_at S x) ?_
  refine Real.sSup_le (fun r ⟨g, hg, hr⟩ ↦ ?_) le_rfl
  dsimp only at hr; rw [← hr, hx g hg, dist_self]
end InfDisplacement
end SkeletonCoreDisplacement

/-! ### Positive and Negative Witnesses -/

section Witnesses
universe u

/-- The trivial representation on any subsingleton hyperboloid space is minimal. -/
theorem isMinimalHyperbolicRep_one_of_subsingleton {Γ E : Type*} [Group Γ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Subsingleton E] :
    IsMinimalHyperbolicRep
      (1 : Γ →* (PaperLib.Geometry.Hyperbolic.HyperboloidSpace E ≃ᵢ
        PaperLib.Geometry.Hyperbolic.HyperboloidSpace E)) := by
  have : Subsingleton (PaperLib.Geometry.Hyperbolic.HyperboloidSpace E) :=
    subsingleton_hyperboloidSpace
  intro S ⟨x, hx⟩ _ _; ext y; simp only [mem_univ, iff_true]; rwa [Subsingleton.elim y x]

/-- The trivial representation on $\mathbf{H}^0$ is minimal. -/
theorem isMinimalHyperbolicRep_one_algebraicHyperbolicSpace_zero {Γ : Type*} [Group Γ] :
    IsMinimalHyperbolicRep
      (1 : Γ →* (AlgebraicHyperbolicSpace (0 : Cardinal.{u}) ≃ᵢ
        AlgebraicHyperbolicSpace (0 : Cardinal.{u}))) :=
  have := subsingleton_hilbertSpaceOfCardinal_zero.{u}
  isMinimalHyperbolicRep_one_of_subsingleton

/-- The trivial representation on any nonempty Gromov hyperbolic space is elementary. -/
theorem isElementaryIsomRep_one_of_nonempty {Γ X : Type*} [Group Γ] [MetricSpace X]
    [IsGromovHyperbolic X] (hX : Nonempty X) :
    IsElementaryIsomRep (1 : Γ →* (X ≃ᵢ X)) :=
  let ⟨x⟩ := hX; IsElementaryIsomRep.of_fixedPoint ⟨x, fun _ ↦ rfl⟩

/-- The trivial representation on $\mathbf{H}^0$ is elementary. -/
theorem isElementaryIsomRep_one_algebraicHyperbolicSpace_zero {Γ : Type*} [Group Γ] :
    IsElementaryIsomRep
      (1 : Γ →* (AlgebraicHyperbolicSpace (0 : Cardinal.{u}) ≃ᵢ
        AlgebraicHyperbolicSpace (0 : Cardinal.{u}))) :=
  isElementaryIsomRep_one_of_nonempty (nonempty_algebraicHyperbolicSpace 0)

/-- In any nontrivial hyperboloid space, the singleton `{origin}` is not total. -/
theorem not_isTotalHyperboloid_singleton_origin {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Nontrivial E] :
    ¬ IsTotalHyperboloid
      ({PaperLib.Geometry.Hyperbolic.HyperboloidSpace.origin} : Set
        (PaperLib.Geometry.Hyperbolic.HyperboloidSpace E)) := by
  intro htot
  have huniv := (isTotalHyperboloid_iff_forall_closedTotallyGeodesic.mp htot)
    {PaperLib.Geometry.Hyperbolic.HyperboloidSpace.origin}
      isClosedTotallyGeodesicHyperboloid_singleton_origin
    Subset.rfl
  obtain ⟨p, hp⟩ := exists_ne (PaperLib.Geometry.Hyperbolic.HyperboloidSpace.origin (E := E))
  have hmem : p ∈ ({PaperLib.Geometry.Hyperbolic.HyperboloidSpace.origin} : Set
    (PaperLib.Geometry.Hyperbolic.HyperboloidSpace E)) := by
    rw [huniv]; exact mem_univ p
  exact hp (mem_singleton_iff.mp hmem)

/-- In `PaperLib.Geometry.Hyperbolic.HyperboloidSpace ℝ`, the singleton `{origin}` is not total. -/
theorem not_isTotalHyperboloid_singleton_origin_real :
    ¬ IsTotalHyperboloid
      ({PaperLib.Geometry.Hyperbolic.HyperboloidSpace.origin} : Set
        (PaperLib.Geometry.Hyperbolic.HyperboloidSpace ℝ)) :=
  not_isTotalHyperboloid_singleton_origin

/-- In any nontrivial hyperboloid space, the trivial representation is not minimal. -/
theorem not_isMinimalHyperbolicRep_one {Γ E : Type*} [Group Γ] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Nontrivial E] :
    ¬ IsMinimalHyperbolicRep
      (1 : Γ →* (PaperLib.Geometry.Hyperbolic.HyperboloidSpace E ≃ᵢ
        PaperLib.Geometry.Hyperbolic.HyperboloidSpace E)) := by
  intro hmin
  have huniv := hmin {PaperLib.Geometry.Hyperbolic.HyperboloidSpace.origin}
    (singleton_nonempty _) isClosedTotallyGeodesicHyperboloid_singleton_origin (fun _ ↦ by simp)
  obtain ⟨p, hp⟩ := exists_ne (PaperLib.Geometry.Hyperbolic.HyperboloidSpace.origin (E := E))
  have hmem : p ∈ ({PaperLib.Geometry.Hyperbolic.HyperboloidSpace.origin} : Set
    (PaperLib.Geometry.Hyperbolic.HyperboloidSpace E)) := by
    rw [huniv]; exact mem_univ p
  exact hp (mem_singleton_iff.mp hmem)

/-- In `PaperLib.Geometry.Hyperbolic.HyperboloidSpace ℝ`, the trivial representation is not
  minimal. -/
theorem not_isMinimalHyperbolicRep_one_real {Γ : Type*} [Group Γ] :
    ¬ IsMinimalHyperbolicRep
      (1 : Γ →* (PaperLib.Geometry.Hyperbolic.HyperboloidSpace ℝ ≃ᵢ
        PaperLib.Geometry.Hyperbolic.HyperboloidSpace ℝ)) :=
  not_isMinimalHyperbolicRep_one

/-- On any infinite type, `Set.univ` fails `S.Finite ∧ S.ncard ≤ 2`, guarding against Mathlib's
totalization `Set.ncard = 0` on infinite sets in `Metric.IsElementaryIsomRep`. -/
theorem not_finite_and_ncard_le_two_univ {α : Type*} [Infinite α] :
    ¬ ((Set.univ : Set α).Finite ∧ (Set.univ : Set α).ncard ≤ 2) :=
  fun h ↦ Set.infinite_univ h.1

end Witnesses
end Metric
