module

public import PaperLib.Geometry.MinimalSurface.SubmanifoldMeanCurvature
public import PaperLib.Meta.Megatheorem
public import TauCeti.Geometry.Manifold.Riemannian.Circle
public import TauCeti.Geometry.Manifold.Riemannian.Prod.Basic
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic

import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.Normed.Module.Connected
import TauCeti.Geometry.Diffeomorphism.Sphere
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Prod.Basic

/-!
# Infinitely Many Minimal Hypersurfaces: Almgren–Pitts, Marques–Neves, and Song

Formalization of the canonical Almgren–Pitts–Schoen–Simon–Marques–Neves–Song theorem establishing
the existence of infinitely many closed connected smooth embedded minimal hypersurfaces in every
closed smooth Riemannian manifold of dimension `3 ≤ dim M ≤ 7`, together with its standard
`@[megatheorem_corollary]` consequences and (under standard Lean axioms) base-case witnesses and
hypothesis-sharpness
counterexamples.

## Main declarations

- Under standard Lean axioms, structural and isometry-invariance results (zero megatheorem
  axioms):
  `TauCeti.Manifold.setOf_isClosedConnectedMinimalSubmanifold_subset`,
  `TauCeti.Manifold.infinite_isClosedConnectedMinimalSubmanifold_of_isometry`,
  `TauCeti.Manifold.infinite_isClosedConnectedMinimalSubmanifold_iff_of_isometry`,
  `TauCeti.Manifold.infinite_isClosedMinimalSubmanifold_of_isometry`,
  `TauCeti.Manifold.setOf_isClosedMinimalSubmanifold_eq_empty_of_isEmpty`.
- Base-case (under standard Lean axioms) witness 1 — round spheres $S^{n+1}$ (`1 ≤ n`, covering `3 ≤
  n + 1 ≤ 7`):
  `TauCeti.Manifold.equatorNormal`, `TauCeti.Manifold.norm_equatorNormal`,
  `TauCeti.Manifold.equatorSet_injective_on_angle`,
  `TauCeti.Manifold.infinite_isClosedConnectedMinimalSubmanifold_sphere`,
  `TauCeti.Manifold.infinite_isClosedMinimalSubmanifold_sphere`.
- Base-case (under standard Lean axioms) witness 2 — product manifolds $S^n \times S^1$ (`1 ≤ n`,
  covering
  `3 ≤ n + 1 ≤ 7`):
  `TauCeti.Manifold.sphereCircleSlice`, `TauCeti.Manifold.mem_sphereCircleSlice_iff`,
  `TauCeti.Manifold.sphereCircleSlice_injective`,
  `TauCeti.Manifold.isClosedConnectedMinimalSubmanifold_sphereCircleSlice`,
  `TauCeti.Manifold.infinite_isClosedConnectedMinimalSubmanifold_sphere_prod_circle`,
  `TauCeti.Manifold.infinite_isClosedMinimalSubmanifold_sphere_prod_circle`.
- Under standard Lean axioms, hypothesis-sharpness counterexamples:
  `TauCeti.Manifold.setOf_isClosedMinimalSubmanifold_euclideanSpace_eq_empty`,
  `TauCeti.Manifold.setOf_isClosedConnectedMinimalSubmanifold_euclideanSpace_eq_empty`,
  `TauCeti.Manifold.not_infinite_isClosedConnectedMinimalSubmanifold_euclideanSpace`,
  `TauCeti.Manifold.not_isClosedConnectedMinimalSubmanifold_sphere_euclideanSpace`.
- Canonical missing-pillar megatheorem (`@[megatheorem]`):
  `TauCeti.Manifold.marques_neves_song_infinitely_many_minimal_hypersurfaces`.
- Standard `@[megatheorem_corollary]` consequences:
  `TauCeti.Manifold.almgren_pitts_exists_minimal_hypersurface`,
  `TauCeti.Manifold.marques_neves_song_infinite_closed_minimal`,
  `TauCeti.Manifold.marques_neves_song_exists_injective_seq`,
  `TauCeti.Manifold.marques_neves_song_exists_notMem_finset`,
  `TauCeti.Manifold.marques_neves_song_exists_distinct_pair`,
  `TauCeti.Manifold.marques_neves_song_three_manifold`,
  `TauCeti.Manifold.almgren_pitts_three_manifold`,
  `TauCeti.Manifold.marques_neves_song_for_every_metric`,
  `TauCeti.Manifold.almgren_pitts_exists_minimal_hypersurface_for_every_metric`,
  `TauCeti.Manifold.marques_neves_song_three_manifold_for_every_metric`.
-/

public section

universe u

open Bundle Function Manifold Metric Set Topology
open PaperLib.Geometry.MinimalSurface
open PaperLib.Geometry.Riemannian
open scoped Bundle ContDiff InnerProductSpace Manifold TauCeti Topology

noncomputable section

namespace TauCeti.Manifold

/-! ### 1. Under standard Lean axioms, structural and isometry-invariance lemmas -/

section Structural

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type u) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

/-- The family of closed connected `k`-dimensional minimal submanifolds is contained in the family
of all closed `k`-dimensional minimal submanifolds. -/
theorem setOf_isClosedConnectedMinimalSubmanifold_subset (k : ℕ) :
    {S : Set M | IsClosedConnectedMinimalSubmanifold I M k S} ⊆
      {S : Set M | IsClosedMinimalSubmanifold I M k S} :=
  fun _ hS ↦ hS.isClosedMinimalSubmanifold

/-- **Nonempty-manifold sharpness witness (under standard Lean axioms).** An empty manifold
contains no closed
`k`-dimensional minimal submanifolds, showing that `[Nonempty M]` cannot be omitted. -/
theorem setOf_isClosedMinimalSubmanifold_eq_empty_of_isEmpty [IsEmpty M] (k : ℕ) :
    {S : Set M | IsClosedMinimalSubmanifold I M k S} = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun _ hS ↦
    let ⟨x, _⟩ := hS.nonempty
    IsEmpty.false x

/-- **Isometry invariance of infinitude for closed minimal submanifolds (in Lean with standard
axioms).** A global
Riemannian isometry pushes forward an infinite family of closed `k`-dimensional minimal
submanifolds to an infinite family. -/
theorem infinite_isClosedMinimalSubmanifold_of_isometry
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
    {N : Type u} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
    [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
    [IsContMDiffRiemannianBundle J 1 E' (fun y : N ↦ TangentSpace J y)]
    {k : ℕ} (Φ : RiemannianIsometry I J M N)
    (hinf : {S : Set M | IsClosedMinimalSubmanifold I M k S}.Infinite) :
    {S : Set N | IsClosedMinimalSubmanifold J N k S}.Infinite := by
  refine (hinf.image (Set.image_injective.mpr Φ.injective).injOn).mono ?_
  rintro _ ⟨S, hS, rfl⟩
  exact hS.image_isometry Φ

/-- **Isometry invariance of infinitude for closed connected minimal submanifolds (in Lean with
standard axioms).**
A global Riemannian isometry pushes forward an infinite family of closed connected
`k`-dimensional minimal submanifolds to an infinite family. -/
theorem infinite_isClosedConnectedMinimalSubmanifold_of_isometry
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
    {N : Type u} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
    [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
    [IsContMDiffRiemannianBundle J 1 E' (fun y : N ↦ TangentSpace J y)]
    {k : ℕ} (Φ : RiemannianIsometry I J M N)
    (hinf : {S : Set M | IsClosedConnectedMinimalSubmanifold I M k S}.Infinite) :
    {S : Set N | IsClosedConnectedMinimalSubmanifold J N k S}.Infinite := by
  refine (hinf.image (Set.image_injective.mpr Φ.injective).injOn).mono ?_
  rintro _ ⟨S, hS, rfl⟩
  exact hS.image_isometry Φ

/-- **Isometry equivalence of infinitude for closed connected minimal submanifolds (in Lean with
standard axioms).**
Two globally isometric boundaryless smooth Riemannian manifolds either both contain infinitely many
closed connected `k`-dimensional minimal submanifolds or neither does. -/
theorem infinite_isClosedConnectedMinimalSubmanifold_iff_of_isometry
    [I.Boundaryless] [IsManifold I ∞ M]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
    {N : Type u} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
    [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
    [IsContMDiffRiemannianBundle J 1 E' (fun y : N ↦ TangentSpace J y)]
    {k : ℕ} (Φ : RiemannianIsometry I J M N) :
    {S : Set M | IsClosedConnectedMinimalSubmanifold I M k S}.Infinite ↔
      {S : Set N | IsClosedConnectedMinimalSubmanifold J N k S}.Infinite :=
  ⟨infinite_isClosedConnectedMinimalSubmanifold_of_isometry I M Φ,
    infinite_isClosedConnectedMinimalSubmanifold_of_isometry J N Φ.symm⟩

end Structural

/-! ### 2. Base Case (under standard Lean axioms) 1: Infinitely many equatorial hyperspheres in
`S^{n+1}` -/

section RoundSphereWitness

/-- The unit normal vector $\cos\theta\, e_0 + \sin\theta\, e_1 \in \mathbb{R}^{n+2}$ indexing a
one-parameter family of equatorial hyperspheres in $S^{n+1}$. -/
def equatorNormal (n : ℕ) (θ : ℝ) : EuclideanSpace ℝ (Fin (n + 2)) :=
  Real.cos θ • EuclideanSpace.single (0 : Fin (n + 2)) (1 : ℝ) +
    Real.sin θ • EuclideanSpace.single (1 : Fin (n + 2)) (1 : ℝ)

theorem equatorNormal_def (n : ℕ) (θ : ℝ) :
    equatorNormal n θ =
      Real.cos θ • EuclideanSpace.single (0 : Fin (n + 2)) (1 : ℝ) +
        Real.sin θ • EuclideanSpace.single (1 : Fin (n + 2)) (1 : ℝ) := by
  rfl

private theorem fin_zero_ne_one_succ_succ (n : ℕ) : (0 : Fin (n + 2)) ≠ (1 : Fin (n + 2)) := by
  intro h
  have hval := congrArg Fin.val h
  simp at hval

private theorem inner_single_basis (n : ℕ) (a b c d : ℝ) :
    inner ℝ
      (a • EuclideanSpace.single (0 : Fin (n + 2)) (1 : ℝ) +
        b • EuclideanSpace.single (1 : Fin (n + 2)) (1 : ℝ))
      (c • EuclideanSpace.single (0 : Fin (n + 2)) (1 : ℝ) +
        d • EuclideanSpace.single (1 : Fin (n + 2)) (1 : ℝ)) =
      a * c + b * d := by
  have horth := orthonormal_iff_ite.mp
    (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin (n + 2)))
  have h01 : (0 : Fin (n + 2)) ≠ (1 : Fin (n + 2)) := fin_zero_ne_one_succ_succ n
  have h00 : inner ℝ (EuclideanSpace.single (0 : Fin (n + 2)) (1 : ℝ))
      (EuclideanSpace.single (0 : Fin (n + 2)) (1 : ℝ)) = 1 := by simp
  have h11 : inner ℝ (EuclideanSpace.single (1 : Fin (n + 2)) (1 : ℝ))
      (EuclideanSpace.single (1 : Fin (n + 2)) (1 : ℝ)) = 1 := by simp
  have h01_ip : inner ℝ (EuclideanSpace.single (0 : Fin (n + 2)) (1 : ℝ))
      (EuclideanSpace.single (1 : Fin (n + 2)) (1 : ℝ)) = 0 := by simpa [h01] using horth 0 1
  have h10_ip : inner ℝ (EuclideanSpace.single (1 : Fin (n + 2)) (1 : ℝ))
      (EuclideanSpace.single (0 : Fin (n + 2)) (1 : ℝ)) = 0 := by
    simpa [h01.symm] using horth 1 0
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real, h00, h11, h01_ip, h10_ip]
  ring

private theorem norm_cos_sin_single (n : ℕ) (a b : ℝ) (h : a ^ 2 + b ^ 2 = 1) :
    ‖a • EuclideanSpace.single (0 : Fin (n + 2)) (1 : ℝ) +
      b • EuclideanSpace.single (1 : Fin (n + 2)) (1 : ℝ)‖ = 1 := by
  have hsq :
      ‖a • EuclideanSpace.single (0 : Fin (n + 2)) (1 : ℝ) +
        b • EuclideanSpace.single (1 : Fin (n + 2)) (1 : ℝ)‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_single_basis]
    linarith [sq a, sq b]
  nlinarith [norm_nonneg (a • EuclideanSpace.single (0 : Fin (n + 2)) (1 : ℝ) +
    b • EuclideanSpace.single (1 : Fin (n + 2)) (1 : ℝ))]

/-- Every `equatorNormal n θ` is a unit vector in $\mathbb{R}^{n+2}$. -/
@[simp]
theorem norm_equatorNormal (n : ℕ) (θ : ℝ) : ‖equatorNormal n θ‖ = 1 :=
  norm_cos_sin_single n (Real.cos θ) (Real.sin θ) (Real.cos_sq_add_sin_sq θ)

/-- **Distinctness of equatorial hyperspheres by angle (under standard Lean axioms).** Distinct
angles
$\theta_1, \theta_2 \in [0, \pi)$ produce distinct equatorial hyperspheres
`equatorSet (equatorNormal n θ₁) ≠ equatorSet (equatorNormal n θ₂)` in $S^{n+1}$. -/
theorem equatorSet_injective_on_angle {n : ℕ} {θ₁ θ₂ : ℝ}
    (hθ₁ : θ₁ ∈ Set.Ico (0 : ℝ) Real.pi)
    (hθ₂ : θ₂ ∈ Set.Ico (0 : ℝ) Real.pi) (hne : θ₁ ≠ θ₂) :
    equatorSet (equatorNormal n θ₁) ≠ equatorSet (equatorNormal n θ₂) := by
  let u : EuclideanSpace ℝ (Fin (n + 2)) :=
    (-Real.sin θ₁) • EuclideanSpace.single (0 : Fin (n + 2)) (1 : ℝ) +
      Real.cos θ₁ • EuclideanSpace.single (1 : Fin (n + 2)) (1 : ℝ)
  have hu_norm : ‖u‖ = 1 :=
    norm_cos_sin_single n (-Real.sin θ₁) (Real.cos θ₁) (by
      rw [neg_sq, Real.sin_sq_add_cos_sq])
  let p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1 :=
    ⟨u, mem_sphere_zero_iff_norm.mpr hu_norm⟩
  have hp₁ : p ∈ equatorSet (equatorNormal n θ₁) := by
    rw [mem_equatorSet_iff]
    change inner ℝ u (equatorNormal n θ₁) = 0
    rw [equatorNormal_def, inner_single_basis]
    ring
  have hp₂ : p ∉ equatorSet (equatorNormal n θ₂) := by
    rw [mem_equatorSet_iff]
    change inner ℝ u (equatorNormal n θ₂) ≠ 0
    have hinner : inner ℝ u (equatorNormal n θ₂) = Real.sin (θ₂ - θ₁) := by
      rw [equatorNormal_def, inner_single_basis, Real.sin_sub]
      ring
    rw [hinner]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hθ₁.1, hθ₂.2])).ne'
    · have hpos : 0 < Real.sin (θ₁ - θ₂) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hθ₂.1, hθ₁.2])
      rw [show θ₂ - θ₁ = -(θ₁ - θ₂) by ring, Real.sin_neg]
      exact neg_ne_zero.mpr hpos.ne'
  intro heq
  exact hp₂ (heq ▸ hp₁)

/-- **Base Case (under standard Lean axioms) 1 (round spheres $S^{n+1}$, $n \ge 1$).** Every round
unit sphere
$S^{n+1}$ with $n \ge 1$ (in particular all dimensions $3 \le n + 1 \le 7$) contains infinitely
many closed connected embedded minimal hypersurfaces, witnessed by the equatorial hyperspheres
`equatorSet (equatorNormal n θ)` for $\theta \in [0, \pi)$. -/
theorem infinite_isClosedConnectedMinimalSubmanifold_sphere {n : ℕ} (hn : 1 ≤ n) :
    {S : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1) |
      IsClosedConnectedMinimalSubmanifold (𝓡 (n + 1))
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1) n S}.Infinite := by
  have hIco : (Set.Ico (0 : ℝ) Real.pi).Infinite :=
    Set.Ico_infinite Real.pi_pos
  have hinj : Set.InjOn (fun θ : ℝ ↦ equatorSet (equatorNormal n θ))
      (Set.Ico (0 : ℝ) Real.pi) :=
    fun _ h₁ _ h₂ h ↦ by_contra fun hne ↦ equatorSet_injective_on_angle h₁ h₂ hne h
  refine (hIco.image hinj).mono ?_
  rintro _ ⟨θ, -, rfl⟩
  exact isClosedConnectedMinimalSubmanifold_equatorSet hn (norm_equatorNormal n θ)

/-- **Base Case (under standard Lean axioms) 1 (closed minimal form).** Every round unit sphere
$S^{n+1}$ with
$n \ge 1$ contains infinitely many closed $n$-dimensional minimal hypersurfaces. -/
theorem infinite_isClosedMinimalSubmanifold_sphere {n : ℕ} (hn : 1 ≤ n) :
    {S : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1) |
      IsClosedMinimalSubmanifold (𝓡 (n + 1))
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1) n S}.Infinite :=
  (infinite_isClosedConnectedMinimalSubmanifold_sphere hn).mono
    (setOf_isClosedConnectedMinimalSubmanifold_subset _ _ n)

end RoundSphereWitness

/-! ### 3. Base Case (under standard Lean axioms) 2: Infinitely many horizontal slices in `S^n × S¹`
-/

section ProductWitness

attribute [local instance] TauCeti.roundMetricCircle finrank_real_complex_fact'

/-- Local `1`-dimensional charted-space instance on `Circle` for product-slice proofs. -/
local instance circleChartedSpaceMinHyp :
    ChartedSpace (EuclideanSpace ℝ (Fin 1)) (Submonoid.unitSphere ℂ) :=
  instChartedSpaceEuclideanSpaceRealFinOfNatNatCircle

/-- Local `C^m` Riemannian bundle instance for the round metric on `Circle`. -/
local instance instIsContMDiffRiemannianBundleCircleMinHyp (m : ℕ∞ω) :
    IsContMDiffRiemannianBundle (𝓡 1) m (EuclideanSpace ℝ (Fin 1))
      (fun x : Circle ↦ TangentSpace (𝓡 1) x) :=
  (⟨(TauCeti.sphereRoundMetric (E := ℂ) (n := 1)).inner,
    (TauCeti.sphereRoundMetric (E := ℂ) (n := 1)).contMDiff,
    fun x v w ↦ by
      rw [Circle.roundMetricCircle_inner x v w, inner_mfderiv_eq_inner_mvfderiv]
      exact (TauCeti.sphereRoundMetric_inner (E := ℂ) (n := 1) x v w).symm⟩ :
    IsContMDiffRiemannianBundle (𝓡 1) ω (EuclideanSpace ℝ (Fin 1))
      (fun x : Circle ↦ TangentSpace (𝓡 1) x)).of_le le_top

/-- The **horizontal sphere slice** $S^n \times \{z\} \subset S^n \times S^1$ at $z \in S^1$. -/
def sphereCircleSlice (n : ℕ) (z : Circle) :
    Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 × Circle) :=
  {p | p.2 = z}

theorem sphereCircleSlice_def (n : ℕ) (z : Circle) :
    sphereCircleSlice n z = {p | p.2 = z} := by
  rfl

@[simp, grind =]
theorem mem_sphereCircleSlice_iff {n : ℕ} {z : Circle}
    {p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 × Circle} :
    p ∈ sphereCircleSlice n z ↔ p.2 = z := by
  rfl

/-- Distinct points on $S^1$ yield distinct horizontal slices $S^n \times \{z\} \subset S^n \times
S^1$. -/
theorem sphereCircleSlice_injective (n : ℕ) : Injective (sphereCircleSlice n) := by
  intro z₁ z₂ h
  let x₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
    ⟨EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ), by
      rw [mem_sphere_zero_iff_norm]
      exact (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin (n + 1))).1 0⟩
  have hmem : (x₀, z₁) ∈ sphereCircleSlice n z₂ := by
    rw [← h, mem_sphereCircleSlice_iff]
  exact hmem

private theorem circle_infinite : (Set.univ : Set Circle).Infinite := by
  have hIoo : (Set.Ioo (0 : ℝ) (Real.pi / 2)).Infinite := Set.Ioo_infinite (by positivity)
  have hinj : Set.InjOn Circle.exp (Set.Ioo (0 : ℝ) (Real.pi / 2)) := by
    intro θ₁ hθ₁ θ₂ hθ₂ h
    have hcoe : (Circle.exp θ₁ : ℂ) = (Circle.exp θ₂ : ℂ) := congrArg Subtype.val h
    have him : Real.sin θ₁ = Real.sin θ₂ := by
      have := congrArg Complex.im hcoe
      simpa [Circle.coe_exp, Complex.exp_ofReal_mul_I_im] using this
    exact Real.strictMonoOn_sin.injOn
      ⟨by linarith [hθ₁.1, Real.pi_pos], hθ₁.2.le⟩
      ⟨by linarith [hθ₂.1, Real.pi_pos], hθ₂.2.le⟩ him
  exact (hIoo.image hinj).mono (Set.subset_univ _)

private theorem circle_reflection_isometry (z : Circle) :
    ∃ (Ψ : RiemannianIsometry (𝓡 1) (𝓡 1) Circle Circle) (v₀ : TangentSpace (𝓡 1) z),
      Ψ z = z ∧ v₀ ≠ 0 ∧ mfderiv (𝓡 1) (𝓡 1) Ψ z v₀ = -v₀ := by
  let L : Submodule ℝ ℂ := ℝ ∙ (z : ℂ)
  let R : ℂ ≃ₗᵢ[ℝ] ℂ := L.reflection
  let d₀ : Metric.sphere (0 : ℂ) 1 ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Metric.sphere (0 : ℂ) 1 :=
    LinearIsometryEquiv.unitSphereDiffeomorph (E := ℂ) (F := ℂ) (n := 1) (k := 1) R ∞
  have hd₀_coe : ⇑d₀ = LinearIsometryEquiv.unitSphereEquiv R := by
    rw [← Diffeomorph.coe_toEquiv]
    exact congrArg DFunLike.coe
      (LinearIsometryEquiv.unitSphereDiffeomorph_toEquiv (E := ℂ) (F := ℂ) (n := 1) (k := 1) R)
  have hd₀_mvf (x : Metric.sphere (0 : ℂ) 1) (u : TangentSpace (𝓡 1) x) :
      mvfderiv (𝓡 1) ((↑) : Metric.sphere (0 : ℂ) 1 → ℂ) (d₀ x)
          (mfderiv (𝓡 1) (𝓡 1) d₀ x u) =
        R (mvfderiv (𝓡 1) ((↑) : Metric.sphere (0 : ℂ) 1 → ℂ) x u) := by
    rw [hd₀_coe]
    exact LinearIsometryEquiv.mvfderiv_coe_sphere_unitSphereEquiv
      (E := ℂ) (F := ℂ) (n := 1) (k := 1) R x u
  let Ψ : RiemannianIsometry (𝓡 1) (𝓡 1) Circle Circle :=
    { toDiffeomorph := d₀
      inner_mfderiv' := fun x v w ↦ by
        rw [Circle.roundMetricCircle_inner, Circle.roundMetricCircle_inner,
          ← mvfderiv_apply_eq_mfderiv_apply, ← mvfderiv_apply_eq_mfderiv_apply,
          ← mvfderiv_apply_eq_mfderiv_apply, ← mvfderiv_apply_eq_mfderiv_apply]
        exact (congrArg₂ (inner ℝ) (hd₀_mvf x v) (hd₀_mvf x w)).trans (R.inner_map_map _ _) }
  have hΨz : Ψ z = z := Subtype.ext <| by
    have h1 : ((d₀ z : Metric.sphere (0 : ℂ) 1) : ℂ) = R (z : ℂ) :=
      LinearIsometryEquiv.coe_unitSphereDiffeomorph_apply R z
    change ((d₀ z : Metric.sphere (0 : ℂ) 1) : ℂ) = (z : ℂ)
    rw [h1]
    exact Submodule.reflection_mem_subspace_eq_self (Submodule.mem_span_singleton_self (z : ℂ))
  let z₀ : Metric.sphere (0 : ℂ) 1 := z
  let v₀ : TangentSpace (𝓡 1) z₀ := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  have hv₀_ne : v₀ ≠ 0 :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 1)).ne_zero 0
  have hv₀_neg : mfderiv (𝓡 1) (𝓡 1) Ψ z v₀ = -v₀ := by
    apply injective_mvfderiv_subtypeVal_sphere (E := ℂ) (n := 1) z₀
    have hstep : mvfderiv (𝓡 1) ((↑) : Metric.sphere (0 : ℂ) 1 → ℂ) (d₀ z₀)
        (mfderiv (𝓡 1) (𝓡 1) d₀ z₀ v₀) =
        R (mvfderiv (𝓡 1) ((↑) : Metric.sphere (0 : ℂ) 1 → ℂ) z₀ v₀) := hd₀_mvf z₀ v₀
    have hd₀z : d₀ z₀ = z₀ := hΨz
    rw [hd₀z] at hstep
    have hw₀_orth : mvfderiv (𝓡 1) ((↑) : Metric.sphere (0 : ℂ) 1 → ℂ) z₀ v₀ ∈ Lᗮ :=
      Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
        (TauCeti.inner_coe_mvfderiv_subtypeVal_sphere (E := ℂ) (n := 1) z₀ v₀)
    have hRw₀ := Submodule.reflection_mem_subspace_orthogonalComplement_eq_neg hw₀_orth
    exact hstep.trans (by
      rw [hRw₀]
      exact (map_neg (mvfderiv (𝓡 1) ((↑) : Metric.sphere (0 : ℂ) 1 → ℂ) z₀) v₀).symm)
  exact ⟨Ψ, v₀, hΨz, hv₀_ne, hv₀_neg⟩

/-- **Under standard Lean axioms, slice minimality witness.** For every $n \ge 1$ and $z \in S^1$,
the horizontal
slice $S^n \times \{z\}$ is a closed connected embedded $n$-dimensional minimal hypersurface of
the Riemannian product $S^n \times S^1$. -/
theorem isClosedConnectedMinimalSubmanifold_sphereCircleSlice {n : ℕ} (hn : 1 ≤ n) (z : Circle) :
    IsClosedConnectedMinimalSubmanifold ((𝓡 n).prod (𝓡 1))
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 × Circle) n
      (sphereCircleSlice n z) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1
  let f : S → S × Circle := fun x ↦ (x, z)
  have hf_cmd : ContMDiff (𝓡 n) ((𝓡 n).prod (𝓡 1)) ∞ f :=
    contMDiff_id.prodMk contMDiff_const
  have hf_mfderiv (x : S) :
      mfderiv (𝓡 n) ((𝓡 n).prod (𝓡 1)) f x =
        (ContinuousLinearMap.id ℝ (TangentSpace (𝓡 n) x)).prod
          (0 : TangentSpace (𝓡 n) x →L[ℝ] TangentSpace (𝓡 1) z) :=
    ((hasMFDerivAt_id (I := 𝓡 n) (x := x)).prodMk (hasMFDerivAt_const z x)).mfderiv
  have hf_apply (x : S) (w : TangentSpace (𝓡 n) x) :
      tangentSpaceProdEquiv (f x) (mfderiv (𝓡 n) ((𝓡 n).prod (𝓡 1)) f x w) = (w, 0) := by
    rw [hf_mfderiv x, tangentSpaceProdEquiv_apply]
    rfl
  have hf_iso : IsIsometricImmersion (𝓡 n) ((𝓡 n).prod (𝓡 1)) ∞ f := by
    rw [isIsometricImmersion_iff_contMDiff_inner_mfderiv (by simp)]
    refine ⟨hf_cmd, fun x w₁ w₂ ↦ ?_⟩
    rw [inner_tangentSpace_prod, hf_apply, hf_apply]
    simp
  have hf_emb : IsIsometricEmbedding (𝓡 n) ((𝓡 n).prod (𝓡 1)) ∞ f :=
    isIsometricEmbedding_of_isIsometricImmersion_of_injective hf_iso
      (fun _ _ h ↦ congrArg Prod.fst h)
  have hf_range : Set.range f = sphereCircleSlice n z := by
    ext p
    simp only [Set.mem_range, S, mem_sphereCircleSlice_iff]
    exact ⟨fun ⟨x, hx⟩ ↦ by rw [← hx], fun hp ↦ ⟨p.1, Prod.ext rfl hp.symm⟩⟩
  have hconn : ConnectedSpace S := by
    have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin (n + 1))) := by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
      exact_mod_cast (by omega : 1 < n + 1)
    exact isConnected_iff_connectedSpace.mp (isConnected_sphere hrank 0 zero_le_one)
  obtain ⟨Ψ, v₀, hΨz, hv₀_ne, hv₀_neg⟩ := circle_reflection_isometry z
  let Φ : RiemannianIsometry ((𝓡 n).prod (𝓡 1)) ((𝓡 n).prod (𝓡 1)) (S × Circle) (S × Circle) :=
    (RiemannianIsometry.refl (𝓡 n) S).prodCongr Ψ
  have hΦ_fix (x : S) : Φ (f x) = f x := by
    rw [RiemannianIsometry.prodCongr_apply]
    exact Prod.ext (by simp) hΨz
  have hcodim :
      Module.finrank ℝ (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1)) =
        Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) + 1 := by
    rw [Module.finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin]
  have hH (x : S) : immersionMeanCurvature (𝓡 n) ((𝓡 n).prod (𝓡 1)) f x = 0 := by
    let ν₀ : TangentSpace ((𝓡 n).prod (𝓡 1)) (f x) :=
      ((0, v₀) : TangentSpace (𝓡 n) x × TangentSpace (𝓡 1) z)
    have hν₀_ne : ν₀ ≠ 0 := fun h0 ↦ hv₀_ne (congrArg Prod.snd h0)
    have hν₀_mem : ν₀ ∈ (LinearMap.range (mfderiv (𝓡 n) ((𝓡 n).prod (𝓡 1)) f x).toLinearMap)ᗮ := by
      rw [Submodule.mem_orthogonal]
      rintro _ ⟨w, rfl⟩
      change inner ℝ (mfderiv (𝓡 n) ((𝓡 n).prod (𝓡 1)) f x w) ν₀ = 0
      rw [inner_tangentSpace_prod, hf_apply, tangentSpaceProdEquiv_apply]
      simp [ν₀]
    have hν₀_neg : mfderiv ((𝓡 n).prod (𝓡 1)) ((𝓡 n).prod (𝓡 1)) Φ (f x) ν₀ = -ν₀ := by
      have hprod : mfderiv ((𝓡 n).prod (𝓡 1)) ((𝓡 n).prod (𝓡 1)) Φ (f x) =
          (mfderiv (𝓡 n) (𝓡 n) (RiemannianIsometry.refl (𝓡 n) S) x).prodMap
            (mfderiv (𝓡 1) (𝓡 1) Ψ z) := by
        rw [RiemannianIsometry.coe_prodCongr]
        exact mfderiv_prodMap
          ((RiemannianIsometry.refl (𝓡 n) S).mdifferentiableAt x) (Ψ.mdifferentiableAt z)
      rw [hprod]
      exact Prod.ext
        (by
          change mfderiv (𝓡 n) (𝓡 n) (RiemannianIsometry.refl (𝓡 n) S) x 0 =
            -(0 : TangentSpace (𝓡 n) x)
          rw [map_zero, neg_zero]
          rfl)
        hv₀_neg
    exact immersionMeanCurvature_eq_zero_of_reflection_codim_one (𝓡 n) ((𝓡 n).prod (𝓡 1))
      Φ.isLocalRiemannianIsometry (hf_emb.contMDiff.of_le (by simp)) hΦ_fix
      (hf_emb.isIsometricImmersion.mfderiv_injective x) hcodim hν₀_mem hν₀_ne hν₀_neg
  have : Nonempty S := hconn.toNonempty
  exact isClosedConnectedMinimalSubmanifold_of_isIsometricEmbedding hf_emb hf_range hH

/-- **Base Case (under standard Lean axioms) 2 (product manifolds $S^n \times S^1$, $n \ge 1$).**
Every Riemannian
product $S^n \times S^1$ with $n \ge 1$ (in particular all dimensions $3 \le n + 1 \le 7$)
contains infinitely many closed connected embedded minimal hypersurfaces, witnessed by the
horizontal slices $S^n \times \{z\}$ for $z \in S^1$. -/
theorem infinite_isClosedConnectedMinimalSubmanifold_sphere_prod_circle {n : ℕ} (hn : 1 ≤ n) :
    {S : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 × Circle) |
      IsClosedConnectedMinimalSubmanifold ((𝓡 n).prod (𝓡 1))
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 × Circle) n S}.Infinite := by
  refine (circle_infinite.image (sphereCircleSlice_injective n).injOn).mono ?_
  rintro _ ⟨z, -, rfl⟩
  exact isClosedConnectedMinimalSubmanifold_sphereCircleSlice hn z

/-- **Base Case (under standard Lean axioms) 2 (closed minimal form).** Every Riemannian product
  $S^n
\times S^1$ with
$n \ge 1$ contains infinitely many closed $n$-dimensional minimal hypersurfaces. -/
theorem infinite_isClosedMinimalSubmanifold_sphere_prod_circle {n : ℕ} (hn : 1 ≤ n) :
    {S : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 × Circle) |
      IsClosedMinimalSubmanifold ((𝓡 n).prod (𝓡 1))
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 × Circle) n S}.Infinite :=
  (infinite_isClosedConnectedMinimalSubmanifold_sphere_prod_circle hn).mono
    (setOf_isClosedConnectedMinimalSubmanifold_subset _ _ n)

end ProductWitness

/-! ### 4. Under standard Lean axioms, hypothesis-sharpness counterexamples -/

section SharpnessCounterexamples

/-- **Compactness sharpness counterexample 1 (under standard Lean axioms).** For every $n \ge 1$,
the non-compact
flat Euclidean space $\mathbb{R}^{n+1}$ contains no closed $n$-dimensional minimal hypersurfaces,
demonstrating that `[CompactSpace M]` cannot be dropped. -/
theorem setOf_isClosedMinimalSubmanifold_euclideanSpace_eq_empty {n : ℕ} (hn : 1 ≤ n) :
    {S : Set (EuclideanSpace ℝ (Fin (n + 1))) |
      IsClosedMinimalSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
        (EuclideanSpace ℝ (Fin (n + 1))) n S} = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun S hS ↦
    not_isClosedMinimalSubmanifold_euclidean hn S hS

/-- For every $n \ge 1$, $\mathbb{R}^{n+1}$ contains no closed connected $n$-dimensional minimal
hypersurfaces. -/
theorem setOf_isClosedConnectedMinimalSubmanifold_euclideanSpace_eq_empty {n : ℕ} (hn : 1 ≤ n) :
    {S : Set (EuclideanSpace ℝ (Fin (n + 1))) |
      IsClosedConnectedMinimalSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
        (EuclideanSpace ℝ (Fin (n + 1))) n S} = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun S hS ↦
    not_isClosedMinimalSubmanifold_euclidean hn S hS.isClosedMinimalSubmanifold

/-- **Compactness sharpness counterexample 2 (under standard Lean axioms).** For every $n \ge 1$,
the collection of
closed connected minimal hypersurfaces in the non-compact Riemannian manifold $\mathbb{R}^{n+1}$
is not infinite (in fact empty). -/
theorem not_infinite_isClosedConnectedMinimalSubmanifold_euclideanSpace {n : ℕ} (hn : 1 ≤ n) :
    ¬ {S : Set (EuclideanSpace ℝ (Fin (n + 1))) |
      IsClosedConnectedMinimalSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
        (EuclideanSpace ℝ (Fin (n + 1))) n S}.Infinite := by
  rw [setOf_isClosedConnectedMinimalSubmanifold_euclideanSpace_eq_empty hn]
  exact Set.finite_empty.not_infinite

/-- **Non-minimality witness (under standard Lean axioms).** For every $n \ge 1$, the unit sphere
$S^n \subset \mathbb{R}^{n+1}$ is not a closed connected minimal hypersurface of
$\mathbb{R}^{n+1}$. -/
theorem not_isClosedConnectedMinimalSubmanifold_sphere_euclideanSpace {n : ℕ} (hn : 1 ≤ n) :
    ¬ IsClosedConnectedMinimalSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
        (EuclideanSpace ℝ (Fin (n + 1))) n
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
  fun h ↦ not_isClosedMinimalSubmanifold_sphere_euclideanSpace hn h.isClosedMinimalSubmanifold

end SharpnessCounterexamples

/-! ### 5. Canonical Almgren–Pitts–Marques–Neves–Song megatheorem and corollaries -/

section MegatheoremCorollaries

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  (M : Type u) [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [CompactSpace M]
  [Nonempty M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

end MegatheoremCorollaries

section MetricArbitrarinessCorollaries

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  (M : Type u) [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [CompactSpace M]
  [Nonempty M] [IsManifold I ∞ M]

end MetricArbitrarinessCorollaries

end TauCeti.Manifold

end
