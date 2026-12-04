module

public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Group.Pointwise
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.LinearAlgebra.Prod

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Topology.Instances.Int

/-!
# Cut-and-Project Schemes, Candidate Sets, and Uniform Discreteness

Foundational Euclidean and linear-algebraic infrastructure for cut-and-project schemes from
$\mathbb{R}^N$ to physical space $\mathbb{R}^d$ and internal space $\mathbb{R}^k$ equipped with
supremum norms.

## Main definitions

* `PaperLib.EuclideanGeometry.CutAndProjectScheme`: a cut-and-project scheme $(p, \kappa, W)$
  from $\mathbb{R}^N$ to physical space $\mathbb{R}^d$ and internal space $\mathbb{R}^k$.
* `PaperLib.EuclideanGeometry.CutAndProjectScheme.intLattice`: canonical isometric embedding
  $\mathbb{Z}^N \hookrightarrow \mathbb{R}^N$.
* `PaperLib.EuclideanGeometry.CutAndProjectScheme.pointSet`: the cut-and-project point set
  $\Gamma(W) = \{ p(z) \mid z \in \mathbb{Z}^N,\; \kappa(z) \in W \} \subseteq \mathbb{R}^d$.
* `PaperLib.EuclideanGeometry.localPatch`: the translated scale-$L$ local patch around a point.
* `PaperLib.EuclideanGeometry.HasFiniteLocalComplexity`: finite local complexity for subsets of
  $\mathbb{R}^d$.
* `PaperLib.EuclideanGeometry.CutAndProjectScheme.candidateSet`: the candidate lattice difference
  set $V_L \subseteq \mathbb{Z}^N$ at scale $L$.

## Main results

* `PaperLib.EuclideanGeometry.CutAndProjectScheme.isometry_intLattice`: the lattice embedding
  $\mathbb{Z}^N \hookrightarrow \mathbb{R}^N$ is an isometry.
* `PaperLib.EuclideanGeometry.CutAndProjectScheme.existsUnique_preimage`: uniqueness of lattice
  preimages when the physical projection is injective on $\mathbb{Z}^N$.
* `PaperLib.EuclideanGeometry.CutAndProjectScheme.finite_candidateSet`: finiteness of the
  candidate set $V_L$ whenever $(p, \kappa)$ has trivial kernel and $W$ is bounded.
* `PaperLib.EuclideanGeometry.CutAndProjectScheme.uniformlyDiscrete`: uniform discreteness of
  $\Gamma(W)$ whenever $(p, \kappa)$ has trivial kernel and $W$ is bounded.

## References

* M. Baake and U. Grimm, *Aperiodic Order*, Vol. 1, Encyclopedia of Mathematics and its
  Applications 149, Cambridge University Press, 2013, DOI: `10.1017/cbo9781139025256`.
* Y. Meyer, *Algebraic Numbers and Harmonic Analysis*, North-Holland Mathematical Library 2,
  North-Holland, 1972, DOI: `10.1016/s0924-6509(08)x7032-1`.
* R. V. Moody, *Meyer Sets and Their Duals*, in *The Mathematics of Long-Range Aperiodic Order*,
  Springer, 1997, pp. 403–441, DOI: `10.1007/978-94-015-8784-6_16`.
* J. C. Lagarias, *Geometric Models for Quasicrystals I. Delone Sets of Finite Type*,
  Discrete Comput. Geom. 21 (1999), 161–191, DOI: `10.1007/pl00009413`.
-/

public section

noncomputable section

open scoped Pointwise

namespace PaperLib.EuclideanGeometry

/-- A cut-and-project scheme of physical dimension `d` and internal dimension `k` from `ℝ^N`,
consisting of a physical projection `physProj`, an internal projection `intProj`, and an
acceptance window `window`. -/
@[ext]
structure CutAndProjectScheme (N d k : ℕ) where
  /-- Physical projection `p : ℝ^N →ₗ[ℝ] ℝ^d`. -/
  physProj : (Fin N → ℝ) →ₗ[ℝ] (Fin d → ℝ)
  /-- Internal projection `κ : ℝ^N →ₗ[ℝ] ℝ^k`. -/
  intProj : (Fin N → ℝ) →ₗ[ℝ] (Fin k → ℝ)
  /-- Acceptance window `W ⊆ ℝ^k`. -/
  window : Set (Fin k → ℝ)

/-- Canonical embedding of the integer lattice `ℤ^N` into `ℝ^N`. -/
def CutAndProjectScheme.intLattice {N : ℕ} (z : Fin N → ℤ) : Fin N → ℝ :=
  fun i ↦ (z i : ℝ)

/-- Coordinate evaluation of `CutAndProjectScheme.intLattice`. -/
@[simp]
theorem CutAndProjectScheme.intLattice_apply {N : ℕ} (z : Fin N → ℤ) (i : Fin N) :
    CutAndProjectScheme.intLattice z i = (z i : ℝ) := by rfl

/-- `CutAndProjectScheme.intLattice` sends `0` to `0`. -/
@[simp]
theorem CutAndProjectScheme.intLattice_zero {N : ℕ} :
    CutAndProjectScheme.intLattice (0 : Fin N → ℤ) = 0 := by
  ext i
  simp

/-- `CutAndProjectScheme.intLattice` preserves addition. -/
@[simp]
theorem CutAndProjectScheme.intLattice_add {N : ℕ} (z₁ z₂ : Fin N → ℤ) :
    CutAndProjectScheme.intLattice (z₁ + z₂) =
      CutAndProjectScheme.intLattice z₁ + CutAndProjectScheme.intLattice z₂ := by
  ext i
  simp

/-- `CutAndProjectScheme.intLattice` preserves subtraction. -/
@[simp]
theorem CutAndProjectScheme.intLattice_sub {N : ℕ} (z₁ z₂ : Fin N → ℤ) :
    CutAndProjectScheme.intLattice (z₁ - z₂) =
      CutAndProjectScheme.intLattice z₁ - CutAndProjectScheme.intLattice z₂ := by
  ext i
  simp

/-- `CutAndProjectScheme.intLattice` preserves negation. -/
@[simp]
theorem CutAndProjectScheme.intLattice_neg {N : ℕ} (z : Fin N → ℤ) :
    CutAndProjectScheme.intLattice (-z) = -CutAndProjectScheme.intLattice z := by
  ext i
  simp

/-- `CutAndProjectScheme.intLattice` preserves integer scalar multiplication. -/
theorem CutAndProjectScheme.intLattice_zsmul {N : ℕ} (n : ℤ) (z : Fin N → ℤ) :
    CutAndProjectScheme.intLattice (n • z) = (n : ℝ) • CutAndProjectScheme.intLattice z := by
  ext i
  simp

/-- `CutAndProjectScheme.intLattice` is injective. -/
theorem CutAndProjectScheme.intLattice_injective {N : ℕ} :
    Function.Injective (CutAndProjectScheme.intLattice (N := N)) := by
  intro z₁ z₂ h
  ext i
  exact Int.cast_injective (congr_fun h i)

/-- Injectivity equivalence for `CutAndProjectScheme.intLattice`. -/
@[simp]
theorem CutAndProjectScheme.intLattice_inj {N : ℕ} {z₁ z₂ : Fin N → ℤ} :
    CutAndProjectScheme.intLattice z₁ = CutAndProjectScheme.intLattice z₂ ↔ z₁ = z₂ :=
  CutAndProjectScheme.intLattice_injective.eq_iff

/-- `CutAndProjectScheme.intLattice` preserves distances. -/
@[simp]
theorem CutAndProjectScheme.dist_intLattice {N : ℕ} (z₁ z₂ : Fin N → ℤ) :
    dist (CutAndProjectScheme.intLattice z₁) (CutAndProjectScheme.intLattice z₂) =
      dist z₁ z₂ := by rfl

/-- `CutAndProjectScheme.intLattice` is an isometry from `ℤ^N` to `ℝ^N`. -/
theorem CutAndProjectScheme.isometry_intLattice {N : ℕ} :
    Isometry (CutAndProjectScheme.intLattice (N := N)) :=
  Isometry.of_dist_eq CutAndProjectScheme.dist_intLattice

/-- The cut-and-project point set `Γ(W) ⊆ ℝ^d` associated with `S`. -/
def CutAndProjectScheme.pointSet {N d k : ℕ} (S : CutAndProjectScheme N d k) :
    Set (Fin d → ℝ) :=
  { x | ∃ z : Fin N → ℤ, S.intProj (CutAndProjectScheme.intLattice z) ∈ S.window ∧
    S.physProj (CutAndProjectScheme.intLattice z) = x }

/-- Membership characterization for `CutAndProjectScheme.pointSet`. -/
@[grind =]
theorem CutAndProjectScheme.mem_pointSet_iff {N d k : ℕ} (S : CutAndProjectScheme N d k)
    (x : Fin d → ℝ) :
    x ∈ S.pointSet ↔
      ∃ z : Fin N → ℤ, S.intProj (CutAndProjectScheme.intLattice z) ∈ S.window ∧
        S.physProj (CutAndProjectScheme.intLattice z) = x := Iff.rfl

/-- Every lattice point whose internal projection lies in `S.window` projects into `S.pointSet`. -/
theorem CutAndProjectScheme.physProj_intLattice_mem_pointSet {N d k : ℕ}
    (S : CutAndProjectScheme N d k) {z : Fin N → ℤ}
    (hz : S.intProj (CutAndProjectScheme.intLattice z) ∈ S.window) :
    S.physProj (CutAndProjectScheme.intLattice z) ∈ S.pointSet :=
  ⟨z, hz, rfl⟩

/-- If `S.physProj` is injective on `ℤ^N`, then every point of `S.pointSet` admits a unique
lattice preimage whose internal projection lies in `S.window`. -/
theorem CutAndProjectScheme.existsUnique_preimage {N d k : ℕ}
    (S : CutAndProjectScheme N d k)
    (hinj : ∀ z : Fin N → ℤ, S.physProj (CutAndProjectScheme.intLattice z) = 0 → z = 0)
    {x : Fin d → ℝ} (hx : x ∈ S.pointSet) :
    ∃! z : Fin N → ℤ, S.intProj (CutAndProjectScheme.intLattice z) ∈ S.window ∧
      S.physProj (CutAndProjectScheme.intLattice z) = x := by
  rcases hx with ⟨z, hzW, hzp⟩
  refine ⟨z, ⟨hzW, hzp⟩, fun z' ⟨_, hz'p⟩ ↦ ?_⟩
  rw [← sub_eq_zero]
  apply hinj (z' - z)
  rw [CutAndProjectScheme.intLattice_sub, map_sub, hz'p, hzp, sub_self]

/-- The local patch of scale `L` around `x` in `Γ ⊆ ℝ^d`, translated to the origin. -/
def localPatch {d : ℕ} (Γ : Set (Fin d → ℝ)) (L : ℝ) (x : Fin d → ℝ) :
    Set (Fin d → ℝ) :=
  { y | x + y ∈ Γ ∩ Metric.ball x L }

/-- Membership characterization for `localPatch` in the supremum norm. -/
@[grind =]
theorem mem_localPatch_iff {d : ℕ} {Γ : Set (Fin d → ℝ)} {L : ℝ} {x y : Fin d → ℝ} :
    y ∈ localPatch Γ L x ↔ x + y ∈ Γ ∧ ‖y‖ < L := by
  rw [localPatch, Set.mem_ofPred_eq, Set.mem_inter_iff, Metric.mem_ball,
    dist_eq_norm, add_sub_cancel_left]

/-- Every local patch of scale `L` is contained in the open ball `Metric.ball 0 L`. -/
@[simp]
theorem localPatch_subset_ball {d : ℕ} (Γ : Set (Fin d → ℝ)) (L : ℝ) (x : Fin d → ℝ) :
    localPatch Γ L x ⊆ Metric.ball 0 L := by
  intro y hy
  rw [mem_localPatch_iff] at hy
  exact mem_ball_zero_iff.mpr hy.2

/-- A subset `Γ ⊆ ℝ^d` has finite local complexity if for every `L > 0`, the collection of
translated local patches `{ localPatch Γ L x | x ∈ Γ }` is finite. -/
def HasFiniteLocalComplexity {d : ℕ} (Γ : Set (Fin d → ℝ)) : Prop :=
  ∀ L : ℝ, 0 < L → (localPatch Γ L '' Γ).Finite

/-- Equivalence characterization for `HasFiniteLocalComplexity`. -/
@[grind =]
theorem hasFiniteLocalComplexity_iff {d : ℕ} {Γ : Set (Fin d → ℝ)} :
    HasFiniteLocalComplexity Γ ↔ ∀ L : ℝ, 0 < L → (localPatch Γ L '' Γ).Finite :=
  Iff.rfl

/-- The candidate lattice difference set `V_L ⊆ ℤ^N` at scale `L` for `S`. -/
def CutAndProjectScheme.candidateSet {N d k : ℕ} (S : CutAndProjectScheme N d k) (L : ℝ) :
    Set (Fin N → ℤ) :=
  { v | S.physProj (CutAndProjectScheme.intLattice v) ∈ Metric.ball 0 L ∧
    S.intProj (CutAndProjectScheme.intLattice v) ∈ S.window - S.window }

/-- Membership characterization for `CutAndProjectScheme.candidateSet`. -/
@[grind =]
theorem CutAndProjectScheme.mem_candidateSet_iff {N d k : ℕ}
    (S : CutAndProjectScheme N d k) (L : ℝ) (v : Fin N → ℤ) :
    v ∈ S.candidateSet L ↔
      S.physProj (CutAndProjectScheme.intLattice v) ∈ Metric.ball 0 L ∧
        S.intProj (CutAndProjectScheme.intLattice v) ∈ S.window - S.window := Iff.rfl

private lemma finite_preimage_prod_intLattice {N d k : ℕ} (S : CutAndProjectScheme N d k)
    (hker : LinearMap.ker (S.physProj.prod S.intProj) = ⊥)
    {B : Set ((Fin d → ℝ) × (Fin k → ℝ))} (hB : Bornology.IsBounded B) :
    { v : Fin N → ℤ |
      (S.physProj (CutAndProjectScheme.intLattice v),
        S.intProj (CutAndProjectScheme.intLattice v)) ∈ B }.Finite := by
  let Φ : (Fin N → ℝ) →ₗ[ℝ] (Fin d → ℝ) × (Fin k → ℝ) := S.physProj.prod S.intProj
  let Ψ : (Fin d → ℝ) × (Fin k → ℝ) →L[ℝ] (Fin N → ℝ) := Φ.leftInverse.toContinuousLinearMap
  obtain ⟨C, hC⟩ := hB.exists_norm_le
  have hsub :
      { v : Fin N → ℤ |
        (S.physProj (CutAndProjectScheme.intLattice v),
          S.intProj (CutAndProjectScheme.intLattice v)) ∈ B } ⊆
        Metric.closedBall (0 : Fin N → ℤ) (‖Ψ‖ * C) := by
    intro v hv
    rw [Metric.mem_closedBall, ← CutAndProjectScheme.dist_intLattice v 0,
      CutAndProjectScheme.intLattice_zero, dist_zero_right]
    have hinv : Ψ (Φ (CutAndProjectScheme.intLattice v)) = CutAndProjectScheme.intLattice v :=
      LinearMap.leftInverse_apply_of_inj hker (CutAndProjectScheme.intLattice v)
    rw [← hinv]
    exact (Ψ.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hC _ hv) (norm_nonneg Ψ))
  exact (isCompact_closedBall (0 : Fin N → ℤ) (‖Ψ‖ * C)).finite
    DiscreteTopology.isDiscrete |>.subset hsub

/-- If the combined linear map `z ↦ (S.physProj z, S.intProj z)` is injective and `S.window`
is bounded, then `S.candidateSet L` is finite for every `L : ℝ`. -/
theorem CutAndProjectScheme.finite_candidateSet {N d k : ℕ}
    (S : CutAndProjectScheme N d k)
    (hker : LinearMap.ker (S.physProj.prod S.intProj) = ⊥)
    (hW : Bornology.IsBounded S.window) (L : ℝ) :
    (S.candidateSet L).Finite := by
  have hB : Bornology.IsBounded (Metric.ball (0 : Fin d → ℝ) L ×ˢ (S.window - S.window)) :=
    (Metric.isBounded_ball (x := (0 : Fin d → ℝ)) (r := L)).prod (hW.sub hW)
  convert finite_preimage_prod_intLattice S hker hB using 1
  ext v
  simp [CutAndProjectScheme.mem_candidateSet_iff]

/-- If the combined linear map `z ↦ (S.physProj z, S.intProj z)` is injective and `S.window`
is bounded, then `S.pointSet` is uniformly discrete. -/
theorem CutAndProjectScheme.uniformlyDiscrete {N d k : ℕ}
    (S : CutAndProjectScheme N d k)
    (hker : LinearMap.ker (S.physProj.prod S.intProj) = ⊥)
    (hW : Bornology.IsBounded S.window) :
    ∃ ρ > 0, ∀ x ∈ S.pointSet, ∀ y ∈ S.pointSet, x ≠ y → ρ ≤ ‖x - y‖ := by
  classical
  have hB : Bornology.IsBounded
      (Metric.closedBall (0 : Fin d → ℝ) 1 ×ˢ (S.window - S.window)) :=
    (Metric.isBounded_closedBall (x := (0 : Fin d → ℝ)) (r := 1)).prod (hW.sub hW)
  have hfin : { v : Fin N → ℤ | S.physProj (CutAndProjectScheme.intLattice v) ≠ 0 ∧
      S.physProj (CutAndProjectScheme.intLattice v) ∈ Metric.closedBall 0 1 ∧
      S.intProj (CutAndProjectScheme.intLattice v) ∈ S.window - S.window }.Finite := by
    refine (finite_preimage_prod_intLattice S hker hB).subset fun v hv ↦ ?_
    exact ⟨hv.2.1, hv.2.2⟩
  let s : Finset (Fin N → ℤ) := hfin.toFinset
  let imgs : Finset ℝ := s.image (fun v ↦ ‖S.physProj (CutAndProjectScheme.intLattice v)‖)
  by_cases himgs : imgs.Nonempty
  · let m : ℝ := imgs.min' himgs
    have hm_mem : m ∈ imgs := Finset.min'_mem imgs himgs
    rw [Finset.mem_image] at hm_mem
    rcases hm_mem with ⟨v₀, hv₀_mem, hv₀_norm⟩
    have hv₀_ne : S.physProj (CutAndProjectScheme.intLattice v₀) ≠ 0 :=
      ((hfin.mem_toFinset).mp hv₀_mem).1
    have hm_pos : 0 < m := hv₀_norm ▸ norm_pos_iff.mpr hv₀_ne
    refine ⟨min (1 : ℝ) m, lt_min zero_lt_one hm_pos, fun x hx y hy hxy ↦ ?_⟩
    rcases hx with ⟨z₁, hz₁W, rfl⟩
    rcases hy with ⟨z₂, hz₂W, rfl⟩
    let v : Fin N → ℤ := z₁ - z₂
    have hvp : S.physProj (CutAndProjectScheme.intLattice v) =
        S.physProj (CutAndProjectScheme.intLattice z₁) -
          S.physProj (CutAndProjectScheme.intLattice z₂) := by
      rw [CutAndProjectScheme.intLattice_sub, map_sub]
    rw [← hvp]
    by_cases hle : ‖S.physProj (CutAndProjectScheme.intLattice v)‖ ≤ 1
    · have hv_mem : v ∈ s := by
        rw [hfin.mem_toFinset]
        refine ⟨?_, mem_closedBall_zero_iff.mpr hle, ?_⟩
        · rw [hvp]
          exact sub_ne_zero.mpr hxy
        · rw [CutAndProjectScheme.intLattice_sub, map_sub]
          exact Set.sub_mem_sub hz₁W hz₂W
      exact (min_le_right (1 : ℝ) m).trans
        (Finset.min'_le imgs _ (Finset.mem_image_of_mem _ hv_mem))
    · exact (min_le_left (1 : ℝ) m).trans (not_le.mp hle).le
  · refine ⟨1, zero_lt_one, fun x hx y hy hxy ↦ ?_⟩
    rcases hx with ⟨z₁, hz₁W, rfl⟩
    rcases hy with ⟨z₂, hz₂W, rfl⟩
    let v : Fin N → ℤ := z₁ - z₂
    have hvp : S.physProj (CutAndProjectScheme.intLattice v) =
        S.physProj (CutAndProjectScheme.intLattice z₁) -
          S.physProj (CutAndProjectScheme.intLattice z₂) := by
      rw [CutAndProjectScheme.intLattice_sub, map_sub]
    rw [← hvp]
    by_contra! hlt
    have hv_mem : v ∈ s := by
      rw [hfin.mem_toFinset]
      refine ⟨?_, mem_closedBall_zero_iff.mpr hlt.le, ?_⟩
      · rw [hvp]
        exact sub_ne_zero.mpr hxy
      · rw [CutAndProjectScheme.intLattice_sub, map_sub]
        exact Set.sub_mem_sub hz₁W hz₂W
    exact himgs ⟨_, Finset.mem_image_of_mem _ hv_mem⟩

end PaperLib.EuclideanGeometry

end
