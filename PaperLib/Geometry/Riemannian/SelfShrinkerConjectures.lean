/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.SelfShrinker
public import TauCeti.Geometry.Manifold.Riemannian.Basic

import PaperLib.Geometry.Riemannian.CodimOneGauss
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Sum
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Inner
import TauCeti.Geometry.Manifold.Riemannian.Distance
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace
import TauCeti.Geometry.Manifold.VectorField.Regularity
import TauCeti.Geometry.Sphere.Connected

/-!
# Squared Norm of the Second Fundamental Form and the Cheng–Wei Self-Shrinker Conjecture

Canonical Riemannian predicates and open-conjecture formulation for complete self-shrinking
hypersurfaces $X : M^n \to \mathbb{R}^{n+1}$ with constant squared norm of the second fundamental
form, proved under standard Lean axioms:

1. `SelfShrinker.sffNormSq`: intrinsic basis-independent squared Hilbert–Schmidt norm
   $|A|^2 = \sum_{i,j} \|\mathrm{II}(e_i, e_j)\|^2$ of the manifold second fundamental form.
2. `SelfShrinker.cylinderSet`: standard self-shrinker model hypersurfaces in $\mathbb{R}^{n+1}$,
   comprising the coordinate hyperplane $\mathbb{R}^n \times \{0\}$ (`k = 0`) and the round
   cylinders $\mathbb{S}^k(\sqrt{k}) \times \mathbb{R}^{n-k}$ (`1 ≤ k ≤ n`).
3. `SelfShrinker.ChengWeiConjectureInDim`, `SelfShrinker.ChengWeiConjecture`: universe-polymorphic
   `Prop` predicates formulating the Cheng–Wei classification conjecture for complete immersed
   self-shrinking hypersurfaces with constant $|A|^2$.
4. Infinite-family positive witnesses for coordinate hyperplanes (`n ≥ 0`) and round spheres
   $\mathbb{S}^n(\sqrt{n})$ (`n ≥ 1`), together with an off-origin hyperplane negative witness.

## Main declarations

- `SelfShrinker.sffNormSq`, `SelfShrinker.sffNormSq_def`, `SelfShrinker.sffNormSq_nonneg`,
  `SelfShrinker.sffNormSq_eq_sum`, `SelfShrinker.sffNormSq_eq_sum_scalar_sq`.
- `SelfShrinker.cylinderSet`, `SelfShrinker.cylinderSet_def`, `SelfShrinker.cylinderSet_zero`,
  `SelfShrinker.cylinderSet_of_pos_le`, `SelfShrinker.cylinderSet_of_gt`,
  `SelfShrinker.mem_cylinderSet_of_pos_le_iff`, `SelfShrinker.cylinderSet_self`.
- `SelfShrinker.ChengWeiConjectureInDim`, `SelfShrinker.chengWeiConjectureInDim_def`,
  `SelfShrinker.chengWeiConjectureInDim_iff`, `SelfShrinker.ChengWeiConjecture`,
  `SelfShrinker.chengWeiConjecture_def`, `SelfShrinker.chengWeiConjecture_iff`.
- `SelfShrinker.isSelfShrinker_euclideanSpaceIncl_succ`,
  `SelfShrinker.sffNormSq_euclideanSpaceIncl_succ`,
  `SelfShrinker.not_isSelfShrinker_euclideanSpaceIncl_succ_add_single`,
  `SelfShrinker.isSelfShrinker_radiusSphereIncl`,
  `SelfShrinker.sffNormSq_radiusSphereIncl`,
  `SelfShrinker.exists_complete_connected_radiusSphere_selfShrinker`.
-/

public section

open Bundle CovariantDerivative FiberBundle Function Manifold Metric Module Set
open PaperLib.Geometry.Riemannian
open scoped Bundle ContDiff EuclideanSpace InnerProductSpace Manifold TauCeti Topology

noncomputable section

namespace SelfShrinker

universe u

/-! ### 1. Basis-independent squared norm of the second fundamental form -/

section SecondFundamentalFormNormSq

variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 n) x)]
  [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M ↦ TangentSpace (𝓡 n) x)]

variable (n) in
/-- Intrinsic squared Hilbert–Schmidt norm `|II|² = ∑ i, ∑ j, ‖II_p(e_i, e_j)‖²` of the manifold
second fundamental form for a map `x : M → EuclideanSpace ℝ (Fin (n + 1))`. -/
def sffNormSq (x : M → EuclideanSpace ℝ (Fin (n + 1))) (p : M) : ℝ :=
  let b := stdOrthonormalBasis ℝ (TangentSpace (𝓡 n) p)
  ∑ i, ∑ j, ‖manifoldSecondFundamentalForm (𝓡 n) x p (b i) (b j)‖ ^ 2

/-- Definitional unfolding of `SelfShrinker.sffNormSq`. -/
theorem sffNormSq_def (x : M → EuclideanSpace ℝ (Fin (n + 1))) (p : M) :
    sffNormSq n x p =
      ∑ i, ∑ j,
        ‖manifoldSecondFundamentalForm (𝓡 n) x p
          (stdOrthonormalBasis ℝ (TangentSpace (𝓡 n) p) i)
          (stdOrthonormalBasis ℝ (TangentSpace (𝓡 n) p) j)‖ ^ 2 := by
  rfl

/-- `SelfShrinker.sffNormSq` is always nonnegative. -/
theorem sffNormSq_nonneg (x : M → EuclideanSpace ℝ (Fin (n + 1))) (p : M) :
    0 ≤ sffNormSq n x p := by
  rw [sffNormSq_def]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

private theorem sum_norm_sq_linearMap_eq
    {W F : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (b : OrthonormalBasis ι₁ ℝ W) (c : OrthonormalBasis ι₂ ℝ W) (L : W →ₗ[ℝ] F) :
    ∑ i, ‖L (b i)‖ ^ 2 = ∑ k, ‖L (c k)‖ ^ 2 := by
  classical
  have hrep (i : ι₁) : L (b i) = ∑ k, inner ℝ (c k) (b i) • L (c k) := by
    conv_lhs => rw [← c.sum_repr' (b i)]
    simp only [map_sum, map_smul]
  have hinner (i : ι₁) : ‖L (b i)‖ ^ 2 =
      ∑ k, ∑ l, (inner ℝ (c k) (b i) * inner ℝ (c l) (b i)) *
        inner ℝ (L (c k)) (L (c l)) := by
    rw [← real_inner_self_eq_norm_sq, hrep i, sum_inner]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [real_inner_smul_left, real_inner_smul_right]
    ring
  calc ∑ i, ‖L (b i)‖ ^ 2
      = ∑ i, ∑ k, ∑ l, (inner ℝ (c k) (b i) * inner ℝ (c l) (b i)) *
          inner ℝ (L (c k)) (L (c l)) := Finset.sum_congr rfl fun i _ ↦ hinner i
    _ = ∑ k, ∑ l, (∑ i, inner ℝ (b i) (c k) * inner ℝ (c l) (b i)) *
          inner ℝ (L (c k)) (L (c l)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_comm (c k) (b i)]
    _ = ∑ k, ∑ l, inner ℝ (c l) (c k) * inner ℝ (L (c k)) (L (c l)) := by
        refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
        congr 1
        simpa only [mul_comm (inner ℝ (c l) (b _))] using b.sum_inner_mul_inner (c l) (c k)
    _ = ∑ k, ‖L (c k)‖ ^ 2 := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.sum_eq_single k]
        · rw [real_inner_self_eq_norm_sq, c.orthonormal.1 k, one_pow, one_mul,
            real_inner_self_eq_norm_sq]
        · intro l _ hlk; rw [c.orthonormal.2 hlk, zero_mul]
        · intro hk; exact (hk (Finset.mem_univ k)).elim

/-- **Basis independence of `SelfShrinker.sffNormSq`**: for any map `x : M → ℝ^{n+1}` and any
orthonormal basis `c` of `T_p M`, `sffNormSq n x p = ∑ i, ∑ j, ‖II_p(c i, c j)‖²`. -/
theorem sffNormSq_eq_sum {ι : Type*} [Fintype ι]
    {x : M → EuclideanSpace ℝ (Fin (n + 1))} {p : M}
    (c : OrthonormalBasis ι ℝ (TangentSpace (𝓡 n) p)) :
    sffNormSq n x p = ∑ i, ∑ j, ‖manifoldSecondFundamentalForm (𝓡 n) x p (c i) (c j)‖ ^ 2 := by
  let b := stdOrthonormalBasis ℝ (TangentSpace (𝓡 n) p)
  let B := manifoldSecondFundamentalForm (𝓡 n) x p
  rw [sffNormSq_def]
  calc ∑ i, ∑ j, ‖B (b i) (b j)‖ ^ 2
      = ∑ i, ∑ l, ‖B (b i) (c l)‖ ^ 2 :=
        Finset.sum_congr rfl fun i _ ↦ sum_norm_sq_linearMap_eq b c (B (b i))
    _ = ∑ l, ∑ i, ‖B (b i) (c l)‖ ^ 2 := Finset.sum_comm
    _ = ∑ l, ∑ k, ‖B (c k) (c l)‖ ^ 2 :=
        Finset.sum_congr rfl fun l _ ↦ sum_norm_sq_linearMap_eq b c (B.flip (c l))
    _ = ∑ k, ∑ l, ‖B (c k) (c l)‖ ^ 2 := Finset.sum_comm

/-- In codimension one for a smooth isometric immersion `x : M → ℝ^{n+1}` with unit normal `ξ` at
`p`, `sffNormSq n x p = ∑ i, ∑ j, ⟪II_p(c i, c j), ξ⟫²` for any orthonormal basis `c` of `T_p M`.
-/
theorem sffNormSq_eq_sum_scalar_sq {ι : Type*} [Fintype ι]
    {x : M → EuclideanSpace ℝ (Fin (n + 1))} {p : M}
    (hx : IsIsometricImmersion (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) ∞ x)
    {ξ : EuclideanSpace ℝ (Fin (n + 1))}
    (hξ_mem : ξ ∈ (LinearMap.range (mvfderiv (𝓡 n) x p).toLinearMap)ᗮ)
    (hξ_norm : ‖ξ‖ = 1) (c : OrthonormalBasis ι ℝ (TangentSpace (𝓡 n) p)) :
    sffNormSq n x p =
      ∑ i, ∑ j, (inner ℝ (manifoldSecondFundamentalForm (𝓡 n) x p (c i) (c j)) ξ) ^ 2 := by
  have hf : ContMDiffAt (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) 2 x p :=
    (hx.contMDiff.of_le (by simp)).contMDiffAt
  have hg : ∀ y (v w : TangentSpace (𝓡 n) y),
      inner ℝ v w = inner ℝ (mvfderiv (𝓡 n) x y v) (mvfderiv (𝓡 n) x y w) := fun y v w ↦ by
    rw [← PaperLib.Geometry.Riemannian.inner_mfderiv_eq_inner_mvfderiv, hx.inner_mfderiv]
  have hdim_orth :
      Module.finrank ℝ (LinearMap.range (mvfderiv (𝓡 n) x p).toLinearMap)ᗮ = 1 := by
    have hsum := Submodule.finrank_add_finrank_orthogonal
      (LinearMap.range (mvfderiv (𝓡 n) x p).toLinearMap)
    have hrange :
        Module.finrank ℝ (LinearMap.range (mvfderiv (𝓡 n) x p).toLinearMap) = n := by
      have hinj_lin : Injective (mvfderiv (𝓡 n) x p).toLinearMap := fun v w hvw ↦
        sub_eq_zero.mp <| norm_eq_zero.mp <| by
          have hnu : ‖mvfderiv (𝓡 n) x p (v - w)‖ = ‖v - w‖ := by
            rw [← PaperLib.Geometry.Riemannian.norm_mfderiv_eq_norm_mvfderiv, hx.norm_mfderiv]
          have h0 : mvfderiv (𝓡 n) x p (v - w) = 0 := by
            rw [map_sub]; exact sub_eq_zero.mpr hvw
          rw [← hnu, h0, norm_zero]
      rw [LinearMap.finrank_range_of_inj hinj_lin]
      exact (TauCeti.finrank_tangentSpace (I := 𝓡 n) (x := p)).trans
        (finrank_euclideanSpace_fin (𝕜 := ℝ))
    rw [hrange, finrank_euclideanSpace_fin] at hsum
    omega
  rw [sffNormSq_eq_sum c]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have horth_ii :
      manifoldSecondFundamentalForm (𝓡 n) x p (c i) (c j) ∈
        (LinearMap.range (mvfderiv (𝓡 n) x p).toLinearMap)ᗮ :=
    manifoldSecondFundamentalForm_mem_orthogonal hf hg (c i) (c j)
  have heq := TauCeti.Manifold.eq_inner_smul_of_finrank_orthogonal_eq_one hdim_orth
    hξ_mem hξ_norm horth_ii
  conv_lhs => rw [heq, norm_smul, Real.norm_eq_abs, hξ_norm, mul_one, sq_abs]

end SecondFundamentalFormNormSq

/-! ### 2. Model self-shrinker cylinders and the Cheng–Wei conjecture -/

section ConjectureDefs

/-- Standard self-shrinker model hypersurface in `EuclideanSpace ℝ (Fin (n + 1))`:
- for `k = 0`: the coordinate hyperplane `Set.range (euclideanSpaceIncl n (n + 1))`;
- for `1 ≤ k ≤ n`: the cylinder `S^k(√k) × ℝ^{n - k}` defined by
  `∑ i, (if i.1 ≤ k then x i ^ 2 else 0) = k`;
- for `k > n`: `∅`. -/
def cylinderSet (n k : ℕ) : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
  if k = 0 then Set.range (PaperLib.Geometry.Riemannian.euclideanSpaceIncl n (n + 1))
  else if k ≤ n then {x | ∑ i : Fin (n + 1), (if i.1 ≤ k then x i ^ 2 else 0) = (k : ℝ)}
  else ∅

/-- Definitional unfolding of `SelfShrinker.cylinderSet`. -/
theorem cylinderSet_def (n k : ℕ) :
    cylinderSet n k =
      if k = 0 then Set.range (PaperLib.Geometry.Riemannian.euclideanSpaceIncl n (n + 1))
      else if k ≤ n then {x | ∑ i : Fin (n + 1), (if i.1 ≤ k then x i ^ 2 else 0) = (k : ℝ)}
      else ∅ := by
  rfl

/-- Characterization of `SelfShrinker.cylinderSet n 0` as the coordinate hyperplane. -/
@[simp, grind =]
theorem cylinderSet_zero (n : ℕ) :
    cylinderSet n 0 = Set.range (PaperLib.Geometry.Riemannian.euclideanSpaceIncl n (n + 1)) := by
  simp [cylinderSet]

/-- Characterization of `SelfShrinker.cylinderSet n k` for `1 ≤ k ≤ n`. -/
theorem cylinderSet_of_pos_le {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    cylinderSet n k = {x | ∑ i : Fin (n + 1), (if i.1 ≤ k then x i ^ 2 else 0) = (k : ℝ)} := by
  simp [cylinderSet, Nat.ne_of_gt hk1, hkn]

/-- Characterization of `SelfShrinker.cylinderSet n k` for `k > n`. -/
@[simp]
theorem cylinderSet_of_gt {n k : ℕ} (hkn : n < k) :
    cylinderSet n k = ∅ := by
  have hk0 : k ≠ 0 := by omega
  have hle : ¬ k ≤ n := Nat.not_le_of_lt hkn
  simp [cylinderSet, hk0, hle]

/-- Membership criterion for `SelfShrinker.cylinderSet n k` when `1 ≤ k ≤ n`. -/
@[simp, grind =]
theorem mem_cylinderSet_of_pos_le_iff {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {x : EuclideanSpace ℝ (Fin (n + 1))} :
    x ∈ cylinderSet n k ↔
      ∑ i : Fin (n + 1), (if i.1 ≤ k then x i ^ 2 else 0) = (k : ℝ) := by
  rw [cylinderSet_of_pos_le hk1 hkn]; rfl

/-- When `1 ≤ n`, `SelfShrinker.cylinderSet n n` equals the round sphere of radius `√n`
centered at the origin. -/
theorem cylinderSet_self {n : ℕ} (hn : 1 ≤ n) :
    cylinderSet n n = Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) (Real.sqrt n) := by
  rw [cylinderSet_of_pos_le hn le_rfl]
  ext x
  have hsum : (∑ i : Fin (n + 1), (if i.1 ≤ n then x i ^ 2 else 0)) = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ite_eq_left_iff.mpr fun h ↦ absurd (Nat.lt_succ_iff.mp i.2) h, Real.norm_eq_abs, sq_abs]
  rw [Set.mem_ofPred_eq, hsum, mem_sphere_zero_iff_norm]
  constructor
  · intro h
    rw [← Real.sqrt_sq (norm_nonneg x), h]
  · intro h
    rw [h, Real.sq_sqrt (Nat.cast_nonneg n)]

/-- **Cheng–Wei Conjecture in dimension `n`** (Cheng–Wei–Yano 2023): for every connected complete
Riemannian `n`-manifold `M` in universe `u`, every smooth self-shrinking immersion
`x : M → ℝ^{n+1}` with constant squared norm `S` of the second fundamental form satisfies
`S = 0` or `S = 1` and, up to an ambient linear isometry `T` of `ℝ^{n+1}`, has image
`cylinderSet n k` with `k = 0` (`S = 0`) or `1 ≤ k ≤ n` (`S = 1`). -/
def ChengWeiConjectureInDim (n : ℕ) : Prop :=
  ∀ (M : Type u) [MetricSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [ConnectedSpace M] [IsManifold (𝓡 n) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 n) x)]
    [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M ↦ TangentSpace (𝓡 n) x)]
    [IsRiemannianManifold (𝓡 n) M] [CompleteSpace M]
    (x : M → EuclideanSpace ℝ (Fin (n + 1))) (S : ℝ),
    TauCeti.Manifold.IsSelfShrinker (𝓡 n) x →
    (∀ p : M, sffNormSq n x p = S) →
    (S = 0 ∨ S = 1) ∧
      ∃ (k : ℕ) (_ : k ≤ n)
        (T : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1))),
        (k = 0 ∧ S = 0 ∨ 1 ≤ k ∧ S = 1) ∧
        Set.range (T ∘ x) = cylinderSet n k

/-- Definitional unfolding of `SelfShrinker.ChengWeiConjectureInDim`. -/
theorem chengWeiConjectureInDim_def (n : ℕ) :
    ChengWeiConjectureInDim.{u} n ↔
      ∀ (M : Type u) [MetricSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
        [ConnectedSpace M] [IsManifold (𝓡 n) ∞ M]
        [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 n) x)]
        [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
          (fun x : M ↦ TangentSpace (𝓡 n) x)]
        [IsRiemannianManifold (𝓡 n) M] [CompleteSpace M]
        (x : M → EuclideanSpace ℝ (Fin (n + 1))) (S : ℝ),
        TauCeti.Manifold.IsSelfShrinker (𝓡 n) x →
        (∀ p : M, sffNormSq n x p = S) →
        (S = 0 ∨ S = 1) ∧
          ∃ (k : ℕ) (_ : k ≤ n)
            (T : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1))),
            (k = 0 ∧ S = 0 ∨ 1 ≤ k ∧ S = 1) ∧
            Set.range (T ∘ x) = cylinderSet n k := by
  rfl

/-- Characterization of `SelfShrinker.ChengWeiConjectureInDim`. -/
@[simp, grind =]
theorem chengWeiConjectureInDim_iff (n : ℕ) :
    ChengWeiConjectureInDim.{u} n ↔
      ∀ (M : Type u) [MetricSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
        [ConnectedSpace M] [IsManifold (𝓡 n) ∞ M]
        [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 n) x)]
        [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
          (fun x : M ↦ TangentSpace (𝓡 n) x)]
        [IsRiemannianManifold (𝓡 n) M] [CompleteSpace M]
        (x : M → EuclideanSpace ℝ (Fin (n + 1))) (S : ℝ),
        TauCeti.Manifold.IsSelfShrinker (𝓡 n) x →
        (∀ p : M, sffNormSq n x p = S) →
        (S = 0 ∨ S = 1) ∧
          ∃ (k : ℕ) (_ : k ≤ n)
            (T : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1))),
            (k = 0 ∧ S = 0 ∨ 1 ≤ k ∧ S = 1) ∧
            Set.range (T ∘ x) = cylinderSet n k := by
  rfl

/-- **Global Cheng–Wei Conjecture** (Cheng–Wei–Yano 2023) across all dimensions `n` and all
connected complete Riemannian `n`-manifolds `M` in universe `u`. -/
def ChengWeiConjecture : Prop :=
  ∀ n : ℕ, ChengWeiConjectureInDim.{u} n

/-- Definitional unfolding of `SelfShrinker.ChengWeiConjecture`. -/
theorem chengWeiConjecture_def :
    ChengWeiConjecture.{u} ↔ ∀ n : ℕ, ChengWeiConjectureInDim.{u} n := by
  rfl

/-- Characterization of `SelfShrinker.ChengWeiConjecture`. -/
@[simp, grind =]
theorem chengWeiConjecture_iff :
    ChengWeiConjecture.{u} ↔ ∀ n : ℕ, ChengWeiConjectureInDim.{u} n := by
  rfl

end ConjectureDefs

/-! ### 3. Infinite-family positive witnesses and negative hyperplane witness -/

section Witnesses

private theorem mvfderiv_euclideanSpaceIncl_add_const (n : ℕ) (c : EuclideanSpace ℝ (Fin (n + 1)))
    (p : EuclideanSpace ℝ (Fin n)) (v : TangentSpace (𝓡 n) p) :
    mvfderiv (𝓡 n) (fun y ↦ PaperLib.Geometry.Riemannian.euclideanSpaceIncl n (n + 1) y + c) p v =
      euclideanSpaceIncl n (n + 1) (NormedSpace.fromTangentSpace p v) := by
  let L_lin : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
    { toFun y := PaperLib.Geometry.Riemannian.euclideanSpaceIncl n (n + 1) y
      map_add' y z := by
        ext k
        simp [PaperLib.Geometry.Riemannian.euclideanSpaceIncl_apply, dite_add_dite]
      map_smul' a y := by
        ext k
        by_cases hk : k.1 < n <;> simp [PaperLib.Geometry.Riemannian.euclideanSpaceIncl_apply, hk] }
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
    L_lin.toContinuousLinearMap
  have hL (y : EuclideanSpace ℝ (Fin n)) : euclideanSpaceIncl n (n + 1) y = L y := rfl
  have hfun : (fun y ↦ PaperLib.Geometry.Riemannian.euclideanSpaceIncl n (n + 1) y + c) =
      (fun y ↦ L y + c) ∘ id := by
    ext y; simp [hL]
  rw [hfun, mvfderiv_comp_hasFDerivAt (L.hasFDerivAt.add_const c) mdifferentiableAt_id v,
    hL]
  simp only [mvfderiv_apply_eq_mfderiv_apply, mfderiv_id, ContinuousLinearMap.id_apply]
  rfl

private theorem manifoldSecondFundamentalForm_euclideanSpaceIncl_add_const_eq_zero (n : ℕ)
    (c : EuclideanSpace ℝ (Fin (n + 1))) (p : EuclideanSpace ℝ (Fin n))
    (u v : TangentSpace (𝓡 n) p) :
    manifoldSecondFundamentalForm (𝓡 n)
      (fun y ↦ PaperLib.Geometry.Riemannian.euclideanSpaceIncl n (n + 1) y + c) p u v = 0 := by
  let V : Π y : EuclideanSpace ℝ (Fin n), TangentSpace (𝓡 n) y :=
    fun _ ↦ (NormedSpace.fromTangentSpace p v : EuclideanSpace ℝ (Fin n))
  have hV_diff : DifferentiableAt ℝ V p := differentiableAt_const _
  have hV_md : MDiffAt (T% V) p :=
    TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.mpr hV_diff
  have hcmd : ContMDiffAt (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) 2
      (fun y ↦ PaperLib.Geometry.Riemannian.euclideanSpaceIncl n (n + 1) y + c) p :=
    (((PaperLib.Geometry.Riemannian.isIsometricEmbedding_euclideanSpaceIncl (n := n) (N := n + 1)
      (by omega)).contMDiff.of_le (by simp)).add contMDiff_const).contMDiffAt
  have hlc : leviCivitaConnection (𝓡 n) (EuclideanSpace ℝ (Fin n)) V p u = 0 := by
    have hconn := TauCeti.Manifold.leviCivitaConnection_eq_fderiv_model_space (V := V) hV_diff
      (NormedSpace.fromTangentSpace p u)
    rw [fderiv_const_apply, zero_apply] at hconn
    apply (tangentSpaceCastModel (𝓡 n) p).injective
    simpa only [map_zero, NormedSpace.fromTangentSpace,
      ContinuousLinearEquiv.symm_apply_apply] using hconn
  have hconst :
      (fun y ↦ euclideanSpaceIncl n (n + 1) (NormedSpace.fromTangentSpace y (V y))) =
        fun _ ↦ euclideanSpaceIncl n (n + 1) (NormedSpace.fromTangentSpace p v) := rfl
  rw [show v = V p from rfl,
    manifoldSecondFundamentalForm_apply_of_mdifferentiableAt hcmd u hV_md,
    funext fun y ↦ mvfderiv_euclideanSpaceIncl_add_const n c y (V y), hconst,
    mvfderiv_const, hlc, map_zero, zero_apply, sub_zero]

/-- **Positive hyperplane witness family**: for every `n : ℕ`, the coordinate linear inclusion
`ℝ^n ↪ ℝ^{n+1}` is a self-shrinker with `sffNormSq ≡ 0` and image `cylinderSet n 0`. -/
theorem isSelfShrinker_euclideanSpaceIncl_succ (n : ℕ) :
    TauCeti.Manifold.IsSelfShrinker (𝓡 n) (euclideanSpaceIncl n (n + 1)) := by
  rw [TauCeti.Manifold.isSelfShrinker_iff]
  refine ⟨(isIsometricEmbedding_euclideanSpaceIncl (n := n) (N := n + 1)
    (by omega)).isIsometricImmersion, fun p ↦ ?_⟩
  have hH : manifoldMeanCurvature (𝓡 n) (euclideanSpaceIncl n (n + 1)) p = 0 := by
    rw [manifoldMeanCurvature_def]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    simpa only [add_zero] using
      manifoldSecondFundamentalForm_euclideanSpaceIncl_add_const_eq_zero n 0 p _ _
  have hmem : PaperLib.Geometry.Riemannian.euclideanSpaceIncl n (n + 1) p ∈
      LinearMap.range (mvfderiv (𝓡 n) (euclideanSpaceIncl n (n + 1)) p).toLinearMap := by
    refine ⟨(NormedSpace.fromTangentSpace p).symm p, ?_⟩
    change mvfderiv (𝓡 n) (PaperLib.Geometry.Riemannian.euclideanSpaceIncl n (n + 1)) p
        ((NormedSpace.fromTangentSpace p).symm p) =
      PaperLib.Geometry.Riemannian.euclideanSpaceIncl n (n + 1) p
    simpa only [add_zero, ContinuousLinearEquiv.apply_symm_apply] using
      mvfderiv_euclideanSpaceIncl_add_const n 0 p ((NormedSpace.fromTangentSpace p).symm p)
  rw [hH, zero_add, TauCeti.Manifold.positionNormal_def,
    Submodule.starProjection_orthogonal_apply_eq_zero hmem]

/-- For every `n : ℕ`, the coordinate hyperplane `ℝ^n ↪ ℝ^{n+1}` has identically zero
`SelfShrinker.sffNormSq`. -/
@[simp]
theorem sffNormSq_euclideanSpaceIncl_succ (n : ℕ) (p : EuclideanSpace ℝ (Fin n)) :
    sffNormSq n (PaperLib.Geometry.Riemannian.euclideanSpaceIncl n (n + 1)) p = 0 := by
  rw [sffNormSq_def]
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
  have h0 := manifoldSecondFundamentalForm_euclideanSpaceIncl_add_const_eq_zero n 0 p
    (stdOrthonormalBasis ℝ (TangentSpace (𝓡 n) p) i)
    (stdOrthonormalBasis ℝ (TangentSpace (𝓡 n) p) j)
  simp only [add_zero] at h0
  rw [h0, norm_zero, zero_pow two_ne_zero]

/-- **Negative hyperplane witness family**: for every `n : ℕ`, the translated hyperplane
`v ↦ euclideanSpaceIncl n (n + 1) v + e_n` has zero second fundamental form but fails
`IsSelfShrinker`. -/
theorem not_isSelfShrinker_euclideanSpaceIncl_succ_add_single (n : ℕ) :
    ¬ TauCeti.Manifold.IsSelfShrinker (𝓡 n)
      (fun v : EuclideanSpace ℝ (Fin n) ↦
        PaperLib.Geometry.Riemannian.euclideanSpaceIncl n (n + 1) v +
          EuclideanSpace.single (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) (1 : ℝ)) := by
  intro hs
  rw [TauCeti.Manifold.isSelfShrinker_iff] at hs
  let idx : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
  let c : EuclideanSpace ℝ (Fin (n + 1)) := EuclideanSpace.single idx (1 : ℝ)
  have hH : manifoldMeanCurvature (𝓡 n)
      (fun y ↦ PaperLib.Geometry.Riemannian.euclideanSpaceIncl n (n + 1) y + c) 0 = 0 := by
    rw [manifoldMeanCurvature_def]
    exact Finset.sum_eq_zero fun k _ ↦
      manifoldSecondFundamentalForm_euclideanSpaceIncl_add_const_eq_zero n c 0 _ _
  have hss := hs.2 0
  rw [hH, zero_add, TauCeti.Manifold.positionNormal_def] at hss
  have hc_orth : c ∈ (LinearMap.range
      (mvfderiv (𝓡 n) (fun y ↦ euclideanSpaceIncl n (n + 1) y + c) 0).toLinearMap)ᗮ := by
    rw [Submodule.mem_orthogonal']
    rintro _ ⟨v, rfl⟩
    change inner ℝ c
      (mvfderiv (𝓡 n) (fun y ↦ euclideanSpaceIncl n (n + 1) y + c) 0 v) = 0
    rw [mvfderiv_euclideanSpaceIncl_add_const n c 0 v, EuclideanSpace.inner_single_left]
    simp [PaperLib.Geometry.Riemannian.euclideanSpaceIncl_apply, idx]
  have h0 : PaperLib.Geometry.Riemannian.euclideanSpaceIncl n (n + 1) 0 = 0 := by
    ext k; simp [PaperLib.Geometry.Riemannian.euclideanSpaceIncl_apply]
  rw [h0, zero_add, Submodule.starProjection_eq_self_iff.mpr hc_orth] at hss
  have hn := congrArg (fun z : EuclideanSpace ℝ (Fin (n + 1)) ↦ z idx) hss
  simp [c, EuclideanSpace.single] at hn

section SphereWitness

private abbrev RadiusSphere (n : ℕ) (R : ℝ) (hR : 0 < R) : Type :=
  TauCeti.WithMetric
    (TauCeti.sphereRoundMetricOfRadius (E := EuclideanSpace ℝ (Fin (n + 1))) (n := n) R hR)

private def radiusSphereIncl (n : ℕ) (R : ℝ) (hR : 0 < R)
    (q : RadiusSphere n R hR) : EuclideanSpace ℝ (Fin (n + 1)) :=
  R • (q.ofWithMetric : EuclideanSpace ℝ (Fin (n + 1)))

private theorem isIsometricImmersion_radiusSphereIncl (n : ℕ) {R : ℝ} (hR : 0 < R) :
    PaperLib.Geometry.Riemannian.IsIsometricImmersion (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) ∞
      (radiusSphereIncl n R hR) := by
  let E := EuclideanSpace ℝ (Fin (n + 1))
  have hsmul_cd : ContDiff ℝ ∞ (fun w : E ↦ R • w) :=
    (contDiff_const (c := R)).smul contDiff_id
  have hι_sm : ContMDiff (𝓡 n) 𝓘(ℝ, E) ∞ (radiusSphereIncl n R hR) :=
    (hsmul_cd.contMDiff.comp (contMDiff_coe_sphere.of_le le_top)).comp
      TauCeti.WithMetric.contMDiff_ofWithMetric
  have htop : (1 : ℕ∞ω) ≤ ∞ := by simp
  rw [PaperLib.Geometry.Riemannian.isIsometricImmersion_iff_contMDiff_inner_mfderiv htop]
  refine ⟨hι_sm, fun q v w ↦ ?_⟩
  rw [PaperLib.Geometry.Riemannian.inner_mfderiv_eq_inner_mvfderiv, TauCeti.WithMetric.inner_def,
    TauCeti.sphereRoundMetricOfRadius_inner_eq_inner_mvfderiv_smul hR]
  symm
  change inner ℝ
      (mvfderiv (𝓡 n) (fun u : sphere (0 : E) 1 ↦ R • (u : E)) q.ofWithMetric
        (mfderiv (𝓡 n) (𝓡 n) TauCeti.WithMetric.ofWithMetric q v))
      (mvfderiv (𝓡 n) (fun u : sphere (0 : E) 1 ↦ R • (u : E)) q.ofWithMetric
        (mfderiv (𝓡 n) (𝓡 n) TauCeti.WithMetric.ofWithMetric q w)) = _
  rw [← TauCeti.WithMetric.mvfderiv_comp_ofWithMetric_apply
      (u := fun u : sphere (0 : E) 1 ↦ R • (u : E)),
    ← TauCeti.WithMetric.mvfderiv_comp_ofWithMetric_apply
      (u := fun u : sphere (0 : E) 1 ↦ R • (u : E))]
  rfl

private theorem radiusSphereIncl_mem_orthogonal (n : ℕ) {R : ℝ} (hR : 0 < R)
    (q : RadiusSphere n R hR) :
    radiusSphereIncl n R hR q ∈
      (LinearMap.range (mvfderiv (𝓡 n) (radiusSphereIncl n R hR) q).toLinearMap)ᗮ := by
  let E := EuclideanSpace ℝ (Fin (n + 1))
  rw [Submodule.mem_orthogonal']
  rintro _ ⟨v, rfl⟩
  have h1 : mvfderiv (𝓡 n) (radiusSphereIncl n R hR) q v =
      R • mvfderiv (𝓡 n) ((↑) : sphere (0 : E) 1 → E) q.ofWithMetric
        (mfderiv (𝓡 n) (𝓡 n) TauCeti.WithMetric.ofWithMetric q v) := by
    rw [show radiusSphereIncl n R hR =
          (fun u : sphere (0 : E) 1 ↦ R • (u : E)) ∘ TauCeti.WithMetric.ofWithMetric from rfl,
      TauCeti.WithMetric.mvfderiv_comp_ofWithMetric_apply]
    have hcoe :=
      (contMDiff_coe_sphere (E := E) (n := n) (m := 1) q.ofWithMetric).mdifferentiableAt
        one_ne_zero
    rw [mvfderiv_fun_smul mdifferentiableAt_const hcoe, mvfderiv_const]
    simp [-mvfderiv_apply_eq_mfderiv_apply]
  change inner ℝ (R • (q.ofWithMetric : E)) (mvfderiv (𝓡 n) (radiusSphereIncl n R hR) q v) = 0
  rw [h1, real_inner_smul_left, real_inner_smul_right,
    TauCeti.inner_coe_mvfderiv_subtypeVal_sphere, mul_zero, mul_zero]

private theorem ofWithMetric_mem_orthogonal_radiusSphereIncl (n : ℕ) {R : ℝ} (hR : 0 < R)
    (q : RadiusSphere n R hR) :
    (q.ofWithMetric : EuclideanSpace ℝ (Fin (n + 1))) ∈
      (LinearMap.range (mvfderiv (𝓡 n) (radiusSphereIncl n R hR) q).toLinearMap)ᗮ := by
  have heq : (q.ofWithMetric : EuclideanSpace ℝ (Fin (n + 1))) =
      R⁻¹ • radiusSphereIncl n R hR q := by
    simp [radiusSphereIncl, smul_smul, inv_mul_cancel₀ hR.ne']
  rw [heq]
  exact Submodule.smul_mem _ _ (radiusSphereIncl_mem_orthogonal n hR q)

private theorem secondFundamentalForm_radiusSphereIncl (n : ℕ) {R : ℝ} (hR : 0 < R)
    (q : RadiusSphere n R hR) (u v : TangentSpace (𝓡 n) q) :
    manifoldSecondFundamentalForm (𝓡 n) (radiusSphereIncl n R hR) q u v =
      -(R⁻¹ * inner ℝ u v) • (q.ofWithMetric : EuclideanSpace ℝ (Fin (n + 1))) ∧
    inner ℝ (manifoldSecondFundamentalForm (𝓡 n) (radiusSphereIncl n R hR) q u v)
      (q.ofWithMetric : EuclideanSpace ℝ (Fin (n + 1))) = -(R⁻¹ * inner ℝ u v) := by
  let ι := radiusSphereIncl n R hR
  have hι_iso := isIsometricImmersion_radiusSphereIncl n hR
  have h2le : (2 : ℕ∞ω) ≤ ∞ := by decide
  have hx2 : ContMDiffAt (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) 2 ι q :=
    (hι_iso.contMDiff.of_le h2le).contMDiffAt
  have hξ_norm : ‖(q.ofWithMetric : EuclideanSpace ℝ (Fin (n + 1)))‖ = 1 :=
    mem_sphere_zero_iff_norm.mp q.ofWithMetric.2
  have hnorm : ∀ y : RadiusSphere n R hR, ‖ι y‖ = R := fun y ↦ by
    change ‖R • (y.ofWithMetric : EuclideanSpace ℝ (Fin (n + 1)))‖ = R
    rw [norm_smul, Real.norm_of_nonneg hR.le, mem_sphere_zero_iff_norm.mp y.ofWithMetric.2, mul_one]
  have hdiag (w : TangentSpace (𝓡 n) q) :
      inner ℝ (ι q) (manifoldSecondFundamentalForm (𝓡 n) ι q w w) = -‖w‖ ^ 2 := by
    have hhess := TauCeti.Manifold.hessian_norm_sq_comp_eq hι_iso q w w
    rw [show (fun y ↦ ‖ι y‖ ^ 2) = fun _ ↦ R ^ 2 from funext fun y ↦ by rw [hnorm y],
      TauCeti.Manifold.hessian_const, real_inner_self_eq_norm_sq] at hhess
    linarith
  have hpol : inner ℝ (ι q) (manifoldSecondFundamentalForm (𝓡 n) ι q u v) = -inner ℝ u v := by
    have hadd := hdiag (u + v)
    have hu := hdiag u
    have hv := hdiag v
    simp only [map_add, LinearMap.add_apply, inner_add_right, norm_add_sq_real] at hadd
    rw [manifoldSecondFundamentalForm_symm hx2 v u] at hadd
    linarith
  have hII_in :
      inner ℝ (manifoldSecondFundamentalForm (𝓡 n) ι q u v)
        (q.ofWithMetric : EuclideanSpace ℝ (Fin (n + 1))) = -(R⁻¹ * inner ℝ u v) := by
    have heq : (q.ofWithMetric : EuclideanSpace ℝ (Fin (n + 1))) = R⁻¹ • ι q := by
      simp [ι, radiusSphereIncl, smul_smul, inv_mul_cancel₀ hR.ne']
    rw [heq, real_inner_smul_right, real_inner_comm, hpol]
    ring
  have hdim_orth :
      Module.finrank ℝ (LinearMap.range (mvfderiv (𝓡 n) ι q).toLinearMap)ᗮ = 1 := by
    have hsum := Submodule.finrank_add_finrank_orthogonal
      (LinearMap.range (mvfderiv (𝓡 n) ι q).toLinearMap)
    have hinj : Injective (mvfderiv (𝓡 n) ι q).toLinearMap := fun a b hab ↦
      sub_eq_zero.mp <| norm_eq_zero.mp <| by
        have hnu : ‖mvfderiv (𝓡 n) ι q (a - b)‖ = ‖a - b‖ := by
          rw [← PaperLib.Geometry.Riemannian.norm_mfderiv_eq_norm_mvfderiv, hι_iso.norm_mfderiv]
        have h0 : mvfderiv (𝓡 n) ι q (a - b) = 0 := by
          rw [map_sub]; exact sub_eq_zero.mpr hab
        rw [← hnu, h0, norm_zero]
    have hrange : Module.finrank ℝ (LinearMap.range (mvfderiv (𝓡 n) ι q).toLinearMap) = n := by
      rw [LinearMap.finrank_range_of_inj hinj, TauCeti.finrank_tangentSpace,
        finrank_euclideanSpace_fin]
    rw [hrange, finrank_euclideanSpace_fin] at hsum
    omega
  have hg_ι : ∀ y (a b : TangentSpace (𝓡 n) y),
      inner ℝ a b = inner ℝ (mvfderiv (𝓡 n) ι y a) (mvfderiv (𝓡 n) ι y b) := fun y a b ↦ by
    rw [← PaperLib.Geometry.Riemannian.inner_mfderiv_eq_inner_mvfderiv, hι_iso.inner_mfderiv]
  have horth : manifoldSecondFundamentalForm (𝓡 n) ι q u v ∈
      (LinearMap.range (mvfderiv (𝓡 n) ι q).toLinearMap)ᗮ :=
    manifoldSecondFundamentalForm_mem_orthogonal hx2 hg_ι u v
  refine ⟨?_, hII_in⟩
  rw [TauCeti.Manifold.eq_inner_smul_of_finrank_orthogonal_eq_one hdim_orth
    (ofWithMetric_mem_orthogonal_radiusSphereIncl n hR q) hξ_norm horth, hII_in]

private theorem isSelfShrinker_and_sffNormSq_radiusSphereIncl {n : ℕ} (hn : 1 ≤ n) :
    let hR : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
    TauCeti.Manifold.IsSelfShrinker (𝓡 n) (radiusSphereIncl n (Real.sqrt n) hR) ∧
      (∀ q : RadiusSphere n (Real.sqrt n) hR,
        sffNormSq n (radiusSphereIncl n (Real.sqrt n) hR) q = 1) ∧
      Set.range (radiusSphereIncl n (Real.sqrt n) hR) = cylinderSet n n := by
  intro hR
  set R : ℝ := Real.sqrt n
  have hR2 : R ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
  have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hι_iso := isIsometricImmersion_radiusSphereIncl n hR
  have hfin (q : RadiusSphere n R hR) : Module.finrank ℝ (TangentSpace (𝓡 n) q) = n :=
    (TauCeti.finrank_tangentSpace (I := 𝓡 n) (x := q)).trans (finrank_euclideanSpace_fin (𝕜 := ℝ))
  refine ⟨TauCeti.Manifold.isSelfShrinker_iff.mpr ⟨hι_iso, fun q ↦ ?_⟩, fun q ↦ ?_, ?_⟩
  · let b : OrthonormalBasis (Fin n) ℝ (TangentSpace (𝓡 n) q) :=
      (stdOrthonormalBasis ℝ (TangentSpace (𝓡 n) q)).reindex (finCongr (hfin q))
    have hII (i : Fin n) := (secondFundamentalForm_radiusSphereIncl n hR q (b i) (b i)).1
    have hH : manifoldMeanCurvature (𝓡 n) (radiusSphereIncl n R hR) q =
        -(radiusSphereIncl n R hR q) := by
      rw [manifoldMeanCurvature_eq_sum b]
      have hsum :
          (∑ i : Fin n, manifoldSecondFundamentalForm (𝓡 n) (radiusSphereIncl n R hR) q
            (b i) (b i)) =
            -((n : ℝ) * R⁻¹) • (q.ofWithMetric : EuclideanSpace ℝ (Fin (n + 1))) := by
        have hterm (i : Fin n) :
            manifoldSecondFundamentalForm (𝓡 n) (radiusSphereIncl n R hR) q (b i) (b i) =
              -(R⁻¹ • (q.ofWithMetric : EuclideanSpace ℝ (Fin (n + 1)))) := by
          rw [hII i, real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow, mul_one, neg_smul]
        simp only [hterm, Finset.sum_neg_distrib, Finset.sum_const, Finset.card_fin,
          ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, neg_smul]
      have heq : (q.ofWithMetric : EuclideanSpace ℝ (Fin (n + 1))) =
          R⁻¹ • radiusSphereIncl n R hR q := by
        simp [radiusSphereIncl, smul_smul, inv_mul_cancel₀ hR.ne']
      rw [hsum, heq, smul_smul]
      have hcoef : -((n : ℝ) * R⁻¹) * R⁻¹ = -1 := by
        rw [← hR2]; field_simp [hR.ne']
      rw [hcoef, neg_one_smul]
    rw [hH, TauCeti.Manifold.positionNormal_def,
      Submodule.starProjection_eq_self_iff.mpr (radiusSphereIncl_mem_orthogonal n hR q),
      neg_add_cancel]
  · let b : OrthonormalBasis (Fin n) ℝ (TangentSpace (𝓡 n) q) :=
      (stdOrthonormalBasis ℝ (TangentSpace (𝓡 n) q)).reindex (finCongr (hfin q))
    have hξ_norm : ‖(q.ofWithMetric : EuclideanSpace ℝ (Fin (n + 1)))‖ = 1 :=
      mem_sphere_zero_iff_norm.mp q.ofWithMetric.2
    rw [sffNormSq_eq_sum_scalar_sq hι_iso
      (ofWithMetric_mem_orthogonal_radiusSphereIncl n hR q) hξ_norm b]
    have hII_in (i j : Fin n) := (secondFundamentalForm_radiusSphereIncl n hR q (b i) (b j)).2
    simp_rw [hII_in, neg_sq]
    have hrow (i : Fin n) : (∑ j : Fin n, (R⁻¹ * inner ℝ (b i) (b j)) ^ 2) = (R⁻¹) ^ 2 := by
      rw [Finset.sum_eq_single i]
      · rw [real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow, mul_one]
      · intro j _ hji; rw [b.orthonormal.2 hji.symm, mul_zero, zero_pow two_ne_zero]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    simp only [hrow, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, inv_pow, hR2]
    field_simp
  · rw [cylinderSet_self hn]
    ext y
    constructor
    · rintro ⟨q, rfl⟩
      rw [mem_sphere_zero_iff_norm]
      change ‖R • (q.ofWithMetric : EuclideanSpace ℝ (Fin (n + 1)))‖ = R
      rw [norm_smul, Real.norm_of_nonneg hR.le,
        mem_sphere_zero_iff_norm.mp q.ofWithMetric.2, mul_one]
    · intro hy
      rw [mem_sphere_zero_iff_norm] at hy
      let u : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 := ⟨R⁻¹ • y, by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le),
          hy, inv_mul_cancel₀ hR.ne']⟩
      refine ⟨TauCeti.WithMetric.toWithMetric _ u, ?_⟩
      change R • (u : EuclideanSpace ℝ (Fin (n + 1))) = y
      simp only [u, smul_smul, mul_inv_cancel₀ hR.ne', one_smul]

end SphereWitness

/-- **Positive round-sphere witness family**: for every `n ≥ 1`, the round sphere
`S^n(√n) ↪ ℝ^{n+1}` is a complete, connected self-shrinker with `sffNormSq ≡ 1` and image
`cylinderSet n n`. -/
theorem isSelfShrinker_radiusSphereIncl {n : ℕ} (hn : 1 ≤ n) :
    let E := EuclideanSpace ℝ (Fin (n + 1))
    let hR : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
    let S := TauCeti.WithMetric
      (TauCeti.sphereRoundMetricOfRadius (E := E) (n := n) (Real.sqrt n) hR)
    TauCeti.Manifold.IsSelfShrinker (𝓡 n)
      (fun q : S ↦ Real.sqrt n • (q.ofWithMetric : E)) := by
  exact (isSelfShrinker_and_sffNormSq_radiusSphereIncl hn).1

/-- For every `n ≥ 1`, the round sphere `S^n(√n) ↪ ℝ^{n+1}` has identically unit squared norm of
the second fundamental form (`sffNormSq ≡ 1`). -/
@[simp]
theorem sffNormSq_radiusSphereIncl {n : ℕ} (hn : 1 ≤ n)
    (q : TauCeti.WithMetric
      (TauCeti.sphereRoundMetricOfRadius (E := EuclideanSpace ℝ (Fin (n + 1))) (n := n)
        (Real.sqrt n) (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)))) :
    sffNormSq n
      (fun p : TauCeti.WithMetric
          (TauCeti.sphereRoundMetricOfRadius (E := EuclideanSpace ℝ (Fin (n + 1))) (n := n)
            (Real.sqrt n) (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn))) ↦
        Real.sqrt n • (p.ofWithMetric : EuclideanSpace ℝ (Fin (n + 1)))) q = 1 := by
  exact (isSelfShrinker_and_sffNormSq_radiusSphereIncl hn).2.1 q

/-- **Metric/connectivity witness for `S^n(√n)`**: for every `n ≥ 1`, `S^n(√n)` is compact,
connected, and complete under its induced Riemannian metric, realizing `cylinderSet n n` with
`sffNormSq ≡ 1`. -/
theorem exists_complete_connected_radiusSphere_selfShrinker {n : ℕ} (hn : 1 ≤ n) :
    let E := EuclideanSpace ℝ (Fin (n + 1))
    let hR : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
    let S := TauCeti.WithMetric
      (TauCeti.sphereRoundMetricOfRadius (E := E) (n := n) (Real.sqrt n) hR)
    ∃ (_ : MetricSpace S) (_ : ConnectedSpace S) (_ : IsRiemannianManifold (𝓡 n) S)
      (_ : CompleteSpace S),
      TauCeti.Manifold.IsSelfShrinker (𝓡 n) (fun q : S ↦ Real.sqrt n • (q.ofWithMetric : E)) ∧
      (∀ q : S, sffNormSq n (fun p : S ↦ Real.sqrt n • (p.ofWithMetric : E)) q = 1) ∧
      Set.range (fun q : S ↦ Real.sqrt n • (q.ofWithMetric : E)) = cylinderSet n n := by
  intro E hR S
  have h1m : 1 < n + 1 := by omega
  have hconn_sph : ConnectedSpace (sphere (0 : E) 1) := TauCeti.connectedSpace_euclideanSphere h1m
  let hHomeo : sphere (0 : E) 1 ≃ₜ S :=
    (TauCeti.WithMetric.diffeomorph
      (TauCeti.sphereRoundMetricOfRadius (E := E) (n := n) (Real.sqrt n) hR)
      ∞).symm.toHomeomorph
  have : T2Space S := hHomeo.t2Space
  have : CompactSpace S := hHomeo.compactSpace
  have : ConnectedSpace S := hHomeo.connectedSpace_iff.mp hconn_sph
  have : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
      (fun x : S ↦ TangentSpace (𝓡 n) x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓡 n) (n := ∞)
      (F := EuclideanSpace ℝ (Fin n)) (V := fun x : S ↦ TangentSpace (𝓡 n) x)
  let mS : MetricSpace S := TauCeti.MetricSpace.ofRiemannianMetric (𝓡 n) S
  have : IsRiemannianManifold (𝓡 n) S := ⟨fun _ _ ↦ rfl⟩
  have : CompleteSpace S := complete_of_compact
  exact ⟨mS, inferInstance, inferInstance, inferInstance,
    isSelfShrinker_and_sffNormSq_radiusSphereIncl hn⟩

end Witnesses

end SelfShrinker

end
