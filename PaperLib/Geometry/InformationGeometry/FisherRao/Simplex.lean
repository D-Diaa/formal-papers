module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Geometry.Manifold.IsManifold.Basic
public import TauCeti.Geometry.Manifold.Diffeomorph.Basic
public import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Geometry and Dually Flat Coordinates of the Open Probability Simplex

Differential-geometric and dually flat foundations of the open probability simplex
$\Delta^{c-1} = \{p \in \mathbb{R}^c \mid \sum_j p_j = 1,\; \forall j,\, p_j > 0\}$ in
`PaperLib.InformationGeometry`.

## Main definitions

- `coordProj`, `toEuclideanEquiv`, `TangentSimplex`, `barycenterVec`, `tangentSimplexProjAmbient`,
  `tangentSimplexProj`: tangent model space and orthogonal projection.
- `OpenSimplex`, `barycenterSimplex`, `ClosedSimplex`, `ClosedSimplex.ofOpen`: open and closed
  probability simplices with induced topologies and dense embedding.
- `simplexChart`, `mCoordChart`, `mCoordModelChart`: manifold structure and $m$-coordinates.
- `simplexExp`, `simplexLog`, `simplexECoord`, `simplexExpDiffeomorph`, `eCoordDiffeomorph`:
  exponential lifting and global $e$-coordinates.
- `cumulantGenerating`, `negShannonEntropyAmbient`, `negShannonEntropy`, `simplexKL`: dually flat
  potentials and Kullback–Leibler divergence.

## References

- S. Amari and H. Nagaoka, *Methods of Information Geometry*, AMS, 2007 (`10.1090/mmono/191`).
- N. Ay, J. Jost, H. V. Lê, and L. J. Schwachhöfer, *Information Geometry*, Springer, 2017
  (`10.1007/978-3-319-56478-4`).
- N. N. Chentsov, *Statistical Decision Rules and Optimal Inference*, AMS, 2000
  (`10.1090/mmono/053`).
-/

public section

open Bundle ChartedSpace IsManifold Manifold Metric Set Topology
open scoped ContDiff ENNReal Manifold NNReal Topology

noncomputable section

namespace PaperLib.InformationGeometry

section TangentSpace

/-- Coordinate projection `EuclideanSpace ℝ (Fin c) →L[ℝ] ℝ` onto index `j`. -/
@[expose] def coordProj (c : ℕ) (j : Fin c) : EuclideanSpace ℝ (Fin c) →L[ℝ] ℝ :=
  PiLp.proj 2 (fun _ : Fin c ↦ ℝ) j
@[simp] theorem coordProj_apply (c : ℕ) (j : Fin c) (v : EuclideanSpace ℝ (Fin c)) :
    coordProj c j v = v j := rfl

/-- Continuous linear equivalence `EuclideanSpace ℝ (Fin c) ≃L[ℝ] (Fin c → ℝ)`. -/
@[expose] def toEuclideanEquiv (c : ℕ) : EuclideanSpace ℝ (Fin c) ≃L[ℝ] (Fin c → ℝ) :=
  PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin c ↦ ℝ)
@[simp] theorem toEuclideanEquiv_apply (c : ℕ) (v : EuclideanSpace ℝ (Fin c)) (j : Fin c) :
    toEuclideanEquiv c v j = v j := rfl
@[simp] theorem toEuclideanEquiv_symm_apply (c : ℕ) (f : Fin c → ℝ) (j : Fin c) :
    (toEuclideanEquiv c).symm f j = f j := rfl

/-- Tangent model space `{v ∈ ℝ^c | ∑ j, v j = 0}` of the `(c - 1)`-simplex. -/
@[expose] def TangentSimplex (c : ℕ) : Submodule ℝ (EuclideanSpace ℝ (Fin c)) where
  carrier := {v | ∑ j : Fin c, v j = 0}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, PiLp.add_apply, Finset.sum_add_distrib] at ha hb ⊢
    rw [ha, hb, add_zero]
  zero_mem' := by simp
  smul_mem' r {x} hx := by
    simp only [Set.mem_ofPred_eq, PiLp.smul_apply, smul_eq_mul, ← Finset.mul_sum] at hx ⊢
    rw [hx, mul_zero]
@[simp] theorem mem_tangentSimplex_iff {c : ℕ} {v : EuclideanSpace ℝ (Fin c)} :
    v ∈ TangentSimplex c ↔ ∑ j : Fin c, v j = 0 := Iff.rfl
@[ext] theorem TangentSimplex.ext {c : ℕ} {u v : TangentSimplex c}
    (h : ∀ j : Fin c, u.1 j = v.1 j) : u = v := Subtype.ext (PiLp.ext h)
@[simp] theorem TangentSimplex.sum_coe {c : ℕ} (v : TangentSimplex c) :
    ∑ j : Fin c, v.1 j = 0 := v.2

/-- Uniform barycenter vector `(1/c, …, 1/c)` in `EuclideanSpace ℝ (Fin c)`. -/
@[expose] def barycenterVec (c : ℕ) : EuclideanSpace ℝ (Fin c) :=
  WithLp.toLp 2 fun _ ↦ (c : ℝ)⁻¹
@[simp] theorem barycenterVec_apply (c : ℕ) (j : Fin c) : barycenterVec c j = (c : ℝ)⁻¹ := rfl
theorem sum_barycenterVec (c : ℕ) [NeZero c] : ∑ j : Fin c, barycenterVec c j = 1 := by
  simp [Finset.sum_const, NeZero.ne c]
theorem inner_barycenterVec (c : ℕ) (v : EuclideanSpace ℝ (Fin c)) :
    inner ℝ (barycenterVec c) v = (c : ℝ)⁻¹ * ∑ j : Fin c, v j := by
  simp only [PiLp.inner_apply, barycenterVec_apply, RCLike.inner_apply, conj_trivial]
  rw [← Finset.sum_mul, mul_comm]
theorem inner_barycenterVec_eq_zero {c : ℕ} {v : EuclideanSpace ℝ (Fin c)}
    (hv : v ∈ TangentSimplex c) : inner ℝ (barycenterVec c) v = 0 := by
  rw [inner_barycenterVec, mem_tangentSimplex_iff.mp hv, mul_zero]

/-- Ambient orthogonal projection onto `TangentSimplex c`: `v ↦ v - (∑ j, v j) • barycenterVec c`.
-/
@[expose] def tangentSimplexProjAmbient (c : ℕ) :
    EuclideanSpace ℝ (Fin c) →L[ℝ] EuclideanSpace ℝ (Fin c) :=
  ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin c)) -
    (∑ j : Fin c, coordProj c j).smulRight (barycenterVec c)
theorem tangentSimplexProjAmbient_apply (c : ℕ) (v : EuclideanSpace ℝ (Fin c)) :
    tangentSimplexProjAmbient c v = v - (∑ j : Fin c, v j) • barycenterVec c := by
  ext j; simp [tangentSimplexProjAmbient]
@[simp] theorem tangentSimplexProjAmbient_coord (c : ℕ)
    (v : EuclideanSpace ℝ (Fin c)) (j : Fin c) :
    tangentSimplexProjAmbient c v j = v j - (∑ k : Fin c, v k) * (c : ℝ)⁻¹ := by
  simp [tangentSimplexProjAmbient_apply]
theorem tangentSimplexProjAmbient_mem (c : ℕ) [NeZero c] (v : EuclideanSpace ℝ (Fin c)) :
    tangentSimplexProjAmbient c v ∈ TangentSimplex c := by
  rw [mem_tangentSimplex_iff]
  simp only [tangentSimplexProjAmbient_coord, Finset.sum_sub_distrib, ← Finset.sum_mul,
    Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  field_simp [Nat.cast_ne_zero.mpr (NeZero.ne c)]; ring
theorem tangentSimplexProjAmbient_eq_self {c : ℕ} {v : EuclideanSpace ℝ (Fin c)}
    (hv : v ∈ TangentSimplex c) : tangentSimplexProjAmbient c v = v := by
  rw [tangentSimplexProjAmbient_apply, mem_tangentSimplex_iff.mp hv, zero_smul, sub_zero]
@[simp] theorem tangentSimplexProjAmbient_barycenterVec (c : ℕ) [NeZero c] :
    tangentSimplexProjAmbient c (barycenterVec c) = 0 := by
  rw [tangentSimplexProjAmbient_apply, sum_barycenterVec, one_smul, sub_self]
@[simp] theorem tangentSimplexProjAmbient_const (c : ℕ) [NeZero c] (α : ℝ) :
    tangentSimplexProjAmbient c (WithLp.toLp 2 fun _ ↦ α) = 0 := by
  ext j; simp only [tangentSimplexProjAmbient_coord, PiLp.zero_apply, Finset.sum_const,
    Finset.card_fin, nsmul_eq_mul]
  change α - (c : ℝ) * α * (c : ℝ)⁻¹ = 0
  field_simp [Nat.cast_ne_zero.mpr (NeZero.ne c)]; ring

/-- Orthogonal projection `EuclideanSpace ℝ (Fin c) →L[ℝ] TangentSimplex c`. -/
@[expose] def tangentSimplexProj (c : ℕ) [NeZero c] :
    EuclideanSpace ℝ (Fin c) →L[ℝ] TangentSimplex c where
  toLinearMap := (tangentSimplexProjAmbient c).toLinearMap.codRestrict (TangentSimplex c)
    (tangentSimplexProjAmbient_mem c)
  cont := (tangentSimplexProjAmbient c).continuous.subtype_mk _
@[simp] theorem tangentSimplexProj_coe (c : ℕ) [NeZero c] (v : EuclideanSpace ℝ (Fin c)) :
    (tangentSimplexProj c v : EuclideanSpace ℝ (Fin c)) = tangentSimplexProjAmbient c v := rfl
theorem tangentSimplexProj_apply (c : ℕ) [NeZero c] (v : EuclideanSpace ℝ (Fin c)) (j : Fin c) :
    (tangentSimplexProj c v).1 j = v j - (∑ k : Fin c, v k) * (c : ℝ)⁻¹ :=
  tangentSimplexProjAmbient_coord c v j
@[simp] theorem tangentSimplexProj_coe_tangent (c : ℕ) [NeZero c] (v : TangentSimplex c) :
    tangentSimplexProj c v.1 = v := Subtype.ext (tangentSimplexProjAmbient_eq_self v.2)
@[simp] theorem tangentSimplexProjAmbient_idem (c : ℕ) [NeZero c] (v : EuclideanSpace ℝ (Fin c)) :
    tangentSimplexProjAmbient c (tangentSimplexProjAmbient c v) = tangentSimplexProjAmbient c v :=
  tangentSimplexProjAmbient_eq_self (tangentSimplexProjAmbient_mem c v)
theorem tangentSimplexProj_idem (c : ℕ) [NeZero c] (v : EuclideanSpace ℝ (Fin c)) :
    tangentSimplexProj c (tangentSimplexProj c v).1 = tangentSimplexProj c v :=
  Subtype.ext (tangentSimplexProjAmbient_idem c v)
@[simp] theorem tangentSimplexProj_barycenterVec (c : ℕ) [NeZero c] :
    tangentSimplexProj c (barycenterVec c) = 0 :=
  Subtype.ext (tangentSimplexProjAmbient_barycenterVec c)
@[simp] theorem tangentSimplexProj_const (c : ℕ) [NeZero c] (α : ℝ) :
    tangentSimplexProj c (WithLp.toLp 2 fun _ ↦ α) = 0 :=
  Subtype.ext (tangentSimplexProjAmbient_const c α)

theorem inner_tangentSimplexProjAmbient_sub_self (c : ℕ)
    (u : EuclideanSpace ℝ (Fin c)) {v : EuclideanSpace ℝ (Fin c)} (hv : v ∈ TangentSimplex c) :
    inner ℝ (u - tangentSimplexProjAmbient c u) v = 0 := by
  have hsub : u - tangentSimplexProjAmbient c u = (∑ j : Fin c, u j) • barycenterVec c := by
    simp [tangentSimplexProjAmbient_apply]
  rw [hsub, real_inner_smul_left, inner_barycenterVec_eq_zero hv, mul_zero]
theorem inner_tangentSimplexProj_eq (c : ℕ) [NeZero c]
    (u : EuclideanSpace ℝ (Fin c)) (v : TangentSimplex c) :
    inner ℝ (tangentSimplexProj c u) v = inner ℝ u v.1 := by
  change inner ℝ (tangentSimplexProjAmbient c u) v.1 = inner ℝ u v.1
  rw [tangentSimplexProjAmbient_apply, inner_sub_left, real_inner_smul_left,
    inner_barycenterVec_eq_zero v.2, mul_zero, sub_zero]
theorem inner_tangentSimplexProjAmbient_eq (c : ℕ) (u v : EuclideanSpace ℝ (Fin c)) :
    inner ℝ (tangentSimplexProjAmbient c u) v = inner ℝ u (tangentSimplexProjAmbient c v) := by
  have hcomm : inner ℝ u (barycenterVec c) = inner ℝ (barycenterVec c) u := real_inner_comm _ _
  rw [tangentSimplexProjAmbient_apply, tangentSimplexProjAmbient_apply, inner_sub_left,
    inner_sub_right, real_inner_smul_left, real_inner_smul_right, hcomm, inner_barycenterVec,
    inner_barycenterVec]; ring
theorem isSymmetric_tangentSimplexProjAmbient (c : ℕ) :
    (tangentSimplexProjAmbient c :
      EuclideanSpace ℝ (Fin c) →ₗ[ℝ] EuclideanSpace ℝ (Fin c)).IsSymmetric :=
  inner_tangentSimplexProjAmbient_eq c
/-- `tangentSimplexProjAmbient c` coincides with the Hilbert-space orthogonal projection onto
`TangentSimplex c`. -/
theorem tangentSimplexProjAmbient_eq_starProjection (c : ℕ) [NeZero c] :
    tangentSimplexProjAmbient c = (TangentSimplex c).starProjection :=
  ContinuousLinearMap.ext fun u ↦ (Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (tangentSimplexProjAmbient_mem c u) fun _ hw ↦
      inner_tangentSimplexProjAmbient_sub_self c u hw).symm
theorem norm_tangentSimplexProjAmbient_le (c : ℕ) [NeZero c] (v : EuclideanSpace ℝ (Fin c)) :
    ‖tangentSimplexProjAmbient c v‖ ≤ ‖v‖ := by
  have horth : inner ℝ (tangentSimplexProjAmbient c v) (v - tangentSimplexProjAmbient c v) = 0 := by
    rw [real_inner_comm]
    exact inner_tangentSimplexProjAmbient_sub_self c v (tangentSimplexProjAmbient_mem c v)
  have hsq : ‖v‖ ^ 2 =
      ‖tangentSimplexProjAmbient c v‖ ^ 2 + ‖v - tangentSimplexProjAmbient c v‖ ^ 2 := by
    conv_lhs => rw [show v = tangentSimplexProjAmbient c v + (v - tangentSimplexProjAmbient c v)
      by abel]
    rw [norm_add_sq_real, horth, mul_zero, add_zero]
  nlinarith [norm_nonneg (tangentSimplexProjAmbient c v), norm_nonneg v,
    sq_nonneg ‖v - tangentSimplexProjAmbient c v‖]
theorem norm_tangentSimplexProj_le (c : ℕ) [NeZero c] (v : EuclideanSpace ℝ (Fin c)) :
    ‖tangentSimplexProj c v‖ ≤ ‖v‖ := norm_tangentSimplexProjAmbient_le c v
theorem tangentSimplexProjAmbient_eq_zero_iff (c : ℕ) [NeZero c] (v : EuclideanSpace ℝ (Fin c)) :
    tangentSimplexProjAmbient c v = 0 ↔ v ∈ Submodule.span ℝ {barycenterVec c} := by
  rw [Submodule.mem_span_singleton]
  refine ⟨fun hv ↦ ⟨∑ k : Fin c, v k, ?_⟩, fun ⟨α, hα⟩ ↦ ?_⟩
  · have hsub := tangentSimplexProjAmbient_apply c v
    rw [hv] at hsub; exact (sub_eq_zero.mp hsub.symm).symm
  · rw [← hα, map_smul, tangentSimplexProjAmbient_barycenterVec, smul_zero]
theorem ker_tangentSimplexProjAmbient (c : ℕ) [NeZero c] :
    LinearMap.ker (tangentSimplexProjAmbient c).toLinearMap =
      Submodule.span ℝ {barycenterVec c} :=
  Submodule.ext fun v ↦ tangentSimplexProjAmbient_eq_zero_iff c v
theorem ker_tangentSimplexProj (c : ℕ) [NeZero c] :
    LinearMap.ker (tangentSimplexProj c).toLinearMap = Submodule.span ℝ {barycenterVec c} := by
  ext v; change tangentSimplexProj c v = 0 ↔ _
  rw [Subtype.ext_iff, tangentSimplexProj_coe, Submodule.coe_zero]
  exact tangentSimplexProjAmbient_eq_zero_iff c v
theorem surjective_tangentSimplexProj (c : ℕ) [NeZero c] :
    Function.Surjective (tangentSimplexProj c) :=
  fun v ↦ ⟨v.1, tangentSimplexProj_coe_tangent c v⟩
theorem range_tangentSimplexProj (c : ℕ) [NeZero c] :
    LinearMap.range (tangentSimplexProj c).toLinearMap = ⊤ :=
  LinearMap.range_eq_top.mpr (surjective_tangentSimplexProj c)
theorem range_tangentSimplexProjAmbient (c : ℕ) [NeZero c] :
    LinearMap.range (tangentSimplexProjAmbient c).toLinearMap = TangentSimplex c := by
  ext v; simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe]
  exact ⟨fun ⟨u, hu⟩ ↦ hu ▸ tangentSimplexProjAmbient_mem c u,
    fun hv ↦ ⟨v, tangentSimplexProjAmbient_eq_self hv⟩⟩

end TangentSpace

section Simplices

/-- Open `(c - 1)`-dimensional probability simplex `{p ∈ ℝ^c | ∑ j, p j = 1 ∧ ∀ j, 0 < p j}`. -/
@[ext]
structure OpenSimplex (c : ℕ) where
  /-- Underlying vector in `EuclideanSpace ℝ (Fin c)`. -/
  val : EuclideanSpace ℝ (Fin c)
  /-- Coordinates sum to `1`. -/
  sum_eq_one' : ∑ j : Fin c, val j = 1
  /-- Every coordinate is strictly positive. -/
  pos' : ∀ j : Fin c, 0 < val j
instance (c : ℕ) : FunLike (OpenSimplex c) (Fin c) ℝ where
  coe p j := p.val j
  coe_injective _ _ h := OpenSimplex.ext (PiLp.ext (congrFun h))
@[ext] theorem OpenSimplex.ext_apply {c : ℕ} {p q : OpenSimplex c}
    (h : ∀ j : Fin c, p j = q j) : p = q := DFunLike.ext p q h
@[simp] theorem OpenSimplex.coe_val {c : ℕ} (p : OpenSimplex c) (j : Fin c) :
    p.val j = p j := rfl
@[simp] theorem OpenSimplex.sum_eq_one {c : ℕ} (p : OpenSimplex c) :
    ∑ j : Fin c, p j = 1 := p.sum_eq_one'
theorem OpenSimplex.pos {c : ℕ} (p : OpenSimplex c) (j : Fin c) : 0 < p j := p.pos' j
theorem OpenSimplex.nonneg {c : ℕ} (p : OpenSimplex c) (j : Fin c) : 0 ≤ p j := (p.pos j).le
theorem OpenSimplex.ne_zero {c : ℕ} (p : OpenSimplex c) (j : Fin c) : p j ≠ 0 := (p.pos j).ne'
theorem OpenSimplex.le_one {c : ℕ} (p : OpenSimplex c) (j : Fin c) : p j ≤ 1 :=
  (Finset.single_le_sum (fun k _ ↦ p.nonneg k) (Finset.mem_univ j)).trans_eq p.sum_eq_one
theorem OpenSimplex.lt_one {c : ℕ} (hc : 2 ≤ c) (p : OpenSimplex c) (j : Fin c) : p j < 1 := by
  let k : Fin c := ⟨(j.1 + 1) % c, Nat.mod_lt _ (by omega)⟩
  have hjk : j ≠ k := fun h ↦ by
    have hval : j.1 = (j.1 + 1) % c := congrArg Fin.val h
    rcases (by omega : j.1 + 1 < c ∨ j.1 + 1 = c) with h1 | h2
    · rw [Nat.mod_eq_of_lt h1] at hval; omega
    · rw [h2, Nat.mod_self] at hval; omega
  have hsum := Finset.add_le_sum (fun i _ ↦ p.nonneg i) (Finset.mem_univ j) (Finset.mem_univ k) hjk
  rw [p.sum_eq_one] at hsum; linarith [p.pos k]
instance (c : ℕ) : TopologicalSpace (OpenSimplex c) :=
  TopologicalSpace.induced OpenSimplex.val inferInstance
theorem OpenSimplex.isInducing_val (c : ℕ) :
    Topology.IsInducing (OpenSimplex.val : OpenSimplex c → EuclideanSpace ℝ (Fin c)) := ⟨rfl⟩
theorem OpenSimplex.val_injective (c : ℕ) :
    Function.Injective (OpenSimplex.val : OpenSimplex c → EuclideanSpace ℝ (Fin c)) :=
  fun _ _ h ↦ OpenSimplex.ext h
theorem OpenSimplex.isEmbedding_val (c : ℕ) :
    Topology.IsEmbedding (OpenSimplex.val : OpenSimplex c → EuclideanSpace ℝ (Fin c)) :=
  ⟨OpenSimplex.isInducing_val c, OpenSimplex.val_injective c⟩
@[continuity, fun_prop] theorem OpenSimplex.continuous_val (c : ℕ) :
    Continuous (OpenSimplex.val : OpenSimplex c → EuclideanSpace ℝ (Fin c)) :=
  continuous_induced_dom
@[continuity, fun_prop] theorem OpenSimplex.continuous_apply (c : ℕ) (j : Fin c) :
    Continuous (fun p : OpenSimplex c ↦ p j) :=
  (coordProj c j).continuous.comp (OpenSimplex.continuous_val c)
instance (c : ℕ) : T3Space (OpenSimplex c) := (OpenSimplex.isEmbedding_val c).t3Space
instance (c : ℕ) : SecondCountableTopology (OpenSimplex c) :=
  (OpenSimplex.isEmbedding_val c).secondCountableTopology

/-- Uniform barycenter `(1/c, …, 1/c)` in `OpenSimplex c`. -/
@[expose] def barycenterSimplex (c : ℕ) [NeZero c] : OpenSimplex c where
  val := barycenterVec c
  sum_eq_one' := sum_barycenterVec c
  pos' _ := inv_pos.2 (Nat.cast_pos.2 (NeZero.pos c))
@[simp] theorem barycenterSimplex_val (c : ℕ) [NeZero c] :
    (barycenterSimplex c).val = barycenterVec c := rfl
@[simp] theorem barycenterSimplex_apply (c : ℕ) [NeZero c] (j : Fin c) :
    barycenterSimplex c j = (c : ℝ)⁻¹ := rfl
instance (c : ℕ) [NeZero c] : Nonempty (OpenSimplex c) := ⟨barycenterSimplex c⟩
instance (c : ℕ) [NeZero c] : PathConnectedSpace (OpenSimplex c) where
  nonempty := inferInstance
  joined p q := ⟨{
    toFun := fun t ↦
      { val := (1 - (t : ℝ)) • p.val + (t : ℝ) • q.val
        sum_eq_one' := by
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
            ← Finset.mul_sum, OpenSimplex.coe_val, OpenSimplex.sum_eq_one]; ring
        pos' := fun j ↦ by
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, OpenSimplex.coe_val]
          rcases eq_or_lt_of_le t.2.1 with htz | htp
          · rw [← htz]; simpa using p.pos j
          · linarith [mul_nonneg (sub_nonneg.2 t.2.2) (p.nonneg j), mul_pos htp (q.pos j)] }
    continuous_toFun := by rw [(OpenSimplex.isInducing_val c).continuous_iff]; fun_prop
    source' := by ext j; simp
    target' := by ext j; simp }⟩
instance (c : ℕ) [NeZero c] : PreconnectedSpace (OpenSimplex c) := inferInstance

/-- Closed `(c - 1)`-dimensional probability simplex `{p ∈ ℝ^c | ∑ j, p j = 1 ∧ ∀ j, 0 ≤ p j}`.
-/
@[ext]
structure ClosedSimplex (c : ℕ) where
  /-- Underlying vector in `EuclideanSpace ℝ (Fin c)`. -/
  val : EuclideanSpace ℝ (Fin c)
  /-- Coordinates sum to `1`. -/
  sum_eq_one' : ∑ j : Fin c, val j = 1
  /-- Every coordinate is nonnegative. -/
  nonneg' : ∀ j : Fin c, 0 ≤ val j
instance (c : ℕ) : FunLike (ClosedSimplex c) (Fin c) ℝ where
  coe p j := p.val j
  coe_injective _ _ h := ClosedSimplex.ext (PiLp.ext (congrFun h))
@[ext] theorem ClosedSimplex.ext_apply {c : ℕ} {p q : ClosedSimplex c}
    (h : ∀ j : Fin c, p j = q j) : p = q := DFunLike.ext p q h
@[simp] theorem ClosedSimplex.coe_val {c : ℕ} (p : ClosedSimplex c) (j : Fin c) :
    p.val j = p j := rfl
@[simp] theorem ClosedSimplex.sum_eq_one {c : ℕ} (p : ClosedSimplex c) :
    ∑ j : Fin c, p j = 1 := p.sum_eq_one'
theorem ClosedSimplex.nonneg {c : ℕ} (p : ClosedSimplex c) (j : Fin c) : 0 ≤ p j := p.nonneg' j
theorem ClosedSimplex.le_one {c : ℕ} (p : ClosedSimplex c) (j : Fin c) : p j ≤ 1 :=
  (Finset.single_le_sum (fun k _ ↦ p.nonneg k) (Finset.mem_univ j)).trans_eq p.sum_eq_one
instance (c : ℕ) : TopologicalSpace (ClosedSimplex c) :=
  TopologicalSpace.induced ClosedSimplex.val inferInstance
theorem ClosedSimplex.isInducing_val (c : ℕ) :
    Topology.IsInducing (ClosedSimplex.val : ClosedSimplex c → EuclideanSpace ℝ (Fin c)) := ⟨rfl⟩
theorem ClosedSimplex.val_injective (c : ℕ) :
    Function.Injective (ClosedSimplex.val : ClosedSimplex c → EuclideanSpace ℝ (Fin c)) :=
  fun _ _ h ↦ ClosedSimplex.ext h
theorem ClosedSimplex.isEmbedding_val (c : ℕ) :
    Topology.IsEmbedding (ClosedSimplex.val : ClosedSimplex c → EuclideanSpace ℝ (Fin c)) :=
  ⟨ClosedSimplex.isInducing_val c, ClosedSimplex.val_injective c⟩
@[continuity, fun_prop] theorem ClosedSimplex.continuous_val (c : ℕ) :
    Continuous (ClosedSimplex.val : ClosedSimplex c → EuclideanSpace ℝ (Fin c)) :=
  continuous_induced_dom
@[continuity, fun_prop] theorem ClosedSimplex.continuous_apply (c : ℕ) (j : Fin c) :
    Continuous (fun p : ClosedSimplex c ↦ p j) :=
  (coordProj c j).continuous.comp (ClosedSimplex.continuous_val c)
instance (c : ℕ) : T3Space (ClosedSimplex c) := (ClosedSimplex.isEmbedding_val c).t3Space
instance (c : ℕ) : SecondCountableTopology (ClosedSimplex c) :=
  (ClosedSimplex.isEmbedding_val c).secondCountableTopology

private theorem isClosed_range_closedSimplex_val (c : ℕ) :
    IsClosed (Set.range (ClosedSimplex.val : ClosedSimplex c → EuclideanSpace ℝ (Fin c))) := by
  have heq : Set.range (ClosedSimplex.val : ClosedSimplex c → EuclideanSpace ℝ (Fin c)) =
      {x : EuclideanSpace ℝ (Fin c) | ∑ j : Fin c, x j = 1} ∩
        ⋂ j : Fin c, {x : EuclideanSpace ℝ (Fin c) | 0 ≤ x j} := by
    ext x; simp only [Set.mem_range, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter]
    exact ⟨fun ⟨p, hp⟩ ↦ hp ▸ ⟨p.sum_eq_one, p.nonneg⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨x, h1, h2⟩, rfl⟩⟩
  rw [heq]
  exact (isClosed_eq (by fun_prop) continuous_const).inter
    (isClosed_iInter fun j ↦ isClosed_le continuous_const (coordProj c j).continuous)
instance (c : ℕ) : CompactSpace (ClosedSimplex c) := by
  rw [← isCompact_univ_iff, (ClosedSimplex.isEmbedding_val c).isCompact_iff, Set.image_univ]
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_range_closedSimplex_val c)
    ((Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin c))) (r := √(c : ℝ))).subset
      fun x ⟨p, hp⟩ ↦ ?_)
  subst hp; rw [Metric.mem_closedBall, dist_zero_right]
  have hsq : ‖p.val‖ ^ 2 ≤ (c : ℝ) := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ j : Fin c, ‖p.val j‖ ^ 2
        ≤ ∑ _j : Fin c, (1 : ℝ) ^ 2 := Finset.sum_le_sum fun j _ ↦ by
          rw [ClosedSimplex.coe_val, Real.norm_of_nonneg (p.nonneg j)]
          exact sq_le_sq' (by linarith [p.nonneg j]) (p.le_one j)
      _ = (c : ℝ) := by simp
  exact (Real.sqrt_sq (norm_nonneg _)).symm.le.trans (Real.sqrt_le_sqrt hsq)

/-- Inclusion of the open probability simplex into the closed probability simplex. -/
@[expose] def ClosedSimplex.ofOpen {c : ℕ} (p : OpenSimplex c) : ClosedSimplex c where
  val := p.val
  sum_eq_one' := p.sum_eq_one
  nonneg' := p.nonneg
@[simp] theorem ClosedSimplex.coe_ofOpen {c : ℕ} (p : OpenSimplex c) :
    (ClosedSimplex.ofOpen p).val = p.val := rfl
@[simp] theorem ClosedSimplex.ofOpen_apply {c : ℕ} (p : OpenSimplex c) (j : Fin c) :
    ClosedSimplex.ofOpen p j = p j := rfl
theorem ClosedSimplex.ofOpen_injective (c : ℕ) :
    Function.Injective (ClosedSimplex.ofOpen : OpenSimplex c → ClosedSimplex c) :=
  fun _ _ h ↦ OpenSimplex.ext (congrArg ClosedSimplex.val h)

theorem closure_range_openSimplex_val (c : ℕ) [NeZero c] :
    closure (Set.range (fun p : OpenSimplex c ↦ p.val)) =
      Set.range (fun p : ClosedSimplex c ↦ p.val) := by
  refine Subset.antisymm ((isClosed_range_closedSimplex_val c).closure_subset_iff.mpr
    fun _ ⟨p, hp⟩ ↦ hp ▸ ⟨ClosedSimplex.ofOpen p, rfl⟩) fun _ ⟨q, hq⟩ ↦ ?_
  subst hq; rw [Metric.mem_closure_iff]; intro ε hε
  let δ : ℝ := min (1 / 2 : ℝ) (ε / (2 * (‖q.val‖ + ‖barycenterVec c‖ + 1)))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos hε (by positivity))
  have hδ_lt_one : δ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  let p : OpenSimplex c :=
    { val := (1 - δ) • q.val + δ • barycenterVec c
      sum_eq_one' := by
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum, ClosedSimplex.coe_val, ClosedSimplex.sum_eq_one, sum_barycenterVec]
        ring
      pos' := fun j ↦ by
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ClosedSimplex.coe_val,
          barycenterVec_apply]
        linarith [mul_nonneg (sub_nonneg.2 hδ_lt_one.le) (q.nonneg j),
          mul_pos hδ_pos (inv_pos.2 (Nat.cast_pos.2 (NeZero.pos c)))] }
  refine ⟨p.val, ⟨p, rfl⟩, ?_⟩
  have hdiff : q.val - p.val = δ • (q.val - barycenterVec c) := by
    ext j; simp only [p, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  rw [dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg hδ_pos.le]
  have hden_pos : 0 < ‖q.val‖ + ‖barycenterVec c‖ + 1 := by positivity
  calc δ * ‖q.val - barycenterVec c‖
      ≤ (ε / (2 * (‖q.val‖ + ‖barycenterVec c‖ + 1))) * (‖q.val‖ + ‖barycenterVec c‖ + 1) :=
        mul_le_mul (min_le_right _ _)
          ((norm_sub_le _ _).trans (le_add_of_nonneg_right zero_le_one))
          (norm_nonneg _) (by positivity)
    _ = ε / 2 := by field_simp
    _ < ε := half_lt_self hε

/-- `ClosedSimplex.ofOpen` is a dense topological embedding of `OpenSimplex c` into
`ClosedSimplex c`. -/
theorem ClosedSimplex.isDenseInducing_ofOpen (c : ℕ) [NeZero c] :
    IsDenseInducing (ClosedSimplex.ofOpen : OpenSimplex c → ClosedSimplex c) where
  eq_induced := (induced_compose (g := ClosedSimplex.val) (f := ClosedSimplex.ofOpen)).symm
  dense q := by
    rw [(ClosedSimplex.isInducing_val c).closure_eq_preimage_closure_image, Set.mem_preimage,
      ← Set.range_comp]
    change q.val ∈ closure (Set.range (fun p : OpenSimplex c ↦ p.val))
    rw [closure_range_openSimplex_val]; exact ⟨q, rfl⟩

end Simplices

section ManifoldStructure

/-- Construct an `OpenSimplex c` from `v : TangentSimplex c` satisfying `-(1/c) < v j`. -/
@[expose] def simplexChartInv {c : ℕ} [NeZero c] (v : TangentSimplex c)
    (hv : ∀ j : Fin c, -(c : ℝ)⁻¹ < v.1 j) : OpenSimplex c where
  val := v.1 + barycenterVec c
  sum_eq_one' := by
    simp only [PiLp.add_apply, Finset.sum_add_distrib, TangentSimplex.sum_coe,
      sum_barycenterVec, zero_add]
  pos' j := by simp only [PiLp.add_apply, barycenterVec_apply]; linarith [hv j]

/-- Global centered $m$-chart `OpenSimplex c → TangentSimplex c`, sending
`p ↦ p.val - barycenterVec c`. -/
@[expose] def simplexChart (c : ℕ) [NeZero c] :
    OpenPartialHomeomorph (OpenSimplex c) (TangentSimplex c) where
  toFun p := ⟨p.val - barycenterVec c, by
    rw [mem_tangentSimplex_iff]
    simp only [PiLp.sub_apply, Finset.sum_sub_distrib, OpenSimplex.coe_val, OpenSimplex.sum_eq_one,
      sum_barycenterVec, sub_self]⟩
  invFun v := by
    classical
    exact if hv : ∀ j : Fin c, -(c : ℝ)⁻¹ < v.1 j then simplexChartInv v hv else barycenterSimplex c
  source := Set.univ
  target := {v : TangentSimplex c | ∀ j : Fin c, -(c : ℝ)⁻¹ < v.1 j}
  map_source' p _ j := by
    simp only [PiLp.sub_apply, OpenSimplex.coe_val, barycenterVec_apply]; linarith [p.pos j]
  map_target' _ _ := Set.mem_univ _
  left_inv' p _ := by
    classical
    split_ifs with hp
    · ext j; simp [simplexChartInv]
    · exfalso; exact hp fun j ↦ by
        simp only [PiLp.sub_apply, OpenSimplex.coe_val, barycenterVec_apply]; linarith [p.pos j]
  right_inv' v hv := by
    classical
    split_ifs with hv'
    · ext j; simp [simplexChartInv]
    · exact absurd hv hv'
  open_source := isOpen_univ
  open_target := by
    rw [show {v : TangentSimplex c | ∀ j : Fin c, -(c : ℝ)⁻¹ < v.1 j} =
        ⋂ j : Fin c, {v : TangentSimplex c | -(c : ℝ)⁻¹ < v.1 j} by ext v; simp]
    exact isOpen_iInter_of_finite fun j ↦
      isOpen_lt continuous_const ((coordProj c j).continuous.comp continuous_subtype_val)
  continuousOn_toFun :=
    ((OpenSimplex.continuous_val c).sub continuous_const).subtype_mk _ |>.continuousOn
  continuousOn_invFun := by
    classical
    rw [(OpenSimplex.isInducing_val c).continuousOn_iff]
    refine (continuous_subtype_val.add (continuous_const (y := barycenterVec c))).continuousOn.congr
      fun v hv ↦ ?_
    change (if h : ∀ j : Fin c, -(c : ℝ)⁻¹ < v.1 j then simplexChartInv v h else
      barycenterSimplex c).val = v.1 + barycenterVec c
    split_ifs with h
    · rfl
    · exact absurd hv h
@[simp] theorem simplexChart_source (c : ℕ) [NeZero c] : (simplexChart c).source = Set.univ := rfl
@[simp] theorem simplexChart_target (c : ℕ) [NeZero c] :
    (simplexChart c).target = {v : TangentSimplex c | ∀ j : Fin c, -(c : ℝ)⁻¹ < v.1 j} := rfl
@[simp] theorem coe_simplexChart_apply (c : ℕ) [NeZero c] (p : OpenSimplex c) :
    (simplexChart c p : EuclideanSpace ℝ (Fin c)) = p.val - barycenterVec c := rfl
@[simp] theorem simplexChart_apply_coord (c : ℕ) [NeZero c] (p : OpenSimplex c) (j : Fin c) :
    (simplexChart c p).1 j = p j - (c : ℝ)⁻¹ := rfl
@[simp] theorem simplexChart_barycenter (c : ℕ) [NeZero c] :
    simplexChart c (barycenterSimplex c) = 0 := by ext j; simp
theorem coe_simplexChart_symm_apply (c : ℕ) [NeZero c] {v : TangentSimplex c}
    (hv : v ∈ (simplexChart c).target) : ((simplexChart c).symm v).val = v.1 + barycenterVec c := by
  classical
  change (if h : ∀ j : Fin c, -(c : ℝ)⁻¹ < v.1 j then simplexChartInv v h else
    barycenterSimplex c).val = v.1 + barycenterVec c
  split_ifs with h
  · rfl
  · exact absurd hv h
theorem simplexChart_symm_apply_coord (c : ℕ) [NeZero c] {v : TangentSimplex c}
    (hv : v ∈ (simplexChart c).target) (j : Fin c) :
    (simplexChart c).symm v j = v.1 j + (c : ℝ)⁻¹ := by
  rw [← OpenSimplex.coe_val, coe_simplexChart_symm_apply c hv]; rfl
theorem convex_simplexChart_target (c : ℕ) [NeZero c] : Convex ℝ (simplexChart c).target := by
  rw [simplexChart_target, show {v : TangentSimplex c | ∀ j : Fin c, -(c : ℝ)⁻¹ < v.1 j} =
      ⋂ j : Fin c, ((coordProj c j).comp (TangentSimplex c).subtypeL) ⁻¹' Set.Ioi (-(c : ℝ)⁻¹)
    by ext v; simp]
  exact convex_iInter fun j ↦ (convex_Ioi _).linear_preimage _

instance (c : ℕ) [NeZero c] : ChartedSpace (TangentSimplex c) (OpenSimplex c) where
  atlas := {simplexChart c}
  chartAt _ := simplexChart c
  mem_chart_source _ := Set.mem_univ _
  chart_mem_atlas _ := Set.mem_singleton _
@[simp] theorem chartAt_openSimplex (c : ℕ) [NeZero c] (p : OpenSimplex c) :
    chartAt (TangentSimplex c) p = simplexChart c := rfl
instance (c : ℕ) [NeZero c] (r : ℕ∞ω) : IsManifold 𝓘(ℝ, TangentSimplex c) r (OpenSimplex c) where
  compatible {e₁ e₂} he₁ he₂ := by
    change e₁ ∈ ({simplexChart c} : Set _) at he₁
    change e₂ ∈ ({simplexChart c} : Set _) at he₂
    rw [Set.mem_singleton_iff] at he₁ he₂; subst he₁ he₂
    rw [contDiffGroupoid, mem_groupoid_of_pregroupoid]
    refine ⟨?_, ?_⟩ <;>
    · simp only [mfld_simps]
      exact contDiffOn_id.congr fun v hv ↦ (simplexChart c).right_inv hv.1.1
instance (c : ℕ) [NeZero c] :
    BoundarylessManifold 𝓘(ℝ, TangentSimplex c) (OpenSimplex c) := inferInstance
theorem OpenSimplex.contMDiff_val (c : ℕ) [NeZero c] (r : ℕ∞ω) :
    ContMDiff 𝓘(ℝ, TangentSimplex c) 𝓘(ℝ, EuclideanSpace ℝ (Fin c)) r
      (OpenSimplex.val : OpenSimplex c → EuclideanSpace ℝ (Fin c)) := by
  rw [show (OpenSimplex.val : OpenSimplex c → EuclideanSpace ℝ (Fin c)) =
      (fun v : TangentSimplex c ↦ (v : EuclideanSpace ℝ (Fin c)) + barycenterVec c) ∘
        simplexChart c by ext p j; simp]
  intro p
  exact (((TangentSimplex c).subtypeL.contDiff.add contDiff_const).contMDiff _).comp p
    (contMDiffAt_of_mem_maximalAtlas (chart_mem_maximalAtlas p) (mem_chart_source _ p))

private theorem simplexChart_comp_eq (c : ℕ) [NeZero c] {M : Type*} (f : M → OpenSimplex c) :
    simplexChart c ∘ f =
      (fun x : EuclideanSpace ℝ (Fin c) ↦ tangentSimplexProj c (x - barycenterVec c)) ∘
        (OpenSimplex.val ∘ f) := by ext y j; simp

section OpenSimplexMaps
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

theorem contMDiffWithinAt_openSimplex_iff
    {c : ℕ} [NeZero c] {r : ℕ∞ω} {f : M → OpenSimplex c} {s : Set M} {x : M} :
    ContMDiffWithinAt I 𝓘(ℝ, TangentSimplex c) r f s x ↔
      ContMDiffWithinAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin c)) r (OpenSimplex.val ∘ f) s x := by
  refine ⟨fun hf ↦ (OpenSimplex.contMDiff_val c r (f x)).comp_contMDiffWithinAt x hf, fun hf ↦ ?_⟩
  have hchart : ContMDiffWithinAt I 𝓘(ℝ, TangentSimplex c) r (simplexChart c ∘ f) s x := by
    rw [simplexChart_comp_eq]
    exact (((tangentSimplexProj c).contDiff.comp (contDiff_id.sub contDiff_const)).contMDiff
      _).comp_contMDiffWithinAt x hf
  have hsymm : ContMDiffAt 𝓘(ℝ, TangentSimplex c) 𝓘(ℝ, TangentSimplex c) r
      (simplexChart c).symm (simplexChart c (f x)) :=
    contMDiffAt_symm_of_mem_maximalAtlas (chart_mem_maximalAtlas (f x))
      ((simplexChart c).map_source (Set.mem_univ _))
  exact (hsymm.comp_contMDiffWithinAt x hchart).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y ↦ ((simplexChart c).left_inv (Set.mem_univ y)).symm)
    ((simplexChart c).left_inv (Set.mem_univ (f x))).symm
theorem contMDiffAt_openSimplex_iff
    {c : ℕ} [NeZero c] {r : ℕ∞ω} {f : M → OpenSimplex c} {x : M} :
    ContMDiffAt I 𝓘(ℝ, TangentSimplex c) r f x ↔
      ContMDiffAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin c)) r (OpenSimplex.val ∘ f) x := by
  simp only [← contMDiffWithinAt_univ, contMDiffWithinAt_openSimplex_iff]
theorem contMDiffOn_openSimplex_iff
    {c : ℕ} [NeZero c] {r : ℕ∞ω} {f : M → OpenSimplex c} {s : Set M} :
    ContMDiffOn I 𝓘(ℝ, TangentSimplex c) r f s ↔
      ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin c)) r (OpenSimplex.val ∘ f) s :=
  forall₂_congr fun _ _ ↦ contMDiffWithinAt_openSimplex_iff
theorem contMDiff_openSimplex_iff
    {c : ℕ} [NeZero c] {r : ℕ∞ω} {f : M → OpenSimplex c} :
    ContMDiff I 𝓘(ℝ, TangentSimplex c) r f ↔
      ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin c)) r (OpenSimplex.val ∘ f) :=
  forall_congr' fun _ ↦ contMDiffAt_openSimplex_iff
theorem mdifferentiableAt_openSimplex_iff {c : ℕ} [NeZero c] {f : M → OpenSimplex c} {x : M} :
    MDifferentiableAt I 𝓘(ℝ, TangentSimplex c) f x ↔
      MDifferentiableAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin c)) (OpenSimplex.val ∘ f) x := by
  refine ⟨fun hf ↦ ((OpenSimplex.contMDiff_val c 1).mdifferentiableAt one_ne_zero).comp x hf,
    fun hf ↦ ?_⟩
  have hchart : MDifferentiableAt I 𝓘(ℝ, TangentSimplex c) (simplexChart c ∘ f) x := by
    rw [simplexChart_comp_eq]
    exact (((tangentSimplexProj c).contDiff.comp
      (contDiff_id.sub contDiff_const)).contMDiff.mdifferentiable one_ne_zero _).comp x hf
  have hsymm : MDifferentiableAt 𝓘(ℝ, TangentSimplex c) 𝓘(ℝ, TangentSimplex c)
      (simplexChart c).symm (simplexChart c (f x)) :=
    (contMDiffAt_symm_of_mem_maximalAtlas (n := 1) (chart_mem_maximalAtlas (f x))
      ((simplexChart c).map_source (Set.mem_univ _))).mdifferentiableAt one_ne_zero
  exact (hsymm.comp x hchart).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y ↦ ((simplexChart c).left_inv (Set.mem_univ y)).symm)
theorem mdifferentiable_openSimplex_iff {c : ℕ} [NeZero c] {f : M → OpenSimplex c} :
    MDifferentiable I 𝓘(ℝ, TangentSimplex c) f ↔
      MDifferentiable I 𝓘(ℝ, EuclideanSpace ℝ (Fin c)) (OpenSimplex.val ∘ f) :=
  forall_congr' fun _ ↦ mdifferentiableAt_openSimplex_iff
theorem mfderiv_openSimplex_val (c : ℕ) [NeZero c] (p : OpenSimplex c) :
    mfderiv 𝓘(ℝ, TangentSimplex c) 𝓘(ℝ, EuclideanSpace ℝ (Fin c)) OpenSimplex.val p =
      (TangentSimplex c).subtypeL := by
  let f₁ : TangentSimplex c → EuclideanSpace ℝ (Fin c) :=
    fun v ↦ (TangentSimplex c).subtypeL v + barycenterVec c
  let f₂ : OpenSimplex c → TangentSimplex c := extChartAt 𝓘(ℝ, TangentSimplex c) p
  have heq : (OpenSimplex.val : OpenSimplex c → EuclideanSpace ℝ (Fin c)) = f₁ ∘ f₂ := by
    ext q j; simp [f₁, f₂]
  have hf₁ : MDifferentiableAt 𝓘(ℝ, TangentSimplex c) 𝓘(ℝ, EuclideanSpace ℝ (Fin c)) f₁ (f₂ p) :=
    ((TangentSimplex c).subtypeL.contDiff.add contDiff_const).contMDiff.mdifferentiable
      one_ne_zero _
  rw [heq, mfderiv_comp p hf₁ (mdifferentiableAt_extChartAt (mem_chart_source _ p)),
    ((TangentSimplex c).subtypeL.hasFDerivAt.add_const _).hasMFDerivAt.mfderiv,
    mfderiv_extChartAt_self]
  ext v; rfl
theorem mvfderiv_openSimplex_val (c : ℕ) [NeZero c] (p : OpenSimplex c) :
    mvfderiv 𝓘(ℝ, TangentSimplex c) OpenSimplex.val p = (TangentSimplex c).subtypeL := by
  ext v; rw [mvfderiv_apply_eq_mfderiv_apply, mfderiv_openSimplex_val]; rfl
theorem mfderiv_comp_openSimplex_val {c : ℕ} [NeZero c] (f : M → OpenSimplex c) (x : M) :
    mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin c)) (OpenSimplex.val ∘ f) x =
      (TangentSimplex c).subtypeL.comp (mfderiv I 𝓘(ℝ, TangentSimplex c) f x) := by
  by_cases hf : MDifferentiableAt I 𝓘(ℝ, TangentSimplex c) f x
  · rw [mfderiv_comp x ((OpenSimplex.contMDiff_val c 1).mdifferentiableAt one_ne_zero) hf,
      mfderiv_openSimplex_val]; ext v; rfl
  · rw [mfderiv_zero_of_not_mdifferentiableAt hf,
      mfderiv_zero_of_not_mdifferentiableAt (mdifferentiableAt_openSimplex_iff.not.mp hf)]
    ext v; rfl

end OpenSimplexMaps

/-- Helper embedding of `(Fin (c - 1) → ℝ) × ℝ` into `Fin c → ℝ` via `Fin.snoc`. -/
@[expose] def snocCastSucc {c : ℕ} [NeZero c] (μ : Fin (c - 1) → ℝ) (last : ℝ) : Fin c → ℝ :=
  Fin.snoc μ last ∘ Fin.cast (Nat.succ_pred_eq_of_pos (NeZero.pos c)).symm
@[simp] theorem snocCastSucc_castSucc {c : ℕ} [NeZero c] (μ : Fin (c - 1) → ℝ) (last : ℝ)
    (k : Fin (c - 1)) :
    snocCastSucc μ last (k.castSucc.cast (Nat.succ_pred_eq_of_pos (NeZero.pos c))) = μ k := by
  simp [snocCastSucc]
@[simp] theorem snocCastSucc_last {c : ℕ} [NeZero c] (μ : Fin (c - 1) → ℝ) (last : ℝ) :
    snocCastSucc μ last
      ((Fin.last (c - 1)).cast (Nat.succ_pred_eq_of_pos (NeZero.pos c))) = last := by
  simp [snocCastSucc]

private theorem sum_castSucc_add_last {c : ℕ} [NeZero c] (f : Fin c → ℝ) :
    (∑ k : Fin (c - 1), f (k.castSucc.cast (Nat.succ_pred_eq_of_pos (NeZero.pos c)))) +
      f ((Fin.last (c - 1)).cast (Nat.succ_pred_eq_of_pos (NeZero.pos c))) =
      ∑ j : Fin c, f j := by
  let h : (c - 1) + 1 = c := Nat.succ_pred_eq_of_pos (NeZero.pos c)
  rw [← Fin.sum_univ_castSucc (f := fun x : Fin ((c - 1) + 1) ↦ f (x.cast h))]
  exact Fintype.sum_equiv (finCongr h) (fun x : Fin ((c - 1) + 1) ↦ f (x.cast h)) f (fun _ ↦ rfl)
theorem sum_snocCastSucc {c : ℕ} [NeZero c] (μ : Fin (c - 1) → ℝ) (last : ℝ) :
    ∑ j : Fin c, snocCastSucc μ last j = (∑ k : Fin (c - 1), μ k) + last := by
  rw [← sum_castSucc_add_last (snocCastSucc μ last), snocCastSucc_last]; simp
theorem contDiff_snocCastSucc (c : ℕ) [NeZero c] (r : ℕ∞ω)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : E → Fin (c - 1) → ℝ} {last : E → ℝ}
    (hμ : ContDiff ℝ r μ) (hlast : ContDiff ℝ r last) :
    ContDiff ℝ r fun a : E ↦ WithLp.toLp 2 (snocCastSucc (μ a) (last a)) := by
  refine (toEuclideanEquiv c).symm.contDiff.comp (contDiff_pi.mpr fun j ↦ ?_)
  let h : (c - 1) + 1 = c := Nat.succ_pred_eq_of_pos (NeZero.pos c)
  obtain ⟨i, rfl⟩ := (finCongr h).surjective j
  refine Fin.lastCases ?_ ?_ i
  · simp only [finCongr_apply, snocCastSucc_last]; exact hlast
  · intro k; simp only [finCongr_apply, snocCastSucc_castSucc]
    exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (c - 1) ↦ ℝ) k).contDiff.comp hμ

/-- Canonical continuous linear equivalence between `TangentSimplex c` and `Fin (c - 1) → ℝ`,
projecting onto the first `c - 1` coordinates. -/
@[expose] def tangentSimplexEquiv (c : ℕ) [NeZero c] :
    TangentSimplex c ≃L[ℝ] (Fin (c - 1) → ℝ) where
  toFun v k := v.1 (k.castSucc.cast (Nat.succ_pred_eq_of_pos (NeZero.pos c)))
  invFun μ := ⟨WithLp.toLp 2 (snocCastSucc μ (-∑ k : Fin (c - 1), μ k)), by
    rw [mem_tangentSimplex_iff]
    change ∑ j : Fin c, snocCastSucc μ (-∑ k : Fin (c - 1), μ k) j = 0
    rw [sum_snocCastSucc, add_neg_cancel]⟩
  left_inv v := by
    ext j; let h : (c - 1) + 1 = c := Nat.succ_pred_eq_of_pos (NeZero.pos c)
    obtain ⟨i, rfl⟩ := (finCongr h).surjective j
    refine Fin.lastCases ?_ (fun k ↦ by
      simpa only [finCongr_apply] using snocCastSucc_castSucc (fun m ↦ v.1 (m.castSucc.cast h))
        (-∑ m : Fin (c - 1), v.1 (m.castSucc.cast h)) k) i
    have h1 := snocCastSucc_last (fun k ↦ v.1 (k.castSucc.cast h))
      (-∑ k : Fin (c - 1), v.1 (k.castSucc.cast h))
    have h2 := sum_castSucc_add_last (fun x : Fin c ↦ v.1 x)
    have hv2 : ∑ x : Fin c, v.1 x = 0 := v.2
    simp only [finCongr_apply]
    change snocCastSucc (fun k ↦ v.1 (k.castSucc.cast h))
      (-∑ k : Fin (c - 1), v.1 (k.castSucc.cast h)) ((Fin.last (c - 1)).cast h) = _
    linarith
  right_inv μ := by ext k; exact snocCastSucc_castSucc μ (-∑ i : Fin (c - 1), μ i) k
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  continuous_toFun :=
    continuous_pi fun _ ↦ (coordProj c _).continuous.comp continuous_subtype_val
  continuous_invFun := by
    have hlast : ContDiff ℝ 1 (fun μ : Fin (c - 1) → ℝ ↦ -∑ k : Fin (c - 1), μ k) :=
      (ContDiff.sum fun k _ ↦
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (c - 1) ↦ ℝ) k).contDiff).neg
    exact (contDiff_snocCastSucc c 1 contDiff_id hlast).continuous.subtype_mk _
@[simp] theorem tangentSimplexEquiv_symm_coe (c : ℕ) [NeZero c] (μ : Fin (c - 1) → ℝ) :
    ((tangentSimplexEquiv c).symm μ : EuclideanSpace ℝ (Fin c)) =
      WithLp.toLp 2 (snocCastSucc μ (-∑ k : Fin (c - 1), μ k)) := rfl

/-- Construct an `OpenSimplex c` from `(c - 1)` positive coordinates summing to `< 1`. -/
@[expose] def mCoordChartInv {c : ℕ} [NeZero c] (μ : Fin (c - 1) → ℝ)
    (hμ : (∀ k : Fin (c - 1), 0 < μ k) ∧ ∑ k : Fin (c - 1), μ k < 1) : OpenSimplex c where
  val := WithLp.toLp 2 (snocCastSucc μ (1 - ∑ k : Fin (c - 1), μ k))
  sum_eq_one' := by
    change ∑ j : Fin c, snocCastSucc μ (1 - ∑ k : Fin (c - 1), μ k) j = 1
    rw [sum_snocCastSucc, add_sub_cancel]
  pos' j := by
    let h : (c - 1) + 1 = c := Nat.succ_pred_eq_of_pos (NeZero.pos c)
    obtain ⟨i, rfl⟩ := (finCongr h).surjective j
    refine Fin.lastCases ?_ ?_ i
    · change 0 < snocCastSucc μ (1 - ∑ k : Fin (c - 1), μ k) ((Fin.last (c - 1)).cast h)
      rw [snocCastSucc_last]; linarith [hμ.2]
    · intro k
      change 0 < snocCastSucc μ (1 - ∑ i : Fin (c - 1), μ i) (k.castSucc.cast h)
      rw [snocCastSucc_castSucc]; exact hμ.1 k

private theorem mCoord_mem_target {c : ℕ} [NeZero c] (p : OpenSimplex c) :
    (∀ k : Fin (c - 1), 0 < p (k.castSucc.cast (Nat.succ_pred_eq_of_pos (NeZero.pos c)))) ∧
      ∑ k : Fin (c - 1), p (k.castSucc.cast (Nat.succ_pred_eq_of_pos (NeZero.pos c))) < 1 :=
  ⟨fun _ ↦ p.pos _, by
    have hsum := sum_castSucc_add_last (fun j : Fin c ↦ p j)
    have hp1 : ∑ j : Fin c, p j = 1 := p.sum_eq_one
    linarith [p.pos ((Fin.last (c - 1)).cast (Nat.succ_pred_eq_of_pos (NeZero.pos c)))]⟩

private theorem mCoordChart_symm_val_eq_affine (c : ℕ) [NeZero c] (μ : Fin (c - 1) → ℝ) :
    WithLp.toLp 2 (snocCastSucc μ (1 - ∑ k : Fin (c - 1), μ k)) =
      ((TangentSimplex c).subtypeL.comp (tangentSimplexEquiv c).symm.toContinuousLinearMap) μ +
        WithLp.toLp 2 (snocCastSucc (0 : Fin (c - 1) → ℝ) 1) := by
  let h : (c - 1) + 1 = c := Nat.succ_pred_eq_of_pos (NeZero.pos c)
  ext j; obtain ⟨i, rfl⟩ := (finCongr h).surjective j
  refine Fin.lastCases ?_ (fun k ↦ ?_) i <;>
    simp only [finCongr_apply, PiLp.add_apply, ContinuousLinearMap.comp_apply,
      Submodule.coe_subtypeL, Submodule.coe_subtype, ContinuousLinearEquiv.coe_coe,
      tangentSimplexEquiv_symm_coe]
  · change snocCastSucc μ (1 - ∑ k : Fin (c - 1), μ k) ((Fin.last (c - 1)).cast h) =
      snocCastSucc μ (-∑ k : Fin (c - 1), μ k) ((Fin.last (c - 1)).cast h) +
        snocCastSucc (0 : Fin (c - 1) → ℝ) 1 ((Fin.last (c - 1)).cast h)
    simp only [snocCastSucc_last]; ring
  · change snocCastSucc μ (1 - ∑ i : Fin (c - 1), μ i) (k.castSucc.cast h) =
      snocCastSucc μ (-∑ i : Fin (c - 1), μ i) (k.castSucc.cast h) +
        snocCastSucc (0 : Fin (c - 1) → ℝ) 1 (k.castSucc.cast h)
    simp only [snocCastSucc_castSucc, Pi.zero_apply, add_zero]

/-- Standard `(c - 1)`-dimensional $m$-coordinate chart `OpenSimplex c → (Fin (c - 1) → ℝ)`. -/
@[expose] def mCoordChart (c : ℕ) [NeZero c] :
    OpenPartialHomeomorph (OpenSimplex c) (Fin (c - 1) → ℝ) where
  toFun p k := p (k.castSucc.cast (Nat.succ_pred_eq_of_pos (NeZero.pos c)))
  invFun μ := by
    classical
    exact if hμ : (∀ k : Fin (c - 1), 0 < μ k) ∧ ∑ k : Fin (c - 1), μ k < 1 then
      mCoordChartInv μ hμ else barycenterSimplex c
  source := Set.univ
  target := {μ : Fin (c - 1) → ℝ | (∀ k : Fin (c - 1), 0 < μ k) ∧ ∑ k : Fin (c - 1), μ k < 1}
  map_source' p _ := by exact mCoord_mem_target p
  map_target' _ _ := Set.mem_univ _
  left_inv' p _ := by
    classical
    let h : (c - 1) + 1 = c := Nat.succ_pred_eq_of_pos (NeZero.pos c)
    split_ifs with hp'
    · ext j; obtain ⟨i, rfl⟩ := (finCongr h).surjective j
      refine Fin.lastCases ?_ (fun k ↦ ?_) i
      · have h1 := snocCastSucc_last (fun k ↦ p (k.castSucc.cast h))
          (1 - ∑ k : Fin (c - 1), p (k.castSucc.cast h))
        have hsum := sum_castSucc_add_last (fun x : Fin c ↦ p x)
        have hp1 : ∑ x : Fin c, p x = 1 := p.sum_eq_one
        simp only [finCongr_apply]
        change snocCastSucc (fun k ↦ p (k.castSucc.cast h))
          (1 - ∑ k : Fin (c - 1), p (k.castSucc.cast h)) ((Fin.last (c - 1)).cast h) = _
        linarith
      · simp only [finCongr_apply]
        exact snocCastSucc_castSucc (fun m ↦ p (m.castSucc.cast h)) _ k
    · exact absurd (mCoord_mem_target p) hp'
  right_inv' μ hμ := by
    classical
    split_ifs with hμ'
    · ext k; exact snocCastSucc_castSucc μ (1 - ∑ i : Fin (c - 1), μ i) k
    · exact absurd hμ hμ'
  open_source := isOpen_univ
  open_target := by
    rw [show {μ : Fin (c - 1) → ℝ |
          (∀ k : Fin (c - 1), 0 < μ k) ∧ ∑ k : Fin (c - 1), μ k < 1} =
        (⋂ k : Fin (c - 1), {μ : Fin (c - 1) → ℝ | 0 < μ k}) ∩
          {μ : Fin (c - 1) → ℝ | ∑ k : Fin (c - 1), μ k < 1} by ext μ; simp]
    exact (isOpen_iInter_of_finite fun k ↦ isOpen_lt continuous_const (continuous_apply k)).inter
      (isOpen_lt (by fun_prop) continuous_const)
  continuousOn_toFun := (continuous_pi fun _ ↦ OpenSimplex.continuous_apply c _).continuousOn
  continuousOn_invFun := by
    classical
    rw [(OpenSimplex.isInducing_val c).continuousOn_iff]
    have hcont : Continuous (fun μ : Fin (c - 1) → ℝ ↦
        WithLp.toLp 2 (snocCastSucc μ (1 - ∑ k : Fin (c - 1), μ k))) := by
      simp_rw [mCoordChart_symm_val_eq_affine]; fun_prop
    refine hcont.continuousOn.congr fun μ hμ ↦ ?_
    change (if h : (∀ k : Fin (c - 1), 0 < μ k) ∧ ∑ k : Fin (c - 1), μ k < 1 then
      mCoordChartInv μ h else barycenterSimplex c).val = _
    split_ifs with h
    · rfl
    · exact absurd hμ h
@[simp] theorem mCoordChart_source (c : ℕ) [NeZero c] : (mCoordChart c).source = Set.univ := rfl
@[simp] theorem mCoordChart_target (c : ℕ) [NeZero c] :
    (mCoordChart c).target =
      {μ : Fin (c - 1) → ℝ | (∀ k : Fin (c - 1), 0 < μ k) ∧ ∑ k : Fin (c - 1), μ k < 1} := rfl
@[simp] theorem mCoordChart_apply (c : ℕ) [NeZero c] (p : OpenSimplex c) (k : Fin (c - 1)) :
    mCoordChart c p k = p (k.castSucc.cast (Nat.succ_pred_eq_of_pos (NeZero.pos c))) := rfl
theorem coe_mCoordChart_symm_apply (c : ℕ) [NeZero c] {μ : Fin (c - 1) → ℝ}
    (hμ : μ ∈ (mCoordChart c).target) :
    ((mCoordChart c).symm μ).val =
      WithLp.toLp 2 (snocCastSucc μ (1 - ∑ k : Fin (c - 1), μ k)) := by
  classical
  change (if h : (∀ k : Fin (c - 1), 0 < μ k) ∧ ∑ k : Fin (c - 1), μ k < 1 then
    mCoordChartInv μ h else barycenterSimplex c).val = _
  split_ifs with h
  · rfl
  · exact absurd hμ h
theorem convex_mCoordChart_target (c : ℕ) [NeZero c] : Convex ℝ (mCoordChart c).target := by
  let S : (Fin (c - 1) → ℝ) →ₗ[ℝ] ℝ :=
    ∑ k : Fin (c - 1), LinearMap.proj (R := ℝ) (φ := fun _ : Fin (c - 1) ↦ ℝ) k
  rw [mCoordChart_target, show {μ : Fin (c - 1) → ℝ |
        (∀ k : Fin (c - 1), 0 < μ k) ∧ ∑ k : Fin (c - 1), μ k < 1} =
      (⋂ k : Fin (c - 1), (LinearMap.proj (R := ℝ) k) ⁻¹' Set.Ioi 0) ∩ (S ⁻¹' Set.Iio 1)
    by ext μ; simp [S]]
  exact (convex_iInter fun k ↦ (convex_Ioi 0).linear_preimage _).inter
    ((convex_Iio 1).linear_preimage S)

/-- The $(c - 1)$-dimensional $m$-coordinate chart viewed in `TangentSimplex c`. -/
@[expose] def mCoordModelChart (c : ℕ) [NeZero c] :
    OpenPartialHomeomorph (OpenSimplex c) (TangentSimplex c) :=
  (mCoordChart c).trans (tangentSimplexEquiv c).symm.toHomeomorph.toOpenPartialHomeomorph
theorem contMDiffOn_mCoordChart (c : ℕ) [NeZero c] (r : ℕ∞ω) :
    ContMDiffOn 𝓘(ℝ, TangentSimplex c) 𝓘(ℝ, Fin (c - 1) → ℝ) r
      (mCoordChart c) (mCoordChart c).source := by
  refine ContMDiff.contMDiffOn ?_
  change ContMDiff 𝓘(ℝ, TangentSimplex c) 𝓘(ℝ, Fin (c - 1) → ℝ) r (fun p k ↦ mCoordChart c p k)
  rw [contMDiff_pi_module_iff]
  exact fun k ↦ (coordProj c _).contDiff.contMDiff.comp (OpenSimplex.contMDiff_val c r)
theorem contMDiffOn_mCoordChart_symm (c : ℕ) [NeZero c] (r : ℕ∞ω) :
    ContMDiffOn 𝓘(ℝ, Fin (c - 1) → ℝ) 𝓘(ℝ, TangentSimplex c) r
      (mCoordChart c).symm (mCoordChart c).target := by
  rw [contMDiffOn_openSimplex_iff]
  have haff : ContDiff ℝ r (fun μ : Fin (c - 1) → ℝ ↦
      ((TangentSimplex c).subtypeL.comp (tangentSimplexEquiv c).symm.toContinuousLinearMap) μ +
        WithLp.toLp 2 (snocCastSucc (0 : Fin (c - 1) → ℝ) 1)) :=
    ((TangentSimplex c).subtypeL.comp
      (tangentSimplexEquiv c).symm.toContinuousLinearMap).contDiff.add contDiff_const
  exact haff.contMDiff.contMDiffOn.congr fun μ hμ ↦ by
    rw [Function.comp_apply, coe_mCoordChart_symm_apply c hμ, mCoordChart_symm_val_eq_affine]
theorem mCoordModelChart_mem_maximalAtlas (c : ℕ) [NeZero c] (r : ℕ∞ω) :
    mCoordModelChart c ∈ maximalAtlas 𝓘(ℝ, TangentSimplex c) r (OpenSimplex c) := by
  rw [IsManifold.mem_maximalAtlas_iff_contMDiffOn]
  refine ⟨((tangentSimplexEquiv c).symm.contDiff.contMDiff.comp_contMDiffOn
    (contMDiffOn_mCoordChart c r)).mono Set.inter_subset_left, ?_⟩
  refine (contMDiffOn_mCoordChart_symm c r).comp
    (tangentSimplexEquiv c).contDiff.contMDiff.contMDiffOn fun v hv ↦ ?_
  rw [mCoordModelChart, OpenPartialHomeomorph.trans_target, Set.mem_inter_iff,
    Set.mem_preimage] at hv
  simpa using hv.2

end ManifoldStructure

section ExponentialCoordinates

/-- Positivity of the exponential partition function `∑ k, p k * exp (v k)` on `OpenSimplex c`. -/
theorem sum_mul_exp_pos {c : ℕ} (p : OpenSimplex c) (v : EuclideanSpace ℝ (Fin c)) :
    0 < ∑ k : Fin c, p k * Real.exp (v k) := by
  have hne : (Finset.univ : Finset (Fin c)).Nonempty := by
    rw [Finset.univ_nonempty_iff]
    by_contra hempty
    have := not_nonempty_iff.mp hempty
    have hsum := p.sum_eq_one; simp at hsum
  obtain ⟨k₀, _⟩ := hne
  exact lt_of_lt_of_le (mul_pos (p.pos k₀) (Real.exp_pos (v k₀)))
    (Finset.single_le_sum (fun k _ ↦ mul_nonneg (p.nonneg k) (Real.exp_nonneg (v k)))
      (Finset.mem_univ k₀))
/-- Positivity of the partition function `∑ k, exp (v k)` for `c ≥ 1`. -/
theorem sum_exp_pos {c : ℕ} [NeZero c] (v : EuclideanSpace ℝ (Fin c)) :
    0 < ∑ k : Fin c, Real.exp (v k) :=
  lt_of_lt_of_le (Real.exp_pos (v 0))
    (Finset.single_le_sum (fun k _ ↦ Real.exp_nonneg (v k)) (Finset.mem_univ 0))

/-- Exponential shift map `simplexExp p v` on `OpenSimplex c`. -/
@[expose] def simplexExp {c : ℕ} (p : OpenSimplex c) (v : EuclideanSpace ℝ (Fin c)) :
    OpenSimplex c where
  val := WithLp.toLp 2 fun j ↦ p j * Real.exp (v j) / ∑ k : Fin c, p k * Real.exp (v k)
  sum_eq_one' := by
    change (∑ j : Fin c, p j * Real.exp (v j) / ∑ k : Fin c, p k * Real.exp (v k)) = 1
    rw [← Finset.sum_div]; exact div_self (sum_mul_exp_pos p v).ne'
  pos' j := div_pos (mul_pos (p.pos j) (Real.exp_pos (v j))) (sum_mul_exp_pos p v)
@[simp] theorem simplexExp_apply {c : ℕ} (p : OpenSimplex c) (v : EuclideanSpace ℝ (Fin c))
    (j : Fin c) :
    simplexExp p v j = p j * Real.exp (v j) / ∑ k : Fin c, p k * Real.exp (v k) := rfl
theorem simplexExp_barycenter_apply {c : ℕ} [NeZero c] (v : EuclideanSpace ℝ (Fin c)) (j : Fin c) :
    simplexExp (barycenterSimplex c) v j = Real.exp (v j) / ∑ k : Fin c, Real.exp (v k) := by
  rw [simplexExp_apply]; simp only [barycenterSimplex_apply, ← Finset.mul_sum]
  exact mul_div_mul_left _ _ (inv_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne c)))
@[simp] theorem simplexExp_zero {c : ℕ} (p : OpenSimplex c) : simplexExp p 0 = p := by
  ext j; simp [simplexExp_apply]
theorem simplexExp_add_const {c : ℕ} (p : OpenSimplex c) (v : EuclideanSpace ℝ (Fin c)) (α : ℝ) :
    simplexExp p (v + WithLp.toLp 2 fun _ ↦ α) = simplexExp p v := by
  ext j; simp only [simplexExp_apply, PiLp.add_apply, Real.exp_add]
  have h1 : ∀ k : Fin c, p k * (Real.exp (v k) * Real.exp α) =
      (p k * Real.exp (v k)) * Real.exp α := fun k ↦ by ring
  simp_rw [h1, ← Finset.sum_mul]; exact mul_div_mul_right _ _ (Real.exp_pos α).ne'
@[simp] theorem simplexExp_tangentSimplexProjAmbient {c : ℕ} (p : OpenSimplex c)
    (v : EuclideanSpace ℝ (Fin c)) :
    simplexExp p (tangentSimplexProjAmbient c v) = simplexExp p v := by
  have heq : v = tangentSimplexProjAmbient c v +
      WithLp.toLp 2 (fun _ ↦ (∑ k : Fin c, v k) * (c : ℝ)⁻¹) := by ext j; simp
  conv_rhs => rw [heq]
  exact (simplexExp_add_const p (tangentSimplexProjAmbient c v) _).symm
theorem simplexExp_tangentSimplexProj {c : ℕ} [NeZero c] (p : OpenSimplex c)
    (v : EuclideanSpace ℝ (Fin c)) :
    simplexExp p (tangentSimplexProj c v).1 = simplexExp p v :=
  simplexExp_tangentSimplexProjAmbient p v
@[simp] theorem simplexExp_add {c : ℕ} (p : OpenSimplex c) (u v : EuclideanSpace ℝ (Fin c)) :
    simplexExp (simplexExp p u) v = simplexExp p (u + v) := by
  ext j; set S : ℝ := ∑ k : Fin c, p k * Real.exp (u k)
  have hS : S ≠ 0 := (sum_mul_exp_pos p u).ne'
  simp only [simplexExp_apply, PiLp.add_apply, Real.exp_add]
  have hnum : p j * Real.exp (u j) / S * Real.exp (v j) =
      (p j * (Real.exp (u j) * Real.exp (v j))) / S := by ring
  have hden : (∑ k : Fin c, p k * Real.exp (u k) / S * Real.exp (v k)) =
      (∑ k : Fin c, p k * (Real.exp (u k) * Real.exp (v k))) / S := by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hnum, hden, div_div_div_cancel_right₀ hS]

/-- Logarithmic inverse of `simplexExp p`: `simplexLog p q = tangentSimplexProj c (log (q / p))`.
-/
@[expose] def simplexLog {c : ℕ} [NeZero c] (p q : OpenSimplex c) : TangentSimplex c :=
  tangentSimplexProj c (WithLp.toLp 2 fun j ↦ Real.log (q j / p j))
@[simp] theorem simplexLog_apply {c : ℕ} [NeZero c] (p q : OpenSimplex c) (j : Fin c) :
    (simplexLog p q).1 j = Real.log (q j / p j) - (∑ k : Fin c, Real.log (q k / p k)) * (c : ℝ)⁻¹ :=
  tangentSimplexProj_apply c (WithLp.toLp 2 fun j ↦ Real.log (q j / p j)) j
@[simp] theorem simplexExp_simplexLog {c : ℕ} [NeZero c] (p q : OpenSimplex c) :
    simplexExp p (simplexLog p q).1 = q := by
  rw [simplexLog, simplexExp_tangentSimplexProj]; ext j
  have hterm : ∀ k : Fin c, p k * Real.exp (Real.log (q k / p k)) = q k := fun k ↦ by
    rw [Real.exp_log (div_pos (q.pos k) (p.pos k)), mul_div_cancel₀ _ (p.ne_zero k)]
  change (p j * Real.exp (Real.log (q j / p j)) /
    ∑ k : Fin c, p k * Real.exp (Real.log (q k / p k))) = q j
  simp_rw [hterm, OpenSimplex.sum_eq_one, div_one]
@[simp] theorem simplexLog_simplexExp {c : ℕ} [NeZero c] (p : OpenSimplex c)
    (v : TangentSimplex c) : simplexLog p (simplexExp p v.1) = v := by
  set S : ℝ := ∑ k : Fin c, p k * Real.exp (v.1 k)
  have hS_pos : 0 < S := sum_mul_exp_pos p v.1
  have hlog : (WithLp.toLp 2 fun j ↦ Real.log (simplexExp p v.1 j / p j)) =
      v.1 - WithLp.toLp 2 (fun _ ↦ Real.log S) := by
    ext j
    have hdiv : simplexExp p v.1 j / p j = Real.exp (v.1 j) / S := by
      rw [simplexExp_apply, div_div, mul_comm S (p j), ← div_div,
        mul_div_cancel_left₀ _ (p.ne_zero j)]
    change Real.log (simplexExp p v.1 j / p j) = v.1 j - Real.log S
    rw [hdiv, Real.log_div (Real.exp_pos _).ne' hS_pos.ne', Real.log_exp]
  rw [simplexLog, hlog, map_sub, tangentSimplexProj_coe_tangent, tangentSimplexProj_const, sub_zero]
@[simp] theorem simplexLog_self {c : ℕ} [NeZero c] (p : OpenSimplex c) : simplexLog p p = 0 := by
  ext j; simp

/-- Global exponential ($e$-) coordinate map `θ(p) = Π₀ (log p)` on `OpenSimplex c`. -/
@[expose] def simplexECoord (c : ℕ) [NeZero c] (p : OpenSimplex c) : TangentSimplex c :=
  tangentSimplexProj c (WithLp.toLp 2 fun j ↦ Real.log (p j))
@[simp] theorem simplexECoord_apply (c : ℕ) [NeZero c] (p : OpenSimplex c) (j : Fin c) :
    (simplexECoord c p).1 j = Real.log (p j) - (∑ k : Fin c, Real.log (p k)) * (c : ℝ)⁻¹ :=
  tangentSimplexProj_apply c (WithLp.toLp 2 fun j ↦ Real.log (p j)) j
theorem simplexECoord_eq_simplexLog_barycenter (c : ℕ) [NeZero c] (p : OpenSimplex c) :
    simplexECoord c p = simplexLog (barycenterSimplex c) p := by
  have hlog : (WithLp.toLp 2 fun j ↦ Real.log (p j / barycenterSimplex c j)) =
      (WithLp.toLp 2 fun j ↦ Real.log (p j)) + WithLp.toLp 2 (fun _ ↦ Real.log c) := by
    ext j; change Real.log (p j / (c : ℝ)⁻¹) = Real.log (p j) + Real.log c
    rw [div_inv_eq_mul, Real.log_mul (p.ne_zero j) (Nat.cast_ne_zero.mpr (NeZero.ne c))]
  rw [simplexLog, hlog, map_add, tangentSimplexProj_const, add_zero]; rfl
theorem simplexLog_eq_sub_simplexECoord {c : ℕ} [NeZero c] (p q : OpenSimplex c) :
    simplexLog p q = simplexECoord c q - simplexECoord c p := by
  have hlog : (WithLp.toLp 2 fun j ↦ Real.log (q j / p j)) =
      (WithLp.toLp 2 fun j ↦ Real.log (q j)) - (WithLp.toLp 2 fun j ↦ Real.log (p j)) := by
    ext j; exact Real.log_div (q.ne_zero j) (p.ne_zero j)
  rw [simplexLog, hlog, map_sub]; rfl
@[simp] theorem simplexExp_barycenter_simplexECoord (c : ℕ) [NeZero c] (p : OpenSimplex c) :
    simplexExp (barycenterSimplex c) (simplexECoord c p).1 = p := by
  rw [simplexECoord_eq_simplexLog_barycenter, simplexExp_simplexLog]
@[simp] theorem simplexECoord_simplexExp_barycenter (c : ℕ) [NeZero c] (v : TangentSimplex c) :
    simplexECoord c (simplexExp (barycenterSimplex c) v.1) = v := by
  rw [simplexECoord_eq_simplexLog_barycenter, simplexLog_simplexExp]
@[simp] theorem simplexECoord_barycenter (c : ℕ) [NeZero c] :
    simplexECoord c (barycenterSimplex c) = 0 := by
  rw [simplexECoord_eq_simplexLog_barycenter, simplexLog_self]
theorem simplexExp_eq_barycenter_add {c : ℕ} [NeZero c] (p : OpenSimplex c)
    (v : EuclideanSpace ℝ (Fin c)) :
    simplexExp p v = simplexExp (barycenterSimplex c) ((simplexECoord c p).1 + v) := by
  conv_lhs => rw [← simplexExp_barycenter_simplexECoord c p]
  exact simplexExp_add (barycenterSimplex c) (simplexECoord c p).1 v
theorem contMDiff_simplexExp {c : ℕ} [NeZero c] (p : OpenSimplex c) (r : ℕ∞ω) :
    ContMDiff 𝓘(ℝ, TangentSimplex c) 𝓘(ℝ, TangentSimplex c) r
      (fun v : TangentSimplex c ↦ simplexExp p v.1) := by
  rw [contMDiff_openSimplex_iff, contMDiff_iff_contDiff]
  have hnum : ∀ j : Fin c, ContDiff ℝ r (fun v : TangentSimplex c ↦ p j * Real.exp (v.1 j)) :=
    fun j ↦ contDiff_const.mul ((coordProj c j).comp (TangentSimplex c).subtypeL).contDiff.exp
  exact (toEuclideanEquiv c).symm.contDiff.comp (contDiff_pi.mpr fun j ↦
    (hnum j).div (ContDiff.sum fun k _ ↦ hnum k) fun v ↦ (sum_mul_exp_pos p v.1).ne')
theorem contMDiff_simplexLog {c : ℕ} [NeZero c] (p : OpenSimplex c) (r : ℕ∞ω) :
    ContMDiff 𝓘(ℝ, TangentSimplex c) 𝓘(ℝ, TangentSimplex c) r
      (fun q : OpenSimplex c ↦ simplexLog p q) := by
  let U : Set (EuclideanSpace ℝ (Fin c)) := {x | ∀ j : Fin c, 0 < x j}
  have hg : ContDiffOn ℝ r
      (fun x : EuclideanSpace ℝ (Fin c) ↦
        tangentSimplexProj c (WithLp.toLp 2 fun j ↦ Real.log (x j / p j))) U :=
    (tangentSimplexProj c).contDiff.comp_contDiffOn
      ((toEuclideanEquiv c).symm.contDiff.comp_contDiffOn (contDiffOn_pi.mpr fun j x hx ↦
        ((Real.contDiffAt_log.mpr (div_pos (hx j) (p.pos j)).ne').comp x
          ((coordProj c j).contDiff.contDiffAt.div_const (p j))).contDiffWithinAt))
  exact hg.contMDiffOn.comp_contMDiff (OpenSimplex.contMDiff_val c r) fun q ↦ q.pos
theorem contMDiff_simplexECoord (c : ℕ) [NeZero c] (r : ℕ∞ω) :
    ContMDiff 𝓘(ℝ, TangentSimplex c) 𝓘(ℝ, TangentSimplex c) r (simplexECoord c) :=
  (contMDiff_simplexLog (barycenterSimplex c) r).congr fun p ↦
    simplexECoord_eq_simplexLog_barycenter c p

/-- Global exponential diffeomorphism `TangentSimplex c ≃ₘ^∞ OpenSimplex c` centered at `p`. -/
@[expose] def simplexExpDiffeomorph {c : ℕ} [NeZero c] (p : OpenSimplex c) :
    Diffeomorph 𝓘(ℝ, TangentSimplex c) 𝓘(ℝ, TangentSimplex c)
      (TangentSimplex c) (OpenSimplex c) ∞ where
  toFun v := simplexExp p v.1
  invFun q := simplexLog p q
  left_inv v := simplexLog_simplexExp p v
  right_inv q := simplexExp_simplexLog p q
  contMDiff_toFun := contMDiff_simplexExp p ∞
  contMDiff_invFun := contMDiff_simplexLog p ∞
@[simp] theorem simplexExpDiffeomorph_apply {c : ℕ} [NeZero c] (p : OpenSimplex c)
    (v : TangentSimplex c) : simplexExpDiffeomorph p v = simplexExp p v.1 := rfl
@[simp] theorem simplexExpDiffeomorph_symm_apply {c : ℕ} [NeZero c] (p q : OpenSimplex c) :
    (simplexExpDiffeomorph p).symm q = simplexLog p q := rfl

/-- Global $e$-coordinate diffeomorphism `OpenSimplex c ≃ₘ^∞ (Fin (c - 1) → ℝ)` centered at
`barycenterSimplex c`. -/
@[expose] def eCoordDiffeomorph (c : ℕ) [NeZero c] :
    Diffeomorph 𝓘(ℝ, TangentSimplex c) 𝓘(ℝ, Fin (c - 1) → ℝ)
      (OpenSimplex c) (Fin (c - 1) → ℝ) ∞ :=
  (simplexExpDiffeomorph (barycenterSimplex c)).symm.trans (tangentSimplexEquiv c).toDiffeomorph
@[simp] theorem eCoordDiffeomorph_barycenter (c : ℕ) [NeZero c] :
    eCoordDiffeomorph c (barycenterSimplex c) = 0 := by simp [eCoordDiffeomorph]
@[simp] theorem eCoordDiffeomorph_symm_zero (c : ℕ) [NeZero c] :
    (eCoordDiffeomorph c).symm 0 = barycenterSimplex c := by
  change simplexExp (barycenterSimplex c) ((tangentSimplexEquiv c).symm 0).1 = barycenterSimplex c
  simp

end ExponentialCoordinates

section LegendreDuality

/-- Cumulant generating function `Φ*(v) = log ((1 / c) * ∑ j, exp (v j))` on `TangentSimplex c`.
-/
@[expose] def cumulantGenerating (c : ℕ) (v : TangentSimplex c) : ℝ :=
  Real.log ((c : ℝ)⁻¹ * ∑ j : Fin c, Real.exp (v.1 j))
@[simp] theorem cumulantGenerating_zero (c : ℕ) [NeZero c] : cumulantGenerating c 0 = 0 := by
  simp only [cumulantGenerating, Submodule.coe_zero, PiLp.zero_apply, Real.exp_zero,
    Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
  rw [inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne c)), Real.log_one]
theorem cumulantGenerating_eq_log_sum_sub (c : ℕ) [NeZero c] (v : TangentSimplex c) :
    cumulantGenerating c v = Real.log (∑ j : Fin c, Real.exp (v.1 j)) - Real.log c := by
  rw [cumulantGenerating,
    Real.log_mul (inv_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne c))) (sum_exp_pos v.1).ne',
    Real.log_inv]; ring
theorem contDiff_cumulantGenerating (c : ℕ) [NeZero c] (r : ℕ∞ω) :
    ContDiff ℝ r (cumulantGenerating c) :=
  (contDiff_const.mul (ContDiff.sum fun j _ ↦
    ((coordProj c j).comp (TangentSimplex c).subtypeL).contDiff.exp)).log fun v ↦
    (mul_pos (inv_pos.2 (Nat.cast_pos.2 (NeZero.pos c))) (sum_exp_pos v.1)).ne'
theorem hasFDerivAt_cumulantGenerating (c : ℕ) [NeZero c] (v : TangentSimplex c) :
    HasFDerivAt (cumulantGenerating c)
      (innerSL ℝ (simplexChart c (simplexExp (barycenterSimplex c) v.1))) v := by
  have hsum : HasFDerivAt (fun u : TangentSimplex c ↦ ∑ j : Fin c, Real.exp (u.1 j))
      (∑ j : Fin c, Real.exp (v.1 j) • ((coordProj c j).comp (TangentSimplex c).subtypeL)) v :=
    HasFDerivAt.fun_sum fun j _ ↦
      ((coordProj c j).comp (TangentSimplex c).subtypeL).hasFDerivAt.exp
  have hpos : 0 < (c : ℝ)⁻¹ * ∑ j : Fin c, Real.exp (v.1 j) :=
    mul_pos (inv_pos.2 (Nat.cast_pos.2 (NeZero.pos c))) (sum_exp_pos v.1)
  refine ((hsum.const_mul (c : ℝ)⁻¹).log hpos.ne').congr_fderiv ?_
  ext w; simp only [smul_apply, sum_apply, ContinuousLinearMap.comp_apply, Submodule.coe_subtypeL,
    Submodule.coe_subtype, coordProj_apply, smul_eq_mul, innerSL_apply_apply]
  change ((c : ℝ)⁻¹ * ∑ j : Fin c, Real.exp (v.1 j))⁻¹ *
      ((c : ℝ)⁻¹ * ∑ j : Fin c, Real.exp (v.1 j) * w.1 j) =
    inner ℝ (simplexChart c (simplexExp (barycenterSimplex c) v.1)).1 w.1
  rw [PiLp.inner_apply]; simp only [RCLike.inner_apply, conj_trivial, simplexChart_apply_coord,
    simplexExp_barycenter_apply, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
    TangentSimplex.sum_coe, zero_mul, sub_zero]
  have hc0 : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne c)
  have hZ : (∑ j : Fin c, Real.exp (v.1 j)) ≠ 0 := (sum_exp_pos v.1).ne'
  rw [mul_inv, inv_inv, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by field_simp [hc0, hZ]
theorem gradient_cumulantGenerating (c : ℕ) [NeZero c] (v : TangentSimplex c) :
    gradient (cumulantGenerating c) v = simplexChart c (simplexExp (barycenterSimplex c) v.1) :=
  (hasGradientAt_iff_hasFDerivAt.mpr (hasFDerivAt_cumulantGenerating c v)).gradient

/-- Ambient negative Shannon entropy `x ↦ ∑ j, x j * log (x j)` on `EuclideanSpace ℝ (Fin c)`. -/
@[expose] def negShannonEntropyAmbient (c : ℕ) (x : EuclideanSpace ℝ (Fin c)) : ℝ :=
  ∑ j : Fin c, x j * Real.log (x j)
/-- Negative Shannon entropy `Φ(p) = ∑ j, p j * log (p j)` on `OpenSimplex c`. -/
@[expose] def negShannonEntropy (c : ℕ) (p : OpenSimplex c) : ℝ :=
  ∑ j : Fin c, p j * Real.log (p j)
theorem negShannonEntropy_eq_ambient (c : ℕ) (p : OpenSimplex c) :
    negShannonEntropy c p = negShannonEntropyAmbient c p.val := rfl
@[simp] theorem negShannonEntropy_barycenter (c : ℕ) [NeZero c] :
    negShannonEntropy c (barycenterSimplex c) = -Real.log c := by
  simp only [negShannonEntropy, barycenterSimplex_apply, Real.log_inv, Finset.sum_const,
    Finset.card_fin, nsmul_eq_mul]
  field_simp [Nat.cast_ne_zero.mpr (NeZero.ne c)]
theorem contDiffOn_negShannonEntropyAmbient (c : ℕ) (r : ℕ∞ω) :
    ContDiffOn ℝ r (negShannonEntropyAmbient c)
      {x : EuclideanSpace ℝ (Fin c) | ∀ j : Fin c, 0 < x j} :=
  ContDiffOn.sum fun j _ _ hx ↦ ((coordProj c j).contDiff.contDiffAt.mul
    ((coordProj c j).contDiff.contDiffAt.log (hx j).ne')).contDiffWithinAt
theorem contMDiff_negShannonEntropy (c : ℕ) [NeZero c] (r : ℕ∞ω) :
    ContMDiff 𝓘(ℝ, TangentSimplex c) 𝓘(ℝ) r (negShannonEntropy c) :=
  (contDiffOn_negShannonEntropyAmbient c r).contMDiffOn.comp_contMDiff
    (OpenSimplex.contMDiff_val c r) fun p ↦ p.pos
theorem contDiffOn_negShannonEntropy_simplexChart_symm (c : ℕ) [NeZero c] (r : ℕ∞ω) :
    ContDiffOn ℝ r (negShannonEntropy c ∘ (simplexChart c).symm) (simplexChart c).target := by
  have haff : ContDiff ℝ r
      (fun v : TangentSimplex c ↦ (v : EuclideanSpace ℝ (Fin c)) + barycenterVec c) :=
    (TangentSimplex c).subtypeL.contDiff.add contDiff_const
  exact ((contDiffOn_negShannonEntropyAmbient c r).comp haff.contDiffOn fun v hv j ↦ by
    simp only [PiLp.add_apply, barycenterVec_apply]; linarith [hv j]).congr fun v hv ↦ by
    simp only [Function.comp_apply, negShannonEntropy_eq_ambient, coe_simplexChart_symm_apply c hv]
theorem contDiffOn_negShannonEntropy_mCoordChart_symm (c : ℕ) [NeZero c] (r : ℕ∞ω) :
    ContDiffOn ℝ r (negShannonEntropy c ∘ (mCoordChart c).symm) (mCoordChart c).target := by
  have haff : ContDiff ℝ r (fun μ : Fin (c - 1) → ℝ ↦
      ((TangentSimplex c).subtypeL.comp (tangentSimplexEquiv c).symm.toContinuousLinearMap) μ +
        WithLp.toLp 2 (snocCastSucc (0 : Fin (c - 1) → ℝ) 1)) :=
    ((TangentSimplex c).subtypeL.comp
      (tangentSimplexEquiv c).symm.toContinuousLinearMap).contDiff.add contDiff_const
  refine ((contDiffOn_negShannonEntropyAmbient c r).comp haff.contDiffOn fun μ hμ j ↦ ?_).congr ?_
  · have hpos := ((mCoordChart c).symm μ).pos j
    rwa [← OpenSimplex.coe_val, coe_mCoordChart_symm_apply c hμ,
      mCoordChart_symm_val_eq_affine] at hpos
  · intro μ hμ; simp only [Function.comp_apply, negShannonEntropy_eq_ambient,
      coe_mCoordChart_symm_apply c hμ, mCoordChart_symm_val_eq_affine]

theorem hasFDerivAt_negShannonEntropyAmbient (c : ℕ) (p : OpenSimplex c) :
    HasFDerivAt (negShannonEntropyAmbient c)
      (innerSL ℝ (WithLp.toLp 2 fun j : Fin c ↦ 1 + Real.log (p j))) p.val := by
  have hterm : ∀ j : Fin c,
      HasFDerivAt (fun x : EuclideanSpace ℝ (Fin c) ↦ x j * Real.log (x j))
        ((1 + Real.log (p j)) • coordProj c j) p.val := fun j ↦
    ((coordProj c j).hasFDerivAt.mul ((coordProj c j).hasFDerivAt.log (p.ne_zero j))).congr_fderiv
      (by ext w; simp only [add_apply, smul_apply, coordProj_apply, smul_eq_mul,
        OpenSimplex.coe_val]
          field_simp [p.ne_zero j])
  refine (HasFDerivAt.fun_sum fun j _ ↦ hterm j).congr_fderiv ?_
  ext w; simp only [sum_apply, smul_apply, coordProj_apply, smul_eq_mul, innerSL_apply_apply,
    PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
theorem gradient_negShannonEntropyAmbient (c : ℕ) (p : OpenSimplex c) :
    gradient (negShannonEntropyAmbient c) p.val =
      WithLp.toLp 2 fun j : Fin c ↦ 1 + Real.log (p j) :=
  (hasGradientAt_iff_hasFDerivAt.mpr (hasFDerivAt_negShannonEntropyAmbient c p)).gradient
theorem tangentSimplexProj_gradient_negShannonEntropyAmbient (c : ℕ) [NeZero c]
    (p : OpenSimplex c) :
    tangentSimplexProj c (gradient (negShannonEntropyAmbient c) p.val) = simplexECoord c p := by
  rw [gradient_negShannonEntropyAmbient,
    show (WithLp.toLp 2 fun j : Fin c ↦ 1 + Real.log (p j)) =
      (WithLp.toLp 2 fun _ : Fin c ↦ (1 : ℝ)) + (WithLp.toLp 2 fun j : Fin c ↦ Real.log (p j))
      by ext j; rfl, map_add, tangentSimplexProj_const, zero_add]; rfl
theorem hasFDerivAt_negShannonEntropy_simplexChart_symm (c : ℕ) [NeZero c] (p : OpenSimplex c) :
    HasFDerivAt (negShannonEntropy c ∘ (simplexChart c).symm)
      (innerSL ℝ (simplexECoord c p)) (simplexChart c p) := by
  have hpval : (simplexChart c p).1 + barycenterVec c = p.val := by ext j; simp
  have hg : HasFDerivAt
      (fun v : TangentSimplex c ↦ negShannonEntropyAmbient c (v.1 + barycenterVec c))
      ((innerSL ℝ (WithLp.toLp 2 fun j : Fin c ↦ 1 + Real.log (p j))).comp
        (TangentSimplex c).subtypeL) (simplexChart c p) := by
    have h1 := hasFDerivAt_negShannonEntropyAmbient c p; rw [← hpval] at h1
    exact h1.comp (simplexChart c p) ((TangentSimplex c).subtypeL.hasFDerivAt.add_const _)
  have hev : (negShannonEntropy c ∘ (simplexChart c).symm) =ᶠ[𝓝 (simplexChart c p)]
      fun v : TangentSimplex c ↦ negShannonEntropyAmbient c (v.1 + barycenterVec c) := by
    filter_upwards [(simplexChart c).open_target.mem_nhds
      ((simplexChart c).map_source (Set.mem_univ p))] with v hv
    simp only [Function.comp_apply, negShannonEntropy_eq_ambient, coe_simplexChart_symm_apply c hv]
  refine (hg.congr_of_eventuallyEq hev).congr_fderiv ?_
  ext w; simp only [ContinuousLinearMap.comp_apply, Submodule.coe_subtypeL, Submodule.coe_subtype,
    innerSL_apply_apply]
  rw [← tangentSimplexProj_gradient_negShannonEntropyAmbient c p,
    gradient_negShannonEntropyAmbient, inner_tangentSimplexProj_eq]
theorem gradient_negShannonEntropy_simplexChart_symm (c : ℕ) [NeZero c] (p : OpenSimplex c) :
    gradient (negShannonEntropy c ∘ (simplexChart c).symm) (simplexChart c p) =
      simplexECoord c p :=
  (hasGradientAt_iff_hasFDerivAt.mpr
    (hasFDerivAt_negShannonEntropy_simplexChart_symm c p)).gradient
theorem hasFDerivAt_negShannonEntropy_mCoordChart_symm (c : ℕ) [NeZero c] (p : OpenSimplex c) :
    HasFDerivAt (negShannonEntropy c ∘ (mCoordChart c).symm)
      (∑ k : Fin (c - 1),
        (Real.log (p (k.castSucc.cast (Nat.succ_pred_eq_of_pos (NeZero.pos c)))) -
          Real.log (p ((Fin.last (c - 1)).cast (Nat.succ_pred_eq_of_pos (NeZero.pos c))))) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (c - 1) ↦ ℝ) k)
      (mCoordChart c p) := by
  let h : (c - 1) + 1 = c := Nat.succ_pred_eq_of_pos (NeZero.pos c)
  let L : (Fin (c - 1) → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin c) :=
    (TangentSimplex c).subtypeL.comp (tangentSimplexEquiv c).symm.toContinuousLinearMap
  let a : EuclideanSpace ℝ (Fin c) := WithLp.toLp 2 (snocCastSucc (0 : Fin (c - 1) → ℝ) 1)
  have hpval : L (mCoordChart c p) + a = p.val := by
    rw [← mCoordChart_symm_val_eq_affine,
      ← coe_mCoordChart_symm_apply c ((mCoordChart c).map_source (Set.mem_univ p)),
      (mCoordChart c).left_inv (Set.mem_univ p)]
  have hg : HasFDerivAt (fun μ : Fin (c - 1) → ℝ ↦ negShannonEntropyAmbient c (L μ + a))
      ((innerSL ℝ (WithLp.toLp 2 fun j : Fin c ↦ 1 + Real.log (p j))).comp L)
      (mCoordChart c p) := by
    have h1 := hasFDerivAt_negShannonEntropyAmbient c p; rw [← hpval] at h1
    exact h1.comp (mCoordChart c p) (L.hasFDerivAt.add_const a)
  have hev : (negShannonEntropy c ∘ (mCoordChart c).symm) =ᶠ[𝓝 (mCoordChart c p)]
      fun μ : Fin (c - 1) → ℝ ↦ negShannonEntropyAmbient c (L μ + a) := by
    filter_upwards [(mCoordChart c).open_target.mem_nhds
      ((mCoordChart c).map_source (Set.mem_univ p))] with μ hμ
    simp only [Function.comp_apply, negShannonEntropy_eq_ambient, coe_mCoordChart_symm_apply c hμ,
      mCoordChart_symm_val_eq_affine]; rfl
  refine (hg.congr_of_eventuallyEq hev).congr_fderiv ?_
  ext w; simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, sum_apply, smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  rw [← sum_castSucc_add_last]
  have hL_cast : ∀ k : Fin (c - 1), L w (k.castSucc.cast h) = w k := fun k ↦ by
    simp [L]
  have hL_last : L w ((Fin.last (c - 1)).cast h) = -∑ k : Fin (c - 1), w k := by
    simp [L]
  change (∑ k : Fin (c - 1), L w (k.castSucc.cast h) * (1 + Real.log (p (k.castSucc.cast h)))) +
      L w ((Fin.last (c - 1)).cast h) * (1 + Real.log (p ((Fin.last (c - 1)).cast h))) = _
  simp_rw [hL_cast, hL_last, neg_mul, Finset.sum_mul, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Kullback–Leibler divergence `D_KL(p ‖ q) = ∑ j, p j * log (p j / q j)` on `OpenSimplex c`. -/
@[expose] def simplexKL (c : ℕ) (p q : OpenSimplex c) : ℝ :=
  ∑ j : Fin c, p j * Real.log (p j / q j)
@[simp] theorem simplexKL_self (c : ℕ) (p : OpenSimplex c) : simplexKL c p p = 0 := by
  simp [simplexKL, div_self (p.ne_zero _)]

private theorem sub_le_mul_log_div {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    a - b ≤ a * Real.log (a / b) := by
  have h := Real.log_le_sub_one_of_pos (div_pos hb ha); rw [Real.log_div hb.ne' ha.ne'] at h
  have hmul := mul_le_mul_of_nonneg_left h ha.le
  have hdiv : a * (b / a) = b := mul_div_cancel₀ b ha.ne'
  rw [Real.log_div ha.ne' hb.ne']; nlinarith
theorem simplexKL_nonneg (c : ℕ) (p q : OpenSimplex c) : 0 ≤ simplexKL c p q := by
  have hsum : ∑ j : Fin c, (p j - q j) ≤ ∑ j : Fin c, p j * Real.log (p j / q j) :=
    Finset.sum_le_sum fun j _ ↦ sub_le_mul_log_div (p.pos j) (q.pos j)
  rwa [Finset.sum_sub_distrib, p.sum_eq_one, q.sum_eq_one, sub_self] at hsum
theorem simplexKL_eq_zero_iff (c : ℕ) (p q : OpenSimplex c) : simplexKL c p q = 0 ↔ p = q := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ h ▸ simplexKL_self c p⟩
  have hterm : ∑ j : Fin c, (p j * Real.log (p j / q j) - (p j - q j)) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, p.sum_eq_one, q.sum_eq_one, sub_self,
      sub_zero]; exact h0
  have hall : ∀ j : Fin c, p j * Real.log (p j / q j) - (p j - q j) = 0 := fun j ↦
    (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
      sub_nonneg.2 (sub_le_mul_log_div (p.pos k) (q.pos k))).mp hterm j (Finset.mem_univ j)
  refine OpenSimplex.ext_apply fun j ↦ ?_
  have hj := hall j
  have hlog : Real.log (q j / p j) = q j / p j - 1 := by
    rw [Real.log_div (q.ne_zero j) (p.ne_zero j)]
    rw [Real.log_div (p.ne_zero j) (q.ne_zero j)] at hj
    have hdiv : p j * (q j / p j) = q j := mul_div_cancel₀ (q j) (p.ne_zero j)
    exact mul_left_cancel₀ (p.ne_zero j) (by nlinarith)
  by_contra hne
  linarith [Real.log_lt_sub_one_of_pos (div_pos (q.pos j) (p.pos j))
    (fun h1 ↦ hne ((div_eq_one_iff_eq (p.ne_zero j)).mp h1).symm)]

/-- Fenchel–Young gap equals the Kullback–Leibler divergence `D_KL(p ‖ exp_{1/c}(v))`. -/
theorem negShannonEntropy_add_cumulantGenerating_sub_inner (c : ℕ) [NeZero c]
    (p : OpenSimplex c) (v : TangentSimplex c) :
    negShannonEntropy c p + cumulantGenerating c v -
      (inner ℝ v (simplexChart c p) - Real.log c) =
      simplexKL c p (simplexExp (barycenterSimplex c) v.1) := by
  set Z : ℝ := ∑ k : Fin c, Real.exp (v.1 k)
  have hZ : 0 < Z := sum_exp_pos v.1
  have hinner : inner ℝ v (simplexChart c p) = ∑ j : Fin c, p j * v.1 j := by
    change inner ℝ v.1 (simplexChart c p).1 = _; rw [PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial, simplexChart_apply_coord, sub_mul,
      Finset.sum_sub_distrib, ← Finset.mul_sum, TangentSimplex.sum_coe, mul_zero, sub_zero]
  have hkl : simplexKL c p (simplexExp (barycenterSimplex c) v.1) =
      (∑ j : Fin c, p j * Real.log (p j)) - (∑ j : Fin c, p j * v.1 j) + Real.log Z := by
    have hterm : ∀ j : Fin c,
        p j * Real.log (p j / simplexExp (barycenterSimplex c) v.1 j) =
          p j * Real.log (p j) - p j * v.1 j + p j * Real.log Z := fun j ↦ by
      rw [simplexExp_barycenter_apply,
        Real.log_div (p.ne_zero j) (div_pos (Real.exp_pos _) hZ).ne',
        Real.log_div (Real.exp_pos _).ne' hZ.ne', Real.log_exp]; ring
    simp only [simplexKL, hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.sum_mul, p.sum_eq_one, one_mul]
  rw [hkl, hinner, cumulantGenerating_eq_log_sum_sub, negShannonEntropy]; ring
/-- Legendre duality identity `Φ(p) + Φ*(θ(p)) = ⟪θ(p), η(p)⟫ - log c` on `OpenSimplex c`. -/
theorem negShannonEntropy_add_cumulantGenerating_eq (c : ℕ) [NeZero c] (p : OpenSimplex c) :
    negShannonEntropy c p + cumulantGenerating c (simplexECoord c p) =
      inner ℝ (simplexECoord c p) (simplexChart c p) - Real.log c := by
  have h := negShannonEntropy_add_cumulantGenerating_sub_inner c p (simplexECoord c p)
  rw [simplexExp_barycenter_simplexECoord, simplexKL_self] at h; linarith
/-- Fenchel–Young inequality on `OpenSimplex c`. -/
theorem fenchelYoung_simplex (c : ℕ) [NeZero c] (p : OpenSimplex c) (v : TangentSimplex c) :
    inner ℝ v (simplexChart c p) - Real.log c ≤
      negShannonEntropy c p + cumulantGenerating c v := by
  have h := negShannonEntropy_add_cumulantGenerating_sub_inner c p v
  linarith [simplexKL_nonneg c p (simplexExp (barycenterSimplex c) v.1)]
/-- Equality holds in the Fenchel–Young inequality iff `v = simplexECoord c p`. -/
theorem fenchelYoung_simplex_eq_iff (c : ℕ) [NeZero c] (p : OpenSimplex c) (v : TangentSimplex c) :
    inner ℝ v (simplexChart c p) - Real.log c =
      negShannonEntropy c p + cumulantGenerating c v ↔ v = simplexECoord c p := by
  have h := negShannonEntropy_add_cumulantGenerating_sub_inner c p v
  refine ⟨fun heq ↦ ?_, fun hv ↦ hv ▸ (negShannonEntropy_add_cumulantGenerating_eq c p).symm⟩
  have hpq := (simplexKL_eq_zero_iff c p _).mp (by linarith : simplexKL c p _ = 0)
  have hθ := congrArg (simplexECoord c) hpq
  rw [simplexECoord_simplexExp_barycenter] at hθ; exact hθ.symm

private theorem ne_convex_comb {E : Type*} [AddCommGroup E] [Module ℝ E] {u v : E} (huv : u ≠ v)
    {a b : ℝ} (hb : b ≠ 0) (hab : a + b = 1) : u ≠ a • u + b • v := fun heq ↦ by
  have hsub : b • (u - v) = 0 := by
    have ha' : a = 1 - b := by linarith
    have : u - (a • u + b • v) = b • (u - v) := by rw [ha']; module
    rw [← this, ← heq, sub_self]
  exact huv (sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_left hb))
theorem strictConvexOn_cumulantGenerating (c : ℕ) [NeZero c] :
    StrictConvexOn ℝ Set.univ (cumulantGenerating c) := by
  refine ⟨convex_univ, fun u _ v _ huv a b ha hb hab ↦ ?_⟩
  set w : TangentSimplex c := a • u + b • v
  set p : OpenSimplex c := simplexExp (barycenterSimplex c) w.1
  have huw : u ≠ simplexECoord c p := by
    rw [simplexECoord_simplexExp_barycenter]; exact ne_convex_comb huv hb.ne' hab
  have h1 := mul_lt_mul_of_pos_left (lt_of_le_of_ne (fenchelYoung_simplex c p u)
    ((fenchelYoung_simplex_eq_iff c p u).not.mpr huw)) ha
  have h2 := mul_le_mul_of_nonneg_left (fenchelYoung_simplex c p v) hb.le
  have hleg := negShannonEntropy_add_cumulantGenerating_eq c p
  rw [simplexECoord_simplexExp_barycenter, show inner ℝ w (simplexChart c p) =
    a * inner ℝ u (simplexChart c p) + b * inner ℝ v (simplexChart c p) by
    simp only [w, inner_add_left, real_inner_smul_left]] at hleg
  have hφ : a * negShannonEntropy c p + b * negShannonEntropy c p = negShannonEntropy c p := by
    rw [← add_mul, hab, one_mul]
  have hlc : a * Real.log c + b * Real.log c = Real.log c := by rw [← add_mul, hab, one_mul]
  simp only [smul_eq_mul]; linarith
theorem convexOn_cumulantGenerating (c : ℕ) [NeZero c] :
    ConvexOn ℝ Set.univ (cumulantGenerating c) :=
  (strictConvexOn_cumulantGenerating c).convexOn
theorem strictConvexOn_negShannonEntropy_simplexChart_symm (c : ℕ) [NeZero c] :
    StrictConvexOn ℝ (simplexChart c).target (negShannonEntropy c ∘ (simplexChart c).symm) := by
  refine ⟨convex_simplexChart_target c, fun u hu v hv huv a b ha hb hab ↦ ?_⟩
  have hmem := convex_simplexChart_target c hu hv ha.le hb.le hab
  set p₁ : OpenSimplex c := (simplexChart c).symm u
  set p₂ : OpenSimplex c := (simplexChart c).symm v
  set p : OpenSimplex c := (simplexChart c).symm (a • u + b • v)
  have hu' : simplexChart c p₁ = u := (simplexChart c).right_inv hu
  have hv' : simplexChart c p₂ = v := (simplexChart c).right_inv hv
  have hp' : simplexChart c p = a • u + b • v := (simplexChart c).right_inv hmem
  have hne : simplexECoord c p ≠ simplexECoord c p₁ := fun heq ↦ by
    have hp1 : p = p₁ := by
      have := congrArg (fun z : TangentSimplex c ↦ simplexExp (barycenterSimplex c) z.1) heq
      simpa using this
    exact ne_convex_comb huv hb.ne' hab
      (hu'.symm.trans ((congrArg (simplexChart c) hp1.symm).trans hp'))
  have hlt1 : inner ℝ (simplexECoord c p) u - Real.log c <
      negShannonEntropy c p₁ + cumulantGenerating c (simplexECoord c p) := by
    rw [← hu']; exact lt_of_le_of_ne (fenchelYoung_simplex c p₁ _)
      ((fenchelYoung_simplex_eq_iff c p₁ _).not.mpr hne)
  have hle2 : inner ℝ (simplexECoord c p) v - Real.log c ≤
      negShannonEntropy c p₂ + cumulantGenerating c (simplexECoord c p) := by
    rw [← hv']; exact fenchelYoung_simplex c p₂ _
  have h1 := mul_lt_mul_of_pos_left hlt1 ha
  have h2 := mul_le_mul_of_nonneg_left hle2 hb.le
  have hleg := negShannonEntropy_add_cumulantGenerating_eq c p
  rw [hp', inner_add_right, real_inner_smul_right, real_inner_smul_right] at hleg
  have hψ : a * cumulantGenerating c (simplexECoord c p) +
      b * cumulantGenerating c (simplexECoord c p) =
      cumulantGenerating c (simplexECoord c p) := by rw [← add_mul, hab, one_mul]
  have hlc : a * Real.log c + b * Real.log c = Real.log c := by rw [← add_mul, hab, one_mul]
  simp only [Function.comp_apply, smul_eq_mul]
  change negShannonEntropy c p < a * negShannonEntropy c p₁ + b * negShannonEntropy c p₂; linarith
theorem convexOn_negShannonEntropy_simplexChart_symm (c : ℕ) [NeZero c] :
    ConvexOn ℝ (simplexChart c).target (negShannonEntropy c ∘ (simplexChart c).symm) :=
  (strictConvexOn_negShannonEntropy_simplexChart_symm c).convexOn
theorem strictConvexOn_negShannonEntropy_mCoordChart_symm (c : ℕ) [NeZero c] :
    StrictConvexOn ℝ (mCoordChart c).target (negShannonEntropy c ∘ (mCoordChart c).symm) := by
  refine ⟨convex_mCoordChart_target c, fun μ₁ hμ₁ μ₂ hμ₂ hne a b ha hb hab ↦ ?_⟩
  have hmem := convex_mCoordChart_target c hμ₁ hμ₂ ha.le hb.le hab
  set p₁ := (mCoordChart c).symm μ₁; set p₂ := (mCoordChart c).symm μ₂
  set p := (mCoordChart c).symm (a • μ₁ + b • μ₂)
  have hval : p.val = a • p₁.val + b • p₂.val := by
    rw [coe_mCoordChart_symm_apply c hmem, coe_mCoordChart_symm_apply c hμ₁,
      coe_mCoordChart_symm_apply c hμ₂, mCoordChart_symm_val_eq_affine,
      mCoordChart_symm_val_eq_affine, mCoordChart_symm_val_eq_affine, map_add, map_smul, map_smul]
    set k := WithLp.toLp 2 (snocCastSucc (0 : Fin (c - 1) → ℝ) 1)
    conv_lhs => rw [show k = a • k + b • k by rw [← add_smul, hab, one_smul]]
    module
  have haff : simplexChart c p = a • simplexChart c p₁ + b • simplexChart c p₂ := by
    refine Subtype.ext ?_
    change p.val - barycenterVec c =
      a • (p₁.val - barycenterVec c) + b • (p₂.val - barycenterVec c)
    conv_lhs => rw [hval, show barycenterVec c = a • barycenterVec c + b • barycenterVec c by
      rw [← add_smul, hab, one_smul]]
    module
  have hu_ne : simplexChart c p₁ ≠ simplexChart c p₂ := fun heq ↦ by
    have hp12 : p₁ = p₂ := by
      have := congrArg (simplexChart c).symm heq
      rwa [(simplexChart c).left_inv (Set.mem_univ _),
        (simplexChart c).left_inv (Set.mem_univ _)] at this
    exact hne (by
      rw [← (mCoordChart c).right_inv hμ₁, ← (mCoordChart c).right_inv hμ₂]
      exact congrArg _ hp12)
  have hlt := (strictConvexOn_negShannonEntropy_simplexChart_symm c).2
    ((simplexChart c).map_source (Set.mem_univ p₁))
    ((simplexChart c).map_source (Set.mem_univ p₂)) hu_ne ha hb hab
  simpa only [Function.comp_apply, ← haff, (simplexChart c).left_inv (Set.mem_univ _)] using hlt
theorem convexOn_negShannonEntropy_mCoordChart_symm (c : ℕ) [NeZero c] :
    ConvexOn ℝ (mCoordChart c).target (negShannonEntropy c ∘ (mCoordChart c).symm) :=
  (strictConvexOn_negShannonEntropy_mCoordChart_symm c).convexOn

/-- Bregman divergence of `negShannonEntropyAmbient` equals `simplexKL`. -/
theorem bregman_negShannonEntropyAmbient_eq_simplexKL (c : ℕ) (p q : OpenSimplex c) :
    negShannonEntropy c p - negShannonEntropy c q -
      inner ℝ (gradient (negShannonEntropyAmbient c) q.val) (p.val - q.val) =
      simplexKL c p q := by
  rw [gradient_negShannonEntropyAmbient, PiLp.inner_apply]
  simp only [negShannonEntropy, simplexKL, RCLike.inner_apply, conj_trivial, PiLp.sub_apply,
    OpenSimplex.coe_val]
  have h1 : ∑ j : Fin c, (p j - q j) * (1 + Real.log (q j)) =
      ∑ j : Fin c, (p j - q j) * Real.log (q j) := by
    have hsplit : ∀ j : Fin c, (p j - q j) * (1 + Real.log (q j)) =
        (p j - q j) + (p j - q j) * Real.log (q j) := fun j ↦ by ring
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib, p.sum_eq_one, q.sum_eq_one,
      sub_self, zero_add]
  change (∑ j : Fin c, p j * Real.log (p j)) - (∑ j : Fin c, q j * Real.log (q j)) -
      (∑ j : Fin c, (p j - q j) * (1 + Real.log (q j))) = _
  rw [h1, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [Real.log_div (p.ne_zero j) (q.ne_zero j)]; ring
/-- Bregman divergence of `negShannonEntropy` in centered $m$-coordinates equals `simplexKL`. -/
theorem bregman_negShannonEntropy_eq_simplexKL (c : ℕ) [NeZero c] (p q : OpenSimplex c) :
    negShannonEntropy c p - negShannonEntropy c q -
      inner ℝ (gradient (negShannonEntropy c ∘ (simplexChart c).symm) (simplexChart c q))
        (simplexChart c p - simplexChart c q) = simplexKL c p q := by
  rw [gradient_negShannonEntropy_simplexChart_symm,
    ← tangentSimplexProj_gradient_negShannonEntropyAmbient c q, inner_tangentSimplexProj_eq,
    show (simplexChart c p - simplexChart c q).1 = p.val - q.val by ext j; simp]
  exact bregman_negShannonEntropyAmbient_eq_simplexKL c p q
/-- Dual Bregman divergence of `cumulantGenerating` equals the reversed `simplexKL`. -/
theorem bregman_cumulantGenerating_eq_simplexKL (c : ℕ) [NeZero c] (u v : TangentSimplex c) :
    cumulantGenerating c v - cumulantGenerating c u -
      inner ℝ (gradient (cumulantGenerating c) u) (v - u) =
      simplexKL c (simplexExp (barycenterSimplex c) u.1)
        (simplexExp (barycenterSimplex c) v.1) := by
  set p : OpenSimplex c := simplexExp (barycenterSimplex c) u.1
  rw [gradient_cumulantGenerating, inner_sub_right]
  change cumulantGenerating c v - cumulantGenerating c u -
      (inner ℝ (simplexChart c p) v - inner ℝ (simplexChart c p) u) =
    simplexKL c p (simplexExp (barycenterSimplex c) v.1)
  rw [real_inner_comm v (simplexChart c p), real_inner_comm u (simplexChart c p)]
  have hleg := negShannonEntropy_add_cumulantGenerating_eq c p
  rw [simplexECoord_simplexExp_barycenter] at hleg
  linarith [negShannonEntropy_add_cumulantGenerating_sub_inner c p v]

end LegendreDuality

section Examples

example :
    let p : OpenSimplex 2 :=
      { val := WithLp.toLp 2 ![(1 / 3 : ℝ), 2 / 3]
        sum_eq_one' := by
          change ∑ j : Fin 2, ![(1 / 3 : ℝ), 2 / 3] j = 1; rw [Fin.sum_univ_two]; norm_num
        pos' := fun j ↦ by fin_cases j <;> norm_num }
    simplexExp (barycenterSimplex 2) (simplexECoord 2 p).1 = p :=
  simplexExp_barycenter_simplexECoord 2 _
example : cumulantGenerating 3 0 = 0 ∧ negShannonEntropy 3 (barycenterSimplex 3) = -Real.log 3 :=
  ⟨cumulantGenerating_zero 3, negShannonEntropy_barycenter 3⟩

end Examples

end PaperLib.InformationGeometry
