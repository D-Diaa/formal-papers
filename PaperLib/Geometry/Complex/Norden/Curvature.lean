module

public import PaperLib.Geometry.Complex.Norden.Basic
public import TauCeti.LinearAlgebra.BilinearForm.KulkarniNomizu

import Mathlib.Tactic.LinearCombination

/-!
# Curvature Tensors, Kulkarni–Nomizu Operators, and Indefinite Weyl Tensor on Norden Manifolds

Curvature and algebraic 2-plane infrastructure for almost complex manifolds with Norden metric
`(M, J, g)`: Kulkarni–Nomizu operators `ψ₁`, `π₁`, `π₂`, holomorphic and totally real 2-planes,
the 12-term Djelepov–Gribachev operator `djelepovLHS`, the lowered `(0, 4)`-curvature tensor `curv`,
Ricci tensor `ricci`, scalar curvatures `τ` (`scalarCurv`), `τ*` (`associatedScalarCurv`), and `τ**`
(`secondAssociatedScalarCurv`), and the indefinite conformal Weyl tensor `weylTensor` with its
trace-freeness in dimension `2 n ≥ 4`.

## Main declarations

- **Kulkarni–Nomizu operators and 2-planes**:
  `psi1`, `psi1_eq_kulkarniNomizu`, `psi1_apply`, `pi1`, `pi1_apply`, `pi1_self_J`, `pi2`,
  `pi2_apply`, `IsHolomorphicPlane`, `isHolomorphicPlane_span_self_J`,
  `isNonDegenerateHolomorphic_self_J`, `IsTotallyRealPair`,
  `isTotallyRealPair_iff_forall_mem_span`, `djelepovLHS`, `djelepovLHS_pi1`.
- **Curvature tensors, traces, and Weyl tensor**:
  `curv`, `curv_apply`, `curv_antisymm_first`, `curv_antisymm_last`, `curv_swap_pairs`,
  `curv_cyclic_eq_zero`, `curv_self_left`, `curv_self_right`, `ricci`, `ricci_eq_metricTrace`,
  `ricci_eq_sum_dualBasis`, `ricci_eq_sum_pseudoOrthonormal`, `ricci_comm`, `ricci_isSymm`,
  `scalarCurv`, `scalarCurv_eq_sum_dualBasis`, `scalarCurv_eq_sum_pseudoOrthonormal`,
  `associatedScalarCurv`, `associatedScalarCurv_eq_sum_dualBasis`,
  `associatedScalarCurv_eq_sum_pseudoOrthonormal`, `secondAssociatedScalarCurv`,
  `secondAssociatedScalarCurv_eq_sum_dualBasis`,
  `secondAssociatedScalarCurv_eq_sum_pseudoOrthonormal`, `weylTensor`, `weylTensor_apply`,
  `sum_dualBasis_weylTensor_eq_zero`, `metricTrace_weylTensor_eq_zero`.
-/

public section

open Bundle CovariantDerivative FiberBundle Manifold TauCeti.Manifold VectorField
open scoped ContDiff Manifold Topology

noncomputable section

namespace Manifold.NordenStructure

/-! ### 1. Kulkarni–Nomizu Operators, Holomorphic and Totally Real 2-Planes -/

section Algebraic

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (S : NordenStructure I M)

/-- The Kulkarni–Nomizu curvature-like operator `ψ₁(T)` of a bilinear form `T` against `g`:
`ψ₁(T)(u, v, w, z) = g(v, w) T(u, z) - g(u, w) T(v, z) + g(u, z) T(v, w) - g(v, z) T(u, w)`. -/
def psi1 (x : M) (T : LinearMap.BilinForm ℝ (TangentSpace I x)) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ]
      TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ :=
  LinearMap.BilinForm.kulkarniNomizu T (S.metric x).toBilinForm

theorem psi1_eq_kulkarniNomizu (x : M) (T : LinearMap.BilinForm ℝ (TangentSpace I x)) :
    S.psi1 x T = LinearMap.BilinForm.kulkarniNomizu T (S.metric x).toBilinForm := by rfl

@[simp, grind =] theorem psi1_apply (x : M) (T : LinearMap.BilinForm ℝ (TangentSpace I x))
    (u v w z : TangentSpace I x) :
    S.psi1 x T u v w z =
      S.metric x v w * T u z - S.metric x u w * T v z +
        S.metric x u z * T v w - S.metric x v z * T u w := by
  rw [psi1_eq_kulkarniNomizu, LinearMap.BilinForm.kulkarniNomizu_apply]
  simp only [ContinuousLinearMap.toBilinForm_apply]; ring

theorem psi1_antisymm_first (x : M) (T : LinearMap.BilinForm ℝ (TangentSpace I x))
    (u v w z : TangentSpace I x) : S.psi1 x T u v w z = -S.psi1 x T v u w z := by
  simp only [psi1_apply]; ring

theorem psi1_antisymm_last (x : M) (T : LinearMap.BilinForm ℝ (TangentSpace I x))
    (u v w z : TangentSpace I x) : S.psi1 x T u v w z = -S.psi1 x T u v z w := by
  simp only [psi1_apply]; ring

theorem psi1_swap_pairs (x : M) {T : LinearMap.BilinForm ℝ (TangentSpace I x)}
    (hT : T.IsSymm) (u v w z : TangentSpace I x) : S.psi1 x T u v w z = S.psi1 x T w z u v :=
  hT.kulkarniNomizu_swap_pairs (S.metric.symm x) u v w z

theorem psi1_cyclic_eq_zero (x : M) {T : LinearMap.BilinForm ℝ (TangentSpace I x)}
    (hT : T.IsSymm) (u v w z : TangentSpace I x) :
    S.psi1 x T u v w z + S.psi1 x T v w u z + S.psi1 x T w u v z = 0 :=
  hT.kulkarniNomizu_cyclic_eq_zero (S.metric.symm x) u v w z

/-- The canonical constant-curvature tensor `π₁ = (1 / 2) • ψ₁(g)` on `T_x M`:
`π₁(u, v, w, z) = g(v, w) g(u, z) - g(u, w) g(v, z)`. -/
def pi1 (x : M) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ]
      TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ :=
  LinearMap.BilinForm.kulkarniNomizu
    ((1 / 2 : ℝ) • (S.metric x).toBilinForm) (S.metric x).toBilinForm

theorem pi1_def (x : M) :
    S.pi1 x = LinearMap.BilinForm.kulkarniNomizu
      ((1 / 2 : ℝ) • (S.metric x).toBilinForm) (S.metric x).toBilinForm := by rfl

@[simp, grind =] theorem pi1_apply (x : M) (u v w z : TangentSpace I x) :
    S.pi1 x u v w z = S.metric x v w * S.metric x u z - S.metric x u w * S.metric x v z := by
  rw [pi1_def, LinearMap.BilinForm.kulkarniNomizu_apply]
  simp only [LinearMap.smul_apply, ContinuousLinearMap.toBilinForm_apply, smul_eq_mul]; ring

theorem pi1_antisymm_first (x : M) (u v w z : TangentSpace I x) :
    S.pi1 x u v w z = -S.pi1 x v u w z := by simp only [pi1_apply]; ring

theorem pi1_antisymm_last (x : M) (u v w z : TangentSpace I x) :
    S.pi1 x u v w z = -S.pi1 x u v z w := by simp only [pi1_apply]; ring

theorem pi1_swap_pairs (x : M) (u v w z : TangentSpace I x) :
    S.pi1 x u v w z = S.pi1 x w z u v := by simp only [pi1_apply, S.metric.apply_comm x]; ring

theorem pi1_cyclic_eq_zero (x : M) (u v w z : TangentSpace I x) :
    S.pi1 x u v w z + S.pi1 x v w u z + S.pi1 x w u v z = 0 := by
  simp only [pi1_apply, S.metric.apply_comm x]; ring

theorem pi1_self_left (x : M) (u w z : TangentSpace I x) : S.pi1 x u u w z = 0 := by
  simp only [pi1_apply]; ring

theorem pi1_self_right (x : M) (u v w : TangentSpace I x) : S.pi1 x u v w w = 0 := by
  simp only [pi1_apply]; ring

theorem pi1_apply_swap_mid (x : M) (u v : TangentSpace I x) :
    S.pi1 x u v v u = S.metric.planeDisc x u v := by
  rw [pi1_apply, ContMDiffNondegenerateMetric.planeDisc_def, S.metric.apply_comm x v u]; ring

/-- Gram discriminant of a holomorphic pair `(u, J_x u)`:
`π₁(u, J u, J u, u) = -(g(u, u)² + g(u, J u)²)`. -/
theorem pi1_self_J (x : M) (u : TangentSpace I x) :
    S.pi1 x u (S.J x u) (S.J x u) u = -(S.metric x u u ^ 2 + S.metric x u (S.J x u) ^ 2) := by
  rw [pi1_apply, S.metric_J_J, S.metric.apply_comm x (S.J x u) u]; ring

theorem isNonDegeneratePlane_self_J_iff (x : M) (u : TangentSpace I x) :
    S.metric.IsNonDegeneratePlane x u (S.J x u) ↔
      S.metric x u u ^ 2 + S.metric x u (S.J x u) ^ 2 ≠ 0 := by
  rw [ContMDiffNondegenerateMetric.isNonDegeneratePlane_iff, ← S.pi1_apply_swap_mid,
    S.pi1_self_J, neg_ne_zero]

/-- The twin constant-curvature tensor `π₂`:
`π₂(u, v, w, z) = g(v, J w) g(u, J z) - g(u, J w) g(v, J z)`. -/
def pi2 (x : M) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ]
      TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ :=
  LinearMap.BilinForm.kulkarniNomizu
    ((1 / 2 : ℝ) • (S.metric x).toBilinForm.compRight (S.J x).toLinearMap)
    ((S.metric x).toBilinForm.compRight (S.J x).toLinearMap)

theorem pi2_def (x : M) :
    S.pi2 x =
      LinearMap.BilinForm.kulkarniNomizu
        ((1 / 2 : ℝ) • (S.metric x).toBilinForm.compRight (S.J x).toLinearMap)
        ((S.metric x).toBilinForm.compRight (S.J x).toLinearMap) := by rfl

@[simp, grind =] theorem pi2_apply (x : M) (u v w z : TangentSpace I x) :
    S.pi2 x u v w z =
      S.metric x v (S.J x w) * S.metric x u (S.J x z) -
        S.metric x u (S.J x w) * S.metric x v (S.J x z) := by
  rw [pi2_def, LinearMap.BilinForm.kulkarniNomizu_apply]
  have hsym (a b : TangentSpace I x) : S.metric x a (S.J x b) = S.metric x b (S.J x a) := by
    rw [S.metric.apply_comm x a (S.J x b), S.metric_J_apply]
  simp only [LinearMap.smul_apply, LinearMap.BilinForm.compRight_apply,
    ContinuousLinearMap.toBilinForm_apply, ContinuousLinearMap.coe_coe, smul_eq_mul]
  rw [hsym u z, hsym v w, hsym u w, hsym v z]; ring

theorem pi2_antisymm_first (x : M) (u v w z : TangentSpace I x) :
    S.pi2 x u v w z = -S.pi2 x v u w z := by simp only [pi2_apply]; ring

theorem pi2_antisymm_last (x : M) (u v w z : TangentSpace I x) :
    S.pi2 x u v w z = -S.pi2 x u v z w := by simp only [pi2_apply]; ring

theorem pi2_swap_pairs (x : M) (u v w z : TangentSpace I x) :
    S.pi2 x u v w z = S.pi2 x w z u v := by
  simp only [pi2_apply]
  rw [S.metric.apply_comm x v (S.J x w), S.metric_J_apply x w v,
    S.metric.apply_comm x u (S.J x z), S.metric_J_apply x z u,
    S.metric.apply_comm x u (S.J x w), S.metric_J_apply x w u,
    S.metric.apply_comm x v (S.J x z), S.metric_J_apply x z v]; ring

theorem pi2_cyclic_eq_zero (x : M) (u v w z : TangentSpace I x) :
    S.pi2 x u v w z + S.pi2 x v w u z + S.pi2 x w u v z = 0 := by
  simp only [pi2_apply]
  rw [S.metric.apply_comm x w (S.J x u), S.metric_J_apply x u w,
    S.metric.apply_comm x v (S.J x u), S.metric_J_apply x u v,
    S.metric.apply_comm x w (S.J x v), S.metric_J_apply x v w]; ring

theorem pi2_self_left (x : M) (u w z : TangentSpace I x) : S.pi2 x u u w z = 0 := by
  simp only [pi2_apply]; ring

theorem pi2_self_right (x : M) (u v w : TangentSpace I x) : S.pi2 x u v w w = 0 := by
  simp only [pi2_apply]; ring

theorem pi2_self_J (x : M) (u : TangentSpace I x) :
    S.pi2 x u (S.J x u) (S.J x u) u = S.pi1 x u (S.J x u) (S.J x u) u := by
  rw [pi2_apply, S.pi1_self_J, S.J_apply_J, S.metric_J_J]
  have h1 : S.metric x (S.J x u) (-u) = -S.metric x u (S.J x u) := by
    rw [map_neg, S.metric.apply_comm x (S.J x u) u]
  have h2 : S.metric x u (-u) = -S.metric x u u := map_neg (S.metric x u) u
  rw [h1, h2]; ring

/-- A `2`-plane `p ≤ T_x M` is **holomorphic** if `dim p = 2` and `p` is `J_x`-invariant. -/
def IsHolomorphicPlane (x : M) (p : Submodule ℝ (TangentSpace I x)) : Prop :=
  Module.finrank ℝ p = 2 ∧ ∀ v ∈ p, S.J x v ∈ p

theorem isHolomorphicPlane_def (x : M) (p : Submodule ℝ (TangentSpace I x)) :
    S.IsHolomorphicPlane x p ↔ Module.finrank ℝ p = 2 ∧ ∀ v ∈ p, S.J x v ∈ p := Iff.rfl

@[simp, grind =] theorem isHolomorphicPlane_iff (x : M) (p : Submodule ℝ (TangentSpace I x)) :
    S.IsHolomorphicPlane x p ↔ Module.finrank ℝ p = 2 ∧ ∀ v ∈ p, S.J x v ∈ p := Iff.rfl

/-- For any nonzero tangent vector `u`, `span{u, J_x u}` is a holomorphic `2`-plane. -/
theorem isHolomorphicPlane_span_self_J (x : M) {u : TangentSpace I x} (hu : u ≠ 0) :
    S.IsHolomorphicPlane x (Submodule.span ℝ {u, S.J x u}) := by
  have hli : LinearIndependent ℝ ![u, S.J x u] := by
    simpa only [TauCeti.SmoothAlmostComplexStructure.almostComplexStructureAt_apply,
      J_apply] using (S.toAlmostComplex.almostComplexStructureAt x).linearIndependent_pair hu
  have hdim : Module.finrank ℝ (Submodule.span ℝ {u, S.J x u}) = 2 := by
    have hset : Set.range ![u, S.J x u] = ({u, S.J x u} : Set (TangentSpace I x)) := by
      ext y; simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Set.mem_insert_iff, Set.mem_singleton_iff, J_def]; tauto
    rw [← hset, finrank_span_eq_card hli, Fintype.card_fin]
  refine ⟨hdim, fun v hv ↦ ?_⟩
  obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.1 hv
  have hJu : S.J x (a • u + b • S.J x u) = (-b) • u + a • S.J x u := by
    rw [map_add, map_smul, map_smul, S.J_apply_J, smul_neg, neg_smul, add_comm]
  rw [hJu]
  exact Submodule.add_mem _
    (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert u _)))
    (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem u rfl)))

/-- If `(u, J_x u)` spans a non-degenerate plane, then `span{u, J_x u}` is a holomorphic
`2`-plane. -/
theorem isNonDegenerateHolomorphic_self_J (x : M) {u : TangentSpace I x}
    (hnd : S.metric.IsNonDegeneratePlane x u (S.J x u)) :
    S.IsHolomorphicPlane x (Submodule.span ℝ {u, S.J x u}) := by
  have hu : u ≠ 0 := by rintro rfl; simp at hnd
  exact S.isHolomorphicPlane_span_self_J x hu

/-- A tangent pair `(u, v)` is **totally real** if `J_x(span{u, v}) ⊥_{g_x} span{u, v}`,
equivalently `g(u, J u) = 0`, `g(u, J v) = 0`, and `g(v, J v) = 0`. -/
def IsTotallyRealPair (x : M) (u v : TangentSpace I x) : Prop :=
  S.metric x u (S.J x u) = 0 ∧ S.metric x u (S.J x v) = 0 ∧ S.metric x v (S.J x v) = 0

theorem isTotallyRealPair_def (x : M) (u v : TangentSpace I x) :
    S.IsTotallyRealPair x u v ↔
      S.metric x u (S.J x u) = 0 ∧ S.metric x u (S.J x v) = 0 ∧ S.metric x v (S.J x v) = 0 :=
  Iff.rfl

@[simp, grind =] theorem isTotallyRealPair_iff (x : M) (u v : TangentSpace I x) :
    S.IsTotallyRealPair x u v ↔
      S.metric x u (S.J x u) = 0 ∧ S.metric x u (S.J x v) = 0 ∧ S.metric x v (S.J x v) = 0 :=
  Iff.rfl

theorem isTotallyRealPair_comm (x : M) (u v : TangentSpace I x) :
    S.IsTotallyRealPair x u v ↔ S.IsTotallyRealPair x v u := by
  have hsym : S.metric x v (S.J x u) = S.metric x u (S.J x v) := by
    rw [S.metric.apply_comm x v (S.J x u), S.metric_J_apply]
  simp only [isTotallyRealPair_iff, hsym]; tauto

theorem isTotallyRealPair_iff_forall_mem_span (x : M) (u v : TangentSpace I x) :
    S.IsTotallyRealPair x u v ↔
      ∀ a ∈ Submodule.span ℝ {u, v}, ∀ b ∈ Submodule.span ℝ {u, v},
        S.metric x a (S.J x b) = 0 := by
  constructor
  · rintro ⟨huu, huv, hvv⟩ a ha b hb
    obtain ⟨c₁, c₂, rfl⟩ := Submodule.mem_span_pair.1 ha
    obtain ⟨d₁, d₂, rfl⟩ := Submodule.mem_span_pair.1 hb
    have hvu : S.metric x v (S.J x u) = 0 := by
      rw [S.metric.apply_comm x v (S.J x u), S.metric_J_apply]; exact huv
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, huu, huv, hvu, hvv]; ring
  · intro h
    have hu : u ∈ Submodule.span ℝ ({u, v} : Set (TangentSpace I x)) :=
      Submodule.subset_span (Set.mem_insert u _)
    have hv : v ∈ Submodule.span ℝ ({u, v} : Set (TangentSpace I x)) :=
      Submodule.subset_span (Set.mem_insert_of_mem u rfl)
    exact ⟨h u hu u hu, h u hu v hv, h v hv v hv⟩

theorem pi2_eq_zero_of_isTotallyRealPair (x : M) {u v : TangentSpace I x}
    (h : S.IsTotallyRealPair x u v) : S.pi2 x u v v u = 0 := by
  rcases h with ⟨huu, huv, hvv⟩
  have hvu : S.metric x v (S.J x u) = 0 := by
    rw [S.metric.apply_comm x v (S.J x u), S.metric_J_apply]; exact huv
  rw [pi2_apply, hvv, huu, huv, hvu]; ring

/-- The 12-term Djelepov–Gribachev linear operator `ℒ(T)` acting on any quadrilinear form `T` on
`T_x M`. -/
def djelepovLHS (x : M)
    (T : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ]
      TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ)
    (u v w z : TangentSpace I x) : ℝ :=
  3 * (T u v w z + T u v (S.J x w) (S.J x z) +
      T (S.J x u) (S.J x v) w z + T (S.J x u) (S.J x v) (S.J x w) (S.J x z)) -
    T (S.J x v) (S.J x w) u z + T (S.J x u) (S.J x w) v z -
    T v w (S.J x u) (S.J x z) + T u w (S.J x v) (S.J x z) -
    T (S.J x u) w v (S.J x z) + T (S.J x v) w u (S.J x z) -
    T u (S.J x w) (S.J x v) z + T v (S.J x w) (S.J x u) z

theorem djelepovLHS_def (x : M)
    (T : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ]
      TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ)
    (u v w z : TangentSpace I x) :
    S.djelepovLHS x T u v w z =
      3 * (T u v w z + T u v (S.J x w) (S.J x z) +
          T (S.J x u) (S.J x v) w z + T (S.J x u) (S.J x v) (S.J x w) (S.J x z)) -
        T (S.J x v) (S.J x w) u z + T (S.J x u) (S.J x w) v z -
        T v w (S.J x u) (S.J x z) + T u w (S.J x v) (S.J x z) -
        T (S.J x u) w v (S.J x z) + T (S.J x v) w u (S.J x z) -
        T u (S.J x w) (S.J x v) z + T v (S.J x w) (S.J x u) z := by rfl

theorem djelepovLHS_sub (x : M)
    (T₁ T₂ : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ]
      TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ)
    (u v w z : TangentSpace I x) :
    S.djelepovLHS x (T₁ - T₂) u v w z =
      S.djelepovLHS x T₁ u v w z - S.djelepovLHS x T₂ u v w z := by
  simp only [djelepovLHS_def, LinearMap.sub_apply]; ring

theorem djelepovLHS_smul (x : M) (c : ℝ)
    (T : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ]
      TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ)
    (u v w z : TangentSpace I x) :
    S.djelepovLHS x (c • T) u v w z = c * S.djelepovLHS x T u v w z := by
  simp only [djelepovLHS_def, LinearMap.smul_apply, smul_eq_mul]; ring

/-- Exact identity `ℒ(π₁) = 8 * (π₁ + π₂)`. -/
theorem djelepovLHS_pi1 (x : M) (u v w z : TangentSpace I x) :
    S.djelepovLHS x (S.pi1 x) u v w z = 8 * (S.pi1 x u v w z + S.pi2 x u v w z) := by
  simp only [djelepovLHS_def, pi1_apply, pi2_apply]
  have h1 (a b : TangentSpace I x) : S.metric x (S.J x a) (S.J x b) = -S.metric x a b :=
    S.metric_J_J x a b
  have h2 (a b : TangentSpace I x) : S.metric x (S.J x a) b = S.metric x a (S.J x b) :=
    S.metric_J_apply x a b
  have h3 (a b : TangentSpace I x) : S.metric x b (S.J x a) = S.metric x a (S.J x b) := by
    rw [S.metric.apply_comm x b (S.J x a), S.metric_J_apply]
  have hs (a b : TangentSpace I x) : S.metric x a b = S.metric x b a := S.metric.apply_comm x a b
  simp_rw [h1, h2]
  rw [hs w v, hs w u, h3 u w, h3 w u, h3 u v, h3 v u, h3 z w, h3 v w, h3 z v, h3 w v]
  ring

end Algebraic

/-! ### 2. Lowered Curvature, Ricci, Scalar Curvatures, and Indefinite Weyl Tensor -/

section Curvature

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  (S : NordenStructure I M)

/-- The metric-lowered `(0, 4)`-curvature tensor `R(u, v, w, z) = g(R(u, v)w, z)` of `S`. -/
def curv (x : M) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ]
      TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ
    (fun u v ↦ (S.metric x).toBilinForm.compLeft (S.cov.curvatureTensor x u v))
    (fun _ _ _ ↦ by ext; simp) (fun _ _ _ ↦ by ext; simp)
    (fun _ _ _ ↦ by ext; simp) (fun _ _ _ ↦ by ext; simp)

theorem curv_def (x : M) (u v w z : TangentSpace I x) :
    S.curv x u v w z = S.metric x (S.cov.curvatureTensor x u v w) z := by rfl

@[simp, grind =] theorem curv_apply (x : M) (u v w z : TangentSpace I x) :
    S.curv x u v w z = S.metric x (S.cov.curvatureTensor x u v w) z := by rfl

theorem curv_antisymm_first (x : M) (u v w z : TangentSpace I x) :
    S.curv x u v w z = -S.curv x v u w z := by
  simp only [curv_apply, S.cov.curvatureTensor_antisymm x u v, LinearMap.neg_apply,
    map_neg, neg_apply]

theorem curv_antisymm_last (x : M) (u v w z : TangentSpace I x) :
    S.curv x u v w z = -S.curv x u v z w := by
  simpa only [curv_apply, S.metric.apply_comm x] using
    S.isLeviCivitaConnection.apply_curvatureTensor_eq_neg x u v w z

theorem curv_swap_pairs (x : M) (u v w z : TangentSpace I x) :
    S.curv x u v w z = S.curv x w z u v :=
  S.isLeviCivitaConnection.apply_curvatureTensor_swap_pairs x u v w z

theorem curv_cyclic_eq_zero (x : M) (u v w z : TangentSpace I x) :
    S.curv x u v w z + S.curv x v w u z + S.curv x w u v z = 0 := by
  simpa only [curv_apply, map_add, add_apply, map_zero, zero_apply] using
    congrArg (fun q ↦ S.metric x q z)
      (S.cov.curvatureTensor_cyclic_eq_zero S.isLeviCivitaConnection.torsion x u v w)

theorem curv_self_left (x : M) (u w z : TangentSpace I x) : S.curv x u u w z = 0 := by
  simp only [curv_apply, S.cov.curvatureTensor_self, LinearMap.zero_apply, map_zero, zero_apply]

theorem curv_self_right (x : M) (u v w : TangentSpace I x) : S.curv x u v w w = 0 := by
  have h := S.curv_antisymm_last x u v w w; linarith

/-- The **Ricci tensor** `ρ(v, w) = tr_g((u, z) ↦ R(u, v, w, z))` of `S`. -/
def ricci (x : M) : LinearMap.BilinForm ℝ (TangentSpace I x) := S.cov.ricciTensor x

theorem ricci_def (x : M) : S.ricci x = S.cov.ricciTensor x := by rfl

theorem ricci_eq_metricTrace (x : M) (u v : TangentSpace I x) :
    S.ricci x u v =
      (S.metric x).toBilinForm.metricTrace (S.metric.nondegenerate x)
        ((S.metric x).toBilinForm.compLeft (((S.cov.curvatureTensor x).flip u).flip v)) :=
  S.metric.ricciTensor_eq_metricTrace S.cov x u v

theorem ricci_eq_sum_dualBasis {ι : Type*} [Fintype ι] [DecidableEq ι] (x : M)
    (b : Module.Basis ι ℝ (TangentSpace I x)) (u v : TangentSpace I x) :
    S.ricci x u v =
      ∑ i, S.curv x ((S.metric x).toBilinForm.dualBasis (S.metric.nondegenerate x) b i)
        u v (b i) := by
  rw [ricci_eq_metricTrace,
    LinearMap.BilinForm.metricTrace_eq_sum_dualBasis _ (S.metric.nondegenerate x) _ b]; rfl

theorem ricci_eq_sum_pseudoOrthonormal {ι : Type*} [Fintype ι] [DecidableEq ι] (x : M)
    (b : Module.Basis ι ℝ (TangentSpace I x)) (ε : ι → ℝ) (hε : ∀ i, ε i ^ 2 = 1)
    (hb : ∀ i j, S.metric x (b i) (b j) = if i = j then ε i else 0)
    (u v : TangentSpace I x) :
    S.ricci x u v = ∑ i, ε i * S.curv x (b i) u v (b i) :=
  S.metric.ricciTensor_eq_sum_pseudoOrthonormal S.cov x b ε hε hb u v

theorem ricci_comm (x : M) (u v : TangentSpace I x) : S.ricci x u v = S.ricci x v u :=
  S.isLeviCivitaConnection.ricciTensor_comm x u v

theorem ricci_isSymm (x : M) : (S.ricci x).IsSymm := ⟨S.ricci_comm x⟩

/-- The **scalar curvature** `τ = tr_g(ρ)` of `S`. -/
def scalarCurv (x : M) : ℝ := S.metric.scalarCurvature S.cov x

theorem scalarCurv_def (x : M) : S.scalarCurv x = S.metric.scalarCurvature S.cov x := by rfl

theorem scalarCurv_eq_metricTrace (x : M) :
    S.scalarCurv x =
      (S.metric x).toBilinForm.metricTrace (S.metric.nondegenerate x) (S.ricci x) := by
  rw [scalarCurv_def, ricci_def, ContMDiffNondegenerateMetric.scalarCurvature_def]

theorem scalarCurv_eq_sum_dualBasis {ι : Type*} [Fintype ι] [DecidableEq ι] (x : M)
    (b : Module.Basis ι ℝ (TangentSpace I x)) :
    S.scalarCurv x =
      ∑ i, S.ricci x ((S.metric x).toBilinForm.dualBasis (S.metric.nondegenerate x) b i) (b i) := by
  rw [scalarCurv_eq_metricTrace]
  exact LinearMap.BilinForm.metricTrace_eq_sum_dualBasis (S.metric x).toBilinForm
    (S.metric.nondegenerate x) (S.ricci x) b

theorem scalarCurv_eq_double_sum_dualBasis {ι : Type*} [Fintype ι] [DecidableEq ι] (x : M)
    (b : Module.Basis ι ℝ (TangentSpace I x)) :
    S.scalarCurv x =
      ∑ i, ∑ j, S.curv x ((S.metric x).toBilinForm.dualBasis (S.metric.nondegenerate x) b i)
        ((S.metric x).toBilinForm.dualBasis (S.metric.nondegenerate x) b j) (b j) (b i) := by
  rw [S.scalarCurv_eq_sum_dualBasis x b]
  simp_rw [S.ricci_eq_sum_dualBasis x b]; exact Finset.sum_comm

theorem scalarCurv_eq_sum_pseudoOrthonormal {ι : Type*} [Fintype ι] [DecidableEq ι] (x : M)
    (b : Module.Basis ι ℝ (TangentSpace I x)) (ε : ι → ℝ) (hε : ∀ i, ε i ^ 2 = 1)
    (hb : ∀ i j, S.metric x (b i) (b j) = if i = j then ε i else 0) :
    S.scalarCurv x = ∑ i, ε i * S.ricci x (b i) (b i) :=
  S.metric.scalarCurvature_eq_sum_pseudoOrthonormal S.cov x b ε hε hb

/-- The **associated scalar curvature** `τ* = tr_g(ρ(·, J ·)) = g^{ij} ρ(eᵢ, J eⱼ)` of `S`. -/
def associatedScalarCurv (x : M) : ℝ :=
  (S.metric x).toBilinForm.metricTrace (S.metric.nondegenerate x)
    (LinearMap.BilinForm.compRight (S.cov.ricciTensor x) (S.J x).toLinearMap)

theorem associatedScalarCurv_def (x : M) :
    S.associatedScalarCurv x =
      (S.metric x).toBilinForm.metricTrace (S.metric.nondegenerate x)
        (LinearMap.BilinForm.compRight (S.ricci x) (S.J x).toLinearMap) := by
  change (S.metric x).toBilinForm.metricTrace (S.metric.nondegenerate x)
    (LinearMap.BilinForm.compRight (S.cov.ricciTensor x) (S.J x).toLinearMap) = _
  rw [ricci_def]

theorem associatedScalarCurv_eq_sum_dualBasis {ι : Type*} [Fintype ι] [DecidableEq ι] (x : M)
    (b : Module.Basis ι ℝ (TangentSpace I x)) :
    S.associatedScalarCurv x =
      ∑ i, S.ricci x ((S.metric x).toBilinForm.dualBasis (S.metric.nondegenerate x) b i)
        (S.J x (b i)) := by
  rw [associatedScalarCurv_def]
  exact LinearMap.BilinForm.metricTrace_eq_sum_dualBasis (S.metric x).toBilinForm
    (S.metric.nondegenerate x) _ b

theorem associatedScalarCurv_eq_sum_pseudoOrthonormal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : M) (b : Module.Basis ι ℝ (TangentSpace I x)) (ε : ι → ℝ) (hε : ∀ i, ε i ^ 2 = 1)
    (hb : ∀ i j, S.metric x (b i) (b j) = if i = j then ε i else 0) :
    S.associatedScalarCurv x = ∑ i, ε i * S.ricci x (b i) (S.J x (b i)) := by
  rw [associatedScalarCurv_def]
  exact LinearMap.BilinForm.metricTrace_eq_sum_pseudoOrthonormal (S.metric x).toBilinForm
    (S.metric.nondegenerate x) _ b ε hε
    (fun i j ↦ by simpa only [ContinuousLinearMap.toBilinForm_apply] using hb i j)

private def curvSlice12 (x : M) (a d' : TangentSpace I x) :
    LinearMap.BilinForm ℝ (TangentSpace I x) :=
  (S.curv x a).compr₂ (LinearMap.applyₗ d')

private def secondAssociatedPair (x : M) (u v : TangentSpace I x) :
    LinearMap.BilinForm ℝ (TangentSpace I x) :=
  (S.curvSlice12 x u (S.J x v)).compRight (S.J x).toLinearMap

private def secondAssociatedBilin (x : M) : LinearMap.BilinForm ℝ (TangentSpace I x) :=
  LinearMap.mk₂ ℝ
    (fun u v ↦ (S.metric x).toBilinForm.metricTrace (S.metric.nondegenerate x)
      (S.secondAssociatedPair x u v))
    (fun u₁ u₂ v ↦ by
      have h : S.secondAssociatedPair x (u₁ + u₂) v =
          S.secondAssociatedPair x u₁ v + S.secondAssociatedPair x u₂ v := by
        ext a b; simp [secondAssociatedPair, curvSlice12, LinearMap.BilinForm.compRight_apply]
      rw [h, LinearMap.BilinForm.metricTrace_add])
    (fun c u v ↦ by
      have h : S.secondAssociatedPair x (c • u) v = c • S.secondAssociatedPair x u v := by
        ext a b; simp [secondAssociatedPair, curvSlice12, LinearMap.BilinForm.compRight_apply]
      rw [h, LinearMap.BilinForm.metricTrace_smul]; rfl)
    (fun u v₁ v₂ ↦ by
      have h : S.secondAssociatedPair x u (v₁ + v₂) =
          S.secondAssociatedPair x u v₁ + S.secondAssociatedPair x u v₂ := by
        ext a b; simp [secondAssociatedPair, curvSlice12, LinearMap.BilinForm.compRight_apply]
      rw [h, LinearMap.BilinForm.metricTrace_add])
    (fun c u v ↦ by
      have h : S.secondAssociatedPair x u (c • v) = c • S.secondAssociatedPair x u v := by
        ext a b; simp [secondAssociatedPair, curvSlice12, LinearMap.BilinForm.compRight_apply]
      rw [h, LinearMap.BilinForm.metricTrace_smul]; rfl)

/-- The **second associated scalar curvature**
`τ** = g^{il} g^{jk} R(eᵢ, eⱼ, J eₖ, J eₗ)`, defined basis-freely by iterated metric trace. -/
def secondAssociatedScalarCurv (x : M) : ℝ :=
  (S.metric x).toBilinForm.metricTrace (S.metric.nondegenerate x) (S.secondAssociatedBilin x)

theorem secondAssociatedScalarCurv_eq_sum_dualBasis {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : M) (b : Module.Basis ι ℝ (TangentSpace I x)) :
    S.secondAssociatedScalarCurv x =
      ∑ i, ∑ j, S.curv x ((S.metric x).toBilinForm.dualBasis (S.metric.nondegenerate x) b i)
        ((S.metric x).toBilinForm.dualBasis (S.metric.nondegenerate x) b j)
        (S.J x (b j)) (S.J x (b i)) := by
  rw [secondAssociatedScalarCurv,
    LinearMap.BilinForm.metricTrace_eq_sum_dualBasis (S.metric x).toBilinForm
      (S.metric.nondegenerate x) _ b]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change (S.metric x).toBilinForm.metricTrace (S.metric.nondegenerate x)
    (S.secondAssociatedPair x _ _) = _
  rw [LinearMap.BilinForm.metricTrace_eq_sum_dualBasis (S.metric x).toBilinForm
    (S.metric.nondegenerate x) _ b]; rfl

theorem secondAssociatedScalarCurv_eq_sum_pseudoOrthonormal {ι : Type*} [Fintype ι]
    [DecidableEq ι] (x : M) (b : Module.Basis ι ℝ (TangentSpace I x)) (ε : ι → ℝ)
    (hε : ∀ i, ε i ^ 2 = 1) (hb : ∀ i j, S.metric x (b i) (b j) = if i = j then ε i else 0) :
    S.secondAssociatedScalarCurv x =
      ∑ i, ∑ j, ε i * ε j * S.curv x (b i) (b j) (S.J x (b j)) (S.J x (b i)) := by
  have hm : ∀ i j, (S.metric x).toBilinForm (b i) (b j) = if i = j then ε i else 0 :=
    fun i j ↦ by simpa only [ContinuousLinearMap.toBilinForm_apply] using hb i j
  rw [secondAssociatedScalarCurv,
    LinearMap.BilinForm.metricTrace_eq_sum_pseudoOrthonormal (S.metric x).toBilinForm
      (S.metric.nondegenerate x) _ b ε hε hm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change ε i * (S.metric x).toBilinForm.metricTrace (S.metric.nondegenerate x)
    (S.secondAssociatedPair x (b i) (b i)) = _
  rw [LinearMap.BilinForm.metricTrace_eq_sum_pseudoOrthonormal (S.metric x).toBilinForm
    (S.metric.nondegenerate x) _ b ε hε hm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  change ε i * (ε j * S.curv x (b i) (b j) (S.J x (b j)) (S.J x (b i))) = _; ring

/-- The **indefinite Weyl conformal curvature tensor** `W(R)` in real dimension `d = 2 * halfDim`:
`W(R) = R - 1 / (2 n - 2) * (ψ₁(ρ) - (τ / (2 n - 1)) * π₁)`. -/
def weylTensor (x : M) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ]
      TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ
    (fun u v ↦ S.curv x u v - (1 / (2 * (S.halfDim : ℝ) - 2)) •
      (S.psi1 x (S.ricci x) u v - (S.scalarCurv x / (2 * (S.halfDim : ℝ) - 1)) • S.pi1 x u v))
    (fun _ _ _ ↦ by ext; simp; ring) (fun _ _ _ ↦ by ext; simp; ring)
    (fun _ _ _ ↦ by ext; simp; ring) (fun _ _ _ ↦ by ext; simp; ring)

theorem weylTensor_apply (x : M) (u v w z : TangentSpace I x) :
    S.weylTensor x u v w z =
      S.curv x u v w z -
        (1 / (2 * (S.halfDim : ℝ) - 2)) *
          (S.psi1 x (S.ricci x) u v w z -
            (S.scalarCurv x / (2 * (S.halfDim : ℝ) - 1)) * S.pi1 x u v w z) := by
  simp only [weylTensor, LinearMap.mk₂_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    smul_eq_mul]

theorem weylTensor_antisymm_first (x : M) (u v w z : TangentSpace I x) :
    S.weylTensor x u v w z = -S.weylTensor x v u w z := by
  rw [weylTensor_apply, weylTensor_apply, S.curv_antisymm_first x u v,
    S.psi1_antisymm_first x (S.ricci x) u v, S.pi1_antisymm_first x u v]; ring

theorem weylTensor_antisymm_last (x : M) (u v w z : TangentSpace I x) :
    S.weylTensor x u v w z = -S.weylTensor x u v z w := by
  rw [weylTensor_apply, weylTensor_apply, S.curv_antisymm_last x u v w z,
    S.psi1_antisymm_last x (S.ricci x) u v w z, S.pi1_antisymm_last x u v w z]; ring

theorem weylTensor_swap_pairs (x : M) (u v w z : TangentSpace I x) :
    S.weylTensor x u v w z = S.weylTensor x w z u v := by
  rw [weylTensor_apply, weylTensor_apply, S.curv_swap_pairs x u v w z,
    S.psi1_swap_pairs x (S.ricci_isSymm x) u v w z, S.pi1_swap_pairs x u v w z]

theorem weylTensor_cyclic_eq_zero (x : M) (u v w z : TangentSpace I x) :
    S.weylTensor x u v w z + S.weylTensor x v w u z + S.weylTensor x w u v z = 0 := by
  have hR := S.curv_cyclic_eq_zero x u v w z
  have hP := S.psi1_cyclic_eq_zero x (S.ricci_isSymm x) u v w z
  have h1 := S.pi1_cyclic_eq_zero x u v w z
  simp only [weylTensor_apply]
  linear_combination hR - (1 / (2 * (S.halfDim : ℝ) - 2)) * hP +
    (1 / (2 * (S.halfDim : ℝ) - 2)) * (S.scalarCurv x / (2 * (S.halfDim : ℝ) - 1)) * h1

omit [FiniteDimensional ℝ E] [T2Space M] in
private lemma sum_dualBasis_metric_mul_bilin {ι : Type*} [Fintype ι] [DecidableEq ι] (x : M)
    (b : Module.Basis ι ℝ (TangentSpace I x)) (B : LinearMap.BilinForm ℝ (TangentSpace I x))
    (u v : TangentSpace I x) :
    ∑ i, S.metric x ((S.metric x).toBilinForm.dualBasis (S.metric.nondegenerate x) b i) u *
      B v (b i) = B v u := by
  let d := (S.metric x).toBilinForm.dualBasis (S.metric.nondegenerate x) b
  have hrepr (i) : S.metric x (d i) u = b.repr u i := by
    have hdd := LinearMap.BilinForm.dualBasis_dualBasis
      (S.metric.nondegenerate x) (S.metric.symm x) b
    have hr := LinearMap.BilinForm.dualBasis_repr_apply (S.metric.nondegenerate x) d u i
    rw [hdd, (S.metric.symm x).eq u (d i)] at hr
    exact hr.symm
  rw [show (∑ i, S.metric x (d i) u * B v (b i)) = ∑ i, b.repr u i * B v (b i) from
    Finset.sum_congr rfl fun i _ ↦ by rw [hrepr]]
  conv_rhs => rw [← b.sum_repr u]
  simp only [map_sum, map_smul, smul_eq_mul]

omit [FiniteDimensional ℝ E] [T2Space M] in
private lemma sum_dualBasis_bilin_mul_metric {ι : Type*} [Fintype ι] [DecidableEq ι] (x : M)
    (b : Module.Basis ι ℝ (TangentSpace I x)) (B : LinearMap.BilinForm ℝ (TangentSpace I x))
    (u v : TangentSpace I x) :
    ∑ i, S.metric x u (b i) *
      B ((S.metric x).toBilinForm.dualBasis (S.metric.nondegenerate x) b i) v = B u v := by
  let d := (S.metric x).toBilinForm.dualBasis (S.metric.nondegenerate x) b
  have hrepr (i) : S.metric x u (b i) = d.repr u i :=
    (LinearMap.BilinForm.dualBasis_repr_apply (S.metric.nondegenerate x) b u i).symm
  simp_rw [hrepr]
  conv_rhs =>
    rw [← d.sum_repr u]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]

omit [FiniteDimensional ℝ E] [T2Space M] in
private lemma sum_dualBasis_metric_self (x : M) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ (TangentSpace I x)) :
    ∑ i, S.metric x ((S.metric x).toBilinForm.dualBasis (S.metric.nondegenerate x) b i) (b i) =
      2 * (S.halfDim : ℝ) := by
  have : Nonempty M := ⟨x⟩
  have hcard : (Fintype.card ι : ℝ) = 2 * (S.halfDim : ℝ) := by
    rw [← Module.finrank_eq_card_basis b,
      show Module.finrank ℝ (TangentSpace I x) = 2 * S.halfDim from S.finrank_eq_two_mul_halfDim]
    push_cast; rfl
  have h1 (i) : S.metric x
      ((S.metric x).toBilinForm.dualBasis (S.metric.nondegenerate x) b i) (b i) = 1 := by
    simpa only [ContinuousLinearMap.toBilinForm_apply, ↓reduceIte] using
      LinearMap.BilinForm.apply_dualBasis_left (S.metric.nondegenerate x) b i i
  simp only [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hcard]

/-- In dimension `2 n ≥ 4` (i.e. `1 < halfDim`), contracting the first and fourth slots of
`weylTensor` against any dual basis vanishes identically. -/
theorem sum_dualBasis_weylTensor_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι] (x : M)
    (hn : 1 < S.halfDim) (b : Module.Basis ι ℝ (TangentSpace I x))
    (v w : TangentSpace I x) :
    ∑ i, S.weylTensor x
      ((S.metric x).toBilinForm.dualBasis (S.metric.nondegenerate x) b i) v w (b i) = 0 := by
  let d := (S.metric x).toBilinForm.dualBasis (S.metric.nondegenerate x) b
  have h1lt : (1 : ℝ) < S.halfDim := Nat.one_lt_cast.mpr hn
  have hd2 : (2 * (S.halfDim : ℝ) - 2) ≠ 0 := by linarith
  have hd1 : (2 * (S.halfDim : ℝ) - 1) ≠ 0 := by linarith
  have hR : ∑ i, S.curv x (d i) v w (b i) = S.ricci x v w :=
    (S.ricci_eq_sum_dualBasis x b v w).symm
  have hpsi : ∑ i, S.psi1 x (S.ricci x) (d i) v w (b i) =
      (2 * (S.halfDim : ℝ) - 2) * S.ricci x v w + S.scalarCurv x * S.metric x v w := by
    have hsm : ∑ i, S.metric x (d i) (b i) * S.ricci x v w =
        (2 * (S.halfDim : ℝ)) * S.ricci x v w := by
      rw [← Finset.sum_mul, S.sum_dualBasis_metric_self x b]
    have hms : ∑ i, S.metric x v w * S.ricci x (d i) (b i) = S.metric x v w * S.scalarCurv x := by
      rw [← Finset.mul_sum, ← S.scalarCurv_eq_sum_dualBasis x b]
    have hm1 : ∑ i, S.metric x (d i) w * S.ricci x v (b i) = S.ricci x v w :=
      S.sum_dualBasis_metric_mul_bilin x b (S.ricci x) w v
    have hm2 : ∑ i, S.metric x v (b i) * S.ricci x (d i) w = S.ricci x v w :=
      S.sum_dualBasis_bilin_mul_metric x b (S.ricci x) v w
    simp only [psi1_apply, Finset.sum_sub_distrib, Finset.sum_add_distrib, hm2, hm1, hms, hsm]
    ring
  have hpi1 : ∑ i, S.pi1 x (d i) v w (b i) = (2 * (S.halfDim : ℝ) - 1) * S.metric x v w := by
    have h1 : ∑ i, S.metric x v w * S.metric x (d i) (b i) =
        S.metric x v w * (2 * (S.halfDim : ℝ)) := by
      rw [← Finset.mul_sum, S.sum_dualBasis_metric_self x b]
    have h2 : ∑ i, S.metric x (d i) w * S.metric x v (b i) = S.metric x v w := by
      simpa only [ContinuousLinearMap.toBilinForm_apply] using
        S.sum_dualBasis_metric_mul_bilin x b (S.metric x).toBilinForm w v
    simp only [pi1_apply, Finset.sum_sub_distrib, h1, h2]; ring
  simp only [weylTensor_apply, Finset.sum_sub_distrib, ← Finset.mul_sum]
  change ∑ i, S.curv x (d i) v w (b i) -
      (1 / (2 * (S.halfDim : ℝ) - 2)) * (∑ i, S.psi1 x (S.ricci x) (d i) v w (b i) -
        (S.scalarCurv x / (2 * (S.halfDim : ℝ) - 1)) * ∑ i, S.pi1 x (d i) v w (b i)) = 0
  rw [hR, hpsi, hpi1]
  field_simp [hd1, hd2]; ring

/-- Basis-free trace-freeness of `weylTensor` in dimension `2 n ≥ 4` (`1 < halfDim`). -/
theorem metricTrace_weylTensor_eq_zero (x : M) (hn : 1 < S.halfDim)
    (v w : TangentSpace I x) :
    (S.metric x).toBilinForm.metricTrace (S.metric.nondegenerate x)
      ((LinearMap.applyₗ w).comp ((S.weylTensor x).flip v)) = 0 := by
  let b := Module.finBasis ℝ (TangentSpace I x)
  rw [LinearMap.BilinForm.metricTrace_eq_sum_dualBasis _ (S.metric.nondegenerate x) _ b]
  exact S.sum_dualBasis_weylTensor_eq_zero x hn b v w

end Curvature


end Manifold.NordenStructure

end
