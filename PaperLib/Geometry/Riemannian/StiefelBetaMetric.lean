module

public import PaperLib.Analysis.Matrix.MetricProjection
public import PaperLib.Geometry.Riemannian.WeightedStiefel
public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.Geometry.Manifold.Instances.Stiefel
public import TauCeti.Geometry.Manifold.Riemannian.ArcLength
public import TauCeti.Geometry.Manifold.Riemannian.Distance
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Compact
public import TauCeti.Geometry.Manifold.Riemannian.Pullback.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Section
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# The Stiefel Manifold under the One-Parameter $\beta$-Riemannian Metric Family

Develops the topological, matrix-coordinate, and Riemannian geometry of the real Stiefel manifold
$\mathrm{St}(E, k) = \{v : \mathrm{Fin}\, k \to E \mid \mathrm{Orthonormal}\; \mathbb{R}\; v\}$
(`TauCeti.stiefel`) and its Euclidean matrix model
$\mathrm{St}(\iota, p) = \{U \in \mathbb{R}^{\iota \times p} \mid U^\top U = I_p\}$ equipped with
the one-parameter family of $\beta$-Riemannian metrics ($\beta > 0$):
$$
  g_\beta(\Delta_1, \Delta_2)
  = \mathrm{tr}\!\left(\Delta_1^\top (I - (1 - \beta) U U^\top) \Delta_2\right)
  = \beta \langle U^\top \Delta_1, U^\top \Delta_2 \rangle_F
    + \langle (I - U U^\top) \Delta_1, (I - U U^\top) \Delta_2 \rangle_F,
$$
interpolating between the canonical homogeneous metric at $\beta = 1/2$ and the induced ambient
Euclidean (Frobenius) metric at $\beta = 1$ (Edelman, Arias, and Smith 1998; Absil, Mahony, and
Sepulchre 2008; Hüper, Markina, and Silva Leite 2021; Zimmermann and Hüper 2022; Mataigne, Absil,
and Miolane 2026).

## Main declarations

* `Stiefel.modelSpace`, `Stiefel.modelCorners`, `Stiefel.finrank_modelSpace`.
* `Stiefel.isPathConnected_stiefel`, `Stiefel.pathConnectedSpace_of_lt`,
  `Stiefel.preconnectedSpace_of_lt`, `Stiefel.preconnectedSpace_stiefel_euclidean`.
* `Stiefel.toMatrix`, `Stiefel.ofMatrix`, `Stiefel.ambientMatrixEquiv`,
  `Stiefel.contMDiff_toMatrix`, `Stiefel.injective_mfderiv_toMatrix`, `Stiefel.tangentToMatrix`,
  `Stiefel.transpose_toMatrix_mul_tangentToMatrix_add`, `Stiefel.mem_range_tangentToMatrix_iff`,
  `Stiefel.codRestrict_stiefel_of_matrix`, `Stiefel.tangentToMatrix_curveVelocity_ofMatrix`.
* `Stiefel.betaAmbientBilin`, `Stiefel.betaAmbientBilinDeriv`,
  `Stiefel.hasFDerivAt_betaAmbientBilin`, `Stiefel.betaAmbientBilin_self_eq`,
  `Stiefel.betaAmbientBilin_self_bounds`, `Stiefel.betaMetric`, `Stiefel.WithBetaMetric`,
  `Stiefel.toWithBeta`, `Stiefel.ofWithBeta`, `Stiefel.withBetaTangentToMatrix`,
  `Stiefel.inner_withBetaMetric`, `Stiefel.norm_sq_withBetaMetric`,
  `Stiefel.norm_withBetaMetric_one`.
* `Stiefel.betaPathELength`, `Stiefel.betaEDist`, `Stiefel.betaDist`, `Stiefel.betaCurveLength`,
  `Stiefel.betaPathELength_eq_ofReal_betaCurveLength`, and concrete witnesses on
  $\mathrm{St}(3, 2)$.
-/

public section

open Bundle Function Manifold MeasureTheory Module Set
open scoped ContDiff ENNReal InnerProductSpace Manifold Matrix NNReal Topology

noncomputable section

namespace Stiefel

/-- Scoped topology aligning `TopologicalSpace (Matrix m n α)` syntactically with the topology
underlying `Matrix.frobeniusSeminormedAddCommGroup` (which is definitionally the entrywise product
topology), analogous to `Matrix.linftyOpTopologicalSpace`. -/
scoped instance instMatrixFrobeniusTopologicalSpace (m n : Type*) [Fintype m] [Fintype n]
    (α : Type*) [SeminormedAddCommGroup α] : TopologicalSpace (Matrix m n α) :=
  (Matrix.frobeniusSeminormedAddCommGroup (m := m) (n := n) (α := α)).toPseudoMetricSpace
    |>.toUniformSpace |>.toTopologicalSpace

/-! ### 1. Model space and boundaryless corners for `TauCeti.stiefel` -/

section Model

/-- Canonical Euclidean model space $\mathbb{R}^{k \dim E - \binom{k+1}{2}}$ underlying the
smooth level-set manifold structure on `TauCeti.stiefel E k`. -/
abbrev modelSpace (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (k : ℕ) : Type :=
  Fin (k * Module.finrank ℝ E - (k + 1).choose 2) → ℝ

/-- Trivial boundaryless model with corners on `Stiefel.modelSpace E k`, definitionally matching
`TauCeti.stiefel.instChartedSpace` and `TauCeti.stiefel.instIsManifold`. -/
abbrev modelCorners (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (k : ℕ) :
    ModelWithCorners ℝ (modelSpace E k) (modelSpace E k) :=
  𝓘(ℝ, modelSpace E k)

/-- Real dimension of `Stiefel.modelSpace E k`. -/
theorem finrank_modelSpace (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (k : ℕ) :
    Module.finrank ℝ (modelSpace E k) = k * Module.finrank ℝ E - (k + 1).choose 2 :=
  Module.finrank_fin_fun ℝ

end Model

/-! ### 2. Path-connectedness of `TauCeti.stiefel E k` when `k < finrank ℝ E` -/

section PathConnected

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private def planarRot (x u : E) (φ : ℝ) (z : E) : E :=
  (z - ⟪x, z⟫_ℝ • x - ⟪u, z⟫_ℝ • u) +
    (Real.cos φ * ⟪x, z⟫_ℝ - Real.sin φ * ⟪u, z⟫_ℝ) • x +
    (Real.sin φ * ⟪x, z⟫_ℝ + Real.cos φ * ⟪u, z⟫_ℝ) • u

private lemma planarRot_zero (x u z : E) : planarRot x u 0 z = z := by
  simp only [planarRot, Real.cos_zero, Real.sin_zero, one_mul, zero_mul, sub_zero, zero_add]
  abel

private lemma planarRot_of_orth {x u z : E} (hx : ⟪x, z⟫_ℝ = 0) (hu : ⟪u, z⟫_ℝ = 0) (φ : ℝ) :
    planarRot x u φ z = z := by
  simp [planarRot, hx, hu]

private lemma planarRot_self_left {x u : E} (hx : ‖x‖ = 1) (hxu : ⟪x, u⟫_ℝ = 0) (φ : ℝ) :
    planarRot x u φ x = Real.cos φ • x + Real.sin φ • u := by
  have hxx : ⟪x, x⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hx, one_pow]
  have hux : ⟪u, x⟫_ℝ = 0 := by rw [real_inner_comm, hxu]
  rw [planarRot, hxx, hux]
  simp only [one_smul, zero_smul, sub_self, sub_zero, zero_add, mul_one, mul_zero, add_zero]

private lemma inner_planarRot {x u : E} (hx : ‖x‖ = 1) (hu : ‖u‖ = 1) (hxu : ⟪x, u⟫_ℝ = 0)
    (φ : ℝ) (z₁ z₂ : E) :
    ⟪planarRot x u φ z₁, planarRot x u φ z₂⟫_ℝ = ⟪z₁, z₂⟫_ℝ := by
  have hxx : ⟪x, x⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hx, one_pow]
  have huu : ⟪u, u⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
  have hux : ⟪u, x⟫_ℝ = 0 := by rw [real_inner_comm, hxu]
  set a₁ := ⟪x, z₁⟫_ℝ
  set b₁ := ⟪u, z₁⟫_ℝ
  set a₂ := ⟪x, z₂⟫_ℝ
  set b₂ := ⟪u, z₂⟫_ℝ
  set r₁ := z₁ - a₁ • x - b₁ • u
  set r₂ := z₂ - a₂ • x - b₂ • u
  have hr₁x : ⟪r₁, x⟫_ℝ = 0 := by
    simp only [r₁, inner_sub_left, real_inner_smul_left, hxx, hux]
    rw [real_inner_comm x z₁]
    ring
  have hr₁u : ⟪r₁, u⟫_ℝ = 0 := by
    simp only [r₁, inner_sub_left, real_inner_smul_left, hxu, huu]
    rw [real_inner_comm u z₁]
    ring
  have hr₂x : ⟪x, r₂⟫_ℝ = 0 := by
    simp only [r₂, inner_sub_right, real_inner_smul_right, hxx, hxu]
    ring
  have hr₂u : ⟪u, r₂⟫_ℝ = 0 := by
    simp only [r₂, inner_sub_right, real_inner_smul_right, hux, huu]
    ring
  have hz₁ : z₁ = r₁ + a₁ • x + b₁ • u := by simp [r₁]; abel
  have hz₂ : z₂ = r₂ + a₂ • x + b₂ • u := by simp [r₂]; abel
  have hexp (c₁ d₁ c₂ d₂ : ℝ) :
      ⟪r₁ + c₁ • x + d₁ • u, r₂ + c₂ • x + d₂ • u⟫_ℝ =
        ⟪r₁, r₂⟫_ℝ + c₁ * c₂ + d₁ * d₂ := by
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      hr₁x, hr₁u, hr₂x, hr₂u, hxx, huu, hxu, hux]
    ring
  have h1 := hexp (Real.cos φ * a₁ - Real.sin φ * b₁) (Real.sin φ * a₁ + Real.cos φ * b₁)
    (Real.cos φ * a₂ - Real.sin φ * b₂) (Real.sin φ * a₂ + Real.cos φ * b₂)
  have h2 : ⟪z₁, z₂⟫_ℝ = ⟪r₁, r₂⟫_ℝ + a₁ * a₂ + b₁ * b₂ := by
    conv_lhs => rw [hz₁, hz₂]
    exact hexp a₁ b₁ a₂ b₂
  change ⟪r₁ + _ • x + _ • u, r₂ + _ • x + _ • u⟫_ℝ = ⟪z₁, z₂⟫_ℝ
  rw [h1, h2]
  have hcs := Real.cos_sq_add_sin_sq φ
  linear_combination (a₁ * a₂ + b₁ * b₂) * hcs

private lemma exists_orth_unit_in_submodule_of_two_le_finrank [FiniteDimensional ℝ E]
    {W : Submodule ℝ E} (hW : 2 ≤ Module.finrank ℝ W) {x y : E}
    (hxW : x ∈ W) (hyW : y ∈ W) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ∃ (u : E) (θ : ℝ), u ∈ W ∧ ‖u‖ = 1 ∧ ⟪x, u⟫_ℝ = 0 ∧
      Real.cos θ • x + Real.sin θ • u = y := by
  set c := ⟪x, y⟫_ℝ
  set w := y - c • x
  have hc_abs : |c| ≤ 1 := by
    simpa [c, hx, hy] using abs_real_inner_le_norm x y
  have hc_le : -1 ≤ c ∧ c ≤ 1 := abs_le.mp hc_abs
  have hwW : w ∈ W := W.sub_mem hyW (W.smul_mem c hxW)
  by_cases hw0 : w = 0
  · have hy_eq : y = c • x := sub_eq_zero.mp hw0
    have hc_norm : |c| = 1 := by
      have h1 : ‖c • x‖ = 1 := hy_eq ▸ hy
      rwa [norm_smul, Real.norm_eq_abs, hx, mul_one] at h1
    let xW : W := ⟨x, hxW⟩
    have hxW_ne : xW ≠ 0 := fun h0 ↦ by
      have : x = 0 := congrArg Subtype.val h0
      simp [this] at hx
    let L : Submodule ℝ W := ℝ ∙ xW
    have hfinL : Module.finrank ℝ L = 1 := finrank_span_singleton hxW_ne
    have hsum := L.finrank_add_finrank_orthogonal
    have hpos : 0 < Module.finrank ℝ Lᗮ := by omega
    let bL := Module.finBasis ℝ Lᗮ
    let uL : Lᗮ := bL ⟨0, hpos⟩
    let uW : W := uL.1
    have hu_ne : (uW : E) ≠ 0 := fun h0 ↦
      bL.ne_zero ⟨0, hpos⟩ (Subtype.ext (Subtype.ext h0))
    let u : E := ‖(uW : E)‖⁻¹ • (uW : E)
    have huW' : u ∈ W := W.smul_mem _ uW.2
    have hu_norm : ‖u‖ = 1 := by
      simp [u, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu_ne)]
    have hxu : ⟪x, u⟫_ℝ = 0 := by
      have h0 : ⟪xW, uW⟫_ℝ = 0 :=
        (Submodule.mem_orthogonal_singleton_iff_inner_right).mp uL.2
      have h0' : ⟪x, (uW : E)⟫_ℝ = 0 := h0
      simp [u, real_inner_smul_right, h0']
    rcases eq_or_eq_neg_of_abs_eq hc_norm with hc1 | hcm1
    · refine ⟨u, 0, huW', hu_norm, hxu, ?_⟩
      simp [hy_eq, hc1]
    · refine ⟨u, Real.pi, huW', hu_norm, hxu, ?_⟩
      simp [hy_eq, hcm1]
  · have hw_ne : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw0
    let u : E := ‖w‖⁻¹ • w
    let θ : ℝ := Real.arccos c
    have huW : u ∈ W := W.smul_mem _ hwW
    have hu_norm : ‖u‖ = 1 := by simp [u, norm_smul, inv_mul_cancel₀ hw_ne]
    have hxx : ⟪x, x⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hx, one_pow]
    have hyy : ⟪y, y⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hy, one_pow]
    have hxw : ⟪x, w⟫_ℝ = 0 := by
      simp only [w, inner_sub_right, real_inner_smul_right, hxx]
      ring
    have hxu : ⟪x, u⟫_ℝ = 0 := by simp [u, real_inner_smul_right, hxw]
    have hw_sq : ‖w‖ ^ 2 = 1 - c ^ 2 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [w, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
        hyy, hxx]
      rw [real_inner_comm x y]
      ring
    have hsin : Real.sin θ = ‖w‖ := by
      rw [show θ = Real.arccos c from rfl, Real.sin_arccos, ← hw_sq,
        Real.sqrt_sq (norm_nonneg w)]
    have hcos : Real.cos θ = c := Real.cos_arccos hc_le.1 hc_le.2
    refine ⟨u, θ, huW, hu_norm, hxu, ?_⟩
    rw [hcos, hsin]
    simp only [u, smul_smul, mul_inv_cancel₀ hw_ne, one_smul, w]
    abel

private lemma joined_stiefel_of_agree_prefix [FiniteDimensional ℝ E] {k : ℕ}
    (hk : k < Module.finrank ℝ E) :
    ∀ (m : ℕ) {v w : TauCeti.stiefel E k},
      (∀ i : Fin k, i.1 < k - m → v.1 i = w.1 i) → Joined v w
  | 0, v, w, hagree => by
    have hvw : v = w := Subtype.ext <| funext fun i ↦ hagree i (by omega)
    exact hvw ▸ Joined.refl w
  | m + 1, v, w, hagree => by
    classical
    by_cases hkm : k < m + 1
    · exact joined_stiefel_of_agree_prefix hk m fun i hi ↦ by omega
    · push Not at hkm
      set j : ℕ := k - (m + 1)
      have hj_lt : j < k := by omega
      have hj_succ : k - m = j + 1 := by omega
      let j₀ : Fin k := ⟨j, hj_lt⟩
      let f : Fin j → E := fun i ↦ v.1 ⟨i.1, by omega⟩
      let S : Submodule ℝ E := Submodule.span ℝ (Set.range f)
      let W : Submodule ℝ E := Sᗮ
      have hfinS : Module.finrank ℝ S ≤ j := by
        calc Module.finrank ℝ S ≤ (Set.range f).toFinset.card := finrank_span_le_card (Set.range f)
          _ = Fintype.card (Set.range f) := Set.toFinset_card (Set.range f)
          _ ≤ Fintype.card (Fin j) := Fintype.card_range_le f
          _ = j := Fintype.card_fin j
      have hfinW : 2 ≤ Module.finrank ℝ W := by
        have hsum := S.finrank_add_finrank_orthogonal
        rw [show Sᗮ = W from rfl] at hsum
        omega
      have hv_orth := TauCeti.mem_stiefel_iff.mp v.2
      have hw_orth := TauCeti.mem_stiefel_iff.mp w.2
      have hxW : v.1 j₀ ∈ W := by
        rw [Submodule.mem_orthogonal]
        intro s hs
        refine Submodule.span_induction (fun z hz ↦ ?_) (by simp)
          (fun _ _ _ _ h₁ h₂ ↦ by rw [inner_add_left, h₁, h₂, add_zero])
          (fun r _ _ h₁ ↦ by rw [real_inner_smul_left, h₁, mul_zero]) hs
        rcases hz with ⟨i, rfl⟩
        exact hv_orth.2 (fun heq ↦ i.2.ne (congrArg Fin.val heq))
      have hyW : w.1 j₀ ∈ W := by
        rw [Submodule.mem_orthogonal]
        intro s hs
        refine Submodule.span_induction (fun z hz ↦ ?_) (by simp)
          (fun _ _ _ _ h₁ h₂ ↦ by rw [inner_add_left, h₁, h₂, add_zero])
          (fun r _ _ h₁ ↦ by rw [real_inner_smul_left, h₁, mul_zero]) hs
        rcases hz with ⟨i, rfl⟩
        have hfw : f i = w.1 ⟨i.1, by omega⟩ := hagree ⟨i.1, by omega⟩ i.2
        rw [hfw]
        exact hw_orth.2 (fun heq ↦ i.2.ne (congrArg Fin.val heq))
      obtain ⟨u, θ, huW, hu_norm, hxu, hrot_end⟩ :=
        exists_orth_unit_in_submodule_of_two_le_finrank hfinW hxW hyW
          (hv_orth.1 j₀) (hw_orth.1 j₀)
      let γ : ℝ → TauCeti.stiefel E k := fun t ↦
        ⟨fun i ↦ planarRot (v.1 j₀) u (t * θ) (v.1 i), by
          rw [TauCeti.mem_stiefel_iff, orthonormal_iff_ite]
          intro i₁ i₂
          rw [inner_planarRot (hv_orth.1 j₀) hu_norm hxu]
          exact orthonormal_iff_ite.mp hv_orth i₁ i₂⟩
      have hγ_cont : Continuous γ :=
        continuous_induced_rng.mpr <| continuous_pi fun i ↦ by
          change Continuous fun t : ℝ ↦
            (v.1 i - ⟪v.1 j₀, v.1 i⟫_ℝ • v.1 j₀ - ⟪u, v.1 i⟫_ℝ • u) +
              (Real.cos (t * θ) * ⟪v.1 j₀, v.1 i⟫_ℝ - Real.sin (t * θ) * ⟪u, v.1 i⟫_ℝ) • v.1 j₀ +
              (Real.sin (t * θ) * ⟪v.1 j₀, v.1 i⟫_ℝ + Real.cos (t * θ) * ⟪u, v.1 i⟫_ℝ) • u
          fun_prop
      have hγ0 : γ 0 = v := Subtype.ext <| funext fun i ↦ by simp [γ, planarRot_zero]
      have hjoin_v : Joined v (γ 1) :=
        ⟨{ toFun := fun t ↦ γ t.1
           continuous_toFun := hγ_cont.comp continuous_subtype_val
           source' := hγ0
           target' := rfl }⟩
      refine hjoin_v.trans (joined_stiefel_of_agree_prefix hk m fun i hi ↦ ?_)
      rw [hj_succ] at hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi_lt | hi_eq
      · have hmemS : v.1 i ∈ S := Submodule.subset_span ⟨⟨i.1, hi_lt⟩, rfl⟩
        have h1 : ⟪v.1 j₀, v.1 i⟫_ℝ = 0 := by
          rw [real_inner_comm]
          exact (S.mem_orthogonal (v.1 j₀)).mp hxW _ hmemS
        have h2 : ⟪u, v.1 i⟫_ℝ = 0 := by
          rw [real_inner_comm]
          exact (S.mem_orthogonal u).mp huW _ hmemS
        change planarRot (v.1 j₀) u (1 * θ) (v.1 i) = w.1 i
        rw [planarRot_of_orth h1 h2, hagree i hi_lt]
      · have hi_eq' : i = j₀ := Fin.ext hi_eq
        subst hi_eq'
        change planarRot (v.1 j₀) u (1 * θ) (v.1 j₀) = w.1 j₀
        rw [one_mul, planarRot_self_left (hv_orth.1 j₀) hxu, hrot_end]

/-- When $k < \dim_{\mathbb{R}} E$, the Stiefel set `TauCeti.stiefel E k` is path-connected in
`Fin k → E`. -/
theorem isPathConnected_stiefel [FiniteDimensional ℝ E] {k : ℕ} (hk : k < Module.finrank ℝ E) :
    IsPathConnected (TauCeti.stiefel E k) := by
  rw [isPathConnected_iff_pathConnectedSpace]
  have hne : Nonempty (TauCeti.stiefel E k) :=
    ((TauCeti.nonempty_stiefel (E := E) (k := k)).mpr hk.le).to_subtype
  exact
    { nonempty := hne
      joined := fun v w ↦
        joined_stiefel_of_agree_prefix hk k fun _ hi ↦ by simp at hi }

/-- When $k < \dim_{\mathbb{R}} E$, the Stiefel manifold `TauCeti.stiefel E k` is a
`PathConnectedSpace`. -/
theorem pathConnectedSpace_of_lt [FiniteDimensional ℝ E] {k : ℕ} (hk : k < Module.finrank ℝ E) :
    PathConnectedSpace (TauCeti.stiefel E k) :=
  isPathConnected_iff_pathConnectedSpace.mp (isPathConnected_stiefel hk)

/-- When $k < \dim_{\mathbb{R}} E$, the Stiefel manifold `TauCeti.stiefel E k` is a
`PreconnectedSpace`. -/
theorem preconnectedSpace_of_lt [FiniteDimensional ℝ E] {k : ℕ} (hk : k < Module.finrank ℝ E) :
    PreconnectedSpace (TauCeti.stiefel E k) := by
  let _ : PathConnectedSpace (TauCeti.stiefel E k) := pathConnectedSpace_of_lt hk
  infer_instance

/-- For $p < n$, the Euclidean Stiefel manifold `TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p` is
path-connected. -/
theorem pathConnectedSpace_stiefel_euclidean {n p : ℕ} (hpn : p < n) :
    PathConnectedSpace (TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p) :=
  pathConnectedSpace_of_lt (by simpa [finrank_euclideanSpace_fin] using hpn)

/-- For $p < n$, the Euclidean Stiefel manifold `TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p` is
preconnected. -/
theorem preconnectedSpace_stiefel_euclidean {n p : ℕ} (hpn : p < n) :
    PreconnectedSpace (TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p) :=
  preconnectedSpace_of_lt (by simpa [finrank_euclideanSpace_fin] using hpn)

end PathConnected

/-! ### 3. Matrix representation, immersion into $\mathbb{R}^{\iota \times p}$, and tangent space -/

section MatrixModel

open scoped Matrix.Norms.Frobenius

/-- Column-matrix representation $U \in \mathbb{R}^{\iota \times p}$ of an orthonormal $p$-frame
in `EuclideanSpace ℝ ι`. -/
def toMatrix {ι : Type*} [Fintype ι] {p : ℕ}
    (U : TauCeti.stiefel (EuclideanSpace ℝ ι) p) : Matrix ι (Fin p) ℝ :=
  Matrix.of fun i j ↦ (U.1 j).ofLp i

theorem toMatrix_def {ι : Type*} [Fintype ι] {p : ℕ}
    (U : TauCeti.stiefel (EuclideanSpace ℝ ι) p) :
    toMatrix U = Matrix.of fun i j ↦ (U.1 j).ofLp i := by
  rfl

@[simp, grind =]
theorem toMatrix_apply {ι : Type*} [Fintype ι] {p : ℕ}
    (U : TauCeti.stiefel (EuclideanSpace ℝ ι) p) (i : ι) (j : Fin p) :
    toMatrix U i j = (U.1 j).ofLp i := by
  rfl

/-- Orthonormal $p$-frame in `EuclideanSpace ℝ ι` constructed from a matrix
$M \in \mathbb{R}^{\iota \times p}$ satisfying $M^\top M = I_p$. -/
def ofMatrix {ι : Type*} [Fintype ι] {p : ℕ} (M : Matrix ι (Fin p) ℝ) (hM : Mᵀ * M = 1) :
    TauCeti.stiefel (EuclideanSpace ℝ ι) p :=
  ⟨fun j ↦ WithLp.toLp 2 fun i ↦ M i j, by
    rw [TauCeti.mem_stiefel_iff, orthonormal_iff_ite]
    intro j₁ j₂
    have hij := congr_fun (congr_fun hM j₁) j₂
    simpa [PiLp.inner_apply, RCLike.inner_apply, Matrix.mul_apply, Matrix.one_apply,
      mul_comm] using hij⟩

theorem ofMatrix_def {ι : Type*} [Fintype ι] {p : ℕ} (M : Matrix ι (Fin p) ℝ)
    (hM : Mᵀ * M = 1) :
    (ofMatrix M hM : Fin p → EuclideanSpace ℝ ι) = fun j ↦ WithLp.toLp 2 fun i ↦ M i j := by
  rfl

@[simp]
theorem coe_ofMatrix_apply {ι : Type*} [Fintype ι] {p : ℕ} (M : Matrix ι (Fin p) ℝ)
    (hM : Mᵀ * M = 1) (j : Fin p) (i : ι) :
    ((ofMatrix M hM).1 j).ofLp i = M i j := by
  rfl

@[simp]
theorem toMatrix_ofMatrix {ι : Type*} [Fintype ι] {p : ℕ} (M : Matrix ι (Fin p) ℝ)
    (hM : Mᵀ * M = 1) : toMatrix (ofMatrix M hM) = M := by
  ext i j
  rfl

/-- Every Stiefel frame matrix satisfies $U^\top U = I_p$. -/
@[simp]
theorem transpose_toMatrix_mul_self {ι : Type*} [Fintype ι] {p : ℕ}
    (U : TauCeti.stiefel (EuclideanSpace ℝ ι) p) : (toMatrix U)ᵀ * toMatrix U = 1 := by
  have hU := orthonormal_iff_ite.mp (TauCeti.mem_stiefel_iff.mp U.2)
  ext j₁ j₂
  have hij := hU j₁ j₂
  simpa [PiLp.inner_apply, RCLike.inner_apply, Matrix.mul_apply, Matrix.one_apply,
    mul_comm] using hij

@[simp]
theorem ofMatrix_toMatrix {ι : Type*} [Fintype ι] {p : ℕ}
    (U : TauCeti.stiefel (EuclideanSpace ℝ ι) p) :
    ofMatrix (toMatrix U) (transpose_toMatrix_mul_self U) = U :=
  Subtype.ext <| funext fun _ ↦ (WithLp.ext_iff 2).mpr <| funext fun _ ↦ rfl

/-- `Stiefel.toMatrix` is injective. -/
theorem toMatrix_injective {ι : Type*} [Fintype ι] {p : ℕ} :
    Function.Injective (toMatrix (ι := ι) (p := p)) := fun U V h ↦ by
  rw [← ofMatrix_toMatrix U, ← ofMatrix_toMatrix V]
  congr 1

@[simp]
theorem toMatrix_inj {ι : Type*} [Fintype ι] {p : ℕ}
    {U V : TauCeti.stiefel (EuclideanSpace ℝ ι) p} :
    toMatrix U = toMatrix V ↔ U = V :=
  toMatrix_injective.eq_iff

/-- Every Stiefel frame matrix has orthonormal columns. -/
theorem isOrthonormalCols_toMatrix {ι : Type*} [Fintype ι] {p : ℕ}
    (U : TauCeti.stiefel (EuclideanSpace ℝ ι) p) : (toMatrix U).IsOrthonormalCols :=
  Matrix.isOrthonormalCols_iff.mpr (transpose_toMatrix_mul_self U)

/-- Every Stiefel frame matrix belongs to `Matrix.stiefelMatrixSet ι (Fin p)`. -/
theorem toMatrix_mem_stiefelMatrixSet {ι : Type*} [Fintype ι] {p : ℕ}
    (U : TauCeti.stiefel (EuclideanSpace ℝ ι) p) :
    toMatrix U ∈ Matrix.stiefelMatrixSet ι (Fin p) :=
  isOrthonormalCols_toMatrix U

/-- Entrywise squared Frobenius norm of a Stiefel frame matrix equals $p$. -/
theorem frobenius_norm_sq_toMatrix {ι : Type*} [Fintype ι] {p : ℕ}
    (U : TauCeti.stiefel (EuclideanSpace ℝ ι) p) :
    (∑ i : ι, ∑ j : Fin p, (toMatrix U i j) ^ 2) = p := by
  have hmem := Matrix.mem_unitColNormSet_iff.mp <|
    Matrix.stiefelMatrixSet_subset_unitColNormSet ι (Fin p) (toMatrix_mem_stiefelMatrixSet U)
  rw [Finset.sum_comm]
  simp only [hmem, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

/-- Squared Frobenius norm `‖toMatrix U‖ ^ 2` equals $p$. -/
@[simp]
theorem norm_sq_toMatrix {ι : Type*} [Fintype ι] {p : ℕ}
    (U : TauCeti.stiefel (EuclideanSpace ℝ ι) p) : ‖toMatrix U‖ ^ 2 = p := by
  simpa using Matrix.frobenius_norm_sq_of_mem_unitColNormSet
    (Matrix.stiefelMatrixSet_subset_unitColNormSet ι (Fin p) (toMatrix_mem_stiefelMatrixSet U))

/-- Frobenius norm `‖toMatrix U‖` equals $\sqrt{p}$. -/
theorem norm_toMatrix {ι : Type*} [Fintype ι] {p : ℕ}
    (U : TauCeti.stiefel (EuclideanSpace ℝ ι) p) : ‖toMatrix U‖ = √(p : ℝ) := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_toMatrix]

/-- Continuous linear equivalence identifying ambient $p$-tuples `(Fin p → EuclideanSpace ℝ ι)`
with real matrices `Matrix ι (Fin p) ℝ` carrying the Frobenius norm. -/
def ambientMatrixEquiv (ι : Type*) [Fintype ι] (p : ℕ) :
    (Fin p → EuclideanSpace ℝ ι) ≃L[ℝ] Matrix ι (Fin p) ℝ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun v ↦ Matrix.of fun i j ↦ (v j).ofLp i
      invFun := fun M j ↦ WithLp.toLp 2 fun i ↦ M i j
      map_add' := fun _ _ ↦ Matrix.ext fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ Matrix.ext fun _ _ ↦ rfl
      left_inv := fun _ ↦ funext fun _ ↦ (WithLp.ext_iff 2).mpr rfl
      right_inv := fun _ ↦ Matrix.ext fun _ _ ↦ rfl }

@[simp]
theorem ambientMatrixEquiv_apply {ι : Type*} [Fintype ι] {p : ℕ}
    (v : Fin p → EuclideanSpace ℝ ι) (i : ι) (j : Fin p) :
    ambientMatrixEquiv ι p v i j = (v j).ofLp i := by
  rfl

@[simp]
theorem ambientMatrixEquiv_symm_apply {ι : Type*} [Fintype ι] {p : ℕ}
    (M : Matrix ι (Fin p) ℝ) (j : Fin p) :
    (ambientMatrixEquiv ι p).symm M j = WithLp.toLp 2 fun i ↦ M i j := by
  rfl

theorem toMatrix_eq_ambientMatrixEquiv_coe {ι : Type*} [Fintype ι] {p : ℕ}
    (U : TauCeti.stiefel (EuclideanSpace ℝ ι) p) :
    toMatrix U = ambientMatrixEquiv ι p (U : Fin p → EuclideanSpace ℝ ι) := by
  rfl

/-- `Stiefel.toMatrix` is `C^r` for every smoothness order `r : ℕ∞ω` (including analytic `ω`). -/
theorem contMDiff_toMatrix {ι : Type*} [Fintype ι] {p : ℕ} {r : ℕ∞ω} :
    ContMDiff (modelCorners (EuclideanSpace ℝ ι) p) 𝓘(ℝ, Matrix ι (Fin p) ℝ) r
      (toMatrix (ι := ι) (p := p)) :=
  (ambientMatrixEquiv ι p).contDiff.contMDiff.comp
    (TauCeti.contMDiff_coe_stiefel (EuclideanSpace ℝ ι) p)

private lemma mvfderiv_toMatrix_eq {ι : Type*} [Fintype ι] {p : ℕ}
    (U : TauCeti.stiefel (EuclideanSpace ℝ ι) p) :
    mvfderiv (modelCorners (EuclideanSpace ℝ ι) p) toMatrix U =
      (ambientMatrixEquiv ι p).toContinuousLinearMap.comp
        (mvfderiv (modelCorners (EuclideanSpace ℝ ι) p)
          ((↑) : TauCeti.stiefel (EuclideanSpace ℝ ι) p → Fin p → EuclideanSpace ℝ ι) U) := by
  ext v : 1
  have hd : MDifferentiableAt (modelCorners (EuclideanSpace ℝ ι) p)
      𝓘(ℝ, Fin p → EuclideanSpace ℝ ι)
      ((↑) : TauCeti.stiefel (EuclideanSpace ℝ ι) p → Fin p → EuclideanSpace ℝ ι) U :=
    (TauCeti.contMDiff_coe_stiefel (EuclideanSpace ℝ ι) p (r := 1)).mdifferentiableAt one_ne_zero
  have hc := TauCeti.mvfderiv_comp_apply_of_differentiableAt
    (ambientMatrixEquiv ι p).differentiableAt hd v
  rw [show toMatrix (ι := ι) (p := p) =
      ⇑(ambientMatrixEquiv ι p) ∘ ((↑) : TauCeti.stiefel (EuclideanSpace ℝ ι) p → _) from rfl]
  rw [hc, (ambientMatrixEquiv ι p).fderiv]
  rfl

/-- The manifold differential of `Stiefel.toMatrix` is injective at every point (`toMatrix` is a
smooth immersion). -/
theorem injective_mfderiv_toMatrix {ι : Type*} [Fintype ι] {p : ℕ}
    (U : TauCeti.stiefel (EuclideanSpace ℝ ι) p) :
    Function.Injective
      (mfderiv (modelCorners (EuclideanSpace ℝ ι) p) 𝓘(ℝ, Matrix ι (Fin p) ℝ) toMatrix U) := by
  rw [← TauCeti.injective_mvfderiv_iff, mvfderiv_toMatrix_eq]
  exact (ambientMatrixEquiv ι p).injective.comp <|
    (TauCeti.injective_mvfderiv_iff).mpr (TauCeti.injective_mfderiv_coe_stiefel U)

/-- Ambient matrix representation
$\Delta = d(\mathrm{toMatrix})_U(v) \in \mathbb{R}^{\iota \times p}$
of a tangent vector $v \in T_U \mathrm{St}(\iota, p)$. -/
def tangentToMatrix {ι : Type*} [Fintype ι] {p : ℕ}
    (U : TauCeti.stiefel (EuclideanSpace ℝ ι) p)
    (v : TangentSpace (modelCorners (EuclideanSpace ℝ ι) p) U) : Matrix ι (Fin p) ℝ :=
  mvfderiv (modelCorners (EuclideanSpace ℝ ι) p) toMatrix U v

theorem tangentToMatrix_def {ι : Type*} [Fintype ι] {p : ℕ}
    (U : TauCeti.stiefel (EuclideanSpace ℝ ι) p)
    (v : TangentSpace (modelCorners (EuclideanSpace ℝ ι) p) U) :
    tangentToMatrix U v = mvfderiv (modelCorners (EuclideanSpace ℝ ι) p) toMatrix U v := by
  rfl

/-- Linear-map bundling of `Stiefel.tangentToMatrix U`. -/
def tangentToMatrixCLM {ι : Type*} [Fintype ι] {p : ℕ}
    (U : TauCeti.stiefel (EuclideanSpace ℝ ι) p) :
    TangentSpace (modelCorners (EuclideanSpace ℝ ι) p) U →L[ℝ] Matrix ι (Fin p) ℝ :=
  mvfderiv (modelCorners (EuclideanSpace ℝ ι) p) toMatrix U

@[simp]
theorem tangentToMatrixCLM_apply {ι : Type*} [Fintype ι] {p : ℕ}
    (U : TauCeti.stiefel (EuclideanSpace ℝ ι) p)
    (v : TangentSpace (modelCorners (EuclideanSpace ℝ ι) p) U) :
    tangentToMatrixCLM U v = tangentToMatrix U v := by
  rfl

@[simp]
theorem tangentToMatrix_zero {ι : Type*} [Fintype ι] {p : ℕ}
    (U : TauCeti.stiefel (EuclideanSpace ℝ ι) p) : tangentToMatrix U 0 = 0 :=
  map_zero (tangentToMatrixCLM U)

@[simp]
theorem tangentToMatrix_add {ι : Type*} [Fintype ι] {p : ℕ}
    (U : TauCeti.stiefel (EuclideanSpace ℝ ι) p)
    (v w : TangentSpace (modelCorners (EuclideanSpace ℝ ι) p) U) :
    tangentToMatrix U (v + w) = tangentToMatrix U v + tangentToMatrix U w :=
  map_add (tangentToMatrixCLM U) v w

@[simp]
theorem tangentToMatrix_smul {ι : Type*} [Fintype ι] {p : ℕ}
    (U : TauCeti.stiefel (EuclideanSpace ℝ ι) p) (c : ℝ)
    (v : TangentSpace (modelCorners (EuclideanSpace ℝ ι) p) U) :
    tangentToMatrix U (c • v) = c • tangentToMatrix U v :=
  map_smul (tangentToMatrixCLM U) c v

/-- `Stiefel.tangentToMatrix U` is injective on `TangentSpace (modelCorners ...) U`. -/
theorem tangentToMatrix_injective {ι : Type*} [Fintype ι] {p : ℕ}
    (U : TauCeti.stiefel (EuclideanSpace ℝ ι) p) :
    Function.Injective (tangentToMatrix U) :=
  (TauCeti.injective_mvfderiv_iff).mpr (injective_mfderiv_toMatrix U)

@[simp]
theorem tangentToMatrix_eq_zero_iff {ι : Type*} [Fintype ι] {p : ℕ}
    {U : TauCeti.stiefel (EuclideanSpace ℝ ι) p}
    {v : TangentSpace (modelCorners (EuclideanSpace ℝ ι) p) U} :
    tangentToMatrix U v = 0 ↔ v = 0 :=
  map_eq_zero_iff (tangentToMatrixCLM U) (tangentToMatrix_injective U)

private lemma gramSym2Deriv_ambientMatrixEquiv_symm_iff {ι : Type*} [Fintype ι] {p : ℕ}
    (U : TauCeti.stiefel (EuclideanSpace ℝ ι) p) (Δ : Matrix ι (Fin p) ℝ) :
    TauCeti.gramSym2Deriv (EuclideanSpace ℝ ι) p U.1 ((ambientMatrixEquiv ι p).symm Δ) = 0 ↔
      (toMatrix U)ᵀ * Δ + Δᵀ * toMatrix U = 0 := by
  rw [funext_iff, Sym2.forall]
  refine ⟨fun h ↦ Matrix.ext fun j₁ j₂ ↦ ?_, fun h j₁ j₂ ↦ ?_⟩
  · have hij := h j₁ j₂
    rw [TauCeti.gramSym2Deriv_apply_mk, Pi.zero_apply] at hij
    simpa [PiLp.inner_apply, RCLike.inner_apply, Matrix.mul_apply, mul_comm] using hij
  · have hij := congr_fun (congr_fun h j₁) j₂
    rw [TauCeti.gramSym2Deriv_apply_mk, Pi.zero_apply]
    simpa [PiLp.inner_apply, RCLike.inner_apply, Matrix.mul_apply, mul_comm] using hij

/-- Every tangent matrix $\Delta = d(\mathrm{toMatrix})_U(v)$ satisfies the first-order Stiefel
tangent equation $U^\top \Delta + \Delta^\top U = 0$. -/
theorem transpose_toMatrix_mul_tangentToMatrix_add {ι : Type*} [Fintype ι] {p : ℕ}
    (U : TauCeti.stiefel (EuclideanSpace ℝ ι) p)
    (v : TangentSpace (modelCorners (EuclideanSpace ℝ ι) p) U) :
    (toMatrix U)ᵀ * tangentToMatrix U v + (tangentToMatrix U v)ᵀ * toMatrix U = 0 := by
  rw [← gramSym2Deriv_ambientMatrixEquiv_symm_iff, tangentToMatrix_def, mvfderiv_toMatrix_eq,
    ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_apply_apply, mvfderiv_apply_eq_mfderiv_apply]
  exact TauCeti.gramSym2Deriv_mfderiv_coe_stiefel U v

/-- Characterization of the tangent space in matrix coordinates:
$\Delta \in \mathbb{R}^{\iota \times p}$ is in the range of `Stiefel.tangentToMatrix U` if and
only if $U^\top \Delta + \Delta^\top U = 0$. -/
theorem mem_range_tangentToMatrix_iff {ι : Type*} [Fintype ι] {p : ℕ}
    {U : TauCeti.stiefel (EuclideanSpace ℝ ι) p} {Δ : Matrix ι (Fin p) ℝ} :
    (∃ v, tangentToMatrix U v = Δ) ↔ (toMatrix U)ᵀ * Δ + Δᵀ * toMatrix U = 0 := by
  refine ⟨fun ⟨v, hv⟩ ↦ hv ▸ transpose_toMatrix_mul_tangentToMatrix_add U v, fun hΔ ↦ ?_⟩
  have hker : (ambientMatrixEquiv ι p).symm Δ ∈
      LinearMap.ker (TauCeti.gramSym2Deriv (EuclideanSpace ℝ ι) p U.1).toLinearMap :=
    (gramSym2Deriv_ambientMatrixEquiv_symm_iff U Δ).mpr hΔ
  rw [← TauCeti.range_mfderiv_coe_stiefel U] at hker
  rcases hker with ⟨v, hv⟩
  refine ⟨v, ?_⟩
  rw [tangentToMatrix_def, mvfderiv_toMatrix_eq, ContinuousLinearMap.comp_apply,
    mvfderiv_apply_eq_mfderiv_apply]
  change ambientMatrixEquiv ι p
    ((mfderiv (modelCorners (EuclideanSpace ℝ ι) p) 𝓘(ℝ, Fin p → EuclideanSpace ℝ ι)
      Subtype.val U).toLinearMap v) = Δ
  rw [hv, ContinuousLinearEquiv.apply_symm_apply]

/-- Smooth codomain restriction into `TauCeti.stiefel (EuclideanSpace ℝ ι) p` for matrix-valued
maps satisfying $g(x)^\top g(x) = I_p$. -/
theorem codRestrict_stiefel_of_matrix {E' H N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H] {I : ModelWithCorners ℝ E' H} [TopologicalSpace N] [ChartedSpace H N]
    {r : ℕ∞ω} {ι : Type*} [Fintype ι] {p : ℕ} {g : N → Matrix ι (Fin p) ℝ}
    (hg : ContMDiff I 𝓘(ℝ, Matrix ι (Fin p) ℝ) r g) (hgk : ∀ x, (g x)ᵀ * g x = 1) :
    ContMDiff I (modelCorners (EuclideanSpace ℝ ι) p) r (fun x ↦ ofMatrix (g x) (hgk x)) :=
  ContMDiff.codRestrict_stiefel ((ambientMatrixEquiv ι p).symm.contDiff.contMDiff.comp hg)
    fun x ↦ (ofMatrix (g x) (hgk x)).2

/-- For a `C^1` curve $\gamma : \mathbb{R} \to \mathbb{R}^{\iota \times p}$ with
$\gamma(t)^\top \gamma(t) = I_p$, the velocity of the lifted Stiefel curve `t ↦ ofMatrix (γ t) _`
reads in matrix coordinates as `deriv γ t`. -/
theorem tangentToMatrix_curveVelocity_ofMatrix {ι : Type*} [Fintype ι] {p : ℕ}
    {γ : ℝ → Matrix ι (Fin p) ℝ} (hγ : ContDiff ℝ 1 γ) (horth : ∀ t, (γ t)ᵀ * γ t = 1)
    (t : ℝ) :
    tangentToMatrix (ofMatrix (γ t) (horth t))
      (TauCeti.Manifold.curveVelocity (modelCorners (EuclideanSpace ℝ ι) p)
        (fun s ↦ ofMatrix (γ s) (horth s)) t) = deriv γ t := by
  set c : ℝ → TauCeti.stiefel (EuclideanSpace ℝ ι) p := fun s ↦ ofMatrix (γ s) (horth s)
  have hc : ContMDiff 𝓘(ℝ, ℝ) (modelCorners (EuclideanSpace ℝ ι) p) 1 c :=
    codRestrict_stiefel_of_matrix hγ.contMDiff horth
  have hcomp : HasDerivAt (toMatrix ∘ c)
      (tangentToMatrix (c t)
        (TauCeti.Manifold.curveVelocity (modelCorners (EuclideanSpace ℝ ι) p) c t)) t :=
    TauCeti.Manifold.hasDerivAt_comp_curve
      ((contMDiff_toMatrix (ι := ι) (p := p) (r := 1)).mdifferentiableAt one_ne_zero)
      (TauCeti.Manifold.hasMFDerivAt_curveVelocity (hc.mdifferentiable one_ne_zero t))
  have heq : toMatrix ∘ c = γ := funext fun s ↦ toMatrix_ofMatrix (γ s) (horth s)
  rw [heq] at hcomp
  exact hcomp.unique (hγ.differentiable one_ne_zero t).hasDerivAt

end MatrixModel

/-! ### 4. The $\beta$-Riemannian metric family on Stiefel manifolds -/

section BetaMetric

open scoped Matrix.Norms.Frobenius

private local instance instStiefelCLMNormedAddCommGroup {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] :
    NormedAddCommGroup (E →L[ℝ] F) :=
  ContinuousLinearMap.toNormedAddCommGroup

private local instance instStiefelCLMNormedSpace {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] :
    NormedSpace ℝ (E →L[ℝ] F) :=
  ContinuousLinearMap.toNormedSpace

private def frobTraceBilin (ι : Type*) [Fintype ι] (p : ℕ) :
    Matrix ι (Fin p) ℝ →L[ℝ] Matrix ι (Fin p) ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun Δ₁ ↦ LinearMap.toContinuousLinearMap
        { toFun := fun Δ₂ ↦ (Δ₁ᵀ * Δ₂).trace
          map_add' := fun _ _ ↦ by rw [Matrix.mul_add, Matrix.trace_add]
          map_smul' := fun _ _ ↦ by simp [Matrix.mul_smul] }
      map_add' := fun _ _ ↦ ContinuousLinearMap.ext fun _ ↦ by
        simp [Matrix.transpose_add, Matrix.add_mul, Matrix.trace_add]
      map_smul' := fun _ _ ↦ ContinuousLinearMap.ext fun _ ↦ by
        simp [Matrix.transpose_smul, Matrix.smul_mul] }

private def outerQuadBilin (ι : Type*) [Fintype ι] (p : ℕ) :
    Matrix ι (Fin p) ℝ →L[ℝ] Matrix ι (Fin p) ℝ →L[ℝ]
      Matrix ι (Fin p) ℝ →L[ℝ] Matrix ι (Fin p) ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M₁ ↦ LinearMap.toContinuousLinearMap
        { toFun := fun M₂ ↦ LinearMap.toContinuousLinearMap
            { toFun := fun Δ₁ ↦ LinearMap.toContinuousLinearMap
                { toFun := fun Δ₂ ↦ (Δ₁ᵀ * (M₁ * M₂ᵀ) * Δ₂).trace
                  map_add' := fun _ _ ↦ by rw [Matrix.mul_add, Matrix.trace_add]
                  map_smul' := fun _ _ ↦ by simp [Matrix.mul_smul] }
              map_add' := fun _ _ ↦ ContinuousLinearMap.ext fun _ ↦ by
                simp [Matrix.transpose_add, Matrix.add_mul, Matrix.trace_add]
              map_smul' := fun _ _ ↦ ContinuousLinearMap.ext fun _ ↦ by
                simp [Matrix.transpose_smul, Matrix.smul_mul] }
          map_add' := fun _ _ ↦ ContinuousLinearMap.ext fun _ ↦ ContinuousLinearMap.ext fun _ ↦ by
            simp [Matrix.transpose_add, Matrix.mul_add, Matrix.add_mul, Matrix.trace_add]
          map_smul' := fun _ _ ↦ ContinuousLinearMap.ext fun _ ↦ ContinuousLinearMap.ext fun _ ↦ by
            simp [Matrix.transpose_smul, Matrix.mul_smul, Matrix.smul_mul] }
      map_add' := fun _ _ ↦ ContinuousLinearMap.ext fun _ ↦
        ContinuousLinearMap.ext fun _ ↦ ContinuousLinearMap.ext fun _ ↦ by
          simp [Matrix.add_mul, Matrix.mul_add, Matrix.trace_add]
      map_smul' := fun _ _ ↦ ContinuousLinearMap.ext fun _ ↦
        ContinuousLinearMap.ext fun _ ↦ ContinuousLinearMap.ext fun _ ↦ by
          simp [Matrix.smul_mul, Matrix.mul_smul] }

@[simp]
private lemma frobTraceBilin_apply {ι : Type*} [Fintype ι] {p : ℕ}
    (Δ₁ Δ₂ : Matrix ι (Fin p) ℝ) :
    frobTraceBilin ι p Δ₁ Δ₂ = (Δ₁ᵀ * Δ₂).trace := rfl

@[simp]
private lemma outerQuadBilin_apply {ι : Type*} [Fintype ι] {p : ℕ}
    (M₁ M₂ Δ₁ Δ₂ : Matrix ι (Fin p) ℝ) :
    outerQuadBilin ι p M₁ M₂ Δ₁ Δ₂ = (Δ₁ᵀ * (M₁ * M₂ᵀ) * Δ₂).trace := rfl

/-- Ambient symmetric bilinear form
$B_\beta(M)(\Delta_1, \Delta_2) = \mathrm{tr}(\Delta_1^\top (I - (1 - \beta) M M^\top) \Delta_2)$
generating the Stiefel $\beta$-metric family. -/
def betaAmbientBilin (ι : Type*) [Fintype ι] (p : ℕ) (β : ℝ)
    (M : Matrix ι (Fin p) ℝ) : Matrix ι (Fin p) ℝ →L[ℝ] Matrix ι (Fin p) ℝ →L[ℝ] ℝ :=
  frobTraceBilin ι p - (1 - β) • outerQuadBilin ι p M M

@[simp, grind =]
theorem betaAmbientBilin_apply {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ} (β : ℝ)
    (M Δ₁ Δ₂ : Matrix ι (Fin p) ℝ) :
    betaAmbientBilin ι p β M Δ₁ Δ₂ =
      (Δ₁ᵀ * (1 - (1 - β) • (M * Mᵀ)) * Δ₂).trace := by
  simp only [betaAmbientBilin, sub_apply, smul_apply, frobTraceBilin_apply,
    outerQuadBilin_apply, smul_eq_mul]
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]

theorem betaAmbientBilin_def {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ} (β : ℝ)
    (M Δ₁ Δ₂ : Matrix ι (Fin p) ℝ) :
    betaAmbientBilin ι p β M Δ₁ Δ₂ =
      (Δ₁ᵀ * (1 - (1 - β) • (M * Mᵀ)) * Δ₂).trace :=
  betaAmbientBilin_apply β M Δ₁ Δ₂

/-- Fréchet derivative of `Stiefel.betaAmbientBilin` at $M \in \mathbb{R}^{\iota \times p}$,
sending $H$ to $(\Delta_1, \Delta_2) \mapsto -(1 - \beta)\,\mathrm{tr}(\Delta_1^\top (H M^\top +
M H^\top) \Delta_2)$. -/
def betaAmbientBilinDeriv (ι : Type*) [Fintype ι] (p : ℕ) (β : ℝ)
    (M : Matrix ι (Fin p) ℝ) :
    Matrix ι (Fin p) ℝ →L[ℝ] Matrix ι (Fin p) ℝ →L[ℝ] Matrix ι (Fin p) ℝ →L[ℝ] ℝ :=
  -((1 - β) • ((outerQuadBilin ι p).flip M + outerQuadBilin ι p M))

@[simp]
theorem betaAmbientBilinDeriv_apply {ι : Type*} [Fintype ι] {p : ℕ} (β : ℝ)
    (M H Δ₁ Δ₂ : Matrix ι (Fin p) ℝ) :
    betaAmbientBilinDeriv ι p β M H Δ₁ Δ₂ =
      -(1 - β) * (Δ₁ᵀ * (H * Mᵀ + M * Hᵀ) * Δ₂).trace := by
  change -((1 - β) * (outerQuadBilin ι p H M Δ₁ Δ₂ + outerQuadBilin ι p M H Δ₁ Δ₂)) = _
  simp only [outerQuadBilin_apply]
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.trace_add]
  ring

/-- `Stiefel.betaAmbientBilin` is `C^r` (including real-analytic `r = ω`) in the base matrix $M$. -/
theorem contDiff_betaAmbientBilin {ι : Type*} [Fintype ι] {p : ℕ} (β : ℝ)
    {r : WithTop ℕ∞} : ContDiff ℝ r (betaAmbientBilin ι p β) :=
  contDiff_const.sub ((outerQuadBilin ι p).contDiff_apply_self.const_smul (1 - β))

/-- Exact Fréchet derivative of `Stiefel.betaAmbientBilin` at $M$. -/
theorem hasFDerivAt_betaAmbientBilin {ι : Type*} [Fintype ι] {p : ℕ} (β : ℝ)
    (M : Matrix ι (Fin p) ℝ) :
    HasFDerivAt (betaAmbientBilin ι p β) (betaAmbientBilinDeriv ι p β M) M :=
  (((outerQuadBilin ι p).hasFDerivAt_apply_self M).const_smul (1 - β)).const_sub
    (frobTraceBilin ι p)

/-- Symmetry of `Stiefel.betaAmbientBilin`. -/
theorem betaAmbientBilin_symm {ι : Type*} [Fintype ι] {p : ℕ} (β : ℝ)
    (M Δ₁ Δ₂ : Matrix ι (Fin p) ℝ) :
    betaAmbientBilin ι p β M Δ₁ Δ₂ = betaAmbientBilin ι p β M Δ₂ Δ₁ := by
  classical
  rw [betaAmbientBilin_apply, ← Matrix.trace_transpose, betaAmbientBilin_apply]
  congr 1
  simp [Matrix.transpose_mul, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.mul_assoc]

/-- Symmetry of `Stiefel.betaAmbientBilinDeriv` in its last two arguments. -/
theorem betaAmbientBilinDeriv_symm {ι : Type*} [Fintype ι] {p : ℕ} (β : ℝ)
    (M H Δ₁ Δ₂ : Matrix ι (Fin p) ℝ) :
    betaAmbientBilinDeriv ι p β M H Δ₁ Δ₂ = betaAmbientBilinDeriv ι p β M H Δ₂ Δ₁ := by
  rw [betaAmbientBilinDeriv_apply, betaAmbientBilinDeriv_apply]
  congr 1
  rw [← Matrix.trace_transpose]
  congr 1
  simp [Matrix.transpose_mul, Matrix.transpose_add, add_comm, Matrix.mul_assoc]

/-- At $\beta = 1$, `Stiefel.betaAmbientBilin` reduces to the Frobenius inner product. -/
theorem betaAmbientBilin_one {ι : Type*} [Fintype ι] {p : ℕ}
    (M Δ₁ Δ₂ : Matrix ι (Fin p) ℝ) :
    betaAmbientBilin ι p 1 M Δ₁ Δ₂ = ⟪Δ₁, Δ₂⟫_ℝ := by
  simp only [betaAmbientBilin, frobTraceBilin_apply, sub_self, zero_smul,
    sub_zero, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial]

private lemma frob_norm_sq_eq_trace_transpose_mul {m n : Type*} [Fintype m] [Fintype n]
    (X : Matrix m n ℝ) : ‖X‖ ^ 2 = (Xᵀ * X).trace := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial]

/-- Orthogonal vertical-horizontal splitting of the $\beta$-quadratic form at any Stiefel matrix
$U$ ($U^\top U = I_p$):
$B_\beta(U)(\Delta, \Delta) = \beta \|U^\top \Delta\|_F^2 + \|(I - U U^\top) \Delta\|_F^2$. -/
theorem betaAmbientBilin_self_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ} (β : ℝ)
    {U : Matrix ι (Fin p) ℝ} (hU : Uᵀ * U = 1) (Δ : Matrix ι (Fin p) ℝ) :
    betaAmbientBilin ι p β U Δ Δ = β * ‖Uᵀ * Δ‖ ^ 2 + ‖(1 - U * Uᵀ) * Δ‖ ^ 2 := by
  rw [betaAmbientBilin_apply, frob_norm_sq_eq_trace_transpose_mul,
    frob_norm_sq_eq_trace_transpose_mul]
  have hproj : ((1 - U * Uᵀ) * Δ)ᵀ * ((1 - U * Uᵀ) * Δ) = Δᵀ * (1 - U * Uᵀ) * Δ := by
    have hP : (U * Uᵀ) * (U * Uᵀ) = U * Uᵀ := by
      calc (U * Uᵀ) * (U * Uᵀ) = U * (Uᵀ * U) * Uᵀ := by simp only [Matrix.mul_assoc]
        _ = U * Uᵀ := by rw [hU, Matrix.mul_one]
    calc ((1 - U * Uᵀ) * Δ)ᵀ * ((1 - U * Uᵀ) * Δ)
        = Δᵀ * ((1 - U * Uᵀ)ᵀ * (1 - U * Uᵀ)) * Δ := by
            simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = Δᵀ * (1 - U * Uᵀ) * Δ := by
            congr 2
            simp only [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul,
              Matrix.transpose_transpose, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub,
              Matrix.mul_one, hP]
            abel
  have hvert : (Uᵀ * Δ)ᵀ * (Uᵀ * Δ) = Δᵀ * (U * Uᵀ) * Δ := by
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  rw [hproj, hvert, ← smul_eq_mul, ← Matrix.trace_smul, ← Matrix.trace_add]
  congr 1
  simp only [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Pythagorean Frobenius norm identity $\|U^\top \Delta\|_F^2 + \|(I - U U^\top)\Delta\|_F^2 =
\|\Delta\|_F^2$ when $U^\top U = I_p$. -/
theorem norm_sq_eq_vertical_add_horizontal {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ}
    {U : Matrix ι (Fin p) ℝ} (hU : Uᵀ * U = 1) (Δ : Matrix ι (Fin p) ℝ) :
    ‖Uᵀ * Δ‖ ^ 2 + ‖(1 - U * Uᵀ) * Δ‖ ^ 2 = ‖Δ‖ ^ 2 := by
  have h1 := betaAmbientBilin_self_eq 1 hU Δ
  rw [betaAmbientBilin_one, real_inner_self_eq_norm_sq, one_mul] at h1
  exact h1.symm

/-- Along any orthogonal factorization $(I - U U^\top) \Delta = Q B$ with $Q^\top Q = I_\kappa$,
$B_\beta(U)(\Delta, \Delta) = \beta \|U^\top \Delta\|_F^2 + \|B\|_F^2$. -/
theorem betaAmbientBilin_self_eq_of_orth_decomp {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {p : ℕ} (β : ℝ) {U : Matrix ι (Fin p) ℝ} (hU : Uᵀ * U = 1)
    {Δ : Matrix ι (Fin p) ℝ} {Q : Matrix ι κ ℝ} {B : Matrix κ (Fin p) ℝ}
    (hQ : Qᵀ * Q = 1) (hQB : (1 - U * Uᵀ) * Δ = Q * B) :
    betaAmbientBilin ι p β U Δ Δ = β * ‖Uᵀ * Δ‖ ^ 2 + ‖B‖ ^ 2 := by
  rw [betaAmbientBilin_self_eq β hU Δ, hQB, frob_norm_sq_eq_trace_transpose_mul (Q * B),
    frob_norm_sq_eq_trace_transpose_mul B]
  congr 2
  calc (Q * B)ᵀ * (Q * B) = Bᵀ * (Qᵀ * Q) * B := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = Bᵀ * B := by rw [hQ, Matrix.mul_one]

/-- Sharp two-sided comparison between the $\beta$-quadratic form and the ambient Frobenius norm:
$\min(1, \beta)\,\|\Delta\|_F^2 \le B_\beta(U)(\Delta, \Delta) \le
\max(1, \beta)\,\|\Delta\|_F^2$. -/
theorem betaAmbientBilin_self_bounds {ι : Type*} [Fintype ι] {p : ℕ} (β : ℝ)
    {U : Matrix ι (Fin p) ℝ} (hU : Uᵀ * U = 1) (Δ : Matrix ι (Fin p) ℝ) :
    min 1 β * ‖Δ‖ ^ 2 ≤ betaAmbientBilin ι p β U Δ Δ ∧
      betaAmbientBilin ι p β U Δ Δ ≤ max 1 β * ‖Δ‖ ^ 2 := by
  classical
  rw [betaAmbientBilin_self_eq β hU Δ, ← norm_sq_eq_vertical_add_horizontal hU Δ]
  have ha : 0 ≤ ‖Uᵀ * Δ‖ ^ 2 := sq_nonneg _
  have hb : 0 ≤ ‖(1 - U * Uᵀ) * Δ‖ ^ 2 := sq_nonneg _
  refine ⟨?_, ?_⟩
  · nlinarith [min_le_left 1 β, min_le_right 1 β]
  · nlinarith [le_max_left 1 β, le_max_right 1 β]

/-- Strict positivity of `Stiefel.betaAmbientBilin` at any Stiefel matrix when $\beta > 0$. -/
theorem betaAmbientBilin_self_pos {ι : Type*} [Fintype ι] {p : ℕ} {β : ℝ}
    (hβ : 0 < β) {U : Matrix ι (Fin p) ℝ} (hU : Uᵀ * U = 1) {Δ : Matrix ι (Fin p) ℝ}
    (hΔ : Δ ≠ 0) : 0 < betaAmbientBilin ι p β U Δ Δ := by
  have hmin : 0 < min 1 β := lt_min zero_lt_one hβ
  have hnorm : 0 < ‖Δ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hΔ)
  exact (mul_pos hmin hnorm).trans_le (betaAmbientBilin_self_bounds β hU Δ).1

private local instance instStiefelIsNormableSpaceTangentSpace {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (y : F) :
    IsNormableSpace ℝ (TangentSpace 𝓘(ℝ, F) y) :=
  instIsNormableSpaceTangentSpace 𝓘(ℝ, F) y

private def ambientTangentBilin {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (b : F → F →L[ℝ] F →L[ℝ] ℝ) (y : F) :
    TangentSpace 𝓘(ℝ, F) y →L[ℝ] TangentSpace 𝓘(ℝ, F) y →L[ℝ] ℝ :=
  (b y).bilinearComp (NormedSpace.fromTangentSpace y).toContinuousLinearMap
    (NormedSpace.fromTangentSpace y).toContinuousLinearMap

private lemma contMDiffAt_ambient_bilinear_section {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {n : ℕ∞ω} {b : F → F →L[ℝ] F →L[ℝ] ℝ} (hb : ContDiff ℝ n b) (y₀ : F) :
    ContMDiffAt 𝓘(ℝ, F) (𝓘(ℝ, F).prod 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ)) n
      (fun y : F ↦ TotalSpace.mk' (F →L[ℝ] F →L[ℝ] ℝ)
        (E := fun y : F ↦ TangentSpace 𝓘(ℝ, F) y →L[ℝ] TangentSpace 𝓘(ℝ, F) y →L[ℝ] ℝ)
        y (ambientTangentBilin b y)) y₀ := by
  rw [contMDiffAt_totalSpace_iff]
  refine ⟨contMDiffAt_id, ?_⟩
  have htriv : (fun y : F ↦ (trivializationAt (F →L[ℝ] F →L[ℝ] ℝ)
      (fun z : F ↦ TangentSpace 𝓘(ℝ, F) z →L[ℝ] TangentSpace 𝓘(ℝ, F) z →L[ℝ] ℝ) y₀
      ⟨y, ambientTangentBilin b y⟩).2) = b := by
    ext y v w
    rw [Bundle.trivializationAt_bilinearForm_apply (I := 𝓘(ℝ, F))
      (show y ∈ (chartAt F y₀).source by simp)]
    simp [ambientTangentBilin]
    rfl
  rw [htriv]
  exact hb.contMDiff.contMDiffAt

/-- Smooth bilinear section on `TauCeti.stiefel (EuclideanSpace ℝ ι) p` obtained by pulling back
`Stiefel.betaAmbientBilin` along `Stiefel.toMatrix`. -/
def betaBilinearSection (ι : Type*) [Fintype ι] (p : ℕ) (β : ℝ) :
    TauCeti.Manifold.BilinearSection (modelCorners (EuclideanSpace ℝ ι) p)
      (modelSpace (EuclideanSpace ℝ ι) p)
      (fun U : TauCeti.stiefel (EuclideanSpace ℝ ι) p ↦
        TangentSpace (modelCorners (EuclideanSpace ℝ ι) p) U) ℝ (∞ : ℕ∞ω) where
  toFun U :=
    (ContinuousLinearMap.precomp ℝ
      (mfderiv (modelCorners (EuclideanSpace ℝ ι) p) 𝓘(ℝ, Matrix ι (Fin p) ℝ) toMatrix U)).comp
      ((ambientTangentBilin (betaAmbientBilin ι p β) (toMatrix U)).comp
        (mfderiv (modelCorners (EuclideanSpace ℝ ι) p) 𝓘(ℝ, Matrix ι (Fin p) ℝ) toMatrix U))
  contMDiff_toFun U₀ :=
    Bundle.contMDiffAt_bilinearForm_pullback
      (contMDiffAt_ambient_bilinear_section
        (contDiff_betaAmbientBilin β (r := (∞ : WithTop ℕ∞))) (toMatrix U₀))
      (contMDiff_toMatrix (ι := ι) (p := p) (r := (∞ : ℕ∞ω) + 1) U₀)

@[simp]
theorem betaBilinearSection_apply {ι : Type*} [Fintype ι] {p : ℕ} (β : ℝ)
    (U : TauCeti.stiefel (EuclideanSpace ℝ ι) p)
    (v w : TangentSpace (modelCorners (EuclideanSpace ℝ ι) p) U) :
    betaBilinearSection ι p β U v w =
      betaAmbientBilin ι p β (toMatrix U) (tangentToMatrix U v) (tangentToMatrix U w) := by
  rfl

/-- Smooth one-parameter $\beta$-Riemannian metric (`ContMDiffRiemannianMetric ... ∞`) on the
Euclidean Stiefel manifold `TauCeti.stiefel (EuclideanSpace ℝ ι) p` for $\beta > 0$. -/
def betaMetric (ι : Type*) [Fintype ι] (p : ℕ) (β : ℝ) (hβ : 0 < β) :
    ContMDiffRiemannianMetric (modelCorners (EuclideanSpace ℝ ι) p) ∞
      (modelSpace (EuclideanSpace ℝ ι) p)
      (fun U : TauCeti.stiefel (EuclideanSpace ℝ ι) p ↦
        TangentSpace (modelCorners (EuclideanSpace ℝ ι) p) U) :=
  Bundle.ContMDiffRiemannianMetric.ofPositiveDefiniteSection (betaBilinearSection ι p β) <| by
    rw [TauCeti.Manifold.mem_positiveDefiniteBilinearSections]
    refine ⟨?_, fun U v hv ↦ ?_⟩
    · rw [TauCeti.Manifold.mem_symmetricBilinearSections]
      intro U v w
      rw [betaBilinearSection_apply, betaBilinearSection_apply, betaAmbientBilin_symm]
    · rw [betaBilinearSection_apply]
      exact betaAmbientBilin_self_pos hβ (transpose_toMatrix_mul_self U)
        (tangentToMatrix_eq_zero_iff.not.mpr hv)

@[simp]
theorem betaMetric_inner {ι : Type*} [Fintype ι] {p : ℕ} {β : ℝ} (hβ : 0 < β)
    (U : TauCeti.stiefel (EuclideanSpace ℝ ι) p)
    (v w : TangentSpace (modelCorners (EuclideanSpace ℝ ι) p) U) :
    (betaMetric ι p β hβ).inner U v w =
      betaAmbientBilin ι p β (toMatrix U) (tangentToMatrix U v) (tangentToMatrix U w) := by
  rw [betaMetric, Bundle.ContMDiffRiemannianMetric.ofPositiveDefiniteSection_inner,
    betaBilinearSection_apply]

/-- The Stiefel manifold equipped with the chosen $\beta$-Riemannian metric via
`TauCeti.WithMetric`. -/
abbrev WithBetaMetric (ι : Type*) [Fintype ι] (p : ℕ) (β : ℝ) (hβ : 0 < β) :
    Type _ :=
  TauCeti.WithMetric (betaMetric ι p β hβ)

/-- Wrap a Stiefel frame $U$ as a point of `Stiefel.WithBetaMetric ι p β hβ`. -/
def toWithBeta {ι : Type*} [Fintype ι] {p : ℕ} {β : ℝ} (hβ : 0 < β)
    (U : TauCeti.stiefel (EuclideanSpace ℝ ι) p) : WithBetaMetric ι p β hβ :=
  TauCeti.WithMetric.toWithMetric (betaMetric ι p β hβ) U

/-- Underlying Stiefel frame of a point in `Stiefel.WithBetaMetric ι p β hβ`. -/
def ofWithBeta {ι : Type*} [Fintype ι] {p : ℕ} {β : ℝ} {hβ : 0 < β}
    (x : WithBetaMetric ι p β hβ) : TauCeti.stiefel (EuclideanSpace ℝ ι) p :=
  x.ofWithMetric

theorem toWithBeta_def {ι : Type*} [Fintype ι] {p : ℕ} {β : ℝ} (hβ : 0 < β)
    (U : TauCeti.stiefel (EuclideanSpace ℝ ι) p) :
    toWithBeta hβ U = TauCeti.WithMetric.toWithMetric (betaMetric ι p β hβ) U := by
  rfl

theorem ofWithBeta_def {ι : Type*} [Fintype ι] {p : ℕ} {β : ℝ} {hβ : 0 < β}
    (x : WithBetaMetric ι p β hβ) : ofWithBeta x = x.ofWithMetric := by
  rfl

@[simp]
theorem ofWithBeta_toWithBeta {ι : Type*} [Fintype ι] {p : ℕ} {β : ℝ}
    (hβ : 0 < β) (U : TauCeti.stiefel (EuclideanSpace ℝ ι) p) :
    ofWithBeta (toWithBeta hβ U) = U := by
  rfl

@[simp]
theorem ofWithMetric_toWithBeta {ι : Type*} [Fintype ι] {p : ℕ} {β : ℝ}
    (hβ : 0 < β) (U : TauCeti.stiefel (EuclideanSpace ℝ ι) p) :
    (toWithBeta hβ U).ofWithMetric = U := by
  rfl

@[simp]
theorem toWithBeta_ofWithBeta {ι : Type*} [Fintype ι] {p : ℕ} {β : ℝ}
    {hβ : 0 < β} (x : WithBetaMetric ι p β hβ) : toWithBeta hβ (ofWithBeta x) = x := by
  rfl

@[simp]
theorem toWithBeta_ofWithMetric {ι : Type*} [Fintype ι] {p : ℕ} {β : ℝ}
    {hβ : 0 < β} (x : WithBetaMetric ι p β hβ) : toWithBeta hβ x.ofWithMetric = x := by
  rfl

@[simp]
theorem toWithBeta_inj {ι : Type*} [Fintype ι] {p : ℕ} {β : ℝ} {hβ : 0 < β}
    {U V : TauCeti.stiefel (EuclideanSpace ℝ ι) p} :
    toWithBeta hβ U = toWithBeta hβ V ↔ U = V :=
  TauCeti.WithMetric.toWithMetric_inj (betaMetric ι p β hβ)

@[simp]
theorem ofWithBeta_inj {ι : Type*} [Fintype ι] {p : ℕ} {β : ℝ} {hβ : 0 < β}
    {x y : WithBetaMetric ι p β hβ} : ofWithBeta x = ofWithBeta y ↔ x = y :=
  TauCeti.WithMetric.ofWithMetric_inj

instance instT3SpaceWithBetaMetric (ι : Type*) [Fintype ι] (p : ℕ) (β : ℝ)
    (hβ : 0 < β) : T3Space (WithBetaMetric ι p β hβ) :=
  (TauCeti.WithMetric.homeomorph (betaMetric ι p β hβ)).isEmbedding.t3Space

/-- When $p < |\iota|$, `Stiefel.WithBetaMetric ι p β hβ` is path-connected. -/
theorem pathConnectedSpace_withBetaMetric {ι : Type*} [Fintype ι] {p : ℕ}
    (hp : p < Fintype.card ι) (β : ℝ) (hβ : 0 < β) :
    PathConnectedSpace (WithBetaMetric ι p β hβ) := by
  let _ : PathConnectedSpace (TauCeti.stiefel (EuclideanSpace ℝ ι) p) :=
    pathConnectedSpace_of_lt (by simpa [finrank_euclideanSpace] using hp)
  exact (TauCeti.WithMetric.homeomorph (betaMetric ι p β hβ)).symm.surjective.pathConnectedSpace
    (TauCeti.WithMetric.homeomorph (betaMetric ι p β hβ)).symm.continuous

/-- When $p < |\iota|$, `Stiefel.WithBetaMetric ι p β hβ` is preconnected. -/
theorem preconnectedSpace_withBetaMetric {ι : Type*} [Fintype ι] {p : ℕ}
    (hp : p < Fintype.card ι) (β : ℝ) (hβ : 0 < β) :
    PreconnectedSpace (WithBetaMetric ι p β hβ) := by
  let _ := pathConnectedSpace_withBetaMetric hp β hβ
  infer_instance

/-- Ambient tangent matrix associated to a tangent vector $v$ at `x : WithBetaMetric ι p β hβ`. -/
def withBetaTangentToMatrix {ι : Type*} [Fintype ι] {p : ℕ} {β : ℝ} {hβ : 0 < β}
    (x : WithBetaMetric ι p β hβ)
    (v : TangentSpace (modelCorners (EuclideanSpace ℝ ι) p) x) : Matrix ι (Fin p) ℝ :=
  tangentToMatrix x.ofWithMetric
    (mfderiv (modelCorners (EuclideanSpace ℝ ι) p) (modelCorners (EuclideanSpace ℝ ι) p)
      TauCeti.WithMetric.ofWithMetric x v)

theorem withBetaTangentToMatrix_def {ι : Type*} [Fintype ι] {p : ℕ} {β : ℝ}
    {hβ : 0 < β} (x : WithBetaMetric ι p β hβ)
    (v : TangentSpace (modelCorners (EuclideanSpace ℝ ι) p) x) :
    withBetaTangentToMatrix x v =
      tangentToMatrix x.ofWithMetric
        (mfderiv (modelCorners (EuclideanSpace ℝ ι) p) (modelCorners (EuclideanSpace ℝ ι) p)
          TauCeti.WithMetric.ofWithMetric x v) := by
  rfl

theorem withBetaTangentToMatrix_eq_mvfderiv {ι : Type*} [Fintype ι] {p : ℕ}
    {β : ℝ} {hβ : 0 < β} (x : WithBetaMetric ι p β hβ)
    (v : TangentSpace (modelCorners (EuclideanSpace ℝ ι) p) x) :
    withBetaTangentToMatrix x v =
      mvfderiv (modelCorners (EuclideanSpace ℝ ι) p)
        (toMatrix ∘ TauCeti.WithMetric.ofWithMetric) x v := by
  rw [withBetaTangentToMatrix_def, tangentToMatrix_def,
    TauCeti.WithMetric.mvfderiv_comp_ofWithMetric_apply]

/-- `Stiefel.withBetaTangentToMatrix x` is injective on tangent vectors at `x`. -/
theorem withBetaTangentToMatrix_injective {ι : Type*} [Fintype ι] {p : ℕ}
    {β : ℝ} {hβ : 0 < β} (x : WithBetaMetric ι p β hβ) :
    Function.Injective (withBetaTangentToMatrix x) :=
  (tangentToMatrix_injective x.ofWithMetric).comp <| by
    rw [TauCeti.WithMetric.mfderiv_ofWithMetric]
    exact Function.injective_id

/-- Characterization of the image of `Stiefel.withBetaTangentToMatrix x`. -/
theorem mem_range_withBetaTangentToMatrix_iff {ι : Type*} [Fintype ι] {p : ℕ}
    {β : ℝ} {hβ : 0 < β} {x : WithBetaMetric ι p β hβ} {Δ : Matrix ι (Fin p) ℝ} :
    (∃ v, withBetaTangentToMatrix x v = Δ) ↔
      (toMatrix x.ofWithMetric)ᵀ * Δ + Δᵀ * toMatrix x.ofWithMetric = 0 := by
  rw [← mem_range_tangentToMatrix_iff]
  refine ⟨fun ⟨v, hv⟩ ↦ ⟨_, hv⟩, fun ⟨u, hu⟩ ↦ ?_⟩
  refine ⟨mfderiv (modelCorners (EuclideanSpace ℝ ι) p) (modelCorners (EuclideanSpace ℝ ι) p)
      (TauCeti.WithMetric.toWithMetric (betaMetric ι p β hβ)) x.ofWithMetric u, ?_⟩
  rw [withBetaTangentToMatrix_def, TauCeti.WithMetric.mfderiv_ofWithMetric_apply,
    TauCeti.WithMetric.mfderiv_toWithMetric_apply, hu]

/-- Inner product on `Stiefel.WithBetaMetric ι p β hβ` read in ambient matrix coordinates. -/
theorem inner_withBetaMetric {ι : Type*} [Fintype ι] {p : ℕ} {β : ℝ}
    {hβ : 0 < β} (x : WithBetaMetric ι p β hβ)
    (v w : TangentSpace (modelCorners (EuclideanSpace ℝ ι) p) x) :
    inner ℝ v w =
      betaAmbientBilin ι p β (toMatrix x.ofWithMetric)
        (withBetaTangentToMatrix x v) (withBetaTangentToMatrix x w) := by
  rw [TauCeti.WithMetric.inner_def, betaMetric_inner, withBetaTangentToMatrix_def,
    withBetaTangentToMatrix_def]

/-- Squared norm on `Stiefel.WithBetaMetric ι p β hβ` decomposed into vertical and horizontal
Frobenius components. -/
theorem norm_sq_withBetaMetric {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ} {β : ℝ}
    {hβ : 0 < β} (x : WithBetaMetric ι p β hβ)
    (v : TangentSpace (modelCorners (EuclideanSpace ℝ ι) p) x) :
    ‖v‖ ^ 2 =
      β * ‖(toMatrix x.ofWithMetric)ᵀ * withBetaTangentToMatrix x v‖ ^ 2 +
        ‖(1 - toMatrix x.ofWithMetric * (toMatrix x.ofWithMetric)ᵀ) *
          withBetaTangentToMatrix x v‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_withBetaMetric,
    betaAmbientBilin_self_eq β (transpose_toMatrix_mul_self x.ofWithMetric)]

/-- At $\beta = 1$, the Riemannian tangent norm on `Stiefel.WithBetaMetric ι p 1 zero_lt_one`
equals the ambient Frobenius norm of `withBetaTangentToMatrix x v`. -/
@[simp]
theorem norm_withBetaMetric_one {ι : Type*} [Fintype ι] {p : ℕ}
    (x : WithBetaMetric ι p 1 zero_lt_one)
    (v : TangentSpace (modelCorners (EuclideanSpace ℝ ι) p) x) :
    ‖v‖ = ‖withBetaTangentToMatrix x v‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [← real_inner_self_eq_norm_sq, inner_withBetaMetric, betaAmbientBilin_one,
    real_inner_self_eq_norm_sq]

end BetaMetric

/-! ### 5. $\beta$-Riemannian path length, extended distance, and real distance -/

section BetaDistance

open scoped Matrix.Norms.Frobenius

/-- Extended Riemannian arc length of a curve $\gamma : \mathbb{R} \to \mathrm{St}(\iota, p)$
on $[a, b]$ under the $\beta$-metric. -/
def betaPathELength (ι : Type*) [Fintype ι] (p : ℕ) (β : ℝ) (hβ : 0 < β)
    (γ : ℝ → TauCeti.stiefel (EuclideanSpace ℝ ι) p) (a b : ℝ) : ℝ≥0∞ :=
  Manifold.pathELength (modelCorners (EuclideanSpace ℝ ι) p) (fun t ↦ toWithBeta hβ (γ t)) a b

theorem betaPathELength_def (ι : Type*) [Fintype ι] (p : ℕ) (β : ℝ) (hβ : 0 < β)
    (γ : ℝ → TauCeti.stiefel (EuclideanSpace ℝ ι) p) (a b : ℝ) :
    betaPathELength ι p β hβ γ a b =
      Manifold.pathELength (modelCorners (EuclideanSpace ℝ ι) p)
        (fun t ↦ toWithBeta hβ (γ t)) a b := by
  rfl

/-- Extended Riemannian geodesic distance $d_\beta^{\mathrm{ext}}(U, \tilde{U}) \in [0, \infty]$
on $\mathrm{St}(\iota, p)$. -/
def betaEDist (ι : Type*) [Fintype ι] (p : ℕ) (β : ℝ) (hβ : 0 < β)
    (U Ũ : TauCeti.stiefel (EuclideanSpace ℝ ι) p) : ℝ≥0∞ :=
  Manifold.riemannianEDist (modelCorners (EuclideanSpace ℝ ι) p) (toWithBeta hβ U) (toWithBeta hβ Ũ)

theorem betaEDist_def (ι : Type*) [Fintype ι] (p : ℕ) (β : ℝ) (hβ : 0 < β)
    (U Ũ : TauCeti.stiefel (EuclideanSpace ℝ ι) p) :
    betaEDist ι p β hβ U Ũ =
      Manifold.riemannianEDist (modelCorners (EuclideanSpace ℝ ι) p)
        (toWithBeta hβ U) (toWithBeta hβ Ũ) := by
  rfl

/-- Real-valued $\beta$-Riemannian geodesic distance $d_\beta(U, \tilde{U}) \in \mathbb{R}$ on
$\mathrm{St}(\iota, p)$ (`(betaEDist ...).toReal`). -/
def betaDist (ι : Type*) [Fintype ι] (p : ℕ) (β : ℝ) (hβ : 0 < β)
    (U Ũ : TauCeti.stiefel (EuclideanSpace ℝ ι) p) : ℝ :=
  (betaEDist ι p β hβ U Ũ).toReal

theorem betaDist_def (ι : Type*) [Fintype ι] (p : ℕ) (β : ℝ) (hβ : 0 < β)
    (U Ũ : TauCeti.stiefel (EuclideanSpace ℝ ι) p) :
    betaDist ι p β hβ U Ũ = (betaEDist ι p β hβ U Ũ).toReal := by
  rfl

/-- Ambient interval-integral arc-length functional
$\int_0^1 \sqrt{B_\beta(\gamma(t))(\gamma'(t), \gamma'(t))}\,dt$ for matrix curves on $[0, 1]$. -/
def betaCurveLength (ι : Type*) [Fintype ι] (p : ℕ) (β : ℝ)
    (γ : ℝ → Matrix ι (Fin p) ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, √(betaAmbientBilin ι p β (γ t) (deriv γ t) (deriv γ t))

theorem betaCurveLength_def (ι : Type*) [Fintype ι] (p : ℕ) (β : ℝ)
    (γ : ℝ → Matrix ι (Fin p) ℝ) :
    betaCurveLength ι p β γ =
      ∫ t in (0 : ℝ)..1, √(betaAmbientBilin ι p β (γ t) (deriv γ t) (deriv γ t)) := by
  rfl

@[simp]
theorem betaEDist_self {ι : Type*} [Fintype ι] {p : ℕ} {β : ℝ} (hβ : 0 < β)
    (U : TauCeti.stiefel (EuclideanSpace ℝ ι) p) : betaEDist ι p β hβ U U = 0 := by
  rw [betaEDist_def]
  exact Manifold.riemannianEDist_self

theorem betaEDist_comm {ι : Type*} [Fintype ι] {p : ℕ} {β : ℝ} (hβ : 0 < β)
    (U Ũ : TauCeti.stiefel (EuclideanSpace ℝ ι) p) :
    betaEDist ι p β hβ U Ũ = betaEDist ι p β hβ Ũ U := by
  rw [betaEDist_def, betaEDist_def]
  exact Manifold.riemannianEDist_comm

theorem betaEDist_triangle {ι : Type*} [Fintype ι] {p : ℕ} {β : ℝ} (hβ : 0 < β)
    (U V W : TauCeti.stiefel (EuclideanSpace ℝ ι) p) :
    betaEDist ι p β hβ U W ≤ betaEDist ι p β hβ U V + betaEDist ι p β hβ V W := by
  rw [betaEDist_def, betaEDist_def, betaEDist_def]
  exact Manifold.riemannianEDist_triangle

@[simp]
theorem betaDist_self {ι : Type*} [Fintype ι] {p : ℕ} {β : ℝ} (hβ : 0 < β)
    (U : TauCeti.stiefel (EuclideanSpace ℝ ι) p) : betaDist ι p β hβ U U = 0 := by
  simp [betaDist_def]

theorem betaDist_comm {ι : Type*} [Fintype ι] {p : ℕ} {β : ℝ} (hβ : 0 < β)
    (U Ũ : TauCeti.stiefel (EuclideanSpace ℝ ι) p) :
    betaDist ι p β hβ U Ũ = betaDist ι p β hβ Ũ U := by
  rw [betaDist_def, betaEDist_comm, ← betaDist_def]

theorem betaDist_nonneg {ι : Type*} [Fintype ι] {p : ℕ} {β : ℝ} (hβ : 0 < β)
    (U Ũ : TauCeti.stiefel (EuclideanSpace ℝ ι) p) : 0 ≤ betaDist ι p β hβ U Ũ :=
  ENNReal.toReal_nonneg

/-- Two Stiefel frames joined by a continuous path lie at finite $\beta$-extended distance. -/
theorem betaEDist_lt_top_of_joined {ι : Type*} [Fintype ι] {p : ℕ} {β : ℝ}
    (hβ : 0 < β) {U Ũ : TauCeti.stiefel (EuclideanSpace ℝ ι) p} (hJ : Joined U Ũ) :
    betaEDist ι p β hβ U Ũ < ⊤ := by
  rw [betaEDist_def, TauCeti.Manifold.riemannianEDist_lt_top_iff_mem_connectedComponent]
  exact pathComponent_subset_component _
    (hJ.map (TauCeti.WithMetric.continuous_toWithMetric (g := betaMetric ι p β hβ)))

/-- Conversely, finite $\beta$-extended distance implies `Joined U Ũ`. -/
theorem joined_of_betaEDist_lt_top {ι : Type*} [Fintype ι] {p : ℕ} {β : ℝ}
    {hβ : 0 < β} {U Ũ : TauCeti.stiefel (EuclideanSpace ℝ ι) p}
    (h : betaEDist ι p β hβ U Ũ < ⊤) : Joined U Ũ := by
  rw [betaEDist_def] at h
  have hJ := TauCeti.Manifold.joined_of_riemannianEDist_lt_top h
  simpa using hJ.map (TauCeti.WithMetric.continuous_ofWithMetric (g := betaMetric ι p β hβ))

/-- When $p < |\iota|$, `betaEDist` is finite between all pairs of Stiefel frames. -/
theorem betaEDist_lt_top_of_card_gt {ι : Type*} [Fintype ι] {p : ℕ}
    (hp : p < Fintype.card ι) {β : ℝ} (hβ : 0 < β)
    (U Ũ : TauCeti.stiefel (EuclideanSpace ℝ ι) p) : betaEDist ι p β hβ U Ũ < ⊤ := by
  let _ := preconnectedSpace_withBetaMetric hp β hβ
  rw [betaEDist_def]
  exact TauCeti.Manifold.riemannianEDist_lt_top (modelCorners (EuclideanSpace ℝ ι) p)
    (toWithBeta hβ U) (toWithBeta hβ Ũ)

/-- Any `C^1` curve on $[0, 1]$ joining $U$ to $\tilde{U}$ bounds `betaEDist` above. -/
theorem betaEDist_le_betaPathELength {ι : Type*} [Fintype ι] {p : ℕ} {β : ℝ}
    (hβ : 0 < β) {γ : ℝ → TauCeti.stiefel (EuclideanSpace ℝ ι) p}
    {U Ũ : TauCeti.stiefel (EuclideanSpace ℝ ι) p}
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) (modelCorners (EuclideanSpace ℝ ι) p) 1 γ (Icc 0 1))
    (h0 : γ 0 = U) (h1 : γ 1 = Ũ) :
    betaEDist ι p β hβ U Ũ ≤ betaPathELength ι p β hβ γ 0 1 := by
  rw [betaEDist_def, betaPathELength_def]
  have hlift : ContMDiffOn 𝓘(ℝ, ℝ) (modelCorners (EuclideanSpace ℝ ι) p) 1
      (fun t ↦ toWithBeta hβ (γ t)) (Icc 0 1) :=
    (TauCeti.WithMetric.contMDiff_toWithMetric (g := betaMetric ι p β hβ)).comp_contMDiffOn hγ
  exact Manifold.riemannianEDist_le_pathELength hlift (congrArg (toWithBeta hβ) h0)
    (congrArg (toWithBeta hβ) h1) zero_le_one

/-- Equivalence between `Stiefel.betaPathELength` on $[0, 1]$ for a `C^1` Stiefel curve $\gamma$
and the Bochner interval integral `Stiefel.betaCurveLength` of its matrix trajectory
`toMatrix ∘ γ`. -/
theorem betaPathELength_eq_ofReal_betaCurveLength {ι : Type*} [Fintype ι]
    {p : ℕ} {β : ℝ} (hβ : 0 < β) {γ : ℝ → TauCeti.stiefel (EuclideanSpace ℝ ι) p}
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) (modelCorners (EuclideanSpace ℝ ι) p) 1 γ (Icc 0 1)) :
    betaPathELength ι p β hβ γ 0 1 = ENNReal.ofReal (betaCurveLength ι p β (toMatrix ∘ γ)) := by
  set γW : ℝ → WithBetaMetric ι p β hβ := fun t ↦ toWithBeta hβ (γ t)
  have hγW : ContMDiffOn 𝓘(ℝ, ℝ) (modelCorners (EuclideanSpace ℝ ι) p) 1 γW (Icc 0 1) :=
    (TauCeti.WithMetric.contMDiff_toWithMetric (g := betaMetric ι p β hβ)).comp_contMDiffOn hγ
  rw [betaPathELength_def,
    hγW.pathELength_eq_ofReal_integral_norm_curveVelocityWithin subset_rfl,
    betaCurveLength_def]
  congr 1
  rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
  have hnhds : Icc (0 : ℝ) 1 ∈ 𝓝 t :=
    Filter.mem_of_superset (Ioo_mem_nhds ht.1 ht.2) Ioo_subset_Icc_self
  have hvelW : TauCeti.Manifold.curveVelocityWithin (modelCorners (EuclideanSpace ℝ ι) p)
      γW (Icc 0 1) t =
      TauCeti.Manifold.curveVelocity (modelCorners (EuclideanSpace ℝ ι) p) γW t :=
    TauCeti.Manifold.curveVelocityWithin_of_mem_nhds hnhds
  have hderiv : deriv (toMatrix ∘ γ) t =
      withBetaTangentToMatrix (γW t)
        (TauCeti.Manifold.curveVelocity (modelCorners (EuclideanSpace ℝ ι) p) γW t) := by
    have hγWAt : MDifferentiableAt 𝓘(ℝ, ℝ) (modelCorners (EuclideanSpace ℝ ι) p) γW t :=
      (hγW.contMDiffAt hnhds).mdifferentiableAt one_ne_zero
    have hc : HasDerivAt ((toMatrix ∘ TauCeti.WithMetric.ofWithMetric) ∘ γW)
        (mvfderiv (modelCorners (EuclideanSpace ℝ ι) p)
          (toMatrix ∘ TauCeti.WithMetric.ofWithMetric) (γW t)
          (TauCeti.Manifold.curveVelocity (modelCorners (EuclideanSpace ℝ ι) p) γW t)) t :=
      TauCeti.Manifold.hasDerivAt_comp_curve
        (((contMDiff_toMatrix (ι := ι) (p := p) (r := 1)).comp
          TauCeti.WithMetric.contMDiff_ofWithMetric).mdifferentiableAt one_ne_zero)
        (TauCeti.Manifold.hasMFDerivAt_curveVelocity hγWAt)
    rw [withBetaTangentToMatrix_eq_mvfderiv]
    exact hc.deriv
  rw [hvelW, ← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq, inner_withBetaMetric,
    hderiv]
  rfl

/-- Real-valued counterpart of `Stiefel.betaPathELength_eq_ofReal_betaCurveLength`. -/
theorem toReal_betaPathELength_eq_betaCurveLength {ι : Type*} [Fintype ι]
    {p : ℕ} {β : ℝ} (hβ : 0 < β) {γ : ℝ → TauCeti.stiefel (EuclideanSpace ℝ ι) p}
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) (modelCorners (EuclideanSpace ℝ ι) p) 1 γ (Icc 0 1)) :
    (betaPathELength ι p β hβ γ 0 1).toReal = betaCurveLength ι p β (toMatrix ∘ γ) := by
  rw [betaPathELength_eq_ofReal_betaCurveLength hβ hγ, ENNReal.toReal_ofReal]
  exact intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ Real.sqrt_nonneg _

/-- Any `C^1` curve on $[0, 1]$ joining $U$ to $\tilde{U}$ bounds `betaDist` above by
`betaCurveLength`. -/
theorem betaDist_le_betaCurveLength {ι : Type*} [Fintype ι] {p : ℕ} {β : ℝ}
    (hβ : 0 < β) {γ : ℝ → TauCeti.stiefel (EuclideanSpace ℝ ι) p}
    {U Ũ : TauCeti.stiefel (EuclideanSpace ℝ ι) p}
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) (modelCorners (EuclideanSpace ℝ ι) p) 1 γ (Icc 0 1))
    (h0 : γ 0 = U) (h1 : γ 1 = Ũ) :
    betaDist ι p β hβ U Ũ ≤ betaCurveLength ι p β (toMatrix ∘ γ) := by
  rw [betaDist_def, ← toReal_betaPathELength_eq_betaCurveLength hβ hγ]
  refine ENNReal.toReal_mono ?_ (betaEDist_le_betaPathELength hβ hγ h0 h1)
  rw [betaPathELength_eq_ofReal_betaCurveLength hβ hγ]
  exact ENNReal.ofReal_ne_top

end BetaDistance

/-! ### 6. Concrete witnesses on $\mathrm{St}(3, 2)$ comparing $\beta = 1$ and $\beta = 1/2$ -/

section Witnesses

open scoped Matrix.Norms.Frobenius

/-- Standard $3 \times 2$ orthonormal frame $U_0 = [e_1, e_2] \in \mathrm{St}(3, 2)$. -/
def standardFrameFin32 : Matrix (Fin 3) (Fin 2) ℝ :=
  Matrix.of ![![1, 0], ![0, 1], ![0, 0]]

/-- Nonzero vertical tangent matrix $\Delta_{\mathrm{vert}} = U_0 \begin{pmatrix} 0 & -1 \\ 1 & 0
\end{pmatrix}$ at `standardFrameFin32`. -/
def verticalTangentFin32 : Matrix (Fin 3) (Fin 2) ℝ :=
  Matrix.of ![![0, -1], ![1, 0], ![0, 0]]

/-- Nonzero horizontal tangent matrix $\Delta_{\mathrm{horiz}} = e_3 e_1^\top$ at
`standardFrameFin32`. -/
def horizontalTangentFin32 : Matrix (Fin 3) (Fin 2) ℝ :=
  Matrix.of ![![0, 0], ![0, 0], ![1, 0]]

theorem transpose_standardFrameFin32_mul_self :
    standardFrameFin32ᵀ * standardFrameFin32 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [standardFrameFin32, Matrix.mul_apply, Fin.sum_univ_three]

/-- On the vertical direction `verticalTangentFin32`, $B_\beta(U_0)(\Delta, \Delta) = 2\beta$,
distinguishing the canonical metric ($\beta = 1/2$, value $1$) from the Euclidean metric
($\beta = 1$, value $2$). -/
theorem betaAmbientBilin_vertical_fin32 (β : ℝ) :
    betaAmbientBilin (Fin 3) 2 β standardFrameFin32 verticalTangentFin32 verticalTangentFin32 =
      2 * β := by
  rw [betaAmbientBilin_apply]
  simp only [standardFrameFin32, verticalTangentFin32, Matrix.trace, Matrix.diag_apply,
    Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
    Matrix.transpose_apply, Fin.sum_univ_three, Fin.sum_univ_two, smul_eq_mul]
  norm_num
  ring

/-- On the horizontal direction `horizontalTangentFin32`, $B_\beta(U_0)(\Delta, \Delta) = 1$
independently of $\beta$. -/
theorem betaAmbientBilin_horizontal_fin32 (β : ℝ) :
    betaAmbientBilin (Fin 3) 2 β standardFrameFin32 horizontalTangentFin32
      horizontalTangentFin32 = 1 := by
  rw [betaAmbientBilin_apply]
  simp only [standardFrameFin32, horizontalTangentFin32, Matrix.trace, Matrix.diag_apply,
    Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
    Matrix.transpose_apply, Fin.sum_univ_three, Fin.sum_univ_two, smul_eq_mul]
  norm_num

/-- Joint manifold witness on `WithBetaMetric (Fin 3) 2`: there exist genuine tangent vectors
$v_{\mathrm{vert}}, v_{\mathrm{horiz}}$ on $\mathrm{St}(3, 2)$ whose squared norms are $(1, 1)$
at $\beta = 1/2$ and $(2, 1)$ at $\beta = 1$. -/
theorem norm_sq_withBetaMetric_witness_fin32 :
    let hhalf : (0 : ℝ) < 1 / 2 := by norm_num
    let U₀ : TauCeti.stiefel (EuclideanSpace ℝ (Fin 3)) 2 :=
      ofMatrix standardFrameFin32 transpose_standardFrameFin32_mul_self
    (∃ v₁ v₂ : TangentSpace (modelCorners (EuclideanSpace ℝ (Fin 3)) 2) (toWithBeta hhalf U₀),
      ‖v₁‖ ^ 2 = 1 ∧ ‖v₂‖ ^ 2 = 1 ∧ v₁ ≠ v₂) ∧
    (∃ w₁ w₂ : TangentSpace (modelCorners (EuclideanSpace ℝ (Fin 3)) 2)
        (toWithBeta zero_lt_one U₀),
      ‖w₁‖ ^ 2 = 2 ∧ ‖w₂‖ ^ 2 = 1) := by
  intro hhalf U₀
  have hvert_tan :
      (toMatrix U₀)ᵀ * verticalTangentFin32 + verticalTangentFin32ᵀ * toMatrix U₀ = 0 := by
    rw [toMatrix_ofMatrix]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [standardFrameFin32, verticalTangentFin32, Matrix.mul_apply, Fin.sum_univ_three]
  have hhoriz_tan :
      (toMatrix U₀)ᵀ * horizontalTangentFin32 + horizontalTangentFin32ᵀ * toMatrix U₀ = 0 := by
    rw [toMatrix_ofMatrix]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [standardFrameFin32, horizontalTangentFin32, Matrix.mul_apply, Fin.sum_univ_three]
  obtain ⟨v₁, hv₁⟩ := (mem_range_withBetaTangentToMatrix_iff
    (x := toWithBeta hhalf U₀) (Δ := verticalTangentFin32)).mpr hvert_tan
  obtain ⟨v₂, hv₂⟩ := (mem_range_withBetaTangentToMatrix_iff
    (x := toWithBeta hhalf U₀) (Δ := horizontalTangentFin32)).mpr hhoriz_tan
  obtain ⟨w₁, hw₁⟩ := (mem_range_withBetaTangentToMatrix_iff
    (x := toWithBeta zero_lt_one U₀) (Δ := verticalTangentFin32)).mpr hvert_tan
  obtain ⟨w₂, hw₂⟩ := (mem_range_withBetaTangentToMatrix_iff
    (x := toWithBeta zero_lt_one U₀) (Δ := horizontalTangentFin32)).mpr hhoriz_tan
  refine ⟨⟨v₁, v₂, ?_, ?_, ?_⟩, ⟨w₁, w₂, ?_, ?_⟩⟩
  · rw [← real_inner_self_eq_norm_sq, inner_withBetaMetric, hv₁, ofWithMetric_toWithBeta,
      toMatrix_ofMatrix, betaAmbientBilin_vertical_fin32]
    norm_num
  · rw [← real_inner_self_eq_norm_sq, inner_withBetaMetric, hv₂, ofWithMetric_toWithBeta,
      toMatrix_ofMatrix, betaAmbientBilin_horizontal_fin32]
  · intro heq
    have hmat : verticalTangentFin32 = horizontalTangentFin32 := hv₁ ▸ hv₂ ▸ congrArg _ heq
    have h20 := congr_fun (congr_fun hmat 2) 0
    simp [verticalTangentFin32, horizontalTangentFin32] at h20
  · rw [← real_inner_self_eq_norm_sq, inner_withBetaMetric, hw₁, ofWithMetric_toWithBeta,
      toMatrix_ofMatrix, betaAmbientBilin_vertical_fin32]
    norm_num
  · rw [← real_inner_self_eq_norm_sq, inner_withBetaMetric, hw₂, ofWithMetric_toWithBeta,
      toMatrix_ofMatrix, betaAmbientBilin_horizontal_fin32]

end Witnesses

end Stiefel

end
