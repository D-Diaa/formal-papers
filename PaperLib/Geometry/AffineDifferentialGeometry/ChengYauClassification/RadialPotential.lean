module

public import PaperLib.Geometry.AffineDifferentialGeometry.HyperbolicSphere.Asymptotics
public import PaperLib.Geometry.AffineDifferentialGeometry.HyperbolicSphere.Basic
public import PaperLib.Geometry.AffineDifferentialGeometry.HyperbolicSphere.DivisibleCone
public import Mathlib.Analysis.InnerProductSpace.Dual

import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.LinearAlgebra.Alternating.Curry
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Topology.Covering.Proper
import TauCeti.Topology.Homotopy.Covering

/-!
# Radial Support Potential and Global Cross-Section Diffeomorphism

Construction (under standard Lean axioms) of the affine cross-section radial diffeomorphism `ρ : M ≃
U_Ω` and radial
support potential `u : EuclideanSpace ℝ (Fin n) → ℝ` for any Blaschke-normalized hyperbolic affine
sphere asymptotic to a sharp open convex cone `C ⊆ V`.

## Main declarations

- `TauCeti.det_le_det_of_posDef_le`: determinant monotonicity `B.det ≤ A.det` for real symmetric
  matrices with `B.PosDef` and `(A - B).PosSemidef`.
- `TauCeti.exists_global_radial_potential`: constructs an affine cross-section identification
  `ι_H : EuclideanSpace ℝ (Fin n) → V`, proves `M` is connected and radially diffeomorphic to the
  bounded open convex domain `U_Ω = ι_H ⁻¹' C`, and produces the smooth strictly convex support
  potential `u` satisfying the exact conormal identity, positive-definite Hessian formula, and
  Monge–Ampère equation `det(D²u) = K * (-u)⁻¹ ^ (n + 2)`.
-/

@[expose] public section

open Bundle Filter Function Manifold Metric Module Set Topology
open scoped Bundle ContDiff Manifold Matrix Submodule

namespace TauCeti

universe u

/-! ### Positive-definite determinant monotonicity and local-maximum Hessian test -/

section MatrixAndCalculusHelpers

/-- Determinant monotonicity for real symmetric matrices: if `B` is positive definite and
`A - B` is positive semidefinite, then `B.det ≤ A.det`. -/
theorem det_le_det_of_posDef_le {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hB : B.PosDef) (hAB : (A - B).PosSemidef) : B.det ≤ A.det := by
  have hBeig_pos : ∀ i, 0 < hB.1.eigenvalues i := fun i ↦ hB.eigenvalues_pos i
  let U : Matrix (Fin n) (Fin n) ℝ := (hB.1.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  let D : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal fun i ↦ (Real.sqrt (hB.1.eigenvalues i))⁻¹
  let P : Matrix (Fin n) (Fin n) ℝ := U * D
  have hD_herm : D.IsHermitian := Matrix.isHermitian_diagonal_of_self_adjoint _ (by ext i; simp)
  have hU_star : Uᴴ * U = 1 := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff'.mp hB.1.eigenvectorUnitary.2
  have hB_spec : Uᴴ * B * U = Matrix.diagonal hB.1.eigenvalues := by
    have h := hB.1.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    calc Uᴴ * B * U
        = Uᴴ * (U * Matrix.diagonal hB.1.eigenvalues * star U) * U := by congr 2
      _ = (Uᴴ * U) * Matrix.diagonal hB.1.eigenvalues * (Uᴴ * U) := by
            simp only [Matrix.mul_assoc, Matrix.star_eq_conjTranspose]
      _ = Matrix.diagonal hB.1.eigenvalues := by rw [hU_star, Matrix.one_mul, Matrix.mul_one]
  have hPBP : Pᴴ * B * P = 1 := by
    have hPstar : Pᴴ = D * Uᴴ := by
      simp only [P, Matrix.conjTranspose_mul, hD_herm.eq]
    calc Pᴴ * B * P
        = D * (Uᴴ * B * U) * D := by simp only [hPstar, P, Matrix.mul_assoc]
      _ = D * Matrix.diagonal hB.1.eigenvalues * D := by rw [hB_spec]
      _ = 1 := by
          ext i j
          simp only [D, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
          split_ifs with h
          · subst h
            have hne : Real.sqrt (hB.1.eigenvalues i) ≠ 0 :=
              (Real.sqrt_pos.mpr (hBeig_pos i)).ne'
            have hsq : Real.sqrt (hB.1.eigenvalues i) * Real.sqrt (hB.1.eigenvalues i) =
                hB.1.eigenvalues i := Real.mul_self_sqrt (hBeig_pos i).le
            field_simp [hne]
            linarith
          · rfl
  let M : Matrix (Fin n) (Fin n) ℝ := Pᴴ * A * P
  have hMsub : (M - 1).PosSemidef := by
    have h1 : M - 1 = Pᴴ * (A - B) * P := by
      rw [Matrix.mul_sub, Matrix.sub_mul, hPBP]
    rw [h1]
    exact hAB.conjTranspose_mul_mul_same P
  have hM_herm : M.IsHermitian := by
    have h := hMsub.isHermitian.add Matrix.isHermitian_one
    simpa only [sub_add_cancel] using h
  have hMeig_ge : ∀ i, 1 ≤ hM_herm.eigenvalues i := fun i ↦ by
    let v : Fin n → ℝ := (hM_herm.eigenvectorBasis i).ofLp
    have hv_norm : (star v) ⬝ᵥ v = 1 := by
      have h1 : inner ℝ (hM_herm.eigenvectorBasis i) (hM_herm.eigenvectorBasis i) = 1 := by
        simp
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h1
      exact h1
    have hMv : M *ᵥ v = hM_herm.eigenvalues i • v := hM_herm.mulVec_eigenvectorBasis i
    have hnonneg : 0 ≤ (star v) ⬝ᵥ ((M - 1) *ᵥ v) := hMsub.dotProduct_mulVec_nonneg v
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, hMv, dotProduct_sub, dotProduct_smul,
      smul_eq_mul, hv_norm, mul_one] at hnonneg
    linarith
  have hMdet_ge : 1 ≤ M.det := by
    rw [hM_herm.det_eq_prod_eigenvalues]
    exact Finset.prod_induction _ (fun x : ℝ ↦ 1 ≤ x)
      (fun _ _ ha hb ↦ one_le_mul_of_one_le_of_one_le ha hb) le_rfl fun i _ ↦ hMeig_ge i
  have hPdet_pos : 0 < P.det * P.det := by
    have hdet1 : (Pᴴ * B * P).det = 1 := by rw [hPBP, Matrix.det_one]
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose, RCLike.star_def,
      conj_trivial] at hdet1
    have hPne : P.det ≠ 0 := fun h0 ↦ by simp [h0] at hdet1
    exact mul_self_pos.mpr hPne
  have hMdet : M.det = (P.det * P.det) * A.det := by
    simp only [M, Matrix.det_mul, Matrix.det_conjTranspose, RCLike.star_def, conj_trivial]
    ring
  have hBdet : (P.det * P.det) * B.det = 1 := by
    have hdet1 : (Pᴴ * B * P).det = 1 := by rw [hPBP, Matrix.det_one]
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose, RCLike.star_def,
      conj_trivial] at hdet1
    linarith
  nlinarith

/-- If a `C^2` function `w : E → ℝ` attains a local maximum at `z` in an open set `U`, then its
second directional derivative along any `v : E` at `z` is non-positive. -/
private lemma second_fderiv_nonpos_of_isLocalMax {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {w : E → ℝ} {U : Set E} (hU : IsOpen U) {z : E} (hz : z ∈ U)
    (hw_diff : ∀ y ∈ U, DifferentiableAt ℝ w y)
    (hw_diff2 : ∀ v : E, DifferentiableAt ℝ (fun y ↦ fderiv ℝ w y v) z)
    (hmax : IsLocalMax w z) (v : E) :
    fderiv ℝ (fun y ↦ fderiv ℝ w y v) z v ≤ 0 := by
  let γ : ℝ → E := fun t ↦ z + t • v
  let φ : ℝ → ℝ := fun t ↦ w (γ t)
  have hγ0 : γ 0 = z := by simp [γ]
  have hγ_cont : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ v t := fun t ↦ by
    simpa [γ] using (hasDerivAt_id t).smul_const v |>.const_add z
  have hU_ev : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ U :=
    hγ_cont.continuousAt.preimage_mem_nhds (by rw [hγ0]; exact hU.mem_nhds hz)
  have hφ_max : IsLocalMax φ 0 := by
    have h1 : ∀ᶠ y in 𝓝 (γ 0), w y ≤ w (γ 0) := by rwa [hγ0]
    exact hγ_cont.continuousAt.eventually h1
  have hφ_deriv : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt φ (fderiv ℝ w (γ t) v) t :=
    hU_ev.mono fun t ht ↦ ((hw_diff (γ t) ht).hasFDerivAt.comp_hasDerivAt t (hγ_deriv t))
  have hφ0 : fderiv ℝ w z v = 0 := by
    have hdw0 : HasFDerivAt w (fderiv ℝ w z) (γ 0) := by rw [hγ0]; exact (hw_diff z hz).hasFDerivAt
    exact hφ_max.hasDerivAt_eq_zero (hdw0.comp_hasDerivAt 0 (hγ_deriv 0))
  have hφ'_deriv : HasDerivAt (fun t ↦ fderiv ℝ w (γ t) v)
      (fderiv ℝ (fun y ↦ fderiv ℝ w y v) z v) 0 := by
    have hdw2 : HasFDerivAt (fun y ↦ fderiv ℝ w y v)
        (fderiv ℝ (fun y ↦ fderiv ℝ w y v) z) (γ 0) := by
      rw [hγ0]; exact (hw_diff2 v).hasFDerivAt
    exact hdw2.comp_hasDerivAt 0 (hγ_deriv 0)
  by_contra hpos
  push Not at hpos
  have hderiv_pos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < fderiv ℝ w (γ t) v := by
    have htend := hφ'_deriv.tendsto_slope_zero_right
    have hev := htend.eventually (lt_mem_nhds hpos)
    filter_upwards [hev, self_mem_nhdsWithin] with t ht ht_pos
    simp only [zero_add, hγ0, hφ0, sub_zero, smul_eq_mul] at ht
    exact pos_of_mul_pos_right ht (inv_nonneg.mpr (le_of_lt ht_pos))
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.eventually_nhds_iff.mp (hφ_deriv.and hφ_max)
  rw [eventually_nhdsWithin_iff] at hderiv_pos
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.eventually_nhds_iff.mp hderiv_pos
  let δ : ℝ := min (δ₁ / 2) (δ₂ / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hδ₁_pos) (half_pos hδ₂_pos)
  have hδ_lt1 : δ < δ₁ := (min_le_left _ _).trans_lt (half_lt_self hδ₁_pos)
  have hδ_lt2 : δ < δ₂ := (min_le_right _ _).trans_lt (half_lt_self hδ₂_pos)
  have hmono : StrictMonoOn φ (Icc 0 δ) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 δ) ?_ ?_
    · intro t ht
      have htb : dist t 0 < δ₁ := by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]; exact ht.2.trans_lt hδ_lt1
      exact (hδ₁ htb).1.continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have htb : dist t 0 < δ₁ := by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1.le]; exact ht.2.le.trans_lt hδ_lt1
      have htb2 : dist t 0 < δ₂ := by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1.le]; exact ht.2.le.trans_lt hδ_lt2
      rw [(hδ₁ htb).1.deriv]
      exact hδ₂ htb2 ht.1
  have hlt : φ 0 < φ δ := hmono ⟨le_rfl, hδ_pos.le⟩ ⟨hδ_pos.le, le_rfl⟩ hδ_pos
  have hle : φ δ ≤ φ 0 := (hδ₁ (by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hδ_pos.le]; exact hδ_lt1)).2
  linarith

end MatrixAndCalculusHelpers

/-! ### Cone cross-section geometry and radial projection -/

section RadialPotentialConstruction

variable {n : ℕ} {M V : Type u} [MetricSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 n) x)]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ V] in
private lemma nonempty_frontier_diff_zero_of_isSharpConvexCone
    (hn : 1 ≤ n) (hdim : Module.finrank ℝ V = n + 1)
    {C : Set V} (hC : IsSharpConvexCone C) :
    ({v : V | v ≠ 0 ∧ v ∈ frontier C}).Nonempty := by
  obtain ⟨v₀, hv₀⟩ := hC.nonempty
  have hv₀_ne : v₀ ≠ 0 := hC.ne_zero hv₀
  have hspan_ne : (ℝ ∙ v₀) ≠ ⊤ := by
    intro htop
    have h1 := congrArg (fun S : Submodule ℝ V ↦ Module.finrank ℝ S) htop
    rw [finrank_top, hdim, finrank_span_singleton hv₀_ne] at h1
    omega
  obtain ⟨w, hw⟩ : ∃ w : V, w ∉ (ℝ ∙ v₀) := by
    by_contra h
    push Not at h
    exact hspan_ne (Submodule.eq_top_iff'.mpr h)
  let S : Set ℝ := {t : ℝ | v₀ + t • w ∈ C}
  have hS_open : IsOpen S :=
    hC.isOpen.preimage (continuous_const.add (continuous_id.smul continuous_const))
  have h0S : (0 : ℝ) ∈ S := by simpa [S] using hv₀
  have hS_not_univ : S ≠ univ := by
    intro huniv
    have hmem : ∀ t : ℝ, v₀ + t • w ∈ C := fun t ↦ by
      have : t ∈ S := by rw [huniv]; trivial
      exact this
    have hzero : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hw_cl : w ∈ closure C := by
      have htend : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹ • (v₀ + ((k : ℝ) + 1) • w))
          atTop (𝓝 w) := by
        have h1 : (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹ • (v₀ + ((k : ℝ) + 1) • w)) =
            fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹ • v₀ + w := by
          ext k
          have hk : (k : ℝ) + 1 ≠ 0 := by positivity
          rw [smul_add, smul_smul, inv_mul_cancel₀ hk, one_smul]
        rw [h1]
        simpa using (hzero.smul_const v₀).add tendsto_const_nhds
      exact mem_closure_of_tendsto htend (Eventually.of_forall fun k ↦
        hC.smul_mem (hmem ((k : ℝ) + 1)) (by positivity))
    have hneg_cl : -w ∈ closure C := by
      have htend : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹ • (v₀ + (-((k : ℝ) + 1)) • w))
          atTop (𝓝 (-w)) := by
        have h1 : (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹ • (v₀ + (-((k : ℝ) + 1)) • w)) =
            fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹ • v₀ + (-w) := by
          ext k
          have hk : (k : ℝ) + 1 ≠ 0 := by positivity
          rw [smul_add, smul_smul, mul_neg, inv_mul_cancel₀ hk, neg_smul, one_smul]
        rw [h1]
        simpa using (hzero.smul_const v₀).add tendsto_const_nhds
      exact mem_closure_of_tendsto htend (Eventually.of_forall fun k ↦
        hC.smul_mem (hmem (-((k : ℝ) + 1))) (by positivity))
    exact hC.closure_lineFree (fun h0 ↦ hw (by rw [h0]; exact Submodule.zero_mem _)) hw_cl hneg_cl
  have hfr_ne : (frontier S).Nonempty := by
    by_contra hfr
    rw [Set.not_nonempty_iff_eq_empty, ← isClopen_iff_frontier_eq_empty] at hfr
    rcases isClopen_iff.mp hfr with h0 | h1
    · exact Set.notMem_empty 0 (h0 ▸ h0S)
    · exact hS_not_univ h1
  obtain ⟨t, ht_fr⟩ := hfr_ne
  have ht_ne : v₀ + t • w ≠ 0 := by
    intro h0
    have htw : t • w = -v₀ := eq_neg_of_add_eq_zero_right h0
    have ht0 : t ≠ 0 := fun ht0 ↦ hv₀_ne (by simpa [ht0] using h0)
    have : w = (-t⁻¹) • v₀ := by
      have := congrArg (fun x : V ↦ t⁻¹ • x) htw
      simpa [smul_smul, inv_mul_cancel₀ ht0] using this
    exact hw (Submodule.mem_span_singleton.mpr ⟨-t⁻¹, this.symm⟩)
  refine ⟨v₀ + t • w, ht_ne, ?_, ?_⟩
  · have hcont : Continuous (fun s : ℝ ↦ v₀ + s • w) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hsub : (fun s : ℝ ↦ v₀ + s • w) '' S ⊆ C := by
      rintro _ ⟨s, hs, rfl⟩
      exact hs
    exact closure_mono hsub (image_closure_subset_closure_image hcont ⟨t, ht_fr.1, rfl⟩)
  · rw [hC.isOpen.interior_eq]
    intro hmem
    exact ht_fr.2 (hS_open.interior_eq.symm ▸ hmem)

private lemma exists_pos_norm_le_of_mem_openDualCone {C : Set V} (hC : IsSharpConvexCone C)
    {φ : StrongDual ℝ V} (hφ : φ ∈ openDualCone C) :
    ∃ c : ℝ, 0 < c ∧ ∀ w ∈ closure C, c * ‖w‖ ≤ φ w := by
  let S : Set V := closure C ∩ sphere (0 : V) 1
  have hS_comp : IsCompact S := (isCompact_sphere (0 : V) 1).of_isClosed_subset
    (isClosed_closure.inter isClosed_sphere) inter_subset_right
  obtain ⟨v₀, hv₀⟩ := hC.nonempty
  have hv₀_ne : v₀ ≠ 0 := hC.ne_zero hv₀
  have hS_ne : S.Nonempty := ⟨‖v₀‖⁻¹ • v₀,
    hC.closure_smul_mem (subset_closure hv₀) (inv_nonneg.mpr (norm_nonneg _)),
    by simp [norm_smul, inv_mul_cancel₀ (norm_pos_iff.mpr hv₀_ne).ne']⟩
  obtain ⟨u, huS, hu_min⟩ := hS_comp.exists_isMinOn hS_ne φ.continuous.continuousOn
  have hu_ne : u ≠ 0 := fun h0 ↦ by simpa [S, h0] using huS.2
  have hc_pos : 0 < φ u := pos_of_mem_openDualCone_closure hφ hu_ne huS.1
  refine ⟨φ u, hc_pos, fun w hw ↦ ?_⟩
  by_cases hw0 : w = 0
  · simp [hw0]
  · have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    have hunit : ‖w‖⁻¹ • w ∈ S := ⟨hC.closure_smul_mem hw (inv_nonneg.mpr hwn.le),
      by simp [norm_smul, inv_mul_cancel₀ hwn.ne']⟩
    have hle : φ u ≤ φ (‖w‖⁻¹ • w) := hu_min hunit
    rw [map_smul, smul_eq_mul] at hle
    have hmul := mul_le_mul_of_nonneg_right hle hwn.le
    rw [mul_comm (‖w‖⁻¹), mul_assoc, inv_mul_cancel₀ hwn.ne', mul_one] at hmul
    exact hmul

/-- Linear projection from `V` to `EuclideanSpace ℝ (Fin n)` along `x₀` onto `ker φ₀`. -/
private noncomputable def crossSectionProj {φ₀ : StrongDual ℝ V} {x₀ : V} (hx₀ : φ₀ x₀ = 1)
    (eH : LinearMap.ker φ₀.toLinearMap ≃L[ℝ] EuclideanSpace ℝ (Fin n)) :
    V →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  eH.toContinuousLinearMap.comp
    (ContinuousLinearMap.codRestrict
      (ContinuousLinearMap.id ℝ V - φ₀.smulRight x₀)
      (LinearMap.ker φ₀.toLinearMap)
      fun v ↦ by
        simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, sub_apply,
          ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, map_sub,
          map_smul, smul_eq_mul, hx₀, mul_one, sub_self])

omit [FiniteDimensional ℝ V] in
private lemma crossSectionProj_apply_ιH {φ₀ : StrongDual ℝ V} {x₀ : V} (hx₀ : φ₀ x₀ = 1)
    (eH : LinearMap.ker φ₀.toLinearMap ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin n)) :
    crossSectionProj hx₀ eH (x₀ + (eH.symm z : V)) = z := by
  have hker : φ₀ (eH.symm z : V) = 0 := (eH.symm z).2
  have hφ : φ₀ (x₀ + (eH.symm z : V)) = 1 := by simp [map_add, hx₀, hker]
  have hsub : x₀ + (eH.symm z : V) - φ₀ (x₀ + (eH.symm z : V)) • x₀ = (eH.symm z : V) := by
    simp [hφ]
  change eH ⟨x₀ + (eH.symm z : V) - φ₀ (x₀ + (eH.symm z : V)) • x₀, _⟩ = z
  have heq : (⟨x₀ + (eH.symm z : V) - φ₀ (x₀ + (eH.symm z : V)) • x₀, by
      simp [hx₀]⟩ : LinearMap.ker φ₀.toLinearMap) = eH.symm z :=
    Subtype.ext hsub
  rw [heq, eH.apply_symm_apply]

omit [FiniteDimensional ℝ V] in
private lemma ιH_crossSectionProj {φ₀ : StrongDual ℝ V} {x₀ : V} (hx₀ : φ₀ x₀ = 1)
    (eH : LinearMap.ker φ₀.toLinearMap ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    {v : V} (hv : φ₀ v = 1) :
    x₀ + (eH.symm (crossSectionProj hx₀ eH v) : V) = v := by
  have h1 : (eH.symm (crossSectionProj hx₀ eH v) : V) = v - φ₀ v • x₀ := by
    change (eH.symm (eH ⟨v - φ₀ v • x₀, _⟩) : V) = v - φ₀ v • x₀
    rw [eH.symm_apply_apply]
  rw [h1, hv, one_smul]
  abel

omit [FiniteDimensional ℝ V] in
private lemma vec_decomp_crossSectionProj {φ₀ : StrongDual ℝ V} {x₀ : V} (hx₀ : φ₀ x₀ = 1)
    (eH : LinearMap.ker φ₀.toLinearMap ≃L[ℝ] EuclideanSpace ℝ (Fin n)) (v : V) :
    v = φ₀ v • x₀ + (eH.symm (crossSectionProj hx₀ eH v) : V) := by
  have h1 : (eH.symm (crossSectionProj hx₀ eH v) : V) = v - φ₀ v • x₀ := by
    change (eH.symm (eH ⟨v - φ₀ v • x₀, _⟩) : V) = v - φ₀ v • x₀
    rw [eH.symm_apply_apply]
  rw [h1]
  abel

omit [FiniteDimensional ℝ V] in
private lemma crossSection_vol_pos
    (hdim : Module.finrank ℝ V = n + 1) {vol : AlternatingMap ℝ V ℝ (Fin (n + 1))} (hvol : vol ≠ 0)
    {lam : ℝ} (hlam : 0 < lam) {φ₀ : StrongDual ℝ V} {x₀ : V} (hx₀ : φ₀ x₀ = 1)
    (eH : LinearMap.ker φ₀.toLinearMap ≃L[ℝ] EuclideanSpace ℝ (Fin n)) :
    0 < lam ^ (n + 2) * |vol (Fin.snoc (fun j : Fin n ↦
      (eH.symm (EuclideanSpace.basisFun (Fin n) ℝ j) : V)) x₀)| ^ 2 := by
  let wVec : Fin (n + 1) → V :=
    Fin.snoc (fun j : Fin n ↦ (eH.symm (EuclideanSpace.basisFun (Fin n) ℝ j) : V)) x₀
  have hli : LinearIndependent ℝ wVec := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hsum : (∑ j : Fin n, c j.castSucc •
        (eH.symm (EuclideanSpace.basisFun (Fin n) ℝ j) : V)) + c (Fin.last n) • x₀ = 0 := by
      simpa [Fin.sum_univ_castSucc, wVec] using hc
    have hclast : c (Fin.last n) = 0 := by
      have hφ := congrArg φ₀ hsum
      simp only [map_add, map_sum, map_smul, map_zero, hx₀, smul_eq_mul, mul_one] at hφ
      have hker0 : ∀ j : Fin n, φ₀ (eH.symm (EuclideanSpace.basisFun (Fin n) ℝ j) : V) = 0 :=
        fun j ↦ (eH.symm (EuclideanSpace.basisFun (Fin n) ℝ j)).2
      simp only [hker0, mul_zero, Finset.sum_const_zero, zero_add] at hφ
      exact hφ
    rw [hclast, zero_smul, add_zero] at hsum
    have hsumE : ∑ j : Fin n, c j.castSucc • EuclideanSpace.basisFun (Fin n) ℝ j = 0 := by
      apply eH.symm.injective
      apply Subtype.ext
      simpa [map_sum, map_smul] using hsum
    intro i
    refine Fin.lastCases hclast (fun j ↦ ?_) i
    have hcoord := congrArg (fun x : EuclideanSpace ℝ (Fin n) ↦
      inner ℝ (EuclideanSpace.basisFun (Fin n) ℝ j) x) hsumE
    simp only [inner_sum, inner_smul_right, inner_zero_right,
      orthonormal_iff_ite.mp (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hcoord
    exact hcoord
  let bW : Module.Basis (Fin (n + 1)) ℝ V :=
    basisOfLinearIndependentOfCardEqFinrank hli (by simp [hdim])
  have hvol_ne : vol wVec ≠ 0 := by
    intro h0
    apply hvol
    rw [vol.eq_smul_basis_det bW]
    have hbW : (bW : Fin (n + 1) → V) = wVec := by ext i; simp [bW]
    rw [hbW, h0, zero_smul]
  exact mul_pos (pow_pos hlam _) (sq_pos_of_pos (abs_pos.mpr hvol_ne))

omit [FiniteDimensional ℝ V] in
/-- The radial cross-section projection `ρ(p) = πH ((φ₀ (f p))⁻¹ • f p)` is smooth and a local
diffeomorphism at every point of `M`. -/
private lemma radialProj_isLocalDiffeomorph
    {C : Set V} (hC : IsSharpConvexCone C) {f : M → V} {ν : M → StrongDual ℝ V} {lam : ℝ}
    (hS : IsHyperbolicAffineSphere n f ν lam) (hasymp : IsAsymptoticToCone C f)
    {φ₀ : StrongDual ℝ V} (hφ₀ : φ₀ ∈ openDualCone C)
    {x₀ : V} (hx₀ : φ₀ x₀ = 1)
    (eH : LinearMap.ker φ₀.toLinearMap ≃L[ℝ] EuclideanSpace ℝ (Fin n)) :
    let E := EuclideanSpace ℝ (Fin n)
    let πH := crossSectionProj hx₀ eH
    let ρ : M → E := fun p ↦ πH ((φ₀ (f p))⁻¹ • f p)
    ContMDiff (𝓡 n) 𝓘(ℝ, E) ∞ ρ ∧ IsLocalDiffeomorph (𝓡 n) 𝓘(ℝ, E) ∞ ρ := by
  intro E πH ρ
  let ιV : E →L[ℝ] V := (LinearMap.ker φ₀.toLinearMap).subtypeL.comp eH.symm.toContinuousLinearMap
  have hφ₀_f_pos : ∀ p : M, 0 < φ₀ (f p) := fun p ↦
    pos_of_mem_openDualCone hC hφ₀ (hasymp.mem_cone p)
  have hιH_ρ : ∀ p : M, x₀ + ιV (ρ p) = (φ₀ (f p))⁻¹ • f p := fun p ↦
    ιH_crossSectionProj hx₀ eH (by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ (hφ₀_f_pos p).ne'])
  have hf_eq_ρ : ∀ p : M, f p = φ₀ (f p) • (x₀ + ιV (ρ p)) := fun p ↦ by
    rw [hιH_ρ p, smul_inv_smul₀ (hφ₀_f_pos p).ne']
  have hφ₀f_smooth : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun p ↦ φ₀ (f p)) :=
    (φ₀.contDiff.contMDiff (n := ∞)).comp hS.contMDiff_imm
  have hinv_smooth : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun p ↦ (φ₀ (f p))⁻¹) :=
    hφ₀f_smooth.inv₀ fun p ↦ (hφ₀_f_pos p).ne'
  have hnorm_f_smooth : ContMDiff (𝓡 n) 𝓘(ℝ, V) ∞ (fun p ↦ (φ₀ (f p))⁻¹ • f p) :=
    hinv_smooth.smul hS.contMDiff_imm
  have hρ_smooth : ContMDiff (𝓡 n) 𝓘(ℝ, E) ∞ ρ :=
    (πH.contDiff.contMDiff (n := ∞)).comp hnorm_f_smooth
  refine ⟨hρ_smooth, fun p ↦ TauCeti.isLocalDiffeomorphAt_of_injective_mfderiv (s := univ)
    hρ_smooth.contMDiffOn isOpen_univ (mem_univ p) BoundarylessManifold.isInteriorPoint
    (by simp) ?_ rfl⟩
  have hdiff_ρ : MDifferentiableAt (𝓡 n) 𝓘(ℝ, E) ρ p :=
    (hρ_smooth.contMDiffAt (x := p)).mdifferentiableAt (by simp)
  have hdiff_φ : MDifferentiableAt (𝓡 n) 𝓘(ℝ, ℝ) (fun q ↦ φ₀ (f q)) p :=
    (hφ₀f_smooth.contMDiffAt (x := p)).mdifferentiableAt (by simp)
  have hdiff_ιρ : MDifferentiableAt (𝓡 n) 𝓘(ℝ, V) (fun q ↦ x₀ + ιV (ρ q)) p :=
    (((contDiff_const.add ιV.contDiff).contMDiff (n := ∞)).contMDiffAt.mdifferentiableAt
      (by simp)).comp p hdiff_ρ
  have hmvf_ιρ : ∀ X : TangentSpace (𝓡 n) p,
      mvfderiv (𝓡 n) (fun q ↦ x₀ + ιV (ρ q)) p X = ιV (mfderiv (𝓡 n) 𝓘(ℝ, E) ρ p X) := fun X ↦ by
    have h1 : HasMFDerivAt (𝓡 n) 𝓘(ℝ, V) (fun q ↦ x₀ + ιV (ρ q)) p
        (ιV.comp (mfderiv (𝓡 n) 𝓘(ℝ, E) ρ p)) :=
      (ιV.hasFDerivAt.const_add x₀).hasMFDerivAt.comp p hdiff_ρ.hasMFDerivAt
    rw [mvfderiv, ContinuousLinearMap.comp_apply, h1.mfderiv, ContinuousLinearMap.comp_apply]
    rfl
  have hmvf_f : ∀ X : TangentSpace (𝓡 n) p,
      mvfderiv (𝓡 n) f p X =
        φ₀ (f p) • ιV (mfderiv (𝓡 n) 𝓘(ℝ, E) ρ p X) +
          mvfderiv (𝓡 n) (fun q ↦ φ₀ (f q)) p X • (x₀ + ιV (ρ p)) := fun X ↦ by
    have hf_prod : f = fun q ↦ φ₀ (f q) • (x₀ + ιV (ρ q)) := funext hf_eq_ρ
    conv_lhs => rw [hf_prod]
    rw [mvfderiv_fun_smul hdiff_φ hdiff_ιρ, add_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, hmvf_ιρ X]
  intro X₁ X₂ hX
  have hdiff_zero : mfderiv (𝓡 n) 𝓘(ℝ, E) ρ p (X₁ - X₂) = 0 := by
    rw [map_sub, hX, sub_self]
  have hι0 : ιV (mfderiv (𝓡 n) 𝓘(ℝ, E) ρ p (X₁ - X₂)) = 0 := by
    rw [hdiff_zero]
    exact map_zero ιV
  have hdf_span : mvfderiv (𝓡 n) f p (X₁ - X₂) ∈ ℝ ∙ (lam • f p) := by
    rw [hmvf_f (X₁ - X₂), hι0, smul_zero, zero_add, hιH_ρ p, smul_smul]
    refine Submodule.mem_span_singleton.mpr
      ⟨mvfderiv (𝓡 n) (fun q ↦ φ₀ (f q)) p (X₁ - X₂) * (φ₀ (f p))⁻¹ * lam⁻¹, ?_⟩
    rw [smul_smul, mul_assoc, inv_mul_cancel₀ hS.lam_pos.ne', mul_one]
  have hdf_zero : mvfderiv (𝓡 n) f p (X₁ - X₂) = 0 := by
    have hmem : mvfderiv (𝓡 n) f p (X₁ - X₂) ∈
        LinearMap.range (mvfderiv (𝓡 n) f p).toLinearMap ⊓ (ℝ ∙ (lam • f p)) :=
      ⟨⟨X₁ - X₂, rfl⟩, hdf_span⟩
    rw [(hS.isCompl_range_span p).disjoint.eq_bot] at hmem
    exact (Submodule.mem_bot ℝ).mp hmem
  exact sub_eq_zero.mp (hS.injective_mvfderiv p (by rw [hdf_zero, map_zero]))

/-- On any connected component `M₀ = connectedComponent p₀`, the radial projection `ρ` induces a
homeomorphism `e₀ : M₀ ≃ₜ U_Ω` and a smooth section `s : E → M` on `U_Ω`. -/
private lemma radialProj_component_section
    {C : Set V} (hC : IsSharpConvexCone C) {f : M → V} {ν : M → StrongDual ℝ V} {lam : ℝ}
    (hS : IsHyperbolicAffineSphere n f ν lam) (hasymp : IsAsymptoticToCone C f)
    {φ₀ : StrongDual ℝ V} (hφ₀ : φ₀ ∈ openDualCone C)
    {x₀ : V} (hx₀ : x₀ ∈ coneCrossSection C φ₀)
    (eH : LinearMap.ker φ₀.toLinearMap ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (p₀ : M) :
    let E := EuclideanSpace ℝ (Fin n)
    let ιH : E → V := fun z ↦ x₀ + (eH.symm z : V)
    let πH := crossSectionProj hx₀.2 eH
    let UΩ : Set E := {z : E | ιH z ∈ C}
    let ρ : M → E := fun p ↦ πH ((φ₀ (f p))⁻¹ • f p)
    ∃ s : E → M,
      (∀ z ∈ UΩ, s z ∈ connectedComponent p₀) ∧
      (∀ z ∈ UΩ, ρ (s z) = z) ∧
      (∀ p ∈ connectedComponent p₀, s (ρ p) = p) ∧
      ContinuousOn s UΩ ∧
      ContMDiffOn 𝓘(ℝ, E) (𝓡 n) ∞ s UΩ ∧
      (∀ K_M : Set M, IsCompact (K_M ∩ connectedComponent p₀) →
        IsCompact (ρ '' (K_M ∩ connectedComponent p₀))) ∧
      (∃ e₀ : connectedComponent p₀ ≃ₜ UΩ,
        (∀ x : connectedComponent p₀, (e₀ x : E) = ρ x.1) ∧
        (∀ z (hz : z ∈ UΩ), s z = (e₀.symm ⟨z, hz⟩).1)) := by
  classical
  intro E ιH πH UΩ ρ
  have hφ₀_x₀ : φ₀ x₀ = 1 := hx₀.2
  have hιH_cont : Continuous ιH :=
    continuous_const.add (continuous_subtype_val.comp eH.symm.continuous)
  have hUΩ_open : IsOpen UΩ := hC.isOpen.preimage hιH_cont
  have h0_UΩ : (0 : E) ∈ UΩ := by simpa [UΩ, ιH] using hx₀.1
  have hUΩ_conv : Convex ℝ UΩ := by
    intro z₁ hz₁ z₂ hz₂ a b ha hb hab
    have hcomb : ιH (a • z₁ + b • z₂) = a • ιH z₁ + b • ιH z₂ := by
      have hx_eq : x₀ = a • x₀ + b • x₀ := by rw [← add_smul, hab, one_smul]
      simp only [ιH, map_add, map_smul, Submodule.coe_add, Submodule.coe_smul_of_tower, smul_add]
      conv_lhs => rw [hx_eq]
      abel
    change ιH (a • z₁ + b • z₂) ∈ C
    rw [hcomb]
    exact hC.convex hz₁ hz₂ ha hb hab
  have hφ₀_f_pos : ∀ p : M, 0 < φ₀ (f p) := fun p ↦
    pos_of_mem_openDualCone hC hφ₀ (hasymp.mem_cone p)
  have hιH_ρ : ∀ p : M, ιH (ρ p) = (φ₀ (f p))⁻¹ • f p := fun p ↦
    ιH_crossSectionProj hφ₀_x₀ eH
      (by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ (hφ₀_f_pos p).ne'])
  have hρ_mem : ∀ p : M, ρ p ∈ UΩ := fun p ↦ by
    change ιH (ρ p) ∈ C
    rw [hιH_ρ p]
    exact hC.smul_mem (hasymp.mem_cone p) (inv_pos.mpr (hφ₀_f_pos p))
  obtain ⟨hρ_smooth, hρ_locDiffeo⟩ := radialProj_isLocalDiffeomorph hC hS hasymp hφ₀ hφ₀_x₀ eH
  have _ : LocallyPathConnectedSpace M := ChartedSpace.locallyPathConnectedSpace E M
  have _ : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  let M₀ : Set M := connectedComponent p₀
  have hM₀_open : IsOpen M₀ := isOpen_connectedComponent
  have hM₀_closed : IsClosed M₀ := isClosed_connectedComponent
  have hM₀_pathConn : IsPathConnected M₀ := by
    rw [show M₀ = pathComponent p₀ from (pathComponent_eq_connectedComponent p₀).symm]
    exact isPathConnected_pathComponent
  have _ : PathConnectedSpace M₀ := isPathConnected_iff_pathConnectedSpace.mp hM₀_pathConn
  have _ : ContractibleSpace UΩ := hUΩ_conv.contractibleSpace ⟨0, h0_UΩ⟩
  have _ : SimplyConnectedSpace UΩ := SimplyConnectedSpace.ofContractible UΩ
  let ρ₀ : M₀ → UΩ := fun p ↦ ⟨ρ p.1, hρ_mem p.1⟩
  have hρ₀_cont : Continuous ρ₀ := (hρ_smooth.continuous.comp continuous_subtype_val).subtype_mk _
  have hval_cocomp : Tendsto (Subtype.val : M₀ → M) (cocompact M₀) (cocompact M) :=
    Filter.tendsto_def.mpr fun s hs ↦ by
      rcases Filter.mem_cocompact.mp hs with ⟨K, hK, hKs⟩
      exact Filter.mem_cocompact.mpr
        ⟨Subtype.val ⁻¹' K,
          hM₀_closed.isClosedEmbedding_subtypeVal.isProperMap.isCompact_preimage hK,
          preimage_mono hKs⟩
  have hρ₀_proper : IsProperMap ρ₀ := by
    have hf₀_prop : IsProperMap (f ∘ (Subtype.val : M₀ → M)) :=
      hasymp.isProperMap.comp hM₀_closed.isClosedEmbedding_subtypeVal.isProperMap
    have hray₀ : rayAccumulationSet (f ∘ (Subtype.val : M₀ → M)) ⊆
        {v : V | v ≠ 0 ∧ v ∈ frontier C} :=
      rayAccumulationSet_subset_frontier_of_tendsto_infDist hC hf₀_prop
        (hasymp.tendsto_infDist.comp hval_cocomp)
    rw [isProperMap_iff_isCompact_preimage]
    refine ⟨hρ₀_cont, fun K_U hK_U ↦ ?_⟩
    let S : Set M₀ := ρ₀ ⁻¹' K_U
    have hS_closed : IsClosed S := hK_U.isClosed.preimage hρ₀_cont
    by_contra hnot_comp
    have hneBot : (cocompact M₀ ⊓ 𝓟 S).NeBot :=
      Filter.inf_principal_neBot_iff.mpr fun A hA ↦ by
        rcases Filter.mem_cocompact.mp hA with ⟨C_M, hC_M, hC_sub⟩
        exact (by_contra fun he ↦ hnot_comp (hC_M.of_isClosed_subset hS_closed fun x hxS ↦
          by_contra fun hxC ↦ Set.notMem_empty x ((not_nonempty_iff_eq_empty.mp he) ▸
            ⟨hxC, hxS⟩)) : (C_Mᶜ ∩ S).Nonempty).mono (inter_subset_inter_left S hC_sub)
    let K_V : Set V := ιH '' (Subtype.val '' K_U)
    have hK_V_comp : IsCompact K_V := (hK_U.image continuous_subtype_val).image hιH_cont
    let g_norm : M₀ → V := fun x ↦ (φ₀ (f x.1))⁻¹ • f x.1
    have hg_maps : ∀ x ∈ S, g_norm x ∈ K_V := fun x hxS ↦
      ⟨ρ x.1, ⟨ρ₀ x, hxS, rfl⟩, hιH_ρ x.1⟩
    have _ : (Filter.map g_norm (cocompact M₀ ⊓ 𝓟 S)).NeBot := Filter.map_neBot (hf := hneBot)
    obtain ⟨v, hvKV, hcl⟩ := hK_V_comp.exists_clusterPt
      (f := Filter.map g_norm (cocompact M₀ ⊓ 𝓟 S))
      (Filter.le_principal_iff.mpr
        (Filter.mem_map.mpr (Filter.mem_inf_of_right (Filter.mem_principal.mpr hg_maps))))
    obtain ⟨_, ⟨⟨z', hz'⟩, _, rfl⟩, rfl⟩ := hvKV
    have hv_ray : ιH z' ∈ rayAccumulationSet (f ∘ (Subtype.val : M₀ → M)) :=
      ⟨hC.ne_zero hz', fun U hU C_M hC_M ↦ by
        obtain ⟨_, hxU, x, ⟨hxC, _⟩, rfl⟩ := hcl.nonempty_of_mem (Filter.inter_mem_inf hU
          (Filter.image_mem_map (Filter.inter_mem_inf hC_M.compl_mem_cocompact
            (mem_principal_self S))))
        exact ⟨x, hxC, (φ₀ (f x.1))⁻¹, inv_pos.mpr (hφ₀_f_pos x.1), hxU⟩⟩
    exact (hray₀ hv_ray).2.2 (by rwa [hC.isOpen.interior_eq])
  have hρ₀_locHomeo : IsLocalHomeomorph ρ₀ := by
    have h1 : IsLocalHomeomorph (ρ ∘ (Subtype.val : M₀ → M)) :=
      hρ_locDiffeo.isLocalHomeomorph.comp hM₀_open.isOpenEmbedding_subtypeVal.isLocalHomeomorph
    exact IsLocalHomeomorph.of_comp (g := Subtype.val) h1
      hUΩ_open.isOpenEmbedding_subtypeVal.isLocalHomeomorph hρ₀_cont
  have hρ₀_cov : IsCoveringMap ρ₀ := by
    rw [isCoveringMap_iff_isCoveringMapOn_univ]
    have _ : LocallyCompactSpace UΩ := hUΩ_open.locallyCompactSpace
    exact IsCoveringMapOn.of_isLocalHomeomorph_of_isCompact_preimage isOpen_univ
      (by simpa using hρ₀_locHomeo.isLocalHomeomorphOn)
      fun K _ hK ↦ hρ₀_proper.isCompact_preimage hK
  have hρ₀_inj : Injective ρ₀ := hρ₀_cov.injective
  have hρ₀_surj : Surjective ρ₀ := by
    have hclopen : IsClopen (range ρ₀) :=
      ⟨hρ₀_proper.isClosedMap.isClosed_range, hρ₀_locHomeo.isOpenMap.isOpen_range⟩
    have hne : (range ρ₀).Nonempty := ⟨ρ₀ ⟨p₀, mem_connectedComponent⟩, mem_range_self _⟩
    have _ : ConnectedSpace UΩ := inferInstance
    rw [← range_eq_univ]
    exact hclopen.eq_univ hne
  let e₀ : M₀ ≃ₜ UΩ :=
    (Equiv.ofBijective ρ₀ ⟨hρ₀_inj, hρ₀_surj⟩).toHomeomorphOfContinuousClosed
      hρ₀_cont hρ₀_proper.isClosedMap
  let s : E → M := fun z ↦ if hz : z ∈ UΩ then (e₀.symm ⟨z, hz⟩).1 else p₀
  have hs_mem : ∀ z ∈ UΩ, s z ∈ M₀ := fun z hz ↦ by
    simp only [s, hz, ↓reduceDIte]
    exact (e₀.symm ⟨z, hz⟩).2
  have hρ_s : ∀ z ∈ UΩ, ρ (s z) = z := fun z hz ↦ by
    have hs_eq : s z = (e₀.symm ⟨z, hz⟩).1 := by simp [s, hz]
    rw [hs_eq]
    exact congrArg Subtype.val (e₀.apply_symm_apply ⟨z, hz⟩)
  have hs_ρ : ∀ p ∈ M₀, s (ρ p) = p := fun p hp ↦ by
    have hmem : ρ p ∈ UΩ := hρ_mem p
    have hs_eq : s (ρ p) = (e₀.symm ⟨ρ p, hmem⟩).1 := by simp [s, hmem]
    rw [hs_eq]
    exact congrArg Subtype.val (e₀.symm_apply_apply ⟨p, hp⟩)
  have hs_contOn : ContinuousOn s UΩ := fun z hz ↦ by
    have h2 := (continuous_subtype_val.comp e₀.symm.continuous).continuousAt (x := ⟨z, hz⟩)
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    rw [Metric.continuousAt_iff] at h2
    obtain ⟨δ, hδ_pos, hδ⟩ := h2 ε hε
    refine ⟨δ, hδ_pos, fun y hy hyz ↦ ?_⟩
    simp only [s, hz, hy, ↓reduceDIte]
    exact hδ (by simpa [Subtype.dist_eq] using hyz)
  have hs_smooth : ContMDiffOn 𝓘(ℝ, E) (𝓡 n) ∞ s UΩ := fun z hz ↦ by
    let p : M := s z
    have hloc := hρ_locDiffeo p
    have hρp : ρ p = z := hρ_s z hz
    let τ : E → M := hloc.localInverse
    have hτ_sm : ContMDiffAt 𝓘(ℝ, E) (𝓡 n) ∞ τ z := hρp ▸ hloc.contMDiffAt_localInverse
    have hτ_right : ∀ᶠ y in 𝓝 z, ρ (τ y) = y := hρp ▸ hloc.localInverse_eventuallyEq_right
    have hτ_p : τ z = p := by
      have h1 : τ (ρ p) = p := hloc.localInverse_left_inv (x' := p) (hloc.localInverse_mem_target)
      rwa [hρp] at h1
    have hτ_M₀ : ∀ᶠ y in 𝓝 z, τ y ∈ M₀ :=
      (hτ_sm.continuousAt).preimage_mem_nhds (by rw [hτ_p]; exact hM₀_open.mem_nhds (hs_mem z hz))
    have heq : s =ᶠ[𝓝 z] τ := by
      filter_upwards [hUΩ_open.mem_nhds hz, hτ_right, hτ_M₀] with y hyU hρτ hτM
      have : s y = s (ρ (τ y)) := by rw [hρτ]
      rw [this, hs_ρ (τ y) hτM]
    exact (hτ_sm.congr_of_eventuallyEq heq).contMDiffWithinAt
  exact ⟨s, hs_mem, hρ_s, hs_ρ, hs_contOn, hs_smooth,
    fun K_M hK_M ↦ hK_M.image hρ_smooth.continuous,
    ⟨e₀, fun _ ↦ rfl, fun z hz ↦ by simp [s, hz]⟩⟩

/-- Boundary continuity and interior smoothness of the radial support potential `u`. -/
private lemma radialPotential_regularity
    {C : Set V} (hC : IsSharpConvexCone C) {f : M → V} {ν : M → StrongDual ℝ V} {lam : ℝ}
    (hS : IsHyperbolicAffineSphere n f ν lam) (hasymp : IsAsymptoticToCone C f)
    {φ₀ : StrongDual ℝ V} (hφ₀ : φ₀ ∈ openDualCone C)
    {x₀ : V} (hx₀ : x₀ ∈ coneCrossSection C φ₀)
    (eH : LinearMap.ker φ₀.toLinearMap ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    {p₀ : M} {s : EuclideanSpace ℝ (Fin n) → M}
    (e₀ : connectedComponent p₀ ≃ₜ {z : EuclideanSpace ℝ (Fin n) | x₀ + (eH.symm z : V) ∈ C})
    (he₀_symm : ∀ z (hz : x₀ + (eH.symm z : V) ∈ C), s z = (e₀.symm ⟨z, hz⟩).1)
    (hρ_s : ∀ z, x₀ + (eH.symm z : V) ∈ C →
      crossSectionProj hx₀.2 eH ((φ₀ (f (s z)))⁻¹ • f (s z)) = z)
    (hs_smooth : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡 n) ∞ s
      {z : EuclideanSpace ℝ (Fin n) | x₀ + (eH.symm z : V) ∈ C}) :
    let E := EuclideanSpace ℝ (Fin n)
    let ιH : E → V := fun z ↦ x₀ + (eH.symm z : V)
    let UΩ : Set E := {z : E | ιH z ∈ C}
    ∃ u : E → ℝ,
      ContinuousOn u (closure UΩ) ∧
      ContDiffOn ℝ ∞ u UΩ ∧
      (∀ z ∈ UΩ, u z < 0) ∧
      (∀ z ∈ frontier UΩ, u z = 0) ∧
      (∀ z ∈ UΩ, f (s z) = (-u z)⁻¹ • ιH z) := by
  classical
  intro E ιH UΩ
  have hιH_cont : Continuous ιH :=
    continuous_const.add (continuous_subtype_val.comp eH.symm.continuous)
  have hUΩ_open : IsOpen UΩ := hC.isOpen.preimage hιH_cont
  have hφ₀_f_pos : ∀ p : M, 0 < φ₀ (f p) := fun p ↦
    pos_of_mem_openDualCone hC hφ₀ (hasymp.mem_cone p)
  have hφ₀f_smooth : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun p ↦ φ₀ (f p)) :=
    (φ₀.contDiff.contMDiff (n := ∞)).comp hS.contMDiff_imm
  have hinv_smooth : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun p ↦ (φ₀ (f p))⁻¹) :=
    hφ₀f_smooth.inv₀ fun p ↦ (hφ₀_f_pos p).ne'
  let u : E → ℝ := fun z ↦ if z ∈ UΩ then -(φ₀ (f (s z)))⁻¹ else 0
  have hu_neg : ∀ z ∈ UΩ, u z < 0 := fun z hz ↦ by
    simp only [u, hz, ↓reduceIte, Left.neg_neg_iff]
    exact inv_pos.mpr (hφ₀_f_pos (s z))
  have hu_fr : ∀ z ∈ frontier UΩ, u z = 0 := fun z hz ↦ by
    have hnot : z ∉ UΩ := fun hmem ↦ hz.2 (by rwa [hUΩ_open.interior_eq])
    simp [u, hnot]
  have hf_s : ∀ z ∈ UΩ, f (s z) = (-u z)⁻¹ • ιH z := fun z hz ↦ by
    simp only [u, hz, ↓reduceIte, neg_neg, inv_inv]
    have h1 := ιH_crossSectionProj hx₀.2 eH
      (v := (φ₀ (f (s z)))⁻¹ • f (s z))
      (by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ (hφ₀_f_pos (s z)).ne'])
    rw [hρ_s z hz] at h1
    change f (s z) = φ₀ (f (s z)) • (x₀ + (eH.symm z : V))
    rw [h1, smul_inv_smul₀ (hφ₀_f_pos (s z)).ne']
  have hu_smooth : ContDiffOn ℝ ∞ u UΩ := by
    have h1 : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun z ↦ -(φ₀ (f (s z)))⁻¹) UΩ :=
      (contDiff_neg.contMDiff (n := ∞)).comp_contMDiffOn (hinv_smooth.comp_contMDiffOn hs_smooth)
    rw [contMDiffOn_iff_contDiffOn] at h1
    exact h1.congr fun z hz ↦ by simp [u, hz]
  have hu_contOn : ContinuousOn u (closure UΩ) := by
    obtain ⟨c₀, hc₀_pos, hc₀_bound⟩ := exists_pos_norm_le_of_mem_openDualCone hC hφ₀
    let M₀ : Set M := connectedComponent p₀
    have hM₀_closed : IsClosed M₀ := isClosed_connectedComponent
    have hval_cocomp : Tendsto (Subtype.val : M₀ → M) (cocompact M₀) (cocompact M) :=
      Filter.tendsto_def.mpr fun A hA ↦ by
        rcases Filter.mem_cocompact.mp hA with ⟨K, hK, hKA⟩
        exact Filter.mem_cocompact.mpr
          ⟨Subtype.val ⁻¹' K,
            hM₀_closed.isClosedEmbedding_subtypeVal.isProperMap.isCompact_preimage hK,
            preimage_mono hKA⟩
    have hnorm_atTop : Tendsto (fun x : M₀ ↦ ‖f x.1‖) (cocompact M₀) atTop :=
      hasymp.tendsto_norm_cocompact_atTop.comp hval_cocomp
    have hφ₀_atTop : Tendsto (fun x : M₀ ↦ φ₀ (f x.1)) (cocompact M₀) atTop :=
      tendsto_atTop_mono (fun x ↦ hc₀_bound (f x.1) (subset_closure (hasymp.mem_cone x.1)))
        (hnorm_atTop.const_mul_atTop hc₀_pos)
    intro z _
    by_cases hzU : z ∈ UΩ
    · exact (hu_smooth.continuousOn.continuousAt (hUΩ_open.mem_nhds hzU)).continuousWithinAt
    · have huz : u z = 0 := by simp [u, hzU]
      rw [Metric.continuousWithinAt_iff]
      intro ε hε
      rw [huz]
      have hev := (tendsto_inv_atTop_zero.comp hφ₀_atTop).eventually (gt_mem_nhds hε)
      rcases Filter.mem_cocompact.mp hev with ⟨K_M, hK_M, hK_sub⟩
      let K_E : Set E := Subtype.val '' (e₀ '' K_M)
      have hK_E_comp : IsCompact K_E := (hK_M.image e₀.continuous).image continuous_subtype_val
      have hz_not : z ∉ K_E := by
        rintro ⟨⟨z', hz'⟩, _, rfl⟩
        exact hzU hz'
      obtain ⟨δ, hδ_pos, hδ_sub⟩ :=
        Metric.isOpen_iff.mp hK_E_comp.isClosed.isOpen_compl z hz_not
      refine ⟨δ, hδ_pos, fun y _ hyz ↦ ?_⟩
      by_cases hyU : y ∈ UΩ
      · have hy_not_KE : y ∉ K_E := hδ_sub hyz
        have hsy_not_KM : e₀.symm ⟨y, hyU⟩ ∉ K_M := fun hmem ↦
          hy_not_KE ⟨⟨y, hyU⟩, ⟨e₀.symm ⟨y, hyU⟩, hmem, e₀.apply_symm_apply _⟩, rfl⟩
        have hlt : (φ₀ (f (e₀.symm ⟨y, hyU⟩).1))⁻¹ < ε := hK_sub hsy_not_KM
        have hpos : 0 < (φ₀ (f (e₀.symm ⟨y, hyU⟩).1))⁻¹ := inv_pos.mpr (hφ₀_f_pos _)
        have huy : u y = -(φ₀ (f (e₀.symm ⟨y, hyU⟩).1))⁻¹ := by
          simp [u, hyU, he₀_symm y hyU]
        rw [huy, Real.dist_eq, sub_zero, abs_neg, abs_of_pos hpos]
        exact hlt
      · simp [u, hyU, hε]
  exact ⟨u, hu_contOn, hu_smooth, hu_neg, hu_fr, hf_s⟩

omit [FiniteDimensional ℝ V] in
/-- Exact first-order conormal formula and second-order Hessian identity for `u`. -/
private lemma radialPotential_conormal_and_hessian
    {C : Set V} (hC : IsSharpConvexCone C) {f : M → V} {ν : M → StrongDual ℝ V} {lam : ℝ}
    (hS : IsHyperbolicAffineSphere n f ν lam)
    {φ₀ : StrongDual ℝ V} {x₀ : V} (hx₀ : φ₀ x₀ = 1)
    (eH : LinearMap.ker φ₀.toLinearMap ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    {s : EuclideanSpace ℝ (Fin n) → M} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hs_smooth : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡 n) ∞ s
      {z : EuclideanSpace ℝ (Fin n) | x₀ + (eH.symm z : V) ∈ C})
    (hu_smooth : ContDiffOn ℝ ∞ u {z : EuclideanSpace ℝ (Fin n) | x₀ + (eH.symm z : V) ∈ C})
    (hu_neg : ∀ z, x₀ + (eH.symm z : V) ∈ C → u z < 0)
    (hf_s : ∀ z, x₀ + (eH.symm z : V) ∈ C → f (s z) = (-u z)⁻¹ • (x₀ + (eH.symm z : V))) :
    let E := EuclideanSpace ℝ (Fin n)
    let πH := crossSectionProj hx₀ eH
    let UΩ : Set E := {z : E | x₀ + (eH.symm z : V) ∈ C}
    (∀ z ∈ UΩ, ∀ v : E,
      -(fderiv ℝ u z v) • f (s z) +
        (-u z) • mvfderiv (𝓡 n) f (s z) (mfderiv 𝓘(ℝ, E) (𝓡 n) s z v) = (eH.symm v : V)) ∧
    (∀ z ∈ UΩ, ∀ w : V,
      lam * ν (s z) w = φ₀ w * (-u z) - fderiv ℝ u z (πH w - φ₀ w • z)) ∧
    (∀ z ∈ UΩ, ∀ v w : E,
      fderiv ℝ (fun z' ↦ fderiv ℝ u z' v) z w =
        lam * (-u z) * inner ℝ (mfderiv 𝓘(ℝ, E) (𝓡 n) s z w) (mfderiv 𝓘(ℝ, E) (𝓡 n) s z v)) := by
  intro E πH UΩ
  let ιH : E → V := fun z ↦ x₀ + (eH.symm z : V)
  have hιH_cont : Continuous ιH :=
    continuous_const.add (continuous_subtype_val.comp eH.symm.continuous)
  have hUΩ_open : IsOpen UΩ := hC.isOpen.preimage hιH_cont
  have hu_diffAt : ∀ z ∈ UΩ, DifferentiableAt ℝ u z := fun z hz ↦
    (hu_smooth.contDiffAt (hUΩ_open.mem_nhds hz)).differentiableAt (by simp)
  have hs_mdiffAt : ∀ z ∈ UΩ, MDifferentiableAt 𝓘(ℝ, E) (𝓡 n) s z := fun z hz ↦
    ((hs_smooth z hz).contMDiffAt (hUΩ_open.mem_nhds hz)).mdifferentiableAt (by simp)
  have hdiff_F : ∀ z ∈ UΩ, ∀ v : E,
      -(fderiv ℝ u z v) • f (s z) +
        (-u z) • mvfderiv (𝓡 n) f (s z) (mfderiv 𝓘(ℝ, E) (𝓡 n) s z v) = (eH.symm v : V) := by
    intro z hz v
    let ιV : E →L[ℝ] V := (LinearMap.ker φ₀.toLinearMap).subtypeL.comp eH.symm.toContinuousLinearMap
    have heq : (fun z' ↦ (-u z') • f (s z')) =ᶠ[𝓝 z] ιH := by
      filter_upwards [hUΩ_open.mem_nhds hz] with z' hz'
      rw [hf_s z' hz', smul_inv_smul₀ (neg_pos.mpr (hu_neg z' hz')).ne']
    have hdu : HasFDerivAt (fun z' ↦ -u z') (-fderiv ℝ u z) z := (hu_diffAt z hz).hasFDerivAt.neg
    have hfs_diff : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, V) (f ∘ s) z
        ((mvfderiv (𝓡 n) f (s z)).comp (mfderiv 𝓘(ℝ, E) (𝓡 n) s z)) :=
      ((hS.contMDiff_imm.contMDiffAt (x := s z)).mdifferentiableAt (by simp)).hasMFDerivAt.comp z
        (hs_mdiffAt z hz).hasMFDerivAt
    have hfs_fderiv : HasFDerivAt (f ∘ s)
        ((mvfderiv (𝓡 n) f (s z)).comp (mfderiv 𝓘(ℝ, E) (𝓡 n) s z)) z :=
      hasMFDerivAt_iff_hasFDerivAt.mp hfs_diff
    have hprod := hdu.smul hfs_fderiv
    have hιH_fderiv : HasFDerivAt ιH ιV z := ιV.hasFDerivAt.const_add x₀
    have huniq := (hprod.congr_of_eventuallyEq heq.symm).unique hιH_fderiv
    have happ := congrArg (fun L : E →L[ℝ] V ↦ L v) huniq
    simp only [add_apply, ContinuousLinearMap.smulRight_apply,
      neg_apply, ContinuousLinearMap.comp_apply,
      Function.comp_apply, ιV, Submodule.coe_subtypeL, Submodule.coe_subtype,
      ContinuousLinearEquiv.coe_coe] at happ
    rw [add_comm] at happ
    exact happ
  have hconormal_ker : ∀ z ∈ UΩ, ∀ v : E,
      fderiv ℝ u z v = -lam * ν (s z) (eH.symm v : V) := fun z hz v ↦ by
    have h1 := congrArg (ν (s z)) (hdiff_F z hz v)
    rw [map_add, map_smul, map_smul, hS.conormal_imm (s z), hS.conormal_mvfderiv,
      smul_eq_mul, smul_eq_mul, mul_zero, add_zero] at h1
    have hlam_ne : lam ≠ 0 := hS.lam_pos.ne'
    have h2 := congrArg (lam * ·) h1
    simp only [neg_mul] at h2 ⊢
    field_simp [hlam_ne] at h2 ⊢
    linarith
  have hconormal_full : ∀ z ∈ UΩ, ∀ w : V,
      lam * ν (s z) w = φ₀ w * (-u z) - fderiv ℝ u z (πH w - φ₀ w • z) := fun z hz w ↦ by
    have hw_eq : w = φ₀ w • ιH z + (eH.symm (πH w - φ₀ w • z) : V) := by
      rw [map_sub, map_smul, Submodule.coe_sub, Submodule.coe_smul_of_tower]
      dsimp only [ιH]
      rw [smul_add]
      conv_lhs => rw [vec_decomp_crossSectionProj hx₀ eH w]
      abel
    have hν_ιH : lam * ν (s z) (ιH z) = -u z := by
      have h1 : ιH z = (-u z) • f (s z) := by
        rw [hf_s z hz, smul_inv_smul₀ (neg_pos.mpr (hu_neg z hz)).ne']
      rw [h1, map_smul, smul_eq_mul, hS.conormal_imm (s z)]
      have hlam_ne : lam ≠ 0 := hS.lam_pos.ne'
      field_simp [hlam_ne]
    conv_lhs => rw [hw_eq]
    rw [map_add, map_smul, smul_eq_mul, mul_add, ← mul_assoc, mul_comm lam (φ₀ w), mul_assoc,
      hν_ιH, hconormal_ker z hz (πH w - φ₀ w • z)]
    ring
  have hhess : ∀ z ∈ UΩ, ∀ v w : E,
      fderiv ℝ (fun z' ↦ fderiv ℝ u z' v) z w =
        lam * (-u z) * inner ℝ (mfderiv 𝓘(ℝ, E) (𝓡 n) s z w) (mfderiv 𝓘(ℝ, E) (𝓡 n) s z v) := by
    intro z hz v w
    let eval_v : StrongDual ℝ V →L[ℝ] ℝ :=
      ContinuousLinearMap.apply ℝ ℝ (eH.symm v : V)
    have heq : (fun z' ↦ fderiv ℝ u z' v) =ᶠ[𝓝 z] (fun z' ↦ (-lam) * eval_v (ν (s z'))) := by
      filter_upwards [hUΩ_open.mem_nhds hz] with z' hz'
      exact hconormal_ker z' hz' v
    have hνs_mdiff : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, StrongDual ℝ V) (ν ∘ s) z
        ((mvfderiv (𝓡 n) ν (s z)).comp (mfderiv 𝓘(ℝ, E) (𝓡 n) s z)) :=
      ((hS.contMDiff_conormal.contMDiffAt (x := s z)).mdifferentiableAt (by simp)).hasMFDerivAt.comp
        z (hs_mdiffAt z hz).hasMFDerivAt
    let L_νs : E →L[ℝ] StrongDual ℝ V :=
      (mvfderiv (𝓡 n) ν (s z)).comp (mfderiv 𝓘(ℝ, E) (𝓡 n) s z)
    have hνs_fderiv : HasFDerivAt (ν ∘ s) L_νs z :=
      hasMFDerivAt_iff_hasFDerivAt.mp hνs_mdiff
    have hcomp : HasFDerivAt (fun z' ↦ (-lam) * eval_v (ν (s z')))
        ((-lam) • (eval_v.comp L_νs)) z :=
      (eval_v.hasFDerivAt.comp z hνs_fderiv).const_mul (-lam)
    have hfd := (hcomp.congr_of_eventuallyEq heq).fderiv
    have happ : fderiv ℝ (fun z' ↦ fderiv ℝ u z' v) z w =
        (-lam) * (mvfderiv (𝓡 n) ν (s z) (mfderiv 𝓘(ℝ, E) (𝓡 n) s z w)) (eH.symm v : V) := by
      have h1 := congrArg (fun L : E →L[ℝ] ℝ ↦ L w) hfd
      exact h1
    rw [happ, ← hdiff_F z hz v, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have hdν_f : (mvfderiv (𝓡 n) ν (s z) (mfderiv 𝓘(ℝ, E) (𝓡 n) s z w)) (f (s z)) = 0 := by
      have h := hS.dconormal_affineNormal (s z) (mfderiv 𝓘(ℝ, E) (𝓡 n) s z w)
      rw [map_smul, smul_eq_mul] at h
      exact (mul_eq_zero.mp h).resolve_left hS.lam_pos.ne'
    rw [hdν_f, mul_zero, zero_add, hS.dconormal_df]
    ring
  exact ⟨hdiff_F, hconormal_full, hhess⟩

omit [FiniteDimensional ℝ V] in
/-- Evaluating `vol` on the scaled cross-section basis together with `lam • f (s z)`. -/
private lemma vol_snoc_crossSection_eq
    (vol : AlternatingMap ℝ V ℝ (Fin (n + 1))) {lam : ℝ} {φ₀ : StrongDual ℝ V} {x₀ : V}
    (eH : LinearMap.ker φ₀.toLinearMap ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    {z : EuclideanSpace ℝ (Fin n)} {uz : ℝ} (hu_neg : uz < 0) :
    let eStd := EuclideanSpace.basisFun (Fin n) ℝ
    let wVec : Fin (n + 1) → V := Fin.snoc (fun j : Fin n ↦ (eH.symm (eStd j) : V)) x₀
    vol (Fin.snoc (fun j ↦ (-uz)⁻¹ • (eH.symm (eStd j) : V))
      (lam • ((-uz)⁻¹ • (x₀ + (eH.symm z : V))))) =
      lam * (-uz)⁻¹ ^ (n + 1) * vol wVec := by
  intro eStd wVec
  have hu_neg_pos : 0 < -uz := neg_pos.mpr hu_neg
  rw [smul_smul]
  have hιz : x₀ + (eH.symm z : V) = x₀ + ∑ j : Fin n, z j • (eH.symm (eStd j) : V) := by
    congr 1
    have hz_sum : z = ∑ j : Fin n, z j • eStd j := by
      conv_lhs => rw [← eStd.sum_repr' z]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [EuclideanSpace.basisFun_inner]
    conv_lhs => rw [hz_sum]
    simp [map_sum, map_smul]
  rw [hιz, smul_add, Finset.smul_sum]
  let γ : V →ₗ[ℝ] ℝ := vol.curryRight (fun j ↦ (-uz)⁻¹ • (eH.symm (eStd j) : V))
  have hγ_eq : ∀ w : V,
      vol (Fin.snoc (fun j ↦ (-uz)⁻¹ • (eH.symm (eStd j) : V)) w) = γ w := fun _ ↦ rfl
  rw [hγ_eq, map_add, map_sum]
  have hsum0 : ∑ j : Fin n, γ ((lam * (-uz)⁻¹) • (z j • (eH.symm (eStd j) : V))) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [smul_smul, map_smul, smul_eq_mul]
    have h0 : γ (eH.symm (eStd j) : V) = 0 := by
      have h1 : γ ((-uz)⁻¹ • (eH.symm (eStd j) : V)) = 0 := by
        rw [← hγ_eq]
        exact vol.map_eq_zero_of_eq _ (i := j.castSucc) (j := Fin.last n)
          (by simp [Fin.snoc_castSucc, Fin.snoc_last]) (Fin.castSucc_ne_last j)
      rw [map_smul, smul_eq_mul] at h1
      exact (mul_eq_zero.mp h1).resolve_left (inv_ne_zero hu_neg_pos.ne')
    rw [h0, mul_zero]
  rw [hsum0, add_zero, ← hγ_eq]
  let cVec : Fin (n + 1) → ℝ := Fin.snoc (fun _ : Fin n ↦ (-uz)⁻¹) (lam * (-uz)⁻¹)
  have hsmul_snoc : Fin.snoc (α := fun _ ↦ V)
        (fun j ↦ (-uz)⁻¹ • (eH.symm (eStd j) : V)) ((lam * (-uz)⁻¹) • x₀) =
      fun i : Fin (n + 1) ↦ cVec i • wVec i := by
    ext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [cVec, wVec]
  rw [hsmul_snoc, vol.map_smul_univ, Fin.prod_univ_castSucc]
  simp only [cVec, Fin.snoc_castSucc, Fin.snoc_last, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]
  ring

omit [FiniteDimensional ℝ V] in
/-- Volume determinant identity on the affine cross-section via Blaschke normalization. -/
private lemma radialPotential_mongeAmpere_det
    {vol : AlternatingMap ℝ V ℝ (Fin (n + 1))}
    {f : M → V} {ν : M → StrongDual ℝ V} {lam : ℝ}
    (hS : IsHyperbolicAffineSphere n f ν lam) (hB : IsBlaschkeNormalized vol f lam)
    {φ₀ : StrongDual ℝ V} {x₀ : V}
    (eH : LinearMap.ker φ₀.toLinearMap ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    {s : EuclideanSpace ℝ (Fin n) → M} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {z : EuclideanSpace ℝ (Fin n)} (hu_neg : u z < 0)
    (hf_s : f (s z) = (-u z)⁻¹ • (x₀ + (eH.symm z : V)))
    (hdiff_F : ∀ v : EuclideanSpace ℝ (Fin n),
      -(fderiv ℝ u z v) • f (s z) +
        (-u z) • mvfderiv (𝓡 n) f (s z) (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡 n) s z v) =
          (eH.symm v : V))
    (hinner_g : ∀ v w : EuclideanSpace ℝ (Fin n),
      inner ℝ (fderiv ℝ (fun z' ↦ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
        (fderiv ℝ u z')) z w) v =
        lam * (-u z) * inner ℝ
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡 n) s z w)
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡 n) s z v)) :
    let E := EuclideanSpace ℝ (Fin n)
    let g : E → E := fun z' ↦ (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ u z')
    let wVec : Fin (n + 1) → V :=
      Fin.snoc (fun j : Fin n ↦ (eH.symm (EuclideanSpace.basisFun (Fin n) ℝ j) : V)) x₀
    (fderiv ℝ g z).det = (lam ^ (n + 2) * |vol wVec| ^ 2) * (-u z)⁻¹ ^ (n + 2) := by
  intro E g wVec
  let eStd : OrthonormalBasis (Fin n) ℝ E := EuclideanSpace.basisFun (Fin n) ℝ
  have _ : FiniteDimensional ℝ (TangentSpace (𝓡 n) (s z)) :=
    inferInstanceAs (FiniteDimensional ℝ E)
  have hfin_T : Module.finrank ℝ (TangentSpace (𝓡 n) (s z)) = n := by
    change Module.finrank ℝ E = n
    exact finrank_euclideanSpace_fin
  let bT : OrthonormalBasis (Fin n) ℝ (TangentSpace (𝓡 n) (s z)) :=
    stdOrthonormalBasis ℝ (TangentSpace (𝓡 n) (s z)) |>.reindex (finCongr hfin_T)
  let L : E →ₗ[ℝ] TangentSpace (𝓡 n) (s z) := (mfderiv 𝓘(ℝ, E) (𝓡 n) s z).toLinearMap
  let A : Matrix (Fin n) (Fin n) ℝ := LinearMap.toMatrix eStd.toBasis bT.toBasis L
  have hL_repr : ∀ j : Fin n, L (eStd j) = ∑ i : Fin n, A i j • bT i := fun j ↦ by
    rw [← bT.sum_repr' (L (eStd j))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [A, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
      OrthonormalBasis.coe_toBasis_repr_apply, bT.repr_apply_apply]
  let Hmat : Matrix (Fin n) (Fin n) ℝ :=
    LinearMap.toMatrix eStd.toBasis eStd.toBasis (fderiv ℝ g z).toLinearMap
  have hHmat_eq : Hmat = (lam * (-u z)) • (Aᵀ * A) := by
    ext i j
    have hij : Hmat i j = inner ℝ (eStd i) (fderiv ℝ g z (eStd j)) := by
      simp only [Hmat, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
        OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply]
      rfl
    rw [hij, real_inner_comm, hinner_g (eStd i) (eStd j)]
    simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply, smul_eq_mul]
    congr 1
    change inner ℝ (L (eStd j)) (L (eStd i)) = ∑ k : Fin n, A k i * A k j
    rw [hL_repr j, hL_repr i, sum_inner]
    simp only [inner_sum, inner_smul_left, inner_smul_right,
      orthonormal_iff_ite.mp bT.orthonormal, RCLike.conj_to_real]
    simp [mul_comm]
  have hdet_g : (fderiv ℝ g z).det = (lam * (-u z)) ^ n * A.det ^ 2 := by
    change LinearMap.det (fderiv ℝ g z).toLinearMap = _
    rw [← LinearMap.det_toMatrix eStd.toBasis]
    change Hmat.det = _
    rw [hHmat_eq, Matrix.det_smul, Fintype.card_fin, Matrix.det_mul, Matrix.det_transpose, sq]
  let α : AlternatingMap ℝ (TangentSpace (𝓡 n) (s z)) ℝ (Fin n) :=
    ((vol.domDomCongr (finRotate (n + 1))).curryLeft (lam • f (s z))).compLinearMap
      (mvfderiv (𝓡 n) f (s z)).toLinearMap
  have hα_snoc : ∀ vT : Fin n → TangentSpace (𝓡 n) (s z),
      vol (Fin.snoc (fun j ↦ mvfderiv (𝓡 n) f (s z) (vT j)) (lam • f (s z))) = α vT := fun vT ↦ by
    rw [Fin.snoc_eq_cons_rotate]
    simp only [α, AlternatingMap.compLinearMap_apply, AlternatingMap.curryLeft_apply_apply,
      AlternatingMap.domDomCongr_apply]
    rfl
  have hvol_L : vol (Fin.snoc (fun j ↦ mvfderiv (𝓡 n) f (s z) (L (eStd j))) (lam • f (s z))) =
      A.det * vol (Fin.snoc (fun i ↦ mvfderiv (𝓡 n) f (s z) (bT i)) (lam • f (s z))) := by
    rw [hα_snoc, hα_snoc]
    have hmat : bT.toBasis.toMatrix (fun j ↦ L (eStd j)) = A := by
      ext i j
      simp [A, Basis.toMatrix_apply, LinearMap.toMatrix_apply]
    conv_lhs => rw [α.eq_smul_basis_det bT.toBasis]
    rw [smul_apply, smul_eq_mul, OrthonormalBasis.coe_toBasis, Basis.det_apply, hmat, mul_comm]
  have hu_neg_pos : 0 < -u z := neg_pos.mpr hu_neg
  have hstep1 : vol (Fin.snoc (fun j ↦ mvfderiv (𝓡 n) f (s z) (L (eStd j))) (lam • f (s z))) =
      vol (Fin.snoc (fun j ↦ (-u z)⁻¹ • (eH.symm (eStd j) : V)) (lam • f (s z))) := by
    let β : AlternatingMap ℝ V ℝ (Fin n) :=
      (vol.domDomCongr (finRotate (n + 1))).curryLeft (lam • f (s z))
    have hβ_eq : ∀ uV : Fin n → V, vol (Fin.snoc uV (lam • f (s z))) = β uV := fun uV ↦ by
      rw [Fin.snoc_eq_cons_rotate]
      simp only [β, AlternatingMap.curryLeft_apply_apply, AlternatingMap.domDomCongr_apply]
      rfl
    have hβ_zero : ∀ (uV : Fin n → V) (j : Fin n) (c : ℝ),
        β (Function.update uV j (uV j + c • (lam • f (s z)))) = β uV := fun uV j c ↦ by
      rw [β.map_update_add, β.map_update_smul, smul_eq_mul]
      have h0 : β (Function.update uV j (lam • f (s z))) = 0 := by
        rw [← hβ_eq]
        refine vol.map_eq_zero_of_eq _ (i := j.castSucc) (j := Fin.last n) ?_
          (Fin.castSucc_ne_last j)
        simp [Fin.snoc_castSucc, Fin.snoc_last]
      rw [h0, mul_zero, add_zero, Function.update_eq_self]
    have hslot : ∀ j : Fin n,
        mvfderiv (𝓡 n) f (s z) (L (eStd j)) =
          (-u z)⁻¹ • (eH.symm (eStd j) : V) +
            (fderiv ℝ u z (eStd j) * (-u z)⁻¹ * lam⁻¹) • (lam • f (s z)) := fun j ↦ by
      have h1 := hdiff_F (eStd j)
      have h2 : (-u z) • mvfderiv (𝓡 n) f (s z) (L (eStd j)) =
          (eH.symm (eStd j) : V) + (fderiv ℝ u z (eStd j)) • f (s z) := by
        change (-u z) • mvfderiv (𝓡 n) f (s z) (mfderiv 𝓘(ℝ, E) (𝓡 n) s z (eStd j)) = _
        rw [← h1]
        module
      have h3 := congrArg ((-u z)⁻¹ • ·) h2
      rw [inv_smul_smul₀ hu_neg_pos.ne', smul_add, smul_smul] at h3
      rw [h3, smul_smul]
      congr 2
      field_simp [hS.lam_pos.ne']
    rw [hβ_eq, hβ_eq]
    suffices hrec : ∀ k : ℕ, k ≤ n →
        β (fun j : Fin n ↦ if (j : ℕ) < k then
          (-u z)⁻¹ • (eH.symm (eStd j) : V)
          else mvfderiv (𝓡 n) f (s z) (L (eStd j))) =
        β (fun j : Fin n ↦ mvfderiv (𝓡 n) f (s z) (L (eStd j))) by
      simpa using (hrec n le_rfl).symm
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      let j₀ : Fin n := ⟨k, hk⟩
      let vBase : Fin n → V := fun j ↦ if (j : ℕ) < k + 1 then
        (-u z)⁻¹ • (eH.symm (eStd j) : V)
        else mvfderiv (𝓡 n) f (s z) (L (eStd j))
      have hupd : (fun j : Fin n ↦ if (j : ℕ) < k then
          (-u z)⁻¹ • (eH.symm (eStd j) : V)
          else mvfderiv (𝓡 n) f (s z) (L (eStd j))) =
          Function.update vBase j₀
            (vBase j₀ + (fderiv ℝ u z (eStd j₀) * (-u z)⁻¹ * lam⁻¹) • (lam • f (s z))) := by
        ext j
        by_cases hj : j = j₀
        · subst hj
          simp [vBase, j₀, hslot ⟨k, hk⟩]
        · rw [Function.update_of_ne hj]
          have hne : (j : ℕ) ≠ k := fun h ↦ hj (Fin.ext h)
          have hiff : ((j : ℕ) < k) ↔ ((j : ℕ) < k + 1) := by omega
          simp [vBase, hiff]
      rw [← ih (Nat.le_of_succ_le hk), hupd, hβ_zero]
  have hstep2 : vol (Fin.snoc (fun j ↦ (-u z)⁻¹ • (eH.symm (eStd j) : V)) (lam • f (s z))) =
      lam * (-u z)⁻¹ ^ (n + 1) * vol wVec := by
    rw [hf_s]
    exact vol_snoc_crossSection_eq vol eH hu_neg
  have hAdet_abs : |A.det| = lam * (-u z)⁻¹ ^ (n + 1) * |vol wVec| := by
    have h1 := congrArg abs (hvol_L.symm.trans (hstep1.trans hstep2))
    rw [abs_mul, hB (s z) bT, mul_one, abs_mul, abs_mul, abs_of_pos hS.lam_pos,
      abs_of_pos (pow_pos (inv_pos.mpr hu_neg_pos) (n + 1))] at h1
    exact h1
  have hAdet_sq : A.det ^ 2 = lam ^ 2 * (-u z)⁻¹ ^ (2 * (n + 1)) * |vol wVec| ^ 2 := by
    rw [← sq_abs, hAdet_abs]
    ring
  rw [hdet_g, hAdet_sq]
  have hu_ne : -u z ≠ 0 := hu_neg_pos.ne'
  rw [mul_pow, inv_pow, inv_pow]
  field_simp [hu_ne]
  ring

/-- Given a connected component `M₀ = connectedComponent p₀`, produces the radial section `s` and
support potential `u` with all regularity, conormal, Hessian, and Monge–Ampère properties. -/
private lemma exists_component_radial_potential
    (hdim : Module.finrank ℝ V = n + 1) {vol : AlternatingMap ℝ V ℝ (Fin (n + 1))} (hvol : vol ≠ 0)
    {C : Set V} (hC : IsSharpConvexCone C) {f : M → V} {ν : M → StrongDual ℝ V} {lam : ℝ}
    (hS : IsHyperbolicAffineSphere n f ν lam) (hB : IsBlaschkeNormalized vol f lam)
    (hasymp : IsAsymptoticToCone C f)
    {φ₀ : StrongDual ℝ V} (hφ₀ : φ₀ ∈ openDualCone C)
    {x₀ : V} (hx₀ : x₀ ∈ coneCrossSection C φ₀)
    (eH : LinearMap.ker φ₀.toLinearMap ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (p₀ : M) :
    let E := EuclideanSpace ℝ (Fin n)
    let ιH : E → V := fun z ↦ x₀ + (eH.symm z : V)
    let πH := crossSectionProj hx₀.2 eH
    let UΩ : Set E := {z : E | ιH z ∈ C}
    let ρ : M → E := fun p ↦ πH ((φ₀ (f p))⁻¹ • f p)
    let wVec : Fin (n + 1) → V :=
      Fin.snoc (fun j : Fin n ↦ (eH.symm (EuclideanSpace.basisFun (Fin n) ℝ j) : V)) x₀
    let K : ℝ := lam ^ (n + 2) * |vol wVec| ^ 2
    0 < K ∧
    ∃ (s : E → M) (u : E → ℝ),
      (∀ z ∈ UΩ, s z ∈ connectedComponent p₀) ∧
      (∀ z ∈ UΩ, ρ (s z) = z) ∧
      (∀ p ∈ connectedComponent p₀, s (ρ p) = p) ∧
      ContinuousOn s UΩ ∧
      ContinuousOn u (closure UΩ) ∧
      ContDiffOn ℝ ∞ u UΩ ∧
      (∀ z ∈ UΩ, u z < 0) ∧
      (∀ z ∈ frontier UΩ, u z = 0) ∧
      (∀ z ∈ UΩ, f (s z) = (-u z)⁻¹ • ιH z) ∧
      (∀ z ∈ UΩ, ∀ w : V,
        lam * ν (s z) w = φ₀ w * (-u z) - fderiv ℝ u z (πH w - φ₀ w • z)) ∧
      (∀ z ∈ UΩ,
        let g : E → E := fun z' ↦ (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ u z')
        DifferentiableAt ℝ g z ∧
        (∀ v w : E, inner ℝ (fderiv ℝ g z w) v = inner ℝ (fderiv ℝ g z v) w) ∧
        (∀ v : E, v ≠ 0 → 0 < inner ℝ (fderiv ℝ g z v) v) ∧
        (fderiv ℝ g z).det = K * (-u z)⁻¹ ^ (n + 2)) := by
  intro E ιH πH UΩ ρ wVec K
  have hK_pos : 0 < K := crossSection_vol_pos hdim hvol hS.lam_pos hx₀.2 eH
  obtain ⟨s, hs_mem, hρ_s, hs_ρ, hs_contOn, hs_smooth, _, e₀, _, he₀_symm⟩ :=
    radialProj_component_section hC hS hasymp hφ₀ hx₀ eH p₀
  obtain ⟨u, hu_contOn, hu_smooth, hu_neg, hu_fr, hf_s⟩ :=
    radialPotential_regularity hC hS hasymp hφ₀ hx₀ eH e₀ he₀_symm hρ_s hs_smooth
  obtain ⟨hdiff_F, hconormal_full, hhess⟩ :=
    radialPotential_conormal_and_hessian hC hS hx₀.2 eH hs_smooth hu_smooth hu_neg hf_s
  obtain ⟨hρ_smooth, _⟩ := radialProj_isLocalDiffeomorph hC hS hasymp hφ₀ hx₀.2 eH
  have hιH_cont : Continuous ιH :=
    continuous_const.add (continuous_subtype_val.comp eH.symm.continuous)
  have hUΩ_open : IsOpen UΩ := hC.isOpen.preimage hιH_cont
  have hs_mdiffAt : ∀ z ∈ UΩ, MDifferentiableAt 𝓘(ℝ, E) (𝓡 n) s z := fun z hz ↦
    ((hs_smooth z hz).contMDiffAt (hUΩ_open.mem_nhds hz)).mdifferentiableAt (by simp)
  refine ⟨hK_pos, s, u, hs_mem, hρ_s, hs_ρ, hs_contOn, hu_contOn, hu_smooth, hu_neg, hu_fr,
    hf_s, hconormal_full, fun z hz ↦ ?_⟩
  let g : E → E := fun z' ↦ (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ u z')
  have hdu_smooth : ContDiffAt ℝ ∞ (fderiv ℝ u) z :=
    (hu_smooth.contDiffAt (hUΩ_open.mem_nhds hz)).fderiv_right (by simp)
  have hg_diff : DifferentiableAt ℝ g z :=
    ((InnerProductSpace.toDual ℝ E).symm.contDiff.contDiffAt.comp z hdu_smooth).differentiableAt
      (by simp)
  have hinner_g : ∀ v w : E, inner ℝ (fderiv ℝ g z w) v =
      lam * (-u z) * inner ℝ (mfderiv 𝓘(ℝ, E) (𝓡 n) s z w) (mfderiv 𝓘(ℝ, E) (𝓡 n) s z v) := by
    intro v w
    let L_v : E →L[ℝ] ℝ := innerSL ℝ v
    have heq : (fun z' ↦ L_v (g z')) = fun z' ↦ fderiv ℝ u z' v := by
      ext z'
      simp only [L_v, innerSL_apply_apply, g]
      rw [real_inner_comm]
      exact InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := E)
    have h1 : HasFDerivAt (fun z' ↦ fderiv ℝ u z' v) (L_v.comp (fderiv ℝ g z)) z :=
      heq ▸ L_v.hasFDerivAt.comp z hg_diff.hasFDerivAt
    have h2 := congrArg (fun T : E →L[ℝ] ℝ ↦ T w) h1.fderiv
    simp only [ContinuousLinearMap.comp_apply, L_v, innerSL_apply_apply] at h2
    rw [real_inner_comm, ← h2, hhess z hz v w]
  have hds_inj : Injective (mfderiv 𝓘(ℝ, E) (𝓡 n) s z) := by
    let L_ρs : E →L[ℝ] E := (mfderiv (𝓡 n) 𝓘(ℝ, E) ρ (s z)).comp (mfderiv 𝓘(ℝ, E) (𝓡 n) s z)
    have hcomp_id : L_ρs = ContinuousLinearMap.id ℝ E := by
      have h1 : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E) (ρ ∘ s) z
          ((mfderiv (𝓡 n) 𝓘(ℝ, E) ρ (s z)).comp (mfderiv 𝓘(ℝ, E) (𝓡 n) s z)) :=
        ((hρ_smooth.contMDiffAt (x := s z)).mdifferentiableAt (by simp)).hasMFDerivAt.comp z
          (hs_mdiffAt z hz).hasMFDerivAt
      have h1f : HasFDerivAt (ρ ∘ s) L_ρs z := hasMFDerivAt_iff_hasFDerivAt.mp h1
      have heq_id : id =ᶠ[𝓝 z] ρ ∘ s := by
        filter_upwards [hUΩ_open.mem_nhds hz] with z' hz'
        exact (hρ_s z' hz').symm
      exact (h1f.congr_of_eventuallyEq heq_id).unique (hasFDerivAt_id z)
    intro v₁ v₂ hv
    have h1 : L_ρs v₁ = L_ρs v₂ := congrArg (mfderiv (𝓡 n) 𝓘(ℝ, E) ρ (s z)) hv
    rw [hcomp_id] at h1
    exact h1
  refine ⟨hg_diff, fun v w ↦ by rw [hinner_g, hinner_g, real_inner_comm], fun v hv ↦ ?_,
    radialPotential_mongeAmpere_det hS hB eH (hu_neg z hz) (hf_s z hz) (hdiff_F z hz) hinner_g⟩
  rw [hinner_g v v]
  have hXv_ne : mfderiv 𝓘(ℝ, E) (𝓡 n) s z v ≠ 0 := fun h0 ↦
    hv (hds_inj (h0.trans (map_zero (mfderiv 𝓘(ℝ, E) (𝓡 n) s z)).symm))
  exact mul_pos (mul_pos hS.lam_pos (neg_pos.mpr (hu_neg z hz)))
    (real_inner_self_pos.mpr hXv_ne)

/-- Comparison / maximum principle for two Monge–Ampère potentials with the same constant `K > 0`
vanishing on `frontier UΩ`. -/
private lemma mongeAmpere_max_principle_false {UΩ : Set (EuclideanSpace ℝ (Fin n))}
    (hUΩ_open : IsOpen UΩ) (h0_UΩ : (0 : EuclideanSpace ℝ (Fin n)) ∈ UΩ)
    (hUΩ_cl_comp : IsCompact (closure UΩ)) {K : ℝ} (hK_pos : 0 < K)
    {v₁ v₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hv₁c : ContinuousOn v₁ (closure UΩ)) (hv₂c : ContinuousOn v₂ (closure UΩ))
    (hv₁s : ContDiffOn ℝ ∞ v₁ UΩ) (hv₂s : ContDiffOn ℝ ∞ v₂ UΩ)
    (hv₁n : ∀ z ∈ UΩ, v₁ z < 0) (hv₂n : ∀ z ∈ UΩ, v₂ z < 0)
    (hv₁f : ∀ z ∈ frontier UΩ, v₁ z = 0) (hv₂f : ∀ z ∈ frontier UΩ, v₂ z = 0)
    (hg₁ : ∀ z ∈ UΩ,
      let g₁ := fun z' ↦
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm (fderiv ℝ v₁ z')
      DifferentiableAt ℝ g₁ z ∧
      (∀ a b, inner ℝ (fderiv ℝ g₁ z b) a = inner ℝ (fderiv ℝ g₁ z a) b) ∧
      (∀ a, a ≠ 0 → 0 < inner ℝ (fderiv ℝ g₁ z a) a) ∧
      (fderiv ℝ g₁ z).det = K * (-v₁ z)⁻¹ ^ (n + 2))
    (hg₂ : ∀ z ∈ UΩ,
      let g₂ := fun z' ↦
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm (fderiv ℝ v₂ z')
      DifferentiableAt ℝ g₂ z ∧
      (∀ a b, inner ℝ (fderiv ℝ g₂ z b) a = inner ℝ (fderiv ℝ g₂ z a) b) ∧
      (∀ a, a ≠ 0 → 0 < inner ℝ (fderiv ℝ g₂ z a) a) ∧
      (fderiv ℝ g₂ z).det = K * (-v₂ z)⁻¹ ^ (n + 2))
    (hlt0 : v₁ 0 < v₂ 0) : False := by
  let E := EuclideanSpace ℝ (Fin n)
  let w : E → ℝ := fun z ↦ v₂ z - v₁ z
  have hw_cont : ContinuousOn w (closure UΩ) := hv₂c.sub hv₁c
  obtain ⟨zStar, hzStar_cl, hzStar_max⟩ :=
    hUΩ_cl_comp.exists_isMaxOn ⟨0, subset_closure h0_UΩ⟩ hw_cont
  have hw_pos : 0 < w zStar :=
    lt_of_lt_of_le (sub_pos.mpr hlt0) (hzStar_max (subset_closure h0_UΩ))
  have hzStar_U : zStar ∈ UΩ := by
    by_contra hnot
    have hfr : zStar ∈ frontier UΩ := ⟨hzStar_cl, by rwa [hUΩ_open.interior_eq]⟩
    have hw0 : w zStar = 0 := by simp [w, hv₂f zStar hfr, hv₁f zStar hfr]
    linarith
  have hw_locMax : IsLocalMax w zStar := by
    filter_upwards [hUΩ_open.mem_nhds hzStar_U] with y hy
    exact hzStar_max (subset_closure hy)
  have hw_diff : ∀ y ∈ UΩ, DifferentiableAt ℝ w y := fun y hy ↦
    ((hv₂s.contDiffAt (hUΩ_open.mem_nhds hy)).differentiableAt (by simp)).sub
      ((hv₁s.contDiffAt (hUΩ_open.mem_nhds hy)).differentiableAt (by simp))
  have hw_diff2 : ∀ a : E, DifferentiableAt ℝ (fun y ↦ fderiv ℝ w y a) zStar := fun a ↦ by
    have h1 : ContDiffAt ℝ ∞ (fderiv ℝ w) zStar :=
      ((hv₂s.sub hv₁s).contDiffAt (hUΩ_open.mem_nhds hzStar_U)).fderiv_right (by simp)
    exact ((ContinuousLinearMap.apply ℝ ℝ a).contDiff.contDiffAt.comp zStar h1).differentiableAt
      (by simp)
  have hsec_nonpos : ∀ a : E, fderiv ℝ (fun y ↦ fderiv ℝ w y a) zStar a ≤ 0 :=
    fun a ↦ second_fderiv_nonpos_of_isLocalMax hUΩ_open hzStar_U hw_diff hw_diff2 hw_locMax a
  let g₁ : E → E := fun z' ↦ (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ v₁ z')
  let g₂ : E → E := fun z' ↦ (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ v₂ z')
  obtain ⟨hg₁d, hg₁sym, _, hg₁det⟩ := hg₁ zStar hzStar_U
  obtain ⟨hg₂d, hg₂sym, hg₂pos, hg₂det⟩ := hg₂ zStar hzStar_U
  have hsec_eq : ∀ a : E,
      fderiv ℝ (fun y ↦ fderiv ℝ w y a) zStar a =
        inner ℝ (fderiv ℝ g₂ zStar a) a - inner ℝ (fderiv ℝ g₁ zStar a) a := fun a ↦ by
    let L_a : E →L[ℝ] ℝ := innerSL ℝ a
    have heq : (fun y ↦ fderiv ℝ w y a) =ᶠ[𝓝 zStar]
        fun y ↦ L_a (g₂ y) - L_a (g₁ y) := by
      filter_upwards [hUΩ_open.mem_nhds hzStar_U] with y hy
      have hd₂ := (hv₂s.contDiffAt (hUΩ_open.mem_nhds hy)).differentiableAt (by simp)
      have hd₁ := (hv₁s.contDiffAt (hUΩ_open.mem_nhds hy)).differentiableAt (by simp)
      rw [show w = fun x ↦ v₂ x - v₁ x from rfl, fderiv_fun_sub hd₂ hd₁, sub_apply]
      simp only [L_a, innerSL_apply_apply, g₁, g₂]
      rw [real_inner_comm _ a, real_inner_comm _ a,
        InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := E),
        InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := E)]
    have hderiv : HasFDerivAt (fun y ↦ L_a (g₂ y) - L_a (g₁ y))
        (L_a.comp (fderiv ℝ g₂ zStar) - L_a.comp (fderiv ℝ g₁ zStar)) zStar :=
      (L_a.hasFDerivAt.comp zStar hg₂d.hasFDerivAt).sub
        (L_a.hasFDerivAt.comp zStar hg₁d.hasFDerivAt)
    have hfd := (hderiv.congr_of_eventuallyEq heq).fderiv
    have happ := congrArg (fun T : E →L[ℝ] ℝ ↦ T a) hfd
    simpa [L_a, innerSL_apply_apply, real_inner_comm] using happ
  let eStd : OrthonormalBasis (Fin n) ℝ E := EuclideanSpace.basisFun (Fin n) ℝ
  let M₁ : Matrix (Fin n) (Fin n) ℝ :=
    LinearMap.toMatrix eStd.toBasis eStd.toBasis (fderiv ℝ g₁ zStar).toLinearMap
  let M₂ : Matrix (Fin n) (Fin n) ℝ :=
    LinearMap.toMatrix eStd.toBasis eStd.toBasis (fderiv ℝ g₂ zStar).toLinearMap
  have hM_quad : ∀ (T : E →L[ℝ] E) (x : Fin n → ℝ),
      (star x) ⬝ᵥ ((LinearMap.toMatrix eStd.toBasis eStd.toBasis T.toLinearMap) *ᵥ x) =
        inner ℝ (T (WithLp.toLp 2 x)) (WithLp.toLp 2 x) := fun T x ↦ by
    have hTx : (LinearMap.toMatrix eStd.toBasis eStd.toBasis T.toLinearMap) *ᵥ x =
        (T (WithLp.toLp 2 x)).ofLp := by
      ext i
      have h1 := LinearMap.toMatrix_mulVec_repr eStd.toBasis eStd.toBasis T.toLinearMap
        (WithLp.toLp 2 x)
      have h2 := congrFun h1 i
      have hrepr : (eStd.toBasis.repr (WithLp.toLp 2 x) : Fin n → ℝ) = x := by
        ext j
        rw [OrthonormalBasis.coe_toBasis_repr_apply]
        rfl
      rw [hrepr] at h2
      rw [OrthonormalBasis.coe_toBasis_repr_apply] at h2
      exact h2
    rw [hTx, dotProduct_comm]
    exact (EuclideanSpace.inner_eq_star_dotProduct
      (WithLp.toLp 2 x) (T (WithLp.toLp 2 x))).symm.trans (real_inner_comm _ _)
  have hM_sym : ∀ (T : E →L[ℝ] E),
      (∀ a b : E, inner ℝ (T b) a = inner ℝ (T a) b) →
      (LinearMap.toMatrix eStd.toBasis eStd.toBasis T.toLinearMap).IsHermitian := fun T hsym ↦ by
    ext i j
    simp only [Matrix.conjTranspose_apply, RCLike.star_def, conj_trivial,
      LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
      OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply]
    change inner ℝ (eStd j) (T (eStd i)) = inner ℝ (eStd i) (T (eStd j))
    rw [real_inner_comm (T (eStd i)) (eStd j), hsym (eStd j) (eStd i), real_inner_comm]
  have hM₂_posDef : M₂.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨hM_sym (fderiv ℝ g₂ zStar) hg₂sym, fun x hx ↦ ?_⟩
    rw [hM_quad (fderiv ℝ g₂ zStar) x]
    exact hg₂pos (WithLp.toLp 2 x) (fun h0 ↦ hx (by simpa using congrArg WithLp.ofLp h0))
  have hM₁₂_psd : (M₁ - M₂).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨(hM_sym _ hg₁sym).sub (hM_sym _ hg₂sym), fun x ↦ ?_⟩
    rw [Matrix.sub_mulVec, dotProduct_sub, hM_quad, hM_quad]
    have hle := hsec_nonpos (WithLp.toLp 2 x)
    rw [hsec_eq (WithLp.toLp 2 x)] at hle
    linarith
  have hdet_le : M₂.det ≤ M₁.det := det_le_det_of_posDef_le hM₂_posDef hM₁₂_psd
  have hdet_M₁ : M₁.det = (fderiv ℝ g₁ zStar).det := by
    change (LinearMap.toMatrix eStd.toBasis eStd.toBasis (fderiv ℝ g₁ zStar).toLinearMap).det = _
    rw [LinearMap.det_toMatrix]
  have hdet_M₂ : M₂.det = (fderiv ℝ g₂ zStar).det := by
    change (LinearMap.toMatrix eStd.toBasis eStd.toBasis (fderiv ℝ g₂ zStar).toLinearMap).det = _
    rw [LinearMap.det_toMatrix]
  rw [hdet_M₁, hdet_M₂, hg₁det, hg₂det] at hdet_le
  have hneg_lt : -v₂ zStar < -v₁ zStar := by dsimp only [w] at hw_pos; linarith
  have hneg₂_pos : 0 < -v₂ zStar := neg_pos.mpr (hv₂n zStar hzStar_U)
  have hinv_lt : (-v₁ zStar)⁻¹ < (-v₂ zStar)⁻¹ := inv_strictAnti₀ hneg₂_pos hneg_lt
  have hpow_lt : (-v₁ zStar)⁻¹ ^ (n + 2) < (-v₂ zStar)⁻¹ ^ (n + 2) :=
    pow_lt_pow_left₀ hinv_lt (inv_nonneg.mpr (neg_pos.mpr (hv₁n zStar hzStar_U)).le)
      (Nat.succ_ne_zero _)
  have hmul_lt := mul_lt_mul_of_pos_left hpow_lt hK_pos
  linarith

/-- **Global Radial Cross-Section Diffeomorphism and Monge–Ampère Support Potential**:
Any Blaschke-normalized hyperbolic affine sphere `(f, ν, lam)` asymptotic to a sharp open convex
cone `C ⊆ V` (`dim V = n + 1`, `n ≥ 1`) is connected, radially diffeomorphic onto an affine
cross-section `U_Ω ⊆ EuclideanSpace ℝ (Fin n)`, and represented by a smooth strictly convex
support potential `u` satisfying the exact conormal, Hessian, and Monge–Ampère identities. -/
theorem exists_global_radial_potential
    (hn : 1 ≤ n) (hdim : Module.finrank ℝ V = n + 1)
    {vol : AlternatingMap ℝ V ℝ (Fin (n + 1))} (hvol : vol ≠ 0)
    {C : Set V} (hC : IsSharpConvexCone C) {f : M → V} {ν : M → StrongDual ℝ V} {lam : ℝ}
    (hS : IsHyperbolicAffineSphere n f ν lam) (hB : IsBlaschkeNormalized vol f lam)
    (hasymp : IsAsymptoticToCone C f) :
    ∃ (φ₀ : StrongDual ℝ V) (_ : φ₀ ∈ openDualCone C)
      (x₀ : V) (hx₀ : x₀ ∈ coneCrossSection C φ₀)
      (eH : LinearMap.ker φ₀.toLinearMap ≃L[ℝ] EuclideanSpace ℝ (Fin n))
      (s : EuclideanSpace ℝ (Fin n) → M) (u : EuclideanSpace ℝ (Fin n) → ℝ) (K : ℝ),
      let E := EuclideanSpace ℝ (Fin n)
      let ιH : E → V := fun z ↦ x₀ + (eH.symm z : V)
      let πH : V →L[ℝ] E :=
        eH.toContinuousLinearMap.comp
          (ContinuousLinearMap.codRestrict
            (ContinuousLinearMap.id ℝ V - φ₀.smulRight x₀)
            (LinearMap.ker φ₀.toLinearMap)
            fun v ↦ by
              have hφ₀_x₀ : φ₀ x₀ = 1 := hx₀.2
              simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
                sub_apply, ContinuousLinearMap.id_apply,
                ContinuousLinearMap.smulRight_apply, map_sub, map_smul, smul_eq_mul, hφ₀_x₀,
                mul_one, sub_self])
      let UΩ : Set E := {z : E | ιH z ∈ C}
      let ρ : M → E := fun p ↦ πH ((φ₀ (f p))⁻¹ • f p)
      let g : E → E := fun z' ↦ (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ u z')
      0 < K ∧
      (0 : E) ∈ UΩ ∧
      IsOpen UΩ ∧
      Convex ℝ UΩ ∧
      IsCompact (closure UΩ) ∧
      (∀ p : M, ρ p ∈ UΩ) ∧
      (∀ z ∈ UΩ, ρ (s z) = z) ∧
      (∀ p : M, s (ρ p) = p) ∧
      Continuous ρ ∧
      ContinuousOn s UΩ ∧
      ContinuousOn u (closure UΩ) ∧
      ContDiffOn ℝ ∞ u UΩ ∧
      (∀ z ∈ UΩ, u z < 0) ∧
      (∀ z ∈ frontier UΩ, u z = 0) ∧
      (∀ z ∈ UΩ, f (s z) = (-u z)⁻¹ • ιH z) ∧
      (∀ z ∈ UΩ, ∀ w : V,
        lam * ν (s z) w = φ₀ w * (-u z) - fderiv ℝ u z (πH w - φ₀ w • z)) ∧
      (∀ z ∈ UΩ, DifferentiableAt ℝ g z) ∧
      (∀ z ∈ UΩ, ∀ v w : E, inner ℝ (fderiv ℝ g z w) v = inner ℝ (fderiv ℝ g z v) w) ∧
      (∀ z ∈ UΩ, ∀ v : E, v ≠ 0 → 0 < inner ℝ (fderiv ℝ g z v) v) ∧
      (∀ z ∈ UΩ, (fderiv ℝ g z).det = K * (-u z)⁻¹ ^ (n + 2)) := by
  let E := EuclideanSpace ℝ (Fin n)
  obtain ⟨φ₀, hφ₀⟩ := nonempty_openDualCone hC
  obtain ⟨x₀, hx₀⟩ := hC.nonempty_coneCrossSection hφ₀
  have hφ₀_x₀ : φ₀ x₀ = 1 := hx₀.2
  have hker_dim : Module.finrank ℝ (LinearMap.ker φ₀.toLinearMap) = n := by
    have hsurj : LinearMap.range φ₀.toLinearMap = ⊤ := by
      rw [Submodule.eq_top_iff']
      intro r
      exact ⟨r • x₀, by simp [map_smul, hφ₀_x₀]⟩
    have hrn := LinearMap.finrank_range_add_finrank_ker φ₀.toLinearMap
    rw [hsurj, finrank_top, Module.finrank_self, hdim] at hrn
    omega
  have heH_dim : Module.finrank ℝ (LinearMap.ker φ₀.toLinearMap) = Module.finrank ℝ E := by
    rw [hker_dim, finrank_euclideanSpace_fin]
  let eH : LinearMap.ker φ₀.toLinearMap ≃L[ℝ] E :=
    (LinearEquiv.ofFinrankEq _ _ heH_dim).toContinuousLinearEquiv
  let ιH : E → V := fun z ↦ x₀ + (eH.symm z : V)
  let πH : V →L[ℝ] E := crossSectionProj hφ₀_x₀ eH
  let UΩ : Set E := {z : E | ιH z ∈ C}
  let ρ : M → E := fun p ↦ πH ((φ₀ (f p))⁻¹ • f p)
  have hιH_cont : Continuous ιH :=
    continuous_const.add (continuous_subtype_val.comp eH.symm.continuous)
  have hUΩ_open : IsOpen UΩ := hC.isOpen.preimage hιH_cont
  have h0_UΩ : (0 : E) ∈ UΩ := by simpa [UΩ, ιH] using hx₀.1
  have hUΩ_conv : Convex ℝ UΩ := by
    intro z₁ hz₁ z₂ hz₂ a b ha hb hab
    have hcomb : ιH (a • z₁ + b • z₂) = a • ιH z₁ + b • ιH z₂ := by
      have hx_eq : x₀ = a • x₀ + b • x₀ := by rw [← add_smul, hab, one_smul]
      simp only [ιH, map_add, map_smul, Submodule.coe_add, Submodule.coe_smul_of_tower, smul_add]
      conv_lhs => rw [hx_eq]
      abel
    change ιH (a • z₁ + b • z₂) ∈ C
    rw [hcomb]
    exact hC.convex hz₁ hz₂ ha hb hab
  have hιH_φ₀ : ∀ z : E, φ₀ (ιH z) = 1 := fun z ↦ by
    have hker : φ₀ (eH.symm z : V) = 0 := (eH.symm z).2
    simp [ιH, map_add, hφ₀_x₀, hker]
  have hUΩ_cl_comp : IsCompact (closure UΩ) := by
    have hsub : closure UΩ ⊆ πH '' closure (coneCrossSection C φ₀) := by
      intro z hz
      have hι_mem : ιH z ∈ closure (coneCrossSection C φ₀) := by
        have himg : ιH '' UΩ ⊆ coneCrossSection C φ₀ := fun _ ⟨y, hy, hEq⟩ ↦
          hEq ▸ ⟨hy, hιH_φ₀ y⟩
        exact closure_mono himg (image_closure_subset_closure_image hιH_cont ⟨z, hz, rfl⟩)
      exact ⟨ιH z, hι_mem, crossSectionProj_apply_ιH hφ₀_x₀ eH z⟩
    exact ((hC.isCompact_closure_coneCrossSection hφ₀).image πH.continuous).of_isClosed_subset
      isClosed_closure hsub
  have hM_ne : Nonempty M := by
    obtain ⟨v, hv⟩ := nonempty_frontier_diff_zero_of_isSharpConvexCone hn hdim hC
    rw [← hasymp.rayAccumulationSet_eq] at hv
    obtain ⟨p, -, -, -, -⟩ := hv.2 univ_mem isCompact_empty
    exact ⟨p⟩
  obtain ⟨p₀⟩ := hM_ne
  obtain ⟨hK_pos, s₀, u₀, hs₀_mem, hρ_s₀, hs₀_ρ, hs₀_cont, hu₀_cont, hu₀_sm, hu₀_neg, hu₀_fr,
    hf_s₀, hcon_s₀, hgrad₀⟩ :=
    exists_component_radial_potential hdim hvol hC hS hB hasymp hφ₀ hx₀ eH p₀
  have hall_conn : ∀ p : M, p ∈ connectedComponent p₀ := by
    intro p₁
    by_contra hp₁_not
    obtain ⟨_, s₁, u₁, hs₁_mem, _, _, _, hu₁_cont, hu₁_sm, hu₁_neg, hu₁_fr,
      hf_s₁, _, hgrad₁⟩ :=
      exists_component_radial_potential hdim hvol hC hS hB hasymp hφ₀ hx₀ eH p₁
    have hdisj : Disjoint (connectedComponent p₀) (connectedComponent p₁) := by
      rw [Set.disjoint_left]
      intro q hq₀ hq₁
      have hsame : connectedComponent p₀ = connectedComponent p₁ :=
        (connectedComponent_eq hq₀).trans (connectedComponent_eq hq₁).symm
      exact hp₁_not (hsame ▸ mem_connectedComponent)
    have hu_ne : u₀ 0 ≠ u₁ 0 := by
      intro heq
      have hf_eq : f (s₀ 0) = f (s₁ 0) := by
        rw [hf_s₀ 0 h0_UΩ, hf_s₁ 0 h0_UΩ, heq]
      have hs_eq : s₀ 0 = s₁ 0 := hasymp.isClosedEmbedding.injective hf_eq
      exact Set.disjoint_left.mp hdisj (hs₀_mem 0 h0_UΩ) (hs_eq ▸ hs₁_mem 0 h0_UΩ)
    rcases lt_or_gt_of_ne hu_ne with hlt | hgt
    · exact mongeAmpere_max_principle_false hUΩ_open h0_UΩ hUΩ_cl_comp hK_pos
        hu₀_cont hu₁_cont hu₀_sm hu₁_sm hu₀_neg hu₁_neg hu₀_fr hu₁_fr hgrad₀ hgrad₁ hlt
    · exact mongeAmpere_max_principle_false hUΩ_open h0_UΩ hUΩ_cl_comp hK_pos
        hu₁_cont hu₀_cont hu₁_sm hu₀_sm hu₁_neg hu₀_neg hu₁_fr hu₀_fr hgrad₁ hgrad₀ hgt
  have hρ_mem : ∀ p : M, ρ p ∈ UΩ := fun p ↦ by
    have hφp : 0 < φ₀ (f p) := pos_of_mem_openDualCone hC hφ₀ (hasymp.mem_cone p)
    have h1 : φ₀ ((φ₀ (f p))⁻¹ • f p) = 1 := by
      rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hφp.ne']
    change ιH (ρ p) ∈ C
    dsimp only [ιH, ρ, πH]
    rw [ιH_crossSectionProj hφ₀_x₀ eH h1]
    exact hC.smul_mem (hasymp.mem_cone p) (inv_pos.mpr hφp)
  have hρ_cont : Continuous ρ :=
    πH.continuous.comp
      (((φ₀.continuous.comp hS.contMDiff_imm.continuous).inv₀ fun p ↦
        (pos_of_mem_openDualCone hC hφ₀ (hasymp.mem_cone p)).ne').smul
        hS.contMDiff_imm.continuous)
  refine ⟨φ₀, hφ₀, x₀, hx₀, eH, s₀, u₀,
    lam ^ (n + 2) * |vol (Fin.snoc (fun j : Fin n ↦
      (eH.symm (EuclideanSpace.basisFun (Fin n) ℝ j) : V)) x₀)| ^ 2,
    hK_pos, h0_UΩ, hUΩ_open, hUΩ_conv, hUΩ_cl_comp, hρ_mem, hρ_s₀,
    fun p ↦ hs₀_ρ p (hall_conn p), hρ_cont, hs₀_cont, hu₀_cont, hu₀_sm, hu₀_neg, hu₀_fr,
    hf_s₀, hcon_s₀, fun z hz ↦ (hgrad₀ z hz).1, fun z hz ↦ (hgrad₀ z hz).2.1,
    fun z hz ↦ (hgrad₀ z hz).2.2.1, fun z hz ↦ (hgrad₀ z hz).2.2.2⟩

end RadialPotentialConstruction

end TauCeti
