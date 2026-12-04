module

public import PaperLib.Topology.TopologicalGroup.FourierAlgebra.PlancherelColumns
public import PaperLib.Topology.TopologicalGroup.FourierAlgebra.CenterDiagonal

import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Topology.Metrizable.Urysohn

/-!
# Surjectivity of the Plancherel Isometry and Full Plancherel Equivalence

Given a Plancherel dual realization `(X, μPl, e, π)` of a second-countable unimodular Type I
locally compact Hausdorff group `(G, μ)` over a standard Borel space `X`, this module proves that
the Plancherel linear isometry `plancherelIso hPl : Lp ℂ 2 μ →ₗᵢ[ℂ] HSSpace ... μPl` is
surjective, yielding the full Plancherel unitary equivalence
`plancherelEquiv : Lp ℂ 2 μ ≃ₗᵢ[ℂ] HSSpace hPl.isFundamentalMeasurableSeq μPl`.

## Main declarations

- `PaperLib.TopologicalGroup.PlancherelSurjective.plancherelIso_surjective`:
  surjectivity of `plancherelIso hPl`.
- `PaperLib.TopologicalGroup.PlancherelSurjective.plancherelEquiv`:
  the Plancherel unitary isomorphism `Lp ℂ 2 μ ≃ₗᵢ[ℂ] HSSpace hPl.isFundamentalMeasurableSeq μPl`,
  together with `plancherelEquiv_ccToL2`, `plancherelEquiv_leftRegularRep`,
  `plancherelEquiv_rightRegularRep`, and `plancherelEquiv_invConj`.
-/

public section

open Filter MeasureTheory Set TopologicalSpace Topology
open _root_.TopologicalGroup _root_.TopologicalGroup.Plancherel
open PaperLib.TopologicalGroup.DirectIntegralPlancherel
open PaperLib.TopologicalGroup.PlancherelUnitary
open PaperLib.TopologicalGroup.PlancherelEquiv
open PaperLib.TopologicalGroup.PlancherelColumns
open scoped CompactlySupported ComplexConjugate ENNReal InnerProductSpace NNReal Pointwise

namespace PaperLib

namespace TopologicalGroup

namespace PlancherelSurjective

universe u v w

/-! ### Part 4: Surjectivity of `plancherelIso` and `plancherelEquiv` -/

section Surjectivity

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  {μ : Measure G} [μ.IsHaarMeasure]
  {X : Type w} [MeasurableSpace X] {μPl : Measure X}
  {H : X → Type v} [∀ x, NormedAddCommGroup (H x)] [∀ x, InnerProductSpace ℂ (H x)]
  [∀ x, CompleteSpace (H x)]
  {e : ℕ → ∀ x : X, H x} {π : ∀ x : X, ContRepresentation ℂ G (H x)}

omit [T2Space G] [SecondCountableTopology G] in
/-- On any strongly continuous unitary representation `π`, integrating a nonnegative approximate
identity `(u_n)` converges strongly to the identity operator. -/
private lemma tendsto_fiberOp_approxIdentity (hPl : IsPlancherelDual μ μPl e π)
    {u : ℕ → C_c(G, ℂ)}
    (hu_int : ∀ n, ∫ g, u n g ∂μ = 1)
    (hu_norm : ∀ n, ∫ g, ‖u n g‖ ∂μ = 1)
    (hu_supp : ∀ U ∈ 𝓝 (1 : G), ∀ᶠ n in atTop, tsupport (u n : G → ℂ) ⊆ U)
    (x : X) (v : H x) :
    Tendsto (fun n ↦ hPl.fiberOp (u n) x v) atTop (𝓝 v) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hcont : ContinuousAt (fun g : G ↦ π x g v) 1 :=
    (hPl.isStronglyContinuous x v).continuousAt
  have hmem : {g : G | dist (π x g v) (π x 1 v) < ε / 2} ∈ 𝓝 (1 : G) :=
    hcont (Metric.ball_mem_nhds _ (half_pos hε))
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hu_supp _ hmem)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [dist_eq_norm]
  have h1 : hPl.fiberOp (u n) x v - v = ∫ g : G, u n g • (π x g v - v) ∂μ := by
    have hint1 : Integrable (fun g : G ↦ u n g • π x g v) μ :=
      ((u n).continuous.smul (hPl.isStronglyContinuous x v)).integrable_of_hasCompactSupport
        (u n).hasCompactSupport.smul_right
    have hint2 : Integrable (fun g : G ↦ u n g • v) μ :=
      ((u n).continuous.smul continuous_const).integrable_of_hasCompactSupport
        (u n).hasCompactSupport.smul_right
    have hv : ∫ g : G, u n g • v ∂μ = v := by
      rw [integral_smul_const, hu_int n, one_smul]
    rw [hPl.fiberOp_apply]
    conv_lhs => rhs; rw [← hv]
    rw [← integral_sub hint1 hint2]
    exact integral_congr_ae (Eventually.of_forall fun g ↦ (smul_sub _ _ _).symm)
  rw [h1]
  have hint_norm : Integrable (fun g : G ↦ ‖u n g • (π x g v - v)‖) μ := by
    have hcont' : Continuous fun g : G ↦ ‖u n g • (π x g v - v)‖ :=
      ((u n).continuous.smul ((hPl.isStronglyContinuous x v).sub continuous_const)).norm
    exact hcont'.integrable_of_hasCompactSupport (u n).hasCompactSupport.smul_right.norm
  have hint_u : Integrable (fun g : G ↦ (ε / 2) * ‖u n g‖) μ :=
    ((u n).continuous.norm.integrable_of_hasCompactSupport (u n).hasCompactSupport.norm).const_mul _
  have hle_pt (g : G) : ‖u n g • (π x g v - v)‖ ≤ (ε / 2) * ‖u n g‖ := by
    rw [norm_smul]
    by_cases hg : g ∈ tsupport (u n : G → ℂ)
    · have hlt : dist (π x g v) (π x 1 v) < ε / 2 := hN n hn hg
      rw [map_one, one_apply_eq_self, dist_eq_norm] at hlt
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right hlt.le (norm_nonneg _)
    · have h0 : u n g = 0 := image_eq_zero_of_notMem_tsupport hg
      simp [h0]
  calc ‖∫ g : G, u n g • (π x g v - v) ∂μ‖
      ≤ ∫ g : G, ‖u n g • (π x g v - v)‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ g : G, (ε / 2) * ‖u n g‖ ∂μ :=
        integral_mono_ae hint_norm hint_u (Eventually.of_forall hle_pt)
    _ = (ε / 2) * ∫ g : G, ‖u n g‖ ∂μ := integral_const_mul _ _
    _ = ε / 2 := by rw [hu_norm n, mul_one]
    _ < ε := half_lt_self hε

/-- **Surjectivity of the Plancherel isometry**: for every Plancherel dual realization
`(X, μPl, e, π)` of a second-countable unimodular Type I locally compact Hausdorff group `(G, μ)`
over a standard Borel space `X`, `plancherelIso hPl` is surjective. -/
theorem plancherelIso_surjective (hTypeI : IsTypeIGroup G) [StandardBorelSpace X]
    (hPl : IsPlancherelDual μ μPl e π) :
    Function.Surjective (plancherelIso hPl) := by
  classical
  have _ : μ.IsMulRightInvariant := isMulRightInvariant_of_unimodular μ hPl.isUnimodularGroup
  have _ : μ.IsInvInvariant := isInvInvariant_of_unimodular μ hPl.isUnimodularGroup
  have _ : SigmaFinite μPl := hPl.sigmaFinite
  let he := hPl.isFundamentalMeasurableSeq
  let heF := isFundamentalMeasurableSeq_fiberBasis.{w, v} (measurableSet_gsSupport he)
  let hsB := hsBasis he
  -- Step 1: Equivalent finite measure `ν` and reweighted Plancherel isometry `U`.
  obtain ⟨w, hw_meas, hw_bounds, hν_fin⟩ := exists_equiv_finiteMeasure μPl
  have hw_pos (x : X) : 0 < w x := (hw_bounds x).1
  let ν : Measure X := μPl.withDensity fun x ↦ ENNReal.ofReal (w x)
  have _ : IsFiniteMeasure ν := hν_fin
  have _ : CompleteSpace (DirectIntegralL2 heF ν) :=
    instCompleteSpaceDirectIntegralL2Fiber (measurableSet_gsSupport he) ν
  have _ : CompleteSpace (HSSpace he ν) := instCompleteSpaceHSSpace he ν
  have hπ_bm_ν (g : G) : IsBoundedMeasurableOpField e ν (fun x ↦ π x g) :=
    ⟨(hPl.isBoundedMeasurableOpField g).1, 1, zero_le_one, Eventually.of_forall fun x ↦ by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
      rw [one_mul, (ContRepresentation.isUnitary_iff_norm_map _).mp (hPl.isUnitary x)]⟩
  let rwIso := reweightIso he (μPl := μPl) hw_meas hw_pos
  let U : Lp ℂ 2 μ →ₗᵢ[ℂ] HSSpace he ν := rwIso.toLinearIsometry.comp (plancherelIso hPl)
  have hU_left (g : G) (ξ : Lp ℂ 2 μ) :
      U (leftRegularRep μ g ξ) = leftMulHS hPl ν g (U ξ) := by
    change rwIso (plancherelIso hPl (leftRegularRep μ g ξ)) =
      leftMulHS hPl ν g (rwIso (plancherelIso hPl ξ))
    rw [plancherelIso_leftRegularRep hPl g ξ, leftMulHS_def, leftMulHS_def]
    exact reweightIso_decomposableOp he hw_meas hw_pos _ _ _ _
  have hU_right (g : G) (ξ : Lp ℂ 2 μ) :
      U (rightRegularRep μ g ξ) = rightMulHS hPl ν g (U ξ) := by
    change rwIso (plancherelIso hPl (rightRegularRep μ g ξ)) =
      rightMulHS hPl ν g (rwIso (plancherelIso hPl ξ))
    rw [plancherelIso_rightRegularRep hPl g ξ, rightMulHS_def, rightMulHS_def]
    exact reweightIso_decomposableOp he hw_meas hw_pos _ _ _ _
  -- Step 2: Closed range `K = range U` and orthogonal projection `Q = K.starProjection`.
  let K : Submodule ℂ (HSSpace he ν) := LinearMap.range U.toLinearMap
  have hK_closed : IsClosed (K : Set (HSSpace he ν)) :=
    U.isometry.isUniformInducing.isComplete_range.isClosed
  have _ : CompleteSpace K := hK_closed.completeSpace_coe
  have _ : K.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace K
  let Q : HSSpace he ν →L[ℂ] HSSpace he ν := K.starProjection
  have hQ_norm : ‖Q‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound Q zero_le_one fun a ↦ ?_
    rw [one_mul]
    exact K.norm_starProjection_apply_le a
  have hQ_comm_of_inv (T : HSSpace he ν →L[ℂ] HSSpace he ν)
      (hKT : ∀ a ∈ K, T a ∈ K) (hKT' : ∀ a ∈ K, T.adjoint a ∈ K) :
      Q ∘L T = T ∘L Q := by
    have hproj_orth {b : HSSpace he ν} (hb : b ∈ Kᗮ) : Q b = 0 := by
      have hsub : Q b = b - (b - Q b) := (sub_sub_cancel b (Q b)).symm
      have hmem : Q b ∈ Kᗮ :=
        hsub ▸ Submodule.sub_mem _ hb (Submodule.sub_starProjection_mem_orthogonal b)
      exact inner_self_eq_zero.mp
        ((Submodule.mem_orthogonal' K _).mp hmem _ (Submodule.starProjection_apply_mem K b))
    ext a
    simp only [ContinuousLinearMap.comp_apply]
    have ha : a = Q a + (a - Q a) := (add_sub_cancel _ _).symm
    have h1 : T (Q a) ∈ K := hKT _ (Submodule.starProjection_apply_mem K a)
    have h2 : T (a - Q a) ∈ Kᗮ := by
      rw [Submodule.mem_orthogonal]
      intro b hb
      rw [← ContinuousLinearMap.adjoint_inner_left]
      exact (Submodule.mem_orthogonal K _).mp (Submodule.sub_starProjection_mem_orthogonal a)
        _ (hKT' b hb)
    conv_lhs => rw [ha]
    rw [map_add, map_add, Submodule.starProjection_eq_self_iff.mpr h1, hproj_orth h2, add_zero]
  have hQ_comm_left (g : G) : Q ∘L leftMulHS hPl ν g = leftMulHS hPl ν g ∘L Q := by
    refine hQ_comm_of_inv (leftMulHS hPl ν g) ?_ ?_
    · rintro _ ⟨ξ, rfl⟩; exact ⟨leftRegularRep μ g ξ, hU_left g ξ⟩
    · rw [leftMulHS_adjoint]
      rintro _ ⟨ξ, rfl⟩; exact ⟨leftRegularRep μ g⁻¹ ξ, hU_left g⁻¹ ξ⟩
  have hQ_comm_right (g : G) : Q ∘L rightMulHS hPl ν g = rightMulHS hPl ν g ∘L Q := by
    refine hQ_comm_of_inv (rightMulHS hPl ν g) ?_ ?_
    · rintro _ ⟨ξ, rfl⟩; exact ⟨rightRegularRep μ g ξ, hU_right g ξ⟩
    · rw [rightMulHS_adjoint]
      rintro _ ⟨ξ, rfl⟩; exact ⟨rightRegularRep μ g⁻¹ ξ, hU_right g⁻¹ ξ⟩
  -- Step 3: Diagonalize `Qij i j = colMapAdj i ∘ Q ∘ colMap j` via
  -- `mem_commutant_directIntegralRep_iff_diag`.
  have hcol_intertwine (j : ℕ) (g : G) :
      leftMulHS hPl ν g ∘L colMap he ν j =
        colMap he ν j ∘L directIntegralRep he ν π hπ_bm_ν g := by
    ext a
    refine Quotient.inductionOn a fun s ↦ ?_
    change leftMulHS hPl ν g (colMap he ν j (DirectIntegralL2.mk heF ν s.1 s.2)) =
      colMap he ν j (directIntegralRep he ν π hπ_bm_ν g (DirectIntegralL2.mk heF ν s.1 s.2))
    have hcoord_sq : IsSquareIntegrableSection (fiberBasis.{w, v} (gsSupport e)) ν
        (fun x ↦ (coordRep he π x g : _ →L[ℂ] _) (s.1 x)) :=
      (isBoundedMeasurableOpField_coordRep he ν π g (hπ_bm_ν g)).isSquareIntegrableSection_apply
        heF s.2
    rw [colMap_mk he ν j s.2 (isSquareIntegrableSection_colFiber he ν j s.2),
      leftMulHS_def, decomposableOp_mk, directIntegralRep_apply, decomposableOp_mk,
      colMap_mk he ν j hcoord_sq (isSquareIntegrableSection_colFiber he ν j hcoord_sq),
      DirectIntegralL2.mk_eq_mk_iff]
    exact Eventually.of_forall fun x ↦ by
      rw [leftMulHSFiber_colFiber, coordRep_toCLM]
  have hcolAdj_intertwine (i : ℕ) (g : G) :
      colMapAdj he ν i ∘L leftMulHS hPl ν g =
        directIntegralRep he ν π hπ_bm_ν g ∘L colMapAdj he ν i := by
    ext a
    refine ext_inner_left ℂ fun η ↦ ?_
    simp only [ContinuousLinearMap.comp_apply]
    rw [← inner_colMap_eq, ← ContinuousLinearMap.adjoint_inner_left, leftMulHS_adjoint]
    have h1 := congrFun (congrArg DFunLike.coe (hcol_intertwine i g⁻¹)) η
    simp only [ContinuousLinearMap.comp_apply] at h1
    rw [h1, inner_colMap_eq, ← ContinuousLinearMap.adjoint_inner_right]
    have hadj : (directIntegralRep he ν π hπ_bm_ν g⁻¹).adjoint =
        directIntegralRep he ν π hπ_bm_ν g := by
      rw [(isUnitary_directIntegralRep he ν π hπ_bm_ν hPl.isUnitary).adjoint_eq_inv g⁻¹, inv_inv]
    rw [hadj]
  have hQij_diag (i j : ℕ) :
      ∃ (φ : X → ℂ) (hφ : Measurable φ) (hbd : ∃ R : ℝ, 0 ≤ R ∧ ∀ᵐ x ∂ν, ‖φ x‖ ≤ R),
        colMapAdj he ν i ∘L Q ∘L colMap he ν j = diagMulOp heF ν φ hφ hbd := by
    refine (mem_commutant_directIntegralRep_iff_diag hTypeI he ν π hπ_bm_ν
      hPl.isStronglyContinuous hPl.isIrreducibleUnitary (fun x y hxy ↦ hPl.not_isUnitarilyEquiv hxy)
      (colMapAdj he ν i ∘L Q ∘L colMap he ν j)).mp ?_
    let Sgen : Set (DirectIntegralL2 heF ν →L[ℂ] DirectIntegralL2 heF ν) :=
      Set.range fun g : G ↦ (directIntegralRep he ν π hπ_bm_ν g : _ →L[ℂ] _)
    have hstar : star Sgen ⊆ Sgen :=
      (isUnitary_directIntegralRep he ν π hπ_bm_ν hPl.isUnitary).star_range_subset
    rw [← SetLike.mem_coe, VonNeumannAlgebra.coe_commutant_adjoin,
      Set.union_eq_left.mpr hstar, Set.mem_centralizer_iff]
    rintro _ ⟨g, rfl⟩
    change directIntegralRep he ν π hπ_bm_ν g ∘L (colMapAdj he ν i ∘L Q ∘L colMap he ν j) =
      (colMapAdj he ν i ∘L Q ∘L colMap he ν j) ∘L directIntegralRep he ν π hπ_bm_ν g
    calc directIntegralRep he ν π hπ_bm_ν g ∘L (colMapAdj he ν i ∘L Q ∘L colMap he ν j)
        = (directIntegralRep he ν π hπ_bm_ν g ∘L colMapAdj he ν i) ∘L Q ∘L colMap he ν j := by
            simp only [ContinuousLinearMap.comp_assoc]
      _ = (colMapAdj he ν i ∘L leftMulHS hPl ν g) ∘L Q ∘L colMap he ν j := by
            rw [hcolAdj_intertwine]
      _ = colMapAdj he ν i ∘L (leftMulHS hPl ν g ∘L Q) ∘L colMap he ν j := by
            simp only [ContinuousLinearMap.comp_assoc]
      _ = colMapAdj he ν i ∘L (Q ∘L leftMulHS hPl ν g) ∘L colMap he ν j := by
            rw [hQ_comm_left]
      _ = colMapAdj he ν i ∘L Q ∘L (leftMulHS hPl ν g ∘L colMap he ν j) := by
            simp only [ContinuousLinearMap.comp_assoc]
      _ = colMapAdj he ν i ∘L Q ∘L (colMap he ν j ∘L directIntegralRep he ν π hπ_bm_ν g) := by
            rw [hcol_intertwine]
      _ = (colMapAdj he ν i ∘L Q ∘L colMap he ν j) ∘L directIntegralRep he ν π hπ_bm_ν g := by
            simp only [ContinuousLinearMap.comp_assoc]
  choose c hc_meas hc_bd hQij_eq using hQij_diag
  -- Step 4: Construct a measurable unit section `u₀` of `FiberSpace (gsSupport e)`.
  have hex_supp (x : X) : ∃ k : ℕ, x ∈ gsSupport e k := by
    by_contra hnone
    push Not at hnone
    have _ : Nontrivial (H x) := (hPl.isIrreducibleUnitary x).1
    obtain ⟨v, hv⟩ := exists_ne (0 : H x)
    have hsum := hasSum_norm_sq_inner_gsVec he x v
    have hzero : (fun k : ℕ ↦ ‖⟪gsVec e k x, v⟫_ℂ‖ ^ 2) = 0 :=
      funext fun k ↦ by simp [gsVec_eq_zero_of_not_mem (hnone k)]
    rw [hzero] at hsum
    have h0 : ‖v‖ ^ 2 = 0 := hsum.unique hasSum_zero
    exact hv (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))
  let k₀ (x : X) : ℕ := Nat.find (hex_supp x)
  have hk₀_mem (x : X) : x ∈ gsSupport e (k₀ x) := Nat.find_spec (hex_supp x)
  have hk₀_eq_meas (n : ℕ) : MeasurableSet {x : X | k₀ x = n} := by
    have hset : {x : X | k₀ x = n} =
        gsSupport e n \ ⋃ m < n, gsSupport e m := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_iUnion, not_exists]
      constructor
      · intro h
        refine ⟨h ▸ hk₀_mem x, fun m hm hmem ↦ ?_⟩
        rw [← h] at hm
        exact Nat.find_min (hex_supp x) hm hmem
      · rintro ⟨hn, hprev⟩
        exact le_antisymm (Nat.find_min' (hex_supp x) hn)
          (le_of_not_gt fun hlt ↦ hprev (k₀ x) hlt (hk₀_mem x))
    rw [hset]
    exact (measurableSet_gsSupport he n).diff
      (MeasurableSet.iUnion fun m ↦ MeasurableSet.iUnion fun _ ↦ measurableSet_gsSupport he m)
  let u₀ (x : X) : FiberSpace.{w, v} (gsSupport e) x := fiberBasis.{w, v} (gsSupport e) (k₀ x) x
  have hu₀_norm (x : X) : ‖u₀ x‖ = 1 := by
    simp [u₀, norm_fiberBasis, hk₀_mem x]
  have hu₀_meas : IsMeasurableSection (fiberBasis.{w, v} (gsSupport e)) u₀ := fun n ↦ by
    have hval : (fun x ↦ ⟪fiberBasis.{w, v} (gsSupport e) n x, u₀ x⟫_ℂ) =
        {x : X | k₀ x = n}.indicator (fun _ ↦ (1 : ℂ)) := by
      funext x
      rw [inner_fiberBasis_left]
      simp only [u₀, fiberBasis_val_apply]
      by_cases hkn : k₀ x = n
      · rw [Set.indicator_of_mem (show x ∈ {y : X | k₀ y = n} from hkn)]
        have hmem : x ∈ gsSupport e n := hkn ▸ hk₀_mem x
        simp [hkn, hmem]
      · rw [Set.indicator_of_notMem (show x ∉ {y : X | k₀ y = n} from hkn)]
        simp [Ne.symm hkn]
    rw [hval]
    exact measurable_const.indicator (hk₀_eq_meas n)
  -- Helper: make a section `if x ∈ A then φ x • u₀ x else 0` for measurable `A` and `‖φ x‖ ≤ 1`.
  have hmkSec_sq (A : Set X) (hA : MeasurableSet A) (φ : X → ℂ) (hφ_meas : Measurable φ)
      (hφ_le : ∀ x, ‖φ x‖ ≤ 1) :
      IsSquareIntegrableSection (fiberBasis.{w, v} (gsSupport e)) ν
        (fun x ↦ if x ∈ A then φ x • u₀ x else 0) :=
    ⟨fun n ↦ by
        have h1 : (fun x ↦ ⟪fiberBasis.{w, v} (gsSupport e) n x,
            if x ∈ A then φ x • u₀ x else 0⟫_ℂ) =
            A.indicator (fun x ↦ φ x * ⟪fiberBasis.{w, v} (gsSupport e) n x, u₀ x⟫_ℂ) := by
          funext x
          by_cases hx : x ∈ A
          · simp [hx]
          · simp [hx]
        rw [h1]
        exact (hφ_meas.mul (hu₀_meas n)).indicator hA,
      (integrable_const (1 : ℝ)).mono'
        (((heF.measurable_norm fun n ↦ by
          have h1 : (fun x ↦ ⟪fiberBasis.{w, v} (gsSupport e) n x,
              if x ∈ A then φ x • u₀ x else 0⟫_ℂ) =
              A.indicator (fun x ↦ φ x * ⟪fiberBasis.{w, v} (gsSupport e) n x, u₀ x⟫_ℂ) := by
            funext x
            by_cases hx : x ∈ A
            · simp [hx]
            · simp [hx]
          rw [h1]
          exact (hφ_meas.mul (hu₀_meas n)).indicator hA).pow_const 2).aestronglyMeasurable)
        (Eventually.of_forall fun x ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          by_cases hx : x ∈ A
          · simp only [hx, ite_true, norm_smul, hu₀_norm, mul_one]
            exact pow_le_one₀ (norm_nonneg _) (hφ_le x)
          · simp [hx])⟩
  let mkSec (A : Set X) (hA : MeasurableSet A) (φ : X → ℂ) (hφ_meas : Measurable φ)
      (hφ_le : ∀ x, ‖φ x‖ ≤ 1) : DirectIntegralL2 heF ν :=
    DirectIntegralL2.mk heF ν (fun x ↦ if x ∈ A then φ x • u₀ x else 0)
      (hmkSec_sq A hA φ hφ_meas hφ_le)
  -- Step 5: Simultaneous a.e. rational-Gaussian bilinear contraction bound for `c i j x`.
  have hrat_ae (N : ℕ) (a b : Fin N → ℚ × ℚ) (t : ℚ) (ht : 0 < t) :
      ∀ᵐ x ∂ν, ‖∑ j : Fin N, ∑ i : Fin N,
          conj (ratToC (a j)) * ratToC (b i) * c i.1 j.1 x‖ ≤
        (1 / 2 : ℝ) * ((t : ℝ) * ‖∑ i : Fin N, ratToC (b i) • gsVec e i.1 x‖ ^ 2 +
          (t : ℝ)⁻¹ * ‖∑ j : Fin N, ratToC (a j) • gsVec e j.1 x‖ ^ 2) := by
    let Gx (x : X) : ℂ := ∑ j : Fin N, ∑ i : Fin N,
      conj (ratToC (a j)) * ratToC (b i) * c i.1 j.1 x
    have hGx_meas : Measurable Gx :=
      Finset.measurable_sum Finset.univ fun j _ ↦ Finset.measurable_sum Finset.univ fun i _ ↦
        measurable_const.mul (hc_meas i.1 j.1)
    let Bx (x : X) : ℝ := ∑ i : Fin N, if x ∈ gsSupport e i.1 then ‖ratToC (b i)‖ ^ 2 else 0
    let Ax (x : X) : ℝ := ∑ j : Fin N, if x ∈ gsSupport e j.1 then ‖ratToC (a j)‖ ^ 2 else 0
    have hBx_eq (x : X) : Bx x = ‖∑ i : Fin N, ratToC (b i) • gsVec e i.1 x‖ ^ 2 := by
      have horth : ∀ i ∈ (Finset.univ : Finset (Fin N)), ∀ i' ∈ Finset.univ, i ≠ i' →
          ⟪ratToC (b i) • gsVec e i.1 x, ratToC (b i') • gsVec e i'.1 x⟫_ℂ = 0 :=
        fun i _ i' _ hne ↦ by
          rw [inner_smul_left, inner_smul_right, gsVec_orthogonal (Fin.val_ne_of_ne hne),
            mul_zero, mul_zero]
      rw [norm_sum_sq_of_pairwise_inner_zero horth]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : x ∈ gsSupport e i.1
      · simp [hi, norm_smul, norm_gsVec_of_mem hi]
      · simp [hi, gsVec_eq_zero_of_not_mem hi]
    have hAx_eq (x : X) : Ax x = ‖∑ j : Fin N, ratToC (a j) • gsVec e j.1 x‖ ^ 2 := by
      have horth : ∀ j ∈ (Finset.univ : Finset (Fin N)), ∀ j' ∈ Finset.univ, j ≠ j' →
          ⟪ratToC (a j) • gsVec e j.1 x, ratToC (a j') • gsVec e j'.1 x⟫_ℂ = 0 :=
        fun j _ j' _ hne ↦ by
          rw [inner_smul_left, inner_smul_right, gsVec_orthogonal (Fin.val_ne_of_ne hne),
            mul_zero, mul_zero]
      rw [norm_sum_sq_of_pairwise_inner_zero horth]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hj : x ∈ gsSupport e j.1
      · simp [hj, norm_smul, norm_gsVec_of_mem hj]
      · simp [hj, gsVec_eq_zero_of_not_mem hj]
    have hBx_meas : Measurable Bx :=
      Finset.measurable_sum Finset.univ fun i _ ↦
        measurable_const.ite (measurableSet_gsSupport he i.1) measurable_const
    have hAx_meas : Measurable Ax :=
      Finset.measurable_sum Finset.univ fun j _ ↦
        measurable_const.ite (measurableSet_gsSupport he j.1) measurable_const
    let RHS (x : X) : ℝ := (1 / 2 : ℝ) * ((t : ℝ) * Bx x + (t : ℝ)⁻¹ * Ax x)
    have hRHS_meas : Measurable RHS :=
      measurable_const.mul ((measurable_const.mul hBx_meas).add (measurable_const.mul hAx_meas))
    let Eset : Set X := {x : X | RHS x < ‖Gx x‖}
    have hEset_meas : MeasurableSet Eset := measurableSet_lt hRHS_meas hGx_meas.norm
    -- Show `∫ x in Eset, ‖Gx x‖ ∂ν ≤ ∫ x in Eset, RHS x ∂ν`, forcing `ν Eset = 0`.
    let φ (x : X) : ℂ := if Gx x = 0 then 0 else Gx x / (‖Gx x‖ : ℂ)
    have hφ_meas : Measurable φ :=
      Measurable.ite (measurableSet_eq_fun hGx_meas measurable_const) measurable_const
        (hGx_meas.div (Complex.continuous_ofReal.measurable.comp hGx_meas.norm))
    have hφ_le (x : X) : ‖φ x‖ ≤ 1 := by
      by_cases h0 : Gx x = 0
      · simp [φ, h0]
      · simp only [φ, h0, ite_false, norm_div, Complex.norm_real,
          Real.norm_of_nonneg (norm_nonneg _)]
        rw [div_self (norm_ne_zero_iff.mpr h0)]
    have hφ_mul (x : X) : conj (φ x) * Gx x = (‖Gx x‖ : ℂ) := by
      by_cases h0 : Gx x = 0
      · simp [φ, h0]
      · simp only [φ, h0, ite_false, map_div₀, Complex.conj_ofReal, div_mul_eq_mul_div,
          Complex.conj_mul', sq]
        exact mul_div_cancel_right₀ _
          (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h0))
    let ξL := mkSec Eset hEset_meas φ hφ_meas hφ_le
    let ξR := mkSec Eset hEset_meas (fun _ ↦ 1) measurable_const (fun _ ↦ by simp)
    let lhsVec : HSSpace he ν := ∑ i : Fin N, conj (ratToC (b i)) • colMap he ν i.1 ξL
    let rhsVec : HSSpace he ν := ∑ j : Fin N, conj (ratToC (a j)) • colMap he ν j.1 ξR
    have hpair : ⟪lhsVec, Q rhsVec⟫_ℂ = ((∫ x in Eset, ‖Gx x‖ ∂ν : ℝ) : ℂ) := by
      have hterm (i j : Fin N) :
          ⟪colMap he ν i.1 ξL, Q (colMap he ν j.1 ξR)⟫_ℂ =
            ∫ x in Eset, conj (φ x) * c i.1 j.1 x ∂ν := by
        rw [inner_colMap_eq]
        change ⟪ξL, (colMapAdj he ν i.1 ∘L Q ∘L colMap he ν j.1) ξR⟫_ℂ = _
        rw [hQij_eq i.1 j.1]
        dsimp only [ξL, ξR, mkSec]
        rw [diagMulOp_mk, inner_mk_mk, ← integral_indicator hEset_meas]
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        by_cases hx : x ∈ Eset
        · simp only [hx, ite_true, Set.indicator_of_mem hx, one_smul, inner_smul_left,
            inner_smul_right, inner_self_eq_norm_sq_to_K, hu₀_norm]
          simp [mul_comm]
        · simp [hx]
      have hint_term (i j : Fin N) :
          IntegrableOn (fun x ↦ conj (φ x) * c i.1 j.1 x) Eset ν := by
        obtain ⟨R, _, hbdR⟩ := hc_bd i.1 j.1
        refine (integrableOn_const (C := R)).mono'
          ((Complex.continuous_conj.measurable.comp hφ_meas).mul
            (hc_meas i.1 j.1)).aestronglyMeasurable
          ((ae_restrict_of_ae hbdR).mono fun x hx ↦ ?_)
        rw [norm_mul, Complex.norm_conj]
        exact (mul_le_mul_of_nonneg_right (hφ_le x) (norm_nonneg _)).trans (by simpa using hx)
      calc ⟪lhsVec, Q rhsVec⟫_ℂ
          = ∑ i : Fin N, ∑ j : Fin N,
              (ratToC (b i)) * conj (ratToC (a j)) *
                ⟪colMap he ν i.1 ξL, Q (colMap he ν j.1 ξR)⟫_ℂ := by
            simp only [lhsVec, rhsVec, map_sum, map_smul, sum_inner, inner_sum,
              inner_smul_left, inner_smul_right, starRingEnd_self_apply, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
        _ = ∑ i : Fin N, ∑ j : Fin N,
              ∫ x in Eset,
                (conj (ratToC (a j)) * ratToC (b i)) * (conj (φ x) * c i.1 j.1 x) ∂ν := by
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            rw [hterm i j, ← integral_const_mul]
            refine integral_congr_ae (Eventually.of_forall fun x ↦ by ring)
        _ = ∫ x in Eset, ∑ i : Fin N, ∑ j : Fin N,
              (conj (ratToC (a j)) * ratToC (b i)) * (conj (φ x) * c i.1 j.1 x) ∂ν := by
            have h1 (i : Fin N) :
                ∑ j : Fin N, ∫ x in Eset,
                    (conj (ratToC (a j)) * ratToC (b i)) * (conj (φ x) * c i.1 j.1 x) ∂ν =
                  ∫ x in Eset, ∑ j : Fin N,
                    (conj (ratToC (a j)) * ratToC (b i)) * (conj (φ x) * c i.1 j.1 x) ∂ν :=
              (integral_finsetSum Finset.univ fun j _ ↦ (hint_term i j).const_mul _).symm
            simp_rw [h1]
            exact (integral_finsetSum Finset.univ fun i _ ↦
              integrable_finsetSum Finset.univ fun j _ ↦ (hint_term i j).const_mul _).symm
        _ = ∫ x in Eset, (‖Gx x‖ : ℂ) ∂ν := by
            refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
            dsimp only
            have h1 : ∑ i : Fin N, ∑ j : Fin N,
                (conj (ratToC (a j)) * ratToC (b i)) * (conj (φ x) * c i.1 j.1 x) =
                conj (φ x) * Gx x := by
              rw [Finset.sum_comm]
              simp only [Gx, Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
            rw [h1, hφ_mul x]
        _ = ((∫ x in Eset, ‖Gx x‖ ∂ν : ℝ) : ℂ) := integral_ofReal
    have hξL_sq := hmkSec_sq Eset hEset_meas φ hφ_meas hφ_le
    have hξR_sq := hmkSec_sq Eset hEset_meas (fun _ ↦ 1) measurable_const (fun _ ↦ by simp)
    have hnormL_sq : ‖lhsVec‖ ^ 2 ≤ ∫ x in Eset, Bx x ∂ν := by
      have horth : ∀ i ∈ (Finset.univ : Finset (Fin N)), ∀ i' ∈ Finset.univ, i ≠ i' →
          ⟪conj (ratToC (b i)) • colMap he ν i.1 ξL,
            conj (ratToC (b i')) • colMap he ν i'.1 ξL⟫_ℂ = 0 := fun i _ i' _ hne ↦ by
        rw [inner_smul_left, inner_smul_right]
        have h0 : ⟪colMap he ν i.1 ξL, colMap he ν i'.1 ξL⟫_ℂ = 0 := by
          dsimp only [ξL, mkSec]
          rw [colMap_mk he ν i.1 hξL_sq (isSquareIntegrableSection_colFiber he ν i.1 hξL_sq),
            colMap_mk he ν i'.1 hξL_sq (isSquareIntegrableSection_colFiber he ν i'.1 hξL_sq),
            inner_mk_mk]
          have hfn : ∀ x, ⟪colFiber he i.1 x (if x ∈ Eset then φ x • u₀ x else 0),
              colFiber he i'.1 x (if x ∈ Eset then φ x • u₀ x else 0)⟫_ℂ = 0 := fun x ↦ by
            simp [inner_colFiber_colFiber, Fin.val_ne_of_ne hne]
          simp [hfn]
        rw [h0, mul_zero, mul_zero]
      rw [norm_sum_sq_of_pairwise_inner_zero horth]
      have hterm_le (i : Fin N) :
          ‖conj (ratToC (b i)) • colMap he ν i.1 ξL‖ ^ 2 ≤
            ∫ x in Eset, (if x ∈ gsSupport e i.1 then ‖ratToC (b i)‖ ^ 2 else 0) ∂ν := by
        rw [norm_smul, Complex.norm_conj, mul_pow]
        dsimp only [ξL, mkSec]
        rw [colMap_mk he ν i.1 hξL_sq (isSquareIntegrableSection_colFiber he ν i.1 hξL_sq),
          norm_mk, Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _), ← integral_const_mul,
          ← integral_indicator hEset_meas]
        refine integral_mono_ae
          ((isSquareIntegrableSection_colFiber he ν i.1 hξL_sq).2.const_mul _)
          (((integrable_const (‖ratToC (b i)‖ ^ 2)).indicator
            (measurableSet_gsSupport he i.1)).indicator hEset_meas |>.congr
              (Eventually.of_forall fun x ↦ by
                by_cases hx : x ∈ Eset
                · by_cases hi : x ∈ gsSupport e i.1 <;> simp [hx, hi]
                · simp [hx]))
          (Eventually.of_forall fun x ↦ ?_)
        by_cases hx : x ∈ Eset
        · rw [Set.indicator_of_mem hx]
          have hsq : ‖colFiber he i.1 x (if x ∈ Eset then φ x • u₀ x else 0)‖ ^ 2 =
              if x ∈ gsSupport e i.1 then ‖φ x‖ ^ 2 else 0 := by
            have h1 := inner_colFiber_colFiber he i.1 i.1 x
              (if x ∈ Eset then φ x • u₀ x else 0) (if x ∈ Eset then φ x • u₀ x else 0)
            by_cases hi : x ∈ gsSupport e i.1
            · simp only [Set.indicator_of_mem hi, ite_true, inner_self_eq_norm_sq_to_K,
                hx, norm_smul, hu₀_norm, mul_one] at h1
              simp only [hi, hx, ite_true]
              exact_mod_cast h1
            · simp only [Set.indicator_of_notMem hi, inner_self_eq_zero] at h1
              simp only [hi, ite_false, h1, norm_zero, zero_pow two_ne_zero]
          dsimp only
          rw [hsq]
          by_cases hi : x ∈ gsSupport e i.1
          · simp only [hi, ite_true]
            exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (norm_nonneg _) (hφ_le x))
          · simp [hi]
        · simp [hx]
      have hint_b (i : Fin N) :
          IntegrableOn (fun x ↦ if x ∈ gsSupport e i.1 then ‖ratToC (b i)‖ ^ 2 else 0) Eset ν :=
        (integrableOn_const (C := ‖ratToC (b i)‖ ^ 2)).mono'
          (measurable_const.ite (measurableSet_gsSupport he i.1)
            measurable_const).aestronglyMeasurable
          (Eventually.of_forall fun x ↦ by
            by_cases hi : x ∈ gsSupport e i.1
            · simp [hi, Real.norm_of_nonneg (sq_nonneg _)]
            · simp [hi])
      calc ∑ i : Fin N, ‖conj (ratToC (b i)) • colMap he ν i.1 ξL‖ ^ 2
          ≤ ∑ i : Fin N, ∫ x in Eset,
              (if x ∈ gsSupport e i.1 then ‖ratToC (b i)‖ ^ 2 else 0) ∂ν :=
            Finset.sum_le_sum fun i _ ↦ hterm_le i
        _ = ∫ x in Eset, Bx x ∂ν := (integral_finsetSum Finset.univ fun i _ ↦ hint_b i).symm
    have hnormR_sq : ‖rhsVec‖ ^ 2 ≤ ∫ x in Eset, Ax x ∂ν := by
      have horth : ∀ j ∈ (Finset.univ : Finset (Fin N)), ∀ j' ∈ Finset.univ, j ≠ j' →
          ⟪conj (ratToC (a j)) • colMap he ν j.1 ξR,
            conj (ratToC (a j')) • colMap he ν j'.1 ξR⟫_ℂ = 0 := fun j _ j' _ hne ↦ by
        rw [inner_smul_left, inner_smul_right]
        have h0 : ⟪colMap he ν j.1 ξR, colMap he ν j'.1 ξR⟫_ℂ = 0 := by
          dsimp only [ξR, mkSec]
          rw [colMap_mk he ν j.1 hξR_sq (isSquareIntegrableSection_colFiber he ν j.1 hξR_sq),
            colMap_mk he ν j'.1 hξR_sq (isSquareIntegrableSection_colFiber he ν j'.1 hξR_sq),
            inner_mk_mk]
          have hfn : ∀ x, ⟪colFiber he j.1 x (if x ∈ Eset then (1 : ℂ) • u₀ x else 0),
              colFiber he j'.1 x (if x ∈ Eset then (1 : ℂ) • u₀ x else 0)⟫_ℂ = 0 := fun x ↦ by
            simp [inner_colFiber_colFiber, Fin.val_ne_of_ne hne]
          simp only [hfn, integral_zero]
        rw [h0, mul_zero, mul_zero]
      rw [norm_sum_sq_of_pairwise_inner_zero horth]
      have hterm_le (j : Fin N) :
          ‖conj (ratToC (a j)) • colMap he ν j.1 ξR‖ ^ 2 ≤
            ∫ x in Eset, (if x ∈ gsSupport e j.1 then ‖ratToC (a j)‖ ^ 2 else 0) ∂ν := by
        rw [norm_smul, Complex.norm_conj, mul_pow]
        dsimp only [ξR, mkSec]
        rw [colMap_mk he ν j.1 hξR_sq (isSquareIntegrableSection_colFiber he ν j.1 hξR_sq),
          norm_mk, Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _), ← integral_const_mul,
          ← integral_indicator hEset_meas]
        refine integral_mono_ae
          ((isSquareIntegrableSection_colFiber he ν j.1 hξR_sq).2.const_mul _)
          (((integrable_const (‖ratToC (a j)‖ ^ 2)).indicator
            (measurableSet_gsSupport he j.1)).indicator hEset_meas |>.congr
              (Eventually.of_forall fun x ↦ by
                by_cases hx : x ∈ Eset
                · by_cases hj : x ∈ gsSupport e j.1 <;> simp [hx, hj]
                · simp [hx]))
          (Eventually.of_forall fun x ↦ ?_)
        by_cases hx : x ∈ Eset
        · rw [Set.indicator_of_mem hx]
          have hsq : ‖colFiber he j.1 x (if x ∈ Eset then (1 : ℂ) • u₀ x else 0)‖ ^ 2 =
              if x ∈ gsSupport e j.1 then 1 else 0 := by
            have h1 := inner_colFiber_colFiber he j.1 j.1 x
              (if x ∈ Eset then (1 : ℂ) • u₀ x else 0)
              (if x ∈ Eset then (1 : ℂ) • u₀ x else 0)
            by_cases hj : x ∈ gsSupport e j.1
            · simp only [Set.indicator_of_mem hj, ite_true, inner_self_eq_norm_sq_to_K,
                hx, one_smul, hu₀_norm] at h1
              simp only [hj, hx, ite_true, one_smul]
              have h2 : ‖colFiber he j.1 x (u₀ x)‖ ^ 2 = (1 : ℝ) ^ 2 := by exact_mod_cast h1
              simpa using h2
            · simp only [Set.indicator_of_notMem hj, inner_self_eq_zero] at h1
              simp only [hj, ite_false, h1, norm_zero, zero_pow two_ne_zero]
          dsimp only
          rw [hsq]
          by_cases hj : x ∈ gsSupport e j.1 <;> simp [hj]
        · simp [hx]
      have hint_a (j : Fin N) :
          IntegrableOn (fun x ↦ if x ∈ gsSupport e j.1 then ‖ratToC (a j)‖ ^ 2 else 0) Eset ν :=
        (integrableOn_const (C := ‖ratToC (a j)‖ ^ 2)).mono'
          (measurable_const.ite (measurableSet_gsSupport he j.1)
            measurable_const).aestronglyMeasurable
          (Eventually.of_forall fun x ↦ by
            by_cases hj : x ∈ gsSupport e j.1
            · simp [hj, Real.norm_of_nonneg (sq_nonneg _)]
            · simp [hj])
      calc ∑ j : Fin N, ‖conj (ratToC (a j)) • colMap he ν j.1 ξR‖ ^ 2
          ≤ ∑ j : Fin N, ∫ x in Eset,
              (if x ∈ gsSupport e j.1 then ‖ratToC (a j)‖ ^ 2 else 0) ∂ν :=
            Finset.sum_le_sum fun j _ ↦ hterm_le j
        _ = ∫ x in Eset, Ax x ∂ν := (integral_finsetSum Finset.univ fun j _ ↦ hint_a j).symm
    have hint_Bx : IntegrableOn Bx Eset ν :=
      integrable_finsetSum Finset.univ fun i _ ↦
        (integrableOn_const (C := ‖ratToC (b i)‖ ^ 2)).mono'
          (measurable_const.ite (measurableSet_gsSupport he i.1)
            measurable_const).aestronglyMeasurable
          (Eventually.of_forall fun x ↦ by
            by_cases hi : x ∈ gsSupport e i.1
            · simp [hi, Real.norm_of_nonneg (sq_nonneg _)]
            · simp [hi])
    have hint_Ax : IntegrableOn Ax Eset ν :=
      integrable_finsetSum Finset.univ fun j _ ↦
        (integrableOn_const (C := ‖ratToC (a j)‖ ^ 2)).mono'
          (measurable_const.ite (measurableSet_gsSupport he j.1)
            measurable_const).aestronglyMeasurable
          (Eventually.of_forall fun x ↦ by
            by_cases hj : x ∈ gsSupport e j.1
            · simp [hj, Real.norm_of_nonneg (sq_nonneg _)]
            · simp [hj])
    have hint_Gx : IntegrableOn (fun x ↦ ‖Gx x‖) Eset ν := by
      have hG : IntegrableOn Gx Eset ν :=
        integrable_finsetSum Finset.univ fun j _ ↦ integrable_finsetSum Finset.univ fun i _ ↦ by
          obtain ⟨R, _, hbdR⟩ := hc_bd i.1 j.1
          refine (integrableOn_const (C := ‖conj (ratToC (a j)) * ratToC (b i)‖ * R)).mono'
            (measurable_const.mul (hc_meas i.1 j.1)).aestronglyMeasurable
            ((ae_restrict_of_ae hbdR).mono fun x hx ↦ ?_)
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left hx (norm_nonneg _)
      exact hG.norm
    have hint_RHS : IntegrableOn RHS Eset ν :=
      ((hint_Bx.const_mul (t : ℝ)).add (hint_Ax.const_mul (t : ℝ)⁻¹)).const_mul (1 / 2 : ℝ)
    have ht_pos : (0 : ℝ) < (t : ℝ) := Rat.cast_pos.mpr ht
    have hint_le : ∫ x in Eset, ‖Gx x‖ ∂ν ≤ ∫ x in Eset, RHS x ∂ν := by
      have hcs : ∫ x in Eset, ‖Gx x‖ ∂ν ≤ ‖lhsVec‖ * ‖rhsVec‖ := by
        have h1 : ‖⟪lhsVec, Q rhsVec⟫_ℂ‖ ≤ ‖lhsVec‖ * ‖rhsVec‖ := by
          calc ‖⟪lhsVec, Q rhsVec⟫_ℂ‖ ≤ ‖lhsVec‖ * ‖Q rhsVec‖ := norm_inner_le_norm _ _
            _ ≤ ‖lhsVec‖ * (‖Q‖ * ‖rhsVec‖) :=
                mul_le_mul_of_nonneg_left (Q.le_opNorm _) (norm_nonneg _)
            _ ≤ ‖lhsVec‖ * (1 * ‖rhsVec‖) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right hQ_norm (norm_nonneg _)) (norm_nonneg _)
            _ = ‖lhsVec‖ * ‖rhsVec‖ := by rw [one_mul]
        rw [hpair, Complex.norm_real,
          Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)] at h1
        exact h1
      have hamgm : ‖lhsVec‖ * ‖rhsVec‖ ≤
          (1 / 2 : ℝ) * ((t : ℝ) * ‖lhsVec‖ ^ 2 + (t : ℝ)⁻¹ * ‖rhsVec‖ ^ 2) := by
        have hsq : 0 ≤ (Real.sqrt (t : ℝ) * ‖lhsVec‖ - (Real.sqrt (t : ℝ))⁻¹ * ‖rhsVec‖) ^ 2 :=
          sq_nonneg _
        have hexp : (Real.sqrt (t : ℝ) * ‖lhsVec‖ - (Real.sqrt (t : ℝ))⁻¹ * ‖rhsVec‖) ^ 2 =
            (t : ℝ) * ‖lhsVec‖ ^ 2 + (t : ℝ)⁻¹ * ‖rhsVec‖ ^ 2 - 2 * (‖lhsVec‖ * ‖rhsVec‖) := by
          have hmul : Real.sqrt (t : ℝ) * (Real.sqrt (t : ℝ))⁻¹ = 1 :=
            mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr ht_pos)
          calc (Real.sqrt (t : ℝ) * ‖lhsVec‖ - (Real.sqrt (t : ℝ))⁻¹ * ‖rhsVec‖) ^ 2
              = (Real.sqrt (t : ℝ)) ^ 2 * ‖lhsVec‖ ^ 2 +
                  ((Real.sqrt (t : ℝ)) ^ 2)⁻¹ * ‖rhsVec‖ ^ 2 -
                  2 * ((Real.sqrt (t : ℝ) * (Real.sqrt (t : ℝ))⁻¹) * (‖lhsVec‖ * ‖rhsVec‖)) := by
                ring
            _ = (t : ℝ) * ‖lhsVec‖ ^ 2 + (t : ℝ)⁻¹ * ‖rhsVec‖ ^ 2 -
                  2 * (‖lhsVec‖ * ‖rhsVec‖) := by
                rw [Real.sq_sqrt ht_pos.le, hmul, one_mul]
        linarith
      calc ∫ x in Eset, ‖Gx x‖ ∂ν
          ≤ (1 / 2 : ℝ) * ((t : ℝ) * ‖lhsVec‖ ^ 2 + (t : ℝ)⁻¹ * ‖rhsVec‖ ^ 2) := hcs.trans hamgm
        _ ≤ (1 / 2 : ℝ) * ((t : ℝ) * (∫ x in Eset, Bx x ∂ν) +
              (t : ℝ)⁻¹ * (∫ x in Eset, Ax x ∂ν)) := by
            gcongr
        _ = ∫ x in Eset, RHS x ∂ν := by
            simp only [RHS]
            rw [integral_const_mul, integral_add (hint_Bx.const_mul _) (hint_Ax.const_mul _),
              integral_const_mul, integral_const_mul]
    have hdiff_int : ∫ x in Eset, (‖Gx x‖ - RHS x) ∂ν ≤ 0 := by
      rw [integral_sub hint_Gx hint_RHS]; linarith
    have hdiff_nn : 0 ≤ᵐ[ν.restrict Eset] fun x ↦ ‖Gx x‖ - RHS x :=
      (ae_restrict_mem hEset_meas).mono fun x hx ↦ sub_nonneg.mpr (le_of_lt hx)
    have hdiff_ae0 : (fun x ↦ ‖Gx x‖ - RHS x) =ᵐ[ν.restrict Eset] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae hdiff_nn (hint_Gx.sub hint_RHS)).mp
        (le_antisymm hdiff_int (integral_nonneg_of_ae hdiff_nn))
    have hE_zero : ν Eset = 0 := by
      have hfalse : ∀ᵐ x ∂(ν.restrict Eset), False := by
        filter_upwards [ae_restrict_mem hEset_meas, hdiff_ae0] with x hx h0
        change ‖Gx x‖ - RHS x = 0 at h0
        have : RHS x < ‖Gx x‖ := hx
        linarith
      rw [ae_iff] at hfalse
      simpa [Measure.restrict_apply_univ] using hfalse
    have hae_not : ∀ᵐ x ∂ν, x ∉ Eset := by
      rw [ae_iff]
      simpa [Set.compl_ofPred] using hE_zero
    filter_upwards [hae_not] with x hx
    have hle : ‖Gx x‖ ≤ RHS x := not_lt.mp hx
    simpa only [Gx, RHS, hBx_eq x, hAx_eq x] using hle
  -- Intersect over all countable `(N, a, b, t)`.
  have hrat_all : ∀ᵐ x ∂ν, ∀ (N : ℕ) (a b : Fin N → ℚ × ℚ) (t : ℚ), 0 < t →
      ‖∑ j : Fin N, ∑ i : Fin N, conj (ratToC (a j)) * ratToC (b i) * c i.1 j.1 x‖ ≤
        (1 / 2 : ℝ) * ((t : ℝ) * ‖∑ i : Fin N, ratToC (b i) • gsVec e i.1 x‖ ^ 2 +
          (t : ℝ)⁻¹ * ‖∑ j : Fin N, ratToC (a j) • gsVec e j.1 x‖ ^ 2) := by
    rw [ae_all_iff]; intro N
    rw [ae_all_iff]; intro a
    rw [ae_all_iff]; intro b
    rw [ae_all_iff]; intro t
    rw [ae_all_iff]; intro ht
    exact hrat_ae N a b t ht
  -- Define measurable `Good` set where the rational bilinear bound holds.
  let Good : Set X := {x : X | ∀ (N : ℕ) (a b : Fin N → ℚ × ℚ) (t : ℚ), 0 < t →
      ‖∑ j : Fin N, ∑ i : Fin N, conj (ratToC (a j)) * ratToC (b i) * c i.1 j.1 x‖ ≤
        (1 / 2 : ℝ) * ((t : ℝ) * ‖∑ i : Fin N, ratToC (b i) • gsVec e i.1 x‖ ^ 2 +
          (t : ℝ)⁻¹ * ‖∑ j : Fin N, ratToC (a j) • gsVec e j.1 x‖ ^ 2)}
  have hGood_meas : MeasurableSet Good := by
    have hset : Good = ⋂ N : ℕ, ⋂ a : Fin N → ℚ × ℚ, ⋂ b : Fin N → ℚ × ℚ,
        ⋂ t : {t : ℚ // 0 < t}, {x : X |
          ‖∑ j : Fin N, ∑ i : Fin N, conj (ratToC (a j)) * ratToC (b i) * c i.1 j.1 x‖ ≤
            (1 / 2 : ℝ) * ((t.1 : ℝ) *
              (∑ i : Fin N, if x ∈ gsSupport e i.1 then ‖ratToC (b i)‖ ^ 2 else 0) +
              (t.1 : ℝ)⁻¹ *
              (∑ j : Fin N, if x ∈ gsSupport e j.1 then ‖ratToC (a j)‖ ^ 2 else 0))} := by
      ext x
      simp only [Good, Set.mem_ofPred_eq, Set.mem_iInter, Subtype.forall]
      refine forall_congr' fun N ↦ forall_congr' fun a ↦ forall_congr' fun b ↦
        forall_congr' fun t ↦ forall_congr' fun _ ↦ ?_
      have h1 : ‖∑ i : Fin N, ratToC (b i) • gsVec e i.1 x‖ ^ 2 =
          ∑ i : Fin N, if x ∈ gsSupport e i.1 then ‖ratToC (b i)‖ ^ 2 else 0 := by
        have horth : ∀ i ∈ (Finset.univ : Finset (Fin N)), ∀ i' ∈ Finset.univ, i ≠ i' →
            ⟪ratToC (b i) • gsVec e i.1 x, ratToC (b i') • gsVec e i'.1 x⟫_ℂ = 0 :=
          fun i _ i' _ hne ↦ by
            rw [inner_smul_left, inner_smul_right, gsVec_orthogonal (Fin.val_ne_of_ne hne),
              mul_zero, mul_zero]
        rw [norm_sum_sq_of_pairwise_inner_zero horth]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hi : x ∈ gsSupport e i.1
        · simp [hi, norm_smul, norm_gsVec_of_mem hi]
        · simp [hi, gsVec_eq_zero_of_not_mem hi]
      have h2 : ‖∑ j : Fin N, ratToC (a j) • gsVec e j.1 x‖ ^ 2 =
          ∑ j : Fin N, if x ∈ gsSupport e j.1 then ‖ratToC (a j)‖ ^ 2 else 0 := by
        have horth : ∀ j ∈ (Finset.univ : Finset (Fin N)), ∀ j' ∈ Finset.univ, j ≠ j' →
            ⟪ratToC (a j) • gsVec e j.1 x, ratToC (a j') • gsVec e j'.1 x⟫_ℂ = 0 :=
          fun j _ j' _ hne ↦ by
            rw [inner_smul_left, inner_smul_right, gsVec_orthogonal (Fin.val_ne_of_ne hne),
              mul_zero, mul_zero]
        rw [norm_sum_sq_of_pairwise_inner_zero horth]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hj : x ∈ gsSupport e j.1
        · simp [hj, norm_smul, norm_gsVec_of_mem hj]
        · simp [hj, gsVec_eq_zero_of_not_mem hj]
      rw [h1, h2]
    rw [hset]
    refine MeasurableSet.iInter fun N ↦ MeasurableSet.iInter fun a ↦
      MeasurableSet.iInter fun b ↦ MeasurableSet.iInter fun t ↦ measurableSet_le ?_ ?_
    · exact (Finset.measurable_sum Finset.univ fun j _ ↦ Finset.measurable_sum Finset.univ fun i _ ↦
        measurable_const.mul (hc_meas i.1 j.1)).norm
    · exact measurable_const.mul ((measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦
        measurable_const.ite (measurableSet_gsSupport he i.1) measurable_const)).add
        (measurable_const.mul (Finset.measurable_sum Finset.univ fun j _ ↦
          measurable_const.ite (measurableSet_gsSupport he j.1) measurable_const)))
  have hGood_ae : ∀ᵐ x ∂ν, x ∈ Good := hrat_all
  -- Step 6: Build fiberwise contraction field `S : ∀ x, H x →L[ℂ] H x` and prove `Q = R_S`.
  have hS_ex (x : X) (hx : x ∈ Good) :
      ∃ S : H x →L[ℂ] H x, ‖S‖ ≤ 1 ∧ ∀ i j : ℕ, ⟪gsVec e j x, S (gsVec e i x)⟫_ℂ = c i j x := by
    refine exists_contraction_of_rat_bilinear_bound he x (fun i j ↦ c i j x) fun N a b ↦ ?_
    set A := ‖∑ j : Fin N, ratToC (a j) • gsVec e j.1 x‖
    set B := ‖∑ i : Fin N, ratToC (b i) • gsVec e i.1 x‖
    set L := ‖∑ j : Fin N, ∑ i : Fin N, conj (ratToC (a j)) * ratToC (b i) * c i.1 j.1 x‖
    have hA_nn : 0 ≤ A := norm_nonneg _
    have hB_nn : 0 ≤ B := norm_nonneg _
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    by_cases hB0 : B = 0
    · obtain ⟨t, ht_gt⟩ := exists_nat_gt (A ^ 2 / (2 * ε))
      let q : ℚ := (t + 1 : ℕ)
      have hq_pos : (0 : ℚ) < q := by positivity
      have h1 := hx N a b q hq_pos
      change L ≤ (1 / 2 : ℝ) * ((q : ℝ) * B ^ 2 + (q : ℝ)⁻¹ * A ^ 2) at h1
      rw [hB0, zero_pow two_ne_zero, mul_zero, zero_add] at h1
      have hq_real : (t : ℝ) + 1 = (q : ℝ) := by simp [q]
      have hq_gt : A ^ 2 / (2 * ε) < (q : ℝ) := by linarith
      have hq_rpos : (0 : ℝ) < (q : ℝ) := by positivity
      have hbound : (1 / 2 : ℝ) * ((q : ℝ)⁻¹ * A ^ 2) ≤ ε := by
        have hmul : A ^ 2 < (q : ℝ) * (2 * ε) := (div_lt_iff₀ (by positivity)).mp hq_gt
        have hdiv : (q : ℝ)⁻¹ * A ^ 2 ≤ 2 * ε := by
          rw [inv_mul_le_iff₀ hq_rpos]; linarith
        linarith
      rw [hB0, mul_zero, zero_add]
      linarith
    · have hB_pos : 0 < B := lt_of_le_of_ne hB_nn (Ne.symm hB0)
      by_cases hA0 : A = 0
      · obtain ⟨t, ht_gt⟩ := exists_nat_gt (B ^ 2 / (2 * ε))
        let q : ℚ := ((t + 1 : ℕ) : ℚ)⁻¹
        have hq_pos : (0 : ℚ) < q := by positivity
        have h1 := hx N a b q hq_pos
        change L ≤ (1 / 2 : ℝ) * ((q : ℝ) * B ^ 2 + (q : ℝ)⁻¹ * A ^ 2) at h1
        rw [hA0, zero_pow two_ne_zero, mul_zero, add_zero] at h1
        have hq_inv : (q : ℝ) = ((t : ℝ) + 1)⁻¹ := by simp [q]
        have hbound : (1 / 2 : ℝ) * ((q : ℝ) * B ^ 2) ≤ ε := by
          rw [hq_inv]
          have hmul : B ^ 2 < ((t : ℝ) + 1) * (2 * ε) := by
            have := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * ε)).mp ht_gt
            nlinarith
          have hdiv : ((t : ℝ) + 1)⁻¹ * B ^ 2 ≤ 2 * ε := by
            rw [inv_mul_le_iff₀ (by positivity)]; linarith
          linarith
        rw [hA0, zero_mul, zero_add]
        linarith
      · have hA_pos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA0)
        -- Pick rational `q` close to `A / B`.
        have hcont : ContinuousAt
            (fun r : ℝ ↦ (1 / 2 : ℝ) * (r * B ^ 2 + r⁻¹ * A ^ 2)) (A / B) := by
          have hne : A / B ≠ 0 := div_ne_zero hA_pos.ne' hB_pos.ne'
          fun_prop (disch := assumption)
        have hval : (1 / 2 : ℝ) * ((A / B) * B ^ 2 + (A / B)⁻¹ * A ^ 2) = A * B := by
          field_simp; ring
        have hnhds := Metric.continuousAt_iff.mp hcont ε hε
        obtain ⟨δ, hδ_pos, hδ⟩ := hnhds
        let lo := max 0 (A / B - δ)
        have hlo_lt : lo < A / B := max_lt (div_pos hA_pos hB_pos) (sub_lt_self _ hδ_pos)
        obtain ⟨q, hq_lo, hq_hi⟩ := exists_rat_btwn hlo_lt
        have hq_rpos : (0 : ℝ) < (q : ℝ) := lt_of_le_of_lt (le_max_left _ _) hq_lo
        have hq_pos : (0 : ℚ) < q := Rat.cast_pos.mp hq_rpos
        have hq_dist : dist (q : ℝ) (A / B) < δ := by
          rw [Real.dist_eq, abs_lt]
          have h1 : A / B - δ < (q : ℝ) := lt_of_le_of_lt (le_max_right _ _) hq_lo
          constructor <;> linarith
        have hclose := hδ hq_dist
        rw [hval, Real.dist_eq, abs_lt] at hclose
        have h1 := hx N a b q hq_pos
        change L ≤ (1 / 2 : ℝ) * ((q : ℝ) * B ^ 2 + (q : ℝ)⁻¹ * A ^ 2) at h1
        linarith
  let S (x : X) : H x →L[ℂ] H x :=
    if hx : x ∈ Good then (hS_ex x hx).choose else 0
  have hS_norm (x : X) : ‖S x‖ ≤ 1 := by
    by_cases hx : x ∈ Good
    · simp only [S, hx, dite_true]; exact (hS_ex x hx).choose_spec.1
    · simp [S, hx]
  have hS_entry (i j : ℕ) (x : X) :
      ⟪gsVec e j x, S x (gsVec e i x)⟫_ℂ = Good.indicator (c i j) x := by
    by_cases hx : x ∈ Good
    · simp only [S, hx, dite_true, Set.indicator_of_mem hx]
      exact (hS_ex x hx).choose_spec.2 i j
    · simp [S, hx]
  have hS_meas (i j : ℕ) : Measurable fun x : X ↦ ⟪gsVec e i x, S x (gsVec e j x)⟫_ℂ := by
    have heq : (fun x : X ↦ ⟪gsVec e i x, S x (gsVec e j x)⟫_ℂ) = Good.indicator (c j i) :=
      funext fun x ↦ hS_entry j i x
    rw [heq]
    exact (hc_meas j i).indicator hGood_meas
  have hS_bm : IsBoundedMeasurableOpField (fiberBasis.{w, v} (gsSupportPair e)) ν
      (fun x ↦ rightMulHSFiber he x (S x)) :=
    isBoundedMeasurableOpField_rightMulHSFiber he ν ⟨1, zero_le_one, hS_norm⟩ hS_meas
  let R_S : HSSpace he ν →L[ℂ] HSSpace he ν :=
    decomposableOp hsB ν (fun x ↦ rightMulHSFiber he x (S x)) hS_bm
  have hQ_eq_RS : Q = R_S := by
    refine op_eq_of_forall_inner_colMap he ν Q R_S fun i j η ξ ↦ ?_
    rw [inner_colMap_eq]
    change ⟪η, (colMapAdj he ν i ∘L Q ∘L colMap he ν j) ξ⟫_ℂ =
      ⟪colMap he ν i η, R_S (colMap he ν j ξ)⟫_ℂ
    rw [hQij_eq i j]
    refine Quotient.inductionOn₂ η ξ fun s t ↦ ?_
    change ⟪DirectIntegralL2.mk heF ν s.1 s.2,
        diagMulOp heF ν (c i j) (hc_meas i j) (hc_bd i j)
          (DirectIntegralL2.mk heF ν t.1 t.2)⟫_ℂ =
      ⟪colMap he ν i (DirectIntegralL2.mk heF ν s.1 s.2),
        R_S (colMap he ν j (DirectIntegralL2.mk heF ν t.1 t.2))⟫_ℂ
    rw [diagMulOp_mk, colMap_mk he ν i s.2 (isSquareIntegrableSection_colFiber he ν i s.2),
      colMap_mk he ν j t.2 (isSquareIntegrableSection_colFiber he ν j t.2),
      decomposableOp_mk, inner_mk_mk, inner_mk_mk]
    refine integral_congr_ae (hGood_ae.mono fun x hx ↦ ?_)
    dsimp only
    rw [inner_smul_right, inner_colFiber_rightMulHSFiber, hS_entry i j x,
      Set.indicator_of_mem hx, mul_comm]
  -- Step 7: Commutation of `Q = R_S` with `rightMulHS hPl ν g` and fiberwise Schur.
  have hS_comm_g (g : G) : ∀ᵐ x ∂ν, S x ∘L π x g⁻¹ = π x g⁻¹ ∘L S x := by
    have hcomp := hQ_comm_right g
    rw [hQ_eq_RS] at hcomp
    have hpair (i j : ℕ) : ∀ᵐ x ∂ν,
        ⟪gsVec e j x, (π x g⁻¹ ∘L S x) (gsVec e i x)⟫_ℂ =
          ⟪gsVec e j x, (S x ∘L π x g⁻¹) (gsVec e i x)⟫_ℂ := by
      let u0Sec := mkSec Set.univ MeasurableSet.univ (fun _ ↦ 1) measurable_const (fun _ ↦ by simp)
      have hsec : R_S (rightMulHS hPl ν g (colMap he ν j u0Sec)) =
          rightMulHS hPl ν g (R_S (colMap he ν j u0Sec)) :=
        congrFun (congrArg DFunLike.coe hcomp) (colMap he ν j u0Sec)
      have hsec' : colMapAdj he ν i (R_S (rightMulHS hPl ν g (colMap he ν j u0Sec))) =
          colMapAdj he ν i (rightMulHS hPl ν g (R_S (colMap he ν j u0Sec))) :=
        congrArg (colMapAdj he ν i) hsec
      rw [rightMulHS_def] at hsec'
      dsimp only [u0Sec, mkSec, R_S] at hsec'
      have hu0_sq := hmkSec_sq Set.univ MeasurableSet.univ (fun _ ↦ 1) measurable_const
        (fun _ ↦ by simp)
      have hcol_sq := isSquareIntegrableSection_colFiber he ν j hu0_sq
      have hrm_bm := isBoundedMeasurableOpField_rightMulHS hPl ν g
      have hL1 := hrm_bm.isSquareIntegrableSection_apply hsB hcol_sq
      have hL2 := hS_bm.isSquareIntegrableSection_apply hsB hL1
      have hR1_sq := hS_bm.isSquareIntegrableSection_apply hsB hcol_sq
      have hR2_sq := hrm_bm.isSquareIntegrableSection_apply hsB hR1_sq
      rw [colMap_mk he ν j hu0_sq hcol_sq,
        decomposableOp_mk, decomposableOp_mk, decomposableOp_mk, decomposableOp_mk,
        colMapAdj_mk he ν i hL2 (isSquareIntegrableSection_colFiberAdj he ν i hL2),
        colMapAdj_mk he ν i hR2_sq (isSquareIntegrableSection_colFiberAdj he ν i hR2_sq),
        DirectIntegralL2.mk_eq_mk_iff] at hsec'
      filter_upwards [hsec'] with x hx
      have hinner := congrArg (fun ξ : FiberSpace.{w, v} (gsSupport e) x ↦ ⟪u₀ x, ξ⟫_ℂ) hx
      simp only [Set.mem_univ, ite_true, one_smul] at hinner
      rw [← inner_colFiber_eq_colFiberAdj, ← inner_colFiber_eq_colFiberAdj] at hinner
      have hR1 : rightMulHSFiber he x (S x)
            (rightMulHSFiber he x (π x g⁻¹) (colFiber he j x (u₀ x))) =
          rightMulHSFiber he x (π x g⁻¹ ∘L S x) (colFiber he j x (u₀ x)) := by
        refine FiberSpace.ext (lp.ext (funext fun p ↦ ?_))
        rw [← Nat.pair_unpair p, ← opOfHSMatrix_inner_gsVec he x, ← opOfHSMatrix_inner_gsVec he x,
          opOfHSMatrix_rightMulHSFiber, opOfHSMatrix_rightMulHSFiber,
          opOfHSMatrix_rightMulHSFiber, ContinuousLinearMap.comp_assoc]
      have hR2 : rightMulHSFiber he x (π x g⁻¹)
            (rightMulHSFiber he x (S x) (colFiber he j x (u₀ x))) =
          rightMulHSFiber he x (S x ∘L π x g⁻¹) (colFiber he j x (u₀ x)) := by
        refine FiberSpace.ext (lp.ext (funext fun p ↦ ?_))
        rw [← Nat.pair_unpair p, ← opOfHSMatrix_inner_gsVec he x, ← opOfHSMatrix_inner_gsVec he x,
          opOfHSMatrix_rightMulHSFiber, opOfHSMatrix_rightMulHSFiber,
          opOfHSMatrix_rightMulHSFiber, ContinuousLinearMap.comp_assoc]
      rw [hR1, hR2, inner_colFiber_rightMulHSFiber, inner_colFiber_rightMulHSFiber,
        inner_self_eq_norm_sq_to_K, hu₀_norm] at hinner
      simpa using hinner
    have hall : ∀ᵐ x ∂ν, ∀ i j : ℕ,
        ⟪gsVec e j x, (π x g⁻¹ ∘L S x) (gsVec e i x)⟫_ℂ =
          ⟪gsVec e j x, (S x ∘L π x g⁻¹) (gsVec e i x)⟫_ℂ :=
      ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ hpair i j
    filter_upwards [hall] with x hx
    have hD_dense : Dense
        ((Submodule.span ℂ (Set.range fun i : ℕ ↦ gsVec e i x) : Submodule ℂ (H x)) :
          Set (H x)) := by
      rw [Metric.dense_iff]
      intro v r hr
      have hsum := (gsHilbertBasis he x).hasSum_repr v
      obtain ⟨s, hs⟩ := (hsum.eventually (Metric.ball_mem_nhds v hr)).exists
      refine ⟨∑ k ∈ s, (gsHilbertBasis he x).repr v k • gsHilbertBasis he x k,
        ⟨hs, Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ ?_⟩⟩
      rw [gsHilbertBasis_apply]; exact Submodule.subset_span ⟨k.1, rfl⟩
    have hgs (i : ℕ) : (S x ∘L π x g⁻¹) (gsVec e i x) = (π x g⁻¹ ∘L S x) (gsVec e i x) := by
      refine (fiberEquiv he x).injective (FiberSpace.ext (lp.ext (funext fun j ↦ ?_)))
      rw [fiberEquiv_val, fiberEquiv_val]
      exact (hx i j).symm
    ext v
    refine congrFun (Continuous.ext_on hD_dense (S x ∘L π x g⁻¹).continuous
      (π x g⁻¹ ∘L S x).continuous fun w hw ↦ ?_) v
    refine Submodule.span_induction ?_ (by simp)
      (fun a b _ _ ha hb ↦ by rw [map_add, map_add, ha, hb])
      (fun r a _ ha ↦ by rw [map_smul, map_smul, ha]) hw
    rintro _ ⟨i, rfl⟩
    exact hgs i
  obtain ⟨gSeq, hgSeq_dense⟩ := TopologicalSpace.exists_dense_seq G
  have hS_comm_all_dense : ∀ᵐ x ∂ν, ∀ n : ℕ, S x ∘L π x (gSeq n)⁻¹ = π x (gSeq n)⁻¹ ∘L S x :=
    ae_all_iff.mpr fun n ↦ hS_comm_g (gSeq n)
  let lam (x : X) : ℂ := c (k₀ x) (k₀ x) x
  have hlam_meas : Measurable lam := by
    refine measurable_of_tendsto_metrizable
      (f := fun N x ↦ ∑ k ∈ Finset.range N, {y : X | k₀ y = k}.indicator (fun y ↦ c k k y) x)
      (fun N ↦ Finset.measurable_sum _ fun k _ ↦ (hc_meas k k).indicator (hk₀_eq_meas k)) ?_
    rw [tendsto_pi_nhds]
    intro x
    refine tendsto_atTop_of_eventually_const (i₀ := k₀ x + 1) fun N hN ↦ ?_
    rw [Finset.sum_eq_single (k₀ x)]
    · rw [Set.indicator_of_mem (show x ∈ {y : X | k₀ y = k₀ x} from rfl)]
    · intro k _ hk
      rw [Set.indicator_of_notMem (show x ∉ {y : X | k₀ y = k} from Ne.symm hk)]
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  have hS_scalar : ∀ᵐ x ∂ν, S x = lam x • ContinuousLinearMap.id ℂ (H x) := by
    filter_upwards [hGood_ae, hS_comm_all_dense] with x hxGood hxComm
    have hcomm_all (g : G) : S x ∘L π x g = π x g ∘L S x := by
      ext v
      have hcontL : Continuous fun h : G ↦ S x (π x h v) :=
        (S x).continuous.comp (hPl.isStronglyContinuous x v)
      have hcontR : Continuous fun h : G ↦ π x h (S x v) :=
        hPl.isStronglyContinuous x (S x v)
      have hdense_inv : Dense (Set.range fun n : ℕ ↦ (gSeq n)⁻¹) :=
        (Homeomorph.inv G).surjective.denseRange.comp hgSeq_dense (Homeomorph.inv G).continuous
      refine congrFun (hcontL.ext_on hdense_inv hcontR ?_) g
      rintro _ ⟨n, rfl⟩
      exact congrFun (congrArg DFunLike.coe (hxComm n)) v
    obtain ⟨c₀, hc₀⟩ := (hPl.isIrreducibleUnitary x).2.2 (S x) hcomm_all
    have hval : c₀ = lam x := by
      have h1 := hS_entry (k₀ x) (k₀ x) x
      rw [hc₀, smul_apply, ContinuousLinearMap.id_apply, inner_smul_right,
        inner_gsVec_self_of_mem (hk₀_mem x), mul_one, Set.indicator_of_mem hxGood] at h1
      exact h1
    rw [hc₀, hval]
  have hlam_bd : ∃ R : ℝ, 0 ≤ R ∧ ∀ᵐ x ∂ν, ‖lam x‖ ≤ R := by
    refine ⟨1, zero_le_one, hGood_ae.mono fun x hx ↦ ?_⟩
    have h1 := hS_entry (k₀ x) (k₀ x) x
    rw [Set.indicator_of_mem hx] at h1
    change ‖c (k₀ x) (k₀ x) x‖ ≤ 1
    rw [← h1]
    calc ‖⟪gsVec e (k₀ x) x, S x (gsVec e (k₀ x) x)⟫_ℂ‖
        ≤ ‖gsVec e (k₀ x) x‖ * ‖S x (gsVec e (k₀ x) x)‖ := norm_inner_le_norm _ _
      _ = ‖S x (gsVec e (k₀ x) x)‖ := by rw [norm_gsVec_of_mem (hk₀_mem x), one_mul]
      _ ≤ ‖S x‖ * ‖gsVec e (k₀ x) x‖ := (S x).le_opNorm _
      _ ≤ 1 := by rw [norm_gsVec_of_mem (hk₀_mem x), mul_one]; exact hS_norm x
  have hQ_diag : Q = diagMulOp hsB ν lam hlam_meas hlam_bd := by
    rw [hQ_eq_RS]
    ext a
    refine Quotient.inductionOn a fun s ↦ ?_
    change decomposableOp hsB ν _ _ (DirectIntegralL2.mk hsB ν s.1 s.2) =
      diagMulOp hsB ν lam hlam_meas hlam_bd (DirectIntegralL2.mk hsB ν s.1 s.2)
    rw [decomposableOp_mk, diagMulOp_mk, DirectIntegralL2.mk_eq_mk_iff]
    filter_upwards [hS_scalar] with x hx
    refine FiberSpace.ext (lp.ext (funext fun p ↦ ?_))
    rw [← Nat.pair_unpair p, ← opOfHSMatrix_inner_gsVec he x, opOfHSMatrix_rightMulHSFiber, hx]
    simp only [ContinuousLinearMap.comp_apply, smul_apply,
      ContinuousLinearMap.id_apply, map_smul, inner_smul_right, opOfHSMatrix_inner_gsVec]
    rfl
  -- Step 8: Evaluate `Q` on a Bruhat approximate identity to get `lam x = 1` a.e. ⇒ `Q = 1`.
  obtain ⟨u, hu_sm, _, hu_int, hu_norm, hu_supp⟩ := exists_bruhat_approxIdentity μ
  have hQ_fix_u (n : ℕ) : Q (U (ccToL2 μ (u n))) = U (ccToL2 μ (u n)) :=
    Submodule.starProjection_eq_self_iff.mpr ⟨ccToL2 μ (u n), rfl⟩
  have hlam_fix_u (n : ℕ) : ∀ᵐ x ∂ν,
      (lam x - 1) • hPl.fiberOp (u n) x = 0 := by
    have h1 := hQ_fix_u n
    rw [hQ_diag] at h1
    change diagMulOp hsB ν lam hlam_meas hlam_bd (rwIso (plancherelIso hPl (ccToL2 μ (u n)))) =
      rwIso (plancherelIso hPl (ccToL2 μ (u n))) at h1
    have hsec_u := isSquareIntegrableSection_hsMatrixOfOpTotal_fiberOp hPl (hu_sm n)
    rw [plancherelIso_bruhat hPl (hu_sm n),
      reweightIso_mk he hw_meas hw_pos hsec_u
        (isSquareIntegrableSection_reweightFwd he hw_meas hw_pos hsec_u),
      diagMulOp_mk, DirectIntegralL2.mk_eq_mk_iff] at h1
    have hhs_ν : ∀ᵐ x ∂ν, (hPl.fiberOp (u n) x).IsHilbertSchmidt :=
      (ae_iff_ae_withDensity_pos hw_meas hw_pos).mpr (hPl.ae_isHilbertSchmidt (hu_sm n))
    filter_upwards [h1, hhs_ν] with x hx hhs
    have hcoeff_ne : (Real.sqrt (w x) : ℂ)⁻¹ ≠ 0 :=
      inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (hw_pos x)))
    have hmat : lam x • hsMatrixOfOp he x (hPl.fiberOp (u n) x) hhs =
        hsMatrixOfOp he x (hPl.fiberOp (u n) x) hhs := by
      rw [hsMatrixOfOpTotal_of_isHilbertSchmidt he x hhs] at hx
      rw [smul_comm] at hx
      exact smul_right_injective _ hcoeff_ne hx
    have hop := congrArg (opOfHSMatrix he x) hmat
    rw [opOfHSMatrix_smul, opOfHSMatrix_hsMatrixOfOp] at hop
    rw [sub_smul, one_smul, sub_eq_zero]
    exact hop
  have hlam_one : ∀ᵐ x ∂ν, lam x = 1 := by
    have hall := ae_all_iff.mpr hlam_fix_u
    filter_upwards [hall] with x hx
    let v : H x := gsVec e (k₀ x) x
    have hv_ne : v ≠ 0 := by
      intro h0
      have hn : ‖v‖ = 1 := norm_gsVec_of_mem (hk₀_mem x)
      rw [h0, norm_zero] at hn; norm_num at hn
    have hlim : Tendsto (fun n ↦ (lam x - 1) • hPl.fiberOp (u n) x v) atTop
        (𝓝 ((lam x - 1) • v)) :=
      tendsto_const_nhds.smul (tendsto_fiberOp_approxIdentity hPl hu_int hu_norm hu_supp x v)
    have hzero : (fun n ↦ (lam x - 1) • hPl.fiberOp (u n) x v) = fun _ ↦ (0 : H x) :=
      funext fun n ↦ by
        have h := congrFun (congrArg DFunLike.coe (hx n)) v
        simpa using h
    rw [hzero] at hlim
    have heq : (lam x - 1) • v = 0 := tendsto_nhds_unique hlim tendsto_const_nhds
    exact sub_eq_zero.mp ((smul_eq_zero.mp heq).resolve_right hv_ne)
  have hQ_one : Q = 1 := by
    rw [hQ_diag]
    calc diagMulOp hsB ν lam hlam_meas hlam_bd
        = diagMulOp hsB ν (fun _ ↦ 1) measurable_const
            ⟨1, zero_le_one, Eventually.of_forall fun _ ↦ by simp⟩ :=
          diagMulOp_congr_ae hsB ν hlam_meas measurable_const hlam_bd _ hlam_one
      _ = 1 := diagMulOp_one hsB ν
  intro y
  have hmem : rwIso y ∈ K := by
    have h := Submodule.starProjection_apply_mem K (rwIso y)
    change Q (rwIso y) ∈ K at h
    rwa [hQ_one, one_apply_eq_self] at h
  obtain ⟨ξ, hξ⟩ := hmem
  exact ⟨ξ, rwIso.injective hξ⟩

/-- The **Plancherel unitary equivalence** `Lp ℂ 2 μ ≃ₗᵢ[ℂ] HSSpace ... μPl` for a
second-countable unimodular Type I locally compact Hausdorff group `(G, μ)` over a standard
Borel dual space `X`. -/
noncomputable def plancherelEquiv (hTypeI : IsTypeIGroup G) [StandardBorelSpace X]
    (hPl : IsPlancherelDual μ μPl e π) :
    Lp ℂ 2 μ ≃ₗᵢ[ℂ] HSSpace hPl.isFundamentalMeasurableSeq μPl :=
  LinearIsometryEquiv.ofSurjective (plancherelIso hPl) (plancherelIso_surjective hTypeI hPl)

@[simp]
lemma plancherelEquiv_apply (hTypeI : IsTypeIGroup G) [StandardBorelSpace X]
    (hPl : IsPlancherelDual μ μPl e π) (ξ : Lp ℂ 2 μ) :
    plancherelEquiv hTypeI hPl ξ = plancherelIso hPl ξ := by
  simp [plancherelEquiv]

lemma plancherelEquiv_ccToL2 (hTypeI : IsTypeIGroup G) [StandardBorelSpace X]
    (hPl : IsPlancherelDual μ μPl e π) (f : C_c(G, ℂ)) :
    (∀ᵐ x ∂μPl, (hPl.fiberOp f x).IsHilbertSchmidt) ∧
    ∃ hs : IsSquareIntegrableSection (fiberBasis.{w, v} (gsSupportPair e)) μPl
        (fun x ↦ hsMatrixOfOpTotal hPl.isFundamentalMeasurableSeq x (hPl.fiberOp f x)),
      plancherelEquiv hTypeI hPl (ccToL2 μ f) =
        DirectIntegralL2.mk (hsBasis hPl.isFundamentalMeasurableSeq) μPl
          (fun x ↦ hsMatrixOfOpTotal hPl.isFundamentalMeasurableSeq x (hPl.fiberOp f x)) hs :=
  plancherelIso_ccToL2 hPl f

lemma plancherelEquiv_leftRegularRep (hTypeI : IsTypeIGroup G) [StandardBorelSpace X]
    (hPl : IsPlancherelDual μ μPl e π) (g : G) (ξ : Lp ℂ 2 μ) :
    plancherelEquiv hTypeI hPl (leftRegularRep μ g ξ) =
      leftMulHS hPl μPl g (plancherelEquiv hTypeI hPl ξ) :=
  plancherelIso_leftRegularRep hPl g ξ

lemma plancherelEquiv_rightRegularRep (hTypeI : IsTypeIGroup G) [StandardBorelSpace X]
    (hPl : IsPlancherelDual μ μPl e π) [μ.IsMulRightInvariant] (g : G) (ξ : Lp ℂ 2 μ) :
    plancherelEquiv hTypeI hPl (rightRegularRep μ g ξ) =
      rightMulHS hPl μPl g (plancherelEquiv hTypeI hPl ξ) :=
  plancherelIso_rightRegularRep hPl g ξ

lemma plancherelEquiv_invConj (hTypeI : IsTypeIGroup G) [StandardBorelSpace X]
    (hPl : IsPlancherelDual μ μPl e π) [μ.IsInvInvariant] (ξ : Lp ℂ 2 μ) :
    plancherelEquiv hTypeI hPl (invConj μ ξ) =
      adjointHS hPl.isFundamentalMeasurableSeq μPl (plancherelEquiv hTypeI hPl ξ) :=
  plancherelIso_invConj hPl ξ

end Surjectivity

end PlancherelSurjective
end TopologicalGroup
end PaperLib
