module

public import PaperLib.Topology.TopologicalGroup.FourierAlgebra.ArsacIsometry
import Mathlib.Topology.UrysohnsLemma

/-!
# Stinespring–Führ Fourier Inversion for Type I Unimodular Groups

This module proves the Stinespring–Führ Fourier inversion theorem for any second-countable
unimodular Type I locally compact Hausdorff group `(G, μ)` with Plancherel dual `(X, μPl, e, π)`
over a standard Borel space `X`, under standard Lean axioms.

## Main results

- `PaperLib.TopologicalGroup.Plancherel.stinespring_fourierInversion_core`:
  if a measurable integrable trace-class field `F` has `μ`-integrable inverse Fourier transform
  `f = Ψ(F)`, then `f ∈ L²(G, μ)`, `∫ g, f g • π x g v ∂μ = (F x) v` for `μPl`-a.e. `x` and all
  `v : H x`, and `x ↦ ‖F x‖_HS^2` is `μPl`-integrable.

## References

- W. F. Stinespring, *Integration theorems for gages and duality for unimodular groups*,
  Trans. Amer. Math. Soc. **90** (1959), 15–56, Theorem 8.3.
- H. Führ, *Abstract Harmonic Analysis of Continuous Wavelet Transforms*, Lecture Notes in Math.
  **1863**, Springer, 2005, Theorem 4.15.
-/

public section

open Filter MeasureTheory Set TopologicalSpace Topology
open _root_.TopologicalGroup _root_.TopologicalGroup.Plancherel
open PaperLib.TopologicalGroup.DirectIntegralPlancherel
open PaperLib.TopologicalGroup.PlancherelUnitary
open PaperLib.TopologicalGroup.PlancherelEquiv
open PaperLib.TopologicalGroup.PlancherelColumns
open PaperLib.TopologicalGroup.PlancherelSurjective
open scoped CompactlySupported ENNReal NNReal InnerProductSpace ComplexConjugate ZeroAtInfty

namespace PaperLib

namespace TopologicalGroup

namespace Plancherel

universe u v w

section StinespringInversion

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  {μ : Measure G} [μ.IsHaarMeasure]
  {X : Type w} [MeasurableSpace X] [StandardBorelSpace X] {μPl : Measure X}
  {H : X → Type v} [∀ x, NormedAddCommGroup (H x)] [∀ x, InnerProductSpace ℂ (H x)]
  [∀ x, CompleteSpace (H x)]
  {e : ℕ → ∀ x : X, H x} {π : ∀ x : X, ContRepresentation ℂ G (H x)}

/-- `plancherelEquiv` intertwines `rightConvOp μ φ` on `L²(G, μ)` with decomposable right
multiplication by `hPl.fiberOp φ x` on `HSSpace he μPl`. -/
private lemma plancherelEquiv_rightConvOp [μ.IsInvInvariant]
    (hTypeI : IsTypeIGroup G) (hPl : IsPlancherelDual μ μPl e π) (φ : C_c(G, ℂ))
    (η : Lp ℂ 2 μ) :
    let he := hPl.isFundamentalMeasurableSeq
    let hbm := isBoundedMeasurableOpField_rightMulHSFiber he μPl
      ⟨∫ g, ‖φ g‖ ∂μ, integral_nonneg fun _ ↦ norm_nonneg _, fun x ↦
        ContRepresentation.norm_integratedOp_le (hPl.isUnitary x) (hPl.isStronglyContinuous x) μ φ⟩
      (measurable_inner_fiberOp hPl φ)
    plancherelEquiv hTypeI hPl (rightConvOp μ φ η) =
      decomposableOp (hsBasis he) μPl
        (fun x ↦ rightMulHSFiber he x (hPl.fiberOp φ x)) hbm
        (plancherelEquiv hTypeI hPl η) := by
  intro he hbm
  let U := plancherelEquiv hTypeI hPl
  let R : HSSpace he μPl →L[ℂ] HSSpace he μPl :=
    decomposableOp (hsBasis he) μPl (fun x ↦ rightMulHSFiber he x (hPl.fiberOp φ x)) hbm
  have hcont1 : Continuous fun ζ : Lp ℂ 2 μ ↦ U (rightConvOp μ φ ζ) :=
    U.continuous.comp (rightConvOp μ φ).continuous
  have hcont2 : Continuous fun ζ : Lp ℂ 2 μ ↦ R (U ζ) :=
    R.continuous.comp U.continuous
  have hdense (ψ : C_c(G, ℂ)) : U (rightConvOp μ φ (ccToL2 μ ψ)) = R (U (ccToL2 μ ψ)) := by
    rw [rightConvOp_ccToL2 μ hPl.isUnimodularGroup φ ψ]
    obtain ⟨hψ_hs, hsψ, hUψ⟩ := plancherelEquiv_ccToL2 hTypeI hPl ψ
    obtain ⟨hconv_hs, hsconv, hUconv⟩ :=
      plancherelEquiv_ccToL2 hTypeI hPl (MeasureTheory.haarConv μ ψ φ)
    rw [hUconv, hUψ]
    change DirectIntegralL2.mk (hsBasis he) μPl _ hsconv =
      decomposableOp (hsBasis he) μPl _ hbm (DirectIntegralL2.mk (hsBasis he) μPl _ hsψ)
    rw [decomposableOp_mk, DirectIntegralL2.mk_eq_mk_iff]
    filter_upwards [hψ_hs, hconv_hs] with x hxψ hxconv
    rw [hsMatrixOfOpTotal_of_isHilbertSchmidt he x hxconv,
      hsMatrixOfOpTotal_of_isHilbertSchmidt he x hxψ]
    have hcomp : (hPl.fiberOp ψ x ∘L hPl.fiberOp φ x).IsHilbertSchmidt :=
      hxψ.comp_right (hPl.fiberOp φ x)
    have h1 : rightMulHSFiber he x (hPl.fiberOp φ x) (hsMatrixOfOp he x (hPl.fiberOp ψ x) hxψ) =
        hsMatrixOfOp he x (hPl.fiberOp ψ x ∘L hPl.fiberOp φ x) hcomp := by
      rw [← hsMatrixOfOp_opOfHSMatrix he x
        (rightMulHSFiber he x (hPl.fiberOp φ x) (hsMatrixOfOp he x (hPl.fiberOp ψ x) hxψ))]
      exact hsMatrixOfOp_congr he x
        (by rw [opOfHSMatrix_rightMulHSFiber, opOfHSMatrix_hsMatrixOfOp])
        (isHilbertSchmidt_opOfHSMatrix he x _) hcomp
    change hsMatrixOfOp he x (hPl.fiberOp (MeasureTheory.haarConv μ ψ φ) x) hxconv =
      rightMulHSFiber he x (hPl.fiberOp φ x) (hsMatrixOfOp he x (hPl.fiberOp ψ x) hxψ)
    rw [h1]
    exact hsMatrixOfOp_congr he x (hPl.fiberOp_haarConv ψ φ x) hxconv hcomp
  exact congrFun ((denseRange_ccToL2 μ).equalizer hcont1 hcont2 (funext hdense)) η

/-- Exact evaluation of `⟪rightConvOp μ (haarStar u₀) η, rightRegularRep μ g ξ⟫_ℂ` as the
convolution `∫ h, u₀ h * ⟪η, rightRegularRep μ (h⁻¹ * g) ξ⟫_ℂ ∂μ`. -/
private lemma inner_rightConvOp_haarStar_rightRegularRep
    [μ.IsMulRightInvariant] [μ.IsInvInvariant]
    (u₀ : C_c(G, ℂ)) (ξ η : Lp ℂ 2 μ) (g : G) :
    ⟪rightConvOp μ (MeasureTheory.haarStar u₀) η, rightRegularRep μ g ξ⟫_ℂ =
      ∫ h : G, u₀ h * ⟪η, rightRegularRep μ (h⁻¹ * g) ξ⟫_ℂ ∂μ := by
  rw [rightConvOp, MeasureTheory.haarStar_haarStar, conjJ_apply]
  have hinv_eq :
      ⟪invConj μ (leftConvOp μ u₀ (invConj μ η)), rightRegularRep μ g ξ⟫_ℂ =
        ⟪invConj μ (rightRegularRep μ g ξ), leftConvOp μ u₀ (invConj μ η)⟫_ℂ := by
    have h := inner_invConj_invConj μ (leftConvOp μ u₀ (invConj μ η))
      (invConj μ (rightRegularRep μ g ξ))
    simpa only [invConj_invConj] using h
  rw [hinv_eq, leftConvOp_apply]
  have hint : Integrable (fun h : G ↦ u₀ h • leftRegularRep μ h (invConj μ η)) μ :=
    (u₀.continuous.smul
      (isStronglyContinuous_leftRegularRep μ (invConj μ η))).integrable_of_hasCompactSupport
      u₀.hasCompactSupport.smul_right
  have hcomm :=
    (ContinuousLinearMap.integral_comp_comm
      (innerSL ℂ (invConj μ (rightRegularRep μ g ξ))) hint).symm
  change (innerSL ℂ (invConj μ (rightRegularRep μ g ξ)))
      (∫ h, u₀ h • leftRegularRep μ h (invConj μ η) ∂μ) = _
  rw [hcomm]
  refine integral_congr_ae (Eventually.of_forall fun h ↦ ?_)
  change ⟪invConj μ (rightRegularRep μ g ξ), u₀ h • leftRegularRep μ h (invConj μ η)⟫_ℂ = _
  rw [inner_smul_right]
  congr 1
  rw [invConj_rightRegularRep μ g ξ]
  have hunit : ⟪leftRegularRep μ g (invConj μ ξ), leftRegularRep μ h (invConj μ η)⟫_ℂ =
      ⟪leftRegularRep μ h⁻¹ (leftRegularRep μ g (invConj μ ξ)), invConj μ η⟫_ℂ := by
    have h1 := (isUnitary_leftRegularRep μ).inner_map_map h⁻¹
      (leftRegularRep μ g (invConj μ ξ)) (leftRegularRep μ h (invConj μ η))
    have h2 : leftRegularRep μ h⁻¹ (leftRegularRep μ h (invConj μ η)) = invConj μ η := by
      rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self]
    rw [h2] at h1
    exact h1.symm
  rw [hunit, ← mul_apply_eq_comp, ← map_mul, ← invConj_rightRegularRep μ (h⁻¹ * g) ξ,
    inner_invConj_invConj]

omit [T2Space G] [SecondCountableTopology G] [StandardBorelSpace X] in
/-- On any strongly continuous unitary representation `π`, integrating a nonnegative approximate
identity `(u_n)` converges strongly to the identity operator. -/
private lemma tendsto_fiberOp_approxIdentity' (hPl : IsPlancherelDual μ μPl e π)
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

/-- **Stinespring–Führ Fourier inversion theorem**: if a measurable integrable trace-class field
`F` has `μ`-integrable inverse Fourier transform `f = Ψ(F)`, then `f ∈ L²(G, μ)`,
`∫ g, f g • π x g v ∂μ = (F x) v` for `μPl`-a.e. `x` and all `v : H x`, and
`x ↦ ‖F x‖_HS^2` is `μPl`-integrable. -/
theorem stinespring_fourierInversion_core
    [μ.IsMulRightInvariant] [μ.IsInvInvariant]
    (hTypeI : IsTypeIGroup G)
    (hPl : IsPlancherelDual μ μPl e π)
    (F : ∀ x : X, OperatorIdeal.TraceClassEnd (H x))
    (hF_meas : WeaklyAEMeasurable e μPl (fun x ↦ (F x).toContinuousLinearMap))
    (hF_int : Integrable (fun x : X ↦ ‖F x‖) μPl)
    (hInt : Integrable (fun g : G ↦ ∫ x : X, TauCeti.traceClassTraceCLM ℂ (H x)
      (OperatorIdeal.mulRightCLM (π x g).adjoint (F x)) ∂μPl) μ) :
    let f : G → ℂ := fun g ↦ ∫ x : X, TauCeti.traceClassTraceCLM ℂ (H x)
      (OperatorIdeal.mulRightCLM (π x g).adjoint (F x)) ∂μPl
    MemLp f 2 μ ∧
    (∀ᵐ x ∂μPl, ∀ v : H x, (∫ g : G, f g • π x g v ∂μ) = (F x).toContinuousLinearMap v) ∧
    Integrable (fun x : X ↦ (F x).toContinuousLinearMap.hilbertSchmidtNorm ^ 2) μPl := by
  intro f
  let he := hPl.isFundamentalMeasurableSeq
  let U := plancherelEquiv hTypeI hPl
  -- Step 1: `f` lies in `FourierAlgebra G μ`, hence is continuous, bounded, and in `L²(G, μ)`.
  obtain ⟨u, hu_eq, _⟩ := arsac_inverseFourier_isometric_exists hTypeI hPl F hF_meas hF_int
  have hf_eq_u : f = fun g ↦ u g := funext fun g ↦ (hu_eq g).symm
  have hf_cont : Continuous f := by rw [hf_eq_u]; exact u.toC0.continuous
  have hf_bd (g : G) : ‖f g‖ ≤ ‖u‖ := by
    rw [hf_eq_u]; exact FourierAlgebra.norm_apply_le u g
  have hf_sq_int : Integrable (fun g : G ↦ ‖f g‖ ^ 2) μ := by
    refine (hInt.norm.const_mul ‖u‖).mono' (hf_cont.norm.pow 2).aestronglyMeasurable
      (Eventually.of_forall fun g ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), sq]
    exact mul_le_mul_of_nonneg_right (hf_bd g) (norm_nonneg _)
  have hf2 : MemLp f 2 μ :=
    (memLp_two_iff_integrable_sq_norm hf_cont.aestronglyMeasurable).mpr hf_sq_int
  let ξ_f : Lp ℂ 2 μ := hf2.toLp f
  obtain ⟨s_f, hs_f_eq⟩ := Quotient.exists_rep (U ξ_f)
  let T_f (x : X) : H x →L[ℂ] H x := opOfHSMatrix he x (s_f.1 x)
  -- Step 2: Approximate `f` by compactly supported cutoffs `φ n ∈ C_c(G, ℂ)` to identify `T_f`.
  let K : CompactExhaustion G := CompactExhaustion.choice G
  have hbump (n : ℕ) : ∃ χ : C(G, ℝ),
      EqOn χ 1 (K n) ∧ EqOn χ 0 (interior (K (n + 1)))ᶜ ∧ ∀ g : G, χ g ∈ Set.Icc (0 : ℝ) 1 := by
    obtain ⟨χ, hχ1, hχ0, _, hχIcc⟩ := exists_continuous_one_zero_of_isCompact (K.isCompact n)
      isOpen_interior.isClosed_compl
      (Set.disjoint_compl_right_iff_subset.mpr (K.subset_interior_succ n))
    exact ⟨χ, hχ1, hχ0, hχIcc⟩
  choose χ hχ1 hχ0 hχIcc using hbump
  let φ (n : ℕ) : C_c(G, ℂ) :=
    ⟨⟨fun g ↦ (χ n g : ℂ) * f g, (Complex.continuous_ofReal.comp (χ n).continuous).mul hf_cont⟩, by
      refine HasCompactSupport.of_support_subset_isCompact (K.isCompact (n + 1)) fun g hg ↦ ?_
      by_contra hnot
      have hnot_int : g ∈ (interior (K (n + 1)))ᶜ := fun hint ↦ hnot (interior_subset hint)
      have hzero : χ n g = 0 := hχ0 n hnot_int
      exact hg (by simp [hzero])⟩
  have hφ_sub_norm (n : ℕ) (g : G) : ‖φ n g - f g‖ ≤ ‖f g‖ := by
    have h1 : φ n g - f g = (((χ n g - 1 : ℝ) : ℂ)) * f g := by
      change (χ n g : ℂ) * f g - f g = _; push_cast; ring
    rw [h1, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hle1 : |χ n g - 1| ≤ 1 := by
      rw [abs_le]
      have ⟨h0, h1'⟩ := hχIcc n g
      constructor <;> linarith
    calc |χ n g - 1| * ‖f g‖ ≤ 1 * ‖f g‖ := mul_le_mul_of_nonneg_right hle1 (norm_nonneg _)
      _ = ‖f g‖ := one_mul _
  have hφ_pt (g : G) : Tendsto (fun n ↦ φ n g) atTop (𝓝 (f g)) := by
    have hmem : g ∈ ⋃ n, K n := by rw [K.iUnion_eq]; trivial
    obtain ⟨N, hN⟩ := Set.mem_iUnion.mp hmem
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    have hgn : g ∈ K n := K.subset hn hN
    change f g = (χ n g : ℂ) * f g
    rw [hχ1 n hgn]; simp
  have hφ_L1 : Tendsto (fun n ↦ ∫ g : G, ‖φ n g - f g‖ ∂μ) atTop (𝓝 0) := by
    have hlim := tendsto_integral_of_dominated_convergence (F := fun n g ↦ ‖φ n g - f g‖)
      (f := fun _ : G ↦ (0 : ℝ)) (fun g : G ↦ ‖f g‖)
      (fun n ↦ ((φ n).continuous.sub hf_cont).norm.aestronglyMeasurable) hInt.norm
      (fun n ↦ Eventually.of_forall fun g ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hφ_sub_norm n g)
      (Eventually.of_forall fun g ↦ by
        simpa only [sub_self, norm_zero] using
          ((hφ_pt g).sub (tendsto_const_nhds (x := f g))).norm)
    simpa only [integral_zero] using hlim
  have hφ_L2 : Tendsto (fun n ↦ ccToL2 μ (φ n)) atTop (𝓝 ξ_f) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsq_lim : Tendsto (fun n ↦ ∫ g : G, ‖φ n g - f g‖ ^ 2 ∂μ) atTop (𝓝 0) := by
      have hlim := tendsto_integral_of_dominated_convergence (F := fun n g ↦ ‖φ n g - f g‖ ^ 2)
        (f := fun _ : G ↦ (0 : ℝ)) (fun g : G ↦ ‖f g‖ ^ 2)
        (fun n ↦ (((φ n).continuous.sub hf_cont).norm.pow 2).aestronglyMeasurable) hf_sq_int
        (fun n ↦ Eventually.of_forall fun g ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀ (norm_nonneg _) (hφ_sub_norm n g) 2)
        (Eventually.of_forall fun g ↦ by
          simpa only [sub_self, norm_zero, zero_pow two_ne_zero] using
            (((hφ_pt g).sub (tendsto_const_nhds (x := f g))).norm.pow 2))
      simpa only [integral_zero] using hlim
    have hnorm_eq (n : ℕ) : ‖ccToL2 μ (φ n) - ξ_f‖ =
        Real.sqrt (∫ g : G, ‖φ n g - f g‖ ^ 2 ∂μ) := by
      have hsq : ‖ccToL2 μ (φ n) - ξ_f‖ ^ 2 = ∫ g : G, ‖φ n g - f g‖ ^ 2 ∂μ := by
        have h1 := L2.inner_def (𝕜 := ℂ) (ccToL2 μ (φ n) - ξ_f) (ccToL2 μ (φ n) - ξ_f)
        have hself : ⟪ccToL2 μ (φ n) - ξ_f, ccToL2 μ (φ n) - ξ_f⟫_ℂ =
            ((‖ccToL2 μ (φ n) - ξ_f‖ ^ 2 : ℝ) : ℂ) := by
          rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]
          push_cast
          rfl
        rw [hself] at h1
        have hre := congrArg Complex.re h1
        rw [Complex.ofReal_re] at hre
        have hae : (fun g ↦ ⟪(ccToL2 μ (φ n) - ξ_f) g, (ccToL2 μ (φ n) - ξ_f) g⟫_ℂ) =ᵐ[μ]
            fun g ↦ ((‖φ n g - f g‖ ^ 2 : ℝ) : ℂ) := by
          filter_upwards [Lp.coeFn_sub (ccToL2 μ (φ n)) ξ_f, coeFn_ccToL2 μ (φ n),
            hf2.coeFn_toLp] with g hsub h1' h2'
          rw [hsub, Pi.sub_apply, h1', h2', RCLike.inner_apply, Complex.mul_conj,
            Complex.normSq_eq_norm_sq]
        rw [integral_congr_ae hae, integral_complex_ofReal, Complex.ofReal_re] at hre
        exact hre
      rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
    simp_rw [hnorm_eq]
    simpa only [Real.sqrt_zero] using hsq_lim.sqrt
  -- Extract a.e.-convergent subsequence on `HSSpace he μPl` to prove `∫ f • π_x v = T_f x v` a.e.
  have hφ_pl (n : ℕ) := plancherelEquiv_ccToL2 hTypeI hPl (φ n)
  let sφ (n : ℕ) (x : X) : FiberSpace.{w, v} (gsSupportPair e) x :=
    hsMatrixOfOpTotal he x (hPl.fiberOp (φ n) x)
  have hsφ (n : ℕ) : IsSquareIntegrableSection (fiberBasis.{w, v} (gsSupportPair e)) μPl (sφ n) :=
    (hφ_pl n).2.choose
  have hUφ (n : ℕ) : U (ccToL2 μ (φ n)) = DirectIntegralL2.mk (hsBasis he) μPl (sφ n) (hsφ n) :=
    (hφ_pl n).2.choose_spec
  have hU_tendsto : Tendsto (fun n ↦ DirectIntegralL2.mk (hsBasis he) μPl (sφ n) (hsφ n)) atTop
      (𝓝 (DirectIntegralL2.mk (hsBasis he) μPl s_f.1 s_f.2)) := by
    have h1 : Tendsto (fun n ↦ U (ccToL2 μ (φ n))) atTop (𝓝 (U ξ_f)) :=
      U.continuous.continuousAt.tendsto.comp hφ_L2
    have h2 : U ξ_f = DirectIntegralL2.mk (hsBasis he) μPl s_f.1 s_f.2 := hs_f_eq.symm
    simpa only [hUφ, h2] using h1
  obtain ⟨ψ, hψ_mono, hψ_ae⟩ := exists_subseq_ae_tendsto_directIntegralL2
    (measurableSet_gsSupportPair he) μPl hsφ s_f.2 hU_tendsto
  have hTf_eq_int :
      ∀ᵐ x ∂μPl, ∀ v : H x, (∫ g : G, f g • π x g v ∂μ) = T_f x v := by
    have hhs_all : ∀ᵐ x ∂μPl, ∀ k : ℕ, (hPl.fiberOp (φ (ψ k)) x).IsHilbertSchmidt :=
      ae_all_iff.mpr fun k ↦ (hφ_pl (ψ k)).1
    filter_upwards [hψ_ae, hhs_all] with x hx_conv hx_hs v
    have hlim_int : Tendsto (fun k ↦ hPl.fiberOp (φ (ψ k)) x v) atTop
        (𝓝 (∫ g : G, f g • π x g v ∂μ)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hdom : Tendsto (fun k ↦ (∫ g : G, ‖φ (ψ k) g - f g‖ ∂μ) * ‖v‖) atTop (𝓝 0) := by
        simpa only [zero_mul, Function.comp_def] using
          (hφ_L1.comp hψ_mono.tendsto_atTop).mul_const ‖v‖
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hdom
      have hint1 : Integrable (fun g : G ↦ φ (ψ k) g • π x g v) μ :=
        ((φ (ψ k)).continuous.smul (hPl.isStronglyContinuous x v)).integrable_of_hasCompactSupport
          (φ (ψ k)).hasCompactSupport.smul_right
      have hint2 : Integrable (fun g : G ↦ f g • π x g v) μ := by
        refine (hInt.norm.mul_const ‖v‖).mono'
          (hf_cont.smul (hPl.isStronglyContinuous x v)).aestronglyMeasurable
          (Eventually.of_forall fun g ↦ ?_)
        rw [norm_smul, (ContRepresentation.isUnitary_iff_norm_map _).mp (hPl.isUnitary x)]
      rw [hPl.fiberOp_apply, ← integral_sub hint1 hint2]
      have hsub_eq : (fun g : G ↦ φ (ψ k) g • π x g v - f g • π x g v) =
          fun g : G ↦ (φ (ψ k) g - f g) • π x g v :=
        funext fun g ↦ (sub_smul _ _ _).symm
      rw [hsub_eq]
      calc ‖∫ g : G, (φ (ψ k) g - f g) • π x g v ∂μ‖
          ≤ ∫ g : G, ‖(φ (ψ k) g - f g) • π x g v‖ ∂μ := norm_integral_le_integral_norm _
        _ = ∫ g : G, ‖φ (ψ k) g - f g‖ * ‖v‖ ∂μ :=
            integral_congr_ae (Eventually.of_forall fun g ↦ by
              dsimp only
              rw [norm_smul, (ContRepresentation.isUnitary_iff_norm_map _).mp (hPl.isUnitary x)])
        _ = (∫ g : G, ‖φ (ψ k) g - f g‖ ∂μ) * ‖v‖ := integral_mul_const _ _
    have hlim_op : Tendsto (fun k ↦ hPl.fiberOp (φ (ψ k)) x v) atTop (𝓝 (T_f x v)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hdom : Tendsto (fun k ↦ ‖sφ (ψ k) x - s_f.1 x‖ * ‖v‖) atTop (𝓝 0) := by
        simpa only [zero_mul] using
          (tendsto_iff_norm_sub_tendsto_zero.mp hx_conv).mul_const ‖v‖
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hdom
      have hop_k : hPl.fiberOp (φ (ψ k)) x = opOfHSMatrix he x (sφ (ψ k) x) := by
        simp only [sφ]
        rw [hsMatrixOfOpTotal_of_isHilbertSchmidt he x (hx_hs k), opOfHSMatrix_hsMatrixOfOp]
      rw [hop_k]
      have hdiff_op : opOfHSMatrix he x (sφ (ψ k) x) - opOfHSMatrix he x (s_f.1 x) =
          opOfHSMatrix he x (sφ (ψ k) x - s_f.1 x) := by
        have hhs_sub :=
          (isHilbertSchmidt_opOfHSMatrix he x (sφ (ψ k) x)).sub
            (isHilbertSchmidt_opOfHSMatrix he x (s_f.1 x))
        rw [← opOfHSMatrix_hsMatrixOfOp he x hhs_sub]
        congr 1
        refine FiberSpace.ext (lp.ext (funext fun p ↦ ?_))
        change (hsMatrixOfOp he x _ hhs_sub).val p = (sφ (ψ k) x - s_f.1 x).val p
        rw [hsMatrixOfOp_val, sub_apply, inner_sub_right,
          opOfHSMatrix_inner_gsVec, opOfHSMatrix_inner_gsVec, Nat.pair_unpair]
        rfl
      have hdiff : opOfHSMatrix he x (sφ (ψ k) x) v - T_f x v =
          opOfHSMatrix he x (sφ (ψ k) x - s_f.1 x) v := by
        change (opOfHSMatrix he x (sφ (ψ k) x) - opOfHSMatrix he x (s_f.1 x)) v = _
        rw [hdiff_op]
      rw [hdiff]
      have hle_hs : ‖opOfHSMatrix he x (sφ (ψ k) x - s_f.1 x)‖ ≤ ‖sφ (ψ k) x - s_f.1 x‖ :=
        norm_opOfHSMatrix_le he x (sφ (ψ k) x - s_f.1 x)
      calc ‖opOfHSMatrix he x (sφ (ψ k) x - s_f.1 x) v‖
          ≤ ‖opOfHSMatrix he x (sφ (ψ k) x - s_f.1 x)‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ v
        _ ≤ ‖sφ (ψ k) x - s_f.1 x‖ * ‖v‖ := mul_le_mul_of_nonneg_right hle_hs (norm_nonneg v)
    exact tendsto_nhds_unique hlim_int hlim_op
  -- Step 3: Compare `A_n = π(u_n) ∘ F` and `B_n = π(u_n) ∘ T_f` via Bruhat approximate identity.
  obtain ⟨uSeq, _, _, hu_int, hu_norm, hu_supp⟩ := exists_bruhat_approxIdentity μ
  obtain ⟨sA, sB, hsA, hsB, hF_eq, _, _⟩ :=
    exists_hsSections_of_traceClassField he hF_meas hF_int
  let ξ_F : Lp ℂ 2 μ := U.symm (DirectIntegralL2.mk (hsBasis he) μPl sA hsA)
  let η_F : Lp ℂ 2 μ := U.symm (DirectIntegralL2.mk (hsBasis he) μPl sB hsB)
  have hf_eq_inner (g : G) : f g = ⟪η_F, rightRegularRep μ g ξ_F⟫_ℂ := by
    have h1 := coeff_invLp_eq_integral_traceClassOfHSProd μ hTypeI hPl hsA hsB g
    dsimp only at h1
    have h2 : f g = (FourierAlgebra.coeff μ (invLp μ ξ_F) (invLp μ η_F)).toC0 g := by
      change f g = (FourierAlgebra.coeff μ (invLp μ (U.symm _)) (invLp μ (U.symm _))).toC0 g
      rw [h1]
      exact integral_congr_ae (hF_eq.mono fun x hx ↦ by dsimp only; rw [hx])
    have h3 : (FourierAlgebra.coeff μ (invLp μ ξ_F) (invLp μ η_F)).toC0 g =
        ⟪invLp μ η_F, Measure.leftRegular ℂ ℂ μ 2 g (invLp μ ξ_F)⟫_ℂ :=
      FourierAlgebra.coeff_apply (invLp μ ξ_F) (invLp μ η_F) g
    rw [h2, h3, ← invLp_rightRegularRep μ g ξ_F, (invLp μ).inner_map_map]
  have hmul_ae (n : ℕ) :
      ∀ᵐ x ∂μPl, hPl.fiberOp (uSeq n) x ∘L (F x).toContinuousLinearMap =
        hPl.fiberOp (uSeq n) x ∘L T_f x := by
    let uStar : C_c(G, ℂ) := MeasureTheory.haarStar (uSeq n)
    obtain ⟨huStar_hs, hsU, hUU⟩ := plancherelEquiv_ccToL2 hTypeI hPl uStar
    let sU (x : X) : FiberSpace.{w, v} (gsSupportPair e) x :=
      hsMatrixOfOpTotal he x (hPl.fiberOp uStar x)
    let A_n (x : X) : OperatorIdeal.TraceClassEnd (H x) :=
      OperatorIdeal.mulLeftCLM (hPl.fiberOp (uSeq n) x) (F x)
    let B_n (x : X) : OperatorIdeal.TraceClassEnd (H x) :=
      traceClassOfHSProd he x (s_f.1 x) (sU x)
    -- Measurability and integrability of `A_n` and `B_n`.
    have hu_wmeas : WeaklyAEMeasurable e μPl (fun x ↦ hPl.fiberOp (uSeq n) x) :=
      (weaklyAEMeasurable_iff_gsVec he).mpr fun i j ↦
        (measurable_inner_fiberOp hPl (uSeq n) i j).aestronglyMeasurable
    have hAn_meas : WeaklyAEMeasurable e μPl (fun x ↦ (A_n x).toContinuousLinearMap) := by
      have heq : (fun x : X ↦ (A_n x).toContinuousLinearMap) =
          fun x ↦ hPl.fiberOp (uSeq n) x ∘L (F x).toContinuousLinearMap :=
        funext fun x ↦ OperatorIdeal.toContinuousLinearMap_mulLeftCLM (hPl.fiberOp (uSeq n) x) (F x)
      rw [heq]
      exact hu_wmeas.comp he hF_meas
    have hAn_int : Integrable (fun x : X ↦ ‖A_n x‖) μPl := by
      have hu_op_le (x : X) : ‖hPl.fiberOp (uSeq n) x‖ ≤ 1 := by
        calc ‖hPl.fiberOp (uSeq n) x‖
            ≤ ∫ g : G, ‖uSeq n g‖ ∂μ :=
              ContRepresentation.norm_integratedOp_le (hPl.isUnitary x)
                (hPl.isStronglyContinuous x) μ (uSeq n)
          _ = 1 := hu_norm n
      refine hF_int.mono' (aestronglyMeasurable_norm_traceClass he hAn_meas)
        (Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      calc ‖A_n x‖
          ≤ ‖OperatorIdeal.mulLeftCLM (hPl.fiberOp (uSeq n) x)‖ * ‖F x‖ :=
            (OperatorIdeal.mulLeftCLM _).le_opNorm (F x)
        _ ≤ ‖hPl.fiberOp (uSeq n) x‖ * ‖F x‖ :=
            mul_le_mul_of_nonneg_right (OperatorIdeal.norm_mulLeftCLM_le _) (norm_nonneg _)
        _ ≤ 1 * ‖F x‖ := mul_le_mul_of_nonneg_right (hu_op_le x) (norm_nonneg _)
        _ = ‖F x‖ := one_mul _
    have hs_f_wmeas : WeaklyAEMeasurable e μPl (fun x ↦ opOfHSMatrix he x (s_f.1 x)) := by
      refine (weaklyAEMeasurable_iff_gsVec he).mpr fun i j ↦ ?_
      have heq : (fun x : X ↦ ⟪gsVec e i x, opOfHSMatrix he x (s_f.1 x) (gsVec e j x)⟫_ℂ) =
          fun x : X ↦ ⟪fiberBasis.{w, v} (gsSupportPair e) (Nat.pair i j) x, s_f.1 x⟫_ℂ :=
        funext fun x ↦ by rw [opOfHSMatrix_inner_gsVec, inner_fiberBasis_left]
      rw [heq]
      exact (s_f.2.1 (Nat.pair i j)).aestronglyMeasurable
    have hsU_wmeas : WeaklyAEMeasurable e μPl (fun x ↦ opOfHSMatrix he x (sU x)) := by
      refine (weaklyAEMeasurable_iff_gsVec he).mpr fun i j ↦ ?_
      have heq : (fun x : X ↦ ⟪gsVec e i x, opOfHSMatrix he x (sU x) (gsVec e j x)⟫_ℂ) =
          fun x : X ↦ ⟪fiberBasis.{w, v} (gsSupportPair e) (Nat.pair i j) x, sU x⟫_ℂ :=
        funext fun x ↦ by rw [opOfHSMatrix_inner_gsVec, inner_fiberBasis_left]
      rw [heq]
      exact (hsU.1 (Nat.pair i j)).aestronglyMeasurable
    have hBn_meas : WeaklyAEMeasurable e μPl (fun x ↦ (B_n x).toContinuousLinearMap) := by
      have heq : (fun x : X ↦ (B_n x).toContinuousLinearMap) =
          fun x ↦ (opOfHSMatrix he x (sU x)).adjoint ∘L opOfHSMatrix he x (s_f.1 x) :=
        funext fun x ↦ toContinuousLinearMap_traceClassOfHSProd he x (s_f.1 x) (sU x)
      rw [heq]
      exact hsU_wmeas.adjoint.comp he hs_f_wmeas
    have hBn_int : Integrable (fun x : X ↦ ‖B_n x‖) μPl := by
      have hdom : Integrable (fun x : X ↦ (‖s_f.1 x‖ ^ 2 + ‖sU x‖ ^ 2) / 2) μPl :=
        (s_f.2.2.add hsU.2).div_const 2
      refine hdom.mono' (aestronglyMeasurable_norm_traceClass he hBn_meas)
        (Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      have h1 := norm_traceClassOfHSProd_le he x (s_f.1 x) (sU x)
      nlinarith [sq_nonneg (‖s_f.1 x‖ - ‖sU x‖)]
    -- Compute `Ψ(A_n)(g) = ∫ h, uSeq n h * f (h⁻¹ * g) ∂μ = Ψ(B_n)(g)`.
    have hPsi_An (g : G) :
        ∫ x : X, TauCeti.traceClassTraceCLM ℂ (H x)
            (OperatorIdeal.mulRightCLM (π x g).adjoint (A_n x)) ∂μPl =
          ∫ h : G, uSeq n h * f (h⁻¹ * g) ∂μ := by
      let hbm := isBoundedMeasurableOpField_rightMulHSFiber he μPl
        ⟨∫ y, ‖uStar y‖ ∂μ, integral_nonneg fun _ ↦ norm_nonneg _, fun x ↦
          ContRepresentation.norm_integratedOp_le (hPl.isUnitary x)
            (hPl.isStronglyContinuous x) μ uStar⟩
        (measurable_inner_fiberOp hPl uStar)
      let sB' (x : X) : FiberSpace.{w, v} (gsSupportPair e) x :=
        rightMulHSFiber he x (hPl.fiberOp uStar x) (sB x)
      have hsB' : IsSquareIntegrableSection (fiberBasis.{w, v} (gsSupportPair e)) μPl sB' :=
        hbm.isSquareIntegrableSection_apply (hsBasis he) hsB
      have hAn_eq_prod : ∀ᵐ x ∂μPl, A_n x = traceClassOfHSProd he x (sA x) (sB' x) := by
        filter_upwards [hF_eq] with x hx
        refine TauCeti.OperatorGauge.Carrier.ext ?_
        rw [OperatorIdeal.toContinuousLinearMap_mulLeftCLM, ← hx,
          toContinuousLinearMap_traceClassOfHSProd, toContinuousLinearMap_traceClassOfHSProd]
        simp only [sB']
        rw [opOfHSMatrix_rightMulHSFiber, hPl.fiberOp_haarStar, ContinuousLinearMap.adjoint_comp,
          ContinuousLinearMap.adjoint_adjoint, ContinuousLinearMap.comp_assoc]
      have htr_eq :
          ∫ x : X, TauCeti.traceClassTraceCLM ℂ (H x)
              (OperatorIdeal.mulRightCLM (π x g).adjoint (A_n x)) ∂μPl =
            ∫ x : X, TauCeti.traceClassTraceCLM ℂ (H x)
              (OperatorIdeal.mulRightCLM (π x g).adjoint
                (traceClassOfHSProd he x (sA x) (sB' x))) ∂μPl :=
        integral_congr_ae (hAn_eq_prod.mono fun x hx ↦ by dsimp only; rw [hx])
      rw [htr_eq]
      have hcoeff := coeff_invLp_eq_integral_traceClassOfHSProd μ hTypeI hPl hsA hsB' g
      dsimp only at hcoeff
      rw [← hcoeff]
      have hca : (FourierAlgebra.coeff μ (invLp μ ξ_F)
          (invLp μ (U.symm (DirectIntegralL2.mk (hsBasis he) μPl sB' hsB')))).toC0 g =
          ⟪invLp μ (U.symm (DirectIntegralL2.mk (hsBasis he) μPl sB' hsB')),
            Measure.leftRegular ℂ ℂ μ 2 g (invLp μ ξ_F)⟫_ℂ :=
        FourierAlgebra.coeff_apply _ _ g
      change (FourierAlgebra.coeff μ (invLp μ ξ_F)
          (invLp μ (U.symm (DirectIntegralL2.mk (hsBasis he) μPl sB' hsB')))).toC0 g = _
      rw [hca, ← invLp_rightRegularRep μ g ξ_F, (invLp μ).inner_map_map]
      have hη'_eq : U.symm (DirectIntegralL2.mk (hsBasis he) μPl sB' hsB') =
          rightConvOp μ uStar η_F := by
        apply U.injective
        rw [U.apply_symm_apply, plancherelEquiv_rightConvOp hTypeI hPl uStar η_F]
        simp only [η_F, U, LinearIsometryEquiv.apply_symm_apply]
        exact (decomposableOp_mk (hsBasis he) μPl _ _ sB hsB).symm
      rw [hη'_eq, inner_rightConvOp_haarStar_rightRegularRep (uSeq n) ξ_F η_F g]
      exact integral_congr_ae (Eventually.of_forall fun h ↦ by
        dsimp only; rw [hf_eq_inner (h⁻¹ * g)])
    have hPsi_Bn (g : G) :
        ∫ x : X, TauCeti.traceClassTraceCLM ℂ (H x)
            (OperatorIdeal.mulRightCLM (π x g).adjoint (B_n x)) ∂μPl =
          ∫ h : G, uSeq n h * f (h⁻¹ * g) ∂μ := by
      have hcoeff := coeff_invLp_eq_integral_traceClassOfHSProd μ hTypeI hPl s_f.2 hsU g
      dsimp only at hcoeff
      rw [← hcoeff]
      have hca : (FourierAlgebra.coeff μ
          (invLp μ (U.symm (DirectIntegralL2.mk (hsBasis he) μPl s_f.1 s_f.2)))
          (invLp μ (U.symm (DirectIntegralL2.mk (hsBasis he) μPl sU hsU)))).toC0 g =
          ⟪invLp μ (U.symm (DirectIntegralL2.mk (hsBasis he) μPl sU hsU)),
            Measure.leftRegular ℂ ℂ μ 2 g
              (invLp μ (U.symm (DirectIntegralL2.mk (hsBasis he) μPl s_f.1 s_f.2)))⟫_ℂ :=
        FourierAlgebra.coeff_apply _ _ g
      change (FourierAlgebra.coeff μ
          (invLp μ (U.symm (DirectIntegralL2.mk (hsBasis he) μPl s_f.1 s_f.2)))
          (invLp μ (U.symm (DirectIntegralL2.mk (hsBasis he) μPl sU hsU)))).toC0 g = _
      rw [hca, ← invLp_rightRegularRep μ g, (invLp μ).inner_map_map]
      have hξ'_eq : U.symm (DirectIntegralL2.mk (hsBasis he) μPl s_f.1 s_f.2) = ξ_f := by
        change U.symm ⟦s_f⟧ = ξ_f
        rw [hs_f_eq, U.symm_apply_apply]
      have hη'_eq : U.symm (DirectIntegralL2.mk (hsBasis he) μPl sU hsU) = ccToL2 μ uStar := by
        apply U.injective
        rw [U.apply_symm_apply]
        exact hUU.symm
      rw [hξ'_eq, hη'_eq, L2.inner_def]
      have hae_in : (fun y : G ↦ ⟪ccToL2 μ uStar y, rightRegularRep μ g ξ_f y⟫_ℂ) =ᵐ[μ]
          fun y : G ↦ uSeq n y⁻¹ * f (y * g) := by
        have h1 := coeFn_ccToL2 μ uStar
        have h2 := coeFn_rightRegularRep μ g ξ_f
        have h3 :=
          (measurePreserving_mul_right μ g).quasiMeasurePreserving.ae_eq_comp hf2.coeFn_toLp
        filter_upwards [h1, h2, h3] with y hy1 hy2 hy3
        simp only [Function.comp_apply] at hy3
        rw [hy1, hy2, hy3, RCLike.inner_apply, mul_comm]
        simp only [uStar, hPl.isUnimodularGroup.haarStar_apply, Complex.star_def,
          Complex.conj_conj]
      rw [integral_congr_ae hae_in]
      have hmp : MeasurePreserving (MeasurableEquiv.inv G) μ μ := Measure.measurePreserving_inv μ
      have hinv := hmp.integral_comp' (g := fun y : G ↦ uSeq n y⁻¹ * f (y * g))
      simpa only [Function.comp_def, MeasurableEquiv.inv_apply, inv_inv] using hinv.symm
    -- Apply Arsac injectivity to `A_n - B_n`.
    have hdiff_meas : WeaklyAEMeasurable e μPl (fun x ↦ (A_n x - B_n x).toContinuousLinearMap) := by
      rw [weaklyAEMeasurable_iff]
      intro i j
      have heq : (fun x : X ↦ ⟪e i x, (A_n x - B_n x).toContinuousLinearMap (e j x)⟫_ℂ) =
          fun x ↦ ⟪e i x, (A_n x).toContinuousLinearMap (e j x)⟫_ℂ -
            ⟪e i x, (B_n x).toContinuousLinearMap (e j x)⟫_ℂ := by
        funext x
        change ⟪e i x, ((A_n x).toContinuousLinearMap - (B_n x).toContinuousLinearMap)
          (e j x)⟫_ℂ = _
        rw [sub_apply, inner_sub_right]
      rw [heq]
      exact ((weaklyAEMeasurable_iff.mp hAn_meas) i j).sub
        ((weaklyAEMeasurable_iff.mp hBn_meas) i j)
    have hdiff_int : Integrable (fun x : X ↦ ‖A_n x - B_n x‖) μPl := by
      refine (hAn_int.add hBn_int).mono' (aestronglyMeasurable_norm_traceClass he hdiff_meas)
        (Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact norm_sub_le (A_n x) (B_n x)
    have hdiff_zero (g : G) :
        ∫ x : X, TauCeti.traceClassTraceCLM ℂ (H x)
          (OperatorIdeal.mulRightCLM (π x g).adjoint (A_n x - B_n x)) ∂μPl = 0 := by
      have hint_tr (G_f : ∀ x : X, OperatorIdeal.TraceClassEnd (H x))
          (hGm : WeaklyAEMeasurable e μPl (fun x ↦ (G_f x).toContinuousLinearMap))
          (hGi : Integrable (fun x : X ↦ ‖G_f x‖) μPl) :
          Integrable (fun x : X ↦ TauCeti.traceClassTraceCLM ℂ (H x)
            (OperatorIdeal.mulRightCLM (π x g).adjoint (G_f x))) μPl := by
        have htr_meas : AEStronglyMeasurable (fun x : X ↦
            TauCeti.traceClassTraceCLM ℂ (H x)
              (OperatorIdeal.mulRightCLM (π x g).adjoint (G_f x))) μPl := by
          have heq : (fun x : X ↦ TauCeti.traceClassTraceCLM ℂ (H x)
                (OperatorIdeal.mulRightCLM (π x g).adjoint (G_f x))) =
              fun x : X ↦ ((G_f x).toContinuousLinearMap ∘L (π x g).adjoint).operatorTrace :=
            funext fun x ↦ by
              rw [TauCeti.traceClassTraceCLM_apply, OperatorIdeal.toContinuousLinearMap_mulRightCLM]
          rw [heq]
          exact aestronglyMeasurable_operatorTrace he
            (fun x ↦ by
              simpa only [OperatorIdeal.toContinuousLinearMap_mulRightCLM] using
                (OperatorIdeal.mulRightCLM (π x g).adjoint (G_f x)).mem_finiteSubmodule)
            (hGm.comp he ((weaklyAEMeasurable_iff.mpr fun i j ↦
              ((hPl.isBoundedMeasurableOpField g).1 (e j)
                (he.isMeasurableSection_apply j) i).aestronglyMeasurable).adjoint))
        refine hGi.mono' htr_meas (Eventually.of_forall fun x ↦ ?_)
        calc ‖TauCeti.traceClassTraceCLM ℂ (H x)
              (OperatorIdeal.mulRightCLM (π x g).adjoint (G_f x))‖
            ≤ ‖TauCeti.traceClassTraceCLM ℂ (H x)‖ *
                ‖OperatorIdeal.mulRightCLM (π x g).adjoint (G_f x)‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ ≤ 1 * (‖(π x g).adjoint‖ * ‖G_f x‖) := by
              refine mul_le_mul TauCeti.norm_traceClassTraceCLM_le ?_ (norm_nonneg _) zero_le_one
              exact ((OperatorIdeal.mulRightCLM (π x g).adjoint).le_opNorm (G_f x)).trans
                (mul_le_mul_of_nonneg_right (OperatorIdeal.norm_mulRightCLM_le _) (norm_nonneg _))
          _ ≤ 1 * (1 * ‖G_f x‖) := by
              have hu' : ‖(π x g).adjoint‖ ≤ 1 := by
                rw [LinearIsometryEquiv.norm_map]; exact (hPl.isUnitary x).norm_le_one g
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hu' (norm_nonneg _)) zero_le_one
          _ = ‖G_f x‖ := by ring
      have hsub_fn : (fun x : X ↦ TauCeti.traceClassTraceCLM ℂ (H x)
            (OperatorIdeal.mulRightCLM (π x g).adjoint (A_n x - B_n x))) =
          fun x ↦ TauCeti.traceClassTraceCLM ℂ (H x)
              (OperatorIdeal.mulRightCLM (π x g).adjoint (A_n x)) -
            TauCeti.traceClassTraceCLM ℂ (H x)
              (OperatorIdeal.mulRightCLM (π x g).adjoint (B_n x)) :=
        funext fun x ↦ by simp only [map_sub]
      rw [hsub_fn, integral_sub (hint_tr A_n hAn_meas hAn_int) (hint_tr B_n hBn_meas hBn_int),
        hPsi_An g, hPsi_Bn g, sub_self]
    have hae_eq := traceClassField_ae_eq_zero_of_inverseFourier_eq_zero hTypeI hPl
      hdiff_meas hdiff_int hdiff_zero
    filter_upwards [hae_eq, huStar_hs] with x hx hx_hs
    have hAB : A_n x = B_n x := sub_eq_zero.mp hx
    have hclm := congrArg TauCeti.OperatorGauge.Carrier.toContinuousLinearMap hAB
    rw [OperatorIdeal.toContinuousLinearMap_mulLeftCLM,
      toContinuousLinearMap_traceClassOfHSProd] at hclm
    simp only [sU] at hclm
    rw [hsMatrixOfOpTotal_of_isHilbertSchmidt he x hx_hs, opOfHSMatrix_hsMatrixOfOp,
      hPl.fiberOp_haarStar, ContinuousLinearMap.adjoint_adjoint] at hclm
    exact hclm
  -- Take `n → ∞` via `tendsto_fiberOp_approxIdentity'` to conclude `(F x).toCLM = T_f x` a.e.
  have hF_eq_Tf : ∀ᵐ x ∂μPl, (F x).toContinuousLinearMap = T_f x := by
    filter_upwards [ae_all_iff.mpr hmul_ae] with x hx
    refine ContinuousLinearMap.ext fun v ↦ ?_
    have hlimF := tendsto_fiberOp_approxIdentity' hPl hu_int hu_norm hu_supp x
      ((F x).toContinuousLinearMap v)
    have hlimT := tendsto_fiberOp_approxIdentity' hPl hu_int hu_norm hu_supp x (T_f x v)
    have heq_seq : (fun n ↦ hPl.fiberOp (uSeq n) x ((F x).toContinuousLinearMap v)) =
        fun n ↦ hPl.fiberOp (uSeq n) x (T_f x v) :=
      funext fun n ↦ congrArg (fun T : H x →L[ℂ] H x ↦ T v) (hx n)
    rw [heq_seq] at hlimF
    exact tendsto_nhds_unique hlimF hlimT
  refine ⟨hf2, ?_, ?_⟩
  · filter_upwards [hTf_eq_int, hF_eq_Tf] with x h1 h2 v
    rw [h1 v, h2]
  · refine s_f.2.2.congr ?_
    filter_upwards [hF_eq_Tf] with x hx
    rw [hx, hilbertSchmidtNorm_opOfHSMatrix]

end StinespringInversion

end Plancherel

end TopologicalGroup

end PaperLib
