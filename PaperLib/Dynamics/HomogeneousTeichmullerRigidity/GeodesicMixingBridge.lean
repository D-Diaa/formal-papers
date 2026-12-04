module

public import PaperLib.Dynamics.Birkhoff.FlowErgodic.ErgodicTheorem
public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.AffineStratum
public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.ParabolicDisintegration

import PaperLib.Dynamics.Homogeneous.Mautner
import PaperLib.Dynamics.Homogeneous.QuotientMeasure
import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.PeriodChartLinearity
import PaperLib.MeasureTheory.Constructions.OpenSection
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Geodesic Strong Mixing and Hopf–Cone–Fubini Reduction

Under standard Lean axioms, dynamical and measure-theoretic bridge reducing the Masur–Veech
geodesic strong mixing
theorem on any `Dynamics.IsIntegralPeriodManifold` to local stable-leaf invariance of forward
Birkhoff averages:

1. **Weak-limit Mautner mixing bridge (`Dynamics.isStrongMixingFlow_sl2Geodesic_of_ergodicSMul`)**:
   via sequential Banach–Alaoglu on separable Hilbert subspaces and
   `Dynamics.sl2_apply_eq_self_of_tendsto_weak_sl2Geodesic_atBot`, $\mathrm{SL}_2(\mathbb{R})$-
   ergodicity implies strong mixing of the geodesic flow `sl2Geodesic t • ·`.
2. **Full-support affine measures and Hopf–Cone–Fubini reduction**:
   any full-support `Dynamics.IsAffineInvariantMeasure` has full dimension `d` and locally agrees
   with a positive finite multiple of Lebesgue measure in every period chart; combining forward and
   backward continuous-time Birkhoff limits (`ae_tendsto_flowBirkhoffAverage_condExp`),
   $\pi/2$-rotation symmetry, Fubini, connectedness, and $C_c$-density in $L^1$ reduces
   $\mathrm{SL}_2(\mathbb{R})$-ergodicity to local stable-leaf invariance.

## Main declarations

- `Dynamics.isStrongMixingFlow_sl2Geodesic_of_ergodicSMul`
- `Dynamics.map_chart_homogeneousConeMeasure_eq_smul_volume`
- `Dynamics.ae_homogeneousConeMeasure_iff_ae_unitArea`
- `Dynamics.ergodicSMul_sl2_of_stableLeaf_birkhoff_eq`
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped Dynamics ENNReal MatrixGroups NNReal Pointwise InnerProductSpace

namespace Dynamics

/-! ### 1. Hilbert weak sequential compactness and $\mathrm{SL}_2(\mathbb{R})$-ergodicity -/

section GeodesicStrongMixing

private lemma exists_subseq_tendsto_weak_of_bdd {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] {u : ℕ → V} {R : ℝ} (hu : ∀ n, ‖u n‖ ≤ R) :
    ∃ (φ : ℕ → ℕ) (w : V), StrictMono φ ∧
      ∀ z : V, Tendsto (fun k ↦ ⟪u (φ k), z⟫_ℂ) atTop (𝓝 ⟪w, z⟫_ℂ) := by
  let K : Submodule ℂ V := (Submodule.span ℂ (Set.range u)).topologicalClosure
  have hK_closed : IsClosed (K : Set V) :=
    Submodule.isClosed_topologicalClosure (Submodule.span ℂ (Set.range u))
  have : CompleteSpace K := hK_closed.completeSpace_coe
  have hK_sep : TopologicalSpace.IsSeparable (K : Set V) :=
    (Set.countable_range u).isSeparable.span.closure
  have : TopologicalSpace.SeparableSpace K := hK_sep.separableSpace
  have hK_proj : K.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace K
  let uK : ℕ → K := fun n ↦
    ⟨u n, Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨n, rfl⟩)⟩
  let ℓseq : ℕ → WeakDual ℂ K := fun n ↦ StrongDual.toWeakDual (InnerProductSpace.toDual ℂ K (uK n))
  have hmem : ∀ n, ℓseq n ∈ WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℂ K) R := by
    intro n
    simp only [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right, ℓseq,
      StrongDual.toStrongDual_toWeakDual]
    rw [LinearIsometryEquiv.norm_map]
    exact hu n
  obtain ⟨ℓ, _, φ, hφ_mono, hφ_lim⟩ :=
    (WeakDual.isSeqCompact_closedBall (𝕜 := ℂ) (E := K) 0 R) hmem
  let wK : K := (InnerProductSpace.toDual ℂ K).symm (WeakDual.toStrongDual ℓ)
  refine ⟨φ, (wK : V), hφ_mono, fun z ↦ ?_⟩
  let zK : K := K.orthogonalProjectionOnto z
  have hdecomp : z = (zK : V) + (z - (zK : V)) := by abel
  have horth : z - (zK : V) ∈ Kᗮ := Submodule.sub_starProjection_mem_orthogonal z
  have hinner_eq (x : K) : ⟪(x : V), z⟫_ℂ = ⟪x, zK⟫_ℂ := by
    conv_lhs => rw [hdecomp]
    rw [inner_add_right, horth (x : V) x.2, add_zero]; rfl
  have hlim_zK : Tendsto (fun k ↦ ℓseq (φ k) zK) atTop (𝓝 (ℓ zK)) :=
    (WeakDual.eval_continuous (𝕜 := ℂ) zK).continuousAt.tendsto.comp hφ_lim
  refine hlim_zK.congr' (Eventually.of_forall fun k ↦ ?_) |>.trans ?_
  · dsimp only [Function.comp_apply, ℓseq]
    rw [show (StrongDual.toWeakDual (InnerProductSpace.toDual ℂ K (uK (φ k)))) zK =
      InnerProductSpace.toDual ℂ K (uK (φ k)) zK from rfl,
      InnerProductSpace.toDual_apply_apply, ← hinner_eq (uK (φ k))]
  · rw [show ℓ zK = (InnerProductSpace.toDual ℂ K wK) zK by
      change (WeakDual.toStrongDual ℓ) zK = _
      rw [LinearIsometryEquiv.apply_symm_apply],
      InnerProductSpace.toDual_apply_apply, ← hinner_eq wK]

private lemma tendsto_inner_koopmanMeanZeroRep_sl2Geodesic_zero
    {Y : Type*} [TopologicalSpace Y] [R1Space Y] [MeasurableSpace Y] [BorelSpace Y]
    [MulAction SL(2, ℝ) Y] [ContinuousSMul SL(2, ℝ) Y]
    {ν : Measure Y} [IsProbabilityMeasure ν] [ν.InnerRegularCompactLTTop]
    [ErgodicSMul SL(2, ℝ) Y ν] (u v : meanZeroLp ℂ ν) :
    Tendsto (fun t : ℝ ↦
      ⟪koopmanMeanZeroRep ℂ ν SL(2, ℝ) (sl2Geodesic (-t)) u, v⟫_ℂ) atTop (𝓝 0) := by
  have : CompleteSpace (meanZeroLp ℂ ν) := (isClosed_meanZeroLp ℂ ν).completeSpace_coe
  have hu0 := isUnitary_koopmanMeanZeroRep ℂ ν SL(2, ℝ)
  have hsc0 : (koopmanMeanZeroRep ℂ ν SL(2, ℝ)).IsJointlyContinuous :=
    hu0.isJointlyContinuous_iff_forall_continuous_apply.mpr fun w ↦
      Topology.IsInducing.subtypeVal.continuous_iff.mpr <|
        ((isJointlyContinuous_koopmanRep SL(2, ℝ) ν ℂ ℂ).continuous_apply w.1).congr fun g ↦
          (coe_koopmanMeanZeroRep_apply ℂ ν g w).symm
  have hbot_top : ((koopmanMeanZeroRep ℂ ν SL(2, ℝ)).restrict
      (⊤ : Subgroup SL(2, ℝ)).subtype).invariants = ⊥ :=
    (ergodicSMul_subgroup_iff_invariants_meanZeroLp_eq_bot ℂ ν ⊤).mp ⟨fun {_} hA hinv ↦
      ErgodicSMul.aeconst_of_forall_preimage_smul_ae_eq hA fun g ↦ hinv ⟨g, Subgroup.mem_top g⟩⟩
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hfreq⟩ := hnot
  choose t ht_ge ht_far using fun n : ℕ ↦ hfreq (n : ℝ)
  have hτ_bot : Tendsto (fun n : ℕ ↦ -(t n)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp (tendsto_atTop_mono ht_ge tendsto_natCast_atTop_atTop)
  have hbdd : ∀ n : ℕ, ‖koopmanMeanZeroRep ℂ ν SL(2, ℝ) (sl2Geodesic (-(t n))) u‖ ≤ ‖u‖ := fun n ↦
    (hu0.norm_map _ u).le
  obtain ⟨φ, w, hφ_mono, hw⟩ := exists_subseq_tendsto_weak_of_bdd hbdd
  have hsl2 := sl2_apply_eq_self_of_tendsto_weak_sl2Geodesic_atBot hu0 hsc0
    (hτ_bot.comp hφ_mono.tendsto_atTop) hw
  have hw_inv : w ∈ ((koopmanMeanZeroRep ℂ ν SL(2, ℝ)).restrict
      (⊤ : Subgroup SL(2, ℝ)).subtype).invariants :=
    (ContRepresentation.mem_invariants w).mpr fun g ↦ hsl2 g.1
  rw [hbot_top, Submodule.mem_bot] at hw_inv
  have hv_zero : Tendsto (fun k : ℕ ↦
      ‖⟪koopmanMeanZeroRep ℂ ν SL(2, ℝ) (sl2Geodesic (-(t (φ k)))) u, v⟫_ℂ‖) atTop (𝓝 0) := by
    simpa [hw_inv] using (hw v).norm
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hv_zero) ε hε
  have hlt := hN N le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hlt
  have hge := ht_far (φ N)
  rw [dist_zero_right] at hge
  linarith

private lemma lp_const_eq_smul_one_complex {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    [IsProbabilityMeasure ν] (c : ℂ) : Lp.const 2 ν c =
    c • indicatorConstLp 2 MeasurableSet.univ (measure_ne_top ν Set.univ) (1 : ℂ) := by
  rw [indicatorConstLp_univ]; simpa using (Lp.constₗ 2 ν ℂ).map_smul c (1 : ℂ)

private lemma inner_const_left_eq_zero_meanZero {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    [IsProbabilityMeasure ν] (c : ℂ) {u : Lp ℂ 2 ν} (hu : u ∈ meanZeroLp ℂ ν) :
    ⟪Lp.const 2 ν c, u⟫_ℂ = 0 := by
  rw [lp_const_eq_smul_one_complex c, inner_smul_left, L2.inner_indicatorConstLp_one .univ
    (measure_ne_top ν _) u, Measure.restrict_univ, (mem_meanZeroLp_iff ℂ ν).mp hu, mul_zero]

private lemma sub_integral_const_mem_meanZero {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    [IsProbabilityMeasure ν] (f : Lp ℂ 2 ν) :
    f - Lp.const 2 ν (∫ x, f x ∂ν) ∈ meanZeroLp ℂ ν := by
  rw [mem_meanZeroLp_iff, integral_congr_ae (Lp.coeFn_sub f _),
    integral_sub' ((Lp.memLp f).integrable one_le_two) ((Lp.memLp _).integrable one_le_two),
    ← indicatorConstLp_univ, integral_indicatorConstLp .univ (measure_ne_top ν _), probReal_univ,
    one_smul, sub_self]

/-- **Mautner $\mathrm{SL}_2(\mathbb{R})$-ergodicity to geodesic strong mixing**: on any $R_1$
Borel probability space with a continuous $\mathrm{SL}_2(\mathbb{R})$-action and a compact-inner-
regular ergodic measure `ν`, the geodesic flow `fun t y ↦ sl2Geodesic t • y` is strongly mixing. -/
theorem isStrongMixingFlow_sl2Geodesic_of_ergodicSMul
    {Y : Type*} [TopologicalSpace Y] [R1Space Y] [MeasurableSpace Y] [BorelSpace Y]
    [MulAction SL(2, ℝ) Y] [ContinuousSMul SL(2, ℝ) Y]
    {ν : Measure Y} [IsProbabilityMeasure ν] [ν.InnerRegularCompactLTTop]
    [ErgodicSMul SL(2, ℝ) Y ν] :
    IsStrongMixingFlow (fun t (y : Y) ↦ sl2Geodesic t • y) ν := by
  rw [isStrongMixingFlow_iff_toReal]
  intro A B hA hB
  let uA : Lp ℂ 2 ν := indicatorConstLp 2 hA (measure_ne_top ν A) (1 : ℂ)
  let uB : Lp ℂ 2 ν := indicatorConstLp 2 hB (measure_ne_top ν B) (1 : ℂ)
  let cA : ℂ := ∫ y, uA y ∂ν
  let cB : ℂ := ∫ y, uB y ∂ν
  let uA₀ : meanZeroLp ℂ ν := ⟨uA - Lp.const 2 ν cA, sub_integral_const_mem_meanZero uA⟩
  let uB₀ : meanZeroLp ℂ ν := ⟨uB - Lp.const 2 ν cB, sub_integral_const_mem_meanZero uB⟩
  have hIA : cA = (ν.real A : ℂ) := by
    simpa [cA, uA, RCLike.ofReal_alg] using
      integral_indicatorConstLp hA (measure_ne_top ν A) (1 : ℂ)
  have hIB : cB = (ν.real B : ℂ) := by
    simpa [cB, uB, RCLike.ofReal_alg] using
      integral_indicatorConstLp hB (measure_ne_top ν B) (1 : ℂ)
  have hconst_rep (g : SL(2, ℝ)) (c : ℂ) :
      koopmanRep SL(2, ℝ) ν ℂ ℂ g (Lp.const 2 ν c) = Lp.const 2 ν c := by
    rw [koopmanRep_apply, ← indicatorConstLp_univ]
    exact Lp.indicatorConstLp_compMeasurePreserving .univ (measure_ne_top ν _) c
      (measurePreserving_smul g⁻¹ ν)
  have hid (t : ℝ) : (ν ((sl2Geodesic t • ·) ⁻¹' A ∩ B)).toReal =
      (ν A).toReal * (ν B).toReal +
        (⟪koopmanMeanZeroRep ℂ ν SL(2, ℝ) (sl2Geodesic (-t)) uA₀, uB₀⟫_ℂ).re := by
    have hterm : (⟪koopmanRep SL(2, ℝ) ν ℂ ℂ (sl2Geodesic (-t)) uA, uB⟫_ℂ).re =
        (ν ((sl2Geodesic t • ·) ⁻¹' A ∩ B)).toReal := by
      rw [koopmanRep_apply, show (sl2Geodesic (-t))⁻¹ = sl2Geodesic t by simp,
        Lp.indicatorConstLp_compMeasurePreserving hA (measure_ne_top ν A) (1 : ℂ)
          (measurePreserving_smul (sl2Geodesic t) ν),
        L2.inner_indicatorConstLp_one_indicatorConstLp_one
          (hA.preimage (measurable_const_smul _)) hB]
      simp [Measure.real]
    rw [← hterm]
    have hsplit : ⟪koopmanRep SL(2, ℝ) ν ℂ ℂ (sl2Geodesic (-t)) uA, uB⟫_ℂ =
        star cA * cB + ⟪koopmanMeanZeroRep ℂ ν SL(2, ℝ) (sl2Geodesic (-t)) uA₀, uB₀⟫_ℂ := by
      conv_lhs =>
        rw [(add_sub_cancel (Lp.const 2 ν cA) uA).symm,
          (add_sub_cancel (Lp.const 2 ν cB) uB).symm]
      rw [map_add, hconst_rep, inner_add_left, inner_add_right, inner_add_right]
      have h1 : ⟪Lp.const 2 ν cA, uB₀.1⟫_ℂ = 0 := inner_const_left_eq_zero_meanZero cA uB₀.2
      have h2 : ⟪koopmanRep SL(2, ℝ) ν ℂ ℂ (sl2Geodesic (-t)) uA₀.1, Lp.const 2 ν cB⟫_ℂ = 0 :=
        inner_eq_zero_symm.mp
          (inner_const_left_eq_zero_meanZero cB (koopmanRep_mem_meanZeroLp ℂ ν uA₀.2 _))
      have h3 : ⟪Lp.const 2 ν cA, Lp.const 2 ν cB⟫_ℂ = star cA * cB := by
        rw [lp_const_eq_smul_one_complex (ν := ν) cA, lp_const_eq_smul_one_complex (ν := ν) cB,
          inner_smul_left, inner_smul_right, L2.inner_indicatorConstLp_one .univ
            (measure_ne_top ν _), Measure.restrict_univ,
          integral_indicatorConstLp .univ (measure_ne_top ν _), probReal_univ, one_smul,
          RCLike.star_def, mul_one]
      rw [h1, h2, h3, Submodule.coe_inner, coe_koopmanMeanZeroRep_apply]; ring
    rw [hsplit, Complex.add_re, hIA, hIB, RCLike.star_def, Complex.conj_ofReal,
      ← Complex.ofReal_mul, Complex.ofReal_re, Measure.real, Measure.real]
  simp_rw [hid]
  have hlim := (Complex.continuous_re.tendsto 0).comp
    (tendsto_inner_koopmanMeanZeroRep_sl2Geodesic_zero uA₀ uB₀)
  simpa only [Function.comp_def, Complex.zero_re, add_zero] using tendsto_const_nhds.add hlim

end GeodesicStrongMixing

/-! ### 2. Full-support affine invariant measures and radial a.e. equivalence -/

section FullSupportAffineMeasure

private def glIntAct {d : ℕ} (M : Matrix.GeneralLinearGroup (Fin d) ℤ) :
    PeriodSpace d →ₗ[ℝ] PeriodSpace d where
  toFun z := ((M.map (Int.castRingHom ℝ)).1.mulVec z.1, (M.map (Int.castRingHom ℝ)).1.mulVec z.2)
  map_add' z w := by ext <;> simp [Matrix.mulVec_add]
  map_smul' c z := by ext <;> simp [Matrix.mulVec_smul]

private lemma glIntAct_one {d : ℕ} (z : PeriodSpace d) :
    glIntAct (1 : Matrix.GeneralLinearGroup (Fin d) ℤ) z = z := by
  ext <;> simp [glIntAct]

private lemma glIntAct_mul {d : ℕ} (M N : Matrix.GeneralLinearGroup (Fin d) ℤ) (z : PeriodSpace d) :
    glIntAct (M * N) z = glIntAct M (glIntAct N z) := by
  ext <;> simp [glIntAct, Matrix.mulVec_mulVec]

private lemma ae_ae_of_ae_prod_swap {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SigmaFinite μ] [SigmaFinite ν]
    {p : α × β → Prop} (h : ∀ᵐ z ∂μ.prod ν, p z) :
    ∀ᵐ y ∂ν, ∀ᵐ x ∂μ, p (x, y) := by
  obtain ⟨s, hs_sub, hs_meas, hs_zero⟩ := exists_measurable_superset_of_null (ae_iff.mp h)
  have hswap : ∀ᵐ z ∂ν.prod μ, p (Prod.swap z) := by
    refine ae_iff.mpr (measure_mono_null (t := Prod.swap ⁻¹' s) (fun z hz ↦ hs_sub hz) ?_)
    rw [← Measure.map_apply measurable_swap hs_meas, Measure.prod_swap]
    exact hs_zero
  exact Measure.ae_ae_of_ae_prod hswap

/-- For any `1 ≤ m` and `σ`-finite `ν` on `unitAreaLocus A`, a radially invariant property holds
`homogeneousConeMeasure A m ν`-a.e. on `X` if and only if it holds `ν`-a.e. on `unitAreaLocus A`. -/
theorem ae_homogeneousConeMeasure_iff_ae_unitArea {X : Type*} [TopologicalSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [IsQuadraticConeScaling A]
    {m : ℕ} (hm : 1 ≤ m) {ν : Measure (unitAreaLocus A)} [SigmaFinite ν]
    {P : X → Prop} (hP : ∀ (r : {r : ℝ // 0 < r}) (x : X), P (r • x) ↔ P x) :
    (∀ᵐ x ∂homogeneousConeMeasure A m ν, P x) ↔ ∀ᵐ y : unitAreaLocus A ∂ν, P (y : X) := by
  let e := radialConeHomeomorph A
  have hmap : homogeneousConeMeasure A m ν = Measure.map e ((radialWeightMeasure m).prod ν) := rfl
  constructor
  · intro h
    obtain ⟨M, hM_sub, hM_meas, hM_zero⟩ := exists_measurable_superset_of_null (ae_iff.mp h)
    have hM'_zero : ((radialWeightMeasure m).prod ν) (e ⁻¹' M) = 0 := by
      rwa [hmap, Measure.map_apply e.continuous.measurable hM_meas] at hM_zero
    have hae_prod : ∀ᵐ p : {r : ℝ // 0 < r} × unitAreaLocus A ∂(radialWeightMeasure m).prod ν,
        p ∉ e ⁻¹' M := by
      rw [ae_iff]
      simpa only [not_not, Set.ofPred_mem_eq] using hM'_zero
    have hswap : ∀ᵐ y : unitAreaLocus A ∂ν,
        ∀ᵐ r : {r : ℝ // 0 < r} ∂radialWeightMeasure m, (r, y) ∉ e ⁻¹' M :=
      ae_ae_of_ae_prod_swap hae_prod
    have hne_zero : radialWeightMeasure m Set.univ ≠ 0 := by
      have hpos : 0 < radialWeightMeasure m (Iic (1 : {r : ℝ // 0 < r})) := by
        rw [radialWeightMeasure_apply_Iic hm 1]; simp
      exact (lt_of_lt_of_le hpos (measure_mono (Set.subset_univ _))).ne'
    filter_upwards [hswap] with y hy
    have hne : {r : {r : ℝ // 0 < r} | (r, y) ∉ e ⁻¹' M}.Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      have hzero : radialWeightMeasure m Set.univ = 0 := by
        have := ae_iff.mp hy
        have heq : {r : {r : ℝ // 0 < r} | ¬ (r, y) ∉ e ⁻¹' M} = Set.univ := by
          ext r; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
          intro hnot; exact Set.eq_empty_iff_forall_notMem.mp hemp r hnot
        rwa [heq] at this
      exact hne_zero hzero
    obtain ⟨r, hr⟩ := hne
    have hPr : P (r • (y : X)) := by
      by_contra hnot
      exact hr (hM_sub hnot)
    exact (hP r (y : X)).mp hPr
  · intro h
    obtain ⟨N, hN_sub, hN_meas, hN_zero⟩ := exists_measurable_superset_of_null (ae_iff.mp h)
    let M : Set X := e '' (Set.univ ×ˢ N)
    have hM_meas : MeasurableSet M :=
      e.toMeasurableEquiv.measurableEmbedding.measurableSet_image.mpr
        (MeasurableSet.univ.prod hN_meas)
    have hM_zero : homogeneousConeMeasure A m ν M = 0 := by
      rw [hmap, Measure.map_apply e.continuous.measurable hM_meas,
        Set.preimage_image_eq _ e.injective, Measure.prod_prod, hN_zero, mul_zero]
    refine ae_iff.mpr (measure_mono_null (fun x hx ↦ ?_) hM_zero)
    refine ⟨e.symm x, ⟨trivial, hN_sub ?_⟩, e.apply_symm_apply x⟩
    intro hPy
    have hx_eq : x = (e.symm x).1 • ((e.symm x).2 : X) := (e.apply_symm_apply x).symm
    exact hx (hx_eq ▸ (hP (e.symm x).1 ((e.symm x).2 : X)).mpr hPy)

private lemma map_glIntAct_volume {d : ℕ} (γ : Matrix.GeneralLinearGroup (Fin d) ℤ) :
    Measure.map (glIntAct γ) (volume : Measure (PeriodSpace d)) = volume := by
  have hdet_int : IsUnit (Matrix.det γ.1) :=
    (Matrix.isUnit_iff_isUnit_det γ.1).mp γ.isUnit
  have hdet_sq : (Matrix.det ((γ.map (Int.castRingHom ℝ)).1)) ^ 2 = 1 := by
    have hcast : Matrix.det ((γ.map (Int.castRingHom ℝ)).1) = ((Matrix.det γ.1 : ℤ) : ℝ) := by
      simpa using ((Int.castRingHom ℝ).map_det γ.1).symm
    rw [hcast]
    rcases Int.isUnit_iff.mp hdet_int with h1 | hm1
    · simp [h1]
    · simp [hm1]
  let f : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) := (γ.map (Int.castRingHom ℝ)).1.mulVecLin
  have hgl_eq : glIntAct γ = LinearMap.prodMap f f := by
    ext ⟨u, v⟩ <;> rfl
  have hdet_gl : LinearMap.det (glIntAct γ) = 1 := by
    rw [hgl_eq, LinearMap.det_prodMap]
    change LinearMap.det (Matrix.toLin' (γ.map (Int.castRingHom ℝ)).1) *
      LinearMap.det (Matrix.toLin' (γ.map (Int.castRingHom ℝ)).1) = 1
    rw [LinearMap.det_toLin', ← sq]
    exact hdet_sq
  have : (volume : Measure (PeriodSpace d)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure volume volume
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume (by rw [hdet_gl]; exact one_ne_zero),
    hdet_gl, inv_one, abs_one, ENNReal.ofReal_one, one_smul]

/-- **Local Lebesgue equivalence of full-support affine invariant measures**: for any full-support
affine invariant probability measure `ν` on an integral period manifold of dimension `d ≥ 1`, every
period chart `e` admits near each `x₀ ∈ e.source` an open neighborhood `U ⊆ e.source` and a finite
nonzero scalar `C` such that `Measure.map e ((homogeneousConeMeasure A d ν).restrict U) =
C • volume.restrict (e '' U)`. -/
theorem map_chart_homogeneousConeMeasure_eq_smul_volume {d : ℕ} {X : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [ChartedSpace (PeriodSpace d) X] [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X]
    {A : X → ℝ} [hpm : IsIntegralPeriodManifold d X A]
    {ν : Measure (unitAreaLocus A)} (hν : IsAffineInvariantMeasure d A ν)
    (hsupp : ν.support = Set.univ)
    {e : OpenPartialHomeomorph X (PeriodSpace d)} (he : e ∈ atlas (PeriodSpace d) X)
    {x₀ : X} (hx₀ : x₀ ∈ e.source) :
    ∃ (U : Set X) (C : ℝ≥0∞), IsOpen U ∧ x₀ ∈ U ∧ U ⊆ e.source ∧ C ≠ 0 ∧ C ≠ ⊤ ∧
      Measure.map e ((homogeneousConeMeasure A d ν).restrict U) =
        C • (volume : Measure (PeriodSpace d)).restrict (e '' U) := by
  have : IsQuadraticConeScaling A := hpm.isQuadraticConeScaling
  have : (volume : Measure (PeriodSpace d)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure volume volume
  obtain ⟨_, _, _, _, m, hm1, hmd, hloc⟩ := (isAffineInvariantMeasure_iff (d := d)).mp hν
  have hcone_univ : radialConeMap A '' (Set.univ ×ˢ ν.support) = Set.univ := by
    rw [hsupp, Set.univ_prod_univ, Set.image_univ, ← radialConeHomeomorph_def]
    exact (radialConeHomeomorph A).surjective.range_eq
  obtain ⟨e₀, he₀, hx₀_e₀, k, V, U₀, c, μV, hk_pos, hV_dim, hU₀_open, hx₀_U₀, hU₀_sub,
    hc_haar, hsupp_eq, hmeas_eq⟩ := hloc x₀ (by rw [hcone_univ]; trivial)
  have himg_open : IsOpen (e₀ '' U₀) := e₀.isOpen_image_of_subset_source hU₀_open hU₀_sub
  have himg_pos : 0 < (volume : Measure (PeriodSpace d)) (e₀ '' U₀) :=
    himg_open.measure_pos volume ⟨e₀ x₀, x₀, hx₀_U₀, rfl⟩
  have himg_sub : e₀ '' U₀ ⊆ ⋃ j : Fin k, (complexifiedSubspace (V j) : Set (PeriodSpace d)) := by
    rw [hcone_univ, Set.inter_univ] at hsupp_eq
    intro z hz
    have : z ∈ e₀ '' U₀ ∩ ⋃ j : Fin k, (complexifiedSubspace (V j) : Set (PeriodSpace d)) := by
      rwa [← hsupp_eq]
    exact this.2
  have hm_eq_d : m = d := by
    by_contra hne
    have hlt : m < d := lt_of_le_of_ne hmd hne
    have hnull : (volume : Measure (PeriodSpace d))
        (⋃ j : Fin k, (complexifiedSubspace (V j) : Set (PeriodSpace d))) = 0 := by
      refine measure_iUnion_null fun j ↦ Measure.addHaar_submodule volume _ ?_
      intro htop
      have hfin := congrArg (fun S : Submodule ℝ (PeriodSpace d) ↦ Module.finrank ℝ S) htop
      rw [finrank_complexifiedSubspace, hV_dim j, finrank_top,
        Module.finrank_prod, Module.finrank_fin_fun] at hfin
      omega
    exact himg_pos.ne' (measure_mono_null himg_sub hnull)
  rcases hm_eq_d.symm with rfl
  have hV_top : ∀ j : Fin k, V j = ⊤ := fun j ↦
    Submodule.eq_top_of_finrank_eq ((hV_dim j).trans (Module.finrank_fin_fun ℝ).symm)
  have hcomp_top : ∀ j : Fin k, complexifiedSubspace (V j) = ⊤ := fun j ↦ by
    ext ⟨u, v⟩; simp [hV_top j]
  have hhaar_j : ∀ j : Fin k,
      ∃ a : ℝ≥0, a ≠ 0 ∧ Measure.map Subtype.val (μV j) = (a : ℝ≥0∞) • volume := by
    intro j
    have _ : (μV j).IsAddHaarMeasure := (hc_haar j).2.2
    let eV : complexifiedSubspace (V j) ≃L[ℝ] PeriodSpace d :=
      (LinearEquiv.ofTop (complexifiedSubspace (V j)) (hcomp_top j)).toContinuousLinearEquiv
    have heV_val : (eV : complexifiedSubspace (V j) → PeriodSpace d) = Subtype.val := rfl
    have hmap_haar : (Measure.map Subtype.val (μV j)).IsAddHaarMeasure := by
      rw [← heV_val]
      exact eV.isAddHaarMeasure_map (μV j)
    let a : ℝ≥0 := Measure.addHaarScalarFactor (Measure.map Subtype.val (μV j)) volume
    have ha_pos : 0 < a := Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _
    exact ⟨a, ha_pos.ne', Measure.isAddLeftInvariant_eq_smul _ _⟩
  choose a ha_ne ha_eq using hhaar_j
  let C : ℝ≥0∞ := ∑ j : Fin k, c j * (a j : ℝ≥0∞)
  have hC_ne0 : C ≠ 0 := by
    intro h0
    have j0 : Fin k := ⟨0, hk_pos⟩
    have hle : c j0 * (a j0 : ℝ≥0∞) ≤ C :=
      Finset.single_le_sum (f := fun j ↦ c j * (a j : ℝ≥0∞)) (fun _ _ ↦ bot_le)
        (Finset.mem_univ j0)
    rw [h0, nonpos_iff_eq_zero, mul_eq_zero] at hle
    rcases hle with hc0 | ha0
    · exact (hc_haar j0).1 hc0
    · exact ha_ne j0 (ENNReal.coe_eq_zero.mp ha0)
  have hC_netop : C ≠ ⊤ := ne_of_lt
    (ENNReal.sum_lt_top.mpr fun j _ ↦ ENNReal.mul_lt_top (hc_haar j).2.1.lt_top ENNReal.coe_lt_top)
  have hmeas_e₀ : Measure.map e₀ ((homogeneousConeMeasure A d ν).restrict U₀) =
      C • (volume : Measure (PeriodSpace d)).restrict (e₀ '' U₀) := by
    rw [hmeas_eq]
    calc ∑ j : Fin k, c j • (Measure.map Subtype.val (μV j)).restrict (e₀ '' U₀)
        = ∑ j : Fin k, (c j * (a j : ℝ≥0∞)) •
            (volume : Measure (PeriodSpace d)).restrict (e₀ '' U₀) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [ha_eq j, Measure.restrict_smul, smul_smul]
      _ = C • (volume : Measure (PeriodSpace d)).restrict (e₀ '' U₀) := by
          rw [← Finset.sum_smul]
  obtain ⟨W, γ, hW_open, hx₀_W, hW_sub, hW_eq⟩ :=
    hpm.integral_transitions e₀ e he₀ he x₀ ⟨hx₀_e₀, hx₀⟩
  let U : Set X := U₀ ∩ W
  have hU_open : IsOpen U := hU₀_open.inter hW_open
  have hx₀_U : x₀ ∈ U := ⟨hx₀_U₀, hx₀_W⟩
  have hU_sub_U₀ : U ⊆ U₀ := Set.inter_subset_left
  have hU_sub_e₀ : U ⊆ e₀.source := hU_sub_U₀.trans hU₀_sub
  have hU_sub_e : U ⊆ e.source := Set.inter_subset_right.trans (hW_sub.trans Set.inter_subset_right)
  have hU_img_open : IsOpen (e₀ '' U) := e₀.isOpen_image_of_subset_source hU_open hU_sub_e₀
  have hU_eimg_open : IsOpen (e '' U) := e.isOpen_image_of_subset_source hU_open hU_sub_e
  have he₀_aem_U : AEMeasurable e₀ ((homogeneousConeMeasure A d ν).restrict U) :=
    (e₀.continuousOn.mono hU_sub_e₀).aemeasurable hU_open.measurableSet
  have he₀_aem_U₀ : AEMeasurable e₀ ((homogeneousConeMeasure A d ν).restrict U₀) :=
    (e₀.continuousOn.mono hU₀_sub).aemeasurable hU₀_open.measurableSet
  have he_aem_U : AEMeasurable e ((homogeneousConeMeasure A d ν).restrict U) :=
    (e.continuousOn.mono hU_sub_e).aemeasurable hU_open.measurableSet
  have hmeas_e₀_U : Measure.map e₀ ((homogeneousConeMeasure A d ν).restrict U) =
      C • (volume : Measure (PeriodSpace d)).restrict (e₀ '' U) := by
    ext s hs
    have hset_eq : e₀ ⁻¹' (s ∩ e₀ '' U) ∩ U₀ = e₀ ⁻¹' s ∩ U := by
      ext y; simp only [Set.mem_inter_iff, Set.mem_preimage]
      refine ⟨fun ⟨⟨hys, ⟨z, hzU, hzeq⟩⟩, hyU₀⟩ ↦ ?_,
        fun ⟨hys, hyU⟩ ↦ ⟨⟨hys, y, hyU, rfl⟩, hU_sub_U₀ hyU⟩⟩
      have hzy : z = y := e₀.injOn (hU_sub_e₀ hzU) (hU₀_sub hyU₀) hzeq
      exact ⟨hys, hzy ▸ hzU⟩
    rw [Measure.map_apply_of_aemeasurable he₀_aem_U hs,
      Measure.restrict_apply' hU_open.measurableSet,
      ← hset_eq, ← Measure.restrict_apply' hU₀_open.measurableSet,
      ← Measure.map_apply_of_aemeasurable he₀_aem_U₀ (hs.inter hU_img_open.measurableSet),
      hmeas_e₀, smul_apply, smul_eq_mul, smul_apply, smul_eq_mul,
      Measure.restrict_apply (hs.inter hU_img_open.measurableSet), Measure.restrict_apply hs,
      Set.inter_assoc, Set.inter_eq_left.mpr (Set.image_mono hU_sub_U₀)]
  have hgl_inj : Function.Injective (glIntAct γ) := by
    intro z₁ z₂ h
    have h1 := congrArg (glIntAct γ⁻¹) h
    simpa [← glIntAct_mul, glIntAct_one] using h1
  have hgl_img : glIntAct γ '' (e₀ '' U) = e '' U := by
    ext z; simp only [Set.mem_image]
    refine ⟨fun ⟨w, ⟨y, hyU, hyw⟩, hzw⟩ ↦ ⟨y, hyU, ?_⟩,
      fun ⟨y, hyU, hzy⟩ ↦ ⟨e₀ y, ⟨y, hyU, rfl⟩, ?_⟩⟩
    · rw [← hzw, ← hyw]; exact hW_eq y hyU.2
    · rw [← hzy]; exact (hW_eq y hyU.2).symm
  refine ⟨U, C, hU_open, hx₀_U, hU_sub_e, hC_ne0, hC_netop, ?_⟩
  ext s hs
  have hpre_eq : e ⁻¹' s ∩ U = e₀ ⁻¹' (glIntAct γ ⁻¹' s) ∩ U := by
    ext y; simp only [Set.mem_inter_iff, Set.mem_preimage]
    exact ⟨fun ⟨hys, hyU⟩ ↦ ⟨by simpa [glIntAct, hW_eq y hyU.2] using hys, hyU⟩,
      fun ⟨hys, hyU⟩ ↦ ⟨by simpa [glIntAct, hW_eq y hyU.2] using hys, hyU⟩⟩
  have hgl_meas : Measurable (glIntAct γ) := (glIntAct γ).continuous_of_finiteDimensional.measurable
  have hpre_inter : glIntAct γ ⁻¹' s ∩ e₀ '' U = glIntAct γ ⁻¹' (s ∩ e '' U) := by
    rw [Set.preimage_inter, ← hgl_img, Set.preimage_image_eq _ hgl_inj]
  rw [Measure.map_apply_of_aemeasurable he_aem_U hs, Measure.restrict_apply' hU_open.measurableSet,
    hpre_eq, ← Measure.restrict_apply' hU_open.measurableSet,
    ← Measure.map_apply_of_aemeasurable he₀_aem_U (hgl_meas hs), hmeas_e₀_U,
    smul_apply, smul_eq_mul, smul_apply, smul_eq_mul,
    Measure.restrict_apply (hgl_meas hs), Measure.restrict_apply hs, hpre_inter,
    ← Measure.map_apply hgl_meas (hs.inter hU_eimg_open.measurableSet), map_glIntAct_volume]

private lemma ae_chart_iff_ae_volume {d : ℕ} {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] {μ : Measure X} {e : OpenPartialHomeomorph X (PeriodSpace d)}
    {U : Set X} {C : ℝ≥0∞} (hU_open : IsOpen U) (hU_sub : U ⊆ e.source) (hC0 : C ≠ 0)
    (hmap : Measure.map e (μ.restrict U) = C • (volume : Measure (PeriodSpace d)).restrict (e '' U))
    {P : X → Prop} :
    (∀ᵐ x ∂μ.restrict U, P x) ↔ ∀ᵐ z ∂(volume : Measure (PeriodSpace d)).restrict (e '' U),
      P (e.symm z) := by
  have he_aem : AEMeasurable e (μ.restrict U) :=
    (e.continuousOn.mono hU_sub).aemeasurable hU_open.measurableSet
  have himg_open : IsOpen (e '' U) := e.isOpen_image_of_subset_source hU_open hU_sub
  have himg_sub : e '' U ⊆ e.target := (Set.image_mono hU_sub).trans (e.mapsTo.image_subset)
  constructor
  · intro h
    obtain ⟨M, hM_sub, hM_meas, hM_zero⟩ := exists_measurable_superset_of_null (ae_iff.mp h)
    let N : Set (PeriodSpace d) := e.symm ⁻¹' (M ∩ U) ∩ e '' U
    have hN_meas : MeasurableSet N := by
      have hcont : ContinuousOn e.symm (e '' U) := e.continuousOn_symm.mono himg_sub
      have hae_sub : MeasurableSet ((e '' U) ∩ e.symm ⁻¹' (M ∩ U)) := by
        let f : (e '' U) → X := fun z ↦ e.symm z.1
        have hf_meas : Measurable f := hcont.domRestrict.measurable
        have hpre : MeasurableSet (f ⁻¹' (M ∩ U)) := hf_meas (hM_meas.inter hU_open.measurableSet)
        have heq : (e '' U) ∩ e.symm ⁻¹' (M ∩ U) = Subtype.val '' (f ⁻¹' (M ∩ U)) := by
          ext z; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_image, Subtype.exists, f]
          exact ⟨fun ⟨hz, hM, hU⟩ ↦ ⟨z, hz, ⟨hM, hU⟩, rfl⟩,
            fun ⟨_, ha, ⟨hM, hU⟩, hEq⟩ ↦ hEq ▸ ⟨ha, hM, hU⟩⟩
        rw [heq]
        exact himg_open.measurableSet.subtype_image hpre
      rwa [Set.inter_comm] at hae_sub
    have hpre_N : e ⁻¹' N ∩ U ⊆ M ∩ U := by
      rintro y ⟨hyN, hyU⟩
      have hsymm : e.symm (e y) ∈ M ∩ U := hyN.1
      rwa [e.left_inv (hU_sub hyU)] at hsymm
    have hvol_N : (volume : Measure (PeriodSpace d)).restrict (e '' U) N = 0 := by
      have hmul0 : C * (volume : Measure (PeriodSpace d)).restrict (e '' U) N = 0 := by
        rw [← smul_eq_mul, ← smul_apply, ← hmap,
          Measure.map_apply_of_aemeasurable he_aem hN_meas,
          Measure.restrict_apply' hU_open.measurableSet]
        exact measure_mono_null hpre_N
          (by rwa [Measure.restrict_apply' hU_open.measurableSet] at hM_zero)
      exact (mul_eq_zero.mp hmul0).resolve_left hC0
    refine ae_iff.mpr ?_
    rw [Measure.restrict_apply' himg_open.measurableSet]
    refine measure_mono_null (fun z ⟨hz, hzU⟩ ↦ ?_) (by rwa [Measure.restrict_apply hN_meas,
      Set.inter_eq_left.mpr Set.inter_subset_right] at hvol_N)
    obtain ⟨y, hyU, rfl⟩ := hzU
    have hy_notP : ¬ P y := by
      have hz' : ¬ P (e.symm (e y)) := hz
      rwa [e.left_inv (hU_sub hyU)] at hz'
    exact ⟨show e.symm (e y) ∈ M ∩ U by rw [e.left_inv (hU_sub hyU)]; exact ⟨hM_sub hy_notP, hyU⟩,
      y, hyU, rfl⟩
  · intro h
    obtain ⟨N, hN_sub, hN_meas, hN_zero⟩ := exists_measurable_superset_of_null (ae_iff.mp h)
    have hmu_zero : (μ.restrict U) (e ⁻¹' N) = 0 := by
      rw [← Measure.map_apply_of_aemeasurable he_aem hN_meas, hmap, smul_apply,
        smul_eq_mul, hN_zero, mul_zero]
    refine ae_iff.mpr ?_
    rw [Measure.restrict_apply' hU_open.measurableSet]
    refine measure_mono_null (fun y ⟨hy, hyU⟩ ↦ ?_)
      (by rwa [Measure.restrict_apply' hU_open.measurableSet] at hmu_zero)
    exact ⟨hN_sub (show ¬ P (e.symm (e y)) by rwa [e.left_inv (hU_sub hyU)]), hyU⟩

end FullSupportAffineMeasure

/-! ### 4. Hopf–Cone–Fubini reduction to local stable-leaf Birkhoff invariance -/

section HopfConeFubini

private lemma semiflowInvariants_sl2Geodesic_neg {Y : Type*} [MeasurableSpace Y]
    [MulAction SL(2, ℝ) Y] :
    semiflowInvariants (fun t (y : Y) ↦ sl2Geodesic (-t) • y) =
      semiflowInvariants (fun t (y : Y) ↦ sl2Geodesic t • y) := by
  ext A
  simp only [measurableSet_semiflowInvariants_iff]
  refine ⟨fun ⟨hA, hinv⟩ ↦ ⟨hA, fun t ht ↦ ?_⟩, fun ⟨hA, hinv⟩ ↦ ⟨hA, fun t ht ↦ ?_⟩⟩
  · ext y; simp only [Set.mem_preimage]
    have h1 := hinv t ht
    have h2 : sl2Geodesic (-t) • (sl2Geodesic t • y) = y := by
      rw [← mul_smul, ← sl2Geodesic_add, neg_add_cancel, sl2Geodesic_zero, one_smul]
    exact ⟨fun h ↦ by
        have := Set.ext_iff.mp h1 (sl2Geodesic t • y); simpa [h2] using this.mpr h,
      fun h ↦ by
        have := Set.ext_iff.mp h1 (sl2Geodesic t • y)
        simpa [h2] using this.mp (by simpa [h2] using h)⟩
  · ext y; simp only [Set.mem_preimage]
    have h1 := hinv t ht
    have h2 : sl2Geodesic t • (sl2Geodesic (-t) • y) = y := by
      rw [← mul_smul, ← sl2Geodesic_add, add_neg_cancel, sl2Geodesic_zero, one_smul]
    exact ⟨fun h ↦ by
        have := Set.ext_iff.mp h1 (sl2Geodesic (-t) • y); simpa [h2] using this.mpr h,
      fun h ↦ by
        have := Set.ext_iff.mp h1 (sl2Geodesic (-t) • y)
        simpa [h2] using this.mp (by simpa [h2] using h)⟩

private lemma sl2Rotation_halfPi_conj_sl2Geodesic (t : ℝ) :
    sl2Rotation (Real.pi / 2) * sl2Geodesic t * (sl2Rotation (Real.pi / 2))⁻¹ =
      sl2Geodesic (-t) := by
  rw [← sl2Rotation_neg]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, sl2Geodesic_apply, -sl2Rotation_neg,
      Real.cos_pi_div_two, Real.sin_pi_div_two]

private lemma ae_eq_const_of_locally_ae_eq_const {X : Type*} [TopologicalSpace X]
    [ConnectedSpace X] [SecondCountableTopology X] [MeasurableSpace X]
    {μ : Measure X} [μ.IsOpenPosMeasure] {G : X → ℝ}
    (hloc : ∀ x₀ : X, ∃ (U : Set X) (c : ℝ), IsOpen U ∧ x₀ ∈ U ∧
      G =ᵐ[μ.restrict U] fun _ ↦ c) :
    ∃ c : ℝ, G =ᵐ[μ] fun _ ↦ c := by
  let W : ℝ → Set X := fun c ↦
    {x : X | ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ G =ᵐ[μ.restrict U] fun _ ↦ c}
  have hW_open : ∀ c : ℝ, IsOpen (W c) := fun c ↦
    isOpen_iff_forall_mem_open.mpr fun _ ⟨U, hUo, hxU, hG⟩ ↦
      ⟨U, fun y hyU ↦ ⟨U, hUo, hyU, hG⟩, hUo, hxU⟩
  have hW_disj : ∀ c₁ c₂ : ℝ, c₁ ≠ c₂ → Disjoint (W c₁) (W c₂) := by
    intro c₁ c₂ hne
    refine Set.disjoint_left.mpr fun x ⟨U₁, hU₁o, hxU₁, hG₁⟩ ⟨U₂, hU₂o, hxU₂, hG₂⟩ ↦ ?_
    have h1 : G =ᵐ[μ.restrict (U₁ ∩ U₂)] fun _ ↦ c₁ :=
      ae_restrict_of_ae_restrict_of_subset Set.inter_subset_left hG₁
    have h2 : G =ᵐ[μ.restrict (U₁ ∩ U₂)] fun _ ↦ c₂ :=
      ae_restrict_of_ae_restrict_of_subset Set.inter_subset_right hG₂
    have h12 : (fun _ : X ↦ c₁) =ᵐ[μ.restrict (U₁ ∩ U₂)] fun _ ↦ c₂ := h1.symm.trans h2
    have hpos : 0 < μ (U₁ ∩ U₂) := (hU₁o.inter hU₂o).measure_pos μ ⟨x, hxU₁, hxU₂⟩
    have hne_ae : (μ.restrict (U₁ ∩ U₂)) Set.univ ≠ 0 := by
      rw [Measure.restrict_apply_univ]; exact hpos.ne'
    have hex : ∃ y : X, c₁ = c₂ := by
      by_contra hno
      push Not at hno
      have hzero : (μ.restrict (U₁ ∩ U₂)) Set.univ = 0 := by
        have := ae_iff.mp h12
        have heq : {y : X | ¬ c₁ = c₂} = Set.univ := by ext y; simp [hne]
        rwa [heq] at this
      exact hne_ae hzero
    exact hne hex.choose_spec
  obtain ⟨x₀⟩ := ‹ConnectedSpace X›.toNonempty
  obtain ⟨U₀, c₀, hU₀o, hx₀U₀, hG₀⟩ := hloc x₀
  have hclopen : IsClopen (W c₀) := by
    refine ⟨?_, hW_open c₀⟩
    rw [← isOpen_compl_iff]
    have hcompl : (W c₀)ᶜ = ⋃ c ∈ ({c₀}ᶜ : Set ℝ), W c := by
      ext x; simp only [Set.mem_compl_iff, Set.mem_iUnion, Set.mem_singleton_iff]
      refine ⟨fun hx ↦ ?_,
        fun ⟨c, hc, hxc⟩ hxc₀ ↦ (Set.disjoint_left.mp (hW_disj c c₀ hc)) hxc hxc₀⟩
      obtain ⟨U, c, hUo, hxU, hG⟩ := hloc x
      exact ⟨c, fun hcc₀ ↦ hx ⟨U, hUo, hxU, hcc₀ ▸ hG⟩, U, hUo, hxU, hG⟩
    rw [hcompl]
    exact isOpen_biUnion fun c _ ↦ hW_open c
  have hWc₀_univ : W c₀ = Set.univ := hclopen.eq_univ ⟨x₀, U₀, hU₀o, hx₀U₀, hG₀⟩
  choose U hUo hxU hGU using fun x : X ↦ (hWc₀_univ ▸ Set.mem_univ x : x ∈ W c₀)
  obtain ⟨s, hs_cnt, hs_cov⟩ := TopologicalSpace.isOpen_iUnion_countable U hUo
  have hcov_univ : (⋃ x ∈ s, U x) = Set.univ := by
    rw [hs_cov]; exact Set.eq_univ_of_forall fun y ↦ Set.mem_iUnion.mpr ⟨y, hxU y⟩
  refine ⟨c₀, ?_⟩
  rw [← Measure.restrict_univ (μ := μ), ← hcov_univ]
  exact (ae_restrict_biUnion_iff U hs_cnt _).mpr fun x _ ↦ hGU x

private lemma map_mulVec_intGL_volume {d : ℕ} (M : Matrix.GeneralLinearGroup (Fin d) ℤ) :
    Measure.map ((M.map (Int.castRingHom ℝ)).1.mulVecLin) (volume : Measure (Fin d → ℝ)) =
      volume := by
  have hdet_int : IsUnit (Matrix.det M.1) := (Matrix.isUnit_iff_isUnit_det M.1).mp M.isUnit
  have hdet_abs : |LinearMap.det ((M.map (Int.castRingHom ℝ)).1.mulVecLin)| = 1 := by
    change |LinearMap.det (Matrix.toLin' (M.map (Int.castRingHom ℝ)).1)| = 1
    rw [LinearMap.det_toLin']
    have hcast : Matrix.det ((M.map (Int.castRingHom ℝ)).1) = ((Matrix.det M.1 : ℤ) : ℝ) := by
      simpa using ((Int.castRingHom ℝ).map_det M.1).symm
    rw [hcast]
    rcases Int.isUnit_iff.mp hdet_int with h1 | hm1
    · simp [h1]
    · simp [hm1]
  have hdet_ne : LinearMap.det ((M.map (Int.castRingHom ℝ)).1.mulVecLin) ≠ 0 := by
    intro h0; rw [h0, abs_zero] at hdet_abs; norm_num at hdet_abs
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume hdet_ne, abs_inv, hdet_abs, inv_one,
    ENNReal.ofReal_one, one_smul]

private lemma map_neg_mulVec_intGL_volume {d : ℕ} (M : Matrix.GeneralLinearGroup (Fin d) ℤ) :
    Measure.map (-((M.map (Int.castRingHom ℝ)).1.mulVecLin)) (volume : Measure (Fin d → ℝ)) =
      volume := by
  have hcomp : ⇑(-((M.map (Int.castRingHom ℝ)).1.mulVecLin)) =
      Neg.neg ∘ ⇑((M.map (Int.castRingHom ℝ)).1.mulVecLin) := rfl
  rw [hcomp, ← Measure.map_map measurable_neg
    ((M.map (Int.castRingHom ℝ)).1.mulVecLin).continuous_of_finiteDimensional.measurable,
    map_mulVec_intGL_volume, Measure.map_neg_eq_self]

/-- **Hopf–Cone–Fubini reduction**: on a connected integral period manifold of dimension `d ≥ 1`
with a full-support affine invariant probability measure `ν`, if for every
`f ∈ C_c(unitAreaLocus A)` and every `x₀ : X` there is a period chart box `B₁ ×ˢ B₂ ∋ e x₀` on
which the forward geodesic Birkhoff averages of `e.symm (u, v₁)` and `e.symm (u, v₂)` are
asymptotically equal for a.e. `u ∈ B₁, v₁ ∈ B₂, v₂ ∈ B₂`, then `ν` is
$\mathrm{SL}_2(\mathbb{R})$-ergodic. -/
theorem ergodicSMul_sl2_of_stableLeaf_birkhoff_eq {d : ℕ} (hd : 1 ≤ d) {X : Type*}
    [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] [ChartedSpace (PeriodSpace d) X]
    [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X]
    {A : X → ℝ} [hpm : IsIntegralPeriodManifold d X A] [ConnectedSpace (unitAreaLocus A)]
    {ν : Measure (unitAreaLocus A)} (hν : IsAffineInvariantMeasure d A ν)
    (hsupp : ν.support = Set.univ)
    (hstable :
      let _ : MulAction SL(2, ℝ) (unitAreaLocus A) :=
        unitAreaSpecialLinearAct A hpm.area_sl2_invariant
      let _ : IsQuadraticConeScaling A := hpm.isQuadraticConeScaling
      ∀ (f : unitAreaLocus A → ℝ), Continuous f → HasCompactSupport f → ∀ x₀ : X,
        ∃ (e : OpenPartialHomeomorph X (PeriodSpace d)) (B₁ B₂ : Set (Fin d → ℝ)),
          e ∈ atlas (PeriodSpace d) X ∧ x₀ ∈ e.source ∧ IsOpen B₁ ∧ IsOpen B₂ ∧
          (e x₀).1 ∈ B₁ ∧ (e x₀).2 ∈ B₂ ∧ B₁ ×ˢ B₂ ⊆ e.target ∧
          ∀ᵐ u ∂(volume : Measure (Fin d → ℝ)).restrict B₁,
            ∀ᵐ v₁ ∂(volume : Measure (Fin d → ℝ)).restrict B₂,
              ∀ᵐ v₂ ∂(volume : Measure (Fin d → ℝ)).restrict B₂,
                Tendsto (fun T : ℝ ↦
                  flowBirkhoffAverage (fun t (y : unitAreaLocus A) ↦ sl2Geodesic t • y) f T
                    (((radialConeHomeomorph A).symm (e.symm (u, v₁))).2) -
                  flowBirkhoffAverage (fun t (y : unitAreaLocus A) ↦ sl2Geodesic t • y) f T
                    (((radialConeHomeomorph A).symm (e.symm (u, v₂))).2)) atTop (𝓝 0)) :
    let _ : MulAction SL(2, ℝ) (unitAreaLocus A) :=
      unitAreaSpecialLinearAct A hpm.area_sl2_invariant
    ErgodicSMul SL(2, ℝ) (unitAreaLocus A) ν := by
  have : IsQuadraticConeScaling A := hpm.isQuadraticConeScaling
  have : ContinuousSMul SL(2, ℝ) X := hpm.continuousSMul_sl2
  let _ : MulAction SL(2, ℝ) (unitAreaLocus A) :=
    unitAreaSpecialLinearAct A hpm.area_sl2_invariant
  have : ContinuousSMul SL(2, ℝ) (unitAreaLocus A) :=
    ⟨(continuous_fst.smul (continuous_subtype_val.comp continuous_snd)).subtype_mk _⟩
  have : IsProbabilityMeasure ν := hν.isProbabilityMeasure
  have : SMulInvariantMeasure SL(2, ℝ) (unitAreaLocus A) ν := hν.smulInvariantMeasure_sl2
  have : LocallyCompactSpace (unitAreaLocus A) :=
    (isClosed_unitAreaLocus A).isClosedEmbedding_subtypeVal.locallyCompactSpace
  have : PolishSpace (unitAreaLocus A) :=
    TopologicalSpace.polishSpace_of_locallyCompact_secondCountable (unitAreaLocus A)
  have : ConnectedSpace {r : ℝ // 0 < r} :=
    isConnected_iff_connectedSpace.mp isConnected_Ioi
  have : ConnectedSpace X := (radialConeHomeomorph A).surjective.connectedSpace
    (radialConeHomeomorph A).continuous
  let μ : Measure X := homogeneousConeMeasure A d ν
  have hμ_supp : μ.support = Set.univ := by
    rw [support_homogeneousConeMeasure A hd ν, hsupp, Set.univ_prod_univ, Set.image_univ,
      ← radialConeHomeomorph_def]
    exact (radialConeHomeomorph A).surjective.range_eq
  have : μ.IsOpenPosMeasure := ⟨fun U hUo hUne ↦ by
    obtain ⟨x, hxU⟩ := hUne
    have hxsupp : x ∈ μ.support := by rw [hμ_supp]; trivial
    exact ((Measure.mem_support_iff_forall x).mp hxsupp U (hUo.mem_nhds hxU)).ne'⟩
  let φp : ℝ → unitAreaLocus A → unitAreaLocus A := fun t y ↦ sl2Geodesic t • y
  let φm : ℝ → unitAreaLocus A → unitAreaLocus A := fun t y ↦ sl2Geodesic (-t) • y
  have hφp_0 : ∀ y, φp 0 y = y := fun y ↦ by simp [φp, sl2Geodesic_zero]
  have hφm_0 : ∀ y, φm 0 y = y := fun y ↦ by simp [φm, sl2Geodesic_zero]
  have hφp_add : ∀ ⦃s t : ℝ⦄, 0 ≤ s → 0 ≤ t → ∀ y, φp (s + t) y = φp t (φp s y) :=
    fun s t _ _ y ↦ by simp only [φp, ← mul_smul, ← sl2Geodesic_add, add_comm]
  have hφm_add : ∀ ⦃s t : ℝ⦄, 0 ≤ s → 0 ≤ t → ∀ y, φm (s + t) y = φm t (φm s y) :=
    fun s t _ _ y ↦ by simp only [φm, ← mul_smul, ← sl2Geodesic_add, neg_add, add_comm]
  have hφp_meas : Measurable (Function.uncurry φp) :=
    ((continuous_sl2Geodesic.comp continuous_fst).smul continuous_snd).measurable
  have hφm_meas : Measurable (Function.uncurry φm) :=
    ((continuous_sl2Geodesic.comp continuous_fst.neg).smul continuous_snd).measurable
  have hφp_mp : ∀ ⦃t : ℝ⦄, 0 ≤ t → MeasurePreserving (φp t) ν ν := fun t _ ↦
    measurePreserving_smul (sl2Geodesic t) ν
  have hφm_mp : ∀ ⦃t : ℝ⦄, 0 ≤ t → MeasurePreserving (φm t) ν ν := fun t _ ↦
    measurePreserving_smul (sl2Geodesic (-t)) ν
  let π₁ : X → unitAreaLocus A := fun x ↦ ((radialConeHomeomorph A).symm x).2
  have hπ₁_coe (y : unitAreaLocus A) : π₁ (y : X) = y := by
    have h1 : radialConeHomeomorph A (1, y) = (y : X) := by
      change (1 : {r : ℝ // 0 < r}) • (y : X) = (y : X); exact one_smul _ _
    have h2 := congrArg (fun z ↦ ((radialConeHomeomorph A).symm z).2) h1
    rw [(radialConeHomeomorph A).symm_apply_apply] at h2
    exact h2.symm
  have hπ₁_posReal (r : {r : ℝ // 0 < r}) (x : X) : π₁ (r • x) = π₁ x := by
    have h1 : r • x = radialConeHomeomorph A (r * ((radialConeHomeomorph A).symm x).1, π₁ x) := by
      change r • x = (r * ((radialConeHomeomorph A).symm x).1) • (π₁ x : X)
      rw [mul_smul]
      exact congrArg (r • ·) ((radialConeHomeomorph A).apply_symm_apply x).symm
    change ((radialConeHomeomorph A).symm (r • x)).2 = π₁ x
    rw [h1, (radialConeHomeomorph A).symm_apply_apply]
  have hπ₁_sl2 (g : SL(2, ℝ)) (x : X) : π₁ (g • x) = g • π₁ x := by
    apply Subtype.ext
    change (⟨(√(A (g • x)))⁻¹, _⟩ : {r : ℝ // 0 < r}) • (g • x) =
      g • ((⟨(√(A x))⁻¹, _⟩ : {r : ℝ // 0 < r}) • x)
    rw [← hpm.smul_comm_posReal]
    refine congrArg (fun r : {r : ℝ // 0 < r} ↦ g • (r • x)) (Subtype.ext ?_)
    simp [hpm.area_sl2_invariant]
  let R : SL(2, ℝ) := sl2Rotation (Real.pi / 2)
  have hcond_const : ∀ (f : unitAreaLocus A → ℝ), Continuous f → HasCompactSupport f →
      ν[f | semiflowInvariants φp] =ᵐ[ν] fun _ ↦ ∫ y, f y ∂ν := by
    intro f hf_cont hf_supp
    have hf_int : Integrable f ν := hf_cont.integrable_of_hasCompactSupport hf_supp
    let g_f : unitAreaLocus A → ℝ := ν[f | semiflowInvariants φp]
    let G_f : X → ℝ := fun x ↦ g_f (π₁ x)
    have hfwd_y : ∀ᵐ y ∂ν,
        Tendsto (fun T : ℝ ↦ flowBirkhoffAverage φp f T y) atTop (𝓝 (g_f y)) :=
      ae_tendsto_flowBirkhoffAverage_condExp hφp_0 hφp_add hφp_meas hφp_mp hf_int
    have hbwd_y : ∀ᵐ y ∂ν,
        Tendsto (fun T : ℝ ↦ flowBirkhoffAverage φm f T y) atTop (𝓝 (g_f y)) := by
      have h := ae_tendsto_flowBirkhoffAverage_condExp hφm_0 hφm_add hφm_meas hφm_mp hf_int
      rwa [semiflowInvariants_sl2Geodesic_neg] at h
    have hfwd_x : ∀ᵐ x ∂μ,
        Tendsto (fun T : ℝ ↦ flowBirkhoffAverage φp f T (π₁ x)) atTop (𝓝 (G_f x)) :=
      (ae_homogeneousConeMeasure_iff_ae_unitArea hd (fun r x ↦ by simp [G_f, hπ₁_posReal])).mpr
        (by filter_upwards [hfwd_y] with y hy; simpa [G_f, hπ₁_coe] using hy)
    let fR : unitAreaLocus A → ℝ := fun y ↦ f (R⁻¹ • y)
    have hfR_cont : Continuous fR := hf_cont.comp (continuous_const_smul R⁻¹)
    have hfR_supp : HasCompactSupport fR :=
      hf_supp.comp_homeomorph (Homeomorph.smul R⁻¹)
    have hfR_int : Integrable fR ν := hfR_cont.integrable_of_hasCompactSupport hfR_supp
    let g_fR : unitAreaLocus A → ℝ := ν[fR | semiflowInvariants φp]
    let G_fR : X → ℝ := fun x ↦ g_fR (π₁ x)
    have havg_R (T : ℝ) (y : unitAreaLocus A) :
        flowBirkhoffAverage φp fR T (R • y) = flowBirkhoffAverage φm f T y := by
      simp only [flowBirkhoffAverage_def, flowOrbitalIntegral_def, fR, φp, φm]
      congr 2; ext t
      have hact : R⁻¹ • (sl2Geodesic t • (R • y)) = sl2Geodesic (-t) • y := by
        rw [← mul_smul, ← mul_smul]
        congr 1
        have hconj := sl2Rotation_halfPi_conj_sl2Geodesic (-t)
        rw [neg_neg] at hconj
        calc R⁻¹ * sl2Geodesic t * R = R⁻¹ * (R * sl2Geodesic (-t) * R⁻¹) * R := by
              rw [show R * sl2Geodesic (-t) * R⁻¹ = sl2Geodesic t from hconj]
          _ = sl2Geodesic (-t) := by group
      rw [hact]
    have hGfR_eq_Gf : ∀ᵐ x ∂μ, G_fR (R • x) = G_f x := by
      have hy_eq : ∀ᵐ y ∂ν, g_fR (R • y) = g_f y := by
        have hfwd_R : ∀ᵐ y ∂ν,
            Tendsto (fun T : ℝ ↦ flowBirkhoffAverage φp fR T (R • y)) atTop (𝓝 (g_fR (R • y))) :=
          (measurePreserving_smul R ν).quasiMeasurePreserving.ae
            (ae_tendsto_flowBirkhoffAverage_condExp hφp_0 hφp_add hφp_meas hφp_mp hfR_int)
        filter_upwards [hfwd_R, hbwd_y] with y h1 h2
        exact tendsto_nhds_unique h1 (by simpa only [havg_R] using h2)
      refine (ae_homogeneousConeMeasure_iff_ae_unitArea hd (fun r x ↦ by
        simp [G_fR, G_f, hpm.smul_comm_posReal, hπ₁_posReal])).mpr ?_
      filter_upwards [hy_eq] with y hy
      simp only [G_fR, G_f, hπ₁_sl2, hπ₁_coe, hy]
    have hfwd_fR_x : ∀ᵐ x ∂μ,
        Tendsto (fun T : ℝ ↦ flowBirkhoffAverage φp fR T (π₁ x)) atTop (𝓝 (G_fR x)) :=
      (ae_homogeneousConeMeasure_iff_ae_unitArea hd (fun r x ↦ by simp [G_fR, hπ₁_posReal])).mpr <|
        by
          filter_upwards
            [ae_tendsto_flowBirkhoffAverage_condExp hφp_0 hφp_add hφp_meas hφp_mp hfR_int]
            with y hy
          simpa [G_fR, hπ₁_coe] using hy
    have hG_loc : ∀ x₀ : X, ∃ (U : Set X) (c : ℝ), IsOpen U ∧ x₀ ∈ U ∧
        G_f =ᵐ[μ.restrict U] fun _ ↦ c := by
      intro x₀
      obtain ⟨e, B₁, B₂, he, hx₀_e, hB₁o, hB₂o, hx₀1, hx₀2, hB_tgt, hstab_f⟩ :=
        hstable f hf_cont hf_supp x₀
      obtain ⟨e', B₁', B₂', he', hRx₀_e', hB₁'o, hB₂'o, hRx₀1, hRx₀2, hB'_tgt, hstab_fR⟩ :=
        hstable fR hfR_cont hfR_supp (R • x₀)
      obtain ⟨U₁, C₁, hU₁o, hx₀_U₁, hU₁_sub, hC₁0, _, hmap₁⟩ :=
        map_chart_homogeneousConeMeasure_eq_smul_volume hν hsupp he hx₀_e
      obtain ⟨U₂, C₂, hU₂o, hRx₀_U₂, hU₂_sub, hC₂0, _, hmap₂⟩ :=
        map_chart_homogeneousConeMeasure_eq_smul_volume hν hsupp he' hRx₀_e'
      obtain ⟨W, M, hWo, hx₀_W, hW_sub, hWR_sub, hW_lin⟩ :=
        local_sl2_linear_of_integralPeriodManifold (A := A) R he he' hx₀_e hRx₀_e'
      let Lpos : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) := (M.map (Int.castRingHom ℝ)).1.mulVecLin
      let Lneg : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) := -Lpos
      have hW_R_eq : ∀ y ∈ W, e' (R • y) = (Lneg (e y).2, Lpos (e y).1) := fun y hy ↦ by
        rw [hW_lin y hy]
        ext i <;> simp [prodMatTwoRealAct_apply, Lpos, Lneg, R, Real.cos_pi_div_two,
          Real.sin_pi_div_two]
      let U_good : Set X := U₁ ∩ W ∩ (R • ·) ⁻¹' U₂
      have hUgood_o : IsOpen U_good :=
        (hU₁o.inter hWo).inter (hU₂o.preimage (continuous_const_smul R))
      have hx₀_Ugood : x₀ ∈ U_good := ⟨⟨hx₀_U₁, hx₀_W⟩, hRx₀_U₂⟩
      have hUgood_sub : U_good ⊆ e.source := fun y hy ↦ hU₁_sub hy.1.1
      have hO_open : IsOpen (e '' U_good ∩ (B₁ ×ˢ B₂)) :=
        (e.isOpen_image_of_subset_source hUgood_o hUgood_sub).inter (hB₁o.prod hB₂o)
      have hx₀_O : e x₀ ∈ e '' U_good ∩ (B₁ ×ˢ B₂) := ⟨⟨x₀, hx₀_Ugood, rfl⟩, hx₀1, hx₀2⟩
      obtain ⟨S₁, S₂, hS₁o, hS₂o, hx₀_S₁, hx₀_S₂, hS_sub⟩ :=
        isOpen_prod_iff.mp hO_open (e x₀).1 (e x₀).2 hx₀_O
      let B₁₀ : Set (Fin d → ℝ) := S₁ ∩ Lpos ⁻¹' B₂'
      let B₂₀ : Set (Fin d → ℝ) := S₂ ∩ Lneg ⁻¹' B₁'
      have hB₁₀o : IsOpen B₁₀ :=
        hS₁o.inter (hB₂'o.preimage Lpos.continuous_of_finiteDimensional)
      have hB₂₀o : IsOpen B₂₀ :=
        hS₂o.inter (hB₁'o.preimage Lneg.continuous_of_finiteDimensional)
      have hx₀_B₁₀ : (e x₀).1 ∈ B₁₀ := by
        refine ⟨hx₀_S₁, ?_⟩
        have h := congrArg Prod.snd (hW_R_eq x₀ hx₀_W)
        dsimp only at h
        change Lpos (e x₀).1 ∈ B₂'
        rwa [← h]
      have hx₀_B₂₀ : (e x₀).2 ∈ B₂₀ := by
        refine ⟨hx₀_S₂, ?_⟩
        have h := congrArg Prod.fst (hW_R_eq x₀ hx₀_W)
        dsimp only at h
        change Lneg (e x₀).2 ∈ B₁'
        rwa [← h]
      have hB₀_sub_O : B₁₀ ×ˢ B₂₀ ⊆ e '' U_good ∩ (B₁ ×ˢ B₂) :=
        (Set.prod_mono Set.inter_subset_left Set.inter_subset_left).trans hS_sub
      have hB₀_sub_eU₁ : B₁₀ ×ˢ B₂₀ ⊆ e '' U₁ :=
        hB₀_sub_O.trans (Set.inter_subset_left.trans (Set.image_mono fun _ h ↦ h.1.1))
      have hB₀_sub_B : B₁₀ ×ˢ B₂₀ ⊆ B₁ ×ˢ B₂ := hB₀_sub_O.trans Set.inter_subset_right
      have hB₁₀_sub_B₁ : B₁₀ ⊆ B₁ := fun u hu ↦ (hB₀_sub_B (Set.mk_mem_prod hu hx₀_B₂₀)).1
      have hB₂₀_sub_B₂ : B₂₀ ⊆ B₂ := fun v hv ↦ (hB₀_sub_B (Set.mk_mem_prod hx₀_B₁₀ hv)).2
      have hvol_B₁₀ : 0 < (volume : Measure (Fin d → ℝ)) B₁₀ :=
        hB₁₀o.measure_pos volume ⟨_, hx₀_B₁₀⟩
      have hvol_B₂₀ : 0 < (volume : Measure (Fin d → ℝ)) B₂₀ :=
        hB₂₀o.measure_pos volume ⟨_, hx₀_B₂₀⟩
      -- Step A: `G_f` is a.e. independent of `v` on `B₁₀ ×ˢ B₂₀`.
      have hfwd_B₀ : ∀ᵐ p : PeriodSpace d ∂(volume.restrict B₁₀).prod (volume.restrict B₂₀),
          Tendsto (fun T ↦ flowBirkhoffAverage φp f T (π₁ (e.symm p))) atTop
            (𝓝 (G_f (e.symm p))) := by
        rw [Measure.prod_restrict]
        have h1 : ∀ᵐ z ∂(volume : Measure (PeriodSpace d)).restrict (e '' U₁),
            Tendsto (fun T ↦ flowBirkhoffAverage φp f T (π₁ (e.symm z))) atTop
              (𝓝 (G_f (e.symm z))) :=
          (ae_chart_iff_ae_volume hU₁o hU₁_sub hC₁0 hmap₁).mp (ae_restrict_of_ae hfwd_x)
        exact ae_restrict_of_ae_restrict_of_subset hB₀_sub_eU₁ h1
      have hGf_indep_v : ∀ᵐ u ∂(volume : Measure (Fin d → ℝ)).restrict B₁₀,
          ∀ᵐ v₁ ∂(volume : Measure (Fin d → ℝ)).restrict B₂₀,
            ∀ᵐ v₂ ∂(volume : Measure (Fin d → ℝ)).restrict B₂₀,
              G_f (e.symm (u, v₁)) = G_f (e.symm (u, v₂)) := by
        have h1 := Measure.ae_ae_of_ae_prod hfwd_B₀
        have h2 : ∀ᵐ u ∂(volume : Measure (Fin d → ℝ)).restrict B₁₀,
            ∀ᵐ v₁ ∂(volume : Measure (Fin d → ℝ)).restrict B₂₀,
              ∀ᵐ v₂ ∂(volume : Measure (Fin d → ℝ)).restrict B₂₀,
                Tendsto (fun T ↦ flowBirkhoffAverage φp f T (π₁ (e.symm (u, v₁))) -
                  flowBirkhoffAverage φp f T (π₁ (e.symm (u, v₂)))) atTop (𝓝 0) := by
          filter_upwards [ae_restrict_of_ae_restrict_of_subset hB₁₀_sub_B₁ hstab_f] with u hu
          filter_upwards [ae_restrict_of_ae_restrict_of_subset hB₂₀_sub_B₂ hu] with v₁ hv₁
          exact ae_restrict_of_ae_restrict_of_subset hB₂₀_sub_B₂ hv₁
        filter_upwards [h1, h2] with u hu_lim hu_diff
        filter_upwards [hu_lim, hu_diff] with v₁ hv₁_lim hv₁_diff
        filter_upwards [hu_lim, hv₁_diff] with v₂ hv₂_lim hv₂_diff
        exact sub_eq_zero.mp (tendsto_nhds_unique (hv₁_lim.sub hv₂_lim) hv₂_diff)
      -- Step B: `G_f` is a.e. independent of `u` on `B₁₀ ×ˢ B₂₀` via `R`-symmetry.
      have hR_map_mem : ∀ p ∈ B₁₀ ×ˢ B₂₀,
          e.symm p ∈ U_good ∧ e' (R • e.symm p) = (Lneg p.2, Lpos p.1) ∧
          (Lneg p.2, Lpos p.1) ∈ e' '' U₂ := by
        intro p hp
        obtain ⟨y, hy_good, hyp⟩ := (hB₀_sub_O hp).1
        have hsymm : e.symm p = y := by rw [← hyp, e.left_inv (hUgood_sub hy_good)]
        have hlin := hW_R_eq y hy_good.1.2
        rw [hyp] at hlin
        refine ⟨hsymm ▸ hy_good, hsymm ▸ hlin, ?_⟩
        rw [← hlin]; exact ⟨R • y, hy_good.2, rfl⟩
      have hR_img_sub : (Lneg '' B₂₀) ×ˢ (Lpos '' B₁₀) ⊆ e' '' U₂ := by
        rintro ⟨u', v'⟩ ⟨⟨v, hv, rfl⟩, ⟨u, hu, rfl⟩⟩
        exact (hR_map_mem (u, v) ⟨hu, hv⟩).2.2
      have hfwd_fR_img : ∀ᵐ q : PeriodSpace d ∂(volume.restrict (Lneg '' B₂₀)).prod
            (volume.restrict (Lpos '' B₁₀)),
          Tendsto (fun T ↦ flowBirkhoffAverage φp fR T (π₁ (e'.symm q))) atTop
            (𝓝 (G_fR (e'.symm q))) := by
        rw [Measure.prod_restrict]
        have h1 : ∀ᵐ z ∂(volume : Measure (PeriodSpace d)).restrict (e' '' U₂),
            Tendsto (fun T ↦ flowBirkhoffAverage φp fR T (π₁ (e'.symm z))) atTop
              (𝓝 (G_fR (e'.symm z))) :=
          (ae_chart_iff_ae_volume hU₂o hU₂_sub hC₂0 hmap₂).mp (ae_restrict_of_ae hfwd_fR_x)
        exact ae_restrict_of_ae_restrict_of_subset hR_img_sub h1
      have hGfR_indep_v' : ∀ᵐ u' ∂(volume : Measure (Fin d → ℝ)).restrict (Lneg '' B₂₀),
          ∀ᵐ v₁' ∂(volume : Measure (Fin d → ℝ)).restrict (Lpos '' B₁₀),
            ∀ᵐ v₂' ∂(volume : Measure (Fin d → ℝ)).restrict (Lpos '' B₁₀),
              G_fR (e'.symm (u', v₁')) = G_fR (e'.symm (u', v₂')) := by
        have h1 := Measure.ae_ae_of_ae_prod hfwd_fR_img
        have hsub1 : Lneg '' B₂₀ ⊆ B₁' := by rintro _ ⟨v, hv, rfl⟩; exact hv.2
        have hsub2 : Lpos '' B₁₀ ⊆ B₂' := by rintro _ ⟨u, hu, rfl⟩; exact hu.2
        have h2 : ∀ᵐ u' ∂(volume : Measure (Fin d → ℝ)).restrict (Lneg '' B₂₀),
            ∀ᵐ v₁' ∂(volume : Measure (Fin d → ℝ)).restrict (Lpos '' B₁₀),
              ∀ᵐ v₂' ∂(volume : Measure (Fin d → ℝ)).restrict (Lpos '' B₁₀),
                Tendsto (fun T ↦ flowBirkhoffAverage φp fR T (π₁ (e'.symm (u', v₁'))) -
                  flowBirkhoffAverage φp fR T (π₁ (e'.symm (u', v₂')))) atTop (𝓝 0) := by
          filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub1 hstab_fR] with u' hu'
          filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub2 hu'] with v₁' hv₁'
          exact ae_restrict_of_ae_restrict_of_subset hsub2 hv₁'
        filter_upwards [h1, h2] with u' hu'_lim hu'_diff
        filter_upwards [hu'_lim, hu'_diff] with v₁' hv₁'_lim hv₁'_diff
        filter_upwards [hu'_lim, hv₁'_diff] with v₂' hv₂'_lim hv₂'_diff
        exact sub_eq_zero.mp (tendsto_nhds_unique (hv₁'_lim.sub hv₂'_lim) hv₂'_diff)
      have hMM : (M.map (Int.castRingHom ℝ)).1 * (M⁻¹.map (Int.castRingHom ℝ)).1 = 1 := by
        rw [← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one]
      have hM'M : (M⁻¹.map (Int.castRingHom ℝ)).1 * (M.map (Int.castRingHom ℝ)).1 = 1 := by
        rw [← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one]
      let eLpos : (Fin d → ℝ) ≃L[ℝ] (Fin d → ℝ) :=
        (LinearEquiv.ofLinearMap Lpos ((M⁻¹.map (Int.castRingHom ℝ)).1.mulVecLin)
          (LinearMap.ext fun w ↦ by
            simp only [LinearMap.comp_apply, LinearMap.id_apply, Lpos, Matrix.mulVecLin_apply,
              Matrix.mulVec_mulVec, hMM, Matrix.one_mulVec])
          (LinearMap.ext fun w ↦ by
            simp only [LinearMap.comp_apply, LinearMap.id_apply, Lpos, Matrix.mulVecLin_apply,
              Matrix.mulVec_mulVec, hM'M, Matrix.one_mulVec])).toContinuousLinearEquiv
      let eLneg : (Fin d → ℝ) ≃L[ℝ] (Fin d → ℝ) :=
        (LinearEquiv.ofLinearMap Lneg (-((M⁻¹.map (Int.castRingHom ℝ)).1.mulVecLin))
          (LinearMap.ext fun w ↦ by
            simp only [LinearMap.comp_apply, LinearMap.id_apply, Lneg, Lpos, LinearMap.neg_apply,
              Matrix.mulVecLin_apply, Matrix.mulVec_neg, neg_neg, Matrix.mulVec_mulVec, hMM,
              Matrix.one_mulVec])
          (LinearMap.ext fun w ↦ by
            simp only [LinearMap.comp_apply, LinearMap.id_apply, Lneg, Lpos, LinearMap.neg_apply,
              Matrix.mulVecLin_apply, Matrix.mulVec_neg, neg_neg, Matrix.mulVec_mulVec, hM'M,
              Matrix.one_mulVec])).toContinuousLinearEquiv
      have hLpos_open : IsOpen (Lpos '' B₁₀) := eLpos.toHomeomorph.isOpenMap _ hB₁₀o
      have hLneg_open : IsOpen (Lneg '' B₂₀) := eLneg.toHomeomorph.isOpenMap _ hB₂₀o
      have hLpos_qmp : QuasiMeasurePreserving Lpos
          ((volume : Measure (Fin d → ℝ)).restrict B₁₀)
          ((volume : Measure (Fin d → ℝ)).restrict (Lpos '' B₁₀)) := by
        have hm : Measurable Lpos := Lpos.continuous_of_finiteDimensional.measurable
        refine ⟨hm.aemeasurable, Measure.AbsolutelyContinuous.mk fun s hs h0 ↦ ?_⟩
        rw [Measure.map_apply hm hs, Measure.restrict_apply' hB₁₀o.measurableSet]
        have hsub : Lpos ⁻¹' s ∩ B₁₀ ⊆ Lpos ⁻¹' (s ∩ Lpos '' B₁₀) := fun u ⟨hu1, hu2⟩ ↦
          ⟨hu1, u, hu2, rfl⟩
        have hvol0 : (volume : Measure (Fin d → ℝ)) (Lpos ⁻¹' (s ∩ Lpos '' B₁₀)) = 0 := by
          rw [← Measure.map_apply hm (hs.inter hLpos_open.measurableSet),
            map_mulVec_intGL_volume M]
          rwa [Measure.restrict_apply hs] at h0
        exact measure_mono_null hsub hvol0
      have hLneg_qmp : QuasiMeasurePreserving Lneg
          ((volume : Measure (Fin d → ℝ)).restrict B₂₀)
          ((volume : Measure (Fin d → ℝ)).restrict (Lneg '' B₂₀)) := by
        have hm : Measurable Lneg := Lneg.continuous_of_finiteDimensional.measurable
        refine ⟨hm.aemeasurable, Measure.AbsolutelyContinuous.mk fun s hs h0 ↦ ?_⟩
        rw [Measure.map_apply hm hs, Measure.restrict_apply' hB₂₀o.measurableSet]
        have hsub : Lneg ⁻¹' s ∩ B₂₀ ⊆ Lneg ⁻¹' (s ∩ Lneg '' B₂₀) := fun v ⟨hv1, hv2⟩ ↦
          ⟨hv1, v, hv2, rfl⟩
        have hvol0 : (volume : Measure (Fin d → ℝ)) (Lneg ⁻¹' (s ∩ Lneg '' B₂₀)) = 0 := by
          rw [← Measure.map_apply hm (hs.inter hLneg_open.measurableSet),
            map_neg_mulVec_intGL_volume M]
          rwa [Measure.restrict_apply hs] at h0
        exact measure_mono_null hsub hvol0
      have hGfR_eq_B₀ : ∀ᵐ p : PeriodSpace d ∂(volume.restrict B₁₀).prod (volume.restrict B₂₀),
          G_fR (R • e.symm p) = G_f (e.symm p) := by
        rw [Measure.prod_restrict]
        have h1 := (ae_chart_iff_ae_volume hU₁o hU₁_sub hC₁0 hmap₁).mp
          (ae_restrict_of_ae hGfR_eq_Gf)
        exact ae_restrict_of_ae_restrict_of_subset hB₀_sub_eU₁ h1
      have hGf_indep_u : ∀ᵐ v ∂(volume : Measure (Fin d → ℝ)).restrict B₂₀,
          ∀ᵐ u₁ ∂(volume : Measure (Fin d → ℝ)).restrict B₁₀,
            ∀ᵐ u₂ ∂(volume : Measure (Fin d → ℝ)).restrict B₁₀,
              G_f (e.symm (u₁, v)) = G_f (e.symm (u₂, v)) := by
        have hpull : ∀ᵐ v ∂(volume : Measure (Fin d → ℝ)).restrict B₂₀,
            ∀ᵐ u₁ ∂(volume : Measure (Fin d → ℝ)).restrict B₁₀,
              ∀ᵐ u₂ ∂(volume : Measure (Fin d → ℝ)).restrict B₁₀,
                G_fR (e'.symm (Lneg v, Lpos u₁)) = G_fR (e'.symm (Lneg v, Lpos u₂)) :=
          hLneg_qmp.ae <| hGfR_indep_v'.mono fun _ hu' ↦
            hLpos_qmp.ae <| hu'.mono fun _ hv₁' ↦ hLpos_qmp.ae hv₁'
        have hswap := ae_ae_of_ae_prod_swap hGfR_eq_B₀
        filter_upwards [hpull, hswap, self_mem_ae_restrict hB₂₀o.measurableSet] with
          v hv_pull hv_eq hv_mem
        filter_upwards [hv_pull, hv_eq, self_mem_ae_restrict hB₁₀o.measurableSet] with
          u₁ hu₁_pull hu₁_eq hu₁_mem
        filter_upwards [hu₁_pull, hv_eq, self_mem_ae_restrict hB₁₀o.measurableSet] with
          u₂ hu₂_pull hu₂_eq hu₂_mem
        have h1 : e'.symm (Lneg v, Lpos u₁) = R • e.symm (u₁, v) := by
          have hm := hR_map_mem (u₁, v) ⟨hu₁_mem, hv_mem⟩
          rw [← hm.2.1, e'.left_inv (hU₂_sub hm.1.2)]
        have h2 : e'.symm (Lneg v, Lpos u₂) = R • e.symm (u₂, v) := by
          have hm := hR_map_mem (u₂, v) ⟨hu₂_mem, hv_mem⟩
          rw [← hm.2.1, e'.left_inv (hU₂_sub hm.1.2)]
        rw [← hu₁_eq, ← hu₂_eq, ← h1, ← h2, hu₂_pull]
      -- Step C: Fubini combines `hGf_indep_v` and `hGf_indep_u` for a.e. constancy on `B₁₀ ×ˢ B₂₀`.
      have hg_f_meas : Measurable g_f :=
        (stronglyMeasurable_condExp.mono (semiflowInvariants_le φp)).measurable
      have hG_f_meas : Measurable G_f :=
        hg_f_meas.comp (continuous_snd.comp (radialConeHomeomorph A).symm.continuous).measurable
      let B₀ : Set (PeriodSpace d) := B₁₀ ×ˢ B₂₀
      have hB₀o : IsOpen B₀ := hB₁₀o.prod hB₂₀o
      have hB₀_tgt : B₀ ⊆ e.target :=
        hB₀_sub_eU₁.trans ((Set.image_mono hU₁_sub).trans e.mapsTo.image_subset)
      let G0 : PeriodSpace d → ℝ := B₀.indicator (fun p ↦ G_f (e.symm p))
      have hG0_meas : Measurable G0 := by
        intro s hs
        have hpre : G0 ⁻¹' s = (B₀ ∩ (fun p ↦ G_f (e.symm p)) ⁻¹' s) ∪
            (B₀ᶜ ∩ {p : PeriodSpace d | (0 : ℝ) ∈ s}) := by
          ext p; by_cases hp : p ∈ B₀ <;> simp [G0, hp]
        rw [hpre]
        refine MeasurableSet.union ?_ (hB₀o.measurableSet.compl.inter (MeasurableSet.const _))
        let f₀ : B₀ → ℝ := fun p ↦ G_f (e.symm p.1)
        have hf₀_meas : Measurable f₀ :=
          hG_f_meas.comp (e.continuousOn_symm.mono hB₀_tgt).domRestrict.measurable
        have himg : B₀ ∩ (fun p ↦ G_f (e.symm p)) ⁻¹' s = Subtype.val '' (f₀ ⁻¹' s) := by
          ext p; simp [f₀, and_comm]
        rw [himg]
        exact hB₀o.measurableSet.subtype_image (hf₀_meas hs)
      let μ₁ : Measure (Fin d → ℝ) := (volume : Measure (Fin d → ℝ)).restrict B₁₀
      let μ₂ : Measure (Fin d → ℝ) := (volume : Measure (Fin d → ℝ)).restrict B₂₀
      have hG0_indep_v : ∀ᵐ u ∂μ₁, ∀ᵐ v₁ ∂μ₂, ∀ᵐ v₂ ∂μ₂, G0 (u, v₁) = G0 (u, v₂) := by
        filter_upwards [hGf_indep_v, self_mem_ae_restrict hB₁₀o.measurableSet] with u hu huB
        filter_upwards [hu, self_mem_ae_restrict hB₂₀o.measurableSet] with v₁ hv₁ hv₁B
        filter_upwards [hv₁, self_mem_ae_restrict hB₂₀o.measurableSet] with v₂ hv₂ hv₂B
        simp only [G0, Set.indicator_of_mem (show (u, v₁) ∈ B₀ from ⟨huB, hv₁B⟩),
          Set.indicator_of_mem (show (u, v₂) ∈ B₀ from ⟨huB, hv₂B⟩), hv₂]
      have hG0_indep_u : ∀ᵐ v ∂μ₂, ∀ᵐ u₁ ∂μ₁, ∀ᵐ u₂ ∂μ₁, G0 (u₁, v) = G0 (u₂, v) := by
        filter_upwards [hGf_indep_u, self_mem_ae_restrict hB₂₀o.measurableSet] with v hv hvB
        filter_upwards [hv, self_mem_ae_restrict hB₁₀o.measurableSet] with u₁ hu₁ hu₁B
        filter_upwards [hu₁, self_mem_ae_restrict hB₁₀o.measurableSet] with u₂ hu₂ hu₂B
        simp only [G0, Set.indicator_of_mem (show (u₁, v) ∈ B₀ from ⟨hu₁B, hvB⟩),
          Set.indicator_of_mem (show (u₂, v) ∈ B₀ from ⟨hu₂B, hvB⟩), hu₂]
      have hG0_triple : ∀ᵐ p : (Fin d → ℝ) × ((Fin d → ℝ) × (Fin d → ℝ)) ∂μ₂.prod (μ₁.prod μ₁),
          G0 (p.2.1, p.1) = G0 (p.2.2, p.1) := by
        have hmeas_tri : MeasurableSet
            {p : (Fin d → ℝ) × ((Fin d → ℝ) × (Fin d → ℝ)) | G0 (p.2.1, p.1) = G0 (p.2.2, p.1)} :=
          measurableSet_eq_fun
            (hG0_meas.comp ((measurable_fst.comp measurable_snd).prodMk measurable_fst))
            (hG0_meas.comp ((measurable_snd.comp measurable_snd).prodMk measurable_fst))
        refine (Measure.ae_prod_iff_ae_ae hmeas_tri).mpr ?_
        filter_upwards [hG0_indep_u] with v hv
        have hmeas_v : MeasurableSet
            {q : (Fin d → ℝ) × (Fin d → ℝ) | G0 (q.1, v) = G0 (q.2, v)} :=
          measurableSet_eq_fun
            (hG0_meas.comp (measurable_fst.prodMk measurable_const))
            (hG0_meas.comp (measurable_snd.prodMk measurable_const))
        exact (Measure.ae_prod_iff_ae_ae hmeas_v).mpr hv
      have hG0_u_ae : ∀ᵐ u₁ ∂μ₁, ∀ᵐ u₂ ∂μ₁, ∀ᵐ v ∂μ₂, G0 (u₁, v) = G0 (u₂, v) :=
        Measure.ae_ae_of_ae_prod (ae_ae_of_ae_prod_swap hG0_triple)
      have hμ₁_ne0 : μ₁ Set.univ ≠ 0 := by rw [Measure.restrict_apply_univ]; exact hvol_B₁₀.ne'
      have hμ₂_ne0 : μ₂ Set.univ ≠ 0 := by rw [Measure.restrict_apply_univ]; exact hvol_B₂₀.ne'
      have hex_u₀ : ∃ u₀ : Fin d → ℝ,
          (∀ᵐ v₁ ∂μ₂, ∀ᵐ v₂ ∂μ₂, G0 (u₀, v₁) = G0 (u₀, v₂)) ∧
          (∀ᵐ u ∂μ₁, ∀ᵐ v ∂μ₂, G0 (u₀, v) = G0 (u, v)) := by
        have hcomb := hG0_indep_v.and hG0_u_ae
        by_contra hno
        have hzero : μ₁ Set.univ = 0 := by
          have h := ae_iff.mp hcomb
          have huniv :
              {u₀ : Fin d → ℝ | ¬ ((∀ᵐ v₁ ∂μ₂, ∀ᵐ v₂ ∂μ₂, G0 (u₀, v₁) = G0 (u₀, v₂)) ∧
                (∀ᵐ u ∂μ₁, ∀ᵐ v ∂μ₂, G0 (u₀, v) = G0 (u, v)))} = Set.univ := by
            ext u₀; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
            rintro ⟨h1, h2⟩; exact hno ⟨u₀, h1, h2⟩
          rwa [huniv] at h
        exact hμ₁_ne0 hzero
      obtain ⟨u₀, hu₀_v, hu₀_u⟩ := hex_u₀
      have hex_v₀ : ∃ v₀ : Fin d → ℝ, ∀ᵐ v ∂μ₂, G0 (u₀, v₀) = G0 (u₀, v) := by
        by_contra hno
        have hzero : μ₂ Set.univ = 0 := by
          have h := ae_iff.mp hu₀_v
          have huniv :
              {v₀ : Fin d → ℝ | ¬ ∀ᵐ v ∂μ₂, G0 (u₀, v₀) = G0 (u₀, v)} = Set.univ := by
            ext v₀; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
            exact fun hv ↦ hno ⟨v₀, hv⟩
          rwa [huniv] at h
        exact hμ₂_ne0 hzero
      obtain ⟨v₀, hv₀⟩ := hex_v₀
      let c : ℝ := G0 (u₀, v₀)
      have hG0_const : ∀ᵐ p : PeriodSpace d ∂μ₁.prod μ₂, G0 p = c := by
        refine (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hG0_meas measurable_const)).mpr ?_
        filter_upwards [hu₀_u] with u hu
        filter_upwards [hu, hv₀] with v huv hv0
        exact huv.symm.trans hv0.symm
      have hGf_B₀ : ∀ᵐ p : PeriodSpace d ∂(volume : Measure (PeriodSpace d)).restrict B₀,
          G_f (e.symm p) = c := by
        have h1 : ∀ᵐ p : PeriodSpace d ∂(volume : Measure (PeriodSpace d)).restrict B₀,
            G0 p = c := by
          rw [show (volume : Measure (PeriodSpace d)) = volume.prod volume from
            Measure.volume_eq_prod _ _, ← Measure.prod_restrict]
          exact hG0_const
        filter_upwards [h1, self_mem_ae_restrict hB₀o.measurableSet] with p hp hpB
        simpa [G0, Set.indicator_of_mem hpB] using hp
      let U_loc : Set X := U₁ ∩ e ⁻¹' B₀
      have hUloc_o : IsOpen U_loc :=
        (e.continuousOn.mono hU₁_sub).isOpen_inter_preimage hU₁o hB₀o
      have hx₀_Uloc : x₀ ∈ U_loc := ⟨hx₀_U₁, hx₀_B₁₀, hx₀_B₂₀⟩
      have hGf_U₁ : ∀ᵐ x ∂μ.restrict U₁, e x ∈ B₀ → G_f x = c := by
        have hvol_U₁ : ∀ᵐ z ∂(volume : Measure (PeriodSpace d)).restrict (e '' U₁),
            e (e.symm z) ∈ B₀ → G_f (e.symm z) = c := by
          have hvol_all : ∀ᵐ z ∂(volume : Measure (PeriodSpace d)),
              z ∈ B₀ → G_f (e.symm z) = c :=
            (ae_restrict_iff' hB₀o.measurableSet).mp hGf_B₀
          have hU₁_img_sub : e '' U₁ ⊆ e.target :=
            (Set.image_mono hU₁_sub).trans e.mapsTo.image_subset
          have hU₁_img_o : IsOpen (e '' U₁) := e.isOpen_image_of_subset_source hU₁o hU₁_sub
          filter_upwards [ae_restrict_of_ae hvol_all,
            self_mem_ae_restrict hU₁_img_o.measurableSet] with z hz hzU
          rw [e.right_inv (hU₁_img_sub hzU)]
          exact hz
        exact (ae_chart_iff_ae_volume hU₁o hU₁_sub hC₁0 hmap₁).mpr hvol_U₁
      refine ⟨U_loc, c, hUloc_o, hx₀_Uloc, ?_⟩
      filter_upwards [ae_restrict_of_ae_restrict_of_subset Set.inter_subset_left hGf_U₁,
        self_mem_ae_restrict hUloc_o.measurableSet] with x hx hxU
      exact hx hxU.2
    obtain ⟨c, hc⟩ := ae_eq_const_of_locally_ae_eq_const hG_loc
    have hgf_const : g_f =ᵐ[ν] fun _ ↦ c := by
      have h1 := (ae_homogeneousConeMeasure_iff_ae_unitArea hd (fun r x ↦ by
        simp [G_f, hπ₁_posReal])).mp hc
      filter_upwards [h1] with y hy
      have hπy : π₁ (y : X) = y := by
        have := (radialConeHomeomorph A).symm_apply_apply (1, y)
        simpa [π₁] using congrArg Prod.snd this
      simpa [G_f, hπy] using hy
    have hc_eq : c = ∫ y, f y ∂ν := by
      have h1 : ∫ y, g_f y ∂ν = ∫ y, f y ∂ν :=
        integral_condExp (semiflowInvariants_le φp)
      rw [integral_congr_ae hgf_const, integral_const, probReal_univ, one_smul] at h1
      exact h1
    exact hgf_const.trans (Eventually.of_forall fun _ ↦ hc_eq)
  -- Step D: Deduce `ErgodicSMul SL(2, ℝ) (unitAreaLocus A) ν` via `C_c` density in `L¹`.
  refine ⟨fun {S} hS_meas hS_inv ↦ ?_⟩
  let indS : unitAreaLocus A → ℝ := S.indicator (fun _ ↦ (1 : ℝ))
  have hindS_int : Integrable indS ν := (integrable_const (1 : ℝ)).indicator hS_meas
  have hindS_inv : ∀ ⦃t : ℝ⦄, 0 ≤ t → (fun y ↦ indS (φp t y)) =ᵐ[ν] indS := fun t _ ↦ by
    filter_upwards [hS_inv (sl2Geodesic t)] with y hy
    change (S.indicator (fun _ ↦ (1 : ℝ))) (sl2Geodesic t • y) = S.indicator (fun _ ↦ (1 : ℝ)) y
    by_cases hmem : y ∈ S
    · have hmem' : sl2Geodesic t • y ∈ S := by
        have := hy; simp only [Set.mem_preimage] at this; exact this.mpr hmem
      simp [hmem, hmem']
    · have hmem' : sl2Geodesic t • y ∉ S := by
        have := hy; simp only [Set.mem_preimage] at this; exact mt this.mp hmem
      simp [hmem, hmem']
  obtain ⟨L0, hL0_sm, _, hL0_eq⟩ :=
    exists_stronglyMeasurable_semiflowInvariants_eq_ae hφp_add hφp_meas hφp_mp hindS_int hindS_inv
  let B : Set (unitAreaLocus A) := {y | (1 : ℝ) / 2 < L0 y}
  have hB_inv_meas : MeasurableSet[semiflowInvariants φp] B :=
    hL0_sm.measurable measurableSet_Ioi
  have hB_meas : MeasurableSet B := semiflowInvariants_le φp B hB_inv_meas
  have hB_ae_S : B =ᵐ[ν] S := by
    filter_upwards [hL0_eq] with y hy
    simp only [B, Set.mem_ofPred_eq]
    by_cases hyS : y ∈ S
    · have : L0 y = 1 := hy.trans (Set.indicator_of_mem hyS _)
      simp [hyS, this]; norm_num
    · have : L0 y = 0 := hy.trans (Set.indicator_of_notMem hyS _)
      simp [hyS, this]
  have hB_prod : ∀ (f : unitAreaLocus A → ℝ), Continuous f → HasCompactSupport f →
      ∫ y in B, f y ∂ν = ν.real B * ∫ y, f y ∂ν := fun f hf_cont hf_supp ↦ by
    have hf_int : Integrable f ν := hf_cont.integrable_of_hasCompactSupport hf_supp
    rw [← setIntegral_condExp (semiflowInvariants_le φp) hf_int hB_inv_meas,
      setIntegral_congr_ae hB_meas ((hcond_const f hf_cont hf_supp).mono fun _ h _ ↦ h),
      setIntegral_const, smul_eq_mul]
  have hB_sq : ν.real B = ν.real B * ν.real B := by
    have hdiff_le : ∀ ε : ℝ, 0 < ε → |ν.real B - ν.real B * ν.real B| ≤ 2 * ε := by
      intro ε hε
      let indB : unitAreaLocus A → ℝ := B.indicator (fun _ ↦ (1 : ℝ))
      have hindB_int : Integrable indB ν := (integrable_const (1 : ℝ)).indicator hB_meas
      obtain ⟨f, hf_supp, hf_err, hf_cont, hf_int⟩ :=
        hindB_int.exists_hasCompactSupport_integral_sub_le hε
      have hB_int_eq : ∫ y in B, indB y ∂ν = ν.real B := by
        rw [setIntegral_congr_fun hB_meas fun y hy ↦ Set.indicator_of_mem hy _,
          setIntegral_const, smul_eq_mul, mul_one]
      have htot_eq : ∫ y, indB y ∂ν = ν.real B := by
        rw [integral_indicator hB_meas, setIntegral_const, smul_eq_mul, mul_one]
      have h1 : |ν.real B - ∫ y in B, f y ∂ν| ≤ ε := by
        rw [← hB_int_eq, ← integral_sub hindB_int.integrableOn hf_int.integrableOn]
        calc |∫ y in B, (indB y - f y) ∂ν|
            ≤ ∫ y in B, ‖indB y - f y‖ ∂ν := by
              rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
          _ ≤ ∫ y, ‖indB y - f y‖ ∂ν :=
              setIntegral_le_integral (hindB_int.sub hf_int).norm
                (Eventually.of_forall fun _ ↦ norm_nonneg _)
          _ ≤ ε := hf_err
      have h2 : |ν.real B - ∫ y, f y ∂ν| ≤ ε := by
        rw [← htot_eq, ← integral_sub hindB_int hf_int]
        have hnorm : |∫ y, (indB y - f y) ∂ν| ≤ ∫ y, ‖indB y - f y‖ ∂ν := by
          rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
        exact hnorm.trans hf_err
      have hB_le1 : ν.real B ≤ 1 := by
        rw [← probReal_univ (μ := ν)]; exact measureReal_mono (Set.subset_univ _)
      have hB_nn : 0 ≤ ν.real B := measureReal_nonneg
      rw [hB_prod f hf_cont hf_supp] at h1
      calc |ν.real B - ν.real B * ν.real B|
          = |(ν.real B - ν.real B * ∫ y, f y ∂ν) +
              ν.real B * ((∫ y, f y ∂ν) - ν.real B)| := by ring_nf
        _ ≤ |ν.real B - ν.real B * ∫ y, f y ∂ν| +
              |ν.real B * ((∫ y, f y ∂ν) - ν.real B)| := abs_add_le _ _
        _ ≤ ε + 1 * ε := by
            gcongr
            rw [abs_mul, abs_of_nonneg hB_nn, abs_sub_comm]
            exact mul_le_mul hB_le1 h2 (abs_nonneg _) zero_le_one
        _ = 2 * ε := by ring
    have hzero : |ν.real B - ν.real B * ν.real B| = 0 := by
      by_contra hne
      have hpos : 0 < |ν.real B - ν.real B * ν.real B| :=
        lt_of_le_of_ne (abs_nonneg _) (Ne.symm hne)
      have := hdiff_le (|ν.real B - ν.real B * ν.real B| / 4) (by linarith)
      linarith
    exact sub_eq_zero.mp (abs_eq_zero.mp hzero)
  have hS_eq_B : ν S = ν B := (measure_congr hB_ae_S).symm
  have hB01 : ν B = 0 ∨ ν Bᶜ = 0 := by
    rcases mul_eq_zero.mp (show ν.real B * (ν.real B - 1) = 0 by linarith) with h0 | h1
    · left
      exact (ENNReal.toReal_eq_zero_iff (ν B)).mp h0 |>.resolve_right (measure_ne_top ν B)
    · right
      have hB1 : ν B = 1 :=
        (ENNReal.toReal_eq_one_iff (ν B)).mp (by rw [← Measure.real]; linarith)
      rw [measure_compl hB_meas (measure_ne_top ν B), measure_univ, hB1, tsub_self]
  rw [eventuallyEmptyOrUniv_iff']
  rcases hB01 with h0 | h1
  · exact Or.inl (ae_eq_empty.mpr (hS_eq_B.trans h0))
  · refine Or.inr (ae_eq_univ.mpr ?_)
    have : ν Sᶜ = ν Bᶜ := measure_congr (EventuallyEqSet.compl hB_ae_S.symm)
    exact this.trans h1

end HopfConeFubini

end Dynamics
