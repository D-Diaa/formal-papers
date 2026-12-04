module

public import PaperLib.Topology.TopologicalGroup.FourierAlgebra.CenterDiagonal
public import PaperLib.Topology.LocallyCompactGroupLie.Plancherel.Corollaries
public import PaperLib.Topology.LocallyCompactGroupLie.Plancherel.HilbertAlgebra

import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Topology.Metrizable.Urysohn

/-!
# Plancherel Unitary Equivalence on Second-Countable Unimodular Type I Groups

Given a Plancherel dual realization `(X, μPl, e, π)` of a second-countable unimodular Type I
locally compact Hausdorff group `(G, μ)` over a standard Borel space `X`, this module establishes:

1. **Bruhat Dirac sequences and density**: countable Bruhat smooth approximate identities and
   uniform/compact-support approximation of `C_c(G, ℂ)` by Bruhat smooth functions, yielding
   density of Bruhat smooth functions in `L²(G, μ)`.
2. **Coordinate Hilbert–Schmidt direct integral**: identification of Hilbert–Schmidt operators on
   each fiber `H x` with the coordinate Hilbert fiber `FiberSpace (gsSupportPair e) x`, together
   with fiberwise adjoints and left/right operator multiplication.

## Main declarations

- `PaperLib.TopologicalGroup.PlancherelUnitary.exists_bruhat_approxIdentity`,
  `PaperLib.TopologicalGroup.PlancherelUnitary.exists_bruhat_approx_cc`,
  `PaperLib.TopologicalGroup.PlancherelUnitary.dense_bruhat_ccToL2`:
  Bruhat approximate identities and density in `C_c(G, ℂ)` and `L²(G, μ)`.
- `PaperLib.TopologicalGroup.PlancherelUnitary.gsSupportPair`,
  `PaperLib.TopologicalGroup.PlancherelUnitary.HSSpace`,
  `PaperLib.TopologicalGroup.PlancherelUnitary.hsMatrixOfOp`,
  `PaperLib.TopologicalGroup.PlancherelUnitary.opOfHSMatrix`,
  `PaperLib.TopologicalGroup.PlancherelUnitary.adjointHSFiber`,
  `PaperLib.TopologicalGroup.PlancherelUnitary.leftMulHSFiber`,
  `PaperLib.TopologicalGroup.PlancherelUnitary.rightMulHSFiber`:
  Hilbert–Schmidt coordinate matrices, fiberwise operations, and direct-integral Hilbert space.
-/

public section

open Filter MeasureTheory Set TopologicalSpace Topology
open _root_.TopologicalGroup _root_.TopologicalGroup.Plancherel
open PaperLib.TopologicalGroup.DirectIntegralPlancherel
open scoped CompactlySupported ComplexConjugate ENNReal InnerProductSpace NNReal Pointwise

namespace PaperLib
namespace TopologicalGroup
namespace PlancherelUnitary

universe u v w

/-! ### Part 1: Bruhat Dirac sequences and Bruhat density -/

section BruhatDensity

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]

/-- Countable Bruhat smooth approximate identity `(u_n)` with `u_n ≥ 0`, `∫ u_n = 1`,
`∫ ‖u_n‖ = 1`, and supports shrinking to `{1}`. -/
theorem exists_bruhat_approxIdentity :
    ∃ u : ℕ → C_c(G, ℂ),
      (∀ n, IsBruhatSmooth G (u n : G → ℂ)) ∧
      (∀ n g, 0 ≤ (u n g).re ∧ (u n g).im = 0) ∧
      (∀ n, ∫ g, u n g ∂μ = 1) ∧
      (∀ n, ∫ g, ‖u n g‖ ∂μ = 1) ∧
      (∀ U ∈ 𝓝 (1 : G), ∀ᶠ n in atTop, tsupport (u n : G → ℂ) ⊆ U) := by
  obtain ⟨U, hU⟩ := exists_antitone_basis (𝓝 (1 : G))
  have hstep (n : ℕ) : ∃ f : G → ℂ, IsBruhatSmooth G f ∧
      (∀ g : G, (f g).im = 0 ∧ 0 ≤ (f g).re) ∧ tsupport f ⊆ U n ∧ ∫ g, f g ∂μ = 1 :=
    exists_isBruhatSmooth_real_nonneg_tsupport_subset_integral_one μ (hU.mem n)
  choose f hf_sm hf_nn hf_supp hf_int using hstep
  let u : ℕ → C_c(G, ℂ) := fun n ↦ (hf_sm n).toCc
  refine ⟨u, fun n ↦ hf_sm n, fun n g ↦ ⟨(hf_nn n g).2, (hf_nn n g).1⟩,
    fun n ↦ hf_int n, fun n ↦ ?_, fun V hV ↦ ?_⟩
  · have hnorm : (fun g ↦ ‖u n g‖) = fun g ↦ (f n g).re := by
      funext g
      have hre : u n g = ((f n g).re : ℂ) := Complex.ext rfl (by simp [u, (hf_nn n g).1])
      rw [hre, Complex.norm_real, Real.norm_of_nonneg (hf_nn n g).2]
    rw [hnorm]
    have hint_f : Integrable (f n) μ :=
      (hf_sm n).continuous.integrable_of_hasCompactSupport (hf_sm n).hasCompactSupport
    have h := congrArg (RCLike.re (K := ℂ)) (hf_int n)
    rw [← integral_re hint_f] at h
    simpa only [RCLike.re_to_complex, Complex.one_re] using h
  · obtain ⟨N, hN⟩ := hU.mem_iff.mp hV
    exact eventually_atTop.mpr ⟨N, fun n hn ↦ (hf_supp n).trans ((hU.antitone hn).trans hN)⟩

omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
/-- Elementary right-uniform continuity of any `φ : C_c(G, ℂ)`: there is an open neighborhood `V`
of `1` such that `a⁻¹ * b ∈ V → ‖φ a - φ b‖ < δ`. -/
private lemma exists_open_nhds_one_left_unif (φ : C_c(G, ℂ)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ V : Set G, IsOpen V ∧ (1 : G) ∈ V ∧ (∀ v ∈ V, v⁻¹ ∈ V) ∧
      ∀ a b : G, a⁻¹ * b ∈ V → ‖φ a - φ b‖ < δ := by
  let K : Set G := tsupport (φ : G → ℂ)
  have hK : IsCompact K := φ.hasCompactSupport
  have hloc (x : G) : ∃ U : Set G, IsOpen U ∧ (1 : G) ∈ U ∧
      ∀ y ∈ x • (U * U), ‖φ y - φ x‖ < δ / 2 := by
    have hmem : {z : G | ‖φ (x * z) - φ x‖ < δ / 2} ∈ 𝓝 (1 : G) := by
      have hopen : IsOpen {z : G | ‖φ (x * z) - φ x‖ < δ / 2} :=
        isOpen_lt ((φ.continuous.comp (continuous_const_mul x)).sub continuous_const).norm
          continuous_const
      exact hopen.mem_nhds (by simp [hδ])
    have hmul_cont : ContinuousAt (fun p : G × G ↦ p.1 * p.2) (1, 1) := continuous_mul.continuousAt
    have hprod : (fun p : G × G ↦ p.1 * p.2) ⁻¹' {z : G | ‖φ (x * z) - φ x‖ < δ / 2} ∈
        𝓝 ((1 : G), (1 : G)) := hmul_cont.preimage_mem_nhds (by simpa using hmem)
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hprod
    rcases hprod with ⟨A, hA, B, hB, hAB⟩
    obtain ⟨U₀, hU₀_sub, hU₀_open, h1U₀⟩ := mem_nhds_iff.mp (Filter.inter_mem hA hB)
    refine ⟨U₀, hU₀_open, h1U₀, fun y hy ↦ ?_⟩
    rcases Set.mem_smul_set.mp hy with ⟨z, hz, rfl⟩
    rcases Set.mem_mul.mp hz with ⟨u₁, hu₁, u₂, hu₂, rfl⟩
    have hpair : (u₁, u₂) ∈ A ×ˢ B := ⟨(hU₀_sub hu₁).1, (hU₀_sub hu₂).2⟩
    simpa [smul_eq_mul] using hAB hpair
  choose U hU_open h1U hU_lt using hloc
  have hcov : K ⊆ ⋃ x ∈ K, x • U x := fun x hx ↦
    Set.mem_iUnion₂.mpr ⟨x, hx, ⟨1, h1U x, by simp⟩⟩
  obtain ⟨s, hsK, hs_fin, hs_cov⟩ := hK.elim_finite_subcover_image
    (fun x _ ↦ (hU_open x).smul x) hcov
  let V : Set G := (⋂ x ∈ s, U x) ∩ (⋂ x ∈ s, (U x)⁻¹)
  have hV_open : IsOpen V :=
    (hs_fin.isOpen_biInter fun x _ ↦ hU_open x).inter
      (hs_fin.isOpen_biInter fun x _ ↦ (hU_open x).inv)
  have h1V : (1 : G) ∈ V := ⟨Set.mem_iInter₂.mpr fun x _ ↦ h1U x,
    Set.mem_iInter₂.mpr fun x _ ↦ by simpa using h1U x⟩
  have hV_symm : ∀ v ∈ V, v⁻¹ ∈ V := fun v hv ↦ by
    refine ⟨Set.mem_iInter₂.mpr fun x hx ↦ ?_, Set.mem_iInter₂.mpr fun x hx ↦ ?_⟩
    · have := Set.mem_iInter₂.mp hv.2 x hx
      simpa using this
    · have := Set.mem_iInter₂.mp hv.1 x hx
      simpa using this
  refine ⟨V, hV_open, h1V, hV_symm, fun a b hab ↦ ?_⟩
  by_cases ha : a ∈ K
  · obtain ⟨x, hxs, hax⟩ := Set.mem_iUnion₂.mp (hs_cov ha)
    rcases Set.mem_smul_set.mp hax with ⟨u, hu, rfl⟩
    have hv : (x * u)⁻¹ * b ∈ U x := Set.mem_iInter₂.mp hab.1 x hxs
    have h1 : ‖φ (x * u) - φ x‖ < δ / 2 :=
      hU_lt x (x * u) ⟨u * 1, Set.mul_mem_mul hu (h1U x), by simp⟩
    have h2 : ‖φ b - φ x‖ < δ / 2 := by
      have hb : b = x * (u * ((x * u)⁻¹ * b)) := by group
      have hb_mem : b ∈ x • (U x * U x) :=
        ⟨u * ((x * u)⁻¹ * b), Set.mul_mem_mul hu hv, hb.symm⟩
      exact hU_lt x b hb_mem
    calc ‖φ (x * u) - φ b‖ = ‖(φ (x * u) - φ x) - (φ b - φ x)‖ := by ring_nf
      _ ≤ ‖φ (x * u) - φ x‖ + ‖φ b - φ x‖ := norm_sub_le _ _
      _ < δ / 2 + δ / 2 := add_lt_add h1 h2
      _ = δ := add_halves δ
  · by_cases hb : b ∈ K
    · obtain ⟨x, hxs, hbx⟩ := Set.mem_iUnion₂.mp (hs_cov hb)
      rcases Set.mem_smul_set.mp hbx with ⟨u, hu, rfl⟩
      have hba : (x * u)⁻¹ * a ∈ V := by
        have := hV_symm (a⁻¹ * (x * u)) hab
        simpa [mul_inv_rev, mul_assoc] using this
      have hv : (x * u)⁻¹ * a ∈ U x := Set.mem_iInter₂.mp hba.1 x hxs
      have h1 : ‖φ (x * u) - φ x‖ < δ / 2 :=
        hU_lt x (x * u) ⟨u * 1, Set.mul_mem_mul hu (h1U x), by simp⟩
      have h2 : ‖φ a - φ x‖ < δ / 2 := by
        have ha' : a = x * (u * ((x * u)⁻¹ * a)) := by group
        have ha_mem : a ∈ x • (U x * U x) :=
          ⟨u * ((x * u)⁻¹ * a), Set.mul_mem_mul hu hv, ha'.symm⟩
        exact hU_lt x a ha_mem
      calc ‖φ a - φ (x * u)‖ = ‖(φ a - φ x) - (φ (x * u) - φ x)‖ := by ring_nf
        _ ≤ ‖φ a - φ x‖ + ‖φ (x * u) - φ x‖ := norm_sub_le _ _
        _ < δ / 2 + δ / 2 := add_lt_add h2 h1
        _ = δ := add_halves δ
    · have hfa : φ a = 0 := image_eq_zero_of_notMem_tsupport ha
      have hfb : φ b = 0 := image_eq_zero_of_notMem_tsupport hb
      simpa [hfa, hfb] using hδ

omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
/-- Elementary left-uniform continuity of `φ : C_c(G, ℂ)`: there is an open symmetric neighborhood
`V` of `1` such that `b * a⁻¹ ∈ V → ‖φ a - φ b‖ < δ`. -/
private lemma exists_open_nhds_one_right_unif (φ : C_c(G, ℂ)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ V : Set G, IsOpen V ∧ (1 : G) ∈ V ∧ (∀ v ∈ V, v⁻¹ ∈ V) ∧
      ∀ a b : G, b * a⁻¹ ∈ V → ‖φ a - φ b‖ < δ := by
  let φinv : C_c(G, ℂ) :=
    ⟨⟨fun g ↦ φ g⁻¹, φ.continuous.comp continuous_inv⟩, φ.hasCompactSupport.comp_homeomorph
      (Homeomorph.inv G)⟩
  obtain ⟨V, hVo, h1V, hVs, hVlt⟩ := exists_open_nhds_one_left_unif φinv hδ
  refine ⟨V, hVo, h1V, hVs, fun a b hab ↦ ?_⟩
  have h1 : (a⁻¹)⁻¹ * b⁻¹ ∈ V := by
    have := hVs (b * a⁻¹) hab
    simpa [mul_inv_rev] using this
  have h2 : ‖φ (a⁻¹)⁻¹ - φ (b⁻¹)⁻¹‖ < δ := hVlt a⁻¹ b⁻¹ h1
  simpa using h2

omit [SecondCountableTopology G] in
/-- **Uniform Bruhat approximation with controlled support**: every `f : C_c(G, ℂ)` can be
uniformly approximated within `ε` by a Bruhat smooth function `h` whose support is contained in
`tsupport f * W` for any prescribed compact neighborhood `W` of `1`. -/
theorem exists_bruhat_approx_cc [μ.IsMulRightInvariant] [μ.IsInvInvariant]
    (f : C_c(G, ℂ)) {ε : ℝ} (hε : 0 < ε) {W : Set G} (hW : W ∈ 𝓝 (1 : G)) :
    ∃ h : C_c(G, ℂ), IsBruhatSmooth G (h : G → ℂ) ∧
      tsupport (h : G → ℂ) ⊆ tsupport (f : G → ℂ) * W ∧
      ∀ g : G, ‖h g - f g‖ < ε := by
  let K : Set G := tsupport (f : G → ℂ)
  have hK : IsCompact K := f.hasCompactSupport
  obtain ⟨W₀, hW₀_nhds, hW₀_sub, hW₀_comp⟩ := local_compact_nhds hW
  obtain ⟨V₁, hV₁_open, h1V₁, _, hV₁_lt⟩ :=
    exists_open_nhds_one_left_unif f (half_pos hε)
  have hW₁_nhds : W₀ ∩ V₁ ∈ 𝓝 (1 : G) :=
    Filter.inter_mem hW₀_nhds (hV₁_open.mem_nhds h1V₁)
  obtain ⟨ψf, hψ_sm, hψ_nn, hψ_supp, hψ_int⟩ :=
    exists_isBruhatSmooth_real_nonneg_tsupport_subset_integral_one μ hW₁_nhds
  let ψ : C_c(G, ℂ) := hψ_sm.toCc
  have hψ_eq (g : G) : ψ g = ψf g := rfl
  have hψ_re_eq (g : G) : ψ g = ((ψ g).re : ℂ) :=
    Complex.ext rfl (by simp [hψ_eq, (hψ_nn g).1])
  have hψ_norm (g : G) : ‖ψ g‖ = (ψ g).re := by
    rw [hψ_re_eq g]
    exact Complex.norm_of_nonneg (hψ_nn g).2
  have hψ_re_int : ∫ g, (ψ g).re ∂μ = 1 := by
    have h := congrArg (RCLike.re (K := ℂ)) hψ_int
    rw [← integral_re (hψ_sm.continuous.integrable_of_hasCompactSupport hψ_sm.hasCompactSupport)]
      at h
    simpa only [hψ_eq, RCLike.re_to_complex, Complex.one_re] using h
  -- Step 1: Convolution `f ★ ψ` is within `ε / 2` of `f` uniformly.
  have hconv_lt (g : G) : ‖MeasureTheory.haarConv μ f ψ g - f g‖ ≤ ε / 2 := by
    have hsub : MeasureTheory.haarConv μ f ψ g = ∫ u : G, f (g * u⁻¹) * ψ u ∂μ := by
      rw [MeasureTheory.haarConv_apply]
      calc ∫ t : G, f t * ψ (t⁻¹ * g) ∂μ
          = ∫ t : G, f (g * (t⁻¹ * g)⁻¹) * ψ (t⁻¹ * g) ∂μ := by
              congr 1; ext t; simp [mul_inv_rev]
        _ = ∫ s : G, f (g * (s * g)⁻¹) * ψ (s * g) ∂μ :=
              ((Measure.measurePreserving_inv μ).integral_comp
                (Homeomorph.inv G).measurableEmbedding
                (fun s ↦ f (g * (s * g)⁻¹) * ψ (s * g)))
        _ = ∫ u : G, f (g * u⁻¹) * ψ u ∂μ :=
              integral_mul_right_eq_self (fun u ↦ f (g * u⁻¹) * ψ u) g
    have hfg : f g = ∫ u : G, f g * ψ u ∂μ := by
      rw [integral_const_mul]
      change f g = f g * ∫ u : G, ψf u ∂μ
      rw [hψ_int, mul_one]
    have hint1 : Integrable (fun u : G ↦ f (g * u⁻¹) * ψ u) μ :=
      ((f.continuous.comp ((continuous_const_mul g).comp continuous_inv)).mul
        ψ.continuous).integrable_of_hasCompactSupport ψ.hasCompactSupport.mul_left
    have hint2 : Integrable (fun u : G ↦ f g * ψ u) μ :=
      (continuous_const.mul ψ.continuous).integrable_of_hasCompactSupport
        ψ.hasCompactSupport.mul_left
    have hdiff : MeasureTheory.haarConv μ f ψ g - f g = ∫ u : G, (f (g * u⁻¹) - f g) * ψ u ∂μ := by
      calc MeasureTheory.haarConv μ f ψ g - f g
          = (∫ u : G, f (g * u⁻¹) * ψ u ∂μ) - ∫ u : G, f g * ψ u ∂μ := by
              rw [hsub]; conv_lhs => rw [hfg]
        _ = ∫ u : G, (f (g * u⁻¹) * ψ u - f g * ψ u) ∂μ := (integral_sub hint1 hint2).symm
        _ = ∫ u : G, (f (g * u⁻¹) - f g) * ψ u ∂μ :=
              integral_congr_ae (.of_forall fun u ↦ (sub_mul _ _ _).symm)
    rw [hdiff]
    have hint_re : Integrable (fun u : G ↦ (ψ u).re) μ :=
      (Complex.continuous_re.comp ψ.continuous).integrable_of_hasCompactSupport
        (ψ.hasCompactSupport.comp_left Complex.zero_re)
    calc ‖∫ u : G, (f (g * u⁻¹) - f g) * ψ u ∂μ‖
        ≤ ∫ u : G, ‖(f (g * u⁻¹) - f g) * ψ u‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ u : G, (ε / 2) * (ψ u).re ∂μ := by
          refine integral_mono ((hint1.sub hint2).norm.congr (.of_forall fun u ↦ by
            simp only [Pi.sub_apply, ← sub_mul])) (hint_re.const_mul _) fun u ↦ ?_
          rw [norm_mul, hψ_norm u]
          by_cases hu : u ∈ tsupport (ψ : G → ℂ)
          · have huV : u ∈ V₁ := (hψ_supp hu).2
            have hlt : ‖f (g * u⁻¹) - f g‖ < ε / 2 := by
              have hinv : (g * u⁻¹)⁻¹ * g ∈ V₁ := by simpa [mul_inv_rev, mul_assoc] using huV
              exact hV₁_lt (g * u⁻¹) g hinv
            exact mul_le_mul_of_nonneg_right hlt.le (hψ_nn u).2
          · have h0 : ψ u = 0 := image_eq_zero_of_notMem_tsupport hu
            simp [h0]
      _ = (ε / 2) * ∫ u : G, (ψ u).re ∂μ := integral_const_mul _ _
      _ = ε / 2 := by rw [hψ_re_int, mul_one]
  -- Step 2: Approximate `f ★ ψ` uniformly within `ε / 2` by a finite Riemann sum over `K`.
  have hμK_lt : μ K < ∞ := hK.measure_lt_top
  let Mμ : ℝ := (μ K).toReal
  have hMμ_nn : 0 ≤ Mμ := ENNReal.toReal_nonneg
  let η : ℝ := ε / (2 * (Mμ + 1))
  have hη : 0 < η := by positivity
  obtain ⟨Mf, hMf_pos, hMf_bd⟩ : ∃ M : ℝ, 0 < M ∧ ∀ t : G, ‖f t‖ ≤ M := by
    by_cases hne : K.Nonempty
    · obtain ⟨t₀, _, ht₀⟩ := hK.exists_isMaxOn hne f.continuous.norm.continuousOn
      refine ⟨‖f t₀‖ + 1, by positivity, fun t ↦ ?_⟩
      by_cases ht : t ∈ K
      · have hle : ‖f t‖ ≤ ‖f t₀‖ := ht₀ ht
        linarith
      · have h0 : f t = 0 := image_eq_zero_of_notMem_tsupport ht
        rw [h0, norm_zero]; positivity
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      exact ⟨1, zero_lt_one, fun t ↦ by
        have h0 : f t = 0 := image_eq_zero_of_notMem_tsupport
          (by rw [show tsupport (f : G → ℂ) = K from rfl, hne]; exact Set.notMem_empty t)
        simp [h0]⟩
  obtain ⟨Mψ, hMψ_pos, hMψ_bd⟩ : ∃ M : ℝ, 0 < M ∧ ∀ t : G, ‖ψ t‖ ≤ M := by
    by_cases hne : (tsupport (ψ : G → ℂ)).Nonempty
    · obtain ⟨t₀, _, ht₀⟩ := ψ.hasCompactSupport.exists_isMaxOn hne ψ.continuous.norm.continuousOn
      refine ⟨‖ψ t₀‖ + 1, by positivity, fun t ↦ ?_⟩
      by_cases ht : t ∈ tsupport (ψ : G → ℂ)
      · have hle : ‖ψ t‖ ≤ ‖ψ t₀‖ := ht₀ ht
        linarith
      · have h0 : ψ t = 0 := image_eq_zero_of_notMem_tsupport ht
        rw [h0, norm_zero]; positivity
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      exact ⟨1, zero_lt_one, fun t ↦ by
        have h0 : ψ t = 0 := image_eq_zero_of_notMem_tsupport
          (by rw [hne]; exact Set.notMem_empty t)
        simp [h0]⟩
  obtain ⟨Vf, hVf_open, h1Vf, _, hVf_lt⟩ :=
    exists_open_nhds_one_left_unif f (show 0 < η / (2 * Mψ) by positivity)
  obtain ⟨Vψ, hVψ_open, h1Vψ, hVψ_symm, hVψ_lt⟩ :=
    exists_open_nhds_one_right_unif ψ (show 0 < η / (2 * Mf) by positivity)
  let V : Set G := Vf ∩ Vψ
  have hV_open : IsOpen V := hVf_open.inter hVψ_open
  have h1V : (1 : G) ∈ V := ⟨h1Vf, h1Vψ⟩
  have hcovK : K ⊆ ⋃ t ∈ K, t • V := fun t ht ↦ Set.mem_iUnion₂.mpr ⟨t, ht, ⟨1, h1V, by simp⟩⟩
  obtain ⟨s, hsK, hs_fin, hs_cov⟩ := hK.elim_finite_subcover_image
    (fun t _ ↦ hV_open.smul t) hcovK
  let L : List G := hs_fin.toFinset.toList
  let m : ℕ := L.length
  let pts : Fin m → G := fun i ↦ L.get i
  have hptsK (i : Fin m) : pts i ∈ K :=
    hsK (hs_fin.mem_toFinset.mp (Finset.mem_toList.mp (List.get_mem L i)))
  let Uset : Fin m → Set G := fun i ↦ (pts i • V) ∩ K
  have hUset_meas (i : Fin m) : MeasurableSet (Uset i) :=
    ((hV_open.smul (pts i)).measurableSet).inter hK.measurableSet
  have hUset_cov : K ⊆ ⋃ i : Fin m, Uset i := fun t ht ↦ by
    obtain ⟨x, hxs, htx⟩ := Set.mem_iUnion₂.mp (hs_cov ht)
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp (Finset.mem_toList.mpr (hs_fin.mem_toFinset.mpr hxs))
    exact Set.mem_iUnion.mpr ⟨i, ⟨by change t ∈ L.get i • V; rw [hi]; exact htx, ht⟩⟩
  -- Disjointify `Uset i` into measurable sets `A i ⊆ Uset i` partitioning `K`.
  let A : Fin m → Set G := fun i ↦ Uset i \ ⋃ (j : Fin m) (_ : j < i), Uset j
  have hA_meas (i : Fin m) : MeasurableSet (A i) :=
    (hUset_meas i).diff (MeasurableSet.biUnion (Set.to_countable _) fun j _ ↦ hUset_meas j)
  have hA_sub_U (i : Fin m) : A i ⊆ Uset i := Set.sdiff_subset
  have hA_sub_K (i : Fin m) : A i ⊆ K := fun _ hx ↦ (hA_sub_U i hx).2
  have hA_disj : Pairwise (Function.onFun Disjoint A) := by
    intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    intro x hxi hxj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hxj.2 (Set.mem_iUnion₂.mpr ⟨i, hlt, hxi.1⟩)
    · exact hxi.2 (Set.mem_iUnion₂.mpr ⟨j, hgt, hxj.1⟩)
  have hA_union : (⋃ i : Fin m, A i) = K := by
    refine Set.Subset.antisymm (Set.iUnion_subset hA_sub_K) fun t ht ↦ ?_
    have hex : ∃ i : Fin m, t ∈ Uset i := Set.mem_iUnion.mp (hUset_cov ht)
    classical
    let n₀ := Nat.find (show ∃ k : ℕ, ∃ hk : k < m, t ∈ Uset ⟨k, hk⟩ from
      let ⟨i, hi⟩ := hex; ⟨i.1, i.2, hi⟩)
    have hn₀ := Nat.find_spec (show ∃ k : ℕ, ∃ hk : k < m, t ∈ Uset ⟨k, hk⟩ from
      let ⟨i, hi⟩ := hex; ⟨i.1, i.2, hi⟩)
    obtain ⟨hk, htU⟩ := hn₀
    refine Set.mem_iUnion.mpr ⟨⟨n₀, hk⟩, htU, fun hprev ↦ ?_⟩
    obtain ⟨j, hjlt, htj⟩ := Set.mem_iUnion₂.mp hprev
    exact Nat.find_min _ hjlt ⟨j.2, htj⟩
  let hfun : G → ℂ := fun g ↦ ∑ i : Fin m, (((μ (A i)).toReal : ℂ) * f (pts i)) * ψ ((pts i)⁻¹ * g)
  have hh_sm : IsBruhatSmooth G hfun :=
    IsBruhatSmooth.finset_sum Finset.univ fun i _ ↦
      (hψ_sm.translate_left (pts i)).const_smul (((μ (A i)).toReal : ℂ) * f (pts i))
  refine ⟨hh_sm.toCc, hh_sm, ?_, fun g ↦ ?_⟩
  · have hKW_closed : IsClosed (K * W₀) := (hK.mul hW₀_comp).isClosed
    have hsupp_sub : Function.support hfun ⊆ K * W₀ := fun g hg ↦ by
      by_contra hnot
      refine hg (Finset.sum_eq_zero fun i _ ↦ ?_)
      have hnot_supp : (pts i)⁻¹ * g ∉ tsupport (ψ : G → ℂ) := fun hmem ↦
        hnot (Set.mem_mul.mpr ⟨pts i, hptsK i, (pts i)⁻¹ * g, (hψ_supp hmem).1, by group⟩)
      have h0 : ψ ((pts i)⁻¹ * g) = 0 := image_eq_zero_of_notMem_tsupport hnot_supp
      simp [h0]
    exact (closure_minimal hsupp_sub hKW_closed).trans
      (Set.mul_subset_mul_left hW₀_sub)
  · have hdiff_conv : ‖hfun g - MeasureTheory.haarConv μ f ψ g‖ < ε / 2 := by
      have hint_conv : Integrable (fun t : G ↦ f t * ψ (t⁻¹ * g)) μ :=
        (f.continuous.mul (ψ.continuous.comp (continuous_inv.mul continuous_const)))
          |>.integrable_of_hasCompactSupport f.hasCompactSupport.mul_right
      have hconv_K : MeasureTheory.haarConv μ f ψ g = ∫ t in K, f t * ψ (t⁻¹ * g) ∂μ := by
        rw [MeasureTheory.haarConv_apply]
        refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ ?_).symm
        have h0 : f t = 0 := image_eq_zero_of_notMem_tsupport ht
        simp [h0]
      have hbi : (⋃ i : Fin m, A i) = ⋃ i ∈ (Finset.univ : Finset (Fin m)), A i := by simp
      have hconv_sum : MeasureTheory.haarConv μ f ψ g =
          ∑ i : Fin m, ∫ t in A i, f t * ψ (t⁻¹ * g) ∂μ := by
        rw [hconv_K, ← hA_union, hbi]
        exact integral_biUnion_finset Finset.univ (fun i _ ↦ hA_meas i)
          (fun i _ j _ hij ↦ hA_disj hij) (fun i _ ↦ hint_conv.integrableOn)
      have hh_sum : hfun g =
          ∑ i : Fin m, ∫ _ in A i, f (pts i) * ψ ((pts i)⁻¹ * g) ∂μ := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [setIntegral_const, Measure.real_def, Complex.real_smul, mul_assoc]
      rw [hh_sum, hconv_sum, ← Finset.sum_sub_distrib]
      have hterm_le (i : Fin m) :
          ‖(∫ _ in A i, f (pts i) * ψ ((pts i)⁻¹ * g) ∂μ) -
            (∫ t in A i, f t * ψ (t⁻¹ * g) ∂μ)‖ ≤ η * (μ (A i)).toReal := by
        have hμAi_lt : μ (A i) < ∞ := (measure_mono (hA_sub_K i)).trans_lt hμK_lt
        have _ : IsFiniteMeasure (μ.restrict (A i)) := ⟨by simpa using hμAi_lt⟩
        rw [← integral_sub (integrableOn_const hμAi_lt.ne) hint_conv.integrableOn]
        refine (norm_integral_le_integral_norm _).trans ?_
        have hpt : ∀ t ∈ A i, ‖f (pts i) * ψ ((pts i)⁻¹ * g) - f t * ψ (t⁻¹ * g)‖ ≤ η := by
          intro t ht
          have htv : t ∈ pts i • V := (hA_sub_U i ht).1
          rcases Set.mem_smul_set.mp htv with ⟨v, hv, rfl⟩
          have hv1 : (pts i)⁻¹ * (pts i * v) ∈ Vf := by simpa using hv.1
          have hv2 : ((pts i * v)⁻¹ * g) * ((pts i)⁻¹ * g)⁻¹ ∈ Vψ := by
            have : ((pts i * v)⁻¹ * g) * ((pts i)⁻¹ * g)⁻¹ = v⁻¹ := by group
            rw [this]; exact hVψ_symm v hv.2
          have h1 := hVf_lt (pts i) (pts i * v) hv1
          have h2 := hVψ_lt ((pts i)⁻¹ * g) ((pts i * v)⁻¹ * g) hv2
          have hsplit : f (pts i) * ψ ((pts i)⁻¹ * g) - f (pts i * v) * ψ ((pts i * v)⁻¹ * g) =
              (f (pts i) - f (pts i * v)) * ψ ((pts i)⁻¹ * g) +
              f (pts i * v) * (ψ ((pts i)⁻¹ * g) - ψ ((pts i * v)⁻¹ * g)) := by ring
          simp only [smul_eq_mul]
          rw [hsplit]
          calc ‖(f (pts i) - f (pts i * v)) * ψ ((pts i)⁻¹ * g) +
                f (pts i * v) * (ψ ((pts i)⁻¹ * g) - ψ ((pts i * v)⁻¹ * g))‖
              ≤ ‖f (pts i) - f (pts i * v)‖ * ‖ψ ((pts i)⁻¹ * g)‖ +
                ‖f (pts i * v)‖ * ‖ψ ((pts i)⁻¹ * g) - ψ ((pts i * v)⁻¹ * g)‖ :=
                (norm_add_le _ _).trans (by rw [norm_mul, norm_mul])
            _ ≤ (η / (2 * Mψ)) * Mψ + Mf * (η / (2 * Mf)) := add_le_add
                (mul_le_mul h1.le (hMψ_bd _) (norm_nonneg _) (by positivity))
                (mul_le_mul (hMf_bd _) h2.le (norm_nonneg _) hMf_pos.le)
            _ = η := by field_simp [hMψ_pos.ne', hMf_pos.ne']; ring
        calc ∫ t in A i, ‖f (pts i) * ψ ((pts i)⁻¹ * g) - f t * ψ (t⁻¹ * g)‖ ∂μ
            ≤ ∫ _ in A i, η ∂μ := by
              refine setIntegral_mono_on (((integrableOn_const hμAi_lt.ne).sub
                hint_conv.integrableOn).norm) (integrableOn_const hμAi_lt.ne) (hA_meas i) hpt
          _ = η * (μ (A i)).toReal := by rw [setIntegral_const, smul_eq_mul, Measure.real_def,
              mul_comm]
      have hsum_meas : (∑ i : Fin m, (μ (A i)).toReal) = Mμ := by
        have hμ_eq : μ K = ∑ i : Fin m, μ (A i) := by
          rw [← hA_union, hbi]
          exact measure_biUnion_finset (fun i _ j _ hij ↦ hA_disj hij) (fun i _ ↦ hA_meas i)
        rw [show Mμ = (μ K).toReal from rfl, hμ_eq, ENNReal.toReal_sum]
        intro i _
        exact ((measure_mono (hA_sub_K i)).trans_lt hμK_lt).ne
      calc ‖∑ i : Fin m, ((∫ _ in A i, f (pts i) * ψ ((pts i)⁻¹ * g) ∂μ) -
              (∫ t in A i, f t * ψ (t⁻¹ * g) ∂μ))‖
          ≤ ∑ i : Fin m, ‖(∫ _ in A i, f (pts i) * ψ ((pts i)⁻¹ * g) ∂μ) -
              (∫ t in A i, f t * ψ (t⁻¹ * g) ∂μ)‖ := norm_sum_le _ _
        _ ≤ ∑ i : Fin m, η * (μ (A i)).toReal := Finset.sum_le_sum fun i _ ↦ hterm_le i
        _ = η * ∑ i : Fin m, (μ (A i)).toReal := (Finset.mul_sum _ _ _).symm
        _ = η * Mμ := by rw [hsum_meas]
        _ < ε / 2 := by
            dsimp only [η]
            have hpos : 0 < 2 * (Mμ + 1) := by positivity
            rw [div_mul_eq_mul_div, div_lt_div_iff₀ hpos two_pos]
            nlinarith
    have htri : ‖hfun g - f g‖ ≤
        ‖hfun g - MeasureTheory.haarConv μ f ψ g‖ + ‖MeasureTheory.haarConv μ f ψ g - f g‖ := by
      have : hfun g - f g = (hfun g - MeasureTheory.haarConv μ f ψ g) +
          (MeasureTheory.haarConv μ f ψ g - f g) := by ring
      rw [this]; exact norm_add_le _ _
    exact htri.trans_lt (by linarith [hdiff_conv, hconv_lt g])

/-- Density of Bruhat smooth functions in `L²(G, μ)`. -/
theorem dense_bruhat_ccToL2 [μ.IsMulRightInvariant] [μ.IsInvInvariant]
    (ξ : Lp ℂ 2 μ) {ε : ℝ} (hε : 0 < ε) :
    ∃ h : C_c(G, ℂ), IsBruhatSmooth G (h : G → ℂ) ∧ ‖ccToL2 μ h - ξ‖ < ε := by
  obtain ⟨f, hf⟩ := Metric.denseRange_iff.mp (denseRange_ccToL2 μ) ξ (ε / 2) (half_pos hε)
  obtain ⟨W, hW_comp, hW_nhds⟩ := exists_compact_mem_nhds (1 : G)
  let K : Set G := tsupport (f : G → ℂ) * W
  have hK_comp : IsCompact K := f.hasCompactSupport.mul hW_comp
  let M : ℝ := Real.sqrt (μ K).toReal + 1
  have hM_pos : 0 < M := by positivity
  obtain ⟨h, hh_sm, hh_supp, hh_lt⟩ :=
    exists_bruhat_approx_cc μ f (show 0 < ε / (2 * M) by positivity) hW_nhds
  refine ⟨h, hh_sm, ?_⟩
  have hdiff_l2 : ‖ccToL2 μ h - ccToL2 μ f‖ < ε / 2 := by
    rw [← map_sub]
    have hsq : ‖ccToL2 μ (h - f)‖ ^ 2 ≤ (ε / (2 * M)) ^ 2 * (μ K).toReal := by
      rw [norm_ccToL2_sq μ (h - f)]
      have hsupp_sub : tsupport ((h - f : C_c(G, ℂ)) : G → ℂ) ⊆ K := by
        have h1 : tsupport (f : G → ℂ) ⊆ K := fun t ht ↦
          Set.mem_mul.mpr ⟨t, ht, 1, mem_of_mem_nhds hW_nhds, mul_one t⟩
        exact (tsupport_sub (f := (h : G → ℂ)) (g := (f : G → ℂ))).trans
          (Set.union_subset hh_supp h1)
      have hint : Integrable (fun g ↦ ‖(h - f) g‖ ^ 2) μ := by
        have hcs : HasCompactSupport (fun g ↦ ‖(h - f) g‖ ^ 2) :=
          HasCompactSupport.comp_left (h - f).hasCompactSupport (g := fun z : ℂ ↦ ‖z‖ ^ 2) (by simp)
        exact ((h - f).continuous.norm.pow 2).integrable_of_hasCompactSupport hcs
      calc ∫ g, ‖(h - f) g‖ ^ 2 ∂μ
          = ∫ g in K, ‖(h - f) g‖ ^ 2 ∂μ := by
            refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun g hg ↦ ?_).symm
            have h0 : (h - f) g = 0 := image_eq_zero_of_notMem_tsupport
              (fun hm ↦ hg (hsupp_sub hm))
            rw [h0, norm_zero, zero_pow two_ne_zero]
        _ ≤ ∫ _ in K, (ε / (2 * M)) ^ 2 ∂μ := by
            refine setIntegral_mono_on hint.integrableOn
              (integrableOn_const hK_comp.measure_lt_top.ne) hK_comp.measurableSet fun g _ ↦ ?_
            have hlt : ‖(h - f) g‖ ≤ ε / (2 * M) := (hh_lt g).le
            exact sq_le_sq' (by linarith [norm_nonneg ((h - f) g)]) hlt
        _ = (ε / (2 * M)) ^ 2 * (μ K).toReal := by
            rw [setIntegral_const, smul_eq_mul, Measure.real_def, mul_comm]
    have hbd : (ε / (2 * M)) ^ 2 * (μ K).toReal < (ε / 2) ^ 2 := by
      have hsq_lt : (μ K).toReal < M ^ 2 := by
        have hnn : 0 ≤ Real.sqrt (μ K).toReal := Real.sqrt_nonneg _
        have hsq' : (Real.sqrt (μ K).toReal) ^ 2 = (μ K).toReal :=
          Real.sq_sqrt ENNReal.toReal_nonneg
        dsimp only [M]; nlinarith
      have h1 : (ε / (2 * M)) ^ 2 * (μ K).toReal < (ε / (2 * M)) ^ 2 * M ^ 2 :=
        mul_lt_mul_of_pos_left hsq_lt (by positivity)
      have h2 : (ε / (2 * M)) ^ 2 * M ^ 2 = (ε / 2) ^ 2 := by
        field_simp [hM_pos.ne']
      linarith
    exact (sq_lt_sq₀ (norm_nonneg _) (half_pos hε).le).mp (hsq.trans_lt hbd)
  have hf' : ‖ccToL2 μ f - ξ‖ < ε / 2 := by
    rw [dist_comm, dist_eq_norm] at hf
    exact hf
  calc ‖ccToL2 μ h - ξ‖ = ‖(ccToL2 μ h - ccToL2 μ f) + (ccToL2 μ f - ξ)‖ := by abel_nf
    _ ≤ ‖ccToL2 μ h - ccToL2 μ f‖ + ‖ccToL2 μ f - ξ‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add hdiff_l2 hf'
    _ = ε := add_halves ε

end BruhatDensity

/-! ### Part 2: Coordinate Hilbert–Schmidt matrix spaces -/

section HSMatrixSpace

variable {X : Type w} [MeasurableSpace X]
  {H : X → Type v} [∀ x, NormedAddCommGroup (H x)] [∀ x, InnerProductSpace ℂ (H x)]

/-- Support sets `E2 p := gsSupport e (unpair p).1 ∩ gsSupport e (unpair p).2` indexing nonzero
matrix entries of Hilbert–Schmidt operators on `H x`. -/
def gsSupportPair (e : ℕ → ∀ x : X, H x) (p : ℕ) : Set X :=
  gsSupport e (Nat.unpair p).1 ∩ gsSupport e (Nat.unpair p).2

omit [MeasurableSpace X] in
lemma mem_gsSupportPair {e : ℕ → ∀ x : X, H x} {p : ℕ} {x : X} :
    x ∈ gsSupportPair e p ↔ x ∈ gsSupport e (Nat.unpair p).1 ∧ x ∈ gsSupport e (Nat.unpair p).2 :=
  Iff.rfl

lemma measurableSet_gsSupportPair {e : ℕ → ∀ x : X, H x} (he : IsFundamentalMeasurableSeq e)
    (p : ℕ) : MeasurableSet (gsSupportPair e p) :=
  (measurableSet_gsSupport he _).inter (measurableSet_gsSupport he _)

/-- Fundamental measurable basis of the Hilbert–Schmidt direct integral over `(X, μPl)`. -/
lemma hsBasis {e : ℕ → ∀ x : X, H x} (he : IsFundamentalMeasurableSeq e) :
    IsFundamentalMeasurableSeq (fiberBasis.{w, v} (gsSupportPair e)) :=
  isFundamentalMeasurableSeq_fiberBasis.{w, v} (measurableSet_gsSupportPair he)

/-- Direct integral `∫_X^⊕ HS(H x) dμPl(x)` realized via coordinate Hilbert–Schmidt matrices. -/
abbrev HSSpace {e : ℕ → ∀ x : X, H x} (he : IsFundamentalMeasurableSeq e) (μPl : Measure X) :=
  DirectIntegralL2 (hsBasis he) μPl

section HSComplete

variable [∀ x, CompleteSpace (H x)]

/-- Orthonormal Hilbert basis of `H x` formed by the nonzero Gram–Schmidt vectors `gsVec e i x`. -/
noncomputable def gsHilbertBasis {e : ℕ → ∀ x : X, H x} (he : IsFundamentalMeasurableSeq e)
    (x : X) : HilbertBasis {i : ℕ // x ∈ gsSupport e i} ℂ (H x) :=
  HilbertBasis.mkOfOrthogonalEqBot
    (v := fun i : {i : ℕ // x ∈ gsSupport e i} ↦ gsVec e i.1 x)
    (orthonormal_iff_ite.mpr fun i j ↦ by
      by_cases hij : i = j
      · subst hij
        simp only [ite_true]
        exact inner_gsVec_self_of_mem i.2
      · simp only [hij, ite_false]
        exact gsVec_orthogonal (Subtype.coe_ne_coe.mpr hij) x)
    (by
      rw [Submodule.eq_bot_iff]
      intro v hv
      have hzero : ∀ n : ℕ, ⟪gsVec e n x, v⟫_ℂ = 0 := fun n ↦ by
        by_cases hn : x ∈ gsSupport e n
        · exact hv (gsVec e n x) (Submodule.subset_span ⟨⟨n, hn⟩, rfl⟩)
        · simp [gsVec_eq_zero_of_not_mem hn]
      have hsum := hasSum_norm_sq_inner_gsVec he x v
      simp_rw [hzero, norm_zero, zero_pow two_ne_zero] at hsum
      have hsq : ‖v‖ ^ 2 = 0 := hsum.unique hasSum_zero
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))

@[simp]
lemma gsHilbertBasis_apply {e : ℕ → ∀ x : X, H x} (he : IsFundamentalMeasurableSeq e)
    (x : X) (i : {i : ℕ // x ∈ gsSupport e i}) :
    gsHilbertBasis he x i = gsVec e i.1 x := by
  simp [gsHilbertBasis]

/-- Extended nonnegative double-sum identity for matrix entries in the Gram–Schmidt basis. -/
private lemma tsum_enorm_sq_hsEntry {e : ℕ → ∀ x : X, H x}
    (he : IsFundamentalMeasurableSeq e) (x : X) (T : H x →L[ℂ] H x) :
    (∑' p : ℕ, ‖⟪gsVec e (Nat.unpair p).1 x, T (gsVec e (Nat.unpair p).2 x)⟫_ℂ‖ₑ ^ 2) =
      ∑' j : {i : ℕ // x ∈ gsSupport e i}, ‖T (gsHilbertBasis he x j)‖ₑ ^ 2 := by
  let b := gsHilbertBasis he x
  calc (∑' p : ℕ, ‖⟪gsVec e (Nat.unpair p).1 x, T (gsVec e (Nat.unpair p).2 x)⟫_ℂ‖ₑ ^ 2)
      = ∑' q : ℕ × ℕ, ‖⟪gsVec e q.1 x, T (gsVec e q.2 x)⟫_ℂ‖ₑ ^ 2 :=
        Nat.pairEquiv.symm.tsum_eq (fun q : ℕ × ℕ ↦
          ‖⟪gsVec e q.1 x, T (gsVec e q.2 x)⟫_ℂ‖ₑ ^ 2)
    _ = ∑' i : ℕ, ∑' j : ℕ, ‖⟪gsVec e i x, T (gsVec e j x)⟫_ℂ‖ₑ ^ 2 :=
        tsum_prod'
    _ = ∑' j : ℕ, ∑' i : ℕ, ‖⟪gsVec e i x, T (gsVec e j x)⟫_ℂ‖ₑ ^ 2 :=
        tsum_comm
    _ = ∑' j : ℕ, ‖T (gsVec e j x)‖ₑ ^ 2 := by
        refine tsum_congr fun j ↦ ?_
        have h := hasSum_norm_sq_inner_gsVec he x (T (gsVec e j x))
        have hsum_en := ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) h.summable
        rw [h.tsum_eq, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm] at hsum_en
        have hterm : (fun i : ℕ ↦ ENNReal.ofReal (‖⟪gsVec e i x, T (gsVec e j x)⟫_ℂ‖ ^ 2)) =
            fun i : ℕ ↦ ‖⟪gsVec e i x, T (gsVec e j x)⟫_ℂ‖ₑ ^ 2 := by
          funext i; rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
        rw [hterm] at hsum_en
        exact hsum_en.symm
    _ = ∑' j : {i : ℕ // x ∈ gsSupport e i}, ‖T (b j)‖ₑ ^ 2 := by
        have hsub : Function.support (fun j : ℕ ↦ ‖T (gsVec e j x)‖ₑ ^ 2) ⊆
            {j : ℕ | x ∈ gsSupport e j} := by
          intro j hj
          by_contra hnot
          exact hj (by simp [gsVec_eq_zero_of_not_mem hnot])
        have hst : (∑' j : {i : ℕ // x ∈ gsSupport e i}, ‖T (gsVec e j.1 x)‖ₑ ^ 2) =
            ∑' j : ℕ, ‖T (gsVec e j x)‖ₑ ^ 2 :=
          tsum_subtype_eq_of_support_subset hsub
        rw [← hst]
        refine tsum_congr fun j ↦ by simp [b, gsHilbertBasis_apply]

/-- `T : H x →L[ℂ] H x` is Hilbert–Schmidt iff the extended nonnegative sum of squared matrix
entries in the Gram–Schmidt basis is finite. -/
theorem isHilbertSchmidt_iff_tsum_enorm_ne_top {e : ℕ → ∀ x : X, H x}
    (he : IsFundamentalMeasurableSeq e) (x : X) (T : H x →L[ℂ] H x) :
    T.IsHilbertSchmidt ↔
      (∑' p : ℕ, ‖⟪gsVec e (Nat.unpair p).1 x, T (gsVec e (Nat.unpair p).2 x)⟫_ℂ‖ₑ ^ 2) ≠ ∞ := by
  let b := gsHilbertBasis he x
  rw [T.isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top b,
    ContinuousLinearMap.hilbertSchmidtEnergy_def, tsum_enorm_sq_hsEntry he x T]

/-- Double-sum Parseval identity for a Hilbert–Schmidt operator `T` on `H x`: the squared matrix
entries `p ↦ ‖⟪gsVec e (unpair p).1 x, T (gsVec e (unpair p).2 x)⟫_ℂ‖²` sum to
`T.hilbertSchmidtNorm ^ 2`. -/
theorem hasSum_norm_sq_hsEntry {e : ℕ → ∀ x : X, H x} (he : IsFundamentalMeasurableSeq e)
    (x : X) {T : H x →L[ℂ] H x} (hT : T.IsHilbertSchmidt) :
    HasSum (fun p : ℕ ↦ ‖⟪gsVec e (Nat.unpair p).1 x, T (gsVec e (Nat.unpair p).2 x)⟫_ℂ‖ ^ 2)
      (T.hilbertSchmidtNorm ^ 2) := by
  let b := gsHilbertBasis he x
  have hsum_b := (hT.summable_norm_sq_apply b).hasSum
  rw [hT.tsum_norm_sq_apply b] at hsum_b
  have henb := ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hsum_b.summable
  rw [hsum_b.tsum_eq] at henb
  have hterm_b : (fun j : {i : ℕ // x ∈ gsSupport e i} ↦
      ENNReal.ofReal (‖T (b j)‖ ^ 2)) =
      fun j ↦ ‖T (b j)‖ₑ ^ 2 := by
    funext j; rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rw [hterm_b] at henb
  have htot : (∑' p : ℕ,
      ENNReal.ofReal (‖⟪gsVec e (Nat.unpair p).1 x, T (gsVec e (Nat.unpair p).2 x)⟫_ℂ‖ ^ 2)) =
      ENNReal.ofReal (T.hilbertSchmidtNorm ^ 2) := by
    have hterm_p : (fun p : ℕ ↦
        ENNReal.ofReal (‖⟪gsVec e (Nat.unpair p).1 x, T (gsVec e (Nat.unpair p).2 x)⟫_ℂ‖ ^ 2)) =
        fun p ↦ ‖⟪gsVec e (Nat.unpair p).1 x, T (gsVec e (Nat.unpair p).2 x)⟫_ℂ‖ₑ ^ 2 := by
      funext p; rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    rw [hterm_p, tsum_enorm_sq_hsEntry he x T, ← henb]
  have hne : (∑' p : ℕ,
      ENNReal.ofReal (‖⟪gsVec e (Nat.unpair p).1 x, T (gsVec e (Nat.unpair p).2 x)⟫_ℂ‖ ^ 2)) ≠
      ∞ := by
    rw [htot]; exact ENNReal.ofReal_ne_top
  have hhas := ENNReal.hasSum_toReal hne
  have hto_fn : (fun p : ℕ ↦ (ENNReal.ofReal
      (‖⟪gsVec e (Nat.unpair p).1 x, T (gsVec e (Nat.unpair p).2 x)⟫_ℂ‖ ^ 2)).toReal) =
      fun p : ℕ ↦ ‖⟪gsVec e (Nat.unpair p).1 x, T (gsVec e (Nat.unpair p).2 x)⟫_ℂ‖ ^ 2 := by
    funext p; exact ENNReal.toReal_ofReal (sq_nonneg _)
  rw [← ENNReal.tsum_toReal_eq (fun _ ↦ ENNReal.ofReal_ne_top), htot,
    ENNReal.toReal_ofReal (sq_nonneg _)] at hhas
  simpa only [hto_fn] using hhas

/-- Coordinate matrix `hsMatrixOfOp he x T hT ∈ FiberSpace (gsSupportPair e) x` of a
Hilbert–Schmidt operator `T` on `H x`. -/
noncomputable def hsMatrixOfOp {e : ℕ → ∀ x : X, H x} (he : IsFundamentalMeasurableSeq e)
    (x : X) (T : H x →L[ℂ] H x) (hT : T.IsHilbertSchmidt) :
    FiberSpace.{w, v} (gsSupportPair e) x :=
  FiberSpace.ofLp.{w, v}
    ⟨fun p : ℕ ↦ ⟪gsVec e (Nat.unpair p).1 x, T (gsVec e (Nat.unpair p).2 x)⟫_ℂ, by
      change Memℓp (fun p : ℕ ↦ ⟪gsVec e (Nat.unpair p).1 x, T (gsVec e (Nat.unpair p).2 x)⟫_ℂ) 2
      rw [memℓp_gen_iff (by norm_num)]
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
        (hasSum_norm_sq_hsEntry he x hT).summable⟩
    (fun p hp ↦ by
      change ⟪gsVec e (Nat.unpair p).1 x, T (gsVec e (Nat.unpair p).2 x)⟫_ℂ = 0
      rw [gsSupportPair, Set.mem_inter_iff, not_and_or] at hp
      rcases hp with h1 | h2
      · simp [gsVec_eq_zero_of_not_mem h1]
      · simp [gsVec_eq_zero_of_not_mem h2])

@[simp]
lemma hsMatrixOfOp_val {e : ℕ → ∀ x : X, H x} (he : IsFundamentalMeasurableSeq e)
    (x : X) (T : H x →L[ℂ] H x) (hT : T.IsHilbertSchmidt) (p : ℕ) :
    (hsMatrixOfOp he x T hT).val p =
      ⟪gsVec e (Nat.unpair p).1 x, T (gsVec e (Nat.unpair p).2 x)⟫_ℂ := by
  unfold hsMatrixOfOp
  rfl

lemma hsMatrixOfOp_val_pair {e : ℕ → ∀ x : X, H x} (he : IsFundamentalMeasurableSeq e)
    (x : X) (T : H x →L[ℂ] H x) (hT : T.IsHilbertSchmidt) (i j : ℕ) :
    (hsMatrixOfOp he x T hT).val (Nat.pair i j) =
      ⟪gsVec e i x, T (gsVec e j x)⟫_ℂ := by
  simp [hsMatrixOfOp_val]

lemma hsMatrixOfOp_congr {e : ℕ → ∀ x : X, H x} (he : IsFundamentalMeasurableSeq e)
    (x : X) {S T : H x →L[ℂ] H x} (hST : S = T)
    (hS : S.IsHilbertSchmidt) (hT : T.IsHilbertSchmidt) :
    hsMatrixOfOp he x S hS = hsMatrixOfOp he x T hT := by
  subst hST; rfl

/-- Totalized coordinate matrix (equal to `0` when `T` is not Hilbert–Schmidt). -/
noncomputable def hsMatrixOfOpTotal {e : ℕ → ∀ x : X, H x} (he : IsFundamentalMeasurableSeq e)
    (x : X) (T : H x →L[ℂ] H x) : FiberSpace.{w, v} (gsSupportPair e) x := by
  classical
  exact if hT : T.IsHilbertSchmidt then hsMatrixOfOp he x T hT else 0

lemma hsMatrixOfOpTotal_of_isHilbertSchmidt {e : ℕ → ∀ x : X, H x}
    (he : IsFundamentalMeasurableSeq e) (x : X) {T : H x →L[ℂ] H x} (hT : T.IsHilbertSchmidt) :
    hsMatrixOfOpTotal he x T = hsMatrixOfOp he x T hT := by
  unfold hsMatrixOfOpTotal
  simp only [hT, ↓reduceDIte]

lemma hsMatrixOfOpTotal_of_not_isHilbertSchmidt {e : ℕ → ∀ x : X, H x}
    (he : IsFundamentalMeasurableSeq e) (x : X) {T : H x →L[ℂ] H x} (hT : ¬ T.IsHilbertSchmidt) :
    hsMatrixOfOpTotal he x T = 0 := by
  unfold hsMatrixOfOpTotal
  simp only [hT, ↓reduceDIte]

lemma norm_hsMatrixOfOp {e : ℕ → ∀ x : X, H x} (he : IsFundamentalMeasurableSeq e)
    (x : X) (T : H x →L[ℂ] H x) (hT : T.IsHilbertSchmidt) :
    ‖hsMatrixOfOp he x T hT‖ = T.hilbertSchmidtNorm := by
  have hsq : ‖hsMatrixOfOp he x T hT‖ ^ 2 = T.hilbertSchmidtNorm ^ 2 := by
    have h1 := hasSum_norm_sq_fiberSpace (hsMatrixOfOp he x T hT)
    have h2 := hasSum_norm_sq_hsEntry he x hT
    exact h1.unique h2
  have hnn1 : 0 ≤ ‖hsMatrixOfOp he x T hT‖ := norm_nonneg _
  have hnn2 : 0 ≤ T.hilbertSchmidtNorm := ContinuousLinearMap.hilbertSchmidtNorm_nonneg T
  nlinarith [sq_nonneg (‖hsMatrixOfOp he x T hT‖ - T.hilbertSchmidtNorm)]

lemma hsMatrixOfOp_zero {e : ℕ → ∀ x : X, H x} (he : IsFundamentalMeasurableSeq e) (x : X) :
    hsMatrixOfOp he x 0 ContinuousLinearMap.isHilbertSchmidt_zero = 0 := by
  refine FiberSpace.ext (lp.ext (funext fun p ↦ ?_))
  simp [hsMatrixOfOp_val]

lemma hsMatrixOfOp_add {e : ℕ → ∀ x : X, H x} (he : IsFundamentalMeasurableSeq e) (x : X)
    {S T : H x →L[ℂ] H x} (hS : S.IsHilbertSchmidt) (hT : T.IsHilbertSchmidt) :
    hsMatrixOfOp he x (S + T) (hS.add hT) =
      hsMatrixOfOp he x S hS + hsMatrixOfOp he x T hT := by
  refine FiberSpace.ext (lp.ext (funext fun p ↦ ?_))
  simp [hsMatrixOfOp_val, inner_add_right]

lemma hsMatrixOfOp_smul {e : ℕ → ∀ x : X, H x} (he : IsFundamentalMeasurableSeq e) (x : X)
    (c : ℂ) {T : H x →L[ℂ] H x} (hT : T.IsHilbertSchmidt) :
    hsMatrixOfOp he x (c • T) (hT.smul c) = c • hsMatrixOfOp he x T hT := by
  refine FiberSpace.ext (lp.ext (funext fun p ↦ ?_))
  simp [hsMatrixOfOp_val, inner_smul_right]

lemma inner_hsMatrixOfOp {e : ℕ → ∀ x : X, H x} (he : IsFundamentalMeasurableSeq e) (x : X)
    {S T : H x →L[ℂ] H x} (hS : S.IsHilbertSchmidt) (hT : T.IsHilbertSchmidt) :
    ⟪hsMatrixOfOp he x S hS, hsMatrixOfOp he x T hT⟫_ℂ = S.hilbertSchmidtInner T := by
  have hpol_l := inner_eq_sum_norm_sq_div_four (𝕜 := ℂ)
    (hsMatrixOfOp he x S hS) (hsMatrixOfOp he x T hT)
  simp only [RCLike.I_to_complex, Complex.coe_algebraMap] at hpol_l
  have hpol_r := ContinuousLinearMap.four_mul_hilbertSchmidtInner hS hT
  have h1 : ‖hsMatrixOfOp he x S hS + hsMatrixOfOp he x T hT‖ = (T + S).hilbertSchmidtNorm := by
    rw [add_comm, ← hsMatrixOfOp_add he x hT hS, norm_hsMatrixOfOp]
  have h2 : ‖hsMatrixOfOp he x S hS - hsMatrixOfOp he x T hT‖ = (T - S).hilbertSchmidtNorm := by
    rw [norm_sub_rev]
    have hsub : hsMatrixOfOp he x T hT - hsMatrixOfOp he x S hS =
        hsMatrixOfOp he x (T - S) (hT.sub hS) := by
      rw [sub_eq_add_neg, ← neg_one_smul ℂ (hsMatrixOfOp he x S hS),
        ← hsMatrixOfOp_smul he x (-1) hS, ← hsMatrixOfOp_add he x hT (hS.smul (-1))]
      exact hsMatrixOfOp_congr he x (by ext v; simp [sub_eq_add_neg]) _ _
    rw [hsub, norm_hsMatrixOfOp]
  have h3 : ‖hsMatrixOfOp he x S hS - Complex.I • hsMatrixOfOp he x T hT‖ =
      (T + Complex.I • S).hilbertSchmidtNorm := by
    have hrot : hsMatrixOfOp he x S hS - Complex.I • hsMatrixOfOp he x T hT =
        (-Complex.I) • (hsMatrixOfOp he x T hT + Complex.I • hsMatrixOfOp he x S hS) := by
      rw [smul_add, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul, neg_smul, add_comm,
        ← sub_eq_add_neg]
    rw [hrot, norm_smul, norm_neg, Complex.norm_I, one_mul,
      ← hsMatrixOfOp_smul he x Complex.I hS, ← hsMatrixOfOp_add he x hT (hS.smul Complex.I),
      norm_hsMatrixOfOp]
  have h4 : ‖hsMatrixOfOp he x S hS + Complex.I • hsMatrixOfOp he x T hT‖ =
      (T - Complex.I • S).hilbertSchmidtNorm := by
    have hrot : hsMatrixOfOp he x S hS + Complex.I • hsMatrixOfOp he x T hT =
        Complex.I • (hsMatrixOfOp he x T hT - Complex.I • hsMatrixOfOp he x S hS) := by
      rw [smul_sub, smul_smul, Complex.I_mul_I, neg_one_smul, sub_neg_eq_add, add_comm]
    rw [hrot, norm_smul, Complex.norm_I, one_mul]
    have hsub : hsMatrixOfOp he x T hT - Complex.I • hsMatrixOfOp he x S hS =
        hsMatrixOfOp he x (T - Complex.I • S) (hT.sub (hS.smul Complex.I)) := by
      rw [sub_eq_add_neg, ← neg_smul, ← hsMatrixOfOp_smul he x (-Complex.I) hS,
        ← hsMatrixOfOp_add he x hT (hS.smul (-Complex.I))]
      exact hsMatrixOfOp_congr he x (by ext v; simp [sub_eq_add_neg]) _ _
    rw [hsub, norm_hsMatrixOfOp]
  have h4eq : (4 : ℂ) * ⟪hsMatrixOfOp he x S hS, hsMatrixOfOp he x T hT⟫_ℂ =
      (4 : ℂ) * S.hilbertSchmidtInner T := by
    rw [hpol_l, hpol_r, h1, h2, h3, h4]
    ring
  exact mul_left_cancel₀ (by norm_num : (4 : ℂ) ≠ 0) h4eq

end HSComplete

end HSMatrixSpace

section HSCoord

variable {X : Type w} {E : ℕ → Set X}

/-- Row-wise `ℓ²` summability for a coordinate matrix `M : FiberSpace (E2) x`. -/
private lemma summable_row_norm_sq {x : X}
    (M : FiberSpace.{w, v} (fun p ↦ E (Nat.unpair p).1 ∩ E (Nat.unpair p).2) x) (i : ℕ) :
    Summable fun j : ℕ ↦ ‖M.val (Nat.pair i j)‖ ^ 2 := by
  have hall : Summable fun p : ℕ ↦ ‖M.val p‖ ^ 2 := (hasSum_norm_sq_fiberSpace M).summable
  exact hall.comp_injective (fun j₁ j₂ h ↦ by
    have := congrArg (fun p ↦ (Nat.unpair p).2) h; simpa using this)

/-- Row-wise double sum of squared entries equals `‖M‖ ^ 2`. -/
private lemma hasSum_row_tsum_norm_sq {x : X}
    (M : FiberSpace.{w, v} (fun p ↦ E (Nat.unpair p).1 ∩ E (Nat.unpair p).2) x) :
    HasSum (fun i : ℕ ↦ ∑' j : ℕ, ‖M.val (Nat.pair i j)‖ ^ 2) (‖M‖ ^ 2) := by
  have hM : HasSum (fun q : ℕ × ℕ ↦ ‖M.val (Nat.pair q.1 q.2)‖ ^ 2) (‖M‖ ^ 2) := by
    have h0 : HasSum (fun p : ℕ ↦ ‖M.val p‖ ^ 2) (‖M‖ ^ 2) := hasSum_norm_sq_fiberSpace M
    exact (Equiv.hasSum_iff Nat.pairEquiv).mpr h0
  exact hM.prod_fiberwise fun i ↦ (summable_row_norm_sq M i).hasSum

/-- Row-wise Cauchy–Schwarz estimate for coordinate matrix-vector multiplication. -/
private lemma row_cs_coord {x : X}
    (M : FiberSpace.{w, v} (fun p ↦ E (Nat.unpair p).1 ∩ E (Nat.unpair p).2) x)
    (ξ : FiberSpace.{w, v} E x) (i : ℕ) :
    Summable (fun j : ℕ ↦ ‖M.val (Nat.pair i j) * ξ.val j‖) ∧
    ‖∑' j : ℕ, M.val (Nat.pair i j) * ξ.val j‖ ^ 2 ≤
      (∑' j : ℕ, ‖M.val (Nat.pair i j)‖ ^ 2) * ‖ξ‖ ^ 2 := by
  have hM_sq : Summable fun j : ℕ ↦ ‖M.val (Nat.pair i j)‖ ^ 2 := summable_row_norm_sq M i
  have hξ_sq : Summable fun j : ℕ ↦ ‖ξ.val j‖ ^ 2 := (hasSum_norm_sq_fiberSpace ξ).summable
  have hsum_prod : Summable fun j : ℕ ↦ ‖M.val (Nat.pair i j)‖ * ‖ξ.val j‖ :=
    Summable.of_nonneg_of_le (fun j ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (fun j ↦ by nlinarith [sq_nonneg (‖M.val (Nat.pair i j)‖ - ‖ξ.val j‖)])
      ((hM_sq.add hξ_sq).div_const 2)
  have hsum_norm : Summable fun j : ℕ ↦ ‖M.val (Nat.pair i j) * ξ.val j‖ := by
    simpa only [norm_mul] using hsum_prod
  refine ⟨hsum_norm, ?_⟩
  have hfin (N : ℕ) :
      (∑ j ∈ Finset.range N, ‖M.val (Nat.pair i j)‖ * ‖ξ.val j‖) ^ 2 ≤
        (∑' j : ℕ, ‖M.val (Nat.pair i j)‖ ^ 2) * ‖ξ‖ ^ 2 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range N)
      (fun j ↦ ‖M.val (Nat.pair i j)‖) (fun j ↦ ‖ξ.val j‖)
    have h1 : ∑ j ∈ Finset.range N, ‖M.val (Nat.pair i j)‖ ^ 2 ≤
        ∑' j : ℕ, ‖M.val (Nat.pair i j)‖ ^ 2 :=
      hM_sq.sum_le_tsum (Finset.range N) (fun _ _ ↦ sq_nonneg _)
    have h2 : ∑ j ∈ Finset.range N, ‖ξ.val j‖ ^ 2 ≤ ‖ξ‖ ^ 2 := by
      rw [← (hasSum_norm_sq_fiberSpace ξ).tsum_eq]
      exact hξ_sq.sum_le_tsum (Finset.range N) (fun _ _ ↦ sq_nonneg _)
    exact hcs.trans (mul_le_mul h1 h2 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (tsum_nonneg fun _ ↦ sq_nonneg _))
  have htend : Tendsto (fun N : ℕ ↦
      (∑ j ∈ Finset.range N, ‖M.val (Nat.pair i j)‖ * ‖ξ.val j‖) ^ 2)
      atTop (𝓝 ((∑' j : ℕ, ‖M.val (Nat.pair i j)‖ * ‖ξ.val j‖) ^ 2)) :=
    (hsum_prod.hasSum.tendsto_sum_nat).pow 2
  have htsum_sq : (∑' j : ℕ, ‖M.val (Nat.pair i j)‖ * ‖ξ.val j‖) ^ 2 ≤
      (∑' j : ℕ, ‖M.val (Nat.pair i j)‖ ^ 2) * ‖ξ‖ ^ 2 :=
    le_of_tendsto htend (.of_forall hfin)
  have htri : ‖∑' j : ℕ, M.val (Nat.pair i j) * ξ.val j‖ ≤
      ∑' j : ℕ, ‖M.val (Nat.pair i j)‖ * ‖ξ.val j‖ := by
    simpa only [norm_mul] using norm_tsum_le_tsum_norm hsum_norm
  exact (sq_le_sq₀ (norm_nonneg _) (tsum_nonneg fun _ ↦ mul_nonneg (norm_nonneg _)
    (norm_nonneg _))).mpr htri |>.trans htsum_sq

private lemma memℓp_coordApply {x : X}
    (M : FiberSpace.{w, v} (fun p ↦ E (Nat.unpair p).1 ∩ E (Nat.unpair p).2) x)
    (ξ : FiberSpace.{w, v} E x) :
    Memℓp (fun i : ℕ ↦ ∑' j : ℕ, M.val (Nat.pair i j) * ξ.val j) 2 := by
  rw [memℓp_gen_iff (by norm_num)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  exact Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun i ↦ (row_cs_coord M ξ i).2)
    ((hasSum_row_tsum_norm_sq M).summable.mul_right (‖ξ‖ ^ 2))

private noncomputable def coordApply {x : X}
    (M : FiberSpace.{w, v} (fun p ↦ E (Nat.unpair p).1 ∩ E (Nat.unpair p).2) x)
    (ξ : FiberSpace.{w, v} E x) : FiberSpace.{w, v} E x :=
  FiberSpace.ofLp.{w, v}
    ⟨fun i ↦ ∑' j : ℕ, M.val (Nat.pair i j) * ξ.val j, memℓp_coordApply M ξ⟩
    (fun i hi ↦ by
      change (∑' j : ℕ, M.val (Nat.pair i j) * ξ.val j) = 0
      have hzero : (fun j : ℕ ↦ M.val (Nat.pair i j) * ξ.val j) = fun _ ↦ 0 := by
        funext j
        have hnot : x ∉ (E (Nat.unpair (Nat.pair i j)).1 ∩ E (Nat.unpair (Nat.pair i j)).2) := by
          simp [hi]
        simp [M.val_eq_zero_of_not_mem hnot]
      rw [hzero, tsum_zero])

private lemma norm_coordApply_le {x : X}
    (M : FiberSpace.{w, v} (fun p ↦ E (Nat.unpair p).1 ∩ E (Nat.unpair p).2) x)
    (ξ : FiberSpace.{w, v} E x) :
    ‖coordApply M ξ‖ ≤ ‖M‖ * ‖ξ‖ := by
  have hsq : ‖coordApply M ξ‖ ^ 2 ≤ (‖M‖ * ‖ξ‖) ^ 2 := by
    rw [mul_pow, ← (hasSum_norm_sq_fiberSpace (coordApply M ξ)).tsum_eq,
      ← (hasSum_row_tsum_norm_sq M).tsum_eq, ← tsum_mul_right]
    exact Summable.tsum_le_tsum (fun i ↦ (row_cs_coord M ξ i).2)
      (hasSum_norm_sq_fiberSpace (coordApply M ξ)).summable
      ((hasSum_row_tsum_norm_sq M).summable.mul_right (‖ξ‖ ^ 2))
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp hsq

/-- Coordinate operator `FiberSpace E x →L[ℂ] FiberSpace E x` associated to a coordinate
Hilbert–Schmidt matrix `M`. -/
noncomputable def opOfHSMatrixCoord (x : X)
    (M : FiberSpace.{w, v} (fun p ↦ E (Nat.unpair p).1 ∩ E (Nat.unpair p).2) x) :
    FiberSpace.{w, v} E x →L[ℂ] FiberSpace.{w, v} E x :=
  LinearMap.mkContinuous
    { toFun := coordApply M
      map_add' := fun ξ η ↦ FiberSpace.ext <| lp.ext <| funext fun i ↦ by
        change (∑' j : ℕ, M.val (Nat.pair i j) * (ξ.val j + η.val j)) =
          (∑' j : ℕ, M.val (Nat.pair i j) * ξ.val j) +
          (∑' j : ℕ, M.val (Nat.pair i j) * η.val j)
        simp_rw [mul_add]
        exact ((row_cs_coord M ξ i).1.of_norm).tsum_add ((row_cs_coord M η i).1.of_norm)
      map_smul' := fun c ξ ↦ FiberSpace.ext <| lp.ext <| funext fun i ↦ by
        change (∑' j : ℕ, M.val (Nat.pair i j) * (c * ξ.val j)) =
          c * ∑' j : ℕ, M.val (Nat.pair i j) * ξ.val j
        have hcomm : (fun j : ℕ ↦ M.val (Nat.pair i j) * (c * ξ.val j)) =
            fun j : ℕ ↦ c * (M.val (Nat.pair i j) * ξ.val j) := by
          funext j; ring
        rw [hcomm, tsum_mul_left] }
    ‖M‖ (norm_coordApply_le M)

@[simp]
lemma opOfHSMatrixCoord_val (x : X)
    (M : FiberSpace.{w, v} (fun p ↦ E (Nat.unpair p).1 ∩ E (Nat.unpair p).2) x)
    (ξ : FiberSpace.{w, v} E x) (i : ℕ) :
    (opOfHSMatrixCoord x M ξ).val i = ∑' j : ℕ, M.val (Nat.pair i j) * ξ.val j := by
  unfold opOfHSMatrixCoord coordApply
  rfl

lemma norm_opOfHSMatrixCoord_le (x : X)
    (M : FiberSpace.{w, v} (fun p ↦ E (Nat.unpair p).1 ∩ E (Nat.unpair p).2) x) :
    ‖opOfHSMatrixCoord x M‖ ≤ ‖M‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg M) (norm_coordApply_le M)

end HSCoord

section HSCompleteOps

variable {X : Type w} [MeasurableSpace X]
  {H : X → Type v} [∀ x, NormedAddCommGroup (H x)] [∀ x, InnerProductSpace ℂ (H x)]
  [∀ x, CompleteSpace (H x)]

/-- Bounded operator on `H x` associated to a coordinate Hilbert–Schmidt matrix
`M : FiberSpace (gsSupportPair e) x`. -/
noncomputable def opOfHSMatrix {e : ℕ → ∀ x : X, H x} (he : IsFundamentalMeasurableSeq e)
    (x : X) (M : FiberSpace.{w, v} (gsSupportPair e) x) : H x →L[ℂ] H x :=
  (fiberEquiv he x).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((opOfHSMatrixCoord x M).comp
      (fiberEquiv he x).toContinuousLinearEquiv.toContinuousLinearMap)

lemma opOfHSMatrix_inner_gsVec {e : ℕ → ∀ x : X, H x} (he : IsFundamentalMeasurableSeq e)
    (x : X) (M : FiberSpace.{w, v} (gsSupportPair e) x) (i j : ℕ) :
    ⟪gsVec e i x, opOfHSMatrix he x M (gsVec e j x)⟫_ℂ = M.val (Nat.pair i j) := by
  have h1 : ⟪gsVec e i x, opOfHSMatrix he x M (gsVec e j x)⟫_ℂ =
      (opOfHSMatrixCoord (E := gsSupport e) x M (fiberBasis.{w, v} (gsSupport e) j x)).val i := by
    rw [← fiberEquiv_val he x]
    change (fiberEquiv he x ((fiberEquiv he x).symm
      (opOfHSMatrixCoord (E := gsSupport e) x M (fiberEquiv he x (gsVec e j x))))).val i = _
    rw [LinearIsometryEquiv.apply_symm_apply, fiberEquiv_gsVec]
  have h2 : (opOfHSMatrixCoord (E := gsSupport e) x M
      (fiberBasis.{w, v} (gsSupport e) j x)).val i =
      ∑' k : ℕ, M.val (Nat.pair i k) * (fiberBasis.{w, v} (gsSupport e) j x).val k :=
    opOfHSMatrixCoord_val (E := gsSupport e) x M (fiberBasis.{w, v} (gsSupport e) j x) i
  rw [h1, h2]
  have hterm : (fun k : ℕ ↦ M.val (Nat.pair i k) * (fiberBasis.{w, v} (gsSupport e) j x).val k) =
      fun k : ℕ ↦ if k = j then M.val (Nat.pair i j) else 0 := by
    funext k
    rw [fiberBasis_val_apply]
    by_cases hkj : k = j
    · subst hkj
      by_cases hx : x ∈ gsSupport e k
      · simp [hx]
      · have hnot : x ∉ gsSupportPair e (Nat.pair i k) := by simp [gsSupportPair, hx]
        simp [hx, M.val_eq_zero_of_not_mem hnot]
    · simp [hkj]
  rw [hterm, tsum_ite_eq]

lemma isHilbertSchmidt_opOfHSMatrix {e : ℕ → ∀ x : X, H x} (he : IsFundamentalMeasurableSeq e)
    (x : X) (M : FiberSpace.{w, v} (gsSupportPair e) x) :
    (opOfHSMatrix he x M).IsHilbertSchmidt := by
  rw [isHilbertSchmidt_iff_tsum_enorm_ne_top he x]
  have heq : (fun p : ℕ ↦ ‖⟪gsVec e (Nat.unpair p).1 x,
      opOfHSMatrix he x M (gsVec e (Nat.unpair p).2 x)⟫_ℂ‖ₑ ^ 2) =
      fun p : ℕ ↦ ‖M.val p‖ₑ ^ 2 := by
    funext p
    rw [opOfHSMatrix_inner_gsVec he x M, Nat.pair_unpair]
  rw [heq]
  have hsum := hasSum_norm_sq_fiberSpace M
  have hts := ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hsum.summable
  rw [hsum.tsum_eq] at hts
  have hfun : (fun p : ℕ ↦ ‖M.val p‖ₑ ^ 2) = fun p : ℕ ↦ ENNReal.ofReal (‖M.val p‖ ^ 2) := by
    funext p; rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rw [hfun, ← hts]
  exact ENNReal.ofReal_ne_top

@[simp]
lemma hsMatrixOfOp_opOfHSMatrix {e : ℕ → ∀ x : X, H x} (he : IsFundamentalMeasurableSeq e)
    (x : X) (M : FiberSpace.{w, v} (gsSupportPair e) x) :
    hsMatrixOfOp he x (opOfHSMatrix he x M) (isHilbertSchmidt_opOfHSMatrix he x M) = M := by
  refine FiberSpace.ext (lp.ext (funext fun p ↦ ?_))
  rw [hsMatrixOfOp_val, opOfHSMatrix_inner_gsVec, Nat.pair_unpair]

@[simp]
lemma opOfHSMatrix_hsMatrixOfOp {e : ℕ → ∀ x : X, H x} (he : IsFundamentalMeasurableSeq e)
    (x : X) {T : H x →L[ℂ] H x} (hT : T.IsHilbertSchmidt) :
    opOfHSMatrix he x (hsMatrixOfOp he x T hT) = T := by
  have heq_gs (i j : ℕ) :
      ⟪gsVec e i x, opOfHSMatrix he x (hsMatrixOfOp he x T hT) (gsVec e j x)⟫_ℂ =
        ⟪gsVec e i x, T (gsVec e j x)⟫_ℂ := by
    rw [opOfHSMatrix_inner_gsVec, hsMatrixOfOp_val_pair]
  have heq_on_gs (j : ℕ) :
      opOfHSMatrix he x (hsMatrixOfOp he x T hT) (gsVec e j x) = T (gsVec e j x) := by
    apply (fiberEquiv he x).injective
    refine FiberSpace.ext (lp.ext (funext fun i ↦ ?_))
    rw [fiberEquiv_val, fiberEquiv_val, heq_gs]
  ext v
  have hsum_c := (hasSum_fiberBasis (fiberEquiv he x v)).tendsto_sum_nat
  have hsum_v : Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.range N,
      (fiberEquiv he x v).val j • gsVec e j x) atTop (𝓝 v) := by
    have h0 := ((fiberEquiv he x).symm.continuous.tendsto (fiberEquiv he x v)).comp hsum_c
    rw [LinearIsometryEquiv.symm_apply_apply] at h0
    have hfun : (fun N : ℕ ↦ (fiberEquiv he x).symm (∑ j ∈ Finset.range N,
        (fiberEquiv he x v).val j • fiberBasis.{w, v} (gsSupport e) j x)) =
        fun N : ℕ ↦ ∑ j ∈ Finset.range N, (fiberEquiv he x v).val j • gsVec e j x := by
      funext N
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, fiberEquiv_symm_fiberBasis]
    simpa only [Function.comp_def, hfun] using h0
  have h1 := ((opOfHSMatrix he x (hsMatrixOfOp he x T hT)).continuous.tendsto v).comp hsum_v
  have h2 := (T.continuous.tendsto v).comp hsum_v
  have hfun : (fun N : ℕ ↦ opOfHSMatrix he x (hsMatrixOfOp he x T hT)
      (∑ j ∈ Finset.range N, (fiberEquiv he x v).val j • gsVec e j x)) =
      fun N ↦ T (∑ j ∈ Finset.range N, (fiberEquiv he x v).val j • gsVec e j x) := by
    funext N
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, map_smul, heq_on_gs]
  exact tendsto_nhds_unique (by simpa only [Function.comp_def, hfun] using h1) h2

lemma hilbertSchmidtNorm_opOfHSMatrix {e : ℕ → ∀ x : X, H x} (he : IsFundamentalMeasurableSeq e)
    (x : X) (M : FiberSpace.{w, v} (gsSupportPair e) x) :
    (opOfHSMatrix he x M).hilbertSchmidtNorm = ‖M‖ := by
  rw [← norm_hsMatrixOfOp he x (opOfHSMatrix he x M) (isHilbertSchmidt_opOfHSMatrix he x M),
    hsMatrixOfOp_opOfHSMatrix]

lemma norm_opOfHSMatrix_le {e : ℕ → ∀ x : X, H x} (he : IsFundamentalMeasurableSeq e)
    (x : X) (M : FiberSpace.{w, v} (gsSupportPair e) x) :
    ‖opOfHSMatrix he x M‖ ≤ ‖M‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg M) fun v ↦ ?_
  change ‖(fiberEquiv he x).symm (opOfHSMatrixCoord x M (fiberEquiv he x v))‖ ≤ ‖M‖ * ‖v‖
  rw [LinearIsometryEquiv.norm_map]
  calc ‖opOfHSMatrixCoord x M (fiberEquiv he x v)‖
      ≤ ‖opOfHSMatrixCoord x M‖ * ‖fiberEquiv he x v‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ ‖M‖ * ‖v‖ := by
        rw [LinearIsometryEquiv.norm_map]
        exact mul_le_mul_of_nonneg_right (norm_opOfHSMatrixCoord_le x M) (norm_nonneg v)

lemma opOfHSMatrix_zero {e : ℕ → ∀ x : X, H x} (he : IsFundamentalMeasurableSeq e) (x : X) :
    opOfHSMatrix he x 0 = 0 := by
  rw [← hsMatrixOfOp_zero he x, opOfHSMatrix_hsMatrixOfOp]

lemma opOfHSMatrix_add {e : ℕ → ∀ x : X, H x} (he : IsFundamentalMeasurableSeq e) (x : X)
    (M N : FiberSpace.{w, v} (gsSupportPair e) x) :
    opOfHSMatrix he x (M + N) = opOfHSMatrix he x M + opOfHSMatrix he x N := by
  have h1 := isHilbertSchmidt_opOfHSMatrix he x M
  have h2 := isHilbertSchmidt_opOfHSMatrix he x N
  have hM : M = hsMatrixOfOp he x (opOfHSMatrix he x M) h1 :=
    (hsMatrixOfOp_opOfHSMatrix he x M).symm
  have hN : N = hsMatrixOfOp he x (opOfHSMatrix he x N) h2 :=
    (hsMatrixOfOp_opOfHSMatrix he x N).symm
  conv_lhs => rw [hM, hN, ← hsMatrixOfOp_add he x h1 h2]
  exact opOfHSMatrix_hsMatrixOfOp he x (h1.add h2)

lemma opOfHSMatrix_smul {e : ℕ → ∀ x : X, H x} (he : IsFundamentalMeasurableSeq e) (x : X)
    (c : ℂ) (M : FiberSpace.{w, v} (gsSupportPair e) x) :
    opOfHSMatrix he x (c • M) = c • opOfHSMatrix he x M := by
  have h1 := isHilbertSchmidt_opOfHSMatrix he x M
  have hM : M = hsMatrixOfOp he x (opOfHSMatrix he x M) h1 :=
    (hsMatrixOfOp_opOfHSMatrix he x M).symm
  conv_lhs => rw [hM, ← hsMatrixOfOp_smul he x c h1]
  exact opOfHSMatrix_hsMatrixOfOp he x (h1.smul c)

lemma inner_opOfHSMatrix {e : ℕ → ∀ x : X, H x} (he : IsFundamentalMeasurableSeq e) (x : X)
    (M N : FiberSpace.{w, v} (gsSupportPair e) x) :
    ⟪M, N⟫_ℂ = (opOfHSMatrix he x M).hilbertSchmidtInner (opOfHSMatrix he x N) := by
  rw [← inner_hsMatrixOfOp he x (isHilbertSchmidt_opOfHSMatrix he x M)
    (isHilbertSchmidt_opOfHSMatrix he x N), hsMatrixOfOp_opOfHSMatrix, hsMatrixOfOp_opOfHSMatrix]

/-- Fiberwise adjoint `M ↦ M*` on coordinate Hilbert–Schmidt matrices:
`(adjointHSFiber x M).val (pair i j) = conj (M.val (pair j i))`. -/
noncomputable def adjointHSFiber {e : ℕ → ∀ x : X, H x} (he : IsFundamentalMeasurableSeq e)
    (x : X) (M : FiberSpace.{w, v} (gsSupportPair e) x) :
    FiberSpace.{w, v} (gsSupportPair e) x :=
  hsMatrixOfOp he x (opOfHSMatrix he x M).adjoint (isHilbertSchmidt_opOfHSMatrix he x M).adjoint

lemma opOfHSMatrix_adjointHSFiber {e : ℕ → ∀ x : X, H x} (he : IsFundamentalMeasurableSeq e)
    (x : X) (M : FiberSpace.{w, v} (gsSupportPair e) x) :
    opOfHSMatrix he x (adjointHSFiber he x M) = (opOfHSMatrix he x M).adjoint :=
  opOfHSMatrix_hsMatrixOfOp he x (isHilbertSchmidt_opOfHSMatrix he x M).adjoint

lemma adjointHSFiber_val_pair {e : ℕ → ∀ x : X, H x} (he : IsFundamentalMeasurableSeq e)
    (x : X) (M : FiberSpace.{w, v} (gsSupportPair e) x) (i j : ℕ) :
    (adjointHSFiber he x M).val (Nat.pair i j) = conj (M.val (Nat.pair j i)) := by
  rw [adjointHSFiber, hsMatrixOfOp_val_pair, ContinuousLinearMap.adjoint_inner_right,
    ← inner_conj_symm, opOfHSMatrix_inner_gsVec]

@[simp]
lemma adjointHSFiber_adjointHSFiber {e : ℕ → ∀ x : X, H x} (he : IsFundamentalMeasurableSeq e)
    (x : X) (M : FiberSpace.{w, v} (gsSupportPair e) x) :
    adjointHSFiber he x (adjointHSFiber he x M) = M := by
  refine FiberSpace.ext (lp.ext (funext fun p ↦ ?_))
  rw [← Nat.pair_unpair p, adjointHSFiber_val_pair, adjointHSFiber_val_pair,
    starRingEnd_self_apply]

lemma norm_adjointHSFiber {e : ℕ → ∀ x : X, H x} (he : IsFundamentalMeasurableSeq e)
    (x : X) (M : FiberSpace.{w, v} (gsSupportPair e) x) :
    ‖adjointHSFiber he x M‖ = ‖M‖ := by
  rw [adjointHSFiber, norm_hsMatrixOfOp, ContinuousLinearMap.hilbertSchmidtNorm_adjoint,
    hilbertSchmidtNorm_opOfHSMatrix]

lemma inner_adjointHSFiber {e : ℕ → ∀ x : X, H x} (he : IsFundamentalMeasurableSeq e)
    (x : X) (M N : FiberSpace.{w, v} (gsSupportPair e) x) :
    ⟪adjointHSFiber he x M, adjointHSFiber he x N⟫_ℂ = conj ⟪M, N⟫_ℂ := by
  have hadd (A B : FiberSpace.{w, v} (gsSupportPair e) x) :
      adjointHSFiber he x (A + B) = adjointHSFiber he x A + adjointHSFiber he x B := by
    refine FiberSpace.ext (lp.ext (funext fun p ↦ ?_))
    rw [← Nat.pair_unpair p, adjointHSFiber_val_pair]
    change conj (A.val _ + B.val _) =
      (adjointHSFiber he x A).val _ + (adjointHSFiber he x B).val _
    rw [map_add, adjointHSFiber_val_pair, adjointHSFiber_val_pair]
  have hsmul (c : ℂ) (A : FiberSpace.{w, v} (gsSupportPair e) x) :
      adjointHSFiber he x (c • A) = conj c • adjointHSFiber he x A := by
    refine FiberSpace.ext (lp.ext (funext fun p ↦ ?_))
    rw [← Nat.pair_unpair p, adjointHSFiber_val_pair]
    change conj (c * A.val _) = conj c * (adjointHSFiber he x A).val _
    rw [map_mul, adjointHSFiber_val_pair]
  have hsub (A B : FiberSpace.{w, v} (gsSupportPair e) x) :
      adjointHSFiber he x (A - B) = adjointHSFiber he x A - adjointHSFiber he x B := by
    rw [sub_eq_add_neg, hadd, ← neg_one_smul ℂ B, hsmul, map_neg, map_one, neg_one_smul,
      ← sub_eq_add_neg]
  have hpol1 := inner_eq_sum_norm_sq_div_four (𝕜 := ℂ)
    (adjointHSFiber he x M) (adjointHSFiber he x N)
  have hpol2 := congrArg conj (inner_eq_sum_norm_sq_div_four (𝕜 := ℂ) M N)
  simp only [RCLike.I_to_complex, Complex.coe_algebraMap] at hpol1 hpol2
  have h1 : ‖adjointHSFiber he x M + adjointHSFiber he x N‖ = ‖M + N‖ := by
    rw [← hadd, norm_adjointHSFiber]
  have h2 : ‖adjointHSFiber he x M - adjointHSFiber he x N‖ = ‖M - N‖ := by
    rw [← hsub, norm_adjointHSFiber]
  have h3 : ‖adjointHSFiber he x M + Complex.I • adjointHSFiber he x N‖ =
      ‖M - Complex.I • N‖ := by
    have : adjointHSFiber he x M + Complex.I • adjointHSFiber he x N =
        adjointHSFiber he x (M - Complex.I • N) := by
      rw [hsub, hsmul, Complex.conj_I, neg_smul, sub_neg_eq_add]
    rw [this, norm_adjointHSFiber]
  have h4 : ‖adjointHSFiber he x M - Complex.I • adjointHSFiber he x N‖ =
      ‖M + Complex.I • N‖ := by
    have : adjointHSFiber he x M - Complex.I • adjointHSFiber he x N =
        adjointHSFiber he x (M + Complex.I • N) := by
      rw [hadd, hsmul, Complex.conj_I, neg_smul, ← sub_eq_add_neg]
    rw [this, norm_adjointHSFiber]
  rw [hpol1, hpol2]
  simp only [map_div₀, map_add, map_sub, map_mul, map_pow, Complex.conj_ofReal,
    Complex.conj_I, map_ofNat, h1, h2, h3, h4]
  ring

private lemma norm_leftMulHSFiber_apply_le {e : ℕ → ∀ x : X, H x}
    (he : IsFundamentalMeasurableSeq e) (x : X) (B : H x →L[ℂ] H x)
    (M : FiberSpace.{w, v} (gsSupportPair e) x) :
    ‖hsMatrixOfOp he x (B.comp (opOfHSMatrix he x M))
      ((isHilbertSchmidt_opOfHSMatrix he x M).comp_left B)‖ ≤ ‖B‖ * ‖M‖ := by
  rw [norm_hsMatrixOfOp, ← hilbertSchmidtNorm_opOfHSMatrix he x M]
  let b := gsHilbertBasis he x
  let T := opOfHSMatrix he x M
  have hT : T.IsHilbertSchmidt := isHilbertSchmidt_opOfHSMatrix he x M
  have hBT : (B.comp T).IsHilbertSchmidt := hT.comp_left B
  have hsq : (B.comp T).hilbertSchmidtNorm ^ 2 ≤ (‖B‖ * T.hilbertSchmidtNorm) ^ 2 := by
    rw [mul_pow, ← hBT.tsum_norm_sq_apply b, ← hT.tsum_norm_sq_apply b, ← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun j ↦ ?_) (hBT.summable_norm_sq_apply b)
      ((hT.summable_norm_sq_apply b).mul_left (‖B‖ ^ 2))
    rw [ContinuousLinearMap.comp_apply, ← mul_pow]
    have hnn : 0 ≤ ‖B‖ * ‖T (b j)‖ := mul_nonneg (norm_nonneg B) (norm_nonneg (T (b j)))
    exact (sq_le_sq₀ (norm_nonneg _) hnn).mpr (ContinuousLinearMap.le_opNorm B _)
  exact (sq_le_sq₀ (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _)
    (mul_nonneg (norm_nonneg B) (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _))).mp hsq

/-- Fiberwise left multiplication by a bounded operator `B : H x →L[ℂ] H x` on coordinate
Hilbert–Schmidt matrices. -/
noncomputable def leftMulHSFiber {e : ℕ → ∀ x : X, H x} (he : IsFundamentalMeasurableSeq e)
    (x : X) (B : H x →L[ℂ] H x) :
    FiberSpace.{w, v} (gsSupportPair e) x →L[ℂ] FiberSpace.{w, v} (gsSupportPair e) x :=
  LinearMap.mkContinuous
    { toFun := fun M ↦ hsMatrixOfOp he x (B.comp (opOfHSMatrix he x M))
        ((isHilbertSchmidt_opOfHSMatrix he x M).comp_left B)
      map_add' := fun M N ↦ by
        refine (hsMatrixOfOp_congr he x ?_
          ((isHilbertSchmidt_opOfHSMatrix he x (M + N)).comp_left B)
          (((isHilbertSchmidt_opOfHSMatrix he x M).comp_left B).add
            ((isHilbertSchmidt_opOfHSMatrix he x N).comp_left B))).trans
          (hsMatrixOfOp_add he x _ _)
        rw [opOfHSMatrix_add, ContinuousLinearMap.comp_add]
      map_smul' := fun c M ↦ by
        simp only [RingHom.id_apply]
        refine (hsMatrixOfOp_congr he x ?_
          ((isHilbertSchmidt_opOfHSMatrix he x (c • M)).comp_left B)
          (((isHilbertSchmidt_opOfHSMatrix he x M).comp_left B).smul c)).trans
          (hsMatrixOfOp_smul he x c _)
        rw [opOfHSMatrix_smul, ContinuousLinearMap.comp_smul] }
    ‖B‖ (norm_leftMulHSFiber_apply_le he x B)

lemma opOfHSMatrix_leftMulHSFiber {e : ℕ → ∀ x : X, H x} (he : IsFundamentalMeasurableSeq e)
    (x : X) (B : H x →L[ℂ] H x) (M : FiberSpace.{w, v} (gsSupportPair e) x) :
    opOfHSMatrix he x (leftMulHSFiber he x B M) = B.comp (opOfHSMatrix he x M) :=
  opOfHSMatrix_hsMatrixOfOp he x ((isHilbertSchmidt_opOfHSMatrix he x M).comp_left B)

lemma leftMulHSFiber_hsMatrixOfOp {e : ℕ → ∀ x : X, H x} (he : IsFundamentalMeasurableSeq e)
    (x : X) (B : H x →L[ℂ] H x) {T : H x →L[ℂ] H x} (hT : T.IsHilbertSchmidt) :
    leftMulHSFiber he x B (hsMatrixOfOp he x T hT) =
      hsMatrixOfOp he x (B.comp T) (hT.comp_left B) :=
  hsMatrixOfOp_congr he x (by rw [opOfHSMatrix_hsMatrixOfOp])
    ((isHilbertSchmidt_opOfHSMatrix he x (hsMatrixOfOp he x T hT)).comp_left B)
    (hT.comp_left B)

lemma norm_leftMulHSFiber_le {e : ℕ → ∀ x : X, H x} (he : IsFundamentalMeasurableSeq e)
    (x : X) (B : H x →L[ℂ] H x) : ‖leftMulHSFiber he x B‖ ≤ ‖B‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg B) (norm_leftMulHSFiber_apply_le he x B)

lemma leftMulHSFiber_adjoint {e : ℕ → ∀ x : X, H x} (he : IsFundamentalMeasurableSeq e)
    (x : X) (B : H x →L[ℂ] H x) :
    (leftMulHSFiber he x B).adjoint = leftMulHSFiber he x B.adjoint := by
  refine ContinuousLinearMap.ext fun N ↦ ext_inner_left ℂ fun M ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, inner_opOfHSMatrix he x, inner_opOfHSMatrix he x,
    opOfHSMatrix_leftMulHSFiber, opOfHSMatrix_leftMulHSFiber]
  let b := gsHilbertBasis he x
  rw [ContinuousLinearMap.hilbertSchmidtInner_eq_tsum
      ((isHilbertSchmidt_opOfHSMatrix he x M).comp_left B)
      (isHilbertSchmidt_opOfHSMatrix he x N) b,
    ContinuousLinearMap.hilbertSchmidtInner_eq_tsum
      (isHilbertSchmidt_opOfHSMatrix he x M)
      ((isHilbertSchmidt_opOfHSMatrix he x N).comp_left B.adjoint) b]
  refine tsum_congr fun j ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]

private lemma norm_rightMulHSFiber_apply_le {e : ℕ → ∀ x : X, H x}
    (he : IsFundamentalMeasurableSeq e) (x : X) (B : H x →L[ℂ] H x)
    (M : FiberSpace.{w, v} (gsSupportPair e) x) :
    ‖hsMatrixOfOp he x ((opOfHSMatrix he x M).comp B)
      ((isHilbertSchmidt_opOfHSMatrix he x M).comp_right B)‖ ≤ ‖B‖ * ‖M‖ := by
  have h1 : ‖hsMatrixOfOp he x ((opOfHSMatrix he x M).comp B)
      ((isHilbertSchmidt_opOfHSMatrix he x M).comp_right B)‖ =
      ‖hsMatrixOfOp he x (B.adjoint.comp (opOfHSMatrix he x (adjointHSFiber he x M)))
        ((isHilbertSchmidt_opOfHSMatrix he x (adjointHSFiber he x M)).comp_left B.adjoint)‖ := by
    rw [norm_hsMatrixOfOp, norm_hsMatrixOfOp, opOfHSMatrix_adjointHSFiber,
      ← ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.hilbertSchmidtNorm_adjoint]
  rw [h1]
  have h2 := norm_leftMulHSFiber_apply_le he x B.adjoint (adjointHSFiber he x M)
  have hnorm_adj : ‖B.adjoint‖ = ‖B‖ := LinearIsometryEquiv.norm_map ContinuousLinearMap.adjoint B
  rwa [hnorm_adj, norm_adjointHSFiber] at h2

/-- Fiberwise right multiplication by a bounded operator `B : H x →L[ℂ] H x` on coordinate
Hilbert–Schmidt matrices. -/
noncomputable def rightMulHSFiber {e : ℕ → ∀ x : X, H x} (he : IsFundamentalMeasurableSeq e)
    (x : X) (B : H x →L[ℂ] H x) :
    FiberSpace.{w, v} (gsSupportPair e) x →L[ℂ] FiberSpace.{w, v} (gsSupportPair e) x :=
  LinearMap.mkContinuous
    { toFun := fun M ↦ hsMatrixOfOp he x ((opOfHSMatrix he x M).comp B)
        ((isHilbertSchmidt_opOfHSMatrix he x M).comp_right B)
      map_add' := fun M N ↦ by
        refine (hsMatrixOfOp_congr he x ?_
          ((isHilbertSchmidt_opOfHSMatrix he x (M + N)).comp_right B)
          (((isHilbertSchmidt_opOfHSMatrix he x M).comp_right B).add
            ((isHilbertSchmidt_opOfHSMatrix he x N).comp_right B))).trans
          (hsMatrixOfOp_add he x _ _)
        rw [opOfHSMatrix_add, ContinuousLinearMap.add_comp]
      map_smul' := fun c M ↦ by
        simp only [RingHom.id_apply]
        refine (hsMatrixOfOp_congr he x ?_
          ((isHilbertSchmidt_opOfHSMatrix he x (c • M)).comp_right B)
          (((isHilbertSchmidt_opOfHSMatrix he x M).comp_right B).smul c)).trans
          (hsMatrixOfOp_smul he x c _)
        rw [opOfHSMatrix_smul, ContinuousLinearMap.smul_comp] }
    ‖B‖ (norm_rightMulHSFiber_apply_le he x B)

lemma opOfHSMatrix_rightMulHSFiber {e : ℕ → ∀ x : X, H x} (he : IsFundamentalMeasurableSeq e)
    (x : X) (B : H x →L[ℂ] H x) (M : FiberSpace.{w, v} (gsSupportPair e) x) :
    opOfHSMatrix he x (rightMulHSFiber he x B M) = (opOfHSMatrix he x M).comp B :=
  opOfHSMatrix_hsMatrixOfOp he x ((isHilbertSchmidt_opOfHSMatrix he x M).comp_right B)

lemma rightMulHSFiber_hsMatrixOfOp {e : ℕ → ∀ x : X, H x} (he : IsFundamentalMeasurableSeq e)
    (x : X) (B : H x →L[ℂ] H x) {T : H x →L[ℂ] H x} (hT : T.IsHilbertSchmidt) :
    rightMulHSFiber he x B (hsMatrixOfOp he x T hT) =
      hsMatrixOfOp he x (T.comp B) (hT.comp_right B) :=
  hsMatrixOfOp_congr he x (by rw [opOfHSMatrix_hsMatrixOfOp])
    ((isHilbertSchmidt_opOfHSMatrix he x (hsMatrixOfOp he x T hT)).comp_right B)
    (hT.comp_right B)

lemma norm_rightMulHSFiber_le {e : ℕ → ∀ x : X, H x} (he : IsFundamentalMeasurableSeq e)
    (x : X) (B : H x →L[ℂ] H x) : ‖rightMulHSFiber he x B‖ ≤ ‖B‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg B) (norm_rightMulHSFiber_apply_le he x B)

lemma rightMulHSFiber_eq_adjoint_leftMul {e : ℕ → ∀ x : X, H x} (he : IsFundamentalMeasurableSeq e)
    (x : X) (B : H x →L[ℂ] H x) (M : FiberSpace.{w, v} (gsSupportPair e) x) :
    rightMulHSFiber he x B M =
      adjointHSFiber he x (leftMulHSFiber he x B.adjoint (adjointHSFiber he x M)) := by
  rw [← hsMatrixOfOp_opOfHSMatrix he x (rightMulHSFiber he x B M),
    ← hsMatrixOfOp_opOfHSMatrix he x (adjointHSFiber he x _)]
  refine hsMatrixOfOp_congr he x ?_ _ _
  rw [opOfHSMatrix_rightMulHSFiber, opOfHSMatrix_adjointHSFiber, opOfHSMatrix_leftMulHSFiber,
    opOfHSMatrix_adjointHSFiber, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_adjoint, ContinuousLinearMap.adjoint_adjoint]

lemma rightMulHSFiber_adjoint {e : ℕ → ∀ x : X, H x} (he : IsFundamentalMeasurableSeq e)
    (x : X) (B : H x →L[ℂ] H x) :
    (rightMulHSFiber he x B).adjoint = rightMulHSFiber he x B.adjoint := by
  refine ContinuousLinearMap.ext fun N ↦ ext_inner_left ℂ fun M ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, rightMulHSFiber_eq_adjoint_leftMul he x B M,
    rightMulHSFiber_eq_adjoint_leftMul he x B.adjoint N, ContinuousLinearMap.adjoint_adjoint]
  have h1 : ⟪adjointHSFiber he x (leftMulHSFiber he x B.adjoint (adjointHSFiber he x M)), N⟫_ℂ =
      conj ⟪leftMulHSFiber he x B.adjoint (adjointHSFiber he x M), adjointHSFiber he x N⟫_ℂ := by
    have := inner_adjointHSFiber he x (leftMulHSFiber he x B.adjoint (adjointHSFiber he x M))
      (adjointHSFiber he x N)
    simpa only [adjointHSFiber_adjointHSFiber] using this
  have h2 : ⟪M, adjointHSFiber he x (leftMulHSFiber he x B (adjointHSFiber he x N))⟫_ℂ =
      conj ⟪adjointHSFiber he x M, leftMulHSFiber he x B (adjointHSFiber he x N)⟫_ℂ := by
    have := inner_adjointHSFiber he x (adjointHSFiber he x M)
      (leftMulHSFiber he x B (adjointHSFiber he x N))
    simpa only [adjointHSFiber_adjointHSFiber] using this
  rw [h1, h2, ← ContinuousLinearMap.adjoint_inner_right, leftMulHSFiber_adjoint,
    ContinuousLinearMap.adjoint_adjoint]

/-- Exact measurability of left-multiplication operator field on `FiberSpace (gsSupportPair e)`. -/
lemma isBoundedMeasurableOpField_leftMulHSFiber {e : ℕ → ∀ x : X, H x}
    (he : IsFundamentalMeasurableSeq e) (μPl : Measure X) {B : ∀ x : X, H x →L[ℂ] H x}
    (hB_bd : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : X, ‖B x‖ ≤ C)
    (hB_meas : ∀ i j : ℕ, Measurable fun x : X ↦ ⟪gsVec e i x, B x (gsVec e j x)⟫_ℂ) :
    IsBoundedMeasurableOpField (fiberBasis.{w, v} (gsSupportPair e)) μPl
      (fun x ↦ leftMulHSFiber he x (B x)) := by
  classical
  obtain ⟨C, hC0, hC⟩ := hB_bd
  refine isBoundedMeasurableOpField_fiberBasis_of_inner (fun p q ↦ ?_)
    ⟨C, hC0, .of_forall fun x ↦ (norm_leftMulHSFiber_le he x (B x)).trans (hC x)⟩
  let i := (Nat.unpair p).1
  let j := (Nat.unpair p).2
  let k := (Nat.unpair q).1
  let l := (Nat.unpair q).2
  have hval : (fun x : X ↦ ⟪fiberBasis.{w, v} (gsSupportPair e) p x,
      leftMulHSFiber he x (B x) (fiberBasis.{w, v} (gsSupportPair e) q x)⟫_ℂ) =
      fun x : X ↦ (if j = l ∧ x ∈ gsSupportPair e p ∧ x ∈ gsSupportPair e q then
        ⟪gsVec e i x, B x (gsVec e k x)⟫_ℂ else 0) := by
    funext x
    rw [inner_fiberBasis_left]
    by_cases hp : x ∈ gsSupportPair e p
    · rw [leftMulHSFiber]
      change (hsMatrixOfOp he x ((B x).comp (opOfHSMatrix he x
        (fiberBasis.{w, v} (gsSupportPair e) q x)))
        ((isHilbertSchmidt_opOfHSMatrix he x _).comp_left (B x))).val p = _
      rw [hsMatrixOfOp_val]
      change ⟪gsVec e i x, B x (opOfHSMatrix he x
        (fiberBasis.{w, v} (gsSupportPair e) q x) (gsVec e j x))⟫_ℂ = _
      have hop : opOfHSMatrix he x (fiberBasis.{w, v} (gsSupportPair e) q x) (gsVec e j x) =
          if j = l ∧ x ∈ gsSupportPair e q then gsVec e k x else 0 := by
        apply (fiberEquiv he x).injective
        refine FiberSpace.ext (lp.ext (funext fun r ↦ ?_))
        rw [fiberEquiv_val, opOfHSMatrix_inner_gsVec, fiberBasis_val_apply]
        by_cases hcond : j = l ∧ x ∈ gsSupportPair e q
        · rcases hcond with ⟨hjl, hq⟩
          simp only [hjl, hq, and_self, ite_true, fiberEquiv_gsVec, fiberBasis_val_apply]
          have hpair : Nat.pair r l = q ↔ r = k := by
            constructor
            · intro h; have := congrArg (fun n ↦ (Nat.unpair n).1) h; simpa [k] using this
            · intro h; rw [h]; exact Nat.pair_unpair q
          by_cases hrk : r = k
          · subst hrk
            have hxk : x ∈ gsSupport e k := hq.1
            simp [hpair.mpr rfl, hxk]
          · simp [hpair, hrk]
        · simp only [hcond, ite_false, map_zero]
          have h0 : (0 : FiberSpace.{w, v} (gsSupport e) x).val r = 0 := rfl
          rw [h0]
          by_cases hpair : Nat.pair r j = q
          · have hjl : j = l := by
              have := congrArg (fun n ↦ (Nat.unpair n).2) hpair; simpa [l] using this
            have hnq : x ∉ gsSupportPair e q := fun hq ↦ hcond ⟨hjl, hq⟩
            simp [hpair, hnq]
          · simp [hpair]
      rw [hop]
      by_cases hjlq : j = l ∧ x ∈ gsSupportPair e q
      · simp [hjlq, hp]
      · simp [hjlq, hp]
    · have hnot : (leftMulHSFiber he x (B x)
        (fiberBasis.{w, v} (gsSupportPair e) q x)).val p = 0 :=
        (leftMulHSFiber he x (B x)
          (fiberBasis.{w, v} (gsSupportPair e) q x)).val_eq_zero_of_not_mem hp
      simp [hnot, hp]
  rw [hval]
  by_cases hjl : j = l
  · have hmeas_set : MeasurableSet (gsSupportPair e p ∩ gsSupportPair e q) :=
      (measurableSet_gsSupportPair he p).inter (measurableSet_gsSupportPair he q)
    have heq' : (fun x : X ↦ if j = l ∧ x ∈ gsSupportPair e p ∧ x ∈ gsSupportPair e q then
        ⟪gsVec e i x, B x (gsVec e k x)⟫_ℂ else 0) =
        (gsSupportPair e p ∩ gsSupportPair e q).indicator
          (fun x ↦ ⟪gsVec e i x, B x (gsVec e k x)⟫_ℂ) := by
      funext x
      simp only [hjl, true_and, Set.indicator_apply, Set.mem_inter_iff]
    rw [heq']
    exact (hB_meas i k).indicator hmeas_set
  · simp [hjl]

/-- Exact measurability of right-multiplication operator field on `FiberSpace (gsSupportPair e)`. -/
lemma isBoundedMeasurableOpField_rightMulHSFiber {e : ℕ → ∀ x : X, H x}
    (he : IsFundamentalMeasurableSeq e) (μPl : Measure X) {B : ∀ x : X, H x →L[ℂ] H x}
    (hB_bd : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : X, ‖B x‖ ≤ C)
    (hB_meas : ∀ i j : ℕ, Measurable fun x : X ↦ ⟪gsVec e i x, B x (gsVec e j x)⟫_ℂ) :
    IsBoundedMeasurableOpField (fiberBasis.{w, v} (gsSupportPair e)) μPl
      (fun x ↦ rightMulHSFiber he x (B x)) := by
  classical
  obtain ⟨C, hC0, hC⟩ := hB_bd
  refine isBoundedMeasurableOpField_fiberBasis_of_inner (fun p q ↦ ?_)
    ⟨C, hC0, .of_forall fun x ↦ (norm_rightMulHSFiber_le he x (B x)).trans (hC x)⟩
  let i := (Nat.unpair p).1
  let j := (Nat.unpair p).2
  let k := (Nat.unpair q).1
  let l := (Nat.unpair q).2
  have hval : (fun x : X ↦ ⟪fiberBasis.{w, v} (gsSupportPair e) p x,
      rightMulHSFiber he x (B x) (fiberBasis.{w, v} (gsSupportPair e) q x)⟫_ℂ) =
      fun x : X ↦ (if i = k ∧ x ∈ gsSupportPair e p ∧ x ∈ gsSupportPair e q then
        ⟪gsVec e l x, B x (gsVec e j x)⟫_ℂ else 0) := by
    funext x
    rw [inner_fiberBasis_left]
    by_cases hp : x ∈ gsSupportPair e p
    · rw [rightMulHSFiber]
      change (hsMatrixOfOp he x ((opOfHSMatrix he x
        (fiberBasis.{w, v} (gsSupportPair e) q x)).comp (B x))
        ((isHilbertSchmidt_opOfHSMatrix he x _).comp_right (B x))).val p = _
      rw [hsMatrixOfOp_val]
      change ⟪gsVec e i x, opOfHSMatrix he x
        (fiberBasis.{w, v} (gsSupportPair e) q x) (B x (gsVec e j x))⟫_ℂ = _
      rw [← fiberEquiv_val he x]
      change (fiberEquiv he x ((fiberEquiv he x).symm
        (opOfHSMatrixCoord (E := gsSupport e) x (fiberBasis.{w, v} (gsSupportPair e) q x)
          (fiberEquiv he x (B x (gsVec e j x)))))).val i = _
      rw [LinearIsometryEquiv.apply_symm_apply]
      have hcoord : (opOfHSMatrixCoord (E := gsSupport e) x
          (fiberBasis.{w, v} (gsSupportPair e) q x)
          (fiberEquiv he x (B x (gsVec e j x)))).val i =
          ∑' r : ℕ, (fiberBasis.{w, v} (gsSupportPair e) q x).val (Nat.pair i r) *
            (fiberEquiv he x (B x (gsVec e j x))).val r :=
        opOfHSMatrixCoord_val (E := gsSupport e) x _ _ i
      rw [hcoord]
      have hterm : (fun r : ℕ ↦ (fiberBasis.{w, v} (gsSupportPair e) q x).val (Nat.pair i r) *
          (fiberEquiv he x (B x (gsVec e j x))).val r) =
          fun r : ℕ ↦ if r = l then (if i = k ∧ x ∈ gsSupportPair e q then
            ⟪gsVec e l x, B x (gsVec e j x)⟫_ℂ else 0) else 0 := by
        funext r
        rw [fiberBasis_val_apply, fiberEquiv_val]
        by_cases hrl : r = l
        · subst hrl
          have hpair : Nat.pair i l = q ↔ i = k := by
            constructor
            · intro h; have := congrArg (fun n ↦ (Nat.unpair n).1) h; simpa [k] using this
            · intro h; rw [h]; exact Nat.pair_unpair q
          by_cases hik : i = k
          · have hkl : Nat.pair k l = q := Nat.pair_unpair q
            by_cases hq : x ∈ gsSupportPair e q <;> simp [hik, hkl, hq]
          · simp [hpair, hik]
        · have hne : Nat.pair i r ≠ q := fun h ↦ hrl (by
            have := congrArg (fun n ↦ (Nat.unpair n).2) h; simpa [l] using this)
          simp [hrl, hne]
      rw [hterm, tsum_ite_eq]
      by_cases hikq : i = k ∧ x ∈ gsSupportPair e q
      · simp [hikq, hp]
      · simp [hikq, hp]
    · have hnot : (rightMulHSFiber he x (B x)
        (fiberBasis.{w, v} (gsSupportPair e) q x)).val p = 0 :=
        (rightMulHSFiber he x (B x)
          (fiberBasis.{w, v} (gsSupportPair e) q x)).val_eq_zero_of_not_mem hp
      simp [hnot, hp]
  rw [hval]
  by_cases hik : i = k
  · have hmeas_set : MeasurableSet (gsSupportPair e p ∩ gsSupportPair e q) :=
      (measurableSet_gsSupportPair he p).inter (measurableSet_gsSupportPair he q)
    have heq' : (fun x : X ↦ if i = k ∧ x ∈ gsSupportPair e p ∧ x ∈ gsSupportPair e q then
        ⟪gsVec e l x, B x (gsVec e j x)⟫_ℂ else 0) =
        (gsSupportPair e p ∩ gsSupportPair e q).indicator
          (fun x ↦ ⟪gsVec e l x, B x (gsVec e j x)⟫_ℂ) := by
      funext x
      simp only [hik, true_and, Set.indicator_apply, Set.mem_inter_iff]
    rw [heq']
    exact (hB_meas l j).indicator hmeas_set
  · simp [hik]

end HSCompleteOps

end PlancherelUnitary
end TopologicalGroup
end PaperLib
