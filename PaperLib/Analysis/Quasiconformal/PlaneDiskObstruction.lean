module

public import PaperLib.Analysis.Quasiconformal.AnnulusModulus
public import PaperLib.Analysis.Quasiconformal.QuasiconformalMap

import PaperLib.Topology.BorsukUlam.InvarianceDomain
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Complex.PlaneSeparation.Inside
import TauCeti.MeasureTheory.Measure.Haar.Lipschitz

/-!
# Locally Finite Lipschitz Covers, Piecewise Quasiconformality, and the Plane–Disk Obstruction

This module provides three foundational bridges in geometric quasiconformal analysis:

1. **Local Lipschitz patching on locally finite closed covers**: a map continuous on an open
   subset $U$ of a real normed space that is Lipschitz on each piece of a locally finite closed
   cover of $U$ is `LocallyLipschitzOn U`
   (`locallyLipschitzOn_of_locallyFinite_closed_lipschitzOnWith`), and preserves Lebesgue-null sets
   (`MeasureTheory.volume_image_eq_zero_of_locallyLipschitzOn`).
2. **Piecewise $C^1$ conformal modulus quasi-invariance and quasiconformality**: generalizations
   of `MeasureTheory.conformalModulusExt_le_mul_of_contDiffOn` and
   `MeasureTheory.isQuasiconformalMapOn_of_contDiffOn` to countable pairwise-disjoint open
   decompositions of full measure
   (`MeasureTheory.conformalModulusExt_le_mul_of_piecewiseContDiffOn`,
   `MeasureTheory.isQuasiconformalMapOn_of_piecewiseContDiffOn`), together with an explicit
   two-halfplane piecewise-affine quasiconformal witness on $\mathbb{R}^2$.
3. **Planar–disk quasiconformal obstruction (Liouville/conformality obstruction)**: there is no
   $K$-quasiconformal (hence no quasiconformal) homeomorphism between $\mathbb{R}^2$ and an open
   Euclidean disk $B(c, R) \subseteq \mathbb{R}^2$ ($R > 0$), proved by transporting separating
   loop moduli across `Complex.orthonormalBasisOneI` and comparing concentric annuli
   (`MeasureTheory.not_exists_isQuasiconformalMapOn_univ_ball`,
   `MeasureTheory.not_isQuasiconformalOn_univ_ball`,
   `MeasureTheory.not_exists_isQuasiconformalMapOn_ball_univ`,
   `MeasureTheory.not_isQuasiconformalOn_ball_univ`).

## Main declarations

- `locallyLipschitzOn_of_locallyFinite_closed_lipschitzOnWith`: local Lipschitz continuity from
  a locally finite closed Lipschitz cover.
- `MeasureTheory.volume_image_eq_zero_of_locallyLipschitzOn`: Luzin's condition `(N)` for
  locally Lipschitz maps on $\mathbb{R}^n$.
- `MeasureTheory.conformalModulusExt_le_mul_of_piecewiseContDiffOn`,
  `MeasureTheory.isQuasiconformalMapOn_of_piecewiseContDiffOn`: piecewise $C^1$ conformal
  modulus inequality and $K$-quasiconformality criterion.
- `MeasureTheory.exists_isQuasiconformalMapOn_piecewise_plane`: piecewise-linear stretch witness
  on $\mathbb{R}^2$.
- `MeasureTheory.not_exists_isQuasiconformalMapOn_univ_ball`,
  `MeasureTheory.not_isQuasiconformalOn_univ_ball`,
  `MeasureTheory.not_exists_isQuasiconformalMapOn_ball_univ`,
  `MeasureTheory.not_isQuasiconformalOn_ball_univ`: nonexistence of quasiconformal homeomorphisms
  between $\mathbb{R}^2$ and open planar disks.
-/

@[expose] public section

open Function Set Filter
open PaperLib.MeasureTheory
open scoped ENNReal NNReal Topology

section LocallyFiniteLipschitz

/-- A map continuous on an open subset $U$ of a real normed space is `LocallyLipschitzOn U`
whenever it is Lipschitz on each set of a closed cover that is locally finite in $U$. -/
theorem locallyLipschitzOn_of_locallyFinite_closed_lipschitzOnWith
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [PseudoMetricSpace F]
    {ι : Type*} {U : Set E} {s : ι → Set E} {f : E → F}
    (hU : IsOpen U) (hcov : U ⊆ ⋃ i, s i)
    (hs_closed : ∀ i, IsClosed (s i))
    (hloc : ∀ x ∈ U, ∃ V ∈ 𝓝 x, {i | (s i ∩ V).Nonempty}.Finite)
    (hcont : ContinuousOn f U)
    (hlip : ∀ i, ∃ C : ℝ≥0, LipschitzOnWith C f (s i ∩ U)) :
    LocallyLipschitzOn U f := by
  classical
  intro x hx
  obtain ⟨V, hV, hfinV⟩ := hloc x hx
  obtain ⟨r₁, hr₁, hr₁_sub⟩ := Metric.mem_nhds_iff.mp hV
  obtain ⟨r₂, hr₂, hr₂_sub⟩ := Metric.isOpen_iff.mp hU x hx
  let r := min r₁ r₂
  have hr : 0 < r := lt_min hr₁ hr₂
  let B : Set E := Metric.ball x r
  have hBU : B ⊆ U := (Metric.ball_subset_ball (min_le_right _ _)).trans hr₂_sub
  have hBV : B ⊆ V := (Metric.ball_subset_ball (min_le_left _ _)).trans hr₁_sub
  have hfinB : {i | (s i ∩ B).Nonempty}.Finite :=
    hfinV.subset fun i ⟨y, hys, hyB⟩ ↦ ⟨y, hys, hBV hyB⟩
  let Fset : Finset ι := hfinB.toFinset
  choose C hC using hlip
  let K : ℝ≥0 := Fset.sup C
  refine ⟨K, B, nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr)), ?_⟩
  refine LipschitzOnWith.of_dist_le_mul fun u hu v hv ↦ ?_
  let γ : ℝ → E := fun t ↦ AffineMap.lineMap u v t
  have hγ_cont : Continuous γ := AffineMap.lineMap_continuous (R := ℝ)
  have hγ_mem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ B := fun t ht ↦
    (convex_ball x r).segment_subset hu hv ⟨1 - t, t, sub_nonneg.mpr ht.2, ht.1,
      sub_add_cancel 1 t, by simp [γ, AffineMap.lineMap_apply_module]⟩
  have hγ_dist : ∀ t₁ t₂ : ℝ, dist (γ t₁) (γ t₂) = |t₂ - t₁| * dist u v := fun t₁ t₂ ↦ by
    have hdiff : γ t₁ - γ t₂ = (t₁ - t₂) • (v - u) := by
      simp only [γ, AffineMap.lineMap_apply_module]; module
    rw [dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs, abs_sub_comm, dist_eq_norm,
      norm_sub_rev]
  let S : Set ℝ := {t ∈ Icc (0 : ℝ) 1 | dist (f u) (f (γ t)) ≤ (K : ℝ) * t * dist u v}
  have hS_closed : IsClosed S := by
    let φ : ℝ → ℝ := fun t ↦ dist (f u) (f (γ t)) - (K : ℝ) * t * dist u v
    have hφ_cont : ContinuousOn φ (Icc 0 1) := by
      have hfγ : ContinuousOn (f ∘ γ) (Icc 0 1) :=
        hcont.comp hγ_cont.continuousOn (fun t ht ↦ hBU (hγ_mem t ht))
      exact (continuous_dist.comp_continuousOn (continuousOn_const.prodMk hfγ)).sub
        ((continuousOn_const.mul continuousOn_id).mul continuousOn_const)
    have hpre : IsClosed {t ∈ Icc (0 : ℝ) 1 | φ t ≤ 0} :=
      hφ_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    simpa [S, φ, sub_nonpos] using hpre
  have h0S : (0 : ℝ) ∈ S := ⟨⟨le_rfl, zero_le_one⟩, by simp [γ]⟩
  have hSbdd : BddAbove S := ⟨1, fun _ ht ↦ ht.1.2⟩
  let t₀ := sSup S
  have ht₀ : t₀ ∈ S := hS_closed.csSup_mem ⟨0, h0S⟩ hSbdd
  have ht₀_one : t₀ = 1 := by
    by_contra hne
    have ht₀_lt : t₀ < 1 := lt_of_le_of_ne ht₀.1.2 hne
    let A : ι → Set ℝ := fun i ↦ Icc (0 : ℝ) 1 ∩ γ ⁻¹' s i
    have hA_closed : ∀ i, IsClosed (A i) := fun i ↦
      isClosed_Icc.inter ((hs_closed i).preimage hγ_cont)
    let Fout : Finset ι := Fset.filter fun i ↦ t₀ ∉ A i
    let Tout : Set ℝ := ⋃ i ∈ Fout, A i
    have hTout_closed : IsClosed Tout :=
      Fout.finite_toSet.isClosed_biUnion fun i _ ↦ hA_closed i
    have ht₀_not : t₀ ∉ Tout := by
      simp only [Tout, mem_iUnion, exists_prop]
      rintro ⟨i, hi, hiA⟩
      exact (Finset.mem_filter.mp hi).2 hiA
    obtain ⟨ε, hε, hε_sub⟩ := Metric.isOpen_iff.mp hTout_closed.isOpen_compl t₀ ht₀_not
    let t₁ := min 1 (t₀ + ε / 2)
    have ht₁_gt : t₀ < t₁ := lt_min ht₀_lt (by linarith)
    have ht₁_mem : t₁ ∈ Icc (0 : ℝ) 1 := ⟨ht₀.1.1.trans ht₁_gt.le, min_le_left _ _⟩
    have ht₁_dist : dist t₁ t₀ < ε := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ht₁_gt)]
      linarith [min_le_right 1 (t₀ + ε / 2)]
    have ht₁_not : t₁ ∉ Tout := hε_sub ht₁_dist
    have hγt₁_B : γ t₁ ∈ B := hγ_mem t₁ ht₁_mem
    obtain ⟨i, hi_cov⟩ := mem_iUnion.mp (hcov (hBU hγt₁_B))
    have hi_F : i ∈ Fset := hfinB.mem_toFinset.mpr ⟨γ t₁, hi_cov, hγt₁_B⟩
    have ht₁_Ai : t₁ ∈ A i := ⟨ht₁_mem, hi_cov⟩
    have ht₀_Ai : t₀ ∈ A i := by
      by_contra hnot
      exact ht₁_not (mem_biUnion (Finset.mem_filter.mpr ⟨hi_F, hnot⟩) ht₁_Ai)
    have hstep_dist : dist (f (γ t₀)) (f (γ t₁)) ≤ (K : ℝ) * (t₁ - t₀) * dist u v := by
      have hCi := (hC i).dist_le_mul (γ t₀) ⟨ht₀_Ai.2, hBU (hγ_mem t₀ ht₀.1)⟩
        (γ t₁) ⟨hi_cov, hBU hγt₁_B⟩
      have hCK : (C i : ℝ) ≤ (K : ℝ) := by exact_mod_cast Finset.le_sup (f := C) hi_F
      have hdt : dist (γ t₀) (γ t₁) = (t₁ - t₀) * dist u v := by
        rw [hγ_dist, abs_of_pos (sub_pos.mpr ht₁_gt)]
      rw [hdt] at hCi
      calc dist (f (γ t₀)) (f (γ t₁))
          ≤ (C i : ℝ) * ((t₁ - t₀) * dist u v) := hCi
        _ ≤ (K : ℝ) * ((t₁ - t₀) * dist u v) :=
            mul_le_mul_of_nonneg_right hCK (mul_nonneg (sub_pos.mpr ht₁_gt).le dist_nonneg)
        _ = (K : ℝ) * (t₁ - t₀) * dist u v := by ring
    have ht₁_S : t₁ ∈ S := ⟨ht₁_mem, by
      calc dist (f u) (f (γ t₁))
          ≤ dist (f u) (f (γ t₀)) + dist (f (γ t₀)) (f (γ t₁)) := dist_triangle _ _ _
        _ ≤ (K : ℝ) * t₀ * dist u v + (K : ℝ) * (t₁ - t₀) * dist u v :=
            add_le_add ht₀.2 hstep_dist
        _ = (K : ℝ) * t₁ * dist u v := by ring⟩
    exact ht₁_gt.not_ge (le_csSup hSbdd ht₁_S)
  have h1S : (1 : ℝ) ∈ S := ht₀_one ▸ ht₀
  simpa [γ] using h1S.2

end LocallyFiniteLipschitz

namespace MeasureTheory

open Metric

section PiecewiseContDiff

/-- **Luzin's condition `(N)` for locally Lipschitz maps on $\mathbb{R}^n$**: if `f` is locally
Lipschitz on $U \subseteq \mathbb{R}^n$ and $N \subseteq U$ has Lebesgue measure zero, then
$f(N)$ has Lebesgue measure zero. -/
theorem volume_image_eq_zero_of_locallyLipschitzOn {n : ℕ}
    {U N : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : LocallyLipschitzOn U f) (hNU : N ⊆ U) (hN : volume N = 0) :
    volume (f '' N) = 0 := by
  classical
  let cov : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin n)) := fun x ↦
    if hx : x ∈ N then (hf (hNU hx)).choose_spec.choose else univ
  have hcov_nhds : ∀ x ∈ N, cov x ∈ 𝓝[N] x := fun x hx ↦ by
    dsimp only [cov]
    rw [dite_eq_left hx]
    exact nhdsWithin_mono x hNU (hf (hNU hx)).choose_spec.choose_spec.1
  obtain ⟨S, hSN, hS_count, hNS⟩ := TopologicalSpace.countable_cover_nhdsWithin hcov_nhds
  have hsub : N ⊆ ⋃ x ∈ S, N ∩ cov x := fun y hy ↦ by
    obtain ⟨x, hxS, hyx⟩ := mem_iUnion₂.mp (hNS hy)
    exact mem_iUnion₂.mpr ⟨x, hxS, hy, hyx⟩
  have himg_sub : f '' N ⊆ ⋃ x ∈ S, f '' (N ∩ cov x) := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨x, hxS, hyx⟩ := mem_iUnion₂.mp (hsub hy)
    exact mem_iUnion₂.mpr ⟨x, hxS, y, hyx, rfl⟩
  refine measure_mono_null himg_sub ?_
  refine (measure_biUnion_null_iff hS_count).mpr fun x hxS ↦ ?_
  have hlip_x : LipschitzOnWith (hf (hNU (hSN hxS))).choose f (N ∩ cov x) := by
    have hx_lip := (hf (hNU (hSN hxS))).choose_spec.choose_spec.2
    have hcov_eq : cov x = (hf (hNU (hSN hxS))).choose_spec.choose := by
      dsimp only [cov]; rw [dite_eq_left (hSN hxS)]
    rw [hcov_eq]
    exact hx_lip.mono inter_subset_right
  exact hlip_x.addHaar_image_eq_zero volume volume le_rfl (measure_mono_null inter_subset_left hN)

/-- **Piecewise $C^1$ outer-dilatation modulus inequality**: if $U \subseteq \mathbb{R}^n$
($n \ge 1$) is partitioned up to a Lebesgue-null set by countable pairwise-disjoint open sets
$P_i \subseteq U$ on each of which $f$ is $C^1$ with invertible derivative $df(x)$ satisfying
$H_O(df(x)) \le K_O$, and $f$ is injective and locally Lipschitz on $U$, then
$M(\Gamma) \le K_O M(f_*(\Gamma))$ for every curve family $\Gamma$ supported in $U$. -/
theorem conformalModulusExt_le_mul_of_piecewiseContDiffOn {n : ℕ} (hn : 0 < n)
    {ι : Type*} [Countable ι]
    {U V : Set (EuclideanSpace ℝ (Fin n))} {P : ι → Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {df : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)}
    {K_O : ℝ} {Γ : Set (ℝ → EuclideanSpace ℝ (Fin n))}
    (hU : IsOpen U) (hbij : Set.BijOn f U V) (hf_lip : LocallyLipschitzOn U f)
    (hP_open : ∀ i, IsOpen (P i)) (hP_sub : ∀ i, P i ⊆ U)
    (hP_disj : Pairwise (Disjoint on P))
    (hP_null : volume (U \ ⋃ i, P i) = 0)
    (hf_cd : ∀ i, ContDiffOn ℝ 1 f (P i))
    (hdf : ∀ i, ∀ x ∈ P i, HasFDerivAt f (df x : _ →L[ℝ] _) x)
    (hK : 1 ≤ K_O) (hdil : ∀ i, ∀ x ∈ P i, (df x).outerDilatation ≤ K_O)
    (hsupp : Metric.IsCurveFamilySupportedIn U Γ) :
    conformalModulusExt n Γ ≤
      ENNReal.ofReal K_O * conformalModulusExt n (Metric.pushforwardCurveFamily f Γ) := by
  let E := EuclideanSpace ℝ (Fin n)
  let U_good : Set E := ⋃ i, P i
  let N : Set E := U \ U_good
  have hU_good_open : IsOpen U_good := isOpen_iUnion hP_open
  have hU_good_sub : U_good ⊆ U := iUnion_subset hP_sub
  have hN_meas : MeasurableSet N := hU.measurableSet.diff hU_good_open.measurableSet
  have hK_pos : 0 < ENNReal.ofReal K_O := ENNReal.ofReal_pos.mpr (zero_lt_one.trans_le hK)
  rw [conformalModulusExt_def n (pushforwardCurveFamily f Γ), conformalPModulusExt_def,
    curvePModulus_def, mul_comm (ENNReal.ofReal K_O),
    ← ENNReal.div_le_iff_le_mul (.inl hK_pos.ne') (.inl ENNReal.ofReal_ne_top)]
  refine le_sInf ?_; rintro _ ⟨σ, hσ_mem, rfl⟩
  rw [ENNReal.div_le_iff_le_mul (.inl hK_pos.ne') (.inl ENNReal.ofReal_ne_top), mul_comm]
  rcases mem_admissibleDensities_iff.mp hσ_mem with ⟨hσ_meas, hσ_adm⟩
  let ρ₁ : E → ℝ≥0∞ :=
    U_good.indicator fun x ↦ σ (f x) * ENNReal.ofReal ‖fderiv ℝ f x‖
  let ρ₂ : E → ℝ≥0∞ := N.indicator fun _ ↦ (⊤ : ℝ≥0∞)
  let ρ : E → ℝ≥0∞ := fun x ↦ ρ₁ x + ρ₂ x
  have hρ₁_meas : Measurable ρ₁ := by
    refine measurable_of_restrict_of_restrict_compl hU_good_open.measurableSet ?_ ?_
    · have h1 : U_good.domRestrict ρ₁ =
          fun x : U_good ↦ σ (f x) * ENNReal.ofReal ‖fderiv ℝ f x‖ := by
        ext x; exact indicator_of_mem x.2 (fun y ↦ σ (f y) * ENNReal.ofReal ‖fderiv ℝ f y‖)
      rw [h1]
      have hcf : Continuous fun x : U_good ↦ f x :=
        continuousOn_iff_continuous_domRestrict.mp (hf_lip.continuousOn.mono hU_good_sub)
      have hfd_cont : ContinuousOn (fderiv ℝ f) U_good := fun x hx ↦ by
        obtain ⟨i, hxi⟩ := mem_iUnion.mp hx
        have hcd_i := (hf_cd i).continuousOn_fderiv_of_isOpen (hP_open i) le_rfl
        exact ((hcd_i.continuousAt ((hP_open i).mem_nhds hxi)).continuousWithinAt)
      have hcfd : Continuous fun x : U_good ↦ ‖fderiv ℝ f x‖ :=
        continuousOn_iff_continuous_domRestrict.mp hfd_cont.norm
      exact (hσ_meas.comp hcf.measurable).mul hcfd.measurable.ennreal_ofReal
    · have h2 : U_goodᶜ.domRestrict ρ₁ = fun _ : (U_goodᶜ : Set E) ↦ (0 : ℝ≥0∞) := by
        ext x; exact indicator_of_notMem x.2 (fun y ↦ σ (f y) * ENNReal.ofReal ‖fderiv ℝ f y‖)
      rw [h2]; exact measurable_const
  have hρ_meas : Measurable ρ := hρ₁_meas.add (measurable_const.indicator hN_meas)
  have hρ_adm : ρ ∈ admissibleDensities Γ := by
    refine mem_admissibleDensities_iff.mpr ⟨hρ_meas, fun γ hγ hrect ↦ ?_⟩
    have hrect_pair := isRectifiableCurve_iff.mp hrect
    let L := (eVariationOn γ (Icc 0 1)).toReal
    let β₀ := naturalParameterization γ (Icc 0 1) 0
    let β := f ∘ β₀
    have hK_comp : IsCompact (γ '' Icc 0 1) := isCompact_Icc.image_of_continuousOn hrect_pair.1
    have hKU : γ '' Icc 0 1 ⊆ U := (isCurveFamilySupportedIn_iff.mp hsupp γ hγ).image_subset
    obtain ⟨C, hC⟩ := (hf_lip.mono hKU).exists_lipschitzOnWith_of_compact hK_comp
    have hβ₀_maps : MapsTo β₀ (Icc 0 L) (γ '' Icc 0 1) := fun s hs ↦ by
      obtain ⟨t, ht, rfl⟩ : s ∈ variationOnFromTo γ (Icc 0 1) 0 '' Icc 0 1 :=
        hrect.image_variationOnFromTo_Icc.symm ▸ hs
      exact ⟨t, ht, (hrect.naturalParameterization_variationOnFromTo ht).symm⟩
    have hL_nonneg : 0 ≤ L := ENNReal.toReal_nonneg
    have hβ_lip : LipschitzOnWith (C * 1) β (uIcc 0 L) := by
      rw [uIcc_of_le hL_nonneg]
      exact hC.comp hrect.lipschitzOnWith_naturalParameterization hβ₀_maps
    have hβ_ac : AbsolutelyContinuousOnInterval β 0 L := hβ_lip.absolutelyContinuousOnInterval
    have hfγ_rect : IsRectifiableCurve (f ∘ γ) :=
      isRectifiableCurve_iff.mpr
        ⟨hf_lip.continuousOn.comp hrect_pair.1 (isCurveFamilySupportedIn_iff.mp hsupp γ hγ),
          hC.comp_boundedVariationOn (mapsTo_image γ (Icc 0 1)) hrect_pair.2⟩
    have h1_le : 1 ≤ curveELIntegral σ (f ∘ γ) :=
      hσ_adm (f ∘ γ) (mem_pushforwardCurveFamily_iff.mpr ⟨γ, hγ, rfl⟩) hfγ_rect
    rcases hL_nonneg.eq_or_lt with hL0 | hL_pos
    · exfalso
      have hvar0 : eVariationOn γ (Icc 0 1) = 0 := by
        rw [← ENNReal.ofReal_toReal hrect_pair.2,
          show (eVariationOn γ (Icc 0 1)).toReal = 0 from hL0.symm, ENNReal.ofReal_zero]
      have hconst : ((f ∘ γ) '' Icc 0 1).Subsingleton := by
        rintro _ ⟨t₁, ht₁, rfl⟩ _ ⟨t₂, ht₂, rfl⟩
        exact congrArg f (edist_le_zero.mp (hvar0 ▸ eVariationOn.edist_le γ ht₁ ht₂))
      have hzero : curveELIntegral σ (f ∘ γ) = 0 := by
        rw [curveELIntegral_of_isRectifiableCurve hfγ_rect, eVariationOn.constant_on hconst,
          ENNReal.toReal_zero, Icc_self, Measure.restrict_singleton, Real.volume_singleton,
          zero_smul, lintegral_zero_measure]
      exact (zero_lt_one (α := ℝ≥0∞)).not_ge (hzero ▸ h1_le)
    · let φ := variationOnFromTo γ (Icc 0 1) 0
      have hφ_eqOn : EqOn (f ∘ γ) (β ∘ φ) (Icc 0 1) := fun t ht ↦
        congrArg f (hrect.naturalParameterization_variationOnFromTo ht).symm
      have hβ_bv : BoundedVariationOn β (Icc 0 L) := uIcc_of_le hL_pos.le ▸ hβ_ac.boundedVariationOn
      have hβ_cont : ContinuousOn β (Icc 0 L) := uIcc_of_le hL_pos.le ▸ hβ_ac.continuousOn
      have hφ0 : φ 0 = 0 := variationOnFromTo.self γ (Icc 0 1) 0
      have hφ1 : φ 1 = L := by
        dsimp only [φ, L]; rw [variationOnFromTo.eq_of_le _ _ zero_le_one, inter_self]
      have hint_eq : curveELIntegral σ (f ∘ γ) =
          ∫⁻ s in Icc (0 : ℝ) L, σ (β s) * ENNReal.ofReal ‖deriv β s‖ := by
        rw [curveELIntegral_congr σ hφ_eqOn,
          curveELIntegral_comp_of_monotoneOn hβ_bv hβ_cont hrect.continuousOn_variationOnFromTo
            hrect.monotoneOn_variationOnFromTo hφ0 hφ1,
          lintegral_naturalParameterization_eq_of_absolutelyContinuousOnInterval hL_pos.le hβ_ac σ]
      let β₀' : ℝ → E := fun t ↦ β₀ (Set.projIcc 0 L hL_pos.le t)
      have hβ₀'_cont : Continuous β₀' :=
        (continuousOn_iff_continuous_domRestrict.mp
          hrect.lipschitzOnWith_naturalParameterization.continuousOn).comp continuous_projIcc
      let S_N : Set ℝ := Icc (0 : ℝ) L ∩ β₀' ⁻¹' N
      have hSN_meas : MeasurableSet S_N :=
        measurableSet_Icc.inter (hN_meas.preimage hβ₀'_cont.measurable)
      have hSN_eq : ∀ s ∈ Icc (0 : ℝ) L, (s ∈ S_N ↔ β₀ s ∈ N) := fun s hs ↦ by
        simp [S_N, β₀', hs, Set.projIcc_of_mem hL_pos.le hs]
      by_cases hN_zero : volume S_N = 0
      · have hnotN_ae : ∀ᵐ s ∂volume.restrict (Icc 0 L), β₀ s ∉ N := by
          have hae_c : ∀ᵐ s ∂volume, s ∉ S_N := ae_iff.mpr (by simpa using hN_zero)
          rw [ae_restrict_iff' measurableSet_Icc]
          filter_upwards [hae_c] with s hs_not hs_Icc
          exact (hSN_eq s hs_Icc).not.mp hs_not
        have hβ₀_lip : LipschitzOnWith 1 β₀ (uIcc 0 L) := by
          rw [uIcc_of_le hL_pos.le]; exact hrect.lipschitzOnWith_naturalParameterization
        have hae : ∀ᵐ s ∂volume.restrict (Icc 0 L),
            σ (β s) * ENNReal.ofReal ‖deriv β s‖ ≤ ρ (β₀ s) := by
          have hae_diff : ∀ᵐ s ∂volume.restrict (Icc 0 L),
              DifferentiableAt ℝ β₀ s ∧ s ≠ 0 ∧ s ≠ L := by
            rw [ae_restrict_iff' measurableSet_Icc]
            have h0 : ∀ᵐ s : ℝ, s ≠ 0 := by simp [ae_iff, measure_singleton]
            have hL_ne : ∀ᵐ s : ℝ, s ≠ L := by simp [ae_iff, measure_singleton]
            filter_upwards [ae_differentiableAt_of_absolutelyContinuousOnInterval
              hβ₀_lip.absolutelyContinuousOnInterval, h0, hL_ne] with s hdiff hs0 hsL hs_mem
            exact ⟨hdiff (uIcc_of_le hL_pos.le ▸ hs_mem), hs0, hsL⟩
          filter_upwards [self_mem_ae_restrict measurableSet_Icc, hnotN_ae, hae_diff]
            with s hs_mem hs_notN ⟨hdβ₀, hs0, hsL⟩
          have hβ₀_U : β₀ s ∈ U := hKU (hβ₀_maps hs_mem)
          have hβ₀_good : β₀ s ∈ U_good := by_contra fun hnot ↦ hs_notN ⟨hβ₀_U, hnot⟩
          obtain ⟨i, hi_mem⟩ := mem_iUnion.mp hβ₀_good
          have hchain : HasDerivAt β ((df (β₀ s) : E →L[ℝ] E) (deriv β₀ s)) s :=
            (hdf i (β₀ s) hi_mem).comp_hasDerivAt s hdβ₀.hasDerivAt
          have hnhds : Icc 0 L ∈ 𝓝 s :=
            Icc_mem_nhds (lt_of_le_of_ne hs_mem.1 hs0.symm) (lt_of_le_of_ne hs_mem.2 hsL)
          have hnorm1 : ‖deriv β₀ s‖ ≤ 1 := by
            simpa using
              norm_deriv_le_of_lipschitzOn hnhds hrect.lipschitzOnWith_naturalParameterization
          have hnorm_β : ‖deriv β s‖ ≤ ‖fderiv ℝ f (β₀ s)‖ := by
            rw [hchain.deriv, ← (hdf i (β₀ s) hi_mem).fderiv]
            exact ((fderiv ℝ f (β₀ s)).le_opNorm (deriv β₀ s)).trans
              (mul_le_of_le_one_right (norm_nonneg _) hnorm1)
          have hρ_eq : ρ (β₀ s) = σ (f (β₀ s)) * ENNReal.ofReal ‖fderiv ℝ f (β₀ s)‖ := by
            dsimp only [ρ, ρ₁, ρ₂]
            rw [indicator_of_mem hβ₀_good, indicator_of_notMem hs_notN, add_zero]
          rw [hρ_eq]
          exact mul_le_mul_right (ENNReal.ofReal_le_ofReal hnorm_β) _
        exact h1_le.trans (hint_eq.trans_le
          ((lintegral_mono_ae hae).trans_eq (curveELIntegral_of_isRectifiableCurve hrect ρ).symm))
      · have hSN_pos : 0 < volume S_N := pos_iff_ne_zero.mpr hN_zero
        have htop : (∫⁻ s in Icc (0 : ℝ) L, ρ (β₀ s)) = ⊤ := by
          have hmono : ∫⁻ s in S_N, (⊤ : ℝ≥0∞) ≤ ∫⁻ s in Icc (0 : ℝ) L, ρ (β₀ s) := by
            rw [← lintegral_indicator hSN_meas, ← lintegral_indicator measurableSet_Icc]
            refine lintegral_mono fun s ↦ ?_
            by_cases hs : s ∈ S_N
            · have hs_Icc : s ∈ Icc (0 : ℝ) L := hs.1
              have hs_N : β₀ s ∈ N := (hSN_eq s hs_Icc).mp hs
              rw [indicator_of_mem hs, indicator_of_mem hs_Icc]
              dsimp only [ρ, ρ₁, ρ₂]
              rw [indicator_of_mem hs_N]
              exact le_add_self
            · rw [indicator_of_notMem hs]; exact bot_le
          rw [setLIntegral_const, ENNReal.top_mul hSN_pos.ne'] at hmono
          exact top_unique hmono
        rw [curveELIntegral_of_isRectifiableCurve hrect ρ, htop]
        exact le_top
  have hmod_le : conformalModulusExt n Γ ≤ ∫⁻ x, ρ x ^ (n : ℝ) := by
    rw [conformalModulusExt_def, conformalPModulusExt_def, curvePModulus_def]
    exact sInf_le (mem_image_of_mem _ hρ_adm)
  refine hmod_le.trans ?_
  have hρ_ae : (fun x ↦ ρ x ^ (n : ℝ)) =ᵐ[volume]
      U_good.indicator (fun y ↦ (σ (f y) * ENNReal.ofReal ‖fderiv ℝ f y‖) ^ (n : ℝ)) := by
    have hae_notN : ∀ᵐ x ∂volume, x ∉ N := ae_iff.mpr (by simpa using hP_null)
    filter_upwards [hae_notN] with x hxN
    dsimp only [ρ, ρ₁, ρ₂]
    rw [indicator_of_notMem hxN, add_zero]
    by_cases hxg : x ∈ U_good
    · simp [indicator_of_mem hxg]
    · simp [indicator_of_notMem hxg, ENNReal.zero_rpow_of_pos (Nat.cast_pos.mpr hn)]
  rw [lintegral_congr_ae hρ_ae, lintegral_indicator hU_good_open.measurableSet]
  have hfP_meas : ∀ i, MeasurableSet (f '' P i) := fun i ↦
    measurable_image_of_fderivWithin (hP_open i).measurableSet
      (fun x hx ↦ (hdf i x hx).hasFDerivWithinAt) (hbij.injOn.mono (hP_sub i))
  have hfP_disj : Pairwise (Disjoint on fun i ↦ f '' P i) := fun i j hij ↦
    Disjoint.image (hP_disj hij) hbij.injOn (hP_sub i) (hP_sub j)
  have hterm : ∀ i, ∫⁻ x in P i, (σ (f x) * ENNReal.ofReal ‖fderiv ℝ f x‖) ^ (n : ℝ) ≤
      ENNReal.ofReal K_O * ∫⁻ y in f '' P i, σ y ^ (n : ℝ) := fun i ↦ by
    let J : E → ℝ := fun x ↦ |LinearMap.det ((df x : E →L[ℝ] E) : E →ₗ[ℝ] E)|
    have hpt : ∀ x ∈ P i, (σ (f x) * ENNReal.ofReal ‖fderiv ℝ f x‖) ^ (n : ℝ) ≤
        ENNReal.ofReal K_O * (ENNReal.ofReal (J x) * σ (f x) ^ (n : ℝ)) := fun x hx ↦ by
      rw [ENNReal.mul_rpow_of_nonneg _ _ (Nat.cast_nonneg n),
        ENNReal.rpow_natCast (ENNReal.ofReal _), ← ENNReal.ofReal_pow (norm_nonneg _),
        (hdf i x hx).fderiv]
      have hop := (df x).opNorm_pow_eq_outerDilatation_mul_normDet
      rw [finrank_euclideanSpace_fin] at hop
      have hdet : ((df x : E →ₗ[ℝ] E)).normDet = J x := LinearMap.normDet_eq_abs_det _
      have hle : ‖(df x : E →L[ℝ] E)‖ ^ n ≤ K_O * J x := by
        rw [hop, hdet]; exact mul_le_mul_of_nonneg_right (hdil i x hx) (abs_nonneg _)
      calc σ (f x) ^ (n : ℝ) * ENNReal.ofReal (‖(df x : E →L[ℝ] E)‖ ^ n)
          ≤ σ (f x) ^ (n : ℝ) * ENNReal.ofReal (K_O * J x) :=
            mul_le_mul_right (ENNReal.ofReal_le_ofReal hle) _
        _ = ENNReal.ofReal K_O * (ENNReal.ofReal (J x) * σ (f x) ^ (n : ℝ)) := by
            rw [ENNReal.ofReal_mul (zero_le_one.trans hK)]; ac_rfl
    calc ∫⁻ x in P i, (σ (f x) * ENNReal.ofReal ‖fderiv ℝ f x‖) ^ (n : ℝ)
        ≤ ∫⁻ x in P i, ENNReal.ofReal K_O * (ENNReal.ofReal (J x) * σ (f x) ^ (n : ℝ)) :=
          setLIntegral_mono' (hP_open i).measurableSet hpt
      _ = ENNReal.ofReal K_O * ∫⁻ x in P i, ENNReal.ofReal (J x) * σ (f x) ^ (n : ℝ) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal K_O * ∫⁻ y in f '' P i, σ y ^ (n : ℝ) := by
          rw [← lintegral_image_eq_lintegral_abs_det_fderiv_mul volume (hP_open i).measurableSet
            (fun x hx ↦ (hdf i x hx).hasFDerivWithinAt) (hbij.injOn.mono (hP_sub i))
            (fun y ↦ σ y ^ (n : ℝ))]
  calc ∫⁻ x in U_good, (σ (f x) * ENNReal.ofReal ‖fderiv ℝ f x‖) ^ (n : ℝ)
      = ∑' i, ∫⁻ x in P i, (σ (f x) * ENNReal.ofReal ‖fderiv ℝ f x‖) ^ (n : ℝ) :=
        lintegral_iUnion (fun i ↦ (hP_open i).measurableSet) hP_disj _
    _ ≤ ∑' i, ENNReal.ofReal K_O * ∫⁻ y in f '' P i, σ y ^ (n : ℝ) := tsum_le_tsum hterm
    _ = ENNReal.ofReal K_O * ∑' i, ∫⁻ y in f '' P i, σ y ^ (n : ℝ) := ENNReal.tsum_mul_left
    _ = ENNReal.ofReal K_O * ∫⁻ y in ⋃ i, f '' P i, σ y ^ (n : ℝ) := by
        rw [lintegral_iUnion hfP_meas hfP_disj]
    _ ≤ ENNReal.ofReal K_O * ∫⁻ y, σ y ^ (n : ℝ) :=
        mul_le_mul_of_nonneg_left (setLIntegral_le_lintegral _ _) zero_le

/-- **Piecewise $C^1$ analytic-to-geometric quasiconformality**: if $f : U \to V$ is a locally
Lipschitz bijection between open subsets of $\mathbb{R}^n$ ($n \ge 1$) with locally Lipschitz
inverse on $V$, and $U$ is covered up to a null set by countable pairwise-disjoint open sets
$P_i$ on which $f$ is $C^1$ with $H_O(df(x)) \le K$ and $H_I(df(x)) \le K$, then $f$ is
$K$-quasiconformal from $U$ onto $V$. -/
theorem isQuasiconformalMapOn_of_piecewiseContDiffOn {n : ℕ} (hn : 0 < n)
    {ι : Type*} [Countable ι]
    {U V : Set (EuclideanSpace ℝ (Fin n))} {P : ι → Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {df : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)}
    {K : ℝ} (hU : IsOpen U) (hV : IsOpen V) (hbij : Set.BijOn f U V)
    (hf_lip : LocallyLipschitzOn U f) (hg_lip : LocallyLipschitzOn V (Function.invFunOn f U))
    (hP_open : ∀ i, IsOpen (P i)) (hP_sub : ∀ i, P i ⊆ U)
    (hP_disj : Pairwise (Disjoint on P)) (hP_null : volume (U \ ⋃ i, P i) = 0)
    (hf_cd : ∀ i, ContDiffOn ℝ 1 f (P i))
    (hdf : ∀ i, ∀ x ∈ P i, HasFDerivAt f (df x : _ →L[ℝ] _) x)
    (hK : 1 ≤ K) (hdil : ∀ i, ∀ x ∈ P i, (df x).outerDilatation ≤ K ∧ (df x).innerDilatation ≤ K) :
    IsQuasiconformalMapOn K f U V := by
  let g := Function.invFunOn f U
  have hinv := hbij.invOn_invFunOn
  have hbij_g : BijOn g V U := hinv.symm.bijOn hbij.surjOn.mapsTo_invFunOn hbij.mapsTo
  let Q : ι → Set (EuclideanSpace ℝ (Fin n)) := fun i ↦ f '' P i
  have hQ_open : ∀ i, IsOpen (Q i) := fun i ↦ isOpen_iff_forall_mem_open.mpr fun y hy ↦ by
    obtain ⟨x, hx, rfl⟩ := hy
    have hcd : ContDiffAt ℝ 1 f x := (hf_cd i).contDiffAt ((hP_open i).mem_nhds hx)
    have hsfd : HasStrictFDerivAt f (df x : _ →L[ℝ] _) x :=
      hcd.hasStrictFDerivAt (hdf i x hx) one_ne_zero
    let loc := hsfd.localInverse f (df x) x
    have hloc_cont : ContinuousAt loc (f x) := (hsfd.to_localInverse).continuousAt
    have hloc_P : ∀ᶠ z in 𝓝 (f x), loc z ∈ P i :=
      hloc_cont.preimage_mem_nhds (by
        dsimp only [loc]; rw [hsfd.localInverse_apply_image]; exact (hP_open i).mem_nhds hx)
    have hloc_inv : ∀ᶠ z in 𝓝 (f x), f (loc z) = z := hsfd.eventually_right_inverse
    obtain ⟨W, hW_sub, hW_open, hfW⟩ := _root_.eventually_nhds_iff.mp (hloc_P.and hloc_inv)
    exact ⟨W, fun z hz ↦ ⟨loc z, (hW_sub z hz).1, (hW_sub z hz).2⟩, hW_open, hfW⟩
  have hQ_sub : ∀ i, Q i ⊆ V := fun i ↦ (hbij.mapsTo.mono_left (hP_sub i)).image_subset
  have hQ_disj : Pairwise (Disjoint on Q) := fun i j hij ↦
    Disjoint.image (hP_disj hij) hbij.injOn (hP_sub i) (hP_sub j)
  have hQ_null : volume (V \ ⋃ i, Q i) = 0 := by
    have heq : V \ ⋃ i, Q i = f '' (U \ ⋃ i, P i) := by
      ext y; constructor
      · rintro ⟨hyV, hynot⟩
        obtain ⟨x, hxU, rfl⟩ := hbij.surjOn hyV
        refine ⟨x, ⟨hxU, fun hxP ↦ ?_⟩, rfl⟩
        obtain ⟨i, hxi⟩ := mem_iUnion.mp hxP
        exact hynot (mem_iUnion.mpr ⟨i, x, hxi, rfl⟩)
      · rintro ⟨x, ⟨hxU, hxnot⟩, rfl⟩
        refine ⟨hbij.mapsTo hxU, fun hmem ↦ ?_⟩
        obtain ⟨i, x', hx', hfx⟩ := mem_iUnion.mp hmem
        have hxx : x' = x := hbij.injOn (hP_sub i hx') hxU hfx
        exact hxnot (mem_iUnion.mpr ⟨i, hxx ▸ hx'⟩)
    rw [heq]
    exact volume_image_eq_zero_of_locallyLipschitzOn hf_lip sdiff_subset hP_null
  have hg_reg : ∀ i, ∀ y ∈ Q i, ContDiffAt ℝ 1 g y ∧
      HasFDerivAt g ((df (g y)).symm : _ →L[ℝ] _) y := fun i y hy ↦ by
    have hyQ : y ∈ Q i := hy
    obtain ⟨x_pt, hx_pt, hfx_eq⟩ := hy
    let x := g y
    have hxU : x ∈ U := hbij.surjOn.mapsTo_invFunOn (hQ_sub i hyQ)
    have hfxy : f x = y := hinv.2 (hQ_sub i hyQ)
    have hx_eq : x = x_pt := hbij.injOn hxU (hP_sub i hx_pt) (hfxy.trans hfx_eq.symm)
    have hxP : x ∈ P i := hx_eq ▸ hx_pt
    have hcd : ContDiffAt ℝ 1 f x := (hf_cd i).contDiffAt ((hP_open i).mem_nhds hxP)
    have hsfd : HasStrictFDerivAt f (df x : _ →L[ℝ] _) x :=
      hcd.hasStrictFDerivAt (hdf i x hxP) one_ne_zero
    have hleft : ∀ᶠ z in 𝓝 x, g (f z) = z :=
      eventually_of_mem (hU.mem_nhds hxU) fun z hz ↦ hinv.1 hz
    have hev : g =ᶠ[𝓝 (f x)] hcd.localInverse (hdf i x hxP) one_ne_zero :=
      hsfd.localInverse_unique hleft
    have hcd_g : ContDiffAt ℝ 1 g y :=
      hfxy ▸ (hcd.to_localInverse (hdf i x hxP) one_ne_zero).congr_of_eventuallyEq hev
    have hfd_g : HasFDerivAt g ((df x).symm : _ →L[ℝ] _) y :=
      hfxy ▸ (hsfd.to_local_left_inverse hleft).hasFDerivAt
    exact ⟨hcd_g, hfd_g⟩
  have hg_cd : ∀ i, ContDiffOn ℝ 1 g (Q i) := fun i y hy ↦ (hg_reg i y hy).1.contDiffWithinAt
  refine ⟨hK, hU, hV, hbij, hf_lip.continuousOn, hg_lip.continuousOn, fun Γ hΓ ↦ ⟨?_, ?_⟩⟩
  · exact conformalModulusExt_le_mul_of_piecewiseContDiffOn hn hU hbij hf_lip hP_open hP_sub
      hP_disj hP_null hf_cd hdf hK (fun i x hx ↦ (hdil i x hx).1) hΓ
  · have hg_dil : ∀ i, ∀ y ∈ Q i, ((df (g y)).symm).outerDilatation ≤ K := fun i y hy ↦ by
      obtain ⟨x_pt, hx_pt, hfx_eq⟩ := hy
      have hxU : g y ∈ U := hbij.surjOn.mapsTo_invFunOn (hQ_sub i ⟨x_pt, hx_pt, hfx_eq⟩)
      have hx_eq : g y = x_pt := hbij.injOn hxU (hP_sub i hx_pt)
        ((hinv.2 (hQ_sub i ⟨x_pt, hx_pt, hfx_eq⟩)).trans hfx_eq.symm)
      rw [ContinuousLinearEquiv.outerDilatation_symm]
      exact (hdil i (g y) (hx_eq ▸ hx_pt)).2
    have hle := conformalModulusExt_le_mul_of_piecewiseContDiffOn hn hV hbij_g hg_lip hQ_open hQ_sub
      hQ_disj hQ_null hg_cd (fun i y hy ↦ (hg_reg i y hy).2) hK hg_dil
      (hΓ.pushforward hbij.mapsTo)
    have hgf : EqOn (g ∘ f) id U := fun x hx ↦ hinv.1 hx
    have hcongr : conformalModulusExt n (pushforwardCurveFamily g (pushforwardCurveFamily f Γ)) =
        conformalModulusExt n Γ := by
      rw [← pushforwardCurveFamily_comp, conformalModulusExt_pushforward_congr hgf hΓ,
        pushforwardCurveFamily_id]
    rwa [hcongr] at hle

/-- Nontrivial piecewise-affine positive witness on $\mathbb{R}^2$: the continuous piecewise-linear
stretch sending $(x_0, x_1)$ to $(2 x_0, x_1)$ for $x_0 \ge 0$ and $(x_0, x_1)$ for $x_0 < 0$ is
$2$-quasiconformal on $\mathbb{R}^2$ without being globally differentiable along $\{x_0 = 0\}$. -/
theorem exists_isQuasiconformalMapOn_piecewise_plane :
    ∃ f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
      ¬ DifferentiableAt ℝ f 0 ∧ IsQuasiconformalMapOn 2 f univ univ := by
  let E := EuclideanSpace ℝ (Fin 2)
  let e₀ : E ≃L[ℝ] E := ContinuousLinearEquiv.planarStretchEquiv 2 zero_lt_two
  let e₁ : E ≃L[ℝ] E := ContinuousLinearEquiv.refl ℝ E
  let f : E → E := fun x ↦ if 0 ≤ x 0 then e₀ x else e₁ x
  let S : Bool → Set E := fun b ↦ if b then {x | 0 ≤ x 0} else {x | x 0 ≤ 0}
  let P : Bool → Set E := fun b ↦ if b then {x | 0 < x 0} else {x | x 0 < 0}
  let df : E → E ≃L[ℝ] E := fun x ↦ if 0 < x 0 then e₀ else e₁
  have he₀0 : ∀ v : E, (e₀ v) 0 = 2 * v 0 := fun v ↦ by
    dsimp only [e₀]
    rw [ContinuousLinearEquiv.planarStretchEquiv_apply]; rfl
  have he₀0_symm : ∀ v : E, (e₀.symm v) 0 = 2⁻¹ * v 0 := fun v ↦ by
    dsimp only [e₀]
    rw [ContinuousLinearEquiv.planarStretchEquiv_symm_apply]; rfl
  have heq0 : ∀ v : E, v 0 = 0 → e₀ v = e₁ v := fun v hv ↦ PiLp.ext fun i ↦ by
    fin_cases i
    · dsimp only [e₀, e₁]
      rw [ContinuousLinearEquiv.planarStretchEquiv_apply, ContinuousLinearEquiv.refl_apply]
      change ![2, 1] 0 * v 0 = v 0; simp [hv]
    · dsimp only [e₀, e₁]
      rw [ContinuousLinearEquiv.planarStretchEquiv_apply, ContinuousLinearEquiv.refl_apply]
      change ![2, 1] 1 * v 1 = v 1; simp
  have heq0_symm : ∀ v : E, v 0 = 0 → e₀.symm v = e₁.symm v := fun v hv ↦ PiLp.ext fun i ↦ by
    fin_cases i
    · dsimp only [e₀, e₁]
      rw [ContinuousLinearEquiv.planarStretchEquiv_symm_apply, ContinuousLinearEquiv.refl_symm,
        ContinuousLinearEquiv.refl_apply]
      change (![2, 1] 0)⁻¹ * v 0 = v 0; simp [hv]
    · dsimp only [e₀, e₁]
      rw [ContinuousLinearEquiv.planarStretchEquiv_symm_apply, ContinuousLinearEquiv.refl_symm,
        ContinuousLinearEquiv.refl_apply]
      change (![2, 1] 1)⁻¹ * v 1 = v 1; simp
  have hS_closed : ∀ b, IsClosed (S b) := fun b ↦ by
    cases b <;> [exact isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous continuous_const;
      exact isClosed_le continuous_const (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous]
  have hf_S : ∀ b, EqOn f (if b then (e₀ : E → E) else (e₁ : E → E)) (S b) := by
    intro b x hx; cases b
    · change x 0 ≤ 0 at hx
      change (if 0 ≤ x 0 then e₀ x else e₁ x) = e₁ x
      by_cases h0 : 0 ≤ x 0
      · simp only [h0, ↓reduceIte]
        exact heq0 x (le_antisymm hx h0)
      · simp only [h0, ↓reduceIte]
    · change 0 ≤ x 0 at hx
      change (if 0 ≤ x 0 then e₀ x else e₁ x) = e₀ x
      simp only [hx, ↓reduceIte]
  have hf_cont : Continuous f := by
    rw [← continuousOn_univ]
    refine ContinuousOn.if ?_ (e₀.continuous.continuousOn) (e₁.continuous.continuousOn)
    intro x hx
    have hmem : x ∈ frontier {x : E | 0 ≤ x 0} := hx.2
    have hx0 : x 0 = 0 := by
      have hc : IsClosed {x : E | 0 ≤ x 0} := hS_closed true
      have ho : IsOpen {x : E | 0 < x 0} :=
        isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous
      have hsub : {x : E | 0 < x 0} ⊆ interior {x : E | 0 ≤ x 0} :=
        interior_maximal (fun _ (h : 0 < _) ↦ h.le) ho
      have hx1 : 0 ≤ x 0 := show x ∈ {x : E | 0 ≤ x 0} from hc.closure_eq ▸ hmem.1
      have hx2 : ¬ 0 < x 0 := fun h ↦ hmem.2 (hsub h)
      exact le_antisymm (not_lt.mp hx2) hx1
    exact heq0 x hx0
  have hf_lip : LocallyLipschitzOn univ f := by
    refine locallyLipschitzOn_of_locallyFinite_closed_lipschitzOnWith isOpen_univ
      (fun x _ ↦ mem_iUnion.mpr <| (le_total 0 (x 0)).elim
        (fun h ↦ ⟨true, h⟩) fun h ↦ ⟨false, h⟩)
      hS_closed (fun _ _ ↦ ⟨univ, Filter.univ_mem, Set.toFinite _⟩) hf_cont.continuousOn ?_
    intro b; cases b
    · refine ⟨‖(e₁ : E →L[ℝ] E)‖₊, fun x hx y hy ↦ ?_⟩
      rw [hf_S false hx.1, hf_S false hy.1]
      exact (e₁ : E →L[ℝ] E).lipschitzWith.edist_le_mul x y
    · refine ⟨‖(e₀ : E →L[ℝ] E)‖₊, fun x hx y hy ↦ ?_⟩
      rw [hf_S true hx.1, hf_S true hy.1]
      exact (e₀ : E →L[ℝ] E).lipschitzWith.edist_le_mul x y
  let g_inv : E → E := fun y ↦ if 0 ≤ y 0 then e₀.symm y else e₁.symm y
  have hleft : ∀ x : E, g_inv (f x) = x := fun x ↦ by
    by_cases hx : 0 ≤ x 0
    · have hf_val : f x = e₀ x := by simp only [f, hx, ↓reduceIte]
      have hfx : 0 ≤ (e₀ x) 0 := by rw [he₀0]; positivity
      rw [hf_val]; simp only [g_inv, hfx, ↓reduceIte, e₀.symm_apply_apply]
    · have hf_val : f x = e₁ x := by simp only [f, hx, ↓reduceIte]
      have hfx : ¬ 0 ≤ (e₁ x) 0 := hx
      rw [hf_val]; simp only [g_inv, hfx, ↓reduceIte, e₁.symm_apply_apply]
  have hright : ∀ y : E, f (g_inv y) = y := fun y ↦ by
    by_cases hy : 0 ≤ y 0
    · have hg_val : g_inv y = e₀.symm y := by simp only [g_inv, hy, ↓reduceIte]
      have hgy : 0 ≤ (e₀.symm y) 0 := by rw [he₀0_symm]; positivity
      rw [hg_val]; simp only [f, hgy, ↓reduceIte, e₀.apply_symm_apply]
    · have hg_val : g_inv y = e₁.symm y := by simp only [g_inv, hy, ↓reduceIte]
      have hgy : ¬ 0 ≤ (e₁.symm y) 0 := hy
      rw [hg_val]; simp only [f, hgy, ↓reduceIte, e₁.apply_symm_apply]
  have hbij : BijOn f univ univ :=
    ⟨mapsTo_univ _ _, fun x₁ _ x₂ _ h ↦ by simpa [hleft] using congrArg g_inv h,
      fun y _ ↦ ⟨g_inv y, trivial, hright y⟩⟩
  have hg_lip : LocallyLipschitzOn univ (Function.invFunOn f univ) := by
    have hg_eq : Function.invFunOn f univ = g_inv := funext fun y ↦
      hbij.injOn (hbij.surjOn.mapsTo_invFunOn trivial) trivial
        ((hbij.surjOn.rightInvOn_invFunOn trivial).trans (hright y).symm)
    rw [hg_eq]
    have hg_S : ∀ b, EqOn g_inv (if b then (e₀.symm : E → E) else (e₁.symm : E → E)) (S b) := by
      intro b y hy; cases b
      · change y 0 ≤ 0 at hy
        change (if 0 ≤ y 0 then e₀.symm y else e₁.symm y) = e₁.symm y
        by_cases h0 : 0 ≤ y 0
        · simp only [h0, ↓reduceIte]
          exact heq0_symm y (le_antisymm hy h0)
        · simp only [h0, ↓reduceIte]
      · change 0 ≤ y 0 at hy
        change (if 0 ≤ y 0 then e₀.symm y else e₁.symm y) = e₀.symm y
        simp only [hy, ↓reduceIte]
    refine locallyLipschitzOn_of_locallyFinite_closed_lipschitzOnWith isOpen_univ
      (fun y _ ↦ mem_iUnion.mpr <| (le_total 0 (y 0)).elim
        (fun h ↦ ⟨true, h⟩) fun h ↦ ⟨false, h⟩)
      hS_closed (fun _ _ ↦ ⟨univ, Filter.univ_mem, Set.toFinite _⟩) ?_ ?_
    · refine ContinuousOn.if ?_ (e₀.symm.continuous.continuousOn) (e₁.symm.continuous.continuousOn)
      intro y hy
      have hy0 : y 0 = 0 := by
        have hc : IsClosed {y : E | 0 ≤ y 0} := hS_closed true
        have ho : IsOpen {y : E | 0 < y 0} :=
          isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous
        have hsub : {y : E | 0 < y 0} ⊆ interior {y : E | 0 ≤ y 0} :=
          interior_maximal (fun _ (h : 0 < _) ↦ h.le) ho
        have hy1 : 0 ≤ y 0 := show y ∈ {y : E | 0 ≤ y 0} from hc.closure_eq ▸ hy.2.1
        exact le_antisymm (not_lt.mp fun h ↦ hy.2.2 (hsub h)) hy1
      exact heq0_symm y hy0
    · intro b; cases b
      · refine ⟨‖(e₁.symm : E →L[ℝ] E)‖₊, fun y hy z hz ↦ ?_⟩
        rw [hg_S false hy.1, hg_S false hz.1]
        exact (e₁.symm : E →L[ℝ] E).lipschitzWith.edist_le_mul y z
      · refine ⟨‖(e₀.symm : E →L[ℝ] E)‖₊, fun y hy z hz ↦ ?_⟩
        rw [hg_S true hy.1, hg_S true hz.1]
        exact (e₀.symm : E →L[ℝ] E).lipschitzWith.edist_le_mul y z
  have hP_open : ∀ b, IsOpen (P b) := fun b ↦ by
    cases b <;> [exact isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous continuous_const;
      exact isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous]
  have hP_null : volume (univ \ ⋃ b, P b) = 0 := by
    have hsub : univ \ ⋃ b, P b ⊆ {x : E | x 0 = 0} := fun x hx ↦ by
      have hx_not := hx.2
      simp only [mem_iUnion, Bool.exists_bool, P, Bool.false_eq_true, ↓reduceIte,
        mem_ofPred_eq, not_or, not_lt] at hx_not
      exact le_antisymm hx_not.2 hx_not.1
    let pr0 : E →ₗ[ℝ] ℝ := (EuclideanSpace.proj (𝕜 := ℝ) 0 : E →L[ℝ] ℝ).toLinearMap
    have hker : {x : E | x 0 = 0} = (LinearMap.ker pr0 : Set E) := by
      ext x; rfl
    have hne_top : LinearMap.ker pr0 ≠ ⊤ := fun htop ↦ by
      have h0 : pr0 (EuclideanSpace.single 0 1) = 0 :=
        LinearMap.mem_ker.mp (htop ▸ Submodule.mem_top)
      have h1 : (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0 = 1 := by simp
      change (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0 = 0 at h0
      exact one_ne_zero (h1.symm.trans h0)
    exact measure_mono_null hsub (hker ▸ Measure.addHaar_submodule volume _ hne_top)
  have hqc : IsQuasiconformalMapOn 2 f univ univ := by
    refine isQuasiconformalMapOn_of_piecewiseContDiffOn (df := df) Nat.two_pos
      isOpen_univ isOpen_univ hbij hf_lip hg_lip hP_open (fun _ ↦ subset_univ _)
      ?_ hP_null ?_ ?_ (by norm_num) ?_
    · intro b₁ b₂ hne; cases b₁ <;> cases b₂
      · exact absurd rfl hne
      · exact disjoint_left.mpr fun x h1 h2 ↦ by
          change x 0 < 0 at h1; change 0 < x 0 at h2; exact lt_asymm h1 h2
      · exact disjoint_left.mpr fun x h1 h2 ↦ by
          change 0 < x 0 at h1; change x 0 < 0 at h2; exact lt_asymm h2 h1
      · exact absurd rfl hne
    · intro b; cases b
      · refine e₁.contDiff.contDiffOn.congr fun x hx ↦ ?_
        change x 0 < 0 at hx
        exact hf_S false (le_of_lt hx)
      · refine e₀.contDiff.contDiffOn.congr fun x hx ↦ ?_
        change 0 < x 0 at hx
        exact hf_S true (le_of_lt hx)
    · intro b x hx; cases b
      · change x 0 < 0 at hx
        have hev : f =ᶠ[𝓝 x] (e₁ : E → E) :=
          eventually_of_mem ((hP_open false).mem_nhds hx) fun y hy ↦ by
            change y 0 < 0 at hy
            exact hf_S false (le_of_lt hy)
        have hdf_eq : df x = e₁ := by simp [df, not_lt_of_gt hx]
        exact hdf_eq ▸ e₁.hasFDerivAt.congr_of_eventuallyEq hev
      · change 0 < x 0 at hx
        have hev : f =ᶠ[𝓝 x] (e₀ : E → E) :=
          eventually_of_mem ((hP_open true).mem_nhds hx) fun y hy ↦ by
            change 0 < y 0 at hy
            exact hf_S true (le_of_lt hy)
        have hdf_eq : df x = e₀ := by simp [df, hx]
        exact hdf_eq ▸ e₀.hasFDerivAt.congr_of_eventuallyEq hev
    · intro b x hx; cases b
      · change x 0 < 0 at hx
        have hdf_eq : df x = e₁ := by simp [df, not_lt_of_gt hx]
        rw [hdf_eq]; dsimp only [e₁]
        rw [ContinuousLinearEquiv.outerDilatation_refl,
          ContinuousLinearEquiv.innerDilatation_refl]
        norm_num
      · change 0 < x 0 at hx
        have hdf_eq : df x = e₀ := by simp [df, hx]
        rw [hdf_eq]
        have hmax :=
          ContinuousLinearEquiv.maxDilatation_planarStretchEquiv (by norm_num : (1 : ℝ) ≤ 2)
        rw [ContinuousLinearEquiv.maxDilatation_def] at hmax
        exact ⟨le_max_left _ _ |>.trans_eq hmax, le_max_right _ _ |>.trans_eq hmax⟩
  refine ⟨f, fun hdiff ↦ ?_, hqc⟩
  let u : E := EuclideanSpace.single 0 1
  have hu0 : u 0 = 1 := by simp [u]
  have hu_deriv : HasDerivAt (fun t : ℝ ↦ t • u) u 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const u
  have h1 : HasDerivAt (fun t : ℝ ↦ f (t • u)) (fderiv ℝ f 0 u) 0 :=
    hdiff.hasFDerivAt.comp_hasDerivAt_of_eq 0 hu_deriv (by simp)
  have hd_dir : HasDerivAt (fun t : ℝ ↦ f (t • u) 0) ((fderiv ℝ f 0 u) 0) 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) 0 : E →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt 0 h1
  have hf_pos : ∀ t : ℝ, 0 ≤ t → f (t • u) 0 = 2 * t := fun t ht ↦ by
    have htu : 0 ≤ (t • u) 0 := by change 0 ≤ t * u 0; rw [hu0, mul_one]; exact ht
    change (if 0 ≤ (t • u) 0 then e₀ (t • u) else e₁ (t • u)) 0 = 2 * t
    simp only [htu, ↓reduceIte, he₀0]; change 2 * (t * u 0) = 2 * t; rw [hu0, mul_one]
  have hf_neg : ∀ t : ℝ, t < 0 → f (t • u) 0 = t := fun t ht ↦ by
    have htu : ¬ 0 ≤ (t • u) 0 := by change ¬ 0 ≤ t * u 0; rw [hu0, mul_one]; exact not_le_of_gt ht
    change (if 0 ≤ (t • u) 0 then e₀ (t • u) else e₁ (t • u)) 0 = t
    simp only [htu, ↓reduceIte]; change t * u 0 = t; rw [hu0, mul_one]
  have hpos_slope : HasDerivWithinAt (fun t : ℝ ↦ f (t • u) 0) 2 (Ici 0) 0 :=
    (((hasDerivAt_id (0 : ℝ)).const_mul 2).congr_deriv (mul_one 2)).hasDerivWithinAt.congr
      (fun t ht ↦ hf_pos t ht) (by simpa using hf_pos 0 le_rfl)
  have hneg_slope : HasDerivWithinAt (fun t : ℝ ↦ f (t • u) 0) 1 (Iic 0) 0 := by
    refine (hasDerivAt_id (0 : ℝ)).hasDerivWithinAt.congr (fun t ht ↦ ?_) ?_
    · rcases eq_or_lt_of_le ht with rfl | hlt
      · simpa using hf_pos 0 le_rfl
      · exact hf_neg t hlt
    · simpa using hf_pos 0 le_rfl
  have heq1 : (fderiv ℝ f 0 u) 0 = 2 :=
    UniqueDiffWithinAt.eq_deriv (Ici 0) (uniqueDiffWithinAt_Ici 0)
      hd_dir.hasDerivWithinAt hpos_slope
  have heq2 : (fderiv ℝ f 0 u) 0 = 1 :=
    UniqueDiffWithinAt.eq_deriv (Iic 0) (uniqueDiffWithinAt_Iic 0)
      hd_dir.hasDerivWithinAt hneg_slope
  linarith

end PiecewiseContDiff

end MeasureTheory

namespace Complex

open MeasureTheory Metric

/-- Under a continuous injective map $F$ on a set $U \subseteq \mathbb{C}$ containing
$\overline{B}(0, r')$ ($0 < r < r'$), every pushed-forward separating loop in $A_{r, r'}$ is a
separating loop in $F(A_{r, r'})$. -/
theorem pushforwardCurveFamily_annulusSeparatingCurves_subset {U : Set ℂ} {F : ℂ → ℂ}
    {r r' : ℝ} (hr : 0 < r) (hrr' : r < r') (hsub : closedBall (0 : ℂ) r' ⊆ U)
    (hF_cont : ContinuousOn F U) (hF_inj : InjOn F U) :
    Metric.pushforwardCurveFamily F (annulusSeparatingCurves (openAnnulusZero r r')) ⊆
      annulusSeparatingCurves (F '' openAnnulusZero r r') := by
  have hr' : 0 < r' := hr.trans hrr'
  rintro _ ⟨γ, hγ, rfl⟩
  have hγ' := isSeparatingLoopIn_iff.mp (mem_annulusSeparatingCurves_iff.mp hγ)
  let J := γ '' Icc 0 1
  have hJ : TauCeti.IsJordanCurve J := hγ.isJordanCurve_image
  have hJ_ball : J ⊆ ball (0 : ℂ) r' := by
    rintro _ ⟨t, ht, rfl⟩; exact mem_ball_zero_iff.mpr (hγ'.2.2.2.1 ht).2
  have henc_r' : TauCeti.JordanStrictlyEncloses J (sphere (0 : ℂ) r') := by
    rw [TauCeti.jordanStrictlyEncloses_iff, TauCeti.jordanInside_sphere 0 hr'.le]
    exact hJ_ball
  have hH_sub_ball : TauCeti.filledHull J ⊆ ball (0 : ℂ) r' := by
    have h := henc_r'.filledHull_subset_jordanInside hJ (TauCeti.isJordanCurve_sphere 0 hr')
    rwa [TauCeti.jordanInside_sphere 0 hr'.le] at h
  have hH_sub_U : TauCeti.filledHull J ⊆ U :=
    hH_sub_ball.trans (ball_subset_closedBall.trans hsub)
  have hJ_sub_U : J ⊆ U := (TauCeti.subset_filledHull).trans hH_sub_U
  have hI_sub_U : TauCeti.jordanInside J ⊆ U :=
    (TauCeti.jordanInside_subset_filledHull J).trans hH_sub_U
  have hFJ : TauCeti.IsJordanCurve (F '' J) :=
    hJ.image (hF_cont.mono hJ_sub_U) (hF_inj.mono hJ_sub_U)
  have hFI_open : IsOpen (F '' TauCeti.jordanInside J) :=
    isOpen_image_of_continuousOn_injOn hJ.isOpen_jordanInside
      (hF_cont.mono hI_sub_U) (hF_inj.mono hI_sub_U)
  have hFH_comp : IsCompact (F '' TauCeti.filledHull J) :=
    hJ.isCompact_filledHull.image_of_continuousOn (hF_cont.mono hH_sub_U)
  have hFI_cl : closure (F '' TauCeti.jordanInside J) = F '' TauCeti.filledHull J := by
    refine Subset.antisymm (closure_minimal
      (image_mono (TauCeti.jordanInside_subset_filledHull J)) hFH_comp.isClosed) ?_
    rw [← hJ.closure_jordanInside]
    exact (hJ.closure_jordanInside ▸ hF_cont.mono hH_sub_U).image_closure
  have hFI_fr : frontier (F '' TauCeti.jordanInside J) = F '' J := by
    rw [hFI_open.frontier_eq, hFI_cl,
      ← (hF_inj.mono hH_sub_U).image_sdiff_subset (TauCeti.jordanInside_subset_filledHull J),
      TauCeti.jordanInside_def, sdiff_sdiff_eq_self TauCeti.subset_filledHull]
  have hFI_eq : F '' TauCeti.jordanInside J = TauCeti.jordanInside (F '' J) := by
    have hFI_bdd : Bornology.IsBounded (F '' TauCeti.jordanInside J) :=
      hFH_comp.isBounded.subset (image_mono (TauCeti.jordanInside_subset_filledHull J))
    have heq := TauCeti.IsJordanCurve.eq_filledHull_sdiff_of_isOpen_of_isBounded
      (hFI_fr ▸ hFJ) hFI_open hFI_bdd
    rwa [hFI_fr, ← TauCeti.jordanInside_def] at heq
  obtain ⟨hJ₁, hI₁, hH₁⟩ := image_ball_and_closedBall_eq_jordanInside_and_filledHull hr
    ((closedBall_subset_closedBall hrr'.le).trans hsub) hF_cont hF_inj
  obtain ⟨hJ₂, hI₂, -⟩ :=
    image_ball_and_closedBall_eq_jordanInside_and_filledHull hr' hsub hF_cont hF_inj
  have hA : F '' openAnnulusZero r r' =
      TauCeti.jordanAnnulus (F '' sphere 0 r) (F '' sphere 0 r') := by
    rw [TauCeti.jordanAnnulus_def, ← hI₂, ← hH₁, openAnnulusZero_eq_ball_sdiff_closedBall]
    exact (hF_inj.mono (ball_subset_closedBall.trans hsub)).image_sdiff_subset
      (closedBall_subset_ball hrr')
  have henc_A : TauCeti.JordanStrictlyEncloses (F '' sphere 0 r) (F '' sphere 0 r') := by
    rw [TauCeti.jordanStrictlyEncloses_iff, ← hI₂]
    exact image_mono fun z hz ↦
      mem_ball_zero_iff.mpr ((mem_sphere_zero_iff_norm.mp hz).trans_lt hrr')
  have hB₁_in_J : closedBall (0 : ℂ) r ⊆ TauCeti.jordanInside J := by
    rw [← TauCeti.filledHull_sphere 0 hr.le]
    refine hγ'.2.2.2.2 (sphere 0 r) (sphere 0 r')
      (TauCeti.isJordanCurve_sphere 0 hr) (TauCeti.isJordanCurve_sphere 0 hr') ?_ ?_
    · rw [TauCeti.jordanStrictlyEncloses_iff, TauCeti.jordanInside_sphere 0 hr'.le]
      exact fun z hz ↦ mem_ball_zero_iff.mpr ((mem_sphere_zero_iff_norm.mp hz).trans_lt hrr')
    · rw [TauCeti.jordanAnnulus_sphere 0 hr.le hr'.le, openAnnulusZero_eq_ball_sdiff_closedBall]
  rw [mem_annulusSeparatingCurves_iff, hA]
  have hγ_maps_U : MapsTo γ (Icc 0 1) U := fun t ht ↦ hsub <|
    mem_closedBall_zero_iff.mpr (openAnnulusZero_subset_closedAnnulusZero r r' (hγ'.2.2.2.1 ht)).2
  refine isSeparatingLoopIn_of_jordanAnnulus hJ₁ hJ₂ henc_A
    (hF_cont.comp hγ'.1 hγ_maps_U) (congrArg F hγ'.2.1)
    (hF_inj.comp hγ'.2.2.1 (hγ_maps_U.mono_left Ico_subset_Icc_self))
    (hA ▸ fun t ht ↦ mem_image_of_mem F (hγ'.2.2.2.1 ht)) ?_
  rw [image_comp, ← hH₁, ← hFI_eq]
  exact image_mono hB₁_in_J

end Complex

namespace MeasureTheory

open Metric

/-- Transport of `MeasureTheory.conformalModulusExt 2` under `Complex.orthonormalBasisOneI.repr`.
-/
theorem conformalModulusExt_pushforward_orthonormalBasisOneI (Γ : Set (ℝ → ℂ)) :
    conformalModulusExt 2
        (Metric.pushforwardCurveFamily (Complex.orthonormalBasisOneI.repr : ℂ → _) Γ) =
      curvePModulus volume 2 Γ := by
  let ι : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) := Complex.orthonormalBasisOneI.repr
  have hmp : MeasurePreserving ι volume volume :=
    Complex.orthonormalBasisOneI.measurePreserving_repr
  have hmp_symm : MeasurePreserving ι.symm volume volume :=
    Complex.orthonormalBasisOneI.measurePreserving_repr_symm
  rw [conformalModulusExt_def, conformalPModulusExt_def, Nat.cast_two, curvePModulus_def,
    curvePModulus_def]
  refine le_antisymm ?_ ?_
  · refine le_sInf ?_; rintro _ ⟨ρ, ⟨hρ_meas, hρ_adm⟩, rfl⟩
    let ρ' : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞ := ρ ∘ ι.symm
    have hρ'_meas : Measurable ρ' := hρ_meas.comp ι.symm.continuous.measurable
    have hρ'_adm : ρ' ∈ admissibleDensities (Metric.pushforwardCurveFamily ι Γ) := by
      refine ⟨hρ'_meas, ?_⟩
      rintro _ ⟨γ, hγ, rfl⟩ hrect
      have hγ_rect : Metric.IsRectifiableCurve γ :=
        ⟨ι.symm.continuous.comp_continuousOn hrect.1 |>.congr (fun t _ ↦ by simp), by
          have h := ι.symm.lipschitzWith.comp_boundedVariationOn hrect.2
          simpa [Function.comp_def] using h⟩
      have heq_l : curveELIntegral ρ' (ι ∘ γ) = curveELIntegral ρ γ := by
        have hnp : EqOn (ι ∘ naturalParameterization γ (Icc 0 1) 0)
            (naturalParameterization (ι ∘ γ) (Icc 0 1) 0)
            (Icc 0 (eVariationOn (ι ∘ γ) (Icc 0 1)).toReal) :=
          hrect.eqOn_naturalParameterization fun t ht ↦ by
            have hev : eVariationOn (ι ∘ γ) (Icc 0 1 ∩ Icc 0 t) =
                eVariationOn γ (Icc 0 1 ∩ Icc 0 t) := by
              simp only [eVariationOn, Function.comp_apply, ι.isometry.edist_eq]
            have hv : variationOnFromTo (ι ∘ γ) (Icc 0 1) 0 t =
                variationOnFromTo γ (Icc 0 1) 0 t := by
              rw [variationOnFromTo.eq_of_le _ _ ht.1, variationOnFromTo.eq_of_le _ _ ht.1, hev]
            change ι (naturalParameterization γ (Icc 0 1) 0
              (variationOnFromTo (ι ∘ γ) (Icc 0 1) 0 t)) = ι (γ t)
            rw [hv, hγ_rect.naturalParameterization_variationOnFromTo ht]
        have hev1 : eVariationOn (ι ∘ γ) (Icc 0 1) = eVariationOn γ (Icc 0 1) := by
          simp only [eVariationOn, Function.comp_apply, ι.isometry.edist_eq]
        rw [hrect.curveELIntegral_eq, hγ_rect.curveELIntegral_eq, hev1]
        exact setLIntegral_congr_fun measurableSet_Icc fun s hs ↦ by
          dsimp only [ρ']
          rw [← hnp (hev1 ▸ hs), Function.comp_apply, Function.comp_apply, ι.symm_apply_apply]
      rw [heq_l]
      exact hρ_adm γ hγ hγ_rect
    refine (sInf_le (mem_image_of_mem _ hρ'_adm)).trans_eq ?_
    exact (hmp.lintegral_comp (f := fun y ↦ ρ' y ^ (2 : ℝ))
      (hρ'_meas.pow_const 2)).symm.trans <| lintegral_congr fun z ↦ by
        simp [ρ']
  · refine le_sInf ?_; rintro _ ⟨ρ', ⟨hρ'_meas, hρ'_adm⟩, rfl⟩
    let ρ : ℂ → ℝ≥0∞ := ρ' ∘ ι
    have hρ_meas : Measurable ρ := hρ'_meas.comp ι.continuous.measurable
    have hρ_adm : ρ ∈ admissibleDensities Γ := by
      refine ⟨hρ_meas, fun γ hγ hγ_rect ↦ ?_⟩
      have hrect : Metric.IsRectifiableCurve (ι ∘ γ) :=
        ⟨ι.continuous.comp_continuousOn hγ_rect.1,
          ι.lipschitzWith.comp_boundedVariationOn hγ_rect.2⟩
      have heq_l : curveELIntegral ρ γ = curveELIntegral ρ' (ι ∘ γ) := by
        have hnp : EqOn (ι ∘ naturalParameterization γ (Icc 0 1) 0)
            (naturalParameterization (ι ∘ γ) (Icc 0 1) 0)
            (Icc 0 (eVariationOn (ι ∘ γ) (Icc 0 1)).toReal) :=
          hrect.eqOn_naturalParameterization fun t ht ↦ by
            have hev : eVariationOn (ι ∘ γ) (Icc 0 1 ∩ Icc 0 t) =
                eVariationOn γ (Icc 0 1 ∩ Icc 0 t) := by
              simp only [eVariationOn, Function.comp_apply, ι.isometry.edist_eq]
            have hv : variationOnFromTo (ι ∘ γ) (Icc 0 1) 0 t =
                variationOnFromTo γ (Icc 0 1) 0 t := by
              rw [variationOnFromTo.eq_of_le _ _ ht.1, variationOnFromTo.eq_of_le _ _ ht.1, hev]
            change ι (naturalParameterization γ (Icc 0 1) 0
              (variationOnFromTo (ι ∘ γ) (Icc 0 1) 0 t)) = ι (γ t)
            rw [hv, hγ_rect.naturalParameterization_variationOnFromTo ht]
        have hev1 : eVariationOn (ι ∘ γ) (Icc 0 1) = eVariationOn γ (Icc 0 1) := by
          simp only [eVariationOn, Function.comp_apply, ι.isometry.edist_eq]
        rw [hrect.curveELIntegral_eq, hγ_rect.curveELIntegral_eq, hev1]
        exact (setLIntegral_congr_fun measurableSet_Icc fun s hs ↦ by
          dsimp only [ρ]
          rw [← hnp (hev1 ▸ hs), Function.comp_apply, Function.comp_apply]).symm
      rw [heq_l]
      exact hρ'_adm (ι ∘ γ) (Metric.mem_pushforwardCurveFamily_iff.mpr ⟨γ, hγ, rfl⟩) hrect
    refine (sInf_le (mem_image_of_mem _ hρ_adm)).trans_eq ?_
    exact (hmp_symm.lintegral_comp (f := fun z ↦ ρ z ^ (2 : ℝ))
      (hρ_meas.pow_const 2)).symm.trans <| lintegral_congr fun y ↦ by
        simp [ρ]

private lemma isQuasiconformalMapOn_add_right {n : ℕ} (hn : 0 < n)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    IsQuasiconformalMapOn 1 (fun x ↦ x + x₀) univ univ := by
  have heq : EqOn (fun x ↦ x₀ + (1 : ℝ) • (LinearIsometryEquiv.refl ℝ _) x)
      (fun x ↦ x + x₀) univ := fun x _ ↦ by simp [add_comm]
  exact (isQuasiconformalMapOn_similarity hn x₀ one_ne_zero
    (LinearIsometryEquiv.refl ℝ _)).congr heq

private lemma isQuasiconformalMapOn_scale_sub_ball {n : ℕ} (hn : 0 < n)
    (c : EuclideanSpace ℝ (Fin n)) {R : ℝ} (hR : 0 < R) :
    IsQuasiconformalMapOn 1 (fun y ↦ (R⁻¹ : ℝ) • (y - c)) (ball c R) (ball 0 1) := by
  let T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun y ↦ (R⁻¹ : ℝ) • (y - c)
  have heq : EqOn (fun y ↦ (-(R⁻¹ : ℝ) • c) + (R⁻¹ : ℝ) • (LinearIsometryEquiv.refl ℝ _) y)
      T univ := fun y _ ↦ by
    simp only [T, LinearIsometryEquiv.coe_refl, id_eq]
    rw [neg_smul, ← smul_neg, ← smul_add, add_comm, ← sub_eq_add_neg]
  have hT_univ : IsQuasiconformalMapOn 1 T univ univ :=
    (isQuasiconformalMapOn_similarity hn (-(R⁻¹ : ℝ) • c) (inv_ne_zero hR.ne')
      (LinearIsometryEquiv.refl ℝ _)).congr heq
  have hT_img : T '' ball c R = ball (0 : EuclideanSpace ℝ (Fin n)) 1 := by
    ext y; constructor
    · rintro ⟨w, hw, rfl⟩
      rw [mem_ball_zero_iff]
      simp only [T, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le)]
      rw [← dist_eq_norm, inv_mul_lt_iff₀ hR, mul_one]
      exact mem_ball.mp hw
    · intro hy
      refine ⟨c + R • y, mem_ball.mpr ?_, ?_⟩
      · rw [dist_self_add_left, norm_smul, Real.norm_of_nonneg hR.le]
        exact (mul_lt_iff_lt_one_right hR).mpr (mem_ball_zero_iff.mp hy)
      · simp [T, smul_smul, hR.ne']
  exact hT_img ▸ hT_univ.restrict_open (subset_univ _) isOpen_ball

/-- **Plane–disk $K$-quasiconformal obstruction**: for every $K \in \mathbb{R}$, center
$c \in \mathbb{R}^2$, and radius $R > 0$, there is no $K$-quasiconformal mapping from
$\mathbb{R}^2$ onto the open disk $B(c, R) \subseteq \mathbb{R}^2$. -/
theorem not_exists_isQuasiconformalMapOn_univ_ball (K : ℝ)
    (c : EuclideanSpace ℝ (Fin 2)) {R : ℝ} (hR : 0 < R)
    (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    ¬ IsQuasiconformalMapOn K f univ (ball c R) := by
  intro hf
  let x₀ : EuclideanSpace ℝ (Fin 2) := Function.invFunOn f univ c
  have hbij_f := hf.2.2.2.1
  have hfx₀ : f x₀ = c := hbij_f.surjOn.rightInvOn_invFunOn (mem_ball_self hR)
  have hT_dom := isQuasiconformalMapOn_add_right Nat.two_pos x₀
  have hT_cod := isQuasiconformalMapOn_scale_sub_ball Nat.two_pos c hR
  let G : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    ((fun y ↦ (R⁻¹ : ℝ) • (y - c)) ∘ f) ∘ (fun x ↦ x + x₀)
  have hG_qc : IsQuasiconformalMapOn K G univ (ball 0 1) := by
    have hG_qc' : IsQuasiconformalMapOn (1 * (K * 1)) G univ (ball 0 1) :=
      hT_dom.comp (hf.comp hT_cod)
    rwa [one_mul, mul_one] at hG_qc'
  have hG0 : G 0 = 0 := by
    dsimp only [G, Function.comp_apply]
    rw [zero_add, hfx₀, sub_self, smul_zero]
  let ι : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) := Complex.orthonormalBasisOneI.repr
  let F : ℂ → ℂ := ι.symm ∘ G ∘ ι
  have hF0 : F 0 = 0 := by
    dsimp only [F, Function.comp_apply]
    rw [map_zero, hG0, map_zero]
  have hbij_G := hG_qc.2.2.2.1
  have hF_bij : BijOn F univ (ball (0 : ℂ) 1) := by
    refine ⟨fun z _ ↦ ?_, fun z₁ _ z₂ _ h ↦ ?_, fun w hw ↦ ?_⟩
    · have hmem : G (ι z) ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := hbij_G.mapsTo trivial
      rw [mem_ball_zero_iff] at hmem ⊢
      dsimp only [F, Function.comp_apply]
      rwa [ι.symm.norm_map]
    · have h' := congrArg ι h
      dsimp only [F, Function.comp_apply] at h'
      rw [ι.apply_symm_apply, ι.apply_symm_apply] at h'
      exact ι.injective (hbij_G.injOn trivial trivial h')
    · have hwE : ι w ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
        rw [mem_ball_zero_iff] at hw ⊢; rwa [ι.norm_map]
      obtain ⟨x, -, hfx⟩ := hbij_G.surjOn hwE
      refine ⟨ι.symm x, trivial, ?_⟩
      dsimp only [F, Function.comp_apply]
      rw [ι.apply_symm_apply, hfx, ι.symm_apply_apply]
  have hF_cont : ContinuousOn F univ :=
    ι.symm.continuous.continuousOn.comp
      (hG_qc.2.2.2.2.1.comp ι.continuous.continuousOn (mapsTo_univ _ _))
      (mapsTo_univ _ _)
  have hF_open : IsOpen (F '' ball (0 : ℂ) 1) :=
    isOpen_image_of_continuousOn_injOn isOpen_ball (hF_cont.mono (subset_univ _))
      (hF_bij.injOn.mono (subset_univ _))
  obtain ⟨δ', hδ', hδ'_ball⟩ := Metric.isOpen_iff.mp hF_open 0 ⟨0, mem_ball_self zero_lt_one, hF0⟩
  let δ := min (δ' / 2) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hδ') (by norm_num)
  have hδ_lt2 : δ < 2 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hδ_closed_sub : closedBall (0 : ℂ) δ ⊆ F '' ball (0 : ℂ) 1 := fun w hw ↦
    hδ'_ball (mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hw).trans_lt
      (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ'))))
  have hK1 : 1 ≤ K := hG_qc.1
  have hK_pos : 0 < K := zero_lt_one.trans_le hK1
  let R_ann := max 2 ((2 / δ) ^ K + 1)
  have hR_gt1 : 1 < R_ann := lt_of_lt_of_le one_lt_two (le_max_left _ _)
  let Γ_C := Complex.annulusSeparatingCurves (Complex.openAnnulusZero 1 R_ann)
  let Γ_E := Metric.pushforwardCurveFamily (ι : ℂ → EuclideanSpace ℝ (Fin 2)) Γ_C
  have hsupp : Metric.IsCurveFamilySupportedIn univ Γ_E := Metric.isCurveFamilySupportedIn_univ _
  have hmod_qc := (hG_qc.2.2.2.2.2.2 Γ_E hsupp).1
  have hmod_lhs : conformalModulusExt 2 Γ_E =
      Complex.annulusModulusExt (Complex.openAnnulusZero 1 R_ann) := by
    rw [conformalModulusExt_pushforward_orthonormalBasisOneI, Complex.annulusModulusExt_def]
  have hpush_eq : Metric.pushforwardCurveFamily G Γ_E =
      Metric.pushforwardCurveFamily (ι : ℂ → EuclideanSpace ℝ (Fin 2))
        (Metric.pushforwardCurveFamily F Γ_C) := by
    rw [← Metric.pushforwardCurveFamily_comp, ← Metric.pushforwardCurveFamily_comp]
    congr 1; ext z; dsimp only [F, Function.comp_apply]; rw [ι.apply_symm_apply]
  have hmod_rhs : conformalModulusExt 2 (Metric.pushforwardCurveFamily G Γ_E) ≤
      Complex.annulusModulusExt (Complex.openAnnulusZero δ 2) := by
    rw [hpush_eq, conformalModulusExt_pushforward_orthonormalBasisOneI]
    have hsub_fam : Metric.pushforwardCurveFamily F Γ_C ⊆
        Complex.annulusSeparatingCurves (F '' Complex.openAnnulusZero 1 R_ann) :=
      Complex.pushforwardCurveFamily_annulusSeparatingCurves_subset zero_lt_one hR_gt1
        (subset_univ _) hF_cont hF_bij.injOn
    have hsub_ann : F '' Complex.openAnnulusZero 1 R_ann ⊆ Complex.openAnnulusZero δ 2 := by
      rintro w ⟨z, hz, rfl⟩
      have hw_lt : ‖F z‖ < 2 :=
        (mem_ball_zero_iff.mp (hF_bij.mapsTo trivial)).trans one_lt_two
      have hw_gt : δ < ‖F z‖ := by
        by_contra hle
        push Not at hle
        obtain ⟨u, hu, hFu⟩ := hδ_closed_sub (mem_closedBall_zero_iff.mpr hle)
        have heq : u = z := hF_bij.injOn trivial trivial hFu
        exact hz.1.not_gt (mem_ball_zero_iff.mp (heq ▸ hu))
      exact ⟨hw_gt, hw_lt⟩
    have hsep_img : Complex.AnnulusSeparatesZeroInf (F '' Complex.openAnnulusZero 1 R_ann) :=
      Complex.annulusSeparatesZeroInf_image_openAnnulusZero_of_continuousOn_injOn zero_lt_one
        hR_gt1 isOpen_univ (subset_univ _) hF_cont hF_bij.injOn hF0
    have hsep_big : Complex.AnnulusSeparatesZeroInf (Complex.openAnnulusZero δ 2) :=
      Complex.annulusSeparatesZeroInf_openAnnulusZero hδ_pos hδ_lt2
    exact (curvePModulus_mono volume 2 hsub_fam).trans
      (Complex.annulusModulusExt_mono hsub_ann hsep_img hsep_big)
  have hineq := hmod_lhs ▸ hmod_qc.trans (mul_le_mul_of_nonneg_left hmod_rhs zero_le)
  rw [Complex.annulusModulusExt_openAnnulusZero zero_lt_one hR_gt1,
    Complex.annulusModulusExt_openAnnulusZero hδ_pos hδ_lt2,
    ← ENNReal.ofReal_mul hK_pos.le] at hineq
  have hlog2_nn : 0 ≤ K * ((1 / (2 * Real.pi)) * Real.log (2 / δ)) :=
    mul_nonneg hK_pos.le (mul_nonneg (by positivity)
      (Real.log_nonneg ((one_le_div hδ_pos).mpr hδ_lt2.le)))
  have hreal := (ENNReal.ofReal_le_ofReal_iff hlog2_nn).mp hineq
  have hlog_le : Real.log R_ann ≤ K * Real.log (2 / δ) := by
    have hpi : 0 < 1 / (2 * Real.pi) := by positivity
    rw [div_one] at hreal
    have hclear : (1 / (2 * Real.pi)) * Real.log R_ann ≤
        (1 / (2 * Real.pi)) * (K * Real.log (2 / δ)) := by linarith
    exact le_of_mul_le_mul_left hclear hpi
  rw [← Real.log_rpow (div_pos two_pos hδ_pos)] at hlog_le
  have hpow_ge := (Real.log_le_log_iff (zero_lt_one.trans hR_gt1)
    (Real.rpow_pos_of_pos (div_pos two_pos hδ_pos) K)).mp hlog_le
  have hR_gt : (2 / δ) ^ K < R_ann := lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
  exact hpow_ge.not_gt hR_gt

/-- **Plane–disk quasiconformal obstruction**: there is no quasiconformal mapping from
$\mathbb{R}^2$ onto an open Euclidean disk $B(c, R) \subseteq \mathbb{R}^2$ ($R > 0$). -/
theorem not_isQuasiconformalOn_univ_ball (c : EuclideanSpace ℝ (Fin 2)) {R : ℝ} (hR : 0 < R)
    (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    ¬ IsQuasiconformalOn f univ (ball c R) :=
  fun ⟨K, hK⟩ ↦ not_exists_isQuasiconformalMapOn_univ_ball K c hR f hK

/-- **Disk–plane $K$-quasiconformal obstruction**: for every $K \in \mathbb{R}$, center
$c \in \mathbb{R}^2$, and radius $R > 0$, there is no $K$-quasiconformal mapping from an open
Euclidean disk $B(c, R) \subseteq \mathbb{R}^2$ onto $\mathbb{R}^2$. -/
theorem not_exists_isQuasiconformalMapOn_ball_univ (K : ℝ)
    (c : EuclideanSpace ℝ (Fin 2)) {R : ℝ} (hR : 0 < R)
    (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    ¬ IsQuasiconformalMapOn K f (ball c R) univ :=
  fun hf ↦ not_exists_isQuasiconformalMapOn_univ_ball K c hR (Function.invFunOn f (ball c R))
    hf.invFunOn

/-- **Disk–plane quasiconformal obstruction**: there is no quasiconformal mapping from an open
Euclidean disk $B(c, R) \subseteq \mathbb{R}^2$ ($R > 0$) onto $\mathbb{R}^2$. -/
theorem not_isQuasiconformalOn_ball_univ (c : EuclideanSpace ℝ (Fin 2)) {R : ℝ} (hR : 0 < R)
    (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    ¬ IsQuasiconformalOn f (ball c R) univ :=
  fun ⟨K, hK⟩ ↦ not_exists_isQuasiconformalMapOn_ball_univ K c hR f hK

end MeasureTheory
