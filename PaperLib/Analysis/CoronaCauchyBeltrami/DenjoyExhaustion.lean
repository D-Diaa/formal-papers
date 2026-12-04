module

public import PaperLib.Analysis.CoronaCauchyBeltrami.CoronaAlgebra.Basic
public import PaperLib.Analysis.Complex.PoissonKernelUHP
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic

import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Analysis.Complex.Conformal.Montel.Basic

/-!
# Hilbert Skew-Symmetry, Smooth-Orthogonal Constants, $L^1$ Dual Representation, and Exhaustion

This module provides four self-contained analytic helpers used in the Denjoy corona assembly:

1. `Complex.Denjoy.integral_mul_riesz1D`: bilinear skew-symmetry of the 1D Riesz (Hilbert)
   transform `hilbertTransform1D` on $L^2(\mathbb{R}, \mathbb{C})$.
2. `Complex.Denjoy.exists_const_of_integral_contDiff_zero`: any $w \in L^1(E)$ orthogonal to all
   mean-zero $C_c^\infty(\mathrm{int}(E), \mathbb{R})$ test functions is a.e. constant on $E$
   (when $E \subseteq \mathbb{R}$ is compact with $\mathrm{vol}(E) > 0$ and
   $\mathrm{vol}(\partial E) = 0$).
3. `Complex.Denjoy.exists_bdd_rep_of_strongDual_L1_prod`: Riesz representation of bounded linear
   functionals on $L^1(E) \times L^1(E)$ by bounded strongly measurable functions $(a_+, a_-)$
   evaluated on $L^2(E)$ pairs.
4. `Complex.Denjoy.denjoy_corona_of_regular`: compact exhaustion + Montel diagonalization reducing
   the Denjoy corona theorem for general nonempty compact $K \subseteq \mathbb{R}$ to regular
   compact sets $E$ with $\mathrm{vol}(E) > 0$ and $\mathrm{vol}(\partial E) = 0$.
-/

open Set Metric Filter MeasureTheory Topology
open PaperLib.Analysis.Complex
open scoped ENNReal NNReal Real InnerProductSpace ContDiff

namespace Complex.Denjoy

/-! ### 1. Bilinear Skew-Symmetry of the 1D Riesz Transform -/

private lemma riesz1D_conj_ae (f : Lp ℂ 2 (volume : Measure ℝ)) :
    ∃ fc : Lp ℂ 2 (volume : Measure ℝ),
      (∀ᵐ x ∂(volume : Measure ℝ), (fc : ℝ → ℂ) x = starRingEnd ℂ ((f : ℝ → ℂ) x)) ∧
      (∀ᵐ x ∂(volume : Measure ℝ),
        (hilbertTransform1D fc : ℝ → ℂ) x = starRingEnd ℂ ((hilbertTransform1D f : ℝ → ℂ) x)) := by
  let fre : Lp ℂ 2 (volume : Measure ℝ) :=
    Complex.ofRealCLM.compLp ((Lp.memLp f).re.toLp (fun x ↦ ((f : ℝ → ℂ) x).re))
  let fim : Lp ℂ 2 (volume : Measure ℝ) :=
    Complex.ofRealCLM.compLp ((Lp.memLp f).im.toLp (fun x ↦ ((f : ℝ → ℂ) x).im))
  have hfre_ae : ∀ᵐ x ∂(volume : Measure ℝ), (fre : ℝ → ℂ) x = (((f : ℝ → ℂ) x).re : ℂ) := by
    filter_upwards [ContinuousLinearMap.coeFn_compLp Complex.ofRealCLM _,
      ((Lp.memLp f).re).coeFn_toLp] with x hx1 hx2
    rw [show (fre : ℝ → ℂ) x = _ from hx1]
    exact congrArg Complex.ofRealCLM hx2
  have hfim_ae : ∀ᵐ x ∂(volume : Measure ℝ), (fim : ℝ → ℂ) x = (((f : ℝ → ℂ) x).im : ℂ) := by
    filter_upwards [ContinuousLinearMap.coeFn_compLp Complex.ofRealCLM _,
      ((Lp.memLp f).im).coeFn_toLp] with x hx1 hx2
    rw [show (fim : ℝ → ℂ) x = _ from hx1]
    exact congrArg Complex.ofRealCLM hx2
  have hf_eq : f = fre + Complex.I • fim := by
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_add fre (Complex.I • fim), Lp.coeFn_smul Complex.I fim,
      hfre_ae, hfim_ae] with x hadd hsmul hre him
    rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul, hre, him, mul_comm]
    exact (Complex.re_add_im ((f : ℝ → ℂ) x)).symm
  let fc : Lp ℂ 2 (volume : Measure ℝ) := fre - Complex.I • fim
  have hfc_ae : ∀ᵐ x ∂(volume : Measure ℝ), (fc : ℝ → ℂ) x = starRingEnd ℂ ((f : ℝ → ℂ) x) := by
    filter_upwards [Lp.coeFn_sub fre (Complex.I • fim), Lp.coeFn_smul Complex.I fim,
      hfre_ae, hfim_ae] with x hsub hsmul hre him
    rw [hsub, Pi.sub_apply, hsmul, Pi.smul_apply, smul_eq_mul, hre, him]
    apply Complex.ext <;> simp
  have hRre_im : ∀ᵐ x ∂(volume : Measure ℝ), ((hilbertTransform1D fre : ℝ → ℂ) x).im = 0 :=
    ae_im_hilbertTransform1D_eq_zero (hfre_ae.mono fun x hx ↦ by simp [hx])
  have hRim_im : ∀ᵐ x ∂(volume : Measure ℝ), ((hilbertTransform1D fim : ℝ → ℂ) x).im = 0 :=
    ae_im_hilbertTransform1D_eq_zero (hfim_ae.mono fun x hx ↦ by simp [hx])
  have hRf_eq :
      hilbertTransform1D f = hilbertTransform1D fre + Complex.I • hilbertTransform1D fim := by
    rw [hf_eq]; simp only [hilbertTransform1D_def, map_add, map_smul]
  have hRfc_eq :
      hilbertTransform1D fc = hilbertTransform1D fre - Complex.I • hilbertTransform1D fim := by
    dsimp only [fc]; simp only [hilbertTransform1D_def, map_sub, map_smul]
  refine ⟨fc, hfc_ae, ?_⟩
  have hRf_ae : ∀ᵐ x ∂(volume : Measure ℝ),
      (hilbertTransform1D f : ℝ → ℂ) x =
        (hilbertTransform1D fre : ℝ → ℂ) x + Complex.I * (hilbertTransform1D fim : ℝ → ℂ) x := by
    rw [hRf_eq]
    filter_upwards [Lp.coeFn_add (hilbertTransform1D fre) (Complex.I • hilbertTransform1D fim),
      Lp.coeFn_smul Complex.I (hilbertTransform1D fim)] with x h1 h2
    rw [h1, Pi.add_apply, h2, Pi.smul_apply, smul_eq_mul]
  have hRfc_ae : ∀ᵐ x ∂(volume : Measure ℝ),
      (hilbertTransform1D fc : ℝ → ℂ) x =
        (hilbertTransform1D fre : ℝ → ℂ) x - Complex.I * (hilbertTransform1D fim : ℝ → ℂ) x := by
    rw [hRfc_eq]
    filter_upwards [Lp.coeFn_sub (hilbertTransform1D fre) (Complex.I • hilbertTransform1D fim),
      Lp.coeFn_smul Complex.I (hilbertTransform1D fim)] with x h1 h2
    rw [h1, Pi.sub_apply, h2, Pi.smul_apply, smul_eq_mul]
  filter_upwards [hRf_ae, hRfc_ae, hRre_im, hRim_im] with x h1 h2 hre him
  rw [h1, h2]
  apply Complex.ext <;> simp [hre, him]

public section

/-- Bilinear skew-symmetry of the 1D Riesz (Hilbert) transform on $L^2(\mathbb{R}, \mathbb{C})$:
$\int f(x)\,(R g)(x)\,dx = -\int (R f)(x)\,g(x)\,dx$. -/
theorem integral_mul_riesz1D (f g : Lp ℂ 2 (volume : Measure ℝ)) :
    ∫ x : ℝ, (f : ℝ → ℂ) x * (hilbertTransform1D g : ℝ → ℂ) x =
      -∫ x : ℝ, (hilbertTransform1D f : ℝ → ℂ) x * (g : ℝ → ℂ) x := by
  obtain ⟨fc, hfc, hRfc⟩ := riesz1D_conj_ae f
  have hadj : ⟪hilbertTransform1D fc, g⟫_ℂ = -⟪fc, hilbertTransform1D g⟫_ℂ := by
    have h1 := ContinuousLinearMap.adjoint_inner_right
      (TauCeti.rieszTransform (E := ℝ) ℂ (1 : ℝ)) fc g
    rw [TauCeti.adjoint_rieszTransform, neg_apply, inner_neg_right] at h1
    simpa only [hilbertTransform1D_def] using h1.symm
  have hinner_lhs :
      ⟪fc, hilbertTransform1D g⟫_ℂ =
        ∫ x : ℝ, (f : ℝ → ℂ) x * (hilbertTransform1D g : ℝ → ℂ) x := by
    rw [L2.inner_def]
    refine integral_congr_ae (hfc.mono fun x hx ↦ ?_)
    dsimp only
    rw [RCLike.inner_apply, hx, starRingEnd_self_apply, mul_comm]
  have hinner_rhs :
      ⟪hilbertTransform1D fc, g⟫_ℂ =
        ∫ x : ℝ, (hilbertTransform1D f : ℝ → ℂ) x * (g : ℝ → ℂ) x := by
    rw [L2.inner_def]
    refine integral_congr_ae (hRfc.mono fun x hx ↦ ?_)
    dsimp only
    rw [RCLike.inner_apply, hx, starRingEnd_self_apply, mul_comm]
  rw [hinner_lhs, hinner_rhs] at hadj
  rw [hadj, neg_neg]

end

/-! ### 2. Smooth-Orthogonal Functions Are Almost Everywhere Constant -/

public section

/-- If $E \subseteq \mathbb{R}$ is compact with $\mathrm{vol}(E) > 0$ and
$\mathrm{vol}(\partial E) = 0$, and $w \in L^1(E, \mathbb{C})$ is orthogonal to every smooth
compactly supported $\varphi : \mathbb{R} \to \mathbb{R}$ with
$\mathrm{supp}(\varphi) \subseteq \mathrm{int}(E)$ and $\int \varphi = 0$, then $w$ is a.e.
constant on $E$. -/
theorem exists_const_of_integral_contDiff_zero {E : Set ℝ} (hE : IsCompact E)
    (hE_pos : 0 < volume E) (hfr : volume (frontier E) = 0) {w : ℝ → ℂ}
    (hw : IntegrableOn w E volume)
    (horth : ∀ φ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ interior E → ∫ x : ℝ, φ x = 0 →
      ∫ x in E, w x * (φ x : ℂ) = 0) :
    ∃ c : ℂ, ∀ᵐ x ∂(volume.restrict E), w x = c := by
  have hE_eq_intE : volume.restrict E = volume.restrict (interior E) := by
    have hdiff : E \ interior E = frontier E := by rw [frontier, hE.isClosed.closure_eq]
    exact Measure.restrict_congr_set (ae_eq_set.mpr ⟨by rw [hdiff]; exact hfr,
      by rw [Set.sdiff_eq_empty.mpr interior_subset, measure_empty]⟩)
  have hint_pos : 0 < volume (interior E) := by
    have hvol : volume (interior E) = volume E := by
      simpa only [Measure.restrict_apply_univ] using congrArg (fun μ ↦ μ Set.univ) hE_eq_intE.symm
    rwa [hvol]
  obtain ⟨x₀, hx₀⟩ : (interior E).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty.mp hemp, measure_empty] at hint_pos
    exact lt_irrefl _ hint_pos
  obtain ⟨r', hr'pos, hr'sub⟩ := Metric.isOpen_iff.mp isOpen_interior x₀ hx₀
  set r : ℝ := r' / 2
  have hr_pos : 0 < r := half_pos hr'pos
  have hcb_sub : Metric.closedBall x₀ r ⊆ interior E :=
    (Metric.closedBall_subset_ball (by dsimp only [r]; linarith : r < r')).trans hr'sub
  let b : ContDiffBump x₀ := ⟨r / 2, r, half_pos hr_pos, by linarith⟩
  let χ₀ : ℝ → ℝ := b.normed volume
  have hχ₀_cd : ContDiff ℝ (⊤ : ℕ∞) χ₀ := b.contDiff_normed
  have hχ₀_cs : HasCompactSupport χ₀ := b.hasCompactSupport_normed
  have hχ₀_ts : tsupport χ₀ ⊆ interior E := by
    rw [b.tsupport_normed_eq]; exact hcb_sub
  have hχ₀_int : ∫ x : ℝ, χ₀ x = 1 := b.integral_normed
  have hχ₀_integrable : Integrable χ₀ volume := b.integrable_normed
  set c : ℂ := ∫ x in E, w x * (χ₀ x : ℂ)
  have hmul_int : ∀ ψ : ℝ → ℝ, Continuous ψ → HasCompactSupport ψ →
      IntegrableOn (fun x ↦ w x * (ψ x : ℂ)) E volume := fun ψ hψc hψcs ↦ by
    obtain ⟨B, hB⟩ := (hψcs.image hψc.norm).isBounded.subset_closedBall (0 : ℝ)
    refine (hw.norm.const_mul (max B 0)).mono'
      (hw.aestronglyMeasurable.mul (Complex.continuous_ofReal.comp hψc).aestronglyMeasurable)
      (.of_forall fun x ↦ ?_)
    rw [norm_mul, Complex.norm_real]
    have hψ_le : ‖ψ x‖ ≤ max B 0 := by
      by_cases hx : x ∈ tsupport ψ
      · have h1 := hB ⟨x, hx, rfl⟩
        rw [Metric.mem_closedBall, dist_zero_right, Real.norm_of_nonneg (norm_nonneg _)] at h1
        exact h1.trans (le_max_left _ _)
      · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero]; exact le_max_right _ _
    exact (mul_le_mul_of_nonneg_left hψ_le (norm_nonneg _)).trans_eq (mul_comm _ _)
  have hloc : LocallyIntegrableOn (fun x ↦ w x - c) (interior E) volume :=
    ((hw.sub (integrableOn_const hE.measure_lt_top.ne)).mono_set
      interior_subset).locallyIntegrableOn
  have hae_int : ∀ᵐ x ∂volume, x ∈ interior E → w x - c = 0 := by
    refine isOpen_interior.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc ?_
    intro g hg_cd hg_cs hg_ts
    have hg_int : Integrable g volume := hg_cd.continuous.integrable_of_hasCompactSupport hg_cs
    set a : ℝ := ∫ t : ℝ, g t
    let φ : ℝ → ℝ := fun x ↦ g x - a * χ₀ x
    have hφ_cd : ContDiff ℝ (⊤ : ℕ∞) φ := hg_cd.sub (contDiff_const.mul hχ₀_cd)
    have hφ_cs : HasCompactSupport φ := hg_cs.sub (hχ₀_cs.mul_left)
    have hφ_ts : tsupport φ ⊆ interior E := by
      refine (closure_minimal (fun x hx ↦ ?_)
        ((isClosed_tsupport g).union (isClosed_tsupport χ₀))).trans (Set.union_subset hg_ts hχ₀_ts)
      by_contra hnot
      simp only [Set.mem_union, not_or] at hnot
      exact hx (by simp [φ, image_eq_zero_of_notMem_tsupport hnot.1,
        image_eq_zero_of_notMem_tsupport hnot.2])
    have hφ_mean : ∫ x : ℝ, φ x = 0 := by
      dsimp only [φ]
      rw [integral_sub hg_int (hχ₀_integrable.const_mul a), integral_const_mul, hχ₀_int, mul_one,
        sub_self]
    have horth_φ : ∫ x in E, w x * (φ x : ℂ) = 0 := horth φ hφ_cd hφ_cs hφ_ts hφ_mean
    have hwg_int := hmul_int g hg_cd.continuous hg_cs
    have hwχ_int := hmul_int χ₀ hχ₀_cd.continuous hχ₀_cs
    have hwg_eq : ∫ x in E, w x * (g x : ℂ) = (a : ℂ) * c := by
      have hsplit : ∀ x : ℝ, w x * (φ x : ℂ) = w x * (g x : ℂ) - (a : ℂ) * (w x * (χ₀ x : ℂ)) :=
        fun x ↦ by dsimp only [φ]; push_cast; ring
      simp_rw [hsplit] at horth_φ
      rw [integral_sub hwg_int (hwχ_int.const_mul (a : ℂ)), integral_const_mul] at horth_φ
      exact sub_eq_zero.mp horth_φ
    have hg_zero_compl : ∀ x ∉ E, g x = 0 := fun x hxE ↦
      image_eq_zero_of_notMem_tsupport fun hxt ↦ hxE (interior_subset (hg_ts hxt))
    have h1 : ∫ x : ℝ, g x • (w x - c) = ∫ x in E, g x • (w x - c) :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hxE ↦ by
        rw [hg_zero_compl x hxE, zero_smul]).symm
    have h2 : ∫ x in E, (g x : ℂ) * c = (a : ℂ) * c := by
      rw [integral_mul_const]
      have hof : ∫ x in E, (g x : ℂ) = ((∫ x in E, g x : ℝ) : ℂ) :=
        Complex.ofRealCLM.integral_comp_comm hg_int.integrableOn
      rw [hof, setIntegral_eq_integral_of_forall_compl_eq_zero hg_zero_compl]
    have hcg_int : IntegrableOn (fun x ↦ (g x : ℂ) * c) E volume :=
      (Complex.continuous_ofReal.comp hg_cd.continuous).integrable_of_hasCompactSupport
        (hg_cs.comp_left Complex.ofReal_zero) |>.integrableOn.mul_const c
    rw [h1]
    have hsmul_eq : ∀ x : ℝ, g x • (w x - c) = w x * (g x : ℂ) - (g x : ℂ) * c := fun x ↦ by
      rw [Complex.real_smul]; ring
    simp_rw [hsmul_eq]
    rw [integral_sub hwg_int hcg_int, hwg_eq, h2, sub_self]
  refine ⟨c, ?_⟩
  rw [hE_eq_intE, ae_restrict_iff' isOpen_interior.measurableSet]
  exact hae_int.mono fun x hx hxin ↦ sub_eq_zero.mp (hx hxin)

end

/-! ### 3. Bounded Representation of `StrongDual ℂ (L¹(E) × L¹(E))` -/

private lemma exists_bdd_rep_of_strongDual_L1 {E : Set ℝ} (hE : IsCompact E)
    {M : ℝ} (hM : 0 ≤ M)
    (Ψ : StrongDual ℂ (Lp ℂ 1 (volume.restrict E))) (hΨ : ‖Ψ‖ ≤ M) :
    ∃ a : ℝ → ℂ, StronglyMeasurable a ∧ (∀ x, ‖a x‖ ≤ M) ∧
      ∀ (u : ℝ → ℂ), MemLp u 2 (volume.restrict E) →
        ∀ (hu1 : MemLp u 1 (volume.restrict E)),
        Ψ (hu1.toLp u) = ∫ x in E, a x * u x := by
  let μ : Measure ℝ := volume.restrict E
  have hfin : IsFiniteMeasure μ :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hE.measure_lt_top⟩
  have h12 : (1 : ℝ≥0∞) ≤ 2 := by norm_num
  let toL1Lin : Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 1 μ :=
    { toFun := fun f ↦ ((Lp.memLp f).mono_exponent h12).toLp f
      map_add' := fun f g ↦ by
        refine Lp.ext ?_
        filter_upwards [((Lp.memLp (f + g)).mono_exponent h12).coeFn_toLp,
          Lp.coeFn_add f g, Lp.coeFn_add (((Lp.memLp f).mono_exponent h12).toLp f)
            (((Lp.memLp g).mono_exponent h12).toLp g),
          ((Lp.memLp f).mono_exponent h12).coeFn_toLp,
          ((Lp.memLp g).mono_exponent h12).coeFn_toLp] with x h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, h3, Pi.add_apply, h4, h5]
      map_smul' := fun c f ↦ by
        refine Lp.ext ?_
        filter_upwards [((Lp.memLp (c • f)).mono_exponent h12).coeFn_toLp,
          Lp.coeFn_smul c f, Lp.coeFn_smul c (((Lp.memLp f).mono_exponent h12).toLp f),
          ((Lp.memLp f).mono_exponent h12).coeFn_toLp] with x h1 h2 h3 h4
        rw [h1, h2, Pi.smul_apply, RingHom.id_apply, h3, Pi.smul_apply, h4] }
  let C_emb : ℝ := (μ.real Set.univ) ^ (1 / 2 : ℝ)
  have htoL1_bd : ∀ f : Lp ℂ 2 μ, ‖toL1Lin f‖ ≤ C_emb * ‖f‖ := fun f ↦ by
    have hsub : 1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal = (1 / 2 : ℝ) := by norm_num
    have hle := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := (1 : ℝ≥0∞)) (q := (2 : ℝ≥0∞)) h12
      (Lp.aestronglyMeasurable f)
    rw [hsub] at hle
    have hnorm1 : ‖toL1Lin f‖ = (eLpNorm (f : ℝ → ℂ) 1 μ).toReal := by
      rw [Lp.norm_def]
      congr 1
      exact eLpNorm_congr_ae ((Lp.memLp f).mono_exponent h12).coeFn_toLp
    rw [hnorm1, Lp.norm_def]
    have hfin2 : eLpNorm (f : ℝ → ℂ) 2 μ ≠ ⊤ := (Lp.memLp f).eLpNorm_ne_top
    have hfinμ : μ Set.univ ^ (1 / 2 : ℝ) ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg (by positivity) (measure_ne_top μ Set.univ)
    calc (eLpNorm (f : ℝ → ℂ) 1 μ).toReal
        ≤ (eLpNorm (f : ℝ → ℂ) 2 μ * μ Set.univ ^ (1 / 2 : ℝ)).toReal :=
          ENNReal.toReal_mono (ENNReal.mul_ne_top hfin2 hfinμ) hle
      _ = (eLpNorm (f : ℝ → ℂ) 2 μ).toReal * (μ Set.univ ^ (1 / 2 : ℝ)).toReal :=
          ENNReal.toReal_mul
      _ = C_emb * (eLpNorm (f : ℝ → ℂ) 2 μ).toReal := by
          rw [mul_comm, ← ENNReal.toReal_rpow]; rfl
  let toL1 : Lp ℂ 2 μ →L[ℂ] Lp ℂ 1 μ := toL1Lin.mkContinuous C_emb htoL1_bd
  let w : Lp ℂ 2 μ := (InnerProductSpace.toDual ℂ (Lp ℂ 2 μ)).symm (Ψ.comp toL1)
  let w_rep : ℝ → ℂ := (Lp.aestronglyMeasurable w).mk w
  let a_raw : ℝ → ℂ := fun x ↦ starRingEnd ℂ (w_rep x)
  have ha_raw_sm : StronglyMeasurable a_raw :=
    Complex.continuous_conj.comp_stronglyMeasurable
      (Lp.aestronglyMeasurable w).stronglyMeasurable_mk
  have hw_ae : (w : ℝ → ℂ) =ᵐ[μ] w_rep := (Lp.aestronglyMeasurable w).ae_eq_mk
  have hrep_raw : ∀ (u : ℝ → ℂ) (hu2 : MemLp u 2 μ) (hu1 : MemLp u 1 μ),
      Ψ (hu1.toLp u) = ∫ x, a_raw x * u x ∂μ := fun u hu2 hu1 ↦ by
    have hto : toL1 (hu2.toLp u) = hu1.toLp u := by
      refine Lp.ext ?_
      filter_upwards [((Lp.memLp (hu2.toLp u)).mono_exponent h12).coeFn_toLp,
        hu2.coeFn_toLp, hu1.coeFn_toLp] with x h1 h2 h3
      exact h1.trans (h2.trans h3.symm)
    rw [← hto]
    change (Ψ.comp toL1) (hu2.toLp u) = _
    rw [← InnerProductSpace.toDual_symm_apply (x := hu2.toLp u) (y := Ψ.comp toL1), L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hw_ae, hu2.coeFn_toLp] with x hwx hux
    dsimp only [a_raw]
    rw [RCLike.inner_apply, hwx, hux, mul_comm]
  have ha_raw_le_ae : ∀ᵐ x ∂μ, ‖a_raw x‖ ≤ M := by
    have hS0 : ∀ k : ℕ, μ {x : ℝ | M + 1 / ((k : ℝ) + 1) ≤ ‖a_raw x‖} = 0 := fun k ↦ by
      set ε : ℝ := 1 / ((k : ℝ) + 1)
      have hε_pos : 0 < ε := by positivity
      set S : Set ℝ := {x : ℝ | M + ε ≤ ‖a_raw x‖}
      have hS_meas : MeasurableSet S :=
        measurableSet_le measurable_const ha_raw_sm.norm.measurable
      let f_k : ℝ → ℂ := S.indicator (fun x ↦ starRingEnd ℂ (a_raw x) / (‖a_raw x‖ : ℂ))
      have hf_sm : StronglyMeasurable f_k :=
        ((Complex.continuous_conj.comp_stronglyMeasurable ha_raw_sm).div
          (Complex.continuous_ofReal.comp_stronglyMeasurable ha_raw_sm.norm)).indicator hS_meas
      have hf_norm : ∀ x : ℝ, ‖f_k x‖ = S.indicator (fun _ ↦ (1 : ℝ)) x := fun x ↦ by
        by_cases hx : x ∈ S
        · have hpos : 0 < ‖a_raw x‖ := lt_of_lt_of_le (by linarith) hx
          simp only [f_k, Set.indicator_of_mem hx, norm_div, RCLike.norm_conj,
            Complex.norm_real, Real.norm_of_nonneg hpos.le, div_self hpos.ne']
        · simp [f_k, Set.indicator_of_notMem hx]
      have hf_bdd : ∀ x : ℝ, ‖f_k x‖ ≤ 1 := fun x ↦ by
        rw [hf_norm x]; by_cases hx : x ∈ S <;> simp [hx]
      have hf2 : MemLp f_k 2 μ := MemLp.of_bound hf_sm.aestronglyMeasurable 1 (.of_forall hf_bdd)
      have hf1 : MemLp f_k 1 μ := MemLp.of_bound hf_sm.aestronglyMeasurable 1 (.of_forall hf_bdd)
      have hnorm_L1 : ‖hf1.toLp f_k‖ = μ.real S := by
        rw [Lp.norm_def, eLpNorm_congr_ae hf1.coeFn_toLp,
          eLpNorm_one_eq_lintegral_eNorm hf_sm.aestronglyMeasurable]
        have heq : ∫⁻ x, ‖f_k x‖ₑ ∂μ = ∫⁻ x, S.indicator (1 : ℝ → ℝ≥0∞) x ∂μ :=
          lintegral_congr fun x ↦ by
            rw [← ofReal_norm, hf_norm x]
            by_cases hx : x ∈ S <;> simp [hx]
        rw [heq, lintegral_indicator_one hS_meas]; rfl
      have hprod : ∀ x : ℝ, a_raw x * f_k x = (S.indicator (fun y ↦ ‖a_raw y‖) x : ℂ) :=
        fun x ↦ by
          by_cases hx : x ∈ S
          · have hpos : 0 < ‖a_raw x‖ := lt_of_lt_of_le (by linarith) hx
            have hmul : a_raw x * starRingEnd ℂ (a_raw x) = ((‖a_raw x‖ : ℂ) ^ 2) := by
              rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring
            simp only [f_k, Set.indicator_of_mem hx, ← mul_div_assoc, hmul, sq]
            exact mul_div_cancel_right₀ (‖a_raw x‖ : ℂ) (Complex.ofReal_ne_zero.mpr hpos.ne')
          · simp [f_k, Set.indicator_of_notMem hx]
      have hint_a_all : Integrable (fun x ↦ ‖a_raw x‖) μ :=
        (memLp_one_iff_integrable.mp ((Lp.memLp w).mono_exponent h12)).norm.congr
          (hw_ae.mono fun x hx ↦ by dsimp only [a_raw]; rw [hx, RCLike.norm_conj])
      have hval : Ψ (hf1.toLp f_k) = ((∫ x in S, ‖a_raw x‖ ∂μ : ℝ) : ℂ) := by
        rw [hrep_raw f_k hf2 hf1]
        have hcomp : ∫ x, a_raw x * f_k x ∂μ =
            ∫ x, Complex.ofRealCLM (S.indicator (fun y ↦ ‖a_raw y‖) x) ∂μ :=
          integral_congr_ae (.of_forall fun x ↦ by
            dsimp only; rw [hprod x]; by_cases hx : x ∈ S <;> simp [hx])
        rw [hcomp, Complex.ofRealCLM.integral_comp_comm (hint_a_all.indicator hS_meas),
          integral_indicator hS_meas]
        rfl
      have hlow : (M + ε) * μ.real S ≤ ∫ x in S, ‖a_raw x‖ ∂μ := by
        calc (M + ε) * μ.real S
            = ∫ _ in S, (M + ε) ∂μ := by rw [setIntegral_const, smul_eq_mul, mul_comm]
          _ ≤ ∫ x in S, ‖a_raw x‖ ∂μ :=
              setIntegral_mono_on (integrableOn_const (measure_ne_top μ S))
                hint_a_all.integrableOn hS_meas fun x hx ↦ hx
      have hupp : ∫ x in S, ‖a_raw x‖ ∂μ ≤ M * μ.real S := by
        have hnonneg : 0 ≤ ∫ x in S, ‖a_raw x‖ ∂μ :=
          setIntegral_nonneg hS_meas fun x _ ↦ norm_nonneg _
        calc ∫ x in S, ‖a_raw x‖ ∂μ
            = ‖Ψ (hf1.toLp f_k)‖ := by
                rw [hval, Complex.norm_real, Real.norm_of_nonneg hnonneg]
          _ ≤ ‖Ψ‖ * ‖hf1.toLp f_k‖ := Ψ.le_opNorm _
          _ ≤ M * μ.real S := by
                rw [hnorm_L1]; exact mul_le_mul_of_nonneg_right hΨ measureReal_nonneg
      have hreal0 : μ.real S = 0 := by nlinarith [measureReal_nonneg (μ := μ) (s := S)]
      exact (ENNReal.toReal_eq_zero_iff (μ S)).mp hreal0 |>.resolve_right (measure_ne_top μ S)
    rw [ae_iff]
    have hsub : {x : ℝ | ¬‖a_raw x‖ ≤ M} ⊆
        ⋃ k : ℕ, {x : ℝ | M + 1 / ((k : ℝ) + 1) ≤ ‖a_raw x‖} := by
      intro x hx
      rw [Set.mem_ofPred_eq, not_le] at hx
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hx)
      have hk' : 1 / ((k : ℝ) + 1) < ‖a_raw x‖ - M := hk
      exact Set.mem_iUnion.mpr ⟨k, show M + 1 / ((k : ℝ) + 1) ≤ ‖a_raw x‖ by linarith⟩
    exact measure_mono_null hsub (measure_iUnion_null hS0)
  let a : ℝ → ℂ := fun x ↦ if ‖a_raw x‖ ≤ M then a_raw x else 0
  have ha_sm : StronglyMeasurable a :=
    StronglyMeasurable.ite (measurableSet_le ha_raw_sm.norm.measurable measurable_const)
      ha_raw_sm stronglyMeasurable_const
  have ha_le : ∀ x, ‖a x‖ ≤ M := fun x ↦ by
    dsimp only [a]; split_ifs with h
    · exact h
    · rw [norm_zero]; exact hM
  have ha_ae : a =ᵐ[μ] a_raw := ha_raw_le_ae.mono fun x hx ↦ by simp [a, hx]
  refine ⟨a, ha_sm, ha_le, fun u hu2 hu1 ↦ ?_⟩
  rw [hrep_raw u hu2 hu1]
  exact integral_congr_ae (ha_ae.symm.mono fun x hx ↦ by dsimp only; rw [hx])

public section

/-- Bounded measurable representation of a continuous $\mathbb{C}$-linear functional on
$L^1(E) \times L^1(E)$ (for compact $E \subseteq \mathbb{R}$) evaluated on $L^2(E)$ pairs. -/
theorem exists_bdd_rep_of_strongDual_L1_prod {E : Set ℝ} (hE : IsCompact E)
    {M : ℝ} (hM : 0 ≤ M)
    (Φ : StrongDual ℂ (Lp ℂ 1 (volume.restrict E) × Lp ℂ 1 (volume.restrict E)))
    (hΦ : ‖Φ‖ ≤ M) :
    ∃ a_plus a_minus : ℝ → ℂ,
      StronglyMeasurable a_plus ∧ StronglyMeasurable a_minus ∧
      (∀ x, ‖a_plus x‖ ≤ M) ∧ (∀ x, ‖a_minus x‖ ≤ M) ∧
      ∀ (u v : ℝ → ℂ),
        MemLp u 2 (volume.restrict E) → MemLp v 2 (volume.restrict E) →
        ∀ (hu1 : MemLp u 1 (volume.restrict E)) (hv1 : MemLp v 1 (volume.restrict E)),
        Φ (hu1.toLp u, hv1.toLp v) =
          ∫ x in E, (a_plus x * u x - a_minus x * v x) := by
  let μ : Measure ℝ := volume.restrict E
  let Ψ₁ : StrongDual ℂ (Lp ℂ 1 μ) := Φ.comp (ContinuousLinearMap.inl ℂ (Lp ℂ 1 μ) (Lp ℂ 1 μ))
  let Ψ₂ : StrongDual ℂ (Lp ℂ 1 μ) := -(Φ.comp (ContinuousLinearMap.inr ℂ (Lp ℂ 1 μ) (Lp ℂ 1 μ)))
  have hΨ₁ : ‖Ψ₁‖ ≤ M := ContinuousLinearMap.opNorm_le_bound _ hM fun f ↦ by
    calc ‖Ψ₁ f‖ = ‖Φ (f, 0)‖ := rfl
      _ ≤ ‖Φ‖ * ‖(f, (0 : Lp ℂ 1 μ))‖ := Φ.le_opNorm _
      _ = ‖Φ‖ * ‖f‖ := by simp [Prod.norm_def]
      _ ≤ M * ‖f‖ := mul_le_mul_of_nonneg_right hΦ (norm_nonneg _)
  have hΨ₂ : ‖Ψ₂‖ ≤ M := ContinuousLinearMap.opNorm_le_bound _ hM fun f ↦ by
    calc ‖Ψ₂ f‖ = ‖-Φ (0, f)‖ := rfl
      _ = ‖Φ (0, f)‖ := norm_neg _
      _ ≤ ‖Φ‖ * ‖((0 : Lp ℂ 1 μ), f)‖ := Φ.le_opNorm _
      _ = ‖Φ‖ * ‖f‖ := by simp [Prod.norm_def]
      _ ≤ M * ‖f‖ := mul_le_mul_of_nonneg_right hΦ (norm_nonneg _)
  obtain ⟨a_plus, hap_sm, hap_le, hap_rep⟩ := exists_bdd_rep_of_strongDual_L1 hE hM Ψ₁ hΨ₁
  obtain ⟨a_minus, ham_sm, ham_le, ham_rep⟩ := exists_bdd_rep_of_strongDual_L1 hE hM Ψ₂ hΨ₂
  refine ⟨a_plus, a_minus, hap_sm, ham_sm, hap_le, ham_le, fun u v hu2 hv2 hu1 hv1 ↦ ?_⟩
  have hsplit : (hu1.toLp u, hv1.toLp v) = (hu1.toLp u, 0) + (0, hv1.toLp v) := by
    ext <;> simp
  have hΦ_eq : Φ (hu1.toLp u, hv1.toLp v) = Ψ₁ (hu1.toLp u) - Ψ₂ (hv1.toLp v) := by
    conv_lhs => rw [hsplit]
    rw [map_add]
    have h2 : Ψ₂ (hv1.toLp v) = -Φ (0, hv1.toLp v) := rfl
    rw [h2, sub_neg_eq_add]; rfl
  have hau : Integrable (fun x ↦ a_plus x * u x) μ :=
    (memLp_one_iff_integrable.mp hu1).norm.const_mul M |>.mono'
      (hap_sm.aestronglyMeasurable.mul hu1.aestronglyMeasurable)
      (.of_forall fun x ↦ by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hap_le x) (norm_nonneg _))
  have hav : Integrable (fun x ↦ a_minus x * v x) μ :=
    (memLp_one_iff_integrable.mp hv1).norm.const_mul M |>.mono'
      (ham_sm.aestronglyMeasurable.mul hv1.aestronglyMeasurable)
      (.of_forall fun x ↦ by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right (ham_le x) (norm_nonneg _))
  rw [hΦ_eq, hap_rep u hu2 hu1, ham_rep v hv2 hv1, ← integral_sub hau hav]

end

/-! ### 4. Regular-Set Exhaustion and Montel Diagonalization -/

private lemma measure_frontier_finset_biUnion_eq_zero {ι : Type*} (s : Finset ι) (A : ι → Set ℝ)
    (hA : ∀ i ∈ s, volume (frontier (A i)) = 0) :
    volume (frontier (⋃ i ∈ s, A i)) = 0 := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    have heq : (⋃ i ∈ Finset.cons a s ha, A i) = A a ∪ (⋃ i ∈ s, A i) := by
      ext x; simp
    rw [heq]
    refine measure_mono_null
      ((frontier_union_subset _ _).trans
        (Set.union_subset_union Set.inter_subset_left Set.inter_subset_right)) ?_
    exact measure_union_null (hA a (Finset.mem_cons_self a s))
      (ih fun i hi ↦ hA i (Finset.mem_cons_of_mem hi))

private lemma measure_frontier_finset_biInter_eq_zero {ι : Type*} (s : Finset ι) (A : ι → Set ℝ)
    (hA : ∀ i ∈ s, volume (frontier (A i)) = 0) :
    volume (frontier (⋂ i ∈ s, A i)) = 0 := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    have heq : (⋂ i ∈ Finset.cons a s ha, A i) = A a ∩ (⋂ i ∈ s, A i) := by
      ext x; simp
    rw [heq]
    refine measure_mono_null
      ((frontier_inter_subset _ _).trans
        (Set.union_subset_union Set.inter_subset_left Set.inter_subset_right)) ?_
    exact measure_union_null (hA a (Finset.mem_cons_self a s))
      (ih fun i hi ↦ hA i (Finset.mem_cons_of_mem hi))

private lemma exists_regular_exhaustion {K : Set ℝ} (hK : IsCompact K) (hKne : K.Nonempty) :
    ∃ E : ℕ → Set ℝ,
      (∀ m, IsCompact (E m)) ∧
      (∀ m, 0 < volume (E m)) ∧
      (∀ m, volume (frontier (E m)) = 0) ∧
      (∀ m, K ⊆ E m) ∧
      (∀ m, E (m + 1) ⊆ E m) ∧
      (⋂ m, E m) = K := by
  have hcov : ∀ j : ℕ, ∃ F : Finset ℝ, (∀ x ∈ F, x ∈ K) ∧
      K ⊆ ⋃ x ∈ F, Metric.ball x (1 / (2 * ((j : ℝ) + 1))) := fun j ↦ by
    have hrad : (0 : ℝ) < 1 / (2 * ((j : ℝ) + 1)) := by positivity
    obtain ⟨F, hFK, hFfin, hFsub⟩ := hK.elim_finite_subcover_image
      (fun _ _ ↦ Metric.isOpen_ball)
      (fun x hx ↦ Set.mem_biUnion hx (Metric.mem_ball_self hrad))
    refine ⟨hFfin.toFinset, fun x hx ↦ hFK (hFfin.mem_toFinset.mp hx), ?_⟩
    simpa only [Set.Finite.mem_toFinset] using hFsub
  choose F hFK hFcov using hcov
  let S : ℕ → Set ℝ := fun j ↦
    ⋃ x ∈ F j, Set.Icc (x - 1 / ((j : ℝ) + 1)) (x + 1 / ((j : ℝ) + 1))
  let E : ℕ → Set ℝ := fun m ↦ ⋂ j ∈ Finset.range (m + 1), S j
  have hS_cpt : ∀ j, IsCompact (S j) := fun j ↦
    (F j).isCompact_biUnion fun _ _ ↦ isCompact_Icc
  have hS_fr : ∀ j, volume (frontier (S j)) = 0 := fun j ↦
    measure_frontier_finset_biUnion_eq_zero (F j) _ fun x _ ↦ by
      have hpos : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
      rw [frontier_Icc (by linarith)]
      exact measure_union_null (measure_singleton _) (measure_singleton _)
  have hK_sub_S : ∀ j, K ⊆ S j := fun j y hy ↦ by
    obtain ⟨x, hxF, hxy⟩ := Set.mem_iUnion₂.mp (hFcov j hy)
    have hdist : |y - x| < 1 / (2 * ((j : ℝ) + 1)) := by simpa [Real.dist_eq] using hxy
    refine Set.mem_iUnion₂.mpr ⟨x, hxF, ?_⟩
    rw [Set.mem_Icc]
    have hhalf : 1 / (2 * ((j : ℝ) + 1)) < 1 / ((j : ℝ) + 1) := by
      have : (0 : ℝ) < (j : ℝ) + 1 := by positivity
      field_simp; linarith
    have hab := abs_lt.mp (hdist.trans hhalf)
    constructor <;> linarith
  refine ⟨E, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro m
    refine IsCompact.of_isClosed_subset (hS_cpt 0) ?_ ?_
    · exact isClosed_biInter fun j _ ↦ (hS_cpt j).isClosed
    · exact Set.biInter_subset_of_mem (Finset.mem_range.mpr (Nat.succ_pos m))
  · intro m
    obtain ⟨x₀, hx₀⟩ := hKne
    set r : ℝ := 1 / (2 * ((m : ℝ) + 1))
    have hr_pos : 0 < r := by positivity
    have hsub : Set.Icc (x₀ - r) (x₀ + r) ⊆ E m := by
      intro t ht
      refine Set.mem_iInter₂.mpr fun j hj ↦ ?_
      have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      obtain ⟨x, hxF, hx₀x⟩ := Set.mem_iUnion₂.mp (hFcov j hx₀)
      have hd1 : |x₀ - x| < 1 / (2 * ((j : ℝ) + 1)) := by simpa [Real.dist_eq] using hx₀x
      have hd2 : |t - x₀| ≤ r := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hrm_le : r ≤ 1 / (2 * ((j : ℝ) + 1)) := by
        dsimp only [r]
        exact one_div_le_one_div_of_le (by positivity) (by gcongr)
      have hd3 : |t - x| ≤ 1 / ((j : ℝ) + 1) := by
        have htri : |t - x| ≤ |t - x₀| + |x₀ - x| := by
          simpa [sub_add_sub_cancel] using abs_add_le (t - x₀) (x₀ - x)
        have hposj : (0 : ℝ) < (j : ℝ) + 1 := by positivity
        have hsum : 1 / (2 * ((j : ℝ) + 1)) + 1 / (2 * ((j : ℝ) + 1)) = 1 / ((j : ℝ) + 1) := by
          field_simp; ring
        linarith
      have hab := abs_le.mp hd3
      exact Set.mem_iUnion₂.mpr ⟨x, hxF, by linarith [hab.1], by linarith [hab.2]⟩
    have hvol_pos : (0 : ℝ≥0∞) < volume (Set.Icc (x₀ - r) (x₀ + r)) := by
      rw [Real.volume_Icc]; exact ENNReal.ofReal_pos.mpr (by linarith)
    exact lt_of_lt_of_le hvol_pos (measure_mono hsub)
  · intro m
    exact measure_frontier_finset_biInter_eq_zero (Finset.range (m + 1)) S fun j _ ↦ hS_fr j
  · intro m y hy
    exact Set.mem_iInter₂.mpr fun j _ ↦ hK_sub_S j hy
  · intro m y hy
    refine Set.mem_iInter₂.mpr fun j hj ↦ Set.mem_iInter₂.mp hy j ?_
    exact Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hj))
  · refine Set.Subset.antisymm ?_ (Set.subset_iInter fun m y hy ↦
      Set.mem_iInter₂.mpr fun j _ ↦ hK_sub_S j hy)
    intro y hy
    rw [← hK.isClosed.closure_eq, Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
    have hySm : y ∈ S m := Set.mem_iInter₂.mp (Set.mem_iInter.mp hy m) m
      (Finset.mem_range.mpr (Nat.lt_succ_self m))
    obtain ⟨x, hxF, hyx⟩ := Set.mem_iUnion₂.mp hySm
    refine ⟨x, hFK m x hxF, ?_⟩
    rw [Real.dist_eq]
    have hab : |y - x| ≤ 1 / ((m : ℝ) + 1) :=
      abs_le.mpr ⟨by linarith [hyx.1], by linarith [hyx.2]⟩
    exact hab.trans_lt hm

private structure MontelStage (n : ℕ) (U : ℕ → Set ℂ) (G : ℕ → ℂ → (Fin n → ℂ)) (m : ℕ) where
  φ : ℕ → ℕ
  L : ℂ → (Fin n → ℂ)
  hmono : StrictMono φ
  hge : ∀ k, m ≤ φ k
  hdiff : DifferentiableOn ℂ L (U m)
  hconv : TendstoLocallyUniformlyOn (fun k ↦ G (φ k)) L atTop (U m)

public section

/-- Compact-exhaustion and Montel diagonalization reduction: if the Denjoy corona theorem with
uniform Bézout bound `C` holds for every compact $E \subseteq \mathbb{R}$ with
$\mathrm{vol}(E) > 0$ and $\mathrm{vol}(\partial E) = 0$, then it holds for every nonempty compact
$K \subseteq \mathbb{R}$ with the same constant `C`. -/
theorem denjoy_corona_of_regular {n : ℕ} (hn : 0 < n) {δ C : ℝ} (hδ : 0 < δ) (hC : 0 ≤ C)
    (hreg : ∀ E : Set ℝ, IsCompact E → 0 < volume E → volume (frontier E) = 0 →
      ∀ f : Fin n → ℂ → ℂ, IsCoronaTupleOn (Complex.ofReal '' E)ᶜ δ f →
        HasCoronaBezoutSolutionOn (Complex.ofReal '' E)ᶜ C f)
    {K : Set ℝ} (hK : IsCompact K) (hKne : K.Nonempty)
    {f : Fin n → ℂ → ℂ} (hf : IsCoronaTupleOn (Complex.ofReal '' K)ᶜ δ f) :
    HasCoronaBezoutSolutionOn (Complex.ofReal '' K)ᶜ C f := by
  obtain ⟨E, hE_cpt, hE_pos, hE_fr, hK_sub, hE_anti, hE_inter⟩ :=
    exists_regular_exhaustion hK hKne
  let U : ℕ → Set ℂ := fun m ↦ (Complex.ofReal '' E m)ᶜ
  set Ω : Set ℂ := (Complex.ofReal '' K)ᶜ
  have hU_open : ∀ m, IsOpen (U m) := fun m ↦
    ((hE_cpt m).image Complex.continuous_ofReal).isClosed.isOpen_compl
  have hU_sub : ∀ m, U m ⊆ Ω := fun m z hz ⟨x, hxK, hxz⟩ ↦ hz ⟨x, hK_sub m hxK, hxz⟩
  have hU_mono : Monotone U := monotone_nat_of_le_succ fun m z hz ⟨x, hxE, hxz⟩ ↦
    hz ⟨x, hE_anti m hxE, hxz⟩
  have hU_union : (⋃ m, U m) = Ω := by
    refine Set.Subset.antisymm (Set.iUnion_subset hU_sub) fun z hz ↦ ?_
    by_contra hnot
    have hmem : ∀ m, z ∈ Complex.ofReal '' E m := fun m ↦ by
      by_contra hnm; exact hnot (Set.mem_iUnion.mpr ⟨m, hnm⟩)
    obtain ⟨x₀, hx₀, hx₀z⟩ := hmem 0
    have hx₀_all : x₀ ∈ ⋂ m, E m := Set.mem_iInter.mpr fun m ↦ by
      obtain ⟨x, hxE, hxz⟩ := hmem m
      rwa [Complex.ofReal_injective (hx₀z.trans hxz.symm)]
    rw [hE_inter] at hx₀_all
    exact hz ⟨x₀, hx₀_all, hx₀z⟩
  have hf_sub : ∀ m, IsCoronaTupleOn (U m) δ f := fun m ↦
    ⟨hn, hδ,
      fun j ↦ ⟨(hf.2.2.1 j).1.mono (hU_sub m),
        let ⟨M, hM, hMb⟩ := (hf.2.2.1 j).2; ⟨M, hM, fun z hz ↦ hMb z (hU_sub m hz)⟩⟩,
      fun j z hz ↦ hf.2.2.2.1 j z (hU_sub m hz),
      fun z hz ↦ hf.2.2.2.2 z (hU_sub m hz)⟩
  have hsol : ∀ m, ∃ g : Fin n → ℂ → ℂ,
      (∀ j, IsBoundedHolomorphicOn (U m) (g j)) ∧
      (∀ j, ∀ z ∈ U m, ‖g j z‖ ≤ C) ∧
      (∀ z ∈ U m, ∑ j : Fin n, f j z * g j z = 1) := fun m ↦ by
    obtain ⟨-, g, hgh, hgb, hgbez⟩ := hreg (E m) (hE_cpt m) (hE_pos m) (hE_fr m) f (hf_sub m)
    exact ⟨g, hgh, hgb, hgbez⟩
  choose g hg_hol hg_le hg_bez using hsol
  let G : ℕ → ℂ → (Fin n → ℂ) := fun m z j ↦ g m j z
  have hG_diff : ∀ m k, m ≤ k → DifferentiableOn ℂ (G k) (U m) := fun m k hmk z hz ↦
    differentiableWithinAt_pi.mpr fun j ↦
      ((hg_hol k j).differentiableOn.mono (hU_mono hmk)) z hz
  have hG_bdd : ∀ m k, m ≤ k → ∀ z ∈ U m, ‖G k z‖ ≤ C := fun m k hmk z hz ↦
    (pi_norm_le_iff_of_nonneg hC).mpr fun j ↦ hg_le k j z (hU_mono hmk hz)
  have hstage0 : Nonempty (MontelStage n U G 0) := by
    obtain ⟨φ, L, hmono, hdiff, hconv⟩ := TauCeti.montel (hU_open 0)
      (fun k ↦ hG_diff 0 k (Nat.zero_le k))
      (TauCeti.isLocallyBoundedOn_def.mpr fun _ hsub _ ↦
        ⟨C, fun k z hz ↦ hG_bdd 0 k (Nat.zero_le k) z (hsub hz)⟩)
    exact ⟨⟨φ, L, hmono, fun _ ↦ Nat.zero_le _, hdiff, hconv⟩⟩
  have hstep : ∀ m (S : MontelStage n U G m),
      ∃ (S' : MontelStage n U G (m + 1)) (ψ : ℕ → ℕ),
        StrictMono ψ ∧ ∀ k, S'.φ k = S.φ (ψ k + 1) := fun m S ↦ by
    have hge1 : ∀ k, m + 1 ≤ S.φ (k + 1) := fun k ↦
      Nat.succ_le_of_lt (lt_of_le_of_lt (S.hge 0) (S.hmono (Nat.succ_pos k)))
    obtain ⟨ψ, L', hψ_mono, hdiff', hconv'⟩ := TauCeti.montel (hU_open (m + 1))
      (fun k ↦ hG_diff (m + 1) (S.φ (k + 1)) (hge1 k))
      (TauCeti.isLocallyBoundedOn_def.mpr fun _ hsub _ ↦
        ⟨C, fun k z hz ↦ hG_bdd (m + 1) (S.φ (k + 1)) (hge1 k) z (hsub hz)⟩)
    refine ⟨⟨fun k ↦ S.φ (ψ k + 1), L', ?_, fun k ↦ hge1 (ψ k), hdiff', hconv'⟩, ψ, hψ_mono,
      fun _ ↦ rfl⟩
    exact fun a b hab ↦ S.hmono (Nat.add_lt_add_right (hψ_mono hab) 1)
  let stage : ∀ m : ℕ, MontelStage n U G m :=
    Nat.rec (Classical.choice hstage0) (fun m S ↦ Classical.choose (hstep m S))
  have hstage_link : ∀ m, ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      ∀ k, (stage (m + 1)).φ k = (stage m).φ (ψ k + 1) := fun m ↦
    Classical.choose_spec (hstep m (stage m))
  have hsubseq : ∀ m t k, ∃ r, t + k ≤ r ∧ (stage (m + t)).φ k = (stage m).φ r := by
    intro m t
    induction t with
    | zero => intro k; exact ⟨k, by omega, rfl⟩
    | succ t ih =>
      intro k
      obtain ⟨ψ, hψ_mono, hψ_eq⟩ := hstage_link (m + t)
      obtain ⟨r, hr, hreq⟩ := ih (ψ k + 1)
      have hψk : k ≤ ψ k := hψ_mono.id_le k
      exact ⟨r, by omega, by rw [← Nat.add_assoc, hψ_eq, hreq]⟩
  have hdiag_tendsto : ∀ m, ∀ z ∈ U m,
      Tendsto (fun k ↦ G ((stage k).φ k) z) atTop (𝓝 ((stage m).L z)) := fun m z hz ↦ by
    have hpt : Tendsto (fun r ↦ G ((stage m).φ r) z) atTop (𝓝 ((stage m).L z)) :=
      (stage m).hconv.tendsto_at hz
    rw [Metric.tendsto_atTop] at hpt ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hpt ε hε
    refine ⟨m + N, fun k hk ↦ ?_⟩
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (le_trans (Nat.le_add_right m N) hk)
    obtain ⟨r, hr, hreq⟩ := hsubseq m t (m + t)
    rw [hreq]
    exact hN r (by omega)
  have hL_agree : ∀ m₁ m₂ z, z ∈ U m₁ → z ∈ U m₂ → (stage m₁).L z = (stage m₂).L z :=
    fun m₁ m₂ z hz₁ hz₂ ↦ tendsto_nhds_unique (hdiag_tendsto m₁ z hz₁) (hdiag_tendsto m₂ z hz₂)
  let L : ℂ → (Fin n → ℂ) := fun z ↦
    Classical.epsilon (fun v : Fin n → ℂ ↦ ∀ m, z ∈ U m → v = (stage m).L z)
  have hL_eq : ∀ m, ∀ z ∈ U m, L z = (stage m).L z := fun m z hz ↦ by
    have hex : ∃ v : Fin n → ℂ, ∀ m', z ∈ U m' → v = (stage m').L z :=
      ⟨(stage m).L z, fun m' hz' ↦ hL_agree m m' z hz hz'⟩
    exact Classical.epsilon_spec hex m hz
  have hL_diff : DifferentiableOn ℂ L Ω := fun z hz ↦ by
    rw [← hU_union] at hz
    obtain ⟨m, hzm⟩ := Set.mem_iUnion.mp hz
    have hda : DifferentiableAt ℂ ((stage m).L) z :=
      ((stage m).hdiff z hzm).differentiableAt ((hU_open m).mem_nhds hzm)
    have hev : L =ᶠ[𝓝 z] (stage m).L :=
      Filter.eventually_of_mem ((hU_open m).mem_nhds hzm) fun w hw ↦ hL_eq m w hw
    exact (hda.congr_of_eventuallyEq hev).differentiableWithinAt
  have hL_le : ∀ j, ∀ z ∈ Ω, ‖L z j‖ ≤ C := fun j z hz ↦ by
    rw [← hU_union] at hz
    obtain ⟨m, hzm⟩ := Set.mem_iUnion.mp hz
    rw [hL_eq m z hzm]
    have hpt_j : Tendsto (fun k ↦ ‖G ((stage k).φ k) z j‖) atTop (𝓝 ‖(stage m).L z j‖) :=
      ((continuous_apply j).continuousAt.tendsto.comp (hdiag_tendsto m z hzm)).norm
    refine le_of_tendsto hpt_j ?_
    filter_upwards [Filter.eventually_ge_atTop m] with k hk
    exact hg_le ((stage k).φ k) j z (hU_mono (hk.trans ((stage k).hge k)) hzm)
  refine ⟨hC, fun j z ↦ L z j, ?_, hL_le, ?_⟩
  · intro j
    refine ⟨fun z hz ↦ (differentiableWithinAt_pi.mp (hL_diff z hz)) j, C, hC, hL_le j⟩
  · intro z hz
    rw [← hU_union] at hz
    obtain ⟨m, hzm⟩ := Set.mem_iUnion.mp hz
    have hsum_cont : Continuous (fun v : Fin n → ℂ ↦ ∑ j : Fin n, f j z * v j) := by
      fun_prop
    have hsum_t : Tendsto (fun k ↦ ∑ j : Fin n, f j z * G ((stage k).φ k) z j)
        atTop (𝓝 (∑ j : Fin n, f j z * L z j)) := by
      rw [hL_eq m z hzm]
      exact hsum_cont.continuousAt.tendsto.comp (hdiag_tendsto m z hzm)
    have hev1 :
        (fun k ↦ ∑ j : Fin n, f j z * G ((stage k).φ k) z j) =ᶠ[atTop] fun _ ↦ (1 : ℂ) := by
      filter_upwards [Filter.eventually_ge_atTop m] with k hk
      exact hg_bez ((stage k).φ k) z (hU_mono (hk.trans ((stage k).hge k)) hzm)
    exact tendsto_nhds_unique (hsum_t.congr' hev1) tendsto_const_nhds

end

end Complex.Denjoy
