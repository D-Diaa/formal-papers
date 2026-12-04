module

public import PaperLib.Analysis.IncompressibleNavierStokesRegularity.SchwartzHelmholtz

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Distribution.SchwartzSpace.Cutoff
import TauCeti.Analysis.Distribution.SchwartzSpace.Deriv
import TauCeti.Analysis.Distribution.SchwartzSpace.LaplacianResolvent
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.Distribution.TestFunction.Lp
import TauCeti.Analysis.Distribution.TestFunction.TensorDensity
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Distributional Momentum Equation for the Riesz-Transform Pressure

Upgrades the solenoidal Leray–Hopf weak momentum identity on $\mathbb{R}^3 \times (0, T)$ to the
full distributional Navier–Stokes momentum equation `IsDistributionalMomentumOn` with the
Calderón–Zygmund pressure constructed in
`PaperLib.Analysis.IncompressibleNavierStokesRegularity.PressureRiesz`.

## Method
1. Using `schwartz_helmholtz` from
   `PaperLib.Analysis.IncompressibleNavierStokesRegularity.SchwartzHelmholtz`, decompose any
   Schwartz spatial test field $A$ as $A = c W_c + \nabla q_c + \mathrm{curl}\, B_c$.
2. Cut off $B_c$ and $q_c$ at spatial radius $R \to \infty$ to show that the solenoidal part
   $\mathrm{curl}\, B_c$ pairs to zero by Leray–Hopf solenoidal testing, while the time-derivative
   and viscous terms of $\nabla q_c$ vanish by distributional divergence-freeness.
3. Pass $c_n = (n + 1)^{-1} \to 0$ using `tendsto_c_mul_laplacianResolvent_toLp` and
   `tendsto_neg_hessian_laplacianResolvent_toLp` to match the slice pairing of $\pi$.
4. Extend from separated tests $b(t) a(x) e_k$ to all compactly supported test vector fields via
   `TestFunction.ext_prodSMulCLM`.

## Main declarations
* `isDistributionalMomentumOn_of_rieszPressure`: full distributional Navier–Stokes momentum
  equation for $(u, G, \pi)$.
-/

@[expose] public section

noncomputable section

namespace IncompressibleNavierStokes

open EuclideanSpace InnerProductSpace MeasureTheory Metric Set Filter TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient Laplacian LineDeriv NNReal
  RealInnerProductSpace SchwartzMap Topology

private def coordCLM (i : Fin 3) : Vec3 →L[ℝ] ℝ := EuclideanSpace.proj i

/-! ### Slab bilinear pairings and $L^2(\mathbb{R}^3)$ continuity -/

private lemma memLp_snd_fst_slab {T : ℝ} {ψ : ℝ → ℝ} (hψ : Continuous ψ)
    (hψ_cs : HasCompactSupport ψ) {f : Vec3 → ℝ} (hf : MemLp f 2 (volume : Measure Vec3)) :
    MemLp (fun z : Spacetime3 ↦ ψ z.2 * f z.1) 2 (volume.restrict (univ ×ˢ Ioo 0 T)) := by
  have hψ_mem : MemLp ψ 2 (volume : Measure ℝ) := hψ.memLp_of_hasCompactSupport hψ_cs
  have hmeas : AEStronglyMeasurable (fun z : Spacetime3 ↦ ψ z.2 * f z.1)
      (volume : Measure Spacetime3) := by
    rw [Measure.volume_eq_prod]
    exact (hψ.aestronglyMeasurable.comp_snd).mul hf.aestronglyMeasurable.comp_fst
  have hvol : MemLp (fun z : Spacetime3 ↦ ψ z.2 * f z.1) 2 (volume : Measure Spacetime3) := by
    rw [MemLp, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num) hmeas]
    simp only [ENNReal.toReal_ofNat]
    rw [Measure.volume_eq_prod]
    have hcongr : (fun z : Spacetime3 ↦ ‖ψ z.2 * f z.1‖ₑ ^ (2 : ℝ)) =
        fun z : Spacetime3 ↦ ‖f z.1‖ₑ ^ (2 : ℝ) * ‖ψ z.2‖ₑ ^ (2 : ℝ) := by
      ext z
      rw [eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), mul_comm]
    rw [hcongr, lintegral_prod_mul (hf.aestronglyMeasurable.eNorm.pow_const (2 : ℝ))
      (hψ.aestronglyMeasurable.eNorm.pow_const (2 : ℝ))]
    have hf_lt : ∫⁻ x : Vec3, ‖f x‖ₑ ^ (2 : ℝ) ∂volume < ⊤ := by
      have h1 := hf.eLpNorm_lt_top
      rw [eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num)
        hf.aestronglyMeasurable] at h1
      simpa using h1
    have hψ_lt : ∫⁻ t : ℝ, ‖ψ t‖ₑ ^ (2 : ℝ) ∂volume < ⊤ := by
      have h1 := hψ_mem.eLpNorm_lt_top
      rw [eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num)
        hψ_mem.aestronglyMeasurable] at h1
      simpa using h1
    exact ENNReal.mul_lt_top hf_lt hψ_lt
  exact hvol.restrict _

private lemma norm_toLp_sq {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {f : α → E} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx, real_inner_self_eq_norm_sq]

private lemma norm_toLp_snd_fst_slab_le {T : ℝ} {ψ : ℝ → ℝ} (hψ : Continuous ψ)
    (hψ_cs : HasCompactSupport ψ) {f : Vec3 → ℝ} (hf : MemLp f 2 (volume : Measure Vec3)) :
    ‖(memLp_snd_fst_slab (T := T) hψ hψ_cs hf).toLp _‖ ≤
      ‖(hψ.memLp_of_hasCompactSupport hψ_cs : MemLp ψ 2 volume).toLp ψ‖ * ‖hf.toLp f‖ := by
  have hψ_mem : MemLp ψ 2 (volume : Measure ℝ) := hψ.memLp_of_hasCompactSupport hψ_cs
  have hsq : ‖(memLp_snd_fst_slab (T := T) hψ hψ_cs hf).toLp _‖ ^ 2 ≤
      (‖hψ_mem.toLp ψ‖ * ‖hf.toLp f‖) ^ 2 := by
    rw [norm_toLp_sq, mul_pow, norm_toLp_sq, norm_toLp_sq]
    have hint_prod : Integrable (fun z : Spacetime3 ↦ ‖ψ z.2 * f z.1‖ ^ 2)
        ((volume : Measure Vec3).prod (volume : Measure ℝ)) := by
      have h1 : (fun z : Spacetime3 ↦ ‖ψ z.2 * f z.1‖ ^ 2) =
          fun z ↦ ‖f z.1‖ ^ 2 * ‖ψ z.2‖ ^ 2 := by
        ext z; rw [norm_mul, mul_pow, mul_comm]
      rw [h1]
      exact (hf.norm.integrable_sq).mul_prod (hψ_mem.norm.integrable_sq)
    calc ∫ z in univ ×ˢ Ioo 0 T, ‖ψ z.2 * f z.1‖ ^ 2
        ≤ ∫ z : Spacetime3, ‖ψ z.2 * f z.1‖ ^ 2 :=
          setIntegral_le_integral (by rwa [Measure.volume_eq_prod])
            (Eventually.of_forall fun _ ↦ sq_nonneg _)
      _ = (∫ x : Vec3, ‖f x‖ ^ 2) * (∫ t : ℝ, ‖ψ t‖ ^ 2) := by
          rw [Measure.volume_eq_prod]
          have h1 : (fun z : Spacetime3 ↦ ‖ψ z.2 * f z.1‖ ^ 2) =
              fun z ↦ ‖f z.1‖ ^ 2 * ‖ψ z.2‖ ^ 2 := by
            ext z; rw [norm_mul, mul_pow, mul_comm]
          rw [h1]
          exact integral_prod_mul (fun x : Vec3 ↦ ‖f x‖ ^ 2) (fun t : ℝ ↦ ‖ψ t‖ ^ 2)
      _ = (∫ t : ℝ, ‖ψ t‖ ^ 2) * (∫ x : Vec3, ‖f x‖ ^ 2) := mul_comm _ _
  have hnonneg : 0 ≤ ‖hψ_mem.toLp ψ‖ * ‖hf.toLp f‖ :=
    mul_nonneg (norm_nonneg _) (norm_nonneg _)
  nlinarith [norm_nonneg ((memLp_snd_fst_slab (T := T) hψ hψ_cs hf).toLp _),
    sq_nonneg (‖(memLp_snd_fst_slab (T := T) hψ hψ_cs hf).toLp _‖ -
      ‖hψ_mem.toLp ψ‖ * ‖hf.toLp f‖)]

private lemma tendsto_finsetSum {α ι : Type*} {l : Filter α} (s : Finset ι)
    {f : ι → α → ℝ} {g : ι → ℝ} (h : ∀ i ∈ s, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

private lemma integrableOn_mul_snd_fst_slab {T : ℝ} {h : Spacetime3 → ℝ}
    (hh : MemLp h 2 (volume.restrict (univ ×ˢ Ioo 0 T)))
    {ψ : ℝ → ℝ} (hψ : Continuous ψ) (hψ_cs : HasCompactSupport ψ)
    {f : Vec3 → ℝ} (hf : MemLp f 2 (volume : Measure Vec3)) :
    IntegrableOn (fun z : Spacetime3 ↦ h z * (ψ z.2 * f z.1)) (univ ×ˢ Ioo 0 T) volume :=
  hh.integrable_mul (memLp_snd_fst_slab (T := T) hψ hψ_cs hf)

private lemma tendsto_slab_integral_mul_snd_fst {T : ℝ} {h : Spacetime3 → ℝ}
    (hh : MemLp h 2 (volume.restrict (univ ×ˢ Ioo 0 T)))
    {ψ : ℝ → ℝ} (hψ : Continuous ψ) (hψ_cs : HasCompactSupport ψ)
    {ι : Type*} {l : Filter ι} {f : ι → Vec3 → ℝ} {f₀ : Vec3 → ℝ}
    (hf : ∀ i, MemLp (f i) 2 (volume : Measure Vec3))
    (hf₀ : MemLp f₀ 2 (volume : Measure Vec3))
    (htend : Tendsto (fun i ↦ (hf i).toLp (f i)) l (𝓝 (hf₀.toLp f₀))) :
    Tendsto (fun i ↦ ∫ z in univ ×ˢ Ioo 0 T, h z * (ψ z.2 * f i z.1)) l
      (𝓝 (∫ z in univ ×ˢ Ioo 0 T, h z * (ψ z.2 * f₀ z.1))) := by
  have hψ_mem : MemLp ψ 2 (volume : Measure ℝ) := hψ.memLp_of_hasCompactSupport hψ_cs
  let C : ℝ := ‖hh.toLp h‖ * ‖hψ_mem.toLp ψ‖
  have hdist : ∀ i, dist (∫ z in univ ×ˢ Ioo 0 T, h z * (ψ z.2 * f i z.1))
      (∫ z in univ ×ˢ Ioo 0 T, h z * (ψ z.2 * f₀ z.1)) ≤
      C * ‖(hf i).toLp (f i) - hf₀.toLp f₀‖ := fun i ↦ by
    rw [Real.dist_eq, ← integral_sub (integrableOn_mul_snd_fst_slab hh hψ hψ_cs (hf i))
      (integrableOn_mul_snd_fst_slab hh hψ hψ_cs hf₀)]
    have hsub_eq : ∫ z in univ ×ˢ Ioo 0 T,
          (h z * (ψ z.2 * f i z.1) - h z * (ψ z.2 * f₀ z.1)) =
        ⟪hh.toLp h, (memLp_snd_fst_slab (T := T) hψ hψ_cs ((hf i).sub hf₀)).toLp _⟫ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hh.coeFn_toLp,
        (memLp_snd_fst_slab (T := T) hψ hψ_cs ((hf i).sub hf₀)).coeFn_toLp] with z hz1 hz2
      rw [hz1, hz2, real_inner_eq_re_inner]
      simp only [RCLike.inner_apply, conj_trivial, RCLike.re_to_real, Pi.sub_apply]
      ring
    rw [hsub_eq]
    calc |⟪hh.toLp h, (memLp_snd_fst_slab (T := T) hψ hψ_cs ((hf i).sub hf₀)).toLp _⟫|
        ≤ ‖hh.toLp h‖ *
            ‖(memLp_snd_fst_slab (T := T) hψ hψ_cs ((hf i).sub hf₀)).toLp _‖ :=
          abs_real_inner_le_norm _ _
      _ ≤ ‖hh.toLp h‖ * (‖hψ_mem.toLp ψ‖ * ‖((hf i).sub hf₀).toLp _‖) :=
          mul_le_mul_of_nonneg_left
            (norm_toLp_snd_fst_slab_le (T := T) hψ hψ_cs ((hf i).sub hf₀)) (norm_nonneg _)
      _ = C * ‖(hf i).toLp (f i) - hf₀.toLp f₀‖ := by
          rw [MemLp.toLp_sub (hf i) hf₀, mul_assoc]
  have hnorm_tend : Tendsto (fun i ↦ C * ‖(hf i).toLp (f i) - hf₀.toLp f₀‖) l (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_iff_norm_sub_tendsto_zero.mp htend).const_mul C
  exact tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ ↦ dist_nonneg) hdist hnorm_tend)

/-! ### Vanishing of solenoidal, divergence-free, and viscous Helmholtz terms -/

private def openIoo0 (T : ℝ) : Opens ℝ := ⟨Ioo 0 T, isOpen_Ioo⟩

private def slabMomPairing (T : ℝ) (u : Spacetime3 → Vec3) (G : Spacetime3 → VelGrad3)
    (b : 𝓓(openIoo0 T, ℝ)) (F : 𝓢(Vec3, Vec3)) : ℝ :=
  -(∑ i : Fin 3, ∫ z in univ ×ˢ Ioo 0 T, u z i * (deriv b z.2 * F z.1 i)) +
    (∑ i : Fin 3, ∑ j : Fin 3,
      ∫ z in univ ×ˢ Ioo 0 T,
        G z i j * (b z.2 * ∂_{single j (1 : ℝ)} (F.postcompCLM (coordCLM i)) z.1)) -
    (∑ i : Fin 3, ∑ j : Fin 3,
      ∫ z in univ ×ˢ Ioo 0 T,
        (u z i * u z j) * (b z.2 * ∂_{single j (1 : ℝ)} (F.postcompCLM (coordCLM i)) z.1))

private lemma memLp_velGrad_slab {T : ℝ} {G : Spacetime3 → VelGrad3}
    (hG_meas : AEStronglyMeasurable G (volume.restrict (univ ×ˢ Ioo 0 T)))
    (hG_int : IntegrableOn (fun z ↦ velGradNormSq (G z)) (univ ×ˢ Ioo 0 T) volume)
    (i j : Fin 3) :
    MemLp (fun z ↦ G z i j) 2 (volume.restrict (univ ×ˢ Ioo 0 T)) := by
  have hm : AEStronglyMeasurable (fun z ↦ G z i j) (volume.restrict (univ ×ˢ Ioo 0 T)) :=
    (continuous_apply j).comp_aestronglyMeasurable
      ((continuous_apply i).comp_aestronglyMeasurable hG_meas)
  refine (memLp_two_iff_integrable_sq hm).mpr (hG_int.mono' (hm.pow 2) ?_)
  filter_upwards with z
  rw [Real.norm_of_nonneg (sq_nonneg _), velGradNormSq_apply]
  exact (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i))

private lemma continuous_deriv_testFunc {T : ℝ} (b : 𝓓(openIoo0 T, ℝ)) :
    Continuous (deriv (b : ℝ → ℝ)) :=
  b.contDiff.continuous_deriv (by simp)

private lemma hasCompactSupport_deriv_testFunc {T : ℝ} (b : 𝓓(openIoo0 T, ℝ)) :
    HasCompactSupport (deriv (b : ℝ → ℝ)) :=
  HasCompactSupport.of_support_subset_isCompact b.hasCompactSupport.isCompact
    ((subset_tsupport _).trans tsupport_deriv_subset)

private lemma slabMomPairing_add {T : ℝ} {u : Spacetime3 → Vec3} {G : Spacetime3 → VelGrad3}
    (hu2 : MemLp u 2 (volume.restrict (univ ×ˢ Ioo 0 T)))
    (hquad : ∀ i j, MemLp (fun z ↦ u z i * u z j) 2 (volume.restrict (univ ×ˢ Ioo 0 T)))
    (hG2 : ∀ i j, MemLp (fun z ↦ G z i j) 2 (volume.restrict (univ ×ˢ Ioo 0 T)))
    (b : 𝓓(openIoo0 T, ℝ)) (F₁ F₂ : 𝓢(Vec3, Vec3)) :
    slabMomPairing T u G b (F₁ + F₂) =
      slabMomPairing T u G b F₁ + slabMomPairing T u G b F₂ := by
  have hb'c := continuous_deriv_testFunc b
  have hb'cs := hasCompactSupport_deriv_testFunc b
  have hui : ∀ i, MemLp (fun z ↦ u z i) 2 (volume.restrict (univ ×ˢ Ioo 0 T)) :=
    fun i ↦ (coordCLM i).comp_memLp' hu2
  have h1 : (∑ i : Fin 3, ∫ z in univ ×ˢ Ioo 0 T, u z i * (deriv b z.2 * (F₁ + F₂) z.1 i)) =
      (∑ i : Fin 3, ∫ z in univ ×ˢ Ioo 0 T, u z i * (deriv b z.2 * F₁ z.1 i)) +
      (∑ i : Fin 3, ∫ z in univ ×ˢ Ioo 0 T, u z i * (deriv b z.2 * F₂ z.1 i)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hfun : (fun z : Spacetime3 ↦ u z i * (deriv b z.2 * (F₁ + F₂) z.1 i)) =
        fun z ↦ u z i * (deriv b z.2 * F₁ z.1 i) + u z i * (deriv b z.2 * F₂ z.1 i) := by
      ext z; simp only [add_apply, PiLp.add_apply]; ring
    have hi1 : IntegrableOn (fun z : Spacetime3 ↦ u z i * (deriv b z.2 * F₁ z.1 i))
        (univ ×ˢ Ioo 0 T) volume :=
      integrableOn_mul_snd_fst_slab (hui i) hb'c hb'cs
        ((F₁.postcompCLM (coordCLM i)).memLp 2 volume)
    have hi2 : IntegrableOn (fun z : Spacetime3 ↦ u z i * (deriv b z.2 * F₂ z.1 i))
        (univ ×ˢ Ioo 0 T) volume :=
      integrableOn_mul_snd_fst_slab (hui i) hb'c hb'cs
        ((F₂.postcompCLM (coordCLM i)).memLp 2 volume)
    rw [hfun]
    exact integral_add hi1 hi2
  have h2 : ∀ (H : Fin 3 → Fin 3 → Spacetime3 → ℝ),
      (∀ i j, MemLp (H i j) 2 (volume.restrict (univ ×ˢ Ioo 0 T))) →
      (∑ i : Fin 3, ∑ j : Fin 3, ∫ z in univ ×ˢ Ioo 0 T,
        H i j z * (b z.2 * ∂_{single j (1 : ℝ)} ((F₁ + F₂).postcompCLM (coordCLM i)) z.1)) =
      (∑ i : Fin 3, ∑ j : Fin 3, ∫ z in univ ×ˢ Ioo 0 T,
        H i j z * (b z.2 * ∂_{single j (1 : ℝ)} (F₁.postcompCLM (coordCLM i)) z.1)) +
      (∑ i : Fin 3, ∑ j : Fin 3, ∫ z in univ ×ˢ Ioo 0 T,
        H i j z * (b z.2 * ∂_{single j (1 : ℝ)} (F₂.postcompCLM (coordCLM i)) z.1)) := by
    intro H hH
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hfun : (fun z : Spacetime3 ↦
          H i j z * (b z.2 * ∂_{single j (1 : ℝ)} ((F₁ + F₂).postcompCLM (coordCLM i)) z.1)) =
        fun z ↦ H i j z * (b z.2 * ∂_{single j (1 : ℝ)} (F₁.postcompCLM (coordCLM i)) z.1) +
          H i j z * (b z.2 * ∂_{single j (1 : ℝ)} (F₂.postcompCLM (coordCLM i)) z.1) := by
      ext z; rw [map_add, LineDeriv.lineDerivOp_add, add_apply]; ring
    rw [hfun, integral_add
      (integrableOn_mul_snd_fst_slab (hH i j) b.continuous b.hasCompactSupport
        ((∂_{single j (1 : ℝ)} (F₁.postcompCLM (coordCLM i))).memLp 2 volume))
      (integrableOn_mul_snd_fst_slab (hH i j) b.continuous b.hasCompactSupport
        ((∂_{single j (1 : ℝ)} (F₂.postcompCLM (coordCLM i))).memLp 2 volume))]
  simp only [slabMomPairing, h1, h2 _ hG2, h2 _ hquad]
  ring

private lemma tendsto_slabMomPairing {T : ℝ} {u : Spacetime3 → Vec3} {G : Spacetime3 → VelGrad3}
    (hu2 : MemLp u 2 (volume.restrict (univ ×ˢ Ioo 0 T)))
    (hquad : ∀ i j, MemLp (fun z ↦ u z i * u z j) 2 (volume.restrict (univ ×ˢ Ioo 0 T)))
    (hG2 : ∀ i j, MemLp (fun z ↦ G z i j) 2 (volume.restrict (univ ×ˢ Ioo 0 T)))
    (b : 𝓓(openIoo0 T, ℝ))
    {ι : Type*} {l : Filter ι} {F : ι → 𝓢(Vec3, Vec3)} {F₀ : 𝓢(Vec3, Vec3)}
    (hF : ∀ i : Fin 3,
      Tendsto (fun k ↦ ((F k).postcompCLM (coordCLM i)).toLp 2 (volume : Measure Vec3))
        l (𝓝 ((F₀.postcompCLM (coordCLM i)).toLp 2 (volume : Measure Vec3))))
    (hdF : ∀ i j : Fin 3,
      Tendsto (fun k ↦ (∂_{single j (1 : ℝ)} ((F k).postcompCLM (coordCLM i))).toLp 2
          (volume : Measure Vec3))
        l (𝓝 ((∂_{single j (1 : ℝ)} (F₀.postcompCLM (coordCLM i))).toLp 2
          (volume : Measure Vec3)))) :
    Tendsto (fun k ↦ slabMomPairing T u G b (F k)) l (𝓝 (slabMomPairing T u G b F₀)) := by
  have hb'c := continuous_deriv_testFunc b
  have hb'cs := hasCompactSupport_deriv_testFunc b
  have hui : ∀ i, MemLp (fun z ↦ u z i) 2 (volume.restrict (univ ×ˢ Ioo 0 T)) :=
    fun i ↦ (coordCLM i).comp_memLp' hu2
  have ht1 : Tendsto
      (fun k ↦ ∑ i : Fin 3, ∫ z in univ ×ˢ Ioo 0 T, u z i * (deriv b z.2 * F k z.1 i)) l
      (𝓝 (∑ i : Fin 3, ∫ z in univ ×ˢ Ioo 0 T, u z i * (deriv b z.2 * F₀ z.1 i))) :=
    tendsto_finsetSum Finset.univ fun i _ ↦
      tendsto_slab_integral_mul_snd_fst (hui i) hb'c hb'cs
        (fun k ↦ ((F k).postcompCLM (coordCLM i)).memLp 2 volume)
        ((F₀.postcompCLM (coordCLM i)).memLp 2 volume) (hF i)
  have ht2 : Tendsto
      (fun k ↦ ∑ i : Fin 3, ∑ j : Fin 3, ∫ z in univ ×ˢ Ioo 0 T,
        G z i j * (b z.2 * ∂_{single j (1 : ℝ)} ((F k).postcompCLM (coordCLM i)) z.1)) l
      (𝓝 (∑ i : Fin 3, ∑ j : Fin 3, ∫ z in univ ×ˢ Ioo 0 T,
        G z i j * (b z.2 * ∂_{single j (1 : ℝ)} (F₀.postcompCLM (coordCLM i)) z.1))) :=
    tendsto_finsetSum Finset.univ fun i _ ↦ tendsto_finsetSum Finset.univ fun j _ ↦
      tendsto_slab_integral_mul_snd_fst (hG2 i j) b.continuous b.hasCompactSupport
        (fun k ↦ (∂_{single j (1 : ℝ)} ((F k).postcompCLM (coordCLM i))).memLp 2 volume)
        ((∂_{single j (1 : ℝ)} (F₀.postcompCLM (coordCLM i))).memLp 2 volume) (hdF i j)
  have ht3 : Tendsto
      (fun k ↦ ∑ i : Fin 3, ∑ j : Fin 3, ∫ z in univ ×ˢ Ioo 0 T,
        (u z i * u z j) * (b z.2 * ∂_{single j (1 : ℝ)} ((F k).postcompCLM (coordCLM i)) z.1)) l
      (𝓝 (∑ i : Fin 3, ∑ j : Fin 3, ∫ z in univ ×ˢ Ioo 0 T,
        (u z i * u z j) * (b z.2 * ∂_{single j (1 : ℝ)} (F₀.postcompCLM (coordCLM i)) z.1))) :=
    tendsto_finsetSum Finset.univ fun i _ ↦ tendsto_finsetSum Finset.univ fun j _ ↦
      tendsto_slab_integral_mul_snd_fst (hquad i j) b.continuous b.hasCompactSupport
        (fun k ↦ (∂_{single j (1 : ℝ)} ((F k).postcompCLM (coordCLM i))).memLp 2 volume)
        ((∂_{single j (1 : ℝ)} (F₀.postcompCLM (coordCLM i))).memLp 2 volume) (hdF i j)
  exact (ht1.neg.add ht2).sub ht3

private lemma slabMomPairing_eq_integral_of_compact {T : ℝ} {u : Spacetime3 → Vec3}
    {G : Spacetime3 → VelGrad3}
    (hu2 : MemLp u 2 (volume.restrict (univ ×ˢ Ioo 0 T)))
    (hquad : ∀ i j, MemLp (fun z ↦ u z i * u z j) 2 (volume.restrict (univ ×ˢ Ioo 0 T)))
    (hG2 : ∀ i j, MemLp (fun z ↦ G z i j) 2 (volume.restrict (univ ×ˢ Ioo 0 T)))
    (b : 𝓓(openIoo0 T, ℝ)) (F : 𝓢(Vec3, Vec3)) :
    let ψ : Spacetime3 → Vec3 := fun z ↦ b z.2 • F z.1
    slabMomPairing T u G b F =
      ∫ z in univ ×ˢ Ioo 0 T,
        (-⟪u z, timeDerivSpacetime ψ z⟫ +
          velGradPairing (G z) (spatialVelGrad ψ z) -
          convPairing (u z) (spatialVelGrad ψ z)) := by
  intro ψ
  have hb'c := continuous_deriv_testFunc b
  have hb'cs := hasCompactSupport_deriv_testFunc b
  have hui : ∀ i, MemLp (fun z ↦ u z i) 2 (volume.restrict (univ ×ˢ Ioo 0 T)) :=
    fun i ↦ (coordCLM i).comp_memLp' hu2
  have hdt : ∀ z : Spacetime3, timeDerivSpacetime ψ z = deriv (b : ℝ → ℝ) z.2 • F z.1 := by
    intro z
    rw [timeDerivSpacetime_apply]
    exact (((b.contDiff.differentiable (by simp) z.2).hasDerivAt).smul_const (F z.1)).deriv
  have hgrad : ∀ z : Spacetime3, ∀ i j : Fin 3,
      spatialVelGrad ψ z i j = b z.2 * ∂_{single j (1 : ℝ)} (F.postcompCLM (coordCLM i)) z.1 := by
    intro z i j
    rw [spatialVelGrad_apply]
    have hfun : (fun x : Vec3 ↦ ψ (x, z.2) i) = fun x ↦ b z.2 * F x i := by
      ext x; simp [ψ]
    rw [hfun]
    have hj : ∇ (fun x ↦ b z.2 * F x i) z.1 j =
        ⟪∇ (fun x ↦ b z.2 * F x i) z.1, single j (1 : ℝ)⟫ := by
      rw [PiLp.inner_apply]; simp
    rw [hj, inner_gradient_left]
    have hfd := ((F.postcompCLM (coordCLM i)).differentiableAt (x := z.1)).hasFDerivAt.const_mul
      (b z.2)
    have hcomp : (fun x ↦ b z.2 * F x i) = fun x ↦ b z.2 * (F.postcompCLM (coordCLM i)) x := rfl
    rw [hcomp, hfd.fderiv, smul_apply, smul_eq_mul,
      SchwartzMap.lineDerivOp_apply_eq_fderiv]
  have hcongr1 : (fun z : Spacetime3 ↦ -⟪u z, timeDerivSpacetime ψ z⟫) =
      fun z ↦ -(∑ i : Fin 3, u z i * (deriv b z.2 * F z.1 i)) := by
    ext z; rw [hdt z, PiLp.inner_apply]; simp [mul_comm]
  have hcongr2 : (fun z : Spacetime3 ↦ velGradPairing (G z) (spatialVelGrad ψ z)) =
      fun z ↦ ∑ i : Fin 3, ∑ j : Fin 3,
        G z i j * (b z.2 * ∂_{single j (1 : ℝ)} (F.postcompCLM (coordCLM i)) z.1) := by
    ext z; simp only [velGradPairing_apply, hgrad]
  have hcongr3 : (fun z : Spacetime3 ↦ convPairing (u z) (spatialVelGrad ψ z)) =
      fun z ↦ ∑ i : Fin 3, ∑ j : Fin 3,
        (u z i * u z j) * (b z.2 * ∂_{single j (1 : ℝ)} (F.postcompCLM (coordCLM i)) z.1) := by
    ext z; simp only [convPairing_apply, hgrad]
  have hint1_i : ∀ i : Fin 3, IntegrableOn
      (fun z : Spacetime3 ↦ u z i * (deriv b z.2 * F z.1 i)) (univ ×ˢ Ioo 0 T) volume := fun i ↦
    integrableOn_mul_snd_fst_slab (hui i) hb'c hb'cs ((F.postcompCLM (coordCLM i)).memLp 2 volume)
  have hint2_ij : ∀ i j : Fin 3, IntegrableOn
      (fun z : Spacetime3 ↦
        G z i j * (b z.2 * ∂_{single j (1 : ℝ)} (F.postcompCLM (coordCLM i)) z.1))
      (univ ×ˢ Ioo 0 T) volume := fun i j ↦
    integrableOn_mul_snd_fst_slab (hG2 i j) b.continuous b.hasCompactSupport
      ((∂_{single j (1 : ℝ)} (F.postcompCLM (coordCLM i))).memLp 2 volume)
  have hint3_ij : ∀ i j : Fin 3, IntegrableOn
      (fun z : Spacetime3 ↦
        (u z i * u z j) * (b z.2 * ∂_{single j (1 : ℝ)} (F.postcompCLM (coordCLM i)) z.1))
      (univ ×ˢ Ioo 0 T) volume := fun i j ↦
    integrableOn_mul_snd_fst_slab (hquad i j) b.continuous b.hasCompactSupport
      ((∂_{single j (1 : ℝ)} (F.postcompCLM (coordCLM i))).memLp 2 volume)
  have hint1 : IntegrableOn (fun z ↦ -⟪u z, timeDerivSpacetime ψ z⟫) (univ ×ˢ Ioo 0 T) volume := by
    rw [hcongr1]; exact (integrable_finsetSum _ fun i _ ↦ hint1_i i).neg
  have hint2 : IntegrableOn (fun z ↦ velGradPairing (G z) (spatialVelGrad ψ z))
      (univ ×ˢ Ioo 0 T) volume := by
    rw [hcongr2]
    exact integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint2_ij i j
  have hint3 : IntegrableOn (fun z ↦ convPairing (u z) (spatialVelGrad ψ z))
      (univ ×ˢ Ioo 0 T) volume := by
    rw [hcongr3]
    exact integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint3_ij i j
  have hsplit : ∫ z in univ ×ˢ Ioo 0 T,
        (-⟪u z, timeDerivSpacetime ψ z⟫ + velGradPairing (G z) (spatialVelGrad ψ z) -
          convPairing (u z) (spatialVelGrad ψ z)) =
      (∫ z in univ ×ˢ Ioo 0 T, -⟪u z, timeDerivSpacetime ψ z⟫) +
        (∫ z in univ ×ˢ Ioo 0 T, velGradPairing (G z) (spatialVelGrad ψ z)) -
        (∫ z in univ ×ˢ Ioo 0 T, convPairing (u z) (spatialVelGrad ψ z)) := by
    have h12 : IntegrableOn (fun z ↦ -⟪u z, timeDerivSpacetime ψ z⟫ +
        velGradPairing (G z) (spatialVelGrad ψ z)) (univ ×ˢ Ioo 0 T) volume := hint1.add hint2
    rw [integral_sub h12 hint3, integral_add hint1 hint2]
  rw [hsplit]
  simp only [slabMomPairing]
  congr 1
  · congr 1
    · rw [hcongr1, integral_neg, integral_finsetSum _ fun i _ ↦ hint1_i i]
    · rw [hcongr2, integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint2_ij i j]
      exact Finset.sum_congr rfl fun i _ ↦ (integral_finsetSum _ fun j _ ↦ hint2_ij i j).symm
  · rw [hcongr3, integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint3_ij i j]
    exact Finset.sum_congr rfl fun i _ ↦ (integral_finsetSum _ fun j _ ↦ hint3_ij i j).symm

private lemma slabMomPairing_schwartzCurl_eq_zero {T : ℝ} {u : Spacetime3 → Vec3}
    {G : Spacetime3 → VelGrad3}
    (hu2 : MemLp u 2 (volume.restrict (univ ×ˢ Ioo 0 T)))
    (hquad : ∀ i j, MemLp (fun z ↦ u z i * u z j) 2 (volume.restrict (univ ×ˢ Ioo 0 T)))
    (hG2 : ∀ i j, MemLp (fun z ↦ G z i j) 2 (volume.restrict (univ ×ˢ Ioo 0 T)))
    (hmom_sol : ∀ ψ, IsSolenoidalTestOnSlab 0 T ψ →
      IntegrableOn (fun z ↦ -⟪u z, timeDerivSpacetime ψ z⟫ +
        velGradPairing (G z) (spatialVelGrad ψ z) -
        convPairing (u z) (spatialVelGrad ψ z)) (univ ×ˢ Ioo 0 T) volume ∧
      ∫ z in univ ×ˢ Ioo 0 T,
        (-⟪u z, timeDerivSpacetime ψ z⟫ + velGradPairing (G z) (spatialVelGrad ψ z) -
          convPairing (u z) (spatialVelGrad ψ z)) = 0)
    (b : 𝓓(openIoo0 T, ℝ)) (B : 𝓢(Vec3, Vec3)) :
    slabMomPairing T u G b (schwartzCurl B) = 0 := by
  let χ : ContDiffBump (0 : Vec3) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let BR : ℝ → 𝓢(Vec3, Vec3) := fun R ↦
    SchwartzMap.smulLeftCLM Vec3 (fun y ↦ χ (R⁻¹ • y)) B
  have hBR_tend : Tendsto BR atTop (𝓝 B) := by
    have hbdd : ∀ i, ∃ M, ∀ x : Vec3, ‖iteratedFDeriv ℝ i χ x‖ ≤ M := fun i ↦ by
      obtain ⟨M, _, hM⟩ := χ.hasCompactSupport.exists_bound_iteratedFDeriv χ.contDiff i
      exact ⟨M, hM i le_rfl⟩
    exact SchwartzMap.tendsto_smulLeftCLM_comp_inv_smul_atTop χ.contDiff hbdd χ.eventuallyEq_one B
  have hcurl_tend : Tendsto (fun R ↦ schwartzCurl (BR R)) atTop (𝓝 (schwartzCurl B)) :=
    (schwartzCurl.continuous.tendsto B).comp hBR_tend
  have hF_tend : ∀ i : Fin 3, Tendsto
      (fun R ↦ ((schwartzCurl (BR R)).postcompCLM (coordCLM i)).toLp 2 (volume : Measure Vec3))
      atTop (𝓝 (((schwartzCurl B).postcompCLM (coordCLM i)).toLp 2 (volume : Measure Vec3))) :=
    fun i ↦ (((SchwartzMap.toLpCLM ℝ ℝ 2 (volume : Measure Vec3)).comp
      (SchwartzMap.postcompCLM (coordCLM i))).continuous.tendsto _).comp hcurl_tend
  have hdF_tend : ∀ i j : Fin 3, Tendsto
      (fun R ↦ (∂_{single j (1 : ℝ)} ((schwartzCurl (BR R)).postcompCLM (coordCLM i))).toLp 2
        (volume : Measure Vec3))
      atTop (𝓝 ((∂_{single j (1 : ℝ)} ((schwartzCurl B).postcompCLM (coordCLM i))).toLp 2
        (volume : Measure Vec3))) :=
    fun i j ↦ (((SchwartzMap.toLpCLM ℝ ℝ 2 (volume : Measure Vec3)).comp
      ((LineDeriv.lineDerivOpCLM ℝ 𝓢(Vec3, ℝ) (single j (1 : ℝ))).comp
        (SchwartzMap.postcompCLM (coordCLM i)))).continuous.tendsto _).comp hcurl_tend
  have hpair_tend := tendsto_slabMomPairing hu2 hquad hG2 b hF_tend hdF_tend
  have hzero : ∀ᶠ R : ℝ in atTop, slabMomPairing T u G b (schwartzCurl (BR R)) = 0 := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    have hBR_cs : HasCompactSupport (BR R : Vec3 → Vec3) :=
      SchwartzMap.hasCompactSupport_smulLeftCLM_comp_inv_smul χ.hasCompactSupport hR.ne' B
    have hcurl_cs : HasCompactSupport (schwartzCurl (BR R) : Vec3 → Vec3) :=
      hasCompactSupport_schwartzCurl hBR_cs
    let ψ : Spacetime3 → Vec3 := fun z ↦ b z.2 • schwartzCurl (BR R) z.1
    have hsol : IsSolenoidalTestOnSlab 0 T ψ := by
      have hsupp : Function.support ψ ⊆
          tsupport (schwartzCurl (BR R) : Vec3 → Vec3) ×ˢ tsupport (b : ℝ → ℝ) := by
        intro z hz
        have hb0 : b z.2 ≠ 0 := fun h ↦ hz (show b z.2 • schwartzCurl (BR R) z.1 = 0 by
          rw [h, zero_smul])
        have hc0 : schwartzCurl (BR R) z.1 ≠ 0 := fun h ↦
          hz (show b z.2 • schwartzCurl (BR R) z.1 = 0 by rw [h, smul_zero])
        exact ⟨subset_tsupport _ hc0, subset_tsupport _ hb0⟩
      rw [isSolenoidalTestOnSlab_def]
      refine ⟨(b.contDiff.comp contDiff_snd).smul
          (((schwartzCurl (BR R)).smooth ⊤).comp contDiff_fst),
        HasCompactSupport.of_support_subset_isCompact
          (hcurl_cs.isCompact.prod b.hasCompactSupport.isCompact) hsupp,
        (closure_minimal hsupp ((isClosed_tsupport _).prod (isClosed_tsupport _))).trans
          (prod_mono (subset_univ _) b.tsupport_subset), ?_⟩
      intro z
      have hfun : (fun x : Vec3 ↦ ψ (x, z.2)) = fun x ↦ b z.2 • vecCurl (BR R) x := by
        ext x; simp [ψ, schwartzCurl_apply]
      rw [hfun, spatialDiv_apply]
      have hsum : ∑ i : Fin 3, fderiv ℝ (fun y ↦ (b z.2 • vecCurl (BR R) y) i) z.1 (single i 1) =
          b z.2 * spatialDiv (vecCurl (BR R)) z.1 := by
        rw [spatialDiv_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hd : DifferentiableAt ℝ (fun y ↦ vecCurl (BR R) y i) z.1 := by
          have hfun2 : (fun y ↦ vecCurl (BR R) y i) =
              ⇑((schwartzCurl (BR R)).postcompCLM (coordCLM i)) := by
            ext y; simp [schwartzCurl_apply, coordCLM]
          rw [hfun2]
          exact ((schwartzCurl (BR R)).postcompCLM (coordCLM i)).differentiableAt
        have hcomp : (fun y ↦ (b z.2 • vecCurl (BR R) y) i) =
            fun y ↦ b z.2 * vecCurl (BR R) y i := rfl
        rw [hcomp, (hd.hasFDerivAt.const_mul (b z.2)).fderiv,
          smul_apply, smul_eq_mul]
      rw [hsum, sh_sDiv_vecCurl_zero ((BR R).smooth 2) z.1, mul_zero]
    rw [slabMomPairing_eq_integral_of_compact hu2 hquad hG2 b (schwartzCurl (BR R))]
    exact (hmom_sol ψ hsol).2
  exact tendsto_nhds_unique hpair_tend (tendsto_const_nhds.congr' (hzero.mono fun _ h ↦ h.symm))

private lemma sum_integral_velGrad_hessian_eq_zero {w : Vec3 → Vec3} {H : Vec3 → VelGrad3}
    (hw_lp : MemLp w 2 (volume : Measure Vec3))
    (hH_lp : ∀ i j, MemLp (fun x ↦ H x i j) 2 (volume : Measure Vec3))
    (hdiv : IsDistributionalDivFreeOn univ w)
    (hgrad : HasWeakVelGradOn univ w H)
    (φ : 𝓢(Vec3, ℝ)) (hφ_cs : HasCompactSupport (φ : Vec3 → ℝ)) :
    ∑ i : Fin 3, ∑ j : Fin 3,
      ∫ x : Vec3, H x i j * ∂_{single j (1 : ℝ)} (∂_{single i (1 : ℝ)} φ) x = 0 := by
  have hwi : ∀ i, MemLp (fun x ↦ w x i) 2 (volume : Measure Vec3) :=
    fun i ↦ (coordCLM i).comp_memLp' hw_lp
  have hstep : ∀ i j : Fin 3,
      ∫ x : Vec3, H x i j * ∂_{single j (1 : ℝ)} (∂_{single i (1 : ℝ)} φ) x =
        -∫ x : Vec3, w x i * ∂_{single j (1 : ℝ)}
          (∂_{single j (1 : ℝ)} (∂_{single i (1 : ℝ)} φ)) x := by
    intro i j
    set η : 𝓢(Vec3, ℝ) := ∂_{single j (1 : ℝ)} (∂_{single i (1 : ℝ)} φ)
    have hη_cs : HasCompactSupport (η : Vec3 → ℝ) := by
      have h1 : tsupport (η : 𝓢(Vec3, ℝ)) ⊆ tsupport (∂_{single i (1 : ℝ)} φ : 𝓢(Vec3, ℝ)) :=
        SchwartzMap.tsupport_lineDerivOp_subset (single j (1 : ℝ)) (∂_{single i (1 : ℝ)} φ)
      have h2 : tsupport (∂_{single i (1 : ℝ)} φ : 𝓢(Vec3, ℝ)) ⊆ tsupport (φ : 𝓢(Vec3, ℝ)) :=
        SchwartzMap.tsupport_lineDerivOp_subset (single i (1 : ℝ)) φ
      exact HasCompactSupport.of_support_subset_isCompact hφ_cs.isCompact
        ((subset_tsupport _).trans (h1.trans h2))
    have hibp := hgrad.2.2 i η (η.smooth ⊤) hη_cs (subset_univ _)
    simp only [Measure.restrict_univ] at hibp
    have hintL : Integrable (fun x : Vec3 ↦ w x i • ∇ (η : Vec3 → ℝ) x) volume := by
      refine integrable_piLp_iff.mpr fun k ↦ ?_
      have hcoord : (fun x : Vec3 ↦ (w x i • ∇ (η : Vec3 → ℝ) x) k) =
          fun x ↦ w x i * ∂_{single k (1 : ℝ)} η x := by
        ext x
        rw [PiLp.smul_apply, smul_eq_mul, SchwartzMap.lineDerivOp_apply_eq_fderiv]
        have hk : ∇ (η : Vec3 → ℝ) x k = ⟪∇ (η : Vec3 → ℝ) x, single k (1 : ℝ)⟫ := by
          rw [PiLp.inner_apply]; simp
        rw [hk, inner_gradient_left]
      rw [hcoord]
      exact (hwi i).integrable_mul ((∂_{single k (1 : ℝ)} η).memLp 2 volume)
    have hintR : Integrable (fun x : Vec3 ↦ η x • WithLp.toLp 2 (H x i)) volume := by
      refine integrable_piLp_iff.mpr fun k ↦ ?_
      have hmul : (fun x : Vec3 ↦ (η x • WithLp.toLp 2 (H x i)) k) =
          fun x ↦ H x i k * η x := by
        ext x; rw [PiLp.smul_apply, smul_eq_mul, mul_comm]
      rw [hmul]
      exact (hH_lp i k).integrable_mul (η.memLp 2 volume)
    have hj := congrArg (fun v : Vec3 ↦ v j) hibp
    rw [PiLp.neg_apply, eval_integral_piLp (integrable_piLp_iff.mp hintL) j,
      eval_integral_piLp (integrable_piLp_iff.mp hintR) j] at hj
    have hL : (fun x : Vec3 ↦ (w x i • ∇ (η : Vec3 → ℝ) x) j) =
        fun x ↦ w x i * ∂_{single j (1 : ℝ)} η x := by
      ext x
      rw [PiLp.smul_apply, smul_eq_mul, SchwartzMap.lineDerivOp_apply_eq_fderiv]
      have hk : ∇ (η : Vec3 → ℝ) x j = ⟪∇ (η : Vec3 → ℝ) x, single j (1 : ℝ)⟫ := by
        rw [PiLp.inner_apply]; simp
      rw [hk, inner_gradient_left]
    have hR : (fun x : Vec3 ↦ (η x • WithLp.toLp 2 (H x i)) j) =
        fun x ↦ H x i j * η x := by
      ext x; rw [PiLp.smul_apply, smul_eq_mul, mul_comm]
    rw [hL, hR] at hj
    linarith
  simp_rw [hstep, Finset.sum_neg_distrib]
  rw [neg_eq_zero]
  have hinner : ∀ i : Fin 3,
      (∑ j : Fin 3, ∫ x : Vec3,
          w x i * ∂_{single j (1 : ℝ)} (∂_{single j (1 : ℝ)} (∂_{single i (1 : ℝ)} φ)) x) =
        ∫ x : Vec3, w x i * ∂_{single i (1 : ℝ)} (Δ φ) x := by
    intro i
    have hint_j : ∀ j : Fin 3, Integrable (fun x : Vec3 ↦
        w x i * ∂_{single j (1 : ℝ)} (∂_{single j (1 : ℝ)} (∂_{single i (1 : ℝ)} φ)) x)
        volume := fun j ↦
      (hwi i).integrable_mul ((∂_{single j (1 : ℝ)}
        (∂_{single j (1 : ℝ)} (∂_{single i (1 : ℝ)} φ))).memLp 2 volume)
    rw [← integral_finsetSum _ fun j _ ↦ hint_j j]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [← Finset.mul_sum]
    congr 1
    let b := basisFun (Fin 3) ℝ
    have hb : ∀ j : Fin 3, single j (1 : ℝ) = b j := fun j ↦ by simp [b]
    rw [SchwartzMap.laplacian_eq_sum b]
    conv_rhs => rw [← LineDeriv.lineDerivOpCLM_apply (R := ℝ), map_sum, sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [LineDeriv.lineDerivOpCLM_apply, hb j, SchwartzMap.lineDerivOp_comm φ (b j) (single i 1),
      SchwartzMap.lineDerivOp_comm (∂_{b j} φ) (b j) (single i 1)]
  simp_rw [hinner]
  have hint_i : ∀ i : Fin 3, Integrable (fun x : Vec3 ↦
      w x i * ∂_{single i (1 : ℝ)} (Δ φ) x) volume := fun i ↦
    (hwi i).integrable_mul ((∂_{single i (1 : ℝ)} (Δ φ)).memLp 2 volume)
  rw [← integral_finsetSum _ fun i _ ↦ hint_i i]
  have hcongr : (fun x : Vec3 ↦ ∑ i : Fin 3, w x i * ∂_{single i (1 : ℝ)} (Δ φ) x) =
      fun x ↦ ⟪w x, ∇ ((Δ φ : 𝓢(Vec3, ℝ)) : Vec3 → ℝ) x⟫ := by
    ext x
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
    have hi : ∇ ((Δ φ : 𝓢(Vec3, ℝ)) : Vec3 → ℝ) x i =
        ⟪∇ ((Δ φ : 𝓢(Vec3, ℝ)) : Vec3 → ℝ) x, single i (1 : ℝ)⟫ := by
      rw [PiLp.inner_apply]; simp
    rw [hi, inner_gradient_left, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [hcongr]
  have hdiv_lap := hdiv.2 ((Δ φ : 𝓢(Vec3, ℝ)) : Vec3 → ℝ) ((Δ φ).smooth ⊤)
    (hasCompactSupport_laplacian_schwartz hφ_cs) (subset_univ _)
  simpa only [Measure.restrict_univ] using hdiv_lap

private lemma slabMomPairing_schwartzGrad_eq_neg_conv {T : ℝ} {u : Spacetime3 → Vec3}
    {G : Spacetime3 → VelGrad3}
    (hu2 : MemLp u 2 (volume.restrict (univ ×ˢ Ioo 0 T)))
    (hG2 : ∀ i j, MemLp (fun z ↦ G z i j) 2 (volume.restrict (univ ×ˢ Ioo 0 T)))
    (hdiv : ∀ᵐ t ∂volume.restrict (Ioo 0 T), IsDistributionalDivFreeOn univ (fun x ↦ u (x, t)))
    (hslice : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      MemLp (fun x ↦ u (x, t)) 2 volume ∧
        HasWeakVelGradOn univ (fun x ↦ u (x, t)) (fun x ↦ G (x, t)))
    (hG_slice : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      ∀ i j, MemLp (fun x ↦ G (x, t) i j) 2 volume)
    (b : 𝓓(openIoo0 T, ℝ)) (q : 𝓢(Vec3, ℝ)) :
    slabMomPairing T u G b (schwartzGrad q) =
      -∑ i : Fin 3, ∑ j : Fin 3,
        ∫ z in univ ×ˢ Ioo 0 T,
          (u z i * u z j) * (b z.2 * ∂_{single j (1 : ℝ)} (∂_{single i (1 : ℝ)} q) z.1) := by
  have hb'c := continuous_deriv_testFunc b
  have hb'cs := hasCompactSupport_deriv_testFunc b
  have hui : ∀ i, MemLp (fun z ↦ u z i) 2 (volume.restrict (univ ×ˢ Ioo 0 T)) :=
    fun i ↦ (coordCLM i).comp_memLp' hu2
  have hprod_rest : volume.restrict (univ ×ˢ Ioo 0 T) =
      (volume : Measure Vec3).prod ((volume : Measure ℝ).restrict (Ioo 0 T)) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
  let χ : ContDiffBump (0 : Vec3) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let qR : ℝ → 𝓢(Vec3, ℝ) := fun R ↦ SchwartzMap.smulLeftCLM ℝ (fun y ↦ χ (R⁻¹ • y)) q
  have hqR_tend : Tendsto qR atTop (𝓝 q) := by
    have hbdd : ∀ i, ∃ M, ∀ x : Vec3, ‖iteratedFDeriv ℝ i χ x‖ ≤ M := fun i ↦ by
      obtain ⟨M, _, hM⟩ := χ.hasCompactSupport.exists_bound_iteratedFDeriv χ.contDiff i
      exact ⟨M, hM i le_rfl⟩
    exact SchwartzMap.tendsto_smulLeftCLM_comp_inv_smul_atTop χ.contDiff hbdd χ.eventuallyEq_one q
  have htime_zero :
      (∑ i : Fin 3, ∫ z in univ ×ˢ Ioo 0 T, u z i * (deriv b z.2 * schwartzGrad q z.1 i)) = 0 := by
    have htend : Tendsto
        (fun R ↦ ∑ i : Fin 3,
          ∫ z in univ ×ˢ Ioo 0 T, u z i * (deriv b z.2 * ∂_{single i (1 : ℝ)} (qR R) z.1))
        atTop (𝓝 (∑ i : Fin 3,
          ∫ z in univ ×ˢ Ioo 0 T, u z i * (deriv b z.2 * ∂_{single i (1 : ℝ)} q z.1))) :=
      tendsto_finsetSum Finset.univ fun i _ ↦
        tendsto_slab_integral_mul_snd_fst (hui i) hb'c hb'cs
          (fun R ↦ (∂_{single i (1 : ℝ)} (qR R)).memLp 2 volume)
          ((∂_{single i (1 : ℝ)} q).memLp 2 volume)
          ((((SchwartzMap.toLpCLM ℝ ℝ 2 (volume : Measure Vec3)).comp
            (LineDeriv.lineDerivOpCLM ℝ 𝓢(Vec3, ℝ) (single i (1 : ℝ)))).continuous.tendsto q).comp
            hqR_tend)
    have hzeroR : ∀ᶠ R : ℝ in atTop,
        (∑ i : Fin 3,
          ∫ z in univ ×ˢ Ioo 0 T, u z i * (deriv b z.2 * ∂_{single i (1 : ℝ)} (qR R) z.1)) = 0 := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
      have hqR_cs : HasCompactSupport (qR R : Vec3 → ℝ) :=
        SchwartzMap.hasCompactSupport_smulLeftCLM_comp_inv_smul χ.hasCompactSupport hR.ne' q
      have hint_sum : Integrable
          (fun z : Spacetime3 ↦
            ∑ i : Fin 3, u z i * (deriv b z.2 * ∂_{single i (1 : ℝ)} (qR R) z.1))
          ((volume : Measure Vec3).prod ((volume : Measure ℝ).restrict (Ioo 0 T))) := by
        rw [← hprod_rest]
        exact integrable_finsetSum _ fun i _ ↦
          integrableOn_mul_snd_fst_slab (hui i) hb'c hb'cs
            ((∂_{single i (1 : ℝ)} (qR R)).memLp 2 volume)
      rw [← integral_finsetSum _ fun i _ ↦
        integrableOn_mul_snd_fst_slab (hui i) hb'c hb'cs
          ((∂_{single i (1 : ℝ)} (qR R)).memLp 2 volume),
        hprod_rest, integral_prod_symm _ hint_sum]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hdiv] with t ht
      have hfun : (fun x : Vec3 ↦ ∑ i : Fin 3,
            u (x, t) i * (deriv b t * ∂_{single i (1 : ℝ)} (qR R) x)) =
          fun x ↦ deriv b t * ⟪u (x, t), ∇ (qR R : Vec3 → ℝ) x⟫ := by
        ext x
        rw [PiLp.inner_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
        have hi : ∇ (qR R : Vec3 → ℝ) x i = ⟪∇ (qR R : Vec3 → ℝ) x, single i (1 : ℝ)⟫ := by
          rw [PiLp.inner_apply]; simp
        rw [hi, inner_gradient_left, RCLike.inner_apply, conj_trivial]; ring
      rw [hfun, integral_const_mul]
      have h0 := ht.2 (qR R : Vec3 → ℝ) ((qR R).smooth ⊤) hqR_cs (subset_univ _)
      simp only [Measure.restrict_univ] at h0
      rw [h0, mul_zero, Pi.zero_apply]
    have heq := tendsto_nhds_unique htend (tendsto_const_nhds.congr' (hzeroR.mono fun _ h ↦ h.symm))
    convert heq using 2 with i
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    have hcoord := congrArg (fun f : 𝓢(Vec3, ℝ) ↦ f z.1) (schwartzGrad_coord q i)
    simpa [SchwartzMap.postcompCLM_apply] using
      congrArg (fun r ↦ u z i * (deriv b z.2 * r)) hcoord
  have hvisc_zero :
      (∑ i : Fin 3, ∑ j : Fin 3, ∫ z in univ ×ˢ Ioo 0 T,
        G z i j * (b z.2 * ∂_{single j (1 : ℝ)} ((schwartzGrad q).postcompCLM (coordCLM i)) z.1)) =
      0 := by
    simp_rw [coordCLM, schwartzGrad_coord]
    have htend : Tendsto
        (fun R ↦ ∑ i : Fin 3, ∑ j : Fin 3, ∫ z in univ ×ˢ Ioo 0 T,
          G z i j * (b z.2 * ∂_{single j (1 : ℝ)} (∂_{single i (1 : ℝ)} (qR R)) z.1))
        atTop (𝓝 (∑ i : Fin 3, ∑ j : Fin 3, ∫ z in univ ×ˢ Ioo 0 T,
          G z i j * (b z.2 * ∂_{single j (1 : ℝ)} (∂_{single i (1 : ℝ)} q) z.1))) :=
      tendsto_finsetSum Finset.univ fun i _ ↦ tendsto_finsetSum Finset.univ fun j _ ↦
        tendsto_slab_integral_mul_snd_fst (hG2 i j) b.continuous b.hasCompactSupport
          (fun R ↦ (∂_{single j (1 : ℝ)} (∂_{single i (1 : ℝ)} (qR R))).memLp 2 volume)
          ((∂_{single j (1 : ℝ)} (∂_{single i (1 : ℝ)} q)).memLp 2 volume)
          ((((SchwartzMap.toLpCLM ℝ ℝ 2 (volume : Measure Vec3)).comp
            ((LineDeriv.lineDerivOpCLM ℝ 𝓢(Vec3, ℝ) (single j (1 : ℝ))).comp
              (LineDeriv.lineDerivOpCLM ℝ 𝓢(Vec3, ℝ) (single i (1 : ℝ)))))).continuous.tendsto
                q |>.comp hqR_tend)
    have hzeroR : ∀ᶠ R : ℝ in atTop,
        (∑ i : Fin 3, ∑ j : Fin 3, ∫ z in univ ×ˢ Ioo 0 T,
          G z i j * (b z.2 * ∂_{single j (1 : ℝ)} (∂_{single i (1 : ℝ)} (qR R)) z.1)) = 0 := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
      have hqR_cs : HasCompactSupport (qR R : Vec3 → ℝ) :=
        SchwartzMap.hasCompactSupport_smulLeftCLM_comp_inv_smul χ.hasCompactSupport hR.ne' q
      have hint_ij : ∀ i j : Fin 3, Integrable
          (fun z : Spacetime3 ↦
            G z i j * (b z.2 * ∂_{single j (1 : ℝ)} (∂_{single i (1 : ℝ)} (qR R)) z.1))
          ((volume : Measure Vec3).prod ((volume : Measure ℝ).restrict (Ioo 0 T))) := fun i j ↦ by
        rw [← hprod_rest]
        exact integrableOn_mul_snd_fst_slab (hG2 i j) b.continuous b.hasCompactSupport
          ((∂_{single j (1 : ℝ)} (∂_{single i (1 : ℝ)} (qR R))).memLp 2 volume)
      have hint_sum : Integrable
          (fun z : Spacetime3 ↦ ∑ i : Fin 3, ∑ j : Fin 3,
            G z i j * (b z.2 * ∂_{single j (1 : ℝ)} (∂_{single i (1 : ℝ)} (qR R)) z.1))
          ((volume : Measure Vec3).prod ((volume : Measure ℝ).restrict (Ioo 0 T))) :=
        integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint_ij i j
      have hsum_eq : (∑ i : Fin 3, ∑ j : Fin 3, ∫ z in univ ×ˢ Ioo 0 T,
            G z i j * (b z.2 * ∂_{single j (1 : ℝ)} (∂_{single i (1 : ℝ)} (qR R)) z.1)) =
          ∫ z : Spacetime3, (∑ i : Fin 3, ∑ j : Fin 3,
            G z i j * (b z.2 * ∂_{single j (1 : ℝ)} (∂_{single i (1 : ℝ)} (qR R)) z.1))
            ∂((volume : Measure Vec3).prod ((volume : Measure ℝ).restrict (Ioo 0 T))) := by
        rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint_ij i j]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [integral_finsetSum _ fun j _ ↦ hint_ij i j]
        simp_rw [hprod_rest]
      rw [hsum_eq, integral_prod_symm _ hint_sum]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hdiv, hslice, hG_slice] with t ht ⟨hut, hGt⟩ hGt_lp
      have hint_t : ∀ i j : Fin 3, Integrable
          (fun x : Vec3 ↦ G (x, t) i j * ∂_{single j (1 : ℝ)} (∂_{single i (1 : ℝ)} (qR R)) x)
          volume := fun i j ↦
        (hGt_lp i j).integrable_mul
          ((∂_{single j (1 : ℝ)} (∂_{single i (1 : ℝ)} (qR R))).memLp 2 volume)
      have hfun : (fun x : Vec3 ↦ ∑ i : Fin 3, ∑ j : Fin 3,
            G (x, t) i j * (b t * ∂_{single j (1 : ℝ)} (∂_{single i (1 : ℝ)} (qR R)) x)) =
          fun x ↦ b t * ∑ i : Fin 3, ∑ j : Fin 3,
            G (x, t) i j * ∂_{single j (1 : ℝ)} (∂_{single i (1 : ℝ)} (qR R)) x := by
        ext x
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hfun, integral_const_mul,
        integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint_t i j]
      have hinner : (∑ i : Fin 3, ∫ x : Vec3, ∑ j : Fin 3,
            G (x, t) i j * ∂_{single j (1 : ℝ)} (∂_{single i (1 : ℝ)} (qR R)) x) =
          ∑ i : Fin 3, ∑ j : Fin 3,
            ∫ x : Vec3, G (x, t) i j * ∂_{single j (1 : ℝ)} (∂_{single i (1 : ℝ)} (qR R)) x :=
        Finset.sum_congr rfl fun i _ ↦ integral_finsetSum _ fun j _ ↦ hint_t i j
      rw [hinner, sum_integral_velGrad_hessian_eq_zero hut hGt_lp ht hGt (qR R) hqR_cs, mul_zero,
        Pi.zero_apply]
    exact tendsto_nhds_unique htend (tendsto_const_nhds.congr' (hzeroR.mono fun _ h ↦ h.symm))
  rw [slabMomPairing, htime_zero, hvisc_zero, neg_zero, add_zero, zero_sub]
  simp only [coordCLM, schwartzGrad_coord]

/-! ### Separated-test momentum identity and extension via tensor density -/

private lemma slabMomPairing_eq_pressure_of_riesz {T : ℝ} {u : Spacetime3 → Vec3}
    {G : Spacetime3 → VelGrad3} {π : Spacetime3 → ℝ}
    (hu2 : MemLp u 2 (volume.restrict (univ ×ˢ Ioo 0 T)))
    (hquad : ∀ i j, MemLp (fun z ↦ u z i * u z j) 2 (volume.restrict (univ ×ˢ Ioo 0 T)))
    (hG2 : ∀ i j, MemLp (fun z ↦ G z i j) 2 (volume.restrict (univ ×ˢ Ioo 0 T)))
    (hπ2 : MemLp π 2 (volume.restrict (univ ×ˢ Ioo 0 T)))
    (hdiv : ∀ᵐ t ∂volume.restrict (Ioo 0 T), IsDistributionalDivFreeOn univ (fun x ↦ u (x, t)))
    (hslice : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      MemLp (fun x ↦ u (x, t)) 2 volume ∧
        HasWeakVelGradOn univ (fun x ↦ u (x, t)) (fun x ↦ G (x, t)))
    (hG_slice : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      ∀ i j, MemLp (fun x ↦ G (x, t) i j) 2 volume)
    (hmom_sol : ∀ ψ, IsSolenoidalTestOnSlab 0 T ψ →
      IntegrableOn (fun z ↦ -⟪u z, timeDerivSpacetime ψ z⟫ +
        velGradPairing (G z) (spatialVelGrad ψ z) -
        convPairing (u z) (spatialVelGrad ψ z)) (univ ×ˢ Ioo 0 T) volume ∧
      ∫ z in univ ×ˢ Ioo 0 T,
        (-⟪u z, timeDerivSpacetime ψ z⟫ + velGradPairing (G z) (spatialVelGrad ψ z) -
          convPairing (u z) (spatialVelGrad ψ z)) = 0)
    (hπ_pair : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      MemLp (fun x : Vec3 ↦ π (x, t)) 2 (volume : Measure Vec3) ∧
      (∀ i j : Fin 3, MemLp (fun x : Vec3 ↦ u (x, t) i * u (x, t) j) 2 (volume : Measure Vec3)) ∧
      ∀ g : Lp ℝ 2 (volume : Measure Vec3),
        ∫ x : Vec3, π (x, t) * g x =
          -∑ i : Fin 3, ∑ j : Fin 3,
            ∫ x : Vec3, (u (x, t) i * u (x, t) j) * hessianRealCLM i j g x)
    (b : 𝓓(openIoo0 T, ℝ)) (A : 𝓢(Vec3, Vec3)) :
    slabMomPairing T u G b A =
      ∫ z in univ ×ˢ Ioo 0 T, π z * (b z.2 * schwartzDiv A z.1) := by
  let c : ℕ → ℝ := fun n ↦ ((n + 1 : ℝ)⁻¹)
  have hc_pos : ∀ n, 0 < c n := fun n ↦ inv_pos.mpr (by positivity)
  let W : ℕ → 𝓢(Vec3, Vec3) := fun n ↦ SchwartzMap.laplacianResolvent (c n) A
  let q : ℕ → 𝓢(Vec3, ℝ) := fun n ↦ -schwartzDiv (W n)
  let B : ℕ → 𝓢(Vec3, Vec3) := fun n ↦ schwartzCurl (W n)
  have hdecomp : ∀ n, slabMomPairing T u G b A =
      slabMomPairing T u G b (c n • W n) -
        ∑ i : Fin 3, ∑ j : Fin 3, ∫ z in univ ×ˢ Ioo 0 T,
          (u z i * u z j) * (b z.2 * ∂_{single j (1 : ℝ)} (∂_{single i (1 : ℝ)} (q n)) z.1) := by
    intro n
    have hhelm := schwartz_helmholtz (hc_pos n) A
    conv_lhs => rw [hhelm]
    rw [slabMomPairing_add hu2 hquad hG2 b, slabMomPairing_add hu2 hquad hG2 b,
      slabMomPairing_schwartzCurl_eq_zero hu2 hquad hG2 hmom_sol b (B n), add_zero,
      slabMomPairing_schwartzGrad_eq_neg_conv hu2 hG2 hdiv hslice hG_slice b (q n)]
    ring
  have hW_tend : Tendsto (fun n ↦ slabMomPairing T u G b (c n • W n)) atTop (𝓝 0) := by
    have h0 : slabMomPairing T u G b 0 = 0 := by simp [slabMomPairing]
    rw [← h0]
    refine tendsto_slabMomPairing hu2 hquad hG2 b (fun i ↦ ?_) (fun i j ↦ ?_)
    · have hEq : ∀ n, ((c n • W n).postcompCLM (coordCLM i)).toLp 2 (volume : Measure Vec3) =
          (c n • SchwartzMap.laplacianResolvent (c n) (A.postcompCLM (coordCLM i))).toLp 2
            (volume : Measure Vec3) := fun n ↦ by
        rw [map_smul, laplacianResolvent_postcompCLM (hc_pos n) (coordCLM i) A]
      have h0Lp : (((0 : 𝓢(Vec3, Vec3)).postcompCLM (coordCLM i)).toLp 2
          (volume : Measure Vec3)) = 0 := by
        rw [map_zero, ← SchwartzMap.toLpCLM_apply (𝕜 := ℝ), map_zero]
      simp_rw [hEq, h0Lp]
      exact tendsto_c_mul_laplacianResolvent_toLp (A.postcompCLM (coordCLM i))
    · have hEq : ∀ n, (∂_{single j (1 : ℝ)} ((c n • W n).postcompCLM (coordCLM i))).toLp 2
            (volume : Measure Vec3) =
          (c n • SchwartzMap.laplacianResolvent (c n)
            (∂_{single j (1 : ℝ)} (A.postcompCLM (coordCLM i)))).toLp 2
            (volume : Measure Vec3) := fun n ↦ by
        rw [map_smul, laplacianResolvent_postcompCLM (hc_pos n) (coordCLM i) A,
          LineDeriv.lineDerivOp_smul, laplacianResolvent_lineDerivOp (hc_pos n)]
      have h0Lp : ((∂_{single j (1 : ℝ)} ((0 : 𝓢(Vec3, Vec3)).postcompCLM (coordCLM i))).toLp 2
          (volume : Measure Vec3)) = 0 := by
        rw [map_zero, LineDeriv.lineDerivOp_zero, ← SchwartzMap.toLpCLM_apply (𝕜 := ℝ), map_zero]
      simp_rw [hEq, h0Lp]
      exact tendsto_c_mul_laplacianResolvent_toLp
        (∂_{single j (1 : ℝ)} (A.postcompCLM (coordCLM i)))
  have hq_tend : Tendsto
      (fun n ↦ -∑ i : Fin 3, ∑ j : Fin 3, ∫ z in univ ×ˢ Ioo 0 T,
        (u z i * u z j) * (b z.2 * ∂_{single j (1 : ℝ)} (∂_{single i (1 : ℝ)} (q n)) z.1))
      atTop
      (𝓝 (-∑ i : Fin 3, ∑ j : Fin 3, ∫ z in univ ×ˢ Ioo 0 T,
        (u z i * u z j) * (b z.2 *
          (hessianRealCLM i j ((schwartzDiv A).toLp 2 (volume : Measure Vec3)) : Vec3 → ℝ)
            z.1))) := by
    refine (tendsto_finsetSum Finset.univ fun i _ ↦
      tendsto_finsetSum Finset.univ fun j _ ↦ ?_).neg
    have hq_eq : ∀ n, q n = -SchwartzMap.laplacianResolvent (c n) (schwartzDiv A) := fun n ↦ by
      simp [q, W, schwartzDiv_laplacianResolvent (hc_pos n) A]
    have hlim_ij := tendsto_neg_hessian_laplacianResolvent_toLp i j (schwartzDiv A)
    have hlim_ij' : Tendsto
        (fun n ↦ ((∂_{single j (1 : ℝ)} (∂_{single i (1 : ℝ)} (q n))).memLp 2 volume).toLp _)
        atTop
        (𝓝 ((Lp.memLp (hessianRealCLM i j ((schwartzDiv A).toLp 2 volume))).toLp _)) := by
      rw [Lp.toLp_coeFn]
      change Tendsto (fun n ↦ (∂_{single j (1 : ℝ)} (∂_{single i (1 : ℝ)} (q n))).toLp 2 volume)
        atTop (𝓝 (hessianRealCLM i j ((schwartzDiv A).toLp 2 volume)))
      simpa only [hq_eq, c] using hlim_ij
    exact tendsto_slab_integral_mul_snd_fst (hquad i j) b.continuous b.hasCompactSupport
      (fun n ↦ (∂_{single j (1 : ℝ)} (∂_{single i (1 : ℝ)} (q n))).memLp 2 volume)
      (Lp.memLp (hessianRealCLM i j ((schwartzDiv A).toLp 2 volume))) hlim_ij'
  have hprod_rest : volume.restrict (univ ×ˢ Ioo 0 T) =
      (volume : Measure Vec3).prod ((volume : Measure ℝ).restrict (Ioo 0 T)) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
  have hRHS_eq : (-∑ i : Fin 3, ∑ j : Fin 3, ∫ z in univ ×ˢ Ioo 0 T,
        (u z i * u z j) * (b z.2 *
          (hessianRealCLM i j ((schwartzDiv A).toLp 2 (volume : Measure Vec3)) : Vec3 → ℝ) z.1)) =
      ∫ z in univ ×ˢ Ioo 0 T, π z * (b z.2 * schwartzDiv A z.1) := by
    let g : Lp ℝ 2 (volume : Measure Vec3) := (schwartzDiv A).toLp 2 (volume : Measure Vec3)
    have hint_ij : ∀ i j : Fin 3, Integrable
        (fun z : Spacetime3 ↦ (u z i * u z j) * (b z.2 * (hessianRealCLM i j g : Vec3 → ℝ) z.1))
        ((volume : Measure Vec3).prod ((volume : Measure ℝ).restrict (Ioo 0 T))) := fun i j ↦ by
      rw [← hprod_rest]
      exact integrableOn_mul_snd_fst_slab (hquad i j) b.continuous b.hasCompactSupport (Lp.memLp _)
    have hint_π : Integrable
        (fun z : Spacetime3 ↦ π z * (b z.2 * schwartzDiv A z.1))
        ((volume : Measure Vec3).prod ((volume : Measure ℝ).restrict (Ioo 0 T))) := by
      rw [← hprod_rest]
      exact integrableOn_mul_snd_fst_slab hπ2 b.continuous b.hasCompactSupport
        ((schwartzDiv A).memLp 2 volume)
    have hL : (-∑ i : Fin 3, ∑ j : Fin 3, ∫ z in univ ×ˢ Ioo 0 T,
          (u z i * u z j) * (b z.2 * (hessianRealCLM i j g : Vec3 → ℝ) z.1)) =
        ∫ t : ℝ, b t * (-∑ i : Fin 3, ∑ j : Fin 3,
          ∫ x : Vec3, (u (x, t) i * u (x, t) j) * (hessianRealCLM i j g : Vec3 → ℝ) x)
          ∂((volume : Measure ℝ).restrict (Ioo 0 T)) := by
      have h1 : ∀ i j : Fin 3, ∫ z in univ ×ˢ Ioo 0 T,
            (u z i * u z j) * (b z.2 * (hessianRealCLM i j g : Vec3 → ℝ) z.1) =
          ∫ t : ℝ, b t * (∫ x : Vec3,
            (u (x, t) i * u (x, t) j) * (hessianRealCLM i j g : Vec3 → ℝ) x)
            ∂((volume : Measure ℝ).restrict (Ioo 0 T)) := fun i j ↦ by
        rw [hprod_rest, integral_prod_symm _ (hint_ij i j)]
        refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
        dsimp only
        rw [← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun x ↦ by ring)
      simp_rw [h1]
      have hint_t : ∀ i j : Fin 3, Integrable
          (fun t : ℝ ↦ b t * (∫ x : Vec3,
            (u (x, t) i * u (x, t) j) * (hessianRealCLM i j g : Vec3 → ℝ) x))
          ((volume : Measure ℝ).restrict (Ioo 0 T)) := fun i j ↦ by
        have h2 := (hint_ij i j).integral_prod_right
        refine h2.congr (Eventually.of_forall fun t ↦ ?_)
        dsimp only
        rw [← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun x ↦ by ring)
      have hsum_j : ∀ i : Fin 3,
          (∑ j : Fin 3, ∫ t : ℝ, b t * (∫ x : Vec3,
            (u (x, t) i * u (x, t) j) * (hessianRealCLM i j g : Vec3 → ℝ) x)
            ∂((volume : Measure ℝ).restrict (Ioo 0 T))) =
          ∫ t : ℝ, ∑ j : Fin 3, b t * (∫ x : Vec3,
            (u (x, t) i * u (x, t) j) * (hessianRealCLM i j g : Vec3 → ℝ) x)
            ∂((volume : Measure ℝ).restrict (Ioo 0 T)) :=
        fun i ↦ (integral_finsetSum _ fun j _ ↦ hint_t i j).symm
      simp_rw [hsum_j]
      rw [← integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint_t i j,
        ← integral_neg]
      refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
      simp only [Finset.mul_sum, mul_neg]
    have hR : ∫ z in univ ×ˢ Ioo 0 T, π z * (b z.2 * schwartzDiv A z.1) =
        ∫ t : ℝ, b t * (∫ x : Vec3, π (x, t) * (g : Vec3 → ℝ) x)
          ∂((volume : Measure ℝ).restrict (Ioo 0 T)) := by
      rw [hprod_rest, integral_prod_symm _ hint_π]
      refine integral_congr_ae ?_
      filter_upwards [hπ_pair] with t ⟨_, _, _⟩
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [(schwartzDiv A).coeFn_toLp 2 (volume : Measure Vec3)] with x hx
      rw [hx]; ring
    rw [hL, hR]
    refine integral_congr_ae ?_
    filter_upwards [hπ_pair] with t ⟨_, _, ht_pair⟩
    rw [ht_pair g]
  have htotal : Tendsto
      (fun n ↦ slabMomPairing T u G b (c n • W n) +
        (-∑ i : Fin 3, ∑ j : Fin 3, ∫ z in univ ×ˢ Ioo 0 T,
          (u z i * u z j) * (b z.2 * ∂_{single j (1 : ℝ)} (∂_{single i (1 : ℝ)} (q n)) z.1)))
      atTop (𝓝 (0 + ∫ z in univ ×ˢ Ioo 0 T, π z * (b z.2 * schwartzDiv A z.1))) :=
    hW_tend.add (hRHS_eq ▸ hq_tend)
  rw [zero_add] at htotal
  have hconst : Tendsto (fun _ : ℕ ↦ slabMomPairing T u G b A) atTop
      (𝓝 (slabMomPairing T u G b A)) := tendsto_const_nhds
  refine tendsto_nhds_unique hconst (htotal.congr fun n ↦ ?_)
  linarith [hdecomp n]

private lemma ae_slice_memLp_velGrad {T : ℝ} {G : Spacetime3 → VelGrad3}
    (hG2 : ∀ i j, MemLp (fun z ↦ G z i j) 2 (volume.restrict (univ ×ˢ Ioo 0 T))) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ i j : Fin 3, MemLp (fun x ↦ G (x, t) i j) 2 volume := by
  refine ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ ?_
  have hprod_rest : volume.restrict (univ ×ˢ Ioo 0 T) =
      (volume : Measure Vec3).prod ((volume : Measure ℝ).restrict (Ioo 0 T)) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
  have hint : Integrable (fun z : Spacetime3 ↦ ‖G z i j‖ ^ 2)
      ((volume : Measure Vec3).prod ((volume : Measure ℝ).restrict (Ioo 0 T))) := by
    rw [← hprod_rest]
    exact (hG2 i j).norm.integrable_sq
  have hae_meas : ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioo 0 T),
      AEStronglyMeasurable (fun x : Vec3 ↦ G (x, t) i j) (volume : Measure Vec3) := by
    have hmeas : AEStronglyMeasurable (fun z : Spacetime3 ↦ G z i j)
        ((volume : Measure Vec3).prod ((volume : Measure ℝ).restrict (Ioo 0 T))) := by
      rw [← hprod_rest]; exact (hG2 i j).aestronglyMeasurable
    obtain ⟨g, hg_meas, hGg⟩ := hmeas
    have hswap : ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioo 0 T),
        ∀ᵐ x : Vec3 ∂volume, G (x, t) i j = g (x, t) := by
      have hmp := (Measure.measurePreserving_swap
        (μ := (volume : Measure ℝ).restrict (Ioo 0 T))
        (ν := (volume : Measure Vec3))).quasiMeasurePreserving.ae hGg
      exact Measure.ae_ae_of_ae_prod hmp
    filter_upwards [hswap] with t ht
    exact ⟨fun x ↦ g (x, t),
      hg_meas.comp_measurable (measurable_id.prodMk measurable_const), ht⟩
  filter_upwards [hae_meas, hint.prod_left_ae] with t ht_meas ht_int
  exact (memLp_two_iff_integrable_sq_norm ht_meas).mpr ht_int

/-- **Full distributional momentum equation for the Riesz-transform pressure**: for any Leray–Hopf
weak solution $u$ on $\mathbb{R}^3 \times (0, T)$ with $\|u\|^4 \in L^1(\mathbb{R}^3 \times (0, T))$
and weak velocity gradient $G$, the Calderón–Zygmund pressure $\pi$ satisfying the slice Hessian
pairing identity yields `IsDistributionalMomentumOn Set.univ 0 T u G π`. -/
theorem isDistributionalMomentumOn_of_rieszPressure {T : ℝ} {u : Spacetime3 → Vec3}
    {G : Spacetime3 → VelGrad3} {π : Spacetime3 → ℝ}
    (hu2 : MemLp u 2 (volume.restrict (univ ×ˢ Ioo 0 T)))
    (hquad : ∀ i j, MemLp (fun z ↦ u z i * u z j) 2 (volume.restrict (univ ×ˢ Ioo 0 T)))
    (hG_meas : AEStronglyMeasurable G (volume.restrict (univ ×ˢ Ioo 0 T)))
    (hG_int : IntegrableOn (fun z ↦ velGradNormSq (G z)) (univ ×ˢ Ioo 0 T) volume)
    (hπ2 : MemLp π 2 (volume.restrict (univ ×ˢ Ioo 0 T)))
    (hdiv : ∀ᵐ t ∂volume.restrict (Ioo 0 T), IsDistributionalDivFreeOn univ (fun x ↦ u (x, t)))
    (hslice : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      MemLp (fun x ↦ u (x, t)) 2 volume ∧
        HasWeakVelGradOn univ (fun x ↦ u (x, t)) (fun x ↦ G (x, t)))
    (hmom_sol : ∀ ψ, IsSolenoidalTestOnSlab 0 T ψ →
      IntegrableOn (fun z ↦ -⟪u z, timeDerivSpacetime ψ z⟫ +
        velGradPairing (G z) (spatialVelGrad ψ z) -
        convPairing (u z) (spatialVelGrad ψ z)) (univ ×ˢ Ioo 0 T) volume ∧
      ∫ z in univ ×ˢ Ioo 0 T,
        (-⟪u z, timeDerivSpacetime ψ z⟫ + velGradPairing (G z) (spatialVelGrad ψ z) -
          convPairing (u z) (spatialVelGrad ψ z)) = 0)
    (hπ_pair : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      MemLp (fun x : Vec3 ↦ π (x, t)) 2 (volume : Measure Vec3) ∧
      (∀ i j : Fin 3, MemLp (fun x : Vec3 ↦ u (x, t) i * u (x, t) j) 2 (volume : Measure Vec3)) ∧
      ∀ g : Lp ℝ 2 (volume : Measure Vec3),
        ∫ x : Vec3, π (x, t) * g x =
          -∑ i : Fin 3, ∑ j : Fin 3,
            ∫ x : Vec3, (u (x, t) i * u (x, t) j) * hessianRealCLM i j g x) :
    IsDistributionalMomentumOn univ 0 T u G π := by
  have hG2 : ∀ i j, MemLp (fun z ↦ G z i j) 2 (volume.restrict (univ ×ˢ Ioo 0 T)) :=
    memLp_velGrad_slab hG_meas hG_int
  have hG_slice := ae_slice_memLp_velGrad hG2
  have hui : ∀ i, MemLp (fun z ↦ u z i) 2 (volume.restrict (univ ×ˢ Ioo 0 T)) :=
    fun i ↦ (coordCLM i).comp_memLp' hu2
  let Q : Set Spacetime3 := univ ×ˢ Ioo 0 T
  let V : Opens Spacetime3 := ⟨Q, isOpen_univ.prod isOpen_Ioo⟩
  let U : Opens Vec3 := ⟨univ, isOpen_univ⟩
  let O : Opens ℝ := openIoo0 T
  have hV : (V : Set Spacetime3) = (U : Set Vec3) ×ˢ (O : Set ℝ) := rfl
  let μQ : Measure Spacetime3 := (volume : Measure Spacetime3).restrict Q
  let emb : 𝓓(V, ℝ) →L[ℝ] Lp ℝ 2 μQ := TestFunction.ambientToLp 2 μQ
  let L : Fin 3 → 𝓓(V, ℝ) →L[ℝ] ℝ := fun k ↦
    -((innerSL ℝ ((hui k).toLp _)).comp
      (emb.comp (TestFunction.lineDerivCLM ℝ ((0 : Vec3), (1 : ℝ))))) +
    (∑ j : Fin 3, (innerSL ℝ ((hG2 k j).toLp _)).comp
      (emb.comp (TestFunction.lineDerivCLM ℝ (single j (1 : ℝ), (0 : ℝ))))) -
    (∑ j : Fin 3, (innerSL ℝ ((hquad k j).toLp _)).comp
      (emb.comp (TestFunction.lineDerivCLM ℝ (single j (1 : ℝ), (0 : ℝ))))) -
    ((innerSL ℝ (hπ2.toLp _)).comp
      (emb.comp (TestFunction.lineDerivCLM ℝ (single k (1 : ℝ), (0 : ℝ)))))
  have hL_eval : ∀ (k : Fin 3) (φ : 𝓓(V, ℝ)),
      L k φ = -(∫ z in Q, u z k * lineDeriv ℝ (φ : Spacetime3 → ℝ) z (0, 1)) +
        (∑ j : Fin 3, ∫ z in Q, G z k j * lineDeriv ℝ (φ : Spacetime3 → ℝ) z (single j 1, 0)) -
        (∑ j : Fin 3, ∫ z in Q,
          (u z k * u z j) * lineDeriv ℝ (φ : Spacetime3 → ℝ) z (single j 1, 0)) -
        (∫ z in Q, π z * lineDeriv ℝ (φ : Spacetime3 → ℝ) z (single k 1, 0)) := by
    intro k φ
    have hpair : ∀ (f : Spacetime3 → ℝ) (hf : MemLp f 2 μQ) (v : Spacetime3),
        innerSL ℝ (hf.toLp f) (emb (TestFunction.lineDerivCLM ℝ v φ)) =
          ∫ z in Q, f z * lineDeriv ℝ (φ : Spacetime3 → ℝ) z v := fun f hf v ↦ by
      rw [innerSL_apply_apply, TestFunction.inner_ambientToLp]
      refine integral_congr_ae ?_
      filter_upwards [hf.coeFn_toLp] with z hz
      rw [hz, TestFunction.coe_lineDerivCLM, real_inner_eq_re_inner]
      simp [mul_comm]
    simp only [L, sub_apply, add_apply, neg_apply, sum_apply,
      ContinuousLinearMap.comp_apply, hpair]
  have hL_zero : ∀ k : Fin 3, L k = 0 := by
    intro k
    refine TestFunction.ext_prodSMulCLM (Ω := U) (O := O) (V := V) hV fun b a ↦ ?_
    rw [zero_apply, hL_eval]
    let φ : 𝓓(V, ℝ) := TestFunction.prodSMulCLM b hV.symm.subset a
    let A : 𝓢(Vec3, Vec3) :=
      (HasCompactSupport.smul_right (f := fun x ↦ a x) (f' := fun _ ↦ single k (1 : ℝ))
        a.hasCompactSupport).toSchwartzMap (a.contDiff.smul contDiff_const)
    have hA_apply : ∀ x, A x = a x • single k (1 : ℝ) := fun x ↦ rfl
    have hφ_apply : ∀ z : Spacetime3, φ z = b z.2 * a z.1 := fun z ↦ by
      simp [φ, smul_eq_mul]
    have hdt : ∀ z : Spacetime3,
        lineDeriv ℝ (φ : Spacetime3 → ℝ) z (0, 1) = deriv b z.2 * a z.1 := fun z ↦ by
      have hfd := ((b.contDiff.differentiable (by simp) z.2).hasFDerivAt.comp z
        hasFDerivAt_snd).mul ((a.contDiff.differentiable (by simp) z.1).hasFDerivAt.comp z
        hasFDerivAt_fst)
      have hfun : (φ : Spacetime3 → ℝ) = (⇑b ∘ Prod.snd) * (⇑a ∘ Prod.fst) := funext hφ_apply
      rw [hfun, hfd.differentiableAt.lineDeriv_eq_fderiv, hfd.fderiv]
      simp [mul_comm]
    have hdx : ∀ (j : Fin 3) (z : Spacetime3),
        lineDeriv ℝ (φ : Spacetime3 → ℝ) z (single j 1, 0) =
          b z.2 * fderiv ℝ (a : Vec3 → ℝ) z.1 (single j 1) := fun j z ↦ by
      have hfd := ((b.contDiff.differentiable (by simp) z.2).hasFDerivAt.comp z
        hasFDerivAt_snd).mul ((a.contDiff.differentiable (by simp) z.1).hasFDerivAt.comp z
        hasFDerivAt_fst)
      have hfun : (φ : Spacetime3 → ℝ) = (⇑b ∘ Prod.snd) * (⇑a ∘ Prod.fst) := funext hφ_apply
      rw [hfun, hfd.differentiableAt.lineDeriv_eq_fderiv, hfd.fderiv]
      simp
    have hEq := slabMomPairing_eq_pressure_of_riesz hu2 hquad hG2 hπ2 hdiv hslice hG_slice
      hmom_sol hπ_pair b A
    have h1 : (∑ i : Fin 3, ∫ z in Q, u z i * (deriv b z.2 * A z.1 i)) =
        ∫ z in Q, u z k * lineDeriv ℝ (φ : Spacetime3 → ℝ) z (0, 1) := by
      rw [Finset.sum_eq_single k]
      · refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
        dsimp only
        rw [hdt, hA_apply]; simp
      · intro i _ hik
        refine integral_eq_zero_of_ae (Eventually.of_forall fun z ↦ ?_)
        dsimp only
        rw [hA_apply]; simp [hik]
      · intro hk; exact (hk (Finset.mem_univ k)).elim
    have h2 : ∀ (H : Fin 3 → Fin 3 → Spacetime3 → ℝ),
        (∑ i : Fin 3, ∑ j : Fin 3, ∫ z in Q,
          H i j z * (b z.2 * ∂_{single j (1 : ℝ)} (A.postcompCLM (coordCLM i)) z.1)) =
        ∑ j : Fin 3, ∫ z in Q,
          H k j z * lineDeriv ℝ (φ : Spacetime3 → ℝ) z (single j 1, 0) := by
      intro H
      rw [Finset.sum_eq_single k]
      · refine Finset.sum_congr rfl fun j _ ↦ integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
        dsimp only
        rw [hdx, SchwartzMap.lineDerivOp_apply_eq_fderiv]
        have hfun : ⇑(A.postcompCLM (coordCLM k)) = (a : Vec3 → ℝ) := by
          ext x
          rw [SchwartzMap.postcompCLM_apply]
          change A x k = a x
          simp [hA_apply]
        rw [hfun]
      · intro i _ hik
        refine Finset.sum_eq_zero fun j _ ↦ integral_eq_zero_of_ae (Eventually.of_forall fun z ↦ ?_)
        dsimp only
        rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
        have hfun : ⇑(A.postcompCLM (coordCLM i)) = 0 := by
          ext x
          rw [SchwartzMap.postcompCLM_apply]
          change A x i = 0
          simp [hA_apply, hik]
        rw [hfun]; simp
      · intro hk; exact (hk (Finset.mem_univ k)).elim
    have hdivA : ∀ z : Spacetime3,
        b z.2 * schwartzDiv A z.1 = lineDeriv ℝ (φ : Spacetime3 → ℝ) z (single k 1, 0) := fun z ↦ by
      rw [schwartzDiv_apply, spatialDiv_apply, hdx]
      congr 1
      rw [Finset.sum_eq_single k]
      · have hfun : (fun y ↦ A y k) = (a : Vec3 → ℝ) := by ext y; simp [hA_apply]
        rw [hfun]
      · intro i _ hik
        have hfun : (fun y ↦ A y i) = fun _ ↦ (0 : ℝ) := by ext y; simp [hA_apply, hik]
        rw [hfun]; simp
      · intro hk; exact (hk (Finset.mem_univ k)).elim
    simp only [slabMomPairing] at hEq
    rw [h1, h2 (fun i j z ↦ G z i j), h2 (fun i j z ↦ u z i * u z j)] at hEq
    have hπ_eq : ∫ z in Q, π z * (b z.2 * schwartzDiv A z.1) =
        ∫ z in Q, π z * lineDeriv ℝ (φ : Spacetime3 → ℝ) z (single k 1, 0) :=
      integral_congr_ae (Eventually.of_forall fun z ↦ by dsimp only; rw [hdivA])
    rw [hπ_eq] at hEq
    linarith
  rw [isDistributionalMomentumOn_def]
  intro ψ hψ hψ_cs hψ_sub
  let φ : Fin 3 → 𝓓(V, ℝ) := fun k ↦
    ⟨fun z ↦ ψ z k, (coordCLM k).contDiff.comp hψ,
      HasCompactSupport.comp_left hψ_cs (map_zero (coordCLM k)),
      (tsupport_comp_subset (map_zero (coordCLM k)) ψ).trans hψ_sub⟩
  have hdt_k : ∀ k z, (timeDerivSpacetime ψ z) k =
      lineDeriv ℝ (φ k : Spacetime3 → ℝ) z (0, 1) := fun k z ↦ by
    rw [timeDerivSpacetime_apply]
    have h1 : (deriv (fun s ↦ ψ (z.1, s)) z.2) k = deriv (fun s ↦ ψ (z.1, s) k) z.2 := by
      have hd : DifferentiableAt ℝ (fun s ↦ ψ (z.1, s)) z.2 :=
        (hψ.differentiable (by simp) z).comp z.2
          (differentiableAt_const z.1 |>.prodMk differentiableAt_id)
      exact ((coordCLM k).hasFDerivAt.comp_hasDerivAt z.2 hd.hasDerivAt).deriv.symm
    rw [h1]
    have hdφ : DifferentiableAt ℝ (φ k : Spacetime3 → ℝ) z :=
      ((φ k).contDiff.differentiable (by simp) z)
    rw [hdφ.lineDeriv_eq_fderiv]
    have hcomp : (fun s ↦ ψ (z.1, s) k) = (φ k : Spacetime3 → ℝ) ∘ (fun s ↦ (z.1, id s)) := rfl
    have hfd := hdφ.hasFDerivAt.comp z.2
      ((hasFDerivAt_const (𝕜 := ℝ) z.1 z.2).prodMk (hasFDerivAt_id (𝕜 := ℝ) z.2))
    rw [hcomp, ← fderiv_apply_one_eq_deriv, hfd.fderiv]
    simp
  have hdx_k : ∀ k j z, spatialVelGrad ψ z k j =
      lineDeriv ℝ (φ k : Spacetime3 → ℝ) z (single j 1, 0) := fun k j z ↦ by
    rw [spatialVelGrad_apply]
    have hj : ∇ (fun x ↦ ψ (x, z.2) k) z.1 j =
        ⟪∇ (fun x ↦ ψ (x, z.2) k) z.1, single j (1 : ℝ)⟫ := by
      rw [PiLp.inner_apply]; simp
    rw [hj, inner_gradient_left]
    have hdφ : DifferentiableAt ℝ (φ k : Spacetime3 → ℝ) z :=
      ((φ k).contDiff.differentiable (by simp) z)
    rw [hdφ.lineDeriv_eq_fderiv]
    have hcomp : (fun x ↦ ψ (x, z.2) k) = (φ k : Spacetime3 → ℝ) ∘ (fun x ↦ (id x, z.2)) := rfl
    have hfd := hdφ.hasFDerivAt.comp z.1
      ((hasFDerivAt_id (𝕜 := ℝ) z.1).prodMk (hasFDerivAt_const (𝕜 := ℝ) z.2 z.1))
    rw [hcomp, hfd.fderiv]
    simp
  have hdiv_ψ : ∀ z, spatialDiv (fun x ↦ ψ (x, z.2)) z.1 =
      ∑ k : Fin 3, lineDeriv ℝ (φ k : Spacetime3 → ℝ) z (single k 1, 0) := fun z ↦ by
    rw [spatialDiv_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk := hdx_k k k z
    rw [spatialVelGrad_apply] at hk
    have h2 : ∇ (fun x ↦ ψ (x, z.2) k) z.1 k =
        ⟪∇ (fun x ↦ ψ (x, z.2) k) z.1, single k (1 : ℝ)⟫ := by
      rw [PiLp.inner_apply]; simp
    rw [h2, inner_gradient_left] at hk
    exact hk
  have hmem_ld : ∀ (k : Fin 3) (v : Spacetime3),
      MemLp (fun z ↦ lineDeriv ℝ (φ k : Spacetime3 → ℝ) z v) 2 μQ := fun k v ↦ by
    have hcoe : (fun z ↦ lineDeriv ℝ (φ k : Spacetime3 → ℝ) z v) =
        ⇑(TestFunction.lineDerivCLM ℝ v (φ k) : 𝓓(V, ℝ)) :=
      (TestFunction.coe_lineDerivCLM (φ k) v).symm
    rw [hcoe]
    exact (TestFunction.lineDerivCLM ℝ v (φ k)).continuous.memLp_of_hasCompactSupport
      (TestFunction.lineDerivCLM ℝ v (φ k)).hasCompactSupport
  have hpoint : ∀ z, -⟪u z, timeDerivSpacetime ψ z⟫ +
        velGradPairing (G z) (spatialVelGrad ψ z) -
        convPairing (u z) (spatialVelGrad ψ z) -
        π z * spatialDiv (fun x ↦ ψ (x, z.2)) z.1 =
      ∑ k : Fin 3,
        (-(u z k * lineDeriv ℝ (φ k : Spacetime3 → ℝ) z (0, 1)) +
          (∑ j : Fin 3, G z k j * lineDeriv ℝ (φ k : Spacetime3 → ℝ) z (single j 1, 0)) -
          (∑ j : Fin 3, (u z k * u z j) * lineDeriv ℝ (φ k : Spacetime3 → ℝ) z (single j 1, 0)) -
          π z * lineDeriv ℝ (φ k : Spacetime3 → ℝ) z (single k 1, 0)) := by
    intro z
    rw [PiLp.inner_apply, velGradPairing_apply, convPairing_apply, hdiv_ψ, Finset.mul_sum]
    simp only [hdt_k, hdx_k, RCLike.inner_apply, conj_trivial]
    rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  have hint_k : ∀ k : Fin 3, IntegrableOn
      (fun z ↦ -(u z k * lineDeriv ℝ (φ k : Spacetime3 → ℝ) z (0, 1)) +
        (∑ j : Fin 3, G z k j * lineDeriv ℝ (φ k : Spacetime3 → ℝ) z (single j 1, 0)) -
        (∑ j : Fin 3, (u z k * u z j) * lineDeriv ℝ (φ k : Spacetime3 → ℝ) z (single j 1, 0)) -
        π z * lineDeriv ℝ (φ k : Spacetime3 → ℝ) z (single k 1, 0)) Q volume := fun k ↦
    ((((hui k).integrable_mul (hmem_ld k (0, 1))).neg.add
      (integrable_finsetSum _ fun j _ ↦
        (hG2 k j).integrable_mul (hmem_ld k (single j 1, 0)))).sub
      (integrable_finsetSum _ fun j _ ↦
        (hquad k j).integrable_mul (hmem_ld k (single j 1, 0)))).sub
      (hπ2.integrable_mul (hmem_ld k (single k 1, 0)))
  refine ⟨?_, ?_⟩
  · simp_rw [hpoint]
    exact integrable_finsetSum _ fun k _ ↦ hint_k k
  · simp_rw [hpoint]
    rw [integral_finsetSum _ fun k _ ↦ hint_k k]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hk0 : L k (φ k) = 0 := by rw [hL_zero k]; rfl
    rw [hL_eval k (φ k)] at hk0
    have h1 : Integrable (fun z : Spacetime3 ↦
        -(u z k * lineDeriv ℝ (φ k : Spacetime3 → ℝ) z (0, 1))) μQ :=
      ((hui k).integrable_mul (hmem_ld k (0, 1))).neg
    have h2j : ∀ j : Fin 3, Integrable (fun z : Spacetime3 ↦
        G z k j * lineDeriv ℝ (φ k : Spacetime3 → ℝ) z (single j 1, 0)) μQ := fun j ↦
      (hG2 k j).integrable_mul (hmem_ld k (single j 1, 0))
    have h3j : ∀ j : Fin 3, Integrable (fun z : Spacetime3 ↦
        (u z k * u z j) * lineDeriv ℝ (φ k : Spacetime3 → ℝ) z (single j 1, 0)) μQ := fun j ↦
      (hquad k j).integrable_mul (hmem_ld k (single j 1, 0))
    have h2 : Integrable (fun z : Spacetime3 ↦
        ∑ j : Fin 3, G z k j * lineDeriv ℝ (φ k : Spacetime3 → ℝ) z (single j 1, 0)) μQ :=
      integrable_finsetSum Finset.univ fun j _ ↦ h2j j
    have h3 : Integrable (fun z : Spacetime3 ↦
        ∑ j : Fin 3, (u z k * u z j) * lineDeriv ℝ (φ k : Spacetime3 → ℝ) z (single j 1, 0)) μQ :=
      integrable_finsetSum Finset.univ fun j _ ↦ h3j j
    have h4 : Integrable (fun z : Spacetime3 ↦
        π z * lineDeriv ℝ (φ k : Spacetime3 → ℝ) z (single k 1, 0)) μQ :=
      hπ2.integrable_mul (hmem_ld k (single k 1, 0))
    have h12 : Integrable (fun z : Spacetime3 ↦
        -(u z k * lineDeriv ℝ (φ k : Spacetime3 → ℝ) z (0, 1)) +
          ∑ j : Fin 3, G z k j * lineDeriv ℝ (φ k : Spacetime3 → ℝ) z (single j 1, 0)) μQ :=
      h1.add h2
    have h123 : Integrable (fun z : Spacetime3 ↦
        -(u z k * lineDeriv ℝ (φ k : Spacetime3 → ℝ) z (0, 1)) +
          (∑ j : Fin 3, G z k j * lineDeriv ℝ (φ k : Spacetime3 → ℝ) z (single j 1, 0)) -
          ∑ j : Fin 3, (u z k * u z j) * lineDeriv ℝ (φ k : Spacetime3 → ℝ) z (single j 1, 0)) μQ :=
      h12.sub h3
    rw [integral_sub h123 h4, integral_sub h12 h3, integral_add h1 h2, integral_neg,
      integral_finsetSum _ fun j _ ↦ h2j j, integral_finsetSum _ fun j _ ↦ h3j j]
    exact hk0

end IncompressibleNavierStokes

end
