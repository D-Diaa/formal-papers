module

public import PaperLib.Analysis.PrimitiveEquations.PeriodicLimit

/-!
# Periodic Concentration Uniqueness and Global Continuation

$L^2(\Omega)$ uniqueness of local periodic concentration strong solutions via divergence-free
advection cancellation and crosswind-vertical dissipation, together with global stitching of the
zero-viscosity local solution family across $[0, n + 1]$ for all $n \in \mathbb{N}$.

## Main declarations

* `TauCeti.PDE.localConcentration_unique_ae`:
  almost-everywhere $L^2(\Omega)$ uniqueness for any two local periodic concentration strong
  solutions on $[0, T]$ with the same initial datum, velocity field, and source.
* `TauCeti.PDE.exists_globalConcentration_local_family`:
  unconditional global stitched concentration field `(cGlob, dtCGlob)` satisfying all local
  periodic concentration strong solution clauses on every finite horizon $[0, T]$ ($T > 0$).
-/

@[expose] public section

noncomputable section

namespace TauCeti.PDE

open Filter MeasureTheory Set Topology
open PaperLib.Analysis.PrimitiveEquations PaperLib.Analysis.PDE.PrimitiveEquations
open scoped ComplexConjugate ENNReal RealInnerProductSpace

section ConcentrationUniqueness

/-- Weak $L^2(\Omega)$ temporal derivative identity tested against box Fourier characters:
the $k$-th Fourier coefficient of `dtC` is integrable on $[0, T]$ and its integral from $0$ to $t$
equals $\hat c(t, k) - \hat c(0, k)$. -/
private lemma boxFourierCoeff_weakTimeDeriv_eq {L₁ L₂ h T : ℝ} (hT : 0 ≤ T)
    {c dtC : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    (hc_lp : ∀ t ∈ Icc 0 T, MemLp (c t) 2 (volume.restrict (periodicBox L₁ L₂ h)))
    (hdt_lp : ∀ᵐ s ∂volume.restrict (Icc 0 T),
      MemLp (dtC s) 2 (volume.restrict (periodicBox L₁ L₂ h)))
    (hwt : HasScalarWeakTimeDerivOn (periodicBox L₁ L₂ h) T c dtC)
    (k : Fin 3 → ℤ) :
    IntegrableOn (fun s : ℝ ↦ boxFourierCoeff L₁ L₂ h (dtC s) k) (Icc 0 T) volume ∧
    ∀ t ∈ Icc 0 T,
      boxFourierCoeff L₁ L₂ h (c t) k - boxFourierCoeff L₁ L₂ h (c 0) k =
        ∫ s in (0 : ℝ)..t, boxFourierCoeff L₁ L₂ h (dtC s) k := by
  have hvol_fin : IsFiniteMeasure (volume.restrict (periodicBox L₁ L₂ h)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact volume_periodicBox_lt_top L₁ L₂ h⟩
  let eC : EuclideanSpace ℝ (Fin 3) → ℂ := fun x ↦ starRingEnd ℂ (boxChar L₁ L₂ h k x)
  let eRe : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ (eC x).re
  let eIm : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ (eC x).im
  have heC_cont : Continuous eC :=
    Complex.continuous_conj.comp (contDiff_boxChar L₁ L₂ h k).continuous
  have heRe_lp : MemLp eRe 2 (volume.restrict (periodicBox L₁ L₂ h)) :=
    MemLp.of_bound (Complex.continuous_re.comp heC_cont).aestronglyMeasurable 1
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs]
        exact (Complex.abs_re_le_norm (eC x)).trans_eq (by simp [eC, norm_boxChar]))
  have heIm_lp : MemLp eIm 2 (volume.restrict (periodicBox L₁ L₂ h)) :=
    MemLp.of_bound (Complex.continuous_im.comp heC_cont).aestronglyMeasurable 1
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs]
        exact (Complex.abs_im_le_norm (eC x)).trans_eq (by simp [eC, norm_boxChar]))
  have hint_mul (u : EuclideanSpace ℝ (Fin 3) → ℝ)
      (hu : IntegrableOn u (periodicBox L₁ L₂ h) volume) :
      IntegrableOn (fun x ↦ eC x * (u x : ℂ)) (periodicBox L₁ L₂ h) volume := by
    refine (Complex.ofRealCLM.integrable_comp hu).norm.mono'
      (heC_cont.aestronglyMeasurable.mul
        (Complex.ofRealCLM.integrable_comp hu).aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ by simp [eC, norm_boxChar])
  have hre_int (u : EuclideanSpace ℝ (Fin 3) → ℝ)
      (hu : IntegrableOn u (periodicBox L₁ L₂ h) volume) :
      (∫ x in periodicBox L₁ L₂ h, eC x * (u x : ℂ)).re =
        ∫ x in periodicBox L₁ L₂ h, u x * eRe x := by
    rw [show (∫ x in periodicBox L₁ L₂ h, eC x * (u x : ℂ)).re =
        Complex.reCLM (∫ x in periodicBox L₁ L₂ h, eC x * (u x : ℂ)) from rfl,
      ← Complex.reCLM.integral_comp_comm (hint_mul u hu)]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by simp [eRe, mul_comm])
  have him_int (u : EuclideanSpace ℝ (Fin 3) → ℝ)
      (hu : IntegrableOn u (periodicBox L₁ L₂ h) volume) :
      (∫ x in periodicBox L₁ L₂ h, eC x * (u x : ℂ)).im =
        ∫ x in periodicBox L₁ L₂ h, u x * eIm x := by
    rw [show (∫ x in periodicBox L₁ L₂ h, eC x * (u x : ℂ)).im =
        Complex.imCLM (∫ x in periodicBox L₁ L₂ h, eC x * (u x : ℂ)) from rfl,
      ← Complex.imCLM.integral_comp_comm (hint_mul u hu)]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by simp [eIm, mul_comm])
  have hcoeff_split (u : EuclideanSpace ℝ (Fin 3) → ℝ)
      (hu : IntegrableOn u (periodicBox L₁ L₂ h) volume) :
      boxFourierCoeff L₁ L₂ h u k =
        ((boxVol L₁ L₂ h : ℂ)⁻¹) *
          (((∫ x in periodicBox L₁ L₂ h, u x * eRe x : ℝ) : ℂ) +
            ((∫ x in periodicBox L₁ L₂ h, u x * eIm x : ℝ) : ℂ) * Complex.I) := by
    rw [boxFourierCoeff_def, boxFourierCoeffC_def]
    congr 1
    rw [← hre_int u hu, ← him_int u hu, Complex.re_add_im]
  have hdt_split :
      (fun s : ℝ ↦
        ((boxVol L₁ L₂ h : ℂ)⁻¹) *
          (((∫ x in periodicBox L₁ L₂ h, dtC s x * eRe x : ℝ) : ℂ) +
            ((∫ x in periodicBox L₁ L₂ h, dtC s x * eIm x : ℝ) : ℂ) * Complex.I))
      =ᵐ[volume.restrict (Icc 0 T)]
      fun s : ℝ ↦ boxFourierCoeff L₁ L₂ h (dtC s) k :=
    hdt_lp.mono fun s hs ↦ (hcoeff_split (dtC s) (hs.integrable one_le_two)).symm
  have hT_mem : T ∈ Icc 0 T := ⟨hT, le_rfl⟩
  have hre_T := (hwt T hT_mem eRe heRe_lp).1
  have him_T := (hwt T hT_mem eIm heIm_lp).1
  have hint_rhs :
      IntegrableOn
        (fun s : ℝ ↦
          ((boxVol L₁ L₂ h : ℂ)⁻¹) *
            (((∫ x in periodicBox L₁ L₂ h, dtC s x * eRe x : ℝ) : ℂ) +
              ((∫ x in periodicBox L₁ L₂ h, dtC s x * eIm x : ℝ) : ℂ) * Complex.I))
        (Icc 0 T) volume :=
    ((Complex.ofRealCLM.integrable_comp hre_T).add
      ((Complex.ofRealCLM.integrable_comp him_T).mul_const Complex.I)).const_mul _
  have hint_dt :
      IntegrableOn (fun s : ℝ ↦ boxFourierCoeff L₁ L₂ h (dtC s) k) (Icc 0 T) volume :=
    hint_rhs.congr hdt_split
  refine ⟨hint_dt, fun t ht ↦ ?_⟩
  have hsub_t : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have hc0_int : IntegrableOn (c 0) (periodicBox L₁ L₂ h) volume :=
    (hc_lp 0 ⟨le_rfl, hT⟩).integrable one_le_two
  have hct_int : IntegrableOn (c t) (periodicBox L₁ L₂ h) volume :=
    (hc_lp t ht).integrable one_le_two
  have hre_t := (hwt t ht eRe heRe_lp).2
  have him_t := (hwt t ht eIm heIm_lp).2
  rw [← boxFourierCoeff_sub hct_int hc0_int k, hcoeff_split (c t - c 0) (hct_int.sub hc0_int)]
  have hsub_re :
      (∫ x in periodicBox L₁ L₂ h, (c t - c 0) x * eRe x) =
        ∫ s in Icc 0 t, ∫ x in periodicBox L₁ L₂ h, dtC s x * eRe x := hre_t
  have hsub_im :
      (∫ x in periodicBox L₁ L₂ h, (c t - c 0) x * eIm x) =
        ∫ s in Icc 0 t, ∫ x in periodicBox L₁ L₂ h, dtC s x * eIm x := him_t
  rw [hsub_re, hsub_im, intervalIntegral.integral_of_le ht.1, ← integral_Icc_eq_integral_Ioc]
  have hsplit_t := ae_restrict_of_ae_restrict_of_subset hsub_t hdt_split
  rw [← integral_congr_ae hsplit_t, integral_const_mul]
  congr 1
  have hre_t_int : IntegrableOn (fun s : ℝ ↦
      ((∫ x in periodicBox L₁ L₂ h, dtC s x * eRe x : ℝ) : ℂ)) (Icc 0 t) volume :=
    Complex.ofRealCLM.integrable_comp (hwt t ht eRe heRe_lp).1
  have him_t_int : IntegrableOn (fun s : ℝ ↦
      ((∫ x in periodicBox L₁ L₂ h, dtC s x * eIm x : ℝ) : ℂ) * Complex.I)
      (Icc 0 t) volume :=
    (Complex.ofRealCLM.integrable_comp (hwt t ht eIm heIm_lp).1).mul_const Complex.I
  have hre_comm :
      (∫ s in Icc 0 t, ((∫ x in periodicBox L₁ L₂ h, dtC s x * eRe x : ℝ) : ℂ)) =
        ((∫ s in Icc 0 t, ∫ x in periodicBox L₁ L₂ h, dtC s x * eRe x : ℝ) : ℂ) :=
    Complex.ofRealCLM.integral_comp_comm (hwt t ht eRe heRe_lp).1
  have him_comm :
      (∫ s in Icc 0 t, ((∫ x in periodicBox L₁ L₂ h, dtC s x * eIm x : ℝ) : ℂ)) =
        ((∫ s in Icc 0 t, ∫ x in periodicBox L₁ L₂ h, dtC s x * eIm x : ℝ) : ℂ) :=
    Complex.ofRealCLM.integral_comp_comm (hwt t ht eIm heIm_lp).1
  rw [integral_add hre_t_int him_t_int, integral_mul_const, hre_comm, him_comm]

/-- Second-derivative box Fourier multiplier formula
$\widehat{\partial_m^2 f}(k) = -\omega_m(k)^2 \hat f(k)$ for periodic $H^2$ functions whose
$m$-th weak partial derivative also lies in $H^2$ on both the periodic box and its extension. -/
private lemma boxFourierCoeff_weakSecondPartial_eq {L₁ L₂ h : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h) (m : Fin 3)
    {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf : MemPeriodicDomainHk L₁ L₂ h 2 f) (hf_per : IsBoxPeriodic L₁ L₂ h f)
    (hdf_box : MemDomainHk (periodicBox L₁ L₂ h) 2
      (weakPartialDeriv (periodicBox L₁ L₂ h) m f))
    (hdf_ext : MemDomainHk (extPeriodicBox L₁ L₂ h) 2
      (weakPartialDeriv (extPeriodicBox L₁ L₂ h) m f))
    (k : Fin 3 → ℤ) :
    boxFourierCoeff L₁ L₂ h
        (weakPartialDeriv (periodicBox L₁ L₂ h) m
          (weakPartialDeriv (periodicBox L₁ L₂ h) m f)) k =
      -((freqVec L₁ L₂ h k m : ℂ) ^ 2) * boxFourierCoeff L₁ L₂ h f k := by
  let g := weakPartialDeriv (extPeriodicBox L₁ L₂ h) m f
  have hf1 : MemPeriodicDomainHk L₁ L₂ h 1 f := hf.mono (by omega)
  have hfg : weakPartialDeriv (periodicBox L₁ L₂ h) m f
      =ᵐ[volume.restrict (periodicBox L₁ L₂ h)] g :=
    weakPartialDeriv_periodicBox_ae_eq_ext hf1 m
  have hg1 : MemPeriodicDomainHk L₁ L₂ h 1 g :=
    ⟨(hdf_box.mono (by omega : 1 ≤ 2)).congr_ae hfg, hdf_ext.mono (by omega : 1 ≤ 2)⟩
  have hg_per : IsAeBoxPeriodicOnExt L₁ L₂ h g :=
    isAeBoxPeriodicOnExt_weakPartialDeriv_ext hf1 (isAeBoxPeriodicOnExt_of_isBoxPeriodic hf_per) m
  rw [weakPartialDeriv_congr_ae m hfg,
    boxFourierCoeff_weakPartialDeriv hL₁ hL₂ hh hg1 hg_per m k,
    boxFourierCoeff_congr_ae hfg.symm k,
    boxFourierCoeff_weakPartialDeriv hL₁ hL₂ hh hf1
      (isAeBoxPeriodicOnExt_of_isBoxPeriodic hf_per) m k]
  ring_nf
  rw [Complex.I_sq]
  ring

/-- Almost-everywhere $L^2(\Omega)$ identification between the modal $L^2$ convection operator
`embedPerH (convH1OfW (vel3Hat r) w)` and the physical 3D advection `weakConvect3D` on the
periodic box. -/
private lemma toPhys_conv0_ae_eq_weakConvect3D {ν₁ ν₂ ν₃ γ L₁ L₂ h : ℝ}
    {uh₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)}
    {u3₀ : EuclideanSpace ℝ (Fin 3) → ℝ}
    {uh dtUh : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)}
    {u3 ps : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    (hinit : IsAdmissiblePeriodicVelocityInit L₁ L₂ h uh₀ u3₀)
    (hV : IsPeriodicPEVelocityStrongSolution ν₁ ν₂ ν₃ γ L₁ L₂ h uh₀ uh dtUh u3 ps)
    {r : ℝ} (hr : 0 ≤ r) {d : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hd_mem : MemPeriodicDomainHk L₁ L₂ h 2 d) (hd_per : IsBoxPeriodic L₁ L₂ h d) :
    toPhys L₁ L₂ h hinit.1 hinit.2.1 hinit.2.2.1 0
        (embedPerH L₁ L₂ h (Nat.zero_le 1)
          (convH1OfW L₁ L₂ h hinit.1 hinit.2.1 hinit.2.2.1 (vel3Hat hinit hV r)
            (ofPeriodicHk hinit.1 hinit.2.1 hinit.2.2.1 2 d hd_mem
              (isAeBoxPeriodicOnExt_of_isBoxPeriodic hd_per))))
      =ᵐ[volume.restrict (periodicBox L₁ L₂ h)]
    weakConvect3D (periodicBox L₁ L₂ h) (uh r) (u3 r) d := by
  let hL₁ := hinit.1
  let hL₂ := hinit.2.1
  let hh := hinit.2.2.1
  let vel := vel3Hat hinit hV r
  let wH := ofPeriodicHk hL₁ hL₂ hh 2 d hd_mem (isAeBoxPeriodicOnExt_of_isBoxPeriodic hd_per)
  let w1 := embedPerH L₁ L₂ h (by omega : 1 ≤ 2) wH
  rw [embedPerH_convH1OfW hL₁ hL₂ hh vel wH, Fin.sum_univ_three]
  have hadd1 := toPhys_add_ae_eq_box hL₁ hL₂ hh 0
    (mulH2L2 L₁ L₂ h hL₁ hL₂ hh (vel 0) (derivMode L₁ L₂ h 0 w1) +
      mulH2L2 L₁ L₂ h hL₁ hL₂ hh (vel 1) (derivMode L₁ L₂ h 1 w1))
    (mulH2L2 L₁ L₂ h hL₁ hL₂ hh (vel 2) (derivMode L₁ L₂ h 2 w1))
  have hadd0 := toPhys_add_ae_eq_box hL₁ hL₂ hh 0
    (mulH2L2 L₁ L₂ h hL₁ hL₂ hh (vel 0) (derivMode L₁ L₂ h 0 w1))
    (mulH2L2 L₁ L₂ h hL₁ hL₂ hh (vel 1) (derivMode L₁ L₂ h 1 w1))
  have hdw (j : Fin 3) :
      toPhys L₁ L₂ h hL₁ hL₂ hh 0 (derivMode L₁ L₂ h j w1)
        =ᵐ[volume.restrict (periodicBox L₁ L₂ h)]
      weakPartialDeriv (periodicBox L₁ L₂ h) j d :=
    (weakPartialDeriv_toPhys_box_ae_eq hL₁ hL₂ hh 0 j w1).symm.trans <|
      EventuallyEq.of_eq <|
        (weakPartialDeriv_congr_ae j
          (toPhys_embedPerH_ae_eq_box hL₁ hL₂ hh (by omega : 1 ≤ 2) wH)).trans <|
        weakPartialDeriv_congr_ae j
          (toPhys_ofPeriodicHk_ae_eq_box hL₁ hL₂ hh 2 d hd_mem
            (isAeBoxPeriodicOnExt_of_isBoxPeriodic hd_per))
  have hterm (j : Fin 3) :
      toPhys L₁ L₂ h hL₁ hL₂ hh 0
          (mulH2L2 L₁ L₂ h hL₁ hL₂ hh (vel j) (derivMode L₁ L₂ h j w1))
        =ᵐ[volume.restrict (periodicBox L₁ L₂ h)]
      fun x ↦
        (match j with
          | ⟨0, _⟩ => fun x ↦ uh r x 0
          | ⟨1, _⟩ => fun x ↦ uh r x 1
          | ⟨2, _⟩ => u3 r) x * weakPartialDeriv (periodicBox L₁ L₂ h) j d x := by
    filter_upwards [toPhys_mulH2L2_ae_eq_box hL₁ hL₂ hh (vel j) (derivMode L₁ L₂ h j w1),
      fourierEval_vel3Hat_ae_eq_box hinit hV hr j, hdw j] with x hmul hv hdj
    rw [hmul, hv, hdj]
    fin_cases j <;> rfl
  filter_upwards [hadd1, hadd0, hterm 0, hterm 1, hterm 2] with x ha1 ha0 ht0 ht1 ht2
  rw [ha1, Pi.add_apply, ha0, Pi.add_apply, ht0, ht1, ht2, weakConvect3D_apply]

/-- **Uniqueness of local periodic concentration strong solutions**: any two solutions on
$[0, T]$ ($T > 0$) with the same initial datum $c_0$, velocity $(\mathbf{u}_h, u_3)$, and source
$s$ coincide almost everywhere on `periodicBox L₁ L₂ h` at every $t \in [0, T]$. The proof uses
only the $L^2(\Omega)$ energy identity: divergence-free advection cancels identically and
crosswind-vertical diffusion is non-positive. -/
theorem localConcentration_unique_ae
    {ν₁ ν₂ ν₃ γ L₁ L₂ h K₂ K₃ T : ℝ}
    {uh₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)}
    {u3₀ : EuclideanSpace ℝ (Fin 3) → ℝ}
    {uh dtUh : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)}
    {u3 ps : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    (hinit : IsAdmissiblePeriodicVelocityInit L₁ L₂ h uh₀ u3₀)
    (hV : IsPeriodicPEVelocityStrongSolution ν₁ ν₂ ν₃ γ L₁ L₂ h uh₀ uh dtUh u3 ps)
    (hK₂ : 0 < K₂) (hK₃ : 0 < K₃) (hT : 0 < T)
    {c₀ s : EuclideanSpace ℝ (Fin 3) → ℝ}
    {c₁ dtC₁ c₂ dtC₂ : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    (hc₁_0 : c₁ 0 = c₀) (hc₂_0 : c₂ 0 = c₀)
    (hc₁_per : ∀ t ∈ Icc 0 T, IsBoxPeriodic L₁ L₂ h (c₁ t) ∧ IsOddInZ (c₁ t))
    (hc₂_per : ∀ t ∈ Icc 0 T, IsBoxPeriodic L₁ L₂ h (c₂ t) ∧ IsOddInZ (c₂ t))
    (hc₁_mem : ∀ t ∈ Icc 0 T, MemPeriodicDomainHk L₁ L₂ h 2 (c₁ t))
    (hc₂_mem : ∀ t ∈ Icc 0 T, MemPeriodicDomainHk L₁ L₂ h 2 (c₂ t))
    (hc₁_grad : ∀ᵐ t ∂volume.restrict (Icc 0 T),
      MemDomainHk (periodicBox L₁ L₂ h) 2
        (weakPartialDeriv (periodicBox L₁ L₂ h) 1 (c₁ t)) ∧
      MemDomainHk (extPeriodicBox L₁ L₂ h) 2
        (weakPartialDeriv (extPeriodicBox L₁ L₂ h) 1 (c₁ t)) ∧
      MemDomainHk (periodicBox L₁ L₂ h) 2
        (weakPartialDeriv (periodicBox L₁ L₂ h) 2 (c₁ t)) ∧
      MemDomainHk (extPeriodicBox L₁ L₂ h) 2
        (weakPartialDeriv (extPeriodicBox L₁ L₂ h) 2 (c₁ t)))
    (hc₂_grad : ∀ᵐ t ∂volume.restrict (Icc 0 T),
      MemDomainHk (periodicBox L₁ L₂ h) 2
        (weakPartialDeriv (periodicBox L₁ L₂ h) 1 (c₂ t)) ∧
      MemDomainHk (extPeriodicBox L₁ L₂ h) 2
        (weakPartialDeriv (extPeriodicBox L₁ L₂ h) 1 (c₂ t)) ∧
      MemDomainHk (periodicBox L₁ L₂ h) 2
        (weakPartialDeriv (periodicBox L₁ L₂ h) 2 (c₂ t)) ∧
      MemDomainHk (extPeriodicBox L₁ L₂ h) 2
        (weakPartialDeriv (extPeriodicBox L₁ L₂ h) 2 (c₂ t)))
    (hdt₁_mem : ∀ᵐ t ∂volume.restrict (Icc 0 T),
      MemPeriodicDomainHk L₁ L₂ h 1 (dtC₁ t))
    (hdt₂_mem : ∀ᵐ t ∂volume.restrict (Icc 0 T),
      MemPeriodicDomainHk L₁ L₂ h 1 (dtC₂ t))
    (hdt₁_int : IntegrableOn
      (fun t : ℝ ↦ domainHkNormSq (periodicBox L₁ L₂ h) 1 (dtC₁ t)) (Icc 0 T) volume)
    (hdt₂_int : IntegrableOn
      (fun t : ℝ ↦ domainHkNormSq (periodicBox L₁ L₂ h) 1 (dtC₂ t)) (Icc 0 T) volume)
    (hwt₁ : HasScalarWeakTimeDerivOn (periodicBox L₁ L₂ h) T c₁ dtC₁)
    (hwt₂ : HasScalarWeakTimeDerivOn (periodicBox L₁ L₂ h) T c₂ dtC₂)
    (hpde₁ : ∀ᵐ t ∂volume.restrict (Icc 0 T),
      (fun x ↦ dtC₁ t x + weakConvect3D (periodicBox L₁ L₂ h) (uh t) (u3 t) (c₁ t) x -
        (1 / h) * u3 t x -
        (K₂ * weakPartialDeriv (periodicBox L₁ L₂ h) 1
            (weakPartialDeriv (periodicBox L₁ L₂ h) 1 (c₁ t)) x +
          K₃ * weakPartialDeriv (periodicBox L₁ L₂ h) 2
            (weakPartialDeriv (periodicBox L₁ L₂ h) 2 (c₁ t)) x) - s x)
        =ᵐ[volume.restrict (periodicBox L₁ L₂ h)] 0)
    (hpde₂ : ∀ᵐ t ∂volume.restrict (Icc 0 T),
      (fun x ↦ dtC₂ t x + weakConvect3D (periodicBox L₁ L₂ h) (uh t) (u3 t) (c₂ t) x -
        (1 / h) * u3 t x -
        (K₂ * weakPartialDeriv (periodicBox L₁ L₂ h) 1
            (weakPartialDeriv (periodicBox L₁ L₂ h) 1 (c₂ t)) x +
          K₃ * weakPartialDeriv (periodicBox L₁ L₂ h) 2
            (weakPartialDeriv (periodicBox L₁ L₂ h) 2 (c₂ t)) x) - s x)
        =ᵐ[volume.restrict (periodicBox L₁ L₂ h)] 0) :
    ∀ t ∈ Icc 0 T, c₁ t =ᵐ[volume.restrict (periodicBox L₁ L₂ h)] c₂ t := by
  let hL₁ := hinit.1
  let hL₂ := hinit.2.1
  let hh := hinit.2.2.1
  have hvol_pos : 0 < boxVol L₁ L₂ h := boxVol_pos hL₁ hL₂ hh
  have hvol_fin : IsFiniteMeasure (volume.restrict (periodicBox L₁ L₂ h)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact volume_periodicBox_lt_top L₁ L₂ h⟩
  have hrestrict_eq : volume.restrict (Ioo 0 T) = volume.restrict (Icc 0 T) :=
    Measure.restrict_congr_set Ioo_ae_eq_Icc
  let d : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ := fun t ↦ c₁ t - c₂ t
  let dtD : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ := fun t ↦ dtC₁ t - dtC₂ t
  have hd_per (t : ℝ) (ht : t ∈ Icc 0 T) : IsBoxPeriodic L₁ L₂ h (d t) :=
    (hc₁_per t ht).1.sub (hc₂_per t ht).1
  have hd_mem (t : ℝ) (ht : t ∈ Icc 0 T) : MemPeriodicDomainHk L₁ L₂ h 2 (d t) :=
    (hc₁_mem t ht).sub (hc₂_mem t ht)
  have hc₁_lp (t : ℝ) (ht : t ∈ Icc 0 T) :
      MemLp (c₁ t) 2 (volume.restrict (periodicBox L₁ L₂ h)) :=
    (memDomainHk_zero_iff_memLp (isOpen_periodicBox L₁ L₂ h)).mp
      ((hc₁_mem t ht).1.mono (Nat.zero_le 2))
  have hc₂_lp (t : ℝ) (ht : t ∈ Icc 0 T) :
      MemLp (c₂ t) 2 (volume.restrict (periodicBox L₁ L₂ h)) :=
    (memDomainHk_zero_iff_memLp (isOpen_periodicBox L₁ L₂ h)).mp
      ((hc₂_mem t ht).1.mono (Nat.zero_le 2))
  have hdt₁_lp : ∀ᵐ r ∂volume.restrict (Icc 0 T),
      MemLp (dtC₁ r) 2 (volume.restrict (periodicBox L₁ L₂ h)) :=
    hdt₁_mem.mono fun r hr ↦
      (memDomainHk_zero_iff_memLp (isOpen_periodicBox L₁ L₂ h)).mp (hr.1.mono zero_le_one)
  have hdt₂_lp : ∀ᵐ r ∂volume.restrict (Icc 0 T),
      MemLp (dtC₂ r) 2 (volume.restrict (periodicBox L₁ L₂ h)) :=
    hdt₂_mem.mono fun r hr ↦
      (memDomainHk_zero_iff_memLp (isOpen_periodicBox L₁ L₂ h)).mp (hr.1.mono zero_le_one)
  -- Construct `wH : ℝ → PerH` (in `H²`), `z : ℝ → PerH`,
  -- and `dtZ : ℝ → PerH` (in `L²`).
  let wH : ℝ → PerH := fun t ↦
    @dite _ (t ∈ Icc 0 T) (Classical.propDecidable _)
      (fun ht ↦ ofPeriodicHk hL₁ hL₂ hh 2 (d t) (hd_mem t ht)
        (isAeBoxPeriodicOnExt_of_isBoxPeriodic (hd_per t ht)))
      (fun _ ↦ 0)
  let z : ℝ → PerH := fun t ↦ embedPerH L₁ L₂ h (Nat.zero_le 2) (wH t)
  have hz_coeff (t : ℝ) (ht : t ∈ Icc 0 T) (k : Fin 3 → ℤ) :
      (z t).1 k = boxFourierCoeff L₁ L₂ h (d t) k := by
    rw [← modeCoeff_zero L₁ L₂ h (z t) k]
    dsimp only [z]
    rw [modeCoeff_embedPerH]
    dsimp only [wH]
    rw [dite_eq_left_of_eq_true (eq_true ht), modeCoeff_ofPeriodicHk]
  have hz0 : z 0 = 0 := by
    ext k
    rw [hz_coeff 0 ⟨le_rfl, hT.le⟩ k]
    have hd0 : d 0 = 0 := by dsimp only [d]; rw [hc₁_0, hc₂_0, sub_self]
    rw [hd0, boxFourierCoeff_def, boxFourierCoeffC_def]
    simp
  let dtZ : ℝ → PerH := fun r ↦
    @dite _ (Summable fun k ↦ ‖boxFourierCoeff L₁ L₂ h (dtD r) k‖ ^ 2)
      (Classical.propDecidable _)
      (fun hs ↦ PerH.ofSummable (boxFourierCoeff L₁ L₂ h (dtD r)) hs
        (boxFourierCoeff_neg L₁ L₂ h (dtD r)))
      (fun _ ↦ 0)
  have hdtZ_ae : ∀ᵐ r ∂volume.restrict (Ioo 0 T),
      (∀ k : Fin 3 → ℤ, (dtZ r).1 k = boxFourierCoeff L₁ L₂ h (dtD r) k) ∧
      ‖dtZ r‖ ^ 2 ≤ 2 * (boxVol L₁ L₂ h)⁻¹ *
        (domainHkNormSq (periodicBox L₁ L₂ h) 1 (dtC₁ r) +
          domainHkNormSq (periodicBox L₁ L₂ h) 1 (dtC₂ r)) := by
    rw [hrestrict_eq]
    filter_upwards [hdt₁_mem, hdt₂_mem] with r hr1 hr2
    have hmem1 : MemPeriodicDomainHk L₁ L₂ h 1 (dtD r) := hr1.sub hr2
    have hlp : MemLp (dtD r) 2 (volume.restrict (periodicBox L₁ L₂ h)) :=
      (memDomainHk_zero_iff_memLp (isOpen_periodicBox L₁ L₂ h)).mp (hmem1.1.mono zero_le_one)
    have hsum := hasSum_sq_boxFourierCoeff hL₁ hL₂ hh hlp
    have hcoeff (k : Fin 3 → ℤ) : (dtZ r).1 k = boxFourierCoeff L₁ L₂ h (dtD r) k := by
      dsimp only [dtZ]
      rw [dite_eq_left_of_eq_true (eq_true hsum.summable), PerH.ofSummable_apply]
    refine ⟨hcoeff, ?_⟩
    have hnorm : ‖dtZ r‖ ^ 2 =
        (boxVol L₁ L₂ h)⁻¹ * domainHkNormSq (periodicBox L₁ L₂ h) 0 (dtD r) := by
      rw [norm_sq_PerH, domainHkNormSq_zero_eq_setIntegral_sq (isOpen_periodicBox L₁ L₂ h) hlp]
      simp_rw [hcoeff]
      exact hsum.tsum_eq
    have hmono := domainHkNormSq_mono zero_le_one hmem1.1
    have hadd : domainHkNormSq (periodicBox L₁ L₂ h) 1 (dtD r) ≤
        2 * domainHkNormSq (periodicBox L₁ L₂ h) 1 (dtC₁ r) +
          2 * domainHkNormSq (periodicBox L₁ L₂ h) 1 (dtC₂ r) := by
      have hsub_eq : dtD r = dtC₁ r + (-dtC₂ r) := sub_eq_add_neg _ _
      rw [hsub_eq]
      have h := domainHkNormSq_add_le hr1.1 hr2.1.neg
      rwa [domainHkNormSq_neg] at h
    rw [hnorm]
    have hinv_nn : 0 ≤ (boxVol L₁ L₂ h)⁻¹ := inv_nonneg.mpr hvol_pos.le
    nlinarith only [hmono, hadd, hinv_nn]
  -- Coordinatewise weak time derivative identity for `d` and `dtD`.
  have hcoord_wt (k : Fin 3 → ℤ) :
      IntegrableOn (fun s : ℝ ↦ (dtZ s).1 k) (Ioo 0 T) volume ∧
      ∀ t ∈ Icc 0 T, (z t - z 0).1 k = ∫ s in (0 : ℝ)..t, (dtZ s).1 k := by
    have h1 := boxFourierCoeff_weakTimeDeriv_eq hT.le hc₁_lp hdt₁_lp hwt₁ k
    have h2 := boxFourierCoeff_weakTimeDeriv_eq hT.le hc₂_lp hdt₂_lp hwt₂ k
    have hae_k : (fun s : ℝ ↦ boxFourierCoeff L₁ L₂ h (dtC₁ s) k -
        boxFourierCoeff L₁ L₂ h (dtC₂ s) k) =ᵐ[volume.restrict (Ioo 0 T)]
        fun s : ℝ ↦ (dtZ s).1 k := by
      have h12 : ∀ᵐ s ∂volume.restrict (Ioo 0 T),
          MemLp (dtC₁ s) 2 (volume.restrict (periodicBox L₁ L₂ h)) ∧
          MemLp (dtC₂ s) 2 (volume.restrict (periodicBox L₁ L₂ h)) := by
        rw [hrestrict_eq]; exact hdt₁_lp.and hdt₂_lp
      filter_upwards [h12, hdtZ_ae] with s ⟨hs1, hs2⟩ ⟨hcz, _⟩
      rw [hcz k, boxFourierCoeff_sub (hs1.integrable one_le_two) (hs2.integrable one_le_two) k]
    have hint_sub : IntegrableOn (fun s : ℝ ↦ boxFourierCoeff L₁ L₂ h (dtC₁ s) k -
        boxFourierCoeff L₁ L₂ h (dtC₂ s) k) (Ioo 0 T) volume :=
      (h1.1.sub h2.1).congr_set_ae Ioo_ae_eq_Icc
    refine ⟨hint_sub.congr hae_k, fun t ht ↦ ?_⟩
    have hct1 : IntegrableOn (c₁ t) (periodicBox L₁ L₂ h) volume :=
      (hc₁_lp t ht).integrable one_le_two
    have hct2 : IntegrableOn (c₂ t) (periodicBox L₁ L₂ h) volume :=
      (hc₂_lp t ht).integrable one_le_two
    have hi1 : IntervalIntegrable (fun s ↦ boxFourierCoeff L₁ L₂ h (dtC₁ s) k) volume 0 t :=
      intervalIntegrable_iff_integrableOn_Icc_of_le ht.1 |>.2
        (h1.1.mono_set (Icc_subset_Icc_right ht.2))
    have hi2 : IntervalIntegrable (fun s ↦ boxFourierCoeff L₁ L₂ h (dtC₂ s) k) volume 0 t :=
      intervalIntegrable_iff_integrableOn_Icc_of_le ht.1 |>.2
        (h2.1.mono_set (Icc_subset_Icc_right ht.2))
    have hdt_eq_t : ∫ s in (0 : ℝ)..t, (boxFourierCoeff L₁ L₂ h (dtC₁ s) k -
        boxFourierCoeff L₁ L₂ h (dtC₂ s) k) = ∫ s in (0 : ℝ)..t, (dtZ s).1 k := by
      rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      exact integral_congr_ae (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right ht.2)
        hae_k)
    rw [hz0, sub_zero, hz_coeff t ht k, boxFourierCoeff_sub hct1 hct2 k, ← hdt_eq_t,
      intervalIntegral.integral_sub hi1 hi2, ← h1.2 t ht, ← h2.2 t ht, hc₁_0, hc₂_0]
    ring
  -- `dtZ ∈ L²(0, T; PerH)` and `z t - z 0 = ∫₀ᵗ dtZ r dr`.
  have hdtZ_meas : AEStronglyMeasurable dtZ (volume.restrict (Ioo 0 T)) :=
    aestronglyMeasurable_perH_of_coords fun k ↦ (hcoord_wt k).1.aestronglyMeasurable
  have hdtZ_lp : MemLp dtZ 2 (volume.restrict (Ioo 0 T)) := by
    rw [memLp_two_iff_integrable_sq_norm hdtZ_meas]
    have hdom_Icc : IntegrableOn (fun r : ℝ ↦ 2 * (boxVol L₁ L₂ h)⁻¹ *
        (domainHkNormSq (periodicBox L₁ L₂ h) 1 (dtC₁ r) +
          domainHkNormSq (periodicBox L₁ L₂ h) 1 (dtC₂ r))) (Icc 0 T) volume :=
      (hdt₁_int.add hdt₂_int).const_mul _
    have hdom : IntegrableOn (fun r : ℝ ↦ 2 * (boxVol L₁ L₂ h)⁻¹ *
        (domainHkNormSq (periodicBox L₁ L₂ h) 1 (dtC₁ r) +
          domainHkNormSq (periodicBox L₁ L₂ h) 1 (dtC₂ r))) (Ioo 0 T) volume :=
      hdom_Icc.congr_set_ae Ioo_ae_eq_Icc
    exact hdom.mono' (hdtZ_meas.norm.pow 2)
      (hdtZ_ae.mono fun r hr ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hr.2)
  have hfin_Ioo : IsFiniteMeasure (volume.restrict (Ioo 0 T)) :=
    isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
  have hdtZ_int : IntegrableOn dtZ (Ioo 0 T) volume := hdtZ_lp.integrable one_le_two
  have hz_int : ∀ t ∈ Icc 0 T, z t - z 0 = ∫ r in (0 : ℝ)..t, dtZ r := by
    intro t ht
    ext k
    let ev : PerH →L[ℝ] ℂ :=
      LinearMap.mkContinuous
        { toFun := fun x : PerH ↦ x.1 k
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
        1 fun x ↦ by
          rw [one_mul]
          have h1 := (hasSum_norm_sq_L2Freq x.1).summable.le_tsum k (fun _ _ ↦ sq_nonneg _)
          have h2 := (norm_sq_PerH x).symm
          change ‖x.1 k‖ ≤ ‖x‖
          nlinarith only [h1, h2, norm_nonneg (x.1 k), norm_nonneg x]
    have hev (x : PerH) : ev x = x.1 k := rfl
    have hdt_Ioc : IntegrableOn dtZ (Ioc 0 t) volume :=
      (hdtZ_int.congr_set_ae Ioo_ae_eq_Ioc.symm).mono_set (Ioc_subset_Ioc_right ht.2)
    rw [(hcoord_wt k).2 t ht, ← hev, intervalIntegral.integral_of_le ht.1,
      intervalIntegral.integral_of_le ht.1, ← ev.integral_comp_comm hdt_Ioc]
    rfl
  -- Energy identity on `[0, T]`.
  have henergy := norm_sq_sub_norm_sq_eq_two_mul_integral_inner hT.le hdtZ_lp hz_int
  -- Dissipation: `⟪dtZ r, z r⟫ ≤ 0` for a.e. `r ∈ Ioo 0 T`.
  have hdiss : ∀ᵐ r ∂volume.restrict (Ioo 0 T), ⟪dtZ r, z r⟫ ≤ 0 := by
    have hgrad1_Ioo : ∀ᵐ r ∂volume.restrict (Ioo 0 T),
        MemDomainHk (periodicBox L₁ L₂ h) 2
          (weakPartialDeriv (periodicBox L₁ L₂ h) 1 (c₁ r)) ∧
        MemDomainHk (extPeriodicBox L₁ L₂ h) 2
          (weakPartialDeriv (extPeriodicBox L₁ L₂ h) 1 (c₁ r)) ∧
        MemDomainHk (periodicBox L₁ L₂ h) 2
          (weakPartialDeriv (periodicBox L₁ L₂ h) 2 (c₁ r)) ∧
        MemDomainHk (extPeriodicBox L₁ L₂ h) 2
          (weakPartialDeriv (extPeriodicBox L₁ L₂ h) 2 (c₁ r)) := by
      rw [hrestrict_eq]; exact hc₁_grad
    have hgrad2_Ioo : ∀ᵐ r ∂volume.restrict (Ioo 0 T),
        MemDomainHk (periodicBox L₁ L₂ h) 2
          (weakPartialDeriv (periodicBox L₁ L₂ h) 1 (c₂ r)) ∧
        MemDomainHk (extPeriodicBox L₁ L₂ h) 2
          (weakPartialDeriv (extPeriodicBox L₁ L₂ h) 1 (c₂ r)) ∧
        MemDomainHk (periodicBox L₁ L₂ h) 2
          (weakPartialDeriv (periodicBox L₁ L₂ h) 2 (c₂ r)) ∧
        MemDomainHk (extPeriodicBox L₁ L₂ h) 2
          (weakPartialDeriv (extPeriodicBox L₁ L₂ h) 2 (c₂ r)) := by
      rw [hrestrict_eq]; exact hc₂_grad
    have hpde1_Ioo : ∀ᵐ r ∂volume.restrict (Ioo 0 T),
        (fun x ↦ dtC₁ r x + weakConvect3D (periodicBox L₁ L₂ h) (uh r) (u3 r) (c₁ r) x -
          (1 / h) * u3 r x -
          (K₂ * weakPartialDeriv (periodicBox L₁ L₂ h) 1
              (weakPartialDeriv (periodicBox L₁ L₂ h) 1 (c₁ r)) x +
            K₃ * weakPartialDeriv (periodicBox L₁ L₂ h) 2
              (weakPartialDeriv (periodicBox L₁ L₂ h) 2 (c₁ r)) x) - s x)
          =ᵐ[volume.restrict (periodicBox L₁ L₂ h)] 0 := by
      rw [hrestrict_eq]; exact hpde₁
    have hpde2_Ioo : ∀ᵐ r ∂volume.restrict (Ioo 0 T),
        (fun x ↦ dtC₂ r x + weakConvect3D (periodicBox L₁ L₂ h) (uh r) (u3 r) (c₂ r) x -
          (1 / h) * u3 r x -
          (K₂ * weakPartialDeriv (periodicBox L₁ L₂ h) 1
              (weakPartialDeriv (periodicBox L₁ L₂ h) 1 (c₂ r)) x +
            K₃ * weakPartialDeriv (periodicBox L₁ L₂ h) 2
              (weakPartialDeriv (periodicBox L₁ L₂ h) 2 (c₂ r)) x) - s x)
          =ᵐ[volume.restrict (periodicBox L₁ L₂ h)] 0 := by
      rw [hrestrict_eq]; exact hpde₂
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hdtZ_ae, hgrad1_Ioo, hgrad2_Ioo,
      hpde1_Ioo, hpde2_Ioo]
      with r hr ⟨hdtZ_k, _⟩ ⟨hg1_b1, hg1_e1, hg1_b2, hg1_e2⟩
        ⟨hg2_b1, hg2_e1, hg2_b2, hg2_e2⟩ hp1 hp2
    have hrIcc : r ∈ Icc 0 T := Ioo_subset_Icc_self hr
    have hdm : MemPeriodicDomainHk L₁ L₂ h 2 (d r) := hd_mem r hrIcc
    have hdp : IsBoxPeriodic L₁ L₂ h (d r) := hd_per r hrIcc
    have hdb (m : Fin 3)
        (h1 : MemDomainHk (periodicBox L₁ L₂ h) 2
          (weakPartialDeriv (periodicBox L₁ L₂ h) m (c₁ r)))
        (h2 : MemDomainHk (periodicBox L₁ L₂ h) 2
          (weakPartialDeriv (periodicBox L₁ L₂ h) m (c₂ r))) :
        MemDomainHk (periodicBox L₁ L₂ h) 2
          (weakPartialDeriv (periodicBox L₁ L₂ h) m (d r)) :=
      (h1.sub h2).congr_ae
        (weakPartialDeriv_sub_ae m ((hc₁_mem r hrIcc).1.mono (by omega : 1 ≤ 2))
          ((hc₂_mem r hrIcc).1.mono (by omega : 1 ≤ 2))).symm
    have hde (m : Fin 3)
        (h1 : MemDomainHk (extPeriodicBox L₁ L₂ h) 2
          (weakPartialDeriv (extPeriodicBox L₁ L₂ h) m (c₁ r)))
        (h2 : MemDomainHk (extPeriodicBox L₁ L₂ h) 2
          (weakPartialDeriv (extPeriodicBox L₁ L₂ h) m (c₂ r))) :
        MemDomainHk (extPeriodicBox L₁ L₂ h) 2
          (weakPartialDeriv (extPeriodicBox L₁ L₂ h) m (d r)) :=
      (h1.sub h2).congr_ae
        (weakPartialDeriv_sub_ae m ((hc₁_mem r hrIcc).2.mono (by omega : 1 ≤ 2))
          ((hc₂_mem r hrIcc).2.mono (by omega : 1 ≤ 2))).symm
    have hd_b1 := hdb 1 hg1_b1 hg2_b1
    have hd_e1 := hde 1 hg1_e1 hg2_e1
    have hd_b2 := hdb 2 hg1_b2 hg2_b2
    have hd_e2 := hde 2 hg1_e2 hg2_e2
    have hdd1_lp : MemLp (weakPartialDeriv (periodicBox L₁ L₂ h) 1
        (weakPartialDeriv (periodicBox L₁ L₂ h) 1 (d r))) 2
        (volume.restrict (periodicBox L₁ L₂ h)) :=
      (memDomainHk_zero_iff_memLp (isOpen_periodicBox L₁ L₂ h)).mp
        ((hd_b1.mono (by omega : 1 ≤ 2)).weakPartialDeriv_mem 1)
    have hdd2_lp : MemLp (weakPartialDeriv (periodicBox L₁ L₂ h) 2
        (weakPartialDeriv (periodicBox L₁ L₂ h) 2 (d r))) 2
        (volume.restrict (periodicBox L₁ L₂ h)) :=
      (memDomainHk_zero_iff_memLp (isOpen_periodicBox L₁ L₂ h)).mp
        ((hd_b2.mono (by omega : 1 ≤ 2)).weakPartialDeriv_mem 2)
    let wHr : PerH := ofPeriodicHk hL₁ hL₂ hh 2 (d r) hdm
      (isAeBoxPeriodicOnExt_of_isBoxPeriodic hdp)
    have hwHr_eq : wH r = wHr := by
      dsimp only [wH]; exact dite_eq_left_of_eq_true (eq_true hrIcc)
    let conv0 : PerH := embedPerH L₁ L₂ h (Nat.zero_le 1)
      (convH1OfW L₁ L₂ h hL₁ hL₂ hh (vel3Hat hinit hV r) wHr)
    have hconv_ae : toPhys L₁ L₂ h hL₁ hL₂ hh 0 conv0
        =ᵐ[volume.restrict (periodicBox L₁ L₂ h)]
        weakConvect3D (periodicBox L₁ L₂ h) (uh r) (u3 r) (d r) :=
      toPhys_conv0_ae_eq_weakConvect3D hinit hV hrIcc.1 hdm hdp
    have hconv_lp : MemLp (weakConvect3D (periodicBox L₁ L₂ h) (uh r) (u3 r) (d r)) 2
        (volume.restrict (periodicBox L₁ L₂ h)) :=
      ((memDomainHk_zero_iff_memLp (isOpen_periodicBox L₁ L₂ h)).mp
        ((memPeriodicDomainHk_toPhys hL₁ hL₂ hh 0 conv0).1)).ae_eq hconv_ae
    -- Difference PDE holds a.e. on `periodicBox L₁ L₂ h`.
    have hdiff_pde : dtD r =ᵐ[volume.restrict (periodicBox L₁ L₂ h)]
        (-1 : ℝ) • weakConvect3D (periodicBox L₁ L₂ h) (uh r) (u3 r) (d r) +
          K₂ • weakPartialDeriv (periodicBox L₁ L₂ h) 1
            (weakPartialDeriv (periodicBox L₁ L₂ h) 1 (d r)) +
          K₃ • weakPartialDeriv (periodicBox L₁ L₂ h) 2
            (weakPartialDeriv (periodicBox L₁ L₂ h) 2 (d r)) := by
      have hdp0 := weakPartialDeriv_sub_ae (Ω := periodicBox L₁ L₂ h) 0
        ((hc₁_mem r hrIcc).1.mono (by omega : 1 ≤ 2))
        ((hc₂_mem r hrIcc).1.mono (by omega : 1 ≤ 2))
      have hdp1 := weakPartialDeriv_sub_ae (Ω := periodicBox L₁ L₂ h) 1
        ((hc₁_mem r hrIcc).1.mono (by omega : 1 ≤ 2))
        ((hc₂_mem r hrIcc).1.mono (by omega : 1 ≤ 2))
      have hdp2 := weakPartialDeriv_sub_ae (Ω := periodicBox L₁ L₂ h) 2
        ((hc₁_mem r hrIcc).1.mono (by omega : 1 ≤ 2))
        ((hc₂_mem r hrIcc).1.mono (by omega : 1 ≤ 2))
      have hdd1_sub :
          weakPartialDeriv (periodicBox L₁ L₂ h) 1
            (weakPartialDeriv (periodicBox L₁ L₂ h) 1 (d r))
            =ᵐ[volume.restrict (periodicBox L₁ L₂ h)]
          weakPartialDeriv (periodicBox L₁ L₂ h) 1
            (weakPartialDeriv (periodicBox L₁ L₂ h) 1 (c₁ r)) -
          weakPartialDeriv (periodicBox L₁ L₂ h) 1
            (weakPartialDeriv (periodicBox L₁ L₂ h) 1 (c₂ r)) := by
        rw [weakPartialDeriv_congr_ae 1 hdp1]
        exact weakPartialDeriv_sub_ae 1 (hg1_b1.mono (by omega : 1 ≤ 2))
          (hg2_b1.mono (by omega : 1 ≤ 2))
      have hdd2_sub :
          weakPartialDeriv (periodicBox L₁ L₂ h) 2
            (weakPartialDeriv (periodicBox L₁ L₂ h) 2 (d r))
            =ᵐ[volume.restrict (periodicBox L₁ L₂ h)]
          weakPartialDeriv (periodicBox L₁ L₂ h) 2
            (weakPartialDeriv (periodicBox L₁ L₂ h) 2 (c₁ r)) -
          weakPartialDeriv (periodicBox L₁ L₂ h) 2
            (weakPartialDeriv (periodicBox L₁ L₂ h) 2 (c₂ r)) := by
        rw [weakPartialDeriv_congr_ae 2 hdp2]
        exact weakPartialDeriv_sub_ae 2 (hg1_b2.mono (by omega : 1 ≤ 2))
          (hg2_b2.mono (by omega : 1 ≤ 2))
      filter_upwards [hp1, hp2, hdp0, hdp1, hdp2, hdd1_sub, hdd2_sub] with x hx1 hx2
        h0 h1 h2 h11 h22
      simp only [Pi.zero_apply] at hx1 hx2
      simp only [dtD, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        weakConvect3D_apply] at hx1 hx2 h0 h1 h2 h11 h22 ⊢
      rw [h0, h1, h2, h11, h22]
      linarith only [hx1, hx2]
    let dd1 : PerH := PerH.ofSummable
      (boxFourierCoeff L₁ L₂ h
        (weakPartialDeriv (periodicBox L₁ L₂ h) 1
          (weakPartialDeriv (periodicBox L₁ L₂ h) 1 (d r))))
      (hasSum_sq_boxFourierCoeff hL₁ hL₂ hh hdd1_lp).summable
      (boxFourierCoeff_neg L₁ L₂ h _)
    let dd2 : PerH := PerH.ofSummable
      (boxFourierCoeff L₁ L₂ h
        (weakPartialDeriv (periodicBox L₁ L₂ h) 2
          (weakPartialDeriv (periodicBox L₁ L₂ h) 2 (d r))))
      (hasSum_sq_boxFourierCoeff hL₁ hL₂ hh hdd2_lp).summable
      (boxFourierCoeff_neg L₁ L₂ h _)
    have hdtZ_eq : dtZ r = -conv0 + K₂ • dd1 + K₃ • dd2 := by
      ext k
      have hi_c := (hconv_lp.integrable one_le_two).smul (-1 : ℝ)
      have hi_1 := (hdd1_lp.integrable one_le_two).smul K₂
      have hi_2 := (hdd2_lp.integrable one_le_two).smul K₃
      rw [hdtZ_k k, boxFourierCoeff_congr_ae hdiff_pde k,
        boxFourierCoeff_add (hi_c.add hi_1) hi_2 k,
        boxFourierCoeff_add hi_c hi_1 k,
        boxFourierCoeff_smul, boxFourierCoeff_smul, boxFourierCoeff_smul,
        boxFourierCoeff_congr_ae hconv_ae.symm k, boxFourierCoeff_toPhys, modeCoeff_zero]
      simp only [Submodule.coe_add, Submodule.coe_neg, Submodule.coe_smul_of_tower,
        lp.coeFn_add, lp.coeFn_neg, lp.coeFn_smul, Pi.add_apply, Pi.neg_apply, Pi.smul_apply,
        Complex.real_smul, PerH.ofSummable_apply, dd1, dd2]
      push_cast
      ring
    have hconv_zero : ⟪conv0, z r⟫ = 0 := by
      have hz_eq : z r = embedPerH L₁ L₂ h (Nat.zero_le 1)
          (embedPerH L₁ L₂ h (by omega : 1 ≤ 2) wHr) := by
        dsimp only [z]; rw [hwHr_eq, embedPerH_comp]
      rw [hz_eq]
      dsimp only [conv0]
      rw [embedPerH_convH1OfW hL₁ hL₂ hh, sum_inner]
      exact sum_inner_mulH2L2_derivMode_self_eq_zero hL₁ hL₂ hh (vel3Hat hinit hV r)
        (vel3Hat_div_free hinit hV hrIcc.1) (embedPerH L₁ L₂ h (by omega : 1 ≤ 2) wHr)
    have hdd1_le : ⟪dd1, z r⟫ ≤ 0 := by
      rw [inner_PerH]
      refine tsum_nonpos fun k ↦ ?_
      have hk1 : dd1.1 k = -((freqVec L₁ L₂ h k 1 : ℂ) ^ 2) * (z r).1 k := by
        dsimp only [dd1]
        rw [PerH.ofSummable_apply,
          boxFourierCoeff_weakSecondPartial_eq hL₁ hL₂ hh 1 hdm hdp hd_b1 hd_e1 k,
          hz_coeff r hrIcc k]
      rw [hk1]
      have hcast : -((freqVec L₁ L₂ h k 1 : ℂ) ^ 2) =
          ((-(freqVec L₁ L₂ h k 1 ^ 2) : ℝ) : ℂ) := by
        push_cast; ring
      rw [hcast, map_mul, Complex.conj_ofReal, mul_assoc, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      have hre_nn : 0 ≤ (starRingEnd ℂ ((z r).1 k) * (z r).1 k).re := by
        rw [Complex.mul_re, Complex.conj_re, Complex.conj_im]
        nlinarith only [mul_self_nonneg ((z r).1 k).re, mul_self_nonneg ((z r).1 k).im]
      nlinarith only [sq_nonneg (freqVec L₁ L₂ h k 1), hre_nn]
    have hdd2_le : ⟪dd2, z r⟫ ≤ 0 := by
      rw [inner_PerH]
      refine tsum_nonpos fun k ↦ ?_
      have hk2 : dd2.1 k = -((freqVec L₁ L₂ h k 2 : ℂ) ^ 2) * (z r).1 k := by
        dsimp only [dd2]
        rw [PerH.ofSummable_apply,
          boxFourierCoeff_weakSecondPartial_eq hL₁ hL₂ hh 2 hdm hdp hd_b2 hd_e2 k,
          hz_coeff r hrIcc k]
      rw [hk2]
      have hcast : -((freqVec L₁ L₂ h k 2 : ℂ) ^ 2) =
          ((-(freqVec L₁ L₂ h k 2 ^ 2) : ℝ) : ℂ) := by
        push_cast; ring
      rw [hcast, map_mul, Complex.conj_ofReal, mul_assoc, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      have hre_nn : 0 ≤ (starRingEnd ℂ ((z r).1 k) * (z r).1 k).re := by
        rw [Complex.mul_re, Complex.conj_re, Complex.conj_im]
        nlinarith only [mul_self_nonneg ((z r).1 k).re, mul_self_nonneg ((z r).1 k).im]
      nlinarith only [sq_nonneg (freqVec L₁ L₂ h k 2), hre_nn]
    rw [hdtZ_eq, inner_add_left, inner_add_left, inner_neg_left,
      real_inner_smul_left, real_inner_smul_left, hconv_zero, neg_zero, zero_add]
    nlinarith only [hK₂, hK₃, hdd1_le, hdd2_le]
  -- Conclude `‖z t‖ = 0`, hence `c₁ t =ᵐ c₂ t` for every `t ∈ Icc 0 T`.
  intro t ht
  have ht_en := henergy t ht
  rw [hz0, norm_zero, zero_pow two_ne_zero, sub_zero,
    intervalIntegral.integral_of_le ht.1, integral_Ioc_eq_integral_Ioo] at ht_en
  have hint_nonpos : ∫ r in Ioo 0 t, ⟪dtZ r, z r⟫ ≤ 0 :=
    integral_nonpos_of_ae (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right ht.2) hdiss)
  have hzt_norm : ‖z t‖ = 0 := by nlinarith only [ht_en, hint_nonpos, norm_nonneg (z t)]
  have hzt : z t = 0 := norm_eq_zero.mp hzt_norm
  refine ae_eq_of_boxFourierCoeff_eq hL₁ hL₂ hh (hc₁_lp t ht) (hc₂_lp t ht) fun k ↦ ?_
  have h0 : boxFourierCoeff L₁ L₂ h (d t) k = 0 := by
    rw [← hz_coeff t ht k, hzt]; rfl
  rw [boxFourierCoeff_sub ((hc₁_lp t ht).integrable one_le_two)
    ((hc₂_lp t ht).integrable one_le_two) k] at h0
  exact sub_eq_zero.mp h0

end ConcentrationUniqueness

section GlobalStitching

/-- Compact existential packaging of a local zero-viscosity limit solution on `[0, T]` with its
explicit `perFourierEval` modal representation. -/
private lemma exists_zeroViscosityLimit_pack
    {ν₁ ν₂ ν₃ γ L₁ L₂ h K₂ K₃ T : ℝ}
    {uh₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)}
    {u3₀ : EuclideanSpace ℝ (Fin 3) → ℝ}
    {uh dtUh : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)}
    {u3 ps : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    (hinit : IsAdmissiblePeriodicVelocityInit L₁ L₂ h uh₀ u3₀)
    (hV : IsPeriodicPEVelocityStrongSolution ν₁ ν₂ ν₃ γ L₁ L₂ h uh₀ uh dtUh u3 ps)
    (hK₂ : 0 < K₂) (hK₃ : 0 < K₃) (hT : 0 < T)
    {c₀ s : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hc₀ : MemPeriodicDomainHk L₁ L₂ h 2 c₀) (hc₀_per : IsBoxPeriodic L₁ L₂ h c₀)
    (hc₀_odd : IsOddInZ c₀) (hs : MemPeriodicDomainHk L₁ L₂ h 2 s)
    (hs_per : IsBoxPeriodic L₁ L₂ h s) (hs_odd : IsOddInZ s) :
    ∃ p : (ℝ → EuclideanSpace ℝ (Fin 3) → ℝ) ×
        (ℝ → EuclideanSpace ℝ (Fin 3) → ℝ) × (ℝ → PerOddH),
      p.1 0 = c₀ ∧
      (∀ t : ℝ, t ≠ 0 → p.1 t = perFourierEval L₁ L₂ h 2 (perOddToPerH (p.2.2 t))) ∧
      (∀ t ∈ Icc 0 T, IsBoxPeriodic L₁ L₂ h (p.1 t) ∧ IsOddInZ (p.1 t)) ∧
      (∀ t ∈ Icc 0 T, MemPeriodicDomainHk L₁ L₂ h 2 (p.1 t)) ∧
      (∃ Mc : ℝ, 0 ≤ Mc ∧ ∀ t ∈ Icc 0 T,
        domainHkNormSq (periodicBox L₁ L₂ h) 2 (p.1 t) ≤ Mc) ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 T),
        MemDomainHk (periodicBox L₁ L₂ h) 2
          (weakPartialDeriv (periodicBox L₁ L₂ h) 1 (p.1 t)) ∧
        MemDomainHk (extPeriodicBox L₁ L₂ h) 2
          (weakPartialDeriv (extPeriodicBox L₁ L₂ h) 1 (p.1 t)) ∧
        MemDomainHk (periodicBox L₁ L₂ h) 2
          (weakPartialDeriv (periodicBox L₁ L₂ h) 2 (p.1 t)) ∧
        MemDomainHk (extPeriodicBox L₁ L₂ h) 2
          (weakPartialDeriv (extPeriodicBox L₁ L₂ h) 2 (p.1 t))) ∧
      IntegrableOn (fun t : ℝ ↦ diffusiveGradHkNormSq (periodicBox L₁ L₂ h) 2 (p.1 t))
        (Icc 0 T) volume ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 T), MemPeriodicDomainHk L₁ L₂ h 1 (p.2.1 t)) ∧
      IntegrableOn (fun t : ℝ ↦ domainHkNormSq (periodicBox L₁ L₂ h) 1 (p.2.1 t))
        (Icc 0 T) volume ∧
      HasScalarWeakTimeDerivOn (periodicBox L₁ L₂ h) T p.1 p.2.1 ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 T),
        (fun x ↦ p.2.1 t x + weakConvect3D (periodicBox L₁ L₂ h) (uh t) (u3 t) (p.1 t) x -
          (1 / h) * u3 t x -
          (K₂ * weakPartialDeriv (periodicBox L₁ L₂ h) 1
              (weakPartialDeriv (periodicBox L₁ L₂ h) 1 (p.1 t)) x +
            K₃ * weakPartialDeriv (periodicBox L₁ L₂ h) 2
              (weakPartialDeriv (periodicBox L₁ L₂ h) 2 (p.1 t)) x) - s x)
          =ᵐ[volume.restrict (periodicBox L₁ L₂ h)] 0) := by
  obtain ⟨cLoc, dtCLoc, w₀, _, h0, hfe, hper, hmem, hMc, hgrad, hgrad_int,
    hdt_mem, hdt_int, hwt, hpde, -⟩ :=
    exists_zeroViscosityLimit_local hinit hV hK₂ hK₃ hT
      hc₀ hc₀_per hc₀_odd hs hs_per hs_odd
  exact ⟨(cLoc, dtCLoc, w₀), h0, hfe, hper, hmem, hMc, hgrad, hgrad_int, hdt_mem, hdt_int,
    hwt, hpde⟩

/-- **Global stitched periodic concentration solution**: stitching the zero-viscosity local
solutions on $[0, n + 1]$ ($n \in \mathbb{N}$) via `localConcentration_unique_ae` produces a single
global pair `(cGlob, dtCGlob)` satisfying all local strong solution clauses on every finite horizon
$[0, T]$ ($T > 0$). -/
theorem exists_globalConcentration_local_family
    {ν₁ ν₂ ν₃ γ L₁ L₂ h K₂ K₃ : ℝ}
    {uh₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)}
    {u3₀ : EuclideanSpace ℝ (Fin 3) → ℝ}
    {uh dtUh : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)}
    {u3 ps : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    (hinit : IsAdmissiblePeriodicVelocityInit L₁ L₂ h uh₀ u3₀)
    (hV : IsPeriodicPEVelocityStrongSolution ν₁ ν₂ ν₃ γ L₁ L₂ h uh₀ uh dtUh u3 ps)
    (hK₂ : 0 < K₂) (hK₃ : 0 < K₃)
    {c₀ s : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hc₀ : MemPeriodicDomainHk L₁ L₂ h 2 c₀) (hc₀_per : IsBoxPeriodic L₁ L₂ h c₀)
    (hc₀_odd : IsOddInZ c₀) (hs : MemPeriodicDomainHk L₁ L₂ h 2 s)
    (hs_per : IsBoxPeriodic L₁ L₂ h s) (hs_odd : IsOddInZ s) :
    ∃ cGlob dtCGlob : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ,
      ∀ T : ℝ, 0 < T →
        cGlob 0 = c₀ ∧
        (∀ t ∈ Icc 0 T, IsBoxPeriodic L₁ L₂ h (cGlob t) ∧ IsOddInZ (cGlob t)) ∧
        (∀ t ∈ Icc 0 T, MemPeriodicDomainHk L₁ L₂ h 2 (cGlob t)) ∧
        (∃ Mc : ℝ, 0 ≤ Mc ∧ ∀ t ∈ Icc 0 T,
          domainHkNormSq (periodicBox L₁ L₂ h) 2 (cGlob t) ≤ Mc) ∧
        (∀ᵐ t ∂volume.restrict (Icc 0 T),
          MemDomainHk (periodicBox L₁ L₂ h) 2
            (weakPartialDeriv (periodicBox L₁ L₂ h) 1 (cGlob t)) ∧
          MemDomainHk (extPeriodicBox L₁ L₂ h) 2
            (weakPartialDeriv (extPeriodicBox L₁ L₂ h) 1 (cGlob t)) ∧
          MemDomainHk (periodicBox L₁ L₂ h) 2
            (weakPartialDeriv (periodicBox L₁ L₂ h) 2 (cGlob t)) ∧
          MemDomainHk (extPeriodicBox L₁ L₂ h) 2
            (weakPartialDeriv (extPeriodicBox L₁ L₂ h) 2 (cGlob t))) ∧
        IntegrableOn (fun t : ℝ ↦ diffusiveGradHkNormSq (periodicBox L₁ L₂ h) 2 (cGlob t))
          (Icc 0 T) volume ∧
        (∀ᵐ t ∂volume.restrict (Icc 0 T), MemPeriodicDomainHk L₁ L₂ h 1 (dtCGlob t)) ∧
        IntegrableOn (fun t : ℝ ↦ domainHkNormSq (periodicBox L₁ L₂ h) 1 (dtCGlob t))
          (Icc 0 T) volume ∧
        HasScalarWeakTimeDerivOn (periodicBox L₁ L₂ h) T cGlob dtCGlob ∧
        (∀ᵐ t ∂volume.restrict (Icc 0 T),
          (fun x ↦ dtCGlob t x +
            weakConvect3D (periodicBox L₁ L₂ h) (uh t) (u3 t) (cGlob t) x -
            (1 / h) * u3 t x -
            (K₂ * weakPartialDeriv (periodicBox L₁ L₂ h) 1
                (weakPartialDeriv (periodicBox L₁ L₂ h) 1 (cGlob t)) x +
              K₃ * weakPartialDeriv (periodicBox L₁ L₂ h) 2
                (weakPartialDeriv (periodicBox L₁ L₂ h) 2 (cGlob t)) x) - s x)
            =ᵐ[volume.restrict (periodicBox L₁ L₂ h)] 0) := by
  let hL₁ := hinit.1
  let hL₂ := hinit.2.1
  let hh := hinit.2.2.1
  let Tn : ℕ → ℝ := fun n ↦ (n : ℝ) + 1
  have hTn (n : ℕ) : 0 < Tn n := by dsimp only [Tn]; positivity
  let seq (n : ℕ) := Classical.choose
    (exists_zeroViscosityLimit_pack hinit hV hK₂ hK₃ (hTn n)
      hc₀ hc₀_per hc₀_odd hs hs_per hs_odd)
  have hseq (n : ℕ) := Classical.choose_spec
    (exists_zeroViscosityLimit_pack hinit hV hK₂ hK₃ (hTn n)
      hc₀ hc₀_per hc₀_odd hs hs_per hs_odd)
  let cSeq (n : ℕ) := (seq n).1
  let dtCSeq (n : ℕ) := (seq n).2.1
  let wSeq (n : ℕ) := (seq n).2.2
  -- Pairwise pointwise consistency of `cSeq` and a.e. consistency of `dtCSeq` for `m ≤ n`.
  have hc_cons {m n : ℕ} (hmn : m ≤ n) :
      ∀ t ∈ Icc 0 (Tn m), cSeq m t = cSeq n t := by
    have hsub : Icc 0 (Tn m) ⊆ Icc 0 (Tn n) :=
      Icc_subset_Icc_right (by dsimp only [Tn]; exact_mod_cast Nat.add_le_add_right hmn 1)
    have hsm := hseq m
    have hsn := hseq n
    have hae := localConcentration_unique_ae hinit hV hK₂ hK₃ (hTn m)
      hsm.1 hsn.1
      hsm.2.2.1 (fun t ht ↦ hsn.2.2.1 t (hsub ht))
      hsm.2.2.2.1 (fun t ht ↦ hsn.2.2.2.1 t (hsub ht))
      hsm.2.2.2.2.2.1 (ae_restrict_of_ae_restrict_of_subset hsub hsn.2.2.2.2.2.1)
      hsm.2.2.2.2.2.2.2.1 (ae_restrict_of_ae_restrict_of_subset hsub hsn.2.2.2.2.2.2.2.1)
      hsm.2.2.2.2.2.2.2.2.1 (hsn.2.2.2.2.2.2.2.2.1.mono_set hsub)
      hsm.2.2.2.2.2.2.2.2.2.1 (fun t ht φ hφ ↦ hsn.2.2.2.2.2.2.2.2.2.1 t (hsub ht) φ hφ)
      hsm.2.2.2.2.2.2.2.2.2.2 (ae_restrict_of_ae_restrict_of_subset hsub hsn.2.2.2.2.2.2.2.2.2.2)
    intro t ht
    by_cases ht0 : t = 0
    · subst ht0; exact hsm.1.trans hsn.1.symm
    · have hm_fe : cSeq m t = perFourierEval L₁ L₂ h 2 (perOddToPerH (wSeq m t)) := hsm.2.1 t ht0
      have hn_fe : cSeq n t = perFourierEval L₁ L₂ h 2 (perOddToPerH (wSeq n t)) := hsn.2.1 t ht0
      have hw_eq : perOddToPerH (wSeq m t) = perOddToPerH (wSeq n t) := by
        ext k
        have hcoeff : modeCoeff L₁ L₂ h 2 (perOddToPerH (wSeq m t)) k =
            modeCoeff L₁ L₂ h 2 (perOddToPerH (wSeq n t)) k := by
          rw [← boxFourierCoeff_fourierEval hL₁ hL₂ hh le_rfl (perOddToPerH (wSeq m t)) k,
            ← boxFourierCoeff_fourierEval hL₁ hL₂ hh le_rfl (perOddToPerH (wSeq n t)) k,
            ← hm_fe, ← hn_fe]
          exact boxFourierCoeff_congr_ae (hae t ht) k
        rw [modeCoeff_def, modeCoeff_def] at hcoeff
        have hw_ne : ((Real.sqrt (sobolevWeight L₁ L₂ h 2 k) : ℝ) : ℂ)⁻¹ ≠ 0 :=
          inv_ne_zero (Complex.ofReal_ne_zero.mpr
            (Real.sqrt_pos.mpr (sobolevWeight_pos L₁ L₂ h 2 k)).ne')
        exact mul_left_cancel₀ hw_ne hcoeff
      rw [hm_fe, hn_fe, hw_eq]
  have hdt_cons {m n : ℕ} (hmn : m ≤ n) :
      ∀ᵐ t ∂volume.restrict (Icc 0 (Tn m)),
        dtCSeq m t =ᵐ[volume.restrict (periodicBox L₁ L₂ h)] dtCSeq n t := by
    have hsub : Icc 0 (Tn m) ⊆ Icc 0 (Tn n) :=
      Icc_subset_Icc_right (by dsimp only [Tn]; exact_mod_cast Nat.add_le_add_right hmn 1)
    have hsm := hseq m
    have hsn := hseq n
    filter_upwards [ae_restrict_mem measurableSet_Icc, hsm.2.2.2.2.2.2.2.2.2.2,
      ae_restrict_of_ae_restrict_of_subset hsub hsn.2.2.2.2.2.2.2.2.2.2] with t ht hpm hpn
    have hct : cSeq m t = cSeq n t := hc_cons hmn t ht
    filter_upwards [hpm, hpn] with x hxm hxn
    simp only [Pi.zero_apply] at hxm hxn
    change dtCSeq m t x + weakConvect3D (periodicBox L₁ L₂ h) (uh t) (u3 t) (cSeq m t) x -
      (1 / h) * u3 t x -
      (K₂ * weakPartialDeriv (periodicBox L₁ L₂ h) 1
          (weakPartialDeriv (periodicBox L₁ L₂ h) 1 (cSeq m t)) x +
        K₃ * weakPartialDeriv (periodicBox L₁ L₂ h) 2
          (weakPartialDeriv (periodicBox L₁ L₂ h) 2 (cSeq m t)) x) - s x = 0 at hxm
    change dtCSeq n t x + weakConvect3D (periodicBox L₁ L₂ h) (uh t) (u3 t) (cSeq n t) x -
      (1 / h) * u3 t x -
      (K₂ * weakPartialDeriv (periodicBox L₁ L₂ h) 1
          (weakPartialDeriv (periodicBox L₁ L₂ h) 1 (cSeq n t)) x +
        K₃ * weakPartialDeriv (periodicBox L₁ L₂ h) 2
          (weakPartialDeriv (periodicBox L₁ L₂ h) 2 (cSeq n t)) x) - s x = 0 at hxn
    rw [hct] at hxm
    linarith only [hxm, hxn]
  -- Stitch globally via `idx t = ⌊max t 0⌋₊`.
  let idx : ℝ → ℕ := fun t ↦ ⌊max t 0⌋₊
  let cGlob : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ := fun t ↦ cSeq (idx t) t
  let dtCGlob : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ := fun t ↦ dtCSeq (idx t) t
  refine ⟨cGlob, dtCGlob, fun T hT ↦ ?_⟩
  let N : ℕ := ⌈T⌉₊
  have hT_le_N : T ≤ (N : ℝ) := Nat.le_ceil T
  have hsubN : Icc 0 T ⊆ Icc 0 (Tn N) :=
    Icc_subset_Icc_right (by dsimp only [Tn]; linarith only [hT_le_N])
  have hidx_le (t : ℝ) (ht : t ∈ Icc 0 T) : idx t ≤ N := by
    dsimp only [idx]
    rw [max_eq_left ht.1]
    exact Nat.floor_le_of_le (ht.2.trans hT_le_N)
  have ht_mem_idx (t : ℝ) (ht : t ∈ Icc 0 T) : t ∈ Icc 0 (Tn (idx t)) := by
    refine ⟨ht.1, ?_⟩
    dsimp only [idx, Tn]
    rw [max_eq_left ht.1]
    exact (Nat.lt_floor_add_one t).le
  have hc_eq_N (t : ℝ) (ht : t ∈ Icc 0 T) : cGlob t = cSeq N t :=
    hc_cons (hidx_le t ht) t (ht_mem_idx t ht)
  have hc0_eq : cGlob 0 = c₀ := by
    have h0 : idx 0 = 0 := by simp [idx]
    dsimp only [cGlob]
    rw [h0]
    exact (hseq 0).1
  -- Finite union of null sets transfers `dtCGlob t =ᵐ[box] dtCSeq N t` and `H¹` membership.
  let bad (k : Fin (N + 1)) : Set ℝ :=
    {t ∈ Icc 0 (Tn k.1) |
      ¬ (dtCSeq k.1 t =ᵐ[volume.restrict (periodicBox L₁ L₂ h)] dtCSeq N t ∧
        MemPeriodicDomainHk L₁ L₂ h 1 (dtCSeq k.1 t))}
  have hbad_null (k : Fin (N + 1)) : volume (bad k) = 0 := by
    have hk_le : k.1 ≤ N := Nat.lt_succ_iff.mp k.2
    have hae_k : ∀ᵐ t ∂volume.restrict (Icc 0 (Tn k.1)),
        dtCSeq k.1 t =ᵐ[volume.restrict (periodicBox L₁ L₂ h)] dtCSeq N t ∧
        MemPeriodicDomainHk L₁ L₂ h 1 (dtCSeq k.1 t) :=
      (hdt_cons hk_le).and (hseq k.1).2.2.2.2.2.2.2.1
    rw [ae_restrict_iff' measurableSet_Icc, ae_iff] at hae_k
    have hset : bad k = {t | ¬ (t ∈ Icc 0 (Tn k.1) →
        dtCSeq k.1 t =ᵐ[volume.restrict (periodicBox L₁ L₂ h)] dtCSeq N t ∧
        MemPeriodicDomainHk L₁ L₂ h 1 (dtCSeq k.1 t))} := by
      ext t
      simp only [bad, mem_ofPred_eq, not_imp]
    rw [hset]
    exact hae_k
  have hunion_null : volume (⋃ k : Fin (N + 1), bad k) = 0 := measure_iUnion_null hbad_null
  have hdt_ae_N : ∀ᵐ t ∂volume.restrict (Icc 0 T),
      dtCGlob t =ᵐ[volume.restrict (periodicBox L₁ L₂ h)] dtCSeq N t ∧
      MemPeriodicDomainHk L₁ L₂ h 1 (dtCGlob t) := by
    have hnot_union : ∀ᵐ t ∂volume.restrict (Icc 0 T), t ∉ ⋃ k : Fin (N + 1), bad k := by
      rw [ae_restrict_iff' measurableSet_Icc]
      filter_upwards [compl_mem_ae_iff.mpr hunion_null] with t ht _
      exact ht
    filter_upwards [ae_restrict_mem measurableSet_Icc, hnot_union] with t ht hnot
    let k : Fin (N + 1) := ⟨idx t, Nat.lt_succ_of_le (hidx_le t ht)⟩
    have hnot_k : t ∉ bad k := fun hmem ↦ hnot (mem_iUnion.mpr ⟨k, hmem⟩)
    have ht_k : t ∈ Icc 0 (Tn k.1) := ht_mem_idx t ht
    by_contra hneg
    exact hnot_k ⟨ht_k, hneg⟩
  have hsN := hseq N
  refine ⟨hc0_eq,
    fun t ht ↦ by rw [hc_eq_N t ht]; exact hsN.2.2.1 t (hsubN ht),
    fun t ht ↦ by rw [hc_eq_N t ht]; exact hsN.2.2.2.1 t (hsubN ht),
    ?_, ?_, ?_, hdt_ae_N.mono fun _ h ↦ h.2, ?_, ?_, ?_⟩
  · obtain ⟨Mc, hMc_nn, hMc⟩ := hsN.2.2.2.2.1
    exact ⟨Mc, hMc_nn, fun t ht ↦ by rw [hc_eq_N t ht]; exact hMc t (hsubN ht)⟩
  · filter_upwards [ae_restrict_mem measurableSet_Icc,
      ae_restrict_of_ae_restrict_of_subset hsubN hsN.2.2.2.2.2.1] with t ht hgrad
    rw [hc_eq_N t ht]
    exact hgrad
  · exact (hsN.2.2.2.2.2.2.1.mono_set hsubN).congr_fun
      (fun t ht ↦ by rw [hc_eq_N t ht]) measurableSet_Icc
  · exact (hsN.2.2.2.2.2.2.2.2.1.mono_set hsubN).congr
      (hdt_ae_N.mono fun t ht ↦ (domainHkNormSq_congr_ae ht.1).symm)
  · intro t ht φ hφ
    have hsub_t : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
    have hwtN := hsN.2.2.2.2.2.2.2.2.2.1 t (hsubN ht) φ hφ
    have hpair_ae : (fun s : ℝ ↦ ∫ x in periodicBox L₁ L₂ h, dtCSeq N s x * φ x)
        =ᵐ[volume.restrict (Icc 0 t)]
        fun s : ℝ ↦ ∫ x in periodicBox L₁ L₂ h, dtCGlob s x * φ x :=
      (ae_restrict_of_ae_restrict_of_subset hsub_t hdt_ae_N).mono fun s hs ↦
        integral_congr_ae (hs.1.symm.mono fun x hx ↦ by dsimp only; rw [hx])
    refine ⟨hwtN.1.congr hpair_ae, ?_⟩
    rw [hc_eq_N t ht, hc0_eq, ← hsN.1, hwtN.2]
    exact integral_congr_ae hpair_ae
  · filter_upwards [ae_restrict_mem measurableSet_Icc, hdt_ae_N,
      ae_restrict_of_ae_restrict_of_subset hsubN hsN.2.2.2.2.2.2.2.2.2.2] with t ht hdt hpde
    rw [hc_eq_N t ht]
    filter_upwards [hdt.1, hpde] with x hdx hx
    simp only [Pi.zero_apply] at hx ⊢
    rw [hdx]
    exact hx

end GlobalStitching

end TauCeti.PDE
