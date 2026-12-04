module

public import PaperLib.Analysis.Matrix.PrimaryMatrixFunction.Basic
public import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Mul
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Fréchet Differentiability and Complex Daleckiĭ–Kreĭn Formula for Primary Matrix Functions

For bounded linear operators `T : E →L[ℂ] E` on a complex Banach space `E` and for square complex
matrices `A : Matrix n n ℂ`, this module develops the Fréchet derivative of the Riesz–Dunford
holomorphic functional calculus and of `Matrix.primaryFun`:

1. `ContinuousLinearMap.holoCalcDeriv`: the bounded linear operator on `E →L[ℂ] E` defined via
   `(2πi)⁻¹ ∮_C φ(s) R(s, T) H R(s, T) ds`, together with cycle independence
   (`holoCalcDeriv_eq_integral`), `HasFDerivAt` (`hasFDerivAt_holoCalc`) proved from the second
   resolvent identity and its quadratic remainder `R(s, T+H) H R(s, T) H R(s, T)`, domain and
   congruence invariance, and similarity equivariance (`holoCalcDeriv_conj`).
2. `Matrix.primaryFunDerivLM` and `Matrix.primaryFunDeriv`: the norm-independent linear map on
   `Matrix n n ℂ` and its evaluation `primaryFunDeriv U f A H`, with conjugation equivariance
   (`primaryFunDeriv_conj`).
3. Fréchet differentiability of `Matrix.primaryFun U f` under **both** the `ℓ²` operator norm
   (`Matrix.hasFDerivAt_primaryFun`, scoped under `Matrix.Norms.L2Operator`) and the Frobenius norm
   (`Matrix.hasFDerivAt_primaryFun_frobenius`, scoped under `Matrix.Norms.Frobenius`).
4. The **complex Daleckiĭ–Kreĭn theorem** at diagonal matrices (`Matrix.primaryFunDeriv_diagonal`)
   and diagonalizable matrices (`Matrix.primaryFunDeriv_eq_conj_hadamard_of_conj_diagonal`), using
   Cauchy's integral formula and its first-derivative form to evaluate the divided-difference
   Hadamard multiplier `Matrix.of fun i j ↦ dslope f (d i) (d j)`.

## Main declarations

* `PaperLib.ContinuousLinearMap.holoCalcDeriv`,
  `PaperLib.ContinuousLinearMap.holoCalcDeriv_eq_cycleIntegral`,
  `PaperLib.ContinuousLinearMap.holoCalcDeriv_eq_integral`,
  `PaperLib.ContinuousLinearMap.hasFDerivAt_holoCalc`,
  `PaperLib.ContinuousLinearMap.holoCalcDeriv_domain_indep`,
  `PaperLib.ContinuousLinearMap.holoCalcDeriv_congr`,
  `PaperLib.ContinuousLinearMap.holoCalcDeriv_conj`.
* `PaperLib.Matrix.primaryFunDerivLM`, `PaperLib.Matrix.primaryFunDeriv`,
  `PaperLib.Matrix.primaryFunDerivLM_apply`,
  `PaperLib.Matrix.toEuclideanCLM_primaryFunDeriv`, `PaperLib.Matrix.primaryFunDeriv_domain_indep`,
  `PaperLib.Matrix.primaryFunDeriv_congr`, `PaperLib.Matrix.primaryFunDeriv_conj`,
  `PaperLib.Matrix.primaryFunDeriv_conj'`.
* `PaperLib.Matrix.hasFDerivAt_primaryFun`, `PaperLib.Matrix.hasFDerivAt_primaryFun_frobenius`.
* `PaperLib.Matrix.resolvent_diagonal`, `PaperLib.Matrix.primaryFunDeriv_diagonal`,
  `PaperLib.Matrix.primaryFunDeriv_eq_conj_hadamard_of_conj_diagonal`.
-/

public section

noncomputable section

open Complex ContinuousLinearMap Filter Matrix Metric Set Topology TauCeti.Contour
open scoped InnerProductSpace Interval Matrix Real

namespace PaperLib.ContinuousLinearMap

/-! ## Fréchet derivative of the Riesz–Dunford holomorphic functional calculus -/

section HoloCalcDeriv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- The Fréchet derivative of `ContinuousLinearMap.holoCalc U φ` at `T : E →L[ℂ] E`, defined as
the continuous linear operator `H ↦ (2πi)⁻¹ ∮_C φ(s) R(s, T) H R(s, T) ds` when `U` is open
and `spectrum ℂ T ⊆ U` (and `0` otherwise). -/
def holoCalcDeriv (U : Set ℂ) (φ : ℂ → ℂ) (T : E →L[ℂ] E) :
    (E →L[ℂ] E) →L[ℂ] (E →L[ℂ] E) :=
  @dite _ (IsOpen U ∧ spectrum ℂ T ⊆ U) (Classical.propDecidable _)
    (fun h ↦ (2 * (Real.pi : ℂ) * Complex.I)⁻¹ • Cycle.integral
      (fun s ↦ φ s • mulLeftRight ℂ (E →L[ℂ] E) (_root_.resolvent T s) (_root_.resolvent T s))
      (exists_isSpectralCycle_spectrum h.1 h.2).choose)
    (fun _ ↦ 0)

private theorem analyticAt_resolvent_clm {T : E →L[ℂ] E} {s : ℂ}
    (hs : s ∈ _root_.resolventSet ℂ T) :
    AnalyticAt ℂ (fun w ↦ _root_.resolvent T w) s := by
  have han : AnalyticAt ℂ (T.toLinearMap.toPMap ⊤).resolvent s :=
    (T.toLinearMap.toPMap ⊤).analyticOnNhd_resolvent s
      ((T.mem_resolventSet_toPMap_top_iff s).mpr hs)
  exact han.congr (Filter.eventually_of_mem ((_root_.spectrum.isOpen_resolventSet T).mem_nhds hs)
    fun w hw ↦ T.resolvent_toPMap_top hw)

private theorem differentiableOn_resolvent_mulLeftRight {U : Set ℂ} {φ : ℂ → ℂ} {T : E →L[ℂ] E}
    (hφ : DifferentiableOn ℂ φ U) :
    DifferentiableOn ℂ
      (fun s ↦ φ s • mulLeftRight ℂ (E →L[ℂ] E) (_root_.resolvent T s) (_root_.resolvent T s))
      (U \ spectrum ℂ T) := by
  intro s hs
  have hsR : s ∈ _root_.resolventSet ℂ T := _root_.spectrum.notMem_iff.mp hs.2
  have hres : DifferentiableAt ℂ (fun w ↦ _root_.resolvent T w) s :=
    (analyticAt_resolvent_clm hsR).differentiableAt
  have hmul₁ : DifferentiableAt ℂ
      (fun w ↦ mulLeftRight ℂ (E →L[ℂ] E) (_root_.resolvent T w)) s :=
    (mulLeftRight ℂ (E →L[ℂ] E)).differentiableAt.comp s hres
  have hmul : DifferentiableAt ℂ
      (fun w ↦ mulLeftRight ℂ (E →L[ℂ] E) (_root_.resolvent T w) (_root_.resolvent T w)) s :=
    DifferentiableAt.clm_apply
      (c := fun w ↦ mulLeftRight ℂ (E →L[ℂ] E) (_root_.resolvent T w))
      (u := fun w ↦ _root_.resolvent T w) hmul₁ hres
  exact ((hφ s hs.1).mono Set.sdiff_subset).smul hmul.differentiableWithinAt

private theorem continuousOn_resolvent_clm_trace {T : E →L[ℂ] E} {C : Cycle}
    (hC : C.IsIn (T.toLinearMap.toPMap ⊤).resolventSet) :
    ContinuousOn (fun s ↦ _root_.resolvent T s) C.trace := by
  intro s hs
  have hsR := (T.mem_resolventSet_toPMap_top_iff s).mp (Cycle.isIn_iff.mp hC hs)
  exact (analyticAt_resolvent_clm hsR).continuousAt.continuousWithinAt

/-- Cycle independence of `holoCalcDeriv` as a continuous linear operator on `E →L[ℂ] E`. -/
theorem holoCalcDeriv_eq_cycleIntegral {U : Set ℂ} {φ : ℂ → ℂ} {T : E →L[ℂ] E} {C : Cycle}
    (hU : IsOpen U) (hφ : DifferentiableOn ℂ φ U)
    (hC : (T.toLinearMap.toPMap ⊤).IsSpectralCycle (spectrum ℂ T) C)
    (hCU : C.IsIn U) (hnull : C.IsNullHomologous U) :
    holoCalcDeriv U φ T = (2 * (Real.pi : ℂ) * Complex.I)⁻¹ • Cycle.integral
      (fun s ↦ φ s • mulLeftRight ℂ (E →L[ℂ] E) (_root_.resolvent T s) (_root_.resolvent T s))
      C := by
  have hTU : spectrum ℂ T ⊆ U := fun s hs ↦ by
    by_contra hsU
    exact one_ne_zero
      (hC.windingNumber_eq_one s hs ▸ Cycle.isNullHomologous_iff.mp hnull s hsU)
  rw [holoCalcDeriv, dite_eq_left ⟨hU, hTU⟩]
  set C₀ := (exists_isSpectralCycle_spectrum hU hTU).choose
  obtain ⟨hC₀, hC₀U, hnull₀⟩ := (exists_isSpectralCycle_spectrum hU hTU).choose_spec
  congr 1
  refine Cycle.integral_eq_of_windingNumber_eq hU (_root_.spectrum.isClosed T)
    (differentiableOn_resolvent_mulLeftRight hφ) ?_ ?_ hnull₀ hnull ?_
  · exact Cycle.isIn_iff.mpr fun s hs ↦
      ⟨Cycle.isIn_iff.mp hC₀U hs, fun hsT ↦ _root_.spectrum.mem_iff.mp hsT
        ((T.mem_resolventSet_toPMap_top_iff s).mp (Cycle.isIn_iff.mp hC₀.isIn_resolventSet hs))⟩
  · exact Cycle.isIn_iff.mpr fun s hs ↦
      ⟨Cycle.isIn_iff.mp hCU hs, fun hsT ↦ _root_.spectrum.mem_iff.mp hsT
        ((T.mem_resolventSet_toPMap_top_iff s).mp (Cycle.isIn_iff.mp hC.isIn_resolventSet hs))⟩
  · exact fun s hs ↦ (hC₀.windingNumber_eq_one s hs).trans (hC.windingNumber_eq_one s hs).symm

/-- **Contour integral representation of `holoCalcDeriv`:** for any spectral cycle `C` isolating
`spectrum ℂ T` inside `U` that is null-homologous in `U`,
`holoCalcDeriv U φ T H = (2πi)⁻¹ ∮_C φ(s) R(s, T) H R(s, T) ds`. -/
theorem holoCalcDeriv_eq_integral {U : Set ℂ} {φ : ℂ → ℂ} {T : E →L[ℂ] E} {C : Cycle}
    (hU : IsOpen U) (hφ : DifferentiableOn ℂ φ U)
    (hC : (T.toLinearMap.toPMap ⊤).IsSpectralCycle (spectrum ℂ T) C)
    (hCU : C.IsIn U) (hnull : C.IsNullHomologous U) (H : E →L[ℂ] E) :
    holoCalcDeriv U φ T H = (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
      Cycle.integral (fun s ↦ φ s • (_root_.resolvent T s * H * _root_.resolvent T s)) C := by
  have hcont : ContinuousOn
      (fun s ↦ φ s • mulLeftRight ℂ (E →L[ℂ] E) (_root_.resolvent T s) (_root_.resolvent T s))
      C.trace :=
    (differentiableOn_resolvent_mulLeftRight hφ).continuousOn.mono fun s hs ↦
      ⟨Cycle.isIn_iff.mp hCU hs, fun hsT ↦ _root_.spectrum.mem_iff.mp hsT
        ((T.mem_resolventSet_toPMap_top_iff s).mp (Cycle.isIn_iff.mp hC.isIn_resolventSet hs))⟩
  rw [holoCalcDeriv_eq_cycleIntegral hU hφ hC hCU hnull, smul_apply]
  congr 1
  have hcomm := Cycle.integral_comp_comm
    (f := fun s ↦ φ s • mulLeftRight ℂ (E →L[ℂ] E) (_root_.resolvent T s) (_root_.resolvent T s))
    (fun _ hγ ↦ Cycle.intervalIntegrable_of_mem_support hcont hγ) (apply ℂ (E →L[ℂ] E) H)
  change (apply ℂ (E →L[ℂ] E) H) (Cycle.integral (fun s ↦ φ s •
    mulLeftRight ℂ (E →L[ℂ] E) (_root_.resolvent T s) (_root_.resolvent T s)) C) = _
  rw [← hcomm]
  refine Cycle.integral_congr fun s _ ↦ ?_
  simp only [apply_apply, smul_apply, mulLeftRight_apply]

private theorem isOpen_windingNumber_one_fiber (C : Cycle) :
    IsOpen (Subtype.val '' {z : {z : ℂ // z ∉ C.trace} | Cycle.windingNumber z C = 1}) :=
  (Cycle.isCompact_trace C).isClosed.isOpen_compl.isOpenMap_subtype_val _
    ((Cycle.isLocallyConstant_windingNumber C).isOpen_fiber 1)

private theorem isSpectralCycle_of_subset_W {S : E →L[ℂ] E} {U : Set ℂ} {C : Cycle}
    (hSW : spectrum ℂ S ⊆
      U ∩ Subtype.val '' {z : {z : ℂ // z ∉ C.trace} | Cycle.windingNumber z C = 1}) :
    (S.toLinearMap.toPMap ⊤).IsSpectralCycle (spectrum ℂ S) C where
  isIn_resolventSet := Cycle.isIn_iff.mpr fun z hz ↦ by
    rw [S.mem_resolventSet_toPMap_top_iff, _root_.spectrum.mem_resolventSet_iff,
      ← _root_.spectrum.notMem_iff]
    intro hzS
    obtain ⟨_, w, _, hw_eq⟩ := hSW hzS
    exact w.property (hw_eq.symm ▸ hz)
  subset_spectrum := by rw [S.spectrum_toPMap_top]
  isCompact := _root_.spectrum.isCompact S
  isClosed_sdiff := by rw [S.spectrum_toPMap_top, sdiff_self]; exact isClosed_empty
  windingNumber_eq_one z hz := by
    obtain ⟨_, w, hw, hw_eq⟩ := hSW hz
    exact hw_eq ▸ hw
  windingNumber_eq_zero s hs := by rw [S.spectrum_toPMap_top, sdiff_self] at hs; exact hs.elim

omit [CompleteSpace E] in
private theorem norm_inv_two_pi_I_smul (A : E →L[ℂ] E) :
    ‖(2 * (Real.pi : ℂ) * Complex.I)⁻¹ • A‖ = (2 * Real.pi)⁻¹ * ‖A‖ := by
  rw [norm_smul, norm_inv, Complex.norm_mul, Complex.norm_mul, Complex.norm_ofNat,
    Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]

/-- **Fréchet differentiability of the Riesz–Dunford holomorphic functional calculus:**
if `φ` is holomorphic on an open neighborhood `U` of `spectrum ℂ T`, then
`HasFDerivAt (holoCalc U φ) (holoCalcDeriv U φ T) T`. -/
theorem hasFDerivAt_holoCalc {U : Set ℂ} {φ : ℂ → ℂ} {T : E →L[ℂ] E}
    (hU : IsOpen U) (hTU : spectrum ℂ T ⊆ U) (hφ : DifferentiableOn ℂ φ U) :
    HasFDerivAt (holoCalc U φ) (holoCalcDeriv U φ T) T := by
  obtain ⟨C, hC, hCU, hnull⟩ := exists_isSpectralCycle_spectrum hU hTU
  let W : Set ℂ := U ∩ Subtype.val '' {z : {z : ℂ // z ∉ C.trace} | Cycle.windingNumber z C = 1}
  have hW_open : IsOpen W := hU.inter (isOpen_windingNumber_one_fiber C)
  have hTW : spectrum ℂ T ⊆ W := fun z hz ↦
    ⟨hTU hz, ⟨⟨z, fun htr ↦ _root_.spectrum.mem_iff.mp hz ((T.mem_resolventSet_toPMap_top_iff z).mp
      (Cycle.isIn_iff.mp hC.isIn_resolventSet htr))⟩, hC.windingNumber_eq_one z hz, rfl⟩⟩
  have hev_spec : ∀ᶠ H : E →L[ℂ] E in 𝓝 0, spectrum ℂ (T + H) ⊆ W := by
    have hcont : ContinuousAt (fun H : E →L[ℂ] E ↦ T + H) 0 :=
      (continuous_const.add continuous_id).continuousAt
    have hspec_T := (_root_.upperHemicontinuous_spectrum ℂ (E →L[ℂ] E) T W
      (hW_open.mem_nhdsSet.mpr hTW))
    exact (hcont.tendsto.eventually (by simpa using hspec_T)).mono fun _ hS ↦
      subset_of_mem_nhdsSet hS
  obtain ⟨MR, hMR⟩ := (Cycle.isCompact_trace C).exists_bound_of_continuousOn
    (continuousOn_resolvent_clm_trace hC.isIn_resolventSet)
  obtain ⟨Mφ, hMφ⟩ := (Cycle.isCompact_trace C).exists_bound_of_continuousOn
    (hφ.continuousOn.mono (Cycle.isIn_iff.mp hCU))
  set MR' : ℝ := max MR 1
  set Mφ' : ℝ := max Mφ 0
  have hMR'_pos : 0 < MR' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hMφ'_nonneg : 0 ≤ Mφ' := le_max_right _ _
  set L : ℝ := (2 * Real.pi)⁻¹ * (∑ γ ∈ FreeAbelianGroup.support C,
    |(FreeAbelianGroup.coeff γ C : ℝ)| * ∫ t in Ι γ.a γ.b, ‖deriv γ t‖)
  have hev_ball : ∀ᶠ H : E →L[ℂ] E in 𝓝 0, ‖H‖ < (2 * MR')⁻¹ :=
    (continuous_norm.continuousAt.tendsto.eventually_lt_const
      (by simpa using inv_pos.mpr (by positivity : 0 < 2 * MR')))
  set K : ℝ := 2 * L * Mφ' * MR' ^ 3
  have hK_nonneg : 0 ≤ K := by positivity
  have hquad : ∀ᶠ H : E →L[ℂ] E in 𝓝 0,
      ‖holoCalc U φ (T + H) - holoCalc U φ T - holoCalcDeriv U φ T H‖ ≤ K * ‖H‖ ^ 2 := by
    filter_upwards [hev_spec, hev_ball] with H hSW hHball
    have hCS : ((T + H).toLinearMap.toPMap ⊤).IsSpectralCycle (spectrum ℂ (T + H)) C :=
      isSpectralCycle_of_subset_W hSW
    have hφC : ContinuousOn φ C.trace := hφ.continuousOn.mono (Cycle.isIn_iff.mp hCU)
    have hres_T : ContinuousOn (fun s ↦ _root_.resolvent T s) C.trace :=
      continuousOn_resolvent_clm_trace hC.isIn_resolventSet
    have hres_TH : ContinuousOn (fun s ↦ _root_.resolvent (T + H) s) C.trace :=
      continuousOn_resolvent_clm_trace hCS.isIn_resolventSet
    have hI1 : holoCalc U φ (T + H) = (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
        Cycle.integral (fun s ↦ φ s • _root_.resolvent (T + H) s) C := by
      rw [holoCalc_eq_rieszIntegral hU hφ hCS hCU hnull, LinearPMap.rieszIntegral_def]
      congr 1
      refine Cycle.integral_congr fun s hs ↦ ?_
      rw [(T + H).resolvent_toPMap_top (((T + H).mem_resolventSet_toPMap_top_iff s).mp
        (Cycle.isIn_iff.mp hCS.isIn_resolventSet hs))]
    have hI0 : holoCalc U φ T = (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
        Cycle.integral (fun s ↦ φ s • _root_.resolvent T s) C := by
      rw [holoCalc_eq_rieszIntegral hU hφ hC hCU hnull, LinearPMap.rieszIntegral_def]
      congr 1
      refine Cycle.integral_congr fun s hs ↦ ?_
      rw [T.resolvent_toPMap_top ((T.mem_resolventSet_toPMap_top_iff s).mp
        (Cycle.isIn_iff.mp hC.isIn_resolventSet hs))]
    have hI_deriv := holoCalcDeriv_eq_integral hU hφ hC hCU hnull H
    have hcTH : ContinuousOn (fun s ↦ φ s • _root_.resolvent (T + H) s) C.trace :=
      hφC.smul hres_TH
    have hcT : ContinuousOn (fun s ↦ φ s • _root_.resolvent T s) C.trace := hφC.smul hres_T
    have hcD : ContinuousOn (fun s ↦ φ s • (_root_.resolvent T s * H * _root_.resolvent T s))
        C.trace :=
      hφC.smul ((hres_T.mul continuousOn_const).mul hres_T)
    have hsub1 : Cycle.integral
          (fun s ↦ φ s • _root_.resolvent (T + H) s - φ s • _root_.resolvent T s) C =
        Cycle.integral (fun s ↦ φ s • _root_.resolvent (T + H) s) C -
          Cycle.integral (fun s ↦ φ s • _root_.resolvent T s) C :=
      Cycle.integral_sub hcTH hcT
    have hsub2 : Cycle.integral
          (fun s ↦ (φ s • _root_.resolvent (T + H) s - φ s • _root_.resolvent T s) -
            φ s • (_root_.resolvent T s * H * _root_.resolvent T s)) C =
        Cycle.integral
            (fun s ↦ φ s • _root_.resolvent (T + H) s - φ s • _root_.resolvent T s) C -
          Cycle.integral (fun s ↦ φ s • (_root_.resolvent T s * H * _root_.resolvent T s)) C :=
      Cycle.integral_sub (hcTH.sub hcT) hcD
    rw [hI1, hI0, hI_deriv, ← smul_sub, ← smul_sub, ← hsub1, ← hsub2, norm_inv_two_pi_I_smul]
    have hpt : ∀ s ∈ C.trace,
        ‖(φ s • _root_.resolvent (T + H) s - φ s • _root_.resolvent T s) -
          φ s • (_root_.resolvent T s * H * _root_.resolvent T s)‖ ≤
          2 * Mφ' * MR' ^ 3 * ‖H‖ ^ 2 := fun s hs ↦ by
      have hsRT : s ∈ _root_.resolventSet ℂ T :=
        (T.mem_resolventSet_toPMap_top_iff s).mp (Cycle.isIn_iff.mp hC.isIn_resolventSet hs)
      have hsRTH : s ∈ _root_.resolventSet ℂ (T + H) :=
        ((T + H).mem_resolventSet_toPMap_top_iff s).mp
          (Cycle.isIn_iff.mp hCS.isIn_resolventSet hs)
      have hdiff1 : _root_.resolvent (T + H) s - _root_.resolvent T s =
          _root_.resolvent (T + H) s * H * _root_.resolvent T s := by
        simpa [add_sub_cancel_left] using _root_.spectrum.resolvent_sub_resolvent hsRTH hsRT
      have hdiff2 : _root_.resolvent (T + H) s - _root_.resolvent T s -
          _root_.resolvent T s * H * _root_.resolvent T s =
          _root_.resolvent (T + H) s * H * _root_.resolvent T s * H * _root_.resolvent T s := by
        rw [hdiff1, ← sub_mul, ← sub_mul, hdiff1]
      have hRT_le : ‖_root_.resolvent T s‖ ≤ MR' := (hMR s hs).trans (le_max_left _ _)
      have hprod1 : ‖_root_.resolvent (T + H) s * H * _root_.resolvent T s‖ ≤
          ‖_root_.resolvent (T + H) s‖ * ‖H‖ * ‖_root_.resolvent T s‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      have hRTH_le : ‖_root_.resolvent (T + H) s‖ ≤ 2 * MR' := by
        have h1 := (norm_sub_norm_le _ _).trans (hdiff1 ▸ hprod1)
        have hht : ‖H‖ * ‖_root_.resolvent T s‖ ≤ 1 / 2 :=
          (mul_le_mul hHball.le hRT_le (norm_nonneg _) (by positivity)).trans_eq
            (by field_simp [hMR'_pos.ne'])
        have h2 : ‖_root_.resolvent (T + H) s‖ * ‖H‖ * ‖_root_.resolvent T s‖ ≤
            (1 / 2) * ‖_root_.resolvent (T + H) s‖ := by
          rw [mul_assoc, mul_comm (1 / 2)]
          exact mul_le_mul_of_nonneg_left hht (norm_nonneg _)
        linarith
      have hprod2 : ‖_root_.resolvent (T + H) s * H * _root_.resolvent T s * H *
          _root_.resolvent T s‖ ≤
          (2 * MR') * ‖H‖ * MR' * ‖H‖ * MR' := by
        have hstep1 : ‖_root_.resolvent (T + H) s * H * _root_.resolvent T s‖ ≤
            (2 * MR') * ‖H‖ * MR' :=
          hprod1.trans (mul_le_mul (mul_le_mul_of_nonneg_right hRTH_le (norm_nonneg _)) hRT_le
            (norm_nonneg _) (by positivity))
        have hstep2 : ‖_root_.resolvent (T + H) s * H * _root_.resolvent T s * H‖ ≤
            (2 * MR') * ‖H‖ * MR' * ‖H‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hstep1 (norm_nonneg _))
        exact (norm_mul_le _ _).trans (mul_le_mul hstep2 hRT_le (norm_nonneg _) (by positivity))
      rw [← smul_sub, ← smul_sub, hdiff2, norm_smul]
      exact (mul_le_mul ((hMφ s hs).trans (le_max_left _ _)) hprod2 (norm_nonneg _)
        hMφ'_nonneg).trans_eq (by ring)
    exact (mul_le_mul_of_nonneg_left (Cycle.norm_integral_le_of_norm_le_const hpt)
      (inv_nonneg.mpr Real.two_pi_pos.le)).trans_eq (by simp only [L, K]; ring)
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [hquad,
      Metric.ball_mem_nhds (0 : E →L[ℂ] E) (div_pos hc (by positivity : 0 < K + 1))]
    with H hq hball
  rw [Metric.mem_ball, dist_zero_right] at hball
  have hKdiv : K * ‖H‖ ≤ c := calc
    K * ‖H‖ ≤ K * (c / (K + 1)) := mul_le_mul_of_nonneg_left hball.le hK_nonneg
    _ = c * (K / (K + 1)) := by ring
    _ ≤ c * 1 := mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).mpr (by linarith)) hc.le
    _ = c := mul_one c
  calc ‖holoCalc U φ (T + H) - holoCalc U φ T - holoCalcDeriv U φ T H‖
      ≤ K * ‖H‖ ^ 2 := hq
    _ = (K * ‖H‖) * ‖H‖ := by ring
    _ ≤ c * ‖H‖ := mul_le_mul_of_nonneg_right hKdiv (norm_nonneg _)

/-- **Open-domain independence** of `holoCalcDeriv`. -/
theorem holoCalcDeriv_domain_indep {U₁ U₂ : Set ℂ} {φ : ℂ → ℂ} {T : E →L[ℂ] E}
    (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂) (hTU₁ : spectrum ℂ T ⊆ U₁) (hTU₂ : spectrum ℂ T ⊆ U₂)
    (hφ₁ : DifferentiableOn ℂ φ U₁) (hφ₂ : DifferentiableOn ℂ φ U₂) :
    holoCalcDeriv U₁ φ T = holoCalcDeriv U₂ φ T := by
  have hev : (fun S : E →L[ℂ] E ↦ holoCalc U₁ φ S) =ᶠ[𝓝 T]
      (fun S : E →L[ℂ] E ↦ holoCalc U₂ φ S) := by
    have hspec := _root_.upperHemicontinuous_spectrum ℂ (E →L[ℂ] E) T (U₁ ∩ U₂)
      ((hU₁.inter hU₂).mem_nhdsSet.mpr (subset_inter hTU₁ hTU₂))
    filter_upwards [hspec] with S hS
    have hSU := subset_of_mem_nhdsSet hS
    exact holoCalc_domain_indep hU₁ hU₂ (hSU.trans inter_subset_left) (hSU.trans inter_subset_right)
      hφ₁ hφ₂
  exact (hasFDerivAt_holoCalc hU₁ hTU₁ hφ₁).unique
    ((hasFDerivAt_holoCalc hU₂ hTU₂ hφ₂).congr_of_eventuallyEq hev)

/-- `holoCalcDeriv U φ T` depends only on the values of `φ` on `U`. -/
theorem holoCalcDeriv_congr {U : Set ℂ} {φ ψ : ℂ → ℂ} {T : E →L[ℂ] E}
    (hU : IsOpen U) (hTU : spectrum ℂ T ⊆ U) (h : Set.EqOn φ ψ U) :
    holoCalcDeriv U φ T = holoCalcDeriv U ψ T := by
  rw [holoCalcDeriv, dite_eq_left ⟨hU, hTU⟩, holoCalcDeriv, dite_eq_left ⟨hU, hTU⟩]
  congr 1
  refine Cycle.integral_congr fun s hs ↦ ?_
  have hsU : s ∈ U :=
    Cycle.isIn_iff.mp (exists_isSpectralCycle_spectrum hU hTU).choose_spec.2.1 hs
  rw [h hsU]

/-- **Similarity equivariance** for `holoCalcDeriv`: conjugating `T` by `S : E ≃L[ℂ] F` conjugates
the Fréchet derivative `holoCalcDeriv U φ T`. -/
theorem holoCalcDeriv_conj {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {U : Set ℂ} {φ : ℂ → ℂ} {T : E →L[ℂ] E} (S : E ≃L[ℂ] F)
    (hU : IsOpen U) (hTU : spectrum ℂ T ⊆ U) (hφ : DifferentiableOn ℂ φ U) (H : E →L[ℂ] E) :
    holoCalcDeriv U φ (S.toContinuousLinearMap ∘L T ∘L S.symm.toContinuousLinearMap)
        (S.toContinuousLinearMap ∘L H ∘L S.symm.toContinuousLinearMap) =
      S.toContinuousLinearMap ∘L holoCalcDeriv U φ T H ∘L S.symm.toContinuousLinearMap := by
  let conjCLM : (E →L[ℂ] E) →L[ℂ] (F →L[ℂ] F) := (S.arrowCongr S).toContinuousLinearMap
  have hconj_apply : ∀ X : E →L[ℂ] E,
      conjCLM X = S.toContinuousLinearMap ∘L X ∘L S.symm.toContinuousLinearMap := fun _ ↦ rfl
  have hST : spectrum ℂ (conjCLM T) ⊆ U := by
    have hspec : spectrum ℂ (conjCLM T) = spectrum ℂ T :=
      AlgEquiv.spectrum_eq S.conjContinuousAlgEquiv.toAlgEquiv T
    rwa [hspec]
  have hev : (fun X : E →L[ℂ] E ↦ holoCalc U φ (conjCLM X)) =ᶠ[𝓝 T]
      (fun X : E →L[ℂ] E ↦ conjCLM (holoCalc U φ X)) := by
    have hspec := _root_.upperHemicontinuous_spectrum ℂ (E →L[ℂ] E) T U (hU.mem_nhdsSet.mpr hTU)
    filter_upwards [hspec] with X hX
    exact holoCalc_conj S hU (subset_of_mem_nhdsSet hX) hφ
  have hdL : HasFDerivAt (fun X : E →L[ℂ] E ↦ holoCalc U φ (conjCLM X))
      ((holoCalcDeriv U φ (conjCLM T)).comp conjCLM) T :=
    (hasFDerivAt_holoCalc hU hST hφ).comp T conjCLM.hasFDerivAt
  have hdR : HasFDerivAt (fun X : E →L[ℂ] E ↦ conjCLM (holoCalc U φ X))
      (conjCLM.comp (holoCalcDeriv U φ T)) T :=
    conjCLM.hasFDerivAt.comp T (hasFDerivAt_holoCalc hU hTU hφ)
  have huniq := hdL.unique (hdR.congr_of_eventuallyEq hev)
  have hH := congrFun (congrArg DFunLike.coe huniq) H
  simpa only [ContinuousLinearMap.comp_apply, hconj_apply] using hH

end HoloCalcDeriv

end PaperLib.ContinuousLinearMap

namespace PaperLib.Matrix

/-! ## Fréchet derivative of `Matrix.primaryFun` under `L2Operator` and `Frobenius` norms -/

section PrimaryFunDeriv

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Norm-independent `ℂ`-linear Fréchet derivative map of `Matrix.primaryFun U f` at `A`. -/
def primaryFunDerivLM (U : Set ℂ) (f : ℂ → ℂ) (A : Matrix n n ℂ) :
    Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ where
  toFun H := (toEuclideanCLM (n := n) (𝕜 := ℂ)).symm
    (ContinuousLinearMap.holoCalcDeriv U f (toEuclideanCLM (n := n) (𝕜 := ℂ) A)
      (toEuclideanCLM (n := n) (𝕜 := ℂ) H))
  map_add' H₁ H₂ := by simp
  map_smul' c H := by simp

/-- Directional Fréchet derivative `Df(A)[H]` of `Matrix.primaryFun U f` at `A` along `H`. -/
def primaryFunDeriv (U : Set ℂ) (f : ℂ → ℂ) (A H : Matrix n n ℂ) : Matrix n n ℂ :=
  primaryFunDerivLM U f A H

/-- Evaluation lemma for `Matrix.primaryFunDerivLM`. -/
@[simp, grind =]
theorem primaryFunDerivLM_apply (U : Set ℂ) (f : ℂ → ℂ) (A H : Matrix n n ℂ) :
    primaryFunDerivLM U f A H = primaryFunDeriv U f A H := by
  rw [primaryFunDeriv]

/-- Applying `Matrix.toEuclideanCLM` to `primaryFunDeriv U f A H` yields `holoCalcDeriv`. -/
@[simp, grind =]
theorem toEuclideanCLM_primaryFunDeriv (U : Set ℂ) (f : ℂ → ℂ) (A H : Matrix n n ℂ) :
    toEuclideanCLM (n := n) (𝕜 := ℂ) (primaryFunDeriv U f A H) =
      ContinuousLinearMap.holoCalcDeriv U f (toEuclideanCLM (n := n) (𝕜 := ℂ) A)
        (toEuclideanCLM (n := n) (𝕜 := ℂ) H) := by
  change toEuclideanCLM (n := n) (𝕜 := ℂ) ((toEuclideanCLM (n := n) (𝕜 := ℂ)).symm
    (ContinuousLinearMap.holoCalcDeriv U f (toEuclideanCLM (n := n) (𝕜 := ℂ) A)
      (toEuclideanCLM (n := n) (𝕜 := ℂ) H))) = _
  rw [StarAlgEquiv.apply_symm_apply]

private theorem eq_of_toEuclideanCLM_eq' {A B : Matrix n n ℂ}
    (h : toEuclideanCLM (n := n) (𝕜 := ℂ) A = toEuclideanCLM (n := n) (𝕜 := ℂ) B) : A = B :=
  (toEuclideanCLM (n := n) (𝕜 := ℂ)).injective h

private theorem entry_eq_inner_toEuclideanCLM (M : Matrix n n ℂ) (i j : n) :
    M i j = ⟪WithLp.toLp 2 (Pi.single i (1 : ℂ)),
      toEuclideanCLM (n := n) (𝕜 := ℂ) M (WithLp.toLp 2 (Pi.single j (1 : ℂ)))⟫_ℂ := by
  rw [toEuclideanCLM_toLp, PiLp.inner_apply, Finset.sum_eq_single i]
  · simp
  · intro b _ hbi
    simp [Pi.single_eq_of_ne hbi]
  · simp

/-- **Open-domain independence** of `Matrix.primaryFunDeriv`. -/
theorem primaryFunDeriv_domain_indep {U₁ U₂ : Set ℂ} {f : ℂ → ℂ} {A H : Matrix n n ℂ}
    (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂) (hAU₁ : spectrum ℂ A ⊆ U₁) (hAU₂ : spectrum ℂ A ⊆ U₂)
    (hf₁ : DifferentiableOn ℂ f U₁) (hf₂ : DifferentiableOn ℂ f U₂) :
    primaryFunDeriv U₁ f A H = primaryFunDeriv U₂ f A H :=
  eq_of_toEuclideanCLM_eq' <| by
    simp only [toEuclideanCLM_primaryFunDeriv]
    rw [ContinuousLinearMap.holoCalcDeriv_domain_indep hU₁ hU₂ (by simpa using hAU₁)
      (by simpa using hAU₂) hf₁ hf₂]

/-- `Matrix.primaryFunDeriv` depends only on the values of `f` on `U`. -/
theorem primaryFunDeriv_congr {U : Set ℂ} {f g : ℂ → ℂ} {A H : Matrix n n ℂ}
    (hU : IsOpen U) (hAU : spectrum ℂ A ⊆ U) (h : Set.EqOn f g U) :
    primaryFunDeriv U f A H = primaryFunDeriv U g A H :=
  eq_of_toEuclideanCLM_eq' <| by
    simp only [toEuclideanCLM_primaryFunDeriv]
    rw [ContinuousLinearMap.holoCalcDeriv_congr hU (by simpa using hAU) h]

/-- **Similarity equivariance** for `Matrix.primaryFunDeriv`: for invertible `M`,
`M⁻¹ * primaryFunDeriv U f A H * M = primaryFunDeriv U f (M⁻¹ * A * M) (M⁻¹ * H * M)`. -/
theorem primaryFunDeriv_conj {U : Set ℂ} {f : ℂ → ℂ} {M A H : Matrix n n ℂ}
    (hM : IsUnit M) (hU : IsOpen U) (hAU : spectrum ℂ A ⊆ U) (hf : DifferentiableOn ℂ f U) :
    M⁻¹ * primaryFunDeriv U f A H * M = primaryFunDeriv U f (M⁻¹ * A * M) (M⁻¹ * H * M) := by
  have hMdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM
  have hMinv : IsUnit M⁻¹ := Matrix.isUnit_nonsing_inv_iff.mpr hM
  have hMinv_det : M⁻¹.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det M⁻¹).mp hMinv).ne_zero
  let S : EuclideanSpace ℂ n ≃L[ℂ] EuclideanSpace ℂ n := M⁻¹.toEuclideanCLE hMinv_det
  have hS : S.toContinuousLinearMap = toEuclideanCLM (n := n) (𝕜 := ℂ) M⁻¹ :=
    Matrix.coe_toEuclideanCLE M⁻¹ hMinv_det
  have hSinv : S.symm.toContinuousLinearMap = toEuclideanCLM (n := n) (𝕜 := ℂ) M := by
    ext x
    simp [S, Matrix.toEuclideanCLE_symm_apply, Matrix.nonsing_inv_nonsing_inv _ hMdet]
  have hconj := ContinuousLinearMap.holoCalcDeriv_conj S hU
    (T := toEuclideanCLM (n := n) (𝕜 := ℂ) A) (by simpa using hAU) hf
    (toEuclideanCLM (n := n) (𝕜 := ℂ) H)
  refine eq_of_toEuclideanCLM_eq' ?_
  have hLHS : toEuclideanCLM (n := n) (𝕜 := ℂ) (M⁻¹ * primaryFunDeriv U f A H * M) =
      S.toContinuousLinearMap ∘L
        ContinuousLinearMap.holoCalcDeriv U f (toEuclideanCLM (n := n) (𝕜 := ℂ) A)
          (toEuclideanCLM (n := n) (𝕜 := ℂ) H) ∘L
        S.symm.toContinuousLinearMap := by
    change toEuclideanCLM (n := n) (𝕜 := ℂ) (M⁻¹ * primaryFunDeriv U f A H * M) =
      S.toContinuousLinearMap *
        ContinuousLinearMap.holoCalcDeriv U f (toEuclideanCLM (n := n) (𝕜 := ℂ) A)
          (toEuclideanCLM (n := n) (𝕜 := ℂ) H) *
        S.symm.toContinuousLinearMap
    rw [hS, hSinv, map_mul, map_mul, toEuclideanCLM_primaryFunDeriv]
  have hA_conj : toEuclideanCLM (n := n) (𝕜 := ℂ) (M⁻¹ * A * M) =
      S.toContinuousLinearMap ∘L toEuclideanCLM (n := n) (𝕜 := ℂ) A ∘L
        S.symm.toContinuousLinearMap := by
    change toEuclideanCLM (n := n) (𝕜 := ℂ) (M⁻¹ * A * M) =
      S.toContinuousLinearMap * toEuclideanCLM (n := n) (𝕜 := ℂ) A * S.symm.toContinuousLinearMap
    rw [hS, hSinv, map_mul, map_mul]
  have hH_conj : toEuclideanCLM (n := n) (𝕜 := ℂ) (M⁻¹ * H * M) =
      S.toContinuousLinearMap ∘L toEuclideanCLM (n := n) (𝕜 := ℂ) H ∘L
        S.symm.toContinuousLinearMap := by
    change toEuclideanCLM (n := n) (𝕜 := ℂ) (M⁻¹ * H * M) =
      S.toContinuousLinearMap * toEuclideanCLM (n := n) (𝕜 := ℂ) H * S.symm.toContinuousLinearMap
    rw [hS, hSinv, map_mul, map_mul]
  rw [hLHS, toEuclideanCLM_primaryFunDeriv, hA_conj, hH_conj, hconj]

/-- Companion similarity equivariance for `M * A * M⁻¹`. -/
theorem primaryFunDeriv_conj' {U : Set ℂ} {f : ℂ → ℂ} {M A H : Matrix n n ℂ}
    (hM : IsUnit M) (hU : IsOpen U) (hAU : spectrum ℂ A ⊆ U) (hf : DifferentiableOn ℂ f U) :
    M * primaryFunDeriv U f A H * M⁻¹ = primaryFunDeriv U f (M * A * M⁻¹) (M * H * M⁻¹) := by
  have hMdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM
  have hMinv : IsUnit M⁻¹ := Matrix.isUnit_nonsing_inv_iff.mpr hM
  simpa only [Matrix.nonsing_inv_nonsing_inv _ hMdet] using
    primaryFunDeriv_conj (M := M⁻¹) hMinv hU hAU hf

end PrimaryFunDeriv

section L2OperatorFDeriv

open scoped Matrix.Norms.L2Operator

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Fréchet differentiability of `Matrix.primaryFun` under the `ℓ²` operator norm:**
for `f` holomorphic on open `U ⊇ spectrum ℂ A`, `primaryFun U f` has Fréchet derivative
`(primaryFunDerivLM U f A).toContinuousLinearMap` at `A`. -/
theorem hasFDerivAt_primaryFun {U : Set ℂ} {f : ℂ → ℂ} {A : Matrix n n ℂ}
    (hU : IsOpen U) (hAU : spectrum ℂ A ⊆ U) (hf : DifferentiableOn ℂ f U) :
    HasFDerivAt (primaryFun U f) ((primaryFunDerivLM U f A).toContinuousLinearMap) A := by
  let eLM : Matrix n n ℂ →ₗ[ℂ] (EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) :=
    { toFun := toEuclideanCLM (n := n) (𝕜 := ℂ)
      map_add' := fun _ _ ↦ map_add _ _ _
      map_smul' := fun _ _ ↦ map_smul _ _ _ }
  let eSymmLM : (EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) →ₗ[ℂ] Matrix n n ℂ :=
    { toFun := (toEuclideanCLM (n := n) (𝕜 := ℂ)).symm
      map_add' := fun _ _ ↦ map_add _ _ _
      map_smul' := fun _ _ ↦ map_smul _ _ _ }
  let eCLM := eLM.toContinuousLinearMap
  let eSymmCLM := eSymmLM.toContinuousLinearMap
  have hfun : primaryFun U f =
      fun X ↦ eSymmCLM (ContinuousLinearMap.holoCalc U f (eCLM X)) :=
    funext fun X ↦ by
      change primaryFun U f X = (toEuclideanCLM (n := n) (𝕜 := ℂ)).symm
        (ContinuousLinearMap.holoCalc U f (toEuclideanCLM (n := n) (𝕜 := ℂ) X))
      rw [← toEuclideanCLM_primaryFun, StarAlgEquiv.symm_apply_apply]
  have hholo := ContinuousLinearMap.hasFDerivAt_holoCalc hU
    (T := toEuclideanCLM (n := n) (𝕜 := ℂ) A) (by simpa using hAU) hf
  have hcomp := eSymmCLM.hasFDerivAt.comp A (hholo.comp A eCLM.hasFDerivAt)
  rw [hfun]
  refine hcomp.congr_fderiv (ContinuousLinearMap.ext fun H ↦ ?_)
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  rfl

end L2OperatorFDeriv

section FrobeniusFDeriv

open scoped Matrix.Norms.Frobenius

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma norm_toEuclideanCLM_le_frobenius (M : Matrix n n ℂ) :
    ‖toEuclideanCLM (n := n) (𝕜 := ℂ) M‖ ≤ ‖M‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg M) fun x ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg M) (norm_nonneg x))).mp ?_
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Matrix.frobenius_norm_def,
    ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
  simp_rw [Real.rpow_two]
  calc ∑ i : n, ‖(toEuclideanCLM (n := n) (𝕜 := ℂ) M x).ofLp i‖ ^ 2
      = ∑ i : n, ‖∑ j : n, M i j * x.ofLp j‖ ^ 2 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [toEuclideanCLM_apply, toLpLin_apply, mulVec, dotProduct]
    _ ≤ ∑ i : n, (∑ j : n, ‖M i j‖ * ‖x.ofLp j‖) ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) ?_ 2
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ (norm_mul _ _).le)
    _ ≤ ∑ i : n, (∑ j : n, ‖M i j‖ ^ 2) * ∑ j : n, ‖x.ofLp j‖ ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ = (∑ i : n, ∑ j : n, ‖M i j‖ ^ 2) * ∑ i : n, ‖x.ofLp i‖ ^ 2 := by
        rw [Finset.sum_mul]

private lemma frobenius_norm_symm_toEuclideanCLM_le
    (T : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) :
    ‖(toEuclideanCLM (n := n) (𝕜 := ℂ)).symm T‖ ≤ (Fintype.card n : ℝ) * ‖T‖ := by
  set M : Matrix n n ℂ := (toEuclideanCLM (n := n) (𝕜 := ℂ)).symm T
  let e : n → EuclideanSpace ℂ n := fun k ↦ WithLp.toLp 2 (Pi.single k (1 : ℂ))
  have hsingle : ∀ k : n, ‖e k‖ ≤ 1 := fun k ↦ by
    rw [← sq_le_one_iff₀ (norm_nonneg _), EuclideanSpace.norm_sq_eq, Finset.sum_eq_single k]
    · simp [e]
    · intro b _ hb
      simp [e, hb]
    · simp
  have hentry : ∀ i j : n, ‖M i j‖ ≤ ‖T‖ := fun i j ↦ by
    have hMij : M i j = ⟪e i, T (e j)⟫_ℂ := by
      rw [entry_eq_inner_toEuclideanCLM M i j,
        show toEuclideanCLM (n := n) (𝕜 := ℂ) M = T from
          (toEuclideanCLM (n := n) (𝕜 := ℂ)).apply_symm_apply T]
    rw [hMij]
    calc ‖⟪e i, T (e j)⟫_ℂ‖
        ≤ ‖e i‖ * ‖T (e j)‖ := norm_inner_le_norm _ _
      _ ≤ 1 * (‖T‖ * ‖e j‖) :=
          mul_le_mul (hsingle i) (T.le_opNorm _) (norm_nonneg _) zero_le_one
      _ ≤ 1 * (‖T‖ * 1) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hsingle j) (norm_nonneg T))
            zero_le_one
      _ = ‖T‖ := by ring
  refine (sq_le_sq₀ (norm_nonneg M) (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg T))).mp ?_
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
  simp_rw [Real.rpow_two]
  calc ∑ i : n, ∑ j : n, ‖M i j‖ ^ 2
      ≤ ∑ _i : n, ∑ _j : n, ‖T‖ ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
          pow_le_pow_left₀ (norm_nonneg _) (hentry i j) 2
    _ = ((Fintype.card n : ℝ) * ‖T‖) ^ 2 := by
        simp [Finset.sum_const, Finset.card_univ, mul_pow]; ring

/-- **Fréchet differentiability of `Matrix.primaryFun` under the Frobenius norm:**
for `f` holomorphic on open `U ⊇ spectrum ℂ A`, `primaryFun U f` has Fréchet derivative
`(primaryFunDerivLM U f A).toContinuousLinearMap` at `A`. -/
theorem hasFDerivAt_primaryFun_frobenius {U : Set ℂ} {f : ℂ → ℂ} {A : Matrix n n ℂ}
    (hU : IsOpen U) (hAU : spectrum ℂ A ⊆ U) (hf : DifferentiableOn ℂ f U) :
    HasFDerivAt (primaryFun U f) ((primaryFunDerivLM U f A).toContinuousLinearMap) A := by
  let eLM : Matrix n n ℂ →ₗ[ℂ] (EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) :=
    { toFun := toEuclideanCLM (n := n) (𝕜 := ℂ)
      map_add' := fun _ _ ↦ map_add _ _ _
      map_smul' := fun _ _ ↦ map_smul _ _ _ }
  let eSymmLM : (EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) →ₗ[ℂ] Matrix n n ℂ :=
    { toFun := (toEuclideanCLM (n := n) (𝕜 := ℂ)).symm
      map_add' := fun _ _ ↦ map_add _ _ _
      map_smul' := fun _ _ ↦ map_smul _ _ _ }
  let eCLM := eLM.mkContinuous 1 fun M ↦
    (norm_toEuclideanCLM_le_frobenius M).trans_eq (one_mul _).symm
  let eSymmCLM := eSymmLM.mkContinuous (Fintype.card n : ℝ)
    frobenius_norm_symm_toEuclideanCLM_le
  have hfun : primaryFun U f =
      fun X ↦ eSymmCLM (ContinuousLinearMap.holoCalc U f (eCLM X)) :=
    funext fun X ↦ by
      change primaryFun U f X = (toEuclideanCLM (n := n) (𝕜 := ℂ)).symm
        (ContinuousLinearMap.holoCalc U f (toEuclideanCLM (n := n) (𝕜 := ℂ) X))
      rw [← toEuclideanCLM_primaryFun, StarAlgEquiv.symm_apply_apply]
  have hholo := ContinuousLinearMap.hasFDerivAt_holoCalc hU
    (T := toEuclideanCLM (n := n) (𝕜 := ℂ) A) (by simpa using hAU) hf
  have hcomp := eSymmCLM.hasFDerivAt.comp A (hholo.comp A eCLM.hasFDerivAt)
  rw [hfun]
  refine hcomp.congr_fderiv (ContinuousLinearMap.ext fun H ↦ ?_)
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  rfl

end FrobeniusFDeriv

/-! ## Complex Daleckiĭ–Kreĭn theorem -/

section DaleckiiKrein

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Resolvent of a diagonal matrix off the range of its diagonal entries. -/
theorem resolvent_diagonal {𝕜 : Type*} [Field 𝕜] (d : n → 𝕜) {s : 𝕜} (hs : ∀ i, s ≠ d i) :
    _root_.resolvent (diagonal d) s = diagonal (fun i ↦ (s - d i)⁻¹) := by
  have hsub : algebraMap 𝕜 (Matrix n n 𝕜) s - diagonal d = diagonal (fun i ↦ s - d i) := by
    ext i j
    by_cases hij : i = j <;> simp [Algebra.algebraMap_eq_smul_one, hij]
  have hmul : diagonal (fun i ↦ s - d i) * diagonal (fun i ↦ (s - d i)⁻¹) = 1 := by
    rw [diagonal_mul_diagonal]
    simp [sub_ne_zero.mpr (hs _)]
  have hunit : IsUnit (diagonal fun i ↦ s - d i) := by
    rw [isUnit_diagonal, Pi.isUnit_iff]
    intro i
    exact (sub_ne_zero.mpr (hs i)).isUnit
  rw [_root_.resolvent, hsub]
  calc Ring.inverse (diagonal fun i ↦ s - d i)
      = Ring.inverse (diagonal fun i ↦ s - d i) *
          (diagonal (fun i ↦ s - d i) * diagonal fun i ↦ (s - d i)⁻¹) := by
        rw [hmul, mul_one]
    _ = (Ring.inverse (diagonal fun i ↦ s - d i) * diagonal fun i ↦ s - d i) *
          diagonal fun i ↦ (s - d i)⁻¹ := (mul_assoc _ _ _).symm
    _ = diagonal (fun i ↦ (s - d i)⁻¹) := by
        rw [Ring.inverse_mul_cancel _ hunit, one_mul]

private theorem toEuclideanCLM_resolvent (A : Matrix n n ℂ) (s : ℂ) :
    toEuclideanCLM (n := n) (𝕜 := ℂ) (_root_.resolvent A s) =
      _root_.resolvent (toEuclideanCLM (n := n) (𝕜 := ℂ) A) s := by
  by_cases hs : s ∈ _root_.resolventSet ℂ A
  · have hsU : IsUnit (algebraMap ℂ (Matrix n n ℂ) s - A) :=
      _root_.spectrum.mem_resolventSet_iff.mp hs
    have hmap : toEuclideanCLM (n := n) (𝕜 := ℂ) (algebraMap ℂ (Matrix n n ℂ) s - A) =
        algebraMap ℂ (EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) s -
          toEuclideanCLM (n := n) (𝕜 := ℂ) A := by
      rw [map_sub, AlgHomClass.commutes]
    have hsU' : IsUnit (algebraMap ℂ (EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) s -
        toEuclideanCLM (n := n) (𝕜 := ℂ) A) := by
      rw [← hmap]
      exact hsU.map (toEuclideanCLM (n := n) (𝕜 := ℂ)).toMonoidHom
    have hmul : (algebraMap ℂ (EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) s -
        toEuclideanCLM (n := n) (𝕜 := ℂ) A) *
        toEuclideanCLM (n := n) (𝕜 := ℂ) (_root_.resolvent A s) = 1 := by
      rw [← hmap, ← map_mul, _root_.resolvent, Ring.mul_inverse_cancel _ hsU, map_one]
    calc toEuclideanCLM (n := n) (𝕜 := ℂ) (_root_.resolvent A s)
        = (Ring.inverse (algebraMap ℂ (EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) s -
              toEuclideanCLM (n := n) (𝕜 := ℂ) A) *
            (algebraMap ℂ (EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) s -
              toEuclideanCLM (n := n) (𝕜 := ℂ) A)) *
            toEuclideanCLM (n := n) (𝕜 := ℂ) (_root_.resolvent A s) := by
          rw [Ring.inverse_mul_cancel _ hsU', one_mul]
      _ = Ring.inverse (algebraMap ℂ (EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) s -
            toEuclideanCLM (n := n) (𝕜 := ℂ) A) * 1 := by
          rw [mul_assoc, hmul]
      _ = _root_.resolvent (toEuclideanCLM (n := n) (𝕜 := ℂ) A) s := by
          rw [mul_one]; rfl
  · have hs_spec : s ∈ spectrum ℂ A := hs
    have hs_spec' : s ∈ spectrum ℂ (toEuclideanCLM (n := n) (𝕜 := ℂ) A) := by
      simpa [spectrum_toEuclideanCLM] using hs_spec
    rw [_root_.spectrum.resolvent_zero_of_mem_spectrum hs_spec,
      _root_.spectrum.resolvent_zero_of_mem_spectrum hs_spec', map_zero]

omit [DecidableEq n] in
private theorem continuousOn_resolvent_clm_of_isSpectralCycle {T : EuclideanSpace ℂ n →L[ℂ]
    EuclideanSpace ℂ n} {C : Cycle} (hC : (T.toLinearMap.toPMap ⊤).IsSpectralCycle
      (spectrum ℂ T) C) :
    ContinuousOn (fun s ↦ _root_.resolvent T s) C.trace := by
  intro s hs
  have hsR := (T.mem_resolventSet_toPMap_top_iff s).mp (Cycle.isIn_iff.mp hC.isIn_resolventSet hs)
  exact ((T.toLinearMap.toPMap ⊤).analyticOnNhd_resolvent.continuousOn.mono
    (Cycle.isIn_iff.mp hC.isIn_resolventSet) s hs).congr
    (fun w hw ↦ (T.resolvent_toPMap_top
      ((T.mem_resolventSet_toPMap_top_iff w).mp (Cycle.isIn_iff.mp hC.isIn_resolventSet hw))).symm)
    (T.resolvent_toPMap_top hsR).symm

/-- **Complex Daleckiĭ–Kreĭn theorem at diagonal matrices:**
`primaryFunDeriv U f (diagonal d) H = (Matrix.of fun i j ↦ dslope f (d i) (d j)) ⊙ H`. -/
theorem primaryFunDeriv_diagonal {U : Set ℂ} {f : ℂ → ℂ} {d : n → ℂ}
    (hU : IsOpen U) (hd : ∀ i, d i ∈ U) (hf : DifferentiableOn ℂ f U) (H : Matrix n n ℂ) :
    primaryFunDeriv U f (diagonal d) H = (Matrix.of fun i j ↦ dslope f (d i) (d j)) ⊙ H := by
  have hspec : spectrum ℂ (diagonal d) ⊆ U := by
    rw [spectrum_diagonal]
    rintro _ ⟨i, rfl⟩
    exact hd i
  have hspec_clm : spectrum ℂ (toEuclideanCLM (n := n) (𝕜 := ℂ) (diagonal d)) ⊆ U := by
    simpa [spectrum_toEuclideanCLM] using hspec
  obtain ⟨C, hC, hCU, hnull⟩ :=
    ContinuousLinearMap.exists_isSpectralCycle_spectrum hU hspec_clm
  have h2pi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hres_cont := continuousOn_resolvent_clm_of_isSpectralCycle hC
  have hφC : ContinuousOn f C.trace := hf.continuousOn.mono (Cycle.isIn_iff.mp hCU)
  have hint_cont : ContinuousOn
      (fun s ↦ f s • (_root_.resolvent (toEuclideanCLM (n := n) (𝕜 := ℂ) (diagonal d)) s *
        toEuclideanCLM (n := n) (𝕜 := ℂ) H *
        _root_.resolvent (toEuclideanCLM (n := n) (𝕜 := ℂ) (diagonal d)) s)) C.trace :=
    hφC.smul ((hres_cont.mul continuousOn_const).mul hres_cont)
  ext i j
  let entryOp : (EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) →L[ℂ] ℂ :=
    (innerSL ℂ (WithLp.toLp 2 (Pi.single i (1 : ℂ)))).comp
      (ContinuousLinearMap.apply ℂ (EuclideanSpace ℂ n) (WithLp.toLp 2 (Pi.single j (1 : ℂ))))
  have hentryOp : ∀ M : Matrix n n ℂ,
      entryOp (toEuclideanCLM (n := n) (𝕜 := ℂ) M) = M i j := fun M ↦ by
    change ⟪WithLp.toLp 2 (Pi.single i (1 : ℂ)),
      toEuclideanCLM (n := n) (𝕜 := ℂ) M (WithLp.toLp 2 (Pi.single j (1 : ℂ)))⟫_ℂ = M i j
    exact (entry_eq_inner_toEuclideanCLM M i j).symm
  have hLHS : primaryFunDeriv U f (diagonal d) H i j =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        Cycle.integral (fun s ↦ (f s / ((s - d i) * (s - d j))) * H i j) C := by
    rw [← hentryOp (primaryFunDeriv U f (diagonal d) H), toEuclideanCLM_primaryFunDeriv,
      ContinuousLinearMap.holoCalcDeriv_eq_integral hU hf hC hCU hnull, map_smul]
    have hcomm := Cycle.integral_comp_comm
      (f := fun s ↦ f s • (_root_.resolvent (toEuclideanCLM (n := n) (𝕜 := ℂ) (diagonal d)) s *
        toEuclideanCLM (n := n) (𝕜 := ℂ) H *
        _root_.resolvent (toEuclideanCLM (n := n) (𝕜 := ℂ) (diagonal d)) s))
      (fun _ hγ ↦ Cycle.intervalIntegrable_of_mem_support hint_cont hγ) entryOp
    rw [← hcomm]
    congr 1
    refine Cycle.integral_congr fun s hs ↦ ?_
    have hs_ne : ∀ k : n, s ≠ d k := fun k hsk ↦ by
      have hsR := ((toEuclideanCLM (n := n) (𝕜 := ℂ) (diagonal d)).mem_resolventSet_toPMap_top_iff
        s).mp (Cycle.isIn_iff.mp hC.isIn_resolventSet hs)
      have hs_spec : s ∈ spectrum ℂ (diagonal d) := by
        rw [spectrum_diagonal]
        exact ⟨k, hsk.symm⟩
      exact _root_.spectrum.mem_iff.mp (by simpa [spectrum_toEuclideanCLM] using hs_spec) hsR
    rw [← toEuclideanCLM_resolvent, resolvent_diagonal d hs_ne, ← map_mul, ← map_mul, ← map_smul,
      hentryOp]
    simp only [Matrix.smul_apply, smul_eq_mul, mul_diagonal, diagonal_mul]
    have hsi : s - d i ≠ 0 := sub_ne_zero.mpr (hs_ne i)
    have hsj : s - d j ≠ 0 := sub_ne_zero.mpr (hs_ne j)
    field_simp [hsi, hsj]
  have hdi_spec : d i ∈ spectrum ℂ (toEuclideanCLM (n := n) (𝕜 := ℂ) (diagonal d)) := by
    rw [spectrum_toEuclideanCLM, spectrum_diagonal]
    exact ⟨i, rfl⟩
  have hdj_spec : d j ∈ spectrum ℂ (toEuclideanCLM (n := n) (𝕜 := ℂ) (diagonal d)) := by
    rw [spectrum_toEuclideanCLM, spectrum_diagonal]
    exact ⟨j, rfl⟩
  have hdi_not_tr : d i ∉ C.trace := fun htr ↦
    _root_.spectrum.mem_iff.mp hdi_spec
      ((toEuclideanCLM (n := n) (𝕜 := ℂ) (diagonal d)).mem_resolventSet_toPMap_top_iff (d i) |>.mp
        (Cycle.isIn_iff.mp hC.isIn_resolventSet htr))
  have hdj_not_tr : d j ∉ C.trace := fun htr ↦
    _root_.spectrum.mem_iff.mp hdj_spec
      ((toEuclideanCLM (n := n) (𝕜 := ℂ) (diagonal d)).mem_resolventSet_toPMap_top_iff (d j) |>.mp
        (Cycle.isIn_iff.mp hC.isIn_resolventSet htr))
  have hfactor : Cycle.integral (fun s ↦ (f s / ((s - d i) * (s - d j))) * H i j) C =
      Cycle.integral (fun s ↦ f s / ((s - d i) * (s - d j))) C * H i j := by
    have hmul : Cycle.integral (fun s ↦ (f s / ((s - d i) * (s - d j))) * H i j) C =
        Cycle.integral (fun s ↦ (f s / ((s - d i) * (s - d j))) • H i j) C :=
      Cycle.integral_congr fun _ _ ↦ rfl
    rw [hmul, Cycle.integral_smul_const, smul_eq_mul]
  rw [hLHS, hfactor, ← mul_assoc]
  have hscalar : (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
      Cycle.integral (fun s ↦ f s / ((s - d i) * (s - d j))) C = dslope f (d i) (d j) := by
    rcases eq_or_ne (d j) (d i) with hEq | hne
    · rw [hEq, dslope_same]
      have hsq : Cycle.integral (fun s ↦ f s / ((s - d i) * (s - d i))) C =
          Cycle.integral (fun s ↦ f s / (s - d i) ^ 2) C :=
        Cycle.integral_congr fun _ _ ↦ by ring
      rw [hsq, Cycle.cauchyIntegralFormula_deriv_nullHomologous hU hf hCU hnull hdi_not_tr,
        hC.windingNumber_eq_one (d i) hdi_spec, mul_one, ← mul_assoc, inv_mul_cancel₀ h2pi, one_mul]
    · rw [dslope_of_ne f hne, slope_def_field]
      have hcongr : Cycle.integral (fun s ↦ f s / ((s - d i) * (s - d j))) C =
          Cycle.integral (fun s ↦ (d j - d i)⁻¹ • (f s / (s - d j) - f s / (s - d i))) C := by
        refine Cycle.integral_congr fun s hs ↦ ?_
        have hsi : s - d i ≠ 0 := sub_ne_zero.mpr fun h ↦ hdi_not_tr (h ▸ hs)
        have hsj : s - d j ≠ 0 := sub_ne_zero.mpr fun h ↦ hdj_not_tr (h ▸ hs)
        have hji : d j - d i ≠ 0 := sub_ne_zero.mpr hne
        rw [smul_eq_mul]
        field_simp [hsi, hsj, hji]
        ring
      have hcj : ContinuousOn (fun s ↦ f s / (s - d j)) C.trace :=
        hφC.div (continuousOn_id.sub continuousOn_const) fun s hs ↦
          sub_ne_zero.mpr fun h ↦ hdj_not_tr (h ▸ hs)
      have hci : ContinuousOn (fun s ↦ f s / (s - d i)) C.trace :=
        hφC.div (continuousOn_id.sub continuousOn_const) fun s hs ↦
          sub_ne_zero.mpr fun h ↦ hdi_not_tr (h ▸ hs)
      rw [hcongr, Cycle.integral_smul, Cycle.integral_sub hcj hci,
        Cycle.cauchyIntegralFormula_nullHomologous hU hf hCU hnull hdj_not_tr,
        Cycle.cauchyIntegralFormula_nullHomologous hU hf hCU hnull hdi_not_tr,
        hC.windingNumber_eq_one (d j) hdj_spec, hC.windingNumber_eq_one (d i) hdi_spec]
      simp only [mul_one, smul_eq_mul]
      field_simp [h2pi]
  rw [hscalar]
  simp

/-- **Complex Daleckiĭ–Kreĭn theorem for diagonalizable matrices:**
if `A = Z * diagonal d * Z⁻¹` with `IsUnit Z`, then
`primaryFunDeriv U f A H = Z * (D ⊙ (Z⁻¹ * H * Z)) * Z⁻¹` where
`D = Matrix.of fun i j ↦ dslope f (d i) (d j)`. -/
theorem primaryFunDeriv_eq_conj_hadamard_of_conj_diagonal {U : Set ℂ} {f : ℂ → ℂ}
    {A Z : Matrix n n ℂ} {d : n → ℂ} (hZ : IsUnit Z) (hA : A = Z * diagonal d * Z⁻¹)
    (hU : IsOpen U) (hd : ∀ i, d i ∈ U) (hf : DifferentiableOn ℂ f U) (H : Matrix n n ℂ) :
    primaryFunDeriv U f A H =
      Z * ((Matrix.of fun i j ↦ dslope f (d i) (d j)) ⊙ (Z⁻¹ * H * Z)) * Z⁻¹ := by
  have hZdet : IsUnit Z.det := (Matrix.isUnit_iff_isUnit_det Z).mp hZ
  have hspec_A : spectrum ℂ A ⊆ U := by
    have hconj := spectrum.units_conjugate (R := ℂ) (a := diagonal d) (u := hZ.unit)
    have hinv_u : ((hZ.unit⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) = Z⁻¹ := by
      simp [Matrix.nonsing_inv_eq_ringInverse]
    rw [hinv_u] at hconj
    change spectrum ℂ (Z * diagonal d * Z⁻¹) = spectrum ℂ (diagonal d) at hconj
    rw [hA, hconj, spectrum_diagonal]
    rintro _ ⟨i, rfl⟩
    exact hd i
  have hconj := primaryFunDeriv_conj hZ hU hspec_A hf (H := H)
  have hZAZ : Z⁻¹ * A * Z = diagonal d := by
    rw [hA, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hZdet, Matrix.one_mul,
      Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hZdet, Matrix.mul_one]
  rw [hZAZ, primaryFunDeriv_diagonal hU hd hf] at hconj
  calc primaryFunDeriv U f A H
      = (Z * Z⁻¹) * primaryFunDeriv U f A H * (Z * Z⁻¹) := by
        rw [Matrix.mul_nonsing_inv _ hZdet, Matrix.one_mul, Matrix.mul_one]
    _ = Z * (Z⁻¹ * primaryFunDeriv U f A H * Z) * Z⁻¹ := by
        simp only [Matrix.mul_assoc]
    _ = Z * ((Matrix.of fun i j ↦ dslope f (d i) (d j)) ⊙ (Z⁻¹ * H * Z)) * Z⁻¹ := by
        rw [hconj]

end DaleckiiKrein

/-! ## Concrete `Fin 2` Fréchet derivative checks -/

section Witnesses

private def diagWitnessZFin2 : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ if i = j then 1 else if i = 0 ∧ j = 1 then 1 else 0

private def diagWitnessFin2 : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then 2 else if i = 0 ∧ j = 1 then 3 else if i = 1 ∧ j = 1 then 5 else 0

private def jordanBlockFin2 : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0

private theorem isUnit_diagWitnessZFin2 : IsUnit diagWitnessZFin2 := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two]
  simp [diagWitnessZFin2]

private theorem diagWitnessZFin2_inv :
    diagWitnessZFin2⁻¹ =
      Matrix.of fun i j : Fin 2 ↦ if i = j then 1 else if i = 0 ∧ j = 1 then -1 else 0 := by
  refine Matrix.inv_eq_right_inv ?_
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diagWitnessZFin2, Matrix.mul_apply, Fin.sum_univ_two]

private theorem diagWitnessFin2_eq :
    diagWitnessFin2 = diagWitnessZFin2 * diagonal ![2, 5] * diagWitnessZFin2⁻¹ := by
  rw [diagWitnessZFin2_inv]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [diagWitnessFin2, diagWitnessZFin2, Matrix.mul_apply, Fin.sum_univ_two]
  norm_num

private theorem jordanBlockFin2_sq : jordanBlockFin2 ^ 2 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [jordanBlockFin2, sq, Matrix.mul_apply]

private theorem spectrum_jordanBlockFin2 : spectrum ℂ jordanBlockFin2 = {0} := by
  ext z
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one (A := Matrix (Fin 2) (Fin 2) ℂ),
    Matrix.isUnit_iff_isUnit_det]
  have hdet : (z • (1 : Matrix (Fin 2) (Fin 2) ℂ) - jordanBlockFin2).det = z * z := by
    rw [Matrix.det_fin_two]
    simp [jordanBlockFin2]
  rw [hdet, isUnit_iff_ne_zero, mul_self_ne_zero, not_not, Set.mem_singleton_iff]

private theorem primaryFunDeriv_jordanBlockFin2 {U : Set ℂ} {f : ℂ → ℂ} (hU : IsOpen U)
    (h0 : (0 : ℂ) ∈ U) (hf : DifferentiableOn ℂ f U) (H : Matrix (Fin 2) (Fin 2) ℂ) :
    primaryFunDeriv U f jordanBlockFin2 H =
      dslope f 0 0 • H +
        (iteratedDeriv 2 f 0 / 2) • (jordanBlockFin2 * H + H * jordanBlockFin2) +
        (iteratedDeriv 3 f 0 / 6) • (jordanBlockFin2 * H * jordanBlockFin2) := by
  have hJ2 : jordanBlockFin2 ^ 2 = 0 := jordanBlockFin2_sq
  have hspec : spectrum ℂ jordanBlockFin2 = {0} := spectrum_jordanBlockFin2
  have hJU : spectrum ℂ jordanBlockFin2 ⊆ U := hspec ▸ Set.singleton_subset_iff.mpr h0
  have hJU_clm : spectrum ℂ (toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) jordanBlockFin2) ⊆ U := by
    simpa [spectrum_toEuclideanCLM] using hJU
  obtain ⟨C, hC, hCU, hnull⟩ :=
    ContinuousLinearMap.exists_isSpectralCycle_spectrum hU hJU_clm
  have h2pi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hres_cont := continuousOn_resolvent_clm_of_isSpectralCycle hC
  have hφC : ContinuousOn f C.trace := hf.continuousOn.mono (Cycle.isIn_iff.mp hCU)
  have hint_cont : ContinuousOn
      (fun s ↦ f s • (_root_.resolvent (toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) jordanBlockFin2) s *
        toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) H *
        _root_.resolvent (toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) jordanBlockFin2) s)) C.trace :=
    hφC.smul ((hres_cont.mul continuousOn_const).mul hres_cont)
  have h0_spec : (0 : ℂ) ∈ spectrum ℂ (toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) jordanBlockFin2) := by
    rw [spectrum_toEuclideanCLM, hspec]
    exact Set.mem_singleton 0
  have h0_not_tr : (0 : ℂ) ∉ C.trace := fun htr ↦
    _root_.spectrum.mem_iff.mp h0_spec
      ((toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) jordanBlockFin2).mem_resolventSet_toPMap_top_iff
        0 |>.mp (Cycle.isIn_iff.mp hC.isIn_resolventSet htr))
  have hres_J : ∀ s : ℂ, s ≠ 0 →
      _root_.resolvent jordanBlockFin2 s =
        s⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (s ^ 2)⁻¹ • jordanBlockFin2 := fun s hs0 ↦ by
    rw [_root_.resolvent, Algebra.algebraMap_eq_smul_one]
    have hmul : (s • (1 : Matrix (Fin 2) (Fin 2) ℂ) - jordanBlockFin2) *
        (s⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (s ^ 2)⁻¹ • jordanBlockFin2) = 1 := by
      rw [sub_mul, mul_add, mul_add, smul_mul_smul_comm, smul_mul_smul_comm, mul_smul_comm,
        mul_smul_comm, Matrix.one_mul, Matrix.mul_one, ← sq, hJ2]
      simp only [smul_zero, add_zero, mul_inv_cancel₀ hs0, one_smul, Matrix.one_mul]
      have hpow : s * (s ^ 2)⁻¹ = s⁻¹ := by field_simp [hs0]
      rw [hpow, add_sub_cancel_right]
    have hunit : IsUnit (s • (1 : Matrix (Fin 2) (Fin 2) ℂ) - jordanBlockFin2) := by
      rw [Matrix.isUnit_iff_isUnit_det]
      have hdet : (s • (1 : Matrix (Fin 2) (Fin 2) ℂ) - jordanBlockFin2).det = s * s := by
        rw [Matrix.det_fin_two]
        simp [jordanBlockFin2]
      rw [hdet, isUnit_iff_ne_zero]
      exact mul_ne_zero hs0 hs0
    calc Ring.inverse (s • (1 : Matrix (Fin 2) (Fin 2) ℂ) - jordanBlockFin2)
        = Ring.inverse (s • (1 : Matrix (Fin 2) (Fin 2) ℂ) - jordanBlockFin2) *
            ((s • (1 : Matrix (Fin 2) (Fin 2) ℂ) - jordanBlockFin2) *
              (s⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (s ^ 2)⁻¹ • jordanBlockFin2)) := by
          rw [hmul, mul_one]
      _ = (Ring.inverse (s • (1 : Matrix (Fin 2) (Fin 2) ℂ) - jordanBlockFin2) *
            (s • (1 : Matrix (Fin 2) (Fin 2) ℂ) - jordanBlockFin2)) *
            (s⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (s ^ 2)⁻¹ • jordanBlockFin2) :=
          (mul_assoc _ _ _).symm
      _ = s⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (s ^ 2)⁻¹ • jordanBlockFin2 := by
          rw [Ring.inverse_mul_cancel _ hunit, one_mul]
  ext i j
  let entryOp : (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) →L[ℂ] ℂ :=
    (innerSL ℂ (WithLp.toLp 2 (Pi.single i (1 : ℂ)))).comp
      (ContinuousLinearMap.apply ℂ (EuclideanSpace ℂ (Fin 2))
        (WithLp.toLp 2 (Pi.single j (1 : ℂ))))
  have hentryOp : ∀ M : Matrix (Fin 2) (Fin 2) ℂ,
      entryOp (toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) M) = M i j := fun M ↦ by
    change ⟪WithLp.toLp 2 (Pi.single i (1 : ℂ)),
      toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) M (WithLp.toLp 2 (Pi.single j (1 : ℂ)))⟫_ℂ = M i j
    exact (entry_eq_inner_toEuclideanCLM M i j).symm
  have hprod_expand : ∀ s : ℂ, s ≠ 0 →
      ((s⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (s ^ 2)⁻¹ • jordanBlockFin2) * H *
        (s⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (s ^ 2)⁻¹ • jordanBlockFin2)) i j =
      (s ^ 2)⁻¹ * H i j + (s ^ 3)⁻¹ * (jordanBlockFin2 * H + H * jordanBlockFin2) i j +
        (s ^ 4)⁻¹ * (jordanBlockFin2 * H * jordanBlockFin2) i j := fun s hs0 ↦ by
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, Matrix.one_mul, Matrix.mul_one,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    field_simp [hs0]
    ring
  have hc1 : ContinuousOn (fun s ↦ (f s / s ^ 2) * H i j) C.trace :=
    ((hφC.div ((continuousOn_id.pow 2)) fun s hs ↦
      pow_ne_zero 2 fun h ↦ h0_not_tr (h ▸ hs)).mul continuousOn_const)
  have hc2 : ContinuousOn
      (fun s ↦ (f s / s ^ 3) * (jordanBlockFin2 * H + H * jordanBlockFin2) i j) C.trace :=
    ((hφC.div ((continuousOn_id.pow 3)) fun s hs ↦
      pow_ne_zero 3 fun h ↦ h0_not_tr (h ▸ hs)).mul continuousOn_const)
  have hc3 : ContinuousOn
      (fun s ↦ (f s / s ^ 4) * (jordanBlockFin2 * H * jordanBlockFin2) i j) C.trace :=
    ((hφC.div ((continuousOn_id.pow 4)) fun s hs ↦
      pow_ne_zero 4 fun h ↦ h0_not_tr (h ▸ hs)).mul continuousOn_const)
  have hLHS : primaryFunDeriv U f jordanBlockFin2 H i j =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        Cycle.integral (fun s ↦
          ((f s / s ^ 2) * H i j +
            (f s / s ^ 3) * (jordanBlockFin2 * H + H * jordanBlockFin2) i j) +
          (f s / s ^ 4) * (jordanBlockFin2 * H * jordanBlockFin2) i j) C := by
    rw [← hentryOp (primaryFunDeriv U f jordanBlockFin2 H), toEuclideanCLM_primaryFunDeriv,
      ContinuousLinearMap.holoCalcDeriv_eq_integral hU hf hC hCU hnull, map_smul]
    have hcomm := Cycle.integral_comp_comm
      (f := fun s ↦ f s • (_root_.resolvent (toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) jordanBlockFin2)
        s * toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) H *
        _root_.resolvent (toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) jordanBlockFin2) s))
      (fun _ hγ ↦ Cycle.intervalIntegrable_of_mem_support hint_cont hγ) entryOp
    rw [← hcomm]
    congr 1
    refine Cycle.integral_congr fun s hs ↦ ?_
    have hs0 : s ≠ 0 := fun h ↦ h0_not_tr (h ▸ hs)
    rw [← toEuclideanCLM_resolvent, hres_J s hs0, ← map_mul, ← map_mul, ← map_smul, hentryOp,
      Matrix.smul_apply, smul_eq_mul, hprod_expand s hs0]
    ring
  have hI_k : ∀ (k : ℕ) (c : ℂ),
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * Cycle.integral (fun s ↦ (f s / s ^ (k + 1)) * c) C =
        (iteratedDeriv k f 0 / (k.factorial : ℂ)) * c := fun k c ↦ by
    have hmul : Cycle.integral (fun s ↦ (f s / s ^ (k + 1)) * c) C =
        Cycle.integral (fun s ↦ (f s / (s - 0) ^ (k + 1)) • c) C :=
      Cycle.integral_congr fun _ _ ↦ by simp [sub_zero, smul_eq_mul]
    rw [hmul, Cycle.integral_smul_const,
      Cycle.cauchyIntegralFormula_iteratedDeriv_nullHomologous hU hf hCU hnull h0_not_tr k,
      hC.windingNumber_eq_one 0 h0_spec, mul_one, smul_eq_mul]
    field_simp [h2pi]
  have hadd1 : Cycle.integral (fun s ↦ (f s / s ^ 2) * H i j +
        (f s / s ^ 3) * (jordanBlockFin2 * H + H * jordanBlockFin2) i j) C =
      Cycle.integral (fun s ↦ (f s / s ^ 2) * H i j) C +
        Cycle.integral
          (fun s ↦ (f s / s ^ 3) * (jordanBlockFin2 * H + H * jordanBlockFin2) i j) C :=
    Cycle.integral_add hc1 hc2
  have hadd2 : Cycle.integral (fun s ↦
        ((f s / s ^ 2) * H i j +
          (f s / s ^ 3) * (jordanBlockFin2 * H + H * jordanBlockFin2) i j) +
        (f s / s ^ 4) * (jordanBlockFin2 * H * jordanBlockFin2) i j) C =
      Cycle.integral (fun s ↦ (f s / s ^ 2) * H i j +
          (f s / s ^ 3) * (jordanBlockFin2 * H + H * jordanBlockFin2) i j) C +
        Cycle.integral (fun s ↦ (f s / s ^ 4) * (jordanBlockFin2 * H * jordanBlockFin2) i j) C :=
    Cycle.integral_add (hc1.add hc2) hc3
  rw [hLHS, hadd2, hadd1, mul_add, mul_add,
    hI_k 1 (H i j), hI_k 2 ((jordanBlockFin2 * H + H * jordanBlockFin2) i j),
    hI_k 3 ((jordanBlockFin2 * H * jordanBlockFin2) i j)]
  simp only [Nat.factorial_one, Nat.cast_one, div_one, iteratedDeriv_one, ← dslope_same f 0,
    Nat.factorial_two, Nat.cast_ofNat, show (Nat.factorial 3 : ℂ) = 6 by norm_num,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]

example {U : Set ℂ} {f : ℂ → ℂ} (hU : IsOpen U) (h2 : (2 : ℂ) ∈ U) (h5 : (5 : ℂ) ∈ U)
    (hf : DifferentiableOn ℂ f U) (H : Matrix (Fin 2) (Fin 2) ℂ) :
    primaryFunDeriv U f diagWitnessFin2 H =
      diagWitnessZFin2 *
        ((Matrix.of fun i j ↦ dslope f (![2, 5] i) (![2, 5] j)) ⊙
          (diagWitnessZFin2⁻¹ * H * diagWitnessZFin2)) *
        diagWitnessZFin2⁻¹ ∧
      primaryFunDeriv U f diagWitnessFin2 jordanBlockFin2 =
        ((f 5 - f 2) / 3) • jordanBlockFin2 := by
  have hd : ∀ i : Fin 2, (![(2 : ℂ), 5] i) ∈ U := fun i ↦ by fin_cases i <;> assumption
  have hgen := primaryFunDeriv_eq_conj_hadamard_of_conj_diagonal isUnit_diagWitnessZFin2
    diagWitnessFin2_eq hU hd hf H
  have hspec_J : primaryFunDeriv U f diagWitnessFin2 jordanBlockFin2 =
      ((f 5 - f 2) / 3) • jordanBlockFin2 := by
    rw [primaryFunDeriv_eq_conj_hadamard_of_conj_diagonal isUnit_diagWitnessZFin2
      diagWitnessFin2_eq hU hd hf jordanBlockFin2, diagWitnessZFin2_inv]
    have hne : (5 : ℂ) ≠ 2 := by norm_num
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [diagWitnessZFin2, jordanBlockFin2, Matrix.mul_apply, Fin.sum_univ_two,
        dslope_of_ne f hne, slope_def_field]
    ring
  exact ⟨hgen, hspec_J⟩

example {U : Set ℂ} {f : ℂ → ℂ} (hU : IsOpen U) (h0 : (0 : ℂ) ∈ U)
    (hf : DifferentiableOn ℂ f U) :
    primaryFunDeriv U f jordanBlockFin2 jordanBlockFin2 = dslope f 0 0 • jordanBlockFin2 := by
  have hJ2 : jordanBlockFin2 * jordanBlockFin2 = 0 := by
    simpa [sq] using jordanBlockFin2_sq
  rw [primaryFunDeriv_jordanBlockFin2 hU h0 hf jordanBlockFin2, hJ2, add_zero, smul_zero,
    Matrix.zero_mul, smul_zero, add_zero, add_zero]

example :
    let E₁₀ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 1 else 0
    primaryFunDeriv Set.univ Complex.exp jordanBlockFin2 E₁₀ 0 1 = 1 / 6 ∧
      primaryFunDeriv Set.univ Complex.exp jordanBlockFin2 E₁₀ 0 1 ≠ 0 := by
  intro E₁₀
  have hit : ∀ k : ℕ, iteratedDeriv k Complex.exp 0 = 1 := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [iteratedDeriv_succ', Complex.deriv_exp]; exact ih
  have hval := congrFun (congrFun
    (primaryFunDeriv_jordanBlockFin2 isOpen_univ (Set.mem_univ 0)
      Complex.differentiable_exp.differentiableOn E₁₀) 0) 1
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, dslope_same, Complex.deriv_exp,
    Complex.exp_zero, hit 2, hit 3] at hval
  have hE01 : E₁₀ 0 1 = 0 := by simp [E₁₀]
  have hJH : (jordanBlockFin2 * E₁₀) 0 1 + (E₁₀ * jordanBlockFin2) 0 1 = 0 := by
    simp [E₁₀, jordanBlockFin2, Matrix.mul_apply]
  have hJHJ : (jordanBlockFin2 * E₁₀ * jordanBlockFin2) 0 1 = 1 := by
    simp [E₁₀, jordanBlockFin2, Matrix.mul_apply, Fin.sum_univ_two]
  rw [hE01, hJH, hJHJ, mul_zero, mul_zero, mul_one, zero_add, zero_add] at hval
  exact ⟨hval, by rw [hval]; norm_num⟩

end Witnesses

end PaperLib.Matrix

end
