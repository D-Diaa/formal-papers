module

public import PaperLib.Analysis.PDE.PrimitiveEquations.PeriodicRegularized

import TauCeti.Analysis.ODE.Gronwall
import TauCeti.Analysis.Sobolev.WeakDeriv.GelfandTriple
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval

/-!
# $\mu$-Independent Cauchy Estimate and Modal Limit Extraction

Unified Hilbert-space Bochner-integral energy identity, $H^2 \to H^1$ convection operator
`convH1OfW`/`convOddH1OfW`, $\mu$-independent $H^1 \cap L^2(\nabla_d H^1)$ Cauchy estimate for
$\mu$-regularized parabolic solutions, Fatou/MCT helper `lintegral_tsum_ennreal_le_of_tendsto`,
and modal extraction of the limit $w_0 \in L^\infty(0, T; H^2_{\mathrm{odd}})$ and its diffusive
derivatives $d_1, d_2 \in L^2(0, T; H^2)$ along $\mu_j = 1 / (j + 1)$.
-/

@[expose] public section

noncomputable section

namespace TauCeti.PDE

open PaperLib.Analysis.PrimitiveEquations PaperLib.Analysis.PDE.PrimitiveEquations
open Filter MeasureTheory Set Topology
open scoped ComplexConjugate ENNReal RealInnerProductSpace

/-! ### 1. Hilbert energy identity and $H^2 \to H^1$ convection estimates -/

section HilbertEnergyAndConvW

/-- Continuity on $[0, T]$ of a Hilbert-valued function given by a Bochner primitive. -/
theorem continuousOn_of_intervalIntegral_eq {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {T : ℝ} (hT : 0 ≤ T) {z dtZ : ℝ → H}
    (hdt_int : IntegrableOn dtZ (Ioo 0 T) volume)
    (hz_int : ∀ t ∈ Icc 0 T, z t - z 0 = ∫ r in (0 : ℝ)..t, dtZ r) :
    ContinuousOn z (Icc 0 T) := by
  have hii : IntervalIntegrable dtZ volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hT).2 hdt_int
  have hp : ContinuousOn (fun t ↦ ∫ r in (0 : ℝ)..t, dtZ r) (Icc 0 T) := by
    rw [← uIcc_of_le hT]
    exact intervalIntegral.continuousOn_primitive_interval' hii left_mem_uIcc
  exact ((continuousOn_const (c := z 0)).add hp).congr fun t ht ↦ by
    dsimp only [Pi.add_apply]
    rw [← hz_int t ht]; abel

/-- Unified Hilbert-space energy identity for a Bochner primitive with $L^2(0, T; H)$ derivative:
$\|z(t)\|^2 - \|z(0)\|^2 = 2 \int_0^t \langle z'(r), z(r) \rangle\,dr$ for all $t \in [0, T]$. -/
theorem norm_sq_sub_norm_sq_eq_two_mul_integral_inner {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {T : ℝ} (hT : 0 ≤ T) {z dtZ : ℝ → H}
    (hdt_lp : MemLp dtZ 2 (volume.restrict (Ioo 0 T)))
    (hz_int : ∀ t ∈ Icc 0 T, z t - z 0 = ∫ r in (0 : ℝ)..t, dtZ r) :
    ∀ t ∈ Icc 0 T,
      ‖z t‖ ^ 2 - ‖z 0‖ ^ 2 = 2 * ∫ r in (0 : ℝ)..t, ⟪dtZ r, z r⟫ := by
  have hfin : IsFiniteMeasure (volume.restrict (Ioo 0 T)) :=
    isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
  have hdt_int : IntegrableOn dtZ (Ioo 0 T) volume := hdt_lp.integrable one_le_two
  have hz_cont : ContinuousOn z (Icc 0 T) := continuousOn_of_intervalIntegral_eq hT hdt_int hz_int
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hz_cont
  have hz_lp : MemLp z 2 (volume.restrict (Ioo 0 T)) :=
    MemLp.of_bound
      ((hz_cont.aestronglyMeasurable measurableSet_Icc).mono_measure
        (Measure.restrict_mono Ioo_subset_Icc_self le_rfl))
      M ((ae_restrict_mem measurableSet_Ioo).mono fun r hr ↦ hM r (Ioo_subset_Icc_self hr))
  let ι : H →L[ℝ] H := ContinuousLinearMap.id ℝ H
  have hwd_z : HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩ z dtZ 1 := by
    have h1 := (TauCeti.hasWeakLineDerivOn_const (z 0)).add
      (TauCeti.hasWeakLineDerivOn_intervalIntegral_left hdt_int)
    refine (h1.congr_ae ?_).congr_ae_deriv (EventuallyEq.of_eq (zero_add dtZ))
    refine (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun r hr ↦ ?_)
    dsimp only [Pi.add_apply]
    rw [← hz_int r (Ioo_subset_Icc_self hr)]
    abel
  have hwd_dual : HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩
      (fun r ↦ ι.gelfandDual (ι (z r))) (fun r ↦ ι.gelfandDual (dtZ r)) 1 :=
    hwd_z.clm_comp ι.gelfandDual
  have hdt_dual : MemLp (fun r ↦ ι.gelfandDual (dtZ r)) 2 (volume.restrict (Ioo 0 T)) :=
    ι.gelfandDual.comp_memLp' hdt_lp
  intro t ht
  have hid := hwd_dual.norm_sq_sub_norm_sq_eq_of_gelfandDual hz_lp hdt_dual hz_cont
    Filter.EventuallyEq.rfl ⟨le_rfl, hT⟩ ht
  simpa only [ι, ContinuousLinearMap.gelfandDual_apply, ContinuousLinearMap.id_apply] using hid

/-- Modal convection operator $w \mapsto (\mathbf{v} \cdot \nabla) w$ acting directly from $H^2$ to
$H^1$. -/
def convH1OfW (L₁ L₂ h : ℝ) (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    (vel : Fin 3 → PerH) (w : PerH) : PerH :=
  ∑ j : Fin 3, mulH2H1 L₁ L₂ h hL₁ hL₂ hh (vel j) (derivMode L₁ L₂ h j w)

theorem convH1OfW_def {L₁ L₂ h : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    (vel : Fin 3 → PerH) (w : PerH) :
    convH1OfW L₁ L₂ h hL₁ hL₂ hh vel w =
      ∑ j : Fin 3, mulH2H1 L₁ L₂ h hL₁ hL₂ hh (vel j) (derivMode L₁ L₂ h j w) := rfl

/-- Parity-preserving modal convection operator on `PerOddH` acting directly from $H^2$ to $H^1$. -/
def convOddH1OfW (L₁ L₂ h : ℝ) (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    (u0 u1 : PerEvenH) (u2 : PerOddH) (w : PerOddH) : PerOddH :=
  ⟨(convH1OfW L₁ L₂ h hL₁ hL₂ hh
      (velVec L₁ L₂ h (perEvenToPerH u0) (perEvenToPerH u1) (perOddToPerH u2))
      (perOddToPerH w)).1, by
    have hef (m n : ℕ) (k : Fin 3 → ℤ) :
        embedFactor L₁ L₂ h m n (flipZ k) = embedFactor L₁ L₂ h m n k := by
      simp only [embedFactor_def, sobolevWeight_flipZ]
    have h0 : (mulH2H1 L₁ L₂ h hL₁ hL₂ hh
        (perEvenToPerH ⟨(embedPerH L₁ L₂ h (by omega : 2 ≤ 3) (perEvenToPerH u0)).1,
          (embedPerH L₁ L₂ h (by omega : 2 ≤ 3) (perEvenToPerH u0)).2, fun k ↦ by
            rw [embedPerH_apply_coeff, embedPerH_apply_coeff, hef,
              perEvenToPerH_val, u0.2.2 k]⟩)
        (perOddToPerH (derivModeOddHoriz L₁ L₂ h 0 w))).1 ∈ perOddHSubmodule :=
      mulH2H1_mem_perOdd_of_even_odd hL₁ hL₂ hh _ _
    have h1 : (mulH2H1 L₁ L₂ h hL₁ hL₂ hh
        (perEvenToPerH ⟨(embedPerH L₁ L₂ h (by omega : 2 ≤ 3) (perEvenToPerH u1)).1,
          (embedPerH L₁ L₂ h (by omega : 2 ≤ 3) (perEvenToPerH u1)).2, fun k ↦ by
            rw [embedPerH_apply_coeff, embedPerH_apply_coeff, hef,
              perEvenToPerH_val, u1.2.2 k]⟩)
        (perOddToPerH (derivModeOddHoriz L₁ L₂ h 1 w))).1 ∈ perOddHSubmodule :=
      mulH2H1_mem_perOdd_of_even_odd hL₁ hL₂ hh _ _
    have h2 : (mulH2H1 L₁ L₂ h hL₁ hL₂ hh (perOddToPerH u2)
        (perEvenToPerH ⟨(derivMode L₁ L₂ h 2 (perOddToPerH w)).1,
          derivMode_mem_perEven_of_odd L₁ L₂ h w⟩)).1 ∈ perOddHSubmodule :=
      mulH2H1_mem_perOdd_of_odd_even hL₁ hL₂ hh _ _
    have hsum := perOddHSubmodule.add_mem (perOddHSubmodule.add_mem h0 h1) h2
    have heq : (convH1OfW L₁ L₂ h hL₁ hL₂ hh
        (velVec L₁ L₂ h (perEvenToPerH u0) (perEvenToPerH u1) (perOddToPerH u2))
        (perOddToPerH w)).1 =
      (mulH2H1 L₁ L₂ h hL₁ hL₂ hh
          (embedPerH L₁ L₂ h (by omega : 2 ≤ 3) (perEvenToPerH u0))
          (derivMode L₁ L₂ h 0 (perOddToPerH w))).1 +
      (mulH2H1 L₁ L₂ h hL₁ hL₂ hh
          (embedPerH L₁ L₂ h (by omega : 2 ≤ 3) (perEvenToPerH u1))
          (derivMode L₁ L₂ h 1 (perOddToPerH w))).1 +
      (mulH2H1 L₁ L₂ h hL₁ hL₂ hh (perOddToPerH u2)
          (derivMode L₁ L₂ h 2 (perOddToPerH w))).1 := by
      simp only [convH1OfW, Fin.sum_univ_three, velVec_zero, velVec_one, velVec_two,
        Submodule.coe_add]
    rw [heq]; exact hsum⟩

@[simp] theorem perOddToPerH_convOddH1OfW {L₁ L₂ h : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (hh : 0 < h) (u0 u1 : PerEvenH) (u2 w : PerOddH) :
    perOddToPerH (convOddH1OfW L₁ L₂ h hL₁ hL₂ hh u0 u1 u2 w) =
      convH1OfW L₁ L₂ h hL₁ hL₂ hh
        (velVec L₁ L₂ h (perEvenToPerH u0) (perEvenToPerH u1) (perOddToPerH u2))
        (perOddToPerH w) := rfl

theorem convH1_eq_convH1OfW {L₁ L₂ h : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    (vel : Fin 3 → PerH) (u : PerH) :
    convH1 L₁ L₂ h hL₁ hL₂ hh vel u =
      convH1OfW L₁ L₂ h hL₁ hL₂ hh vel (embedPerH L₁ L₂ h (by omega : 2 ≤ 3) u) := by
  simp only [convH1_def, convH1OfW]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [derivMode_comm_embedPerH L₁ L₂ h j (by omega : 1 ≤ 2) u]

theorem convOddH1_eq_convOddH1OfW {L₁ L₂ h : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (hh : 0 < h) (u0 u1 : PerEvenH) (u2 u : PerOddH) :
    convOddH1 L₁ L₂ h hL₁ hL₂ hh u0 u1 u2 u =
      convOddH1OfW L₁ L₂ h hL₁ hL₂ hh u0 u1 u2
        (embedPerOdd L₁ L₂ h (by omega : 2 ≤ 3) u) := by
  apply perOddToPerH.injective
  rw [perOddToPerH_convOddH1, perOddToPerH_convOddH1OfW, perOddToPerH_embedPerOdd]
  exact convH1_eq_convH1OfW hL₁ hL₂ hh _ _

theorem convH1OfW_sub {L₁ L₂ h : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    (vel : Fin 3 → PerH) (w₁ w₂ : PerH) :
    convH1OfW L₁ L₂ h hL₁ hL₂ hh vel (w₁ - w₂) =
      convH1OfW L₁ L₂ h hL₁ hL₂ hh vel w₁ -
        convH1OfW L₁ L₂ h hL₁ hL₂ hh vel w₂ := by
  simp only [convH1OfW, map_sub, Finset.sum_sub_distrib]

theorem convOddH1OfW_sub {L₁ L₂ h : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    (u0 u1 : PerEvenH) (u2 w₁ w₂ : PerOddH) :
    convOddH1OfW L₁ L₂ h hL₁ hL₂ hh u0 u1 u2 (w₁ - w₂) =
      convOddH1OfW L₁ L₂ h hL₁ hL₂ hh u0 u1 u2 w₁ -
        convOddH1OfW L₁ L₂ h hL₁ hL₂ hh u0 u1 u2 w₂ := by
  apply perOddToPerH.injective
  rw [map_sub, perOddToPerH_convOddH1OfW, perOddToPerH_convOddH1OfW, perOddToPerH_convOddH1OfW,
    map_sub]
  exact convH1OfW_sub hL₁ hL₂ hh _ _ _

theorem norm_convH1OfW_le {L₁ L₂ h : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    (vel : Fin 3 → PerH) (w : PerH) :
    ‖convH1OfW L₁ L₂ h hL₁ hL₂ hh vel w‖ ≤
      4 * perSobolevConst L₁ L₂ h * (∑ j : Fin 3, ‖vel j‖) * ‖w‖ := by
  have hCS := (perSobolevConst_pos hL₁ hL₂ hh).le
  calc ‖convH1OfW L₁ L₂ h hL₁ hL₂ hh vel w‖
    _ ≤ ∑ j : Fin 3,
          ‖mulH2H1 L₁ L₂ h hL₁ hL₂ hh (vel j) (derivMode L₁ L₂ h j w)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ j : Fin 3, 4 * perSobolevConst L₁ L₂ h * ‖vel j‖ * ‖w‖ := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        exact (norm_mulH2H1_le hL₁ hL₂ hh _ _).trans
          (mul_le_mul_of_nonneg_left (norm_derivMode_le L₁ L₂ h j w) (by positivity))
    _ = 4 * perSobolevConst L₁ L₂ h * (∑ j : Fin 3, ‖vel j‖) * ‖w‖ := by
        simp_rw [← Finset.sum_mul, ← Finset.mul_sum]

theorem embedPerH_convH1OfW {L₁ L₂ h : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    (vel : Fin 3 → PerH) (w : PerH) :
    embedPerH L₁ L₂ h (Nat.zero_le 1) (convH1OfW L₁ L₂ h hL₁ hL₂ hh vel w) =
      ∑ j : Fin 3, mulH2L2 L₁ L₂ h hL₁ hL₂ hh (vel j)
        (derivMode L₁ L₂ h j (embedPerH L₁ L₂ h (by omega : 1 ≤ 2) w)) := by
  simp only [convH1OfW, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [embedPerH_mulH2H1 hL₁ hL₂ hh, derivMode_comm_embedPerH L₁ L₂ h j (Nat.zero_le 1) w]

theorem norm_embedPerH_convH1OfW_le {L₁ L₂ h : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (hh : 0 < h) (vel : Fin 3 → PerH) (w : PerH) :
    ‖embedPerH L₁ L₂ h (Nat.zero_le 1) (convH1OfW L₁ L₂ h hL₁ hL₂ hh vel w)‖ ≤
      perSobolevConst L₁ L₂ h * (∑ j : Fin 3, ‖vel j‖) *
        ‖embedPerH L₁ L₂ h (by omega : 1 ≤ 2) w‖ := by
  have hCS := (perSobolevConst_pos hL₁ hL₂ hh).le
  rw [embedPerH_convH1OfW hL₁ hL₂ hh]
  calc ‖∑ j : Fin 3, mulH2L2 L₁ L₂ h hL₁ hL₂ hh (vel j)
          (derivMode L₁ L₂ h j (embedPerH L₁ L₂ h (by omega : 1 ≤ 2) w))‖
    _ ≤ ∑ j : Fin 3, ‖mulH2L2 L₁ L₂ h hL₁ hL₂ hh (vel j)
          (derivMode L₁ L₂ h j (embedPerH L₁ L₂ h (by omega : 1 ≤ 2) w))‖ :=
        norm_sum_le _ _
    _ ≤ ∑ j : Fin 3, perSobolevConst L₁ L₂ h * ‖vel j‖ *
          ‖embedPerH L₁ L₂ h (by omega : 1 ≤ 2) w‖ := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        exact (norm_mulH2L2_le hL₁ hL₂ hh _ _).trans
          (mul_le_mul_of_nonneg_left (norm_derivMode_le L₁ L₂ h j _) (by positivity))
    _ = perSobolevConst L₁ L₂ h * (∑ j : Fin 3, ‖vel j‖) *
          ‖embedPerH L₁ L₂ h (by omega : 1 ≤ 2) w‖ := by
        simp_rw [← Finset.sum_mul, ← Finset.mul_sum]

/-- Integration by parts pairing a second modal derivative $\partial_j^2 u \in H^1$ with
$\iota w \in H^1$. -/
theorem inner_lapModeOdd_embedPerOdd (L₁ L₂ h : ℝ) (j : Fin 3) (u w : PerOddH) :
    ⟪lapModeOdd L₁ L₂ h j u, embedPerOdd L₁ L₂ h (by omega : 1 ≤ 2) w⟫ =
      -⟪derivMode L₁ L₂ h j (embedPerH L₁ L₂ h (by omega : 2 ≤ 3) (perOddToPerH u)),
        derivMode L₁ L₂ h j (perOddToPerH w)⟫ := by
  rw [← perOddToPerH.inner_map_map, perOddToPerH_lapModeOdd, perOddToPerH_embedPerOdd,
    inner_derivMode_embedPerH L₁ L₂ h j 1
      (derivMode L₁ L₂ h j (perOddToPerH u)) (perOddToPerH w),
    derivMode_comm_embedPerH L₁ L₂ h j (by omega : 1 ≤ 2) (perOddToPerH u)]

/-- $H^1$ convection commutator bound for a divergence-free velocity tuple `(u0, u1, u2)` with
horizontal $H^3$ components `u0, u1` and vertical $H^2$ component `u2`. -/
theorem abs_inner_convH1OfW_embedPerH_le {L₁ L₂ h : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (hh : 0 < h) {u0 u1 u2 : PerH}
    (hdiv : ∀ k : Fin 3 → ℤ,
      ∑ j : Fin 3, (Complex.I * (freqVec L₁ L₂ h k j : ℂ)) *
        modeCoeff L₁ L₂ h 2 (velVec L₁ L₂ h u0 u1 u2 j) k = 0)
    (dw : PerH) :
    |⟪convH1OfW L₁ L₂ h hL₁ hL₂ hh (velVec L₁ L₂ h u0 u1 u2) dw,
        embedPerH L₁ L₂ h (by omega : 1 ≤ 2) dw⟫| ≤
      3 * perSobolevConst L₁ L₂ h * (‖u0‖ + ‖u1‖) *
        ‖embedPerH L₁ L₂ h (by omega : 1 ≤ 2) dw‖ ^ 2 +
      3 * perSobolevConst L₁ L₂ h * ‖u2‖ * ‖derivMode L₁ L₂ h 2 dw‖ *
        ‖embedPerH L₁ L₂ h (by omega : 1 ≤ 2) dw‖ := by
  let vel := velVec L₁ L₂ h u0 u1 u2
  let zH := embedPerH L₁ L₂ h (by omega : 1 ≤ 2) dw
  let B := mulH1H1 L₁ L₂ h hL₁ hL₂ hh
  have hCS := (perSobolevConst_pos hL₁ hL₂ hh).le
  have hsplit := inner_eq_embed_add_sum_derivMode L₁ L₂ h 0
    (convH1OfW L₁ L₂ h hL₁ hL₂ hh vel dw) zH
  have hzero0 :
      ⟪embedPerH L₁ L₂ h (Nat.zero_le 1) (convH1OfW L₁ L₂ h hL₁ hL₂ hh vel dw),
        embedPerH L₁ L₂ h (Nat.zero_le 1) zH⟫ = 0 := by
    rw [embedPerH_convH1OfW hL₁ hL₂ hh, sum_inner]
    exact sum_inner_mulH2L2_derivMode_self_eq_zero hL₁ hL₂ hh vel hdiv zH
  have hderiv_term (a : Fin 3) :
      ⟪derivMode L₁ L₂ h a (convH1OfW L₁ L₂ h hL₁ hL₂ hh vel dw),
        derivMode L₁ L₂ h a zH⟫ =
      ∑ j : Fin 3, ⟪B (derivMode L₁ L₂ h a (vel j)) (derivMode L₁ L₂ h j dw),
          derivMode L₁ L₂ h a zH⟫ := by
    have hdm : derivMode L₁ L₂ h a (convH1OfW L₁ L₂ h hL₁ hL₂ hh vel dw) =
        (∑ j : Fin 3, B (derivMode L₁ L₂ h a (vel j)) (derivMode L₁ L₂ h j dw)) +
        (∑ j : Fin 3, mulH2L2 L₁ L₂ h hL₁ hL₂ hh (vel j)
            (derivMode L₁ L₂ h j (derivMode L₁ L₂ h a dw))) := by
      simp only [convH1OfW, map_sum, derivMode_mulH2H1 hL₁ hL₂ hh, Finset.sum_add_distrib, B]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [derivMode_comm L₁ L₂ h a j dw]
    rw [hdm, inner_add_left, sum_inner, sum_inner]
    have htop : ∑ j : Fin 3,
        ⟪mulH2L2 L₁ L₂ h hL₁ hL₂ hh (vel j)
            (derivMode L₁ L₂ h j (derivMode L₁ L₂ h a dw)),
          derivMode L₁ L₂ h a zH⟫ = 0 := by
      have hdz : derivMode L₁ L₂ h a zH =
          embedPerH L₁ L₂ h (Nat.zero_le 1) (derivMode L₁ L₂ h a dw) :=
        (derivMode_comm_embedPerH L₁ L₂ h a (Nat.zero_le 1) dw).symm
      rw [hdz]
      exact sum_inner_mulH2L2_derivMode_self_eq_zero hL₁ hL₂ hh vel hdiv
        (derivMode L₁ L₂ h a dw)
    rw [htop, add_zero]
  have hhoriz (a j : Fin 3) (vH3 : PerH)
      (hvel : vel j = embedPerH L₁ L₂ h (by omega : 2 ≤ 3) vH3) :
      |⟪B (derivMode L₁ L₂ h a (vel j)) (derivMode L₁ L₂ h j dw),
          derivMode L₁ L₂ h a zH⟫| ≤
        perSobolevConst L₁ L₂ h * ‖vH3‖ * ‖zH‖ ^ 2 := by
    dsimp only [B]
    rw [hvel, ← derivMode_comm_embedPerH L₁ L₂ h a (by omega : 1 ≤ 2) vH3,
      ← mulH2L2_embedPerH hL₁ hL₂ hh,
      derivMode_comm_embedPerH L₁ L₂ h j (Nat.zero_le 1) dw]
    calc |⟪mulH2L2 L₁ L₂ h hL₁ hL₂ hh
            (derivMode L₁ L₂ h a vH3) (derivMode L₁ L₂ h j zH),
            derivMode L₁ L₂ h a zH⟫|
      _ ≤ ‖mulH2L2 L₁ L₂ h hL₁ hL₂ hh
            (derivMode L₁ L₂ h a vH3) (derivMode L₁ L₂ h j zH)‖ *
            ‖derivMode L₁ L₂ h a zH‖ := abs_real_inner_le_norm _ _
      _ ≤ (perSobolevConst L₁ L₂ h * ‖derivMode L₁ L₂ h a vH3‖ *
            ‖derivMode L₁ L₂ h j zH‖) *
            ‖derivMode L₁ L₂ h a zH‖ :=
          mul_le_mul_of_nonneg_right (norm_mulH2L2_le hL₁ hL₂ hh _ _) (norm_nonneg _)
      _ ≤ (perSobolevConst L₁ L₂ h * ‖vH3‖ * ‖zH‖) * ‖zH‖ := by
          have h1 := norm_derivMode_le L₁ L₂ h a vH3
          have h2 := norm_derivMode_le L₁ L₂ h j zH
          have h3 := norm_derivMode_le L₁ L₂ h a zH
          gcongr
      _ = perSobolevConst L₁ L₂ h * ‖vH3‖ * ‖zH‖ ^ 2 := by ring
  have hvert (a : Fin 3) :
      |⟪B (derivMode L₁ L₂ h a (vel 2)) (derivMode L₁ L₂ h 2 dw),
          derivMode L₁ L₂ h a zH⟫| ≤
        perSobolevConst L₁ L₂ h * ‖u2‖ * ‖derivMode L₁ L₂ h 2 dw‖ * ‖zH‖ := by
    have hv2 : vel 2 = u2 := rfl
    rw [hv2]
    calc |⟪B (derivMode L₁ L₂ h a u2) (derivMode L₁ L₂ h 2 dw),
            derivMode L₁ L₂ h a zH⟫|
      _ ≤ ‖B (derivMode L₁ L₂ h a u2) (derivMode L₁ L₂ h 2 dw)‖ *
            ‖derivMode L₁ L₂ h a zH‖ := abs_real_inner_le_norm _ _
      _ ≤ (perSobolevConst L₁ L₂ h * ‖derivMode L₁ L₂ h a u2‖ *
            ‖derivMode L₁ L₂ h 2 dw‖) *
            ‖derivMode L₁ L₂ h a zH‖ :=
          mul_le_mul_of_nonneg_right (norm_mulH1H1_le hL₁ hL₂ hh _ _) (norm_nonneg _)
      _ ≤ (perSobolevConst L₁ L₂ h * ‖u2‖ *
            ‖derivMode L₁ L₂ h 2 dw‖) * ‖zH‖ := by
          have h1 := norm_derivMode_le L₁ L₂ h a u2
          have h2 := norm_derivMode_le L₁ L₂ h a zH
          gcongr
  have hrow (a : Fin 3) :
      |⟪derivMode L₁ L₂ h a (convH1OfW L₁ L₂ h hL₁ hL₂ hh vel dw),
          derivMode L₁ L₂ h a zH⟫| ≤
        perSobolevConst L₁ L₂ h * (‖u0‖ + ‖u1‖) * ‖zH‖ ^ 2 +
          perSobolevConst L₁ L₂ h * ‖u2‖ * ‖derivMode L₁ L₂ h 2 dw‖ * ‖zH‖ := by
    rw [hderiv_term a, Fin.sum_univ_three]
    have h0 := hhoriz a 0 u0 rfl
    have h1 := hhoriz a 1 u1 rfl
    have h2 := hvert a
    let t0 :=
      ⟪B (derivMode L₁ L₂ h a (vel 0)) (derivMode L₁ L₂ h 0 dw),
        derivMode L₁ L₂ h a zH⟫
    let t1 :=
      ⟪B (derivMode L₁ L₂ h a (vel 1)) (derivMode L₁ L₂ h 1 dw),
        derivMode L₁ L₂ h a zH⟫
    let t2 :=
      ⟪B (derivMode L₁ L₂ h a (vel 2)) (derivMode L₁ L₂ h 2 dw),
        derivMode L₁ L₂ h a zH⟫
    have ha1 := abs_add_le (t0 + t1) t2
    have ha2 := abs_add_le t0 t1
    change |t0 + t1 + t2| ≤ _
    linarith
  rw [hsplit, hzero0, zero_add]
  calc |∑ a : Fin 3, ⟪derivMode L₁ L₂ h a (convH1OfW L₁ L₂ h hL₁ hL₂ hh vel dw),
          derivMode L₁ L₂ h a zH⟫|
    _ ≤ ∑ a : Fin 3, |⟪derivMode L₁ L₂ h a (convH1OfW L₁ L₂ h hL₁ hL₂ hh vel dw),
          derivMode L₁ L₂ h a zH⟫| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _a : Fin 3, (perSobolevConst L₁ L₂ h * (‖u0‖ + ‖u1‖) * ‖zH‖ ^ 2 +
          perSobolevConst L₁ L₂ h * ‖u2‖ * ‖derivMode L₁ L₂ h 2 dw‖ * ‖zH‖) :=
        Finset.sum_le_sum fun a _ ↦ hrow a
    _ = 3 * perSobolevConst L₁ L₂ h * (‖u0‖ + ‖u1‖) * ‖zH‖ ^ 2 +
          3 * perSobolevConst L₁ L₂ h * ‖u2‖ *
            ‖derivMode L₁ L₂ h 2 dw‖ * ‖zH‖ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast; ring

end HilbertEnergyAndConvW

/-! ### 2. $\mu$-independent $H^1 \cap L^2(\nabla_d H^1)$ Cauchy estimate -/

section CauchyEstimate

variable {ν₁ ν₂ ν₃ γ L₁ L₂ h : ℝ}
  {uh₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)}
  {u3₀ : EuclideanSpace ℝ (Fin 3) → ℝ}
  {uh dtUh : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)}
  {u3 ps : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}

/-- **$\mu$-independent $H^1 \cap L^2(\nabla_d H^1)$ Cauchy estimate**:
$\|z(t)\|_{H^1}^2 + \int_0^t (2 K_2 \|\partial_2 w\|_{H^2}^2 + K_3 \|\partial_3 w\|_{H^2}^2)
\le K_c (\sqrt{\mu_1} + \sqrt{\mu_2})$
for any pair of $\mu$-regularized modal solutions. -/
theorem muRegModalSol_h1_cauchy
    (hinit : IsAdmissiblePeriodicVelocityInit L₁ L₂ h uh₀ u3₀)
    (hV : IsPeriodicPEVelocityStrongSolution ν₁ ν₂ ν₃ γ L₁ L₂ h uh₀ uh dtUh u3 ps)
    {K₂ K₃ T : ℝ} (hK₂ : 0 < K₂) (hK₃ : 0 < K₃) (hT : 0 < T)
    {c₀ s : EuclideanSpace ℝ (Fin 3) → ℝ}
    {hc₀ : MemPeriodicDomainHk L₁ L₂ h 2 c₀} {hc₀_per : IsBoxPeriodic L₁ L₂ h c₀}
    {hc₀_odd : IsOddInZ c₀} {hs : MemPeriodicDomainHk L₁ L₂ h 2 s}
    {hs_per : IsBoxPeriodic L₁ L₂ h s} {hs_odd : IsOddInZ s} :
    ∃ K_c : ℝ, 0 ≤ K_c ∧
      ∀ {μ₁ μ₂ : ℝ}, 0 < μ₁ → 0 < μ₂ →
        ∀ (sol₁ : MuRegModalSol hinit hV K₂ K₃ μ₁ T c₀ s
            hc₀ hc₀_per hc₀_odd hs hs_per hs_odd)
          (sol₂ : MuRegModalSol hinit hV K₂ K₃ μ₂ T c₀ s
            hc₀ hc₀_per hc₀_odd hs hs_per hs_odd),
          (∀ t ∈ Icc 0 T,
            ‖embedPerOdd L₁ L₂ h (by omega : 1 ≤ 2) (sol₁.w t - sol₂.w t)‖ ^ 2 ≤
              K_c * (Real.sqrt μ₁ + Real.sqrt μ₂)) ∧
          ∫ r in Ioo 0 T,
            (2 * K₂ * ‖derivModeOdd L₁ L₂ h 1 (sol₁.w r - sol₂.w r)‖ ^ 2 +
              K₃ * ‖derivModeOdd L₁ L₂ h 2 (sol₁.w r - sol₂.w r)‖ ^ 2) ≤
            K_c * (Real.sqrt μ₁ + Real.sqrt μ₂) := by
  obtain ⟨Mh, M3, hMh_nn, hM3_nn, hMh, hM3⟩ := exists_uniform_velHat_bounds hinit hV
  obtain ⟨C₀, C₁, hC₀, hC₁, hbounds⟩ :=
    exists_muRegModalSol_energy_bounds hinit hV hK₂ hK₃ hT hc₀ hc₀_per hc₀_odd hs hs_per hs_odd
  have hCS_nn := (perSobolevConst_pos hinit.1 hinit.2.1 hinit.2.2.1).le
  let γc : ℝ := 12 * perSobolevConst L₁ L₂ h * Mh +
    (3 * perSobolevConst L₁ L₂ h * M3) ^ 2 / K₃
  have hγc_nn : 0 ≤ γc := by positivity
  let A₀ : ℝ := C₁ + 4 * T * C₀
  have hA₀_nn : 0 ≤ A₀ := by positivity
  let K_c : ℝ := A₀ * (1 + (1 + γc * T) * Real.exp (γc * T))
  have hKc_nn : 0 ≤ K_c := by positivity
  refine ⟨K_c, hKc_nn, fun {μ₁ μ₂} hμ₁ hμ₂ sol₁ sol₂ ↦ ?_⟩
  have ⟨hw1_bound, hdiff1_bound⟩ := hbounds hμ₁ sol₁
  have ⟨hw2_bound, hdiff2_bound⟩ := hbounds hμ₂ sol₂
  let dw : ℝ → PerOddH := fun r ↦ sol₁.w r - sol₂.w r
  let z : ℝ → PerOddH := fun r ↦ embedPerOdd L₁ L₂ h (by omega : 1 ≤ 2) (dw r)
  let dtZ : ℝ → PerOddH := fun r ↦ sol₁.dtCHat r - sol₂.dtCHat r
  have hz_zero : z 0 = 0 := by
    simp only [z, dw, sol₁.w_zero, sol₂.w_zero, sub_self, map_zero]
  have hdtZ_lp : MemLp dtZ 2 (volume.restrict (Ioo 0 T)) :=
    sol₁.dtCHat_memLp.sub sol₂.dtCHat_memLp
  have hz_int : ∀ t ∈ Icc 0 T, z t - z 0 = ∫ r in (0 : ℝ)..t, dtZ r := by
    intro t ht
    have hfin : IsFiniteMeasure (volume.restrict (Ioo 0 T)) :=
      isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
    have hi1 : IntervalIntegrable sol₁.dtCHat volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1).2
        (IntegrableOn.mono_set (sol₁.dtCHat_memLp.integrable one_le_two)
          (Ioo_subset_Ioo_right ht.2))
    have hi2 : IntervalIntegrable sol₂.dtCHat volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1).2
        (IntegrableOn.mono_set (sol₂.dtCHat_memLp.integrable one_le_two)
          (Ioo_subset_Ioo_right ht.2))
    rw [intervalIntegral.integral_sub hi1 hi2, ← sol₁.modal_integral t ht,
      ← sol₂.modal_integral t ht]
    simp only [z, dw, map_sub]
    abel
  have hcont_dw : ContinuousOn dw (Icc 0 T) := sol₁.w_cont.sub sol₂.w_cont
  have hcont_z : ContinuousOn z (Icc 0 T) :=
    (embedPerOdd L₁ L₂ h (by omega : 1 ≤ 2)).continuous.comp_continuousOn hcont_dw
  have hen := norm_sq_sub_norm_sq_eq_two_mul_integral_inner hT.le hdtZ_lp hz_int
  have hpt : ∀ᵐ r ∂volume.restrict (Ioo 0 T),
      2 * ⟪dtZ r, z r⟫ +
        (2 * K₂ * ‖derivModeOdd L₁ L₂ h 1 (dw r)‖ ^ 2 +
          K₃ * ‖derivModeOdd L₁ L₂ h 2 (dw r)‖ ^ 2) ≤
      γc * ‖z r‖ ^ 2 +
        Real.sqrt μ₁ * (μ₁ * ‖derivModeOdd L₁ L₂ h 0 (sol₁.u r)‖ ^ 2 + 4 * C₀) +
        Real.sqrt μ₂ *
          (μ₂ * ‖derivModeOdd L₁ L₂ h 0 (sol₂.u r)‖ ^ 2 + 4 * C₀) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, sol₁.u_ae_eq_w, sol₂.u_ae_eq_w]
      with r hr hu1 hu2
    have hdt_eq : dtZ r =
        -convOddH1OfW L₁ L₂ h hinit.1 hinit.2.1 hinit.2.2.1
            (velUhHat hinit hV r 0) (velUhHat hinit hV r 1) (velU3Hat hinit hV r) (dw r) +
          μ₁ • lapModeOdd L₁ L₂ h 0 (sol₁.u r) -
          μ₂ • lapModeOdd L₁ L₂ h 0 (sol₂.u r) +
          K₂ • lapModeOdd L₁ L₂ h 1 (sol₁.u r - sol₂.u r) +
          K₃ • lapModeOdd L₁ L₂ h 2 (sol₁.u r - sol₂.u r) := by
      dsimp only [dtZ]
      rw [sol₁.dtCHat_eq r, sol₂.dtCHat_eq r, muRegDtCHat_def, muRegDtCHat_def,
        convOddH1_eq_convOddH1OfW, convOddH1_eq_convOddH1OfW, hu1, hu2,
        convOddH1OfW_sub, map_sub, map_sub, smul_sub, smul_sub]
      abel
    have hu_sub :
        embedPerH L₁ L₂ h (by omega : 2 ≤ 3) (perOddToPerH (sol₁.u r - sol₂.u r)) =
          perOddToPerH (dw r) := by
      rw [map_sub, map_sub, ← perOddToPerH_embedPerOdd, ← perOddToPerH_embedPerOdd, hu1, hu2,
        ← map_sub]
    have hlap1 : ⟪lapModeOdd L₁ L₂ h 1 (sol₁.u r - sol₂.u r), z r⟫ =
        -‖derivModeOdd L₁ L₂ h 1 (dw r)‖ ^ 2 := by
      rw [inner_lapModeOdd_embedPerOdd, hu_sub, real_inner_self_eq_norm_sq, derivModeOdd_apply]
    have hlap2 : ⟪lapModeOdd L₁ L₂ h 2 (sol₁.u r - sol₂.u r), z r⟫ =
        -‖derivModeOdd L₁ L₂ h 2 (dw r)‖ ^ 2 := by
      rw [inner_lapModeOdd_embedPerOdd, hu_sub, real_inner_self_eq_norm_sq, derivModeOdd_apply]
    have hdw_sq : ‖dw r‖ ^ 2 ≤ 4 * C₀ := by
      have h1 : ‖sol₁.w r‖ ^ 2 ≤ C₀ := hw1_bound r (Ioo_subset_Icc_self hr)
      have h2 : ‖sol₂.w r‖ ^ 2 ≤ C₀ := hw2_bound r (Ioo_subset_Icc_self hr)
      have htri : ‖dw r‖ ≤ ‖sol₁.w r‖ + ‖sol₂.w r‖ := norm_sub_le _ _
      nlinarith only [h1, h2, htri,
        sq_nonneg (‖sol₁.w r‖ - ‖sol₂.w r‖), norm_nonneg (dw r)]
    have hmu_term : ∀ {μ : ℝ}, 0 < μ → ∀ (u : PerOddH),
        2 * |μ * ⟪lapModeOdd L₁ L₂ h 0 u, z r⟫| ≤
          Real.sqrt μ * (μ * ‖derivModeOdd L₁ L₂ h 0 u‖ ^ 2 + 4 * C₀) := by
      intro μ hμ u
      rw [abs_mul, abs_of_pos hμ, inner_lapModeOdd_embedPerOdd, abs_neg]
      let u0 := derivMode L₁ L₂ h 0
        (embedPerH L₁ L₂ h (by omega : 2 ≤ 3) (perOddToPerH u))
      have hcs : |⟪u0, derivMode L₁ L₂ h 0 (perOddToPerH (dw r))⟫| ≤
          ‖derivModeOdd L₁ L₂ h 0 u‖ * ‖dw r‖ := by
        refine (abs_real_inner_le_norm _ _).trans ?_
        have ha : ‖u0‖ ≤ ‖derivModeOdd L₁ L₂ h 0 u‖ := by
          dsimp only [u0]
          rw [← derivMode_comm_embedPerH L₁ L₂ h 0 (by omega : 1 ≤ 2), derivModeOdd_apply]
          exact norm_embedPerH_le L₁ L₂ h (by omega : 1 ≤ 2) _
        have hb : ‖derivMode L₁ L₂ h 0 (perOddToPerH (dw r))‖ ≤ ‖dw r‖ :=
          (norm_derivMode_le L₁ L₂ h 0 _).trans (by rw [perOddToPerH.norm_map])
        exact mul_le_mul ha hb (norm_nonneg _) (norm_nonneg _)
      have hsq : Real.sqrt μ * Real.sqrt μ = μ := Real.mul_self_sqrt hμ.le
      have hrt_nn : 0 ≤ Real.sqrt μ := Real.sqrt_nonneg μ
      let a := ‖derivModeOdd L₁ L₂ h 0 u‖
      have hstep :
          2 * (μ * (a * ‖dw r‖)) ≤ Real.sqrt μ * (μ * a ^ 2 + ‖dw r‖ ^ 2) := by
        have hdiff : Real.sqrt μ * (μ * a ^ 2 + ‖dw r‖ ^ 2) - 2 * (μ * (a * ‖dw r‖)) =
            Real.sqrt μ * (Real.sqrt μ * a - ‖dw r‖) ^ 2 := by
          calc Real.sqrt μ * (μ * a ^ 2 + ‖dw r‖ ^ 2) - 2 * (μ * (a * ‖dw r‖))
            _ = Real.sqrt μ * ((Real.sqrt μ * Real.sqrt μ) * a ^ 2 + ‖dw r‖ ^ 2) -
                  2 * ((Real.sqrt μ * Real.sqrt μ) * (a * ‖dw r‖)) := by rw [hsq]
            _ = Real.sqrt μ * (Real.sqrt μ * a - ‖dw r‖) ^ 2 := by ring
        have hnn : 0 ≤ Real.sqrt μ * (Real.sqrt μ * a - ‖dw r‖) ^ 2 :=
          mul_nonneg hrt_nn (sq_nonneg _)
        linarith only [hdiff, hnn]
      have hmul_cs : 2 * (μ * |⟪u0, derivMode L₁ L₂ h 0 (perOddToPerH (dw r))⟫|) ≤
          2 * (μ * (a * ‖dw r‖)) := by
        have h2μ : 0 ≤ 2 * μ := by linarith only [hμ]
        have := mul_le_mul_of_nonneg_left hcs h2μ
        linarith only [this]
      have hmul_c0 : Real.sqrt μ * (μ * a ^ 2 + ‖dw r‖ ^ 2) ≤
          Real.sqrt μ * (μ * a ^ 2 + 4 * C₀) :=
        mul_le_mul_of_nonneg_left (by linarith only [hdw_sq]) hrt_nn
      linarith only [hmul_cs, hstep, hmul_c0]
    have hdiv : ∀ k : Fin 3 → ℤ,
        ∑ j : Fin 3, (Complex.I * (freqVec L₁ L₂ h k j : ℂ)) *
          modeCoeff L₁ L₂ h 2
            (velVec L₁ L₂ h (perEvenToPerH (velUhHat hinit hV r 0))
              (perEvenToPerH (velUhHat hinit hV r 1)) (perOddToPerH (velU3Hat hinit hV r)) j) k =
          0 := fun k ↦ by
      have h3 := vel3Hat_div_free hinit hV hr.1.le k
      rw [Fin.sum_univ_three] at h3 ⊢
      simpa only [vel3Hat_zero, vel3Hat_one, vel3Hat_two, velVec_zero, velVec_one, velVec_two]
        using h3
    have hconv_raw := abs_inner_convH1OfW_embedPerH_le hinit.1 hinit.2.1 hinit.2.2.1 hdiv
      (perOddToPerH (dw r))
    have hconv : 2 * |⟪convOddH1OfW L₁ L₂ h hinit.1 hinit.2.1 hinit.2.2.1
          (velUhHat hinit hV r 0) (velUhHat hinit hV r 1) (velU3Hat hinit hV r) (dw r), z r⟫| ≤
        K₃ * ‖derivModeOdd L₁ L₂ h 2 (dw r)‖ ^ 2 + γc * ‖z r‖ ^ 2 := by
      rw [← perOddToPerH.inner_map_map, perOddToPerH_convOddH1OfW, perOddToPerH_embedPerOdd]
      have hnorm_z :
          ‖embedPerH L₁ L₂ h (by omega : 1 ≤ 2) (perOddToPerH (dw r))‖ = ‖z r‖ := by
        rw [← perOddToPerH_embedPerOdd, perOddToPerH.norm_map]
      have hnorm_d2 : ‖derivMode L₁ L₂ h 2 (perOddToPerH (dw r))‖ =
          ‖derivModeOdd L₁ L₂ h 2 (dw r)‖ := rfl
      rw [hnorm_z, hnorm_d2, perEvenToPerH.norm_map, perEvenToPerH.norm_map,
        perOddToPerH.norm_map] at hconv_raw
      have hvel_le : ‖velUhHat hinit hV r 0‖ + ‖velUhHat hinit hV r 1‖ ≤ 2 * Mh := by
        linarith only [hMh r 0, hMh r 1]
      have h3_le : ‖velU3Hat hinit hV r‖ ≤ M3 := hM3 r
      let d2 := ‖derivModeOdd L₁ L₂ h 2 (dw r)‖
      have hyoung : 2 * (3 * perSobolevConst L₁ L₂ h * M3 * d2 * ‖z r‖) ≤
          K₃ * d2 ^ 2 + ((3 * perSobolevConst L₁ L₂ h * M3) ^ 2 / K₃) * ‖z r‖ ^ 2 := by
        have hneK : Real.sqrt K₃ ≠ 0 := (Real.sqrt_pos.mpr hK₃).ne'
        have h0 : 0 ≤ (Real.sqrt K₃ * d2 -
            (3 * perSobolevConst L₁ L₂ h * M3 / Real.sqrt K₃) * ‖z r‖) ^ 2 := sq_nonneg _
        have hcross : 2 * (Real.sqrt K₃ * d2) *
            ((3 * perSobolevConst L₁ L₂ h * M3 / Real.sqrt K₃) * ‖z r‖) =
            2 * (3 * perSobolevConst L₁ L₂ h * M3 * d2 * ‖z r‖) := by
          field_simp [hneK]
        have hsq1 : (Real.sqrt K₃ * d2) ^ 2 = K₃ * d2 ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hK₃.le]
        have hsq2 : ((3 * perSobolevConst L₁ L₂ h * M3 / Real.sqrt K₃) * ‖z r‖) ^ 2 =
            ((3 * perSobolevConst L₁ L₂ h * M3) ^ 2 / K₃) * ‖z r‖ ^ 2 := by
          rw [mul_pow, div_pow, Real.sq_sqrt hK₃.le]
        have hexp : (Real.sqrt K₃ * d2 -
              (3 * perSobolevConst L₁ L₂ h * M3 / Real.sqrt K₃) * ‖z r‖) ^ 2 =
            K₃ * d2 ^ 2 + ((3 * perSobolevConst L₁ L₂ h * M3) ^ 2 / K₃) * ‖z r‖ ^ 2 -
              2 * (3 * perSobolevConst L₁ L₂ h * M3 * d2 * ‖z r‖) := by
          rw [sub_sq, hsq1, hsq2, hcross]; ring
        linarith only [h0, hexp]
      have hmul_b :
          3 * perSobolevConst L₁ L₂ h *
              (‖velUhHat hinit hV r 0‖ + ‖velUhHat hinit hV r 1‖) * ‖z r‖ ^ 2 ≤
            3 * perSobolevConst L₁ L₂ h * (2 * Mh) * ‖z r‖ ^ 2 := by
        have hfac : 0 ≤ 3 * perSobolevConst L₁ L₂ h := by linarith only [hCS_nn]
        have h1 := mul_le_mul_of_nonneg_left hvel_le hfac
        exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
      have hmul_c :
          3 * perSobolevConst L₁ L₂ h * ‖velU3Hat hinit hV r‖ * d2 * ‖z r‖ ≤
            3 * perSobolevConst L₁ L₂ h * M3 * d2 * ‖z r‖ := by
        have hfac : 0 ≤ 3 * perSobolevConst L₁ L₂ h := by linarith only [hCS_nn]
        have h1 := mul_le_mul_of_nonneg_left h3_le hfac
        have h2 := mul_le_mul_of_nonneg_right h1 (norm_nonneg (derivModeOdd L₁ L₂ h 2 (dw r)))
        exact mul_le_mul_of_nonneg_right h2 (norm_nonneg (z r))
      have hγ_eq : γc * ‖z r‖ ^ 2 =
          2 * (3 * perSobolevConst L₁ L₂ h * (2 * Mh) * ‖z r‖ ^ 2) +
            ((3 * perSobolevConst L₁ L₂ h * M3) ^ 2 / K₃) * ‖z r‖ ^ 2 := by
        dsimp only [γc]; ring
      linarith only [hconv_raw, hmul_b, hmul_c, hyoung, hγ_eq]
    have hinner : ⟪dtZ r, z r⟫ =
        -⟪convOddH1OfW L₁ L₂ h hinit.1 hinit.2.1 hinit.2.2.1
            (velUhHat hinit hV r 0) (velUhHat hinit hV r 1) (velU3Hat hinit hV r) (dw r), z r⟫ +
          μ₁ * ⟪lapModeOdd L₁ L₂ h 0 (sol₁.u r), z r⟫ -
          μ₂ * ⟪lapModeOdd L₁ L₂ h 0 (sol₂.u r), z r⟫ -
          K₂ * ‖derivModeOdd L₁ L₂ h 1 (dw r)‖ ^ 2 -
          K₃ * ‖derivModeOdd L₁ L₂ h 2 (dw r)‖ ^ 2 := by
      rw [hdt_eq, inner_add_left, inner_add_left, inner_sub_left, inner_add_left, inner_neg_left,
        inner_smul_left, inner_smul_left, inner_smul_left, inner_smul_left, conj_trivial,
        conj_trivial, conj_trivial, conj_trivial, hlap1, hlap2]
      ring
    have hm1 := hmu_term hμ₁ (sol₁.u r)
    have hm2 := hmu_term hμ₂ (sol₂.u r)
    have ha_c := neg_abs_le ⟪convOddH1OfW L₁ L₂ h hinit.1 hinit.2.1 hinit.2.2.1
      (velUhHat hinit hV r 0) (velUhHat hinit hV r 1) (velU3Hat hinit hV r) (dw r), z r⟫
    have ha_1 := le_abs_self (μ₁ * ⟪lapModeOdd L₁ L₂ h 0 (sol₁.u r), z r⟫)
    have ha_2 := neg_abs_le (μ₂ * ⟪lapModeOdd L₁ L₂ h 0 (sol₂.u r), z r⟫)
    linarith only [hinner, hconv, hm1, hm2, ha_c, ha_1, ha_2]
  -- Integrate the differential inequality on `[0, t]`.
  have hfin : IsFiniteMeasure (volume.restrict (Ioo 0 T)) :=
    isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
  have hz_lp : MemLp z 2 (volume.restrict (Ioo 0 T)) := by
    obtain ⟨Mz, hMz⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_z
    exact MemLp.of_bound
      ((hcont_z.aestronglyMeasurable measurableSet_Icc).mono_measure
        (Measure.restrict_mono Ioo_subset_Icc_self le_rfl))
      Mz ((ae_restrict_mem measurableSet_Ioo).mono fun r hr ↦ hMz r (Ioo_subset_Icc_self hr))
  have hpair_int : IntegrableOn (fun r ↦ 2 * ⟪dtZ r, z r⟫) (Ioo 0 T) volume :=
    (memLp_one_iff_integrable.1
      ((innerSL ℝ (E := PerOddH)).memLp_of_bilin 1 hdtZ_lp hz_lp)).const_mul 2
  have hdiff_int : IntegrableOn (fun r ↦ 2 * K₂ * ‖derivModeOdd L₁ L₂ h 1 (dw r)‖ ^ 2 +
      K₃ * ‖derivModeOdd L₁ L₂ h 2 (dw r)‖ ^ 2) (Ioo 0 T) volume := by
    have hd_cont (j : Fin 3) :
        ContinuousOn (fun r ↦ ‖derivModeOdd L₁ L₂ h j (dw r)‖ ^ 2) (Icc 0 T) :=
      (((derivModeOdd L₁ L₂ h j).continuous.comp_continuousOn hcont_dw).norm).pow 2
    exact (((hd_cont 1).integrableOn_Icc.mono_set Ioo_subset_Icc_self).const_mul (2 * K₂)).add
      (((hd_cont 2).integrableOn_Icc.mono_set Ioo_subset_Icc_self).const_mul K₃)
  have hz2_int : IntegrableOn (fun r ↦ ‖z r‖ ^ 2) (Ioo 0 T) volume :=
    (hcont_z.norm.pow 2).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hmu_int (μ : ℝ) (u : ℝ → PerOddH) (hu : MemLp u 2 (volume.restrict (Ioo 0 T))) :
      IntegrableOn
        (fun r ↦ Real.sqrt μ * (μ * ‖derivModeOdd L₁ L₂ h 0 (u r)‖ ^ 2 + 4 * C₀))
        (Ioo 0 T) volume := by
    have h0 :
        IntegrableOn (fun r ↦ ‖derivModeOdd L₁ L₂ h 0 (u r)‖ ^ 2) (Ioo 0 T) volume :=
      (memLp_two_iff_integrable_sq_norm
        ((derivModeOdd L₁ L₂ h 0).continuous.comp_aestronglyMeasurable
          hu.aestronglyMeasurable)).1 ((derivModeOdd L₁ L₂ h 0).comp_memLp' hu)
    exact ((h0.const_mul μ).add
      (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := 4 * C₀))).const_mul (Real.sqrt μ)
  have hmu_int_bound : ∀ {μ : ℝ}, 0 < μ →
      ∀ (sol : MuRegModalSol hinit hV K₂ K₃ μ T c₀ s
          hc₀ hc₀_per hc₀_odd hs hs_per hs_odd),
        (∫ r in Ioo 0 T,
          (μ * ‖derivModeOdd L₁ L₂ h 0 (sol.u r)‖ ^ 2 +
            K₂ * ‖derivModeOdd L₁ L₂ h 1 (sol.u r)‖ ^ 2 +
            (K₃ / 2) * ‖derivModeOdd L₁ L₂ h 2 (sol.u r)‖ ^ 2) ≤ C₁) →
        ∀ {t : ℝ}, t ∈ Icc 0 T →
      ∫ r in Ioo 0 t,
        Real.sqrt μ * (μ * ‖derivModeOdd L₁ L₂ h 0 (sol.u r)‖ ^ 2 + 4 * C₀) ≤
        A₀ * Real.sqrt μ := by
    intro μ hμ sol hdiff_b t ht
    have hsub : Ioo 0 t ⊆ Ioo 0 T := Ioo_subset_Ioo_right ht.2
    have h0 : IntegrableOn (fun r ↦ μ * ‖derivModeOdd L₁ L₂ h 0 (sol.u r)‖ ^ 2)
        (Ioo 0 T) volume :=
      ((memLp_two_iff_integrable_sq_norm
        ((derivModeOdd L₁ L₂ h 0).continuous.comp_aestronglyMeasurable
          sol.u_memLp.aestronglyMeasurable)).1
        ((derivModeOdd L₁ L₂ h 0).comp_memLp' sol.u_memLp)).const_mul μ
    have hdiff_all : IntegrableOn (fun r ↦ μ * ‖derivModeOdd L₁ L₂ h 0 (sol.u r)‖ ^ 2 +
        K₂ * ‖derivModeOdd L₁ L₂ h 1 (sol.u r)‖ ^ 2 +
        (K₃ / 2) * ‖derivModeOdd L₁ L₂ h 2 (sol.u r)‖ ^ 2) (Ioo 0 T) volume := by
      have hc (j : Fin 3) : IntegrableOn (fun r ↦ ‖derivModeOdd L₁ L₂ h j (sol.u r)‖ ^ 2)
          (Ioo 0 T) volume :=
        (memLp_two_iff_integrable_sq_norm
          ((derivModeOdd L₁ L₂ h j).continuous.comp_aestronglyMeasurable
            sol.u_memLp.aestronglyMeasurable)).1
          ((derivModeOdd L₁ L₂ h j).comp_memLp' sol.u_memLp)
      exact ((hc 0).const_mul μ).add ((hc 1).const_mul K₂) |>.add ((hc 2).const_mul (K₃ / 2))
    have hle1 : ∫ r in Ioo 0 t, μ * ‖derivModeOdd L₁ L₂ h 0 (sol.u r)‖ ^ 2 ≤ C₁ := by
      calc ∫ r in Ioo 0 t, μ * ‖derivModeOdd L₁ L₂ h 0 (sol.u r)‖ ^ 2
        _ ≤ ∫ r in Ioo 0 T, μ * ‖derivModeOdd L₁ L₂ h 0 (sol.u r)‖ ^ 2 :=
            setIntegral_mono_set h0 (Filter.Eventually.of_forall fun _ ↦ by positivity)
              (Filter.Eventually.of_forall fun _ hr ↦ hsub hr)
        _ ≤ ∫ r in Ioo 0 T, (μ * ‖derivModeOdd L₁ L₂ h 0 (sol.u r)‖ ^ 2 +
              K₂ * ‖derivModeOdd L₁ L₂ h 1 (sol.u r)‖ ^ 2 +
              (K₃ / 2) * ‖derivModeOdd L₁ L₂ h 2 (sol.u r)‖ ^ 2) :=
            setIntegral_mono_on h0 hdiff_all measurableSet_Ioo fun r _ ↦ by
              have h1 : 0 ≤ K₂ * ‖derivModeOdd L₁ L₂ h 1 (sol.u r)‖ ^ 2 := by positivity
              have h2 : 0 ≤ (K₃ / 2) * ‖derivModeOdd L₁ L₂ h 2 (sol.u r)‖ ^ 2 := by
                positivity
              linarith
        _ ≤ C₁ := hdiff_b
    have hconst_int : IntegrableOn (fun _ : ℝ ↦ 4 * C₀) (Ioo 0 t) volume :=
      integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := 4 * C₀)
    rw [integral_const_mul, integral_add (h0.mono_set hsub) hconst_int, setIntegral_const,
      smul_eq_mul, Measure.real_def, Real.volume_Ioo,
      ENNReal.toReal_ofReal (sub_nonneg.mpr ht.1), sub_zero]
    have ht_le : t * (4 * C₀) ≤ 4 * T * C₀ := by nlinarith [ht.2, hC₀]
    have hsum_le : (∫ r in Ioo 0 t, μ * ‖derivModeOdd L₁ L₂ h 0 (sol.u r)‖ ^ 2) +
        t * (4 * C₀) ≤ A₀ := by dsimp only [A₀]; linarith
    have hmul := mul_le_mul_of_nonneg_left hsum_le (Real.sqrt_nonneg μ)
    linarith
  let Eμ : ℝ := A₀ * (Real.sqrt μ₁ + Real.sqrt μ₂)
  have hEμ_nn : 0 ≤ Eμ := by positivity
  have henergy_ineq (t : ℝ) (ht : t ∈ Icc 0 T) :
      ‖z t‖ ^ 2 + ∫ r in (0 : ℝ)..t,
          (2 * K₂ * ‖derivModeOdd L₁ L₂ h 1 (dw r)‖ ^ 2 +
            K₃ * ‖derivModeOdd L₁ L₂ h 2 (dw r)‖ ^ 2) ≤
        Eμ + γc * ∫ r in (0 : ℝ)..t, ‖z r‖ ^ 2 := by
    have hid := hen t ht
    rw [hz_zero, norm_zero, zero_pow two_ne_zero, sub_zero] at hid
    have hsub : Ioo 0 t ⊆ Ioo 0 T := Ioo_subset_Ioo_right ht.2
    have hL1 := hpair_int.mono_set hsub
    have hL2 := hdiff_int.mono_set hsub
    have hR0 : IntegrableOn (fun r ↦ γc * ‖z r‖ ^ 2) (Ioo 0 t) volume :=
      IntegrableOn.mono_set (hz2_int.const_mul γc) hsub
    have hR1 := (hmu_int μ₁ sol₁.u sol₁.u_memLp).mono_set hsub
    have hR2 := (hmu_int μ₂ sol₂.u sol₂.u_memLp).mono_set hsub
    have hR01 : IntegrableOn (fun r ↦ γc * ‖z r‖ ^ 2 +
        Real.sqrt μ₁ * (μ₁ * ‖derivModeOdd L₁ L₂ h 0 (sol₁.u r)‖ ^ 2 + 4 * C₀))
        (Ioo 0 t) volume := hR0.add hR1
    have hmono := setIntegral_mono_ae_restrict (hL1.add hL2) (hR01.add hR2)
      (ae_restrict_of_ae_restrict_of_subset hsub hpt)
    simp only [Pi.add_apply] at hmono
    rw [integral_add hL1 hL2, integral_const_mul, integral_add hR01 hR2,
      integral_add hR0 hR1, integral_const_mul] at hmono
    rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    rw [intervalIntegral.integral_of_le ht.1, integral_Ioc_eq_integral_Ioo] at hid
    have hb1 := hmu_int_bound hμ₁ sol₁ hdiff1_bound ht
    have hb2 := hmu_int_bound hμ₂ sol₂ hdiff2_bound ht
    dsimp only [Eμ]
    linarith
  have hz_gronwall : ∀ t ∈ Icc 0 T, ‖z t‖ ^ 2 ≤ Eμ * Real.exp (γc * T) := by
    have hgr := TauCeti.le_mul_exp_of_le_add_mul_integral (φ := fun t ↦ ‖z t‖ ^ 2)
      (a := 0) (b := T) (c := Eμ) (K := γc) (hcont_z.norm.pow 2) hγc_nn fun t ht ↦ by
        have hnn : 0 ≤ ∫ r in (0 : ℝ)..t,
            (2 * K₂ * ‖derivModeOdd L₁ L₂ h 1 (dw r)‖ ^ 2 +
              K₃ * ‖derivModeOdd L₁ L₂ h 2 (dw r)‖ ^ 2) :=
          intervalIntegral.integral_nonneg ht.1 fun r _ ↦ by positivity
        linarith [henergy_ineq t ht]
    intro t ht
    refine (hgr t ht).trans ?_
    have hexp : Real.exp (γc * (t - 0)) ≤ Real.exp (γc * T) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [ht.2]) hγc_nn)
    exact mul_le_mul_of_nonneg_left hexp hEμ_nn
  have hpart1 : ∀ t ∈ Icc 0 T, ‖z t‖ ^ 2 ≤ K_c * (Real.sqrt μ₁ + Real.sqrt μ₂) := by
    intro t ht
    refine (hz_gronwall t ht).trans ?_
    have hfac : Real.exp (γc * T) ≤ 1 + (1 + γc * T) * Real.exp (γc * T) := by
      have : 0 ≤ γc * T * Real.exp (γc * T) := by positivity
      linarith
    dsimp only [K_c, Eμ]
    nlinarith
  have hpart2 : ∫ r in Ioo 0 T,
      (2 * K₂ * ‖derivModeOdd L₁ L₂ h 1 (dw r)‖ ^ 2 +
        K₃ * ‖derivModeOdd L₁ L₂ h 2 (dw r)‖ ^ 2) ≤
      K_c * (Real.sqrt μ₁ + Real.sqrt μ₂) := by
    have hT_ineq := henergy_ineq T ⟨hT.le, le_rfl⟩
    rw [intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_of_le hT.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo] at hT_ineq
    have hz_int_le : ∫ r in Ioo 0 T, ‖z r‖ ^ 2 ≤ T * (Eμ * Real.exp (γc * T)) := by
      calc ∫ r in Ioo 0 T, ‖z r‖ ^ 2
        _ ≤ ∫ _r in Ioo 0 T, (Eμ * Real.exp (γc * T)) :=
            setIntegral_mono_ae_restrict hz2_int
              (integrableOn_const (hs := measure_Ioo_lt_top.ne))
              ((ae_restrict_mem measurableSet_Ioo).mono fun r hr ↦
                hz_gronwall r (Ioo_subset_Icc_self hr))
        _ = T * (Eμ * Real.exp (γc * T)) := by
            rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioo,
              ENNReal.toReal_ofReal (sub_nonneg.mpr hT.le), sub_zero]
    have hwn : 0 ≤ ‖z T‖ ^ 2 := sq_nonneg _
    have hexp_nn : 0 ≤ Eμ * Real.exp (γc * T) := by positivity
    dsimp only [K_c, Eμ]
    nlinarith
  exact ⟨hpart1, hpart2⟩

end CauchyEstimate

/-! ### 3. Regularization sequence, Fatou/MCT helper, and modal limit extraction -/

section ModalLimitExtraction

/-- Canonical positive regularization sequence $\mu_j = 1 / (j + 1) \to 0^+$. -/
def muRegSeq (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1)

@[simp] theorem muRegSeq_apply (j : ℕ) : muRegSeq j = 1 / ((j : ℝ) + 1) := rfl

theorem muRegSeq_pos (j : ℕ) : 0 < muRegSeq j := by
  simp only [muRegSeq]; positivity

theorem tendsto_muRegSeq : Tendsto muRegSeq atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

theorem tendsto_sqrt_muRegSeq :
    Tendsto (fun j : ℕ ↦ Real.sqrt (muRegSeq j)) atTop (𝓝 0) := by
  have h : Tendsto (fun j : ℕ ↦ Real.sqrt (muRegSeq j)) atTop (𝓝 (Real.sqrt 0)) :=
    (Real.continuous_sqrt.tendsto 0).comp tendsto_muRegSeq
  simpa only [Real.sqrt_zero] using h

private lemma symBox_mono : Monotone symBox := by
  intro m n hmn k hk
  rw [mem_symBox_iff] at hk ⊢
  intro j
  have hmnz : (m : ℤ) ≤ (n : ℤ) := Int.ofNat_le.mpr hmn
  exact ⟨by linarith [(hk j).1], by linarith [(hk j).2]⟩

private lemma tsum_ennreal_eq_iSup_symBox (g : (Fin 3 → ℤ) → ℝ≥0∞) :
    ∑' k : Fin 3 → ℤ, g k = ⨆ N : ℕ, ∑ k ∈ symBox N, g k := by
  refine _root_.tsum_eq_iSup_sum' symBox fun s ↦ ?_
  let N : ℕ := s.sup fun k ↦ Finset.univ.sup fun j : Fin 3 ↦ (k j).natAbs
  refine ⟨N, fun k hk ↦ ?_⟩
  rw [mem_symBox_iff]
  intro j
  have hj : (k j).natAbs ≤ N :=
    (Finset.le_sup (f := fun i : Fin 3 ↦ (k i).natAbs) (Finset.mem_univ j)).trans
      (Finset.le_sup (f := fun m ↦ Finset.univ.sup fun i : Fin 3 ↦ (m i).natAbs) hk)
  omega

/-- Reusable Fatou + Monotone Convergence lemma for passing $\ell^2(\mathbb{Z}^3)$-valued
$L^2(0, T)$ energy bounds to a coordinatewise limit along `symBox N`. -/
theorem lintegral_tsum_ennreal_le_of_tendsto {T B : ℝ}
    (BSeq : ℕ → ℝ) (hB_lim : Tendsto BSeq atTop (𝓝 B))
    (fSeq : ℕ → ℝ → (Fin 3 → ℤ) → ℝ) (fLim : ℝ → (Fin 3 → ℤ) → ℝ)
    (hfSeq_meas : ∀ n k, AEMeasurable (fun r ↦ ENNReal.ofReal (fSeq n r k))
      (volume.restrict (Ioo 0 T)))
    (hfLim_meas : ∀ k, AEMeasurable (fun r ↦ ENNReal.ofReal (fLim r k))
      (volume.restrict (Ioo 0 T)))
    (hlim : ∀ᵐ r ∂volume.restrict (Ioo 0 T), ∀ k,
      Tendsto (fun n ↦ fSeq n r k) atTop (𝓝 (fLim r k)))
    (hbound : ∀ n N : ℕ,
      ∫⁻ r in Ioo 0 T, ∑ k ∈ symBox N, ENNReal.ofReal (fSeq n r k) ≤
        ENNReal.ofReal (BSeq n)) :
    ∫⁻ r in Ioo 0 T, (∑' k : Fin 3 → ℤ, ENNReal.ofReal (fLim r k)) ≤
      ENNReal.ofReal B := by
  have hstep (N : ℕ) :
      ∫⁻ r in Ioo 0 T, ∑ k ∈ symBox N, ENNReal.ofReal (fLim r k) ≤ ENNReal.ofReal B := by
    let gSeq : ℕ → ℝ → ℝ≥0∞ :=
      fun n r ↦ ∑ k ∈ symBox N, ENNReal.ofReal (fSeq n r k)
    let gLim : ℝ → ℝ≥0∞ := fun r ↦ ∑ k ∈ symBox N, ENNReal.ofReal (fLim r k)
    have hg_meas (n : ℕ) : AEMeasurable (gSeq n) (volume.restrict (Ioo 0 T)) :=
      Finset.aemeasurable_fun_sum (symBox N) fun k _ ↦ hfSeq_meas n k
    have hg_eq : gLim =ᵐ[volume.restrict (Ioo 0 T)]
        fun r ↦ Filter.liminf (fun n ↦ gSeq n r) atTop := by
      filter_upwards [hlim] with r hr
      have htend : Tendsto (fun n ↦ gSeq n r) atTop (𝓝 (gLim r)) :=
        tendsto_finsetSum (symBox N) fun k _ ↦
          (ENNReal.continuous_ofReal.tendsto (fLim r k)).comp (hr k)
      exact htend.liminf_eq.symm
    calc ∫⁻ r in Ioo 0 T, gLim r
      _ = ∫⁻ r in Ioo 0 T, Filter.liminf (fun n ↦ gSeq n r) atTop :=
          lintegral_congr_ae hg_eq
      _ ≤ Filter.liminf (fun n ↦ ∫⁻ r in Ioo 0 T, gSeq n r) atTop :=
          lintegral_liminf_le' hg_meas
      _ ≤ Filter.liminf (fun n ↦ ENNReal.ofReal (BSeq n)) atTop :=
          Filter.liminf_le_liminf (Eventually.of_forall fun n ↦ hbound n N)
      _ = ENNReal.ofReal B :=
          ((ENNReal.continuous_ofReal.tendsto B).comp hB_lim).liminf_eq
  have htsum_eq : (fun r ↦ ∑' k : Fin 3 → ℤ, ENNReal.ofReal (fLim r k)) =
      fun r ↦ ⨆ N : ℕ, ∑ k ∈ symBox N, ENNReal.ofReal (fLim r k) :=
    funext fun r ↦ tsum_ennreal_eq_iSup_symBox _
  rw [htsum_eq, lintegral_iSup'
    (fun N ↦ Finset.aemeasurable_fun_sum (symBox N) fun k _ ↦ hfLim_meas k)
    (Eventually.of_forall fun r m n hmn ↦ Finset.sum_le_sum_of_subset (symBox_mono hmn))]
  exact iSup_le hstep

theorem derivMode_embedPerH_coeff (L₁ L₂ h : ℝ) (j : Fin 3) (u : PerH)
    (k : Fin 3 → ℤ) :
    (derivMode L₁ L₂ h j u).1 k =
      Complex.I * (freqVec L₁ L₂ h k j : ℂ) *
        (embedPerH L₁ L₂ h (by omega : 2 ≤ 3) u).1 k := by
  rw [derivMode_apply_coeff, embedPerH_apply_coeff, derivFactor_def, embedFactor_succ,
    Real.sqrt_inv]
  simp only [Complex.ofReal_inv, div_eq_mul_inv]
  ring

private lemma summable_of_tsum_ofReal_ne_top {β : Type*} {f : β → ℝ}
    (hf_nn : ∀ b, 0 ≤ f b) (hne : (∑' b, ENNReal.ofReal (f b)) ≠ ⊤) :
    Summable f := by
  have h1 : (∑' b, (Real.toNNReal (f b) : ℝ≥0∞)) ≠ ⊤ := by
    simpa only [ENNReal.ofReal] using hne
  have hs : Summable (fun b ↦ Real.toNNReal (f b)) :=
    ENNReal.tsum_coe_ne_top_iff_summable.mp h1
  have hcoe := NNReal.summable_coe.mpr hs
  exact hcoe.congr fun b ↦ Real.coe_toNNReal (f b) (hf_nn b)

/-- Extraction of the $L^\infty(0, T; H^2_{\mathrm{odd}})$ modal limit `w₀` from the uniform
$H^1$ Cauchy sequence `wSeq` along `muRegSeq`. -/
theorem exists_modal_h2_limit {L₁ L₂ h T C₀ K_c : ℝ}
    (hT : 0 ≤ T) (hKc : 0 ≤ K_c) (c₀Hat : PerOddH)
    (wSeq : ℕ → ℝ → PerOddH)
    (hw_cont : ∀ j, ContinuousOn (wSeq j) (Icc 0 T))
    (hw_zero : ∀ j, wSeq j 0 = c₀Hat)
    (hw_bound : ∀ j, ∀ t ∈ Icc 0 T, ‖wSeq j t‖ ^ 2 ≤ C₀)
    (hcauchy : ∀ j l, ∀ t ∈ Icc 0 T,
      ‖embedPerOdd L₁ L₂ h (by omega : 1 ≤ 2) (wSeq j t - wSeq l t)‖ ^ 2 ≤
        K_c * (Real.sqrt (muRegSeq j) + Real.sqrt (muRegSeq l))) :
    ∃ w₀ : ℝ → PerOddH,
      w₀ 0 = c₀Hat ∧
      (∀ t ∈ Icc 0 T, ‖w₀ t‖ ^ 2 ≤ C₀) ∧
      (∀ j, ∀ t ∈ Icc 0 T,
        ‖embedPerOdd L₁ L₂ h (by omega : 1 ≤ 2) (wSeq j t - w₀ t)‖ ^ 2 ≤
          K_c * Real.sqrt (muRegSeq j)) ∧
      (∀ k : Fin 3 → ℤ, ContinuousOn (fun t ↦ (w₀ t).1 k) (Icc 0 T)) ∧
      (∀ t ∈ Icc 0 T, ∀ k : Fin 3 → ℤ,
        Tendsto (fun j ↦ (wSeq j t).1 k) atTop (𝓝 ((w₀ t).1 k))) := by
  let zSeq : ℕ → ℝ → PerOddH :=
    fun j t ↦ embedPerOdd L₁ L₂ h (by omega : 1 ≤ 2) (wSeq j t)
  have hz_cauchy (t : ℝ) (ht : t ∈ Icc 0 T) : CauchySeq (fun j ↦ zSeq j t) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have htend : Tendsto (fun j : ℕ ↦ 2 * K_c * Real.sqrt (muRegSeq j)) atTop (𝓝 0) := by
      simpa only [mul_zero] using tendsto_sqrt_muRegSeq.const_mul (2 * K_c)
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend (ε ^ 2) (sq_pos_of_pos hε)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hm' : 2 * K_c * Real.sqrt (muRegSeq m) < ε ^ 2 := by
      have := hN m hm
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
      exact this
    have hn' : 2 * K_c * Real.sqrt (muRegSeq n) < ε ^ 2 := by
      have := hN n hn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
      exact this
    have hd : ‖zSeq m t - zSeq n t‖ ^ 2 < ε ^ 2 := by
      have hc := hcauchy m n t ht
      rw [map_sub] at hc
      linarith
    rw [dist_eq_norm]
    nlinarith [norm_nonneg (zSeq m t - zSeq n t), hε]
  let z₀ : ℝ → PerOddH := fun t ↦
    if ht : t ∈ Icc 0 T then Classical.choose (cauchySeq_tendsto_of_complete (hz_cauchy t ht))
    else 0
  have hz_tend (t : ℝ) (ht : t ∈ Icc 0 T) :
      Tendsto (fun j ↦ zSeq j t) atTop (𝓝 (z₀ t)) := by
    simp only [z₀, ht, ↓reduceDIte]
    exact Classical.choose_spec (cauchySeq_tendsto_of_complete (hz_cauchy t ht))
  have hz_rate (j : ℕ) (t : ℝ) (ht : t ∈ Icc 0 T) :
      ‖zSeq j t - z₀ t‖ ^ 2 ≤ K_c * Real.sqrt (muRegSeq j) := by
    have hL : Tendsto (fun l ↦ ‖zSeq j t - zSeq l t‖ ^ 2) atTop
        (𝓝 (‖zSeq j t - z₀ t‖ ^ 2)) :=
      ((tendsto_const_nhds.sub (hz_tend t ht)).norm).pow 2
    have hR : Tendsto (fun l ↦ K_c * (Real.sqrt (muRegSeq j) + Real.sqrt (muRegSeq l))) atTop
        (𝓝 (K_c * Real.sqrt (muRegSeq j))) := by
      simpa only [add_zero] using
        (tendsto_const_nhds.add tendsto_sqrt_muRegSeq).const_mul K_c
    exact le_of_tendsto_of_tendsto' hL hR fun l ↦ by
      have := hcauchy j l t ht; rwa [map_sub] at this
  have hz_cont : ContinuousOn z₀ (Icc 0 T) := by
    rw [Metric.continuousOn_iff]
    intro t ht ε hε
    have htend : Tendsto (fun j : ℕ ↦ K_c * Real.sqrt (muRegSeq j)) atTop (𝓝 0) := by
      simpa only [mul_zero] using tendsto_sqrt_muRegSeq.const_mul K_c
    obtain ⟨j, hj⟩ := Metric.tendsto_atTop.mp htend ((ε / 3) ^ 2) (by positivity)
    have hj' : K_c * Real.sqrt (muRegSeq j) < (ε / 3) ^ 2 := by
      have := hj j le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
      exact this
    have hzj_cont : ContinuousOn (zSeq j) (Icc 0 T) :=
      (embedPerOdd L₁ L₂ h (by omega : 1 ≤ 2)).continuous.comp_continuousOn (hw_cont j)
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousOn_iff.mp hzj_cont t ht (ε / 3) (by positivity)
    refine ⟨δ, hδ, fun s hs hst ↦ ?_⟩
    have h1 : dist (z₀ s) (zSeq j s) < ε / 3 := by
      rw [dist_comm, dist_eq_norm]
      have hsq : ‖zSeq j s - z₀ s‖ ^ 2 < (ε / 3) ^ 2 := (hz_rate j s hs).trans_lt hj'
      nlinarith [norm_nonneg (zSeq j s - z₀ s), hε]
    have h2 : dist (zSeq j s) (zSeq j t) < ε / 3 := hball s hs hst
    have h3 : dist (zSeq j t) (z₀ t) < ε / 3 := by
      rw [dist_eq_norm]
      have hsq : ‖zSeq j t - z₀ t‖ ^ 2 < (ε / 3) ^ 2 := (hz_rate j t ht).trans_lt hj'
      nlinarith [norm_nonneg (zSeq j t - z₀ t), hε]
    calc dist (z₀ s) (z₀ t)
      _ ≤ dist (z₀ s) (zSeq j s) + dist (zSeq j s) (z₀ t) := dist_triangle _ _ _
      _ ≤ dist (z₀ s) (zSeq j s) + (dist (zSeq j s) (zSeq j t) + dist (zSeq j t) (z₀ t)) := by
          gcongr; exact dist_triangle _ _ _
      _ < ε := by linarith
  have hef_pos (k : Fin 3 → ℤ) : 0 < embedFactor L₁ L₂ h 1 2 k := by
    rw [embedFactor_succ]
    exact Real.sqrt_pos.mpr (inv_pos.mpr (by linarith [freqSq_nonneg L₁ L₂ h k]))
  have hef_neg (k : Fin 3 → ℤ) :
      embedFactor L₁ L₂ h 1 2 (-k) = embedFactor L₁ L₂ h 1 2 k := by
    rw [embedFactor_succ, embedFactor_succ, freqSq_neg]
  have hef_flip (k : Fin 3 → ℤ) :
      embedFactor L₁ L₂ h 1 2 (flipZ k) = embedFactor L₁ L₂ h 1 2 k := by
    rw [embedFactor_succ, embedFactor_succ, freqSq_flipZ]
  let invEf : (Fin 3 → ℤ) → ℂ := fun k ↦ ((embedFactor L₁ L₂ h 1 2 k : ℂ))⁻¹
  have hw_coord_tend (t : ℝ) (ht : t ∈ Icc 0 T) (k : Fin 3 → ℤ) :
      Tendsto (fun j ↦ (wSeq j t).1 k) atTop (𝓝 (invEf k * (z₀ t).1 k)) := by
    have hz_k : Tendsto (fun j ↦ (zSeq j t).1 k) atTop (𝓝 ((z₀ t).1 k)) :=
      (((continuous_eval_L2Freq k).comp continuous_subtype_val).tendsto (z₀ t)).comp
        (hz_tend t ht)
    have hmul := hz_k.const_mul (invEf k)
    refine hmul.congr fun j ↦ ?_
    have hz_coeff : (zSeq j t).1 k = (embedFactor L₁ L₂ h 1 2 k : ℂ) * (wSeq j t).1 k := by
      have := congrArg (fun x : PerH ↦ x.1 k)
        (perOddToPerH_embedPerOdd L₁ L₂ h (by omega : 1 ≤ 2) (wSeq j t))
      simpa only [perOddToPerH_val, embedPerH_apply_coeff] using this
    rw [hz_coeff, ← mul_assoc]
    have hne : ((embedFactor L₁ L₂ h 1 2 k : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (hef_pos k).ne'
    dsimp only [invEf]
    rw [inv_mul_cancel₀ hne, one_mul]
  have hw_sum (t : ℝ) (ht : t ∈ Icc 0 T) :
      Summable (fun k ↦ ‖invEf k * (z₀ t).1 k‖ ^ 2) ∧
      ∑' k, ‖invEf k * (z₀ t).1 k‖ ^ 2 ≤ C₀ := by
    have hfin_le (s : Finset (Fin 3 → ℤ)) :
        ∑ k ∈ s, ‖invEf k * (z₀ t).1 k‖ ^ 2 ≤ C₀ := by
      have hL : Tendsto (fun j ↦ ∑ k ∈ s, ‖(wSeq j t).1 k‖ ^ 2) atTop
          (𝓝 (∑ k ∈ s, ‖invEf k * (z₀ t).1 k‖ ^ 2)) :=
        tendsto_finsetSum s fun k _ ↦ ((hw_coord_tend t ht k).norm).pow 2
      refine le_of_tendsto hL (Eventually.of_forall fun j ↦ ?_)
      have hsum_j :=
        (hasSum_norm_sq_L2Freq (wSeq j t).1).summable.sum_le_tsum s (fun _ _ ↦ sq_nonneg _)
      have hnorm_j : ∑' k, ‖(wSeq j t).1 k‖ ^ 2 = ‖wSeq j t‖ ^ 2 := by
        rw [← perOddToPerH.norm_map, norm_sq_PerH]; rfl
      linarith [hw_bound j t ht]
    have hs : Summable (fun k ↦ ‖invEf k * (z₀ t).1 k‖ ^ 2) :=
      summable_of_sum_le (fun _ ↦ sq_nonneg _) hfin_le
    exact ⟨hs, hs.tsum_le_of_sum_le hfin_le⟩
  let w₀ : ℝ → PerOddH := fun t ↦
    if ht : t ∈ Icc 0 T then
      PerOddH.ofSummable (fun k ↦ invEf k * (z₀ t).1 k) (hw_sum t ht).1
        (fun k ↦ by
          dsimp only [invEf]
          rw [hef_neg, (z₀ t).2.1 k, map_mul, map_inv₀, Complex.conj_ofReal])
        (fun k ↦ by
          dsimp only [invEf]
          rw [hef_flip, (z₀ t).2.2 k, mul_neg])
    else 0
  have hw₀_coeff (t : ℝ) (ht : t ∈ Icc 0 T) (k : Fin 3 → ℤ) :
      (w₀ t).1 k = invEf k * (z₀ t).1 k := by
    simp only [w₀, ht, ↓reduceDIte, PerOddH.ofSummable_apply]
  have hembed_w₀ (t : ℝ) (ht : t ∈ Icc 0 T) :
      embedPerOdd L₁ L₂ h (by omega : 1 ≤ 2) (w₀ t) = z₀ t := by
    apply perOddToPerH.injective
    ext k
    rw [perOddToPerH_embedPerOdd, embedPerH_apply_coeff, perOddToPerH_val, perOddToPerH_val,
      hw₀_coeff t ht k]
    dsimp only [invEf]
    rw [← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (hef_pos k).ne'), one_mul]
  have hw₀_zero : w₀ 0 = c₀Hat := by
    have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
    have hz0_eq : z₀ 0 = embedPerOdd L₁ L₂ h (by omega : 1 ≤ 2) c₀Hat := by
      have h1 := hz_tend 0 h0
      have hconst :
          (fun j ↦ zSeq j 0) = fun _ ↦ embedPerOdd L₁ L₂ h (by omega : 1 ≤ 2) c₀Hat :=
        funext fun j ↦ by simp only [zSeq, hw_zero j]
      rw [hconst] at h1
      exact tendsto_nhds_unique h1 tendsto_const_nhds
    apply perOddToPerH.injective
    ext k
    have h1 := congrArg (fun x : PerH ↦ x.1 k)
      (congrArg perOddToPerH ((hembed_w₀ 0 h0).trans hz0_eq))
    simp only [perOddToPerH_embedPerOdd, embedPerH_apply_coeff] at h1
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (hef_pos k).ne') h1
  refine ⟨w₀, hw₀_zero, fun t ht ↦ ?_, fun j t ht ↦ ?_, fun k ↦ ?_, fun t ht k ↦ ?_⟩
  · rw [← perOddToPerH.norm_map, norm_sq_PerH]
    simpa only [perOddToPerH_val, hw₀_coeff t ht] using (hw_sum t ht).2
  · rw [map_sub, hembed_w₀ t ht]
    exact hz_rate j t ht
  · have hzc : ContinuousOn (fun t ↦ (z₀ t).1 k) (Icc 0 T) :=
      ((continuous_eval_L2Freq k).comp continuous_subtype_val).comp_continuousOn hz_cont
    exact (continuousOn_const.mul hzc).congr fun t ht ↦ hw₀_coeff t ht k
  · rw [hw₀_coeff t ht k]
    exact hw_coord_tend t ht k

/-- Construction of $L^2(0, T; H^2)$ diffusive gradient components `d₁, d₂` and their
parity-preserving $L^2(0, T; H^1_{\mathrm{odd}})$ second derivatives `lap₁, lap₂` for the limit
`w₀`. -/
theorem exists_diffusiveDeriv_limit {L₁ L₂ h T C₁ K₂ K₃ : ℝ}
    (hK₂ : 0 < K₂) (hK₃ : 0 < K₃)
    (uSeq wSeq : ℕ → ℝ → PerOddH) (w₀ : ℝ → PerOddH)
    (hu_lp : ∀ n, MemLp (uSeq n) 2 (volume.restrict (Ioo 0 T)))
    (hu_ae_w : ∀ n, (fun r ↦ embedPerOdd L₁ L₂ h (by omega : 2 ≤ 3) (uSeq n r))
      =ᵐ[volume.restrict (Ioo 0 T)] wSeq n)
    (hw₀_cont_k : ∀ k : Fin 3 → ℤ, ContinuousOn (fun r ↦ (w₀ r).1 k) (Icc 0 T))
    (hw_tend_k : ∀ r ∈ Icc 0 T, ∀ k : Fin 3 → ℤ,
      Tendsto (fun n ↦ (wSeq n r).1 k) atTop (𝓝 ((w₀ r).1 k)))
    (hdiff_bound : ∀ n, ∫ r in Ioo 0 T,
      (K₂ * ‖derivModeOdd L₁ L₂ h 1 (uSeq n r)‖ ^ 2 +
        (K₃ / 2) * ‖derivModeOdd L₁ L₂ h 2 (uSeq n r)‖ ^ 2) ≤ C₁) :
    ∃ (d₁ d₂ : ℝ → PerH) (lap₁ lap₂ : ℝ → PerOddH),
      MemLp d₁ 2 (volume.restrict (Ioo 0 T)) ∧
      MemLp d₂ 2 (volume.restrict (Ioo 0 T)) ∧
      MemLp lap₁ 2 (volume.restrict (Ioo 0 T)) ∧
      MemLp lap₂ 2 (volume.restrict (Ioo 0 T)) ∧
      (∀ᵐ r ∂volume.restrict (Ioo 0 T),
        embedPerH L₁ L₂ h (by omega : 1 ≤ 2) (d₁ r) =
          derivMode L₁ L₂ h 1 (perOddToPerH (w₀ r)) ∧
        embedPerH L₁ L₂ h (by omega : 1 ≤ 2) (d₂ r) =
          derivMode L₁ L₂ h 2 (perOddToPerH (w₀ r)) ∧
        perOddToPerH (lap₁ r) = derivMode L₁ L₂ h 1 (d₁ r) ∧
        perOddToPerH (lap₂ r) = derivMode L₁ L₂ h 2 (d₂ r) ∧
        (∀ k, (d₁ r).1 k = Complex.I * (freqVec L₁ L₂ h k 1 : ℂ) * (w₀ r).1 k) ∧
        (∀ k, (d₂ r).1 k = Complex.I * (freqVec L₁ L₂ h k 2 : ℂ) * (w₀ r).1 k)) := by
  have hbuild (j : Fin 3) (Bj : ℝ)
      (hb : ∀ n, ∫ r in Ioo 0 T, ‖derivModeOdd L₁ L₂ h j (uSeq n r)‖ ^ 2 ≤ Bj) :
      ∃ d : ℝ → PerH, MemLp d 2 (volume.restrict (Ioo 0 T)) ∧
        ∀ᵐ r ∂volume.restrict (Ioo 0 T), ∀ k : Fin 3 → ℤ,
          (d r).1 k = Complex.I * (freqVec L₁ L₂ h k j : ℂ) * (w₀ r).1 k := by
    let fSeq : ℕ → ℝ → (Fin 3 → ℤ) → ℝ := fun n r k ↦
      ‖(derivModeOdd L₁ L₂ h j (uSeq n r)).1 k‖ ^ 2
    let fLim : ℝ → (Fin 3 → ℤ) → ℝ := fun r k ↦
      freqVec L₁ L₂ h k j ^ 2 * ‖(w₀ r).1 k‖ ^ 2
    have hfSeq_meas (n : ℕ) (k : Fin 3 → ℤ) :
        AEMeasurable (fun r ↦ ENNReal.ofReal (fSeq n r k)) (volume.restrict (Ioo 0 T)) := by
      have hm := (((continuous_eval_L2Freq k).comp continuous_subtype_val).comp
        (derivModeOdd L₁ L₂ h j).continuous).comp_aestronglyMeasurable
        (hu_lp n).aestronglyMeasurable
      exact (ENNReal.continuous_ofReal.comp (continuous_norm.pow 2)).comp_aestronglyMeasurable hm
        |>.aemeasurable
    have hfLim_meas (k : Fin 3 → ℤ) :
        AEMeasurable (fun r ↦ ENNReal.ofReal (fLim r k)) (volume.restrict (Ioo 0 T)) := by
      have hc : ContinuousOn (fun r ↦ ENNReal.ofReal (fLim r k)) (Icc 0 T) :=
        ENNReal.continuous_ofReal.comp_continuousOn
          (continuousOn_const.mul ((hw₀_cont_k k).norm.pow 2))
      exact (hc.aestronglyMeasurable measurableSet_Icc |>.mono_measure
        (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)).aemeasurable
    have hlim : ∀ᵐ r ∂volume.restrict (Ioo 0 T), ∀ k,
        Tendsto (fun n ↦ fSeq n r k) atTop (𝓝 (fLim r k)) := by
      have hall : ∀ᵐ r ∂volume.restrict (Ioo 0 T),
          ∀ n, embedPerOdd L₁ L₂ h (by omega : 2 ≤ 3) (uSeq n r) = wSeq n r :=
        ae_all_iff.mpr hu_ae_w
      filter_upwards [ae_restrict_mem measurableSet_Ioo, hall] with r hr hwr k
      have hcongr (n : ℕ) :
          fSeq n r k = freqVec L₁ L₂ h k j ^ 2 * ‖(wSeq n r).1 k‖ ^ 2 := by
        dsimp only [fSeq]
        rw [derivModeOdd_apply, derivMode_embedPerH_coeff, ← perOddToPerH_embedPerOdd, hwr n,
          perOddToPerH_val, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
          Real.norm_eq_abs, mul_pow, sq_abs]
      simp_rw [hcongr]
      exact (((hw_tend_k r (Ioo_subset_Icc_self hr) k).norm).pow 2).const_mul _
    have hbound_fin (n N : ℕ) :
        ∫⁻ r in Ioo 0 T, ∑ k ∈ symBox N, ENNReal.ofReal (fSeq n r k) ≤
          ENNReal.ofReal Bj := by
      have h_int : IntegrableOn (fun r ↦ ‖derivModeOdd L₁ L₂ h j (uSeq n r)‖ ^ 2)
          (Ioo 0 T) volume :=
        (memLp_two_iff_integrable_sq_norm
          ((derivModeOdd L₁ L₂ h j).continuous.comp_aestronglyMeasurable
            (hu_lp n).aestronglyMeasurable)).1
          ((derivModeOdd L₁ L₂ h j).comp_memLp' (hu_lp n))
      have hle_pt (r : ℝ) : ∑ k ∈ symBox N, ENNReal.ofReal (fSeq n r k) ≤
          ENNReal.ofReal (‖derivModeOdd L₁ L₂ h j (uSeq n r)‖ ^ 2) := by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ sq_nonneg _)]
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 :=
          (hasSum_norm_sq_L2Freq (derivModeOdd L₁ L₂ h j (uSeq n r)).1).summable.sum_le_tsum
            (symBox N) (fun _ _ ↦ sq_nonneg _)
        have h2 : ∑' k, ‖(derivModeOdd L₁ L₂ h j (uSeq n r)).1 k‖ ^ 2 =
            ‖derivModeOdd L₁ L₂ h j (uSeq n r)‖ ^ 2 := (norm_sq_PerH _).symm
        linarith
      calc ∫⁻ r in Ioo 0 T, ∑ k ∈ symBox N, ENNReal.ofReal (fSeq n r k)
        _ ≤ ∫⁻ r in Ioo 0 T,
              ENNReal.ofReal (‖derivModeOdd L₁ L₂ h j (uSeq n r)‖ ^ 2) :=
            lintegral_mono hle_pt
        _ = ENNReal.ofReal (∫ r in Ioo 0 T, ‖derivModeOdd L₁ L₂ h j (uSeq n r)‖ ^ 2) :=
            (ofReal_integral_eq_lintegral_ofReal h_int
              (Eventually.of_forall fun _ ↦ sq_nonneg _)).symm
        _ ≤ ENNReal.ofReal Bj := ENNReal.ofReal_le_ofReal (hb n)
    have hlint := lintegral_tsum_ennreal_le_of_tendsto (fun _ ↦ Bj) tendsto_const_nhds
      fSeq fLim hfSeq_meas hfLim_meas hlim hbound_fin
    have htsum_m : AEMeasurable
        (fun r ↦ ∑' k : Fin 3 → ℤ, ENNReal.ofReal (fLim r k))
        (volume.restrict (Ioo 0 T)) := by
      have heq : (fun r ↦ ∑' k : Fin 3 → ℤ, ENNReal.ofReal (fLim r k)) =
          fun r ↦ ⨆ N : ℕ, ∑ k ∈ symBox N, ENNReal.ofReal (fLim r k) :=
        funext fun r ↦ tsum_ennreal_eq_iSup_symBox _
      rw [heq]
      exact AEMeasurable.iSup fun N ↦
        Finset.aemeasurable_fun_sum (symBox N) fun k _ ↦ hfLim_meas k
    have hfin_ae : ∀ᵐ r ∂volume.restrict (Ioo 0 T),
        (∑' k : Fin 3 → ℤ, ENNReal.ofReal (fLim r k)) ≠ ⊤ :=
      ae_lt_top' htsum_m
        (hlint.trans_lt ENNReal.ofReal_lt_top).ne |>.mono fun _ hr ↦ hr.ne
    let coeff : ℝ → (Fin 3 → ℤ) → ℂ := fun r k ↦
      Complex.I * (freqVec L₁ L₂ h k j : ℂ) * (w₀ r).1 k
    have hnorm_eq (r : ℝ) (k : Fin 3 → ℤ) : ‖coeff r k‖ ^ 2 = fLim r k := by
      dsimp only [coeff, fLim]
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
        mul_pow, sq_abs]
    let d : ℝ → PerH := fun r ↦
      @dite _ (Summable fun k ↦ ‖coeff r k‖ ^ 2) (Classical.propDecidable _)
        (fun hs ↦ PerH.ofSummable (coeff r) hs fun k ↦ by
          dsimp only [coeff]
          rw [freqVec_neg, (w₀ r).2.1 k]
          simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_neg]
          ring)
        (fun _ ↦ 0)
    have hd_ae : ∀ᵐ r ∂volume.restrict (Ioo 0 T),
        ∀ k : Fin 3 → ℤ, (d r).1 k = coeff r k := by
      filter_upwards [hfin_ae] with r hne k
      have hs : Summable (fun m ↦ ‖coeff r m‖ ^ 2) := by
        simp_rw [hnorm_eq]
        exact summable_of_tsum_ofReal_ne_top (fun m ↦ by dsimp only [fLim]; positivity) hne
      dsimp only [d]
      rw [dite_eq_left_of_eq_true (eq_true hs), PerH.ofSummable_apply]
    have hd_meas : AEStronglyMeasurable d (volume.restrict (Ioo 0 T)) := by
      refine aestronglyMeasurable_perH_of_coords fun k ↦ ?_
      have hc : ContinuousOn (fun r ↦ coeff r k) (Icc 0 T) :=
        continuousOn_const.mul (hw₀_cont_k k)
      have hm : AEStronglyMeasurable (fun r ↦ coeff r k) (volume.restrict (Ioo 0 T)) :=
        (hc.aestronglyMeasurable measurableSet_Icc).mono_measure
          (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)
      exact hm.congr (hd_ae.mono fun r hr ↦ (hr k).symm)
    have hd_sq_int : IntegrableOn (fun r ↦ ‖d r‖ ^ 2) (Ioo 0 T) volume := by
      refine ⟨(hd_meas.norm.pow 2), ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦ sq_nonneg _)]
      have hcongr : (fun r ↦ ENNReal.ofReal (‖d r‖ ^ 2)) =ᵐ[volume.restrict (Ioo 0 T)]
          fun r ↦ ∑' k, ENNReal.ofReal (fLim r k) := by
        filter_upwards [hd_ae] with r hr
        rw [norm_sq_PerH]
        have hs := (hasSum_norm_sq_L2Freq (d r).1).summable
        have hcongr_k : (fun k ↦ ‖(d r).1 k‖ ^ 2) = fun k ↦ fLim r k :=
          funext fun k ↦ by rw [hr k, hnorm_eq]
        rw [hcongr_k] at hs ⊢
        exact ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by dsimp only [fLim]; positivity) hs
      rw [lintegral_congr_ae hcongr]
      exact hlint.trans_lt ENNReal.ofReal_lt_top
    exact ⟨d, (memLp_two_iff_integrable_sq_norm hd_meas).2 hd_sq_int, hd_ae⟩
  have hmem_sq (n : ℕ) (m : Fin 3) :
      IntegrableOn (fun r ↦ ‖derivModeOdd L₁ L₂ h m (uSeq n r)‖ ^ 2) (Ioo 0 T) volume :=
    (memLp_two_iff_integrable_sq_norm
      ((derivModeOdd L₁ L₂ h m).continuous.comp_aestronglyMeasurable
        (hu_lp n).aestronglyMeasurable)).1 ((derivModeOdd L₁ L₂ h m).comp_memLp' (hu_lp n))
  have hb1 (n : ℕ) :
      ∫ r in Ioo 0 T, ‖derivModeOdd L₁ L₂ h 1 (uSeq n r)‖ ^ 2 ≤ C₁ / K₂ := by
    have h1 := hmem_sq n 1
    have h2 := hmem_sq n 2
    have hmono := setIntegral_mono_on (h1.const_mul K₂)
      ((h1.const_mul K₂).add (h2.const_mul (K₃ / 2))) measurableSet_Ioo fun r _ ↦ by
        dsimp only [Pi.add_apply]
        have : 0 ≤ (K₃ / 2) * ‖derivModeOdd L₁ L₂ h 2 (uSeq n r)‖ ^ 2 := by positivity
        linarith
    rw [integral_const_mul] at hmono
    exact (le_div_iff₀' hK₂).mpr (hmono.trans (hdiff_bound n))
  have hb2 (n : ℕ) :
      ∫ r in Ioo 0 T, ‖derivModeOdd L₁ L₂ h 2 (uSeq n r)‖ ^ 2 ≤ 2 * C₁ / K₃ := by
    have h1 := hmem_sq n 1
    have h2 := hmem_sq n 2
    have hmono := setIntegral_mono_on (h2.const_mul (K₃ / 2))
      ((h1.const_mul K₂).add (h2.const_mul (K₃ / 2))) measurableSet_Ioo fun r _ ↦ by
        dsimp only [Pi.add_apply]
        have : 0 ≤ K₂ * ‖derivModeOdd L₁ L₂ h 1 (uSeq n r)‖ ^ 2 := by positivity
        linarith
    rw [integral_const_mul] at hmono
    have hle := hmono.trans (hdiff_bound n)
    rw [le_div_iff₀ hK₃]
    linarith
  obtain ⟨d₁, hd₁_lp, hd₁_ae⟩ := hbuild 1 (C₁ / K₂) hb1
  obtain ⟨d₂, hd₂_lp, hd₂_ae⟩ := hbuild 2 (2 * C₁ / K₃) hb2
  -- Project `derivMode m (d_m r)` onto `PerOddH` via orthogonal projection.
  let proj (m : Fin 3) : PerH →L[ℝ] PerOddH :=
    perOddHSubmodule.orthogonalProjectionOnto.comp
      ((Submodule.subtypeL perHSubmodule).comp (derivMode L₁ L₂ h m))
  let lap₁ : ℝ → PerOddH := fun r ↦ proj 1 (d₁ r)
  let lap₂ : ℝ → PerOddH := fun r ↦ proj 2 (d₂ r)
  have hlap₁_lp : MemLp lap₁ 2 (volume.restrict (Ioo 0 T)) := (proj 1).comp_memLp' hd₁_lp
  have hlap₂_lp : MemLp lap₂ 2 (volume.restrict (Ioo 0 T)) := (proj 2).comp_memLp' hd₂_lp
  refine ⟨d₁, d₂, lap₁, lap₂, hd₁_lp, hd₂_lp, hlap₁_lp, hlap₂_lp, ?_⟩
  filter_upwards [hd₁_ae, hd₂_ae] with r hr1 hr2
  have hemb (j : Fin 3) (d : PerH)
      (hd : ∀ k, d.1 k = Complex.I * (freqVec L₁ L₂ h k j : ℂ) * (w₀ r).1 k) :
      embedPerH L₁ L₂ h (by omega : 1 ≤ 2) d =
        derivMode L₁ L₂ h j (perOddToPerH (w₀ r)) := by
    ext k
    rw [embedPerH_apply_coeff, derivMode_apply_coeff, hd k, embedFactor_succ, Real.sqrt_inv,
      derivFactor_def, perOddToPerH_val, Complex.ofReal_inv, div_eq_mul_inv]
    ring
  have hmem1 : (derivMode L₁ L₂ h 1 (d₁ r)).1 ∈ perOddHSubmodule := by
    refine ⟨(derivMode L₁ L₂ h 1 (d₁ r)).2, fun k ↦ ?_⟩
    rw [derivMode_apply_coeff, derivMode_apply_coeff, hr1 (flipZ k), hr1 k, derivFactor_def,
      derivFactor_def, freqVec_flipZ, freqSq_flipZ, (w₀ r).2.2 k]
    simp only [Fin.reduceEq, ↓reduceIte]
    ring
  have hmem2 : (derivMode L₁ L₂ h 2 (d₂ r)).1 ∈ perOddHSubmodule := by
    refine ⟨(derivMode L₁ L₂ h 2 (d₂ r)).2, fun k ↦ ?_⟩
    rw [derivMode_apply_coeff, derivMode_apply_coeff, hr2 (flipZ k), hr2 k, derivFactor_def,
      derivFactor_def, freqVec_flipZ, freqSq_flipZ, (w₀ r).2.2 k]
    simp only [↓reduceIte, Complex.ofReal_neg]
    ring
  have hl1_eq : perOddToPerH (lap₁ r) = derivMode L₁ L₂ h 1 (d₁ r) := by
    apply Subtype.ext
    change (perOddHSubmodule.orthogonalProjectionOnto
        (⟨(derivMode L₁ L₂ h 1 (d₁ r)).1, hmem1⟩ : PerOddH).1 : L2Freq) = _
    rw [perOddHSubmodule.orthogonalProjectionOnto_mem_subspace_eq_self]
  have hl2_eq : perOddToPerH (lap₂ r) = derivMode L₁ L₂ h 2 (d₂ r) := by
    apply Subtype.ext
    change (perOddHSubmodule.orthogonalProjectionOnto
        (⟨(derivMode L₁ L₂ h 2 (d₂ r)).1, hmem2⟩ : PerOddH).1 : L2Freq) = _
    rw [perOddHSubmodule.orthogonalProjectionOnto_mem_subspace_eq_self]
  exact ⟨hemb 1 (d₁ r) hr1, hemb 2 (d₂ r) hr2, hl1_eq, hl2_eq, hr1, hr2⟩

end ModalLimitExtraction

end TauCeti.PDE
