module

public import PaperLib.Analysis.Spectral.CollectivelyCompact
public import PaperLib.Analysis.Spectral.SpectralApproximation.SubspaceGap

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Trace

/-!
# Osborn Subspace Gap and Kulkarni Eigenvalue Bounds

For bounded linear operators on a complex Banach space `E`, this module develops the Riesz
eigenvalue arithmetic mean `PaperLib.ContinuousLinearMap.rieszEigenvalueMean`, Osborn's
Banach-space spectral subspace gap bound, Kulkarni's dual-free trace-conjugation bound for the
arithmetic mean of enclosed eigenvalues, and the general iterated spectral-subspace gap bound.

## Main declarations

* `PaperLib.ContinuousLinearMap.rieszEigenvalueMean`,
  `PaperLib.ContinuousLinearMap.rieszEigenvalueMean_def`,
  `PaperLib.ContinuousLinearMap.rieszEigenvalueMean_eq_of_isSpectralCycle`,
  `PaperLib.ContinuousLinearMap.rieszEigenvalueMean_eq_of_spectrum_eq_singleton`,
  `PaperLib.ContinuousLinearMap.rieszEigenvalueMean_eq_of_finrank_eq_one`: Riesz eigenvalue
  arithmetic mean and exact evaluation on singletons and one-dimensional spectral subspaces.
* `PaperLib.ContinuousLinearMap.banachGap_range_rieszProjection_le_of_isCollectivelyCompact`,
  `PaperLib.ContinuousLinearMap.norm_sub_rieszProjection_apply_le_of_isCollectivelyCompact`:
  Osborn's Banach-space spectral subspace gap and eigenvector approximation bounds under collective
  compactness.
* `PaperLib.ContinuousLinearMap.norm_rieszEigenvalueMean_sub_le_of_isCollectivelyCompact`:
  Kulkarni's dual-free eigenvalue arithmetic-mean bound.
* `PaperLib.ContinuousLinearMap.banachGap_image_range_rieszProjection_le_of_isCollectivelyCompact`:
  general iterated spectral-subspace gap bound.

## References

* J. E. Osborn, *Spectral approximation for compact operators*, *Mathematics of Computation* (1975),
  DOI `10.1090/s0025-5718-1975-0383117-3`.
* R. P. Kulkarni, *A superconvergence result for solutions of compact operator equations*,
  *Bulletin of the Australian Mathematical Society* (2003),
  DOI `10.1017/s0004972700037916`.
* I. H. Sloan, *Improvement by Iteration for Compact Operator Equations*,
  *Mathematics of Computation* (1976), DOI `10.1090/s0025-5718-1976-0474802-4`.
* V. Müller, *Spectral Theory of Linear Operators and Spectral Systems in Banach Algebras*,
  Birkhäuser, 2003, DOI `10.1007/978-3-0348-7788-6`.
* B. N. Parlett, *The Symmetric Eigenvalue Problem*, SIAM, 1998,
  DOI `10.1137/1.9781611971163`.
-/

public section

noncomputable section

open Complex Filter Metric Set Topology TauCeti TauCeti.Contour _root_.ContinuousLinearMap
open scoped BigOperators ENNReal Interval NNReal Real

namespace PaperLib.ContinuousLinearMap

/-! ## 1. Riesz Eigenvalue Arithmetic Mean -/

section RieszEigenvalueMean

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- **Riesz eigenvalue arithmetic mean** of a bounded linear operator `A : E →L[ℂ] E` inside a
contour cycle `C`: when `C` is a spectral cycle for `A` whose Riesz range `M` is
finite-dimensional of positive dimension `m = Module.finrank ℂ M ≥ 1`, this is
`m⁻¹ * LinearMap.trace ℂ M (LinearPMap.spectralPartOnRange hC).toLinearMap`, and `0` otherwise. -/
def rieszEigenvalueMean (A : E →L[ℂ] E) (C : Cycle) : ℂ :=
  let M := LinearMap.range ((A.toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap
  @dite _ ((∃ W : Set ℂ, (A.toLinearMap.toPMap ⊤).IsSpectralCycle W C) ∧ 0 < Module.finrank ℂ M)
    (Classical.propDecidable _)
    (fun h ↦ ((Module.finrank ℂ M : ℂ))⁻¹ *
      LinearMap.trace ℂ M (LinearPMap.spectralPartOnRange h.1.choose_spec).toLinearMap)
    (fun _ ↦ 0)

/-- Unfolding lemma for `PaperLib.ContinuousLinearMap.rieszEigenvalueMean`. -/
theorem rieszEigenvalueMean_def (A : E →L[ℂ] E) (C : Cycle) :
    rieszEigenvalueMean A C =
      let M := LinearMap.range ((A.toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap
      @dite _ ((∃ W : Set ℂ, (A.toLinearMap.toPMap ⊤).IsSpectralCycle W C) ∧
          0 < Module.finrank ℂ M)
        (Classical.propDecidable _)
        (fun h ↦ ((Module.finrank ℂ M : ℂ))⁻¹ *
          LinearMap.trace ℂ M (LinearPMap.spectralPartOnRange h.1.choose_spec).toLinearMap)
        (fun _ ↦ 0) := by
  unfold rieszEigenvalueMean; rfl

private lemma spectralPartOnRange_congr {A : E →ₗ.[ℂ] E} {W₁ W₂ : Set ℂ} {C : Cycle}
    (h₁ : A.IsSpectralCycle W₁ C) (h₂ : A.IsSpectralCycle W₂ C) :
    LinearPMap.spectralPartOnRange h₁ = LinearPMap.spectralPartOnRange h₂ := by
  ext y; rw [LinearPMap.spectralPartOnRange_def, LinearPMap.spectralPartOnRange_def]

/-- Evaluation of `PaperLib.ContinuousLinearMap.rieszEigenvalueMean` for any spectral cycle `C`
whose Riesz range has positive finite dimension. -/
theorem rieszEigenvalueMean_eq_of_isSpectralCycle {A : E →L[ℂ] E} {W : Set ℂ} {C : Cycle}
    (hC : (A.toLinearMap.toPMap ⊤).IsSpectralCycle W C)
    (hpos : 0 < Module.finrank ℂ
      (LinearMap.range ((A.toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap)) :
    let _ := Module.finite_of_finrank_pos hpos
    rieszEigenvalueMean A C =
      ((Module.finrank ℂ
          (LinearMap.range ((A.toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap) : ℂ))⁻¹ *
        LinearMap.trace ℂ
          (LinearMap.range ((A.toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap)
          (LinearPMap.spectralPartOnRange hC).toLinearMap := by
  classical
  have hex : (∃ W' : Set ℂ, (A.toLinearMap.toPMap ⊤).IsSpectralCycle W' C) ∧
      0 < Module.finrank ℂ
        (LinearMap.range ((A.toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap) :=
    ⟨⟨W, hC⟩, hpos⟩
  rw [rieszEigenvalueMean_def, dite_eq_left hex]
  congr 2; exact congrArg _root_.ContinuousLinearMap.toLinearMap
    (spectralPartOnRange_congr hex.1.choose_spec hC)

/-- When a spectral cycle `C` isolates a singleton `{l₀}` and the Riesz range has positive
dimension, `PaperLib.ContinuousLinearMap.rieszEigenvalueMean A C = l₀`. -/
theorem rieszEigenvalueMean_eq_of_spectrum_eq_singleton {A : E →L[ℂ] E} {l₀ : ℂ} {C : Cycle}
    (hC : (A.toLinearMap.toPMap ⊤).IsSpectralCycle {l₀} C)
    (hpos : 0 < Module.finrank ℂ
      (LinearMap.range ((A.toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap)) :
    rieszEigenvalueMean A C = l₀ := by
  let M := LinearMap.range ((A.toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap
  have hfin : FiniteDimensional ℂ M := Module.finite_of_finrank_pos hpos
  let A_M : M →L[ℂ] M := LinearPMap.spectralPartOnRange hC; let B_M : M →L[ℂ] M := A_M - l₀ • 1
  have hB_spec : spectrum ℂ B_M ⊆ {0} := fun z hz ↦ by
    rw [spectrum.mem_iff, show algebraMap ℂ (M →L[ℂ] M) z - B_M =
        algebraMap ℂ (M →L[ℂ] M) (z + l₀) - A_M by
      simp only [B_M, Algebra.algebraMap_eq_smul_one, add_smul]; abel] at hz
    have hz' : z + l₀ ∈ spectrum ℂ A_M := hz
    rw [LinearPMap.spectrum_spectralPartOnRange hC, mem_singleton_iff] at hz'
    exact mem_singleton_iff.mpr (by linear_combination hz')
  have hsplit : Polynomial.Splits B_M.toLinearMap.charpoly := IsAlgClosed.splits _
  have hroots_zero : B_M.toLinearMap.charpoly.roots =
      Multiset.replicate (Module.finrank ℂ M) 0 := by
    rw [Multiset.eq_replicate]
    refine ⟨(LinearMap.charpoly_natDegree (f := B_M.toLinearMap)).symm.trans
        hsplit.natDegree_eq_card_roots |>.symm, fun a ha ↦ mem_singleton_iff.mp <| hB_spec ?_⟩
    rw [_root_.ContinuousLinearMap.spectrum_eq, Module.End.mem_spectrum_iff_isRoot_charpoly]
    exact Polynomial.isRoot_of_mem_roots ha
  have hnil : IsNilpotent B_M.toLinearMap := ⟨Module.finrank ℂ M, by
    have hchar : B_M.toLinearMap.charpoly = Polynomial.X ^ Module.finrank ℂ M := by
      simpa [hroots_zero] using hsplit.eq_prod_roots_of_monic B_M.toLinearMap.charpoly_monic
    simpa [hchar] using LinearMap.aeval_self_charpoly B_M.toLinearMap⟩
  have hAM_eq : A_M.toLinearMap = B_M.toLinearMap + l₀ • LinearMap.id := by ext y; simp [B_M]
  have htr_A : LinearMap.trace ℂ M A_M.toLinearMap = (Module.finrank ℂ M : ℂ) * l₀ := by
    rw [hAM_eq, map_add, (LinearMap.isNilpotent_trace_of_isNilpotent hnil).eq_zero, zero_add,
      map_smul, LinearMap.trace_id, smul_eq_mul, mul_comm]
  rw [rieszEigenvalueMean_eq_of_isSpectralCycle hC hpos]
  change ((Module.finrank ℂ M : ℂ))⁻¹ * LinearMap.trace ℂ M A_M.toLinearMap = l₀
  rw [htr_A, ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hpos.ne'), one_mul]

/-- When the Riesz range `M` of a spectral cycle `C` has dimension `1` and contains an
eigenvector `v ≠ 0` with `A v = μ • v`, `PaperLib.ContinuousLinearMap.rieszEigenvalueMean A C = μ`.
-/
theorem rieszEigenvalueMean_eq_of_finrank_eq_one {A : E →L[ℂ] E} {W : Set ℂ} {C : Cycle}
    (hC : (A.toLinearMap.toPMap ⊤).IsSpectralCycle W C)
    (hfin1 : Module.finrank ℂ
      (LinearMap.range ((A.toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap) = 1)
    {v : E} (hvM : v ∈ LinearMap.range ((A.toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap)
    (hv0 : v ≠ 0) {μ : ℂ} (heig : A v = μ • v) :
    rieszEigenvalueMean A C = μ := by
  let M := LinearMap.range ((A.toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap
  have hpos : 0 < Module.finrank ℂ M := hfin1 ▸ zero_lt_one
  have hfin : FiniteDimensional ℂ M := Module.finite_of_finrank_pos hpos
  let vM : M := ⟨v, hvM⟩
  have hspan_top : Submodule.span ℂ ({vM} : Set M) = ⊤ := Submodule.eq_top_of_finrank_eq
    (by rw [finrank_span_singleton fun h ↦ hv0 (congrArg Subtype.val h), hfin1])
  have hact : (LinearPMap.spectralPartOnRange hC).toLinearMap = μ • LinearMap.id := by
    ext y; obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp
      (hspan_top ▸ Submodule.mem_top : y ∈ Submodule.span ℂ ({vM} : Set M))
    change (LinearPMap.spectralPartOnRange hC (c • vM) : E) = ((μ • (c • vM) : M) : E)
    rw [map_smul, SetLike.val_smul, LinearPMap.coe_spectralPartOnRange_apply]
    change c • A v = μ • (c • v); rw [heig]; module
  rw [rieszEigenvalueMean_eq_of_isSpectralCycle hC hpos]
  change ((Module.finrank ℂ M : ℂ))⁻¹ *
    LinearMap.trace ℂ M (LinearPMap.spectralPartOnRange hC).toLinearMap = μ
  rw [hact, map_smul, LinearMap.trace_id, hfin1, Nat.cast_one, inv_one, one_mul,
    smul_eq_mul, mul_one]

end RieszEigenvalueMean

/-! ## 2. Osborn Subspace Gap, Kulkarni Eigenvalue Mean, and Iterated Gap Bounds -/

section OsbornKulkarniBounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

private def cycleLength (C : Cycle) : ℝ :=
  ∑ γ ∈ FreeAbelianGroup.support C,
    |(FreeAbelianGroup.coeff γ C : ℝ)| * ∫ t in Ι γ.a γ.b, ‖deriv γ t‖

private lemma cycleLength_nonneg (C : Cycle) : 0 ≤ cycleLength C :=
  Finset.sum_nonneg fun _ _ ↦
    mul_nonneg (abs_nonneg _) (MeasureTheory.integral_nonneg fun _ ↦ norm_nonneg _)

private lemma norm_two_pi_I_inv : ‖(2 * (Real.pi : ℂ) * Complex.I)⁻¹‖ = (2 * Real.pi)⁻¹ := by
  rw [norm_inv, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]

omit [CompleteSpace E] in
private lemma resolvent_mul_sub {B : E →L[ℂ] E} {z : ℂ} (hz : z ∈ resolventSet ℂ B) :
    resolvent B z * (algebraMap ℂ (E →L[ℂ] E) z - B) = 1 := by
  rw [spectrum.resolvent_eq hz]; exact hz.val_inv_mul

omit [CompleteSpace E] in
private lemma sub_mul_resolvent {B : E →L[ℂ] E} {z : ℂ} (hz : z ∈ resolventSet ℂ B) :
    (algebraMap ℂ (E →L[ℂ] E) z - B) * resolvent B z = 1 := by
  rw [spectrum.resolvent_eq hz]; exact hz.mul_val_inv

omit [CompleteSpace E] in
private lemma resolvent_sub_resolvent {T A : E →L[ℂ] E} {z : ℂ}
    (hzT : z ∈ resolventSet ℂ T) (hzA : z ∈ resolventSet ℂ A) :
    resolvent T z - resolvent A z = resolvent A z * (T - A) * resolvent T z := by
  have h1 := resolvent_mul_sub hzA; have h2 := sub_mul_resolvent hzT
  rw [show T - A = (algebraMap ℂ (E →L[ℂ] E) z - A) -
    (algebraMap ℂ (E →L[ℂ] E) z - T) by abel, mul_sub, sub_mul,
    mul_assoc (resolvent A z) (algebraMap ℂ (E →L[ℂ] E) z - T), h2, mul_one, h1, one_mul]

private lemma continuousOn_resolvent_apply {B : E →L[ℂ] E} {C : Cycle}
    (hCB : C.IsIn (resolventSet ℂ B)) (v : E) :
    ContinuousOn (fun s ↦ resolvent B s v) (Cycle.trace C) :=
  ((apply ℂ E v).continuous.comp_continuousOn
    ((B.toLinearMap.toPMap ⊤).analyticOnNhd_resolvent.continuousOn.mono fun z hz ↦
      (mem_resolventSet_toPMap_top_iff B z).mpr (Cycle.isIn_iff.mp hCB hz))).congr fun _ hz ↦
    congrArg (apply ℂ E v) (resolvent_toPMap_top B (Cycle.isIn_iff.mp hCB hz)).symm

private lemma clm_cycleIntegral_comm (L : E →L[ℂ] E) {f : ℂ → E} {C : Cycle}
    (hf : ContinuousOn f (Cycle.trace C)) :
    L (Cycle.integral f C) = Cycle.integral (fun s ↦ L (f s)) C := by
  rw [Cycle.integral_eq_sum_support, Cycle.integral_eq_sum_support, map_sum]
  refine Finset.sum_congr rfl fun γ hγ ↦ ?_
  rw [map_zsmul, ← L.intervalIntegral_comp_comm (Cycle.intervalIntegrable_of_mem_support hf hγ)]
  congr 2; ext t; exact L.map_smul _ _

private lemma rieszProjection_apply_eq_integral {B : E →L[ℂ] E} {C : Cycle}
    (hCB : C.IsIn (resolventSet ℂ B)) (v : E) :
    ((B.toLinearMap.toPMap ⊤).rieszProjection C) v =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ • Cycle.integral (fun s ↦ resolvent B s v) C := by
  have hCP : C.IsIn (B.toLinearMap.toPMap ⊤).resolventSet := Cycle.isIn_iff.mpr fun z hz ↦
    (mem_resolventSet_toPMap_top_iff B z).mpr (Cycle.isIn_iff.mp hCB hz)
  simp only [LinearPMap.rieszProjection_def]
  rw [LinearPMap.rieszIntegral_apply hCP continuousOn_const v]
  congr 1; exact Cycle.integral_congr fun z hz ↦ by
    rw [one_smul, resolvent_toPMap_top B (Cycle.isIn_iff.mp hCB hz)]

omit [CompleteSpace E] in
private lemma bijective_of_injective_of_finrank_eq {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (hdim : Module.finrank ℂ V = Module.finrank ℂ W) {f : V →ₗ[ℂ] W}
    (hinj : Function.Injective f) : Function.Bijective f := by
  refine ⟨hinj, ?_⟩
  rw [← LinearMap.range_eq_top]; refine Submodule.eq_top_of_finrank_eq ?_
  have h := LinearMap.finrank_range_add_finrank_ker f
  rw [LinearMap.ker_eq_bot.mpr hinj, finrank_bot, add_zero] at h; exact h.trans hdim

omit [CompleteSpace E] in
private lemma norm_rieszProjection_le_of_norm_resolvent_le {A : E →L[ℂ] E} {C : Cycle}
    (hC : C.IsIn (resolventSet ℂ A)) {M : ℝ} (hres : ∀ z ∈ Cycle.trace C, ‖resolvent A z‖ ≤ M) :
    ‖(A.toLinearMap.toPMap ⊤).rieszProjection C‖ ≤ (2 * Real.pi)⁻¹ * (cycleLength C * M) := by
  rw [LinearPMap.rieszProjection_def, LinearPMap.rieszIntegral_def, norm_smul, norm_two_pi_I_inv]
  refine mul_le_mul_of_nonneg_left (Cycle.norm_integral_le_of_norm_le_const fun z hz ↦ ?_)
    (by positivity)
  rw [one_smul, resolvent_toPMap_top A (Cycle.isIn_iff.mp hC hz)]; exact hres z hz

private lemma norm_rieszProjection_sub_apply_le {T A : E →L[ℂ] E} {W : Set ℂ} {C : Cycle}
    (hC : (T.toLinearMap.toPMap ⊤).IsSpectralCycle W C) (hCA : C.IsIn (resolventSet ℂ A))
    {M : ℝ} (hM : 0 ≤ M) (hresT : ∀ z ∈ Cycle.trace C, ‖resolvent T z‖ ≤ M)
    (hresA : ∀ z ∈ Cycle.trace C, ‖resolvent A z‖ ≤ M)
    (x : LinearMap.range ((T.toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap) :
    ‖(x : E) - ((A.toLinearMap.toPMap ⊤).rieszProjection C) (x : E)‖ ≤
      (2 * Real.pi)⁻¹ * cycleLength C * M ^ 2 *
        ‖(T - A).comp
          (LinearMap.range ((T.toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap).subtypeL‖ *
        ‖(x : E)‖ := by
  let M₀ := LinearMap.range ((T.toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap
  have hCT : C.IsIn (resolventSet ℂ T) := Cycle.isIn_iff.mpr fun z hz ↦
    (mem_resolventSet_toPMap_top_iff T z).mp (Cycle.isIn_iff.mp hC.isIn_resolventSet hz)
  have hxE₀ : ((T.toLinearMap.toPMap ⊤).rieszProjection C) (x : E) = (x : E) := by
    obtain ⟨u, hu⟩ := x.2; have hu' : ((T.toLinearMap.toPMap ⊤).rieszProjection C) u = (x : E) := hu
    rw [← hu', LinearPMap.rieszProjection_apply_idem hC]
  have hsub_eq : (x : E) - ((A.toLinearMap.toPMap ⊤).rieszProjection C) (x : E) =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
        Cycle.integral (fun s ↦ resolvent T s (x : E) - resolvent A s (x : E)) C := by
    calc (x : E) - ((A.toLinearMap.toPMap ⊤).rieszProjection C) (x : E)
        = ((T.toLinearMap.toPMap ⊤).rieszProjection C) (x : E) -
            ((A.toLinearMap.toPMap ⊤).rieszProjection C) (x : E) := by rw [hxE₀]
      _ = (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
            (Cycle.integral (fun s ↦ resolvent T s (x : E)) C -
              Cycle.integral (fun s ↦ resolvent A s (x : E)) C) := by
          rw [rieszProjection_apply_eq_integral hCT, rieszProjection_apply_eq_integral hCA]
          exact (smul_sub _ _ _).symm
      _ = _ := by
          rw [← Cycle.integral_sub (continuousOn_resolvent_apply hCT (x : E))
            (continuousOn_resolvent_apply hCA (x : E))]
  rw [hsub_eq, norm_smul, norm_two_pi_I_inv]
  have hpt : ∀ z ∈ Cycle.trace C,
      ‖resolvent T z (x : E) - resolvent A z (x : E)‖ ≤
        M ^ 2 * ‖(T - A).comp M₀.subtypeL‖ * ‖(x : E)‖ := fun z hz ↦ by
    have hzT := Cycle.isIn_iff.mp hCT hz; have hzA := Cycle.isIn_iff.mp hCA hz
    have hRx_mem : resolvent T z (x : E) ∈ M₀ := by
      have hcomm := DFunLike.congr_fun (LinearPMap.rieszProjection_comm_resolvent
        hC.isIn_resolventSet ((mem_resolventSet_toPMap_top_iff T z).mpr hzT)) (x : E)
      simp only [mul_apply_eq_comp, resolvent_toPMap_top T hzT] at hcomm
      refine ⟨resolvent T z (x : E), ?_⟩
      change ((T.toLinearMap.toPMap ⊤).rieszProjection C) (resolvent T z (x : E)) = _
      rw [hcomm, hxE₀]
    have hdiff : resolvent T z (x : E) - resolvent A z (x : E) =
        resolvent A z (((T - A).comp M₀.subtypeL) ⟨resolvent T z (x : E), hRx_mem⟩) := by
      simpa only [sub_apply, mul_apply_eq_comp, comp_apply, Submodule.coe_subtypeL,
        Submodule.subtype_apply] using DFunLike.congr_fun (resolvent_sub_resolvent hzT hzA) (x : E)
    rw [hdiff]
    calc ‖resolvent A z (((T - A).comp M₀.subtypeL) ⟨resolvent T z (x : E), hRx_mem⟩)‖
        ≤ ‖resolvent A z‖ * ‖((T - A).comp M₀.subtypeL) ⟨resolvent T z (x : E), hRx_mem⟩‖ :=
          le_opNorm _ _
      _ ≤ M * (‖(T - A).comp M₀.subtypeL‖ * ‖resolvent T z (x : E)‖) :=
          mul_le_mul (hresA z hz) (((T - A).comp M₀.subtypeL).le_opNorm _) (norm_nonneg _) hM
      _ ≤ M * (‖(T - A).comp M₀.subtypeL‖ * (M * ‖(x : E)‖)) := by
          gcongr; exact ((resolvent T z).le_opNorm (x : E)).trans
            (mul_le_mul_of_nonneg_right (hresT z hz) (norm_nonneg _))
      _ = M ^ 2 * ‖(T - A).comp M₀.subtypeL‖ * ‖(x : E)‖ := by ring
  refine (mul_le_mul_of_nonneg_left
    (Cycle.norm_integral_le_of_norm_le_const hpt) (by positivity)).trans_eq ?_
  unfold cycleLength; ring

private lemma spectralPartOnRange_isUnit_data {T : E →L[ℂ] E} (hT : IsCompactOperator T)
    {l₀ : ℂ} (hl₀ : l₀ ∈ spectrum ℂ T \ {0})
    {C : Cycle} (hC : (T.toLinearMap.toPMap ⊤).IsSpectralCycle {l₀} C)
    (h0tr : (0 : ℂ) ∉ Cycle.trace C) (h0w : Cycle.windingNumber 0 C = 0) :
    let M₀ := LinearMap.range ((T.toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap
    FiniteDimensional ℂ M₀ ∧ 0 < Module.finrank ℂ M₀ ∧
      ∃ T₀_inv : M₀ →L[ℂ] M₀, 0 < ‖T₀_inv‖ ∧
        (∀ x : M₀, T (T₀_inv x : E) = (x : E)) ∧
        (∀ x : M₀, T₀_inv (LinearPMap.spectralPartOnRange hC x) = x) ∧
        (∀ B : E →L[ℂ] E, ‖B.comp M₀.subtypeL‖ ≤ ‖T₀_inv‖ * ‖(B * T).comp M₀.subtypeL‖) := by
  intro M₀; let E₀ := (T.toLinearMap.toPMap ⊤).rieszProjection C
  have hCT : C.IsIn (resolventSet ℂ T) := Cycle.isIn_iff.mpr fun z hz ↦
    (mem_resolventSet_toPMap_top_iff T z).mp (Cycle.isIn_iff.mp hC.isIn_resolventSet hz)
  have hE₀_comp : IsCompactOperator E₀ := by
    dsimp only [E₀]; rw [rieszProjection_eq_mul_rieszIntegral_inv hCT h0tr h0w]
    exact hT.mul_right _
  have hE₀_idem : IsIdempotentElem E₀ := LinearPMap.rieszProjection_mul_self hC
  have hfd : FiniteDimensional ℂ M₀ := by
    let P_M : E →L[ℂ] M₀ := E₀.codRestrict M₀ fun x ↦ ⟨x, rfl⟩
    have hcomp : ((P_M.comp M₀.subtypeL : M₀ →L[ℂ] M₀) : M₀ → M₀) = id := by
      ext y; obtain ⟨u, hu⟩ := y.2
      exact (hu ▸ DFunLike.congr_fun hE₀_idem.eq u : E₀ (y : E) = (y : E))
    have hPM : IsCompactOperator (P_M : E → M₀) := by
      obtain ⟨K, hK, hPK⟩ := hE₀_comp.image_closedBall_subset_compact 1
      refine (isCompactOperator_iff_image_closedBall_subset_compact (P_M : E →ₗ[ℂ] M₀) one_pos).mpr
        ⟨Subtype.val ⁻¹' K, ?_, fun _ ⟨x, hx, hxy⟩ ↦ hxy ▸ hPK ⟨x, hx, rfl⟩⟩
      have heq : (M₀ : Set E) = {x : E | E₀ x = x} :=
        Set.ext fun x ↦ ⟨fun ⟨u, hu⟩ ↦ hu ▸ DFunLike.congr_fun hE₀_idem.eq u, fun hx ↦ ⟨x, hx⟩⟩
      exact ((heq ▸ isClosed_eq E₀.continuous continuous_id).isClosedEmbedding_subtypeVal
        ).isCompact_preimage hK
    exact FiniteDimensional.of_isCompactOperator_id (hcomp ▸ hPM.comp_clm M₀.subtypeL)
  have hpos : 0 < Module.finrank ℂ M₀ := by
    by_contra h0; rw [not_lt, Nat.le_zero] at h0
    have hsub : Subsingleton M₀ := Module.finrank_zero_iff.mp h0
    apply LinearPMap.rieszProjection_ne_zero_of_nonempty hC (singleton_nonempty l₀)
    ext x; exact congrArg Subtype.val (Subsingleton.elim (⟨E₀ x, ⟨x, rfl⟩⟩ : M₀) 0)
  have hnt : Nontrivial M₀ := Module.nontrivial_of_finrank_pos hpos
  let T₀ : M₀ →L[ℂ] M₀ := LinearPMap.spectralPartOnRange hC
  have hT₀_unit : IsUnit T₀ := by
    have h0_not_spec : (0 : ℂ) ∉ spectrum ℂ T₀ := by
      rw [LinearPMap.spectrum_spectralPartOnRange hC, mem_singleton_iff]; exact Ne.symm hl₀.2
    have h0_res : IsUnit (algebraMap ℂ (M₀ →L[ℂ] M₀) 0 - T₀) :=
      by_contra fun hnot ↦ h0_not_spec (spectrum.mem_iff.mpr hnot)
    rw [map_zero, zero_sub] at h0_res
    exact (IsUnit.neg_iff T₀).mp h0_res
  let T₀_inv : M₀ →L[ℂ] M₀ := ↑(hT₀_unit.unit⁻¹)
  have hT_inv_apply : ∀ x : M₀, T (T₀_inv x : E) = (x : E) := fun x ↦ by
    have hval := congrArg Subtype.val (DFunLike.congr_fun hT₀_unit.mul_val_inv x)
    change (T₀ (T₀_inv x) : E) = (x : E) at hval
    rwa [LinearPMap.coe_spectralPartOnRange_apply] at hval
  have hT₀_inv_pos : 0 < ‖T₀_inv‖ := by
    obtain ⟨x, hx0⟩ := exists_ne (0 : M₀)
    have hx_pos : 0 < ‖(x : E)‖ := norm_pos_iff.mpr fun h ↦ hx0 (Subtype.ext h)
    have hle : ‖(x : E)‖ ≤ ‖T‖ * (‖T₀_inv‖ * ‖(x : E)‖) := by
      calc ‖(x : E)‖ = ‖T (T₀_inv x : E)‖ := by rw [hT_inv_apply x]
        _ ≤ ‖T‖ * ‖(T₀_inv x : E)‖ := T.le_opNorm _
        _ ≤ ‖T‖ * (‖T₀_inv‖ * ‖(x : E)‖) := by
            gcongr; simpa only [Submodule.norm_coe] using T₀_inv.le_opNorm x
    exact lt_of_le_of_ne (norm_nonneg T₀_inv) fun h0 ↦ by
      rw [← h0, zero_mul, mul_zero] at hle
      linarith
  refine ⟨hfd, hpos, T₀_inv, hT₀_inv_pos, hT_inv_apply,
    fun x ↦ DFunLike.congr_fun hT₀_unit.val_inv_mul x, fun B ↦ ?_⟩
  refine (B.comp M₀.subtypeL).opNorm_le_bound (by positivity) fun x ↦ ?_
  calc ‖(B.comp M₀.subtypeL) x‖ = ‖((B * T).comp M₀.subtypeL) (T₀_inv x)‖ := by
        change ‖B (x : E)‖ = ‖B (T (T₀_inv x : E))‖; rw [hT_inv_apply x]
    _ ≤ ‖(B * T).comp M₀.subtypeL‖ * ‖T₀_inv x‖ := ((B * T).comp M₀.subtypeL).le_opNorm _
    _ ≤ ‖(B * T).comp M₀.subtypeL‖ * (‖T₀_inv‖ * ‖x‖) := by gcongr; exact T₀_inv.le_opNorm x
    _ = ‖T₀_inv‖ * ‖(B * T).comp M₀.subtypeL‖ * ‖x‖ := by ring

omit [CompleteSpace E] in
private lemma exists_trace_bound_of_finiteDimensional (M : Type*) [NormedAddCommGroup M]
    [NormedSpace ℂ M] [FiniteDimensional ℂ M] :
    ∃ C_tr > 0, ∀ (U : M →ₗ[ℂ] M) {B : ℝ}, 0 ≤ B → (∀ x : M, ‖U x‖ ≤ B * ‖x‖) →
      ‖LinearMap.trace ℂ M U‖ ≤ C_tr * B := by
  let m := Module.finrank ℂ M; let b := Module.finBasis ℂ M
  let coordL : Fin m → M →L[ℂ] ℂ := fun j ↦
    { toLinearMap := b.coord j, cont := LinearMap.continuous_of_finiteDimensional _ }
  refine ⟨(∑ i : Fin m, ‖coordL i‖ * ‖b i‖) + 1, by positivity, fun U {B} hB hU ↦ ?_⟩
  rw [LinearMap.trace_eq_matrix_trace ℂ b U, Matrix.trace]
  calc ‖∑ i : Fin m, LinearMap.toMatrix b b U i i‖
      ≤ ∑ i : Fin m, ‖LinearMap.toMatrix b b U i i‖ := norm_sum_le _ _
    _ ≤ ∑ i : Fin m, ‖coordL i‖ * ‖b i‖ * B := Finset.sum_le_sum fun i _ ↦ by
        have hentry : LinearMap.toMatrix b b U i i = coordL i (U (b i)) := by
          rw [LinearMap.toMatrix_apply]; rfl
        rw [hentry]
        calc ‖coordL i (U (b i))‖ ≤ ‖coordL i‖ * ‖U (b i)‖ := (coordL i).le_opNorm _
          _ ≤ ‖coordL i‖ * (B * ‖b i‖) := mul_le_mul_of_nonneg_left (hU (b i)) (norm_nonneg _)
          _ = ‖coordL i‖ * ‖b i‖ * B := by ring
    _ = (∑ i : Fin m, ‖coordL i‖ * ‖b i‖) * B := by rw [Finset.sum_mul]
    _ ≤ ((∑ i : Fin m, ‖coordL i‖ * ‖b i‖) + 1) * B := by gcongr; linarith

private lemma osborn_resolvent_isomorphism_data
    {T : E →L[ℂ] E} (hT : IsCompactOperator T)
    {A : ℕ → E →L[ℂ] E} (hA : IsCollectivelyCompact (Set.range A))
    (hlim : ∀ x, Tendsto (fun n ↦ A n x) atTop (𝓝 (T x)))
    {l₀ : ℂ} (hl₀ : l₀ ∈ spectrum ℂ T \ {0})
    {C : Cycle} (hC : (T.toLinearMap.toPMap ⊤).IsSpectralCycle {l₀} C)
    (h0tr : (0 : ℂ) ∉ Cycle.trace C) (h0w : Cycle.windingNumber 0 C = 0) :
    let M₀ := LinearMap.range ((T.toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap
    ∃ (T₀_inv : M₀ →L[ℂ] M₀) (M K_E C₀ C_inv C_Δ : ℝ),
      FiniteDimensional ℂ M₀ ∧ 0 < Module.finrank ℂ M₀ ∧
      0 < ‖T₀_inv‖ ∧ 0 < M ∧ 0 < K_E ∧ 0 < C₀ ∧ 0 < C_inv ∧ 0 ≤ C_Δ ∧
      (∀ x : M₀, T (T₀_inv x : E) = (x : E)) ∧
      (∀ x : M₀, T₀_inv (LinearPMap.spectralPartOnRange hC x) = x) ∧
      (∀ B : E →L[ℂ] E, ‖B.comp M₀.subtypeL‖ ≤ ‖T₀_inv‖ * ‖(B * T).comp M₀.subtypeL‖) ∧
      (∀ z ∈ Cycle.trace C, ‖resolvent T z‖ ≤ M) ∧
      (∀ z ∈ Cycle.trace C, ‖z⁻¹‖ ≤ C_inv) ∧
      (∀ n, ‖T - A n‖ ≤ C_Δ) ∧
      ∀ᶠ n in atTop,
        let E_n := ((A n).toLinearMap.toPMap ⊤).rieszProjection C
        let M_n := LinearMap.range E_n.toLinearMap
        C.IsIn (resolventSet ℂ (A n)) ∧
        (∀ z ∈ Cycle.trace C, ‖resolvent (A n) z‖ ≤ M) ∧
        (∃ W_n : Set ℂ, ((A n).toLinearMap.toPMap ⊤).IsSpectralCycle W_n C) ∧
        Module.finrank ℂ M_n = Module.finrank ℂ M₀ ∧
        ‖E_n‖ ≤ K_E ∧
        C₀ * ‖(T - A n).comp M₀.subtypeL‖ ≤ 1 / 2 ∧
        K_E * ‖(T - A n).comp M₀.subtypeL‖ ≤ (4 * ‖T₀_inv‖)⁻¹ ∧
        (∀ x : M₀,
          ‖(x : E) - E_n (x : E)‖ ≤ (C₀ * ‖(T - A n).comp M₀.subtypeL‖) * ‖(x : E)‖) ∧
        ∃ J_n : M₀ ≃ₗ[ℂ] M_n, ∀ x : M₀, (J_n x : E) = E_n (x : E) := by
  intro M₀
  obtain ⟨hfd₀, hpos₀, T₀_inv, hT₀_inv_pos, hT_inv_apply, hT_left_inv, hfactor⟩ :=
    spectralPartOnRange_isUnit_data hT hl₀ hC h0tr h0w
  have hCT : C.IsIn (resolventSet ℂ T) := Cycle.isIn_iff.mpr fun z hz ↦
    (mem_resolventSet_toPMap_top_iff T z).mp (Cycle.isIn_iff.mp hC.isIn_resolventSet hz)
  obtain ⟨M₀_raw, hM₀_raw⟩ := (Cycle.isCompact_trace C).exists_bound_of_continuousOn
    (((T.toLinearMap.toPMap ⊤).analyticOnNhd_resolvent.continuousOn.mono
      (Cycle.isIn_iff.mp hC.isIn_resolventSet)).congr fun z hz ↦
      (resolvent_toPMap_top T (Cycle.isIn_iff.mp hCT hz)).symm)
  obtain ⟨M₁, hM₁_pos, hres₁⟩ := eventually_subset_resolventSet_and_norm_resolvent_le_of_mem
    univ_mem (by simpa using hA) hT hlim (Cycle.isCompact_trace C) (Cycle.isIn_iff.mp hCT)
  obtain ⟨C_inv_raw, hC_inv_raw⟩ := (Cycle.isCompact_trace C).exists_bound_of_continuousOn
    (continuousOn_inv₀.mono fun z hz hzeq ↦ h0tr (hzeq ▸ hz))
  obtain ⟨C_A, hC_A_nonneg, hCA_bound⟩ := hA.uniformBounded
  set M : ℝ := max (max M₀_raw 1) M₁
  have hM_pos : 0 < M := lt_of_lt_of_le hM₁_pos (le_max_right _ _)
  have hresT : ∀ z ∈ Cycle.trace C, ‖resolvent T z‖ ≤ M := fun z hz ↦
    ((hM₀_raw z hz).trans (le_max_left _ _)).trans (le_max_left _ _)
  set C_inv : ℝ := max C_inv_raw 1
  have hC_inv_pos : 0 < C_inv := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hC_inv : ∀ z ∈ Cycle.trace C, ‖z⁻¹‖ ≤ C_inv := fun z hz ↦
    (hC_inv_raw z hz).trans (le_max_left _ _)
  set C_Δ : ℝ := ‖T‖ + C_A; have hC_Δ : 0 ≤ C_Δ := add_nonneg (norm_nonneg T) hC_A_nonneg
  have hL_nonneg : 0 ≤ cycleLength C := cycleLength_nonneg C
  set K_E : ℝ := (2 * Real.pi)⁻¹ * (cycleLength C * M) + 1; have hK_E_pos : 0 < K_E := by positivity
  set C₀ : ℝ := max 1 ((2 * Real.pi)⁻¹ * cycleLength C * M ^ 2)
  have hC₀_pos : 0 < C₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨T₀_inv, M, K_E, C₀, C_inv, C_Δ, hfd₀, hpos₀, hT₀_inv_pos, hM_pos, hK_E_pos, hC₀_pos,
    hC_inv_pos, hC_Δ, hT_inv_apply, hT_left_inv, hfactor, hresT, hC_inv,
    fun n ↦ (norm_sub_le T (A n)).trans (add_le_add le_rfl (hCA_bound (A n) (mem_range_self n))),
    ?_⟩
  have hprod_tendsto : Tendsto (fun n ↦ ‖(T - A n) * T‖) atTop (𝓝 0) := by
    simpa only [← neg_sub (A _) T, neg_mul, norm_neg] using tendsto_norm_sub_comp_self hA hT hlim
  have hsmall_ev : ∀ᶠ n in atTop,
      C₀ * ‖(T - A n).comp M₀.subtypeL‖ ≤ 1 / 2 ∧
        K_E * ‖(T - A n).comp M₀.subtypeL‖ ≤ (4 * ‖T₀_inv‖)⁻¹ := by
    filter_upwards [hprod_tendsto.eventually (Iio_mem_nhds
      (lt_min (by positivity : (0 : ℝ) < (2 * C₀ * ‖T₀_inv‖)⁻¹)
        (by positivity : (0 : ℝ) < (4 * ‖T₀_inv‖ ^ 2 * K_E)⁻¹)))] with n hn
    have h1 : ‖(T - A n).comp M₀.subtypeL‖ ≤ ‖T₀_inv‖ * ‖(T - A n) * T‖ :=
      (hfactor (T - A n)).trans (mul_le_mul_of_nonneg_left ((opNorm_comp_le _ _).trans
        (mul_le_of_le_one_right (norm_nonneg _) (Submodule.norm_subtypeL_le M₀))) hT₀_inv_pos.le)
    refine ⟨?_, ?_⟩
    · have hhn := hn.le.trans (min_le_left _ _)
      exact ((mul_le_mul_of_nonneg_left h1 hC₀_pos.le).trans
        ((mul_assoc _ _ _).symm.trans_le
          (mul_le_mul_of_nonneg_left hhn (by positivity)))).trans_eq
        (by field_simp [hC₀_pos.ne', hT₀_inv_pos.ne'])
    · have hhn := hn.le.trans (min_le_right _ _)
      exact ((mul_le_mul_of_nonneg_left h1 hK_E_pos.le).trans
        ((mul_assoc _ _ _).symm.trans_le
          (mul_le_mul_of_nonneg_left hhn (by positivity)))).trans_eq
        (by field_simp [hK_E_pos.ne', hT₀_inv_pos.ne'])
  filter_upwards [hres₁, eventually_isSpectralCycle_of_isCollectivelyCompact hA hT hlim hC,
    eventually_finrank_range_rieszProjection_eq hA hT hlim hC h0tr h0w,
    hsmall_ev] with n ⟨hCA_sub, hresA₁⟩ hCn hfin_eq ⟨hη₁, hη₂⟩ E_n M_n
  have hCA : C.IsIn (resolventSet ℂ (A n)) := Cycle.isIn_iff.mpr hCA_sub
  have hresA : ∀ z ∈ Cycle.trace C, ‖resolvent (A n) z‖ ≤ M := fun z hz ↦
    (hresA₁ z hz).trans (le_max_right _ _)
  have happrox : ∀ x : M₀,
      ‖(x : E) - E_n (x : E)‖ ≤ (C₀ * ‖(T - A n).comp M₀.subtypeL‖) * ‖(x : E)‖ := fun x ↦
    (norm_rieszProjection_sub_apply_le hC hCA hM_pos.le hresT hresA x).trans
      (by gcongr; exact le_max_right _ _)
  let J_lin : M₀ →ₗ[ℂ] M_n :=
    { toFun := fun x ↦ ⟨E_n (x : E), ⟨(x : E), rfl⟩⟩
      map_add' := fun x y ↦ Subtype.ext (E_n.map_add (x : E) (y : E))
      map_smul' := fun c x ↦ Subtype.ext (E_n.map_smul c (x : E)) }
  have hJ_inj : Function.Injective J_lin := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']; intro x hx
    have h1 := happrox x
    have hx0 : E_n (x : E) = 0 := congrArg Subtype.val hx
    rw [hx0, sub_zero] at h1
    exact Subtype.ext (norm_eq_zero.mp (by
      linarith [h1.trans (mul_le_mul_of_nonneg_right hη₁ (norm_nonneg _)), norm_nonneg (x : E)]))
  have hfin_Mn : FiniteDimensional ℂ M_n := Module.finite_of_finrank_pos (hfin_eq ▸ hpos₀)
  let J_n : M₀ ≃ₗ[ℂ] M_n :=
    LinearEquiv.ofBijective J_lin (bijective_of_injective_of_finrank_eq hfin_eq.symm hJ_inj)
  exact ⟨hCA, hresA, ⟨_, hCn⟩, hfin_eq,
    (norm_rieszProjection_le_of_norm_resolvent_le hCA hresA).trans (by dsimp only [K_E]; linarith),
    hη₁, hη₂, happrox, J_n, fun _ ↦ rfl⟩

/-- **Osborn's Banach-space subspace gap bound:** for a compact operator `T : E →L[ℂ] E`, a
collectively compact sequence `A : ℕ → E →L[ℂ] E` converging strongly to `T`, and a spectral
cycle `C` isolating `{l₀} ⊆ spectrum ℂ T \ {0}` with `0 ∉ Cycle.trace C` and
`Cycle.windingNumber 0 C = 0`, eventually `Module.finrank ℂ M_n = Module.finrank ℂ M_0` and
`PaperLib.Submodule.banachGap M_0 M_n` is bounded by constant multiples of
`‖(T - A n).comp M_0.subtypeL‖` and `‖((T - A n) * T).comp M_0.subtypeL‖`. -/
theorem banachGap_range_rieszProjection_le_of_isCollectivelyCompact
    {T : E →L[ℂ] E} (hT : IsCompactOperator T)
    {A : ℕ → E →L[ℂ] E} (hA : IsCollectivelyCompact (Set.range A))
    (hlim : ∀ x, Tendsto (fun n ↦ A n x) atTop (𝓝 (T x)))
    {l₀ : ℂ} (hl₀ : l₀ ∈ spectrum ℂ T \ {0})
    {C : Cycle} (hC : (T.toLinearMap.toPMap ⊤).IsSpectralCycle {l₀} C)
    (h0tr : (0 : ℂ) ∉ Cycle.trace C) (h0w : Cycle.windingNumber 0 C = 0) :
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ᶠ n in atTop,
      Module.finrank ℂ
          (LinearMap.range (((A n).toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap) =
        Module.finrank ℂ
          (LinearMap.range ((T.toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap) ∧
      PaperLib.Submodule.banachGap
          (LinearMap.range ((T.toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap)
          (LinearMap.range (((A n).toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap) ≤
        C₁ * ‖(T - A n).comp
          (LinearMap.range ((T.toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap).subtypeL‖ ∧
      C₁ * ‖(T - A n).comp
          (LinearMap.range ((T.toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap).subtypeL‖ ≤
        C₂ * ‖((T - A n) * T).comp
          (LinearMap.range ((T.toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap).subtypeL‖ := by
  let M₀ := LinearMap.range ((T.toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap
  obtain ⟨T₀_inv, _, _, C₀, _, _, _, _, hT₀_inv_pos, _, _, hC₀_pos, _, _, _, _, hfactor,
    _, _, _, hev⟩ := osborn_resolvent_isomorphism_data hT hA hlim hl₀ hC h0tr h0w
  set C₁ : ℝ := 2 * C₀; set C₂ : ℝ := 2 * C₀ * (‖T₀_inv‖ + 1)
  refine ⟨C₁, by positivity, C₂, by positivity, ?_⟩
  filter_upwards [hev] with n ⟨_, _, _, hfin_eq, _, hη₁, _, happrox, J_n, hJn_val⟩
  refine ⟨hfin_eq,
    (PaperLib.Submodule.banachGap_le_two_mul_of_linearEquiv_approx J_n (by positivity) hη₁
      fun x ↦ by rw [hJn_val x]; exact happrox x).trans_eq (by dsimp only [C₁, M₀]; ring), ?_⟩
  calc C₁ * ‖(T - A n).comp M₀.subtypeL‖
      ≤ C₁ * (‖T₀_inv‖ * ‖((T - A n) * T).comp M₀.subtypeL‖) :=
        mul_le_mul_of_nonneg_left (hfactor (T - A n)) (by positivity)
    _ ≤ C₁ * ((‖T₀_inv‖ + 1) * ‖((T - A n) * T).comp M₀.subtypeL‖) := by gcongr; linarith
    _ = C₂ * ‖((T - A n) * T).comp M₀.subtypeL‖ := by dsimp only [C₂, C₁]; ring

/-- **Osborn eigenvector approximation bound:** under the hypotheses of
`PaperLib.ContinuousLinearMap.banachGap_range_rieszProjection_le_of_isCollectivelyCompact`, there
exists `C₂ > 0` such that eventually every `ψ ∈ M_n` satisfies
`‖ψ - E_0 ψ‖ ≤ C₂ * ‖1 - E_0‖ * ‖((T - A n) * T).comp M_0.subtypeL‖ * ‖ψ‖`. -/
theorem norm_sub_rieszProjection_apply_le_of_isCollectivelyCompact
    {T : E →L[ℂ] E} (hT : IsCompactOperator T)
    {A : ℕ → E →L[ℂ] E} (hA : IsCollectivelyCompact (Set.range A))
    (hlim : ∀ x, Tendsto (fun n ↦ A n x) atTop (𝓝 (T x)))
    {l₀ : ℂ} (hl₀ : l₀ ∈ spectrum ℂ T \ {0})
    {C : Cycle} (hC : (T.toLinearMap.toPMap ⊤).IsSpectralCycle {l₀} C)
    (h0tr : (0 : ℂ) ∉ Cycle.trace C) (h0w : Cycle.windingNumber 0 C = 0) :
    ∃ C₂ > 0, ∀ᶠ n in atTop,
      ∀ ψ ∈ LinearMap.range (((A n).toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap,
        ‖ψ - (T.toLinearMap.toPMap ⊤).rieszProjection C ψ‖ ≤
          C₂ * ‖1 - (T.toLinearMap.toPMap ⊤).rieszProjection C‖ *
            ‖((T - A n) * T).comp
              (LinearMap.range ((T.toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap).subtypeL‖ *
            ‖ψ‖ := by
  obtain ⟨_, _, C₂, hC₂_pos, hev⟩ :=
    banachGap_range_rieszProjection_le_of_isCollectivelyCompact hT hA hlim hl₀ hC h0tr h0w
  refine ⟨C₂, hC₂_pos, ?_⟩
  filter_upwards [hev] with n ⟨_, hgap₁, hgap₂⟩ ψ hψ
  refine (norm_sub_idem_apply_le_banachGap (LinearPMap.rieszProjection_mul_self hC) hψ).trans ?_
  have hgap := hgap₁.trans hgap₂
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hgap (norm_nonneg _))
    (norm_nonneg _)).trans_eq (by ring)

/-- **Kulkarni's dual-free eigenvalue arithmetic-mean bound:** under collective compactness, there
exists `C_eig > 0` independent of `n` such that eventually
`‖l₀ - PaperLib.ContinuousLinearMap.rieszEigenvalueMean (A n) C‖ ≤
C_eig * ‖(A n * (T - A n) * T).comp M_0.subtypeL‖`. -/
theorem norm_rieszEigenvalueMean_sub_le_of_isCollectivelyCompact
    {T : E →L[ℂ] E} (hT : IsCompactOperator T)
    {A : ℕ → E →L[ℂ] E} (hA : IsCollectivelyCompact (Set.range A))
    (hlim : ∀ x, Tendsto (fun n ↦ A n x) atTop (𝓝 (T x)))
    {l₀ : ℂ} (hl₀ : l₀ ∈ spectrum ℂ T \ {0})
    {C : Cycle} (hC : (T.toLinearMap.toPMap ⊤).IsSpectralCycle {l₀} C)
    (h0tr : (0 : ℂ) ∉ Cycle.trace C) (h0w : Cycle.windingNumber 0 C = 0) :
    ∃ C_eig > 0, ∀ᶠ n in atTop,
      ‖l₀ - rieszEigenvalueMean (A n) C‖ ≤
        C_eig * ‖(A n * (T - A n) * T).comp
          (LinearMap.range ((T.toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap).subtypeL‖ := by
  let M₀ := LinearMap.range ((T.toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap
  obtain ⟨T₀_inv, _, K_E, C₀, _, _, hfd₀, hpos₀, hT₀_inv_pos, _, hK_E_pos, _, _, _,
    hT_inv_apply, hT_left_inv, _, _, _, _, hev⟩ :=
    osborn_resolvent_isomorphism_data hT hA hlim hl₀ hC h0tr h0w
  let m := Module.finrank ℂ M₀; have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hpos₀.ne'
  have htr₀ : LinearMap.trace ℂ M₀ (LinearPMap.spectralPartOnRange hC).toLinearMap =
      (m : ℂ) * l₀ := by
    have h := rieszEigenvalueMean_eq_of_isSpectralCycle hC hpos₀
    rw [rieszEigenvalueMean_eq_of_spectrum_eq_singleton hC hpos₀] at h
    calc LinearMap.trace ℂ M₀ (LinearPMap.spectralPartOnRange hC).toLinearMap
        = (m : ℂ) * (((m : ℂ))⁻¹ *
            LinearMap.trace ℂ M₀ (LinearPMap.spectralPartOnRange hC).toLinearMap) := by
          rw [← mul_assoc, mul_inv_cancel₀ hm_ne, one_mul]
      _ = (m : ℂ) * l₀ := by rw [← h]
  obtain ⟨C_tr, hC_tr_pos, htrace_bound⟩ := exists_trace_bound_of_finiteDimensional M₀
  set C_eig : ℝ := (m : ℝ)⁻¹ * C_tr * (4 * ‖T₀_inv‖ ^ 2 * K_E) + 1
  refine ⟨C_eig, by positivity, ?_⟩
  filter_upwards [hev] with n ⟨_, _, ⟨_, hCn⟩, hfin_eq, hEn_norm, hη₁, hη₂, happrox, _, _⟩
  let E_n := ((A n).toLinearMap.toPMap ⊤).rieszProjection C
  let M_n := LinearMap.range E_n.toLinearMap
  have hEn_lower : ∀ z : M₀, (1 / 2) * ‖(z : E)‖ ≤ ‖E_n (z : E)‖ := fun z ↦ by
    have hdiff := (happrox z).trans (mul_le_mul_of_nonneg_right hη₁ (norm_nonneg _))
    have htri : ‖(z : E)‖ ≤ ‖(z : E) - E_n (z : E)‖ + ‖E_n (z : E)‖ := by
      simpa using norm_add_le ((z : E) - E_n (z : E)) (E_n (z : E))
    linarith
  let V_n_lin : M₀ →ₗ[ℂ] M_n :=
    { toFun := fun x ↦ ⟨E_n (A n (x : E)), ⟨A n (x : E), rfl⟩⟩
      map_add' := fun x y ↦ Subtype.ext (by simp [map_add])
      map_smul' := fun c x ↦ Subtype.ext (by simp [map_smul]) }
  have hV_lower : ∀ x : M₀, (4 * ‖T₀_inv‖)⁻¹ * ‖(x : E)‖ ≤ ‖V_n_lin x‖ := fun x ↦ by
    let Tx : M₀ := LinearPMap.spectralPartOnRange hC x
    have hTx_val : (Tx : E) = T (x : E) := LinearPMap.coe_spectralPartOnRange_apply hC x
    have hx_le : ‖(x : E)‖ ≤ ‖T₀_inv‖ * ‖T (x : E)‖ := by
      calc ‖(x : E)‖ = ‖T₀_inv Tx‖ := by change ‖x‖ = _; rw [hT_left_inv x]
        _ ≤ ‖T₀_inv‖ * ‖Tx‖ := T₀_inv.le_opNorm Tx
        _ = ‖T₀_inv‖ * ‖T (x : E)‖ := by change ‖T₀_inv‖ * ‖(Tx : E)‖ = _; rw [hTx_val]
    have hETx : (2 * ‖T₀_inv‖)⁻¹ * ‖(x : E)‖ ≤ ‖E_n (T (x : E))‖ := by
      calc (2 * ‖T₀_inv‖)⁻¹ * ‖(x : E)‖ ≤ (2 * ‖T₀_inv‖)⁻¹ * (‖T₀_inv‖ * ‖T (x : E)‖) :=
            mul_le_mul_of_nonneg_left hx_le (by positivity)
        _ = (1 / 2) * ‖(Tx : E)‖ := by rw [hTx_val]; field_simp [hT₀_inv_pos.ne']
        _ ≤ ‖E_n (Tx : E)‖ := hEn_lower Tx
        _ = ‖E_n (T (x : E))‖ := by rw [hTx_val]
    have hsplit : E_n (T (x : E)) = E_n (A n (x : E)) + E_n (((T - A n).comp M₀.subtypeL) x) := by
      rw [← E_n.map_add]; congr 1; simp [sub_apply]
    have htri :
        ‖E_n (T (x : E))‖ ≤ ‖V_n_lin x‖ + K_E * ‖(T - A n).comp M₀.subtypeL‖ * ‖(x : E)‖ := by
      calc ‖E_n (T (x : E))‖ ≤ ‖E_n (A n (x : E))‖ + ‖E_n (((T - A n).comp M₀.subtypeL) x)‖ := by
            rw [hsplit]; exact norm_add_le _ _
        _ ≤ ‖V_n_lin x‖ + ‖E_n‖ * (‖(T - A n).comp M₀.subtypeL‖ * ‖(x : E)‖) :=
            add_le_add le_rfl ((E_n.le_opNorm _).trans (mul_le_mul_of_nonneg_left
              (((T - A n).comp M₀.subtypeL).le_opNorm x) (norm_nonneg _)))
        _ ≤ ‖V_n_lin x‖ + K_E * ‖(T - A n).comp M₀.subtypeL‖ * ‖(x : E)‖ := by
            rw [← mul_assoc]; gcongr
    have hsub : (4 * ‖T₀_inv‖)⁻¹ = (2 * ‖T₀_inv‖)⁻¹ - (4 * ‖T₀_inv‖)⁻¹ := by
      field_simp [hT₀_inv_pos.ne']; ring
    calc (4 * ‖T₀_inv‖)⁻¹ * ‖(x : E)‖
        = ((2 * ‖T₀_inv‖)⁻¹ - (4 * ‖T₀_inv‖)⁻¹) * ‖(x : E)‖ := by rw [← hsub]
      _ ≤ ((2 * ‖T₀_inv‖)⁻¹ - K_E * ‖(T - A n).comp M₀.subtypeL‖) * ‖(x : E)‖ := by gcongr
      _ = (2 * ‖T₀_inv‖)⁻¹ * ‖(x : E)‖ - K_E * ‖(T - A n).comp M₀.subtypeL‖ * ‖(x : E)‖ := by ring
      _ ≤ ‖V_n_lin x‖ := by linarith
  have hV_inj : Function.Injective V_n_lin := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']; intro x hx
    have hle := hV_lower x; rw [hx, norm_zero] at hle
    exact Subtype.ext (norm_eq_zero.mp (le_antisymm
      (nonpos_of_mul_nonpos_right hle (by positivity)) (norm_nonneg _)))
  have hfin_Mn : FiniteDimensional ℂ M_n := Module.finite_of_finrank_pos (hfin_eq ▸ hpos₀)
  let V_n : M₀ ≃ₗ[ℂ] M_n :=
    LinearEquiv.ofBijective V_n_lin (bijective_of_injective_of_finrank_eq hfin_eq.symm hV_inj)
  have hV_symm_bound : ∀ y : M_n, ‖V_n.symm y‖ ≤ (4 * ‖T₀_inv‖) * ‖y‖ := fun y ↦ by
    have h : (4 * ‖T₀_inv‖)⁻¹ * ‖(V_n.symm y : E)‖ ≤ ‖V_n (V_n.symm y)‖ := hV_lower (V_n.symm y)
    rw [V_n.apply_symm_apply y] at h
    exact (by change ‖(V_n.symm y : E)‖ = _; field_simp [hT₀_inv_pos.ne'] :
      ‖V_n.symm y‖ = (4 * ‖T₀_inv‖) * ((4 * ‖T₀_inv‖)⁻¹ * ‖(V_n.symm y : E)‖)).trans_le
      (mul_le_mul_of_nonneg_left h (by positivity))
  let A_n_M : M_n →ₗ[ℂ] M_n := (LinearPMap.spectralPartOnRange hCn).toLinearMap
  let U_n : M₀ →ₗ[ℂ] M₀ := (LinearPMap.spectralPartOnRange hC).toLinearMap - V_n.symm.conj A_n_M
  have hU_bound : ∀ x : M₀,
      ‖U_n x‖ ≤ (4 * ‖T₀_inv‖ ^ 2 * K_E * ‖(A n * (T - A n) * T).comp M₀.subtypeL‖) * ‖x‖ :=
    fun x ↦ by
      let defect : M_n := ⟨E_n (((A n * (T - A n) * T).comp M₀.subtypeL) (T₀_inv x)), ⟨_, rfl⟩⟩
      have hdef_eq : V_n ((LinearPMap.spectralPartOnRange hC).toLinearMap x) - A_n_M (V_n x) =
          defect := by
        apply Subtype.ext
        change E_n (A n ((LinearPMap.spectralPartOnRange hC x : M₀) : E)) -
          ((LinearPMap.spectralPartOnRange hCn (V_n x) : M_n) : E) =
          E_n (((A n * (T - A n) * T).comp M₀.subtypeL) (T₀_inv x))
        rw [LinearPMap.coe_spectralPartOnRange_apply, LinearPMap.coe_spectralPartOnRange_apply]
        have hcomm : A n (E_n (A n (x : E))) = E_n (A n (A n (x : E))) :=
          (LinearPMap.rieszProjection_apply_comm hCn.isIn_resolventSet
            ⟨A n (x : E), Submodule.mem_top⟩).symm
        change E_n (A n (T (x : E))) - A n (E_n (A n (x : E))) =
          E_n (A n ((T - A n) (T (T₀_inv x : E))))
        rw [hcomm, hT_inv_apply x, ← E_n.map_sub, ← (A n).map_sub]; rfl
      have hUx_eq : U_n x = V_n.symm defect := by
        dsimp only [U_n]
        rw [LinearMap.sub_apply, LinearEquiv.conj_apply, LinearMap.comp_apply,
          LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe, LinearEquiv.symm_symm,
          ← hdef_eq, sub_eq_iff_eq_add, ← map_add, sub_add_cancel, V_n.symm_apply_apply]
      rw [hUx_eq]; refine (hV_symm_bound defect).trans ?_
      refine (mul_le_mul_of_nonneg_left ((E_n.le_opNorm _).trans
        (mul_le_mul hEn_norm (((A n * (T - A n) * T).comp M₀.subtypeL).le_opNorm _ |>.trans
          (mul_le_mul_of_nonneg_left (T₀_inv.le_opNorm x) (norm_nonneg _)))
          (norm_nonneg _) hK_E_pos.le)) (by positivity)).trans_eq (by ring)
  have htr_U := htrace_bound U_n (by positivity) hU_bound
  have hmean_n : rieszEigenvalueMean (A n) C = ((m : ℂ))⁻¹ * LinearMap.trace ℂ M_n A_n_M := by
    have h := rieszEigenvalueMean_eq_of_isSpectralCycle hCn (hfin_eq ▸ hpos₀)
    simpa only [m, M_n, A_n_M, hfin_eq] using h
  have hdiff_id : (m : ℂ) * (l₀ - rieszEigenvalueMean (A n) C) = LinearMap.trace ℂ M₀ U_n := by
    rw [mul_sub, hmean_n, ← mul_assoc, mul_inv_cancel₀ hm_ne, one_mul, ← htr₀,
      ← LinearMap.trace_conj' A_n_M V_n.symm]; dsimp only [U_n]; rw [map_sub]
  have hm_r : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hpos₀.ne'
  have hnorm_diff : ‖l₀ - rieszEigenvalueMean (A n) C‖ =
      (m : ℝ)⁻¹ * ‖LinearMap.trace ℂ M₀ U_n‖ := by
    have h1 := congrArg norm hdiff_id; rw [norm_mul, Complex.norm_natCast] at h1
    exact (by rw [← mul_assoc, inv_mul_cancel₀ hm_r, one_mul] :
      ‖l₀ - rieszEigenvalueMean (A n) C‖ =
        (m : ℝ)⁻¹ * ((m : ℝ) * ‖l₀ - rieszEigenvalueMean (A n) C‖)).trans (by rw [h1])
  rw [hnorm_diff]
  calc (m : ℝ)⁻¹ * ‖LinearMap.trace ℂ M₀ U_n‖
      ≤ (m : ℝ)⁻¹ * (C_tr * (4 * ‖T₀_inv‖ ^ 2 * K_E *
          ‖(A n * (T - A n) * T).comp M₀.subtypeL‖)) :=
        mul_le_mul_of_nonneg_left htr_U (by positivity)
    _ = ((m : ℝ)⁻¹ * C_tr * (4 * ‖T₀_inv‖ ^ 2 * K_E)) *
          ‖(A n * (T - A n) * T).comp M₀.subtypeL‖ := by ring
    _ ≤ C_eig * ‖(A n * (T - A n) * T).comp M₀.subtypeL‖ :=
        mul_le_mul_of_nonneg_right (by dsimp only [C_eig]; linarith)
          (norm_nonneg ((A n * (T - A n) * T).comp M₀.subtypeL))

private lemma iterated_resolvent_diff_bound {T A : E →L[ℂ] E} {l₀ : ℂ} {C : Cycle}
    (hC : (T.toLinearMap.toPMap ⊤).IsSpectralCycle {l₀} C)
    (h0tr : (0 : ℂ) ∉ Cycle.trace C) (hCA : C.IsIn (resolventSet ℂ A))
    {T₀_inv : (LinearMap.range ((T.toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap) →L[ℂ]
      (LinearMap.range ((T.toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap)}
    (hT₀_inv_pos : 0 < ‖T₀_inv‖)
    (hT_inv_apply : ∀ x : LinearMap.range ((T.toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap,
      T (T₀_inv x : E) = (x : E))
    {M C_inv C_Δ : ℝ} (hM_pos : 0 < M) (hC_inv_pos : 0 < C_inv) (hC_Δ : 0 ≤ C_Δ)
    (hresT : ∀ z ∈ Cycle.trace C, ‖resolvent T z‖ ≤ M)
    (hresA : ∀ z ∈ Cycle.trace C, ‖resolvent A z‖ ≤ M)
    (hC_inv : ∀ z ∈ Cycle.trace C, ‖z⁻¹‖ ≤ C_inv)
    (hΔ_norm : ‖T - A‖ ≤ C_Δ)
    (x : LinearMap.range ((T.toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap) :
    let M₀ := LinearMap.range ((T.toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap
    ‖(x : E) - T (((A.toLinearMap.toPMap ⊤).rieszProjection C) (T₀_inv x : E))‖ ≤
      ((2 * Real.pi)⁻¹ * cycleLength C * (‖T₀_inv‖ ^ 2 * M) *
        (M + C_inv * ‖T‖ * M * C_Δ * M + C_inv * ‖T‖ * M) *
        (‖(T * (T - A) * T).comp M₀.subtypeL‖ + ‖((T - A) ^ 2 * T).comp M₀.subtypeL‖)) *
        ‖(x : E)‖ := by
  intro M₀
  let E₀ := (T.toLinearMap.toPMap ⊤).rieszProjection C
  let E_n := (A.toLinearMap.toPMap ⊤).rieszProjection C
  have hCT : C.IsIn (resolventSet ℂ T) := Cycle.isIn_iff.mpr fun z hz ↦
    (mem_resolventSet_toPMap_top_iff T z).mp (Cycle.isIn_iff.mp hC.isIn_resolventSet hz)
  let w : M₀ := T₀_inv x; have hw_val : T (w : E) = (x : E) := hT_inv_apply x
  have hwE₀ : E₀ (w : E) = (w : E) := by
    obtain ⟨u, hu⟩ := w.2; have hu' : E₀ u = (w : E) := hu
    rw [← hu', LinearPMap.rieszProjection_apply_idem hC]
  have hcontR₀ := continuousOn_resolvent_apply hCT (w : E)
  have hcontRA := continuousOn_resolvent_apply hCA (w : E)
  have hsub_it : (x : E) - T (E_n (w : E)) = (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
      Cycle.integral (fun s ↦ T (resolvent T s (w : E)) - T (resolvent A s (w : E))) C := by
    have h1 : (x : E) = T (E₀ (w : E)) := by rw [← hw_val, hwE₀]
    rw [h1, rieszProjection_apply_eq_integral hCT (w : E),
      rieszProjection_apply_eq_integral hCA (w : E), map_smul, map_smul, ← smul_sub,
      clm_cycleIntegral_comm T hcontR₀, clm_cycleIntegral_comm T hcontRA,
      ← Cycle.integral_sub (f := fun s ↦ T (resolvent T s (w : E)))
        (g := fun s ↦ T (resolvent A s (w : E)))
        (T.continuous.comp_continuousOn hcontR₀) (T.continuous.comp_continuousOn hcontRA)]
  rw [hsub_it, norm_smul, norm_two_pi_I_inv]
  have hpt : ∀ z ∈ Cycle.trace C,
      ‖T (resolvent T z (w : E)) - T (resolvent A z (w : E))‖ ≤
        (‖T₀_inv‖ ^ 2 * M * (M + C_inv * ‖T‖ * M * C_Δ * M + C_inv * ‖T‖ * M) *
          (‖(T * (T - A) * T).comp M₀.subtypeL‖ +
            ‖((T - A) ^ 2 * T).comp M₀.subtypeL‖)) * ‖(x : E)‖ := fun z hz ↦ by
    have hzT := Cycle.isIn_iff.mp hCT hz; have hzA := Cycle.isIn_iff.mp hCA hz
    have hRw_mem : resolvent T z (w : E) ∈ M₀ := by
      have hcomm := DFunLike.congr_fun (LinearPMap.rieszProjection_comm_resolvent
        hC.isIn_resolventSet ((mem_resolventSet_toPMap_top_iff T z).mpr hzT)) (w : E)
      simp only [mul_apply_eq_comp, resolvent_toPMap_top T hzT] at hcomm
      refine ⟨resolvent T z (w : E), ?_⟩
      change E₀ (resolvent T z (w : E)) = resolvent T z (w : E); rw [hcomm, hwE₀]
    let u : M₀ := T₀_inv ⟨resolvent T z (w : E), hRw_mem⟩
    have hu_eq : T (u : E) = resolvent T z (w : E) := hT_inv_apply ⟨_, hRw_mem⟩
    have hu_norm : ‖(u : E)‖ ≤ ‖T₀_inv‖ ^ 2 * M * ‖(x : E)‖ := by
      rw [Submodule.norm_coe u, Submodule.norm_coe x]
      calc ‖u‖ ≤ ‖T₀_inv‖ * ‖resolvent T z (w : E)‖ := T₀_inv.le_opNorm _
        _ ≤ ‖T₀_inv‖ * (M * ‖(w : E)‖) :=
            mul_le_mul_of_nonneg_left (((resolvent T z).le_opNorm (w : E)).trans
              (mul_le_mul_of_nonneg_right (hresT z hz) (norm_nonneg _))) hT₀_inv_pos.le
        _ ≤ ‖T₀_inv‖ * (M * (‖T₀_inv‖ * ‖x‖)) := by
            rw [Submodule.norm_coe w]
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (T₀_inv.le_opNorm x)
              hM_pos.le) hT₀_inv_pos.le
        _ = ‖T₀_inv‖ ^ 2 * M * ‖x‖ := by ring
    set Δ := T - A; set R₀ := resolvent T z; set R_A := resolvent A z
    have h2 : (algebraMap ℂ (E →L[ℂ] E) z - T) * R₀ = 1 := sub_mul_resolvent hzT
    have hres₁_id : R₀ - R_A = R_A * Δ * R₀ := resolvent_sub_resolvent hzT hzA
    have hR₀_comm : T * R₀ = R₀ * T := by
      have h2' : R₀ * (algebraMap ℂ (E →L[ℂ] E) z - T) = 1 := resolvent_mul_sub hzT
      have h2a := h2; rw [sub_mul, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul] at h2a
      rw [mul_sub, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one] at h2'
      exact sub_right_inj.mp (h2a.trans h2'.symm)
    have hR₀_exp : R₀ = z⁻¹ • (1 + T * R₀) := by
      have h2a := h2; rw [sub_mul, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul] at h2a
      rw [← eq_add_of_sub_eq h2a, smul_smul, inv_mul_cancel₀ fun h ↦ h0tr (h ▸ hz), one_smul]
    have hres₂_id : R₀ - R_A = R₀ * Δ * R₀ - R_A * Δ * R₀ * Δ * R₀ := by
      have hRA_eq : R_A = R₀ - R_A * Δ * R₀ :=
        eq_sub_of_add_eq' (sub_eq_iff_eq_add.mp hres₁_id).symm
      calc R₀ - R_A = (R₀ - R_A * Δ * R₀) * Δ * R₀ := by rw [← hRA_eq]; exact hres₁_id
        _ = R₀ * Δ * R₀ - R_A * Δ * R₀ * Δ * R₀ := by rw [sub_mul, sub_mul]
    have hT_res_id : T * (R₀ - R_A) =
        R₀ * (T * Δ) * R₀ -
          z⁻¹ • (T * R_A * (Δ ^ 2) * R₀ + T * R_A * Δ * R₀ * (T * Δ) * R₀) := by
      rw [hres₂_id, mul_sub, ← mul_assoc T (R₀ * Δ) R₀, ← mul_assoc T R₀ Δ, hR₀_comm]
      congr 1
      calc T * R_A * Δ * R₀ * (Δ * R₀)
          = (T * R_A * Δ) * ((z⁻¹ • (1 + T * R₀)) * (Δ * R₀)) := by
            rw [← hR₀_exp]; simp only [mul_assoc]
        _ = z⁻¹ • (T * R_A * (Δ ^ 2) * R₀ + T * R_A * Δ * R₀ * (T * Δ) * R₀) := by
            rw [smul_mul_assoc, mul_smul_comm]; congr 1
            simp only [mul_add, add_mul, sq, mul_assoc]
            rw [one_mul, ← mul_assoc T R₀ (Δ * R₀), hR₀_comm, mul_assoc R₀ T (Δ * R₀)]
    have happly : T (R₀ (w : E)) - T (R_A (w : E)) =
        R₀ (((T * Δ * T).comp M₀.subtypeL) u) -
          z⁻¹ • ((T * R_A) (((Δ ^ 2 * T).comp M₀.subtypeL) u) +
            (T * R_A * Δ * R₀) (((T * Δ * T).comp M₀.subtypeL) u)) := by
      have h := DFunLike.congr_fun hT_res_id (w : E)
      simp only [mul_apply_eq_comp, sub_apply, smul_apply, add_apply, comp_apply,
        Submodule.coe_subtypeL, map_sub, ← hu_eq] at h ⊢; exact h
    rw [happly]
    set N₁ := ‖(T * Δ * T).comp M₀.subtypeL‖; set N₂ := ‖(Δ ^ 2 * T).comp M₀.subtypeL‖
    have ht1 : ‖R₀ (((T * Δ * T).comp M₀.subtypeL) u)‖ ≤ M * N₁ * ‖(u : E)‖ := by
      rw [Submodule.norm_coe u]; exact (R₀.le_opNorm _).trans ((mul_le_mul (hresT z hz)
        (((T * Δ * T).comp M₀.subtypeL).le_opNorm u) (norm_nonneg _) hM_pos.le).trans_eq (by ring))
    have ht2 : ‖(T * R_A) (((Δ ^ 2 * T).comp M₀.subtypeL) u)‖ ≤ ‖T‖ * M * N₂ * ‖(u : E)‖ := by
      rw [Submodule.norm_coe u]; exact ((T * R_A).le_opNorm _).trans ((mul_le_mul
        ((norm_mul_le T R_A).trans (mul_le_mul_of_nonneg_left (hresA z hz) (norm_nonneg T)))
        (((Δ ^ 2 * T).comp M₀.subtypeL).le_opNorm u) (norm_nonneg _) (by positivity)).trans_eq
        (by ring))
    have hop : ‖T * R_A * Δ * R₀‖ ≤ ‖T‖ * M * C_Δ * M :=
      ((norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
        (mul_le_mul ((norm_mul_le T R_A).trans (mul_le_mul_of_nonneg_left (hresA z hz)
          (norm_nonneg T))) hΔ_norm (norm_nonneg _) (by positivity)))
        (hresT z hz) (norm_nonneg _) (by positivity))).trans_eq (by ring)
    have ht3 : ‖(T * R_A * Δ * R₀) (((T * Δ * T).comp M₀.subtypeL) u)‖ ≤
        ‖T‖ * M * C_Δ * M * N₁ * ‖(u : E)‖ := by
      rw [Submodule.norm_coe u]; exact ((T * R_A * Δ * R₀).le_opNorm _).trans ((mul_le_mul hop
        (((T * Δ * T).comp M₀.subtypeL).le_opNorm u) (norm_nonneg _) (by positivity)).trans_eq
        (by ring))
    have hterm2 : ‖z⁻¹ • ((T * R_A) (((Δ ^ 2 * T).comp M₀.subtypeL) u) +
          (T * R_A * Δ * R₀) (((T * Δ * T).comp M₀.subtypeL) u))‖ ≤
        C_inv * (‖T‖ * M * N₂ * ‖(u : E)‖ + ‖T‖ * M * C_Δ * M * N₁ * ‖(u : E)‖) := by
      rw [norm_smul]
      exact mul_le_mul (hC_inv z hz) ((norm_add_le _ _).trans (add_le_add ht2 ht3))
        (norm_nonneg _) hC_inv_pos.le
    calc ‖R₀ (((T * Δ * T).comp M₀.subtypeL) u) -
          z⁻¹ • ((T * R_A) (((Δ ^ 2 * T).comp M₀.subtypeL) u) +
            (T * R_A * Δ * R₀) (((T * Δ * T).comp M₀.subtypeL) u))‖
        ≤ M * N₁ * ‖(u : E)‖ + C_inv * (‖T‖ * M * N₂ * ‖(u : E)‖ +
            ‖T‖ * M * C_Δ * M * N₁ * ‖(u : E)‖) := (norm_sub_le _ _).trans (add_le_add ht1 hterm2)
      _ = (M * N₁ + C_inv * ‖T‖ * M * C_Δ * M * N₁ + C_inv * ‖T‖ * M * N₂) * ‖(u : E)‖ := by ring
      _ ≤ ((M + C_inv * ‖T‖ * M * C_Δ * M + C_inv * ‖T‖ * M) * (N₁ + N₂)) *
          (‖T₀_inv‖ ^ 2 * M * ‖(x : E)‖) := by
        refine mul_le_mul ?_ hu_norm (norm_nonneg _) (by positivity)
        have hN₁ : 0 ≤ N₁ := norm_nonneg ((T * Δ * T).comp M₀.subtypeL)
        have hN₂ : 0 ≤ N₂ := norm_nonneg ((Δ ^ 2 * T).comp M₀.subtypeL)
        nlinarith [mul_nonneg hC_inv_pos.le (mul_nonneg (norm_nonneg T) hM_pos.le),
          mul_nonneg (mul_nonneg hC_inv_pos.le (mul_nonneg (norm_nonneg T) hM_pos.le))
            (mul_nonneg hC_Δ hM_pos.le)]
      _ = ‖T₀_inv‖ ^ 2 * M * (M + C_inv * ‖T‖ * M * C_Δ * M + C_inv * ‖T‖ * M) *
          (N₁ + N₂) * ‖(x : E)‖ := by ring
  refine (mul_le_mul_of_nonneg_left
    (Cycle.norm_integral_le_of_norm_le_const hpt) (by positivity)).trans_eq ?_
  unfold cycleLength; ring

/-- **General iterated spectral-subspace gap bound:** under collective compactness, there exists
`C_it > 0` independent of `n` such that eventually `Module.finrank ℂ (M_n.map T.toLinearMap) =
Module.finrank ℂ M_0` and
`PaperLib.Submodule.banachGap M_0 (M_n.map T.toLinearMap) ≤
C_it * (‖(T * (T - A n) * T).comp M_0.subtypeL‖ + ‖((T - A n) ^ 2 * T).comp M_0.subtypeL‖)`. -/
theorem banachGap_image_range_rieszProjection_le_of_isCollectivelyCompact
    {T : E →L[ℂ] E} (hT : IsCompactOperator T)
    {A : ℕ → E →L[ℂ] E} (hA : IsCollectivelyCompact (Set.range A))
    (hlim : ∀ x, Tendsto (fun n ↦ A n x) atTop (𝓝 (T x)))
    {l₀ : ℂ} (hl₀ : l₀ ∈ spectrum ℂ T \ {0})
    {C : Cycle} (hC : (T.toLinearMap.toPMap ⊤).IsSpectralCycle {l₀} C)
    (h0tr : (0 : ℂ) ∉ Cycle.trace C) (h0w : Cycle.windingNumber 0 C = 0) :
    ∃ C_it > 0, ∀ᶠ n in atTop,
      Module.finrank ℂ
          ((LinearMap.range (((A n).toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap).map
            T.toLinearMap) =
        Module.finrank ℂ
          (LinearMap.range ((T.toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap) ∧
      PaperLib.Submodule.banachGap
          (LinearMap.range ((T.toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap)
          ((LinearMap.range (((A n).toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap).map
            T.toLinearMap) ≤
        C_it * (‖(T * (T - A n) * T).comp
              (LinearMap.range
                ((T.toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap).subtypeL‖ +
          ‖((T - A n) ^ 2 * T).comp
              (LinearMap.range
                ((T.toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap).subtypeL‖) := by
  let M₀ := LinearMap.range ((T.toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap
  obtain ⟨T₀_inv, M, _, _, C_inv, C_Δ, _, _, hT₀_inv_pos, hM_pos, _, _, hC_inv_pos, hC_Δ,
    hT_inv_apply, hT_left_inv, _, hresT, hC_inv, hΔ_bound, hev⟩ :=
    osborn_resolvent_isomorphism_data hT hA hlim hl₀ hC h0tr h0w
  have hL_nonneg : 0 ≤ cycleLength C := cycleLength_nonneg C
  set K₀ : ℝ := (2 * Real.pi)⁻¹ * cycleLength C * (‖T₀_inv‖ ^ 2 * M) *
    (M + C_inv * ‖T‖ * M * C_Δ * M + C_inv * ‖T‖ * M) + 1
  have hK₀_pos : 0 < K₀ := by positivity
  refine ⟨2 * K₀, by positivity, ?_⟩
  have hprod₁ : Tendsto (fun n ↦ ‖(T - A n) * T‖) atTop (𝓝 0) := by
    simpa only [← neg_sub (A _) T, neg_mul, norm_neg] using tendsto_norm_sub_comp_self hA hT hlim
  have hprod₂ : Tendsto (fun n ↦ ‖(T - A n) ^ 2‖) atTop (𝓝 0) := by
    simpa only [← neg_sub (A _) T, neg_sq] using tendsto_norm_sub_sq hA hT hlim
  have hθ_ev : ∀ᶠ n in atTop,
      K₀ * (‖(T * (T - A n) * T).comp M₀.subtypeL‖ +
        ‖((T - A n) ^ 2 * T).comp M₀.subtypeL‖) ≤ 1 / 2 := by
    set δ : ℝ := (4 * K₀ * (‖T‖ + 1))⁻¹; have hδ_pos : 0 < δ := by positivity
    filter_upwards [hprod₁.eventually (Iio_mem_nhds hδ_pos),
      hprod₂.eventually (Iio_mem_nhds hδ_pos)] with n hn₁ hn₂
    have hb₁ : ‖(T * (T - A n) * T).comp M₀.subtypeL‖ ≤ ‖T‖ * ‖(T - A n) * T‖ :=
      ((opNorm_comp_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _)
        (Submodule.norm_subtypeL_le M₀))).trans (by rw [mul_assoc]; exact norm_mul_le _ _)
    have hb₂ : ‖((T - A n) ^ 2 * T).comp M₀.subtypeL‖ ≤ ‖T‖ * ‖(T - A n) ^ 2‖ :=
      ((opNorm_comp_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _)
        (Submodule.norm_subtypeL_le M₀))).trans (by rw [mul_comm]; exact norm_mul_le _ _)
    calc K₀ * (‖(T * (T - A n) * T).comp M₀.subtypeL‖ +
            ‖((T - A n) ^ 2 * T).comp M₀.subtypeL‖)
        ≤ K₀ * (‖T‖ * δ + ‖T‖ * δ) :=
          mul_le_mul_of_nonneg_left (add_le_add
            (hb₁.trans (mul_le_mul_of_nonneg_left hn₁.le (norm_nonneg T)))
            (hb₂.trans (mul_le_mul_of_nonneg_left hn₂.le (norm_nonneg T)))) hK₀_pos.le
      _ ≤ K₀ * ((‖T‖ + 1) * (2 * δ)) := by gcongr; nlinarith
      _ = 1 / 2 := by dsimp only [δ]; field_simp [hK₀_pos.ne']; ring
  filter_upwards [hev, hθ_ev] with n ⟨hCA, hresA, _, _, _, _, _, _, J_n, hJn_val⟩ hθ
  let E_n := ((A n).toLinearMap.toPMap ⊤).rieszProjection C
  let M_n := LinearMap.range E_n.toLinearMap; let TM_n := M_n.map T.toLinearMap
  have happrox_it : ∀ x : M₀,
      ‖(x : E) - T (E_n (T₀_inv x : E))‖ ≤
        (K₀ * (‖(T * (T - A n) * T).comp M₀.subtypeL‖ +
          ‖((T - A n) ^ 2 * T).comp M₀.subtypeL‖)) * ‖(x : E)‖ := fun x ↦
    (iterated_resolvent_diff_bound hC h0tr hCA hT₀_inv_pos hT_inv_apply hM_pos hC_inv_pos hC_Δ
      hresT hresA hC_inv (hΔ_bound n) x).trans (by gcongr; dsimp only [K₀]; linarith)
  let L_n_lin : M₀ →ₗ[ℂ] TM_n :=
    { toFun := fun x ↦ ⟨T (E_n (T₀_inv x : E)),
        Submodule.mem_map.mpr ⟨E_n (T₀_inv x : E), ⟨(T₀_inv x : E), rfl⟩, rfl⟩⟩
      map_add' := fun x y ↦ Subtype.ext (by simp [map_add])
      map_smul' := fun c x ↦ Subtype.ext (by simp [map_smul]) }
  have hL_inj : Function.Injective L_n_lin := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']; intro x hx
    have h1 := happrox_it x
    have hx0 : T (E_n (T₀_inv x : E)) = 0 := congrArg Subtype.val hx
    rw [hx0, sub_zero] at h1
    exact Subtype.ext (norm_eq_zero.mp (by
      linarith [h1.trans (mul_le_mul_of_nonneg_right hθ (norm_nonneg _)), norm_nonneg (x : E)]))
  have hL_surj : Function.Surjective L_n_lin := by
    rintro ⟨y, hy⟩; obtain ⟨v, hvM, rfl⟩ := Submodule.mem_map.mp hy
    obtain ⟨w, hw⟩ := J_n.surjective ⟨v, hvM⟩
    refine ⟨LinearPMap.spectralPartOnRange hC w, Subtype.ext ?_⟩
    change T (E_n (T₀_inv (LinearPMap.spectralPartOnRange hC w) : E)) = T v
    rw [hT_left_inv w, ← hJn_val w, hw]
  let L_n : M₀ ≃ₗ[ℂ] TM_n := LinearEquiv.ofBijective L_n_lin ⟨hL_inj, hL_surj⟩
  refine ⟨(LinearEquiv.finrank_eq L_n).symm,
    (PaperLib.Submodule.banachGap_le_two_mul_of_linearEquiv_approx L_n (by positivity) hθ
      fun x ↦ happrox_it x).trans_eq (by simp only [M₀]; ring)⟩

end OsbornKulkarniBounds

end PaperLib.ContinuousLinearMap

end
