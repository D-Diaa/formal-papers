module

public import PaperLib.Analysis.Sobolev.WeightedSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.PiLp

import TauCeti.Analysis.Sobolev.WeakDeriv.Limit
import TauCeti.Analysis.Sobolev.WeakDeriv.Local
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Weighted Legendre–Sobolev Hilbert Spaces on `(-1, 1)`

Constructs the degenerate Legendre measures `(1 - ζ²) ^ j dζ` on `(-1, 1)` and the complete
real Hilbert spaces `LegendreSobolev.LegendreH k` ($\mathcal{H}^k((-1, 1))$) of weak-derivative
chains $(u, u', \dots, u^{(k)})$ with $u^{(j)} \in L^2((-1, 1), (1 - \zeta^2)^j\,d\zeta)$,
together with derivative projections `derivL`/`deriv`, `valueL`/`value`, the order-0 isometry
`toZeroEquiv`, restriction operators `toLowerCLM`, and constructors `mk`.

## Main declarations

* `LegendreSobolev.legendreWeight`, `LegendreSobolev.legendreWeight_def`,
  `LegendreSobolev.legendreWeight_apply`, `LegendreSobolev.legendreWeight_zero`,
  `LegendreSobolev.continuous_legendreWeight`, `LegendreSobolev.legendreWeight_pos_of_mem_Ioo`,
  `LegendreSobolev.legendreWeight_nonneg_of_mem_Icc`.
* `LegendreSobolev.legendreMeasure`, `LegendreSobolev.legendreMeasure_def`,
  `LegendreSobolev.legendreMeasure_zero`, `LegendreSobolev.ae_legendreMeasure_iff`,
  `LegendreSobolev.eventuallyEq_legendreMeasure_iff`,
  `LegendreSobolev.volume_restrict_absolutelyContinuous_legendreMeasure`,
  `LegendreSobolev.isFiniteMeasure_legendreMeasure`, `LegendreSobolev.integral_legendreMeasure`,
  `LegendreSobolev.integral_legendreMeasure_real`,
  `LegendreSobolev.locallyIntegrableOn_inv_legendreWeight`,
  `LegendreSobolev.integrable_inv_legendreWeight_on_Icc`,
  `LegendreSobolev.memLp_legendreMeasure_of_bound`.
* `LegendreSobolev.LegendreJet`, `LegendreSobolev.legendreSobolevSubmodule`,
  `LegendreSobolev.mem_legendreSobolevSubmodule_iff`,
  `LegendreSobolev.isClosed_legendreSobolevSubmodule`, `LegendreSobolev.LegendreH`,
  `LegendreSobolev.instNormedAddCommGroupLegendreH`,
  `LegendreSobolev.instInnerProductSpaceLegendreH`,
  `LegendreSobolev.instCompleteSpaceLegendreH`, `LegendreSobolev.subtypeₗᵢ`,
  `LegendreSobolev.subtypeL`, `LegendreSobolev.derivL`, `LegendreSobolev.deriv`,
  `LegendreSobolev.norm_deriv_le`, `LegendreSobolev.valueL`, `LegendreSobolev.value`,
  `LegendreSobolev.value_ae_eq_deriv_zero`, `LegendreSobolev.norm_value_le`,
  `LegendreSobolev.norm_sq_eq`, `LegendreSobolev.inner_eq`,
  `LegendreSobolev.hasWeakLineDerivOn_deriv`, `LegendreSobolev.mk`, `LegendreSobolev.deriv_mk`,
  `LegendreSobolev.value_mk_ae`, `LegendreSobolev.ext`, `LegendreSobolev.ext_value`,
  `LegendreSobolev.toZeroEquiv`, `LegendreSobolev.toLowerCLM`,
  `LegendreSobolev.norm_toLowerCLM_le`, `LegendreSobolev.toLowerCLM_injective`,
  `LegendreSobolev.norm_sq_succ_eq`.
-/

public section

noncomputable section

namespace LegendreSobolev

open Filter MeasureTheory Set TauCeti TopologicalSpace
open scoped ENNReal InnerProductSpace Topology

/-! ### Legendre weights and measures on `(-1, 1)` -/

section LegendreMeasure

/-- The degenerate Legendre weight $(1 - \zeta^2)^j$ of order `j`. -/
def legendreWeight (j : ℕ) (ζ : ℝ) : ℝ := (1 - ζ ^ 2) ^ j

/-- Definitional unfolding of `LegendreSobolev.legendreWeight`. -/
theorem legendreWeight_def (j : ℕ) : legendreWeight j = fun ζ ↦ (1 - ζ ^ 2) ^ j := by rfl

/-- Pointwise evaluation of `LegendreSobolev.legendreWeight`. -/
@[simp, grind =] theorem legendreWeight_apply (j : ℕ) (ζ : ℝ) :
    legendreWeight j ζ = (1 - ζ ^ 2) ^ j := by rfl

/-- The order-`0` Legendre weight is identically `1`. -/
theorem legendreWeight_zero (ζ : ℝ) : legendreWeight 0 ζ = 1 := by simp

/-- Continuity of `LegendreSobolev.legendreWeight j`. -/
@[fun_prop] theorem continuous_legendreWeight (j : ℕ) : Continuous (legendreWeight j) := by
  rw [legendreWeight_def]; fun_prop

/-- Positivity of `LegendreSobolev.legendreWeight j` on `(-1, 1)`. -/
theorem legendreWeight_pos_of_mem_Ioo (j : ℕ) {ζ : ℝ} (hζ : ζ ∈ Ioo (-1 : ℝ) 1) :
    0 < legendreWeight j ζ := pow_pos (by nlinarith [hζ.1, hζ.2]) j

/-- Nonnegativity of `LegendreSobolev.legendreWeight j` on `[-1, 1]`. -/
theorem legendreWeight_nonneg_of_mem_Icc (j : ℕ) {ζ : ℝ} (hζ : ζ ∈ Icc (-1 : ℝ) 1) :
    0 ≤ legendreWeight j ζ := pow_nonneg (by nlinarith [hζ.1, hζ.2]) j

private lemma ae_legendreWeight_pos (j : ℕ) :
    ∀ᵐ ζ ∂volume.restrict (Ioo (-1 : ℝ) 1), 0 < legendreWeight j ζ :=
  (ae_restrict_iff' measurableSet_Ioo).2 <|
    Eventually.of_forall fun _ hζ ↦ legendreWeight_pos_of_mem_Ioo j hζ

/-- The restricted weighted Lebesgue measure $(1 - \zeta^2)^j\,d\zeta$ on `(-1, 1)`. -/
def legendreMeasure (j : ℕ) : Measure ℝ :=
  (MeasureTheory.weightedLebesgue (legendreWeight j)).restrict (Ioo (-1 : ℝ) 1)

/-- Definitional unfolding of `LegendreSobolev.legendreMeasure`. -/
theorem legendreMeasure_def (j : ℕ) :
    legendreMeasure j =
      (MeasureTheory.weightedLebesgue (legendreWeight j)).restrict (Ioo (-1 : ℝ) 1) := by rfl

/-- The order-`0` Legendre measure is Lebesgue measure restricted to `(-1, 1)`. -/
@[simp, grind =] theorem legendreMeasure_zero :
    legendreMeasure 0 = volume.restrict (Ioo (-1 : ℝ) 1) := by
  rw [legendreMeasure_def, show legendreWeight 0 = fun _ ↦ (1 : ℝ) from
    funext legendreWeight_zero, weightedLebesgue_const_one]

/-- Mutual absolute continuity of `legendreMeasure j` and `volume.restrict (Ioo (-1, 1))`. -/
theorem ae_legendreMeasure_iff (j : ℕ) {P : ℝ → Prop} :
    (∀ᵐ ζ ∂legendreMeasure j, P ζ) ↔ ∀ᵐ ζ ∂volume.restrict (Ioo (-1 : ℝ) 1), P ζ := by
  rw [legendreMeasure_def]
  exact MeasureTheory.ae_restrict_weightedLebesgue_iff
    (continuous_legendreWeight j).measurable.aemeasurable (ae_legendreWeight_pos j)

/-- A.e. equality under `legendreMeasure j` coincides with a.e. equality on `(-1, 1)`. -/
theorem eventuallyEq_legendreMeasure_iff (j : ℕ) {f g : ℝ → ℝ} :
    f =ᵐ[legendreMeasure j] g ↔ f =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)] g :=
  ae_legendreMeasure_iff j

/-- Unweighted Lebesgue measure on `(-1, 1)` is absolutely continuous wrt `legendreMeasure j`. -/
theorem volume_restrict_absolutelyContinuous_legendreMeasure (j : ℕ) :
    volume.restrict (Ioo (-1 : ℝ) 1) ≪ legendreMeasure j :=
  Measure.AbsolutelyContinuous.mk fun _ _ hs ↦ by
    rwa [measure_eq_zero_iff_ae_notMem, ← ae_legendreMeasure_iff j,
      ← measure_eq_zero_iff_ae_notMem]

/-- Every `legendreMeasure j` is a finite measure. -/
theorem isFiniteMeasure_legendreMeasure (j : ℕ) : IsFiniteMeasure (legendreMeasure j) := by
  refine ⟨?_⟩
  rw [legendreMeasure_def, weightedLebesgue_def, restrict_withDensity' (Ioo (-1 : ℝ) 1),
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hle : ∫⁻ x in Ioo (-1 : ℝ) 1, ENNReal.ofReal (legendreWeight j x) ∂volume ≤
      ∫⁻ _ in Ioo (-1 : ℝ) 1, (1 : ℝ≥0∞) ∂volume :=
    setLIntegral_mono' measurableSet_Ioo fun ζ hζ ↦ by
      simpa using ENNReal.ofReal_le_ofReal
        (pow_le_one₀ (by nlinarith [hζ.1, hζ.2]) (by nlinarith [hζ.1, hζ.2]))
  exact hle.trans_lt (by simp [Real.volume_Ioo])

/-- Bochner integration against `legendreMeasure j` in any real normed space. -/
theorem integral_legendreMeasure {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (j : ℕ) (f : ℝ → F) :
    ∫ ζ, f ζ ∂legendreMeasure j = ∫ ζ in Ioo (-1 : ℝ) 1, (1 - ζ ^ 2) ^ j • f ζ := by
  rw [legendreMeasure_def, weightedLebesgue_def, restrict_withDensity' (Ioo (-1 : ℝ) 1),
    integral_withDensity_eq_integral_toReal_smul₀
      (continuous_legendreWeight j).measurable.aemeasurable.ennreal_ofReal.restrict
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae ?_
  filter_upwards [ae_legendreWeight_pos j] with ζ hζ
  rw [ENNReal.toReal_ofReal hζ.le, legendreWeight_apply]

/-- Scalar Bochner integration against `legendreMeasure j`. -/
theorem integral_legendreMeasure_real (j : ℕ) (g : ℝ → ℝ) :
    ∫ ζ, g ζ ∂legendreMeasure j = ∫ ζ in Ioo (-1 : ℝ) 1, (1 - ζ ^ 2) ^ j * g ζ := by
  simpa only [smul_eq_mul] using integral_legendreMeasure j g

/-- Local integrability of `(legendreWeight j)⁻¹` on `(-1, 1)`. -/
theorem locallyIntegrableOn_inv_legendreWeight (j : ℕ) :
    LocallyIntegrableOn (fun ζ ↦ (legendreWeight j ζ)⁻¹) (Ioo (-1 : ℝ) 1) volume :=
  ((continuous_legendreWeight j).continuousOn.inv₀
    fun _ hζ ↦ (legendreWeight_pos_of_mem_Ioo j hζ).ne').locallyIntegrableOn measurableSet_Ioo

/-- Integrability of `(legendreWeight j)⁻¹` on every compact subinterval `[a, b] ⊂ (-1, 1)`. -/
theorem integrable_inv_legendreWeight_on_Icc (j : ℕ) {a b : ℝ}
    (hsub : Icc a b ⊆ Ioo (-1 : ℝ) 1) :
    IntegrableOn (fun ζ ↦ (legendreWeight j ζ)⁻¹) (Icc a b) volume :=
  (locallyIntegrableOn_inv_legendreWeight j).integrableOn_compact_subset hsub isCompact_Icc

/-- A bounded measurable function on `(-1, 1)` belongs to `L²(legendreMeasure j)`. -/
theorem memLp_legendreMeasure_of_bound {f : ℝ → ℝ} (j : ℕ)
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Ioo (-1 : ℝ) 1)))
    {C : ℝ} (hf_bd : ∀ ζ ∈ Ioo (-1 : ℝ) 1, ‖f ζ‖ ≤ C) :
    MemLp f 2 (legendreMeasure j) := by
  have : IsFiniteMeasure (legendreMeasure j) := isFiniteMeasure_legendreMeasure j
  refine MemLp.of_bound ?_ C ((ae_legendreMeasure_iff j).2
    ((ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall hf_bd)))
  rw [legendreMeasure_def, weightedLebesgue_def, restrict_withDensity' (Ioo (-1 : ℝ) 1)]
  exact hf_meas.mono_ac (withDensity_absolutelyContinuous _ _)

end LegendreMeasure

/-! ### Closed weak-derivative-chain Hilbert spaces `LegendreH k` -/

section LegendreSobolevSpace

/-- Ambient $L^2$-jet space of order `k` over the Legendre weights `(1 - ζ²) ^ j`. -/
abbrev LegendreJet (k : ℕ) : Type :=
  PiLp 2 (fun j : Fin (k + 1) ↦ Lp ℝ 2 (legendreMeasure j.val))

/-- Submodule of `LegendreJet k` cut out by the weak-derivative chain on `(-1, 1)`. -/
def legendreSobolevSubmodule (k : ℕ) : Submodule ℝ (LegendreJet k) where
  carrier := {J | ∀ j : Fin k,
    TauCeti.HasWeakLineDerivOn volume ⟨Ioo (-1 : ℝ) 1, isOpen_Ioo⟩
      (J j.castSucc) (J j.succ) 1}
  zero_mem' j := by
    refine ((hasWeakLineDerivOn_zero (μ := volume) (Ω := ⟨Ioo (-1 : ℝ) 1, isOpen_Ioo⟩)
      (F := ℝ) (v := 1)).congr_ae ?_).congr_ae_deriv ?_
    · exact EventuallyEq.symm ((ae_legendreMeasure_iff j.castSucc.val).mp
        (Lp.coeFn_zero ℝ 2 (legendreMeasure j.castSucc.val)))
    · exact EventuallyEq.symm ((ae_legendreMeasure_iff j.succ.val).mp
        (Lp.coeFn_zero ℝ 2 (legendreMeasure j.succ.val)))
  add_mem' {J₁ J₂} h₁ h₂ j := by
    have hA : ⇑((J₁ + J₂) j.castSucc) =ᵐ[legendreMeasure j.castSucc.val]
        ⇑(J₁ j.castSucc) + ⇑(J₂ j.castSucc) := by
      rw [PiLp.add_apply]; exact Lp.coeFn_add _ _
    have hB : ⇑((J₁ + J₂) j.succ) =ᵐ[legendreMeasure j.succ.val]
        ⇑(J₁ j.succ) + ⇑(J₂ j.succ) := by
      rw [PiLp.add_apply]; exact Lp.coeFn_add _ _
    exact (((h₁ j).add (h₂ j)).congr_ae
      (EventuallyEq.symm ((ae_legendreMeasure_iff j.castSucc.val).mp hA))).congr_ae_deriv
      (EventuallyEq.symm ((ae_legendreMeasure_iff j.succ.val).mp hB))
  smul_mem' c {J} h j := by
    have hA : ⇑((c • J) j.castSucc) =ᵐ[legendreMeasure j.castSucc.val] c • ⇑(J j.castSucc) := by
      rw [PiLp.smul_apply]; exact Lp.coeFn_smul _ _
    have hB : ⇑((c • J) j.succ) =ᵐ[legendreMeasure j.succ.val] c • ⇑(J j.succ) := by
      rw [PiLp.smul_apply]; exact Lp.coeFn_smul _ _
    exact (((h j).const_smul c).congr_ae
      (EventuallyEq.symm ((ae_legendreMeasure_iff j.castSucc.val).mp hA))).congr_ae_deriv
      (EventuallyEq.symm ((ae_legendreMeasure_iff j.succ.val).mp hB))

/-- Membership characterization for `LegendreSobolev.legendreSobolevSubmodule`. -/
theorem mem_legendreSobolevSubmodule_iff (k : ℕ) (J : LegendreJet k) :
    J ∈ legendreSobolevSubmodule k ↔
      ∀ j : Fin k, TauCeti.HasWeakLineDerivOn volume ⟨Ioo (-1 : ℝ) 1, isOpen_Ioo⟩
        (J j.castSucc) (J j.succ) 1 := by rfl

private lemma tendsto_setLIntegral_enorm_sub_of_tendsto_legendreLp {j : ℕ} {V : Opens ℝ}
    (hVc : IsCompact (closure (V : Set ℝ))) (hVΩ : closure (V : Set ℝ) ⊆ Ioo (-1 : ℝ) 1)
    {f_seq : ℕ → Lp ℝ 2 (legendreMeasure j)} {f : Lp ℝ 2 (legendreMeasure j)}
    (htend : Tendsto f_seq atTop (𝓝 f)) :
    Tendsto (fun n ↦ ∫⁻ x in (V : Set ℝ), ‖f_seq n x - f x‖ₑ ∂volume) atTop (𝓝 0) := by
  set C : ℝ≥0∞ :=
    (∫⁻ x in closure (V : Set ℝ), ENNReal.ofReal ((legendreWeight j x)⁻¹) ∂volume) ^ (1 / 2 : ℝ)
  have hC_lt_top : C < ⊤ := ENNReal.rpow_lt_top_of_nonneg (by positivity)
    ((lintegral_mono fun x ↦ by
      rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (le_abs_self _)).trans_lt
        ((locallyIntegrableOn_inv_legendreWeight j).integrableOn_compact_subset
          hVΩ hVc).hasFiniteIntegral).ne
  have hbound : ∀ n, ∫⁻ x in (V : Set ℝ), ‖f_seq n x - f x‖ₑ ∂volume ≤
      eLpNorm (f_seq n - f) 2 (legendreMeasure j) * C := fun n ↦ by
    have hsub_ae_V : (fun x ↦ ‖f_seq n x - f x‖ₑ) =ᵐ[volume.restrict (V : Set ℝ)]
        fun x ↦ ‖(f_seq n - f) x‖ₑ := by
      filter_upwards [ae_mono (Measure.restrict_mono (subset_closure.trans hVΩ) le_rfl)
        ((ae_legendreMeasure_iff j).mp (Lp.coeFn_sub (f_seq n) f))] with _ hx
      rw [hx, Pi.sub_apply]
    calc ∫⁻ x in (V : Set ℝ), ‖f_seq n x - f x‖ₑ ∂volume
        = ∫⁻ x in (V : Set ℝ), ‖(f_seq n - f) x‖ₑ ∂volume := lintegral_congr_ae hsub_ae_V
      _ ≤ ∫⁻ x in closure (V : Set ℝ), ‖(f_seq n - f) x‖ₑ ∂volume :=
          lintegral_mono' (Measure.restrict_mono subset_closure le_rfl) le_rfl
      _ ≤ eLpNorm (f_seq n - f) 2 (legendreMeasure j) * C :=
          setLIntegral_enorm_le_eLpNorm_weightedLebesgue_mul
            (Ω := ⟨Ioo (-1 : ℝ) 1, isOpen_Ioo⟩)
            (continuous_legendreWeight j).measurable.aemeasurable (ae_legendreWeight_pos j) hVΩ
            ((Lp.aestronglyMeasurable _).mono_ac
              (volume_restrict_absolutelyContinuous_legendreMeasure j))
  have heLp : Tendsto (fun n ↦ eLpNorm (f_seq n - f) 2 (legendreMeasure j)) atTop (𝓝 0) := by
    have hofReal := (ENNReal.continuous_ofReal.tendsto 0).comp
      (tendsto_iff_norm_sub_tendsto_zero.mp htend)
    rw [ENNReal.ofReal_zero] at hofReal
    exact hofReal.congr fun n ↦ by
      simp only [Function.comp_apply, Lp.norm_def,
        ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top (f_seq n - f))]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ ↦ zero_le) hbound
  simpa using ENNReal.Tendsto.mul_const heLp (Or.inr hC_lt_top.ne)

/-- The weak-derivative-chain submodule `legendreSobolevSubmodule k` is closed in
`LegendreJet k`. -/
theorem isClosed_legendreSobolevSubmodule (k : ℕ) :
    IsClosed (legendreSobolevSubmodule k : Set (LegendreJet k)) := by
  refine IsSeqClosed.isClosed fun J_seq J hmem htend ↦ ?_
  rw [SetLike.mem_coe, mem_legendreSobolevSubmodule_iff]; intro j
  rw [TauCeti.hasWeakLineDerivOn_iff_forall_isCompact_closure]; intro V hVc hVΩ
  have hVO : (V : Set ℝ) ⊆ Ioo (-1 : ℝ) 1 := subset_closure.trans hVΩ
  have hu_loc := (locallyIntegrableOn_of_memLp_weightedLebesgue (Ω := ⟨Ioo (-1 : ℝ) 1, isOpen_Ioo⟩)
    (continuous_legendreWeight j.castSucc.val).measurable.aemeasurable
    (ae_legendreWeight_pos j.castSucc.val) (locallyIntegrableOn_inv_legendreWeight _)
    (Lp.memLp (J j.castSucc))).mono_set hVO
  have hv_loc := (locallyIntegrableOn_of_memLp_weightedLebesgue (Ω := ⟨Ioo (-1 : ℝ) 1, isOpen_Ioo⟩)
    (continuous_legendreWeight j.succ.val).measurable.aemeasurable
    (ae_legendreWeight_pos j.succ.val) (locallyIntegrableOn_inv_legendreWeight _)
    (Lp.memLp (J j.succ))).mono_set hVO
  have hcont_coord : ∀ i : Fin (k + 1), Tendsto (fun n ↦ J_seq n i) atTop (𝓝 (J i)) := fun i ↦
    ((continuous_apply i).comp (PiLp.homeomorph 2 _).continuous).continuousAt.tendsto.comp htend
  exact hasWeakLineDerivOn_of_tendsto_lintegral_enorm_sub hu_loc hv_loc
    (fun n ↦ ((mem_legendreSobolevSubmodule_iff k (J_seq n)).mp (hmem n) j).mono hVO)
    (tendsto_setLIntegral_enorm_sub_of_tendsto_legendreLp hVc hVΩ (hcont_coord j.castSucc))
    (tendsto_setLIntegral_enorm_sub_of_tendsto_legendreLp hVc hVΩ (hcont_coord j.succ))

/-- The $k$-th weighted Legendre–Sobolev Hilbert space $\mathcal{H}^k((-1, 1))$. -/
def LegendreH (k : ℕ) : Type := legendreSobolevSubmodule k

/-- Normed additive commutative group structure on `LegendreH k`. -/
instance instNormedAddCommGroupLegendreH (k : ℕ) : NormedAddCommGroup (LegendreH k) :=
  inferInstanceAs (NormedAddCommGroup (legendreSobolevSubmodule k))

/-- Real inner product space structure on `LegendreH k`. -/
instance instInnerProductSpaceLegendreH (k : ℕ) : InnerProductSpace ℝ (LegendreH k) :=
  inferInstanceAs (InnerProductSpace ℝ (legendreSobolevSubmodule k))

/-- Completeness of `LegendreH k`. -/
instance instCompleteSpaceLegendreH (k : ℕ) : CompleteSpace (LegendreH k) :=
  (isClosed_legendreSobolevSubmodule k).completeSpace_coe

/-- Canonical linear isometric embedding of `LegendreH k` into `LegendreJet k`. -/
def subtypeₗᵢ {k : ℕ} : LegendreH k →ₗᵢ[ℝ] LegendreJet k :=
  (legendreSobolevSubmodule k).subtypeₗᵢ

/-- Canonical continuous linear inclusion of `LegendreH k` into `LegendreJet k`. -/
def subtypeL {k : ℕ} : LegendreH k →L[ℝ] LegendreJet k :=
  (legendreSobolevSubmodule k).subtypeL

private def jetProjL (k : ℕ) (j : Fin (k + 1)) :
    LegendreJet k →L[ℝ] Lp ℝ 2 (legendreMeasure j.val) :=
  (PiLp.projₗ 2 (fun j : Fin (k + 1) ↦ Lp ℝ 2 (legendreMeasure j.val)) j).mkContinuous 1
    fun x ↦ by simpa only [one_mul, PiLp.projₗ_apply] using PiLp.norm_apply_le x j

/-- Continuous linear projection from `LegendreH k` onto its `j`-th derivative component. -/
def derivL {k : ℕ} (j : Fin (k + 1)) : LegendreH k →L[ℝ] Lp ℝ 2 (legendreMeasure j.val) :=
  (jetProjL k j).comp subtypeL

/-- The `j`-th weighted $L^2$ weak-derivative component of `u : LegendreH k`. -/
def deriv {k : ℕ} (j : Fin (k + 1)) (u : LegendreH k) : Lp ℝ 2 (legendreMeasure j.val) :=
  derivL j u

/-- Evaluation of `LegendreSobolev.derivL`. -/
@[simp, grind =] theorem derivL_apply {k : ℕ} (j : Fin (k + 1)) (u : LegendreH k) :
    derivL j u = deriv j u := by rfl

/-- Zero derivative component of `0 : LegendreH k`. -/
@[simp, grind =] theorem deriv_zero {k : ℕ} (j : Fin (k + 1)) :
    deriv j (0 : LegendreH k) = 0 := map_zero (derivL j)

/-- Derivative components commute with addition in `LegendreH k`. -/
@[simp, grind =] theorem deriv_add {k : ℕ} (j : Fin (k + 1)) (u v : LegendreH k) :
    deriv j (u + v) = deriv j u + deriv j v := map_add (derivL j) u v

/-- Derivative components commute with negation in `LegendreH k`. -/
@[simp, grind =] theorem deriv_neg {k : ℕ} (j : Fin (k + 1)) (u : LegendreH k) :
    deriv j (-u) = -deriv j u := map_neg (derivL j) u

/-- Derivative components commute with subtraction in `LegendreH k`. -/
@[simp, grind =] theorem deriv_sub {k : ℕ} (j : Fin (k + 1)) (u v : LegendreH k) :
    deriv j (u - v) = deriv j u - deriv j v := map_sub (derivL j) u v

/-- Derivative components commute with scalar multiplication in `LegendreH k`. -/
@[simp, grind =] theorem deriv_smul {k : ℕ} (j : Fin (k + 1)) (c : ℝ) (u : LegendreH k) :
    deriv j (c • u) = c • deriv j u := map_smul (derivL j) c u

/-- Component evaluation of `LegendreSobolev.subtypeₗᵢ`. -/
@[simp, grind =] theorem subtypeₗᵢ_apply {k : ℕ} (u : LegendreH k) (j : Fin (k + 1)) :
    subtypeₗᵢ u j = deriv j u := by rfl

/-- Norm bound `‖deriv j u‖ ≤ ‖u‖`. -/
theorem norm_deriv_le {k : ℕ} (j : Fin (k + 1)) (u : LegendreH k) : ‖deriv j u‖ ≤ ‖u‖ := by
  simpa only [← subtypeₗᵢ_apply, subtypeₗᵢ.norm_map] using PiLp.norm_apply_le (subtypeₗᵢ u) j

private lemma memLp_volume_of_legendre {n : ℕ} (hn : n = 0) (f : Lp ℝ 2 (legendreMeasure n)) :
    MemLp (f : ℝ → ℝ) 2 (volume.restrict (Ioo (-1 : ℝ) 1)) :=
  (Lp.memLp f).mono_measure (by rw [hn, legendreMeasure_zero])

private lemma memLp_legendre_of_volume {n : ℕ} (hn : n = 0)
    (g : Lp ℝ 2 (volume.restrict (Ioo (-1 : ℝ) 1))) :
    MemLp (g : ℝ → ℝ) 2 (legendreMeasure n) :=
  (Lp.memLp g).mono_measure (by rw [hn, legendreMeasure_zero])

private def zeroLpEquiv {n : ℕ} (hn : n = 0) :
    Lp ℝ 2 (legendreMeasure n) ≃ₗᵢ[ℝ] Lp ℝ 2 (volume.restrict (Ioo (-1 : ℝ) 1)) where
  toFun f := (memLp_volume_of_legendre hn f).toLp f
  map_add' f g := Lp.ext <| by
    filter_upwards [(memLp_volume_of_legendre hn (f + g)).coeFn_toLp,
      Lp.coeFn_add ((memLp_volume_of_legendre hn f).toLp f)
        ((memLp_volume_of_legendre hn g).toLp g),
      (memLp_volume_of_legendre hn f).coeFn_toLp, (memLp_volume_of_legendre hn g).coeFn_toLp,
      (ae_legendreMeasure_iff n).mp (Lp.coeFn_add f g)] with x h1 h2 h3 h4 h5
    rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply]
  map_smul' c f := Lp.ext <| by
    filter_upwards [(memLp_volume_of_legendre hn (c • f)).coeFn_toLp,
      Lp.coeFn_smul c ((memLp_volume_of_legendre hn f).toLp f),
      (memLp_volume_of_legendre hn f).coeFn_toLp,
      (ae_legendreMeasure_iff n).mp (Lp.coeFn_smul c f)] with x h1 h2 h3 h4
    simp only [RingHom.id_apply]
    rw [h1, h2, Pi.smul_apply, h3, h4, Pi.smul_apply]
  invFun g := (memLp_legendre_of_volume hn g).toLp g
  left_inv f := Lp.ext <| (ae_legendreMeasure_iff n).mpr <|
    Filter.EventuallyEq.trans
      ((ae_legendreMeasure_iff n).mp
        (memLp_legendre_of_volume hn ((memLp_volume_of_legendre hn f).toLp f)).coeFn_toLp)
      (memLp_volume_of_legendre hn f).coeFn_toLp
  right_inv g := Lp.ext <|
    Filter.EventuallyEq.trans
      (memLp_volume_of_legendre hn ((memLp_legendre_of_volume hn g).toLp g)).coeFn_toLp
      ((ae_legendreMeasure_iff n).mp (memLp_legendre_of_volume hn g).coeFn_toLp)
  norm_map' f := by
    change ‖(memLp_volume_of_legendre hn f).toLp f‖ = ‖f‖
    rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (memLp_volume_of_legendre hn f).coeFn_toLp,
      show volume.restrict (Ioo (-1 : ℝ) 1) = legendreMeasure n by rw [hn, legendreMeasure_zero]]

/-- Continuous linear projection from `LegendreH k` to its unweighted $L^2((-1, 1))$ value. -/
def valueL {k : ℕ} : LegendreH k →L[ℝ] Lp ℝ 2 (volume.restrict (Ioo (-1 : ℝ) 1)) :=
  (zeroLpEquiv (Fin.val_zero (k + 1))).toContinuousLinearEquiv.toContinuousLinearMap.comp (derivL 0)

/-- The $L^2((-1, 1))$ value component of `u : LegendreH k`. -/
def value {k : ℕ} (u : LegendreH k) : Lp ℝ 2 (volume.restrict (Ioo (-1 : ℝ) 1)) := valueL u

/-- Evaluation of `LegendreSobolev.valueL`. -/
@[simp, grind =] theorem valueL_apply {k : ℕ} (u : LegendreH k) : valueL u = value u := by rfl

/-- Zero value component of `0 : LegendreH k`. -/
@[simp, grind =] theorem value_zero {k : ℕ} : value (0 : LegendreH k) = 0 := by
  simp only [value, map_zero]

/-- Value component commutes with addition in `LegendreH k`. -/
@[simp, grind =] theorem value_add {k : ℕ} (u v : LegendreH k) :
    value (u + v) = value u + value v := by
  simp only [value, map_add]

/-- Value component commutes with negation in `LegendreH k`. -/
@[simp, grind =] theorem value_neg {k : ℕ} (u : LegendreH k) : value (-u) = -value u := by
  simp only [value, map_neg]

/-- Value component commutes with subtraction in `LegendreH k`. -/
@[simp, grind =] theorem value_sub {k : ℕ} (u v : LegendreH k) :
    value (u - v) = value u - value v := by
  simp only [value, map_sub]

/-- Value component commutes with scalar multiplication in `LegendreH k`. -/
@[simp, grind =] theorem value_smul {k : ℕ} (c : ℝ) (u : LegendreH k) :
    value (c • u) = c • value u := by
  simp only [value, map_smul]

private lemma value_eq_zeroLpEquiv {k : ℕ} (u : LegendreH k) :
    value u = zeroLpEquiv (Fin.val_zero (k + 1)) (deriv 0 u) := rfl

/-- A.e. identity between `value u` and `deriv 0 u` on `(-1, 1)`. -/
theorem value_ae_eq_deriv_zero {k : ℕ} (u : LegendreH k) :
    ⇑(value u) =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)] ⇑(deriv 0 u) :=
  (memLp_volume_of_legendre (Fin.val_zero (k + 1)) (deriv 0 u)).coeFn_toLp

/-- Norm bound `‖value u‖ ≤ ‖u‖`. -/
theorem norm_value_le {k : ℕ} (u : LegendreH k) : ‖value u‖ ≤ ‖u‖ := by
  rw [value_eq_zeroLpEquiv, (zeroLpEquiv (Fin.val_zero (k + 1))).norm_map]
  exact norm_deriv_le 0 u

/-- Squared $\mathcal{H}^k$ Hilbert norm identity. -/
theorem norm_sq_eq {k : ℕ} (u : LegendreH k) :
    ‖u‖ ^ 2 =
      ∑ j : Fin (k + 1), ∫ ζ in Ioo (-1 : ℝ) 1, (1 - ζ ^ 2) ^ (j : ℕ) * (deriv j u ζ) ^ 2 := by
  have hn : ‖u‖ ^ 2 = ∑ j : Fin (k + 1), ‖deriv j u‖ ^ 2 := by
    simpa only [subtypeₗᵢ_apply, subtypeₗᵢ.norm_map] using PiLp.norm_sq_eq_of_L2 _ (subtypeₗᵢ u)
  rw [hn]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Lp.integral_norm_sq_eq_norm_sq (deriv j u), integral_legendreMeasure_real]
  exact integral_congr_ae (ae_of_all _ fun _ ↦ by simp [Real.norm_eq_abs, sq_abs])

/-- Exact $\mathcal{H}^k$ Hilbert inner product formula. -/
theorem inner_eq {k : ℕ} (u v : LegendreH k) :
    inner ℝ u v = ∑ j : Fin (k + 1),
      ∫ ζ in Ioo (-1 : ℝ) 1, (1 - ζ ^ 2) ^ (j : ℕ) * (deriv j u ζ * deriv j v ζ) := by
  have hi : inner ℝ u v = ∑ j : Fin (k + 1), inner ℝ (deriv j u) (deriv j v) := by
    rw [← subtypeₗᵢ.inner_map_map u v, PiLp.inner_apply]; simp only [subtypeₗᵢ_apply]
  rw [hi]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [L2.inner_def, integral_legendreMeasure_real]
  exact integral_congr_ae (ae_of_all _ fun _ ↦ by simp [RCLike.inner_apply, mul_comm])

/-- Adjacent components of `u : LegendreH k` satisfy the weak-derivative relation on `(-1, 1)`. -/
theorem hasWeakLineDerivOn_deriv {k : ℕ} (u : LegendreH k) (j : Fin k) :
    TauCeti.HasWeakLineDerivOn volume ⟨Ioo (-1 : ℝ) 1, isOpen_Ioo⟩
      (deriv j.castSucc u) (deriv j.succ u) 1 := u.2 j

/-- Construct an element of `LegendreH k` from weighted $L^2$ components satisfying the
weak-derivative chain condition on `(-1, 1)`. -/
def mk {k : ℕ} (f : ∀ j : Fin (k + 1), Lp ℝ 2 (legendreMeasure j.val))
    (hf : ∀ j : Fin k, TauCeti.HasWeakLineDerivOn volume ⟨Ioo (-1 : ℝ) 1, isOpen_Ioo⟩
      (f j.castSucc) (f j.succ) 1) : LegendreH k :=
  ⟨WithLp.toLp 2 f, hf⟩

/-- Derivative components of `LegendreSobolev.mk`. -/
@[simp, grind =] theorem deriv_mk {k : ℕ}
    (f : ∀ j : Fin (k + 1), Lp ℝ 2 (legendreMeasure j.val))
    (hf : ∀ j : Fin k, TauCeti.HasWeakLineDerivOn volume ⟨Ioo (-1 : ℝ) 1, isOpen_Ioo⟩
      (f j.castSucc) (f j.succ) 1) (j : Fin (k + 1)) :
    deriv j (mk f hf) = f j := by rfl

/-- Value component of `LegendreSobolev.mk`. -/
theorem value_mk_ae {k : ℕ} (f : ∀ j : Fin (k + 1), Lp ℝ 2 (legendreMeasure j.val))
    (hf : ∀ j : Fin k, TauCeti.HasWeakLineDerivOn volume ⟨Ioo (-1 : ℝ) 1, isOpen_Ioo⟩
      (f j.castSucc) (f j.succ) 1) :
    ⇑(value (mk f hf)) =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)] ⇑(f 0) := by
  filter_upwards [value_ae_eq_deriv_zero (mk f hf)] with ζ hζ
  rw [hζ, deriv_mk]

/-- Extensionality for `LegendreH k` via all derivative components `deriv j`. -/
@[ext] theorem ext {k : ℕ} {u v : LegendreH k} (h : ∀ j : Fin (k + 1), deriv j u = deriv j v) :
    u = v := by
  refine Subtype.ext (PiLp.ext fun j ↦ ?_)
  change subtypeₗᵢ u j = subtypeₗᵢ v j
  rw [subtypeₗᵢ_apply, subtypeₗᵢ_apply, h j]

/-- Uniqueness in `LegendreH k`: equality of $L^2((-1, 1))$ values determines all higher weak
derivatives. -/
theorem ext_value {k : ℕ} {u v : LegendreH k} (h : value u = value v) : u = v := by
  have hcoord : ∀ (j : ℕ) (hj : j < k + 1), deriv ⟨j, hj⟩ u = deriv ⟨j, hj⟩ v := by
    intro j; induction j with
    | zero =>
      intro hj; refine Lp.ext ((ae_legendreMeasure_iff 0).mpr ?_)
      have h0 : ⇑(value u) =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)] ⇑(value v) := by rw [h]
      have hfin0 : (⟨0, hj⟩ : Fin (k + 1)) = 0 := Fin.ext rfl
      rw [hfin0]
      exact (value_ae_eq_deriv_zero u).symm.trans (h0.trans (value_ae_eq_deriv_zero v))
    | succ j ih =>
      intro hj; have hj' : j < k := Nat.lt_of_succ_lt_succ hj
      have hij := ih (Nat.lt_succ_of_lt hj')
      refine Lp.ext ((ae_legendreMeasure_iff (j + 1)).mpr ?_)
      exact (hasWeakLineDerivOn_deriv u ⟨j, hj'⟩).ae_eq
        (by simpa only [Fin.castSucc_mk, Fin.succ_mk, hij] using
          hasWeakLineDerivOn_deriv v ⟨j, hj'⟩)
  exact ext fun j ↦ hcoord j.val j.isLt

private def fin1ZeroLp (g : Lp ℝ 2 (volume.restrict (Ioo (-1 : ℝ) 1))) (j : Fin 1) :
    Lp ℝ 2 (legendreMeasure j.val) :=
  (memLp_legendre_of_volume (Fin.eq_zero j ▸ Fin.val_zero 1) g).toLp g

/-- Canonical linear isometric equivalence `LegendreH 0 ≃ₗᵢ[ℝ] L²((-1, 1))`. -/
def toZeroEquiv : LegendreH 0 ≃ₗᵢ[ℝ] Lp ℝ 2 (volume.restrict (Ioo (-1 : ℝ) 1)) where
  toFun := value
  map_add' := value_add
  map_smul' := value_smul
  invFun g := ⟨WithLp.toLp 2 (fin1ZeroLp g), fun j ↦ Fin.elim0 j⟩
  left_inv u := ext fun j ↦ by
    obtain rfl : j = 0 := Fin.eq_zero j
    refine Lp.ext ((ae_legendreMeasure_iff _).mpr ?_)
    have h1 : ⇑(fin1ZeroLp (value u) 0) =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)] ⇑(value u) :=
      (ae_legendreMeasure_iff _).mp
        (memLp_legendre_of_volume (Fin.val_zero 1) (value u)).coeFn_toLp
    exact h1.trans (value_ae_eq_deriv_zero u)
  right_inv g := Lp.ext <| by
    have h1 : ⇑(fin1ZeroLp g 0) =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)] ⇑g :=
      (ae_legendreMeasure_iff _).mp (memLp_legendre_of_volume (Fin.val_zero 1) g).coeFn_toLp
    exact (value_ae_eq_deriv_zero ⟨WithLp.toLp 2 (fin1ZeroLp g), fun j ↦ Fin.elim0 j⟩).trans h1
  norm_map' u := by
    change ‖value u‖ = ‖u‖
    have hn : ‖u‖ ^ 2 = ‖value u‖ ^ 2 := by
      have h1 : ‖u‖ ^ 2 = ‖deriv 0 u‖ ^ 2 := by
        simpa using PiLp.norm_sq_eq_of_L2 _ (subtypeₗᵢ u)
      rw [value_eq_zeroLpEquiv, (zeroLpEquiv (Fin.val_zero 1)).norm_map (deriv 0 u), h1]
    nlinarith [norm_nonneg u, norm_nonneg (value u), hn]

/-- Evaluation of `LegendreSobolev.toZeroEquiv`. -/
@[simp, grind =] theorem toZeroEquiv_apply (u : LegendreH 0) : toZeroEquiv u = value u := by rfl

/-- Value component of `LegendreSobolev.toZeroEquiv.symm`. -/
@[simp, grind =] theorem value_toZeroEquiv_symm
    (f : Lp ℝ 2 (volume.restrict (Ioo (-1 : ℝ) 1))) : value (toZeroEquiv.symm f) = f := by
  rw [← toZeroEquiv_apply, toZeroEquiv.apply_symm_apply]

private def toLowerLM {k m : ℕ} (hkm : k ≤ m) : LegendreH m →ₗ[ℝ] LegendreH k where
  toFun u :=
    ⟨WithLp.toLp 2 (fun j : Fin (k + 1) ↦ deriv (j.castLE (Nat.succ_le_succ hkm)) u),
      fun j ↦ hasWeakLineDerivOn_deriv u (j.castLE hkm)⟩
  map_add' u v := Subtype.ext (PiLp.ext fun _ ↦ deriv_add _ u v)
  map_smul' c u := Subtype.ext (PiLp.ext fun _ ↦ deriv_smul _ c u)

private lemma deriv_toLowerLM {k m : ℕ} (hkm : k ≤ m) (j : Fin (k + 1)) (u : LegendreH m) :
    deriv j (toLowerLM hkm u) = deriv (j.castLE (Nat.succ_le_succ hkm)) u := by rfl

private lemma norm_toLowerLM_le {k m : ℕ} (hkm : k ≤ m) (u : LegendreH m) :
    ‖toLowerLM hkm u‖ ≤ 1 * ‖u‖ := by
  have hsq : ‖toLowerLM hkm u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    have h1 : ‖toLowerLM hkm u‖ ^ 2 =
        ∑ j : Fin (k + 1), ‖deriv (j.castLE (Nat.succ_le_succ hkm)) u‖ ^ 2 := by
      rw [← subtypeₗᵢ.norm_map, PiLp.norm_sq_eq_of_L2]
      simp_rw [subtypeₗᵢ_apply, deriv_toLowerLM]
    have h2 : ‖u‖ ^ 2 = ∑ j : Fin (m + 1), ‖deriv j u‖ ^ 2 := by
      simpa using PiLp.norm_sq_eq_of_L2 _ (subtypeₗᵢ u)
    let e : Fin (k + 1) ↪ Fin (m + 1) :=
      ⟨Fin.castLE (Nat.succ_le_succ hkm), Fin.castLE_injective (Nat.succ_le_succ hkm)⟩
    have hsum : ∑ j : Fin (k + 1), ‖deriv (j.castLE (Nat.succ_le_succ hkm)) u‖ ^ 2 =
        ∑ j ∈ Finset.univ.map e, ‖deriv j u‖ ^ 2 :=
      (Finset.sum_map Finset.univ e (fun j ↦ ‖deriv j u‖ ^ 2)).symm
    rw [h1, h2, hsum]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ ↦ sq_nonneg _)
  nlinarith [norm_nonneg (toLowerLM hkm u), norm_nonneg u, one_mul ‖u‖]

/-- Continuous restriction map `LegendreH m →L[ℝ] LegendreH k` for `k ≤ m`. -/
def toLowerCLM {k m : ℕ} (hkm : k ≤ m) : LegendreH m →L[ℝ] LegendreH k :=
  (toLowerLM hkm).mkContinuous 1 (norm_toLowerLM_le hkm)

/-- Operator norm bound `‖toLowerCLM hkm u‖ ≤ ‖u‖`. -/
theorem norm_toLowerCLM_le {k m : ℕ} (hkm : k ≤ m) (u : LegendreH m) :
    ‖toLowerCLM hkm u‖ ≤ ‖u‖ := (norm_toLowerLM_le hkm u).trans_eq (one_mul _)

/-- Component evaluation of `LegendreSobolev.toLowerCLM`. -/
@[simp, grind =] theorem deriv_toLowerCLM {k m : ℕ} (hkm : k ≤ m) (j : Fin (k + 1))
    (u : LegendreH m) :
    deriv j (toLowerCLM hkm u) = deriv (j.castLE (Nat.succ_le_succ hkm)) u := by rfl

private lemma coe_deriv_congr {k : ℕ} {j₁ j₂ : Fin (k + 1)} (hj : j₁ = j₂) (u : LegendreH k) :
    (deriv j₁ u : ℝ → ℝ) = deriv j₂ u := by subst hj; rfl

/-- Value component of `LegendreSobolev.toLowerCLM`. -/
@[simp, grind =] theorem value_toLowerCLM {k m : ℕ} (hkm : k ≤ m) (u : LegendreH m) :
    value (toLowerCLM hkm u) = value u := by
  refine Lp.ext ?_
  filter_upwards [value_ae_eq_deriv_zero (toLowerCLM hkm u), value_ae_eq_deriv_zero u]
    with ζ h1 h2
  rw [h1, deriv_toLowerCLM, coe_deriv_congr (j₂ := 0) (Fin.ext (by simp)), ← h2]

/-- Injectivity of `LegendreSobolev.toLowerCLM`. -/
theorem toLowerCLM_injective {k m : ℕ} (hkm : k ≤ m) : Function.Injective (toLowerCLM hkm) :=
  fun _ _ h ↦ ext_value <| by simpa only [value_toLowerCLM] using congrArg value h

/-- Inductive decomposition of the squared $\mathcal{H}^{k+1}$ norm. -/
theorem norm_sq_succ_eq (k : ℕ) (u : LegendreH (k + 1)) :
    ‖u‖ ^ 2 = ‖toLowerCLM (Nat.le_succ k) u‖ ^ 2 +
      ∫ ζ in Ioo (-1 : ℝ) 1, (1 - ζ ^ 2) ^ (k + 1) * (deriv (Fin.last (k + 1)) u ζ) ^ 2 := by
  rw [norm_sq_eq, norm_sq_eq, Fin.sum_univ_castSucc]
  simp only [deriv_toLowerCLM, Fin.val_castSucc, Fin.val_last]
  congr 1

end LegendreSobolevSpace

end LegendreSobolev

end
