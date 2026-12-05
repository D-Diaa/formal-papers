module

public import PaperLib.Analysis.StokesOseenExterior.ResolventSpaces
public import PaperLib.Analysis.StokesOseenExterior.TorusMultiplier

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Constructive Solutions and Hypothesis-Sharpness Counterexamples for Exterior Stokes–Oseen

Unconditional (under standard Lean axioms) constructive examples and sharp hypothesis-necessity
counterexamples for the exterior Stokes–Oseen resolvent, Sobolev/Rellich embedding, and
time-periodic Fourier multiplier theory: Bogovskii annular divergence lifting, bounded truncated
Stokes resolvent regularity, Rellich–Kondrachov compactness, exterior Sobolev embedding and
Helmholtz–Stokes uniqueness, Heywood invading-domain coercivity, Lizorkin Fourier multipliers,
De Leeuw torus-space transference, Bruhat torus-space Oseen multiplier representation, Kyed
time-periodic Oseen theory, and Bruhat tempered Oseen Liouville rigidity.

## Main declarations

* Bogovskii & bounded truncated Stokes: `exists_solenoidal_bump_sphericalShell`,
  `exists_explicit_div_lift_sphericalShell`, `bogovskii_sharpness_drop_zero_mean`,
  `exists_nonzero_dirichletStokes_zeroMean_pressure`,
  `bounded_stokes_sharpness_drop_zero_mean_pressure`.
* Rellich compactness, exterior Sobolev & Heywood coercivity:
  `exists_decaying_solenoidal_seq_truncatedDomain`, `rellich_sharpness_drop_bounded_domain`,
  `eq_zero_of_const_memLp_exterior`, `exterior_sobolev_sharpness_constant_shift_needed`,
  `exterior_stokes_uniqueness_sharpness_drop_decay_and_trace`,
  `exists_solenoidal_energy_identity_truncatedDomain`,
  `heywood_sharpness_drop_zero_trace_sobolev`.
* Fourier multipliers, torus-space Oseen & Liouville rigidity:
  `lizorkin_and_euclideanLpMultiplier_const`, `lizorkin_sharpness_drop_exponent_relation`,
  `steadyMode_smul_torusSpaceLpMultiplier`, `deLeeuw_sharpness_multiplier_norm_lower_bound`,
  `exists_nonzero_stationary_modifiedTimePeriodicOseen`,
  `bruhat_torus_sharpness_resonance_singularity`, `exists_nonzero_stationary_timePeriodicOseen`,
  `kyed_sharpness_drop_pos_lam_anisotropic_blowup`,
  `bruhat_liouville_sharpness_constant_pressure_mode`,
  `bruhat_liouville_sharpness_drop_decay`
  (all in `namespace PaperLib.Analysis.StokesOseenExterior`).
-/

namespace PaperLib.Analysis.StokesOseenExterior

open TauCeti.PDE
open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ENNReal Topology

/-! ### Private Helpers -/
section PrivateHelpers
private lemma isSmoothCompactSupportedOn_zero (Ω : Set Euclid3) :
    IsSmoothCompactSupportedOn Ω (fun _ : Euclid3 ↦ (0 : ℝ)) :=
  ⟨HasCompactSupport.zero, contDiff_const, by simp⟩

private lemma isSmoothCompactComplexTestOn_ofReal {Ω : Set Euclid3} {χ : Euclid3 → ℝ}
    (hχ : IsSmoothCompactSupportedOn Ω χ) :
    IsSmoothCompactComplexTestOn Ω (fun x ↦ (χ x : ℂ)) :=
  ⟨by simpa using hχ, by simpa using isSmoothCompactSupportedOn_zero Ω⟩

private lemma integrable_ofReal_smooth {Ω : Set Euclid3} {f : Euclid3 → ℝ}
    (hf : IsSmoothCompactSupportedOn Ω f) :
    Integrable (fun x ↦ (f x : ℂ)) (volume.restrict Ω) :=
  ((Complex.continuous_ofReal.comp hf.2.1.continuous).integrable_of_hasCompactSupport
    (hf.1.comp_left Complex.ofReal_zero)).integrableOn

private lemma memLp_ofReal_smooth {Ω : Set Euclid3} {f : Euclid3 → ℝ}
    (hf : IsSmoothCompactSupportedOn Ω f) (q : ℝ) :
    MemLp (fun x ↦ (f x : ℂ)) (ENNReal.ofReal q) (volume.restrict Ω) :=
  ((Complex.continuous_ofReal.comp hf.2.1.continuous).memLp_of_hasCompactSupport
    (hf.1.comp_left Complex.ofReal_zero)).restrict Ω

private lemma curlBumpVec3_not_ae_zero {Ω : Set Euclid3} {χ : Euclid3 → ℝ}
    (hd2 : ¬ (partialDerivReal 2 χ =ᵐ[volume.restrict Ω] 0)) :
    ¬ (curlBumpVec3 χ =ᵐ[volume.restrict Ω] 0) :=
  fun hae ↦ hd2 (hae.mono fun _ hx ↦ Complex.ofReal_eq_zero.mp
    (by simpa using congrArg (fun v : Vec3C ↦ v 1) hx))

private lemma single_zero_one_ne_zero :
    (EuclideanSpace.single (0 : Fin 3) (1 : ℂ) : Vec3C) ≠ 0 := fun h0 ↦
  one_ne_zero (show (1 : ℂ) = 0 by simpa using congrArg (fun w : Vec3C ↦ w 0) h0)

private lemma truncatedDomain_compl_closedBall_eq_shell {r₁ r₂ : ℝ} :
    truncatedDomain (closedBall (0 : Euclid3) r₁)ᶜ r₂ = sphericalShell 3 r₁ r₂ := by
  ext x; simp only [mem_truncatedDomain, mem_compl_iff, mem_closedBall, dist_zero_right, not_le,
    mem_sphericalShell]

private lemma shell_trunc_props {r : ℝ} (hr : 1 < r) :
    let ΩR := truncatedDomain (closedBall (0 : Euclid3) 1)ᶜ r
    IsOpen ΩR ∧ ΩR.Nonempty ∧ 0 < volume ΩR := by
  intro ΩR; dsimp [ΩR]; rw [truncatedDomain_compl_closedBall_eq_shell]
  exact ⟨isOpen_sphericalShell 3 1 r, sphericalShell_nonempty_of_lt (by omega) zero_le_one hr,
    volume_sphericalShell_pos (by omega) zero_le_one hr⟩

private lemma unitMultiIndex_ne_zero (k : Fin 3) : unitMultiIndex k ≠ 0 := fun h0 ↦ by
  have hk := congrFun h0 k; simp at hk

private lemma unitMultiIndex_add_ne_zero (k l : Fin 3) :
    unitMultiIndex k + unitMultiIndex l ≠ 0 := fun h0 ↦ by
  have hk := congrFun h0 k; simp at hk

private lemma setIntegral_multiIndexPartialDeriv_eq_zero {Ω : Set Euclid3} {α : Fin 3 → ℕ}
    (hα : α ≠ 0) {φ : Euclid3 → ℝ} (hφ : IsSmoothCompactSupportedOn Ω φ) :
    ∫ x in Ω, multiIndexPartialDeriv α φ x = 0 := by
  obtain ⟨k, hk⟩ : ∃ k : Fin 3, 0 < α k := by
    by_contra h; push Not at h; exact hα (funext fun k ↦ Nat.eq_zero_of_le_zero (h k))
  let β : Fin 3 → ℕ := fun j ↦ if j = k then α j - 1 else α j
  have hadd : unitMultiIndex k + β = α := by
    ext j; by_cases hj : j = k
    · subst hj; simp only [Pi.add_apply, unitMultiIndex_self, ↓reduceIte, β]; omega
    · simp [β, hj]
  rw [← hadd, multiIndexPartialDeriv_add (unitMultiIndex k) β hφ.2.1,
    multiIndexPartialDeriv_unitMultiIndex]
  exact setIntegral_partialDeriv_eq_zero_of_isSmoothCompactSupportedOn
    (hφ.multiIndexPartialDeriv β) k

private lemma setIntegral_ofReal_multiIndexPartialDeriv_eq_zero {Ω : Set Euclid3}
    {α : Fin 3 → ℕ} (hα : α ≠ 0) {φ : Euclid3 → ℝ}
    (hφ : IsSmoothCompactSupportedOn Ω φ) :
    ∫ x in Ω, (multiIndexPartialDeriv α φ x : ℂ) = 0 := by
  rw [show ∫ x in Ω, (multiIndexPartialDeriv α φ x : ℂ) =
      ((∫ x in Ω, multiIndexPartialDeriv α φ x : ℝ) : ℂ) from integral_ofReal,
    setIntegral_multiIndexPartialDeriv_eq_zero hα hφ, Complex.ofReal_zero]

private lemma setIntegral_ofReal_partialDeriv_eq_zero {Ω : Set Euclid3} (k : Fin 3)
    {φ : Euclid3 → ℝ} (hφ : IsSmoothCompactSupportedOn Ω φ) :
    ∫ x in Ω, (partialDerivReal k φ x : ℂ) = 0 := by
  simpa only [multiIndexPartialDeriv_unitMultiIndex] using
    setIntegral_ofReal_multiIndexPartialDeriv_eq_zero (unitMultiIndex_ne_zero k) hφ

private lemma isZeroMeanOn_ofReal_partialDeriv {Ω : Set Euclid3} (k : Fin 3) {χ : Euclid3 → ℝ}
    (hχ : IsSmoothCompactSupportedOn Ω χ) :
    IsZeroMeanOn Ω (fun x ↦ (partialDerivReal k χ x : ℂ)) :=
  ⟨integrable_ofReal_smooth (hχ.partialDerivReal k),
    setIntegral_ofReal_partialDeriv_eq_zero k hχ⟩

private lemma hasMultiIndexWeakDeriv_const_zero (Ω : Set Euclid3) {α : Fin 3 → ℕ}
    (hα : α ≠ 0) (c : ℝ) : HasMultiIndexWeakDeriv Ω α (fun _ : Euclid3 ↦ c) 0 :=
  ⟨locallyIntegrableOn_const c, locallyIntegrableOn_const 0, fun φ hφ ↦ by
    simp only [Pi.zero_apply, zero_mul, integral_zero, mul_zero, integral_const_mul,
      setIntegral_multiIndexPartialDeriv_eq_zero hα hφ]⟩

private lemma hasWeakGradScalarOn_const (Ω : Set Euclid3) (c : ℂ) :
    HasWeakGradScalarOn Ω (fun _ ↦ c) 0 := fun k ↦
  ⟨hasMultiIndexWeakDeriv_const_zero Ω (unitMultiIndex_ne_zero k) c.re,
    hasMultiIndexWeakDeriv_const_zero Ω (unitMultiIndex_ne_zero k) c.im⟩

private lemma hasWeakSpatialHessVec_const (Ω : Set Euclid3) (v : Vec3C) :
    HasWeakSpatialHessVec Ω (fun _ ↦ v) 0 0 :=
  ⟨fun j k ↦ ⟨hasMultiIndexWeakDeriv_const_zero Ω (unitMultiIndex_ne_zero k) (v j).re,
      hasMultiIndexWeakDeriv_const_zero Ω (unitMultiIndex_ne_zero k) (v j).im⟩,
    fun j k l ↦
      ⟨⟨hasMultiIndexWeakDeriv_const_zero Ω (unitMultiIndex_add_ne_zero k l) (v j).re,
        hasMultiIndexWeakDeriv_const_zero Ω (unitMultiIndex_add_ne_zero k l) (v j).im⟩,
      ⟨hasMultiIndexWeakDeriv_const_zero Ω (unitMultiIndex_ne_zero l) 0,
        hasMultiIndexWeakDeriv_const_zero Ω (unitMultiIndex_ne_zero l) 0⟩⟩⟩

private lemma lpNorm_pos_of_memLp_not_ae_zero {E : Type*} [NormedAddCommGroup E]
    {μ : Measure Euclid3} {f : Euclid3 → E} {q : ℝ} (hq : 0 < q)
    (hf : MemLp f (ENNReal.ofReal q) μ) (hnz : ¬ (f =ᵐ[μ] 0)) :
    0 < lpNorm f (ENNReal.ofReal q) μ :=
  lt_of_le_of_ne lpNorm_nonneg (Ne.symm fun h0 ↦ hnz
    ((eLpNorm_eq_zero_iff (ENNReal.ofReal_pos.mpr hq).ne').mp
      ((ENNReal.toReal_eq_zero_iff _).mp h0 |>.resolve_right hf.eLpNorm_lt_top.ne)))

private lemma lpNorm_const_pos_of_pos_lt_top {E : Type*} [NormedAddCommGroup E] {U : Set Euclid3}
    {c : E} (hc : c ≠ 0) (hpos : 0 < volume U) (hfin : volume U < ⊤) {q : ℝ} (hq : 0 < q) :
    0 < lpNorm (fun _ : Euclid3 ↦ c) (ENNReal.ofReal q) (volume.restrict U) := by
  have : IsFiniteMeasure (volume.restrict U) := ⟨by simp [hfin]⟩
  refine lpNorm_pos_of_memLp_not_ae_zero hq (memLp_const c) fun hae ↦ ?_
  simp only [Filter.EventuallyEq, Pi.zero_apply, ae_iff] at hae
  rw [show {a : Euclid3 | ¬ c = 0} = Set.univ by ext; simp [hc],
    Measure.restrict_apply_univ] at hae
  exact hpos.ne' hae

private lemma not_ae_zero_const_of_open_nonempty {E : Type*} [NormedAddCommGroup E]
    {Ω : Set Euclid3} (hΩ : IsOpen Ω) (hne : Ω.Nonempty) {c : E} (hc : c ≠ 0) :
    ¬ ((fun _ : Euclid3 ↦ c) =ᵐ[volume.restrict Ω] 0) := by
  intro hae; obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hΩ x₀ hx₀
  have hae' := ae_restrict_of_ae_restrict_of_subset hsub hae
  simp only [Pi.zero_apply, ae_iff] at hae'
  rw [Measure.restrict_apply' isOpen_ball.measurableSet,
    show {x : Euclid3 | ¬ c = 0} ∩ ball x₀ r = ball x₀ r by ext; simp [hc]] at hae'
  exact (measure_ball_pos volume x₀ hr).ne' hae'

private lemma continuous_hasCompactSupport_of_coord {ι : Type*} [Finite ι] {Ω : Set Euclid3}
    {F : Euclid3 → EuclideanSpace ℂ ι} {f g : ι → Euclid3 → ℝ}
    (hF : ∀ x i, F x i = (f i x : ℂ) + Complex.I * (g i x : ℂ))
    (hf : ∀ i, IsSmoothCompactSupportedOn Ω (f i))
    (hg : ∀ i, IsSmoothCompactSupportedOn Ω (g i)) :
    Continuous F ∧ HasCompactSupport F ∧ tsupport F ⊆ Ω := by
  rw [show F = fun x ↦ WithLp.toLp 2 fun i ↦ (f i x : ℂ) + Complex.I * (g i x : ℂ) by
    ext x i; exact hF x i]
  have hK : IsCompact (⋃ i : ι, tsupport (f i) ∪ tsupport (g i)) :=
    isCompact_iUnion fun i ↦ (hf i).1.isCompact.union (hg i).1.isCompact
  have hsub : Function.support (fun x ↦ WithLp.toLp 2 fun i ↦
      (f i x : ℂ) + Complex.I * (g i x : ℂ)) ⊆
      ⋃ i : ι, tsupport (f i) ∪ tsupport (g i) := by
    intro x hx; rw [Function.mem_support] at hx; by_contra hnot; apply hx; ext i
    change (f i x : ℂ) + Complex.I * (g i x : ℂ) = 0
    rw [image_eq_zero_of_notMem_tsupport fun hm ↦ hnot (mem_iUnion.mpr ⟨i, Or.inl hm⟩),
      image_eq_zero_of_notMem_tsupport fun hm ↦ hnot (mem_iUnion.mpr ⟨i, Or.inr hm⟩)]; simp
  exact ⟨(PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦
      (Complex.continuous_ofReal.comp (hf i).2.1.continuous).add
        ((Complex.continuous_ofReal.comp (hg i).2.1.continuous).const_mul Complex.I)),
    HasCompactSupport.of_support_subset_isCompact hK hsub,
    (closure_minimal hsub hK.isClosed).trans (iUnion_subset fun i ↦
      union_subset (hf i).2.2 (hg i).2.2)⟩

private lemma continuous_hasCompactSupport_of_isSmoothCompactVec3TestOn {Ω : Set Euclid3}
    {v : Euclid3 → Vec3C} (hv : IsSmoothCompactVec3TestOn Ω v) :
    (Continuous v ∧ HasCompactSupport v ∧ tsupport v ⊆ Ω) ∧
    (Continuous (classicalGradVec3C v) ∧ HasCompactSupport (classicalGradVec3C v) ∧
      tsupport (classicalGradVec3C v) ⊆ Ω) ∧
    (Continuous (classicalHessVec3C v) ∧ HasCompactSupport (classicalHessVec3C v) ∧
      tsupport (classicalHessVec3C v) ⊆ Ω) :=
  ⟨continuous_hasCompactSupport_of_coord (fun _ _ ↦ by apply Complex.ext <;> simp)
      (fun j ↦ (hv j).1) (fun j ↦ (hv j).2),
    continuous_hasCompactSupport_of_coord (classicalGradVec3C_apply v)
      (fun jk ↦ (hv jk.1).1.partialDerivReal jk.2) (fun jk ↦ (hv jk.1).2.partialDerivReal jk.2),
    continuous_hasCompactSupport_of_coord (classicalHessVec3C_apply v)
      (fun jkl ↦ (hv jkl.1).1.multiIndexPartialDeriv
        (unitMultiIndex jkl.2.1 + unitMultiIndex jkl.2.2))
      (fun jkl ↦ (hv jkl.1).2.multiIndexPartialDeriv
        (unitMultiIndex jkl.2.1 + unitMultiIndex jkl.2.2))⟩

private lemma partialDerivReal_comp_sub (a : Euclid3) (k : Fin 3) {f : Euclid3 → ℝ}
    (hf : ContDiff ℝ ∞ f) (x : Euclid3) :
    partialDerivReal k (fun y ↦ f (y - a)) x = partialDerivReal k f (x - a) := by
  rw [partialDerivReal_apply, partialDerivReal_apply]
  have hfd : HasFDerivAt (fun y : Euclid3 ↦ f (y - a))
      ((fderiv ℝ f (x - a)).comp (ContinuousLinearMap.id ℝ Euclid3)) x :=
    (hf.differentiable (by simp) (x - a)).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const a)
  rw [hfd.fderiv]; rfl

private lemma multiIndexPartialDeriv_comp_sub (a : Euclid3) (α : Fin 3 → ℕ)
    {f : Euclid3 → ℝ} (hf : ContDiff ℝ ∞ f) (x : Euclid3) :
    multiIndexPartialDeriv α (fun y ↦ f (y - a)) x = multiIndexPartialDeriv α f (x - a) := by
  have hcd (i : Fin 3) (m : ℕ) (g : Euclid3 → ℝ) (hg : ContDiff ℝ ∞ g) :
      ContDiff ℝ ∞ ((partialDerivReal i)^[m] g) := by
    induction m with
    | zero => exact hg
    | succ m ih => rw [Function.iterate_succ_apply']; exact contDiff_partialDerivReal i ih
  have hit (i : Fin 3) (m : ℕ) : ∀ (g : Euclid3 → ℝ), ContDiff ℝ ∞ g → ∀ y,
      (partialDerivReal i)^[m] (fun z ↦ g (z - a)) y = (partialDerivReal i)^[m] g (y - a) := by
    induction m with
    | zero => intro _ _ _; rfl
    | succ m ih =>
      intro g hg y; rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        funext (ih g hg)]; exact partialDerivReal_comp_sub a i (hcd i m g hg) y
  change (partialDerivReal 0)^[α 0] ((partialDerivReal 1)^[α 1] ((partialDerivReal 2)^[α 2]
    (fun y ↦ f (y - a)))) x = _
  rw [funext (hit 2 (α 2) f hf), funext (hit 1 (α 1) _ (hcd 2 (α 2) f hf)),
    hit 0 (α 0) _ (hcd 1 (α 1) _ (hcd 2 (α 2) f hf)) x]; rfl

private lemma lpNorm_comp_sub_exterior {E : Type} [NormedAddCommGroup E] {Ω : Set Euclid3}
    (hΩm : MeasurableSet Ω) {g : Euclid3 → E} {a : Euclid3} {q : ℝ}
    (hg_ae : AEStronglyMeasurable g volume) (hsupp : ∀ x, x ∉ Ω → g (x - a) = 0) :
    lpNorm (fun x ↦ g (x - a)) (ENNReal.ofReal q) (volume.restrict Ω) =
      lpNorm g (ENNReal.ofReal q) volume := by
  have hind : Ω.indicator (fun x ↦ g (x - a)) = fun x ↦ g (x - a) := by
    ext x; by_cases hx : x ∈ Ω
    · simp [hx]
    · rw [Set.indicator_of_notMem hx]; exact (hsupp x hx).symm
  rw [lpNorm, ← eLpNorm_indicator_eq_eLpNorm_restrict hΩm.nullMeasurableSet, hind]
  change (eLpNorm (g ∘ fun x ↦ x - a) (ENNReal.ofReal q) volume).toReal = _
  rw [eLpNorm_comp_measurePreserving hg_ae (measurePreserving_sub_right volume a)]; rfl

private lemma setIntegral_divOfGrad_classicalGrad_eq_zero {U : Set Euclid3} {Φ : Euclid3 → Vec3C}
    (hΦ : IsSmoothCompactVec3TestOn U Φ) :
    ∫ x in U, divOfGrad (classicalGradVec3C Φ x) = 0 := by
  have hc := memLp_one_iff_integrable.mp (memLp_of_isSmoothCompactVec3TestOn_lp hΦ 1 (U := U)).2.1
  simp_rw [divOfGrad_def]; rw [integral_finsetSum _ fun k _ ↦ hc.norm.mono'
    ((PiLp.continuous_apply 2 _ (k, k)).comp_aestronglyMeasurable hc.aestronglyMeasurable)
    (Eventually.of_forall fun x ↦ by
      simpa using PiLp.norm_apply_le (classicalGradVec3C Φ x) (k, k))]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [show (fun x ↦ classicalGradVec3C Φ x (k, k)) = fun x ↦
        (partialDerivReal k (fun y ↦ (Φ y k).re) x : ℂ) +
        Complex.I * (partialDerivReal k (fun y ↦ (Φ y k).im) x : ℂ) from
      funext fun x ↦ classicalGradVec3C_apply Φ x (k, k),
    integral_add (integrable_ofReal_smooth ((hΦ k).1.partialDerivReal k))
      ((integrable_ofReal_smooth ((hΦ k).2.partialDerivReal k)).const_mul Complex.I),
    integral_const_mul, setIntegral_ofReal_partialDeriv_eq_zero k (hΦ k).1,
    setIntegral_ofReal_partialDeriv_eq_zero k (hΦ k).2]; simp

private lemma memLp_continuous_hasCompactSupport_torusSpace {E : Type*} [NormedAddCommGroup E]
    (T : ℝ) [Fact (0 < T)] {f : Euclid3 → E} (hf_c : Continuous f) (hf_s : HasCompactSupport f)
    (q : ℝ) :
    MemLp (fun p : AddCircle T × Euclid3 ↦ f p.2) (ENNReal.ofReal q) (torusSpaceMeasure T) :=
  (hf_c.comp continuous_snd).memLp_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact (isCompact_univ.prod hf_s.isCompact)
      fun ⟨t, _⟩ hx ↦ ⟨mem_univ t, subset_tsupport f hx⟩)

private noncomputable abbrev lTest (T : ℝ) (φ : ℝ × Euclid3 → ℝ)
    (hφ : IsPeriodicSpaceTimeTest T φ) (q : AddCircle T × Euclid3) : ℂ :=
  (liftPeriodicSpaceTime T φ hφ.2.1 q : ℂ)

private noncomputable abbrev lTime (T : ℝ) (φ : ℝ × Euclid3 → ℝ)
    (hφ : IsPeriodicSpaceTimeTest T φ) (q : AddCircle T × Euclid3) : ℂ :=
  (liftPeriodicSpaceTime T _ (timePartialSpaceTime_periodic hφ.2.1) q : ℂ)

private noncomputable abbrev lSpace (T : ℝ) (α : Fin 3 → ℕ) (φ : ℝ × Euclid3 → ℝ)
    (hφ : IsPeriodicSpaceTimeTest T φ) (q : AddCircle T × Euclid3) : ℂ :=
  (liftPeriodicSpaceTime T _ (spaceMultiPartialSpaceTime_periodic α hφ.2.1) q : ℂ)

private lemma integrable_stationary_mul_lift_test (T : ℝ) [Fact (0 < T)] {g : Euclid3 → ℂ}
    (hg : Continuous g) {ψ : ℝ × Euclid3 → ℝ} (hψ : IsPeriodicSpaceTimeTest T ψ) :
    Integrable (fun q : AddCircle T × Euclid3 ↦ g q.2 * lTest T ψ hψ q)
      (torusSpaceMeasure T) := by
  obtain ⟨_, _, hR⟩ := hψ.2.2
  exact ((hg.comp continuous_snd).mul (Complex.continuous_ofReal.comp
    (continuous_liftPeriodicSpaceTime T hψ.1.continuous hψ.2.1))).integrable_of_hasCompactSupport
    (((hasCompactSupport_liftPeriodicSpaceTime hψ.2.1 hR).comp_left Complex.ofReal_zero).mul_left)

private lemma integral_torusSpace_timePartial_eq_zero (T : ℝ) [Fact (0 < T)]
    {φ : ℝ × Euclid3 → ℝ} (hφ : IsPeriodicSpaceTimeTest T φ) :
    ∫ q, lTime T φ hφ q ∂(torusSpaceMeasure T) = 0 := by
  have hint : Integrable (lTime T φ hφ) (torusSpaceMeasure T) := by
    simpa only [one_mul] using integrable_stationary_mul_lift_test T (g := fun _ ↦ (1 : ℂ))
      continuous_const hφ.timePartial
  rw [torusSpaceMeasure_def, ← integral_prod_swap]
  refine (integral_prod _ hint.swap).trans
    (integral_eq_zero_of_ae (Eventually.of_forall fun x ↦ ?_))
  dsimp only [Function.comp_def, Prod.swap, lTime]
  rw [show ∫ t : AddCircle T, (liftPeriodicSpaceTime T (timePartialSpaceTime φ)
        (timePartialSpaceTime_periodic hφ.2.1) (t, x) : ℂ) ∂(@AddCircle.haarAddCircle T _) =
      ((∫ t : AddCircle T, liftPeriodicSpaceTime T (timePartialSpaceTime φ)
        (timePartialSpaceTime_periodic hφ.2.1) (t, x)
        ∂(@AddCircle.haarAddCircle T _) : ℝ) : ℂ) from integral_ofReal,
    integral_haarAddCircle_timePartialSpaceTime_eq_zero T hφ x, Complex.ofReal_zero]; rfl

private lemma integral_torusSpace_spacePartial_eq_zero (T : ℝ) [Fact (0 < T)] {α : Fin 3 → ℕ}
    (hα : α ≠ 0) {φ : ℝ × Euclid3 → ℝ} (hφ : IsPeriodicSpaceTimeTest T φ) :
    ∫ q, lSpace T α φ hφ q ∂(torusSpaceMeasure T) = 0 := by
  have hint : Integrable (lSpace T α φ hφ) (torusSpaceMeasure T) := by
    simpa only [one_mul] using integrable_stationary_mul_lift_test T (g := fun _ ↦ (1 : ℂ))
      continuous_const (hφ.spaceMultiPartial α)
  rw [torusSpaceMeasure_def]
  refine (integral_prod _ hint).trans (integral_eq_zero_of_ae (Eventually.of_forall fun t ↦ ?_))
  obtain ⟨τ, rfl⟩ := QuotientAddGroup.mk_surjective t; dsimp only [lSpace]
  have h0 := setIntegral_ofReal_multiIndexPartialDeriv_eq_zero hα
    (isSmoothCompactSupportedOn_univ_slice hφ τ)
  rw [Measure.restrict_univ] at h0
  rw [show (fun x : Euclid3 ↦ (liftPeriodicSpaceTime T (spaceMultiPartialSpaceTime α φ)
        (spaceMultiPartialSpaceTime_periodic α hφ.2.1) ((τ : AddCircle T), x) : ℂ)) =
      fun x ↦ (multiIndexPartialDeriv α (fun y ↦ φ (τ, y)) x : ℂ) by
    ext x; rw [liftPeriodicSpaceTime_coe, spaceMultiPartialSpaceTime_apply], h0]; rfl

private lemma hasSpaceTimeSpatialWeakDeriv_const (T : ℝ) [Fact (0 < T)] {α : Fin 3 → ℕ}
    (hα : α ≠ 0) (c : ℂ) :
    HasSpaceTimeSpatialWeakDeriv T α (fun _ : AddCircle T × Euclid3 ↦ c) 0 :=
  ⟨locallyIntegrable_const c, locallyIntegrable_const 0, fun φ hφ ↦ by
    simp only [Pi.zero_apply]
    rw [integral_const_mul, integral_torusSpace_spacePartial_eq_zero T hα hφ, mul_zero]; simp⟩

private lemma integral_sub_add_sub {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {a b c d : α → ℂ} (ha : Integrable a μ) (hb : Integrable b μ) (hc : Integrable c μ)
    (hd : Integrable d μ) : ∫ q, (a q - b q + c q - d q) ∂μ =
      (∫ q, a q ∂μ) - (∫ q, b q ∂μ) + (∫ q, c q ∂μ) - ∫ q, d q ∂μ := by
  have hab : Integrable (fun q ↦ a q - b q) μ := ha.sub hb
  have habc : Integrable (fun q ↦ a q - b q + c q) μ := hab.add hc
  rw [integral_sub habc hd, integral_add hab hc, integral_sub ha hb]

private lemma integral_finsetSum_stationary_spaceDeriv {ι : Type*} [Fintype ι] {T : ℝ}
    [Fact (0 < T)] {α : ι → Fin 3 → ℕ} {u₀ w₀ : ι → Euclid3 → ℂ}
    (hu : ∀ i, Continuous (u₀ i)) (hw : ∀ i, Continuous (w₀ i))
    {ψ : ι → ℝ × Euclid3 → ℝ} (hψ : ∀ i, IsPeriodicSpaceTimeTest T (ψ i))
    (hd : ∀ i, HasSpaceTimeSpatialWeakDeriv T (α i)
      (fun q ↦ u₀ i q.2) (fun q ↦ w₀ i q.2)) :
    ∫ q, (∑ i : ι, u₀ i q.2 * lSpace T (α i) (ψ i) (hψ i) q) ∂(torusSpaceMeasure T) =
      ∫ q, (∑ i : ι, (-1 : ℂ) ^ multiIndexAbs (α i) * w₀ i q.2 * lTest T (ψ i) (hψ i) q)
        ∂(torusSpaceMeasure T) := by
  rw [integral_finsetSum _ fun i _ ↦
        integrable_stationary_mul_lift_test T (hu i) ((hψ i).spaceMultiPartial (α i)),
    integral_finsetSum _ fun i _ ↦
      integrable_stationary_mul_lift_test T ((hw i).const_mul _) (hψ i)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [(hd i).2.2 (ψ i) (hψ i), ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)

private lemma oseen_test_rearrange (lam : ℂ) {a b c d : Fin 3 → ℂ}
    {f : Fin 3 → Fin 3 → ℂ} (p : ℂ) :
    (∑ j : Fin 3, a j * (b j - (∑ k : Fin 3, f j k) + lam * c j)) - p * ∑ k : Fin 3, d k =
      (∑ j : Fin 3, a j * b j) - (∑ jk : Fin 3 × Fin 3, a jk.1 * f jk.1 jk.2) +
      (∑ j : Fin 3, (lam * a j) * c j) - ∑ k : Fin 3, p * d k := by
  simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum,
    Fintype.sum_prod_type]; congr 2; exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma oseen_rhs_rearrange (lam s : ℂ) {v Dv Dp φ : Fin 3 → ℂ}
    {D2v : Fin 3 → Fin 3 → ℂ} :
    (∑ j : Fin 3, (Complex.I * s * v j) * φ j) -
      (∑ jk : Fin 3 × Fin 3, (-1 : ℂ) ^ 2 * D2v jk.1 jk.2 * φ jk.1) +
      (∑ j : Fin 3, (-1 : ℂ) ^ 1 * (lam * Dv j) * φ j) -
      (∑ k : Fin 3, (-1 : ℂ) ^ 1 * Dp k * φ k) =
    ∑ j : Fin 3,
      (Complex.I * s * v j - (∑ k : Fin 3, D2v j k) - lam * Dv j + Dp j) * φ j := by
  simp only [neg_one_sq, pow_one, one_mul, neg_mul, Fintype.sum_prod_type, ← Finset.sum_mul,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma isDistributionalModifiedTimePeriodicOseen_of_stationary
    (T lam s : ℝ) [Fact (0 < T)] {v₀ : Euclid3 → Vec3C} {Dv₀ : Euclid3 → Mat3C}
    {D2v₀ : Euclid3 → Hess3C} {p₀ : Euclid3 → ℂ} {Dp₀ : Euclid3 → Vec3C}
    (hv₀_c : Continuous v₀) (hDv₀_c : Continuous Dv₀) (hD2v₀_c : Continuous D2v₀)
    (hp₀_c : Continuous p₀) (hDp₀_c : Continuous Dp₀)
    (hdiv : ∀ x, divOfGrad (Dv₀ x) = 0)
    (hhess : HasSpaceTimeSpatialHessVec T
      (fun q ↦ v₀ q.2) (fun q ↦ Dv₀ q.2) (fun q ↦ D2v₀ q.2))
    (hgrad : HasSpaceTimeSpatialGradScalar T (fun q ↦ p₀ q.2) (fun q ↦ Dp₀ q.2))
    (htime : HasWeakShiftedTimeDerivVec T s (fun q ↦ v₀ q.2)
      (fun q ↦ (Complex.I * (s : ℂ)) • v₀ q.2)) :
    IsDistributionalModifiedTimePeriodicOseen T lam s
      (fun q ↦ (Complex.I * (s : ℂ)) • v₀ q.2 - laplacianOfHess (D2v₀ q.2) -
        (lam : ℂ) • gradCol (Dv₀ q.2) 0 + Dp₀ q.2)
      (fun q ↦ v₀ q.2) (fun q ↦ p₀ q.2) := by
  have hv_c (j : Fin 3) : Continuous (fun x ↦ v₀ x j) :=
    (PiLp.continuous_apply 2 _ j).comp hv₀_c
  have hDv_c (j k : Fin 3) : Continuous (fun x ↦ Dv₀ x (j, k)) :=
    (PiLp.continuous_apply 2 _ (j, k)).comp hDv₀_c
  have hD2v_c (j k l : Fin 3) : Continuous (fun x ↦ D2v₀ x (j, k, l)) :=
    (PiLp.continuous_apply 2 _ (j, k, l)).comp hD2v₀_c
  have hDp_c (j : Fin 3) : Continuous (fun x ↦ Dp₀ x j) :=
    (PiLp.continuous_apply 2 _ j).comp hDp₀_c
  refine ⟨(hv₀_c.comp continuous_snd).locallyIntegrable,
    (hp₀_c.comp continuous_snd).locallyIntegrable,
    ((((hv₀_c.const_smul (Complex.I * (s : ℂ))).sub
      (continuous_laplacianOfHess.comp hD2v₀_c)).sub
      (((continuous_gradCol 0).comp hDv₀_c).const_smul (lam : ℂ))).add hDp₀_c
      |>.comp continuous_snd).locallyIntegrable, fun φ hφ ↦ ?_, fun Φ hΦ ↦ ?_⟩
  · rw [integral_finsetSum_stationary_spaceDeriv hv_c (fun k ↦ hDv_c k k)
      (fun _ ↦ hφ) (fun k ↦ hhess.1 k k)]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun q ↦ ?_)
    have h0 : ∑ k : Fin 3, Dv₀ q.2 (k, k) = 0 := hdiv q.2
    simp only [multiIndexAbs_unitMultiIndex, pow_one, neg_mul, one_mul, Finset.sum_neg_distrib,
      ← Finset.sum_mul]; rw [h0, zero_mul, neg_zero]; rfl
  · have hst := fun {g : Euclid3 → ℂ} (hg : Continuous g) {ψ : ℝ × Euclid3 → ℝ}
        (hψ : IsPeriodicSpaceTimeTest T ψ) ↦ integrable_stationary_mul_lift_test T hg hψ
    have ht1 (j : Fin 3) : Integrable (fun q ↦ v₀ q.2 j * ((Complex.I * (s : ℂ)) *
        lTest T _ (hΦ j) q - lTime T _ (hΦ j) q)) (torusSpaceMeasure T) :=
      (((hst (hv_c j) (hΦ j)).const_mul (Complex.I * (s : ℂ))).sub
        (hst (hv_c j) (hΦ j).timePartial)).congr
        (Eventually.of_forall fun _ ↦ by simp only [Pi.sub_apply]; ring)
    have hI₁ : ∫ q, (∑ j : Fin 3, v₀ q.2 j * ((Complex.I * (s : ℂ)) *
          lTest T _ (hΦ j) q - lTime T _ (hΦ j) q)) ∂(torusSpaceMeasure T) =
        ∫ q, (∑ j : Fin 3, ((Complex.I * (s : ℂ)) * v₀ q.2 j) * lTest T _ (hΦ j) q)
          ∂(torusSpaceMeasure T) := by
      rw [integral_finsetSum _ fun j _ ↦ ht1 j, integral_finsetSum _ fun j _ ↦
        hst ((hv_c j).const_mul (Complex.I * (s : ℂ))) (hΦ j)]
      exact Finset.sum_congr rfl fun j _ ↦ htime.2.2 j (fun r ↦ Φ r j) (hΦ j)
    have hI₂ := integral_finsetSum_stationary_spaceDeriv (fun jk : Fin 3 × Fin 3 ↦ hv_c jk.1)
      (fun jk ↦ hD2v_c jk.1 jk.2 jk.2) (fun jk ↦ hΦ jk.1)
      (fun jk ↦ (hhess.2 jk.1 jk.2 jk.2).1)
    have hI₃ := integral_finsetSum_stationary_spaceDeriv
      (fun j ↦ (hv_c j).const_mul (lam : ℂ)) (fun j ↦ (hDv_c j 0).const_mul (lam : ℂ))
      hΦ (fun j ↦ (hhess.1 j 0).smul (lam : ℂ))
    have hI₄ := integral_finsetSum_stationary_spaceDeriv (fun _ ↦ hp₀_c) hDp_c hΦ hgrad
    have h2 (k : Fin 3) : multiIndexAbs (unitMultiIndex k + unitMultiIndex k) = 2 := by
      rw [multiIndexAbs_add, multiIndexAbs_unitMultiIndex]
    rw [integral_congr_ae (Eventually.of_forall fun q ↦ oseen_test_rearrange (lam : ℂ)
          (a := fun j ↦ v₀ q.2 j)
          (b := fun j ↦ (Complex.I * (s : ℂ)) * lTest T _ (hΦ j) q - lTime T _ (hΦ j) q)
          (c := fun j ↦ lSpace T (unitMultiIndex 0) _ (hΦ j) q)
          (d := fun k ↦ lSpace T (unitMultiIndex k) _ (hΦ k) q)
          (f := fun j k ↦ lSpace T (unitMultiIndex k + unitMultiIndex k) _ (hΦ j) q) (p₀ q.2)),
      integral_sub_add_sub (integrable_finsetSum _ fun j _ ↦ ht1 j)
        (integrable_finsetSum _ fun jk : Fin 3 × Fin 3 ↦ fun _ ↦
          hst (hv_c jk.1) ((hΦ jk.1).spaceMultiPartial _))
        (integrable_finsetSum _ fun j _ ↦
          hst ((hv_c j).const_mul (lam : ℂ)) ((hΦ j).spaceMultiPartial _))
        (integrable_finsetSum _ fun k _ ↦ hst hp₀_c ((hΦ k).spaceMultiPartial _)),
      hI₁, hI₂, hI₃, hI₄, ← integral_sub_add_sub
        (integrable_finsetSum _ fun j _ ↦
          hst ((hv_c j).const_mul (Complex.I * (s : ℂ))) (hΦ j))
        (integrable_finsetSum _ fun jk : Fin 3 × Fin 3 ↦ fun _ ↦
          hst ((hD2v_c jk.1 jk.2 jk.2).const_mul _) (hΦ jk.1))
        (integrable_finsetSum _ fun j _ ↦
          hst (((hDv_c j 0).const_mul (lam : ℂ)).const_mul _) (hΦ j))
        (integrable_finsetSum _ fun k _ ↦ hst ((hDp_c k).const_mul _) (hΦ k))]
    exact integral_congr_ae (Eventually.of_forall fun q ↦ by
      simp only [h2, multiIndexAbs_unitMultiIndex, PiLp.add_apply, PiLp.sub_apply,
        PiLp.smul_apply, smul_eq_mul, laplacianOfHess_apply, gradCol_apply]
      exact oseen_rhs_rearrange (lam : ℂ) (s : ℂ) (v := fun j ↦ v₀ q.2 j)
        (Dv := fun j ↦ Dv₀ q.2 (j, 0)) (Dp := fun j ↦ Dp₀ q.2 j)
        (φ := fun j ↦ lTest T _ (hΦ j) q) (D2v := fun j k ↦ D2v₀ q.2 (j, k, k)))
end PrivateHelpers

public section

/-! ### 1. Bogovskii Annular Divergence Lift -/
section BogovskiiSharpness

/-- On any spherical shell $A = \{x \in \mathbb{R}^3 : R_1 < \|x\| < R_2\}$ ($0 < R_1 < R_2$),
there exists a non-a.e.-zero smooth compactly supported solenoidal velocity field $u$ with zero
Dirichlet trace, weak Hessian, $\mathrm{div}\,u = 0$ everywhere, and $u, Du, D^2 u \in L^q(A)$. -/
theorem exists_solenoidal_bump_sphericalShell {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR : R₁ < R₂)
    (q : ℝ) :
    let A := sphericalShell 3 R₁ R₂
    ∃ (u : Euclid3 → Vec3C) (Du : Euclid3 → Mat3C) (D2u : Euclid3 → Hess3C),
      ¬ (u =ᵐ[volume.restrict A] 0) ∧ HasZeroDirichletTraceOn A q u Du ∧
      HasWeakSpatialHessVec A u Du D2u ∧ (∀ x : Euclid3, divOfGrad (Du x) = 0) ∧
      MemLp u (ENNReal.ofReal q) (volume.restrict A) ∧
      MemLp Du (ENNReal.ofReal q) (volume.restrict A) ∧
      MemLp D2u (ENNReal.ofReal q) (volume.restrict A) := by
  intro A
  obtain ⟨χ, hχ, _, hd_ne⟩ := exists_smoothBump_partialDeriv_not_ae_zero
    (isOpen_sphericalShell 3 R₁ R₂) (sphericalShell_nonempty_of_lt (by omega) hR₁.le hR)
  have hu := isSmoothCompactVec3TestOn_curlBumpVec3 hχ
  obtain ⟨h1, h2, h3⟩ := memLp_of_isSmoothCompactVec3TestOn_lp hu (ENNReal.ofReal q) (U := A)
  exact ⟨curlBumpVec3 χ, classicalGradVec3C (curlBumpVec3 χ),
    classicalHessVec3C (curlBumpVec3 χ), curlBumpVec3_not_ae_zero (hd_ne 2),
    hasZeroDirichletTraceOn_of_isSmoothCompactVec3TestOn q hu,
    hasWeakSpatialHessVec_of_isSmoothCompactVec3TestOn hu,
    divOfGrad_classicalGrad_curlBumpVec3 hχ.2.1, h1, h2, h3⟩

/-- On any spherical shell $A = \{x \in \mathbb{R}^3 : R_1 < \|x\| < R_2\}$ ($0 < R_1 < R_2$),
there exist a non-a.e.-zero zero-mean scalar $h = \partial_{x_0}\chi$ and explicit compactly
supported $u = (\chi, 0, 0)$ solving $\mathrm{div}\,u = h$ everywhere in
$W^{2,q}(A) \cap W^{1,q}_0(A)$. -/
theorem exists_explicit_div_lift_sphericalShell {R₁ R₂ : ℝ} (hR₁ : 0 < R₁)
    (hR : R₁ < R₂) (q : ℝ) :
    let A := sphericalShell 3 R₁ R₂
    ∃ (h : Euclid3 → ℂ) (u : Euclid3 → Vec3C) (Du : Euclid3 → Mat3C)
      (D2u : Euclid3 → Hess3C),
      ¬ (h =ᵐ[volume.restrict A] 0) ∧ IsZeroMeanOn A h ∧
      MemLp h (ENNReal.ofReal q) (volume.restrict A) ∧ HasZeroDirichletTraceOn A q u Du ∧
      HasWeakSpatialHessVec A u Du D2u ∧ (∀ x : Euclid3, divOfGrad (Du x) = h x) ∧
      MemLp u (ENNReal.ofReal q) (volume.restrict A) ∧
      MemLp Du (ENNReal.ofReal q) (volume.restrict A) ∧
      MemLp D2u (ENNReal.ofReal q) (volume.restrict A) := by
  intro A
  obtain ⟨χ, hχ, _, hd_ne⟩ := exists_smoothBump_partialDeriv_not_ae_zero
    (isOpen_sphericalShell 3 R₁ R₂) (sphericalShell_nonempty_of_lt (by omega) hR₁.le hR)
  let h : Euclid3 → ℂ := fun x ↦ (partialDerivReal 0 χ x : ℂ)
  let u : Euclid3 → Vec3C := fun x ↦ EuclideanSpace.single 0 (χ x : ℂ)
  have hz : IsSmoothCompactComplexTestOn A 0 :=
    ⟨isSmoothCompactSupportedOn_zero A, isSmoothCompactSupportedOn_zero A⟩
  have hu : IsSmoothCompactVec3TestOn A u := fun j ↦ by
    fin_cases j
    exacts [by simpa [u] using isSmoothCompactComplexTestOn_ofReal hχ,
      by simpa [u] using hz, by simpa [u] using hz]
  have hdiv (x : Euclid3) : divOfGrad (classicalGradVec3C u x) = h x := by
    have hre0 : (fun y ↦ (u y 0).re) = χ := by ext; simp [u]
    have h0 (j : Fin 3) (hj : j ≠ 0) : (fun y ↦ (u y j).re) = 0 := by ext; simp [u, hj]
    have him (j : Fin 3) : (fun y ↦ (u y j).im) = 0 := by
      ext; by_cases hj : j = 0 <;> simp [u, hj]
    rw [divOfGrad_def, Fin.sum_univ_three]
    simp [classicalGradVec3C_apply, hre0, h0 1 (by decide), h0 2 (by decide), him, h]
  obtain ⟨h1, h2, h3⟩ := memLp_of_isSmoothCompactVec3TestOn_lp hu (ENNReal.ofReal q) (U := A)
  exact ⟨h, u, classicalGradVec3C u, classicalHessVec3C u,
    fun hae ↦ hd_ne 0 (hae.mono fun _ hx ↦ Complex.ofReal_eq_zero.mp hx),
    isZeroMeanOn_ofReal_partialDeriv 0 hχ, memLp_ofReal_smooth (hχ.partialDerivReal 0) q,
    hasZeroDirichletTraceOn_of_isSmoothCompactVec3TestOn q hu,
    hasWeakSpatialHessVec_of_isSmoothCompactVec3TestOn hu, hdiv, h1, h2, h3⟩

/-- Hypothesis-sharpness counterexample for the Bogovskii annular divergence lift: dropping
`IsZeroMeanOn A h` fails, because on $A = \{x \in \mathbb{R}^3 : R_1 < \|x\| < R_2\}$ ($0 < R_1 <
R_2$, $q > 1$), no $(u, Du)$ satisfies `HasZeroDirichletTraceOn A q u Du` with
$\mathrm{div}(Du) = 1$ a.e. on $A$. -/
theorem bogovskii_sharpness_drop_zero_mean {R₁ R₂ q : ℝ} (hR₁ : 0 < R₁) (hR : R₁ < R₂)
    (hq : 1 < q) :
    let A := sphericalShell 3 R₁ R₂
    ¬ ∃ (u : Euclid3 → Vec3C) (Du : Euclid3 → Mat3C), HasZeroDirichletTraceOn A q u Du ∧
      ∀ᵐ x ∂(volume.restrict A), divOfGrad (Du x) = 1 := by
  intro A; rintro ⟨u, Du, htr, hdiv⟩
  have htrunc : truncatedDomain A (R₂ + 1) = A := by
    rw [truncatedDomain_def, inter_eq_left.mpr
      ((sphericalShell_subset_ball 3 R₁ R₂).trans (ball_subset_ball (by linarith)))]
  let f : ContDiffBump (0 : Euclid3) := ⟨R₂ + 1 / 4, R₂ + 1 / 2, by linarith, by linarith⟩
  have hψ_sub : tsupport (f : Euclid3 → ℝ) ⊆ ball (0 : Euclid3) (R₂ + 1) := by
    rw [f.tsupport_eq]; exact closedBall_subset_ball (show R₂ + 1 / 2 < R₂ + 1 by linarith)
  obtain ⟨_, hDu_mem, happrox⟩ := htr (R₂ + 1) (by linarith); rw [htrunc] at hDu_mem
  obtain ⟨Φseq, hΦ_test, htend⟩ := happrox f ⟨f.hasCompactSupport, f.contDiff, hψ_sub⟩
  rw [htrunc] at hΦ_test htend
  have hDu_tend : Tendsto (fun n : ℕ ↦
      lpNorm (Du - classicalGradVec3C (Φseq n)) (ENNReal.ofReal q) (volume.restrict A))
      atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ lpNorm_nonneg) (fun n ↦ ?_) htend
    rw [sobolevW1qNormOn_def]
    refine le_add_of_nonneg_of_le lpNorm_nonneg
      (le_of_eq (congrArg ENNReal.toReal (eLpNorm_congr_ae ?_)))
    filter_upwards [ae_restrict_mem (isOpen_sphericalShell 3 R₁ R₂).measurableSet] with x hx
    have hnhds : (f : Euclid3 → ℝ) =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) := Filter.Eventually.mono
      (isOpen_ball.mem_nhds (ball_subset_ball (by linarith : R₂ ≤ R₂ + 1 / 4)
        (sphericalShell_subset_ball 3 R₁ R₂ hx)))
      fun _ hy ↦ f.one_of_mem_closedBall (ball_subset_closedBall hy)
    ext p; change Du x p - classicalGradVec3C (Φseq n) x p =
      u x p.1 * (partialDerivReal p.2 f x : ℂ) + (f x : ℂ) * Du x p -
        classicalGradVec3C (Φseq n) x p
    rw [hnhds.self_of_nhds, partialDerivReal_apply, hnhds.fderiv_eq, fderiv_fun_const]; simp
  have hA_fin := volume_sphericalShell_lt_top 3 R₁ R₂
  have hvol_pos := ENNReal.toReal_pos
    (volume_sphericalShell_pos (by omega) hR₁.le hR).ne' hA_fin.ne
  have hq_ge1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hq.le
  have : IsFiniteMeasure (volume.restrict A) := ⟨by simpa [A] using hA_fin⟩
  have hbound (n : ℕ) : (volume A).toReal ≤ Real.sqrt 3 * (volume A).toReal ^ (1 - 1 / q) *
      lpNorm (Du - classicalGradVec3C (Φseq n)) (ENNReal.ofReal q) (volume.restrict A) := by
    set d := Du - classicalGradVec3C (Φseq n)
    have hd_mem := hDu_mem.sub
      (memLp_of_isSmoothCompactVec3TestOn_lp (hΦ_test n) (ENNReal.ofReal q) (U := A)).2.1
    have hd_int := memLp_one_iff_integrable.mp (hd_mem.mono_exponent hq_ge1)
    have hΦ_m1 := (memLp_of_isSmoothCompactVec3TestOn_lp (hΦ_test n) 1 (U := A)).2.1
    have hvol_eq : ((volume A).toReal : ℂ) = ∫ x in A, divOfGrad (d x) := by
      have h1 : ∫ x in A, divOfGrad (Du x) = ((volume A).toReal : ℂ) := by
        rw [integral_congr_ae hdiv]; simp [Measure.real]
      rw [← h1, ← sub_zero (∫ x in A, divOfGrad (Du x)),
        ← setIntegral_divOfGrad_classicalGrad_eq_zero (hΦ_test n),
        ← integral_sub ((integrable_const (1 : ℂ)).congr (hdiv.mono fun _ hx ↦ hx.symm))
          (((memLp_one_iff_integrable.mp hΦ_m1).norm.const_mul (Real.sqrt 3)).mono'
            (continuous_divOfGrad.comp_aestronglyMeasurable hΦ_m1.aestronglyMeasurable)
            (Eventually.of_forall fun _ ↦ norm_divOfGrad_le _))]
      exact integral_congr_ae (Eventually.of_forall fun _ ↦ by
        simp [d, divOfGrad_def, Finset.sum_sub_distrib])
    have hnorm_le : (volume A).toReal ≤ Real.sqrt 3 * lpNorm d 1 (volume.restrict A) := by
      rw [lpNorm, eLpNorm_one_eq_lintegral_eNorm hd_int.aestronglyMeasurable,
        ← integral_norm_eq_lintegral_eNorm hd_int.aestronglyMeasurable, ← integral_const_mul]
      calc (volume A).toReal = ‖∫ x in A, divOfGrad (d x)‖ := by
            rw [← hvol_eq, Complex.norm_real, Real.norm_of_nonneg hvol_pos.le]
        _ ≤ ∫ x in A, ‖divOfGrad (d x)‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ x in A, Real.sqrt 3 * ‖d x‖ := integral_mono_of_nonneg
            (Eventually.of_forall fun _ ↦ norm_nonneg _) (hd_int.norm.const_mul (Real.sqrt 3))
            (Eventually.of_forall fun _ ↦ norm_divOfGrad_le _)
    have hholder : lpNorm d 1 (volume.restrict A) ≤
        (volume A).toReal ^ (1 - 1 / q) * lpNorm d (ENNReal.ofReal q) (volume.restrict A) := by
      have hr := ENNReal.toReal_mono (ENNReal.mul_ne_top hd_mem.eLpNorm_ne_top (by
          rw [Measure.restrict_apply_univ]; exact ENNReal.rpow_ne_top_of_nonneg (by
            rw [ENNReal.toReal_one, div_one, ENNReal.toReal_ofReal (by linarith)]
            exact sub_nonneg.mpr (by rw [div_le_one (by linarith)]; exact hq.le)) hA_fin.ne))
        (eLpNorm_le_eLpNorm_mul_rpow_measure_univ hq_ge1 hd_mem.aestronglyMeasurable)
      rwa [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, Measure.restrict_apply_univ,
        ENNReal.toReal_one, div_one, ENNReal.toReal_ofReal (by linarith), mul_comm] at hr
    nlinarith [Real.sqrt_nonneg 3]
  exact hvol_pos.not_ge (ge_of_tendsto' (by
    simpa only [mul_zero] using hDu_tend.const_mul (Real.sqrt 3 * (volume A).toReal ^ (1 - 1 / q)))
    hbound)
end BogovskiiSharpness

/-! ### 2. Bounded Truncated Stokes Resolvent Regularity -/
section BoundedStokesSharpness

/-- On $\Omega_2 = (\overline{B}_1)^c \cap B(0, 2)$, there exists a nonzero smooth compactly
supported solenoidal velocity $u$ and nonzero zero-mean pressure $p$ solving
`IsDirichletStokesResolventOn Ω₂ q s F u Du D2u p Dp` in $L^q(\Omega_2)$. -/
theorem exists_nonzero_dirichletStokes_zeroMean_pressure (q s : ℝ) :
    let Ω : Set Euclid3 := (closedBall (0 : Euclid3) 1)ᶜ
    let Ω₂ := truncatedDomain Ω 2
    ∃ (F u : Euclid3 → Vec3C) (Du : Euclid3 → Mat3C) (D2u : Euclid3 → Hess3C)
      (p : Euclid3 → ℂ) (Dp : Euclid3 → Vec3C),
      ¬ (u =ᵐ[volume.restrict Ω₂] 0) ∧ ¬ (p =ᵐ[volume.restrict Ω₂] 0) ∧
      IsZeroMeanOn Ω₂ p ∧ IsDirichletStokesResolventOn Ω₂ q s F u Du D2u p Dp ∧
      MemLp F (ENNReal.ofReal q) (volume.restrict Ω₂) ∧
      MemLp u (ENNReal.ofReal q) (volume.restrict Ω₂) ∧
      MemLp Du (ENNReal.ofReal q) (volume.restrict Ω₂) ∧
      MemLp D2u (ENNReal.ofReal q) (volume.restrict Ω₂) ∧
      MemLp p (ENNReal.ofReal q) (volume.restrict Ω₂) ∧
      MemLp Dp (ENNReal.ofReal q) (volume.restrict Ω₂) := by
  intro Ω Ω₂
  obtain ⟨hΩ₂_open, hΩ₂_ne, _⟩ := shell_trunc_props one_lt_two
  obtain ⟨χ, hχ, _, hd_ne⟩ := exists_smoothBump_partialDeriv_not_ae_zero hΩ₂_open hΩ₂_ne
  let u := curlBumpVec3 χ; let Du := classicalGradVec3C u; let D2u := classicalHessVec3C u
  let p : Euclid3 → ℂ := fun x ↦ (partialDerivReal 0 χ x : ℂ)
  let Dp := classicalGradScalar3C p
  let F : Euclid3 → Vec3C := fun x ↦
    (Complex.I * (s : ℂ)) • u x + (0 : ℂ) • rotationalDriftVal x (u x) (Du x) -
      laplacianOfHess (D2u x) - (0 : ℂ) • gradCol (Du x) 0 + Dp x
  have hu := isSmoothCompactVec3TestOn_curlBumpVec3 hχ
  have hp := isSmoothCompactComplexTestOn_ofReal (hχ.partialDerivReal 0)
  obtain ⟨hm_u, hm_Du, hm_D2u⟩ :=
    memLp_of_isSmoothCompactVec3TestOn_lp hu (ENNReal.ofReal q) (U := Ω₂)
  have hm_Dp := (memResolventPresSpace_of_isSmoothCompactComplexTestOn q hp).2.1
  have hm_F : MemLp F (ENNReal.ofReal q) (volume.restrict Ω₂) := by
    rw [show F = fun x ↦ (Complex.I * (s : ℂ)) • u x - laplacianOfHess (D2u x) + Dp x by
      ext x; simp [F]]
    exact ((hm_u.const_smul (Complex.I * (s : ℂ))).sub (hm_D2u.of_le_mul
      (continuous_laplacianOfHess.comp_aestronglyMeasurable hm_D2u.aestronglyMeasurable)
      (Eventually.of_forall fun _ ↦ norm_laplacianOfHess_le _))).add hm_Dp
  exact ⟨F, u, Du, D2u, p, Dp, curlBumpVec3_not_ae_zero (hd_ne 2),
    fun hae ↦ hd_ne 0 (hae.mono fun _ hx ↦ Complex.ofReal_eq_zero.mp hx),
    isZeroMeanOn_ofReal_partialDeriv 0 hχ,
    ⟨isDistributionalOseenResolventOn_of_smooth_solenoidal hΩ₂_open 0 0 s hu
        (divOfGrad_classicalGrad_curlBumpVec3 hχ.2.1) hp,
      hasZeroDirichletTraceOn_of_isSmoothCompactVec3TestOn q hu,
      hasWeakSpatialHessVec_of_isSmoothCompactVec3TestOn hu,
      (memResolventPresSpace_of_isSmoothCompactComplexTestOn q hp).1⟩,
    hm_F, hm_u, hm_Du, hm_D2u, memLp_ofReal_smooth (hχ.partialDerivReal 0) q, hm_Dp⟩

/-- Hypothesis-sharpness counterexample for bounded truncated Stokes resolvent regularity: dropping
`IsZeroMeanOn Ω₂ pi` breaks any pressure bound $\|\pi\|_{L^q(\Omega_2)} \le C_{\mathrm{ADN}}
\|F\|_{L^q(\Omega_2)}$, since $\pi \equiv 1$ with $u = 0, F = 0$ solves the homogeneous system. -/
theorem bounded_stokes_sharpness_drop_zero_mean_pressure {q : ℝ} (hq : 1 < q) (s C_ADN : ℝ) :
    let Ω : Set Euclid3 := (closedBall (0 : Euclid3) 1)ᶜ
    let Ω₂ := truncatedDomain Ω 2
    let pi : Euclid3 → ℂ := fun _ ↦ 1
    IsDirichletStokesResolventOn Ω₂ q s 0 0 0 0 pi 0 ∧
    MemLp (0 : Euclid3 → Vec3C) (ENNReal.ofReal q) (volume.restrict Ω₂) ∧
    MemLp pi (ENNReal.ofReal q) (volume.restrict Ω₂) ∧
    C_ADN * lpNorm (0 : Euclid3 → Vec3C) (ENNReal.ofReal q) (volume.restrict Ω₂) <
      lpNorm pi (ENNReal.ofReal q) (volume.restrict Ω₂) := by
  intro Ω Ω₂ pi
  have hpos := (shell_trunc_props one_lt_two).2.2; have hfin := volume_truncatedDomain_lt_top Ω 2
  have : IsFiniteMeasure (volume.restrict Ω₂) := ⟨by simpa [Ω₂] using hfin⟩
  have hsol : IsDistributionalOseenResolventOn Ω₂ 0 0 s 0 0 pi := by
    refine ⟨locallyIntegrableOn_const 0, locallyIntegrableOn_const 1, locallyIntegrableOn_const 0,
      fun _ _ ↦ by simp, fun Φ hΦ ↦ ?_⟩
    simp only [Pi.zero_apply, WithLp.ofLp_zero, zero_mul, Finset.sum_const_zero, zero_sub,
      one_mul, integral_zero, pi]
    rw [integral_neg, neg_eq_zero,
      integral_finsetSum _ fun k _ ↦ integrable_ofReal_smooth ((hΦ k).partialDerivReal k)]
    exact Finset.sum_eq_zero fun k _ ↦ setIntegral_ofReal_partialDeriv_eq_zero k (hΦ k)
  refine ⟨⟨hsol, hasZeroDirichletTraceOn_zero Ω₂ q, hasWeakSpatialHessVec_zero Ω₂,
      hasWeakGradScalarOn_const Ω₂ 1⟩, MemLp.zero, memLp_const (1 : ℂ), ?_⟩
  rw [lpNorm_zero, mul_zero]
  exact lpNorm_const_pos_of_pos_lt_top one_ne_zero hpos hfin (zero_lt_one.trans hq)
end BoundedStokesSharpness

/-! ### 3. Bounded Truncated Rellich–Kondrachov Compactness -/
section RellichSharpness

/-- On $\Omega_2 = (\overline{B}_1)^c \cap B(0, 2)$ ($q > 1$), the decaying sequence
$u_n = (n + 1)^{-1} u_0$ of non-a.e.-zero solenoidal bumps is uniformly bounded in
$W^{2,q}(\Omega_2)$ and converges to $0$ in $W^{1,q}(\Omega_2)$ and $W^{-1,q}(\Omega_2)$. -/
theorem exists_decaying_solenoidal_seq_truncatedDomain {q : ℝ} (hq : 1 < q) :
    let Ω : Set Euclid3 := (closedBall (0 : Euclid3) 1)ᶜ
    let Ω₂ := truncatedDomain Ω 2
    ∃ (u : ℕ → Euclid3 → Vec3C) (Du : ℕ → Euclid3 → Mat3C)
      (D2u : ℕ → Euclid3 → Hess3C),
      (∀ n, ¬ (u n =ᵐ[volume.restrict Ω₂] 0)) ∧
      (∀ n, HasZeroDirichletTraceOn Ω₂ q (u n) (Du n) ∧
        HasWeakSpatialHessVec Ω₂ (u n) (Du n) (D2u n)) ∧
      (∃ M : ℝ, 0 ≤ M ∧ ∀ n,
        lpNorm (u n) (ENNReal.ofReal q) (volume.restrict Ω₂) +
          lpNorm (Du n) (ENNReal.ofReal q) (volume.restrict Ω₂) +
          lpNorm (D2u n) (ENNReal.ofReal q) (volume.restrict Ω₂) ≤ M) ∧
      Tendsto (fun n ↦
        lpNorm (u n - 0) (ENNReal.ofReal q) (volume.restrict Ω₂) +
          lpNorm (Du n - 0) (ENNReal.ofReal q) (volume.restrict Ω₂)) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ negSobolevNormOn q Ω₂ (u n - 0)) atTop (𝓝 0) := by
  intro Ω Ω₂
  obtain ⟨hΩ₂_open, hΩ₂_ne, _⟩ := shell_trunc_props one_lt_two
  obtain ⟨χ, hχ, _, hd_ne⟩ := exists_smoothBump_partialDeriv_not_ae_zero hΩ₂_open hΩ₂_ne
  let u₀ := curlBumpVec3 χ; let Du₀ := classicalGradVec3C u₀
  let D2u₀ := classicalHessVec3C u₀
  have hu₀_test := isSmoothCompactVec3TestOn_curlBumpVec3 hχ
  have hu₀_nz : ¬ (u₀ =ᵐ[volume.restrict Ω₂] 0) := curlBumpVec3_not_ae_zero (hd_ne 2)
  have hm_u₀ :=
    (memLp_of_isSmoothCompactVec3TestOn_lp hu₀_test (ENNReal.ofReal q) (U := Ω₂)).1
  let r : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  let c : ℕ → ℂ := fun n ↦ (r n : ℂ)
  let u := fun n ↦ c n • u₀; let Du := fun n ↦ c n • Du₀
  let D2u := fun n ↦ c n • D2u₀
  have hr_pos (n : ℕ) : 0 < r n := inv_pos.mpr (by positivity)
  have hc_ne (n : ℕ) : c n ≠ 0 := Complex.ofReal_ne_zero.mpr (hr_pos n).ne'
  have hc_norm (n : ℕ) : ‖c n‖ = r n := by
    rw [Complex.norm_real, Real.norm_of_nonneg (hr_pos n).le]
  have hc_le_one (n : ℕ) : ‖c n‖ ≤ 1 := by
    rw [hc_norm]; exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hc_tend : Tendsto (fun n : ℕ ↦ ‖c n‖) atTop (𝓝 0) := by
    simp_rw [hc_norm]; exact tendsto_one_div_add_atTop_nhds_zero_nat.congr fun n ↦ by rw [one_div]
  have hu_tr (n : ℕ) : HasZeroDirichletTraceOn Ω₂ q (u n) (Du n) := by
    have hre (j : Fin 3) : (fun x ↦ (u n x j).re) = fun x ↦ r n * (u₀ x j).re := by
      ext; simp [u, c]
    have him (j : Fin 3) : (fun x ↦ (u n x j).im) = fun x ↦ r n * (u₀ x j).im := by
      ext; simp [u, c]
    have hsmul : IsSmoothCompactVec3TestOn Ω₂ (u n) := fun j ↦ by
      rw [isSmoothCompactComplexTestOn_iff, hre j, him j]
      exact ⟨⟨(hu₀_test j).1.1.mul_left, contDiff_const.mul (hu₀_test j).1.2.1,
          tsupport_mul_subset_right.trans (hu₀_test j).1.2.2⟩,
        ⟨(hu₀_test j).2.1.mul_left, contDiff_const.mul (hu₀_test j).2.2.1,
          tsupport_mul_subset_right.trans (hu₀_test j).2.2.2⟩⟩
    have hgrad_eq : classicalGradVec3C (u n) = Du n := by
      ext x ⟨j, k⟩
      have hpd (f : Euclid3 → ℝ) (hf : ContDiff ℝ ∞ f) :
          partialDerivReal k (fun y ↦ r n * f y) x = r n * partialDerivReal k f x := by
        rw [partialDerivReal_apply, partialDerivReal_apply,
          fderiv_const_mul (hf.differentiable (by simp) x)]; simp
      rw [classicalGradVec3C_apply, hre j, him j, hpd _ (hu₀_test j).1.2.1,
        hpd _ (hu₀_test j).2.2.1]
      change _ = c n * classicalGradVec3C u₀ x (j, k)
      rw [classicalGradVec3C_apply]; simp only [c, Complex.ofReal_mul]; ring
    rw [← hgrad_eq]; exact hasZeroDirichletTraceOn_of_isSmoothCompactVec3TestOn q hsmul
  have hlp {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (f : Euclid3 → E) (n : ℕ) :
      lpNorm (c n • f) (ENNReal.ofReal q) (volume.restrict Ω₂) =
        ‖c n‖ * lpNorm f (ENNReal.ofReal q) (volume.restrict Ω₂) := by
    rw [lpNorm_const_smul, coe_nnNorm]
  have htend {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (f : Euclid3 → E) :
      Tendsto (fun n ↦ lpNorm (c n • f) (ENNReal.ofReal q) (volume.restrict Ω₂))
        atTop (𝓝 0) := by
    simp_rw [hlp f]; simpa only [zero_mul] using hc_tend.mul_const _
  refine ⟨u, Du, D2u, fun n hae ↦ hu₀_nz (hae.mono fun x hx ↦ by
      simpa [u, smul_smul, inv_mul_cancel₀ (hc_ne n)] using
        congrArg (fun v : Vec3C ↦ (c n)⁻¹ • v) hx),
    fun n ↦ ⟨hu_tr n,
      (hasWeakSpatialHessVec_of_isSmoothCompactVec3TestOn hu₀_test).smul (c n)⟩,
    ⟨lpNorm u₀ (ENNReal.ofReal q) (volume.restrict Ω₂) +
        lpNorm Du₀ (ENNReal.ofReal q) (volume.restrict Ω₂) +
        lpNorm D2u₀ (ENNReal.ofReal q) (volume.restrict Ω₂),
      add_nonneg (add_nonneg lpNorm_nonneg lpNorm_nonneg) lpNorm_nonneg, fun n ↦ by
      rw [hlp u₀ n, hlp Du₀ n, hlp D2u₀ n]
      exact add_le_add (add_le_add (mul_le_of_le_one_left lpNorm_nonneg (hc_le_one n))
        (mul_le_of_le_one_left lpNorm_nonneg (hc_le_one n)))
        (mul_le_of_le_one_left lpNorm_nonneg (hc_le_one n))⟩,
    by simpa only [sub_zero, add_zero] using (htend u₀).add (htend Du₀), ?_⟩
  simp_rw [sub_zero]
  exact squeeze_zero (fun _ ↦ negSobolevNormOn_nonneg q Ω₂ _)
    (fun n ↦ negSobolevNormOn_le_lpNorm hq (hm_u₀.const_smul (c n))) (htend u₀)

/-- Hypothesis-sharpness counterexample for Rellich–Kondrachov compactness: dropping domain
boundedness (working on $\Omega = (\overline{B}_1)^c$) destroys $W^{2,q}(\Omega) \hookrightarrow
L^q(\Omega)$ sequential compactness via disjoint translates of a solenoidal bump. -/
theorem rellich_sharpness_drop_bounded_domain {q : ℝ} (hq : 1 < q) :
    let Ω : Set Euclid3 := (closedBall (0 : Euclid3) 1)ᶜ
    ∃ (u : ℕ → Euclid3 → Vec3C) (Du : ℕ → Euclid3 → Mat3C)
      (D2u : ℕ → Euclid3 → Hess3C),
      (∀ n, HasZeroDirichletTraceOn Ω q (u n) (Du n) ∧
        HasWeakSpatialHessVec Ω (u n) (Du n) (D2u n) ∧
        ∀ x : Euclid3, divOfGrad (Du n x) = 0) ∧
      (∃ M : ℝ, ∀ n,
        MemLp (u n) (ENNReal.ofReal q) (volume.restrict Ω) ∧
        MemLp (Du n) (ENNReal.ofReal q) (volume.restrict Ω) ∧
        MemLp (D2u n) (ENNReal.ofReal q) (volume.restrict Ω) ∧
        lpNorm (u n) (ENNReal.ofReal q) (volume.restrict Ω) +
          lpNorm (Du n) (ENNReal.ofReal q) (volume.restrict Ω) +
          lpNorm (D2u n) (ENNReal.ofReal q) (volume.restrict Ω) ≤ M) ∧
      ¬ ∃ (φ : ℕ → ℕ) (u_star : Euclid3 → Vec3C), StrictMono φ ∧
        MemLp u_star (ENNReal.ofReal q) (volume.restrict Ω) ∧
        Tendsto (fun k ↦
          lpNorm (u (φ k) - u_star) (ENNReal.ofReal q) (volume.restrict Ω)) atTop (𝓝 0) := by
  intro Ω
  have hΩm := (isClosed_closedBall (x := (0 : Euclid3)) (ε := 1)).isOpen_compl.measurableSet
  let e₀ : Euclid3 := EuclideanSpace.single 0 (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  let c₀ : Euclid3 := (3 : ℝ) • e₀
  obtain ⟨χ₀, hχ₀, _, hd₀_ne⟩ := exists_smoothBump_partialDeriv_not_ae_zero
    (isOpen_ball (x := c₀) (ε := 1)) ⟨c₀, mem_ball_self zero_lt_one⟩
  let shift : ℕ → Euclid3 := fun n ↦ (3 * (n : ℝ)) • e₀
  let B : ℕ → Set Euclid3 := fun n ↦ ball (c₀ + shift n) 1
  have hB_sub_Ω (n : ℕ) : B n ⊆ Ω := fun x hx ↦ by
    rw [mem_compl_iff, mem_closedBall, dist_zero_right, not_le]
    have hcenter : ‖c₀ + shift n‖ = 3 + 3 * (n : ℝ) := by
      rw [show c₀ + shift n = (3 + 3 * (n : ℝ)) • e₀ by simp [c₀, shift, add_smul],
        norm_smul, he₀, mul_one, Real.norm_of_nonneg (by positivity)]
    have hlt : ‖x - (c₀ + shift n)‖ < 1 := by simpa [B, dist_eq_norm] using hx
    have htri := norm_sub_norm_le (c₀ + shift n) x; rw [norm_sub_rev] at htri
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hB_disj {m n : ℕ} (hmn : m ≠ n) : Disjoint (B m) (B n) := by
    rw [Set.disjoint_left]; intro x hxm hxn
    have hdist : dist (c₀ + shift m) (c₀ + shift n) = 3 * |(m : ℝ) - (n : ℝ)| := by
      rw [dist_eq_norm, add_sub_add_left_eq_sub,
        show shift m - shift n = (3 * ((m : ℝ) - (n : ℝ))) • e₀ by
          simp only [shift, ← sub_smul]; congr 1; ring,
        norm_smul, he₀, mul_one, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num)]
    have habs : (1 : ℝ) ≤ |(m : ℝ) - (n : ℝ)| := by
      exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr (by exact_mod_cast hmn : (m : ℤ) ≠ n))
    have htri := dist_triangle (c₀ + shift m) x (c₀ + shift n)
    rw [dist_comm (c₀ + shift m) x] at htri; simp only [B, mem_ball] at hxm hxn; linarith
  let χ : ℕ → Euclid3 → ℝ := fun n x ↦ χ₀ (x - shift n)
  have hχ_Ω (n : ℕ) : IsSmoothCompactSupportedOn Ω (χ n) := by
    have hK := hχ₀.1.isCompact.image (continuous_id.add (continuous_const (y := shift n)))
    have hts : tsupport (χ n) ⊆ (fun y ↦ y + shift n) '' tsupport χ₀ :=
      closure_minimal (fun x hx ↦ ⟨x - shift n, subset_tsupport χ₀ hx, sub_add_cancel x _⟩)
        hK.isClosed
    refine ⟨HasCompactSupport.of_support_subset_isCompact hK ((subset_tsupport (χ n)).trans hts),
      hχ₀.2.1.comp (contDiff_id.sub contDiff_const),
      hts.trans fun x ⟨y, hy, hyx⟩ ↦ hB_sub_Ω n ?_⟩
    subst hyx; simpa [B, mem_ball, dist_eq_norm, add_sub_add_right_eq_sub] using hχ₀.2.2 hy
  let u₀ := curlBumpVec3 χ₀; let Du₀ := classicalGradVec3C u₀
  let D2u₀ := classicalHessVec3C u₀
  let u := fun n ↦ curlBumpVec3 (χ n); let Du := fun n ↦ classicalGradVec3C (u n)
  let D2u := fun n ↦ classicalHessVec3C (u n)
  have hu₀_t := isSmoothCompactVec3TestOn_curlBumpVec3 hχ₀
  obtain ⟨⟨_, _, hts_u₀⟩, ⟨_, _, hts_Du₀⟩, ⟨_, _, hts_D2u₀⟩⟩ :=
    continuous_hasCompactSupport_of_isSmoothCompactVec3TestOn hu₀_t
  have hsub_mem (n : ℕ) {x : Euclid3} (hx : x - shift n ∈ ball c₀ 1) : x ∈ B n := by
    simpa [B, mem_ball, dist_eq_norm, sub_add_eq_sub_sub, sub_right_comm] using hx
  have hu_eq (n : ℕ) (x : Euclid3) : u n x = u₀ (x - shift n) := by
    ext j; fin_cases j
    · simp [u, u₀]
    · exact congrArg Complex.ofReal (partialDerivReal_comp_sub (shift n) 2 hχ₀.2.1 x)
    · exact congrArg (fun r : ℝ ↦ -(r : ℂ))
        (partialDerivReal_comp_sub (shift n) 1 hχ₀.2.1 x)
  have hre (n : ℕ) (j : Fin 3) : (fun y ↦ (u n y j).re) = fun y ↦ (u₀ (y - shift n) j).re :=
    funext fun y ↦ congrArg (fun v : Vec3C ↦ (v j).re) (hu_eq n y)
  have him (n : ℕ) (j : Fin 3) : (fun y ↦ (u n y j).im) = fun y ↦ (u₀ (y - shift n) j).im :=
    funext fun y ↦ congrArg (fun v : Vec3C ↦ (v j).im) (hu_eq n y)
  have hDu_eq (n : ℕ) (x : Euclid3) : Du n x = Du₀ (x - shift n) := by
    ext ⟨j, k⟩; rw [classicalGradVec3C_apply, classicalGradVec3C_apply, hre n j, him n j,
      partialDerivReal_comp_sub (shift n) k (hu₀_t j).1.2.1 x,
      partialDerivReal_comp_sub (shift n) k (hu₀_t j).2.2.1 x]
  have hD2u_eq (n : ℕ) (x : Euclid3) : D2u n x = D2u₀ (x - shift n) := by
    ext ⟨j, k, l⟩; rw [classicalHessVec3C_apply, classicalHessVec3C_apply, hre n j, him n j,
      multiIndexPartialDeriv_comp_sub (shift n) _ (hu₀_t j).1.2.1 x,
      multiIndexPartialDeriv_comp_sub (shift n) _ (hu₀_t j).2.2.1 x]
  have hu₀_mem := memLp_of_isSmoothCompactVec3TestOn_lp hu₀_t (ENNReal.ofReal q) (U := Set.univ)
  rw [Measure.restrict_univ] at hu₀_mem
  have hnorm_sh {E : Type} [NormedAddCommGroup E] {g : Euclid3 → E} {fn : ℕ → Euclid3 → E}
      (hfn : ∀ n x, fn n x = g (x - shift n)) (hg_ae : AEStronglyMeasurable g volume)
      (hts : tsupport g ⊆ ball c₀ 1) (n : ℕ) :
      lpNorm (fn n) (ENNReal.ofReal q) (volume.restrict Ω) =
        lpNorm g (ENNReal.ofReal q) volume := by
    rw [show fn n = fun x ↦ g (x - shift n) from funext (hfn n)]
    exact lpNorm_comp_sub_exterior hΩm hg_ae fun x hx ↦
      image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hB_sub_Ω n (hsub_mem n (hts hm)))
  have hu₀_pos := lpNorm_pos_of_memLp_not_ae_zero (zero_lt_one.trans hq) hu₀_mem.1 fun hae ↦
    curlBumpVec3_not_ae_zero (hd₀_ne 2) (ae_restrict_of_ae hae)
  have hsep {m n : ℕ} (hmn : m ≠ n) : lpNorm u₀ (ENNReal.ofReal q) volume ≤
      lpNorm (u m - u n) (ENNReal.ofReal q) (volume.restrict Ω) := by
    have hm_m := (memLp_of_isSmoothCompactVec3TestOn_lp
      (isSmoothCompactVec3TestOn_curlBumpVec3 (hχ_Ω m)) (ENNReal.ofReal q) (U := Ω)).1
    have hm_n := (memLp_of_isSmoothCompactVec3TestOn_lp
      (isSmoothCompactVec3TestOn_curlBumpVec3 (hχ_Ω n)) (ENNReal.ofReal q) (U := Ω)).1
    rw [← hnorm_sh hu_eq hu₀_mem.1.aestronglyMeasurable hts_u₀ m]
    refine ENNReal.toReal_mono (hm_m.sub hm_n).eLpNorm_ne_top
      (eLpNorm_mono_ae hm_m.aestronglyMeasurable (ae_restrict_of_forall_mem hΩm fun x _ ↦ ?_))
    by_cases hx : x ∈ B m
    · rw [Pi.sub_apply, show u n x = 0 by
        rw [hu_eq n x]; exact image_eq_zero_of_notMem_tsupport fun hm ↦
          Set.disjoint_left.mp (hB_disj hmn) hx (hsub_mem n (hts_u₀ hm))]; simp
    · rw [show u m x = 0 by
        rw [hu_eq m x]; exact image_eq_zero_of_notMem_tsupport fun hm ↦
          hx (hsub_mem m (hts_u₀ hm))]; simp
  refine ⟨u, Du, D2u, fun n ↦ ⟨hasZeroDirichletTraceOn_of_isSmoothCompactVec3TestOn q
      (isSmoothCompactVec3TestOn_curlBumpVec3 (hχ_Ω n)),
      hasWeakSpatialHessVec_of_isSmoothCompactVec3TestOn
        (isSmoothCompactVec3TestOn_curlBumpVec3 (hχ_Ω n)),
      divOfGrad_classicalGrad_curlBumpVec3 (hχ_Ω n).2.1⟩,
    ⟨_, fun n ↦ by
      obtain ⟨h1, h2, h3⟩ := memLp_of_isSmoothCompactVec3TestOn_lp
        (isSmoothCompactVec3TestOn_curlBumpVec3 (hχ_Ω n)) (ENNReal.ofReal q) (U := Ω)
      exact ⟨h1, h2, h3, by
        rw [hnorm_sh hu_eq hu₀_mem.1.aestronglyMeasurable hts_u₀ n,
          hnorm_sh hDu_eq hu₀_mem.2.1.aestronglyMeasurable hts_Du₀ n,
          hnorm_sh hD2u_eq hu₀_mem.2.2.aestronglyMeasurable hts_D2u₀ n]⟩⟩, ?_⟩
  rintro ⟨φ, u_star, hφ, hmem_star, htend⟩
  have hq_ge1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hq.le
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend
    (lpNorm u₀ (ENNReal.ofReal q) volume / 2) (half_pos hu₀_pos)
  have h1 := hN N le_rfl; have h2 := hN (N + 1) (Nat.le_succ N)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg lpNorm_nonneg] at h1 h2
  have hmem_N : MemLp (u (φ N) - u_star) (ENNReal.ofReal q) (volume.restrict Ω) :=
    (memLp_of_isSmoothCompactVec3TestOn_lp
      (isSmoothCompactVec3TestOn_curlBumpVec3 (hχ_Ω (φ N)))
      (ENNReal.ofReal q) (U := Ω)).1.sub hmem_star
  have htri : lpNorm (u (φ N) - u (φ (N + 1))) (ENNReal.ofReal q) (volume.restrict Ω) ≤
      lpNorm (u (φ N) - u_star) (ENNReal.ofReal q) (volume.restrict Ω) +
        lpNorm (u (φ (N + 1)) - u_star) (ENNReal.ofReal q) (volume.restrict Ω) := by
    rw [show u (φ N) - u (φ (N + 1)) = (u (φ N) - u_star) + -(u (φ (N + 1)) - u_star) by
      ext; simp]
    simpa only [lpNorm_neg] using lpNorm_add_le (g := -(u (φ (N + 1)) - u_star)) hmem_N hq_ge1
  linarith [hsep (hφ (Nat.lt_succ_self N)).ne]
end RellichSharpness

/-! ### 4. Exterior Sobolev and Helmholtz–Stokes Uniqueness -/
section ExteriorSobolevAndUniquenessSharpness

/-- On any $C^{1,1}$ exterior domain $\Omega \subseteq \mathbb{R}^3$, every constant vector field
$v \equiv c$ in $L^r(\Omega)$ ($r \ge 1$) vanishes identically ($c = 0$ and $v = 0$ a.e. on
$\Omega$). -/
theorem eq_zero_of_const_memLp_exterior {Ω : Set Euclid3}
    (hΩ : IsExteriorCkHolderDomain 1 1 Ω) {r : ℝ} (hr : 1 ≤ r) (c : Vec3C)
    (hmem : MemLp (fun _ : Euclid3 ↦ c) (ENNReal.ofReal r) (volume.restrict Ω)) :
    c = 0 ∧ (fun _ : Euclid3 ↦ c) =ᵐ[volume.restrict Ω] 0 :=
  let hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr
  ⟨eq_zero_of_ae_eq_const_of_memLp_exterior (by omega) hΩ.isExteriorOpenSet
      (ENNReal.ofReal_pos.mpr hr_pos).ne' ENNReal.ofReal_ne_top hmem EventuallyEq.rfl,
    ae_eq_zero_of_ae_eq_const_of_memLp_exterior (by omega) hΩ.isExteriorOpenSet
      (ENNReal.ofReal_pos.mpr hr_pos).ne' ENNReal.ofReal_ne_top hmem EventuallyEq.rfl⟩

/-- Hypothesis-sharpness counterexample for the exterior Sobolev embedding: on
$\Omega = (\overline{B}_1)^c$ ($1 < q < 3$), $p \equiv 1$ has $Dp = 0 \in L^q(\Omega)$ yet fails
$p \in L^{3q/(3-q)}(\Omega)$, showing that subtracting a constant $c$ is strictly necessary. -/
theorem exterior_sobolev_sharpness_constant_shift_needed {q : ℝ} (hq1 : 1 < q) (hq3 : q < 3) :
    let Ω : Set Euclid3 := (closedBall (0 : Euclid3) 1)ᶜ
    let p : Euclid3 → ℂ := fun _ ↦ 1
    HasWeakGradScalarOn Ω p 0 ∧
    MemLp (0 : Euclid3 → Vec3C) (ENNReal.ofReal q) (volume.restrict Ω) ∧
    ¬ MemLp p (ENNReal.ofReal (3 * q / (3 - q))) (volume.restrict Ω) :=
  ⟨hasWeakGradScalarOn_const _ 1, MemLp.zero, fun hmem ↦
    not_memResolventPresSpace_const_one hq1 hq3
      ⟨hasWeakGradScalarOn_const _ 1, MemLp.zero, hmem⟩⟩

/-- Hypothesis-sharpness counterexample for exterior Helmholtz–Stokes uniqueness: dropping
spatial decay and zero Dirichlet trace at $s = 0, \omega = 0$ breaks uniqueness on
$(\overline{B}_1)^c$, since constant $v \equiv e_0$ with $p \equiv 0$ solves the homogeneous
system with $Dv = 0$. -/
theorem exterior_stokes_uniqueness_sharpness_drop_decay_and_trace (q : ℝ) :
    let Ω : Set Euclid3 := (closedBall (0 : Euclid3) 1)ᶜ
    let v : Euclid3 → Vec3C := fun _ ↦ EuclideanSpace.single 0 1
    IsExteriorCkHolderDomain 1 1 Ω ∧ IsDistributionalOseenResolventOn Ω 0 0 0 0 v 0 ∧
    HasWeakSpatialHessVec Ω v 0 0 ∧ HasWeakGradScalarOn Ω 0 0 ∧
    MemLp (0 : Euclid3 → Mat3C) (ENNReal.ofReal q) (volume.restrict Ω) ∧
    MemLp (0 : Euclid3 → Hess3C) (ENNReal.ofReal q) (volume.restrict Ω) ∧
    MemLp (0 : Euclid3 → Vec3C) (ENNReal.ofReal q) (volume.restrict Ω) ∧
    ¬ (v =ᵐ[volume.restrict Ω] 0) := by
  intro Ω v
  have hΩ_ext : IsExteriorCkHolderDomain 1 1 Ω :=
    isExteriorCkHolderDomain_compl_closedBall3 zero_lt_one (by omega) zero_le_one le_rfl
  have hΩ_ne : Ω.Nonempty := ⟨(2 : ℝ) • EuclideanSpace.single 0 (1 : ℝ), by
    simp [Ω, mem_closedBall, dist_zero_right, norm_smul]⟩
  have hsol : IsDistributionalOseenResolventOn Ω 0 0 0 0 v 0 := by
    refine ⟨locallyIntegrableOn_const _, locallyIntegrableOn_const 0, locallyIntegrableOn_const 0,
      fun φ hφ ↦ ?_, fun Φ hΦ ↦ ?_⟩
    · rw [show (fun x : Euclid3 ↦ ∑ k : Fin 3, v x k * (partialDerivReal k φ x : ℂ)) =
          fun x ↦ (partialDerivReal 0 φ x : ℂ) by ext x; rw [Fin.sum_univ_three]; simp [v],
        setIntegral_ofReal_partialDeriv_eq_zero 0 hφ]
    · simp only [Pi.zero_apply, WithLp.ofLp_zero, Complex.ofReal_zero, mul_zero, zero_mul,
        sub_zero, zero_sub, add_zero, Finset.sum_const_zero, integral_zero]
      rw [show (fun x : Euclid3 ↦ ∑ j : Fin 3, v x j *
          -(∑ k : Fin 3, (multiIndexPartialDeriv (unitMultiIndex k + unitMultiIndex k)
            (fun y ↦ Φ y j) x : ℂ))) =
          fun x ↦ -∑ k : Fin 3, (multiIndexPartialDeriv (unitMultiIndex k + unitMultiIndex k)
            (fun y ↦ Φ y 0) x : ℂ) by ext x; rw [Fin.sum_univ_three]; simp [v],
        integral_neg, neg_eq_zero, integral_finsetSum _ fun k _ ↦
          integrable_ofReal_smooth ((hΦ 0).multiIndexPartialDeriv _)]
      exact Finset.sum_eq_zero fun k _ ↦
        setIntegral_ofReal_multiIndexPartialDeriv_eq_zero (unitMultiIndex_add_ne_zero k k) (hΦ 0)
  exact ⟨hΩ_ext, hsol, hasWeakSpatialHessVec_const Ω _, hasWeakGradScalarOn_const Ω 0,
    MemLp.zero, MemLp.zero, MemLp.zero,
    not_ae_zero_const_of_open_nonempty hΩ_ext.isOpen hΩ_ne single_zero_one_ne_zero⟩
end ExteriorSobolevAndUniquenessSharpness

/-! ### 5. Heywood Invading-Domain Stokes Coercivity -/
section HeywoodSharpness

/-- On $\Omega_R = (\overline{B}_1)^c \cap B(0, R)$ ($R \ge 3$), there exists a non-a.e.-zero
smooth solenoidal field $v$ with zero trace, $v \in L^6(\Omega_R)$, $Dv, D^2 v \in L^2(\Omega_R)$,
strictly positive $L^6$ norm, and exact vanishing of the skew-symmetric resolvent and rotation
pairings. -/
theorem exists_solenoidal_energy_identity_truncatedDomain {R : ℝ} (hR : 3 ≤ R) (s : ℝ) :
    let Ω : Set Euclid3 := (closedBall (0 : Euclid3) 1)ᶜ
    let ΩR := truncatedDomain Ω R
    let μR := volume.restrict ΩR
    ∃ (v : Euclid3 → Vec3C) (Dv : Euclid3 → Mat3C) (D2v : Euclid3 → Hess3C),
      ¬ (v =ᵐ[μR] 0) ∧ HasZeroDirichletTraceOn ΩR 2 v Dv ∧
      HasWeakSpatialHessVec ΩR v Dv D2v ∧ (∀ x : Euclid3, divOfGrad (Dv x) = 0) ∧
      MemLp v (ENNReal.ofReal 6) μR ∧ MemLp Dv (ENNReal.ofReal 2) μR ∧
      MemLp D2v (ENNReal.ofReal 2) μR ∧ 0 < lpNorm v (ENNReal.ofReal 6) μR ∧
      ∫ x in ΩR, (∑ j : Fin 3, ((Complex.I * (s : ℂ)) * v x j) *
        starRingEnd ℂ (v x j)).re = 0 ∧
      ∫ x in ΩR, (∑ j : Fin 3, crossE1Vec3C (v x) j * starRingEnd ℂ (v x j)).re = 0 := by
  intro Ω ΩR μR
  obtain ⟨hopen, hne, _⟩ := shell_trunc_props (by linarith : 1 < R)
  obtain ⟨χ, hχ, _, hd_ne⟩ := exists_smoothBump_partialDeriv_not_ae_zero hopen hne
  let v := curlBumpVec3 χ; have hv := isSmoothCompactVec3TestOn_curlBumpVec3 hχ
  have hnz : ¬ (v =ᵐ[μR] 0) := curlBumpVec3_not_ae_zero (hd_ne 2)
  have hm6 := (memLp_of_isSmoothCompactVec3TestOn_lp hv (ENNReal.ofReal 6) (U := ΩR)).1
  obtain ⟨_, hm2_Dv, hm2_D2v⟩ :=
    memLp_of_isSmoothCompactVec3TestOn_lp hv (ENNReal.ofReal 2) (U := ΩR)
  exact ⟨v, classicalGradVec3C v, classicalHessVec3C v, hnz,
    hasZeroDirichletTraceOn_of_isSmoothCompactVec3TestOn 2 hv,
    hasWeakSpatialHessVec_of_isSmoothCompactVec3TestOn hv,
    divOfGrad_classicalGrad_curlBumpVec3 hχ.2.1, hm6, hm2_Dv, hm2_D2v,
    lpNorm_pos_of_memLp_not_ae_zero (by norm_num) hm6 hnz,
    by simp_rw [re_dot_imag_resolvent_self]; simp,
    by simp_rw [re_dot_crossE1Vec3C_self]; simp⟩

/-- Hypothesis-sharpness counterexample for Heywood invading-domain Sobolev coercivity: dropping
zero Dirichlet trace breaks $\|w\|_{L^6(\Omega_R)} \le C_{\mathrm{Sob}} \|Dw\|_{L^2(\Omega_R)}$ on
$\Omega_R$ ($R \ge 3$), since constant $w \equiv e_0$ has $Dw = 0$ and positive $L^6$ norm. -/
theorem heywood_sharpness_drop_zero_trace_sobolev {R : ℝ} (hR : 3 ≤ R) (C_Sob : ℝ) :
    let Ω : Set Euclid3 := (closedBall (0 : Euclid3) 1)ᶜ
    let ΩR := truncatedDomain Ω R
    let μR := volume.restrict ΩR
    let w : Euclid3 → Vec3C := fun _ ↦ EuclideanSpace.single 0 1
    HasWeakSpatialGradVec ΩR w 0 ∧ MemLp w (ENNReal.ofReal 6) μR ∧
    MemLp (0 : Euclid3 → Mat3C) (ENNReal.ofReal 2) μR ∧
    C_Sob * lpNorm (0 : Euclid3 → Mat3C) (ENNReal.ofReal 2) μR <
      lpNorm w (ENNReal.ofReal 6) μR := by
  intro Ω ΩR μR w
  have hpos := (shell_trunc_props (by linarith : 1 < R)).2.2
  have hfin := volume_truncatedDomain_lt_top Ω R
  have : IsFiniteMeasure μR := ⟨by simpa [μR, ΩR] using hfin⟩
  refine ⟨(hasWeakSpatialHessVec_const ΩR _).1, memLp_const _, MemLp.zero, ?_⟩
  rw [lpNorm_zero, mul_zero]
  exact lpNorm_const_pos_of_pos_lt_top single_zero_one_ne_zero hpos hfin (by norm_num)
end HeywoodSharpness

/-! ### 6. Lizorkin Fourier Multiplier Theorem -/
section LizorkinSharpness

/-- For every dimension $d$, exponent $q$, and constant $c \in \mathbb{C}$, the constant symbol
$m \equiv c$ satisfies the order-$0$ Lizorkin symbol bound and is an
$(L^q(\mathbb{R}^d), L^q(\mathbb{R}^d))$ Fourier multiplier with bound $\|c\|$. -/
theorem lizorkin_and_euclideanLpMultiplier_const (d : ℕ) (q : ℝ) (c : ℂ) :
    SatisfiesLizorkinSymbolBound d (1 / q - 1 / q) ‖c‖ (fun _ ↦ c) ∧
      IsEuclideanLpMultiplier d q q ‖c‖ (fun _ ↦ c) := by
  rw [sub_self]
  exact ⟨satisfiesLizorkinSymbolBound_const d c, isEuclideanLpMultiplier_const d q c⟩

/-- Hypothesis-sharpness counterexample for the Lizorkin Fourier multiplier theorem: dropping
$\beta = 1/q - 1/s$ fails, as for $d \ge 1$ and $1 < q \ne s > 1$, $m \equiv 1$ satisfies
`SatisfiesLizorkinSymbolBound d 0 1` yet fails `IsEuclideanLpMultiplier d q s C` for all $C$. -/
theorem lizorkin_sharpness_drop_exponent_relation {d : ℕ} (hd : 1 ≤ d) {q s : ℝ}
    (hq : 1 < q) (hs : 1 < s) (hqs : q ≠ s) :
    SatisfiesLizorkinSymbolBound d 0 1 (fun _ ↦ 1) ∧
      ∀ C : ℝ, ¬ IsEuclideanLpMultiplier d q s C (fun _ ↦ 1) :=
  ⟨by simpa using satisfiesLizorkinSymbolBound_const d 1, fun C ↦
    not_isEuclideanLpMultiplier_const_one_of_ne hd (zero_lt_one.trans hq)
      (zero_lt_one.trans hs) hqs C⟩
end LizorkinSharpness

/-! ### 7. De Leeuw Torus-Space Transference -/
section DeLeeuwSharpness

/-- For $\mathcal{T} > 0$, $q \ge 1$, and $c \ne 0$, the scaled steady-mode projection
$c \cdot m_{\mathrm{st}}$ is a non-a.e.-zero $L^q(\mathbb{T}_{\mathcal{T}} \times \mathbb{R}^3)$
multiplier with bound $\|c\|$ vanishing on all modes $k \ne 0$. -/
theorem steadyMode_smul_torusSpaceLpMultiplier (T : ℝ) [Fact (0 < T)]
    {q : ℝ} (hq : 1 ≤ q) {c : ℂ} (hc : c ≠ 0) :
    ¬ ((c • steadyModeTorusSymbol) 0 =ᵐ[volume] 0) ∧
    (∀ k : ℤ, k ≠ 0 → (c • steadyModeTorusSymbol) k = 0) ∧
    IsTorusSpaceLpMultiplier T q ‖c‖ (c • steadyModeTorusSymbol) := by
  refine ⟨fun hae ↦ ?_, fun k hk ↦ by ext ξ; simp [steadyModeTorusSymbol_of_ne_zero hk],
    isTorusSpaceLpMultiplier_smul_steadyModeTorusSymbol T hq c⟩
  rw [show (c • steadyModeTorusSymbol) 0 = fun _ ↦ c by ext; simp [steadyModeTorusSymbol_zero]]
    at hae
  exact hc (congrFun (Measure.eq_of_ae_eq hae continuous_const continuous_const) 0)

/-- Hypothesis-sharpness counterexample for De Leeuw torus-space transference:
`steadyModeTorusSymbol` fails every bound $C_m < 1$ ($q > 0$), and for every $B \in \mathbb{R}$
some nonzero multiple $c \cdot m_{\mathrm{st}}$ fails `IsTorusSpaceLpMultiplier T q B`. -/
theorem deLeeuw_sharpness_multiplier_norm_lower_bound (T : ℝ) [Fact (0 < T)]
    {q : ℝ} (hq : 0 < q) (B : ℝ) :
    (∀ C_m : ℝ, C_m < 1 → ¬ IsTorusSpaceLpMultiplier T q C_m steadyModeTorusSymbol) ∧
    ∃ c : ℂ, c ≠ 0 ∧ ¬ IsTorusSpaceLpMultiplier T q B (c • steadyModeTorusSymbol) := by
  refine ⟨fun _ hC ↦ not_isTorusSpaceLpMultiplier_steadyModeTorusSymbol_lt_one T hq hC, ?_⟩
  let r : ℝ := max B 0 + 1; have hr_pos : 0 < r := by positivity
  refine ⟨(r : ℂ), Complex.ofReal_ne_zero.mpr hr_pos.ne', fun hm ↦ ?_⟩
  have hscaled := isTorusSpaceLpMultiplier_smul ((r : ℂ)⁻¹) hm
  rw [smul_smul, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hr_pos.ne'), one_smul] at hscaled
  exact not_isTorusSpaceLpMultiplier_steadyModeTorusSymbol_lt_one T hq (by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hr_pos.le, inv_mul_eq_div,
      div_lt_one hr_pos]; exact lt_of_le_of_lt (le_max_left B 0) (lt_add_one _)) hscaled
end DeLeeuwSharpness

/-! ### 8. Bruhat Torus-Space Oseen Multiplier Representation -/
section BruhatTorusOseenSharpness

/-- For every $\mathcal{T} > 0$ and $\lambda, s, q \in \mathbb{R}$, there exists a non-a.e.-zero
stationary smooth compactly supported solution $(u, p)$ of the modified time-periodic Oseen system
with weak derivatives, global $L^q$, and mixed $L^q; L^r$ regularity. -/
theorem exists_nonzero_stationary_modifiedTimePeriodicOseen (T lam s q : ℝ) [Fact (0 < T)] :
    ∃ (f u : AddCircle T × Euclid3 → Vec3C) (Du : AddCircle T × Euclid3 → Mat3C)
      (D2u : AddCircle T × Euclid3 → Hess3C) (p : AddCircle T × Euclid3 → ℂ)
      (Dp : AddCircle T × Euclid3 → Vec3C),
      ¬ (u =ᵐ[torusSpaceMeasure T] 0) ∧ ¬ (p =ᵐ[torusSpaceMeasure T] 0) ∧
      IsDistributionalModifiedTimePeriodicOseen T lam s f u p ∧
      HasSpaceTimeSpatialHessVec T u Du D2u ∧ HasSpaceTimeSpatialGradScalar T p Dp ∧
      HasWeakShiftedTimeDerivVec T s u (fun x ↦ (Complex.I * (s : ℂ)) • u x) ∧
      MemLp f (ENNReal.ofReal q) (torusSpaceMeasure T) ∧
      MemLp D2u (ENNReal.ofReal q) (torusSpaceMeasure T) ∧
      MemLp Dp (ENNReal.ofReal q) (torusSpaceMeasure T) ∧
      MemMixedTorusSpaceLp T q (4 * q / (4 - q)) Du ∧
      MemMixedTorusSpaceLp T q (2 * q / (2 - q)) u ∧
      MemMixedTorusSpaceLp T q (3 * q / (3 - q)) p := by
  obtain ⟨χ, hχ, hχ_ne, hd_ne⟩ := exists_smoothBump_partialDeriv_not_ae_zero
    (Ω := (Set.univ : Set Euclid3)) isOpen_univ ⟨0, mem_univ 0⟩
  let v₀ := curlBumpVec3 χ; let Dv₀ := classicalGradVec3C v₀
  let D2v₀ := classicalHessVec3C v₀
  let p₀ : Euclid3 → ℂ := fun x ↦ (χ x : ℂ); let Dp₀ := classicalGradScalar3C p₀
  let f₀ : Euclid3 → Vec3C := fun x ↦ (Complex.I * (s : ℂ)) • v₀ x -
    laplacianOfHess (D2v₀ x) - (lam : ℂ) • gradCol (Dv₀ x) 0 + Dp₀ x
  have hv₀ := isSmoothCompactVec3TestOn_curlBumpVec3 hχ
  have hp₀ := isSmoothCompactComplexTestOn_ofReal hχ
  obtain ⟨⟨hv₀_c, hv₀_cs, _⟩, ⟨hDv₀_c, hDv₀_cs, _⟩,
      ⟨hD2v₀_c, hD2v₀_cs, _⟩⟩ :=
    continuous_hasCompactSupport_of_isSmoothCompactVec3TestOn hv₀
  have hp₀_c : Continuous p₀ := Complex.continuous_ofReal.comp hχ.2.1.continuous
  have hp₀_cs : HasCompactSupport p₀ := hχ.1.comp_left Complex.ofReal_zero
  obtain ⟨hDp₀_c, hDp₀_cs, _⟩ :
      Continuous Dp₀ ∧ HasCompactSupport Dp₀ ∧ tsupport Dp₀ ⊆ Set.univ :=
    continuous_hasCompactSupport_of_coord (fun x j ↦ by
        rw [classicalGradScalar3C_apply,
          partialDerivComplex_eq_re_add_I_im (contDiff_of_isSmoothCompactComplexTestOn hp₀)]
        have hre : (fun y ↦ (p₀ y).re) = χ := by ext; simp [p₀]
        have him : (fun y ↦ (p₀ y).im) = fun _ ↦ 0 := by ext; simp [p₀]
        rw [hre, him, partialDerivReal_const]; simp)
      (fun j ↦ hχ.partialDerivReal j) (fun _ ↦ isSmoothCompactSupportedOn_zero Set.univ)
  have hf₀_c : Continuous f₀ :=
    (((hv₀_c.const_smul (Complex.I * (s : ℂ))).sub
      (continuous_laplacianOfHess.comp hD2v₀_c)).sub
      (((continuous_gradCol 0).comp hDv₀_c).const_smul (lam : ℂ))).add hDp₀_c
  have hf₀_cs : HasCompactSupport f₀ := by
    refine HasCompactSupport.of_support_subset_isCompact
      (((hv₀_cs.isCompact.union hDv₀_cs.isCompact).union hD2v₀_cs.isCompact).union
        hDp₀_cs.isCompact) fun x hx ↦ ?_
    by_contra hnot; apply hx; simp only [mem_union, not_or] at hnot
    simp only [f₀, v₀, Dv₀, D2v₀, image_eq_zero_of_notMem_tsupport hnot.1.1.1,
      image_eq_zero_of_notMem_tsupport hnot.1.1.2, image_eq_zero_of_notMem_tsupport hnot.1.2,
      image_eq_zero_of_notMem_tsupport hnot.2, smul_zero, laplacianOfHess_zero, gradCol_zero,
      sub_zero, add_zero]
  have hhess := hasSpaceTimeSpatialHessVec_of_stationary T
    (hv₀_c.integrable_of_hasCompactSupport hv₀_cs)
    (hDv₀_c.integrable_of_hasCompactSupport hDv₀_cs)
    (hD2v₀_c.integrable_of_hasCompactSupport hD2v₀_cs)
    (hasWeakSpatialHessVec_of_isSmoothCompactVec3TestOn hv₀)
  have hgrad := hasSpaceTimeSpatialGradScalar_of_stationary T
    (hp₀_c.integrable_of_hasCompactSupport hp₀_cs)
    (hDp₀_c.integrable_of_hasCompactSupport hDp₀_cs)
    (memResolventPresSpace_of_isSmoothCompactComplexTestOn 2 hp₀).1
  have htime := hasWeakShiftedTimeDerivVec_of_stationary T s
    (hv₀_c.integrable_of_hasCompactSupport hv₀_cs)
  exact ⟨fun p ↦ f₀ p.2, fun p ↦ v₀ p.2, fun p ↦ Dv₀ p.2, fun p ↦ D2v₀ p.2,
    fun p ↦ p₀ p.2, fun p ↦ Dp₀ p.2,
    stationary_not_ae_zero_of_univ T (curlBumpVec3_not_ae_zero (hd_ne 2)),
    stationary_not_ae_zero_of_univ T (fun hae ↦ hχ_ne (hae.mono fun _ hx ↦
      Complex.ofReal_eq_zero.mp hx)),
    isDistributionalModifiedTimePeriodicOseen_of_stationary T lam s hv₀_c hDv₀_c hD2v₀_c
      hp₀_c hDp₀_c (divOfGrad_classicalGrad_curlBumpVec3 hχ.2.1) hhess hgrad htime,
    hhess, hgrad, htime, memLp_continuous_hasCompactSupport_torusSpace T hf₀_c hf₀_cs q,
    memLp_continuous_hasCompactSupport_torusSpace T hD2v₀_c hD2v₀_cs q,
    memLp_continuous_hasCompactSupport_torusSpace T hDp₀_c hDp₀_cs q,
    memMixedTorusSpaceLp_of_stationary T q (hDv₀_c.memLp_of_hasCompactSupport hDv₀_cs),
    memMixedTorusSpaceLp_of_stationary T q (hv₀_c.memLp_of_hasCompactSupport hv₀_cs),
    memMixedTorusSpaceLp_of_stationary T q (hp₀_c.memLp_of_hasCompactSupport hp₀_cs)⟩

/-- Hypothesis-sharpness counterexample for Bruhat torus-space Oseen multiplier representation:
dropping $s \notin (2\pi / \mathcal{T})\mathbb{Z}$ produces an exact zero of the space-time Oseen
dispersion symbol at $(k, 0)$ for some $k \in \mathbb{Z}$, and the punctured lattice gap admits no
uniform positive lower bound $\lambda^2 / \theta$ across $s \in \mathbb{R}$. -/
theorem bruhat_torus_sharpness_resonance_singularity {T lam : ℝ} (hT : 0 < T) (hlam : 0 < lam) :
    let om := 2 * Real.pi / T
    (∀ s ∈ latticeMultipleSet om,
      ∃ k : ℤ, spaceTimeOseenDispersion s om lam (k : ℝ) 0 = 0) ∧
    ¬ ∃ θ : ℝ, 0 < θ ∧ ∀ s : ℝ, lam ^ 2 ≤ θ * puncturedLatticeDist om s := by
  intro om; have hom : 0 < om := div_pos (by positivity) hT
  refine ⟨fun s hs ↦ ?_, not_exists_uniform_theta_puncturedLatticeDist hlam hom⟩
  obtain ⟨m, rfl⟩ := mem_latticeMultipleSet_iff.mp hs
  refine ⟨-m, (spaceTimeOseenDispersion_eq_zero_iff _ om lam _ 0).mpr ⟨rfl, ?_⟩⟩
  push_cast; ring
end BruhatTorusOseenSharpness

/-! ### 9. Kyed Classical Time-Periodic Oseen Theory -/
section KyedSharpness

/-- For every $\mathcal{T} > 0$ and $\lambda, q \in \mathbb{R}$, there exists a non-a.e.-zero
stationary smooth solenoidal solution $(u, p)$ of the time-periodic Oseen system ($s = 0$) with
`HasWeakShiftedTimeDerivVec T 0 u 0` and mixed $L^q; L^r$ regularity. -/
theorem exists_nonzero_stationary_timePeriodicOseen (T lam q : ℝ) [Fact (0 < T)] :
    ∃ (f u : AddCircle T × Euclid3 → Vec3C) (Du : AddCircle T × Euclid3 → Mat3C)
      (D2u : AddCircle T × Euclid3 → Hess3C) (p : AddCircle T × Euclid3 → ℂ)
      (Dp : AddCircle T × Euclid3 → Vec3C),
      ¬ (u =ᵐ[torusSpaceMeasure T] 0) ∧ ¬ (p =ᵐ[torusSpaceMeasure T] 0) ∧
      IsDistributionalModifiedTimePeriodicOseen T lam 0 f u p ∧
      HasSpaceTimeSpatialHessVec T u Du D2u ∧ HasSpaceTimeSpatialGradScalar T p Dp ∧
      HasWeakShiftedTimeDerivVec T 0 u 0 ∧
      MemLp f (ENNReal.ofReal q) (torusSpaceMeasure T) ∧
      MemMixedTorusSpaceLp T q (4 * q / (4 - q)) Du ∧
      MemMixedTorusSpaceLp T q (2 * q / (2 - q)) u ∧
      MemMixedTorusSpaceLp T q (3 * q / (3 - q)) p := by
  obtain ⟨f, u, Du, D2u, p, Dp, hu, hp, hsol, hhess, hgrad, htime, hf, _, _, hDu, hu_m, hp_m⟩ :=
    exists_nonzero_stationary_modifiedTimePeriodicOseen T lam 0 q
  exact ⟨f, u, Du, D2u, p, Dp, hu, hp, hsol, hhess, hgrad,
    by convert htime using 1; ext x; simp, hf, hDu, hu_m, hp_m⟩

/-- Hypothesis-sharpness counterexample for Kyed classical time-periodic Oseen theory: dropping
$\lambda > 0$ ($\lambda = 0$) breaks the uniform anisotropic Oseen symbol bound
$\bigl(\prod_{i=0}^2 |\xi_i|^{1/2}\bigr) / \|D_\lambda(\xi)\| \le C$ as $(t, t, t) \to 0^+$. -/
theorem kyed_sharpness_drop_pos_lam_anisotropic_blowup (M : ℝ) :
    ∃ ξ : Euclid3, ξ ≠ 0 ∧
      M < (∏ i : Fin 3, |ξ i| ^ (1 / 2 : ℝ)) / ‖oseenDispersionDim 0 ξ‖ := by
  let a : ℝ := max M 0 + 1; have ha_pos : 0 < a := by positivity
  let s : ℝ := (3 * a)⁻¹; have hs_pos : 0 < s := inv_pos.mpr (by positivity)
  let t : ℝ := s ^ 2; have ht_pos : 0 < t := sq_pos_of_pos hs_pos
  let ξ : Euclid3 := WithLp.toLp 2 (fun _ : Fin 3 ↦ t)
  have hnorm_sq : ‖ξ‖ ^ 2 = 3 * t ^ 2 := by rw [EuclideanSpace.norm_sq_eq]; simp [ξ]
  have hdisp_norm : ‖oseenDispersionDim 0 ξ‖ = 3 * t ^ 2 :=
    (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp (by
      rw [norm_oseenDispersionDim_sq, zero_mul, zero_pow two_ne_zero, add_zero,
        show ‖ξ‖ ^ 4 = (‖ξ‖ ^ 2) ^ 2 by ring, hnorm_sq])
  have hprod : (∏ i : Fin 3, |ξ i| ^ (1 / 2 : ℝ)) = s ^ 3 := by
    have hc (i : Fin 3) : |ξ i| ^ (1 / 2 : ℝ) = s := by
      simp only [ξ, abs_of_pos ht_pos]; rw [← Real.sqrt_eq_rpow, Real.sqrt_sq hs_pos.le]
    simp_rw [Fin.prod_univ_three, hc]; ring
  refine ⟨ξ, fun h0 ↦ ht_pos.ne'
    (by simpa [ξ] using congrArg (fun v : Euclid3 ↦ v 0) h0), ?_⟩
  rw [hprod, hdisp_norm,
    show s ^ 3 / (3 * t ^ 2) = a by simp only [t, s]; field_simp [ha_pos.ne']]
  exact lt_of_le_of_lt (le_max_left M 0) (lt_add_one _)
end KyedSharpness

/-! ### 10. Bruhat Tempered Oseen Density and Liouville Rigidity -/
section BruhatLiouvilleSharpness

/-- Hypothesis-sharpness counterexample for pressure-gauge uniqueness in Bruhat tempered Oseen
Liouville rigidity: for every $c \ne 0$, $(u, p) = (0, c)$ solves the homogeneous modified
time-periodic Oseen system with $Dp = 0$, $p \not\equiv 0$ a.e., and $p(t, x) = d(t)$
($d \equiv c$), showing pressure uniqueness holds only up to a purely time-dependent gauge
$d(t)$. -/
theorem bruhat_liouville_sharpness_constant_pressure_mode (T lam s : ℝ) [Fact (0 < T)]
    {c : ℂ} (hc : c ≠ 0) :
    let p : AddCircle T × Euclid3 → ℂ := fun _ ↦ c
    ¬ (p =ᵐ[torusSpaceMeasure T] 0) ∧
    IsDistributionalModifiedTimePeriodicOseen T lam s 0 0 p ∧
    HasWeakShiftedTimeDerivVec T s 0 0 ∧ HasSpaceTimeSpatialHessVec T 0 0 0 ∧
    HasSpaceTimeSpatialGradScalar T p 0 ∧
    ∃ d : AddCircle T → ℂ, p =ᵐ[torusSpaceMeasure T] fun q ↦ d q.1 := by
  intro p
  have hgrad : HasSpaceTimeSpatialGradScalar T p 0 :=
    fun k ↦ hasSpaceTimeSpatialWeakDeriv_const T (unitMultiIndex_ne_zero k) c
  have hsol : IsDistributionalModifiedTimePeriodicOseen T lam s 0 0 p := by
    convert isDistributionalModifiedTimePeriodicOseen_of_stationary T lam s
      (v₀ := 0) (Dv₀ := 0) (D2v₀ := 0) (p₀ := fun _ ↦ c) (Dp₀ := 0)
      continuous_const continuous_const continuous_const continuous_const continuous_const
      (fun _ ↦ divOfGrad_zero) (hasSpaceTimeSpatialHessVec_zero T) hgrad
      (by convert hasWeakShiftedTimeDerivVec_zero T s; ext; simp) using 1
    ext; simp [laplacianOfHess_zero, gradCol_zero]
  exact ⟨stationary_not_ae_zero_of_univ T
      (not_ae_zero_const_of_open_nonempty isOpen_univ ⟨0, mem_univ 0⟩ hc),
    hsol, hasWeakShiftedTimeDerivVec_zero T s, hasSpaceTimeSpatialHessVec_zero T, hgrad,
    ⟨fun _ ↦ c, EventuallyEq.rfl⟩⟩

/-- Hypothesis-sharpness counterexample for Bruhat tempered Oseen Liouville rigidity: dropping
`MemMixedTorusSpaceLp T q r u` at $s = 0$ breaks velocity vanishing, since constant $u \equiv e_0$
with $p \equiv 0$ solves the homogeneous system with vanishing derivatives in $L^q$. -/
theorem bruhat_liouville_sharpness_drop_decay (T lam q : ℝ) [Fact (0 < T)]
    {r : ℝ} (hr : 0 < r) :
    let u : AddCircle T × Euclid3 → Vec3C := fun _ ↦ EuclideanSpace.single 0 1
    IsDistributionalModifiedTimePeriodicOseen T lam 0 0 u 0 ∧
    HasWeakShiftedTimeDerivVec T 0 u 0 ∧ HasSpaceTimeSpatialHessVec T u 0 0 ∧
    HasSpaceTimeSpatialGradScalar T 0 0 ∧
    MemLp (0 : AddCircle T × Euclid3 → Vec3C) (ENNReal.ofReal q) (torusSpaceMeasure T) ∧
    MemLp (0 : AddCircle T × Euclid3 → Mat3C) (ENNReal.ofReal q) (torusSpaceMeasure T) ∧
    MemLp (0 : AddCircle T × Euclid3 → Hess3C) (ENNReal.ofReal q) (torusSpaceMeasure T) ∧
    ¬ MemMixedTorusSpaceLp T q r u ∧ ¬ (u =ᵐ[torusSpaceMeasure T] 0) := by
  intro u
  have hnot_mix : ¬ MemMixedTorusSpaceLp T q r u := fun hm ↦ by
    obtain ⟨t, ht⟩ := hm.2.1.exists
    exact not_memMixedTorusSpaceLp_const_one T q hr (memMixedTorusSpaceLp_of_stationary T q
      (ht.mono aestronglyMeasurable_const (Eventually.of_forall fun _ ↦ by
        simp [u, PiLp.norm_single])))
  have htime : HasWeakShiftedTimeDerivVec T 0 u 0 :=
    ⟨locallyIntegrable_const _, locallyIntegrable_const 0, fun j φ hφ ↦ by
      simp only [Pi.zero_apply, WithLp.ofLp_zero, Complex.ofReal_zero, mul_zero, zero_mul,
        zero_sub, integral_zero, mul_neg]
      rw [integral_neg, neg_eq_zero]
      change ∫ a, (EuclideanSpace.single (0 : Fin 3) (1 : ℂ) : Vec3C) j * lTime T φ hφ a
        ∂(torusSpaceMeasure T) = 0
      rw [integral_const_mul, integral_torusSpace_timePartial_eq_zero T hφ, mul_zero]⟩
  have hhess : HasSpaceTimeSpatialHessVec T u 0 0 :=
    ⟨fun _ k ↦ hasSpaceTimeSpatialWeakDeriv_const T (unitMultiIndex_ne_zero k) _,
      fun _ k l ↦ ⟨hasSpaceTimeSpatialWeakDeriv_const T (unitMultiIndex_add_ne_zero k l) _,
        hasSpaceTimeSpatialWeakDeriv_const T (unitMultiIndex_ne_zero l) 0⟩⟩
  have hsol : IsDistributionalModifiedTimePeriodicOseen T lam 0 0 u 0 := by
    convert isDistributionalModifiedTimePeriodicOseen_of_stationary T lam 0
      (v₀ := fun _ ↦ EuclideanSpace.single 0 1) (Dv₀ := 0) (D2v₀ := 0) (p₀ := 0)
      (Dp₀ := 0) continuous_const continuous_const continuous_const continuous_const
      continuous_const (fun _ ↦ divOfGrad_zero) hhess (hasSpaceTimeSpatialGradScalar_zero T)
      (by convert htime; ext; simp) using 1
    ext; simp [laplacianOfHess_zero, gradCol_zero]
  exact ⟨hsol, htime, hhess, hasSpaceTimeSpatialGradScalar_zero T, MemLp.zero, MemLp.zero,
    MemLp.zero, hnot_mix, stationary_not_ae_zero_of_univ T
      (not_ae_zero_const_of_open_nonempty isOpen_univ ⟨0, mem_univ 0⟩
        single_zero_one_ne_zero)⟩
end BruhatLiouvilleSharpness

end

end PaperLib.Analysis.StokesOseenExterior
