module

public import PaperLib.Analysis.NestAlgebra.SubspaceLattice
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
# The Volterra Continuous Nest on $L^2(\mathbb{R})$

This module constructs the canonical continuous nest of closed subspaces of
$L^2(\mathbb{R}, \mathbb{K})$ (for any scalar field $\mathbb{K}$ with `[RCLike 𝕜]`, in particular
$\mathbb{R}$ and $\mathbb{C}$), known as the **Volterra nest**.

For each $t \in \mathbb{R}$, the closed subspace `SubspaceLattice.volterraSubspace 𝕜 t` consists
of all $f \in L^2(\mathbb{R}, \mathbb{K})$ supported almost everywhere on $(-\infty, t]$, i.e.,
vanishing almost everywhere on $(t, \infty)$. The orthogonal projection onto this subspace is
almost-everywhere multiplication by the indicator function $\mathbf{1}_{(-\infty, t]}$, and its
orthogonal complement consists of functions vanishing almost everywhere on $(-\infty, t]$.

Adjoining $\bot$ and $\top$ yields the complete chain `SubspaceLattice.volterraNest 𝕜`, which is
order-continuous from both sides (zero jump atoms): every element equals both the supremum of its
strict predecessors and the infimum of its strict successors.

## Main declarations

* `SubspaceLattice.volterraSubspace`: the closed subspace of $L^2(\mathbb{R}, \mathbb{K})$
  consisting of functions vanishing a.e. on $(t, \infty)$.
* `SubspaceLattice.mem_volterraSubspace_iff`, `SubspaceLattice.mem_orthogonal_volterraSubspace_iff`,
  `SubspaceLattice.starProjection_volterraSubspace_ae_eq`: membership, orthogonal complement, and
  explicit orthogonal projection formulas.
* `SubspaceLattice.volterraIndicator`: the $L^2$ indicator $\mathbf{1}_{(a, b]}$ used as an
  explicit separating witness across intervals.
* `SubspaceLattice.volterraSubspace_strictMono`, `SubspaceLattice.iSup_volterraSubspace_eq_top`,
  `SubspaceLattice.iInf_volterraSubspace_eq_bot`, `SubspaceLattice.sSup_volterraSubspace_Iio`,
  `SubspaceLattice.sInf_volterraSubspace_Ioi`: strict monotonicity, extreme limits, and
  left/right order-continuity.
* `SubspaceLattice.sSup_volterraSubspace_image`, `SubspaceLattice.sInf_volterraSubspace_image`:
  exact characterization of suprema and infima of arbitrary images.
* `SubspaceLattice.volterraNest`: the Volterra continuous nest
  $\{\bot, \top\} \cup \{\mathrm{volterraSubspace}\; t \mid t \in \mathbb{R}\}$, together with
  chain, completeness (`sSup_mem_volterraNest`, `sInf_mem_volterraNest`), and zero-atom
  (`volterraNest_pred_eq`, `volterraNest_succ_eq`) theorems.
* `SubspaceLattice.nontrivial_lp_real`, `SubspaceLattice.separableSpace_lp_two_volume`:
  non-triviality and separability of the ambient Hilbert space $L^2(\mathbb{R}, \mathbb{K})$.
-/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal InnerProductSpace

namespace SubspaceLattice

section IndicatorHelper

/-- Continuous linear operator multiplying an element of $L^2(\mathbb{R}, \mathbb{K})$ by the
indicator of a measurable set $s$. -/
private noncomputable def indicatorLpCLM (𝕜 : Type*) [RCLike 𝕜] (s : Set ℝ)
    (hs : MeasurableSet s) :
    Lp 𝕜 2 (volume : Measure ℝ) →L[𝕜] Lp 𝕜 2 (volume : Measure ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ((Lp.memLp f).indicator hs.nullMeasurableSet).toLp (s.indicator f)
      map_add' := fun f g ↦ by
        apply Lp.ext
        filter_upwards [MemLp.coeFn_toLp ((Lp.memLp (f + g)).indicator hs.nullMeasurableSet),
          Lp.coeFn_add (((Lp.memLp f).indicator hs.nullMeasurableSet).toLp (s.indicator f))
            (((Lp.memLp g).indicator hs.nullMeasurableSet).toLp (s.indicator g)),
          MemLp.coeFn_toLp ((Lp.memLp f).indicator hs.nullMeasurableSet),
          MemLp.coeFn_toLp ((Lp.memLp g).indicator hs.nullMeasurableSet),
          Lp.coeFn_add f g] with x hx1 hx2 hx3 hx4 hfg
        rw [hx1, hx2, Pi.add_apply, hx3, hx4]
        by_cases hxs : x ∈ s
        · rw [Set.indicator_of_mem hxs, Set.indicator_of_mem hxs, Set.indicator_of_mem hxs,
            hfg, Pi.add_apply]
        · simp [Set.indicator_of_notMem hxs]
      map_smul' := fun c f ↦ by
        apply Lp.ext
        filter_upwards [MemLp.coeFn_toLp ((Lp.memLp (c • f)).indicator hs.nullMeasurableSet),
          Lp.coeFn_smul c (((Lp.memLp f).indicator hs.nullMeasurableSet).toLp (s.indicator f)),
          MemLp.coeFn_toLp ((Lp.memLp f).indicator hs.nullMeasurableSet),
          Lp.coeFn_smul c f] with x hx1 hx2 hx3 hcf
        simp only [RingHom.id_apply] at hx2 ⊢
        rw [hx1, hx2, Pi.smul_apply, hx3]
        by_cases hxs : x ∈ s
        · rw [Set.indicator_of_mem hxs, Set.indicator_of_mem hxs, hcf, Pi.smul_apply]
        · simp [Set.indicator_of_notMem hxs] }
    1 fun f ↦ by
      rw [one_mul, LinearMap.coe_mk, AddHom.coe_mk, Lp.norm_toLp, Lp.norm_def]
      refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top f) ?_
      exact eLpNorm_indicator_le (f := (f : ℝ → 𝕜)) hs.nullMeasurableSet

variable {𝕜 : Type*} [RCLike 𝕜]

private lemma indicatorLpCLM_coeFn {s : Set ℝ} (hs : MeasurableSet s)
    (f : Lp 𝕜 2 (volume : Measure ℝ)) :
    (indicatorLpCLM 𝕜 s hs f : ℝ → 𝕜) =ᵐ[volume] s.indicator f :=
  MemLp.coeFn_toLp ((Lp.memLp f).indicator hs.nullMeasurableSet)

private lemma indicatorLpCLM_Iic_add_Ioi (t : ℝ) (f : Lp 𝕜 2 (volume : Measure ℝ)) :
    indicatorLpCLM 𝕜 (Set.Iic t) measurableSet_Iic f +
      indicatorLpCLM 𝕜 (Set.Ioi t) measurableSet_Ioi f = f := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_add (indicatorLpCLM 𝕜 (Set.Iic t) measurableSet_Iic f)
      (indicatorLpCLM 𝕜 (Set.Ioi t) measurableSet_Ioi f),
    indicatorLpCLM_coeFn (𝕜 := 𝕜) (s := Set.Iic t) measurableSet_Iic f,
    indicatorLpCLM_coeFn (𝕜 := 𝕜) (s := Set.Ioi t) measurableSet_Ioi f] with x hadd h1 h2
  rw [hadd, Pi.add_apply, h1, h2]
  by_cases hx : x ≤ t
  · have hmem : x ∈ Set.Iic t := hx
    have hnot : x ∉ Set.Ioi t := not_lt.mpr hx
    simp [Set.indicator_of_mem hmem, Set.indicator_of_notMem hnot]
  · have hnot : x ∉ Set.Iic t := hx
    have hmem : x ∈ Set.Ioi t := not_le.mp hx
    simp [Set.indicator_of_notMem hnot, Set.indicator_of_mem hmem]

private lemma indicatorLpCLM_eq_zero_iff {s : Set ℝ} (hs : MeasurableSet s)
    (f : Lp 𝕜 2 (volume : Measure ℝ)) :
    indicatorLpCLM 𝕜 s hs f = 0 ↔ ∀ᵐ x ∂volume, x ∈ s → f x = 0 := by
  constructor
  · intro h0
    filter_upwards [indicatorLpCLM_coeFn (𝕜 := 𝕜) hs f,
      Lp.coeFn_zero 𝕜 2 (volume : Measure ℝ)] with x hx hzero hxs
    rw [h0, hzero, Pi.zero_apply, Set.indicator_of_mem hxs] at hx
    exact hx.symm
  · intro h
    apply Lp.ext
    filter_upwards [indicatorLpCLM_coeFn (𝕜 := 𝕜) hs f, h,
      Lp.coeFn_zero 𝕜 2 (volume : Measure ℝ)] with x hx hfx hzero
    rw [hx, hzero, Pi.zero_apply]
    by_cases hxs : x ∈ s
    · rw [Set.indicator_of_mem hxs, hfx hxs]
    · rw [Set.indicator_of_notMem hxs]

private lemma eq_zero_of_mem_of_mem_orthogonal
    {K : ClosedSubmodule 𝕜 (Lp 𝕜 2 (volume : Measure ℝ))}
    {f : Lp 𝕜 2 (volume : Measure ℝ)} (hf : f ∈ K) (hfo : f ∈ Kᗮ) : f = 0 := by
  have hbot : f ∈ K ⊓ Kᗮ := ⟨hf, hfo⟩
  rwa [ClosedSubmodule.inf_orthogonal_eq_bot, ClosedSubmodule.mem_bot] at hbot

end IndicatorHelper

section VolterraSubspace

/-- The Volterra closed subspace at parameter $t \in \mathbb{R}$, consisting of all functions
$f \in L^2(\mathbb{R}, \mathbb{K})$ vanishing almost everywhere on $(t, \infty)$. -/
noncomputable def volterraSubspace (𝕜 : Type*) [RCLike 𝕜] (t : ℝ) :
    ClosedSubmodule 𝕜 (Lp 𝕜 2 (volume : Measure ℝ)) where
  carrier := {f | ∀ᵐ x ∂volume, t < x → f x = 0}
  zero_mem' := by
    change ∀ᵐ x ∂volume, t < x → (0 : Lp 𝕜 2 (volume : Measure ℝ)) x = 0
    filter_upwards [Lp.coeFn_zero 𝕜 2 (volume : Measure ℝ)] with x hx _
    exact hx
  add_mem' {f g} hf hg := by
    change ∀ᵐ x ∂volume, t < x → (f + g) x = 0
    filter_upwards [Lp.coeFn_add f g, hf, hg] with x hfg hfx hgx htx
    rw [hfg, Pi.add_apply, hfx htx, hgx htx, add_zero]
  smul_mem' c {f} hf := by
    change ∀ᵐ x ∂volume, t < x → (c • f) x = 0
    filter_upwards [Lp.coeFn_smul c f, hf] with x hcf hfx htx
    rw [hcf, Pi.smul_apply, hfx htx, smul_zero]
  isClosed' := by
    have hEq : {f : Lp 𝕜 2 (volume : Measure ℝ) | ∀ᵐ x ∂volume, t < x → f x = 0} =
        ((indicatorLpCLM 𝕜 (Set.Ioi t) measurableSet_Ioi).ker : Set _) := by
      ext f
      simp only [Set.mem_ofPred_eq, SetLike.mem_coe, LinearMap.mem_ker,
        ContinuousLinearMap.coe_coe]
      exact (indicatorLpCLM_eq_zero_iff (𝕜 := 𝕜) (s := Set.Ioi t) measurableSet_Ioi f).symm
    rw [hEq]
    exact ContinuousLinearMap.isClosed_ker (indicatorLpCLM 𝕜 (Set.Ioi t) measurableSet_Ioi)

/-- The $L^2(\mathbb{R}, \mathbb{K})$ indicator function of the half-open interval $(a, b]$. -/
noncomputable def volterraIndicator (𝕜 : Type*) [RCLike 𝕜] (a b : ℝ) :
    Lp 𝕜 2 (volume : Measure ℝ) :=
  MeasureTheory.indicatorConstLp (s := Set.Ioc a b) 2 measurableSet_Ioc measure_Ioc_lt_top.ne
    (1 : 𝕜)

variable {𝕜 : Type*} [RCLike 𝕜]

@[simp, grind =]
theorem mem_volterraSubspace_iff {t : ℝ} {f : Lp 𝕜 2 (volume : Measure ℝ)} :
    f ∈ volterraSubspace 𝕜 t ↔ ∀ᵐ x ∂volume, t < x → f x = 0 :=
  Iff.rfl

/-- Membership in `volterraSubspace 𝕜 t` is equivalent to agreeing a.e. with truncation to
$(-\infty, t]$. -/
theorem mem_volterraSubspace_iff_ae_eq_indicator {t : ℝ} {f : Lp 𝕜 2 (volume : Measure ℝ)} :
    f ∈ volterraSubspace 𝕜 t ↔ (f : ℝ → 𝕜) =ᵐ[volume] (Set.Iic t).indicator f := by
  rw [mem_volterraSubspace_iff]
  constructor
  · intro hf
    filter_upwards [hf] with x hx
    by_cases hxt : x ≤ t
    · have hmem : x ∈ Set.Iic t := hxt
      simp [Set.indicator_of_mem hmem]
    · have hnot : x ∉ Set.Iic t := hxt
      rw [Set.indicator_of_notMem hnot, hx (not_le.mp hxt)]
  · intro hf
    filter_upwards [hf] with x hx htx
    have hnot : x ∉ Set.Iic t := not_le.mpr htx
    simpa [Set.indicator_of_notMem hnot] using hx

/-- The orthogonal complement of `volterraSubspace 𝕜 t` consists of all $L^2$ functions vanishing
almost everywhere on $(-\infty, t]$. -/
theorem mem_orthogonal_volterraSubspace_iff {t : ℝ} {f : Lp 𝕜 2 (volume : Measure ℝ)} :
    f ∈ (volterraSubspace 𝕜 t)ᗮ ↔ ∀ᵐ x ∂volume, x ≤ t → f x = 0 := by
  constructor
  · intro hf
    let fL := indicatorLpCLM 𝕜 (Set.Iic t) measurableSet_Iic f
    let fR := indicatorLpCLM 𝕜 (Set.Ioi t) measurableSet_Ioi f
    have hmem : fL ∈ volterraSubspace 𝕜 t := by
      rw [mem_volterraSubspace_iff]
      filter_upwards [indicatorLpCLM_coeFn (𝕜 := 𝕜) (s := Set.Iic t) measurableSet_Iic f]
        with x hx htx
      have hnot : x ∉ Set.Iic t := not_le.mpr htx
      rw [hx, Set.indicator_of_notMem hnot]
    have hzero : ⟪fL, f⟫_𝕜 = 0 :=
      (ClosedSubmodule.mem_orthogonal (volterraSubspace 𝕜 t) f).mp hf _ hmem
    have horth : ⟪fL, fR⟫_𝕜 = 0 := by
      rw [L2.inner_def]
      have hae : (fun x ↦ ⟪fL x, fR x⟫_𝕜) =ᵐ[volume] fun _ ↦ (0 : 𝕜) := by
        filter_upwards [indicatorLpCLM_coeFn (𝕜 := 𝕜) (s := Set.Iic t) measurableSet_Iic f,
          indicatorLpCLM_coeFn (𝕜 := 𝕜) (s := Set.Ioi t) measurableSet_Ioi f] with x h1 h2
        rw [h1, h2]
        by_cases hx : x ≤ t
        · have hnot : x ∉ Set.Ioi t := not_lt.mpr hx
          simp [Set.indicator_of_notMem hnot]
        · have hnot : x ∉ Set.Iic t := hx
          simp [Set.indicator_of_notMem hnot]
      rw [integral_congr_ae hae, integral_zero]
    have hself : ⟪fL, fL⟫_𝕜 = 0 := by
      calc
        ⟪fL, fL⟫_𝕜 = ⟪fL, fL⟫_𝕜 + ⟪fL, fR⟫_𝕜 := by rw [horth, add_zero]
        _ = ⟪fL, fL + fR⟫_𝕜 := (inner_add_right _ _ _).symm
        _ = ⟪fL, f⟫_𝕜 := by rw [indicatorLpCLM_Iic_add_Ioi]
        _ = 0 := hzero
    have heq0 : fL = 0 := inner_self_eq_zero.mp hself
    exact (indicatorLpCLM_eq_zero_iff (𝕜 := 𝕜) (s := Set.Iic t) measurableSet_Iic f).mp heq0
  · intro hf
    rw [ClosedSubmodule.mem_orthogonal]
    intro u hu
    rw [L2.inner_def]
    have hae : (fun x ↦ ⟪u x, f x⟫_𝕜) =ᵐ[volume] fun _ ↦ (0 : 𝕜) := by
      filter_upwards [hu, hf] with x hux hfx
      rcases le_or_gt x t with hle | hgt
      · simp [hfx hle]
      · simp [hux hgt]
    rw [integral_congr_ae hae, integral_zero]

/-- The orthogonal projection onto `volterraSubspace 𝕜 t` agrees almost everywhere with
multiplication by the indicator of $(-\infty, t]$. -/
theorem starProjection_volterraSubspace_ae_eq (t : ℝ) (f : Lp 𝕜 2 (volume : Measure ℝ)) :
    ((volterraSubspace 𝕜 t).toSubmodule.starProjection f : ℝ → 𝕜) =ᵐ[volume]
      (Set.Iic t).indicator f := by
  have h1 : indicatorLpCLM 𝕜 (Set.Iic t) measurableSet_Iic f ∈
      (volterraSubspace 𝕜 t).toSubmodule := by
    rw [ClosedSubmodule.mem_toSubmodule_iff, mem_volterraSubspace_iff]
    filter_upwards [indicatorLpCLM_coeFn (𝕜 := 𝕜) (s := Set.Iic t) measurableSet_Iic f]
      with x hx htx
    have hnot : x ∉ Set.Iic t := not_le.mpr htx
    rw [hx, Set.indicator_of_notMem hnot]
  have h2 : indicatorLpCLM 𝕜 (Set.Ioi t) measurableSet_Ioi f ∈
      ((volterraSubspace 𝕜 t).toSubmodule)ᗮ := by
    rw [ClosedSubmodule.mem_orthogonal_toSubmodule_iff, mem_orthogonal_volterraSubspace_iff]
    filter_upwards [indicatorLpCLM_coeFn (𝕜 := 𝕜) (s := Set.Ioi t) measurableSet_Ioi f]
      with x hx hxt
    have hnot : x ∉ Set.Ioi t := not_lt.mpr hxt
    rw [hx, Set.indicator_of_notMem hnot]
  have hproj : (volterraSubspace 𝕜 t).toSubmodule.starProjection f =
      indicatorLpCLM 𝕜 (Set.Iic t) measurableSet_Iic f :=
    Submodule.eq_starProjection_of_mem_orthogonal' h1 h2
      (indicatorLpCLM_Iic_add_Ioi (𝕜 := 𝕜) t f).symm
  rw [hproj]
  exact indicatorLpCLM_coeFn (𝕜 := 𝕜) (s := Set.Iic t) measurableSet_Iic f

/-- Definitional unfolding of `volterraIndicator`. -/
theorem volterraIndicator_def (a b : ℝ) :
    volterraIndicator 𝕜 a b =
      MeasureTheory.indicatorConstLp (s := Set.Ioc a b) 2 measurableSet_Ioc
        measure_Ioc_lt_top.ne (1 : 𝕜) :=
  rfl

/-- Almost-everywhere formula for `volterraIndicator`. -/
theorem volterraIndicator_coeFn (a b : ℝ) :
    (volterraIndicator 𝕜 a b : ℝ → 𝕜) =ᵐ[volume]
      (Set.Ioc a b).indicator (fun _ ↦ (1 : 𝕜)) :=
  indicatorConstLp_coeFn

/-- Exact $L^2$-norm of `volterraIndicator 𝕜 a b` for $a \le b$. -/
theorem norm_volterraIndicator {a b : ℝ} (h : a ≤ b) :
    ‖volterraIndicator 𝕜 a b‖ = Real.sqrt (b - a) := by
  rw [volterraIndicator_def, norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top]
  simp only [norm_one, one_mul, measureReal_def, Real.volume_Ioc, ENNReal.toReal_ofReal
    (sub_nonneg.mpr h), ENNReal.toReal_ofNat, Real.sqrt_eq_rpow]

/-- `volterraIndicator 𝕜 a b` is nonzero whenever $a < b$. -/
theorem volterraIndicator_ne_zero {a b : ℝ} (h : a < b) :
    volterraIndicator 𝕜 a b ≠ 0 := by
  intro h0
  have hnorm := norm_volterraIndicator (𝕜 := 𝕜) h.le
  rw [h0, norm_zero] at hnorm
  have hpos : 0 < Real.sqrt (b - a) := Real.sqrt_pos.mpr (sub_pos.mpr h)
  linarith

/-- `volterraIndicator 𝕜 a b` lies in `volterraSubspace 𝕜 t` whenever $b \le t$. -/
theorem volterraIndicator_mem_volterraSubspace {a b t : ℝ} (h : b ≤ t) :
    volterraIndicator 𝕜 a b ∈ volterraSubspace 𝕜 t := by
  rw [mem_volterraSubspace_iff]
  filter_upwards [volterraIndicator_coeFn (𝕜 := 𝕜) a b] with x hx htx
  rw [hx, Set.indicator_of_notMem]
  intro hmem
  exact not_lt.mpr (hmem.2.trans h) htx

/-- `volterraIndicator 𝕜 a b` lies in `(volterraSubspace 𝕜 t)ᗮ` whenever $t \le a$. -/
theorem volterraIndicator_mem_orthogonal_volterraSubspace {a b t : ℝ} (h : t ≤ a) :
    volterraIndicator 𝕜 a b ∈ (volterraSubspace 𝕜 t)ᗮ := by
  rw [mem_orthogonal_volterraSubspace_iff]
  filter_upwards [volterraIndicator_coeFn (𝕜 := 𝕜) a b] with x hx hxt
  rw [hx, Set.indicator_of_notMem]
  intro hmem
  exact not_lt.mpr (hxt.trans h) hmem.1

/-- `volterraSubspace 𝕜` is monotone in the cutoff parameter $t \in \mathbb{R}$. -/
theorem volterraSubspace_mono : Monotone (volterraSubspace 𝕜) := by
  intro s t hst f hf
  rw [mem_volterraSubspace_iff] at hf ⊢
  filter_upwards [hf] with x hx htx
  exact hx (hst.trans_lt htx)

/-- `volterraSubspace 𝕜` is strictly monotone in the cutoff parameter $t \in \mathbb{R}$. -/
theorem volterraSubspace_strictMono : StrictMono (volterraSubspace 𝕜) := by
  intro s t hst
  refine lt_of_le_of_ne (volterraSubspace_mono hst.le) fun heq ↦ ?_
  have hmem : volterraIndicator 𝕜 s t ∈ volterraSubspace 𝕜 s := by
    rw [heq]
    exact volterraIndicator_mem_volterraSubspace le_rfl
  exact volterraIndicator_ne_zero hst
    (eq_zero_of_mem_of_mem_orthogonal hmem
      (volterraIndicator_mem_orthogonal_volterraSubspace le_rfl))

@[simp, grind =]
theorem volterraSubspace_le_iff {s t : ℝ} :
    volterraSubspace 𝕜 s ≤ volterraSubspace 𝕜 t ↔ s ≤ t :=
  volterraSubspace_strictMono.le_iff_le

@[simp, grind =]
theorem volterraSubspace_lt_iff {s t : ℝ} :
    volterraSubspace 𝕜 s < volterraSubspace 𝕜 t ↔ s < t :=
  volterraSubspace_strictMono.lt_iff_lt

/-- `volterraSubspace 𝕜` is injective in $t \in \mathbb{R}$. -/
theorem volterraSubspace_injective : Function.Injective (volterraSubspace 𝕜) :=
  volterraSubspace_strictMono.injective

/-- Every `volterraSubspace 𝕜 t` is strictly larger than $\bot$. -/
theorem bot_lt_volterraSubspace (t : ℝ) : ⊥ < volterraSubspace 𝕜 t := by
  refine lt_of_le_of_ne bot_le fun heq ↦ ?_
  have hmem : volterraIndicator 𝕜 (t - 1) t ∈ (⊥ : ClosedSubmodule 𝕜 _) := by
    rw [heq]
    exact volterraIndicator_mem_volterraSubspace le_rfl
  rw [ClosedSubmodule.mem_bot] at hmem
  exact volterraIndicator_ne_zero (sub_one_lt t) hmem

/-- Every `volterraSubspace 𝕜 t` is strictly smaller than $\top$. -/
theorem volterraSubspace_lt_top (t : ℝ) : volterraSubspace 𝕜 t < ⊤ := by
  refine lt_of_le_of_ne le_top fun heq ↦ ?_
  have hmem : volterraIndicator 𝕜 t (t + 1) ∈ volterraSubspace 𝕜 t := by
    rw [heq]
    exact ClosedSubmodule.mem_top
  exact volterraIndicator_ne_zero (lt_add_one t)
    (eq_zero_of_mem_of_mem_orthogonal hmem
      (volterraIndicator_mem_orthogonal_volterraSubspace le_rfl))

end VolterraSubspace

section AmbientSpace

/-- The ambient space $L^2(\mathbb{R}, \mathbb{K})$ is nontrivial. -/
theorem nontrivial_lp_real (𝕜 : Type*) [RCLike 𝕜] :
    Nontrivial (Lp 𝕜 2 (volume : Measure ℝ)) :=
  ⟨⟨volterraIndicator 𝕜 0 1, 0, volterraIndicator_ne_zero zero_lt_one⟩⟩

/-- The ambient space $L^2(\mathbb{R}, \mathbb{K})$ is separable. -/
theorem separableSpace_lp_two_volume (𝕜 : Type*) [RCLike 𝕜] :
    TopologicalSpace.SeparableSpace (Lp 𝕜 2 (volume : Measure ℝ)) := by
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩
  infer_instance

end AmbientSpace

section OrderCompleteness

variable {𝕜 : Type*} [RCLike 𝕜]

/-- The supremum of all Volterra subspaces over $t \in \mathbb{R}$ is the whole space $\top$. -/
theorem iSup_volterraSubspace_eq_top : ⨆ t : ℝ, volterraSubspace 𝕜 t = ⊤ := by
  apply ClosedSubmodule.orthogonal_injective
  dsimp only
  rw [ClosedSubmodule.top_orthogonal_eq_bot, ← ClosedSubmodule.iInf_orthogonal]
  refine le_antisymm ?_ bot_le
  intro f hf
  rw [ClosedSubmodule.mem_iInf] at hf
  rw [ClosedSubmodule.mem_bot]
  apply Lp.ext
  have hall : ∀ n : ℕ, ∀ᵐ x ∂volume, x ≤ (n : ℝ) → f x = 0 := fun n ↦
    (mem_orthogonal_volterraSubspace_iff (𝕜 := 𝕜)).mp (hf (n : ℝ))
  filter_upwards [ae_all_iff.mpr hall, Lp.coeFn_zero 𝕜 2 (volume : Measure ℝ)] with x hx hzero
  obtain ⟨n, hn⟩ := exists_nat_ge x
  rw [hx n hn, hzero, Pi.zero_apply]

/-- The infimum of all Volterra subspaces over $t \in \mathbb{R}$ is $\bot$. -/
theorem iInf_volterraSubspace_eq_bot : ⨅ t : ℝ, volterraSubspace 𝕜 t = ⊥ := by
  refine le_antisymm ?_ bot_le
  intro f hf
  rw [ClosedSubmodule.mem_iInf] at hf
  rw [ClosedSubmodule.mem_bot]
  apply Lp.ext
  have hall : ∀ n : ℕ, ∀ᵐ x ∂volume, -(n : ℝ) < x → f x = 0 := fun n ↦
    (mem_volterraSubspace_iff (𝕜 := 𝕜)).mp (hf (-(n : ℝ)))
  filter_upwards [ae_all_iff.mpr hall, Lp.coeFn_zero 𝕜 2 (volume : Measure ℝ)] with x hx hzero
  obtain ⟨n, hn⟩ := exists_nat_gt (-x)
  rw [hx n (neg_lt.mp hn), hzero, Pi.zero_apply]

/-- Left order-continuity of the Volterra family: the supremum over $s < t$ equals the subspace
at $t$. -/
theorem sSup_volterraSubspace_Iio (t : ℝ) :
    sSup (volterraSubspace 𝕜 '' Set.Iio t) = volterraSubspace 𝕜 t := by
  refine le_antisymm ?_ ?_
  · refine sSup_le ?_
    rintro _ ⟨s, hs, rfl⟩
    exact volterraSubspace_mono hs.le
  · have horth :
        (sSup (volterraSubspace 𝕜 '' Set.Iio t))ᗮ ≤ (volterraSubspace 𝕜 t)ᗮ := by
      rw [← ClosedSubmodule.sInf_orthogonal]
      intro f hf
      rw [ClosedSubmodule.mem_iInf] at hf
      rw [mem_orthogonal_volterraSubspace_iff]
      have hall : ∀ n : ℕ, ∀ᵐ x ∂volume,
          x ≤ t - 1 / (n + 1 : ℝ) → f x = 0 := fun n ↦ by
        have hlt : t - 1 / (n + 1 : ℝ) < t := by
          have hpos : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
          linarith
        have hmem : volterraSubspace 𝕜 (t - 1 / (n + 1 : ℝ)) ∈
            volterraSubspace 𝕜 '' Set.Iio t := ⟨t - 1 / (n + 1 : ℝ), hlt, rfl⟩
        have hfn :=
          (ClosedSubmodule.mem_iInf.mp (hf (volterraSubspace 𝕜 (t - 1 / (n + 1 : ℝ))))) hmem
        exact (mem_orthogonal_volterraSubspace_iff (𝕜 := 𝕜)).mp hfn
      have hae_ne : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ t := by
        rw [ae_iff]
        simp
      filter_upwards [ae_all_iff.mpr hall, hae_ne] with x hx hne hle
      have hlt : x < t := lt_of_le_of_ne hle hne
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
      exact hx n (by linarith)
    have hle := ClosedSubmodule.orthogonal_le horth
    simpa [ClosedSubmodule.orthogonal_orthogonal_eq] using hle

/-- Indexed form of left order-continuity:
`⨆ s < t, volterraSubspace 𝕜 s = volterraSubspace 𝕜 t`. -/
theorem iSup_volterraSubspace_lt (t : ℝ) :
    ⨆ s < t, volterraSubspace 𝕜 s = volterraSubspace 𝕜 t := by
  simpa [sSup_image] using sSup_volterraSubspace_Iio (𝕜 := 𝕜) t

/-- Right order-continuity of the Volterra family: the infimum over $s > t$ equals the subspace
at $t$. -/
theorem sInf_volterraSubspace_Ioi (t : ℝ) :
    sInf (volterraSubspace 𝕜 '' Set.Ioi t) = volterraSubspace 𝕜 t := by
  refine le_antisymm ?_ ?_
  · intro f hf
    rw [ClosedSubmodule.mem_sInf] at hf
    rw [mem_volterraSubspace_iff]
    have hall : ∀ n : ℕ, ∀ᵐ x ∂volume,
        t + 1 / (n + 1 : ℝ) < x → f x = 0 := fun n ↦ by
      have hgt : t < t + 1 / (n + 1 : ℝ) := by
        have hpos : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
        linarith
      exact (mem_volterraSubspace_iff (𝕜 := 𝕜)).mp
        (hf _ ⟨t + 1 / (n + 1 : ℝ), hgt, rfl⟩)
    filter_upwards [ae_all_iff.mpr hall] with x hx htx
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr htx)
    exact hx n (by linarith)
  · refine le_sInf ?_
    rintro _ ⟨s, hs, rfl⟩
    exact volterraSubspace_mono hs.le

/-- Indexed form of right order-continuity:
`⨅ s > t, volterraSubspace 𝕜 s = volterraSubspace 𝕜 t`. -/
theorem iInf_volterraSubspace_gt (t : ℝ) :
    ⨅ s > t, volterraSubspace 𝕜 s = volterraSubspace 𝕜 t := by
  simpa [sInf_image] using sInf_volterraSubspace_Ioi (𝕜 := 𝕜) t

/-- For a nonempty bounded-above set $A \subseteq \mathbb{R}$, the supremum of its Volterra image
is `volterraSubspace 𝕜 (sSup A)`. -/
theorem sSup_volterraSubspace_image {A : Set ℝ} (hA : A.Nonempty) (hb : BddAbove A) :
    sSup (volterraSubspace 𝕜 '' A) = volterraSubspace 𝕜 (sSup A) := by
  refine le_antisymm ?_ ?_
  · refine sSup_le ?_
    rintro _ ⟨a, ha, rfl⟩
    exact volterraSubspace_mono (le_csSup hb ha)
  · rw [← sSup_volterraSubspace_Iio (sSup A)]
    refine sSup_le ?_
    rintro _ ⟨s, hs, rfl⟩
    obtain ⟨a, ha, hsa⟩ := exists_lt_of_lt_csSup hA hs
    exact (volterraSubspace_mono hsa.le).trans (le_sSup ⟨a, ha, rfl⟩)

/-- For a set $A \subseteq \mathbb{R}$ not bounded above, the supremum of its Volterra image is
$\top$. -/
theorem sSup_volterraSubspace_image_of_not_bddAbove {A : Set ℝ} (hb : ¬ BddAbove A) :
    sSup (volterraSubspace 𝕜 '' A) = ⊤ := by
  refine top_unique ?_
  rw [← iSup_volterraSubspace_eq_top (𝕜 := 𝕜)]
  refine iSup_le fun t ↦ ?_
  obtain ⟨a, ha, hta⟩ := not_bddAbove_iff.mp hb t
  exact (volterraSubspace_mono hta.le).trans (le_sSup (Set.mem_image_of_mem _ ha))

/-- For a nonempty bounded-below set $A \subseteq \mathbb{R}$, the infimum of its Volterra image
is `volterraSubspace 𝕜 (sInf A)`. -/
theorem sInf_volterraSubspace_image {A : Set ℝ} (hA : A.Nonempty) (hb : BddBelow A) :
    sInf (volterraSubspace 𝕜 '' A) = volterraSubspace 𝕜 (sInf A) := by
  refine le_antisymm ?_ ?_
  · rw [← sInf_volterraSubspace_Ioi (sInf A)]
    refine le_sInf ?_
    rintro _ ⟨s, hs, rfl⟩
    obtain ⟨a, ha, has⟩ := exists_lt_of_csInf_lt hA hs
    exact (sInf_le (Set.mem_image_of_mem _ ha)).trans (volterraSubspace_mono has.le)
  · refine le_sInf ?_
    rintro _ ⟨a, ha, rfl⟩
    exact volterraSubspace_mono (csInf_le hb ha)

/-- For a set $A \subseteq \mathbb{R}$ not bounded below, the infimum of its Volterra image is
$\bot$. -/
theorem sInf_volterraSubspace_image_of_not_bddBelow {A : Set ℝ} (hb : ¬ BddBelow A) :
    sInf (volterraSubspace 𝕜 '' A) = ⊥ := by
  refine bot_unique ?_
  rw [← iInf_volterraSubspace_eq_bot (𝕜 := 𝕜)]
  refine le_iInf fun t ↦ ?_
  obtain ⟨a, ha, hat⟩ := not_bddBelow_iff.mp hb t
  exact (sInf_le (Set.mem_image_of_mem _ ha)).trans (volterraSubspace_mono hat.le)

end OrderCompleteness

section VolterraNest

/-- The Volterra continuous nest on $L^2(\mathbb{R}, \mathbb{K})$, obtained by adjoining $\bot$
and $\top$ to the family `volterraSubspace 𝕜`. -/
noncomputable def volterraNest (𝕜 : Type*) [RCLike 𝕜] :
    Set (ClosedSubmodule 𝕜 (Lp 𝕜 2 (volume : Measure ℝ))) :=
  {⊥, ⊤} ∪ Set.range (volterraSubspace 𝕜)

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Definitional unfolding of `volterraNest`. -/
theorem volterraNest_def :
    volterraNest 𝕜 = {⊥, ⊤} ∪ Set.range (volterraSubspace 𝕜) :=
  rfl

@[simp, grind =]
theorem mem_volterraNest_iff
    {P : ClosedSubmodule 𝕜 (Lp 𝕜 2 (volume : Measure ℝ))} :
    P ∈ volterraNest 𝕜 ↔
      P = ⊥ ∨ P = ⊤ ∨ ∃ t : ℝ, volterraSubspace 𝕜 t = P := by
  simp [volterraNest, or_assoc]

/-- $\bot$ belongs to `volterraNest 𝕜`. -/
theorem bot_mem_volterraNest :
    (⊥ : ClosedSubmodule 𝕜 (Lp 𝕜 2 (volume : Measure ℝ))) ∈ volterraNest 𝕜 := by
  simp

/-- $\top$ belongs to `volterraNest 𝕜`. -/
theorem top_mem_volterraNest :
    (⊤ : ClosedSubmodule 𝕜 (Lp 𝕜 2 (volume : Measure ℝ))) ∈ volterraNest 𝕜 := by
  simp

/-- Every `volterraSubspace 𝕜 t` belongs to `volterraNest 𝕜`. -/
theorem volterraSubspace_mem_volterraNest (t : ℝ) :
    volterraSubspace 𝕜 t ∈ volterraNest 𝕜 := by
  simp

/-- Non-membership witness: the orthogonal complement `(volterraSubspace 𝕜 0)ᗮ` does not belong
to `volterraNest 𝕜`. -/
theorem orthogonal_volterraSubspace_notMem_volterraNest :
    (volterraSubspace 𝕜 0)ᗮ ∉ volterraNest 𝕜 := by
  rw [mem_volterraNest_iff]
  rintro (hbot | htop | ⟨t, ht⟩)
  · have hmem : volterraIndicator 𝕜 0 1 ∈ (⊥ : ClosedSubmodule 𝕜 _) := by
      rw [← hbot]
      exact volterraIndicator_mem_orthogonal_volterraSubspace le_rfl
    rw [ClosedSubmodule.mem_bot] at hmem
    exact volterraIndicator_ne_zero zero_lt_one hmem
  · have hmem : volterraIndicator 𝕜 (-1) 0 ∈ volterraSubspace 𝕜 0 :=
      volterraIndicator_mem_volterraSubspace le_rfl
    have horth : volterraIndicator 𝕜 (-1) 0 ∈ (volterraSubspace 𝕜 0)ᗮ := by
      rw [htop]
      exact ClosedSubmodule.mem_top
    exact volterraIndicator_ne_zero (by norm_num)
      (eq_zero_of_mem_of_mem_orthogonal hmem horth)
  · let m := min (0 : ℝ) t
    have hmem0 : volterraIndicator 𝕜 (m - 1) m ∈ volterraSubspace 𝕜 0 :=
      volterraIndicator_mem_volterraSubspace (min_le_left 0 t)
    have hmemt : volterraIndicator 𝕜 (m - 1) m ∈ (volterraSubspace 𝕜 0)ᗮ := by
      rw [← ht]
      exact volterraIndicator_mem_volterraSubspace (min_le_right 0 t)
    exact volterraIndicator_ne_zero (sub_one_lt m)
      (eq_zero_of_mem_of_mem_orthogonal hmem0 hmemt)

/-- `volterraNest 𝕜` is totally ordered by inclusion. -/
theorem isChain_volterraNest : IsChain (· ≤ ·) (volterraNest 𝕜) := by
  intro P hP Q hQ _
  rw [mem_volterraNest_iff] at hP hQ
  rcases hP with rfl | rfl | ⟨s, rfl⟩
  · exact Or.inl bot_le
  · exact Or.inr le_top
  · rcases hQ with rfl | rfl | ⟨t, rfl⟩
    · exact Or.inr bot_le
    · exact Or.inl le_top
    · rcases le_total s t with hst | hts
      · exact Or.inl (volterraSubspace_mono hst)
      · exact Or.inr (volterraSubspace_mono hts)

/-- `volterraNest 𝕜` is closed under arbitrary suprema. -/
theorem sSup_mem_volterraNest
    {S : Set (ClosedSubmodule 𝕜 (Lp 𝕜 2 (volume : Measure ℝ)))}
    (hS : S ⊆ volterraNest 𝕜) : sSup S ∈ volterraNest 𝕜 := by
  by_cases htop : (⊤ : ClosedSubmodule 𝕜 (Lp 𝕜 2 (volume : Measure ℝ))) ∈ S
  · have hEq : sSup S = ⊤ := top_unique (le_sSup htop)
    rw [hEq]
    exact top_mem_volterraNest
  · let A : Set ℝ := {t : ℝ | volterraSubspace 𝕜 t ∈ S}
    have hEq : sSup S = sSup (volterraSubspace 𝕜 '' A) := by
      refine le_antisymm ?_ ?_
      · refine sSup_le fun P hP ↦ ?_
        rcases (mem_volterraNest_iff (𝕜 := 𝕜)).mp (hS hP) with rfl | rfl | ⟨t, rfl⟩
        · exact bot_le
        · exact (htop hP).elim
        · exact le_sSup ⟨t, hP, rfl⟩
      · refine sSup_le ?_
        rintro _ ⟨t, ht, rfl⟩
        exact le_sSup ht
    rw [hEq]
    by_cases hA : A.Nonempty
    · by_cases hb : BddAbove A
      · rw [sSup_volterraSubspace_image hA hb]
        exact volterraSubspace_mem_volterraNest (sSup A)
      · rw [sSup_volterraSubspace_image_of_not_bddAbove hb]
        exact top_mem_volterraNest
    · rw [Set.not_nonempty_iff_eq_empty.mp hA, Set.image_empty, sSup_empty]
      exact bot_mem_volterraNest

/-- `volterraNest 𝕜` is closed under arbitrary infima. -/
theorem sInf_mem_volterraNest
    {S : Set (ClosedSubmodule 𝕜 (Lp 𝕜 2 (volume : Measure ℝ)))}
    (hS : S ⊆ volterraNest 𝕜) : sInf S ∈ volterraNest 𝕜 := by
  by_cases hbot : (⊥ : ClosedSubmodule 𝕜 (Lp 𝕜 2 (volume : Measure ℝ))) ∈ S
  · have hEq : sInf S = ⊥ := bot_unique (sInf_le hbot)
    rw [hEq]
    exact bot_mem_volterraNest
  · let A : Set ℝ := {t : ℝ | volterraSubspace 𝕜 t ∈ S}
    have hEq : sInf S = sInf (volterraSubspace 𝕜 '' A) := by
      refine le_antisymm ?_ ?_
      · refine le_sInf ?_
        rintro _ ⟨t, ht, rfl⟩
        exact sInf_le ht
      · refine le_sInf fun P hP ↦ ?_
        rcases (mem_volterraNest_iff (𝕜 := 𝕜)).mp (hS hP) with rfl | rfl | ⟨t, rfl⟩
        · exact (hbot hP).elim
        · exact le_top
        · exact sInf_le ⟨t, hP, rfl⟩
    rw [hEq]
    by_cases hA : A.Nonempty
    · by_cases hb : BddBelow A
      · rw [sInf_volterraSubspace_image hA hb]
        exact volterraSubspace_mem_volterraNest (sInf A)
      · rw [sInf_volterraSubspace_image_of_not_bddBelow hb]
        exact bot_mem_volterraNest
    · rw [Set.not_nonempty_iff_eq_empty.mp hA, Set.image_empty, sInf_empty]
      exact top_mem_volterraNest

/-- Every element of `volterraNest 𝕜` equals the supremum of its strict predecessors (zero left
jump atoms). -/
theorem volterraNest_pred_eq
    {P : ClosedSubmodule 𝕜 (Lp 𝕜 2 (volume : Measure ℝ))}
    (hP : P ∈ volterraNest 𝕜) :
    sSup {Q ∈ volterraNest 𝕜 | Q < P} = P := by
  refine le_antisymm (sSup_le fun Q hQ ↦ hQ.2.le) ?_
  rcases (mem_volterraNest_iff (𝕜 := 𝕜)).mp hP with rfl | rfl | ⟨t, rfl⟩
  · exact bot_le
  · calc
      (⊤ : ClosedSubmodule 𝕜 (Lp 𝕜 2 (volume : Measure ℝ)))
          = ⨆ t : ℝ, volterraSubspace 𝕜 t :=
        (iSup_volterraSubspace_eq_top (𝕜 := 𝕜)).symm
      _ ≤ sSup {Q ∈ volterraNest 𝕜 | Q < ⊤} :=
        iSup_le fun t ↦
          le_sSup ⟨volterraSubspace_mem_volterraNest t, volterraSubspace_lt_top t⟩
  · calc
      volterraSubspace 𝕜 t
          = sSup (volterraSubspace 𝕜 '' Set.Iio t) := (sSup_volterraSubspace_Iio t).symm
      _ ≤ sSup {Q ∈ volterraNest 𝕜 | Q < volterraSubspace 𝕜 t} := by
        refine sSup_le ?_
        rintro _ ⟨s, hs, rfl⟩
        exact le_sSup ⟨volterraSubspace_mem_volterraNest s, volterraSubspace_strictMono hs⟩

/-- Every element of `volterraNest 𝕜` equals the infimum of its strict successors (zero right
jump atoms). -/
theorem volterraNest_succ_eq
    {P : ClosedSubmodule 𝕜 (Lp 𝕜 2 (volume : Measure ℝ))}
    (hP : P ∈ volterraNest 𝕜) :
    sInf {Q ∈ volterraNest 𝕜 | P < Q} = P := by
  refine le_antisymm ?_ (le_sInf fun Q hQ ↦ hQ.2.le)
  rcases (mem_volterraNest_iff (𝕜 := 𝕜)).mp hP with rfl | rfl | ⟨t, rfl⟩
  · calc
      sInf {Q ∈ volterraNest 𝕜 | ⊥ < Q}
          ≤ ⨅ t : ℝ, volterraSubspace 𝕜 t :=
        le_iInf fun t ↦
          sInf_le ⟨volterraSubspace_mem_volterraNest t, bot_lt_volterraSubspace t⟩
      _ = ⊥ := iInf_volterraSubspace_eq_bot
  · exact le_top
  · calc
      sInf {Q ∈ volterraNest 𝕜 | volterraSubspace 𝕜 t < Q}
          ≤ sInf (volterraSubspace 𝕜 '' Set.Ioi t) := by
        refine le_sInf ?_
        rintro _ ⟨s, hs, rfl⟩
        exact sInf_le ⟨volterraSubspace_mem_volterraNest s, volterraSubspace_strictMono hs⟩
      _ = volterraSubspace 𝕜 t := sInf_volterraSubspace_Ioi t

/-- The Volterra nest is a subspace lattice (`IsSubspaceLattice`) on
$L^2(\mathbb{R}, \mathbb{K})$. -/
theorem isSubspaceLattice_volterraNest : IsSubspaceLattice (volterraNest 𝕜) :=
  IsSubspaceLattice.of_isChain_complete
    (fun _ hS ↦ sSup_mem_volterraNest hS)
    (fun _ hS ↦ sInf_mem_volterraNest hS)
    isChain_volterraNest

/-- The Volterra nest is a nest (`IsNest`) on $L^2(\mathbb{R}, \mathbb{K})$. -/
theorem isNest_volterraNest : IsNest (volterraNest 𝕜) :=
  ⟨isSubspaceLattice_volterraNest, isChain_volterraNest⟩

/-- The Volterra nest is a continuous nest (`IsContinuousNest`) on
$L^2(\mathbb{R}, \mathbb{K})$. -/
theorem isContinuousNest_volterraNest : IsContinuousNest (volterraNest 𝕜) :=
  ⟨isNest_volterraNest, fun _ hP ↦ volterraNest_pred_eq hP⟩

end VolterraNest

/-- Positive nontriviality witness: on every `RCLike` scalar field $\mathbb{K}$ in `Type`, there
exists a nontrivial separable Hilbert space admitting a continuous nest (`IsContinuousNest`). -/
theorem exists_nontrivial_isContinuousNest (𝕜 : Type) [RCLike 𝕜] :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace 𝕜 H) (_ : CompleteSpace H)
      (_ : Nontrivial H) (_ : TopologicalSpace.SeparableSpace H)
      (L : Set (ClosedSubmodule 𝕜 H)), IsContinuousNest L :=
  ⟨Lp 𝕜 2 (volume : Measure ℝ), inferInstance, inferInstance, inferInstance,
    nontrivial_lp_real (𝕜 := 𝕜), separableSpace_lp_two_volume (𝕜 := 𝕜),
    volterraNest 𝕜, isContinuousNest_volterraNest⟩

end SubspaceLattice
