/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Topology.Semicontinuity.GammaConvergence

/-!
# Filter-Indexed Γ-Convergence

Singular perturbation problems in the calculus of variations frequently depend on a continuous small
parameter `ε → 0⁺` rather than a discrete index `n : ℕ`. This module extends sequential
`TauCeti.TendstoGamma` (`TauCeti.Topology.Semicontinuity.GammaConvergence`) to arbitrary filters
`l : Filter ι` on an index type `ι`.

We define filter-indexed `Γ`-liminf (`PaperLib.Analysis.CalculusOfVariations.HasGammaLiminf`),
`Γ`-limsup (`PaperLib.Analysis.CalculusOfVariations.HasGammaLimsup`), and `Γ`-convergence
(`PaperLib.Analysis.CalculusOfVariations.TendstoGammaFilter`), prove their exact equivalence with
`TauCeti.TendstoGamma` along `atTop : Filter ℕ`
(`PaperLib.Analysis.CalculusOfVariations.tendstoGammaFilter_atTop_iff`), establish comparison,
uniqueness, pointwise bounds, eventual congruence, homeomorphism invariance, continuous real
perturbation stability, and the fundamental variational theorem along filters, and formalize the
one-dimensional moving-well family (`PaperLib.Analysis.CalculusOfVariations.movingWellFamily`)
separating `Γ`-convergence from pointwise convergence as `ν → 0⁺`.

## Main declarations

* `PaperLib.Analysis.CalculusOfVariations.HasGammaLiminf`,
  `PaperLib.Analysis.CalculusOfVariations.HasGammaLimsup`,
  `PaperLib.Analysis.CalculusOfVariations.TendstoGammaFilter`,
  `PaperLib.Analysis.CalculusOfVariations.tendstoGammaFilter_atTop_iff`: filter-indexed
  `Γ`-liminf, `Γ`-limsup, and `Γ`-convergence, and exact equivalence with `TauCeti.TendstoGamma`
  along `atTop`.
* `PaperLib.Analysis.CalculusOfVariations.HasGammaLiminf.le_of_hasGammaLimsup`,
  `PaperLib.Analysis.CalculusOfVariations.TendstoGammaFilter.unique`,
  `PaperLib.Analysis.CalculusOfVariations.HasGammaLiminf.le_liminf_const`,
  `PaperLib.Analysis.CalculusOfVariations.HasGammaLiminf.le_of_tendsto_pointwise`,
  `PaperLib.Analysis.CalculusOfVariations.TendstoGammaFilter.congr_eventuallyEq`,
  `PaperLib.Analysis.CalculusOfVariations.Homeomorph.tendstoGammaFilter_comp_iff`,
  `PaperLib.Analysis.CalculusOfVariations.TendstoGammaFilter.add_continuous`: comparison,
  uniqueness, pointwise bounds, congruence, homeomorphism invariance, and continuous perturbation
  stability.
* `PaperLib.Analysis.CalculusOfVariations.HasGammaLimsup.limsup_iInf_le`,
  `PaperLib.Analysis.CalculusOfVariations.HasGammaLiminf.iInf_le_liminf_iInf`,
  `PaperLib.Analysis.CalculusOfVariations.TendstoGammaFilter.eq_iInf_of_tendsto`,
  `PaperLib.Analysis.CalculusOfVariations.TendstoGammaFilter.isMinOn_univ_of_tendsto`,
  `PaperLib.Analysis.CalculusOfVariations.TendstoGammaFilter.tendsto_iInf_of_tendsto`,
  `PaperLib.Analysis.CalculusOfVariations.TendstoGammaFilter.tendsto_apply_of_tendsto`:
  fundamental variational theorem along filters.
* `PaperLib.Analysis.CalculusOfVariations.movingWellFamily`,
  `PaperLib.Analysis.CalculusOfVariations.tendsto_movingWellFamily_pointwise`,
  `PaperLib.Analysis.CalculusOfVariations.tendstoGammaFilter_movingWellFamily`,
  `PaperLib.Analysis.CalculusOfVariations.not_tendstoGammaFilter_movingWellFamily_const_one`,
  `PaperLib.Analysis.CalculusOfVariations.tendsto_iInf_movingWellFamily`,
  `PaperLib.Analysis.CalculusOfVariations.iInf_movingWellGammaLimit_lt_one`: moving-well separation
  of `Γ`-convergence and pointwise convergence as `ν → 0⁺`.

## References

* A. Braides, *Γ-convergence for Beginners*, Oxford University Press, 2002.
* G. Dal Maso, *An Introduction to Γ-Convergence*, Birkhäuser, 1993.
-/

public section

noncomputable section

open Filter Set Topology

namespace PaperLib.Analysis.CalculusOfVariations

open TauCeti (TendstoGamma)

/-! ### Filter-indexed Γ-convergence and bridge to sequential `TendstoGamma` -/

section FilterGammaDefs

variable {ι X : Type*} [TopologicalSpace X]

/-- A family of extended-real functionals `F : ι → X → EReal` satisfies the *`Γ`-liminf inequality*
toward `f : X → EReal` along a filter `l` on `ι` if `f x ≤ liminf (fun ν ↦ F ν (u ν)) l` for every
`x : X` and every family `u : ι → X` converging to `x` along `l`. -/
@[expose]
def HasGammaLiminf (l : Filter ι) (F : ι → X → EReal) (f : X → EReal) : Prop :=
  ∀ ⦃x : X⦄ ⦃u : ι → X⦄, Tendsto u l (𝓝 x) → f x ≤ liminf (fun ν ↦ F ν (u ν)) l

/-- A family of extended-real functionals `F : ι → X → EReal` satisfies the *`Γ`-limsup inequality*
toward `f : X → EReal` along a filter `l` on `ι` if every `x : X` admits a recovery family
`u : ι → X` converging to `x` along `l` with `limsup (fun ν ↦ F ν (u ν)) l ≤ f x`. -/
@[expose]
def HasGammaLimsup (l : Filter ι) (F : ι → X → EReal) (f : X → EReal) : Prop :=
  ∀ x : X, ∃ u : ι → X, Tendsto u l (𝓝 x) ∧ limsup (fun ν ↦ F ν (u ν)) l ≤ f x

/-- A family of extended-real functionals `F : ι → X → EReal` *`Γ`-converges* to `f : X → EReal`
along a filter `l` on `ι` if it satisfies both `HasGammaLiminf l F f` and `HasGammaLimsup l F f`. -/
@[expose]
def TendstoGammaFilter (l : Filter ι) (F : ι → X → EReal) (f : X → EReal) : Prop :=
  HasGammaLiminf l F f ∧ HasGammaLimsup l F f

/-- Characterization of `HasGammaLiminf` by the `Γ`-liminf inequality along convergent families. -/
@[grind =]
theorem hasGammaLiminf_iff {l : Filter ι} {F : ι → X → EReal} {f : X → EReal} :
    HasGammaLiminf l F f ↔
      ∀ ⦃x : X⦄ ⦃u : ι → X⦄, Tendsto u l (𝓝 x) → f x ≤ liminf (fun ν ↦ F ν (u ν)) l :=
  Iff.rfl

/-- Applying `HasGammaLiminf l F f` to a family `u : ι → X` converging to `x` along `l`. -/
theorem HasGammaLiminf.le_liminf {l : Filter ι} {F : ι → X → EReal} {f : X → EReal}
    (h : HasGammaLiminf l F f) {x : X} {u : ι → X} (hu : Tendsto u l (𝓝 x)) :
    f x ≤ liminf (fun ν ↦ F ν (u ν)) l :=
  h hu

/-- Characterization of `HasGammaLimsup` by existence of a recovery family at every point. -/
@[grind =]
theorem hasGammaLimsup_iff {l : Filter ι} {F : ι → X → EReal} {f : X → EReal} :
    HasGammaLimsup l F f ↔
      ∀ x : X, ∃ u : ι → X, Tendsto u l (𝓝 x) ∧ limsup (fun ν ↦ F ν (u ν)) l ≤ f x :=
  Iff.rfl

/-- Extracts a recovery family converging to `x` along `l` from `HasGammaLimsup l F f`. -/
theorem HasGammaLimsup.exists_tendsto_limsup_le {l : Filter ι} {F : ι → X → EReal} {f : X → EReal}
    (h : HasGammaLimsup l F f) (x : X) :
    ∃ u : ι → X, Tendsto u l (𝓝 x) ∧ limsup (fun ν ↦ F ν (u ν)) l ≤ f x :=
  h x

/-- Chosen recovery family at `x : X` extracted from `HasGammaLimsup l F f`. -/
def HasGammaLimsup.recoveryFamily {l : Filter ι} {F : ι → X → EReal} {f : X → EReal}
    (h : HasGammaLimsup l F f) (x : X) : ι → X :=
  (h x).choose

/-- Specification of the chosen recovery family `HasGammaLimsup.recoveryFamily`. -/
theorem HasGammaLimsup.recoveryFamily_spec {l : Filter ι} {F : ι → X → EReal} {f : X → EReal}
    (h : HasGammaLimsup l F f) (x : X) :
    Tendsto (h.recoveryFamily x) l (𝓝 x) ∧
      limsup (fun ν ↦ F ν (h.recoveryFamily x ν)) l ≤ f x :=
  (h x).choose_spec

/-- The chosen recovery family `h.recoveryFamily x` converges to `x` along `l`. -/
@[simp]
theorem HasGammaLimsup.tendsto_recoveryFamily {l : Filter ι} {F : ι → X → EReal} {f : X → EReal}
    (h : HasGammaLimsup l F f) (x : X) :
    Tendsto (h.recoveryFamily x) l (𝓝 x) :=
  (h.recoveryFamily_spec x).1

/-- The `limsup` of `F ν (h.recoveryFamily x ν)` along `l` is bounded above by `f x`. -/
@[simp]
theorem HasGammaLimsup.limsup_recoveryFamily_le {l : Filter ι} {F : ι → X → EReal} {f : X → EReal}
    (h : HasGammaLimsup l F f) (x : X) :
    limsup (fun ν ↦ F ν (h.recoveryFamily x ν)) l ≤ f x :=
  (h.recoveryFamily_spec x).2

/-- Characterization of `TendstoGammaFilter` as the conjunction of `HasGammaLiminf` and
`HasGammaLimsup`. -/
@[grind =]
theorem tendstoGammaFilter_iff {l : Filter ι} {F : ι → X → EReal} {f : X → EReal} :
    TendstoGammaFilter l F f ↔ HasGammaLiminf l F f ∧ HasGammaLimsup l F f :=
  Iff.rfl

/-- Projects `HasGammaLiminf` from `TendstoGammaFilter`. -/
theorem TendstoGammaFilter.hasGammaLiminf {l : Filter ι} {F : ι → X → EReal} {f : X → EReal}
    (h : TendstoGammaFilter l F f) : HasGammaLiminf l F f :=
  h.1

/-- Projects `HasGammaLimsup` from `TendstoGammaFilter`. -/
theorem TendstoGammaFilter.hasGammaLimsup {l : Filter ι} {F : ι → X → EReal} {f : X → EReal}
    (h : TendstoGammaFilter l F f) : HasGammaLimsup l F f :=
  h.2

/-- Along `atTop : Filter ℕ`, filter-indexed `Γ`-convergence `TendstoGammaFilter atTop F f`
coincides with sequential `Γ`-convergence `TauCeti.TendstoGamma F f`. -/
@[simp, grind =]
theorem tendstoGammaFilter_atTop_iff {F : ℕ → X → EReal} {f : X → EReal} :
    TendstoGammaFilter atTop F f ↔ TendstoGamma F f :=
  ⟨fun h ↦ ⟨h.1, h.2⟩, fun h ↦ ⟨h.le_liminf, h.exists_tendsto_limsup_le⟩⟩

/-- Sequential `Γ`-convergence implies filter-indexed `Γ`-convergence along `atTop`. -/
theorem TendstoGamma.tendstoGammaFilter {F : ℕ → X → EReal} {f : X → EReal}
    (h : TendstoGamma F f) : TendstoGammaFilter atTop F f :=
  tendstoGammaFilter_atTop_iff.2 h

/-- Filter-indexed `Γ`-convergence along `atTop` yields sequential `Γ`-convergence. -/
theorem TendstoGammaFilter.tendstoGamma {F : ℕ → X → EReal} {f : X → EReal}
    (h : TendstoGammaFilter atTop F f) : TendstoGamma F f :=
  tendstoGammaFilter_atTop_iff.1 h

end FilterGammaDefs

/-! ### Structural permanence and fundamental variational theorem along filters -/

section FilterGammaTheory

variable {ι X : Type*} [TopologicalSpace X]

/-- Along any recovery family `u → x` satisfying `limsup (F ν (u ν)) ≤ f x`, the `Γ`-liminf
inequality forces exact convergence `F ν (u ν) → f x`. -/
theorem HasGammaLiminf.tendsto_apply_of_limsup_le {l : Filter ι} {F : ι → X → EReal}
    {f : X → EReal} (hinf : HasGammaLiminf l F f) {x : X} {u : ι → X}
    (hu : Tendsto u l (𝓝 x)) (hsup : limsup (fun ν ↦ F ν (u ν)) l ≤ f x) :
    Tendsto (fun ν ↦ F ν (u ν)) l (𝓝 (f x)) :=
  tendsto_of_le_liminf_of_limsup_le (hinf.le_liminf hu) hsup

/-- Along a proper filter `l`, `HasGammaLiminf l F f₁` and `HasGammaLimsup l F f₂` imply
`f₁ x ≤ f₂ x` for every `x : X`. -/
theorem HasGammaLiminf.le_of_hasGammaLimsup {l : Filter ι} [l.NeBot] {F : ι → X → EReal}
    {f₁ f₂ : X → EReal} (hinf : HasGammaLiminf l F f₁) (hsup : HasGammaLimsup l F f₂) (x : X) :
    f₁ x ≤ f₂ x :=
  (hinf.le_liminf (hsup.tendsto_recoveryFamily x)).trans
    (le_trans liminf_le_limsup (hsup.limsup_recoveryFamily_le x))

/-- Uniqueness of the `Γ`-limit along a proper filter `l`. -/
theorem TendstoGammaFilter.unique {l : Filter ι} [l.NeBot] {F : ι → X → EReal}
    {f₁ f₂ : X → EReal} (h₁ : TendstoGammaFilter l F f₁) (h₂ : TendstoGammaFilter l F f₂) :
    f₁ = f₂ :=
  funext fun x ↦ le_antisymm
    (h₁.hasGammaLiminf.le_of_hasGammaLimsup h₂.hasGammaLimsup x)
    (h₂.hasGammaLiminf.le_of_hasGammaLimsup h₁.hasGammaLimsup x)

/-- Evaluating `HasGammaLiminf` along the constant family `fun _ ↦ x` bounds `f x` by the pointwise
`liminf` of `F · x`. -/
theorem HasGammaLiminf.le_liminf_const {l : Filter ι} {F : ι → X → EReal} {f : X → EReal}
    (hinf : HasGammaLiminf l F f) (x : X) :
    f x ≤ liminf (fun ν ↦ F ν x) l :=
  hinf.le_liminf tendsto_const_nhds

/-- Along a proper filter `l`, a `Γ`-liminf lower bound is dominated by any pointwise limit
at `x`. -/
theorem HasGammaLiminf.le_of_tendsto_pointwise {l : Filter ι} [l.NeBot] {F : ι → X → EReal}
    {f g : X → EReal} (hinf : HasGammaLiminf l F f) {x : X}
    (hpt : Tendsto (fun ν ↦ F ν x) l (𝓝 (g x))) :
    f x ≤ g x :=
  hpt.liminf_eq ▸ hinf.le_liminf_const x

/-- Eventual congruence of `HasGammaLiminf` along `l`. -/
theorem HasGammaLiminf.congr_eventuallyEq {l : Filter ι} {F F' : ι → X → EReal}
    {f f' : X → EReal} (h : HasGammaLiminf l F f) (hF : ∀ᶠ ν in l, F ν = F' ν) (hf : f = f') :
    HasGammaLiminf l F' f' := by
  subst hf
  intro x u hu
  rw [← liminf_congr (hF.mono fun ν hν ↦ congrFun hν (u ν))]
  exact h.le_liminf hu

/-- Eventual congruence of `HasGammaLimsup` along `l`. -/
theorem HasGammaLimsup.congr_eventuallyEq {l : Filter ι} {F F' : ι → X → EReal}
    {f f' : X → EReal} (h : HasGammaLimsup l F f) (hF : ∀ᶠ ν in l, F ν = F' ν) (hf : f = f') :
    HasGammaLimsup l F' f' := by
  subst hf
  intro x
  obtain ⟨u, hu, hle⟩ := h.exists_tendsto_limsup_le x
  refine ⟨u, hu, ?_⟩
  rw [limsup_congr (hF.mono fun ν hν ↦ (congrFun hν (u ν)).symm)]
  exact hle

/-- Eventual congruence of `TendstoGammaFilter` along `l`. -/
theorem TendstoGammaFilter.congr_eventuallyEq {l : Filter ι} {F F' : ι → X → EReal}
    {f f' : X → EReal} (h : TendstoGammaFilter l F f) (hF : ∀ᶠ ν in l, F ν = F' ν)
    (hf : f = f') : TendstoGammaFilter l F' f' :=
  ⟨h.hasGammaLiminf.congr_eventuallyEq hF hf, h.hasGammaLimsup.congr_eventuallyEq hF hf⟩

/-- A constant lower semicontinuous functional `Γ`-converges to itself along every filter `l`. -/
theorem LowerSemicontinuous.tendstoGammaFilter_const {l : Filter ι} {f : X → EReal}
    (hf : LowerSemicontinuous f) : TendstoGammaFilter l (fun _ ↦ f) f :=
  ⟨fun _ _ hu ↦ by rw [le_liminf_iff]; exact fun y hy ↦ hu.eventually (hf _ y hy),
    fun x ↦ ⟨fun _ ↦ x, tendsto_const_nhds,
      limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall fun _ ↦ le_rfl)⟩⟩

/-- Invariance of `HasGammaLiminf` under precomposition by a homeomorphism. -/
theorem Homeomorph.hasGammaLiminf_comp_iff {Y : Type*} [TopologicalSpace Y] (e : Y ≃ₜ X)
    {l : Filter ι} {F : ι → X → EReal} {f : X → EReal} :
    HasGammaLiminf l (fun ν y ↦ F ν (e y)) (f ∘ e) ↔ HasGammaLiminf l F f := by
  refine ⟨fun h x u hu ↦ ?_, fun h y v hv ↦ h ((e.continuous.tendsto y).comp hv)⟩
  simpa only [Function.comp_apply, e.apply_symm_apply] using
    h ((e.symm.continuous.tendsto x).comp hu)

/-- Invariance of `HasGammaLimsup` under precomposition by a homeomorphism. -/
theorem Homeomorph.hasGammaLimsup_comp_iff {Y : Type*} [TopologicalSpace Y] (e : Y ≃ₜ X)
    {l : Filter ι} {F : ι → X → EReal} {f : X → EReal} :
    HasGammaLimsup l (fun ν y ↦ F ν (e y)) (f ∘ e) ↔ HasGammaLimsup l F f := by
  refine ⟨fun h x ↦ ?_, fun h y ↦ ?_⟩
  · obtain ⟨v, hv, hle⟩ := h (e.symm x)
    refine ⟨fun ν ↦ e (v ν), ?_, ?_⟩
    · simpa only [Function.comp_def, e.apply_symm_apply] using
        (e.continuous.tendsto (e.symm x)).comp hv
    · simpa only [Function.comp_apply, e.apply_symm_apply] using hle
  · obtain ⟨u, hu, hle⟩ := h (e y)
    refine ⟨fun ν ↦ e.symm (u ν), ?_, ?_⟩
    · simpa only [Function.comp_def, e.symm_apply_apply] using
        (e.symm.continuous.tendsto (e y)).comp hu
    · simpa only [Function.comp_apply, e.apply_symm_apply] using hle

/-- Invariance of `TendstoGammaFilter` under precomposition by a homeomorphism. -/
theorem Homeomorph.tendstoGammaFilter_comp_iff {Y : Type*} [TopologicalSpace Y] (e : Y ≃ₜ X)
    {l : Filter ι} {F : ι → X → EReal} {f : X → EReal} :
    TendstoGammaFilter l (fun ν y ↦ F ν (e y)) (f ∘ e) ↔ TendstoGammaFilter l F f :=
  and_congr (Homeomorph.hasGammaLiminf_comp_iff e) (Homeomorph.hasGammaLimsup_comp_iff e)

/-- Pulling back `HasGammaLimsup` along a filter-convergent index map `φ : κ → ι`. -/
theorem HasGammaLimsup.comp_tendsto {κ : Type*} {l : Filter ι} {l' : Filter κ}
    {F : ι → X → EReal} {f : X → EReal} (hsup : HasGammaLimsup l F f) {φ : κ → ι}
    (hφ : Tendsto φ l' l) : HasGammaLimsup l' (fun k ↦ F (φ k)) f := fun x ↦ by
  obtain ⟨u, hu, hle⟩ := hsup.exists_tendsto_limsup_le x
  exact ⟨u ∘ φ, hu.comp hφ, (hφ.limsup_comp_le_limsup (u := fun ν ↦ F ν (u ν))).trans hle⟩

/-- Filter-indexed `Γ`-convergence along a proper filter `l` is stable under adding continuously
converging real perturbations `g : ι → X → ℝ`. -/
theorem TendstoGammaFilter.add_tendsto {l : Filter ι} [l.NeBot] {F : ι → X → EReal}
    {f : X → EReal} (h : TendstoGammaFilter l F f) {g : ι → X → ℝ} {g₀ : X → ℝ}
    (hg : ∀ ⦃x : X⦄ ⦃u : ι → X⦄, Tendsto u l (𝓝 x) →
      Tendsto (fun ν ↦ g ν (u ν)) l (𝓝 (g₀ x))) :
    TendstoGammaFilter l (fun ν x ↦ F ν x + g ν x) (fun x ↦ f x + g₀ x) := by
  have hlim {x : X} {u : ι → X} (hu : Tendsto u l (𝓝 x)) :
      Tendsto (fun ν ↦ (g ν (u ν) : EReal)) l (𝓝 (g₀ x : EReal)) :=
    (continuous_coe_real_ereal.tendsto _).comp (hg hu)
  refine ⟨fun x u hu ↦ ?_, fun x ↦ ?_⟩
  · calc f x + g₀ x
        ≤ liminf (fun ν ↦ F ν (u ν)) l + liminf (fun ν ↦ (g ν (u ν) : EReal)) l := by
          rw [(hlim hu).liminf_eq]
          gcongr
          exact h.hasGammaLiminf.le_liminf hu
      _ ≤ liminf (fun ν ↦ F ν (u ν) + g ν (u ν)) l := EReal.le_liminf_add
  · obtain ⟨u, hu, hle⟩ := h.hasGammaLimsup.exists_tendsto_limsup_le x
    refine ⟨u, hu, ?_⟩
    calc limsup (fun ν ↦ F ν (u ν) + g ν (u ν)) l
        ≤ limsup (fun ν ↦ F ν (u ν)) l + limsup (fun ν ↦ (g ν (u ν) : EReal)) l :=
          EReal.limsup_add_le
            (.inr (by rw [(hlim hu).limsup_eq]; exact EReal.coe_ne_top _))
            (.inr (by rw [(hlim hu).limsup_eq]; exact EReal.coe_ne_bot _))
      _ ≤ f x + g₀ x := by
          rw [(hlim hu).limsup_eq]
          gcongr

/-- Filter-indexed `Γ`-convergence along a proper filter `l` is stable under adding a continuous
real-valued functional `g : X → ℝ`. -/
theorem TendstoGammaFilter.add_continuous {l : Filter ι} [l.NeBot] {F : ι → X → EReal}
    {f : X → EReal} (h : TendstoGammaFilter l F f) {g : X → ℝ} (hg : Continuous g) :
    TendstoGammaFilter l (fun ν x ↦ F ν x + g x) (fun x ↦ f x + g x) :=
  h.add_tendsto (g := fun _ ↦ g) fun x _ hu ↦ (hg.tendsto x).comp hu

/-- Upper bound on global infima under `HasGammaLimsup`:
`limsup (fun ν ↦ ⨅ x, F ν x) l ≤ ⨅ x, f x`. -/
theorem HasGammaLimsup.limsup_iInf_le {l : Filter ι} {F : ι → X → EReal} {f : X → EReal}
    (hsup : HasGammaLimsup l F f) :
    limsup (fun ν ↦ ⨅ x, F ν x) l ≤ ⨅ x, f x :=
  le_iInf fun x ↦ by
    obtain ⟨u, -, hle⟩ := hsup.exists_tendsto_limsup_le x
    exact (limsup_le_limsup (Eventually.of_forall fun ν ↦ iInf_le (F ν) (u ν))).trans hle

/-- Lower bound along an asymptotically minimizing family `u → x₀` under `HasGammaLiminf`. -/
theorem HasGammaLiminf.le_liminf_iInf_of_liminf_le {l : Filter ι} {F : ι → X → EReal}
    {f : X → EReal} (hinf : HasGammaLiminf l F f) {x₀ : X} {u : ι → X}
    (hu : Tendsto u l (𝓝 x₀))
    (hmin : liminf (fun ν ↦ F ν (u ν)) l ≤ liminf (fun ν ↦ ⨅ x, F ν x) l) :
    f x₀ ≤ liminf (fun ν ↦ ⨅ x, F ν x) l :=
  (hinf.le_liminf hu).trans hmin

/-- Lower bound on global infima along an eventually minimizing family `u → x₀` under
`HasGammaLiminf`. -/
theorem HasGammaLiminf.iInf_le_liminf_iInf {l : Filter ι} {F : ι → X → EReal} {f : X → EReal}
    (hinf : HasGammaLiminf l F f) {x₀ : X} {u : ι → X} (hu : Tendsto u l (𝓝 x₀))
    (hmin : ∀ᶠ ν in l, F ν (u ν) ≤ ⨅ x, F ν x) :
    (⨅ x, f x) ≤ liminf (fun ν ↦ ⨅ x, F ν x) l :=
  (iInf_le f x₀).trans (hinf.le_liminf_iInf_of_liminf_le hu (liminf_le_liminf hmin))

/-- Fundamental variational theorem of filter-indexed `Γ`-convergence (minimum value): if `F`
`Γ`-converges to `f` along a proper filter `l` and `u → x₀` eventually minimizes `F ν`, then
`f x₀ = ⨅ x, f x`. -/
theorem TendstoGammaFilter.eq_iInf_of_tendsto {l : Filter ι} [l.NeBot] {F : ι → X → EReal}
    {f : X → EReal} (h : TendstoGammaFilter l F f) {x₀ : X} {u : ι → X}
    (hu : Tendsto u l (𝓝 x₀)) (hmin : ∀ᶠ ν in l, F ν (u ν) ≤ ⨅ x, F ν x) :
    f x₀ = ⨅ x, f x :=
  le_antisymm
    ((h.hasGammaLiminf.le_liminf_iInf_of_liminf_le hu (liminf_le_liminf hmin)).trans
      (le_trans liminf_le_limsup h.hasGammaLimsup.limsup_iInf_le))
    (iInf_le f x₀)

/-- Fundamental variational theorem of filter-indexed `Γ`-convergence (minimizer optimality): if `F`
`Γ`-converges to `f` along a proper filter `l` and `u → x₀` eventually minimizes `F ν`, then `x₀`
is a global minimizer of `f` on `Set.univ`. -/
theorem TendstoGammaFilter.isMinOn_univ_of_tendsto {l : Filter ι} [l.NeBot] {F : ι → X → EReal}
    {f : X → EReal} (h : TendstoGammaFilter l F f) {x₀ : X} {u : ι → X}
    (hu : Tendsto u l (𝓝 x₀)) (hmin : ∀ᶠ ν in l, F ν (u ν) ≤ ⨅ x, F ν x) :
    IsMinOn f univ x₀ := fun x _ ↦
  (h.eq_iInf_of_tendsto hu hmin).trans_le (iInf_le f x)

/-- Fundamental variational theorem of filter-indexed `Γ`-convergence (convergence of infima): if
`F` `Γ`-converges to `f` along a filter `l` and `u → x₀` eventually minimizes `F ν`, then
`⨅ x, F ν x` converges to `⨅ x, f x` along `l`. -/
theorem TendstoGammaFilter.tendsto_iInf_of_tendsto {l : Filter ι} {F : ι → X → EReal}
    {f : X → EReal} (h : TendstoGammaFilter l F f) {x₀ : X} {u : ι → X}
    (hu : Tendsto u l (𝓝 x₀)) (hmin : ∀ᶠ ν in l, F ν (u ν) ≤ ⨅ x, F ν x) :
    Tendsto (fun ν ↦ ⨅ x, F ν x) l (𝓝 (⨅ x, f x)) :=
  tendsto_of_le_liminf_of_limsup_le
    (h.hasGammaLiminf.iInf_le_liminf_iInf hu hmin)
    h.hasGammaLimsup.limsup_iInf_le

/-- Fundamental variational theorem of filter-indexed `Γ`-convergence (convergence of energies): if
`F` `Γ`-converges to `f` along a proper filter `l` and `u → x₀` eventually minimizes `F ν`, then
`F ν (u ν)` converges to `f x₀` along `l`. -/
theorem TendstoGammaFilter.tendsto_apply_of_tendsto {l : Filter ι} [l.NeBot] {F : ι → X → EReal}
    {f : X → EReal} (h : TendstoGammaFilter l F f) {x₀ : X} {u : ι → X}
    (hu : Tendsto u l (𝓝 x₀)) (hmin : ∀ᶠ ν in l, F ν (u ν) ≤ ⨅ x, F ν x) :
    Tendsto (fun ν ↦ F ν (u ν)) l (𝓝 (f x₀)) :=
  h.hasGammaLiminf.tendsto_apply_of_limsup_le hu <|
    (limsup_le_limsup hmin).trans <|
      h.hasGammaLimsup.limsup_iInf_le.trans_eq (h.eq_iInf_of_tendsto hu hmin).symm

/-- Any sequence `ε_n → 0⁺` in `ℝ` admits a strictly decreasing subsequence. -/
theorem exists_strictAnti_subseq_of_tendsto_nhdsGT_zero {ε_n : ℕ → ℝ}
    (hε : Tendsto ε_n atTop (𝓝[>] (0 : ℝ))) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ StrictAnti (ε_n ∘ φ) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hε.eventually self_mem_nhdsWithin)
  obtain ⟨ψ, hψ, hinv⟩ := strictMono_subseq_of_tendsto_atTop
    ((tendsto_inv_nhdsGT_zero.comp hε).comp (tendsto_add_atTop_nat N))
  exact ⟨fun n ↦ ψ n + N, fun _ _ h ↦ Nat.add_lt_add_right (hψ h) N, fun _ _ h ↦
    (inv_lt_inv₀ (hN _ (Nat.le_add_left _ _)) (hN _ (Nat.le_add_left _ _))).1 (hinv h)⟩

/-- Sequential pullback of `HasGammaLiminf (𝓝[>] 0)` along a strictly decreasing sequence
`ε_n → 0⁺`. -/
theorem HasGammaLiminf.le_liminf_seq_of_strictAnti {H : ℝ → X → EReal} {G₀ : X → EReal}
    (hinf : HasGammaLiminf (𝓝[>] (0 : ℝ)) H G₀) {ε_n : ℕ → ℝ} (hanti : StrictAnti ε_n)
    (hε_lim : Tendsto ε_n atTop (𝓝[>] (0 : ℝ))) {x : X} {u_n : ℕ → X}
    (hu : Tendsto u_n atTop (𝓝 x)) :
    G₀ x ≤ liminf (fun n ↦ H (ε_n n) (u_n n)) atTop := by
  classical
  let u_ε : ℝ → X := fun ε ↦ if h : ∃ n, ε_n n = ε then u_n (Classical.choose h) else x
  have hu_ε : Tendsto u_ε (𝓝[>] (0 : ℝ)) (𝓝 x) := by
    rw [tendsto_nhds]
    intro U hU hxU
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hu.eventually (hU.mem_nhds hxU))
    have hpos : 0 < ε_n N := by
      obtain ⟨M, hM⟩ := eventually_atTop.1 (hε_lim.eventually self_mem_nhdsWithin)
      rcases le_or_gt M N with hMN | hNM
      · exact hM N hMN
      · exact (hM M le_rfl).trans (hanti hNM)
    filter_upwards [Ioo_mem_nhdsGT hpos] with ε hε
    rw [Set.mem_preimage]
    dsimp only [u_ε]
    split_ifs with hex
    · refine hN _ (le_of_lt ?_)
      by_contra! hle
      exact hε.2.not_ge ((hanti.antitone hle).trans_eq (Classical.choose_spec hex))
    · exact hxU
  have hu_eq : ∀ n, u_ε (ε_n n) = u_n n := fun n ↦ by
    have hex : ∃ k, ε_n k = ε_n n := ⟨n, rfl⟩
    simp only [u_ε, hex, ↓reduceDIte]
    exact congrArg u_n (hanti.injective (Classical.choose_spec hex))
  exact (hinf.le_liminf hu_ε).trans <|
    (hε_lim.liminf_le_liminf_comp (u := fun ε ↦ H ε (u_ε ε))).trans_eq <|
      congrArg (liminf · atTop) (funext fun n ↦ by simp only [Function.comp_apply, hu_eq])

end FilterGammaTheory

/-! ### Moving-well counterexample and nontriviality witnesses -/

section MovingWellAndWitnesses

/-- One-dimensional moving-well family `movingWellFamily ν x` equal to `0` at the moving point
`x = ν` for `0 < ν` and `1` elsewhere, separating `Γ`-convergence from pointwise convergence along
`𝓝[>] (0 : ℝ)`. -/
def movingWellFamily (ν x : ℝ) : EReal :=
  if 0 < ν ∧ x = ν then 0 else 1

/-- Definitional formula for `PaperLib.Analysis.CalculusOfVariations.movingWellFamily`. -/
theorem movingWellFamily_def :
    movingWellFamily = fun ν x : ℝ ↦ if 0 < ν ∧ x = ν then (0 : EReal) else 1 := by
  rfl

/-- Pointwise evaluation of `PaperLib.Analysis.CalculusOfVariations.movingWellFamily`. -/
@[simp, grind =]
theorem movingWellFamily_apply (ν x : ℝ) :
    movingWellFamily ν x = if 0 < ν ∧ x = ν then 0 else 1 := by
  rfl

/-- For every fixed `x : ℝ`, `movingWellFamily ν x = 1` eventually along `𝓝[>] (0 : ℝ)`. -/
theorem eventuallyEq_movingWellFamily_pointwise (x : ℝ) :
    (fun ν : ℝ ↦ movingWellFamily ν x) =ᶠ[𝓝[>] (0 : ℝ)] fun _ ↦ (1 : EReal) := by
  rcases le_or_gt x 0 with hx | hx
  · filter_upwards [self_mem_nhdsWithin] with ν hν
    simp [ne_of_lt (hx.trans_lt hν)]
  · filter_upwards [Ioo_mem_nhdsGT hx] with ν hν
    simp [(ne_of_lt hν.2).symm]

/-- Pointwise on `ℝ`, `movingWellFamily ν x` converges to `1` as `ν → 0⁺`. -/
theorem tendsto_movingWellFamily_pointwise (x : ℝ) :
    Tendsto (fun ν ↦ movingWellFamily ν x) (𝓝[>] (0 : ℝ)) (𝓝 1) :=
  tendsto_const_nhds.congr' (eventuallyEq_movingWellFamily_pointwise x).symm

private lemma movingWellFamily_nonneg (ν x : ℝ) : (0 : EReal) ≤ movingWellFamily ν x := by
  rw [movingWellFamily_apply]
  split_ifs <;> norm_num

/-- Along `𝓝[>] (0 : ℝ)`, `movingWellFamily` `Γ`-converges to `fun x ↦ if x = 0 then 0 else 1`
(recovered at `x = 0` by the diagonal family `u ν = ν`). -/
theorem tendstoGammaFilter_movingWellFamily :
    TendstoGammaFilter (𝓝[>] (0 : ℝ)) movingWellFamily (fun x ↦ if x = 0 then 0 else 1) := by
  refine ⟨fun x u hu ↦ ?_, fun x ↦ ?_⟩
  · dsimp only
    split_ifs with hx0
    · exact le_liminf_of_le (by isBoundedDefault)
        (Eventually.of_forall fun ν ↦ movingWellFamily_nonneg ν (u ν))
    · have hdiff : Tendsto (fun ν : ℝ ↦ u ν - ν) (𝓝[>] (0 : ℝ)) (𝓝 x) := by
        simpa only [sub_zero, id_eq] using hu.sub (tendsto_id.mono_left nhdsWithin_le_nhds)
      have hev : (fun ν ↦ movingWellFamily ν (u ν)) =ᶠ[𝓝[>] (0 : ℝ)] fun _ ↦ (1 : EReal) := by
        filter_upwards [hdiff.eventually_ne hx0] with ν hν
        simp [sub_ne_zero.1 hν]
      rw [liminf_congr hev, liminf_const]
  · by_cases hx0 : x = 0
    · subst hx0
      refine ⟨id, tendsto_id.mono_left nhdsWithin_le_nhds, ?_⟩
      have hev : (fun ν : ℝ ↦ movingWellFamily ν ν) =ᶠ[𝓝[>] (0 : ℝ)] fun _ ↦ (0 : EReal) := by
        filter_upwards [self_mem_nhdsWithin] with ν (hν : 0 < ν)
        simp [hν]
      rw [Function.id_def, limsup_congr hev, limsup_const]
      simp
    · refine ⟨fun _ ↦ x, tendsto_const_nhds, ?_⟩
      rw [limsup_congr (eventuallyEq_movingWellFamily_pointwise x), limsup_const]
      simp [hx0]

/-- Despite converging pointwise to `1`, `movingWellFamily` does not `Γ`-converge to `1` along
`𝓝[>] (0 : ℝ)`. -/
theorem not_tendstoGammaFilter_movingWellFamily_const_one :
    ¬ TendstoGammaFilter (𝓝[>] (0 : ℝ)) movingWellFamily (fun _ ↦ 1) := fun h ↦ by
  have hEq := congrFun (tendstoGammaFilter_movingWellFamily.unique h) 0
  norm_num at hEq

private lemma iInf_movingWellGammaLimit :
    (⨅ x : ℝ, if x = 0 then (0 : EReal) else 1) = 0 :=
  le_antisymm ((iInf_le (fun x : ℝ ↦ if x = 0 then (0 : EReal) else 1) 0).trans_eq (by simp))
    (le_iInf fun x ↦ by split_ifs <;> norm_num)

/-- Global infima of `movingWellFamily ν` equal `0` for `ν > 0` and converge to `0` as `ν → 0⁺`. -/
theorem tendsto_iInf_movingWellFamily :
    Tendsto (fun ν ↦ ⨅ x, movingWellFamily ν x) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hmin : ∀ᶠ ν in 𝓝[>] (0 : ℝ), movingWellFamily ν ν ≤ ⨅ x, movingWellFamily ν x := by
    filter_upwards [self_mem_nhdsWithin] with ν (hν : 0 < ν)
    refine le_iInf fun x ↦ ?_
    simpa only [movingWellFamily_apply, hν, and_self, ↓reduceIte] using
      movingWellFamily_nonneg ν x
  have hlim := tendstoGammaFilter_movingWellFamily.tendsto_iInf_of_tendsto
    (tendsto_id.mono_left nhdsWithin_le_nhds) hmin
  rwa [iInf_movingWellGammaLimit] at hlim

/-- Strict infimum gap between the `Γ`-limit (`0`) and the pointwise limit (`1`) of
`movingWellFamily`. -/
theorem iInf_movingWellGammaLimit_lt_one :
    (⨅ x : ℝ, if x = 0 then (0 : EReal) else 1) < ⨅ _ : ℝ, (1 : EReal) := by
  rw [iInf_movingWellGammaLimit, iInf_const]
  exact zero_lt_one

/-- Positive and negative witnesses for `HasGammaLiminf`, `HasGammaLimsup`, and
`TendstoGammaFilter` on any nontrivial topological space `X` along a proper filter `l`. -/
theorem exists_tendstoGammaFilter_and_not {ι : Type*} (X : Type*) [TopologicalSpace X]
    [Nontrivial X] (l : Filter ι) [l.NeBot] :
    (∃ (F : ι → X → EReal) (f : X → EReal), TendstoGammaFilter l F f) ∧
      (∃ (F : ι → X → EReal) (f : X → EReal), ¬ HasGammaLiminf l F f) ∧
      (∃ (F : ι → X → EReal) (f : X → EReal), ¬ HasGammaLimsup l F f) ∧
      (∃ (F : ι → X → EReal) (f : X → EReal), ¬ TendstoGammaFilter l F f) := by
  obtain ⟨x₀, _⟩ := exists_pair_ne X
  refine ⟨⟨fun _ _ ↦ 0, fun _ ↦ 0,
      LowerSemicontinuous.tendstoGammaFilter_const continuous_const.lowerSemicontinuous⟩,
    ⟨fun _ _ ↦ 0, fun _ ↦ 1, fun h ↦ not_le_of_gt zero_lt_one <| by
      simpa only [liminf_const] using h.le_liminf_const x₀⟩,
    ⟨fun _ _ ↦ 1, fun _ ↦ 0, fun h ↦ by
      obtain ⟨_, -, hle⟩ := h.exists_tendsto_limsup_le x₀
      exact not_le_of_gt zero_lt_one (by simpa only [limsup_const] using hle)⟩,
    ⟨fun _ _ ↦ 0, fun _ ↦ 1, fun h ↦ not_le_of_gt zero_lt_one <| by
      simpa only [liminf_const] using h.hasGammaLiminf.le_liminf_const x₀⟩⟩

end MovingWellAndWitnesses

end PaperLib.Analysis.CalculusOfVariations
