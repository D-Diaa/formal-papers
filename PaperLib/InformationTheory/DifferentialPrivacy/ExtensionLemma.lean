module

public import PaperLib.InformationTheory.DifferentialPrivacy.GroupPrivacy

import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The Extension Lemma for Pure Differential Privacy

This module formalizes the Borgs–Chayes–Smith–Zadik Extension Lemma for pure differential privacy
on arbitrary metric or distance-equipped domains, together with the clipped absolute-value triangle
inequality and Radon–Nikodym density characterization used in private mechanism design.

## Main declarations

- `InformationTheory.min_abs_triangle`: subadditivity of the clipped metric
  $x \mapsto \min(a|x|, b)$ for $a, b \ge 0$.
- `InformationTheory.IsPureDPOn`, `InformationTheory.isPureDPOn_def`,
  `InformationTheory.isPureDPOn_iff`, `InformationTheory.IsPureDPOn.mono`,
  `InformationTheory.isPureDPOn_univ_hamming_iff`: pure $\varepsilon$-differential privacy on a
  restricted subset $H \subseteq D$ with respect to an arbitrary distance function $d$.
- `InformationTheory.isPureDPOn_withDensity_iff`: density-ratio characterization of
  `IsPureDPOn` for measures presented via densities against a $\sigma$-finite reference measure.
- `InformationTheory.borgs_extension_lemma`, `InformationTheory.borgs_extension_lemma_hamming`:
  extending a pure $\varepsilon$-differentially private probability-measure rule on a nonempty
  bounded subset $H \subseteq D$ (or arbitrary nonempty $H \subseteq \mathrm{Fin}\,n \to Z$) to
  a globally $(2\varepsilon)$-differentially private probability-measure rule agreeing identically
  with the original rule on $H$.
- `InformationTheory.exists_borgs_extension_witness`,
  `InformationTheory.not_exists_eps_extension_hamming`: concrete non-vacuity and factor-$2$
  sharpness witnesses on $\mathrm{Fin}\,4 \to \mathrm{Bool}$.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace InformationTheory

/-! ### Clipped absolute-value metric triangle inequality -/

section MinAbsTriangle

/-- The clipped metric $x \mapsto \min(a|x|, b)$ satisfies the triangle inequality for all
$a, b \ge 0$. -/
theorem min_abs_triangle {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (x y : ℝ) :
    min (a * |x + y|) b ≤ min (a * |x|) b + min (a * |y|) b := by
  have hx0 : 0 ≤ min (a * |x|) b := le_min (mul_nonneg ha (abs_nonneg x)) hb
  have hy0 : 0 ≤ min (a * |y|) b := le_min (mul_nonneg ha (abs_nonneg y)) hb
  rcases le_total (a * |x|) b with hx | hx
  · rcases le_total (a * |y|) b with hy | hy
    · rw [min_eq_left hx, min_eq_left hy]
      refine (min_le_left _ _).trans ?_
      calc
        a * |x + y| ≤ a * (|x| + |y|) := mul_le_mul_of_nonneg_left (abs_add_le x y) ha
        _ = a * |x| + a * |y| := by ring
    · rw [min_eq_right hy]
      exact (min_le_right _ _).trans (le_add_of_nonneg_left hx0)
  · rw [min_eq_right hx]
    exact (min_le_right _ _).trans (le_add_of_nonneg_right hy0)

end MinAbsTriangle

/-! ### Restricted pure differential privacy and density characterization -/

section PureDPOn

variable {D Y : Type*} [MeasurableSpace Y]

/-- Pure $\varepsilon$-differential privacy of a measure-valued rule $A : D \to \mathrm{Measure}\,Y$
restricted to $H \subseteq D$ with respect to a distance function $d : D \to D \to \mathbb{R}$. -/
@[expose] def IsPureDPOn (d : D → D → ℝ) (H : Set D) (A : D → Measure Y) (ε : ℝ) : Prop :=
  ∀ X ∈ H, ∀ X' ∈ H, IsApproxIndistinguishable (ε * d X X') 0 (A X) (A X')

/-- Unfolding formula for `InformationTheory.IsPureDPOn`. -/
lemma isPureDPOn_def (d : D → D → ℝ) (H : Set D) (A : D → Measure Y) (ε : ℝ) :
    IsPureDPOn d H A ε =
      (∀ X ∈ H, ∀ X' ∈ H, IsApproxIndistinguishable (ε * d X X') 0 (A X) (A X')) :=
  rfl

/-- Characterization of `InformationTheory.IsPureDPOn`. -/
@[simp, grind =]
lemma isPureDPOn_iff (d : D → D → ℝ) (H : Set D) (A : D → Measure Y) (ε : ℝ) :
    IsPureDPOn d H A ε ↔
      ∀ X ∈ H, ∀ X' ∈ H, IsApproxIndistinguishable (ε * d X X') 0 (A X) (A X') :=
  Iff.rfl

/-- Monotonicity of `InformationTheory.IsPureDPOn` in the domain $H$ and privacy parameter
$\varepsilon$, assuming $d$ is nonnegative on $H$. -/
lemma IsPureDPOn.mono {d : D → D → ℝ} {H₁ H₂ : Set D} {A : D → Measure Y} {ε₁ ε₂ : ℝ}
    (hA : IsPureDPOn d H₂ A ε₁) (hH : H₁ ⊆ H₂) (hε : ε₁ ≤ ε₂)
    (hd : ∀ X ∈ H₁, ∀ X' ∈ H₁, 0 ≤ d X X') :
    IsPureDPOn d H₁ A ε₂ := by
  intro X hX X' hX'
  exact (hA X (hH hX) X' (hH hX')).mono
    (mul_le_mul_of_nonneg_right hε (hd X hX X' hX')) le_rfl

/-- Equivalence between `InformationTheory.IsPureDPOn` over `Set.univ` under Hamming distance and
global pure differential privacy `InformationTheory.IsDifferentiallyPrivate A ε 0` for finite
measure rules when $\varepsilon \ge 0$. -/
theorem isPureDPOn_univ_hamming_iff {Z : Type*} [DecidableEq Z] {n : ℕ}
    {A : (Fin n → Z) → Measure Y} [∀ X, IsFiniteMeasure (A X)] {ε : ℝ} (hε : 0 ≤ ε) :
    IsPureDPOn (fun X X' : Fin n → Z ↦ (hammingDist X X' : ℝ)) Set.univ A ε ↔
      IsDifferentiallyPrivate A ε 0 := by
  rw [isPureDPOn_iff, isDifferentiallyPrivate_iff]
  constructor
  · intro h X X' hAdj
    have hhd : (hammingDist X X' : ℝ) ≤ 1 := by
      exact_mod_cast hammingDist_le_one_of_adjacentDatasets hAdj
    exact (h X trivial X' trivial).mono (by nlinarith) le_rfl
  · intro h X _ X' _
    have hDP : IsDifferentiallyPrivate A ε 0 := (isDifferentiallyPrivate_iff A ε 0).mpr h
    simpa [mul_comm] using hDP.isApproxIndistinguishable_hammingDist_zero X X'

/-- Density characterization of restricted pure $\varepsilon$-differential privacy against a
$\sigma$-finite reference measure $\nu$ (Lemma 4.1 of Borgs–Chayes–Smith–Zadik). -/
theorem isPureDPOn_withDensity_iff {d : D → D → ℝ} (hd_symm : ∀ X X', d X X' = d X' X)
    {H : Set D} {ν : Measure Y} [SigmaFinite ν] {f : D → Y → ℝ}
    (hf_meas : ∀ X ∈ H, Measurable (f X)) (hf_nn : ∀ X ∈ H, ∀ y, 0 ≤ f X y)
    (hf_fin : ∀ X ∈ H, IsFiniteMeasure (ν.withDensity fun y ↦ ENNReal.ofReal (f X y)))
    (ε : ℝ) :
    IsPureDPOn d H (fun X ↦ ν.withDensity fun y ↦ ENNReal.ofReal (f X y)) ε ↔
      ∀ X ∈ H, ∀ X' ∈ H, ∀ᵐ y ∂ν, f X y ≤ Real.exp (ε * d X X') * f X' y := by
  constructor
  · intro hDP X hX X' hX'
    have hInd := hDP X hX X' hX'
    have hle := hInd.le_smul
    have hsmul : ENNReal.ofReal (Real.exp (ε * d X X')) •
        ν.withDensity (fun y ↦ ENNReal.ofReal (f X' y)) =
        ν.withDensity (fun y ↦ ENNReal.ofReal (Real.exp (ε * d X X') * f X' y)) := by
      rw [← withDensity_smul _ ((hf_meas X' hX').ennreal_ofReal)]
      refine withDensity_congr_ae (ae_of_all ν fun y ↦ ?_)
      simp [ENNReal.ofReal_mul (Real.exp_nonneg _)]
    rw [hsmul] at hle
    have hae : (fun y ↦ ENNReal.ofReal (f X y)) ≤ᵐ[ν]
        fun y ↦ ENNReal.ofReal (Real.exp (ε * d X X') * f X' y) := by
      refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite (hf_meas X hX).ennreal_ofReal
        fun s hs _ ↦ ?_
      have h1 := hle s
      rwa [withDensity_apply _ hs, withDensity_apply _ hs] at h1
    filter_upwards [hae] with y hy
    have hpos : 0 ≤ Real.exp (ε * d X X') * f X' y :=
      mul_nonneg (Real.exp_nonneg _) (hf_nn X' hX' y)
    exact (ENNReal.ofReal_le_ofReal_iff hpos).mp hy
  · intro hae X hX X' hX'
    have _ : IsFiniteMeasure (ν.withDensity fun y ↦ ENNReal.ofReal (f X y)) := hf_fin X hX
    have _ : IsFiniteMeasure (ν.withDensity fun y ↦ ENNReal.ofReal (f X' y)) := hf_fin X' hX'
    rw [isApproxIndistinguishable_iff_forall]
    intro E hE
    have hpair (A B : D) (hA : A ∈ H) (hB : B ∈ H) :
        (ν.withDensity fun y ↦ ENNReal.ofReal (f A y)).real E ≤
          Real.exp (ε * d A B) * (ν.withDensity fun y ↦ ENNReal.ofReal (f B y)).real E := by
      have _ : IsFiniteMeasure (ν.withDensity fun y ↦ ENNReal.ofReal (f A y)) := hf_fin A hA
      have _ : IsFiniteMeasure (ν.withDensity fun y ↦ ENNReal.ofReal (f B y)) := hf_fin B hB
      have hle_lint : ∫⁻ y in E, ENNReal.ofReal (f A y) ∂ν ≤
          ENNReal.ofReal (Real.exp (ε * d A B)) * ∫⁻ y in E, ENNReal.ofReal (f B y) ∂ν := by
        rw [← lintegral_const_mul _ (hf_meas B hB).ennreal_ofReal]
        refine setLIntegral_mono_ae
          (measurable_const.mul (hf_meas B hB).ennreal_ofReal).aemeasurable ?_
        filter_upwards [hae A hA B hB] with y hy _
        rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
        exact ENNReal.ofReal_le_ofReal hy
      have hmeas_eq : ∀ C (hC : C ∈ H),
          ENNReal.ofReal ((ν.withDensity fun y ↦ ENNReal.ofReal (f C y)).real E) =
            ∫⁻ y in E, ENNReal.ofReal (f C y) ∂ν := by
        intro C hC
        have _ : IsFiniteMeasure (ν.withDensity fun y ↦ ENNReal.ofReal (f C y)) := hf_fin C hC
        rw [ofReal_measureReal, withDensity_apply _ hE]
      rw [← hmeas_eq A hA, ← hmeas_eq B hB, ← ENNReal.ofReal_mul (Real.exp_nonneg _)] at hle_lint
      exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.exp_nonneg _)
        measureReal_nonneg)).mp hle_lint
    rw [approxIndistinguishableReal_iff, add_zero, add_zero]
    refine ⟨hpair X X' hX hX', ?_⟩
    rw [hd_symm X X']
    exact hpair X' X hX' hX

end PureDPOn

/-! ### Construction and proof of the Borgs–Chayes–Smith–Zadik Extension Lemma -/

section ExtensionLemma

variable {D Y : Type*} [MeasurableSpace Y]

private lemma ae_ofReal_rnDeriv_eq_of_isPureDPOn
    {d : D → D → ℝ} {H : Set D} {A₀ : D → Measure Y} {ε M₀ : ℝ}
    (hprob : ∀ X ∈ H, IsProbabilityMeasure (A₀ X))
    (hd_bdd : ∀ x ∈ H, ∀ y ∈ H, d x y ≤ M₀) (hε : 0 ≤ ε) (hDP : IsPureDPOn d H A₀ ε)
    {X₀ : D} (hX₀ : X₀ ∈ H) {X' : D} (hX' : X' ∈ H) :
    let ν := A₀ X₀
    let g := fun y ↦
      max (Real.exp (-ε * M₀)) (min (((A₀ X').rnDeriv ν y).toReal) (Real.exp (ε * M₀)))
    (Measurable g) ∧ (∀ y, g y ∈ Set.Icc (Real.exp (-ε * M₀)) (Real.exp (ε * M₀))) ∧
      ν.withDensity (fun y ↦ ENNReal.ofReal (g y)) = A₀ X' := by
  intro ν g
  have _ : IsProbabilityMeasure ν := hprob X₀ hX₀
  have _ : IsProbabilityMeasure (A₀ X') := hprob X' hX'
  have hInd := hDP X' hX' X₀ hX₀
  have hM₀_ge : d X' X₀ ≤ M₀ := hd_bdd X' hX' X₀ hX₀
  have hM₀_nonneg : 0 ≤ ε * M₀ := by
    have h00 : 0 ≤ ε * d X' X₀ := hInd.nonneg_of_zero
    rcases eq_or_lt_of_le hε with rfl | hε_pos
    · simp
    · have : 0 ≤ d X' X₀ := nonneg_of_mul_nonneg_right h00 hε_pos
      exact mul_nonneg hε (this.trans hM₀_ge)
  have hmeas_g : Measurable g :=
    measurable_const.max
      ((Measure.measurable_rnDeriv (A₀ X') ν).ennreal_toReal.min measurable_const)
  have hbnd_g : ∀ y, g y ∈ Set.Icc (Real.exp (-ε * M₀)) (Real.exp (ε * M₀)) := by
    intro y
    refine ⟨le_max_left _ _, max_le ?_ (min_le_right _ _)⟩
    exact Real.exp_le_exp.mpr (by linarith)
  have hae_rn : ∀ᵐ y ∂ν, g y = ((A₀ X').rnDeriv ν y).toReal := by
    have hlow_high := hInd.symm.absolutelyContinuous hInd.ae_toReal_rnDeriv_mem_Icc
    filter_upwards [hlow_high] with y ⟨hlo, hhi⟩
    have hlo' : Real.exp (-(ε * M₀)) ≤ ((A₀ X').rnDeriv ν y).toReal :=
      (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hM₀_ge hε))).trans hlo
    have hhi' : ((A₀ X').rnDeriv ν y).toReal ≤ Real.exp (ε * M₀) :=
      hhi.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hM₀_ge hε))
    simp only [g, neg_mul, min_eq_left hhi', max_eq_right hlo']
  have hdens_eq : ν.withDensity (fun y ↦ ENNReal.ofReal (g y)) =
      ν.withDensity ((A₀ X').rnDeriv ν) := by
    refine withDensity_congr_ae ?_
    have hlt_top : ∀ᵐ y ∂ν, (A₀ X').rnDeriv ν y ≠ ⊤ :=
      Measure.rnDeriv_lt_top (A₀ X') ν |>.mono fun _ h ↦ h.ne
    filter_upwards [hae_rn, hlt_top] with y hy htop
    rw [hy, ENNReal.ofReal_toReal htop]
  rw [hdens_eq, Measure.withDensity_rnDeriv_eq _ _ hInd.absolutelyContinuous]
  exact ⟨hmeas_g, hbnd_g, rfl⟩

/-- Finite pointwise infimum over a nonempty `Finset D` of candidate densities for input `X`. -/
private noncomputable def extFinMin (d : D → D → ℝ) (ε : ℝ) (g : D → Y → ℝ) (X : D)
    (F : Finset D) (hF : F.Nonempty) (y : Y) : ℝ :=
  F.inf' hF (fun x' ↦ Real.exp (ε * d X x') * g x' y)

private lemma measurable_extFinMin {d : D → D → ℝ} {ε : ℝ} {g : D → Y → ℝ}
    (hg : ∀ x', Measurable (g x')) (X : D) (F : Finset D) (hF : F.Nonempty) :
    Measurable (extFinMin d ε g X F hF) := by
  classical
  induction F using Finset.induction with
  | empty => exact absurd hF Finset.not_nonempty_empty
  | @insert a s ha ih =>
    by_cases hs : s.Nonempty
    · have hfn : extFinMin d ε g X (insert a s) hF =
          fun y ↦ min (Real.exp (ε * d X a) * g a y) (extFinMin d ε g X s hs y) := by
        ext y
        simp [extFinMin, Finset.inf'_insert, hs]
      rw [hfn]
      exact (measurable_const.mul (hg a)).min (ih hs)
    · rw [Finset.not_nonempty_iff_eq_empty] at hs
      subst hs
      have hfn : extFinMin d ε g X (insert a ∅) hF = fun y ↦ Real.exp (ε * d X a) * g a y := by
        ext y
        simp [extFinMin]
      rw [hfn]
      exact measurable_const.mul (hg a)

omit [MeasurableSpace Y] in
private lemma extFinMin_mono {d : D → D → ℝ} {ε : ℝ} {g : D → Y → ℝ}
    (X : D) {F₁ F₂ : Finset D} (h1 : F₁.Nonempty) (h2 : F₂.Nonempty) (hsub : F₁ ⊆ F₂) (y : Y) :
    extFinMin d ε g X F₂ h2 y ≤ extFinMin d ε g X F₁ h1 y :=
  Finset.le_inf' _ _ fun _ ha ↦ Finset.inf'_le _ (hsub ha)

omit [MeasurableSpace Y] in
private lemma extFinMin_bounds {d : D → D → ℝ} (hd_nonneg : ∀ x y, 0 ≤ d x y)
    (hd_tri : ∀ x y z, d x z ≤ d x y + d y z) {H : Set D} {ε M₀ : ℝ} (hε : 0 ≤ ε)
    {g : D → Y → ℝ}
    (hg_bnd : ∀ x' ∈ H, ∀ y, g x' y ∈ Set.Icc (Real.exp (-ε * M₀)) (Real.exp (ε * M₀)))
    (hd_bdd : ∀ x ∈ H, ∀ y ∈ H, d x y ≤ M₀)
    {X₀ : D} (hX₀ : X₀ ∈ H) (X : D) {F : Finset D} (hF : F.Nonempty) (hFH : ∀ x ∈ F, x ∈ H)
    (y : Y) :
    Real.exp (-ε * M₀) ≤ extFinMin d ε g X F hF y ∧
      extFinMin d ε g X F hF y ≤ Real.exp (ε * (d X X₀ + 2 * M₀)) := by
  constructor
  · rw [extFinMin]
    refine Finset.le_inf' _ _ fun x' hx' ↦ ?_
    have h1 : 1 ≤ Real.exp (ε * d X x') := Real.one_le_exp (mul_nonneg hε (hd_nonneg X x'))
    have h2 : Real.exp (-ε * M₀) ≤ g x' y := (hg_bnd x' (hFH x' hx') y).1
    calc
      Real.exp (-ε * M₀) = 1 * Real.exp (-ε * M₀) := (one_mul _).symm
      _ ≤ Real.exp (ε * d X x') * g x' y :=
        mul_le_mul h1 h2 (Real.exp_pos _).le (Real.exp_nonneg _)
  · obtain ⟨x', hx'⟩ := hF
    refine (Finset.inf'_le _ hx').trans ?_
    have hdx : d X x' ≤ d X X₀ + M₀ :=
      (hd_tri X X₀ x').trans (add_le_add le_rfl (hd_bdd X₀ hX₀ x' (hFH x' hx')))
    have hexp : Real.exp (ε * d X x') ≤ Real.exp (ε * (d X X₀ + M₀)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hdx hε)
    have hg : g x' y ≤ Real.exp (ε * M₀) := (hg_bnd x' (hFH x' hx') y).2
    calc
      Real.exp (ε * d X x') * g x' y
          ≤ Real.exp (ε * (d X X₀ + M₀)) * Real.exp (ε * M₀) :=
        mul_le_mul hexp hg (le_trans (Real.exp_pos _).le (hg_bnd x' (hFH x' hx') y).1)
          (Real.exp_nonneg _)
      _ = Real.exp (ε * (d X X₀ + 2 * M₀)) := by rw [← Real.exp_add]; ring_nf

private lemma exists_minimizing_seq {d : D → D → ℝ} (hd_nonneg : ∀ x y, 0 ≤ d x y)
    (hd_tri : ∀ x y z, d x z ≤ d x y + d y z) {H : Set D} {ν : Measure Y}
    [IsProbabilityMeasure ν] {ε M₀ : ℝ} (hε : 0 ≤ ε) {g : D → Y → ℝ}
    (hg_meas : ∀ x', Measurable (g x'))
    (hg_bnd : ∀ x' ∈ H, ∀ y, g x' y ∈ Set.Icc (Real.exp (-ε * M₀)) (Real.exp (ε * M₀)))
    (hd_bdd : ∀ x ∈ H, ∀ y ∈ H, d x y ≤ M₀) {X₀ : D} (hX₀ : X₀ ∈ H) (X : D) :
    ∃ (F : ℕ → Finset D) (hF : ∀ k, (F k).Nonempty) (m : Y → ℝ≥0∞),
      (∀ k, ∀ x ∈ F k, x ∈ H) ∧
      Measurable m ∧
      (∀ y, m y = ⨅ k : ℕ, ENNReal.ofReal (extFinMin d ε g X (F k) (hF k) y)) ∧
      (∀ y, ENNReal.ofReal (Real.exp (-ε * M₀)) ≤ m y ∧
        m y ≤ ENNReal.ofReal (Real.exp (ε * (d X X₀ + 2 * M₀)))) ∧
      (∀ x' ∈ H, m ≤ᵐ[ν] fun y ↦ ENNReal.ofReal (Real.exp (ε * d X x') * g x' y)) := by
  classical
  let S : Set ℝ :=
    {r : ℝ | ∃ (F : Finset D) (hF : F.Nonempty), (∀ x ∈ F, x ∈ H) ∧
      r = ∫ y, extFinMin d ε g X F hF y ∂ν}
  have hS_ne : S.Nonempty :=
    ⟨∫ y, extFinMin d ε g X {X₀} (Finset.singleton_nonempty X₀) y ∂ν,
      {X₀}, Finset.singleton_nonempty X₀, fun x hx ↦ by simpa using (Finset.mem_singleton.mp hx) ▸
        hX₀, rfl⟩
  have hS_bdd : BddBelow S := by
    refine ⟨Real.exp (-ε * M₀), fun r ⟨F, hF, hFH, hr⟩ ↦ ?_⟩
    rw [hr]
    have hint : Integrable (extFinMin d ε g X F hF) ν := by
      refine Integrable.of_bound (measurable_extFinMin hg_meas X F hF).aestronglyMeasurable
        (Real.exp (ε * (d X X₀ + 2 * M₀))) (ae_of_all ν fun y ↦ ?_)
      have hb := extFinMin_bounds hd_nonneg hd_tri hε hg_bnd hd_bdd hX₀ X hF hFH y
      rw [Real.norm_of_nonneg ((Real.exp_pos _).le.trans hb.1)]
      exact hb.2
    calc
      Real.exp (-ε * M₀) = ∫ _ : Y, Real.exp (-ε * M₀) ∂ν := by simp
      _ ≤ ∫ y, extFinMin d ε g X F hF y ∂ν :=
        integral_mono (integrable_const _) hint fun y ↦
          (extFinMin_bounds hd_nonneg hd_tri hε hg_bnd hd_bdd hX₀ X hF hFH y).1
  let I : ℝ := sInf S
  have hI_le : ∀ (F : Finset D) (hF : F.Nonempty), (∀ x ∈ F, x ∈ H) →
      I ≤ ∫ y, extFinMin d ε g X F hF y ∂ν := fun F hF hFH ↦
    csInf_le hS_bdd ⟨F, hF, hFH, rfl⟩
  have hex : ∀ k : ℕ, ∃ (G : Finset D) (hG : G.Nonempty), (∀ x ∈ G, x ∈ H) ∧
      ∫ y, extFinMin d ε g X G hG y ∂ν < I + 1 / ((k : ℝ) + 1) := by
    intro k
    have hk : I < I + 1 / ((k : ℝ) + 1) := by
      linarith [one_div_pos.mpr (by positivity : (0 : ℝ) < k + 1)]
    obtain ⟨r, ⟨G, hG, hGH, rfl⟩, hr⟩ := exists_lt_of_csInf_lt hS_ne hk
    exact ⟨G, hG, hGH, hr⟩
  choose G hG hGH hG_lt using hex
  let F : ℕ → Finset D := fun k ↦ (Finset.range (k + 1)).biUnion G
  have hF : ∀ k, (F k).Nonempty := fun k ↦
    let ⟨x, hx⟩ := hG 0
    ⟨x, Finset.mem_biUnion.mpr ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ k), hx⟩⟩
  have hFH : ∀ k, ∀ x ∈ F k, x ∈ H := by
    intro k x hx
    obtain ⟨j, _, hxj⟩ := Finset.mem_biUnion.mp hx
    exact hGH j x hxj
  have hmono : ∀ k, F k ⊆ F (k + 1) := fun k x hx ↦ by
    obtain ⟨j, hj, hxj⟩ := Finset.mem_biUnion.mp hx
    exact Finset.mem_biUnion.mpr
      ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hj)), hxj⟩
  have hGk_sub : ∀ k, G k ⊆ F k := fun k x hx ↦
    Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_succ_self k), hx⟩
  let fseq : ℕ → Y → ℝ := fun k y ↦ extFinMin d ε g X (F k) (hF k) y
  have hfseq_meas : ∀ k, Measurable (fseq k) := fun k ↦ measurable_extFinMin hg_meas X (F k) (hF k)
  have hfseq_bnd : ∀ k y, Real.exp (-ε * M₀) ≤ fseq k y ∧
      fseq k y ≤ Real.exp (ε * (d X X₀ + 2 * M₀)) := fun k y ↦
    extFinMin_bounds hd_nonneg hd_tri hε hg_bnd hd_bdd hX₀ X (hF k) (hFH k) y
  have hfseq_int : ∀ k, Integrable (fseq k) ν := fun k ↦
    Integrable.of_bound (hfseq_meas k).aestronglyMeasurable
      (Real.exp (ε * (d X X₀ + 2 * M₀))) (ae_of_all ν fun y ↦ by
        have hb := hfseq_bnd k y
        rw [Real.norm_of_nonneg ((Real.exp_pos _).le.trans hb.1)]
        exact hb.2)
  have hfseq_anti : ∀ y, Antitone (fun k ↦ fseq k y) := fun y ↦
    antitone_nat_of_succ_le fun k ↦ extFinMin_mono X (hF k) (hF (k + 1)) (hmono k) y
  have hF_lim : Filter.Tendsto (fun k ↦ ∫ y, fseq k y ∂ν) Filter.atTop (nhds I) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
    refine ⟨N, fun k hk ↦ ?_⟩
    have hI_Fk : I ≤ ∫ y, fseq k y ∂ν := hI_le (F k) (hF k) (hFH k)
    have hFk_Gk : ∫ y, fseq k y ∂ν ≤ ∫ y, extFinMin d ε g X (G k) (hG k) y ∂ν := by
      have hintG : Integrable (extFinMin d ε g X (G k) (hG k)) ν :=
        Integrable.of_bound (measurable_extFinMin hg_meas X (G k) (hG k)).aestronglyMeasurable
          (Real.exp (ε * (d X X₀ + 2 * M₀))) (ae_of_all ν fun y ↦ by
            have hb := extFinMin_bounds hd_nonneg hd_tri hε hg_bnd hd_bdd hX₀ X (hG k) (hGH k) y
            rw [Real.norm_of_nonneg ((Real.exp_pos _).le.trans hb.1)]
            exact hb.2)
      exact integral_mono (hfseq_int k) hintG fun y ↦
        extFinMin_mono X (hG k) (hF k) (hGk_sub k) y
    have hlt : ∫ y, fseq k y ∂ν < I + 1 / ((k : ℝ) + 1) := hFk_Gk.trans_lt (hG_lt k)
    have hk1 : 1 / ((k : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hk)
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hI_Fk)]
    linarith
  let m : Y → ℝ≥0∞ := fun y ↦ ⨅ k : ℕ, ENNReal.ofReal (fseq k y)
  have hm_meas : Measurable m := Measurable.iInf fun k ↦ (hfseq_meas k).ennreal_ofReal
  have hm_bnd : ∀ y, ENNReal.ofReal (Real.exp (-ε * M₀)) ≤ m y ∧
      m y ≤ ENNReal.ofReal (Real.exp (ε * (d X X₀ + 2 * M₀))) := by
    intro y
    refine ⟨le_iInf fun k ↦ ENNReal.ofReal_le_ofReal (hfseq_bnd k y).1,
      (iInf_le _ 0).trans (ENNReal.ofReal_le_ofReal (hfseq_bnd 0 y).2)⟩
  have hm_eq_iInf : ∀ y, m y = ⨅ k : ℕ, ENNReal.ofReal (extFinMin d ε g X (F k) (hF k) y) :=
    fun _ ↦ rfl
  refine ⟨F, hF, m, hFH, hm_meas, hm_eq_iInf, hm_bnd, fun x' hx' ↦ ?_⟩
  let hfun : Y → ℝ := fun y ↦ Real.exp (ε * d X x') * g x' y
  have hh_meas : Measurable hfun := measurable_const.mul (hg_meas x')
  have hh_bnd : ∀ y, Real.exp (-ε * M₀) ≤ hfun y ∧ hfun y ≤ Real.exp (ε * (d X X₀ + 2 * M₀)) := by
    intro y
    have hdx : d X x' ≤ d X X₀ + M₀ :=
      (hd_tri X X₀ x').trans (add_le_add le_rfl (hd_bdd X₀ hX₀ x' hx'))
    have hexp : Real.exp (ε * d X x') ≤ Real.exp (ε * (d X X₀ + M₀)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hdx hε)
    have h1 : 1 ≤ Real.exp (ε * d X x') := Real.one_le_exp (mul_nonneg hε (hd_nonneg X x'))
    have hg := hg_bnd x' hx' y
    refine ⟨?_, ?_⟩
    · calc
        Real.exp (-ε * M₀) = 1 * Real.exp (-ε * M₀) := (one_mul _).symm
        _ ≤ Real.exp (ε * d X x') * g x' y :=
          mul_le_mul h1 hg.1 (Real.exp_pos _).le (Real.exp_nonneg _)
    · calc
        Real.exp (ε * d X x') * g x' y ≤ Real.exp (ε * (d X X₀ + M₀)) * Real.exp (ε * M₀) :=
          mul_le_mul hexp hg.2 (le_trans (Real.exp_pos _).le hg.1) (Real.exp_nonneg _)
        _ = Real.exp (ε * (d X X₀ + 2 * M₀)) := by rw [← Real.exp_add]; ring_nf
  let dseq : ℕ → Y → ℝ := fun k y ↦ fseq k y - min (fseq k y) (hfun y)
  have hdseq_nn : ∀ k y, 0 ≤ dseq k y := fun k y ↦ sub_nonneg.mpr (min_le_left _ _)
  have hmin_int : ∀ k, Integrable (fun y ↦ min (fseq k y) (hfun y)) ν := fun k ↦
    Integrable.of_bound ((hfseq_meas k).min hh_meas).aestronglyMeasurable
      (Real.exp (ε * (d X X₀ + 2 * M₀))) (ae_of_all ν fun y ↦ by
        have hlo : 0 ≤ min (fseq k y) (hfun y) :=
          le_min ((Real.exp_pos _).le.trans (hfseq_bnd k y).1)
            ((Real.exp_pos _).le.trans (hh_bnd y).1)
        rw [Real.norm_of_nonneg hlo]
        exact (min_le_left _ _).trans (hfseq_bnd k y).2)
  have hdseq_int : ∀ k, Integrable (dseq k) ν := fun k ↦ (hfseq_int k).sub (hmin_int k)
  have hI_min : ∀ k, I ≤ ∫ y, min (fseq k y) (hfun y) ∂ν := by
    intro k
    have hmem : ∀ x ∈ insert x' (F k), x ∈ H := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hxk
      · exact hx'
      · exact hFH k x hxk
    have h := hI_le (insert x' (F k)) (Finset.insert_nonempty x' (F k)) hmem
    refine h.trans_eq (integral_congr_ae (ae_of_all ν fun y ↦ ?_))
    simp only [extFinMin, Finset.inf'_insert, hF k]
    exact min_comm _ _
  have hd_tendsto_zero : Filter.Tendsto (fun k ↦ ∫ y, dseq k y ∂ν) Filter.atTop (nhds 0) := by
    have h0 : Filter.Tendsto (fun k ↦ ∫ y, fseq k y ∂ν - I) Filter.atTop (nhds 0) := by
      simpa using hF_lim.sub_const I
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0
      (fun k ↦ integral_nonneg (hdseq_nn k)) (fun k ↦ ?_)
    rw [integral_sub (hfseq_int k) (hmin_int k)]
    linarith [hI_min k]
  let mr : Y → ℝ := fun y ↦ (m y).toReal
  have hmr_tendsto : ∀ y, Filter.Tendsto (fun k ↦ fseq k y) Filter.atTop (nhds (mr y)) := by
    intro y
    have ht_enn : Filter.Tendsto (fun k ↦ ENNReal.ofReal (fseq k y)) Filter.atTop (nhds (m y)) :=
      tendsto_atTop_iInf fun _ _ h ↦ ENNReal.ofReal_le_ofReal (hfseq_anti y h)
    have hne : m y ≠ ⊤ := ((hm_bnd y).2.trans_lt ENNReal.ofReal_lt_top).ne
    have ht_real := (ENNReal.continuousAt_toReal hne).tendsto.comp ht_enn
    refine ht_real.congr fun k ↦ ?_
    exact ENNReal.toReal_ofReal ((Real.exp_pos _).le.trans (hfseq_bnd k y).1)
  let dlim : Y → ℝ := fun y ↦ mr y - min (mr y) (hfun y)
  have hdlim_meas : Measurable dlim :=
    (hm_meas.ennreal_toReal).sub ((hm_meas.ennreal_toReal).min hh_meas)
  have hdlim_nn : ∀ y, 0 ≤ dlim y := fun y ↦ sub_nonneg.mpr (min_le_left _ _)
  have hdlim_int : Integrable dlim ν :=
    Integrable.of_bound hdlim_meas.aestronglyMeasurable
      (Real.exp (ε * (d X X₀ + 2 * M₀))) (ae_of_all ν fun y ↦ by
        have hm_lo : Real.exp (-ε * M₀) ≤ mr y := by
          simpa [mr, ENNReal.toReal_ofReal (Real.exp_pos _).le] using
            ENNReal.toReal_mono ((hm_bnd y).2.trans_lt ENNReal.ofReal_lt_top).ne (hm_bnd y).1
        have hm_hi : mr y ≤ Real.exp (ε * (d X X₀ + 2 * M₀)) := by
          simpa [mr, ENNReal.toReal_ofReal (Real.exp_pos _).le] using
            ENNReal.toReal_mono ENNReal.ofReal_ne_top (hm_bnd y).2
        rw [Real.norm_of_nonneg (hdlim_nn y)]
        have hmin_nn : 0 ≤ min (mr y) (hfun y) :=
          le_min ((Real.exp_pos _).le.trans hm_lo) ((Real.exp_pos _).le.trans (hh_bnd y).1)
        linarith)
  have hd_pw_tendsto : ∀ y, Filter.Tendsto (fun k ↦ dseq k y) Filter.atTop (nhds (dlim y)) :=
    fun y ↦ (hmr_tendsto y).sub ((hmr_tendsto y).min tendsto_const_nhds)
  have hd_int_tendsto : Filter.Tendsto (fun k ↦ ∫ y, dseq k y ∂ν) Filter.atTop
      (nhds (∫ y, dlim y ∂ν)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ Real.exp (ε * (d X X₀ + 2 * M₀)))
      (fun k ↦ (hdseq_int k).aestronglyMeasurable) (integrable_const _)
      (fun k ↦ ae_of_all ν fun y ↦ ?_) (ae_of_all ν hd_pw_tendsto)
    rw [Real.norm_of_nonneg (hdseq_nn k y)]
    have hmin_nn : 0 ≤ min (fseq k y) (hfun y) :=
      le_min ((Real.exp_pos _).le.trans (hfseq_bnd k y).1) ((Real.exp_pos _).le.trans (hh_bnd y).1)
    linarith [(hfseq_bnd k y).2]
  have hdlim_eq_zero : ∫ y, dlim y ∂ν = 0 := tendsto_nhds_unique hd_int_tendsto hd_tendsto_zero
  have hdlim_ae : dlim =ᵐ[ν] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (ae_of_all ν hdlim_nn) hdlim_int).mp hdlim_eq_zero
  filter_upwards [hdlim_ae] with y hy
  have hle_real : mr y ≤ hfun y := by
    have : mr y - min (mr y) (hfun y) = 0 := hy
    linarith [min_le_right (mr y) (hfun y)]
  have hm_ne_top : m y ≠ ⊤ := ((hm_bnd y).2.trans_lt ENNReal.ofReal_lt_top).ne
  rw [← ENNReal.ofReal_toReal hm_ne_top]
  exact ENNReal.ofReal_le_ofReal hle_real

/-- **The Borgs–Chayes–Smith–Zadik Extension Lemma (Proposition 2.1).**
Let $H \subseteq D$ be a nonempty subset of bounded $d$-diameter, where $d : D \to D \to \mathbb{R}$
is symmetric, nonnegative, vanishes on the diagonal, and satisfies the triangle inequality. Every
pure $\varepsilon$-differentially private family of probability measures $A_0$ on $H$
($\varepsilon \ge 0$) extends to a family of probability measures $A : D \to \mathrm{Measure}\,Y$
that is $(2\varepsilon)$-pure differentially private on all of $D$ and agrees with $A_0$ on $H$. -/
theorem borgs_extension_lemma
    {d : D → D → ℝ} (hd_nonneg : ∀ x y, 0 ≤ d x y) (hd_self : ∀ x, d x x = 0)
    (hd_symm : ∀ x y, d x y = d y x) (hd_tri : ∀ x y z, d x z ≤ d x y + d y z)
    {H : Set D} (hH : H.Nonempty) (hd_bdd : ∃ M : ℝ, ∀ x ∈ H, ∀ y ∈ H, d x y ≤ M)
    {A₀ : D → Measure Y} (hprob : ∀ X ∈ H, IsProbabilityMeasure (A₀ X))
    {ε : ℝ} (hε : 0 ≤ ε) (hDP : IsPureDPOn d H A₀ ε) :
    ∃ A : D → Measure Y, (∀ X, IsProbabilityMeasure (A X)) ∧
      IsPureDPOn d Set.univ A (2 * ε) ∧ ∀ X ∈ H, A X = A₀ X := by
  classical
  obtain ⟨X₀, hX₀⟩ := hH
  obtain ⟨M₀, hM₀⟩ := hd_bdd
  let ν := A₀ X₀
  have _ : IsProbabilityMeasure ν := hprob X₀ hX₀
  let g : D → Y → ℝ := fun X' y ↦
    if hX' : X' ∈ H then
      max (Real.exp (-ε * M₀)) (min (((A₀ X').rnDeriv ν y).toReal) (Real.exp (ε * M₀)))
    else 1
  have hg_meas : ∀ X', Measurable (g X') := by
    intro X'
    by_cases hX' : X' ∈ H
    · simp only [g, dite_eq_left hX']
      exact (ae_ofReal_rnDeriv_eq_of_isPureDPOn hprob hM₀ hε hDP hX₀ hX').1
    · simp [g, hX']
  have hg_bnd : ∀ X' ∈ H, ∀ y, g X' y ∈ Set.Icc (Real.exp (-ε * M₀)) (Real.exp (ε * M₀)) := by
    intro X' hX' y
    simp only [g, dite_eq_left hX']
    exact (ae_ofReal_rnDeriv_eq_of_isPureDPOn hprob hM₀ hε hDP hX₀ hX').2.1 y
  have hwith : ∀ X' ∈ H, ν.withDensity (fun y ↦ ENNReal.ofReal (g X' y)) = A₀ X' := by
    intro X' hX'
    simp only [g, dite_eq_left hX']
    exact (ae_ofReal_rnDeriv_eq_of_isPureDPOn hprob hM₀ hε hDP hX₀ hX').2.2
  have hex : ∀ X : D, ∃ (F : ℕ → Finset D) (hF : ∀ k, (F k).Nonempty) (m : Y → ℝ≥0∞),
      (∀ k, ∀ x ∈ F k, x ∈ H) ∧
      Measurable m ∧
      (∀ y, m y = ⨅ k : ℕ, ENNReal.ofReal (extFinMin d ε g X (F k) (hF k) y)) ∧
      (∀ y, ENNReal.ofReal (Real.exp (-ε * M₀)) ≤ m y ∧
        m y ≤ ENNReal.ofReal (Real.exp (ε * (d X X₀ + 2 * M₀)))) ∧
      (∀ x' ∈ H, m ≤ᵐ[ν] fun y ↦ ENNReal.ofReal (Real.exp (ε * d X x') * g x' y)) := fun X ↦
    exists_minimizing_seq hd_nonneg hd_tri hε hg_meas hg_bnd hM₀ hX₀ X
  choose F hF m hFH hm_meas hm_eq hm_bnd hm_le using hex
  let Z : D → ℝ≥0∞ := fun X ↦ ∫⁻ y, m X y ∂ν
  have hZ_pos : ∀ X, 0 < Z X := by
    intro X
    have hle : ENNReal.ofReal (Real.exp (-ε * M₀)) ≤ Z X := by
      calc
        ENNReal.ofReal (Real.exp (-ε * M₀)) = ∫⁻ _ : Y, ENNReal.ofReal (Real.exp (-ε * M₀)) ∂ν := by
          simp
        _ ≤ ∫⁻ y, m X y ∂ν := lintegral_mono fun y ↦ (hm_bnd X y).1
    exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (Real.exp_pos _)) hle
  have hZ_ne_top : ∀ X, Z X ≠ ⊤ := by
    intro X
    have hle : Z X ≤ ENNReal.ofReal (Real.exp (ε * (d X X₀ + 2 * M₀))) := by
      calc
        ∫⁻ y, m X y ∂ν ≤ ∫⁻ _ : Y, ENNReal.ofReal (Real.exp (ε * (d X X₀ + 2 * M₀))) ∂ν :=
          lintegral_mono fun y ↦ (hm_bnd X y).2
        _ = ENNReal.ofReal (Real.exp (ε * (d X X₀ + 2 * M₀))) := by simp
    exact (hle.trans_lt ENNReal.ofReal_lt_top).ne
  let A : D → Measure Y := fun X ↦ (Z X)⁻¹ • ν.withDensity (m X)
  have hA_prob : ∀ X, IsProbabilityMeasure (A X) := by
    intro X
    refine ⟨?_⟩
    simp only [A, smul_apply, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      smul_eq_mul]
    exact ENNReal.inv_mul_cancel (hZ_pos X).ne' (hZ_ne_top X)
  have hm_pair : ∀ X₁ X₂, m X₁ ≤ᵐ[ν] fun y ↦ ENNReal.ofReal (Real.exp (ε * d X₁ X₂)) * m X₂ y := by
    intro X₁ X₂
    let c : ℝ := Real.exp (ε * d X₁ X₂)
    have hc_pos : 0 < c := Real.exp_pos _
    have hc_enn_pos : 0 < ENNReal.ofReal c := ENNReal.ofReal_pos.mpr hc_pos
    have hc_enn_ne_top : ENNReal.ofReal c ≠ ⊤ := ENNReal.ofReal_lt_top.ne
    have hstep : ∀ k : ℕ, m X₁ ≤ᵐ[ν]
        fun y ↦ ENNReal.ofReal c * ENNReal.ofReal (extFinMin d ε g X₂ (F X₂ k) (hF X₂ k) y) := by
      intro k
      have hall : ∀ x' ∈ (F X₂ k : Set D),
          ∀ᵐ y ∂ν, m X₁ y ≤ ENNReal.ofReal (Real.exp (ε * d X₁ x') * g x' y) :=
        fun x' hx' ↦ hm_le X₁ x' (hFH X₂ k x' hx')
      have hall' : ∀ᵐ y ∂ν, ∀ x' ∈ (F X₂ k : Set D),
          m X₁ y ≤ ENNReal.ofReal (Real.exp (ε * d X₁ x') * g x' y) :=
        (ae_ball_iff (F X₂ k).finite_toSet.countable).mpr hall
      filter_upwards [hall'] with y hy
      obtain ⟨x', hx'_mem, hx'_eq⟩ :=
        Finset.exists_mem_eq_inf' (hF X₂ k) (fun z ↦ Real.exp (ε * d X₂ z) * g z y)
      have hdx : d X₁ x' ≤ d X₁ X₂ + d X₂ x' := hd_tri X₁ X₂ x'
      have hgx'_nn : 0 ≤ g x' y :=
        (Real.exp_pos _).le.trans (hg_bnd x' (hFH X₂ k x' hx'_mem) y).1
      have hmul : Real.exp (ε * d X₁ x') * g x' y ≤ c * (Real.exp (ε * d X₂ x') * g x' y) := by
        have hexp : Real.exp (ε * d X₁ x') ≤ c * Real.exp (ε * d X₂ x') := by
          rw [← Real.exp_add]
          exact Real.exp_le_exp.mpr (by rw [← mul_add]; exact mul_le_mul_of_nonneg_left hdx hε)
        calc
          Real.exp (ε * d X₁ x') * g x' y ≤ (c * Real.exp (ε * d X₂ x')) * g x' y :=
            mul_le_mul_of_nonneg_right hexp hgx'_nn
          _ = c * (Real.exp (ε * d X₂ x') * g x' y) := by ring
      refine (hy x' hx'_mem).trans ?_
      rw [← ENNReal.ofReal_mul hc_pos.le]
      refine ENNReal.ofReal_le_ofReal ?_
      simpa [extFinMin, hx'_eq] using hmul
    have hstep' : ∀ᵐ y ∂ν, ∀ k : ℕ,
        m X₁ y ≤ ENNReal.ofReal c * ENNReal.ofReal (extFinMin d ε g X₂ (F X₂ k) (hF X₂ k) y) :=
      ae_all_iff.mpr hstep
    filter_upwards [hstep'] with y hy
    rw [hm_eq X₂ y]
    change m X₁ y ≤ ENNReal.ofReal c * _
    rw [mul_comm, ← ENNReal.div_le_iff hc_enn_pos.ne' hc_enn_ne_top]
    refine le_iInf fun k ↦ ?_
    rw [ENNReal.div_le_iff hc_enn_pos.ne' hc_enn_ne_top, mul_comm]
    exact hy k
  have hZ_pair : ∀ X₁ X₂, Z X₁ ≤ ENNReal.ofReal (Real.exp (ε * d X₁ X₂)) * Z X₂ := by
    intro X₁ X₂
    calc
      Z X₁ = ∫⁻ y, m X₁ y ∂ν := rfl
      _ ≤ ∫⁻ y, ENNReal.ofReal (Real.exp (ε * d X₁ X₂)) * m X₂ y ∂ν :=
        lintegral_mono_ae (hm_pair X₁ X₂)
      _ = ENNReal.ofReal (Real.exp (ε * d X₁ X₂)) * Z X₂ :=
        lintegral_const_mul _ (hm_meas X₂)
  have hinv_pair : ∀ X₁ X₂, (Z X₁)⁻¹ ≤ ENNReal.ofReal (Real.exp (ε * d X₁ X₂)) * (Z X₂)⁻¹ := by
    intro X₁ X₂
    have hZ21 := hZ_pair X₂ X₁
    rw [hd_symm X₂ X₁] at hZ21
    calc
      (Z X₁)⁻¹ = 1 * (Z X₁)⁻¹ := (one_mul _).symm
      _ = (Z X₂ * (Z X₂)⁻¹) * (Z X₁)⁻¹ := by
        rw [ENNReal.mul_inv_cancel (hZ_pos X₂).ne' (hZ_ne_top X₂)]
      _ = Z X₂ * (Z X₁)⁻¹ * (Z X₂)⁻¹ := by ring
      _ ≤ (ENNReal.ofReal (Real.exp (ε * d X₁ X₂)) * Z X₁) * (Z X₁)⁻¹ * (Z X₂)⁻¹ := by
        gcongr
      _ = ENNReal.ofReal (Real.exp (ε * d X₁ X₂)) * (Z X₁ * (Z X₁)⁻¹) * (Z X₂)⁻¹ := by ring
      _ = ENNReal.ofReal (Real.exp (ε * d X₁ X₂)) * (Z X₂)⁻¹ := by
        rw [ENNReal.mul_inv_cancel (hZ_pos X₁).ne' (hZ_ne_top X₁), mul_one]
  have hA_DP : IsPureDPOn d Set.univ A (2 * ε) := by
    intro X₁ _ X₂ _
    have _ : IsProbabilityMeasure (A X₁) := hA_prob X₁
    have _ : IsProbabilityMeasure (A X₂) := hA_prob X₂
    rw [isApproxIndistinguishable_iff_forall]
    intro E hE
    have hle_side (P₁ P₂ : D) : (A P₁).real E ≤ Real.exp (2 * ε * d P₁ P₂) * (A P₂).real E := by
      have _ : IsProbabilityMeasure (A P₁) := hA_prob P₁
      have _ : IsProbabilityMeasure (A P₂) := hA_prob P₂
      let e1 : ℝ≥0∞ := ENNReal.ofReal (Real.exp (ε * d P₁ P₂))
      have he2 : ENNReal.ofReal (Real.exp (2 * ε * d P₁ P₂)) = e1 * e1 := by
        rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
        congr 2; ring
      have hm_set : ∫⁻ y in E, m P₁ y ∂ν ≤ e1 * ∫⁻ y in E, m P₂ y ∂ν := by
        calc
          ∫⁻ y in E, m P₁ y ∂ν ≤ ∫⁻ y in E, e1 * m P₂ y ∂ν :=
            setLIntegral_mono_ae (measurable_const.mul (hm_meas P₂)).aemeasurable (by
              filter_upwards [hm_pair P₁ P₂] with y hy _; exact hy)
          _ = e1 * ∫⁻ y in E, m P₂ y ∂ν := lintegral_const_mul _ (hm_meas P₂)
      have hA_enn : A P₁ E ≤ ENNReal.ofReal (Real.exp (2 * ε * d P₁ P₂)) * A P₂ E := by
        rw [he2]
        calc
          A P₁ E = (Z P₁)⁻¹ * ∫⁻ y in E, m P₁ y ∂ν := by
            simp only [A, smul_apply, smul_eq_mul, withDensity_apply _ hE]
          _ ≤ (e1 * (Z P₂)⁻¹) * (e1 * ∫⁻ y in E, m P₂ y ∂ν) :=
            mul_le_mul' (hinv_pair P₁ P₂) hm_set
          _ = (e1 * e1) * ((Z P₂)⁻¹ * ∫⁻ y in E, m P₂ y ∂ν) := by ring
          _ = (e1 * e1) * A P₂ E := by
            simp only [A, smul_apply, smul_eq_mul, withDensity_apply _ hE]
      have hA_ofReal : ENNReal.ofReal ((A P₁).real E) ≤
          ENNReal.ofReal (Real.exp (2 * ε * d P₁ P₂) * (A P₂).real E) := by
        rw [ofReal_measureReal, ENNReal.ofReal_mul (Real.exp_nonneg _), ofReal_measureReal]
        exact hA_enn
      exact (ENNReal.ofReal_le_ofReal_iff
        (mul_nonneg (Real.exp_nonneg _) measureReal_nonneg)).mp hA_ofReal
    rw [approxIndistinguishableReal_iff, add_zero, add_zero]
    refine ⟨hle_side X₁ X₂, ?_⟩
    rw [hd_symm X₁ X₂]
    exact hle_side X₂ X₁
  have hA_eq : ∀ X ∈ H, A X = A₀ X := by
    intro X hX
    have hm_le_g : m X ≤ᵐ[ν] fun y ↦ ENNReal.ofReal (g X y) := by
      filter_upwards [hm_le X X hX] with y hy
      simpa [hd_self X] using hy
    have hg_le_all : ∀ X' ∈ H,
        (fun y ↦ ENNReal.ofReal (g X y)) ≤ᵐ[ν]
          fun y ↦ ENNReal.ofReal (Real.exp (ε * d X X') * g X' y) := by
      intro X' hX'
      have hInd := (hDP X hX X' hX').le_smul
      rw [← hwith X hX, ← hwith X' hX'] at hInd
      have hsmul : ENNReal.ofReal (Real.exp (ε * d X X')) •
          ν.withDensity (fun y ↦ ENNReal.ofReal (g X' y)) =
          ν.withDensity (fun y ↦ ENNReal.ofReal (Real.exp (ε * d X X') * g X' y)) := by
        rw [← withDensity_smul _ (hg_meas X').ennreal_ofReal]
        refine withDensity_congr_ae (ae_of_all ν fun y ↦ ?_)
        simp [ENNReal.ofReal_mul (Real.exp_nonneg _)]
      rw [hsmul] at hInd
      refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite (hg_meas X).ennreal_ofReal
        fun s hs _ ↦ ?_
      have hs' := hInd s
      rwa [withDensity_apply _ hs, withDensity_apply _ hs] at hs'
    have hg_le_m : (fun y ↦ ENNReal.ofReal (g X y)) ≤ᵐ[ν] m X := by
      have hstep : ∀ k : ℕ, (fun y ↦ ENNReal.ofReal (g X y)) ≤ᵐ[ν]
          fun y ↦ ENNReal.ofReal (extFinMin d ε g X (F X k) (hF X k) y) := by
        intro k
        have hall : ∀ x' ∈ (F X k : Set D), ∀ᵐ y ∂ν,
            ENNReal.ofReal (g X y) ≤ ENNReal.ofReal (Real.exp (ε * d X x') * g x' y) :=
          fun x' hx' ↦ hg_le_all x' (hFH X k x' hx')
        have hall' : ∀ᵐ y ∂ν, ∀ x' ∈ (F X k : Set D),
            ENNReal.ofReal (g X y) ≤ ENNReal.ofReal (Real.exp (ε * d X x') * g x' y) :=
          (ae_ball_iff (F X k).finite_toSet.countable).mpr hall
        filter_upwards [hall'] with y hy
        obtain ⟨x', hx'_mem, hx'_eq⟩ :=
          Finset.exists_mem_eq_inf' (hF X k) (fun z ↦ Real.exp (ε * d X z) * g z y)
        simpa [extFinMin, hx'_eq] using hy x' hx'_mem
      have hall_k : ∀ᵐ y ∂ν, ∀ k : ℕ,
          ENNReal.ofReal (g X y) ≤
            ENNReal.ofReal (extFinMin d ε g X (F X k) (hF X k) y) :=
        ae_all_iff.mpr hstep
      filter_upwards [hall_k] with y hy
      rw [hm_eq X y]
      exact le_iInf fun k ↦ hy k
    have hm_ae : m X =ᵐ[ν] fun y ↦ ENNReal.ofReal (g X y) :=
      hm_le_g.antisymm hg_le_m
    have hdens : ν.withDensity (m X) = A₀ X := by
      rw [withDensity_congr_ae hm_ae, hwith X hX]
    have hZ_one : Z X = 1 := by
      have _ : IsProbabilityMeasure (A₀ X) := hprob X hX
      calc
        Z X = (ν.withDensity (m X)) Set.univ := by
          rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
        _ = (A₀ X) Set.univ := by rw [hdens]
        _ = 1 := measure_univ
    simp only [A, hZ_one, inv_one, one_smul, hdens]
  exact ⟨A, hA_prob, hA_DP, hA_eq⟩

end ExtensionLemma

section HammingExtension

/-- **Hamming-space Extension Lemma.** Every pure $\varepsilon$-differentially private family of
probability measures $A_0$ on a nonempty subset $H \subseteq \mathrm{Fin}\,n \to Z$
($\varepsilon \ge 0$) extends to a globally $(2\varepsilon)$-differentially private family of
probability measures on $\mathrm{Fin}\,n \to Z$ agreeing identically with $A_0$ on $H$. -/
theorem borgs_extension_lemma_hamming {Z Y : Type*} [DecidableEq Z] [MeasurableSpace Y]
    {n : ℕ} {H : Set (Fin n → Z)} (hH : H.Nonempty) {A₀ : (Fin n → Z) → Measure Y}
    (hprob : ∀ X ∈ H, IsProbabilityMeasure (A₀ X)) {ε : ℝ} (hε : 0 ≤ ε)
    (hDP : IsPureDPOn (fun X X' : Fin n → Z ↦ (hammingDist X X' : ℝ)) H A₀ ε) :
    ∃ A : (Fin n → Z) → Measure Y, (∀ X, IsProbabilityMeasure (A X)) ∧
      IsDifferentiallyPrivate A (2 * ε) 0 ∧
      IsPureDPOn (fun X X' : Fin n → Z ↦ (hammingDist X X' : ℝ)) Set.univ A (2 * ε) ∧
      ∀ X ∈ H, A X = A₀ X := by
  let d : (Fin n → Z) → (Fin n → Z) → ℝ := fun X X' ↦ (hammingDist X X' : ℝ)
  have hd_nonneg : ∀ x y, 0 ≤ d x y := fun _ _ ↦ Nat.cast_nonneg _
  have hd_self : ∀ x, d x x = 0 := fun x ↦ by simp [d, hammingDist_self]
  have hd_symm : ∀ x y, d x y = d y x := fun x y ↦ by simp [d, hammingDist_comm]
  have hd_tri : ∀ x y z, d x z ≤ d x y + d y z := fun x y z ↦ by
    dsimp only [d]
    exact_mod_cast hammingDist_triangle x y z
  have hd_bdd : ∃ M : ℝ, ∀ x ∈ H, ∀ y ∈ H, d x y ≤ M :=
    ⟨n, fun x _ y _ ↦ by
      have h : hammingDist x y ≤ n := by
        simpa [Fintype.card_fin] using (hammingDist_le_card_fintype : hammingDist x y ≤ _)
      dsimp only [d]
      exact_mod_cast h⟩
  obtain ⟨A, hA_prob, hA_DP, hA_eq⟩ := borgs_extension_lemma hd_nonneg hd_self hd_symm hd_tri
    hH hd_bdd hprob hε hDP
  have _ : ∀ X, IsProbabilityMeasure (A X) := hA_prob
  exact ⟨A, hA_prob, (isPureDPOn_univ_hamming_iff (by linarith)).mp hA_DP, hA_DP, hA_eq⟩

end HammingExtension

/-! ### Non-vacuity and factor-$2$ sharpness witnesses -/

section Witnesses

private def basisVec4 (i : Fin 4) : Fin 4 → Bool := fun j ↦ decide (i = j)

private noncomputable def starRule4 (x : Fin 4 → Bool) : Measure (Fin 4) :=
  ∑ j : Fin 4, ENNReal.ofReal (if x j then 4 / 7 else 1 / 7) • Measure.dirac j

private lemma isProbabilityMeasure_starRule4 (i : Fin 4) :
    IsProbabilityMeasure (starRule4 (basisVec4 i)) := by
  refine ⟨?_⟩
  have hsum : (starRule4 (basisVec4 i)) Set.univ =
      ENNReal.ofReal (∑ k : Fin 4, if i = k then 4 / 7 else 1 / 7) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by split_ifs <;> norm_num)]
    simp [starRule4, basisVec4]
  rw [hsum]
  fin_cases i <;> norm_num [Fin.sum_univ_four]

private lemma starRule4_singleton (x : Fin 4 → Bool) (j : Fin 4) :
    starRule4 x {j} = ENNReal.ofReal (if x j then 4 / 7 else 1 / 7) := by
  fin_cases j <;> simp [starRule4, Fin.sum_univ_four]

private lemma starRule4_real_singleton (x : Fin 4 → Bool) (j : Fin 4) :
    (starRule4 x).real {j} = if x j then 4 / 7 else 1 / 7 := by
  rw [MeasureTheory.measureReal_def, starRule4_singleton, ENNReal.toReal_ofReal]
  split_ifs <;> norm_num

private lemma starRule4_isPureDPOn :
    IsPureDPOn (fun X X' : Fin 4 → Bool ↦ (hammingDist X X' : ℝ))
      (Set.range basisVec4) starRule4 (Real.log 2) := by
  rintro X ⟨i, rfl⟩ X' ⟨i', rfl⟩
  have _ : IsProbabilityMeasure (starRule4 (basisVec4 i)) := isProbabilityMeasure_starRule4 i
  have _ : IsProbabilityMeasure (starRule4 (basisVec4 i')) := isProbabilityMeasure_starRule4 i'
  by_cases hii' : i = i'
  · subst hii'
    simp only [hammingDist_self, Nat.cast_zero, mul_zero]
    exact isApproxIndistinguishable_zero_zero_refl _
  · have hhd : hammingDist (basisVec4 i) (basisVec4 i') = 2 := by
      fin_cases i <;> fin_cases i' <;> first | exact absurd rfl hii' | decide
    have hRatio : ∀ a b : Fin 4, ∀ E : Set (Fin 4),
        (starRule4 (basisVec4 a)).real E ≤ 4 * (starRule4 (basisVec4 b)).real E := by
      intro a b E
      have _ : IsProbabilityMeasure (starRule4 (basisVec4 a)) := isProbabilityMeasure_starRule4 a
      have _ : IsProbabilityMeasure (starRule4 (basisVec4 b)) := isProbabilityMeasure_starRule4 b
      rw [measureReal_eq_sum_singleton, measureReal_eq_sum_singleton, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      by_cases hj : j ∈ E
      · simp only [Set.indicator_of_mem hj, starRule4_real_singleton]
        split_ifs <;> norm_num
      · simp [hj]
    dsimp only
    rw [hhd, Nat.cast_ofNat, isApproxIndistinguishable_iff_forall]
    intro E _
    have hexp4 : Real.exp (Real.log 2 * 2) = 4 := by
      calc
        Real.exp (Real.log 2 * 2) = Real.exp (Real.log 2 + Real.log 2) := by ring_nf
        _ = 4 := by rw [Real.exp_add, Real.exp_log (by norm_num)]; norm_num
    rw [approxIndistinguishableReal_iff, hexp4, add_zero, add_zero]
    exact ⟨hRatio i i' E, hRatio i' i E⟩

/-- **Non-vacuity witness:** the equilateral Hamming star rule on
$\mathrm{Fin}\,4 \to \mathrm{Bool}$ is pure $(\ln 2)$-differentially private on the four weight-$1$
basis vectors and admits a global $(2\ln 2)$-differentially private probability-measure extension
agreeing on the basis vectors. -/
theorem exists_borgs_extension_witness :
    ∃ A : (Fin 4 → Bool) → Measure (Fin 4),
      (∀ X, IsProbabilityMeasure (A X)) ∧
      IsDifferentiallyPrivate A (2 * Real.log 2) 0 ∧
      ∀ i : Fin 4, A (fun j ↦ decide (i = j)) =
        ∑ j : Fin 4, ENNReal.ofReal (if i = j then 4 / 7 else 1 / 7) • Measure.dirac j := by
  have hH : (Set.range basisVec4).Nonempty := ⟨basisVec4 0, 0, rfl⟩
  have hprob : ∀ X ∈ Set.range basisVec4, IsProbabilityMeasure (starRule4 X) := by
    rintro X ⟨i, rfl⟩; exact isProbabilityMeasure_starRule4 i
  obtain ⟨A, hA_prob, hA_DP, _, hA_eq⟩ := borgs_extension_lemma_hamming hH hprob
    (Real.log_nonneg (by norm_num)) starRule4_isPureDPOn
  refine ⟨A, hA_prob, hA_DP, fun i ↦ ?_⟩
  have h1 := hA_eq (basisVec4 i) ⟨i, rfl⟩
  change A (fun j ↦ decide (i = j)) = starRule4 (basisVec4 i) at h1
  simpa [starRule4, basisVec4] using h1

/-- **Factor-$2$ sharpness witness:** the factor $2$ in `borgs_extension_lemma_hamming` cannot be
removed in general. For $\varepsilon = \ln 2$ on $\mathrm{Fin}\,4 \to \mathrm{Bool}$, the restricted
$(\ln 2)$-differentially private rule on the four weight-$1$ basis vectors has no global
$(\ln 2)$-differentially private extension agreeing with it on those four inputs. -/
theorem not_exists_eps_extension_hamming :
    ¬ ∃ A : (Fin 4 → Bool) → Measure (Fin 4),
      (∀ X, IsProbabilityMeasure (A X)) ∧
      IsDifferentiallyPrivate A (Real.log 2) 0 ∧
      ∀ i : Fin 4, A (fun j ↦ decide (i = j)) =
        ∑ j : Fin 4, ENNReal.ofReal (if i = j then 4 / 7 else 1 / 7) • Measure.dirac j := by
  rintro ⟨A, hA_prob, hA_DP, hA_eq⟩
  let x₀ : Fin 4 → Bool := fun _ ↦ false
  have _ : IsProbabilityMeasure (A x₀) := hA_prob x₀
  have hlow : ∀ i : Fin 4, (2 / 7 : ℝ) ≤ (A x₀).real {i} := by
    intro i
    have hAdj : AdjacentDatasets (fun j ↦ decide (i = j)) x₀ :=
      (adjacentDatasets_iff (fun j ↦ decide (i = j)) x₀).mpr
        ⟨i, fun j hj ↦ by simp [x₀, hj.symm]⟩
    have hInd := ((isDifferentiallyPrivate_iff A (Real.log 2) 0).mp hA_DP _ _ hAdj)
      |>.approxIndistinguishableReal (MeasurableSet.singleton i)
    have h1 := hInd.1
    rw [Real.exp_log (by norm_num), add_zero, hA_eq i] at h1
    have hstar : (∑ j : Fin 4, ENNReal.ofReal (if i = j then 4 / 7 else 1 / 7) •
        Measure.dirac j).real {i} = 4 / 7 := by
      have htmp : (∑ j : Fin 4, ENNReal.ofReal (if i = j then 4 / 7 else 1 / 7) •
          Measure.dirac j) = starRule4 (basisVec4 i) := by
        simp [starRule4, basisVec4]
      rw [htmp, starRule4_real_singleton]
      simp [basisVec4]
    rw [hstar] at h1
    linarith
  have hsum : (1 : ℝ) = ∑ i : Fin 4, (A x₀).real {i} :=
    (sum_probReal_singleton (A x₀)).symm
  have h8 : (8 / 7 : ℝ) ≤ ∑ i : Fin 4, (A x₀).real {i} := by
    calc
      (8 / 7 : ℝ) = ∑ _ : Fin 4, (2 / 7 : ℝ) := by norm_num
      _ ≤ ∑ i : Fin 4, (A x₀).real {i} := Finset.sum_le_sum fun i _ ↦ hlow i
  linarith

end Witnesses

end InformationTheory
