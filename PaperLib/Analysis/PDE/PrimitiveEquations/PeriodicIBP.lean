/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Fourier.PeriodicBoxIBP
public import PaperLib.Analysis.PrimitiveEquations.PeriodicFourier

import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Analysis.Sobolev.WeakDeriv.Translation
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv

/-!
# Periodic Integration by Parts and Fourier–Sobolev Mode Bounds

This module specializes the general $d$-dimensional periodic box integration-by-parts theory from
`PaperLib.Analysis.Fourier.PeriodicBoxIBP` to the three-dimensional periodic slab
`(0, L₁) × (0, L₂) × (-h, h)`, proving periodic integration by parts, the Fourier differentiation
formula $\widehat{\partial_j f}(k) = i\omega_j(k)\hat f(k)$, and the inductive Sobolev mode-decay
bound $\sum_k (1 + |\omega(k)|^2)^m |\hat f(k)|^2 \le \frac{4^m}{|\Omega|} \|f\|_{H^m(\Omega)}^2$
under standard Lean axioms.

## Main definitions

* `PaperLib.Analysis.PDE.PrimitiveEquations.boxShiftVec`: lattice shift vectors
  `((n j : ℤ) - 1) * perBoxPeriod L₁ L₂ h j` indexed by `n : Fin 3 → Fin 3`.
* `PaperLib.Analysis.PDE.PrimitiveEquations.extSubBox`: the 27 translated sub-boxes inside
  `extPeriodicBox L₁ L₂ h`.
* `PaperLib.Analysis.PDE.PrimitiveEquations.IsAeBoxPeriodicOnExt`: almost-everywhere box
  periodicity across the 27 sub-boxes of `extPeriodicBox L₁ L₂ h`.

## Main results

* `PaperLib.Analysis.PDE.PrimitiveEquations.perHasWeakLineDerivOn_weakPartialDeriv`,
  `PaperLib.Analysis.PDE.PrimitiveEquations.weakPartialDeriv_periodicBox_ae_eq_ext`: coordinate
  weak directional derivatives of $H^1$ functions and a.e. consistency between `periodicBox` and
  `extPeriodicBox`.
* `PaperLib.Analysis.PDE.PrimitiveEquations.isAeBoxPeriodicOnExt_of_isBoxPeriodic`,
  `PaperLib.Analysis.PDE.PrimitiveEquations.isAeBoxPeriodicOnExt_weakPartialDeriv_ext`: pointwise
  box periodicity implies a.e. periodicity on `extPeriodicBox`, and weak partial derivatives
  preserve this property.
* `PaperLib.Analysis.PDE.PrimitiveEquations.setIntegral_periodicBox_ibp_real`: periodic integration
  by parts on `periodicBox L₁ L₂ h`, proved by extending vertically from `extPeriodicBox L₁ L₂ h`
  (which has vertical extent `(-2 * h, 2 * h)`) to `extOpenPeriodicBox` (`(-3 * h, 3 * h)`) and
  delegating to `PaperLib.Analysis.Fourier.setIntegral_openPeriodicBox_ibp`.
* `PaperLib.Analysis.PDE.PrimitiveEquations.boxFourierCoeff_weakPartialDeriv`,
  `summable_and_tsum_sobolevWeight_mul_sq_boxFourierCoeff_le`:
  Fourier differentiation formula and inductive $H^m$ mode-decay bound.

## References

* H. Bahouri, J.-Y. Chemin, and R. Danchin, *Fourier Analysis and Nonlinear Partial Differential
  Equations*, Grundlehren der mathematischen Wissenschaften, vol. 343, Springer, 2011,
  DOI `10.1007/978-3-642-16830-7`.
* H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*,
  Universitext, Springer, 2010, DOI `10.1007/978-0-387-70914-7`.
* C. Cao and E. S. Titi, *Global well-posedness of the three-dimensional viscous primitive
  equations of large scale ocean and atmosphere dynamics*, Annals of Mathematics **166** (2007),
  no. 1, 245–267, DOI `10.4007/annals.2007.166.245`.
* Y. Katznelson, *An Introduction to Harmonic Analysis*, 3rd ed., Cambridge University Press, 2004,
  DOI `10.1017/cbo9781139165372`.
* J.-L. Lions, R. Temam, and S. Wang, *New formulations of the primitive equations of atmosphere
  and applications*, Nonlinearity **5** (1992), no. 2, 237–288,
  DOI `10.1088/0951-7715/5/2/001`.
-/

public section

noncomputable section

namespace PaperLib.Analysis.PDE.PrimitiveEquations

open Filter MeasureTheory Metric Set Topology TauCeti TauCeti.PDE
open scoped ComplexConjugate ContDiff Distributions ENNReal RealInnerProductSpace

/-! ### 1. Weak directional derivatives and periodic sub-boxes on `extPeriodicBox` -/

section PeriodicIBP

/-- Any $H^1(\Omega)$ function has `weakPartialDeriv Ω j u` as weak directional derivative
along $e_j$ on $\Omega$. -/
theorem perHasWeakLineDerivOn_weakPartialDeriv {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : IsOpen Ω)
    {u : EuclideanSpace ℝ (Fin 3) → ℝ} (hu : MemDomainHk Ω 1 u) (j : Fin 3) :
    HasWeakLineDerivOn volume ⟨Ω, hΩ⟩ u (weakPartialDeriv Ω j u) (EuclideanSpace.single j 1) := by
  obtain ⟨U, hU⟩ := (memDomainHk_iff_of_isOpen hΩ).mp hu
  have hU1 : (W1p.value U : EuclideanSpace ℝ (Fin 3) → ℝ) =ᵐ[volume.restrict Ω] u := by
    rw [← Wkp.value_one U]; exact hU
  have hline := PaperLib.Analysis.Fourier.hasWeakLineDerivOn_iteratedGradient hΩ U hU j
  refine hline.congr_ae_deriv ?_
  refine (weakPartialDeriv_ae_eq_gradient j U hU1).symm.mono fun x hx ↦ ?_
  rw [Wkp.iteratedGradient_zero U]
  exact hx

/-- On `periodicBox`, `weakPartialDeriv (periodicBox)` agrees a.e. with
`weakPartialDeriv (extPeriodicBox)` for any `MemPeriodicDomainHk L₁ L₂ h 1 u`. -/
theorem weakPartialDeriv_periodicBox_ae_eq_ext {L₁ L₂ h : ℝ} {u : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hu : MemPeriodicDomainHk L₁ L₂ h 1 u) (j : Fin 3) :
    weakPartialDeriv (periodicBox L₁ L₂ h) j u
      =ᵐ[volume.restrict (periodicBox L₁ L₂ h)]
    weakPartialDeriv (extPeriodicBox L₁ L₂ h) j u := by
  have hext := perHasWeakLineDerivOn_weakPartialDeriv (isOpen_extPeriodicBox L₁ L₂ h) hu.2 j
  have hmono := hext.mono (Ω' := periodicBoxOpens L₁ L₂ h)
    (periodicBox_subset_extPeriodicBox L₁ L₂ h)
  exact weakPartialDeriv_ae_eq_of_hasWeakLineDerivOn j hu.1 hmono

/-- Lattice shift vector `((n j : ℤ) - 1) * perBoxPeriod j` indexed by `n : Fin 3 → Fin 3`. -/
@[expose]
def boxShiftVec (L₁ L₂ h : ℝ) (n : Fin 3 → Fin 3) : EuclideanSpace ℝ (Fin 3) :=
  PaperLib.Analysis.Fourier.boxShiftVec (perBoxPeriod L₁ L₂ h) n

/-- Coordinate evaluation of `boxShiftVec L₁ L₂ h n`. -/
@[simp] theorem boxShiftVec_apply (L₁ L₂ h : ℝ) (n : Fin 3 → Fin 3) (j : Fin 3) :
    boxShiftVec L₁ L₂ h n j = (((n j : ℤ) - 1 : ℤ) : ℝ) * perBoxPeriod L₁ L₂ h j := rfl

/-- The 27 translated copies of `periodicBox L₁ L₂ h` intersected with `extPeriodicBox L₁ L₂ h`. -/
@[expose]
def extSubBox (L₁ L₂ h : ℝ) (n : Fin 3 → Fin 3) : Set (EuclideanSpace ℝ (Fin 3)) :=
  extPeriodicBox L₁ L₂ h ∩ {x | x - boxShiftVec L₁ L₂ h n ∈ periodicBox L₁ L₂ h}

/-- Almost-everywhere periodicity on the 27 sub-boxes of `extPeriodicBox L₁ L₂ h`, preserved
under `weakPartialDeriv (extPeriodicBox L₁ L₂ h)`. -/
@[expose]
def IsAeBoxPeriodicOnExt (L₁ L₂ h : ℝ) (g : EuclideanSpace ℝ (Fin 3) → ℝ) : Prop :=
  ∀ n : Fin 3 → Fin 3, ∀ᵐ x ∂volume.restrict (extSubBox L₁ L₂ h n),
    g x = g (x - boxShiftVec L₁ L₂ h n)

private lemma isOpen_extSubBox (L₁ L₂ h : ℝ) (n : Fin 3 → Fin 3) :
    IsOpen (extSubBox L₁ L₂ h n) :=
  (isOpen_extPeriodicBox L₁ L₂ h).inter
    ((isOpen_periodicBox L₁ L₂ h).preimage (continuous_id.sub continuous_const))

private lemma isPeriodicOnBox_of_isBoxPeriodic {L₁ L₂ h : ℝ} {E : Type*}
    {g : EuclideanSpace ℝ (Fin 3) → E} (hg : IsBoxPeriodic L₁ L₂ h g) :
    PaperLib.Analysis.Fourier.IsPeriodicOnBox (perBoxPeriod L₁ L₂ h) g := by
  intro x j
  fin_cases j
  · exact hg.1 x
  · exact hg.2.1 x
  · exact hg.2.2 x

/-- Every pointwise box-periodic scalar function is a.e. box-periodic on `extPeriodicBox`. -/
theorem isAeBoxPeriodicOnExt_of_isBoxPeriodic {L₁ L₂ h : ℝ} {g : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hg : IsBoxPeriodic L₁ L₂ h g) : IsAeBoxPeriodicOnExt L₁ L₂ h g := by
  intro n
  refine Filter.Eventually.of_forall fun x ↦ ?_
  have h := (isPeriodicOnBox_of_isBoxPeriodic hg).apply_add_boxShiftVec n
    (x - boxShiftVec L₁ L₂ h n)
  simpa [boxShiftVec, sub_add_cancel] using h

/-- Weak partial derivatives on `extPeriodicBox` preserve `IsAeBoxPeriodicOnExt`. -/
theorem isAeBoxPeriodicOnExt_weakPartialDeriv_ext {L₁ L₂ h : ℝ} {g : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hg : MemPeriodicDomainHk L₁ L₂ h 1 g) (hper : IsAeBoxPeriodicOnExt L₁ L₂ h g) (j : Fin 3) :
    IsAeBoxPeriodicOnExt L₁ L₂ h (weakPartialDeriv (extPeriodicBox L₁ L₂ h) j g) := by
  intro n
  set V : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3)) :=
    ⟨extSubBox L₁ L₂ h n, isOpen_extSubBox L₁ L₂ h n⟩
  have hwd := perHasWeakLineDerivOn_weakPartialDeriv (isOpen_extPeriodicBox L₁ L₂ h) hg.2 j
  have hV_sub : (V : Set (EuclideanSpace ℝ (Fin 3))) ⊆ extPeriodicBox L₁ L₂ h := inter_subset_left
  have hmaps : MapsTo (· + -boxShiftVec L₁ L₂ h n) (V : Set (EuclideanSpace ℝ (Fin 3)))
      (extPeriodicBox L₁ L₂ h) := by
    intro x hx
    have hmem : x - boxShiftVec L₁ L₂ h n ∈ periodicBox L₁ L₂ h := hx.2
    rw [sub_eq_add_neg] at hmem
    exact periodicBox_subset_extPeriodicBox L₁ L₂ h hmem
  have h1 : HasWeakLineDerivOn volume V g (weakPartialDeriv (extPeriodicBox L₁ L₂ h) j g)
      (EuclideanSpace.single j 1) := hwd.mono hV_sub
  have h2 : HasWeakLineDerivOn volume V (fun x ↦ g (x + -boxShiftVec L₁ L₂ h n))
      (fun x ↦ weakPartialDeriv (extPeriodicBox L₁ L₂ h) j g (x + -boxShiftVec L₁ L₂ h n))
      (EuclideanSpace.single j 1) := hwd.comp_add_right hmaps
  have hae : (fun x ↦ g (x + -boxShiftVec L₁ L₂ h n)) =ᵐ[volume.restrict (V : Set _)] g :=
    (hper n).mono fun x hx ↦ by simpa [sub_eq_add_neg] using hx.symm
  have h3 := (h2.congr_ae hae).ae_eq h1
  exact h3.mono fun x hx ↦ by simpa [sub_eq_add_neg] using hx.symm

/-! ### 2. Specialization of `PaperLib.Analysis.Fourier.PeriodicBoxIBP` to `periodicBox` -/

private def perBoxOrigin (h : ℝ) : Fin 3 → ℝ := ![0, 0, -h]

private lemma periodicBox_eq_openPeriodicBox (L₁ L₂ h : ℝ) :
    periodicBox L₁ L₂ h =
      PaperLib.Analysis.Fourier.openPeriodicBox (perBoxOrigin h) (perBoxPeriod L₁ L₂ h) := by
  have hp0 : perBoxOrigin h 0 = 0 := rfl
  have hp1 : perBoxOrigin h 1 = 0 := rfl
  have hp2 : perBoxOrigin h 2 = -h := rfl
  have hq0 : perBoxPeriod L₁ L₂ h 0 = L₁ := rfl
  have hq1 : perBoxPeriod L₁ L₂ h 1 = L₂ := rfl
  have hq2 : perBoxPeriod L₁ L₂ h 2 = 2 * h := rfl
  ext x
  rw [mem_periodicBox]
  constructor
  · rintro ⟨⟨h0, h1⟩, h2⟩ i
    fin_cases i
    · dsimp only [Fin.zero_eta, Fin.isValue]; rw [hp0, hq0, zero_add]; exact h0
    · dsimp only [Fin.mk_one, Fin.isValue]; rw [hp1, hq1, zero_add]; exact h1
    · dsimp only [Fin.reduceFinMk, Fin.isValue]; rw [hp2, hq2]; exact ⟨h2.1, by linarith⟩
  · intro hforall
    have h0 := hforall 0
    have h1 := hforall 1
    have h2 := hforall 2
    rw [hp0, hq0, zero_add] at h0
    rw [hp1, hq1, zero_add] at h1
    rw [hp2, hq2] at h2
    exact ⟨⟨h0, h1⟩, ⟨h2.1, by linarith⟩⟩

private lemma mem_extOpenPeriodicBox_iff {L₁ L₂ h : ℝ} {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ PaperLib.Analysis.Fourier.extOpenPeriodicBox (perBoxOrigin h) (perBoxPeriod L₁ L₂ h) ↔
      ((-L₁ < x 0 ∧ x 0 < 2 * L₁) ∧ (-L₂ < x 1 ∧ x 1 < 2 * L₂)) ∧
        (-3 * h < x 2 ∧ x 2 < 3 * h) := by
  have hp0 : perBoxOrigin h 0 = 0 := rfl
  have hp1 : perBoxOrigin h 1 = 0 := rfl
  have hp2 : perBoxOrigin h 2 = -h := rfl
  have hq0 : perBoxPeriod L₁ L₂ h 0 = L₁ := rfl
  have hq1 : perBoxPeriod L₁ L₂ h 1 = L₂ := rfl
  have hq2 : perBoxPeriod L₁ L₂ h 2 = 2 * h := rfl
  constructor
  · intro hforall
    have h0 := hforall 0
    have h1 := hforall 1
    have h2 := hforall 2
    rw [hp0, hq0, zero_sub, zero_add] at h0
    rw [hp1, hq1, zero_sub, zero_add] at h1
    rw [hp2, hq2] at h2
    exact ⟨⟨h0, h1⟩, ⟨by linarith, by linarith⟩⟩
  · rintro ⟨⟨h0, h1⟩, h2⟩ i
    fin_cases i
    · dsimp only [Fin.zero_eta, Fin.isValue]; rw [hp0, hq0, zero_sub, zero_add]; exact h0
    · dsimp only [Fin.mk_one, Fin.isValue]; rw [hp1, hq1, zero_sub, zero_add]; exact h1
    · dsimp only [Fin.reduceFinMk, Fin.isValue]; rw [hp2, hq2]; exact ⟨by linarith, by linarith⟩

private lemma volume_coord_eq_zero (j : Fin 3) (c : ℝ) :
    volume {x : EuclideanSpace ℝ (Fin 3) | x j = c} = 0 := by
  have hpre : {x : EuclideanSpace ℝ (Fin 3) | x j = c} =
      WithLp.ofLp ⁻¹' Set.univ.pi (fun i ↦ if i = j then {c} else Set.univ) := by
    ext x; simp
  rw [hpre, (PiLp.volume_preserving_ofLp (Fin 3)).measure_preimage
    (MeasurableSet.univ_pi fun i ↦ by by_cases hij : i = j <;> simp [hij]).nullMeasurableSet]
  change (Measure.pi fun _ : Fin 3 ↦ (volume : Measure ℝ)) _ = 0
  rw [Measure.pi_pi]
  exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)

private lemma ae_restrict_comp_add {v : EuclideanSpace ℝ (Fin 3)}
    {A B : Set (EuclideanSpace ℝ (Fin 3))} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hmaps : MapsTo (fun x ↦ x + v) A B) {P : EuclideanSpace ℝ (Fin 3) → Prop}
    (hP : ∀ᵐ y ∂volume.restrict B, P y) :
    ∀ᵐ x ∂volume.restrict A, P (x + v) := by
  rw [ae_restrict_iff' hB] at hP
  have h1 := (measurePreserving_add_right (volume : Measure (EuclideanSpace ℝ (Fin 3))) v
    |>.quasiMeasurePreserving.ae hP)
  filter_upwards [ae_restrict_of_ae h1, ae_restrict_mem hA] with x hx hxA
  exact hx (hmaps hxA)

private lemma ae_restrict_comp_sub {v : EuclideanSpace ℝ (Fin 3)}
    {A B : Set (EuclideanSpace ℝ (Fin 3))} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hmaps : MapsTo (fun x ↦ x - v) A B) {P : EuclideanSpace ℝ (Fin 3) → Prop}
    (hP : ∀ᵐ y ∂volume.restrict B, P y) :
    ∀ᵐ x ∂volume.restrict A, P (x - v) := by
  simpa [sub_eq_add_neg] using ae_restrict_comp_add hA hB
    (by simpa [sub_eq_add_neg] using hmaps) hP

private def vertExt (h : ℝ) (g : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  if x 2 ≤ -h then g (x + EuclideanSpace.single 2 (2 * h))
  else if x 2 < h then g x
  else g (x - EuclideanSpace.single 2 (2 * h))

private lemma exists_shift_mem_Ioo {x a b : ℝ} (hxa : x ≠ 0) (hxb : x ≠ a)
    (hlo : -a < x) (hhi : x < 2 * a) (hb : b = a) :
    ∃ i : Fin 3, 0 < x - (((i : ℤ) - 1 : ℤ) : ℝ) * b ∧
      x - (((i : ℤ) - 1 : ℤ) : ℝ) * b < b := by
  subst hb
  rcases lt_or_gt_of_ne hxa with hlt | hgt
  · exact ⟨0, by simp; constructor <;> linarith⟩
  · rcases lt_or_gt_of_ne hxb with hlt2 | hgt2
    · exact ⟨1, by simpa using ⟨hgt, hlt2⟩⟩
    · exact ⟨2, by norm_num; constructor <;> linarith⟩

private lemma ae_eq_shift_upper_of_isAeBoxPeriodicOnExt {L₁ L₂ h : ℝ}
    {g : EuclideanSpace ℝ (Fin 3) → ℝ} (hg_per : IsAeBoxPeriodicOnExt L₁ L₂ h g) :
    ∀ᵐ x ∂volume.restrict (extPeriodicBox L₁ L₂ h ∩ {x | h < x 2}),
      g x = g (x - EuclideanSpace.single 2 (2 * h)) := by
  let S : Set (EuclideanSpace ℝ (Fin 3)) := extPeriodicBox L₁ L₂ h ∩ {x | h < x 2}
  let U : Set (EuclideanSpace ℝ (Fin 3)) :=
    ⋃ p : Fin 3 × Fin 3, extSubBox L₁ L₂ h ![p.1, p.2, 2]
  have hU_sub : U ⊆ S := by
    refine iUnion_subset fun p x hx ↦ ⟨hx.1, ?_⟩
    have hx2 := hx.2
    have hb2 : boxShiftVec L₁ L₂ h ![p.1, p.2, 2] 2 = 2 * h := by simp [boxShiftVec_apply]
    rw [mem_ofPred_eq, mem_periodicBox] at hx2
    have hx2a := hx2.2.1
    simp only [PiLp.sub_apply] at hx2a
    change -h < x 2 - boxShiftVec L₁ L₂ h ![p.1, p.2, 2] 2 at hx2a
    rw [hb2] at hx2a
    change h < x 2
    linarith
  have hdiff_null : volume (S \ U) = 0 := by
    have hsub : S \ U ⊆
        ({x : EuclideanSpace ℝ (Fin 3) | x 0 = 0} ∪ {x | x 0 = L₁}) ∪
        ({x | x 1 = 0} ∪ {x | x 1 = L₂}) := by
      intro x ⟨⟨hx, hx2⟩, hnot⟩
      change h < x 2 at hx2
      by_contra hnone
      simp only [mem_union, mem_ofPred_eq, not_or] at hnone
      rcases hnone with ⟨⟨hx0a, hx0b⟩, ⟨hx1a, hx1b⟩⟩
      simp only [mem_extPeriodicBox] at hx
      obtain ⟨i0, hi0⟩ := exists_shift_mem_Ioo hx0a hx0b hx.1.1.1 hx.1.1.2 rfl
      obtain ⟨i1, hi1⟩ := exists_shift_mem_Ioo hx1a hx1b hx.1.2.1 hx.1.2.2 rfl
      refine hnot (mem_iUnion.mpr ⟨(i0, i1), hx, ?_⟩)
      have hb0 : boxShiftVec L₁ L₂ h ![i0, i1, 2] 0 = (((i0 : ℤ) - 1 : ℤ) : ℝ) * L₁ := by
        simp [boxShiftVec_apply]
      have hb1 : boxShiftVec L₁ L₂ h ![i0, i1, 2] 1 = (((i1 : ℤ) - 1 : ℤ) : ℝ) * L₂ := by
        simp [boxShiftVec_apply]
      have hb2 : boxShiftVec L₁ L₂ h ![i0, i1, 2] 2 = 2 * h := by
        simp [boxShiftVec_apply]
      simp only [mem_ofPred_eq, mem_periodicBox, PiLp.sub_apply]
      change ((0 < x 0 - boxShiftVec L₁ L₂ h ![i0, i1, 2] 0 ∧
          x 0 - boxShiftVec L₁ L₂ h ![i0, i1, 2] 0 < L₁) ∧
          (0 < x 1 - boxShiftVec L₁ L₂ h ![i0, i1, 2] 1 ∧
          x 1 - boxShiftVec L₁ L₂ h ![i0, i1, 2] 1 < L₂)) ∧
        (-h < x 2 - boxShiftVec L₁ L₂ h ![i0, i1, 2] 2 ∧
          x 2 - boxShiftVec L₁ L₂ h ![i0, i1, 2] 2 < h)
      rw [hb0, hb1, hb2]
      exact ⟨⟨hi0, hi1⟩, by linarith, by linarith [hx.2.2]⟩
    refine measure_mono_null hsub ?_
    exact measure_union_null (measure_union_null (volume_coord_eq_zero 0 0)
      (volume_coord_eq_zero 0 L₁))
      (measure_union_null (volume_coord_eq_zero 1 0) (volume_coord_eq_zero 1 L₂))
  have hU_ae : U =ᵐ[volume] S :=
    ae_eq_set.mpr ⟨by rw [sdiff_eq_empty.mpr hU_sub, measure_empty], hdiff_null⟩
  rw [Measure.restrict_congr_set hU_ae.symm, ae_restrict_iUnion_iff]
  intro p
  let e₂ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 (2 * h)
  have hshift_eq (x : EuclideanSpace ℝ (Fin 3)) :
      x - boxShiftVec L₁ L₂ h ![p.1, p.2, 2] =
        (x - e₂) - boxShiftVec L₁ L₂ h ![p.1, p.2, 1] := by
    ext j
    fin_cases j
    · simp [e₂, boxShiftVec_apply, EuclideanSpace.single]
    · simp [e₂, boxShiftVec_apply, EuclideanSpace.single]
    · simp [e₂, boxShiftVec_apply, EuclideanSpace.single]
  have h1 := hg_per ![p.1, p.2, 2]
  have hmaps : MapsTo (fun x ↦ x - e₂) (extSubBox L₁ L₂ h ![p.1, p.2, 2])
      (extSubBox L₁ L₂ h ![p.1, p.2, 1]) := by
    intro x hx
    refine ⟨?_, ?_⟩
    · have hx1 := hx.1; have hx2 := hx.2
      have hb2 : boxShiftVec L₁ L₂ h ![p.1, p.2, 2] 2 = 2 * h := by
        simp [boxShiftVec_apply]
      rw [mem_ofPred_eq, mem_periodicBox] at hx2
      have hx2a := hx2.2.1
      simp only [PiLp.sub_apply] at hx2a
      change -h < x 2 - boxShiftVec L₁ L₂ h ![p.1, p.2, 2] 2 at hx2a
      rw [hb2] at hx2a
      rw [mem_extPeriodicBox] at hx1
      have he0 : e₂ 0 = 0 := by simp [e₂]
      have he1 : e₂ 1 = 0 := by simp [e₂]
      have he2 : e₂ 2 = 2 * h := by simp [e₂]
      simp only [mem_extPeriodicBox, PiLp.sub_apply]
      exact ⟨⟨⟨by linarith [hx1.1.1.1], by linarith [hx1.1.1.2]⟩,
        ⟨by linarith [hx1.1.2.1], by linarith [hx1.1.2.2]⟩⟩,
        by linarith, by linarith [hx1.2.2]⟩
    · have hx2 := hx.2
      change x - e₂ - boxShiftVec L₁ L₂ h ![p.1, p.2, 1] ∈ periodicBox L₁ L₂ h
      rw [← hshift_eq x]
      exact hx2
  have h2 := ae_restrict_comp_sub
    (isOpen_extSubBox L₁ L₂ h ![p.1, p.2, 2]).measurableSet
    (isOpen_extSubBox L₁ L₂ h ![p.1, p.2, 1]).measurableSet
    hmaps (hg_per ![p.1, p.2, 1])
  filter_upwards [h1, h2] with x hx1 hx2
  rw [hx1, hx2, hshift_eq]

private lemma ae_eq_shift_lower_of_isAeBoxPeriodicOnExt {L₁ L₂ h : ℝ}
    {g : EuclideanSpace ℝ (Fin 3) → ℝ} (hg_per : IsAeBoxPeriodicOnExt L₁ L₂ h g) :
    ∀ᵐ x ∂volume.restrict (extPeriodicBox L₁ L₂ h ∩ {x | x 2 < -h}),
      g x = g (x + EuclideanSpace.single 2 (2 * h)) := by
  let S : Set (EuclideanSpace ℝ (Fin 3)) := extPeriodicBox L₁ L₂ h ∩ {x | x 2 < -h}
  let U : Set (EuclideanSpace ℝ (Fin 3)) :=
    ⋃ p : Fin 3 × Fin 3, extSubBox L₁ L₂ h ![p.1, p.2, 0]
  have hU_sub : U ⊆ S := by
    refine iUnion_subset fun p x hx ↦ ⟨hx.1, ?_⟩
    have hx2 := hx.2
    have hb2 : boxShiftVec L₁ L₂ h ![p.1, p.2, 0] 2 = -(2 * h) := by simp [boxShiftVec_apply]
    rw [mem_ofPred_eq, mem_periodicBox] at hx2
    have hx2b := hx2.2.2
    simp only [PiLp.sub_apply] at hx2b
    change x 2 - boxShiftVec L₁ L₂ h ![p.1, p.2, 0] 2 < h at hx2b
    rw [hb2] at hx2b
    change x 2 < -h
    linarith
  have hdiff_null : volume (S \ U) = 0 := by
    have hsub : S \ U ⊆
        ({x : EuclideanSpace ℝ (Fin 3) | x 0 = 0} ∪ {x | x 0 = L₁}) ∪
        ({x | x 1 = 0} ∪ {x | x 1 = L₂}) := by
      intro x ⟨⟨hx, hx2⟩, hnot⟩
      change x 2 < -h at hx2
      by_contra hnone
      simp only [mem_union, mem_ofPred_eq, not_or] at hnone
      rcases hnone with ⟨⟨hx0a, hx0b⟩, ⟨hx1a, hx1b⟩⟩
      simp only [mem_extPeriodicBox] at hx
      obtain ⟨i0, hi0⟩ := exists_shift_mem_Ioo hx0a hx0b hx.1.1.1 hx.1.1.2 rfl
      obtain ⟨i1, hi1⟩ := exists_shift_mem_Ioo hx1a hx1b hx.1.2.1 hx.1.2.2 rfl
      refine hnot (mem_iUnion.mpr ⟨(i0, i1), hx, ?_⟩)
      have hb0 : boxShiftVec L₁ L₂ h ![i0, i1, 0] 0 = (((i0 : ℤ) - 1 : ℤ) : ℝ) * L₁ := by
        simp [boxShiftVec_apply]
      have hb1 : boxShiftVec L₁ L₂ h ![i0, i1, 0] 1 = (((i1 : ℤ) - 1 : ℤ) : ℝ) * L₂ := by
        simp [boxShiftVec_apply]
      have hb2 : boxShiftVec L₁ L₂ h ![i0, i1, 0] 2 = -(2 * h) := by
        simp [boxShiftVec_apply]
      simp only [mem_ofPred_eq, mem_periodicBox, PiLp.sub_apply]
      change ((0 < x 0 - boxShiftVec L₁ L₂ h ![i0, i1, 0] 0 ∧
          x 0 - boxShiftVec L₁ L₂ h ![i0, i1, 0] 0 < L₁) ∧
          (0 < x 1 - boxShiftVec L₁ L₂ h ![i0, i1, 0] 1 ∧
          x 1 - boxShiftVec L₁ L₂ h ![i0, i1, 0] 1 < L₂)) ∧
        (-h < x 2 - boxShiftVec L₁ L₂ h ![i0, i1, 0] 2 ∧
          x 2 - boxShiftVec L₁ L₂ h ![i0, i1, 0] 2 < h)
      rw [hb0, hb1, hb2]
      exact ⟨⟨hi0, hi1⟩, by linarith [hx.2.1], by linarith⟩
    refine measure_mono_null hsub ?_
    exact measure_union_null (measure_union_null (volume_coord_eq_zero 0 0)
      (volume_coord_eq_zero 0 L₁))
      (measure_union_null (volume_coord_eq_zero 1 0) (volume_coord_eq_zero 1 L₂))
  have hU_ae : U =ᵐ[volume] S :=
    ae_eq_set.mpr ⟨by rw [sdiff_eq_empty.mpr hU_sub, measure_empty], hdiff_null⟩
  rw [Measure.restrict_congr_set hU_ae.symm, ae_restrict_iUnion_iff]
  intro p
  let e₂ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 (2 * h)
  have hshift_eq (x : EuclideanSpace ℝ (Fin 3)) :
      x - boxShiftVec L₁ L₂ h ![p.1, p.2, 0] =
        (x + e₂) - boxShiftVec L₁ L₂ h ![p.1, p.2, 1] := by
    ext j
    fin_cases j
    · simp [e₂, boxShiftVec_apply, EuclideanSpace.single]
    · simp [e₂, boxShiftVec_apply, EuclideanSpace.single]
    · simp [e₂, boxShiftVec_apply, EuclideanSpace.single]
  have h1 := hg_per ![p.1, p.2, 0]
  have hmaps : MapsTo (fun x ↦ x + e₂) (extSubBox L₁ L₂ h ![p.1, p.2, 0])
      (extSubBox L₁ L₂ h ![p.1, p.2, 1]) := by
    intro x hx
    refine ⟨?_, ?_⟩
    · have hx1 := hx.1; have hx2 := hx.2
      have hb2 : boxShiftVec L₁ L₂ h ![p.1, p.2, 0] 2 = -(2 * h) := by
        simp [boxShiftVec_apply]
      rw [mem_ofPred_eq, mem_periodicBox] at hx2
      have hx2b := hx2.2.2
      simp only [PiLp.sub_apply] at hx2b
      change x 2 - boxShiftVec L₁ L₂ h ![p.1, p.2, 0] 2 < h at hx2b
      rw [hb2] at hx2b
      rw [mem_extPeriodicBox] at hx1
      have he0 : e₂ 0 = 0 := by simp [e₂]
      have he1 : e₂ 1 = 0 := by simp [e₂]
      have he2 : e₂ 2 = 2 * h := by simp [e₂]
      simp only [mem_extPeriodicBox, PiLp.add_apply]
      exact ⟨⟨⟨by linarith [hx1.1.1.1], by linarith [hx1.1.1.2]⟩,
        ⟨by linarith [hx1.1.2.1], by linarith [hx1.1.2.2]⟩⟩,
        by linarith [hx1.2.1], by linarith⟩
    · have hx2 := hx.2
      change x + e₂ - boxShiftVec L₁ L₂ h ![p.1, p.2, 1] ∈ periodicBox L₁ L₂ h
      rw [← hshift_eq x]
      exact hx2
  have h2 := ae_restrict_comp_add
    (isOpen_extSubBox L₁ L₂ h ![p.1, p.2, 0]).measurableSet
    (isOpen_extSubBox L₁ L₂ h ![p.1, p.2, 1]).measurableSet
    hmaps (hg_per ![p.1, p.2, 1])
  filter_upwards [h1, h2] with x hx1 hx2
  rw [hx1, hx2, hshift_eq]

private lemma vertExt_ae_eq_strip0 {L₁ L₂ h : ℝ}
    {g : EuclideanSpace ℝ (Fin 3) → ℝ} (hg_per : IsAeBoxPeriodicOnExt L₁ L₂ h g) :
    vertExt h g =ᵐ[volume.restrict (extPeriodicBox L₁ L₂ h)] g := by
  let e₂ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 (2 * h)
  have hlow : ∀ᵐ x ∂volume.restrict (extPeriodicBox L₁ L₂ h),
      x 2 < -h → g x = g (x + e₂) := by
    have hopen : IsOpen {x : EuclideanSpace ℝ (Fin 3) | x 2 < -h} :=
      isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous continuous_const
    have hsub := ae_eq_shift_lower_of_isAeBoxPeriodicOnExt hg_per
    rw [inter_comm, ← Measure.restrict_restrict hopen.measurableSet,
      ae_restrict_iff' hopen.measurableSet] at hsub
    exact hsub.mono fun x hx hxlt ↦ hx hxlt
  have hhi : ∀ᵐ x ∂volume.restrict (extPeriodicBox L₁ L₂ h),
      h < x 2 → g x = g (x - e₂) := by
    have hopen : IsOpen {x : EuclideanSpace ℝ (Fin 3) | h < x 2} :=
      isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous
    have hsub := ae_eq_shift_upper_of_isAeBoxPeriodicOnExt hg_per
    rw [inter_comm, ← Measure.restrict_restrict hopen.measurableSet,
      ae_restrict_iff' hopen.measurableSet] at hsub
    exact hsub.mono fun x hx hxgt ↦ hx hxgt
  have hne1 : ∀ᵐ x ∂volume.restrict (extPeriodicBox L₁ L₂ h), x 2 ≠ -h :=
    ae_restrict_of_ae (compl_mem_ae_iff.mpr (volume_coord_eq_zero 2 (-h)))
  have hne2 : ∀ᵐ x ∂volume.restrict (extPeriodicBox L₁ L₂ h), x 2 ≠ h :=
    ae_restrict_of_ae (compl_mem_ae_iff.mpr (volume_coord_eq_zero 2 h))
  filter_upwards [hlow, hhi, hne1, hne2] with x h1 h2 hn1 hn2
  rcases lt_or_gt_of_ne hn1 with hlt1 | hgt1
  · simp [vertExt, hlt1.le, (h1 hlt1).symm, e₂]
  · rcases lt_or_gt_of_ne hn2 with hlt2 | hgt2
    · simp [vertExt, not_le.mpr hgt1, hlt2]
    · simp [vertExt, not_le.mpr hgt1, not_lt.mpr hgt2.le, (h2 hgt2).symm, e₂]

private lemma vertExt_ae_eq_strip_pos {L₁ L₂ h : ℝ} (hh : 0 < h)
    {g : EuclideanSpace ℝ (Fin 3) → ℝ} (hg_per : IsAeBoxPeriodicOnExt L₁ L₂ h g) :
    vertExt h g =ᵐ[volume.restrict
      (PaperLib.Analysis.Fourier.extOpenPeriodicBox (perBoxOrigin h) (perBoxPeriod L₁ L₂ h) ∩
        {x | 0 < x 2})]
      (fun x ↦ g (x - EuclideanSpace.single 2 (2 * h))) := by
  let S := PaperLib.Analysis.Fourier.extOpenPeriodicBox (perBoxOrigin h) (perBoxPeriod L₁ L₂ h) ∩
    {x | 0 < x 2}
  let e₂ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 (2 * h)
  have hS_open : IsOpen S :=
    (PaperLib.Analysis.Fourier.isOpen_extOpenPeriodicBox _ _).inter
      (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous)
  have hlow_pull : ∀ᵐ x ∂volume.restrict S, x 2 < h → g (x - e₂) = g x := by
    have hopen : IsOpen {x : EuclideanSpace ℝ (Fin 3) | x 2 < h} :=
      isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous continuous_const
    have hB_open : IsOpen (extPeriodicBox L₁ L₂ h ∩ {x : EuclideanSpace ℝ (Fin 3) | x 2 < -h}) :=
      (isOpen_extPeriodicBox L₁ L₂ h).inter
        (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous continuous_const)
    have hmaps : MapsTo (fun x ↦ x - e₂) ({x | x 2 < h} ∩ S)
        (extPeriodicBox L₁ L₂ h ∩ {x | x 2 < -h}) := by
      intro x ⟨hx_lt, hx_ext, hx_pos⟩
      rw [mem_extOpenPeriodicBox_iff] at hx_ext
      change x 2 < h at hx_lt
      change 0 < x 2 at hx_pos
      have he0 : e₂ 0 = 0 := by simp [e₂]
      have he1 : e₂ 1 = 0 := by simp [e₂]
      have he2 : e₂ 2 = 2 * h := by simp [e₂]
      refine ⟨?_, ?_⟩
      · simp only [mem_extPeriodicBox, PiLp.sub_apply]
        exact ⟨⟨⟨by linarith [hx_ext.1.1.1], by linarith [hx_ext.1.1.2]⟩,
          ⟨by linarith [hx_ext.1.2.1], by linarith [hx_ext.1.2.2]⟩⟩,
          by linarith [hx_pos], by linarith⟩
      · simp only [mem_ofPred_eq, PiLp.sub_apply]
        linarith
    have hres := ae_restrict_comp_sub
      (hopen.measurableSet.inter hS_open.measurableSet) hB_open.measurableSet hmaps
      (ae_eq_shift_lower_of_isAeBoxPeriodicOnExt hg_per)
    rw [← Measure.restrict_restrict hopen.measurableSet, ae_restrict_iff' hopen.measurableSet]
      at hres
    exact hres.mono fun x hx hx_lt ↦ by simpa [e₂, sub_add_cancel] using hx hx_lt
  have hne : ∀ᵐ x ∂volume.restrict S, x 2 ≠ h :=
    ae_restrict_of_ae (compl_mem_ae_iff.mpr (volume_coord_eq_zero 2 h))
  have hpos : ∀ᵐ x ∂volume.restrict S, 0 < x 2 :=
    (ae_restrict_mem hS_open.measurableSet).mono fun _ hx ↦ hx.2
  filter_upwards [hlow_pull, hne, hpos] with x hlow hn hx_pos
  change 0 < x 2 at hx_pos
  have hgt : -h < x 2 := by linarith
  rcases lt_or_gt_of_ne hn with hlt | hgt2
  · simp [vertExt, not_le.mpr hgt, hlt, (hlow hlt).symm, e₂]
  · simp [vertExt, not_le.mpr hgt, not_lt.mpr hgt2.le]

private lemma vertExt_ae_eq_strip_neg {L₁ L₂ h : ℝ} (hh : 0 < h)
    {g : EuclideanSpace ℝ (Fin 3) → ℝ} (hg_per : IsAeBoxPeriodicOnExt L₁ L₂ h g) :
    vertExt h g =ᵐ[volume.restrict
      (PaperLib.Analysis.Fourier.extOpenPeriodicBox (perBoxOrigin h) (perBoxPeriod L₁ L₂ h) ∩
        {x | x 2 < 0})]
      (fun x ↦ g (x + EuclideanSpace.single 2 (2 * h))) := by
  let S := PaperLib.Analysis.Fourier.extOpenPeriodicBox (perBoxOrigin h) (perBoxPeriod L₁ L₂ h) ∩
    {x | x 2 < 0}
  let e₂ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 (2 * h)
  have hS_open : IsOpen S :=
    (PaperLib.Analysis.Fourier.isOpen_extOpenPeriodicBox _ _).inter
      (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous continuous_const)
  have hhi_pull : ∀ᵐ x ∂volume.restrict S, -h < x 2 → g (x + e₂) = g x := by
    have hopen : IsOpen {x : EuclideanSpace ℝ (Fin 3) | -h < x 2} :=
      isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous
    have hB_open : IsOpen (extPeriodicBox L₁ L₂ h ∩ {x : EuclideanSpace ℝ (Fin 3) | h < x 2}) :=
      (isOpen_extPeriodicBox L₁ L₂ h).inter
        (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous)
    have hmaps : MapsTo (fun x ↦ x + e₂) ({x | -h < x 2} ∩ S)
        (extPeriodicBox L₁ L₂ h ∩ {x | h < x 2}) := by
      intro x ⟨hx_gt, hx_ext, hx_neg⟩
      rw [mem_extOpenPeriodicBox_iff] at hx_ext
      change -h < x 2 at hx_gt
      change x 2 < 0 at hx_neg
      have he0 : e₂ 0 = 0 := by simp [e₂]
      have he1 : e₂ 1 = 0 := by simp [e₂]
      have he2 : e₂ 2 = 2 * h := by simp [e₂]
      refine ⟨?_, ?_⟩
      · simp only [mem_extPeriodicBox, PiLp.add_apply]
        exact ⟨⟨⟨by linarith [hx_ext.1.1.1], by linarith [hx_ext.1.1.2]⟩,
          ⟨by linarith [hx_ext.1.2.1], by linarith [hx_ext.1.2.2]⟩⟩,
          by linarith, by linarith [hx_neg]⟩
      · simp only [mem_ofPred_eq, PiLp.add_apply]
        linarith
    have hres := ae_restrict_comp_add
      (hopen.measurableSet.inter hS_open.measurableSet) hB_open.measurableSet hmaps
      (ae_eq_shift_upper_of_isAeBoxPeriodicOnExt hg_per)
    rw [← Measure.restrict_restrict hopen.measurableSet, ae_restrict_iff' hopen.measurableSet]
      at hres
    exact hres.mono fun x hx hx_gt ↦ by simpa [e₂, add_sub_cancel_right] using hx hx_gt
  have hne : ∀ᵐ x ∂volume.restrict S, x 2 ≠ -h :=
    ae_restrict_of_ae (compl_mem_ae_iff.mpr (volume_coord_eq_zero 2 (-h)))
  have hneg : ∀ᵐ x ∂volume.restrict S, x 2 < 0 :=
    (ae_restrict_mem hS_open.measurableSet).mono fun _ hx ↦ hx.2
  filter_upwards [hhi_pull, hne, hneg] with x hhi hn hx_neg
  change x 2 < 0 at hx_neg
  have hlt_h : x 2 < h := by linarith
  rcases lt_or_gt_of_ne hn with hlt | hgt
  · simp [vertExt, hlt.le]
  · simp [vertExt, not_le.mpr hgt, hlt_h, (hhi hgt).symm, e₂]

private lemma integrableOn_vertExt {L₁ L₂ h : ℝ} (hh : 0 < h)
    {g : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hg_int : IntegrableOn g (extPeriodicBox L₁ L₂ h) volume) :
    IntegrableOn (vertExt h g)
      (PaperLib.Analysis.Fourier.extOpenPeriodicBox (perBoxOrigin h) (perBoxPeriod L₁ L₂ h))
      volume := by
  let E := PaperLib.Analysis.Fourier.extOpenPeriodicBox (perBoxOrigin h) (perBoxPeriod L₁ L₂ h)
  let e₂ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 (2 * h)
  let A₁ := E ∩ {x | x 2 ≤ -h}
  let A₂ := E ∩ {x | -h < x 2 ∧ x 2 < h}
  let A₃ := E ∩ {x | h ≤ x 2}
  have hcov : E ⊆ A₁ ∪ A₂ ∪ A₃ := by
    intro x hx
    by_cases h1 : x 2 ≤ -h
    · exact Or.inl (Or.inl ⟨hx, h1⟩)
    · by_cases h2 : x 2 < h
      · exact Or.inl (Or.inr ⟨hx, not_le.mp h1, h2⟩)
      · exact Or.inr ⟨hx, not_lt.mp h2⟩
  have hI₁ : IntegrableOn (vertExt h g) A₁ volume := by
    have hmp := measurePreserving_add_right (volume : Measure (EuclideanSpace ℝ (Fin 3))) e₂
    have hemb := (Homeomorph.addRight e₂).measurableEmbedding
    have hcomp : IntegrableOn (fun x ↦ g (x + e₂)) ((· + e₂) ⁻¹' extPeriodicBox L₁ L₂ h) volume :=
      (hmp.integrableOn_comp_preimage hemb).mpr hg_int
    have hsub : A₁ ⊆ (· + e₂) ⁻¹' extPeriodicBox L₁ L₂ h := by
      intro x ⟨hx_ext, hx_le⟩
      rw [mem_extOpenPeriodicBox_iff] at hx_ext
      change x 2 ≤ -h at hx_le
      have he0 : e₂ 0 = 0 := by simp [e₂]
      have he1 : e₂ 1 = 0 := by simp [e₂]
      have he2 : e₂ 2 = 2 * h := by simp [e₂]
      simp only [mem_preimage, mem_extPeriodicBox, PiLp.add_apply]
      exact ⟨⟨⟨by linarith [hx_ext.1.1.1], by linarith [hx_ext.1.1.2]⟩,
        ⟨by linarith [hx_ext.1.2.1], by linarith [hx_ext.1.2.2]⟩⟩,
        by linarith [hx_ext.2.1], by linarith⟩
    refine (hcomp.mono_set hsub).congr_fun (fun x hx ↦ ?_) ?_
    · have hxle : x 2 ≤ -h := hx.2
      simp [vertExt, hxle, e₂]
    · exact ((PaperLib.Analysis.Fourier.isOpen_extOpenPeriodicBox _ _).measurableSet.inter
        (measurableSet_le (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.measurable
          measurable_const))
  have hI₂ : IntegrableOn (vertExt h g) A₂ volume := by
    have hsub : A₂ ⊆ extPeriodicBox L₁ L₂ h := by
      intro x ⟨hx_ext, hx1, hx2⟩
      rw [mem_extOpenPeriodicBox_iff] at hx_ext
      simp only [mem_extPeriodicBox]
      exact ⟨hx_ext.1, by linarith, by linarith⟩
    refine (hg_int.mono_set hsub).congr_fun (fun x hx ↦ ?_) ?_
    · simp [vertExt, not_le.mpr hx.2.1, hx.2.2]
    · exact ((PaperLib.Analysis.Fourier.isOpen_extOpenPeriodicBox _ _).measurableSet.inter
        ((isOpen_lt continuous_const
          (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous).measurableSet.inter
         (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous
           continuous_const).measurableSet))
  have hI₃ : IntegrableOn (vertExt h g) A₃ volume := by
    have hmp := measurePreserving_add_right (volume : Measure (EuclideanSpace ℝ (Fin 3))) (-e₂)
    have hemb := (Homeomorph.addRight (-e₂)).measurableEmbedding
    have hcomp : IntegrableOn (fun x ↦ g (x + -e₂))
        ((· + -e₂) ⁻¹' extPeriodicBox L₁ L₂ h) volume :=
      (hmp.integrableOn_comp_preimage hemb).mpr hg_int
    have hsub : A₃ ⊆ (· + -e₂) ⁻¹' extPeriodicBox L₁ L₂ h := by
      intro x ⟨hx_ext, hx_ge⟩
      rw [mem_extOpenPeriodicBox_iff] at hx_ext
      change h ≤ x 2 at hx_ge
      have he0 : e₂ 0 = 0 := by simp [e₂]
      have he1 : e₂ 1 = 0 := by simp [e₂]
      have he2 : e₂ 2 = 2 * h := by simp [e₂]
      simp only [mem_preimage, mem_extPeriodicBox, PiLp.add_apply, PiLp.neg_apply]
      exact ⟨⟨⟨by linarith [hx_ext.1.1.1], by linarith [hx_ext.1.1.2]⟩,
        ⟨by linarith [hx_ext.1.2.1], by linarith [hx_ext.1.2.2]⟩⟩,
        by linarith, by linarith [hx_ext.2.2]⟩
    refine (hcomp.mono_set hsub).congr_fun (fun x hx ↦ ?_) ?_
    · have hxge : h ≤ x 2 := hx.2
      have hgt : -h < x 2 := by linarith
      have hlt : ¬ x 2 < h := not_lt.mpr hxge
      simp [vertExt, not_le.mpr hgt, hlt, sub_eq_add_neg, e₂]
    · exact ((PaperLib.Analysis.Fourier.isOpen_extOpenPeriodicBox _ _).measurableSet.inter
        (measurableSet_le measurable_const
          (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.measurable))
  change IntegrableOn (vertExt h g) E volume
  exact ((hI₁.union hI₂).union hI₃).mono_set hcov

private lemma isAeBoxPeriodicOnExt_vertExt {L₁ L₂ h : ℝ} (hh : 0 < h)
    {g : EuclideanSpace ℝ (Fin 3) → ℝ} (hg_per : IsAeBoxPeriodicOnExt L₁ L₂ h g) :
    PaperLib.Analysis.Fourier.IsAeBoxPeriodicOnExt (perBoxOrigin h) (perBoxPeriod L₁ L₂ h)
      (vertExt h g) := by
  intro n
  let S := PaperLib.Analysis.Fourier.extSubBox (perBoxOrigin h) (perBoxPeriod L₁ L₂ h) n
  let e₂ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 (2 * h)
  have hS_sub_ext : S ⊆
      PaperLib.Analysis.Fourier.extOpenPeriodicBox (perBoxOrigin h) (perBoxPeriod L₁ L₂ h) :=
    inter_subset_left
  have hS_shift_mem : ∀ x ∈ S, x - boxShiftVec L₁ L₂ h n ∈ periodicBox L₁ L₂ h := fun x hx ↦ by
    have hx2 := hx.2
    rw [mem_ofPred_eq, ← periodicBox_eq_openPeriodicBox] at hx2
    exact hx2
  have hS_shift_eq (x : EuclideanSpace ℝ (Fin 3)) (hx : x ∈ S) :
      vertExt h g (x - boxShiftVec L₁ L₂ h n) = g (x - boxShiftVec L₁ L₂ h n) := by
    let y := x - boxShiftVec L₁ L₂ h n
    change vertExt h g y = g y
    have hy : y ∈ periodicBox L₁ L₂ h := hS_shift_mem x hx
    rw [mem_periodicBox] at hy
    dsimp only [vertExt]
    split_ifs with h1 h2
    · exfalso; linarith [hy.2.1]
    · rfl
    · exfalso; exact h2 hy.2.2
  have hn2 : n 2 = 0 ∨ n 2 = 1 ∨ n 2 = 2 := by
    have hlt := (n 2).isLt
    omega
  rcases hn2 with hn0 | hn1 | hn2
  · have hS_sub : S ⊆
        PaperLib.Analysis.Fourier.extOpenPeriodicBox (perBoxOrigin h) (perBoxPeriod L₁ L₂ h) ∩
          {x | x 2 < 0} := fun x hx ↦ by
      refine ⟨hS_sub_ext hx, ?_⟩
      have hm := hS_shift_mem x hx
      rw [mem_periodicBox] at hm
      have hv : boxShiftVec L₁ L₂ h n 2 = -(2 * h) := by
        simp [boxShiftVec_apply, hn0, perBoxPeriod_two]
      have hx2 := hm.2.2
      simp only [PiLp.sub_apply] at hx2
      change x 2 < 0
      linarith [hx2, hv]
    have hshift_eq (x : EuclideanSpace ℝ (Fin 3)) :
        x - boxShiftVec L₁ L₂ h n = (x + e₂) - boxShiftVec L₁ L₂ h ![n 0, n 1, 1] := by
      ext j
      fin_cases j
      · simp [e₂, boxShiftVec_apply, EuclideanSpace.single]
      · simp [e₂, boxShiftVec_apply, EuclideanSpace.single]
      · simp [e₂, boxShiftVec_apply, hn0, EuclideanSpace.single]
    have hmaps : MapsTo (fun x ↦ x + e₂) S (extSubBox L₁ L₂ h ![n 0, n 1, 1]) := by
      intro x hx
      refine ⟨?_, ?_⟩
      · have hx1 := hx.1
        rw [mem_extOpenPeriodicBox_iff] at hx1
        have hm := hS_shift_mem x hx
        rw [mem_periodicBox] at hm
        have hv : boxShiftVec L₁ L₂ h n 2 = -(2 * h) := by
          simp [boxShiftVec_apply, hn0, perBoxPeriod_two]
        simp only [PiLp.sub_apply] at hm
        have he0 : e₂ 0 = 0 := by simp [e₂]
        have he1 : e₂ 1 = 0 := by simp [e₂]
        have he2 : e₂ 2 = 2 * h := by simp [e₂]
        simp only [mem_extPeriodicBox, PiLp.add_apply]
        exact ⟨⟨⟨by linarith [hx1.1.1.1], by linarith [hx1.1.1.2]⟩,
          ⟨by linarith [hx1.1.2.1], by linarith [hx1.1.2.2]⟩⟩,
          by linarith [hm.2.1, hv], by linarith [hm.2.2, hv]⟩
      · change x + e₂ - boxShiftVec L₁ L₂ h ![n 0, n 1, 1] ∈ periodicBox L₁ L₂ h
        rw [← hshift_eq x]
        exact hS_shift_mem x hx
    have hS_meas : MeasurableSet S :=
      (PaperLib.Analysis.Fourier.isOpen_extSubBox
        (perBoxOrigin h) (perBoxPeriod L₁ L₂ h) n).measurableSet
    have hper := ae_restrict_comp_add hS_meas
      (isOpen_extSubBox L₁ L₂ h ![n 0, n 1, 1]).measurableSet hmaps (hg_per ![n 0, n 1, 1])
    have hae := ae_restrict_of_ae_restrict_of_subset hS_sub (vertExt_ae_eq_strip_neg hh hg_per)
    have hmemS : ∀ᵐ x ∂volume.restrict S, x ∈ S := ae_restrict_mem hS_meas
    filter_upwards [hae, hper, hmemS] with x hx_v hx_p hxS
    change vertExt h g x = vertExt h g (x - boxShiftVec L₁ L₂ h n)
    rw [hx_v, hS_shift_eq x hxS, hshift_eq x, hx_p]
  · have hS_sub : S ⊆ extSubBox L₁ L₂ h n := fun x hx ↦ by
      refine ⟨?_, hS_shift_mem x hx⟩
      have hx1 := hx.1
      rw [mem_extOpenPeriodicBox_iff] at hx1
      have hm := hS_shift_mem x hx
      rw [mem_periodicBox] at hm
      have hv : boxShiftVec L₁ L₂ h n 2 = 0 := by
        simp [boxShiftVec_apply, hn1]
      simp only [PiLp.sub_apply] at hm
      simp only [mem_extPeriodicBox]
      exact ⟨hx1.1, by linarith [hm.2.1, hv], by linarith [hm.2.2, hv]⟩
    have hS_meas : MeasurableSet S :=
      (PaperLib.Analysis.Fourier.isOpen_extSubBox
        (perBoxOrigin h) (perBoxPeriod L₁ L₂ h) n).measurableSet
    have hae := ae_restrict_of_ae_restrict_of_subset (hS_sub.trans inter_subset_left)
      (vertExt_ae_eq_strip0 hg_per)
    have hper := ae_restrict_of_ae_restrict_of_subset hS_sub (hg_per n)
    have hmemS : ∀ᵐ x ∂volume.restrict S, x ∈ S := ae_restrict_mem hS_meas
    filter_upwards [hae, hper, hmemS] with x hx_v hx_p hxS
    change vertExt h g x = vertExt h g (x - boxShiftVec L₁ L₂ h n)
    rw [hx_v, hS_shift_eq x hxS, hx_p]
  · have hS_sub : S ⊆
        PaperLib.Analysis.Fourier.extOpenPeriodicBox (perBoxOrigin h) (perBoxPeriod L₁ L₂ h) ∩
          {x | 0 < x 2} := fun x hx ↦ by
      refine ⟨hS_sub_ext hx, ?_⟩
      have hm := hS_shift_mem x hx
      rw [mem_periodicBox] at hm
      have hv : boxShiftVec L₁ L₂ h n 2 = 2 * h := by
        simp [boxShiftVec_apply, hn2, perBoxPeriod_two]
      have hx2 := hm.2.1
      simp only [PiLp.sub_apply] at hx2
      change 0 < x 2
      linarith [hx2, hv]
    have hshift_eq (x : EuclideanSpace ℝ (Fin 3)) :
        x - boxShiftVec L₁ L₂ h n = (x - e₂) - boxShiftVec L₁ L₂ h ![n 0, n 1, 1] := by
      ext j
      fin_cases j
      · simp [e₂, boxShiftVec_apply, EuclideanSpace.single]
      · simp [e₂, boxShiftVec_apply, EuclideanSpace.single]
      · simp [e₂, boxShiftVec_apply, hn2, EuclideanSpace.single]
    have hmaps : MapsTo (fun x ↦ x - e₂) S (extSubBox L₁ L₂ h ![n 0, n 1, 1]) := by
      intro x hx
      refine ⟨?_, ?_⟩
      · have hx1 := hx.1
        rw [mem_extOpenPeriodicBox_iff] at hx1
        have hm := hS_shift_mem x hx
        rw [mem_periodicBox] at hm
        have hv : boxShiftVec L₁ L₂ h n 2 = 2 * h := by
          simp [boxShiftVec_apply, hn2, perBoxPeriod_two]
        simp only [PiLp.sub_apply] at hm
        have he0 : e₂ 0 = 0 := by simp [e₂]
        have he1 : e₂ 1 = 0 := by simp [e₂]
        have he2 : e₂ 2 = 2 * h := by simp [e₂]
        simp only [mem_extPeriodicBox, PiLp.sub_apply]
        exact ⟨⟨⟨by linarith [hx1.1.1.1], by linarith [hx1.1.1.2]⟩,
          ⟨by linarith [hx1.1.2.1], by linarith [hx1.1.2.2]⟩⟩,
          by linarith [hm.2.1, hv], by linarith [hm.2.2, hv]⟩
      · change x - e₂ - boxShiftVec L₁ L₂ h ![n 0, n 1, 1] ∈ periodicBox L₁ L₂ h
        rw [← hshift_eq x]
        exact hS_shift_mem x hx
    have hS_meas : MeasurableSet S :=
      (PaperLib.Analysis.Fourier.isOpen_extSubBox
        (perBoxOrigin h) (perBoxPeriod L₁ L₂ h) n).measurableSet
    have hper := ae_restrict_comp_sub hS_meas
      (isOpen_extSubBox L₁ L₂ h ![n 0, n 1, 1]).measurableSet hmaps (hg_per ![n 0, n 1, 1])
    have hae := ae_restrict_of_ae_restrict_of_subset hS_sub (vertExt_ae_eq_strip_pos hh hg_per)
    have hmemS : ∀ᵐ x ∂volume.restrict S, x ∈ S := ae_restrict_mem hS_meas
    filter_upwards [hae, hper, hmemS] with x hx_v hx_p hxS
    change vertExt h g x = vertExt h g (x - boxShiftVec L₁ L₂ h n)
    rw [hx_v, hS_shift_eq x hxS, hshift_eq x, hx_p]

private lemma integrable_mul_vertExt {L₁ L₂ h : ℝ} {ψ g : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hψ_cont : Continuous ψ) (hψ_cs : HasCompactSupport ψ)
    (hψ_sub : tsupport ψ ⊆
      PaperLib.Analysis.Fourier.extOpenPeriodicBox (perBoxOrigin h) (perBoxPeriod L₁ L₂ h))
    (hg_int : IntegrableOn (vertExt h g)
      (PaperLib.Analysis.Fourier.extOpenPeriodicBox (perBoxOrigin h) (perBoxPeriod L₁ L₂ h))
      volume) :
    Integrable (fun x ↦ ψ x * vertExt h g x) volume := by
  let E := PaperLib.Analysis.Fourier.extOpenPeriodicBox (perBoxOrigin h) (perBoxPeriod L₁ L₂ h)
  obtain ⟨C, hC⟩ := hψ_cont.bounded_above_of_compact_support hψ_cs
  have hint_on : IntegrableOn (fun x ↦ ψ x * vertExt h g x) E volume := by
    refine (hg_int.norm.const_mul C).mono'
      (hψ_cont.aestronglyMeasurable.mul hg_int.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)
  refine hint_on.integrable_of_ae_notMem_eq_zero (Filter.Eventually.of_forall fun x hx ↦ ?_)
  have h0 : ψ x = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hψ_sub hm)
  rw [h0, zero_mul]

private def vertChiNeg (h t : ℝ) : ℝ := 1 - Real.smoothTransition ((t + 3 * h / 2) / (h / 2))

private def vertChiPos (h t : ℝ) : ℝ := Real.smoothTransition ((t - h) / (h / 2))

private def vertChiMid (h t : ℝ) : ℝ := 1 - vertChiNeg h t - vertChiPos h t

private lemma contDiff_vertChiNeg (h : ℝ) : ContDiff ℝ ∞ (vertChiNeg h) :=
  contDiff_const.sub (Real.smoothTransition.contDiff.comp
    ((contDiff_id.add contDiff_const).div_const (h / 2)))

private lemma contDiff_vertChiPos (h : ℝ) : ContDiff ℝ ∞ (vertChiPos h) :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const (h / 2))

private lemma contDiff_vertChiMid (h : ℝ) : ContDiff ℝ ∞ (vertChiMid h) :=
  (contDiff_const.sub (contDiff_vertChiNeg h)).sub (contDiff_vertChiPos h)

private lemma hasWeakLineDerivOn_vertExt_neg {L₁ L₂ h : ℝ} (hh : 0 < h)
    {f df : EuclideanSpace ℝ (Fin 3) → ℝ} {j : Fin 3}
    (hwd : HasWeakLineDerivOn volume (extPeriodicBoxOpens L₁ L₂ h) f df
      (EuclideanSpace.single j 1))
    (hf_per : IsAeBoxPeriodicOnExt L₁ L₂ h f)
    (hdf_per : IsAeBoxPeriodicOnExt L₁ L₂ h df) :
    HasWeakLineDerivOn volume
      ⟨PaperLib.Analysis.Fourier.extOpenPeriodicBox (perBoxOrigin h) (perBoxPeriod L₁ L₂ h) ∩
        {x | x 2 < 0},
        (PaperLib.Analysis.Fourier.isOpen_extOpenPeriodicBox _ _).inter
          (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous continuous_const)⟩
      (vertExt h f) (vertExt h df) (EuclideanSpace.single j 1) := by
  let e₂ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 (2 * h)
  have hmaps : MapsTo (· + e₂)
      (PaperLib.Analysis.Fourier.extOpenPeriodicBox (perBoxOrigin h) (perBoxPeriod L₁ L₂ h) ∩
        {x | x 2 < 0})
      (extPeriodicBox L₁ L₂ h) := by
    intro x ⟨hx_ext, hx_neg⟩
    rw [mem_extOpenPeriodicBox_iff] at hx_ext
    change x 2 < 0 at hx_neg
    have he0 : e₂ 0 = 0 := by simp [e₂]
    have he1 : e₂ 1 = 0 := by simp [e₂]
    have he2 : e₂ 2 = 2 * h := by simp [e₂]
    simp only [mem_extPeriodicBox, PiLp.add_apply]
    exact ⟨⟨⟨by linarith [hx_ext.1.1.1], by linarith [hx_ext.1.1.2]⟩,
      ⟨by linarith [hx_ext.1.2.1], by linarith [hx_ext.1.2.2]⟩⟩,
      by linarith [hx_ext.2.1], by linarith⟩
  exact ((hwd.comp_add_right hmaps).congr_ae
    (vertExt_ae_eq_strip_neg hh hf_per).symm).congr_ae_deriv
    (vertExt_ae_eq_strip_neg hh hdf_per).symm

private lemma hasWeakLineDerivOn_vertExt_pos {L₁ L₂ h : ℝ} (hh : 0 < h)
    {f df : EuclideanSpace ℝ (Fin 3) → ℝ} {j : Fin 3}
    (hwd : HasWeakLineDerivOn volume (extPeriodicBoxOpens L₁ L₂ h) f df
      (EuclideanSpace.single j 1))
    (hf_per : IsAeBoxPeriodicOnExt L₁ L₂ h f)
    (hdf_per : IsAeBoxPeriodicOnExt L₁ L₂ h df) :
    HasWeakLineDerivOn volume
      ⟨PaperLib.Analysis.Fourier.extOpenPeriodicBox (perBoxOrigin h) (perBoxPeriod L₁ L₂ h) ∩
        {x | 0 < x 2},
        (PaperLib.Analysis.Fourier.isOpen_extOpenPeriodicBox _ _).inter
          (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous)⟩
      (vertExt h f) (vertExt h df) (EuclideanSpace.single j 1) := by
  let e₂ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 (2 * h)
  have hmaps : MapsTo (· + -e₂)
      (PaperLib.Analysis.Fourier.extOpenPeriodicBox (perBoxOrigin h) (perBoxPeriod L₁ L₂ h) ∩
        {x | 0 < x 2})
      (extPeriodicBox L₁ L₂ h) := by
    intro x ⟨hx_ext, hx_pos⟩
    rw [mem_extOpenPeriodicBox_iff] at hx_ext
    change 0 < x 2 at hx_pos
    have he0 : e₂ 0 = 0 := by simp [e₂]
    have he1 : e₂ 1 = 0 := by simp [e₂]
    have he2 : e₂ 2 = 2 * h := by simp [e₂]
    simp only [mem_extPeriodicBox, PiLp.add_apply, PiLp.neg_apply]
    exact ⟨⟨⟨by linarith [hx_ext.1.1.1], by linarith [hx_ext.1.1.2]⟩,
      ⟨by linarith [hx_ext.1.2.1], by linarith [hx_ext.1.2.2]⟩⟩,
      by linarith, by linarith [hx_ext.2.2]⟩
  have hf_s := (vertExt_ae_eq_strip_pos hh hf_per).symm
  have hdf_s := (vertExt_ae_eq_strip_pos hh hdf_per).symm
  simp only [sub_eq_add_neg] at hf_s hdf_s
  exact ((hwd.comp_add_right hmaps).congr_ae hf_s).congr_ae_deriv hdf_s

private lemma tsupport_vertChiNeg_mul {L₁ L₂ h : ℝ} (hh : 0 < h)
    {φ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hφ_sub : tsupport φ ⊆
      PaperLib.Analysis.Fourier.extOpenPeriodicBox (perBoxOrigin h) (perBoxPeriod L₁ L₂ h)) :
    tsupport (fun x ↦ vertChiNeg h (x 2) * φ x) ⊆
      PaperLib.Analysis.Fourier.extOpenPeriodicBox (perBoxOrigin h) (perBoxPeriod L₁ L₂ h) ∩
        {x | x 2 < 0} := by
  have hc2 : Continuous fun x : EuclideanSpace ℝ (Fin 3) ↦ x 2 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous
  have hts : tsupport (fun x ↦ vertChiNeg h (x 2) * φ x) ⊆
      {x : EuclideanSpace ℝ (Fin 3) | x 2 ≤ -h} := by
    refine closure_minimal (fun x hx ↦ ?_) (isClosed_le hc2 continuous_const)
    rw [Function.mem_support] at hx
    by_contra hnot
    rw [mem_ofPred_eq, not_le] at hnot
    have h1 : 1 ≤ (x 2 + 3 * h / 2) / (h / 2) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    exact hx (by simp [vertChiNeg, Real.smoothTransition.one_of_one_le h1])
  intro x hx
  have hts_r : tsupport (fun y ↦ vertChiNeg h (y 2) * φ y) ⊆ tsupport φ :=
    tsupport_mul_subset_right
  exact ⟨hφ_sub (hts_r hx), lt_of_le_of_lt (hts hx) (neg_lt_zero.mpr hh)⟩

private lemma tsupport_vertChiPos_mul {L₁ L₂ h : ℝ} (hh : 0 < h)
    {φ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hφ_sub : tsupport φ ⊆
      PaperLib.Analysis.Fourier.extOpenPeriodicBox (perBoxOrigin h) (perBoxPeriod L₁ L₂ h)) :
    tsupport (fun x ↦ vertChiPos h (x 2) * φ x) ⊆
      PaperLib.Analysis.Fourier.extOpenPeriodicBox (perBoxOrigin h) (perBoxPeriod L₁ L₂ h) ∩
        {x | 0 < x 2} := by
  have hc2 : Continuous fun x : EuclideanSpace ℝ (Fin 3) ↦ x 2 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous
  have hts : tsupport (fun x ↦ vertChiPos h (x 2) * φ x) ⊆
      {x : EuclideanSpace ℝ (Fin 3) | h ≤ x 2} := by
    refine closure_minimal (fun x hx ↦ ?_) (isClosed_le continuous_const hc2)
    rw [Function.mem_support] at hx
    by_contra hnot
    rw [mem_ofPred_eq, not_le] at hnot
    have h1 : (x 2 - h) / (h / 2) ≤ 0 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    exact hx (by simp [vertChiPos, Real.smoothTransition.zero_of_nonpos h1])
  intro x hx
  have hts_r : tsupport (fun y ↦ vertChiPos h (y 2) * φ y) ⊆ tsupport φ :=
    tsupport_mul_subset_right
  exact ⟨hφ_sub (hts_r hx), lt_of_lt_of_le hh (hts hx)⟩

private lemma tsupport_vertChiMid_mul {L₁ L₂ h : ℝ} (hh : 0 < h)
    {φ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hφ_sub : tsupport φ ⊆
      PaperLib.Analysis.Fourier.extOpenPeriodicBox (perBoxOrigin h) (perBoxPeriod L₁ L₂ h)) :
    tsupport (fun x ↦ vertChiMid h (x 2) * φ x) ⊆ extPeriodicBox L₁ L₂ h := by
  have hc2 : Continuous fun x : EuclideanSpace ℝ (Fin 3) ↦ x 2 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous
  have hts : tsupport (fun x ↦ vertChiMid h (x 2) * φ x) ⊆
      {x : EuclideanSpace ℝ (Fin 3) | -3 * h / 2 ≤ x 2 ∧ x 2 ≤ 3 * h / 2} := by
    refine closure_minimal (fun x hx ↦ ?_)
      ((isClosed_le continuous_const hc2).inter (isClosed_le hc2 continuous_const))
    rw [Function.mem_support] at hx
    by_contra hnot
    rw [mem_ofPred_eq, not_and_or, not_le, not_le] at hnot
    have h0 : vertChiMid h (x 2) = 0 := by
      rcases hnot with hlt | hgt
      · have h1 : (x 2 + 3 * h / 2) / (h / 2) ≤ 0 := by rw [div_le_iff₀ (by positivity)]; linarith
        have h2 : (x 2 - h) / (h / 2) ≤ 0 := by rw [div_le_iff₀ (by positivity)]; linarith
        simp [vertChiMid, vertChiNeg, vertChiPos, Real.smoothTransition.zero_of_nonpos h1,
          Real.smoothTransition.zero_of_nonpos h2]
      · have h1 : 1 ≤ (x 2 + 3 * h / 2) / (h / 2) := by rw [le_div_iff₀ (by positivity)]; linarith
        have h2 : 1 ≤ (x 2 - h) / (h / 2) := by rw [le_div_iff₀ (by positivity)]; linarith
        simp [vertChiMid, vertChiNeg, vertChiPos, Real.smoothTransition.one_of_one_le h1,
          Real.smoothTransition.one_of_one_le h2]
    exact hx (by simp [h0])
  intro x hx
  have hts_r : tsupport (fun y ↦ vertChiMid h (y 2) * φ y) ⊆ tsupport φ :=
    tsupport_mul_subset_right
  have hxE := hφ_sub (hts_r hx)
  rw [mem_extOpenPeriodicBox_iff] at hxE
  have hxb := hts hx
  simp only [mem_extPeriodicBox]
  exact ⟨hxE.1, by linarith [hxb.1], by linarith [hxb.2]⟩

private lemma hasWeakLineDerivOn_vertExt {L₁ L₂ h : ℝ} (hh : 0 < h)
    {f df : EuclideanSpace ℝ (Fin 3) → ℝ} {j : Fin 3}
    (hwd : HasWeakLineDerivOn volume (extPeriodicBoxOpens L₁ L₂ h) f df
      (EuclideanSpace.single j 1))
    (hf_int : IntegrableOn f (extPeriodicBox L₁ L₂ h) volume)
    (hdf_int : IntegrableOn df (extPeriodicBox L₁ L₂ h) volume)
    (hf_per : IsAeBoxPeriodicOnExt L₁ L₂ h f)
    (hdf_per : IsAeBoxPeriodicOnExt L₁ L₂ h df) :
    HasWeakLineDerivOn volume
      (PaperLib.Analysis.Fourier.extOpenPeriodicBoxOpens (perBoxOrigin h) (perBoxPeriod L₁ L₂ h))
      (vertExt h f) (vertExt h df) (EuclideanSpace.single j 1) := by
  let a := perBoxOrigin h
  let L := perBoxPeriod L₁ L₂ h
  let E := PaperLib.Analysis.Fourier.extOpenPeriodicBox a L
  have hf_ext_int := integrableOn_vertExt hh hf_int
  have hdf_ext_int := integrableOn_vertExt hh hdf_int
  rw [hasWeakLineDerivOn_iff hf_ext_int.locallyIntegrableOn hdf_ext_int.locallyIntegrableOn]
  intro φ hφ_sm hφ_cs hφ_sub
  have hc2 : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 2) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff
  let φneg : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ vertChiNeg h (x 2) * φ x
  let φmid : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ vertChiMid h (x 2) * φ x
  let φpos : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ vertChiPos h (x 2) * φ x
  have hφneg_sm : ContDiff ℝ ∞ φneg := ((contDiff_vertChiNeg h).comp hc2).mul hφ_sm
  have hφmid_sm : ContDiff ℝ ∞ φmid := ((contDiff_vertChiMid h).comp hc2).mul hφ_sm
  have hφpos_sm : ContDiff ℝ ∞ φpos := ((contDiff_vertChiPos h).comp hc2).mul hφ_sm
  have hφneg_sub := tsupport_vertChiNeg_mul hh hφ_sub
  have hφpos_sub := tsupport_vertChiPos_mul hh hφ_sub
  have hφmid_sub := tsupport_vertChiMid_mul hh hφ_sub
  let SnegOpens : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3)) :=
    ⟨E ∩ {x | x 2 < 0},
      (PaperLib.Analysis.Fourier.isOpen_extOpenPeriodicBox a L).inter
        (isOpen_lt hc2.continuous continuous_const)⟩
  let SposOpens : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3)) :=
    ⟨E ∩ {x | 0 < x 2},
      (PaperLib.Analysis.Fourier.isOpen_extOpenPeriodicBox a L).inter
        (isOpen_lt continuous_const hc2.continuous)⟩
  have hwd_mid : HasWeakLineDerivOn volume (extPeriodicBoxOpens L₁ L₂ h) (vertExt h f)
      (vertExt h df) (EuclideanSpace.single j 1) :=
    (hwd.congr_ae (vertExt_ae_eq_strip0 hf_per).symm).congr_ae_deriv
      (vertExt_ae_eq_strip0 hdf_per).symm
  have hibp_neg := (hasWeakLineDerivOn_vertExt_neg hh hwd hf_per hdf_per)
    |>.integral_lineDeriv_smul_eq_neg_integral_smul
    (⟨φneg, hφneg_sm, hφ_cs.mul_left, hφneg_sub⟩ : 𝓓(SnegOpens, ℝ))
  have hibp_mid := hwd_mid.integral_lineDeriv_smul_eq_neg_integral_smul
    (⟨φmid, hφmid_sm, hφ_cs.mul_left, hφmid_sub⟩ : 𝓓(extPeriodicBoxOpens L₁ L₂ h, ℝ))
  have hibp_pos := (hasWeakLineDerivOn_vertExt_pos hh hwd hf_per hdf_per)
    |>.integral_lineDeriv_smul_eq_neg_integral_smul
    (⟨φpos, hφpos_sm, hφ_cs.mul_left, hφpos_sub⟩ : 𝓓(SposOpens, ℝ))
  have hld_cont {ψ : EuclideanSpace ℝ (Fin 3) → ℝ} (hψ : ContDiff ℝ ∞ ψ) :
      Continuous fun x ↦ lineDeriv ℝ ψ x (EuclideanSpace.single j 1) := by
    have heq : (fun x ↦ lineDeriv ℝ ψ x (EuclideanSpace.single j 1)) =
        fun x ↦ fderiv ℝ ψ x (EuclideanSpace.single j 1) :=
      funext fun x ↦ ((hψ.differentiable (by simp)).differentiableAt).lineDeriv_eq_fderiv
    rw [heq]
    exact (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hld_ts {ψ : EuclideanSpace ℝ (Fin 3) → ℝ} :
      tsupport (fun x ↦ lineDeriv ℝ ψ x (EuclideanSpace.single j 1)) ⊆ tsupport ψ :=
    closure_minimal (fun x hx ↦ by
      by_contra hnot
      exact hx (lineDeriv_of_notMem_tsupport hnot (EuclideanSpace.single j 1))) isClosed_closure
  have hld_cs {ψ : EuclideanSpace ℝ (Fin 3) → ℝ} (hψ_cs : HasCompactSupport ψ) :
      HasCompactSupport fun x ↦ lineDeriv ℝ ψ x (EuclideanSpace.single j 1) :=
    hψ_cs.of_isClosed_subset isClosed_closure hld_ts
  have hE_neg : tsupport φneg ⊆ E := hφneg_sub.trans inter_subset_left
  have hE_mid : tsupport φmid ⊆ E := hφmid_sub.trans fun x hx ↦ by
    rw [mem_extPeriodicBox] at hx
    rw [mem_extOpenPeriodicBox_iff]
    exact ⟨hx.1, by linarith [hx.2.1], by linarith [hx.2.2]⟩
  have hE_pos : tsupport φpos ⊆ E := hφpos_sub.trans inter_subset_left
  have hint_l_neg := integrable_mul_vertExt (hld_cont hφneg_sm) (hld_cs hφ_cs.mul_left)
    (hld_ts.trans hE_neg) hf_ext_int
  have hint_l_mid := integrable_mul_vertExt (hld_cont hφmid_sm) (hld_cs hφ_cs.mul_left)
    (hld_ts.trans hE_mid) hf_ext_int
  have hint_l_pos := integrable_mul_vertExt (hld_cont hφpos_sm) (hld_cs hφ_cs.mul_left)
    (hld_ts.trans hE_pos) hf_ext_int
  have hint_r_neg := integrable_mul_vertExt hφneg_sm.continuous hφ_cs.mul_left hE_neg hdf_ext_int
  have hint_r_mid := integrable_mul_vertExt hφmid_sm.continuous hφ_cs.mul_left hE_mid hdf_ext_int
  have hint_r_pos := integrable_mul_vertExt hφpos_sm.continuous hφ_cs.mul_left hE_pos hdf_ext_int
  have hsum_φ (x : EuclideanSpace ℝ (Fin 3)) : φneg x + φmid x + φpos x = φ x := by
    simp only [φneg, φmid, φpos, vertChiMid]; ring
  have hsum_ld (x : EuclideanSpace ℝ (Fin 3)) :
      lineDeriv ℝ φneg x (EuclideanSpace.single j 1) +
        lineDeriv ℝ φmid x (EuclideanSpace.single j 1) +
        lineDeriv ℝ φpos x (EuclideanSpace.single j 1) =
        lineDeriv ℝ φ x (EuclideanSpace.single j 1) := by
    have d1 : DifferentiableAt ℝ φneg x := (hφneg_sm.differentiable (by simp)).differentiableAt
    have d2 : DifferentiableAt ℝ φmid x := (hφmid_sm.differentiable (by simp)).differentiableAt
    have d3 : DifferentiableAt ℝ φpos x := (hφpos_sm.differentiable (by simp)).differentiableAt
    have heq : (fun y ↦ φneg y + φmid y + φpos y) = φ := funext hsum_φ
    have hd : HasFDerivAt φ (fderiv ℝ φneg x + fderiv ℝ φmid x + fderiv ℝ φpos x) x := by
      rw [← heq]
      exact (d1.hasFDerivAt.add d2.hasFDerivAt).add d3.hasFDerivAt
    have dφ : DifferentiableAt ℝ φ x := (hφ_sm.differentiable (by simp)).differentiableAt
    rw [dφ.lineDeriv_eq_fderiv, d1.lineDeriv_eq_fderiv, d2.lineDeriv_eq_fderiv,
      d3.lineDeriv_eq_fderiv, hd.fderiv]
    simp
  have hlhs_add : ∫ x, lineDeriv ℝ φ x (EuclideanSpace.single j 1) • vertExt h f x =
      (∫ x, lineDeriv ℝ φneg x (EuclideanSpace.single j 1) • vertExt h f x) +
      (∫ x, lineDeriv ℝ φmid x (EuclideanSpace.single j 1) • vertExt h f x) +
      (∫ x, lineDeriv ℝ φpos x (EuclideanSpace.single j 1) • vertExt h f x) := by
    simp only [smul_eq_mul]
    have h12 : (∫ x, lineDeriv ℝ φneg x (EuclideanSpace.single j 1) * vertExt h f x) +
        (∫ x, lineDeriv ℝ φmid x (EuclideanSpace.single j 1) * vertExt h f x) =
        ∫ x, lineDeriv ℝ φneg x (EuclideanSpace.single j 1) * vertExt h f x +
          lineDeriv ℝ φmid x (EuclideanSpace.single j 1) * vertExt h f x :=
      (integral_add hint_l_neg hint_l_mid).symm
    have h123 : (∫ x, lineDeriv ℝ φneg x (EuclideanSpace.single j 1) * vertExt h f x +
          lineDeriv ℝ φmid x (EuclideanSpace.single j 1) * vertExt h f x) +
        (∫ x, lineDeriv ℝ φpos x (EuclideanSpace.single j 1) * vertExt h f x) =
        ∫ x, (lineDeriv ℝ φneg x (EuclideanSpace.single j 1) * vertExt h f x +
          lineDeriv ℝ φmid x (EuclideanSpace.single j 1) * vertExt h f x) +
          lineDeriv ℝ φpos x (EuclideanSpace.single j 1) * vertExt h f x :=
      (integral_add (hint_l_neg.add hint_l_mid) hint_l_pos).symm
    rw [h12, h123]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    have hx := hsum_ld x
    calc lineDeriv ℝ φ x (EuclideanSpace.single j 1) * vertExt h f x
        = (lineDeriv ℝ φneg x (EuclideanSpace.single j 1) +
            lineDeriv ℝ φmid x (EuclideanSpace.single j 1) +
            lineDeriv ℝ φpos x (EuclideanSpace.single j 1)) * vertExt h f x := by rw [← hx]
      _ = (lineDeriv ℝ φneg x (EuclideanSpace.single j 1) * vertExt h f x +
            lineDeriv ℝ φmid x (EuclideanSpace.single j 1) * vertExt h f x) +
            lineDeriv ℝ φpos x (EuclideanSpace.single j 1) * vertExt h f x := by ring
  have hrhs_add : ∫ x, φ x • vertExt h df x =
      (∫ x, φneg x • vertExt h df x) + (∫ x, φmid x • vertExt h df x) +
      (∫ x, φpos x • vertExt h df x) := by
    simp only [smul_eq_mul]
    have h12 : (∫ x, φneg x * vertExt h df x) + (∫ x, φmid x * vertExt h df x) =
        ∫ x, φneg x * vertExt h df x + φmid x * vertExt h df x :=
      (integral_add hint_r_neg hint_r_mid).symm
    have h123 : (∫ x, φneg x * vertExt h df x + φmid x * vertExt h df x) +
        (∫ x, φpos x * vertExt h df x) =
        ∫ x, (φneg x * vertExt h df x + φmid x * vertExt h df x) +
          φpos x * vertExt h df x :=
      (integral_add (hint_r_neg.add hint_r_mid) hint_r_pos).symm
    rw [h12, h123]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    have hx := hsum_φ x
    calc φ x * vertExt h df x
        = (φneg x + φmid x + φpos x) * vertExt h df x := by rw [← hx]
      _ = (φneg x * vertExt h df x + φmid x * vertExt h df x) + φpos x * vertExt h df x := by ring
  rw [hlhs_add, hrhs_add]
  have hneg' : ∫ x, lineDeriv ℝ φneg x (EuclideanSpace.single j 1) • vertExt h f x =
      -∫ x, φneg x • vertExt h df x := hibp_neg
  have hmid' : ∫ x, lineDeriv ℝ φmid x (EuclideanSpace.single j 1) • vertExt h f x =
      -∫ x, φmid x • vertExt h df x := hibp_mid
  have hpos' : ∫ x, lineDeriv ℝ φpos x (EuclideanSpace.single j 1) • vertExt h f x =
      -∫ x, φpos x • vertExt h df x := hibp_pos
  rw [hneg', hmid', hpos']
  ring

/-! ### 3. Periodic integration by parts, Fourier differentiation, and Sobolev mode bounds -/

/-- Periodic integration by parts against a smooth periodic scalar test function `e`. -/
theorem setIntegral_periodicBox_ibp_real {L₁ L₂ h : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (hh : 0 < h) {f e : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf : MemPeriodicDomainHk L₁ L₂ h 1 f) (hf_per : IsAeBoxPeriodicOnExt L₁ L₂ h f)
    (he_smooth : ContDiff ℝ ∞ e) (he_per : IsBoxPeriodic L₁ L₂ h e) (j : Fin 3) :
    ∫ x in periodicBox L₁ L₂ h, lineDeriv ℝ e x (EuclideanSpace.single j 1) * f x =
      -∫ x in periodicBox L₁ L₂ h, e x * weakPartialDeriv (periodicBox L₁ L₂ h) j f x := by
  let df := weakPartialDeriv (extPeriodicBox L₁ L₂ h) j f
  have hL_pos : ∀ i : Fin 3, 0 < perBoxPeriod L₁ L₂ h i := perBoxPeriod_pos hL₁ hL₂ hh
  have hvol_ext : IsFiniteMeasure (volume.restrict (extPeriodicBox L₁ L₂ h)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact volume_extPeriodicBox_lt_top L₁ L₂ h⟩
  have hf_int : IntegrableOn f (extPeriodicBox L₁ L₂ h) volume :=
    ((memDomainHk_zero_iff_memLp (isOpen_extPeriodicBox L₁ L₂ h)).mp
      (hf.2.mono zero_le_one)).integrable one_le_two
  have hdf_int : IntegrableOn df (extPeriodicBox L₁ L₂ h) volume :=
    ((memDomainHk_zero_iff_memLp (isOpen_extPeriodicBox L₁ L₂ h)).mp
      (hf.2.weakPartialDeriv_mem j)).integrable one_le_two
  have hwd := perHasWeakLineDerivOn_weakPartialDeriv (isOpen_extPeriodicBox L₁ L₂ h) hf.2 j
  have hdf_per := isAeBoxPeriodicOnExt_weakPartialDeriv_ext hf hf_per j
  have hwd_ext := hasWeakLineDerivOn_vertExt hh hwd hf_int hdf_int hf_per hdf_per
  have hibp := PaperLib.Analysis.Fourier.setIntegral_openPeriodicBox_ibp hL_pos hwd_ext
    (integrableOn_vertExt hh hf_int) (integrableOn_vertExt hh hdf_int)
    (isAeBoxPeriodicOnExt_vertExt hh hf_per) he_smooth
    (isPeriodicOnBox_of_isBoxPeriodic he_per)
  rw [← periodicBox_eq_openPeriodicBox L₁ L₂ h] at hibp
  have hlhs : ∫ x in periodicBox L₁ L₂ h, lineDeriv ℝ e x (EuclideanSpace.single j 1) * f x =
      ∫ x in periodicBox L₁ L₂ h,
        lineDeriv ℝ e x (EuclideanSpace.single j 1) * vertExt h f x :=
    setIntegral_congr_fun (isOpen_periodicBox L₁ L₂ h).measurableSet fun x hx ↦ by
      rw [mem_periodicBox] at hx
      simp [vertExt, not_le.mpr hx.2.1, hx.2.2]
  have hrhs : ∫ x in periodicBox L₁ L₂ h, e x * vertExt h df x =
      ∫ x in periodicBox L₁ L₂ h, e x * weakPartialDeriv (periodicBox L₁ L₂ h) j f x := by
    have h1 : ∫ x in periodicBox L₁ L₂ h, e x * vertExt h df x =
        ∫ x in periodicBox L₁ L₂ h, e x * df x :=
      setIntegral_congr_fun (isOpen_periodicBox L₁ L₂ h).measurableSet fun x hx ↦ by
        rw [mem_periodicBox] at hx
        simp [vertExt, not_le.mpr hx.2.1, hx.2.2]
    rw [h1]
    exact integral_congr_ae
      ((weakPartialDeriv_periodicBox_ae_eq_ext hf j).symm.mono fun x hx ↦ congrArg (e x * ·) hx)
  rw [hlhs, hibp, hrhs]

/-- Fourier differentiation formula for periodic $H^1$ functions:
$\widehat{\partial_j f}(k) = i \omega_j(k) \hat f(k)$. -/
theorem boxFourierCoeff_weakPartialDeriv {L₁ L₂ h : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hf : MemPeriodicDomainHk L₁ L₂ h 1 f)
    (hf_per : IsAeBoxPeriodicOnExt L₁ L₂ h f) (j : Fin 3) (k : Fin 3 → ℤ) :
    boxFourierCoeff L₁ L₂ h (weakPartialDeriv (periodicBox L₁ L₂ h) j f) k =
      (Complex.I * (freqVec L₁ L₂ h k j : ℂ)) * boxFourierCoeff L₁ L₂ h f k := by
  let eC : EuclideanSpace ℝ (Fin 3) → ℂ := fun x ↦ starRingEnd ℂ (boxChar L₁ L₂ h k x)
  have heC_eq : eC = boxChar L₁ L₂ h (-k) := funext fun x ↦ (boxChar_neg L₁ L₂ h k x).symm
  have heC_smooth : ContDiff ℝ ∞ eC := heC_eq ▸ contDiff_boxChar L₁ L₂ h (-k)
  have heC_per : IsBoxPeriodic L₁ L₂ h eC := heC_eq ▸ isBoxPeriodic_boxChar hL₁ hL₂ hh (-k)
  let eRe : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ (eC x).re
  let eIm : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ (eC x).im
  have heRe_sm : ContDiff ℝ ∞ eRe := by
    change ContDiff ℝ ∞ (Complex.reCLM ∘ eC)
    exact Complex.reCLM.contDiff.comp heC_smooth
  have heIm_sm : ContDiff ℝ ∞ eIm := by
    change ContDiff ℝ ∞ (Complex.imCLM ∘ eC)
    exact Complex.imCLM.contDiff.comp heC_smooth
  have heRe_per : IsBoxPeriodic L₁ L₂ h eRe :=
    ⟨fun x ↦ congrArg Complex.re (heC_per.1 x), fun x ↦ congrArg Complex.re (heC_per.2.1 x),
     fun x ↦ congrArg Complex.re (heC_per.2.2 x)⟩
  have heIm_per : IsBoxPeriodic L₁ L₂ h eIm :=
    ⟨fun x ↦ congrArg Complex.im (heC_per.1 x), fun x ↦ congrArg Complex.im (heC_per.2.1 x),
     fun x ↦ congrArg Complex.im (heC_per.2.2 x)⟩
  have hld_re (x : EuclideanSpace ℝ (Fin 3)) :
      lineDeriv ℝ eRe x (EuclideanSpace.single j 1) =
        freqVec L₁ L₂ h k j * eIm x := by
    have h1 := (heC_smooth.differentiable (by simp) x).hasFDerivAt
    have h2 := (Complex.reCLM.hasFDerivAt.comp x h1).hasLineDerivAt (EuclideanSpace.single j 1)
    change lineDeriv ℝ (Complex.reCLM ∘ eC) x (EuclideanSpace.single j 1) = _
    rw [h2.lineDeriv]
    change (fderiv ℝ eC x (EuclideanSpace.single j 1)).re = _
    rw [heC_eq, fderiv_boxChar, freqVec_neg, Complex.ofReal_neg, mul_neg]
    simp [eIm, heC_eq]
  have hld_im (x : EuclideanSpace ℝ (Fin 3)) :
      lineDeriv ℝ eIm x (EuclideanSpace.single j 1) =
        -freqVec L₁ L₂ h k j * eRe x := by
    have h1 := (heC_smooth.differentiable (by simp) x).hasFDerivAt
    have h2 := (Complex.imCLM.hasFDerivAt.comp x h1).hasLineDerivAt (EuclideanSpace.single j 1)
    change lineDeriv ℝ (Complex.imCLM ∘ eC) x (EuclideanSpace.single j 1) = _
    rw [h2.lineDeriv]
    change (fderiv ℝ eC x (EuclideanSpace.single j 1)).im = _
    rw [heC_eq, fderiv_boxChar, freqVec_neg, Complex.ofReal_neg, mul_neg]
    simp [eRe, heC_eq]
  have hibp_re := setIntegral_periodicBox_ibp_real hL₁ hL₂ hh hf hf_per heRe_sm heRe_per j
  have hibp_im := setIntegral_periodicBox_ibp_real hL₁ hL₂ hh hf hf_per heIm_sm heIm_per j
  simp_rw [hld_re, mul_assoc, integral_const_mul] at hibp_re
  simp_rw [hld_im, mul_assoc, integral_const_mul] at hibp_im
  have hvol_fin : IsFiniteMeasure (volume.restrict (periodicBox L₁ L₂ h)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact volume_periodicBox_lt_top L₁ L₂ h⟩
  have hint_mul (u : EuclideanSpace ℝ (Fin 3) → ℝ)
      (hu : IntegrableOn u (periodicBox L₁ L₂ h) volume) :
      IntegrableOn (fun x ↦ eC x * (u x : ℂ)) (periodicBox L₁ L₂ h) volume := by
    refine ((Complex.ofRealCLM.integrable_comp hu).norm).mono'
      (heC_smooth.continuous.aestronglyMeasurable.mul
        (Complex.ofRealCLM.integrable_comp hu).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x ↦ ?_)
    simp [eC, norm_boxChar]
  have hf_int : IntegrableOn f (periodicBox L₁ L₂ h) volume :=
    ((memDomainHk_zero_iff_memLp (isOpen_periodicBox L₁ L₂ h)).mp
      (hf.1.mono zero_le_one)).integrable one_le_two
  have hdf_int : IntegrableOn (weakPartialDeriv (periodicBox L₁ L₂ h) j f)
      (periodicBox L₁ L₂ h) volume :=
    ((memDomainHk_zero_iff_memLp (isOpen_periodicBox L₁ L₂ h)).mp
      (hf.1.weakPartialDeriv_mem j)).integrable one_le_two
  have hre_int (u : EuclideanSpace ℝ (Fin 3) → ℝ)
      (hu : IntegrableOn u (periodicBox L₁ L₂ h) volume) :
      (∫ x in periodicBox L₁ L₂ h, eC x * (u x : ℂ)).re =
        ∫ x in periodicBox L₁ L₂ h, eRe x * u x := by
    rw [show (∫ x in periodicBox L₁ L₂ h, eC x * (u x : ℂ)).re =
        Complex.reCLM (∫ x in periodicBox L₁ L₂ h, eC x * (u x : ℂ)) from rfl,
      ← Complex.reCLM.integral_comp_comm (hint_mul u hu)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by simp [eRe])
  have him_int (u : EuclideanSpace ℝ (Fin 3) → ℝ)
      (hu : IntegrableOn u (periodicBox L₁ L₂ h) volume) :
      (∫ x in periodicBox L₁ L₂ h, eC x * (u x : ℂ)).im =
        ∫ x in periodicBox L₁ L₂ h, eIm x * u x := by
    rw [show (∫ x in periodicBox L₁ L₂ h, eC x * (u x : ℂ)).im =
        Complex.imCLM (∫ x in periodicBox L₁ L₂ h, eC x * (u x : ℂ)) from rfl,
      ← Complex.imCLM.integral_comp_comm (hint_mul u hu)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by simp [eIm])
  rw [boxFourierCoeff_def, boxFourierCoeffC_def, boxFourierCoeff_def, boxFourierCoeffC_def]
  have hmain : (∫ x in periodicBox L₁ L₂ h,
        eC x * (weakPartialDeriv (periodicBox L₁ L₂ h) j f x : ℂ)) =
      (Complex.I * (freqVec L₁ L₂ h k j : ℂ)) *
        ∫ x in periodicBox L₁ L₂ h, eC x * (f x : ℂ) := by
    apply Complex.ext
    · rw [hre_int _ hdf_int]
      simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul, sub_zero, zero_sub,
        him_int _ hf_int]
      linarith
    · rw [him_int _ hdf_int]
      simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul, sub_zero, zero_add,
        hre_int _ hf_int]
      linarith
  change (boxVol L₁ L₂ h : ℂ)⁻¹ *
      ∫ x in periodicBox L₁ L₂ h, eC x * (weakPartialDeriv (periodicBox L₁ L₂ h) j f x : ℂ) =
      Complex.I * ↑(freqVec L₁ L₂ h k j) *
        ((boxVol L₁ L₂ h : ℂ)⁻¹ * ∫ x in periodicBox L₁ L₂ h, eC x * (f x : ℂ))
  rw [hmain]; ring

/-- Inductive Sobolev weight bound on Fourier coefficients for all orders $m \in \mathbb{N}$:
$\sum_k w_m(k) |\hat f(k)|^2 \le \frac{4^m}{|\Omega|} \|f\|_{H^m(\Omega)}^2$. -/
theorem summable_and_tsum_sobolevWeight_mul_sq_boxFourierCoeff_le {L₁ L₂ h : ℝ} (hL₁ : 0 < L₁)
    (hL₂ : 0 < L₂) (hh : 0 < h) :
    ∀ (m : ℕ) (f : EuclideanSpace ℝ (Fin 3) → ℝ),
      MemPeriodicDomainHk L₁ L₂ h m f → IsAeBoxPeriodicOnExt L₁ L₂ h f →
      Summable (fun k ↦ sobolevWeight L₁ L₂ h m k * ‖boxFourierCoeff L₁ L₂ h f k‖ ^ 2) ∧
      ∑' k, sobolevWeight L₁ L₂ h m k * ‖boxFourierCoeff L₁ L₂ h f k‖ ^ 2 ≤
        (4 ^ m / boxVol L₁ L₂ h) * domainHkNormSq (periodicBox L₁ L₂ h) m f
  | 0, f, hf, _ => by
      have hf2 : MemLp f 2 (volume.restrict (periodicBox L₁ L₂ h)) :=
        (memDomainHk_zero_iff_memLp (isOpen_periodicBox L₁ L₂ h)).mp hf.1
      have hparseval := hasSum_sq_boxFourierCoeff hL₁ hL₂ hh hf2
      refine ⟨by simpa only [sobolevWeight_zero, one_mul] using hparseval.summable, ?_⟩
      simp only [sobolevWeight_zero, one_mul, pow_zero, one_div]
      rw [hparseval.tsum_eq, domainHkNormSq_zero_eq_setIntegral_sq (isOpen_periodicBox L₁ L₂ h) hf2]
  | m + 1, f, hf, hper => by
      have hf_m : MemPeriodicDomainHk L₁ L₂ h m f :=
        ⟨hf.1.mono (Nat.le_succ m), hf.2.mono (Nat.le_succ m)⟩
      have hf_1 : MemPeriodicDomainHk L₁ L₂ h 1 f :=
        ⟨hf.1.mono (Nat.succ_le_succ (Nat.zero_le m)),
         hf.2.mono (Nat.succ_le_succ (Nat.zero_le m))⟩
      obtain ⟨hsum0, hle0⟩ :=
        summable_and_tsum_sobolevWeight_mul_sq_boxFourierCoeff_le hL₁ hL₂ hh m f hf_m hper
      have hderiv (j : Fin 3) :
          Summable (fun k ↦ sobolevWeight L₁ L₂ h m k *
            (freqVec L₁ L₂ h k j ^ 2 * ‖boxFourierCoeff L₁ L₂ h f k‖ ^ 2)) ∧
          ∑' k, sobolevWeight L₁ L₂ h m k *
            (freqVec L₁ L₂ h k j ^ 2 * ‖boxFourierCoeff L₁ L₂ h f k‖ ^ 2) ≤
            (4 ^ m / boxVol L₁ L₂ h) * domainHkNormSq (periodicBox L₁ L₂ h) (m + 1) f := by
        have hdj_mem :
            MemPeriodicDomainHk L₁ L₂ h m (weakPartialDeriv (extPeriodicBox L₁ L₂ h) j f) :=
          ⟨(hf.1.weakPartialDeriv_mem j).congr_ae (weakPartialDeriv_periodicBox_ae_eq_ext hf_1 j),
           hf.2.weakPartialDeriv_mem j⟩
        have hdj_per := isAeBoxPeriodicOnExt_weakPartialDeriv_ext hf_1 hper j
        obtain ⟨hsumj, hlej⟩ := summable_and_tsum_sobolevWeight_mul_sq_boxFourierCoeff_le hL₁ hL₂ hh
          m (weakPartialDeriv (extPeriodicBox L₁ L₂ h) j f) hdj_mem hdj_per
        have hcoeff (k : Fin 3 → ℤ) :
            ‖boxFourierCoeff L₁ L₂ h (weakPartialDeriv (extPeriodicBox L₁ L₂ h) j f) k‖ ^ 2 =
              freqVec L₁ L₂ h k j ^ 2 * ‖boxFourierCoeff L₁ L₂ h f k‖ ^ 2 := by
          rw [← boxFourierCoeff_congr_ae (weakPartialDeriv_periodicBox_ae_eq_ext hf_1 j),
            boxFourierCoeff_weakPartialDeriv hL₁ hL₂ hh hf_1 hper j k, norm_mul, norm_mul,
            Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
        simp_rw [hcoeff] at hsumj hlej
        refine ⟨hsumj, hlej.trans ?_⟩
        rw [domainHkNormSq_congr_ae (weakPartialDeriv_periodicBox_ae_eq_ext hf_1 j).symm]
        exact mul_le_mul_of_nonneg_left (domainHkNormSq_weakPartialDeriv_le j hf.1)
          (div_nonneg (by positivity) (boxVol_pos hL₁ hL₂ hh).le)
      have hdecomp (k : Fin 3 → ℤ) :
          sobolevWeight L₁ L₂ h (m + 1) k * ‖boxFourierCoeff L₁ L₂ h f k‖ ^ 2 =
            sobolevWeight L₁ L₂ h m k * ‖boxFourierCoeff L₁ L₂ h f k‖ ^ 2 +
              ∑ j : Fin 3, sobolevWeight L₁ L₂ h m k *
                (freqVec L₁ L₂ h k j ^ 2 * ‖boxFourierCoeff L₁ L₂ h f k‖ ^ 2) := by
        rw [sobolevWeight_succ, add_mul, Finset.sum_mul]
        congr 1; refine Finset.sum_congr rfl fun j _ ↦ by ring
      have hsum_all : Summable (fun k ↦ sobolevWeight L₁ L₂ h (m + 1) k *
          ‖boxFourierCoeff L₁ L₂ h f k‖ ^ 2) := by
        simp_rw [hdecomp]
        exact hsum0.add (summable_sum fun j _ ↦ (hderiv j).1)
      refine ⟨hsum_all, ?_⟩
      simp_rw [hdecomp]
      rw [hsum0.tsum_add (summable_sum fun j _ ↦ (hderiv j).1),
        Summable.tsum_finsetSum fun j _ ↦ (hderiv j).1]
      have hle0' : ∑' k, sobolevWeight L₁ L₂ h m k * ‖boxFourierCoeff L₁ L₂ h f k‖ ^ 2 ≤
          (4 ^ m / boxVol L₁ L₂ h) * domainHkNormSq (periodicBox L₁ L₂ h) (m + 1) f :=
        hle0.trans (mul_le_mul_of_nonneg_left (domainHkNormSq_mono (Nat.le_succ m) hf.1)
          (div_nonneg (by positivity) (boxVol_pos hL₁ hL₂ hh).le))
      have hsum_bd : ∑ j : Fin 3, ∑' k, sobolevWeight L₁ L₂ h m k *
            (freqVec L₁ L₂ h k j ^ 2 * ‖boxFourierCoeff L₁ L₂ h f k‖ ^ 2) ≤
          3 * ((4 ^ m / boxVol L₁ L₂ h) * domainHkNormSq (periodicBox L₁ L₂ h) (m + 1) f) := by
        rw [Fin.sum_univ_three]
        linarith [(hderiv 0).2, (hderiv 1).2, (hderiv 2).2]
      have hpow : (4 : ℝ) ^ (m + 1) / boxVol L₁ L₂ h =
          4 * (4 ^ m / boxVol L₁ L₂ h) := by ring
      rw [hpow]
      linarith

private example :
    let f : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ (boxChar 1 1 1 ![1, 0, 0] x).re
    MemPeriodicDomainHk 1 1 1 1 f ∧
    IsAeBoxPeriodicOnExt 1 1 1 f ∧
    IsBoxPeriodic 1 1 1 f ∧
    (∫ x in periodicBox 1 1 1, lineDeriv ℝ f x (EuclideanSpace.single 0 1) * f x =
      -∫ x in periodicBox 1 1 1, f x * weakPartialDeriv (periodicBox 1 1 1) 0 f x) ∧
    (boxFourierCoeff 1 1 1 (weakPartialDeriv (periodicBox 1 1 1) 0 f) ![1, 0, 0] =
      (Complex.I * (freqVec 1 1 1 ![1, 0, 0] 0 : ℂ)) * boxFourierCoeff 1 1 1 f ![1, 0, 0]) ∧
    Summable (fun k ↦ sobolevWeight 1 1 1 1 k * ‖boxFourierCoeff 1 1 1 f k‖ ^ 2) := by
  let f : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ (boxChar 1 1 1 ![1, 0, 0] x).re
  have hf_cd : ContDiff ℝ ∞ f :=
    Complex.reCLM.contDiff.comp (contDiff_boxChar 1 1 1 ![1, 0, 0])
  have hf_mem : MemPeriodicDomainHk 1 1 1 1 f :=
    ⟨memDomainHk_of_contDiff_of_isBounded (isOpen_periodicBox 1 1 1)
      (isBounded_periodicBox 1 1 1) 1 hf_cd,
     memDomainHk_of_contDiff_of_isBounded (isOpen_extPeriodicBox 1 1 1)
      (isBounded_extPeriodicBox 1 1 1) 1 hf_cd⟩
  have hper0 := isBoxPeriodic_boxChar zero_lt_one zero_lt_one zero_lt_one ![1, 0, 0]
  have hf_box : IsBoxPeriodic 1 1 1 f :=
    ⟨fun x ↦ congrArg Complex.re (hper0.1 x),
     fun x ↦ congrArg Complex.re (hper0.2.1 x),
     fun x ↦ congrArg Complex.re (hper0.2.2 x)⟩
  have hf_per : IsAeBoxPeriodicOnExt 1 1 1 f := isAeBoxPeriodicOnExt_of_isBoxPeriodic hf_box
  exact ⟨hf_mem, hf_per, hf_box,
    setIntegral_periodicBox_ibp_real zero_lt_one zero_lt_one zero_lt_one hf_mem hf_per
      hf_cd hf_box 0,
    boxFourierCoeff_weakPartialDeriv zero_lt_one zero_lt_one zero_lt_one hf_mem hf_per
      0 ![1, 0, 0],
    (summable_and_tsum_sobolevWeight_mul_sq_boxFourierCoeff_le zero_lt_one zero_lt_one
      zero_lt_one 1 f hf_mem hf_per).1⟩

end PeriodicIBP

end PaperLib.Analysis.PDE.PrimitiveEquations
