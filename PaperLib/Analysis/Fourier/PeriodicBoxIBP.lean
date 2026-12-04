/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.Analysis.Sobolev.Wkp.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.Sobolev.WeakDeriv.Translation
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv

/-!
# Periodic Box Integration by Parts via Smooth Partitions of Unity

This module develops $d$-dimensional periodic box integration by parts for weakly differentiable
functions on an open rectangular box
$\Omega_{a,L} = \prod_{i=0}^{d-1} (a_i, a_i + L_i) \subseteq \mathbb{R}^d$ with arbitrary lower
corner `a : Fin d → ℝ` and positive period vector `L : Fin d → ℝ`.

Periodic boundary cancellation is proved directly under standard Lean axioms by embedding
$\Omega_{a,L}$ into the three-fold extended open box
$\Omega^{\mathrm{ext}}_{a,L} = \prod_{i=0}^{d-1} (a_i - L_i, a_i + 2 L_i)$, multiplying a smooth
periodic test function `e` by an explicit $C^\infty$ tensor-product window whose $3^d$ lattice
translates form a partition of unity on a neighborhood of $\Omega_{a,L}$, applying distributional
differentiation on $\Omega^{\mathrm{ext}}_{a,L}$, and folding the resulting integrals back onto
$\Omega_{a,L}$. All definitions and theorems hold for every dimension `d : ℕ`, including `d = 0`.

## Main definitions

* `PaperLib.Analysis.Fourier.openPeriodicBox`, `PaperLib.Analysis.Fourier.extOpenPeriodicBox`,
  `PaperLib.Analysis.Fourier.openPeriodicBoxOpens`,
  `PaperLib.Analysis.Fourier.extOpenPeriodicBoxOpens`: the open periodic box $\Omega_{a,L}$,
  its three-fold extension $\Omega^{\mathrm{ext}}_{a,L}$, and their bundled `Opens` counterparts.
* `PaperLib.Analysis.Fourier.IsPeriodicOnBox`: pointwise coordinate-axis `L`-periodicity on
  `EuclideanSpace ℝ (Fin d)`.
* `PaperLib.Analysis.Fourier.boxShiftVec`, `PaperLib.Analysis.Fourier.extSubBox`,
  `PaperLib.Analysis.Fourier.IsAeBoxPeriodicOnExt`: the $3^d$ lattice shift vectors
  `((n i : ℤ) - 1) * L i`, the translated sub-boxes decomposing $\Omega^{\mathrm{ext}}_{a,L}$ up
  to coordinate hyperplanes, and almost-everywhere periodicity across those sub-boxes.

## Main results

* `PaperLib.Analysis.Fourier.isOpen_openPeriodicBox`,
  `PaperLib.Analysis.Fourier.isOpen_extOpenPeriodicBox`,
  `PaperLib.Analysis.Fourier.openPeriodicBox_subset_extOpenPeriodicBox`,
  `PaperLib.Analysis.Fourier.isOpen_extSubBox`: basic topological and inclusion properties.
* `PaperLib.Analysis.Fourier.IsPeriodicOnBox.apply_add_boxShiftVec`,
  `PaperLib.Analysis.Fourier.IsPeriodicOnBox.isAeBoxPeriodicOnExt`: shift invariance of periodic
  functions under all $3^d$ box shift vectors and implication to a.e. periodicity on
  $\Omega^{\mathrm{ext}}_{a,L}$.
* `PaperLib.Analysis.Fourier.hasWeakLineDerivOn_iteratedGradient`,
  `PaperLib.Analysis.Fourier.ae_eq_of_hasWeakLineDerivOn_box_ext`,
  `PaperLib.Analysis.Fourier.isAeBoxPeriodicOnExt_of_hasWeakLineDerivOn`: coordinate weak
  directional derivatives of `TauCeti.Wkp` elements, a.e. agreement between $\Omega_{a,L}$ and
  $\Omega^{\mathrm{ext}}_{a,L}$, and preservation of a.e. box periodicity under weak
  differentiation.
* `PaperLib.Analysis.Fourier.setIntegral_openPeriodicBox_ibp`: $d$-dimensional periodic box
  integration by parts against any smooth `L`-periodic scalar test function.

## References

* H. Bahouri, J.-Y. Chemin, and R. Danchin, *Fourier Analysis and Nonlinear Partial Differential
  Equations*, Grundlehren der mathematischen Wissenschaften, vol. 343, Springer, 2011,
  DOI `10.1007/978-3-642-16830-7`.
* H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*,
  Universitext, Springer, 2010, DOI `10.1007/978-0-387-70914-7`.
* Y. Katznelson, *An Introduction to Harmonic Analysis*, 3rd ed., Cambridge University Press, 2004,
  DOI `10.1017/cbo9781139165372`.

## Tags

periodic box, integration by parts, partition of unity, weak derivative, Sobolev space
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology TauCeti
open scoped ContDiff Distributions ENNReal RealInnerProductSpace

namespace PaperLib.Analysis.Fourier

/-! ### 1. Open periodic boxes, extended boxes, and lattice shifts -/

/-- The open $d$-dimensional periodic box $\prod_{i=0}^{d-1} (a_i, a_i + L_i)$ in
`EuclideanSpace ℝ (Fin d)` with lower corner `a` and side lengths `L`. -/
@[expose]
def openPeriodicBox {d : ℕ} (a L : Fin d → ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i : Fin d, a i < x i ∧ x i < a i + L i}

/-- The three-fold extended open periodic box $\prod_{i=0}^{d-1} (a_i - L_i, a_i + 2 L_i)$ in
`EuclideanSpace ℝ (Fin d)`. -/
@[expose]
def extOpenPeriodicBox {d : ℕ} (a L : Fin d → ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i : Fin d, a i - L i < x i ∧ x i < a i + 2 * L i}

/-- The open periodic box `openPeriodicBox a L` is open in `EuclideanSpace ℝ (Fin d)`. -/
theorem isOpen_openPeriodicBox {d : ℕ} (a L : Fin d → ℝ) : IsOpen (openPeriodicBox a L) := by
  have heq : openPeriodicBox a L =
      ⋂ i : Fin d, (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) ⁻¹' Ioo (a i) (a i + L i) := by
    ext x
    simp only [openPeriodicBox, mem_ofPred_eq, mem_iInter, mem_preimage, mem_Ioo]
  rw [heq]
  exact isOpen_iInter_of_finite fun i ↦
    isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) i).continuous

/-- The extended open periodic box `extOpenPeriodicBox a L` is open in
`EuclideanSpace ℝ (Fin d)`. -/
theorem isOpen_extOpenPeriodicBox {d : ℕ} (a L : Fin d → ℝ) :
    IsOpen (extOpenPeriodicBox a L) := by
  have heq : extOpenPeriodicBox a L =
      ⋂ i : Fin d, (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) ⁻¹'
        Ioo (a i - L i) (a i + 2 * L i) := by
    ext x
    simp only [extOpenPeriodicBox, mem_ofPred_eq, mem_iInter, mem_preimage, mem_Ioo]
  rw [heq]
  exact isOpen_iInter_of_finite fun i ↦
    isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) i).continuous

/-- When every period `L i` is strictly positive, `openPeriodicBox a L` is contained in
`extOpenPeriodicBox a L`. -/
theorem openPeriodicBox_subset_extOpenPeriodicBox {d : ℕ} (a : Fin d → ℝ) {L : Fin d → ℝ}
    (hL : ∀ i, 0 < L i) : openPeriodicBox a L ⊆ extOpenPeriodicBox a L := by
  intro x hx i
  have hi := hx i
  have hLi := hL i
  exact ⟨by linarith, by linarith⟩

/-- The open periodic box `openPeriodicBox a L` bundled as a `TopologicalSpace.Opens`. -/
@[expose]
def openPeriodicBoxOpens {d : ℕ} (a L : Fin d → ℝ) :
    TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)) :=
  ⟨openPeriodicBox a L, isOpen_openPeriodicBox a L⟩

/-- The extended open periodic box `extOpenPeriodicBox a L` bundled as a
`TopologicalSpace.Opens`. -/
@[expose]
def extOpenPeriodicBoxOpens {d : ℕ} (a L : Fin d → ℝ) :
    TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)) :=
  ⟨extOpenPeriodicBox a L, isOpen_extOpenPeriodicBox a L⟩

/-- Pointwise coordinate-axis `L`-periodicity on `EuclideanSpace ℝ (Fin d)`: shifting any
coordinate `i` by `L i` preserves the value of `g`. -/
@[expose]
def IsPeriodicOnBox {d : ℕ} {E : Type*} (L : Fin d → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → E) : Prop :=
  ∀ (x : EuclideanSpace ℝ (Fin d)) (i : Fin d), g (x + EuclideanSpace.single i (L i)) = g x

/-- The $3^d$ lattice shift vectors `v_{L,n}` with coordinates `(((n i : ℤ) - 1 : ℤ) : ℝ) * L i`
for `n : Fin d → Fin 3`. -/
@[expose]
def boxShiftVec {d : ℕ} (L : Fin d → ℝ) (n : Fin d → Fin 3) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i ↦ (((n i : ℤ) - 1 : ℤ) : ℝ) * L i)

/-- Coordinate evaluation of `boxShiftVec L n`. -/
@[simp]
theorem boxShiftVec_apply {d : ℕ} (L : Fin d → ℝ) (n : Fin d → Fin 3) (i : Fin d) :
    boxShiftVec L n i = (((n i : ℤ) - 1 : ℤ) : ℝ) * L i := rfl

/-- The `n`-th translated sub-box of `extOpenPeriodicBox a L` corresponding to the lattice shift
`boxShiftVec L n`. -/
@[expose]
def extSubBox {d : ℕ} (a L : Fin d → ℝ) (n : Fin d → Fin 3) : Set (EuclideanSpace ℝ (Fin d)) :=
  extOpenPeriodicBox a L ∩ {x | x - boxShiftVec L n ∈ openPeriodicBox a L}

/-- Almost-everywhere `L`-periodicity of `g` across all $3^d$ translated sub-boxes
`extSubBox a L n` of `extOpenPeriodicBox a L`. -/
@[expose]
def IsAeBoxPeriodicOnExt {d : ℕ} (a L : Fin d → ℝ) (g : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∀ n : Fin d → Fin 3, ∀ᵐ x ∂volume.restrict (extSubBox a L n), g x = g (x - boxShiftVec L n)

/-- Each extended sub-box `extSubBox a L n` is open in `EuclideanSpace ℝ (Fin d)`. -/
theorem isOpen_extSubBox {d : ℕ} (a L : Fin d → ℝ) (n : Fin d → Fin 3) :
    IsOpen (extSubBox a L n) :=
  (isOpen_extOpenPeriodicBox a L).inter
    ((isOpen_openPeriodicBox a L).preimage (continuous_id.sub continuous_const))

/-- A pointwise `L`-periodic function is invariant under translation by every box shift vector
`boxShiftVec L n`. -/
theorem IsPeriodicOnBox.apply_add_boxShiftVec {d : ℕ} {E : Type*} {L : Fin d → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → E} (hg : IsPeriodicOnBox L g)
    (n : Fin d → Fin 3) (x : EuclideanSpace ℝ (Fin d)) :
    g (x + boxShiftVec L n) = g x := by
  have hstep (i : Fin d) (c : Fin 3) (y : EuclideanSpace ℝ (Fin d)) :
      g (y + EuclideanSpace.single i ((((c : ℤ) - 1 : ℤ) : ℝ) * L i)) = g y := by
    have hneg (z : EuclideanSpace ℝ (Fin d)) :
        g (z + EuclideanSpace.single i (-L i)) = g z := by
      have h1 := hg (z + EuclideanSpace.single i (-L i)) i
      have heq : z + EuclideanSpace.single i (-L i) + EuclideanSpace.single i (L i) = z := by
        ext k
        by_cases hki : k = i <;> simp [EuclideanSpace.single, hki]
      rw [heq] at h1
      exact h1.symm
    fin_cases c
    · simpa using hneg y
    · have h0 : EuclideanSpace.single i (0 : ℝ) = (0 : EuclideanSpace ℝ (Fin d)) := by
        ext k
        simp [EuclideanSpace.single]
      simp [h0]
    · simpa using hg y i
  have hsum : ∀ s : Finset (Fin d), ∀ y : EuclideanSpace ℝ (Fin d),
      g (y + ∑ i ∈ s, EuclideanSpace.single i ((((n i : ℤ) - 1 : ℤ) : ℝ) * L i)) = g y := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => intro y; simp
    | @insert i s hi ih =>
        intro y
        rw [Finset.sum_insert hi, add_comm (EuclideanSpace.single i _), ← add_assoc,
          hstep i (n i), ih]
  have hdecomp : boxShiftVec L n =
      ∑ i : Fin d, EuclideanSpace.single i ((((n i : ℤ) - 1 : ℤ) : ℝ) * L i) := by
    ext k
    simp [boxShiftVec, WithLp.ofLp_sum, EuclideanSpace.single]
  rw [hdecomp]
  exact hsum Finset.univ x

/-- Every pointwise `L`-periodic real-valued function is almost everywhere box-periodic on
`extOpenPeriodicBox a L`. -/
theorem IsPeriodicOnBox.isAeBoxPeriodicOnExt {d : ℕ} {a L : Fin d → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : IsPeriodicOnBox L g) :
    IsAeBoxPeriodicOnExt a L g := by
  intro n
  refine Filter.Eventually.of_forall fun x ↦ ?_
  have h := hg.apply_add_boxShiftVec n (x - boxShiftVec L n)
  simpa [sub_add_cancel] using h

/-! ### 2. Weak directional derivatives, box/ext consistency, and periodicity preservation -/

/-- Any `W^{1,2}(Ω)` Sobolev function `U` agreeing a.e. on `Ω` with `u` has the `j`-th component
of `Wkp.iteratedGradient 0 U` as a weak directional derivative of `u` along `e_j` on `Ω`. -/
theorem hasWeakLineDerivOn_iteratedGradient {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsOpen Ω) {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (U : TauCeti.Wkp volume ⟨Ω, hΩ⟩ 2 1)
    (hU : (TauCeti.Wkp.value 1 U : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict Ω] u)
    (j : Fin d) :
    TauCeti.HasWeakLineDerivOn volume ⟨Ω, hΩ⟩ u
      (fun x ↦ TauCeti.Wkp.iteratedGradient 0 U x j) (EuclideanSpace.single j 1) := by
  refine ((TauCeti.Wkp.hasWeakFDerivOn_value U).hasWeakLineDerivOn
    (EuclideanSpace.single j 1) |>.congr_ae hU).congr_ae_deriv ?_
  refine Filter.Eventually.of_forall fun x ↦ ?_
  change inner ℝ (TauCeti.Wkp.iteratedGradient 0 U x) (EuclideanSpace.single j (1 : ℝ)) =
    TauCeti.Wkp.iteratedGradient 0 U x j
  rw [EuclideanSpace.inner_single_right]
  simp

/-- Weak directional derivatives of the same function `u` along `e_j` on `openPeriodicBox a L`
and on `extOpenPeriodicBox a L` agree Lebesgue-almost everywhere on `openPeriodicBox a L`. -/
theorem ae_eq_of_hasWeakLineDerivOn_box_ext {d : ℕ} {a L : Fin d → ℝ} (hL : ∀ i, 0 < L i)
    {u duBox duExt : EuclideanSpace ℝ (Fin d) → ℝ} {j : Fin d}
    (hbox : HasWeakLineDerivOn volume (openPeriodicBoxOpens a L) u duBox
      (EuclideanSpace.single j 1))
    (hext : HasWeakLineDerivOn volume (extOpenPeriodicBoxOpens a L) u duExt
      (EuclideanSpace.single j 1)) :
    duBox =ᵐ[volume.restrict (openPeriodicBox a L)] duExt :=
  hbox.ae_eq (hext.mono (openPeriodicBox_subset_extOpenPeriodicBox a hL))

/-- Weak differentiation along any coordinate axis on `extOpenPeriodicBox a L` preserves
`IsAeBoxPeriodicOnExt`. -/
theorem isAeBoxPeriodicOnExt_of_hasWeakLineDerivOn {d : ℕ} {a L : Fin d → ℝ}
    (hL : ∀ i, 0 < L i) {g dg : EuclideanSpace ℝ (Fin d) → ℝ} {j : Fin d}
    (hdg : HasWeakLineDerivOn volume (extOpenPeriodicBoxOpens a L) g dg
      (EuclideanSpace.single j 1))
    (hper : IsAeBoxPeriodicOnExt a L g) :
    IsAeBoxPeriodicOnExt a L dg := by
  intro n
  set V : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)) :=
    ⟨extSubBox a L n, isOpen_extSubBox a L n⟩
  have hV_sub : (V : Set (EuclideanSpace ℝ (Fin d))) ⊆ extOpenPeriodicBox a L :=
    inter_subset_left
  have hmaps : MapsTo (· + -boxShiftVec L n) (V : Set (EuclideanSpace ℝ (Fin d)))
      (extOpenPeriodicBox a L) := by
    intro x hx
    have hmem : x - boxShiftVec L n ∈ openPeriodicBox a L := hx.2
    rw [sub_eq_add_neg] at hmem
    exact openPeriodicBox_subset_extOpenPeriodicBox a hL hmem
  have h1 : HasWeakLineDerivOn volume V g dg (EuclideanSpace.single j 1) := hdg.mono hV_sub
  have h2 : HasWeakLineDerivOn volume V (fun x ↦ g (x + -boxShiftVec L n))
      (fun x ↦ dg (x + -boxShiftVec L n)) (EuclideanSpace.single j 1) :=
    hdg.comp_add_right hmaps
  have hae : (fun x ↦ g (x + -boxShiftVec L n)) =ᵐ[volume.restrict (V : Set _)] g :=
    (hper n).mono fun x hx ↦ by simpa [sub_eq_add_neg] using hx.symm
  have h3 := (h2.congr_ae hae).ae_eq h1
  exact h3.mono fun x hx ↦ by simpa [sub_eq_add_neg] using hx.symm

/-! ### 3. Smooth periodic partition of unity and integral folding -/

private def win1D (a L t : ℝ) : ℝ :=
  Real.smoothTransition (4 * (t - a) / L + 1 / 2) -
    Real.smoothTransition (4 * (t - a - L) / L + 1 / 2)

private lemma win1D_contDiff (a L : ℝ) : ContDiff ℝ ∞ (win1D a L) := by
  unfold win1D
  have h1 : ContDiff ℝ ∞ (fun t : ℝ ↦ 4 * (t - a) / L + 1 / 2) :=
    ((contDiff_const.mul (contDiff_id.sub contDiff_const)).div_const L).add contDiff_const
  have h2 : ContDiff ℝ ∞ (fun t : ℝ ↦ 4 * (t - a - L) / L + 1 / 2) :=
    ((contDiff_const.mul ((contDiff_id.sub contDiff_const).sub contDiff_const)).div_const L).add
      contDiff_const
  exact (Real.smoothTransition.contDiff.comp h1).sub (Real.smoothTransition.contDiff.comp h2)

private lemma win1D_eq_zero_of_le {a L t : ℝ} (hL : 0 < L) (ht : t ≤ a - L / 8) :
    win1D a L t = 0 := by
  unfold win1D
  have h1 : 4 * (t - a) / L + 1 / 2 ≤ 0 := by
    have : 4 * (t - a) / L ≤ -(1 / 2) := by rw [div_le_iff₀ hL]; linarith
    linarith
  have h2 : 4 * (t - a - L) / L + 1 / 2 ≤ 0 := by
    have : 4 * (t - a - L) / L ≤ -(1 / 2) := by rw [div_le_iff₀ hL]; linarith
    linarith
  rw [Real.smoothTransition.zero_of_nonpos h1, Real.smoothTransition.zero_of_nonpos h2, sub_self]

private lemma win1D_eq_zero_of_ge {a L t : ℝ} (hL : 0 < L) (ht : a + 9 * L / 8 ≤ t) :
    win1D a L t = 0 := by
  unfold win1D
  have h1 : 1 ≤ 4 * (t - a) / L + 1 / 2 := by
    have : (1 / 2 : ℝ) ≤ 4 * (t - a) / L := by rw [le_div_iff₀ hL]; linarith
    linarith
  have h2 : 1 ≤ 4 * (t - a - L) / L + 1 / 2 := by
    have : (1 / 2 : ℝ) ≤ 4 * (t - a - L) / L := by rw [le_div_iff₀ hL]; linarith
    linarith
  rw [Real.smoothTransition.one_of_one_le h1, Real.smoothTransition.one_of_one_le h2, sub_self]

private lemma win1D_sum_three {a L t : ℝ} (hL : 0 < L) (ht1 : a - L / 4 < t)
    (ht2 : t < a + 5 * L / 4) :
    win1D a L (t - L) + win1D a L t + win1D a L (t + L) = 1 := by
  unfold win1D
  have htel : (Real.smoothTransition (4 * (t - L - a) / L + 1 / 2) -
        Real.smoothTransition (4 * (t - L - a - L) / L + 1 / 2)) +
      (Real.smoothTransition (4 * (t - a) / L + 1 / 2) -
        Real.smoothTransition (4 * (t - a - L) / L + 1 / 2)) +
      (Real.smoothTransition (4 * (t + L - a) / L + 1 / 2) -
        Real.smoothTransition (4 * (t + L - a - L) / L + 1 / 2)) =
      Real.smoothTransition (4 * (t + L - a) / L + 1 / 2) -
        Real.smoothTransition (4 * (t - L - a - L) / L + 1 / 2) := by
    have e1 : t - L - a = t - a - L := by ring
    have e2 : t + L - a - L = t - a := by ring
    rw [e1, e2]; ring
  rw [htel]
  have hhi : 1 ≤ 4 * (t + L - a) / L + 1 / 2 := by
    have : (1 / 2 : ℝ) ≤ 4 * (t + L - a) / L := by rw [le_div_iff₀ hL]; linarith
    linarith
  have hlo : 4 * (t - L - a - L) / L + 1 / 2 ≤ 0 := by
    have : 4 * (t - L - a - L) / L ≤ -(1 / 2) := by rw [div_le_iff₀ hL]; linarith
    linarith
  rw [Real.smoothTransition.one_of_one_le hhi, Real.smoothTransition.zero_of_nonpos hlo, sub_zero]

private def boxWin {d : ℕ} (a L : Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∏ i : Fin d, win1D (a i) (L i) (x i)

private lemma boxWin_contDiff {d : ℕ} (a L : Fin d → ℝ) : ContDiff ℝ ∞ (boxWin a L) := by
  unfold boxWin
  have hprod : ∀ s : Finset (Fin d),
      ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin d) ↦ ∏ i ∈ s, win1D (a i) (L i) (x i)) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty =>
        simpa using (contDiff_const : ContDiff ℝ ∞ (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)))
    | @insert i s hi ih =>
        have hcomp : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin d) ↦ win1D (a i) (L i) (x i)) :=
          (win1D_contDiff (a i) (L i)).comp (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
        simpa [Finset.prod_insert hi] using hcomp.mul ih
  exact hprod Finset.univ

private def winClosedBox {d : ℕ} (a L : Fin d → ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  WithLp.ofLp ⁻¹' Set.univ.pi (fun i : Fin d ↦ Icc (a i - L i / 4) (a i + 5 * L i / 4))

private lemma isCompact_winClosedBox {d : ℕ} (a L : Fin d → ℝ) :
    IsCompact (winClosedBox a L) := by
  have hpi : IsCompact (Set.univ.pi (fun i : Fin d ↦ Icc (a i - L i / 4) (a i + 5 * L i / 4))) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  have heq : winClosedBox a L = WithLp.toLp 2 ''
      Set.univ.pi (fun i : Fin d ↦ Icc (a i - L i / 4) (a i + 5 * L i / 4)) := by
    ext x
    simp only [winClosedBox, mem_preimage, mem_image]
    exact ⟨fun hx ↦ ⟨WithLp.ofLp x, hx, rfl⟩, fun ⟨y, hy, hyx⟩ ↦ hyx ▸ hy⟩
  rw [heq]
  exact hpi.image (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ))

private lemma winClosedBox_subset_extOpenPeriodicBox {d : ℕ} (a : Fin d → ℝ) {L : Fin d → ℝ}
    (hL : ∀ i, 0 < L i) : winClosedBox a L ⊆ extOpenPeriodicBox a L := by
  intro x hx i
  have hi : x i ∈ Icc (a i - L i / 4) (a i + 5 * L i / 4) := hx i (mem_univ i)
  have hLi := hL i
  rw [mem_Icc] at hi
  exact ⟨by linarith, by linarith⟩

private lemma boxWin_tsupport_subset_winClosedBox {d : ℕ} (a : Fin d → ℝ) {L : Fin d → ℝ}
    (hL : ∀ i, 0 < L i) : tsupport (boxWin a L) ⊆ winClosedBox a L := by
  refine closure_minimal (fun x hx ↦ ?_) (isCompact_winClosedBox a L).isClosed
  rw [Function.mem_support] at hx
  intro i _
  by_contra hnot
  apply hx
  unfold boxWin
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  change ¬(x i ∈ Icc (a i - L i / 4) (a i + 5 * L i / 4)) at hnot
  rw [mem_Icc, not_and_or, not_le, not_le] at hnot
  have hLi := hL i
  rcases hnot with hlt | hgt
  · exact win1D_eq_zero_of_le hLi (by linarith)
  · exact win1D_eq_zero_of_ge hLi (by linarith)

private lemma boxWin_hasCompactSupport {d : ℕ} (a : Fin d → ℝ) {L : Fin d → ℝ}
    (hL : ∀ i, 0 < L i) : HasCompactSupport (boxWin a L) :=
  (isCompact_winClosedBox a L).of_isClosed_subset isClosed_closure
    (boxWin_tsupport_subset_winClosedBox a hL)

private lemma boxWin_tsupport_subset_ext {d : ℕ} (a : Fin d → ℝ) {L : Fin d → ℝ}
    (hL : ∀ i, 0 < L i) : tsupport (boxWin a L) ⊆ extOpenPeriodicBox a L :=
  (boxWin_tsupport_subset_winClosedBox a hL).trans
    (winClosedBox_subset_extOpenPeriodicBox a hL)

private lemma sum_boxWin_shift_eq_one {d : ℕ} {a L : Fin d → ℝ} (hL : ∀ i, 0 < L i)
    {x : EuclideanSpace ℝ (Fin d)}
    (hx : ∀ i : Fin d, a i - L i / 4 < x i ∧ x i < a i + 5 * L i / 4) :
    ∑ n : Fin d → Fin 3, boxWin a L (x + boxShiftVec L n) = 1 := by
  let f : Fin d → Fin 3 → ℝ :=
    fun i c ↦ win1D (a i) (L i) (x i + (((c : ℤ) - 1 : ℤ) : ℝ) * L i)
  have hterm (n : Fin d → Fin 3) :
      boxWin a L (x + boxShiftVec L n) = ∏ i : Fin d, f i (n i) := rfl
  simp_rw [hterm]
  rw [← Fintype.prod_sum f]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  rw [Fin.sum_univ_three]
  have e0 : x i + ((((0 : Fin 3) : ℤ) - 1 : ℤ) : ℝ) * L i = x i - L i := by norm_num; ring
  have e1 : x i + ((((1 : Fin 3) : ℤ) - 1 : ℤ) : ℝ) * L i = x i := by norm_num
  have e2 : x i + ((((2 : Fin 3) : ℤ) - 1 : ℤ) : ℝ) * L i = x i + L i := by norm_num
  simp only [f, e0, e1, e2]
  exact win1D_sum_three (hL i) (hx i).1 (hx i).2

private lemma sum_lineDeriv_boxWin_shift_eq_zero {d : ℕ} {a L : Fin d → ℝ} (hL : ∀ i, 0 < L i)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ openPeriodicBox a L) (j : Fin d) :
    ∑ n : Fin d → Fin 3,
      lineDeriv ℝ (boxWin a L) (x + boxShiftVec L n) (EuclideanSpace.single j 1) = 0 := by
  let U : Set (EuclideanSpace ℝ (Fin d)) :=
    {y | ∀ i : Fin d, a i - L i / 4 < y i ∧ y i < a i + 5 * L i / 4}
  have hU_open : IsOpen U := by
    have heq : U = ⋂ i : Fin d,
        (fun y : EuclideanSpace ℝ (Fin d) ↦ y i) ⁻¹' Ioo (a i - L i / 4) (a i + 5 * L i / 4) := by
      ext y
      simp only [U, mem_ofPred_eq, mem_iInter, mem_preimage, mem_Ioo]
    rw [heq]
    exact isOpen_iInter_of_finite fun i ↦
      isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
  have hxU : x ∈ U := fun i ↦ by
    have hi := hx i
    have hLi := hL i
    exact ⟨by linarith, by linarith⟩
  have hev : (fun y ↦ ∑ n : Fin d → Fin 3, boxWin a L (y + boxShiftVec L n)) =ᶠ[𝓝 x]
      fun _ ↦ (1 : ℝ) := by
    filter_upwards [hU_open.mem_nhds hxU] with y hy
    exact sum_boxWin_shift_eq_one hL hy
  have hzero : HasFDerivAt
      (fun y ↦ ∑ n : Fin d → Fin 3, boxWin a L (y + boxShiftVec L n))
      (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) x :=
    (hasFDerivAt_const (1 : ℝ) x).congr_of_eventuallyEq hev
  have hterm (n : Fin d → Fin 3) :
      HasFDerivAt (fun y ↦ boxWin a L (y + boxShiftVec L n))
        (fderiv ℝ (boxWin a L) (x + boxShiftVec L n)) x := by
    have hd : DifferentiableAt ℝ (boxWin a L) (x + boxShiftVec L n) :=
      ((boxWin_contDiff a L).differentiable (by simp)).differentiableAt
    have hcomp := hd.hasFDerivAt.comp x ((hasFDerivAt_id x).add_const (boxShiftVec L n))
    rw [ContinuousLinearMap.comp_id] at hcomp
    exact hcomp
  have hsum : HasFDerivAt
      (fun y ↦ ∑ n : Fin d → Fin 3, boxWin a L (y + boxShiftVec L n))
      (∑ n : Fin d → Fin 3, fderiv ℝ (boxWin a L) (x + boxShiftVec L n)) x :=
    HasFDerivAt.fun_sum (𝕜 := ℝ) (u := Finset.univ) fun n _ ↦ hterm n
  have heq : (∑ n : Fin d → Fin 3, fderiv ℝ (boxWin a L) (x + boxShiftVec L n)) = 0 :=
    hsum.unique hzero
  have happ := congrArg (fun T : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ ↦
    T (EuclideanSpace.single j 1)) heq
  rw [FunLike.coe_sum, Finset.sum_apply, zero_apply] at happ
  refine (Finset.sum_congr rfl fun n _ ↦ ?_).trans happ
  exact (((boxWin_contDiff a L).differentiable (by simp)).differentiableAt).lineDeriv_eq_fderiv

private lemma extSubBox_pairwiseDisjoint {d : ℕ} {a L : Fin d → ℝ} (hL : ∀ i, 0 < L i) :
    Pairwise fun n m : Fin d → Fin 3 ↦ Disjoint (extSubBox a L n) (extSubBox a L m) := by
  intro n m hnm
  rw [Set.disjoint_left]
  intro x hxn hxm
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hnm
  have h1 := hxn.2 i
  have h2 := hxm.2 i
  have hLi := hL i
  have hdiff : |(x - boxShiftVec L n) i - (x - boxShiftVec L m) i| < L i := by
    rw [abs_lt]
    exact ⟨by linarith, by linarith⟩
  have heq : (x - boxShiftVec L n) i - (x - boxShiftVec L m) i =
      (((m i : ℤ) - (n i : ℤ) : ℤ) : ℝ) * L i := by
    simp only [PiLp.sub_apply, boxShiftVec_apply, Int.cast_sub]
    ring
  rw [heq, abs_mul, abs_of_pos hLi] at hdiff
  have hne : (m i : ℤ) - (n i : ℤ) ≠ 0 := by
    intro h0
    have heqv : (m i : ℤ) = (n i : ℤ) := sub_eq_zero.mp h0
    exact hi (Fin.ext (Int.ofNat.inj heqv)).symm
  have hge1 : (1 : ℝ) ≤ |(((m i : ℤ) - (n i : ℤ) : ℤ) : ℝ)| := by
    exact_mod_cast Int.one_le_abs hne
  have hmul : L i ≤ |(((m i : ℤ) - (n i : ℤ) : ℤ) : ℝ)| * L i :=
    le_mul_of_one_le_left hLi.le hge1
  linarith

private lemma iUnion_extSubBox_ae_eq {d : ℕ} (a L : Fin d → ℝ) :
    (⋃ n : Fin d → Fin 3, extSubBox a L n) =ᵐ[volume] extOpenPeriodicBox a L := by
  have hsub : (⋃ n : Fin d → Fin 3, extSubBox a L n) ⊆ extOpenPeriodicBox a L :=
    iUnion_subset fun _ ↦ inter_subset_left
  refine ae_eq_set.mpr ⟨by rw [sdiff_eq_empty.mpr hsub, measure_empty], ?_⟩
  have hplanes : extOpenPeriodicBox a L \ (⋃ n : Fin d → Fin 3, extSubBox a L n) ⊆
      ⋃ i : Fin d, ({x : EuclideanSpace ℝ (Fin d) | x i = a i} ∪
        {x : EuclideanSpace ℝ (Fin d) | x i = a i + L i}) := by
    intro x ⟨hx, hnot⟩
    by_contra hnone
    simp only [mem_iUnion, mem_union, mem_ofPred_eq, not_exists, not_or] at hnone
    have hex : ∀ i : Fin d, ∃ c : Fin 3,
        a i < x i - (((c : ℤ) - 1 : ℤ) : ℝ) * L i ∧
        x i - (((c : ℤ) - 1 : ℤ) : ℝ) * L i < a i + L i := fun i ↦ by
      have hxi := hx i
      obtain ⟨hne1, hne2⟩ := hnone i
      rcases lt_or_gt_of_ne hne1 with hlt | hgt
      · exact ⟨0, by norm_num; constructor <;> linarith⟩
      · rcases lt_or_gt_of_ne hne2 with hlt2 | hgt2
        · exact ⟨1, by norm_num; exact ⟨hgt, hlt2⟩⟩
        · exact ⟨2, by norm_num; constructor <;> linarith⟩
    choose n hn using hex
    refine hnot (mem_iUnion.mpr ⟨n, hx, fun i ↦ ?_⟩)
    simpa only [PiLp.sub_apply, boxShiftVec_apply] using hn i
  have hnull (i : Fin d) (c : ℝ) : volume {x : EuclideanSpace ℝ (Fin d) | x i = c} = 0 := by
    classical
    have hpre : {x : EuclideanSpace ℝ (Fin d) | x i = c} =
        WithLp.ofLp ⁻¹' Set.univ.pi (fun k ↦ if k = i then {c} else Set.univ) := by
      ext x
      simp
    rw [hpre, (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
      (MeasurableSet.univ_pi fun k ↦ by by_cases hki : k = i <;> simp [hki]).nullMeasurableSet]
    change (Measure.pi fun _ : Fin d ↦ (volume : Measure ℝ)) _ = 0
    rw [Measure.pi_pi]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  refine measure_mono_null hplanes ?_
  exact measure_iUnion_null fun i ↦ measure_union_null (hnull i (a i)) (hnull i (a i + L i))

private lemma setIntegral_extOpenPeriodicBox_mul_eq_openPeriodicBox {d : ℕ}
    {a L : Fin d → ℝ} (hL : ∀ i, 0 < L i) {φ g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ_cont : Continuous φ) (hφ_sub : tsupport φ ⊆ extOpenPeriodicBox a L)
    (hφ_cs : HasCompactSupport φ) (hg_int : IntegrableOn g (extOpenPeriodicBox a L) volume)
    (hg_per : IsAeBoxPeriodicOnExt a L g) :
    ∫ x in extOpenPeriodicBox a L, φ x * g x =
      ∫ y in openPeriodicBox a L, (∑ n : Fin d → Fin 3, φ (y + boxShiftVec L n)) * g y := by
  obtain ⟨C, hC⟩ := hφ_cont.bounded_above_of_compact_support hφ_cs
  have hprod_int : IntegrableOn (fun x ↦ φ x * g x) (extOpenPeriodicBox a L) volume := by
    refine (hg_int.norm.const_mul C).mono'
      (hφ_cont.aestronglyMeasurable.mul hg_int.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)
  rw [setIntegral_congr_set (iUnion_extSubBox_ae_eq a L).symm,
    integral_iUnion_fintype (fun n ↦ (isOpen_extSubBox a L n).measurableSet)
      (extSubBox_pairwiseDisjoint hL)
      (fun n ↦ hprod_int.mono_set inter_subset_left)]
  have hterm (n : Fin d → Fin 3) :
      ∫ x in extSubBox a L n, φ x * g x =
        ∫ y in openPeriodicBox a L, φ (y + boxShiftVec L n) * g y := by
    have hcongr : ∫ x in extSubBox a L n, φ x * g x =
        ∫ x in extSubBox a L n, φ x * g (x - boxShiftVec L n) :=
      integral_congr_ae ((hg_per n).mono fun x hx ↦ congrArg (φ x * ·) hx)
    rw [hcongr]
    let v := boxShiftVec L n
    have hsub : ∫ x in extSubBox a L n, φ x * g (x - v) =
        ∫ y in (fun y ↦ y + v) ⁻¹' extSubBox a L n, φ (y + v) * g y := by
      have hmp := measurePreserving_add_right (volume : Measure (EuclideanSpace ℝ (Fin d))) v
      have hemb := (Homeomorph.addRight v).measurableEmbedding
      simpa [add_sub_cancel_right] using
        (hmp.setIntegral_preimage_emb hemb (fun x ↦ φ x * g (x - v)) (extSubBox a L n)).symm
    rw [hsub]
    have hpre : (fun y ↦ y + v) ⁻¹' extSubBox a L n =
        openPeriodicBox a L ∩ {y | y + v ∈ extOpenPeriodicBox a L} := by
      ext y
      simp only [mem_preimage, extSubBox, mem_inter_iff, mem_ofPred_eq, v, add_sub_cancel_right,
        and_comm]
    rw [hpre]
    symm
    refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
      (isOpen_openPeriodicBox a L).measurableSet.nullMeasurableSet inter_subset_left ?_
    refine Filter.Eventually.of_forall fun y ⟨hy_box, hnot⟩ ↦ ?_
    have hnot_ext : y + v ∉ extOpenPeriodicBox a L := fun hm ↦ hnot ⟨hy_box, hm⟩
    have hφ0 : φ (y + v) = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hnot_ext (hφ_sub hm)
    change φ (y + v) * g y = 0
    rw [hφ0, zero_mul]
  simp_rw [hterm]
  have hint_shift (n : Fin d → Fin 3) :
      IntegrableOn (fun y ↦ φ (y + boxShiftVec L n) * g y) (openPeriodicBox a L) volume := by
    have hg_box : IntegrableOn g (openPeriodicBox a L) volume :=
      hg_int.mono_set (openPeriodicBox_subset_extOpenPeriodicBox a hL)
    refine (hg_box.norm.const_mul C).mono'
      ((hφ_cont.comp (continuous_id.add continuous_const)).aestronglyMeasurable.mul
        hg_box.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun y ↦ ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _)
  rw [← integral_finsetSum Finset.univ fun n _ ↦ hint_shift n]
  exact integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by dsimp only; rw [Finset.sum_mul])

/-! ### 4. Periodic box integration by parts -/

/-- Periodic box integration by parts in arbitrary dimension `d : ℕ`: if `f` has weak directional
derivative `df` along `e_j` on `extOpenPeriodicBox a L`, both `f` and `df` are integrable on
`extOpenPeriodicBox a L`, `f` is a.e. box-periodic on `extOpenPeriodicBox a L`, and `e` is smooth
and `L`-periodic, then
`∫ x in openPeriodicBox a L, lineDeriv ℝ e x (e_j) * f x = -∫ x in openPeriodicBox a L, e x * df x`.
-/
theorem setIntegral_openPeriodicBox_ibp {d : ℕ} {a L : Fin d → ℝ} (hL : ∀ i, 0 < L i)
    {f df e : EuclideanSpace ℝ (Fin d) → ℝ} {j : Fin d}
    (hdf : HasWeakLineDerivOn volume (extOpenPeriodicBoxOpens a L) f df
      (EuclideanSpace.single j 1))
    (hf_int : IntegrableOn f (extOpenPeriodicBox a L) volume)
    (hdf_int : IntegrableOn df (extOpenPeriodicBox a L) volume)
    (hf_per : IsAeBoxPeriodicOnExt a L f)
    (he_smooth : ContDiff ℝ ∞ e)
    (he_per : IsPeriodicOnBox L e) :
    ∫ x in openPeriodicBox a L, lineDeriv ℝ e x (EuclideanSpace.single j 1) * f x =
      -∫ x in openPeriodicBox a L, e x * df x := by
  let φ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ boxWin a L x * e x
  have hφ_smooth : ContDiff ℝ ∞ φ := (boxWin_contDiff a L).mul he_smooth
  have hφ_cs : HasCompactSupport φ := (boxWin_hasCompactSupport a hL).mul_right
  have hφ_sub : tsupport φ ⊆ extOpenPeriodicBox a L :=
    (tsupport_mul_subset_left (f := boxWin a L) (g := e)).trans
      (boxWin_tsupport_subset_ext a hL)
  let Φ : 𝓓(extOpenPeriodicBoxOpens a L, ℝ) := ⟨φ, hφ_smooth, hφ_cs, hφ_sub⟩
  have hibp_raw := hdf.integral_lineDeriv_smul_eq_neg_integral_smul Φ
  have hibp : (∫ x in extOpenPeriodicBox a L,
        lineDeriv ℝ φ x (EuclideanSpace.single j 1) * f x) =
      -∫ x in extOpenPeriodicBox a L, φ x * df x := by
    have h1 := setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul (μ := volume) (w := f) Φ
      (EuclideanSpace.single j 1)
    have h2 := setIntegral_smul_eq_integral_smul (μ := volume) (w := df) Φ
    change (∫ x in (extOpenPeriodicBoxOpens a L : Set _),
        lineDeriv ℝ (Φ : EuclideanSpace ℝ (Fin d) → ℝ) x (EuclideanSpace.single j 1) • f x) =
      -∫ x in (extOpenPeriodicBoxOpens a L : Set _),
        (Φ : EuclideanSpace ℝ (Fin d) → ℝ) x • df x
    rw [h1, h2]
    exact hibp_raw
  have hld_cont : Continuous (fun x ↦ lineDeriv ℝ φ x (EuclideanSpace.single j 1)) := by
    have heq : (fun x ↦ lineDeriv ℝ φ x (EuclideanSpace.single j 1)) =
        fun x ↦ fderiv ℝ φ x (EuclideanSpace.single j 1) :=
      funext fun x ↦ ((hφ_smooth.differentiable (by simp)).differentiableAt).lineDeriv_eq_fderiv
    rw [heq]
    exact (hφ_smooth.continuous_fderiv (by simp)).clm_apply continuous_const
  have hld_tsub : tsupport (fun x ↦ lineDeriv ℝ φ x (EuclideanSpace.single j 1)) ⊆ tsupport φ :=
    closure_minimal (fun x hx ↦ by
      by_contra hnot
      exact hx (lineDeriv_of_notMem_tsupport hnot (EuclideanSpace.single j 1))) isClosed_closure
  have hld_sub : tsupport (fun x ↦ lineDeriv ℝ φ x (EuclideanSpace.single j 1)) ⊆
      extOpenPeriodicBox a L := hld_tsub.trans hφ_sub
  have hld_cs : HasCompactSupport (fun x ↦ lineDeriv ℝ φ x (EuclideanSpace.single j 1)) :=
    hφ_cs.of_isClosed_subset isClosed_closure hld_tsub
  have hlhs := setIntegral_extOpenPeriodicBox_mul_eq_openPeriodicBox hL hld_cont hld_sub hld_cs
    hf_int hf_per
  have hrhs := setIntegral_extOpenPeriodicBox_mul_eq_openPeriodicBox hL hφ_smooth.continuous
    hφ_sub hφ_cs hdf_int (isAeBoxPeriodicOnExt_of_hasWeakLineDerivOn hL hdf hf_per)
  have hsum_φ : ∀ y ∈ openPeriodicBox a L,
      ∑ n : Fin d → Fin 3, φ (y + boxShiftVec L n) = e y := fun y hy ↦ by
    simp only [φ, he_per.apply_add_boxShiftVec]
    rw [← Finset.sum_mul]
    have hy' : ∀ i : Fin d, a i - L i / 4 < y i ∧ y i < a i + 5 * L i / 4 := fun i ↦ by
      have hi := hy i
      have hLi := hL i
      exact ⟨by linarith, by linarith⟩
    rw [sum_boxWin_shift_eq_one hL hy', one_mul]
  have hsum_ld : ∀ y ∈ openPeriodicBox a L,
      ∑ n : Fin d → Fin 3,
        lineDeriv ℝ φ (y + boxShiftVec L n) (EuclideanSpace.single j 1) =
        lineDeriv ℝ e y (EuclideanSpace.single j 1) := fun y hy ↦ by
    have hprod_ld (x : EuclideanSpace ℝ (Fin d)) :
        lineDeriv ℝ φ x (EuclideanSpace.single j 1) =
          lineDeriv ℝ (boxWin a L) x (EuclideanSpace.single j 1) * e x +
            boxWin a L x * lineDeriv ℝ e x (EuclideanSpace.single j 1) := by
      have hd1 : DifferentiableAt ℝ (boxWin a L) x :=
        ((boxWin_contDiff a L).differentiable (by simp)).differentiableAt
      have hd2 : DifferentiableAt ℝ e x :=
        ((he_smooth.differentiable (by simp)).differentiableAt)
      have hm := (hd1.hasFDerivAt.mul hd2.hasFDerivAt).hasLineDerivAt (EuclideanSpace.single j 1)
      have huniq := hm.lineDeriv
      have h1 : lineDeriv ℝ φ x (EuclideanSpace.single j 1) =
          boxWin a L x * fderiv ℝ e x (EuclideanSpace.single j 1) +
            e x * fderiv ℝ (boxWin a L) x (EuclideanSpace.single j 1) := by
        simpa [φ, Pi.mul_def, smul_eq_mul] using huniq
      rw [h1, hd1.lineDeriv_eq_fderiv, hd2.lineDeriv_eq_fderiv]
      ring
    have hld_per (n : Fin d → Fin 3) :
        lineDeriv ℝ e (y + boxShiftVec L n) (EuclideanSpace.single j 1) =
          lineDeriv ℝ e y (EuclideanSpace.single j 1) := by
      have hd : DifferentiableAt ℝ e (y + boxShiftVec L n) :=
        ((he_smooth.differentiable (by simp)).differentiableAt)
      have hcomp := hd.hasFDerivAt.comp y ((hasFDerivAt_id y).add_const (boxShiftVec L n))
      rw [ContinuousLinearMap.comp_id] at hcomp
      have heqfun : (e ∘ fun x ↦ id x + boxShiftVec L n) = e :=
        funext fun z ↦ he_per.apply_add_boxShiftVec n z
      rw [heqfun] at hcomp
      have hde : DifferentiableAt ℝ e y := ((he_smooth.differentiable (by simp)).differentiableAt)
      rw [hd.lineDeriv_eq_fderiv, hde.lineDeriv_eq_fderiv, hcomp.unique hde.hasFDerivAt]
    simp_rw [hprod_ld, he_per.apply_add_boxShiftVec, hld_per, Finset.sum_add_distrib,
      ← Finset.sum_mul, sum_lineDeriv_boxWin_shift_eq_zero hL hy j, zero_mul, zero_add]
    have hy' : ∀ i : Fin d, a i - L i / 4 < y i ∧ y i < a i + 5 * L i / 4 := fun i ↦ by
      have hi := hy i
      have hLi := hL i
      exact ⟨by linarith, by linarith⟩
    rw [sum_boxWin_shift_eq_one hL hy', one_mul]
  have h1 : (∫ y in openPeriodicBox a L,
        (∑ n : Fin d → Fin 3, lineDeriv ℝ φ (y + boxShiftVec L n) (EuclideanSpace.single j 1)) *
          f y) =
      ∫ y in openPeriodicBox a L, lineDeriv ℝ e y (EuclideanSpace.single j 1) * f y :=
    setIntegral_congr_fun (isOpen_openPeriodicBox a L).measurableSet fun y hy ↦ by
      rw [hsum_ld y hy]
  have h2 : (∫ y in openPeriodicBox a L,
        (∑ n : Fin d → Fin 3, φ (y + boxShiftVec L n)) * df y) =
      ∫ y in openPeriodicBox a L, e y * df y :=
    setIntegral_congr_fun (isOpen_openPeriodicBox a L).measurableSet fun y hy ↦ by
      rw [hsum_φ y hy]
  rw [← h1, ← hlhs, hibp, hrhs, h2]

/-! ### 5. Non-vacuity witness -/

private example :
    let a : Fin 2 → ℝ := ![0, 1]
    let L : Fin 2 → ℝ := ![2 * Real.pi, 3]
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ Real.sin (x 0)
    let df : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ Real.cos (x 0)
    let e : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ Real.cos (x 0)
    (∀ i : Fin 2, 0 < L i) ∧
    HasWeakLineDerivOn volume (extOpenPeriodicBoxOpens a L) f df (EuclideanSpace.single 0 1) ∧
    IntegrableOn f (extOpenPeriodicBox a L) volume ∧
    IntegrableOn df (extOpenPeriodicBox a L) volume ∧
    IsAeBoxPeriodicOnExt a L f ∧
    ContDiff ℝ ∞ e ∧
    IsPeriodicOnBox L e ∧
    (∫ x in openPeriodicBox a L, lineDeriv ℝ e x (EuclideanSpace.single 0 1) * f x =
      -∫ x in openPeriodicBox a L, e x * df x) := by
  intro a L f df e
  have hL : ∀ i : Fin 2, 0 < L i := fun i ↦ by
    fin_cases i
    · exact Real.two_pi_pos
    · norm_num [L]
  have hfin : volume (extOpenPeriodicBox a L) < ⊤ := by
    have hpre : extOpenPeriodicBox a L =
        WithLp.ofLp ⁻¹' Set.univ.pi (fun i : Fin 2 ↦ Ioo (a i - L i) (a i + 2 * L i)) := by
      ext x
      simp only [extOpenPeriodicBox, mem_ofPred_eq, mem_preimage, mem_univ_pi, mem_Ioo]
    rw [hpre, (PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo).nullMeasurableSet]
    change (Measure.pi fun _ : Fin 2 ↦ (volume : Measure ℝ)) _ < ⊤
    rw [Measure.pi_pi, Fin.prod_univ_two]
    exact ENNReal.mul_lt_top (by simp [Real.volume_Ioo]) (by simp [Real.volume_Ioo])
  have hf_cont : Continuous f :=
    Real.continuous_sin.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
  have hdf_cont : Continuous df :=
    Real.continuous_cos.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
  have hf_int : IntegrableOn f (extOpenPeriodicBox a L) volume :=
    (integrableOn_const (C := (1 : ℝ)) hfin.ne).mono' hf_cont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ by simpa [f] using Real.abs_sin_le_one (x 0))
  have hdf_int : IntegrableOn df (extOpenPeriodicBox a L) volume :=
    (integrableOn_const (C := (1 : ℝ)) hfin.ne).mono' hdf_cont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ by simpa [df] using Real.abs_cos_le_one (x 0))
  have hdf : HasWeakLineDerivOn volume (extOpenPeriodicBoxOpens a L) f df
      (EuclideanSpace.single 0 1) := by
    refine hasWeakLineDerivOn_of_hasLineDerivAt hf_int.locallyIntegrableOn
      hdf_int.locallyIntegrableOn fun x _ ↦ ?_
    have hfd := (Real.hasDerivAt_sin (x 0)).comp_hasFDerivAt x
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
    simpa [f, df, Function.comp_def, EuclideanSpace.single] using
      hfd.hasLineDerivAt (EuclideanSpace.single 0 1)
  have hf_per0 : IsPeriodicOnBox L f := by
    intro x i
    fin_cases i
    · simp [f, L, EuclideanSpace.single, Real.sin_add_two_pi]
    · simp [f, EuclideanSpace.single]
  have hf_per : IsAeBoxPeriodicOnExt a L f := hf_per0.isAeBoxPeriodicOnExt
  have he_smooth : ContDiff ℝ ∞ e :=
    Real.contDiff_cos.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have he_per : IsPeriodicOnBox L e := by
    intro x i
    fin_cases i
    · simp [e, L, EuclideanSpace.single, Real.cos_add_two_pi]
    · simp [e, EuclideanSpace.single]
  exact ⟨hL, hdf, hf_int, hdf_int, hf_per, he_smooth, he_per,
    setIntegral_openPeriodicBox_ibp hL hdf hf_int hdf_int hf_per he_smooth he_per⟩

end PaperLib.Analysis.Fourier
