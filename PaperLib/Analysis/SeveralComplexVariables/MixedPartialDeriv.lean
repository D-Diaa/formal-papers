/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SeveralComplexVariables.MonomialSeries.CauchyTaylor
public import PaperLib.Analysis.UnconditionalBasisRigidity.PolydiscHardy
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Module.Convex
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Complex.IteratedDeriv
import TauCeti.Analysis.Complex.PartialDeriv

/-!
# Mixed Coordinate Partial Derivatives on Polydiscs

This module develops the calculus of iterated coordinate derivatives `Complex.coordIteratedDeriv`
and multivariate mixed partial derivatives `Complex.mixedPartialDeriv` for complex-valued maps on
`Fin n → ℂ`, together with closed-form evaluations on separable products, monomials, and rational
Cauchy--Szegő kernels, and power-series differentiation and vanishing characterizations for
holomorphic functions on `unitPolydisc n` under standard Lean axioms.

## Main declarations

* `Complex.coordIteratedDeriv`, `Complex.mixedPartialDeriv`,
  `Complex.mixedPartialDeriv_congr_nhds`: iterated single-coordinate and multivariate mixed
  partial derivative operators and local germ invariance.
* `Complex.differentiableOn_coordIteratedDeriv`, `Complex.differentiableOn_mixedPartialDeriv`,
  `Complex.continuousOn_mixedPartialDeriv`, `Complex.mixedPartialDeriv_add_of_differentiableOn`,
  `Complex.mixedPartialDeriv_const_mul`,
  `Complex.mixedPartialDeriv_finset_sum_of_differentiableOn`: preservation of holomorphicity and
  linearity on open sets.
* `Complex.mixedPartialDeriv_prod_coord`, `Complex.mixedPartialDeriv_monomial`,
  `Complex.mixedPartialDeriv_monomial_eq_zero_of_lt`, `Complex.iteratedDeriv_inv_one_sub_mul`,
  `Complex.mixedPartialDeriv_prod_inv_one_sub_mul`,
  `Complex.iteratedDeriv_pow_div_one_sub_pow_zero`,
  `Complex.mixedPartialDeriv_prod_pow_div_one_sub_pow_zero`: separable product rule and closed
  monomial and rational kernel formulas.
* `Complex.hasSum_mixedPartialDeriv_unitPolydisc`,
  `Complex.mixedPartialDeriv_zero_eq_factorial_mul_holomorphicTaylorCoeff`,
  `Complex.holomorphicTaylorCoeff_mixedPartialDeriv_unitPolydisc`,
  `Complex.eqOn_zero_unitPolydisc_of_eqOn_zero_open`,
  `Complex.forall_mem_unitPolydisc_mixedPartialDeriv_eq_zero_iff`: termwise power-series
  expansion, Taylor-coefficient shift, identity principle, and Taylor-vanishing characterization
  on the open unit polydisc.
* `Complex.mixedPartialDeriv_two_rational_monomial_eval`,
  `Complex.mixedPartialDeriv_two_poly_eq_zero`: concrete two-variable non-vanishing and vanishing
  checks.
-/

public section

open Filter Function Metric Set Topology

namespace Complex

/-! ### Coordinate and Mixed Partial Derivatives -/

/-- The `m`-th complex partial derivative of `f : (Fin n → ℂ) → ℂ` along the `i`-th coordinate
at `z`, defined by restricting `f` to the complex line `ζ ↦ Function.update z i ζ`. -/
noncomputable def coordIteratedDeriv {n : ℕ} (i : Fin n) (m : ℕ)
    (f : (Fin n → ℂ) → ℂ) (z : Fin n → ℂ) : ℂ :=
  iteratedDeriv m (fun ζ : ℂ ↦ f (Function.update z i ζ)) (z i)

/-- Unapplied definitional equation for `Complex.coordIteratedDeriv`. -/
theorem coordIteratedDeriv_def {n : ℕ} (i : Fin n) (m : ℕ) (f : (Fin n → ℂ) → ℂ) :
    coordIteratedDeriv i m f =
      fun z ↦ iteratedDeriv m (fun ζ : ℂ ↦ f (Function.update z i ζ)) (z i) := by
  rfl

@[simp]
theorem coordIteratedDeriv_apply {n : ℕ} (i : Fin n) (m : ℕ)
    (f : (Fin n → ℂ) → ℂ) (z : Fin n → ℂ) :
    coordIteratedDeriv i m f z =
      iteratedDeriv m (fun ζ : ℂ ↦ f (Function.update z i ζ)) (z i) := by
  rfl

/-- Zero-order identity for `Complex.coordIteratedDeriv`. -/
theorem coordIteratedDeriv_zero {n : ℕ} (i : Fin n) (f : (Fin n → ℂ) → ℂ) (z : Fin n → ℂ) :
    coordIteratedDeriv i 0 f z = f z := by
  simp [coordIteratedDeriv_apply]

/-- The mixed coordinate partial derivative $\partial^k f(z) =
\partial_{z_0}^{k_0} \cdots \partial_{z_{n-1}}^{k_{n-1}} f(z)$ of order `k : Fin n → ℕ`, defined
by right-folding `Complex.coordIteratedDeriv` across the coordinates `Fin n`. -/
noncomputable def mixedPartialDeriv {n : ℕ} (k : Fin n → ℕ)
    (f : (Fin n → ℂ) → ℂ) (z : Fin n → ℂ) : ℂ :=
  Fin.foldr n (fun i g ↦ coordIteratedDeriv i (k i) g) f z

/-- Unapplied definitional equation for `Complex.mixedPartialDeriv`. -/
theorem mixedPartialDeriv_def {n : ℕ} (k : Fin n → ℕ) (f : (Fin n → ℂ) → ℂ) :
    mixedPartialDeriv k f = Fin.foldr n (fun i g ↦ coordIteratedDeriv i (k i) g) f := by
  rfl

private lemma foldr_id_eq {α : Type*} : ∀ m : ℕ, ∀ x : α, Fin.foldr m (fun _ y ↦ y) x = x
  | 0, _ => rfl
  | m + 1, x => (Fin.foldr_succ _ _).trans (foldr_id_eq m x)

@[simp]
theorem mixedPartialDeriv_zero {n : ℕ} (f : (Fin n → ℂ) → ℂ) :
    mixedPartialDeriv (0 : Fin n → ℕ) f = f := by
  have hstep : (fun (i : Fin n) (g : (Fin n → ℂ) → ℂ) ↦ coordIteratedDeriv i 0 g) =
      fun _ g ↦ g := funext fun i ↦ funext fun g ↦ funext (coordIteratedDeriv_zero i g)
  rw [mixedPartialDeriv_def]
  simp only [Pi.zero_apply, hstep]
  exact foldr_id_eq n f

@[simp]
theorem mixedPartialDeriv_zero_apply {n : ℕ} (f : (Fin n → ℂ) → ℂ) (z : Fin n → ℂ) :
    mixedPartialDeriv (0 : Fin n → ℕ) f z = f z := by
  rw [mixedPartialDeriv_zero]

private lemma coordIteratedDeriv_zero_fun {n : ℕ} (i : Fin n) (m : ℕ) :
    coordIteratedDeriv i m (0 : (Fin n → ℂ) → ℂ) = 0 := by
  ext z; simp [coordIteratedDeriv_apply]

@[simp]
theorem mixedPartialDeriv_zero_fun {n : ℕ} (k : Fin n → ℕ) :
    mixedPartialDeriv k (0 : (Fin n → ℂ) → ℂ) = 0 := by
  rw [mixedPartialDeriv_def]
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [Fin.foldr_succ]
    change coordIteratedDeriv 0 (k 0)
      (Fin.foldr m (fun i g ↦ coordIteratedDeriv i.succ (k i.succ) g) 0) = 0
    have hrec : ∀ (l : ℕ) (idx : Fin l → Fin (m + 1)) (ord : Fin l → ℕ),
        Fin.foldr l (fun j g ↦ coordIteratedDeriv (idx j) (ord j) g)
          (0 : (Fin (m + 1) → ℂ) → ℂ) = 0 := by
      intro l
      induction l with
      | zero => intro _ _; rfl
      | succ l ihl =>
        intro idx ord
        rw [Fin.foldr_succ, ihl (fun j ↦ idx j.succ) (fun j ↦ ord j.succ),
          coordIteratedDeriv_zero_fun]
    rw [hrec m Fin.succ (fun i ↦ k i.succ), coordIteratedDeriv_zero_fun]

private lemma eqOn_coordIteratedDeriv_of_isOpen {n : ℕ} {U : Set (Fin n → ℂ)}
    (hU : IsOpen U) {f g : (Fin n → ℂ) → ℂ} (hfg : EqOn f g U) (i : Fin n) (m : ℕ) :
    EqOn (coordIteratedDeriv i m f) (coordIteratedDeriv i m g) U := by
  intro w hw
  have hmem : (fun ζ : ℂ ↦ Function.update w i ζ) ⁻¹' U ∈ 𝓝 (w i) :=
    (hU.preimage (continuous_const.update i continuous_id)).mem_nhds (by simpa using hw)
  have hev : (fun ζ : ℂ ↦ f (Function.update w i ζ)) =ᶠ[𝓝 (w i)]
      (fun ζ : ℂ ↦ g (Function.update w i ζ)) :=
    Filter.eventually_of_mem hmem fun _ hζ ↦ hfg hζ
  simpa only [coordIteratedDeriv_apply] using hev.iteratedDeriv_eq m

private lemma eqOn_foldr_coordIteratedDeriv_of_isOpen :
    ∀ {m n : ℕ} (idx : Fin m → Fin n) (ord : Fin m → ℕ) {U : Set (Fin n → ℂ)}
      (_hU : IsOpen U) {f g : (Fin n → ℂ) → ℂ} (_hfg : EqOn f g U),
      EqOn (Fin.foldr m (fun j h ↦ coordIteratedDeriv (idx j) (ord j) h) f)
        (Fin.foldr m (fun j h ↦ coordIteratedDeriv (idx j) (ord j) h) g) U
  | 0, _, _, _, _, _, _, _, hfg => hfg
  | m + 1, _, idx, ord, _, hU, _, _, hfg => by
    rw [Fin.foldr_succ, Fin.foldr_succ]
    exact eqOn_coordIteratedDeriv_of_isOpen hU
      (eqOn_foldr_coordIteratedDeriv_of_isOpen (fun j ↦ idx j.succ) (fun j ↦ ord j.succ) hU hfg)
      (idx 0) (ord 0)

/-- Local germ invariance: if `f` and `g` agree on a neighborhood of `z`, then their mixed partial
derivatives of every order `k` agree at `z`. -/
theorem mixedPartialDeriv_congr_nhds {n : ℕ} {f g : (Fin n → ℂ) → ℂ} {z : Fin n → ℂ}
    (h : f =ᶠ[𝓝 z] g) (k : Fin n → ℕ) :
    mixedPartialDeriv k f z = mixedPartialDeriv k g z := by
  obtain ⟨U, hU_sub, hU_open, hzU⟩ := _root_.mem_nhds_iff.mp h
  exact eqOn_foldr_coordIteratedDeriv_of_isOpen id k hU_open (fun _ hw ↦ hU_sub hw) hzU

/-! ### Holomorphicity and Linearity on Open Sets -/

private lemma coordIteratedDeriv_succ' {n : ℕ} (i : Fin n) (m : ℕ)
    (f : (Fin n → ℂ) → ℂ) (z : Fin n → ℂ) :
    coordIteratedDeriv i (m + 1) f z = coordIteratedDeriv i m (coordIteratedDeriv i 1 f) z := by
  rw [coordIteratedDeriv_apply, iteratedDeriv_succ']
  have hfun : deriv (fun ζ : ℂ ↦ f (Function.update z i ζ)) =
      fun ζ : ℂ ↦ coordIteratedDeriv i 1 f (Function.update z i ζ) := by
    ext ζ; simp [coordIteratedDeriv_apply, Function.update_idem]
  rw [hfun, ← coordIteratedDeriv_apply]

private lemma differentiableOn_coordIteratedDeriv_one {n : ℕ} {U : Set (Fin n → ℂ)}
    (hU : IsOpen U) {f : (Fin n → ℂ) → ℂ} (hf : DifferentiableOn ℂ f U) (i : Fin n) :
    DifferentiableOn ℂ (coordIteratedDeriv i 1 f) U := by
  have hf_fderiv : DifferentiableOn ℂ (fderiv ℂ f) U :=
    ((hf.analyticOnNhd_of_finiteDimensional hU).fderiv_of_isOpen hU).differentiableOn
  refine (hf_fderiv.clm_apply (differentiableOn_const (Pi.single i 1))).congr fun z hz ↦ ?_
  have hp := TauCeti.partialDeriv_eq_deriv_update (hf.differentiableAt (hU.mem_nhds hz)) i
  rw [TauCeti.partialDeriv_apply] at hp
  rw [coordIteratedDeriv_apply, iteratedDeriv_one, ← hp]

/-- Iterated partial differentiation along coordinate `i` preserves holomorphicity on any open
subset `U ⊆ Fin n → ℂ`. -/
theorem differentiableOn_coordIteratedDeriv {n : ℕ} {U : Set (Fin n → ℂ)} (hU : IsOpen U)
    {f : (Fin n → ℂ) → ℂ} (hf : DifferentiableOn ℂ f U) (i : Fin n) (m : ℕ) :
    DifferentiableOn ℂ (coordIteratedDeriv i m f) U := by
  induction m generalizing f with
  | zero => exact hf.congr fun z _ ↦ coordIteratedDeriv_zero i f z
  | succ m ih =>
    exact (ih (differentiableOn_coordIteratedDeriv_one hU hf i)).congr fun z _ ↦
      coordIteratedDeriv_succ' i m f z

private lemma differentiableOn_foldr_coordIteratedDeriv :
    ∀ {m n : ℕ} (idx : Fin m → Fin n) (ord : Fin m → ℕ) {U : Set (Fin n → ℂ)}
      (_hU : IsOpen U) {f : (Fin n → ℂ) → ℂ} (_hf : DifferentiableOn ℂ f U),
      DifferentiableOn ℂ (Fin.foldr m (fun j g ↦ coordIteratedDeriv (idx j) (ord j) g) f) U
  | 0, _, _, _, _, _, _, hf => hf
  | m + 1, _, idx, ord, _, hU, _, hf => by
    rw [Fin.foldr_succ]
    exact differentiableOn_coordIteratedDeriv hU
      (differentiableOn_foldr_coordIteratedDeriv
        (fun j ↦ idx j.succ) (fun j ↦ ord j.succ) hU hf) (idx 0) (ord 0)

/-- Mixed partial differentiation of any multi-order `k` preserves holomorphicity on any open
subset `U ⊆ Fin n → ℂ`. -/
theorem differentiableOn_mixedPartialDeriv {n : ℕ} {U : Set (Fin n → ℂ)} (hU : IsOpen U)
    {f : (Fin n → ℂ) → ℂ} (hf : DifferentiableOn ℂ f U) (k : Fin n → ℕ) :
    DifferentiableOn ℂ (mixedPartialDeriv k f) U := by
  rw [mixedPartialDeriv_def]
  exact differentiableOn_foldr_coordIteratedDeriv id k hU hf

/-- Every mixed partial derivative of a holomorphic function on an open set `U` is continuous
on `U`. -/
theorem continuousOn_mixedPartialDeriv {n : ℕ} {U : Set (Fin n → ℂ)} (hU : IsOpen U)
    {f : (Fin n → ℂ) → ℂ} (hf : DifferentiableOn ℂ f U) (k : Fin n → ℕ) :
    ContinuousOn (mixedPartialDeriv k f) U :=
  (differentiableOn_mixedPartialDeriv hU hf k).continuousOn

private lemma differentiableAt_update_coord {n : ℕ} (z : Fin n → ℂ) (i : Fin n) (ζ : ℂ) :
    DifferentiableAt ℂ (fun w : ℂ ↦ Function.update z i w) ζ :=
  differentiableAt_pi.mpr fun j ↦ by
    by_cases hji : j = i
    · subst hji; simpa only [Function.update_self] using differentiableAt_fun_id
    · simpa only [Function.update_of_ne hji] using differentiableAt_const (z j)

private lemma contDiffAt_update_of_differentiableOn {n : ℕ} {U : Set (Fin n → ℂ)}
    (hU : IsOpen U) {f : (Fin n → ℂ) → ℂ} (hf : DifferentiableOn ℂ f U)
    {z : Fin n → ℂ} (hz : z ∈ U) (i : Fin n) (m : ℕ) :
    ContDiffAt ℂ m (fun ζ : ℂ ↦ f (Function.update z i ζ)) (z i) := by
  have hopen : IsOpen ((fun ζ : ℂ ↦ Function.update z i ζ) ⁻¹' U) :=
    hU.preimage (continuous_const.update i continuous_id)
  have hdiff : DifferentiableOn ℂ (fun ζ : ℂ ↦ f (Function.update z i ζ))
      ((fun ζ : ℂ ↦ Function.update z i ζ) ⁻¹' U) := fun ζ hζ ↦
    ((hf.differentiableAt (hU.mem_nhds hζ)).comp ζ
      (differentiableAt_update_coord z i ζ)).differentiableWithinAt
  exact (hdiff.contDiffOn_of_finiteDimensional hopen).contDiffAt
    (hopen.mem_nhds (by simpa using hz))

private lemma coordIteratedDeriv_add_of_differentiableOn {n : ℕ} {U : Set (Fin n → ℂ)}
    (hU : IsOpen U) {f g : (Fin n → ℂ) → ℂ}
    (hf : DifferentiableOn ℂ f U) (hg : DifferentiableOn ℂ g U)
    (i : Fin n) (m : ℕ) {z : Fin n → ℂ} (hz : z ∈ U) :
    coordIteratedDeriv i m (f + g) z =
      coordIteratedDeriv i m f z + coordIteratedDeriv i m g z :=
  iteratedDeriv_fun_add
    (contDiffAt_update_of_differentiableOn hU hf hz i m)
    (contDiffAt_update_of_differentiableOn hU hg hz i m)

private lemma foldr_coordIteratedDeriv_add_of_differentiableOn :
    ∀ {m n : ℕ} (idx : Fin m → Fin n) (ord : Fin m → ℕ) {U : Set (Fin n → ℂ)}
      (_hU : IsOpen U) {f g : (Fin n → ℂ) → ℂ}
      (_hf : DifferentiableOn ℂ f U) (_hg : DifferentiableOn ℂ g U) {z : Fin n → ℂ}
      (_hz : z ∈ U),
      Fin.foldr m (fun j h ↦ coordIteratedDeriv (idx j) (ord j) h) (f + g) z =
        Fin.foldr m (fun j h ↦ coordIteratedDeriv (idx j) (ord j) h) f z +
          Fin.foldr m (fun j h ↦ coordIteratedDeriv (idx j) (ord j) h) g z
  | 0, _, _, _, _, _, _, _, _, _, _, _ => rfl
  | m + 1, _, idx, ord, U, hU, f, g, hf, hg, z, hz => by
    rw [Fin.foldr_succ, Fin.foldr_succ, Fin.foldr_succ]
    let F := Fin.foldr m (fun j h ↦ coordIteratedDeriv (idx j.succ) (ord j.succ) h)
    have hF_eq : EqOn (F (f + g)) (F f + F g) U := fun w hw ↦
      foldr_coordIteratedDeriv_add_of_differentiableOn
        (fun j ↦ idx j.succ) (fun j ↦ ord j.succ) hU hf hg hw
    have hF_f : DifferentiableOn ℂ (F f) U :=
      differentiableOn_foldr_coordIteratedDeriv (fun j ↦ idx j.succ) (fun j ↦ ord j.succ) hU hf
    have hF_g : DifferentiableOn ℂ (F g) U :=
      differentiableOn_foldr_coordIteratedDeriv (fun j ↦ idx j.succ) (fun j ↦ ord j.succ) hU hg
    exact (eqOn_coordIteratedDeriv_of_isOpen hU hF_eq (idx 0) (ord 0) hz).trans
      (coordIteratedDeriv_add_of_differentiableOn hU hF_f hF_g (idx 0) (ord 0) hz)

/-- Additivity of `Complex.mixedPartialDeriv` on functions holomorphic on an open set `U`. -/
theorem mixedPartialDeriv_add_of_differentiableOn {n : ℕ} {U : Set (Fin n → ℂ)} (hU : IsOpen U)
    {f g : (Fin n → ℂ) → ℂ} (hf : DifferentiableOn ℂ f U) (hg : DifferentiableOn ℂ g U)
    (k : Fin n → ℕ) {z : Fin n → ℂ} (hz : z ∈ U) :
    mixedPartialDeriv k (f + g) z = mixedPartialDeriv k f z + mixedPartialDeriv k g z := by
  rw [mixedPartialDeriv_def, mixedPartialDeriv_def, mixedPartialDeriv_def]
  exact foldr_coordIteratedDeriv_add_of_differentiableOn id k hU hf hg hz

private lemma coordIteratedDeriv_const_mul (c : ℂ) {n : ℕ} (i : Fin n) (m : ℕ)
    (f : (Fin n → ℂ) → ℂ) :
    coordIteratedDeriv i m (fun w ↦ c * f w) = fun w ↦ c * coordIteratedDeriv i m f w := by
  ext z
  exact iteratedDeriv_const_mul_field c (fun ζ : ℂ ↦ f (Function.update z i ζ))

private lemma foldr_coordIteratedDeriv_const_mul (c : ℂ) :
    ∀ {m n : ℕ} (idx : Fin m → Fin n) (ord : Fin m → ℕ) (f : (Fin n → ℂ) → ℂ),
      Fin.foldr m (fun j g ↦ coordIteratedDeriv (idx j) (ord j) g) (fun w ↦ c * f w) =
        fun w ↦ c * Fin.foldr m (fun j g ↦ coordIteratedDeriv (idx j) (ord j) g) f w
  | 0, _, _, _, _ => rfl
  | m + 1, _, idx, ord, f => by
    rw [Fin.foldr_succ, Fin.foldr_succ,
      foldr_coordIteratedDeriv_const_mul c (fun j ↦ idx j.succ) (fun j ↦ ord j.succ) f,
      coordIteratedDeriv_const_mul]

/-- Scalar-homogeneity of `Complex.mixedPartialDeriv` with respect to constant complex factors,
holding unconditionally without differentiability assumptions. -/
theorem mixedPartialDeriv_const_mul (c : ℂ) {n : ℕ} (k : Fin n → ℕ)
    (f : (Fin n → ℂ) → ℂ) (z : Fin n → ℂ) :
    mixedPartialDeriv k (fun w ↦ c * f w) z = c * mixedPartialDeriv k f z := by
  rw [mixedPartialDeriv_def, mixedPartialDeriv_def]
  exact congr_fun (foldr_coordIteratedDeriv_const_mul c id k f) z

/-- Finite-sum linearity of `Complex.mixedPartialDeriv` on functions holomorphic on an open set
`U`. -/
theorem mixedPartialDeriv_finset_sum_of_differentiableOn {ι : Type*} (s : Finset ι)
    {n : ℕ} {U : Set (Fin n → ℂ)} (hU : IsOpen U) {f : ι → (Fin n → ℂ) → ℂ}
    (hf : ∀ a ∈ s, DifferentiableOn ℂ (f a) U) (k : Fin n → ℕ) {z : Fin n → ℂ} (hz : z ∈ U) :
    mixedPartialDeriv k (fun w ↦ ∑ a ∈ s, f a w) z =
      ∑ a ∈ s, mixedPartialDeriv k (f a) z := by
  classical
  induction s using Finset.induction with
  | empty =>
    have hzero : (fun _ : Fin n → ℂ ↦ (0 : ℂ)) = (0 : (Fin n → ℂ) → ℂ) := rfl
    simp [hzero]
  | insert a s ha ih =>
    have hf_a : DifferentiableOn ℂ (f a) U := hf a (Finset.mem_insert_self a s)
    have hf_s : DifferentiableOn ℂ (fun w ↦ ∑ b ∈ s, f b w) U :=
      DifferentiableOn.fun_sum fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)
    have hfun : (fun w ↦ ∑ b ∈ insert a s, f b w) = f a + fun w ↦ ∑ b ∈ s, f b w := by
      ext w; simp [Finset.sum_insert ha]
    rw [hfun, mixedPartialDeriv_add_of_differentiableOn hU hf_a hf_s k hz,
      Finset.sum_insert ha, ih (fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))]

/-! ### Separable Product Formula and Closed-Form Evaluations -/

private lemma coordIteratedDeriv_prod_coord {n : ℕ} (i : Fin n) (m : ℕ) (g : Fin n → ℂ → ℂ) :
    coordIteratedDeriv i m (fun w ↦ ∏ j : Fin n, g j (w j)) =
      fun w ↦ ∏ j : Fin n, Function.update g i (iteratedDeriv m (g i)) j (w j) := by
  ext z
  rw [coordIteratedDeriv_apply]
  have hsplit (h : ℂ → ℂ) (ζ : ℂ) :
      (∏ j : Fin n, Function.update g i h j (Function.update z i ζ j)) =
        (∏ j ∈ Finset.univ.erase i, g j (z j)) * h ζ := by
    rw [← Finset.mul_prod_erase Finset.univ
      (fun j ↦ Function.update g i h j (Function.update z i ζ j)) (Finset.mem_univ i), mul_comm]
    simp only [Function.update_self]
    exact congrArg (· * h ζ) (Finset.prod_congr rfl fun j hj ↦ by
      simp [Finset.ne_of_mem_erase hj])
  have hfun : (fun ζ : ℂ ↦ ∏ j : Fin n, g j (Function.update z i ζ j)) =
      fun ζ ↦ (∏ j ∈ Finset.univ.erase i, g j (z j)) * g i ζ :=
    funext fun ζ ↦ by simpa using hsplit (g i) ζ
  have hR := hsplit (iteratedDeriv m (g i)) (z i)
  rw [Function.update_eq_self] at hR
  rw [hfun, hR, iteratedDeriv_const_mul_field]

private lemma foldr_prod_coord :
    ∀ {m n : ℕ} (idx : Fin m → Fin n) (_hinj : Function.Injective idx)
      (ord : Fin m → ℕ) (g : Fin n → ℂ → ℂ),
      Fin.foldr m (fun a h ↦ coordIteratedDeriv (idx a) (ord a) h)
        (fun w ↦ ∏ j : Fin n, g j (w j)) =
        fun w ↦ ∏ j : Fin n,
          (if ha : ∃ a : Fin m, idx a = j then
            iteratedDeriv (ord ha.choose) (g j) (w j)
          else g j (w j))
  | 0, _, _, _, _, g => by ext w; simp
  | m + 1, _, idx, hinj, ord, g => by
    let idx' : Fin m → Fin _ := fun a ↦ idx a.succ
    let ord' : Fin m → ℕ := fun a ↦ ord a.succ
    have hinj' : Function.Injective idx' := fun a b hab ↦ Fin.succ_injective _ (hinj hab)
    let g' : Fin _ → ℂ → ℂ := fun j ↦
      if ha : ∃ a : Fin m, idx' a = j then iteratedDeriv (ord' ha.choose) (g j) else g j
    have hg'_eq : (fun w : Fin _ → ℂ ↦ ∏ j,
        (if ha : ∃ a : Fin m, idx' a = j then
          iteratedDeriv (ord' ha.choose) (g j) (w j)
        else g j (w j))) = fun w ↦ ∏ j, g' j (w j) := by
      ext w; refine Finset.prod_congr rfl fun j _ ↦ ?_; dsimp [g']; split_ifs <;> rfl
    rw [Fin.foldr_succ, foldr_prod_coord idx' hinj' ord' g, hg'_eq, coordIteratedDeriv_prod_coord]
    ext w
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    by_cases hj0 : j = idx 0
    · subst hj0
      have hnot : ¬∃ a : Fin m, idx' a = idx 0 := fun ⟨a, ha⟩ ↦ Fin.succ_ne_zero a (hinj ha)
      have hg'0 : g' (idx 0) = g (idx 0) := by simp [g', hnot]
      simp only [Function.update_self, hg'0]
      split_ifs with h2
      · rw [hinj h2.choose_spec]
      · exact absurd ⟨0, rfl⟩ h2
    · simp only [Function.update_of_ne hj0, g']
      split_ifs with h1 h2 h2
      · rw [hinj (h2.choose_spec.trans h1.choose_spec.symm)]
      · exact absurd ⟨h1.choose.succ, h1.choose_spec⟩ h2
      · rcases h2 with ⟨b, hb⟩
        rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨a, rfl⟩
        · exact absurd hb.symm hj0
        · exact absurd ⟨a, hb⟩ h1
      · rfl

/-- **Separable product formula.** For any family of one-variable functions `g : Fin n → ℂ → ℂ`,
the mixed partial derivative of `w ↦ ∏ i, g i (w i)` factors unconditionally into the product of
the coordinate iterated derivatives `∏ i, iteratedDeriv (k i) (g i) (z i)`. -/
theorem mixedPartialDeriv_prod_coord {n : ℕ} (k : Fin n → ℕ) (g : Fin n → ℂ → ℂ)
    (z : Fin n → ℂ) :
    mixedPartialDeriv k (fun w ↦ ∏ i : Fin n, g i (w i)) z =
      ∏ i : Fin n, iteratedDeriv (k i) (g i) (z i) := by
  rw [mixedPartialDeriv_def]
  refine (congr_fun (foldr_prod_coord id Function.injective_id k g) z).trans
    (Finset.prod_congr rfl fun i _ ↦ by simp)

/-- **Monomial mixed partial derivative formula.** Applying `Complex.mixedPartialDeriv k` to the
monomial `w ↦ ∏ i, w i ^ α i` yields
`∏ i, ((α i).descFactorial (k i) : ℂ) * z i ^ (α i - k i)`. -/
@[simp]
theorem mixedPartialDeriv_monomial {n : ℕ} (k α : Fin n → ℕ) (z : Fin n → ℂ) :
    mixedPartialDeriv k (fun w ↦ ∏ i : Fin n, w i ^ α i) z =
      ∏ i : Fin n, ((α i).descFactorial (k i) : ℂ) * z i ^ (α i - k i) := by
  rw [mixedPartialDeriv_prod_coord k (fun i ζ ↦ ζ ^ α i) z]
  exact Finset.prod_congr rfl fun i _ ↦ iteratedDeriv_pow (α i) (k i)

/-- A mixed partial derivative of order `k` annihilates every monomial `w ↦ ∏ i, w i ^ α i` with
`α i < k i` in at least one coordinate `i`. -/
theorem mixedPartialDeriv_monomial_eq_zero_of_lt {n : ℕ} {k α : Fin n → ℕ}
    (h : ∃ i, α i < k i) (z : Fin n → ℂ) :
    mixedPartialDeriv k (fun w ↦ ∏ i : Fin n, w i ^ α i) z = 0 := by
  obtain ⟨i, hi⟩ := h
  rw [mixedPartialDeriv_monomial]
  exact Finset.prod_eq_zero (Finset.mem_univ i)
    (by simp [Nat.descFactorial_eq_zero_iff_lt.mpr hi])

/-- Closed-form `m`-th complex derivative of the one-dimensional Cauchy--Szegő factor
`ζ ↦ (1 - a * ζ)⁻¹` away from its pole `1 - a * z = 0`. -/
theorem iteratedDeriv_inv_one_sub_mul (m : ℕ) (a z : ℂ) (h : 1 - a * z ≠ 0) :
    iteratedDeriv m (fun ζ : ℂ ↦ (1 - a * ζ)⁻¹) z =
      (m.factorial : ℂ) * a ^ m / (1 - a * z) ^ (m + 1) := by
  induction m generalizing z with
  | zero => simp [div_eq_mul_inv]
  | succ m ih =>
    have hmem : {ζ : ℂ | 1 - a * ζ ≠ 0} ∈ 𝓝 z :=
      (isOpen_ne.preimage (continuous_const.sub (continuous_const.mul continuous_id))).mem_nhds h
    have hev : iteratedDeriv m (fun ζ : ℂ ↦ (1 - a * ζ)⁻¹) =ᶠ[𝓝 z]
        fun ζ : ℂ ↦ (m.factorial : ℂ) * a ^ m * ((1 - a * ζ) ^ (m + 1))⁻¹ := by
      filter_upwards [hmem] with ζ hζ; rw [ih ζ hζ, div_eq_mul_inv]
    rw [iteratedDeriv_succ, hev.deriv_eq]
    have hlin : HasDerivAt (fun ζ : ℂ ↦ 1 - a * ζ) (-a) z := by
      simpa using ((hasDerivAt_id z).const_mul a).const_sub 1
    have hpow : HasDerivAt (fun ζ : ℂ ↦ (1 - a * ζ) ^ (m + 1))
        (((m + 1 : ℕ) : ℂ) * (1 - a * z) ^ m * (-a)) z := by
      convert hlin.pow (m + 1) using 1; simp
    have hinv : HasDerivAt (fun ζ : ℂ ↦ ((1 - a * ζ) ^ (m + 1))⁻¹)
        (-(((m + 1 : ℕ) : ℂ) * (1 - a * z) ^ m * (-a)) / ((1 - a * z) ^ (m + 1)) ^ 2) z :=
      hpow.inv (pow_ne_zero (m + 1) h)
    rw [(hinv.const_mul ((m.factorial : ℂ) * a ^ m)).deriv, Nat.factorial_succ]
    push_cast; field_simp [h]; ring

/-- Closed-form mixed partial derivative of the multivariate Cauchy--Szegő rational product
`w ↦ ∏ i, (1 - a i * w i)⁻¹` at any point `z` with `∀ i, 1 - a i * z i ≠ 0`. -/
theorem mixedPartialDeriv_prod_inv_one_sub_mul {n : ℕ} (k : Fin n → ℕ)
    (a z : Fin n → ℂ) (h : ∀ i, 1 - a i * z i ≠ 0) :
    mixedPartialDeriv k (fun w ↦ ∏ i : Fin n, (1 - a i * w i)⁻¹) z =
      ∏ i : Fin n, ((k i).factorial : ℂ) * a i ^ k i / (1 - a i * z i) ^ (k i + 1) := by
  rw [mixedPartialDeriv_prod_coord k (fun i ζ ↦ (1 - a i * ζ)⁻¹) z]
  exact Finset.prod_congr rfl fun i _ ↦ iteratedDeriv_inv_one_sub_mul (k i) (a i) (z i) (h i)

/-- The `m`-th derivative at `0` of `ζ ↦ ζ ^ m / (1 - c * ζ) ^ (m + 1)` equals `m!`,
independently of the parameter `c : ℂ`. -/
theorem iteratedDeriv_pow_div_one_sub_pow_zero (m : ℕ) (c : ℂ) :
    iteratedDeriv m (fun ζ : ℂ ↦ ζ ^ m / (1 - c * ζ) ^ (m + 1)) 0 = (m.factorial : ℂ) := by
  let g : ℂ → ℂ := fun ζ ↦ ((1 - c * ζ) ^ (m + 1))⁻¹
  have hg_an : AnalyticAt ℂ g 0 :=
    ((analyticAt_const.sub (analyticAt_const.mul analyticAt_id)).pow (m + 1)).inv (by simp)
  have hpow_cont : ContDiffAt ℂ m (fun ζ : ℂ ↦ ζ ^ m) 0 :=
    (analyticAt_id.pow m).contDiffAt.of_le le_top
  have hfun : (fun ζ : ℂ ↦ ζ ^ m / (1 - c * ζ) ^ (m + 1)) = (fun ζ ↦ ζ ^ m) * g := by
    ext ζ; simp [g, div_eq_mul_inv]
  rw [hfun, iteratedDeriv_mul hpow_cont (hg_an.contDiffAt.of_le le_top), Finset.sum_eq_single m]
  · simp [iteratedDeriv_pow, Nat.descFactorial_self, g]
  · intro j hj hjm
    have hj_lt : j < m := lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hjm
    simp [iteratedDeriv_pow, zero_pow (Nat.sub_ne_zero_of_lt hj_lt)]
  · exact fun hm_not ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_self m)) hm_not

/-- Polydisc origin evaluation: the `k`-th mixed partial derivative at `0` of
`z ↦ a * ∏ i, z i ^ k i / (1 - c i * z i) ^ (k i + 1)` equals `a * ∏ i, (k i)!`. -/
theorem mixedPartialDeriv_prod_pow_div_one_sub_pow_zero {n : ℕ} (k : Fin n → ℕ)
    (a : ℂ) (c : Fin n → ℂ) :
    mixedPartialDeriv k
      (fun z ↦ a * ∏ i : Fin n, z i ^ k i / (1 - c i * z i) ^ (k i + 1)) 0 =
      a * ∏ i : Fin n, ((k i).factorial : ℂ) := by
  rw [mixedPartialDeriv_const_mul,
    mixedPartialDeriv_prod_coord k (fun i ζ ↦ ζ ^ k i / (1 - c i * ζ) ^ (k i + 1)) 0]
  exact congrArg (a * ·)
    (Finset.prod_congr rfl fun i _ ↦ iteratedDeriv_pow_div_one_sub_pow_zero (k i) (c i))

/-! ### Power Series Expansion, Origin Taylor Coefficient and Vanishing on `unitPolydisc` -/

private lemma unitPolydisc_eq_pi_ball (n : ℕ) :
    unitPolydisc n = univ.pi fun _ : Fin n ↦ ball (0 : ℂ) 1 := by
  ext z; simp [mem_unitPolydisc_iff]

private lemma isCompleteReinhardt_unitPolydisc (n : ℕ) :
    IsCompleteReinhardt (unitPolydisc n) :=
  isCompleteReinhardt_iff.mpr fun _ _ hz hzw ↦
    mem_unitPolydisc_iff.mpr fun j ↦ (hzw j).trans_lt (mem_unitPolydisc_iff.mp hz j)

private lemma tendstoLocallyUniformlyOn_coordIteratedDeriv {ι : Type*} {φ : Filter ι}
    {n : ℕ} {U : Set (Fin n → ℂ)} (hU : IsOpen U) {F : ι → (Fin n → ℂ) → ℂ}
    {f : (Fin n → ℂ) → ℂ} (hF : ∀ᶠ a in φ, DifferentiableOn ℂ (F a) U)
    (hf : DifferentiableOn ℂ f U) (hloc : TendstoLocallyUniformlyOn F f φ U)
    (i : Fin n) (m : ℕ) :
    TendstoLocallyUniformlyOn (fun a ↦ coordIteratedDeriv i m (F a))
      (coordIteratedDeriv i m f) φ U := by
  rw [Metric.tendstoLocallyUniformlyOn_iff]
  intro δ hδ x hx
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU x hx
  have h2 : (0 : ℝ) < ε / 2 := half_pos hε
  have h3 : (0 : ℝ) < ε / 3 := by positivity
  have h6 : (0 : ℝ) < ε / 6 := by positivity
  let K : Set (Fin n → ℂ) := closedBall x (ε / 2)
  have hK_sub : K ⊆ U := (closedBall_subset_ball (half_lt_self hε)).trans hball
  have hK_unif : TendstoUniformlyOn F f φ K :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).mp hloc K hK_sub
      (isCompact_closedBall x (ε / 2))
  refine ⟨ball x (ε / 3), mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x h3), ?_⟩
  rw [Metric.tendstoUniformlyOn_iff] at hK_unif
  let C : ℝ := δ * (ε / 6) ^ m / ((m.factorial : ℝ) + 1)
  have hC : 0 < C := by positivity
  filter_upwards [hF, hK_unif C hC] with a ha hCa y hy
  let G : ℂ → ℂ := fun ζ ↦ f (Function.update y i ζ) - F a (Function.update y i ζ)
  have hsub_K : closedBall (y i) (ε / 6) ⊆ (fun ζ : ℂ ↦ Function.update y i ζ) ⁻¹' K := by
    intro ζ hζ
    rw [mem_preimage, mem_closedBall, dist_pi_le_iff h2.le]
    intro j
    have hyx : dist (y j) (x j) < ε / 3 := (dist_le_pi_dist y x j).trans_lt (mem_ball.mp hy)
    by_cases hji : j = i
    · subst hji; rw [Function.update_self]
      linarith [mem_closedBall.mp hζ, dist_triangle ζ (y j) (x j)]
    · rw [Function.update_of_ne hji]; linarith
  have hG_diff : DifferentiableOn ℂ G (closedBall (y i) (ε / 6)) := by
    intro ζ hζ
    have hmem : Function.update y i ζ ∈ U := hK_sub (hsub_K hζ)
    have hdf :=
      (hf.differentiableAt (hU.mem_nhds hmem)).comp ζ (differentiableAt_update_coord y i ζ)
    have hda :=
      (ha.differentiableAt (hU.mem_nhds hmem)).comp ζ (differentiableAt_update_coord y i ζ)
    exact (hdf.sub hda).differentiableWithinAt
  have hG_dc : DiffContOnCl ℂ G (ball (y i) (ε / 6)) :=
    ⟨hG_diff.mono ball_subset_closedBall,
      hG_diff.continuousOn.mono closure_ball_subset_closedBall⟩
  have hG_sph : ∀ ζ ∈ sphere (y i) (ε / 6), ‖G ζ‖ ≤ C := fun ζ hζ ↦ by
    have hdist := (hCa (Function.update y i ζ) (hsub_K (sphere_subset_closedBall hζ))).le
    rwa [dist_eq_norm] at hdist
  have hcauchy := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le m h6 hG_dc hG_sph
  have hyU : y ∈ U := hball (ball_subset_ball (by linarith) hy)
  have hG_iter : iteratedDeriv m G (y i) =
      coordIteratedDeriv i m f y - coordIteratedDeriv i m (F a) y := by
    change iteratedDeriv m
      ((fun ζ : ℂ ↦ f (Function.update y i ζ)) -
        fun ζ : ℂ ↦ F a (Function.update y i ζ)) (y i) = _
    rw [iteratedDeriv_sub
      (contDiffAt_update_of_differentiableOn hU hf hyU i m)
      (contDiffAt_update_of_differentiableOn hU ha hyU i m)]
    rfl
  rw [dist_eq_norm, ← hG_iter]
  calc
    ‖iteratedDeriv m G (y i)‖ ≤ (m.factorial : ℝ) * C / (ε / 6) ^ m := hcauchy
    _ = δ * ((m.factorial : ℝ) / ((m.factorial : ℝ) + 1)) := by dsimp [C]; field_simp [h6.ne']
    _ < δ * 1 := by gcongr; exact (div_lt_one (by positivity)).mpr (lt_add_one _)
    _ = δ := mul_one δ

private lemma tendstoLocallyUniformlyOn_foldr_coordIteratedDeriv {ι : Type*} {φ : Filter ι} :
    ∀ {m n : ℕ} (idx : Fin m → Fin n) (ord : Fin m → ℕ) {U : Set (Fin n → ℂ)}
      (_hU : IsOpen U) {F : ι → (Fin n → ℂ) → ℂ} {f : (Fin n → ℂ) → ℂ}
      (_hF : ∀ᶠ a in φ, DifferentiableOn ℂ (F a) U) (_hf : DifferentiableOn ℂ f U)
      (_hloc : TendstoLocallyUniformlyOn F f φ U),
      TendstoLocallyUniformlyOn
        (fun a ↦ Fin.foldr m (fun j g ↦ coordIteratedDeriv (idx j) (ord j) g) (F a))
        (Fin.foldr m (fun j g ↦ coordIteratedDeriv (idx j) (ord j) g) f) φ U
  | 0, _, _, _, _, _, _, _, _, _, hloc => hloc
  | m + 1, _, idx, ord, _, hU, _, _, hF, hf, hloc => by
    simp only [Fin.foldr_succ]
    exact tendstoLocallyUniformlyOn_coordIteratedDeriv hU
      (hF.mono fun _ ha ↦
        differentiableOn_foldr_coordIteratedDeriv
          (fun j ↦ idx j.succ) (fun j ↦ ord j.succ) hU ha)
      (differentiableOn_foldr_coordIteratedDeriv
        (fun j ↦ idx j.succ) (fun j ↦ ord j.succ) hU hf)
      (tendstoLocallyUniformlyOn_foldr_coordIteratedDeriv
        (fun j ↦ idx j.succ) (fun j ↦ ord j.succ) hU hF hf hloc)
      (idx 0) (ord 0)

private lemma tendstoLocallyUniformlyOn_mixedPartialDeriv {ι : Type*} {φ : Filter ι}
    {n : ℕ} {U : Set (Fin n → ℂ)} (hU : IsOpen U) {F : ι → (Fin n → ℂ) → ℂ}
    {f : (Fin n → ℂ) → ℂ} (hF : ∀ᶠ a in φ, DifferentiableOn ℂ (F a) U)
    (hf : DifferentiableOn ℂ f U) (hloc : TendstoLocallyUniformlyOn F f φ U)
    (k : Fin n → ℕ) :
    TendstoLocallyUniformlyOn (fun a ↦ mixedPartialDeriv k (F a))
      (mixedPartialDeriv k f) φ U := by
  simp only [mixedPartialDeriv_def]
  exact tendstoLocallyUniformlyOn_foldr_coordIteratedDeriv id k hU hF hf hloc

private lemma differentiableOn_coord_pow {n : ℕ} (U : Set (Fin n → ℂ)) (i : Fin n) (d : ℕ) :
    DifferentiableOn ℂ (fun y : Fin n → ℂ ↦ y i ^ d) U :=
  (Differentiable.differentiableOn (differentiable_apply i)).pow d

private lemma differentiableOn_monomial_fun {n : ℕ} (U : Set (Fin n → ℂ)) (α : Fin n → ℕ) :
    DifferentiableOn ℂ (fun y : Fin n → ℂ ↦ ∏ i : Fin n, y i ^ α i) U := by
  have hdiff : ∀ s : Finset (Fin n),
      DifferentiableOn ℂ (fun y : Fin n → ℂ ↦ ∏ i ∈ s, y i ^ α i) U := fun s ↦ by
    induction s using Finset.induction with
    | empty => simpa only [Finset.prod_empty] using differentiableOn_const (1 : ℂ)
    | insert a s ha ih =>
      simp_rw [Finset.prod_insert ha]
      exact (differentiableOn_coord_pow U a (α a)).mul ih
  exact hdiff Finset.univ

/-- **Termwise power-series expansion of mixed partial derivatives on the unit polydisc.** If `f`
is holomorphic on `unitPolydisc n`, then at every `z ∈ unitPolydisc n` its `k`-th mixed partial
derivative is the unconditional sum of the differentiated origin Taylor series. -/
theorem hasSum_mixedPartialDeriv_unitPolydisc {n : ℕ} {f : (Fin n → ℂ) → ℂ}
    (hf : DifferentiableOn ℂ f (unitPolydisc n)) (k : Fin n → ℕ)
    {z : Fin n → ℂ} (hz : z ∈ unitPolydisc n) :
    HasSum
      (fun α : Fin n → ℕ ↦
        Complex.holomorphicTaylorCoeff f 0 α *
          ∏ i : Fin n, ((α i).descFactorial (k i) : ℂ) * z i ^ (α i - k i))
      (mixedPartialDeriv k f z) := by
  have hU_open : IsOpen (unitPolydisc n) := isOpen_unitPolydisc n
  have hU_comp : IsCompleteReinhardt (unitPolydisc n) := isCompleteReinhardt_unitPolydisc n
  let r : Fin n → ℝ := fun i ↦ (‖z i‖ + 1) / 2
  let R : Fin n → ℝ := fun i ↦ (‖z i‖ + 3) / 4
  have hz1 (i : Fin n) : ‖z i‖ < 1 := mem_unitPolydisc_iff.mp hz i
  have hr₀ (i : Fin n) : 0 ≤ r i := by dsimp [r]; positivity
  have hzr (i : Fin n) : ‖z i‖ < r i := by dsimp [r]; linarith [hz1 i]
  have hrR (i : Fin n) : r i < R i := by dsimp [r, R]; linarith [hz1 i]
  have hR1 (i : Fin n) : R i < 1 := by dsimp [R]; linarith [hz1 i]
  let w : Fin n → ℂ := fun i ↦ (R i : ℂ)
  have hw_norm (i : Fin n) : ‖w i‖ = R i := by
    dsimp [w]; rw [norm_real, Real.norm_of_nonneg ((hr₀ i).trans_lt (hrR i)).le]
  have hw_mem : w ∈ unitPolydisc n :=
    mem_unitPolydisc_iff.mpr fun i ↦ (hw_norm i).trans_lt (hR1 i)
  have hw_sum :=
    hasSum_holomorphicTaylorCoeff_zero_of_isCompleteReinhardt hU_open hU_comp hf hw_mem
  obtain ⟨M, hM⟩ :=
    (tendsto_zero_iff_norm_tendsto_zero.mp
      hw_sum.summable.tendsto_cofinite_zero).bddAbove_range_of_cofinite
  have hc_bound (α : Fin n → ℕ) :
      ‖(∏ i, w i ^ α i) • Complex.holomorphicTaylorCoeff f 0 α‖ ≤ M := hM ⟨α, rfl⟩
  let P : Finset (Fin n → ℕ) → (Fin n → ℂ) → ℂ :=
    fun A y ↦ ∑ α ∈ A, (∏ i, y i ^ α i) • Complex.holomorphicTaylorCoeff f 0 α
  let S : (Fin n → ℂ) → ℂ :=
    fun y ↦ ∑' α : Fin n → ℕ, (∏ i, y i ^ α i) • Complex.holomorphicTaylorCoeff f 0 α
  let V : Set (Fin n → ℂ) := univ.pi fun i ↦ ball (0 : ℂ) (r i)
  have hV_open : IsOpen V := isOpen_set_pi finite_univ fun _ _ ↦ isOpen_ball
  have hzV : z ∈ V := fun i _ ↦ mem_ball_zero_iff.mpr (hzr i)
  have hV_sub_U : V ⊆ unitPolydisc n := fun y hy ↦
    mem_unitPolydisc_iff.mpr fun i ↦
      (mem_ball_zero_iff.mp (hy i trivial)).trans ((hrR i).trans (hR1 i))
  have hS_eq : EqOn f S V := fun y hy ↦
    (hasSum_holomorphicTaylorCoeff_zero_of_isCompleteReinhardt
      hU_open hU_comp hf (hV_sub_U hy)).tsum_eq.symm
  have hunif_f : TendstoUniformlyOn P f atTop V :=
    ((tendstoUniformlyOn_monomial_of_norm_smul_le hc_bound hr₀
      (fun i ↦ (hw_norm i).symm ▸ hrR i)).mono
        (pi_mono fun _ _ ↦ ball_subset_closedBall)).congr_right hS_eq.symm
  have hmon_diff (α : Fin n → ℕ) : DifferentiableOn ℂ
      (fun y : Fin n → ℂ ↦ (∏ i, y i ^ α i) • Complex.holomorphicTaylorCoeff f 0 α) V :=
    (differentiableOn_monomial_fun V α).smul_const (Complex.holomorphicTaylorCoeff f 0 α)
  have htend_at :=
    (tendstoLocallyUniformlyOn_mixedPartialDeriv hV_open
      (Filter.Eventually.of_forall fun A ↦ DifferentiableOn.fun_sum fun α _ ↦ hmon_diff α)
      (hf.mono hV_sub_U) hunif_f.tendstoLocallyUniformlyOn k).tendsto_at hzV
  rw [HasSum]
  refine htend_at.congr fun A ↦ ?_
  refine (mixedPartialDeriv_finset_sum_of_differentiableOn A hV_open
    (fun α _ ↦ hmon_diff α) k hzV).trans (Finset.sum_congr rfl fun α _ ↦ ?_)
  have hterm : (fun w : Fin n → ℂ ↦ (∏ i, w i ^ α i) • Complex.holomorphicTaylorCoeff f 0 α) =
      fun w ↦ Complex.holomorphicTaylorCoeff f 0 α * ∏ i, w i ^ α i := by
    ext w; simp [smul_eq_mul, mul_comm]
  rw [hterm, mixedPartialDeriv_const_mul, mixedPartialDeriv_monomial]

/-- At the origin `0 ∈ unitPolydisc n`, the `k`-th mixed partial derivative of a holomorphic
function `f` equals `(∏ i, (k i)!) * Complex.holomorphicTaylorCoeff f 0 k`. -/
theorem mixedPartialDeriv_zero_eq_factorial_mul_holomorphicTaylorCoeff {n : ℕ}
    {f : (Fin n → ℂ) → ℂ} (hf : DifferentiableOn ℂ f (unitPolydisc n))
    (k : Fin n → ℕ) :
    mixedPartialDeriv k f 0 =
      (∏ i : Fin n, ((k i).factorial : ℂ)) * Complex.holomorphicTaylorCoeff f 0 k := by
  refine (hasSum_mixedPartialDeriv_unitPolydisc hf k (zero_mem_unitPolydisc n)).unique ?_
  convert hasSum_single k ?_ using 1
  · simp [Nat.descFactorial_self, mul_comm]
  · intro α hαk
    have ⟨i, hi⟩ : ∃ i, α i ≠ k i := by
      by_contra h_all; push Not at h_all; exact hαk (funext h_all)
    rw [mul_eq_zero]; right
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    rcases lt_or_gt_of_ne hi with hlt | hgt
    · simp [Nat.descFactorial_eq_zero_iff_lt.mpr hlt]
    · simp [zero_pow (Nat.sub_ne_zero_of_lt hgt)]

/-- **Taylor-coefficient shift formula for mixed partial derivatives.** For `f` holomorphic on
`unitPolydisc n` and any multi-indices `k, β : Fin n → ℕ`, the `β`-th origin Taylor coefficient of
`mixedPartialDeriv k f` is
`(∏ i, (β i + k i).descFactorial (k i)) * Complex.holomorphicTaylorCoeff f 0 (β + k)`. -/
theorem holomorphicTaylorCoeff_mixedPartialDeriv_unitPolydisc {n : ℕ}
    {f : (Fin n → ℂ) → ℂ} (hf : DifferentiableOn ℂ f (unitPolydisc n))
    (k β : Fin n → ℕ) :
    Complex.holomorphicTaylorCoeff (mixedPartialDeriv k f) 0 β =
      (∏ i : Fin n, (((β i + k i).descFactorial (k i)) : ℂ)) *
        Complex.holomorphicTaylorCoeff f 0 (β + k) := by
  have hU_open : IsOpen (unitPolydisc n) := isOpen_unitPolydisc n
  have hU_comp : IsCompleteReinhardt (unitPolydisc n) := isCompleteReinhardt_unitPolydisc n
  have hmpd_diff : DifferentiableOn ℂ (mixedPartialDeriv k f) (unitPolydisc n) :=
    differentiableOn_mixedPartialDeriv hU_open hf k
  let c' : (Fin n → ℕ) → ℂ := fun γ ↦
    (∏ i : Fin n, (((γ i + k i).descFactorial (k i)) : ℂ)) *
      Complex.holomorphicTaylorCoeff f 0 (γ + k)
  have hc'_sum : ∀ z ∈ unitPolydisc n,
      HasSum (fun γ : Fin n → ℕ ↦ (∏ i, z i ^ γ i) • c' γ) (mixedPartialDeriv k f z) := by
    intro z hz
    let F : (Fin n → ℕ) → ℂ := fun α ↦
      Complex.holomorphicTaylorCoeff f 0 α *
        ∏ i : Fin n, ((α i).descFactorial (k i) : ℂ) * z i ^ (α i - k i)
    let φ : (Fin n → ℕ) → (Fin n → ℕ) := fun γ ↦ γ + k
    have hφ_inj : Function.Injective φ := fun _ _ h ↦
      funext fun i ↦ Nat.add_right_cancel (congr_fun h i)
    have hvan : ∀ α ∉ Set.range φ, F α = 0 := fun α hα ↦ by
      have ⟨i, hi⟩ : ∃ i, α i < k i := by
        by_contra h_ge; push Not at h_ge
        exact hα ⟨fun i ↦ α i - k i, funext fun i ↦ Nat.sub_add_cancel (h_ge i)⟩
      dsimp [F]; rw [mul_eq_zero]; right
      exact Finset.prod_eq_zero (Finset.mem_univ i)
        (by simp [Nat.descFactorial_eq_zero_iff_lt.mpr hi])
    refine ((hφ_inj.hasSum_iff hvan).mpr
      (hasSum_mixedPartialDeriv_unitPolydisc hf k hz)).congr_fun fun γ ↦ ?_
    simp only [Function.comp_apply, F, φ, Pi.add_apply, Nat.add_sub_cancel,
      Finset.prod_mul_distrib, c', smul_eq_mul]
    ring
  obtain ⟨c₀, _, hc₀_uniq⟩ := existsUnique_hasSum_monomial_of_isCompleteReinhardt
    ⟨0, zero_mem_unitPolydisc n⟩ hU_open hU_comp hmpd_diff
  have hc'_eq : c' = Complex.holomorphicTaylorCoeff (mixedPartialDeriv k f) 0 :=
    (hc₀_uniq c' hc'_sum).trans
      (hc₀_uniq (Complex.holomorphicTaylorCoeff (mixedPartialDeriv k f) 0)
        fun _ hz ↦ hasSum_holomorphicTaylorCoeff_zero_of_isCompleteReinhardt
          hU_open hU_comp hmpd_diff hz).symm
  exact (congr_fun hc'_eq β).symm

/-- **Identity theorem on the open unit polydisc.** A holomorphic function on `unitPolydisc n`
that vanishes on any nonempty open subset `V ⊆ unitPolydisc n` vanishes identically throughout
`unitPolydisc n`. -/
theorem eqOn_zero_unitPolydisc_of_eqOn_zero_open {n : ℕ} {f : (Fin n → ℂ) → ℂ}
    (hf : DifferentiableOn ℂ f (unitPolydisc n))
    {V : Set (Fin n → ℂ)} (hVU : V ⊆ unitPolydisc n) (hV : IsOpen V)
    (hne : V.Nonempty) (hzero : ∀ z ∈ V, f z = 0) :
    ∀ z ∈ unitPolydisc n, f z = 0 := by
  obtain ⟨z₀, hz₀⟩ := hne
  have hconv : Convex ℝ (unitPolydisc n) := by
    rw [unitPolydisc_eq_pi_ball]; exact convex_pi fun _ _ ↦ convex_ball (0 : ℂ) 1
  exact (hf.analyticOnNhd_of_finiteDimensional (isOpen_unitPolydisc n))
    |>.eqOn_zero_of_preconnected_of_eventuallyEq_zero hconv.isPreconnected (hVU hz₀)
      (Filter.eventually_of_mem (hV.mem_nhds hz₀) fun w hw ↦ hzero w hw)

/-- **Exact Taylor characterization of mixed-derivative vanishing on the unit polydisc.** For `f`
holomorphic on `unitPolydisc n`, `mixedPartialDeriv k f` vanishes throughout `unitPolydisc n` if
and only if every origin Taylor coefficient `Complex.holomorphicTaylorCoeff f 0 α` with
`∀ i, k i ≤ α i` vanishes. -/
theorem forall_mem_unitPolydisc_mixedPartialDeriv_eq_zero_iff {n : ℕ}
    {f : (Fin n → ℂ) → ℂ}
    (hf : DifferentiableOn ℂ f (unitPolydisc n)) (k : Fin n → ℕ) :
    (∀ z ∈ unitPolydisc n, mixedPartialDeriv k f z = 0) ↔
      ∀ α : Fin n → ℕ, (∀ i, k i ≤ α i) → Complex.holomorphicTaylorCoeff f 0 α = 0 := by
  constructor
  · intro hvan α hle
    let β : Fin n → ℕ := fun i ↦ α i - k i
    have hβk : β + k = α := funext fun i ↦ Nat.sub_add_cancel (hle i)
    have hU_open : IsOpen (unitPolydisc n) := isOpen_unitPolydisc n
    have hcoeff_zero : Complex.holomorphicTaylorCoeff (mixedPartialDeriv k f) 0 β = 0 := by
      let R : Fin n → ℝ := fun _ ↦ 1 / 2
      have hR : ∀ i : Fin n, 0 < R i := fun _ ↦ by dsimp [R]; norm_num
      have hsub : (univ.pi fun i ↦ closedBall ((0 : Fin n → ℂ) i) (R i)) ⊆ unitPolydisc n := by
        intro z hz; refine mem_unitPolydisc_iff.mpr fun i ↦ ?_
        have hi : ‖z i‖ ≤ 1 / 2 := by
          simpa only [Pi.zero_apply, mem_closedBall, dist_zero_right, R] using hz i trivial
        linarith
      rw [holomorphicTaylorCoeff_eq_cauchyPowerCoeff (c := 0) hU_open
        (differentiableOn_mixedPartialDeriv hU_open hf k) hR hsub β]
      have hsph : ∀ ζ ∈ univ.pi (fun i ↦ sphere ((0 : Fin n → ℂ) i) (R i)),
          ‖mixedPartialDeriv k f ζ‖ ≤ 0 := fun ζ hζ ↦ by
        simp [hvan ζ (hsub ((pi_mono fun _ _ ↦ sphere_subset_closedBall) hζ))]
      have hle0 := norm_cauchyPowerCoeff_le hR hsph β
      rw [zero_mul] at hle0
      exact norm_le_zero_iff.mp hle0
    have hshift := holomorphicTaylorCoeff_mixedPartialDeriv_unitPolydisc hf k β
    rw [hcoeff_zero, hβk] at hshift
    have hprod_ne : (∏ i : Fin n, (((β i + k i).descFactorial (k i)) : ℂ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦
        Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr (Nat.le_add_left (k i) (β i))).ne'
    exact (mul_eq_zero.mp hshift.symm).resolve_left hprod_ne
  · intro hcoeff z hz
    have hsum := hasSum_mixedPartialDeriv_unitPolydisc hf k hz
    have hterms : (fun α : Fin n → ℕ ↦
        Complex.holomorphicTaylorCoeff f 0 α *
          ∏ i : Fin n, ((α i).descFactorial (k i) : ℂ) * z i ^ (α i - k i)) = 0 := by
      ext α
      by_cases hle : ∀ i, k i ≤ α i
      · simp [hcoeff α hle]
      · push Not at hle; obtain ⟨i, hi⟩ := hle
        simp only [Pi.zero_apply, mul_eq_zero]; right
        exact Finset.prod_eq_zero (Finset.mem_univ i)
          (by simp [Nat.descFactorial_eq_zero_iff_lt.mpr hi])
    rw [hterms] at hsum
    exact hsum.unique hasSum_zero

/-! ### Non-Vacuity Benchmark Checks -/

/-- Concrete bidisc (`n = 2`) evaluation of `mixedPartialDeriv ![1, 2]` on the rational-monomial
product `(z₀, z₁) ↦ (1 - (1 / 2) * z₀)⁻¹ * z₁ ^ 3` at `(0, 1)`, yielding `3`. -/
theorem mixedPartialDeriv_two_rational_monomial_eval :
    mixedPartialDeriv ![1, 2]
      (fun z : Fin 2 → ℂ ↦ (1 - (1 / 2 : ℂ) * z 0)⁻¹ * z 1 ^ 3) ![0, 1] = 3 := by
  let g : Fin 2 → ℂ → ℂ := ![fun ζ ↦ (1 - (1 / 2 : ℂ) * ζ)⁻¹, fun ζ ↦ ζ ^ 3]
  have hfun : (fun z : Fin 2 → ℂ ↦ (1 - (1 / 2 : ℂ) * z 0)⁻¹ * z 1 ^ 3) =
      fun z ↦ ∏ i : Fin 2, g i (z i) := by ext z; simp [Fin.prod_univ_two, g]
  rw [hfun, mixedPartialDeriv_prod_coord, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, g]
  rw [iteratedDeriv_inv_one_sub_mul 1 (1 / 2 : ℂ) 0 (by norm_num), iteratedDeriv_pow 3 2]
  norm_num

/-- Concrete bidisc (`n = 2`) vanishing check: `mixedPartialDeriv ![1, 2]` annihilates the
polynomial `(z₀, z₁) ↦ z₀ ^ 2 + z₁` everywhere on `Fin 2 → ℂ`. -/
theorem mixedPartialDeriv_two_poly_eq_zero (z : Fin 2 → ℂ) :
    mixedPartialDeriv ![1, 2] (fun w : Fin 2 → ℂ ↦ w 0 ^ 2 + w 1) z = 0 := by
  have hf : DifferentiableOn ℂ (fun w : Fin 2 → ℂ ↦ w 0 ^ 2) univ :=
    differentiableOn_coord_pow univ 0 2
  have hg : DifferentiableOn ℂ (fun w : Fin 2 → ℂ ↦ w 1) univ := by
    simpa using differentiableOn_coord_pow univ 1 1
  have hsum : (fun w : Fin 2 → ℂ ↦ w 0 ^ 2 + w 1) =
      (fun w : Fin 2 → ℂ ↦ w 0 ^ 2) + fun w : Fin 2 → ℂ ↦ w 1 := rfl
  rw [hsum, mixedPartialDeriv_add_of_differentiableOn isOpen_univ hf hg ![1, 2] (mem_univ z)]
  have h1 : (fun w : Fin 2 → ℂ ↦ w 0 ^ 2) = fun w ↦ ∏ i : Fin 2, w i ^ (![2, 0] i) := by
    ext w; simp [Fin.prod_univ_two]
  have h2 : (fun w : Fin 2 → ℂ ↦ w 1) = fun w ↦ ∏ i : Fin 2, w i ^ (![0, 1] i) := by
    ext w; simp [Fin.prod_univ_two]
  rw [h1, h2,
    mixedPartialDeriv_monomial_eq_zero_of_lt ⟨1, by decide⟩ z,
    mixedPartialDeriv_monomial_eq_zero_of_lt ⟨0, by decide⟩ z, add_zero]

end Complex
