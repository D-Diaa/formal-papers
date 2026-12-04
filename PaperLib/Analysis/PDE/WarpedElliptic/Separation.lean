/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.ODE.SecondOrder

/-!
# Separation of Variables, Euler–Cauchy ODEs, and Periodic Semilinear Extremum Criteria

Reusable analysis infrastructure for separable (pseudo-radial) solutions of semilinear elliptic
equations on warped-product domains `I × S`:

1. **Functional separation of variables and sign constancy**: `PaperLib.PDE.AreProportionalToOn`,
   `PaperLib.PDE.AreMutuallyProportionalOn`, `PaperLib.PDE.functional_separation_lemma` (purely
   algebraic on arbitrary `I ⊆ ℝ`), `PaperLib.PDE.functional_separation_unique`,
   non-proportionality of `w * |w| ^ (q - 1)` to `w` for nonconstant continuous `w` on a
   preconnected space when `q ≠ 1` (`PaperLib.PDE.not_signedPow_eq_const_mul_of_nonconstant`), sharp
   counterexamples, and global sign constancy
   (`PaperLib.PDE.eq_zero_or_nonvanishing_rpow_on_preconnected`).
2. **Constant-coefficient 2nd-order ODE `f'' = μ f`** on open convex `I ⊆ ℝ`:
   `PaperLib.PDE.IsConstCoeffSecondOrderSolOn`, canonical mode basis
   `PaperLib.PDE.constCoeffMode` across all signs of `μ`, Cauchy uniqueness via
   `TauCeti.max_norm_le_exp_of_second_order`, and classification.
3. **Euler–Cauchy ODE `(r h')' = μ h / r`** on open convex `I ⊆ (0, ∞)`:
   `PaperLib.PDE.IsEulerCauchySolOn`, equivalence with divergence form,
   `PaperLib.PDE.eulerCauchyMode`, logarithmic chart bridge `v(s) = h(exp s)`, Cauchy uniqueness,
   and complete classification.
4. **Periodic circle Laplacian energy and extremum lemmas** for `w'' + μ w = ε w |w|^{q-1}`:
   periodic IBP energy identity, vanishing when `ε > 0, μ ≤ 0` or `ε ≥ 0, μ < 0`, global extrema
   and second-derivative tests, zero existence for `ε < 0, μ ≥ 0`, and constancy of positive
   periodic solutions for `ε > 0, q > 1`.

## Main definitions

* `PaperLib.PDE.AreProportionalToOn`, `PaperLib.PDE.AreMutuallyProportionalOn`,
  `PaperLib.PDE.IsConstCoeffSecondOrderSolOn`, `PaperLib.PDE.constCoeffMode`,
  `PaperLib.PDE.IsEulerCauchySolOn`, `PaperLib.PDE.eulerCauchyMode`.

## Main results

* `PaperLib.PDE.functional_separation_lemma`, `PaperLib.PDE.functional_separation_unique`,
  `PaperLib.PDE.functional_separation_lemma_of_differentiableOn`,
  `PaperLib.PDE.eq_zero_or_eq_rpow_of_signedPow_eq_mul`,
  `PaperLib.PDE.not_signedPow_eq_const_mul_of_nonconstant`,
  `PaperLib.PDE.eq_zero_or_eq_pos_or_eq_neg_of_abs_eq_on_preconnected`,
  `PaperLib.PDE.eq_zero_or_nonvanishing_rpow_on_preconnected`,
  `PaperLib.PDE.eq_zero_or_nonvanishing_of_sq_eq_rpow_on_preconnected`,
  `PaperLib.PDE.exists_signedPow_eq_const_mul_of_eq_one`,
  `PaperLib.PDE.exists_signedPow_eq_const_mul_on_bool`.
* `PaperLib.PDE.hasDerivAt_constCoeffMode`,
  `PaperLib.PDE.isConstCoeffSecondOrderSolOn_constCoeffMode`,
  `PaperLib.PDE.eqOn_of_isConstCoeffSecondOrderSolOn`,
  `PaperLib.PDE.constCoeffMode_eq_of_eqOn`,
  `PaperLib.PDE.isConstCoeffSecondOrderSolOn_iff_exists_mode`,
  `PaperLib.PDE.isConstCoeffSecondOrderSolOn_iff_existsUnique_mode`.
* `PaperLib.PDE.isEulerCauchySolOn_iff_hasDerivAt_mul`,
  `PaperLib.PDE.eulerCauchyMode_exp`, `PaperLib.PDE.constCoeffMode_log`,
  `PaperLib.PDE.exp_preimage_eq_log_image`,
  `PaperLib.PDE.isEulerCauchySolOn_iff_isConstCoeffSecondOrderSolOn_log`,
  `PaperLib.PDE.isEulerCauchySolOn_eulerCauchyMode`,
  `PaperLib.PDE.eqOn_of_isEulerCauchySolOn`,
  `PaperLib.PDE.isEulerCauchySolOn_iff_exists_eulerCauchyMode`,
  `PaperLib.PDE.isEulerCauchySolOn_iff_existsUnique_eulerCauchyMode`.
* `PaperLib.PDE.periodic_ibp_energy_eq`, `PaperLib.PDE.periodic_semilinear_energy_eq`,
  `PaperLib.PDE.eq_zero_of_periodic_semilinear_of_nonpos`,
  `PaperLib.PDE.eq_zero_of_periodic_semilinear_of_neg`,
  `PaperLib.PDE.exists_global_max_min_of_periodic`,
  `PaperLib.PDE.deriv_second_nonpos_of_isLocalMax`,
  `PaperLib.PDE.deriv_second_nonneg_of_isLocalMin`,
  `PaperLib.PDE.periodic_semilinear_max_bound`,
  `PaperLib.PDE.periodic_semilinear_min_bound`,
  `PaperLib.PDE.exists_zero_of_periodic_semilinear_neg`,
  `PaperLib.PDE.eq_const_of_periodic_semilinear_pos_superlinear`.

## References

* A. L. Besse, *Einstein Manifolds*, Springer, 1987. DOI: `10.1007/978-3-540-74311-8`.
* E. Hebey, *Nonlinear Analysis on Manifolds: Sobolev Spaces and Inequalities*, AMS, 2000.
  DOI: `10.1090/cln/005`.
* T. Aubin, *Nonlinear Analysis on Manifolds. Monge-Ampère Equations*, Springer, 1982.
  DOI: `10.1007/978-1-4612-5734-9`.
* D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Springer, 2001. DOI: `10.1007/978-3-642-61798-0`.
-/

public section

open Filter MeasureTheory Set Topology

namespace PaperLib.PDE

/-! ### Private constancy helpers -/

private lemma eq_of_deriv_eq_zero_on_convex {I : Set ℝ} (hI : Convex ℝ I) {f : ℝ → ℝ}
    (hf : ∀ x ∈ I, DifferentiableAt ℝ f x) (hf' : ∀ x ∈ I, deriv f x = 0)
    {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) : f x = f y := by
  have hlt : ∀ {a b : ℝ}, a ∈ I → b ∈ I → a < b → f a = f b := fun {a b} ha hb hab ↦ by
    have hsub : Icc a b ⊆ I := hI.ordConnected.out ha hb
    obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope f hab
      (fun t ht ↦ (hf t (hsub ht)).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hf t (hsub (Ioo_subset_Icc_self ht))).differentiableWithinAt)
    rw [hf' c (hsub (Ioo_subset_Icc_self hc))] at hslope
    linarith [(div_eq_zero_iff.mp hslope.symm).resolve_right (sub_ne_zero.mpr hab.ne')]
  rcases lt_trichotomy x y with h | rfl | h
  · exact hlt hx hy h
  · rfl
  · exact (hlt hy hx h).symm

private lemma subsingleton_of_isPreconnected_subset_finite {s t : Set ℝ}
    (hs : IsPreconnected s) (ht : t.Finite) (hst : s ⊆ t) : s.Subsingleton := by
  intro x hx y hy; by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact (Set.Icc_infinite h).not_finite (ht.subset ((hs.ordConnected.out hx hy).trans hst))
  · exact (Set.Icc_infinite h).not_finite (ht.subset ((hs.ordConnected.out hy hx).trans hst))

/-! ### 1. Functional separation of variables and sign constancy -/

section FunctionalSeparation

/-- Two real functions `α, β : ℝ → ℝ` are **proportional to `γ` on `I`** if there exist constants
`c₁, c₂ : ℝ` such that `α x = c₁ * γ x` and `β x = c₂ * γ x` for all `x ∈ I`. -/
def AreProportionalToOn (I : Set ℝ) (α β γ : ℝ → ℝ) : Prop :=
  ∃ c₁ c₂ : ℝ, (∀ x ∈ I, α x = c₁ * γ x) ∧ (∀ x ∈ I, β x = c₂ * γ x)

theorem areProportionalToOn_def (I : Set ℝ) (α β γ : ℝ → ℝ) :
    AreProportionalToOn I α β γ =
      (∃ c₁ c₂ : ℝ, (∀ x ∈ I, α x = c₁ * γ x) ∧ (∀ x ∈ I, β x = c₂ * γ x)) := by rfl

@[grind =]
theorem areProportionalToOn_iff {I : Set ℝ} {α β γ : ℝ → ℝ} :
    AreProportionalToOn I α β γ ↔
      ∃ c₁ c₂ : ℝ, (∀ x ∈ I, α x = c₁ * γ x) ∧ (∀ x ∈ I, β x = c₂ * γ x) := Iff.rfl

@[simp]
theorem areProportionalToOn_empty (α β γ : ℝ → ℝ) : AreProportionalToOn ∅ α β γ :=
  ⟨0, 0, fun _ h ↦ h.elim, fun _ h ↦ h.elim⟩

@[simp]
theorem areProportionalToOn_self (I : Set ℝ) (γ : ℝ → ℝ) : AreProportionalToOn I γ γ γ :=
  ⟨1, 1, fun _ _ ↦ by ring, fun _ _ ↦ by ring⟩

theorem areProportionalToOn_mono {I J : Set ℝ} (hJI : J ⊆ I) {α β γ : ℝ → ℝ}
    (h : AreProportionalToOn I α β γ) : AreProportionalToOn J α β γ :=
  let ⟨c₁, c₂, h₁, h₂⟩ := h; ⟨c₁, c₂, fun x hx ↦ h₁ x (hJI hx), fun x hx ↦ h₂ x (hJI hx)⟩

theorem areProportionalToOn_congr {I : Set ℝ} {α₁ α₂ β₁ β₂ γ₁ γ₂ : ℝ → ℝ}
    (hα : Set.EqOn α₁ α₂ I) (hβ : Set.EqOn β₁ β₂ I) (hγ : Set.EqOn γ₁ γ₂ I) :
    AreProportionalToOn I α₁ β₁ γ₁ ↔ AreProportionalToOn I α₂ β₂ γ₂ := by
  constructor <;> rintro ⟨c₁, c₂, h₁, h₂⟩ <;> refine ⟨c₁, c₂, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [← hα hx, ← hγ hx]; exact h₁ x hx
  · rw [← hβ hx, ← hγ hx]; exact h₂ x hx
  · rw [hα hx, hγ hx]; exact h₁ x hx
  · rw [hβ hx, hγ hx]; exact h₂ x hx

/-- Three functions `a, b, c : X → ℝ` are **mutually proportional on `X`** if `b` and `c` are
constant real multiples of `a` across all of `X`. -/
def AreMutuallyProportionalOn {X : Type*} (a b c : X → ℝ) : Prop :=
  ∃ k₁ k₂ : ℝ, (∀ y : X, b y = k₁ * a y) ∧ (∀ y : X, c y = k₂ * a y)

theorem areMutuallyProportionalOn_def {X : Type*} (a b c : X → ℝ) :
    AreMutuallyProportionalOn a b c =
      (∃ k₁ k₂ : ℝ, (∀ y : X, b y = k₁ * a y) ∧ (∀ y : X, c y = k₂ * a y)) := by rfl

@[grind =]
theorem areMutuallyProportionalOn_iff {X : Type*} {a b c : X → ℝ} :
    AreMutuallyProportionalOn a b c ↔
      ∃ k₁ k₂ : ℝ, (∀ y : X, b y = k₁ * a y) ∧ (∀ y : X, c y = k₂ * a y) := Iff.rfl

@[simp]
theorem areMutuallyProportionalOn_self {X : Type*} (a : X → ℝ) :
    AreMutuallyProportionalOn a a a :=
  ⟨1, 1, fun _ ↦ by ring, fun _ ↦ by ring⟩

theorem areMutuallyProportionalOn_congr {X : Type*} {a₁ a₂ b₁ b₂ c₁ c₂ : X → ℝ}
    (ha : ∀ y, a₁ y = a₂ y) (hb : ∀ y, b₁ y = b₂ y) (hc : ∀ y, c₁ y = c₂ y) :
    AreMutuallyProportionalOn a₁ b₁ c₁ ↔ AreMutuallyProportionalOn a₂ b₂ c₂ := by
  constructor <;> rintro ⟨k₁, k₂, h₁, h₂⟩ <;> refine ⟨k₁, k₂, fun y ↦ ?_, fun y ↦ ?_⟩
  · rw [← ha y, ← hb y]; exact h₁ y
  · rw [← ha y, ← hc y]; exact h₂ y
  · rw [ha y, hb y]; exact h₁ y
  · rw [ha y, hc y]; exact h₂ y

private lemma div_gamma_linear_comb {X : Type*} {I : Set ℝ} {a b c : X → ℝ} {α β γ : ℝ → ℝ}
    (hγ : ∀ x ∈ I, γ x ≠ 0) (heq : ∀ x ∈ I, ∀ y : X, α x * a y + β x * b y = γ x * c y)
    {x : ℝ} (hx : x ∈ I) (y : X) : (α x / γ x) * a y + (β x / γ x) * b y = c y := by
  rw [show (α x / γ x) * a y + (β x / γ x) * b y = (α x * a y + β x * b y) / γ x by ring,
    heq x hx y, mul_div_cancel_left₀ (c y) (hγ x hx)]

private lemma deriv_div_gamma_mul_eq_neg {X : Type*} {I : Set ℝ} (hI : IsOpen I)
    {a b c : X → ℝ} {α β γ : ℝ → ℝ} (hγ : ∀ x ∈ I, γ x ≠ 0)
    (heq : ∀ x ∈ I, ∀ y : X, α x * a y + β x * b y = γ x * c y) {x : ℝ} (hx : x ∈ I)
    (hα : DifferentiableAt ℝ (fun s ↦ α s / γ s) x)
    (hβ : DifferentiableAt ℝ (fun s ↦ β s / γ s) x) (y : X) :
    deriv (fun s ↦ α s / γ s) x * a y = -deriv (fun s ↦ β s / γ s) x * b y := by
  have hev : (fun s ↦ (α s / γ s) * a y + (β s / γ s) * b y) =ᶠ[𝓝 x] fun _ ↦ c y := by
    filter_upwards [hI.mem_nhds hx] with s hs; exact div_gamma_linear_comb hγ heq hs y
  have hd : HasDerivAt (fun s ↦ (α s / γ s) * a y + (β s / γ s) * b y)
      (deriv (fun s ↦ α s / γ s) x * a y + deriv (fun s ↦ β s / γ s) x * b y) x :=
    (hα.hasDerivAt.mul_const (a y)).add (hβ.hasDerivAt.mul_const (b y))
  have hsum : deriv (fun s ↦ α s / γ s) x * a y + deriv (fun s ↦ β s / γ s) x * b y = 0 := by
    rw [← hd.deriv, hev.deriv_eq, deriv_const]
  linarith

/-- **Functional separation-of-variables lemma** (purely algebraic): on an arbitrary set `I ⊆ ℝ`,
let `a, b, c : X → ℝ` with `a` nontrivial, and let `α, β, γ : ℝ → ℝ` satisfy `γ x ≠ 0` on `I`.
If `α x * a y + β x * b y = γ x * c y` for all `x ∈ I` and `y : X`, then either `α` and `β` are
proportional to `γ` on `I`, or `a, b, c` are mutually proportional on `X`. -/
theorem functional_separation_lemma {X : Type*} {I : Set ℝ} {a b c : X → ℝ} {α β γ : ℝ → ℝ}
    (ha : ∃ y : X, a y ≠ 0) (hγ_ne : ∀ x ∈ I, γ x ≠ 0)
    (heq : ∀ x ∈ I, ∀ y : X, α x * a y + β x * b y = γ x * c y) :
    AreProportionalToOn I α β γ ∨ AreMutuallyProportionalOn a b c := by
  by_cases hI_ne : I.Nonempty
  · rcases hI_ne with ⟨x₀, hx₀⟩
    have hdiv : ∀ x ∈ I, ∀ y : X, (α x / γ x) * a y + (β x / γ x) * b y = c y :=
      fun x hx y ↦ div_gamma_linear_comb hγ_ne heq hx y
    by_cases hdep : ∃ K : ℝ, ∀ y : X, b y = K * a y
    · rcases hdep with ⟨K, hK⟩
      refine Or.inr ⟨K, α x₀ / γ x₀ + K * (β x₀ / γ x₀), hK, fun y ↦ ?_⟩
      have h0 := hdiv x₀ hx₀ y
      rw [hK y] at h0; linarith
    · by_cases hβconst : ∀ x ∈ I, β x / γ x = β x₀ / γ x₀
      · rcases ha with ⟨ya, hya⟩
        refine Or.inl ⟨α x₀ / γ x₀, β x₀ / γ x₀, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
        · have hsub : (α x / γ x - α x₀ / γ x₀) * a ya = 0 := by
            have h1 := hdiv x hx ya
            have h0 := hdiv x₀ hx₀ ya
            rw [hβconst x hx] at h1; linarith
          have hαeq : α x / γ x = α x₀ / γ x₀ :=
            sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right hya)
          exact (div_eq_iff (hγ_ne x hx)).mp hαeq
        · exact (div_eq_iff (hγ_ne x hx)).mp (hβconst x hx)
      · exfalso
        push Not at hβconst
        rcases hβconst with ⟨x₁, hx₁, hne⟩
        have hdiff_ne : β x₁ / γ x₁ - β x₀ / γ x₀ ≠ 0 := sub_ne_zero.mpr hne
        refine hdep ⟨-(α x₁ / γ x₁ - α x₀ / γ x₀) / (β x₁ / γ x₁ - β x₀ / γ x₀), fun y ↦ ?_⟩
        have hsub : (α x₁ / γ x₁ - α x₀ / γ x₀) * a y +
            (β x₁ / γ x₁ - β x₀ / γ x₀) * b y = 0 := by
          linarith [hdiv x₁ hx₁ y, hdiv x₀ hx₀ y]
        field_simp [hdiff_ne]; linarith
  · rw [Set.not_nonempty_iff_eq_empty.mp hI_ne]; exact Or.inl (areProportionalToOn_empty α β γ)

/-- **Uniqueness clause of functional separation**: on a nonempty set `I ⊆ ℝ`, if `γ x ≠ 0` on `I`,
`a` and `b` are linearly independent over `ℝ` on `X`, and `α x * a y + β x * b y = γ x * c y` for
all `(x, y) ∈ I × X`, then there exists a unique pair `(λ, ν) : ℝ × ℝ` such that `α = λ γ`,
`β = ν γ` on `I`, and `λ a + ν b = c` on `X`. -/
theorem functional_separation_unique {X : Type*} {I : Set ℝ} (hI_ne : I.Nonempty)
    {a b c : X → ℝ} {α β γ : ℝ → ℝ} (hγ_ne : ∀ x ∈ I, γ x ≠ 0)
    (hli : ∀ p r : ℝ, (∀ y : X, p * a y + r * b y = 0) → p = 0 ∧ r = 0)
    (heq : ∀ x ∈ I, ∀ y : X, α x * a y + β x * b y = γ x * c y) :
    ∃! p : ℝ × ℝ, (∀ x ∈ I, α x = p.1 * γ x ∧ β x = p.2 * γ x) ∧
      (∀ y : X, p.1 * a y + p.2 * b y = c y) := by
  rcases hI_ne with ⟨x₀, hx₀⟩
  have hdiv : ∀ x ∈ I, ∀ y : X, (α x / γ x) * a y + (β x / γ x) * b y = c y :=
    fun x hx y ↦ div_gamma_linear_comb hγ_ne heq hx y
  refine ⟨(α x₀ / γ x₀, β x₀ / γ x₀), ⟨fun x hx ↦ ?_, hdiv x₀ hx₀⟩, fun ⟨l, n⟩ ⟨_, hln⟩ ↦ ?_⟩
  · have hzero := hli (α x / γ x - α x₀ / γ x₀) (β x / γ x - β x₀ / γ x₀) fun y ↦ by
      linarith [hdiv x hx y, hdiv x₀ hx₀ y]
    exact ⟨(div_eq_iff (hγ_ne x hx)).mp (sub_eq_zero.mp hzero.1),
      (div_eq_iff (hγ_ne x hx)).mp (sub_eq_zero.mp hzero.2)⟩
  · have hzero := hli (l - α x₀ / γ x₀) (n - β x₀ / γ x₀) fun y ↦ by
      linarith [hln y, hdiv x₀ hx₀ y]
    exact Prod.ext (sub_eq_zero.mp hzero.1) (sub_eq_zero.mp hzero.2)

/-- Differentiable variant of `PaperLib.PDE.functional_separation_lemma` on an open convex set
`I ⊆ ℝ`, assuming `α`, `β`, `γ` are individually differentiable on `I`. -/
theorem functional_separation_lemma_of_differentiableOn {X : Type*} {I : Set ℝ}
    (hI : IsOpen I) (hI_conv : Convex ℝ I) {a b c : X → ℝ} {α β γ : ℝ → ℝ}
    (ha : ∃ y : X, a y ≠ 0) (hb : ∃ y : X, b y ≠ 0) (hγ_ne : ∀ x ∈ I, γ x ≠ 0)
    (hα_diff : DifferentiableOn ℝ α I) (hβ_diff : DifferentiableOn ℝ β I)
    (hγ_diff : DifferentiableOn ℝ γ I)
    (heq : ∀ x ∈ I, ∀ y : X, α x * a y + β x * b y = γ x * c y) :
    AreProportionalToOn I α β γ ∨ AreMutuallyProportionalOn a b c := by
  by_cases hI_ne : I.Nonempty
  · rcases hI_ne with ⟨x₀, hx₀⟩
    have hαAt : ∀ x ∈ I, DifferentiableAt ℝ (fun s ↦ α s / γ s) x :=
      fun x hx ↦ (hα_diff.div hγ_diff hγ_ne).differentiableAt (hI.mem_nhds hx)
    have hβAt : ∀ x ∈ I, DifferentiableAt ℝ (fun s ↦ β s / γ s) x :=
      fun x hx ↦ (hβ_diff.div hγ_diff hγ_ne).differentiableAt (hI.mem_nhds hx)
    have hderiv : ∀ x ∈ I, ∀ y : X,
        deriv (fun s ↦ α s / γ s) x * a y = -deriv (fun s ↦ β s / γ s) x * b y :=
      fun x hx y ↦ deriv_div_gamma_mul_eq_neg hI hγ_ne heq hx (hαAt x hx) (hβAt x hx) y
    by_cases hab : ∃ y₀ : X, a y₀ * b y₀ ≠ 0
    · rcases hab with ⟨y₀, hy₀⟩
      have ha₀ : a y₀ ≠ 0 := left_ne_zero_of_mul hy₀
      let K : ℝ := b y₀ / a y₀
      let φ : ℝ → ℝ := fun s ↦ α s / γ s + K * (β s / γ s)
      have hφAt : ∀ x ∈ I, DifferentiableAt ℝ φ x :=
        fun x hx ↦ (hαAt x hx).add ((hβAt x hx).const_mul K)
      have hφ'_zero : ∀ x ∈ I, deriv φ x = 0 := fun x hx ↦ by
        have hratio : deriv (fun s ↦ α s / γ s) x = -K * deriv (fun s ↦ β s / γ s) x := by
          have := hderiv x hx y₀
          dsimp [K]; field_simp [ha₀]; linarith
        have hd : HasDerivAt φ
            (deriv (fun s ↦ α s / γ s) x + K * deriv (fun s ↦ β s / γ s) x) x :=
          (hαAt x hx).hasDerivAt.add ((hβAt x hx).hasDerivAt.const_mul K)
        rw [hd.deriv, hratio]; ring
      let C : ℝ := φ x₀
      have hαBar_eq : ∀ x ∈ I, α x / γ x = -K * (β x / γ x) + C := fun x hx ↦ by
        have := eq_of_deriv_eq_zero_on_convex hI_conv hφAt hφ'_zero hx hx₀
        dsimp [φ, C] at this ⊢; linarith
      have hrel : ∀ x ∈ I, ∀ y : X, (β x / γ x) * (b y - K * a y) = c y - C * a y :=
        fun x hx y ↦ by
          have := div_gamma_linear_comb hγ_ne heq hx y
          rw [hαBar_eq x hx] at this; linarith
      by_cases hbk : ∀ y : X, b y - K * a y = 0
      · exact Or.inr ⟨K, C, fun y ↦ by linarith [hbk y], fun y ↦ by
          have := hrel x₀ hx₀ y; rw [hbk y, mul_zero] at this; linarith⟩
      · push Not at hbk; rcases hbk with ⟨y₁, hy₁⟩
        let c₂ : ℝ := (c y₁ - C * a y₁) / (b y₁ - K * a y₁)
        refine Or.inl ⟨-K * c₂ + C, c₂, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
        · have hβx : β x / γ x = c₂ := (eq_div_iff hy₁).mpr (hrel x hx y₁)
          exact (div_eq_iff (hγ_ne x hx)).mp (by rw [hαBar_eq x hx, hβx])
        · exact (div_eq_iff (hγ_ne x hx)).mp ((eq_div_iff hy₁).mpr (hrel x hx y₁))
    · push Not at hab
      rcases ha with ⟨ya, hya⟩; rcases hb with ⟨yb, hyb⟩
      have hα'_zero : ∀ x ∈ I, deriv (fun s ↦ α s / γ s) x = 0 := fun x hx ↦ by
        have hbya : b ya = 0 := (mul_eq_zero.mp (hab ya)).resolve_left hya
        exact (mul_eq_zero.mp (by rw [hderiv x hx ya, hbya, mul_zero])).resolve_right hya
      have hβ'_zero : ∀ x ∈ I, deriv (fun s ↦ β s / γ s) x = 0 := fun x hx ↦ by
        have hayb : a yb = 0 := (mul_eq_zero.mp (hab yb)).resolve_right hyb
        exact neg_eq_zero.mp
          ((mul_eq_zero.mp (by rw [← hderiv x hx yb, hayb, mul_zero])).resolve_right hyb)
      exact Or.inl ⟨α x₀ / γ x₀, β x₀ / γ x₀,
        fun x hx ↦ (div_eq_iff (hγ_ne x hx)).mp
          (eq_of_deriv_eq_zero_on_convex hI_conv hαAt hα'_zero hx hx₀),
        fun x hx ↦ (div_eq_iff (hγ_ne x hx)).mp
          (eq_of_deriv_eq_zero_on_convex hI_conv hβAt hβ'_zero hx hx₀)⟩
  · rw [Set.not_nonempty_iff_eq_empty.mp hI_ne]; exact Or.inl (areProportionalToOn_empty α β γ)

/-- Pointwise algebraic dichotomy for `x * |x| ^ (q - 1) = k * x` when `q ≠ 1`:
if `k ≤ 0` then `x = 0`, and if `k > 0` then `x ∈ {0, ± k ^ (1 / (q - 1))}`. -/
theorem eq_zero_or_eq_rpow_of_signedPow_eq_mul {q k x : ℝ} (hq : q ≠ 1)
    (hx : x * |x| ^ (q - 1) = k * x) :
    (k ≤ 0 → x = 0) ∧
      (0 < k → x = 0 ∨ x = k ^ (1 / (q - 1)) ∨ x = -(k ^ (1 / (q - 1)))) := by
  have hq' : q - 1 ≠ 0 := sub_ne_zero.mpr hq
  have hrpow : x ≠ 0 → |x| ^ (q - 1) = k := fun hne ↦
    mul_right_cancel₀ hne (by rw [mul_comm]; exact hx)
  refine ⟨fun hk ↦ by_contra fun hne ↦ ?_, fun _ ↦ ?_⟩
  · linarith [Real.rpow_pos_of_pos (abs_pos.mpr hne) (q - 1), hrpow hne]
  · by_cases h0 : x = 0
    · exact Or.inl h0
    · right
      have habs : |x| = k ^ (1 / (q - 1)) := by
        calc
          |x| = |x| ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ = |x| ^ ((q - 1) * (1 / (q - 1))) := by rw [mul_one_div_cancel hq']
          _ = (|x| ^ (q - 1)) ^ (1 / (q - 1)) := Real.rpow_mul (abs_nonneg x) _ _
          _ = k ^ (1 / (q - 1)) := by rw [hrpow h0]
      exact eq_or_eq_neg_of_abs_eq habs

/-- For `q ≠ 1`, a continuous nonconstant real-valued function `w : S → ℝ` on a preconnected
topological space `S` cannot satisfy `w σ * |w σ| ^ (q - 1) = k * w σ` identically on `S`.
Both hypotheses `q ≠ 1` and `[PreconnectedSpace S]` (with continuity) are sharp. -/
theorem not_signedPow_eq_const_mul_of_nonconstant {S : Type*} [TopologicalSpace S]
    [PreconnectedSpace S] {w : S → ℝ} (hw : Continuous w)
    (hnc : ∃ σ₁ σ₂ : S, w σ₁ ≠ w σ₂) {q : ℝ} (hq : q ≠ 1) (k : ℝ) :
    ¬ ∀ σ : S, w σ * |w σ| ^ (q - 1) = k * w σ := by
  intro hall; rcases hnc with ⟨σ₁, σ₂, hne⟩
  by_cases hk : k ≤ 0
  · exact hne (by rw [(eq_zero_or_eq_rpow_of_signedPow_eq_mul hq (hall σ₁)).1 hk,
      (eq_zero_or_eq_rpow_of_signedPow_eq_mul hq (hall σ₂)).1 hk])
  · push Not at hk; let M : ℝ := k ^ (1 / (q - 1))
    have hsub : Set.range w ⊆ ({-M, 0, M} : Set ℝ) := by
      rintro _ ⟨σ, rfl⟩
      rcases (eq_zero_or_eq_rpow_of_signedPow_eq_mul hq (hall σ)).2 hk with h | h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
      · exact Or.inl h
    have hconn : IsPreconnected (Set.range w) := by
      rw [← Set.image_univ]; exact isPreconnected_univ.image w hw.continuousOn
    exact hne (subsingleton_of_isPreconnected_subset_finite hconn
      ((Set.finite_singleton M).insert 0 |>.insert (-M)) hsub ⟨σ₁, rfl⟩ ⟨σ₂, rfl⟩)

/-- **Global sign constancy and nonvanishing on preconnected sets**: if `h` and `ψ > 0` are
continuous on a preconnected set `I ⊆ ℝ` and `|h r| = ψ r` whenever `h r ≠ 0`, then either
`h ≡ 0` on `I`, `h = ψ` on `I`, or `h = -ψ` on `I`. -/
theorem eq_zero_or_eq_pos_or_eq_neg_of_abs_eq_on_preconnected {I : Set ℝ}
    (hI : IsPreconnected I) {h ψ : ℝ → ℝ} (hh : ContinuousOn h I) (hψ : ContinuousOn ψ I)
    (hψ_pos : ∀ r ∈ I, 0 < ψ r) (habs : ∀ r ∈ I, h r ≠ 0 → |h r| = ψ r) :
    (∀ r ∈ I, h r = 0) ∨ (∀ r ∈ I, h r = ψ r) ∨ (∀ r ∈ I, h r = -ψ r) := by
  by_cases hne : I.Nonempty
  · rcases hne with ⟨r₀, hr₀⟩
    let F : ℝ → ℝ := fun r ↦ h r / ψ r
    have hF_sub : F '' I ⊆ ({-1, 0, 1} : Set ℝ) := by
      rintro _ ⟨r, hr, rfl⟩
      by_cases h0 : h r = 0
      · exact Or.inr (Or.inl (by simp [F, h0]))
      · have hψ_ne : ψ r ≠ 0 := (hψ_pos r hr).ne'
        rcases eq_or_eq_neg_of_abs_eq (habs r hr h0) with hp | hn
        · exact Or.inr (Or.inr ((div_eq_one_iff_eq hψ_ne).mpr hp))
        · exact Or.inl (by dsimp [F]; rw [hn, neg_div, div_self hψ_ne])
    have hconst : ∀ r ∈ I, F r = F r₀ := fun r hr ↦
      subsingleton_of_isPreconnected_subset_finite
        (hI.image F (hh.div hψ fun s hs ↦ (hψ_pos s hs).ne'))
        ((Set.finite_singleton (1 : ℝ)).insert 0 |>.insert (-1)) hF_sub
        ⟨r, hr, rfl⟩ ⟨r₀, hr₀, rfl⟩
    rcases hF_sub ⟨r₀, hr₀, rfl⟩ with h0 | h0 | h0
    · exact Or.inr (Or.inr fun r hr ↦ by
        linarith [(div_eq_iff (hψ_pos r hr).ne').mp ((hconst r hr).trans h0)])
    · exact Or.inl fun r hr ↦ by
        linarith [(div_eq_iff (hψ_pos r hr).ne').mp ((hconst r hr).trans h0)]
    · exact Or.inr (Or.inl fun r hr ↦
        (div_eq_one_iff_eq (hψ_pos r hr).ne').mp ((hconst r hr).trans h0))
  · exact Or.inl fun r hr ↦ False.elim (hne ⟨r, hr⟩)

/-- Specialization of `PaperLib.PDE.eq_zero_or_eq_pos_or_eq_neg_of_abs_eq_on_preconnected` to a
power
profile `ψ r = C * (b r) ^ p` (`C ≥ 0`, `b > 0` continuous on preconnected `I`). -/
theorem eq_zero_or_nonvanishing_rpow_on_preconnected {I : Set ℝ}
    (hI : IsPreconnected I) {h b : ℝ → ℝ} {C p : ℝ} (hC : 0 ≤ C)
    (hh : ContinuousOn h I) (hb : ContinuousOn b I) (hb_pos : ∀ r ∈ I, 0 < b r)
    (habs : ∀ r ∈ I, h r ≠ 0 → |h r| = C * (b r) ^ p) :
    (∀ r ∈ I, h r = 0) ∨
      ((∀ r ∈ I, h r ≠ 0) ∧
        ((∀ r ∈ I, h r = C * (b r) ^ p) ∨ (∀ r ∈ I, h r = -(C * (b r) ^ p)))) := by
  rcases hC.eq_or_lt with rfl | hC_pos
  · exact Or.inl fun r hr ↦ by_contra fun h0 ↦ by simpa [abs_eq_zero, h0] using habs r hr h0
  · have hψ_pos : ∀ r ∈ I, 0 < C * (b r) ^ p :=
      fun r hr ↦ mul_pos hC_pos (Real.rpow_pos_of_pos (hb_pos r hr) p)
    have hψ_cont : ContinuousOn (fun r ↦ C * (b r) ^ p) I :=
      continuousOn_const.mul (hb.rpow_const fun r hr ↦ Or.inl (hb_pos r hr).ne')
    rcases eq_zero_or_eq_pos_or_eq_neg_of_abs_eq_on_preconnected hI hh hψ_cont hψ_pos habs with
      h0 | hp | hn
    · exact Or.inl h0
    · exact Or.inr ⟨fun r hr ↦ by rw [hp r hr]; exact (hψ_pos r hr).ne', Or.inl hp⟩
    · exact Or.inr ⟨fun r hr ↦ by rw [hn r hr]; exact neg_ne_zero.mpr (hψ_pos r hr).ne',
        Or.inr hn⟩

/-- Quadratic-identity variant of `PaperLib.PDE.eq_zero_or_nonvanishing_rpow_on_preconnected`: if
`(h r) ^ 2 = (C * (b r) ^ p) ^ 2` on preconnected `I` with `C ≥ 0` and `b > 0` continuous, then
either `h ≡ 0` on `I` or `h` never vanishes and equals `± C * (b r) ^ p` globally on `I`. -/
theorem eq_zero_or_nonvanishing_of_sq_eq_rpow_on_preconnected {I : Set ℝ}
    (hI : IsPreconnected I) {h b : ℝ → ℝ} {C p : ℝ} (hC : 0 ≤ C)
    (hh : ContinuousOn h I) (hb : ContinuousOn b I) (hb_pos : ∀ r ∈ I, 0 < b r)
    (hsq : ∀ r ∈ I, (h r) ^ 2 = (C * (b r) ^ p) ^ 2) :
    (∀ r ∈ I, h r = 0) ∨
      ((∀ r ∈ I, h r ≠ 0) ∧
        ((∀ r ∈ I, h r = C * (b r) ^ p) ∨ (∀ r ∈ I, h r = -(C * (b r) ^ p)))) := by
  refine eq_zero_or_nonvanishing_rpow_on_preconnected hI hC hh hb hb_pos fun r hr _ ↦ ?_
  have hnn : 0 ≤ C * (b r) ^ p := mul_nonneg hC (Real.rpow_nonneg (hb_pos r hr).le p)
  rw [← Real.sqrt_sq_eq_abs, hsq r hr, Real.sqrt_sq hnn]

/-- Positive and negative witnesses for `PaperLib.PDE.AreProportionalToOn` on `I = (0, 1)`. -/
private theorem exists_areProportionalToOn_witnesses :
    (∃ α β γ : ℝ → ℝ, α ≠ 0 ∧ AreProportionalToOn (Set.Ioo 0 1) α β γ) ∧
      (∃ α β γ : ℝ → ℝ, ¬ AreProportionalToOn (Set.Ioo 0 1) α β γ) := by
  refine ⟨⟨fun _ ↦ 2, fun _ ↦ 3, fun _ ↦ 1, fun h ↦ by simpa using congrFun h 0,
    2, 3, fun _ _ ↦ by ring, fun _ _ ↦ by ring⟩, ⟨id, fun _ ↦ 0, fun _ ↦ 1, ?_⟩⟩
  rintro ⟨c₁, _, h₁, _⟩
  have h1 := h₁ (1 / 4) (by constructor <;> norm_num)
  have h2 := h₁ (1 / 2) (by constructor <;> norm_num)
  simp only [id, mul_one] at h1 h2; linarith

/-- Positive and negative witnesses for `PaperLib.PDE.AreMutuallyProportionalOn` on any
`[Nontrivial X]`. -/
private theorem exists_areMutuallyProportionalOn_witnesses {X : Type*} [Nontrivial X] :
    (∃ a b c : X → ℝ, a ≠ 0 ∧ AreMutuallyProportionalOn a b c) ∧
      (∃ a b c : X → ℝ, ¬ AreMutuallyProportionalOn a b c) := by
  classical
  obtain ⟨x₀, x₁, hne⟩ := exists_pair_ne X
  refine ⟨⟨fun _ ↦ 1, fun _ ↦ 2, fun _ ↦ 3, fun h ↦ by simpa using congrFun h x₀,
    2, 3, fun _ ↦ by ring, fun _ ↦ by ring⟩,
    ⟨fun x ↦ if x = x₀ then 1 else 0, fun _ ↦ 1, fun _ ↦ 0, ?_⟩⟩
  rintro ⟨k₁, _, h₁, _⟩; have := h₁ x₁; simp [hne.symm] at this

/-- Sharpness witness for `q ≠ 1` in `PaperLib.PDE.not_signedPow_eq_const_mul_of_nonconstant`. -/
theorem exists_signedPow_eq_const_mul_of_eq_one :
    ∃ (w : ℝ → ℝ) (k : ℝ), Continuous w ∧ (∃ x₁ x₂ : ℝ, w x₁ ≠ w x₂) ∧
      ∀ x : ℝ, w x * |w x| ^ ((1 : ℝ) - 1) = k * w x :=
  ⟨id, 1, continuous_id, ⟨0, 1, by norm_num⟩, fun x ↦ by simp⟩

/-- Sharpness witness for `[PreconnectedSpace S]` in
`PaperLib.PDE.not_signedPow_eq_const_mul_of_nonconstant`. -/
theorem exists_signedPow_eq_const_mul_on_bool (q : ℝ) :
    ∃ (w : Bool → ℝ) (k : ℝ), Continuous w ∧ (∃ b₁ b₂ : Bool, w b₁ ≠ w b₂) ∧
      ∀ b : Bool, w b * |w b| ^ (q - 1) = k * w b :=
  ⟨fun b ↦ if b then 1 else -1, 1, continuous_of_discreteTopology,
    ⟨true, false, by norm_num⟩, fun b ↦ by cases b <;> simp⟩

end FunctionalSeparation

/-! ### 2. Constant-coefficient second-order ODE `f'' = μ f` on open convex intervals -/

section ConstCoeffODE

/-- A function `f : ℝ → ℝ` is a classical `C²` solution of `f'' = μ * f` on `I ⊆ ℝ` if at every
`t ∈ I`, `f` has derivative `deriv f t` and `deriv f` has derivative `μ * f t`. -/
def IsConstCoeffSecondOrderSolOn (I : Set ℝ) (μ : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ t ∈ I, HasDerivAt f (deriv f t) t ∧ HasDerivAt (deriv f) (μ * f t) t

theorem isConstCoeffSecondOrderSolOn_def (I : Set ℝ) (μ : ℝ) (f : ℝ → ℝ) :
    IsConstCoeffSecondOrderSolOn I μ f =
      (∀ t ∈ I, HasDerivAt f (deriv f t) t ∧ HasDerivAt (deriv f) (μ * f t) t) := by rfl

@[grind =]
theorem isConstCoeffSecondOrderSolOn_iff {I : Set ℝ} {μ : ℝ} {f : ℝ → ℝ} :
    IsConstCoeffSecondOrderSolOn I μ f ↔
      ∀ t ∈ I, HasDerivAt f (deriv f t) t ∧ HasDerivAt (deriv f) (μ * f t) t := Iff.rfl

@[simp]
theorem isConstCoeffSecondOrderSolOn_empty (μ : ℝ) (f : ℝ → ℝ) :
    IsConstCoeffSecondOrderSolOn ∅ μ f := fun _ h ↦ h.elim

@[simp]
theorem isConstCoeffSecondOrderSolOn_zero (I : Set ℝ) (μ : ℝ) :
    IsConstCoeffSecondOrderSolOn I μ 0 := fun t _ ↦ by
  have hd : deriv (0 : ℝ → ℝ) = fun _ ↦ 0 := funext fun _ ↦ by simp
  refine ⟨by rw [hd]; exact hasDerivAt_const t (0 : ℝ), ?_⟩
  rw [hd]; simp [hasDerivAt_const]

theorem IsConstCoeffSecondOrderSolOn.mono {I J : Set ℝ} (hJI : J ⊆ I) {μ : ℝ} {f : ℝ → ℝ}
    (hf : IsConstCoeffSecondOrderSolOn I μ f) : IsConstCoeffSecondOrderSolOn J μ f :=
  fun t ht ↦ hf t (hJI ht)

theorem IsConstCoeffSecondOrderSolOn.congr_of_isOpen {I : Set ℝ} (hI : IsOpen I) {μ : ℝ}
    {f g : ℝ → ℝ} (hfg : Set.EqOn f g I) (hf : IsConstCoeffSecondOrderSolOn I μ f) :
    IsConstCoeffSecondOrderSolOn I μ g := fun t ht ↦ by
  have hev : g =ᶠ[𝓝 t] f := Filter.mem_of_superset (hI.mem_nhds ht) fun s hs ↦ (hfg hs).symm
  have hev' : deriv g =ᶠ[𝓝 t] deriv f := by
    filter_upwards [hI.mem_nhds ht] with s hs
    exact (show g =ᶠ[𝓝 s] f from
      Filter.mem_of_superset (hI.mem_nhds hs) fun u hu ↦ (hfg hu).symm).deriv_eq
  exact ⟨by rw [hev.deriv_eq]; exact (hf t ht).1.congr_of_eventuallyEq hev,
    by rw [← hfg ht]; exact (hf t ht).2.congr_of_eventuallyEq hev'⟩

theorem IsConstCoeffSecondOrderSolOn.add {I : Set ℝ} (hI : IsOpen I) {μ : ℝ} {f g : ℝ → ℝ}
    (hf : IsConstCoeffSecondOrderSolOn I μ f) (hg : IsConstCoeffSecondOrderSolOn I μ g) :
    IsConstCoeffSecondOrderSolOn I μ (fun t ↦ f t + g t) := fun t ht ↦ by
  have hd_ev : deriv (fun s ↦ f s + g s) =ᶠ[𝓝 t] fun s ↦ deriv f s + deriv g s := by
    filter_upwards [hI.mem_nhds ht] with s hs; exact ((hf s hs).1.add (hg s hs).1).deriv
  have hd1 : HasDerivAt (fun s ↦ f s + g s) (deriv f t + deriv g t) t :=
    (hf t ht).1.add (hg t ht).1
  exact ⟨by rw [hd1.deriv]; exact hd1,
    ((hf t ht).2.add (hg t ht).2).congr_deriv (by ring) |>.congr_of_eventuallyEq hd_ev⟩

theorem IsConstCoeffSecondOrderSolOn.const_mul {I : Set ℝ} (hI : IsOpen I) {μ : ℝ} (c : ℝ)
    {f : ℝ → ℝ} (hf : IsConstCoeffSecondOrderSolOn I μ f) :
    IsConstCoeffSecondOrderSolOn I μ (fun t ↦ c * f t) := fun t ht ↦ by
  have hd_ev : deriv (fun s ↦ c * f s) =ᶠ[𝓝 t] fun s ↦ c * deriv f s := by
    filter_upwards [hI.mem_nhds ht] with s hs; exact ((hf s hs).1.const_mul c).deriv
  have hd1 := (hf t ht).1.const_mul c
  exact ⟨by rw [hd1.deriv]; exact hd1,
    ((hf t ht).2.const_mul c).congr_deriv (by ring) |>.congr_of_eventuallyEq hd_ev⟩

/-- Canonical fundamental mode for `f'' = μ * f` across all three spectral regimes:
`M cosh(√μ r) + N sinh(√μ r)` (`μ > 0`), `M + N r` (`μ = 0`),
`M cos(√(-μ) r) + N sin(√(-μ) r)` (`μ < 0`). -/
noncomputable def constCoeffMode (μ M N r : ℝ) : ℝ :=
  if 0 < μ then M * Real.cosh (Real.sqrt μ * r) + N * Real.sinh (Real.sqrt μ * r)
  else if μ < 0 then M * Real.cos (Real.sqrt (-μ) * r) + N * Real.sin (Real.sqrt (-μ) * r)
  else M + N * r

theorem constCoeffMode_def (μ M N r : ℝ) :
    constCoeffMode μ M N r =
      if 0 < μ then M * Real.cosh (Real.sqrt μ * r) + N * Real.sinh (Real.sqrt μ * r)
      else if μ < 0 then M * Real.cos (Real.sqrt (-μ) * r) + N * Real.sin (Real.sqrt (-μ) * r)
      else M + N * r := by rfl

@[simp, grind =]
theorem constCoeffMode_of_pos {μ : ℝ} (hμ : 0 < μ) (M N r : ℝ) :
    constCoeffMode μ M N r =
      M * Real.cosh (Real.sqrt μ * r) + N * Real.sinh (Real.sqrt μ * r) := by
  simp [constCoeffMode, hμ]

@[simp, grind =]
theorem constCoeffMode_of_neg {μ : ℝ} (hμ : μ < 0) (M N r : ℝ) :
    constCoeffMode μ M N r =
      M * Real.cos (Real.sqrt (-μ) * r) + N * Real.sin (Real.sqrt (-μ) * r) := by
  have hnp : ¬ (0 < μ) := by linarith
  simp [constCoeffMode, hnp, hμ]

@[simp, grind =]
theorem constCoeffMode_zero_param (M N r : ℝ) : constCoeffMode 0 M N r = M + N * r := by
  simp [constCoeffMode]

@[simp]
theorem constCoeffMode_zero_coeffs (μ r : ℝ) : constCoeffMode μ 0 0 r = 0 := by
  rcases lt_trichotomy μ 0 with h | rfl | h
  · simp [h]
  · simp
  · simp [h]

@[simp]
theorem constCoeffMode_apply_zero (μ M N : ℝ) : constCoeffMode μ M N 0 = M := by
  rcases lt_trichotomy μ 0 with h | rfl | h
  · simp [h]
  · simp
  · simp [h]

/-- Exponential form of `PaperLib.PDE.constCoeffMode` when `μ > 0`. -/
theorem constCoeffMode_of_pos_eq_exp {μ : ℝ} (hμ : 0 < μ) (M N r : ℝ) :
    constCoeffMode μ M N r =
      (M + N) / 2 * Real.exp (Real.sqrt μ * r) +
        (M - N) / 2 * Real.exp (-(Real.sqrt μ * r)) := by
  rw [constCoeffMode_of_pos hμ, Real.cosh_eq, Real.sinh_eq]; ring

/-- Reverse exponential form of `PaperLib.PDE.constCoeffMode` when `μ > 0`. -/
theorem exp_add_exp_eq_constCoeffMode {μ : ℝ} (hμ : 0 < μ) (A B r : ℝ) :
    A * Real.exp (Real.sqrt μ * r) + B * Real.exp (-(Real.sqrt μ * r)) =
      constCoeffMode μ (A + B) (A - B) r := by
  rw [constCoeffMode_of_pos_eq_exp hμ]; ring

/-- First derivative of `PaperLib.PDE.constCoeffMode`, expressed as another `constCoeffMode`. -/
theorem hasDerivAt_constCoeffMode (μ M N r : ℝ) :
    HasDerivAt (constCoeffMode μ M N)
      (if 0 < μ then constCoeffMode μ (N * Real.sqrt μ) (M * Real.sqrt μ) r
       else if μ < 0 then constCoeffMode μ (N * Real.sqrt (-μ)) (-(M * Real.sqrt (-μ))) r
       else constCoeffMode 0 N 0 r) r := by
  rcases lt_trichotomy μ 0 with hμ | rfl | hμ
  · have hnp : ¬ (0 < μ) := by linarith
    simp only [hnp, ↓reduceIte, hμ]
    rw [show constCoeffMode μ M N = fun t ↦
      M * Real.cos (Real.sqrt (-μ) * t) + N * Real.sin (Real.sqrt (-μ) * t) from
      funext fun t ↦ constCoeffMode_of_neg hμ M N t]
    have hα : HasDerivAt (fun t ↦ Real.sqrt (-μ) * t) (Real.sqrt (-μ)) r := by
      simpa using (hasDerivAt_id r).const_mul (Real.sqrt (-μ))
    refine ((hα.cos.const_mul M).add (hα.sin.const_mul N)).congr_deriv ?_
    rw [constCoeffMode_of_neg hμ]; ring
  · simp only [lt_self_iff_false, ↓reduceIte, constCoeffMode_zero_param, zero_mul, add_zero]
    rw [show constCoeffMode 0 M N = fun t ↦ M + N * t from
      funext fun t ↦ constCoeffMode_zero_param M N t]
    simpa using ((hasDerivAt_id r).const_mul N).const_add M
  · simp only [hμ, ↓reduceIte]
    rw [show constCoeffMode μ M N = fun t ↦
      M * Real.cosh (Real.sqrt μ * t) + N * Real.sinh (Real.sqrt μ * t) from
      funext fun t ↦ constCoeffMode_of_pos hμ M N t]
    have hα : HasDerivAt (fun t ↦ Real.sqrt μ * t) (Real.sqrt μ) r := by
      simpa using (hasDerivAt_id r).const_mul (Real.sqrt μ)
    refine ((hα.cosh.const_mul M).add (hα.sinh.const_mul N)).congr_deriv ?_
    rw [constCoeffMode_of_pos hμ]; ring

/-- Every `PaperLib.PDE.constCoeffMode μ M N` solves `f'' = μ * f` on every set `I ⊆ ℝ`. -/
theorem isConstCoeffSecondOrderSolOn_constCoeffMode (I : Set ℝ) (μ M N : ℝ) :
    IsConstCoeffSecondOrderSolOn I μ (constCoeffMode μ M N) := fun r _ ↦ by
  have hd1 := hasDerivAt_constCoeffMode μ M N
  have hderiv_fn : deriv (constCoeffMode μ M N) = fun t ↦
      if 0 < μ then constCoeffMode μ (N * Real.sqrt μ) (M * Real.sqrt μ) t
      else if μ < 0 then constCoeffMode μ (N * Real.sqrt (-μ)) (-(M * Real.sqrt (-μ))) t
      else constCoeffMode 0 N 0 t := funext fun t ↦ (hd1 t).deriv
  refine ⟨by rw [(hd1 r).deriv]; exact hd1 r, ?_⟩
  rw [hderiv_fn]
  rcases lt_trichotomy μ 0 with hμ | rfl | hμ
  · have hnp : ¬ (0 < μ) := by linarith
    simp only [hnp, ↓reduceIte, hμ]
    have hsq := Real.mul_self_sqrt (show 0 ≤ -μ by linarith)
    refine (hasDerivAt_constCoeffMode μ (N * Real.sqrt (-μ))
      (-(M * Real.sqrt (-μ))) r).congr_deriv ?_
    simp only [hnp, ↓reduceIte, hμ, constCoeffMode_of_neg hμ]
    linear_combination
      -(M * Real.cos (Real.sqrt (-μ) * r) + N * Real.sin (Real.sqrt (-μ) * r)) * hsq
  · simp only [lt_self_iff_false, ↓reduceIte, zero_mul]
    rw [show (fun t ↦ constCoeffMode 0 N 0 t) = fun _ ↦ N from funext fun _ ↦ by simp]
    exact hasDerivAt_const r N
  · simp only [hμ, ↓reduceIte]
    have hsq := Real.mul_self_sqrt hμ.le
    refine (hasDerivAt_constCoeffMode μ (N * Real.sqrt μ) (M * Real.sqrt μ) r).congr_deriv ?_
    simp only [hμ, ↓reduceIte, constCoeffMode_of_pos hμ]
    linear_combination (M * Real.cosh (Real.sqrt μ * r) + N * Real.sinh (Real.sqrt μ * r)) * hsq

private lemma zero_of_second_order_le {a b μ : ℝ} {y v : ℝ → ℝ} (hab : a ≤ b)
    (hy : ∀ s ∈ Icc a b, HasDerivWithinAt y (v s) (Icc a b) s)
    (hv : ∀ s ∈ Icc a b, HasDerivWithinAt v (μ * y s) (Icc a b) s)
    (hy0 : y a = 0) (hv0 : v a = 0) : y b = 0 ∧ v b = 0 := by
  have hb := TauCeti.max_norm_le_exp_of_second_order (C := |μ|) hy hv
    (fun s _ ↦ by rw [norm_mul, Real.norm_eq_abs]) ⟨hab, le_rfl⟩
  rw [hy0, hv0, norm_zero, max_self, zero_mul] at hb
  exact ⟨norm_le_zero_iff.mp ((le_max_left _ _).trans hb),
    norm_le_zero_iff.mp ((le_max_right _ _).trans hb)⟩

/-- **Cauchy uniqueness on arbitrary convex sets** for `f'' = μ * f`: two solutions matching in
value and first derivative at some `r₀ ∈ I` agree (together with their first derivatives) on `I`. -/
theorem eqOn_of_isConstCoeffSecondOrderSolOn {I : Set ℝ} (hI_conv : Convex ℝ I)
    {μ : ℝ} {f g : ℝ → ℝ} (hf : IsConstCoeffSecondOrderSolOn I μ f)
    (hg : IsConstCoeffSecondOrderSolOn I μ g) {r₀ : ℝ} (hr₀ : r₀ ∈ I)
    (h0 : f r₀ = g r₀) (h1 : deriv f r₀ = deriv g r₀) :
    ∀ r ∈ I, f r = g r ∧ deriv f r = deriv g r := by
  let d : ℝ → ℝ := fun t ↦ f t - g t
  let v : ℝ → ℝ := fun t ↦ deriv f t - deriv g t
  have hd : ∀ t ∈ I, HasDerivAt d (v t) t := fun t ht ↦ (hf t ht).1.sub (hg t ht).1
  have hv : ∀ t ∈ I, HasDerivAt v (μ * d t) t := fun t ht ↦
    ((hf t ht).2.sub (hg t ht).2).congr_deriv (by ring)
  intro r hr
  rcases le_total r₀ r with hle | hle
  · have hsub : Icc r₀ r ⊆ I := hI_conv.ordConnected.out hr₀ hr
    obtain ⟨h1', h2'⟩ := zero_of_second_order_le hle
      (fun s hs ↦ (hd s (hsub hs)).hasDerivWithinAt)
      (fun s hs ↦ (hv s (hsub hs)).hasDerivWithinAt) (sub_eq_zero.mpr h0) (sub_eq_zero.mpr h1)
    exact ⟨sub_eq_zero.mp h1', sub_eq_zero.mp h2'⟩
  · have hsub : Icc r r₀ ⊆ I := hI_conv.ordConnected.out hr hr₀
    have hmem : ∀ s ∈ Icc (-r₀) (-r), -s ∈ I := fun s hs ↦
      hsub ⟨by linarith [hs.2], by linarith [hs.1]⟩
    obtain ⟨h1', h2'⟩ := zero_of_second_order_le (a := -r₀) (b := -r) (μ := μ)
      (y := fun s ↦ d (-s)) (v := fun s ↦ -v (-s)) (by linarith)
      (fun s hs ↦ (((hd (-s) (hmem s hs)).comp s (hasDerivAt_neg s)).congr_deriv
        (by ring)).hasDerivWithinAt)
      (fun s hs ↦ ((((hv (-s) (hmem s hs)).comp s (hasDerivAt_neg s)).neg).congr_deriv
        (by ring)).hasDerivWithinAt)
      (by simp [d, h0]) (by simp [v, h1])
    simp only [neg_neg, d, v] at h1' h2'
    exact ⟨by linarith, by linarith⟩

private lemma exists_constCoeffMode_matching_initial (μ r₀ y₀ v₀ : ℝ) :
    ∃ M N : ℝ, constCoeffMode μ M N r₀ = y₀ ∧ deriv (constCoeffMode μ M N) r₀ = v₀ := by
  rcases lt_trichotomy μ 0 with hμ | rfl | hμ
  · let α : ℝ := Real.sqrt (-μ)
    have hα : α ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
    let M := y₀ * Real.cos (α * r₀) - (v₀ / α) * Real.sin (α * r₀)
    let N := y₀ * Real.sin (α * r₀) + (v₀ / α) * Real.cos (α * r₀)
    have hcs := Real.cos_sq_add_sin_sq (α * r₀)
    refine ⟨M, N, ?_, ?_⟩
    · rw [constCoeffMode_of_neg hμ]; dsimp only [M, N, α]; linear_combination y₀ * hcs
    · rw [(hasDerivAt_constCoeffMode μ M N r₀).deriv]
      have hnp : ¬ (0 < μ) := by linarith
      simp only [hnp, ↓reduceIte, hμ, constCoeffMode_of_neg hμ]; dsimp only [M, N, α]
      linear_combination (Real.cos (α * r₀) ^ 2 + Real.sin (α * r₀) ^ 2) * div_mul_cancel₀ v₀ hα +
        v₀ * hcs
  · refine ⟨y₀ - r₀ * v₀, v₀, by simp; ring, ?_⟩
    rw [(hasDerivAt_constCoeffMode 0 (y₀ - r₀ * v₀) v₀ r₀).deriv]; simp
  · let α : ℝ := Real.sqrt μ
    have hα : α ≠ 0 := (Real.sqrt_pos.mpr hμ).ne'
    let M := y₀ * Real.cosh (α * r₀) - (v₀ / α) * Real.sinh (α * r₀)
    let N := -(y₀ * Real.sinh (α * r₀)) + (v₀ / α) * Real.cosh (α * r₀)
    have hcs := Real.cosh_sq_sub_sinh_sq (α * r₀)
    refine ⟨M, N, ?_, ?_⟩
    · rw [constCoeffMode_of_pos hμ]; dsimp only [M, N, α]; linear_combination y₀ * hcs
    · rw [(hasDerivAt_constCoeffMode μ M N r₀).deriv]
      simp only [hμ, ↓reduceIte, constCoeffMode_of_pos hμ]; dsimp only [M, N, α]
      linear_combination (Real.cosh (α * r₀) ^ 2 - Real.sinh (α * r₀) ^ 2) * div_mul_cancel₀ v₀ hα +
        v₀ * hcs

/-- Linear independence of the canonical basis on any nonempty open set `I`: two modes agreeing on
`I` have identical coefficients `(M, N)`. -/
theorem constCoeffMode_eq_of_eqOn {I : Set ℝ} (hI : IsOpen I) (hI_ne : I.Nonempty)
    {μ M₁ N₁ M₂ N₂ : ℝ} (heq : Set.EqOn (constCoeffMode μ M₁ N₁) (constCoeffMode μ M₂ N₂) I) :
    M₁ = M₂ ∧ N₁ = N₂ := by
  rcases hI_ne with ⟨r₀, hr₀⟩
  have hev : constCoeffMode μ M₁ N₁ =ᶠ[𝓝 r₀] constCoeffMode μ M₂ N₂ :=
    Filter.mem_of_superset (hI.mem_nhds hr₀) heq
  have hall := eqOn_of_isConstCoeffSecondOrderSolOn convex_univ
    (isConstCoeffSecondOrderSolOn_constCoeffMode Set.univ μ M₁ N₁)
    (isConstCoeffSecondOrderSolOn_constCoeffMode Set.univ μ M₂ N₂)
    (Set.mem_univ r₀) (heq hr₀) hev.deriv_eq 0 (Set.mem_univ 0)
  refine ⟨by simpa using hall.1, ?_⟩
  have hd := hall.2
  rw [(hasDerivAt_constCoeffMode μ M₁ N₁ 0).deriv,
    (hasDerivAt_constCoeffMode μ M₂ N₂ 0).deriv] at hd
  rcases lt_trichotomy μ 0 with hμ | rfl | hμ
  · have hnp : ¬ (0 < μ) := by linarith
    simp only [hnp, ↓reduceIte, hμ, constCoeffMode_apply_zero] at hd
    exact mul_right_cancel₀ (Real.sqrt_pos.mpr (by linarith)).ne' hd
  · simpa using hd
  · simp only [hμ, ↓reduceIte, constCoeffMode_apply_zero] at hd
    exact mul_right_cancel₀ (Real.sqrt_pos.mpr hμ).ne' hd

/-- **Complete classification of `f'' = μ * f`** on any open convex set `I ⊆ ℝ`. -/
theorem isConstCoeffSecondOrderSolOn_iff_exists_mode {I : Set ℝ}
    (hI : IsOpen I) (hI_conv : Convex ℝ I) {μ : ℝ} {f : ℝ → ℝ} :
    IsConstCoeffSecondOrderSolOn I μ f ↔
      ∃ M N : ℝ, ∀ r ∈ I, f r = constCoeffMode μ M N r := by
  constructor
  · intro hf
    by_cases hne : I.Nonempty
    · rcases hne with ⟨r₀, hr₀⟩
      obtain ⟨M, N, hM, hN⟩ := exists_constCoeffMode_matching_initial μ r₀ (f r₀) (deriv f r₀)
      exact ⟨M, N, fun r hr ↦ (eqOn_of_isConstCoeffSecondOrderSolOn hI_conv hf
        (isConstCoeffSecondOrderSolOn_constCoeffMode I μ M N) hr₀ hM.symm hN.symm r hr).1⟩
    · exact ⟨0, 0, fun r hr ↦ False.elim (hne ⟨r, hr⟩)⟩
  · rintro ⟨M, N, hMN⟩
    exact (isConstCoeffSecondOrderSolOn_constCoeffMode I μ M N).congr_of_isOpen hI
      fun r hr ↦ (hMN r hr).symm

/-- **Unique-mode classification of `f'' = μ * f`** on any nonempty open convex set `I ⊆ ℝ`. -/
theorem isConstCoeffSecondOrderSolOn_iff_existsUnique_mode {I : Set ℝ}
    (hI : IsOpen I) (hI_conv : Convex ℝ I) (hI_ne : I.Nonempty) {μ : ℝ} {f : ℝ → ℝ} :
    IsConstCoeffSecondOrderSolOn I μ f ↔
      ∃! p : ℝ × ℝ, ∀ r ∈ I, f r = constCoeffMode μ p.1 p.2 r := by
  rw [isConstCoeffSecondOrderSolOn_iff_exists_mode hI hI_conv]
  exact ⟨fun ⟨M, N, hMN⟩ ↦ ⟨(M, N), hMN, fun ⟨M', N'⟩ hMN' ↦
    let ⟨r1, r2⟩ := constCoeffMode_eq_of_eqOn hI hI_ne fun r hr ↦ (hMN' r hr).symm.trans (hMN r hr)
    Prod.ext r1 r2⟩, fun ⟨⟨M, N⟩, hMN, _⟩ ↦ ⟨M, N, hMN⟩⟩

/-- Positive and negative witnesses for `PaperLib.PDE.IsConstCoeffSecondOrderSolOn` on any
nonempty set `I ⊆ ℝ` and any parameter `μ : ℝ`. -/
private theorem exists_isConstCoeffSecondOrderSolOn_witnesses {I : Set ℝ}
    (hI_ne : I.Nonempty) (μ : ℝ) :
    (∃ f : ℝ → ℝ, (∃ r ∈ I, f r ≠ 0) ∧ IsConstCoeffSecondOrderSolOn I μ f) ∧
      (∃ g : ℝ → ℝ, ¬ IsConstCoeffSecondOrderSolOn I μ g) := by
  rcases hI_ne with ⟨r₀, hr₀⟩
  obtain ⟨M, N, hval, _⟩ := exists_constCoeffMode_matching_initial μ r₀ 1 0
  refine ⟨⟨constCoeffMode μ M N, ⟨r₀, hr₀, by rw [hval]; norm_num⟩,
    isConstCoeffSecondOrderSolOn_constCoeffMode I μ M N⟩, ?_⟩
  by_cases hμ : μ = 0
  · refine ⟨fun t ↦ t ^ 2, fun h ↦ ?_⟩
    have h2 := (h r₀ hr₀).2.deriv
    have hder : deriv (fun t : ℝ ↦ t ^ 2) = fun t ↦ 2 * t :=
      funext fun t ↦ by rw [(hasDerivAt_pow 2 t).deriv]; simp
    have hlin : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 r₀ := by
      simpa using (hasDerivAt_id r₀).const_mul (2 : ℝ)
    rw [hder, hlin.deriv, hμ, zero_mul] at h2; norm_num at h2
  · refine ⟨fun _ ↦ 1, fun h ↦ ?_⟩
    have h2 := (h r₀ hr₀).2.deriv
    have hder : deriv (fun _ : ℝ ↦ (1 : ℝ)) = fun _ ↦ 0 := funext fun _ ↦ deriv_const _ _
    rw [hder, deriv_const] at h2; exact hμ (by linarith)

end ConstCoeffODE

/-! ### 3. Euler–Cauchy ODE `(r h')' = μ h / r` on open convex `I ⊆ (0, ∞)` -/

section EulerCauchyODE

/-- A function `h : ℝ → ℝ` is a classical `C²` solution of the **Euler–Cauchy equation**
`r² h'' + r h' = μ h` (equivalently `(r h')' = μ h / r`) on `I ⊆ (0, ∞)` if at every `r ∈ I`,
`h` has derivative `deriv h r` and `deriv h` has derivative `(μ * h r - r * deriv h r) / r ^ 2`. -/
def IsEulerCauchySolOn (I : Set ℝ) (μ : ℝ) (h : ℝ → ℝ) : Prop :=
  ∀ r ∈ I, HasDerivAt h (deriv h r) r ∧
    HasDerivAt (deriv h) ((μ * h r - r * deriv h r) / r ^ 2) r

theorem isEulerCauchySolOn_def (I : Set ℝ) (μ : ℝ) (h : ℝ → ℝ) :
    IsEulerCauchySolOn I μ h =
      (∀ r ∈ I, HasDerivAt h (deriv h r) r ∧
        HasDerivAt (deriv h) ((μ * h r - r * deriv h r) / r ^ 2) r) := by rfl

@[grind =]
theorem isEulerCauchySolOn_iff {I : Set ℝ} {μ : ℝ} {h : ℝ → ℝ} :
    IsEulerCauchySolOn I μ h ↔
      ∀ r ∈ I, HasDerivAt h (deriv h r) r ∧
        HasDerivAt (deriv h) ((μ * h r - r * deriv h r) / r ^ 2) r := Iff.rfl

@[simp]
theorem isEulerCauchySolOn_empty (μ : ℝ) (h : ℝ → ℝ) : IsEulerCauchySolOn ∅ μ h :=
  fun _ hr ↦ hr.elim

@[simp]
theorem isEulerCauchySolOn_zero (I : Set ℝ) (μ : ℝ) : IsEulerCauchySolOn I μ 0 := fun r _ ↦ by
  have hd : deriv (0 : ℝ → ℝ) = fun _ ↦ 0 := funext fun _ ↦ by simp
  refine ⟨by rw [hd]; exact hasDerivAt_const r (0 : ℝ), ?_⟩
  rw [hd]; simp [hasDerivAt_const]

theorem IsEulerCauchySolOn.mono {I J : Set ℝ} (hJI : J ⊆ I) {μ : ℝ} {h : ℝ → ℝ}
    (hh : IsEulerCauchySolOn I μ h) : IsEulerCauchySolOn J μ h := fun r hr ↦ hh r (hJI hr)

theorem IsEulerCauchySolOn.congr_of_isOpen {I : Set ℝ} (hI : IsOpen I) {μ : ℝ}
    {h₁ h₂ : ℝ → ℝ} (hEq : Set.EqOn h₁ h₂ I) (hh : IsEulerCauchySolOn I μ h₁) :
    IsEulerCauchySolOn I μ h₂ := fun r hr ↦ by
  have hev : h₂ =ᶠ[𝓝 r] h₁ := Filter.mem_of_superset (hI.mem_nhds hr) fun s hs ↦ (hEq hs).symm
  have hev' : deriv h₂ =ᶠ[𝓝 r] deriv h₁ := by
    filter_upwards [hI.mem_nhds hr] with s hs
    exact (show h₂ =ᶠ[𝓝 s] h₁ from
      Filter.mem_of_superset (hI.mem_nhds hs) fun u hu ↦ (hEq hu).symm).deriv_eq
  refine ⟨by rw [hev.deriv_eq]; exact (hh r hr).1.congr_of_eventuallyEq hev, ?_⟩
  rw [← hEq hr, hev.deriv_eq]
  exact (hh r hr).2.congr_of_eventuallyEq hev'

/-- Equivalence between `PaperLib.PDE.IsEulerCauchySolOn` and the divergence form `(r * h')' = μ * h
/ r`
on any set `I` avoiding `0`. -/
theorem isEulerCauchySolOn_iff_hasDerivAt_mul {I : Set ℝ} (hI_ne : ∀ r ∈ I, r ≠ 0)
    {μ : ℝ} {h : ℝ → ℝ} :
    IsEulerCauchySolOn I μ h ↔
      ∀ r ∈ I, HasDerivAt h (deriv h r) r ∧
        HasDerivAt (fun s ↦ s * deriv h s) (μ * h r / r) r := by
  constructor
  · intro hh r hr
    have hr0 := hI_ne r hr
    refine ⟨(hh r hr).1, ((hasDerivAt_id r).mul (hh r hr).2).congr_deriv ?_⟩
    simp only [id, one_mul]; field_simp [hr0]; ring
  · intro hh r hr
    have hr0 := hI_ne r hr
    have hev : deriv h =ᶠ[𝓝 r] fun s ↦ (s * deriv h s) / s := by
      filter_upwards [eventually_ne_nhds hr0] with s hs
      exact (mul_div_cancel_left₀ (deriv h s) hs).symm
    refine ⟨(hh r hr).1,
      (((hh r hr).2.div (hasDerivAt_id r) hr0).congr_of_eventuallyEq hev).congr_deriv ?_⟩
    simp only [id]; field_simp [hr0]

/-- Canonical fundamental mode for the Euler–Cauchy equation `(r h')' = μ h / r` on `(0, ∞)`:
`M r^√μ + N r^(-√μ)` (`μ > 0`), `M + N log r` (`μ = 0`),
`M cos(√(-μ) log r) + N sin(√(-μ) log r)` (`μ < 0`). -/
noncomputable def eulerCauchyMode (μ M N r : ℝ) : ℝ :=
  if 0 < μ then M * r ^ Real.sqrt μ + N * r ^ (-Real.sqrt μ)
  else if μ < 0 then
    M * Real.cos (Real.sqrt (-μ) * Real.log r) + N * Real.sin (Real.sqrt (-μ) * Real.log r)
  else M + N * Real.log r

theorem eulerCauchyMode_def (μ M N r : ℝ) :
    eulerCauchyMode μ M N r =
      if 0 < μ then M * r ^ Real.sqrt μ + N * r ^ (-Real.sqrt μ)
      else if μ < 0 then
        M * Real.cos (Real.sqrt (-μ) * Real.log r) + N * Real.sin (Real.sqrt (-μ) * Real.log r)
      else M + N * Real.log r := by rfl

@[simp, grind =]
theorem eulerCauchyMode_of_pos {μ : ℝ} (hμ : 0 < μ) (M N r : ℝ) :
    eulerCauchyMode μ M N r = M * r ^ Real.sqrt μ + N * r ^ (-Real.sqrt μ) := by
  simp [eulerCauchyMode, hμ]

@[simp, grind =]
theorem eulerCauchyMode_of_neg {μ : ℝ} (hμ : μ < 0) (M N r : ℝ) :
    eulerCauchyMode μ M N r =
      M * Real.cos (Real.sqrt (-μ) * Real.log r) +
        N * Real.sin (Real.sqrt (-μ) * Real.log r) := by
  have hnp : ¬ (0 < μ) := by linarith
  simp [eulerCauchyMode, hnp, hμ]

@[simp, grind =]
theorem eulerCauchyMode_zero_param (M N r : ℝ) :
    eulerCauchyMode 0 M N r = M + N * Real.log r := by
  simp [eulerCauchyMode]

@[simp]
theorem eulerCauchyMode_zero_coeffs (μ r : ℝ) : eulerCauchyMode μ 0 0 r = 0 := by
  rcases lt_trichotomy μ 0 with h | rfl | h
  · simp [h]
  · simp
  · simp [h]

/-- Logarithmic chart dictionary: composing `PaperLib.PDE.eulerCauchyMode` with `Real.exp` yields a
`PaperLib.PDE.constCoeffMode` with explicitly transformed coefficients. -/
theorem eulerCauchyMode_exp (μ M N s : ℝ) :
    eulerCauchyMode μ M N (Real.exp s) =
      if 0 < μ then constCoeffMode μ (M + N) (M - N) s
      else constCoeffMode μ M N s := by
  rcases lt_trichotomy μ 0 with hμ | rfl | hμ
  · have hnp : ¬ (0 < μ) := by linarith
    simp [hnp, hμ, Real.log_exp]
  · simp [Real.log_exp]
  · simp only [hμ, ↓reduceIte, eulerCauchyMode_of_pos hμ]
    rw [Real.rpow_def_of_pos (Real.exp_pos s), Real.rpow_def_of_pos (Real.exp_pos s),
      Real.log_exp, mul_comm s (Real.sqrt μ), mul_neg, mul_comm s (Real.sqrt μ)]
    exact exp_add_exp_eq_constCoeffMode hμ M N s

/-- Inverse logarithmic chart dictionary: on `r > 0`, `constCoeffMode μ A B (log r)` equals an
`eulerCauchyMode` at `r`. -/
theorem constCoeffMode_log {μ A B r : ℝ} (hr : 0 < r) :
    constCoeffMode μ A B (Real.log r) =
      if 0 < μ then eulerCauchyMode μ ((A + B) / 2) ((A - B) / 2) r
      else eulerCauchyMode μ A B r := by
  rcases lt_trichotomy μ 0 with hμ | rfl | hμ
  · have hnp : ¬ (0 < μ) := by linarith
    simp [hnp, hμ]
  · simp
  · simp only [hμ, ↓reduceIte, eulerCauchyMode_of_pos hμ]
    rw [constCoeffMode_of_pos_eq_exp hμ, Real.rpow_def_of_pos hr, Real.rpow_def_of_pos hr]
    rw [show Real.sqrt μ * Real.log r = Real.log r * Real.sqrt μ by ring,
      show -(Real.log r * Real.sqrt μ) = Real.log r * -Real.sqrt μ by ring]

/-- For any subset `I ⊆ (0, ∞)`, `Real.exp ⁻¹' I = Real.log '' I`. -/
theorem exp_preimage_eq_log_image {I : Set ℝ} (hI_pos : ∀ r ∈ I, 0 < r) :
    Real.exp ⁻¹' I = Real.log '' I := by
  ext s
  refine ⟨fun hs ↦ ⟨Real.exp s, hs, Real.log_exp s⟩, fun ⟨r, hr, hsr⟩ ↦ ?_⟩
  subst hsr; simp only [Set.mem_preimage, Real.exp_log (hI_pos r hr)]; exact hr

/-- **Logarithmic chart equivalence** between the Euler–Cauchy ODE `(r h')' = μ h / r` on an open
set `I ⊆ (0, ∞)` and `v'' = μ v` on `Real.exp ⁻¹' I` (`= log '' I`) for `v s = h (exp s)`. -/
theorem isEulerCauchySolOn_iff_isConstCoeffSecondOrderSolOn_log {I : Set ℝ}
    (hI : IsOpen I) (hI_pos : ∀ r ∈ I, 0 < r) {μ : ℝ} {h : ℝ → ℝ} :
    IsEulerCauchySolOn I μ h ↔
      IsConstCoeffSecondOrderSolOn (Real.exp ⁻¹' I) μ (fun s ↦ h (Real.exp s)) := by
  rw [isEulerCauchySolOn_iff_hasDerivAt_mul (fun r hr ↦ (hI_pos r hr).ne')]
  have hI_exp_open : IsOpen (Real.exp ⁻¹' I) := hI.preimage Real.continuous_exp
  constructor
  · intro hh s hs
    have hcomp : ∀ t ∈ Real.exp ⁻¹' I,
        HasDerivAt (fun u ↦ h (Real.exp u)) (Real.exp t * deriv h (Real.exp t)) t := fun t ht ↦
      ((hh (Real.exp t) ht).1.comp t (Real.hasDerivAt_exp t)).congr_deriv (by ring)
    have hderiv_ev : deriv (fun u ↦ h (Real.exp u)) =ᶠ[𝓝 s]
        fun t ↦ Real.exp t * deriv h (Real.exp t) := by
      filter_upwards [hI_exp_open.mem_nhds hs] with t ht; exact (hcomp t ht).deriv
    refine ⟨by rw [(hcomp s hs).deriv]; exact hcomp s hs, ?_⟩
    have hmul := ((hh (Real.exp s) hs).2.comp s (Real.hasDerivAt_exp s)).congr_of_eventuallyEq
      hderiv_ev
    refine hmul.congr_deriv ?_
    have hexp_ne : Real.exp s ≠ 0 := (Real.exp_pos s).ne'
    field_simp [hexp_ne]
  · intro hv r hr
    have hr_pos := hI_pos r hr
    have hs : Real.log r ∈ Real.exp ⁻¹' I := by
      simp only [Set.mem_preimage, Real.exp_log hr_pos]; exact hr
    have hcomp_at : ∀ x ∈ I,
        HasDerivAt h (deriv (fun u ↦ h (Real.exp u)) (Real.log x) / x) x := fun x hx ↦ by
      have hx_pos := hI_pos x hx
      have hxs : Real.log x ∈ Real.exp ⁻¹' I := by
        simp only [Set.mem_preimage, Real.exp_log hx_pos]; exact hx
      have heq_x : h =ᶠ[𝓝 x] fun u ↦ h (Real.exp (Real.log u)) := by
        filter_upwards [Ioi_mem_nhds hx_pos] with u hu; rw [Real.exp_log hu]
      exact (((hv (Real.log x) hxs).1.comp x
        (Real.hasDerivAt_log hx_pos.ne')).congr_of_eventuallyEq heq_x).congr_deriv (by ring)
    have hprod_ev : (fun x ↦ x * deriv h x) =ᶠ[𝓝 r]
        fun x ↦ deriv (fun u ↦ h (Real.exp u)) (Real.log x) := by
      filter_upwards [hI.mem_nhds hr] with x hx
      rw [(hcomp_at x hx).deriv, mul_div_cancel₀ _ (hI_pos x hx).ne']
    refine ⟨by rw [(hcomp_at r hr).deriv]; exact hcomp_at r hr, ?_⟩
    refine (((hv (Real.log r) hs).2.comp r
      (Real.hasDerivAt_log hr_pos.ne')).congr_of_eventuallyEq hprod_ev).congr_deriv ?_
    dsimp only; rw [Real.exp_log hr_pos]; ring

/-- Every `PaperLib.PDE.eulerCauchyMode μ M N` solves the Euler–Cauchy ODE on any open set `I ⊆ (0,
∞)`. -/
theorem isEulerCauchySolOn_eulerCauchyMode {I : Set ℝ} (hI : IsOpen I)
    (hI_pos : ∀ r ∈ I, 0 < r) (μ M N : ℝ) :
    IsEulerCauchySolOn I μ (eulerCauchyMode μ M N) := by
  rw [isEulerCauchySolOn_iff_isConstCoeffSecondOrderSolOn_log hI hI_pos]
  have hfn : (fun s ↦ eulerCauchyMode μ M N (Real.exp s)) =
      if 0 < μ then constCoeffMode μ (M + N) (M - N) else constCoeffMode μ M N :=
    funext fun s ↦ by rw [eulerCauchyMode_exp]; split_ifs <;> rfl
  rw [hfn]; split_ifs <;> exact isConstCoeffSecondOrderSolOn_constCoeffMode _ _ _ _

/-- **Cauchy uniqueness for the Euler–Cauchy ODE** on any open convex set `I ⊆ (0, ∞)`. -/
theorem eqOn_of_isEulerCauchySolOn {I : Set ℝ} (hI : IsOpen I) (hI_conv : Convex ℝ I)
    (hI_pos : ∀ r ∈ I, 0 < r) {μ : ℝ} {h₁ h₂ : ℝ → ℝ}
    (hh₁ : IsEulerCauchySolOn I μ h₁) (hh₂ : IsEulerCauchySolOn I μ h₂)
    {r₀ : ℝ} (hr₀ : r₀ ∈ I) (h0 : h₁ r₀ = h₂ r₀) (h1 : deriv h₁ r₀ = deriv h₂ r₀) :
    ∀ r ∈ I, h₁ r = h₂ r ∧ deriv h₁ r = deriv h₂ r := by
  have hconv_exp : Convex ℝ (Real.exp ⁻¹' I) :=
    (hI_conv.ordConnected.preimage_mono Real.exp_strictMono.monotone).convex
  have hv₁ := (isEulerCauchySolOn_iff_isConstCoeffSecondOrderSolOn_log hI hI_pos).mp hh₁
  have hv₂ := (isEulerCauchySolOn_iff_isConstCoeffSecondOrderSolOn_log hI hI_pos).mp hh₂
  have hd_eq : ∀ {h : ℝ → ℝ}, IsEulerCauchySolOn I μ h → ∀ r ∈ I,
      deriv (fun s ↦ h (Real.exp s)) (Real.log r) = r * deriv h r := fun {h} hh r hr ↦ by
    have hlog := Real.exp_log (hI_pos r hr)
    have hh' : HasDerivAt h (deriv h r) (Real.exp (Real.log r)) := by
      rw [hlog]; exact (hh r hr).1
    have hd := hh'.comp (Real.log r) (Real.hasDerivAt_exp (Real.log r))
    rw [show (h ∘ Real.exp) = fun s ↦ h (Real.exp s) from rfl] at hd
    rw [hd.deriv, hlog, mul_comm]
  have hs₀ : Real.log r₀ ∈ Real.exp ⁻¹' I := by
    simp only [Set.mem_preimage, Real.exp_log (hI_pos r₀ hr₀)]; exact hr₀
  intro r hr
  have hs : Real.log r ∈ Real.exp ⁻¹' I := by
    simp only [Set.mem_preimage, Real.exp_log (hI_pos r hr)]; exact hr
  have hall := eqOn_of_isConstCoeffSecondOrderSolOn hconv_exp hv₁ hv₂ hs₀
    (by simp only [Real.exp_log (hI_pos r₀ hr₀), h0])
    (by rw [hd_eq hh₁ r₀ hr₀, hd_eq hh₂ r₀ hr₀, h1]) (Real.log r) hs
  refine ⟨by simpa only [Real.exp_log (hI_pos r hr)] using hall.1, ?_⟩
  have h2 := hall.2
  rw [hd_eq hh₁ r hr, hd_eq hh₂ r hr] at h2
  exact mul_left_cancel₀ (hI_pos r hr).ne' h2

/-- **Complete classification of the Euler–Cauchy ODE** `(r h')' = μ h / r` on any open convex
set `I ⊆ (0, ∞)`. -/
theorem isEulerCauchySolOn_iff_exists_eulerCauchyMode {I : Set ℝ}
    (hI : IsOpen I) (hI_conv : Convex ℝ I) (hI_pos : ∀ r ∈ I, 0 < r)
    {μ : ℝ} {h : ℝ → ℝ} :
    IsEulerCauchySolOn I μ h ↔
      ∃ M N : ℝ, ∀ r ∈ I, h r = eulerCauchyMode μ M N r := by
  have hopen_exp : IsOpen (Real.exp ⁻¹' I) := hI.preimage Real.continuous_exp
  have hconv_exp : Convex ℝ (Real.exp ⁻¹' I) :=
    (hI_conv.ordConnected.preimage_mono Real.exp_strictMono.monotone).convex
  rw [isEulerCauchySolOn_iff_isConstCoeffSecondOrderSolOn_log hI hI_pos,
    isConstCoeffSecondOrderSolOn_iff_exists_mode hopen_exp hconv_exp]
  constructor
  · rintro ⟨A, B, hAB⟩
    have hmem : ∀ r ∈ I, Real.log r ∈ Real.exp ⁻¹' I := fun r hr ↦ by
      simp only [Set.mem_preimage, Real.exp_log (hI_pos r hr)]; exact hr
    by_cases hμ : 0 < μ
    · refine ⟨(A + B) / 2, (A - B) / 2, fun r hr ↦ ?_⟩
      have hval := hAB (Real.log r) (hmem r hr)
      rw [Real.exp_log (hI_pos r hr), constCoeffMode_log (hI_pos r hr)] at hval
      simpa [hμ] using hval
    · refine ⟨A, B, fun r hr ↦ ?_⟩
      have hval := hAB (Real.log r) (hmem r hr)
      rw [Real.exp_log (hI_pos r hr), constCoeffMode_log (hI_pos r hr)] at hval
      simpa [hμ] using hval
  · rintro ⟨M, N, hMN⟩
    by_cases hμ : 0 < μ
    · exact ⟨M + N, M - N, fun s hs ↦ by rw [hMN (Real.exp s) hs, eulerCauchyMode_exp]; simp [hμ]⟩
    · exact ⟨M, N, fun s hs ↦ by rw [hMN (Real.exp s) hs, eulerCauchyMode_exp]; simp [hμ]⟩

/-- **Unique-mode classification of the Euler–Cauchy ODE** on any nonempty open convex set
`I ⊆ (0, ∞)`. -/
theorem isEulerCauchySolOn_iff_existsUnique_eulerCauchyMode {I : Set ℝ}
    (hI : IsOpen I) (hI_conv : Convex ℝ I) (hI_ne : I.Nonempty) (hI_pos : ∀ r ∈ I, 0 < r)
    {μ : ℝ} {h : ℝ → ℝ} :
    IsEulerCauchySolOn I μ h ↔
      ∃! p : ℝ × ℝ, ∀ r ∈ I, h r = eulerCauchyMode μ p.1 p.2 r := by
  rw [isEulerCauchySolOn_iff_exists_eulerCauchyMode hI hI_conv hI_pos]
  constructor
  · rintro ⟨M, N, hMN⟩
    refine ⟨(M, N), hMN, fun ⟨M', N'⟩ hMN' ↦ ?_⟩
    obtain ⟨r₀, hr₀⟩ := hI_ne
    have hopen_exp : IsOpen (Real.exp ⁻¹' I) := hI.preimage Real.continuous_exp
    have hne_exp : (Real.exp ⁻¹' I).Nonempty :=
      ⟨Real.log r₀, by simp only [Set.mem_preimage, Real.exp_log (hI_pos r₀ hr₀)]; exact hr₀⟩
    by_cases hμ : 0 < μ
    · have hc := constCoeffMode_eq_of_eqOn hopen_exp hne_exp (μ := μ)
        (M₁ := M' + N') (N₁ := M' - N') (M₂ := M + N) (N₂ := M - N) fun s hs ↦ by
          have heq := (hMN' (Real.exp s) hs).symm.trans (hMN (Real.exp s) hs)
          rw [eulerCauchyMode_exp, eulerCauchyMode_exp] at heq
          simp only [hμ, ↓reduceIte] at heq
          exact heq
      exact Prod.ext (by linarith) (by linarith)
    · have hc := constCoeffMode_eq_of_eqOn hopen_exp hne_exp (μ := μ)
        (M₁ := M') (N₁ := N') (M₂ := M) (N₂ := N) fun s hs ↦ by
          have heq := (hMN' (Real.exp s) hs).symm.trans (hMN (Real.exp s) hs)
          rw [eulerCauchyMode_exp, eulerCauchyMode_exp] at heq
          simp only [hμ, ↓reduceIte] at heq
          exact heq
      exact Prod.ext hc.1 hc.2
  · rintro ⟨⟨M, N⟩, hMN, _⟩; exact ⟨M, N, hMN⟩

/-- Positive and negative witnesses for `PaperLib.PDE.IsEulerCauchySolOn` on any nonempty open set
`I ⊆ (0, ∞)` and any parameter `μ : ℝ`. -/
private theorem exists_isEulerCauchySolOn_witnesses {I : Set ℝ} (hI : IsOpen I)
    (hI_ne : I.Nonempty) (hI_pos : ∀ r ∈ I, 0 < r) (μ : ℝ) :
    (∃ h : ℝ → ℝ, (∃ r ∈ I, h r ≠ 0) ∧ IsEulerCauchySolOn I μ h) ∧
      (∃ g : ℝ → ℝ, ¬ IsEulerCauchySolOn I μ g) := by
  rcases hI_ne with ⟨r₀, hr₀⟩; have hr₀_pos := hI_pos r₀ hr₀
  obtain ⟨A, B, hval, _⟩ := exists_constCoeffMode_matching_initial μ (Real.log r₀) 1 0
  have hpos : ∃ h : ℝ → ℝ, (∃ r ∈ I, h r ≠ 0) ∧ IsEulerCauchySolOn I μ h := by
    by_cases hμ : 0 < μ
    · refine ⟨eulerCauchyMode μ ((A + B) / 2) ((A - B) / 2), ⟨r₀, hr₀, ?_⟩,
        isEulerCauchySolOn_eulerCauchyMode hI hI_pos μ _ _⟩
      have := constCoeffMode_log (μ := μ) (A := A) (B := B) hr₀_pos
      simp only [hμ, ↓reduceIte] at this; rw [← this, hval]; norm_num
    · refine ⟨eulerCauchyMode μ A B, ⟨r₀, hr₀, ?_⟩,
        isEulerCauchySolOn_eulerCauchyMode hI hI_pos μ A B⟩
      have := constCoeffMode_log (μ := μ) (A := A) (B := B) hr₀_pos
      simp only [hμ, ↓reduceIte] at this; rw [← this, hval]; norm_num
  refine ⟨hpos, ?_⟩
  by_cases hμ : μ = 0
  · refine ⟨fun r ↦ r, fun h ↦ ?_⟩
    have hmul := ((isEulerCauchySolOn_iff_hasDerivAt_mul
      (fun r hr ↦ (hI_pos r hr).ne')).mp h r₀ hr₀).2.deriv
    have hder : deriv (fun r : ℝ ↦ r) = fun _ ↦ 1 := funext fun r ↦ (hasDerivAt_id r).deriv
    simp only [hder, mul_one, hμ, zero_mul, zero_div] at hmul
    norm_num at hmul
  · refine ⟨fun _ ↦ 1, fun h ↦ ?_⟩
    have hmul := ((isEulerCauchySolOn_iff_hasDerivAt_mul
      (fun r hr ↦ (hI_pos r hr).ne')).mp h r₀ hr₀).2.deriv
    simp only [deriv_const, mul_zero, mul_one] at hmul
    exact hμ ((div_eq_zero_iff.mp hmul.symm).resolve_right hr₀_pos.ne')

end EulerCauchyODE

/-! ### 4. Periodic circle Laplacian energy, non-positivity, and extremum tests -/

section PeriodicSemilinearODE

private lemma periodic_deriv {w : ℝ → ℝ} {T : ℝ} (hper : Function.Periodic w T)
    (hd : ∀ θ, HasDerivAt w (deriv w θ) θ) : Function.Periodic (deriv w) T := fun θ ↦ by
  have hcomp : HasDerivAt (fun t ↦ w (t + T)) (deriv w (θ + T)) θ := by
    have h := (hd (θ + T)).comp θ ((hasDerivAt_id θ).add_const T)
    simpa only [Function.comp_def, id, mul_one] using h
  rw [show (fun t ↦ w (t + T)) = w from funext hper] at hcomp
  exact hcomp.unique (hd θ)

private lemma mul_signedPow_eq_abs_rpow {q x : ℝ} (hq : -1 < q) :
    x * (x * |x| ^ (q - 1)) = |x| ^ (q + 1) := by
  by_cases h0 : x = 0
  · subst h0; simp [Real.zero_rpow (show q + 1 ≠ 0 by linarith)]
  · have hpos : 0 < |x| := abs_pos.mpr h0
    calc x * (x * |x| ^ (q - 1)) = |x| ^ (2 : ℕ) * |x| ^ (q - 1) := by rw [sq_abs]; ring
      _ = |x| ^ (2 : ℝ) * |x| ^ (q - 1) := by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      _ = |x| ^ (2 + (q - 1)) := (Real.rpow_add hpos 2 (q - 1)).symm
      _ = |x| ^ (q + 1) := by congr 1; ring

private lemma exists_shift_mem_Icc {T : ℝ} (hT : 0 < T) (θ : ℝ) :
    ∃ k : ℤ, θ - k * T ∈ Icc 0 T := by
  refine ⟨Int.floor (θ / T), ?_, ?_⟩
  · have := mul_le_mul_of_nonneg_right (Int.floor_le (θ / T)) hT.le
    rw [div_mul_cancel₀ _ hT.ne'] at this; linarith
  · have := mul_lt_mul_of_pos_right (Int.lt_floor_add_one (θ / T)) hT
    rw [div_mul_cancel₀ _ hT.ne'] at this; linarith

private lemma periodic_eq_zero_of_integral_eq_zero {w φ : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hper : Function.Periodic w T) (hφ_cont : Continuous φ) (hφ_nn : ∀ t, 0 ≤ φ t)
    (hφ_pos : ∀ t, w t ≠ 0 → 0 < φ t) (hint : ∫ t in (0 : ℝ)..T, φ t = 0) :
    ∀ θ : ℝ, w θ = 0 := fun θ ↦ by
  obtain ⟨k, hk⟩ := exists_shift_mem_Icc hT θ
  rw [← hper.sub_int_mul_eq k]
  by_contra hne
  exact (intervalIntegral.integral_pos hT hφ_cont.continuousOn (fun t _ ↦ hφ_nn t)
    ⟨θ - k * T, hk, hφ_pos _ hne⟩).ne' hint

/-- **Periodic integration-by-parts energy identity**: for a `T`-periodic `C²` function `w : ℝ → ℝ`
with `w'' = g` everywhere and `w * g` interval-integrable on `[0, T]`,
`∫ θ in 0..T, (deriv w θ) ^ 2 + ∫ θ in 0..T, w θ * g θ = 0`. -/
theorem periodic_ibp_energy_eq {w g : ℝ → ℝ} {T : ℝ} (hper : Function.Periodic w T)
    (hw : ∀ θ, HasDerivAt w (deriv w θ) θ) (hw' : ∀ θ, HasDerivAt (deriv w) (g θ) θ)
    (hint : IntervalIntegrable (fun θ ↦ w θ * g θ) volume 0 T) :
    (∫ θ in (0 : ℝ)..T, (deriv w θ) ^ 2) + (∫ θ in (0 : ℝ)..T, w θ * g θ) = 0 := by
  have hint_sq : IntervalIntegrable (fun θ ↦ (deriv w θ) ^ 2) volume 0 T :=
    ((continuous_iff_continuousAt.mpr fun θ ↦ (hw' θ).continuousAt).pow 2).intervalIntegrable 0 T
  have hd_prod : ∀ θ ∈ Set.uIcc 0 T,
      HasDerivAt (fun t ↦ w t * deriv w t) ((deriv w θ) ^ 2 + w θ * g θ) θ := fun θ _ ↦
    ((hw θ).mul (hw' θ)).congr_deriv (by ring)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd_prod (hint_sq.add hint)
  have h1 : w T = w 0 := by simpa using hper 0
  have h2 : deriv w T = deriv w 0 := by simpa using periodic_deriv hper hw 0
  rw [intervalIntegral.integral_add hint_sq hint, h1, h2, sub_self] at hftc
  exact hftc

/-- **Semilinear periodic energy identity**: for a `T`-periodic `C²` solution of
`w''(θ) + μ w(θ) = ε w(θ) |w(θ)|^{q-1}` with `q > -1`,
`∫ θ in 0..T, (w' θ) ^ 2 = μ * ∫ θ in 0..T, (w θ) ^ 2 - ε * ∫ θ in 0..T, |w θ| ^ (q + 1)`. -/
theorem periodic_semilinear_energy_eq {w : ℝ → ℝ} {T ε q μ : ℝ} (hq : -1 < q)
    (hper : Function.Periodic w T) (hw : ∀ θ, HasDerivAt w (deriv w θ) θ)
    (hw' : ∀ θ, HasDerivAt (deriv w) (-μ * w θ + ε * (w θ * |w θ| ^ (q - 1))) θ) :
    (∫ θ in (0 : ℝ)..T, (deriv w θ) ^ 2) =
      μ * (∫ θ in (0 : ℝ)..T, (w θ) ^ 2) - ε * (∫ θ in (0 : ℝ)..T, |w θ| ^ (q + 1)) := by
  have hcont_w : Continuous w := continuous_iff_continuousAt.mpr fun θ ↦ (hw θ).continuousAt
  have hwg_eq : (fun θ ↦ w θ * (-μ * w θ + ε * (w θ * |w θ| ^ (q - 1)))) =
      fun θ ↦ -μ * (w θ) ^ 2 + ε * |w θ| ^ (q + 1) := funext fun θ ↦ by
    linear_combination ε * mul_signedPow_eq_abs_rpow (x := w θ) hq
  have hint_sq : IntervalIntegrable (fun θ ↦ (w θ) ^ 2) volume 0 T :=
    (hcont_w.pow 2).intervalIntegrable 0 T
  have hint_pow : IntervalIntegrable (fun θ ↦ |w θ| ^ (q + 1)) volume 0 T :=
    (hcont_w.abs.rpow_const fun _ ↦ Or.inr (by linarith)).intervalIntegrable 0 T
  have hibp := periodic_ibp_energy_eq hper hw hw'
    (by rw [hwg_eq]; exact (hint_sq.const_mul (-μ)).add (hint_pow.const_mul ε))
  rw [hwg_eq, intervalIntegral.integral_add (hint_sq.const_mul (-μ)) (hint_pow.const_mul ε),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hibp
  linarith

/-- **Non-positivity vanishing lemma**: any `T`-periodic (`T > 0`) `C²` solution of
`w'' + μ w = ε w |w|^{q-1}` with `q > -1`, `ε > 0`, and `μ ≤ 0` vanishes identically on `ℝ`. -/
theorem eq_zero_of_periodic_semilinear_of_nonpos {w : ℝ → ℝ} {T ε q μ : ℝ}
    (hT : 0 < T) (hq : -1 < q) (hε : 0 < ε) (hμ : μ ≤ 0) (hper : Function.Periodic w T)
    (hw : ∀ θ, HasDerivAt w (deriv w θ) θ)
    (hw' : ∀ θ, HasDerivAt (deriv w) (-μ * w θ + ε * (w θ * |w θ| ^ (q - 1))) θ) :
    ∀ θ : ℝ, w θ = 0 := by
  have he := periodic_semilinear_energy_eq hq hper hw hw'
  have hcont_w : Continuous w := continuous_iff_continuousAt.mpr fun θ ↦ (hw θ).continuousAt
  have h1 : 0 ≤ ∫ θ in (0 : ℝ)..T, (deriv w θ) ^ 2 :=
    intervalIntegral.integral_nonneg hT.le fun θ _ ↦ sq_nonneg (deriv w θ)
  have h2 : 0 ≤ ∫ θ in (0 : ℝ)..T, (w θ) ^ 2 :=
    intervalIntegral.integral_nonneg hT.le fun θ _ ↦ sq_nonneg (w θ)
  have h3 : 0 ≤ ∫ θ in (0 : ℝ)..T, |w θ| ^ (q + 1) :=
    intervalIntegral.integral_nonneg hT.le fun θ _ ↦
      Real.rpow_nonneg (abs_nonneg (w θ)) (q + 1)
  exact periodic_eq_zero_of_integral_eq_zero (φ := fun t ↦ |w t| ^ (q + 1)) hT hper
    (hcont_w.abs.rpow_const fun _ ↦ Or.inr (by linarith))
    (fun t ↦ Real.rpow_nonneg (abs_nonneg (w t)) (q + 1))
    (fun t ht ↦ Real.rpow_pos_of_pos (abs_pos.mpr ht) (q + 1)) (by nlinarith)

/-- **Strictly negative eigenvalue vanishing lemma**: any `T`-periodic (`T > 0`) `C²` solution of
`w'' + μ w = ε w |w|^{q-1}` with `q > -1`, `ε ≥ 0`, and `μ < 0` vanishes identically on `ℝ`. -/
theorem eq_zero_of_periodic_semilinear_of_neg {w : ℝ → ℝ} {T ε q μ : ℝ}
    (hT : 0 < T) (hq : -1 < q) (hε : 0 ≤ ε) (hμ : μ < 0) (hper : Function.Periodic w T)
    (hw : ∀ θ, HasDerivAt w (deriv w θ) θ)
    (hw' : ∀ θ, HasDerivAt (deriv w) (-μ * w θ + ε * (w θ * |w θ| ^ (q - 1))) θ) :
    ∀ θ : ℝ, w θ = 0 := by
  have he := periodic_semilinear_energy_eq hq hper hw hw'
  have hcont_w : Continuous w := continuous_iff_continuousAt.mpr fun θ ↦ (hw θ).continuousAt
  have h1 : 0 ≤ ∫ θ in (0 : ℝ)..T, (deriv w θ) ^ 2 :=
    intervalIntegral.integral_nonneg hT.le fun θ _ ↦ sq_nonneg (deriv w θ)
  have h2 : 0 ≤ ∫ θ in (0 : ℝ)..T, (w θ) ^ 2 :=
    intervalIntegral.integral_nonneg hT.le fun θ _ ↦ sq_nonneg (w θ)
  have h3 : 0 ≤ ∫ θ in (0 : ℝ)..T, |w θ| ^ (q + 1) :=
    intervalIntegral.integral_nonneg hT.le fun θ _ ↦
      Real.rpow_nonneg (abs_nonneg (w θ)) (q + 1)
  exact periodic_eq_zero_of_integral_eq_zero (φ := fun t ↦ (w t) ^ 2) hT hper
    (hcont_w.pow 2) (fun t ↦ sq_nonneg (w t)) (fun t ht ↦ sq_pos_of_ne_zero ht) (by nlinarith)

/-- Any continuous `T`-periodic (`T > 0`) function `w : ℝ → ℝ` attains both a global maximum and a
global minimum on `[0, T]`. -/
theorem exists_global_max_min_of_periodic {w : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hper : Function.Periodic w T) (hw : Continuous w) :
    (∃ θ_max ∈ Icc 0 T, IsMaxOn w Set.univ θ_max) ∧
      (∃ θ_min ∈ Icc 0 T, IsMinOn w Set.univ θ_min) := by
  have hne : (Icc (0 : ℝ) T).Nonempty := ⟨0, le_rfl, hT.le⟩
  obtain ⟨θ_max, hmax_mem, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hw.continuousOn
  obtain ⟨θ_min, hmin_mem, hmin⟩ := isCompact_Icc.exists_isMinOn hne hw.continuousOn
  refine ⟨⟨θ_max, hmax_mem, fun θ _ ↦ ?_⟩, ⟨θ_min, hmin_mem, fun θ _ ↦ ?_⟩⟩
  · obtain ⟨k, hk⟩ := exists_shift_mem_Icc hT θ
    change w θ ≤ w θ_max; rw [← hper.sub_int_mul_eq (x := θ) k]; exact hmax hk
  · obtain ⟨k, hk⟩ := exists_shift_mem_Icc hT θ
    change w θ_min ≤ w θ; rw [← hper.sub_int_mul_eq (x := θ) k]; exact hmin hk

/-- **Second-derivative test at a local maximum**: if `w` is differentiable on a neighborhood of
`θ₀`, `deriv w` has derivative `d₂` at `θ₀`, and `w` has a local maximum at `θ₀`, then `d₂ ≤ 0`. -/
theorem deriv_second_nonpos_of_isLocalMax {w : ℝ → ℝ} {θ₀ d₂ : ℝ}
    (hmax : IsLocalMax w θ₀) (hw : ∀ᶠ θ in 𝓝 θ₀, HasDerivAt w (deriv w θ) θ)
    (hw' : HasDerivAt (deriv w) d₂ θ₀) : d₂ ≤ 0 := by
  have hd0 : deriv w θ₀ = 0 := hmax.deriv_eq_zero
  by_contra hgt; push Not at hgt
  have hpos_slope : ∀ᶠ θ in 𝓝[≠] θ₀, 0 < slope (deriv w) θ₀ θ :=
    (hasDerivAt_iff_tendsto_slope.mp hw').eventually (Ioi_mem_nhds hgt)
  have hpos_right : ∀ᶠ θ in 𝓝 θ₀, θ ∈ Ioi θ₀ → 0 < deriv w θ := by
    rw [← eventually_nhdsWithin_iff]
    filter_upwards [nhdsWithin_mono θ₀ (s := Ioi θ₀) (t := {θ₀}ᶜ) (fun _ hx ↦ ne_of_gt hx)
      hpos_slope, self_mem_nhdsWithin] with θ hθ hgt'
    rwa [slope_def_field, hd0, sub_zero, div_pos_iff_of_pos_right (sub_pos.mpr hgt')] at hθ
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.eventually_nhds_iff.mp ((hmax.and hw).and hpos_right)
  let θ₁ : ℝ := θ₀ + δ / 2
  have hlt : θ₀ < θ₁ := by dsimp [θ₁]; linarith
  have hdist : ∀ t ∈ Icc θ₀ θ₁, dist t θ₀ < δ := fun t ht ↦ by
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
    dsimp [θ₁] at ht; linarith [ht.2]
  obtain ⟨c, hc, hce⟩ := exists_deriv_eq_slope w hlt
    (fun t ht ↦ (hball (hdist t ht)).1.2.continuousAt.continuousWithinAt)
    (fun t ht ↦
      (hball (hdist t (Ioo_subset_Icc_self ht))).1.2.differentiableAt.differentiableWithinAt)
  have hc_pos : 0 < deriv w c := (hball (hdist c (Ioo_subset_Icc_self hc))).2 hc.1
  have hw1 : w θ₁ ≤ w θ₀ := (hball (hdist θ₁ ⟨hlt.le, le_rfl⟩)).1.1
  linarith [div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hw1) (sub_pos.mpr hlt).le]

/-- **Second-derivative test at a local minimum**: if `w` is differentiable on a neighborhood of
`θ₀`, `deriv w` has derivative `d₂` at `θ₀`, and `w` has a local minimum at `θ₀`, then `0 ≤ d₂`. -/
theorem deriv_second_nonneg_of_isLocalMin {w : ℝ → ℝ} {θ₀ d₂ : ℝ}
    (hmin : IsLocalMin w θ₀) (hw : ∀ᶠ θ in 𝓝 θ₀, HasDerivAt w (deriv w θ) θ)
    (hw' : HasDerivAt (deriv w) d₂ θ₀) : 0 ≤ d₂ := by
  have hneg_deriv : ∀ᶠ θ in 𝓝 θ₀, deriv (fun t ↦ -w t) θ = -deriv w θ :=
    Eventually.of_forall fun _ ↦ deriv.fun_neg
  have hw_neg : ∀ᶠ θ in 𝓝 θ₀, HasDerivAt (fun t ↦ -w t) (deriv (fun t ↦ -w t) θ) θ := by
    filter_upwards [hw, hneg_deriv] with θ hθ hdn; rw [hdn]; exact hθ.neg
  linarith [deriv_second_nonpos_of_isLocalMax hmin.neg hw_neg
    (hw'.neg.congr_of_eventuallyEq hneg_deriv)]

/-- Critical-point inequality at a local maximum of `w'' + μ w = ε w |w|^{q-1}`. -/
theorem periodic_semilinear_max_bound {w : ℝ → ℝ} {ε q μ θ₀ : ℝ} (hmax : IsLocalMax w θ₀)
    (hw : ∀ θ, HasDerivAt w (deriv w θ) θ)
    (hw' : HasDerivAt (deriv w) (-μ * w θ₀ + ε * (w θ₀ * |w θ₀| ^ (q - 1))) θ₀) :
    deriv w θ₀ = 0 ∧ ε * (w θ₀ * |w θ₀| ^ (q - 1)) ≤ μ * w θ₀ :=
  ⟨hmax.deriv_eq_zero, by
    linarith [deriv_second_nonpos_of_isLocalMax hmax (Eventually.of_forall hw) hw']⟩

/-- Critical-point inequality at a local minimum of `w'' + μ w = ε w |w|^{q-1}`. -/
theorem periodic_semilinear_min_bound {w : ℝ → ℝ} {ε q μ θ₀ : ℝ} (hmin : IsLocalMin w θ₀)
    (hw : ∀ θ, HasDerivAt w (deriv w θ) θ)
    (hw' : HasDerivAt (deriv w) (-μ * w θ₀ + ε * (w θ₀ * |w θ₀| ^ (q - 1))) θ₀) :
    deriv w θ₀ = 0 ∧ μ * w θ₀ ≤ ε * (w θ₀ * |w θ₀| ^ (q - 1)) :=
  ⟨hmin.deriv_eq_zero, by
    linarith [deriv_second_nonneg_of_isLocalMin hmin (Eventually.of_forall hw) hw']⟩

/-- **Sign-changing / zero-existence criterion when `ε < 0` and `μ ≥ 0`**: any `T`-periodic
(`T > 0`) `C²` solution of `w'' + μ w = ε w |w|^{q-1}` attains `w θ_min ≤ 0 ≤ w θ_max` and hence
vanishes at some `θ₀ : ℝ`. -/
theorem exists_zero_of_periodic_semilinear_neg {w : ℝ → ℝ} {T ε q μ : ℝ}
    (hT : 0 < T) (hε : ε < 0) (hμ : 0 ≤ μ) (hper : Function.Periodic w T)
    (hw : ∀ θ, HasDerivAt w (deriv w θ) θ)
    (hw' : ∀ θ, HasDerivAt (deriv w) (-μ * w θ + ε * (w θ * |w θ| ^ (q - 1))) θ) :
    ∃ θ₀ : ℝ, w θ₀ = 0 := by
  have hcont : Continuous w := continuous_iff_continuousAt.mpr fun θ ↦ (hw θ).continuousAt
  obtain ⟨⟨θ_max, _, hmax⟩, ⟨θ_min, _, hmin⟩⟩ := exists_global_max_min_of_periodic hT hper hcont
  have hmax_ge : 0 ≤ w θ_max := by
    by_contra hlt; push Not at hlt
    have hbd := (periodic_semilinear_max_bound (hmax.isLocalMax Filter.univ_mem) hw (hw' θ_max)).2
    have h1 : ε * |w θ_max| ^ (q - 1) < 0 :=
      mul_neg_of_neg_of_pos hε (Real.rpow_pos_of_pos (abs_pos.mpr hlt.ne) _)
    have h2 : 0 < w θ_max * (ε * |w θ_max| ^ (q - 1) - μ) :=
      mul_pos_of_neg_of_neg hlt (by linarith)
    linarith
  have hmin_le : w θ_min ≤ 0 := by
    by_contra hgt; push Not at hgt
    have hbd := (periodic_semilinear_min_bound (hmin.isLocalMin Filter.univ_mem) hw (hw' θ_min)).2
    have h1 : 0 < w θ_min * |w θ_min| ^ (q - 1) :=
      mul_pos hgt (Real.rpow_pos_of_pos (abs_pos.mpr hgt.ne') _)
    have h2 : ε * (w θ_min * |w θ_min| ^ (q - 1)) < 0 := mul_neg_of_neg_of_pos hε h1
    linarith [mul_nonneg hμ hgt.le]
  rcases le_total θ_min θ_max with hle | hle
  · obtain ⟨θ₀, _, h0⟩ := intermediate_value_Icc hle hcont.continuousOn ⟨hmin_le, hmax_ge⟩
    exact ⟨θ₀, h0⟩
  · obtain ⟨θ₀, _, h0⟩ := intermediate_value_Icc' hle hcont.continuousOn ⟨hmin_le, hmax_ge⟩
    exact ⟨θ₀, h0⟩

/-- **Rigidity of positive periodic solutions in the superlinear focusing case (`ε > 0, q > 1`)**:
every strictly positive `T`-periodic (`T > 0`) `C²` solution of `w'' + μ w = ε w |w|^{q-1}` with
`ε > 0` and `1 < q` is constant (`w θ = (μ / ε) ^ (1 / (q - 1))` with `μ > 0`). -/
theorem eq_const_of_periodic_semilinear_pos_superlinear {w : ℝ → ℝ} {T ε q μ : ℝ}
    (hT : 0 < T) (hε : 0 < ε) (hq : 1 < q) (hper : Function.Periodic w T)
    (hpos : ∀ θ, 0 < w θ) (hw : ∀ θ, HasDerivAt w (deriv w θ) θ)
    (hw' : ∀ θ, HasDerivAt (deriv w) (-μ * w θ + ε * (w θ * |w θ| ^ (q - 1))) θ) :
    0 < μ ∧ ∀ θ : ℝ, w θ = (μ / ε) ^ (1 / (q - 1)) := by
  have hcont : Continuous w := continuous_iff_continuousAt.mpr fun θ ↦ (hw θ).continuousAt
  obtain ⟨⟨θ_max, _, hmax⟩, ⟨θ_min, _, hmin⟩⟩ := exists_global_max_min_of_periodic hT hper hcont
  have hp_max := hpos θ_max; have hp_min := hpos θ_min
  have hmax_bd := (periodic_semilinear_max_bound (hmax.isLocalMax Filter.univ_mem) hw (hw' θ_max)).2
  have hmin_bd := (periodic_semilinear_min_bound (hmin.isLocalMin Filter.univ_mem) hw (hw' θ_min)).2
  rw [abs_of_pos hp_max] at hmax_bd; rw [abs_of_pos hp_min] at hmin_bd
  have hle_max : ε * (w θ_max) ^ (q - 1) ≤ μ := by
    have hmul : (ε * (w θ_max) ^ (q - 1) - μ) * w θ_max ≤ 0 := by linarith
    linarith [nonpos_of_mul_nonpos_left hmul hp_max]
  have hge_min : μ ≤ ε * (w θ_min) ^ (q - 1) := by
    have hmul : (μ - ε * (w θ_min) ^ (q - 1)) * w θ_min ≤ 0 := by linarith
    linarith [nonpos_of_mul_nonpos_left hmul hp_min]
  have hq_pos : 0 < q - 1 := sub_pos.mpr hq
  have hμ_pos : 0 < μ := lt_of_lt_of_le (mul_pos hε (Real.rpow_pos_of_pos hp_max _)) hle_max
  have heq_ext : w θ_min = w θ_max := le_antisymm (hmin (Set.mem_univ θ_max))
    ((Real.rpow_le_rpow_iff hp_max.le hp_min.le hq_pos).mp (by nlinarith))
  have hpow_eq : (w θ_min) ^ (q - 1) = μ / ε := (eq_div_iff hε.ne').mpr (by
    rw [← heq_ext] at hle_max; linarith [le_antisymm hle_max hge_min])
  have hval : w θ_min = (μ / ε) ^ (1 / (q - 1)) := by
    calc
      w θ_min = (w θ_min) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ = (w θ_min) ^ ((q - 1) * (1 / (q - 1))) := by rw [mul_one_div_cancel hq_pos.ne']
      _ = ((w θ_min) ^ (q - 1)) ^ (1 / (q - 1)) := Real.rpow_mul hp_min.le _ _
      _ = (μ / ε) ^ (1 / (q - 1)) := by rw [hpow_eq]
  exact ⟨hμ_pos, fun θ ↦ by
    rw [← hval]
    exact le_antisymm ((hmax (Set.mem_univ θ)).trans heq_ext.symm.le) (hmin (Set.mem_univ θ))⟩

end PeriodicSemilinearODE

end PaperLib.PDE
