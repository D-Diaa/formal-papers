module

public import Mathlib.NumberTheory.ModularForms.DedekindEta
public import TauCeti.Analysis.SpecialFunctions.QPochhammer

import TauCeti.NumberTheory.ModularForms.DedekindEta.Basic
import TauCeti.NumberTheory.ModularForms.JacobiTheta.QTheta

/-!
# Chiral de Rham Elliptic Genus, Witten Bosonic Factor, and Modular Anomaly Cancellation

This module develops the analytic Jacobi-theta and Dedekind-eta building blocks of the chiral de
Rham elliptic genus and Witten genus on the complex upper half-plane, together with their infinite
$q$-Pochhammer oscillator expansions, Euler and Hirzebruch $\chi_y$ limits, elliptic
quasi-periodicity, modular $T$- and $S$-transformation laws, Calabi--Yau and String anomaly
cancellation theorems, and explicit geometric separation witnesses, following (`q = e^{2π i τ}`,
`0 < τ.im`):
* `TauCeti.qTheta_inv`: multiplicative inversion identity $\theta_q(u^{-1}) = -u^{-1} \theta_q(u)$
  for any normed field and $u \ne 0$.
* `ModularForm.thetaExpProd`: exponential Jacobi theta product
  $\theta_\tau(w) = \theta_q(e^{2\pi i w})$ with periodicity, lattice shift, sign-inversion,
  nonvanishing off $\mathbb{Z}\tau + \mathbb{Z}$, and modular $S$-transformation.
* `ModularForm.chiralEllipticFactor`, `ModularForm.chiralEllipticGenus`,
  `ModularForm.wittenBosonicFactor`, `ModularForm.wittenGenusProd`, and
  `ModularForm.chiralFermionicFactor`: rank-$1$ and multi-root chiral de Rham elliptic kernel,
  normalized Witten curved-$\beta\gamma$ bosonic factor, and chiral fermionic $bc$ factor, with
  exact factorization into `wittenBosonicFactor` times `chiralFermionicFactor`.
* `ModularForm.IsCalabiYauChernRoots` ($\sum_j x_j = 0$) and `ModularForm.IsStringChernRoots`
  ($\sum_j x_j^2 = 0$): formal first-Chern and first-Pontryagin anomaly cancellation predicates.
* Oscillator product formula, Euler specialization ($z = 0$), Hirzebruch $\chi_y$ cusp limit
  ($\mathrm{Im}\,\tau \to +\infty$), Witten $x \to 0$ normalization limit, elliptic and modular
  transformation laws, and `[Nontrivial]` separation witnesses at $\tau = i$.

## Main declarations

* `TauCeti.qTheta_inv`: inversion identity $\theta_q(u^{-1}) = -u^{-1}\theta_q(u)$ for $u \ne 0$.
* `ModularForm.thetaExpProd`: exponential theta product $\theta_\tau(w) = \theta_q(e^{2\pi i w})$.
* `ModularForm.chiralEllipticFactor`, `ModularForm.chiralEllipticGenus`: rank-$1$ chiral de Rham
  elliptic kernel and multi-root product over formal Chern roots.
* `ModularForm.wittenBosonicFactor`, `ModularForm.wittenGenusProd`: rank-$1$ normalized Witten
  bosonic factor and multi-root product.
* `ModularForm.chiralFermionicFactor`,
  `ModularForm.wittenBosonicFactor_mul_chiralFermionicFactor`: rank-$1$ chiral fermionic $bc$
  factor and its exact product with `wittenBosonicFactor` giving `chiralEllipticFactor`.
* `ModularForm.IsCalabiYauChernRoots`, `ModularForm.IsStringChernRoots`: formal first-Chern and
  Pontryagin vanishing predicates.
* `ModularForm.chiralEllipticFactor_oscillator_prod`,
  `ModularForm.tendsto_chiralEllipticFactor_atImInfty`,
  `ModularForm.tendsto_wittenBosonicFactor_zero`: oscillator product expansion, Hirzebruch
  $\chi_y$ cusp limit, and $x \to 0$ Witten normalization limit.
* `ModularForm.chiralEllipticFactor_neg_one_div`, `ModularForm.chiralEllipticGenus_neg_one_div`,
  `ModularForm.IsCalabiYauChernRoots.chiralEllipticGenus_neg_one_div`,
  `ModularForm.wittenBosonicFactor_neg_one_div`, `ModularForm.wittenGenusProd_neg_one_div`,
  `ModularForm.IsStringChernRoots.wittenGenusProd_neg_one_div`: modular $S$-transformation laws and
  Calabi--Yau / String anomaly cancellation.
* `ModularForm.calabiYauNonStringRoots`, `ModularForm.calabiYauStringRoots`,
  `ModularForm.nonCalabiYauRoots`,
  `ModularForm.wittenGenusProd_neg_one_div_calabiYauNonStringRoots_ne`: explicit geometric
  separation witnesses at $\tau = i$.
-/

@[expose] public section

namespace TauCeti

/-- Multiplicative inversion symmetry of the theta product: for every element `q` and every nonzero
element `u` of a normed field, `θ_q(u⁻¹) = -u⁻¹ θ_q(u)`. -/
theorem qTheta_inv {𝕜 : Type*} [NormedField 𝕜] (q : 𝕜) {u : 𝕜} (hu : u ≠ 0) :
    qTheta q u⁻¹ = -u⁻¹ * qTheta q u := by
  rw [qTheta_def, qTheta_def, inv_inv]
  have hprod : (∏' n : ℕ, (1 - q ^ (n + 1) * u⁻¹) * (1 - q ^ (n + 1) * u)) =
      ∏' n : ℕ, (1 - q ^ (n + 1) * u) * (1 - q ^ (n + 1) * u⁻¹) :=
    tprod_congr fun _ ↦ mul_comm _ _
  have h1 : 1 - u⁻¹ = -u⁻¹ * (1 - u) := by
    field_simp
    ring
  rw [hprod, h1, mul_assoc]

end TauCeti

open Complex Filter Topology
open scoped Real ModularForm

namespace ModularForm

/-! ### Section 1: Exponential Theta Product, Chiral & Witten Factors, and Anomaly Predicates -/

section Definitions

/-- The exponential Jacobi theta product `θ_τ(w) = θ_q(e^{2π i w})` with nome `q = e^{2π i τ}`.
For `0 < τ.im` it converges absolutely to
`(1 - e^{2π i w}) ∏_{n ≥ 1} (1 - qⁿ e^{2π i w}) (1 - qⁿ e^{-2π i w})`. -/
noncomputable def thetaExpProd (τ w : ℂ) : ℂ :=
  TauCeti.qTheta (cexp (2 * π * I * τ)) (cexp (2 * π * I * w))

/-- Defining equation for `ModularForm.thetaExpProd` in terms of `TauCeti.qTheta`. -/
theorem thetaExpProd_def (τ w : ℂ) :
    thetaExpProd τ w = TauCeti.qTheta (cexp (2 * π * I * τ)) (cexp (2 * π * I * w)) := rfl

private theorem cexp_two_pi_I_add_int (z : ℂ) (k : ℤ) :
    cexp (2 * π * I * (z + k)) = cexp (2 * π * I * z) := by
  rw [show 2 * π * I * (z + k) = 2 * π * I * z + k * (2 * π * I) by ring,
    Complex.exp_add, exp_int_mul_two_pi_mul_I, mul_one]

/-- Integer modular translation invariance `θ_{τ + k}(w) = θ_τ(w)` for `k : ℤ`. -/
@[simp, grind =]
theorem thetaExpProd_add_int_left (τ : ℂ) (k : ℤ) (w : ℂ) :
    thetaExpProd (τ + k) w = thetaExpProd τ w := by
  rw [thetaExpProd_def, thetaExpProd_def, cexp_two_pi_I_add_int]

/-- Unit modular translation invariance `θ_{τ + 1}(w) = θ_τ(w)`. -/
@[simp, grind =]
theorem thetaExpProd_add_one_left (τ w : ℂ) : thetaExpProd (τ + 1) w = thetaExpProd τ w := by
  simpa using thetaExpProd_add_int_left τ 1 w

/-- Integer elliptic periodicity `θ_τ(w + k) = θ_τ(w)` for `k : ℤ`. -/
@[simp, grind =]
theorem thetaExpProd_add_int_right (τ w : ℂ) (k : ℤ) :
    thetaExpProd τ (w + k) = thetaExpProd τ w := by
  rw [thetaExpProd_def, thetaExpProd_def, cexp_two_pi_I_add_int]

/-- Unit elliptic periodicity `θ_τ(w + 1) = θ_τ(w)`. -/
@[simp, grind =]
theorem thetaExpProd_add_one_right (τ w : ℂ) : thetaExpProd τ (w + 1) = thetaExpProd τ w := by
  simpa using thetaExpProd_add_int_right τ w 1

/-- Negative unit elliptic periodicity `θ_τ(w - 1) = θ_τ(w)`. -/
@[simp, grind =]
theorem thetaExpProd_sub_one_right (τ w : ℂ) : thetaExpProd τ (w - 1) = thetaExpProd τ w := by
  simpa [sub_eq_add_neg] using thetaExpProd_add_int_right τ w (-1)

/-- Vanishing of `thetaExpProd τ w` at the origin `w = 0`. -/
@[simp, grind =]
theorem thetaExpProd_zero_right (τ : ℂ) : thetaExpProd τ 0 = 0 := by simp [thetaExpProd_def]

/-- Lattice quasi-periodicity of `thetaExpProd` under `w ↦ w + τ` on the upper half-plane:
`θ_τ(w + τ) = -e^{-2π i w} θ_τ(w)`. -/
theorem thetaExpProd_add_tau {τ : ℂ} (hτ : 0 < τ.im) (w : ℂ) :
    thetaExpProd τ (w + τ) = -cexp (-2 * π * I * w) * thetaExpProd τ w := by
  have hq : ‖cexp (2 * π * I * τ)‖ < 1 := UpperHalfPlane.norm_exp_two_pi_I_lt_one ⟨τ, hτ⟩
  have hexp : cexp (2 * π * I * (w + τ)) = cexp (2 * π * I * τ) * cexp (2 * π * I * w) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [thetaExpProd_def, thetaExpProd_def, hexp,
    TauCeti.qTheta_mul_left hq (exp_ne_zero _) (exp_ne_zero _), ← Complex.exp_neg,
    show -(2 * π * I * w) = -2 * π * I * w by ring]

/-- Oddness-up-to-exponential symmetry of `thetaExpProd`: for every `τ` and `w` in `ℂ`,
`θ_τ(-w) = -e^{-2π i w} θ_τ(w)`. -/
theorem thetaExpProd_neg (τ w : ℂ) :
    thetaExpProd τ (-w) = -cexp (-2 * π * I * w) * thetaExpProd τ w := by
  have hinv : cexp (2 * π * I * (-w)) = (cexp (2 * π * I * w))⁻¹ := by
    rw [← Complex.exp_neg]
    congr 1
    ring
  rw [thetaExpProd_def, thetaExpProd_def, hinv, TauCeti.qTheta_inv _ (exp_ne_zero _),
    ← Complex.exp_neg, show -(2 * π * I * w) = -2 * π * I * w by ring]

/-- On the upper half-plane, `thetaExpProd τ w` is nonzero whenever `w` avoids the period lattice
`ℤ τ + ℤ`. -/
theorem thetaExpProd_ne_zero {τ : ℂ} (hτ : 0 < τ.im) {w : ℂ}
    (hw : ∀ m n : ℤ, w ≠ m * τ + n) : thetaExpProd τ w ≠ 0 := by
  have hq : ‖cexp (2 * π * I * τ)‖ < 1 := UpperHalfPlane.norm_exp_two_pi_I_lt_one ⟨τ, hτ⟩
  refine TauCeti.qTheta_ne_zero hq fun m hm ↦ ?_
  rw [← Complex.exp_int_mul, ← mul_assoc, mul_comm (m : ℂ), mul_assoc] at hm
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp hm
  have h2 : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  refine hw m n (mul_left_cancel₀ h2 ?_)
  linear_combination hn

/-- Jacobi's imaginary transformation for `thetaExpProd` on the upper half-plane, bridged directly
from `TauCeti.qTheta_exp_neg_one_div`. -/
theorem thetaExpProd_neg_one_div {τ : ℂ} (hτ : 0 < τ.im) (w : ℂ) :
    thetaExpProd (-1 / τ) (w / τ) =
      -I * cexp (π * I * ((w ^ 2 + w + 1 / 6) / τ + τ / 6 - w)) * thetaExpProd τ w :=
  TauCeti.qTheta_exp_neg_one_div hτ w

/-- Nonvanishing of `thetaExpProd` is preserved under the modular `S`-transformation
`(τ, w) ↦ (-1 / τ, w / τ)` on the upper half-plane. -/
theorem thetaExpProd_neg_one_div_ne_zero_iff {τ : ℂ} (hτ : 0 < τ.im) (w : ℂ) :
    thetaExpProd (-1 / τ) (w / τ) ≠ 0 ↔ thetaExpProd τ w ≠ 0 := by
  rw [thetaExpProd_neg_one_div hτ w]
  exact mul_ne_zero_iff_left (mul_ne_zero (neg_ne_zero.mpr I_ne_zero) (exp_ne_zero _))

/-- The rank-1 chiral de Rham elliptic genus kernel associated to modular parameter `τ`, Jacobi
variable `z`, and formal Chern root `x`:
`chiralEllipticFactor τ z x = e^{-π i z} θ_τ(z - x) / θ_τ(-x)`. -/
noncomputable def chiralEllipticFactor (τ z x : ℂ) : ℂ :=
  cexp (-π * I * z) * (thetaExpProd τ (z - x) / thetaExpProd τ (-x))

/-- Defining formula for `ModularForm.chiralEllipticFactor`. -/
theorem chiralEllipticFactor_def (τ z x : ℂ) :
    chiralEllipticFactor τ z x =
      cexp (-π * I * z) * (thetaExpProd τ (z - x) / thetaExpProd τ (-x)) := rfl

/-- The multi-root chiral de Rham elliptic genus `∏ j, chiralEllipticFactor τ z (x j)` attached to
a finite family `x : ι → ℂ` of formal Chern roots. -/
noncomputable def chiralEllipticGenus {ι : Type*} [Fintype ι] (τ z : ℂ) (x : ι → ℂ) : ℂ :=
  ∏ j : ι, chiralEllipticFactor τ z (x j)

/-- Defining product formula for `ModularForm.chiralEllipticGenus`. -/
theorem chiralEllipticGenus_def {ι : Type*} [Fintype ι] (τ z : ℂ) (x : ι → ℂ) :
    chiralEllipticGenus τ z x = ∏ j : ι, chiralEllipticFactor τ z (x j) := rfl

/-- Over an empty index type `ι`, the multi-root chiral elliptic genus equals `1`. -/
@[simp, grind =]
theorem chiralEllipticGenus_empty {ι : Type*} [Fintype ι] [IsEmpty ι] (τ z : ℂ) (x : ι → ℂ) :
    chiralEllipticGenus τ z x = 1 := by simp [chiralEllipticGenus_def]

/-- The rank-1 normalized Witten curved-`βγ` bosonic factor attached to modular parameter `τ` and
formal Chern root `x`:
`wittenBosonicFactor τ x = 2π i x η(τ)² / (e^{π i (τ / 6 + x)} θ_τ(-x))`. -/
noncomputable def wittenBosonicFactor (τ x : ℂ) : ℂ :=
  2 * π * I * x * η τ ^ 2 / (cexp (π * I * (τ / 6 + x)) * thetaExpProd τ (-x))

/-- Defining formula for `ModularForm.wittenBosonicFactor`. -/
theorem wittenBosonicFactor_def (τ x : ℂ) :
    wittenBosonicFactor τ x =
      2 * π * I * x * η τ ^ 2 / (cexp (π * I * (τ / 6 + x)) * thetaExpProd τ (-x)) := rfl

/-- Totalized value `wittenBosonicFactor τ 0 = 0` at `x = 0` (the removable singularity has limit
`1`, established by `tendsto_wittenBosonicFactor_zero`). -/
@[simp, grind =]
theorem wittenBosonicFactor_zero_right (τ : ℂ) : wittenBosonicFactor τ 0 = 0 := by
  simp [wittenBosonicFactor_def]

/-- The multi-root Witten genus product `∏ j, wittenBosonicFactor τ (x j)` attached to a finite
family `x : ι → ℂ` of formal Chern roots. -/
noncomputable def wittenGenusProd {ι : Type*} [Fintype ι] (τ : ℂ) (x : ι → ℂ) : ℂ :=
  ∏ j : ι, wittenBosonicFactor τ (x j)

/-- Defining product formula for `ModularForm.wittenGenusProd`. -/
theorem wittenGenusProd_def {ι : Type*} [Fintype ι] (τ : ℂ) (x : ι → ℂ) :
    wittenGenusProd τ x = ∏ j : ι, wittenBosonicFactor τ (x j) := rfl

/-- Over an empty index type `ι`, the multi-root Witten genus product equals `1`. -/
@[simp, grind =]
theorem wittenGenusProd_empty {ι : Type*} [Fintype ι] [IsEmpty ι] (τ : ℂ) (x : ι → ℂ) :
    wittenGenusProd τ x = 1 := by simp [wittenGenusProd_def]

/-- The rank-1 chiral fermionic `bc`-system factor attached to modular parameter `τ`, Jacobi
variable `z`, and formal Chern root `x`:
`chiralFermionicFactor τ z x = e^{π i (τ / 6 + x - z)} θ_τ(z - x) / (2π i x η(τ)²)`. -/
noncomputable def chiralFermionicFactor (τ z x : ℂ) : ℂ :=
  cexp (π * I * (τ / 6 + x - z)) * thetaExpProd τ (z - x) / (2 * π * I * x * η τ ^ 2)

/-- Defining formula for `ModularForm.chiralFermionicFactor`. -/
theorem chiralFermionicFactor_def (τ z x : ℂ) :
    chiralFermionicFactor τ z x =
      cexp (π * I * (τ / 6 + x - z)) * thetaExpProd τ (z - x) / (2 * π * I * x * η τ ^ 2) := rfl

/-- Exact bosonic-fermionic factorization of the rank-1 chiral de Rham elliptic kernel: for
`0 < τ.im`, `x ≠ 0`, and `thetaExpProd τ (-x) ≠ 0`, the product of `wittenBosonicFactor τ x` and
`chiralFermionicFactor τ z x` equals `chiralEllipticFactor τ z x`. -/
theorem wittenBosonicFactor_mul_chiralFermionicFactor {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) {x : ℂ}
    (hx : x ≠ 0) (hθ : thetaExpProd τ (-x) ≠ 0) :
    wittenBosonicFactor τ x * chiralFermionicFactor τ z x = chiralEllipticFactor τ z x := by
  have hη : η τ ≠ 0 := ModularForm.eta_ne_zero hτ
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hexp : cexp (π * I * (τ / 6 + x - z)) =
      cexp (π * I * (τ / 6 + x)) * cexp (-π * I * z) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [wittenBosonicFactor_def, chiralFermionicFactor_def, chiralEllipticFactor_def, hexp]
  field_simp [I_ne_zero]

/-- Multi-root bosonic-fermionic factorization of `chiralEllipticGenus` into `wittenGenusProd`
times the product of `chiralFermionicFactor`. -/
theorem wittenGenusProd_mul_prod_chiralFermionicFactor {ι : Type*} [Fintype ι] {τ : ℂ}
    (hτ : 0 < τ.im) (z : ℂ) {x : ι → ℂ} (hx : ∀ j, x j ≠ 0)
    (hθ : ∀ j, thetaExpProd τ (-x j) ≠ 0) :
    wittenGenusProd τ x * (∏ j : ι, chiralFermionicFactor τ z (x j)) =
      chiralEllipticGenus τ z x := by
  rw [wittenGenusProd_def, chiralEllipticGenus_def, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ ↦
    wittenBosonicFactor_mul_chiralFermionicFactor hτ z (hx j) (hθ j)

end Definitions

section AnomalyPredicates

/-- Formal Calabi--Yau first-Chern-class vanishing condition `∑ j, x j = 0` on a finite tuple of
formal Chern roots `x : ι → R`. -/
def IsCalabiYauChernRoots {ι R : Type*} [Fintype ι] [AddCommMonoid R] (x : ι → R) : Prop :=
  ∑ j : ι, x j = 0

/-- Characterization of `IsCalabiYauChernRoots x` as `∑ j, x j = 0`. -/
@[simp, grind =]
theorem isCalabiYauChernRoots_iff {ι R : Type*} [Fintype ι] [AddCommMonoid R] (x : ι → R) :
    IsCalabiYauChernRoots x ↔ ∑ j : ι, x j = 0 := Iff.rfl

/-- Unpacks `IsCalabiYauChernRoots x` to `∑ j, x j = 0`. -/
theorem IsCalabiYauChernRoots.sum_eq_zero {ι R : Type*} [Fintype ι] [AddCommMonoid R] {x : ι → R}
    (hx : IsCalabiYauChernRoots x) : ∑ j : ι, x j = 0 := hx

/-- The zero tuple satisfies `IsCalabiYauChernRoots`. -/
theorem isCalabiYauChernRoots_zero {ι R : Type*} [Fintype ι] [AddCommMonoid R] :
    IsCalabiYauChernRoots (0 : ι → R) := by simp

/-- `IsCalabiYauChernRoots` is closed under pointwise addition. -/
theorem IsCalabiYauChernRoots.add {ι R : Type*} [Fintype ι] [AddCommMonoid R] {x y : ι → R}
    (hx : IsCalabiYauChernRoots x) (hy : IsCalabiYauChernRoots y) :
    IsCalabiYauChernRoots (x + y) := by
  simp [Pi.add_apply, Finset.sum_add_distrib, hx.sum_eq_zero, hy.sum_eq_zero]

/-- `IsCalabiYauChernRoots` is closed under negation. -/
theorem IsCalabiYauChernRoots.neg {ι R : Type*} [Fintype ι] [AddCommGroup R] {x : ι → R}
    (hx : IsCalabiYauChernRoots x) : IsCalabiYauChernRoots (-x) := by simp [hx.sum_eq_zero]

/-- `IsCalabiYauChernRoots` is invariant under equivalence reindexing. -/
theorem IsCalabiYauChernRoots.reindex {ι κ R : Type*} [Fintype ι] [Fintype κ] [AddCommMonoid R]
    (e : κ ≃ ι) {x : ι → R} (hx : IsCalabiYauChernRoots x) :
    IsCalabiYauChernRoots (x ∘ e) := by
  rw [isCalabiYauChernRoots_iff]
  exact (e.sum_comp x).trans hx.sum_eq_zero

/-- Formal String first-Pontryagin-class vanishing condition `∑ j, x j ^ 2 = 0` on a finite tuple
of formal Chern roots `x : ι → R`. -/
def IsStringChernRoots {ι R : Type*} [Fintype ι] [Semiring R] (x : ι → R) : Prop :=
  ∑ j : ι, x j ^ 2 = 0

/-- Characterization of `IsStringChernRoots x` as `∑ j, x j ^ 2 = 0`. -/
@[simp, grind =]
theorem isStringChernRoots_iff {ι R : Type*} [Fintype ι] [Semiring R] (x : ι → R) :
    IsStringChernRoots x ↔ ∑ j : ι, x j ^ 2 = 0 := Iff.rfl

/-- Unpacks `IsStringChernRoots x` to `∑ j, x j ^ 2 = 0`. -/
theorem IsStringChernRoots.sum_sq_eq_zero {ι R : Type*} [Fintype ι] [Semiring R] {x : ι → R}
    (hx : IsStringChernRoots x) : ∑ j : ι, x j ^ 2 = 0 := hx

/-- The zero tuple satisfies `IsStringChernRoots`. -/
theorem isStringChernRoots_zero {ι R : Type*} [Fintype ι] [Semiring R] :
    IsStringChernRoots (0 : ι → R) := by simp

/-- `IsStringChernRoots` is closed under negation. -/
theorem IsStringChernRoots.neg {ι R : Type*} [Fintype ι] [Ring R] {x : ι → R}
    (hx : IsStringChernRoots x) : IsStringChernRoots (-x) := by simp [hx.sum_sq_eq_zero]

/-- `IsStringChernRoots` is invariant under equivalence reindexing. -/
theorem IsStringChernRoots.reindex {ι κ R : Type*} [Fintype ι] [Fintype κ] [Semiring R]
    (e : κ ≃ ι) {x : ι → R} (hx : IsStringChernRoots x) :
    IsStringChernRoots (x ∘ e) := by
  rw [isStringChernRoots_iff]
  exact (e.sum_comp fun j ↦ x j ^ 2).trans hx.sum_sq_eq_zero

end AnomalyPredicates

/-! ### Section 2: Infinite Oscillator Expansion, Euler Specialization, and Limits -/

section OscillatorAndLimits

/-- Convergent infinite bosonic-fermionic chiral de Rham oscillator product expansion: for
`0 < τ.im` and `thetaExpProd τ (-x) ≠ 0`, multiplying `chiralEllipticFactor τ z x` by
`(1 - e^{-2π i x}) e^{π i z}` expresses it as `(1 - e^{2π i (z - x)})` times the ratio of
convergent infinite `q`-Pochhammer products over `n ≥ 1`. -/
theorem chiralEllipticFactor_oscillator_prod {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) {x : ℂ}
    (hθ : thetaExpProd τ (-x) ≠ 0) :
    (1 - cexp (-2 * π * I * x)) * cexp (π * I * z) * chiralEllipticFactor τ z x =
      (1 - cexp (2 * π * I * (z - x))) *
        ((∏' n : ℕ, (1 - cexp (2 * π * I * τ) ^ (n + 1) * cexp (2 * π * I * (z - x)))) *
          ∏' n : ℕ, (1 - cexp (2 * π * I * τ) ^ (n + 1) * cexp (-2 * π * I * (z - x)))) /
        ((∏' n : ℕ, (1 - cexp (2 * π * I * τ) ^ (n + 1) * cexp (-2 * π * I * x))) *
          ∏' n : ℕ, (1 - cexp (2 * π * I * τ) ^ (n + 1) * cexp (2 * π * I * x))) := by
  have hq : ‖cexp (2 * π * I * τ)‖ < 1 := UpperHalfPlane.norm_exp_two_pi_I_lt_one ⟨τ, hτ⟩
  have hθ_zx : thetaExpProd τ (z - x) =
      (1 - cexp (2 * π * I * (z - x))) *
        ((∏' n : ℕ, (1 - cexp (2 * π * I * τ) ^ (n + 1) * cexp (2 * π * I * (z - x)))) *
          ∏' n : ℕ, (1 - cexp (2 * π * I * τ) ^ (n + 1) * cexp (-2 * π * I * (z - x)))) := by
    rw [thetaExpProd_def, TauCeti.qTheta_eq_mul_tprod_mul_tprod hq, ← Complex.exp_neg,
      show -(2 * π * I * (z - x)) = -2 * π * I * (z - x) by ring]
  have hθ_nx : thetaExpProd τ (-x) =
      (1 - cexp (-2 * π * I * x)) *
        ((∏' n : ℕ, (1 - cexp (2 * π * I * τ) ^ (n + 1) * cexp (-2 * π * I * x))) *
          ∏' n : ℕ, (1 - cexp (2 * π * I * τ) ^ (n + 1) * cexp (2 * π * I * x))) := by
    rw [thetaExpProd_def, TauCeti.qTheta_eq_mul_tprod_mul_tprod hq, ← Complex.exp_neg,
      show 2 * π * I * -x = -2 * π * I * x by ring, show -(-2 * π * I * x) = 2 * π * I * x by ring]
  have hx0 : 1 - cexp (-2 * π * I * x) ≠ 0 := fun h0 ↦ hθ (by rw [hθ_nx, h0, zero_mul])
  have hexp : cexp (π * I * z) * cexp (-π * I * z) = 1 := by
    rw [← Complex.exp_add, show π * I * z + (-π * I * z) = 0 by ring, Complex.exp_zero]
  rw [chiralEllipticFactor_def]
  calc (1 - cexp (-2 * π * I * x)) * cexp (π * I * z) *
        (cexp (-π * I * z) * (thetaExpProd τ (z - x) / thetaExpProd τ (-x)))
      = (1 - cexp (-2 * π * I * x)) * ((cexp (π * I * z) * cexp (-π * I * z)) *
          (thetaExpProd τ (z - x) / thetaExpProd τ (-x))) := by ring
    _ = (1 - cexp (-2 * π * I * x)) * thetaExpProd τ (z - x) / thetaExpProd τ (-x) := by
        rw [hexp, one_mul, mul_div_assoc]
    _ = _ := by rw [hθ_zx, hθ_nx, mul_div_mul_left _ _ hx0]

/-- Euler characteristic specialization of `chiralEllipticFactor` at `z = 0`: whenever
`thetaExpProd τ (-x) ≠ 0`, `chiralEllipticFactor τ 0 x = 1`. -/
theorem chiralEllipticFactor_zero_z {τ x : ℂ} (hθ : thetaExpProd τ (-x) ≠ 0) :
    chiralEllipticFactor τ 0 x = 1 := by
  rw [chiralEllipticFactor_def, mul_zero, Complex.exp_zero, zero_sub, div_self hθ, mul_one]

/-- Euler characteristic specialization of `chiralEllipticGenus` at `z = 0`: when
`∀ j, thetaExpProd τ (-x j) ≠ 0`, `chiralEllipticGenus τ 0 x = 1`. -/
theorem chiralEllipticGenus_zero_z {ι : Type*} [Fintype ι] {τ : ℂ} {x : ι → ℂ}
    (hθ : ∀ j, thetaExpProd τ (-x j) ≠ 0) :
    chiralEllipticGenus τ 0 x = 1 := by
  rw [chiralEllipticGenus_def]
  exact Finset.prod_eq_one fun j _ ↦ chiralEllipticFactor_zero_z (hθ j)

/-- Cusp limit (`Im τ → +∞`) of the exponential theta product: for every `w ∈ ℂ`,
`thetaExpProd τ w → 1 - e^{2π i w}` along `Filter.comap Complex.im Filter.atTop`. -/
theorem tendsto_thetaExpProd_atImInfty (w : ℂ) :
    Tendsto (fun τ : ℂ ↦ thetaExpProd τ w) (comap Complex.im atTop)
      (𝓝 (1 - cexp (2 * π * I * w))) := by
  have hq : Tendsto (fun τ : ℂ ↦ cexp (2 * π * I * τ)) (comap Complex.im atTop) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm : (fun τ : ℂ ↦ ‖cexp (2 * π * I * τ)‖) =
        fun τ : ℂ ↦ Real.exp (-(2 * π) * τ.im) := by ext τ; simp [Complex.norm_exp]
    rw [hnorm]
    exact Real.tendsto_exp_atBot.comp
      (tendsto_comap.const_mul_atTop_of_neg (neg_neg_of_pos (by positivity)))
  have htprod (u : ℂ) : Tendsto
      (fun τ : ℂ ↦ ∏' n : ℕ, (1 - cexp (2 * π * I * τ) ^ (n + 1) * u))
      (comap Complex.im atTop) (𝓝 1) :=
    TauCeti.tendsto_tprod_one_sub_pow_mul hq (by simpa using hq.mul_const u)
  have hsmall : ∀ᶠ τ : ℂ in comap Complex.im atTop, ‖cexp (2 * π * I * τ)‖ < 1 :=
    (tendsto_comap.eventually (eventually_gt_atTop (0 : ℝ))).mono fun τ hτ ↦
      UpperHalfPlane.norm_exp_two_pi_I_lt_one ⟨τ, hτ⟩
  have hlim : Tendsto
      (fun τ : ℂ ↦ (1 - cexp (2 * π * I * w)) *
        ((∏' n : ℕ, (1 - cexp (2 * π * I * τ) ^ (n + 1) * cexp (2 * π * I * w))) *
          ∏' n : ℕ, (1 - cexp (2 * π * I * τ) ^ (n + 1) * (cexp (2 * π * I * w))⁻¹)))
      (comap Complex.im atTop) (𝓝 ((1 - cexp (2 * π * I * w)) * (1 * 1))) :=
    tendsto_const_nhds.mul ((htprod _).mul (htprod _))
  rw [mul_one, mul_one] at hlim
  refine hlim.congr' ?_
  filter_upwards [hsmall] with τ hτ
  exact (TauCeti.qTheta_eq_mul_tprod_mul_tprod hτ _).symm

/-- Hirzebruch `χ_y` cusp limit (`Im τ → +∞`) of `chiralEllipticFactor`: when
`1 - e^{-2π i x} ≠ 0`, `chiralEllipticFactor τ z x` converges along `comap Complex.im atTop` to
`e^{-π i z} (1 - e^{2π i (z - x)}) / (1 - e^{-2π i x})`. -/
theorem tendsto_chiralEllipticFactor_atImInfty (z : ℂ) {x : ℂ}
    (hx : 1 - cexp (-2 * π * I * x) ≠ 0) :
    Tendsto (fun τ : ℂ ↦ chiralEllipticFactor τ z x) (comap Complex.im atTop)
      (𝓝 (cexp (-π * I * z) *
        ((1 - cexp (2 * π * I * (z - x))) / (1 - cexp (-2 * π * I * x))))) := by
  have hθx : Tendsto (fun τ : ℂ ↦ thetaExpProd τ (-x)) (comap Complex.im atTop)
      (𝓝 (1 - cexp (-2 * π * I * x))) := by
    have h := tendsto_thetaExpProd_atImInfty (-x)
    rwa [show 2 * π * I * -x = -2 * π * I * x by ring] at h
  exact tendsto_const_nhds.mul ((tendsto_thetaExpProd_atImInfty (z - x)).div hθx hx)

/-- Multi-root Hirzebruch `χ_y` cusp limit (`Im τ → +∞`) of `chiralEllipticGenus`. -/
theorem tendsto_chiralEllipticGenus_atImInfty {ι : Type*} [Fintype ι] (z : ℂ) {x : ι → ℂ}
    (hx : ∀ j, 1 - cexp (-2 * π * I * x j) ≠ 0) :
    Tendsto (fun τ : ℂ ↦ chiralEllipticGenus τ z x) (comap Complex.im atTop)
      (𝓝 (∏ j : ι, cexp (-π * I * z) *
        ((1 - cexp (2 * π * I * (z - x j))) / (1 - cexp (-2 * π * I * x j))))) := by
  classical
  simp_rw [chiralEllipticGenus_def]
  have hprod : ∀ s : Finset ι,
      Tendsto (fun τ : ℂ ↦ ∏ j ∈ s, chiralEllipticFactor τ z (x j)) (comap Complex.im atTop)
        (𝓝 (∏ j ∈ s, cexp (-π * I * z) *
          ((1 - cexp (2 * π * I * (z - x j))) / (1 - cexp (-2 * π * I * x j))))) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using tendsto_const_nhds
    | @insert a s ha ih =>
      simp_rw [Finset.prod_insert ha]
      exact (tendsto_chiralEllipticFactor_atImInfty z (hx a)).mul ih
  exact hprod Finset.univ

/-- Witten normalization limit as `x → 0` (`x ≠ 0`): for `0 < τ.im`,
`wittenBosonicFactor τ x → 1` along `𝓝[≠] 0`. -/
theorem tendsto_wittenBosonicFactor_zero {τ : ℂ} (hτ : 0 < τ.im) :
    Tendsto (fun x : ℂ ↦ wittenBosonicFactor τ x) (𝓝[≠] 0) (𝓝 1) := by
  have hq : ‖cexp (2 * π * I * τ)‖ < 1 := UpperHalfPlane.norm_exp_two_pi_I_lt_one ⟨τ, hτ⟩
  have hη : η τ ≠ 0 := ModularForm.eta_ne_zero hτ
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  set P := ∏' n : ℕ, (1 - cexp (2 * π * I * τ) ^ (n + 1))
  have hPη : η τ ^ 2 = cexp (π * I * (τ / 6)) * P ^ 2 := by
    rw [TauCeti.ModularForm.eta_eq_exp_mul_tprod, mul_pow, ← Complex.exp_nat_mul]
    congr 2; push_cast; ring
  have hd : HasDerivAt (fun x : ℂ ↦ thetaExpProd τ (-x)) (2 * π * I * P ^ 2) 0 := by
    have h0 : HasDerivAt ((thetaExpProd τ) ∘ Neg.neg) (-(2 * π * I) * P ^ 2 * -1) 0 :=
      (TauCeti.hasDerivAt_qTheta_exp_zero hq).comp_of_eq (0 : ℂ)
        (hasDerivAt_neg (0 : ℂ)) neg_zero.symm
    simpa [Function.comp_def] using h0
  have hslope : Tendsto (fun x : ℂ ↦ x⁻¹ * thetaExpProd τ (-x)) (𝓝[≠] 0)
      (𝓝 (2 * π * I * P ^ 2)) := by
    simpa [thetaExpProd_zero_right] using hd.tendsto_slope_zero
  have hden : Tendsto (fun x : ℂ ↦ cexp (π * I * (τ / 6 + x)) * (x⁻¹ * thetaExpProd τ (-x)))
      (𝓝[≠] 0) (𝓝 (2 * π * I * η τ ^ 2)) := by
    have hc : Continuous (fun x : ℂ ↦ cexp (π * I * (τ / 6 + x))) := by fun_prop
    have hlim := ((hc.tendsto 0).mono_left nhdsWithin_le_nhds).mul hslope
    convert hlim using 2
    rw [add_zero, hPη]; ring
  have hnum_ne : 2 * π * I * η τ ^ 2 ≠ 0 :=
    mul_ne_zero (by simp [hpi, I_ne_zero]) (pow_ne_zero 2 hη)
  have hquot : Tendsto
      (fun x : ℂ ↦ (2 * π * I * η τ ^ 2) /
        (cexp (π * I * (τ / 6 + x)) * (x⁻¹ * thetaExpProd τ (-x))))
      (𝓝[≠] 0) (𝓝 ((2 * π * I * η τ ^ 2) / (2 * π * I * η τ ^ 2))) :=
    tendsto_const_nhds.div hden hnum_ne
  rw [div_self hnum_ne] at hquot
  refine hquot.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : x ≠ 0)
  rw [wittenBosonicFactor_def]
  field_simp

end OscillatorAndLimits

/-! ### Section 3: Elliptic Shifts, Modular `T` & `S` Laws, and Anomaly Cancellation -/

section EllipticAndModular

/-- Elliptic shift of `chiralEllipticFactor` under `z ↦ z + 1`:
`chiralEllipticFactor τ (z + 1) x = -chiralEllipticFactor τ z x`. -/
@[simp]
theorem chiralEllipticFactor_add_one_z (τ z x : ℂ) :
    chiralEllipticFactor τ (z + 1) x = -chiralEllipticFactor τ z x := by
  have hsub : z + 1 - x = z - x + 1 := by ring
  have hexp : cexp (-π * I * (z + 1)) = -cexp (-π * I * z) := by
    rw [show -π * I * (z + 1) = -π * I * z + -(π * I) by ring,
      Complex.exp_add, Complex.exp_neg_pi_mul_I, mul_neg_one]
  rw [chiralEllipticFactor_def, chiralEllipticFactor_def, hsub, thetaExpProd_add_one_right,
    hexp, neg_mul]

/-- Elliptic shift of `chiralEllipticGenus` under `z ↦ z + 1`:
`chiralEllipticGenus τ (z + 1) x = (-1) ^ Fintype.card ι * chiralEllipticGenus τ z x`. -/
theorem chiralEllipticGenus_add_one_z {ι : Type*} [Fintype ι] (τ z : ℂ) (x : ι → ℂ) :
    chiralEllipticGenus τ (z + 1) x = (-1) ^ Fintype.card ι * chiralEllipticGenus τ z x := by
  simp [chiralEllipticGenus_def, Finset.prod_neg]

/-- Elliptic lattice shift of `chiralEllipticFactor` under `z ↦ z + τ` for `0 < τ.im`:
`chiralEllipticFactor τ (z + τ) x = -e^{-π i (τ + 2 z)} e^{2π i x} chiralEllipticFactor τ z x`. -/
theorem chiralEllipticFactor_add_tau_z {τ : ℂ} (hτ : 0 < τ.im) (z x : ℂ) :
    chiralEllipticFactor τ (z + τ) x =
      -cexp (-π * I * (τ + 2 * z)) * cexp (2 * π * I * x) * chiralEllipticFactor τ z x := by
  have hsub : z + τ - x = z - x + τ := by ring
  have hexp : cexp (-π * I * (z + τ)) * (-cexp (-2 * π * I * (z - x))) =
      -cexp (-π * I * (τ + 2 * z)) * cexp (2 * π * I * x) * cexp (-π * I * z) := by
    have he : cexp (-π * I * (z + τ)) * cexp (-2 * π * I * (z - x)) =
        cexp (-π * I * (τ + 2 * z)) * cexp (2 * π * I * x) * cexp (-π * I * z) := by
      simp only [← Complex.exp_add]; congr 1; ring
    linear_combination -he
  rw [chiralEllipticFactor_def, chiralEllipticFactor_def, hsub, thetaExpProd_add_tau hτ]
  calc cexp (-π * I * (z + τ)) *
        ((-cexp (-2 * π * I * (z - x)) * thetaExpProd τ (z - x)) / thetaExpProd τ (-x))
      = (cexp (-π * I * (z + τ)) * (-cexp (-2 * π * I * (z - x)))) *
          (thetaExpProd τ (z - x) / thetaExpProd τ (-x)) := by ring
    _ = -cexp (-π * I * (τ + 2 * z)) * cexp (2 * π * I * x) *
        (cexp (-π * I * z) * (thetaExpProd τ (z - x) / thetaExpProd τ (-x))) := by
        rw [hexp, mul_assoc]

/-- Elliptic lattice shift of `chiralEllipticGenus` under `z ↦ z + τ` for `0 < τ.im`, exhibiting
the first-Chern anomaly factor `e^{2π i ∑ j, x j}`. -/
theorem chiralEllipticGenus_add_tau_z {ι : Type*} [Fintype ι] {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ)
    (x : ι → ℂ) :
    chiralEllipticGenus τ (z + τ) x =
      (-1) ^ Fintype.card ι * cexp (-π * I * Fintype.card ι * (τ + 2 * z)) *
        cexp (2 * π * I * ∑ j : ι, x j) * chiralEllipticGenus τ z x := by
  rw [chiralEllipticGenus_def, chiralEllipticGenus_def]
  simp_rw [chiralEllipticFactor_add_tau_z hτ]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    neg_pow, ← Complex.exp_nat_mul, ← Complex.exp_sum, ← Finset.mul_sum]
  have hexp : cexp ((Fintype.card ι : ℂ) * (-π * I * (τ + 2 * z))) =
      cexp (-π * I * Fintype.card ι * (τ + 2 * z)) := by congr 1; ring
  rw [hexp]

/-- **Calabi--Yau elliptic shift cancellation**: when `IsCalabiYauChernRoots x` holds
(`∑ j, x j = 0`), `chiralEllipticGenus τ (z + τ) x` transforms with pure Jacobi index
`Fintype.card ι / 2`. -/
theorem IsCalabiYauChernRoots.chiralEllipticGenus_add_tau_z {ι : Type*} [Fintype ι] {τ : ℂ}
    (hτ : 0 < τ.im) (z : ℂ) {x : ι → ℂ} (hx : IsCalabiYauChernRoots x) :
    chiralEllipticGenus τ (z + τ) x =
      (-1) ^ Fintype.card ι * cexp (-π * I * Fintype.card ι * (τ + 2 * z)) *
        chiralEllipticGenus τ z x := by
  rw [_root_.ModularForm.chiralEllipticGenus_add_tau_z hτ z x, hx.sum_eq_zero, mul_zero,
    Complex.exp_zero, mul_one]

/-- Modular `T`-invariance (`τ ↦ τ + 1`) of `chiralEllipticFactor`. -/
@[simp, grind =]
theorem chiralEllipticFactor_add_one_tau (τ z x : ℂ) :
    chiralEllipticFactor (τ + 1) z x = chiralEllipticFactor τ z x := by
  simp [chiralEllipticFactor_def]

/-- Modular `T`-invariance (`τ ↦ τ + 1`) of `chiralEllipticGenus`. -/
@[simp, grind =]
theorem chiralEllipticGenus_add_one_tau {ι : Type*} [Fintype ι] (τ z : ℂ) (x : ι → ℂ) :
    chiralEllipticGenus (τ + 1) z x = chiralEllipticGenus τ z x := by simp [chiralEllipticGenus_def]

private theorem eta_add_one_sq (τ : ℂ) : η (τ + 1) ^ 2 = cexp (π * I / 6) * η τ ^ 2 := by
  have hq : cexp (2 * π * I * (τ + 1)) = cexp (2 * π * I * τ) := by
    simpa using cexp_two_pi_I_add_int τ 1
  rw [TauCeti.ModularForm.eta_eq_exp_mul_tprod, TauCeti.ModularForm.eta_eq_exp_mul_tprod, hq]
  have he : cexp (2 * π * I * (τ + 1) / 24) ^ 2 =
      cexp (π * I / 6) * cexp (2 * π * I * τ / 24) ^ 2 := by
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1; push_cast; ring
  rw [mul_pow, mul_pow, he, mul_assoc]

/-- Modular `T`-invariance (`τ ↦ τ + 1`) of `wittenBosonicFactor`: the `e^{π i / 6}` phase of
`η(τ + 1)²` cancels the `e^{π i / 6}` phase of `e^{π i ((τ + 1) / 6 + x)}` identically. -/
@[simp, grind =]
theorem wittenBosonicFactor_add_one_tau (τ x : ℂ) :
    wittenBosonicFactor (τ + 1) x = wittenBosonicFactor τ x := by
  have hexp : cexp (π * I * ((τ + 1) / 6 + x)) =
      cexp (π * I / 6) * cexp (π * I * (τ / 6 + x)) := by
    rw [← Complex.exp_add]; congr 1; ring
  rw [wittenBosonicFactor_def, wittenBosonicFactor_def, eta_add_one_sq, hexp,
    thetaExpProd_add_one_left]
  have hnum : 2 * π * I * x * (cexp (π * I / 6) * η τ ^ 2) =
      cexp (π * I / 6) * (2 * π * I * x * η τ ^ 2) := by ring
  rw [hnum, mul_assoc (cexp (π * I / 6)), mul_div_mul_left _ _ (exp_ne_zero _)]

/-- Modular `T`-invariance (`τ ↦ τ + 1`) of `wittenGenusProd`. -/
@[simp, grind =]
theorem wittenGenusProd_add_one_tau {ι : Type*} [Fintype ι] (τ : ℂ) (x : ι → ℂ) :
    wittenGenusProd (τ + 1) x = wittenGenusProd τ x := by simp [wittenGenusProd_def]

/-- Modular `S`-transformation (`τ ↦ -1/τ, z ↦ z/τ, x ↦ x/τ`) of `chiralEllipticFactor` on the
upper half-plane: for `0 < τ.im` and `thetaExpProd τ (-x) ≠ 0`,
`chiralEllipticFactor (-1 / τ) (z / τ) (x / τ)` equals
`e^{π i (z² - 2 z x) / τ} chiralEllipticFactor τ z x`. -/
theorem chiralEllipticFactor_neg_one_div {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) {x : ℂ}
    (hθ : thetaExpProd τ (-x) ≠ 0) :
    chiralEllipticFactor (-1 / τ) (z / τ) (x / τ) =
      cexp (π * I * (z ^ 2 - 2 * z * x) / τ) * chiralEllipticFactor τ z x := by
  have hτ₀ : τ ≠ 0 := fun h ↦ by simp [h] at hτ
  have hsub : z / τ - x / τ = (z - x) / τ := (sub_div z x τ).symm
  have hneg : -(x / τ) = (-x) / τ := (neg_div τ x).symm
  rw [chiralEllipticFactor_def, chiralEllipticFactor_def, hsub, hneg,
    thetaExpProd_neg_one_div hτ (z - x), thetaExpProd_neg_one_div hτ (-x)]
  set c₁ := -I * cexp (π * I * (((-x) ^ 2 + (-x) + 1 / 6) / τ + τ / 6 - (-x)))
  have hc₁ : c₁ ≠ 0 := mul_ne_zero (neg_ne_zero.mpr I_ne_zero) (exp_ne_zero _)
  have hden_ne : c₁ * thetaExpProd τ (-x) ≠ 0 := mul_ne_zero hc₁ hθ
  have hexp : cexp (-π * I * (z / τ)) *
      (-I * cexp (π * I * (((z - x) ^ 2 + (z - x) + 1 / 6) / τ + τ / 6 - (z - x)))) =
      c₁ * (cexp (π * I * (z ^ 2 - 2 * z * x) / τ) * cexp (-π * I * z)) := by
    have he : cexp (-π * I * (z / τ)) *
        cexp (π * I * (((z - x) ^ 2 + (z - x) + 1 / 6) / τ + τ / 6 - (z - x))) =
        cexp (π * I * (((-x) ^ 2 + -x + 1 / 6) / τ + τ / 6 - -x)) *
          (cexp (π * I * (z ^ 2 - 2 * z * x) / τ) * cexp (-π * I * z)) := by
      rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
      congr 1; field_simp; ring
    dsimp only [c₁]
    linear_combination -I * he
  apply mul_right_cancel₀ hden_ne
  rw [mul_assoc (cexp (-π * I * (z / τ))), div_mul_cancel₀ _ hden_ne, ← mul_assoc, hexp]
  have hcancel : cexp (-π * I * z) * (thetaExpProd τ (z - x) / thetaExpProd τ (-x)) *
      (c₁ * thetaExpProd τ (-x)) =
      c₁ * (cexp (-π * I * z) * thetaExpProd τ (z - x)) := by
    calc cexp (-π * I * z) * (thetaExpProd τ (z - x) / thetaExpProd τ (-x)) *
          (c₁ * thetaExpProd τ (-x))
        = c₁ * (cexp (-π * I * z) *
            (thetaExpProd τ (z - x) / thetaExpProd τ (-x) * thetaExpProd τ (-x))) := by ring
      _ = c₁ * (cexp (-π * I * z) * thetaExpProd τ (z - x)) := by rw [div_mul_cancel₀ _ hθ]
  rw [mul_assoc (cexp (π * I * (z ^ 2 - 2 * z * x) / τ)), hcancel]
  ring

/-- Multi-root modular `S`-transformation of `chiralEllipticGenus` on the upper half-plane,
exhibiting both the Jacobi index term `Fintype.card ι * z²` and the first-Chern anomaly
`-2 z ∑ j, x j`. -/
theorem chiralEllipticGenus_neg_one_div {ι : Type*} [Fintype ι] {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ)
    {x : ι → ℂ} (hθ : ∀ j, thetaExpProd τ (-x j) ≠ 0) :
    chiralEllipticGenus (-1 / τ) (z / τ) (fun j ↦ x j / τ) =
      cexp (π * I * (Fintype.card ι * z ^ 2 - 2 * z * ∑ j : ι, x j) / τ) *
        chiralEllipticGenus τ z x := by
  rw [chiralEllipticGenus_def, chiralEllipticGenus_def]
  have hprod : (∏ j : ι, chiralEllipticFactor (-1 / τ) (z / τ) (x j / τ)) =
      ∏ j : ι, (cexp (π * I * (z ^ 2 - 2 * z * x j) / τ) * chiralEllipticFactor τ z (x j)) :=
    Finset.prod_congr rfl fun j _ ↦ chiralEllipticFactor_neg_one_div hτ z (hθ j)
  rw [hprod, Finset.prod_mul_distrib, ← Complex.exp_sum]
  congr 1; congr 1
  calc ∑ j : ι, π * I * (z ^ 2 - 2 * z * x j) / τ
      = ∑ j : ι, (π * I / τ) * (z ^ 2 - 2 * z * x j) :=
        Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = (π * I / τ) * ∑ j : ι, (z ^ 2 - 2 * z * x j) := (Finset.mul_sum _ _ _).symm
    _ = π * I * (Fintype.card ι * z ^ 2 - 2 * z * ∑ j : ι, x j) / τ := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          ← Finset.mul_sum]
        ring

/-- **Calabi--Yau Jacobi modularity**: when `IsCalabiYauChernRoots x` holds (`∑ j, x j = 0`),
`chiralEllipticGenus` satisfies the weight-`0`, index-`(Fintype.card ι / 2)` Jacobi
`S`-transformation law without linear `z`-anomaly. -/
theorem IsCalabiYauChernRoots.chiralEllipticGenus_neg_one_div {ι : Type*} [Fintype ι] {τ : ℂ}
    (hτ : 0 < τ.im) (z : ℂ) {x : ι → ℂ} (hx : IsCalabiYauChernRoots x)
    (hθ : ∀ j, thetaExpProd τ (-x j) ≠ 0) :
    chiralEllipticGenus (-1 / τ) (z / τ) (fun j ↦ x j / τ) =
      cexp (π * I * Fintype.card ι * z ^ 2 / τ) * chiralEllipticGenus τ z x := by
  rw [_root_.ModularForm.chiralEllipticGenus_neg_one_div hτ z hθ, hx.sum_eq_zero]
  congr 2; ring

/-- Modular `S`-transformation (`τ ↦ -1/τ, x ↦ x/τ`) of `wittenBosonicFactor` on the upper
half-plane: for `0 < τ.im` and `thetaExpProd τ (-x) ≠ 0`,
`wittenBosonicFactor (-1 / τ) (x / τ) = e^{-π i x² / τ} wittenBosonicFactor τ x`. -/
theorem wittenBosonicFactor_neg_one_div {τ : ℂ} (hτ : 0 < τ.im) {x : ℂ}
    (hθ : thetaExpProd τ (-x) ≠ 0) :
    wittenBosonicFactor (-1 / τ) (x / τ) =
      cexp (-π * I * x ^ 2 / τ) * wittenBosonicFactor τ x := by
  have hτ₀ : τ ≠ 0 := fun h ↦ by simp [h] at hτ
  have hneg : -(x / τ) = (-x) / τ := (neg_div τ x).symm
  rw [wittenBosonicFactor_def, wittenBosonicFactor_def, hneg, thetaExpProd_neg_one_div hτ (-x),
    TauCeti.ModularForm.eta_neg_one_div_sq hτ]
  have hnum : 2 * π * I * (x / τ) * (-I * τ * η τ ^ 2) = -I * (2 * π * I * x * η τ ^ 2) := by
    field_simp
  have hden : cexp (π * I * (-1 / τ / 6 + x / τ)) *
      (-I * cexp (π * I * (((-x) ^ 2 + -x + 1 / 6) / τ + τ / 6 - -x)) * thetaExpProd τ (-x)) =
      -I * (cexp (π * I * x ^ 2 / τ) * (cexp (π * I * (τ / 6 + x)) * thetaExpProd τ (-x))) := by
    have he : cexp (π * I * (-1 / τ / 6 + x / τ)) *
        cexp (π * I * (((-x) ^ 2 + -x + 1 / 6) / τ + τ / 6 - -x)) =
        cexp (π * I * x ^ 2 / τ) * cexp (π * I * (τ / 6 + x)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1; field_simp; ring
    linear_combination -I * thetaExpProd τ (-x) * he
  have hI : (-I : ℂ) ≠ 0 := neg_ne_zero.mpr I_ne_zero
  have htheta_ne : cexp (π * I * (τ / 6 + x)) * thetaExpProd τ (-x) ≠ 0 :=
    mul_ne_zero (exp_ne_zero _) hθ
  have hden_ne : cexp (π * I * x ^ 2 / τ) *
      (cexp (π * I * (τ / 6 + x)) * thetaExpProd τ (-x)) ≠ 0 :=
    mul_ne_zero (exp_ne_zero _) htheta_ne
  rw [hnum, hden, mul_div_mul_left _ _ hI]
  apply mul_right_cancel₀ hden_ne
  rw [div_mul_cancel₀ _ hden_ne]
  have hexp_cancel : cexp (-π * I * x ^ 2 / τ) * cexp (π * I * x ^ 2 / τ) = 1 := by
    rw [← Complex.exp_add, show -π * I * x ^ 2 / τ + π * I * x ^ 2 / τ = 0 by ring,
      Complex.exp_zero]
  calc 2 * π * I * x * η τ ^ 2
      = 1 * (2 * π * I * x * η τ ^ 2 / (cexp (π * I * (τ / 6 + x)) * thetaExpProd τ (-x)) *
          (cexp (π * I * (τ / 6 + x)) * thetaExpProd τ (-x))) := by
        rw [div_mul_cancel₀ _ htheta_ne, one_mul]
    _ = cexp (-π * I * x ^ 2 / τ) *
          (2 * π * I * x * η τ ^ 2 / (cexp (π * I * (τ / 6 + x)) * thetaExpProd τ (-x))) *
          (cexp (π * I * x ^ 2 / τ) * (cexp (π * I * (τ / 6 + x)) * thetaExpProd τ (-x))) := by
        rw [← hexp_cancel]; ring

/-- Multi-root modular `S`-transformation of `wittenGenusProd` on the upper half-plane, exhibiting
the quadratic Pontryagin anomaly `e^{-π i (∑ j, x j²) / τ}`. -/
theorem wittenGenusProd_neg_one_div {ι : Type*} [Fintype ι] {τ : ℂ} (hτ : 0 < τ.im) {x : ι → ℂ}
    (hθ : ∀ j, thetaExpProd τ (-x j) ≠ 0) :
    wittenGenusProd (-1 / τ) (fun j ↦ x j / τ) =
      cexp (-π * I * (∑ j : ι, x j ^ 2) / τ) * wittenGenusProd τ x := by
  rw [wittenGenusProd_def, wittenGenusProd_def]
  have hprod : (∏ j : ι, wittenBosonicFactor (-1 / τ) (x j / τ)) =
      ∏ j : ι, (cexp (-π * I * x j ^ 2 / τ) * wittenBosonicFactor τ (x j)) :=
    Finset.prod_congr rfl fun j _ ↦ wittenBosonicFactor_neg_one_div hτ (hθ j)
  rw [hprod, Finset.prod_mul_distrib, ← Complex.exp_sum]
  congr 1; congr 1
  calc ∑ j : ι, -π * I * x j ^ 2 / τ
      = ∑ j : ι, (-π * I / τ) * x j ^ 2 := Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = (-π * I / τ) * ∑ j : ι, x j ^ 2 := (Finset.mul_sum _ _ _).symm
    _ = -π * I * (∑ j : ι, x j ^ 2) / τ := by ring

/-- **String `p₁`-anomaly cancellation for the Witten genus**: when `IsStringChernRoots x` holds
(`∑ j, x j² = 0`), `wittenGenusProd` is strictly invariant under `(τ, x) ↦ (-1 / τ, x / τ)`. -/
theorem IsStringChernRoots.wittenGenusProd_neg_one_div {ι : Type*} [Fintype ι] {τ : ℂ}
    (hτ : 0 < τ.im) {x : ι → ℂ} (hx : IsStringChernRoots x)
    (hθ : ∀ j, thetaExpProd τ (-x j) ≠ 0) :
    wittenGenusProd (-1 / τ) (fun j ↦ x j / τ) = wittenGenusProd τ x := by
  rw [_root_.ModularForm.wittenGenusProd_neg_one_div hτ hθ, hx.sum_sq_eq_zero, mul_zero, zero_div,
    Complex.exp_zero, one_mul]

end EllipticAndModular

/-! ### Section 4: Explicit `[Nontrivial]` Geometric Separation Witnesses -/

section SeparationWitnesses

/-- Helper showing that `(±3⁻¹ : ℂ)` and `(±I / 3 : ℂ)` avoid the Gaussian lattice `ℤ I + ℤ`. -/
private theorem third_ne_int_mul_I_add_int {s : ℂ}
    (hs : s = 1 / 3 ∨ s = -(1 / 3) ∨ s = I / 3 ∨ s = -(I / 3)) (m n : ℤ) :
    -s ≠ m * I + n := by
  intro h
  have h3c : (3 : ℂ) * (-s) = 3 * (m * I + n) := congrArg (3 * ·) h
  rcases hs with rfl | rfl | rfl | rfl
  · have h3 : (-1 : ℤ) = 3 * n := by
      exact_mod_cast (by simpa using congrArg Complex.re h3c : (-1 : ℝ) = 3 * n)
    omega
  · have h3 : (1 : ℤ) = 3 * n := by
      exact_mod_cast (by simpa using congrArg Complex.re h3c : (1 : ℝ) = 3 * n)
    omega
  · have h3 : (-1 : ℤ) = 3 * m := by
      exact_mod_cast (by simpa using congrArg Complex.im h3c : (-1 : ℝ) = 3 * m)
    omega
  · have h3 : (1 : ℤ) = 3 * m := by
      exact_mod_cast (by simpa using congrArg Complex.im h3c : (1 : ℝ) = 3 * m)
    omega

/-- Explicit rank-2 formal Chern-root tuple `(1/3, -1/3)` satisfying the Calabi--Yau condition
`∑ j, x j = 0` while violating the String condition (`∑ j, x j² = 2/9 ≠ 0`). -/
noncomputable def calabiYauNonStringRoots : Fin 2 → ℂ := ![1 / 3, -(1 / 3)]

/-- Defining formula for `ModularForm.calabiYauNonStringRoots`. -/
theorem calabiYauNonStringRoots_def : calabiYauNonStringRoots = ![1 / 3, -(1 / 3)] := rfl

/-- Zero-th coordinate of `ModularForm.calabiYauNonStringRoots`. -/
@[simp, grind =]
theorem calabiYauNonStringRoots_zero : calabiYauNonStringRoots 0 = 1 / 3 := rfl

/-- First coordinate of `ModularForm.calabiYauNonStringRoots`. -/
@[simp, grind =]
theorem calabiYauNonStringRoots_one : calabiYauNonStringRoots 1 = -(1 / 3) := rfl

/-- `calabiYauNonStringRoots` satisfies `IsCalabiYauChernRoots`. -/
theorem isCalabiYauChernRoots_calabiYauNonStringRoots :
    IsCalabiYauChernRoots calabiYauNonStringRoots := by
  rw [isCalabiYauChernRoots_iff, Fin.sum_univ_two]; norm_num

/-- `calabiYauNonStringRoots` violates `IsStringChernRoots` (`∑ j, x j² = 2 / 9 ≠ 0`). -/
theorem not_isStringChernRoots_calabiYauNonStringRoots :
    ¬ IsStringChernRoots calabiYauNonStringRoots := by
  rw [isStringChernRoots_iff, Fin.sum_univ_two]; norm_num

/-- At `τ = I`, neither entry of `-calabiYauNonStringRoots` lies in `ℤ I + ℤ`, so
`thetaExpProd I (-calabiYauNonStringRoots j) ≠ 0` for all `j : Fin 2`. -/
theorem thetaExpProd_I_neg_calabiYauNonStringRoots_ne_zero (j : Fin 2) :
    thetaExpProd I (-calabiYauNonStringRoots j) ≠ 0 := by
  refine thetaExpProd_ne_zero (by simp) (third_ne_int_mul_I_add_int ?_)
  fin_cases j <;> simp

/-- `wittenGenusProd I calabiYauNonStringRoots` is nonzero. -/
theorem wittenGenusProd_I_calabiYauNonStringRoots_ne_zero :
    wittenGenusProd I calabiYauNonStringRoots ≠ 0 := by
  rw [wittenGenusProd_def, Finset.prod_ne_zero_iff]
  intro j _
  rw [wittenBosonicFactor_def]
  have hη : η I ≠ 0 := ModularForm.eta_ne_zero (by simp)
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hxj : calabiYauNonStringRoots j ≠ 0 := by
    fin_cases j <;> norm_num [calabiYauNonStringRoots_def]
  refine div_ne_zero ?_
    (mul_ne_zero (exp_ne_zero _) (thetaExpProd_I_neg_calabiYauNonStringRoots_ne_zero j))
  refine mul_ne_zero (mul_ne_zero ?_ hxj) (pow_ne_zero 2 hη)
  simp [hpi, I_ne_zero]

/-- **Nonzero Witten `S`-anomaly on a Calabi--Yau non-String root tuple**: at `τ = I`,
`wittenGenusProd (-1 / I) (fun j ↦ calabiYauNonStringRoots j / I)` differs strictly from
`wittenGenusProd I calabiYauNonStringRoots` by the real factor `e^{-2π / 9} ≠ 1`. -/
theorem wittenGenusProd_neg_one_div_calabiYauNonStringRoots_ne :
    wittenGenusProd (-1 / I) (fun j ↦ calabiYauNonStringRoots j / I) ≠
      wittenGenusProd I calabiYauNonStringRoots := by
  rw [wittenGenusProd_neg_one_div (by simp) thetaExpProd_I_neg_calabiYauNonStringRoots_ne_zero]
  have hsum : ∑ j : Fin 2, calabiYauNonStringRoots j ^ 2 = 2 / 9 := by
    rw [Fin.sum_univ_two]; norm_num
  have hexp_arg : -π * I * ((2 : ℂ) / 9) / I = -(2 * π / 9) := by field_simp [I_ne_zero]
  rw [hsum, hexp_arg]
  intro heq
  have hexp_one : cexp (-(2 * π / 9)) = 1 :=
    mul_right_cancel₀ wittenGenusProd_I_calabiYauNonStringRoots_ne_zero
      (heq.trans (one_mul _).symm)
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hexp_one
  have hk0 : k = 0 := by simpa [Real.pi_ne_zero] using congrArg Complex.im hk
  have hre := congrArg Complex.re hk
  simp [hk0, Real.pi_ne_zero] at hre

/-- On `calabiYauNonStringRoots`, where `wittenGenusProd` has a nonzero `S`-anomaly,
`chiralEllipticGenus` satisfies the exact Calabi--Yau Jacobi `S`-law of index `1` at `τ = I`. -/
theorem chiralEllipticGenus_neg_one_div_calabiYauNonStringRoots (z : ℂ) :
    chiralEllipticGenus (-1 / I) (z / I) (fun j ↦ calabiYauNonStringRoots j / I) =
      cexp (2 * π * I * z ^ 2 / I) * chiralEllipticGenus I z calabiYauNonStringRoots := by
  have h := isCalabiYauChernRoots_calabiYauNonStringRoots.chiralEllipticGenus_neg_one_div
    (τ := I) (by simp) z thetaExpProd_I_neg_calabiYauNonStringRoots_ne_zero
  simpa [show π * I * (2 : ℂ) * z ^ 2 = 2 * π * I * z ^ 2 by ring] using h

/-- Explicit rank-4 formal Chern-root tuple `(1/3, -1/3, i/3, -i/3)` satisfying both the
Calabi--Yau (`∑ j, x j = 0`) and String (`∑ j, x j² = 0`) anomaly cancellation conditions. -/
noncomputable def calabiYauStringRoots : Fin 4 → ℂ := ![1 / 3, -(1 / 3), I / 3, -(I / 3)]

/-- Defining formula for `ModularForm.calabiYauStringRoots`. -/
theorem calabiYauStringRoots_def :
    calabiYauStringRoots = ![1 / 3, -(1 / 3), I / 3, -(I / 3)] := rfl

/-- Zero-th coordinate of `ModularForm.calabiYauStringRoots`. -/
@[simp, grind =]
theorem calabiYauStringRoots_zero : calabiYauStringRoots 0 = 1 / 3 := rfl

/-- First coordinate of `ModularForm.calabiYauStringRoots`. -/
@[simp, grind =]
theorem calabiYauStringRoots_one : calabiYauStringRoots 1 = -(1 / 3) := rfl

/-- Second coordinate of `ModularForm.calabiYauStringRoots`. -/
@[simp, grind =]
theorem calabiYauStringRoots_two : calabiYauStringRoots 2 = I / 3 := rfl

/-- Third coordinate of `ModularForm.calabiYauStringRoots`. -/
@[simp, grind =]
theorem calabiYauStringRoots_three : calabiYauStringRoots 3 = -(I / 3) := rfl

/-- `calabiYauStringRoots` satisfies `IsCalabiYauChernRoots`. -/
theorem isCalabiYauChernRoots_calabiYauStringRoots :
    IsCalabiYauChernRoots calabiYauStringRoots := by
  rw [isCalabiYauChernRoots_iff, Fin.sum_univ_four]
  simp only [calabiYauStringRoots_zero, calabiYauStringRoots_one, calabiYauStringRoots_two,
    calabiYauStringRoots_three]
  ring

/-- `calabiYauStringRoots` satisfies `IsStringChernRoots`. -/
theorem isStringChernRoots_calabiYauStringRoots :
    IsStringChernRoots calabiYauStringRoots := by
  rw [isStringChernRoots_iff, Fin.sum_univ_four]
  simp only [calabiYauStringRoots_zero, calabiYauStringRoots_one, calabiYauStringRoots_two,
    calabiYauStringRoots_three]
  have hI : I ^ 2 = -1 := I_sq
  linear_combination (2 / 9 : ℂ) * hI

/-- At `τ = I`, every entry of `-calabiYauStringRoots` avoids `ℤ I + ℤ`, so
`thetaExpProd I (-calabiYauStringRoots j) ≠ 0` for all `j : Fin 4`. -/
theorem thetaExpProd_I_neg_calabiYauStringRoots_ne_zero (j : Fin 4) :
    thetaExpProd I (-calabiYauStringRoots j) ≠ 0 := by
  refine thetaExpProd_ne_zero (by simp) (third_ne_int_mul_I_add_int ?_)
  fin_cases j <;> simp

/-- Explicit non-Calabi--Yau formal Chern-root tuple `(1/3, 1/3)`. -/
noncomputable def nonCalabiYauRoots : Fin 2 → ℂ := ![1 / 3, 1 / 3]

/-- Defining formula for `ModularForm.nonCalabiYauRoots`. -/
theorem nonCalabiYauRoots_def : nonCalabiYauRoots = ![1 / 3, 1 / 3] := rfl

/-- Zero-th coordinate of `ModularForm.nonCalabiYauRoots`. -/
@[simp, grind =]
theorem nonCalabiYauRoots_zero : nonCalabiYauRoots 0 = 1 / 3 := rfl

/-- First coordinate of `ModularForm.nonCalabiYauRoots`. -/
@[simp, grind =]
theorem nonCalabiYauRoots_one : nonCalabiYauRoots 1 = 1 / 3 := rfl

/-- `nonCalabiYauRoots` violates `IsCalabiYauChernRoots` (`∑ j, x j = 2 / 3 ≠ 0`). -/
theorem not_isCalabiYauChernRoots_nonCalabiYauRoots :
    ¬ IsCalabiYauChernRoots nonCalabiYauRoots := by
  rw [isCalabiYauChernRoots_iff, Fin.sum_univ_two]; norm_num

/-- `nonCalabiYauRoots` also violates `IsStringChernRoots` (`∑ j, x j² = 2 / 9 ≠ 0`). -/
theorem not_isStringChernRoots_nonCalabiYauRoots :
    ¬ IsStringChernRoots nonCalabiYauRoots := by
  rw [isStringChernRoots_iff, Fin.sum_univ_two]; norm_num

/-- Non-vacuity and non-tautology witness on `Fin 4 → ℂ` and `Fin 2 → ℂ`: there exist nontrivial
formal Chern-root tuples satisfying both `IsCalabiYauChernRoots` and `IsStringChernRoots`,
satisfying `IsCalabiYauChernRoots` without `IsStringChernRoots`, and violating
`IsCalabiYauChernRoots`. -/
theorem exists_calabiYau_and_string_separation :
    (∃ x : Fin 4 → ℂ, IsCalabiYauChernRoots x ∧ IsStringChernRoots x ∧
      ∀ j, thetaExpProd I (-x j) ≠ 0) ∧
    (∃ y : Fin 2 → ℂ, IsCalabiYauChernRoots y ∧ ¬ IsStringChernRoots y ∧
      ∀ j, thetaExpProd I (-y j) ≠ 0) ∧
    (∃ w : Fin 2 → ℂ, ¬ IsCalabiYauChernRoots w) :=
  ⟨⟨calabiYauStringRoots, isCalabiYauChernRoots_calabiYauStringRoots,
      isStringChernRoots_calabiYauStringRoots, thetaExpProd_I_neg_calabiYauStringRoots_ne_zero⟩,
    ⟨calabiYauNonStringRoots, isCalabiYauChernRoots_calabiYauNonStringRoots,
      not_isStringChernRoots_calabiYauNonStringRoots,
      thetaExpProd_I_neg_calabiYauNonStringRoots_ne_zero⟩,
    ⟨nonCalabiYauRoots, not_isCalabiYauChernRoots_nonCalabiYauRoots⟩⟩

end SeparationWitnesses

end ModularForm
