module

public import PaperLib.Analysis.Fourier.BoundaryWavelet.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.RingTheory.Polynomial.Basic
import TauCeti.MeasureTheory.Integral.ComapSubtype

/-!
# Dyadic $C^m$ Hermite Splines on `[0, 1]`

Foundational theory of piecewise $C^m$ gluing, univariate Hermite interpolation polynomials of
degree `≤ 2 * m + 1` on `[0, 1]`, dyadic $C^m$ Hermite splines on meshes of step `2 ^ (-n)`,
exact polynomial reproduction, dyadic refinement, reflection symmetry, and boundary-zero cell
rescaling, proved under standard Lean axioms.

## Main declarations

- `PaperLib.MeasureTheory.contDiff_piecewise_glue`,
  `PaperLib.MeasureTheory.iteratedDeriv_piecewise_glue`:
  $C^m$ gluing of two $C^m$ real functions matching in derivatives `0, ..., m` at a point `x₀`.
- `PaperLib.MeasureTheory.hermiteUnitPoly`, `PaperLib.MeasureTheory.natDegree_hermiteUnitPoly_le`,
  `PaperLib.MeasureTheory.iteratedDeriv_hermiteUnitPoly_zero`,
  `PaperLib.MeasureTheory.iteratedDeriv_hermiteUnitPoly_one`,
  `PaperLib.MeasureTheory.hermiteUnitPoly_eq_of_natDegree_le`,
  `PaperLib.MeasureTheory.exists_hermiteUnitPoly_bound`:
  reference Hermite interpolation polynomial on `[0, 1]`.
- `PaperLib.MeasureTheory.dyadicHermiteSpline`,
  `PaperLib.MeasureTheory.contDiff_dyadicHermiteSpline`,
  `PaperLib.MeasureTheory.iteratedDeriv_dyadicHermiteSpline_knot`,
  `PaperLib.MeasureTheory.dyadicHermiteSpline_injective_Icc`,
  `PaperLib.MeasureTheory.dyadicHermiteSpline_eq_eval_of_natDegree_le`,
  `PaperLib.MeasureTheory.dyadicHermiteSpline_refine`, `PaperLib.MeasureTheory.reflectJets`,
  `PaperLib.MeasureTheory.dyadicHermiteSpline_reflect`,
  `PaperLib.MeasureTheory.dyadicHermiteSpline_rescale`:
  dyadic $C^m$ Hermite splines on `[0, 1]` with step `2 ^ (-n)`.
-/

public section

noncomputable section

open Finset Function Set Topology
open scoped BigOperators ENNReal NNReal ContDiff Polynomial

open MeasureTheory

namespace PaperLib.MeasureTheory

/-! ### 1. $C^m$ piecewise gluing on `ℝ` -/

private theorem hasDerivAt_piecewise_glue {g₁ g₂ : ℝ → ℝ} {x₀ : ℝ}
    (h₁ : Differentiable ℝ g₁) (h₂ : Differentiable ℝ g₂)
    (h0 : g₁ x₀ = g₂ x₀) (h1 : deriv g₁ x₀ = deriv g₂ x₀) (x : ℝ) :
    HasDerivAt (fun y ↦ if y ≤ x₀ then g₁ y else g₂ y)
      (if x ≤ x₀ then deriv g₁ x else deriv g₂ x) x := by
  rcases lt_trichotomy x x₀ with hlt | rfl | hgt
  · have hle : x ≤ x₀ := hlt.le
    simp only [hle, ↓reduceIte]
    have hev : (fun y ↦ if y ≤ x₀ then g₁ y else g₂ y) =ᶠ[𝓝 x] g₁ := by
      filter_upwards [Iio_mem_nhds hlt] with y hy
      simp only [le_of_lt hy, ↓reduceIte]
    exact (h₁ x).hasDerivAt.congr_of_eventuallyEq hev
  · simp only [le_rfl, ↓reduceIte]
    have hleft : HasDerivWithinAt (fun y ↦ if y ≤ x then g₁ y else g₂ y) (deriv g₁ x)
        (Set.Iic x) x := by
      have hev : (fun y ↦ if y ≤ x then g₁ y else g₂ y) =ᶠ[𝓝[Set.Iic x] x] g₁ := by
        filter_upwards [self_mem_nhdsWithin] with y hy
        simp only [Set.mem_Iic.1 hy, ↓reduceIte]
      exact ((h₁ x).hasDerivAt.hasDerivWithinAt).congr_of_eventuallyEq_of_mem hev
        Set.self_mem_Iic
    have hright : HasDerivWithinAt (fun y ↦ if y ≤ x then g₁ y else g₂ y) (deriv g₁ x)
        (Set.Ici x) x := by
      rw [← hasDerivWithinAt_Ioi_iff_Ici, h1]
      have hev : (fun y ↦ if y ≤ x then g₁ y else g₂ y) =ᶠ[𝓝[Set.Ioi x] x] g₂ := by
        filter_upwards [self_mem_nhdsWithin] with y hy
        simp only [not_le_of_gt (Set.mem_Ioi.1 hy), ↓reduceIte]
      exact ((h₂ x).hasDerivAt.hasDerivWithinAt).congr_of_eventuallyEq hev (by simp [h0])
    have hunion := hleft.union hright
    rw [Set.Iic_union_Ici] at hunion
    exact hasDerivWithinAt_univ.1 hunion
  · have hnle : ¬ x ≤ x₀ := not_le_of_gt hgt
    simp only [hnle, ↓reduceIte]
    have hev : (fun y ↦ if y ≤ x₀ then g₁ y else g₂ y) =ᶠ[𝓝 x] g₂ := by
      filter_upwards [Ioi_mem_nhds hgt] with y hy
      simp only [not_le_of_gt hy, ↓reduceIte]
    exact (h₂ x).hasDerivAt.congr_of_eventuallyEq hev

private theorem deriv_piecewise_glue {g₁ g₂ : ℝ → ℝ} {x₀ : ℝ}
    (h₁ : Differentiable ℝ g₁) (h₂ : Differentiable ℝ g₂)
    (h0 : g₁ x₀ = g₂ x₀) (h1 : deriv g₁ x₀ = deriv g₂ x₀) :
    deriv (fun y ↦ if y ≤ x₀ then g₁ y else g₂ y) =
      fun x ↦ if x ≤ x₀ then deriv g₁ x else deriv g₂ x :=
  funext fun x ↦ (hasDerivAt_piecewise_glue h₁ h₂ h0 h1 x).deriv

/-- Gluing two $C^m$ functions `g₁, g₂ : ℝ → ℝ` at `x₀` whose derivatives of orders `0, ..., m`
agree at `x₀` yields a $C^m$ function on `ℝ`. -/
theorem contDiff_piecewise_glue {m : ℕ} {g₁ g₂ : ℝ → ℝ} {x₀ : ℝ}
    (h₁ : ContDiff ℝ m g₁) (h₂ : ContDiff ℝ m g₂)
    (hmatch : ∀ r ≤ m, iteratedDeriv r g₁ x₀ = iteratedDeriv r g₂ x₀) :
    ContDiff ℝ m (fun x ↦ if x ≤ x₀ then g₁ x else g₂ x) := by
  induction m generalizing g₁ g₂ with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero] at h₁ h₂ ⊢
    refine Continuous.if_le h₁ h₂ continuous_id continuous_const fun x hx ↦ ?_
    have h0 := hmatch 0 le_rfl
    simp only [iteratedDeriv_zero] at h0
    simpa [hx] using h0
  | succ m ih =>
    have hcast : ((m + 1 : ℕ) : WithTop ℕ∞) = (m : WithTop ℕ∞) + 1 := by norm_cast
    rw [hcast, contDiff_succ_iff_deriv] at h₁ h₂ ⊢
    have h0 : g₁ x₀ = g₂ x₀ := by
      simpa only [iteratedDeriv_zero] using hmatch 0 (Nat.zero_le _)
    have h1 : deriv g₁ x₀ = deriv g₂ x₀ := by
      simpa only [iteratedDeriv_one] using hmatch 1 (by omega)
    refine ⟨fun x ↦ (hasDerivAt_piecewise_glue h₁.1 h₂.1 h0 h1 x).differentiableAt,
      fun hm ↦ by exact absurd hm (by simp), ?_⟩
    rw [deriv_piecewise_glue h₁.1 h₂.1 h0 h1]
    refine ih h₁.2.2 h₂.2.2 fun r hr ↦ ?_
    simpa only [iteratedDeriv_succ'] using hmatch (r + 1) (by omega)

/-- Every derivative of order `r ≤ m` of a piecewise $C^m$ gluing equals the piecewise gluing of
the `r`-th derivatives. -/
theorem iteratedDeriv_piecewise_glue {m : ℕ} {g₁ g₂ : ℝ → ℝ} {x₀ : ℝ}
    (h₁ : ContDiff ℝ m g₁) (h₂ : ContDiff ℝ m g₂)
    (hmatch : ∀ r ≤ m, iteratedDeriv r g₁ x₀ = iteratedDeriv r g₂ x₀)
    {r : ℕ} (hr : r ≤ m) (x : ℝ) :
    iteratedDeriv r (fun y ↦ if y ≤ x₀ then g₁ y else g₂ y) x =
      if x ≤ x₀ then iteratedDeriv r g₁ x else iteratedDeriv r g₂ x := by
  induction r generalizing m g₁ g₂ with
  | zero => simp only [iteratedDeriv_zero]
  | succ r ih =>
    cases m with
    | zero => omega
    | succ m =>
      have hcast : ((m + 1 : ℕ) : WithTop ℕ∞) = (m : WithTop ℕ∞) + 1 := by norm_cast
      rw [hcast, contDiff_succ_iff_deriv] at h₁ h₂
      have h0 : g₁ x₀ = g₂ x₀ := by
        simpa only [iteratedDeriv_zero] using hmatch 0 (Nat.zero_le _)
      have h1 : deriv g₁ x₀ = deriv g₂ x₀ := by
        simpa only [iteratedDeriv_one] using hmatch 1 (by omega)
      rw [iteratedDeriv_succ', deriv_piecewise_glue h₁.1 h₂.1 h0 h1,
        iteratedDeriv_succ', iteratedDeriv_succ']
      exact ih h₁.2.2 h₂.2.2 (fun k hk ↦ by
        simpa only [iteratedDeriv_succ'] using hmatch (k + 1) (by omega)) (by omega)

/-! ### 2. Reference Hermite interpolation polynomial on `[0, 1]` -/

private theorem iteratedDeriv_polynomial_eval (p : Polynomial ℝ) (r : ℕ) :
    iteratedDeriv r (fun x : ℝ ↦ p.eval x) = fun x : ℝ ↦ (Polynomial.derivative^[r] p).eval x := by
  induction r generalizing p with
  | zero =>
    ext x
    simp [iteratedDeriv_zero]
  | succ r ih =>
    rw [iteratedDeriv_succ']
    have hderiv : deriv (fun x : ℝ ↦ p.eval x) = fun x : ℝ ↦ p.derivative.eval x :=
      funext fun x ↦ (p.hasDerivAt x).deriv
    rw [hderiv, ih p.derivative]
    ext x
    simp [Function.iterate_succ_apply]

private theorem iterate_derivative_X_sub_C_mul (a : ℝ) (q : Polynomial ℝ) (r : ℕ) :
    Polynomial.derivative^[r + 1] ((Polynomial.X - Polynomial.C a) * q) =
      (Polynomial.X - Polynomial.C a) * Polynomial.derivative^[r + 1] q +
        ((r + 1 : ℕ) : ℝ) • Polynomial.derivative^[r] q := by
  induction r with
  | zero =>
    simp [Polynomial.derivative_mul, Polynomial.derivative_sub, add_comm]
  | succ r ih =>
    rw [Function.iterate_succ_apply', ih, map_add, Polynomial.derivative_mul,
      Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C, sub_zero,
      one_mul, map_smul, ← Function.iterate_succ_apply' Polynomial.derivative (r + 1) q,
      ← Function.iterate_succ_apply' Polynomial.derivative r q]
    have hsmul : ((r + 1 + 1 : ℕ) : ℝ) • Polynomial.derivative^[r + 1] q =
        Polynomial.derivative^[r + 1] q + ((r + 1 : ℕ) : ℝ) • Polynomial.derivative^[r + 1] q := by
      rw [Nat.cast_add, Nat.cast_one, add_comm, add_smul, one_smul]
    rw [hsmul]
    abel

private theorem X_sub_C_pow_dvd_of_forall_iterate_derivative_eval_zero (p : Polynomial ℝ) (a : ℝ)
    (k : ℕ) (h : ∀ r < k, (Polynomial.derivative^[r] p).eval a = 0) :
    (Polynomial.X - Polynomial.C a) ^ k ∣ p := by
  induction k generalizing p with
  | zero => simp
  | succ k ih =>
    have hroot : p.IsRoot a := by
      simpa [Polynomial.IsRoot] using h 0 (Nat.succ_pos k)
    rcases Polynomial.dvd_iff_isRoot.2 hroot with ⟨q, rfl⟩
    have hq : ∀ r < k, (Polynomial.derivative^[r] q).eval a = 0 := by
      intro r hr
      have hstep := h (r + 1) (Nat.succ_lt_succ hr)
      rw [iterate_derivative_X_sub_C_mul, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul, zero_add,
        Polynomial.eval_smul, smul_eq_mul] at hstep
      have hne : ((r + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      exact (mul_eq_zero.1 hstep).resolve_left hne
    rcases ih q hq with ⟨s, hs⟩
    refine ⟨s, ?_⟩
    rw [pow_succ', mul_assoc, ← hs]

private def hermiteJetLinearMap (m : ℕ) :
    Polynomial.degreeLT ℝ (2 * m + 2) →ₗ[ℝ] (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ) where
  toFun p :=
    (fun r ↦ (Polynomial.derivative^[r.1] p.1).eval 0,
     fun r ↦ (Polynomial.derivative^[r.1] p.1).eval 1)
  map_add' p q := by
    ext r <;> simp
  map_smul' c p := by
    ext r <;> simp

private theorem hermiteJetLinearMap_injective (m : ℕ) :
    Function.Injective (hermiteJetLinearMap m) := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  have h0 : ∀ r < m + 1, (Polynomial.derivative^[r] p.1).eval 0 = 0 := fun r hr ↦ by
    have := congrFun (congrArg Prod.fst hp) ⟨r, hr⟩
    simpa [hermiteJetLinearMap] using this
  have h1 : ∀ r < m + 1, (Polynomial.derivative^[r] p.1).eval 1 = 0 := fun r hr ↦ by
    have := congrFun (congrArg Prod.snd hp) ⟨r, hr⟩
    simpa [hermiteJetLinearMap] using this
  have hdvd0 : Polynomial.X ^ (m + 1) ∣ p.1 := by
    simpa using X_sub_C_pow_dvd_of_forall_iterate_derivative_eval_zero p.1 0 (m + 1) h0
  have hdvd1 : (Polynomial.X - 1) ^ (m + 1) ∣ p.1 := by
    simpa using X_sub_C_pow_dvd_of_forall_iterate_derivative_eval_zero p.1 1 (m + 1) h1
  have hcop : IsCoprime (Polynomial.X : Polynomial ℝ) (Polynomial.X - 1) :=
    ⟨1, -1, by ring⟩
  have hdvd : Polynomial.X ^ (m + 1) * (Polynomial.X - 1) ^ (m + 1) ∣ p.1 :=
    (hcop.pow (m := m + 1) (n := m + 1)).mul_dvd hdvd0 hdvd1
  apply Subtype.ext
  change p.1 = 0
  by_contra hne
  have hmon1 : (Polynomial.X - 1 : Polynomial ℝ).Monic := by
    simpa using Polynomial.monic_X_sub_C (1 : ℝ)
  have hdeg_le : (Polynomial.X ^ (m + 1) * (Polynomial.X - 1) ^ (m + 1) : Polynomial ℝ).natDegree ≤
      p.1.natDegree :=
    Polynomial.natDegree_le_of_dvd hdvd hne
  have hdeg_eq : (Polynomial.X ^ (m + 1) * (Polynomial.X - 1) ^ (m + 1) : Polynomial ℝ).natDegree =
      2 * m + 2 := by
    have hdeg1 : (Polynomial.X - 1 : Polynomial ℝ).natDegree = 1 := by
      simpa using Polynomial.natDegree_X_sub_C (1 : ℝ)
    rw [Polynomial.natDegree_mul (Polynomial.monic_X.pow _).ne_zero (hmon1.pow _).ne_zero,
      Polynomial.natDegree_X_pow, Polynomial.natDegree_pow, hdeg1]
    omega
  have hlt : p.1.natDegree < 2 * m + 2 := by
    have hmem : p.1.degree < (2 * m + 2 : ℕ) := Polynomial.mem_degreeLT.1 p.2
    exact (Polynomial.natDegree_lt_iff_degree_lt hne).2 hmem
  omega

private def hermiteJetEquiv (m : ℕ) :
    Polynomial.degreeLT ℝ (2 * m + 2) ≃ₗ[ℝ] (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ) := by
  have : FiniteDimensional ℝ (Polynomial.degreeLT ℝ (2 * m + 2)) :=
    (Polynomial.degreeLTEquiv ℝ (2 * m + 2)).symm.finiteDimensional
  have hrank : Module.finrank ℝ (Polynomial.degreeLT ℝ (2 * m + 2)) =
      Module.finrank ℝ ((Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) := by
    rw [(Polynomial.degreeLTEquiv ℝ (2 * m + 2)).finrank_eq, Module.finrank_prod,
      Module.finrank_fin_fun, Module.finrank_fin_fun]
    omega
  have hbij : Function.Bijective (hermiteJetLinearMap m) :=
    ⟨hermiteJetLinearMap_injective m,
     (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrank).1
       (hermiteJetLinearMap_injective m)⟩
  exact LinearEquiv.ofBijective (hermiteJetLinearMap m) hbij

/-- Unique real polynomial of degree at most `2 * m + 1` matching `m`-jet `v₀` at `0` and
`m`-jet `v₁` at `1`. -/
def hermiteUnitPoly (m : ℕ) (v₀ v₁ : Fin (m + 1) → ℝ) : Polynomial ℝ :=
  ((hermiteJetEquiv m).symm (v₀, v₁)).1

/-- Degree bound `(hermiteUnitPoly m v₀ v₁).natDegree ≤ 2 * m + 1`. -/
theorem natDegree_hermiteUnitPoly_le (m : ℕ) (v₀ v₁ : Fin (m + 1) → ℝ) :
    (hermiteUnitPoly m v₀ v₁).natDegree ≤ 2 * m + 1 := by
  have hmem := Polynomial.mem_degreeLT.1 ((hermiteJetEquiv m).symm (v₀, v₁)).2
  by_cases hp : hermiteUnitPoly m v₀ v₁ = 0
  · simp [hp]
  · have hlt : (hermiteUnitPoly m v₀ v₁).natDegree < 2 * m + 2 :=
      (Polynomial.natDegree_lt_iff_degree_lt hp).2 hmem
    omega

/-- Zero-jet Hermite unit polynomial is `0`. -/
@[simp]
theorem hermiteUnitPoly_zero (m : ℕ) : hermiteUnitPoly m 0 0 = 0 := by
  change ((hermiteJetEquiv m).symm (0 : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ))).1 = 0
  simp

/-- Additivity of `hermiteUnitPoly m` in the endpoint jets. -/
theorem hermiteUnitPoly_add (m : ℕ) (v₀ v₁ w₀ w₁ : Fin (m + 1) → ℝ) :
    hermiteUnitPoly m (v₀ + w₀) (v₁ + w₁) =
      hermiteUnitPoly m v₀ v₁ + hermiteUnitPoly m w₀ w₁ := by
  change ((hermiteJetEquiv m).symm ((v₀, v₁) + (w₀, w₁))).1 = _
  rw [map_add]
  rfl

/-- Scalar homogeneity of `hermiteUnitPoly m` in the endpoint jets. -/
theorem hermiteUnitPoly_smul (m : ℕ) (c : ℝ) (v₀ v₁ : Fin (m + 1) → ℝ) :
    hermiteUnitPoly m (c • v₀) (c • v₁) = c • hermiteUnitPoly m v₀ v₁ := by
  change ((hermiteJetEquiv m).symm (c • (v₀, v₁))).1 = _
  rw [map_smul]
  rfl

/-- `hermiteUnitPoly m v₀ v₁` reproduces the `r`-th derivative `v₀ r` at `0`. -/
@[simp]
theorem iteratedDeriv_hermiteUnitPoly_zero (m : ℕ) (v₀ v₁ : Fin (m + 1) → ℝ) (r : Fin (m + 1)) :
    iteratedDeriv r.1 (hermiteUnitPoly m v₀ v₁).eval 0 = v₀ r := by
  rw [iteratedDeriv_polynomial_eval]
  exact congrFun (congrArg Prod.fst ((hermiteJetEquiv m).apply_symm_apply (v₀, v₁))) r

/-- `hermiteUnitPoly m v₀ v₁` reproduces the `r`-th derivative `v₁ r` at `1`. -/
@[simp]
theorem iteratedDeriv_hermiteUnitPoly_one (m : ℕ) (v₀ v₁ : Fin (m + 1) → ℝ) (r : Fin (m + 1)) :
    iteratedDeriv r.1 (hermiteUnitPoly m v₀ v₁).eval 1 = v₁ r := by
  rw [iteratedDeriv_polynomial_eval]
  exact congrFun (congrArg Prod.snd ((hermiteJetEquiv m).apply_symm_apply (v₀, v₁))) r

/-- Exact reproduction of any polynomial of degree at most `2 * m + 1` by `hermiteUnitPoly m`. -/
theorem hermiteUnitPoly_eq_of_natDegree_le {m : ℕ} {p : Polynomial ℝ}
    (hp : p.natDegree ≤ 2 * m + 1) :
    hermiteUnitPoly m (fun r ↦ iteratedDeriv r.1 p.eval 0)
      (fun r ↦ iteratedDeriv r.1 p.eval 1) = p := by
  have hmem : p ∈ Polynomial.degreeLT ℝ (2 * m + 2) := by
    by_cases h0 : p = 0
    · simp [h0]
    · rw [Polynomial.mem_degreeLT, Polynomial.degree_eq_natDegree h0]
      exact_mod_cast Nat.lt_succ_of_le hp
  have heq : (fun r : Fin (m + 1) ↦ iteratedDeriv r.1 p.eval 0,
      fun r : Fin (m + 1) ↦ iteratedDeriv r.1 p.eval 1) =
      hermiteJetEquiv m ⟨p, hmem⟩ := by
    ext r <;> simp [hermiteJetEquiv, hermiteJetLinearMap, iteratedDeriv_polynomial_eval]
  unfold hermiteUnitPoly
  rw [heq, LinearEquiv.symm_apply_apply]

private theorem abs_polynomial_eval_le_sum_abs_coeff (p : Polynomial ℝ) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |p.eval x| ≤ ∑ i ∈ Finset.range (p.natDegree + 1), |p.coeff i| := by
  rw [Polynomial.eval_eq_sum_range]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [abs_mul, abs_pow, abs_of_nonneg hx.1]
  exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hx.1 hx.2)

/-- Uniform sup-norm stability bound for `hermiteUnitPoly m` on `[0, 1]` in terms of the $\ell^1$
norm of the endpoint jets. -/
theorem exists_hermiteUnitPoly_bound (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v₀ v₁ (x : ℝ), x ∈ Set.Icc (0 : ℝ) 1 →
      |(hermiteUnitPoly m v₀ v₁).eval x| ≤ C * (∑ r : Fin (m + 1), (|v₀ r| + |v₁ r|)) := by
  let polyL1 : Polynomial ℝ → ℝ := fun p ↦ ∑ i ∈ Finset.range (p.natDegree + 1), |p.coeff i|
  let C : ℝ := ∑ r : Fin (m + 1),
    (polyL1 (hermiteUnitPoly m (Pi.single r 1) 0) +
      polyL1 (hermiteUnitPoly m 0 (Pi.single r 1)))
  have hpolyL1_nn (p : Polynomial ℝ) : 0 ≤ polyL1 p :=
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hC_nn : 0 ≤ C :=
    Finset.sum_nonneg fun r _ ↦ add_nonneg (hpolyL1_nn _) (hpolyL1_nn _)
  refine ⟨C, hC_nn, fun v₀ v₁ x hx ↦ ?_⟩
  have hlin : hermiteUnitPoly m v₀ v₁ =
      ∑ r : Fin (m + 1),
        (v₀ r • hermiteUnitPoly m (Pi.single r 1) 0 +
          v₁ r • hermiteUnitPoly m 0 (Pi.single r 1)) := by
    have hv : (v₀, v₁) =
        ∑ r : Fin (m + 1),
          (v₀ r • (Pi.single r (1 : ℝ), (0 : Fin (m + 1) → ℝ)) +
            v₁ r • ((0 : Fin (m + 1) → ℝ), Pi.single r (1 : ℝ))) := by
      ext r <;> simp [Prod.fst_sum, Prod.snd_sum, Pi.single_apply]
    change ((hermiteJetEquiv m).symm (v₀, v₁)).1 = _
    rw [hv, map_sum, Submodule.coe_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [map_add, map_smul, map_smul]
    rfl
  rw [hlin, ← Polynomial.coe_evalRingHom, map_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun r _ ↦ ?_
  rw [Polynomial.coe_evalRingHom, Polynomial.eval_add, Polynomial.eval_smul, Polynomial.eval_smul,
    smul_eq_mul, smul_eq_mul]
  have hterm0 : polyL1 (hermiteUnitPoly m (Pi.single r 1) 0) ≤ C := by
    have hle := Finset.single_le_sum (f := fun s : Fin (m + 1) ↦
      polyL1 (hermiteUnitPoly m (Pi.single s 1) 0) +
        polyL1 (hermiteUnitPoly m 0 (Pi.single s 1)))
      (fun s _ ↦ add_nonneg (hpolyL1_nn _) (hpolyL1_nn _)) (Finset.mem_univ r)
    linarith [hpolyL1_nn (hermiteUnitPoly m 0 (Pi.single r 1))]
  have hterm1 : polyL1 (hermiteUnitPoly m 0 (Pi.single r 1)) ≤ C := by
    have hle := Finset.single_le_sum (f := fun s : Fin (m + 1) ↦
      polyL1 (hermiteUnitPoly m (Pi.single s 1) 0) +
        polyL1 (hermiteUnitPoly m 0 (Pi.single s 1)))
      (fun s _ ↦ add_nonneg (hpolyL1_nn _) (hpolyL1_nn _)) (Finset.mem_univ r)
    linarith [hpolyL1_nn (hermiteUnitPoly m (Pi.single r 1) 0)]
  calc |v₀ r * (hermiteUnitPoly m (Pi.single r 1) 0).eval x +
          v₁ r * (hermiteUnitPoly m 0 (Pi.single r 1)).eval x|
      ≤ |v₀ r * (hermiteUnitPoly m (Pi.single r 1) 0).eval x| +
          |v₁ r * (hermiteUnitPoly m 0 (Pi.single r 1)).eval x| := abs_add_le _ _
    _ = |v₀ r| * |(hermiteUnitPoly m (Pi.single r 1) 0).eval x| +
          |v₁ r| * |(hermiteUnitPoly m 0 (Pi.single r 1)).eval x| := by rw [abs_mul, abs_mul]
    _ ≤ |v₀ r| * polyL1 (hermiteUnitPoly m (Pi.single r 1) 0) +
          |v₁ r| * polyL1 (hermiteUnitPoly m 0 (Pi.single r 1)) :=
        add_le_add
          (mul_le_mul_of_nonneg_left (abs_polynomial_eval_le_sum_abs_coeff _ hx) (abs_nonneg _))
          (mul_le_mul_of_nonneg_left (abs_polynomial_eval_le_sum_abs_coeff _ hx) (abs_nonneg _))
    _ ≤ |v₀ r| * C + |v₁ r| * C :=
        add_le_add (mul_le_mul_of_nonneg_left hterm0 (abs_nonneg _))
          (mul_le_mul_of_nonneg_left hterm1 (abs_nonneg _))
    _ = C * (|v₀ r| + |v₁ r|) := by ring

/-! ### 3. Dyadic $C^m$ Hermite splines on `[0, 1]` with step `2 ^ (-n)` -/

private theorem contDiff_poly_eval (p : Polynomial ℝ) (n : WithTop ℕ∞) :
    ContDiff ℝ n (fun x : ℝ ↦ p.eval x) := by
  have heq : (fun x : ℝ ↦ p.eval x) =
      fun x : ℝ ↦ ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * x ^ i :=
    funext fun x ↦ p.eval_eq_sum_range x
  rw [heq]
  exact ContDiff.sum fun i _ ↦ contDiff_const.mul (contDiff_id.pow i)

private theorem natDegree_comp_affine_le (p : Polynomial ℝ) (a b : ℝ) :
    (p.comp (Polynomial.C a * Polynomial.X + Polynomial.C b)).natDegree ≤ p.natDegree := by
  refine Polynomial.natDegree_comp_le.trans ?_
  have hlin : (Polynomial.C a * Polynomial.X + Polynomial.C b).natDegree ≤ 1 :=
    (Polynomial.natDegree_add_le _ _).trans
      (max_le ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)) (by simp))
  simpa using Nat.mul_le_mul_left p.natDegree hlin

private theorem two_pow_mul_zpow_neg (n : ℕ) : (2 : ℝ) ^ n * (2 : ℝ) ^ (-(n : ℤ)) = 1 := by
  rw [zpow_neg, zpow_natCast, mul_inv_cancel₀ (by positivity)]

private theorem natCast_two_pow_mul_zpow_neg (n : ℕ) :
    ((2 ^ n : ℕ) : ℝ) * (2 : ℝ) ^ (-(n : ℤ)) = 1 := by
  push_cast; exact two_pow_mul_zpow_neg n

private theorem iteratedDeriv_eq_of_eqOn {m r : ℕ} {s : Set ℝ} {f g : ℝ → ℝ} {x : ℝ}
    (hs : UniqueDiffOn ℝ s) (hf : ContDiff ℝ m f) (hg : ContDiff ℝ m g)
    (hr : r ≤ m) (hx : x ∈ s) (heq : ∀ y ∈ s, f y = g y) :
    iteratedDeriv r f x = iteratedDeriv r g x := by
  have hcf : ContDiffAt ℝ r f x := (hf.of_le (by exact_mod_cast hr)).contDiffAt
  have hcg : ContDiffAt ℝ r g x := (hg.of_le (by exact_mod_cast hr)).contDiffAt
  rw [← iteratedDerivWithin_eq_iteratedDeriv hs hcf hx,
    ← iteratedDerivWithin_eq_iteratedDeriv hs hcg hx]
  exact iteratedDerivWithin_congr heq hx

private theorem iteratedDeriv_comp_affine {r : ℕ} {f : ℝ → ℝ} (hf : ContDiff ℝ r f)
    (a b x : ℝ) :
    iteratedDeriv r (fun y : ℝ ↦ f (a * y + b)) x = a ^ r * iteratedDeriv r f (a * x + b) := by
  have hf_shift : ContDiff ℝ r (fun z : ℝ ↦ f (z + b)) :=
    hf.comp (contDiff_id.add contDiff_const)
  have h1 := congrFun (iteratedDeriv_comp_const_mul hf_shift a) x
  have h2 := congrFun (iteratedDeriv_comp_add_const (n := r) (f := f) (s := b)) (a * x)
  simpa only [h2] using h1

private theorem iteratedDeriv_pow_zero (r j : ℕ) :
    iteratedDeriv r (fun x : ℝ ↦ x ^ j) 0 = if r = j then (j.factorial : ℝ) else 0 := by
  induction r generalizing j with
  | zero => cases j <;> simp [iteratedDeriv_zero]
  | succ r ih =>
    rw [iteratedDeriv_succ']
    cases j with
    | zero =>
      have hd : deriv (fun _ : ℝ ↦ (1 : ℝ)) = fun _ ↦ 0 := funext fun _ ↦ deriv_const _ _
      simp [hd]
    | succ j =>
      have hd : deriv (fun x : ℝ ↦ x ^ (j + 1)) = fun x : ℝ ↦ ((j + 1 : ℕ) : ℝ) * x ^ j :=
        funext fun x ↦ by simp [(hasDerivAt_pow (j + 1) x).deriv]
      rw [hd, iteratedDeriv_const_mul_field, ih j]
      by_cases h : r = j
      · subst h; simp [Nat.factorial_succ, mul_comm]
      · simp [h]

private def taylorPoly (m : ℕ) (a : ℝ) (v : Fin (m + 1) → ℝ) : Polynomial ℝ :=
  ∑ r : Fin (m + 1),
    Polynomial.C (v r / (r.1.factorial : ℝ)) * (Polynomial.X - Polynomial.C a) ^ r.1

private theorem natDegree_taylorPoly_le (m : ℕ) (a : ℝ) (v : Fin (m + 1) → ℝ) :
    (taylorPoly m a v).natDegree ≤ m := by
  refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun r _ ↦ ?_)
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
  exact Nat.le_of_lt_succ r.2

private theorem taylorPoly_zero (m : ℕ) (a : ℝ) : taylorPoly m a 0 = 0 := by
  simp [taylorPoly]

private theorem taylorPoly_add (m : ℕ) (a : ℝ) (v w : Fin (m + 1) → ℝ) :
    taylorPoly m a (v + w) = taylorPoly m a v + taylorPoly m a w := by
  unfold taylorPoly
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun r _ ↦ by simp only [Pi.add_apply, add_div, map_add, add_mul]

private theorem taylorPoly_smul (m : ℕ) (a : ℝ) (c : ℝ) (v : Fin (m + 1) → ℝ) :
    taylorPoly m a (c • v) = c • taylorPoly m a v := by
  unfold taylorPoly
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun r _ ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, mul_div_assoc, Polynomial.smul_eq_C_mul, map_mul,
      mul_assoc]

private theorem iteratedDeriv_taylorPoly (m : ℕ) (a : ℝ) (v : Fin (m + 1) → ℝ) (r : Fin (m + 1)) :
    iteratedDeriv r.1 (taylorPoly m a v).eval a = v r := by
  have heval : (fun x : ℝ ↦ (taylorPoly m a v).eval x) =
      ∑ j : Fin (m + 1), fun x : ℝ ↦ (v j / (j.1.factorial : ℝ)) * (x - a) ^ j.1 := by
    ext x
    unfold taylorPoly
    rw [← Polynomial.coe_evalRingHom, map_sum, Finset.sum_apply]
    simp [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C]
  rw [heval, iteratedDeriv_sum (I := Finset.univ) fun j _ ↦
    (contDiff_const.mul ((contDiff_id.sub contDiff_const).pow j.1)).contDiffAt]
  have hterm (j : Fin (m + 1)) :
      iteratedDeriv r.1 (fun x : ℝ ↦ (v j / (j.1.factorial : ℝ)) * (x - a) ^ j.1) a =
        if r = j then v j else 0 := by
    rw [iteratedDeriv_const_mul_field]
    have hsub : (fun x : ℝ ↦ (x - a) ^ j.1) = fun x : ℝ ↦ (x + (-a)) ^ j.1 := by ext x; ring
    rw [hsub, congrFun (iteratedDeriv_comp_add_const (n := r.1) (f := fun x : ℝ ↦ x ^ j.1)
      (s := -a)) a, add_neg_cancel, iteratedDeriv_pow_zero]
    by_cases hrj : r = j
    · subst hrj
      have hfac : (r.1.factorial : ℝ) ≠ 0 := by positivity
      simp [hfac]
    · have hne : r.1 ≠ j.1 := fun h ↦ hrj (Fin.ext h)
      simp [hrj, hne]
  simp [hterm]

private theorem taylorPoly_eq_of_natDegree_le {m : ℕ} {p : Polynomial ℝ} (hp : p.natDegree ≤ m)
    (a : ℝ) : taylorPoly m a (fun r ↦ iteratedDeriv r.1 p.eval a) = p := by
  set q : Polynomial ℝ := taylorPoly m a (fun r ↦ iteratedDeriv r.1 p.eval a) - p
  have hzero : ∀ r < m + 1, (Polynomial.derivative^[r] q).eval a = 0 := by
    intro r hr
    rw [← congrFun (iteratedDeriv_polynomial_eval q r) a]
    have hq_eval : (fun x : ℝ ↦ q.eval x) =
        (fun x : ℝ ↦ (taylorPoly m a (fun s ↦ iteratedDeriv s.1 p.eval a)).eval x) -
          (fun x : ℝ ↦ p.eval x) := funext fun x ↦ by simp [q]
    rw [hq_eval, iteratedDeriv_sub (contDiff_poly_eval _ _).contDiffAt
      (contDiff_poly_eval _ _).contDiffAt]
    have h1 := iteratedDeriv_taylorPoly m a (fun s ↦ iteratedDeriv s.1 p.eval a) ⟨r, hr⟩
    linarith
  have hdvd := X_sub_C_pow_dvd_of_forall_iterate_derivative_eval_zero q a (m + 1) hzero
  have hq0 : q = 0 := by
    by_contra hne
    have hdeg_le := Polynomial.natDegree_le_of_dvd hdvd hne
    rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one] at hdeg_le
    have hq_deg : q.natDegree ≤ m :=
      (Polynomial.natDegree_sub_le _ _).trans (max_le (natDegree_taylorPoly_le m a _) hp)
    omega
  exact sub_eq_zero.1 hq0

private def cellPoly (m n : ℕ) (jets : Fin (2 ^ n + 1) → Fin (m + 1) → ℝ) (k : ℕ)
    (hk : k < 2 ^ n) : Polynomial ℝ :=
  hermiteUnitPoly m
    (fun r ↦ ((2 : ℝ) ^ (-(n : ℤ))) ^ r.1 * jets ⟨k, by omega⟩ r)
    (fun r ↦ ((2 : ℝ) ^ (-(n : ℤ))) ^ r.1 * jets ⟨k + 1, by omega⟩ r)

private def cellFn (m n : ℕ) (jets : Fin (2 ^ n + 1) → Fin (m + 1) → ℝ) (k : ℕ)
    (hk : k < 2 ^ n) (x : ℝ) : ℝ :=
  (cellPoly m n jets k hk).eval ((2 : ℝ) ^ n * x - (k : ℝ))

private theorem contDiff_cellFn (m n : ℕ) (jets : Fin (2 ^ n + 1) → Fin (m + 1) → ℝ) (k : ℕ)
    (hk : k < 2 ^ n) : ContDiff ℝ m (cellFn m n jets k hk) :=
  (contDiff_poly_eval _ _).comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

private theorem cellFn_zero (m n k : ℕ) (hk : k < 2 ^ n) (x : ℝ) :
    cellFn m n 0 k hk x = 0 := by
  have hp : cellPoly m n 0 k hk = 0 := by
    unfold cellPoly; convert hermiteUnitPoly_zero m using 2 <;> ext r <;> simp
  simp [cellFn, hp]

private theorem cellFn_add (m n k : ℕ) (hk : k < 2 ^ n)
    (j₁ j₂ : Fin (2 ^ n + 1) → Fin (m + 1) → ℝ) (x : ℝ) :
    cellFn m n (j₁ + j₂) k hk x = cellFn m n j₁ k hk x + cellFn m n j₂ k hk x := by
  have hp : cellPoly m n (j₁ + j₂) k hk = cellPoly m n j₁ k hk + cellPoly m n j₂ k hk := by
    unfold cellPoly; rw [← hermiteUnitPoly_add]; congr 1 <;> ext r <;> simp [mul_add]
  simp [cellFn, hp]

private theorem cellFn_smul (m n k : ℕ) (hk : k < 2 ^ n) (c : ℝ)
    (j : Fin (2 ^ n + 1) → Fin (m + 1) → ℝ) (x : ℝ) :
    cellFn m n (c • j) k hk x = c * cellFn m n j k hk x := by
  have hp : cellPoly m n (c • j) k hk = c • cellPoly m n j k hk := by
    unfold cellPoly; rw [← hermiteUnitPoly_smul]; congr 1 <;> ext r <;> simp [mul_left_comm]
  simp [cellFn, hp]

private theorem iteratedDeriv_cellFn_left (m n : ℕ)
    (jets : Fin (2 ^ n + 1) → Fin (m + 1) → ℝ) (k : ℕ) (hk : k < 2 ^ n) (r : Fin (m + 1)) :
    iteratedDeriv r.1 (cellFn m n jets k hk) ((k : ℝ) * (2 : ℝ) ^ (-(n : ℤ))) =
      jets ⟨k, by omega⟩ r := by
  have hfn : cellFn m n jets k hk =
      fun x ↦ (cellPoly m n jets k hk).eval ((2 : ℝ) ^ n * x + (-(k : ℝ))) :=
    funext fun x ↦ by simp [cellFn, sub_eq_add_neg]
  rw [hfn, iteratedDeriv_comp_affine (contDiff_poly_eval _ _)]
  have harg : (2 : ℝ) ^ n * ((k : ℝ) * (2 : ℝ) ^ (-(n : ℤ))) + -(k : ℝ) = 0 := by
    calc (2 : ℝ) ^ n * ((k : ℝ) * (2 : ℝ) ^ (-(n : ℤ))) + -(k : ℝ)
        = (k : ℝ) * ((2 : ℝ) ^ n * (2 : ℝ) ^ (-(n : ℤ))) - (k : ℝ) := by ring
      _ = 0 := by rw [two_pow_mul_zpow_neg]; ring
  rw [harg]
  unfold cellPoly
  rw [iteratedDeriv_hermiteUnitPoly_zero, ← mul_assoc, ← mul_pow, two_pow_mul_zpow_neg,
    one_pow, one_mul]

private theorem iteratedDeriv_cellFn_right (m n : ℕ)
    (jets : Fin (2 ^ n + 1) → Fin (m + 1) → ℝ) (k : ℕ) (hk : k < 2 ^ n) (r : Fin (m + 1)) :
    iteratedDeriv r.1 (cellFn m n jets k hk) (((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(n : ℤ))) =
      jets ⟨k + 1, by omega⟩ r := by
  have hfn : cellFn m n jets k hk =
      fun x ↦ (cellPoly m n jets k hk).eval ((2 : ℝ) ^ n * x + (-(k : ℝ))) :=
    funext fun x ↦ by simp [cellFn, sub_eq_add_neg]
  rw [hfn, iteratedDeriv_comp_affine (contDiff_poly_eval _ _)]
  have harg : (2 : ℝ) ^ n * (((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(n : ℤ))) + -(k : ℝ) = 1 := by
    push_cast
    calc (2 : ℝ) ^ n * (((k : ℝ) + 1) * (2 : ℝ) ^ (-(n : ℤ))) + -(k : ℝ)
        = ((k : ℝ) + 1) * ((2 : ℝ) ^ n * (2 : ℝ) ^ (-(n : ℤ))) - (k : ℝ) := by ring
      _ = 1 := by rw [two_pow_mul_zpow_neg]; ring
  rw [harg]
  unfold cellPoly
  rw [iteratedDeriv_hermiteUnitPoly_one, ← mul_assoc, ← mul_pow, two_pow_mul_zpow_neg,
    one_pow, one_mul]

private def gluePrefix (m n : ℕ) (jets : Fin (2 ^ n + 1) → Fin (m + 1) → ℝ) :
    ∀ K : ℕ, K ≤ 2 ^ n → ℝ → ℝ
  | 0, _ => fun x ↦ (taylorPoly m 0 (jets ⟨0, Nat.succ_pos _⟩)).eval x
  | K + 1, hK => fun x ↦
      if x ≤ (K : ℝ) * (2 : ℝ) ^ (-(n : ℤ)) then gluePrefix m n jets K (by omega) x
      else cellFn m n jets K (by omega) x

private theorem contDiff_and_iteratedDeriv_gluePrefix (m n : ℕ)
    (jets : Fin (2 ^ n + 1) → Fin (m + 1) → ℝ) (K : ℕ) (hK : K ≤ 2 ^ n) :
    ContDiff ℝ m (gluePrefix m n jets K hK) ∧
      ∀ (j : ℕ) (hj : j ≤ K) (r : Fin (m + 1)),
        iteratedDeriv r.1 (gluePrefix m n jets K hK) ((j : ℝ) * (2 : ℝ) ^ (-(n : ℤ))) =
          jets ⟨j, by omega⟩ r := by
  induction K with
  | zero =>
    refine ⟨contDiff_poly_eval _ _, fun j hj r ↦ ?_⟩
    obtain rfl := Nat.eq_zero_of_le_zero hj
    simpa [gluePrefix] using iteratedDeriv_taylorPoly m 0 (jets ⟨0, Nat.succ_pos _⟩) r
  | succ K ih =>
    rcases ih (by omega) with ⟨hcd_K, hder_K⟩
    have hcd_cell := contDiff_cellFn m n jets K (by omega)
    have hmatch : ∀ r ≤ m,
        iteratedDeriv r (gluePrefix m n jets K (by omega)) ((K : ℝ) * (2 : ℝ) ^ (-(n : ℤ))) =
          iteratedDeriv r (cellFn m n jets K (by omega)) ((K : ℝ) * (2 : ℝ) ^ (-(n : ℤ))) := by
      intro r hr
      rw [hder_K K le_rfl ⟨r, Nat.lt_succ_of_le hr⟩,
        iteratedDeriv_cellFn_left m n jets K (by omega) ⟨r, Nat.lt_succ_of_le hr⟩]
    refine ⟨contDiff_piecewise_glue hcd_K hcd_cell hmatch, fun j hj r ↦ ?_⟩
    change iteratedDeriv r.1
      (fun y ↦ if y ≤ (K : ℝ) * (2 : ℝ) ^ (-(n : ℤ)) then gluePrefix m n jets K (by omega) y
        else cellFn m n jets K (by omega) y) ((j : ℝ) * (2 : ℝ) ^ (-(n : ℤ))) = _
    rw [iteratedDeriv_piecewise_glue hcd_K hcd_cell hmatch (Nat.le_of_lt_succ r.2)]
    by_cases hjK : j ≤ K
    · have hle : (j : ℝ) * (2 : ℝ) ^ (-(n : ℤ)) ≤ (K : ℝ) * (2 : ℝ) ^ (-(n : ℤ)) :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.2 hjK) (by positivity)
      simp only [hle, ↓reduceIte]
      exact hder_K j hjK r
    · have hj_eq : j = K + 1 := by omega
      subst hj_eq
      have hlt : (K : ℝ) * (2 : ℝ) ^ (-(n : ℤ)) < ((K + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(n : ℤ)) :=
        mul_lt_mul_of_pos_right (Nat.cast_lt.2 (Nat.lt_succ_self K)) (by positivity)
      simp only [not_le_of_gt hlt, ↓reduceIte]
      exact iteratedDeriv_cellFn_right m n jets K (by omega) r

/-- Dyadic $C^m$ Hermite spline on `[0, 1]` with mesh step `2 ^ (-n)` interpolating the `m`-jet
`jets k` at each dyadic knot `k * 2 ^ (-n)` (`0 ≤ k ≤ 2 ^ n`), extended by the degree-`≤ m` Taylor
polynomials at `0` on `(-∞, 0]` and at `1` on `[1, ∞)`. -/
def dyadicHermiteSpline (m n : ℕ) (jets : Fin (2 ^ n + 1) → Fin (m + 1) → ℝ) (x : ℝ) : ℝ :=
  if x ≤ 1 then gluePrefix m n jets (2 ^ n) le_rfl x
  else (taylorPoly m 1 (jets ⟨2 ^ n, Nat.lt_succ_self _⟩)).eval x

/-- Every dyadic Hermite spline `dyadicHermiteSpline m n jets` is globally $C^m$ on `ℝ`. -/
theorem contDiff_dyadicHermiteSpline (m n : ℕ) (jets : Fin (2 ^ n + 1) → Fin (m + 1) → ℝ) :
    ContDiff ℝ m (dyadicHermiteSpline m n jets) := by
  rcases contDiff_and_iteratedDeriv_gluePrefix m n jets (2 ^ n) le_rfl with ⟨hcd, hder⟩
  refine contDiff_piecewise_glue hcd (contDiff_poly_eval _ _) fun r hr ↦ ?_
  have hl := hder (2 ^ n) le_rfl ⟨r, Nat.lt_succ_of_le hr⟩
  rw [natCast_two_pow_mul_zpow_neg] at hl
  rw [hl, iteratedDeriv_taylorPoly m 1 (jets ⟨2 ^ n, Nat.lt_succ_self _⟩)
    ⟨r, Nat.lt_succ_of_le hr⟩]

/-- At every dyadic knot `k * 2 ^ (-n)` (`k : Fin (2 ^ n + 1)`), the `r`-th derivative of
`dyadicHermiteSpline m n jets` equals `jets k r`. -/
theorem iteratedDeriv_dyadicHermiteSpline_knot (m n : ℕ)
    (jets : Fin (2 ^ n + 1) → Fin (m + 1) → ℝ) (k : Fin (2 ^ n + 1)) (r : Fin (m + 1)) :
    iteratedDeriv r.1 (dyadicHermiteSpline m n jets) ((k.1 : ℝ) * (2 : ℝ) ^ (-(n : ℤ))) =
      jets k r := by
  rcases contDiff_and_iteratedDeriv_gluePrefix m n jets (2 ^ n) le_rfl with ⟨hcd, hder⟩
  have hmatch : ∀ s ≤ m,
      iteratedDeriv s (gluePrefix m n jets (2 ^ n) le_rfl) 1 =
        iteratedDeriv s (taylorPoly m 1 (jets ⟨2 ^ n, Nat.lt_succ_self _⟩)).eval 1 := by
    intro s hs
    have hl := hder (2 ^ n) le_rfl ⟨s, Nat.lt_succ_of_le hs⟩
    rw [natCast_two_pow_mul_zpow_neg] at hl
    rw [hl, iteratedDeriv_taylorPoly m 1 (jets ⟨2 ^ n, Nat.lt_succ_self _⟩)
      ⟨s, Nat.lt_succ_of_le hs⟩]
  unfold dyadicHermiteSpline
  rw [iteratedDeriv_piecewise_glue hcd (contDiff_poly_eval _ _) hmatch (Nat.le_of_lt_succ r.2)]
  have hle : (k.1 : ℝ) * (2 : ℝ) ^ (-(n : ℤ)) ≤ 1 := by
    rw [← natCast_two_pow_mul_zpow_neg n]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Nat.le_of_lt_succ k.2)) (by positivity)
  simp only [hle, ↓reduceIte]
  exact hder k.1 (Nat.le_of_lt_succ k.2) r

private theorem gluePrefix_zero (m n K : ℕ) (hK : K ≤ 2 ^ n) (x : ℝ) :
    gluePrefix m n 0 K hK x = 0 := by
  induction K with
  | zero => simp [gluePrefix, taylorPoly_zero]
  | succ K ih =>
    unfold gluePrefix; split_ifs
    · exact ih (by omega)
    · exact cellFn_zero m n K (by omega) x

private theorem gluePrefix_add (m n K : ℕ) (hK : K ≤ 2 ^ n)
    (j₁ j₂ : Fin (2 ^ n + 1) → Fin (m + 1) → ℝ) (x : ℝ) :
    gluePrefix m n (j₁ + j₂) K hK x = gluePrefix m n j₁ K hK x + gluePrefix m n j₂ K hK x := by
  induction K with
  | zero => simp [gluePrefix, taylorPoly_add]
  | succ K ih =>
    unfold gluePrefix; split_ifs
    · exact ih (by omega)
    · exact cellFn_add m n K (by omega) j₁ j₂ x

private theorem gluePrefix_smul (m n K : ℕ) (hK : K ≤ 2 ^ n) (c : ℝ)
    (j : Fin (2 ^ n + 1) → Fin (m + 1) → ℝ) (x : ℝ) :
    gluePrefix m n (c • j) K hK x = c * gluePrefix m n j K hK x := by
  induction K with
  | zero => simp [gluePrefix, taylorPoly_smul]
  | succ K ih =>
    unfold gluePrefix; split_ifs
    · exact ih (by omega)
    · exact cellFn_smul m n K (by omega) c j x

/-- Zero jets produce the zero spline. -/
@[simp]
theorem dyadicHermiteSpline_zero (m n : ℕ) : dyadicHermiteSpline m n 0 = 0 := by
  ext x; simp only [Pi.zero_apply, dyadicHermiteSpline]; split_ifs
  · exact gluePrefix_zero m n (2 ^ n) le_rfl x
  · simp [taylorPoly_zero]

/-- Additivity of `dyadicHermiteSpline m n` in the knot jets. -/
theorem dyadicHermiteSpline_add (m n : ℕ)
    (jets₁ jets₂ : Fin (2 ^ n + 1) → Fin (m + 1) → ℝ) :
    dyadicHermiteSpline m n (jets₁ + jets₂) =
      dyadicHermiteSpline m n jets₁ + dyadicHermiteSpline m n jets₂ := by
  ext x; simp only [Pi.add_apply, dyadicHermiteSpline]; split_ifs
  · exact gluePrefix_add m n (2 ^ n) le_rfl jets₁ jets₂ x
  · simp [taylorPoly_add]

/-- Scalar homogeneity of `dyadicHermiteSpline m n` in the knot jets. -/
theorem dyadicHermiteSpline_smul (m n : ℕ) (c : ℝ)
    (jets : Fin (2 ^ n + 1) → Fin (m + 1) → ℝ) :
    dyadicHermiteSpline m n (c • jets) = c • dyadicHermiteSpline m n jets := by
  ext x; simp only [Pi.smul_apply, smul_eq_mul, dyadicHermiteSpline]; split_ifs
  · exact gluePrefix_smul m n (2 ^ n) le_rfl c jets x
  · simp [taylorPoly_smul]

private theorem gluePrefix_of_le_zero (m n K : ℕ) (hK : K ≤ 2 ^ n)
    (jets : Fin (2 ^ n + 1) → Fin (m + 1) → ℝ) {x : ℝ} (hx : x ≤ 0) :
    gluePrefix m n jets K hK x = (taylorPoly m 0 (jets ⟨0, Nat.succ_pos _⟩)).eval x := by
  induction K with
  | zero => rfl
  | succ K ih =>
    unfold gluePrefix
    have hle : x ≤ (K : ℝ) * (2 : ℝ) ^ (-(n : ℤ)) := hx.trans (by positivity)
    simp only [hle, ↓reduceIte]
    exact ih (by omega)

private theorem dyadicHermiteSpline_of_le_zero (m n : ℕ)
    (jets : Fin (2 ^ n + 1) → Fin (m + 1) → ℝ) {x : ℝ} (hx : x ≤ 0) :
    dyadicHermiteSpline m n jets x = (taylorPoly m 0 (jets ⟨0, Nat.succ_pos _⟩)).eval x := by
  unfold dyadicHermiteSpline
  simp only [hx.trans zero_le_one, ↓reduceIte]
  exact gluePrefix_of_le_zero m n (2 ^ n) le_rfl jets hx

private theorem dyadicHermiteSpline_of_one_le (m n : ℕ)
    (jets : Fin (2 ^ n + 1) → Fin (m + 1) → ℝ) {x : ℝ} (hx : 1 ≤ x) :
    dyadicHermiteSpline m n jets x =
      (taylorPoly m 1 (jets ⟨2 ^ n, Nat.lt_succ_self _⟩)).eval x := by
  rcases eq_or_lt_of_le hx with rfl | hgt
  · have hl := iteratedDeriv_dyadicHermiteSpline_knot m n jets ⟨2 ^ n, Nat.lt_succ_self _⟩
      ⟨0, Nat.succ_pos m⟩
    have hr := iteratedDeriv_taylorPoly m 1 (jets ⟨2 ^ n, Nat.lt_succ_self _⟩) ⟨0, Nat.succ_pos m⟩
    rw [natCast_two_pow_mul_zpow_neg, iteratedDeriv_zero] at hl
    rw [iteratedDeriv_zero] at hr
    exact hl.trans hr.symm
  · unfold dyadicHermiteSpline
    simp only [not_le_of_gt hgt, ↓reduceIte]

private theorem gluePrefix_on_cell_gt (m n : ℕ) (jets : Fin (2 ^ n + 1) → Fin (m + 1) → ℝ)
    {k : ℕ} (hk : k < 2 ^ n) (K : ℕ) (hK : K ≤ 2 ^ n) (hkK : k + 1 ≤ K) {x : ℝ}
    (hx_lo : (k : ℝ) * (2 : ℝ) ^ (-(n : ℤ)) < x)
    (hx_hi : x ≤ ((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(n : ℤ))) :
    gluePrefix m n jets K hK x = cellFn m n jets k hk x := by
  induction K with
  | zero => omega
  | succ K ih =>
    unfold gluePrefix
    by_cases hEq : K = k
    · subst hEq; simp only [not_le_of_gt hx_lo, ↓reduceIte]
    · have hle : x ≤ (K : ℝ) * (2 : ℝ) ^ (-(n : ℤ)) :=
        hx_hi.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (by omega)) (by positivity))
      simp only [hle, ↓reduceIte]
      exact ih (by omega) (by omega)

/-- On each closed dyadic subinterval `[k * 2 ^ (-n), (k + 1) * 2 ^ (-n)]` (`k < 2 ^ n`),
`dyadicHermiteSpline m n jets` agrees with the rescaled reference Hermite polynomial. -/
theorem dyadicHermiteSpline_on_cell (m n : ℕ) (jets : Fin (2 ^ n + 1) → Fin (m + 1) → ℝ)
    {k : ℕ} (hk : k < 2 ^ n) {x : ℝ}
    (hx : x ∈ Set.Icc ((k : ℝ) * (2 : ℝ) ^ (-(n : ℤ)))
      (((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(n : ℤ)))) :
    dyadicHermiteSpline m n jets x =
      (hermiteUnitPoly m
        (fun r ↦ ((2 : ℝ) ^ (-(n : ℤ))) ^ r.1 * jets ⟨k, by omega⟩ r)
        (fun r ↦ ((2 : ℝ) ^ (-(n : ℤ))) ^ r.1 * jets ⟨k + 1, by omega⟩ r)).eval
        ((2 : ℝ) ^ n * x - (k : ℝ)) := by
  rcases eq_or_lt_of_le hx.1 with rfl | hgt
  · have hl := iteratedDeriv_dyadicHermiteSpline_knot m n jets ⟨k, by omega⟩ ⟨0, Nat.succ_pos m⟩
    have hr := iteratedDeriv_cellFn_left m n jets k hk ⟨0, Nat.succ_pos m⟩
    rw [iteratedDeriv_zero] at hl hr
    exact hl.trans hr.symm
  · have hx1 : x ≤ 1 := by
      rw [← natCast_two_pow_mul_zpow_neg n]
      exact hx.2.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (by omega)) (by positivity))
    unfold dyadicHermiteSpline
    simp only [hx1, ↓reduceIte]
    exact gluePrefix_on_cell_gt m n jets hk (2 ^ n) le_rfl (by omega) hgt hx.2

/-- If two dyadic Hermite splines agree pointwise on `[0, 1]`, their knot jets are equal. -/
theorem dyadicHermiteSpline_injective_Icc {m n : ℕ}
    {jets₁ jets₂ : Fin (2 ^ n + 1) → Fin (m + 1) → ℝ}
    (h : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      dyadicHermiteSpline m n jets₁ x = dyadicHermiteSpline m n jets₂ x) :
    jets₁ = jets₂ := by
  ext k r
  have hx_mem : (k.1 : ℝ) * (2 : ℝ) ^ (-(n : ℤ)) ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨by positivity, ?_⟩
    rw [← natCast_two_pow_mul_zpow_neg n]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Nat.le_of_lt_succ k.2)) (by positivity)
  rw [← iteratedDeriv_dyadicHermiteSpline_knot m n jets₁ k r,
    ← iteratedDeriv_dyadicHermiteSpline_knot m n jets₂ k r]
  exact iteratedDeriv_eq_of_eqOn (uniqueDiffOn_Icc zero_lt_one)
    (contDiff_dyadicHermiteSpline m n jets₁) (contDiff_dyadicHermiteSpline m n jets₂)
    (Nat.le_of_lt_succ r.2) hx_mem h

/-- If the left boundary jet `jets 0` vanishes, then `dyadicHermiteSpline m n jets` vanishes on
`(-∞, 0]`. -/
theorem dyadicHermiteSpline_eq_zero_of_le_zero {m n : ℕ}
    {jets : Fin (2 ^ n + 1) → Fin (m + 1) → ℝ}
    (h0 : jets ⟨0, Nat.succ_pos _⟩ = 0) {x : ℝ} (hx : x ≤ 0) :
    dyadicHermiteSpline m n jets x = 0 := by
  rw [dyadicHermiteSpline_of_le_zero m n jets hx, h0, taylorPoly_zero, Polynomial.eval_zero]

/-- If the right boundary jet `jets (2 ^ n)` vanishes, then `dyadicHermiteSpline m n jets` vanishes
on `[1, ∞)`. -/
theorem dyadicHermiteSpline_eq_zero_of_one_le {m n : ℕ}
    {jets : Fin (2 ^ n + 1) → Fin (m + 1) → ℝ}
    (h1 : jets ⟨2 ^ n, Nat.lt_succ_self _⟩ = 0) {x : ℝ} (hx : 1 ≤ x) :
    dyadicHermiteSpline m n jets x = 0 := by
  rw [dyadicHermiteSpline_of_one_le m n jets hx, h1, taylorPoly_zero, Polynomial.eval_zero]

/-- If the jets at both endpoints of the `k`-th dyadic subinterval vanish, then
`dyadicHermiteSpline m n jets` vanishes on `[k * 2 ^ (-n), (k + 1) * 2 ^ (-n)]`. -/
theorem dyadicHermiteSpline_eq_zero_on_interval {m n : ℕ}
    {jets : Fin (2 ^ n + 1) → Fin (m + 1) → ℝ} {k : ℕ} (hk : k < 2 ^ n)
    (hL : jets ⟨k, by omega⟩ = 0) (hR : jets ⟨k + 1, by omega⟩ = 0) {x : ℝ}
    (hx : x ∈ Set.Icc ((k : ℝ) * (2 : ℝ) ^ (-(n : ℤ)))
      (((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(n : ℤ)))) :
    dyadicHermiteSpline m n jets x = 0 := by
  rw [dyadicHermiteSpline_on_cell m n jets hk hx]
  have hp : hermiteUnitPoly m
      (fun r ↦ ((2 : ℝ) ^ (-(n : ℤ))) ^ r.1 * jets ⟨k, by omega⟩ r)
      (fun r ↦ ((2 : ℝ) ^ (-(n : ℤ))) ^ r.1 * jets ⟨k + 1, by omega⟩ r) = 0 := by
    convert hermiteUnitPoly_zero m using 2 <;> ext r <;> simp [hL, hR]
  rw [hp, Polynomial.eval_zero]

private theorem exists_dyadic_cell (n : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ∃ k : ℕ, k < 2 ^ n ∧
      x ∈ Set.Icc ((k : ℝ) * (2 : ℝ) ^ (-(n : ℤ)))
        (((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(n : ℤ))) := by
  rcases eq_or_lt_of_le hx.2 with rfl | hlt
  · refine ⟨2 ^ n - 1, Nat.sub_lt (Nat.two_pow_pos n) zero_lt_one, ?_, ?_⟩
    · rw [← natCast_two_pow_mul_zpow_neg n]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Nat.sub_le _ _)) (by positivity)
    · rw [Nat.sub_add_cancel Nat.one_le_two_pow, natCast_two_pow_mul_zpow_neg]
  · set k : ℕ := Nat.floor ((2 : ℝ) ^ n * x)
    have hnn : 0 ≤ (2 : ℝ) ^ n * x := mul_nonneg (by positivity) hx.1
    have hlt_pow : (2 : ℝ) ^ n * x < (2 : ℝ) ^ n := by
      simpa using mul_lt_mul_of_pos_left hlt (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)
    have hk_lt : k < 2 ^ n := by
      have : (k : ℝ) < ((2 ^ n : ℕ) : ℝ) := (Nat.floor_le hnn).trans_lt (by simpa using hlt_pow)
      exact_mod_cast this
    refine ⟨k, hk_lt, ?_, ?_⟩
    · calc (k : ℝ) * (2 : ℝ) ^ (-(n : ℤ))
          ≤ ((2 : ℝ) ^ n * x) * (2 : ℝ) ^ (-(n : ℤ)) :=
            mul_le_mul_of_nonneg_right (Nat.floor_le hnn) (by positivity)
        _ = x * ((2 : ℝ) ^ n * (2 : ℝ) ^ (-(n : ℤ))) := by ring
        _ = x := by rw [two_pow_mul_zpow_neg, mul_one]
    · push_cast
      calc x = x * ((2 : ℝ) ^ n * (2 : ℝ) ^ (-(n : ℤ))) := by rw [two_pow_mul_zpow_neg, mul_one]
        _ = ((2 : ℝ) ^ n * x) * (2 : ℝ) ^ (-(n : ℤ)) := by ring
        _ ≤ ((k : ℝ) + 1) * (2 : ℝ) ^ (-(n : ℤ)) :=
            mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one _).le (by positivity)

private theorem cell_reproduce_poly {m n k : ℕ} {p : Polynomial ℝ}
    (hp : p.natDegree ≤ 2 * m + 1) {x : ℝ} :
    (hermiteUnitPoly m
      (fun r ↦ ((2 : ℝ) ^ (-(n : ℤ))) ^ r.1 *
        iteratedDeriv r.1 p.eval ((k : ℝ) * (2 : ℝ) ^ (-(n : ℤ))))
      (fun r ↦ ((2 : ℝ) ^ (-(n : ℤ))) ^ r.1 *
        iteratedDeriv r.1 p.eval (((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(n : ℤ))))).eval
      ((2 : ℝ) ^ n * x - (k : ℝ)) = p.eval x := by
  let q : Polynomial ℝ :=
    p.comp (Polynomial.C ((2 : ℝ) ^ (-(n : ℤ))) * Polynomial.X +
      Polynomial.C ((k : ℝ) * (2 : ℝ) ^ (-(n : ℤ))))
  have hq_deg : q.natDegree ≤ 2 * m + 1 := (natDegree_comp_affine_le p _ _).trans hp
  have hq_eval : (fun t : ℝ ↦ q.eval t) =
      fun t : ℝ ↦ p.eval ((2 : ℝ) ^ (-(n : ℤ)) * t + (k : ℝ) * (2 : ℝ) ^ (-(n : ℤ))) :=
    funext fun t ↦ by simp [q, Polynomial.eval_comp]
  have hq0 (r : Fin (m + 1)) :
      iteratedDeriv r.1 q.eval 0 =
        ((2 : ℝ) ^ (-(n : ℤ))) ^ r.1 *
          iteratedDeriv r.1 p.eval ((k : ℝ) * (2 : ℝ) ^ (-(n : ℤ))) := by
    rw [hq_eval, iteratedDeriv_comp_affine (contDiff_poly_eval _ _)]; simp
  have hq1 (r : Fin (m + 1)) :
      iteratedDeriv r.1 q.eval 1 =
        ((2 : ℝ) ^ (-(n : ℤ))) ^ r.1 *
          iteratedDeriv r.1 p.eval (((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(n : ℤ))) := by
    rw [hq_eval, iteratedDeriv_comp_affine (contDiff_poly_eval _ _)]
    have harg : (2 : ℝ) ^ (-(n : ℤ)) * 1 + (k : ℝ) * (2 : ℝ) ^ (-(n : ℤ)) =
        ((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(n : ℤ)) := by push_cast; ring
    rw [harg]
  have hherm : hermiteUnitPoly m
      (fun r ↦ ((2 : ℝ) ^ (-(n : ℤ))) ^ r.1 *
        iteratedDeriv r.1 p.eval ((k : ℝ) * (2 : ℝ) ^ (-(n : ℤ))))
      (fun r ↦ ((2 : ℝ) ^ (-(n : ℤ))) ^ r.1 *
        iteratedDeriv r.1 p.eval (((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(n : ℤ)))) = q := by
    simpa only [hq0, hq1] using hermiteUnitPoly_eq_of_natDegree_le hq_deg
  rw [hherm, congrFun hq_eval ((2 : ℝ) ^ n * x - (k : ℝ))]
  have hargx : (2 : ℝ) ^ (-(n : ℤ)) * ((2 : ℝ) ^ n * x - (k : ℝ)) +
      (k : ℝ) * (2 : ℝ) ^ (-(n : ℤ)) = x := by
    calc (2 : ℝ) ^ (-(n : ℤ)) * ((2 : ℝ) ^ n * x - (k : ℝ)) + (k : ℝ) * (2 : ℝ) ^ (-(n : ℤ))
        = x * ((2 : ℝ) ^ n * (2 : ℝ) ^ (-(n : ℤ))) := by ring
      _ = x := by rw [two_pow_mul_zpow_neg, mul_one]
  rw [hargx]

/-- Exact polynomial reproduction on `[0, 1]`: for any polynomial `p` of degree at most `2 * m + 1`,
the dyadic Hermite spline interpolating `p`'s `m`-jets reproduces `p` everywhere on `[0, 1]`. -/
theorem dyadicHermiteSpline_eq_eval_of_natDegree_le {m n : ℕ} {p : Polynomial ℝ}
    (hp : p.natDegree ≤ 2 * m + 1) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    dyadicHermiteSpline m n
      (fun k r ↦ iteratedDeriv r.1 p.eval ((k.1 : ℝ) * (2 : ℝ) ^ (-(n : ℤ)))) x = p.eval x := by
  rcases exists_dyadic_cell n hx with ⟨k, hk, hxk⟩
  rw [dyadicHermiteSpline_on_cell m n _ hk hxk]
  exact cell_reproduce_poly hp

private theorem eq_dyadicHermiteSpline_of_piecewise_poly {m n : ℕ} {f : ℝ → ℝ}
    (hf : ContDiff ℝ m f)
    (hL : ∃ p : Polynomial ℝ, p.natDegree ≤ m ∧ ∀ x ≤ 0, f x = p.eval x)
    (hR : ∃ p : Polynomial ℝ, p.natDegree ≤ m ∧ ∀ x, 1 ≤ x → f x = p.eval x)
    (hcell : ∀ (k : ℕ), k < 2 ^ n → ∃ p : Polynomial ℝ, p.natDegree ≤ 2 * m + 1 ∧
      ∀ x ∈ Set.Icc ((k : ℝ) * (2 : ℝ) ^ (-(n : ℤ)))
        (((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(n : ℤ))), f x = p.eval x) (x : ℝ) :
    dyadicHermiteSpline m n
      (fun k r ↦ iteratedDeriv r.1 f ((k.1 : ℝ) * (2 : ℝ) ^ (-(n : ℤ)))) x = f x := by
  by_cases hx0 : x ≤ 0
  · rcases hL with ⟨p, hp_deg, hp_eq⟩
    rw [dyadicHermiteSpline_of_le_zero m n _ hx0, hp_eq x hx0]
    have hjet : (fun r : Fin (m + 1) ↦ iteratedDeriv r.1 f ((0 : ℕ) * (2 : ℝ) ^ (-(n : ℤ)))) =
        fun r : Fin (m + 1) ↦ iteratedDeriv r.1 p.eval 0 := by
      ext r; simp only [Nat.cast_zero, zero_mul]
      exact iteratedDeriv_eq_of_eqOn (uniqueDiffOn_Iic 0) hf (contDiff_poly_eval p m)
        (Nat.le_of_lt_succ r.2) Set.self_mem_Iic hp_eq
    change (taylorPoly m 0
      (fun r ↦ iteratedDeriv r.1 f ((0 : ℕ) * (2 : ℝ) ^ (-(n : ℤ))))).eval x = _
    rw [hjet, taylorPoly_eq_of_natDegree_le hp_deg 0]
  · by_cases hx1 : 1 ≤ x
    · rcases hR with ⟨p, hp_deg, hp_eq⟩
      rw [dyadicHermiteSpline_of_one_le m n _ hx1, hp_eq x hx1]
      have hjet : (fun r : Fin (m + 1) ↦ iteratedDeriv r.1 f
            (((2 ^ n : ℕ) : ℝ) * (2 : ℝ) ^ (-(n : ℤ)))) =
          fun r : Fin (m + 1) ↦ iteratedDeriv r.1 p.eval 1 := by
        ext r; rw [natCast_two_pow_mul_zpow_neg]
        exact iteratedDeriv_eq_of_eqOn (uniqueDiffOn_Ici 1) hf (contDiff_poly_eval p m)
          (Nat.le_of_lt_succ r.2) Set.self_mem_Ici hp_eq
      change (taylorPoly m 1 (fun r ↦ iteratedDeriv r.1 f
        (((2 ^ n : ℕ) : ℝ) * (2 : ℝ) ^ (-(n : ℤ))))).eval x = _
      rw [hjet, taylorPoly_eq_of_natDegree_le hp_deg 1]
    · rcases exists_dyadic_cell n ⟨le_of_not_ge hx0, le_of_not_ge hx1⟩ with ⟨k, hk, hxk⟩
      rcases hcell k hk with ⟨p, hp_deg, hp_eq⟩
      rw [dyadicHermiteSpline_on_cell m n _ hk hxk, hp_eq x hxk]
      have hlt : (k : ℝ) * (2 : ℝ) ^ (-(n : ℤ)) < ((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(n : ℤ)) :=
        mul_lt_mul_of_pos_right (Nat.cast_lt.2 (Nat.lt_succ_self k)) (by positivity)
      have hu := uniqueDiffOn_Icc hlt
      have hL_eq (r : Fin (m + 1)) :
          iteratedDeriv r.1 f ((k : ℝ) * (2 : ℝ) ^ (-(n : ℤ))) =
            iteratedDeriv r.1 p.eval ((k : ℝ) * (2 : ℝ) ^ (-(n : ℤ))) :=
        iteratedDeriv_eq_of_eqOn hu hf (contDiff_poly_eval p m) (Nat.le_of_lt_succ r.2)
          (Set.left_mem_Icc.2 hlt.le) hp_eq
      have hR_eq (r : Fin (m + 1)) :
          iteratedDeriv r.1 f (((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(n : ℤ))) =
            iteratedDeriv r.1 p.eval (((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(n : ℤ))) :=
        iteratedDeriv_eq_of_eqOn hu hf (contDiff_poly_eval p m) (Nat.le_of_lt_succ r.2)
          (Set.right_mem_Icc.2 hlt.le) hp_eq
      simpa only [hL_eq, hR_eq] using cell_reproduce_poly (m := m) (n := n) (k := k) hp_deg (x := x)

/-- Explicit dyadic refinement: any spline at level `n₁` equals the spline at any finer level
`n₂ ≥ n₁` whose knot jets are sampled from the coarse spline. -/
theorem dyadicHermiteSpline_refine_eq {m n₁ n₂ : ℕ} (hle : n₁ ≤ n₂)
    (jets : Fin (2 ^ n₁ + 1) → Fin (m + 1) → ℝ) (x : ℝ) :
    dyadicHermiteSpline m n₂
      (fun k r ↦ iteratedDeriv r.1 (dyadicHermiteSpline m n₁ jets)
        ((k.1 : ℝ) * (2 : ℝ) ^ (-(n₂ : ℤ)))) x =
      dyadicHermiteSpline m n₁ jets x := by
  refine eq_dyadicHermiteSpline_of_piecewise_poly (contDiff_dyadicHermiteSpline m n₁ jets)
    ⟨taylorPoly m 0 (jets ⟨0, Nat.succ_pos _⟩), natDegree_taylorPoly_le _ _ _,
      fun y hy ↦ dyadicHermiteSpline_of_le_zero m n₁ jets hy⟩
    ⟨taylorPoly m 1 (jets ⟨2 ^ n₁, Nat.lt_succ_self _⟩), natDegree_taylorPoly_le _ _ _,
      fun y hy ↦ dyadicHermiteSpline_of_one_le m n₁ jets hy⟩
    (fun k hk ↦ ?_) x
  set d : ℕ := n₂ - n₁
  have hn₂ : n₂ = n₁ + d := (Nat.add_sub_cancel' hle).symm
  set k' : ℕ := k / 2 ^ d
  have hk'_lt : k' < 2 ^ n₁ := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos d), ← pow_add, ← hn₂]; exact hk
  let p : Polynomial ℝ :=
    (cellPoly m n₁ jets k' hk'_lt).comp
      (Polynomial.C ((2 : ℝ) ^ n₁) * Polynomial.X + Polynomial.C (-(k' : ℝ)))
  refine ⟨p, (natDegree_comp_affine_le _ _ _).trans
    (by simpa [cellPoly] using natDegree_hermiteUnitPoly_le m _ _), fun y hy ↦ ?_⟩
  have hpow : (2 : ℝ) ^ (-(n₂ : ℤ)) * (2 : ℝ) ^ d = (2 : ℝ) ^ (-(n₁ : ℤ)) := by
    rw [hn₂, Nat.cast_add, neg_add, zpow_add₀ two_ne_zero, ← zpow_natCast (2 : ℝ) d, mul_assoc,
      ← zpow_add₀ two_ne_zero, neg_add_cancel, zpow_zero, mul_one]
  have hy_sub : y ∈ Set.Icc ((k' : ℝ) * (2 : ℝ) ^ (-(n₁ : ℤ)))
      (((k' + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(n₁ : ℤ))) := by
    have hk_hi : k + 1 ≤ (k' + 1) * 2 ^ d := by
      have hlt : k < (k' + 1) * 2 ^ d := by
        simpa [k', mul_comm] using Nat.lt_mul_div_succ k (Nat.two_pow_pos d)
      omega
    refine ⟨?_, ?_⟩
    · calc (k' : ℝ) * (2 : ℝ) ^ (-(n₁ : ℤ))
          = ((k' * 2 ^ d : ℕ) : ℝ) * (2 : ℝ) ^ (-(n₂ : ℤ)) := by push_cast; rw [← hpow]; ring
        _ ≤ (k : ℝ) * (2 : ℝ) ^ (-(n₂ : ℤ)) :=
              mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Nat.div_mul_le_self k (2 ^ d)))
                (by positivity)
        _ ≤ y := hy.1
    · calc y ≤ ((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(n₂ : ℤ)) := hy.2
        _ ≤ (((k' + 1) * 2 ^ d : ℕ) : ℝ) * (2 : ℝ) ^ (-(n₂ : ℤ)) :=
              mul_le_mul_of_nonneg_right (Nat.cast_le.2 hk_hi) (by positivity)
        _ = ((k' + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(n₁ : ℤ)) := by push_cast; rw [← hpow]; ring
  rw [dyadicHermiteSpline_on_cell m n₁ jets hk'_lt hy_sub]
  simp [p, cellPoly, Polynomial.eval_comp, sub_eq_add_neg]

/-- Every dyadic Hermite spline at level `n₁` is representable as a dyadic Hermite spline at any
finer level `n₂ ≥ n₁`. -/
theorem dyadicHermiteSpline_refine {m n₁ n₂ : ℕ} (hle : n₁ ≤ n₂)
    (jets : Fin (2 ^ n₁ + 1) → Fin (m + 1) → ℝ) :
    ∃ jets' : Fin (2 ^ n₂ + 1) → Fin (m + 1) → ℝ,
      ∀ x : ℝ, dyadicHermiteSpline m n₂ jets' x = dyadicHermiteSpline m n₁ jets x :=
  ⟨fun k r ↦ iteratedDeriv r.1 (dyadicHermiteSpline m n₁ jets)
      ((k.1 : ℝ) * (2 : ℝ) ^ (-(n₂ : ℤ))),
    dyadicHermiteSpline_refine_eq hle jets⟩

/-- Reflected knot jets corresponding to the spatial reflection `x ↦ 1 - x` on `[0, 1]`. -/
def reflectJets (m n : ℕ) (jets : Fin (2 ^ n + 1) → Fin (m + 1) → ℝ) :
    Fin (2 ^ n + 1) → Fin (m + 1) → ℝ :=
  fun k r ↦ (-1 : ℝ) ^ r.1 * jets ⟨2 ^ n - k.1, by omega⟩ r

/-- Pointwise formula for `reflectJets`. -/
@[simp]
theorem reflectJets_apply (m n : ℕ) (jets : Fin (2 ^ n + 1) → Fin (m + 1) → ℝ)
    (k : Fin (2 ^ n + 1)) (r : Fin (m + 1)) :
    reflectJets m n jets k r = (-1 : ℝ) ^ r.1 * jets ⟨2 ^ n - k.1, by omega⟩ r := by
  rfl

/-- Spatial reflection `x ↦ 1 - x` maps `dyadicHermiteSpline m n jets` to
`dyadicHermiteSpline m n (reflectJets m n jets)` everywhere on `ℝ`. -/
theorem dyadicHermiteSpline_reflect (m n : ℕ) (jets : Fin (2 ^ n + 1) → Fin (m + 1) → ℝ) (x : ℝ) :
    dyadicHermiteSpline m n jets (1 - x) = dyadicHermiteSpline m n (reflectJets m n jets) x := by
  let f : ℝ → ℝ := fun y ↦ dyadicHermiteSpline m n jets (1 - y)
  have hf : ContDiff ℝ m f :=
    (contDiff_dyadicHermiteSpline m n jets).comp (contDiff_const.sub contDiff_id)
  have hL : ∃ p : Polynomial ℝ, p.natDegree ≤ m ∧ ∀ y ≤ 0, f y = p.eval y := by
    let p := (taylorPoly m 1 (jets ⟨2 ^ n, Nat.lt_succ_self _⟩)).comp
      (Polynomial.C (-1 : ℝ) * Polynomial.X + Polynomial.C 1)
    refine ⟨p, (natDegree_comp_affine_le _ _ _).trans (natDegree_taylorPoly_le m 1 _),
      fun y hy ↦ ?_⟩
    have heq := dyadicHermiteSpline_of_one_le m n jets (x := 1 - y) (by linarith)
    simpa [f, p, Polynomial.eval_comp, sub_eq_add_neg, add_comm] using heq
  have hR : ∃ p : Polynomial ℝ, p.natDegree ≤ m ∧ ∀ y, 1 ≤ y → f y = p.eval y := by
    let p := (taylorPoly m 0 (jets ⟨0, Nat.succ_pos _⟩)).comp
      (Polynomial.C (-1 : ℝ) * Polynomial.X + Polynomial.C 1)
    refine ⟨p, (natDegree_comp_affine_le _ _ _).trans (natDegree_taylorPoly_le m 0 _),
      fun y hy ↦ ?_⟩
    have heq := dyadicHermiteSpline_of_le_zero m n jets (x := 1 - y) (by linarith)
    simpa [f, p, Polynomial.eval_comp, sub_eq_add_neg, add_comm] using heq
  have hcell : ∀ (k : ℕ), k < 2 ^ n → ∃ p : Polynomial ℝ, p.natDegree ≤ 2 * m + 1 ∧
      ∀ y ∈ Set.Icc ((k : ℝ) * (2 : ℝ) ^ (-(n : ℤ)))
        (((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(n : ℤ))), f y = p.eval y := by
    intro k hk
    set k' : ℕ := 2 ^ n - 1 - k
    have hk' : k' < 2 ^ n := by omega
    let p : Polynomial ℝ :=
      (cellPoly m n jets k' hk').comp
        (Polynomial.C (-(2 : ℝ) ^ n) * Polynomial.X + Polynomial.C ((2 : ℝ) ^ n - (k' : ℝ)))
    refine ⟨p, (natDegree_comp_affine_le _ _ _).trans
      (by simpa [cellPoly] using natDegree_hermiteUnitPoly_le m _ _), fun y hy ↦ ?_⟩
    have hy' : 1 - y ∈ Set.Icc ((k' : ℝ) * (2 : ℝ) ^ (-(n : ℤ)))
        (((k' + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(n : ℤ))) := by
      have hk1 : k' + (k + 1) = 2 ^ n := by omega
      have hk2 : (k' + 1) + k = 2 ^ n := by omega
      refine ⟨?_, ?_⟩
      · have hsum : (k' : ℝ) * (2 : ℝ) ^ (-(n : ℤ)) +
            ((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(n : ℤ)) = 1 := by
          rw [← add_mul, ← Nat.cast_add, hk1, natCast_two_pow_mul_zpow_neg]
        linarith [hy.2]
      · have hsum : ((k' + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(n : ℤ)) +
            (k : ℝ) * (2 : ℝ) ^ (-(n : ℤ)) = 1 := by
          rw [← add_mul, ← Nat.cast_add, hk2, natCast_two_pow_mul_zpow_neg]
        linarith [hy.1]
    have heq := dyadicHermiteSpline_on_cell m n jets hk' hy'
    have harg : -((2 : ℝ) ^ n * y) + ((2 : ℝ) ^ n - (k' : ℝ)) =
        (2 : ℝ) ^ n * (1 - y) - (k' : ℝ) := by
      ring
    simpa [f, p, cellPoly, Polynomial.eval_comp, harg] using heq
  have hjet : (fun (k : Fin (2 ^ n + 1)) (r : Fin (m + 1)) ↦
      iteratedDeriv r.1 f ((k.1 : ℝ) * (2 : ℝ) ^ (-(n : ℤ)))) = reflectJets m n jets := by
    ext k r
    have hf_aff : f = fun y ↦ dyadicHermiteSpline m n jets ((-1 : ℝ) * y + 1) :=
      funext fun y ↦ by simp [f, sub_eq_add_neg, add_comm]
    rw [hf_aff, iteratedDeriv_comp_affine ((contDiff_dyadicHermiteSpline m n jets).of_le
      (by exact_mod_cast Nat.le_of_lt_succ r.2))]
    have harg : (-1 : ℝ) * ((k.1 : ℝ) * (2 : ℝ) ^ (-(n : ℤ))) + 1 =
        ((2 ^ n - k.1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(n : ℤ)) := by
      rw [Nat.cast_sub (Nat.le_of_lt_succ k.2), sub_mul, natCast_two_pow_mul_zpow_neg]; ring
    rw [harg]
    exact congrArg ((-1 : ℝ) ^ r.1 * ·)
      (iteratedDeriv_dyadicHermiteSpline_knot m n jets ⟨2 ^ n - k.1, by omega⟩ r)
  have hmain := eq_dyadicHermiteSpline_of_piecewise_poly hf hL hR hcell x
  rw [hjet] at hmain
  exact hmain.symm

/-- Dyadic rescaling of a boundary-zero Hermite spline onto the `k`-th subinterval at scale
`K * (n + 1)`. -/
theorem dyadicHermiteSpline_rescale {m K n : ℕ} (k : Fin (2 ^ (K * n)))
    {jets : Fin (2 ^ K + 1) → Fin (m + 1) → ℝ}
    (h0 : jets ⟨0, Nat.succ_pos _⟩ = 0) (h1 : jets ⟨2 ^ K, Nat.lt_succ_self _⟩ = 0) :
    ∃ jets' : Fin (2 ^ (K * (n + 1)) + 1) → Fin (m + 1) → ℝ,
      (∀ j : Fin (2 ^ (K * (n + 1)) + 1), j.1 ≤ k.1 * 2 ^ K → jets' j = 0) ∧
      (∀ j : Fin (2 ^ (K * (n + 1)) + 1), (k.1 + 1) * 2 ^ K ≤ j.1 → jets' j = 0) ∧
      ∀ x : ℝ, dyadicHermiteSpline m K jets ((2 : ℝ) ^ (K * n) * x - (k.1 : ℝ)) =
        dyadicHermiteSpline m (K * (n + 1)) jets' x := by
  let f : ℝ → ℝ := fun x ↦ dyadicHermiteSpline m K jets ((2 : ℝ) ^ (K * n) * x - (k.1 : ℝ))
  let jets' : Fin (2 ^ (K * (n + 1)) + 1) → Fin (m + 1) → ℝ :=
    fun j r ↦ iteratedDeriv r.1 f ((j.1 : ℝ) * (2 : ℝ) ^ (-((K * (n + 1) : ℕ) : ℤ)))
  have hf : ContDiff ℝ m f :=
    (contDiff_dyadicHermiteSpline m K jets).comp
      ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have hf_zero_L : ∀ x ≤ (k.1 : ℝ) * (2 : ℝ) ^ (-((K * n : ℕ) : ℤ)), f x = 0 := by
    intro x hx
    refine dyadicHermiteSpline_eq_zero_of_le_zero h0 ?_
    have hle : (2 : ℝ) ^ (K * n) * x ≤ (k.1 : ℝ) := by
      calc (2 : ℝ) ^ (K * n) * x
          ≤ (2 : ℝ) ^ (K * n) * ((k.1 : ℝ) * (2 : ℝ) ^ (-((K * n : ℕ) : ℤ))) :=
            mul_le_mul_of_nonneg_left hx (by positivity)
        _ = (k.1 : ℝ) * ((2 : ℝ) ^ (K * n) * (2 : ℝ) ^ (-((K * n : ℕ) : ℤ))) := by ring
        _ = (k.1 : ℝ) := by rw [two_pow_mul_zpow_neg, mul_one]
    linarith
  have hf_zero_R : ∀ x, (((k.1 + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-((K * n : ℕ) : ℤ))) ≤ x → f x = 0 := by
    intro x hx
    refine dyadicHermiteSpline_eq_zero_of_one_le h1 ?_
    have hge : (k.1 : ℝ) + 1 ≤ (2 : ℝ) ^ (K * n) * x := by
      calc (k.1 : ℝ) + 1
          = ((k.1 + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ (K * n) * (2 : ℝ) ^ (-((K * n : ℕ) : ℤ))) := by
              rw [two_pow_mul_zpow_neg, mul_one]; push_cast; rfl
        _ = (2 : ℝ) ^ (K * n) * (((k.1 + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-((K * n : ℕ) : ℤ))) := by ring
        _ ≤ (2 : ℝ) ^ (K * n) * x := mul_le_mul_of_nonneg_left hx (by positivity)
    linarith
  have hpow_split : (2 : ℝ) ^ (K * n) * (2 : ℝ) ^ (-((K * (n + 1) : ℕ) : ℤ)) =
      (2 : ℝ) ^ (-(K : ℤ)) := by
    have heq : (K * (n + 1) : ℕ) = K * n + K := by ring
    rw [heq, Nat.cast_add, neg_add, zpow_add₀ two_ne_zero, ← mul_assoc,
      two_pow_mul_zpow_neg, one_mul]
  have hpow_step : (2 : ℝ) ^ K * (2 : ℝ) ^ (-((K * (n + 1) : ℕ) : ℤ)) =
      (2 : ℝ) ^ (-((K * n : ℕ) : ℤ)) := by
    have heq : (K * (n + 1) : ℕ) = K * n + K := by ring
    rw [heq, Nat.cast_add, neg_add, zpow_add₀ two_ne_zero, mul_left_comm,
      two_pow_mul_zpow_neg, mul_one]
  refine ⟨jets', ?_, ?_, fun x ↦ ?_⟩
  · intro j hj; ext r
    have hxj : (j.1 : ℝ) * (2 : ℝ) ^ (-((K * (n + 1) : ℕ) : ℤ)) ≤
        (k.1 : ℝ) * (2 : ℝ) ^ (-((K * n : ℕ) : ℤ)) := by
      calc (j.1 : ℝ) * (2 : ℝ) ^ (-((K * (n + 1) : ℕ) : ℤ))
          ≤ ((k.1 * 2 ^ K : ℕ) : ℝ) * (2 : ℝ) ^ (-((K * (n + 1) : ℕ) : ℤ)) :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.2 hj) (by positivity)
        _ = (k.1 : ℝ) * ((2 : ℝ) ^ K * (2 : ℝ) ^ (-((K * (n + 1) : ℕ) : ℤ))) := by push_cast; ring
        _ = (k.1 : ℝ) * (2 : ℝ) ^ (-((K * n : ℕ) : ℤ)) := by rw [hpow_step]
    change iteratedDeriv r.1 f ((j.1 : ℝ) * (2 : ℝ) ^ (-((K * (n + 1) : ℕ) : ℤ))) = 0
    rw [iteratedDeriv_eq_of_eqOn (uniqueDiffOn_Iic _) hf contDiff_const (Nat.le_of_lt_succ r.2)
      hxj hf_zero_L]
    exact iteratedDeriv_const_zero
  · intro j hj; ext r
    have hxj : (((k.1 + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-((K * n : ℕ) : ℤ))) ≤
        (j.1 : ℝ) * (2 : ℝ) ^ (-((K * (n + 1) : ℕ) : ℤ)) := by
      calc (((k.1 + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-((K * n : ℕ) : ℤ)))
          = ((k.1 + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ K * (2 : ℝ) ^ (-((K * (n + 1) : ℕ) : ℤ))) := by
              rw [hpow_step]
        _ = (((k.1 + 1) * 2 ^ K : ℕ) : ℝ) * (2 : ℝ) ^ (-((K * (n + 1) : ℕ) : ℤ)) := by
              push_cast; ring
        _ ≤ (j.1 : ℝ) * (2 : ℝ) ^ (-((K * (n + 1) : ℕ) : ℤ)) :=
              mul_le_mul_of_nonneg_right (Nat.cast_le.2 hj) (by positivity)
    change iteratedDeriv r.1 f ((j.1 : ℝ) * (2 : ℝ) ^ (-((K * (n + 1) : ℕ) : ℤ))) = 0
    rw [iteratedDeriv_eq_of_eqOn (uniqueDiffOn_Ici _) hf contDiff_const (Nat.le_of_lt_succ r.2)
      hxj hf_zero_R]
    exact iteratedDeriv_const_zero
  · refine (eq_dyadicHermiteSpline_of_piecewise_poly hf ?_ ?_ ?_ x).symm
    · exact ⟨0, by simp, fun y hy ↦ by simpa using hf_zero_L y (hy.trans (by positivity))⟩
    · refine ⟨0, by simp, fun y hy ↦ ?_⟩
      have hle1 : (((k.1 + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-((K * n : ℕ) : ℤ))) ≤ 1 := by
        rw [← natCast_two_pow_mul_zpow_neg (K * n)]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 k.2) (by positivity)
      simpa using hf_zero_R y (hle1.trans hy)
    · intro j _
      by_cases hjL : j + 1 ≤ k.1 * 2 ^ K
      · refine ⟨0, by simp, fun y hy ↦ ?_⟩
        have hyL : y ≤ (k.1 : ℝ) * (2 : ℝ) ^ (-((K * n : ℕ) : ℤ)) := by
          calc y ≤ ((j + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-((K * (n + 1) : ℕ) : ℤ)) := hy.2
            _ ≤ ((k.1 * 2 ^ K : ℕ) : ℝ) * (2 : ℝ) ^ (-((K * (n + 1) : ℕ) : ℤ)) :=
                mul_le_mul_of_nonneg_right (Nat.cast_le.2 hjL) (by positivity)
            _ = (k.1 : ℝ) * ((2 : ℝ) ^ K * (2 : ℝ) ^ (-((K * (n + 1) : ℕ) : ℤ))) := by
                push_cast; ring
            _ = (k.1 : ℝ) * (2 : ℝ) ^ (-((K * n : ℕ) : ℤ)) := by rw [hpow_step]
        simpa using hf_zero_L y hyL
      · by_cases hjR : (k.1 + 1) * 2 ^ K ≤ j
        · refine ⟨0, by simp, fun y hy ↦ ?_⟩
          have hyR : (((k.1 + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-((K * n : ℕ) : ℤ))) ≤ y := by
            calc (((k.1 + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-((K * n : ℕ) : ℤ)))
                = ((k.1 + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ K * (2 : ℝ) ^ (-((K * (n + 1) : ℕ) : ℤ))) := by
                    rw [hpow_step]
              _ = (((k.1 + 1) * 2 ^ K : ℕ) : ℝ) * (2 : ℝ) ^ (-((K * (n + 1) : ℕ) : ℤ)) := by
                    push_cast; ring
              _ ≤ (j : ℝ) * (2 : ℝ) ^ (-((K * (n + 1) : ℕ) : ℤ)) :=
                    mul_le_mul_of_nonneg_right (Nat.cast_le.2 hjR) (by positivity)
              _ ≤ y := hy.1
          simpa using hf_zero_R y hyR
        · set i : ℕ := j - k.1 * 2 ^ K
          have hmul : (k.1 + 1) * 2 ^ K = k.1 * 2 ^ K + 2 ^ K := by ring
          have hi_lt : i < 2 ^ K := by omega
          let p : Polynomial ℝ :=
            (cellPoly m K jets i hi_lt).comp
              (Polynomial.C ((2 : ℝ) ^ K * (2 : ℝ) ^ (K * n)) * Polynomial.X +
                Polynomial.C (-((2 : ℝ) ^ K * (k.1 : ℝ)) - (i : ℝ)))
          refine ⟨p, (natDegree_comp_affine_le _ _ _).trans
            (by simpa [cellPoly] using natDegree_hermiteUnitPoly_le m _ _), fun y hy ↦ ?_⟩
          have hj_eq : j = k.1 * 2 ^ K + i := by omega
          have hy_mem : (2 : ℝ) ^ (K * n) * y - (k.1 : ℝ) ∈
              Set.Icc ((i : ℝ) * (2 : ℝ) ^ (-(K : ℤ)))
                (((i + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(K : ℤ))) := by
            have hargL : (2 : ℝ) ^ (K * n) * ((j : ℝ) * (2 : ℝ) ^ (-((K * (n + 1) : ℕ) : ℤ))) -
                (k.1 : ℝ) = (i : ℝ) * (2 : ℝ) ^ (-(K : ℤ)) := by
              rw [hj_eq]; push_cast
              calc (2 : ℝ) ^ (K * n) *
                    (((k.1 : ℝ) * (2 : ℝ) ^ K + (i : ℝ)) * (2 : ℝ) ^ (-((K * (n + 1) : ℕ) : ℤ))) -
                    (k.1 : ℝ)
                  = (k.1 : ℝ) * ((2 : ℝ) ^ K * ((2 : ℝ) ^ (K * n) *
                      (2 : ℝ) ^ (-((K * (n + 1) : ℕ) : ℤ)))) +
                    (i : ℝ) * ((2 : ℝ) ^ (K * n) * (2 : ℝ) ^ (-((K * (n + 1) : ℕ) : ℤ))) -
                    (k.1 : ℝ) := by ring
                _ = (i : ℝ) * (2 : ℝ) ^ (-(K : ℤ)) := by
                    rw [hpow_split, two_pow_mul_zpow_neg]; ring
            have hargR : (2 : ℝ) ^ (K * n) *
                (((j + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-((K * (n + 1) : ℕ) : ℤ))) - (k.1 : ℝ) =
                ((i + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(K : ℤ)) := by
              have hj1 : j + 1 = k.1 * 2 ^ K + (i + 1) := by omega
              rw [hj1]; push_cast
              calc (2 : ℝ) ^ (K * n) * (((k.1 : ℝ) * (2 : ℝ) ^ K + ((i : ℝ) + 1)) *
                      (2 : ℝ) ^ (-((K * (n + 1) : ℕ) : ℤ))) - (k.1 : ℝ)
                  = (k.1 : ℝ) * ((2 : ℝ) ^ K * ((2 : ℝ) ^ (K * n) *
                      (2 : ℝ) ^ (-((K * (n + 1) : ℕ) : ℤ)))) +
                    ((i : ℝ) + 1) * ((2 : ℝ) ^ (K * n) * (2 : ℝ) ^ (-((K * (n + 1) : ℕ) : ℤ))) -
                    (k.1 : ℝ) := by ring
                _ = ((i : ℝ) + 1) * (2 : ℝ) ^ (-(K : ℤ)) := by
                    rw [hpow_split, two_pow_mul_zpow_neg]; ring
            refine ⟨?_, ?_⟩
            · rw [← hargL]
              have hnn : (0 : ℝ) ≤ (2 : ℝ) ^ (K * n) := by positivity
              linarith [mul_le_mul_of_nonneg_left hy.1 hnn]
            · rw [← hargR]
              have hnn : (0 : ℝ) ≤ (2 : ℝ) ^ (K * n) := by positivity
              linarith [mul_le_mul_of_nonneg_left hy.2 hnn]
          have heq := dyadicHermiteSpline_on_cell m K jets hi_lt hy_mem
          have hargp : (2 : ℝ) ^ K * (2 : ℝ) ^ (K * n) * y + (-((2 : ℝ) ^ K * (k.1 : ℝ)) -
              (i : ℝ)) = (2 : ℝ) ^ K * ((2 : ℝ) ^ (K * n) * y - (k.1 : ℝ)) - (i : ℝ) := by ring
          simpa [f, p, cellPoly, Polynomial.eval_comp, hargp] using heq

end PaperLib.MeasureTheory
