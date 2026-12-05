module

public import PaperLib.Analysis.ODE.CrumDarboux
public import PaperLib.Analysis.OrthogonalPolynomials.GenLaguerre
public import PaperLib.Analysis.OrthogonalPolynomials.MultiIndexed.Basic

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Multi-Indexed Laguerre Polynomials

Odake–Sasaki multi-indexed Laguerre polynomials constructed from the radial oscillator Schrödinger
Hamiltonian via multi-step Darboux–Crum transformations with type-I and type-II virtual states.

## Main declarations

* Baseline & seeds: `Polynomial.laguerrePotential`, `Polynomial.laguerreGround`,
  `Polynomial.laguerreEnergy`, `Polynomial.laguerreWave`, `Polynomial.laguerreSeedPolyI`,
  `Polynomial.laguerreSeedMuI`, `Polynomial.laguerreSeedWaveI`, `Polynomial.laguerreSeedEnergyI`,
  `Polynomial.laguerreSeedPolyII`, `Polynomial.laguerreSeedMuII`, `Polynomial.laguerreSeedWaveII`,
  `Polynomial.laguerreSeedEnergyII`, `Polynomial.schrodingerOp_laguerreWave`,
  `Polynomial.schrodingerOp_laguerreSeedWaveI`, `Polynomial.schrodingerOp_laguerreSeedWaveII`,
  `Polynomial.injective_laguerreSeedEnergyTuple`, `Polynomial.IsAdmissibleLaguerreParam`.
* Polynomials in `ℝ[X]`: `Polynomial.multiIndexedLaguerreDenomPoly`,
  `Polynomial.multiIndexedLaguerrePoly`, `Polynomial.eval_multiIndexedLaguerreDenomPoly`,
  `Polynomial.eval_multiIndexedLaguerrePoly`,
  `Polynomial.natDegree_multiIndexedLaguerreDenomPoly_le`,
  `Polynomial.natDegree_multiIndexedLaguerrePoly_le`,
  `Polynomial.multiIndexedLaguerreDenomPoly_xOne`, `Polynomial.multiIndexedLaguerrePoly_xOne`,
  `Polynomial.natDegree_multiIndexedLaguerrePoly_xOne`.
* Deformed Hamiltonian & Fuchsian ODE: `Polynomial.laguerreDeformedPotential`,
  `Polynomial.laguerreDeformedWave`, `Polynomial.laguerreDeformedWave_eq`,
  `Polynomial.laguerreDeformedPotential_eq`, `Polynomial.schrodingerOp_laguerreDeformedWave`,
  `Polynomial.multiIndexedLaguerreDenomPoly_ne_zero`, `Polynomial.laguerreClearedFuchsianOp`,
  `Polynomial.laguerreClearedFuchsianOp_multiIndexedLaguerrePoly`.
-/

public section
noncomputable section

open Finset Filter Set
open scoped ContDiff Nat Topology

namespace Polynomial

/-! ### 1. Radial oscillator baseline, virtual state seeds, and admissibility -/

section Baseline

/-- Radial oscillator Schrödinger potential `U(x) = x^2 + g(g - 1)/x^2 - 2g - 1`. -/
def laguerrePotential (g x : ℝ) : ℝ := x ^ 2 + g * (g - 1) / x ^ 2 - 2 * g - 1

theorem laguerrePotential_def (g x : ℝ) :
    laguerrePotential g x = x ^ 2 + g * (g - 1) / x ^ 2 - 2 * g - 1 := (rfl)

/-- Radial oscillator ground state `φ_0(x; g) = exp(-x^2 / 2) * x^g`. -/
def laguerreGround (g x : ℝ) : ℝ := Real.exp (-x ^ 2 / 2) * x ^ g

theorem laguerreGround_def (g x : ℝ) : laguerreGround g x = Real.exp (-x ^ 2 / 2) * x ^ g := (rfl)

theorem laguerreGround_pos (g : ℝ) {x : ℝ} (hx : 0 < x) : 0 < laguerreGround g x :=
  mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hx g)

theorem laguerreGround_ne_zero (g : ℝ) {x : ℝ} (hx : 0 < x) : laguerreGround g x ≠ 0 :=
  (laguerreGround_pos g hx).ne'

/-- Energy level `E(n) = 4n` of the radial oscillator. -/
def laguerreEnergy (n : ℕ) : ℝ := 4 * (n : ℝ)

theorem laguerreEnergy_def (n : ℕ) : laguerreEnergy n = 4 * (n : ℝ) := (rfl)

@[simp, grind =] theorem laguerreEnergy_zero : laguerreEnergy 0 = 0 := by simp [laguerreEnergy_def]

/-- Radial oscillator eigenfunction `φ_n(x; g) = φ_0(x; g) L_n^{(g - 1/2)}(x^2)`. -/
def laguerreWave (g : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  laguerreGround g x * (genLaguerre ℝ (g - 1 / 2) n).eval (x ^ 2)

theorem laguerreWave_def (g : ℝ) (n : ℕ) (x : ℝ) :
    laguerreWave g n x = laguerreGround g x * (genLaguerre ℝ (g - 1 / 2) n).eval (x ^ 2) := (rfl)

@[simp, grind =] theorem laguerreWave_zero (g x : ℝ) : laguerreWave g 0 x = laguerreGround g x := by
  simp [laguerreWave_def]

/-- Type-I virtual state polynomial `ξ_v^I(η) = L_v^{(g - 1/2)}(-η)`. -/
def laguerreSeedPolyI (g : ℝ) (v : ℕ) : ℝ[X] := (genLaguerre ℝ (g - 1 / 2) v).comp (-X)

theorem laguerreSeedPolyI_def (g : ℝ) (v : ℕ) :
    laguerreSeedPolyI g v = (genLaguerre ℝ (g - 1 / 2) v).comp (-X) := (rfl)

theorem laguerreSeedPolyI_one (g : ℝ) : laguerreSeedPolyI g 1 = C (g + 1 / 2) + X := by
  rw [laguerreSeedPolyI_def, genLaguerre_one, sub_comp, C_comp, X_comp,
    show g - 1 / 2 + 1 = g + 1 / 2 by ring, sub_neg_eq_add]

@[simp] theorem natDegree_laguerreSeedPolyI (g : ℝ) (v : ℕ) :
    (laguerreSeedPolyI g v).natDegree = v := by
  rw [laguerreSeedPolyI_def, natDegree_comp, natDegree_genLaguerre, natDegree_neg, natDegree_X,
    mul_one]

theorem laguerreSeedPolyI_ne_zero (g : ℝ) (v : ℕ) : laguerreSeedPolyI g v ≠ 0 := fun h ↦
  genLaguerre_ne_zero ℝ (g - 1 / 2) v (by
    have h0 := congrArg (fun p : ℝ[X] ↦ p.comp (-X)) h
    rwa [laguerreSeedPolyI_def, comp_assoc, neg_comp, X_comp, neg_neg, comp_X, zero_comp] at h0)

/-- Type-I Wronskian seed factor `μ_v^I(η) = e^η ξ_v^I(η)`. -/
def laguerreSeedMuI (g : ℝ) (v : ℕ) (η : ℝ) : ℝ := Real.exp η * (laguerreSeedPolyI g v).eval η

theorem laguerreSeedMuI_def (g : ℝ) (v : ℕ) (η : ℝ) :
    laguerreSeedMuI g v η = Real.exp η * (laguerreSeedPolyI g v).eval η := (rfl)

/-- Type-I virtual state wavefunction `φ̃_v^I(x) = exp(x^2 / 2) x^g ξ_v^I(x^2)`. -/
def laguerreSeedWaveI (g : ℝ) (v : ℕ) (x : ℝ) : ℝ :=
  Real.exp (x ^ 2 / 2) * x ^ g * (laguerreSeedPolyI g v).eval (x ^ 2)

theorem laguerreSeedWaveI_def (g : ℝ) (v : ℕ) (x : ℝ) : laguerreSeedWaveI g v x =
    Real.exp (x ^ 2 / 2) * x ^ g * (laguerreSeedPolyI g v).eval (x ^ 2) := (rfl)

theorem laguerreSeedWaveI_eq_ground_mul_muI (g : ℝ) (v : ℕ) (x : ℝ) :
    laguerreSeedWaveI g v x = laguerreGround g x * laguerreSeedMuI g v (x ^ 2) := by
  rw [laguerreSeedWaveI_def, laguerreGround_def, laguerreSeedMuI_def,
    show Real.exp (x ^ 2 / 2) = Real.exp (-x ^ 2 / 2) * Real.exp (x ^ 2) by
      rw [← Real.exp_add]; congr 1; ring]; ring

/-- Type-I virtual state energy `Ẽ^I(v) = -4(g + v + 1/2)`. -/
def laguerreSeedEnergyI (g : ℝ) (v : ℕ) : ℝ := -4 * (g + (v : ℝ) + 1 / 2)

theorem laguerreSeedEnergyI_def (g : ℝ) (v : ℕ) :
    laguerreSeedEnergyI g v = -4 * (g + (v : ℝ) + 1 / 2) := (rfl)

/-- Type-II virtual state polynomial `ξ_v^II(η) = L_v^{(1/2 - g)}(η)`. -/
def laguerreSeedPolyII (g : ℝ) (v : ℕ) : ℝ[X] := genLaguerre ℝ (1 / 2 - g) v

theorem laguerreSeedPolyII_def (g : ℝ) (v : ℕ) :
    laguerreSeedPolyII g v = genLaguerre ℝ (1 / 2 - g) v := (rfl)

@[simp] theorem natDegree_laguerreSeedPolyII (g : ℝ) (v : ℕ) :
    (laguerreSeedPolyII g v).natDegree = v := by rw [laguerreSeedPolyII_def, natDegree_genLaguerre]

theorem laguerreSeedPolyII_ne_zero (g : ℝ) (v : ℕ) : laguerreSeedPolyII g v ≠ 0 := by
  rw [laguerreSeedPolyII_def]; exact genLaguerre_ne_zero ℝ (1 / 2 - g) v

/-- Type-II Wronskian seed factor `μ_v^II(η) = η^{1/2 - g} ξ_v^II(η)`. -/
def laguerreSeedMuII (g : ℝ) (v : ℕ) (η : ℝ) : ℝ :=
  η ^ (1 / 2 - g) * (laguerreSeedPolyII g v).eval η

theorem laguerreSeedMuII_def (g : ℝ) (v : ℕ) (η : ℝ) :
    laguerreSeedMuII g v η = η ^ (1 / 2 - g) * (laguerreSeedPolyII g v).eval η := (rfl)

/-- Type-II virtual state wavefunction `φ̃_v^II(x) = exp(-x^2 / 2) x^{1 - g} ξ_v^II(x^2)`. -/
def laguerreSeedWaveII (g : ℝ) (v : ℕ) (x : ℝ) : ℝ :=
  Real.exp (-x ^ 2 / 2) * x ^ (1 - g) * (laguerreSeedPolyII g v).eval (x ^ 2)

theorem laguerreSeedWaveII_def (g : ℝ) (v : ℕ) (x : ℝ) : laguerreSeedWaveII g v x =
    Real.exp (-x ^ 2 / 2) * x ^ (1 - g) * (laguerreSeedPolyII g v).eval (x ^ 2) := (rfl)

private lemma rpow_sq {x : ℝ} (hx : 0 < x) (α : ℝ) : (x ^ 2) ^ α = x ^ (2 * α) := by
  rw [show x ^ 2 = x ^ (2 : ℝ) by norm_cast, ← Real.rpow_mul hx.le]

theorem laguerreSeedWaveII_eq_ground_mul_muII (g : ℝ) (v : ℕ) {x : ℝ} (hx : 0 < x) :
    laguerreSeedWaveII g v x = laguerreGround g x * laguerreSeedMuII g v (x ^ 2) := by
  rw [laguerreSeedWaveII_def, laguerreGround_def, laguerreSeedMuII_def, rpow_sq hx,
    show x ^ (1 - g) = x ^ g * x ^ (2 * (1 / 2 - g)) by rw [← Real.rpow_add hx]; congr 1; ring]
  ring

/-- Type-II virtual state energy `Ẽ^II(v) = -4(g - v - 1/2)`. -/
def laguerreSeedEnergyII (g : ℝ) (v : ℕ) : ℝ := -4 * (g - (v : ℝ) - 1 / 2)

theorem laguerreSeedEnergyII_def (g : ℝ) (v : ℕ) :
    laguerreSeedEnergyII g v = -4 * (g - (v : ℝ) - 1 / 2) := (rfl)

private lemma hasDerivAt_exp_rpow_aux (c α : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ ↦ Real.exp (c * t ^ 2 / 2) * t ^ α)
      ((c * x + α / x) * (Real.exp (c * x ^ 2 / 2) * x ^ α)) x := by
  have he : HasDerivAt (fun t : ℝ ↦ Real.exp (c * t ^ 2 / 2))
      (Real.exp (c * x ^ 2 / 2) * (c * x)) x :=
    ((((hasDerivAt_pow 2 x).const_mul c).div_const 2).congr_deriv (by ring)).exp
  refine (he.fun_mul (by simpa using (hasDerivAt_id x).rpow_const (p := α) (Or.inl hx.ne') :
    HasDerivAt (fun t : ℝ ↦ t ^ α) (α * x ^ (α - 1)) x)).congr_deriv ?_
  rw [Real.rpow_sub hx, Real.rpow_one]; ring

private lemma hasDerivAt_lin_div (c α : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ ↦ c * t + α / t) (c - α / x ^ 2) x :=
  ((((hasDerivAt_id x).const_mul c).fun_add
    (((hasDerivAt_id x).inv hx.ne').const_mul α)).congr_deriv (by dsimp; ring))
    |>.congr_of_eventuallyEq (Filter.eventually_of_mem (Ioi_mem_nhds hx) fun _ _ ↦ by
      simp [div_eq_mul_inv])

private lemma schrodingerOp_exp_rpow_mul_eval_sq (g c α : ℝ) (P : ℝ[X]) {x : ℝ} (hx : 0 < x) :
    ODE.schrodingerOp (laguerrePotential g)
        (fun t ↦ Real.exp (c * t ^ 2 / 2) * t ^ α * P.eval (t ^ 2)) x =
      Real.exp (c * x ^ 2 / 2) * x ^ α *
        (((1 - c ^ 2) * x ^ 2 + (g * (g - 1) - α * (α - 1)) / x ^ 2 -
            (2 * g + 1 + c * (2 * α + 1))) * P.eval (x ^ 2) -
          (4 * c * x ^ 2 + 4 * α + 2) * P.derivative.eval (x ^ 2) -
          4 * x ^ 2 * P.derivative.derivative.eval (x ^ 2)) := by
  let u : ℝ → ℝ := fun t ↦ Real.exp (c * t ^ 2 / 2) * t ^ α
  have hP1 : ∀ (q : ℝ[X]) (t : ℝ), HasDerivAt (fun s : ℝ ↦ q.eval (s ^ 2))
      (q.derivative.eval (t ^ 2) * (2 * t)) t := fun q t ↦ by
    have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
    simpa [Function.comp_def] using (q.hasDerivAt (t ^ 2)).comp t hsq
  have hev : deriv (fun t ↦ u t * P.eval (t ^ 2)) =ᶠ[𝓝 x]
      fun t ↦ u t * ((c * t + α / t) * P.eval (t ^ 2) + 2 * t * P.derivative.eval (t ^ 2)) :=
    Filter.eventually_of_mem (Ioi_mem_nhds hx) fun t ht ↦ by
      rw [((hasDerivAt_exp_rpow_aux c α ht).fun_mul (hP1 P t)).deriv]; dsimp [u]; ring
  have hd2 := hev.deriv_eq.trans ((hasDerivAt_exp_rpow_aux c α hx).fun_mul
    (((hasDerivAt_lin_div c α hx).fun_mul (hP1 P x)).fun_add
      ((((hasDerivAt_id x).const_mul 2).congr_deriv (mul_one 2)).fun_mul
        (hP1 P.derivative x)))).deriv
  rw [ODE.schrodingerOp_def, laguerrePotential_def]
  change -deriv (deriv (fun t ↦ u t * P.eval (t ^ 2))) x + _ = _
  rw [hd2]; dsimp [u]; have hxne : x ≠ 0 := hx.ne'; field_simp [hxne]; ring

private lemma eval_genLaguerre_ode (α : ℝ) (n : ℕ) (η : ℝ) :
    η * (genLaguerre ℝ α n).derivative.derivative.eval η +
      (α + 1 - η) * (genLaguerre ℝ α n).derivative.eval η +
      (n : ℝ) * (genLaguerre ℝ α n).eval η = 0 := by
  simpa only [eval_add, eval_mul, eval_sub, eval_C, eval_X, eval_zero] using
    congrArg (eval η) (genLaguerre_ode ℝ α n)

/-- Exact Schrödinger eigenvalue equation for `laguerreWave` on `(0, ∞)`. -/
theorem schrodingerOp_laguerreWave (g : ℝ) (n : ℕ) {x : ℝ} (hx : 0 < x) :
    ODE.schrodingerOp (laguerrePotential g) (laguerreWave g n) x =
      laguerreEnergy n * laguerreWave g n x := by
  rw [show laguerreWave g n = fun t ↦ Real.exp ((-1) * t ^ 2 / 2) * t ^ g *
      (genLaguerre ℝ (g - 1 / 2) n).eval (t ^ 2) from
      _root_.funext fun t ↦ by rw [laguerreWave_def, laguerreGround_def]; ring_nf,
    schrodingerOp_exp_rpow_mul_eval_sq g (-1) g _ hx, laguerreEnergy_def]
  linear_combination
    -4 * (Real.exp ((-1) * x ^ 2 / 2) * x ^ g) * eval_genLaguerre_ode (g - 1 / 2) n (x ^ 2)

/-- Exact Schrödinger eigenvalue equation for the type-I virtual state wavefunction on `(0, ∞)`. -/
theorem schrodingerOp_laguerreSeedWaveI (g : ℝ) (v : ℕ) {x : ℝ} (hx : 0 < x) :
    ODE.schrodingerOp (laguerrePotential g) (laguerreSeedWaveI g v) x =
      laguerreSeedEnergyI g v * laguerreSeedWaveI g v x := by
  rw [show laguerreSeedWaveI g v = fun t ↦ Real.exp (1 * t ^ 2 / 2) * t ^ g *
      (laguerreSeedPolyI g v).eval (t ^ 2) from
      _root_.funext fun t ↦ by rw [laguerreSeedWaveI_def]; ring_nf,
    schrodingerOp_exp_rpow_mul_eval_sq g 1 g _ hx, laguerreSeedEnergyI_def]
  have hd1 : (laguerreSeedPolyI g v).derivative =
      -((genLaguerre ℝ (g - 1 / 2) v).derivative.comp (-X)) := by
    rw [laguerreSeedPolyI_def, derivative_comp]; simp
  rw [show (laguerreSeedPolyI g v).derivative.derivative =
      (genLaguerre ℝ (g - 1 / 2) v).derivative.derivative.comp (-X) by
        rw [hd1, derivative_neg, derivative_comp]; simp, hd1, laguerreSeedPolyI_def]
  simp only [eval_neg, eval_comp, eval_X]
  linear_combination
    4 * (Real.exp (1 * x ^ 2 / 2) * x ^ g) * eval_genLaguerre_ode (g - 1 / 2) v (-(x ^ 2))

/-- Exact Schrödinger eigenvalue equation for the type-II virtual state wavefunction on `(0, ∞)`.
-/
theorem schrodingerOp_laguerreSeedWaveII (g : ℝ) (v : ℕ) {x : ℝ} (hx : 0 < x) :
    ODE.schrodingerOp (laguerrePotential g) (laguerreSeedWaveII g v) x =
      laguerreSeedEnergyII g v * laguerreSeedWaveII g v x := by
  rw [show laguerreSeedWaveII g v = fun t ↦ Real.exp ((-1) * t ^ 2 / 2) * t ^ (1 - g) *
      (laguerreSeedPolyII g v).eval (t ^ 2) from
      _root_.funext fun t ↦ by rw [laguerreSeedWaveII_def]; ring_nf,
    schrodingerOp_exp_rpow_mul_eval_sq g (-1) (1 - g) _ hx,
    laguerreSeedEnergyII_def, laguerreSeedPolyII_def]
  linear_combination
    -4 * (Real.exp ((-1) * x ^ 2 / 2) * x ^ (1 - g)) * eval_genLaguerre_ode (1 / 2 - g) v (x ^ 2)

/-- Combined tuple of `M + N` Wronskian seed functions `μ_v` (type I followed by type II). -/
def laguerreSeedMuTuple (g : ℝ) (D : MultiIndex) : Fin (D.dI.card + D.dII.card) → ℝ → ℝ :=
  Fin.addCases (fun i ↦ laguerreSeedMuI g (D.dI.orderEmbOfFin rfl i))
    (fun j ↦ laguerreSeedMuII g (D.dII.orderEmbOfFin rfl j))

theorem laguerreSeedMuTuple_def (g : ℝ) (D : MultiIndex) : laguerreSeedMuTuple g D =
    Fin.addCases (fun i ↦ laguerreSeedMuI g (D.dI.orderEmbOfFin rfl i))
      (fun j ↦ laguerreSeedMuII g (D.dII.orderEmbOfFin rfl j)) := (rfl)

@[simp, grind =] theorem laguerreSeedMuTuple_castAdd (g : ℝ) (D : MultiIndex) (i : Fin D.dI.card) :
    laguerreSeedMuTuple g D (Fin.castAdd D.dII.card i) =
      laguerreSeedMuI g (D.dI.orderEmbOfFin rfl i) := by simp [laguerreSeedMuTuple_def]

@[simp, grind =] theorem laguerreSeedMuTuple_natAdd (g : ℝ) (D : MultiIndex) (j : Fin D.dII.card) :
    laguerreSeedMuTuple g D (Fin.natAdd D.dI.card j) =
      laguerreSeedMuII g (D.dII.orderEmbOfFin rfl j) := by simp [laguerreSeedMuTuple_def]

/-- Combined tuple of `M + N` virtual state wavefunctions (type I followed by type II). -/
def laguerreSeedWaveTuple (g : ℝ) (D : MultiIndex) : Fin (D.dI.card + D.dII.card) → ℝ → ℝ :=
  Fin.addCases (fun i ↦ laguerreSeedWaveI g (D.dI.orderEmbOfFin rfl i))
    (fun j ↦ laguerreSeedWaveII g (D.dII.orderEmbOfFin rfl j))

theorem laguerreSeedWaveTuple_def (g : ℝ) (D : MultiIndex) : laguerreSeedWaveTuple g D =
    Fin.addCases (fun i ↦ laguerreSeedWaveI g (D.dI.orderEmbOfFin rfl i))
      (fun j ↦ laguerreSeedWaveII g (D.dII.orderEmbOfFin rfl j)) := (rfl)

@[simp, grind =] theorem laguerreSeedWaveTuple_castAdd (g : ℝ) (D : MultiIndex)
    (i : Fin D.dI.card) : laguerreSeedWaveTuple g D (Fin.castAdd D.dII.card i) =
      laguerreSeedWaveI g (D.dI.orderEmbOfFin rfl i) := by simp [laguerreSeedWaveTuple_def]

@[simp, grind =] theorem laguerreSeedWaveTuple_natAdd (g : ℝ) (D : MultiIndex)
    (j : Fin D.dII.card) : laguerreSeedWaveTuple g D (Fin.natAdd D.dI.card j) =
      laguerreSeedWaveII g (D.dII.orderEmbOfFin rfl j) := by simp [laguerreSeedWaveTuple_def]

/-- Combined tuple of `M + N` virtual state energies (type I followed by type II). -/
def laguerreSeedEnergyTuple (g : ℝ) (D : MultiIndex) : Fin (D.dI.card + D.dII.card) → ℝ :=
  Fin.addCases (fun i ↦ laguerreSeedEnergyI g (D.dI.orderEmbOfFin rfl i))
    (fun j ↦ laguerreSeedEnergyII g (D.dII.orderEmbOfFin rfl j))

theorem laguerreSeedEnergyTuple_def (g : ℝ) (D : MultiIndex) : laguerreSeedEnergyTuple g D =
    Fin.addCases (fun i ↦ laguerreSeedEnergyI g (D.dI.orderEmbOfFin rfl i))
      (fun j ↦ laguerreSeedEnergyII g (D.dII.orderEmbOfFin rfl j)) := (rfl)

@[simp, grind =] theorem laguerreSeedEnergyTuple_castAdd (g : ℝ) (D : MultiIndex)
    (i : Fin D.dI.card) : laguerreSeedEnergyTuple g D (Fin.castAdd D.dII.card i) =
      laguerreSeedEnergyI g (D.dI.orderEmbOfFin rfl i) := by simp [laguerreSeedEnergyTuple_def]

@[simp, grind =] theorem laguerreSeedEnergyTuple_natAdd (g : ℝ) (D : MultiIndex)
    (j : Fin D.dII.card) : laguerreSeedEnergyTuple g D (Fin.natAdd D.dI.card j) =
      laguerreSeedEnergyII g (D.dII.orderEmbOfFin rfl j) := by simp [laguerreSeedEnergyTuple_def]

theorem laguerreSeedWaveTuple_eq_ground_mul_mu (g : ℝ) (D : MultiIndex)
    (k : Fin (D.dI.card + D.dII.card)) {x : ℝ} (hx : 0 < x) :
    laguerreSeedWaveTuple g D k x = laguerreGround g x * laguerreSeedMuTuple g D k (x ^ 2) :=
  Fin.addCases (fun _ ↦ by simp [laguerreSeedWaveI_eq_ground_mul_muI])
    (fun _ ↦ by simp [laguerreSeedWaveII_eq_ground_mul_muII g _ hx]) k

theorem schrodingerOp_laguerreSeedWaveTuple (g : ℝ) (D : MultiIndex)
    (k : Fin (D.dI.card + D.dII.card)) {x : ℝ} (hx : 0 < x) :
    ODE.schrodingerOp (laguerrePotential g) (laguerreSeedWaveTuple g D k) x =
      laguerreSeedEnergyTuple g D k * laguerreSeedWaveTuple g D k x :=
  Fin.addCases (fun _ ↦ by simpa using schrodingerOp_laguerreSeedWaveI g _ hx)
    (fun _ ↦ by simpa using schrodingerOp_laguerreSeedWaveII g _ hx) k

/-- **Unconditional energy distinctness**: for every `g : ℝ` and `D : MultiIndex`, all `M + N`
Laguerre seed energies are pairwise distinct. -/
theorem injective_laguerreSeedEnergyTuple (g : ℝ) (D : MultiIndex) :
    Function.Injective (laguerreSeedEnergyTuple g D) := fun a b hab ↦ by
  have hcross : ∀ u v : ℕ, laguerreSeedEnergyI g u ≠ laguerreSeedEnergyII g v := fun u v h ↦ by
    rw [laguerreSeedEnergyI_def, laguerreSeedEnergyII_def] at h
    linarith [Nat.cast_nonneg (α := ℝ) u, Nat.cast_nonneg (α := ℝ) v]
  revert a b hab
  refine Fin.addCases (fun i ↦ Fin.addCases (fun _ h ↦ ?_) (fun _ h ↦ absurd (by simpa using h)
      (hcross _ _))) (fun j ↦ Fin.addCases (fun _ h ↦ absurd (by simpa using h.symm)
      (hcross _ _)) (fun _ h ↦ ?_))
  · simp only [laguerreSeedEnergyTuple_castAdd, laguerreSeedEnergyI_def] at h
    exact congrArg (Fin.castAdd D.dII.card) ((D.dI.orderEmbOfFin rfl).injective
      (Nat.cast_injective (show (D.dI.orderEmbOfFin rfl i : ℝ) = _ by linarith)))
  · simp only [laguerreSeedEnergyTuple_natAdd, laguerreSeedEnergyII_def] at h
    exact congrArg (Fin.natAdd D.dI.card) ((D.dII.orderEmbOfFin rfl).injective
      (Nat.cast_injective (show (D.dII.orderEmbOfFin rfl j : ℝ) = _ by linarith)))

/-- Parameter admissibility `g > max(|D.dII| + 3/2, max_{d ∈ D.dII} (d + 1/2))`. -/
def IsAdmissibleLaguerreParam (g : ℝ) (D : MultiIndex) : Prop :=
  (D.dII.card : ℝ) + 3 / 2 < g ∧ ∀ d ∈ D.dII, (d : ℝ) + 1 / 2 < g

@[simp, grind =] theorem isAdmissibleLaguerreParam_iff (g : ℝ) (D : MultiIndex) :
    IsAdmissibleLaguerreParam g D ↔
      (D.dII.card : ℝ) + 3 / 2 < g ∧ ∀ d ∈ D.dII, (d : ℝ) + 1 / 2 < g := (Iff.rfl)

/-- Under admissibility, all `M + N` seed energies in `laguerreSeedEnergyTuple g D` are negative.
-/
theorem laguerreSeedEnergyTuple_neg_of_admissible {g : ℝ} {D : MultiIndex}
    (hg : IsAdmissibleLaguerreParam g D) (k : Fin (D.dI.card + D.dII.card)) :
    laguerreSeedEnergyTuple g D k < 0 :=
  Fin.addCases (fun i ↦ by
      rw [laguerreSeedEnergyTuple_castAdd, laguerreSeedEnergyI_def]
      linarith [hg.1, Nat.cast_nonneg (α := ℝ) D.dII.card,
        Nat.cast_nonneg (α := ℝ) (D.dI.orderEmbOfFin rfl i)])
    (fun j ↦ by
      rw [laguerreSeedEnergyTuple_natAdd, laguerreSeedEnergyII_def]
      linarith [hg.2 _ (Finset.orderEmbOfFin_mem D.dII rfl j)]) k

/-- Positive non-vacuity witness for `Polynomial.IsAdmissibleLaguerreParam`. -/
theorem exists_isAdmissibleLaguerreParam :
    ∃ (g : ℝ) (D : MultiIndex), D.IsPos ∧ D.IsNonempty ∧ IsAdmissibleLaguerreParam g D :=
  ⟨3, ⟨{1}, {1}⟩, by simp [MultiIndex.isPos_iff], by simp [MultiIndex.isNonempty_iff],
    by rw [isAdmissibleLaguerreParam_iff]; norm_num⟩

/-- Negative witness for `Polynomial.IsAdmissibleLaguerreParam`. -/
theorem exists_not_isAdmissibleLaguerreParam :
    ∃ (g : ℝ) (D : MultiIndex), D.IsPos ∧ D.IsNonempty ∧ ¬ IsAdmissibleLaguerreParam g D :=
  ⟨1, ⟨{1}, {1}⟩, by simp [MultiIndex.isPos_iff], by simp [MultiIndex.isNonempty_iff],
    by rw [isAdmissibleLaguerreParam_iff]; norm_num⟩

end Baseline

/-! ### 2. Cleared denominator and multi-indexed Laguerre polynomials in `ℝ[X]` -/

section Polynomials

private def laguerreBlockSum (g : ℝ) (D : MultiIndex) (M' : ℕ)
    (ord : Fin (D.dI.card + D.dII.card) → ℕ) : ℝ[X] :=
  ∑ S ∈ (Finset.univ : Finset (Fin (D.dI.card + D.dII.card))).powersetCard D.dI.card,
    C ((Equiv.Perm.sign (blockShufflePerm S) : ℤ) : ℝ) *
      (Matrix.of fun t k ↦ expDerivOp^[ord (blockLeftEmb S t)]
          (laguerreSeedPolyI g (D.dI.orderEmbOfFin rfl k))).det *
      affinePowWronskianMinor 1 0 (1 / 2 - g) M' (fun j ↦ ord (blockRightEmb S j))
        (fun l ↦ laguerreSeedPolyII g (D.dII.orderEmbOfFin rfl l))

/-- The multi-indexed Laguerre denominator polynomial `Ξ_D(X) ∈ ℝ[X]`. -/
def multiIndexedLaguerreDenomPoly (g : ℝ) (D : MultiIndex) : ℝ[X] :=
  laguerreBlockSum g D D.dI.card (fun k ↦ (k : ℕ))

theorem multiIndexedLaguerreDenomPoly_def (g : ℝ) (D : MultiIndex) :
    multiIndexedLaguerreDenomPoly g D =
      ∑ S ∈ (Finset.univ : Finset (Fin (D.dI.card + D.dII.card))).powersetCard D.dI.card,
        C ((Equiv.Perm.sign (blockShufflePerm S) : ℤ) : ℝ) *
          (Matrix.of fun i k ↦ expDerivOp^[(blockLeftEmb S i : ℕ)]
              (laguerreSeedPolyI g (D.dI.orderEmbOfFin rfl k))).det *
          affinePowWronskianMinor 1 0 (1 / 2 - g) D.dI.card (fun j ↦ (blockRightEmb S j : ℕ))
            (fun l ↦ laguerreSeedPolyII g (D.dII.orderEmbOfFin rfl l)) := (rfl)

/-- The `n`-th multi-indexed Laguerre polynomial `P_{D,n}(X) ∈ ℝ[X]`. -/
def multiIndexedLaguerrePoly (g : ℝ) (D : MultiIndex) (n : ℕ) : ℝ[X] :=
  ∑ i : Fin (D.dI.card + D.dII.card + 1),
    C ((-1 : ℝ) ^ ((i : ℕ) + (D.dI.card + D.dII.card))) *
      (derivative^[(i : ℕ)] (genLaguerre ℝ (g - 1 / 2) n)) *
      laguerreBlockSum g D (D.dI.card + 1) (fun k ↦ (i.succAbove k : ℕ))

theorem multiIndexedLaguerrePoly_def (g : ℝ) (D : MultiIndex) (n : ℕ) :
    multiIndexedLaguerrePoly g D n = ∑ i : Fin (D.dI.card + D.dII.card + 1),
      C ((-1 : ℝ) ^ ((i : ℕ) + (D.dI.card + D.dII.card))) *
        (derivative^[(i : ℕ)] (genLaguerre ℝ (g - 1 / 2) n)) *
        ∑ S ∈ (Finset.univ : Finset (Fin (D.dI.card + D.dII.card))).powersetCard D.dI.card,
          C ((Equiv.Perm.sign (blockShufflePerm S) : ℤ) : ℝ) *
            (Matrix.of fun t k ↦ expDerivOp^[(i.succAbove (blockLeftEmb S t) : ℕ)]
                (laguerreSeedPolyI g (D.dI.orderEmbOfFin rfl k))).det *
            affinePowWronskianMinor 1 0 (1 / 2 - g) (D.dI.card + 1)
              (fun j ↦ (i.succAbove (blockRightEmb S j) : ℕ))
              (fun l ↦ laguerreSeedPolyII g (D.dII.orderEmbOfFin rfl l)) := (rfl)

private lemma deriv_iterate_eval_poly (k : ℕ) (p : ℝ[X]) (η : ℝ) :
    deriv^[k] (fun t ↦ p.eval t) η = (derivative^[k] p).eval η := by
  induction k generalizing p with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply, show deriv (fun t ↦ p.eval t) =
      fun t ↦ p.derivative.eval t from _root_.funext fun t ↦ (p.hasDerivAt t).deriv, ih,
      Function.iterate_succ_apply]

private lemma eval_laguerreBlockSum (g : ℝ) (D : MultiIndex) (M' : ℕ)
    (ord : Fin (D.dI.card + D.dII.card) → ℕ) (hord_inj : Function.Injective ord)
    (hord_lt : ∀ k, ord k < M' + D.dII.card) {η : ℝ} (hη : 0 < η) :
    (laguerreBlockSum g D M' ord).eval η =
      η ^ (((M' : ℝ) + g - 1 / 2) * D.dII.card) * Real.exp (-(D.dI.card : ℝ) * η) *
        (Matrix.of fun r c ↦ deriv^[ord r] (laguerreSeedMuTuple g D c) η).det := by
  let M := Matrix.of fun r c ↦ deriv^[ord r] (laguerreSeedMuTuple g D c) η
  change _ = _ * M.det; rw [det_block_laplace, mul_sum, laguerreBlockSum, eval_finsetSum]
  refine Finset.sum_congr rfl fun S hSmem ↦ ?_
  have hS : S.card = D.dI.card := (Finset.mem_powersetCard.mp hSmem).2
  let ML := Matrix.of fun t k ↦ expDerivOp^[ord (blockLeftEmb S t)]
    (laguerreSeedPolyI g (D.dI.orderEmbOfFin rfl k))
  have hL : ML.det.eval η = Real.exp (-(D.dI.card : ℝ) * η) *
      (M.submatrix (blockLeftEmb S) (Fin.castAdd D.dII.card)).det := by
    rw [show ML.det.eval η = (ML.map (evalRingHom η)).det from (evalRingHom η).map_det ML,
      show M.submatrix (blockLeftEmb S) (Fin.castAdd D.dII.card) =
          Real.exp η • ML.map (evalRingHom η) from Matrix.ext fun _ _ ↦ by
        simp only [M, ML, Matrix.submatrix_apply, Matrix.of_apply, Matrix.smul_apply,
          Matrix.map_apply, smul_eq_mul, coe_evalRingHom, laguerreSeedMuTuple_castAdd]
        exact deriv_iterate_exp_mul_eval _ _ η,
      Matrix.det_smul, Fintype.card_fin, ← Real.exp_nat_mul, ← mul_assoc, ← Real.exp_add,
      show -(D.dI.card : ℝ) * η + (D.dI.card : ℝ) * η = 0 by ring, Real.exp_zero, one_mul]
  have hR : (affinePowWronskianMinor 1 0 (1 / 2 - g) M' (fun j ↦ ord (blockRightEmb S j))
        (fun l ↦ laguerreSeedPolyII g (D.dII.orderEmbOfFin rfl l))).eval η =
      η ^ (((M' : ℝ) + g - 1 / 2) * D.dII.card) *
        (M.submatrix (blockRightEmb S) (Fin.natAdd D.dI.card)).det := by
    rw [eval_affinePowWronskianMinor_real 1 0 (1 / 2 - g) M'
      (j := fun j ↦ ord (blockRightEmb S j)) (fun _ _ h ↦ blockRightEmb_injective hS (hord_inj h))
      (fun _ ↦ hord_lt _) _ (by linarith : 0 < 1 * η + 0)]
    simp only [one_mul, add_zero, show (M' : ℝ) * D.dII.card - (1 / 2 - g) * D.dII.card =
      ((M' : ℝ) + g - 1 / 2) * D.dII.card by ring]
    congr 2; ext j l
    simp only [M, Matrix.of_apply, Matrix.submatrix_apply, laguerreSeedMuTuple_natAdd]; rfl
  change (C _ * ML.det * _).eval η = _; simp only [eval_mul, eval_C, hL, hR]; ring

/-- **Exact analytic Wronskian identity for `Ξ_D`**: for all `η > 0`,
`Ξ_D(η) = η^((M + g - 1/2) N) exp(-M η) W[μ_{d_1^I}, …, μ_{d_N^II}](η)`. -/
theorem eval_multiIndexedLaguerreDenomPoly (g : ℝ) (D : MultiIndex) {η : ℝ} (hη : 0 < η) :
    (multiIndexedLaguerreDenomPoly g D).eval η =
      η ^ (((D.dI.card : ℝ) + g - 1 / 2) * D.dII.card) * Real.exp (-(D.dI.card : ℝ) * η) *
        ODE.analyticWronskian (laguerreSeedMuTuple g D) η := by
  change (laguerreBlockSum g D D.dI.card (fun k ↦ (k : ℕ))).eval η = _
  rw [eval_laguerreBlockSum g D D.dI.card _ Fin.val_injective (fun k ↦ k.isLt) hη,
    ODE.analyticWronskian_def, ODE.analyticWronskianMatrix_def]

/-- **Exact analytic Wronskian identity for `P_{D,n}`**: for all `η > 0`,
`P_{D,n}(η) = η^((M + g + 1/2) N) exp(-M η) W[μ_{d_1^I}, …, μ_{d_N^II}, L_n^{(g - 1/2)}](η)`. -/
theorem eval_multiIndexedLaguerrePoly (g : ℝ) (D : MultiIndex) (n : ℕ) {η : ℝ} (hη : 0 < η) :
    (multiIndexedLaguerrePoly g D n).eval η =
      η ^ (((D.dI.card : ℝ) + g + 1 / 2) * D.dII.card) * Real.exp (-(D.dI.card : ℝ) * η) *
        ODE.analyticWronskian (Fin.snoc (laguerreSeedMuTuple g D)
          (fun t ↦ (genLaguerre ℝ (g - 1 / 2) n).eval t)) η := by
  rw [ODE.analyticWronskian_def, det_snoc_col, mul_sum, multiIndexedLaguerrePoly, eval_finsetSum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [eval_mul, eval_mul, eval_C, ODE.analyticWronskianMatrix_apply, Fin.snoc_last,
    deriv_iterate_eval_poly,
    show (ODE.analyticWronskianMatrix (Fin.snoc (laguerreSeedMuTuple g D)
          (fun t ↦ (genLaguerre ℝ (g - 1 / 2) n).eval t)) η).submatrix i.succAbove Fin.castSucc =
        Matrix.of fun r c ↦ deriv^[(i.succAbove r : ℕ)] (laguerreSeedMuTuple g D c) η from
      Matrix.ext fun _ _ ↦ by simp [ODE.analyticWronskianMatrix_apply],
    eval_laguerreBlockSum g D (D.dI.card + 1) (fun k ↦ (i.succAbove k : ℕ))
      (fun _ _ h ↦ Fin.succAbove_right_injective (Fin.ext h))
      (fun k ↦ by have := (i.succAbove k).isLt; omega) hη,
    show ((D.dI.card + 1 : ℕ) : ℝ) + g - 1 / 2 = (D.dI.card : ℝ) + g + 1 / 2 by push_cast; ring]
  ring

private lemma choose_two_succ (m : ℕ) : (m + 1) * m / 2 = m * (m - 1) / 2 + m := by
  cases m with | zero => simp | succ k =>
    rw [Nat.add_sub_cancel, show (k + 1 + 1) * (k + 1) = (k + 1) * k + 2 * (k + 1) by ring,
      Nat.add_mul_div_left _ _ (by norm_num)]

private lemma sum_orderEmbOfFin (S : Finset ℕ) :
    ∑ k : Fin S.card, S.orderEmbOfFin rfl k = ∑ d ∈ S, d := by
  rw [← Finset.sum_image (f := fun d : ℕ ↦ d) (g := S.orderEmbOfFin rfl)
    (fun _ _ _ _ h ↦ (S.orderEmbOfFin rfl).injective h), Finset.image_orderEmbOfFin_univ]

private lemma natDegree_laguerreBlockSum_le (g : ℝ) (D : MultiIndex) (M' b : ℕ)
    (ord : Fin (D.dI.card + D.dII.card) → ℕ) (hord_inj : Function.Injective ord)
    (hord_lt : ∀ k, ord k < M' + D.dII.card)
    (hsum : ∀ S ∈ (Finset.univ : Finset (Fin (D.dI.card + D.dII.card))).powersetCard D.dI.card,
      M' * D.dII.card + D.dII.card * (D.dII.card - 1) / 2 ≤
        D.dI.card * D.dII.card + b + ∑ j : Fin D.dII.card, ord (blockRightEmb S j)) :
    (laguerreBlockSum g D M' ord).natDegree ≤ ellMultiIndex D + b := by
  refine natDegree_sum_le_of_forall_le _ _ fun S hSmem ↦
    le_trans natDegree_mul_le (le_trans (Nat.add_le_add (natDegree_C_mul_le _ _) le_rfl) ?_)
  have hS : S.card = D.dI.card := (Finset.mem_powersetCard.mp hSmem).2
  have hL := natDegree_expWronskianMinor_le (fun t : Fin D.dI.card ↦ ord (blockLeftEmb S t))
    (fun k ↦ laguerreSeedPolyI g (D.dI.orderEmbOfFin rfl k))
  have hR := natDegree_affinePowWronskianMinor_le (1 : ℝ) 0 (1 / 2 - g) M'
    (j := fun j ↦ ord (blockRightEmb S j))
    (fun _ _ h ↦ blockRightEmb_injective hS (hord_inj h)) (fun _ ↦ hord_lt _)
    (fun l ↦ laguerreSeedPolyII g (D.dII.orderEmbOfFin rfl l))
  simp only [natDegree_laguerreSeedPolyI, natDegree_laguerreSeedPolyII, sum_orderEmbOfFin] at hL hR
  have := card_mul_pred_div_two_le_sum D.dII; have := hsum S hSmem
  rw [ellMultiIndex_def, sectorEll_def, sectorEll_def]; omega

/-- **Degree bound for `Ξ_D`**: `(multiIndexedLaguerreDenomPoly g D).natDegree ≤ ellMultiIndex D`.
-/
theorem natDegree_multiIndexedLaguerreDenomPoly_le (g : ℝ) (D : MultiIndex) :
    (multiIndexedLaguerreDenomPoly g D).natDegree ≤ ellMultiIndex D := by
  change (laguerreBlockSum g D D.dI.card (fun k ↦ (k : ℕ))).natDegree ≤ _
  simpa using natDegree_laguerreBlockSum_le g D D.dI.card 0 (fun k ↦ (k : ℕ)) Fin.val_injective
    (fun k ↦ k.isLt) fun S hSmem ↦ by
      have := card_mul_pred_div_two_le_sum_of_injective
        (u := fun j : Fin D.dII.card ↦ (blockRightEmb S j : ℕ))
        (fun _ _ h ↦ blockRightEmb_injective (Finset.mem_powersetCard.mp hSmem).2 (Fin.ext h))
      omega

/-- **Degree bound for `P_{D,n}`**:
`(multiIndexedLaguerrePoly g D n).natDegree ≤ ellMultiIndex D + n`. -/
theorem natDegree_multiIndexedLaguerrePoly_le (g : ℝ) (D : MultiIndex) (n : ℕ) :
    (multiIndexedLaguerrePoly g D n).natDegree ≤ ellMultiIndex D + n := by
  refine natDegree_sum_le_of_forall_le _ _ fun i _ ↦ ?_
  by_cases hin : n < (i : ℕ)
  · rw [iterate_derivative_eq_zero (by simpa [natDegree_genLaguerre] using hin)]; simp
  · refine le_trans natDegree_mul_le (le_trans (Nat.add_le_add (natDegree_C_mul_le _ _) le_rfl) ?_)
    have hPdeg : (derivative^[(i : ℕ)] (genLaguerre ℝ (g - 1 / 2) n)).natDegree ≤ n - (i : ℕ) := by
      simpa [natDegree_genLaguerre] using
        natDegree_iterate_derivative (genLaguerre ℝ (g - 1 / 2) n) (i : ℕ)
    have hblk := natDegree_laguerreBlockSum_le g D (D.dI.card + 1) (i : ℕ)
      (fun k ↦ (i.succAbove k : ℕ)) (fun _ _ h ↦ Fin.succAbove_right_injective (Fin.ext h))
      (fun k ↦ by have := (i.succAbove k).isLt; omega) fun S hSmem ↦ by
        have hS := (Finset.mem_powersetCard.mp hSmem).2
        let u : Fin (D.dII.card + 1) → ℕ :=
          Fin.cons (i : ℕ) (fun j : Fin D.dII.card ↦ (i.succAbove (blockRightEmb S j) : ℕ))
        have hUlow := card_mul_pred_div_two_le_sum_of_injective (u := u) fun a b hab ↦
          Fin.cases (Fin.cases (fun _ ↦ rfl) fun _ h ↦
              absurd (Fin.ext h.symm) (Fin.succAbove_ne i _))
            (fun _ ↦ Fin.cases (fun h ↦ absurd (Fin.ext h) (Fin.succAbove_ne i _)) fun _ h ↦
              congrArg Fin.succ (blockRightEmb_injective hS
                (Fin.succAbove_right_injective (Fin.ext h)))) a b hab
        rw [Fin.sum_univ_succ, Nat.add_sub_cancel, choose_two_succ] at hUlow
        simp only [u, Fin.cons_zero, Fin.cons_succ] at hUlow
        have : (D.dI.card + 1) * D.dII.card = D.dI.card * D.dII.card + D.dII.card := by ring
        omega
    omega

private lemma poly_eq_of_eval_Ioi {p q : ℝ[X]} (h : ∀ η > 0, p.eval η = q.eval η) : p = q :=
  sub_eq_zero.mp (Polynomial.eq_zero_of_infinite_isRoot (p - q)
    ((Set.Ioi_infinite (0 : ℝ)).mono fun η hη ↦ by simp [Polynomial.IsRoot, h η hη]))

private lemma analyticWronskian_of_eq_one {m : ℕ} (hm : 1 = m) (f : Fin m → ℝ → ℝ) (x : ℝ) :
    ODE.analyticWronskian f x = f (finCongr hm 0) x := by
  rw [ODE.analyticWronskian_def, ← Matrix.det_submatrix_equiv_self (finCongr hm),
    Matrix.det_fin_one, Matrix.submatrix_apply, ODE.analyticWronskianMatrix_apply]; simp [finCongr]

/-- Empty multi-index specialization: `Ξ_∅ = 1`. -/
@[simp, grind =] theorem multiIndexedLaguerreDenomPoly_empty (g : ℝ) :
    multiIndexedLaguerreDenomPoly g ∅ = 1 :=
  poly_eq_of_eval_Ioi fun η hη ↦ by
    have : IsEmpty (Fin ((∅ : MultiIndex).dI.card + (∅ : MultiIndex).dII.card)) := by simp
    rw [eval_multiIndexedLaguerreDenomPoly g ∅ hη, ODE.analyticWronskian_def, Matrix.det_isEmpty]
    simp

/-- Empty multi-index specialization: `P_{∅, n} = L_n^{(g - 1/2)}`. -/
@[simp, grind =] theorem multiIndexedLaguerrePoly_empty (g : ℝ) (n : ℕ) :
    multiIndexedLaguerrePoly g ∅ n = genLaguerre ℝ (g - 1 / 2) n :=
  poly_eq_of_eval_Ioi fun η hη ↦ by
    have hm : 1 = (∅ : MultiIndex).dI.card + (∅ : MultiIndex).dII.card + 1 := by simp
    rw [eval_multiIndexedLaguerrePoly g ∅ n hη, analyticWronskian_of_eq_one hm,
      show finCongr hm 0 = Fin.last ((∅ : MultiIndex).dI.card + (∅ : MultiIndex).dII.card) from
        Fin.ext (by simp)]; simp

/-- Exact `X_1` denominator polynomial: `Ξ_{({1}, ∅)} = C (g + 1/2) + X`. -/
theorem multiIndexedLaguerreDenomPoly_xOne (g : ℝ) :
    multiIndexedLaguerreDenomPoly g ⟨{1}, ∅⟩ = C (g + 1 / 2) + X :=
  poly_eq_of_eval_Ioi fun η hη ↦ by
    have hm : 1 = ({1} : Finset ℕ).card + (∅ : Finset ℕ).card := by simp
    have hemb : ({1} : Finset ℕ).orderEmbOfFin rfl ⟨0, by simp⟩ = 1 :=
      Finset.mem_singleton.mp (Finset.orderEmbOfFin_mem ({1} : Finset ℕ) rfl ⟨0, by simp⟩)
    rw [eval_multiIndexedLaguerreDenomPoly g ⟨{1}, ∅⟩ hη, analyticWronskian_of_eq_one hm,
      show finCongr hm 0 = Fin.castAdd (∅ : Finset ℕ).card ⟨0, by simp⟩ from Fin.ext rfl,
      laguerreSeedMuTuple_castAdd, hemb, laguerreSeedMuI_def, laguerreSeedPolyI_one]
    simp [← mul_assoc, ← Real.exp_add]

theorem natDegree_multiIndexedLaguerreDenomPoly_xOne (g : ℝ) :
    (multiIndexedLaguerreDenomPoly g ⟨{1}, ∅⟩).natDegree = 1 := by
  rw [multiIndexedLaguerreDenomPoly_xOne, add_comm, natDegree_X_add_C]

/-- Exact closed form of the `X_1` exceptional Laguerre polynomial:
`P_{({1}, ∅), n} = (C (g + 1/2) + X) * (L_n^{(g - 1/2)})' - (C (g + 3/2) + X) * L_n^{(g - 1/2)}`.
-/
theorem multiIndexedLaguerrePoly_xOne (g : ℝ) (n : ℕ) :
    multiIndexedLaguerrePoly g ⟨{1}, ∅⟩ n =
      (C (g + 1 / 2) + X) * (genLaguerre ℝ (g - 1 / 2) n).derivative -
        (C (g + 3 / 2) + X) * genLaguerre ℝ (g - 1 / 2) n :=
  poly_eq_of_eval_Ioi fun η hη ↦ by
    have hm : 2 = ({1} : Finset ℕ).card + (∅ : Finset ℕ).card + 1 := by simp
    have hemb : ({1} : Finset ℕ).orderEmbOfFin rfl ⟨0, by simp⟩ = 1 :=
      Finset.mem_singleton.mp (Finset.orderEmbOfFin_mem ({1} : Finset ℕ) rfl ⟨0, by simp⟩)
    have hdμ : deriv (laguerreSeedMuI g 1) η = Real.exp η * (g + 3 / 2 + η) := by
      rw [show laguerreSeedMuI g 1 = fun t ↦ Real.exp t * (laguerreSeedPolyI g 1).eval t from
        _root_.funext (laguerreSeedMuI_def g 1),
        show deriv _ η = _ from deriv_iterate_exp_mul_eval 1 (laguerreSeedPolyI g 1) η,
        Function.iterate_one, expDerivOp_def, laguerreSeedPolyI_one]; simp; ring
    rw [eval_multiIndexedLaguerrePoly g ⟨{1}, ∅⟩ n hη, ODE.analyticWronskian_def,
      ← Matrix.det_submatrix_equiv_self (finCongr hm), Matrix.det_fin_two]
    simp only [Matrix.submatrix_apply, ODE.analyticWronskianMatrix_apply]
    rw [show finCongr hm 0 = Fin.castSucc (Fin.castAdd (∅ : Finset ℕ).card ⟨0, by simp⟩) from
        Fin.ext rfl,
      show finCongr hm 1 = Fin.last (({1} : Finset ℕ).card + (∅ : Finset ℕ).card) from
        Fin.ext (by change (1 : ℕ) = _; simp),
      Fin.snoc_castSucc, Fin.snoc_last, laguerreSeedMuTuple_castAdd, hemb]
    simp only [Fin.val_castSucc, Fin.val_castAdd, Fin.val_last, Finset.card_singleton,
      Finset.card_empty, Nat.add_zero, Nat.cast_zero, mul_zero, Real.rpow_zero, one_mul,
      Nat.cast_one, neg_mul, Function.iterate_zero_apply, Function.iterate_one, hdμ,
      ((genLaguerre ℝ (g - 1 / 2) n).hasDerivAt η).deriv, laguerreSeedMuI_def,
      laguerreSeedPolyI_one, eval_sub, eval_mul, eval_add, eval_C, eval_X]
    linear_combination ((g + 1 / 2 + η) * (genLaguerre ℝ (g - 1 / 2) n).derivative.eval η -
      (g + 3 / 2 + η) * (genLaguerre ℝ (g - 1 / 2) n).eval η) *
        (by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] : Real.exp (-η) * Real.exp η = 1)

/-- Exact degree witness: for every `g : ℝ` and `n : ℕ`, the `X_1` exceptional Laguerre polynomial
has exact degree `1 + n` (matching `ellMultiIndex ⟨{1}, ∅⟩ + n`). -/
theorem natDegree_multiIndexedLaguerrePoly_xOne (g : ℝ) (n : ℕ) :
    (multiIndexedLaguerrePoly g ⟨{1}, ∅⟩ n).natDegree = 1 + n := by
  refine le_antisymm (by simpa [ellMultiIndex_def] using
      natDegree_multiIndexedLaguerrePoly_le g ⟨{1}, ∅⟩ n) (le_natDegree_of_ne_zero ?_)
  rw [multiIndexedLaguerrePoly_xOne, coeff_sub]
  have hdeg1 : ((C (g + 1 / 2) + X) * (genLaguerre ℝ (g - 1 / 2) n).derivative).natDegree ≤ n := by
    by_cases hn : n = 0
    · subst hn; simp
    · refine le_trans natDegree_mul_le ?_
      have hd := natDegree_derivative_le (genLaguerre ℝ (g - 1 / 2) n)
      rw [natDegree_genLaguerre] at hd; rw [add_comm (C (g + 1 / 2)) X, natDegree_X_add_C]; omega
  rw [coeff_eq_zero_of_natDegree_lt (by omega : _ < 1 + n), add_mul, coeff_add, coeff_C_mul,
    show 1 + n = n + 1 by omega, coeff_X_mul,
    coeff_eq_zero_of_natDegree_lt (by simp [natDegree_genLaguerre]), mul_zero, zero_add, zero_sub,
    show (genLaguerre ℝ (g - 1 / 2) n).coeff n = (-1 : ℝ) ^ n / (n ! : ℝ) by
      have hlc := leadingCoeff_genLaguerre ℝ (g - 1 / 2) n
      rwa [leadingCoeff, natDegree_genLaguerre] at hlc]
  exact neg_ne_zero.mpr (div_ne_zero (pow_ne_zero _ (by norm_num))
    (Nat.cast_ne_zero.mpr n.factorial_ne_zero))

end Polynomials

/-! ### 3. Deformed Schrödinger Hamiltonian, factorization, and isospectrality -/

section DeformedSchrodinger

/-- The Darboux–Crum deformed Laguerre Schrödinger potential `U_D(x)`. -/
def laguerreDeformedPotential (g : ℝ) (D : MultiIndex) (x : ℝ) : ℝ :=
  ODE.crumPotential (laguerrePotential g) (laguerreSeedWaveTuple g D) x

theorem laguerreDeformedPotential_def (g : ℝ) (D : MultiIndex) (x : ℝ) :
    laguerreDeformedPotential g D x =
      ODE.crumPotential (laguerrePotential g) (laguerreSeedWaveTuple g D) x := (rfl)

@[simp] theorem laguerreDeformedPotential_empty (g x : ℝ) :
    laguerreDeformedPotential g ∅ x = laguerrePotential g x := by
  have : IsEmpty (Fin ((∅ : MultiIndex).dI.card + (∅ : MultiIndex).dII.card)) := by simp
  have hW : ODE.analyticWronskian (laguerreSeedWaveTuple g ∅) = fun _ ↦ 1 :=
    _root_.funext fun _ ↦ by rw [ODE.analyticWronskian_def, Matrix.det_isEmpty]
  simp [laguerreDeformedPotential_def, ODE.crumPotential_def, hW]

/-- The Darboux–Crum deformed Laguerre eigenfunction `φ_{D,n}(x)`. -/
def laguerreDeformedWave (g : ℝ) (D : MultiIndex) (n : ℕ) (x : ℝ) : ℝ :=
  ODE.crumTransform (laguerreSeedWaveTuple g D) (laguerreWave g n) x

theorem laguerreDeformedWave_def (g : ℝ) (D : MultiIndex) (n : ℕ) (x : ℝ) :
    laguerreDeformedWave g D n x =
      ODE.crumTransform (laguerreSeedWaveTuple g D) (laguerreWave g n) x := (rfl)

@[simp] theorem laguerreDeformedWave_empty (g : ℝ) (n : ℕ) (x : ℝ) :
    laguerreDeformedWave g ∅ n x = laguerreWave g n x := by
  have hm : 1 = (∅ : MultiIndex).dI.card + (∅ : MultiIndex).dII.card + 1 := by simp
  have : IsEmpty (Fin ((∅ : MultiIndex).dI.card + (∅ : MultiIndex).dII.card)) := by simp
  rw [laguerreDeformedWave_def, ODE.crumTransform_def, analyticWronskian_of_eq_one hm,
    ODE.analyticWronskian_def, Matrix.det_isEmpty,
    show finCongr hm 0 = Fin.last ((∅ : MultiIndex).dI.card + (∅ : MultiIndex).dII.card) from
      Fin.ext (by simp)]; simp

private lemma contDiffAt_sq (k : ℕ) (x : ℝ) : ContDiffAt ℝ (k : ℕ) (fun t : ℝ ↦ t ^ 2) x :=
  (contDiffAt_id (𝕜 := ℝ)).pow 2

private lemma contDiffAt_comp_sq {f : ℝ → ℝ} {k : ℕ} {x : ℝ}
    (hf : ContDiffAt ℝ (k : ℕ) f (x ^ 2)) : ContDiffAt ℝ (k : ℕ) (fun t ↦ f (t ^ 2)) x :=
  hf.comp (f := fun t : ℝ ↦ t ^ 2) x (contDiffAt_sq k x)

private lemma contDiffAt_poly_eval (p : ℝ[X]) (k : ℕ) (x : ℝ) :
    ContDiffAt ℝ (k : ℕ) (fun t : ℝ ↦ p.eval t) x := by
  rw [show (fun t : ℝ ↦ p.eval t) = fun t ↦ ∑ i ∈ Finset.range (p.natDegree + 1),
    p.coeff i * t ^ i from _root_.funext fun t ↦ p.eval_eq_sum_range t]
  exact ContDiffAt.sum fun i _ ↦ contDiffAt_const.mul ((contDiffAt_id (𝕜 := ℝ)).pow i)

private lemma contDiffAt_exp_rpow (c α : ℝ) (k : ℕ) {x : ℝ} (hx : 0 < x) :
    ContDiffAt ℝ (k : ℕ) (fun t : ℝ ↦ Real.exp (c * t ^ 2 / 2) * t ^ α) x :=
  (Real.contDiff_exp.contDiffAt.comp x
    ((contDiffAt_const.mul (contDiffAt_sq k x)).div_const 2)).mul
    ((contDiffAt_id (𝕜 := ℝ)).rpow_const_of_ne hx.ne')

private lemma contDiffAt_laguerreGround (g : ℝ) (k : ℕ) {x : ℝ} (hx : 0 < x) :
    ContDiffAt ℝ (k : ℕ) (laguerreGround g) x := by
  rw [show laguerreGround g = fun t ↦ Real.exp ((-1) * t ^ 2 / 2) * t ^ g from
    _root_.funext fun t ↦ by rw [laguerreGround_def]; ring_nf]
  exact contDiffAt_exp_rpow (-1) g k hx

private lemma contDiffAt_laguerreSeedMuTuple (g : ℝ) (D : MultiIndex) (k : ℕ)
    (j : Fin (D.dI.card + D.dII.card)) {η : ℝ} (hη : 0 < η) :
    ContDiffAt ℝ (k : ℕ) (laguerreSeedMuTuple g D j) η :=
  Fin.addCases (fun _ ↦ by rw [laguerreSeedMuTuple_castAdd]; exact
      Real.contDiff_exp.contDiffAt.mul (contDiffAt_poly_eval _ k η))
    (fun _ ↦ by rw [laguerreSeedMuTuple_natAdd]; exact
      ((contDiffAt_id (𝕜 := ℝ)).rpow_const_of_ne hη.ne').mul (contDiffAt_poly_eval _ k η)) j

private lemma contDiffAt_laguerreSeedWaveTuple (g : ℝ) (D : MultiIndex) (k : ℕ)
    (j : Fin (D.dI.card + D.dII.card)) {x : ℝ} (hx : 0 < x) :
    ContDiffAt ℝ (k : ℕ) (laguerreSeedWaveTuple g D j) x :=
  ((contDiffAt_laguerreGround g k hx).mul
    (contDiffAt_comp_sq (contDiffAt_laguerreSeedMuTuple g D k j (sq_pos_of_pos hx))))
    |>.congr_of_eventuallyEq (Filter.eventually_of_mem (Ioi_mem_nhds hx) fun _ ht ↦
      laguerreSeedWaveTuple_eq_ground_mul_mu g D j ht)

private lemma two_mul_choose_two_real (m : ℕ) :
    2 * ((m * (m - 1) / 2 : ℕ) : ℝ) = (m : ℝ) * ((m : ℝ) - 1) := by
  induction m with | zero => simp | succ k ih =>
    rw [Nat.add_sub_cancel, choose_two_succ]; push_cast; linarith

private lemma analyticWronskian_ground_mul_comp_sq {k : ℕ} (g : ℝ) (f : Fin k → ℝ → ℝ) {x : ℝ}
    (hx : 0 < x) (hf : ∀ j, ContDiffAt ℝ (k : ℕ) (f j) (x ^ 2)) :
    ODE.analyticWronskian (fun j t ↦ laguerreGround g t * f j (t ^ 2)) x =
      laguerreGround g x ^ k * (2 * x) ^ (k * (k - 1) / 2) * ODE.analyticWronskian f (x ^ 2) := by
  rw [ODE.analyticWronskian_mul_left (contDiffAt_laguerreGround g k hx)
      (fun j ↦ contDiffAt_comp_sq (hf j)),
    ODE.analyticWronskian_comp (contDiffAt_sq k x) hf,
    show deriv (fun t : ℝ ↦ t ^ 2) x = 2 * x by simp, mul_assoc]

private lemma analyticWronskian_laguerreSeedWaveTuple_factor (g : ℝ) (D : MultiIndex) {x : ℝ}
    (hx : 0 < x) :
    ODE.analyticWronskian (laguerreSeedWaveTuple g D) x =
      laguerreGround g x ^ (D.dI.card + D.dII.card) *
        (2 * x) ^ ((D.dI.card + D.dII.card) * (D.dI.card + D.dII.card - 1) / 2) *
        ODE.analyticWronskian (laguerreSeedMuTuple g D) (x ^ 2) := by
  rw [ODE.analyticWronskian_congr
      (g := fun j t ↦ laguerreGround g t * laguerreSeedMuTuple g D j (t ^ 2))
      (fun j ↦ Filter.eventually_of_mem (Ioi_mem_nhds hx) fun _ ht ↦
        laguerreSeedWaveTuple_eq_ground_mul_mu g D j ht),
    analyticWronskian_ground_mul_comp_sq g _ hx
      (fun j ↦ contDiffAt_laguerreSeedMuTuple g D _ j (sq_pos_of_pos hx))]

private lemma analyticWronskian_laguerreSeedWaveTuple_eq (g : ℝ) (D : MultiIndex) {x : ℝ}
    (hx : 0 < x) :
    let m := D.dI.card + D.dII.card
    let A : ℝ := ((m * (m - 1) / 2 : ℕ) : ℝ) + g * (m : ℝ) -
      (2 * (D.dI.card : ℝ) + 2 * g - 1) * (D.dII.card : ℝ)
    ODE.analyticWronskian (laguerreSeedWaveTuple g D) x =
      ((2 : ℝ) ^ (m * (m - 1) / 2) *
          Real.exp (((D.dI.card : ℝ) - (D.dII.card : ℝ)) * x ^ 2 / 2) * x ^ A) *
        (multiIndexedLaguerreDenomPoly g D).eval (x ^ 2) := by
  intro m A
  rw [analyticWronskian_laguerreSeedWaveTuple_factor g D hx,
    show ODE.analyticWronskian (laguerreSeedMuTuple g D) (x ^ 2) =
      x ^ (2 * -(((D.dI.card : ℝ) + g - 1 / 2) * D.dII.card)) *
        Real.exp ((D.dI.card : ℝ) * x ^ 2) * (multiIndexedLaguerreDenomPoly g D).eval (x ^ 2) by
      rw [← rpow_sq hx, eval_multiIndexedLaguerreDenomPoly g D (sq_pos_of_pos hx), ← mul_assoc,
        ← mul_assoc, mul_right_comm ((x ^ 2) ^ _) (Real.exp _), ← Real.rpow_add (sq_pos_of_pos hx),
        neg_add_cancel, Real.rpow_zero, one_mul, ← Real.exp_add,
        show (D.dI.card : ℝ) * x ^ 2 + -(D.dI.card : ℝ) * x ^ 2 = 0 by ring,
        Real.exp_zero, one_mul],
    laguerreGround_def, mul_pow, mul_pow, ← Real.exp_nat_mul, ← Real.rpow_mul_natCast hx.le,
    ← Real.rpow_natCast x (m * (m - 1) / 2),
    ← show Real.exp ((m : ℝ) * (-x ^ 2 / 2)) * Real.exp ((D.dI.card : ℝ) * x ^ 2) =
      Real.exp (((D.dI.card : ℝ) - (D.dII.card : ℝ)) * x ^ 2 / 2) by
      rw [← Real.exp_add]; congr 1; simp only [m, Nat.cast_add]; ring,
    ← show x ^ (g * (m : ℝ)) * x ^ ((m * (m - 1) / 2 : ℕ) : ℝ) *
      x ^ (2 * -(((D.dI.card : ℝ) + g - 1 / 2) * (D.dII.card : ℝ))) = x ^ A by
      rw [← Real.rpow_add hx, ← Real.rpow_add hx]; congr 1; dsimp [A]; ring]
  dsimp only [m]; ring

/-- **Exact wavefunction factorization**: for `0 < x` with `Ξ_D(x^2) ≠ 0`,
`φ_{D,n}(x) = 2^{M + N} (φ_0(x; g + M - N) / Ξ_D(x^2)) P_{D,n}(x^2)`. -/
theorem laguerreDeformedWave_eq (g : ℝ) (D : MultiIndex) (n : ℕ) {x : ℝ} (hx : 0 < x)
    (hΞ : (multiIndexedLaguerreDenomPoly g D).eval (x ^ 2) ≠ 0) :
    laguerreDeformedWave g D n x =
      (2 : ℝ) ^ (D.dI.card + D.dII.card) *
        (laguerreGround (g + (D.dI.card : ℝ) - (D.dII.card : ℝ)) x /
          (multiIndexedLaguerreDenomPoly g D).eval (x ^ 2)) *
        (multiIndexedLaguerrePoly g D n).eval (x ^ 2) := by
  let m := D.dI.card + D.dII.card
  let fμ : Fin (m + 1) → ℝ → ℝ :=
    Fin.snoc (laguerreSeedMuTuple g D) (fun t ↦ (genLaguerre ℝ (g - 1 / 2) n).eval t)
  have hnum : ODE.analyticWronskian (Fin.snoc (laguerreSeedWaveTuple g D) (laguerreWave g n)) x =
      laguerreGround g x ^ (m + 1) * (2 * x) ^ ((m + 1) * m / 2) *
        ODE.analyticWronskian fμ (x ^ 2) := by
    rw [ODE.analyticWronskian_congr (g := fun j t ↦ laguerreGround g t * fμ j (t ^ 2)) fun j ↦
        Filter.eventually_of_mem (Ioi_mem_nhds hx) fun t ht ↦
          Fin.lastCases (by dsimp [fμ]; rw [Fin.snoc_last, Fin.snoc_last, laguerreWave_def])
            (fun k ↦ by dsimp [fμ]; rw [Fin.snoc_castSucc, Fin.snoc_castSucc,
              laguerreSeedWaveTuple_eq_ground_mul_mu g D k ht]) j,
      analyticWronskian_ground_mul_comp_sq g fμ hx (Fin.lastCases
        (by simpa [fμ] using contDiffAt_poly_eval _ (m + 1) (x ^ 2)) fun k ↦ by
          simpa [fμ] using contDiffAt_laguerreSeedMuTuple g D (m + 1) k (sq_pos_of_pos hx)),
      Nat.add_sub_cancel]
  have hP := eval_multiIndexedLaguerrePoly g D n (sq_pos_of_pos hx)
  have hX := eval_multiIndexedLaguerreDenomPoly g D (sq_pos_of_pos hx)
  set W1 := ODE.analyticWronskian fμ (x ^ 2)
  set W0 := ODE.analyticWronskian (laguerreSeedMuTuple g D) (x ^ 2)
  have hW0 : W0 ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hX; exact hΞ hX
  have hxg : x ^ g * x ^ m =
      x ^ (g + (D.dI.card : ℝ) - (D.dII.card : ℝ)) * (x ^ 2) ^ (D.dII.card : ℝ) := by
    rw [← Real.rpow_natCast x m, rpow_sq hx, ← Real.rpow_add hx, ← Real.rpow_add hx]
    congr 1; simp only [m, Nat.cast_add]; ring
  rw [laguerreDeformedWave_def, ODE.crumTransform_def, hnum,
    analyticWronskian_laguerreSeedWaveTuple_factor g D hx, choose_two_succ, pow_succ,
    pow_add (2 * x), mul_pow (2 : ℝ) x m, hP, hX,
    show (x ^ 2) ^ (((D.dI.card : ℝ) + g + 1 / 2) * D.dII.card) =
      (x ^ 2) ^ (((D.dI.card : ℝ) + g - 1 / 2) * D.dII.card) * (x ^ 2) ^ (D.dII.card : ℝ) by
      rw [← Real.rpow_add (sq_pos_of_pos hx)]; congr 1; ring,
    laguerreGround_def, laguerreGround_def]
  change _ / _ = (2 : ℝ) ^ m * _ * (_ * _ * W1)
  have hφ0 : Real.exp (-x ^ 2 / 2) * x ^ g ≠ 0 := laguerreGround_ne_zero g hx
  have h2x : (2 * x) ^ ((D.dI.card + D.dII.card) * (D.dI.card + D.dII.card - 1) / 2) ≠ 0 := by
    positivity
  dsimp only [m] at hxg ⊢
  field_simp [hφ0, h2x, hW0, (Real.exp_pos _).ne',
    (Real.rpow_pos_of_pos (sq_pos_of_pos hx) _).ne']
  linear_combination W1 * hxg + x ^ g * x ^ (D.dI.card + D.dII.card) * W1 * mul_inv_cancel₀ hW0

/-- **Deformed potential reduction**: for `0 < x` with `Ξ_D(x^2) ≠ 0`,
`U_D(x) = U(x; g + M - N) - 2 (log |Ξ_D(x^2)|)''`. -/
theorem laguerreDeformedPotential_eq (g : ℝ) (D : MultiIndex) {x : ℝ} (hx : 0 < x)
    (hΞ : (multiIndexedLaguerreDenomPoly g D).eval (x ^ 2) ≠ 0) :
    laguerreDeformedPotential g D x =
      ODE.darbouxPotential (laguerrePotential (g + (D.dI.card : ℝ) - (D.dII.card : ℝ)))
        (fun t ↦ (multiIndexedLaguerreDenomPoly g D).eval (t ^ 2)) x := by
  let m := D.dI.card + D.dII.card; let b : ℝ := (D.dI.card : ℝ) - (D.dII.card : ℝ)
  let A : ℝ := ((m * (m - 1) / 2 : ℕ) : ℝ) + g * (m : ℝ) -
    (2 * (D.dI.card : ℝ) + 2 * g - 1) * (D.dII.card : ℝ)
  let Cfn : ℝ → ℝ := fun t ↦ (2 : ℝ) ^ (m * (m - 1) / 2) * Real.exp (b * t ^ 2 / 2) * t ^ A
  have hC_pos : ∀ t > 0, 0 < Cfn t := fun _ ht ↦
    mul_pos (mul_pos (by positivity) (Real.exp_pos _)) (Real.rpow_pos_of_pos ht A)
  have hev : (fun t ↦ Real.log |ODE.analyticWronskian (laguerreSeedWaveTuple g D) t|) =ᶠ[𝓝 x]
      fun t ↦ Real.log |Cfn t * (multiIndexedLaguerreDenomPoly g D).eval (t ^ 2)| :=
    Filter.eventually_of_mem (Ioi_mem_nhds hx) fun t ht ↦ by
      dsimp only; rw [analyticWronskian_laguerreSeedWaveTuple_eq g D ht]
  have hlog_ev : (fun t ↦ Real.log |Cfn t|) =ᶠ[𝓝 x]
      fun t ↦ Real.log ((2 : ℝ) ^ (m * (m - 1) / 2)) + b * t ^ 2 / 2 + A * Real.log t :=
    Filter.eventually_of_mem (Ioi_mem_nhds hx) fun t ht ↦ by
      dsimp only; rw [abs_of_pos (hC_pos t ht)]; dsimp [Cfn]
      rw [Real.log_mul (mul_ne_zero (by positivity) (Real.exp_pos _).ne')
          (Real.rpow_pos_of_pos ht A).ne',
        Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp, Real.log_rpow ht]
  have hd1_ev : deriv (fun t ↦ Real.log |Cfn t|) =ᶠ[𝓝 x] fun t ↦ b * t + A / t := by
    filter_upwards [hlog_ev.deriv, Ioi_mem_nhds hx] with t ht htp
    rw [ht]; exact ((((((hasDerivAt_pow 2 t).const_mul b).div_const 2).const_add _).congr_deriv
      (by ring)).fun_add (by simpa [div_eq_mul_inv] using
        ((hasDerivAt_id t).log htp.ne').const_mul A)).deriv
  rw [laguerreDeformedPotential_def, ODE.crumPotential_def, ODE.darbouxPotential_def,
    hev.deriv.deriv_eq,
    ODE.deriv_deriv_log_abs_mul (by
        rw [show Cfn = fun t ↦ (2 : ℝ) ^ (m * (m - 1) / 2) * (Real.exp (b * t ^ 2 / 2) * t ^ A)
          from _root_.funext fun t ↦ by dsimp [Cfn]; ring]
        exact contDiffAt_const.mul (contDiffAt_exp_rpow b A 2 hx))
      (contDiffAt_comp_sq (contDiffAt_poly_eval _ 2 (x ^ 2))) (hC_pos x hx).ne' hΞ,
    hd1_ev.deriv_eq, (hasDerivAt_lin_div b A hx).deriv, laguerrePotential_def,
    laguerrePotential_def]
  have hxne : x ≠ 0 := hx.ne'; field_simp [hxne]; dsimp [b]
  linear_combination (by have hch := two_mul_choose_two_real m; dsimp [A, m] at hch ⊢
                         push_cast at hch ⊢; linarith : g * (g - 1) + 2 * A =
      (g + (D.dI.card : ℝ) - (D.dII.card : ℝ)) * (g + (D.dI.card : ℝ) - (D.dII.card : ℝ) - 1))

/-- **Darboux–Crum isospectrality**: at every `0 < x` where all prefix Wronskians of the `M + N`
seed wavefunctions are nonzero, `H_D φ_{D,n}(x) = 4n φ_{D,n}(x)`. -/
theorem schrodingerOp_laguerreDeformedWave (g : ℝ) (D : MultiIndex) (n : ℕ) {x : ℝ} (hx : 0 < x)
    (hW : ∀ (k : ℕ) (hk : k ≤ D.dI.card + D.dII.card),
      ODE.analyticWronskian
        (fun i : Fin k ↦ laguerreSeedWaveTuple g D (Fin.castLE hk i)) x ≠ 0) :
    ODE.schrodingerOp (laguerreDeformedPotential g D) (laguerreDeformedWave g D n) x =
      laguerreEnergy n * laguerreDeformedWave g D n x :=
  ODE.schrodingerOp_crumTransform (Eψ := laguerreSeedEnergyTuple g D)
    (fun j ↦ contDiffAt_laguerreSeedWaveTuple g D (D.dI.card + D.dII.card + 2) j hx)
    (by rw [show laguerreWave g n = fun t ↦ laguerreGround g t *
          (genLaguerre ℝ (g - 1 / 2) n).eval (t ^ 2) from _root_.funext (laguerreWave_def g n)]
        exact (contDiffAt_laguerreGround g _ hx).mul
          (contDiffAt_comp_sq (contDiffAt_poly_eval _ _ (x ^ 2))))
    (fun j ↦ Filter.eventually_of_mem (Ioi_mem_nhds hx) fun _ ht ↦
      schrodingerOp_laguerreSeedWaveTuple g D j ht)
    (Filter.eventually_of_mem (Ioi_mem_nhds hx) fun _ ht ↦ schrodingerOp_laguerreWave g n ht) hW

end DeformedSchrodinger

/-! ### 4. Unconditional nonvanishing of `Ξ_D` and cleared Fuchsian differential equation -/

section FuchsianODE

/-- Cleared second-order Fuchsian differential operator on `ℝ[X]` governing multi-indexed Laguerre
polynomials (corresponding to `-1/4 * Ξ_D * H̃_D`). -/
def laguerreClearedFuchsianOp (g : ℝ) (D : MultiIndex) (P : ℝ[X]) : ℝ[X] :=
  let Ξ := multiIndexedLaguerreDenomPoly g D
  let gHat : ℝ := g + (D.dI.card : ℝ) - (D.dII.card : ℝ)
  Ξ * (X * P.derivative.derivative + (C (gHat + 1 / 2) - X) * P.derivative) -
    2 * X * Ξ.derivative * P.derivative +
    (X * Ξ.derivative.derivative - (C (gHat - 1 / 2) - X) * Ξ.derivative) * P

theorem laguerreClearedFuchsianOp_def (g : ℝ) (D : MultiIndex) (P : ℝ[X]) :
    laguerreClearedFuchsianOp g D P =
      multiIndexedLaguerreDenomPoly g D * (X * P.derivative.derivative +
          (C (g + (D.dI.card : ℝ) - (D.dII.card : ℝ) + 1 / 2) - X) * P.derivative) -
        2 * X * (multiIndexedLaguerreDenomPoly g D).derivative * P.derivative +
        (X * (multiIndexedLaguerreDenomPoly g D).derivative.derivative -
          (C (g + (D.dI.card : ℝ) - (D.dII.card : ℝ) - 1 / 2) - X) *
            (multiIndexedLaguerreDenomPoly g D).derivative) * P := (rfl)

private lemma poly_eq_zero_of_eqOn_Ioo_sq {p : ℝ[X]} {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hzero : ∀ x ∈ Set.Ioo a b, p.eval (x ^ 2) = 0) : p = 0 :=
  Polynomial.eq_zero_of_infinite_isRoot p
    ((Set.Ioo_infinite (sq_lt_sq' (by linarith) hab)).mono fun η hη ↦ by
      simpa [Polynomial.IsRoot, Real.sq_sqrt (lt_of_le_of_lt (sq_nonneg a) hη.1).le] using
        hzero (Real.sqrt η)
          ⟨(Real.lt_sqrt ha).mpr hη.1, (Real.sqrt_lt' (lt_of_le_of_lt ha hab)).mpr hη.2⟩)

private lemma not_eqOn_zero_laguerreSeedWaveTuple (g : ℝ) (D : MultiIndex)
    (j : Fin (D.dI.card + D.dII.card)) {c d : ℝ} (hc : 0 ≤ c) (hcd : c < d) :
    ¬ Set.EqOn (laguerreSeedWaveTuple g D j) 0 (Set.Ioo c d) := fun heq ↦
  Fin.addCases (fun _ h ↦ laguerreSeedPolyI_ne_zero g _ (poly_eq_zero_of_eqOn_Ioo_sq hc hcd
      fun x hx ↦ by
        have h0 := h hx; simp only [laguerreSeedWaveTuple_castAdd, laguerreSeedWaveI_def,
          Pi.zero_apply, mul_eq_zero, Real.exp_ne_zero, false_or] at h0
        exact h0.resolve_left (Real.rpow_pos_of_pos (lt_of_le_of_lt hc hx.1) g).ne'))
    (fun _ h ↦ laguerreSeedPolyII_ne_zero g _ (poly_eq_zero_of_eqOn_Ioo_sq hc hcd fun x hx ↦ by
      have h0 := h hx; simp only [laguerreSeedWaveTuple_natAdd, laguerreSeedWaveII_def,
        Pi.zero_apply, mul_eq_zero, Real.exp_ne_zero, false_or] at h0
      exact h0.resolve_left (Real.rpow_pos_of_pos (lt_of_le_of_lt hc hx.1) (1 - g)).ne')) j heq

private lemma exists_Ioo_prefix_wronskians_ne_zero (g : ℝ) (D : MultiIndex) :
    ∀ (k : ℕ) (hk : k ≤ D.dI.card + D.dII.card),
      ∃ a b : ℝ, 0 < a ∧ a < b ∧
        ∀ x ∈ Set.Ioo a b, ∀ (r : ℕ) (hr : r ≤ k),
          ODE.analyticWronskian
            (fun i : Fin r ↦ laguerreSeedWaveTuple g D (Fin.castLE (hr.trans hk) i)) x ≠ 0 := by
  intro k; induction k with
  | zero => intro _; exact ⟨1, 2, zero_lt_one, one_lt_two, fun _ _ r hr ↦ by
      obtain rfl := Nat.eq_zero_of_le_zero hr; simp⟩
  | succ k ih =>
    intro hk1; obtain ⟨a, b, ha, hab, hprev⟩ := ih (Nat.le_of_succ_le hk1)
    have hnot := ODE.not_eqOn_zero_analyticWronskian_of_distinct_energies (a := a) (b := b)
      (U := laguerrePotential g) (ψ := laguerreSeedWaveTuple g D)
      (Eψ := laguerreSeedEnergyTuple g D)
      (fun j _ hx ↦ (contDiffAt_laguerreSeedWaveTuple g D _ j (ha.trans hx.1)).contDiffWithinAt)
      (fun j _ hx ↦ schrodingerOp_laguerreSeedWaveTuple g D j (ha.trans hx.1))
      (injective_laguerreSeedEnergyTuple g D)
      (fun j c d hac hcd _ ↦ not_eqOn_zero_laguerreSeedWaveTuple g D j (le_trans ha.le hac) hcd)
      (k + 1) hk1 a b le_rfl hab le_rfl
    obtain ⟨x₀, hx₀, hW₀⟩ : ∃ x₀ ∈ Set.Ioo a b, ODE.analyticWronskian
        (fun i : Fin (k + 1) ↦ laguerreSeedWaveTuple g D (Fin.castLE hk1 i)) x₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact hnot fun x hx ↦ hall x hx
    obtain ⟨δ, hδpos, hball⟩ := Metric.mem_nhds_iff.mp
      (((ODE.contDiffAt_analyticWronskian (n := 0) fun _ ↦
        contDiffAt_laguerreSeedWaveTuple g D (0 + (k + 1 - 1)) _
          (ha.trans hx₀.1)).continuousAt).eventually_ne hW₀)
    let δ' := min δ (min (x₀ - a) (b - x₀))
    have hδ' : 0 < δ' ∧ δ' ≤ δ ∧ a ≤ x₀ - δ' ∧ x₀ + δ' ≤ b :=
      ⟨lt_min hδpos (lt_min (sub_pos.mpr hx₀.1) (sub_pos.mpr hx₀.2)), min_le_left _ _,
       by linarith [le_trans (min_le_right δ _) (min_le_left (x₀ - a) (b - x₀))],
       by linarith [le_trans (min_le_right δ _) (min_le_right (x₀ - a) (b - x₀))]⟩
    refine ⟨x₀ - δ', x₀ + δ', lt_of_lt_of_le ha hδ'.2.2.1, by linarith, fun x hx r hr ↦ ?_⟩
    rcases eq_or_lt_of_le hr with rfl | hlt
    · exact hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]
                      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    · exact hprev x (Set.Ioo_subset_Ioo hδ'.2.2.1 hδ'.2.2.2 hx) r (Nat.lt_succ_iff.mp hlt)

/-- **Unconditional nonvanishing of `Ξ_D`**: for every `g : ℝ` and `D : MultiIndex`,
`multiIndexedLaguerreDenomPoly g D ≠ 0` in `ℝ[X]`. -/
theorem multiIndexedLaguerreDenomPoly_ne_zero (g : ℝ) (D : MultiIndex) :
    multiIndexedLaguerreDenomPoly g D ≠ 0 := fun hzero ↦ by
  obtain ⟨a, b, ha, hab, hW⟩ :=
    exists_Ioo_prefix_wronskians_ne_zero g D (D.dI.card + D.dII.card) le_rfl
  have hx : (a + b) / 2 ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
  have hWm : ODE.analyticWronskian (laguerreSeedWaveTuple g D) ((a + b) / 2) ≠ 0 := by
    simpa using hW _ hx (D.dI.card + D.dII.card) le_rfl
  rw [analyticWronskian_laguerreSeedWaveTuple_eq g D (ha.trans hx.1), hzero, eval_zero, mul_zero]
    at hWm; exact hWm rfl

/-- **Unconditional polynomial Fuchsian eigenvalue identity in `ℝ[X]`**: for every `g : ℝ`,
`D : MultiIndex`, and `n : ℕ`,
`laguerreClearedFuchsianOp g D (P_{D,n}) = -C n * Ξ_D * P_{D,n}`. -/
theorem laguerreClearedFuchsianOp_multiIndexedLaguerrePoly (g : ℝ) (D : MultiIndex) (n : ℕ) :
    laguerreClearedFuchsianOp g D (multiIndexedLaguerrePoly g D n) =
      -C (n : ℝ) * multiIndexedLaguerreDenomPoly g D * multiIndexedLaguerrePoly g D n := by
  let m := D.dI.card + D.dII.card
  let gHat : ℝ := g + (D.dI.card : ℝ) - (D.dII.card : ℝ)
  let Ξ := multiIndexedLaguerreDenomPoly g D; let P := multiIndexedLaguerrePoly g D n
  suffices hzero : laguerreClearedFuchsianOp g D P + C (n : ℝ) * Ξ * P = 0 by
    linear_combination hzero
  obtain ⟨a, b, ha, hab, hW⟩ := exists_Ioo_prefix_wronskians_ne_zero g D m le_rfl
  refine poly_eq_zero_of_eqOn_Ioo_sq ha.le hab fun x hx ↦ ?_
  have hxpos : 0 < x := ha.trans hx.1
  have hΞne : ∀ t ∈ Set.Ioo a b, Ξ.eval (t ^ 2) ≠ 0 := fun t ht h0 ↦ by
    have h1 : ODE.analyticWronskian (laguerreSeedWaveTuple g D) t ≠ 0 := by
      simpa using hW t ht m le_rfl
    rw [analyticWronskian_laguerreSeedWaveTuple_eq g D (ha.trans ht.1), h0, mul_zero] at h1
    exact h1 rfl
  have heig := schrodingerOp_laguerreDeformedWave g D n hxpos (hW x hx)
  have hwave_ev : laguerreDeformedWave g D n =ᶠ[𝓝 x]
      fun t ↦ (2 : ℝ) ^ m * ((laguerreGround gHat t / Ξ.eval (t ^ 2)) * P.eval (t ^ 2)) :=
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hx) fun t ht ↦ by
      rw [laguerreDeformedWave_eq g D n (ha.trans ht.1) (hΞne t ht)]; ring
  rw [ODE.schrodingerOp_congr (laguerreDeformedPotential_eq g D hxpos (hΞne x hx)) hwave_ev,
    ODE.schrodingerOp_smul, hwave_ev.eq_of_nhds, laguerreEnergy_def] at heig
  have hφne : laguerreGround gHat x ≠ 0 := laguerreGround_ne_zero gHat hxpos
  have hΞx : Ξ.eval (x ^ 2) ≠ 0 := hΞne x hx
  have hgauge := ODE.schrodingerOp_gauge_div_comp_eq (U := laguerrePotential gHat)
    (φ₀ := laguerreGround gHat) (η := fun t ↦ t ^ 2) (Ξ := fun t ↦ Ξ.eval t) (P := fun t ↦ P.eval t)
    (contDiffAt_laguerreGround gHat 2 hxpos) (contDiffAt_sq 2 x)
    (contDiffAt_poly_eval Ξ 2 (x ^ 2)) (contDiffAt_poly_eval P 2 (x ^ 2)) hφne hΞx
  rw [mul_left_cancel₀ (by positivity : (2 : ℝ) ^ m ≠ 0) (by linear_combination heig :
      (2 : ℝ) ^ m * ODE.schrodingerOp
          (ODE.darbouxPotential (laguerrePotential gHat) (fun t ↦ Ξ.eval (t ^ 2)))
          (fun t ↦ (laguerreGround gHat t / Ξ.eval (t ^ 2)) * P.eval (t ^ 2)) x =
        (2 : ℝ) ^ m * (4 * (n : ℝ) * ((laguerreGround gHat x / Ξ.eval (x ^ 2)) * P.eval (x ^ 2)))),
    show (laguerreGround gHat x / Ξ.eval (x ^ 2))⁻¹ *
      (4 * (n : ℝ) * (laguerreGround gHat x / Ξ.eval (x ^ 2) * P.eval (x ^ 2))) =
      4 * (n : ℝ) * P.eval (x ^ 2) by field_simp [hφne, hΞx],
    show deriv (fun t : ℝ ↦ t ^ 2) x = 2 * x by simp,
    show deriv (deriv (fun t : ℝ ↦ t ^ 2)) x = 2 by
      rw [show deriv (fun t : ℝ ↦ t ^ 2) = fun t ↦ 2 * t from _root_.funext fun _ ↦ by simp]; simp,
    show deriv (laguerreGround gHat) x = (-x + gHat / x) * laguerreGround gHat x by
      rw [show laguerreGround gHat = fun t ↦ Real.exp ((-1) * t ^ 2 / 2) * t ^ gHat from
        _root_.funext fun t ↦ by rw [laguerreGround_def]; ring_nf,
        (hasDerivAt_exp_rpow_aux (-1) gHat hxpos).deriv]; ring,
    show ODE.schrodingerOp (laguerrePotential gHat) (laguerreGround gHat) x = 0 by
      simpa [show laguerreWave gHat 0 = laguerreGround gHat from
        _root_.funext (laguerreWave_zero gHat)] using schrodingerOp_laguerreWave gHat 0 hxpos,
    show deriv (fun t ↦ P.eval t) (x ^ 2) = P.derivative.eval (x ^ 2) from (P.hasDerivAt _).deriv,
    show deriv (deriv (fun t ↦ P.eval t)) (x ^ 2) = P.derivative.derivative.eval (x ^ 2) from
      by simpa using deriv_iterate_eval_poly 2 P (x ^ 2),
    show deriv (fun t ↦ Ξ.eval t) (x ^ 2) = Ξ.derivative.eval (x ^ 2) from (Ξ.hasDerivAt _).deriv,
    show deriv (deriv (fun t ↦ Ξ.eval t)) (x ^ 2) = Ξ.derivative.derivative.eval (x ^ 2) from
      by simpa using deriv_iterate_eval_poly 2 Ξ (x ^ 2)] at hgauge
  have hxne : x ≠ 0 := hxpos.ne'; field_simp [hxne, hφne, hΞx] at hgauge
  rw [eval_add, eval_mul, eval_mul, eval_C, laguerreClearedFuchsianOp_def]
  simp only [eval_add, eval_sub, eval_mul, eval_C, eval_X, eval_ofNat]
  refine mul_left_cancel₀ hφne ?_; dsimp [gHat, Ξ, P] at hgauge ⊢
  linear_combination (1 / 4 : ℝ) * hgauge

end FuchsianODE

end Polynomial

end
