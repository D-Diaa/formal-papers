module

public import PaperLib.Analysis.ODE.CrumDarboux
public import PaperLib.Analysis.OrthogonalPolynomials.Jacobi
public import PaperLib.Analysis.OrthogonalPolynomials.MultiIndexed.Basic

import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Multi-Indexed Jacobi Polynomials

Odake–Sasaki multi-indexed Jacobi polynomials and denominator polynomials in `ℝ[X]` from the
Pöschl–Teller Schrödinger system, type-I/II virtual state seeds, Wronskian clearing, Darboux–Crum
isospectrality, and the cleared Fuchsian differential operator.

## Main declarations (`Polynomial`)

* Baseline & seeds: `jacobiPotential`, `jacobiGround`, `jacobiEnergy`, `jacobiWave`,
  `jacobiSeedPolyI`/`II`, `jacobiSeedMuI`/`II`, `jacobiSeedWaveI`/`II`, `jacobiSeedEnergyI`/`II`,
  `schrodingerOp_jacobiGround`/`Wave`/`SeedWaveI`/`SeedWaveII`, `IsAdmissibleJacobiParams`.
* Multi-indexed polynomials: `jacobiSeedMuTuple`/`WaveTuple`/`EnergyTuple`, `jacobiWronskianBlock`,
  `multiIndexedJacobiDenomPoly`/`Poly`, `eval_multiIndexedJacobiDenomPoly`/`Poly`,
  `natDegree_multiIndexedJacobiDenomPoly`/`Poly_le`, `*_empty`, `*_xOne`.
* Deformed system & ODE: `jacobiDeformedPotential`/`Wave`,
  `analyticWronskian_jacobiSeedWaveTuple_eq`, `jacobiDeformedWave_eq`,
  `jacobiDeformedPotential_eq_darbouxPotential`, `schrodingerOp_jacobiDeformedWave`,
  `jacobiClearedFuchsianOp`, `jacobiClearedFuchsianOp_multiIndexedJacobiPoly`.
-/

public section
noncomputable section
open Finset Filter Set
open scoped ContDiff Nat Topology
namespace Polynomial

/-! ### 1. Pöschl–Teller baseline and type-I / type-II virtual state seed solutions -/

/-- Pöschl–Teller potential `g(g - 1) / sin² x + h(h - 1) / cos² x - (g + h)²` on `(0, π/2)`. -/
def jacobiPotential (g h x : ℝ) : ℝ :=
  g * (g - 1) / Real.sin x ^ 2 + h * (h - 1) / Real.cos x ^ 2 - (g + h) ^ 2

theorem jacobiPotential_def (g h x : ℝ) : jacobiPotential g h x =
    g * (g - 1) / Real.sin x ^ 2 + h * (h - 1) / Real.cos x ^ 2 - (g + h) ^ 2 := (rfl)

/-- Ground-state Pöschl–Teller wavefunction `φ₀(x; g, h) = (sin x)^g (cos x)^h`. -/
def jacobiGround (g h x : ℝ) : ℝ := Real.sin x ^ g * Real.cos x ^ h

theorem jacobiGround_def (g h x : ℝ) : jacobiGround g h x = Real.sin x ^ g * Real.cos x ^ h := (rfl)

/-- Eigenvalue `E(n; g, h) = 4 n (n + g + h)` of the Pöschl–Teller Schrödinger operator. -/
def jacobiEnergy (g h : ℝ) (n : ℕ) : ℝ := 4 * (n : ℝ) * ((n : ℝ) + g + h)

theorem jacobiEnergy_def (g h : ℝ) (n : ℕ) :
    jacobiEnergy g h n = 4 * (n : ℝ) * ((n : ℝ) + g + h) := (rfl)

@[simp, grind =] theorem jacobiEnergy_zero (g h : ℝ) : jacobiEnergy g h 0 = 0 := by
  simp [jacobiEnergy_def]

/-- `n`-th eigenfunction `φ_n(x; g, h) = φ₀(x; g, h) P_n^{(g - 1/2, h - 1/2)}(cos 2x)`. -/
def jacobiWave (g h : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  jacobiGround g h x * (jacobiPoly ℝ (g - 1 / 2) (h - 1 / 2) n).eval (Real.cos (2 * x))

theorem jacobiWave_def (g h : ℝ) (n : ℕ) (x : ℝ) : jacobiWave g h n x =
    jacobiGround g h x * (jacobiPoly ℝ (g - 1 / 2) (h - 1 / 2) n).eval (Real.cos (2 * x)) := (rfl)

@[simp, grind =] theorem jacobiWave_zero (g h x : ℝ) : jacobiWave g h 0 x = jacobiGround g h x := by
  simp [jacobiWave_def]

/-- Type-I virtual state seed polynomial `ξ^I_v(X) = P_v^{(g - 1/2, 1/2 - h)}(X)`. -/
def jacobiSeedPolyI (g h : ℝ) (v : ℕ) : ℝ[X] := jacobiPoly ℝ (g - 1 / 2) (1 / 2 - h) v

theorem jacobiSeedPolyI_def (g h : ℝ) (v : ℕ) :
    jacobiSeedPolyI g h v = jacobiPoly ℝ (g - 1 / 2) (1 / 2 - h) v := (rfl)

/-- Type-I Wronskian seed factor `μ^I_v(η) = ((1 + η)/2)^{1/2 - h} ξ^I_v(η)`. -/
def jacobiSeedMuI (g h : ℝ) (v : ℕ) (η : ℝ) : ℝ :=
  ((1 + η) / 2) ^ (1 / 2 - h) * (jacobiSeedPolyI g h v).eval η

theorem jacobiSeedMuI_def (g h : ℝ) (v : ℕ) (η : ℝ) :
    jacobiSeedMuI g h v η = ((1 + η) / 2) ^ (1 / 2 - h) * (jacobiSeedPolyI g h v).eval η := (rfl)

/-- Type-I virtual state wavefunction `(sin x)^g (cos x)^{1 - h} ξ^I_v(cos 2x)`. -/
def jacobiSeedWaveI (g h : ℝ) (v : ℕ) (x : ℝ) : ℝ :=
  Real.sin x ^ g * Real.cos x ^ (1 - h) * (jacobiSeedPolyI g h v).eval (Real.cos (2 * x))

theorem jacobiSeedWaveI_def (g h : ℝ) (v : ℕ) (x : ℝ) : jacobiSeedWaveI g h v x =
    Real.sin x ^ g * Real.cos x ^ (1 - h) *
      (jacobiSeedPolyI g h v).eval (Real.cos (2 * x)) := (rfl)

/-- Type-I virtual state energy `E^I(v) = -4 (g + v + 1/2) (h - v - 1/2)`. -/
def jacobiSeedEnergyI (g h : ℝ) (v : ℕ) : ℝ := -4 * (g + (v : ℝ) + 1 / 2) * (h - (v : ℝ) - 1 / 2)

theorem jacobiSeedEnergyI_def (g h : ℝ) (v : ℕ) :
    jacobiSeedEnergyI g h v = -4 * (g + (v : ℝ) + 1 / 2) * (h - (v : ℝ) - 1 / 2) := (rfl)

/-- Type-II virtual state seed polynomial `ξ^{II}_v(X) = P_v^{(1/2 - g, h - 1/2)}(X)`. -/
def jacobiSeedPolyII (g h : ℝ) (v : ℕ) : ℝ[X] := jacobiPoly ℝ (1 / 2 - g) (h - 1 / 2) v

theorem jacobiSeedPolyII_def (g h : ℝ) (v : ℕ) :
    jacobiSeedPolyII g h v = jacobiPoly ℝ (1 / 2 - g) (h - 1 / 2) v := (rfl)

/-- Type-II Wronskian seed factor `μ^{II}_v(η) = ((1 - η)/2)^{1/2 - g} ξ^{II}_v(η)`. -/
def jacobiSeedMuII (g h : ℝ) (v : ℕ) (η : ℝ) : ℝ :=
  ((1 - η) / 2) ^ (1 / 2 - g) * (jacobiSeedPolyII g h v).eval η

theorem jacobiSeedMuII_def (g h : ℝ) (v : ℕ) (η : ℝ) :
    jacobiSeedMuII g h v η = ((1 - η) / 2) ^ (1 / 2 - g) * (jacobiSeedPolyII g h v).eval η := (rfl)

/-- Type-II virtual state wavefunction `(sin x)^{1 - g} (cos x)^h ξ^{II}_v(cos 2x)`. -/
def jacobiSeedWaveII (g h : ℝ) (v : ℕ) (x : ℝ) : ℝ :=
  Real.sin x ^ (1 - g) * Real.cos x ^ h * (jacobiSeedPolyII g h v).eval (Real.cos (2 * x))

theorem jacobiSeedWaveII_def (g h : ℝ) (v : ℕ) (x : ℝ) : jacobiSeedWaveII g h v x =
    Real.sin x ^ (1 - g) * Real.cos x ^ h *
      (jacobiSeedPolyII g h v).eval (Real.cos (2 * x)) := (rfl)

/-- Type-II virtual state energy `E^{II}(v) = -4 (g - v - 1/2) (h + v + 1/2)`. -/
def jacobiSeedEnergyII (g h : ℝ) (v : ℕ) : ℝ := -4 * (g - (v : ℝ) - 1 / 2) * (h + (v : ℝ) + 1 / 2)

theorem jacobiSeedEnergyII_def (g h : ℝ) (v : ℕ) :
    jacobiSeedEnergyII g h v = -4 * (g - (v : ℝ) - 1 / 2) * (h + (v : ℝ) + 1 / 2) := (rfl)

private lemma sin_pos_Ioo {x : ℝ} (hx : x ∈ Ioo 0 (Real.pi / 2)) : 0 < Real.sin x :=
  Real.sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2, Real.pi_pos])

private lemma cos_pos_Ioo {x : ℝ} (hx : x ∈ Ioo 0 (Real.pi / 2)) : 0 < Real.cos x :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1, Real.pi_pos], hx.2⟩

private lemma one_add_cos2 (x : ℝ) : (1 + Real.cos (2 * x)) / 2 = Real.cos x ^ 2 := by
  rw [Real.cos_two_mul]; ring

private lemma one_sub_cos2 (x : ℝ) : (1 - Real.cos (2 * x)) / 2 = Real.sin x ^ 2 := by
  have := Real.sin_sq_add_cos_sq x; rw [Real.cos_two_mul]; linarith

private lemma cos2_mem_Ioo {x : ℝ} (hx : x ∈ Ioo 0 (Real.pi / 2)) :
    Real.cos (2 * x) ∈ Ioo (-1 : ℝ) 1 :=
  ⟨by nlinarith [one_add_cos2 x, sq_pos_of_pos (cos_pos_Ioo hx)],
   by nlinarith [one_sub_cos2 x, sq_pos_of_pos (sin_pos_Ioo hx)]⟩

private lemma rpow_sq_eq {y a : ℝ} (hy : 0 < y) : (y ^ 2) ^ a = y ^ (2 * a) := by
  rw [← Real.rpow_natCast y 2, ← Real.rpow_mul hy.le]; norm_num

private lemma rpow_flip_eq {y a : ℝ} (hy : 0 < y) :
    y ^ a * (y ^ 2) ^ (1 / 2 - a) = y ^ (1 - a) := by
  rw [rpow_sq_eq hy, ← Real.rpow_add hy]; congr 1; ring

/-- Positivity of `Polynomial.jacobiGround` on `(0, π/2)`. -/
theorem jacobiGround_pos (g h : ℝ) {x : ℝ} (hx : x ∈ Ioo 0 (Real.pi / 2)) :
    0 < jacobiGround g h x :=
  mul_pos (Real.rpow_pos_of_pos (sin_pos_Ioo hx) g) (Real.rpow_pos_of_pos (cos_pos_Ioo hx) h)

/-- Factorization of `Polynomial.jacobiSeedWaveI` via `jacobiGround` and `jacobiSeedMuI`. -/
theorem jacobiSeedWaveI_eq_ground_mul_muI (g h : ℝ) (v : ℕ) {x : ℝ}
    (hx : x ∈ Ioo 0 (Real.pi / 2)) :
    jacobiSeedWaveI g h v x = jacobiGround g h x * jacobiSeedMuI g h v (Real.cos (2 * x)) := by
  rw [jacobiSeedWaveI_def, jacobiGround_def, jacobiSeedMuI_def, one_add_cos2,
    ← rpow_flip_eq (cos_pos_Ioo hx)]; ring

/-- Factorization of `Polynomial.jacobiSeedWaveII` via `jacobiGround` and `jacobiSeedMuII`. -/
theorem jacobiSeedWaveII_eq_ground_mul_muII (g h : ℝ) (v : ℕ) {x : ℝ}
    (hx : x ∈ Ioo 0 (Real.pi / 2)) :
    jacobiSeedWaveII g h v x = jacobiGround g h x * jacobiSeedMuII g h v (Real.cos (2 * x)) := by
  rw [jacobiSeedWaveII_def, jacobiGround_def, jacobiSeedMuII_def, one_sub_cos2,
    ← rpow_flip_eq (sin_pos_Ioo hx)]; ring

private lemma contDiffAt_jacobiGround (g h : ℝ) {x : ℝ} (hx : x ∈ Ioo 0 (Real.pi / 2)) :
    ContDiffAt ℝ ⊤ (jacobiGround g h) x :=
  (Real.contDiff_sin.contDiffAt.rpow_const_of_ne (sin_pos_Ioo hx).ne').mul
    (Real.contDiff_cos.contDiffAt.rpow_const_of_ne (cos_pos_Ioo hx).ne')

private lemma contDiffAt_cos2 (x : ℝ) : ContDiffAt ℝ ⊤ (fun t : ℝ ↦ Real.cos (2 * t)) x :=
  Real.contDiff_cos.contDiffAt.comp x (contDiffAt_const.mul contDiffAt_id)

private lemma contDiffAt_poly_eval (P : ℝ[X]) (y : ℝ) : ContDiffAt ℝ ⊤ (fun t ↦ P.eval t) y :=
  P.induction_on' (fun _ _ hp hq ↦ by simpa only [eval_add] using hp.add hq) fun n a ↦ by
    simpa only [eval_monomial] using
      (contDiffAt_const.mul (contDiffAt_id.pow n) : ContDiffAt ℝ ⊤ (fun t : ℝ ↦ a * t ^ n) y)

private lemma hasDerivAt_jacobiGround (g h : ℝ) {x : ℝ} (hx : x ∈ Ioo 0 (Real.pi / 2)) :
    HasDerivAt (jacobiGround g h)
      ((g * (Real.cos x / Real.sin x) - h * (Real.sin x / Real.cos x)) * jacobiGround g h x) x := by
  have hs := sin_pos_Ioo hx; have hc := cos_pos_Ioo hx
  refine (((Real.hasDerivAt_sin x).rpow_const (p := g) (Or.inl hs.ne')).fun_mul
    ((Real.hasDerivAt_cos x).rpow_const (p := h) (Or.inl hc.ne'))).congr_deriv ?_
  rw [jacobiGround_def, Real.rpow_sub hs, Real.rpow_one, Real.rpow_sub hc, Real.rpow_one]
  field_simp [hs.ne', hc.ne']; ring

private lemma hasDerivAt_cot_sub_tan (a b : ℝ) {x : ℝ} (hx : x ∈ Ioo 0 (Real.pi / 2)) :
    HasDerivAt (fun t ↦ a * (Real.cos t / Real.sin t) - b * (Real.sin t / Real.cos t))
      (-(a / Real.sin x ^ 2 + b / Real.cos x ^ 2)) x := by
  have hs := sin_pos_Ioo hx; have hc := cos_pos_Ioo hx
  refine ((((Real.hasDerivAt_cos x).fun_div (Real.hasDerivAt_sin x) hs.ne').const_mul a).fun_sub
    (((Real.hasDerivAt_sin x).fun_div (Real.hasDerivAt_cos x) hc.ne').const_mul b)).congr_deriv ?_
  field_simp [hs.ne', hc.ne']
  rw [show Real.sin x ^ 2 = 1 - Real.cos x ^ 2 by linarith [Real.sin_sq_add_cos_sq x]]; ring

private lemma deriv_cos2 (x : ℝ) :
    deriv (fun t : ℝ ↦ Real.cos (2 * t)) x = -4 * Real.sin x * Real.cos x := by
  have hd : HasDerivAt (fun t : ℝ ↦ Real.cos (2 * t)) (-Real.sin (2 * x) * 2) x :=
    (Real.hasDerivAt_cos (2 * x)).comp x (by simpa using (hasDerivAt_id x).const_mul 2)
  rw [hd.deriv, Real.sin_two_mul]; ring

private lemma deriv2_cos2 (x : ℝ) :
    deriv (deriv (fun t : ℝ ↦ Real.cos (2 * t))) x = -4 * Real.cos (2 * x) := by
  rw [show deriv (fun t : ℝ ↦ Real.cos (2 * t)) = fun t ↦ -2 * Real.sin (2 * t) from
    _root_.funext fun t ↦ by rw [deriv_cos2, Real.sin_two_mul]; ring]
  have hd : HasDerivAt (fun t : ℝ ↦ -2 * Real.sin (2 * t)) (-2 * (Real.cos (2 * x) * 2)) x :=
    ((Real.hasDerivAt_sin (2 * x)).comp x
      (by simpa using (hasDerivAt_id x).const_mul 2)).const_mul (-2)
  rw [hd.deriv]; ring

private lemma deriv_poly_eval (P : ℝ[X]) : deriv (fun t : ℝ ↦ P.eval t) =
    fun t ↦ P.derivative.eval t := _root_.funext fun t ↦ (P.hasDerivAt t).deriv

private lemma jacobi_drift_eq (a b : ℝ) {x : ℝ} (hx : x ∈ Ioo 0 (Real.pi / 2)) :
    2 * (deriv (jacobiGround a b) x / jacobiGround a b x) * (-4 * Real.sin x * Real.cos x) =
      4 * (b - a) - 4 * (a + b) * Real.cos (2 * x) := by
  rw [(hasDerivAt_jacobiGround a b hx).deriv, mul_div_cancel_right₀ _ (jacobiGround_pos a b hx).ne',
    mul_assoc, show (a * (Real.cos x / Real.sin x) - b * (Real.sin x / Real.cos x)) *
      (-4 * Real.sin x * Real.cos x) = -4 * a * Real.cos x ^ 2 + 4 * b * Real.sin x ^ 2 by
      field_simp [(sin_pos_Ioo hx).ne', (cos_pos_Ioo hx).ne']; ring,
    ← one_add_cos2, ← one_sub_cos2]; ring

/-- Ground-state kernel equation `H φ₀ = 0` on `(0, π/2)`. -/
theorem schrodingerOp_jacobiGround (g h : ℝ) {x : ℝ} (hx : x ∈ Ioo 0 (Real.pi / 2)) :
    ODE.schrodingerOp (jacobiPotential g h) (jacobiGround g h) x = 0 := by
  have hev : deriv (jacobiGround g h) =ᶠ[𝓝 x] fun t ↦
      (g * (Real.cos t / Real.sin t) - h * (Real.sin t / Real.cos t)) * jacobiGround g h t :=
    eventually_of_mem (isOpen_Ioo.mem_nhds hx) fun _ ht ↦ (hasDerivAt_jacobiGround g h ht).deriv
  have halg : -(g / Real.sin x ^ 2 + h / Real.cos x ^ 2) +
      (g * (Real.cos x / Real.sin x) - h * (Real.sin x / Real.cos x)) ^ 2 =
      g * (g - 1) / Real.sin x ^ 2 + h * (h - 1) / Real.cos x ^ 2 - (g + h) ^ 2 := by
    field_simp [(sin_pos_Ioo hx).ne', (cos_pos_Ioo hx).ne']
    rw [show Real.sin x ^ 2 = 1 - Real.cos x ^ 2 by linarith [Real.sin_sq_add_cos_sq x]]; ring
  rw [ODE.schrodingerOp_def, hev.deriv_eq,
    ((hasDerivAt_cot_sub_tan g h hx).fun_mul (hasDerivAt_jacobiGround g h hx)).deriv,
    jacobiPotential_def]; linear_combination -(jacobiGround g h x) * halg

/-- Exact Schrödinger eigenvalue equation for `Polynomial.jacobiWave` on `(0, π/2)`. -/
theorem schrodingerOp_jacobiWave (g h : ℝ) (n : ℕ) {x : ℝ} (hx : x ∈ Ioo 0 (Real.pi / 2)) :
    ODE.schrodingerOp (jacobiPotential g h) (jacobiWave g h n) x =
      jacobiEnergy g h n * jacobiWave g h n x := by
  set P := jacobiPoly ℝ (g - 1 / 2) (h - 1 / 2) n; have hφ0 := jacobiGround_pos g h hx
  have hgauge := ODE.inv_mul_schrodingerOp_div_comp (U := jacobiPotential g h)
    (φ₀ := jacobiGround g h) (η := fun t ↦ Real.cos (2 * t)) (Ξ := fun _ ↦ 1)
    (P := fun t ↦ P.eval t) ((contDiffAt_jacobiGround g h hx).of_le le_top)
    ((contDiffAt_cos2 x).of_le le_top) contDiffAt_const ((contDiffAt_poly_eval P _).of_le le_top)
    hφ0.ne' one_ne_zero
  simp only [div_one, deriv_const', zero_div, mul_zero, sub_zero, add_zero,
    schrodingerOp_jacobiGround g h hx, deriv_cos2, deriv2_cos2, deriv_poly_eval] at hgauge
  have hode := congrArg (eval (Real.cos (2 * x))) (jacobiPoly_ode ℝ (g - 1 / 2) (h - 1 / 2) n)
  simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_one, eval_X, eval_C, eval_zero] at hode
  rw [show (-4 * Real.sin x * Real.cos x) ^ 2 = 4 * (1 - Real.cos (2 * x) ^ 2) by
    nlinarith [one_add_cos2 x, one_sub_cos2 x], jacobi_drift_eq g h hx,
    inv_mul_eq_iff_eq_mul₀ hφ0.ne'] at hgauge
  exact hgauge.trans (by rw [jacobiWave_def, jacobiEnergy_def]
                         linear_combination -4 * jacobiGround g h x * hode)

private lemma schrodingerOp_jacobiWave_flip (g h g' h' : ℝ) (v : ℕ) {x : ℝ}
    (hx : x ∈ Ioo 0 (Real.pi / 2)) (hg : g' * (g' - 1) = g * (g - 1))
    (hh : h' * (h' - 1) = h * (h - 1)) :
    ODE.schrodingerOp (jacobiPotential g h) (jacobiWave g' h' v) x =
      (jacobiEnergy g' h' v + ((g' + h') ^ 2 - (g + h) ^ 2)) * jacobiWave g' h' v x := by
  rw [ODE.schrodingerOp_def, show jacobiPotential g h x = jacobiPotential g' h' x +
      ((g' + h') ^ 2 - (g + h) ^ 2) by rw [jacobiPotential_def, jacobiPotential_def, hg, hh]; ring,
    add_mul, ← add_assoc, ← ODE.schrodingerOp_def, schrodingerOp_jacobiWave g' h' v hx]; ring

/-- Exact Schrödinger eigenvalue equation for the type-I seed `Polynomial.jacobiSeedWaveI`. -/
theorem schrodingerOp_jacobiSeedWaveI (g h : ℝ) (v : ℕ) {x : ℝ} (hx : x ∈ Ioo 0 (Real.pi / 2)) :
    ODE.schrodingerOp (jacobiPotential g h) (jacobiSeedWaveI g h v) x =
      jacobiSeedEnergyI g h v * jacobiSeedWaveI g h v x := by
  rw [show jacobiSeedWaveI g h v = jacobiWave g (1 - h) v from _root_.funext fun _ ↦ by
      rw [jacobiSeedWaveI_def, jacobiWave_def, jacobiGround_def, jacobiSeedPolyI_def]
      congr 3; ring,
    schrodingerOp_jacobiWave_flip g h g (1 - h) v hx rfl (by ring),
    jacobiEnergy_def, jacobiSeedEnergyI_def]; ring

/-- Exact Schrödinger eigenvalue equation for the type-II seed `Polynomial.jacobiSeedWaveII`. -/
theorem schrodingerOp_jacobiSeedWaveII (g h : ℝ) (v : ℕ) {x : ℝ} (hx : x ∈ Ioo 0 (Real.pi / 2)) :
    ODE.schrodingerOp (jacobiPotential g h) (jacobiSeedWaveII g h v) x =
      jacobiSeedEnergyII g h v * jacobiSeedWaveII g h v x := by
  rw [show jacobiSeedWaveII g h v = jacobiWave (1 - g) h v from _root_.funext fun _ ↦ by
      rw [jacobiSeedWaveII_def, jacobiWave_def, jacobiGround_def, jacobiSeedPolyII_def]
      congr 3; ring,
    schrodingerOp_jacobiWave_flip g h (1 - g) h v hx (by ring) rfl,
    jacobiEnergy_def, jacobiSeedEnergyII_def]; ring

/-- Parameter admissibility: `g > max(N + 2, d^{II}_j + 1/2)` and `h > max(M + 2, d^I_j + 1/2)`. -/
def IsAdmissibleJacobiParams (g h : ℝ) (D : MultiIndex) : Prop :=
  ((D.dII.card : ℝ) + 2 < g ∧ ∀ d ∈ D.dII, (d : ℝ) + 1 / 2 < g) ∧
    ((D.dI.card : ℝ) + 2 < h ∧ ∀ d ∈ D.dI, (d : ℝ) + 1 / 2 < h)

@[simp, grind =] theorem isAdmissibleJacobiParams_iff (g h : ℝ) (D : MultiIndex) :
    IsAdmissibleJacobiParams g h D ↔
      ((D.dII.card : ℝ) + 2 < g ∧ ∀ d ∈ D.dII, (d : ℝ) + 1 / 2 < g) ∧
        ((D.dI.card : ℝ) + 2 < h ∧ ∀ d ∈ D.dI, (d : ℝ) + 1 / 2 < h) := (Iff.rfl)

/-- Under parameter admissibility, every type-I virtual state seed energy is strictly negative. -/
theorem jacobiSeedEnergyI_neg_of_admissible {g h : ℝ} {D : MultiIndex}
    (hadm : IsAdmissibleJacobiParams g h D) {d : ℕ} (hd : d ∈ D.dI) :
    jacobiSeedEnergyI g h d < 0 := by
  have : (0 : ℝ) ≤ D.dII.card := Nat.cast_nonneg _; have : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  rw [jacobiSeedEnergyI_def]; nlinarith [hadm.1.1, hadm.2.2 d hd]

/-- Under parameter admissibility, every type-II virtual state seed energy is strictly negative. -/
theorem jacobiSeedEnergyII_neg_of_admissible {g h : ℝ} {D : MultiIndex}
    (hadm : IsAdmissibleJacobiParams g h D) {d : ℕ} (hd : d ∈ D.dII) :
    jacobiSeedEnergyII g h d < 0 := by
  have : (0 : ℝ) ≤ D.dI.card := Nat.cast_nonneg _; have : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  rw [jacobiSeedEnergyII_def]; nlinarith [hadm.2.1, hadm.1.2 d hd]

/-- Positive witness for `Polynomial.IsAdmissibleJacobiParams` at `(3, 4)` and `D = ⟨{1}, ∅⟩`. -/
theorem isAdmissibleJacobiParams_xOne_witness : IsAdmissibleJacobiParams 3 4 ⟨{1}, ∅⟩ := by
  rw [isAdmissibleJacobiParams_iff]; norm_num

/-- Negative witness for `Polynomial.IsAdmissibleJacobiParams` showing sharpness of `h > M + 2`. -/
theorem not_isAdmissibleJacobiParams_witness : ¬ IsAdmissibleJacobiParams 3 2 ⟨{2}, ∅⟩ := by
  rw [isAdmissibleJacobiParams_iff]; norm_num

/-! ### 2. Multi-indexed Jacobi denominator polynomial `Ξ_D` and polynomial `P_{D,n}` -/

/-- Ordered `(M + N)`-tuple of Wronskian seed factors `(μ^I_{d^I_i}, μ^{II}_{d^{II}_j})`. -/
def jacobiSeedMuTuple (g h : ℝ) (D : MultiIndex) : Fin (D.dI.card + D.dII.card) → ℝ → ℝ :=
  Fin.addCases (fun i ↦ jacobiSeedMuI g h (D.dI.orderEmbOfFin rfl i))
    (fun j ↦ jacobiSeedMuII g h (D.dII.orderEmbOfFin rfl j))

theorem jacobiSeedMuTuple_def (g h : ℝ) (D : MultiIndex) : jacobiSeedMuTuple g h D =
    Fin.addCases (fun i ↦ jacobiSeedMuI g h (D.dI.orderEmbOfFin rfl i))
      (fun j ↦ jacobiSeedMuII g h (D.dII.orderEmbOfFin rfl j)) := (rfl)

/-- Ordered `(M + N)`-tuple of virtual state seed wavefunctions for `D`. -/
def jacobiSeedWaveTuple (g h : ℝ) (D : MultiIndex) : Fin (D.dI.card + D.dII.card) → ℝ → ℝ :=
  Fin.addCases (fun i ↦ jacobiSeedWaveI g h (D.dI.orderEmbOfFin rfl i))
    (fun j ↦ jacobiSeedWaveII g h (D.dII.orderEmbOfFin rfl j))

theorem jacobiSeedWaveTuple_def (g h : ℝ) (D : MultiIndex) : jacobiSeedWaveTuple g h D =
    Fin.addCases (fun i ↦ jacobiSeedWaveI g h (D.dI.orderEmbOfFin rfl i))
      (fun j ↦ jacobiSeedWaveII g h (D.dII.orderEmbOfFin rfl j)) := (rfl)

/-- Ordered `(M + N)`-tuple of virtual state seed energies `(E^I(d^I_i), E^{II}(d^{II}_j))`. -/
def jacobiSeedEnergyTuple (g h : ℝ) (D : MultiIndex) : Fin (D.dI.card + D.dII.card) → ℝ :=
  Fin.addCases (fun i ↦ jacobiSeedEnergyI g h (D.dI.orderEmbOfFin rfl i))
    (fun j ↦ jacobiSeedEnergyII g h (D.dII.orderEmbOfFin rfl j))

theorem jacobiSeedEnergyTuple_def (g h : ℝ) (D : MultiIndex) : jacobiSeedEnergyTuple g h D =
    Fin.addCases (fun i ↦ jacobiSeedEnergyI g h (D.dI.orderEmbOfFin rfl i))
      (fun j ↦ jacobiSeedEnergyII g h (D.dII.orderEmbOfFin rfl j)) := (rfl)

private lemma muT_L (g h : ℝ) (D : MultiIndex) (i) : jacobiSeedMuTuple g h D (Fin.castAdd _ i) =
    jacobiSeedMuI g h (D.dI.orderEmbOfFin rfl i) := Fin.addCases_left i

private lemma muT_R (g h : ℝ) (D : MultiIndex) (j) : jacobiSeedMuTuple g h D (Fin.natAdd _ j) =
    jacobiSeedMuII g h (D.dII.orderEmbOfFin rfl j) := Fin.addCases_right j

private lemma waveT_L (g h : ℝ) (D : MultiIndex) (i) : jacobiSeedWaveTuple g h D (Fin.castAdd _ i) =
    jacobiSeedWaveI g h (D.dI.orderEmbOfFin rfl i) := Fin.addCases_left i

private lemma waveT_R (g h : ℝ) (D : MultiIndex) (j) : jacobiSeedWaveTuple g h D (Fin.natAdd _ j) =
    jacobiSeedWaveII g h (D.dII.orderEmbOfFin rfl j) := Fin.addCases_right j

private lemma energyT_L (g h : ℝ) (D : MultiIndex) (i) : jacobiSeedEnergyTuple g h D
    (Fin.castAdd _ i) = jacobiSeedEnergyI g h (D.dI.orderEmbOfFin rfl i) := Fin.addCases_left i

private lemma energyT_R (g h : ℝ) (D : MultiIndex) (j) : jacobiSeedEnergyTuple g h D
    (Fin.natAdd _ j) = jacobiSeedEnergyII g h (D.dII.orderEmbOfFin rfl j) := Fin.addCases_right j

/-- Cleared two-sector block Laplace Wronskian sum over any commutative ring `R`. -/
def jacobiWronskianBlock {R : Type*} [CommRing R] (half g h : R) (D : MultiIndex) (sL sR : ℕ)
    (r : Fin (D.dI.card + D.dII.card) → ℕ) (qI : Fin D.dI.card → R[X])
    (qII : Fin D.dII.card → R[X]) : R[X] :=
  ∑ S ∈ (Finset.univ : Finset (Fin (D.dI.card + D.dII.card))).powersetCard D.dI.card,
    C ((Equiv.Perm.sign (blockShufflePerm S) : ℤ) : R) *
      affinePowWronskianMinor half half (half - h) sL (fun i ↦ r (blockLeftEmb S i)) qI *
      affinePowWronskianMinor (-half) half (half - g) sR (fun j ↦ r (blockRightEmb S j)) qII

theorem jacobiWronskianBlock_def {R : Type*} [CommRing R] (half g h : R) (D : MultiIndex)
    (sL sR : ℕ) (r : Fin (D.dI.card + D.dII.card) → ℕ) (qI : Fin D.dI.card → R[X])
    (qII : Fin D.dII.card → R[X]) : jacobiWronskianBlock half g h D sL sR r qI qII =
    ∑ S ∈ (Finset.univ : Finset (Fin (D.dI.card + D.dII.card))).powersetCard D.dI.card,
      C ((Equiv.Perm.sign (blockShufflePerm S) : ℤ) : R) *
        affinePowWronskianMinor half half (half - h) sL (fun i ↦ r (blockLeftEmb S i)) qI *
        affinePowWronskianMinor (-half) half (half - g) sR (fun j ↦ r (blockRightEmb S j)) qII :=
  (rfl)

/-- Multi-indexed Jacobi denominator polynomial `Ξ_D ∈ ℝ[X]` via block Laplace expansion. -/
def multiIndexedJacobiDenomPoly (g h : ℝ) (D : MultiIndex) : ℝ[X] :=
  jacobiWronskianBlock (1 / 2 : ℝ) g h D D.dII.card D.dI.card (fun t ↦ (t : ℕ))
    (fun i ↦ jacobiSeedPolyI g h (D.dI.orderEmbOfFin rfl i))
    (fun j ↦ jacobiSeedPolyII g h (D.dII.orderEmbOfFin rfl j))

theorem multiIndexedJacobiDenomPoly_def (g h : ℝ) (D : MultiIndex) : multiIndexedJacobiDenomPoly g h
    D = jacobiWronskianBlock (1 / 2 : ℝ) g h D D.dII.card D.dI.card (fun t ↦ (t : ℕ))
      (fun i ↦ jacobiSeedPolyI g h (D.dI.orderEmbOfFin rfl i))
      (fun j ↦ jacobiSeedPolyII g h (D.dII.orderEmbOfFin rfl j)) := (rfl)

/-- Multi-indexed Jacobi polynomial `P_{D, n} ∈ ℝ[X]` via last-column & block Laplace expansion. -/
def multiIndexedJacobiPoly (g h : ℝ) (D : MultiIndex) (n : ℕ) : ℝ[X] :=
  ∑ k : Fin (D.dI.card + D.dII.card + 1), C ((-1 : ℝ) ^ ((k : ℕ) + (D.dI.card + D.dII.card))) *
    (derivative^[(k : ℕ)] (jacobiPoly ℝ (g - 1 / 2) (h - 1 / 2) n)) *
    jacobiWronskianBlock (1 / 2 : ℝ) g h D (D.dII.card + 1) (D.dI.card + 1)
      (fun t ↦ (k.succAbove t : ℕ)) (fun i ↦ jacobiSeedPolyI g h (D.dI.orderEmbOfFin rfl i))
      (fun j ↦ jacobiSeedPolyII g h (D.dII.orderEmbOfFin rfl j))

theorem multiIndexedJacobiPoly_def (g h : ℝ) (D : MultiIndex) (n : ℕ) :
    multiIndexedJacobiPoly g h D n = ∑ k : Fin (D.dI.card + D.dII.card + 1),
      C ((-1 : ℝ) ^ ((k : ℕ) + (D.dI.card + D.dII.card))) *
        (derivative^[(k : ℕ)] (jacobiPoly ℝ (g - 1 / 2) (h - 1 / 2) n)) *
        jacobiWronskianBlock (1 / 2 : ℝ) g h D (D.dII.card + 1) (D.dI.card + 1)
          (fun t ↦ (k.succAbove t : ℕ)) (fun i ↦ jacobiSeedPolyI g h (D.dI.orderEmbOfFin rfl i))
          (fun j ↦ jacobiSeedPolyII g h (D.dII.orderEmbOfFin rfl j)) := (rfl)

private lemma deriv_iter_poly (P : ℝ[X]) :
    ∀ k η, deriv^[k] (fun t ↦ P.eval t) η = (derivative^[k] P).eval η
  | 0, _ => rfl
  | k + 1, η => by rw [Function.iterate_succ_apply, deriv_poly_eval, deriv_iter_poly _ k,
      Function.iterate_succ_apply]

private lemma muI_affine (g h : ℝ) (v : ℕ) : jacobiSeedMuI g h v = fun t ↦
    ((1 / 2 : ℝ) * t + 1 / 2) ^ (1 / 2 - h) * (jacobiSeedPolyI g h v).eval t :=
  _root_.funext fun _ ↦ by rw [jacobiSeedMuI_def]; congr 2; ring

private lemma muII_affine (g h : ℝ) (v : ℕ) : jacobiSeedMuII g h v = fun t ↦
    (-(1 / 2 : ℝ) * t + 1 / 2) ^ (1 / 2 - g) * (jacobiSeedPolyII g h v).eval t :=
  _root_.funext fun _ ↦ by rw [jacobiSeedMuII_def]; congr 2; ring

private lemma eval_jacobiWronskianBlock (g h : ℝ) (D : MultiIndex) (sL sR : ℕ) {η : ℝ}
    (hη : η ∈ Ioo (-1 : ℝ) 1) (A : Matrix (Fin (D.dI.card + D.dII.card)) _ ℝ)
    {r : Fin (D.dI.card + D.dII.card) → ℕ} (hr : Function.Injective r)
    (hbL : ∀ t, r t < sL + D.dI.card) (hbR : ∀ t, r t < sR + D.dII.card)
    (hA : ∀ t k, A t k = deriv^[r t] (jacobiSeedMuTuple g h D k) η) :
    (jacobiWronskianBlock (1 / 2 : ℝ) g h D sL sR r
      (fun i ↦ jacobiSeedPolyI g h (D.dI.orderEmbOfFin rfl i))
      (fun j ↦ jacobiSeedPolyII g h (D.dII.orderEmbOfFin rfl j))).eval η =
      ((1 - η) / 2) ^ ((sR : ℝ) * D.dII.card - (1 / 2 - g) * D.dII.card) *
        ((1 + η) / 2) ^ ((sL : ℝ) * D.dI.card - (1 / 2 - h) * D.dI.card) * A.det := by
  rw [jacobiWronskianBlock_def, ← coe_evalRingHom, map_sum, det_block_laplace, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S hSmem ↦ ?_
  have hS : S.card = D.dI.card := (Finset.mem_powersetCard.mp hSmem).2
  have hL := eval_affinePowWronskianMinor_real (1 / 2 : ℝ) (1 / 2) (1 / 2 - h) sL (η := η)
    (j := fun i ↦ r (blockLeftEmb S i)) (fun _ _ hab ↦ blockLeftEmb_injective hS (hr hab))
    (fun _ ↦ hbL _) (fun i ↦ jacobiSeedPolyI g h (D.dI.orderEmbOfFin rfl i)) (by linarith [hη.1])
  have hR := eval_affinePowWronskianMinor_real (-(1 / 2 : ℝ)) (1 / 2) (1 / 2 - g) sR (η := η)
    (j := fun j ↦ r (blockRightEmb S j)) (fun _ _ hab ↦ blockRightEmb_injective hS (hr hab))
    (fun _ ↦ hbR _) (fun j ↦ jacobiSeedPolyII g h (D.dII.orderEmbOfFin rfl j)) (by linarith [hη.2])
  rw [show (Matrix.of fun t k ↦ deriv^[r (blockLeftEmb S t)] _ η) = A.submatrix (blockLeftEmb S)
      (Fin.castAdd D.dII.card) from Matrix.ext fun _ _ ↦ by simp [hA, muT_L, muI_affine]] at hL
  rw [show (Matrix.of fun t k ↦ deriv^[r (blockRightEmb S t)] _ η) = A.submatrix (blockRightEmb S)
      (Fin.natAdd D.dI.card) from Matrix.ext fun _ _ ↦ by simp [hA, muT_R, muII_affine]] at hR
  simp only [coe_evalRingHom, eval_mul, eval_C]
  rw [hL, hR, show (1 / 2 : ℝ) * η + 1 / 2 = (1 + η) / 2 by ring,
    show -(1 / 2 : ℝ) * η + 1 / 2 = (1 - η) / 2 by ring]; ring

/-- Exact analytic Wronskian evaluation identity for `Polynomial.multiIndexedJacobiDenomPoly` on
`η ∈ (-1, 1)` (with the repaired exponent `(N + h - 1/2) * M`). -/
theorem eval_multiIndexedJacobiDenomPoly (g h : ℝ) (D : MultiIndex) {η : ℝ}
    (hη : η ∈ Ioo (-1 : ℝ) 1) : (multiIndexedJacobiDenomPoly g h D).eval η =
      ((1 - η) / 2) ^ (((D.dI.card : ℝ) + g - 1 / 2) * D.dII.card) *
        ((1 + η) / 2) ^ (((D.dII.card : ℝ) + h - 1 / 2) * D.dI.card) *
        ODE.analyticWronskian (jacobiSeedMuTuple g h D) η := by
  rw [multiIndexedJacobiDenomPoly_def, ODE.analyticWronskian_def, eval_jacobiWronskianBlock g h D
    D.dII.card D.dI.card hη (ODE.analyticWronskianMatrix (jacobiSeedMuTuple g h D) η)
    (fun _ _ hab ↦ Fin.ext hab) (fun _ ↦ by omega) (fun _ ↦ by omega) (fun _ _ ↦ rfl)]
  congr 2 <;> congr 1 <;> ring

/-- Exact analytic Wronskian evaluation identity for `Polynomial.multiIndexedJacobiPoly` on
`η ∈ (-1, 1)` (with the repaired exponent `(N + h + 1/2) * M`). -/
theorem eval_multiIndexedJacobiPoly (g h : ℝ) (D : MultiIndex) (n : ℕ) {η : ℝ}
    (hη : η ∈ Ioo (-1 : ℝ) 1) : (multiIndexedJacobiPoly g h D n).eval η =
      ((1 - η) / 2) ^ (((D.dI.card : ℝ) + g + 1 / 2) * D.dII.card) *
        ((1 + η) / 2) ^ (((D.dII.card : ℝ) + h + 1 / 2) * D.dI.card) *
        ODE.analyticWronskian (Fin.snoc (jacobiSeedMuTuple g h D)
          (fun t ↦ (jacobiPoly ℝ (g - 1 / 2) (h - 1 / 2) n).eval t)) η := by
  set P := jacobiPoly ℝ (g - 1 / 2) (h - 1 / 2) n
  let f : Fin (D.dI.card + D.dII.card + 1) → ℝ → ℝ :=
    Fin.snoc (α := fun _ ↦ ℝ → ℝ) (jacobiSeedMuTuple g h D) (fun t ↦ P.eval t)
  rw [multiIndexedJacobiPoly_def, ← coe_evalRingHom, map_sum, ODE.analyticWronskian_def,
    det_snoc_col, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [coe_evalRingHom, eval_mul, eval_C]
  rw [eval_jacobiWronskianBlock g h D (D.dII.card + 1) (D.dI.card + 1) hη
    ((ODE.analyticWronskianMatrix f η).submatrix k.succAbove Fin.castSucc)
    (fun _ _ hab ↦ Fin.succAbove_right_injective (Fin.ext hab)) (fun _ ↦ by omega)
    (fun _ ↦ by omega) (fun _ _ ↦ by simp [ODE.analyticWronskianMatrix_apply, f]),
    show ODE.analyticWronskianMatrix f η k (Fin.last _) = (derivative^[(k : ℕ)] P).eval η by
      simp [ODE.analyticWronskianMatrix_apply, f, deriv_iter_poly],
    show ((D.dII.card + 1 : ℕ) : ℝ) * D.dI.card - (1 / 2 - h) * D.dI.card =
      ((D.dII.card : ℝ) + h + 1 / 2) * D.dI.card by push_cast; ring,
    show ((D.dI.card + 1 : ℕ) : ℝ) * D.dII.card - (1 / 2 - g) * D.dII.card =
      ((D.dI.card : ℝ) + g + 1 / 2) * D.dII.card by push_cast; ring]; ring

private lemma two_mul_tri (a : ℕ) : 2 * (a * (a - 1) / 2) = a * (a - 1) :=
  Nat.mul_div_cancel' (Nat.even_mul_pred_self a).two_dvd

private lemma tri_add (M N : ℕ) :
    (M + N) * (M + N - 1) / 2 = M * (M - 1) / 2 + N * (N - 1) / 2 + M * N := by
  have := two_mul_tri M; have := two_mul_tri N; have := two_mul_tri (M + N)
  have : (M + N) * (M + N - 1) = M * (M - 1) + N * (N - 1) + 2 * (M * N) := by
    cases M with | zero => simp | succ m => cases N with | zero => simp | succ n =>
      simp only [show m + 1 + (n + 1) - 1 = m + n + 1 by omega, Nat.add_sub_cancel]; ring
  omega

private lemma natDegree_jacobiWronskianBlock_le (g h : ℝ) (D : MultiIndex) (sL sR B : ℕ)
    {r : Fin (D.dI.card + D.dII.card) → ℕ} (hr : Function.Injective r)
    (hbL : ∀ t, r t < sL + D.dI.card) (hbR : ∀ t, r t < sR + D.dII.card)
    (hB : ∀ S : Finset (Fin (D.dI.card + D.dII.card)), S.card = D.dI.card →
      sL * D.dI.card + sR * D.dII.card + D.dI.card * (D.dI.card - 1) / 2 +
        D.dII.card * (D.dII.card - 1) / 2 ≤ B + D.dI.card * D.dII.card +
          (∑ i, r (blockLeftEmb S i)) + (∑ j, r (blockRightEmb S j))) :
    (jacobiWronskianBlock (1 / 2 : ℝ) g h D sL sR r
      (fun i ↦ jacobiSeedPolyI g h (D.dI.orderEmbOfFin rfl i))
      (fun j ↦ jacobiSeedPolyII g h (D.dII.orderEmbOfFin rfl j))).natDegree ≤
      ellMultiIndex D + B := by
  rw [jacobiWronskianBlock_def]; refine natDegree_sum_le_of_forall_le _ _ fun S hSmem ↦ ?_
  have hS : S.card = D.dI.card := (Finset.mem_powersetCard.mp hSmem).2
  have hLi : Function.Injective _ := fun _ _ hab ↦ blockLeftEmb_injective hS (hr hab)
  have hRi : Function.Injective _ := fun _ _ hab ↦ blockRightEmb_injective hS (hr hab)
  have hdegL := natDegree_affinePowWronskianMinor_le (1 / 2 : ℝ) (1 / 2) (1 / 2 - h) sL hLi
    (fun _ ↦ hbL _) (fun i ↦ jacobiSeedPolyI g h (D.dI.orderEmbOfFin rfl i))
  have hdegR := natDegree_affinePowWronskianMinor_le (-(1 / 2 : ℝ)) (1 / 2) (1 / 2 - g) sR hRi
    (fun _ ↦ hbR _) (fun j ↦ jacobiSeedPolyII g h (D.dII.orderEmbOfFin rfl j))
  have hsum : ∀ (T : Finset ℕ) (f : ℕ → ℝ[X]), (∀ d, (f d).natDegree ≤ d) →
      ∑ i : Fin T.card, (f (T.orderEmbOfFin rfl i)).natDegree ≤ ∑ d ∈ T, d := fun T f hf ↦
    (Finset.sum_le_sum fun _ _ ↦ hf _).trans_eq <| by rw [← Finset.sum_image (f := fun d : ℕ ↦ d)
      (fun _ _ _ _ h ↦ (T.orderEmbOfFin rfl).injective h), Finset.image_orderEmbOfFin_univ]
  have := hsum D.dI (jacobiSeedPolyI g h) fun _ ↦ natDegree_jacobiPoly_le ℝ _ _ _
  have := hsum D.dII (jacobiSeedPolyII g h) fun _ ↦ natDegree_jacobiPoly_le ℝ _ _ _
  have := sum_le_of_injective_lt (M := sL) (N := D.dI.card) hLi (fun _ ↦ hbL _)
  have := sum_le_of_injective_lt (M := sR) (N := D.dII.card) hRi (fun _ ↦ hbR _)
  have := sectorEll_add_choose_two D.dI; have := sectorEll_add_choose_two D.dII; have := hB S hS
  refine le_trans natDegree_mul_le (le_trans (Nat.add_le_add
    (le_trans (natDegree_C_mul_le _ _) hdegL) hdegR) ?_); rw [ellMultiIndex_def]; omega

/-- Sharp degree bound `natDegree (multiIndexedJacobiDenomPoly g h D) ≤ ellMultiIndex D`. -/
theorem natDegree_multiIndexedJacobiDenomPoly_le (g h : ℝ) (D : MultiIndex) :
    (multiIndexedJacobiDenomPoly g h D).natDegree ≤ ellMultiIndex D := by
  rw [multiIndexedJacobiDenomPoly_def]
  simpa only [add_zero] using natDegree_jacobiWronskianBlock_le g h D D.dII.card D.dI.card 0
    (r := fun t ↦ (t : ℕ)) (fun _ _ hab ↦ Fin.ext hab) (fun _ ↦ by omega) (fun _ ↦ by omega)
    fun S hS ↦ by
      have := sum_blockLeftEmb_add_blockRightEmb hS; have := tri_add D.dI.card D.dII.card
      have := Nat.mul_comm D.dII.card D.dI.card; omega

/-- Sharp degree bound `natDegree (multiIndexedJacobiPoly g h D n) ≤ ellMultiIndex D + n`. -/
theorem natDegree_multiIndexedJacobiPoly_le (g h : ℝ) (D : MultiIndex) (n : ℕ) :
    (multiIndexedJacobiPoly g h D n).natDegree ≤ ellMultiIndex D + n := by
  rw [multiIndexedJacobiPoly_def]; refine natDegree_sum_le_of_forall_le _ _ fun k _ ↦ ?_
  by_cases hkn : n < (k : ℕ)
  · rw [iterate_derivative_eq_zero (lt_of_le_of_lt (natDegree_jacobiPoly_le ℝ _ _ n) hkn)]; simp
  · have hleft := (natDegree_C_mul_le ((-1 : ℝ) ^ ((k : ℕ) + (D.dI.card + D.dII.card))) _).trans
      ((natDegree_iterate_derivative (jacobiPoly ℝ (g - 1 / 2) (h - 1 / 2) n) k).trans
        (Nat.sub_le_sub_right (natDegree_jacobiPoly_le ℝ _ _ n) k))
    have hinner := natDegree_jacobiWronskianBlock_le g h D (D.dII.card + 1) (D.dI.card + 1) (k : ℕ)
      (r := fun t ↦ (k.succAbove t : ℕ)) (fun _ _ hab ↦ Fin.succAbove_right_injective (Fin.ext hab))
      (fun _ ↦ by omega) (fun _ ↦ by omega) fun S hS ↦ by
        have hsum : (k : ℕ) + ((∑ i, (k.succAbove (blockLeftEmb S i) : ℕ)) +
            ∑ j, (k.succAbove (blockRightEmb S j) : ℕ)) = (D.dI.card + D.dII.card) *
              (D.dI.card + D.dII.card - 1) / 2 + (D.dI.card + D.dII.card) := by
          simp_rw [← blockShufflePerm_castAdd hS, ← blockShufflePerm_natAdd hS]
          rw [← Fin.sum_univ_add (fun t ↦ (k.succAbove (blockShufflePerm S t) : ℕ)),
            Equiv.sum_comp (blockShufflePerm S) (fun t ↦ (k.succAbove t : ℕ)),
            ← Fin.sum_univ_succAbove (fun t : Fin (D.dI.card + D.dII.card + 1) ↦ (t : ℕ)) k,
            Fin.sum_univ_eq_sum_range (fun t : ℕ ↦ t), Finset.sum_range_succ, Finset.sum_range_id]
        have := tri_add D.dI.card D.dII.card
        have : (D.dII.card + 1) * D.dI.card + (D.dI.card + 1) * D.dII.card =
            2 * (D.dI.card * D.dII.card) + D.dI.card + D.dII.card := by ring
        omega
    exact le_trans natDegree_mul_le (by omega)

private lemma poly_eq_of_eqOn_Ioo {P Q : ℝ[X]} (h : ∀ η ∈ Ioo (-1 : ℝ) 1, P.eval η = Q.eval η) :
    P = Q := sub_eq_zero.mp <| Polynomial.eq_zero_of_infinite_isRoot (P - Q) <|
  (Set.Ioo_infinite (by norm_num : (-1 : ℝ) < 1)).mono fun η hη ↦ by
    simp only [Set.mem_ofPred_eq, IsRoot, eval_sub, sub_eq_zero]; exact h η hη

@[simp, grind =] theorem multiIndexedJacobiDenomPoly_empty (g h : ℝ) :
    multiIndexedJacobiDenomPoly g h ∅ = 1 := poly_eq_of_eqOn_Ioo fun η hη ↦ by
  rw [eval_multiIndexedJacobiDenomPoly g h ∅ hη,
    show ODE.analyticWronskian (jacobiSeedMuTuple g h ∅) η = 1 from
      ODE.analyticWronskian_zero _ η]; simp

@[simp, grind =] theorem multiIndexedJacobiPoly_empty (g h : ℝ) (n : ℕ) :
    multiIndexedJacobiPoly g h ∅ n = jacobiPoly ℝ (g - 1 / 2) (h - 1 / 2) n :=
  poly_eq_of_eqOn_Ioo fun η hη ↦ by rw [eval_multiIndexedJacobiPoly g h ∅ n hη,
    show ODE.analyticWronskian (Fin.snoc (jacobiSeedMuTuple g h ∅) _) η =
      (jacobiPoly ℝ (g - 1 / 2) (h - 1 / 2) n).eval η from ODE.analyticWronskian_one _ η]; simp

private lemma muT_xOne_zero (g h : ℝ) :
    jacobiSeedMuTuple g h ⟨{1}, ∅⟩ ⟨0, by simp⟩ = jacobiSeedMuI g h 1 := by
  have hL := muT_L g h ⟨{1}, ∅⟩ ⟨0, by simp⟩
  rw [Finset.mem_singleton.mp (Finset.orderEmbOfFin_mem ({1} : Finset ℕ) rfl ⟨0, by simp⟩)] at hL
  exact (congrArg (jacobiSeedMuTuple g h ⟨{1}, ∅⟩) (Fin.ext rfl)).trans hL

/-- `X₁` denominator specialization: `Ξ_{({1}, ∅)} = P₁^{(g - 1/2, 1/2 - h)}`. -/
theorem multiIndexedJacobiDenomPoly_xOne (g h : ℝ) :
    multiIndexedJacobiDenomPoly g h ⟨{1}, ∅⟩ = jacobiPoly ℝ (g - 1 / 2) (1 / 2 - h) 1 :=
  poly_eq_of_eqOn_Ioo fun η hη ↦ by
    rw [eval_multiIndexedJacobiDenomPoly g h ⟨{1}, ∅⟩ hη,
      show ODE.analyticWronskian (jacobiSeedMuTuple g h ⟨{1}, ∅⟩) η =
        jacobiSeedMuTuple g h ⟨{1}, ∅⟩ ⟨0, by simp⟩ η from ODE.analyticWronskian_one _ η,
      muT_xOne_zero, jacobiSeedMuI_def, jacobiSeedPolyI_def]
    simp only [Finset.card_singleton, Finset.card_empty, Nat.cast_zero, Nat.cast_one, mul_zero,
      Real.rpow_zero, one_mul, zero_add, mul_one]
    rw [← mul_assoc, ← Real.rpow_add (by linarith [hη.1]), show h - 1 / 2 + (1 / 2 - h) = 0 by ring,
      Real.rpow_zero, one_mul]

private lemma wronskian_fin2 {n : ℕ} (hn : n = 2) (f : Fin n → ℝ → ℝ) (η : ℝ) :
    ODE.analyticWronskian f η = f ⟨0, by omega⟩ η * deriv (f ⟨1, by omega⟩) η -
      deriv (f ⟨0, by omega⟩) η * f ⟨1, by omega⟩ η := by
  subst hn; exact ODE.analyticWronskian_two f η

/-- Explicit `X₁` multi-indexed Jacobi polynomial formula for `D = ⟨{1}, ∅⟩`. -/
theorem multiIndexedJacobiPoly_xOne (g h : ℝ) (n : ℕ) :
    multiIndexedJacobiPoly g h ⟨{1}, ∅⟩ n =
      (C (1 / 2 : ℝ) * X + C (1 / 2)) * jacobiPoly ℝ (g - 1 / 2) (1 / 2 - h) 1 *
          (jacobiPoly ℝ (g - 1 / 2) (h - 1 / 2) n).derivative -
        (C ((1 / 2 : ℝ) * (1 / 2 - h)) * jacobiPoly ℝ (g - 1 / 2) (1 / 2 - h) 1 +
          (C (1 / 2 : ℝ) * X + C (1 / 2)) * (jacobiPoly ℝ (g - 1 / 2) (1 / 2 - h) 1).derivative) *
          jacobiPoly ℝ (g - 1 / 2) (h - 1 / 2) n := poly_eq_of_eqOn_Ioo fun η hη ↦ by
    set q := jacobiPoly ℝ (g - 1 / 2) (1 / 2 - h) 1; set P := jacobiPoly ℝ (g - 1 / 2) (h - 1 / 2) n
    have h1p : 0 < (1 + η) / 2 := by linarith [hη.1]
    have hdμ := deriv_iterate_rpow_affine_mul_eval (1 / 2 : ℝ) (1 / 2) (1 / 2 - h) 1 q
      (by linarith [hη.1] : 0 < (1 / 2 : ℝ) * η + 1 / 2)
    rw [Function.iterate_one, affinePowDerivPoly_succ, affinePowDerivPoly_zero] at hdμ
    rw [eval_multiIndexedJacobiPoly g h ⟨{1}, ∅⟩ n hη, wronskian_fin2 (by simp),
      show Fin.snoc (α := fun _ ↦ ℝ → ℝ) (jacobiSeedMuTuple g h ⟨{1}, ∅⟩) (fun t ↦ P.eval t)
        ⟨0, by simp⟩ = jacobiSeedMuI g h 1 from (Fin.snoc_castSucc _ _ ⟨0, by simp⟩).trans
          (muT_xOne_zero g h),
      show Fin.snoc (α := fun _ ↦ ℝ → ℝ) (jacobiSeedMuTuple g h ⟨{1}, ∅⟩) (fun t ↦ P.eval t)
        ⟨1, by simp⟩ = fun t ↦ P.eval t from (congrArg _ (Fin.ext (by simp) :
          (⟨1, by simp⟩ : Fin _) = Fin.last _)).trans (Fin.snoc_last ..),
      muI_affine, jacobiSeedPolyI_def, deriv_poly_eval, hdμ]
    simp only [Finset.card_singleton, Finset.card_empty, Nat.cast_zero, Nat.cast_one, mul_zero,
      Real.rpow_zero, one_mul, zero_add, mul_one, eval_sub, eval_add, eval_mul, eval_C, eval_X,
      sub_zero, show (1 / 2 : ℝ) * η + 1 / 2 = (1 + η) / 2 by ring]
    have hp1 : ((1 + η) / 2) ^ (h + 1 / 2) * ((1 + η) / 2) ^ (1 / 2 - h) = (1 + η) / 2 := by
      rw [← Real.rpow_add h1p, show h + 1 / 2 + (1 / 2 - h) = 1 by ring, Real.rpow_one]
    have hp2 : ((1 + η) / 2) ^ (h + 1 / 2) * ((1 + η) / 2) ^ (1 / 2 - h - 1) = 1 := by
      rw [← Real.rpow_add h1p, show h + 1 / 2 + (1 / 2 - h - 1) = 0 by ring, Real.rpow_zero]
    linear_combination (q.eval η * P.derivative.eval η) * hp1 -
      (((1 / 2) * (1 / 2 - h) * q.eval η + (1 + η) / 2 * q.derivative.eval η) * P.eval η) * hp2

/-- Exact degree `1 + n` witness for the `X₁` multi-indexed Jacobi polynomial at `(3, 4)`. -/
theorem natDegree_multiIndexedJacobiPoly_xOne (n : ℕ) :
    (multiIndexedJacobiPoly 3 4 ⟨{1}, ∅⟩ n).natDegree = 1 + n := by
  refine le_antisymm (by simpa [ellMultiIndex_def] using
    natDegree_multiIndexedJacobiPoly_le 3 4 ⟨{1}, ∅⟩ n) (le_natDegree_of_ne_zero ?_)
  set P := jacobiPoly ℝ ((3 : ℝ) - 1 / 2) ((4 : ℝ) - 1 / 2) n
  have hPdeg : P.natDegree ≤ n := natDegree_jacobiPoly_le ℝ _ _ n
  have hpol : multiIndexedJacobiPoly 3 4 ⟨{1}, ∅⟩ n = C (1 / 4 : ℝ) * (X ^ 2 * P.derivative) +
      C (7 / 4 : ℝ) * (X * P.derivative) + C (3 / 2 : ℝ) * P.derivative +
      C (5 / 8 : ℝ) * (X * P) + C 5 * P := by
    rw [multiIndexedJacobiPoly_xOne, show jacobiPoly ℝ ((3 : ℝ) - 1 / 2) (1 / 2 - (4 : ℝ)) 1 =
      C (1 / 2 : ℝ) * X + C 3 by rw [jacobiPoly_one]; congr 2 <;> norm_num,
      show (C (1 / 2 : ℝ) * X + C 3 : ℝ[X]).derivative = C (1 / 2 : ℝ) by simp]
    exact poly_eq_of_eqOn_Ioo fun η _ ↦ by
      simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X]; ring
  have hX2Pd : (X ^ 2 * P.derivative).coeff (n + 1) = (n : ℝ) * P.coeff n := by
    cases n with | zero => simp [show P = 1 from jacobiPoly_zero _ _ _] | succ _ =>
      rw [coeff_X_pow_mul, coeff_derivative]; push_cast; ring
  rw [hpol, add_comm 1 n]; simp only [coeff_add, coeff_C_mul, hX2Pd, coeff_X_mul, coeff_derivative,
    coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < n + 1),
    coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < n + 1 + 1), zero_mul, mul_zero,
    add_zero]
  have hlc : P.coeff n ≠ 0 := coeff_jacobiPoly_self_ne_zero _ _ n fun _ _ ↦ by positivity
  convert mul_ne_zero (by positivity : (1 / 4 : ℝ) * (n : ℝ) + 5 / 8 ≠ 0) hlc using 1; ring

/-! ### 3. Deformed Schrödinger Hamiltonian, Darboux–Crum isospectrality, & cleared Fuchsian ODE -/

/-- Multi-indexed Jacobi deformed Schrödinger potential `U_D(x) = U(x) - 2 (log |W(φ̃_D)|)''(x)`. -/
def jacobiDeformedPotential (g h : ℝ) (D : MultiIndex) (x : ℝ) : ℝ :=
  ODE.crumPotential (jacobiPotential g h) (jacobiSeedWaveTuple g h D) x

theorem jacobiDeformedPotential_def (g h : ℝ) (D : MultiIndex) (x : ℝ) : jacobiDeformedPotential g h
    D x = ODE.crumPotential (jacobiPotential g h) (jacobiSeedWaveTuple g h D) x := (rfl)

/-- Multi-indexed Jacobi deformed wavefunction `φ_{D, n}(x) = W(φ̃_D, φ_n)(x) / W(φ̃_D)(x)`. -/
def jacobiDeformedWave (g h : ℝ) (D : MultiIndex) (n : ℕ) (x : ℝ) : ℝ :=
  ODE.crumTransform (jacobiSeedWaveTuple g h D) (jacobiWave g h n) x

theorem jacobiDeformedWave_def (g h : ℝ) (D : MultiIndex) (n : ℕ) (x : ℝ) : jacobiDeformedWave g h D
    n x = ODE.crumTransform (jacobiSeedWaveTuple g h D) (jacobiWave g h n) x := (rfl)

private abbrev jExp (a : ℝ) (M N : ℕ) : ℝ :=
  ((M : ℝ) - N) * a + (((M : ℝ) - N) ^ 2 - ((M : ℝ) - N)) / 2

private lemma contDiffAt_muT (g h : ℝ) (D : MultiIndex) {η : ℝ} (hη : η ∈ Ioo (-1 : ℝ) 1)
    (j : Fin (D.dI.card + D.dII.card)) : ContDiffAt ℝ ⊤ (jacobiSeedMuTuple g h D j) η := by
  have haff : ∀ {s c a : ℝ} (hs : s * η + c ≠ 0) (q : ℝ[X]),
      ContDiffAt ℝ ⊤ (fun t ↦ (s * t + c) ^ a * q.eval t) η := fun hs q ↦
    (((contDiffAt_const.mul contDiffAt_id).add contDiffAt_const).rpow_const_of_ne hs).mul
      (contDiffAt_poly_eval q η)
  exact Fin.addCases (fun _ ↦ by rw [muT_L, muI_affine]; exact haff (by linarith [hη.1]) _)
    (fun _ ↦ by rw [muT_R, muII_affine]; exact haff (by linarith [hη.2]) _) j

private lemma waveT_eq_ground_mul (g h : ℝ) (D : MultiIndex) (j : Fin (D.dI.card + D.dII.card))
    {x : ℝ} (hx : x ∈ Ioo 0 (Real.pi / 2)) : jacobiSeedWaveTuple g h D j x =
      jacobiGround g h x * jacobiSeedMuTuple g h D j (Real.cos (2 * x)) :=
  Fin.addCases (fun _ ↦ by rw [waveT_L, muT_L]; exact jacobiSeedWaveI_eq_ground_mul_muI g h _ hx)
    (fun _ ↦ by rw [waveT_R, muT_R]; exact jacobiSeedWaveII_eq_ground_mul_muII g h _ hx) j

private lemma contDiffAt_waveT (g h : ℝ) (D : MultiIndex) {x : ℝ} (hx : x ∈ Ioo 0 (Real.pi / 2))
    (j : Fin (D.dI.card + D.dII.card)) : ContDiffAt ℝ ⊤ (jacobiSeedWaveTuple g h D j) x :=
  ((contDiffAt_jacobiGround g h hx).mul ((contDiffAt_muT g h D (cos2_mem_Ioo hx) j).comp x
    (contDiffAt_cos2 x))).congr_of_eventuallyEq (eventually_of_mem (isOpen_Ioo.mem_nhds hx)
      fun _ ht ↦ waveT_eq_ground_mul g h D j ht)

private lemma wronskian_ground_mul_comp {m : ℕ} (g h : ℝ) {μ : Fin m → ℝ → ℝ} {x : ℝ}
    (hx : x ∈ Ioo 0 (Real.pi / 2)) (hμ : ∀ j, ContDiffAt ℝ ⊤ (μ j) (Real.cos (2 * x))) :
    ODE.analyticWronskian (fun j t ↦ jacobiGround g h t * μ j (Real.cos (2 * t))) x =
      jacobiGround g h x ^ m * (-4 * Real.sin x * Real.cos x) ^ (m * (m - 1) / 2) *
        ODE.analyticWronskian μ (Real.cos (2 * x)) := by
  rw [ODE.analyticWronskian_mul_left (g := jacobiGround g h)
      (f := fun j t ↦ μ j (Real.cos (2 * t))) ((contDiffAt_jacobiGround g h hx).of_le le_top)
      (fun j ↦ ((hμ j).comp x (contDiffAt_cos2 x)).of_le le_top),
    ODE.analyticWronskian_comp (η := fun t ↦ Real.cos (2 * t)) (f := μ)
      ((contDiffAt_cos2 x).of_le le_top) (fun j ↦ (hμ j).of_le le_top), deriv_cos2]; ring

private lemma cast_tri_real (K : ℕ) :
    ((K * (K - 1) / 2 : ℕ) : ℝ) = (K : ℝ) * ((K : ℝ) - 1) / 2 := by
  have h : (2 : ℝ) * ((K * (K - 1) / 2 : ℕ) : ℝ) = (K : ℝ) * ((K - 1 : ℕ) : ℝ) := by
    exact_mod_cast two_mul_tri K
  cases K with | zero => simp | succ m => push_cast at h ⊢; linarith

private lemma rpow_tri_combine {y : ℝ} (hy : 0 < y) (a : ℝ) (M N : ℕ) :
    (y ^ a) ^ (M + N) * y ^ ((M + N) * (M + N - 1) / 2) *
      y ^ (-(2 * (((M : ℝ) + a - 1 / 2) * N))) = y ^ jExp a M N := by
  rw [← Real.rpow_natCast _ (M + N), ← Real.rpow_mul hy.le, ← Real.rpow_natCast _ (_ / 2),
    ← Real.rpow_add hy, ← Real.rpow_add hy]; congr 1; rw [cast_tri_real]; push_cast; ring

private lemma rpow_tri_snoc {y : ℝ} (hy : 0 < y) (a : ℝ) (M N : ℕ) :
    (y ^ a) ^ (M + N + 1) * y ^ ((M + N + 1) * (M + N + 1 - 1) / 2) *
      y ^ (-(2 * (((M : ℝ) + a + 1 / 2) * N))) = y ^ jExp a M N * y ^ (a + M - N) := by
  rw [← Real.rpow_natCast _ (M + N + 1), ← Real.rpow_mul hy.le, ← Real.rpow_natCast _ (_ / 2),
    ← Real.rpow_add hy, ← Real.rpow_add hy, ← Real.rpow_add hy]; congr 1
  rw [cast_tri_real]; push_cast; ring

private lemma inv_rpow_pair {y z : ℝ} (hy : 0 < y) (hz : 0 < z) {a b c d : ℝ}
    (h : d = y ^ a * z ^ b * c) : c = y ^ (-a) * z ^ (-b) * d := by
  rw [h, ← mul_assoc, ← mul_assoc, mul_right_comm (y ^ (-a)) (z ^ (-b)) (y ^ a),
    ← Real.rpow_add hy, neg_add_cancel, Real.rpow_zero, one_mul, ← Real.rpow_add hz,
    neg_add_cancel, Real.rpow_zero, one_mul]

/-- Exact closed-form evaluation of the seed Wronskian `W(φ̃_D)(x)` on `(0, π/2)`. -/
theorem analyticWronskian_jacobiSeedWaveTuple_eq (g h : ℝ) (D : MultiIndex) {x : ℝ}
    (hx : x ∈ Ioo 0 (Real.pi / 2)) :
    let M := D.dI.card; let N := D.dII.card; let K := M + N
    ODE.analyticWronskian (jacobiSeedWaveTuple g h D) x = (-4 : ℝ) ^ (K * (K - 1) / 2) *
      Real.sin x ^ (((M : ℝ) - N) * g + (((M : ℝ) - N) ^ 2 - ((M : ℝ) - N)) / 2) *
      Real.cos x ^ (((N : ℝ) - M) * h + (((N : ℝ) - M) ^ 2 - ((N : ℝ) - M)) / 2) *
      (multiIndexedJacobiDenomPoly g h D).eval (Real.cos (2 * x)) := by
  dsimp only; have hs := sin_pos_Ioo hx; have hc := cos_pos_Ioo hx; have hη := cos2_mem_Ioo hx
  rw [ODE.analyticWronskian_congr (fun j ↦ eventually_of_mem (isOpen_Ioo.mem_nhds hx)
      fun _ ht ↦ waveT_eq_ground_mul g h D j ht),
    wronskian_ground_mul_comp g h hx (contDiffAt_muT g h D hη)]
  have hΞ := eval_multiIndexedJacobiDenomPoly g h D hη
  rw [one_sub_cos2, one_add_cos2, rpow_sq_eq hs, rpow_sq_eq hc] at hΞ
  have hcp := rpow_tri_combine hc h D.dII.card D.dI.card; rw [add_comm D.dII.card D.dI.card] at hcp
  rw [inv_rpow_pair hs hc hΞ, jacobiGround_def, mul_pow, mul_pow, mul_pow,
    ← rpow_tri_combine hs g D.dI.card D.dII.card, ← hcp]; ring

/-- Exact factorization of `jacobiDeformedWave` on `(0, π/2)` where `Ξ_D(cos 2x) ≠ 0`. -/
theorem jacobiDeformedWave_eq (g h : ℝ) (D : MultiIndex) (n : ℕ) {x : ℝ}
    (hx : x ∈ Ioo 0 (Real.pi / 2))
    (hΞ : (multiIndexedJacobiDenomPoly g h D).eval (Real.cos (2 * x)) ≠ 0) :
    let M := D.dI.card; let N := D.dII.card
    jacobiDeformedWave g h D n x = (-4 : ℝ) ^ (M + N) *
      (jacobiGround (g + M - N) (h - M + N) x /
        (multiIndexedJacobiDenomPoly g h D).eval (Real.cos (2 * x))) *
      (multiIndexedJacobiPoly g h D n).eval (Real.cos (2 * x)) := by
  dsimp only; set M := D.dI.card; set N := D.dII.card
  set c := (-4 : ℝ) ^ ((M + N) * (M + N - 1) / 2); set S := Real.sin x; set C := Real.cos x
  set P := jacobiPoly ℝ (g - 1 / 2) (h - 1 / 2) n
  set Ξx := (multiIndexedJacobiDenomPoly g h D).eval (Real.cos (2 * x))
  set Px := (multiIndexedJacobiPoly g h D n).eval (Real.cos (2 * x))
  let f := Fin.snoc (α := fun _ ↦ ℝ → ℝ) (jacobiSeedMuTuple g h D) (fun y ↦ P.eval y)
  have hs := sin_pos_Ioo hx; have hc := cos_pos_Ioo hx; have hη := cos2_mem_Ioo hx
  have hev : ∀ j, Fin.snoc (α := fun _ ↦ ℝ → ℝ) (jacobiSeedWaveTuple g h D) (jacobiWave g h n) j
      =ᶠ[𝓝 x] fun t ↦ jacobiGround g h t * f j (Real.cos (2 * t)) := fun j ↦
    eventually_of_mem (isOpen_Ioo.mem_nhds hx) fun _ ht ↦ Fin.lastCases
      (by simp only [Fin.snoc_last, f, jacobiWave_def, P])
      (fun i ↦ by simp only [Fin.snoc_castSucc, f, waveT_eq_ground_mul g h D i ht]) j
  have hcd : ∀ j, ContDiffAt ℝ ⊤ (f j) (Real.cos (2 * x)) := fun j ↦
    Fin.lastCases (by simpa [f] using contDiffAt_poly_eval P _)
      (fun i ↦ by simpa [f] using contDiffAt_muT g h D hη i) j
  rw [jacobiDeformedWave_def, ODE.crumTransform_def, ODE.analyticWronskian_congr hev,
    wronskian_ground_mul_comp g h hx hcd, analyticWronskian_jacobiSeedWaveTuple_eq g h D hx]
  have hPeq := eval_multiIndexedJacobiPoly g h D n hη
  rw [one_sub_cos2, one_add_cos2, rpow_sq_eq hs, rpow_sq_eq hc] at hPeq
  have hS := rpow_tri_snoc hs g M N; have hC := rpow_tri_snoc hc h N M
  rw [add_comm N M, show (h + N - M : ℝ) = h - M + N by ring] at hC
  have htri : (M + N + 1) * (M + N + 1 - 1) / 2 = (M + N) * (M + N - 1) / 2 + (M + N) := by
    simpa using tri_add (M + N) 1
  have hne : c * S ^ jExp g M N * C ^ jExp h N M * Ξx ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num))
      (Real.rpow_pos_of_pos hs _).ne') (Real.rpow_pos_of_pos hc _).ne') hΞ
  rw [div_eq_iff hne, inv_rpow_pair hs hc hPeq, jacobiGround_def, jacobiGround_def, mul_pow,
    mul_pow, mul_pow, htri, pow_add (-4 : ℝ), ← htri]
  have hR : ((-4 : ℝ) ^ (M + N) * (S ^ (g + M - N) * C ^ (h - M + N) / Ξx) * Px) *
      (c * S ^ jExp g M N * C ^ jExp h N M * Ξx) = c * (-4 : ℝ) ^ (M + N) *
      (S ^ jExp g M N * S ^ (g + M - N)) * (C ^ jExp h N M * C ^ (h - M + N)) * Px := by
    field_simp [hΞ]
  rw [hR, ← hS, ← hC]; ring

/-- Identity relating `Polynomial.jacobiDeformedPotential` to a single Darboux shift of the
parameter-shifted Pöschl–Teller potential by `Ξ_D ∘ cos 2·` on `(0, π/2)`. -/
theorem jacobiDeformedPotential_eq_darbouxPotential (g h : ℝ) (D : MultiIndex) {x : ℝ}
    (hx : x ∈ Ioo 0 (Real.pi / 2))
    (hΞ : (multiIndexedJacobiDenomPoly g h D).eval (Real.cos (2 * x)) ≠ 0) :
    let M := D.dI.card; let N := D.dII.card
    jacobiDeformedPotential g h D x = ODE.darbouxPotential
      (jacobiPotential (g + M - N) (h - M + N))
      (fun t ↦ (multiIndexedJacobiDenomPoly g h D).eval (Real.cos (2 * t))) x := by
  dsimp only; set M := D.dI.card; set N := D.dII.card; set A : ℝ := jExp g M N
  set B : ℝ := jExp h N M; set c0 : ℝ := (-4 : ℝ) ^ ((M + N) * (M + N - 1) / 2)
  set Ξf := fun t ↦ (multiIndexedJacobiDenomPoly g h D).eval (Real.cos (2 * t))
  set g0 := fun t ↦ c0 * jacobiGround A B t
  have hc0 : c0 ≠ 0 := pow_ne_zero _ (by norm_num)
  have hlog_ev : (fun t ↦ Real.log |ODE.analyticWronskian (jacobiSeedWaveTuple g h D) t|) =ᶠ[𝓝 x]
      fun t ↦ Real.log |g0 t * Ξf t| := eventually_of_mem (isOpen_Ioo.mem_nhds hx) fun _ ht ↦ by
    dsimp only [Ξf, g0]; rw [analyticWronskian_jacobiSeedWaveTuple_eq g h D ht, jacobiGround_def]
    congr 2; dsimp only [c0, A, B]; ring
  have h1 : deriv (fun t ↦ Real.log (g0 t)) =ᶠ[𝓝 x]
      fun t ↦ A * (Real.cos t / Real.sin t) - B * (Real.sin t / Real.cos t) :=
    eventually_of_mem (isOpen_Ioo.mem_nhds hx) fun t ht ↦ by
      rw [(((hasDerivAt_jacobiGround A B ht).const_mul c0).log
        (mul_ne_zero hc0 (jacobiGround_pos A B ht).ne')).deriv]
      field_simp [hc0, (jacobiGround_pos A B ht).ne']
  rw [jacobiDeformedPotential_def, ODE.crumPotential_def, hlog_ev.deriv.deriv_eq,
    ODE.deriv_deriv_log_abs_mul (g := Ξf) (contDiffAt_const.mul ((contDiffAt_jacobiGround A B hx)
      |>.of_le le_top)) (((contDiffAt_poly_eval _ _).comp x (contDiffAt_cos2 x)).of_le le_top)
      (mul_ne_zero hc0 (jacobiGround_pos A B hx).ne') hΞ,
    show (fun t ↦ Real.log |g0 t|) = fun t ↦ Real.log (g0 t) from _root_.funext fun _ ↦
      Real.log_abs _, h1.deriv_eq, (hasDerivAt_cot_sub_tan A B hx).deriv, ODE.darbouxPotential_def,
    jacobiPotential_def, jacobiPotential_def, show ((g + M - N) + (h - M + N)) ^ 2 = (g + h) ^ 2 by
      ring, ← show g * (g - 1) + 2 * A = (g + M - N) * (g + M - N - 1) by dsimp [A]; ring,
    ← show h * (h - 1) + 2 * B = (h - M + N) * (h - M + N - 1) by dsimp [B]; ring]
  field_simp [(sin_pos_Ioo hx).ne', (cos_pos_Ioo hx).ne']; ring

/-- **Darboux–Crum isospectrality for the multi-indexed Jacobi system** on `(0, π/2)` where all
prefix seed Wronskians are nonzero. -/
theorem schrodingerOp_jacobiDeformedWave (g h : ℝ) (D : MultiIndex) (n : ℕ) {x : ℝ}
    (hx : x ∈ Ioo 0 (Real.pi / 2))
    (hW : ∀ (k : ℕ) (hk : k ≤ D.dI.card + D.dII.card), ODE.analyticWronskian
      (fun i : Fin k ↦ jacobiSeedWaveTuple g h D (Fin.castLE hk i)) x ≠ 0) :
    ODE.schrodingerOp (jacobiDeformedPotential g h D) (jacobiDeformedWave g h D n) x =
      jacobiEnergy g h n * jacobiDeformedWave g h D n x :=
  ODE.schrodingerOp_crumTransform (Eψ := jacobiSeedEnergyTuple g h D)
    (fun i ↦ (contDiffAt_waveT g h D hx i).of_le le_top) (((contDiffAt_jacobiGround g h hx).mul
      ((contDiffAt_poly_eval _ _).comp x (contDiffAt_cos2 x))).of_le le_top)
    (fun i ↦ eventually_of_mem (isOpen_Ioo.mem_nhds hx) fun _ ht ↦ Fin.addCases
      (fun _ ↦ by rw [waveT_L, energyT_L]; exact schrodingerOp_jacobiSeedWaveI g h _ ht)
      (fun _ ↦ by rw [waveT_R, energyT_R]; exact schrodingerOp_jacobiSeedWaveII g h _ ht) i)
    (eventually_of_mem (isOpen_Ioo.mem_nhds hx) fun _ ht ↦ schrodingerOp_jacobiWave g h n ht) hW

/-- Cleared Fuchsian differential operator corresponding to `-1/4 · Ξ_D · H̃_D` on `ℝ[X]`. -/
def jacobiClearedFuchsianOp (g h : ℝ) (D : MultiIndex) (P : ℝ[X]) : ℝ[X] :=
  let Ξ := multiIndexedJacobiDenomPoly g h D; let M : ℝ := D.dI.card; let N : ℝ := D.dII.card
  Ξ * ((1 - X ^ 2) * P.derivative.derivative +
        (C (h - g - 2 * M + 2 * N) - C (g + h + 1) * X) * P.derivative) -
    2 * (1 - X ^ 2) * Ξ.derivative * P.derivative + ((1 - X ^ 2) * Ξ.derivative.derivative -
      (C (h - g - 2 * M + 2 * N) - C (g + h - 1) * X) * Ξ.derivative) * P

theorem jacobiClearedFuchsianOp_def (g h : ℝ) (D : MultiIndex) (P : ℝ[X]) :
    jacobiClearedFuchsianOp g h D P =
      let Ξ := multiIndexedJacobiDenomPoly g h D; let M : ℝ := D.dI.card; let N : ℝ := D.dII.card
      Ξ * ((1 - X ^ 2) * P.derivative.derivative +
            (C (h - g - 2 * M + 2 * N) - C (g + h + 1) * X) * P.derivative) -
        2 * (1 - X ^ 2) * Ξ.derivative * P.derivative + ((1 - X ^ 2) * Ξ.derivative.derivative -
          (C (h - g - 2 * M + 2 * N) - C (g + h - 1) * X) * Ξ.derivative) * P := (rfl)

private lemma fuchsianOp_eval_eq (g h : ℝ) (D : MultiIndex) (n : ℕ) {x : ℝ}
    (hx : x ∈ Ioo 0 (Real.pi / 2))
    (hW : ∀ (k : ℕ) (hk : k ≤ D.dI.card + D.dII.card), ODE.analyticWronskian
      (fun i : Fin k ↦ jacobiSeedWaveTuple g h D (Fin.castLE hk i)) x ≠ 0) :
    (jacobiClearedFuchsianOp g h D (multiIndexedJacobiPoly g h D n)).eval (Real.cos (2 * x)) =
      -((n : ℝ) * ((n : ℝ) + g + h)) * (multiIndexedJacobiDenomPoly g h D).eval (Real.cos (2 * x)) *
        (multiIndexedJacobiPoly g h D n).eval (Real.cos (2 * x)) := by
  set M := D.dI.card; set N := D.dII.card; set g' : ℝ := g + M - N; set h' : ℝ := h - M + N
  set Ξ := multiIndexedJacobiDenomPoly g h D; set P := multiIndexedJacobiPoly g h D n
  have hφ0 := jacobiGround_pos g' h' hx
  have hΞx : Ξ.eval (Real.cos (2 * x)) ≠ 0 := fun h0 ↦
    (by simpa using hW (M + N) le_rfl : ODE.analyticWronskian (jacobiSeedWaveTuple g h D) x ≠ 0)
      (by simpa [Ξ, h0] using analyticWronskian_jacobiSeedWaveTuple_eq g h D hx)
  have hwave_ev : jacobiDeformedWave g h D n =ᶠ[𝓝 x] fun t ↦ (-4 : ℝ) ^ (M + N) *
      ((jacobiGround g' h' t / Ξ.eval (Real.cos (2 * t))) * P.eval (Real.cos (2 * t))) :=
    (Filter.Eventually.and (isOpen_Ioo.mem_nhds hx) (((contDiffAt_poly_eval Ξ _).comp x
      (contDiffAt_cos2 x)).continuousAt.eventually_ne hΞx)).mono fun _ ⟨ht, hΞt⟩ ↦ by
      simpa only [g', h', Ξ, P, mul_assoc] using jacobiDeformedWave_eq g h D n ht hΞt
  have heig := schrodingerOp_jacobiDeformedWave g h D n hx hW
  rw [ODE.schrodingerOp_congr (jacobiDeformedPotential_eq_darbouxPotential g h D hx hΞx) hwave_ev,
    ODE.schrodingerOp_smul, hwave_ev.eq_of_nhds, mul_left_comm (jacobiEnergy g h n)] at heig
  replace heig := mul_left_cancel₀ (pow_ne_zero (M + N) (by norm_num : (-4 : ℝ) ≠ 0)) heig
  have hgauge := ODE.schrodingerOp_gauge_div_comp_eq (U := jacobiPotential g' h')
    (φ₀ := jacobiGround g' h') (η := fun t ↦ Real.cos (2 * t)) (Ξ := fun y ↦ Ξ.eval y)
    (P := fun y ↦ P.eval y) ((contDiffAt_jacobiGround g' h' hx).of_le le_top)
    ((contDiffAt_cos2 x).of_le le_top) ((contDiffAt_poly_eval Ξ _).of_le le_top)
    ((contDiffAt_poly_eval P _).of_le le_top) hφ0.ne' hΞx
  rw [heig, schrodingerOp_jacobiGround g' h' hx, zero_div, zero_sub, deriv_cos2, deriv2_cos2,
    mul_left_comm _ (jacobiEnergy g h n), inv_mul_cancel_left₀ (div_ne_zero hφ0.ne' hΞx),
    show (-4 * Real.sin x * Real.cos x) ^ 2 = 4 * (1 - Real.cos (2 * x) ^ 2) by
      nlinarith [one_add_cos2 x, one_sub_cos2 x], jacobi_drift_eq g' h' hx, jacobiEnergy_def,
    show h' - g' = h - g - 2 * (M : ℝ) + 2 * (N : ℝ) by dsimp [g', h']; ring,
    show g' + h' = g + h by dsimp [g', h']; ring] at hgauge
  simp only [deriv_poly_eval] at hgauge; rw [jacobiClearedFuchsianOp_def]
  simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_one, eval_X, eval_C, eval_ofNat]
  field_simp [hΞx] at hgauge; linarith

private lemma fac_choose_eq_descPoch (r : ℝ) (k : ℕ) :
    (k ! : ℝ) * Ring.choose r k = (descPochhammer ℝ k).eval r := by
  have h := Ring.factorial_nsmul_multichoose_eq_ascPochhammer (r - k + 1) k
  rw [nsmul_eq_mul, Ring.multichoose_eq, ascPochhammer_smeval_eq_eval,
    show r - k + 1 + k - 1 = r by ring] at h; rwa [descPochhammer_eval_eq_ascPochhammer]

private lemma ring_choose_pos {α : ℝ} (hα : 0 < α) (v : ℕ) : 0 < Ring.choose (α + v) v := by
  have := fac_choose_eq_descPoch (α + v) v; have : (0 : ℝ) < v ! := by positivity
  have : 0 < (descPochhammer ℝ v).eval (α + v) := descPochhammer_pos (by linarith); nlinarith

private lemma cos2_image_infinite {c d : ℝ} (h0c : 0 ≤ c) (hcd : c < d) (hd : d ≤ Real.pi / 2) :
    (Real.cos '' ((fun t : ℝ ↦ 2 * t) '' Ioo c d)).Infinite := by
  have hsub := Ioo_subset_Ioo h0c hd
  refine ((Set.Ioo_infinite hcd).image fun _ _ _ _ h ↦ by linarith).image fun _ ha _ hb hab ↦ ?_
  rcases ha with ⟨t₁, ht₁, rfl⟩; rcases hb with ⟨t₂, ht₂, rfl⟩
  exact Real.injOn_cos ⟨by linarith [(hsub ht₁).1], by linarith [(hsub ht₁).2]⟩
    ⟨by linarith [(hsub ht₂).1], by linarith [(hsub ht₂).2]⟩ hab

private lemma waveT_not_eqOn_zero {g h : ℝ} (hg : 1 / 2 < g) (hh : 1 / 2 < h) (D : MultiIndex)
    (j : Fin (D.dI.card + D.dII.card)) (c d : ℝ) (h0c : 0 ≤ c) (hcd : c < d)
    (hd : d ≤ Real.pi / 2) : ¬ EqOn (jacobiSeedWaveTuple g h D j) 0 (Ioo c d) := by
  intro hzero; have hsub := Ioo_subset_Ioo h0c hd
  have hpoly0 : ∀ (a b : ℝ) (P : ℝ[X]),
      (∀ t ∈ Ioo c d, Real.sin t ^ a * Real.cos t ^ b * P.eval (Real.cos (2 * t)) = 0) → P = 0 :=
    fun a b P hP ↦ Polynomial.eq_zero_of_infinite_isRoot P ((cos2_image_infinite h0c hcd hd).mono
      fun _ hy ↦ by
        rcases hy with ⟨_, ⟨t, ht, rfl⟩, rfl⟩
        exact Or.resolve_left (mul_eq_zero.mp (hP t ht)) (mul_pos (Real.rpow_pos_of_pos
          (sin_pos_Ioo (hsub ht)) a) (Real.rpow_pos_of_pos (cos_pos_Ioo (hsub ht)) b)).ne')
  refine Fin.addCases (fun i hi ↦ ?_) (fun l hl ↦ ?_) j hzero
  · have hev := congrArg (eval (1 : ℝ)) (hpoly0 g (1 - h) _ fun t ht ↦ by
      have hz := hi ht; rwa [waveT_L, jacobiSeedWaveI_def] at hz)
    simp only [jacobiSeedPolyI_def, eval_one_jacobiPoly, eval_zero] at hev
    exact (ring_choose_pos (by linarith : 0 < g - 1 / 2) _).ne' hev
  · have hev := congrArg (eval (-1 : ℝ)) (hpoly0 (1 - g) h _ fun t ht ↦ by
      have hz := hl ht; rwa [waveT_R, jacobiSeedWaveII_def] at hz)
    simp only [jacobiSeedPolyII_def, eval_neg_one_jacobiPoly, eval_zero] at hev
    exact (mul_ne_zero (pow_ne_zero _ (by norm_num : (-1 : ℝ) ≠ 0))
      (ring_choose_pos (by linarith : 0 < h - 1 / 2) _).ne') hev

private lemma energyT_injective {g h : ℝ} {D : MultiIndex}
    (hh : g + 2 * (((D.dI ∪ D.dII).sup id : ℕ) : ℝ) + 1 < h) :
    Function.Injective (jacobiSeedEnergyTuple g h D) := by
  set B : ℕ := (D.dI ∪ D.dII).sup id
  set v := D.dI.orderEmbOfFin rfl; set w := D.dII.orderEmbOfFin rfl
  have hleI : ∀ i, (v i : ℝ) ≤ B := fun i ↦ Nat.cast_le.mpr
    (Finset.le_sup (f := id) (Finset.mem_union_left D.dII (Finset.orderEmbOfFin_mem D.dI rfl i)))
  have hinj : ∀ {a b : ℕ} {c : ℝ}, ((a : ℝ) - b) * c = 0 → 0 < c → a = b := fun h0 hc ↦
    Nat.cast_injective <| sub_eq_zero.mp <| (mul_eq_zero.mp h0).resolve_right hc.ne'
  have hcross : ∀ i j, jacobiSeedEnergyI g h (v i) ≠ jacobiSeedEnergyII g h (w j) :=
    fun i j hEq ↦ by
      rw [jacobiSeedEnergyI_def, jacobiSeedEnergyII_def] at hEq
      exact mul_ne_zero (by positivity : (0 : ℝ) < v i + w j + 1).ne'
        (by linarith [hleI i, Nat.cast_nonneg (α := ℝ) (w j)] : (0 : ℝ) < h - g - v i + w j).ne'
        (by linarith)
  intro x y hxy; revert y hxy
  refine Fin.addCases (fun i₁ y ↦ Fin.addCases (fun i₂ hEq ↦ ?_) (fun j₂ hEq ↦ ?_) y)
    (fun j₁ y ↦ Fin.addCases (fun i₂ hEq ↦ ?_) (fun j₂ hEq ↦ ?_) y) x
  · rw [energyT_L, energyT_L, jacobiSeedEnergyI_def, jacobiSeedEnergyI_def] at hEq
    exact congrArg _ (v.injective (hinj (c := h - g - v i₁ - v i₂ - 1) (by linarith)
      (by linarith [hleI i₁, hleI i₂])))
  · rw [energyT_L, energyT_R] at hEq; exact absurd hEq (hcross i₁ j₂)
  · rw [energyT_R, energyT_L] at hEq; exact absurd hEq.symm (hcross i₂ j₁)
  · rw [energyT_R, energyT_R, jacobiSeedEnergyII_def, jacobiSeedEnergyII_def] at hEq
    exact congrArg _ (w.injective (hinj (c := h - g + w j₁ + w j₂ + 1) (by linarith) (by
      have : (0 : ℝ) ≤ B := Nat.cast_nonneg _; have : (0 : ℝ) ≤ w j₁ := Nat.cast_nonneg _
      have : (0 : ℝ) ≤ w j₂ := Nat.cast_nonneg _; linarith)))

private lemma exists_subinterval_ne_zero {m : ℕ} {a b : ℝ} {W : Fin m → ℝ → ℝ} (hab : a < b)
    (hcont : ∀ k, ContinuousOn (W k) (Ioo a b))
    (hnz : ∀ k c d, a ≤ c → c < d → d ≤ b → ¬ EqOn (W k) 0 (Ioo c d)) :
    ∃ c d, a ≤ c ∧ c < d ∧ d ≤ b ∧ ∀ k, ∀ t ∈ Ioo c d, W k t ≠ 0 := by
  induction m with | zero => exact ⟨a, b, le_rfl, hab, le_rfl, fun k ↦ Fin.elim0 k⟩ | succ m ih =>
    obtain ⟨c, d, hac, hcd, hdb, hall⟩ := ih (fun k ↦ hcont k.castSucc) (fun k ↦ hnz k.castSucc)
    obtain ⟨x₀, hx₀, hx₀ne⟩ : ∃ x₀ ∈ Ioo c d, W (Fin.last m) x₀ ≠ 0 := by
      by_contra h0; push Not at h0; exact hnz (Fin.last m) c d hac hcd hdb fun t ht ↦ h0 t ht
    obtain ⟨δ, hδpos, hball⟩ := Metric.mem_nhds_iff.mp (((hcont (Fin.last m)).continuousAt
      (isOpen_Ioo.mem_nhds (Ioo_subset_Ioo hac hdb hx₀))).eventually_ne hx₀ne)
    set δ' := min δ (min (x₀ - c) (d - x₀))
    have : 0 < δ' := lt_min hδpos (lt_min (sub_pos.mpr hx₀.1) (sub_pos.mpr hx₀.2))
    have := min_le_left δ (min (x₀ - c) (d - x₀)); have := min_le_right δ (min (x₀ - c) (d - x₀))
    have := min_le_left (x₀ - c) (d - x₀); have := min_le_right (x₀ - c) (d - x₀)
    refine ⟨x₀ - δ', x₀ + δ', by linarith, by linarith, by linarith, fun k t ht ↦ Fin.lastCases
      (hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2]))
      (fun i ↦ hall i t ⟨by linarith [ht.1], by linarith [ht.2]⟩) k⟩

private lemma fuchsianOp_poly_of_generic {g h : ℝ} (D : MultiIndex) (hg : 1 / 2 < g)
    (hh : g + 2 * (((D.dI ∪ D.dII).sup id : ℕ) : ℝ) + 1 < h) (n : ℕ) :
    jacobiClearedFuchsianOp g h D (multiIndexedJacobiPoly g h D n) +
      C ((n : ℝ) * ((n : ℝ) + g + h)) * multiIndexedJacobiDenomPoly g h D *
        multiIndexedJacobiPoly g h D n = 0 := by
  have hprefix_nz := ODE.not_eqOn_zero_analyticWronskian_of_distinct_energies (a := 0)
    (b := Real.pi / 2) (U := jacobiPotential g h) (ψ := jacobiSeedWaveTuple g h D)
    (Eψ := jacobiSeedEnergyTuple g h D)
    (fun j _ hx ↦ ((contDiffAt_waveT g h D hx j).of_le le_top).contDiffWithinAt)
    (fun j _ hx ↦ Fin.addCases
      (fun _ ↦ by rw [waveT_L, energyT_L]; exact schrodingerOp_jacobiSeedWaveI g h _ hx)
      (fun _ ↦ by rw [waveT_R, energyT_R]; exact schrodingerOp_jacobiSeedWaveII g h _ hx) j)
    (energyT_injective hh) (waveT_not_eqOn_zero hg
      (by linarith [Nat.cast_nonneg (α := ℝ) ((D.dI ∪ D.dII).sup id)]) D)
  obtain ⟨c, d, h0c, hcd, hdpi, hWcd⟩ := exists_subinterval_ne_zero
    (W := fun k : Fin (D.dI.card + D.dII.card + 1) ↦ ODE.analyticWronskian
      (fun i : Fin k.val ↦ jacobiSeedWaveTuple g h D (Fin.castLE (Nat.lt_succ_iff.mp k.isLt) i)))
    (by positivity : (0 : ℝ) < Real.pi / 2) (fun _ _ hx ↦ (ODE.contDiffAt_analyticWronskian
      (n := 0) fun _ ↦ (contDiffAt_waveT g h D hx _).of_le le_top).continuousAt.continuousWithinAt)
    (fun k ↦ hprefix_nz k.val (Nat.lt_succ_iff.mp k.isLt))
  refine Polynomial.eq_zero_of_infinite_isRoot _ ((cos2_image_infinite h0c hcd hdpi).mono
    fun _ hy ↦ by rcases hy with ⟨_, ⟨t, ht, rfl⟩, rfl⟩
                  have hEv := fuchsianOp_eval_eq g h D n (Ioo_subset_Ioo h0c hdpi ht) fun k hk ↦
                    hWcd ⟨k, Nat.lt_succ_of_le hk⟩ t ht
                  simp only [Set.mem_ofPred_eq, IsRoot, eval_add, eval_mul, eval_C]; linarith)

private def chooseParam (a : ℝ[X]) (k : ℕ) : ℝ[X] :=
  C ((k ! : ℝ)⁻¹) * (descPochhammer ℝ[X] k).eval a

private lemma eval_chooseParam (a : ℝ[X]) (k : ℕ) (t : ℝ) :
    (chooseParam a k).eval t = Ring.choose (a.eval t) k := by
  rw [chooseParam, eval_mul, eval_C, descPochhammer_eval_eq_prod_range, eval_prod]
  simp only [eval_sub, eval_natCast]
  rw [← descPochhammer_eval_eq_prod_range, ← fac_choose_eq_descPoch]
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)]

private def jacobiPolyParam (α β : ℝ[X]) (n : ℕ) : (ℝ[X])[X] :=
  ∑ k ∈ range (n + 1), C (chooseParam (α + (n : ℝ[X])) k * chooseParam (β + (n : ℝ[X])) (n - k)) *
    (C (C (2 : ℝ)⁻¹) * (X - 1)) ^ (n - k) * (C (C (2 : ℝ)⁻¹) * (X + 1)) ^ k

private lemma map_jacobiPolyParam (α β : ℝ[X]) (n : ℕ) (t : ℝ) :
    (jacobiPolyParam α β n).map (evalRingHom t) = jacobiPoly ℝ (α.eval t) (β.eval t) n := by
  rw [jacobiPolyParam, jacobiPoly_def, Polynomial.map_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by
    simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_add,
      Polynomial.map_X, Polynomial.map_one, Polynomial.map_C, coe_evalRingHom, eval_mul, eval_C,
      eval_chooseParam, eval_add, eval_natCast]

private lemma map_affinePowWronskianMinor {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (s c a : R) (M : ℕ) {N : ℕ} (j : Fin N → ℕ) (r : Fin N → R[X]) :
    (affinePowWronskianMinor s c a M j r).map f =
      affinePowWronskianMinor (f s) (f c) (f a) M j (fun k ↦ (r k).map f) := by
  rw [affinePowWronskianMinor_def, affinePowWronskianMinor_def, Polynomial.map_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  simp only [Polynomial.map_mul, Polynomial.map_prod, Polynomial.map_C, Polynomial.map_pow,
    Polynomial.map_add, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_natCast, map_mul,
    map_natCast, map_pow, descPochhammer_eval_eq_prod_range, map_prod, map_sub]
  congr 1; change (Polynomial.mapRingHom f) (Matrix.of fun t k ↦ derivative^[u t] (r k)).det = _
  rw [(Polynomial.mapRingHom f).map_det]; congr 1; ext t k
  simp [Matrix.map, Polynomial.coe_mapRingHom, Polynomial.iterate_derivative_map]

private lemma map_jacobiWronskianBlock {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (half g h : R) (D : MultiIndex) (sL sR : ℕ) (r : Fin (D.dI.card + D.dII.card) → ℕ)
    (qI : Fin D.dI.card → R[X]) (qII : Fin D.dII.card → R[X]) :
    (jacobiWronskianBlock half g h D sL sR r qI qII).map f = jacobiWronskianBlock (f half) (f g)
      (f h) D sL sR r (fun i ↦ (qI i).map f) (fun j ↦ (qII j).map f) := by
  rw [jacobiWronskianBlock_def, jacobiWronskianBlock_def, Polynomial.map_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [Polynomial.map_mul, Polynomial.map_mul,
    Polynomial.map_C, map_intCast, map_affinePowWronskianMinor, map_affinePowWronskianMinor,
    map_sub, map_sub, map_neg]

private def fuchsianResParam (g h : ℝ[X]) (D : MultiIndex) (n : ℕ) : (ℝ[X])[X] :=
  let c2 := C (1 / 2 : ℝ); let qI i := jacobiPolyParam (g - c2) (c2 - h) (D.dI.orderEmbOfFin rfl i)
  let qII j := jacobiPolyParam (c2 - g) (h - c2) (D.dII.orderEmbOfFin rfl j)
  let Ξ := jacobiWronskianBlock c2 g h D D.dII.card D.dI.card (fun t ↦ (t : ℕ)) qI qII
  let P := ∑ k : Fin (D.dI.card + D.dII.card + 1), C (C ((-1 : ℝ) ^ ((k : ℕ) + (D.dI.card +
    D.dII.card)))) * (derivative^[(k : ℕ)] (jacobiPolyParam (g - c2) (h - c2) n)) *
    jacobiWronskianBlock c2 g h D (D.dII.card + 1) (D.dI.card + 1) (fun t ↦ (k.succAbove t : ℕ))
      qI qII
  let d := h - g - C 2 * C (D.dI.card : ℝ) + C 2 * C (D.dII.card : ℝ)
  Ξ * ((1 - X ^ 2) * P.derivative.derivative + (C d - C (g + h + 1) * X) * P.derivative) -
    2 * (1 - X ^ 2) * Ξ.derivative * P.derivative + ((1 - X ^ 2) * Ξ.derivative.derivative -
      (C d - C (g + h - 1) * X) * Ξ.derivative) * P + C (C (n : ℝ) * (C (n : ℝ) + g + h)) * Ξ * P

private lemma map_fuchsianResParam (g h : ℝ[X]) (D : MultiIndex) (n : ℕ) (t : ℝ) :
    (fuchsianResParam g h D n).map (evalRingHom t) = jacobiClearedFuchsianOp (g.eval t) (h.eval t)
      D (multiIndexedJacobiPoly (g.eval t) (h.eval t) D n) + C ((n : ℝ) * ((n : ℝ) + g.eval t +
      h.eval t)) * multiIndexedJacobiDenomPoly (g.eval t) (h.eval t) D *
      multiIndexedJacobiPoly (g.eval t) (h.eval t) D n := by
  rw [fuchsianResParam, jacobiClearedFuchsianOp_def, multiIndexedJacobiDenomPoly_def,
    multiIndexedJacobiPoly_def]
  simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_one, Polynomial.map_X, Polynomial.map_C, Polynomial.map_ofNat,
    Polynomial.map_sum, ← Polynomial.derivative_map, ← Polynomial.iterate_derivative_map,
    map_jacobiWronskianBlock, map_jacobiPolyParam, jacobiSeedPolyI_def, jacobiSeedPolyII_def,
    coe_evalRingHom, eval_add, eval_sub, eval_mul, eval_C, eval_one]

private lemma map_eval_eq_zero_of_gt (Q : (ℝ[X])[X]) (B : ℝ)
    (hQ : ∀ t : ℝ, B < t → Q.map (evalRingHom t) = 0) (t : ℝ) : Q.map (evalRingHom t) = 0 := by
  rw [show Q = 0 from AddMonoidAlgebra.ext <| Finsupp.ext fun m ↦ by
    rw [coeff_zero]; exact Polynomial.eq_zero_of_infinite_isRoot (Q.coeff m)
      ((Set.Ioi_infinite B).mono fun s hs ↦ by
        simpa [coeff_map] using congrArg (·.coeff m) (hQ s hs)), Polynomial.map_zero]

/-- **Polynomial Fuchsian eigenvalue equation** for `Polynomial.multiIndexedJacobiPoly`, valid
unconditionally for all real parameters `g h : ℝ`, multi-indices `D`, and degrees `n : ℕ`. -/
theorem jacobiClearedFuchsianOp_multiIndexedJacobiPoly (g h : ℝ) (D : MultiIndex) (n : ℕ) :
    jacobiClearedFuchsianOp g h D (multiIndexedJacobiPoly g h D n) =
      -C ((n : ℝ) * ((n : ℝ) + g + h)) * multiIndexedJacobiDenomPoly g h D *
        multiIndexedJacobiPoly g h D n := by
  have h1 : ∀ g₀, 1 / 2 < g₀ → ∀ h₀, (fuchsianResParam (C g₀) X D n).map (evalRingHom h₀) = 0 :=
    fun g₀ hg₀ ↦ map_eval_eq_zero_of_gt _ (g₀ + 2 * (((D.dI ∪ D.dII).sup id : ℕ) : ℝ) + 1)
      fun h₁ hh₁ ↦ by rw [map_fuchsianResParam]; simp only [eval_C, eval_X]
                      exact fuchsianOp_poly_of_generic D hg₀ hh₁ n
  have h2 := map_eval_eq_zero_of_gt (fuchsianResParam X (C h) D n) (1 / 2) (fun g₀ hg₀ ↦ by
    have := h1 g₀ hg₀ h; rw [map_fuchsianResParam] at this ⊢; simpa only [eval_C, eval_X]) g
  rw [map_fuchsianResParam] at h2; simp only [eval_C, eval_X] at h2; linear_combination h2
end Polynomial
end
