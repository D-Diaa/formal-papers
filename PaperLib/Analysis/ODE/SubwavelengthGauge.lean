module

public import PaperLib.Analysis.ODE.Sturm
public import PaperLib.Analysis.SpecialFunctions.HyperbolicCotangent
public import PaperLib.Analysis.Toeplitz.Tridiagonal
public import PaperLib.LinearAlgebra.Determinant.Condensation
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-!
# One-Dimensional Subwavelength Resonators and the Gauge Capacitance Matrix

This module develops the one-dimensional generalized Sturm–Liouville transmission problem for an
array of subwavelength resonators carrying an imaginary gauge potential, the exterior electrostatic
basis functions `V_j`, the gauge capacitance matrix `𝒞^γ`, and the unconditional zero-frequency
constant mode verification:

1. **Resonator chain and medium parameters**: `ODE.SubwavelengthChain`, uniform spacing
   constructor `ODE.SubwavelengthChain.uniform`, `ODE.SubwavelengthMedium`, wave speeds, contrast,
   and piecewise-constant coefficients.
2. **Exterior harmonic basis `V_j`**: explicit piecewise-linear construction `ODE.exteriorBasis`
   with continuity, Kronecker values on resonators, zero-potential Sturm–Liouville property
   `ODE.IsSturmLiouvilleSolOn` on exterior gaps and half-lines, partition of unity, uniform bound
   `0 ≤ V_j ≤ 1`, and uniqueness (`ODE.exteriorBasis_unique`).
3. **Transmission problem and zero-frequency mode**: `ODE.IsSubwavelengthResonance` encoding the
   interior damped equation, exterior Helmholtz equation, interface flux continuity, and outgoing
   Sommerfeld radiation conditions, together with the unconditional zero-frequency constant mode
   (`ODE.isSubwavelengthResonance_zero_const_one`).
4. **Gauge capacitance matrix**: `ODE.gaugeCapMat` expressed via `Matrix.tridiagToeplitz` and
   `Real.coth`, tridiagonal structure, exact null vector `1`, exact `2 × 2` characteristic
   polynomial, and the unconditional `λ = 0` subwavelength asymptotic base case.

## Main declarations

- `ODE.SubwavelengthChain`, `ODE.SubwavelengthChain.uniform`, `ODE.SubwavelengthMedium`.
- `ODE.exteriorBasis`, `ODE.exteriorBasisDeriv`, `ODE.continuous_exteriorBasis`,
  `ODE.exteriorBasis_apply_mem_Icc`, `ODE.isSturmLiouvilleSolOn_exteriorBasis_gap`,
  `ODE.isSturmLiouvilleSolOn_exteriorBasis_Iio`, `ODE.isSturmLiouvilleSolOn_exteriorBasis_Ioi`,
  `ODE.sum_exteriorBasis_eq_one`, `ODE.exteriorBasis_unique`.
- `ODE.IsSubwavelengthResonance`, `ODE.isSubwavelengthResonance_zero_const_one`.
- `ODE.gaugeCapMat`, `ODE.isTridiagonal_gaugeCapMat`, `ODE.gaugeCapMat_mulVec_ones`,
  `ODE.gaugeCapMat_fin_two_charpoly`, `ODE.subwavelengthGaugeAsymptotic_zero_mode`.
-/

public section

open Set Filter
open scoped BigOperators Matrix Topology

namespace ODE

/-! ### 1. Resonator Chain Geometry and Medium Parameters -/

section ChainAndMedium

/-- A one-dimensional configuration of `N` disjoint open resonator intervals
`D_i = (xL i, xR i)` ordered strictly along `ℝ` (`xL i < xR i < xL (i + 1)`). -/
structure SubwavelengthChain (N : ℕ) where
  /-- Left endpoints `x_i^{\mathsf{L}}` of the resonators. -/
  xL : Fin N → ℝ
  /-- Right endpoints `x_i^{\mathsf{R}}` of the resonators. -/
  xR : Fin N → ℝ
  /-- Each resonator has strictly positive length `xL i < xR i`. -/
  lt_bounds : ∀ i : Fin N, xL i < xR i
  /-- Adjacent resonators are strictly separated by a positive gap `xR i < xL (i + 1)`. -/
  gap_lt : ∀ i : Fin (N - 1), xR ⟨i.1, by omega⟩ < xL ⟨i.1 + 1, by omega⟩

attribute [ext] SubwavelengthChain

namespace SubwavelengthChain

variable {N : ℕ} (c : SubwavelengthChain N)

/-- The `i`-th open resonator interval `(xL i, xR i)`. -/
def resonatorInterval (i : Fin N) : Set ℝ :=
  Set.Ioo (c.xL i) (c.xR i)

/-- Unfolding lemma for `resonatorInterval`. -/
theorem resonatorInterval_def (i : Fin N) :
    c.resonatorInterval i = Set.Ioo (c.xL i) (c.xR i) := by rfl

/-- Membership characterization for `resonatorInterval`. -/
@[simp]
theorem mem_resonatorInterval_iff (i : Fin N) (x : ℝ) :
    x ∈ c.resonatorInterval i ↔ c.xL i < x ∧ x < c.xR i := Iff.rfl

/-- Total resonator domain `D = ⋃ i, (xL i, xR i)`. -/
def resonatorDomain : Set ℝ :=
  ⋃ i : Fin N, c.resonatorInterval i

/-- Unfolding lemma for `resonatorDomain`. -/
theorem resonatorDomain_def :
    c.resonatorDomain = ⋃ i : Fin N, c.resonatorInterval i := by rfl

/-- Membership characterization for `resonatorDomain`. -/
@[simp]
theorem mem_resonatorDomain_iff (x : ℝ) :
    x ∈ c.resonatorDomain ↔ ∃ i : Fin N, c.xL i < x ∧ x < c.xR i := by
  simp [resonatorDomain_def]

/-- Length `ℓ_i = xR i - xL i` of the `i`-th resonator. -/
def length (i : Fin N) : ℝ :=
  c.xR i - c.xL i

/-- Unfolding lemma for `length`. -/
theorem length_def (i : Fin N) : c.length i = c.xR i - c.xL i := by rfl

/-- Each resonator has strictly positive length. -/
theorem length_pos (i : Fin N) : 0 < c.length i :=
  sub_pos.mpr (c.lt_bounds i)

/-- Spacing `s_i = xL (i + 1) - xR i` between the `i`-th and `(i + 1)`-th resonators. -/
def spacing (i : Fin (N - 1)) : ℝ :=
  c.xL ⟨i.1 + 1, by omega⟩ - c.xR ⟨i.1, by omega⟩

/-- Unfolding lemma for `spacing`. -/
theorem spacing_def (i : Fin (N - 1)) :
    c.spacing i = c.xL ⟨i.1 + 1, by omega⟩ - c.xR ⟨i.1, by omega⟩ := by rfl

/-- Each inter-resonator spacing is strictly positive. -/
theorem spacing_pos (i : Fin (N - 1)) : 0 < c.spacing i :=
  sub_pos.mpr (c.gap_lt i)

/-- Strict ordering `c.xR i < c.xL j` whenever `i < j`. -/
theorem xR_lt_xL_of_lt {i j : Fin N} (hij : i < j) : c.xR i < c.xL j := by
  have hstep : ∀ d : ℕ, ∀ (a b : ℕ) (ha : a < N) (hb : b < N), b = a + 1 + d →
      c.xR ⟨a, ha⟩ < c.xL ⟨b, hb⟩ := by
    intro d
    induction d with
    | zero =>
      intro a b ha hb hba
      have hbeq : (⟨b, hb⟩ : Fin N) = ⟨a + 1, by omega⟩ := Fin.ext hba
      rw [hbeq]
      exact c.gap_lt ⟨a, by omega⟩
    | succ d ih =>
      intro a b ha hb hba
      have hprev := ih a (a + 1 + d) ha (by omega) rfl
      have hmid := c.lt_bounds ⟨a + 1 + d, by omega⟩
      have hgap : c.xR ⟨a + 1 + d, by omega⟩ < c.xL ⟨b, hb⟩ := by
        have hbeq : (⟨b, hb⟩ : Fin N) = ⟨a + 1 + d + 1, by omega⟩ := Fin.ext hba
        rw [hbeq]
        exact c.gap_lt ⟨a + 1 + d, by omega⟩
      exact hprev.trans (hmid.trans hgap)
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt (show i.1 < j.1 from hij)
  exact hstep d i.1 j.1 i.2 j.2 (by omega)

/-- Strict ordering `c.xL i < c.xL j` whenever `i < j`. -/
theorem xL_lt_xL_of_lt {i j : Fin N} (hij : i < j) : c.xL i < c.xL j :=
  (c.lt_bounds i).trans (c.xR_lt_xL_of_lt hij)

/-- Strict ordering `c.xR i < c.xR j` whenever `i < j`. -/
theorem xR_lt_xR_of_lt {i j : Fin N} (hij : i < j) : c.xR i < c.xR j :=
  (c.xR_lt_xL_of_lt hij).trans (c.lt_bounds j)

/-- Ordering `c.xL i < c.xR j` whenever `i ≤ j`. -/
theorem xL_lt_xR_of_le {i j : Fin N} (hij : i ≤ j) : c.xL i < c.xR j := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact c.lt_bounds i
  · exact (c.xL_lt_xL_of_lt hlt).trans (c.lt_bounds j)

/-- Ordering `c.xR i ≤ c.xR j` whenever `i ≤ j`. -/
theorem xR_le_xR_of_le {i j : Fin N} (hij : i ≤ j) : c.xR i ≤ c.xR j := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact le_of_lt (c.xR_lt_xR_of_lt hlt)

/-- Ordering `c.xL i ≤ c.xL j` whenever `i ≤ j`. -/
theorem xL_le_xL_of_le {i j : Fin N} (hij : i ≤ j) : c.xL i ≤ c.xL j := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact le_of_lt (c.xL_lt_xL_of_lt hlt)

/-- Equally spaced resonator chain starting at `0` with identical resonator lengths `ℓ > 0`
and spacings `s > 0`. -/
def uniform (N : ℕ) (ℓ s : ℝ) (hℓ : 0 < ℓ) (hs : 0 < s) : SubwavelengthChain N where
  xL i := (i.1 : ℝ) * (ℓ + s)
  xR i := (i.1 : ℝ) * (ℓ + s) + ℓ
  lt_bounds i := by linarith
  gap_lt i := by
    have hcast : (((i.1 + 1 : ℕ) : ℝ)) = (i.1 : ℝ) + 1 := by push_cast; ring
    dsimp only
    rw [hcast]
    linarith

/-- Left endpoint formula for `SubwavelengthChain.uniform`. -/
@[simp]
theorem uniform_xL (N : ℕ) (ℓ s : ℝ) (hℓ : 0 < ℓ) (hs : 0 < s) (i : Fin N) :
    (uniform N ℓ s hℓ hs).xL i = (i.1 : ℝ) * (ℓ + s) := by rfl

/-- Right endpoint formula for `SubwavelengthChain.uniform`. -/
@[simp]
theorem uniform_xR (N : ℕ) (ℓ s : ℝ) (hℓ : 0 < ℓ) (hs : 0 < s) (i : Fin N) :
    (uniform N ℓ s hℓ hs).xR i = (i.1 : ℝ) * (ℓ + s) + ℓ := by rfl

/-- Constant resonator length `ℓ` for `SubwavelengthChain.uniform`. -/
@[simp]
theorem uniform_length (N : ℕ) (ℓ s : ℝ) (hℓ : 0 < ℓ) (hs : 0 < s) (i : Fin N) :
    (uniform N ℓ s hℓ hs).length i = ℓ := by
  rw [length_def, uniform_xR, uniform_xL]
  ring

/-- Constant inter-resonator spacing `s` for `SubwavelengthChain.uniform`. -/
@[simp]
theorem uniform_spacing (N : ℕ) (ℓ s : ℝ) (hℓ : 0 < ℓ) (hs : 0 < s) (i : Fin (N - 1)) :
    (uniform N ℓ s hℓ hs).spacing i = s := by
  rw [spacing_def, uniform_xL, uniform_xR]
  have hcast : (((i.1 + 1 : ℕ) : ℝ)) = (i.1 : ℝ) + 1 := by push_cast; ring
  dsimp only
  rw [hcast]
  ring

end SubwavelengthChain

/-- Material parameters for a one-dimensional subwavelength resonator medium with background bulk
modulus `κ`, resonator bulk modulus `κb`, background density `ρ`, resonator density `ρb`, and
interior imaginary gauge potential `γ`. -/
structure SubwavelengthMedium where
  /-- Background bulk modulus `κ > 0`. -/
  κ : ℝ
  /-- Resonator bulk modulus `κ_b > 0`. -/
  κb : ℝ
  /-- Background density `ρ > 0`. -/
  ρ : ℝ
  /-- Resonator density `ρ_b > 0`. -/
  ρb : ℝ
  /-- Interior imaginary gauge potential `γ`. -/
  γ : ℝ
  /-- Positivity of background bulk modulus. -/
  κ_pos : 0 < κ
  /-- Positivity of resonator bulk modulus. -/
  κb_pos : 0 < κb
  /-- Positivity of background density. -/
  ρ_pos : 0 < ρ
  /-- Positivity of resonator density. -/
  ρb_pos : 0 < ρb

attribute [ext] SubwavelengthMedium

namespace SubwavelengthMedium

/-- Background wave speed `v = √(κ / ρ)`. -/
noncomputable def waveSpeed (m : SubwavelengthMedium) : ℝ :=
  Real.sqrt (m.κ / m.ρ)

/-- Unfolding lemma for `waveSpeed`. -/
theorem waveSpeed_def (m : SubwavelengthMedium) :
    m.waveSpeed = Real.sqrt (m.κ / m.ρ) := by rfl

/-- Positivity of `waveSpeed`. -/
theorem waveSpeed_pos (m : SubwavelengthMedium) : 0 < m.waveSpeed :=
  Real.sqrt_pos.mpr (div_pos m.κ_pos m.ρ_pos)

/-- Interior resonator wave speed `v_b = √(κ_b / ρ_b)`. -/
noncomputable def resonatorWaveSpeed (m : SubwavelengthMedium) : ℝ :=
  Real.sqrt (m.κb / m.ρb)

/-- Unfolding lemma for `resonatorWaveSpeed`. -/
theorem resonatorWaveSpeed_def (m : SubwavelengthMedium) :
    m.resonatorWaveSpeed = Real.sqrt (m.κb / m.ρb) := by rfl

/-- Positivity of `resonatorWaveSpeed`. -/
theorem resonatorWaveSpeed_pos (m : SubwavelengthMedium) : 0 < m.resonatorWaveSpeed :=
  Real.sqrt_pos.mpr (div_pos m.κb_pos m.ρb_pos)

/-- Density contrast parameter `δ = ρ_b / ρ`. -/
noncomputable def contrast (m : SubwavelengthMedium) : ℝ :=
  m.ρb / m.ρ

/-- Unfolding lemma for `contrast`. -/
theorem contrast_def (m : SubwavelengthMedium) :
    m.contrast = m.ρb / m.ρ := by rfl

/-- Positivity of `contrast`. -/
theorem contrast_pos (m : SubwavelengthMedium) : 0 < m.contrast :=
  div_pos m.ρb_pos m.ρ_pos

/-- Piecewise-constant gauge potential coefficient `γ(x)` equal to `m.γ` on `c.resonatorDomain`
and `0` on `ℝ \ c.resonatorDomain`. -/
noncomputable def gammaCoeff {N : ℕ} (c : SubwavelengthChain N)
    (m : SubwavelengthMedium) (x : ℝ) : ℝ := by
  classical exact if x ∈ c.resonatorDomain then m.γ else 0

/-- Unfolding lemma for `gammaCoeff`. -/
theorem gammaCoeff_def {N : ℕ} (c : SubwavelengthChain N) (m : SubwavelengthMedium) :
    m.gammaCoeff c = fun x ↦ by classical exact if x ∈ c.resonatorDomain then m.γ else 0 := by rfl

/-- Evaluation of `gammaCoeff` inside `resonatorDomain`. -/
@[simp]
theorem gammaCoeff_of_mem {N : ℕ} (c : SubwavelengthChain N) (m : SubwavelengthMedium)
    {x : ℝ} (hx : x ∈ c.resonatorDomain) :
    m.gammaCoeff c x = m.γ := by
  classical simp [gammaCoeff, hx]

/-- Evaluation of `gammaCoeff` outside `resonatorDomain`. -/
@[simp]
theorem gammaCoeff_of_notMem {N : ℕ} (c : SubwavelengthChain N) (m : SubwavelengthMedium)
    {x : ℝ} (hx : x ∉ c.resonatorDomain) :
    m.gammaCoeff c x = 0 := by
  classical simp [gammaCoeff, hx]

/-- Piecewise-constant bulk modulus `κ(x)` equal to `m.κb` on `c.resonatorDomain` and `m.κ`
outside. -/
noncomputable def kappaCoeff {N : ℕ} (c : SubwavelengthChain N)
    (m : SubwavelengthMedium) (x : ℝ) : ℝ := by
  classical exact if x ∈ c.resonatorDomain then m.κb else m.κ

/-- Unfolding lemma for `kappaCoeff`. -/
theorem kappaCoeff_def {N : ℕ} (c : SubwavelengthChain N) (m : SubwavelengthMedium) :
    m.kappaCoeff c = fun x ↦ by classical exact if x ∈ c.resonatorDomain then m.κb else m.κ := by
  rfl

/-- Evaluation of `kappaCoeff` inside `resonatorDomain`. -/
@[simp]
theorem kappaCoeff_of_mem {N : ℕ} (c : SubwavelengthChain N) (m : SubwavelengthMedium)
    {x : ℝ} (hx : x ∈ c.resonatorDomain) :
    m.kappaCoeff c x = m.κb := by
  classical simp [kappaCoeff, hx]

/-- Evaluation of `kappaCoeff` outside `resonatorDomain`. -/
@[simp]
theorem kappaCoeff_of_notMem {N : ℕ} (c : SubwavelengthChain N) (m : SubwavelengthMedium)
    {x : ℝ} (hx : x ∉ c.resonatorDomain) :
    m.kappaCoeff c x = m.κ := by
  classical simp [kappaCoeff, hx]

/-- Piecewise-constant density `ρ(x)` equal to `m.ρb` on `c.resonatorDomain` and `m.ρ`
outside. -/
noncomputable def rhoCoeff {N : ℕ} (c : SubwavelengthChain N)
    (m : SubwavelengthMedium) (x : ℝ) : ℝ := by
  classical exact if x ∈ c.resonatorDomain then m.ρb else m.ρ

/-- Unfolding lemma for `rhoCoeff`. -/
theorem rhoCoeff_def {N : ℕ} (c : SubwavelengthChain N) (m : SubwavelengthMedium) :
    m.rhoCoeff c = fun x ↦ by classical exact if x ∈ c.resonatorDomain then m.ρb else m.ρ := by
  rfl

/-- Evaluation of `rhoCoeff` inside `resonatorDomain`. -/
@[simp]
theorem rhoCoeff_of_mem {N : ℕ} (c : SubwavelengthChain N) (m : SubwavelengthMedium)
    {x : ℝ} (hx : x ∈ c.resonatorDomain) :
    m.rhoCoeff c x = m.ρb := by
  classical simp [rhoCoeff, hx]

/-- Evaluation of `rhoCoeff` outside `resonatorDomain`. -/
@[simp]
theorem rhoCoeff_of_notMem {N : ℕ} (c : SubwavelengthChain N) (m : SubwavelengthMedium)
    {x : ℝ} (hx : x ∉ c.resonatorDomain) :
    m.rhoCoeff c x = m.ρ := by
  classical simp [rhoCoeff, hx]

end SubwavelengthMedium

end ChainAndMedium

/-! ### 2. Exterior Harmonic Basis Functions `V_j` -/

section ExteriorBasis

/-- The `j`-th exterior electrostatic basis function `V_j : ℝ → ℝ` solving `-V_j'' = 0` on
`ℝ \ D`, `V_j = δ_{ij}` on `D_i`, and `V_j = O(1)` as `|x| → ∞`. -/
noncomputable def exteriorBasis {N : ℕ} (c : SubwavelengthChain N) (j : Fin N) (x : ℝ) : ℝ :=
  min
    (if h0 : 0 < j.1 then
      min 1 (max 0 ((x - c.xR ⟨j.1 - 1, by omega⟩) / (c.xL j - c.xR ⟨j.1 - 1, by omega⟩)))
    else 1)
    (if h1 : j.1 + 1 < N then
      min 1 (max 0 ((c.xL ⟨j.1 + 1, h1⟩ - x) / (c.xL ⟨j.1 + 1, h1⟩ - c.xR j)))
    else 1)

/-- Unfolding lemma for `ODE.exteriorBasis`. -/
theorem exteriorBasis_def {N : ℕ} (c : SubwavelengthChain N) (j : Fin N) :
    exteriorBasis c j = fun x ↦
      min
        (if h0 : 0 < j.1 then
          min 1 (max 0 ((x - c.xR ⟨j.1 - 1, by omega⟩) / (c.xL j - c.xR ⟨j.1 - 1, by omega⟩)))
        else 1)
        (if h1 : j.1 + 1 < N then
          min 1 (max 0 ((c.xL ⟨j.1 + 1, h1⟩ - x) / (c.xL ⟨j.1 + 1, h1⟩ - c.xR j)))
        else 1) := by rfl

private lemma exteriorBasis_apply_eq {N : ℕ} (c : SubwavelengthChain N) (j : Fin N) (x : ℝ) :
    exteriorBasis c j x =
      min
        (if h0 : 0 < j.1 then
          min 1 (max 0 ((x - c.xR ⟨j.1 - 1, by omega⟩) / (c.xL j - c.xR ⟨j.1 - 1, by omega⟩)))
        else 1)
        (if h1 : j.1 + 1 < N then
          min 1 (max 0 ((c.xL ⟨j.1 + 1, h1⟩ - x) / (c.xL ⟨j.1 + 1, h1⟩ - c.xR j)))
        else 1) := by rfl

/-- Piecewise derivative `V_j'` of `ODE.exteriorBasis c j` on the exterior open intervals. -/
noncomputable def exteriorBasisDeriv {N : ℕ} (c : SubwavelengthChain N) (j : Fin N) (x : ℝ) :
    ℝ :=
  if h0 : 0 < j.1 ∧ c.xR ⟨j.1 - 1, by omega⟩ < x ∧ x < c.xL j then
    1 / (c.xL j - c.xR ⟨j.1 - 1, by omega⟩)
  else if h1 : ∃ h1lt : j.1 + 1 < N, c.xR j < x ∧ x < c.xL ⟨j.1 + 1, h1lt⟩ then
    -(1 / (c.xL ⟨j.1 + 1, h1.1⟩ - c.xR j))
  else 0

/-- Unfolding lemma for `ODE.exteriorBasisDeriv`. -/
theorem exteriorBasisDeriv_def {N : ℕ} (c : SubwavelengthChain N) (j : Fin N) :
    exteriorBasisDeriv c j = fun x ↦
      if h0 : 0 < j.1 ∧ c.xR ⟨j.1 - 1, by omega⟩ < x ∧ x < c.xL j then
        1 / (c.xL j - c.xR ⟨j.1 - 1, by omega⟩)
      else if h1 : ∃ h1lt : j.1 + 1 < N, c.xR j < x ∧ x < c.xL ⟨j.1 + 1, h1lt⟩ then
        -(1 / (c.xL ⟨j.1 + 1, h1.1⟩ - c.xR j))
      else 0 := by rfl

private lemma leftRamp_bounds {N : ℕ} (c : SubwavelengthChain N) (j : Fin N) (x : ℝ) :
    let L := if h0 : 0 < j.1 then
      min 1 (max 0 ((x - c.xR ⟨j.1 - 1, by omega⟩) / (c.xL j - c.xR ⟨j.1 - 1, by omega⟩)))
      else 1
    0 ≤ L ∧ L ≤ 1 := by
  dsimp only
  split_ifs
  · exact ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩
  · exact ⟨zero_le_one, le_rfl⟩

private lemma rightRamp_bounds {N : ℕ} (c : SubwavelengthChain N) (j : Fin N) (x : ℝ) :
    let R := if h1 : j.1 + 1 < N then
      min 1 (max 0 ((c.xL ⟨j.1 + 1, h1⟩ - x) / (c.xL ⟨j.1 + 1, h1⟩ - c.xR j)))
      else 1
    0 ≤ R ∧ R ≤ 1 := by
  dsimp only
  split_ifs
  · exact ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩
  · exact ⟨zero_le_one, le_rfl⟩

/-- Continuity of `ODE.exteriorBasis c j` on all of `ℝ`. -/
theorem continuous_exteriorBasis {N : ℕ} (c : SubwavelengthChain N) (j : Fin N) :
    Continuous (exteriorBasis c j) := by
  rw [exteriorBasis_def]
  refine Continuous.min ?_ ?_ <;> split_ifs <;> fun_prop

/-- Pointwise bounds `0 ≤ exteriorBasis c j x ≤ 1`. -/
theorem exteriorBasis_nonneg_and_le_one {N : ℕ} (c : SubwavelengthChain N) (j : Fin N)
    (x : ℝ) :
    0 ≤ exteriorBasis c j x ∧ exteriorBasis c j x ≤ 1 := by
  rw [exteriorBasis_apply_eq]
  have hL := leftRamp_bounds c j x
  have hR := rightRamp_bounds c j x
  exact ⟨le_min hL.1 hR.1, (min_le_left _ _).trans hL.2⟩

/-- Uniform bound `|exteriorBasis c j x| ≤ 1` (`V_j = O(1)` as `|x| → ∞`). -/
theorem abs_exteriorBasis_le_one {N : ℕ} (c : SubwavelengthChain N) (j : Fin N) (x : ℝ) :
    |exteriorBasis c j x| ≤ 1 := by
  have hb := exteriorBasis_nonneg_and_le_one c j x
  rw [abs_of_nonneg hb.1]
  exact hb.2

private lemma rightRamp_eq_one_of_le_xR {N : ℕ} (c : SubwavelengthChain N) (j : Fin N)
    {x : ℝ} (hx : x ≤ c.xR j) :
    (if h1 : j.1 + 1 < N then
      min 1 (max 0 ((c.xL ⟨j.1 + 1, h1⟩ - x) / (c.xL ⟨j.1 + 1, h1⟩ - c.xR j)))
    else 1) = 1 := by
  split_ifs with h1
  · have hden : 0 < c.xL ⟨j.1 + 1, h1⟩ - c.xR j := sub_pos.mpr (c.gap_lt ⟨j.1, by omega⟩)
    exact min_eq_left (le_max_of_le_right ((le_div_iff₀ hden).mpr (by linarith)))
  · rfl

private lemma leftRamp_eq_one_of_xL_le {N : ℕ} (c : SubwavelengthChain N) (j : Fin N)
    {x : ℝ} (hx : c.xL j ≤ x) :
    (if h0 : 0 < j.1 then
      min 1 (max 0 ((x - c.xR ⟨j.1 - 1, by omega⟩) / (c.xL j - c.xR ⟨j.1 - 1, by omega⟩)))
    else 1) = 1 := by
  split_ifs with h0
  · have hden : 0 < c.xL j - c.xR ⟨j.1 - 1, by omega⟩ :=
      sub_pos.mpr (c.xR_lt_xL_of_lt (show (⟨j.1 - 1, by omega⟩ : Fin N) < j from by
        change j.1 - 1 < j.1; omega))
    exact min_eq_left (le_max_of_le_right ((le_div_iff₀ hden).mpr (by linarith)))
  · rfl

private lemma rightRamp_eq_zero_of_next_le {N : ℕ} (c : SubwavelengthChain N) (j : Fin N)
    (hj : j.1 + 1 < N) {x : ℝ} (hx : c.xL ⟨j.1 + 1, hj⟩ ≤ x) :
    (if h1 : j.1 + 1 < N then
      min 1 (max 0 ((c.xL ⟨j.1 + 1, h1⟩ - x) / (c.xL ⟨j.1 + 1, h1⟩ - c.xR j)))
    else 1) = 0 := by
  simp only [hj, ↓reduceDIte]
  have hden : 0 < c.xL ⟨j.1 + 1, hj⟩ - c.xR j := sub_pos.mpr (c.gap_lt ⟨j.1, by omega⟩)
  have hle : (c.xL ⟨j.1 + 1, hj⟩ - x) / (c.xL ⟨j.1 + 1, hj⟩ - c.xR j) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) (le_of_lt hden)
  rw [max_eq_left hle, min_eq_right zero_le_one]

private lemma leftRamp_eq_zero_of_le_prev {N : ℕ} (c : SubwavelengthChain N) (j : Fin N)
    (hj : 0 < j.1) {x : ℝ} (hx : x ≤ c.xR ⟨j.1 - 1, by omega⟩) :
    (if h0 : 0 < j.1 then
      min 1 (max 0 ((x - c.xR ⟨j.1 - 1, by omega⟩) / (c.xL j - c.xR ⟨j.1 - 1, by omega⟩)))
    else 1) = 0 := by
  simp only [hj, ↓reduceDIte]
  have hden : 0 < c.xL j - c.xR ⟨j.1 - 1, by omega⟩ :=
    sub_pos.mpr (c.xR_lt_xL_of_lt (show (⟨j.1 - 1, by omega⟩ : Fin N) < j from by
      change j.1 - 1 < j.1; omega))
  have hle : (x - c.xR ⟨j.1 - 1, by omega⟩) / (c.xL j - c.xR ⟨j.1 - 1, by omega⟩) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) (le_of_lt hden)
  rw [max_eq_left hle, min_eq_right zero_le_one]

/-- Evaluation of `ODE.exteriorBasis c j` on each closed resonator `[c.xL i, c.xR i]`:
`V_j(x) = δ_{ij}`. -/
theorem exteriorBasis_apply_mem_Icc {N : ℕ} (c : SubwavelengthChain N) (i j : Fin N)
    {x : ℝ} (hx : x ∈ Set.Icc (c.xL i) (c.xR i)) :
    exteriorBasis c j x = if i = j then 1 else 0 := by
  rw [exteriorBasis_apply_eq]
  have hL := leftRamp_bounds c j x
  have hR := rightRamp_bounds c j x
  rcases lt_trichotomy i j with hij | rfl | hij
  · have hj0 : 0 < j.1 := by have : i.1 < j.1 := hij; omega
    have hxp : x ≤ c.xR ⟨j.1 - 1, by omega⟩ :=
      hx.2.trans (c.xR_le_xR_of_le (show i ≤ ⟨j.1 - 1, by omega⟩ from by
        change i.1 ≤ j.1 - 1; have : i.1 < j.1 := hij; omega))
    simp only [ne_of_lt hij, ↓reduceIte]
    rw [leftRamp_eq_zero_of_le_prev c j hj0 hxp]
    exact min_eq_left hR.1
  · simp only [↓reduceIte]
    rw [leftRamp_eq_one_of_xL_le c i hx.1, rightRamp_eq_one_of_le_xR c i hx.2, min_self]
  · have hj1 : j.1 + 1 < N := by have : j.1 < i.1 := hij; omega
    have hxq : c.xL ⟨j.1 + 1, hj1⟩ ≤ x :=
      (c.xL_le_xL_of_le (show (⟨j.1 + 1, hj1⟩ : Fin N) ≤ i from by
        change j.1 + 1 ≤ i.1; have : j.1 < i.1 := hij; omega)).trans hx.1
    simp only [ne_of_gt hij, ↓reduceIte]
    rw [rightRamp_eq_zero_of_next_le c j hj1 hxq]
    exact min_eq_right hL.1

/-- Evaluation of `ODE.exteriorBasis` on the left exterior half-line `x ≤ xL 0`. -/
@[simp]
theorem exteriorBasis_apply_le_first {N : ℕ} (c : SubwavelengthChain N) (hN : 0 < N)
    (j : Fin N) {x : ℝ} (hx : x ≤ c.xL ⟨0, hN⟩) :
    exteriorBasis c j x = if j.1 = 0 then 1 else 0 := by
  rw [exteriorBasis_apply_eq]
  have hL := leftRamp_bounds c j x
  have hle : x ≤ c.xR j :=
    hx.trans (le_of_lt (c.xL_lt_xR_of_le (show (⟨0, hN⟩ : Fin N) ≤ j from Nat.zero_le _)))
  rw [rightRamp_eq_one_of_le_xR c j hle, min_eq_left hL.2]
  by_cases hj0 : j.1 = 0
  · simp [hj0]
  · have hjpos : 0 < j.1 := Nat.pos_of_ne_zero hj0
    have hxp : x ≤ c.xR ⟨j.1 - 1, by omega⟩ :=
      hx.trans (le_of_lt (c.xL_lt_xR_of_le (show (⟨0, hN⟩ : Fin N) ≤ ⟨j.1 - 1, by omega⟩ from
        Nat.zero_le _)))
    simp only [hj0, ↓reduceIte]
    exact leftRamp_eq_zero_of_le_prev c j hjpos hxp

/-- Evaluation of `ODE.exteriorBasis` on the right exterior half-line `x ≥ xR (N - 1)`. -/
@[simp]
theorem exteriorBasis_apply_last_le {N : ℕ} (c : SubwavelengthChain N) (hN : 0 < N)
    (j : Fin N) {x : ℝ} (hx : c.xR ⟨N - 1, by omega⟩ ≤ x) :
    exteriorBasis c j x = if j.1 + 1 = N then 1 else 0 := by
  rw [exteriorBasis_apply_eq]
  have hR := rightRamp_bounds c j x
  have hge : c.xL j ≤ x :=
    (le_of_lt (c.xL_lt_xR_of_le (show j ≤ ⟨N - 1, by omega⟩ from by
      change j.1 ≤ N - 1; omega))).trans hx
  rw [leftRamp_eq_one_of_xL_le c j hge, min_eq_right hR.2]
  by_cases hjN : j.1 + 1 = N
  · simp [hjN]
  · have hj1 : j.1 + 1 < N := by omega
    have hxq : c.xL ⟨j.1 + 1, hj1⟩ ≤ x :=
      (le_of_lt (c.xL_lt_xR_of_le (show (⟨j.1 + 1, hj1⟩ : Fin N) ≤ ⟨N - 1, by omega⟩ from by
        change j.1 + 1 ≤ N - 1; omega))).trans hx
    simp only [hjN, ↓reduceIte]
    exact rightRamp_eq_zero_of_next_le c j hj1 hxq

/-- Evaluation of `ODE.exteriorBasis c j` on an interior gap `[c.xR i, c.xL (i + 1)]`. -/
theorem exteriorBasis_apply_mem_gap {N : ℕ} (c : SubwavelengthChain N)
    (i : Fin (N - 1)) (j : Fin N) {x : ℝ}
    (hx : x ∈ Set.Icc (c.xR ⟨i.1, by omega⟩) (c.xL ⟨i.1 + 1, by omega⟩)) :
    exteriorBasis c j x =
      if j.1 = i.1 + 1 then (x - c.xR ⟨i.1, by omega⟩) / c.spacing i
      else if j.1 = i.1 then (c.xL ⟨i.1 + 1, by omega⟩ - x) / c.spacing i
      else 0 := by
  rw [exteriorBasis_apply_eq, SubwavelengthChain.spacing_def]
  have hgap : 0 < c.xL ⟨i.1 + 1, by omega⟩ - c.xR ⟨i.1, by omega⟩ := sub_pos.mpr (c.gap_lt i)
  have hL := leftRamp_bounds c j x
  have hR := rightRamp_bounds c j x
  by_cases hji1 : j.1 = i.1 + 1
  · have hj_eq : j = ⟨i.1 + 1, by omega⟩ := Fin.ext hji1
    have hle : x ≤ c.xR j := hx.2.trans (le_of_lt (by rw [hj_eq]; exact c.lt_bounds _))
    rw [rightRamp_eq_one_of_le_xR c j hle, min_eq_left hL.2]
    have hL1 : c.xL j = c.xL ⟨i.1 + 1, by omega⟩ := congrArg c.xL hj_eq
    have hj0 : 0 < j.1 := by omega
    have hR1 : c.xR ⟨j.1 - 1, by omega⟩ = c.xR ⟨i.1, by omega⟩ :=
      congrArg c.xR (Fin.ext (by dsimp; omega))
    simp only [hj0, ↓reduceDIte]
    rw [hL1, hR1]
    simp only [hji1, ↓reduceIte]
    have hlo : 0 ≤ (x - c.xR ⟨i.1, by omega⟩) /
        (c.xL ⟨i.1 + 1, by omega⟩ - c.xR ⟨i.1, by omega⟩) :=
      div_nonneg (sub_nonneg.mpr hx.1) (le_of_lt hgap)
    have hhi : (x - c.xR ⟨i.1, by omega⟩) /
        (c.xL ⟨i.1 + 1, by omega⟩ - c.xR ⟨i.1, by omega⟩) ≤ 1 := by
      rw [div_le_one hgap]; linarith [hx.2]
    rw [max_eq_right hlo, min_eq_right hhi]
  · simp only [hji1, ↓reduceIte]
    by_cases hji0 : j.1 = i.1
    · have hj_eq : j = ⟨i.1, by omega⟩ := Fin.ext hji0
      have hge : c.xL j ≤ x := (le_of_lt (by rw [hj_eq]; exact c.lt_bounds _)).trans hx.1
      rw [leftRamp_eq_one_of_xL_le c j hge, min_eq_right hR.2]
      have hR1 : c.xR j = c.xR ⟨i.1, by omega⟩ := congrArg c.xR hj_eq
      have hj1 : j.1 + 1 < N := by omega
      have hL1 : c.xL ⟨j.1 + 1, hj1⟩ = c.xL ⟨i.1 + 1, by omega⟩ :=
        congrArg c.xL (Fin.ext (by dsimp; omega))
      simp only [hj1, ↓reduceDIte]
      rw [hR1, hL1]
      simp only [hji0, ↓reduceIte]
      have hlo : 0 ≤ (c.xL ⟨i.1 + 1, by omega⟩ - x) /
          (c.xL ⟨i.1 + 1, by omega⟩ - c.xR ⟨i.1, by omega⟩) :=
        div_nonneg (sub_nonneg.mpr hx.2) (le_of_lt hgap)
      have hhi : (c.xL ⟨i.1 + 1, by omega⟩ - x) /
          (c.xL ⟨i.1 + 1, by omega⟩ - c.xR ⟨i.1, by omega⟩) ≤ 1 := by
        rw [div_le_one hgap]; linarith [hx.1]
      rw [max_eq_right hlo, min_eq_right hhi]
    · simp only [hji0, ↓reduceIte]
      rcases lt_or_gt_of_ne hji0 with hlt | hgt
      · have hj1 : j.1 + 1 < N := by omega
        have hxq : c.xL ⟨j.1 + 1, hj1⟩ ≤ x :=
          (le_of_lt (c.xL_lt_xR_of_le (show (⟨j.1 + 1, hj1⟩ : Fin N) ≤ ⟨i.1, by omega⟩ from by
            change j.1 + 1 ≤ i.1; omega))).trans hx.1
        rw [rightRamp_eq_zero_of_next_le c j hj1 hxq]
        exact min_eq_right hL.1
      · have hj0 : 0 < j.1 := by omega
        have hxp : x ≤ c.xR ⟨j.1 - 1, by omega⟩ :=
          hx.2.trans (le_of_lt (c.xL_lt_xR_of_le (show (⟨i.1 + 1, by omega⟩ : Fin N) ≤
            ⟨j.1 - 1, by omega⟩ from by change i.1 + 1 ≤ j.1 - 1; omega)))
        rw [leftRamp_eq_zero_of_le_prev c j hj0 hxp]
        exact min_eq_left hR.1

private lemma exteriorBasis_x_partition {N : ℕ} (c : SubwavelengthChain N) (hN : 0 < N) (x : ℝ)
    (hx0 : ¬ x ≤ c.xL ⟨0, hN⟩) (hxN : ¬ c.xR ⟨N - 1, by omega⟩ ≤ x) :
    (∃ i : Fin N, x ∈ Set.Icc (c.xL i) (c.xR i)) ∨
      (∃ g : Fin (N - 1), x ∈ Set.Icc (c.xR ⟨g.1, by omega⟩) (c.xL ⟨g.1 + 1, by omega⟩)) := by
  classical
  let S : Finset (Fin N) := Finset.univ.filter fun k : Fin N ↦ c.xL k ≤ x
  have hSne : S.Nonempty :=
    ⟨⟨0, hN⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_not_ge hx0⟩⟩
  let k := S.max' hSne
  have hk_le : c.xL k ≤ x := (Finset.mem_filter.mp (S.max'_mem hSne)).2
  by_cases hkxR : x ≤ c.xR k
  · exact Or.inl ⟨k, hk_le, hkxR⟩
  · have hk_lt_N : k.1 + 1 < N := by
      have hk2 : k.1 < N := k.2
      by_contra hge
      have hkeq : k = ⟨N - 1, by omega⟩ := Fin.ext (show k.1 = N - 1 by omega)
      rw [hkeq] at hkxR
      exact hxN (le_of_not_ge hkxR)
    have hnot_mem : (⟨k.1 + 1, hk_lt_N⟩ : Fin N) ∉ S := fun hm ↦
      absurd (Finset.le_max' S _ hm) (by change ¬ k.1 + 1 ≤ k.1; omega)
    have hx_lt_next : x < c.xL ⟨k.1 + 1, hk_lt_N⟩ := by
      simpa [S] using hnot_mem
    exact Or.inr ⟨⟨k.1, by omega⟩, le_of_not_ge hkxR, le_of_lt hx_lt_next⟩

/-- Partition of unity `∑ j, V_j(x) = 1` for all `x ∈ ℝ` when `0 < N`. -/
theorem sum_exteriorBasis_eq_one {N : ℕ} (c : SubwavelengthChain N) (hN : 0 < N) (x : ℝ) :
    ∑ j : Fin N, exteriorBasis c j x = 1 := by
  by_cases hx0 : x ≤ c.xL ⟨0, hN⟩
  · simp_rw [exteriorBasis_apply_le_first c hN _ hx0]
    rw [Finset.sum_eq_single ⟨0, hN⟩]
    · simp
    · intro j _ hj; simp [Fin.ext_iff] at hj; simp [hj]
    · intro h; exact absurd (Finset.mem_univ _) h
  · by_cases hxN : c.xR ⟨N - 1, by omega⟩ ≤ x
    · simp_rw [exteriorBasis_apply_last_le c hN _ hxN]
      rw [Finset.sum_eq_single ⟨N - 1, by omega⟩]
      · simp [show N - 1 + 1 = N by omega]
      · intro j _ hj
        have hne : j.1 + 1 ≠ N := fun h ↦ hj (Fin.ext (by dsimp; omega))
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rcases exteriorBasis_x_partition c hN x hx0 hxN with ⟨i, hres⟩ | ⟨g, hgap⟩
      · simp [exteriorBasis_apply_mem_Icc c i _ hres]
      · simp_rw [exteriorBasis_apply_mem_gap c g _ hgap]
        let g1 : Fin N := ⟨g.1 + 1, by omega⟩
        let g0 : Fin N := ⟨g.1, by omega⟩
        have hne : g0 ≠ g1 := Fin.ne_of_val_ne (by dsimp [g0, g1]; omega)
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ g1),
          Finset.sum_eq_single_of_mem g0 (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩)]
        · have hpos := ne_of_gt (c.spacing_pos g)
          simp only [g0, g1, ↓reduceIte, show g.1 ≠ g.1 + 1 by omega]
          rw [SubwavelengthChain.spacing_def] at hpos ⊢
          field_simp [hpos]; ring
        · intro j hjmem hjne
          have hj1 : j.1 ≠ g.1 + 1 := fun h ↦
            (Finset.mem_erase.mp hjmem).1 (Fin.ext (by dsimp [g1]; omega))
          have hj0 : j.1 ≠ g.1 := fun h ↦ hjne (Fin.ext (by dsimp [g0]; omega))
          simp [hj1, hj0]

private lemma exteriorBasisDeriv_eq_of_Iio {N : ℕ} (c : SubwavelengthChain N) (hN : 0 < N)
    (j : Fin N) {x : ℝ} (hx : x < c.xL ⟨0, hN⟩) :
    exteriorBasisDeriv c j x = 0 := by
  dsimp [exteriorBasisDeriv]
  split_ifs with h0 h1
  · exfalso; linarith [c.xL_lt_xR_of_le (show (⟨0, hN⟩ : Fin N) ≤ ⟨j.1 - 1, by omega⟩ from
      Nat.zero_le _), h0.2.1]
  · exfalso; linarith [c.xL_lt_xR_of_le (show (⟨0, hN⟩ : Fin N) ≤ j from Nat.zero_le _), h1.2.1]
  · rfl

private lemma exteriorBasisDeriv_eq_of_Ioi {N : ℕ} (c : SubwavelengthChain N) (hN : 0 < N)
    (j : Fin N) {x : ℝ} (hx : c.xR ⟨N - 1, by omega⟩ < x) :
    exteriorBasisDeriv c j x = 0 := by
  dsimp [exteriorBasisDeriv]
  split_ifs with h0 h1
  · exfalso
    have hle : j ≤ ⟨N - 1, by omega⟩ := by change j.1 ≤ N - 1; omega
    linarith [c.xL_lt_xR_of_le hle, h0.2.2]
  · exfalso
    have hle : (⟨j.1 + 1, h1.1⟩ : Fin N) ≤ ⟨N - 1, by omega⟩ := by
      have hj1N : j.1 + 1 < N := h1.1
      change j.1 + 1 ≤ N - 1; omega
    linarith [c.xL_lt_xR_of_le hle, h1.2.2]
  · rfl

private lemma exteriorBasisDeriv_eq_of_gap {N : ℕ} (c : SubwavelengthChain N)
    (i : Fin (N - 1)) (j : Fin N) {x : ℝ}
    (hx : x ∈ Set.Ioo (c.xR ⟨i.1, by omega⟩) (c.xL ⟨i.1 + 1, by omega⟩)) :
    exteriorBasisDeriv c j x =
      if j.1 = i.1 + 1 then 1 / c.spacing i
      else if j.1 = i.1 then -(1 / c.spacing i)
      else 0 := by
  dsimp [exteriorBasisDeriv]
  by_cases hji1 : j.1 = i.1 + 1
  · have hcond : 0 < j.1 ∧ c.xR ⟨j.1 - 1, by omega⟩ < x ∧ x < c.xL j := by
      refine ⟨by omega, ?_, ?_⟩
      · convert hx.1 using 2; exact Fin.ext (by dsimp; omega)
      · convert hx.2 using 2; exact Fin.ext hji1
    have hLval : (if h0 : 0 < j.1 ∧ c.xR ⟨j.1 - 1, by omega⟩ < x ∧ x < c.xL j then
        1 / (c.xL j - c.xR ⟨j.1 - 1, by omega⟩)
      else if h1 : ∃ h1lt : j.1 + 1 < N, c.xR j < x ∧ x < c.xL ⟨j.1 + 1, h1lt⟩ then
        -(1 / (c.xL ⟨j.1 + 1, h1.1⟩ - c.xR j))
      else 0) = 1 / (c.xL j - c.xR ⟨j.1 - 1, by omega⟩) := by
      split_ifs
      rfl
    have hR1 : c.xR ⟨j.1 - 1, by omega⟩ = c.xR ⟨i.1, by omega⟩ :=
      congrArg c.xR (Fin.ext (by dsimp; omega))
    have hL1 : c.xL j = c.xL ⟨i.1 + 1, by omega⟩ := congrArg c.xL (Fin.ext hji1)
    rw [hLval, hR1, hL1]
    simp only [hji1, ↓reduceIte, SubwavelengthChain.spacing_def]
  · have hn0 : ¬(0 < j.1 ∧ c.xR ⟨j.1 - 1, by omega⟩ < x ∧ x < c.xL j) := by
      rintro ⟨_, h1, h2⟩
      rcases lt_or_gt_of_ne hji1 with hlt | hgt
      · have hle : j ≤ ⟨i.1, by omega⟩ := by change j.1 ≤ i.1; omega
        linarith [c.xL_lt_xR_of_le hle, hx.1, h2]
      · have hle : (⟨i.1 + 1, by omega⟩ : Fin N) ≤ ⟨j.1 - 1, by omega⟩ := by
          change i.1 + 1 ≤ j.1 - 1; omega
        linarith [c.xL_lt_xR_of_le hle, hx.2, h1]
    simp only [hn0, ↓reduceDIte, hji1, ↓reduceIte]
    by_cases hji0 : j.1 = i.1
    · have hjlt : j.1 + 1 < N := by omega
      have hcond : ∃ h1lt : j.1 + 1 < N, c.xR j < x ∧ x < c.xL ⟨j.1 + 1, h1lt⟩ := by
        refine ⟨hjlt, ?_, ?_⟩
        · convert hx.1 using 2; exact Fin.ext hji0
        · convert hx.2 using 2; exact Fin.ext (by dsimp; omega)
      have hR1 : c.xR j = c.xR ⟨i.1, by omega⟩ := congrArg c.xR (Fin.ext hji0)
      have hL1 : ∀ hp : j.1 + 1 < N, c.xL ⟨j.1 + 1, hp⟩ = c.xL ⟨i.1 + 1, by omega⟩ := fun _ ↦
        congrArg c.xL (Fin.ext (by dsimp; omega))
      have hLval : (if h1 : ∃ h1lt : j.1 + 1 < N, c.xR j < x ∧ x < c.xL ⟨j.1 + 1, h1lt⟩ then
          -(1 / (c.xL ⟨j.1 + 1, h1.1⟩ - c.xR j))
        else 0) = -(1 / (c.xL ⟨i.1 + 1, by omega⟩ - c.xR ⟨i.1, by omega⟩)) := by
        split_ifs
        rw [hR1, hL1]
      rw [hLval]
      simp only [hji0, ↓reduceIte, SubwavelengthChain.spacing_def]
    · have hn1 : ¬∃ h1lt : j.1 + 1 < N, c.xR j < x ∧ x < c.xL ⟨j.1 + 1, h1lt⟩ := by
        rintro ⟨hjlt, h1, h2⟩
        rcases lt_or_gt_of_ne hji0 with hlt | hgt
        · have hle : (⟨j.1 + 1, hjlt⟩ : Fin N) ≤ ⟨i.1, by omega⟩ := by
            change j.1 + 1 ≤ i.1; omega
          linarith [c.xL_lt_xR_of_le hle, hx.1, h2]
        · have hle : (⟨i.1 + 1, by omega⟩ : Fin N) ≤ j := by
            change i.1 + 1 ≤ j.1; omega
          linarith [c.xL_lt_xR_of_le hle, hx.2, h1]
      simp only [hn1, ↓reduceDIte, hji0, ↓reduceIte]

/-- On the left exterior half-line `(-∞, xL 0)`, `(exteriorBasis c j, exteriorBasisDeriv c j)`
solves the zero-potential Sturm–Liouville equation `(1 · V')' + 0 · V = 0`. -/
theorem isSturmLiouvilleSolOn_exteriorBasis_Iio {N : ℕ} (c : SubwavelengthChain N)
    (hN : 0 < N) (j : Fin N) :
    IsSturmLiouvilleSolOn (fun _ ↦ 1) (fun _ ↦ 0)
      (exteriorBasis c j) (exteriorBasisDeriv c j) (Set.Iio (c.xL ⟨0, hN⟩)) := by
  rw [isSturmLiouvilleSolOn_iff]
  intro t ht
  refine ⟨zero_lt_one, ?_, ?_⟩
  · rw [exteriorBasisDeriv_eq_of_Iio c hN j ht, div_one]
    have heq : ∀ᶠ x in 𝓝 t, exteriorBasis c j x = if j.1 = 0 then 1 else 0 :=
      (isOpen_Iio.eventually_mem ht).mono fun x hx ↦
        exteriorBasis_apply_le_first c hN j (le_of_lt hx)
    exact (hasDerivWithinAt_const t _ _).congr_of_eventuallyEq
      (heq.filter_mono nhdsWithin_le_nhds) (exteriorBasis_apply_le_first c hN j (le_of_lt ht))
  · simp only [zero_mul, neg_zero]
    have heq : ∀ᶠ x in 𝓝 t, exteriorBasisDeriv c j x = 0 :=
      (isOpen_Iio.eventually_mem ht).mono fun x hx ↦ exteriorBasisDeriv_eq_of_Iio c hN j hx
    exact (hasDerivWithinAt_const t _ (0 : ℝ)).congr_of_eventuallyEq
      (heq.filter_mono nhdsWithin_le_nhds) (exteriorBasisDeriv_eq_of_Iio c hN j ht)

/-- On the right exterior half-line `(xR (N - 1), +∞)`,
`(exteriorBasis c j, exteriorBasisDeriv c j)` solves `(1 · V')' + 0 · V = 0`. -/
theorem isSturmLiouvilleSolOn_exteriorBasis_Ioi {N : ℕ} (c : SubwavelengthChain N)
    (hN : 0 < N) (j : Fin N) :
    IsSturmLiouvilleSolOn (fun _ ↦ 1) (fun _ ↦ 0)
      (exteriorBasis c j) (exteriorBasisDeriv c j) (Set.Ioi (c.xR ⟨N - 1, by omega⟩)) := by
  rw [isSturmLiouvilleSolOn_iff]
  intro t ht
  refine ⟨zero_lt_one, ?_, ?_⟩
  · rw [exteriorBasisDeriv_eq_of_Ioi c hN j ht, div_one]
    have heq : ∀ᶠ x in 𝓝 t, exteriorBasis c j x = if j.1 + 1 = N then 1 else 0 :=
      (isOpen_Ioi.eventually_mem ht).mono fun x hx ↦
        exteriorBasis_apply_last_le c hN j (le_of_lt hx)
    exact (hasDerivWithinAt_const t _ _).congr_of_eventuallyEq
      (heq.filter_mono nhdsWithin_le_nhds) (exteriorBasis_apply_last_le c hN j (le_of_lt ht))
  · simp only [zero_mul, neg_zero]
    have heq : ∀ᶠ x in 𝓝 t, exteriorBasisDeriv c j x = 0 :=
      (isOpen_Ioi.eventually_mem ht).mono fun x hx ↦ exteriorBasisDeriv_eq_of_Ioi c hN j hx
    exact (hasDerivWithinAt_const t _ (0 : ℝ)).congr_of_eventuallyEq
      (heq.filter_mono nhdsWithin_le_nhds) (exteriorBasisDeriv_eq_of_Ioi c hN j ht)

/-- On each open gap `(xR i, xL (i + 1))`, `(exteriorBasis c j, exteriorBasisDeriv c j)` solves
`(1 · V')' + 0 · V = 0`. -/
theorem isSturmLiouvilleSolOn_exteriorBasis_gap {N : ℕ} (c : SubwavelengthChain N)
    (i : Fin (N - 1)) (j : Fin N) :
    IsSturmLiouvilleSolOn (fun _ ↦ 1) (fun _ ↦ 0)
      (exteriorBasis c j) (exteriorBasisDeriv c j)
      (Set.Ioo (c.xR ⟨i.1, by omega⟩) (c.xL ⟨i.1 + 1, by omega⟩)) := by
  rw [isSturmLiouvilleSolOn_iff]
  intro t ht
  refine ⟨zero_lt_one, ?_, ?_⟩
  · rw [div_one, exteriorBasisDeriv_eq_of_gap c i j ht]
    by_cases hji1 : j.1 = i.1 + 1
    · simp only [hji1, ↓reduceIte]
      have hd : HasDerivAt (fun x : ℝ ↦ (x - c.xR ⟨i.1, by omega⟩) / c.spacing i)
          (1 / c.spacing i) t := by
        simpa using ((hasDerivAt_id t).sub_const _).div_const (c.spacing i)
      have heq : ∀ᶠ x in 𝓝 t, exteriorBasis c j x =
          (x - c.xR ⟨i.1, by omega⟩) / c.spacing i :=
        (isOpen_Ioo.eventually_mem ht).mono fun x hx ↦ by
          rw [exteriorBasis_apply_mem_gap c i j ⟨le_of_lt hx.1, le_of_lt hx.2⟩]
          simp [hji1]
      exact hd.hasDerivWithinAt.congr_of_eventuallyEq (heq.filter_mono nhdsWithin_le_nhds)
        (by rw [exteriorBasis_apply_mem_gap c i j ⟨le_of_lt ht.1, le_of_lt ht.2⟩]; simp [hji1])
    · by_cases hji0 : j.1 = i.1
      · simp only [hji1, ↓reduceIte]
        simp only [hji0, ↓reduceIte]
        have hd : HasDerivAt (fun x : ℝ ↦ (c.xL ⟨i.1 + 1, by omega⟩ - x) / c.spacing i)
            (-(1 / c.spacing i)) t := by
          have h := ((hasDerivAt_const t (c.xL ⟨i.1 + 1, by omega⟩)).sub
            (hasDerivAt_id t)).div_const (c.spacing i)
          simpa [neg_div, one_div] using h
        have heq : ∀ᶠ x in 𝓝 t, exteriorBasis c j x =
            (c.xL ⟨i.1 + 1, by omega⟩ - x) / c.spacing i :=
          (isOpen_Ioo.eventually_mem ht).mono fun x hx ↦ by
            rw [exteriorBasis_apply_mem_gap c i j ⟨le_of_lt hx.1, le_of_lt hx.2⟩]
            simp [hji0]
        exact hd.hasDerivWithinAt.congr_of_eventuallyEq (heq.filter_mono nhdsWithin_le_nhds)
          (by rw [exteriorBasis_apply_mem_gap c i j ⟨le_of_lt ht.1, le_of_lt ht.2⟩]; simp [hji0])
      · simp only [hji1, hji0, ↓reduceIte]
        have heq : ∀ᶠ x in 𝓝 t, exteriorBasis c j x = 0 :=
          (isOpen_Ioo.eventually_mem ht).mono fun x hx ↦ by
            rw [exteriorBasis_apply_mem_gap c i j ⟨le_of_lt hx.1, le_of_lt hx.2⟩]
            simp [hji1, hji0]
        exact (hasDerivWithinAt_const t _ (0 : ℝ)).congr_of_eventuallyEq
          (heq.filter_mono nhdsWithin_le_nhds)
          (by rw [exteriorBasis_apply_mem_gap c i j ⟨le_of_lt ht.1, le_of_lt ht.2⟩]
              simp [hji1, hji0])
  · simp only [zero_mul, neg_zero]
    have heq : ∀ᶠ x in 𝓝 t, exteriorBasisDeriv c j x =
        if j.1 = i.1 + 1 then 1 / c.spacing i
        else if j.1 = i.1 then -(1 / c.spacing i)
        else 0 :=
      (isOpen_Ioo.eventually_mem ht).mono fun x hx ↦ exteriorBasisDeriv_eq_of_gap c i j hx
    exact (hasDerivWithinAt_const t _ _).congr_of_eventuallyEq
      (heq.filter_mono nhdsWithin_le_nhds) (exteriorBasisDeriv_eq_of_gap c i j ht)

private lemma open_convex_hasDerivWithinAt_zero_const {S : Set ℝ} (hS : IsOpen S)
    (hconv : Convex ℝ S) {f : ℝ → ℝ} (hf : ∀ t ∈ S, HasDerivWithinAt f 0 S t)
    {s t : ℝ} (hs : s ∈ S) (ht : t ∈ S) : f s = f t := by
  have hsub : ∀ a b : ℝ, a < b → a ∈ S → b ∈ S → f a = f b := by
    intro a b hab ha hb
    have hIcc : Set.Icc a b ⊆ S := hconv.ordConnected.out ha hb
    have hcont_f : ContinuousOn f (Set.Icc a b) := fun x hx ↦
      (hf x (hIcc hx)).continuousWithinAt.mono hIcc
    have hderiv_f : ∀ x ∈ Set.Ioo a b, HasDerivAt f 0 x := fun x hx ↦
      (hf x (hIcc (Set.Ioo_subset_Icc_self hx))).hasDerivAt
        (hS.mem_nhds (hIcc (Set.Ioo_subset_Icc_self hx)))
    obtain ⟨_, _, hslope⟩ := exists_hasDerivAt_eq_slope f 0 hab hcont_f hderiv_f
    have hdiv : (f b - f a) / (b - a) = 0 := hslope.symm
    rw [div_eq_zero_iff] at hdiv
    linarith [hdiv.resolve_right (sub_ne_zero.mpr (ne_of_gt hab))]
  rcases lt_trichotomy s t with hst | rfl | hts
  · exact hsub s t hst hs ht
  · rfl
  · exact (hsub t s hts ht hs).symm

private lemma slope_eq_of_hasDerivAt_const {V : ℝ → ℝ} (hcont : Continuous V)
    {a b m : ℝ} (hab : a < b) (hd : ∀ t ∈ Set.Ioo a b, HasDerivAt V m t) :
    V b - V a = m * (b - a) := by
  obtain ⟨_, _, hslope⟩ := exists_hasDerivAt_eq_slope V (fun _ ↦ m) hab hcont.continuousOn hd
  exact (div_eq_iff (sub_ne_zero.mpr (ne_of_gt hab))).mp hslope.symm

/-- Uniqueness of the exterior harmonic basis function `V_j`: any continuous bounded function `V`
taking value `δ_{ij}` on each resonator `(xL i, xR i)` and solving `-V'' = 0`
(`IsSturmLiouvilleSolOn` with `p ≡ 1, q ≡ 0`) on the exterior gaps and outer half-lines coincides
with `ODE.exteriorBasis c j`. -/
theorem exteriorBasis_unique {N : ℕ} (c : SubwavelengthChain N) (hN : 0 < N) (j : Fin N)
    {V V₁ : ℝ → ℝ} (hcont : Continuous V) (hbdd : ∃ C : ℝ, ∀ x : ℝ, |V x| ≤ C)
    (hres : ∀ i : Fin N, ∀ x ∈ c.resonatorInterval i, V x = if i = j then 1 else 0)
    (hleft : IsSturmLiouvilleSolOn (fun _ ↦ 1) (fun _ ↦ 0) V V₁ (Set.Iio (c.xL ⟨0, hN⟩)))
    (hgap : ∀ i : Fin (N - 1), IsSturmLiouvilleSolOn (fun _ ↦ 1) (fun _ ↦ 0) V V₁
      (Set.Ioo (c.xR ⟨i.1, by omega⟩) (c.xL ⟨i.1 + 1, by omega⟩)))
    (hright : IsSturmLiouvilleSolOn (fun _ ↦ 1) (fun _ ↦ 0) V V₁
      (Set.Ioi (c.xR ⟨N - 1, by omega⟩))) :
    V = exteriorBasis c j := by
  have hres_Icc : ∀ i : Fin N, ∀ x ∈ Set.Icc (c.xL i) (c.xR i),
      V x = if i = j then 1 else 0 := by
    intro i x hx
    have hcl : x ∈ closure (c.resonatorInterval i) := by
      rw [c.resonatorInterval_def, closure_Ioo (ne_of_lt (c.lt_bounds i))]; exact hx
    exact EqOn.closure (fun y hy ↦ hres i y hy) hcont continuous_const hcl
  have hleft_eq : ∀ x ≤ c.xL ⟨0, hN⟩, V x = exteriorBasis c j x := by
    intro x hx
    rw [exteriorBasis_apply_le_first c hN j hx]
    have hval0 : V (c.xL ⟨0, hN⟩) = if j.1 = 0 then 1 else 0 := by
      have h := hres_Icc ⟨0, hN⟩ (c.xL ⟨0, hN⟩) ⟨le_rfl, le_of_lt (c.lt_bounds ⟨0, hN⟩)⟩
      simpa [Fin.ext_iff, eq_comm] using h
    rcases eq_or_lt_of_le hx with rfl | hlt
    · exact hval0
    · obtain ⟨C, hC⟩ := hbdd
      have hd0 : ∀ t ∈ Set.Iio (c.xL ⟨0, hN⟩),
          HasDerivWithinAt V₁ 0 (Set.Iio (c.xL ⟨0, hN⟩)) t := fun t ht ↦ by
        simpa using hleft.hasDerivWithinAt_right ht
      let m : ℝ := V₁ x
      have hm_eq : ∀ y < c.xL ⟨0, hN⟩, V₁ y = m := fun y hy ↦
        open_convex_hasDerivWithinAt_zero_const isOpen_Iio (convex_Iio _) hd0 hy hlt
      have hderV : ∀ y < c.xL ⟨0, hN⟩, HasDerivAt V m y := fun y hy ↦ by
        have h1 := hleft.hasDerivWithinAt_left hy
        simp only [div_one, hm_eq y hy] at h1
        exact h1.hasDerivAt (isOpen_Iio.mem_nhds hy)
      have hm_zero : m = 0 := by
        by_contra hm
        let y : ℝ := x - (2 * |C| + 1) / |m|
        have hy_lt : y < x := by
          have : 0 < (2 * |C| + 1) / |m| := div_pos (by positivity) (abs_pos.mpr hm)
          dsimp [y]; linarith
        have hdiff := slope_eq_of_hasDerivAt_const hcont hy_lt fun t ht ↦ hderV t (ht.2.trans hlt)
        have hbd : |V x - V y| ≤ 2 * |C| := by
          calc |V x - V y| ≤ |V x| + |V y| := abs_sub _ _
            _ ≤ C + C := add_le_add (hC x) (hC y)
            _ ≤ 2 * |C| := by linarith [le_abs_self C]
        have hmul : |V x - V y| = |m| * (x - y) := by
          rw [hdiff, abs_mul, abs_of_pos (sub_pos.mpr hy_lt)]
        have heq_xy : x - y = (2 * |C| + 1) / |m| := by dsimp [y]; ring
        rw [hmul, heq_xy, mul_div_cancel₀ _ (abs_ne_zero.mpr hm)] at hbd
        linarith
      have hconst := slope_eq_of_hasDerivAt_const hcont hlt fun t ht ↦ hm_zero ▸ hderV t ht.2
      linarith
  have hright_eq : ∀ x ≥ c.xR ⟨N - 1, by omega⟩, V x = exteriorBasis c j x := by
    intro x hx
    rw [exteriorBasis_apply_last_le c hN j hx]
    have hvalN : V (c.xR ⟨N - 1, by omega⟩) = if j.1 + 1 = N then 1 else 0 := by
      have h := hres_Icc ⟨N - 1, by omega⟩ (c.xR ⟨N - 1, by omega⟩)
        ⟨le_of_lt (c.lt_bounds ⟨N - 1, by omega⟩), le_rfl⟩
      convert h using 1
      simp only [Fin.ext_iff]
      split_ifs with h1 h2 <;> try rfl
      · exfalso; apply h2; omega
      · exfalso; apply h1; omega
    rcases eq_or_lt_of_le hx with rfl | hgt
    · exact hvalN
    · obtain ⟨C, hC⟩ := hbdd
      have hd0 : ∀ t ∈ Set.Ioi (c.xR ⟨N - 1, by omega⟩),
          HasDerivWithinAt V₁ 0 (Set.Ioi (c.xR ⟨N - 1, by omega⟩)) t := fun t ht ↦ by
        simpa using hright.hasDerivWithinAt_right ht
      let m : ℝ := V₁ x
      have hm_eq : ∀ y > c.xR ⟨N - 1, by omega⟩, V₁ y = m := fun y hy ↦
        open_convex_hasDerivWithinAt_zero_const isOpen_Ioi (convex_Ioi _) hd0 hy hgt
      have hderV : ∀ y > c.xR ⟨N - 1, by omega⟩, HasDerivAt V m y := fun y hy ↦ by
        have h1 := hright.hasDerivWithinAt_left hy
        simp only [div_one, hm_eq y hy] at h1
        exact h1.hasDerivAt (isOpen_Ioi.mem_nhds hy)
      have hm_zero : m = 0 := by
        by_contra hm
        let y : ℝ := x + (2 * |C| + 1) / |m|
        have hx_lt_y : x < y := by
          have : 0 < (2 * |C| + 1) / |m| := div_pos (by positivity) (abs_pos.mpr hm)
          dsimp [y]; linarith
        have hdiff := slope_eq_of_hasDerivAt_const hcont hx_lt_y fun t ht ↦
          hderV t (hgt.trans ht.1)
        have hbd : |V y - V x| ≤ 2 * |C| := by
          calc |V y - V x| ≤ |V y| + |V x| := abs_sub _ _
            _ ≤ C + C := add_le_add (hC y) (hC x)
            _ ≤ 2 * |C| := by linarith [le_abs_self C]
        have hmul : |V y - V x| = |m| * (y - x) := by
          rw [hdiff, abs_mul, abs_of_pos (sub_pos.mpr hx_lt_y)]
        have heq_yx : y - x = (2 * |C| + 1) / |m| := by dsimp [y]; ring
        rw [hmul, heq_yx, mul_div_cancel₀ _ (abs_ne_zero.mpr hm)] at hbd
        linarith
      have hconst := slope_eq_of_hasDerivAt_const hcont hgt fun t ht ↦ hm_zero ▸ hderV t ht.1
      linarith
  have hgap_eq : ∀ (g : Fin (N - 1)) {x : ℝ},
      x ∈ Set.Icc (c.xR ⟨g.1, by omega⟩) (c.xL ⟨g.1 + 1, by omega⟩) →
      V x = exteriorBasis c j x := by
    intro g x hx
    have hlt_gap : c.xR ⟨g.1, by omega⟩ < c.xL ⟨g.1 + 1, by omega⟩ := c.gap_lt g
    have hL_val : V (c.xR ⟨g.1, by omega⟩) = exteriorBasis c j (c.xR ⟨g.1, by omega⟩) := by
      rw [hres_Icc ⟨g.1, by omega⟩ _ ⟨le_of_lt (c.lt_bounds _), le_rfl⟩,
        exteriorBasis_apply_mem_Icc c ⟨g.1, by omega⟩ j ⟨le_of_lt (c.lt_bounds _), le_rfl⟩]
    have hR_val : V (c.xL ⟨g.1 + 1, by omega⟩) =
        exteriorBasis c j (c.xL ⟨g.1 + 1, by omega⟩) := by
      rw [hres_Icc ⟨g.1 + 1, by omega⟩ _ ⟨le_rfl, le_of_lt (c.lt_bounds _)⟩,
        exteriorBasis_apply_mem_Icc c ⟨g.1 + 1, by omega⟩ j ⟨le_rfl, le_of_lt (c.lt_bounds _)⟩]
    rcases eq_or_lt_of_le hx.1 with rfl | h1
    · exact hL_val
    rcases eq_or_lt_of_le hx.2 with rfl | h2
    · exact hR_val
    have hd0 : ∀ t ∈ Set.Ioo (c.xR ⟨g.1, by omega⟩) (c.xL ⟨g.1 + 1, by omega⟩),
        HasDerivWithinAt V₁ 0 (Set.Ioo (c.xR ⟨g.1, by omega⟩) (c.xL ⟨g.1 + 1, by omega⟩)) t :=
      fun t ht ↦ by simpa using (hgap g).hasDerivWithinAt_right ht
    let m : ℝ := V₁ x
    have hm_eq : ∀ y ∈ Set.Ioo (c.xR ⟨g.1, by omega⟩) (c.xL ⟨g.1 + 1, by omega⟩), V₁ y = m :=
      fun y hy ↦ open_convex_hasDerivWithinAt_zero_const isOpen_Ioo (convex_Ioo _ _) hd0 hy ⟨h1, h2⟩
    have hderV : ∀ y ∈ Set.Ioo (c.xR ⟨g.1, by omega⟩) (c.xL ⟨g.1 + 1, by omega⟩),
        HasDerivAt V m y := fun y hy ↦ by
      have hy1 := (hgap g).hasDerivWithinAt_left hy
      simp only [div_one, hm_eq y hy] at hy1
      exact hy1.hasDerivAt (isOpen_Ioo.mem_nhds hy)
    have hs1 := slope_eq_of_hasDerivAt_const hcont h1 fun t ht ↦ hderV t ⟨ht.1, ht.2.trans h2⟩
    have hs2 := slope_eq_of_hasDerivAt_const hcont h2 fun t ht ↦ hderV t ⟨h1.trans ht.1, ht.2⟩
    have hm_val : m = (exteriorBasis c j (c.xL ⟨g.1 + 1, by omega⟩) -
        exteriorBasis c j (c.xR ⟨g.1, by omega⟩)) / c.spacing g := by
      have hs_full : V (c.xL ⟨g.1 + 1, by omega⟩) - V (c.xR ⟨g.1, by omega⟩) = m * c.spacing g := by
        rw [SubwavelengthChain.spacing_def]; linarith
      rw [← hL_val, ← hR_val, hs_full, mul_div_cancel_right₀ _ (ne_of_gt (c.spacing_pos g))]
    have hVx : V x = V (c.xR ⟨g.1, by omega⟩) + m * (x - c.xR ⟨g.1, by omega⟩) := by linarith
    rw [hVx, hL_val, hm_val, exteriorBasis_apply_mem_gap c g j hx,
      exteriorBasis_apply_mem_gap c g j ⟨le_rfl, le_of_lt hlt_gap⟩,
      exteriorBasis_apply_mem_gap c g j ⟨le_of_lt hlt_gap, le_rfl⟩]
    have hne : c.spacing g ≠ 0 := ne_of_gt (c.spacing_pos g)
    rw [SubwavelengthChain.spacing_def] at hne ⊢
    by_cases h11 : j.1 = g.1 + 1 <;> by_cases h10 : j.1 = g.1 <;>
      simp [h11, h10] <;> field_simp [hne]; ring
  ext x
  by_cases hx0 : x ≤ c.xL ⟨0, hN⟩
  · exact hleft_eq x hx0
  · by_cases hxN : c.xR ⟨N - 1, by omega⟩ ≤ x
    · exact hright_eq x hxN
    · rcases exteriorBasis_x_partition c hN x hx0 hxN with ⟨i, hres_x⟩ | ⟨g, hgap_x⟩
      · rw [hres_Icc i x hres_x, exteriorBasis_apply_mem_Icc c i j hres_x]
      · exact hgap_eq g hgap_x

end ExteriorBasis

/-! ### 3. Generalized Sturm–Liouville Transmission Problem -/

section TransmissionProblem

/-- A complex frequency `ω : ℂ` and continuous wave field `u : ℝ → ℂ` satisfy the generalized
Sturm–Liouville subwavelength resonator transmission problem on `c : SubwavelengthChain N` and
`m : SubwavelengthMedium` if:
1. on each interior resonator `(xL i, xR i)`, `-(ω^2 / κ_b) u - γ u' - (1 / ρ_b) u'' = 0`;
2. on every exterior gap and half-line, `-(ω^2 / κ) u - (1 / ρ) u'' = 0`;
3. `u` satisfies outgoing Sommerfeld radiation `u'(x) ± i (ω / v) u(x) = 0` on the exterior
   half-lines; and
4. flux transmission `(1 / ρ_b) u'_+ = (1 / ρ) u'_-` (and symmetrically at `xR i`) holds across
   every resonator interface. -/
def IsSubwavelengthResonance {N : ℕ} (c : SubwavelengthChain N) (m : SubwavelengthMedium)
    (ω : ℂ) (u : ℝ → ℂ) : Prop :=
  Continuous u ∧
  ∃ du : ℝ → ℂ,
    (∀ i : Fin N, ∀ x ∈ Set.Ioo (c.xL i) (c.xR i),
      HasDerivAt u (du x) x ∧
      HasDerivAt du (-((ω ^ 2 / (m.κb : ℂ)) * u x + (m.γ : ℂ) * du x) * (m.ρb : ℂ)) x) ∧
    (∀ i : Fin (N - 1), ∀ x ∈ Set.Ioo (c.xR ⟨i.1, by omega⟩) (c.xL ⟨i.1 + 1, by omega⟩),
      HasDerivAt u (du x) x ∧
      HasDerivAt du (-((ω ^ 2 / (m.κ : ℂ)) * u x) * (m.ρ : ℂ)) x) ∧
    (∀ h0 : 0 < N,
      (∀ x < c.xL ⟨0, h0⟩,
        HasDerivAt u (du x) x ∧
        HasDerivAt du (-((ω ^ 2 / (m.κ : ℂ)) * u x) * (m.ρ : ℂ)) x ∧
        du x + Complex.I * (ω / (m.waveSpeed : ℂ)) * u x = 0) ∧
      (∀ x > c.xR ⟨N - 1, by omega⟩,
        HasDerivAt u (du x) x ∧
        HasDerivAt du (-((ω ^ 2 / (m.κ : ℂ)) * u x) * (m.ρ : ℂ)) x ∧
        du x - Complex.I * (ω / (m.waveSpeed : ℂ)) * u x = 0)) ∧
    (∀ i : Fin N, ∃ lL rL lR rR : ℂ,
      HasDerivWithinAt u lL (Set.Iic (c.xL i)) (c.xL i) ∧
      HasDerivWithinAt u rL (Set.Ici (c.xL i)) (c.xL i) ∧
      rL / (m.ρb : ℂ) = lL / (m.ρ : ℂ) ∧
      HasDerivWithinAt u lR (Set.Iic (c.xR i)) (c.xR i) ∧
      HasDerivWithinAt u rR (Set.Ici (c.xR i)) (c.xR i) ∧
      lR / (m.ρb : ℂ) = rR / (m.ρ : ℂ))

/-- Unfolding lemma for `ODE.IsSubwavelengthResonance`. -/
theorem isSubwavelengthResonance_def {N : ℕ} (c : SubwavelengthChain N)
    (m : SubwavelengthMedium) (ω : ℂ) (u : ℝ → ℂ) :
    IsSubwavelengthResonance c m ω u =
      (Continuous u ∧
        ∃ du : ℝ → ℂ,
          (∀ i : Fin N, ∀ x ∈ Set.Ioo (c.xL i) (c.xR i),
            HasDerivAt u (du x) x ∧
            HasDerivAt du
              (-((ω ^ 2 / (m.κb : ℂ)) * u x + (m.γ : ℂ) * du x) * (m.ρb : ℂ)) x) ∧
          (∀ i : Fin (N - 1), ∀ x ∈ Set.Ioo (c.xR ⟨i.1, by omega⟩) (c.xL ⟨i.1 + 1, by omega⟩),
            HasDerivAt u (du x) x ∧
            HasDerivAt du (-((ω ^ 2 / (m.κ : ℂ)) * u x) * (m.ρ : ℂ)) x) ∧
          (∀ h0 : 0 < N,
            (∀ x < c.xL ⟨0, h0⟩,
              HasDerivAt u (du x) x ∧
              HasDerivAt du (-((ω ^ 2 / (m.κ : ℂ)) * u x) * (m.ρ : ℂ)) x ∧
              du x + Complex.I * (ω / (m.waveSpeed : ℂ)) * u x = 0) ∧
            (∀ x > c.xR ⟨N - 1, by omega⟩,
              HasDerivAt u (du x) x ∧
              HasDerivAt du (-((ω ^ 2 / (m.κ : ℂ)) * u x) * (m.ρ : ℂ)) x ∧
              du x - Complex.I * (ω / (m.waveSpeed : ℂ)) * u x = 0)) ∧
          (∀ i : Fin N, ∃ lL rL lR rR : ℂ,
            HasDerivWithinAt u lL (Set.Iic (c.xL i)) (c.xL i) ∧
            HasDerivWithinAt u rL (Set.Ici (c.xL i)) (c.xL i) ∧
            rL / (m.ρb : ℂ) = lL / (m.ρ : ℂ) ∧
            HasDerivWithinAt u lR (Set.Iic (c.xR i)) (c.xR i) ∧
            HasDerivWithinAt u rR (Set.Ici (c.xR i)) (c.xR i) ∧
            lR / (m.ρb : ℂ) = rR / (m.ρ : ℂ))) := by rfl

/-- Zero frequency `ω = 0` with constant mode `u ≡ 1` is an exact nontrivial solution of
`ODE.IsSubwavelengthResonance` for every chain `c` and medium `m`. -/
theorem isSubwavelengthResonance_zero_const_one {N : ℕ} (c : SubwavelengthChain N)
    (m : SubwavelengthMedium) :
    IsSubwavelengthResonance c m 0 (fun _ ↦ (1 : ℂ)) ∧
      (fun _ : ℝ ↦ (1 : ℂ)) ≠ 0 := by
  rw [isSubwavelengthResonance_def]
  refine ⟨⟨continuous_const, fun _ ↦ 0, ?_, ?_, ?_, ?_⟩, fun h0 ↦ one_ne_zero (congrFun h0 0)⟩
  · intro i x _
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, zero_mul,
      mul_zero, add_zero, neg_zero]
    exact ⟨hasDerivAt_const x (1 : ℂ), hasDerivAt_const x (0 : ℂ)⟩
  · intro i x _
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, zero_mul,
      neg_zero]
    exact ⟨hasDerivAt_const x (1 : ℂ), hasDerivAt_const x (0 : ℂ)⟩
  · intro _
    refine ⟨fun x _ ↦ ?_, fun x _ ↦ ?_⟩ <;>
    · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, zero_mul,
        neg_zero, mul_zero, add_zero, sub_zero]
      exact ⟨hasDerivAt_const x (1 : ℂ), hasDerivAt_const x (0 : ℂ), by simp⟩
  · intro i
    refine ⟨0, 0, 0, 0, hasDerivWithinAt_const _ _ _, hasDerivWithinAt_const _ _ _, by simp,
      hasDerivWithinAt_const _ _ _, hasDerivWithinAt_const _ _ _, by simp⟩

end TransmissionProblem

/-! ### 4. Gauge Capacitance Matrix and Zero-Frequency Base Case -/

section GaugeCapacitance

/-- The `N × N` gauge capacitance matrix `𝒞^γ` of an equally spaced chain of `N` resonators of
length `ℓ` and spacing `s` with imaginary gauge potential `γ`, defined as a corner-perturbed
`Matrix.tridiagToeplitz` matrix using `Real.coth`. -/
noncomputable def gaugeCapMat (N : ℕ) (γ ℓ s : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  let η := (γ / s) * (1 / (1 - Real.exp (γ * ℓ)))
  let α := (γ / s) * Real.coth (γ * ℓ / 2)
  let β := -(γ / s) * (1 / (1 - Real.exp (-γ * ℓ)))
  Matrix.tridiagToeplitz N η α β +
    Matrix.diagonal fun i : Fin N ↦
      (if i.1 = 0 then η else 0) + (if i.1 + 1 = N then β else 0)

/-- Unfolding lemma for `ODE.gaugeCapMat`. -/
theorem gaugeCapMat_def (N : ℕ) (γ ℓ s : ℝ) :
    gaugeCapMat N γ ℓ s =
      Matrix.tridiagToeplitz N ((γ / s) * (1 / (1 - Real.exp (γ * ℓ))))
        ((γ / s) * Real.coth (γ * ℓ / 2)) (-(γ / s) * (1 / (1 - Real.exp (-γ * ℓ)))) +
        Matrix.diagonal fun i : Fin N ↦
          (if i.1 = 0 then (γ / s) * (1 / (1 - Real.exp (γ * ℓ))) else 0) +
            (if i.1 + 1 = N then -(γ / s) * (1 / (1 - Real.exp (-γ * ℓ))) else 0) := by rfl

private lemma gaugeCapMat_params_sum_zero {γ ℓ s : ℝ} (hγ : γ ≠ 0) (hℓ : ℓ ≠ 0) :
    (γ / s) * (1 / (1 - Real.exp (γ * ℓ))) + (γ / s) * Real.coth (γ * ℓ / 2) +
      -(γ / s) * (1 / (1 - Real.exp (-γ * ℓ))) = 0 := by
  rw [Real.coth_def, Real.cosh_eq, Real.sinh_eq]
  have hgl : γ * ℓ ≠ 0 := mul_ne_zero hγ hℓ
  have hhalf : γ * ℓ / 2 ≠ 0 := div_ne_zero hgl two_ne_zero
  set e : ℝ := Real.exp (γ * ℓ / 2)
  have he_ne0 : e ≠ 0 := Real.exp_ne_zero _
  have he_ne1 : e ≠ 1 := fun h ↦ hhalf (Real.exp_injective (h.trans Real.exp_zero.symm))
  have he2_eq : Real.exp (γ * ℓ) = e ^ 2 := by
    dsimp [e]; rw [← Real.exp_nat_mul]; ring_nf
  have heneg2_eq : Real.exp (-γ * ℓ) = (e ^ 2)⁻¹ := by
    rw [show -γ * ℓ = -(γ * ℓ) by ring, Real.exp_neg, he2_eq]
  have heneg1_eq : Real.exp (-(γ * ℓ / 2)) = e⁻¹ := Real.exp_neg _
  have he_sq_ne1 : e ^ 2 ≠ 1 := by
    intro hsq
    have hzero : (e - 1) * (e + 1) = 0 := by linear_combination hsq
    rcases mul_eq_zero.mp hzero with h1 | h2
    · exact he_ne1 (sub_eq_zero.mp h1)
    · linarith [Real.exp_pos (γ * ℓ / 2)]
  have h1 : 1 - e ^ 2 ≠ 0 := sub_ne_zero.mpr he_sq_ne1.symm
  have h2 : 1 - (e ^ 2)⁻¹ ≠ 0 := by
    intro h0; exact he_sq_ne1 (inv_eq_one.mp (sub_eq_zero.mp h0).symm)
  have h3 : (e - e⁻¹) / 2 ≠ 0 := by
    apply div_ne_zero _ two_ne_zero
    intro h0
    have heq : e = e⁻¹ := sub_eq_zero.mp h0
    have hsq : e ^ 2 = 1 := by calc e ^ 2 = e * e := sq e
      _ = e * e⁻¹ := by nth_rw 2 [heq]
      _ = 1 := mul_inv_cancel₀ he_ne0
    exact he_sq_ne1 hsq
  rw [he2_eq, heneg2_eq, heneg1_eq]
  field_simp [h1, h2, h3]
  ring

/-- `ODE.gaugeCapMat N γ ℓ s` is tridiagonal (`Matrix.IsTridiagonal`). -/
theorem isTridiagonal_gaugeCapMat (N : ℕ) (γ ℓ s : ℝ) :
    (gaugeCapMat N γ ℓ s).IsTridiagonal := by
  rw [gaugeCapMat_def]
  refine Matrix.IsTridiagonal.add ?_ (Matrix.isTridiagonal_diagonal _)
  rw [Matrix.isTridiagonal_iff]
  intro i j hij
  exact Matrix.tridiagToeplitz_apply_of_dist_gt _ _ _ hij

/-- Entrywise evaluation of `ODE.gaugeCapMat N γ ℓ s` when `2 ≤ N`, `γ ≠ 0`, and `ℓ ≠ 0`. -/
theorem gaugeCapMat_apply {N : ℕ} (hN : 2 ≤ N) {γ ℓ s : ℝ} (hγ : γ ≠ 0) (hℓ : ℓ ≠ 0)
    (i j : Fin N) :
    gaugeCapMat N γ ℓ s i j =
      if i = j then
        if i.1 = 0 then (γ / s) * (1 / (1 - Real.exp (-γ * ℓ)))
        else if i.1 + 1 = N then -(γ / s) * (1 / (1 - Real.exp (γ * ℓ)))
        else (γ / s) * Real.coth (γ * ℓ / 2)
      else if i.1 = j.1 + 1 then (γ / s) * (1 / (1 - Real.exp (γ * ℓ)))
      else if i.1 + 1 = j.1 then -(γ / s) * (1 / (1 - Real.exp (-γ * ℓ)))
      else 0 := by
  rw [gaugeCapMat_def, Matrix.add_apply, Matrix.diagonal_apply]
  have hsum := gaugeCapMat_params_sum_zero (s := s) hγ hℓ
  by_cases hij : i = j
  · subst hij
    rw [Matrix.tridiagToeplitz_apply_self]
    simp only [↓reduceIte]
    by_cases hi0 : i.1 = 0
    · have h0N : (0 : ℕ) + 1 ≠ N := by omega
      simp only [hi0, ↓reduceIte]
      simp only [h0N, ↓reduceIte, add_zero]
      linarith
    · by_cases hiN : i.1 + 1 = N
      · simp only [hiN, ↓reduceIte, hi0, zero_add]
        linarith
      · simp only [hi0, hiN, ↓reduceIte, add_zero]
  · simp only [hij, ↓reduceIte, add_zero]
    by_cases h1 : i.1 = j.1 + 1
    · simp only [h1, ↓reduceIte]
      exact Matrix.tridiagToeplitz_apply_lower _ _ _ h1.symm
    · by_cases h2 : i.1 + 1 = j.1
      · simp only [h1, h2, ↓reduceIte]
        exact Matrix.tridiagToeplitz_apply_upper _ _ _ h2
      · simp only [h1, h2, ↓reduceIte]
        have hne : i.1 ≠ j.1 := Fin.val_ne_of_ne hij
        exact Matrix.tridiagToeplitz_apply_of_dist_gt _ _ _ (by omega)

/-- The constant all-ones vector is in the right nullspace of `ODE.gaugeCapMat` for `2 ≤ N`,
`γ ≠ 0`, `ℓ ≠ 0`. -/
theorem gaugeCapMat_mulVec_ones {N : ℕ} (hN : 2 ≤ N) {γ ℓ s : ℝ} (hγ : γ ≠ 0) (hℓ : ℓ ≠ 0) :
    gaugeCapMat N γ ℓ s *ᵥ (fun _ : Fin N ↦ (1 : ℝ)) = 0 := by
  have hsum := gaugeCapMat_params_sum_zero (s := s) hγ hℓ
  ext i
  simp only [Matrix.mulVec, dotProduct, mul_one, Pi.zero_apply]
  have hzero : ∀ j : Fin N, i ≠ j → i.1 ≠ j.1 + 1 → i.1 + 1 ≠ j.1 →
      gaugeCapMat N γ ℓ s i j = 0 := fun j hij h1 h2 ↦ by
    rw [gaugeCapMat_apply hN hγ hℓ]
    simp [hij, h1, h2]
  by_cases hi0 : i.1 = 0
  · let i1 : Fin N := ⟨1, by omega⟩
    have hne : i1 ≠ i := Fin.ne_of_val_ne (by dsimp [i1]; omega)
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
      Finset.sum_eq_single_of_mem i1 (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩)]
    · have hdiag : gaugeCapMat N γ ℓ s i i = (γ / s) * (1 / (1 - Real.exp (-γ * ℓ))) := by
        rw [gaugeCapMat_apply hN hγ hℓ]
        simp [hi0]
      have hsup : gaugeCapMat N γ ℓ s i i1 = -(γ / s) * (1 / (1 - Real.exp (-γ * ℓ))) := by
        rw [gaugeCapMat_apply hN hγ hℓ]
        have h01 : i ≠ i1 := hne.symm
        have h11 : i.1 ≠ i1.1 + 1 := by dsimp [i1]; omega
        have h12 : i.1 + 1 = i1.1 := by dsimp [i1]; omega
        simp [h01, h11, h12]
      rw [hdiag, hsup]
      ring
    · intro j hjmem hjne
      exact hzero j (Ne.symm (Finset.mem_erase.mp hjmem).1) (by omega)
        (fun h ↦ hjne (Fin.ext (by dsimp [i1]; omega)))
  · by_cases hiN : i.1 + 1 = N
    · let ip : Fin N := ⟨N - 2, by omega⟩
      have hi2 : i.1 < N := i.2
      have hne : ip ≠ i := Fin.ne_of_val_ne (by dsimp [ip]; omega)
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
        Finset.sum_eq_single_of_mem ip (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩)]
      · have hdiag : gaugeCapMat N γ ℓ s i i = -(γ / s) * (1 / (1 - Real.exp (γ * ℓ))) := by
          rw [gaugeCapMat_apply hN hγ hℓ]
          simp [hi0, hiN]
        have hsub : gaugeCapMat N γ ℓ s i ip = (γ / s) * (1 / (1 - Real.exp (γ * ℓ))) := by
          rw [gaugeCapMat_apply hN hγ hℓ]
          have hp1 : i.1 = ip.1 + 1 := by dsimp [ip]; omega
          simp [hne.symm, hp1]
        rw [hdiag, hsub]
        ring
      · intro j hjmem hjne
        exact hzero j (Ne.symm (Finset.mem_erase.mp hjmem).1)
          (fun h ↦ hjne (Fin.ext (by dsimp [ip]; omega))) (by omega)
    · let ip : Fin N := ⟨i.1 - 1, by omega⟩
      let isuc : Fin N := ⟨i.1 + 1, by omega⟩
      have hne1 : ip ≠ i := Fin.ne_of_val_ne (by dsimp [ip]; omega)
      have hne2 : isuc ≠ i := Fin.ne_of_val_ne (by dsimp [isuc]; omega)
      have hne3 : isuc ≠ ip := Fin.ne_of_val_ne (by dsimp [ip, isuc]; omega)
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase (Finset.univ.erase i) _
          (Finset.mem_erase.mpr ⟨hne1, Finset.mem_univ _⟩),
        Finset.sum_eq_single_of_mem isuc (Finset.mem_erase.mpr
          ⟨hne3, Finset.mem_erase.mpr ⟨hne2, Finset.mem_univ _⟩⟩)]
      · have hdiag : gaugeCapMat N γ ℓ s i i = (γ / s) * Real.coth (γ * ℓ / 2) := by
          rw [gaugeCapMat_apply hN hγ hℓ]
          simp [hi0, hiN]
        have hsub : gaugeCapMat N γ ℓ s i ip = (γ / s) * (1 / (1 - Real.exp (γ * ℓ))) := by
          rw [gaugeCapMat_apply hN hγ hℓ]
          have hp1 : i.1 = ip.1 + 1 := by dsimp [ip]; omega
          simp [hne1.symm, hp1]
        have hsup : gaugeCapMat N γ ℓ s i isuc = -(γ / s) * (1 / (1 - Real.exp (-γ * ℓ))) := by
          rw [gaugeCapMat_apply hN hγ hℓ]
          have hs1 : i.1 ≠ isuc.1 + 1 := by dsimp [isuc]; omega
          have hs2 : i.1 + 1 = isuc.1 := by dsimp [isuc]
          simp [hne2.symm, hs1, hs2]
        rw [hdiag, hsub, hsup]
        linarith
      · intro j hjmem hjne
        exact hzero j (Ne.symm (Finset.mem_erase.mp (Finset.mem_erase.mp hjmem).2).1)
          (fun h ↦ (Finset.mem_erase.mp hjmem).1 (Fin.ext (by dsimp [ip]; omega)))
          (fun h ↦ hjne (Fin.ext (by dsimp [isuc]; omega)))

/-- Base-case characteristic polynomial of `ODE.gaugeCapMat 2 γ ℓ s` under standard Lean axioms:
`charpoly (𝒞^γ_2) = X * (X - C ((γ / s) * coth (γ * ℓ / 2)))`. -/
theorem gaugeCapMat_fin_two_charpoly {γ ℓ s : ℝ} (hγ : γ ≠ 0) (hℓ : ℓ ≠ 0) :
    (gaugeCapMat 2 γ ℓ s).charpoly =
      Polynomial.X * (Polynomial.X - Polynomial.C ((γ / s) * Real.coth (γ * ℓ / 2))) := by
  have hsum := gaugeCapMat_params_sum_zero (s := s) hγ hℓ
  let C := gaugeCapMat 2 γ ℓ s
  have h00 : C 0 0 = (γ / s) * (1 / (1 - Real.exp (-γ * ℓ))) := by
    simp [C, gaugeCapMat_apply (by decide : 2 ≤ 2) hγ hℓ]
  have h01 : C 0 1 = -(γ / s) * (1 / (1 - Real.exp (-γ * ℓ))) := by
    simp [C, gaugeCapMat_apply (by decide : 2 ≤ 2) hγ hℓ]
  have h10 : C 1 0 = (γ / s) * (1 / (1 - Real.exp (γ * ℓ))) := by
    simp [C, gaugeCapMat_apply (by decide : 2 ≤ 2) hγ hℓ]
  have h11 : C 1 1 = -(γ / s) * (1 / (1 - Real.exp (γ * ℓ))) := by
    simp [C, gaugeCapMat_apply (by decide : 2 ≤ 2) hγ hℓ]
  rw [Matrix.charpoly_fin_two]
  have htr : C.trace = (γ / s) * Real.coth (γ * ℓ / 2) := by
    simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Fin.isValue]
    rw [h00, h11]
    linarith
  have hdet : C.det = 0 := by
    rw [Matrix.det_fin_two, h00, h01, h10, h11]
    ring
  rw [htr, hdet, map_zero, add_zero]
  ring

/-- Unconditional `λ = 0` base case of the subwavelength gauge-capacitance asymptotic expansion
under standard Lean axioms: for `a = 1`, `ω = 0` and `u ≡ 1` solve `ODE.IsSubwavelengthResonance`
with zero error on all of `ℝ` for every `δ > 0`. -/
theorem subwavelengthGaugeAsymptotic_zero_mode {N : ℕ} (hN : 2 ≤ N)
    {ℓ s γ v κb ρb : ℝ} (hℓ : 0 < ℓ) (hs : 0 < s) (hγ : γ ≠ 0)
    (hv : 0 < v) (hκb : 0 < κb) (hρb : 0 < ρb) :
    (fun _ : Fin N ↦ (1 : ℝ)) ≠ 0 ∧
    gaugeCapMat N (γ * ρb) ℓ s *ᵥ (fun _ ↦ (1 : ℝ)) = (0 : ℝ) • (fun _ ↦ (1 : ℝ)) ∧
    ∀ δ : ℝ, (hδ : 0 < δ) →
      let c := SubwavelengthChain.uniform N ℓ s hℓ hs
      let m : SubwavelengthMedium :=
        ⟨v ^ 2 * ρb / δ, κb, ρb / δ, ρb, γ,
          div_pos (mul_pos (sq_pos_of_ne_zero (ne_of_gt hv)) hρb) hδ,
          hκb, div_pos hρb hδ, hρb⟩
      ∃ (ω : ℂ) (u : ℝ → ℂ),
        u ≠ 0 ∧ IsSubwavelengthResonance c m ω u ∧
        ‖ω - ((m.resonatorWaveSpeed * Real.sqrt (δ * 0) : ℝ) : ℂ)‖ ≤ 0 * δ ∧
        ∀ x : ℝ,
          ‖u x - ∑ j : Fin N, ((1 : ℝ) : ℂ) * (exteriorBasis c j x : ℂ)‖ ≤
            0 * Real.sqrt δ := by
  refine ⟨fun h0 ↦ one_ne_zero (congrFun h0 ⟨0, by omega⟩), ?_, ?_⟩
  · rw [zero_smul]
    exact gaugeCapMat_mulVec_ones hN (mul_ne_zero hγ (ne_of_gt hρb)) (ne_of_gt hℓ)
  · intro δ hδ
    dsimp only
    let c := SubwavelengthChain.uniform N ℓ s hℓ hs
    let m : SubwavelengthMedium :=
      ⟨v ^ 2 * ρb / δ, κb, ρb / δ, ρb, γ,
        div_pos (mul_pos (sq_pos_of_ne_zero (ne_of_gt hv)) hρb) hδ,
        hκb, div_pos hρb hδ, hρb⟩
    refine ⟨0, fun _ ↦ 1, ?_, (isSubwavelengthResonance_zero_const_one c m).1, ?_, ?_⟩
    · exact (isSubwavelengthResonance_zero_const_one c m).2
    · simp
    · intro x
      have hsum : ∑ j : Fin N, ((1 : ℝ) : ℂ) * (exteriorBasis c j x : ℂ) = 1 := by
        simp only [Complex.ofReal_one, one_mul, ← Complex.ofReal_sum]
        rw [sum_exteriorBasis_eq_one c (by omega) x, Complex.ofReal_one]
      rw [hsum, sub_self, norm_zero, zero_mul]

end GaugeCapacitance

end ODE
