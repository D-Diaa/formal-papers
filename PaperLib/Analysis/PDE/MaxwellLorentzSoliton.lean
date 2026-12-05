module

public import PaperLib.Analysis.PDE.MaxwellLorentzSystem
public import PaperLib.Analysis.PDE.WaveEnergyGroup
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Traveling-Rotating Solitons of the 2D Maxwell--Lorentz System

This module develops the traveling-rotating soliton family and weak evolution equation for the
two-dimensional Maxwell--Lorentz system describing an extended, radially symmetric, rotating
charged particle coupled to a planar transverse electromagnetic field. All proofs rely solely on
standard Lean axioms.

## Main definitions

* `MaxwellLorentz.IsSubluminal`, `MaxwellLorentz.lorentzFactor`: subluminal velocity condition
  `‖v‖ < 1` and relativistic Lorentz factor `(1 - ‖v‖²)^{-1/2}`.
* `MaxwellLorentz.SolitonParam`: five-dimensional soliton parameter manifold `(b, v, γ, ω)` with
  `‖v‖ < 1`, together with spatial-angular shifts `SolitonParam.translate` and free rigid flow
  `SolitonParam.evolve`.
* `MaxwellLorentz.solitonSymbolDenom`, `MaxwellLorentz.laplaceWaveSymbol`: Fourier dispersion
  denominator `‖k‖² - ⟨v, k⟩²` and Laplace-extended convected wave symbol `(i⟨v, k⟩ + λ)² + ‖k‖²`.
* `MaxwellLorentz.solitonFourierA`, `MaxwellLorentz.solitonFourierPi`,
  `MaxwellLorentz.solitonFieldA`, `MaxwellLorentz.solitonFieldPi`: Fourier-space and physical-space
  electromagnetic soliton profiles.
* `MaxwellLorentz.solitonMomentum`, `MaxwellLorentz.solitonAngularMomentum`,
  `MaxwellLorentz.solitonState`, `MaxwellLorentz.solitaryManifold`,
  `MaxwellLorentz.solitonTrajectory`: canonical soliton momenta, phase-space solitary manifold,
  and uniform traveling-rotating soliton trajectories.
* `MaxwellLorentz.weakCurl2D`, `MaxwellLorentz.lerayTranslateCharge`,
  `MaxwellLorentz.IsMaxwellLorentzSolution`: weak scalar curl, Leray-projected convected charge
  current, and weak phase-space evolution predicate for the 2D Maxwell--Lorentz system.

## Source correspondence

This module corresponds 1-to-1 with `MaxwellLorentzSoliton.tex`:
* `mlsol:def-subluminal`, `mlsol:prop-subluminal` — `IsSubluminal`, `lorentzFactor`, and bounds.
* `mlsol:def-soliton-param`, `mlsol:prop-soliton-param` — `SolitonParam`, `translate`, `evolve`,
  and `exists_solitonParam`.
* `mlsol:def-symbol`, `mlsol:prop-symbol` — `solitonSymbolDenom`, `laplaceWaveSymbol`, coercivity,
  invariance, and half-plane nonvanishing.
* `mlsol:def-profiles`, `mlsol:prop-profiles` — `solitonFourierA`, `solitonFourierPi`,
  `solitonFieldA`, `solitonFieldPi`, Coulomb gauge orthogonality, and rest-state vanishing.
* `mlsol:def-manifold`, `mlsol:prop-manifold` — `solitonMomentum`, `solitonAngularMomentum`,
  `solitonState`, `solitaryManifold`, `solitonTrajectory`, equivariance, and `exists_solitonState`.
* `mlsol:def-evolution`, `mlsol:prop-evolution` — `weakCurl2D`, `lerayTranslateCharge`,
  `IsMaxwellLorentzSolution`, and `isMaxwellLorentzSolution_zero`.
-/

public section

noncomputable section

namespace MaxwellLorentz

open MeasureTheory Filter SchwartzMap
open scoped Topology InnerProductSpace BigOperators LineDeriv

/-! ### Subluminal velocities and the Lorentz factor -/

/-- A planar particle velocity `v ∈ ℝ²` is subluminal if `‖v‖ < 1`. -/
def IsSubluminal (v : Vec2) : Prop := ‖v‖ < 1

/-- Definitional characterization of `IsSubluminal`. -/
@[simp]
theorem isSubluminal_iff (v : Vec2) : IsSubluminal v ↔ ‖v‖ < 1 := by rfl

/-- Zero velocity is subluminal. -/
theorem isSubluminal_zero : IsSubluminal 0 := by simp

/-- For any subluminal velocity `v`, `1 - ‖v‖² > 0`. -/
theorem one_sub_norm_sq_pos_of_isSubluminal {v : Vec2} (hv : IsSubluminal v) :
    0 < 1 - ‖v‖ ^ 2 := by
  rw [isSubluminal_iff] at hv
  nlinarith [norm_nonneg v]

/-- Negative sharpness witness: any velocity with `1 ≤ ‖v‖` is not subluminal. -/
theorem not_isSubluminal_of_one_le_norm {v : Vec2} (hv : 1 ≤ ‖v‖) : ¬ IsSubluminal v := by
  rw [isSubluminal_iff]
  linarith

/-- Relativistic Lorentz factor `(1 - ‖v‖²)^{-1/2}` associated with velocity `v ∈ ℝ²`. -/
noncomputable def lorentzFactor (v : Vec2) : ℝ := (Real.sqrt (1 - ‖v‖ ^ 2))⁻¹

/-- Definitional unfolding of `lorentzFactor`. -/
theorem lorentzFactor_def (v : Vec2) :
    lorentzFactor v = (Real.sqrt (1 - ‖v‖ ^ 2))⁻¹ := by rfl

/-- The Lorentz factor is strictly positive for subluminal velocities. -/
theorem lorentzFactor_pos {v : Vec2} (hv : IsSubluminal v) : 0 < lorentzFactor v := by
  rw [lorentzFactor_def]
  exact inv_pos.mpr (Real.sqrt_pos.mpr (one_sub_norm_sq_pos_of_isSubluminal hv))

/-- For subluminal velocities, the Lorentz factor is at least `1`. -/
theorem one_le_lorentzFactor {v : Vec2} (hv : IsSubluminal v) : 1 ≤ lorentzFactor v := by
  rw [lorentzFactor_def]
  have hpos : 0 < Real.sqrt (1 - ‖v‖ ^ 2) :=
    Real.sqrt_pos.mpr (one_sub_norm_sq_pos_of_isSubluminal hv)
  have hle : Real.sqrt (1 - ‖v‖ ^ 2) ≤ 1 := by
    rw [Real.sqrt_le_one]
    nlinarith [sq_nonneg ‖v‖]
  exact one_le_inv₀ hpos |>.mpr hle

/-- At zero velocity, the Lorentz factor equals `1`. -/
@[simp]
theorem lorentzFactor_zero : lorentzFactor 0 = 1 := by
  rw [lorentzFactor_def]
  simp

/-! ### Soliton parameter manifold -/

/-- Parameter tuple `σ = (b, v, γ, ω)` of a traveling-rotating soliton, consisting of spatial
center `b ∈ ℝ²`, subluminal velocity `v ∈ ℝ²` (`‖v‖ < 1`), orientation angle `γ ∈ ℝ`, and angular
velocity `ω ∈ ℝ`. -/
@[ext]
structure SolitonParam where
  /-- Spatial center position `b ∈ ℝ²`. -/
  b : Vec2
  /-- Subluminal translational velocity `v ∈ ℝ²`. -/
  v : Vec2
  /-- Subluminality proof `‖v‖ < 1`. -/
  hv : IsSubluminal v
  /-- Orientation angle `γ ∈ ℝ`. -/
  γ : ℝ
  /-- Angular velocity `ω ∈ ℝ`. -/
  ω : ℝ

namespace SolitonParam

/-- Spatial-angular shift of soliton parameters by `(a, θ) ∈ ℝ² × ℝ`. -/
def translate (a : Vec2) (θ : ℝ) (σ : SolitonParam) : SolitonParam :=
  ⟨σ.b + a, σ.v, σ.hv, σ.γ + θ, σ.ω⟩

/-- Definitional unfolding of `SolitonParam.translate`. -/
theorem translate_def (a : Vec2) (θ : ℝ) (σ : SolitonParam) :
    σ.translate a θ = ⟨σ.b + a, σ.v, σ.hv, σ.γ + θ, σ.ω⟩ := by rfl

@[simp] theorem translate_b (a : Vec2) (θ : ℝ) (σ : SolitonParam) :
    (σ.translate a θ).b = σ.b + a := by rfl

@[simp] theorem translate_v (a : Vec2) (θ : ℝ) (σ : SolitonParam) :
    (σ.translate a θ).v = σ.v := by rfl

@[simp] theorem translate_γ (a : Vec2) (θ : ℝ) (σ : SolitonParam) :
    (σ.translate a θ).γ = σ.γ + θ := by rfl

@[simp] theorem translate_ω (a : Vec2) (θ : ℝ) (σ : SolitonParam) :
    (σ.translate a θ).ω = σ.ω := by rfl

@[simp] theorem translate_zero (σ : SolitonParam) : σ.translate 0 0 = σ := by
  ext <;> simp

@[simp] theorem translate_add (a₁ a₂ : Vec2) (θ₁ θ₂ : ℝ) (σ : SolitonParam) :
    (σ.translate a₂ θ₂).translate a₁ θ₁ = σ.translate (a₂ + a₁) (θ₂ + θ₁) := by
  ext <;> simp [add_assoc]

/-- Kinematic soliton parameter flow over time `t ∈ ℝ`: `b ↦ b + t • v`, `γ ↦ γ + t * ω`. -/
def evolve (t : ℝ) (σ : SolitonParam) : SolitonParam :=
  ⟨σ.b + t • σ.v, σ.v, σ.hv, σ.γ + t * σ.ω, σ.ω⟩

/-- Definitional unfolding of `SolitonParam.evolve`. -/
theorem evolve_def (t : ℝ) (σ : SolitonParam) :
    σ.evolve t = ⟨σ.b + t • σ.v, σ.v, σ.hv, σ.γ + t * σ.ω, σ.ω⟩ := by rfl

@[simp] theorem evolve_b (t : ℝ) (σ : SolitonParam) :
    (σ.evolve t).b = σ.b + t • σ.v := by rfl

@[simp] theorem evolve_v (t : ℝ) (σ : SolitonParam) :
    (σ.evolve t).v = σ.v := by rfl

@[simp] theorem evolve_γ (t : ℝ) (σ : SolitonParam) :
    (σ.evolve t).γ = σ.γ + t * σ.ω := by rfl

@[simp] theorem evolve_ω (t : ℝ) (σ : SolitonParam) :
    (σ.evolve t).ω = σ.ω := by rfl

@[simp] theorem evolve_zero (σ : SolitonParam) : σ.evolve 0 = σ := by
  ext <;> simp

@[simp] theorem evolve_add (s t : ℝ) (σ : SolitonParam) :
    (σ.evolve t).evolve s = σ.evolve (t + s) := by
  ext
  · simp [add_smul, add_assoc]
  · rfl
  · simp [add_mul, add_assoc]
  · rfl

end SolitonParam

/-- Non-vacuity witness: there exists a soliton parameter with nonzero subluminal velocity and
nonzero angular velocity. -/
theorem exists_solitonParam : ∃ σ : SolitonParam, σ.v ≠ 0 ∧ σ.ω ≠ 0 := by
  let v₀ : Vec2 := EuclideanSpace.single 0 (1 / 2 : ℝ)
  have hv₀_norm : ‖v₀‖ = 1 / 2 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [v₀]
  have hv₀_sub : IsSubluminal v₀ := by
    rw [isSubluminal_iff, hv₀_norm]
    norm_num
  have hv₀_ne : v₀ ≠ 0 := by
    intro h
    rw [h, norm_zero] at hv₀_norm
    norm_num at hv₀_norm
  exact ⟨⟨0, v₀, hv₀_sub, 0, 1⟩, hv₀_ne, one_ne_zero⟩

/-! ### Dispersion denominator and Laplace-extended convected wave symbol -/

/-- Elliptic Fourier dispersion denominator `‖k‖² - ⟨v, k⟩²` of a convected wave profile moving at
velocity `v`. -/
noncomputable def solitonSymbolDenom (v k : Vec2) : ℝ := ‖k‖ ^ 2 - (inner ℝ v k) ^ 2

/-- Definitional unfolding of `solitonSymbolDenom`. -/
theorem solitonSymbolDenom_def (v k : Vec2) :
    solitonSymbolDenom v k = ‖k‖ ^ 2 - (inner ℝ v k) ^ 2 := by rfl

/-- Elliptic coercivity lower bound `(1 - ‖v‖²) ‖k‖² ≤ ‖k‖² - ⟨v, k⟩²`. -/
theorem solitonSymbolDenom_ge_one_sub_norm_sq_mul (v k : Vec2) :
    (1 - ‖v‖ ^ 2) * ‖k‖ ^ 2 ≤ solitonSymbolDenom v k := by
  rw [solitonSymbolDenom_def]
  have hcs : |inner ℝ v k| ≤ ‖v‖ * ‖k‖ := abs_real_inner_le_norm v k
  have hsq : (inner ℝ v k) ^ 2 ≤ ‖v‖ ^ 2 * ‖k‖ ^ 2 := by
    calc (inner ℝ v k) ^ 2 = |inner ℝ v k| ^ 2 := (sq_abs _).symm
      _ ≤ (‖v‖ * ‖k‖) ^ 2 := sq_le_sq.mpr (by
          rwa [abs_abs, abs_of_nonneg (mul_nonneg (norm_nonneg v) (norm_nonneg k))])
      _ = ‖v‖ ^ 2 * ‖k‖ ^ 2 := mul_pow _ _ 2
  linarith

/-- For `‖v‖ ≤ 1`, the dispersion denominator `solitonSymbolDenom v k` is nonnegative. -/
theorem solitonSymbolDenom_nonneg {v : Vec2} (hv : ‖v‖ ≤ 1) (k : Vec2) :
    0 ≤ solitonSymbolDenom v k := by
  have h1 : 0 ≤ 1 - ‖v‖ ^ 2 := by nlinarith [norm_nonneg v]
  exact le_trans (mul_nonneg h1 (sq_nonneg ‖k‖)) (solitonSymbolDenom_ge_one_sub_norm_sq_mul v k)

/-- For subluminal `v` and nonzero frequency `k ≠ 0`, `solitonSymbolDenom v k > 0`. -/
theorem solitonSymbolDenom_pos {v : Vec2} (hv : IsSubluminal v) {k : Vec2} (hk : k ≠ 0) :
    0 < solitonSymbolDenom v k := by
  have h1 : 0 < 1 - ‖v‖ ^ 2 := one_sub_norm_sq_pos_of_isSubluminal hv
  have hk2 : 0 < ‖k‖ ^ 2 := pow_pos (norm_pos_iff.mpr hk) 2
  exact lt_of_lt_of_le (mul_pos h1 hk2) (solitonSymbolDenom_ge_one_sub_norm_sq_mul v k)

/-- Evenness of `solitonSymbolDenom` in the frequency variable `k`. -/
theorem solitonSymbolDenom_neg_freq (v k : Vec2) :
    solitonSymbolDenom v (-k) = solitonSymbolDenom v k := by
  rw [solitonSymbolDenom_def, solitonSymbolDenom_def, norm_neg, inner_neg_right, neg_sq]

/-- Simultaneous orthogonal invariance of `solitonSymbolDenom` in `(v, k)`. -/
theorem solitonSymbolDenom_orthogonal (U : Vec2 ≃ₗᵢ[ℝ] Vec2) (v k : Vec2) :
    solitonSymbolDenom (U v) (U k) = solitonSymbolDenom v k := by
  rw [solitonSymbolDenom_def, solitonSymbolDenom_def, U.norm_map, U.inner_map_map]

/-- Laplace-extended convected wave symbol `(i ⟨v, k⟩ + λ)² + ‖k‖²` for spectral parameter
`λ ∈ ℂ` and frequency `k ∈ ℝ²`. -/
noncomputable def laplaceWaveSymbol (v : Vec2) (lam : ℂ) (k : Vec2) : ℂ :=
  (Complex.I * (inner ℝ v k : ℂ) + lam) ^ 2 + ((‖k‖ ^ 2 : ℝ) : ℂ)

/-- Definitional unfolding of `laplaceWaveSymbol`. -/
theorem laplaceWaveSymbol_def (v : Vec2) (lam : ℂ) (k : Vec2) :
    laplaceWaveSymbol v lam k =
      (Complex.I * (inner ℝ v k : ℂ) + lam) ^ 2 + ((‖k‖ ^ 2 : ℝ) : ℂ) := by rfl

/-- At `λ = 0`, `laplaceWaveSymbol v 0 k` reduces to `solitonSymbolDenom v k`. -/
@[simp]
theorem laplaceWaveSymbol_zero (v k : Vec2) :
    laplaceWaveSymbol v 0 k = (solitonSymbolDenom v k : ℂ) := by
  rw [laplaceWaveSymbol_def, solitonSymbolDenom_def, add_zero, mul_pow, Complex.I_sq]
  push_cast
  ring

/-- In the open right half-plane `Re λ > 0`, `laplaceWaveSymbol v lam k` never vanishes, for any
velocity `v ∈ ℝ²` and frequency `k ∈ ℝ²`. -/
theorem laplaceWaveSymbol_ne_zero_of_re_pos (v : Vec2) {lam : ℂ} (hlam : 0 < lam.re) (k : Vec2) :
    laplaceWaveSymbol v lam k ≠ 0 := by
  intro hzero
  rw [laplaceWaveSymbol_def] at hzero
  set a : ℝ := lam.re
  set b : ℝ := inner ℝ v k + lam.im
  have hz : Complex.I * (inner ℝ v k : ℂ) + lam = (a : ℂ) + (b : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [a, b, add_comm]
  rw [hz] at hzero
  have him : ((a : ℂ) + (b : ℂ) * Complex.I) ^ 2 + ((‖k‖ ^ 2 : ℝ) : ℂ) =
      ((a ^ 2 - b ^ 2 + ‖k‖ ^ 2 : ℝ) : ℂ) + ((2 * a * b : ℝ) : ℂ) * Complex.I := by
    have hI : Complex.I ^ 2 = -1 := Complex.I_sq
    push_cast
    linear_combination (b : ℂ) ^ 2 * hI
  rw [him] at hzero
  have him0 : 2 * a * b = 0 := by
    have h := congrArg Complex.im hzero
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      mul_zero, mul_one, zero_add, add_zero, Complex.zero_im] at h
    exact h
  have hre0 : a ^ 2 - b ^ 2 + ‖k‖ ^ 2 = 0 := by
    have h := congrArg Complex.re hzero
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero, Complex.zero_re] at h
    exact h
  have hb0 : b = 0 := by
    have ha_ne : 2 * a ≠ 0 := by linarith
    exact (mul_eq_zero.mp him0).resolve_left ha_ne
  rw [hb0] at hre0
  nlinarith [sq_nonneg ‖k‖]

/-! ### Soliton profiles, momenta, solitary manifold, and trajectories -/

/-- Fourier-space magnetic vector potential profile `Â_{v, ω}(k)` of a traveling-rotating soliton.
At `k = 0` both `leraySymbol 0` and `(‖0‖² - ⟨v, 0⟩²)⁻¹` vanish cleanly. -/
noncomputable def solitonFourierA (P : SystemParams) (v : Vec2) (ω : ℝ) (k : Vec2) : CVec2 :=
  ((solitonSymbolDenom v k : ℂ)⁻¹) •
    (P.charge.fourier k • leraySymbol k (ofRealVec v) -
      (ω : ℂ) • rotJC (SchwartzMap.unitaryAngularFourierCLM P.charge.momentToSchwartz k))

/-- Definitional unfolding of `solitonFourierA`. -/
theorem solitonFourierA_def (P : SystemParams) (v : Vec2) (ω : ℝ) (k : Vec2) :
    solitonFourierA P v ω k =
      ((solitonSymbolDenom v k : ℂ)⁻¹) •
        (P.charge.fourier k • leraySymbol k (ofRealVec v) -
          (ω : ℂ) • rotJC (SchwartzMap.unitaryAngularFourierCLM P.charge.momentToSchwartz k)) := by
  rfl

/-- Fourier-space conjugate momentum profile `Π̂_{v, ω}(k) = i ⟨v, k⟩ Â_{v, ω}(k)`. -/
noncomputable def solitonFourierPi (P : SystemParams) (v : Vec2) (ω : ℝ) (k : Vec2) : CVec2 :=
  (Complex.I * (inner ℝ v k : ℂ)) • solitonFourierA P v ω k

/-- Definitional unfolding of `solitonFourierPi`. -/
theorem solitonFourierPi_def (P : SystemParams) (v : Vec2) (ω : ℝ) (k : Vec2) :
    solitonFourierPi P v ω k = (Complex.I * (inner ℝ v k : ℂ)) • solitonFourierA P v ω k := by
  rfl

private theorem fourier_momentToSchwartz_eq_smul_k (d : ChargeDensity) (k : Vec2) :
    ∃ c : ℂ, SchwartzMap.unitaryAngularFourierCLM d.momentToSchwartz k = c • ofRealVec k := by
  by_cases hk : k = 0
  · subst hk
    refine ⟨0, ?_⟩
    ext j
    rw [SchwartzMap.unitaryAngularFourierCLM_apply, MeasureTheory.unitaryAngularFourier_def]
    simp only [inner_zero_left, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_smul,
      PiLp.smul_apply, zero_smul]
    let evalJ : CVec2 →L[ℂ] ℂ := EuclideanSpace.proj j
    change evalJ (((2 * Real.pi) ^ (-(Module.finrank ℝ Vec2 : ℝ) / 2) : ℝ) •
      ∫ x : Vec2, (d.momentToSchwartz : Vec2 → CVec2) x) = 0
    rw [evalJ.map_smul_of_tower, ← evalJ.integral_comp_comm (d.momentToSchwartz.integrable)]
    have hfun : (fun x : Vec2 ↦ evalJ (d.momentToSchwartz x)) =
        fun x : Vec2 ↦ (RCLike.ofReal (x j * d.ρ x) : ℂ) := by
      ext x
      simp [evalJ, ChargeDensity.momentField_def, mul_comm]
    rw [hfun, integral_ofReal, d.zero_moment_1 j]
    simp
  · have horth : (k 1 : ℂ) * (SchwartzMap.unitaryAngularFourierCLM d.momentToSchwartz k 0) -
        (k 0 : ℂ) * (SchwartzMap.unitaryAngularFourierCLM d.momentToSchwartz k 1) = 0 := by
      rw [d.fourier_momentField_coord 0 k, d.fourier_momentField_coord 1 k]
      let e0 : Vec2 := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
      let e1 : Vec2 := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
      have hderiv : (k 1 : ℂ) * (∂_{e0} d.fourier) k -
          (k 0 : ℂ) * (∂_{e1} d.fourier) k =
          (∂_{rotJ k} d.fourier) k := by
        rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, SchwartzMap.lineDerivOp_apply_eq_fderiv,
          SchwartzMap.lineDerivOp_apply_eq_fderiv]
        have hrot : rotJ k = k 1 • e0 - k 0 • e1 := by
          ext i; fin_cases i <;> simp [e0, e1]
        rw [hrot, map_sub, map_smul, map_smul]
        simp [Complex.real_smul]
      have hrot_zero : (∂_{rotJ k} d.fourier) k = 0 := by
        rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
        let γ : ℝ → Vec2 := fun t ↦ Real.cos t • k + Real.sin t • rotJ k
        have hγ_deriv : HasDerivAt γ (rotJ k) 0 := by
          have h1 : HasDerivAt (fun t : ℝ ↦ Real.cos t • k) ((0 : ℝ) • k) 0 :=
            (by simpa using Real.hasDerivAt_cos 0 : HasDerivAt Real.cos 0 0).smul_const k
          have h2 : HasDerivAt (fun t : ℝ ↦ Real.sin t • rotJ k) ((1 : ℝ) • rotJ k) 0 :=
            (by simpa using Real.hasDerivAt_sin 0 : HasDerivAt Real.sin 1 0).smul_const (rotJ k)
          have hadd : HasDerivAt (fun t : ℝ ↦ Real.cos t • k + Real.sin t • rotJ k)
              ((0 : ℝ) • k + (1 : ℝ) • rotJ k) 0 := h1.add h2
          simpa only [zero_smul, one_smul, zero_add] using hadd
        have hγ_norm : ∀ t : ℝ, ‖γ t‖ = ‖k‖ := fun t ↦ by
          have hsq : ‖γ t‖ ^ 2 = ‖k‖ ^ 2 := by
            rw [norm_add_sq_real, norm_smul, norm_smul, norm_rotJ, real_inner_smul_left,
              real_inner_smul_right, real_inner_comm (rotJ k) k, inner_rotJ_self]
            simp only [Real.norm_eq_abs, mul_zero, add_zero]
            have hc : |Real.cos t| ^ 2 = Real.cos t ^ 2 := sq_abs _
            have hs : |Real.sin t| ^ 2 = Real.sin t ^ 2 := sq_abs _
            nlinarith [hc, hs, Real.cos_sq_add_sin_sq t]
          nlinarith [norm_nonneg (γ t), norm_nonneg k]
        have hconst : (fun t : ℝ ↦ d.fourier (γ t)) = fun _ : ℝ ↦ d.fourier k := by
          ext t
          exact d.fourier_radial (hγ_norm t)
        have hcomp : HasDerivAt (fun t : ℝ ↦ d.fourier (γ t))
            (fderiv ℝ (d.fourier : Vec2 → ℂ) k (rotJ k)) 0 := by
          have hγ0 : γ 0 = k := by simp [γ]
          have hf : HasFDerivAt (d.fourier : Vec2 → ℂ) (fderiv ℝ (d.fourier : Vec2 → ℂ) k) (γ 0) :=
            by rw [hγ0]; exact (d.fourier.smooth 1 |>.differentiable one_ne_zero k).hasFDerivAt
          exact hf.comp_hasDerivAt 0 hγ_deriv
        have hzero_deriv : HasDerivAt (fun _ : ℝ ↦ d.fourier k) 0 0 := hasDerivAt_const 0 _
        rw [hconst] at hcomp
        exact hcomp.unique hzero_deriv
      linear_combination (-Complex.I) * hderiv + (-Complex.I) * hrot_zero
    set z := SchwartzMap.unitaryAngularFourierCLM d.momentToSchwartz k
    have hne : ((‖k‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast pow_ne_zero 2 (norm_ne_zero_iff.mpr hk)
    have hsq : ((‖k‖ ^ 2 : ℝ) : ℂ) = (k 0 : ℂ) ^ 2 + (k 1 : ℂ) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [Real.norm_eq_abs, sq_abs]
    refine ⟨((k 0 : ℂ) * z 0 + (k 1 : ℂ) * z 1) / ((‖k‖ ^ 2 : ℝ) : ℂ), ?_⟩
    ext j
    fin_cases j <;>
      (simp only [Fin.zero_eta, Fin.mk_one, PiLp.smul_apply, smul_eq_mul, ofRealVec_apply];
       rw [hsq] at hne ⊢;
       field_simp [hne])
    · linear_combination (k 1 : ℂ) * horth
    · linear_combination -(k 0 : ℂ) * horth

/-- Coulomb gauge orthogonality in Fourier space: `k · Â_{v, ω}(k) = 0` for all `k ∈ ℝ²`. -/
theorem solitonFourierA_orth (P : SystemParams) (v : Vec2) (ω : ℝ) (k : Vec2) :
    ∑ j : Fin 2, (k j : ℂ) * solitonFourierA P v ω k j = 0 := by
  obtain ⟨c, hc⟩ := fourier_momentToSchwartz_eq_smul_k P.charge k
  have hrot_orth : ∑ j : Fin 2, (k j : ℂ) *
      (rotJC (SchwartzMap.unitaryAngularFourierCLM P.charge.momentToSchwartz k) j) = 0 := by
    rw [hc, map_smul, rotJC_ofRealVec, Fin.sum_univ_two]
    simp only [PiLp.smul_apply, smul_eq_mul, ofRealVec_apply, rotJ_apply_zero, rotJ_apply_one,
      Complex.ofReal_neg]
    ring
  have hleray := leraySymbol_orth k (ofRealVec v)
  rw [solitonFourierA_def]
  have hlin : ∑ j : Fin 2, (k j : ℂ) *
      (((solitonSymbolDenom v k : ℂ)⁻¹ •
        (P.charge.fourier k • leraySymbol k (ofRealVec v) -
          (ω : ℂ) • rotJC (SchwartzMap.unitaryAngularFourierCLM P.charge.momentToSchwartz k))) j) =
      (solitonSymbolDenom v k : ℂ)⁻¹ *
        (P.charge.fourier k * (∑ j : Fin 2, (k j : ℂ) * leraySymbol k (ofRealVec v) j) -
          (ω : ℂ) * ∑ j : Fin 2, (k j : ℂ) *
            rotJC (SchwartzMap.unitaryAngularFourierCLM P.charge.momentToSchwartz k) j) := by
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    ring
  rw [hlin, hleray, hrot_orth]
  simp

/-- At rest (`v = 0, ω = 0`), the Fourier magnetic potential vanishes identically. -/
@[simp]
theorem solitonFourierA_zero_vel_zero_omega (P : SystemParams) (k : Vec2) :
    solitonFourierA P 0 0 k = 0 := by
  rw [solitonFourierA_def]
  have hleray0 : leraySymbol k (ofRealVec 0) = 0 := by
    rw [map_zero, leraySymbol_def]
    split_ifs <;> simp
  rw [hleray0]
  simp

/-- At rest (`v = 0, ω = 0`), the Fourier conjugate momentum vanishes identically. -/
@[simp]
theorem solitonFourierPi_zero_vel_zero_omega (P : SystemParams) (k : Vec2) :
    solitonFourierPi P 0 0 k = 0 := by
  rw [solitonFourierPi_def, solitonFourierA_zero_vel_zero_omega, smul_zero]

/-- Physical-space magnetic potential profile `A_{v, ω}(y)` obtained by inverse unitary
angular-frequency Fourier transform of `solitonFourierA P v ω`. -/
noncomputable def solitonFieldA (P : SystemParams) (v : Vec2) (ω : ℝ) (y : Vec2) : Vec2 :=
  realPartVec (MeasureTheory.unitaryAngularFourierInv (solitonFourierA P v ω) y)

/-- Definitional unfolding of `solitonFieldA`. -/
theorem solitonFieldA_def (P : SystemParams) (v : Vec2) (ω : ℝ) (y : Vec2) :
    solitonFieldA P v ω y =
      realPartVec (MeasureTheory.unitaryAngularFourierInv (solitonFourierA P v ω) y) := by rfl

/-- Physical-space conjugate field momentum profile `Π_{v, ω}(y)` obtained by inverse unitary
angular-frequency Fourier transform of `solitonFourierPi P v ω`. -/
noncomputable def solitonFieldPi (P : SystemParams) (v : Vec2) (ω : ℝ) (y : Vec2) : Vec2 :=
  realPartVec (MeasureTheory.unitaryAngularFourierInv (solitonFourierPi P v ω) y)

/-- Definitional unfolding of `solitonFieldPi`. -/
theorem solitonFieldPi_def (P : SystemParams) (v : Vec2) (ω : ℝ) (y : Vec2) :
    solitonFieldPi P v ω y =
      realPartVec (MeasureTheory.unitaryAngularFourierInv (solitonFourierPi P v ω) y) := by rfl

/-- At rest (`v = 0, ω = 0`), the physical-space soliton potential `A_{0, 0}` vanishes. -/
@[simp]
theorem solitonFieldA_zero_vel_zero_omega (P : SystemParams) (y : Vec2) :
    solitonFieldA P 0 0 y = 0 := by
  rw [solitonFieldA_def, show solitonFourierA P 0 0 = 0 by ext k i; simp,
    MeasureTheory.unitaryAngularFourierInv_zero, map_zero]

/-- At rest (`v = 0, ω = 0`), the physical-space conjugate momentum `Π_{0, 0}` vanishes. -/
@[simp]
theorem solitonFieldPi_zero_vel_zero_omega (P : SystemParams) (y : Vec2) :
    solitonFieldPi P 0 0 y = 0 := by
  rw [solitonFieldPi_def, show solitonFourierPi P 0 0 = 0 by ext k i; simp,
    MeasureTheory.unitaryAngularFourierInv_zero, map_zero]

/-- Canonical linear momentum `p_{v, ω} = m v + ∫ ρ(x) A_{v, ω}(x) dx` of the soliton. -/
noncomputable def solitonMomentum (P : SystemParams) (v : Vec2) (ω : ℝ) : Vec2 :=
  P.mass • v + ∫ x : Vec2, P.charge.ρ x • solitonFieldA P v ω x

/-- Definitional unfolding of `solitonMomentum`. -/
theorem solitonMomentum_def (P : SystemParams) (v : Vec2) (ω : ℝ) :
    solitonMomentum P v ω =
      P.mass • v + ∫ x : Vec2, P.charge.ρ x • solitonFieldA P v ω x := by rfl

/-- Canonical angular momentum `M_{v, ω} = I ω - ∫ ⟨A_{v, ω}(x), J ϱ(x)⟩ dx` of the soliton. -/
noncomputable def solitonAngularMomentum (P : SystemParams) (v : Vec2) (ω : ℝ) : ℝ :=
  P.inertia * ω - ∫ x : Vec2, inner ℝ (solitonFieldA P v ω x) (rotJ (P.charge.momentField x))

/-- Definitional unfolding of `solitonAngularMomentum`. -/
theorem solitonAngularMomentum_def (P : SystemParams) (v : Vec2) (ω : ℝ) :
    solitonAngularMomentum P v ω =
      P.inertia * ω -
        ∫ x : Vec2, inner ℝ (solitonFieldA P v ω x) (rotJ (P.charge.momentField x)) := by rfl

/-- At rest (`v = 0, ω = 0`), the canonical linear momentum vanishes. -/
@[simp]
theorem solitonMomentum_zero_vel_zero_omega (P : SystemParams) :
    solitonMomentum P 0 0 = 0 := by
  rw [solitonMomentum_def]
  simp

/-- At rest (`v = 0, ω = 0`), the canonical angular momentum vanishes. -/
@[simp]
theorem solitonAngularMomentum_zero_vel_zero_omega (P : SystemParams) :
    solitonAngularMomentum P 0 0 = 0 := by
  rw [solitonAngularMomentum_def]
  simp

/-- Soliton phase state `S(σ) ∈ PhaseState` parameterized by `σ = (b, v, γ, ω)`. -/
noncomputable def solitonState (P : SystemParams) (σ : SolitonParam) : PhaseState :=
  ⟨fun x ↦ solitonFieldA P σ.v σ.ω (x - σ.b),
   fun x ↦ solitonFieldPi P σ.v σ.ω (x - σ.b),
   σ.b,
   solitonMomentum P σ.v σ.ω,
   σ.γ,
   solitonAngularMomentum P σ.v σ.ω⟩

/-- Definitional unfolding of `solitonState`. -/
theorem solitonState_def (P : SystemParams) (σ : SolitonParam) :
    solitonState P σ =
      ⟨fun x ↦ solitonFieldA P σ.v σ.ω (x - σ.b),
       fun x ↦ solitonFieldPi P σ.v σ.ω (x - σ.b),
       σ.b,
       solitonMomentum P σ.v σ.ω,
       σ.γ,
       solitonAngularMomentum P σ.v σ.ω⟩ := by rfl

@[simp] theorem solitonState_A (P : SystemParams) (σ : SolitonParam) :
    (solitonState P σ).A = fun x ↦ solitonFieldA P σ.v σ.ω (x - σ.b) := by rfl

@[simp] theorem solitonState_Pi (P : SystemParams) (σ : SolitonParam) :
    (solitonState P σ).Pi = fun x ↦ solitonFieldPi P σ.v σ.ω (x - σ.b) := by rfl

@[simp] theorem solitonState_q (P : SystemParams) (σ : SolitonParam) :
    (solitonState P σ).q = σ.b := by rfl

@[simp] theorem solitonState_p (P : SystemParams) (σ : SolitonParam) :
    (solitonState P σ).p = solitonMomentum P σ.v σ.ω := by rfl

@[simp] theorem solitonState_φ (P : SystemParams) (σ : SolitonParam) :
    (solitonState P σ).φ = σ.γ := by rfl

@[simp] theorem solitonState_M (P : SystemParams) (σ : SolitonParam) :
    (solitonState P σ).M = solitonAngularMomentum P σ.v σ.ω := by rfl

/-- Solitary manifold `𝒮 = { S(σ) : σ ∈ SolitonParam } ⊆ PhaseState`. -/
def solitaryManifold (P : SystemParams) : Set PhaseState := Set.range (solitonState P)

/-- Definitional unfolding of `solitaryManifold`. -/
theorem solitaryManifold_def (P : SystemParams) :
    solitaryManifold P = Set.range (solitonState P) := by rfl

/-- Membership characterization for `solitaryManifold`. -/
@[simp]
theorem mem_solitaryManifold_iff (P : SystemParams) (Y : PhaseState) :
    Y ∈ solitaryManifold P ↔ ∃ σ : SolitonParam, solitonState P σ = Y := by rfl

/-- Uniform traveling-rotating soliton trajectory `t ↦ S(t v + a, v, t ω + θ, ω)`. -/
noncomputable def solitonTrajectory (P : SystemParams) (a v : Vec2) (hv : IsSubluminal v)
    (θ ω t : ℝ) : PhaseState :=
  solitonState P ⟨t • v + a, v, hv, t * ω + θ, ω⟩

/-- Definitional unfolding of `solitonTrajectory`. -/
theorem solitonTrajectory_def (P : SystemParams) (a v : Vec2) (hv : IsSubluminal v)
    (θ ω t : ℝ) :
    solitonTrajectory P a v hv θ ω t = solitonState P ⟨t • v + a, v, hv, t * ω + θ, ω⟩ := by rfl

/-- Equivariance of `solitonState` under spatial translations and angle shifts. -/
theorem phaseTranslate_solitonState (P : SystemParams) (a : Vec2) (θ : ℝ) (σ : SolitonParam) :
    phaseTranslate a θ (solitonState P σ) = solitonState P (σ.translate a θ) := by
  ext x <;> simp [sub_add_eq_sub_sub, sub_right_comm]

/-- Invariance of `solitaryManifold` under `phaseTranslate`. -/
theorem solitaryManifold_phaseTranslate (P : SystemParams) (a : Vec2) (θ : ℝ) {Y : PhaseState}
    (hY : Y ∈ solitaryManifold P) : phaseTranslate a θ Y ∈ solitaryManifold P := by
  rcases hY with ⟨σ, rfl⟩
  exact ⟨σ.translate a θ, (phaseTranslate_solitonState P a θ σ).symm⟩

/-- Every soliton trajectory is generated by `phaseTranslate` acting on the centered state
`S(0, v, 0, ω)`. -/
theorem solitonTrajectory_eq_phaseTranslate (P : SystemParams) (a v : Vec2) (hv : IsSubluminal v)
    (θ ω t : ℝ) :
    solitonTrajectory P a v hv θ ω t =
      phaseTranslate (t • v + a) (t * ω + θ) (solitonState P ⟨0, v, hv, 0, ω⟩) := by
  rw [phaseTranslate_solitonState, solitonTrajectory_def]
  congr 1
  ext <;> simp

/-- Non-vacuity witness: the solitary manifold contains a nonzero state. -/
theorem exists_solitonState (P : SystemParams) : ∃ Y ∈ solitaryManifold P, Y ≠ 0 := by
  let σ : SolitonParam := ⟨0, 0, isSubluminal_zero, 1, 0⟩
  refine ⟨solitonState P σ, ⟨σ, rfl⟩, fun h ↦ ?_⟩
  have hφ : (solitonState P σ).φ = (0 : PhaseState).φ := congrArg PhaseState.φ h
  simp [σ] at hφ

/-! ### Weak curl, Leray-translated charge current, and Maxwell--Lorentz evolution -/

/-- Weak scalar two-dimensional curl `∂₀ A₁ - ∂₁ A₀` of a planar vector potential `A : ℝ² → ℝ²`. -/
noncomputable def weakCurl2D (A : Vec2 → Vec2) (x : Vec2) : ℝ :=
  weakPartial 0 A x 1 - weakPartial 1 A x 0

/-- Definitional unfolding of `weakCurl2D`. -/
theorem weakCurl2D_def (A : Vec2 → Vec2) (x : Vec2) :
    weakCurl2D A x = weakPartial 0 A x 1 - weakPartial 1 A x 0 := by rfl

/-- The weak 2D curl of the zero vector potential vanishes almost everywhere. -/
theorem weakCurl2D_zero_ae : weakCurl2D 0 =ᵐ[volume] 0 := by
  filter_upwards [weakPartial_ae_eq_of_hasWeakPartial (hasWeakPartial_zero 0),
    weakPartial_ae_eq_of_hasWeakPartial (hasWeakPartial_zero 1)] with x hx0 hx1
  simp [weakCurl2D_def, hx0, hx1]

/-- Leray-projected translated charge current `P(ρ(· - q) v)` defined via the inverse unitary
angular-frequency Fourier transform of `e^{i ⟨k, q⟩} ρ̂(k) P(k) v`. -/
noncomputable def lerayTranslateCharge (d : ChargeDensity) (v q : Vec2) (x : Vec2) : Vec2 :=
  realPartVec (MeasureTheory.unitaryAngularFourierInv
    (fun k : Vec2 ↦ Complex.exp (Complex.I * (inner ℝ k q : ℂ)) •
      (d.fourier k • leraySymbol k (ofRealVec v))) x)

/-- Definitional unfolding of `lerayTranslateCharge`. -/
theorem lerayTranslateCharge_def (d : ChargeDensity) (v q : Vec2) (x : Vec2) :
    lerayTranslateCharge d v q x =
      realPartVec (MeasureTheory.unitaryAngularFourierInv
        (fun k : Vec2 ↦ Complex.exp (Complex.I * (inner ℝ k q : ℂ)) •
          (d.fourier k • leraySymbol k (ofRealVec v))) x) := by rfl

/-- At zero particle velocity `v = 0`, the Leray-translated charge current vanishes identically. -/
@[simp]
theorem lerayTranslateCharge_zero_vel (d : ChargeDensity) (q x : Vec2) :
    lerayTranslateCharge d 0 q x = 0 := by
  rw [lerayTranslateCharge_def]
  have hzero : (fun k : Vec2 ↦ Complex.exp (Complex.I * (inner ℝ k q : ℂ)) •
      (d.fourier k • leraySymbol k (ofRealVec 0))) = 0 := by
    ext k i
    have hl : leraySymbol k (ofRealVec 0) = 0 := by
      rw [map_zero, leraySymbol_def]; split_ifs <;> simp
    rw [hl]
    simp
  rw [hzero, MeasureTheory.unitaryAngularFourierInv_zero, map_zero]

/-- Weak phase-space solution predicate for the two-dimensional Maxwell--Lorentz system with an
extended rotating charge: a trajectory `Y : ℝ → PhaseState` lies in `ℰ₀`, is continuous in the
`ℰ₀` norm, satisfies the classical particle ODEs for `(q, p, φ, M)`, and satisfies the weak
transverse Maxwell wave equations tested against all smooth compactly supported planar vector
fields `φ ∈ C_c^∞(ℝ², ℝ²)`. -/
def IsMaxwellLorentzSolution (P : SystemParams) (Y : ℝ → PhaseState) : Prop :=
  (∀ t : ℝ, MemWeightedPhaseSpace 0 (Y t)) ∧
  (∀ t₀ : ℝ, Filter.Tendsto (fun t : ℝ ↦ phaseNorm 0 (Y t - Y t₀)) (𝓝 t₀) (𝓝 0)) ∧
  (∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ (Y s).q) (particleVelocity P (Y t)) t) ∧
  (∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ (Y s).p)
    (WithLp.toLp 2 (fun j : Fin 2 ↦
      (-∫ x : Vec2, inner ℝ ((Y t).A x) (particleVelocity P (Y t)) *
        fderiv ℝ P.charge.ρ (x - (Y t).q) (EuclideanSpace.single j (1 : ℝ))) +
      particleAngularVelocity P (Y t) *
        ∫ x : Vec2, weakCurl2D (Y t).A x * P.charge.momentField (x - (Y t).q) j)) t) ∧
  (∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ (Y s).φ) (particleAngularVelocity P (Y t)) t) ∧
  (∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ (Y s).M) 0 t) ∧
  (∀ (φ : Vec2 → Vec2), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → ∀ t : ℝ,
    HasDerivAt (fun s : ℝ ↦ ∫ x : Vec2, inner ℝ ((Y s).A x) (φ x))
      (∫ x : Vec2, inner ℝ ((Y t).Pi x) (φ x)) t) ∧
  (∀ (φ : Vec2 → Vec2), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → ∀ t : ℝ,
    HasDerivAt (fun s : ℝ ↦ ∫ x : Vec2, inner ℝ ((Y s).Pi x) (φ x))
      ((-(∑ j : Fin 2, ∫ x : Vec2,
          inner ℝ (weakPartial j (Y t).A x) (fderiv ℝ φ x (EuclideanSpace.single j (1 : ℝ))))) -
        particleAngularVelocity P (Y t) *
          ∫ x : Vec2, inner ℝ (rotJ (P.charge.momentField (x - (Y t).q))) (φ x) +
        ∫ x : Vec2, inner ℝ (lerayTranslateCharge P.charge (particleVelocity P (Y t))
          (Y t).q x) (φ x)) t)

/-- Definitional characterization of `IsMaxwellLorentzSolution`. -/
theorem isMaxwellLorentzSolution_iff (P : SystemParams) (Y : ℝ → PhaseState) :
    IsMaxwellLorentzSolution P Y ↔
      (∀ t : ℝ, MemWeightedPhaseSpace 0 (Y t)) ∧
      (∀ t₀ : ℝ, Filter.Tendsto (fun t : ℝ ↦ phaseNorm 0 (Y t - Y t₀)) (𝓝 t₀) (𝓝 0)) ∧
      (∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ (Y s).q) (particleVelocity P (Y t)) t) ∧
      (∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ (Y s).p)
        (WithLp.toLp 2 (fun j : Fin 2 ↦
          (-∫ x : Vec2, inner ℝ ((Y t).A x) (particleVelocity P (Y t)) *
            fderiv ℝ P.charge.ρ (x - (Y t).q) (EuclideanSpace.single j (1 : ℝ))) +
          particleAngularVelocity P (Y t) *
            ∫ x : Vec2, weakCurl2D (Y t).A x * P.charge.momentField (x - (Y t).q) j)) t) ∧
      (∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ (Y s).φ) (particleAngularVelocity P (Y t)) t) ∧
      (∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ (Y s).M) 0 t) ∧
      (∀ (φ : Vec2 → Vec2), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → ∀ t : ℝ,
        HasDerivAt (fun s : ℝ ↦ ∫ x : Vec2, inner ℝ ((Y s).A x) (φ x))
          (∫ x : Vec2, inner ℝ ((Y t).Pi x) (φ x)) t) ∧
      (∀ (φ : Vec2 → Vec2), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → ∀ t : ℝ,
        HasDerivAt (fun s : ℝ ↦ ∫ x : Vec2, inner ℝ ((Y s).Pi x) (φ x))
          ((-(∑ j : Fin 2, ∫ x : Vec2,
              inner ℝ (weakPartial j (Y t).A x)
                (fderiv ℝ φ x (EuclideanSpace.single j (1 : ℝ))))) -
            particleAngularVelocity P (Y t) *
              ∫ x : Vec2, inner ℝ (rotJ (P.charge.momentField (x - (Y t).q))) (φ x) +
            ∫ x : Vec2, inner ℝ (lerayTranslateCharge P.charge (particleVelocity P (Y t))
              (Y t).q x) (φ x)) t) := by rfl

/-- Unconditional non-vacuity witness: the stationary zero state `t ↦ 0` is a weak solution of the
2D Maxwell--Lorentz system. -/
theorem isMaxwellLorentzSolution_zero (P : SystemParams) :
    IsMaxwellLorentzSolution P (fun _ ↦ 0) := by
  have hvel0 : particleVelocity P 0 = 0 := by
    rw [particleVelocity_def]; simp
  have hang0 : particleAngularVelocity P 0 = 0 := by
    rw [particleAngularVelocity_def]; simp
  have hgrad0 : weakGrad (0 : Vec2 → Vec2) =ᵐ[volume] 0 := by
    filter_upwards [weakPartial_ae_eq_of_hasWeakPartial (hasWeakPartial_zero 0),
      weakPartial_ae_eq_of_hasWeakPartial (hasWeakPartial_zero 1)] with x hx0 hx1
    rw [weakGrad_def, hx0, hx1]; rfl
  have hmem0 : MemWeightedPhaseSpace 0 0 := by
    rw [memWeightedPhaseSpace_iff, memWeightedFieldSpace_iff]
    refine ⟨isWeakDivFree_zero, isWeakDivFree_zero, ⟨0, hasWeakPartial_zero 0⟩,
      ⟨0, hasWeakPartial_zero 1⟩, ?_, HasCompactSupport.zero.memPolyWeightedL2 continuous_const 0⟩
    exact (HasCompactSupport.zero.memPolyWeightedL2 continuous_const 0).congr_ae hgrad0.symm
  refine ⟨fun _ ↦ hmem0, fun t₀ ↦ ?_, fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_,
    fun φ _ _ t ↦ ?_, fun φ _ _ t ↦ ?_⟩
  · simp
  · rw [hvel0]; simpa using hasDerivAt_const t (0 : Vec2)
  · have hrhs : WithLp.toLp 2 (fun j : Fin 2 ↦
        (-∫ x : Vec2, inner ℝ ((0 : PhaseState).A x) (particleVelocity P 0) *
          fderiv ℝ P.charge.ρ (x - (0 : PhaseState).q) (EuclideanSpace.single j (1 : ℝ))) +
        particleAngularVelocity P 0 *
          ∫ x : Vec2, weakCurl2D (0 : PhaseState).A x *
            P.charge.momentField (x - (0 : PhaseState).q) j) = 0 := by
      ext j
      simp [hvel0, hang0]
    rw [hrhs]
    simpa using hasDerivAt_const t (0 : Vec2)
  · rw [hang0]; simpa using hasDerivAt_const t (0 : ℝ)
  · simpa using hasDerivAt_const t (0 : ℝ)
  · simpa using hasDerivAt_const t (0 : ℝ)
  · have hwp : ∀ j : Fin 2,
        ∫ x : Vec2, inner ℝ (weakPartial j (0 : Vec2 → Vec2) x)
          (fderiv ℝ φ x (EuclideanSpace.single j (1 : ℝ))) = 0 := fun j ↦ by
      have hae : (fun x : Vec2 ↦ inner ℝ (weakPartial j (0 : Vec2 → Vec2) x)
          (fderiv ℝ φ x (EuclideanSpace.single j (1 : ℝ)))) =ᵐ[volume] 0 := by
        filter_upwards [weakPartial_ae_eq_of_hasWeakPartial (hasWeakPartial_zero j)] with x hx
        simp [hx]
      rw [integral_congr_ae hae]; simp
    have hrhs :
        (-(∑ j : Fin 2, ∫ x : Vec2,
            inner ℝ (weakPartial j (0 : PhaseState).A x)
              (fderiv ℝ φ x (EuclideanSpace.single j (1 : ℝ))))) -
          particleAngularVelocity P 0 *
            ∫ x : Vec2, inner ℝ (rotJ (P.charge.momentField (x - (0 : PhaseState).q))) (φ x) +
          ∫ x : Vec2, inner ℝ (lerayTranslateCharge P.charge (particleVelocity P 0)
            (0 : PhaseState).q x) (φ x) = 0 := by
      simp [PhaseState.zero_A, hwp, hang0, hvel0]
    rw [hrhs]
    simpa using hasDerivAt_const t (0 : ℝ)

end MaxwellLorentz
