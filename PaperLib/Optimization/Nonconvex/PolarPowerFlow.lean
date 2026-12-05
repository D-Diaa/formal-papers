module

public import PaperLib.Optimization.Conic.PolarLift

/-!
# Single-Phase Polar AC Power Flow on $\Pi$-Circuit Networks

Reusable mathematical optimization infrastructure for single-phase polar alternating-current
(AC) power flow on lump-parameter $\Pi$-circuit electrical networks:

1. **Polar voltage phasors (`Optimization.PolarPowerFlow.polarPhasor`)**: Euler representation
   `v * Complex.exp (θ * Complex.I)`, Cartesian real/imaginary projections, Euclidean modulus,
   Hermitian conjugate product, Jabr polar-lift bridge, and cosine-law identity for squared phasor
   voltage drops `‖polarPhasor v₁ θ₁ - polarPhasor v₂ θ₂‖ ^ 2`.
2. **Single-phase $\Pi$-circuit complex and polar branch flows**: complex branch current
   `piBranchCurrent` and sending-end complex apparent power `piBranchComplexPower`, trigonometric
   polar active and reactive branch flows `polarActiveFlow` and `polarReactiveFlow`, exact
   Ohm--Tellegen real/imaginary equivalence, reverse-direction formulas, and linear representations
   in Jabr's conic polar-lift coordinates (`ProperCone.polarLiftDiag`, `ProperCone.polarLiftCos`,
   `ProperCone.polarLiftSin`).
3. **Bidirectional branch loss, charging, lossless skew-symmetry, and gauge invariance**:
   bidirectional active branch loss `g * ‖polarPhasor vSrc θSrc - polarPhasor vDst θDst‖ ^ 2`,
   passive nonnegativity under `0 ≤ g`, lossless skew-symmetry at `g = 0`, bidirectional reactive
   series-plus-charging balance, and uniform phase-shift gauge invariance.
4. **Multi-bus $\Pi$-circuit grids (`Optimization.PolarPowerFlow.PiCircuitGrid`)**: directed
   multigraph $\Pi$-circuit networks with nodal shunt admittances, directed branch flow helpers,
   nodal active/reactive/complex injections, global active and reactive conservation, passive loss
   nonnegativity, lossless global zero-sum balance, slack-bus active injection recovery,
   incident-neighborhood locality, and exact zonal cut-flow decomposition.
5. **Concrete benchmark and sharpness witnesses**: non-degenerate two-bus (`Fin 2`) and three-bus
   (`Fin 3`) passive inductive $\Pi$-circuit benchmarks with strictly positive power transfers and
   Ohmic losses, plus a negative-conductance sharpness counterexample refuting global active-power
   nonnegativity when `0 ≤ g` is omitted.

## Main declarations

- `Optimization.PolarPowerFlow.polarPhasor`, `Optimization.PolarPowerFlow.norm_polarPhasor_eq_abs`,
  `Optimization.PolarPowerFlow.norm_polarPhasor`,
  `Optimization.PolarPowerFlow.polarPhasor_add_angle`,
  `Optimization.PolarPowerFlow.polarPhasor_mul_star`,
  `Optimization.PolarPowerFlow.norm_sq_polarPhasor_sub`.
- `Optimization.PolarPowerFlow.piBranchCurrent`, `Optimization.PolarPowerFlow.piBranchComplexPower`,
  `Optimization.PolarPowerFlow.polarActiveFlow`, `Optimization.PolarPowerFlow.polarReactiveFlow`,
  `Optimization.PolarPowerFlow.re_piBranchComplexPower_eq_polarActiveFlow`,
  `Optimization.PolarPowerFlow.im_piBranchComplexPower_eq_polarReactiveFlow`,
  `Optimization.PolarPowerFlow.polarActiveFlow_swap`,
  `Optimization.PolarPowerFlow.polarReactiveFlow_swap`,
  `Optimization.PolarPowerFlow.polarActiveFlow_eq_polarLift`,
  `Optimization.PolarPowerFlow.polarReactiveFlow_eq_polarLift`.
- `Optimization.PolarPowerFlow.polarActiveFlow_add_swap`,
  `Optimization.PolarPowerFlow.polarActiveFlow_add_swap_eq_norm_sq`,
  `Optimization.PolarPowerFlow.polarActiveFlow_add_swap_nonneg`,
  `Optimization.PolarPowerFlow.polarActiveFlow_swap_of_lossless`,
  `Optimization.PolarPowerFlow.polarReactiveFlow_add_swap`,
  `Optimization.PolarPowerFlow.polarActiveFlow_shift_angle`,
  `Optimization.PolarPowerFlow.polarReactiveFlow_shift_angle`.
- `Optimization.PolarPowerFlow.PiCircuitGrid`, `PiCircuitGrid.branchActiveFrom`,
  `PiCircuitGrid.branchActiveTo`, `PiCircuitGrid.branchReactiveFrom`,
  `PiCircuitGrid.branchReactiveTo`, `PiCircuitGrid.nodalActiveInj`,
  `PiCircuitGrid.nodalReactiveInj`, `PiCircuitGrid.nodalComplexInj`,
  `PiCircuitGrid.re_nodalComplexInj_eq_nodalActiveInj`,
  `PiCircuitGrid.im_nodalComplexInj_eq_nodalReactiveInj`,
  `PiCircuitGrid.sum_nodalActiveInj`, `PiCircuitGrid.sum_nodalActiveInj_nonneg`,
  `PiCircuitGrid.sum_nodalActiveInj_eq_zero_of_lossless`, `PiCircuitGrid.sum_nodalReactiveInj`,
  `PiCircuitGrid.nodalActiveInj_shift_angle`, `PiCircuitGrid.nodalReactiveInj_shift_angle`,
  `PiCircuitGrid.nodalActiveInj_eq_of_incident_eq`,
  `PiCircuitGrid.nodalReactiveInj_eq_of_incident_eq`, `PiCircuitGrid.sum_zone_nodalActiveInj`,
  `PiCircuitGrid.sum_zone_nodalActiveInj_tieLine_decomp`.
- `Optimization.PolarPowerFlow.twoBusPassiveGrid`,
  `Optimization.PolarPowerFlow.twoBusPassiveGrid_witness`,
  `Optimization.PolarPowerFlow.threeBusPassiveGrid`,
  `Optimization.PolarPowerFlow.threeBusPassiveGrid_witness`,
  `Optimization.PolarPowerFlow.negConductanceGrid`,
  `Optimization.PolarPowerFlow.sum_nodalActiveInj_neg_of_neg_conductance_witness`.
-/

@[expose] public section

namespace Optimization.PolarPowerFlow

/-! ### 1. Polar voltage phasors and phasor voltage-drop geometry -/

section PolarPhasor

/-- Complex polar voltage phasor `v * exp(i θ)` associated with real voltage amplitude `v` and
phase angle `θ`. -/
noncomputable def polarPhasor (v θ : ℝ) : ℂ := v * Complex.exp (θ * Complex.I)

lemma polarPhasor_def : polarPhasor = fun v θ : ℝ ↦ (v : ℂ) * Complex.exp (θ * Complex.I) := rfl

@[simp, grind =] lemma polarPhasor_re (v θ : ℝ) : (polarPhasor v θ).re = v * Real.cos θ := by
  rw [polarPhasor, Complex.exp_mul_I]; simp [Complex.cos_ofReal_re, Complex.sin_ofReal_im]

@[simp, grind =] lemma polarPhasor_im (v θ : ℝ) : (polarPhasor v θ).im = v * Real.sin θ := by
  rw [polarPhasor, Complex.exp_mul_I]; simp [Complex.sin_ofReal_re, Complex.cos_ofReal_im]

@[simp, grind =] lemma polarPhasor_zero_left (θ : ℝ) : polarPhasor 0 θ = 0 := by simp [polarPhasor]

@[simp, grind =] lemma polarPhasor_zero_right (v : ℝ) : polarPhasor v 0 = v := by simp [polarPhasor]

@[simp, grind =] lemma polarPhasor_neg_left (v θ : ℝ) :
    polarPhasor (-v) θ = -polarPhasor v θ := by simp [polarPhasor]

/-- Complex conjugation of `polarPhasor v θ` negates the phase angle `θ`. -/
theorem star_polarPhasor (v θ : ℝ) : star (polarPhasor v θ) = polarPhasor v (-θ) := by
  apply Complex.ext <;> simp

/-- Euclidean norm of `polarPhasor v θ` equals `|v|`. -/
theorem norm_polarPhasor_eq_abs (v θ : ℝ) : ‖polarPhasor v θ‖ = |v| := by
  rw [polarPhasor, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_exp_ofReal_mul_I, mul_one]

/-- For nonnegative voltage magnitude `0 ≤ v`, the Euclidean norm of `polarPhasor v θ` is `v`. -/
theorem norm_polarPhasor {v : ℝ} (hv : 0 ≤ v) (θ : ℝ) : ‖polarPhasor v θ‖ = v := by
  rw [norm_polarPhasor_eq_abs, abs_of_nonneg hv]

/-- Squared Euclidean norm of `polarPhasor v θ` equals `v ^ 2` unconditionally. -/
@[simp, grind =] theorem norm_sq_polarPhasor (v θ : ℝ) : ‖polarPhasor v θ‖ ^ 2 = v ^ 2 := by
  rw [norm_polarPhasor_eq_abs, sq_abs]

/-- Phase-angle addition multiplies `polarPhasor v θ` by the unit rotation `exp(i α)`. -/
theorem polarPhasor_add_angle (v θ α : ℝ) :
    polarPhasor v (θ + α) = polarPhasor v θ * Complex.exp (α * Complex.I) := by
  rw [polarPhasor, polarPhasor, Complex.ofReal_add, add_mul, Complex.exp_add, mul_assoc]

/-- `2π`-periodicity of `polarPhasor v θ` in the phase angle `θ`. -/
theorem polarPhasor_add_two_pi (v θ : ℝ) :
    polarPhasor v (θ + 2 * Real.pi) = polarPhasor v θ := by
  apply Complex.ext <;> simp [Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- Hermitian product `polarPhasor v₁ θ₁ * star (polarPhasor v₂ θ₂)` in terms of the relative
phase difference `θ₁ - θ₂`. -/
theorem polarPhasor_mul_star (v₁ v₂ θ₁ θ₂ : ℝ) :
    polarPhasor v₁ θ₁ * star (polarPhasor v₂ θ₂) =
      ⟨v₁ * v₂ * Real.cos (θ₁ - θ₂), v₁ * v₂ * Real.sin (θ₁ - θ₂)⟩ := by
  apply Complex.ext
  · simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
      polarPhasor_re, polarPhasor_im, Real.cos_sub]
    ring
  · simp only [Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
      polarPhasor_re, polarPhasor_im, Real.sin_sub]
    ring

/-- Connection between `polarPhasor v₁ θ₁ * star (polarPhasor v₂ θ₂)` and Jabr's conic off-diagonal
lifting coordinates `ProperCone.polarLiftCos` and `ProperCone.polarLiftSin`. -/
theorem polarPhasor_mul_star_eq_polarLift (v₁ v₂ θ₁ θ₂ : ℝ) :
    polarPhasor v₁ θ₁ * star (polarPhasor v₂ θ₂) =
      ⟨ProperCone.polarLiftCos v₁ v₂ θ₁ θ₂, -ProperCone.polarLiftSin v₁ v₂ θ₁ θ₂⟩ := by
  rw [polarPhasor_mul_star]; simp

/-- **Cosine law for squared phasor voltage drops**: the squared Euclidean norm of
`polarPhasor v₁ θ₁ - polarPhasor v₂ θ₂` equals
`v₁ ^ 2 + v₂ ^ 2 - 2 * v₁ * v₂ * Real.cos (θ₁ - θ₂)`. -/
theorem norm_sq_polarPhasor_sub (v₁ v₂ θ₁ θ₂ : ℝ) :
    ‖polarPhasor v₁ θ₁ - polarPhasor v₂ θ₂‖ ^ 2 =
      v₁ ^ 2 + v₂ ^ 2 - 2 * v₁ * v₂ * Real.cos (θ₁ - θ₂) := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, polarPhasor_re, polarPhasor_im, Real.cos_sub]
  have h1 : Real.cos θ₁ ^ 2 + Real.sin θ₁ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ₁
  have h2 : Real.cos θ₂ ^ 2 + Real.sin θ₂ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ₂
  linear_combination v₁ ^ 2 * h1 + v₂ ^ 2 * h2

end PolarPhasor

/-! ### 2. Single-phase $\Pi$-circuit complex and polar branch power flows -/

section BranchPowerFlow

/-- Complex branch current leaving the sending bus (`uSrc`) toward the receiving bus (`uDst`)
across a single-phase $\Pi$-circuit with series admittance `g + i b` and total line-charging
susceptance `bc` (split equally into `i (bc / 2)` at each end). -/
noncomputable def piBranchCurrent (g b bc : ℝ) (uSrc uDst : ℂ) : ℂ :=
  ⟨g, b⟩ * (uSrc - uDst) + ⟨0, bc / 2⟩ * uSrc

lemma piBranchCurrent_def (g b bc : ℝ) (uSrc uDst : ℂ) :
    piBranchCurrent g b bc uSrc uDst = ⟨g, b⟩ * (uSrc - uDst) + ⟨0, bc / 2⟩ * uSrc := rfl

@[simp, grind =] lemma piBranchCurrent_zero (g b bc : ℝ) :
    piBranchCurrent g b bc 0 0 = 0 := by simp [piBranchCurrent]

@[simp, grind =] lemma piBranchCurrent_self_of_zero_charging (g b : ℝ) (u : ℂ) :
    piBranchCurrent g b 0 u u = 0 := by apply Complex.ext <;> simp [piBranchCurrent]

/-- Sending-end complex apparent power `uSrc * star (piBranchCurrent g b bc uSrc uDst)` injected
into a $\Pi$-circuit branch from `uSrc` toward `uDst`. -/
noncomputable def piBranchComplexPower (g b bc : ℝ) (uSrc uDst : ℂ) : ℂ :=
  uSrc * star (piBranchCurrent g b bc uSrc uDst)

lemma piBranchComplexPower_def (g b bc : ℝ) (uSrc uDst : ℂ) :
    piBranchComplexPower g b bc uSrc uDst = uSrc * star (piBranchCurrent g b bc uSrc uDst) := rfl

@[simp, grind =] lemma piBranchComplexPower_zero_src (g b bc : ℝ) (uDst : ℂ) :
    piBranchComplexPower g b bc 0 uDst = 0 := by simp [piBranchComplexPower]

@[simp, grind =] lemma piBranchComplexPower_self_of_zero_charging (g b : ℝ) (u : ℂ) :
    piBranchComplexPower g b 0 u u = 0 := by simp [piBranchComplexPower]

/-- Polar trigonometric active branch power flow leaving the sending bus across a $\Pi$-circuit
with series conductance `g` and series susceptance `b`. -/
noncomputable def polarActiveFlow (g b vSrc vDst θSrc θDst : ℝ) : ℝ :=
  g * vSrc ^ 2 - g * vSrc * vDst * Real.cos (θSrc - θDst) -
    b * vSrc * vDst * Real.sin (θSrc - θDst)

lemma polarActiveFlow_def (g b vSrc vDst θSrc θDst : ℝ) :
    polarActiveFlow g b vSrc vDst θSrc θDst =
      g * vSrc ^ 2 - g * vSrc * vDst * Real.cos (θSrc - θDst) -
        b * vSrc * vDst * Real.sin (θSrc - θDst) := rfl

@[simp, grind =] lemma polarActiveFlow_zero_left (g b vDst θSrc θDst : ℝ) :
    polarActiveFlow g b 0 vDst θSrc θDst = 0 := by simp [polarActiveFlow]

@[simp, grind =] lemma polarActiveFlow_zero_right (g b vSrc θSrc θDst : ℝ) :
    polarActiveFlow g b vSrc 0 θSrc θDst = g * vSrc ^ 2 := by simp [polarActiveFlow]

@[simp, grind =] lemma polarActiveFlow_self (g b v θ : ℝ) :
    polarActiveFlow g b v v θ θ = 0 := by
  simp only [polarActiveFlow, sub_self, Real.cos_zero, Real.sin_zero]; ring

/-- Polar trigonometric reactive branch power flow leaving the sending bus across a $\Pi$-circuit
with series conductance `g`, series susceptance `b`, and total line-charging susceptance `bc`. -/
noncomputable def polarReactiveFlow (g b bc vSrc vDst θSrc θDst : ℝ) : ℝ :=
  -(b + bc / 2) * vSrc ^ 2 + b * vSrc * vDst * Real.cos (θSrc - θDst) -
    g * vSrc * vDst * Real.sin (θSrc - θDst)

lemma polarReactiveFlow_def (g b bc vSrc vDst θSrc θDst : ℝ) :
    polarReactiveFlow g b bc vSrc vDst θSrc θDst =
      -(b + bc / 2) * vSrc ^ 2 + b * vSrc * vDst * Real.cos (θSrc - θDst) -
        g * vSrc * vDst * Real.sin (θSrc - θDst) := rfl

@[simp, grind =] lemma polarReactiveFlow_zero_left (g b bc vDst θSrc θDst : ℝ) :
    polarReactiveFlow g b bc 0 vDst θSrc θDst = 0 := by simp [polarReactiveFlow]

@[simp, grind =] lemma polarReactiveFlow_zero_right (g b bc vSrc θSrc θDst : ℝ) :
    polarReactiveFlow g b bc vSrc 0 θSrc θDst = -(b + bc / 2) * vSrc ^ 2 := by
  simp [polarReactiveFlow]

@[simp, grind =] lemma polarReactiveFlow_self_of_zero_charging (g b v θ : ℝ) :
    polarReactiveFlow g b 0 v v θ θ = 0 := by
  simp only [polarReactiveFlow, zero_div, add_zero, sub_self, Real.cos_zero, Real.sin_zero]; ring

/-- **Exact complex-to-polar active power equivalence**: the real part of the sending-end complex
branch apparent power on polar voltage phasors equals `polarActiveFlow`. -/
theorem re_piBranchComplexPower_eq_polarActiveFlow (g b bc vSrc vDst θSrc θDst : ℝ) :
    (piBranchComplexPower g b bc (polarPhasor vSrc θSrc) (polarPhasor vDst θDst)).re =
      polarActiveFlow g b vSrc vDst θSrc θDst := by
  rw [piBranchComplexPower_def, piBranchCurrent_def, polarActiveFlow_def]
  simp only [star_add, star_mul', star_sub, Complex.star_def, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.conj_re,
    Complex.conj_im, polarPhasor_re, polarPhasor_im, Real.cos_sub, Real.sin_sub]
  have h1 : Real.cos θSrc ^ 2 + Real.sin θSrc ^ 2 = 1 := Real.cos_sq_add_sin_sq θSrc
  linear_combination g * vSrc ^ 2 * h1

/-- **Exact complex-to-polar reactive power equivalence**: the imaginary part of the sending-end
complex branch apparent power on polar voltage phasors equals `polarReactiveFlow`. -/
theorem im_piBranchComplexPower_eq_polarReactiveFlow (g b bc vSrc vDst θSrc θDst : ℝ) :
    (piBranchComplexPower g b bc (polarPhasor vSrc θSrc) (polarPhasor vDst θDst)).im =
      polarReactiveFlow g b bc vSrc vDst θSrc θDst := by
  rw [piBranchComplexPower_def, piBranchCurrent_def, polarReactiveFlow_def]
  simp only [star_add, star_mul', star_sub, Complex.star_def, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.conj_re,
    Complex.conj_im, polarPhasor_re, polarPhasor_im, Real.cos_sub, Real.sin_sub]
  have h1 : Real.cos θSrc ^ 2 + Real.sin θSrc ^ 2 = 1 := Real.cos_sq_add_sin_sq θSrc
  linear_combination -(b + bc / 2) * vSrc ^ 2 * h1

/-- Bundled complex decomposition of `piBranchComplexPower` on polar voltage phasors into
`⟨polarActiveFlow, polarReactiveFlow⟩`. -/
theorem piBranchComplexPower_polarPhasor (g b bc vSrc vDst θSrc θDst : ℝ) :
    piBranchComplexPower g b bc (polarPhasor vSrc θSrc) (polarPhasor vDst θDst) =
      ⟨polarActiveFlow g b vSrc vDst θSrc θDst, polarReactiveFlow g b bc vSrc vDst θSrc θDst⟩ :=
  Complex.ext (re_piBranchComplexPower_eq_polarActiveFlow g b bc vSrc vDst θSrc θDst)
    (im_piBranchComplexPower_eq_polarReactiveFlow g b bc vSrc vDst θSrc θDst)

/-- Squared apparent-power modulus identity on polar voltage phasors:
`‖S_Π‖ ^ 2 = P_Π ^ 2 + Q_Π ^ 2`. -/
theorem norm_sq_piBranchComplexPower_polarPhasor (g b bc vSrc vDst θSrc θDst : ℝ) :
    ‖piBranchComplexPower g b bc (polarPhasor vSrc θSrc) (polarPhasor vDst θDst)‖ ^ 2 =
      polarActiveFlow g b vSrc vDst θSrc θDst ^ 2 +
        polarReactiveFlow g b bc vSrc vDst θSrc θDst ^ 2 := by
  rw [piBranchComplexPower_polarPhasor, Complex.sq_norm, Complex.normSq_mk, sq, sq]

/-- **Reverse-direction active branch flow identity** expressed in terms of the forward angle
difference `θSrc - θDst`. -/
theorem polarActiveFlow_swap (g b vSrc vDst θSrc θDst : ℝ) :
    polarActiveFlow g b vDst vSrc θDst θSrc =
      g * vDst ^ 2 - g * vSrc * vDst * Real.cos (θSrc - θDst) +
        b * vSrc * vDst * Real.sin (θSrc - θDst) := by
  rw [polarActiveFlow_def, show θDst - θSrc = -(θSrc - θDst) by ring, Real.cos_neg, Real.sin_neg]
  ring

/-- **Reverse-direction reactive branch flow identity** expressed in terms of the forward angle
difference `θSrc - θDst`. -/
theorem polarReactiveFlow_swap (g b bc vSrc vDst θSrc θDst : ℝ) :
    polarReactiveFlow g b bc vDst vSrc θDst θSrc =
      -(b + bc / 2) * vDst ^ 2 + b * vSrc * vDst * Real.cos (θSrc - θDst) +
        g * vSrc * vDst * Real.sin (θSrc - θDst) := by
  rw [polarReactiveFlow_def, show θDst - θSrc = -(θSrc - θDst) by ring, Real.cos_neg, Real.sin_neg]
  ring

/-- **Jabr conic polar-lift representation of active branch flow**: `polarActiveFlow` is linear in
`ProperCone.polarLiftDiag`, `ProperCone.polarLiftCos`, and `ProperCone.polarLiftSin`. -/
theorem polarActiveFlow_eq_polarLift (g b vSrc vDst θSrc θDst : ℝ) :
    polarActiveFlow g b vSrc vDst θSrc θDst =
      g * ProperCone.polarLiftDiag vSrc -
        g * ProperCone.polarLiftCos vSrc vDst θSrc θDst +
        b * ProperCone.polarLiftSin vSrc vDst θSrc θDst := by
  rw [polarActiveFlow_def, ProperCone.polarLiftDiag_apply, ProperCone.polarLiftCos_apply,
    ProperCone.polarLiftSin_apply]
  ring

/-- **Jabr conic polar-lift representation of reactive branch flow**: `polarReactiveFlow` is linear
in `ProperCone.polarLiftDiag`, `ProperCone.polarLiftCos`, and `ProperCone.polarLiftSin`. -/
theorem polarReactiveFlow_eq_polarLift (g b bc vSrc vDst θSrc θDst : ℝ) :
    polarReactiveFlow g b bc vSrc vDst θSrc θDst =
      -(b + bc / 2) * ProperCone.polarLiftDiag vSrc +
        b * ProperCone.polarLiftCos vSrc vDst θSrc θDst +
        g * ProperCone.polarLiftSin vSrc vDst θSrc θDst := by
  rw [polarReactiveFlow_def, ProperCone.polarLiftDiag_apply, ProperCone.polarLiftCos_apply,
    ProperCone.polarLiftSin_apply]
  ring

/-- **Bidirectional active branch loss (cosine-law form)**: summing sending-end and receiving-end
active power flows cancels susceptance terms and yields
`g * (vSrc ^ 2 + vDst ^ 2 - 2 * vSrc * vDst * Real.cos (θSrc - θDst))`. -/
theorem polarActiveFlow_add_swap (g b vSrc vDst θSrc θDst : ℝ) :
    polarActiveFlow g b vSrc vDst θSrc θDst + polarActiveFlow g b vDst vSrc θDst θSrc =
      g * (vSrc ^ 2 + vDst ^ 2 - 2 * vSrc * vDst * Real.cos (θSrc - θDst)) := by
  rw [polarActiveFlow_def, polarActiveFlow_swap]; ring

/-- **Bidirectional active branch loss (phasor norm-squared form)**: summing sending-end and
receiving-end active flows equals `g * ‖polarPhasor vSrc θSrc - polarPhasor vDst θDst‖ ^ 2`. -/
theorem polarActiveFlow_add_swap_eq_norm_sq (g b vSrc vDst θSrc θDst : ℝ) :
    polarActiveFlow g b vSrc vDst θSrc θDst + polarActiveFlow g b vDst vSrc θDst θSrc =
      g * ‖polarPhasor vSrc θSrc - polarPhasor vDst θDst‖ ^ 2 := by
  rw [polarActiveFlow_add_swap, norm_sq_polarPhasor_sub]

/-- For passive series conductance `0 ≤ g`, the bidirectional active branch power loss is
nonnegative. -/
theorem polarActiveFlow_add_swap_nonneg {g : ℝ} (hg : 0 ≤ g) (b vSrc vDst θSrc θDst : ℝ) :
    0 ≤ polarActiveFlow g b vSrc vDst θSrc θDst + polarActiveFlow g b vDst vSrc θDst θSrc := by
  rw [polarActiveFlow_add_swap_eq_norm_sq]
  exact mul_nonneg hg (sq_nonneg _)

/-- On a lossless branch (`g = 0`), active power flow reduces to the pure sine transfer law
`-b * vSrc * vDst * Real.sin (θSrc - θDst)`. -/
theorem polarActiveFlow_zero_conductance (b vSrc vDst θSrc θDst : ℝ) :
    polarActiveFlow 0 b vSrc vDst θSrc θDst = -b * vSrc * vDst * Real.sin (θSrc - θDst) := by
  rw [polarActiveFlow_def]; ring

/-- **Lossless active-flow skew-symmetry**: when `g = 0`, reversing branch orientation negates
`polarActiveFlow`. -/
theorem polarActiveFlow_swap_of_lossless (b vSrc vDst θSrc θDst : ℝ) :
    polarActiveFlow 0 b vDst vSrc θDst θSrc = -polarActiveFlow 0 b vSrc vDst θSrc θDst := by
  rw [polarActiveFlow_swap, polarActiveFlow_def]; ring

/-- **Bidirectional reactive series-plus-charging balance**: summing opposite-direction reactive
branch flows cancels series conductance terms and decomposes into series reactive absorption plus
shunt line charging. -/
theorem polarReactiveFlow_add_swap (g b bc vSrc vDst θSrc θDst : ℝ) :
    polarReactiveFlow g b bc vSrc vDst θSrc θDst + polarReactiveFlow g b bc vDst vSrc θDst θSrc =
      -b * ‖polarPhasor vSrc θSrc - polarPhasor vDst θDst‖ ^ 2 -
        (bc / 2) * (vSrc ^ 2 + vDst ^ 2) := by
  rw [polarReactiveFlow_def, polarReactiveFlow_swap, norm_sq_polarPhasor_sub]; ring

/-- **Angle-shift gauge invariance of polar active branch flow**: shifting both endpoint phase
angles by a common offset `α` leaves `polarActiveFlow` unchanged. -/
theorem polarActiveFlow_shift_angle (g b vSrc vDst θSrc θDst α : ℝ) :
    polarActiveFlow g b vSrc vDst (θSrc + α) (θDst + α) =
      polarActiveFlow g b vSrc vDst θSrc θDst := by
  rw [polarActiveFlow_def, polarActiveFlow_def, add_sub_add_right_eq_sub]

/-- **Angle-shift gauge invariance of polar reactive branch flow**: shifting both endpoint phase
angles by a common offset `α` leaves `polarReactiveFlow` unchanged. -/
theorem polarReactiveFlow_shift_angle (g b bc vSrc vDst θSrc θDst α : ℝ) :
    polarReactiveFlow g b bc vSrc vDst (θSrc + α) (θDst + α) =
      polarReactiveFlow g b bc vSrc vDst θSrc θDst := by
  rw [polarReactiveFlow_def, polarReactiveFlow_def, add_sub_add_right_eq_sub]

end BranchPowerFlow

/-! ### 3. Multi-bus $\Pi$-circuit grids and nodal/global power conservation -/

/-- A multi-bus single-phase $\Pi$-circuit electrical grid over vertex type `Bus` and directed
multigraph edge type `Branch` (supporting parallel circuits and self-loops). -/
@[ext]
structure PiCircuitGrid (Bus Branch : Type*) where
  /-- Sending (source) bus endpoint of each directed branch. -/
  src : Branch → Bus
  /-- Receiving (destination) bus endpoint of each directed branch. -/
  dst : Branch → Bus
  /-- Branch series conductance `g_e` (real part of series admittance `g_e + i b_e`). -/
  g : Branch → ℝ
  /-- Branch series susceptance `b_e` (imaginary part of series admittance `g_e + i b_e`). -/
  b : Branch → ℝ
  /-- Total branch shunt line-charging susceptance `bc_e`, split equally (`bc_e / 2`) at `src e`
  and `dst e`. -/
  bc : Branch → ℝ
  /-- Nodal shunt conductance `gShunt_i` connecting bus `i` to ground. -/
  gShunt : Bus → ℝ
  /-- Nodal shunt susceptance `bShunt_i` connecting bus `i` to ground. -/
  bShunt : Bus → ℝ

namespace PiCircuitGrid

section DirectedFlows

variable {Bus Branch : Type*}

/-- Sending-end ("from") active power flow on branch `e` leaving `grid.src e` toward
`grid.dst e`. -/
noncomputable def branchActiveFrom (grid : PiCircuitGrid Bus Branch) (v θ : Bus → ℝ)
    (e : Branch) : ℝ :=
  polarActiveFlow (grid.g e) (grid.b e) (v (grid.src e)) (v (grid.dst e))
    (θ (grid.src e)) (θ (grid.dst e))

lemma branchActiveFrom_def (grid : PiCircuitGrid Bus Branch) (v θ : Bus → ℝ) :
    grid.branchActiveFrom v θ = fun e ↦ polarActiveFlow (grid.g e) (grid.b e)
      (v (grid.src e)) (v (grid.dst e)) (θ (grid.src e)) (θ (grid.dst e)) := rfl

@[simp, grind =] lemma branchActiveFrom_apply (grid : PiCircuitGrid Bus Branch) (v θ : Bus → ℝ)
    (e : Branch) : grid.branchActiveFrom v θ e = polarActiveFlow (grid.g e) (grid.b e)
      (v (grid.src e)) (v (grid.dst e)) (θ (grid.src e)) (θ (grid.dst e)) := rfl

/-- Receiving-end ("to") active power flow on branch `e` leaving `grid.dst e` toward
`grid.src e`. -/
noncomputable def branchActiveTo (grid : PiCircuitGrid Bus Branch) (v θ : Bus → ℝ)
    (e : Branch) : ℝ :=
  polarActiveFlow (grid.g e) (grid.b e) (v (grid.dst e)) (v (grid.src e))
    (θ (grid.dst e)) (θ (grid.src e))

lemma branchActiveTo_def (grid : PiCircuitGrid Bus Branch) (v θ : Bus → ℝ) :
    grid.branchActiveTo v θ = fun e ↦ polarActiveFlow (grid.g e) (grid.b e)
      (v (grid.dst e)) (v (grid.src e)) (θ (grid.dst e)) (θ (grid.src e)) := rfl

@[simp, grind =] lemma branchActiveTo_apply (grid : PiCircuitGrid Bus Branch) (v θ : Bus → ℝ)
    (e : Branch) : grid.branchActiveTo v θ e = polarActiveFlow (grid.g e) (grid.b e)
      (v (grid.dst e)) (v (grid.src e)) (θ (grid.dst e)) (θ (grid.src e)) := rfl

/-- Sending-end ("from") reactive power flow on branch `e` leaving `grid.src e` toward
`grid.dst e`. -/
noncomputable def branchReactiveFrom (grid : PiCircuitGrid Bus Branch) (v θ : Bus → ℝ)
    (e : Branch) : ℝ :=
  polarReactiveFlow (grid.g e) (grid.b e) (grid.bc e) (v (grid.src e)) (v (grid.dst e))
    (θ (grid.src e)) (θ (grid.dst e))

lemma branchReactiveFrom_def (grid : PiCircuitGrid Bus Branch) (v θ : Bus → ℝ) :
    grid.branchReactiveFrom v θ = fun e ↦ polarReactiveFlow (grid.g e) (grid.b e) (grid.bc e)
      (v (grid.src e)) (v (grid.dst e)) (θ (grid.src e)) (θ (grid.dst e)) := rfl

@[simp, grind =] lemma branchReactiveFrom_apply (grid : PiCircuitGrid Bus Branch) (v θ : Bus → ℝ)
    (e : Branch) : grid.branchReactiveFrom v θ e = polarReactiveFlow (grid.g e) (grid.b e)
      (grid.bc e) (v (grid.src e)) (v (grid.dst e)) (θ (grid.src e)) (θ (grid.dst e)) := rfl

/-- Receiving-end ("to") reactive power flow on branch `e` leaving `grid.dst e` toward
`grid.src e`. -/
noncomputable def branchReactiveTo (grid : PiCircuitGrid Bus Branch) (v θ : Bus → ℝ)
    (e : Branch) : ℝ :=
  polarReactiveFlow (grid.g e) (grid.b e) (grid.bc e) (v (grid.dst e)) (v (grid.src e))
    (θ (grid.dst e)) (θ (grid.src e))

lemma branchReactiveTo_def (grid : PiCircuitGrid Bus Branch) (v θ : Bus → ℝ) :
    grid.branchReactiveTo v θ = fun e ↦ polarReactiveFlow (grid.g e) (grid.b e) (grid.bc e)
      (v (grid.dst e)) (v (grid.src e)) (θ (grid.dst e)) (θ (grid.src e)) := rfl

@[simp, grind =] lemma branchReactiveTo_apply (grid : PiCircuitGrid Bus Branch) (v θ : Bus → ℝ)
    (e : Branch) : grid.branchReactiveTo v θ e = polarReactiveFlow (grid.g e) (grid.b e)
      (grid.bc e) (v (grid.dst e)) (v (grid.src e)) (θ (grid.dst e)) (θ (grid.src e)) := rfl

/-- Bidirectional active branch loss on branch `e`:
`branchActiveFrom + branchActiveTo = g_e * ‖u(src e) - u(dst e)‖ ^ 2`. -/
theorem branchActiveFrom_add_branchActiveTo (grid : PiCircuitGrid Bus Branch) (v θ : Bus → ℝ)
    (e : Branch) :
    grid.branchActiveFrom v θ e + grid.branchActiveTo v θ e =
      grid.g e *
        ‖polarPhasor (v (grid.src e)) (θ (grid.src e)) -
          polarPhasor (v (grid.dst e)) (θ (grid.dst e))‖ ^ 2 :=
  polarActiveFlow_add_swap_eq_norm_sq (grid.g e) (grid.b e)
    (v (grid.src e)) (v (grid.dst e)) (θ (grid.src e)) (θ (grid.dst e))

/-- Bidirectional reactive branch balance on branch `e`. -/
theorem branchReactiveFrom_add_branchReactiveTo (grid : PiCircuitGrid Bus Branch) (v θ : Bus → ℝ)
    (e : Branch) :
    grid.branchReactiveFrom v θ e + grid.branchReactiveTo v θ e =
      -grid.b e *
        ‖polarPhasor (v (grid.src e)) (θ (grid.src e)) -
          polarPhasor (v (grid.dst e)) (θ (grid.dst e))‖ ^ 2 -
        (grid.bc e / 2) * (v (grid.src e) ^ 2 + v (grid.dst e) ^ 2) :=
  polarReactiveFlow_add_swap (grid.g e) (grid.b e) (grid.bc e)
    (v (grid.src e)) (v (grid.dst e)) (θ (grid.src e)) (θ (grid.dst e))

/-- Endpoint-agreement locality for `PiCircuitGrid.branchActiveFrom`. -/
theorem branchActiveFrom_eq_of_endpoints_eq (grid : PiCircuitGrid Bus Branch)
    {v₁ v₂ θ₁ θ₂ : Bus → ℝ} {e : Branch}
    (hvSrc : v₁ (grid.src e) = v₂ (grid.src e)) (hvDst : v₁ (grid.dst e) = v₂ (grid.dst e))
    (hθSrc : θ₁ (grid.src e) = θ₂ (grid.src e)) (hθDst : θ₁ (grid.dst e) = θ₂ (grid.dst e)) :
    grid.branchActiveFrom v₁ θ₁ e = grid.branchActiveFrom v₂ θ₂ e := by
  simp only [branchActiveFrom_apply, hvSrc, hvDst, hθSrc, hθDst]

/-- Endpoint-agreement locality for `PiCircuitGrid.branchActiveTo`. -/
theorem branchActiveTo_eq_of_endpoints_eq (grid : PiCircuitGrid Bus Branch)
    {v₁ v₂ θ₁ θ₂ : Bus → ℝ} {e : Branch}
    (hvSrc : v₁ (grid.src e) = v₂ (grid.src e)) (hvDst : v₁ (grid.dst e) = v₂ (grid.dst e))
    (hθSrc : θ₁ (grid.src e) = θ₂ (grid.src e)) (hθDst : θ₁ (grid.dst e) = θ₂ (grid.dst e)) :
    grid.branchActiveTo v₁ θ₁ e = grid.branchActiveTo v₂ θ₂ e := by
  simp only [branchActiveTo_apply, hvSrc, hvDst, hθSrc, hθDst]

/-- Endpoint-agreement locality for `PiCircuitGrid.branchReactiveFrom`. -/
theorem branchReactiveFrom_eq_of_endpoints_eq (grid : PiCircuitGrid Bus Branch)
    {v₁ v₂ θ₁ θ₂ : Bus → ℝ} {e : Branch}
    (hvSrc : v₁ (grid.src e) = v₂ (grid.src e)) (hvDst : v₁ (grid.dst e) = v₂ (grid.dst e))
    (hθSrc : θ₁ (grid.src e) = θ₂ (grid.src e)) (hθDst : θ₁ (grid.dst e) = θ₂ (grid.dst e)) :
    grid.branchReactiveFrom v₁ θ₁ e = grid.branchReactiveFrom v₂ θ₂ e := by
  simp only [branchReactiveFrom_apply, hvSrc, hvDst, hθSrc, hθDst]

/-- Endpoint-agreement locality for `PiCircuitGrid.branchReactiveTo`. -/
theorem branchReactiveTo_eq_of_endpoints_eq (grid : PiCircuitGrid Bus Branch)
    {v₁ v₂ θ₁ θ₂ : Bus → ℝ} {e : Branch}
    (hvSrc : v₁ (grid.src e) = v₂ (grid.src e)) (hvDst : v₁ (grid.dst e) = v₂ (grid.dst e))
    (hθSrc : θ₁ (grid.src e) = θ₂ (grid.src e)) (hθDst : θ₁ (grid.dst e) = θ₂ (grid.dst e)) :
    grid.branchReactiveTo v₁ θ₁ e = grid.branchReactiveTo v₂ θ₂ e := by
  simp only [branchReactiveTo_apply, hvSrc, hvDst, hθSrc, hθDst]

end DirectedFlows

section NodalInjections

variable {Bus Branch : Type*} [Fintype Branch] [DecidableEq Bus]

/-- Net nodal active power injection into `grid` at bus `i` under polar state `(v, θ)`, combining
nodal shunt conductance dissipation `gShunt i * v i ^ 2` with outgoing active flows on all
incident branches. -/
noncomputable def nodalActiveInj (grid : PiCircuitGrid Bus Branch) (v θ : Bus → ℝ) (i : Bus) : ℝ :=
  grid.gShunt i * v i ^ 2 + ∑ e : Branch, ((if grid.src e = i then grid.branchActiveFrom v θ e
    else 0) + (if grid.dst e = i then grid.branchActiveTo v θ e else 0))

lemma nodalActiveInj_def (grid : PiCircuitGrid Bus Branch) (v θ : Bus → ℝ) :
    grid.nodalActiveInj v θ = fun i ↦ grid.gShunt i * v i ^ 2 + ∑ e : Branch,
      ((if grid.src e = i then grid.branchActiveFrom v θ e else 0) +
        (if grid.dst e = i then grid.branchActiveTo v θ e else 0)) := rfl

@[simp, grind =] lemma nodalActiveInj_apply (grid : PiCircuitGrid Bus Branch) (v θ : Bus → ℝ)
    (i : Bus) : grid.nodalActiveInj v θ i = grid.gShunt i * v i ^ 2 + ∑ e : Branch,
      ((if grid.src e = i then grid.branchActiveFrom v θ e else 0) +
        (if grid.dst e = i then grid.branchActiveTo v θ e else 0)) := rfl

/-- Net nodal reactive power injection into `grid` at bus `i` under polar state `(v, θ)`, combining
nodal shunt susceptance reactive absorption `-bShunt i * v i ^ 2` with outgoing reactive flows on
all incident branches. -/
noncomputable def nodalReactiveInj (grid : PiCircuitGrid Bus Branch) (v θ : Bus → ℝ) (i : Bus) :
    ℝ :=
  -grid.bShunt i * v i ^ 2 + ∑ e : Branch, ((if grid.src e = i then grid.branchReactiveFrom v θ e
    else 0) + (if grid.dst e = i then grid.branchReactiveTo v θ e else 0))

lemma nodalReactiveInj_def (grid : PiCircuitGrid Bus Branch) (v θ : Bus → ℝ) :
    grid.nodalReactiveInj v θ = fun i ↦ -grid.bShunt i * v i ^ 2 + ∑ e : Branch,
      ((if grid.src e = i then grid.branchReactiveFrom v θ e else 0) +
        (if grid.dst e = i then grid.branchReactiveTo v θ e else 0)) := rfl

@[simp, grind =] lemma nodalReactiveInj_apply (grid : PiCircuitGrid Bus Branch) (v θ : Bus → ℝ)
    (i : Bus) : grid.nodalReactiveInj v θ i = -grid.bShunt i * v i ^ 2 + ∑ e : Branch,
      ((if grid.src e = i then grid.branchReactiveFrom v θ e else 0) +
        (if grid.dst e = i then grid.branchReactiveTo v θ e else 0)) := rfl

/-- Net nodal complex apparent power injection into `grid` at bus `i` under polar state `(v, θ)`,
combining nodal shunt admittance current `⟨gShunt i, bShunt i⟩ * u_i` with incident $\Pi$-circuit
complex branch powers. -/
noncomputable def nodalComplexInj (grid : PiCircuitGrid Bus Branch) (v θ : Bus → ℝ) (i : Bus) :
    ℂ :=
  let u : Bus → ℂ := fun j ↦ polarPhasor (v j) (θ j)
  u i * star (⟨grid.gShunt i, grid.bShunt i⟩ * u i) + ∑ e : Branch,
    ((if grid.src e = i then piBranchComplexPower (grid.g e) (grid.b e) (grid.bc e)
        (u (grid.src e)) (u (grid.dst e)) else 0) +
      (if grid.dst e = i then piBranchComplexPower (grid.g e) (grid.b e) (grid.bc e)
        (u (grid.dst e)) (u (grid.src e)) else 0))

lemma nodalComplexInj_def (grid : PiCircuitGrid Bus Branch) (v θ : Bus → ℝ) (i : Bus) :
    grid.nodalComplexInj v θ i =
      polarPhasor (v i) (θ i) * star (⟨grid.gShunt i, grid.bShunt i⟩ * polarPhasor (v i) (θ i)) +
        ∑ e : Branch, ((if grid.src e = i then piBranchComplexPower (grid.g e) (grid.b e)
            (grid.bc e) (polarPhasor (v (grid.src e)) (θ (grid.src e)))
            (polarPhasor (v (grid.dst e)) (θ (grid.dst e))) else 0) +
          (if grid.dst e = i then piBranchComplexPower (grid.g e) (grid.b e) (grid.bc e)
            (polarPhasor (v (grid.dst e)) (θ (grid.dst e)))
            (polarPhasor (v (grid.src e)) (θ (grid.src e))) else 0)) := rfl

private lemma shunt_complex_power_polarPhasor (gSh bSh v θ : ℝ) :
    polarPhasor v θ * star (⟨gSh, bSh⟩ * polarPhasor v θ) = ⟨gSh * v ^ 2, -bSh * v ^ 2⟩ := by
  have h1 : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  apply Complex.ext
  · simp only [star_mul', Complex.star_def, Complex.mul_re, Complex.mul_im, Complex.conj_re,
      Complex.conj_im, polarPhasor_re, polarPhasor_im]
    linear_combination gSh * v ^ 2 * h1
  · simp only [star_mul', Complex.star_def, Complex.mul_re, Complex.mul_im, Complex.conj_re,
      Complex.conj_im, polarPhasor_re, polarPhasor_im]
    linear_combination -bSh * v ^ 2 * h1

/-- **Nodal complex-to-polar active injection equivalence**: the real part of `nodalComplexInj`
equals `nodalActiveInj`. -/
theorem re_nodalComplexInj_eq_nodalActiveInj (grid : PiCircuitGrid Bus Branch) (v θ : Bus → ℝ)
    (i : Bus) :
    (grid.nodalComplexInj v θ i).re = grid.nodalActiveInj v θ i := by
  rw [nodalComplexInj_def, shunt_complex_power_polarPhasor, Complex.add_re, Complex.re_sum,
    nodalActiveInj_apply]
  congr 1
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [Complex.add_re]
  congr 1
  · split_ifs
    · exact re_piBranchComplexPower_eq_polarActiveFlow (grid.g e) (grid.b e) (grid.bc e)
        (v (grid.src e)) (v (grid.dst e)) (θ (grid.src e)) (θ (grid.dst e))
    · rfl
  · split_ifs
    · exact re_piBranchComplexPower_eq_polarActiveFlow (grid.g e) (grid.b e) (grid.bc e)
        (v (grid.dst e)) (v (grid.src e)) (θ (grid.dst e)) (θ (grid.src e))
    · rfl

/-- **Nodal complex-to-polar reactive injection equivalence**: the imaginary part of
`nodalComplexInj` equals `nodalReactiveInj`. -/
theorem im_nodalComplexInj_eq_nodalReactiveInj (grid : PiCircuitGrid Bus Branch) (v θ : Bus → ℝ)
    (i : Bus) :
    (grid.nodalComplexInj v θ i).im = grid.nodalReactiveInj v θ i := by
  rw [nodalComplexInj_def, shunt_complex_power_polarPhasor, Complex.add_im, Complex.im_sum,
    nodalReactiveInj_apply]
  congr 1
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [Complex.add_im]
  congr 1
  · split_ifs
    · exact im_piBranchComplexPower_eq_polarReactiveFlow (grid.g e) (grid.b e) (grid.bc e)
        (v (grid.src e)) (v (grid.dst e)) (θ (grid.src e)) (θ (grid.dst e))
    · rfl
  · split_ifs
    · exact im_piBranchComplexPower_eq_polarReactiveFlow (grid.g e) (grid.b e) (grid.bc e)
        (v (grid.dst e)) (v (grid.src e)) (θ (grid.dst e)) (θ (grid.src e))
    · rfl

/-- Bundled complex identity `nodalComplexInj = ⟨nodalActiveInj, nodalReactiveInj⟩`. -/
theorem nodalComplexInj_eq (grid : PiCircuitGrid Bus Branch) (v θ : Bus → ℝ) (i : Bus) :
    grid.nodalComplexInj v θ i = ⟨grid.nodalActiveInj v θ i, grid.nodalReactiveInj v θ i⟩ :=
  Complex.ext (grid.re_nodalComplexInj_eq_nodalActiveInj v θ i)
    (grid.im_nodalComplexInj_eq_nodalReactiveInj v θ i)

/-- **Uniform phase-shift gauge invariance of nodal active injections**: shifting all bus angles
by a common constant `α` leaves `nodalActiveInj` invariant at every bus. -/
theorem nodalActiveInj_shift_angle (grid : PiCircuitGrid Bus Branch) (v θ : Bus → ℝ) (α : ℝ)
    (i : Bus) :
    grid.nodalActiveInj v (fun j ↦ θ j + α) i = grid.nodalActiveInj v θ i := by
  simp only [nodalActiveInj_apply, branchActiveFrom_apply, branchActiveTo_apply,
    polarActiveFlow_shift_angle]

/-- **Uniform phase-shift gauge invariance of nodal reactive injections**: shifting all bus angles
by a common constant `α` leaves `nodalReactiveInj` invariant at every bus. -/
theorem nodalReactiveInj_shift_angle (grid : PiCircuitGrid Bus Branch) (v θ : Bus → ℝ) (α : ℝ)
    (i : Bus) :
    grid.nodalReactiveInj v (fun j ↦ θ j + α) i = grid.nodalReactiveInj v θ i := by
  simp only [nodalReactiveInj_apply, branchReactiveFrom_apply, branchReactiveTo_apply,
    polarReactiveFlow_shift_angle]

/-- **Incident-branch locality of nodal active power injection**: `nodalActiveInj` at bus `i`
depends only on `v i` and the endpoint states `(v, θ)` of branches incident to `i`. -/
theorem nodalActiveInj_eq_of_incident_eq (grid : PiCircuitGrid Bus Branch)
    {v₁ v₂ θ₁ θ₂ : Bus → ℝ} {i : Bus} (hvi : v₁ i = v₂ i)
    (hinc : ∀ e : Branch, grid.src e = i ∨ grid.dst e = i →
      v₁ (grid.src e) = v₂ (grid.src e) ∧ v₁ (grid.dst e) = v₂ (grid.dst e) ∧
        θ₁ (grid.src e) = θ₂ (grid.src e) ∧ θ₁ (grid.dst e) = θ₂ (grid.dst e)) :
    grid.nodalActiveInj v₁ θ₁ i = grid.nodalActiveInj v₂ θ₂ i := by
  rw [nodalActiveInj_apply, nodalActiveInj_apply, hvi]
  refine congrArg (grid.gShunt i * v₂ i ^ 2 + ·) (Finset.sum_congr rfl fun e _ ↦ ?_)
  congr 1
  · split_ifs with hsrc
    · obtain ⟨hvs, hvd, hθs, hθd⟩ := hinc e (Or.inl hsrc)
      exact grid.branchActiveFrom_eq_of_endpoints_eq hvs hvd hθs hθd
    · rfl
  · split_ifs with hdst
    · obtain ⟨hvs, hvd, hθs, hθd⟩ := hinc e (Or.inr hdst)
      exact grid.branchActiveTo_eq_of_endpoints_eq hvs hvd hθs hθd
    · rfl

/-- **Incident-branch locality of nodal reactive power injection**: `nodalReactiveInj` at bus `i`
depends only on `v i` and the endpoint states `(v, θ)` of branches incident to `i`. -/
theorem nodalReactiveInj_eq_of_incident_eq (grid : PiCircuitGrid Bus Branch)
    {v₁ v₂ θ₁ θ₂ : Bus → ℝ} {i : Bus} (hvi : v₁ i = v₂ i)
    (hinc : ∀ e : Branch, grid.src e = i ∨ grid.dst e = i →
      v₁ (grid.src e) = v₂ (grid.src e) ∧ v₁ (grid.dst e) = v₂ (grid.dst e) ∧
        θ₁ (grid.src e) = θ₂ (grid.src e) ∧ θ₁ (grid.dst e) = θ₂ (grid.dst e)) :
    grid.nodalReactiveInj v₁ θ₁ i = grid.nodalReactiveInj v₂ θ₂ i := by
  rw [nodalReactiveInj_apply, nodalReactiveInj_apply, hvi]
  refine congrArg (-grid.bShunt i * v₂ i ^ 2 + ·) (Finset.sum_congr rfl fun e _ ↦ ?_)
  congr 1
  · split_ifs with hsrc
    · obtain ⟨hvs, hvd, hθs, hθd⟩ := hinc e (Or.inl hsrc)
      exact grid.branchReactiveFrom_eq_of_endpoints_eq hvs hvd hθs hθd
    · rfl
  · split_ifs with hdst
    · obtain ⟨hvs, hvd, hθs, hθd⟩ := hinc e (Or.inr hdst)
      exact grid.branchReactiveTo_eq_of_endpoints_eq hvs hvd hθs hθd
    · rfl

end NodalInjections

/-! ### 4. Global conservation laws and zonal cut-flow decomposition -/

section ZonalBranchTerms

variable {Bus Branch : Type*} [DecidableEq Bus]

/-- On an internal branch (`grid.src e ∈ zoneBuses ∧ grid.dst e ∈ zoneBuses`), the zonal branch
active contribution equals the Ohmic series dissipation `g_e * ‖u(src e) - u(dst e)‖ ^ 2`. -/
theorem zone_branch_active_of_internal (grid : PiCircuitGrid Bus Branch)
    {zoneBuses : Finset Bus} (v θ : Bus → ℝ) {e : Branch}
    (hInt : grid.src e ∈ zoneBuses ∧ grid.dst e ∈ zoneBuses) :
    (if grid.src e ∈ zoneBuses then grid.branchActiveFrom v θ e else 0) +
        (if grid.dst e ∈ zoneBuses then grid.branchActiveTo v θ e else 0) =
      grid.g e *
        ‖polarPhasor (v (grid.src e)) (θ (grid.src e)) -
          polarPhasor (v (grid.dst e)) (θ (grid.dst e))‖ ^ 2 := by
  rw [ite_eq_left hInt.1, ite_eq_left hInt.2, grid.branchActiveFrom_add_branchActiveTo v θ e]

/-- On an outgoing tie line (`grid.src e ∈ zoneBuses ∧ grid.dst e ∉ zoneBuses`), the zonal branch
active contribution equals the sending-end export `grid.branchActiveFrom v θ e`. -/
theorem zone_branch_active_of_outgoing (grid : PiCircuitGrid Bus Branch)
    {zoneBuses : Finset Bus} (v θ : Bus → ℝ) {e : Branch}
    (hOut : grid.src e ∈ zoneBuses ∧ grid.dst e ∉ zoneBuses) :
    (if grid.src e ∈ zoneBuses then grid.branchActiveFrom v θ e else 0) +
        (if grid.dst e ∈ zoneBuses then grid.branchActiveTo v θ e else 0) =
      grid.branchActiveFrom v θ e := by
  rw [ite_eq_left hOut.1, ite_eq_right hOut.2, add_zero]

/-- On an incoming tie line (`grid.src e ∉ zoneBuses ∧ grid.dst e ∈ zoneBuses`), the zonal branch
active contribution equals the receiving-end flow `grid.branchActiveTo v θ e`. -/
theorem zone_branch_active_of_incoming (grid : PiCircuitGrid Bus Branch)
    {zoneBuses : Finset Bus} (v θ : Bus → ℝ) {e : Branch}
    (hIn : grid.src e ∉ zoneBuses ∧ grid.dst e ∈ zoneBuses) :
    (if grid.src e ∈ zoneBuses then grid.branchActiveFrom v θ e else 0) +
        (if grid.dst e ∈ zoneBuses then grid.branchActiveTo v θ e else 0) =
      grid.branchActiveTo v θ e := by
  rw [ite_eq_right hIn.1, ite_eq_left hIn.2, zero_add]

/-- On an exterior branch (`grid.src e ∉ zoneBuses ∧ grid.dst e ∉ zoneBuses`), the zonal branch
active contribution vanishes identically. -/
theorem zone_branch_active_of_exterior (grid : PiCircuitGrid Bus Branch)
    {zoneBuses : Finset Bus} (v θ : Bus → ℝ) {e : Branch}
    (hExt : grid.src e ∉ zoneBuses ∧ grid.dst e ∉ zoneBuses) :
    (if grid.src e ∈ zoneBuses then grid.branchActiveFrom v θ e else 0) +
        (if grid.dst e ∈ zoneBuses then grid.branchActiveTo v θ e else 0) = 0 := by
  rw [ite_eq_right hExt.1, ite_eq_right hExt.2, add_zero]

end ZonalBranchTerms

section ZonalConservation

variable {Bus Branch : Type*} [Fintype Branch] [DecidableEq Bus]

/-- **Zonal active power indicator sum**: summing `nodalActiveInj` over any finite bus zone
`zoneBuses : Finset Bus` equals internal shunt conductance dissipation plus the sum of directed
active branch flows gated by endpoint membership in `zoneBuses`. -/
theorem sum_zone_nodalActiveInj (grid : PiCircuitGrid Bus Branch) (zoneBuses : Finset Bus)
    (v θ : Bus → ℝ) :
    ∑ i ∈ zoneBuses, grid.nodalActiveInj v θ i =
      (∑ i ∈ zoneBuses, grid.gShunt i * v i ^ 2) +
        ∑ e : Branch,
          ((if grid.src e ∈ zoneBuses then grid.branchActiveFrom v θ e else 0) +
            (if grid.dst e ∈ zoneBuses then grid.branchActiveTo v θ e else 0)) := by
  have hsplit :
      ∑ i ∈ zoneBuses, grid.nodalActiveInj v θ i =
        (∑ i ∈ zoneBuses, grid.gShunt i * v i ^ 2) +
          ∑ e : Branch, ∑ i ∈ zoneBuses,
            ((if grid.src e = i then grid.branchActiveFrom v θ e else 0) +
              (if grid.dst e = i then grid.branchActiveTo v θ e else 0)) := by
    simp only [nodalActiveInj_apply]
    rw [Finset.sum_add_distrib, Finset.sum_comm]
  rw [hsplit]
  congr 1
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq]

/-- **Exact zonal cut-flow decomposition**: for any finite bus zone `zoneBuses`, the sum of nodal
active injections across `zoneBuses` decomposes into internal shunt dissipation, internal branch
Ohmic losses, outgoing tie-line exports, and incoming tie-line flows (with exterior branches
cancelling identically). -/
theorem sum_zone_nodalActiveInj_tieLine_decomp
    (grid : PiCircuitGrid Bus Branch) (zoneBuses : Finset Bus) (v θ : Bus → ℝ) :
    ∑ i ∈ zoneBuses, grid.nodalActiveInj v θ i =
      (∑ i ∈ zoneBuses, grid.gShunt i * v i ^ 2) +
        (∑ e ∈ Finset.univ.filter (fun e ↦ grid.src e ∈ zoneBuses ∧ grid.dst e ∈ zoneBuses),
          grid.g e *
            ‖polarPhasor (v (grid.src e)) (θ (grid.src e)) -
              polarPhasor (v (grid.dst e)) (θ (grid.dst e))‖ ^ 2) +
        (∑ e ∈ Finset.univ.filter (fun e ↦ grid.src e ∈ zoneBuses ∧ grid.dst e ∉ zoneBuses),
          grid.branchActiveFrom v θ e) +
        (∑ e ∈ Finset.univ.filter (fun e ↦ grid.src e ∉ zoneBuses ∧ grid.dst e ∈ zoneBuses),
          grid.branchActiveTo v θ e) := by
  rw [grid.sum_zone_nodalActiveInj zoneBuses v θ]
  simp only [Finset.sum_filter, add_assoc]
  congr 1
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  by_cases hs : grid.src e ∈ zoneBuses <;> by_cases hd : grid.dst e ∈ zoneBuses
  · simp only [hs, hd, and_self, not_true_eq_false, and_false, false_and, ↓reduceIte, add_zero]
    exact grid.branchActiveFrom_add_branchActiveTo v θ e
  · simp [hs, hd]
  · simp [hs, hd]
  · simp [hs, hd]

end ZonalConservation

section GlobalConservation

variable {Bus Branch : Type*} [Fintype Bus] [Fintype Branch] [DecidableEq Bus]

/-- **Global active power conservation**: summing `nodalActiveInj` across all buses equals total
nodal shunt conductance dissipation plus total branch Ohmic series losses. -/
theorem sum_nodalActiveInj (grid : PiCircuitGrid Bus Branch) (v θ : Bus → ℝ) :
    ∑ i : Bus, grid.nodalActiveInj v θ i =
      (∑ i : Bus, grid.gShunt i * v i ^ 2) +
        ∑ e : Branch,
          grid.g e *
            ‖polarPhasor (v (grid.src e)) (θ (grid.src e)) -
              polarPhasor (v (grid.dst e)) (θ (grid.dst e))‖ ^ 2 := by
  rw [grid.sum_zone_nodalActiveInj Finset.univ v θ]
  congr 1
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  exact grid.zone_branch_active_of_internal v θ ⟨Finset.mem_univ _, Finset.mem_univ _⟩

/-- **Global active loss nonnegativity**: on any passive network with nonnegative nodal shunt
conductances (`∀ i, 0 ≤ grid.gShunt i`) and nonnegative branch series conductances
(`∀ e, 0 ≤ grid.g e`), total net active power injection across the grid is nonnegative. -/
theorem sum_nodalActiveInj_nonneg (grid : PiCircuitGrid Bus Branch)
    (hgShunt : ∀ i : Bus, 0 ≤ grid.gShunt i) (hg : ∀ e : Branch, 0 ≤ grid.g e)
    (v θ : Bus → ℝ) :
    0 ≤ ∑ i : Bus, grid.nodalActiveInj v θ i := by
  rw [grid.sum_nodalActiveInj v θ]
  exact add_nonneg
    (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hgShunt i) (sq_nonneg (v i)))
    (Finset.sum_nonneg fun e _ ↦ mul_nonneg (hg e) (sq_nonneg _))

/-- **Lossless global active power conservation**: when all shunt and series conductances vanish
(`∀ i, grid.gShunt i = 0` and `∀ e, grid.g e = 0`), nodal active injections sum identically to
zero across the entire network. -/
theorem sum_nodalActiveInj_eq_zero_of_lossless (grid : PiCircuitGrid Bus Branch)
    (hgShunt : ∀ i : Bus, grid.gShunt i = 0) (hg : ∀ e : Branch, grid.g e = 0)
    (v θ : Bus → ℝ) :
    ∑ i : Bus, grid.nodalActiveInj v θ i = 0 := by
  rw [grid.sum_nodalActiveInj v θ]; simp [hgShunt, hg]

/-- **Slack-bus active injection recovery**: the active injection at any reference (slack) bus
`i₀` equals total network shunt and series losses minus the sum of non-slack active injections. -/
theorem nodalActiveInj_slack_eq_losses_sub_sum_nonSlack (grid : PiCircuitGrid Bus Branch)
    (i₀ : Bus) (v θ : Bus → ℝ) :
    grid.nodalActiveInj v θ i₀ =
      (∑ i : Bus, grid.gShunt i * v i ^ 2) +
        (∑ e : Branch,
          grid.g e *
            ‖polarPhasor (v (grid.src e)) (θ (grid.src e)) -
              polarPhasor (v (grid.dst e)) (θ (grid.dst e))‖ ^ 2) -
        ∑ i ∈ Finset.univ.erase i₀, grid.nodalActiveInj v θ i := by
  have htot := grid.sum_nodalActiveInj v θ
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)] at htot
  linarith

/-- **Global reactive power conservation**: summing `nodalReactiveInj` across all buses decomposes
into total nodal shunt susceptance reactive absorption plus total series reactive absorption and
line charging across all branches. -/
theorem sum_nodalReactiveInj (grid : PiCircuitGrid Bus Branch) (v θ : Bus → ℝ) :
    ∑ i : Bus, grid.nodalReactiveInj v θ i =
      -(∑ i : Bus, grid.bShunt i * v i ^ 2) -
        ∑ e : Branch,
          (grid.b e *
              ‖polarPhasor (v (grid.src e)) (θ (grid.src e)) -
                polarPhasor (v (grid.dst e)) (θ (grid.dst e))‖ ^ 2 +
            (grid.bc e / 2) * (v (grid.src e) ^ 2 + v (grid.dst e) ^ 2)) := by
  have hsplit :
      ∑ i : Bus, grid.nodalReactiveInj v θ i =
        -(∑ i : Bus, grid.bShunt i * v i ^ 2) +
          ∑ e : Branch, ∑ i : Bus,
            ((if grid.src e = i then grid.branchReactiveFrom v θ e else 0) +
              (if grid.dst e = i then grid.branchReactiveTo v θ e else 0)) := by
    simp only [nodalReactiveInj_apply, neg_mul]
    rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.sum_comm]
  rw [hsplit, sub_eq_add_neg]
  congr 1
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq,
    ite_eq_left (Finset.mem_univ _), ite_eq_left (Finset.mem_univ _),
    grid.branchReactiveFrom_add_branchReactiveTo v θ e]
  ring

end GlobalConservation

end PiCircuitGrid

/-! ### 5. Concrete benchmark networks and conductance-sign sharpness witnesses -/

section Witnesses

/-- Concrete two-bus (`Fin 2`), single-branch (`Fin 1`) passive inductive $\Pi$-circuit grid with
`0 → 1`, `g = 1 > 0`, `b = -4 < 0`, `bc = 1 / 5`, and zero nodal shunts. -/
noncomputable def twoBusPassiveGrid : PiCircuitGrid (Fin 2) (Fin 1) where
  src _ := 0; dst _ := 1; g _ := 1; b _ := -4; bc _ := 1 / 5; gShunt _ := 0; bShunt _ := 0

/-- **Two-bus passive inductive $\Pi$-circuit benchmark witness**: at unit voltage magnitudes
`v = 1` and phase angles `θ = (π / 2, 0)`, `twoBusPassiveGrid` satisfies passive conductance
hypotheses and exhibits positive sending injection (`5`), net load delivery (`-3` at bus `1`), and
strictly positive global Ohmic dissipation (`2 > 0`). -/
theorem twoBusPassiveGrid_witness :
    let v : Fin 2 → ℝ := fun _ ↦ 1
    let θ : Fin 2 → ℝ := ![Real.pi / 2, 0]
    (∀ i : Fin 2, 0 ≤ twoBusPassiveGrid.gShunt i) ∧
      (∀ e : Fin 1, 0 ≤ twoBusPassiveGrid.g e) ∧
      twoBusPassiveGrid.nodalActiveInj v θ 0 = 5 ∧
      twoBusPassiveGrid.nodalActiveInj v θ 1 = -3 ∧
      ∑ i : Fin 2, twoBusPassiveGrid.nodalActiveInj v θ i = 2 := by
  intro v θ
  refine ⟨fun _ ↦ le_rfl, fun _ ↦ zero_le_one, ?_, ?_, ?_⟩
  · simp [twoBusPassiveGrid, PiCircuitGrid.nodalActiveInj_apply, polarActiveFlow_def, v, θ]
    norm_num
  · simp [twoBusPassiveGrid, PiCircuitGrid.nodalActiveInj_apply, polarActiveFlow_def, v, θ]
    norm_num
  · rw [Fin.sum_univ_two]
    simp [twoBusPassiveGrid, PiCircuitGrid.nodalActiveInj_apply, polarActiveFlow_def, v, θ]
    norm_num

/-- Concrete three-bus (`Fin 3`), three-branch (`Fin 3`) meshed triangle passive inductive
$\Pi$-circuit grid (`0 → 1`, `1 → 2`, `0 → 2`) with `g = 1`, `b = -5`, `bc = 1 / 10`,
`gShunt = 0`, and `bShunt = 1 / 20`. -/
noncomputable def threeBusPassiveGrid : PiCircuitGrid (Fin 3) (Fin 3) where
  src := ![0, 1, 0]; dst := ![1, 2, 2]; g _ := 1; b _ := -5; bc _ := 1 / 10
  gShunt _ := 0; bShunt _ := 1 / 20

/-- **Three-bus meshed passive inductive $\Pi$-circuit benchmark witness**: at unit voltages
`v = 1` and phase angles `θ = (π / 2, 0, 0)`, `threeBusPassiveGrid` is passive and achieves
nonzero active injections `(12, -4, -4)` with strictly positive global Ohmic loss `4 > 0` and
zonal injection `8` on `{0, 1}`. -/
theorem threeBusPassiveGrid_witness :
    let v : Fin 3 → ℝ := fun _ ↦ 1
    let θ : Fin 3 → ℝ := ![Real.pi / 2, 0, 0]
    (∀ i : Fin 3, 0 ≤ threeBusPassiveGrid.gShunt i) ∧
      (∀ e : Fin 3, 0 ≤ threeBusPassiveGrid.g e) ∧
      threeBusPassiveGrid.nodalActiveInj v θ 0 = 12 ∧
      threeBusPassiveGrid.nodalActiveInj v θ 1 = -4 ∧
      threeBusPassiveGrid.nodalActiveInj v θ 2 = -4 ∧
      ∑ i : Fin 3, threeBusPassiveGrid.nodalActiveInj v θ i = 4 ∧
      ∑ i ∈ ({0, 1} : Finset (Fin 3)), threeBusPassiveGrid.nodalActiveInj v θ i = 8 := by
  intro v θ
  have h0 : threeBusPassiveGrid.nodalActiveInj v θ 0 = 12 := by
    simp [threeBusPassiveGrid, PiCircuitGrid.nodalActiveInj_apply, Fin.sum_univ_three,
      polarActiveFlow_def, v, θ]; norm_num
  have h1 : threeBusPassiveGrid.nodalActiveInj v θ 1 = -4 := by
    simp [threeBusPassiveGrid, PiCircuitGrid.nodalActiveInj_apply, Fin.sum_univ_three,
      polarActiveFlow_def, v, θ]; norm_num
  have h2 : threeBusPassiveGrid.nodalActiveInj v θ 2 = -4 := by
    simp [threeBusPassiveGrid, PiCircuitGrid.nodalActiveInj_apply, Fin.sum_univ_three,
      polarActiveFlow_def, v, θ]; norm_num
  refine ⟨fun _ ↦ le_rfl, fun _ ↦ zero_le_one, h0, h1, h2, ?_, ?_⟩
  · rw [Fin.sum_univ_three, h0, h1, h2]; norm_num
  · have hne : (0 : Fin 3) ≠ 1 := by decide
    rw [Finset.sum_pair hne, h0, h1]; norm_num

/-- Active negative-conductance two-bus $\Pi$-circuit witness (`g = -1 < 0`, `gShunt = 0`) used to
establish sharpness of `∀ e, 0 ≤ grid.g e` in `PiCircuitGrid.sum_nodalActiveInj_nonneg`. -/
def negConductanceGrid : PiCircuitGrid (Fin 2) (Fin 1) where
  src _ := 0; dst _ := 1; g _ := -1; b _ := -4; bc _ := 0; gShunt _ := 0; bShunt _ := 0

/-- **Sharpness of `0 ≤ g` in `PiCircuitGrid.sum_nodalActiveInj_nonneg`**: `negConductanceGrid`
satisfies `∀ i, 0 ≤ gShunt i`, yet dropping `∀ e, 0 ≤ g e` allows strictly negative total active
power injection (`-2 < 0`). -/
theorem sum_nodalActiveInj_neg_of_neg_conductance_witness :
    let v : Fin 2 → ℝ := fun _ ↦ 1
    let θ : Fin 2 → ℝ := ![Real.pi / 2, 0]
    (∀ i : Fin 2, 0 ≤ negConductanceGrid.gShunt i) ∧
      (∑ i : Fin 2, negConductanceGrid.nodalActiveInj v θ i = -2) ∧
      ¬ (0 ≤ ∑ i : Fin 2, negConductanceGrid.nodalActiveInj v θ i) := by
  intro v θ
  have hsum : ∑ i : Fin 2, negConductanceGrid.nodalActiveInj v θ i = -2 := by
    rw [Fin.sum_univ_two]
    simp [negConductanceGrid, PiCircuitGrid.nodalActiveInj_apply, polarActiveFlow_def, v, θ]
    norm_num
  exact ⟨fun _ ↦ le_rfl, hsum, by linarith⟩

end Witnesses

end Optimization.PolarPowerFlow
