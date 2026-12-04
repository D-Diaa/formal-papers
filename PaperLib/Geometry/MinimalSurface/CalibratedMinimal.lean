module

public import PaperLib.Analysis.PDE.LagrangianPhase.Basic
public import PaperLib.Geometry.MinimalSurface.Stability
public import PaperLib.Geometry.Symplectic.LagrangianAngle

/-!
# Calibrated Minimal Graphs and Special Lagrangian Bridges

Theory under standard Lean axioms of the calibrated minimal-graph area excess, integral area
comparison for divergence-free graph fluxes, calibrated special Lagrangian bases of arbitrary real
phase, Harvey–Lawson calibration inequalities, and special Lagrangian gradient graphs.

## Main declarations

* `PaperLib.Geometry.MinimalSurface.graphCalibrationExcess`,
  `PaperLib.Geometry.MinimalSurface.minimalGraph_calibrated_area_comparison`,
  `PaperLib.Geometry.MinimalSurface.isMinimalGraphOn_calibrated_excess`: pointwise calibrated
  area excess, nonnegativity, strict positivity off matching gradients, quantitative quadratic lower
  bound, integral comparison, and 2D minimal-graph specialization.
* `PaperLib.Geometry.MinimalSurface.IsCalibratedSpecialLagrangianBasis`,
  `PaperLib.Geometry.MinimalSurface.re_rotated_stdHolomorphicVolumeForm_le_one`,
  `PaperLib.Geometry.MinimalSurface.re_rotated_stdHolomorphicVolumeForm_eq_one_iff`,
  `PaperLib.Geometry.MinimalSurface.isCalibratedSpecialLagrangianBasis_iff_lagrangianAngle`,
  and
PaperLib.Geometry.MinimalSurface.isCalibratedSpecialLagrangianBasis_stdRotatedLagrangianBasis_arctan
  for phase-$\theta$ calibrated special Lagrangian frames, Harvey–Lawson calibration inequality
  and equality characterization, Lagrangian angle equivalence, and rotated eigenbasis bridge.
* `PaperLib.Geometry.MinimalSurface.IsSpecialLagrangianGraph`,
  `PaperLib.Geometry.MinimalSurface.IsSpecialLagrangianGraph.specialLagrangian_pde_eq_zero`:
  $C^2$ special Lagrangian gradient graphs and polynomial special Lagrangian PDE.
-/

open MeasureTheory Set
open scoped ContDiff InnerProductSpace Topology

noncomputable section

namespace PaperLib.Geometry.MinimalSurface

public section

/-! ### 1. Calibrated Minimal-Graph Area Excess and Comparison -/

section CalibratedGraphBridge

/-- Pointwise **calibrated area excess** comparing a competitor graph `v` against a reference
graph `u` at `x`:
$E(u, v)(x) = \sqrt{1 + |\nabla v(x)|^2} - \sqrt{1 + |\nabla u(x)|^2} -
\langle \nabla u(x) / \sqrt{1 + |\nabla u(x)|^2}, \nabla v(x) - \nabla u(x) \rangle$. -/
def graphCalibrationExcess {n : ℕ} (u v : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  TauCeti.graphAreaElement v x - TauCeti.graphAreaElement u x -
    inner ℝ (_root_.MinimalSurface.graphFlux u x) (gradient v x - gradient u x)

theorem graphCalibrationExcess_def {n : ℕ} (u v : EuclideanSpace ℝ (Fin n) → ℝ) :
    graphCalibrationExcess u v = fun x ↦
      TauCeti.graphAreaElement v x - TauCeti.graphAreaElement u x -
        inner ℝ (_root_.MinimalSurface.graphFlux u x) (gradient v x - gradient u x) := by rfl

@[simp, grind =]
theorem graphCalibrationExcess_apply {n : ℕ} (u v : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    graphCalibrationExcess u v x =
      TauCeti.graphAreaElement v x - TauCeti.graphAreaElement u x -
        inner ℝ (_root_.MinimalSurface.graphFlux u x) (gradient v x - gradient u x) := by rfl

/-- Pointwise nonnegativity of the calibrated graph area excess. -/
theorem graphCalibrationExcess_nonneg {n : ℕ} (u v : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ graphCalibrationExcess u v x := by
  rw [graphCalibrationExcess_apply]
  exact (_root_.MinimalSurface.graphAreaElement_calibration u v x).1

/-- Pointwise calibrated graph area excess vanishes if and only if the gradients coincide. -/
theorem graphCalibrationExcess_eq_zero_iff {n : ℕ} (u v : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    graphCalibrationExcess u v x = 0 ↔ gradient v x = gradient u x := by
  rw [graphCalibrationExcess_apply]
  exact (_root_.MinimalSurface.graphAreaElement_calibration u v x).2

/-- Strict positivity of the calibrated graph area excess whenever the gradients differ. -/
theorem graphCalibrationExcess_pos_of_ne {n : ℕ} {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hne : gradient v x ≠ gradient u x) :
    0 < graphCalibrationExcess u v x :=
  lt_of_le_of_ne (graphCalibrationExcess_nonneg u v x)
    (Ne.symm (mt (graphCalibrationExcess_eq_zero_iff u v x).mp hne))

/-- Quantitative quadratic lower bound for the calibrated graph area excess. -/
theorem graphCalibrationExcess_lower_bound {n : ℕ} (u v : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖gradient v x - gradient u x‖ ^ 2 /
        (2 * TauCeti.graphAreaElement u x ^ 2 * TauCeti.graphAreaElement v x) ≤
      graphCalibrationExcess u v x := by
  rw [graphCalibrationExcess_apply]
  have h :=
    _root_.MinimalSurface.areaDensity_calibration_lower_bound (gradient u x) (gradient v x)
  rwa [_root_.MinimalSurface.areaDensity_gradient_eq_graphAreaElement u x,
    _root_.MinimalSurface.areaDensity_gradient_eq_graphAreaElement v x,
    ← _root_.MinimalSurface.graphFlux_eq_smul_gradient] at h

/-- **Calibrated minimal-graph area comparison**: on any domain `Ω` where the calibration flux
pairing $\int_\Omega \langle \mathrm{flux}(u), \nabla v - \nabla u \rangle$ vanishes (in particular
for any minimal graph `u` and competitor `v` with matching boundary trace), the area difference
equals the integral of the nonnegative calibrated excess, whence `Area(u; Ω) ≤ Area(v; Ω)`. -/
theorem minimalGraph_calibrated_area_comparison {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : IntegrableOn (TauCeti.graphAreaElement u) Ω volume)
    (hv : IntegrableOn (TauCeti.graphAreaElement v) Ω volume)
    (hflux : IntegrableOn (fun x ↦ inner ℝ (_root_.MinimalSurface.graphFlux u x)
      (gradient v x - gradient u x)) Ω volume)
    (hcal : ∫ x in Ω, inner ℝ (_root_.MinimalSurface.graphFlux u x)
      (gradient v x - gradient u x) = 0) :
    (∫ x in Ω, TauCeti.graphAreaElement v x) - (∫ x in Ω, TauCeti.graphAreaElement u x) =
        ∫ x in Ω, graphCalibrationExcess u v x ∧
      ∫ x in Ω, TauCeti.graphAreaElement u x ≤ ∫ x in Ω, TauCeti.graphAreaElement v x := by
  have heq :
      (∫ x in Ω, TauCeti.graphAreaElement v x) - (∫ x in Ω, TauCeti.graphAreaElement u x) =
        ∫ x in Ω, graphCalibrationExcess u v x := by
    rw [← integral_sub hv hu]
    have hsub := integral_sub (hv.sub hu) hflux
    rw [hcal, sub_zero] at hsub
    refine (integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ rfl)).trans ?_
    exact hsub.symm.trans (integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
      simp only [Pi.sub_apply, graphCalibrationExcess_apply]))
  refine ⟨heq, ?_⟩
  have hnonneg : 0 ≤ ∫ x in Ω, graphCalibrationExcess u v x :=
    setIntegral_nonneg_of_ae (Filter.Eventually.of_forall fun x ↦
      graphCalibrationExcess_nonneg u v x)
  linarith

/-- On a planar minimal graph `MinimalSurface.IsMinimalGraphOn u Ω`, the graph flux is
divergence-free on `Ω` and every competitor `v` has nonnegative pointwise calibrated area excess
vanishing precisely where `gradient v = gradient u`. -/
theorem isMinimalGraphOn_calibrated_excess {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hmin : _root_.MinimalSurface.IsMinimalGraphOn u Ω)
    (v : EuclideanSpace ℝ (Fin 2) → ℝ) :
    (∀ x ∈ Ω, _root_.MinimalSurface.partialX (TauCeti.graphFluxCoord u 0) x +
      _root_.MinimalSurface.partialY (TauCeti.graphFluxCoord u 1) x = 0) ∧
    (∀ x, 0 ≤ graphCalibrationExcess u v x ∧
      (graphCalibrationExcess u v x = 0 ↔ gradient v x = gradient u x)) :=
  ⟨(_root_.MinimalSurface.isMinimalGraphOn_iff_div_graphFlux_eq_zero.mp hmin).2.2,
    fun x ↦ ⟨graphCalibrationExcess_nonneg u v x, graphCalibrationExcess_eq_zero_iff u v x⟩⟩

end CalibratedGraphBridge

/-! ### 2. Calibrated Special Lagrangian Bases and Gradient Graphs -/

section SpecialLagrangianBridge

/-- An `n`-frame `v` in `ℂⁿ` is a **calibrated special Lagrangian basis of phase `θ`** if it is
`ℂ`-orthonormal and satisfies $\Omega_0(v) = e^{i\theta}$. -/
def IsCalibratedSpecialLagrangianBasis {n : ℕ} (θ : ℝ)
    (v : Fin n → EuclideanSpace ℂ (Fin n)) : Prop :=
  Orthonormal ℂ v ∧ TauCeti.stdHolomorphicVolumeForm n v = Complex.exp (θ * Complex.I)

@[grind =]
theorem isCalibratedSpecialLagrangianBasis_iff {n : ℕ} {θ : ℝ}
    {v : Fin n → EuclideanSpace ℂ (Fin n)} :
    IsCalibratedSpecialLagrangianBasis θ v ↔
      Orthonormal ℂ v ∧ TauCeti.stdHolomorphicVolumeForm n v = Complex.exp (θ * Complex.I) :=
  by rfl

/-- A special Lagrangian basis in the sense of `TauCeti.IsSpecialLagrangianBasis` is precisely a
calibrated special Lagrangian basis of phase $k\pi$ for some $k \in \mathbb{Z}$. -/
theorem isSpecialLagrangianBasis_iff_exists_int_calibrated {n : ℕ}
    {v : Fin n → EuclideanSpace ℂ (Fin n)} :
    TauCeti.IsSpecialLagrangianBasis v ↔
      ∃ k : ℤ, IsCalibratedSpecialLagrangianBasis ((k : ℝ) * Real.pi) v := by
  rw [TauCeti.isSpecialLagrangianBasis_iff_exists_int_mul_pi]
  constructor
  · rintro ⟨hv, k, hk⟩
    exact ⟨k, hv, by simpa [Complex.ofReal_mul] using hk⟩
  · rintro ⟨k, hv, hk⟩
    exact ⟨hv, k, by simpa [Complex.ofReal_mul] using hk⟩

/-- **Harvey–Lawson $\mathrm{Re}(e^{-i\theta}\Omega_0)$ calibration inequality**: for every real
phase `θ` and every `n`-frame of vectors of norm at most `1` in `ℂⁿ`,
$\mathrm{Re}(e^{-i\theta}\Omega_0(v)) \le 1$. -/
theorem re_rotated_stdHolomorphicVolumeForm_le_one {n : ℕ} (θ : ℝ)
    {v : Fin n → EuclideanSpace ℂ (Fin n)} (hv : ∀ i, ‖v i‖ ≤ 1) :
    (Complex.exp (-(θ * Complex.I)) * TauCeti.stdHolomorphicVolumeForm n v).re ≤ 1 := by
  have h1 : (Complex.exp (-(θ * Complex.I)) * TauCeti.stdHolomorphicVolumeForm n v).re ≤
      ‖Complex.exp (-(θ * Complex.I)) * TauCeti.stdHolomorphicVolumeForm n v‖ :=
    Complex.re_le_norm _
  have hexp : ‖Complex.exp (-(θ * Complex.I))‖ = 1 := by
    rw [show -(θ * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  rw [norm_mul, hexp, one_mul] at h1
  exact h1.trans (TauCeti.norm_stdHolomorphicVolumeForm_le_one hv)

/-- **Harvey–Lawson calibration equality characterization**: for a unit `n`-frame `v` in `ℂⁿ`,
$\mathrm{Re}(e^{-i\theta}\Omega_0(v)) = 1$ holds if and only if `v` is a calibrated special
Lagrangian basis of phase `θ`. -/
theorem re_rotated_stdHolomorphicVolumeForm_eq_one_iff {n : ℕ} (θ : ℝ)
    {v : Fin n → EuclideanSpace ℂ (Fin n)} (hv : ∀ i, ‖v i‖ = 1) :
    (Complex.exp (-(θ * Complex.I)) * TauCeti.stdHolomorphicVolumeForm n v).re = 1 ↔
      IsCalibratedSpecialLagrangianBasis θ v := by
  have hexp_norm : ‖Complex.exp (-(θ * Complex.I))‖ = 1 := by
    rw [show -(θ * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  constructor
  · intro hre
    set w := Complex.exp (-(θ * Complex.I)) * TauCeti.stdHolomorphicVolumeForm n v
    have hwnorm : ‖w‖ ≤ 1 := by
      rw [norm_mul, hexp_norm, one_mul]
      exact TauCeti.norm_stdHolomorphicVolumeForm_le_one fun i ↦ (hv i).le
    have hsq : w.re ^ 2 + w.im ^ 2 ≤ 1 := by
      have h2 : ‖w‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg w]
      rwa [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← sq, ← sq] at h2
    have him : w.im = 0 :=
      sq_eq_zero_iff.mp (le_antisymm (by nlinarith [hre]) (sq_nonneg _))
    have hw1 : w = 1 := Complex.ext (by simpa using hre) (by simpa using him)
    have hvol : TauCeti.stdHolomorphicVolumeForm n v = Complex.exp (θ * Complex.I) := by
      calc TauCeti.stdHolomorphicVolumeForm n v
          = Complex.exp (θ * Complex.I) * w := by
            simp only [w, ← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
        _ = Complex.exp (θ * Complex.I) := by rw [hw1, mul_one]
    have hnorm1 : ‖TauCeti.stdHolomorphicVolumeForm n v‖ = 1 := by
      rw [hvol, Complex.norm_exp_ofReal_mul_I]
    exact ⟨(TauCeti.norm_stdHolomorphicVolumeForm_eq_one_iff_orthonormal_complex hv).mp hnorm1,
      hvol⟩
  · rintro ⟨_, hvol⟩
    rw [hvol, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, Complex.one_re]

/-- For principal phases $\theta \in (-\pi, \pi]$, `IsCalibratedSpecialLagrangianBasis θ v` is
equivalent to `Orthonormal ℂ v ∧ lagrangianAngle n v = θ`. -/
theorem isCalibratedSpecialLagrangianBasis_iff_lagrangianAngle {n : ℕ} {θ : ℝ}
    (hθ : θ ∈ Set.Ioc (-Real.pi) Real.pi) {v : Fin n → EuclideanSpace ℂ (Fin n)} :
    IsCalibratedSpecialLagrangianBasis θ v ↔
      Orthonormal ℂ v ∧ TauCeti.lagrangianAngle n v = θ := by
  rw [isCalibratedSpecialLagrangianBasis_iff]
  refine and_congr_right fun hv ↦ ⟨fun hvol ↦ ?_, fun hang ↦ ?_⟩
  · rw [TauCeti.lagrangianAngle_def, hvol, Complex.arg_exp_mul_I]
    exact (toIocMod_eq_self Real.two_pi_pos).mpr ⟨hθ.1, by linarith [hθ.2]⟩
  · rw [← hang, TauCeti.exp_lagrangianAngle_mul_I hv]

/-- Bridge between the matrix Lagrangian phase `PaperLib.PDE.lagrangianPhase` and calibrated special
Lagrangian frames: for any real symmetric matrix `M`, the frame rotated by the arctangents of the
eigenvalues of `M` is a calibrated special Lagrangian basis of phase `lagrangianPhase M`. -/
theorem isCalibratedSpecialLagrangianBasis_stdRotatedLagrangianBasis_arctan {n : ℕ}
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsHermitian) :
    IsCalibratedSpecialLagrangianBasis (PaperLib.PDE.lagrangianPhase M)
      (TauCeti.stdRotatedLagrangianBasis (fun i ↦ Real.arctan (hM.eigenvalues i))) := by
  refine ⟨TauCeti.orthonormal_stdRotatedLagrangianBasis _, ?_⟩
  rw [TauCeti.stdHolomorphicVolumeForm_stdRotatedLagrangianBasis,
    PaperLib.PDE.lagrangianPhase_eq_sum_eigenvalues hM]

/-- A $C^2$ potential function `u : ℝⁿ → ℝ` defines a **special Lagrangian gradient graph** of
constant phase `θ` on `Ω` if `lagrangianPhase (coordHessianMatrix u x) = θ` on `Ω`. -/
def IsSpecialLagrangianGraph {n : ℕ} (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (θ : ℝ) : Prop :=
  ContDiffOn ℝ 2 u Ω ∧
    ∀ x ∈ Ω, PaperLib.PDE.lagrangianPhase (PaperLib.Analysis.PDE.coordHessianMatrix u x) = θ

@[grind =]
theorem isSpecialLagrangianGraph_iff {n : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {θ : ℝ} :
    IsSpecialLagrangianGraph u Ω θ ↔
      ContDiffOn ℝ 2 u Ω ∧
        ∀ x ∈ Ω,
          PaperLib.PDE.lagrangianPhase (PaperLib.Analysis.PDE.coordHessianMatrix u x) = θ :=
  by rfl

/-- Every special Lagrangian gradient graph on an open set satisfies the polynomial special
Lagrangian PDE $\cos\theta\,\mathrm{Im}\det(I + i D^2 u) -
\sin\theta\,\mathrm{Re}\det(I + i D^2 u) = 0$ at every point of `Ω`. -/
theorem IsSpecialLagrangianGraph.specialLagrangian_pde_eq_zero {n : ℕ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {Ω : Set (EuclideanSpace ℝ (Fin n))} {θ : ℝ}
    (hΩ : IsOpen Ω) (hu : IsSpecialLagrangianGraph u Ω θ) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Ω) :
    Real.cos θ *
        (1 + Complex.I •
          (PaperLib.Analysis.PDE.coordHessianMatrix u x).map Complex.ofReal).det.im -
      Real.sin θ *
        (1 + Complex.I •
          (PaperLib.Analysis.PDE.coordHessianMatrix u x).map Complex.ofReal).det.re = 0 :=
  PaperLib.PDE.specialLagrangian_eq_zero_of_lagrangianPhase_eq
    (PaperLib.PDE.hessianMatrix_isHermitian (hu.1.contDiffAt (hΩ.mem_nhds hx))) (hu.2 x hx)

end SpecialLagrangianBridge

end

/-! ### 3. Non-Degenerate Positive and Negative Witnesses -/

private example :
    TauCeti.IsSpecialLagrangianBasis (TauCeti.stdRotatedLagrangianBasis (0 : Fin 2 → ℝ)) ∧
      IsCalibratedSpecialLagrangianBasis 0 (TauCeti.stdRotatedLagrangianBasis (0 : Fin 2 → ℝ)) ∧
      TauCeti.lagrangianAngle 2 (TauCeti.stdRotatedLagrangianBasis (0 : Fin 2 → ℝ)) = 0 ∧
      ¬TauCeti.IsSpecialLagrangianBasis
        (TauCeti.stdRotatedLagrangianBasis (fun _ : Fin 2 ↦ Real.pi / 4)) ∧
      IsCalibratedSpecialLagrangianBasis (Real.pi / 2)
        (TauCeti.stdRotatedLagrangianBasis (fun _ : Fin 2 ↦ Real.pi / 4)) := by
  refine ⟨TauCeti.isSpecialLagrangianBasis_stdRealPlaneFinTwo,
    ⟨TauCeti.orthonormal_stdRotatedLagrangianBasis _, ?_⟩,
    TauCeti.lagrangianAngle_stdRealPlaneFinTwo,
    TauCeti.not_isSpecialLagrangianBasis_quarterTurnFinTwo,
    ⟨TauCeti.orthonormal_stdRotatedLagrangianBasis _, ?_⟩⟩
  · rw [TauCeti.stdHolomorphicVolumeForm_stdRealPlaneFinTwo]
    simp
  · rw [TauCeti.stdHolomorphicVolumeForm_quarterTurnFinTwo]
    rw [show ((Real.pi / 2 : ℝ) : ℂ) * Complex.I = (Real.pi / 2 : ℂ) * Complex.I by
        push_cast; rfl,
      Complex.exp_pi_div_two_mul_I]

end PaperLib.Geometry.MinimalSurface

end
