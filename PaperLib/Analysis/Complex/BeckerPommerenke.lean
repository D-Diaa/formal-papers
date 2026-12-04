module

public import PaperLib.Analysis.CoronaCauchyBeltrami.BeltramiPullback.Quasiconformal
public import PaperLib.Analysis.UnivalentFunctions.Subordination

import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Analysis.Calculus.Deriv.InjOn
import TauCeti.MeasureTheory.Function.MetricDerivative.Reparameterization

/-!
# Becker–Pommerenke Quasiconformal Reflection Extension and Linear-Perturbation Criteria

Develops the Becker–Pommerenke reflection extension of a holomorphic function on `Metric.ball 0 1`
to `ℂ`, computes its exterior planar Wirtinger derivatives, Beltrami coefficient, and complex
Jacobian, and proves global continuity, linear-perturbation bi-Lipschitz homeomorphism and
univalence criteria, and analytic `K`-quasiconformality.

## Main definitions

- `PaperLib.Complex.beckerPommerenkeExterior`: exterior reflection map
  `z ↦ f (conj z)⁻¹ + deriv f (conj z)⁻¹ * (z - (conj z)⁻¹)`.
- `PaperLib.Complex.beckerPommerenkeExtension`: piecewise reflection extension across the unit
  circle.

## Main results

- `PaperLib.Complex.planarWirtingerDeriv_beckerPommerenkeExterior` and
  `PaperLib.Complex.planarWirtingerDerivBar_beckerPommerenkeExterior`: closed-form exterior
  Wirtinger derivatives.
- `PaperLib.Complex.norm_beltramiCoeff_beckerPommerenkeExterior` and
  `PaperLib.Complex.complexJacobian_beckerPommerenkeExterior`: exact exterior Beltrami modulus
  and complex Jacobian.
- `PaperLib.Complex.continuous_beckerPommerenkeExtension`: global continuity under boundary
  continuity and bounded disc derivative.
- `PaperLib.Complex.isQuasiconformalHomeomorphOn_beckerPommerenkeExterior`,
  `PaperLib.Complex.isQuasiconformalHomeomorphOn_beckerPommerenkeExtension`, and
  `PaperLib.Complex.isQuasiconformalHomeomorph_of_beckerPommerenkeExtension`: exterior and global
  analytic `K`-quasiconformality under the Becker bound.
- `PaperLib.Complex.exists_homeomorph_of_sub_mul_lipschitz`,
  `PaperLib.Complex.lipschitz_beckerPommerenkeExtension_sub_mul`,
  `PaperLib.Complex.injOn_ball_of_norm_deriv_sub_lt`,
  `PaperLib.Complex.injOn_closedBall_of_norm_deriv_sub_le`,
  `PaperLib.Complex.IsNormalizedAnalytic.isSchlicht_of_norm_deriv_sub_lt`,
  `PaperLib.Complex.exists_homeomorph_beckerPommerenkeExtension_of_deriv_close`, and
  `PaperLib.Complex.isQuasiconformalHomeomorphOn_beckerPommerenkeExtension_of_deriv_close`:
  linear-perturbation bi-Lipschitz homeomorphism, univalence, and global quasiconformal extension
  criteria, together with positive and negative sharpness witnesses.

## References

- J. Becker, *Löwnersche Differentialgleichung und quasikonform fortsetzbare schlichte
  Funktionen*, J. Reine Angew. Math. **255** (1972), 23–43,
  doi:10.1515/crll.1972.255.23.
- O. Lehto, *Univalent Functions and Teichmüller Spaces*, Graduate Texts in Mathematics, vol. 109,
  Springer, 1987, doi:10.1007/978-1-4613-8652-0.
- G. Schober, *Univalent Functions—Selected Topics*, Lecture Notes in Mathematics, vol. 478,
  Springer, 1975, doi:10.1007/bfb0077279.
- Z. Nehari, *The Schwarzian derivative and schlicht functions*, Bull. Amer. Math. Soc. **55**
  (1949), no. 6, 545–551, doi:10.1090/s0002-9904-1949-09241-8.
-/

public section

namespace PaperLib.Complex

open _root_.Complex Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate NNReal

/-! ### Becker–Pommerenke exterior map and reflection extension -/

section Definitions

/-- The Becker–Pommerenke exterior formula
`z ↦ f (conj z)⁻¹ + deriv f (conj z)⁻¹ * (z - (conj z)⁻¹)`. -/
@[expose] noncomputable def beckerPommerenkeExterior (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  f (conj z)⁻¹ + deriv f (conj z)⁻¹ * (z - (conj z)⁻¹)

lemma beckerPommerenkeExterior_def (f : ℂ → ℂ) :
    beckerPommerenkeExterior f =
      fun z ↦ f (conj z)⁻¹ + deriv f (conj z)⁻¹ * (z - (conj z)⁻¹) := rfl

@[grind =]
lemma beckerPommerenkeExterior_apply (f : ℂ → ℂ) (z : ℂ) :
    beckerPommerenkeExterior f z = f (conj z)⁻¹ + deriv f (conj z)⁻¹ * (z - (conj z)⁻¹) := rfl

@[simp, grind =]
lemma beckerPommerenkeExterior_id (z : ℂ) : beckerPommerenkeExterior id z = z := by
  rw [beckerPommerenkeExterior_apply, id_eq, deriv_id]; ring

@[simp, grind =]
lemma beckerPommerenkeExterior_id' (z : ℂ) : beckerPommerenkeExterior (fun w : ℂ ↦ w) z = z :=
  beckerPommerenkeExterior_id z

/-- Boundary agreement: on the unit circle `‖z‖ = 1`, `(conj z)⁻¹ = z` and hence
`beckerPommerenkeExterior f z = f z`. -/
theorem beckerPommerenkeExterior_eq_of_norm_eq_one (f : ℂ → ℂ) {z : ℂ} (hz : ‖z‖ = 1) :
    beckerPommerenkeExterior f z = f z := by
  have hinv : (conj z)⁻¹ = z :=
    inv_eq_of_mul_eq_one_left (by rw [mul_conj, normSq_eq_norm_sq, hz]; norm_num)
  rw [beckerPommerenkeExterior_apply, hinv, sub_self, mul_zero, add_zero]

/-- Linear-shift equivariance of `PaperLib.Complex.beckerPommerenkeExterior` whenever `f` is
complex differentiable at `(conj z)⁻¹`. -/
theorem beckerPommerenkeExterior_sub_mul {f : ℂ → ℂ} {c z : ℂ}
    (hf : DifferentiableAt ℂ f (conj z)⁻¹) :
    beckerPommerenkeExterior (fun w ↦ f w - c * w) z =
      beckerPommerenkeExterior f z - c * z := by
  have hd : deriv (fun w ↦ f w - c * w) (conj z)⁻¹ = deriv f (conj z)⁻¹ - c :=
    (hf.hasDerivAt.sub (by simpa using (hasDerivAt_id (conj z)⁻¹).const_mul c)).deriv
  rw [beckerPommerenkeExterior_apply, beckerPommerenkeExterior_apply, hd]; ring

/-- The Becker–Pommerenke reflection extension of `f : ℂ → ℂ` across the unit circle: `f z` for
`‖z‖ ≤ 1` and `beckerPommerenkeExterior f z` for `1 < ‖z‖`. -/
@[expose] noncomputable def beckerPommerenkeExtension (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  if ‖z‖ ≤ 1 then f z else beckerPommerenkeExterior f z

lemma beckerPommerenkeExtension_def (f : ℂ → ℂ) :
    beckerPommerenkeExtension f =
      fun z ↦ if ‖z‖ ≤ 1 then f z else beckerPommerenkeExterior f z := rfl

@[grind =]
lemma beckerPommerenkeExtension_apply (f : ℂ → ℂ) (z : ℂ) :
    beckerPommerenkeExtension f z =
      if ‖z‖ ≤ 1 then f z else beckerPommerenkeExterior f z := rfl

@[simp, grind =]
lemma beckerPommerenkeExtension_id (z : ℂ) : beckerPommerenkeExtension id z = z := by
  rw [beckerPommerenkeExtension_apply, beckerPommerenkeExterior_id]; simp

@[simp, grind =]
lemma beckerPommerenkeExtension_id' (z : ℂ) : beckerPommerenkeExtension (fun w : ℂ ↦ w) z = z :=
  beckerPommerenkeExtension_id z

@[simp]
lemma beckerPommerenkeExtension_of_norm_le_one (f : ℂ → ℂ) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    beckerPommerenkeExtension f z = f z := by
  rw [beckerPommerenkeExtension_apply, ite_eq_left_iff]; exact fun h ↦ absurd hz h

@[simp]
lemma beckerPommerenkeExtension_of_one_lt_norm (f : ℂ → ℂ) {z : ℂ} (hz : 1 < ‖z‖) :
    beckerPommerenkeExtension f z = beckerPommerenkeExterior f z := by
  rw [beckerPommerenkeExtension_apply, ite_eq_right_iff]; exact fun h ↦ absurd h (not_le.mpr hz)

/-- Local germ equality `beckerPommerenkeExtension f =ᶠ[𝓝 z] f` on the open unit disc `‖z‖ < 1`.
-/
theorem beckerPommerenkeExtension_eventuallyEq_of_norm_lt_one (f : ℂ → ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    beckerPommerenkeExtension f =ᶠ[𝓝 z] f := by
  filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hz)] with w hw
  exact beckerPommerenkeExtension_of_norm_le_one f (mem_ball_zero_iff.mp hw).le

/-- Local germ equality `beckerPommerenkeExtension f =ᶠ[𝓝 z] beckerPommerenkeExterior f` on the
exterior `1 < ‖z‖`. -/
theorem beckerPommerenkeExtension_eventuallyEq_of_one_lt_norm (f : ℂ → ℂ) {z : ℂ} (hz : 1 < ‖z‖) :
    beckerPommerenkeExtension f =ᶠ[𝓝 z] beckerPommerenkeExterior f := by
  filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hz] with w hw
  exact beckerPommerenkeExtension_of_one_lt_norm f hw

private lemma inv_conj_mem_ball_of_one_lt_norm {z : ℂ} (hz : 1 < ‖z‖) :
    (conj z)⁻¹ ∈ Metric.ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_inv, norm_conj]; exact inv_lt_one_of_one_lt₀ hz

/-- Linear-shift equivariance of `PaperLib.Complex.beckerPommerenkeExtension` across all of `ℂ` for
any function complex differentiable on `Metric.ball (0 : ℂ) 1`. -/
theorem beckerPommerenkeExtension_sub_mul {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (c z : ℂ) :
    beckerPommerenkeExtension (fun w ↦ f w - c * w) z =
      beckerPommerenkeExtension f z - c * z := by
  by_cases hz : ‖z‖ ≤ 1
  · simp [beckerPommerenkeExtension_of_norm_le_one _ hz]
  · have hgt : 1 < ‖z‖ := not_le.mp hz
    rw [beckerPommerenkeExtension_of_one_lt_norm _ hgt,
      beckerPommerenkeExtension_of_one_lt_norm _ hgt]
    exact beckerPommerenkeExterior_sub_mul
      (hf.differentiableAt (isOpen_ball.mem_nhds (inv_conj_mem_ball_of_one_lt_norm hgt)))

end Definitions

/-! ### Exterior Wirtinger calculus, Beltrami coefficient, and complex Jacobian -/

section WirtingerCalculus

private lemma planarWirtinger_mul {g h : ℂ → ℂ} {z : ℂ}
    (hg : DifferentiableAt ℝ g z) (hh : DifferentiableAt ℝ h z) :
    planarWirtingerDeriv (fun w ↦ g w * h w) z =
        g z * planarWirtingerDeriv h z + h z * planarWirtingerDeriv g z ∧
      planarWirtingerDerivBar (fun w ↦ g w * h w) z =
        g z * planarWirtingerDerivBar h z + h z * planarWirtingerDerivBar g z := by
  simp only [planarWirtingerDeriv_eq_fderiv, planarWirtingerDerivBar_eq_fderiv]
  change (2 : ℂ)⁻¹ * (fderiv ℝ (g * h) z 1 - I * fderiv ℝ (g * h) z I) = _ ∧
    (2 : ℂ)⁻¹ * (fderiv ℝ (g * h) z 1 + I * fderiv ℝ (g * h) z I) = _
  rw [fderiv_mul hg hh]; simp only [add_apply, smul_apply, smul_eq_mul]; constructor <;> ring

private lemma planarWirtinger_sub {g h : ℂ → ℂ} {z : ℂ}
    (hg : DifferentiableAt ℝ g z) (hh : DifferentiableAt ℝ h z) :
    planarWirtingerDeriv (fun w ↦ g w - h w) z =
        planarWirtingerDeriv g z - planarWirtingerDeriv h z ∧
      planarWirtingerDerivBar (fun w ↦ g w - h w) z =
        planarWirtingerDerivBar g z - planarWirtingerDerivBar h z := by
  simp only [planarWirtingerDeriv_eq_fderiv, planarWirtingerDerivBar_eq_fderiv]
  change (2 : ℂ)⁻¹ * (fderiv ℝ (g - h) z 1 - I * fderiv ℝ (g - h) z I) = _ ∧
    (2 : ℂ)⁻¹ * (fderiv ℝ (g - h) z 1 + I * fderiv ℝ (g - h) z I) = _
  rw [fderiv_sub hg hh]; simp only [sub_apply]; constructor <;> ring

private lemma contDiffAt_inv_conj {z : ℂ} (hz : z ≠ 0) (n : WithTop ℕ∞) :
    ContDiffAt ℝ n (fun w : ℂ ↦ (conj w)⁻¹) z :=
  (contDiffAt_inv ℝ (by rwa [ne_eq, map_eq_zero])).comp z conjCLE.contDiff.contDiffAt

private lemma differentiableAt_inv_conj {z : ℂ} (hz : z ≠ 0) :
    DifferentiableAt ℝ (fun w : ℂ ↦ (conj w)⁻¹) z :=
  (contDiffAt_inv_conj hz 1).differentiableAt one_ne_zero

private lemma planarWirtinger_inv_conj {z : ℂ} (hz : z ≠ 0) :
    planarWirtingerDeriv (fun w : ℂ ↦ (conj w)⁻¹) z = 0 ∧
      planarWirtingerDerivBar (fun w : ℂ ↦ (conj w)⁻¹) z = -((conj z) ^ 2)⁻¹ := by
  have hc : conj z ≠ 0 := by rwa [ne_eq, map_eq_zero]
  change planarWirtingerDeriv (Inv.inv ∘ (conj : ℂ → ℂ)) z = 0 ∧
    planarWirtingerDerivBar (Inv.inv ∘ (conj : ℂ → ℂ)) z = _
  exact ⟨by rw [planarWirtingerDeriv_comp_of_differentiableAt_left
      (hasDerivAt_inv hc).differentiableAt conjCLE.differentiable.differentiableAt,
      planarWirtingerDeriv_conj, mul_zero],
    by rw [planarWirtingerDerivBar_comp_of_differentiableAt_left
      (hasDerivAt_inv hc).differentiableAt conjCLE.differentiable.differentiableAt,
      (hasDerivAt_inv hc).deriv, planarWirtingerDerivBar_conj, mul_one]⟩

private lemma planarWirtinger_comp_inv_conj {g : ℂ → ℂ} {z : ℂ} (hz : z ≠ 0)
    (hg : DifferentiableAt ℂ g (conj z)⁻¹) :
    planarWirtingerDeriv (fun u ↦ g (conj u)⁻¹) z = 0 ∧
      planarWirtingerDerivBar (fun u ↦ g (conj u)⁻¹) z =
        deriv g (conj z)⁻¹ * -((conj z) ^ 2)⁻¹ := by
  change planarWirtingerDeriv (g ∘ fun u ↦ (conj u)⁻¹) z = 0 ∧
    planarWirtingerDerivBar (g ∘ fun u ↦ (conj u)⁻¹) z = _
  exact ⟨by rw [planarWirtingerDeriv_comp_of_differentiableAt_left (g := g)
      (F := fun u ↦ (conj u)⁻¹) hg (differentiableAt_inv_conj hz),
      (planarWirtinger_inv_conj hz).1, mul_zero],
    by rw [planarWirtingerDerivBar_comp_of_differentiableAt_left (g := g)
      (F := fun u ↦ (conj u)⁻¹) hg (differentiableAt_inv_conj hz),
      (planarWirtinger_inv_conj hz).2]⟩

/-- Smooth (`ContDiffAt ℝ n`) regularity of `PaperLib.Complex.beckerPommerenkeExterior f` at every
exterior point `1 < ‖z‖` when `f` is complex differentiable on `Metric.ball (0 : ℂ) 1`. -/
theorem contDiffAt_beckerPommerenkeExterior {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) {z : ℂ} (hz : 1 < ‖z‖) (n : WithTop ℕ∞) :
    ContDiffAt ℝ n (beckerPommerenkeExterior f) z := by
  have hw := isOpen_ball.mem_nhds (inv_conj_mem_ball_of_one_lt_norm hz)
  have hι := contDiffAt_inv_conj (norm_pos_iff.mp (zero_lt_one.trans hz)) n
  have hf_cd : ContDiffAt ℝ n f (conj z)⁻¹ :=
    ((hf.contDiffOn (n := n) isOpen_ball).contDiffAt hw).restrict_scalars ℝ
  have hdf_cd : ContDiffAt ℝ n (deriv f) (conj z)⁻¹ :=
    (((hf.deriv isOpen_ball).contDiffOn (n := n) isOpen_ball).contDiffAt hw).restrict_scalars ℝ
  change ContDiffAt ℝ n
    ((f ∘ fun u ↦ (conj u)⁻¹) + (deriv f ∘ fun u ↦ (conj u)⁻¹) * (id - fun u ↦ (conj u)⁻¹)) z
  exact (hf_cd.comp z hι).add ((hdf_cd.comp z hι).mul (contDiffAt_id.sub hι))

/-- Real differentiability of `PaperLib.Complex.beckerPommerenkeExterior f` at every exterior point
`1 < ‖z‖` when `f` is complex differentiable on `Metric.ball (0 : ℂ) 1`. -/
theorem differentiableAt_beckerPommerenkeExterior {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) {z : ℂ} (hz : 1 < ‖z‖) :
    DifferentiableAt ℝ (beckerPommerenkeExterior f) z :=
  (contDiffAt_beckerPommerenkeExterior hf hz 1).differentiableAt one_ne_zero

private lemma exterior_pieces_differentiableAt {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) {z : ℂ} (hz : 1 < ‖z‖) :
    DifferentiableAt ℝ (fun u ↦ f (conj u)⁻¹) z ∧
      DifferentiableAt ℝ (fun u ↦ deriv f (conj u)⁻¹) z ∧
      DifferentiableAt ℝ (fun u ↦ u - (conj u)⁻¹) z := by
  have hw := isOpen_ball.mem_nhds (inv_conj_mem_ball_of_one_lt_norm hz)
  have hι := differentiableAt_inv_conj (norm_pos_iff.mp (zero_lt_one.trans hz))
  exact ⟨DifferentiableAt.comp (𝕜 := ℝ) (g := f) (f := fun u : ℂ ↦ (conj u)⁻¹) z
      ((hf.differentiableAt hw).restrictScalars ℝ) hι,
    DifferentiableAt.comp (𝕜 := ℝ) (g := deriv f) (f := fun u : ℂ ↦ (conj u)⁻¹) z
      (((hf.deriv isOpen_ball).differentiableAt hw).restrictScalars ℝ) hι,
    differentiableAt_id.sub hι⟩

/-- Holomorphic Wirtinger derivative of the Becker–Pommerenke exterior map: for `1 < ‖z‖`,
`∂_z (beckerPommerenkeExterior f)(z) = deriv f (conj z)⁻¹`. -/
theorem planarWirtingerDeriv_beckerPommerenkeExterior {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) {z : ℂ} (hz : 1 < ‖z‖) :
    planarWirtingerDeriv (beckerPommerenkeExterior f) z = deriv f (conj z)⁻¹ := by
  have hz0 : z ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hz)
  have hw := isOpen_ball.mem_nhds (inv_conj_mem_ball_of_one_lt_norm hz)
  obtain ⟨h1, h2, h3⟩ := exterior_pieces_differentiableAt hf hz
  rw [beckerPommerenkeExterior_def, planarWirtingerDeriv_add h1 (h2.fun_mul h3),
    (planarWirtinger_mul h2 h3).1,
    (planarWirtinger_sub differentiableAt_fun_id (differentiableAt_inv_conj hz0)).1,
    (planarWirtinger_comp_inv_conj hz0 (hf.differentiableAt hw)).1,
    (planarWirtinger_comp_inv_conj hz0 ((hf.deriv isOpen_ball).differentiableAt hw)).1,
    planarWirtingerDeriv_id, (planarWirtinger_inv_conj hz0).1]
  ring

/-- Antiholomorphic Wirtinger derivative of the Becker–Pommerenke exterior map: for `1 < ‖z‖`,
`∂_{\bar z} (beckerPommerenkeExterior f)(z) = -((z - (conj z)⁻¹) * ((conj z) ^ 2)⁻¹) *
deriv (deriv f) (conj z)⁻¹`. -/
theorem planarWirtingerDerivBar_beckerPommerenkeExterior {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) {z : ℂ} (hz : 1 < ‖z‖) :
    planarWirtingerDerivBar (beckerPommerenkeExterior f) z =
      -((z - (conj z)⁻¹) * ((conj z) ^ 2)⁻¹) * deriv (deriv f) (conj z)⁻¹ := by
  have hz0 : z ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hz)
  have hw := isOpen_ball.mem_nhds (inv_conj_mem_ball_of_one_lt_norm hz)
  obtain ⟨h1, h2, h3⟩ := exterior_pieces_differentiableAt hf hz
  rw [beckerPommerenkeExterior_def, planarWirtingerDerivBar_add h1 (h2.fun_mul h3),
    (planarWirtinger_mul h2 h3).2,
    (planarWirtinger_sub differentiableAt_fun_id (differentiableAt_inv_conj hz0)).2,
    (planarWirtinger_comp_inv_conj hz0 (hf.differentiableAt hw)).2,
    (planarWirtinger_comp_inv_conj hz0 ((hf.deriv isOpen_ball).differentiableAt hw)).2,
    planarWirtingerDerivBar_id, (planarWirtinger_inv_conj hz0).2]
  ring

private lemma norm_becker_factor {z : ℂ} (hz : 1 < ‖z‖) :
    ‖-((z - (conj z)⁻¹) * ((conj z) ^ 2)⁻¹)‖ = (1 - ‖(conj z)⁻¹‖ ^ 2) * ‖(conj z)⁻¹‖ := by
  have hz_pos : 0 < ‖z‖ := zero_lt_one.trans hz
  have hc_ne : conj z ≠ 0 := by rw [ne_eq, map_eq_zero]; exact norm_pos_iff.mp hz_pos
  have hsub : z - (conj z)⁻¹ = (((‖z‖ ^ 2 - 1 : ℝ) : ℂ)) / conj z := by
    rw [eq_div_iff hc_ne, sub_mul, inv_mul_cancel₀ hc_ne, mul_conj, normSq_eq_norm_sq,
      ofReal_sub, ofReal_one]
  rw [norm_neg, norm_mul, hsub, norm_div, _root_.Complex.norm_real,
    Real.norm_of_nonneg (by nlinarith : 0 ≤ ‖z‖ ^ 2 - 1),
    norm_inv, norm_pow, norm_conj, norm_inv, norm_conj]
  field_simp [hz_pos.ne']

/-- Exact modulus of `∂_{\bar z} (beckerPommerenkeExterior f)(z)` for `1 < ‖z‖`:
`‖∂_{\bar z} F(z)‖ = (1 - ‖w‖^2) * ‖w * deriv (deriv f) w‖` where `w = (conj z)⁻¹`. -/
theorem norm_planarWirtingerDerivBar_beckerPommerenkeExterior {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) {z : ℂ} (hz : 1 < ‖z‖) :
    ‖planarWirtingerDerivBar (beckerPommerenkeExterior f) z‖ =
      (1 - ‖(conj z)⁻¹‖ ^ 2) * ‖(conj z)⁻¹ * deriv (deriv f) (conj z)⁻¹‖ := by
  rw [planarWirtingerDerivBar_beckerPommerenkeExterior hf hz, norm_mul, norm_becker_factor hz,
    norm_mul, mul_assoc]

/-- Exact Beltrami coefficient of `PaperLib.Complex.beckerPommerenkeExterior f` at `1 < ‖z‖`. -/
theorem beltramiCoeff_beckerPommerenkeExterior {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) {z : ℂ} (hz : 1 < ‖z‖) :
    beltramiCoeff (beckerPommerenkeExterior f) z =
      -((z - (conj z)⁻¹) * ((conj z) ^ 2)⁻¹) * deriv (deriv f) (conj z)⁻¹ /
        deriv f (conj z)⁻¹ := by
  rw [beltramiCoeff_apply, planarWirtingerDerivBar_beckerPommerenkeExterior hf hz,
    planarWirtingerDeriv_beckerPommerenkeExterior hf hz]

/-- Exact modulus of the Beltrami coefficient of `PaperLib.Complex.beckerPommerenkeExterior f` for
`1 < ‖z‖`: `‖μ_F(z)‖ = (1 - ‖w‖^2) * ‖w * deriv (deriv f) w / deriv f w‖` where
`w = (conj z)⁻¹`. -/
theorem norm_beltramiCoeff_beckerPommerenkeExterior {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) {z : ℂ} (hz : 1 < ‖z‖) :
    ‖beltramiCoeff (beckerPommerenkeExterior f) z‖ =
      (1 - ‖(conj z)⁻¹‖ ^ 2) *
        ‖(conj z)⁻¹ * deriv (deriv f) (conj z)⁻¹ / deriv f (conj z)⁻¹‖ := by
  rw [beltramiCoeff_apply, norm_div, planarWirtingerDeriv_beckerPommerenkeExterior hf hz,
    norm_planarWirtingerDerivBar_beckerPommerenkeExterior hf hz, mul_div_assoc, ← norm_div]

/-- Exact complex Jacobian of `PaperLib.Complex.beckerPommerenkeExterior f` for `1 < ‖z‖` and
`deriv f (conj z)⁻¹ ≠ 0`:
`J_F(z) = ‖deriv f w‖^2 * (1 - ((1 - ‖w‖^2) * ‖w * deriv (deriv f) w / deriv f w‖)^2)` where
`w = (conj z)⁻¹`. -/
theorem complexJacobian_beckerPommerenkeExterior {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) {z : ℂ} (hz : 1 < ‖z‖)
    (hderiv : deriv f (conj z)⁻¹ ≠ 0) :
    complexJacobian (beckerPommerenkeExterior f) z =
      ‖deriv f (conj z)⁻¹‖ ^ 2 *
        (1 - ((1 - ‖(conj z)⁻¹‖ ^ 2) *
          ‖(conj z)⁻¹ * deriv (deriv f) (conj z)⁻¹ / deriv f (conj z)⁻¹‖) ^ 2) := by
  have hnorm_ne : ‖deriv f (conj z)⁻¹‖ ≠ 0 := norm_ne_zero_iff.mpr hderiv
  rw [complexJacobian_apply, planarWirtingerDeriv_beckerPommerenkeExterior hf hz,
    norm_planarWirtingerDerivBar_beckerPommerenkeExterior hf hz, norm_div]
  field_simp [hnorm_ne]

end WirtingerCalculus

/-! ### Continuity, ACL regularity, and quasiconformality -/

section ContinuityAndQuasiconformality

/-- Global continuity of `PaperLib.Complex.beckerPommerenkeExtension f` on `ℂ` whenever `f` is
continuous on `Metric.closedBall 0 1`, holomorphic on `Metric.ball 0 1`, and has bounded
derivative on `Metric.ball 0 1`. -/
theorem continuous_beckerPommerenkeExtension {f : ℂ → ℂ}
    (hf_cont : ContinuousOn f (Metric.closedBall 0 1))
    (hf_diff : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hf_bdd : ∃ M : ℝ, ∀ w ∈ Metric.ball (0 : ℂ) 1, ‖deriv f w‖ ≤ M) :
    Continuous (beckerPommerenkeExtension f) := by
  rw [continuous_iff_continuousAt]
  intro z₀
  rcases lt_trichotomy ‖z₀‖ 1 with hlt | heq | hgt
  · exact (hf_diff.differentiableAt
      (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hlt))).continuousAt.congr
      (beckerPommerenkeExtension_eventuallyEq_of_norm_lt_one f hlt).symm
  · obtain ⟨M₀, hM₀⟩ := hf_bdd
    let M : ℝ := max M₀ 0 + 1
    have hM_pos : 0 < M := by positivity
    have hinv_z₀ : (conj z₀)⁻¹ = z₀ :=
      inv_eq_of_mul_eq_one_left (by rw [mul_conj, normSq_eq_norm_sq, heq]; norm_num)
    have hι_c : ContinuousAt (fun z : ℂ ↦ (conj z)⁻¹) z₀ :=
      (differentiableAt_inv_conj (norm_pos_iff.mp (by linarith))).continuousAt
    rw [ContinuousAt, Metric.tendsto_nhds_nhds]
    intro ε hε
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousWithinAt_iff.mp
      (hf_cont z₀ (mem_closedBall_zero_iff.mpr heq.le)) (ε / 2) (half_pos hε)
    obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.tendsto_nhds_nhds.mp
      (by simpa [hinv_z₀] using hι_c.tendsto : Tendsto (fun z : ℂ ↦ (conj z)⁻¹) (𝓝 z₀) (𝓝 z₀))
      δ₁ hδ₁_pos
    obtain ⟨δ₃, hδ₃_pos, hδ₃⟩ := Metric.tendsto_nhds_nhds.mp
      (by simpa [hinv_z₀] using (continuousAt_id.fun_sub hι_c).tendsto :
        Tendsto (fun z : ℂ ↦ z - (conj z)⁻¹) (𝓝 z₀) (𝓝 0)) (ε / (2 * M)) (div_pos hε (by linarith))
    refine ⟨min δ₁ (min δ₂ δ₃), lt_min hδ₁_pos (lt_min hδ₂_pos hδ₃_pos), fun z hz ↦ ?_⟩
    rw [beckerPommerenkeExtension_of_norm_le_one f heq.le]
    by_cases hle : ‖z‖ ≤ 1
    · rw [beckerPommerenkeExtension_of_norm_le_one f hle]
      exact (hδ₁ (mem_closedBall_zero_iff.mpr hle) (hz.trans_le (min_le_left _ _))).trans
        (half_lt_self hε)
    · have hgt' : 1 < ‖z‖ := not_le.mp hle
      have hw := inv_conj_mem_ball_of_one_lt_norm hgt'
      rw [beckerPommerenkeExtension_of_one_lt_norm f hgt', beckerPommerenkeExterior_apply,
        dist_eq_norm, show f (conj z)⁻¹ + deriv f (conj z)⁻¹ * (z - (conj z)⁻¹) - f z₀ =
          (f (conj z)⁻¹ - f z₀) + deriv f (conj z)⁻¹ * (z - (conj z)⁻¹) by ring]
      have h1 : ‖f (conj z)⁻¹ - f z₀‖ < ε / 2 := by
        simpa [dist_eq_norm] using hδ₁ (ball_subset_closedBall hw)
          (hδ₂ (hz.trans_le ((min_le_right _ _).trans (min_le_left _ _))))
      have hsub : ‖z - (conj z)⁻¹‖ < ε / (2 * M) := by
        simpa [dist_zero_right] using
          hδ₃ (hz.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
      have h2 : ‖deriv f (conj z)⁻¹ * (z - (conj z)⁻¹)‖ < ε / 2 := by
        rw [norm_mul]
        have hM_bd : ‖deriv f (conj z)⁻¹‖ ≤ M := (hM₀ _ hw).trans (by linarith [le_max_left M₀ 0])
        have hmul := (mul_le_mul_of_nonneg_right hM_bd (norm_nonneg _)).trans_lt
          (mul_lt_mul_of_pos_left hsub hM_pos)
        rwa [show M * (ε / (2 * M)) = ε / 2 by field_simp [hM_pos.ne']] at hmul
      linarith [norm_add_le (f (conj z)⁻¹ - f z₀) (deriv f (conj z)⁻¹ * (z - (conj z)⁻¹))]
  · exact (differentiableAt_beckerPommerenkeExterior hf_diff hgt).continuousAt.congr
      (beckerPommerenkeExtension_eventuallyEq_of_one_lt_norm f hgt).symm

/-- Every globally Lipschitz map `F : ℂ → ℂ` satisfies `Complex.IsACLOn Ω F` on every subset
`Ω ⊆ ℂ`. -/
theorem isACLOn_of_lipschitzWith {L : ℝ≥0} {F : ℂ → ℂ} (hLip : LipschitzWith L F) (Ω : Set ℂ) :
    IsACLOn Ω F := fun _ _ _ _ _ _ _ ↦
  ⟨Eventually.of_forall fun y ↦ (hLip.comp <|
      LipschitzWith.of_dist_le_mul (K := 1) fun x₁ x₂ ↦ by
        rw [NNReal.coe_one, one_mul, dist_eq_norm, Real.dist_eq,
          show ((x₁ : ℂ) + (y : ℂ) * I) - ((x₂ : ℂ) + (y : ℂ) * I) = ((x₁ - x₂ : ℝ) : ℂ) by
            push_cast; ring, _root_.Complex.norm_real, Real.norm_eq_abs]).lipschitzOnWith
    |>.absolutelyContinuousOnInterval,
   Eventually.of_forall fun x ↦ (hLip.comp <|
      LipschitzWith.of_dist_le_mul (K := 1) fun y₁ y₂ ↦ by
        rw [NNReal.coe_one, one_mul, dist_eq_norm, Real.dist_eq,
          show ((x : ℂ) + (y₁ : ℂ) * I) - ((x : ℂ) + (y₂ : ℂ) * I) = ((y₁ - y₂ : ℝ) : ℂ) * I by
            push_cast; ring, norm_mul, _root_.Complex.norm_I, mul_one, _root_.Complex.norm_real,
          Real.norm_eq_abs]).lipschitzOnWith.absolutelyContinuousOnInterval⟩

private lemma exterior_jacobian_pos_and_beltrami_le {f : ℂ → ℂ} {k : ℝ} {z : ℂ} (hz : 1 < ‖z‖)
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hderiv_ne : ∀ w ∈ Metric.ball (0 : ℂ) 1, deriv f w ≠ 0) (hk : IsBeltramiCoeff k)
    (hbecker : ∀ w ∈ Metric.ball (0 : ℂ) 1,
      (1 - ‖w‖ ^ 2) * ‖w * deriv (deriv f) w / deriv f w‖ ≤ k) :
    0 < complexJacobian (beckerPommerenkeExterior f) z ∧
      ‖planarWirtingerDerivBar (beckerPommerenkeExterior f) z‖ ≤
        k * ‖planarWirtingerDeriv (beckerPommerenkeExterior f) z‖ := by
  have hw := inv_conj_mem_ball_of_one_lt_norm hz
  have hne := hderiv_ne _ hw
  have hle := hbecker _ hw
  refine ⟨?_, ?_⟩
  · rw [complexJacobian_beckerPommerenkeExterior hf hz hne]
    have hnn : 0 ≤ (1 - ‖(conj z)⁻¹‖ ^ 2) *
        ‖(conj z)⁻¹ * deriv (deriv f) (conj z)⁻¹ / deriv f (conj z)⁻¹‖ :=
      mul_nonneg (by nlinarith [mem_ball_zero_iff.mp hw, norm_nonneg (conj z)⁻¹]) (norm_nonneg _)
    exact mul_pos (sq_pos_of_pos (norm_pos_iff.mpr hne)) (by nlinarith [hk.nonneg, hk.lt_one])
  · rw [norm_planarWirtingerDerivBar_beckerPommerenkeExterior hf hz,
      planarWirtingerDeriv_beckerPommerenkeExterior hf hz]
    rwa [norm_div, div_eq_mul_inv, ← mul_assoc, mul_inv_le_iff₀ (norm_pos_iff.mpr hne)] at hle

/-- Exterior quasiconformality of `PaperLib.Complex.beckerPommerenkeExterior f`: on any open subset
`Ω ⊆ {z : ℂ | 1 < ‖z‖}` on which `beckerPommerenkeExterior f` restricts to a homeomorphism
`Ω ≃ₜ Ω'`, the Becker bound `(1 - ‖w‖^2) * ‖w * f''(w) / f'(w)‖ ≤ k < 1` implies
`IsQuasiconformalHomeomorphOn (maximalDilatation k) (beckerPommerenkeExterior f) Ω Ω'`. -/
theorem isQuasiconformalHomeomorphOn_beckerPommerenkeExterior {f : ℂ → ℂ} {k : ℝ}
    {Ω Ω' : Set ℂ} (hΩ : IsOpen Ω) (hsub : Ω ⊆ {z : ℂ | 1 < ‖z‖})
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hderiv_ne : ∀ w ∈ Metric.ball (0 : ℂ) 1, deriv f w ≠ 0) (hk : IsBeltramiCoeff k)
    (hbecker : ∀ w ∈ Metric.ball (0 : ℂ) 1,
      (1 - ‖w‖ ^ 2) * ‖w * deriv (deriv f) w / deriv f w‖ ≤ k)
    (he : ∃ e : Ω ≃ₜ Ω', ∀ z : Ω, (e z : ℂ) = beckerPommerenkeExterior f z.1) :
    IsQuasiconformalHomeomorphOn (maximalDilatation k) (beckerPommerenkeExterior f) Ω Ω' := by
  have hcd : ContDiffOn ℝ 1 (beckerPommerenkeExterior f) Ω := fun z hz ↦
    (contDiffAt_beckerPommerenkeExterior hf (hsub hz) 1).contDiffWithinAt
  have hdf_cont : ContinuousOn (fun z : ℂ ↦ ‖fderiv ℝ (beckerPommerenkeExterior f) z‖ ^ 2) Ω :=
    (continuous_norm.comp_continuousOn fun z hz ↦
      ((contDiffAt_beckerPommerenkeExterior hf (hsub hz) 1).continuousAt_fderiv
        one_ne_zero).continuousWithinAt).pow 2
  refine ⟨one_le_maximalDilatation hk, he, isACLOn_of_contDiffOn hcd,
    hdf_cont.locallyIntegrableOn hΩ.measurableSet,
    (ae_restrict_iff' hΩ.measurableSet).mpr <| Eventually.of_forall fun z hz ↦
      differentiableAt_beckerPommerenkeExterior hf (hsub hz),
    (ae_restrict_iff' hΩ.measurableSet).mpr <| Eventually.of_forall fun z hz ↦
      (exterior_jacobian_pos_and_beltrami_le (hsub hz) hf hderiv_ne hk hbecker).1,
    (ae_restrict_iff' hΩ.measurableSet).mpr <| Eventually.of_forall fun z hz ↦ by
      rw [beltramiEccentricity_maximalDilatation hk.lt_one]
      exact (exterior_jacobian_pos_and_beltrami_le (hsub hz) hf hderiv_ne hk hbecker).2⟩

/-- Global `maximalDilatation k`-quasiconformality of
`PaperLib.Complex.beckerPommerenkeExtension f` on `ℂ`: if `f` is holomorphic with nonvanishing
derivative on `Metric.ball 0 1`, satisfies the Becker bound
`(1 - ‖w‖^2) * ‖w * f''(w) / f'(w)‖ ≤ k < 1`, and `beckerPommerenkeExtension f` is globally
Lipschitz and realized by a homeomorphism `ℂ ≃ₜ ℂ`, then `beckerPommerenkeExtension f` is an
analytic `maximalDilatation k`-quasiconformal homeomorphism of `ℂ`. -/
theorem isQuasiconformalHomeomorphOn_beckerPommerenkeExtension {f : ℂ → ℂ} {k : ℝ} {L : ℝ≥0}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hderiv_ne : ∀ w ∈ Metric.ball (0 : ℂ) 1, deriv f w ≠ 0) (hk : IsBeltramiCoeff k)
    (hbecker : ∀ w ∈ Metric.ball (0 : ℂ) 1,
      (1 - ‖w‖ ^ 2) * ‖w * deriv (deriv f) w / deriv f w‖ ≤ k)
    (hLip : LipschitzWith L (beckerPommerenkeExtension f))
    (he : ∃ ρ : ℂ ≃ₜ ℂ, ⇑ρ = beckerPommerenkeExtension f) :
    IsQuasiconformalHomeomorphOn (maximalDilatation k) (beckerPommerenkeExtension f)
      Set.univ Set.univ := by
  obtain ⟨ρ, hρ⟩ := he
  let e : (Set.univ : Set ℂ) ≃ₜ (Set.univ : Set ℂ) :=
    (Homeomorph.Set.univ ℂ).trans (ρ.trans (Homeomorph.Set.univ ℂ).symm)
  have hae_ne : ∀ᵐ z : ℂ ∂volume, ‖z‖ ≠ 1 := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp (Measure.addHaar_sphere volume (0 : ℂ) 1)]
      with z hz
    simpa [Metric.mem_sphere, dist_zero_right] using hz
  have hloc : LocallyIntegrableOn
      (fun z : ℂ ↦ ‖fderiv ℝ (beckerPommerenkeExtension f) z‖ ^ 2) Set.univ volume :=
    ((locallyIntegrable_const ((L : ℝ) ^ 2)).mono
      (((measurable_fderiv ℝ (beckerPommerenkeExtension f)).norm).pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun z ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_fderiv_le_of_lipschitz ℝ hLip) 2))
      |>.locallyIntegrableOn Set.univ
  refine ⟨one_le_maximalDilatation hk, ⟨e, fun z ↦ by simp [e, hρ]⟩,
    isACLOn_of_lipschitzWith hLip Set.univ, hloc, ?_, ?_, ?_⟩
  · rw [Measure.restrict_univ]; filter_upwards [hae_ne] with z hz
    rcases lt_or_gt_of_ne hz with hlt | hgt
    · exact ((hf.differentiableAt (isOpen_ball.mem_nhds
        (mem_ball_zero_iff.mpr hlt))).restrictScalars ℝ).congr_of_eventuallyEq
        (beckerPommerenkeExtension_eventuallyEq_of_norm_lt_one f hlt)
    · exact (differentiableAt_beckerPommerenkeExterior hf hgt).congr_of_eventuallyEq
        (beckerPommerenkeExtension_eventuallyEq_of_one_lt_norm f hgt)
  · rw [Measure.restrict_univ]; filter_upwards [hae_ne] with z hz
    rcases lt_or_gt_of_ne hz with hlt | hgt
    · have hg := beckerPommerenkeExtension_eventuallyEq_of_norm_lt_one f hlt
      rw [complexJacobian_apply, hg.planarWirtingerDeriv, hg.planarWirtingerDerivBar,
        ← complexJacobian_apply, complexJacobian_of_differentiableAt
          (hf.differentiableAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hlt)))]
      exact sq_pos_of_pos (norm_pos_iff.mpr (hderiv_ne z (mem_ball_zero_iff.mpr hlt)))
    · have hg := beckerPommerenkeExtension_eventuallyEq_of_one_lt_norm f hgt
      rw [complexJacobian_apply, hg.planarWirtingerDeriv, hg.planarWirtingerDerivBar,
        ← complexJacobian_apply]
      exact (exterior_jacobian_pos_and_beltrami_le hgt hf hderiv_ne hk hbecker).1
  · rw [Measure.restrict_univ]; filter_upwards [hae_ne] with z hz
    rw [beltramiEccentricity_maximalDilatation hk.lt_one]
    rcases lt_or_gt_of_ne hz with hlt | hgt
    · have hg := beckerPommerenkeExtension_eventuallyEq_of_norm_lt_one f hlt
      rw [hg.planarWirtingerDeriv, hg.planarWirtingerDerivBar,
        planarWirtingerDerivBar_of_differentiableAt
          (hf.differentiableAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hlt))), norm_zero]
      exact mul_nonneg hk.nonneg (norm_nonneg _)
    · have hg := beckerPommerenkeExtension_eventuallyEq_of_one_lt_norm f hgt
      rw [hg.planarWirtingerDeriv, hg.planarWirtingerDerivBar]
      exact (exterior_jacobian_pos_and_beltrami_le hgt hf hderiv_ne hk hbecker).2

/-- If `ρ : ℂ ≃ₜ ℂ` realizes `PaperLib.Complex.beckerPommerenkeExtension f` under the hypotheses of
`PaperLib.Complex.isQuasiconformalHomeomorphOn_beckerPommerenkeExtension`, then `ρ` is a global
quasiconformal homeomorphism of `ℂ`. -/
theorem isQuasiconformalHomeomorph_of_beckerPommerenkeExtension {f : ℂ → ℂ} {k : ℝ} {L : ℝ≥0}
    {ρ : ℂ ≃ₜ ℂ} (hρ : ⇑ρ = beckerPommerenkeExtension f)
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hderiv_ne : ∀ w ∈ Metric.ball (0 : ℂ) 1, deriv f w ≠ 0) (hk : IsBeltramiCoeff k)
    (hbecker : ∀ w ∈ Metric.ball (0 : ℂ) 1,
      (1 - ‖w‖ ^ 2) * ‖w * deriv (deriv f) w / deriv f w‖ ≤ k)
    (hLip : LipschitzWith L (beckerPommerenkeExtension f)) :
    IsQuasiconformalHomeomorph ρ :=
  ⟨maximalDilatation k,
    hρ.symm ▸ isQuasiconformalHomeomorphOn_beckerPommerenkeExtension hf hderiv_ne hk hbecker hLip
      ⟨ρ, hρ⟩⟩

end ContinuityAndQuasiconformality

/-! ### Linear-perturbation homeomorphism, univalence, and global quasiconformality -/

section LinearPerturbation

/-- **Linear-perturbation bi-Lipschitz homeomorphism criterion.** If `c ≠ 0` and
`z ↦ F z - c * z` is `L`-Lipschitz with `L < ‖c‖`, then `F` is realized by a bi-Lipschitz
homeomorphism `e : ℂ ≃ₜ ℂ` with `e` `(‖c‖ + L)`-Lipschitz and `e.symm` `(‖c‖ - L)⁻¹`-Lipschitz. -/
theorem exists_homeomorph_of_sub_mul_lipschitz {F : ℂ → ℂ} {c : ℂ} {L : ℝ≥0}
    (hc : c ≠ 0) (hL : (L : ℝ) < ‖c‖) (hLip : LipschitzWith L (fun z : ℂ ↦ F z - c * z)) :
    ∃ e : ℂ ≃ₜ ℂ, ⇑e = F ∧ LipschitzWith (‖c‖₊ + L) e ∧
      LipschitzWith (Real.toNNReal (‖c‖ - L)⁻¹) e.symm := by
  let g : ℂ → ℂ := fun z ↦ F z - c * z
  have hg_dist : ∀ z₁ z₂ : ℂ, ‖g z₁ - g z₂‖ ≤ (L : ℝ) * ‖z₁ - z₂‖ := fun z₁ z₂ ↦ by
    simpa [dist_eq_norm] using hLip.dist_le_mul z₁ z₂
  have hF_lip : LipschitzWith (‖c‖₊ + L) F := LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ by
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_add, coe_nnNorm,
      show F z₁ - F z₂ = c * (z₁ - z₂) + (g z₁ - g z₂) by simp [g]; ring]
    linarith [norm_add_le (c * (z₁ - z₂)) (g z₁ - g z₂), norm_mul c (z₁ - z₂), hg_dist z₁ z₂]
  have hF_lower : ∀ z₁ z₂ : ℂ, (‖c‖ - (L : ℝ)) * ‖z₁ - z₂‖ ≤ ‖F z₁ - F z₂‖ := fun z₁ z₂ ↦ by
    have htri : ‖c‖ * ‖z₁ - z₂‖ ≤ ‖F z₁ - F z₂‖ + ‖g z₁ - g z₂‖ := by
      rw [← norm_mul, show c * (z₁ - z₂) = (F z₁ - F z₂) - (g z₁ - g z₂) by simp [g]; ring]
      exact norm_sub_le _ _
    linarith [hg_dist z₁ z₂]
  have hsub_pos : 0 < ‖c‖ - (L : ℝ) := sub_pos.mpr hL
  have hF_inj : Function.Injective F := fun z₁ z₂ heq ↦
    sub_eq_zero.mp (norm_le_zero_iff.mp
      (nonpos_of_mul_nonpos_right (by simpa [heq] using hF_lower z₁ z₂) hsub_pos))
  have hF_surj : Function.Surjective F := fun w ↦ by
    let T : ℂ → ℂ := fun z ↦ c⁻¹ * (w - g z)
    have hq_lt : L / ‖c‖₊ < 1 := by
      rw [← NNReal.coe_lt_coe, NNReal.coe_div, NNReal.coe_one, coe_nnNorm]
      exact (div_lt_one (norm_pos_iff.mpr hc)).mpr hL
    have hT_con : ContractingWith (L / ‖c‖₊) T :=
      ⟨hq_lt, LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ by
        rw [dist_eq_norm, dist_eq_norm, NNReal.coe_div, coe_nnNorm,
          show T z₁ - T z₂ = c⁻¹ * (g z₂ - g z₁) by simp [T]; ring,
          norm_mul, norm_inv, norm_sub_rev, div_eq_inv_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_left (hg_dist z₁ z₂) (inv_nonneg.mpr (norm_nonneg c))⟩
    obtain ⟨z, hz, _, _⟩ := hT_con.exists_fixedPoint 0 (edist_ne_top _ _)
    have hmul : w - g z = c * z := by
      calc w - g z = c * (c⁻¹ * (w - g z)) := by rw [← mul_assoc, mul_inv_cancel₀ hc, one_mul]
        _ = c * z := by rw [show c⁻¹ * (w - g z) = z from hz]
    exact ⟨z, by simp only [g] at hmul; linear_combination -hmul⟩
  let eqv : ℂ ≃ ℂ := Equiv.ofBijective F ⟨hF_inj, hF_surj⟩
  have hinv_lip : LipschitzWith (Real.toNNReal (‖c‖ - (L : ℝ))⁻¹) eqv.symm :=
    LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ by
      rw [Real.coe_toNNReal _ (inv_nonneg.mpr hsub_pos.le), dist_eq_norm, dist_eq_norm,
        inv_mul_eq_div, le_div_iff₀' hsub_pos]
      have hlow := hF_lower (eqv.symm w₁) (eqv.symm w₂)
      rwa [show F (eqv.symm w₁) = w₁ from eqv.apply_symm_apply w₁,
        show F (eqv.symm w₂) = w₂ from eqv.apply_symm_apply w₂] at hlow
  exact ⟨⟨eqv, hF_lip.continuous, hinv_lip.continuous⟩, rfl, hF_lip, hinv_lip⟩

private lemma norm_sub_le_of_continuousOn_Icc_of_norm_deriv_le_Ioo {φ : ℝ → ℂ} {a b C : ℝ}
    (hab : a ≤ b) (hcont : ContinuousOn φ (Icc a b))
    (hdiff : ∀ t ∈ Ioo a b, DifferentiableAt ℝ φ t ∧ ‖deriv φ t‖ ≤ C) :
    ‖φ b - φ a‖ ≤ C * (b - a) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · let δ : ℕ → ℝ := fun n ↦ (b - a) / ((n : ℝ) + 3)
    have hδ : ∀ n : ℕ, 0 < δ n ∧ 2 * δ n ≤ b - a := fun n ↦ by
      have hn : (3 : ℝ) ≤ (n : ℝ) + 3 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      exact ⟨div_pos (sub_pos.mpr hlt) (by linarith [hn]), by
        rw [← mul_div_assoc, div_le_iff₀ (by linarith [hn])]; nlinarith [hn]⟩
    have hstep : ∀ n : ℕ, ‖φ (b - δ n) - φ (a + δ n)‖ ≤ C * ((b - δ n) - (a + δ n)) := fun n ↦ by
      obtain ⟨hp, hle⟩ := hδ n
      have hsub : Icc (a + δ n) (b - δ n) ⊆ Ioo a b := fun t ht ↦
        ⟨by linarith [ht.1], by linarith [ht.2]⟩
      exact norm_image_sub_le_of_norm_deriv_le_segment
        (fun t ht ↦ (hdiff t (hsub ht)).1.differentiableWithinAt)
        (fun t ht ↦ by
          have hm := hsub (Ico_subset_Icc_self ht)
          rw [(hdiff t hm).1.hasDerivAt.hasDerivWithinAt.derivWithin
            (uniqueDiffOn_Icc (lt_of_le_of_lt ht.1 ht.2) t (Ico_subset_Icc_self ht))]
          exact (hdiff t hm).2) (b - δ n) (right_mem_Icc.mpr (by linarith))
    have hδ_t : Tendsto δ atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hu_t : Tendsto (fun n ↦ a + δ n) atTop (𝓝[Icc a b] a) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by simpa using tendsto_const_nhds.add hδ_t)
        (Eventually.of_forall fun n ↦ ⟨by linarith [(hδ n).1], by linarith [(hδ n).1, (hδ n).2]⟩)
    have hv_t : Tendsto (fun n ↦ b - δ n) atTop (𝓝[Icc a b] b) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by simpa using tendsto_const_nhds.sub hδ_t)
        (Eventually.of_forall fun n ↦ ⟨by linarith [(hδ n).1, (hδ n).2], by linarith [(hδ n).1]⟩)
    exact le_of_tendsto_of_tendsto
      (((hcont b (right_mem_Icc.mpr hab)).tendsto.comp hv_t).sub
        ((hcont a (left_mem_Icc.mpr hab)).tendsto.comp hu_t)).norm
      (tendsto_const_nhds.mul ((tendsto_nhds_of_tendsto_nhdsWithin hv_t).sub
        (tendsto_nhds_of_tendsto_nhdsWithin hu_t))) (Eventually.of_forall hstep)

private lemma norm_sub_le_of_continuous_except_two {φ : ℝ → ℂ} {p q C : ℝ} (hpq : p ≤ q)
    (hcont : Continuous φ)
    (hdiff : ∀ t : ℝ, t ≠ p → t ≠ q → DifferentiableAt ℝ φ t ∧ ‖deriv φ t‖ ≤ C) :
    ‖φ 1 - φ 0‖ ≤ C := by
  let t₁ := max 0 (min 1 p); let t₂ := max 0 (min 1 q)
  have ht01 : 0 ≤ t₁ := le_max_left _ _
  have ht12 : t₁ ≤ t₂ := max_le_max_left 0 (min_le_min_left 1 hpq)
  have ht21 : t₂ ≤ 1 := max_le zero_le_one (min_le_left _ _)
  have h1 : ‖φ t₁ - φ 0‖ ≤ C * (t₁ - 0) :=
    norm_sub_le_of_continuousOn_Icc_of_norm_deriv_le_Ioo ht01 hcont.continuousOn fun t ht ↦ by
      simp only [t₁, mem_Ioo, lt_max_iff, lt_min_iff] at ht
      rcases ht.2 with h0 | ⟨_, hp⟩
      · exfalso; linarith
      · exact hdiff t (by linarith) (by linarith)
  have h2 : ‖φ t₂ - φ t₁‖ ≤ C * (t₂ - t₁) :=
    norm_sub_le_of_continuousOn_Icc_of_norm_deriv_le_Ioo ht12 hcont.continuousOn fun t ht ↦ by
      simp only [t₁, t₂, mem_Ioo, max_lt_iff, min_lt_iff, lt_max_iff, lt_min_iff] at ht
      rcases ht.1.2 with h1 | hp
      · exfalso; rcases ht.2 with h0 | ⟨h2, _⟩ <;> linarith
      · rcases ht.2 with h0 | ⟨_, hq⟩
        · exfalso; linarith
        · exact hdiff t (by linarith) (by linarith)
  have h3 : ‖φ 1 - φ t₂‖ ≤ C * (1 - t₂) :=
    norm_sub_le_of_continuousOn_Icc_of_norm_deriv_le_Ioo ht21 hcont.continuousOn fun t ht ↦ by
      simp only [t₂, mem_Ioo, max_lt_iff, min_lt_iff] at ht
      rcases ht.1.2 with h1 | hq
      · exfalso; linarith
      · exact hdiff t (by linarith) (by linarith)
  rw [show φ 1 - φ 0 = (φ 1 - φ t₂) + (φ t₂ - φ t₁) + (φ t₁ - φ 0) by ring]
  linarith [norm_add_le ((φ 1 - φ t₂) + (φ t₂ - φ t₁)) (φ t₁ - φ 0),
    norm_add_le (φ 1 - φ t₂) (φ t₂ - φ t₁)]

/-- **Global Lipschitz perturbation bound for `PaperLib.Complex.beckerPommerenkeExtension`.** If `f`
is continuous on `Metric.closedBall 0 1` and holomorphic on `Metric.ball 0 1` with
`‖deriv f w - c‖ ≤ ε₁` and `(1 - ‖w‖^2) * ‖w * deriv (deriv f) w‖ ≤ ε₂` on `Metric.ball 0 1`,
then `z ↦ beckerPommerenkeExtension f z - c * z` is `(ε₁ + ε₂)`-Lipschitz on all of `ℂ`. -/
theorem lipschitz_beckerPommerenkeExtension_sub_mul {f : ℂ → ℂ} {c : ℂ} {ε₁ ε₂ : ℝ}
    (hf_cont : ContinuousOn f (Metric.closedBall 0 1))
    (hf_diff : DifferentiableOn ℂ f (Metric.ball 0 1)) (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂)
    (hd1 : ∀ w ∈ Metric.ball (0 : ℂ) 1, ‖deriv f w - c‖ ≤ ε₁)
    (hd2 : ∀ w ∈ Metric.ball (0 : ℂ) 1, (1 - ‖w‖ ^ 2) * ‖w * deriv (deriv f) w‖ ≤ ε₂) :
    LipschitzWith (Real.toNNReal (ε₁ + ε₂))
      (fun z : ℂ ↦ beckerPommerenkeExtension f z - c * z) := by
  let g : ℂ → ℂ := fun w ↦ f w - c * w
  let G : ℂ → ℂ := fun z ↦ beckerPommerenkeExtension f z - c * z
  have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 1) :=
    hf_diff.sub ((differentiableOn_const c).mul differentiableOn_id)
  have hG_eq : G = beckerPommerenkeExtension g :=
    funext fun z ↦ (beckerPommerenkeExtension_sub_mul hf_diff c z).symm
  have hG_cont : Continuous G :=
    (continuous_beckerPommerenkeExtension hf_cont hf_diff ⟨‖c‖ + ε₁, fun w hw ↦ by
      rw [show deriv f w = (deriv f w - c) + c by ring]
      linarith [norm_add_le (deriv f w - c) c, hd1 w hw]⟩).sub
      (continuous_const.mul continuous_id)
  have hdg : ∀ w ∈ Metric.ball (0 : ℂ) 1, deriv g w = deriv f w - c := fun w hw ↦
    ((hf_diff.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt.sub
      (by simpa using (hasDerivAt_id w).const_mul c)).deriv
  have hddg : ∀ w ∈ Metric.ball (0 : ℂ) 1, deriv (deriv g) w = deriv (deriv f) w := fun w hw ↦ by
    rw [(Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hw) hdg).deriv_eq, deriv_sub_const]
  have hG_fderiv : ∀ z : ℂ, ‖z‖ ≠ 1 → DifferentiableAt ℝ G z ∧ ‖fderiv ℝ G z‖ ≤ ε₁ + ε₂ := by
    intro z hz
    rcases lt_or_gt_of_ne hz with hlt | hgt
    · have hg0 : G =ᶠ[𝓝 z] g := hG_eq ▸ beckerPommerenkeExtension_eventuallyEq_of_norm_lt_one g hlt
      have hdg_z := hg_diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hlt))
      refine ⟨(hdg_z.restrictScalars ℝ).congr_of_eventuallyEq hg0, ?_⟩
      rw [hg0.fderiv_eq]
      refine ContinuousLinearMap.opNorm_le_bound _ (add_nonneg hε₁ hε₂) fun v ↦ ?_
      rw [fderiv_apply_eq_planarWirtingerDeriv_add_planarWirtingerDerivBar,
        planarWirtingerDeriv_of_differentiableAt hdg_z,
        planarWirtingerDerivBar_of_differentiableAt hdg_z, zero_mul, add_zero, norm_mul,
        hdg z (mem_ball_zero_iff.mpr hlt)]
      exact mul_le_mul_of_nonneg_right ((hd1 z (mem_ball_zero_iff.mpr hlt)).trans (by linarith))
        (norm_nonneg v)
    · have hg0 : G =ᶠ[𝓝 z] beckerPommerenkeExterior g :=
        hG_eq ▸ beckerPommerenkeExtension_eventuallyEq_of_one_lt_norm g hgt
      have hw := inv_conj_mem_ball_of_one_lt_norm hgt
      refine ⟨(differentiableAt_beckerPommerenkeExterior hg_diff hgt).congr_of_eventuallyEq hg0, ?_⟩
      rw [hg0.fderiv_eq]
      refine ContinuousLinearMap.opNorm_le_bound _ (add_nonneg hε₁ hε₂) fun v ↦ ?_
      rw [fderiv_apply_eq_planarWirtingerDeriv_add_planarWirtingerDerivBar,
        planarWirtingerDeriv_beckerPommerenkeExterior hg_diff hgt, hdg _ hw]
      have htri := norm_add_le ((deriv f (conj z)⁻¹ - c) * v)
        (planarWirtingerDerivBar (beckerPommerenkeExterior g) z * conj v)
      rw [norm_mul, norm_mul, norm_conj,
        norm_planarWirtingerDerivBar_beckerPommerenkeExterior hg_diff hgt, hddg _ hw] at htri
      nlinarith [hd1 _ hw, hd2 _ hw, norm_nonneg v]
  refine LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_
  rw [Real.coe_toNNReal _ (add_nonneg hε₁ hε₂), dist_eq_norm, dist_eq_norm]
  by_cases heq : z₁ = z₂
  · simp [heq]
  · let d : ℂ := z₂ - z₁
    have hd_pos : 0 < ‖d‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm heq))
    let γ : ℝ → ℂ := fun t ↦ z₁ + (t : ℂ) * d
    let t₀ : ℝ := -(z₁.re * d.re + z₁.im * d.im) / ‖d‖ ^ 2
    let r₀ : ℝ := ‖γ t₀‖ ^ 2
    let s : ℝ := Real.sqrt (max 0 ((1 - r₀) / ‖d‖ ^ 2))
    have hquad : ∀ t : ℝ, ‖γ t‖ ^ 2 = ‖d‖ ^ 2 * (t - t₀) ^ 2 + r₀ := fun t ↦ by
      have hd2_ne : d.re ^ 2 + d.im ^ 2 ≠ 0 := by
        have := (sq_pos_of_pos hd_pos).ne'
        rw [← normSq_eq_norm_sq, normSq_apply] at this; convert this using 1; ring
      simp only [← normSq_eq_norm_sq, normSq_apply, r₀, γ, t₀, add_re, add_im, mul_re, mul_im,
        ofReal_re, ofReal_im, zero_mul, sub_zero, add_zero]
      field_simp [show d.re * d.re + d.im * d.im ≠ 0 by convert hd2_ne using 1; ring]; ring
    have hne_one : ∀ t : ℝ, t ≠ t₀ - s → t ≠ t₀ + s → ‖γ t‖ ≠ 1 := fun t h1 h2 hnorm ↦ by
      have hdiv : (t - t₀) ^ 2 = (1 - r₀) / ‖d‖ ^ 2 := by
        rw [eq_div_iff (sq_pos_of_pos hd_pos).ne']
        have := hquad t; rw [hnorm, one_pow] at this; linarith
      have hnn : 0 ≤ (1 - r₀) / ‖d‖ ^ 2 := hdiv ▸ sq_nonneg (t - t₀)
      have hs2 : s ^ 2 = (1 - r₀) / ‖d‖ ^ 2 := by simp only [s, max_eq_right hnn, Real.sq_sqrt hnn]
      rcases mul_eq_zero.mp (show (t - (t₀ - s)) * (t - (t₀ + s)) = 0 by
        linear_combination hdiv - hs2) with ha | hb
      · exact h1 (sub_eq_zero.mp ha)
      · exact h2 (sub_eq_zero.mp hb)
    have hbound := norm_sub_le_of_continuous_except_two (φ := fun t ↦ G (γ t))
      (p := t₀ - s) (q := t₀ + s) (C := (ε₁ + ε₂) * ‖d‖)
      (by linarith [Real.sqrt_nonneg (max 0 ((1 - r₀) / ‖d‖ ^ 2))])
      (hG_cont.comp (continuous_const.add (continuous_ofReal.mul continuous_const)))
      fun t h1 h2 ↦ by
        obtain ⟨hGd, hGnorm⟩ := hG_fderiv (γ t) (hne_one t h1 h2)
        have hhd : HasDerivAt (fun s : ℝ ↦ G (γ s)) (fderiv ℝ G (γ t) d) t :=
          hGd.hasFDerivAt.comp_hasDerivAt t
            (by simpa [γ] using ((hasDerivAt_id t).ofReal_comp.mul_const d).const_add z₁)
        exact ⟨hhd.differentiableAt, by
          rw [hhd.deriv]
          exact (ContinuousLinearMap.le_opNorm _ d).trans
            (mul_le_mul_of_nonneg_right hGnorm (norm_nonneg d))⟩
    simpa [G, γ, d, norm_sub_rev] using hbound

/-- **Open-disc univalence from a derivative ball bound.** If `‖deriv f w - c‖ < ‖c‖` for all
`w ∈ Metric.ball (0 : ℂ) 1`, then `f` is injective on `Metric.ball (0 : ℂ) 1`. -/
theorem injOn_ball_of_norm_deriv_sub_lt {f : ℂ → ℂ} {c : ℂ}
    (hd : ∀ w ∈ Metric.ball (0 : ℂ) 1, ‖deriv f w - c‖ < ‖c‖) :
    Set.InjOn f (Metric.ball 0 1) := by
  refine (convex_ball (0 : ℂ) 1).injOn_of_re_mul_deriv_pos (conj c) fun w hw ↦ ?_
  have hsq : ‖deriv f w - c‖ ^ 2 < ‖c‖ ^ 2 := by nlinarith [hd w hw, norm_nonneg (deriv f w - c)]
  have hexp : ‖deriv f w - c‖ ^ 2 = ‖deriv f w‖ ^ 2 - 2 * (conj c * deriv f w).re + ‖c‖ ^ 2 := by
    simp only [← normSq_eq_norm_sq, normSq_apply, sub_re, sub_im, mul_re, conj_re, conj_im]; ring
  rw [hexp] at hsq
  simpa using (by nlinarith [sq_nonneg ‖deriv f w‖] : 0 < (conj c * deriv f w).re)

/-- Every function in `Complex.IsNormalizedAnalytic` satisfying `‖deriv f w - c‖ < ‖c‖` on
`Metric.ball (0 : ℂ) 1` belongs to the schlicht class `Complex.IsSchlicht`. -/
theorem IsNormalizedAnalytic.isSchlicht_of_norm_deriv_sub_lt {f : ℂ → ℂ} {c : ℂ}
    (hf : IsNormalizedAnalytic f) (hd : ∀ w ∈ Metric.ball (0 : ℂ) 1, ‖deriv f w - c‖ < ‖c‖) :
    IsSchlicht f :=
  isSchlicht_iff_isNormalizedAnalytic_and_injOn.mpr ⟨hf, injOn_ball_of_norm_deriv_sub_lt hd⟩

/-- **Closed-disc univalence from a uniform derivative ball bound.** If `f` is continuous on
`Metric.closedBall 0 1`, holomorphic on `Metric.ball 0 1`, and satisfies `‖deriv f w - c‖ ≤ ε` on
`Metric.ball 0 1` with `ε < ‖c‖`, then `f` is injective on `Metric.closedBall 0 1`. -/
theorem injOn_closedBall_of_norm_deriv_sub_le {f : ℂ → ℂ} {c : ℂ} {ε : ℝ}
    (hf_cont : ContinuousOn f (Metric.closedBall 0 1))
    (hf_diff : DifferentiableOn ℂ f (Metric.ball 0 1)) (hε_lt : ε < ‖c‖)
    (hd : ∀ w ∈ Metric.ball (0 : ℂ) 1, ‖deriv f w - c‖ ≤ ε) :
    Set.InjOn f (Metric.closedBall 0 1) := by
  intro z₁ hz₁ z₂ hz₂ hfz
  by_contra hne
  let d : ℂ := z₂ - z₁
  have hd_pos : 0 < ‖d‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hne))
  let γ : ℝ → ℂ := fun t ↦ z₁ + (t : ℂ) * d
  let φ : ℝ → ℂ := fun t ↦ f (γ t) - c * γ t
  have hγ_closed : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ Metric.closedBall (0 : ℂ) 1 := fun t ht ↦ by
    rw [show γ t = (1 - t) • z₁ + t • z₂ by
      simp only [γ, d, _root_.Complex.real_smul, ofReal_sub, ofReal_one]; ring]
    exact (convex_closedBall (0 : ℂ) 1) hz₁ hz₂ (sub_nonneg.mpr ht.2) ht.1 (by ring)
  have hγ_open : ∀ t ∈ Ioo (0 : ℝ) 1, γ t ∈ Metric.ball (0 : ℂ) 1 := fun t ht ↦ by
    rw [mem_ball_zero_iff]
    have h1 : ‖z₁‖ ^ 2 ≤ 1 := by nlinarith [mem_closedBall_zero_iff.mp hz₁, norm_nonneg z₁]
    have h2 : ‖z₂‖ ^ 2 ≤ 1 := by nlinarith [mem_closedBall_zero_iff.mp hz₂, norm_nonneg z₂]
    have hsq_id : ‖γ t‖ ^ 2 = (1 - t) * ‖z₁‖ ^ 2 + t * ‖z₂‖ ^ 2 - t * (1 - t) * ‖d‖ ^ 2 := by
      simp only [← normSq_eq_norm_sq, normSq_apply, γ, d, add_re, add_im, mul_re, mul_im,
        sub_re, sub_im, ofReal_re, ofReal_im, zero_mul, sub_zero, add_zero]; ring
    have ht1 : 0 < t * (1 - t) * ‖d‖ ^ 2 :=
      mul_pos (mul_pos ht.1 (sub_pos.mpr ht.2)) (sq_pos_of_pos hd_pos)
    nlinarith [ht.1.le, (sub_pos.mpr ht.2).le, norm_nonneg (γ t)]
  have hγ_cont : Continuous γ := continuous_const.add (continuous_ofReal.mul continuous_const)
  have hbd := norm_sub_le_of_continuousOn_Icc_of_norm_deriv_le_Ioo (φ := φ) (C := ε * ‖d‖)
    zero_le_one
    ((hf_cont.comp hγ_cont.continuousOn hγ_closed).sub (continuous_const.mul hγ_cont).continuousOn)
    fun t ht ↦ by
      have hγ_d : HasDerivAt γ d t := by
        simpa [γ] using ((hasDerivAt_id t).ofReal_comp.mul_const d).const_add z₁
      have hhd : HasDerivAt φ ((deriv f (γ t) - c) * d) t :=
        (((hf_diff.differentiableAt (isOpen_ball.mem_nhds (hγ_open t ht))).hasDerivAt.scomp t
          hγ_d).sub (hγ_d.const_mul c)).congr_deriv (by rw [smul_eq_mul]; ring)
      exact ⟨hhd.differentiableAt, by
        rw [hhd.deriv, norm_mul]
        exact mul_le_mul_of_nonneg_right (hd _ (hγ_open t ht)) (norm_nonneg d)⟩
  rw [show φ 1 - φ 0 = -(c * d) by simp [φ, γ, d, hfz]; ring,
    norm_neg, norm_mul, sub_zero, mul_one] at hbd
  nlinarith

/-- **Global bi-Lipschitz homeomorphism criterion for
`PaperLib.Complex.beckerPommerenkeExtension`.** Under `‖deriv f w - c‖ ≤ ε₁`,
`(1 - ‖w‖^2) * ‖w * deriv (deriv f) w‖ ≤ ε₂` on `Metric.ball 0 1`, and `ε₁ + ε₂ < ‖c‖`, there
exists a global homeomorphism `ρ : ℂ ≃ₜ ℂ` with `⇑ρ = beckerPommerenkeExtension f`. -/
theorem exists_homeomorph_beckerPommerenkeExtension_of_deriv_close {f : ℂ → ℂ} {c : ℂ}
    {ε₁ ε₂ : ℝ} (hf_cont : ContinuousOn f (Metric.closedBall 0 1))
    (hf_diff : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂) (hsum : ε₁ + ε₂ < ‖c‖)
    (hd1 : ∀ w ∈ Metric.ball (0 : ℂ) 1, ‖deriv f w - c‖ ≤ ε₁)
    (hd2 : ∀ w ∈ Metric.ball (0 : ℂ) 1, (1 - ‖w‖ ^ 2) * ‖w * deriv (deriv f) w‖ ≤ ε₂) :
    ∃ ρ : ℂ ≃ₜ ℂ, ⇑ρ = beckerPommerenkeExtension f := by
  obtain ⟨ρ, hρ, _, _⟩ := exists_homeomorph_of_sub_mul_lipschitz (norm_pos_iff.mp (by linarith))
    (by rwa [Real.coe_toNNReal _ (add_nonneg hε₁ hε₂)])
    (lipschitz_beckerPommerenkeExtension_sub_mul hf_cont hf_diff hε₁ hε₂ hd1 hd2)
  exact ⟨ρ, hρ⟩

/-- **Global `K`-quasiconformal extension under close derivatives.** If `f` is continuous on
`Metric.closedBall 0 1` and holomorphic on `Metric.ball 0 1` with `‖deriv f w - c‖ ≤ ε₁`,
`(1 - ‖w‖^2) * ‖w * deriv (deriv f) w‖ ≤ ε₂`, and `ε₁ + ε₂ < ‖c‖`, then
`beckerPommerenkeExtension f` is an analytic `maximalDilatation (ε₂ / (‖c‖ - ε₁))`-quasiconformal
homeomorphism of `ℂ`. -/
theorem isQuasiconformalHomeomorphOn_beckerPommerenkeExtension_of_deriv_close {f : ℂ → ℂ} {c : ℂ}
    {ε₁ ε₂ : ℝ} (hf_cont : ContinuousOn f (Metric.closedBall 0 1))
    (hf_diff : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂) (hsum : ε₁ + ε₂ < ‖c‖)
    (hd1 : ∀ w ∈ Metric.ball (0 : ℂ) 1, ‖deriv f w - c‖ ≤ ε₁)
    (hd2 : ∀ w ∈ Metric.ball (0 : ℂ) 1, (1 - ‖w‖ ^ 2) * ‖w * deriv (deriv f) w‖ ≤ ε₂) :
    IsQuasiconformalHomeomorphOn (maximalDilatation (ε₂ / (‖c‖ - ε₁)))
      (beckerPommerenkeExtension f) Set.univ Set.univ := by
  have hgap : 0 < ‖c‖ - ε₁ := by linarith
  have hk : IsBeltramiCoeff (ε₂ / (‖c‖ - ε₁)) :=
    ⟨div_nonneg hε₂ hgap.le, (div_lt_one hgap).mpr (by linarith)⟩
  have hlb : ∀ w ∈ Metric.ball (0 : ℂ) 1, ‖c‖ - ε₁ ≤ ‖deriv f w‖ := fun w hw ↦ by
    have htri := norm_sub_le (deriv f w) (deriv f w - c)
    rw [sub_sub_cancel] at htri; linarith [hd1 w hw]
  have hbecker : ∀ w ∈ Metric.ball (0 : ℂ) 1,
      (1 - ‖w‖ ^ 2) * ‖w * deriv (deriv f) w / deriv f w‖ ≤ ε₂ / (‖c‖ - ε₁) := fun w hw ↦ by
    rw [norm_div, div_eq_mul_inv, ← mul_assoc, div_eq_mul_inv]
    exact (mul_le_mul_of_nonneg_right (hd2 w hw) (inv_nonneg.mpr (norm_nonneg _))).trans
      (mul_le_mul_of_nonneg_left (inv_anti₀ hgap (hlb w hw)) hε₂)
  obtain ⟨ρ, hρ, hLip_ρ, _⟩ := exists_homeomorph_of_sub_mul_lipschitz
    (norm_pos_iff.mp (by linarith)) (by rwa [Real.coe_toNNReal _ (add_nonneg hε₁ hε₂)])
    (lipschitz_beckerPommerenkeExtension_sub_mul hf_cont hf_diff hε₁ hε₂ hd1 hd2)
  exact isQuasiconformalHomeomorphOn_beckerPommerenkeExtension hf_diff
    (fun w hw ↦ norm_pos_iff.mp (hgap.trans_le (hlb w hw))) hk hbecker (hρ ▸ hLip_ρ) ⟨ρ, hρ⟩

end LinearPerturbation

/-! ### Positive and negative witnesses -/

section Witnesses

/-- Positive witness: `PaperLib.Complex.beckerPommerenkeExtension id` is a `1`-quasiconformal
homeomorphism of `ℂ`. -/
theorem isQuasiconformalHomeomorphOn_beckerPommerenkeExtension_id :
    IsQuasiconformalHomeomorphOn 1 (beckerPommerenkeExtension id) Set.univ Set.univ := by
  rw [show beckerPommerenkeExtension id = fun z : ℂ ↦ z from funext beckerPommerenkeExtension_id]
  exact isQuasiconformalHomeomorphOn_id le_rfl Set.univ

private lemma hasDerivAt_quad (a w : ℂ) :
    HasDerivAt (fun z : ℂ ↦ z + a * z ^ 2) (1 + 2 * a * w) w :=
  ((hasDerivAt_id w).fun_add ((hasDerivAt_pow 2 w).const_mul a)).congr_deriv (by ring)

/-- Positive nontrivial witness: for `f(z) = z + (1 / 4) z^2`,
`PaperLib.Complex.beckerPommerenkeExtension f` is a global `3`-quasiconformal homeomorphism of `ℂ`.
-/
theorem isQuasiconformalHomeomorphOn_beckerPommerenkeExtension_quad :
    IsQuasiconformalHomeomorphOn 3
      (beckerPommerenkeExtension (fun z : ℂ ↦ z + (1 / 4 : ℂ) * z ^ 2)) Set.univ Set.univ := by
  let f : ℂ → ℂ := fun z ↦ z + (1 / 4 : ℂ) * z ^ 2
  have hf_diff : Differentiable ℂ f := fun w ↦ (hasDerivAt_quad (1 / 4 : ℂ) w).differentiableAt
  have hd_eq : ∀ w : ℂ, deriv f w = 1 + (1 / 2 : ℂ) * w := fun w ↦ by
    rw [(hasDerivAt_quad (1 / 4 : ℂ) w).deriv]; ring
  have hdd_eq : ∀ w : ℂ, deriv (deriv f) w = (1 / 2 : ℂ) := fun w ↦ by
    rw [show deriv f = fun u ↦ 1 + (1 / 2 : ℂ) * u from funext hd_eq]
    have h : HasDerivAt (fun u : ℂ ↦ 1 + (1 / 2 : ℂ) * u) ((1 / 2 : ℂ) * 1) w :=
      ((hasDerivAt_id w).const_mul (1 / 2 : ℂ)).const_add 1
    rw [h.deriv, mul_one]
  have hd1 : ∀ w ∈ Metric.ball (0 : ℂ) 1, ‖deriv f w - 1‖ ≤ (1 / 2 : ℝ) := fun w hw ↦ by
    rw [hd_eq w, add_sub_cancel_left, norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
    linarith [mem_ball_zero_iff.mp hw]
  have hd2 : ∀ w ∈ Metric.ball (0 : ℂ) 1,
      (1 - ‖w‖ ^ 2) * ‖w * deriv (deriv f) w‖ ≤ (1 / 4 : ℝ) := fun w hw ↦ by
    rw [hdd_eq w, norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
    have hr1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
    have hprod : ‖w‖ * (1 - ‖w‖) ≤ 1 / 4 := by nlinarith [sq_nonneg (‖w‖ - 1 / 2)]
    nlinarith [norm_nonneg w, show (1 - ‖w‖ ^ 2) * ‖w‖ = (‖w‖ * (1 - ‖w‖)) * (1 + ‖w‖) by ring]
  have hqc := isQuasiconformalHomeomorphOn_beckerPommerenkeExtension_of_deriv_close
    (c := (1 : ℂ)) (ε₁ := 1 / 2) (ε₂ := 1 / 4)
    hf_diff.continuous.continuousOn hf_diff.differentiableOn
    (by norm_num) (by norm_num) (by norm_num) hd1 hd2
  rwa [show maximalDilatation ((1 / 4 : ℝ) / (‖(1 : ℂ)‖ - 1 / 2)) = 3 by
    rw [maximalDilatation_def, norm_one]; norm_num] at hqc

/-- Negative sharpness witness: the univalent map `f(z) = z + (1 / 2) z^2` has nowhere-vanishing
derivative on `Metric.ball 0 1`, yet its Becker functional exceeds `1` near `-1`, forcing strictly
negative Jacobian on a nonempty open ball in the exterior; consequently
`PaperLib.Complex.beckerPommerenkeExtension f` fails `IsQuasiconformalHomeomorphOn K _ Set.univ Ω'`
for every `K : ℝ` and `Ω' : Set ℂ`. -/
theorem not_isQuasiconformalHomeomorphOn_beckerPommerenkeExtension_half_sq (K : ℝ) (Ω' : Set ℂ) :
    ¬ IsQuasiconformalHomeomorphOn K
      (beckerPommerenkeExtension (fun z : ℂ ↦ z + (1 / 2 : ℂ) * z ^ 2)) Set.univ Ω' := by
  let f : ℂ → ℂ := fun z ↦ z + (1 / 2 : ℂ) * z ^ 2
  intro hqc
  have hf_diff : DifferentiableOn ℂ f (Metric.ball 0 1) :=
    fun w _ ↦ (hasDerivAt_quad (1 / 2 : ℂ) w).differentiableAt.differentiableWithinAt
  have hd_eq : ∀ w : ℂ, deriv f w = 1 + w := fun w ↦ by
    rw [(hasDerivAt_quad (1 / 2 : ℂ) w).deriv]; ring
  have hdd_eq : ∀ w : ℂ, deriv (deriv f) w = 1 := fun w ↦ by
    rw [show deriv f = fun u ↦ 1 + u from funext hd_eq]
    exact ((hasDerivAt_id w).const_add (1 : ℂ)).deriv
  let z₀ : ℂ := (-4 / 3 : ℂ)
  have hz₀_gt : 1 < ‖z₀‖ := by
    rw [show z₀ = ((-4 / 3 : ℝ) : ℂ) by norm_num [z₀], _root_.Complex.norm_real, Real.norm_eq_abs]
    norm_num
  have hinv_z₀ : (conj z₀)⁻¹ = (-3 / 4 : ℂ) := by
    rw [show conj z₀ = (-4 / 3 : ℂ) by
      rw [show z₀ = ((-4 / 3 : ℝ) : ℂ) by norm_num [z₀], conj_ofReal]; norm_num]
    norm_num
  have hJ_neg : complexJacobian (beckerPommerenkeExterior f) z₀ < 0 := by
    rw [complexJacobian_beckerPommerenkeExterior hf_diff hz₀_gt (by rw [hd_eq, hinv_z₀]; norm_num),
      hd_eq, hdd_eq, hinv_z₀, show (1 : ℂ) + (-3 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) by norm_num,
      show (-3 / 4 : ℂ) * 1 / ((1 / 4 : ℝ) : ℂ) = ((-3 : ℝ) : ℂ) by norm_num,
      show (-3 / 4 : ℂ) = ((-3 / 4 : ℝ) : ℂ) by norm_num]
    simp only [_root_.Complex.norm_real, Real.norm_eq_abs]; norm_num
  have hfd := (contDiffAt_beckerPommerenkeExterior hf_diff hz₀_gt 1).continuousAt_fderiv one_ne_zero
  have hJ_cont : ContinuousAt (complexJacobian (beckerPommerenkeExterior f)) z₀ := by
    rw [complexJacobian_def, show planarWirtingerDeriv (beckerPommerenkeExterior f) =
        fun z ↦ (2 : ℂ)⁻¹ * (fderiv ℝ (beckerPommerenkeExterior f) z 1 -
          I * fderiv ℝ (beckerPommerenkeExterior f) z I) from
      funext (planarWirtingerDeriv_eq_fderiv _),
      show planarWirtingerDerivBar (beckerPommerenkeExterior f) =
        fun z ↦ (2 : ℂ)⁻¹ * (fderiv ℝ (beckerPommerenkeExterior f) z 1 +
          I * fderiv ℝ (beckerPommerenkeExterior f) z I) from
      funext (planarWirtingerDerivBar_eq_fderiv _)]
    exact ((continuousAt_const.mul ((hfd.clm_apply continuousAt_const).sub
      (continuousAt_const.mul (hfd.clm_apply continuousAt_const)))).norm.pow 2).sub
      ((continuousAt_const.mul ((hfd.clm_apply continuousAt_const).add
      (continuousAt_const.mul (hfd.clm_apply continuousAt_const)))).norm.pow 2)
  have hev_neg : ∀ᶠ z in 𝓝 z₀, complexJacobian (beckerPommerenkeExtension f) z < 0 := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hz₀_gt,
      hJ_cont.eventually (Iio_mem_nhds hJ_neg)] with z hz hlt
    have hg := beckerPommerenkeExtension_eventuallyEq_of_one_lt_norm f hz
    rwa [complexJacobian_apply, hg.planarWirtingerDeriv, hg.planarWirtingerDerivBar,
      ← complexJacobian_apply]
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.eventually_nhds_iff.mp hev_neg
  have hJ_pos := hqc.ae_complexJacobian_pos
  rw [Measure.restrict_univ] at hJ_pos
  exact (Metric.measure_ball_pos volume z₀ hr_pos).ne'
    (measure_mono_null (fun z hz ↦ not_lt.mpr (hr_sub (mem_ball.mp hz)).le) (ae_iff.mp hJ_pos))

end Witnesses

end PaperLib.Complex
