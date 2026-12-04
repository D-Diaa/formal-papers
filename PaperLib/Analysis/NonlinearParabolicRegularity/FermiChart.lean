module

public import PaperLib.Analysis.NonlinearParabolicRegularity.CylindricalOperator.Barriers
public import PaperLib.Analysis.NonlinearParabolicRegularity.CylindricalOperator.Domain
public import PaperLib.Analysis.NonlinearParabolicRegularity.CylindricalOperator.Predicates
public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothBoundaryBarrier
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Coordinate Reflections, Householder Isometries, and Local Fermi Boundary Charts

Under standard Lean axioms, geometric foundations for smooth bounded Euclidean domains
`Ω ⊆ EuclideanSpace ℝ (Fin d)` (`0 < d`):

1. **Coordinate reflection and Householder isometries** (`reflectCoord0`, `absCoord0`,
   `householderEquiv`): reflection across the index-`0` hyperplane, its `1`-Lipschitz folding
   map, and an explicit linear isometry sending `e₀` to any unit vector `ν₀` (uniform in `d ≥ 1`).
2. **Product boxes and smooth even cutoffs** (`fermiBox`, `closedFermiBox`, `fermiBoxBump`).
3. **Local Fermi normal charts** (`FermiChart`, `FermiChart.gradient_axialCoord_invFun`,
   `exists_fermiChart`): smooth boundary flattening diffeomorphisms
   `Φ(r, y') = γ(y') + r • ν(y')` on `fermiBox r₀ ρ₀` with exact domain/closure/frontier
   equivalences, Gauss orthogonality (`∇(invFun · 0) = ν` and
   `FermiChart.gradient_axialCoord_invFun`), and block-diagonal uniformly elliptic pushforward
   metric (`a₀₀ = 1`, `a₀ⱼ = aⱼ₀ = 0`) with parameterized ellipticity constants
   `ellipticLower`, `ellipticUpper`.

## Main declarations

* `PaperLib.Analysis.NonlinearParabolicRegularity.reflectCoord0`,
  `PaperLib.Analysis.NonlinearParabolicRegularity.absCoord0`,
  `PaperLib.Analysis.NonlinearParabolicRegularity.householderEquiv`.
* `PaperLib.Analysis.NonlinearParabolicRegularity.fermiBox`,
  `PaperLib.Analysis.NonlinearParabolicRegularity.closedFermiBox`,
  `PaperLib.Analysis.NonlinearParabolicRegularity.fermiBoxBump`.
* `PaperLib.Analysis.NonlinearParabolicRegularity.FermiChart`,
  `PaperLib.Analysis.NonlinearParabolicRegularity.FermiChart.gradient_axialCoord_invFun`,
  `PaperLib.Analysis.NonlinearParabolicRegularity.exists_fermiChart`.
-/

public section

noncomputable section

namespace PaperLib.Analysis.NonlinearParabolicRegularity

open Filter Set Topology TauCeti.PDE
open scoped ContDiff NNReal

/-! ### Coordinate reflection, folding, and Householder isometry -/

section CoordinateGeometry

variable {d : ℕ}

/-- Linear isometry of `ℝᵈ` (`0 < d`) reflecting coordinate `0` and fixing all others. -/
def reflectCoord0 (hd : 0 < d) :
    EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) where
  toFun z := cylCoordInsert (cylCrossProj z) (-axialCoord z)
  invFun z := cylCoordInsert (cylCrossProj z) (-axialCoord z)
  left_inv z := by
    simp only [cylCrossProj_cylCoordInsert hd, axialCoord_cylCoordInsert hd, neg_neg,
      cylCoordInsert_cylCrossProj_axialCoord hd]
  right_inv z := by
    simp only [cylCrossProj_cylCoordInsert hd, axialCoord_cylCoordInsert hd, neg_neg,
      cylCoordInsert_cylCrossProj_axialCoord hd]
  map_add' x y := by rw [cylCrossProj_add, axialCoord_add, neg_add, cylCoordInsert_add]
  map_smul' r x := by
    rw [cylCrossProj_smul, axialCoord_smul, ← mul_neg, cylCoordInsert_smul]; rfl
  norm_map' z := by
    have hsq : ‖cylCoordInsert (cylCrossProj z) (-axialCoord z)‖ ^ 2 = ‖z‖ ^ 2 := by
      rw [norm_cylCoordInsert_sq hd, neg_sq]
      conv_rhs => rw [← cylCoordInsert_cylCrossProj_axialCoord hd z]
      exact (norm_cylCoordInsert_sq hd _ _).symm
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Explicit formula for `reflectCoord0` in cylindrical coordinates. -/
theorem reflectCoord0_apply (hd : 0 < d) (z : EuclideanSpace ℝ (Fin d)) :
    reflectCoord0 hd z = cylCoordInsert (cylCrossProj z) (-axialCoord z) := by
  rw [reflectCoord0]; rfl

/-- `reflectCoord0` is an involution. -/
@[simp] theorem reflectCoord0_involutive (hd : 0 < d) (z : EuclideanSpace ℝ (Fin d)) :
    reflectCoord0 hd (reflectCoord0 hd z) = z := (reflectCoord0 hd).left_inv z

/-- `reflectCoord0` negates the axial coordinate. -/
theorem axialCoord_reflectCoord0 (hd : 0 < d) (z : EuclideanSpace ℝ (Fin d)) :
    axialCoord (reflectCoord0 hd z) = -axialCoord z := by
  rw [reflectCoord0_apply, axialCoord_cylCoordInsert hd]

/-- `reflectCoord0` fixes the cross-sectional projection. -/
@[simp] theorem cylCrossProj_reflectCoord0 (hd : 0 < d) (z : EuclideanSpace ℝ (Fin d)) :
    cylCrossProj (reflectCoord0 hd z) = cylCrossProj z := by
  rw [reflectCoord0_apply, cylCrossProj_cylCoordInsert hd]

/-- Folding map replacing coordinate `0` by its absolute value and fixing all others. -/
def absCoord0 (z : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  cylCoordInsert (cylCrossProj z) |axialCoord z|

/-- Explicit formula for `absCoord0` in cylindrical coordinates. -/
theorem absCoord0_apply (z : EuclideanSpace ℝ (Fin d)) :
    absCoord0 z = cylCoordInsert (cylCrossProj z) |axialCoord z| := by rw [absCoord0]

/-- The axial coordinate of `absCoord0 z` is `|axialCoord z|`. -/
theorem axialCoord_absCoord0 (hd : 0 < d) (z : EuclideanSpace ℝ (Fin d)) :
    axialCoord (absCoord0 z) = |axialCoord z| := by
  rw [absCoord0_apply, axialCoord_cylCoordInsert hd]

/-- `absCoord0` fixes the cross-sectional projection. -/
@[simp] theorem cylCrossProj_absCoord0 (hd : 0 < d) (z : EuclideanSpace ℝ (Fin d)) :
    cylCrossProj (absCoord0 z) = cylCrossProj z := by
  rw [absCoord0_apply, cylCrossProj_cylCoordInsert hd]

/-- `absCoord0` is invariant under reflection across coordinate `0`. -/
@[simp] theorem absCoord0_reflectCoord0 (hd : 0 < d) (z : EuclideanSpace ℝ (Fin d)) :
    absCoord0 (reflectCoord0 hd z) = absCoord0 z := by
  rw [absCoord0_apply, cylCrossProj_reflectCoord0, axialCoord_reflectCoord0, abs_neg,
    ← absCoord0_apply]

/-- On `{0 ≤ axialCoord z}`, `absCoord0` is the identity. -/
theorem absCoord0_of_nonneg (hd : 0 < d) {z : EuclideanSpace ℝ (Fin d)}
    (hz : 0 ≤ axialCoord z) : absCoord0 z = z := by
  rw [absCoord0_apply, abs_of_nonneg hz, cylCoordInsert_cylCrossProj_axialCoord hd]

/-- On `{axialCoord z ≤ 0}`, `absCoord0` equals `reflectCoord0`. -/
theorem absCoord0_of_nonpos (hd : 0 < d) {z : EuclideanSpace ℝ (Fin d)}
    (hz : axialCoord z ≤ 0) : absCoord0 z = reflectCoord0 hd z := by
  rw [absCoord0_apply, abs_of_nonpos hz, reflectCoord0_apply]

/-- `absCoord0` is `1`-Lipschitz on `ℝᵈ` (`0 < d`). -/
theorem lipschitzWith_absCoord0 (hd : 0 < d) : LipschitzWith 1 (absCoord0 (d := d)) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  simp only [NNReal.coe_one, one_mul, dist_eq_norm]
  have hdiff : absCoord0 x - absCoord0 y =
      cylCoordInsert (cylCrossProj x - cylCrossProj y) (|axialCoord x| - |axialCoord y|) := by
    have h1 := ((cylSplitEquiv hd).symm.map_sub (cylCrossProj x, |axialCoord x|)
      (cylCrossProj y, |axialCoord y|)).symm
    simpa [absCoord0_apply] using h1
  have hxy : x - y =
      cylCoordInsert (cylCrossProj x - cylCrossProj y) (axialCoord x - axialCoord y) := by
    have h1 := ((cylSplitEquiv hd).symm.map_sub (cylCrossProj x, axialCoord x)
      (cylCrossProj y, axialCoord y)).symm
    simpa [cylCoordInsert_cylCrossProj_axialCoord hd] using h1
  have hsq : ‖absCoord0 x - absCoord0 y‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
    rw [hdiff, hxy, norm_cylCoordInsert_sq hd, norm_cylCoordInsert_sq hd]
    have habs : (|axialCoord x| - |axialCoord y|) ^ 2 ≤ (axialCoord x - axialCoord y) ^ 2 := by
      have htri : |(|axialCoord x| - |axialCoord y|)| ≤ |axialCoord x - axialCoord y| :=
        abs_abs_sub_abs_le_abs_sub (axialCoord x) (axialCoord y)
      nlinarith [sq_abs (|axialCoord x| - |axialCoord y|), sq_abs (axialCoord x - axialCoord y),
        abs_nonneg (|axialCoord x| - |axialCoord y|), abs_nonneg (axialCoord x - axialCoord y)]
    linarith
  nlinarith [norm_nonneg (absCoord0 x - absCoord0 y), norm_nonneg (x - y)]

private lemma householder_inner_self {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (w v : E) (hw : w ≠ 0) :
    inner ℝ (v - ((2 / ‖w‖ ^ 2) * inner ℝ w v) • w) (v - ((2 / ‖w‖ ^ 2) * inner ℝ w v) • w) =
      inner ℝ v v := by
  have hwn : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)
  have hww : inner ℝ w w = ‖w‖ ^ 2 := real_inner_self_eq_norm_sq w
  rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_right,
    inner_smul_left, inner_smul_right, hww, real_inner_comm w v]
  simp only [conj_trivial]
  field_simp [hwn]
  ring

private lemma householder_involutive {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (w v : E) (hw : w ≠ 0) :
    let Tv := v - ((2 / ‖w‖ ^ 2) * inner ℝ w v) • w
    Tv - ((2 / ‖w‖ ^ 2) * inner ℝ w Tv) • w = v := by
  intro Tv
  have hwn : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)
  have hww : inner ℝ w w = ‖w‖ ^ 2 := real_inner_self_eq_norm_sq w
  have hwT : inner ℝ w Tv = -inner ℝ w v := by
    dsimp only [Tv]
    rw [inner_sub_right, inner_smul_right, hww]
    field_simp [hwn]; ring
  dsimp only [Tv]
  rw [hwT, mul_neg, neg_smul, sub_neg_eq_add, sub_add_cancel]

/-- Householder linear isometry on `ℝᵈ` (`0 < d`) mapping `e₀` to a unit vector `ν₀`. -/
def householderEquiv (hd : 0 < d) (ν₀ : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
  if h : ν₀ = e₀ then LinearIsometryEquiv.refl ℝ _
  else
    let w : EuclideanSpace ℝ (Fin d) := e₀ - ν₀
    have hw : w ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
    { toFun := fun v ↦ v - ((2 / ‖w‖ ^ 2) * inner ℝ w v) • w
      invFun := fun v ↦ v - ((2 / ‖w‖ ^ 2) * inner ℝ w v) • w
      left_inv := fun v ↦ householder_involutive w v hw
      right_inv := fun v ↦ householder_involutive w v hw
      map_add' := fun x y ↦ by
        rw [inner_add_right, mul_add, add_smul]; abel
      map_smul' := fun r x ↦ by
        have hsc : (2 / ‖w‖ ^ 2) * (r * inner ℝ w x) = r * ((2 / ‖w‖ ^ 2) * inner ℝ w x) := by
          ring
        rw [inner_smul_right, RingHom.id_apply, hsc, mul_smul, ← smul_sub]
      norm_map' := fun v ↦ by
        have hsq := householder_inner_self w v hw
        rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hsq
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq }

/-- `householderEquiv hd ν₀` maps the standard basis vector `e₀` to `ν₀` when `‖ν₀‖ = 1`. -/
theorem householderEquiv_e0 (hd : 0 < d) {ν₀ : EuclideanSpace ℝ (Fin d)} (hν₀ : ‖ν₀‖ = 1) :
    householderEquiv hd ν₀ (EuclideanSpace.single ⟨0, hd⟩ 1) = ν₀ := by
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
  dsimp only [householderEquiv]
  split_ifs with h
  · exact h.symm
  · let w : EuclideanSpace ℝ (Fin d) := e₀ - ν₀
    have hw : w ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
    have hwn : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)
    have he0 : ‖e₀‖ = 1 := by simp [e₀]
    have hnw : ‖w‖ ^ 2 = 2 * (1 - inner ℝ e₀ ν₀) := by
      rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, he0, hν₀, real_inner_comm e₀ ν₀]
      ring
    have hwe : inner ℝ w e₀ = 1 - inner ℝ e₀ ν₀ := by
      rw [inner_sub_left, real_inner_self_eq_norm_sq, he0, real_inner_comm e₀ ν₀]; ring
    have hcoeff : (2 / ‖w‖ ^ 2) * inner ℝ w e₀ = 1 := by
      rw [hwe]; field_simp [hwn]; linarith
    change e₀ - ((2 / ‖w‖ ^ 2) * inner ℝ w e₀) • w = ν₀
    rw [hcoeff, one_smul]; simp [w]

end CoordinateGeometry

/-! ### Product boxes and smooth normal-invariant box cutoffs -/

section FermiBoxes

variable {d : ℕ}

/-- Open Fermi coordinate box `{z ∈ ℝᵈ | |z₀| < r₀ ∧ ‖z'‖ < ρ₀}`. -/
def fermiBox (r₀ ρ₀ : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {z | |axialCoord z| < r₀ ∧ ‖cylCrossProj z‖ < ρ₀}

/-- Closed Fermi coordinate box `{z ∈ ℝᵈ | |z₀| ≤ r₀ ∧ ‖z'‖ ≤ ρ₀}`. -/
def closedFermiBox (r₀ ρ₀ : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {z | |axialCoord z| ≤ r₀ ∧ ‖cylCrossProj z‖ ≤ ρ₀}

/-- Membership characterization for `fermiBox`. -/
@[simp] theorem mem_fermiBox_iff {r₀ ρ₀ : ℝ} {z : EuclideanSpace ℝ (Fin d)} :
    z ∈ fermiBox r₀ ρ₀ ↔ |axialCoord z| < r₀ ∧ ‖cylCrossProj z‖ < ρ₀ := Iff.rfl

/-- Membership characterization for `closedFermiBox`. -/
@[simp] theorem mem_closedFermiBox_iff {r₀ ρ₀ : ℝ} {z : EuclideanSpace ℝ (Fin d)} :
    z ∈ closedFermiBox r₀ ρ₀ ↔ |axialCoord z| ≤ r₀ ∧ ‖cylCrossProj z‖ ≤ ρ₀ := Iff.rfl

/-- `fermiBox r₀ ρ₀` is open in `ℝᵈ`. -/
theorem isOpen_fermiBox (r₀ ρ₀ : ℝ) : IsOpen (fermiBox (d := d) r₀ ρ₀) := by
  rw [fermiBox]
  exact (isOpen_lt continuous_axialCoord.abs continuous_const).inter
    (isOpen_lt continuous_cylCrossProj.norm continuous_const)

/-- `closedFermiBox r₀ ρ₀` is closed in `ℝᵈ`. -/
theorem isClosed_closedFermiBox (r₀ ρ₀ : ℝ) : IsClosed (closedFermiBox (d := d) r₀ ρ₀) := by
  rw [closedFermiBox]
  exact (isClosed_le continuous_axialCoord.abs continuous_const).inter
    (isClosed_le continuous_cylCrossProj.norm continuous_const)

/-- `closedFermiBox r₀ ρ₀` is compact in `ℝᵈ` (`0 < d`). -/
theorem isCompact_closedFermiBox (hd : 0 < d) (r₀ ρ₀ : ℝ) :
    IsCompact (closedFermiBox (d := d) r₀ ρ₀) := by
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_closedFermiBox r₀ ρ₀) ?_
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨max r₀ 0 + max ρ₀ 0, fun z hz ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have hsq : ‖z‖ ^ 2 = ‖cylCrossProj z‖ ^ 2 + (axialCoord z) ^ 2 := by
    conv_lhs => rw [← cylCoordInsert_cylCrossProj_axialCoord hd z]
    exact norm_cylCoordInsert_sq hd _ _
  have h1 : |axialCoord z| ≤ max r₀ 0 := (mem_closedFermiBox_iff.mp hz).1.trans (le_max_left _ _)
  have h2 : ‖cylCrossProj z‖ ≤ max ρ₀ 0 := (mem_closedFermiBox_iff.mp hz).2.trans (le_max_left _ _)
  have ha : (axialCoord z) ^ 2 ≤ (max r₀ 0) ^ 2 := by
    rw [← sq_abs]
    exact sq_le_sq' (by linarith [abs_nonneg (axialCoord z), le_max_right r₀ 0]) h1
  have hb : ‖cylCrossProj z‖ ^ 2 ≤ (max ρ₀ 0) ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg (cylCrossProj z), le_max_right ρ₀ 0]) h2
  nlinarith [norm_nonneg z, le_max_right r₀ 0, le_max_right ρ₀ 0]

/-- Strictly smaller closed Fermi boxes are contained in larger open Fermi boxes. -/
theorem closedFermiBox_subset_fermiBox {r₁ r₂ ρ₁ ρ₂ : ℝ} (hr : r₁ < r₂) (hρ : ρ₁ < ρ₂) :
    closedFermiBox (d := d) r₁ ρ₁ ⊆ fermiBox r₂ ρ₂ :=
  fun _ hz ↦ mem_fermiBox_iff.mpr
    ⟨(mem_closedFermiBox_iff.mp hz).1.trans_lt hr, (mem_closedFermiBox_iff.mp hz).2.trans_lt hρ⟩

/-- The origin lies in `fermiBox r₀ ρ₀` whenever `0 < r₀` and `0 < ρ₀`. -/
theorem zero_mem_fermiBox {r₀ ρ₀ : ℝ} (hr : 0 < r₀) (hρ : 0 < ρ₀) :
    (0 : EuclideanSpace ℝ (Fin d)) ∈ fermiBox r₀ ρ₀ := by simp [hr, hρ]

/-- Smooth even-in-`z₀` product cutoff on `ℝᵈ` equal to `1` on `closedFermiBox r₁ ρ₁` and
supported inside `closedFermiBox r₂ ρ₂`. -/
def fermiBoxBump (r₁ r₂ ρ₁ ρ₂ : ℝ) (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂)
    (hρ₁ : 0 < ρ₁) (hρ₁₂ : ρ₁ < ρ₂) (z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  let b₁ : ContDiffBump (0 : ℝ) := ⟨r₁, r₂, hr₁, hr₁₂⟩
  let b₂ : ContDiffBump (0 : EuclideanSpace ℝ (Fin (d - 1))) := ⟨ρ₁, ρ₂, hρ₁, hρ₁₂⟩
  b₁ (axialCoord z) * b₂ (cylCrossProj z)

/-- `fermiBoxBump` is `C^∞` on `ℝᵈ` (`0 < d`). -/
theorem contDiff_fermiBoxBump (hd : 0 < d) {r₁ r₂ ρ₁ ρ₂ : ℝ} (hr₁ : 0 < r₁)
    (hr₁₂ : r₁ < r₂) (hρ₁ : 0 < ρ₁) (hρ₁₂ : ρ₁ < ρ₂) :
    ContDiff ℝ ∞ (fermiBoxBump (d := d) r₁ r₂ ρ₁ ρ₂ hr₁ hr₁₂ hρ₁ hρ₁₂) := by
  let b₁ : ContDiffBump (0 : ℝ) := ⟨r₁, r₂, hr₁, hr₁₂⟩
  let b₂ : ContDiffBump (0 : EuclideanSpace ℝ (Fin (d - 1))) := ⟨ρ₁, ρ₂, hρ₁, hρ₁₂⟩
  have hax : ContDiff ℝ ∞ (axialCoord (n := d)) := by
    simpa [Function.comp_def] using contDiff_snd.comp (cylSplitEquiv hd).contDiff
  have hcr : ContDiff ℝ ∞ (cylCrossProj (n := d)) := by
    simpa [Function.comp_def] using contDiff_fst.comp (cylSplitEquiv hd).contDiff
  exact (b₁.contDiff.comp hax).mul (b₂.contDiff.comp hcr)

/-- `fermiBoxBump` takes values in `[0, 1]`. -/
theorem fermiBoxBump_mem_Icc {r₁ r₂ ρ₁ ρ₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂)
    (hρ₁ : 0 < ρ₁) (hρ₁₂ : ρ₁ < ρ₂) (z : EuclideanSpace ℝ (Fin d)) :
    fermiBoxBump r₁ r₂ ρ₁ ρ₂ hr₁ hr₁₂ hρ₁ hρ₁₂ z ∈ Icc 0 1 := by
  let b₁ : ContDiffBump (0 : ℝ) := ⟨r₁, r₂, hr₁, hr₁₂⟩
  let b₂ : ContDiffBump (0 : EuclideanSpace ℝ (Fin (d - 1))) := ⟨ρ₁, ρ₂, hρ₁, hρ₁₂⟩
  refine ⟨mul_nonneg b₁.nonneg b₂.nonneg, ?_⟩
  calc b₁ (axialCoord z) * b₂ (cylCrossProj z) ≤ 1 * 1 :=
        mul_le_mul b₁.le_one b₂.le_one b₂.nonneg zero_le_one
    _ = 1 := one_mul 1

/-- `fermiBoxBump` is invariant under reflection across coordinate `0`. -/
theorem fermiBoxBump_even (hd : 0 < d) {r₁ r₂ ρ₁ ρ₂ : ℝ} (hr₁ : 0 < r₁)
    (hr₁₂ : r₁ < r₂) (hρ₁ : 0 < ρ₁) (hρ₁₂ : ρ₁ < ρ₂) (z : EuclideanSpace ℝ (Fin d)) :
    fermiBoxBump r₁ r₂ ρ₁ ρ₂ hr₁ hr₁₂ hρ₁ hρ₁₂ (reflectCoord0 hd z) =
      fermiBoxBump r₁ r₂ ρ₁ ρ₂ hr₁ hr₁₂ hρ₁ hρ₁₂ z := by
  let b₁ : ContDiffBump (0 : ℝ) := ⟨r₁, r₂, hr₁, hr₁₂⟩
  dsimp only [fermiBoxBump]
  rw [axialCoord_reflectCoord0 hd, cylCrossProj_reflectCoord0 hd, b₁.neg]

/-- `fermiBoxBump` equals `1` on the inner box `closedFermiBox r₁ ρ₁`. -/
theorem fermiBoxBump_eq_one {r₁ r₂ ρ₁ ρ₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂)
    (hρ₁ : 0 < ρ₁) (hρ₁₂ : ρ₁ < ρ₂) {z : EuclideanSpace ℝ (Fin d)}
    (hz : z ∈ closedFermiBox r₁ ρ₁) :
    fermiBoxBump r₁ r₂ ρ₁ ρ₂ hr₁ hr₁₂ hρ₁ hρ₁₂ z = 1 := by
  let b₁ : ContDiffBump (0 : ℝ) := ⟨r₁, r₂, hr₁, hr₁₂⟩
  let b₂ : ContDiffBump (0 : EuclideanSpace ℝ (Fin (d - 1))) := ⟨ρ₁, ρ₂, hρ₁, hρ₁₂⟩
  have h1 : b₁ (axialCoord z) = 1 :=
    b₁.one_of_mem_closedBall (by simpa [dist_zero_right] using (mem_closedFermiBox_iff.mp hz).1)
  have h2 : b₂ (cylCrossProj z) = 1 :=
    b₂.one_of_mem_closedBall (by simpa [dist_zero_right] using (mem_closedFermiBox_iff.mp hz).2)
  dsimp only [fermiBoxBump]; rw [h1, h2, mul_one]

/-- `fermiBoxBump` is strictly positive on the open box `fermiBox r₂ ρ₂`. -/
theorem fermiBoxBump_pos {r₁ r₂ ρ₁ ρ₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂)
    (hρ₁ : 0 < ρ₁) (hρ₁₂ : ρ₁ < ρ₂) {z : EuclideanSpace ℝ (Fin d)}
    (hz : z ∈ fermiBox r₂ ρ₂) :
    0 < fermiBoxBump r₁ r₂ ρ₁ ρ₂ hr₁ hr₁₂ hρ₁ hρ₁₂ z := by
  let b₁ : ContDiffBump (0 : ℝ) := ⟨r₁, r₂, hr₁, hr₁₂⟩
  let b₂ : ContDiffBump (0 : EuclideanSpace ℝ (Fin (d - 1))) := ⟨ρ₁, ρ₂, hρ₁, hρ₁₂⟩
  exact mul_pos (b₁.pos_of_mem_ball (by simpa [dist_zero_right] using (mem_fermiBox_iff.mp hz).1))
    (b₂.pos_of_mem_ball (by simpa [dist_zero_right] using (mem_fermiBox_iff.mp hz).2))

/-- The topological support of `fermiBoxBump` is contained in `closedFermiBox r₂ ρ₂`. -/
theorem tsupport_fermiBoxBump_subset {r₁ r₂ ρ₁ ρ₂ : ℝ} (hr₁ : 0 < r₁)
    (hr₁₂ : r₁ < r₂) (hρ₁ : 0 < ρ₁) (hρ₁₂ : ρ₁ < ρ₂) :
    tsupport (fermiBoxBump (d := d) r₁ r₂ ρ₁ ρ₂ hr₁ hr₁₂ hρ₁ hρ₁₂) ⊆
      closedFermiBox r₂ ρ₂ := by
  refine closure_minimal (fun z hz ↦ mem_closedFermiBox_iff.mpr ?_) (isClosed_closedFermiBox r₂ ρ₂)
  let b₁ : ContDiffBump (0 : ℝ) := ⟨r₁, r₂, hr₁, hr₁₂⟩
  let b₂ : ContDiffBump (0 : EuclideanSpace ℝ (Fin (d - 1))) := ⟨ρ₁, ρ₂, hρ₁, hρ₁₂⟩
  have hne : b₁ (axialCoord z) * b₂ (cylCrossProj z) ≠ 0 := hz
  have h1 : |axialCoord z| ≤ r₂ := by
    by_contra hlt; push Not at hlt
    exact hne (by rw [b₁.zero_of_le_dist (by simpa [dist_zero_right] using hlt.le), zero_mul])
  have h2 : ‖cylCrossProj z‖ ≤ ρ₂ := by
    by_contra hlt; push Not at hlt
    exact hne (by rw [b₂.zero_of_le_dist (by simpa [dist_zero_right] using hlt.le), mul_zero])
  exact ⟨h1, h2⟩

/-- The `e₀`-directional derivative of `fermiBoxBump` vanishes on `{|axialCoord z| < r₁}`. -/
theorem fderiv_fermiBoxBump_e0 (hd : 0 < d) {r₁ r₂ ρ₁ ρ₂ : ℝ} (hr₁ : 0 < r₁)
    (hr₁₂ : r₁ < r₂) (hρ₁ : 0 < ρ₁) (hρ₁₂ : ρ₁ < ρ₂)
    {z : EuclideanSpace ℝ (Fin d)} (hz : |axialCoord z| < r₁) :
    fderiv ℝ (fermiBoxBump r₁ r₂ ρ₁ ρ₂ hr₁ hr₁₂ hρ₁ hρ₁₂) z
      (EuclideanSpace.single ⟨0, hd⟩ 1) = 0 := by
  let b₁ : ContDiffBump (0 : ℝ) := ⟨r₁, r₂, hr₁, hr₁₂⟩
  let b₂ : ContDiffBump (0 : EuclideanSpace ℝ (Fin (d - 1))) := ⟨ρ₁, ρ₂, hρ₁, hρ₁₂⟩
  let f := fermiBoxBump (d := d) r₁ r₂ ρ₁ ρ₂ hr₁ hr₁₂ hρ₁ hρ₁₂
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun w ↦ b₂ (cylCrossProj w)
  have heq : f =ᶠ[𝓝 z] g := by
    have hmem : {w : EuclideanSpace ℝ (Fin d) | |axialCoord w| < r₁} ∈ 𝓝 z :=
      (isOpen_lt continuous_axialCoord.abs continuous_const).mem_nhds hz
    filter_upwards [hmem] with w hw
    have hb1 : b₁ (axialCoord w) = 1 :=
      b₁.one_of_mem_closedBall (by simpa [dist_zero_right] using hw.le)
    change b₁ (axialCoord w) * b₂ (cylCrossProj w) = b₂ (cylCrossProj w)
    rw [hb1, one_mul]
  rw [heq.fderiv_eq]
  have hcr : HasFDerivAt (cylCrossProj (n := d))
      ((ContinuousLinearMap.fst ℝ _ ℝ).comp (cylSplitEquiv hd : _ →L[ℝ] _)) z := by
    simpa [Function.comp_def] using
      (ContinuousLinearMap.fst ℝ _ ℝ).hasFDerivAt.comp z (cylSplitEquiv hd).hasFDerivAt
  have hb2_d : DifferentiableAt ℝ b₂ (cylCrossProj z) :=
    (b₂.contDiff (n := 1)).differentiable one_ne_zero _
  have hg : HasFDerivAt g
      ((fderiv ℝ b₂ (cylCrossProj z)).comp
        ((ContinuousLinearMap.fst ℝ _ ℝ).comp (cylSplitEquiv hd : _ →L[ℝ] _))) z :=
    hb2_d.hasFDerivAt.comp z hcr
  rw [hg.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearEquiv.coe_coe, cylSplitEquiv_apply]
  have hzero : cylCrossProj (EuclideanSpace.single (⟨0, hd⟩ : Fin d) (1 : ℝ)) = 0 := by
    have h1 := cylCoordInsert_zero_left hd (1 : ℝ)
    rw [one_smul] at h1; rw [← h1, cylCrossProj_cylCoordInsert hd]
  rw [hzero, map_zero]

end FermiBoxes

/-! ### Local Fermi normal charts -/

section LocalFermiCharts

variable {d : ℕ}

/-- Local Fermi normal boundary chart for a domain `Ω ⊆ ℝᵈ` (`0 < d`): a smooth diffeomorphism
`toFun` from `fermiBox r₀ ρ₀` onto an open neighborhood of `basePt ∈ frontier Ω` straightening
`Ω`, `closure Ω`, and `frontier Ω` to `{z₀ > 0}`, `{z₀ ≥ 0}`, and `{z₀ = 0}` with block-diagonal
uniformly elliptic pushforward metric. -/
structure FermiChart (hd : 0 < d) (Ω : Set (EuclideanSpace ℝ (Fin d))) where
  /-- Boundary base point mapped from the origin of the Fermi box. -/
  basePt : EuclideanSpace ℝ (Fin d)
  /-- `basePt` lies on `frontier Ω`. -/
  basePt_mem_frontier : basePt ∈ frontier Ω
  /-- Half-height of the Fermi box in the normal coordinate `z₀`. -/
  r₀ : ℝ
  /-- Tangential radius of the Fermi box in `z' ∈ ℝ^{d-1}`. -/
  ρ₀ : ℝ
  /-- Normal half-height `r₀` is strictly positive. -/
  r₀_pos : 0 < r₀
  /-- Tangential radius `ρ₀` is strictly positive. -/
  ρ₀_pos : 0 < ρ₀
  /-- Forward diffeomorphism mapping `fermiBox r₀ ρ₀` into `ℝᵈ`. -/
  toFun : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)
  /-- Inverse diffeomorphism mapping the chart image back to `fermiBox r₀ ρ₀`. -/
  invFun : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)
  /-- Smooth inward unit normal field parameterized by tangential coordinates `y'`. -/
  normalAt : EuclideanSpace ℝ (Fin (d - 1)) → EuclideanSpace ℝ (Fin d)
  /-- `toFun` sends the origin to `basePt`. -/
  toFun_zero : toFun 0 = basePt
  /-- The chart image `toFun '' fermiBox r₀ ρ₀` is open in `ℝᵈ`. -/
  open_target : IsOpen (toFun '' fermiBox r₀ ρ₀)
  /-- `invFun` is a left inverse to `toFun` on `fermiBox r₀ ρ₀`. -/
  left_inv : ∀ z ∈ fermiBox r₀ ρ₀, invFun (toFun z) = z
  /-- `invFun` is a right inverse to `toFun` on the chart image. -/
  right_inv : ∀ y ∈ toFun '' fermiBox r₀ ρ₀, toFun (invFun y) = y
  /-- `invFun` maps the chart image into `fermiBox r₀ ρ₀`. -/
  invFun_mapsTo : ∀ y ∈ toFun '' fermiBox r₀ ρ₀, invFun y ∈ fermiBox r₀ ρ₀
  /-- `toFun` is smooth on `fermiBox r₀ ρ₀`. -/
  contDiffOn_toFun : ContDiffOn ℝ ∞ toFun (fermiBox r₀ ρ₀)
  /-- `invFun` is smooth on the chart image. -/
  contDiffOn_invFun : ContDiffOn ℝ ∞ invFun (toFun '' fermiBox r₀ ρ₀)
  /-- `toFun z ∈ Ω` iff `0 < axialCoord z` on `fermiBox r₀ ρ₀`. -/
  mem_domain_iff : ∀ z ∈ fermiBox r₀ ρ₀, toFun z ∈ Ω ↔ 0 < axialCoord z
  /-- `toFun z ∈ closure Ω` iff `0 ≤ axialCoord z` on `fermiBox r₀ ρ₀`. -/
  mem_closure_iff : ∀ z ∈ fermiBox r₀ ρ₀, toFun z ∈ closure Ω ↔ 0 ≤ axialCoord z
  /-- `toFun z ∈ frontier Ω` iff `axialCoord z = 0` on `fermiBox r₀ ρ₀`. -/
  mem_frontier_iff : ∀ z ∈ fermiBox r₀ ρ₀, toFun z ∈ frontier Ω ↔ axialCoord z = 0
  /-- `normalAt y'` has unit Euclidean norm on `Metric.ball 0 ρ₀`. -/
  normalAt_norm : ∀ y' ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (d - 1))) ρ₀,
    ‖normalAt y'‖ = 1
  /-- On `{axialCoord z = 0}`, `normalAt (cylCrossProj z)` is an inward unit normal to `Ω`. -/
  hasInwardUnitNormalAt_zero : ∀ z ∈ fermiBox r₀ ρ₀, axialCoord z = 0 →
    HasInwardUnitNormalAt Ω (normalAt (cylCrossProj z)) (toFun z)
  /-- Directional derivative of `toFun` along `e₀` equals `normalAt (cylCrossProj z)`. -/
  fderiv_toFun_e0 : ∀ z ∈ fermiBox r₀ ρ₀,
    fderiv ℝ toFun z (EuclideanSpace.single ⟨0, hd⟩ 1) = normalAt (cylCrossProj z)
  /-- Gauss orthogonality: gradient of coordinate `0` of `invFun` at `toFun z` equals
  `normalAt (cylCrossProj z)`. -/
  gradient_coord0_invFun : ∀ z ∈ fermiBox r₀ ρ₀,
    gradient (fun y ↦ invFun y ⟨0, hd⟩) (toFun z) = normalAt (cylCrossProj z)
  /-- Differential of `invFun` maps `normalAt (cylCrossProj z)` to `e₀`. -/
  fderiv_invFun_normalAt : ∀ z ∈ fermiBox r₀ ρ₀,
    fderiv ℝ invFun (toFun z) (normalAt (cylCrossProj z)) = EuclideanSpace.single ⟨0, hd⟩ 1
  /-- Pushforward metric is block-diagonal with `(0, j)` entry `δ_{0 j}`. -/
  metric_block_diag : ∀ z ∈ fermiBox r₀ ρ₀, ∀ j : Fin d,
    inner ℝ (gradient (fun y ↦ invFun y ⟨0, hd⟩) (toFun z))
      (gradient (fun y ↦ invFun y j) (toFun z)) = if j = ⟨0, hd⟩ then 1 else 0
  /-- Lower ellipticity constant for the pushforward metric. -/
  ellipticLower : ℝ
  /-- Upper ellipticity constant for the pushforward metric. -/
  ellipticUpper : ℝ
  /-- Lower ellipticity constant is strictly positive. -/
  ellipticLower_pos : 0 < ellipticLower
  /-- Lower ellipticity constant does not exceed the upper constant. -/
  ellipticLower_le_upper : ellipticLower ≤ ellipticUpper
  /-- Uniform lower ellipticity bound `ellipticLower * ‖ξ‖²` for the pushforward metric. -/
  metric_elliptic : ∀ z ∈ fermiBox r₀ ρ₀, ∀ ξ : EuclideanSpace ℝ (Fin d),
    ellipticLower * ‖ξ‖ ^ 2 ≤
      ∑ i : Fin d, ∑ j : Fin d,
        inner ℝ (gradient (fun y ↦ invFun y i) (toFun z))
          (gradient (fun y ↦ invFun y j) (toFun z)) * ξ i * ξ j
  /-- Uniform upper quadratic bound `ellipticUpper * ‖ξ‖²` for the pushforward metric. -/
  metric_upper : ∀ z ∈ fermiBox r₀ ρ₀, ∀ ξ : EuclideanSpace ℝ (Fin d),
    ∑ i : Fin d, ∑ j : Fin d,
      inner ℝ (gradient (fun y ↦ invFun y i) (toFun z))
        (gradient (fun y ↦ invFun y j) (toFun z)) * ξ i * ξ j ≤ ellipticUpper * ‖ξ‖ ^ 2

/-- Gauss orthogonality in terms of `axialCoord ∘ invFun`. -/
theorem FermiChart.gradient_axialCoord_invFun {hd : 0 < d}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (C : FermiChart hd Ω)
    (z : EuclideanSpace ℝ (Fin d)) (hz : z ∈ fermiBox C.r₀ C.ρ₀) :
    gradient (fun y ↦ axialCoord (C.invFun y)) (C.toFun z) = C.normalAt (cylCrossProj z) := by
  have heq : (fun y ↦ axialCoord (C.invFun y)) = fun y ↦ C.invFun y ⟨0, hd⟩ :=
    funext fun y ↦ axialCoord_of_pos hd (C.invFun y)
  rw [heq]
  exact C.gradient_coord0_invFun z hz

private lemma contDiffAt_inv_norm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {g : EuclideanSpace ℝ (Fin (d - 1)) → E} {x : EuclideanSpace ℝ (Fin (d - 1))}
    (hg : ContDiffAt ℝ ∞ g x) (hne : g x ≠ 0) :
    ContDiffAt ℝ ∞ (fun y ↦ ‖g y‖⁻¹ • g y) x := by
  have hnorm_pos : 0 < ‖g x‖ := norm_pos_iff.mpr hne
  exact ((hg.norm ℝ hne).inv hnorm_pos.ne').smul hg

private lemma exists_boundaryGraph_of_definingFun (hd : 0 < d)
    {V : Set (EuclideanSpace ℝ (Fin d))} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {y₀ : EuclideanSpace ℝ (Fin d)} (hV : IsOpen V) (hy₀V : y₀ ∈ V)
    (hφ : ContDiff ℝ ∞ φ) (hφ0 : φ y₀ = 0) (hgrad0 : gradient φ y₀ ≠ 0) :
    let ν₀ := -(‖gradient φ y₀‖⁻¹ • gradient φ y₀)
    let Q := householderEquiv hd ν₀
    ∃ (ρ₁ : ℝ) (γ ν : EuclideanSpace ℝ (Fin (d - 1)) → EuclideanSpace ℝ (Fin d)),
      0 < ρ₁ ∧ γ 0 = y₀ ∧ ν 0 = ν₀ ∧
      HasFDerivAt γ
        (Q.toContinuousLinearEquiv.toContinuousLinearMap.comp
          ((cylSplitEquiv hd).symm.toContinuousLinearMap.comp
            (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin (d - 1))) ℝ))) 0 ∧
      (∀ y' ∈ Metric.ball 0 ρ₁,
        ContDiffAt ℝ ∞ γ y' ∧ γ y' ∈ V ∧ φ (γ y') = 0 ∧
        ‖ν y'‖ = 1 ∧ ContDiffAt ℝ ∞ ν y' ∧
        inner ℝ (gradient φ (γ y')) ν₀ < 0 ∧
        ∀ w' : EuclideanSpace ℝ (Fin (d - 1)),
          inner ℝ (ν y') (fderiv ℝ γ y' w') = 0 ∧
          inner ℝ (ν y') (fderiv ℝ ν y' w') = 0) := by
  intro ν₀ Q
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
  have hgrad_pos : 0 < ‖gradient φ y₀‖ := norm_pos_iff.mpr hgrad0
  have hν₀_norm : ‖ν₀‖ = 1 := by
    simp only [ν₀, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hgrad_pos)]
    exact inv_mul_cancel₀ hgrad_pos.ne'
  have hQe₀ : Q e₀ = ν₀ := householderEquiv_e0 hd hν₀_norm
  have hgrad_inner : ∀ y v, fderiv ℝ φ y v = inner ℝ (gradient φ y) v := fun y v ↦ by
    rw [gradient, InnerProductSpace.toDual_symm_apply]
  have hφ_diff : Differentiable ℝ φ := hφ.differentiable (by simp)
  let G : EuclideanSpace ℝ (Fin (d - 1)) × ℝ → ℝ :=
    fun p ↦ φ (y₀ + Q ((cylSplitEquiv hd).symm p))
  have hG_smooth : ContDiff ℝ ∞ G :=
    hφ.comp (contDiff_const.add
      (Q.toContinuousLinearEquiv.contDiff.comp (cylSplitEquiv hd).symm.contDiff))
  let c₀ : ℝ := -‖gradient φ y₀‖
  have hc₀_ne : c₀ ≠ 0 := neg_ne_zero.mpr hgrad_pos.ne'
  let F : EuclideanSpace ℝ (Fin (d - 1)) × ℝ → EuclideanSpace ℝ (Fin (d - 1)) × ℝ :=
    fun p ↦ (p.1, G p)
  have hF_smooth : ContDiff ℝ ∞ F := contDiff_fst.prodMk hG_smooth
  let scaleC₀ : ℝ ≃L[ℝ] ℝ := (LinearEquiv.smulOfNeZero ℝ ℝ c₀ hc₀_ne).toContinuousLinearEquiv
  let DF₀ : (EuclideanSpace ℝ (Fin (d - 1)) × ℝ) ≃L[ℝ] (EuclideanSpace ℝ (Fin (d - 1)) × ℝ) :=
    (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin (d - 1)))).prodCongr scaleC₀
  have hDF₀_apply : ∀ v : EuclideanSpace ℝ (Fin (d - 1)) × ℝ, DF₀ v = (v.1, c₀ * v.2) := by
    intro v; ext <;> simp [DF₀, scaleC₀]
  have hDF₀ : HasFDerivAt F DF₀.toContinuousLinearMap (0, 0) := by
    have hG0 : HasFDerivAt G ((c₀ • ContinuousLinearMap.snd ℝ _ ℝ) : _ →L[ℝ] ℝ) (0, 0) := by
      have haff : HasFDerivAt (fun p : EuclideanSpace ℝ (Fin (d - 1)) × ℝ ↦
          y₀ + Q ((cylSplitEquiv hd).symm p))
          (Q.toContinuousLinearEquiv.toContinuousLinearMap.comp
            (cylSplitEquiv hd).symm.toContinuousLinearMap) (0, 0) := by
        have h1 := Q.toContinuousLinearEquiv.hasFDerivAt.comp
          ((0 : EuclideanSpace ℝ (Fin (d - 1))), (0 : ℝ)) (cylSplitEquiv hd).symm.hasFDerivAt
        simpa using h1.const_add y₀
      have hcomp := (hφ_diff _).hasFDerivAt.comp (0, 0) haff
      have hval : y₀ + Q ((cylSplitEquiv hd).symm (0, 0)) = y₀ := by simp
      rw [hval] at hcomp
      refine hcomp.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
      simp only [ContinuousLinearMap.comp_apply, FunLike.coe_smul, Pi.smul_apply,
        ContinuousLinearMap.coe_snd', smul_eq_mul, cylSplitEquiv_symm_apply,
        LinearIsometryEquiv.coe_toContinuousLinearEquiv, ContinuousLinearEquiv.coe_coe,
        hgrad_inner]
      have hsplit : cylCoordInsert v.1 v.2 = cylCoordInsert v.1 0 + v.2 • e₀ := by
        rw [← cylCoordInsert_zero_left hd v.2, ← cylCoordInsert_add, add_zero, zero_add]
      rw [hsplit, map_add, map_smul, hQe₀, inner_add_right, inner_smul_right]
      have horth : inner ℝ (gradient φ y₀) (Q (cylCoordInsert v.1 0)) = 0 := by
        have h1 : inner ℝ ν₀ (Q (cylCoordInsert v.1 0)) = 0 := by
          rw [← hQe₀, Q.inner_map_map]
          have h2 : e₀ = cylCoordInsert 0 1 := by
            simpa [one_smul] using (cylCoordInsert_zero_left hd (1 : ℝ)).symm
          rw [h2, inner_cylCoordInsert hd]; simp
        have h2 : gradient φ y₀ = (-‖gradient φ y₀‖) • ν₀ := by
          simp only [ν₀, smul_neg, smul_smul]
          rw [neg_mul, neg_smul, neg_neg, mul_inv_cancel₀ hgrad_pos.ne', one_smul]
        rw [h2, inner_smul_left, h1]; simp
      have hself : inner ℝ (gradient φ y₀) ν₀ = c₀ := by
        simp only [ν₀, c₀, inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq]
        field_simp [hgrad_pos.ne']
      rw [horth, hself, zero_add, mul_comm]
    have hprod :=
      (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin (d - 1))) ℝ).hasFDerivAt.prodMk hG0
    refine hprod.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp [hDF₀_apply]
  let eF := hF_smooth.contDiffAt.toOpenPartialHomeomorph F hDF₀ (by simp)
  have hF0 : F (0, 0) = (0, 0) := by ext <;> simp [F, G, hφ0]
  have h0_src : ((0 : EuclideanSpace ℝ (Fin (d - 1))), (0 : ℝ)) ∈ eF.source :=
    hF_smooth.contDiffAt.mem_toOpenPartialHomeomorph_source hDF₀ (by simp)
  have h0_tgt : ((0 : EuclideanSpace ℝ (Fin (d - 1))), (0 : ℝ)) ∈ eF.target := by
    rw [← hF0]; exact hF_smooth.contDiffAt.image_mem_toOpenPartialHomeomorph_target hDF₀ (by simp)
  have hF_inv_nhds : {p : EuclideanSpace ℝ (Fin (d - 1)) × ℝ |
      ∃ e : (EuclideanSpace ℝ (Fin (d - 1)) × ℝ) ≃L[ℝ] (EuclideanSpace ℝ (Fin (d - 1)) × ℝ),
        e.toContinuousLinearMap = fderiv ℝ F p} ∈
      𝓝 ((0 : EuclideanSpace ℝ (Fin (d - 1))), (0 : ℝ)) := by
    have h1 := DF₀.nhds
    rw [← hDF₀.fderiv] at h1
    exact ((hF_smooth.continuous_fderiv (by simp)).continuousAt).preimage_mem_nhds h1
  obtain ⟨UF, hUF_sub, hUF_open, hUF_mem⟩ :=
    mem_nhds_iff.mp (Filter.inter_mem (eF.open_source.mem_nhds h0_src) hF_inv_nhds)
  let WF := eF.target ∩ eF.symm ⁻¹' UF
  have hWF_open : IsOpen WF := eF.isOpen_inter_preimage_symm hUF_open
  have hsym0 : eF.symm (0, 0) = (0, 0) := by
    have h1 := eF.left_inv h0_src; simpa [eF, hF0] using h1
  have hWF_mem : ((0 : EuclideanSpace ℝ (Fin (d - 1))), (0 : ℝ)) ∈ WF :=
    ⟨h0_tgt, by simpa [hsym0] using hUF_mem⟩
  have hsym_smooth : ∀ q ∈ WF, ContDiffAt ℝ ∞ eF.symm q := fun q hq ↦ by
    obtain ⟨e, he⟩ := (hUF_sub hq.2).2
    have hfd : HasFDerivAt F e.toContinuousLinearMap (eF.symm q) := by
      rw [he]; exact (hF_smooth.differentiable (by simp) _).hasFDerivAt
    exact eF.contDiffAt_symm hq.1 hfd hF_smooth.contDiffAt
  let h : EuclideanSpace ℝ (Fin (d - 1)) → ℝ := fun y' ↦ (eF.symm (y', 0)).2
  have h_zero : h 0 = 0 := by simp [h, hsym0]
  have h_open_dom : IsOpen {y' : EuclideanSpace ℝ (Fin (d - 1)) | (y', (0 : ℝ)) ∈ WF} :=
    hWF_open.preimage (continuous_id.prodMk continuous_const)
  have h_mem_dom : (0 : EuclideanSpace ℝ (Fin (d - 1))) ∈ {y' | (y', (0 : ℝ)) ∈ WF} := hWF_mem
  let γ : EuclideanSpace ℝ (Fin (d - 1)) → EuclideanSpace ℝ (Fin d) :=
    fun y' ↦ y₀ + Q (cylCoordInsert y' (h y'))
  have hγ0 : γ 0 = y₀ := by simp [γ, h_zero]
  have hγ_smooth_at : ∀ y', (y', (0 : ℝ)) ∈ WF → ContDiffAt ℝ ∞ γ y' := fun y' hy' ↦ by
    have hh : ContDiffAt ℝ ∞ h y' :=
      contDiffAt_snd.comp y'
        ((hsym_smooth (y', 0) hy').comp y' (contDiffAt_id.prodMk contDiffAt_const))
    have hγ_eq : γ = fun w ↦ y₀ + Q ((cylSplitEquiv hd).symm (w, h w)) :=
      funext fun w ↦ by simp [γ]
    rw [hγ_eq]
    exact contDiffAt_const.add
      (Q.toContinuousLinearEquiv.contDiff.contDiffAt.comp _
        ((cylSplitEquiv hd).symm.contDiff.contDiffAt.comp _ (contDiffAt_id.prodMk hh)))
  have hφγ_zero : ∀ y', (y', (0 : ℝ)) ∈ WF → φ (γ y') = 0 := fun y' hy' ↦ by
    have hinv : F (eF.symm (y', 0)) = (y', 0) := eF.right_inv hy'.1
    have h1 : (eF.symm (y', 0)).1 = y' := congrArg Prod.fst hinv
    have h2 : G (eF.symm (y', 0)) = 0 := congrArg Prod.snd hinv
    have hp : eF.symm (y', 0) = (y', h y') := Prod.ext h1 rfl
    rw [hp] at h2; simpa [G, γ] using h2
  have hgrad_cont : Continuous (gradient φ) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp
      (hφ.continuous_fderiv (by simp))
  have hU_good : {y' : EuclideanSpace ℝ (Fin (d - 1)) | (y', (0 : ℝ)) ∈ WF ∧ γ y' ∈ V ∧
      gradient φ (γ y') ≠ 0 ∧ inner ℝ (gradient φ (γ y')) ν₀ < 0} ∈
      𝓝 (0 : EuclideanSpace ℝ (Fin (d - 1))) := by
    have hγc : ContinuousAt γ 0 := (hγ_smooth_at 0 h_mem_dom).continuousAt
    have h1 : {y' | (y', (0 : ℝ)) ∈ WF} ∈ 𝓝 (0 : EuclideanSpace ℝ (Fin (d - 1))) :=
      h_open_dom.mem_nhds h_mem_dom
    have h2 : {y' | γ y' ∈ V} ∈ 𝓝 (0 : EuclideanSpace ℝ (Fin (d - 1))) :=
      hγc.eventually (hV.mem_nhds (by simpa [hγ0] using hy₀V))
    have h3 : {y' | gradient φ (γ y') ≠ 0} ∈ 𝓝 (0 : EuclideanSpace ℝ (Fin (d - 1))) :=
      (hgrad_cont.continuousAt.comp hγc).eventually
        (isOpen_ne.mem_nhds (by simpa [hγ0] using hgrad0))
    have h4 : {y' | inner ℝ (gradient φ (γ y')) ν₀ < 0} ∈
        𝓝 (0 : EuclideanSpace ℝ (Fin (d - 1))) := by
      have hval : inner ℝ (gradient φ (γ 0)) ν₀ < 0 := by
        rw [hγ0]; simp only [ν₀, inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq]
        have hsimp : -(‖gradient φ y₀‖⁻¹ * ‖gradient φ y₀‖ ^ 2) = -‖gradient φ y₀‖ := by
          field_simp [hgrad_pos.ne']
        linarith
      have hca : ContinuousAt (fun y' ↦ inner ℝ (gradient φ (γ y')) ν₀) 0 :=
        (hgrad_cont.continuousAt.comp hγc).inner continuousAt_const
      exact hca.eventually (isOpen_Iio.mem_nhds hval)
    exact Filter.inter_mem h1 (Filter.inter_mem h2 (Filter.inter_mem h3 h4))
  obtain ⟨ρ₁, hρ₁_pos, hρ₁_sub⟩ := Metric.mem_nhds_iff.mp hU_good
  let ν : EuclideanSpace ℝ (Fin (d - 1)) → EuclideanSpace ℝ (Fin d) :=
    fun y' ↦ -(‖gradient φ (γ y')‖⁻¹ • gradient φ (γ y'))
  have hν0 : ν 0 = ν₀ := by simp [ν, ν₀, hγ0]
  have hν_norm : ∀ y' ∈ Metric.ball 0 ρ₁, ‖ν y'‖ = 1 := fun y' hy' ↦ by
    have hpos : 0 < ‖gradient φ (γ y')‖ := norm_pos_iff.mpr (hρ₁_sub hy').2.2.1
    simp only [ν, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos)]
    exact inv_mul_cancel₀ hpos.ne'
  have hν_smooth_at : ∀ y' ∈ Metric.ball 0 ρ₁, ContDiffAt ℝ ∞ ν y' := fun y' hy' ↦ by
    have hgrad_smooth : ContDiff ℝ ∞ (gradient φ) :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.contDiff.comp
        (hφ.fderiv_right (m := ∞) (by simp))
    exact (contDiffAt_inv_norm
      (hgrad_smooth.contDiffAt.comp y' (hγ_smooth_at y' (hρ₁_sub hy').1)) (hρ₁_sub hy').2.2.1).neg
  have hh0_deriv : HasFDerivAt h (0 : EuclideanSpace ℝ (Fin (d - 1)) →L[ℝ] ℝ) 0 := by
    have hsym_d := ((hsym_smooth (0, 0) hWF_mem).differentiableAt (by simp)).hasFDerivAt
    have hDF₀' : HasFDerivAt F DF₀.toContinuousLinearMap (eF.symm (0, 0)) := by
      rwa [hsym0]
    have hcompF := hDF₀'.comp (0, 0) hsym_d
    have hev : (fun q ↦ F (eF.symm q)) =ᶠ[𝓝 (0, 0)] id := by
      filter_upwards [eF.open_target.mem_nhds h0_tgt] with q hq; exact eF.right_inv hq
    have hcomp_id : DF₀.toContinuousLinearMap.comp (fderiv ℝ eF.symm (0, 0)) =
        ContinuousLinearMap.id ℝ _ :=
      ((hasFDerivAt_id (0, 0)).congr_of_eventuallyEq hev).unique hcompF |>.symm
    have hsym_eq : fderiv ℝ eF.symm (0, 0) = DF₀.symm.toContinuousLinearMap := by
      refine ContinuousLinearMap.ext fun q ↦ DF₀.injective ?_
      have h1 := congrArg (fun L ↦ L q) hcomp_id
      simpa [ContinuousLinearMap.comp_apply] using h1
    have hsym_fd : HasFDerivAt eF.symm DF₀.symm.toContinuousLinearMap (0, 0) := by
      rwa [← hsym_eq]
    have hmk : HasFDerivAt (fun y' : EuclideanSpace ℝ (Fin (d - 1)) ↦ (y', (0 : ℝ)))
        ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (d - 1)))).prod 0) 0 :=
      (hasFDerivAt_id (0 : EuclideanSpace ℝ (Fin (d - 1)))).prodMk
        (hasFDerivAt_const (0 : ℝ) (0 : EuclideanSpace ℝ (Fin (d - 1))))
    have hcomp := (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin (d - 1))) ℝ).hasFDerivAt.comp
      (0 : EuclideanSpace ℝ (Fin (d - 1))) (hsym_fd.comp (0 : EuclideanSpace ℝ (Fin (d - 1))) hmk)
    refine hcomp.congr_fderiv (ContinuousLinearMap.ext fun τ' ↦ ?_)
    have hDFs : DF₀.symm (τ', 0) = (τ', 0) := by
      apply DF₀.injective; rw [ContinuousLinearEquiv.apply_symm_apply, hDF₀_apply]; simp
    simp [hDFs]
  have hγ0_fd : HasFDerivAt γ
      (Q.toContinuousLinearEquiv.toContinuousLinearMap.comp
        ((cylSplitEquiv hd).symm.toContinuousLinearMap.comp
          (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin (d - 1))) ℝ))) 0 := by
    have hγ_eq : γ = fun w ↦ y₀ + Q ((cylSplitEquiv hd).symm (w, h w)) :=
      funext fun w ↦ by simp [γ]
    rw [hγ_eq]
    have h1 := (hasFDerivAt_id (0 : EuclideanSpace ℝ (Fin (d - 1)))).prodMk hh0_deriv
    have h2 := (Q.toContinuousLinearEquiv.hasFDerivAt.comp _
      ((cylSplitEquiv hd).symm.hasFDerivAt.comp 0 h1)).const_add y₀
    refine h2.congr_fderiv (ContinuousLinearMap.ext fun τ' ↦ ?_)
    simp
  refine ⟨ρ₁, γ, ν, hρ₁_pos, hγ0, hν0, hγ0_fd, fun y' hy' ↦ ?_⟩
  refine ⟨hγ_smooth_at y' (hρ₁_sub hy').1, (hρ₁_sub hy').2.1, hφγ_zero y' (hρ₁_sub hy').1,
    hν_norm y' hy', hν_smooth_at y' hy', (hρ₁_sub hy').2.2.2, fun w' ↦ ?_⟩
  have hlin : HasDerivAt (fun t : ℝ ↦ y' + t • w') w' 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w').const_add y'
  have hcont : ContinuousAt (fun t : ℝ ↦ y' + t • w') 0 := by fun_prop
  have hball_nhds :
      Metric.ball (0 : EuclideanSpace ℝ (Fin (d - 1))) ρ₁ ∈ 𝓝 (y' + (0 : ℝ) • w') := by
    simpa using Metric.isOpen_ball.mem_nhds hy'
  have hγ_orth : inner ℝ (ν y') (fderiv ℝ γ y' w') = 0 := by
    have h0 : ∀ᶠ t in 𝓝 (0 : ℝ), φ (γ (y' + t • w')) = 0 := by
      filter_upwards [hcont.eventually hball_nhds] with t ht
      exact hφγ_zero _ (hρ₁_sub ht).1
    have hγd : HasFDerivAt γ (fderiv ℝ γ y') (y' + (0 : ℝ) • w') := by
      simpa using ((hγ_smooth_at y' (hρ₁_sub hy').1).differentiableAt (by simp)).hasFDerivAt
    have hφd' : HasFDerivAt φ (fderiv ℝ φ (γ y')) (γ (y' + (0 : ℝ) • w')) := by
      simpa using (hφ_diff (γ y')).hasFDerivAt
    have hc1 := hφd'.comp_hasDerivAt 0 (hγd.comp_hasDerivAt 0 hlin)
    have hval : inner ℝ (gradient φ (γ y')) (fderiv ℝ γ y' w') = 0 := by
      have h2 := ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq h0).unique hc1
      rw [hgrad_inner] at h2; exact h2.symm
    simp only [ν, inner_neg_left, inner_smul_left, hval, mul_zero, neg_zero]
  have hν_orth : inner ℝ (ν y') (fderiv ℝ ν y' w') = 0 := by
    have h1 : ∀ᶠ t in 𝓝 (0 : ℝ), inner ℝ (ν (y' + t • w')) (ν (y' + t • w')) = 1 := by
      filter_upwards [hcont.eventually hball_nhds] with t ht
      rw [real_inner_self_eq_norm_sq, hν_norm _ ht, one_pow]
    have hνd : HasFDerivAt ν (fderiv ℝ ν y') (y' + (0 : ℝ) • w') := by
      simpa using ((hν_smooth_at y' hy').differentiableAt (by simp)).hasFDerivAt
    have hcurve : HasDerivAt (fun t : ℝ ↦ ν (y' + t • w')) (fderiv ℝ ν y' w') 0 := by
      simpa [Function.comp_def] using hνd.comp_hasDerivAt 0 hlin
    have h0 := ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).congr_of_eventuallyEq h1).unique
      (hcurve.inner ℝ hcurve)
    simp only [zero_smul, add_zero] at h0
    rw [real_inner_comm (ν y') (fderiv ℝ ν y' w')] at h0; linarith
  exact ⟨hγ_orth, hν_orth⟩

private lemma fermiChart_domain_iff (hd : 0 < d) {Ω V : Set (EuclideanSpace ℝ (Fin d))}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {r₀ ρ₀ : ℝ} (hr₀_pos : 0 < r₀) (hopen : IsOpen Ω) (hV : IsOpen V) (hφ_cont : Continuous φ)
    (hchart : V ∩ Ω = V ∩ {x | φ x < 0})
    (hΦ_cont : ∀ z ∈ fermiBox r₀ ρ₀, ContinuousAt Φ z)
    (hΦV : ∀ z ∈ fermiBox r₀ ρ₀, Φ z ∈ V)
    (hφ_sign : ∀ z ∈ fermiBox r₀ ρ₀,
      (0 < axialCoord z → φ (Φ z) < 0) ∧
      (axialCoord z = 0 → φ (Φ z) = 0) ∧
      (axialCoord z < 0 → 0 < φ (Φ z))) :
    (∀ z ∈ fermiBox r₀ ρ₀, Φ z ∈ Ω ↔ 0 < axialCoord z) ∧
    (∀ z ∈ fermiBox r₀ ρ₀, Φ z ∈ closure Ω ↔ 0 ≤ axialCoord z) ∧
    (∀ z ∈ fermiBox r₀ ρ₀, Φ z ∈ frontier Ω ↔ axialCoord z = 0) := by
  have hmem_dom : ∀ z ∈ fermiBox r₀ ρ₀, Φ z ∈ Ω ↔ 0 < axialCoord z := fun z hz ↦ by
    have hzV : Φ z ∈ V := hΦV z hz
    have hiff : Φ z ∈ Ω ↔ φ (Φ z) < 0 := by
      have h1 := Set.ext_iff.mp hchart (Φ z)
      exact ⟨fun h ↦ (h1.mp ⟨hzV, h⟩).2, fun h ↦ (h1.mpr ⟨hzV, h⟩).2⟩
    rw [hiff]
    obtain ⟨hpos, hzero, hneg⟩ := hφ_sign z hz
    constructor
    · intro hlt; by_contra hle; push Not at hle
      rcases lt_or_eq_of_le hle with h1 | h2
      · linarith [hneg h1]
      · linarith [hzero h2]
    · exact hpos
  have hmem_cl : ∀ z ∈ fermiBox r₀ ρ₀, Φ z ∈ closure Ω ↔ 0 ≤ axialCoord z := fun z hz ↦ by
    obtain ⟨_, _, hneg⟩ := hφ_sign z hz
    constructor
    · intro hcl; by_contra hlt; push Not at hlt
      have hopen_pos : IsOpen (V ∩ {y | 0 < φ y}) :=
        hV.inter (isOpen_lt continuous_const hφ_cont)
      have hdisj : Disjoint (V ∩ {y | 0 < φ y}) Ω := by
        rw [Set.disjoint_left]; intro y ⟨hyV, hyφ⟩ hyΩ
        have hlt' : φ y < 0 := ((Set.ext_iff.mp hchart y).mp ⟨hyV, hyΩ⟩).2
        have hgt' : 0 < φ y := hyφ
        linarith
      have hmem : Φ z ∈ V ∩ {y | 0 < φ y} := ⟨hΦV z hz, hneg hlt⟩
      obtain ⟨w, hw1, hw2⟩ := (mem_closure_iff.mp hcl) _ hopen_pos hmem
      exact Set.disjoint_left.mp hdisj hw1 hw2
    · intro hge
      rcases lt_or_eq_of_le hge with hlt | heq
      · exact subset_closure ((hmem_dom z hz).mpr hlt)
      · rw [mem_closure_iff]; intro U hU hΦU
        have hz_eq : cylCoordInsert (cylCrossProj z) 0 = z := by
          rw [← heq.symm, cylCoordInsert_cylCrossProj_axialCoord hd]
        have hcont : ContinuousAt (fun r : ℝ ↦ Φ (cylCoordInsert (cylCrossProj z) r)) 0 := by
          have hPhi_ca : ContinuousAt Φ (cylCoordInsert (cylCrossProj z) 0) := by
            rw [hz_eq]; exact hΦ_cont z hz
          exact hPhi_ca.comp (continuous_cylCoordInsert.comp
            (continuous_const.prodMk continuous_id)).continuousAt
        have hz0 : Φ (cylCoordInsert (cylCrossProj z) 0) ∈ U := by rwa [hz_eq]
        obtain ⟨η, hη_pos, hη_sub⟩ := Metric.isOpen_iff.mp hU _ hz0
        obtain ⟨ε, hε_pos, hε⟩ := Metric.continuousAt_iff.mp hcont η hη_pos
        let r := min (ε / 2) (r₀ / 2)
        have hr_pos : 0 < r := lt_min (half_pos hε_pos) (half_pos hr₀_pos)
        have hr_lt_r0 : |r| < r₀ := by
          rw [abs_of_pos hr_pos]; linarith [min_le_right (ε / 2) (r₀ / 2)]
        have hr_mem : cylCoordInsert (cylCrossProj z) r ∈ fermiBox r₀ ρ₀ := mem_fermiBox_iff.mpr
          ⟨by rw [axialCoord_cylCoordInsert hd]; exact hr_lt_r0,
            by rw [cylCrossProj_cylCoordInsert hd]; exact (mem_fermiBox_iff.mp hz).2⟩
        have hrU : Φ (cylCoordInsert (cylCrossProj z) r) ∈ U := hη_sub (hε (by
          rw [Real.dist_eq, sub_zero, abs_of_pos hr_pos]
          linarith [min_le_left (ε / 2) (r₀ / 2)]))
        exact ⟨Φ (cylCoordInsert (cylCrossProj z) r), hrU,
          (hmem_dom _ hr_mem).mpr (by rw [axialCoord_cylCoordInsert hd]; exact hr_pos)⟩
  have hmem_fr : ∀ z ∈ fermiBox r₀ ρ₀, Φ z ∈ frontier Ω ↔ axialCoord z = 0 := fun z hz ↦ by
    rw [frontier, hopen.interior_eq, Set.mem_sdiff, hmem_cl z hz, hmem_dom z hz]
    constructor
    · rintro ⟨h1, h2⟩; linarith
    · intro h0; exact ⟨h0.ge, by linarith⟩
  exact ⟨hmem_dom, hmem_cl, hmem_fr⟩

private lemma fermiChart_metric_and_inward (hd : 0 < d) {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {r₀ ρ₀ M₁ M₂ lam Lam : ℝ} (hr₀_pos : 0 < r₀)
    (hM₁_pos : 0 < M₁) (hM₂_pos : 0 < M₂)
    (hlam_nn : 0 ≤ lam) (hlam_bound : lam * M₁ ^ 2 ≤ 1) (hLam_bound : M₂ ^ 2 ≤ Lam)
    {Φ inv : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {ν : EuclideanSpace ℝ (Fin (d - 1)) → EuclideanSpace ℝ (Fin d)}
    (htarget_open : IsOpen (Φ '' fermiBox r₀ ρ₀))
    (hleft_inv : ∀ z ∈ fermiBox r₀ ρ₀, inv (Φ z) = z)
    (hright_inv : ∀ y ∈ Φ '' fermiBox r₀ ρ₀, Φ (inv y) = y)
    (hΦ_cd : ContDiffOn ℝ ∞ Φ (fermiBox r₀ ρ₀))
    (hinv_cd : ContDiffOn ℝ ∞ inv (Φ '' fermiBox r₀ ρ₀))
    (hmem_dom : ∀ z ∈ fermiBox r₀ ρ₀, Φ z ∈ Ω ↔ 0 < axialCoord z)
    (hmem_fr : ∀ z ∈ fermiBox r₀ ρ₀, Φ z ∈ frontier Ω ↔ axialCoord z = 0)
    (hν_norm : ∀ y' ∈ Metric.ball 0 ρ₀, ‖ν y'‖ = 1)
    (hΦ_ray : ∀ z ∈ fermiBox r₀ ρ₀, ∀ r : ℝ,
      Φ (cylCoordInsert (cylCrossProj z) r) = Φ z + (r - axialCoord z) • ν (cylCrossProj z))
    (hΦ_fd_e0 : ∀ z ∈ fermiBox r₀ ρ₀,
      fderiv ℝ Φ z (EuclideanSpace.single ⟨0, hd⟩ 1) = ν (cylCrossProj z))
    (hΦ_fd_orth : ∀ z ∈ fermiBox r₀ ρ₀, ∀ w' : EuclideanSpace ℝ (Fin (d - 1)),
      inner ℝ (ν (cylCrossProj z)) (fderiv ℝ Φ z (cylCoordInsert w' 0)) = 0)
    (hfd_bounds : ∀ z ∈ fermiBox r₀ ρ₀,
      ∃ e : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d),
        e.toContinuousLinearMap = fderiv ℝ Φ z ∧
        ‖e.toContinuousLinearMap‖ ≤ M₁ ∧ ‖e.symm.toContinuousLinearMap‖ ≤ M₂) :
    (∀ z ∈ fermiBox r₀ ρ₀,
      gradient (fun y ↦ inv y ⟨0, hd⟩) (Φ z) = ν (cylCrossProj z)) ∧
    (∀ z ∈ fermiBox r₀ ρ₀,
      fderiv ℝ inv (Φ z) (ν (cylCrossProj z)) = EuclideanSpace.single ⟨0, hd⟩ 1) ∧
    (∀ z ∈ fermiBox r₀ ρ₀, ∀ j : Fin d,
      inner ℝ (gradient (fun y ↦ inv y ⟨0, hd⟩) (Φ z))
        (gradient (fun y ↦ inv y j) (Φ z)) = if j = ⟨0, hd⟩ then 1 else 0) ∧
    (∀ z ∈ fermiBox r₀ ρ₀, ∀ ξ : EuclideanSpace ℝ (Fin d),
      lam * ‖ξ‖ ^ 2 ≤
        ∑ i : Fin d, ∑ j : Fin d,
          inner ℝ (gradient (fun y ↦ inv y i) (Φ z))
            (gradient (fun y ↦ inv y j) (Φ z)) * ξ i * ξ j) ∧
    (∀ z ∈ fermiBox r₀ ρ₀, ∀ ξ : EuclideanSpace ℝ (Fin d),
      ∑ i : Fin d, ∑ j : Fin d,
        inner ℝ (gradient (fun y ↦ inv y i) (Φ z))
          (gradient (fun y ↦ inv y j) (Φ z)) * ξ i * ξ j ≤ Lam * ‖ξ‖ ^ 2) ∧
    (∀ z ∈ fermiBox r₀ ρ₀, axialCoord z = 0 →
      HasInwardUnitNormalAt Ω (ν (cylCrossProj z)) (Φ z)) := by
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
  have hbox_open : IsOpen (fermiBox (d := d) r₀ ρ₀) := isOpen_fermiBox r₀ ρ₀
  have hΦ_diff : ∀ z ∈ fermiBox r₀ ρ₀, HasFDerivAt Φ (fderiv ℝ Φ z) z := fun z hz ↦
    (((hΦ_cd z hz).contDiffAt (hbox_open.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
  have hinv_diff : ∀ z ∈ fermiBox r₀ ρ₀, HasFDerivAt inv (fderiv ℝ inv (Φ z)) (Φ z) :=
    fun z hz ↦ (((hinv_cd (Φ z) ⟨z, hz, rfl⟩).contDiffAt
      (htarget_open.mem_nhds ⟨z, hz, rfl⟩)).differentiableAt (by simp)).hasFDerivAt
  have hinv_comp : ∀ z ∈ fermiBox r₀ ρ₀,
      (fderiv ℝ inv (Φ z)).comp (fderiv ℝ Φ z) = ContinuousLinearMap.id ℝ _ ∧
      (fderiv ℝ Φ z).comp (fderiv ℝ inv (Φ z)) = ContinuousLinearMap.id ℝ _ := fun z hz ↦ by
    have h1 := (hinv_diff z hz).comp z (hΦ_diff z hz)
    have h2 : (fun w ↦ inv (Φ w)) =ᶠ[𝓝 z] id := by
      filter_upwards [hbox_open.mem_nhds hz] with w hw; exact hleft_inv w hw
    have hL : (fderiv ℝ inv (Φ z)).comp (fderiv ℝ Φ z) = ContinuousLinearMap.id ℝ _ :=
      ((hasFDerivAt_id z).congr_of_eventuallyEq h2).unique h1 |>.symm
    have hΦd' : HasFDerivAt Φ (fderiv ℝ Φ z) (inv (Φ z)) := by
      rw [hleft_inv z hz]; exact hΦ_diff z hz
    have h3 := hΦd'.comp (Φ z) (hinv_diff z hz)
    have h4 : (fun y ↦ Φ (inv y)) =ᶠ[𝓝 (Φ z)] id := by
      filter_upwards [htarget_open.mem_nhds ⟨z, hz, rfl⟩] with y hy; exact hright_inv y hy
    have hR : (fderiv ℝ Φ z).comp (fderiv ℝ inv (Φ z)) = ContinuousLinearMap.id ℝ _ :=
      ((hasFDerivAt_id (Φ z)).congr_of_eventuallyEq h4).unique h3 |>.symm
    exact ⟨hL, hR⟩
  have hinv_normal : ∀ z ∈ fermiBox r₀ ρ₀, fderiv ℝ inv (Φ z) (ν (cylCrossProj z)) = e₀ :=
    fun z hz ↦ by
      rw [← hΦ_fd_e0 z hz]
      have hL := congrArg (fun L ↦ L e₀) (hinv_comp z hz).1
      simpa [ContinuousLinearMap.comp_apply] using hL
  have hgrad_ax : ∀ z ∈ fermiBox r₀ ρ₀,
      gradient (fun y ↦ axialCoord (inv y)) (Φ z) = ν (cylCrossProj z) := fun z hz ↦ by
    have hax_clm : HasFDerivAt (axialCoord (n := d))
        ((ContinuousLinearMap.snd ℝ _ ℝ).comp (cylSplitEquiv hd).toContinuousLinearMap)
        (inv (Φ z)) := by
      have heq : axialCoord (n := d) = fun w ↦ (cylSplitEquiv hd w).2 := funext fun _ ↦ by simp
      rw [heq]
      exact (ContinuousLinearMap.snd ℝ _ ℝ).hasFDerivAt.comp _ (cylSplitEquiv hd).hasFDerivAt
    have hfd := hax_clm.comp (Φ z) (hinv_diff z hz)
    apply ext_inner_right ℝ
    intro v
    rw [gradient, InnerProductSpace.toDual_symm_apply]
    change fderiv ℝ (axialCoord ∘ inv) (Φ z) v = _
    rw [hfd.fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd',
      ContinuousLinearEquiv.coe_coe, cylSplitEquiv_apply]
    let u := fderiv ℝ inv (Φ z) v
    have hv : v = fderiv ℝ Φ z u := by
      have hR := congrArg (fun L ↦ L v) (hinv_comp z hz).2
      simpa [u, ContinuousLinearMap.comp_apply] using hR.symm
    have hu_split : u = cylCoordInsert (cylCrossProj u) 0 + axialCoord u • e₀ := by
      rw [← cylCoordInsert_zero_left hd (axialCoord u), ← cylCoordInsert_add, add_zero, zero_add,
        cylCoordInsert_cylCrossProj_axialCoord hd]
    change axialCoord u = inner ℝ (ν (cylCrossProj z)) v
    rw [hv]; conv_rhs => rw [hu_split]
    rw [map_add, map_smul, hΦ_fd_e0 z hz, inner_add_right, inner_smul_right,
      hΦ_fd_orth z hz (cylCrossProj u), real_inner_self_eq_norm_sq,
      hν_norm _ (by simpa [dist_zero_right] using (mem_fermiBox_iff.mp hz).2)]
    ring
  have hgrad_0 : ∀ z ∈ fermiBox r₀ ρ₀,
      gradient (fun y ↦ inv y ⟨0, hd⟩) (Φ z) = ν (cylCrossProj z) := fun z hz ↦ by
    have heq0 : (fun y ↦ inv y ⟨0, hd⟩) = fun y ↦ axialCoord (inv y) :=
      funext fun y ↦ (axialCoord_of_pos hd (inv y)).symm
    rw [heq0]
    exact hgrad_ax z hz
  have hgrad_coord : ∀ z ∈ fermiBox r₀ ρ₀, ∀ i : Fin d, ∀ v,
      inner ℝ (gradient (fun y ↦ inv y i) (Φ z)) v = (fderiv ℝ inv (Φ z) v) i := by
    intro z hz i v
    have hp := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt (x := inv (Φ z))
    have hfd := hp.comp (Φ z) (hinv_diff z hz)
    rw [gradient, InnerProductSpace.toDual_symm_apply]
    change fderiv ℝ ((EuclideanSpace.proj (𝕜 := ℝ) i) ∘ inv) (Φ z) v = _
    rw [hfd.fderiv]
    simp [EuclideanSpace.proj]
  have hblock : ∀ z ∈ fermiBox r₀ ρ₀, ∀ j : Fin d,
      inner ℝ (gradient (fun y ↦ inv y ⟨0, hd⟩) (Φ z))
        (gradient (fun y ↦ inv y j) (Φ z)) = if j = ⟨0, hd⟩ then 1 else 0 := fun z hz j ↦ by
    rw [hgrad_0 z hz, real_inner_comm, hgrad_coord z hz j (ν (cylCrossProj z)),
      hinv_normal z hz]
    simp only [e₀, PiLp.ofLp_single]
    by_cases hj : j = ⟨0, hd⟩
    · subst hj; simp
    · simp [hj]
  have hquad_eq : ∀ z ∈ fermiBox r₀ ρ₀, ∀ ξ : EuclideanSpace ℝ (Fin d),
      ∑ i : Fin d, ∑ j : Fin d,
        inner ℝ (gradient (fun y ↦ inv y i) (Φ z))
          (gradient (fun y ↦ inv y j) (Φ z)) * ξ i * ξ j =
        ‖∑ i : Fin d, ξ i • gradient (fun y ↦ inv y i) (Φ z)‖ ^ 2 := fun z hz ξ ↦ by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [inner_smul_left, inner_smul_right]; simp only [conj_trivial]; ring
  have hdual_vec : ∀ z ∈ fermiBox r₀ ρ₀, ∀ ξ v : EuclideanSpace ℝ (Fin d),
      inner ℝ (∑ i : Fin d, ξ i • gradient (fun y ↦ inv y i) (Φ z)) v =
        inner ℝ ξ (fderiv ℝ inv (Φ z) v) := fun z hz ξ v ↦ by
    rw [sum_inner, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_smul_left, hgrad_coord z hz i v]; simp only [conj_trivial]; ring
  have hellip : ∀ z ∈ fermiBox r₀ ρ₀, ∀ ξ : EuclideanSpace ℝ (Fin d),
      lam * ‖ξ‖ ^ 2 ≤
        ∑ i : Fin d, ∑ j : Fin d,
          inner ℝ (gradient (fun y ↦ inv y i) (Φ z))
            (gradient (fun y ↦ inv y j) (Φ z)) * ξ i * ξ j := fun z hz ξ ↦ by
    rw [hquad_eq z hz ξ]
    let gξ := ∑ i : Fin d, ξ i • gradient (fun y ↦ inv y i) (Φ z)
    obtain ⟨e, he, hne, -⟩ := hfd_bounds z hz
    have hxi_sq : ‖ξ‖ ^ 2 ≤ ‖gξ‖ * (M₁ * ‖ξ‖) := by
      have h1 : inner ℝ gξ (fderiv ℝ Φ z ξ) = ‖ξ‖ ^ 2 := by
        rw [hdual_vec z hz ξ (fderiv ℝ Φ z ξ)]
        have hL := congrArg (fun L ↦ L ξ) (hinv_comp z hz).1
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hL
        rw [hL, real_inner_self_eq_norm_sq]
      calc ‖ξ‖ ^ 2 = inner ℝ gξ (fderiv ℝ Φ z ξ) := h1.symm
        _ ≤ ‖gξ‖ * ‖fderiv ℝ Φ z ξ‖ := real_inner_le_norm _ _
        _ ≤ ‖gξ‖ * (‖fderiv ℝ Φ z‖ * ‖ξ‖) := by gcongr; exact ContinuousLinearMap.le_opNorm _ _
        _ ≤ ‖gξ‖ * (M₁ * ‖ξ‖) := by gcongr; rwa [← he]
    have hle : ‖ξ‖ ≤ M₁ * ‖gξ‖ := by
      by_cases hξ0 : ‖ξ‖ = 0
      · rw [hξ0]; positivity
      · have hpos : 0 < ‖ξ‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hξ0); nlinarith
    have hsq : ‖ξ‖ ^ 2 ≤ M₁ ^ 2 * ‖gξ‖ ^ 2 := by
      nlinarith [norm_nonneg ξ, norm_nonneg gξ]
    calc lam * ‖ξ‖ ^ 2 ≤ lam * (M₁ ^ 2 * ‖gξ‖ ^ 2) := by gcongr
      _ = (lam * M₁ ^ 2) * ‖gξ‖ ^ 2 := by ring
      _ ≤ 1 * ‖gξ‖ ^ 2 := by gcongr
      _ = ‖gξ‖ ^ 2 := one_mul _
  have hupper : ∀ z ∈ fermiBox r₀ ρ₀, ∀ ξ : EuclideanSpace ℝ (Fin d),
      ∑ i : Fin d, ∑ j : Fin d,
        inner ℝ (gradient (fun y ↦ inv y i) (Φ z))
          (gradient (fun y ↦ inv y j) (Φ z)) * ξ i * ξ j ≤ Lam * ‖ξ‖ ^ 2 := fun z hz ξ ↦ by
    rw [hquad_eq z hz ξ]
    let gξ := ∑ i : Fin d, ξ i • gradient (fun y ↦ inv y i) (Φ z)
    obtain ⟨e, he, -, hnes⟩ := hfd_bounds z hz
    have hinv_eq : fderiv ℝ inv (Φ z) = e.symm.toContinuousLinearMap := by
      refine ContinuousLinearMap.ext fun v ↦ ?_
      have h1 := congrArg (fun L ↦ L (e.symm v)) (hinv_comp z hz).1
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, ← he,
        ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply] at h1
      exact h1
    have hle : ‖gξ‖ ^ 2 ≤ ‖ξ‖ * (M₂ * ‖gξ‖) := by
      calc ‖gξ‖ ^ 2 = inner ℝ gξ gξ := (real_inner_self_eq_norm_sq gξ).symm
        _ = inner ℝ ξ (fderiv ℝ inv (Φ z) gξ) := hdual_vec z hz ξ gξ
        _ ≤ ‖ξ‖ * ‖fderiv ℝ inv (Φ z) gξ‖ := real_inner_le_norm _ _
        _ ≤ ‖ξ‖ * (‖fderiv ℝ inv (Φ z)‖ * ‖gξ‖) := by
            gcongr; exact ContinuousLinearMap.le_opNorm _ _
        _ ≤ ‖ξ‖ * (M₂ * ‖gξ‖) := by gcongr; rwa [hinv_eq]
    have hnorm : ‖gξ‖ ≤ M₂ * ‖ξ‖ := by
      by_cases hg0 : ‖gξ‖ = 0
      · rw [hg0]; positivity
      · have hpos : 0 < ‖gξ‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hg0); nlinarith
    have hsq : ‖gξ‖ ^ 2 ≤ M₂ ^ 2 * ‖ξ‖ ^ 2 := by
      nlinarith [norm_nonneg ξ, norm_nonneg gξ]
    calc ‖gξ‖ ^ 2 ≤ M₂ ^ 2 * ‖ξ‖ ^ 2 := hsq
      _ ≤ Lam * ‖ξ‖ ^ 2 := by gcongr
  have hinward : ∀ z ∈ fermiBox r₀ ρ₀, axialCoord z = 0 →
      HasInwardUnitNormalAt Ω (ν (cylCrossProj z)) (Φ z) := fun z hz hz0 ↦ by
    let y' := cylCrossProj z
    have hy'_ball : y' ∈ Metric.ball 0 ρ₀ := by
      simpa [y', dist_zero_right] using (mem_fermiBox_iff.mp hz).2
    refine hasInwardUnitNormalAt_iff.mpr ⟨(hmem_fr z hz).mpr hz0, hν_norm y' hy'_ball, ?_, ?_⟩
    · refine ⟨r₀, hr₀_pos, fun r hr ↦ ?_⟩
      have hr_mem : cylCoordInsert y' r ∈ fermiBox r₀ ρ₀ := mem_fermiBox_iff.mpr
        ⟨by rw [axialCoord_cylCoordInsert hd, abs_of_pos hr.1]; exact hr.2,
          by rw [cylCrossProj_cylCoordInsert hd]; exact (mem_fermiBox_iff.mp hz).2⟩
      have hΦ_eq : Φ z + r • ν y' = Φ (cylCoordInsert y' r) := by
        have h1 := hΦ_ray z hz r
        simpa [y', hz0] using h1.symm
      rw [hΦ_eq]
      exact (hmem_dom _ hr_mem).mpr (by rw [axialCoord_cylCoordInsert hd]; exact hr.1)
    · intro τ hτ
      have hτ_ax : axialCoord (fderiv ℝ inv (Φ z) τ) = 0 := by
        have h1 : inner ℝ (gradient (fun y ↦ axialCoord (inv y)) (Φ z)) τ =
            axialCoord (fderiv ℝ inv (Φ z) τ) := by
          have heq0 : (fun y ↦ axialCoord (inv y)) = fun y ↦ inv y ⟨0, hd⟩ :=
            funext fun y ↦ axialCoord_of_pos hd _
          rw [heq0, hgrad_coord z hz ⟨0, hd⟩ τ, axialCoord_of_pos hd]
        rw [← h1, hgrad_ax z hz, real_inner_comm, hτ]
      let w' := cylCrossProj (fderiv ℝ inv (Φ z) τ)
      refine ⟨fun t ↦ Φ (cylCoordInsert (y' + t • w') 0), ?_, ?_, ?_⟩
      · simp only [zero_smul, add_zero]
        have hz_eq : cylCoordInsert y' 0 = z := by
          rw [← hz0, cylCoordInsert_cylCrossProj_axialCoord hd]
        rw [hz_eq]
      · let c : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ cylCoordInsert (y' + t • w') 0
        have hcurve : HasDerivAt c (cylCoordInsert w' 0) 0 := by
          have hlin : HasDerivAt (fun t : ℝ ↦ y' + t • w') w' 0 := by
            simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w').const_add y'
          have h1 : HasDerivAt (fun t : ℝ ↦ (y' + t • w', (0 : ℝ))) (w', 0) 0 :=
            hlin.prodMk (hasDerivAt_const 0 0)
          simpa [c, Function.comp_def] using
            (cylSplitEquiv hd).symm.hasFDerivAt.comp_hasDerivAt 0 h1
        have hΦd : HasFDerivAt Φ (fderiv ℝ Φ z) (c 0) := by
          have hz_eq : c 0 = z := by
            simp only [c, zero_smul, add_zero]
            rw [← hz0, cylCoordInsert_cylCrossProj_axialCoord hd]
          rw [hz_eq]; exact hΦ_diff z hz
        have hval : fderiv ℝ Φ z (cylCoordInsert w' 0) = τ := by
          have hu : cylCoordInsert w' 0 = fderiv ℝ inv (Φ z) τ := by
            rw [← hτ_ax, cylCoordInsert_cylCrossProj_axialCoord hd]
          rw [hu]
          have hR := congrArg (fun L ↦ L τ) (hinv_comp z hz).2
          simpa [ContinuousLinearMap.comp_apply] using hR
        simpa [c, Function.comp_def, hval] using hΦd.comp_hasDerivAt 0 hcurve
      · have hcont : ContinuousAt (fun t : ℝ ↦ cylCoordInsert (y' + t • w') 0) 0 :=
          continuous_cylCoordInsert.continuousAt.comp
            ((continuous_const.add (continuous_id.smul continuous_const)).prodMk
              continuous_const).continuousAt
        have hmem0 : cylCoordInsert (y' + (0 : ℝ) • w') 0 ∈ fermiBox r₀ ρ₀ := by
          rw [zero_smul, add_zero, ← hz0, cylCoordInsert_cylCrossProj_axialCoord hd]; exact hz
        filter_upwards [hcont.eventually (hbox_open.mem_nhds hmem0)] with t ht
        exact (hmem_fr _ ht).mpr (axialCoord_cylCoordInsert hd _ 0)
  exact ⟨hgrad_0, hinv_normal, hblock, hellip, hupper, hinward⟩

/-- Every boundary point of a smooth bounded domain in `ℝᵈ` (`0 < d`) admits a Fermi chart with
prescribed ellipticity bounds `0 < lam < 1 < Lam`. -/
theorem exists_fermiChart (hd : 0 < d) {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsSmoothBoundedDomain Ω) {y₀ : EuclideanSpace ℝ (Fin d)} (hy₀ : y₀ ∈ frontier Ω)
    (lam Lam : ℝ) (hlam_pos : 0 < lam) (hlam_lt : lam < 1) (hLam_gt : 1 < Lam) :
    ∃ C : FermiChart hd Ω,
      C.basePt = y₀ ∧ C.ellipticLower = lam ∧ C.ellipticUpper = Lam := by
  obtain ⟨hopen, _, hloc⟩ := isSmoothBoundedDomain_iff.mp hΩ
  obtain ⟨V, φ, hV, hy₀V, hφ, hφ0, hgrad0, hchart⟩ := hloc y₀ hy₀
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
  let ν₀ : EuclideanSpace ℝ (Fin d) := -(‖gradient φ y₀‖⁻¹ • gradient φ y₀)
  let Q : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) := householderEquiv hd ν₀
  have hgrad_pos : 0 < ‖gradient φ y₀‖ := norm_pos_iff.mpr hgrad0
  have hν₀_norm : ‖ν₀‖ = 1 := by
    simp only [ν₀, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hgrad_pos)]
    exact inv_mul_cancel₀ hgrad_pos.ne'
  have hQe₀ : Q e₀ = ν₀ := householderEquiv_e0 hd hν₀_norm
  obtain ⟨ρ₁, γ, ν, hρ₁_pos, hγ0, hν0, hγ0_fd, hball_good⟩ :=
    exists_boundaryGraph_of_definingFun hd hV hy₀V hφ hφ0 hgrad0
  let Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun z ↦ γ (cylCrossProj z) + axialCoord z • ν (cylCrossProj z)
  have hΦ0 : Φ 0 = y₀ := by simp [Φ, hγ0]
  have hΦ_smooth_at : ∀ z, ‖cylCrossProj z‖ < ρ₁ → ContDiffAt ℝ ∞ Φ z := fun z hz ↦ by
    have hmem : cylCrossProj z ∈ Metric.ball 0 ρ₁ := by simpa [dist_zero_right] using hz
    have hcr : ContDiffAt ℝ ∞ (cylCrossProj (n := d)) z := by
      simpa [Function.comp_def] using contDiffAt_fst.comp z (cylSplitEquiv hd).contDiff.contDiffAt
    have hax : ContDiffAt ℝ ∞ (axialCoord (n := d)) z := by
      simpa [Function.comp_def] using contDiffAt_snd.comp z (cylSplitEquiv hd).contDiff.contDiffAt
    exact ((hball_good _ hmem).1.comp z hcr).add
      (hax.smul ((hball_good _ hmem).2.2.2.2.1.comp z hcr))
  have hΦ0_deriv : HasFDerivAt Φ Q.toContinuousLinearEquiv.toContinuousLinearMap 0 := by
    have hcr : HasFDerivAt (cylCrossProj (n := d))
        ((ContinuousLinearMap.fst ℝ _ ℝ).comp (cylSplitEquiv hd).toContinuousLinearMap) 0 := by
      simpa [Function.comp_def] using
        (ContinuousLinearMap.fst ℝ _ ℝ).hasFDerivAt.comp 0 (cylSplitEquiv hd).hasFDerivAt
    have hax : HasFDerivAt (axialCoord (n := d))
        ((ContinuousLinearMap.snd ℝ _ ℝ).comp (cylSplitEquiv hd).toContinuousLinearMap) 0 := by
      simpa [Function.comp_def] using
        (ContinuousLinearMap.snd ℝ _ ℝ).hasFDerivAt.comp 0 (cylSplitEquiv hd).hasFDerivAt
    have hγ0_fd' : HasFDerivAt γ
        (Q.toContinuousLinearEquiv.toContinuousLinearMap.comp
          ((cylSplitEquiv hd).symm.toContinuousLinearMap.comp
            (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin (d - 1))) ℝ)))
        (cylCrossProj (0 : EuclideanSpace ℝ (Fin d))) := by
      rw [cylCrossProj_zero]; exact hγ0_fd
    have hterm1 := hγ0_fd'.comp 0 hcr
    have hνd : HasFDerivAt ν (fderiv ℝ ν 0) (cylCrossProj (0 : EuclideanSpace ℝ (Fin d))) := by
      rw [cylCrossProj_zero]
      exact ((hball_good 0 (Metric.mem_ball_self hρ₁_pos)).2.2.2.2.1.differentiableAt
        (by simp)).hasFDerivAt
    have hterm2 := hax.smul (hνd.comp 0 hcr)
    refine (hterm1.add hterm2).congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
    simp only [add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', ContinuousLinearMap.inl_apply, cylSplitEquiv_apply,
      cylSplitEquiv_symm_apply, axialCoord_zero, zero_smul,
      zero_add, Function.comp_apply, cylCrossProj_zero, hν0,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv, ContinuousLinearEquiv.coe_coe]
    change Q (cylCoordInsert (cylCrossProj w) 0) + axialCoord w • ν₀ = Q w
    rw [← hQe₀, ← map_smul, ← map_add, ← cylCoordInsert_zero_left hd (axialCoord w),
      ← cylCoordInsert_add, add_zero, zero_add, cylCoordInsert_cylCrossProj_axialCoord hd]
  have hΦ0_smooth : ContDiffAt ℝ ∞ Φ 0 := hΦ_smooth_at 0 (by simp [hρ₁_pos])
  let eΦ := hΦ0_smooth.toOpenPartialHomeomorph Φ hΦ0_deriv (by simp)
  have h0_eΦ : (0 : EuclideanSpace ℝ (Fin d)) ∈ eΦ.source :=
    hΦ0_smooth.mem_toOpenPartialHomeomorph_source hΦ0_deriv (by simp)
  have hΦ_fd_cont : ContinuousAt (fderiv ℝ Φ) 0 :=
    (hΦ0_smooth.fderiv_right (m := 1) (by simp)).continuousAt
  have hgrad_cont : Continuous (gradient φ) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp
      (hφ.continuous_fderiv (by simp))
  let ε : ℝ := min (1 / 2) (min ((1 / lam - 1) / 3) ((1 - 1 / Lam) / 2))
  let M₁ : ℝ := 1 + ε
  let M₂ : ℝ := (1 - ε)⁻¹
  have hε_pos : 0 < ε := by
    have h1 : 0 < (1 / lam - 1) / 3 := by
      have : 1 < 1 / lam := one_lt_one_div hlam_pos hlam_lt
      linarith
    have h2 : 0 < (1 - 1 / Lam) / 2 := by
      have hLam_pos : 0 < Lam := zero_lt_one.trans hLam_gt
      have : 1 / Lam < 1 := (div_lt_one hLam_pos).mpr hLam_gt
      linarith
    exact lt_min (by norm_num) (lt_min h1 h2)
  have hε_le : ε ≤ 1 / 2 := min_le_left _ _
  have hε1 : ε ≤ (1 / lam - 1) / 3 := (min_le_right _ _).trans (min_le_left _ _)
  have hε2 : ε ≤ (1 - 1 / Lam) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hsub_pos : 0 < 1 - ε := by linarith
  have hM₁_pos : 0 < M₁ := by dsimp [M₁]; linarith
  have hM₂_pos : 0 < M₂ := by dsimp [M₂]; positivity
  have hlam_bound : lam * M₁ ^ 2 ≤ 1 := by
    have hM₁_sq : M₁ ^ 2 ≤ 1 + 3 * ε := by dsimp [M₁]; nlinarith
    have h13 : 1 + 3 * ε ≤ 1 / lam := by linarith
    calc lam * M₁ ^ 2 ≤ lam * (1 / lam) := by gcongr; exact hM₁_sq.trans h13
      _ = 1 := mul_one_div_cancel hlam_pos.ne'
  have hLam_bound : M₂ ^ 2 ≤ Lam := by
    have hLam_pos : 0 < Lam := zero_lt_one.trans hLam_gt
    have hsq_ge : 1 / Lam ≤ (1 - ε) ^ 2 := by
      have h21 : 1 - 2 * ε ≤ (1 - ε) ^ 2 := by nlinarith
      have h22 : 1 / Lam ≤ 1 - 2 * ε := by linarith
      exact h22.trans h21
    have hinv_le : ((1 - ε) ^ 2)⁻¹ ≤ (1 / Lam)⁻¹ :=
      inv_anti₀ (div_pos zero_lt_one hLam_pos) hsq_ge
    simpa [M₂, inv_pow] using hinv_le
  have hΦ_good : {z : EuclideanSpace ℝ (Fin d) | z ∈ eΦ.source ∧ ‖cylCrossProj z‖ < ρ₁ ∧
      Φ z ∈ V ∧ inner ℝ (gradient φ (Φ z)) (ν (cylCrossProj z)) < 0 ∧
      (∃ e : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d),
        e.toContinuousLinearMap = fderiv ℝ Φ z ∧
        ‖e.toContinuousLinearMap‖ ≤ M₁ ∧ ‖e.symm.toContinuousLinearMap‖ ≤ M₂)} ∈
      𝓝 (0 : EuclideanSpace ℝ (Fin d)) := by
    have h1 : eΦ.source ∈ 𝓝 (0 : EuclideanSpace ℝ (Fin d)) := eΦ.open_source.mem_nhds h0_eΦ
    have h2 : {z : EuclideanSpace ℝ (Fin d) | ‖cylCrossProj z‖ < ρ₁} ∈ 𝓝 0 :=
      (isOpen_lt continuous_cylCrossProj.norm continuous_const).mem_nhds (by simp [hρ₁_pos])
    have h3 : {z : EuclideanSpace ℝ (Fin d) | Φ z ∈ V} ∈ 𝓝 0 :=
      hΦ0_smooth.continuousAt.eventually (hV.mem_nhds (by simpa [hΦ0] using hy₀V))
    have h4 : {z : EuclideanSpace ℝ (Fin d) |
        inner ℝ (gradient φ (Φ z)) (ν (cylCrossProj z)) < 0} ∈ 𝓝 0 := by
      have hν0_ca : ContinuousAt ν (cylCrossProj (0 : EuclideanSpace ℝ (Fin d))) := by
        rw [cylCrossProj_zero]
        exact (hball_good 0 (Metric.mem_ball_self hρ₁_pos)).2.2.2.2.1.continuousAt
      have hν_ca : ContinuousAt (fun z ↦ ν (cylCrossProj z)) 0 :=
        hν0_ca.comp (continuous_cylCrossProj.continuousAt (x := 0))
      have hval : inner ℝ (gradient φ (Φ 0)) (ν (cylCrossProj 0)) < 0 := by
        rw [hΦ0, cylCrossProj_zero, hν0]
        simp only [inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq]
        have hsimp : -(‖gradient φ y₀‖⁻¹ * ‖gradient φ y₀‖ ^ 2) = -‖gradient φ y₀‖ := by
          field_simp [hgrad_pos.ne']
        linarith
      have hca : ContinuousAt (fun z ↦ inner ℝ (gradient φ (Φ z)) (ν (cylCrossProj z))) 0 :=
        (hgrad_cont.continuousAt.comp hΦ0_smooth.continuousAt).inner hν_ca
      exact hca.eventually (isOpen_Iio.mem_nhds hval)
    have h5 : {z : EuclideanSpace ℝ (Fin d) |
        ∃ e : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d),
          e.toContinuousLinearMap = fderiv ℝ Φ z ∧
          ‖e.toContinuousLinearMap‖ ≤ M₁ ∧ ‖e.symm.toContinuousLinearMap‖ ≤ M₂} ∈ 𝓝 0 := by
      have hnormQ : ‖Q.toContinuousLinearEquiv.toContinuousLinearMap‖ ≤ 1 :=
        ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by simp [Q.norm_map]
      have hball : Metric.ball Q.toContinuousLinearEquiv.toContinuousLinearMap ε ∈
          𝓝 Q.toContinuousLinearEquiv.toContinuousLinearMap :=
        Metric.ball_mem_nhds _ hε_pos
      have hpre := hΦ_fd_cont.eventually
        (by rw [hΦ0_deriv.fderiv]; exact Filter.inter_mem Q.toContinuousLinearEquiv.nhds hball)
      filter_upwards [hpre] with z hz
      obtain ⟨⟨e, he⟩, hdist⟩ := hz
      have hsub : ‖e.toContinuousLinearMap - Q.toContinuousLinearEquiv.toContinuousLinearMap‖ <
          ε := by
        simpa [he, dist_eq_norm] using hdist
      have hnorm_e : ‖e.toContinuousLinearMap‖ ≤ M₁ := by
        have htri := norm_le_insert' e.toContinuousLinearMap
          Q.toContinuousLinearEquiv.toContinuousLinearMap
        dsimp [M₁]
        linarith
      have hnorm_es : ‖e.symm.toContinuousLinearMap‖ ≤ M₂ := by
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
        have h1' : ‖e.symm v‖ = ‖Q (e.symm v)‖ := (Q.norm_map _).symm
        have h2' : Q (e.symm v) =
            v - (e.toContinuousLinearMap - Q.toContinuousLinearEquiv.toContinuousLinearMap)
              (e.symm v) := by
          simp
        have h3' : ‖Q (e.symm v)‖ ≤ ‖v‖ + ε * ‖e.symm v‖ := by
          rw [h2']
          calc ‖v - (e.toContinuousLinearMap - Q.toContinuousLinearEquiv.toContinuousLinearMap)
                  (e.symm v)‖
              ≤ ‖v‖ + ‖(e.toContinuousLinearMap - Q.toContinuousLinearEquiv.toContinuousLinearMap)
                  (e.symm v)‖ := norm_sub_le _ _
            _ ≤ ‖v‖ + ‖e.toContinuousLinearMap - Q.toContinuousLinearEquiv.toContinuousLinearMap‖ *
                  ‖e.symm v‖ := by gcongr; exact ContinuousLinearMap.le_opNorm _ _
            _ ≤ ‖v‖ + ε * ‖e.symm v‖ := by gcongr
        have hmul : (1 - ε) * ‖e.symm v‖ ≤ ‖v‖ := by linarith
        change ‖e.symm v‖ ≤ M₂ * ‖v‖
        calc ‖e.symm v‖ = (1 - ε)⁻¹ * ((1 - ε) * ‖e.symm v‖) := by
              rw [← mul_assoc, inv_mul_cancel₀ hsub_pos.ne', one_mul]
          _ ≤ M₂ * ‖v‖ := by dsimp [M₂]; gcongr
      exact ⟨e, he, hnorm_e, hnorm_es⟩
    exact Filter.inter_mem h1 (Filter.inter_mem h2 (Filter.inter_mem h3 (Filter.inter_mem h4 h5)))
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp hΦ_good
  let r₀ : ℝ := δ / 2
  let ρ₀ : ℝ := min (δ / 2) ρ₁
  have hr₀_pos : 0 < r₀ := half_pos hδ_pos
  have hρ₀_pos : 0 < ρ₀ := lt_min (half_pos hδ_pos) hρ₁_pos
  have hbox_sub : fermiBox r₀ ρ₀ ⊆ Metric.ball 0 δ := fun z hz ↦ by
    rw [Metric.mem_ball, dist_zero_right]
    have hsq : ‖z‖ ^ 2 = ‖cylCrossProj z‖ ^ 2 + (axialCoord z) ^ 2 := by
      conv_lhs => rw [← cylCoordInsert_cylCrossProj_axialCoord hd z]
      exact norm_cylCoordInsert_sq hd _ _
    have h1 : |axialCoord z| < δ / 2 := (mem_fermiBox_iff.mp hz).1
    have h2 : ‖cylCrossProj z‖ < δ / 2 := (mem_fermiBox_iff.mp hz).2.trans_le (min_le_left _ _)
    have hsq1 : (axialCoord z) ^ 2 < (δ / 2) ^ 2 := by
      rw [← sq_abs]; exact sq_lt_sq' (by linarith [abs_nonneg (axialCoord z)]) h1
    have hsq2 : ‖cylCrossProj z‖ ^ 2 < (δ / 2) ^ 2 :=
      sq_lt_sq' (by linarith [norm_nonneg (cylCrossProj z)]) h2
    nlinarith [norm_nonneg z]
  have hbox_good := fun (z : EuclideanSpace ℝ (Fin d)) (hz : z ∈ fermiBox r₀ ρ₀) ↦
    hδ_sub (hbox_sub hz)
  have htarget_open : IsOpen (Φ '' fermiBox r₀ ρ₀) := by
    have heq : Φ '' fermiBox r₀ ρ₀ = eΦ.target ∩ eΦ.symm ⁻¹' fermiBox r₀ ρ₀ := by
      ext y; constructor
      · rintro ⟨z, hz, rfl⟩
        have hz_src := (hbox_good z hz).1
        refine ⟨eΦ.map_source hz_src, ?_⟩
        change eΦ.symm (Φ z) ∈ fermiBox r₀ ρ₀
        have hli : eΦ.symm (Φ z) = z := eΦ.left_inv hz_src
        rwa [hli]
      · rintro ⟨hy_tgt, hy_box⟩
        exact ⟨eΦ.symm y, hy_box, eΦ.right_inv hy_tgt⟩
    rw [heq]; exact eΦ.isOpen_inter_preimage_symm (isOpen_fermiBox r₀ ρ₀)
  have hleft_inv : ∀ z ∈ fermiBox r₀ ρ₀, eΦ.symm (Φ z) = z := fun z hz ↦
    eΦ.left_inv (hbox_good z hz).1
  have hright_inv : ∀ y ∈ Φ '' fermiBox r₀ ρ₀, Φ (eΦ.symm y) = y := by
    rintro y ⟨z, hz, rfl⟩; rw [hleft_inv z hz]
  have hinv_maps : ∀ y ∈ Φ '' fermiBox r₀ ρ₀, eΦ.symm y ∈ fermiBox r₀ ρ₀ := by
    rintro y ⟨z, hz, rfl⟩; rwa [hleft_inv z hz]
  have hΦ_cd : ContDiffOn ℝ ∞ Φ (fermiBox r₀ ρ₀) := fun z hz ↦
    (hΦ_smooth_at z (hbox_good z hz).2.1).contDiffWithinAt
  have hinv_cd : ContDiffOn ℝ ∞ eΦ.symm (Φ '' fermiBox r₀ ρ₀) := by
    rintro y ⟨z, hz, rfl⟩
    have hgood := hbox_good z hz
    obtain ⟨e, he, -, -⟩ := hgood.2.2.2.2
    have hy_tgt : Φ z ∈ eΦ.target := eΦ.map_source hgood.1
    have hsym_eq : eΦ.symm (Φ z) = z := hleft_inv z hz
    have hfd : HasFDerivAt Φ e.toContinuousLinearMap (eΦ.symm (Φ z)) := by
      rw [hsym_eq, he]
      exact ((hΦ_smooth_at z hgood.2.1).differentiableAt (by simp)).hasFDerivAt
    exact (eΦ.contDiffAt_symm hy_tgt hfd
      (by rw [hsym_eq]; exact hΦ_smooth_at z hgood.2.1)).contDiffWithinAt
  have hφ_sign : ∀ z ∈ fermiBox r₀ ρ₀,
      (0 < axialCoord z → φ (Φ z) < 0) ∧
      (axialCoord z = 0 → φ (Φ z) = 0) ∧
      (axialCoord z < 0 → 0 < φ (Φ z)) := fun z hz ↦ by
    let y' := cylCrossProj z
    let g : ℝ → ℝ := fun r ↦ φ (γ y' + r • ν y')
    have hg0 : g 0 = 0 := by
      simp only [g, zero_smul, add_zero]
      exact (hball_good y' (by simpa [dist_zero_right] using (hbox_good z hz).2.1)).2.2.1
    have hg_deriv : ∀ r, |r| < r₀ →
        HasDerivAt g (inner ℝ (gradient φ (γ y' + r • ν y')) (ν y')) r ∧
        inner ℝ (gradient φ (γ y' + r • ν y')) (ν y') < 0 := fun r hr ↦ by
      have hlin : HasDerivAt (fun s : ℝ ↦ γ y' + s • ν y') (ν y') r := by
        simpa using ((hasDerivAt_id r).smul_const (ν y')).const_add (γ y')
      have hd_g : HasDerivAt g (inner ℝ (gradient φ (γ y' + r • ν y')) (ν y')) r := by
        have hcomp := ((hφ.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt r hlin
        rw [gradient, InnerProductSpace.toDual_symm_apply]; exact hcomp
      have hz' : cylCoordInsert y' r ∈ fermiBox r₀ ρ₀ := mem_fermiBox_iff.mpr
        ⟨by rw [axialCoord_cylCoordInsert hd]; exact hr,
          by rw [cylCrossProj_cylCoordInsert hd]; exact (mem_fermiBox_iff.mp hz).2⟩
      have hneg := (hbox_good _ hz').2.2.2.1
      simp only [Φ, axialCoord_cylCoordInsert hd, cylCrossProj_cylCoordInsert hd] at hneg
      exact ⟨hd_g, hneg⟩
    have hg_strict : StrictAntiOn g (Ioo (-r₀) r₀) := by
      refine strictAntiOn_of_deriv_neg (convex_Ioo (-r₀) r₀)
        (fun r hr ↦ (hg_deriv r (abs_lt.mpr hr)).1.continuousAt.continuousWithinAt) fun r hr ↦ ?_
      rw [interior_Ioo] at hr
      have h1 := hg_deriv r (abs_lt.mpr hr)
      rw [h1.1.deriv]; exact h1.2
    have hgz : g (axialCoord z) = φ (Φ z) := rfl
    have hz_Ioo : axialCoord z ∈ Ioo (-r₀) r₀ := abs_lt.mp (mem_fermiBox_iff.mp hz).1
    have h0_Ioo : (0 : ℝ) ∈ Ioo (-r₀) r₀ := ⟨neg_lt_zero.mpr hr₀_pos, hr₀_pos⟩
    exact ⟨fun hpos ↦ by rw [← hgz, ← hg0]; exact hg_strict h0_Ioo hz_Ioo hpos,
      fun hzero ↦ by rw [← hgz, hzero, hg0],
      fun hneg ↦ by rw [← hgz, ← hg0]; exact hg_strict hz_Ioo h0_Ioo hneg⟩
  obtain ⟨hmem_dom, hmem_cl, hmem_fr⟩ := fermiChart_domain_iff hd hr₀_pos hopen hV hφ.continuous
    hchart (fun z hz ↦ (hΦ_smooth_at z (hbox_good z hz).2.1).continuousAt)
    (fun z hz ↦ (hbox_good z hz).2.2.1) hφ_sign
  have hΦ_fd_e0 : ∀ z ∈ fermiBox r₀ ρ₀, fderiv ℝ Φ z e₀ = ν (cylCrossProj z) := fun z hz ↦ by
    have hray : HasDerivAt (fun r : ℝ ↦ z + r • e₀) e₀ 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e₀).const_add z
    have hfd : HasFDerivAt Φ (fderiv ℝ Φ z) (z + (0 : ℝ) • e₀) := by
      simpa using ((hΦ_smooth_at z (hbox_good z hz).2.1).differentiableAt (by simp)).hasFDerivAt
    have hcomp : HasDerivAt (fun r : ℝ ↦ Φ (z + r • e₀)) (fderiv ℝ Φ z e₀) 0 := by
      simpa [Function.comp_def] using hfd.comp_hasDerivAt 0 hray
    have heq : (fun r : ℝ ↦ Φ (z + r • e₀)) = fun r ↦ Φ z + r • ν (cylCrossProj z) := by
      funext r
      have he0_ax : axialCoord e₀ = 1 := by rw [axialCoord_of_pos hd]; simp [e₀]
      have hax : axialCoord (z + r • e₀) = axialCoord z + r := by
        rw [axialCoord_add, axialCoord_smul, he0_ax, mul_one]
      have he0_cr : cylCrossProj e₀ = 0 := by
        have h1 := cylCoordInsert_zero_left hd (1 : ℝ); rw [one_smul] at h1
        change cylCrossProj (EuclideanSpace.single ⟨0, hd⟩ 1) = 0
        rw [← h1, cylCrossProj_cylCoordInsert hd]
      have hcr : cylCrossProj (z + r • e₀) = cylCrossProj z := by
        rw [cylCrossProj_add, cylCrossProj_smul, he0_cr, smul_zero, add_zero]
      simp only [Φ, hax, hcr, add_smul, add_assoc]
    have hlin : HasDerivAt (fun r : ℝ ↦ Φ z + r • ν (cylCrossProj z)) (ν (cylCrossProj z)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (ν (cylCrossProj z))).const_add (Φ z)
    rw [heq] at hcomp; exact hcomp.unique hlin
  have hΦ_fd_orth : ∀ z ∈ fermiBox r₀ ρ₀, ∀ w' : EuclideanSpace ℝ (Fin (d - 1)),
      inner ℝ (ν (cylCrossProj z)) (fderiv ℝ Φ z (cylCoordInsert w' 0)) = 0 := fun z hz w' ↦ by
    let y' := cylCrossProj z
    let r := axialCoord z
    have hy'_ball : y' ∈ Metric.ball 0 ρ₁ := by
      simpa [y', dist_zero_right] using (hbox_good z hz).2.1
    obtain ⟨hγ_orth, hν_orth⟩ := (hball_good y' hy'_ball).2.2.2.2.2.2 w'
    have hray : HasDerivAt (fun t : ℝ ↦ z + t • cylCoordInsert w' 0) (cylCoordInsert w' 0) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (cylCoordInsert w' 0)).const_add z
    have hΦd : HasFDerivAt Φ (fderiv ℝ Φ z) (z + (0 : ℝ) • cylCoordInsert w' 0) := by
      simpa using ((hΦ_smooth_at z (hbox_good z hz).2.1).differentiableAt (by simp)).hasFDerivAt
    have hcomp : HasDerivAt (fun t : ℝ ↦ Φ (z + t • cylCoordInsert w' 0))
        (fderiv ℝ Φ z (cylCoordInsert w' 0)) 0 := by
      simpa [Function.comp_def] using hΦd.comp_hasDerivAt 0 hray
    have heq : (fun t : ℝ ↦ Φ (z + t • cylCoordInsert w' 0)) =
        fun t ↦ γ (y' + t • w') + r • ν (y' + t • w') := by
      funext t
      have hax : axialCoord (z + t • cylCoordInsert w' 0) = r := by
        rw [axialCoord_add, axialCoord_smul, axialCoord_cylCoordInsert hd]; simp [r]
      have hcr : cylCrossProj (z + t • cylCoordInsert w' 0) = y' + t • w' := by
        rw [cylCrossProj_add, cylCrossProj_smul, cylCrossProj_cylCoordInsert hd]
      simp only [Φ, hax, hcr]
    have hlin : HasDerivAt (fun t : ℝ ↦ y' + t • w') w' 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w').const_add y'
    have hγd : HasFDerivAt γ (fderiv ℝ γ y') (y' + (0 : ℝ) • w') := by
      simpa using ((hball_good y' hy'_ball).1.differentiableAt (by simp)).hasFDerivAt
    have hνd : HasFDerivAt ν (fderiv ℝ ν y') (y' + (0 : ℝ) • w') := by
      simpa using ((hball_good y' hy'_ball).2.2.2.2.1.differentiableAt (by simp)).hasFDerivAt
    have hγc : HasDerivAt (fun t : ℝ ↦ γ (y' + t • w')) (fderiv ℝ γ y' w') 0 := by
      simpa [Function.comp_def] using hγd.comp_hasDerivAt 0 hlin
    have hνc : HasDerivAt (fun t : ℝ ↦ ν (y' + t • w')) (fderiv ℝ ν y' w') 0 := by
      simpa [Function.comp_def] using hνd.comp_hasDerivAt 0 hlin
    have hsum : HasDerivAt (fun t : ℝ ↦ γ (y' + t • w') + r • ν (y' + t • w'))
        (fderiv ℝ γ y' w' + r • fderiv ℝ ν y' w') 0 :=
      hγc.add (hνc.const_smul r)
    rw [heq] at hcomp
    rw [hcomp.unique hsum, inner_add_right, inner_smul_right, hγ_orth, hν_orth]; ring
  have hν_norm' : ∀ y' ∈ Metric.ball 0 ρ₀, ‖ν y'‖ = 1 := fun y' hy' ↦
    (hball_good y' (Metric.ball_subset_ball (min_le_right _ _) hy')).2.2.2.1
  have hΦ_ray : ∀ z ∈ fermiBox r₀ ρ₀, ∀ r : ℝ,
      Φ (cylCoordInsert (cylCrossProj z) r) = Φ z + (r - axialCoord z) • ν (cylCrossProj z) := by
    intro z _ r
    simp only [Φ, axialCoord_cylCoordInsert hd, cylCrossProj_cylCoordInsert hd, sub_smul]
    abel
  obtain ⟨hgrad_0, hinv_normal, hblock, hellip, hupper, hinward⟩ :=
    fermiChart_metric_and_inward hd hr₀_pos hM₁_pos hM₂_pos hlam_pos.le hlam_bound hLam_bound
      htarget_open hleft_inv hright_inv hΦ_cd hinv_cd hmem_dom hmem_fr hν_norm' hΦ_ray hΦ_fd_e0
      hΦ_fd_orth (fun z hz ↦ (hbox_good z hz).2.2.2.2)
  exact ⟨{
    basePt := y₀
    basePt_mem_frontier := hy₀
    r₀ := r₀
    ρ₀ := ρ₀
    r₀_pos := hr₀_pos
    ρ₀_pos := hρ₀_pos
    toFun := Φ
    invFun := eΦ.symm
    normalAt := ν
    toFun_zero := hΦ0
    open_target := htarget_open
    left_inv := hleft_inv
    right_inv := hright_inv
    invFun_mapsTo := hinv_maps
    contDiffOn_toFun := hΦ_cd
    contDiffOn_invFun := hinv_cd
    mem_domain_iff := hmem_dom
    mem_closure_iff := hmem_cl
    mem_frontier_iff := hmem_fr
    normalAt_norm := hν_norm'
    hasInwardUnitNormalAt_zero := hinward
    fderiv_toFun_e0 := hΦ_fd_e0
    gradient_coord0_invFun := hgrad_0
    fderiv_invFun_normalAt := hinv_normal
    metric_block_diag := hblock
    ellipticLower := lam
    ellipticUpper := Lam
    ellipticLower_pos := hlam_pos
    ellipticLower_le_upper := hlam_lt.le.trans hLam_gt.le
    metric_elliptic := hellip
    metric_upper := hupper
  }, rfl, rfl, rfl⟩

end LocalFermiCharts

end PaperLib.Analysis.NonlinearParabolicRegularity

end
