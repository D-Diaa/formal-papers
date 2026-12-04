module

public import Mathlib.Data.Matrix.Basic
public import TauCeti.Analysis.Complex.Laurent.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.Complex.Laurent.Expansion

/-!
# Annular Matrix-Valued Symbols and Doubly Infinite Block Toeplitz Matrices

Under standard Lean axioms, foundations for matrix-valued symbols on concentric annuli around the
origin and their associated doubly infinite block Toeplitz matrices over `ℂ`.

## Main declarations

- Block Laurent coefficients & block Toeplitz matrices: `blockCoeff`, `blockCoeff_def`,
  `blockCoeff_apply`, `blockCoeff_eq_circleIntegral`, `blockCoeff_zero`, `blockCoeff_one`,
  `blockCoeff_add`, `blockCoeff_congr`, `blockToeplitz`, `blockToeplitz_def`,
  `blockToeplitz_apply_mul_add`, `blockToeplitz_shift`, `blockToeplitz_one`.
- Annular analyticity, radius independence & exponential decay: `IsAnalyticOnAnnulus`,
  `isAnalyticOnAnnulus_def`, `isAnalyticOnAnnulus_iff`, `blockCoeff_radius_indep`,
  `blockToeplitz_radius_indep`, `blockCoeff_exp_decay`, `blockToeplitz_exp_decay`.
- Multiplicativity of block Toeplitz matrices: `blockCoeff_mul_hasSum`,
  `blockToeplitz_mul_hasSum`, `blockToeplitz_mul_tsum`.
- Block triangularity from disk and exterior analyticity:
  `blockCoeff_eq_zero_of_neg_of_differentiableOn_ball`,
  `blockToeplitz_eq_zero_of_div_lt_of_differentiableOn_ball`,
  `blockToeplitz_eq_zero_of_mul_le_of_lt_of_differentiableOn_ball`,
  `blockCoeff_eq_zero_of_pos_of_differentiableOn_exterior`,
  `blockToeplitz_eq_zero_of_lt_div_of_differentiableOn_exterior`,
  `blockToeplitz_eq_zero_of_lt_of_mul_le_of_differentiableOn_exterior`.
- Double contour integral representations of semi-infinite block Toeplitz sums:
  `blockToeplitz_double_contour_top`, `blockToeplitz_double_contour_bottom`.
-/

public section

open Complex Filter Metric Set
open scoped Real ENNReal Topology

namespace PaperLib.AnnularBlockToeplitz

/-! ### 1. Block Laurent Coefficients and Doubly Infinite Block Toeplitz Matrices -/

/-- The `k`-th block Laurent coefficient of a `p × p` matrix-valued symbol `A` on the circle of
radius `r` centered at the origin, defined entrywise via `TauCeti.circleLaurentCoeff`. -/
noncomputable def blockCoeff {p : ℕ} (A : ℂ → Matrix (Fin p) (Fin p) ℂ) (r : ℝ) (k : ℤ) :
    Matrix (Fin p) (Fin p) ℂ :=
  Matrix.of fun i j ↦ TauCeti.circleLaurentCoeff (fun z ↦ A z i j) 0 r k

/-- Defining matrix formula for `blockCoeff`. -/
theorem blockCoeff_def {p : ℕ} (A : ℂ → Matrix (Fin p) (Fin p) ℂ) (r : ℝ) (k : ℤ) :
    blockCoeff A r k =
      Matrix.of fun i j ↦ TauCeti.circleLaurentCoeff (fun z ↦ A z i j) 0 r k := by
  rfl

/-- Entrywise evaluation of `blockCoeff`. -/
@[simp, grind =]
theorem blockCoeff_apply {p : ℕ} (A : ℂ → Matrix (Fin p) (Fin p) ℂ) (r : ℝ) (k : ℤ)
    (i j : Fin p) :
    blockCoeff A r k i j = TauCeti.circleLaurentCoeff (fun z ↦ A z i j) 0 r k := by
  rfl

/-- Circle-integral formula for the `(i, j)` entry of `blockCoeff A r k`. -/
theorem blockCoeff_eq_circleIntegral {p : ℕ} (A : ℂ → Matrix (Fin p) (Fin p) ℂ) (r : ℝ) (k : ℤ)
    (i j : Fin p) :
    blockCoeff A r k i j =
      (2 * Real.pi * Complex.I : ℂ)⁻¹ * ∮ z in C(0, r), z ^ (-k - 1) * A z i j := by
  simp [blockCoeff_apply, TauCeti.circleLaurentCoeff_def]

/-- Every block Laurent coefficient of the zero symbol vanishes. -/
@[simp]
theorem blockCoeff_zero {p : ℕ} (r : ℝ) (k : ℤ) :
    blockCoeff (fun _ ↦ (0 : Matrix (Fin p) (Fin p) ℂ)) r k = 0 := by
  ext i j; simp

/-- For `r > 0`, the constant identity symbol has `0`-th block Laurent coefficient `1` and all
other block Laurent coefficients `0`. -/
theorem blockCoeff_one {p : ℕ} {r : ℝ} (hr : 0 < r) (k : ℤ) :
    blockCoeff (fun _ ↦ (1 : Matrix (Fin p) (Fin p) ℂ)) r k = if k = 0 then 1 else 0 := by
  ext i j
  have h := TauCeti.circleLaurentCoeff_sub_zpow_smul ((1 : Matrix (Fin p) (Fin p) ℂ) i j) 0 hr 0 k
  simp only [sub_zero, zpow_zero, one_smul] at h
  rw [blockCoeff_apply, h]; split_ifs <;> rfl

/-- Additivity of `blockCoeff` for symbols whose entries are circle-integrable on `C(0, r)`. -/
theorem blockCoeff_add {p : ℕ} {A₁ A₂ : ℂ → Matrix (Fin p) (Fin p) ℂ} {r : ℝ}
    (hA₁ : ∀ i j : Fin p, CircleIntegrable (fun z ↦ A₁ z i j) 0 r)
    (hA₂ : ∀ i j : Fin p, CircleIntegrable (fun z ↦ A₂ z i j) 0 r) (k : ℤ) :
    blockCoeff (fun z ↦ A₁ z + A₂ z) r k = blockCoeff A₁ r k + blockCoeff A₂ r k := by
  ext i j; exact TauCeti.circleLaurentCoeff_add (hA₁ i j) (hA₂ i j) k

/-- Congruence of `blockCoeff` for symbols agreeing on `Metric.sphere 0 r` (`0 ≤ r`). -/
theorem blockCoeff_congr {p : ℕ} {A₁ A₂ : ℂ → Matrix (Fin p) (Fin p) ℂ} {r : ℝ}
    (hr : 0 ≤ r) (hA : Set.EqOn A₁ A₂ (Metric.sphere 0 r)) (k : ℤ) :
    blockCoeff A₁ r k = blockCoeff A₂ r k := by
  ext i j
  exact TauCeti.circleLaurentCoeff_congr hr (fun z hz ↦ congrFun (congrFun (hA hz) i) j) k

/-- The doubly infinite block Toeplitz matrix of a `p × p` symbol `A` (`p ≠ 0`) on `|z| = r`,
defined via Euclidean division by `p`: the `(p * x + j₁, p * y + j₂)` entry equals
`(blockCoeff A r (y - x)) j₁ j₂`. -/
noncomputable def blockToeplitz {p : ℕ} [NeZero p]
    (A : ℂ → Matrix (Fin p) (Fin p) ℂ) (r : ℝ) (u v : ℤ) : ℂ :=
  blockCoeff A r (v / (p : ℤ) - u / (p : ℤ))
    ⟨(u % (p : ℤ)).toNat,
      (Int.toNat_lt (Int.emod_nonneg u (Nat.cast_ne_zero.mpr (NeZero.ne p)))).mpr
        (Int.emod_lt_of_pos u (Nat.cast_pos.mpr (NeZero.pos p)))⟩
    ⟨(v % (p : ℤ)).toNat,
      (Int.toNat_lt (Int.emod_nonneg v (Nat.cast_ne_zero.mpr (NeZero.ne p)))).mpr
        (Int.emod_lt_of_pos v (Nat.cast_pos.mpr (NeZero.pos p)))⟩

/-- Defining formula for `blockToeplitz` in terms of Euclidean division and remainder by `p`. -/
theorem blockToeplitz_def {p : ℕ} [NeZero p]
    (A : ℂ → Matrix (Fin p) (Fin p) ℂ) (r : ℝ) (u v : ℤ) :
    blockToeplitz A r u v =
      blockCoeff A r (v / (p : ℤ) - u / (p : ℤ))
        ⟨(u % (p : ℤ)).toNat,
          (Int.toNat_lt (Int.emod_nonneg u (Nat.cast_ne_zero.mpr (NeZero.ne p)))).mpr
            (Int.emod_lt_of_pos u (Nat.cast_pos.mpr (NeZero.pos p)))⟩
        ⟨(v % (p : ℤ)).toNat,
          (Int.toNat_lt (Int.emod_nonneg v (Nat.cast_ne_zero.mpr (NeZero.ne p)))).mpr
            (Int.emod_lt_of_pos v (Nat.cast_pos.mpr (NeZero.pos p)))⟩ := by
  rfl

private lemma ediv_mul_add_fin {p : ℕ} [NeZero p] (x : ℤ) (j : Fin p) :
    ((p : ℤ) * x + (j.1 : ℤ)) / (p : ℤ) = x := by
  rw [Int.mul_add_ediv_left _ _ (Nat.cast_ne_zero.mpr (NeZero.ne p)),
    Int.ediv_eq_zero_of_lt (Nat.cast_nonneg _) (Nat.cast_lt.mpr j.2), add_zero]

private lemma emod_mul_add_fin {p : ℕ} (x : ℤ) (j : Fin p) :
    ((p : ℤ) * x + (j.1 : ℤ)) % (p : ℤ) = (j.1 : ℤ) := by
  rw [Int.mul_add_emod_self_left, Int.emod_eq_of_lt (Nat.cast_nonneg _) (Nat.cast_lt.mpr j.2)]

/-- Block evaluation of `blockToeplitz` at Euclidean coordinates `p * x + j₁` and `p * y + j₂`. -/
@[simp]
theorem blockToeplitz_apply_mul_add {p : ℕ} [NeZero p]
    (A : ℂ → Matrix (Fin p) (Fin p) ℂ) (r : ℝ) (x y : ℤ) (j₁ j₂ : Fin p) :
    blockToeplitz A r ((p : ℤ) * x + (j₁.1 : ℤ)) ((p : ℤ) * y + (j₂.1 : ℤ)) =
      blockCoeff A r (y - x) j₁ j₂ := by
  rw [blockToeplitz_def]
  simp only [ediv_mul_add_fin, emod_mul_add_fin, Int.toNat_natCast, Fin.eta]

/-- Shift invariance of `blockToeplitz` by multiples of the block size `p`. -/
theorem blockToeplitz_shift {p : ℕ} [NeZero p]
    (A : ℂ → Matrix (Fin p) (Fin p) ℂ) (r : ℝ) (u v m : ℤ) :
    blockToeplitz A r (u + (p : ℤ) * m) (v + (p : ℤ) * m) = blockToeplitz A r u v := by
  have hp : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  rw [blockToeplitz_def, blockToeplitz_def]
  have hdiv : (v + (p : ℤ) * m) / (p : ℤ) - (u + (p : ℤ) * m) / (p : ℤ) =
      v / (p : ℤ) - u / (p : ℤ) := by
    rw [Int.add_mul_ediv_left _ _ hp, Int.add_mul_ediv_left _ _ hp]; ring
  simp only [hdiv, Int.add_mul_emod_self_left]

/-- For `r > 0`, the block Toeplitz matrix of the constant identity symbol is the Kronecker delta
on `ℤ × ℤ`. -/
theorem blockToeplitz_one {p : ℕ} [NeZero p] {r : ℝ} (hr : 0 < r) (u v : ℤ) :
    blockToeplitz (fun _ ↦ (1 : Matrix (Fin p) (Fin p) ℂ)) r u v = if u = v then 1 else 0 := by
  have hp : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  rw [blockToeplitz_def, blockCoeff_one hr]
  have huv_iff : u = v ↔
      v / (p : ℤ) - u / (p : ℤ) = 0 ∧ (u % (p : ℤ)).toNat = (v % (p : ℤ)).toNat := by
    have hu := Int.mul_ediv_add_emod u (p : ℤ); have hv := Int.mul_ediv_add_emod v (p : ℤ)
    have := Int.emod_nonneg u hp; have := Int.emod_nonneg v hp
    refine ⟨by rintro rfl; exact ⟨sub_self _, rfl⟩, fun ⟨_hd, _hm⟩ ↦ ?_⟩
    rw [← hu, ← hv, show u / (p : ℤ) = v / (p : ℤ) by omega,
      show u % (p : ℤ) = v % (p : ℤ) by omega]
  by_cases h1 : v / (p : ℤ) - u / (p : ℤ) = 0
  · rw [ite_eq_left h1, Matrix.one_apply]
    by_cases h2 : u = v
    · rw [ite_eq_left h2, ite_eq_left (Fin.ext (huv_iff.mp h2).2)]
    · rw [ite_eq_right h2, ite_eq_right fun hm ↦ h2 (huv_iff.mpr ⟨h1, congrArg Fin.val hm⟩)]
  · rw [ite_eq_right h1, Matrix.zero_apply, ite_eq_right fun h2 ↦ h1 (huv_iff.mp h2).1]

/-! ### 2. Annular Analyticity, Radius Independence, and Exponential Decay -/

/-- A `p × p` matrix-valued symbol `A` is analytic on `{z | r₁ < ‖z‖ ∧ ‖z‖ < r₂}` if every entry is
complex-differentiable on that open annulus. -/
def IsAnalyticOnAnnulus {p : ℕ} (A : ℂ → Matrix (Fin p) (Fin p) ℂ) (r₁ r₂ : ℝ) : Prop :=
  ∀ i j : Fin p, DifferentiableOn ℂ (fun z ↦ A z i j) {z : ℂ | r₁ < ‖z‖ ∧ ‖z‖ < r₂}

/-- Defining formula for `IsAnalyticOnAnnulus`. -/
theorem isAnalyticOnAnnulus_def {p : ℕ} (A : ℂ → Matrix (Fin p) (Fin p) ℂ) (r₁ r₂ : ℝ) :
    IsAnalyticOnAnnulus A r₁ r₂ =
      ∀ i j : Fin p, DifferentiableOn ℂ (fun z ↦ A z i j) {z : ℂ | r₁ < ‖z‖ ∧ ‖z‖ < r₂} := by
  rfl

/-- Unbundled characterization of `IsAnalyticOnAnnulus`. -/
@[grind =]
theorem isAnalyticOnAnnulus_iff {p : ℕ} {A : ℂ → Matrix (Fin p) (Fin p) ℂ} {r₁ r₂ : ℝ} :
    IsAnalyticOnAnnulus A r₁ r₂ ↔
      ∀ i j : Fin p, DifferentiableOn ℂ (fun z ↦ A z i j) {z : ℂ | r₁ < ‖z‖ ∧ ‖z‖ < r₂} := by
  exact Iff.rfl

private lemma eball_sdiff_closedBall_eq_annulus (r₁ r₂ : ℝ) :
    Metric.eball (0 : ℂ) (ENNReal.ofReal r₂) \ Metric.closedBall 0 r₁ =
      {z : ℂ | r₁ < ‖z‖ ∧ ‖z‖ < r₂} := by
  ext z
  simp only [Set.mem_sdiff, Metric.mem_eball, Metric.mem_closedBall, Set.mem_ofPred_eq,
    edist_dist, dist_zero_right, not_le]
  rcases le_or_gt r₂ 0 with hr₂ | hr₂
  · rw [ENNReal.ofReal_eq_zero.mpr hr₂]
    exact ⟨fun h ↦ absurd h.1 not_lt_zero, fun h ↦ by linarith [norm_nonneg z]⟩
  · rw [ENNReal.ofReal_lt_ofReal_iff hr₂, and_comm]

private lemma eball_top_sdiff_closedBall_eq_exterior (r₀ : ℝ) :
    Metric.eball (0 : ℂ) ⊤ \ Metric.closedBall 0 r₀ = {z : ℂ | r₀ < ‖z‖} := by
  ext z; simp [Metric.mem_closedBall, dist_zero_right]

private lemma sphere_subset_annulus {r₁ r₂ r : ℝ} (hr₁ : r₁ < r) (hr₂ : r < r₂) :
    Metric.sphere (0 : ℂ) r ⊆ {z : ℂ | r₁ < ‖z‖ ∧ ‖z‖ < r₂} := fun z hz ↦ by
  rw [Metric.mem_sphere, dist_zero_right] at hz; exact ⟨hz ▸ hr₁, hz ▸ hr₂⟩

private lemma exists_bound_on_sphere {f : ℂ → ℂ} {r : ℝ}
    (hf : ContinuousOn f (Metric.sphere 0 r)) :
    ∃ M ≥ 0, ∀ z ∈ Metric.sphere (0 : ℂ) r, ‖f z‖ ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_sphere (0 : ℂ) r).exists_bound_of_continuousOn hf
  exact ⟨max M 0, le_max_right _ _, fun z hz ↦ (hM z hz).trans (le_max_left _ _)⟩

/-- Radius independence of block Laurent coefficients for symbols analytic on an open annulus. -/
theorem blockCoeff_radius_indep {p : ℕ} {A : ℂ → Matrix (Fin p) (Fin p) ℂ} {r₁ r₂ r r' : ℝ}
    (hr₁ : 0 ≤ r₁) (hr : r₁ < r) (hr₂ : r < r₂) (hr' : r₁ < r') (hr'₂ : r' < r₂)
    (hA : IsAnalyticOnAnnulus A r₁ r₂) (k : ℤ) :
    blockCoeff A r k = blockCoeff A r' k := by
  have hr₂_pos : 0 < r₂ := by linarith
  have hopen : IsOpen (Metric.eball (0 : ℂ) (ENNReal.ofReal r₂) \ Metric.closedBall 0 r₁) :=
    Metric.isOpen_eball.sdiff Metric.isClosed_closedBall
  ext i j
  have hdiff : DifferentiableOn ℂ (fun z ↦ A z i j)
      (Metric.eball 0 (ENNReal.ofReal r₂) \ Metric.closedBall 0 r₁) :=
    (eball_sdiff_closedBall_eq_annulus r₁ r₂).symm ▸ hA i j
  exact TauCeti.circleLaurentCoeff_eq_of_differentiable_on_open_annulus_off_countable hr₁ hr hr'
    ((ENNReal.ofReal_lt_ofReal_iff hr₂_pos).mpr hr₂)
    ((ENNReal.ofReal_lt_ofReal_iff hr₂_pos).mpr hr'₂)
    Set.countable_empty hdiff.continuousOn
    (fun z hz ↦ (hdiff z hz.1).differentiableAt (hopen.mem_nhds hz.1)) k

/-- Radius independence of block Toeplitz matrices for symbols analytic on an open annulus. -/
theorem blockToeplitz_radius_indep {p : ℕ} [NeZero p] {A : ℂ → Matrix (Fin p) (Fin p) ℂ}
    {r₁ r₂ r r' : ℝ} (hr₁ : 0 ≤ r₁) (hr : r₁ < r) (hr₂ : r < r₂) (hr' : r₁ < r')
    (hr'₂ : r' < r₂) (hA : IsAnalyticOnAnnulus A r₁ r₂) (u v : ℤ) :
    blockToeplitz A r u v = blockToeplitz A r' u v := by
  simp only [blockToeplitz_def, blockCoeff_radius_indep hr₁ hr hr₂ hr' hr'₂ hA]

/-- Cauchy exponential decay estimate for the block Laurent coefficients of a symbol analytic on
`{z | r₁ < ‖z‖ ∧ ‖z‖ < r₂}`, evaluated against any radius `r₀ ∈ (r₁, r₂)`. -/
theorem blockCoeff_exp_decay {p : ℕ} {A : ℂ → Matrix (Fin p) (Fin p) ℂ} {r₁ r₂ r r₀ : ℝ}
    (hr₁ : 0 ≤ r₁) (hr : r₁ < r) (hr₂ : r < r₂) (hr₀₁ : r₁ < r₀) (hr₀₂ : r₀ < r₂)
    (hA : IsAnalyticOnAnnulus A r₁ r₂) :
    ∃ C ≥ 0, ∀ k : ℤ, ∀ i j : Fin p, ‖blockCoeff A r k i j‖ ≤ C * r₀ ^ (-k) := by
  choose M hM_nonneg hM_le using fun i j : Fin p ↦
    exists_bound_on_sphere ((hA i j).continuousOn.mono (sphere_subset_annulus hr₀₁ hr₀₂))
  refine ⟨∑ i : Fin p, ∑ j : Fin p, M i j,
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hM_nonneg i j, fun k i j ↦ ?_⟩
  rw [blockCoeff_radius_indep hr₁ hr hr₂ hr₀₁ hr₀₂ hA k, blockCoeff_apply]
  refine TauCeti.norm_circleLaurentCoeff_le (hr₁.trans_lt hr₀₁).le (fun z hz ↦ ?_) k
  have h1 : M i j ≤ ∑ j' : Fin p, M i j' :=
    Finset.single_le_sum (fun j' _ ↦ hM_nonneg i j') (Finset.mem_univ j)
  have h2 : (∑ j' : Fin p, M i j') ≤ ∑ i' : Fin p, ∑ j' : Fin p, M i' j' :=
    Finset.single_le_sum (fun i' _ ↦ Finset.sum_nonneg fun j' _ ↦ hM_nonneg i' j')
      (Finset.mem_univ i)
  exact (hM_le i j z hz).trans (h1.trans h2)

/-- Entrywise exponential decay in `|u - v|` of `blockToeplitz A 1` for a symbol `A` analytic on an
open annulus around the unit circle (`0 ≤ r₁ < 1 < r₂`). -/
theorem blockToeplitz_exp_decay {p : ℕ} [NeZero p] {A : ℂ → Matrix (Fin p) (Fin p) ℂ}
    {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₁_lt : r₁ < 1) (hr₂ : 1 < r₂)
    (hA : IsAnalyticOnAnnulus A r₁ r₂) :
    ∃ R ≥ 0, ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧
      ∀ u v : ℤ, ‖blockToeplitz A 1 u v‖ ≤ R * ρ ^ (u - v).natAbs := by
  let rLo : ℝ := (r₁ + 1) / 2; let rHi : ℝ := (1 + r₂) / 2
  obtain ⟨CHi, hCHi_nonneg, hCHi⟩ := blockCoeff_exp_decay hr₁ hr₁_lt hr₂ (r₀ := rHi)
    (by dsimp [rHi]; linarith) (by dsimp [rHi]; linarith) hA
  obtain ⟨CLo, _, hCLo⟩ := blockCoeff_exp_decay hr₁ hr₁_lt hr₂ (r₀ := rLo)
    (by dsimp [rLo]; linarith) (by dsimp [rLo]; linarith) hA
  let C : ℝ := max CHi CLo; let q : ℝ := max rLo rHi⁻¹
  have hC_nonneg : 0 ≤ C := hCHi_nonneg.trans (le_max_left _ _)
  have hq_pos : 0 < q := (by dsimp [rLo]; linarith : 0 < rLo).trans_le (le_max_left _ _)
  have hq_lt1 : q < 1 :=
    max_lt (by dsimp [rLo]; linarith) (inv_lt_one_of_one_lt₀ (by dsimp [rHi]; linarith))
  have hcoeff : ∀ k : ℤ, ∀ i j : Fin p, ‖blockCoeff A 1 k i j‖ ≤ C * q ^ k.natAbs := fun k i j ↦ by
    rcases le_or_gt 0 k with hk | hk
    · calc ‖blockCoeff A 1 k i j‖ ≤ CHi * rHi ^ (-k) := hCHi k i j
        _ = CHi * (rHi⁻¹) ^ k.natAbs := by
            rw [zpow_neg, ← inv_zpow, ← zpow_natCast, Int.natAbs_of_nonneg hk]
        _ ≤ C * q ^ k.natAbs := by gcongr; exacts [le_max_left _ _, le_max_right _ _]
    · calc ‖blockCoeff A 1 k i j‖ ≤ CLo * rLo ^ (-k) := hCLo k i j
        _ = CLo * rLo ^ k.natAbs := by
            rw [show -k = (k.natAbs : ℤ) by have := Int.ofNat_natAbs_of_nonpos hk.le; omega,
              zpow_natCast]
        _ ≤ C * q ^ k.natAbs := by gcongr; exacts [le_max_right _ _, le_max_left _ _]
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (NeZero.pos p)
  let ρ : ℝ := q ^ ((p : ℝ)⁻¹)
  have hρ_pos : 0 < ρ := Real.rpow_pos_of_pos hq_pos _
  have hρ_lt1 : ρ < 1 := Real.rpow_lt_one hq_pos.le hq_lt1 (inv_pos.mpr hp_pos)
  have hρ_pow : ρ ^ p = q := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hq_pos.le, inv_mul_cancel₀ hp_pos.ne', Real.rpow_one]
  refine ⟨C * q⁻¹, mul_nonneg hC_nonneg (inv_nonneg.mpr hq_pos.le), ρ, hρ_pos, hρ_lt1, fun u v ↦ ?_⟩
  rw [blockToeplitz_def]; set k : ℤ := v / (p : ℤ) - u / (p : ℤ)
  have hnat : (u - v).natAbs ≤ p * k.natAbs + p := by
    have hpz : (0 : ℤ) < p := Nat.cast_pos.mpr (NeZero.pos p)
    have hdiff : u - v = (p : ℤ) * (-k) + (u % (p : ℤ) - v % (p : ℤ)) := by
      dsimp [k]; linarith [Int.mul_ediv_add_emod u (p : ℤ), Int.mul_ediv_add_emod v (p : ℤ)]
    have hrem : |u % (p : ℤ) - v % (p : ℤ)| ≤ (p : ℤ) := by
      have := Int.emod_nonneg u hpz.ne'; have := Int.emod_lt_of_pos u hpz
      have := Int.emod_nonneg v hpz.ne'; have := Int.emod_lt_of_pos v hpz; rw [abs_le]; omega
    have h1 := hdiff ▸ abs_add_le ((p : ℤ) * (-k)) (u % (p : ℤ) - v % (p : ℤ))
    rw [abs_mul, abs_of_pos hpz, abs_neg] at h1
    exact Nat.cast_le.mp (show ((u - v).natAbs : ℤ) ≤ ((p * k.natAbs + p : ℕ) : ℤ) by
      push_cast; linarith)
  calc ‖blockCoeff A 1 k _ _‖ ≤ C * q ^ k.natAbs := hcoeff k _ _
    _ = C * q⁻¹ * ρ ^ (p * k.natAbs + p) := by
        rw [pow_add, pow_mul, hρ_pow]; field_simp [hq_pos.ne']
    _ ≤ C * q⁻¹ * ρ ^ (u - v).natAbs :=
        mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hρ_pos.le hρ_lt1.le hnat)
          (mul_nonneg hC_nonneg (inv_nonneg.mpr hq_pos.le))

/-! ### 3. Multiplicativity of Block Toeplitz Matrices -/

private lemma continuous_circleIntegrand_zpow {r : ℝ} (hr : 0 < r) {h : ℂ → ℂ}
    (hh : ContinuousOn h (Metric.sphere 0 r)) (n : ℤ) :
    Continuous
      (fun θ : ℝ ↦ deriv (circleMap 0 r) θ • ((circleMap 0 r θ) ^ n * h (circleMap 0 r θ))) := by
  have hd : Continuous (deriv (circleMap 0 r)) := by
    rw [funext (deriv_circleMap 0 r)]; fun_prop
  have hz : Continuous (fun θ : ℝ ↦ (circleMap 0 r θ) ^ n) :=
    (continuous_circleMap 0 r).zpow₀ n fun θ ↦ Or.inl (circleMap_ne_center hr.ne')
  exact hd.smul (hz.mul (hh.comp_continuous (continuous_circleMap 0 r)
    (fun θ ↦ circleMap_mem_sphere 0 hr.le θ)))

private lemma hasSum_circleLaurentCoeff_mul_of_hasSum_inner {ι : Type*} [Countable ι]
    {f I : ℂ → ℂ} {r : ℝ} (hr : 0 < r) (hf : ContinuousOn f (Metric.sphere 0 r))
    {k : ι → ℤ} {c : ι → ℂ} {s : ℂ} (hs : s ≠ 0)
    (hinner : ∀ w ∈ Metric.sphere (0 : ℂ) r,
      HasSum (fun l : ι ↦ w ^ (-k l - 1) * f w * c l) (s * I w))
    {u : ι → ℝ} (hu : Summable u)
    (hbound : ∀ l : ι, ∀ w ∈ Metric.sphere (0 : ℂ) r, ‖w ^ (-k l - 1) * f w * c l‖ ≤ u l) :
    HasSum (fun l : ι ↦ TauCeti.circleLaurentCoeff f 0 r (k l) * c l)
      ((2 * Real.pi * Complex.I : ℂ)⁻¹ * s * ∮ w in C(0, r), I w) ∧
    CircleIntegrable I 0 r := by
  constructor
  · have hsum_int : HasSum
        (fun l : ι ↦ ∮ w in C(0, r), w ^ (-k l - 1) * f w * c l) (∮ w in C(0, r), s * I w) := by
      refine intervalIntegral.hasSum_integral_of_dominated_convergence
          (fun l _ ↦ r * u l) (fun l ↦ ?_) (fun l ↦ ?_)
          (Eventually.of_forall fun _ _ ↦ hu.mul_left r) intervalIntegrable_const
          (Eventually.of_forall fun θ _ ↦
            (hinner _ (circleMap_mem_sphere 0 hr.le θ)).const_smul _)
      · exact ((continuous_circleIntegrand_zpow hr (hf.mul (continuousOn_const (c := c l)))
          (-k l - 1)).congr fun θ ↦ by simp only [Pi.mul_apply, smul_eq_mul]; ring
          ).aestronglyMeasurable
      · refine Eventually.of_forall fun θ _ ↦ ?_
        rw [norm_smul, show ‖deriv (circleMap 0 r) θ‖ = r by simp [deriv_circleMap, abs_of_pos hr]]
        exact mul_le_mul_of_nonneg_left (hbound l _ (circleMap_mem_sphere 0 hr.le θ)) hr.le
    have hscaled := hsum_int.mul_left (2 * Real.pi * Complex.I : ℂ)⁻¹
    rw [circleIntegral.integral_const_mul, ← mul_assoc] at hscaled
    refine hscaled.congr_fun fun l ↦ ?_
    have hpull : (∮ w in C(0, r), w ^ (-k l - 1) * f w * c l) =
        (∮ w in C(0, r), w ^ (-k l - 1) * f w) * c l := by
      simpa only [smul_eq_mul] using
        circleIntegral.integral_smul_const (fun w : ℂ ↦ w ^ (-k l - 1) * f w) (c l) 0 r
    rw [hpull, ← mul_assoc, TauCeti.circleLaurentCoeff_def]; simp only [sub_zero, smul_eq_mul]
  · have hcont_tsum : ContinuousOn
        (fun w ↦ ∑' l : ι, w ^ (-k l - 1) * f w * c l) (Metric.sphere 0 r) :=
      continuousOn_tsum (fun l ↦ ((continuousOn_id.zpow₀ _ fun w hw ↦ by
        rw [Metric.mem_sphere, dist_zero_right] at hw
        exact Or.inl (norm_ne_zero_iff.mp (by dsimp only [id_eq]; exact hw ▸ hr.ne'))).mul
        hf).mul continuousOn_const) hu hbound
    exact (((continuousOn_const (c := s⁻¹)).mul hcont_tsum).congr fun w hw ↦ by
      dsimp only [Pi.mul_apply]
      rw [(hinner w hw).tsum_eq, ← mul_assoc, inv_mul_cancel₀ hs, one_mul]).circleIntegrable hr.le

private lemma circleLaurentCoeff_mul_hasSum {f g : ℂ → ℂ} {r₁ r₂ r : ℝ}
    (hr₁ : 0 ≤ r₁) (hr : r₁ < r) (hr₂ : r < r₂)
    (hf : DifferentiableOn ℂ f {z : ℂ | r₁ < ‖z‖ ∧ ‖z‖ < r₂})
    (hg : DifferentiableOn ℂ g {z : ℂ | r₁ < ‖z‖ ∧ ‖z‖ < r₂}) (m : ℤ) :
    HasSum
      (fun k : ℤ ↦ TauCeti.circleLaurentCoeff f 0 r k *
        TauCeti.circleLaurentCoeff g 0 r (m - k))
      (TauCeti.circleLaurentCoeff (fun z ↦ f z * g z) 0 r m) := by
  have hr_pos : 0 < r := hr₁.trans_lt hr
  have hrr₂ : ENNReal.ofReal r < ENNReal.ofReal r₂ :=
    (ENNReal.ofReal_lt_ofReal_iff (hr_pos.trans hr₂)).mpr hr₂
  have hfL := (show DifferentiableOn ℂ f
      (Metric.eball 0 (ENNReal.ofReal r₂) \ Metric.closedBall 0 r₁) from
    (eball_sdiff_closedBall_eq_annulus r₁ r₂).symm ▸ hf).hasLaurentSeriesOnAnnulus hr₁ hr hrr₂
  have hg_cont : ContinuousOn g (Metric.sphere 0 r) :=
    hg.continuousOn.mono (sphere_subset_annulus hr hr₂)
  obtain ⟨M, _, hM⟩ := exists_bound_on_sphere hg_cont
  have hres := (hasSum_circleLaurentCoeff_mul_of_hasSum_inner hr_pos hg_cont
    (k := fun k : ℤ ↦ m - k) (c := TauCeti.circleLaurentCoeff f 0 r)
    (I := fun z ↦ z ^ (-m - 1) * (f z * g z)) (s := 1) one_ne_zero
    (fun z hz ↦ by
      have hz_ne : z ≠ 0 := by
        rw [Metric.mem_sphere, dist_zero_right] at hz; exact norm_ne_zero_iff.mp (hz ▸ hr_pos.ne')
      have hfz := hfL.hasSum ((eball_sdiff_closedBall_eq_annulus r₁ r₂).symm ▸
        sphere_subset_annulus hr hr₂ hz)
      simp only [sub_zero, smul_eq_mul] at hfz; rw [one_mul]
      refine ((hfz.mul_right (g z)).mul_left (z ^ (-m - 1))).congr_fun fun k ↦ ?_
      rw [show z ^ (-(m - k) - 1) = z ^ (-m - 1) * z ^ k by
        rw [← zpow_add₀ hz_ne]; congr 1; ring]; ring)
    ((hfL.summable_norm_mul_zpow hr hrr₂).mul_left (r ^ (-m - 1) * M))
    (fun k z hz ↦ by
      have hz_norm : ‖z‖ = r := by simpa [Metric.mem_sphere, dist_zero_right] using hz
      rw [norm_mul, norm_mul, norm_zpow, hz_norm,
        show r ^ (-(m - k) - 1) = r ^ (-m - 1) * r ^ k by
          rw [← zpow_add₀ hr_pos.ne']; congr 1; ring]
      calc r ^ (-m - 1) * r ^ k * ‖g z‖ * ‖TauCeti.circleLaurentCoeff f 0 r k‖
          ≤ r ^ (-m - 1) * r ^ k * M * ‖TauCeti.circleLaurentCoeff f 0 r k‖ := by
            gcongr; exact hM z hz
        _ = r ^ (-m - 1) * M * (‖TauCeti.circleLaurentCoeff f 0 r k‖ * r ^ k) := by ring)).1
  rw [mul_one] at hres; rw [TauCeti.circleLaurentCoeff_def]; simp only [sub_zero, smul_eq_mul]
  exact hres.congr_fun fun k ↦ mul_comm _ _

private lemma blockCoeff_mul_eq_sum {p : ℕ} {A₁ A₂ : ℂ → Matrix (Fin p) (Fin p) ℂ} {r₁ r₂ r : ℝ}
    (hr₁ : 0 ≤ r₁) (hr : r₁ < r) (hr₂ : r < r₂)
    (hA₁ : IsAnalyticOnAnnulus A₁ r₁ r₂) (hA₂ : IsAnalyticOnAnnulus A₂ r₁ r₂)
    (m : ℤ) (i j : Fin p) :
    blockCoeff (fun z ↦ A₁ z * A₂ z) r m i j =
      ∑ l : Fin p, TauCeti.circleLaurentCoeff (fun z ↦ A₁ z i l * A₂ z l j) 0 r m := by
  have hr_pos : 0 < r := hr₁.trans_lt hr
  have h0 : (0 : ℂ) ∉ Metric.sphere (0 : ℂ) |r| := by simpa [eq_comm] using hr_pos.ne'
  have hci : ∀ l ∈ (Finset.univ : Finset (Fin p)),
      CircleIntegrable (fun z ↦ A₁ z i l * A₂ z l j) 0 r := fun l _ ↦
    (((hA₁ i l).continuousOn.mul (hA₂ l j).continuousOn).mono
      (sphere_subset_annulus hr hr₂)).circleIntegrable hr_pos.le
  simp only [blockCoeff_apply, TauCeti.circleLaurentCoeff_def, sub_zero, smul_eq_mul,
    Matrix.mul_apply, ← Finset.mul_sum]
  congr 1; simp_rw [Finset.mul_sum]
  simpa only [sub_zero, smul_eq_mul] using
    circleIntegral.integral_fun_sum fun l hl ↦ (hci l hl).sub_zpow_smul (-m - 1) h0

/-- Cauchy-product formula for the block Laurent coefficients of a pointwise matrix product of
annular analytic symbols. -/
theorem blockCoeff_mul_hasSum {p : ℕ} {A₁ A₂ : ℂ → Matrix (Fin p) (Fin p) ℂ} {r₁ r₂ r : ℝ}
    (hr₁ : 0 ≤ r₁) (hr : r₁ < r) (hr₂ : r < r₂)
    (hA₁ : IsAnalyticOnAnnulus A₁ r₁ r₂) (hA₂ : IsAnalyticOnAnnulus A₂ r₁ r₂)
    (m : ℤ) (i j : Fin p) :
    HasSum (fun k : ℤ ↦ (blockCoeff A₁ r k * blockCoeff A₂ r (m - k)) i j)
      (blockCoeff (fun z ↦ A₁ z * A₂ z) r m i j) := by
  rw [blockCoeff_mul_eq_sum hr₁ hr hr₂ hA₁ hA₂ m i j]
  simpa only [Matrix.mul_apply, blockCoeff_apply] using
    hasSum_sum fun l _ ↦ circleLaurentCoeff_mul_hasSum hr₁ hr hr₂ (hA₁ i l) (hA₂ l j) m

/-- Entrywise absolute convergence of the doubly infinite product `blockToeplitz A₁ r ·
blockToeplitz A₂ r` to `blockToeplitz (fun z ↦ A₁ z * A₂ z) r` for annular analytic symbols. -/
theorem blockToeplitz_mul_hasSum {p : ℕ} [NeZero p] {A₁ A₂ : ℂ → Matrix (Fin p) (Fin p) ℂ}
    {r₁ r₂ r : ℝ} (hr₁ : 0 ≤ r₁) (hr : r₁ < r) (hr₂ : r < r₂)
    (hA₁ : IsAnalyticOnAnnulus A₁ r₁ r₂) (hA₂ : IsAnalyticOnAnnulus A₂ r₁ r₂) (u v : ℤ) :
    HasSum (fun w : ℤ ↦ blockToeplitz A₁ r u w * blockToeplitz A₂ r w v)
      (blockToeplitz (fun z ↦ A₁ z * A₂ z) r u v) := by
  have hp : (0 : ℤ) < p := Nat.cast_pos.mpr (NeZero.pos p)
  let modFin : ℤ → Fin p := fun w ↦
    ⟨(w % (p : ℤ)).toNat, (Int.toNat_lt (Int.emod_nonneg w hp.ne')).mpr (Int.emod_lt_of_pos w hp)⟩
  have hdecomp : ∀ w : ℤ, w = (p : ℤ) * (w / (p : ℤ)) + ((modFin w).1 : ℤ) := fun w ↦ by
    dsimp [modFin]
    rw [Int.toNat_of_nonneg (Int.emod_nonneg w hp.ne'), Int.mul_ediv_add_emod]
  let x : ℤ := u / (p : ℤ); let y : ℤ := v / (p : ℤ)
  let j₁ : Fin p := modFin u; let j₂ : Fin p := modFin v
  let e : ℤ × Fin p ≃ ℤ :=
    { toFun := fun kl ↦ (p : ℤ) * (kl.1 + x) + (kl.2.1 : ℤ)
      invFun := fun w ↦ (w / (p : ℤ) - x, modFin w)
      left_inv := fun ⟨k, l⟩ ↦ Prod.ext (by dsimp; rw [ediv_mul_add_fin, add_sub_cancel_right])
        (Fin.ext (by dsimp [modFin]; rw [emod_mul_add_fin, Int.toNat_natCast]))
      right_inv := fun w ↦ by dsimp; rw [sub_add_cancel, ← hdecomp w] }
  rw [← e.hasSum_iff]
  have hterm : ∀ kl : ℤ × Fin p,
      blockToeplitz A₁ r u (e kl) * blockToeplitz A₂ r (e kl) v =
        blockCoeff A₁ r kl.1 j₁ kl.2 * blockCoeff A₂ r ((y - x) - kl.1) kl.2 j₂ := fun ⟨k, l⟩ ↦ by
    dsimp [e]; conv_lhs => rw [hdecomp u, hdecomp v]
    rw [blockToeplitz_apply_mul_add, blockToeplitz_apply_mul_add]; congr 2 <;> ring
  simp only [Function.comp_def, hterm]
  have hrhs : blockToeplitz (fun z ↦ A₁ z * A₂ z) r u v =
      ∑ l : Fin p, TauCeti.circleLaurentCoeff (fun z ↦ A₁ z j₁ l * A₂ z l j₂) 0 r (y - x) := by
    conv_lhs => rw [hdecomp u, hdecomp v]
    rw [blockToeplitz_apply_mul_add, blockCoeff_mul_eq_sum hr₁ hr hr₂ hA₁ hA₂]
  rw [hrhs]
  have hslice : ∀ l : Fin p,
      HasSum (fun kl : ℤ × Fin p ↦
        if kl.2 = l then blockCoeff A₁ r kl.1 j₁ kl.2 * blockCoeff A₂ r ((y - x) - kl.1) kl.2 j₂
        else 0)
        (TauCeti.circleLaurentCoeff (fun z ↦ A₁ z j₁ l * A₂ z l j₂) 0 r (y - x)) := fun l ↦ by
    have hinj : Function.Injective (fun k : ℤ ↦ (k, l)) := fun _ _ h ↦ (Prod.mk.inj h).1
    refine (hinj.hasSum_iff (f := fun kl : ℤ × Fin p ↦
      if kl.2 = l then blockCoeff A₁ r kl.1 j₁ kl.2 * blockCoeff A₂ r ((y - x) - kl.1) kl.2 j₂
      else 0) fun ⟨k, l'⟩ hmem ↦ ?_).mp ?_
    · rw [ite_eq_right]; rintro rfl; exact hmem ⟨k, rfl⟩
    · simpa only [↓reduceIte, Function.comp_def, blockCoeff_apply] using
        circleLaurentCoeff_mul_hasSum hr₁ hr hr₂ (hA₁ j₁ l) (hA₂ l j₂) (y - x)
  refine (hasSum_sum fun l _ ↦ hslice l).congr_fun fun ⟨k, l⟩ ↦ ?_
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- `tsum` form of block Toeplitz multiplicativity for annular analytic symbols. -/
theorem blockToeplitz_mul_tsum {p : ℕ} [NeZero p] {A₁ A₂ : ℂ → Matrix (Fin p) (Fin p) ℂ}
    {r₁ r₂ r : ℝ} (hr₁ : 0 ≤ r₁) (hr : r₁ < r) (hr₂ : r < r₂)
    (hA₁ : IsAnalyticOnAnnulus A₁ r₁ r₂) (hA₂ : IsAnalyticOnAnnulus A₂ r₁ r₂) (u v : ℤ) :
    (∑' w : ℤ, blockToeplitz A₁ r u w * blockToeplitz A₂ r w v) =
      blockToeplitz (fun z ↦ A₁ z * A₂ z) r u v :=
  (blockToeplitz_mul_hasSum hr₁ hr hr₂ hA₁ hA₂ u v).tsum_eq

/-! ### 4. Block Triangularity from Disk and Exterior Analyticity -/

section DiskAnalytic

variable {p : ℕ} {A : ℂ → Matrix (Fin p) (Fin p) ℂ} {R : ℝ}
  (hA : ∀ i j : Fin p, DifferentiableOn ℂ (fun z ↦ A z i j) (Metric.ball 0 R))

include hA in
/-- Arbitrary-radius version: if `A` is complex-differentiable on `Metric.ball 0 R` and
`0 ≤ r < R`, then all negative-degree block Laurent coefficients `blockCoeff A r k` (`k < 0`)
vanish. -/
theorem blockCoeff_eq_zero_of_neg_of_differentiableOn_ball_at {r : ℝ} (hr0 : 0 ≤ r) (hrR : r < R)
    {k : ℤ} (hk : k < 0) : blockCoeff A r k = 0 := by
  ext i j
  rw [blockCoeff_eq_circleIntegral, Matrix.zero_apply]
  set n : ℕ := (-k - 1).toNat
  have hdiff : DifferentiableOn ℂ (fun z : ℂ ↦ z ^ (-k - 1) * A z i j) (Metric.ball 0 R) := by
    have hpow : DifferentiableOn ℂ (fun z : ℂ ↦ z ^ (-k - 1)) (Metric.ball 0 R) := by
      simp_rw [show -k - 1 = (n : ℤ) by dsimp [n]; omega, zpow_natCast]
      exact (differentiable_id.pow n).differentiableOn
    exact hpow.mul (hA i j)
  rw [Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable hr0
    Set.countable_empty (hdiff.continuousOn.mono (Metric.closedBall_subset_ball hrR))
    fun z hz ↦ (hdiff z (Metric.ball_subset_ball hrR.le hz.1)).differentiableAt
      (Metric.isOpen_ball.mem_nhds (Metric.ball_subset_ball hrR.le hz.1)), mul_zero]

include hA in
/-- Arbitrary-radius block upper triangularity: if `A` is complex-differentiable on
`Metric.ball 0 R` and `0 ≤ r < R`, then `blockToeplitz A r u v = 0` whenever `v / p < u / p`. -/
theorem blockToeplitz_eq_zero_of_div_lt_of_differentiableOn_ball_at [NeZero p] {r : ℝ}
    (hr0 : 0 ≤ r) (hrR : r < R) {u v : ℤ} (huv : v / (p : ℤ) < u / (p : ℤ)) :
    blockToeplitz A r u v = 0 := by
  rw [blockToeplitz_def,
    blockCoeff_eq_zero_of_neg_of_differentiableOn_ball_at hA hr0 hrR (by omega),
    Matrix.zero_apply]

variable (hR : 1 < R)

include hR hA in
/-- If `A` is complex-differentiable on `Metric.ball 0 R` (`1 < R`), then all negative-degree
block Laurent coefficients `blockCoeff A 1 k` (`k < 0`) vanish. -/
theorem blockCoeff_eq_zero_of_neg_of_differentiableOn_ball {k : ℤ} (hk : k < 0) :
    blockCoeff A 1 k = 0 :=
  blockCoeff_eq_zero_of_neg_of_differentiableOn_ball_at hA zero_le_one hR hk

include hR hA in
/-- Block upper triangularity: if `A` is complex-differentiable on `Metric.ball 0 R` (`1 < R`),
then `blockToeplitz A 1 u v = 0` whenever `v / p < u / p`. -/
theorem blockToeplitz_eq_zero_of_div_lt_of_differentiableOn_ball [NeZero p]
    {u v : ℤ} (huv : v / (p : ℤ) < u / (p : ℤ)) :
    blockToeplitz A 1 u v = 0 :=
  blockToeplitz_eq_zero_of_div_lt_of_differentiableOn_ball_at hA zero_le_one hR huv

include hR hA in
/-- Corollary of disk-analytic block upper triangularity at multiples of `p`: if `p * m ≤ u` and
`v < p * m`, then `blockToeplitz A 1 u v = 0`. -/
theorem blockToeplitz_eq_zero_of_mul_le_of_lt_of_differentiableOn_ball [NeZero p]
    {m u v : ℤ} (hu : (p : ℤ) * m ≤ u) (hv : v < (p : ℤ) * m) :
    blockToeplitz A 1 u v = 0 := by
  have hp : (0 : ℤ) < p := Nat.cast_pos.mpr (NeZero.pos p)
  exact blockToeplitz_eq_zero_of_div_lt_of_differentiableOn_ball hA hR
    ((Int.ediv_lt_of_lt_mul hp (mul_comm (p : ℤ) m ▸ hv)).trans_le
      (Int.le_ediv_of_mul_le hp (mul_comm (p : ℤ) m ▸ hu)))

end DiskAnalytic

section ExteriorAnalytic

variable {p : ℕ} {A : ℂ → Matrix (Fin p) (Fin p) ℂ} {r₀ : ℝ}
  (hr₀ : 0 ≤ r₀)
  (hA : ∀ i j : Fin p, DifferentiableOn ℂ (fun z ↦ A z i j) {z : ℂ | r₀ < ‖z‖})
  (hlim : ∃ C : Matrix (Fin p) (Fin p) ℂ, ∀ i j : Fin p,
    Filter.Tendsto (fun z ↦ A z i j) (Filter.cocompact ℂ) (nhds (C i j)))

include hr₀ hA hlim in
/-- Arbitrary-radius version: if `A` is complex-differentiable on `{z | r₀ < ‖z‖}` (`0 ≤ r₀ < r`)
and converges to a finite matrix limit at infinity, then all positive-degree block Laurent
coefficients `blockCoeff A r k` (`k > 0`) vanish. -/
theorem blockCoeff_eq_zero_of_pos_of_differentiableOn_exterior_at {r : ℝ} (hr : r₀ < r)
    {k : ℤ} (hk : 0 < k) :
    blockCoeff A r k = 0 := by
  obtain ⟨C, hC⟩ := hlim
  have hopen : IsOpen (Metric.eball (0 : ℂ) ⊤ \ Metric.closedBall 0 r₀) :=
    Metric.isOpen_eball.sdiff Metric.isClosed_closedBall
  ext i j; rw [Matrix.zero_apply]
  have hball : (fun z ↦ A z i j) ⁻¹' Metric.ball (C i j) 1 ∈ Bornology.cobounded ℂ := by
    rw [Metric.cobounded_eq_cocompact]; exact (hC i j) (Metric.ball_mem_nhds (C i j) zero_lt_one)
  obtain ⟨R₀, -, hR₀⟩ := Filter.hasBasis_cobounded_norm.mem_iff.mp hball
  set M : ℝ := ‖C i j‖ + 1
  have hM_pos : 0 < M := by dsimp [M]; linarith [norm_nonneg (C i j)]
  have hbound : ∀ z : ℂ, R₀ ≤ ‖z‖ → ‖A z i j‖ ≤ M := fun z hz ↦ by
    have hdist : ‖A z i j - C i j‖ < 1 := by
      simpa only [Set.mem_preimage, Metric.mem_ball, dist_eq_norm] using hR₀ hz
    have htri : ‖A z i j‖ ≤ ‖A z i j - C i j‖ + ‖C i j‖ := by
      simpa only [sub_add_cancel] using norm_add_le (A z i j - C i j) (C i j)
    dsimp [M]; linarith
  have hdiff : DifferentiableOn ℂ (fun z ↦ A z i j) (Metric.eball 0 ⊤ \ Metric.closedBall 0 r₀) :=
    (eball_top_sdiff_closedBall_eq_exterior r₀).symm ▸ hA i j
  refine norm_eq_zero.mp (by_contra fun hne ↦ ?_)
  have ha_pos : 0 < ‖blockCoeff A r k i j‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
  set R : ℝ := max (max (max R₀ 2) (r + 1)) (M / ‖blockCoeff A r k i j‖ + 1)
  have hR_ge_R0 : R₀ ≤ R := ((le_max_left R₀ 2).trans (le_max_left _ _)).trans (le_max_left _ _)
  have hR_gt_r : r < R := by
    have : r + 1 ≤ R := (le_max_right _ (r + 1)).trans (le_max_left _ _)
    linarith
  have hR_gt1 : 1 < R := by
    have : 2 ≤ R := ((le_max_right R₀ 2).trans (le_max_left _ _)).trans (le_max_left _ _)
    linarith
  have hR_pos : 0 < R := zero_lt_one.trans hR_gt1
  have hcoeff_eq := TauCeti.circleLaurentCoeff_eq_of_differentiable_on_open_annulus_off_countable
    hr₀ hr (hr.trans hR_gt_r) ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
    Set.countable_empty hdiff.continuousOn
    (fun z hz ↦ (hdiff z hz.1).differentiableAt (hopen.mem_nhds hz.1)) k
  have hle : ‖blockCoeff A r k i j‖ ≤ M * R ^ (-k) := by
    rw [blockCoeff_apply, hcoeff_eq]
    exact TauCeti.norm_circleLaurentCoeff_le hR_pos.le (fun z hz ↦ by
      rw [Metric.mem_sphere, dist_zero_right] at hz; exact hbound z (hz.symm ▸ hR_ge_R0)) k
  have hinv_le : R ^ (-k) ≤ R⁻¹ := by
    rw [← Int.natAbs_of_nonneg hk.le, zpow_neg, zpow_natCast]
    exact inv_anti₀ hR_pos (le_self_pow₀ hR_gt1.le (Int.natAbs_ne_zero.mpr hk.ne'))
  have hR_gt : M / ‖blockCoeff A r k i j‖ < R := by
    linarith [le_max_right (max (max R₀ 2) (r + 1)) (M / ‖blockCoeff A r k i j‖ + 1)]
  have hlt : M * R⁻¹ < ‖blockCoeff A r k i j‖ := by
    rw [← div_eq_mul_inv, div_lt_iff₀ hR_pos]; rwa [div_lt_iff₀ ha_pos, mul_comm] at hR_gt
  linarith [hle.trans (mul_le_mul_of_nonneg_left hinv_le hM_pos.le)]

include hr₀ hA hlim in
/-- Arbitrary-radius block lower triangularity: if `A` is complex-differentiable on
`{z | r₀ < ‖z‖}` (`0 ≤ r₀ < r`) with a finite limit at infinity, then
`blockToeplitz A r u v = 0` whenever `u / p < v / p`. -/
theorem blockToeplitz_eq_zero_of_lt_div_of_differentiableOn_exterior_at [NeZero p] {r : ℝ}
    (hr : r₀ < r) {u v : ℤ} (huv : u / (p : ℤ) < v / (p : ℤ)) :
    blockToeplitz A r u v = 0 := by
  rw [blockToeplitz_def,
    blockCoeff_eq_zero_of_pos_of_differentiableOn_exterior_at hr₀ hA hlim hr (by omega),
    Matrix.zero_apply]

variable (hr₀_lt : r₀ < 1)

include hr₀ hr₀_lt hA hlim in
/-- If `A` is complex-differentiable on `{z | r₀ < ‖z‖}` (`0 ≤ r₀ < 1`) and converges to a finite
matrix limit at infinity, then all positive-degree block Laurent coefficients `blockCoeff A 1 k`
(`k > 0`) vanish. -/
theorem blockCoeff_eq_zero_of_pos_of_differentiableOn_exterior {k : ℤ} (hk : 0 < k) :
    blockCoeff A 1 k = 0 :=
  blockCoeff_eq_zero_of_pos_of_differentiableOn_exterior_at hr₀ hA hlim hr₀_lt hk

include hr₀ hr₀_lt hA hlim in
/-- Block lower triangularity: if `A` is complex-differentiable on `{z | r₀ < ‖z‖}` (`0 ≤ r₀ < 1`)
with a finite limit at infinity, then `blockToeplitz A 1 u v = 0` whenever `u / p < v / p`. -/
theorem blockToeplitz_eq_zero_of_lt_div_of_differentiableOn_exterior [NeZero p]
    {u v : ℤ} (huv : u / (p : ℤ) < v / (p : ℤ)) :
    blockToeplitz A 1 u v = 0 :=
  blockToeplitz_eq_zero_of_lt_div_of_differentiableOn_exterior_at hr₀ hA hlim hr₀_lt huv

include hr₀ hr₀_lt hA hlim in
/-- Corollary of exterior-analytic block lower triangularity at multiples of `p`: if `u < p * m`
and `p * m ≤ v`, then `blockToeplitz A 1 u v = 0`. -/
theorem blockToeplitz_eq_zero_of_lt_of_mul_le_of_differentiableOn_exterior [NeZero p]
    {m u v : ℤ} (hu : u < (p : ℤ) * m) (hv : (p : ℤ) * m ≤ v) :
    blockToeplitz A 1 u v = 0 := by
  have hp : (0 : ℤ) < p := Nat.cast_pos.mpr (NeZero.pos p)
  exact blockToeplitz_eq_zero_of_lt_div_of_differentiableOn_exterior hr₀ hA hlim hr₀_lt
    ((Int.ediv_lt_of_lt_mul hp (mul_comm (p : ℤ) m ▸ hu)).trans_le
      (Int.le_ediv_of_mul_le hp (mul_comm (p : ℤ) m ▸ hv)))

end ExteriorAnalytic

/-! ### 5. Double Contour Integral Representations of Semi-Infinite Sums -/

private lemma circleIntegrable_zpow_mul {g : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hg : ContinuousOn g (Metric.sphere 0 r)) (n : ℤ) :
    CircleIntegrable (fun z : ℂ ↦ z ^ n * g z) 0 r :=
  ((continuousOn_id.zpow₀ n fun z hz ↦ by
    rw [Metric.mem_sphere, dist_zero_right] at hz
    exact Or.inl (norm_ne_zero_iff.mp (by dsimp only [id_eq]; exact hz ▸ hr.ne'))).mul
      hg).circleIntegrable hr.le

private lemma circleIntegrable_cauchy_inner {g : ℂ → ℂ} {r₁ r₂ : ℝ}
    (hr₂ : 0 < r₂) (hne : r₁ ≠ r₂)
    (hg : ContinuousOn g (Metric.sphere 0 r₂)) (y₁ y₂ : ℤ) (c : ℂ)
    {w : ℂ} (hw : w ∈ Metric.sphere (0 : ℂ) r₁) :
    CircleIntegrable (fun z ↦ c * g z * (w ^ y₁ / (z ^ (y₂ + 1) * (z - w)))) 0 r₂ := by
  refine ((continuousOn_const.mul hg).mul (continuousOn_const.div ?_ ?_)).circleIntegrable hr₂.le
  · exact (continuousOn_id.zpow₀ (y₂ + 1) fun z hz ↦ by
      rw [Metric.mem_sphere, dist_zero_right] at hz
      exact Or.inl (norm_ne_zero_iff.mp (by dsimp only [id_eq]; exact hz ▸ hr₂.ne'))).mul
        (continuousOn_id.sub continuousOn_const)
  · intro z hz
    rw [Metric.mem_sphere, dist_zero_right] at hz hw
    refine mul_ne_zero (zpow_ne_zero _ (norm_ne_zero_iff.mp (hz ▸ hr₂.ne'))) fun hzw ↦ ?_
    exact hne (hw.symm.trans ((sub_eq_zero.mp hzw) ▸ hz))

private lemma mul_circleIntegral_cauchy_eq {r : ℝ} (hr : 0 ≤ r) (g : ℂ → ℂ) (w a : ℂ)
    (y₁ y₂ : ℤ) (s : ℂ) :
    w ^ y₁ * a * (s * ∮ z in C(0, r), (z - w)⁻¹ * (z ^ (-(y₂ + 1)) * g z)) =
      s * ∮ z in C(0, r), a * g z * (w ^ y₁ / (z ^ (y₂ + 1) * (z - w))) := by
  rw [mul_left_comm, ← circleIntegral.integral_const_mul]
  congr 1; refine circleIntegral.integral_congr hr fun z _ ↦ ?_
  rw [zpow_neg, div_eq_mul_inv, mul_inv]; ring

private lemma zpow_sub_nat_eq {r : ℝ} (hr : r ≠ 0) (a : ℤ) (l : ℕ) :
    r ^ (a - (l : ℤ)) = r ^ a * (r⁻¹) ^ l := by
  rw [sub_eq_add_neg, zpow_add₀ hr, zpow_neg, zpow_natCast, inv_pow]

private lemma scalar_double_contour_top {f g : ℂ → ℂ} {ε : ℝ} (hε : 0 < ε)
    (hf : ContinuousOn f (Metric.sphere 0 1))
    (hg : ContinuousOn g (Metric.sphere 0 (1 + ε))) (y₁ y₂ : ℤ) :
    HasSum
      (fun l : ℕ ↦ TauCeti.circleLaurentCoeff f 0 1 (-(l + 1 : ℤ) - y₁) *
        TauCeti.circleLaurentCoeff g 0 (1 + ε) (y₂ + (l + 1 : ℤ)))
      (((2 * Real.pi * Complex.I : ℂ) ^ 2)⁻¹ *
        ∮ w in C(0, 1), ∮ z in C(0, 1 + ε),
          f w * g z * (w ^ y₁ / (z ^ (y₂ + 1) * (z - w)))) ∧
    CircleIntegrable
      (fun w ↦ ∮ z in C(0, 1 + ε), f w * g z * (w ^ y₁ / (z ^ (y₂ + 1) * (z - w)))) 0 1 := by
  have hR_pos : 0 < 1 + ε := by linarith
  obtain ⟨Mf, hMf_nonneg, hMf⟩ := exists_bound_on_sphere hf
  obtain ⟨Mg, _, hMg⟩ := exists_bound_on_sphere hg
  have hres := hasSum_circleLaurentCoeff_mul_of_hasSum_inner zero_lt_one hf
    (k := fun l : ℕ ↦ -(l + 1 : ℤ) - y₁)
    (c := fun l : ℕ ↦ TauCeti.circleLaurentCoeff g 0 (1 + ε) (y₂ + (l + 1 : ℤ)))
    (I := fun w ↦ ∮ z in C(0, 1 + ε), f w * g z * (w ^ y₁ / (z ^ (y₂ + 1) * (z - w))))
    (s := (2 * Real.pi * Complex.I : ℂ)⁻¹) (by simp [Real.pi_ne_zero])
    (fun w hw ↦ by
      have hw_norm : ‖w‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hw
      have hw_ne : w ≠ 0 := norm_ne_zero_iff.mp (hw_norm ▸ one_ne_zero)
      have hs := (TauCeti.hasSum_circleLaurentCoeff_natCast
        (circleIntegrable_zpow_mul hR_pos hg (-(y₂ + 1)))
        (by rw [Metric.mem_ball, dist_zero_right, hw_norm]; linarith)).mul_left (w ^ y₁ * f w)
      simp only [sub_zero, smul_eq_mul] at hs
      rw [mul_circleIntegral_cauchy_eq hR_pos.le g w (f w) y₁ y₂ _] at hs
      refine hs.congr_fun fun l ↦ ?_
      have hc := TauCeti.circleLaurentCoeff_sub_zpow_smul_apply g 0 (1 + ε) (-(y₂ + 1)) (l : ℤ)
      simp only [sub_zero, smul_eq_mul, show (l : ℤ) - -(y₂ + 1) = y₂ + (l + 1 : ℤ) by ring] at hc
      rw [hc, show w ^ (-(-(l + 1 : ℤ) - y₁) - 1) = w ^ y₁ * w ^ l by
        rw [← zpow_natCast, ← zpow_add₀ hw_ne]; congr 1; ring]; ring)
    ((summable_geometric_of_lt_one (inv_nonneg.mpr hR_pos.le)
      (inv_lt_one_of_one_lt₀ (by linarith))).mul_left (Mf * Mg * (1 + ε) ^ (-y₂ - 1)))
    (fun l w hw ↦ by
      have hw_norm : ‖w‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hw
      have hc := TauCeti.norm_circleLaurentCoeff_le hR_pos.le hMg (y₂ + (l + 1 : ℤ))
      rw [show -(y₂ + (l + 1 : ℤ)) = (-y₂ - 1) - (l : ℤ) by ring,
        zpow_sub_nat_eq hR_pos.ne'] at hc
      rw [norm_mul, norm_mul, norm_zpow, hw_norm, one_zpow, one_mul]
      calc ‖f w‖ * ‖TauCeti.circleLaurentCoeff g 0 (1 + ε) (y₂ + (l + 1 : ℤ))‖
          ≤ Mf * (Mg * ((1 + ε) ^ (-y₂ - 1) * ((1 + ε)⁻¹) ^ l)) :=
            mul_le_mul (hMf w hw) hc (norm_nonneg _) hMf_nonneg
        _ = (Mf * Mg * (1 + ε) ^ (-y₂ - 1)) * ((1 + ε)⁻¹) ^ l := by ring)
  simpa only [← sq, ← inv_pow] using hres

private lemma scalar_double_contour_bottom {f g : ℂ → ℂ} {ε : ℝ} (hε : 0 < ε)
    (hf : ContinuousOn f (Metric.sphere 0 (1 + ε)))
    (hg : ContinuousOn g (Metric.sphere 0 1)) (y₁ y₂ : ℤ) :
    HasSum
      (fun l : ℕ ↦ TauCeti.circleLaurentCoeff f 0 (1 + ε) ((l : ℤ) - y₁) *
        TauCeti.circleLaurentCoeff g 0 1 (y₂ - (l : ℤ)))
      (-(((2 * Real.pi * Complex.I : ℂ) ^ 2)⁻¹ *
        ∮ w in C(0, 1 + ε), ∮ z in C(0, 1),
          f w * g z * (w ^ y₁ / (z ^ (y₂ + 1) * (z - w))))) ∧
    CircleIntegrable
      (fun w ↦ ∮ z in C(0, 1), f w * g z * (w ^ y₁ / (z ^ (y₂ + 1) * (z - w)))) 0 (1 + ε) := by
  have hR_pos : 0 < 1 + ε := by linarith
  obtain ⟨Mf, _, hMf⟩ := exists_bound_on_sphere hf
  obtain ⟨Mg, _, hMg⟩ := exists_bound_on_sphere hg
  have hres := hasSum_circleLaurentCoeff_mul_of_hasSum_inner hR_pos hf
    (k := fun l : ℕ ↦ (l : ℤ) - y₁)
    (c := fun l : ℕ ↦ TauCeti.circleLaurentCoeff g 0 1 (y₂ - (l : ℤ)))
    (I := fun w ↦ ∮ z in C(0, 1), f w * g z * (w ^ y₁ / (z ^ (y₂ + 1) * (z - w))))
    (s := -((2 * Real.pi * Complex.I : ℂ)⁻¹)) (by simp [Real.pi_ne_zero])
    (fun w hw ↦ by
      have hw_norm : ‖w‖ = 1 + ε := by simpa [Metric.mem_sphere, dist_zero_right] using hw
      have hw_ne : w ≠ 0 := norm_ne_zero_iff.mp (hw_norm ▸ hR_pos.ne')
      have hs := (TauCeti.hasSum_circleLaurentCoeff_neg_add_one zero_lt_one
        (circleIntegrable_zpow_mul zero_lt_one hg (-(y₂ + 1)))
        (by rw [dist_zero_right, hw_norm]; linarith)).mul_left (w ^ y₁ * f w)
      simp only [sub_zero, smul_eq_mul, ← neg_mul] at hs
      rw [mul_circleIntegral_cauchy_eq zero_le_one g w (f w) y₁ y₂ _] at hs
      refine hs.congr_fun fun l ↦ ?_
      have hc := TauCeti.circleLaurentCoeff_sub_zpow_smul_apply g 0 1 (-(y₂ + 1)) (-((l : ℤ) + 1))
      simp only [sub_zero, smul_eq_mul,
        show -((l : ℤ) + 1) - -(y₂ + 1) = y₂ - (l : ℤ) by ring] at hc
      rw [hc, show w ^ (-((l : ℤ) - y₁) - 1) = w ^ y₁ * w ^ (-((l : ℤ) + 1)) by
        rw [← zpow_add₀ hw_ne]; congr 1; ring]; ring)
    ((summable_geometric_of_lt_one (inv_nonneg.mpr hR_pos.le)
      (inv_lt_one_of_one_lt₀ (by linarith))).mul_left (Mf * Mg * (1 + ε) ^ (y₁ - 1)))
    (fun l w hw ↦ by
      have hw_norm : ‖w‖ = 1 + ε := by simpa [Metric.mem_sphere, dist_zero_right] using hw
      have hc : ‖TauCeti.circleLaurentCoeff g 0 1 (y₂ - (l : ℤ))‖ ≤ Mg := by
        simpa only [one_zpow, mul_one] using
          TauCeti.norm_circleLaurentCoeff_le zero_le_one hMg (y₂ - (l : ℤ))
      rw [norm_mul, norm_mul, norm_zpow, hw_norm,
        show -((l : ℤ) - y₁) - 1 = (y₁ - 1) - (l : ℤ) by ring, zpow_sub_nat_eq hR_pos.ne']
      calc (1 + ε) ^ (y₁ - 1) * ((1 + ε)⁻¹) ^ l * ‖f w‖ *
              ‖TauCeti.circleLaurentCoeff g 0 1 (y₂ - (l : ℤ))‖
          ≤ (1 + ε) ^ (y₁ - 1) * ((1 + ε)⁻¹) ^ l * Mf * Mg := by gcongr; exact hMf w hw
        _ = (Mf * Mg * (1 + ε) ^ (y₁ - 1)) * ((1 + ε)⁻¹) ^ l := by ring)
  simpa only [mul_neg, neg_mul, ← sq, ← inv_pow] using hres

private lemma matrix_double_contour_sum {p : ℕ} {F G : ℂ → Matrix (Fin p) (Fin p) ℂ}
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hne : r₁ ≠ r₂)
    (hG : ∀ i j : Fin p, ContinuousOn (fun z ↦ G z i j) (Metric.sphere 0 r₂))
    {k₁ k₂ : ℕ → ℤ} {c : ℂ} (y₁ y₂ : ℤ) (j₁ j₂ : Fin p)
    (hcomp : ∀ m : Fin p,
      HasSum (fun l : ℕ ↦ blockCoeff F r₁ (k₁ l) j₁ m * blockCoeff G r₂ (k₂ l) m j₂)
        (c * ∮ w in C(0, r₁), ∮ z in C(0, r₂),
          F w j₁ m * G z m j₂ * (w ^ y₁ / (z ^ (y₂ + 1) * (z - w)))) ∧
      CircleIntegrable (fun w ↦ ∮ z in C(0, r₂),
        F w j₁ m * G z m j₂ * (w ^ y₁ / (z ^ (y₂ + 1) * (z - w)))) 0 r₁) :
    HasSum (fun l : ℕ ↦ (blockCoeff F r₁ (k₁ l) * blockCoeff G r₂ (k₂ l)) j₁ j₂)
      (c * ∮ w in C(0, r₁), ∮ z in C(0, r₂),
        (F w * G z) j₁ j₂ * (w ^ y₁ / (z ^ (y₂ + 1) * (z - w)))) := by
  have hsum := hasSum_sum fun m (_ : m ∈ (Finset.univ : Finset (Fin p))) ↦ (hcomp m).1
  have hrhs : (∑ m : Fin p, c * ∮ w in C(0, r₁), ∮ z in C(0, r₂),
        F w j₁ m * G z m j₂ * (w ^ y₁ / (z ^ (y₂ + 1) * (z - w)))) =
      c * ∮ w in C(0, r₁), ∮ z in C(0, r₂),
        (F w * G z) j₁ j₂ * (w ^ y₁ / (z ^ (y₂ + 1) * (z - w))) := by
    rw [← Finset.mul_sum, ← circleIntegral.integral_fun_sum fun m _ ↦ (hcomp m).2]
    congr 1; refine circleIntegral.integral_congr hr₁.le fun w hw ↦ ?_
    rw [← circleIntegral.integral_fun_sum fun m _ ↦
      circleIntegrable_cauchy_inner hr₂ hne (hG m j₂) y₁ y₂ (F w j₁ m) hw]
    refine circleIntegral.integral_congr hr₂.le fun z _ ↦ ?_
    rw [Matrix.mul_apply, Finset.sum_mul]
  rw [hrhs] at hsum; simpa only [Matrix.mul_apply] using hsum

/-- Double contour integral representation of the top semi-infinite block Toeplitz sum
`∑_{λ ≥ 1} blockCoeff F 1 (-λ - y₁) * blockCoeff G (1 + ε) (y₂ + λ)`. -/
theorem blockToeplitz_double_contour_top {p : ℕ} {F G : ℂ → Matrix (Fin p) (Fin p) ℂ} {ε : ℝ}
    (hε : 0 < ε)
    (hF : ∀ i j : Fin p, ContinuousOn (fun w ↦ F w i j) (Metric.sphere 0 1))
    (hG : ∀ i j : Fin p, ContinuousOn (fun z ↦ G z i j) (Metric.sphere 0 (1 + ε)))
    (y₁ y₂ : ℤ) (j₁ j₂ : Fin p) :
    HasSum
      (fun l : ℕ ↦ (blockCoeff F 1 (-(l + 1 : ℤ) - y₁) *
        blockCoeff G (1 + ε) (y₂ + (l + 1 : ℤ))) j₁ j₂)
      (((2 * Real.pi * Complex.I : ℂ) ^ 2)⁻¹ *
        ∮ w in C(0, 1), ∮ z in C(0, 1 + ε),
          (F w * G z) j₁ j₂ * (w ^ y₁ / (z ^ (y₂ + 1) * (z - w)))) :=
  matrix_double_contour_sum zero_lt_one (by linarith) (by linarith) hG y₁ y₂ j₁ j₂ fun m ↦
    scalar_double_contour_top hε (hF j₁ m) (hG m j₂) y₁ y₂

/-- Double contour integral representation of the bottom semi-infinite block Toeplitz sum
`∑_{λ ≥ 0} blockCoeff F (1 + ε) (λ - y₁) * blockCoeff G 1 (y₂ - λ)`. -/
theorem blockToeplitz_double_contour_bottom {p : ℕ} {F G : ℂ → Matrix (Fin p) (Fin p) ℂ} {ε : ℝ}
    (hε : 0 < ε)
    (hF : ∀ i j : Fin p, ContinuousOn (fun w ↦ F w i j) (Metric.sphere 0 (1 + ε)))
    (hG : ∀ i j : Fin p, ContinuousOn (fun z ↦ G z i j) (Metric.sphere 0 1))
    (y₁ y₂ : ℤ) (j₁ j₂ : Fin p) :
    HasSum
      (fun l : ℕ ↦ (blockCoeff F (1 + ε) ((l : ℤ) - y₁) *
        blockCoeff G 1 (y₂ - (l : ℤ))) j₁ j₂)
      (-(((2 * Real.pi * Complex.I : ℂ) ^ 2)⁻¹ *
        ∮ w in C(0, 1 + ε), ∮ z in C(0, 1),
          (F w * G z) j₁ j₂ * (w ^ y₁ / (z ^ (y₂ + 1) * (z - w))))) := by
  simpa only [neg_mul] using
    matrix_double_contour_sum (by linarith) zero_lt_one (by linarith) hG
      (c := -(((2 * Real.pi * Complex.I : ℂ) ^ 2)⁻¹)) y₁ y₂ j₁ j₂ fun m ↦ by
        simpa only [neg_mul, blockCoeff_apply] using
          scalar_double_contour_bottom hε (hF j₁ m) (hG m j₂) y₁ y₂

end PaperLib.AnnularBlockToeplitz
