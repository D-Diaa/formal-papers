module

public import PaperLib.Analysis.Complex.PositiveRealPart
public import TauCeti.Analysis.Complex.Conformal.SchwarzPick.Basic

import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Schwarz
import TauCeti.Analysis.Complex.Conformal.Moebius

/-!
# Nevanlinna–Pick Interpolation and Schur's Algorithm on the Unit Disk

Given finitely many distinct nodes `z i` in `Metric.ball (0 : ℂ) 1` and targets `w i : ℂ`, there
exists a Schur function `ψ` (`PaperLib.Complex.IsSchurOnDisc ψ`) satisfying `ψ (z i) = w i` for
all `i` if and only if the Hermitian Pick matrix
`P_{i, j} = (1 - conj (w i) * w j) / (1 - conj (z i) * z j)` is positive semidefinite.

## Main declarations

- `PaperLib.Complex.IsSchurOnDisc`, `PaperLib.Complex.IsSchurOnDisc.norm_lt_one_or_eqOn_const`,
  `PaperLib.Complex.IsCaratheodoryOnDisc.isSchurOnDisc_cayley`,
  `PaperLib.Complex.IsSchurOnDisc.isCaratheodoryOnDisc_invCayley`: Schur class on `Metric.ball 0 1`,
  closure laws, maximum-modulus dichotomy, and Cayley correspondence with Carathéodory maps.
- `PaperLib.Complex.pickMatrix`, `PaperLib.Complex.isHermitian_pickMatrix`,
  `PaperLib.Complex.posSemidef_pickMatrix_fin_one_iff`,
  `PaperLib.Complex.posSemidef_pickMatrix_fin_two_iff`:
  Hermitian Pick matrix and one- and two-point positive-semidefinite criteria.
- `PaperLib.Complex.schurStep`, `PaperLib.Complex.schurUnstep`, `PaperLib.Complex.schurTarget`,
  `PaperLib.Complex.exists_isSchurOnDisc_option_iff_of_norm_lt_one`,
  `PaperLib.Complex.posSemidef_pickMatrix_option_iff_of_norm_lt_one`: Schur deflation step, inverse
  step, deflated target, and interior/boundary one-step equivalences.
- `PaperLib.Complex.exists_isSchurOnDisc_interpolating_iff_posSemidef_pickMatrix`,
  `PaperLib.Complex.exists_rational_isSchurOnDisc_interpolating_of_posSemidef_pickMatrix`:
  finite-point Nevanlinna–Pick theorem and pole-free rational Schur interpolant existence.
- `PaperLib.Complex.posSemidef_and_det_eq_zero_and_unique_extremal_fin_two`,
  `PaperLib.Complex.posDef_and_exists_ne_interpolants_fin_two`,
  `PaperLib.Complex.not_posSemidef_and_not_exists_interpolant_fin_two`:
  illustrative two-point examples.
-/

public section

open Complex Metric Set Filter Topology
open scoped ComplexOrder Matrix ComplexConjugate

namespace PaperLib.Complex

/-! ### The Schur class on the open unit disk -/

section SchurClass

/-- A map `ψ : ℂ → ℂ` belongs to the Schur class on `Metric.ball (0 : ℂ) 1` if it is complex
differentiable on `Metric.ball 0 1` and satisfies `‖ψ z‖ ≤ 1` on `Metric.ball 0 1`. -/
def IsSchurOnDisc (ψ : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ ψ (ball 0 1) ∧ ∀ z ∈ ball (0 : ℂ) 1, ‖ψ z‖ ≤ 1

/-- Definitional formula for `PaperLib.Complex.IsSchurOnDisc`. -/
theorem isSchurOnDisc_def (ψ : ℂ → ℂ) :
    IsSchurOnDisc ψ = (DifferentiableOn ℂ ψ (ball 0 1) ∧ ∀ z ∈ ball (0 : ℂ) 1, ‖ψ z‖ ≤ 1) := by rfl

/-- Definitional characterization of `PaperLib.Complex.IsSchurOnDisc`. -/
theorem isSchurOnDisc_iff {ψ : ℂ → ℂ} :
    IsSchurOnDisc ψ ↔ DifferentiableOn ℂ ψ (ball 0 1) ∧ ∀ z ∈ ball (0 : ℂ) 1, ‖ψ z‖ ≤ 1 := by
  rw [IsSchurOnDisc]

/-- Membership in `PaperLib.Complex.IsSchurOnDisc` depends only on values on `Metric.ball 0 1`. -/
theorem IsSchurOnDisc.congr {ψ₁ ψ₂ : ℂ → ℂ} (hψ₁ : IsSchurOnDisc ψ₁)
    (heq : EqOn ψ₁ ψ₂ (ball 0 1)) : IsSchurOnDisc ψ₂ :=
  ⟨hψ₁.1.congr heq.symm, fun z hz ↦ heq hz ▸ hψ₁.2 z hz⟩

/-- A constant map `fun _ ↦ c` belongs to `IsSchurOnDisc` whenever `‖c‖ ≤ 1`. -/
theorem isSchurOnDisc_const {c : ℂ} (hc : ‖c‖ ≤ 1) : IsSchurOnDisc (fun _ ↦ c) :=
  ⟨differentiableOn_const c, fun _ _ ↦ hc⟩

/-- Constant characterization: `fun _ ↦ c` belongs to `IsSchurOnDisc` iff `‖c‖ ≤ 1`. -/
theorem isSchurOnDisc_const_iff {c : ℂ} : IsSchurOnDisc (fun _ ↦ c) ↔ ‖c‖ ≤ 1 :=
  ⟨fun h ↦ h.2 0 (mem_ball_self one_pos), isSchurOnDisc_const⟩

/-- The identity map belongs to `PaperLib.Complex.IsSchurOnDisc`. -/
theorem isSchurOnDisc_id : IsSchurOnDisc id :=
  ⟨differentiableOn_id, fun _ hz ↦ (mem_ball_zero_iff.mp hz).le⟩

/-- Pointwise multiplication preserves `PaperLib.Complex.IsSchurOnDisc`. -/
theorem IsSchurOnDisc.mul {ψ₁ ψ₂ : ℂ → ℂ} (h₁ : IsSchurOnDisc ψ₁) (h₂ : IsSchurOnDisc ψ₂) :
    IsSchurOnDisc (fun z ↦ ψ₁ z * ψ₂ z) :=
  ⟨h₁.1.mul h₂.1, fun z hz ↦ by
    rw [norm_mul]
    exact (mul_le_mul (h₁.2 z hz) (h₂.2 z hz) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)⟩

/-- Right composition with any holomorphic self-map of `Metric.ball 0 1` preserves
`PaperLib.Complex.IsSchurOnDisc`. -/
theorem IsSchurOnDisc.comp_mapsTo {ψ φ : ℂ → ℂ} (hψ : IsSchurOnDisc ψ)
    (hφ : DifferentiableOn ℂ φ (ball 0 1)) (hmaps : MapsTo φ (ball 0 1) (ball 0 1)) :
    IsSchurOnDisc (ψ ∘ φ) :=
  ⟨hψ.1.comp hφ hmaps, fun z hz ↦ hψ.2 (φ z) (hmaps hz)⟩

/-- For `‖a‖ < 1`, the disk automorphism `z ↦ (z - a) / (1 - conj a * z)` belongs to
`PaperLib.Complex.IsSchurOnDisc`. -/
theorem isSchurOnDisc_unitDiscMoebiusFormula {a : ℂ} (ha : ‖a‖ < 1) :
    IsSchurOnDisc (fun z ↦ (z - a) / (1 - starRingEnd ℂ a * z)) :=
  ⟨TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one ha, fun _ hz ↦
    (mem_ball_zero_iff.mp
      (TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one ha hz)).le⟩

/-- **Maximum-modulus dichotomy for the Schur class.** Every `ψ` in `IsSchurOnDisc` either satisfies
`‖ψ z‖ < 1` on `Metric.ball 0 1`, or agrees on `Metric.ball 0 1` with a unimodular constant. -/
theorem IsSchurOnDisc.norm_lt_one_or_eqOn_const {ψ : ℂ → ℂ} (hψ : IsSchurOnDisc ψ) :
    (∀ z ∈ ball (0 : ℂ) 1, ‖ψ z‖ < 1) ∨ ∃ u : ℂ, ‖u‖ = 1 ∧ EqOn ψ (fun _ ↦ u) (ball 0 1) := by
  by_cases hlt : ∀ z ∈ ball (0 : ℂ) 1, ‖ψ z‖ < 1
  · exact Or.inl hlt
  · push Not at hlt; obtain ⟨z₀, hz₀, hge⟩ := hlt
    have hnorm : ‖ψ z₀‖ = 1 := le_antisymm (hψ.2 z₀ hz₀) hge
    have hmax : IsMaxOn (norm ∘ ψ) (ball 0 1) z₀ := fun w hw ↦ by
      simp only [Function.comp_apply, hnorm]; exact hψ.2 w hw
    exact Or.inr ⟨ψ z₀, hnorm, eq_const_of_exists_max hψ.1 hz₀ hmax⟩

/-- If `IsSchurOnDisc ψ` and `‖ψ z₀‖ < 1` at `z₀ ∈ Metric.ball 0 1`, then `ψ` maps `Metric.ball 0 1`
into `Metric.ball 0 1`. -/
theorem IsSchurOnDisc.mapsTo_ball_of_norm_lt_one {ψ : ℂ → ℂ} (hψ : IsSchurOnDisc ψ) {z₀ : ℂ}
    (hz₀ : z₀ ∈ ball (0 : ℂ) 1) (hlt : ‖ψ z₀‖ < 1) : MapsTo ψ (ball 0 1) (ball 0 1) := by
  rcases hψ.norm_lt_one_or_eqOn_const with hall | ⟨u, hu, heq⟩
  · exact fun z hz ↦ mem_ball_zero_iff.mpr (hall z hz)
  · exfalso; have h1 : ‖ψ z₀‖ = 1 := by rw [heq hz₀, hu]
    linarith

/-- If `IsSchurOnDisc ψ` attains `‖ψ z₀‖ = 1` at `z₀ ∈ Metric.ball 0 1`, then `ψ` is constant with
value `ψ z₀` throughout `Metric.ball 0 1`. -/
theorem IsSchurOnDisc.eqOn_const_of_norm_eq_one {ψ : ℂ → ℂ} (hψ : IsSchurOnDisc ψ) {z₀ : ℂ}
    (hz₀ : z₀ ∈ ball (0 : ℂ) 1) (heq : ‖ψ z₀‖ = 1) : EqOn ψ (fun _ ↦ ψ z₀) (ball 0 1) := by
  rcases hψ.norm_lt_one_or_eqOn_const with hall | ⟨_, _, hu_eq⟩
  · exfalso; linarith [hall z₀ hz₀]
  · exact fun _ hz ↦ (hu_eq hz).trans (hu_eq hz₀).symm

end SchurClass

/-! ### Cayley bijection between Schur and Carathéodory functions -/

section CayleyBijection

private lemma norm_sq_add_one_sub_norm_sq_sub_one (w : ℂ) :
    ‖w + 1‖ ^ 2 - ‖w - 1‖ ^ 2 = 4 * w.re := by
  simp only [← normSq_eq_norm_sq, normSq_apply, add_re, sub_re, one_re, add_im, sub_im, one_im]
  ring

private lemma add_one_ne_zero_of_re_nonneg {w : ℂ} (hw : 0 ≤ w.re) : w + 1 ≠ 0 := fun h ↦ by
  have hre := congrArg re h; simp only [add_re, one_re, zero_re] at hre; linarith

/-- Whenever `0 < w.re`, the Cayley transform `(w - 1) / (w + 1)` has norm strictly below `1`. -/
theorem norm_sub_one_div_add_one_lt_one_of_re_pos {w : ℂ} (hw : 0 < w.re) :
    ‖(w - 1) / (w + 1)‖ < 1 := by
  have hne : w + 1 ≠ 0 := add_one_ne_zero_of_re_nonneg hw.le
  rw [norm_div, div_lt_one (norm_pos_iff.mpr hne)]
  nlinarith [norm_sq_add_one_sub_norm_sq_sub_one w, norm_nonneg (w - 1), norm_pos_iff.mpr hne]

/-- **Cayley transform from Carathéodory to Schur.** If `IsCaratheodoryOnDisc F`, then
`z ↦ (F z - 1) / (F z + 1)` belongs to `IsSchurOnDisc`, omits `1` on `Metric.ball 0 1`, and
inverts back to `F` via `z ↦ (1 + ψ z) / (1 - ψ z)`. -/
theorem IsCaratheodoryOnDisc.isSchurOnDisc_cayley {F : ℂ → ℂ} (hF : IsCaratheodoryOnDisc F) :
    IsSchurOnDisc (fun z ↦ (F z - 1) / (F z + 1)) ∧
      (∀ z ∈ ball (0 : ℂ) 1, (F z - 1) / (F z + 1) ≠ 1) ∧
      ∀ z ∈ ball (0 : ℂ) 1,
        (1 + (F z - 1) / (F z + 1)) / (1 - (F z - 1) / (F z + 1)) = F z := by
  obtain ⟨hF_diff, hF_re⟩ := isCaratheodoryOnDisc_iff.mp hF
  have hden : ∀ z ∈ ball (0 : ℂ) 1, F z + 1 ≠ 0 :=
    fun z hz ↦ add_one_ne_zero_of_re_nonneg (hF_re z hz)
  have hdiff : DifferentiableOn ℂ (fun z ↦ (F z - 1) / (F z + 1)) (ball 0 1) :=
    (hF_diff.sub (differentiableOn_const 1)).div (hF_diff.add (differentiableOn_const 1)) hden
  have hnorm : ∀ z ∈ ball (0 : ℂ) 1, ‖(F z - 1) / (F z + 1)‖ ≤ 1 := fun z hz ↦ by
    rw [norm_div, div_le_one (norm_pos_iff.mpr (hden z hz))]
    nlinarith [norm_sq_add_one_sub_norm_sq_sub_one (F z), hF_re z hz, norm_nonneg (F z - 1),
      norm_pos_iff.mpr (hden z hz)]
  have hne1 : ∀ z ∈ ball (0 : ℂ) 1, (F z - 1) / (F z + 1) ≠ 1 := fun z hz h1 ↦ by
    have hre := congrArg re ((div_eq_iff (hden z hz)).mp h1)
    simp only [sub_re, add_re, one_re, one_mul] at hre; linarith
  refine ⟨⟨hdiff, hnorm⟩, hne1, fun z hz ↦ ?_⟩
  have hsub : 1 - (F z - 1) / (F z + 1) ≠ 0 := sub_ne_zero.mpr (hne1 z hz).symm
  have hd := hden z hz; field_simp [hd, hsub]; ring

private lemma re_one_add_div_one_sub_eq (u : ℂ) :
    ((1 + u) / (1 - u)).re = (1 - ‖u‖ ^ 2) / ‖1 - u‖ ^ 2 := by
  rw [div_eq_mul_inv, inv_def, ← mul_assoc, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
  have hnum : ((1 + u) * starRingEnd ℂ (1 - u)).re = 1 - ‖u‖ ^ 2 := by
    rw [← normSq_eq_norm_sq]
    simp only [normSq_apply, mul_re, add_re, sub_re, one_re, conj_re, add_im, sub_im, one_im,
      conj_im]; ring
  rw [hnum, normSq_eq_norm_sq, div_eq_mul_inv]

/-- Whenever `‖u‖ < 1`, the inverse Cayley transform `(1 + u) / (1 - u)` has strictly positive real
part. -/
theorem re_one_add_div_one_sub_pos_of_norm_lt_one {u : ℂ} (hu : ‖u‖ < 1) :
    0 < ((1 + u) / (1 - u)).re := by
  have hne : 1 - u ≠ 0 := (isUnit_one_sub_of_norm_lt_one hu).ne_zero
  rw [re_one_add_div_one_sub_eq]
  exact div_pos (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one hu)
    (sq_pos_of_pos (norm_pos_iff.mpr hne))

/-- **Inverse Cayley transform from Schur to Carathéodory.** If `IsSchurOnDisc ψ` and `ψ z ≠ 1` on
`Metric.ball 0 1`, then `z ↦ (1 + ψ z) / (1 - ψ z)` belongs to `IsCaratheodoryOnDisc` and inverts
back to `ψ` via `z ↦ (F z - 1) / (F z + 1)`. -/
theorem IsSchurOnDisc.isCaratheodoryOnDisc_invCayley {ψ : ℂ → ℂ} (hψ : IsSchurOnDisc ψ)
    (hne : ∀ z ∈ ball (0 : ℂ) 1, ψ z ≠ 1) :
    IsCaratheodoryOnDisc (fun z ↦ (1 + ψ z) / (1 - ψ z)) ∧
      ∀ z ∈ ball (0 : ℂ) 1,
        ((1 + ψ z) / (1 - ψ z) - 1) / ((1 + ψ z) / (1 - ψ z) + 1) = ψ z := by
  have hden : ∀ z ∈ ball (0 : ℂ) 1, 1 - ψ z ≠ 0 := fun z hz ↦ sub_ne_zero.mpr (hne z hz).symm
  have hdiff : DifferentiableOn ℂ (fun z ↦ (1 + ψ z) / (1 - ψ z)) (ball 0 1) :=
    ((differentiableOn_const 1).add hψ.1).div ((differentiableOn_const 1).sub hψ.1) hden
  have hre : ∀ z ∈ ball (0 : ℂ) 1, 0 ≤ ((1 + ψ z) / (1 - ψ z)).re := fun z hz ↦ by
    rw [re_one_add_div_one_sub_eq]
    exact div_nonneg (sub_nonneg.mpr (pow_le_one₀ (norm_nonneg _) (hψ.2 z hz))) (sq_nonneg _)
  refine ⟨isCaratheodoryOnDisc_iff.mpr ⟨hdiff, hre⟩, fun z hz ↦ ?_⟩
  have hd := hden z hz
  have hadd : (1 + ψ z) / (1 - ψ z) + 1 ≠ 0 := add_one_ne_zero_of_re_nonneg (hre z hz)
  field_simp [hd, hadd]; ring

end CayleyBijection

/-! ### The Pick matrix and `Fin 1` criterion -/

section PickMatrix

/-- The Pick matrix associated to nodes `z : ι → ℂ` and target values `w : ι → ℂ`, with entries
`P_{i, j} = (1 - conj (w i) * w j) / (1 - conj (z i) * z j)`. -/
noncomputable def pickMatrix {ι : Type*} (z w : ι → ℂ) : Matrix ι ι ℂ :=
  Matrix.of fun i j ↦ (1 - starRingEnd ℂ (w i) * w j) / (1 - starRingEnd ℂ (z i) * z j)

/-- Definitional formula for `PaperLib.Complex.pickMatrix`. -/
theorem pickMatrix_def {ι : Type*} (z w : ι → ℂ) :
    pickMatrix z w = Matrix.of fun i j ↦
      (1 - starRingEnd ℂ (w i) * w j) / (1 - starRingEnd ℂ (z i) * z j) := by rw [pickMatrix]

@[simp, grind =]
theorem pickMatrix_apply {ι : Type*} (z w : ι → ℂ) (i j : ι) :
    pickMatrix z w i j =
      (1 - starRingEnd ℂ (w i) * w j) / (1 - starRingEnd ℂ (z i) * z j) := by rfl

/-- Every Pick matrix `pickMatrix z w` is Hermitian. -/
theorem isHermitian_pickMatrix {ι : Type*} (z w : ι → ℂ) : (pickMatrix z w).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, pickMatrix_apply, RCLike.star_def, map_div₀, map_sub,
    map_one, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]; ring_nf

/-- Diagonal entry formula `pickMatrix z w i i = (1 - ‖w i‖ ^ 2) / (1 - ‖z i‖ ^ 2)`. -/
theorem pickMatrix_diag {ι : Type*} (z w : ι → ℂ) (i : ι) :
    pickMatrix z w i i = (((1 - ‖w i‖ ^ 2) / (1 - ‖z i‖ ^ 2) : ℝ) : ℂ) := by
  rw [pickMatrix_apply, conj_mul', conj_mul']; push_cast; rfl

/-- Principal submatrices of `pickMatrix z w` along `e : κ → ι` coincide with
`pickMatrix (z ∘ e) (w ∘ e)`. -/
@[simp]
theorem pickMatrix_submatrix {ι κ : Type*} (z w : ι → ℂ) (e : κ → ι) :
    (pickMatrix z w).submatrix e e = pickMatrix (z ∘ e) (w ∘ e) := by ext i j; simp

/-- **One-point Pick matrix criterion.** For `z w : Fin 1 → ℂ` with `‖z 0‖ < 1`,
`(pickMatrix z w).PosSemidef` holds if and only if `‖w 0‖ ≤ 1`. -/
theorem posSemidef_pickMatrix_fin_one_iff {z w : Fin 1 → ℂ} (hz : ‖z 0‖ < 1) :
    (pickMatrix z w).PosSemidef ↔ ‖w 0‖ ≤ 1 := by
  have hz_pos : 0 < 1 - ‖z 0‖ ^ 2 := TauCeti.one_sub_sq_norm_pos_of_norm_lt_one hz
  constructor
  · intro hP
    have hdiag := hP.diag_nonneg (i := 0)
    rw [pickMatrix_diag, zero_le_real, div_nonneg_iff] at hdiag
    rcases hdiag with ⟨hnum, _⟩ | ⟨_, hden⟩
    · nlinarith [norm_nonneg (w 0)]
    · linarith
  · intro hw
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_pickMatrix z w) fun x ↦ ?_
    have hd_nonneg : 0 ≤ (1 - ‖w 0‖ ^ 2) / (1 - ‖z 0‖ ^ 2) :=
      div_nonneg (sub_nonneg.mpr (pow_le_one₀ (norm_nonneg _) hw)) hz_pos.le
    have hquad : star x ⬝ᵥ (pickMatrix z w *ᵥ x) =
        ((((1 - ‖w 0‖ ^ 2) / (1 - ‖z 0‖ ^ 2)) * ‖x 0‖ ^ 2 : ℝ) : ℂ) := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one, Pi.star_apply, RCLike.star_def,
        pickMatrix_diag]
      rw [show starRingEnd ℂ (x 0) * ((((1 - ‖w 0‖ ^ 2) / (1 - ‖z 0‖ ^ 2) : ℝ) : ℂ) * x 0) =
          (((1 - ‖w 0‖ ^ 2) / (1 - ‖z 0‖ ^ 2) : ℝ) : ℂ) * (starRingEnd ℂ (x 0) * x 0) by ring,
        conj_mul']; push_cast; ring
    rw [hquad, zero_le_real]; exact mul_nonneg hd_nonneg (sq_nonneg _)

/-- If `(pickMatrix z w).PosSemidef` holds, then `‖w i‖ ≤ 1` whenever `z i ∈ Metric.ball 0 1`. -/
theorem norm_le_one_of_posSemidef_pickMatrix {ι : Type*} {z w : ι → ℂ}
    (hP : (pickMatrix z w).PosSemidef) {i : ι} (hz : z i ∈ ball (0 : ℂ) 1) : ‖w i‖ ≤ 1 := by
  have hsub : (pickMatrix (fun _ : Fin 1 ↦ z i) (fun _ : Fin 1 ↦ w i)).PosSemidef := by
    simpa [Function.comp_def] using hP.submatrix (fun _ : Fin 1 ↦ i)
  exact (posSemidef_pickMatrix_fin_one_iff (mem_ball_zero_iff.mp hz)).mp hsub

end PickMatrix

/-! ### Schur's algorithm step and analytic deflation equivalence -/

section SchurStep

/-- **Schur reduction step** of `ψ : ℂ → ℂ` at base point `z₀ : ℂ`. -/
noncomputable def schurStep (ψ : ℂ → ℂ) (z₀ : ℂ) : ℂ → ℂ :=
  fun ξ ↦ dslope (TauCeti.schwarzPickConjugate ψ z₀) 0 ((ξ - z₀) / (1 - starRingEnd ℂ z₀ * ξ))

/-- Definitional formula for `PaperLib.Complex.schurStep`. -/
theorem schurStep_def (ψ : ℂ → ℂ) (z₀ : ℂ) : schurStep ψ z₀ = fun ξ ↦
    dslope (TauCeti.schwarzPickConjugate ψ z₀) 0 ((ξ - z₀) / (1 - starRingEnd ℂ z₀ * ξ)) := by rfl

@[simp, grind =]
theorem schurStep_apply (ψ : ℂ → ℂ) (z₀ ξ : ℂ) : schurStep ψ z₀ ξ =
    dslope (TauCeti.schwarzPickConjugate ψ z₀) 0 ((ξ - z₀) / (1 - starRingEnd ℂ z₀ * ξ)) := by rfl

/-- **Inverse Schur step** reconstructing a map from `φ : ℂ → ℂ` at `(z₀, w₀)`. -/
noncomputable def schurUnstep (φ : ℂ → ℂ) (z₀ w₀ : ℂ) : ℂ → ℂ :=
  fun z ↦ let b := (z - z₀) / (1 - starRingEnd ℂ z₀ * z)
    (b * φ z + w₀) / (1 + starRingEnd ℂ w₀ * (b * φ z))

/-- Definitional formula for `PaperLib.Complex.schurUnstep`. -/
theorem schurUnstep_def (φ : ℂ → ℂ) (z₀ w₀ : ℂ) :
    schurUnstep φ z₀ w₀ = fun z ↦ let b := (z - z₀) / (1 - starRingEnd ℂ z₀ * z)
      (b * φ z + w₀) / (1 + starRingEnd ℂ w₀ * (b * φ z)) := by rfl

@[simp, grind =]
theorem schurUnstep_apply (φ : ℂ → ℂ) (z₀ w₀ z : ℂ) :
    schurUnstep φ z₀ w₀ z = (((z - z₀) / (1 - starRingEnd ℂ z₀ * z)) * φ z + w₀) /
      (1 + starRingEnd ℂ w₀ * (((z - z₀) / (1 - starRingEnd ℂ z₀ * z)) * φ z)) := by rfl

/-- At the base point `z₀`, `schurUnstep φ z₀ w₀ z₀ = w₀`. -/
theorem schurUnstep_same (φ : ℂ → ℂ) (z₀ w₀ : ℂ) : schurUnstep φ z₀ w₀ z₀ = w₀ := by simp

/-- **Deflated Schur target** at `(zᵢ, wᵢ)` relative to a pivot `(z₀, w₀)`. -/
noncomputable def schurTarget (z₀ w₀ zᵢ wᵢ : ℂ) : ℂ :=
  ((wᵢ - w₀) / (1 - starRingEnd ℂ w₀ * wᵢ)) / ((zᵢ - z₀) / (1 - starRingEnd ℂ z₀ * zᵢ))

/-- Definitional formula for `PaperLib.Complex.schurTarget`. -/
theorem schurTarget_def : schurTarget = fun z₀ w₀ zᵢ wᵢ ↦
    ((wᵢ - w₀) / (1 - starRingEnd ℂ w₀ * wᵢ)) / ((zᵢ - z₀) / (1 - starRingEnd ℂ z₀ * zᵢ)) := by rfl

@[simp, grind =]
theorem schurTarget_apply (z₀ w₀ zᵢ wᵢ : ℂ) : schurTarget z₀ w₀ zᵢ wᵢ =
    ((wᵢ - w₀) / (1 - starRingEnd ℂ w₀ * wᵢ)) / ((zᵢ - z₀) / (1 - starRingEnd ℂ z₀ * zᵢ)) := by rfl

/-- If `IsSchurOnDisc ψ`, `z₀ ∈ Metric.ball 0 1`, and `‖ψ z₀‖ < 1`, then `schurStep ψ z₀` belongs
to `IsSchurOnDisc`. -/
theorem IsSchurOnDisc.isSchurOnDisc_schurStep {ψ : ℂ → ℂ} (hψ : IsSchurOnDisc ψ) {z₀ : ℂ}
    (hz₀ : z₀ ∈ ball (0 : ℂ) 1) (hw₀ : ‖ψ z₀‖ < 1) : IsSchurOnDisc (schurStep ψ z₀) := by
  have hz₀_lt : ‖z₀‖ < 1 := mem_ball_zero_iff.mp hz₀
  obtain ⟨hg_diff, hg_maps, hg_zero⟩ :=
    TauCeti.differentiableOn_and_mapsTo_ball_and_apply_zero_schwarzPickConjugate
      hψ.1 (hψ.mapsTo_ball_of_norm_lt_one hz₀ hw₀) hz₀_lt
  have hds_closed : MapsTo (TauCeti.schwarzPickConjugate ψ z₀) (ball 0 1)
      (closedBall (TauCeti.schwarzPickConjugate ψ z₀ 0) 1) := fun ζ hζ ↦ by
    rw [hg_zero]; exact ball_subset_closedBall (hg_maps hζ)
  have hds_schur : IsSchurOnDisc (dslope (TauCeti.schwarzPickConjugate ψ z₀) 0) :=
    ⟨(differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self one_pos))).mpr hg_diff,
      fun ζ hζ ↦ (norm_dslope_le_div_of_mapsTo_ball hg_diff hds_closed hζ).trans_eq (div_one 1)⟩
  exact hds_schur.comp_mapsTo
    (TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one hz₀_lt)
    (TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one hz₀_lt)

/-- For `ξ ∈ Metric.ball 0 1` distinct from `z₀ ∈ Metric.ball 0 1`, `schurStep ψ z₀ ξ` equals
`schurTarget z₀ (ψ z₀) ξ (ψ ξ)`. -/
theorem schurStep_eq_schurTarget (ψ : ℂ → ℂ) {z₀ ξ : ℂ} (hz₀ : z₀ ∈ ball (0 : ℂ) 1)
    (hξ : ξ ∈ ball (0 : ℂ) 1) (hne : ξ ≠ z₀) :
    schurStep ψ z₀ ξ = schurTarget z₀ (ψ z₀) ξ (ψ ξ) := by
  have hb_ne : (ξ - z₀) / (1 - starRingEnd ℂ z₀ * ξ) ≠ 0 :=
    div_ne_zero (sub_ne_zero.mpr hne) (TauCeti.one_sub_conj_mul_ne_zero_of_mem_ball hξ hz₀)
  rw [schurStep_apply, dslope_of_ne _ hb_ne, slope_def_field,
    TauCeti.schwarzPickConjugate_apply_zero, sub_zero, sub_zero,
    TauCeti.schwarzPickConjugate_apply_unitDiscMoebiusFormula (mem_ball_zero_iff.mp hz₀)
      (mem_ball_zero_iff.mp hξ), schurTarget_apply]

/-- **Left inversion of Schur's step.** If `IsSchurOnDisc ψ`, `z₀ ∈ Metric.ball 0 1`, and
`‖ψ z₀‖ < 1`, then `schurUnstep (schurStep ψ z₀) z₀ (ψ z₀)` agrees with `ψ` on `Metric.ball 0 1`. -/
theorem eqOn_schurUnstep_schurStep {ψ : ℂ → ℂ} (hψ : IsSchurOnDisc ψ) {z₀ : ℂ}
    (hz₀ : z₀ ∈ ball (0 : ℂ) 1) (hw₀ : ‖ψ z₀‖ < 1) :
    EqOn (schurUnstep (schurStep ψ z₀) z₀ (ψ z₀)) ψ (ball 0 1) := by
  intro z hz
  have hb_mul : ((z - z₀) / (1 - starRingEnd ℂ z₀ * z)) * schurStep ψ z₀ z =
      (ψ z - ψ z₀) / (1 - starRingEnd ℂ (ψ z₀) * ψ z) := by
    have hsub := sub_smul_dslope (TauCeti.schwarzPickConjugate ψ z₀) 0
      ((z - z₀) / (1 - starRingEnd ℂ z₀ * z))
    rw [sub_zero, smul_eq_mul, TauCeti.schwarzPickConjugate_apply_zero, sub_zero] at hsub
    rw [schurStep_apply, hsub]
    exact TauCeti.schwarzPickConjugate_apply_unitDiscMoebiusFormula
      (mem_ball_zero_iff.mp hz₀) (mem_ball_zero_iff.mp hz)
  have hinv := TauCeti.leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one hw₀
    (hψ.mapsTo_ball_of_norm_lt_one hz₀ hw₀ hz)
  rw [schurUnstep_apply, hb_mul]
  simpa [sub_neg_eq_add, map_neg, neg_mul] using hinv

/-- If `IsSchurOnDisc φ`, `z₀ ∈ Metric.ball 0 1`, and `‖w₀‖ < 1`, then `schurUnstep φ z₀ w₀` maps
`Metric.ball 0 1` strictly into `Metric.ball 0 1`. -/
theorem IsSchurOnDisc.mapsTo_ball_schurUnstep {φ : ℂ → ℂ} (hφ : IsSchurOnDisc φ) {z₀ w₀ : ℂ}
    (hz₀ : z₀ ∈ ball (0 : ℂ) 1) (hw₀ : ‖w₀‖ < 1) :
    MapsTo (schurUnstep φ z₀ w₀) (ball 0 1) (ball 0 1) := fun z hz ↦ by
  have hb_mem := TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one
    (mem_ball_zero_iff.mp hz₀) hz
  have hu_mem : ((z - z₀) / (1 - starRingEnd ℂ z₀ * z)) * φ z ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hφ.2 z hz)).trans_lt
      (mem_ball_zero_iff.mp hb_mem)
  simpa [schurUnstep_apply, sub_neg_eq_add, map_neg, neg_mul] using
    TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one (a := -w₀) (by simpa using hw₀) hu_mem

/-- If `IsSchurOnDisc φ`, `z₀ ∈ Metric.ball 0 1`, and `‖w₀‖ < 1`, then `schurUnstep φ z₀ w₀`
belongs to `IsSchurOnDisc`. -/
theorem IsSchurOnDisc.isSchurOnDisc_schurUnstep {φ : ℂ → ℂ} (hφ : IsSchurOnDisc φ) {z₀ w₀ : ℂ}
    (hz₀ : z₀ ∈ ball (0 : ℂ) 1) (hw₀ : ‖w₀‖ < 1) : IsSchurOnDisc (schurUnstep φ z₀ w₀) := by
  have hz₀_lt : ‖z₀‖ < 1 := mem_ball_zero_iff.mp hz₀
  let u : ℂ → ℂ := fun z ↦ ((z - z₀) / (1 - starRingEnd ℂ z₀ * z)) * φ z
  have hu_maps : MapsTo u (ball 0 1) (ball 0 1) := fun z hz ↦ by
    rw [mem_ball_zero_iff]; dsimp only [u]; rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hφ.2 z hz)).trans_lt
      (mem_ball_zero_iff.mp (TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one hz₀_lt hz))
  have hdiff : DifferentiableOn ℂ (schurUnstep φ z₀ w₀) (ball 0 1) :=
    ((TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one (a := -w₀)
      (by simpa using hw₀)).comp
        ((TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one hz₀_lt).mul hφ.1)
        hu_maps).congr fun z _ ↦ by
          simp [Function.comp_apply, schurUnstep_apply, sub_neg_eq_add, map_neg, neg_mul]
  exact ⟨hdiff, fun z hz ↦ (mem_ball_zero_iff.mp (hφ.mapsTo_ball_schurUnstep hz₀ hw₀ hz)).le⟩

/-- **Right inversion of Schur's step.** If `IsSchurOnDisc φ`, `z₀ ∈ Metric.ball 0 1`, and
`‖w₀‖ < 1`, then `schurStep (schurUnstep φ z₀ w₀) z₀` agrees with `φ` on `Metric.ball 0 1`. -/
theorem eqOn_schurStep_schurUnstep {φ : ℂ → ℂ} (hφ : IsSchurOnDisc φ) {z₀ w₀ : ℂ}
    (hz₀ : z₀ ∈ ball (0 : ℂ) 1) (hw₀ : ‖w₀‖ < 1) :
    EqOn (schurStep (schurUnstep φ z₀ w₀) z₀) φ (ball 0 1) := by
  have hz₀_lt : ‖z₀‖ < 1 := mem_ball_zero_iff.mp hz₀
  have hneg_z₀ : ‖-z₀‖ < 1 := by simpa using hz₀_lt
  have hneg_w₀ : ‖-w₀‖ < 1 := by simpa using hw₀
  let m : ℂ → ℂ := fun ζ ↦ (ζ - (-z₀)) / (1 - starRingEnd ℂ (-z₀) * ζ)
  let h : ℂ → ℂ := φ ∘ m
  have hh_diff : DifferentiableOn ℂ h (ball 0 1) :=
    hφ.1.comp (TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one hneg_z₀)
      (TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one hneg_z₀)
  have hg_eq : ∀ ζ ∈ ball (0 : ℂ) 1,
      TauCeti.schwarzPickConjugate (schurUnstep φ z₀ w₀) z₀ ζ = ζ * h ζ := fun ζ hζ ↦ by
    have hb_m : (m ζ - z₀) / (1 - starRingEnd ℂ z₀ * m ζ) = ζ := by
      simpa [m] using TauCeti.leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one hneg_z₀ hζ
    have hu_mem : ζ * h ζ ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (hφ.2 (m ζ)
        (TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one hneg_z₀ hζ))).trans_lt
        (mem_ball_zero_iff.mp hζ)
    have hinv_w := TauCeti.leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one hneg_w₀ hu_mem
    rw [TauCeti.schwarzPickConjugate_def]; simp only [Function.comp_apply, schurUnstep_same]
    change (schurUnstep φ z₀ w₀ (m ζ) - w₀) /
        (1 - starRingEnd ℂ w₀ * schurUnstep φ z₀ w₀ (m ζ)) = ζ * h ζ
    rw [schurUnstep_apply, hb_m]; simpa [h, m, sub_neg_eq_add, map_neg, neg_mul] using hinv_w
  have hdslope_eq : ∀ ζ ∈ ball (0 : ℂ) 1,
      dslope (TauCeti.schwarzPickConjugate (schurUnstep φ z₀ w₀) z₀) 0 ζ = h ζ := fun ζ hζ ↦ by
    rcases eq_or_ne ζ 0 with rfl | hζ_ne
    · have hev : TauCeti.schwarzPickConjugate (schurUnstep φ z₀ w₀) z₀ =ᶠ[𝓝 0]
          (fun w ↦ w * h w) := Filter.eventually_of_mem (ball_mem_nhds 0 one_pos) hg_eq
      have hd_prod : HasDerivAt (fun w ↦ w * h w) (1 * h 0 + 0 * deriv h 0) 0 :=
        (hasDerivAt_id 0).mul (hh_diff.differentiableAt (ball_mem_nhds 0 one_pos)).hasDerivAt
      rw [dslope_same, hev.deriv_eq, hd_prod.deriv]; ring
    · rw [dslope_of_ne _ hζ_ne, slope_def_field, TauCeti.schwarzPickConjugate_apply_zero,
        sub_zero, sub_zero, hg_eq ζ hζ, mul_div_cancel_left₀ _ hζ_ne]
  intro ξ hξ
  rw [schurStep_apply, hdslope_eq _
    (TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one hz₀_lt hξ)]
  exact congrArg φ (TauCeti.leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one hz₀_lt hξ)

/-- If `φ zᵢ = schurTarget z₀ w₀ zᵢ wᵢ` at `zᵢ ∈ Metric.ball 0 1` (`zᵢ ≠ z₀`) with
`z₀ ∈ Metric.ball 0 1`, `‖w₀‖ < 1`, and `‖wᵢ‖ ≤ 1`, then `schurUnstep φ z₀ w₀ zᵢ = wᵢ`. -/
theorem schurUnstep_eq_of_eq_schurTarget {φ : ℂ → ℂ} {z₀ w₀ zᵢ wᵢ : ℂ}
    (hz₀ : z₀ ∈ ball (0 : ℂ) 1) (hzi : zᵢ ∈ ball (0 : ℂ) 1) (hne : zᵢ ≠ z₀)
    (hw₀ : ‖w₀‖ < 1) (hwi : ‖wᵢ‖ ≤ 1) (hval : φ zᵢ = schurTarget z₀ w₀ zᵢ wᵢ) :
    schurUnstep φ z₀ w₀ zᵢ = wᵢ := by
  have hb_ne : (zᵢ - z₀) / (1 - starRingEnd ℂ z₀ * zᵢ) ≠ 0 :=
    div_ne_zero (sub_ne_zero.mpr hne) (TauCeti.one_sub_conj_mul_ne_zero_of_mem_ball hzi hz₀)
  have hden_wi := TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hwi hw₀
  have hden_w0 := TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hw₀.le hw₀
  have hprod : ((zᵢ - z₀) / (1 - starRingEnd ℂ z₀ * zᵢ)) * φ zᵢ =
      (wᵢ - w₀) / (1 - starRingEnd ℂ w₀ * wᵢ) := by
    rw [hval, schurTarget_apply, mul_div_cancel₀ _ hb_ne]
  have hnum : (wᵢ - w₀) / (1 - starRingEnd ℂ w₀ * wᵢ) + w₀ =
      (wᵢ * (1 - starRingEnd ℂ w₀ * w₀)) / (1 - starRingEnd ℂ w₀ * wᵢ) := by
    rw [div_add', div_eq_div_iff hden_wi hden_wi]; · ring
    · exact hden_wi
  have hden2 : 1 + starRingEnd ℂ w₀ * ((wᵢ - w₀) / (1 - starRingEnd ℂ w₀ * wᵢ)) =
      (1 - starRingEnd ℂ w₀ * w₀) / (1 - starRingEnd ℂ w₀ * wᵢ) := by
    rw [mul_div_assoc', one_add_div hden_wi]; congr 1; ring
  rw [schurUnstep_apply, hprod, hnum, hden2, div_div_div_cancel_right₀ hden_wi,
    mul_div_cancel_right₀ _ hden_w0]

/-- **Analytic Schur step equivalence (`‖w₀‖ < 1`).** For `z₀ ∈ Metric.ball 0 1`, `‖w₀‖ < 1`, and
nodes `z : ι → ℂ` in `Metric.ball 0 1 \ {z₀}`, a Schur function interpolating `z₀ ↦ w₀` and
`z i ↦ w i` exists iff `‖w i‖ ≤ 1` for all `i` and a Schur function interpolates the deflated
targets `z i ↦ schurTarget z₀ w₀ (z i) (w i)`. -/
theorem exists_isSchurOnDisc_option_iff_of_norm_lt_one {ι : Type*} {z₀ w₀ : ℂ} {z w : ι → ℂ}
    (hz₀ : z₀ ∈ ball (0 : ℂ) 1) (hz : ∀ i, z i ∈ ball (0 : ℂ) 1) (hne : ∀ i, z i ≠ z₀)
    (hw₀ : ‖w₀‖ < 1) :
    (∃ ψ : ℂ → ℂ, IsSchurOnDisc ψ ∧ ψ z₀ = w₀ ∧ ∀ i, ψ (z i) = w i) ↔
      (∀ i, ‖w i‖ ≤ 1) ∧
        ∃ φ : ℂ → ℂ, IsSchurOnDisc φ ∧ ∀ i, φ (z i) = schurTarget z₀ w₀ (z i) (w i) := by
  constructor
  · rintro ⟨ψ, hψ, hψ₀, hψi⟩
    refine ⟨fun i ↦ hψi i ▸ hψ.2 (z i) (hz i), schurStep ψ z₀,
      hψ.isSchurOnDisc_schurStep hz₀ (by rwa [hψ₀]), fun i ↦ ?_⟩
    rw [schurStep_eq_schurTarget ψ hz₀ (hz i) (hne i), hψ₀, hψi i]
  · rintro ⟨hwi, φ, hφ, hφi⟩
    exact ⟨schurUnstep φ z₀ w₀, hφ.isSchurOnDisc_schurUnstep hz₀ hw₀, schurUnstep_same φ z₀ w₀,
      fun i ↦ schurUnstep_eq_of_eq_schurTarget hz₀ (hz i) (hne i) hw₀ (hwi i) (hφi i)⟩

/-- **Extremal two-point uniqueness.** When `z₀, z₁ ∈ Metric.ball 0 1` (`z₁ ≠ z₀`), `‖w₀‖ < 1`,
and `pseudoHyperbolicExpr w₁ w₀ = pseudoHyperbolicExpr z₁ z₀`, `u = schurTarget z₀ w₀ z₁ w₁` has
unit norm and every Schur interpolant agrees with `schurUnstep (fun _ ↦ u) z₀ w₀` on
`Metric.ball 0 1`. -/
theorem eqOn_schurUnstep_const_of_pseudoHyperbolicExpr_eq {ψ : ℂ → ℂ} {z₀ w₀ z₁ w₁ : ℂ}
    (hψ : IsSchurOnDisc ψ) (hz₀ : z₀ ∈ ball (0 : ℂ) 1) (hz₁ : z₁ ∈ ball (0 : ℂ) 1)
    (hne : z₁ ≠ z₀) (hw₀ : ‖w₀‖ < 1)
    (hrho : TauCeti.pseudoHyperbolicExpr w₁ w₀ = TauCeti.pseudoHyperbolicExpr z₁ z₀)
    (hψ₀ : ψ z₀ = w₀) (hψ₁ : ψ z₁ = w₁) :
    ‖schurTarget z₀ w₀ z₁ w₁‖ = 1 ∧
      EqOn ψ (schurUnstep (fun _ ↦ schurTarget z₀ w₀ z₁ w₁) z₀ w₀) (ball 0 1) := by
  have hrho_pos : 0 < TauCeti.pseudoHyperbolicExpr z₁ z₀ :=
    lt_of_le_of_ne (TauCeti.pseudoHyperbolicExpr_nonneg z₁ z₀)
      (Ne.symm ((TauCeti.pseudoHyperbolicExpr_eq_zero_iff_of_mem_ball hz₁ hz₀).not.mpr hne))
  have hu_norm : ‖schurTarget z₀ w₀ z₁ w₁‖ = 1 := by
    rw [schurTarget_apply, norm_div, ← TauCeti.pseudoHyperbolicExpr_def,
      ← TauCeti.pseudoHyperbolicExpr_def, hrho, div_self hrho_pos.ne']
  have hw₀' : ‖ψ z₀‖ < 1 := by rwa [hψ₀]
  have hstep_z₁ : schurStep ψ z₀ z₁ = schurTarget z₀ w₀ z₁ w₁ := by
    rw [schurStep_eq_schurTarget ψ hz₀ hz₁ hne, hψ₀, hψ₁]
  have hstep_const : EqOn (schurStep ψ z₀) (fun _ ↦ schurTarget z₀ w₀ z₁ w₁) (ball 0 1) := by
    have hconst := (hψ.isSchurOnDisc_schurStep hz₀ hw₀').eqOn_const_of_norm_eq_one hz₁
      (by rw [hstep_z₁, hu_norm])
    exact fun z hz ↦ (hconst hz).trans hstep_z₁
  refine ⟨hu_norm, fun z hz ↦ ?_⟩
  rw [← eqOn_schurUnstep_schurStep hψ hz₀ hw₀' hz, hψ₀, schurUnstep_apply, schurUnstep_apply,
    hstep_const hz]

/-- **Boundary degenerate analytic equivalence (`‖w₀‖ = 1`).** For `z₀ ∈ Metric.ball 0 1`,
`‖w₀‖ = 1`, and `z : ι → ℂ` in `Metric.ball 0 1`, a Schur function satisfying `ψ z₀ = w₀` and
`ψ (z i) = w i` exists if and only if `w i = w₀` for every `i`. -/
theorem exists_isSchurOnDisc_option_iff_of_norm_eq_one {ι : Type*} {z₀ w₀ : ℂ} {z w : ι → ℂ}
    (hz₀ : z₀ ∈ ball (0 : ℂ) 1) (hz : ∀ i, z i ∈ ball (0 : ℂ) 1) (hw₀ : ‖w₀‖ = 1) :
    (∃ ψ : ℂ → ℂ, IsSchurOnDisc ψ ∧ ψ z₀ = w₀ ∧ ∀ i, ψ (z i) = w i) ↔ ∀ i, w i = w₀ := by
  constructor
  · rintro ⟨ψ, hψ, hψ₀, hψi⟩ i
    rw [← hψi i, hψ.eqOn_const_of_norm_eq_one hz₀ (by rw [hψ₀, hw₀]) (hz i), hψ₀]
  · exact fun hw ↦ ⟨fun _ ↦ w₀, isSchurOnDisc_const hw₀.le, rfl, fun i ↦ (hw i).symm⟩

end SchurStep

/-! ### Pick matrix Schur complement congruence and `Fin 2` characterizations -/

section SchurComplementPick

private def unitSumEquivOption (ι : Type*) : Unit ⊕ ι ≃ Option ι where
  toFun := Sum.elim (fun _ ↦ none) some
  invFun o := o.elim (Sum.inl ()) Sum.inr
  left_inv x := by cases x <;> rfl
  right_inv o := by cases o <;> rfl

/-- Explicit diagonal congruence multiplier relating the Schur complement of the `Option.none`
pivot in `pickMatrix` to the deflated Pick matrix on `ι`. -/
noncomputable def schurCongruenceDiag {ι : Type*} (z₀ w₀ : ℂ) (z w : ι → ℂ) (i : ι) : ℂ :=
  ((z i - z₀) * (1 - starRingEnd ℂ w₀ * w i)) /
    ((Real.sqrt (1 - ‖w₀‖ ^ 2) : ℂ) * (1 - starRingEnd ℂ z₀ * z i))

/-- **Pick matrix Schur complement congruence identity.** On `Option ι` with pivot `(z₀, w₀)`
(`z₀ ∈ Metric.ball 0 1`, `‖w₀‖ < 1`), nodes `z i ∈ Metric.ball 0 1 \ {z₀}`, and targets with
`1 - conj w₀ * w i ≠ 0`, the Schur complement `D - Bᴴ * A⁻¹ * B` of the `none` pivot equals
`(diagonal c)ᴴ * pickMatrix z (fun i ↦ schurTarget z₀ w₀ (z i) (w i)) * diagonal c` with
nonvanishing `c = schurCongruenceDiag z₀ w₀ z w`. -/
theorem schurComplement_pickMatrix_option_eq_conjTranspose_mul_mul {ι : Type*} [Fintype ι]
    [DecidableEq ι] {z₀ w₀ : ℂ} {z w : ι → ℂ}
    (hz₀ : z₀ ∈ ball (0 : ℂ) 1) (hz : ∀ i, z i ∈ ball (0 : ℂ) 1) (hne : ∀ i, z i ≠ z₀)
    (hw₀ : ‖w₀‖ < 1) (hw_den : ∀ i, 1 - starRingEnd ℂ w₀ * w i ≠ 0) :
    let P := pickMatrix (fun o : Option ι ↦ o.elim z₀ z) (fun o : Option ι ↦ o.elim w₀ w)
    let A : Matrix Unit Unit ℂ := Matrix.of fun _ _ ↦ P none none
    let B : Matrix Unit ι ℂ := Matrix.of fun _ j ↦ P none (some j)
    let D : Matrix ι ι ℂ := pickMatrix z w
    let c := schurCongruenceDiag z₀ w₀ z w
    (∀ i, c i ≠ 0) ∧ D - Bᴴ * A⁻¹ * B = (Matrix.diagonal c)ᴴ *
      pickMatrix z (fun k ↦ schurTarget z₀ w₀ (z k) (w k)) * Matrix.diagonal c := by
  intro P A B D c
  have hw₀_pos : 0 < 1 - ‖w₀‖ ^ 2 := TauCeti.one_sub_sq_norm_pos_of_norm_lt_one hw₀
  have hz₀_pos := TauCeti.one_sub_sq_norm_pos_of_norm_lt_one (mem_ball_zero_iff.mp hz₀)
  let s : ℝ := Real.sqrt (1 - ‖w₀‖ ^ 2)
  have hs_ne : (s : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hw₀_pos).ne'
  have hs_sq : (s : ℂ) * (s : ℂ) = 1 - starRingEnd ℂ w₀ * w₀ := by
    rw [conj_mul']; norm_cast; rw [← sq, Real.sq_sqrt hw₀_pos.le]
  have hz_den0 : ∀ k, 1 - starRingEnd ℂ z₀ * z k ≠ 0 :=
    fun k ↦ TauCeti.one_sub_conj_mul_ne_zero_of_mem_ball (hz k) hz₀
  have hz_den0' : ∀ k, 1 - starRingEnd ℂ (z k) * z₀ ≠ 0 :=
    fun k ↦ TauCeti.one_sub_conj_mul_ne_zero_of_mem_ball hz₀ (hz k)
  have hP00_ne : P none none ≠ 0 := by
    rw [show P none none = (((1 - ‖w₀‖ ^ 2) / (1 - ‖z₀‖ ^ 2) : ℝ) : ℂ) from
      pickMatrix_diag _ _ none]
    exact ofReal_ne_zero.mpr (div_pos hw₀_pos hz₀_pos).ne'
  have hA_inv : A⁻¹ () () = (1 - starRingEnd ℂ z₀ * z₀) / (1 - starRingEnd ℂ w₀ * w₀) := by
    have hmul : A * Matrix.of (fun _ _ : Unit ↦ (P none none)⁻¹) = 1 := by
      ext ⟨⟩ ⟨⟩; simp [A, Matrix.mul_apply, mul_inv_cancel₀ hP00_ne]
    rw [Matrix.inv_eq_right_inv hmul, Matrix.of_apply]
    change ((1 - starRingEnd ℂ w₀ * w₀) / (1 - starRingEnd ℂ z₀ * z₀))⁻¹ = _; rw [inv_div]
  refine ⟨fun k ↦ div_ne_zero (mul_ne_zero (sub_ne_zero.mpr (hne k)) (hw_den k))
    (mul_ne_zero hs_ne (hz_den0 k)), Matrix.ext fun i j ↦ ?_⟩
  have hct : ∀ k, c k * schurTarget z₀ w₀ (z k) (w k) = (w k - w₀) / (s : ℂ) := fun k ↦ by
    have hb_ne : (z k - z₀) / (1 - starRingEnd ℂ z₀ * z k) ≠ 0 :=
      div_ne_zero (sub_ne_zero.mpr (hne k)) (hz_den0 k)
    dsimp only [c, schurCongruenceDiag, s]
    have hrew : ((z k - z₀) * (1 - starRingEnd ℂ w₀ * w k)) /
          ((Real.sqrt (1 - ‖w₀‖ ^ 2) : ℂ) * (1 - starRingEnd ℂ z₀ * z k)) =
        (((z k - z₀) / (1 - starRingEnd ℂ z₀ * z k)) * (1 - starRingEnd ℂ w₀ * w k)) /
          (Real.sqrt (1 - ‖w₀‖ ^ 2) : ℂ) := by
      rw [div_mul_eq_mul_div, div_div, mul_comm (1 - starRingEnd ℂ z₀ * z k)]
    rw [hrew, schurTarget_apply, div_mul_eq_mul_div, mul_comm _ (_ / _),
      ← mul_assoc, div_mul_cancel₀ _ hb_ne, div_mul_cancel₀ _ (hw_den k)]
  have hlhs : (D - Bᴴ * A⁻¹ * B) i j =
      (1 - starRingEnd ℂ (w i) * w j) / (1 - starRingEnd ℂ (z i) * z j) -
        ((1 - starRingEnd ℂ (w i) * w₀) / (1 - starRingEnd ℂ (z i) * z₀)) *
          ((1 - starRingEnd ℂ z₀ * z₀) / (1 - starRingEnd ℂ w₀ * w₀)) *
          ((1 - starRingEnd ℂ w₀ * w j) / (1 - starRingEnd ℂ z₀ * z j)) := by
    simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.univ_punit,
      Finset.sum_singleton, RCLike.star_def, D, B, P, Matrix.of_apply, pickMatrix_apply,
      Option.elim_none, Option.elim_some, hA_inv, map_div₀, map_sub, map_one, map_mul,
      RingHomCompTriple.comp_apply, RingHom.id_apply]
    rw [mul_comm w₀ (starRingEnd ℂ (w i)), mul_comm z₀ (starRingEnd ℂ (z i))]
  have hrhs : ((Matrix.diagonal c)ᴴ *
        pickMatrix z (fun k ↦ schurTarget z₀ w₀ (z k) (w k)) * Matrix.diagonal c) i j =
      (starRingEnd ℂ (c i) * c j -
        starRingEnd ℂ ((w i - w₀) / (s : ℂ)) * ((w j - w₀) / (s : ℂ))) /
        (1 - starRingEnd ℂ (z i) * z j) := by
    rw [Matrix.diagonal_conjTranspose, Matrix.mul_diagonal, Matrix.diagonal_mul]
    simp only [Pi.star_apply, RCLike.star_def, pickMatrix_apply]
    rw [show (starRingEnd ℂ (c i) * ((1 - starRingEnd ℂ (schurTarget z₀ w₀ (z i) (w i)) *
          schurTarget z₀ w₀ (z j) (w j)) / (1 - starRingEnd ℂ (z i) * z j))) * c j =
        (starRingEnd ℂ (c i) * c j - starRingEnd ℂ (c i * schurTarget z₀ w₀ (z i) (w i)) *
          (c j * schurTarget z₀ w₀ (z j) (w j))) / (1 - starRingEnd ℂ (z i) * z j) by
      rw [map_mul]; ring, hct i, hct j]
  have hcc : starRingEnd ℂ (c i) * c j =
      (starRingEnd ℂ (z i - z₀) * (1 - starRingEnd ℂ (w i) * w₀) *
        ((z j - z₀) * (1 - starRingEnd ℂ w₀ * w j))) /
      ((1 - starRingEnd ℂ w₀ * w₀) * (1 - starRingEnd ℂ (z i) * z₀) *
        (1 - starRingEnd ℂ z₀ * z j)) := by
    dsimp only [c, schurCongruenceDiag]
    simp only [map_div₀, map_mul, map_sub, map_one, RingHomCompTriple.comp_apply,
      RingHom.id_apply, conj_ofReal]
    rw [div_mul_div_comm]; congr 1
    · ring
    · rw [show ((s : ℂ) * (1 - z₀ * starRingEnd ℂ (z i))) * ((s : ℂ) * (1 - starRingEnd ℂ z₀ * z j))
        = ((s : ℂ) * (s : ℂ)) * (1 - starRingEnd ℂ (z i) * z₀) * (1 - starRingEnd ℂ z₀ * z j) by
        ring, hs_sq]
  have hww : starRingEnd ℂ ((w i - w₀) / (s : ℂ)) * ((w j - w₀) / (s : ℂ)) =
      (starRingEnd ℂ (w i - w₀) * (w j - w₀)) / (1 - starRingEnd ℂ w₀ * w₀) := by
    rw [map_div₀, conj_ofReal, div_mul_div_comm, hs_sq]
  have hw00_ne := TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hw₀.le hw₀
  have hzij_ne := TauCeti.one_sub_conj_mul_ne_zero_of_mem_ball (hz j) (hz i)
  rw [hlhs, hrhs, hcc, hww, div_mul_div_comm, div_mul_div_comm,
    div_sub_div _ _ hzij_ne (mul_ne_zero (mul_ne_zero (hz_den0' i) hw00_ne) (hz_den0 j)),
    show (starRingEnd ℂ (w i - w₀) * (w j - w₀)) / (1 - starRingEnd ℂ w₀ * w₀) =
      (starRingEnd ℂ (w i - w₀) * (w j - w₀) *
        ((1 - starRingEnd ℂ (z i) * z₀) * (1 - starRingEnd ℂ z₀ * z j))) /
      ((1 - starRingEnd ℂ w₀ * w₀) * (1 - starRingEnd ℂ (z i) * z₀) *
        (1 - starRingEnd ℂ z₀ * z j)) by
      rw [mul_assoc (1 - starRingEnd ℂ w₀ * w₀),
        mul_div_mul_right _ _ (mul_ne_zero (hz_den0' i) (hz_den0 j))],
    ← sub_div, div_div, map_sub, map_sub]
  exact div_eq_div_iff
    (mul_ne_zero hzij_ne (mul_ne_zero (mul_ne_zero (hz_den0' i) hw00_ne) (hz_den0 j)))
    (mul_ne_zero (mul_ne_zero (mul_ne_zero hw00_ne (hz_den0' i)) (hz_den0 j)) hzij_ne)
    |>.mpr (by ring)

/-- **Pick matrix one-step equivalence (`‖w₀‖ < 1`).** On `Option ι` (`[Finite ι]`) with pivot
`(z₀, w₀)` (`z₀ ∈ Metric.ball 0 1`, `‖w₀‖ < 1`) and nodes `z i ∈ Metric.ball 0 1 \ {z₀}`, the
augmented Pick matrix is positive semidefinite iff `‖w i‖ ≤ 1` for all `i` and the deflated Pick
matrix `pickMatrix z (fun k ↦ schurTarget z₀ w₀ (z k) (w k))` is positive semidefinite. -/
theorem posSemidef_pickMatrix_option_iff_of_norm_lt_one {ι : Type*} [Finite ι]
    {z₀ w₀ : ℂ} {z w : ι → ℂ}
    (hz₀ : z₀ ∈ ball (0 : ℂ) 1) (hz : ∀ i, z i ∈ ball (0 : ℂ) 1) (hne : ∀ i, z i ≠ z₀)
    (hw₀ : ‖w₀‖ < 1) :
    (pickMatrix (fun o : Option ι ↦ o.elim z₀ z) (fun o : Option ι ↦ o.elim w₀ w)).PosSemidef ↔
      (∀ i, ‖w i‖ ≤ 1) ∧
        (pickMatrix z (fun k ↦ schurTarget z₀ w₀ (z k) (w k))).PosSemidef := by
  classical
  have := Fintype.ofFinite ι
  let P := pickMatrix (fun o : Option ι ↦ o.elim z₀ z) (fun o : Option ι ↦ o.elim w₀ w)
  let A : Matrix Unit Unit ℂ := Matrix.of fun _ _ ↦ P none none
  let B : Matrix Unit ι ℂ := Matrix.of fun _ j ↦ P none (some j)
  let D : Matrix ι ι ℂ := pickMatrix z w
  have hsub_blocks : P.submatrix (unitSumEquivOption ι) (unitSumEquivOption ι) =
      Matrix.fromBlocks A B Bᴴ D := by
    ext x y; rcases x with ⟨⟩ | i <;> rcases y with ⟨⟩ | j
    · rfl
    · rfl
    · exact (congr_fun (congr_fun (isHermitian_pickMatrix
        (fun o : Option ι ↦ o.elim z₀ z) (fun o : Option ι ↦ o.elim w₀ w)) (some i)) none).symm
    · rfl
  have hA_diag : A = Matrix.diagonal
      (fun _ : Unit ↦ (((1 - ‖w₀‖ ^ 2) / (1 - ‖z₀‖ ^ 2) : ℝ) : ℂ)) := by
    ext ⟨⟩ ⟨⟩; dsimp only [A, P]; rw [Matrix.of_apply, Matrix.diagonal_apply_eq]
    exact pickMatrix_diag _ _ none
  have hA_posDef : A.PosDef := hA_diag ▸ Matrix.PosDef.diagonal fun _ ↦ zero_lt_real.mpr
    (div_pos (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one hw₀)
      (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one (mem_ball_zero_iff.mp hz₀)))
  let _ : Invertible A := hA_posDef.isUnit.invertible
  have hP_iff : P.PosSemidef ↔ (D - Bᴴ * A⁻¹ * B).PosSemidef := by
    rw [← Matrix.posSemidef_submatrix_equiv (unitSumEquivOption ι), hsub_blocks]
    exact hA_posDef.fromBlocks₁₁ B D
  constructor
  · intro hP
    have hwi : ∀ i, ‖w i‖ ≤ 1 := fun i ↦
      norm_le_one_of_posSemidef_pickMatrix hP (i := some i) (by simpa using hz i)
    have hw_den : ∀ i, 1 - starRingEnd ℂ w₀ * w i ≠ 0 := fun i ↦
      TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one (hwi i) hw₀
    obtain ⟨hc_ne, hcong⟩ :=
      schurComplement_pickMatrix_option_eq_conjTranspose_mul_mul hz₀ hz hne hw₀ hw_den
    have hS : (D - Bᴴ * A⁻¹ * B).PosSemidef := hP_iff.mp hP
    rw [hcong, ← Matrix.star_eq_conjTranspose] at hS
    have hU : IsUnit (Matrix.diagonal (schurCongruenceDiag z₀ w₀ z w)) :=
      Matrix.isUnit_diagonal.mpr (Pi.isUnit_iff.mpr fun i ↦ (hc_ne i).isUnit)
    exact ⟨hwi, (Matrix.IsUnit.posSemidef_star_left_conjugate_iff hU).mp hS⟩
  · rintro ⟨hwi, hM⟩
    have hw_den : ∀ i, 1 - starRingEnd ℂ w₀ * w i ≠ 0 := fun i ↦
      TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one (hwi i) hw₀
    obtain ⟨_, hcong⟩ :=
      schurComplement_pickMatrix_option_eq_conjTranspose_mul_mul hz₀ hz hne hw₀ hw_den
    rw [hP_iff, hcong]
    exact hM.conjTranspose_mul_mul_same (Matrix.diagonal (schurCongruenceDiag z₀ w₀ z w))

/-- **Boundary degenerate Pick matrix equivalence (`‖w₀‖ = 1`).** On `Option ι` (`[Finite ι]`) with
`z₀ ∈ Metric.ball 0 1`, `∀ i, z i ∈ Metric.ball 0 1`, and `‖w₀‖ = 1`, the augmented Pick matrix is
positive semidefinite if and only if `w i = w₀` for every `i`. -/
theorem posSemidef_pickMatrix_option_iff_of_norm_eq_one {ι : Type*} [Finite ι]
    {z₀ w₀ : ℂ} {z w : ι → ℂ}
    (hz₀ : z₀ ∈ ball (0 : ℂ) 1) (hz : ∀ i, z i ∈ ball (0 : ℂ) 1) (hw₀ : ‖w₀‖ = 1) :
    (pickMatrix (fun o : Option ι ↦ o.elim z₀ z) (fun o : Option ι ↦ o.elim w₀ w)).PosSemidef ↔
      ∀ i, w i = w₀ := by
  classical
  have := Fintype.ofFinite ι
  constructor
  · intro hP i
    let x : Option ι → ℂ := Pi.single none 1
    have hx0 : star x ⬝ᵥ (pickMatrix (fun o : Option ι ↦ o.elim z₀ z)
        (fun o : Option ι ↦ o.elim w₀ w) *ᵥ x) = 0 := by
      simp only [x, Matrix.mulVec_single, MulOpposite.op_one, one_smul, Pi.star_single, star_one,
        single_dotProduct, one_mul, Matrix.col_apply, pickMatrix_diag, Option.elim_none, hw₀]
      norm_num
    have hPx := congr_fun (hP.dotProduct_mulVec_zero_iff.mp hx0) (some i)
    simp only [x, Matrix.mulVec_single, MulOpposite.op_one, one_smul, Matrix.col_apply,
      Pi.zero_apply, pickMatrix_apply, Option.elim_some, Option.elim_none] at hPx
    have hnum : 1 - starRingEnd ℂ (w i) * w₀ = 0 :=
      (div_eq_zero_iff.mp hPx).resolve_right
        (TauCeti.one_sub_conj_mul_ne_zero_of_mem_ball hz₀ (hz i))
    have hw0_ne : w₀ ≠ 0 := by intro h; rw [h, norm_zero] at hw₀; norm_num at hw₀
    have hprod : starRingEnd ℂ (w i) * w₀ = starRingEnd ℂ w₀ * w₀ := by
      rw [(sub_eq_zero.mp hnum).symm, conj_mul', hw₀]; simp
    exact RingHom.injective (starRingEnd ℂ) (mul_right_cancel₀ hw0_ne hprod)
  · intro hw
    have hP0 : pickMatrix (fun o : Option ι ↦ o.elim z₀ z)
        (fun o : Option ι ↦ o.elim w₀ w) = 0 := by
      ext o₁ o₂; cases o₁ <;> cases o₂ <;> simp [pickMatrix_apply, hw, conj_mul', hw₀]
    rw [hP0]; exact Matrix.PosSemidef.zero

private def optionFinOneEquivFinTwo : Option (Fin 1) ≃ Fin 2 where
  toFun o := o.elim 0 (fun _ ↦ 1)
  invFun i := if i = 0 then none else some 0
  left_inv o := by cases o with | none => rfl | some j => fin_cases j; rfl
  right_inv i := by fin_cases i <;> rfl

/-- **Two-point Schwarz–Pick characterization of the Pick matrix.** For distinct nodes
`z 0, z 1 ∈ Metric.ball 0 1` (`z 0 ≠ z 1`), `(pickMatrix z w).PosSemidef` holds iff either
`‖w 0‖ < 1`, `‖w 1‖ < 1`, and `pseudoHyperbolicExpr (w 1) (w 0) ≤ pseudoHyperbolicExpr (z 1) (z 0)`,
or else `‖w 0‖ = 1` and `w 1 = w 0`. -/
theorem posSemidef_pickMatrix_fin_two_iff {z w : Fin 2 → ℂ}
    (hz₀ : z 0 ∈ ball (0 : ℂ) 1) (hz₁ : z 1 ∈ ball (0 : ℂ) 1) (hne : z 0 ≠ z 1) :
    (pickMatrix z w).PosSemidef ↔
      (‖w 0‖ < 1 ∧ ‖w 1‖ < 1 ∧
        TauCeti.pseudoHyperbolicExpr (w 1) (w 0) ≤ TauCeti.pseudoHyperbolicExpr (z 1) (z 0)) ∨
      (‖w 0‖ = 1 ∧ w 1 = w 0) := by
  have heq : pickMatrix (z ∘ optionFinOneEquivFinTwo) (w ∘ optionFinOneEquivFinTwo) =
      pickMatrix (fun o : Option (Fin 1) ↦ o.elim (z 0) (fun _ ↦ z 1))
        (fun o : Option (Fin 1) ↦ o.elim (w 0) (fun _ ↦ w 1)) := by
    ext o₁ o₂; cases o₁ <;> cases o₂ <;> rfl
  have hiff_opt : (pickMatrix z w).PosSemidef ↔
      (pickMatrix (fun o : Option (Fin 1) ↦ o.elim (z 0) (fun _ ↦ z 1))
        (fun o : Option (Fin 1) ↦ o.elim (w 0) (fun _ ↦ w 1))).PosSemidef := by
    rw [← Matrix.posSemidef_submatrix_equiv optionFinOneEquivFinTwo, pickMatrix_submatrix, heq]
  have hrho_z_pos : 0 < TauCeti.pseudoHyperbolicExpr (z 1) (z 0) :=
    lt_of_le_of_ne (TauCeti.pseudoHyperbolicExpr_nonneg _ _)
      (Ne.symm ((TauCeti.pseudoHyperbolicExpr_eq_zero_iff_of_mem_ball hz₁ hz₀).not.mpr hne.symm))
  have hrho_z_lt := TauCeti.pseudoHyperbolicExpr_lt_one_of_mem_ball hz₁ hz₀
  constructor
  · intro hP
    rcases (norm_le_one_of_posSemidef_pickMatrix hP hz₀).lt_or_eq with hw0_lt | hw0_eq
    · left
      obtain ⟨hw1_fn, hP1⟩ := (posSemidef_pickMatrix_option_iff_of_norm_lt_one hz₀
        (fun _ : Fin 1 ↦ hz₁) (fun _ ↦ hne.symm) hw0_lt).mp (hiff_opt.mp hP)
      have ht_le := (posSemidef_pickMatrix_fin_one_iff (mem_ball_zero_iff.mp hz₁)).mp hP1
      rw [schurTarget_apply, norm_div, ← TauCeti.pseudoHyperbolicExpr_def,
        ← TauCeti.pseudoHyperbolicExpr_def, div_le_one hrho_z_pos] at ht_le
      refine ⟨hw0_lt, (hw1_fn 0).lt_of_ne fun hw1_eq ↦ ?_, ht_le⟩
      have hdef := TauCeti.norm_sq_one_sub_conj_mul_sub_norm_sq_sub (w 1) (w 0)
      have hden_pos := TauCeti.norm_one_sub_conj_mul_pos_of_norm_le_one_of_norm_lt_one
        hw1_eq.le hw0_lt
      rw [hw1_eq] at hdef
      have hnorm_eq : ‖w 1 - w 0‖ = ‖1 - starRingEnd ℂ (w 0) * w 1‖ :=
        (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith)
      have hrho1 : TauCeti.pseudoHyperbolicExpr (w 1) (w 0) = 1 := by
        rw [TauCeti.pseudoHyperbolicExpr_eq_norm_div_norm, hnorm_eq, div_self hden_pos.ne']
      linarith
    · exact Or.inr ⟨hw0_eq, (posSemidef_pickMatrix_option_iff_of_norm_eq_one hz₀
        (fun _ : Fin 1 ↦ hz₁) hw0_eq).mp (hiff_opt.mp hP) 0⟩
  · rintro (⟨hw0_lt, hw1_lt, hrho⟩ | ⟨hw0_eq, hw1_eq⟩)
    · rw [hiff_opt, posSemidef_pickMatrix_option_iff_of_norm_lt_one hz₀
        (fun _ : Fin 1 ↦ hz₁) (fun _ ↦ hne.symm) hw0_lt]
      refine ⟨fun _ ↦ hw1_lt.le,
        (posSemidef_pickMatrix_fin_one_iff (mem_ball_zero_iff.mp hz₁)).mpr ?_⟩
      rwa [schurTarget_apply, norm_div, ← TauCeti.pseudoHyperbolicExpr_def,
        ← TauCeti.pseudoHyperbolicExpr_def, div_le_one hrho_z_pos]
    · rw [hiff_opt, posSemidef_pickMatrix_option_iff_of_norm_eq_one hz₀
        (fun _ : Fin 1 ↦ hz₁) hw0_eq]
      exact fun _ ↦ hw1_eq

/-- **Two-point Sylvester determinant criterion for the Pick matrix.** For distinct nodes
`z 0, z 1 ∈ Metric.ball 0 1` (`z 0 ≠ z 1`), `(pickMatrix z w).PosSemidef` holds if and only if
`‖w 0‖ ≤ 1`, `‖w 1‖ ≤ 1`, and `0 ≤ (pickMatrix z w).det.re`. -/
theorem posSemidef_pickMatrix_fin_two_iff_det_nonneg {z w : Fin 2 → ℂ}
    (hz₀ : z 0 ∈ ball (0 : ℂ) 1) (hz₁ : z 1 ∈ ball (0 : ℂ) 1) (hne : z 0 ≠ z 1) :
    (pickMatrix z w).PosSemidef ↔ ‖w 0‖ ≤ 1 ∧ ‖w 1‖ ≤ 1 ∧ 0 ≤ (pickMatrix z w).det.re := by
  rw [posSemidef_pickMatrix_fin_two_iff hz₀ hz₁ hne]
  have hz0_lt : ‖z 0‖ < 1 := mem_ball_zero_iff.mp hz₀
  have hz1_lt : ‖z 1‖ < 1 := mem_ball_zero_iff.mp hz₁
  have hz_den_pos :=
    TauCeti.norm_one_sub_conj_mul_pos_of_norm_le_one_of_norm_lt_one hz1_lt.le hz0_lt
  have hz0_pos := TauCeti.one_sub_sq_norm_pos_of_norm_lt_one hz0_lt
  have hz1_pos := TauCeti.one_sub_sq_norm_pos_of_norm_lt_one hz1_lt
  have hdet_eq : (pickMatrix z w).det.re =
      ((1 - ‖w 0‖ ^ 2) * (1 - ‖w 1‖ ^ 2)) / ((1 - ‖z 0‖ ^ 2) * (1 - ‖z 1‖ ^ 2)) -
        ‖1 - starRingEnd ℂ (w 0) * w 1‖ ^ 2 / ‖1 - starRingEnd ℂ (z 0) * z 1‖ ^ 2 := by
    have h10 : pickMatrix z w 1 0 = starRingEnd ℂ (pickMatrix z w 0 1) :=
      (congr_fun (congr_fun (isHermitian_pickMatrix z w) 1) 0).symm
    have hdet_c : (pickMatrix z w).det =
        ((((1 - ‖w 0‖ ^ 2) * (1 - ‖w 1‖ ^ 2)) / ((1 - ‖z 0‖ ^ 2) * (1 - ‖z 1‖ ^ 2)) -
          ‖pickMatrix z w 0 1‖ ^ 2 : ℝ) : ℂ) := by
      rw [Matrix.det_fin_two, pickMatrix_diag, pickMatrix_diag, h10,
        mul_comm (pickMatrix z w 0 1), conj_mul', ← ofReal_mul, div_mul_div_comm, ← ofReal_pow,
        ← ofReal_sub]
    rw [hdet_c, ofReal_re, pickMatrix_apply, norm_div, div_pow]
  have hdef_w := TauCeti.norm_sq_one_sub_conj_mul_sub_norm_sq_sub (w 1) (w 0)
  have hdef_z := TauCeti.norm_sq_one_sub_conj_mul_sub_norm_sq_sub (z 1) (z 0)
  constructor
  · rintro (⟨hw0_lt, hw1_lt, hrho⟩ | ⟨hw0_eq, hw1_eq⟩)
    · refine ⟨hw0_lt.le, hw1_lt.le, ?_⟩
      have hw_den :=
        TauCeti.norm_one_sub_conj_mul_pos_of_norm_le_one_of_norm_lt_one hw1_lt.le hw0_lt
      rw [TauCeti.pseudoHyperbolicExpr_eq_norm_div_norm,
        TauCeti.pseudoHyperbolicExpr_eq_norm_div_norm, div_le_div_iff₀ hw_den hz_den_pos] at hrho
      have hsq := pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hrho 2
      rw [hdet_eq, sub_nonneg, div_le_div_iff₀ (sq_pos_of_pos hz_den_pos) (mul_pos hz0_pos hz1_pos)]
      nlinarith
    · refine ⟨hw0_eq.le, by rw [hw1_eq, hw0_eq], ?_⟩
      rw [hdet_eq, hw1_eq, conj_mul', hw0_eq]; norm_num
  · rintro ⟨hw0_le, hw1_le, hdet⟩
    rw [hdet_eq] at hdet
    rcases hw0_le.lt_or_eq with hw0_lt | hw0_eq
    · rcases hw1_le.lt_or_eq with hw1_lt | hw1_eq
      · left
        have hw_den :=
          TauCeti.norm_one_sub_conj_mul_pos_of_norm_le_one_of_norm_lt_one hw1_lt.le hw0_lt
        have hle_ratio : ‖1 - starRingEnd ℂ (w 0) * w 1‖ ^ 2 / ‖1 - starRingEnd ℂ (z 0) * z 1‖ ^ 2 ≤
            ((1 - ‖w 0‖ ^ 2) * (1 - ‖w 1‖ ^ 2)) / ((1 - ‖z 0‖ ^ 2) * (1 - ‖z 1‖ ^ 2)) := by
          linarith
        rw [div_le_div_iff₀ (sq_pos_of_pos hz_den_pos) (mul_pos hz0_pos hz1_pos)] at hle_ratio
        refine ⟨hw0_lt, hw1_lt, ?_⟩
        rw [TauCeti.pseudoHyperbolicExpr_eq_norm_div_norm,
          TauCeti.pseudoHyperbolicExpr_eq_norm_div_norm, div_le_div_iff₀ hw_den hz_den_pos]
        exact (sq_le_sq₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
          (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp (by nlinarith)
      · exfalso
        have hw_den :=
          TauCeti.norm_one_sub_conj_mul_pos_of_norm_le_one_of_norm_lt_one hw1_eq.le hw0_lt
        rw [hw1_eq] at hdet; norm_num at hdet
        linarith [div_pos (sq_pos_of_pos hw_den) (sq_pos_of_pos hz_den_pos)]
    · right
      rw [hw0_eq] at hdet; norm_num at hdet
      have hzero_q : ‖1 - starRingEnd ℂ (w 0) * w 1‖ ^ 2 /
          ‖1 - starRingEnd ℂ (z 0) * z 1‖ ^ 2 = 0 :=
        le_antisymm hdet (div_nonneg (sq_nonneg _) (sq_nonneg _))
      have hnum0 : 1 - starRingEnd ℂ (w 0) * w 1 = 0 :=
        norm_eq_zero.mp (sq_eq_zero_iff.mp
          ((div_eq_zero_iff.mp hzero_q).resolve_right (sq_pos_of_pos hz_den_pos).ne'))
      have hw0_ne : starRingEnd ℂ (w 0) ≠ 0 := fun h ↦ by
        have h' : ‖starRingEnd ℂ (w 0)‖ = 0 := by rw [h, norm_zero]
        rw [norm_conj, hw0_eq] at h'; norm_num at h'
      have hprod : starRingEnd ℂ (w 0) * w 1 = starRingEnd ℂ (w 0) * w 0 := by
        rw [(sub_eq_zero.mp hnum0).symm, conj_mul', hw0_eq]; simp
      exact ⟨hw0_eq, mul_left_cancel₀ hw0_ne hprod⟩

end SchurComplementPick

/-! ### Finite-point Nevanlinna–Pick theorem and rational Schur interpolants -/

section NevanlinnaPickTheorem

private lemma exists_rational_schurUnstep {P₀ Q₀ : Polynomial ℂ} {z₀ w₀ : ℂ}
    (hz₀ : z₀ ∈ ball (0 : ℂ) 1) (hw₀ : ‖w₀‖ < 1)
    (hQ₀ : ∀ ζ ∈ ball (0 : ℂ) 1, Q₀.eval ζ ≠ 0)
    (hφ : IsSchurOnDisc (fun ζ ↦ P₀.eval ζ / Q₀.eval ζ)) :
    ∃ P₁ Q₁ : Polynomial ℂ, (∀ ζ ∈ ball (0 : ℂ) 1, Q₁.eval ζ ≠ 0) ∧
      EqOn (fun ζ ↦ P₁.eval ζ / Q₁.eval ζ)
        (schurUnstep (fun ζ ↦ P₀.eval ζ / Q₀.eval ζ) z₀ w₀) (ball 0 1) := by
  let Nb : Polynomial ℂ := Polynomial.X - Polynomial.C z₀
  let Db : Polynomial ℂ := 1 - Polynomial.C (starRingEnd ℂ z₀) * Polynomial.X
  let P₁ : Polynomial ℂ := Nb * P₀ + Polynomial.C w₀ * (Db * Q₀)
  let Q₁ : Polynomial ℂ := Db * Q₀ + Polynomial.C (starRingEnd ℂ w₀) * (Nb * P₀)
  have heval : ∀ ζ ∈ ball (0 : ℂ) 1,
      let u := ((ζ - z₀) / (1 - starRingEnd ℂ z₀ * ζ)) * (P₀.eval ζ / Q₀.eval ζ)
      let d := (1 - starRingEnd ℂ z₀ * ζ) * Q₀.eval ζ
      d ≠ 0 ∧ P₁.eval ζ = d * (u + w₀) ∧ Q₁.eval ζ = d * (1 + starRingEnd ℂ w₀ * u) :=
    fun ζ hζ ↦ by
      have hDb := TauCeti.one_sub_conj_mul_ne_zero_of_mem_ball hζ hz₀
      have hQ₀' := hQ₀ ζ hζ
      have hdu : ((1 - starRingEnd ℂ z₀ * ζ) * Q₀.eval ζ) *
          (((ζ - z₀) / (1 - starRingEnd ℂ z₀ * ζ)) * (P₀.eval ζ / Q₀.eval ζ)) =
          (ζ - z₀) * P₀.eval ζ := by
        rw [mul_mul_mul_comm, mul_div_cancel₀ _ hDb, mul_div_cancel₀ _ hQ₀']
      refine ⟨mul_ne_zero hDb hQ₀', ?_, ?_⟩
      · dsimp only [P₁, Nb, Db]
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
          Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_C]; rw [mul_add, hdu]; ring
      · dsimp only [Q₁, Nb, Db]
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
          Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_C]
        rw [← hdu]; ring
  refine ⟨P₁, Q₁, fun ζ hζ ↦ ?_, fun ζ hζ ↦ ?_⟩
  · obtain ⟨hd, _, hQ₁_eq⟩ := heval ζ hζ
    have hb_lt := mem_ball_zero_iff.mp
      (TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one (mem_ball_zero_iff.mp hz₀) hζ)
    have hu_norm : ‖((ζ - z₀) / (1 - starRingEnd ℂ z₀ * ζ)) * (P₀.eval ζ / Q₀.eval ζ)‖ ≤ 1 := by
      rw [norm_mul]
      exact ((mul_le_of_le_one_right (norm_nonneg _) (hφ.2 ζ hζ)).trans_lt hb_lt).le
    have hden_u : 1 + starRingEnd ℂ w₀ *
        (((ζ - z₀) / (1 - starRingEnd ℂ z₀ * ζ)) * (P₀.eval ζ / Q₀.eval ζ)) ≠ 0 := by
      simpa [map_neg, neg_mul, sub_neg_eq_add] using
        TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hu_norm
          (w := -w₀) (by simpa using hw₀)
    rw [hQ₁_eq]; exact mul_ne_zero hd hden_u
  · obtain ⟨hd, hP₁_eq, hQ₁_eq⟩ := heval ζ hζ
    dsimp only; rw [hP₁_eq, hQ₁_eq, mul_div_mul_left _ _ hd]; rfl

/-- **Rational Schur interpolant reconstruction.** For any finite index type `ι`, injective node
family `z : ι → ℂ` in `Metric.ball 0 1`, and target family `w : ι → ℂ` whose Pick matrix
`pickMatrix z w` is positive semidefinite, there exist polynomials `P Q : Polynomial ℂ` such that
`Q` is nowhere vanishing on `Metric.ball 0 1`, `ζ ↦ P.eval ζ / Q.eval ζ` belongs to
`IsSchurOnDisc`, and `P.eval (z i) / Q.eval (z i) = w i` for every `i`. -/
theorem exists_rational_isSchurOnDisc_interpolating_of_posSemidef_pickMatrix
    {ι : Type*} [Finite ι] {z w : ι → ℂ} (hinj : Function.Injective z)
    (hz : ∀ i, z i ∈ ball (0 : ℂ) 1) (hP : (pickMatrix z w).PosSemidef) :
    ∃ P Q : Polynomial ℂ, (∀ ζ ∈ ball (0 : ℂ) 1, Q.eval ζ ≠ 0) ∧
      IsSchurOnDisc (fun ζ ↦ P.eval ζ / Q.eval ζ) ∧ ∀ i, P.eval (z i) / Q.eval (z i) = w i := by
  revert z w hinj hz hP
  refine Finite.induction_empty_option
    (P := fun κ ↦ ∀ {z w : κ → ℂ}, Function.Injective z → (∀ i, z i ∈ ball (0 : ℂ) 1) →
      (pickMatrix z w).PosSemidef →
      ∃ P Q : Polynomial ℂ, (∀ ζ ∈ ball (0 : ℂ) 1, Q.eval ζ ≠ 0) ∧
        IsSchurOnDisc (fun ζ ↦ P.eval ζ / Q.eval ζ) ∧
        ∀ i, P.eval (z i) / Q.eval (z i) = w i) ?_ ?_ ?_ ι
  · intro α β e hα z w hinj hz hP
    obtain ⟨P, Q, hQ, hψ, hi⟩ := hα (hinj.comp e.injective) (fun a ↦ hz (e a))
      (by rw [← pickMatrix_submatrix]; exact hP.submatrix e)
    exact ⟨P, Q, hQ, hψ, fun b ↦ by simpa using hi (e.symm b)⟩
  · intro z _ _ _ _
    exact ⟨0, 1, fun _ _ ↦ by simp, by simp [isSchurOnDisc_iff], fun i ↦ i.elim⟩
  · intro α _ ih z w hinj hz hP
    have hP_opt : (pickMatrix (fun o : Option α ↦ o.elim (z none) (fun i ↦ z (some i)))
        (fun o : Option α ↦ o.elim (w none) (fun i ↦ w (some i)))).PosSemidef := by
      convert hP using 2 <;> (ext o; cases o <;> rfl)
    rcases (norm_le_one_of_posSemidef_pickMatrix hP (hz none)).eq_or_lt with hw0_eq | hw0_lt
    · have hw_const := (posSemidef_pickMatrix_option_iff_of_norm_eq_one
        (hz none) (fun i ↦ hz (some i)) hw0_eq).mp hP_opt
      refine ⟨Polynomial.C (w none), 1, fun _ _ ↦ by simp, ?_, fun o ↦ ?_⟩
      · simpa using isSchurOnDisc_const hw0_eq.le
      · cases o with | none => simp | some i => simp [hw_const i]
    · have hne : ∀ i : α, z (some i) ≠ z none := fun i h ↦ Option.some_ne_none i (hinj h)
      obtain ⟨hwi, hP_def⟩ := (posSemidef_pickMatrix_option_iff_of_norm_lt_one
        (hz none) (fun i ↦ hz (some i)) hne hw0_lt).mp hP_opt
      obtain ⟨P₀, Q₀, hQ₀, hφ, hi₀⟩ := ih (hinj.comp (Option.some_injective α))
        (fun i ↦ hz (some i)) hP_def
      obtain ⟨P₁, Q₁, hQ₁, heq_unstep⟩ := exists_rational_schurUnstep (hz none) hw0_lt hQ₀ hφ
      refine ⟨P₁, Q₁, hQ₁,
        (hφ.isSchurOnDisc_schurUnstep (hz none) hw0_lt).congr heq_unstep.symm, fun o ↦ ?_⟩
      have hzo := heq_unstep (hz o); dsimp only at hzo; rw [hzo]
      cases o with
      | none =>
          exact schurUnstep_same _ _ _
      | some i =>
          exact schurUnstep_eq_of_eq_schurTarget (hz none) (hz (some i))
            (hne i) hw0_lt (hwi i) (hi₀ i)

/-- **Nevanlinna–Pick interpolation theorem.** For any finite index type `ι`, injective node
family `z : ι → ℂ` in `Metric.ball 0 1`, and target family `w : ι → ℂ`, there exists a Schur
function `ψ` on `Metric.ball 0 1` satisfying `ψ (z i) = w i` for every `i` if and only if the
Pick matrix `pickMatrix z w` is positive semidefinite. -/
theorem exists_isSchurOnDisc_interpolating_iff_posSemidef_pickMatrix
    {ι : Type*} [Finite ι] {z w : ι → ℂ}
    (hinj : Function.Injective z) (hz : ∀ i, z i ∈ ball (0 : ℂ) 1) :
    (∃ ψ : ℂ → ℂ, IsSchurOnDisc ψ ∧ ∀ i, ψ (z i) = w i) ↔ (pickMatrix z w).PosSemidef := by
  constructor
  · revert z w hinj hz
    refine Finite.induction_empty_option
      (P := fun κ ↦ ∀ {z w : κ → ℂ}, Function.Injective z → (∀ i, z i ∈ ball (0 : ℂ) 1) →
        (∃ ψ : ℂ → ℂ, IsSchurOnDisc ψ ∧ ∀ i, ψ (z i) = w i) → (pickMatrix z w).PosSemidef)
      ?_ ?_ ?_ ι
    · intro α β e hα z w hinj hz ⟨ψ, hψ, hi⟩
      rw [← Matrix.posSemidef_submatrix_equiv e, pickMatrix_submatrix]
      exact hα (hinj.comp e.injective) (fun a ↦ hz (e a)) ⟨ψ, hψ, fun a ↦ hi (e a)⟩
    · intro z w _ _ _
      exact ⟨isHermitian_pickMatrix z w, fun x ↦ by simp [Subsingleton.elim x 0]⟩
    · intro α _ ih z w hinj hz ⟨ψ, hψ, hi⟩
      suffices (pickMatrix (fun o : Option α ↦ o.elim (z none) (fun i ↦ z (some i)))
          (fun o : Option α ↦ o.elim (w none) (fun i ↦ w (some i)))).PosSemidef by
        convert this using 2 <;> (ext o; cases o <;> rfl)
      rcases (hi none ▸ hψ.2 (z none) (hz none)).eq_or_lt with hw0_eq | hw0_lt
      · rw [posSemidef_pickMatrix_option_iff_of_norm_eq_one (hz none) (fun i ↦ hz (some i)) hw0_eq]
        exact (exists_isSchurOnDisc_option_iff_of_norm_eq_one (hz none) (fun i ↦ hz (some i))
          hw0_eq).mp ⟨ψ, hψ, hi none, fun i ↦ hi (some i)⟩
      · have hne : ∀ i : α, z (some i) ≠ z none := fun i h ↦ Option.some_ne_none i (hinj h)
        rw [posSemidef_pickMatrix_option_iff_of_norm_lt_one (hz none) (fun i ↦ hz (some i))
          hne hw0_lt]
        obtain ⟨hwi, φ, hφ, hφi⟩ := (exists_isSchurOnDisc_option_iff_of_norm_lt_one
          (hz none) (fun i ↦ hz (some i)) hne hw0_lt).mp ⟨ψ, hψ, hi none, fun i ↦ hi (some i)⟩
        exact ⟨hwi, ih (hinj.comp (Option.some_injective α)) (fun i ↦ hz (some i)) ⟨φ, hφ, hφi⟩⟩
  · intro hP
    obtain ⟨P, Q, _, hψ, hinterp⟩ :=
      exists_rational_isSchurOnDisc_interpolating_of_posSemidef_pickMatrix hinj hz hP
    exact ⟨fun ζ ↦ P.eval ζ / Q.eval ζ, hψ, hinterp⟩

end NevanlinnaPickTheorem

/-! ### Domain-authentic positive and negative `Fin 2` benchmarks -/

section Benchmarks

private lemma fin_two_nodes_spec :
    Function.Injective (![(0 : ℂ), (1 / 2 : ℂ)]) ∧
      ∀ i : Fin 2, (![(0 : ℂ), (1 / 2 : ℂ)]) i ∈ ball (0 : ℂ) 1 :=
  ⟨fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij ⊢,
    fun i ↦ by fin_cases i <;> simp; norm_num⟩

/-- **Extremal singular Pick matrix benchmark (`Fin 2`).** For `z = ![0, 1/2]` and
`w = ![1/3, 5/7]`, `pickMatrix z w` is nonzero, positive semidefinite, and singular (`det = 0`),
and `ζ ↦ (ζ + 1/3) / (1 + (1/3) * ζ)` is the unique Schur interpolant on `Metric.ball 0 1`. -/
theorem posSemidef_and_det_eq_zero_and_unique_extremal_fin_two :
    let z : Fin 2 → ℂ := ![0, 1 / 2]
    let w : Fin 2 → ℂ := ![1 / 3, 5 / 7]
    let φ : ℂ → ℂ := fun ζ ↦ (ζ + 1 / 3) / (1 + (1 / 3 : ℂ) * ζ)
    (pickMatrix z w).PosSemidef ∧ pickMatrix z w ≠ 0 ∧ (pickMatrix z w).det = 0 ∧
      IsSchurOnDisc φ ∧ (∀ i, φ (z i) = w i) ∧
      ∀ ψ : ℂ → ℂ, IsSchurOnDisc ψ → (∀ i, ψ (z i) = w i) → EqOn ψ φ (ball 0 1) := by
  intro z w φ
  obtain ⟨_, hz⟩ := fin_two_nodes_spec
  have hφ_schur : IsSchurOnDisc φ :=
    (isSchurOnDisc_unitDiscMoebiusFormula (a := -1 / 3) (by norm_num)).congr fun ζ _ ↦ by
      dsimp only [φ]; simp only [map_neg, map_div₀, map_one, map_ofNat]; ring
  have hrho : TauCeti.pseudoHyperbolicExpr (w 1) (w 0) =
      TauCeti.pseudoHyperbolicExpr (z 1) (z 0) := by
    dsimp only [z, w]; simp only [TauCeti.pseudoHyperbolicExpr_def, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, map_div₀, map_one, map_ofNat, map_zero]
    norm_num
  have hz01 : z 0 ≠ z 1 := by dsimp only [z]; norm_num
  have hpsd : (pickMatrix z w).PosSemidef :=
    (posSemidef_pickMatrix_fin_two_iff (hz 0) (hz 1) hz01).mpr
      (Or.inl ⟨by dsimp only [w]; norm_num, by dsimp only [w]; norm_num, hrho.le⟩)
  have hne0 : pickMatrix z w ≠ 0 := fun h0 ↦ by
    have h00 := congr_fun (congr_fun h0 0) 0; dsimp only [z, w] at h00
    simp only [pickMatrix_apply, Matrix.cons_val_zero, Matrix.zero_apply, map_div₀, map_one,
      map_ofNat, map_zero] at h00; norm_num at h00
  have hdet0 : (pickMatrix z w).det = 0 := by
    rw [Matrix.det_fin_two]; dsimp only [z, w]
    simp only [pickMatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, map_div₀, map_one, map_ofNat, map_zero]; norm_num
  refine ⟨hpsd, hne0, hdet0, hφ_schur,
    fun i ↦ by fin_cases i <;> dsimp only [φ, z, w] <;> norm_num, fun ψ hψ hψ_i ζ hζ ↦ ?_⟩
  obtain ⟨_, hψ_eq⟩ := eqOn_schurUnstep_const_of_pseudoHyperbolicExpr_eq
    hψ (hz 0) (hz 1) hz01.symm (by dsimp only [w]; norm_num) hrho (hψ_i 0) (hψ_i 1)
  have ht1 : schurTarget (z 0) (w 0) (z 1) (w 1) = 1 := by
    dsimp only [z, w]; simp only [schurTarget_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, map_div₀, map_one, map_ofNat, map_zero]; norm_num
  rw [hψ_eq hζ, schurUnstep_apply, ht1]; dsimp only [z, w, φ]
  simp only [Matrix.cons_val_zero, map_div₀, map_one, map_ofNat, sub_zero, map_zero,
    zero_mul, div_one, mul_one]

/-- **Strict interior Pick matrix and non-unique interpolants benchmark (`Fin 2`).** For
`z = ![0, 1/2]` and `w = ![0, 1/4]`, `(pickMatrix z w).PosDef` holds, and both `ζ ↦ (1/2) * ζ`
and `ζ ↦ ζ ^ 2` belong to `IsSchurOnDisc`, interpolate `z ↦ w`, and disagree on
`Metric.ball 0 1`. -/
theorem posDef_and_exists_ne_interpolants_fin_two :
    let z : Fin 2 → ℂ := ![0, 1 / 2]
    let w : Fin 2 → ℂ := ![0, 1 / 4]
    (pickMatrix z w).PosDef ∧
      ∃ ψ₁ ψ₂ : ℂ → ℂ, IsSchurOnDisc ψ₁ ∧ IsSchurOnDisc ψ₂ ∧
        (∀ i, ψ₁ (z i) = w i) ∧ (∀ i, ψ₂ (z i) = w i) ∧ ¬ EqOn ψ₁ ψ₂ (ball 0 1) := by
  intro z w
  obtain ⟨_, hz⟩ := fin_two_nodes_spec
  have hdet_val : (pickMatrix z w).det = 1 / 4 := by
    rw [Matrix.det_fin_two]; dsimp only [z, w]
    simp only [pickMatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, map_div₀, map_one, map_ofNat, map_zero]; norm_num
  have hpsd : (pickMatrix z w).PosSemidef :=
    (posSemidef_pickMatrix_fin_two_iff_det_nonneg (hz 0) (hz 1) (by simp)).mpr
      ⟨by dsimp only [w]; norm_num, by dsimp only [w]; norm_num, by rw [hdet_val]; norm_num⟩
  refine ⟨hpsd.posDef_iff_det_ne_zero.mpr (by rw [hdet_val]; norm_num),
    fun ζ ↦ (1 / 2 : ℂ) * ζ, fun ζ ↦ ζ ^ 2,
    (isSchurOnDisc_const (by norm_num)).mul isSchurOnDisc_id,
    by simpa [sq] using isSchurOnDisc_id.mul isSchurOnDisc_id,
    fun i ↦ by fin_cases i <;> dsimp only [z, w] <;> norm_num,
    fun i ↦ by fin_cases i <;> dsimp only [z, w] <;> norm_num, fun heq ↦ ?_⟩
  have hval := heq (show (1 / 4 : ℂ) ∈ ball (0 : ℂ) 1 by rw [mem_ball_zero_iff]; norm_num)
  norm_num at hval

/-- **Strict interior targets failing Pick positivity (`Fin 2`).** For `z = ![0, 1/2]` and
`w = ![0, 3/4]`, every target satisfies `‖w i‖ < 1`, yet `pickMatrix z w` is not positive
semidefinite and no Schur interpolant exists on `Metric.ball 0 1`. -/
theorem not_posSemidef_and_not_exists_interpolant_fin_two :
    let z : Fin 2 → ℂ := ![0, 1 / 2]
    let w : Fin 2 → ℂ := ![0, 3 / 4]
    (∀ i, ‖w i‖ < 1) ∧ ¬ (pickMatrix z w).PosSemidef ∧
      ¬ ∃ ψ : ℂ → ℂ, IsSchurOnDisc ψ ∧ ∀ i, ψ (z i) = w i := by
  intro z w
  obtain ⟨hinj, hz⟩ := fin_two_nodes_spec
  have hnpsd : ¬ (pickMatrix z w).PosSemidef := by
    rw [posSemidef_pickMatrix_fin_two_iff_det_nonneg (hz 0) (hz 1) (by simp)]
    rintro ⟨_, _, hdet⟩
    rw [Matrix.det_fin_two] at hdet; dsimp only [z, w] at hdet
    simp only [pickMatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, map_div₀, map_one, map_ofNat, map_zero] at hdet; norm_num at hdet
  refine ⟨fun i ↦ by fin_cases i <;> dsimp only [w] <;> norm_num, hnpsd, ?_⟩
  rwa [exists_isSchurOnDisc_interpolating_iff_posSemidef_pickMatrix hinj hz]

end Benchmarks

end PaperLib.Complex
