module

public import PaperLib.Analysis.Complex.SymmetrizedBidisc
public import PaperLib.Analysis.InnerProductSpace.NumericalRange

/-!
# Finite-Disc Approximation of Uniformly Enclosing Convex Domains

This module formalizes the Agler--McCarthy--Young finite-disc bounding approximation theorem for
Hilbert-space operators whose numerical range closures lie inside a uniformly enclosing convex
domain, together with explicit instantiation for open axis-aligned and scaled ellipses:

1. **Operator disc bound from strict half-plane separation**: if `T : H →L[ℂ] H` has
   `(star u * z).re ≤ α - η` on `T.numericalRange` with `‖u‖ = 1` and `η > 0`, then for every
   `R > ‖T - ((α : ℂ) * u) • 1‖ ^ 2 / (2 * η)`, the shifted operator
   `T - (((α - R : ℝ) : ℂ) * u) • 1` has operator norm strictly less than `R`.
2. **Uniform enclosing-disc convex domains (`Complex.HasUniformEnclosingDiscs`)**: bounded open
   convex subsets `C ⊆ ℂ` admitting a uniform radius `R₀ > 0` such that every boundary point
   `ζ ∈ frontier C` has an outward supporting unit direction `u` with
   `C ⊆ Metric.ball (ζ - (R₀ : ℂ) * u) R₀`.
3. **Finite-disc approximation theorem**: whenever `HasUniformEnclosingDiscs C`, `ε > 0`, and
   `closure T.numericalRange ⊆ C`, there exist finitely many open discs `Metric.ball (c j) (r j)`
   (`m > 0`) bracketing `C ⊆ ⋂ j, Metric.ball (c j) (r j) ⊆ Metric.thickening ε C` and
   satisfying `‖T - c j • 1‖ < r j` (and hence `spectrum ℂ T ⊆ ⋂ j, Metric.ball (c j) (r j)` on
   complete Hilbert spaces).
4. **Explicit elliptical instantiation**: any axis-aligned open ellipse
   `Complex.openAxisEllipse a b` (`a, b > 0`) satisfies `HasUniformEnclosingDiscs` with explicit
   osculating radius `max (a ^ 2 / b) (b ^ 2 / a)`, yielding `HasUniformEnclosingDiscs` and
   finite-disc operator approximation for `s • Complex.openEllipse δ` (`s > 0`, `0 ≤ δ < 1`).
5. **Non-vacuity and sharpness witnesses**: concrete `EuclideanSpace ℂ (Fin 2)` Jordan-shift
   operator witnesses and an open bounded convex unit-square counterexample separating
   `HasUniformEnclosingDiscs` from general bounded open convex sets.

## Main declarations

- `ContinuousLinearMap.norm_sub_smul_lt_of_re_numericalRange_le`: operator disc norm bound from
  strict half-plane separation of the numerical range.
- `Complex.HasUniformEnclosingDiscs`: uniform enclosing-disc condition for bounded open convex
  domains in `ℂ`.
- `ContinuousLinearMap.exists_finset_disc_cover_of_closure_numericalRange_subset`,
  `ContinuousLinearMap.exists_finset_disc_cover_and_spectrum_subset`:
  Agler--McCarthy--Young finite-disc bounding approximation theorem.
- `Complex.openAxisEllipse`, `Complex.hasUniformEnclosingDiscs_openEllipse_axis`,
  `Complex.hasUniformEnclosingDiscs_openEllipse`,
  `Complex.hasUniformEnclosingDiscs_smul_openEllipse`,
  `ContinuousLinearMap.exists_finset_disc_cover_smul_openEllipse`: explicit elliptical domains and
  their finite-disc operator approximation.
- `ContinuousLinearMap.exists_jordanShiftFinTwo_disc_cover_openEllipse`,
  `Complex.not_hasUniformEnclosingDiscs_openUnitSquare`: concrete `Nontrivial` positive and
  separation witnesses.
-/

open scoped ComplexConjugate Pointwise InnerProductSpace

namespace ContinuousLinearMap

section HalfPlaneDiscBound

private lemma norm_unitNormalize_complex {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {y : H} (hy : y ≠ 0) :
    ‖((‖y‖ : ℂ)⁻¹) • y‖ = 1 := by
  rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)]

/-- **Operator disc bound from strict half-plane separation**: if `T : H →L[ℂ] H` satisfies
`(star u * z).re ≤ α - η` for all `z ∈ T.numericalRange` with `‖u‖ = 1` and `η > 0`, then for
every `R > ‖T - ((α : ℂ) * u) • 1‖ ^ 2 / (2 * η)`, letting `c = ((α - R : ℝ) : ℂ) * u`, we have
`‖T - c • 1‖ < R`. -/
public theorem norm_sub_smul_lt_of_re_numericalRange_le
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →L[ℂ] H) {u : ℂ} (hu : ‖u‖ = 1) (α : ℝ) {η R : ℝ}
    (hη : 0 < η)
    (hnum : ∀ z ∈ T.numericalRange, (star u * z).re ≤ α - η)
    (hR : ‖T - ((α : ℂ) * u) • (1 : H →L[ℂ] H)‖ ^ 2 / (2 * η) < R) :
    ‖T - (((α - R : ℝ) : ℂ) * u) • (1 : H →L[ℂ] H)‖ < R := by
  have hR_pos : 0 < R := (div_nonneg (sq_nonneg _) (by positivity)).trans_lt hR
  by_cases hH : Subsingleton H
  · rw [Subsingleton.elim (T - (((α - R : ℝ) : ℂ) * u) • (1 : H →L[ℂ] H)) 0, norm_zero]
    exact hR_pos
  · have : Nontrivial H := not_subsingleton_iff_nontrivial.mp hH
    set S : H →L[ℂ] H := T - ((α : ℂ) * u) • (1 : H →L[ℂ] H)
    set D : H →L[ℂ] H := T - (((α - R : ℝ) : ℂ) * u) • (1 : H →L[ℂ] H)
    have hD_eq : ∀ x : H, D x = S x + ((R : ℂ) * u) • x := fun x ↦ by
      simp only [D, S, sub_apply, smul_apply, one_def, id_apply, Complex.ofReal_sub]
      rw [sub_mul, sub_smul]; abel
    have hstar_u : star u * u = 1 := by
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu, one_pow,
        Complex.ofReal_one]
    set B : ℝ := ‖S‖ ^ 2 - 2 * R * η + R ^ 2
    have hunit_sq : ∀ x : H, ‖x‖ = 1 → ‖D x‖ ^ 2 ≤ B := fun x hx ↦ by
      rw [hD_eq x, norm_add_sq (𝕜 := ℂ) (S x) (((R : ℂ) * u) • x)]
      have hSx : ‖S x‖ ^ 2 ≤ ‖S‖ ^ 2 := by
        simpa [hx] using pow_le_pow_left₀ (norm_nonneg (S x)) (S.le_opNorm x) 2
      have hRu : ‖((R : ℂ) * u) • x‖ ^ 2 = R ^ 2 := by
        rw [norm_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR_pos,
          hu, hx, mul_one, mul_one]
      have hinner : ⟪((R : ℂ) * u) • x, S x⟫_ℂ =
          (R : ℂ) * (star u * ⟪x, T x⟫_ℂ - (α : ℂ)) := by
        rw [inner_smul_left, map_mul, Complex.conj_ofReal,
          show S x = T x - ((α : ℂ) * u) • x from by
            simp only [S, sub_apply, smul_apply, one_def, id_apply],
          inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hx,
          RCLike.ofReal_one, one_pow, mul_one]
        rw [show (R : ℂ) * (starRingEnd ℂ) u * (⟪x, T x⟫_ℂ - (α : ℂ) * u) =
            (R : ℂ) * (star u * ⟪x, T x⟫_ℂ - (α : ℂ) * (star u * u)) by
            rw [Complex.star_def]; ring,
          hstar_u, mul_one]
      have hre : RCLike.re ⟪S x, ((R : ℂ) * u) • x⟫_ℂ ≤ -(R * η) := by
        rw [inner_re_symm, RCLike.re_to_complex, hinner, Complex.re_ofReal_mul, Complex.sub_re,
          Complex.ofReal_re]
        have hmem := hnum _ (T.inner_apply_self_mem_numericalRange hx)
        nlinarith
      dsimp only [B]
      linarith
    obtain ⟨v, hv⟩ := exists_ne (0 : H)
    have hB_nonneg : 0 ≤ B :=
      (sq_nonneg _).trans (hunit_sq _ (norm_unitNormalize_complex hv))
    have hB_lt : B < R ^ 2 := by
      have hlt : ‖S‖ ^ 2 < R * (2 * η) := (div_lt_iff₀ (by positivity)).mp hR
      dsimp only [B]
      linarith
    have hD_le : ‖D‖ ≤ Real.sqrt B := by
      refine D.opNorm_le_bound (Real.sqrt_nonneg B) fun y ↦ ?_
      by_cases hy : y = 0
      · simp [hy]
      · set x : H := ((‖y‖ : ℂ)⁻¹) • y
        have hx : ‖x‖ = 1 := norm_unitNormalize_complex hy
        have hx_le : ‖D x‖ ≤ Real.sqrt B := Real.le_sqrt_of_sq_le (hunit_sq x hx)
        have hy_eq : y = (‖y‖ : ℂ) • x := by
          have hne : (‖y‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hy
          rw [smul_smul, mul_inv_cancel₀ hne, one_smul]
        calc ‖D y‖ = ‖((‖y‖ : ℂ) • D x)‖ := by conv_lhs => rw [hy_eq, map_smul]
          _ = ‖y‖ * ‖D x‖ := by
            rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_norm]
          _ ≤ ‖y‖ * Real.sqrt B := mul_le_mul_of_nonneg_left hx_le (norm_nonneg y)
          _ = Real.sqrt B * ‖y‖ := mul_comm _ _
    exact hD_le.trans_lt ((Real.sqrt_lt' hR_pos).mpr hB_lt)

end HalfPlaneDiscBound

end ContinuousLinearMap

namespace Complex

open Filter Metric Real Set Topology

/-! ### Uniform Enclosing-Disc Convex Domains -/

section UniformEnclosingDiscs

/-- A domain `C : Set ℂ` has *uniform enclosing discs* if it is open, bounded, and convex over `ℝ`,
and there exists a uniform radius `R₀ > 0` such that every boundary point `ζ ∈ frontier C`
admits an outward unit normal `u : ℂ` (`‖u‖ = 1`, `(star u * (z - ζ)).re < 0` on `C`) whose
tangent open disc `Metric.ball (ζ - (R₀ : ℂ) * u) R₀` contains `C`. -/
@[expose] public def HasUniformEnclosingDiscs (C : Set ℂ) : Prop :=
  IsOpen C ∧ Bornology.IsBounded C ∧ Convex ℝ C ∧
    ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ ζ ∈ frontier C, ∃ u : ℂ,
      ‖u‖ = 1 ∧ (∀ z ∈ C, (star u * (z - ζ)).re < 0) ∧
        C ⊆ Metric.ball (ζ - (R₀ : ℂ) * u) R₀

/-- Definitional formula for `Complex.HasUniformEnclosingDiscs`. -/
public lemma hasUniformEnclosingDiscs_def (C : Set ℂ) :
    HasUniformEnclosingDiscs C ↔
      IsOpen C ∧ Bornology.IsBounded C ∧ Convex ℝ C ∧
        ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ ζ ∈ frontier C, ∃ u : ℂ,
          ‖u‖ = 1 ∧ (∀ z ∈ C, (star u * (z - ζ)).re < 0) ∧
            C ⊆ Metric.ball (ζ - (R₀ : ℂ) * u) R₀ := Iff.rfl

/-- Definitional characterization of `Complex.HasUniformEnclosingDiscs`. -/
public theorem hasUniformEnclosingDiscs_iff (C : Set ℂ) :
    HasUniformEnclosingDiscs C ↔
      IsOpen C ∧ Bornology.IsBounded C ∧ Convex ℝ C ∧
        ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ ζ ∈ frontier C, ∃ u : ℂ,
          ‖u‖ = 1 ∧ (∀ z ∈ C, (star u * (z - ζ)).re < 0) ∧
            C ⊆ Metric.ball (ζ - (R₀ : ℂ) * u) R₀ := Iff.rfl

public lemma HasUniformEnclosingDiscs.isOpen {C : Set ℂ} (hC : HasUniformEnclosingDiscs C) :
    IsOpen C := hC.1

public lemma HasUniformEnclosingDiscs.isBounded {C : Set ℂ} (hC : HasUniformEnclosingDiscs C) :
    Bornology.IsBounded C := hC.2.1

public lemma HasUniformEnclosingDiscs.convex {C : Set ℂ} (hC : HasUniformEnclosingDiscs C) :
    Convex ℝ C := hC.2.2.1

private lemma complex_norm_add_ofReal_mul_sq (z : ℂ) {R : ℝ} {u : ℂ} (hu : ‖u‖ = 1) :
    ‖z + (R : ℂ) * u‖ ^ 2 = ‖z‖ ^ 2 + 2 * R * (star u * z).re + R ^ 2 := by
  rw [norm_add_sq (𝕜 := ℝ) z ((R : ℂ) * u)]
  have hinner : RCLike.re ⟪z, (R : ℂ) * u⟫_ℝ = R * (star u * z).re := by
    rw [RCLike.re_to_real, real_inner_comm]
    simp only [Complex.inner, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, add_zero, Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring
  have hnorm : ‖(R : ℂ) * u‖ ^ 2 = R ^ 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, hu, one_pow, mul_one]
  rw [hinner, hnorm]
  ring

/-- Nesting of tangent open discs at `ζ` along unit direction `u`: if `R₀ ≤ R` and `‖u‖ = 1`,
then `Metric.ball (ζ - (R₀ : ℂ) * u) R₀ ⊆ Metric.ball (ζ - (R : ℂ) * u) R`. -/
public theorem ball_sub_smul_subset_ball_sub_smul
    {ζ u : ℂ} (hu : ‖u‖ = 1) {R₀ R : ℝ} (hR : R₀ ≤ R) :
    Metric.ball (ζ - (R₀ : ℂ) * u) R₀ ⊆ Metric.ball (ζ - (R : ℂ) * u) R := by
  intro z hz
  rw [Metric.mem_ball, dist_eq_norm] at hz ⊢
  have hid : z - (ζ - (R : ℂ) * u) = (z - (ζ - (R₀ : ℂ) * u)) + ((R - R₀ : ℝ) : ℂ) * u := by
    simp only [Complex.ofReal_sub]; ring
  rw [hid]
  refine (norm_add_le _ _).trans_lt ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hR), hu, mul_one]
  linarith

/-- Any open tangent disc `Metric.ball (ζ - (R : ℂ) * u) R` (`0 < R`, `‖u‖ = 1`) is disjoint
from the strict outward open half-plane `{z : ℂ | 0 < (star u * (z - ζ)).re}`. -/
public theorem disjoint_ball_sub_smul_halfPlane {ζ u : ℂ} (hu : ‖u‖ = 1) {R : ℝ} (hR : 0 < R) :
    Disjoint (Metric.ball (ζ - (R : ℂ) * u) R) {z : ℂ | 0 < (star u * (z - ζ)).re} := by
  rw [Set.disjoint_left]
  intro z hz hpos
  rw [Metric.mem_ball, dist_eq_norm] at hz
  rw [Set.mem_ofPred_eq] at hpos
  have hsq : ‖z - (ζ - (R : ℂ) * u)‖ ^ 2 =
      ‖z - ζ‖ ^ 2 + 2 * R * (star u * (z - ζ)).re + R ^ 2 := by
    rw [show z - (ζ - (R : ℂ) * u) = (z - ζ) + (R : ℂ) * u by ring]
    exact complex_norm_add_ofReal_mul_sq (z - ζ) hu
  have hlt : ‖z - (ζ - (R : ℂ) * u)‖ ^ 2 < R ^ 2 :=
    pow_lt_pow_left₀ hz (norm_nonneg _) two_ne_zero
  nlinarith [sq_nonneg ‖z - ζ‖]

end UniformEnclosingDiscs

end Complex

namespace ContinuousLinearMap

section ConvexDiscApproximation

open Complex Metric Set

private lemma exists_frontier_halfPlane_of_notMem_closure {C : Set ℂ} (hC_open : IsOpen C)
    {p w : ℂ} (hp : p ∈ C) (hw : w ∉ closure C) :
    ∃ ζ ∈ frontier C, ∀ u : ℂ, (∀ z ∈ C, (star u * (z - ζ)).re < 0) →
      0 < (star u * (w - ζ)).re := by
  set A : Set ℝ := {t : ℝ | t ∈ Icc (0 : ℝ) 1 ∧ (1 - t) • p + t • w ∈ C}
  have hA0 : (0 : ℝ) ∈ A := by
    refine ⟨⟨le_rfl, zero_le_one⟩, ?_⟩
    rw [sub_zero, one_smul, zero_smul, add_zero]
    exact hp
  have hA_ne : A.Nonempty := ⟨0, hA0⟩
  have hA_bdd : BddAbove A := ⟨1, fun _ ht ↦ ht.1.2⟩
  set t₀ : ℝ := sSup A
  have ht₀_le : t₀ ≤ 1 := csSup_le hA_ne fun _ ht ↦ ht.1.2
  set γ : ℝ → ℂ := fun t ↦ (1 - t) • p + t • w
  have hγ_cont : Continuous γ := by fun_prop
  have hζ_cl : γ t₀ ∈ closure C := by
    rw [mem_closure_iff_nhds]
    intro U hU
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hγ_cont.continuousAt.preimage_mem_nhds hU)
    obtain ⟨t, htA, ht_lt⟩ := exists_lt_of_lt_csSup hA_ne (sub_lt_self t₀ hδ)
    have hdist : dist t t₀ < δ := by
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (le_csSup hA_bdd htA))]
      linarith
    exact ⟨γ t, hball hdist, htA.2⟩
  have ht₀_lt_one : t₀ < 1 := lt_of_le_of_ne ht₀_le fun h1 ↦ hw (by simpa [γ, h1] using hζ_cl)
  have hζ_notMem : γ t₀ ∉ C := by
    intro hmem
    obtain ⟨δ, hδ, hball⟩ :=
      Metric.mem_nhds_iff.mp (hγ_cont.continuousAt.preimage_mem_nhds (hC_open.mem_nhds hmem))
    set t' : ℝ := min 1 (t₀ + δ / 2)
    have ht'_gt : t₀ < t' := lt_min ht₀_lt_one (by linarith)
    have ht'_A : t' ∈ A := by
      refine ⟨⟨(le_csSup hA_bdd hA0).trans ht'_gt.le, min_le_left _ _⟩, hball ?_⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht'_gt.le)]
      linarith [min_le_right (1 : ℝ) (t₀ + δ / 2)]
    exact absurd (le_csSup hA_bdd ht'_A) (not_le_of_gt ht'_gt)
  have hζ_front : γ t₀ ∈ frontier C := ⟨hζ_cl, by rwa [hC_open.interior_eq]⟩
  have ht₀_pos : 0 < t₀ := by
    have hγ0 : γ 0 ∈ C := by
      rw [show γ 0 = p by simp [γ]]
      exact hp
    obtain ⟨δ, hδ, hball⟩ :=
      Metric.mem_nhds_iff.mp (hγ_cont.continuousAt.preimage_mem_nhds (hC_open.mem_nhds hγ0))
    set t' : ℝ := min 1 (δ / 2)
    have ht'_pos : 0 < t' := lt_min zero_lt_one (by positivity)
    have ht'_A : t' ∈ A := by
      refine ⟨⟨ht'_pos.le, min_le_left _ _⟩, hball ?_⟩
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht'_pos]
      linarith [min_le_right (1 : ℝ) (δ / 2)]
    exact ht'_pos.trans_le (le_csSup hA_bdd ht'_A)
  refine ⟨γ t₀, hζ_front, fun u hu ↦ ?_⟩
  have hp_lt : (star u * (p - γ t₀)).re < 0 := hu p hp
  have hrel : (t₀ : ℂ) * (w - γ t₀) = -((1 - t₀ : ℝ) : ℂ) * (p - γ t₀) := by
    simp only [γ, Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one]
    ring
  have hmul_re : t₀ * (star u * (w - γ t₀)).re = -(1 - t₀) * (star u * (p - γ t₀)).re := by
    have h1 := congrArg Complex.re (congrArg (star u * ·) hrel)
    have h2 : (star u * ((t₀ : ℂ) * (w - γ t₀))).re = t₀ * (star u * (w - γ t₀)).re := by
      rw [mul_left_comm, Complex.re_ofReal_mul]
    have h3 : (star u * (-((1 - t₀ : ℝ) : ℂ) * (p - γ t₀))).re =
        -(1 - t₀) * (star u * (p - γ t₀)).re := by
      rw [show star u * (-((1 - t₀ : ℝ) : ℂ) * (p - γ t₀)) =
          ((-(1 - t₀) : ℝ) : ℂ) * (star u * (p - γ t₀)) by simp; ring,
        Complex.re_ofReal_mul]
    linarith
  have hpos : 0 < -(1 - t₀) * (star u * (p - γ t₀)).re := by
    have h1 : 0 < 1 - t₀ := sub_pos.mpr ht₀_lt_one
    nlinarith
  nlinarith

private lemma exists_finset_halfPlane_cover {C : Set ℂ} (hC_open : IsOpen C)
    (hC_bdd : Bornology.IsBounded C) {p : ℂ} (hp : p ∈ C) {ε : ℝ} (hε : 0 < ε)
    (uFn : frontier C → ℂ)
    (hu_half : ∀ ζ : frontier C, ∀ z ∈ C, (star (uFn ζ) * (z - ζ.1)).re < 0) :
    ∃ s : Finset (frontier C), s.Nonempty ∧
      ∀ z : ℂ, z ∉ Metric.thickening ε C →
        ∃ ζ ∈ s, 0 < (star (uFn ζ) * (z - ζ.1)).re := by
  obtain ⟨M₀, hM₀⟩ := hC_bdd.thickening.subset_ball (0 : ℂ)
  set M : ℝ := max M₀ 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hthick_ball : Metric.thickening ε C ⊆ Metric.ball (0 : ℂ) M :=
    hM₀.trans (Metric.ball_subset_ball (le_max_left _ _))
  have hp_norm : ‖p‖ < M := by
    simpa [Metric.mem_ball, dist_zero_right] using
      hthick_ball (Metric.self_subset_thickening hε C hp)
  set K : Set ℂ := Metric.closedBall (0 : ℂ) M \ Metric.thickening ε C
  have hK_compact : IsCompact K :=
    (isCompact_closedBall (0 : ℂ) M).diff Metric.isOpen_thickening
  have hM_mem_K : (M : ℂ) ∈ K := by
    refine ⟨?_, fun hmem ↦ ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hM_pos]
    · have hlt := hthick_ball hmem
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hM_pos] at hlt
      exact lt_irrefl M hlt
  let U : frontier C → Set ℂ := fun ζ ↦ {z : ℂ | 0 < (star (uFn ζ) * (z - ζ.1)).re}
  have hU_open : ∀ ζ : frontier C, IsOpen (U ζ) := fun ζ ↦
    isOpen_lt continuous_const (by fun_prop)
  have hK_cover : K ⊆ ⋃ ζ : frontier C, U ζ := fun w hw ↦ by
    have hw_cl : w ∉ closure C :=
      fun hmem ↦ hw.2 (Metric.closure_subset_thickening hε C hmem)
    obtain ⟨ζ, hζ, hpos⟩ := exists_frontier_halfPlane_of_notMem_closure hC_open hp hw_cl
    exact mem_iUnion.mpr ⟨⟨ζ, hζ⟩, hpos (uFn ⟨ζ, hζ⟩) (hu_half ⟨ζ, hζ⟩)⟩
  obtain ⟨s, hs_cover⟩ := hK_compact.elim_finite_subcover U hU_open hK_cover
  have hs_ne : s.Nonempty := by
    obtain ⟨ζ, hζ_s, _⟩ := mem_iUnion₂.mp (hs_cover hM_mem_K)
    exact ⟨ζ, hζ_s⟩
  refine ⟨s, hs_ne, fun z hz ↦ ?_⟩
  by_cases hzM : ‖z‖ ≤ M
  · obtain ⟨ζ, hζ_s, hζ_U⟩ := mem_iUnion₂.mp
      (hs_cover ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hzM, hz⟩)
    exact ⟨ζ, hζ_s, hζ_U⟩
  · push Not at hzM
    set γ : ℝ → ℂ := fun t ↦ (1 - t) • p + t • z
    have hγ_cont : Continuous (fun t ↦ ‖γ t‖) := by fun_prop
    have hM_icc : M ∈ Icc ‖γ 0‖ ‖γ 1‖ := by
      refine ⟨?_, ?_⟩
      · simpa [γ] using hp_norm.le
      · simpa [γ] using hzM.le
    obtain ⟨t, ht_icc, ht_norm⟩ :=
      intermediate_value_Icc zero_le_one hγ_cont.continuousOn hM_icc
    dsimp only at ht_norm
    have ht_pos : 0 < t := lt_of_le_of_ne ht_icc.1 fun h0 ↦ by
      rw [← h0] at ht_norm; simp only [γ, sub_zero, one_smul, zero_smul, add_zero] at ht_norm
      linarith [hp_norm]
    have hw_K : γ t ∈ K := by
      refine ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using ht_norm.le, fun hmem ↦ ?_⟩
      have hlt := hthick_ball hmem
      rw [Metric.mem_ball, dist_zero_right, ht_norm] at hlt
      exact lt_irrefl M hlt
    obtain ⟨ζ, hζ_s, hζ_U⟩ := mem_iUnion₂.mp (hs_cover hw_K)
    refine ⟨ζ, hζ_s, ?_⟩
    rw [Set.mem_ofPred_eq] at hζ_U
    have hp_neg : (star (uFn ζ) * (p - ζ.1)).re < 0 := hu_half ζ p hp
    have hsplit : γ t - ζ.1 = ((1 - t : ℝ) : ℂ) * (p - ζ.1) + (t : ℂ) * (z - ζ.1) := by
      simp only [γ, Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one]; ring
    have hre_split : (star (uFn ζ) * (γ t - ζ.1)).re =
        (1 - t) * (star (uFn ζ) * (p - ζ.1)).re + t * (star (uFn ζ) * (z - ζ.1)).re := by
      rw [hsplit, mul_add, Complex.add_re, mul_left_comm, Complex.re_ofReal_mul,
        mul_left_comm (star (uFn ζ)), Complex.re_ofReal_mul]
    have hprod_le : (1 - t) * (star (uFn ζ) * (p - ζ.1)).re ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht_icc.2) hp_neg.le
    have ht_mul_pos : 0 < t * (star (uFn ζ) * (z - ζ.1)).re := by linarith
    exact pos_of_mul_pos_right ht_mul_pos ht_pos.le

/-- **Agler--McCarthy--Young finite-disc bounding approximation theorem**:
if `C : Set ℂ` satisfies `Complex.HasUniformEnclosingDiscs C`, `ε > 0`, and
`T : H →L[ℂ] H` satisfies `closure T.numericalRange ⊆ C`, then there exist `m > 0`, centers
`c : Fin m → ℂ`, and radii `r : Fin m → ℝ` (`0 < r j`) such that:
1. `C ⊆ ⋂ j, Metric.ball (c j) (r j)`,
2. `⋂ j, Metric.ball (c j) (r j) ⊆ Metric.thickening ε C`, and
3. `‖T - c j • (1 : H →L[ℂ] H)‖ < r j` for every `j`. -/
public theorem exists_finset_disc_cover_of_closure_numericalRange_subset
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →L[ℂ] H) {C : Set ℂ} (hC : Complex.HasUniformEnclosingDiscs C)
    {ε : ℝ} (hε : 0 < ε) (hnum : closure T.numericalRange ⊆ C) :
    ∃ (m : ℕ) (_ : 0 < m) (c : Fin m → ℂ) (r : Fin m → ℝ),
      (∀ j, 0 < r j) ∧
      (C ⊆ ⋂ j, Metric.ball (c j) (r j)) ∧
      (⋂ j, Metric.ball (c j) (r j) ⊆ Metric.thickening ε C) ∧
      (∀ j, ‖T - c j • (1 : H →L[ℂ] H)‖ < r j) := by
  by_cases hC_ne : C.Nonempty
  · obtain ⟨p, hp⟩ := hC_ne
    rcases hC with ⟨hC_open, hC_bdd, _, R₀, hR₀_pos, hC_disc⟩
    classical
    let uFn : frontier C → ℂ := fun ζ ↦ Classical.choose (hC_disc ζ.1 ζ.2)
    have hu_norm : ∀ ζ : frontier C, ‖uFn ζ‖ = 1 :=
      fun ζ ↦ (Classical.choose_spec (hC_disc ζ.1 ζ.2)).1
    have hu_half : ∀ ζ : frontier C, ∀ z ∈ C, (star (uFn ζ) * (z - ζ.1)).re < 0 :=
      fun ζ ↦ (Classical.choose_spec (hC_disc ζ.1 ζ.2)).2.1
    have hu_ball : ∀ ζ : frontier C, C ⊆ Metric.ball (ζ.1 - (R₀ : ℂ) * uFn ζ) R₀ :=
      fun ζ ↦ (Classical.choose_spec (hC_disc ζ.1 ζ.2)).2.2
    obtain ⟨s, hs_ne, hout_cover⟩ :=
      exists_finset_halfPlane_cover hC_open hC_bdd hp hε uFn hu_half
    have hR_exists : ∃ R : ℝ, R₀ ≤ R ∧
        ∀ ζ ∈ s, ‖T - (ζ.1 - (R : ℂ) * uFn ζ) • (1 : H →L[ℂ] H)‖ < R := by
      by_cases hH : Subsingleton H
      · refine ⟨R₀, le_rfl, fun ζ _ ↦ ?_⟩
        rw [Subsingleton.elim (T - (ζ.1 - (R₀ : ℂ) * uFn ζ) • (1 : H →L[ℂ] H)) 0, norm_zero]
        exact hR₀_pos
      · have : Nontrivial H := not_subsingleton_iff_nontrivial.mp hH
        have hKT_ne : (closure T.numericalRange).Nonempty :=
          T.numericalRange_nonempty.closure
        have hKT_compact : IsCompact (closure T.numericalRange) :=
          (isCompact_closedBall (0 : ℂ) ‖T‖).of_isClosed_subset isClosed_closure
            (closure_minimal T.numericalRange_subset_closedBall isClosed_closedBall)
        have hη_exists : ∀ ζ : frontier C, ∃ η : ℝ, 0 < η ∧
            ∀ z ∈ T.numericalRange, (star (uFn ζ) * (z - ζ.1)).re ≤ -η := fun ζ ↦ by
          let f : ℂ → ℝ := fun z ↦ (star (uFn ζ) * (z - ζ.1)).re
          have hcont : ContinuousOn f (closure T.numericalRange) := by fun_prop
          obtain ⟨zₘ, hzₘ_cl, hzₘ_max⟩ := hKT_compact.exists_isMaxOn hKT_ne hcont
          refine ⟨-(f zₘ), neg_pos.mpr (hu_half ζ zₘ (hnum hzₘ_cl)), fun z hz ↦ ?_⟩
          have hle : f z ≤ f zₘ := hzₘ_max (subset_closure hz)
          dsimp only [f] at hle ⊢
          linarith
        choose ηFn hη_pos hη_le using hη_exists
        set R : ℝ :=
          max R₀ (1 + s.sup' hs_ne fun ζ ↦ ‖T - ζ.1 • (1 : H →L[ℂ] H)‖ ^ 2 / (2 * ηFn ζ))
        refine ⟨R, le_max_left _ _, fun ζ hζ_s ↦ ?_⟩
        have hR_gt : ‖T - ζ.1 • (1 : H →L[ℂ] H)‖ ^ 2 / (2 * ηFn ζ) < R := by
          have hle := Finset.le_sup' (fun ξ ↦ ‖T - ξ.1 • (1 : H →L[ℂ] H)‖ ^ 2 / (2 * ηFn ξ)) hζ_s
          exact lt_of_lt_of_le (by linarith) (le_max_right _ _)
        have hnum_shift : ∀ w ∈ (T - ζ.1 • (1 : H →L[ℂ] H)).numericalRange,
            (star (uFn ζ) * w).re ≤ 0 - ηFn ζ := by
          intro w hw
          rw [T.numericalRange_sub_smul_one ζ.1] at hw
          obtain ⟨z, hz, rfl⟩ := hw
          simpa using hη_le ζ z hz
        have hR_shift : ‖(T - ζ.1 • (1 : H →L[ℂ] H)) -
            ((0 : ℂ) * uFn ζ) • (1 : H →L[ℂ] H)‖ ^ 2 / (2 * ηFn ζ) < R := by
          simpa using hR_gt
        have hbound := (T - ζ.1 • (1 : H →L[ℂ] H)).norm_sub_smul_lt_of_re_numericalRange_le
          (hu_norm ζ) 0 (hη_pos ζ) hnum_shift hR_shift
        have heq : (T - ζ.1 • (1 : H →L[ℂ] H)) -
            (((0 - R : ℝ) : ℂ) * uFn ζ) • (1 : H →L[ℂ] H) =
            T - (ζ.1 - (R : ℂ) * uFn ζ) • (1 : H →L[ℂ] H) := by
          simp only [zero_sub, Complex.ofReal_neg, neg_mul, neg_smul, sub_neg_eq_add]
          rw [sub_smul]
          abel
        rwa [heq] at hbound
    obtain ⟨R, hR_ge, hR_op⟩ := hR_exists
    have hR_pos : 0 < R := hR₀_pos.trans_le hR_ge
    set e := s.equivFin
    refine ⟨s.card, Finset.card_pos.mpr hs_ne,
      fun j ↦ (e.symm j).1.1 - (R : ℂ) * uFn (e.symm j).1,
      fun _ ↦ R, fun _ ↦ hR_pos, ?_, ?_, ?_⟩
    · refine subset_iInter fun j ↦ ?_
      exact (hu_ball (e.symm j).1).trans (ball_sub_smul_subset_ball_sub_smul (hu_norm _) hR_ge)
    · intro z hz
      by_contra hz_not
      obtain ⟨ζ, hζ_s, hζ_U⟩ := hout_cover z hz_not
      set j : Fin s.card := e ⟨ζ, hζ_s⟩
      have hj_ball : z ∈ Metric.ball (ζ.1 - (R : ℂ) * uFn ζ) R := by
        simpa [j] using mem_iInter.mp hz j
      exact (disjoint_ball_sub_smul_halfPlane (hu_norm ζ) hR_pos).notMem_of_mem_left hj_ball hζ_U
    · exact fun j ↦ hR_op (e.symm j).1 (e.symm j).2
  · rw [not_nonempty_iff_eq_empty] at hC_ne
    subst hC_ne
    have hnum_empty : T.numericalRange = ∅ :=
      eq_empty_of_subset_empty (subset_closure.trans hnum)
    have hH : Subsingleton H := by
      by_contra hnot
      have : Nontrivial H := not_subsingleton_iff_nontrivial.mp hnot
      exact T.numericalRange_nonempty.ne_empty hnum_empty
    refine ⟨2, by norm_num, ![(-1 : ℂ), 1], ![1, 1], fun j ↦ by fin_cases j <;> norm_num,
      empty_subset _, fun z hz ↦ ?_, fun j ↦ ?_⟩
    · have h0 := mem_iInter.mp hz 0
      have h1 := mem_iInter.mp hz 1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Metric.mem_ball, dist_eq_norm] at h0 h1
      have h2 : ‖(1 : ℂ) - (-1 : ℂ)‖ < 2 := by
        calc ‖(1 : ℂ) - (-1 : ℂ)‖ = ‖((1 : ℂ) - z) + (z - (-1 : ℂ))‖ := by ring_nf
          _ ≤ ‖(1 : ℂ) - z‖ + ‖z - (-1 : ℂ)‖ := norm_add_le _ _
          _ = ‖z - 1‖ + ‖z - (-1 : ℂ)‖ := by rw [norm_sub_rev]
          _ < 1 + 1 := add_lt_add h1 h0
          _ = 2 := by norm_num
      norm_num at h2
    · rw [Subsingleton.elim (T - (![(-1 : ℂ), 1] j) • (1 : H →L[ℂ] H)) 0, norm_zero]
      fin_cases j <;> norm_num

/-- Complete-Hilbert-space strengthening of
`exists_finset_disc_cover_of_closure_numericalRange_subset` including spectral inclusion
`spectrum ℂ T ⊆ ⋂ j, Metric.ball (c j) (r j)`. -/
public theorem exists_finset_disc_cover_and_spectrum_subset
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] H) {C : Set ℂ} (hC : Complex.HasUniformEnclosingDiscs C)
    {ε : ℝ} (hε : 0 < ε) (hnum : closure T.numericalRange ⊆ C) :
    ∃ (m : ℕ) (_ : 0 < m) (c : Fin m → ℂ) (r : Fin m → ℝ),
      (∀ j, 0 < r j) ∧
      (C ⊆ ⋂ j, Metric.ball (c j) (r j)) ∧
      (⋂ j, Metric.ball (c j) (r j) ⊆ Metric.thickening ε C) ∧
      (∀ j, ‖T - c j • (1 : H →L[ℂ] H)‖ < r j) ∧
      (spectrum ℂ T ⊆ ⋂ j, Metric.ball (c j) (r j)) := by
  obtain ⟨m, hm, c, r, hr, hC_sub, hthick, hnorm⟩ :=
    T.exists_finset_disc_cover_of_closure_numericalRange_subset hC hε hnum
  exact ⟨m, hm, c, r, hr, hC_sub, hthick, hnorm,
    T.spectrum_subset_closure_numericalRange.trans (hnum.trans hC_sub)⟩

end ConvexDiscApproximation

end ContinuousLinearMap

namespace Complex

open Filter Metric Real Set Topology

/-! ### Explicit Open Axis-Aligned and Scaled Ellipses -/

section OpenAxisEllipse

/-- The open axis-aligned ellipse $\{z \in \mathbb{C} : (\mathrm{Re}\,z)^2 / a^2 +
(\mathrm{Im}\,z)^2 / b^2 < 1\}$. -/
@[expose] public def openAxisEllipse (a b : ℝ) : Set ℂ :=
  {z : ℂ | z.re ^ 2 / a ^ 2 + z.im ^ 2 / b ^ 2 < 1}

public lemma openAxisEllipse_def (a b : ℝ) :
    openAxisEllipse a b = {z : ℂ | z.re ^ 2 / a ^ 2 + z.im ^ 2 / b ^ 2 < 1} := rfl

@[simp, grind =] public lemma mem_openAxisEllipse (a b : ℝ) (z : ℂ) :
    z ∈ openAxisEllipse a b ↔ z.re ^ 2 / a ^ 2 + z.im ^ 2 / b ^ 2 < 1 := Iff.rfl

/-- For `a, b : ℝ`, `openAxisEllipse a b` is open in `ℂ`. -/
public theorem isOpen_openAxisEllipse (a b : ℝ) : IsOpen (openAxisEllipse a b) :=
  isOpen_lt (by fun_prop) continuous_const

/-- For `a, b : ℝ`, `openAxisEllipse a b` is convex over `ℝ`. -/
public theorem convex_openAxisEllipse (a b : ℝ) : Convex ℝ (openAxisEllipse a b) := by
  intro x hx y hy s t hs ht hst
  rw [mem_openAxisEllipse] at hx hy ⊢
  have hsq (u v : ℝ) : (s * u + t * v) ^ 2 ≤ s * u ^ 2 + t * v ^ 2 := by
    have : s * u ^ 2 + t * v ^ 2 - (s * u + t * v) ^ 2 = s * t * (u - v) ^ 2 := by
      linear_combination (s * u ^ 2 + t * v ^ 2) * hst.symm
    nlinarith [mul_nonneg hs ht, sq_nonneg (u - v)]
  simp only [Complex.real_smul, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
  have h1 := div_le_div_of_nonneg_right (hsq x.re y.re) (sq_nonneg a)
  have h2 := div_le_div_of_nonneg_right (hsq x.im y.im) (sq_nonneg b)
  have hcomb : (s * x.re ^ 2 + t * y.re ^ 2) / a ^ 2 + (s * x.im ^ 2 + t * y.im ^ 2) / b ^ 2 =
      s * (x.re ^ 2 / a ^ 2 + x.im ^ 2 / b ^ 2) + t * (y.re ^ 2 / a ^ 2 + y.im ^ 2 / b ^ 2) := by
    ring
  have hle : (s * x.re + t * y.re) ^ 2 / a ^ 2 + (s * x.im + t * y.im) ^ 2 / b ^ 2 ≤
      s * (x.re ^ 2 / a ^ 2 + x.im ^ 2 / b ^ 2) + t * (y.re ^ 2 / a ^ 2 + y.im ^ 2 / b ^ 2) := by
    linarith
  refine hle.trans_lt ?_
  rcases eq_or_lt_of_le hs with rfl | _
  · simp only [zero_add] at hst; subst hst; simpa using hy
  · nlinarith

/-- For `a ≠ 0` and `b ≠ 0`, `openAxisEllipse a b` is bounded in `ℂ`. -/
public theorem isBounded_openAxisEllipse {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    Bornology.IsBounded (openAxisEllipse a b) := by
  set M : ℝ := max |a| |b|
  have hsub : openAxisEllipse a b ⊆ Metric.closedBall (0 : ℂ) M := fun z hz ↦ by
    rw [mem_openAxisEllipse] at hz
    rw [Metric.mem_closedBall, dist_zero_right]
    have hM_pos : 0 < M := lt_of_lt_of_le (abs_pos.mpr ha) (le_max_left _ _)
    have ha2 : a ^ 2 ≤ M ^ 2 := by
      rw [← sq_abs a]; exact pow_le_pow_left₀ (abs_nonneg a) (le_max_left _ _) 2
    have hb2 : b ^ 2 ≤ M ^ 2 := by
      rw [← sq_abs b]; exact pow_le_pow_left₀ (abs_nonneg b) (le_max_right _ _) 2
    have h1 := div_le_div_of_nonneg_left (sq_nonneg z.re) (sq_pos_iff.mpr ha) ha2
    have h2 := div_le_div_of_nonneg_left (sq_nonneg z.im) (sq_pos_iff.mpr hb) hb2
    have hsum : (z.re ^ 2 + z.im ^ 2) / M ^ 2 < 1 := by
      rw [add_div]; linarith
    have hsq_lt : ‖z‖ ^ 2 < M ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← sq, ← sq]
      exact (div_lt_one (sq_pos_of_pos hM_pos)).mp hsum
    nlinarith [norm_nonneg z]
  exact Metric.isBounded_closedBall.subset hsub

/-- The closure of `openAxisEllipse a b` is `{z : ℂ | z.re ^ 2 / a ^ 2 + z.im ^ 2 / b ^ 2 ≤ 1}`. -/
public theorem closure_openAxisEllipse (a b : ℝ) :
    closure (openAxisEllipse a b) = {z : ℂ | z.re ^ 2 / a ^ 2 + z.im ^ 2 / b ^ 2 ≤ 1} := by
  refine Subset.antisymm (closure_minimal (fun z hz ↦ le_of_lt ((mem_openAxisEllipse a b z).mp hz))
    (isClosed_le (by fun_prop) continuous_const)) fun z hz ↦ mem_closure_iff_nhds.mpr fun U hU ↦ ?_
  have hlim : Tendsto (fun t : ℝ ↦ t • z) (𝓝[<] (1 : ℝ)) (𝓝 ((1 : ℝ) • z)) :=
    (continuous_id.smul continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  rw [one_smul] at hlim
  obtain ⟨t, htU, ht0, ht1⟩ := ((hlim.eventually hU).and (Ico_mem_nhdsLT zero_lt_one)).exists
  refine ⟨t • z, htU, ?_⟩
  rw [mem_openAxisEllipse, Complex.real_smul]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, add_zero]
  rw [show (t * z.re) ^ 2 / a ^ 2 + (t * z.im) ^ 2 / b ^ 2 =
      t ^ 2 * (z.re ^ 2 / a ^ 2 + z.im ^ 2 / b ^ 2) by ring]
  exact (mul_le_of_le_one_right (sq_nonneg t) hz).trans_lt (by nlinarith)

/-- The frontier of `openAxisEllipse a b` is `{z : ℂ | z.re ^ 2 / a ^ 2 + z.im ^ 2 / b ^ 2 = 1}`. -/
public theorem frontier_openAxisEllipse (a b : ℝ) :
    frontier (openAxisEllipse a b) = {z : ℂ | z.re ^ 2 / a ^ 2 + z.im ^ 2 / b ^ 2 = 1} := by
  rw [frontier, (isOpen_openAxisEllipse a b).interior_eq, closure_openAxisEllipse]
  ext z
  simp [le_antisymm_iff]

private lemma axisEllipse_normal_norm_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {ζ : ℂ}
    (hζ : ζ.re ^ 2 / a ^ 2 + ζ.im ^ 2 / b ^ 2 = 1) :
    ‖(⟨ζ.re / a ^ 2, ζ.im / b ^ 2⟩ : ℂ)‖ ≤ max a⁻¹ b⁻¹ := by
  set v : ℂ := ⟨ζ.re / a ^ 2, ζ.im / b ^ 2⟩
  set M : ℝ := max a⁻¹ b⁻¹
  have hM_pos : 0 < M := lt_of_lt_of_le (inv_pos.mpr ha) (le_max_left _ _)
  have hL_sq : ‖v‖ ^ 2 ≤ M ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [v, ← sq]
    have him2 : (ζ.im / b ^ 2) ^ 2 = (ζ.im ^ 2 / b ^ 2) * (b⁻¹) ^ 2 := by ring
    have hre2 : (ζ.re / a ^ 2) ^ 2 = (ζ.re ^ 2 / a ^ 2) * (a⁻¹) ^ 2 := by ring
    have ha_le : (a⁻¹) ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (by positivity) (le_max_left _ _) 2
    have hb_le : (b⁻¹) ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (by positivity) (le_max_right _ _) 2
    have hmul1 := mul_le_mul_of_nonneg_left ha_le (div_nonneg (sq_nonneg ζ.re) (sq_nonneg a))
    have hmul2 := mul_le_mul_of_nonneg_left hb_le (div_nonneg (sq_nonneg ζ.im) (sq_nonneg b))
    nlinarith
  exact (sq_le_sq₀ (norm_nonneg v) hM_pos.le).mp hL_sq

/-- Every axis-aligned open ellipse `openAxisEllipse a b` (`a > 0`, `b > 0`) satisfies
`Complex.HasUniformEnclosingDiscs` with explicit osculating radius `max (a ^ 2 / b) (b ^ 2 / a)`. -/
public theorem hasUniformEnclosingDiscs_openEllipse_axis {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    HasUniformEnclosingDiscs (openAxisEllipse a b) := by
  refine ⟨isOpen_openAxisEllipse a b, isBounded_openAxisEllipse ha.ne' hb.ne',
    convex_openAxisEllipse a b, max (a ^ 2 / b) (b ^ 2 / a), by positivity, fun ζ hζ ↦ ?_⟩
  rw [frontier_openAxisEllipse, mem_ofPred_eq] at hζ
  set R₀ : ℝ := max (a ^ 2 / b) (b ^ 2 / a)
  set v : ℂ := ⟨ζ.re / a ^ 2, ζ.im / b ^ 2⟩
  have hv_ne : v ≠ 0 := by
    intro hv0
    have hre : v.re = 0 := congrArg Complex.re hv0
    have him : v.im = 0 := congrArg Complex.im hv0
    simp only [v, div_eq_zero_iff, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      pow_eq_zero_iff, ha.ne', hb.ne', or_false] at hre him
    rw [hre, him] at hζ
    norm_num at hζ
  set L : ℝ := ‖v‖
  have hL_pos : 0 < L := norm_pos_iff.mpr hv_ne
  set u : ℂ := ((L⁻¹ : ℝ) : ℂ) * v
  have hu_norm : ‖u‖ = 1 := by
    dsimp only [u]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hL_pos),
      inv_mul_cancel₀ hL_pos.ne']
  have hstar_prod : ∀ z : ℂ, L * (star u * (z - ζ)).re =
      (z.re * ζ.re / a ^ 2 + z.im * ζ.im / b ^ 2) - 1 := fun z ↦ by
    have hre_u : (star u * (z - ζ)).re =
        L⁻¹ * ((ζ.re / a ^ 2) * (z.re - ζ.re) + (ζ.im / b ^ 2) * (z.im - ζ.im)) := by
      simp only [u, v, star_mul, Complex.star_def, Complex.conj_ofReal, Complex.mul_re,
        Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.sub_re, Complex.sub_im,
        Complex.ofReal_re, Complex.ofReal_im]
      ring
    rw [hre_u, ← mul_assoc, mul_inv_cancel₀ hL_pos.ne', one_mul]
    linear_combination -hζ
  have hquad_diff : ∀ z : ℂ,
      (z.re - ζ.re) ^ 2 / a ^ 2 + (z.im - ζ.im) ^ 2 / b ^ 2 =
        (z.re ^ 2 / a ^ 2 + z.im ^ 2 / b ^ 2) + (ζ.re ^ 2 / a ^ 2 + ζ.im ^ 2 / b ^ 2) -
          2 * (z.re * ζ.re / a ^ 2 + z.im * ζ.im / b ^ 2) := fun z ↦ by ring
  have hL_le : L ≤ max a⁻¹ b⁻¹ := axisEllipse_normal_norm_le ha hb hζ
  have haL : a ^ 2 * L ≤ R₀ := by
    rcases le_total a b with hab | hba
    · have hmax : max a⁻¹ b⁻¹ = a⁻¹ := max_eq_left (inv_anti₀ ha hab)
      have ha2L : a ^ 2 * L ≤ a := by
        calc a ^ 2 * L ≤ a ^ 2 * a⁻¹ := mul_le_mul_of_nonneg_left (hmax ▸ hL_le) (sq_nonneg a)
          _ = a := by field_simp [ha.ne']
      exact ha2L.trans
        ((by rw [le_div_iff₀ ha]; nlinarith : a ≤ b ^ 2 / a).trans (le_max_right _ _))
    · have hmax : max a⁻¹ b⁻¹ = b⁻¹ := max_eq_right (inv_anti₀ hb hba)
      have ha2L : a ^ 2 * L ≤ a ^ 2 / b := by
        calc a ^ 2 * L ≤ a ^ 2 * b⁻¹ := mul_le_mul_of_nonneg_left (hmax ▸ hL_le) (sq_nonneg a)
          _ = a ^ 2 / b := by ring
      exact ha2L.trans (le_max_left _ _)
  have hbL : b ^ 2 * L ≤ R₀ := by
    rcases le_total a b with hab | hba
    · have hmax : max a⁻¹ b⁻¹ = a⁻¹ := max_eq_left (inv_anti₀ ha hab)
      have hb2L : b ^ 2 * L ≤ b ^ 2 / a := by
        calc b ^ 2 * L ≤ b ^ 2 * a⁻¹ := mul_le_mul_of_nonneg_left (hmax ▸ hL_le) (sq_nonneg b)
          _ = b ^ 2 / a := by ring
      exact hb2L.trans (le_max_right _ _)
    · have hmax : max a⁻¹ b⁻¹ = b⁻¹ := max_eq_right (inv_anti₀ hb hba)
      have hb2L : b ^ 2 * L ≤ b := by
        calc b ^ 2 * L ≤ b ^ 2 * b⁻¹ := mul_le_mul_of_nonneg_left (hmax ▸ hL_le) (sq_nonneg b)
          _ = b := by field_simp [hb.ne']
      exact hb2L.trans ((by rw [le_div_iff₀ hb]; nlinarith : b ≤ a ^ 2 / b).trans (le_max_left _ _))
  refine ⟨u, hu_norm, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · rw [mem_openAxisEllipse] at hz
    have h1 := hquad_diff z
    have h2 := hstar_prod z
    have hneg : L * (star u * (z - ζ)).re < 0 := by
      have hnn : 0 ≤ (z.re - ζ.re) ^ 2 / a ^ 2 + (z.im - ζ.im) ^ 2 / b ^ 2 := by positivity
      linarith
    nlinarith
  · rw [mem_openAxisEllipse] at hz
    rw [Metric.mem_ball, dist_eq_norm]
    have hR₀_pos : 0 < R₀ := by positivity
    have h1 := hquad_diff z
    have h2 := hstar_prod z
    have hstrict : (z.re - ζ.re) ^ 2 / a ^ 2 + (z.im - ζ.im) ^ 2 / b ^ 2 <
        -2 * L * (star u * (z - ζ)).re := by linarith
    have hre_bound : L * (z.re - ζ.re) ^ 2 ≤ R₀ * ((z.re - ζ.re) ^ 2 / a ^ 2) := by
      have h := mul_le_mul_of_nonneg_right haL (div_nonneg (sq_nonneg (z.re - ζ.re)) (sq_nonneg a))
      simpa [show a ^ 2 * L * ((z.re - ζ.re) ^ 2 / a ^ 2) = L * (z.re - ζ.re) ^ 2 by
        field_simp [ha.ne']] using h
    have him_bound : L * (z.im - ζ.im) ^ 2 ≤ R₀ * ((z.im - ζ.im) ^ 2 / b ^ 2) := by
      have h := mul_le_mul_of_nonneg_right hbL (div_nonneg (sq_nonneg (z.im - ζ.im)) (sq_nonneg b))
      simpa [show b ^ 2 * L * ((z.im - ζ.im) ^ 2 / b ^ 2) = L * (z.im - ζ.im) ^ 2 by
        field_simp [hb.ne']] using h
    have hmul_lt : L * ‖z - ζ‖ ^ 2 < L * (-2 * R₀ * (star u * (z - ζ)).re) := by
      have hnorm_sq : ‖z - ζ‖ ^ 2 = (z.re - ζ.re) ^ 2 + (z.im - ζ.im) ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
      rw [hnorm_sq, mul_add]
      have hR_mul : R₀ * ((z.re - ζ.re) ^ 2 / a ^ 2 + (z.im - ζ.im) ^ 2 / b ^ 2) <
          R₀ * (-2 * L * (star u * (z - ζ)).re) :=
        mul_lt_mul_of_pos_left hstrict hR₀_pos
      linarith
    have hnorm_lt : ‖z - ζ‖ ^ 2 < -2 * R₀ * (star u * (z - ζ)).re :=
      lt_of_mul_lt_mul_left hmul_lt hL_pos.le
    have hsq_lt : ‖z - (ζ - (R₀ : ℂ) * u)‖ ^ 2 < R₀ ^ 2 := by
      rw [show z - (ζ - (R₀ : ℂ) * u) = (z - ζ) + (R₀ : ℂ) * u by ring,
        complex_norm_add_ofReal_mul_sq (z - ζ) hu_norm]
      linarith
    exact (sq_lt_sq₀ (norm_nonneg _) hR₀_pos.le).mp hsq_lt

/-- `Complex.openEllipse δ` equals `Complex.openAxisEllipse (1 + δ) (1 - δ)`. -/
public theorem openEllipse_eq_openAxisEllipse (δ : ℝ) :
    openEllipse δ = openAxisEllipse (1 + δ) (1 - δ) := rfl

/-- For `0 < s`, `s • Complex.openEllipse δ` equals
`Complex.openAxisEllipse (s * (1 + δ)) (s * (1 - δ))`. -/
public theorem smul_openEllipse_eq_openAxisEllipse {s : ℝ} (hs : 0 < s) (δ : ℝ) :
    s • openEllipse δ = openAxisEllipse (s * (1 + δ)) (s * (1 - δ)) := by
  ext z
  simp only [Set.mem_smul_set, Complex.real_smul, mem_openEllipse, mem_openAxisEllipse]
  constructor
  · rintro ⟨w, hw, rfl⟩
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, add_zero]
    rwa [show (s * w.re) ^ 2 / (s * (1 + δ)) ^ 2 + (s * w.im) ^ 2 / (s * (1 - δ)) ^ 2 =
        w.re ^ 2 / (1 + δ) ^ 2 + w.im ^ 2 / (1 - δ) ^ 2 by field_simp [hs.ne']]
  · intro hz
    refine ⟨((s⁻¹ : ℝ) : ℂ) * z, ?_, ?_⟩
    · simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        sub_zero, add_zero]
      rwa [show (s⁻¹ * z.re) ^ 2 / (1 + δ) ^ 2 + (s⁻¹ * z.im) ^ 2 / (1 - δ) ^ 2 =
          z.re ^ 2 / (s * (1 + δ)) ^ 2 + z.im ^ 2 / (s * (1 - δ)) ^ 2 by field_simp [hs.ne']]
    · rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hs.ne', Complex.ofReal_one, one_mul]

/-- For `0 ≤ δ` and `δ < 1`, `Complex.openEllipse δ` has uniform enclosing discs. -/
public theorem hasUniformEnclosingDiscs_openEllipse {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    HasUniformEnclosingDiscs (openEllipse δ) := by
  rw [openEllipse_eq_openAxisEllipse]
  exact hasUniformEnclosingDiscs_openEllipse_axis (by linarith) (by linarith)

/-- For `0 < s`, `0 ≤ δ`, and `δ < 1`, `s • Complex.openEllipse δ` has uniform enclosing discs. -/
public theorem hasUniformEnclosingDiscs_smul_openEllipse {s δ : ℝ} (hs : 0 < s) (hδ0 : 0 ≤ δ)
    (hδ1 : δ < 1) :
    HasUniformEnclosingDiscs (s • openEllipse δ) := by
  rw [smul_openEllipse_eq_openAxisEllipse hs]
  exact hasUniformEnclosingDiscs_openEllipse_axis
    (mul_pos hs (by linarith)) (mul_pos hs (by linarith))

end OpenAxisEllipse

end Complex

namespace ContinuousLinearMap

open Complex Metric Set

/-- **Finite-disc operator approximation for scaled open ellipses**: if `0 < s`, `0 ≤ δ < 1`,
`0 < ε`, and `T : H →L[ℂ] H` satisfies `closure T.numericalRange ⊆ s • Complex.openEllipse δ`,
then there exist finitely many open discs `Metric.ball (c j) (r j)` (`m > 0`) bracketing
`s • Complex.openEllipse δ ⊆ ⋂ j, Metric.ball (c j) (r j)` and
`⋂ j, Metric.ball (c j) (r j) ⊆ Metric.thickening ε (s • Complex.openEllipse δ)`,
and satisfying `‖T - c j • 1‖ < r j`. -/
public theorem exists_finset_disc_cover_smul_openEllipse
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →L[ℂ] H) {s δ ε : ℝ} (hs : 0 < s) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hε : 0 < ε)
    (hnum : closure T.numericalRange ⊆ s • Complex.openEllipse δ) :
    ∃ (m : ℕ) (_ : 0 < m) (c : Fin m → ℂ) (r : Fin m → ℝ),
      (∀ j, 0 < r j) ∧
      (s • Complex.openEllipse δ ⊆ ⋂ j, Metric.ball (c j) (r j)) ∧
      (⋂ j, Metric.ball (c j) (r j) ⊆ Metric.thickening ε (s • Complex.openEllipse δ)) ∧
      (∀ j, ‖T - c j • (1 : H →L[ℂ] H)‖ < r j) :=
  T.exists_finset_disc_cover_of_closure_numericalRange_subset
    (Complex.hasUniformEnclosingDiscs_smul_openEllipse hs hδ0 hδ1) hε hnum

/-! ### Concrete Witnesses -/

/-- Non-vacuity witness on `EuclideanSpace ℂ (Fin 2)`: the non-normal Jordan shift
`jordanShiftFinTwo` has
`closure jordanShiftFinTwo.numericalRange ⊆ (1 : ℝ) • Complex.openEllipse (1 / 4)`,
admitting a finite-disc approximation for every `ε > 0`. -/
public theorem exists_jordanShiftFinTwo_disc_cover_openEllipse {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (_ : 0 < m) (c : Fin m → ℂ) (r : Fin m → ℝ),
      (∀ j, 0 < r j) ∧
      ((1 : ℝ) • Complex.openEllipse (1 / 4) ⊆ ⋂ j, Metric.ball (c j) (r j)) ∧
      (⋂ j, Metric.ball (c j) (r j) ⊆
        Metric.thickening ε ((1 : ℝ) • Complex.openEllipse (1 / 4))) ∧
      (∀ j, ‖jordanShiftFinTwo - c j •
        (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))‖ < r j) ∧
      (spectrum ℂ jordanShiftFinTwo ⊆ ⋂ j, Metric.ball (c j) (r j)) := by
  have hcl : closure jordanShiftFinTwo.numericalRange ⊆ (1 : ℝ) • Complex.openEllipse (1 / 4) := by
    rw [one_smul]
    intro z hz
    have hz_ball : z ∈ Metric.closedBall (0 : ℂ) (1 / 2) := by
      refine closure_minimal (fun w hw ↦ ?_) Metric.isClosed_closedBall hz
      rw [Metric.mem_closedBall, dist_zero_right]
      have hle := le_csSup jordanShiftFinTwo.bddAbove_norm_image_numericalRange ⟨w, hw, rfl⟩
      rwa [← numericalRadius_def, numericalRadius_jordanShiftFinTwo] at hle
    rw [Metric.mem_closedBall, dist_zero_right] at hz_ball
    rw [Complex.mem_openEllipse]
    have hre_abs : |z.re| ≤ 1 / 2 := (Complex.abs_re_le_norm z).trans hz_ball
    have him_abs : |z.im| ≤ 1 / 2 := (Complex.abs_im_le_norm z).trans hz_ball
    have hre2 : z.re ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
      rw [← sq_abs z.re]; exact pow_le_pow_left₀ (abs_nonneg z.re) hre_abs 2
    have him2 : z.im ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
      rw [← sq_abs z.im]; exact pow_le_pow_left₀ (abs_nonneg z.im) him_abs 2
    have h1 : z.re ^ 2 / (1 + (1 / 4 : ℝ)) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 / (5 / 4 : ℝ) ^ 2 := by
      gcongr; norm_num
    have h2 : z.im ^ 2 / (1 - (1 / 4 : ℝ)) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 / (3 / 4 : ℝ) ^ 2 := by
      gcongr; norm_num
    linarith
  obtain ⟨m, hm, c, r, hr, hsub, hthick, hnorm, hspec⟩ :=
    jordanShiftFinTwo.exists_finset_disc_cover_and_spectrum_subset
      (Complex.hasUniformEnclosingDiscs_smul_openEllipse one_pos (by norm_num) (by norm_num)) hε hcl
  exact ⟨m, hm, c, r, hr, hsub, hthick, hnorm, hspec⟩

end ContinuousLinearMap

namespace Complex

open Metric Set

/-- Separation witness: the open unit square `{z : ℂ | |z.re| < 1 ∧ |z.im| < 1}` is open,
bounded, and convex over `ℝ`, yet fails `Complex.HasUniformEnclosingDiscs`. -/
public theorem not_hasUniformEnclosingDiscs_openUnitSquare :
    ¬ HasUniformEnclosingDiscs {z : ℂ | |z.re| < 1 ∧ |z.im| < 1} := by
  set Q : Set ℂ := {z : ℂ | |z.re| < 1 ∧ |z.im| < 1}
  intro ⟨_, _, _, R₀, hR₀_pos, hdisc⟩
  have h1_front : (1 : ℂ) ∈ frontier Q := by
    refine ⟨mem_closure_iff_nhds.mpr fun U hU ↦ ?_, fun hmem ↦ ?_⟩
    · obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hU
      set t : ℝ := min (1 / 2) (δ / 2)
      have ht_pos : 0 < t := lt_min (by norm_num) (by positivity)
      refine ⟨((1 - t : ℝ) : ℂ), hball ?_, ?_⟩
      · rw [Metric.mem_ball, dist_eq_norm, show ((1 - t : ℝ) : ℂ) - 1 = ((-t : ℝ) : ℂ) by simp,
          Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos ht_pos]
        linarith [min_le_right (1 / 2 : ℝ) (δ / 2)]
      · rw [mem_ofPred_eq, Complex.ofReal_re, Complex.ofReal_im, abs_zero]
        refine ⟨abs_lt.mpr ⟨by linarith [min_le_left (1 / 2 : ℝ) (δ / 2)], by linarith⟩,
          zero_lt_one⟩
    · have h1 := interior_subset hmem
      simp [Q] at h1
  obtain ⟨u, hu_norm, hu_half, hu_ball⟩ := hdisc (1 : ℂ) h1_front
  have hu_im : u.im = 0 := by
    by_contra him0
    set t : ℝ := min (1 / 2) (|u.im| / 4)
    have ht_pos : 0 < t := lt_min (by norm_num) (by positivity)
    have ht_lt : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
    have hre_abs : |u.re| ≤ 1 := by simpa [hu_norm] using Complex.abs_re_le_norm u
    have htre : |t * u.re| ≤ |u.im| / 4 := by
      rw [abs_mul, abs_of_pos ht_pos]
      calc t * |u.re| ≤ t * 1 := mul_le_mul_of_nonneg_left hre_abs ht_pos.le
        _ = t := mul_one t
        _ ≤ |u.im| / 4 := min_le_right _ _
    have htre_bound := abs_le.mp htre
    have hz_mem : ∀ y : ℝ, |y| < 1 → ((1 - t : ℝ) : ℂ) + (y : ℂ) * I ∈ Q := fun y hy ↦ by
      rw [mem_ofPred_eq]
      simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero,
        zero_add, add_zero]
      exact ⟨abs_lt.mpr ⟨by linarith, by linarith⟩, hy⟩
    have hre_val : ∀ y : ℝ, (star u * (((1 - t : ℝ) : ℂ) + (y : ℂ) * I - 1)).re =
        -(t * u.re) + y * u.im := fun y ↦ by
      simp; ring
    rcases lt_or_gt_of_ne him0 with him_neg | him_pos
    · have hp := hu_half _ (hz_mem (-(1 / 2)) (by norm_num))
      rw [hre_val] at hp
      rw [abs_of_neg him_neg] at htre_bound
      linarith
    · have hp := hu_half _ (hz_mem (1 / 2) (by norm_num))
      rw [hre_val] at hp
      rw [abs_of_pos him_pos] at htre_bound
      linarith
  have hu_re_pos : 0 < u.re := by
    have h0 : (0 : ℂ) ∈ Q := by simp [Q]
    have hp0 := hu_half 0 h0
    have hre0 : (star u * ((0 : ℂ) - 1)).re = -u.re := by
      simp
    linarith
  have hu_eq : u = 1 := by
    have hsq : u.re ^ 2 = 1 := by
      have hns := Complex.normSq_eq_norm_sq u
      rw [hu_norm, one_pow, Complex.normSq_apply, hu_im, mul_zero, add_zero, ← sq] at hns
      exact hns
    apply Complex.ext
    · simp only [Complex.one_re]; nlinarith
    · exact hu_im
  set t : ℝ := min (1 / 2) (1 / (16 * R₀ + 1))
  have ht_pos : 0 < t := lt_min (by norm_num) (by positivity)
  have ht_lt : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
  set z : ℂ := ((1 - t : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) * I
  have hz_mem : z ∈ Q := by
    rw [mem_ofPred_eq]
    simp only [z, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero,
      zero_add, add_zero]
    exact ⟨abs_lt.mpr ⟨by linarith, by linarith⟩, by norm_num⟩
  have hz_ball := hu_ball hz_mem
  rw [hu_eq, mul_one, Metric.mem_ball, dist_eq_norm] at hz_ball
  have hsq_lt : ‖z - (1 - (R₀ : ℂ))‖ ^ 2 < R₀ ^ 2 :=
    pow_lt_pow_left₀ hz_ball (norm_nonneg _) two_ne_zero
  have hsq_eq : ‖z - (1 - (R₀ : ℂ))‖ ^ 2 = (R₀ - t) ^ 2 + (1 / 2 : ℝ) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [z, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.one_re,
      Complex.one_im]
    ring
  have htR : 2 * R₀ * t ≤ 1 / 8 := by
    have ht_le : t ≤ 1 / (16 * R₀ + 1) := min_le_right _ _
    have hmul : 2 * R₀ * t ≤ 2 * R₀ * (1 / (16 * R₀ + 1)) :=
      mul_le_mul_of_nonneg_left ht_le (by positivity)
    rw [mul_one_div] at hmul
    have hdiv : 2 * R₀ / (16 * R₀ + 1) ≤ 1 / 8 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    exact hmul.trans hdiv
  rw [hsq_eq] at hsq_lt
  nlinarith [sq_nonneg t]

end Complex
