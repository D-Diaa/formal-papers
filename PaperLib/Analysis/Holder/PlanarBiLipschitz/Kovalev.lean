module

public import PaperLib.Meta.Megatheorem
public import PaperLib.Analysis.PlanarBiLipschitz.DiskToSquare
public import PaperLib.Analysis.PlanarBiLipschitz.LineSeparation

import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain

/-!
# Kovalev's Planar Bi-Lipschitz Extension Pillars and Standard Corollaries

This module declares Kovalev's two proved planar bi-Lipschitz extension pillars on
`EuclideanSpace ℝ (Fin 2)` together with isometric and vertical-shear base cases,
hypothesis-sharpness counterexamples, and reflection infrastructure under standard Lean axioms, and
the standard `@[megatheorem_corollary]` consequences for disks, the unit square `[0, 1]²`,
bi-Lipschitz quadrilateral images `T([0, 1]²)`, and component-preserving straightening of planar
bi-Lipschitz curves:

1. **Base cases, sharpness counterexamples, and reflection infrastructure under standard Lean
   axioms**:
   - `PaperLib.EuclideanSpace.exists_isometry_circle_extension`: every distance-preserving map on
     the unit circle `sphere 0 1` extends to a global isometric bijection of `ℝ²` (`L = 1` base case
     of Kovalev's circle-to-disk theorem).
   - `PaperLib.EuclideanSpace.exists_isometry_line_extension`,
     `PaperLib.EuclideanSpace.verticalShear`,
     `PaperLib.EuclideanSpace.symmBiLipschitzWith_verticalShear`: isometric line and vertical-shear
     Lipschitz graph extensions to `ℝ²` (`L = 1` and graph base cases of Kovalev's line theorem).
   - `PaperLib.EuclideanSpace.kovalev_disconnected_domain_counterexample`,
     `PaperLib.EuclideanSpace.kovalev_lipschitz_only_counterexample`: topological
     disconnected-domain and antilipschitz-omission sharpness counterexamples on the closed unit
     disk.
   - `PaperLib.EuclideanSpace.planarLowerHalfPlane`,
     `PaperLib.EuclideanSpace.planarUpperHalfPlane`: the connected
     open half-plane partition of `ℝ² \ (ℝ × {0})`.
2. **Canonical proved megatheorem pillars**:
   - `PaperLib.EuclideanSpace.exists_kovalev_circle_extension` (Kovalev 2019, *Bull. Lond. Math.
     Soc.* 51(4), 622–632, Theorem 1.1): linear `(2 * 10 ^ 14 * L)`-bi-Lipschitz extension from
     `sphere 0 1` to `closedBall 0 1`.
   - `PaperLib.EuclideanSpace.exists_kovalev_line_extension` (Kovalev 2012, *Conform. Geom. Dyn.*
     16(7), 124–131, Theorem 1.2): global `(2000 * L)`-bi-Lipschitz extension from `ℝ`
     (`t ↦ !₂[t, 0]`) to `ℝ²`.
3. **Standard `@[megatheorem_corollary]` consequences**:
   - `PaperLib.EuclideanSpace.exists_kovalev_disk_extension`: arbitrary Euclidean circles
     `sphere c r` to closed disks `closedBall c r`.
   - `PaperLib.EuclideanSpace.exists_kovalev_unitSquare_extension_sharp`,
     `PaperLib.EuclideanSpace.exists_kovalev_unitSquare_extension_five`,
     `PaperLib.EuclideanSpace.exists_kovalev_unitSquare_extension`: extensions from
     `frontier unitSquare` to `unitSquare` with sharp constant
     `2 * 10 ^ 14 * (2 * (1 + √2)) ^ 2 * L` and rounded linear constants `5 * 10 ^ 15 * L` and
     `2 * 10 ^ 16 * L`.
   - `PaperLib.EuclideanSpace.exists_kovalev_deformedSquare_extension_five`,
     `PaperLib.EuclideanSpace.exists_kovalev_deformedSquare_extension`: extensions on deformed
     bi-Lipschitz quadrilaterals `T '' unitSquare` with constants `5 * 10 ^ 15 * K ^ 2 * L` and
     `2 * 10 ^ 16 * K ^ 2 * L`.
   - `PaperLib.EuclideanSpace.exists_kovalev_straightening`: global `(2000 * L)`-bi-Lipschitz
     straightening homeomorphism `Φ : ℝ² ≃ₜ ℝ²` satisfying `Φ (ξ t) = !₂[t, 0]`,
     `Φ '' W_minus = planarLowerHalfPlane`, and `Φ '' W_plus = planarUpperHalfPlane`.

## Main declarations

- `PaperLib.EuclideanSpace.exists_isometry_circle_extension`
- `PaperLib.EuclideanSpace.exists_isometry_line_extension`,
  `PaperLib.EuclideanSpace.verticalShear`,
  `PaperLib.EuclideanSpace.symmBiLipschitzWith_verticalShear`
- `PaperLib.EuclideanSpace.kovalev_disconnected_domain_counterexample`,
  `PaperLib.EuclideanSpace.kovalev_lipschitz_only_counterexample`
- `PaperLib.EuclideanSpace.planarLowerHalfPlane`,
  `PaperLib.EuclideanSpace.planarUpperHalfPlane`,
  `PaperLib.EuclideanSpace.planarLowerHalfPlane_union_planarUpperHalfPlane`
- `PaperLib.EuclideanSpace.exists_kovalev_circle_extension` (`megatheorem`)
- `PaperLib.EuclideanSpace.exists_kovalev_line_extension` (`megatheorem`)
- `PaperLib.EuclideanSpace.exists_kovalev_disk_extension` (`@[megatheorem_corollary]`)
- `PaperLib.EuclideanSpace.exists_kovalev_unitSquare_extension_sharp`,
  `PaperLib.EuclideanSpace.exists_kovalev_unitSquare_extension_five`,
  `PaperLib.EuclideanSpace.exists_kovalev_unitSquare_extension` (`@[megatheorem_corollary]`)
- `PaperLib.EuclideanSpace.exists_kovalev_deformedSquare_extension_five`,
  `PaperLib.EuclideanSpace.exists_kovalev_deformedSquare_extension` (`@[megatheorem_corollary]`)
- `PaperLib.EuclideanSpace.exists_kovalev_straightening` (`@[megatheorem_corollary]`)
-/

public section

open Filter Function Metric Set Topology EuclideanSpace

namespace PaperLib.EuclideanSpace

/-! ### 1. Isometric Circle Base Case and Horizontal-Axis Reflection -/

section PureZFCInfrastructure

private lemma norm_sq_eq_coords (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

/-- **Isometric circle-to-disk extension** (`prop:pbl-kovalev-isometry-circle`): under standard
Lean axioms, every map `f : ℝ² → ℝ²` preserving pairwise distances on `sphere 0 1` extends to a
global isometric bijection `F : ℝ² → ℝ²` (in particular symmetrically `1`-bi-Lipschitz on
`closedBall 0 1`) agreeing with `f` on `sphere 0 1`. -/
theorem exists_isometry_circle_extension
    {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hf : ∀ x ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      ∀ y ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, dist (f x) (f y) = dist x y) :
    ∃ F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
      Bijective F ∧ Isometry F ∧ SymmBiLipschitzOnWith 1 F (closedBall 0 1) ∧
      EqOn F f (sphere 0 1) := by
  let p₁ : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  let q₁ : EuclideanSpace ℝ (Fin 2) := !₂[-1, 0]
  let p₂ : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
  have hp₁ : p₁ ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [p₁]
  have hq₁ : q₁ ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [q₁]
  have hp₂ : p₂ ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [p₂]
  let m : EuclideanSpace ℝ (Fin 2) := (1 / 2 : ℝ) • (f p₁ + f q₁)
  let e₁ : EuclideanSpace ℝ (Fin 2) := f p₁ - m
  let e₂ : EuclideanSpace ℝ (Fin 2) := f p₂ - m
  have he₁_eq : e₁ = (1 / 2 : ℝ) • (f p₁ - f q₁) := by simp only [e₁, m]; module
  have he₁_sq : e₁ 0 ^ 2 + e₁ 1 ^ 2 = 1 := by
    have hdist := hf p₁ hp₁ q₁ hq₁
    rw [dist_eq_norm, dist_eq_norm] at hdist
    have hpq_sq : ‖p₁ - q₁‖ ^ 2 = 4 := by
      rw [norm_sq_eq_coords]; simp [p₁, q₁]; norm_num
    have hfpq_sq : (f p₁ 0 - f q₁ 0) ^ 2 + (f p₁ 1 - f q₁ 1) ^ 2 = 4 := by
      have h1 : ‖f p₁ - f q₁‖ ^ 2 = 4 := by rw [hdist, hpq_sq]
      simpa [norm_sq_eq_coords] using h1
    have hc0 : e₁ 0 = (1 / 2 : ℝ) * (f p₁ 0 - f q₁ 0) := by simp [he₁_eq]
    have hc1 : e₁ 1 = (1 / 2 : ℝ) * (f p₁ 1 - f q₁ 1) := by simp [he₁_eq]
    rw [hc0, hc1]
    linear_combination (1 / 4 : ℝ) * hfpq_sq
  have hpolar : ∀ x ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      ((f x - m) 0 ^ 2 + (f x - m) 1 ^ 2 = 1) ∧
      ((f x - m) 0 * e₁ 0 + (f x - m) 1 * e₁ 1 = x 0) := by
    intro x hx
    have hx_sq : x 0 ^ 2 + x 1 ^ 2 = 1 := by
      have h1 : ‖x‖ ^ 2 = 1 := by
        rw [mem_sphere_zero_iff_norm.mp hx, one_pow]
      simpa [norm_sq_eq_coords] using h1
    have hd_p₁ : ((f x - m) 0 - e₁ 0) ^ 2 + ((f x - m) 1 - e₁ 1) ^ 2 = 2 - 2 * x 0 := by
      have hsub : f x - f p₁ = (f x - m) - e₁ := by simp only [e₁]; abel
      have hd := hf x hx p₁ hp₁
      rw [dist_eq_norm, dist_eq_norm, hsub] at hd
      have hsq : ‖(f x - m) - e₁‖ ^ 2 = ‖x - p₁‖ ^ 2 := by rw [hd]
      rw [norm_sq_eq_coords, norm_sq_eq_coords] at hsq
      simp only [PiLp.sub_apply, p₁, Matrix.cons_val_zero, Matrix.cons_val_one] at hsq ⊢
      linear_combination hsq + hx_sq
    have hd_q₁ : ((f x - m) 0 + e₁ 0) ^ 2 + ((f x - m) 1 + e₁ 1) ^ 2 = 2 + 2 * x 0 := by
      have hsub : f x - f q₁ = (f x - m) + e₁ := by
        simp only [m, he₁_eq]
        module
      have hd := hf x hx q₁ hq₁
      rw [dist_eq_norm, dist_eq_norm, hsub] at hd
      have hsq : ‖(f x - m) + e₁‖ ^ 2 = ‖x - q₁‖ ^ 2 := by rw [hd]
      rw [norm_sq_eq_coords, norm_sq_eq_coords] at hsq
      simp only [PiLp.add_apply, PiLp.sub_apply, q₁, Matrix.cons_val_zero,
        Matrix.cons_val_one] at hsq ⊢
      linear_combination hsq + hx_sq
    exact ⟨by linear_combination (1 / 2 : ℝ) * hd_p₁ + (1 / 2 : ℝ) * hd_q₁ - he₁_sq,
      by linear_combination (1 / 4 : ℝ) * hd_q₁ - (1 / 4 : ℝ) * hd_p₁⟩
  obtain ⟨he₂_sq, he₁₂_ortho⟩ := hpolar p₂ hp₂
  have hp₂0 : p₂ 0 = 0 := by simp [p₂]
  rw [hp₂0] at he₁₂_ortho
  have hf_on_sph : ∀ x ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      f x = m + x 0 • e₁ + x 1 • e₂ := by
    intro x hx
    obtain ⟨hw_sq, hw_e₁⟩ := hpolar x hx
    have hx_sq : x 0 ^ 2 + x 1 ^ 2 = 1 := by
      have h1 : ‖x‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.mp hx, one_pow]
      simpa [norm_sq_eq_coords] using h1
    have hw_e₂ : (f x - m) 0 * e₂ 0 + (f x - m) 1 * e₂ 1 = x 1 := by
      have hsub : f x - f p₂ = (f x - m) - e₂ := by simp only [e₂]; abel
      have hd := hf x hx p₂ hp₂
      rw [dist_eq_norm, dist_eq_norm, hsub] at hd
      have hsq : ‖(f x - m) - e₂‖ ^ 2 = ‖x - p₂‖ ^ 2 := by rw [hd]
      rw [norm_sq_eq_coords, norm_sq_eq_coords] at hsq
      simp only [PiLp.sub_apply, p₂, Matrix.cons_val_zero, Matrix.cons_val_one] at hsq hw_sq ⊢
      linear_combination -(1 / 2 : ℝ) * hsq + (1 / 2 : ℝ) * hw_sq +
        (1 / 2 : ℝ) * he₂_sq - (1 / 2 : ℝ) * hx_sq
    have hdiff_zero :
        ((f x - m) 0 - x 0 * e₁ 0 - x 1 * e₂ 0) ^ 2 +
          ((f x - m) 1 - x 0 * e₁ 1 - x 1 * e₂ 1) ^ 2 = 0 := by
      linear_combination hw_sq - 2 * x 0 * hw_e₁ - 2 * x 1 * hw_e₂ +
        x 0 ^ 2 * he₁_sq + x 1 ^ 2 * he₂_sq + 2 * x 0 * x 1 * he₁₂_ortho - hx_sq
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      simp only [PiLp.sub_apply] at hdiff_zero
      nlinarith [sq_nonneg (f x 0 - m 0 - x 0 * e₁ 0 - x 1 * e₂ 0),
        sq_nonneg (f x 1 - m 1 - x 0 * e₁ 1 - x 1 * e₂ 1)]
    · simp only [Fin.mk_one, Fin.isValue, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      simp only [PiLp.sub_apply] at hdiff_zero
      nlinarith [sq_nonneg (f x 0 - m 0 - x 0 * e₁ 0 - x 1 * e₂ 0),
        sq_nonneg (f x 1 - m 1 - x 0 * e₁ 1 - x 1 * e₂ 1)]
  let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun z ↦ m + z 0 • e₁ + z 1 • e₂
  have hF_iso : Isometry F := by
    refine Isometry.of_dist_eq fun u v ↦ ?_
    rw [dist_eq_norm, dist_eq_norm]
    have hsq : ‖F u - F v‖ ^ 2 = ‖u - v‖ ^ 2 := by
      rw [norm_sq_eq_coords, norm_sq_eq_coords]
      simp only [F, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      linear_combination (u 0 - v 0) ^ 2 * he₁_sq + (u 1 - v 1) ^ 2 * he₂_sq +
        2 * (u 0 - v 0) * (u 1 - v 1) * he₁₂_ortho
    exact sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp hsq
  have hF_bi : SymmBiLipschitzWith 1 F := hF_iso.symmBiLipschitzWith
  exact ⟨F, ⟨hF_bi.injective, hF_bi.surjective_of_finiteDimensional⟩, hF_iso,
    hF_iso.symmBiLipschitzOnWith (closedBall 0 1), fun x hx ↦ (hf_on_sph x hx).symm⟩

private def planarReflectY (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[x 0, -x 1]

@[simp]
private lemma planarReflectY_apply_zero (x : EuclideanSpace ℝ (Fin 2)) :
    planarReflectY x 0 = x 0 :=
  rfl

@[simp]
private lemma planarReflectY_apply_one (x : EuclideanSpace ℝ (Fin 2)) :
    planarReflectY x 1 = -x 1 :=
  rfl

@[simp]
private lemma planarReflectY_planarReflectY (x : EuclideanSpace ℝ (Fin 2)) :
    planarReflectY (planarReflectY x) = x := by
  ext i
  fin_cases i <;> simp

@[simp]
private lemma planarReflectY_line (t : ℝ) :
    planarReflectY !₂[t, (0 : ℝ)] = !₂[t, 0] := by
  ext i
  fin_cases i <;> simp

private lemma isometry_planarReflectY : Isometry planarReflectY := by
  refine Isometry.of_dist_eq fun x y ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]
  have hsq : ‖planarReflectY x - planarReflectY y‖ ^ 2 = ‖x - y‖ ^ 2 := by
    rw [norm_sq_eq_coords, norm_sq_eq_coords]
    simp only [PiLp.sub_apply, planarReflectY_apply_zero, planarReflectY_apply_one]
    ring
  exact sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp hsq

private noncomputable def planarReflectYHomeomorph :
    EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2) where
  toFun := planarReflectY
  invFun := planarReflectY
  left_inv := planarReflectY_planarReflectY
  right_inv := planarReflectY_planarReflectY
  continuous_toFun := isometry_planarReflectY.continuous
  continuous_invFun := isometry_planarReflectY.continuous

/-- The open lower half-plane `{p ∈ ℝ² | p 1 < 0}` (`ℝ × (-∞, 0)`). -/
@[expose] def planarLowerHalfPlane : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | p 1 < 0}

/-- The open upper half-plane `{p ∈ ℝ² | 0 < p 1}` (`ℝ × (0, ∞)`). -/
@[expose] def planarUpperHalfPlane : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | 0 < p 1}

theorem planarLowerHalfPlane_def :
    planarLowerHalfPlane = {p : EuclideanSpace ℝ (Fin 2) | p 1 < 0} :=
  rfl

theorem planarUpperHalfPlane_def :
    planarUpperHalfPlane = {p : EuclideanSpace ℝ (Fin 2) | 0 < p 1} :=
  rfl

@[simp, grind =]
theorem mem_planarLowerHalfPlane_iff {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ planarLowerHalfPlane ↔ p 1 < 0 :=
  Iff.rfl

@[simp, grind =]
theorem mem_planarUpperHalfPlane_iff {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ planarUpperHalfPlane ↔ 0 < p 1 :=
  Iff.rfl

theorem isOpen_planarLowerHalfPlane : IsOpen planarLowerHalfPlane :=
  isOpen_Iio.preimage (PiLp.continuous_apply 2 _ 1)

theorem isOpen_planarUpperHalfPlane : IsOpen planarUpperHalfPlane :=
  isOpen_Ioi.preimage (PiLp.continuous_apply 2 _ 1)

theorem nonempty_planarLowerHalfPlane : planarLowerHalfPlane.Nonempty :=
  ⟨!₂[0, -1], by simp⟩

theorem nonempty_planarUpperHalfPlane : planarUpperHalfPlane.Nonempty :=
  ⟨!₂[0, 1], by simp⟩

theorem convex_planarLowerHalfPlane : Convex ℝ planarLowerHalfPlane := by
  intro x hx y hy a b ha hb hab
  simp only [mem_planarLowerHalfPlane_iff, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
  rcases eq_or_lt_of_le ha with rfl | ha'
  · simp only [zero_mul, zero_add] at hab ⊢
    subst hab
    simpa using hy
  · have hax : a * x 1 < 0 := mul_neg_of_pos_of_neg ha' hx
    have hby : b * y 1 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hb hy.le
    linarith

theorem convex_planarUpperHalfPlane : Convex ℝ planarUpperHalfPlane := by
  intro x hx y hy a b ha hb hab
  simp only [mem_planarUpperHalfPlane_iff, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
  rcases eq_or_lt_of_le ha with rfl | ha'
  · simp only [zero_mul, zero_add] at hab ⊢
    subst hab
    simpa using hy
  · have hax : 0 < a * x 1 := mul_pos ha' hx
    have hby : 0 ≤ b * y 1 := mul_nonneg hb hy.le
    linarith

theorem isConnected_planarLowerHalfPlane : IsConnected planarLowerHalfPlane :=
  ⟨nonempty_planarLowerHalfPlane, convex_planarLowerHalfPlane.isPreconnected⟩

theorem isConnected_planarUpperHalfPlane : IsConnected planarUpperHalfPlane :=
  ⟨nonempty_planarUpperHalfPlane, convex_planarUpperHalfPlane.isPreconnected⟩

theorem disjoint_planarLowerHalfPlane_planarUpperHalfPlane :
    Disjoint planarLowerHalfPlane planarUpperHalfPlane :=
  disjoint_left.mpr fun _ h1 h2 ↦ by
    rw [mem_planarLowerHalfPlane_iff] at h1
    rw [mem_planarUpperHalfPlane_iff] at h2
    exact lt_asymm h1 h2

/-- The complement in `ℝ²` of the horizontal axis `range (fun t : ℝ ↦ !₂[t, 0])` is the disjoint
union `planarLowerHalfPlane ∪ planarUpperHalfPlane`. -/
theorem planarLowerHalfPlane_union_planarUpperHalfPlane :
    planarLowerHalfPlane ∪ planarUpperHalfPlane =
      (range (fun t : ℝ ↦ (!₂[t, (0 : ℝ)] : EuclideanSpace ℝ (Fin 2))))ᶜ := by
  ext p
  simp only [mem_union, mem_planarLowerHalfPlane_iff, mem_planarUpperHalfPlane_iff, mem_compl_iff,
    mem_range]
  constructor
  · rintro (hneg | hpos) ⟨t, rfl⟩
    · simp at hneg
    · simp at hpos
  · intro hne
    have hp1 : p 1 ≠ 0 := by
      intro hp0
      apply hne
      refine ⟨p 0, ?_⟩
      ext i
      fin_cases i <;> simp [hp0]
    exact lt_or_gt_of_ne hp1

@[simp]
private lemma image_planarReflectY_planarLowerHalfPlane :
    planarReflectY '' planarLowerHalfPlane = planarUpperHalfPlane := by
  ext p
  simp only [mem_image, mem_planarLowerHalfPlane_iff, mem_planarUpperHalfPlane_iff]
  refine ⟨?_, fun hp ↦ ⟨planarReflectY p, by simpa using hp, planarReflectY_planarReflectY p⟩⟩
  rintro ⟨q, hq, rfl⟩
  simpa using hq

@[simp]
private lemma image_planarReflectY_planarUpperHalfPlane :
    planarReflectY '' planarUpperHalfPlane = planarLowerHalfPlane := by
  ext p
  simp only [mem_image, mem_planarLowerHalfPlane_iff, mem_planarUpperHalfPlane_iff]
  refine ⟨?_, fun hp ↦ ⟨planarReflectY p, by simpa using hp, planarReflectY_planarReflectY p⟩⟩
  rintro ⟨q, hq, rfl⟩
  simpa using hq

private lemma symmBiLipschitzWith_of_leftInverse {E F : Type*} [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup F] {L : ℝ} (hL : 0 < L) {f : E → F} {g : F → E}
    (hleft : LeftInverse g f) (hf : ∀ x y : E, ‖f x - f y‖ ≤ L * ‖x - y‖)
    (hg : ∀ u v : F, ‖g u - g v‖ ≤ L * ‖u - v‖) :
    SymmBiLipschitzWith L f := by
  rw [symmBiLipschitzWith_iff_norm]
  refine ⟨hL, fun x y ↦ ⟨(inv_mul_le_iff₀ hL).mpr ?_, hf x y⟩⟩
  simpa only [hleft x, hleft y] using hg (f x) (f y)

private lemma norm_linComb_ortho_sq {e : EuclideanSpace ℝ (Fin 2)} (he : ‖e‖ = 1) (u v : ℝ) :
    ‖u • e + v • (!₂[-e 1, e 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = u ^ 2 + v ^ 2 := by
  have he_sq : e 0 ^ 2 + e 1 ^ 2 = 1 := by
    have h1 : ‖e‖ ^ 2 = 1 := by rw [he, one_pow]
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two] at h1
    simpa [Real.norm_eq_abs, sq_abs] using h1
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, Real.norm_eq_abs, sq_abs]
  linear_combination (u ^ 2 + v ^ 2) * he_sq

/-- **Isometric line extension to `ℝ²`** (`prop:pbl-kovalev-line-base-cases(i)`). Every isometric
map `ξ : ℝ → ℝ²` extends under standard Lean axioms to a global isometric (hence symmetrically
`1`-bi-Lipschitz) bijection `Δ : ℝ² → ℝ²` satisfying `Δ !₂[t, 0] = ξ t` for all `t : ℝ`. -/
theorem exists_isometry_line_extension {ξ : ℝ → EuclideanSpace ℝ (Fin 2)} (hξ : Isometry ξ) :
    ∃ Δ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
      Bijective Δ ∧ Isometry Δ ∧ SymmBiLipschitzWith 1 Δ ∧ ∀ t : ℝ, Δ !₂[t, 0] = ξ t := by
  let p₀ : EuclideanSpace ℝ (Fin 2) := ξ 0
  let e₁ : EuclideanSpace ℝ (Fin 2) := ξ 1 - ξ 0
  let e₂ : EuclideanSpace ℝ (Fin 2) := !₂[-e₁ 1, e₁ 0]
  have he₁_norm : ‖e₁‖ = 1 := by
    change ‖ξ 1 - ξ 0‖ = 1
    rw [← dist_eq_norm, hξ.dist_eq]
    simp
  have he₁_sq : e₁ 0 ^ 2 + e₁ 1 ^ 2 = 1 := by
    have h1 : ‖e₁‖ ^ 2 = 1 := by rw [he₁_norm, one_pow]
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two] at h1
    simpa [Real.norm_eq_abs, sq_abs] using h1
  have hξ_eq : ∀ t : ℝ, ξ t = p₀ + t • e₁ := by
    intro t
    have h_t0 : (ξ t 0 - p₀ 0) ^ 2 + (ξ t 1 - p₀ 1) ^ 2 = t ^ 2 := by
      have hsq : ‖ξ t - p₀‖ ^ 2 = t ^ 2 := by
        change ‖ξ t - ξ 0‖ ^ 2 = t ^ 2
        rw [← dist_eq_norm, hξ.dist_eq, Real.dist_eq, sub_zero, sq_abs]
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two] at hsq
      simpa [Real.norm_eq_abs, sq_abs] using hsq
    have h_t1 : (ξ t 0 - p₀ 0 - e₁ 0) ^ 2 + (ξ t 1 - p₀ 1 - e₁ 1) ^ 2 = (t - 1) ^ 2 := by
      have hsq : ‖ξ t - ξ 1‖ ^ 2 = (t - 1) ^ 2 := by
        rw [← dist_eq_norm, hξ.dist_eq, Real.dist_eq, sq_abs]
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two] at hsq
      have hc0 : (ξ t - ξ 1) 0 = ξ t 0 - p₀ 0 - e₁ 0 := by simp [p₀, e₁]
      have hc1 : (ξ t - ξ 1) 1 = ξ t 1 - p₀ 1 - e₁ 1 := by simp [p₀, e₁]
      simpa [hc0, hc1, Real.norm_eq_abs, sq_abs] using hsq
    have hzero : (ξ t 0 - p₀ 0 - t * e₁ 0) ^ 2 + (ξ t 1 - p₀ 1 - t * e₁ 1) ^ 2 = 0 := by
      linear_combination (1 - t) * h_t0 + t * h_t1 + (t ^ 2 - t) * he₁_sq
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      nlinarith [sq_nonneg (ξ t 0 - p₀ 0 - t * e₁ 0), sq_nonneg (ξ t 1 - p₀ 1 - t * e₁ 1)]
    · simp only [Fin.mk_one, Fin.isValue, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      nlinarith [sq_nonneg (ξ t 0 - p₀ 0 - t * e₁ 0), sq_nonneg (ξ t 1 - p₀ 1 - t * e₁ 1)]
  let Δ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun x ↦ p₀ + x 0 • e₁ + x 1 • e₂
  have hΔ_iso : Isometry Δ := by
    refine Isometry.of_dist_eq fun x y ↦ ?_
    rw [dist_eq_norm, dist_eq_norm]
    have hsub : Δ x - Δ y = (x 0 - y 0) • e₁ + (x 1 - y 1) • e₂ := by simp only [Δ]; module
    have hsq : ‖Δ x - Δ y‖ ^ 2 = ‖x - y‖ ^ 2 := by
      rw [hsub, norm_linComb_ortho_sq he₁_norm, EuclideanSpace.norm_eq,
        Real.sq_sqrt (by positivity), Fin.sum_univ_two]
      simp [Real.norm_eq_abs, sq_abs]
    exact sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp hsq
  have hΔ_biLip : SymmBiLipschitzWith 1 Δ := hΔ_iso.symmBiLipschitzWith
  exact ⟨Δ, ⟨hΔ_biLip.injective, hΔ_biLip.surjective_of_finiteDimensional⟩, hΔ_iso, hΔ_biLip,
    fun t ↦ by simp [Δ, hξ_eq t]⟩

/-- Vertical shear `(x₀, x₁) ↦ (x₀, x₁ + g x₀)` on `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] noncomputable def verticalShear (g : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  !₂[x 0, x 1 + g (x 0)]

/-- Definitional unfolding of `PaperLib.EuclideanSpace.verticalShear`. -/
theorem verticalShear_def (g : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    verticalShear g x = !₂[x 0, x 1 + g (x 0)] :=
  rfl

/-- Coordinate `0` of `verticalShear g x`. -/
@[simp, grind =]
theorem verticalShear_apply_zero (g : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    verticalShear g x 0 = x 0 :=
  rfl

/-- Coordinate `1` of `verticalShear g x`. -/
@[simp, grind =]
theorem verticalShear_apply_one (g : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    verticalShear g x 1 = x 1 + g (x 0) :=
  rfl

/-- `verticalShear (-g)` is the two-sided inverse of `verticalShear g`. -/
@[simp]
theorem verticalShear_neg_apply (g : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    verticalShear (-g) (verticalShear g x) = x := by
  ext i
  fin_cases i <;> simp

/-- `verticalShear g` maps the horizontal axis point `!₂[t, 0]` to the graph point `!₂[t, g t]`. -/
@[simp]
theorem verticalShear_line (g : ℝ → ℝ) (t : ℝ) :
    verticalShear g !₂[t, 0] = !₂[t, g t] := by
  ext i
  fin_cases i <;> simp

private lemma norm_verticalShear_sub_le {K : ℝ} (hK : 0 ≤ K) {g : ℝ → ℝ}
    (hg : ∀ s t : ℝ, |g s - g t| ≤ K * |s - t|) (x y : EuclideanSpace ℝ (Fin 2)) :
    ‖verticalShear g x - verticalShear g y‖ ≤ (1 + K) * ‖x - y‖ := by
  have hdecomp : verticalShear g x - verticalShear g y =
      (x - y) + (!₂[0, g (x 0) - g (y 0)] : EuclideanSpace ℝ (Fin 2)) := by
    ext i
    fin_cases i
    · simp
    · simp only [Fin.mk_one, Fin.isValue, PiLp.sub_apply, verticalShear_apply_one, PiLp.add_apply,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      ring
  have hcoord : |x 0 - y 0| ≤ ‖x - y‖ := by
    have hsq : |x 0 - y 0| ^ 2 ≤ ‖x - y‖ ^ 2 := by
      rw [sq_abs, EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
      simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
      nlinarith [sq_nonneg (x 1 - y 1)]
    exact le_of_sq_le_sq hsq (norm_nonneg _)
  have hvec :
      ‖(!₂[(0 : ℝ), g (x 0) - g (y 0)] : EuclideanSpace ℝ (Fin 2))‖ = |g (x 0) - g (y 0)| := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]
  rw [hdecomp]
  calc ‖(x - y) + (!₂[(0 : ℝ), g (x 0) - g (y 0)] : EuclideanSpace ℝ (Fin 2))‖
      ≤ ‖x - y‖ + ‖(!₂[(0 : ℝ), g (x 0) - g (y 0)] : EuclideanSpace ℝ (Fin 2))‖ := norm_add_le _ _
    _ = ‖x - y‖ + |g (x 0) - g (y 0)| := by rw [hvec]
    _ ≤ ‖x - y‖ + K * |x 0 - y 0| := add_le_add le_rfl (hg (x 0) (y 0))
    _ ≤ ‖x - y‖ + K * ‖x - y‖ := add_le_add le_rfl (mul_le_mul_of_nonneg_left hcoord hK)
    _ = (1 + K) * ‖x - y‖ := by ring

/-- **Vertical-shear extension of a `K`-Lipschitz graph** (`prop:pbl-kovalev-line-base-cases(ii)`).
For `0 ≤ K` and any `K`-Lipschitz `g : ℝ → ℝ`, `verticalShear g` (`x ↦ !₂[x 0, x 1 + g (x 0)]`)
is bijective, globally symmetrically `(1 + K)`-bi-Lipschitz on `ℝ²`, and maps `!₂[t, 0]` to
`!₂[t, g t]` for all `t : ℝ`. -/
theorem symmBiLipschitzWith_verticalShear {K : ℝ} (hK : 0 ≤ K) {g : ℝ → ℝ}
    (hg : ∀ s t : ℝ, |g s - g t| ≤ K * |s - t|) :
    Bijective (verticalShear g) ∧
      SymmBiLipschitzWith (1 + K) (verticalShear g) ∧
      ∀ t : ℝ, verticalShear g !₂[t, 0] = !₂[t, g t] := by
  have hsurj : Surjective (verticalShear g) := fun y ↦
    ⟨verticalShear (-g) y, by
      have h1 := verticalShear_neg_apply (-g) y
      rwa [neg_neg] at h1⟩
  have hbij : Bijective (verticalShear g) :=
    ⟨fun x y hxy ↦ by simpa using congrArg (verticalShear (-g)) hxy, hsurj⟩
  have hneg_lip : ∀ s t : ℝ, |(-g) s - (-g) t| ≤ K * |s - t| := by
    intro s t
    have heq : (-g) s - (-g) t = -(g s - g t) := by simp only [Pi.neg_apply]; ring
    rw [heq, abs_neg]
    exact hg s t
  exact ⟨hbij, symmBiLipschitzWith_of_leftInverse (by linarith) (verticalShear_neg_apply g)
    (norm_verticalShear_sub_le hK hg) (norm_verticalShear_sub_le hK hneg_lip), verticalShear_line g⟩

/-- **Topological obstruction to bi-Lipschitz extension from a disconnected subset of the closed
unit disk** (`prop:pbl-kovalev-sharpness(i)`). On `A := sphere 0 1 ∪ {0} ⊆ ℝ²`, the map sending
`0` to `!₂[2, 0]` and fixing every nonzero point is symmetrically `3`-bi-Lipschitz on `A`, yet
admits no continuous injective extension to `closedBall 0 1`. -/
theorem kovalev_disconnected_domain_counterexample :
    let A : Set (EuclideanSpace ℝ (Fin 2)) := sphere 0 1 ∪ {0}
    let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ if x = 0 then !₂[2, 0] else x
    SymmBiLipschitzOnWith 3 f A ∧
      ¬ ∃ F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
        ContinuousOn F (closedBall 0 1) ∧ InjOn F (closedBall 0 1) ∧ EqOn F f A := by
  intro A f
  have hnorm_two : ‖(!₂[(2 : ℝ), 0] : EuclideanSpace ℝ (Fin 2))‖ = 2 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp
  have hf_zero : f 0 = !₂[2, 0] := by simp [f]
  have hf_sphere : ∀ x ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, f x = x := by
    intro x hx
    have hne : x ≠ 0 := by intro rfl; simp at hx
    simp [f, hne]
  constructor
  · rw [symmBiLipschitzOnWith_iff_norm]
    refine ⟨by positivity, fun x hx y hy ↦ ?_⟩
    have hcross : ∀ u ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        (3 : ℝ)⁻¹ * ‖u - 0‖ ≤ ‖f u - f 0‖ ∧ ‖f u - f 0‖ ≤ 3 * ‖u - 0‖ := by
      intro u hu
      have hu_norm : ‖u‖ = 1 := by simpa using mem_sphere_zero_iff_norm.mp hu
      rw [sub_zero, hu_norm, hf_sphere u hu, hf_zero]
      have hdiff := norm_sub_norm_le (!₂[(2 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) u
      rw [hnorm_two, hu_norm, norm_sub_rev] at hdiff
      refine ⟨by linarith, ?_⟩
      calc ‖u - (!₂[(2 : ℝ), 0] : EuclideanSpace ℝ (Fin 2))‖
          ≤ ‖u‖ + ‖(!₂[(2 : ℝ), 0] : EuclideanSpace ℝ (Fin 2))‖ := norm_sub_le _ _
        _ = 3 * 1 := by rw [hu_norm, hnorm_two]; ring
    rcases hx with hx_sph | rfl
    · rcases hy with hy_sph | rfl
      · rw [hf_sphere x hx_sph, hf_sphere y hy_sph]
        exact ⟨by nlinarith [norm_nonneg (x - y)], by nlinarith [norm_nonneg (x - y)]⟩
      · exact hcross x hx_sph
    · rcases hy with hy_sph | rfl
      · rw [norm_sub_rev (0 : EuclideanSpace ℝ (Fin 2)) y, norm_sub_rev (f 0) (f y)]
        exact hcross y hy_sph
      · simp
  · rintro ⟨F, hF_cont, hF_inj, hF_eq⟩
    let K : Set (EuclideanSpace ℝ (Fin 2)) := closedBall 0 1
    have h0K : (0 : EuclideanSpace ℝ (Fin 2)) ∈ K := mem_closedBall_self zero_le_one
    obtain ⟨xStar, hxStarK, hmax⟩ :=
      (isCompact_closedBall 0 1).exists_isMaxOn ⟨0, h0K⟩ (continuous_norm.comp_continuousOn hF_cont)
    have hF0 : F 0 = !₂[2, 0] := (hF_eq (mem_union_right _ rfl)).trans hf_zero
    have htwo_le : 2 ≤ ‖F xStar‖ := by simpa [hF0, hnorm_two] using hmax h0K
    have hxStar_not_sph : xStar ∉ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
      intro hx_sph
      have hFx : F xStar = xStar :=
        (hF_eq (mem_union_left _ hx_sph)).trans (hf_sphere xStar hx_sph)
      have h1 : ‖F xStar‖ = 1 := by simpa [hFx] using mem_sphere_zero_iff_norm.mp hx_sph
      linarith
    have hxStar_ball : xStar ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
      mem_ball_zero_iff.mpr <| lt_of_le_of_ne (by simpa [K] using hxStarK)
        fun heq ↦ hxStar_not_sph (mem_sphere_zero_iff_norm.mpr heq)
    have hU_open : IsOpen (F '' ball (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
      isOpen_ball.image_of_continuousOn_of_injOn (E := EuclideanSpace ℝ (Fin 2))
        (F := EuclideanSpace ℝ (Fin 2)) (hF_cont.mono ball_subset_closedBall)
        (hF_inj.mono ball_subset_closedBall) rfl
    obtain ⟨ε, hε_pos, hball_sub⟩ :=
      Metric.isOpen_iff.mp hU_open (F xStar) (mem_image_of_mem F hxStar_ball)
    have hFx_pos : 0 < ‖F xStar‖ := by linarith
    let c : ℝ := 1 + ε / (2 * ‖F xStar‖)
    let w : EuclideanSpace ℝ (Fin 2) := c • F xStar
    have hw_mem_ball : w ∈ ball (F xStar) ε := by
      rw [mem_ball, dist_eq_norm]
      have hsub : w - F xStar = (ε / (2 * ‖F xStar‖)) • F xStar := by
        simp only [w, c, add_smul, one_smul, add_sub_cancel_left]
      rw [hsub, norm_smul, Real.norm_of_nonneg (by positivity)]
      have hhalf : ε / (2 * ‖F xStar‖) * ‖F xStar‖ = ε / 2 := by field_simp [hFx_pos.ne']
      linarith
    obtain ⟨x', hx'_ball, hFx'_eq⟩ := hball_sub hw_mem_ball
    have hle_max : ‖w‖ ≤ ‖F xStar‖ := hFx'_eq ▸ hmax (ball_subset_closedBall hx'_ball)
    have hw_norm : ‖w‖ = ‖F xStar‖ + ε / 2 := by
      simp only [w, c, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ c)]
      field_simp [hFx_pos.ne']
    linarith

/-- **Necessity of the lower antilipschitz bound on `sphere 0 1`**
(`prop:pbl-kovalev-sharpness(ii)`). The constant zero map `f₀ := fun _ ↦ 0` is `1`-Lipschitz on
`sphere 0 1 ⊆ ℝ²`, yet admits no injective extension to `closedBall 0 1`. -/
theorem kovalev_lipschitz_only_counterexample :
    let f₀ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
    (∀ x ∈ sphere 0 1, ∀ y ∈ sphere 0 1, dist (f₀ x) (f₀ y) ≤ 1 * dist x y) ∧
      ¬ ∃ F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
        InjOn F (closedBall 0 1) ∧ EqOn F f₀ (sphere 0 1) := by
  intro f₀
  refine ⟨fun x _ y _ ↦ by simp [f₀], ?_⟩
  rintro ⟨F, hF_inj, hF_eq⟩
  let p : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  let q : EuclideanSpace ℝ (Fin 2) := !₂[-1, 0]
  have hp_sph : p ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [p]
  have hq_sph : q ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [q]
  have hpq : p = q := hF_inj (sphere_subset_closedBall hp_sph) (sphere_subset_closedBall hq_sph)
    (by rw [hF_eq hp_sph, hF_eq hq_sph])
  have h0 : p 0 = q 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hpq
  norm_num [p, q] at h0

end PureZFCInfrastructure

/-! ### 2. Kovalev's Planar Bi-Lipschitz Extension Pillars -/

/-- **Kovalev's optimal circle-to-disk bi-Lipschitz extension theorem**
(Kovalev 2019, *Bull. Lond. Math. Soc.* 51(4), 622–632, Theorem 1.1;
`thm:pbl-kovalev-circle`). Let `1 ≤ L` and let `f : ℝ² → ℝ²` be symmetrically
`L`-bi-Lipschitz on the unit circle `sphere 0 1`. Then there exists a map `F : ℝ² → ℝ²`
that is symmetrically `(2 * 10 ^ 14 * L)`-bi-Lipschitz on the closed unit disk `closedBall 0 1`
and agrees with `f` on `sphere 0 1`. -/
megatheorem exists_kovalev_circle_extension {L : ℝ} (hL : 1 ≤ L)
    {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hf : SymmBiLipschitzOnWith L f (sphere 0 1)) :
    ∃ F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
      SymmBiLipschitzOnWith (2 * 10 ^ 14 * L) F (closedBall 0 1) ∧
      EqOn F f (sphere 0 1)

/-- **Kovalev's line-to-plane bi-Lipschitz extension theorem**
(Kovalev 2012, *Conform. Geom. Dyn.* 16(7), 124–131, Theorem 1.2;
`thm:pbl-kovalev-line`). Let `1 ≤ L` and let `ξ : ℝ → ℝ²` be a symmetrically `L`-bi-Lipschitz
map. Then there exists a bijective, globally symmetrically `(2000 * L)`-bi-Lipschitz map
`Δ : ℝ² → ℝ²` satisfying `Δ !₂[t, 0] = ξ t` for every `t : ℝ`. -/
megatheorem exists_kovalev_line_extension {L : ℝ} (hL : 1 ≤ L)
    {ξ : ℝ → EuclideanSpace ℝ (Fin 2)} (hξ : SymmBiLipschitzWith L ξ) :
    ∃ Δ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
      Bijective Δ ∧ SymmBiLipschitzWith (2000 * L) Δ ∧ ∀ t : ℝ, Δ !₂[t, 0] = ξ t

/-! ### 3. Standard Corollaries: Arbitrary Disks, Unit Square, Quadrilaterals, and Straightening -/

section Corollaries

/-- **Rescaled circle-to-disk bi-Lipschitz extension** (`cor:pbl-kovalev-square-and-domains(i)`):
for every center `c ∈ ℝ²`, radius `0 < r`, and map `f : ℝ² → ℝ²` that is symmetrically
`L`-bi-Lipschitz on `sphere c r`, there exists `F : ℝ² → ℝ²` agreeing with `f` on `sphere c r`
that is symmetrically `(2 * 10 ^ 14 * L)`-bi-Lipschitz on `closedBall c r`. -/
@[megatheorem_corollary]
theorem exists_kovalev_disk_extension {c : EuclideanSpace ℝ (Fin 2)} {r L : ℝ} (hr : 0 < r)
    {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hf : SymmBiLipschitzOnWith L f (sphere c r)) :
    ∃ F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
      SymmBiLipschitzOnWith (2 * 10 ^ 14 * L) F (closedBall c r) ∧
      EqOn F f (sphere c r) := by
  have hp_sph : c + !₂[r, 0] ∈ sphere c r := by
    rw [mem_sphere_iff_norm, add_sub_cancel_left, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [Real.sqrt_sq hr.le]
  have hq_sph : c - !₂[r, 0] ∈ sphere c r := by
    rw [mem_sphere_iff_norm, sub_sub_cancel_left, norm_neg, EuclideanSpace.norm_eq,
      Fin.sum_univ_two]
    simp [Real.sqrt_sq hr.le]
  have hpq_dist : 0 < dist (c + !₂[r, 0]) (c - !₂[r, 0]) := by
    rw [dist_eq_norm, show (c + !₂[r, (0 : ℝ)]) - (c - !₂[r, 0]) = !₂[2 * r, 0] by
      ext i; fin_cases i <;> simp; ring, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [hr.ne']
  have hL : 1 ≤ L := hf.one_le_of_dist_pos hp_sph hq_sph hpq_dist
  let g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun u ↦ r⁻¹ • (f (c + r • u) - c)
  have hg : SymmBiLipschitzOnWith L g (sphere 0 1) := by
    rw [symmBiLipschitzOnWith_iff_norm]
    refine ⟨hf.pos, fun u hu v hv ↦ ?_⟩
    have hcu : c + r • u ∈ sphere c r := by
      rw [mem_sphere_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le,
        mem_sphere_zero_iff_norm.mp hu, mul_one]
    have hcv : c + r • v ∈ sphere c r := by
      rw [mem_sphere_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le,
        mem_sphere_zero_iff_norm.mp hv, mul_one]
    have hdiff_f : g u - g v = r⁻¹ • (f (c + r • u) - f (c + r • v)) := by
      simp only [g, ← smul_sub, sub_sub_sub_cancel_right]
    have hdiff_x : (c + r • u) - (c + r • v) = r • (u - v) := by
      rw [add_sub_add_left_eq_sub, ← smul_sub]
    obtain ⟨hlow, hup⟩ := (symmBiLipschitzOnWith_iff_norm.mp hf).2 hcu hcv
    rw [hdiff_x, norm_smul, Real.norm_of_nonneg hr.le] at hlow hup
    rw [hdiff_f, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
    refine ⟨?_, ?_⟩
    · calc L⁻¹ * ‖u - v‖ = r⁻¹ * (L⁻¹ * (r * ‖u - v‖)) := by field_simp [hr.ne']
        _ ≤ r⁻¹ * ‖f (c + r • u) - f (c + r • v)‖ :=
            mul_le_mul_of_nonneg_left hlow (inv_nonneg.mpr hr.le)
    · calc r⁻¹ * ‖f (c + r • u) - f (c + r • v)‖
          ≤ r⁻¹ * (L * (r * ‖u - v‖)) := mul_le_mul_of_nonneg_left hup (inv_nonneg.mpr hr.le)
        _ = L * ‖u - v‖ := by field_simp [hr.ne']
  obtain ⟨G, hG_bi, hG_eq⟩ := exists_kovalev_circle_extension hL hg
  let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun x ↦ c + r • G (r⁻¹ • (x - c))
  refine ⟨F, ?_, ?_⟩
  · rw [symmBiLipschitzOnWith_iff_norm]
    refine ⟨hG_bi.pos, fun x hx y hy ↦ ?_⟩
    have hux : r⁻¹ • (x - c) ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
      exact (inv_mul_le_one₀ hr).mpr (mem_closedBall_iff_norm.mp hx)
    have huy : r⁻¹ • (y - c) ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
      exact (inv_mul_le_one₀ hr).mpr (mem_closedBall_iff_norm.mp hy)
    obtain ⟨hlow, hup⟩ := (symmBiLipschitzOnWith_iff_norm.mp hG_bi).2 hux huy
    have hdiff_u : r⁻¹ • (x - c) - r⁻¹ • (y - c) = r⁻¹ • (x - y) := by
      rw [← smul_sub, sub_sub_sub_cancel_right]
    rw [hdiff_u, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)] at hlow hup
    have hdiff_F : F x - F y = r • (G (r⁻¹ • (x - c)) - G (r⁻¹ • (y - c))) := by
      simp only [F, add_sub_add_left_eq_sub, ← smul_sub]
    rw [hdiff_F, norm_smul, Real.norm_of_nonneg hr.le]
    refine ⟨?_, ?_⟩
    · calc (2 * 10 ^ 14 * L)⁻¹ * ‖x - y‖
          = r * ((2 * 10 ^ 14 * L)⁻¹ * (r⁻¹ * ‖x - y‖)) := by field_simp [hr.ne']
        _ ≤ r * ‖G (r⁻¹ • (x - c)) - G (r⁻¹ • (y - c))‖ :=
            mul_le_mul_of_nonneg_left hlow hr.le
    · calc r * ‖G (r⁻¹ • (x - c)) - G (r⁻¹ • (y - c))‖
          ≤ r * ((2 * 10 ^ 14 * L) * (r⁻¹ * ‖x - y‖)) :=
            mul_le_mul_of_nonneg_left hup hr.le
        _ = (2 * 10 ^ 14 * L) * ‖x - y‖ := by field_simp [hr.ne']
  · intro x hx
    have hux : r⁻¹ • (x - c) ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le),
        mem_sphere_iff_norm.mp hx, inv_mul_cancel₀ hr.ne']
    simp only [F, hG_eq hux, g, smul_smul, mul_inv_cancel₀ hr.ne', one_smul, add_sub_cancel]

/-- **Sharp unit-square boundary bi-Lipschitz extension**
(`cor:pbl-kovalev-square-and-domains(ii)`): every map `f : ℝ² → ℝ²` that is symmetrically
`L`-bi-Lipschitz on `frontier unitSquare` extends to a map `F : ℝ² → ℝ²` agreeing with `f` on
`frontier unitSquare` that is symmetrically `(2 * 10 ^ 14 * (2 * (1 + √2)) ^ 2 * L)`-bi-Lipschitz
on `unitSquare`. -/
@[megatheorem_corollary]
theorem exists_kovalev_unitSquare_extension_sharp {L : ℝ}
    {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hf : SymmBiLipschitzOnWith L f (frontier unitSquare)) :
    ∃ F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
      SymmBiLipschitzOnWith (2 * 10 ^ 14 * (2 * (1 + Real.sqrt 2)) ^ 2 * L) F unitSquare ∧
      EqOn F f (frontier unitSquare) := by
  let C₀ : ℝ := 2 * (1 + Real.sqrt 2)
  have hfg : SymmBiLipschitzOnWith (C₀ * L) (f ∘ halfDiskToUnitSquare)
      (sphere (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2)) :=
    hf.comp (symmBiLipschitzWith_halfDiskToUnitSquare.symmBiLipschitzOnWith _)
      bijOn_halfDiskToUnitSquare_frontier.mapsTo
  obtain ⟨G, hG_bi, hG_eq⟩ := exists_kovalev_disk_extension (by norm_num : (0 : ℝ) < 1 / 2) hfg
  let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := G ∘ unitSquareToHalfDisk
  have hmaps_inv : MapsTo unitSquareToHalfDisk unitSquare
      (closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2)) := by
    intro y hy
    rwa [← halfDiskToUnitSquare_mem_unitSquare_iff, halfDiskToUnitSquare_unitSquareToHalfDisk]
  have hF_bi : SymmBiLipschitzOnWith (C₀ * (2 * 10 ^ 14 * (C₀ * L))) F unitSquare :=
    hG_bi.comp (symmBiLipschitzWith_unitSquareToHalfDisk.symmBiLipschitzOnWith _) hmaps_inv
  have hconst_eq : C₀ * (2 * 10 ^ 14 * (C₀ * L)) = 2 * 10 ^ 14 * C₀ ^ 2 * L := by ring
  rw [hconst_eq] at hF_bi
  refine ⟨F, hF_bi, ?_⟩
  intro y hy
  have hu : unitSquareToHalfDisk y ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2) := by
    rwa [← halfDiskToUnitSquare_mem_frontier_iff, halfDiskToUnitSquare_unitSquareToHalfDisk]
  change G (unitSquareToHalfDisk y) = f y
  rw [hG_eq hu, Function.comp_apply, halfDiskToUnitSquare_unitSquareToHalfDisk]

private lemma kovalev_square_const_le_five :
    2 * (10 : ℝ) ^ 14 * (2 * (1 + Real.sqrt 2)) ^ 2 ≤ 5 * 10 ^ 15 := by
  have hsq2 : Real.sqrt 2 ≤ 1415 / 1000 := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [Real.sq_sqrt zero_le_two]
    norm_num
  have hC₀ : 2 * (1 + Real.sqrt 2) ≤ 483 / 100 := by linarith
  have hC₀_sq : (2 * (1 + Real.sqrt 2)) ^ 2 ≤ (483 / 100 : ℝ) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hC₀ 2
  nlinarith

/-- **Unit-square boundary bi-Lipschitz extension with constant `5 * 10 ^ 15 * L`**
(`cor:pbl-kovalev-square-and-domains(ii)`). -/
@[megatheorem_corollary]
theorem exists_kovalev_unitSquare_extension_five {L : ℝ}
    {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hf : SymmBiLipschitzOnWith L f (frontier unitSquare)) :
    ∃ F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
      SymmBiLipschitzOnWith (5 * 10 ^ 15 * L) F unitSquare ∧
      EqOn F f (frontier unitSquare) := by
  obtain ⟨F, hF_bi, hF_eq⟩ := exists_kovalev_unitSquare_extension_sharp hf
  exact ⟨F, hF_bi.mono Subset.rfl
    (mul_le_mul_of_nonneg_right kovalev_square_const_le_five hf.pos.le), hF_eq⟩

/-- **Unit-square boundary bi-Lipschitz extension with constant `2 * 10 ^ 16 * L`**
(`cor:pbl-kovalev-square-and-domains(ii)`). -/
@[megatheorem_corollary]
theorem exists_kovalev_unitSquare_extension {L : ℝ}
    {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hf : SymmBiLipschitzOnWith L f (frontier unitSquare)) :
    ∃ F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
      SymmBiLipschitzOnWith (2 * 10 ^ 16 * L) F unitSquare ∧
      EqOn F f (frontier unitSquare) := by
  obtain ⟨F, hF_bi, hF_eq⟩ := exists_kovalev_unitSquare_extension_five hf
  exact ⟨F, hF_bi.mono Subset.rfl (by nlinarith [hf.pos]), hF_eq⟩

/-- **Bi-Lipschitz quadrilateral extension with constant `5 * 10 ^ 15 * K ^ 2 * L`**
(`cor:pbl-kovalev-square-and-domains(iii)`): if `T : ℝ² → ℝ²` is symmetrically `K`-bi-Lipschitz on
`unitSquare` and `f : ℝ² → ℝ²` is symmetrically `L`-bi-Lipschitz on `frontier (T '' unitSquare)`,
then `f` extends to a map `F : ℝ² → ℝ²` that is symmetrically
`(5 * 10 ^ 15 * K ^ 2 * L)`-bi-Lipschitz on `T '' unitSquare`. -/
@[megatheorem_corollary]
theorem exists_kovalev_deformedSquare_extension_five {K L : ℝ}
    {T f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hT : SymmBiLipschitzOnWith K T unitSquare)
    (hf : SymmBiLipschitzOnWith L f (frontier (T '' unitSquare))) :
    ∃ F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
      SymmBiLipschitzOnWith (5 * 10 ^ 15 * K ^ 2 * L) F (T '' unitSquare) ∧
      EqOn F f (frontier (T '' unitSquare)) := by
  classical
  have hfr_eq : frontier (T '' unitSquare) = T '' frontier unitSquare :=
    frontier_image_unitSquare_of_symmBiLipschitzOnWith hT
  have hg_bi : SymmBiLipschitzOnWith (K * L) (f ∘ T) (frontier unitSquare) :=
    hf.comp (hT.mono isClosed_unitSquare.frontier_subset le_rfl)
      (by rw [hfr_eq]; exact mapsTo_image T (frontier unitSquare))
  obtain ⟨G, hG_bi, hG_eq⟩ := exists_kovalev_unitSquare_extension_five hg_bi
  let Tinv : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun y ↦ if hy : y ∈ T '' unitSquare then hy.choose else 0
  have hTinv_spec : ∀ y ∈ T '' unitSquare, Tinv y ∈ unitSquare ∧ T (Tinv y) = y := by
    intro y hy
    simp only [Tinv, hy, ↓reduceDIte]
    exact hy.choose_spec
  have hTinv_left : ∀ x ∈ unitSquare, Tinv (T x) = x := by
    intro x hx
    have hTx : T x ∈ T '' unitSquare := mem_image_of_mem T hx
    exact hT.injOn (hTinv_spec (T x) hTx).1 hx (hTinv_spec (T x) hTx).2
  have hTinv_maps : MapsTo Tinv (T '' unitSquare) unitSquare :=
    fun y hy ↦ (hTinv_spec y hy).1
  have hTinv_right : RightInvOn Tinv T (T '' unitSquare) :=
    fun y hy ↦ (hTinv_spec y hy).2
  have hTinv_bi : SymmBiLipschitzOnWith K Tinv (T '' unitSquare) :=
    hT.symm_of_mapsTo_rightInvOn hTinv_maps hTinv_right
  let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := G ∘ Tinv
  have hF_bi : SymmBiLipschitzOnWith (K * (5 * 10 ^ 15 * (K * L))) F (T '' unitSquare) :=
    hG_bi.comp hTinv_bi hTinv_maps
  have hconst_eq : K * (5 * 10 ^ 15 * (K * L)) = 5 * 10 ^ 15 * K ^ 2 * L := by ring
  rw [hconst_eq] at hF_bi
  refine ⟨F, hF_bi, ?_⟩
  intro y hy
  rw [hfr_eq] at hy
  obtain ⟨x, hx_fr, rfl⟩ := hy
  have hx_sq : x ∈ unitSquare := isClosed_unitSquare.closure_eq ▸ hx_fr.1
  change G (Tinv (T x)) = f (T x)
  rw [hTinv_left x hx_sq, hG_eq hx_fr, Function.comp_apply]

/-- **Bi-Lipschitz quadrilateral extension with constant `2 * 10 ^ 16 * K ^ 2 * L`**
(`cor:pbl-kovalev-square-and-domains(iii)`). -/
@[megatheorem_corollary]
theorem exists_kovalev_deformedSquare_extension {K L : ℝ}
    {T f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hT : SymmBiLipschitzOnWith K T unitSquare)
    (hf : SymmBiLipschitzOnWith L f (frontier (T '' unitSquare))) :
    ∃ F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
      SymmBiLipschitzOnWith (2 * 10 ^ 16 * K ^ 2 * L) F (T '' unitSquare) ∧
      EqOn F f (frontier (T '' unitSquare)) := by
  obtain ⟨F, hF_bi, hF_eq⟩ := exists_kovalev_deformedSquare_extension_five hT hf
  have hpos : 0 < K ^ 2 * L := mul_pos (sq_pos_of_pos hT.pos) hf.pos
  exact ⟨F, hF_bi.mono Subset.rfl (by nlinarith), hF_eq⟩

private lemma eq_halfPlanes_or_swapped {U_minus U_plus : Set (EuclideanSpace ℝ (Fin 2))}
    (h_minus_conn : IsConnected U_minus) (h_plus_conn : IsConnected U_plus)
    (h_union : U_minus ∪ U_plus = planarLowerHalfPlane ∪ planarUpperHalfPlane) :
    (U_minus = planarLowerHalfPlane ∧ U_plus = planarUpperHalfPlane) ∨
      (U_minus = planarUpperHalfPlane ∧ U_plus = planarLowerHalfPlane) := by
  have hsub_or : ∀ {U : Set (EuclideanSpace ℝ (Fin 2))}, IsConnected U →
      U ⊆ planarLowerHalfPlane ∪ planarUpperHalfPlane →
      U ⊆ planarLowerHalfPlane ∨ U ⊆ planarUpperHalfPlane := by
    intro U hU hU_sub
    exact hU.isPreconnected.subset_or_subset isOpen_planarLowerHalfPlane isOpen_planarUpperHalfPlane
      disjoint_planarLowerHalfPlane_planarUpperHalfPlane hU_sub
  have h_minus_cases := hsub_or h_minus_conn (subset_union_left.trans_eq h_union)
  have h_plus_cases := hsub_or h_plus_conn (subset_union_right.trans_eq h_union)
  rcases h_minus_cases with hm_low | hm_up
  · rcases h_plus_cases with hp_low | hp_up
    · exfalso
      have h_all_low : planarUpperHalfPlane ⊆ planarLowerHalfPlane :=
        subset_union_right.trans (h_union.symm.subset.trans (union_subset hm_low hp_low))
      obtain ⟨p, hp⟩ := nonempty_planarUpperHalfPlane
      exact disjoint_left.mp disjoint_planarLowerHalfPlane_planarUpperHalfPlane (h_all_low hp) hp
    · left
      refine ⟨Subset.antisymm hm_low fun p hp ↦ ?_, Subset.antisymm hp_up fun p hp ↦ ?_⟩
      · have hp_mem : p ∈ U_minus ∪ U_plus := h_union.symm ▸ mem_union_left _ hp
        exact hp_mem.resolve_right fun hpU ↦
          disjoint_left.mp disjoint_planarLowerHalfPlane_planarUpperHalfPlane hp (hp_up hpU)
      · have hp_mem : p ∈ U_minus ∪ U_plus := h_union.symm ▸ mem_union_right _ hp
        exact hp_mem.resolve_left fun hpU ↦
          disjoint_left.mp disjoint_planarLowerHalfPlane_planarUpperHalfPlane (hm_low hpU) hp
  · rcases h_plus_cases with hp_low | hp_up
    · right
      refine ⟨Subset.antisymm hm_up fun p hp ↦ ?_, Subset.antisymm hp_low fun p hp ↦ ?_⟩
      · have hp_mem : p ∈ U_minus ∪ U_plus := h_union.symm ▸ mem_union_right _ hp
        exact hp_mem.resolve_right fun hpU ↦
          disjoint_left.mp disjoint_planarLowerHalfPlane_planarUpperHalfPlane (hp_low hpU) hp
      · have hp_mem : p ∈ U_minus ∪ U_plus := h_union.symm ▸ mem_union_left _ hp
        exact hp_mem.resolve_left fun hpU ↦
          disjoint_left.mp disjoint_planarLowerHalfPlane_planarUpperHalfPlane hp (hm_up hpU)
    · exfalso
      have h_all_up : planarLowerHalfPlane ⊆ planarUpperHalfPlane :=
        subset_union_left.trans (h_union.symm.subset.trans (union_subset hm_up hp_up))
      obtain ⟨p, hp⟩ := nonempty_planarLowerHalfPlane
      exact disjoint_left.mp disjoint_planarLowerHalfPlane_planarUpperHalfPlane hp (h_all_up hp)

/-- **Component-preserving straightening of planar bi-Lipschitz curves**
(`cor:pbl-kovalev-straightening`):
let `ξ : ℝ → ℝ²` be symmetrically `L`-bi-Lipschitz and let `W_minus, W_plus` be the two nonempty
connected subsets partitioning `(range ξ)ᶜ`. Then there exists a homeomorphism `Φ : ℝ² ≃ₜ ℝ²` such
that both `Φ` and `Φ.symm` are symmetrically `(2000 * L)`-bi-Lipschitz, `Φ (ξ t) = !₂[t, 0]` for
all `t : ℝ`, `Φ '' W_minus = planarLowerHalfPlane` (`ℝ × (-∞, 0)`), and
`Φ '' W_plus = planarUpperHalfPlane` (`ℝ × (0, ∞)`). -/
@[megatheorem_corollary]
theorem exists_kovalev_straightening {L : ℝ}
    {ξ : ℝ → EuclideanSpace ℝ (Fin 2)} (hξ : SymmBiLipschitzWith L ξ)
    {W_minus W_plus : Set (EuclideanSpace ℝ (Fin 2))}
    (hW_minus_conn : IsConnected W_minus) (hW_plus_conn : IsConnected W_plus)
    (hW_union : W_minus ∪ W_plus = (range ξ)ᶜ) :
    ∃ Φ : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2),
      SymmBiLipschitzWith (2000 * L) Φ ∧
      SymmBiLipschitzWith (2000 * L) Φ.symm ∧
      (∀ t : ℝ, Φ (ξ t) = !₂[t, 0]) ∧
      Φ '' W_minus = planarLowerHalfPlane ∧
      Φ '' W_plus = planarUpperHalfPlane := by
  have hL : 1 ≤ L := hξ.one_le
  obtain ⟨Δ, -, hΔ_bi, hΔ_line⟩ := exists_kovalev_line_extension hL hξ
  let Ψ : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2) := hΔ_bi.toHomeomorph.symm
  have hΨ_bi : SymmBiLipschitzWith (2000 * L) Ψ := hΔ_bi.symmBiLipschitzWith_toHomeomorph_symm
  have hΨ_symm_bi : SymmBiLipschitzWith (2000 * L) Ψ.symm := hΔ_bi
  have hΨ_line : ∀ t : ℝ, Ψ (ξ t) = !₂[t, 0] := by
    intro t
    rw [← hΔ_line t]
    exact hΔ_bi.toHomeomorph_symm_apply_apply !₂[t, 0]
  have hΨ_range :
      Ψ '' range ξ = range (fun t : ℝ ↦ (!₂[t, (0 : ℝ)] : EuclideanSpace ℝ (Fin 2))) := by
    rw [← range_comp]
    exact congrArg range (funext hΨ_line)
  have hU_union : Ψ '' W_minus ∪ Ψ '' W_plus = planarLowerHalfPlane ∪ planarUpperHalfPlane := by
    rw [← image_union, hW_union, Ψ.image_compl, hΨ_range,
      planarLowerHalfPlane_union_planarUpperHalfPlane]
  have h_cases := eq_halfPlanes_or_swapped (hW_minus_conn.image Ψ Ψ.continuous.continuousOn)
    (hW_plus_conn.image Ψ Ψ.continuous.continuousOn) hU_union
  rcases h_cases with ⟨hm, hp⟩ | ⟨hm, hp⟩
  · exact ⟨Ψ, hΨ_bi, hΨ_symm_bi, hΨ_line, hm, hp⟩
  · let Φ : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2) :=
      Ψ.trans planarReflectYHomeomorph
    have hΦ_bi : SymmBiLipschitzWith (2000 * L) Φ := by
      change SymmBiLipschitzWith (2000 * L) (planarReflectY ∘ Ψ)
      simpa only [mul_one] using isometry_planarReflectY.symmBiLipschitzWith.comp hΨ_bi
    have hΦ_symm_bi : SymmBiLipschitzWith (2000 * L) Φ.symm :=
      Φ.toEquiv.symmBiLipschitzWith_symm hΦ_bi
    refine ⟨Φ, hΦ_bi, hΦ_symm_bi, fun t ↦ ?_, ?_, ?_⟩
    · change planarReflectY (Ψ (ξ t)) = !₂[t, 0]
      rw [hΨ_line t, planarReflectY_line]
    · change (planarReflectY ∘ Ψ) '' W_minus = planarLowerHalfPlane
      rw [image_comp, hm, image_planarReflectY_planarUpperHalfPlane]
    · change (planarReflectY ∘ Ψ) '' W_plus = planarUpperHalfPlane
      rw [image_comp, hp, image_planarReflectY_planarLowerHalfPlane]

end Corollaries

end PaperLib.EuclideanSpace
