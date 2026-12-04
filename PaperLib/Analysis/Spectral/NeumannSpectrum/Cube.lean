/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Fourier.SpectralBarron.Regularity
public import PaperLib.Analysis.PDE.RectangleSpectrum
public import PaperLib.Analysis.Spectral.NeumannSpectrum.Geometry

import PaperLib.Analysis.PDE.CubeNeumannSchrodinger.Compactness
import TauCeti.Order.Northcott.Enumeration

/-!
# Explicit Neumann Laplacian Spectrum and Cosine Eigenmodes on Cubes

Exact variational Neumann spectrum, counting function, and orthonormal cosine eigenmodes on the
unit open cube `(0, 1)^d`, arbitrary scaled open cubes `(0, L)^d`, and the planar square
`(0, L)^2` in `EuclideanSpace ℝ (Fin d)`:

1. **Unit-cube `(0, 1)^d` Neumann cosine eigenmodes & eigenvalues**:
   * `NeumannSpectrum.cubeNeumannEigenvalue`: explicit cube Neumann eigenvalues
     `μ_k^{cube} = π² ∑ i, k_i²` for `k : Fin d → ℕ`, with finiteness of sublevel sets.
   * `NeumannSpectrum.normCosineModeW1p`: `L²((0, 1)^d)`-orthonormal cosine modes in
     `W^{1,2}((0, 1)^d)` via `SpectralBarron.toW1p`, satisfying `W1p.value` equal to
     `SpectralBarron.cosineHilbertBasis d k` and the exact weak Neumann eigenvalue identity
     `neumannDirichletBilin_normCosineModeW1p`.
2. **Exact variational Neumann spectrum on `(0, 1)^d` (`1 ≤ d`)**:
   * Monotone Northcott enumeration of `Fin d → ℕ` and reindexing of `cosineHilbertBasis d` yield
     `NeumannSpectrum.range_neumannEigenvalue_unitOpenCube`,
     `NeumannSpectrum.neumannCounting_unitOpenCube`,
     `NeumannSpectrum.neumannEigenvalue_unitOpenCube_one` (`= π²`), and
     `NeumannSpectrum.neumannEigenvalue_unitOpenCube_zero` (`= 0`).
3. **Scaled cubes `(0, L)^d` (`L > 0`)**:
   * `NeumannSpectrum.cubeOpenBox`: `openBox (fun _ ↦ 0) (fun _ ↦ L)` identified with
     `scaleOpen L hL (SpectralBarron.unitOpenCubeOpens d)` (`scaleOpen_unitOpenCubeOpens`), yielding
     `NeumannSpectrum.isCompactOperator_valueL_cubeOpenBox`,
     `NeumannSpectrum.range_neumannEigenvalue_cubeOpenBox`,
     `NeumannSpectrum.neumannCounting_cubeOpenBox`,
     `NeumannSpectrum.neumannEigenvalue_cubeOpenBox_one` (`= π² / L²`), and
     `NeumannSpectrum.neumannEigenvalue_cubeOpenBox_zero` (`= 0`).
4. **Classical scaled cosine modes & planar square `[0, L]^2` specialization**:
   * `NeumannSpectrum.cubeCosineMode`: scaled classical cosine eigenmodes `Φ_k(L⁻¹ • x)`, smoothness
     `contDiff_cubeCosineMode`, pointwise Laplacian `laplacian_cubeCosineMode`, homogeneous Neumann
     boundary derivatives (`deriv_cubeCosineMode_update_zero`,
     `deriv_cubeCosineMode_update_end`), `L²` orthogonality, and interior positivity witness
     `exists_mem_cubeOpenBox_cubeCosineMode_pos`.
   * Planar square `[0, L]^2`: `NeumannSpectrum.mem_range_neumannEigenvalue_square_iff`,
     `NeumannSpectrum.squareCosineMode_eq`, `NeumannSpectrum.laplacian_squareCosineMode`, boundary
     Neumann derivatives on all four edges, and explicit `[0, 2]^2` witness (`(1, 2)` mode
     eigenvalue `5 * π² / 4`, spectral gap `π² / 4`).

## Main declarations

* `NeumannSpectrum.cubeNeumannEigenvalue`, `NeumannSpectrum.cubeNeumannEigenvalue_def`,
  `NeumannSpectrum.cubeNeumannEigenvalue_zero`, `NeumannSpectrum.cubeNeumannEigenvalue_nonneg`,
  `NeumannSpectrum.finite_setOf_cubeNeumannEigenvalue_le`.
* `NeumannSpectrum.normCosineModeW1p`, `NeumannSpectrum.normCosineModeW1p_def`,
  `NeumannSpectrum.value_normCosineModeW1p`,
  `NeumannSpectrum.neumannDirichletBilin_normCosineModeW1p`.
* `NeumannSpectrum.range_neumannEigenvalue_unitOpenCube`,
  `NeumannSpectrum.neumannCounting_unitOpenCube`,
  `NeumannSpectrum.neumannEigenvalue_unitOpenCube_one`,
  `NeumannSpectrum.neumannEigenvalue_unitOpenCube_zero`.
* `NeumannSpectrum.cubeOpenBox`, `NeumannSpectrum.cubeOpenBox_def`,
  `NeumannSpectrum.coe_cubeOpenBox`, `NeumannSpectrum.mem_cubeOpenBox_iff`,
  `NeumannSpectrum.scaleOpen_unitOpenCubeOpens`,
  `NeumannSpectrum.isCompactOperator_valueL_cubeOpenBox`,
  `NeumannSpectrum.range_neumannEigenvalue_cubeOpenBox`,
  `NeumannSpectrum.neumannCounting_cubeOpenBox`,
  `NeumannSpectrum.neumannEigenvalue_cubeOpenBox_one`,
  `NeumannSpectrum.neumannEigenvalue_cubeOpenBox_zero`.
* `NeumannSpectrum.cubeCosineMode`, `NeumannSpectrum.cubeCosineMode_def`,
  `NeumannSpectrum.cubeCosineMode_apply`, `NeumannSpectrum.cubeCosineMode_zero`,
  `NeumannSpectrum.contDiff_cubeCosineMode`, `NeumannSpectrum.laplacian_cubeCosineMode`,
  `NeumannSpectrum.deriv_cubeCosineMode_update_zero`,
  `NeumannSpectrum.deriv_cubeCosineMode_update_end`,
  `NeumannSpectrum.exists_mem_cubeOpenBox_cubeCosineMode_pos`.
* `NeumannSpectrum.mem_range_neumannEigenvalue_square_iff`,
  `NeumannSpectrum.squareCosineMode_eq`, `NeumannSpectrum.laplacian_squareCosineMode`,
  `NeumannSpectrum.deriv_squareCosineMode_fst_zero`,
  `NeumannSpectrum.deriv_squareCosineMode_fst_end`,
  `NeumannSpectrum.deriv_squareCosineMode_snd_zero`,
  `NeumannSpectrum.deriv_squareCosineMode_snd_end`,
  `NeumannSpectrum.mem_range_neumannEigenvalue_square_two_1_2`,
  `NeumannSpectrum.laplacian_squareCosineMode_two_1_2`,
  `NeumannSpectrum.neumannEigenvalue_square_two_zero`,
  `NeumannSpectrum.neumannEigenvalue_square_two_one`.
-/

@[expose] public section

noncomputable section

namespace NeumannSpectrum

open Bornology Filter _root_.MeasureTheory Module Set TauCeti TauCeti.PDE TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace Laplacian Real

/-! ### Section 1: Unit-Cube Neumann Eigenvalues and Sobolev Cosine Eigenmodes -/

section UnitCubeEigenmodes

/-- Explicit Neumann Laplacian eigenvalue `π² ∑ i, k_i²` on the unit cube `(0, 1)^d` for
multi-index `k : Fin d → ℕ`. -/
def cubeNeumannEigenvalue {d : ℕ} (k : Fin d → ℕ) : ℝ :=
  π ^ 2 * ∑ i : Fin d, (k i : ℝ) ^ 2

/-- Definitional expansion of `cubeNeumannEigenvalue`. -/
theorem cubeNeumannEigenvalue_def {d : ℕ} (k : Fin d → ℕ) :
    cubeNeumannEigenvalue k = π ^ 2 * ∑ i : Fin d, (k i : ℝ) ^ 2 :=
  rfl

/-- The zero multi-index has cube Neumann eigenvalue `0`. -/
@[simp, grind =]
theorem cubeNeumannEigenvalue_zero (d : ℕ) :
    cubeNeumannEigenvalue (0 : Fin d → ℕ) = 0 := by
  simp [cubeNeumannEigenvalue_def]

/-- Every cube Neumann eigenvalue is nonnegative. -/
theorem cubeNeumannEigenvalue_nonneg {d : ℕ} (k : Fin d → ℕ) :
    0 ≤ cubeNeumannEigenvalue k := by
  rw [cubeNeumannEigenvalue_def]
  positivity

/-- A cube Neumann eigenvalue vanishes if and only if the frequency multi-index is `0`. -/
theorem cubeNeumannEigenvalue_eq_zero_iff {d : ℕ} (k : Fin d → ℕ) :
    cubeNeumannEigenvalue k = 0 ↔ k = 0 := by
  rw [cubeNeumannEigenvalue_def, mul_eq_zero, or_iff_right (pow_ne_zero 2 Real.pi_ne_zero),
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  simp only [Finset.mem_univ, forall_true_left, sq_eq_zero_iff, Nat.cast_eq_zero]
  exact ⟨fun h ↦ funext h, fun h i ↦ by simp [h]⟩

/-- Every nonzero frequency multi-index `k : Fin d → ℕ` has cube Neumann eigenvalue at least
`π²`. -/
theorem pi_sq_le_cubeNeumannEigenvalue_of_ne_zero {d : ℕ} {k : Fin d → ℕ} (hk : k ≠ 0) :
    π ^ 2 ≤ cubeNeumannEigenvalue k := by
  have ⟨i, hi⟩ : ∃ i : Fin d, k i ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hk (funext hall)
  have h1 : (1 : ℝ) ≤ (k i : ℝ) ^ 2 := by
    have hi1 : (1 : ℝ) ≤ (k i : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hi
    nlinarith
  have hsum : (1 : ℝ) ≤ ∑ j : Fin d, (k j : ℝ) ^ 2 :=
    h1.trans (Finset.single_le_sum (f := fun j : Fin d ↦ (k j : ℝ) ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i))
  rw [cubeNeumannEigenvalue_def]
  exact le_mul_of_one_le_right (sq_nonneg π) hsum

/-- Sublevel sets `{k : Fin d → ℕ | cubeNeumannEigenvalue k ≤ a}` are finite for every `a : ℝ`. -/
theorem finite_setOf_cubeNeumannEigenvalue_le {d : ℕ} (a : ℝ) :
    {k : Fin d → ℕ | cubeNeumannEigenvalue k ≤ a}.Finite := by
  let N : ℕ := Nat.ceil (max a 0 / π ^ 2)
  have hsub : {k : Fin d → ℕ | cubeNeumannEigenvalue k ≤ a} ⊆
      (Fintype.piFinset fun _ : Fin d ↦ Finset.Iic N : Set (Fin d → ℕ)) := by
    intro k hk
    simp only [Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_Iic]
    intro i
    have hk_le : (k i : ℝ) ^ 2 ≤ a / π ^ 2 := by
      have hsum : (k i : ℝ) ^ 2 ≤ ∑ j : Fin d, (k j : ℝ) ^ 2 :=
        Finset.single_le_sum (f := fun j : Fin d ↦ (k j : ℝ) ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
      have hmul : π ^ 2 * (k i : ℝ) ^ 2 ≤ a := by
        dsimp only [Set.mem_ofPred_eq] at hk
        rw [cubeNeumannEigenvalue_def] at hk
        exact (mul_le_mul_of_nonneg_left hsum (sq_nonneg π)).trans hk
      exact (le_div_iff₀ (sq_pos_of_pos Real.pi_pos)).mpr (by linarith)
    have hnat : (k i : ℝ) ≤ (k i : ℝ) ^ 2 := by
      rcases Nat.eq_zero_or_pos (k i) with h0 | hpos
      · simp [h0]
      · have h1 : (1 : ℝ) ≤ (k i : ℝ) := by exact_mod_cast hpos
        nlinarith
    have hceil : (k i : ℝ) ≤ N :=
      (hnat.trans (hk_le.trans (div_le_div_of_nonneg_right (le_max_left a 0) (sq_nonneg π)))).trans
        (Nat.le_ceil _)
    exact_mod_cast hceil
  exact (Fintype.piFinset fun _ : Fin d ↦ Finset.Iic N).finite_toSet.subset hsub

/-- `L²((0, 1)^d)`-normalized cosine eigenmode `normCosineModeW1p d k` in `W^{1,2}((0, 1)^d)`. -/
def normCosineModeW1p (d : ℕ) (k : Fin d → ℕ) :
    W1p volume (SpectralBarron.unitOpenCubeOpens d) 2 :=
  SpectralBarron.toW1p d (by norm_num : (1 : ℝ) ≤ 2)
    (SpectralBarron.cosineModeNormFactor k • SpectralBarron.single (d := d) (s := 2) k 1)

/-- Definitional expansion of `normCosineModeW1p`. -/
theorem normCosineModeW1p_def (d : ℕ) (k : Fin d → ℕ) :
    normCosineModeW1p d k =
      SpectralBarron.toW1p d (by norm_num : (1 : ℝ) ≤ 2)
        (SpectralBarron.cosineModeNormFactor k • SpectralBarron.single (d := d) (s := 2) k 1) :=
  rfl

/-- The `L²((0, 1)^d)` value of `normCosineModeW1p d k` equals
`SpectralBarron.cosineHilbertBasis d k`. -/
@[simp, grind =]
theorem value_normCosineModeW1p (d : ℕ) (k : Fin d → ℕ) :
    W1p.value (normCosineModeW1p d k) = SpectralBarron.cosineHilbertBasis d k := by
  rw [normCosineModeW1p_def, SpectralBarron.value_toW1p, map_smul]
  apply Lp.ext
  filter_upwards [Lp.coeFn_smul (SpectralBarron.cosineModeNormFactor k)
      (SpectralBarron.toL2 d 2 (SpectralBarron.single (d := d) (s := 2) k 1)),
    SpectralBarron.coeFn_toL2 (SpectralBarron.single (d := d) (s := 2) k 1),
    SpectralBarron.coeFn_cosineHilbertBasis k] with x h1 h2 h3
  rw [h1, Pi.smul_apply, smul_eq_mul, h2, h3, SpectralBarron.eval_single, one_mul,
    SpectralBarron.normCosineMode_apply]

private lemma inner_lp_restrict_congr {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS : S = SpectralBarron.unitOpenCube d)
    {a₁ a₂ : Lp ℝ 2 (volume.restrict S)}
    {b₁ b₂ : Lp ℝ 2 (volume.restrict (SpectralBarron.unitOpenCube d))}
    (ha : (a₁ : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict (SpectralBarron.unitOpenCube d)]
      b₁)
    (hb : (a₂ : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict (SpectralBarron.unitOpenCube d)]
      b₂) :
    ⟪a₁, a₂⟫_ℝ = ⟪b₁, b₂⟫_ℝ := by
  subst hS
  exact congrArg₂ (inner ℝ) (Lp.ext ha) (Lp.ext hb)

/-- Weak Neumann eigenvalue identity on `(0, 1)^d` for `normCosineModeW1p d k`. -/
theorem neumannDirichletBilin_normCosineModeW1p (d : ℕ) (k : Fin d → ℕ)
    (v : W1p volume (SpectralBarron.unitOpenCubeOpens d) 2) :
    neumannDirichletBilin (SpectralBarron.unitOpenCubeOpens d) (normCosineModeW1p d k) v =
      cubeNeumannEigenvalue k *
        neumannL2Bilin (SpectralBarron.unitOpenCubeOpens d) (normCosineModeW1p d k) v := by
  let w₀ : SpectralBarron d ((0 : ℝ) + 2) :=
    SpectralBarron.cosineModeNormFactor k • SpectralBarron.single (d := d) (s := 0 + 2) k 1
  let u₀ : W1p volume (SpectralBarron.unitOpenCubeOpens d) 2 :=
    SpectralBarron.toW1p d (by linarith : (1 : ℝ) ≤ 0 + 2) w₀
  have hu_eq : normCosineModeW1p d k = u₀ := by
    apply W1p.ext_value
    rw [value_normCosineModeW1p]
    change _ = W1p.value (SpectralBarron.toW1p d (by linarith : (1 : ℝ) ≤ 0 + 2) w₀)
    rw [SpectralBarron.value_toW1p]
    apply Lp.ext
    filter_upwards [SpectralBarron.coeFn_cosineHilbertBasis k,
      SpectralBarron.coeFn_toL2 w₀] with x h1 h2
    rw [h1, h2, SpectralBarron.normCosineMode_apply]
    simp [w₀]
  have hneg : SpectralBarron.negLaplacian d le_rfl w₀ =
      (cubeNeumannEigenvalue k * SpectralBarron.cosineModeNormFactor k) •
        SpectralBarron.single (d := d) (s := 0) k 1 := by
    apply SpectralBarron.ext_coeff
    intro j
    rw [SpectralBarron.coeff_negLaplacian, SpectralBarron.coeff_smul, SpectralBarron.coeff_single]
    simp only [SpectralBarron.coeff_smul, SpectralBarron.coeff_single]
    split_ifs with hjk
    · subst hjk; rw [cubeNeumannEigenvalue_def]; ring
    · ring
  let f : Lp ℝ 2 (volume.restrict (SpectralBarron.unitOpenCube d)) :=
    SpectralBarron.toL2 d 0 (SpectralBarron.negLaplacian d le_rfl w₀)
  let g : Lp ℝ 2 (volume.restrict (SpectralBarron.unitOpenCube d)) := W1p.value v
  have hibp : ⟪W1p.gradient (normCosineModeW1p d k), W1p.gradient v⟫_ℝ = ⟪f, g⟫_ℝ := by
    rw [hu_eq]
    exact inner_gradient_toW1p_eq_inner_negLaplacian (d := d) (s := 0) le_rfl w₀ v
  have hl2 : f = cubeNeumannEigenvalue k • SpectralBarron.cosineHilbertBasis d k := by
    dsimp only [f]
    rw [hneg, map_smul]
    apply Lp.ext
    filter_upwards [Lp.coeFn_smul (cubeNeumannEigenvalue k * SpectralBarron.cosineModeNormFactor k)
        (SpectralBarron.toL2 d 0 (SpectralBarron.single (d := d) (s := 0) k 1)),
      SpectralBarron.coeFn_toL2 (SpectralBarron.single (d := d) (s := 0) k 1),
      Lp.coeFn_smul (cubeNeumannEigenvalue k) (SpectralBarron.cosineHilbertBasis d k),
      SpectralBarron.coeFn_cosineHilbertBasis k] with x h1 h2 h3 h4
    rw [h1, Pi.smul_apply, smul_eq_mul, h2, h3, Pi.smul_apply, smul_eq_mul, h4,
      SpectralBarron.eval_single, one_mul, SpectralBarron.normCosineMode_apply]
    ring
  have hinner :
      ⟪SpectralBarron.cosineHilbertBasis d k, g⟫_ℝ =
        neumannL2Bilin (SpectralBarron.unitOpenCubeOpens d) (normCosineModeW1p d k) v := by
    rw [neumannL2Bilin_apply]
    refine (inner_lp_restrict_congr (SpectralBarron.coe_unitOpenCubeOpens d) ?_ ?_).symm
    · exact Lp.ext_iff.mp (value_normCosineModeW1p d k)
    · exact Eventually.of_forall fun _ ↦ rfl
  rw [neumannDirichletBilin_apply, hibp, hl2, real_inner_smul_left, hinner]

end UnitCubeEigenmodes

/-! ### Section 2: Exact Variational Neumann Spectrum on `(0, 1)^d` -/

section UnitCubeSpectrum

private theorem exists_reindex_hilbertBasis {ι ι' E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (b : HilbertBasis ι ℝ E) (e : ι' ≃ ι) :
    ∃ b' : HilbertBasis ι' ℝ E, ∀ k, b' k = b (e k) := by
  have hortho : Orthonormal ℝ (fun k ↦ b (e k)) := b.orthonormal.comp e e.injective
  have hspan : ⊤ ≤ (Submodule.span ℝ (Set.range (fun k ↦ b (e k)))).topologicalClosure := by
    have hrange : Set.range (fun k ↦ b (e k)) = Set.range b := by
      ext x
      simp only [Set.mem_range]
      exact ⟨fun ⟨k, hk⟩ ↦ ⟨e k, hk⟩, fun ⟨i, hi⟩ ↦ ⟨e.symm i, by simpa using hi⟩⟩
    rw [hrange, b.dense_span]
  refine ⟨HilbertBasis.mk hortho hspan, fun k ↦ ?_⟩
  rw [HilbertBasis.coe_mk]

private theorem exists_unitOpenCube_eigen_enum {d : ℕ} (hd : 1 ≤ d) :
    ∃ (e : ℕ ≃ (Fin d → ℕ)),
      Monotone (cubeNeumannEigenvalue ∘ e) ∧
      (∀ k, neumannEigenvalue (SpectralBarron.unitOpenCubeOpens d) k =
        cubeNeumannEigenvalue (e k)) ∧
      ∀ lam : ℝ, neumannCounting (SpectralBarron.unitOpenCubeOpens d) lam =
        ({k : Fin d → ℕ | cubeNeumannEigenvalue k < lam}).ncard := by
  have hinf : Infinite (Fin d → ℕ) :=
    Infinite.of_injective (fun n : ℕ ↦ fun _ : Fin d ↦ n) fun _ _ h ↦ congrFun h ⟨0, hd⟩
  obtain ⟨e, he_mono⟩ := @TauCeti.exists_equiv_monotone_comp_of_finite_setOf_le
    (Fin d → ℕ) ℝ hinf _ cubeNeumannEigenvalue finite_setOf_cubeNeumannEigenvalue_le
  have he_tend : Tendsto (cubeNeumannEigenvalue ∘ e) atTop atTop :=
    TauCeti.tendsto_comp_atTop_of_finite_setOf_le finite_setOf_cubeNeumannEigenvalue_le e.injective
  obtain ⟨basis, hb⟩ := exists_reindex_hilbertBasis (SpectralBarron.cosineHilbertBasis d) e
  have hval : ∀ j : ℕ, W1p.value (normCosineModeW1p d (e j)) = basis j := fun j ↦ by
    rw [value_normCosineModeW1p, hb]
  have heig : ∀ (j : ℕ) (v : W1p volume (SpectralBarron.unitOpenCubeOpens d) 2),
      neumannDirichletBilin (SpectralBarron.unitOpenCubeOpens d)
          (normCosineModeW1p d (e j)) v =
        (cubeNeumannEigenvalue ∘ e) j *
          neumannL2Bilin (SpectralBarron.unitOpenCubeOpens d) (normCosineModeW1p d (e j)) v :=
    fun j v ↦ neumannDirichletBilin_normCosineModeW1p d (e j) v
  obtain ⟨hμ, hcnt⟩ := neumannEigenvalue_and_counting_of_hilbertBasis
    he_mono he_tend hval heig
  refine ⟨e, he_mono, hμ, fun lam ↦ ?_⟩
  rw [(hcnt lam).2]
  exact Set.ncard_congr (fun j _ ↦ e j) (fun _ hj ↦ hj) (fun _ _ _ _ h ↦ e.injective h)
    fun k hk ↦ ⟨e.symm k, by simpa using hk, e.apply_symm_apply k⟩

/-- The set of variational Neumann eigenvalues on `(0, 1)^d` (`1 ≤ d`) equals the range of
`cubeNeumannEigenvalue`. -/
theorem range_neumannEigenvalue_unitOpenCube {d : ℕ} (hd : 1 ≤ d) :
    Set.range (neumannEigenvalue (SpectralBarron.unitOpenCubeOpens d)) =
      Set.range (cubeNeumannEigenvalue (d := d)) := by
  obtain ⟨e, _, hμ, _⟩ := exists_unitOpenCube_eigen_enum hd
  ext μ
  simp only [Set.mem_range, hμ]
  exact ⟨fun ⟨j, hj⟩ ↦ ⟨e j, hj⟩, fun ⟨k, hk⟩ ↦ ⟨e.symm k, by simpa using hk⟩⟩

/-- Exact Neumann eigenvalue counting function on `(0, 1)^d` (`1 ≤ d`):
`N^N_{(0, 1)^d}(λ) = #{k : Fin d → ℕ | π² ∑ i, k_i² < λ}`. -/
theorem neumannCounting_unitOpenCube {d : ℕ} (hd : 1 ≤ d) (lam : ℝ) :
    neumannCounting (SpectralBarron.unitOpenCubeOpens d) lam =
      ({k : Fin d → ℕ | cubeNeumannEigenvalue k < lam}).ncard := by
  obtain ⟨_, _, _, hcnt⟩ := exists_unitOpenCube_eigen_enum hd
  exact hcnt lam

/-- The lowest Neumann eigenvalue on `(0, 1)^d` equals `0` for every dimension `d : ℕ`. -/
theorem neumannEigenvalue_unitOpenCube_zero (d : ℕ) :
    neumannEigenvalue (SpectralBarron.unitOpenCubeOpens d) 0 = 0 := by
  refine neumannEigenvalue_zero_eq_zero (SpectralBarron.nonempty_unitOpenCube d) ?_
  rw [SpectralBarron.coe_unitOpenCubeOpens, SpectralBarron.volume_unitOpenCube]
  exact ENNReal.one_lt_top

/-- The first positive variational Neumann eigenvalue on `(0, 1)^d` (`1 ≤ d`) equals `π²`. -/
theorem neumannEigenvalue_unitOpenCube_one {d : ℕ} (hd : 1 ≤ d) :
    neumannEigenvalue (SpectralBarron.unitOpenCubeOpens d) 1 = π ^ 2 := by
  obtain ⟨e, he_mono, hμ, _⟩ := exists_unitOpenCube_eigen_enum hd
  have he0 : e 0 = 0 := by
    have hle : cubeNeumannEigenvalue (e 0) ≤ cubeNeumannEigenvalue (e (e.symm 0)) :=
      he_mono (Nat.zero_le _)
    rw [Equiv.apply_symm_apply, cubeNeumannEigenvalue_zero] at hle
    exact (cubeNeumannEigenvalue_eq_zero_iff (e 0)).mp
      (le_antisymm hle (cubeNeumannEigenvalue_nonneg _))
  have he1_ne : e 1 ≠ 0 := by
    rw [← he0]
    exact e.injective.ne one_ne_zero
  have hlow : π ^ 2 ≤ cubeNeumannEigenvalue (e 1) :=
    pi_sq_le_cubeNeumannEigenvalue_of_ne_zero he1_ne
  let k₁ : Fin d → ℕ := Pi.single ⟨0, hd⟩ 1
  have hk₁_ne : k₁ ≠ 0 := fun h ↦ by
    have h0 := congrFun h ⟨0, hd⟩
    simp [k₁] at h0
  have hk₁_val : cubeNeumannEigenvalue k₁ = π ^ 2 := by
    rw [cubeNeumannEigenvalue_def]
    have hsum : ∑ i : Fin d, (k₁ i : ℝ) ^ 2 = 1 := by
      rw [Finset.sum_eq_single ⟨0, hd⟩]
      · simp [k₁]
      · intro j _ hj; simp [k₁, Pi.single_eq_of_ne hj]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hsum, mul_one]
  have hj₁_pos : 1 ≤ e.symm k₁ := by
    by_contra hlt
    have h0 : e.symm k₁ = 0 := by omega
    apply hk₁_ne
    rw [← e.apply_symm_apply k₁, h0, he0]
  have hhigh : cubeNeumannEigenvalue (e 1) ≤ π ^ 2 := by
    simpa only [Function.comp_apply, Equiv.apply_symm_apply, hk₁_val] using he_mono hj₁_pos
  rw [hμ 1]
  exact le_antisymm hhigh hlow

end UnitCubeSpectrum

/-! ### Section 3: Scaled Cubes `(0, L)^d` -/

section ScaledCubes

/-- The open cube `(0, L)^d` in `EuclideanSpace ℝ (Fin d)`. -/
def cubeOpenBox (d : ℕ) (L : ℝ) : Opens (EuclideanSpace ℝ (Fin d)) :=
  openBox (fun _ : Fin d ↦ (0 : ℝ)) (fun _ ↦ L)

/-- Definitional expansion of `cubeOpenBox`. -/
theorem cubeOpenBox_def (d : ℕ) (L : ℝ) :
    cubeOpenBox d L = openBox (fun _ : Fin d ↦ (0 : ℝ)) (fun _ ↦ L) :=
  rfl

/-- Carrier set of `cubeOpenBox`. -/
@[simp, grind =]
theorem coe_cubeOpenBox (d : ℕ) (L : ℝ) :
    (cubeOpenBox d L : Set (EuclideanSpace ℝ (Fin d))) = {x | ∀ i, 0 < x i ∧ x i < L} := by
  rw [cubeOpenBox_def, coe_openBox]

/-- Membership characterization for `cubeOpenBox`. -/
@[simp, grind =]
theorem mem_cubeOpenBox_iff (d : ℕ) (L : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    x ∈ cubeOpenBox d L ↔ ∀ i, 0 < x i ∧ x i < L := by
  rw [cubeOpenBox_def, mem_openBox_iff]

/-- Every open cube `(0, L)^d` is bounded. -/
theorem isBounded_cubeOpenBox (d : ℕ) (L : ℝ) :
    IsBounded (cubeOpenBox d L : Set (EuclideanSpace ℝ (Fin d))) := by
  rw [cubeOpenBox_def]
  exact isBounded_openBox _ _

/-- For `L > 0`, the open cube `(0, L)^d` is nonempty. -/
theorem nonempty_cubeOpenBox {d : ℕ} {L : ℝ} (hL : 0 < L) :
    (cubeOpenBox d L : Set (EuclideanSpace ℝ (Fin d))).Nonempty := by
  rw [cubeOpenBox_def, nonempty_openBox_iff]
  intro _
  exact hL

/-- For `L > 0`, `cubeOpenBox d L` is the dilation `scaleOpen L hL (unitOpenCubeOpens d)`. -/
theorem scaleOpen_unitOpenCubeOpens (d : ℕ) {L : ℝ} (hL : 0 < L) :
    scaleOpen L hL (SpectralBarron.unitOpenCubeOpens d) = cubeOpenBox d L := by
  ext x
  simp only [SetLike.mem_coe, coe_scaleOpen, SpectralBarron.coe_unitOpenCubeOpens,
    mem_cubeOpenBox_iff, Set.mem_image, SpectralBarron.mem_unitOpenCube_iff]
  constructor
  · rintro ⟨y, hy, rfl⟩ i
    exact ⟨mul_pos hL (hy i).1, mul_lt_of_lt_one_right hL (hy i).2⟩
  · intro hx
    refine ⟨L⁻¹ • x, fun i ↦ ?_, smul_inv_smul₀ hL.ne' x⟩
    change 0 < L⁻¹ * x i ∧ L⁻¹ * x i < 1
    exact ⟨mul_pos (inv_pos.mpr hL) (hx i).1,
      by rw [inv_mul_lt_iff₀ hL, mul_one]; exact (hx i).2⟩

/-- Rellich–Kondrachov compactness of `W^{1,2}((0, L)^d) ↪ L²((0, L)^d)` for all `L > 0`. -/
theorem isCompactOperator_valueL_cubeOpenBox (d : ℕ) {L : ℝ} (hL : 0 < L) :
    IsCompactOperator (W1p.valueL (mu := volume) (Omega := cubeOpenBox d L) (p := 2)) := by
  rw [← scaleOpen_unitOpenCubeOpens d hL]
  exact isCompactOperator_valueL_scaleOpen L hL (isCompactOperator_valueL_unitOpenCube d)

/-- Scaling formula for Neumann eigenvalues on `(0, L)^d`. -/
theorem neumannEigenvalue_cubeOpenBox (d : ℕ) {L : ℝ} (hL : 0 < L) (k : ℕ) :
    neumannEigenvalue (cubeOpenBox d L) k =
      neumannEigenvalue (SpectralBarron.unitOpenCubeOpens d) k / L ^ 2 := by
  rw [← scaleOpen_unitOpenCubeOpens d hL, neumannEigenvalue_scaleOpen]

/-- Exact variational Neumann spectrum on `(0, L)^d` (`1 ≤ d`, `L > 0`). -/
theorem range_neumannEigenvalue_cubeOpenBox {d : ℕ} (hd : 1 ≤ d) {L : ℝ} (hL : 0 < L) :
    Set.range (neumannEigenvalue (cubeOpenBox d L)) =
      Set.range (fun k : Fin d → ℕ ↦ cubeNeumannEigenvalue k / L ^ 2) := by
  have hfun : neumannEigenvalue (cubeOpenBox d L) =
      fun k ↦ neumannEigenvalue (SpectralBarron.unitOpenCubeOpens d) k / L ^ 2 :=
    funext (neumannEigenvalue_cubeOpenBox d hL)
  rw [hfun]
  have hunit := range_neumannEigenvalue_unitOpenCube hd
  ext μ
  simp only [Set.mem_range]
  constructor
  · rintro ⟨j, rfl⟩
    have hj : neumannEigenvalue (SpectralBarron.unitOpenCubeOpens d) j ∈
        Set.range (cubeNeumannEigenvalue (d := d)) := by
      rw [← hunit]
      exact ⟨j, rfl⟩
    obtain ⟨k, hk⟩ := hj
    exact ⟨k, by rw [hk]⟩
  · rintro ⟨k, rfl⟩
    have hk : cubeNeumannEigenvalue k ∈
        Set.range (neumannEigenvalue (SpectralBarron.unitOpenCubeOpens d)) := by
      rw [hunit]
      exact ⟨k, rfl⟩
    obtain ⟨j, hj⟩ := hk
    exact ⟨j, by rw [hj]⟩

/-- Exact Neumann eigenvalue counting function on `(0, L)^d` (`1 ≤ d`, `L > 0`). -/
theorem neumannCounting_cubeOpenBox {d : ℕ} (hd : 1 ≤ d) {L : ℝ} (hL : 0 < L) (lam : ℝ) :
    neumannCounting (cubeOpenBox d L) lam =
      ({k : Fin d → ℕ | cubeNeumannEigenvalue k / L ^ 2 < lam}).ncard := by
  rw [← scaleOpen_unitOpenCubeOpens d hL, neumannCounting_scaleOpen,
    neumannCounting_unitOpenCube hd]
  congr 1
  ext k
  simp only [Set.mem_ofPred_eq, div_lt_iff₀ (sq_pos_of_pos hL), mul_comm lam]

/-- The lowest Neumann eigenvalue on `(0, L)^d` (`L > 0`) equals `0`. -/
theorem neumannEigenvalue_cubeOpenBox_zero (d : ℕ) {L : ℝ} (hL : 0 < L) :
    neumannEigenvalue (cubeOpenBox d L) 0 = 0 := by
  rw [neumannEigenvalue_cubeOpenBox d hL, neumannEigenvalue_unitOpenCube_zero d, zero_div]

/-- The first positive Neumann eigenvalue on `(0, L)^d` (`1 ≤ d`, `L > 0`) equals `π² / L²`. -/
theorem neumannEigenvalue_cubeOpenBox_one {d : ℕ} (hd : 1 ≤ d) {L : ℝ} (hL : 0 < L) :
    neumannEigenvalue (cubeOpenBox d L) 1 = π ^ 2 / L ^ 2 := by
  rw [neumannEigenvalue_cubeOpenBox d hL, neumannEigenvalue_unitOpenCube_one hd]

end ScaledCubes

/-! ### Section 4: Classical Scaled Cosine Modes and Planar Square Specialization -/

section ClassicalModesAndSquare

/-- Classical scaled multidimensional Neumann cosine eigenmode on `(0, L)^d`:
`x ↦ SpectralBarron.cosineMode k (L⁻¹ • x) = ∏ i, cos (π k_i x_i / L)`. -/
def cubeCosineMode {d : ℕ} (L : ℝ) (k : Fin d → ℕ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  SpectralBarron.cosineMode k (L⁻¹ • x)

/-- Definitional expansion of `cubeCosineMode`. -/
theorem cubeCosineMode_def {d : ℕ} (L : ℝ) (k : Fin d → ℕ) :
    cubeCosineMode L k = fun x ↦ SpectralBarron.cosineMode k (L⁻¹ • x) :=
  rfl

/-- Pointwise evaluation of `cubeCosineMode`. -/
@[simp, grind =]
theorem cubeCosineMode_apply {d : ℕ} (L : ℝ) (k : Fin d → ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    cubeCosineMode L k x = SpectralBarron.cosineMode k (L⁻¹ • x) :=
  rfl

/-- Product formula `cubeCosineMode L k x = ∏ i, cos (π k_i x_i / L)`. -/
theorem cubeCosineMode_eq_prod {d : ℕ} (L : ℝ) (k : Fin d → ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    cubeCosineMode L k x = ∏ i : Fin d, Real.cos (π * (k i : ℝ) * x i / L) := by
  rw [cubeCosineMode_apply, SpectralBarron.cosineMode_apply]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp only [PiLp.smul_apply, smul_eq_mul, div_eq_mul_inv]
  ring_nf

/-- The zero-frequency scaled cosine mode is identically `1`. -/
@[grind =]
theorem cubeCosineMode_zero {d : ℕ} (L : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    cubeCosineMode L (0 : Fin d → ℕ) x = 1 := by
  simp [cubeCosineMode_apply]

/-- Every scaled cosine mode evaluates to `1` at the origin. -/
@[grind =]
theorem cubeCosineMode_apply_zero {d : ℕ} (L : ℝ) (k : Fin d → ℕ) :
    cubeCosineMode L k 0 = 1 := by
  simp [cubeCosineMode_apply]

/-- Every scaled cosine mode `cubeCosineMode L k` is globally `C^∞`. -/
theorem contDiff_cubeCosineMode {d : ℕ} (L : ℝ) (k : Fin d → ℕ) :
    ContDiff ℝ ∞ (cubeCosineMode L k) := by
  let T : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    L⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))
  have hfun : cubeCosineMode L k = SpectralBarron.cosineMode k ∘ T := by
    ext x
    rfl
  rw [hfun]
  exact (SpectralBarron.contDiff_cosineMode k).comp T.contDiff

/-- Exact pointwise Euclidean Laplacian of `cubeCosineMode L k`:
`Δ (cubeCosineMode L k) x = -(cubeNeumannEigenvalue k / L²) * cubeCosineMode L k x`. -/
theorem laplacian_cubeCosineMode {d : ℕ} (L : ℝ) (k : Fin d → ℕ)
    (x : EuclideanSpace ℝ (Fin d)) :
    Δ (cubeCosineMode L k) x = -(cubeNeumannEigenvalue k / L ^ 2) * cubeCosineMode L k x := by
  rw [cubeCosineMode_def, TauCeti.laplacian_comp_smul_right L⁻¹ (SpectralBarron.cosineMode k)]
  dsimp only
  rw [SpectralBarron.laplacian_cosineMode, smul_eq_mul, cubeNeumannEigenvalue_def, inv_pow]
  ring

private theorem hasDerivAt_cubeCosineMode_update {d : ℕ} (L : ℝ) (k : Fin d → ℕ)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) (s : ℝ) :
    HasDerivAt
      (fun t : ℝ ↦ cubeCosineMode L k (WithLp.toLp 2 (Function.update x.ofLp i t)))
      (-(π * (k i : ℝ)) *
        (∏ j ∈ Finset.univ.erase i, Real.cos (π * (k j : ℝ) * (L⁻¹ * x j))) *
          Real.sin (π * (k i : ℝ) * (L⁻¹ * s)) * L⁻¹) s := by
  have hfun : (fun t : ℝ ↦ cubeCosineMode L k (WithLp.toLp 2 (Function.update x.ofLp i t))) =
      fun t : ℝ ↦
        SpectralBarron.cosineMode k
          (WithLp.toLp 2 (Function.update (L⁻¹ • x).ofLp i (L⁻¹ * t))) := by
    ext t
    rw [cubeCosineMode_apply]
    congr 1
    apply WithLp.ofLp_injective
    ext j
    by_cases hji : j = i
    · subst hji; simp
    · simp [hji]
  rw [hfun]
  have hlin : HasDerivAt (fun t : ℝ ↦ L⁻¹ * t) L⁻¹ s := by
    simpa only [mul_one] using (hasDerivAt_id' s).const_mul L⁻¹
  have hcos := (SpectralBarron.hasDerivAt_cosineMode_update k (L⁻¹ • x) i (L⁻¹ * s)).comp s hlin
  refine hcos.congr_deriv ?_
  have hprod : ∏ j ∈ Finset.univ.erase i, Real.cos (π * (k j : ℝ) * (L⁻¹ • x) j) =
      ∏ j ∈ Finset.univ.erase i, Real.cos (π * (k j : ℝ) * (L⁻¹ * x j)) :=
    Finset.prod_congr rfl fun j _ ↦ by simp
  rw [hprod]

/-- Homogeneous Neumann boundary derivative of `cubeCosineMode L k` on the face `x_i = 0`. -/
theorem deriv_cubeCosineMode_update_zero {d : ℕ} (L : ℝ) (k : Fin d → ℕ)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    deriv (fun s : ℝ ↦ cubeCosineMode L k (WithLp.toLp 2 (Function.update x.ofLp i s))) 0 = 0 := by
  rw [(hasDerivAt_cubeCosineMode_update L k x i 0).deriv]
  simp

/-- Homogeneous Neumann boundary derivative of `cubeCosineMode L k` on the face `x_i = L`. -/
theorem deriv_cubeCosineMode_update_end {d : ℕ} (L : ℝ) (k : Fin d → ℕ)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    deriv (fun s : ℝ ↦ cubeCosineMode L k (WithLp.toLp 2 (Function.update x.ofLp i s))) L = 0 := by
  rw [(hasDerivAt_cubeCosineMode_update L k x i L).deriv]
  by_cases hL : L = 0
  · simp [hL]
  · simp [hL, mul_comm π _, Real.sin_nat_mul_pi]

/-- Interior positivity (nontriviality) witness for `cubeCosineMode L k` on `(0, L)^d`. -/
theorem exists_mem_cubeOpenBox_cubeCosineMode_pos {d : ℕ} {L : ℝ} (hL : 0 < L)
    (k : Fin d → ℕ) :
    ∃ x ∈ (cubeOpenBox d L : Set (EuclideanSpace ℝ (Fin d))), 0 < cubeCosineMode L k x := by
  let x₀ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun i ↦ L / (2 * ((k i : ℝ) + 1))
  refine ⟨x₀, ?_, ?_⟩
  · rw [SetLike.mem_coe, mem_cubeOpenBox_iff]
    intro i
    have hden1 : (0 : ℝ) < 2 * ((k i : ℝ) + 1) := by positivity
    have hden2 : (1 : ℝ) < 2 * ((k i : ℝ) + 1) := by
      have hk0 : (0 : ℝ) ≤ k i := Nat.cast_nonneg _
      linarith
    change 0 < L / (2 * ((k i : ℝ) + 1)) ∧ L / (2 * ((k i : ℝ) + 1)) < L
    exact ⟨div_pos hL hden1, div_lt_self hL hden2⟩
  · rw [cubeCosineMode_eq_prod]
    refine Finset.prod_pos fun i _ ↦ Real.cos_pos_of_mem_Ioo ?_
    have hden : (0 : ℝ) < (k i : ℝ) + 1 := by positivity
    have harg : π * (k i : ℝ) * x₀ i / L = ((k i : ℝ) / ((k i : ℝ) + 1)) * (π / 2) := by
      change π * (k i : ℝ) * (L / (2 * ((k i : ℝ) + 1))) / L = _
      field_simp [hL.ne']
    rw [harg]
    have hlt1 : (k i : ℝ) / ((k i : ℝ) + 1) < 1 := (div_lt_one hden).mpr (by linarith)
    have hnn : 0 ≤ (k i : ℝ) / ((k i : ℝ) + 1) := by positivity
    exact ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩

/-- Exact `L²((0, L)^d)` inner product of scaled cosine modes `cubeCosineMode L j` and
`cubeCosineMode L k`. -/
theorem setIntegral_cubeOpenBox_cubeCosineMode_mul {d : ℕ} {L : ℝ} (hL : 0 < L)
    (j k : Fin d → ℕ) :
    ∫ x in (cubeOpenBox d L : Set (EuclideanSpace ℝ (Fin d))),
        cubeCosineMode L j x * cubeCosineMode L k x =
      if j = k then
        L ^ d * (2 : ℝ)⁻¹ ^ (Finset.univ.filter (fun i : Fin d ↦ j i ≠ 0)).card
      else 0 := by
  have hsmul := Measure.integral_comp_smul_of_nonneg (μ := volume)
    (fun y ↦ (cubeOpenBox d L : Set _).indicator
      (fun z ↦ cubeCosineMode L j z * cubeCosineMode L k z) y) L (hR := hL.le)
  rw [finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul] at hsmul
  have hpre : (fun x : EuclideanSpace ℝ (Fin d) ↦ (cubeOpenBox d L : Set _).indicator
        (fun z ↦ cubeCosineMode L j z * cubeCosineMode L k z) (L • x)) =
      (SpectralBarron.unitOpenCube d).indicator
        (fun x ↦ SpectralBarron.cosineMode j x * SpectralBarron.cosineMode k x) := by
    funext x
    have hmem : L • x ∈ (cubeOpenBox d L : Set _) ↔ x ∈ SpectralBarron.unitOpenCube d := by
      rw [← scaleOpen_unitOpenCubeOpens d hL, coe_scaleOpen, Set.mem_image]
      exact ⟨fun ⟨y, hy, hyx⟩ ↦ (smul_right_injective _ hL.ne' hyx) ▸ hy,
        fun hx ↦ ⟨x, hx, rfl⟩⟩
    by_cases hx : x ∈ SpectralBarron.unitOpenCube d
    · have hLx : L • x ∈ (cubeOpenBox d L : Set _) := hmem.mpr hx
      rw [Set.indicator_of_mem hLx, Set.indicator_of_mem hx, cubeCosineMode_apply,
        cubeCosineMode_apply, inv_smul_smul₀ hL.ne']
    · have hLx : L • x ∉ (cubeOpenBox d L : Set _) := fun h ↦ hx (hmem.mp h)
      rw [Set.indicator_of_notMem hLx, Set.indicator_of_notMem hx]
  rw [hpre, integral_indicator (SpectralBarron.isOpen_unitOpenCube d).measurableSet,
    integral_indicator (cubeOpenBox d L).isOpen.measurableSet] at hsmul
  have hpow : L ^ d ≠ 0 := (pow_pos hL d).ne'
  have heq : ∫ x in (cubeOpenBox d L : Set _), cubeCosineMode L j x * cubeCosineMode L k x =
      L ^ d * ∫ x in SpectralBarron.unitOpenCube d,
        SpectralBarron.cosineMode j x * SpectralBarron.cosineMode k x := by
    calc ∫ x in (cubeOpenBox d L : Set _), cubeCosineMode L j x * cubeCosineMode L k x
        = L ^ d * ((L ^ d)⁻¹ *
            ∫ x in (cubeOpenBox d L : Set _), cubeCosineMode L j x * cubeCosineMode L k x) := by
          field_simp [hpow]
      _ = L ^ d * ∫ x in SpectralBarron.unitOpenCube d,
            SpectralBarron.cosineMode j x * SpectralBarron.cosineMode k x := by rw [← hsmul]
  rw [heq, SpectralBarron.setIntegral_unitOpenCube_cosineMode_mul]
  split_ifs <;> simp

/-- Exact characterization of the variational Neumann spectrum on the planar square `(0, L)^2`:
`μ ∈ range (neumannEigenvalue (cubeOpenBox 2 L)) ↔ ∃ m n : ℕ, μ = (m² + n²) π² / L²`. -/
theorem mem_range_neumannEigenvalue_square_iff {L : ℝ} (hL : 0 < L) (μ : ℝ) :
    μ ∈ Set.range (neumannEigenvalue (cubeOpenBox 2 L)) ↔
      ∃ m n : ℕ, μ = ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * π ^ 2 / L ^ 2 := by
  rw [range_neumannEigenvalue_cubeOpenBox (by omega : 1 ≤ 2) hL]
  simp only [Set.mem_range, cubeNeumannEigenvalue_def, Fin.sum_univ_two]
  constructor
  · rintro ⟨k, rfl⟩
    refine ⟨k 0, k 1, by ring⟩
  · rintro ⟨m, n, rfl⟩
    refine ⟨![m, n], by simp; ring⟩

/-- Separated product expression for a planar square Neumann cosine mode `cubeCosineMode L ![m, n]`.
-/
theorem squareCosineMode_eq (L : ℝ) (m n : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    cubeCosineMode L ![m, n] x =
      Real.cos (π * (m : ℝ) * x 0 / L) * Real.cos (π * (n : ℝ) * x 1 / L) := by
  rw [cubeCosineMode_eq_prod, Fin.prod_univ_two]
  simp

/-- Exact pointwise Euclidean Laplacian of the planar square cosine mode `cubeCosineMode L ![m, n]`.
-/
theorem laplacian_squareCosineMode (L : ℝ) (m n : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    Δ (cubeCosineMode L ![m, n]) x =
      -(((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * π ^ 2 / L ^ 2) * cubeCosineMode L ![m, n] x := by
  rw [laplacian_cubeCosineMode, cubeNeumannEigenvalue_def, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  ring_nf

/-- Homogeneous Neumann boundary derivative on the left edge `x_0 = 0` of `[0, L]^2`. -/
theorem deriv_squareCosineMode_fst_zero (L : ℝ) (m n : ℕ) (y : ℝ) :
    deriv (fun t : ℝ ↦ cubeCosineMode L ![m, n] (WithLp.toLp 2 ![t, y])) 0 = 0 := by
  have hfun : (fun t : ℝ ↦ cubeCosineMode L ![m, n] (WithLp.toLp 2 ![t, y])) =
      fun t : ℝ ↦
        cubeCosineMode L ![m, n]
          (WithLp.toLp 2 (Function.update (WithLp.toLp 2 ![0, y]).ofLp 0 t)) := by
    ext t; congr 2; ext i; fin_cases i <;> simp
  rw [hfun]
  exact deriv_cubeCosineMode_update_zero L ![m, n] (WithLp.toLp 2 ![0, y]) 0

/-- Homogeneous Neumann boundary derivative on the right edge `x_0 = L` of `[0, L]^2`. -/
theorem deriv_squareCosineMode_fst_end (L : ℝ) (m n : ℕ) (y : ℝ) :
    deriv (fun t : ℝ ↦ cubeCosineMode L ![m, n] (WithLp.toLp 2 ![t, y])) L = 0 := by
  have hfun : (fun t : ℝ ↦ cubeCosineMode L ![m, n] (WithLp.toLp 2 ![t, y])) =
      fun t : ℝ ↦
        cubeCosineMode L ![m, n]
          (WithLp.toLp 2 (Function.update (WithLp.toLp 2 ![0, y]).ofLp 0 t)) := by
    ext t; congr 2; ext i; fin_cases i <;> simp
  rw [hfun]
  exact deriv_cubeCosineMode_update_end L ![m, n] (WithLp.toLp 2 ![0, y]) 0

/-- Homogeneous Neumann boundary derivative on the bottom edge `x_1 = 0` of `[0, L]^2`. -/
theorem deriv_squareCosineMode_snd_zero (L : ℝ) (m n : ℕ) (x : ℝ) :
    deriv (fun t : ℝ ↦ cubeCosineMode L ![m, n] (WithLp.toLp 2 ![x, t])) 0 = 0 := by
  have hfun : (fun t : ℝ ↦ cubeCosineMode L ![m, n] (WithLp.toLp 2 ![x, t])) =
      fun t : ℝ ↦
        cubeCosineMode L ![m, n]
          (WithLp.toLp 2 (Function.update (WithLp.toLp 2 ![x, 0]).ofLp 1 t)) := by
    ext t; congr 2; ext i; fin_cases i <;> simp
  rw [hfun]
  exact deriv_cubeCosineMode_update_zero L ![m, n] (WithLp.toLp 2 ![x, 0]) 1

/-- Homogeneous Neumann boundary derivative on the top edge `x_1 = L` of `[0, L]^2`. -/
theorem deriv_squareCosineMode_snd_end (L : ℝ) (m n : ℕ) (x : ℝ) :
    deriv (fun t : ℝ ↦ cubeCosineMode L ![m, n] (WithLp.toLp 2 ![x, t])) L = 0 := by
  have hfun : (fun t : ℝ ↦ cubeCosineMode L ![m, n] (WithLp.toLp 2 ![x, t])) =
      fun t : ℝ ↦
        cubeCosineMode L ![m, n]
          (WithLp.toLp 2 (Function.update (WithLp.toLp 2 ![x, 0]).ofLp 1 t)) := by
    ext t; congr 2; ext i; fin_cases i <;> simp
  rw [hfun]
  exact deriv_cubeCosineMode_update_end L ![m, n] (WithLp.toLp 2 ![x, 0]) 1

/-- Positive `[0, 2]^2` witness: the `(1, 2)` mode eigenvalue `5 * π² / 4` belongs to the
variational Neumann spectrum of `(0, 2)^2`. -/
theorem mem_range_neumannEigenvalue_square_two_1_2 :
    5 * π ^ 2 / 4 ∈ Set.range (neumannEigenvalue (cubeOpenBox 2 2)) := by
  rw [mem_range_neumannEigenvalue_square_iff (by norm_num : (0 : ℝ) < 2)]
  refine ⟨1, 2, by norm_num⟩

/-- Positive `[0, 2]^2` witness: the `(1, 2)` cosine mode satisfies
`Δ u = -(5 * π² / 4) * u`. -/
theorem laplacian_squareCosineMode_two_1_2 (x : EuclideanSpace ℝ (Fin 2)) :
    Δ (cubeCosineMode 2 ![1, 2]) x = -(5 * π ^ 2 / 4) * cubeCosineMode 2 ![1, 2] x := by
  rw [laplacian_squareCosineMode]
  norm_num

/-- Positive `[0, 2]^2` witness: lowest Neumann eigenvalue `μ_0((0, 2)^2) = 0`. -/
theorem neumannEigenvalue_square_two_zero :
    neumannEigenvalue (cubeOpenBox 2 2) 0 = 0 :=
  neumannEigenvalue_cubeOpenBox_zero 2 (by norm_num : (0 : ℝ) < 2)

/-- Positive `[0, 2]^2` witness: first positive Neumann eigenvalue / spectral gap
`μ_1((0, 2)^2) = π² / 4`. -/
theorem neumannEigenvalue_square_two_one :
    neumannEigenvalue (cubeOpenBox 2 2) 1 = π ^ 2 / 4 := by
  rw [neumannEigenvalue_cubeOpenBox_one (by omega : 1 ≤ 2) (by norm_num : (0 : ℝ) < 2)]
  norm_num

end ClassicalModesAndSquare

end NeumannSpectrum
