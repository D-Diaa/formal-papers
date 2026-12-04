/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.ArchimedeanSiegelMeasure
public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.SArithmeticReduction
public import PaperLib.Algebra.KTheory.GarlandSiegel.SteinbergBarComplex

import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Projective Haar Dominance and Reverse Gram–Schmidt Box Volumes on $\mathrm{SL}_N(\mathbb{K})$

Develops under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`) the topological,
Haar-comparison, and reverse Gram–Schmidt row-box volume bounds on archimedean special linear groups
`SL_N(ℝ)` and `SL_N(ℂ)`:

1. **Projective Map, Matrix Norm Envelopes, and Special-Linear Siegel Sets**:
   defines `projSL`, `matNorm`, `slEnv`, and `siegelSL`, establishing nonnegativity, compactness of
   bounded norm boxes, local compactness, and second countability of `SL_N(𝕜)`.
2. **Haar Measure Dominance over `Dynamics.pglExplicitHaar`**:
   constructs Borel Haar pushforwards from `SL_N(ℝ)` (summed across the involutive sign coset) and
   `SL_N(ℂ)` onto `PGL_N(𝕜)`, bounding `μ K` on every compact set `K ⊆ SL_N(𝕜)` by a constant
   multiple of `Dynamics.pglExplicitHaar 𝕜 N (projSL 𝕜 N '' K)`.
3. **Reverse Gram–Schmidt Row-Box Fibration (`gsBox`)**:
   defines `toEuc` and `gsBox`, proves Borel measurability `meas_gsBox`, iterated Fubini Haar bound
   `pi_gsBox_le`, and reverse-row Iwasawa inclusion `rev_mem_gsBox`, accompanied by
   `ground_haar_box`.
-/

public noncomputable section

open Filter Function InnerProductSpace MeasureTheory Set Topology
open PaperLib.Algebra.KTheory.GarlandSiegel.SteinbergBarComplex
open scoped BigOperators ENNReal InnerProductSpace Matrix MatrixGroups NNReal Pointwise

namespace PaperLib.Algebra.KTheory.GarlandSiegel.ProjectiveHaarBox

universe u

/-! ### 1. Projective Map, Matrix Norm Envelope, Topology, and Path-Connectedness -/

/-- Canonical group homomorphism `SL_N(R) →* PGL_N(R)` (`\label{def:gs-phb-carriers}`). -/
@[expose]
def projSL (R : Type u) [CommRing R] (N : ℕ) :
    Matrix.SpecialLinearGroup (Fin N) R →* PGL(N, R) :=
  (Matrix.ProjGenLinGroup.mk (n := Fin N) (R := R)).comp Matrix.SpecialLinearGroup.toGL

/-- Evaluation formula for `projSL` (`\label{def:gs-phb-carriers}`). -/
@[simp]
theorem projSL_apply {R : Type u} [CommRing R] {N : ℕ}
    (g : Matrix.SpecialLinearGroup (Fin N) R) :
    projSL R N g = Matrix.ProjGenLinGroup.mk g.toGL :=
  rfl

/-- Entrywise `ℓ¹` matrix norm `∑_{i, j} ‖g_{i j}‖` on `SL_N(𝕜)`
(`\label{def:gs-phb-carriers}`). -/
@[expose]
def matNorm {𝕜 : Type u} [NormedField 𝕜] {N : ℕ}
    (g : Matrix.SpecialLinearGroup (Fin N) 𝕜) : ℝ :=
  ∑ i : Fin N, ∑ j : Fin N, ‖g.1 i j‖

/-- Explicit sum formula for `matNorm` (`\label{def:gs-phb-carriers}`). -/
theorem matNorm_def {𝕜 : Type u} [NormedField 𝕜] {N : ℕ}
    (g : Matrix.SpecialLinearGroup (Fin N) 𝕜) :
    matNorm g = ∑ i : Fin N, ∑ j : Fin N, ‖g.1 i j‖ :=
  rfl

/-- Nonnegativity `0 ≤ matNorm g` (`\label{def:gs-phb-carriers}`). -/
theorem matNorm_nonneg {𝕜 : Type u} [NormedField 𝕜] {N : ℕ}
    (g : Matrix.SpecialLinearGroup (Fin N) 𝕜) :
    0 ≤ matNorm g :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _

/-- Identity evaluation `matNorm (1 : SL_N(𝕜)) = N` (`\label{def:gs-phb-carriers}`). -/
@[simp]
theorem matNorm_one {𝕜 : Type u} [NormedField 𝕜] (N : ℕ) :
    matNorm (1 : Matrix.SpecialLinearGroup (Fin N) 𝕜) = (N : ℝ) := by
  have hcoe : (1 : Matrix.SpecialLinearGroup (Fin N) 𝕜).1 = 1 := rfl
  rw [matNorm_def, hcoe]
  have hrow : ∀ i : Fin N,
      (∑ j : Fin N, ‖(1 : Matrix (Fin N) (Fin N) 𝕜) i j‖) = 1 := fun i ↦ by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      rw [Matrix.one_apply_ne hji.symm, norm_zero]
    · intro hi
      exact False.elim (hi (Finset.mem_univ i))
  simp_rw [hrow]
  simp

/-- Symmetric bi-norm envelope `matNorm g * matNorm g⁻¹` on `SL_N(𝕜)`
(`\label{def:gs-phb-carriers}`). -/
@[expose]
def slEnv {𝕜 : Type u} [NormedField 𝕜] {N : ℕ}
    (g : Matrix.SpecialLinearGroup (Fin N) 𝕜) : ℝ :=
  matNorm g * matNorm g⁻¹

/-- Explicit product formula for `slEnv` (`\label{def:gs-phb-carriers}`). -/
theorem slEnv_def {𝕜 : Type u} [NormedField 𝕜] {N : ℕ}
    (g : Matrix.SpecialLinearGroup (Fin N) 𝕜) :
    slEnv g = matNorm g * matNorm g⁻¹ :=
  rfl

/-- Nonnegativity `0 ≤ slEnv g` (`\label{def:gs-phb-carriers}`). -/
theorem slEnv_nonneg {𝕜 : Type u} [NormedField 𝕜] {N : ℕ}
    (g : Matrix.SpecialLinearGroup (Fin N) 𝕜) :
    0 ≤ slEnv g :=
  mul_nonneg (matNorm_nonneg g) (matNorm_nonneg g⁻¹)

/-- Inversion symmetry `slEnv g⁻¹ = slEnv g` (`\label{def:gs-phb-carriers}`). -/
@[simp]
theorem slEnv_inv {𝕜 : Type u} [NormedField 𝕜] {N : ℕ}
    (g : Matrix.SpecialLinearGroup (Fin N) 𝕜) :
    slEnv g⁻¹ = slEnv g := by
  unfold slEnv
  rw [inv_inv, mul_comm]

/-- Archimedean Siegel subset `{g : SL_N(𝕜) | g.toGL ∈ Dynamics.siegelSetGL 𝕜 N c₀ M}`
(`\label{def:gs-phb-carriers}`). -/
@[expose]
def siegelSL (𝕜 : Type*) [RCLike 𝕜] (N : ℕ) (c₀ M : ℝ) :
    Set (Matrix.SpecialLinearGroup (Fin N) 𝕜) :=
  {g | g.toGL ∈ Dynamics.siegelSetGL 𝕜 N c₀ M}

/-- Membership unfolding for `siegelSL` (`\label{def:gs-phb-carriers}`). -/
@[simp]
theorem mem_siegelSL {𝕜 : Type*} [RCLike 𝕜] {N : ℕ} {c₀ M : ℝ}
    {g : Matrix.SpecialLinearGroup (Fin N) 𝕜} :
    g ∈ siegelSL 𝕜 N c₀ M ↔ g.toGL ∈ Dynamics.siegelSetGL 𝕜 N c₀ M :=
  Iff.rfl

/-- Local compactness of `SL_N(𝕜)` over any `[RCLike 𝕜]` (`\label{prop:gs-phb-top}`). -/
theorem locCompact_sl (𝕜 : Type*) [RCLike 𝕜] (N : ℕ) :
    LocallyCompactSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜) := by
  have _ : LocallyCompactSpace (Matrix (Fin N) (Fin N) 𝕜) := Pi.locallyCompactSpace_of_finite
  exact Matrix.SpecialLinearGroup.isClosedEmbedding_val.locallyCompactSpace

/-- Second countability of `SL_N(𝕜)` over any `[RCLike 𝕜]` (`\label{prop:gs-phb-top}`). -/
theorem secCount_sl (𝕜 : Type*) [RCLike 𝕜] (N : ℕ) :
    SecondCountableTopology (Matrix.SpecialLinearGroup (Fin N) 𝕜) := by
  have _ : SecondCountableTopology (Matrix (Fin N) (Fin N) 𝕜) :=
    inferInstanceAs (SecondCountableTopology (Fin N → Fin N → 𝕜))
  exact Matrix.SpecialLinearGroup.isClosedEmbedding_val.isInducing.secondCountableTopology

/-- Compactness of entry-bounded boxes `{g : SL_N(𝕜) | ∀ i j, ‖g.1 i j‖ ≤ R}`
(`\label{prop:gs-phb-top}`). -/
theorem compact_slBox (𝕜 : Type*) [RCLike 𝕜] (N : ℕ) (R : ℝ) :
    IsCompact {g : Matrix.SpecialLinearGroup (Fin N) 𝕜 | ∀ i j : Fin N, ‖g.1 i j‖ ≤ R} := by
  let B : Set (Matrix (Fin N) (Fin N) 𝕜) :=
    Set.univ.pi fun _ ↦ Set.univ.pi fun _ ↦ Metric.closedBall (0 : 𝕜) R
  have hB : IsCompact B :=
    isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_closedBall (0 : 𝕜) R
  let S : Set (Matrix.SpecialLinearGroup (Fin N) 𝕜) := Subtype.val ⁻¹' B
  have hS_cl : IsClosed S :=
    hB.isClosed.preimage Matrix.SpecialLinearGroup.isClosedEmbedding_val.continuous
  have hS_cp : IsCompact S :=
    Matrix.SpecialLinearGroup.isClosedEmbedding_val.isInducing.isCompact_iff.mpr
      (hB.of_isClosed_subset
        (Matrix.SpecialLinearGroup.isClosedEmbedding_val.isClosedMap _ hS_cl)
        (Set.image_preimage_subset _ _))
  have hEq : {g : Matrix.SpecialLinearGroup (Fin N) 𝕜 | ∀ i j : Fin N, ‖g.1 i j‖ ≤ R} = S := by
    ext g
    constructor
    · intro hg i _ j _
      simpa [Metric.mem_closedBall, dist_zero_right] using hg i j
    · intro hg i j
      simpa [Metric.mem_closedBall, dist_zero_right] using hg i trivial j trivial
  exact hEq ▸ hS_cp

/-! ### 2. Properness of `projSL` and Haar Dominance over `Dynamics.pglExplicitHaar` -/

/-- Continuity of `projSL 𝕜 N` (`\label{prop:gs-phb-haar}`). -/
theorem cont_projSL (𝕜 : Type*) [RCLike 𝕜] (N : ℕ) :
    Continuous (projSL 𝕜 N) :=
  Dynamics.continuous_specialLinearGroup_toPGL

private theorem compact_pre_proj {𝕜 : Type*} [RCLike 𝕜] {N : ℕ} (hN : 1 ≤ N)
    {K : Set PGL(N, 𝕜)} (hK : IsCompact K) :
    IsCompact (projSL 𝕜 N ⁻¹' K) := by
  have _ : LocallyCompactSpace (Matrix (Fin N) (Fin N) 𝕜) := Pi.locallyCompactSpace_of_finite
  have _ : LocallyCompactSpace (GL (Fin N) 𝕜) :=
    Units.isClosedEmbedding_embedProduct.locallyCompactSpace
  let π : GL (Fin N) 𝕜 →* PGL(N, 𝕜) := Matrix.ProjGenLinGroup.mk
  have hπ_open : IsOpenQuotientMap π :=
    QuotientGroup.isOpenQuotientMap_mk (N := Subgroup.center (GL (Fin N) 𝕜))
  have hcov : ∀ x ∈ K, ∃ C : Set (GL (Fin N) 𝕜), IsCompact C ∧ x ∈ π '' interior C := by
    intro x _
    obtain ⟨g, rfl⟩ := Matrix.ProjGenLinGroup.mk_surjective x
    obtain ⟨C, hC_cp, hC_nh⟩ := exists_compact_mem_nhds g
    exact ⟨C, hC_cp, ⟨g, mem_interior_iff_mem_nhds.mpr hC_nh, rfl⟩⟩
  choose C hC_cp hC_mem using hcov
  have hK_cov : K ⊆ ⋃ x : K, π '' interior (C x.1 x.2) :=
    fun x hx ↦ Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hC_mem x hx⟩
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun x : K ↦ π '' interior (C x.1 x.2))
    (fun _ ↦ hπ_open.isOpenMap _ isOpen_interior) hK_cov
  let C₀ : Set (GL (Fin N) 𝕜) := ⋃ x ∈ t, C x.1 x.2
  have hC₀_cp : IsCompact C₀ := t.isCompact_biUnion fun x _ ↦ hC_cp x.1 x.2
  have hK_sub : K ⊆ π '' C₀ := ht.trans (Set.iUnion₂_subset fun x hx ↦
    Set.image_mono (interior_subset.trans
      (Set.subset_biUnion_of_mem (u := fun y : K ↦ C y.1 y.2) hx)))
  by_cases hC₀_emp : C₀ = ∅
  · have hK_emp : K = ∅ := Set.subset_empty_iff.mp (by simpa [hC₀_emp] using hK_sub)
    simp [hK_emp]
  · obtain ⟨g_min, _, hg_min_le⟩ :=
      hC₀_cp.exists_isMinOn (Set.nonempty_iff_ne_empty.mpr hC₀_emp)
        (continuous_norm.comp (continuous_id.matrix_det.comp Units.continuous_val)).continuousOn
    set δ : ℝ := ‖(g_min : Matrix (Fin N) (Fin N) 𝕜).det‖
    have hδ_pos : 0 < δ :=
      norm_pos_iff.mpr (isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp g_min.isUnit))
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    set R_sc : ℝ := (1 / δ) ^ ((N : ℝ)⁻¹)
    have hM_cp : IsCompact (Units.val '' C₀) := hC₀_cp.image Units.continuous_val
    have hfn_cont : Continuous (fun A : Matrix (Fin N) (Fin N) 𝕜 ↦
        ∑ a : Fin N, ∑ b : Fin N, ‖A a b‖) := by
      fun_prop
    obtain ⟨B_ent, hB_ent⟩ := hM_cp.exists_bound_of_continuousOn hfn_cont.continuousOn
    let R_tot : ℝ := max (R_sc * max B_ent 0) 0
    refine (compact_slBox 𝕜 N R_tot).of_isClosed_subset
      (hK.isClosed.preimage (cont_projSL 𝕜 N)) fun g hg i j ↦ ?_
    obtain ⟨g₀, hg₀, hπeq⟩ := hK_sub hg
    obtain ⟨c, hzg⟩ := Matrix.ProjGenLinGroup.mk_eq_mk_iff.mp hπeq
    have hg_eq : g.1 = (c : 𝕜) • (g₀ : Matrix (Fin N) (Fin N) 𝕜) := by
      have h1 := congrArg Units.val hzg.symm
      rw [Units.val_mul] at h1
      ext a b
      have h2 := congrFun (congrFun h1 a) b
      simpa [Matrix.GeneralLinearGroup.scalar, Matrix.mul_diagonal, mul_comm] using h2
    have hdet1 : ‖g.1.det‖ = 1 := by rw [g.2, norm_one]
    have hdet_eq : (1 : ℝ) = ‖(c : 𝕜)‖ ^ N * ‖(g₀ : Matrix (Fin N) (Fin N) 𝕜).det‖ := by
      rw [← hdet1, hg_eq, Matrix.det_smul, Fintype.card_fin, norm_mul, norm_pow]
    have hc_pow : ‖(c : 𝕜)‖ ^ N ≤ 1 / δ := by
      rw [le_div_iff₀ hδ_pos]
      calc ‖(c : 𝕜)‖ ^ N * δ
          ≤ ‖(c : 𝕜)‖ ^ N * ‖(g₀ : Matrix (Fin N) (Fin N) 𝕜).det‖ :=
            mul_le_mul_of_nonneg_left (hg_min_le hg₀) (by positivity)
        _ = 1 := hdet_eq.symm
    have hc_le : ‖(c : 𝕜)‖ ≤ R_sc := by
      have h1 := Real.rpow_le_rpow (by positivity) hc_pow (inv_nonneg.mpr hN_pos.le)
      rwa [← Real.rpow_natCast ‖(c : 𝕜)‖ N, ← Real.rpow_mul (norm_nonneg _),
        mul_inv_cancel₀ hN_pos.ne', Real.rpow_one] at h1
    have hij_le : ‖(g₀ : Matrix (Fin N) (Fin N) 𝕜) i j‖ ≤ max B_ent 0 := by
      have hsum_le : (∑ a : Fin N, ∑ b : Fin N, ‖(g₀ : Matrix (Fin N) (Fin N) 𝕜) a b‖) ≤ B_ent :=
        (le_abs_self _).trans
          (by simpa [Real.norm_eq_abs] using hB_ent (g₀ : Matrix (Fin N) (Fin N) 𝕜) ⟨g₀, hg₀, rfl⟩)
      have hsingle : ‖(g₀ : Matrix (Fin N) (Fin N) 𝕜) i j‖ ≤
          ∑ a : Fin N, ∑ b : Fin N, ‖(g₀ : Matrix (Fin N) (Fin N) 𝕜) a b‖ :=
        (Finset.single_le_sum (fun b _ ↦ norm_nonneg _) (Finset.mem_univ j)).trans
          (Finset.single_le_sum (fun a _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
            (Finset.mem_univ i))
      exact (hsingle.trans hsum_le).trans (le_max_left _ _)
    rw [hg_eq, Matrix.smul_apply, norm_smul]
    exact (mul_le_mul hc_le hij_le (norm_nonneg _) (by positivity)).trans (le_max_left _ _)

private theorem surj_proj_cpx {N : ℕ} (hN : 1 ≤ N) :
    Function.Surjective (projSL ℂ N) := by
  intro y
  obtain ⟨g₀, rfl⟩ := Matrix.ProjGenLinGroup.mk_surjective y
  have hz : (g₀ : Matrix (Fin N) (Fin N) ℂ).det ≠ 0 :=
    isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp g₀.isUnit)
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let c : ℂ := Complex.exp (-Complex.log (g₀ : Matrix (Fin N) (Fin N) ℂ).det / (N : ℂ))
  have hcN : c ^ N = ((g₀ : Matrix (Fin N) (Fin N) ℂ).det)⁻¹ := by
    dsimp [c]
    have hexp_eq : (N : ℂ) * (-Complex.log (g₀ : Matrix (Fin N) (Fin N) ℂ).det / (N : ℂ)) =
        -Complex.log (g₀ : Matrix (Fin N) (Fin N) ℂ).det := by
      field_simp [hN0]
    rw [← Complex.exp_nat_mul, hexp_eq, Complex.exp_neg, Complex.exp_log hz]
  have hc0 : c ≠ 0 := Complex.exp_ne_zero _
  let g : Matrix.SpecialLinearGroup (Fin N) ℂ :=
    ⟨c • (g₀ : Matrix (Fin N) (Fin N) ℂ), by
      rw [Matrix.det_smul, Fintype.card_fin, hcN, inv_mul_cancel₀ hz]⟩
  refine ⟨g, ?_⟩
  rw [projSL_apply]
  refine Matrix.ProjGenLinGroup.mk_eq_mk_iff.mpr ⟨Units.mk0 c⁻¹ (inv_ne_zero hc0), ?_⟩
  apply Units.ext
  apply Matrix.ext
  intro i j
  have hg_coe : (g.toGL : Matrix (Fin N) (Fin N) ℂ) = g.1 := rfl
  rw [Units.val_mul, hg_coe, Matrix.GeneralLinearGroup.coe_scalar,
    Matrix.scalar_apply, Matrix.mul_diagonal]
  change c * (g₀ : Matrix (Fin N) (Fin N) ℂ) i j * c⁻¹ = (g₀ : Matrix (Fin N) (Fin N) ℂ) i j
  rw [mul_comm c _, mul_inv_cancel_right₀ hc0]

private def signFlip {N : ℕ} (hN : 1 ≤ N) : GL (Fin N) ℝ :=
  TauCeti.diagGL (fun i : Fin N ↦ if i = ⟨0, hN⟩ then (-1 : ℝˣ) else 1)

private theorem signFlip_sq {N : ℕ} (hN : 1 ≤ N) :
    signFlip hN * signFlip hN = 1 := by
  apply Units.ext
  ext i j
  simp only [signFlip, Units.val_mul, TauCeti.diagGL_coe, Matrix.diagonal_mul_diagonal,
    Units.val_one]
  by_cases hij : i = j
  · subst hij
    by_cases hi0 : i = ⟨0, hN⟩
    · simp [hi0]
    · simp [hi0]
  · simp [hij]

private theorem signFlip_det {N : ℕ} (hN : 1 ≤ N) :
    (signFlip hN : Matrix (Fin N) (Fin N) ℝ).det = -1 := by
  let i₀ : Fin N := ⟨0, hN⟩
  rw [signFlip, TauCeti.diagGL_coe, Matrix.det_diagonal]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
  have hrest : (∏ j ∈ Finset.univ.erase i₀,
      ((if j = i₀ then (-1 : ℝˣ) else 1 : ℝˣ) : ℝ)) = 1 :=
    Finset.prod_eq_one fun j hj ↦ by simp [(Finset.mem_erase.mp hj).1]
  change ((if i₀ = i₀ then (-1 : ℝˣ) else 1 : ℝˣ) : ℝ) *
      (∏ j ∈ Finset.univ.erase i₀, ((if j = i₀ then (-1 : ℝˣ) else 1 : ℝˣ) : ℝ)) = -1
  rw [hrest, mul_one]
  simp

private theorem signFlip_invol {N : ℕ} (hN : 1 ≤ N)
    (A : Matrix (Fin N) (Fin N) ℝ) :
    (signFlip hN : Matrix _ _ ℝ) *
      ((signFlip hN : Matrix _ _ ℝ) * A * (signFlip hN : Matrix _ _ ℝ)) *
      (signFlip hN : Matrix _ _ ℝ) = A := by
  have hsq : (signFlip hN : Matrix (Fin N) (Fin N) ℝ) *
      (signFlip hN : Matrix (Fin N) (Fin N) ℝ) = 1 :=
    congrArg Units.val (signFlip_sq hN)
  calc (signFlip hN : Matrix _ _ ℝ) *
          ((signFlip hN : Matrix _ _ ℝ) * A * (signFlip hN : Matrix _ _ ℝ)) *
          (signFlip hN : Matrix _ _ ℝ)
      = ((signFlip hN : Matrix _ _ ℝ) * (signFlip hN : Matrix _ _ ℝ)) * A *
          ((signFlip hN : Matrix _ _ ℝ) * (signFlip hN : Matrix _ _ ℝ)) := by
        simp only [Matrix.mul_assoc]
    _ = A := by rw [hsq, Matrix.one_mul, Matrix.mul_one]

private def signConj {N : ℕ} (hN : 1 ≤ N) :
    Matrix.SpecialLinearGroup (Fin N) ℝ ≃* Matrix.SpecialLinearGroup (Fin N) ℝ where
  toFun g :=
    ⟨(signFlip hN : Matrix (Fin N) (Fin N) ℝ) * g.1 * (signFlip hN : Matrix (Fin N) (Fin N) ℝ), by
      rw [Matrix.det_mul, Matrix.det_mul, signFlip_det hN, g.2]
      ring⟩
  invFun g :=
    ⟨(signFlip hN : Matrix (Fin N) (Fin N) ℝ) * g.1 * (signFlip hN : Matrix (Fin N) (Fin N) ℝ), by
      rw [Matrix.det_mul, Matrix.det_mul, signFlip_det hN, g.2]
      ring⟩
  left_inv g := Subtype.ext (signFlip_invol hN g.1)
  right_inv g := Subtype.ext (signFlip_invol hN g.1)
  map_mul' a b := by
    have hsq : (signFlip hN : Matrix (Fin N) (Fin N) ℝ) *
        (signFlip hN : Matrix (Fin N) (Fin N) ℝ) = 1 :=
      congrArg Units.val (signFlip_sq hN)
    apply Subtype.ext
    change (signFlip hN : Matrix _ _ ℝ) * (a.1 * b.1) * (signFlip hN : Matrix _ _ ℝ) =
      ((signFlip hN : Matrix _ _ ℝ) * a.1 * (signFlip hN : Matrix _ _ ℝ)) *
        ((signFlip hN : Matrix _ _ ℝ) * b.1 * (signFlip hN : Matrix _ _ ℝ))
    calc (signFlip hN : Matrix _ _ ℝ) * (a.1 * b.1) * (signFlip hN : Matrix _ _ ℝ)
        = (signFlip hN : Matrix _ _ ℝ) * a.1 * 1 * b.1 * (signFlip hN : Matrix _ _ ℝ) := by
          simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = ((signFlip hN : Matrix _ _ ℝ) * a.1 * (signFlip hN : Matrix _ _ ℝ)) *
            ((signFlip hN : Matrix _ _ ℝ) * b.1 * (signFlip hN : Matrix _ _ ℝ)) := by
          rw [← hsq]
          simp only [Matrix.mul_assoc]

private theorem cont_signConj {N : ℕ} (hN : 1 ≤ N) :
    Continuous (signConj hN) := by
  refine Continuous.subtype_mk ?_ _
  exact (continuous_const.mul Matrix.SpecialLinearGroup.isClosedEmbedding_val.continuous).mul
    continuous_const

private theorem pgl_real_cases {N : ℕ} (hN : 1 ≤ N) (y : PGL(N, ℝ)) :
    (∃ g : Matrix.SpecialLinearGroup (Fin N) ℝ, projSL ℝ N g = y) ∨
      ∃ g : Matrix.SpecialLinearGroup (Fin N) ℝ,
        projSL ℝ N g * Matrix.ProjGenLinGroup.mk (signFlip hN) = y := by
  obtain ⟨g₀, rfl⟩ := Matrix.ProjGenLinGroup.mk_surjective y
  have hdet_ne : (g₀ : Matrix (Fin N) (Fin N) ℝ).det ≠ 0 :=
    isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp g₀.isUnit)
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rcases lt_or_gt_of_ne hdet_ne with hneg | hpos
  · right
    let g₁ : GL (Fin N) ℝ := g₀ * signFlip hN
    have hpos₁ : 0 < (g₁ : Matrix (Fin N) (Fin N) ℝ).det := by
      change 0 < ((g₀ : Matrix (Fin N) (Fin N) ℝ) * (signFlip hN : Matrix _ _ ℝ)).det
      rw [Matrix.det_mul, signFlip_det hN]
      linarith
    let c : ℝ := Real.exp (-Real.log (g₁ : Matrix (Fin N) (Fin N) ℝ).det / (N : ℝ))
    have hc_pos : 0 < c := Real.exp_pos _
    have hcN : c ^ N = ((g₁ : Matrix (Fin N) (Fin N) ℝ).det)⁻¹ := by
      dsimp [c]
      have hexp_eq : (N : ℝ) * (-Real.log (g₁ : Matrix (Fin N) (Fin N) ℝ).det / (N : ℝ)) =
          -Real.log (g₁ : Matrix (Fin N) (Fin N) ℝ).det := by
        field_simp [hN0]
      rw [← Real.exp_nat_mul, hexp_eq, Real.exp_neg, Real.exp_log hpos₁]
    let g : Matrix.SpecialLinearGroup (Fin N) ℝ :=
      ⟨c • (g₁ : Matrix (Fin N) (Fin N) ℝ), by
        rw [Matrix.det_smul, Fintype.card_fin, hcN, inv_mul_cancel₀ hpos₁.ne']⟩
    refine ⟨g, ?_⟩
    have hproj : projSL ℝ N g = Matrix.ProjGenLinGroup.mk g₁ := by
      rw [projSL_apply]
      refine Matrix.ProjGenLinGroup.mk_eq_mk_iff.mpr ⟨Units.mk0 c⁻¹ (inv_ne_zero hc_pos.ne'), ?_⟩
      apply Units.ext
      apply Matrix.ext
      intro i j
      have hg_coe : (g.toGL : Matrix (Fin N) (Fin N) ℝ) = g.1 := rfl
      rw [Units.val_mul, hg_coe, Matrix.GeneralLinearGroup.coe_scalar,
        Matrix.scalar_apply, Matrix.mul_diagonal]
      change c * (g₁ : Matrix (Fin N) (Fin N) ℝ) i j * c⁻¹ = (g₁ : Matrix (Fin N) (Fin N) ℝ) i j
      rw [mul_comm c _, mul_inv_cancel_right₀ hc_pos.ne']
    have hmul_assoc : g₁ * signFlip hN = g₀ * (signFlip hN * signFlip hN) := by
      dsimp [g₁]
      exact mul_assoc _ _ _
    rw [hproj, ← map_mul, hmul_assoc, signFlip_sq hN, mul_one]
  · left
    let c : ℝ := Real.exp (-Real.log (g₀ : Matrix (Fin N) (Fin N) ℝ).det / (N : ℝ))
    have hc_pos : 0 < c := Real.exp_pos _
    have hcN : c ^ N = ((g₀ : Matrix (Fin N) (Fin N) ℝ).det)⁻¹ := by
      dsimp [c]
      have hexp_eq : (N : ℝ) * (-Real.log (g₀ : Matrix (Fin N) (Fin N) ℝ).det / (N : ℝ)) =
          -Real.log (g₀ : Matrix (Fin N) (Fin N) ℝ).det := by
        field_simp [hN0]
      rw [← Real.exp_nat_mul, hexp_eq, Real.exp_neg, Real.exp_log hpos]
    let g : Matrix.SpecialLinearGroup (Fin N) ℝ :=
      ⟨c • (g₀ : Matrix (Fin N) (Fin N) ℝ), by
        rw [Matrix.det_smul, Fintype.card_fin, hcN, inv_mul_cancel₀ hpos.ne']⟩
    refine ⟨g, ?_⟩
    rw [projSL_apply]
    refine Matrix.ProjGenLinGroup.mk_eq_mk_iff.mpr ⟨Units.mk0 c⁻¹ (inv_ne_zero hc_pos.ne'), ?_⟩
    apply Units.ext
    apply Matrix.ext
    intro i j
    have hg_coe : (g.toGL : Matrix (Fin N) (Fin N) ℝ) = g.1 := rfl
    rw [Units.val_mul, hg_coe, Matrix.GeneralLinearGroup.coe_scalar,
      Matrix.scalar_apply, Matrix.mul_diagonal]
    change c * (g₀ : Matrix (Fin N) (Fin N) ℝ) i j * c⁻¹ = (g₀ : Matrix (Fin N) (Fin N) ℝ) i j
    rw [mul_comm c _, mul_inv_cancel_right₀ hc_pos.ne']

private theorem map_sign_haar {N : ℕ} (hN : 1 ≤ N)
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℝ)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) ℝ)]
    (μ : Measure (Matrix.SpecialLinearGroup (Fin N) ℝ)) [μ.IsHaarMeasure] :
    μ.map (signConj hN) = μ := by
  have _ : LocallyCompactSpace (Matrix.SpecialLinearGroup (Fin N) ℝ) := locCompact_sl ℝ N
  have _ : SecondCountableTopology (Matrix.SpecialLinearGroup (Fin N) ℝ) := secCount_sl ℝ N
  let φ : Matrix.SpecialLinearGroup (Fin N) ℝ ≃ₜ Matrix.SpecialLinearGroup (Fin N) ℝ :=
    { toEquiv := (signConj hN).toEquiv
      continuous_toFun := cont_signConj hN
      continuous_invFun := cont_signConj hN }
  have _ : (μ.map φ).IsHaarMeasure :=
    { toIsMulLeftInvariant := ⟨fun g ↦ by
        ext s hs
        have hmul1 : Measurable (fun x : Matrix.SpecialLinearGroup (Fin N) ℝ ↦ g * x) :=
          (continuous_const.mul continuous_id).measurable
        have hmul2 : Measurable (fun x : Matrix.SpecialLinearGroup (Fin N) ℝ ↦ φ.symm g * x) :=
          (continuous_const.mul continuous_id).measurable
        rw [Measure.map_apply hmul1 hs,
          Measure.map_apply φ.continuous.measurable (hs.preimage hmul1),
          Measure.map_apply φ.continuous.measurable hs]
        have hpre : φ ⁻¹' ((g * ·) ⁻¹' s) = (φ.symm g * ·) ⁻¹' (φ ⁻¹' s) := by
          ext x
          simp only [Set.mem_preimage]
          change g * signConj hN x ∈ s ↔ signConj hN ((signConj hN).symm g * x) ∈ s
          rw [map_mul, (signConj hN).apply_symm_apply]
        rw [hpre, ← Measure.map_apply hmul2 (hs.preimage φ.continuous.measurable),
          map_mul_left_eq_self μ (φ.symm g)]⟩
      toIsFiniteMeasureOnCompacts := ⟨fun K hK ↦ by
        rw [Measure.map_apply φ.continuous.measurable hK.isClosed.measurableSet]
        exact (φ.isCompact_preimage.mpr hK).measure_lt_top⟩
      toIsOpenPosMeasure := ⟨fun U hU hUne ↦ by
        rw [Measure.map_apply φ.continuous.measurable hU.measurableSet]
        exact (hU.preimage φ.continuous).measure_ne_zero μ (hUne.preimage φ.surjective)⟩ }
  set α : ℝ≥0 := Measure.haarScalarFactor (μ.map φ) μ
  have hsmul : μ.map φ = α • μ :=
    Measure.isMulLeftInvariant_eq_smul_of_regular (μ.map φ) μ
  have hinv_map : (μ.map φ).map φ = μ := by
    rw [Measure.map_map φ.continuous.measurable φ.continuous.measurable]
    have hid : (φ ∘ φ : Matrix.SpecialLinearGroup (Fin N) ℝ → _) = id :=
      funext fun g ↦ (signConj hN).left_inv g
    rw [hid, Measure.map_id]
  have hmap_smul : (α • μ).map φ = α • (μ.map φ) := by
    ext s hs
    rw [Measure.map_apply φ.continuous.measurable hs, smul_apply, smul_apply,
      Measure.map_apply φ.continuous.measurable hs]
  have hsq_meas : μ = (α * α) • μ := by
    calc μ = (μ.map φ).map φ := hinv_map.symm
      _ = (α • μ).map φ := by rw [hsmul]
      _ = α • (μ.map φ) := hmap_smul
      _ = α • (α • μ) := by rw [hsmul]
      _ = (α * α) • μ := smul_smul α α μ
  obtain ⟨K₀, hK₀_cp, hK₀_nh⟩ := exists_compact_mem_nhds (1 : Matrix.SpecialLinearGroup (Fin N) ℝ)
  have hK₀_pos : 0 < μ K₀ :=
    lt_of_lt_of_le
      (pos_iff_ne_zero.mpr (isOpen_interior.measure_ne_zero μ
        ⟨1, mem_interior_iff_mem_nhds.mpr hK₀_nh⟩))
      (measure_mono interior_subset)
  have hK₀_lt : μ K₀ < ⊤ := hK₀_cp.measure_lt_top
  have heval : (1 : ℝ≥0∞) * μ K₀ = ((α * α : ℝ≥0) : ℝ≥0∞) * μ K₀ := by
    rw [one_mul]
    conv_lhs => rw [hsq_meas]
    simp [ENNReal.smul_def]
  have hα_sq : ((α * α : ℝ≥0) : ℝ≥0∞) = 1 :=
    (ENNReal.mul_left_inj hK₀_pos.ne' hK₀_lt.ne).mp heval.symm
  have hα_real : (α : ℝ) * (α : ℝ) = 1 := by
    have hnn : α * α = 1 := ENNReal.coe_inj.mp hα_sq
    exact_mod_cast hnn
  have hα1 : α = 1 := by
    ext
    change (α : ℝ) = 1
    have hα_nn : (0 : ℝ) ≤ (α : ℝ) := NNReal.coe_nonneg α
    nlinarith [hα_nn]
  have hφ_eq : (signConj hN : Matrix.SpecialLinearGroup (Fin N) ℝ → _) = φ := rfl
  rw [hφ_eq, hsmul, hα1, one_smul]

/-- Haar measure dominance of `SL_N(ℝ)` over `Dynamics.pglExplicitHaar ℝ N` (`1 ≤ N`)
(`\label{prop:gs-phb-haar}`). -/
theorem haar_pgl_real {N : ℕ} (hN : 1 ≤ N)
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℝ)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) ℝ)]
    [MeasurableSpace (GL (Fin N) ℝ)] [BorelSpace (GL (Fin N) ℝ)]
    [MeasurableSpace PGL(N, ℝ)] [BorelSpace PGL(N, ℝ)]
    (μ : Measure (Matrix.SpecialLinearGroup (Fin N) ℝ)) [μ.IsHaarMeasure] :
    ∃ C : ℝ≥0, ∀ K : Set (Matrix.SpecialLinearGroup (Fin N) ℝ),
      IsCompact K → μ K ≤ C * Dynamics.pglExplicitHaar ℝ N (projSL ℝ N '' K) := by
  have _ : LocallyCompactSpace (Matrix.SpecialLinearGroup (Fin N) ℝ) := locCompact_sl ℝ N
  have _ : SecondCountableTopology (Matrix.SpecialLinearGroup (Fin N) ℝ) := secCount_sl ℝ N
  let δ : PGL(N, ℝ) := Matrix.ProjGenLinGroup.mk (signFlip hN)
  have hδ_sq : δ * δ = 1 := by
    dsimp [δ]
    rw [← map_mul, signFlip_sq hN, map_one]
  let f₁ : Matrix.SpecialLinearGroup (Fin N) ℝ →* PGL(N, ℝ) := projSL ℝ N
  let f₂ : Matrix.SpecialLinearGroup (Fin N) ℝ → PGL(N, ℝ) := fun g ↦ f₁ g * δ
  have hf₁ : Continuous f₁ := cont_projSL ℝ N
  have hf₂ : Continuous f₂ := hf₁.mul continuous_const
  let ν : Measure PGL(N, ℝ) := μ.map f₁ + μ.map f₂
  have hconj_rel : ∀ g : Matrix.SpecialLinearGroup (Fin N) ℝ,
      δ * f₁ g = f₂ (signConj hN g) := fun g ↦ by
    change Matrix.ProjGenLinGroup.mk (signFlip hN) * projSL ℝ N g =
      projSL ℝ N (signConj hN g) * Matrix.ProjGenLinGroup.mk (signFlip hN)
    rw [projSL_apply, projSL_apply, ← map_mul, ← map_mul]
    congr 1
    apply Units.ext
    have hsq : (signFlip hN : Matrix (Fin N) (Fin N) ℝ) *
        (signFlip hN : Matrix (Fin N) (Fin N) ℝ) = 1 :=
      congrArg Units.val (signFlip_sq hN)
    change (signFlip hN : Matrix (Fin N) (Fin N) ℝ) * g.1 =
      ((signFlip hN : Matrix (Fin N) (Fin N) ℝ) * g.1 *
        (signFlip hN : Matrix (Fin N) (Fin N) ℝ)) *
      (signFlip hN : Matrix (Fin N) (Fin N) ℝ)
    rw [Matrix.mul_assoc _ (signFlip hN : Matrix (Fin N) (Fin N) ℝ), hsq, Matrix.mul_one]
  have _ : ν.IsHaarMeasure :=
    { toIsMulLeftInvariant := ⟨fun p ↦ by
        ext E hE
        have hp_meas : Measurable (fun x : PGL(N, ℝ) ↦ p * x) :=
          (continuous_const.mul continuous_id).measurable
        rw [Measure.map_apply hp_meas hE]
        dsimp [ν]
        rw [add_apply, add_apply,
          Measure.map_apply hf₁.measurable (hE.preimage hp_meas),
          Measure.map_apply hf₂.measurable (hE.preimage hp_meas),
          Measure.map_apply hf₁.measurable hE,
          Measure.map_apply hf₂.measurable hE]
        rcases pgl_real_cases hN p with ⟨g₀, rfl⟩ | ⟨g₀, rfl⟩
        · have hp1 : f₁ ⁻¹' ((fun x ↦ f₁ g₀ * x) ⁻¹' E) = (fun x ↦ g₀ * x) ⁻¹' (f₁ ⁻¹' E) := by
            ext x
            simp [map_mul]
          have hp2 : f₂ ⁻¹' ((fun x ↦ f₁ g₀ * x) ⁻¹' E) = (fun x ↦ g₀ * x) ⁻¹' (f₂ ⁻¹' E) := by
            ext x
            simp only [Set.mem_preimage]
            change f₁ g₀ * (f₁ x * δ) ∈ E ↔ f₁ (g₀ * x) * δ ∈ E
            rw [map_mul, mul_assoc]
          rw [hp1, hp2, measure_preimage_mul, measure_preimage_mul]
        · have hp1 : f₁ ⁻¹' ((fun x ↦ (f₁ g₀ * δ) * x) ⁻¹' E) =
              (signConj hN) ⁻¹' ((fun x ↦ g₀ * x) ⁻¹' (f₂ ⁻¹' E)) := by
            ext x
            simp only [Set.mem_preimage]
            change (f₁ g₀ * δ) * f₁ x ∈ E ↔ f₁ (g₀ * signConj hN x) * δ ∈ E
            rw [mul_assoc, hconj_rel x]
            dsimp [f₂]
            rw [← mul_assoc, ← map_mul]
          have hp2 : f₂ ⁻¹' ((fun x ↦ (f₁ g₀ * δ) * x) ⁻¹' E) =
              (signConj hN) ⁻¹' ((fun x ↦ g₀ * x) ⁻¹' (f₁ ⁻¹' E)) := by
            ext x
            simp only [Set.mem_preimage]
            change (f₁ g₀ * δ) * (f₁ x * δ) ∈ E ↔ f₁ (g₀ * signConj hN x) ∈ E
            calc (f₁ g₀ * δ) * (f₁ x * δ) ∈ E
                ↔ f₁ g₀ * (δ * f₁ x) * δ ∈ E := by simp only [mul_assoc]
              _ ↔ f₁ g₀ * (f₁ (signConj hN x) * δ) * δ ∈ E := by rw [hconj_rel x]
              _ ↔ f₁ (g₀ * signConj hN x) * (δ * δ) ∈ E := by
                  rw [map_mul]
                  simp only [mul_assoc]
              _ ↔ f₁ (g₀ * signConj hN x) ∈ E := by rw [hδ_sq, mul_one]
          have hmap_sc := map_sign_haar hN μ
          have hmul_meas : Measurable (fun x : Matrix.SpecialLinearGroup (Fin N) ℝ ↦ g₀ * x) :=
            (continuous_const_mul g₀).measurable
          have hm1 : μ ((signConj hN) ⁻¹' ((fun x ↦ g₀ * x) ⁻¹' (f₂ ⁻¹' E))) = μ (f₂ ⁻¹' E) := by
            rw [← Measure.map_apply (cont_signConj hN).measurable
              ((hE.preimage hf₂.measurable).preimage hmul_meas), hmap_sc, measure_preimage_mul]
          have hm2 : μ ((signConj hN) ⁻¹' ((fun x ↦ g₀ * x) ⁻¹' (f₁ ⁻¹' E))) = μ (f₁ ⁻¹' E) := by
            rw [← Measure.map_apply (cont_signConj hN).measurable
              ((hE.preimage hf₁.measurable).preimage hmul_meas), hmap_sc, measure_preimage_mul]
          rw [hp1, hp2, hm1, hm2, add_comm]⟩
      toIsFiniteMeasureOnCompacts := ⟨fun K hK ↦ by
        have hK_meas : MeasurableSet K := hK.isClosed.measurableSet
        dsimp [ν]
        rw [add_apply, Measure.map_apply hf₁.measurable hK_meas,
          Measure.map_apply hf₂.measurable hK_meas]
        have hcp1 : IsCompact (f₁ ⁻¹' K) := compact_pre_proj hN hK
        have hKδ : IsCompact ((· * δ) ⁻¹' K) := by
          have heq : (· * δ) ⁻¹' K = (· * δ) '' K := by
            ext y
            simp only [Set.mem_preimage, Set.mem_image]
            refine ⟨fun hy ↦ ⟨y * δ, hy, by rw [mul_assoc, hδ_sq, mul_one]⟩, ?_⟩
            rintro ⟨z, hz, rfl⟩
            rwa [mul_assoc, hδ_sq, mul_one]
          rw [heq]
          exact hK.image (continuous_id.mul continuous_const)
        have hcp2 : IsCompact (f₂ ⁻¹' K) := compact_pre_proj hN hKδ
        exact ENNReal.add_lt_top.mpr ⟨hcp1.measure_lt_top, hcp2.measure_lt_top⟩⟩
      toIsOpenPosMeasure := ⟨fun U hU ⟨y, hy⟩ ↦ by
        dsimp [ν]
        rw [add_apply, Measure.map_apply hf₁.measurable hU.measurableSet,
          Measure.map_apply hf₂.measurable hU.measurableSet]
        rcases pgl_real_cases hN y with ⟨g₀, rfl⟩ | ⟨g₀, rfl⟩
        · have hpos := (hU.preimage hf₁).measure_ne_zero μ ⟨g₀, hy⟩
          exact ne_of_gt (lt_of_lt_of_le (pos_iff_ne_zero.mpr hpos) le_self_add)
        · have hpos := (hU.preimage hf₂).measure_ne_zero μ ⟨g₀, hy⟩
          exact ne_of_gt (lt_of_lt_of_le (pos_iff_ne_zero.mpr hpos) le_add_self)⟩ }
  have _ : (Dynamics.pglExplicitHaar ℝ N).IsHaarMeasure :=
    Dynamics.pglExplicitHaar_isHaarMeasure_real hN
  set c_sc : ℝ≥0 := Measure.haarScalarFactor ν (Dynamics.pglExplicitHaar ℝ N)
  refine ⟨c_sc, fun K hK ↦ ?_⟩
  have hsmul : ν = c_sc • Dynamics.pglExplicitHaar ℝ N :=
    Measure.isMulLeftInvariant_eq_smul_of_regular ν (Dynamics.pglExplicitHaar ℝ N)
  have himg_meas : MeasurableSet (projSL ℝ N '' K) := (hK.image hf₁).isClosed.measurableSet
  have hν_eval : ν (projSL ℝ N '' K) =
      (c_sc : ℝ≥0∞) * Dynamics.pglExplicitHaar ℝ N (projSL ℝ N '' K) := by
    have h1 := congrArg (fun m : Measure PGL(N, ℝ) ↦ m (projSL ℝ N '' K)) hsmul
    rw [smul_apply, ENNReal.smul_def, smul_eq_mul] at h1
    exact h1
  calc μ K ≤ μ (projSL ℝ N ⁻¹' (projSL ℝ N '' K)) :=
        measure_mono (Set.subset_preimage_image (projSL ℝ N) K)
    _ = (μ.map f₁) (projSL ℝ N '' K) := (Measure.map_apply hf₁.measurable himg_meas).symm
    _ ≤ ν (projSL ℝ N '' K) := le_self_add
    _ = (c_sc : ℝ≥0∞) * Dynamics.pglExplicitHaar ℝ N (projSL ℝ N '' K) := hν_eval

/-- Haar measure dominance of `SL_N(ℂ)` over `Dynamics.pglExplicitHaar ℂ N` (`1 ≤ N`)
(`\label{prop:gs-phb-haar}`). -/
theorem haar_pgl_cpx {N : ℕ} (hN : 1 ≤ N)
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℂ)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) ℂ)]
    [MeasurableSpace (GL (Fin N) ℂ)] [BorelSpace (GL (Fin N) ℂ)]
    [MeasurableSpace PGL(N, ℂ)] [BorelSpace PGL(N, ℂ)]
    (μ : Measure (Matrix.SpecialLinearGroup (Fin N) ℂ)) [μ.IsHaarMeasure] :
    ∃ C : ℝ≥0, ∀ K : Set (Matrix.SpecialLinearGroup (Fin N) ℂ),
      IsCompact K → μ K ≤ C * Dynamics.pglExplicitHaar ℂ N (projSL ℂ N '' K) := by
  have _ : LocallyCompactSpace (Matrix.SpecialLinearGroup (Fin N) ℂ) := locCompact_sl ℂ N
  have _ : SecondCountableTopology (Matrix.SpecialLinearGroup (Fin N) ℂ) := secCount_sl ℂ N
  let f : Matrix.SpecialLinearGroup (Fin N) ℂ →* PGL(N, ℂ) := projSL ℂ N
  have hf : Continuous f := cont_projSL ℂ N
  have hsurj : Function.Surjective f := surj_proj_cpx hN
  let ν : Measure PGL(N, ℂ) := μ.map f
  have _ : ν.IsHaarMeasure :=
    { toIsMulLeftInvariant := ⟨fun p ↦ by
        obtain ⟨g₀, rfl⟩ := hsurj p
        ext E hE
        have hp_meas : Measurable (fun x : PGL(N, ℂ) ↦ f g₀ * x) :=
          (continuous_const_mul (f g₀)).measurable
        rw [Measure.map_apply hp_meas hE,
          Measure.map_apply hf.measurable (hE.preimage hp_meas),
          Measure.map_apply hf.measurable hE]
        have hpre : f ⁻¹' ((fun x ↦ f g₀ * x) ⁻¹' E) = (fun x ↦ g₀ * x) ⁻¹' (f ⁻¹' E) := by
          ext x
          simp [map_mul]
        rw [hpre, measure_preimage_mul]⟩
      toIsFiniteMeasureOnCompacts := ⟨fun K hK ↦ by
        rw [Measure.map_apply hf.measurable hK.isClosed.measurableSet]
        exact (compact_pre_proj hN hK).measure_lt_top⟩
      toIsOpenPosMeasure := ⟨fun U hU ⟨y, hy⟩ ↦ by
        obtain ⟨g₀, rfl⟩ := hsurj y
        rw [Measure.map_apply hf.measurable hU.measurableSet]
        exact (hU.preimage hf).measure_ne_zero μ ⟨g₀, hy⟩⟩ }
  have _ : (Dynamics.pglExplicitHaar ℂ N).IsHaarMeasure :=
    Dynamics.pglExplicitHaar_isHaarMeasure_complex hN
  set c_sc : ℝ≥0 := Measure.haarScalarFactor ν (Dynamics.pglExplicitHaar ℂ N)
  refine ⟨c_sc, fun K hK ↦ ?_⟩
  have hsmul : ν = c_sc • Dynamics.pglExplicitHaar ℂ N :=
    Measure.isMulLeftInvariant_eq_smul_of_regular ν (Dynamics.pglExplicitHaar ℂ N)
  have himg_meas : MeasurableSet (projSL ℂ N '' K) := (hK.image hf).isClosed.measurableSet
  have hν_eval : ν (projSL ℂ N '' K) =
      (c_sc : ℝ≥0∞) * Dynamics.pglExplicitHaar ℂ N (projSL ℂ N '' K) := by
    have h1 := congrArg (fun m : Measure PGL(N, ℂ) ↦ m (projSL ℂ N '' K)) hsmul
    rw [smul_apply, ENNReal.smul_def, smul_eq_mul] at h1
    exact h1
  calc μ K ≤ μ (projSL ℂ N ⁻¹' (projSL ℂ N '' K)) :=
        measure_mono (Set.subset_preimage_image (projSL ℂ N) K)
    _ = ν (projSL ℂ N '' K) := (Measure.map_apply hf.measurable himg_meas).symm
    _ = (c_sc : ℝ≥0∞) * Dynamics.pglExplicitHaar ℂ N (projSL ℂ N '' K) := hν_eval

/-! ### 3. Reverse Gram–Schmidt Row-Box Fibration (`gsBox`) -/

/-- Coordinate coercion `(Fin n → 𝕜) → EuclideanSpace 𝕜 (Fin n)`
(`\label{def:gs-phb-gsbox}`). -/
@[expose]
def toEuc {𝕜 : Type*} {n : ℕ} (v : Fin n → 𝕜) :
    EuclideanSpace 𝕜 (Fin n) :=
  (WithLp.equiv 2 (Fin n → 𝕜)).symm v

/-- Evaluation `(toEuc v).ofLp = v` (`\label{def:gs-phb-gsbox}`). -/
@[simp]
theorem toEuc_ofLp {𝕜 : Type*} {n : ℕ} (v : Fin n → 𝕜) :
    (toEuc v).ofLp = v :=
  rfl

private theorem meas_toEuc {𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜]
    {n : ℕ} : Measurable (toEuc (𝕜 := 𝕜) (n := n)) :=
  (PiLp.homeomorph 2 fun _ : Fin n ↦ 𝕜).symm.continuous.measurable

private theorem meas_gs_coord {𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜]
    [BorelSpace 𝕜] {n r : ℕ} (j : Fin r) :
    Measurable (fun v : Fin r → (Fin n → 𝕜) ↦
      gramSchmidt 𝕜 (fun i ↦ toEuc (v i)) j) := by
  suffices ∀ (k : ℕ) (hk : k < r),
      Measurable (fun v : Fin r → (Fin n → 𝕜) ↦
        gramSchmidt 𝕜 (fun i ↦ toEuc (v i)) ⟨k, hk⟩) from this j.1 j.2
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro hk
    let j : Fin r := ⟨k, hk⟩
    have hEq : (fun v : Fin r → (Fin n → 𝕜) ↦ gramSchmidt 𝕜 (fun i ↦ toEuc (v i)) j) =
        fun v ↦ toEuc (v j) - ∑ i ∈ Finset.Iio j,
          (⟪gramSchmidt 𝕜 (fun l ↦ toEuc (v l)) i, toEuc (v j)⟫_𝕜 /
            (‖gramSchmidt 𝕜 (fun l ↦ toEuc (v l)) i‖ : 𝕜) ^ 2) •
          gramSchmidt 𝕜 (fun l ↦ toEuc (v l)) i := by
      funext v
      exact eq_sub_of_add_eq (gramSchmidt_def'' 𝕜 (fun l ↦ toEuc (v l)) j).symm
    rw [hEq]
    refine (meas_toEuc.comp (measurable_pi_apply j)).sub ?_
    refine Finset.measurable_sum (Finset.Iio j) fun i hi_mem ↦ ?_
    have hi := ih i.1 (Fin.lt_def.mp (Finset.mem_Iio.mp hi_mem)) i.2
    have hinner : Measurable fun v : Fin r → (Fin n → 𝕜) ↦
        ⟪gramSchmidt 𝕜 (fun l ↦ toEuc (v l)) i, toEuc (v j)⟫_𝕜 :=
      (continuous_inner (𝕜 := 𝕜)).measurable.comp
        (hi.prodMk (meas_toEuc.comp (measurable_pi_apply j)))
    have hdenom : Measurable fun v : Fin r → (Fin n → 𝕜) ↦
        (‖gramSchmidt 𝕜 (fun l ↦ toEuc (v l)) i‖ : 𝕜) ^ 2 :=
      ((RCLike.continuous_ofReal.comp continuous_norm).pow 2).measurable.comp hi
    exact (hinner.div hdenom).smul hi

private theorem meas_gs_normed {𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜]
    [BorelSpace 𝕜] {n r : ℕ} (j : Fin r) :
    Measurable (fun v : Fin r → (Fin n → 𝕜) ↦
      gramSchmidtNormed 𝕜 (fun i ↦ toEuc (v i)) j) := by
  have hgs := meas_gs_coord (𝕜 := 𝕜) (n := n) j
  have hsc : Measurable fun v : Fin r → (Fin n → 𝕜) ↦
      ((‖gramSchmidt 𝕜 (fun i ↦ toEuc (v i)) j‖ : 𝕜)⁻¹) :=
    (RCLike.continuous_ofReal.measurable.comp (continuous_norm.measurable.comp hgs)).inv
  exact hsc.smul hgs

/-- Inductive Gram–Schmidt box of `r`-tuples of row vectors in `𝕜^n`
(`\label{def:gs-phb-gsbox}`). -/
@[expose]
def gsBox (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) (M : ℝ) :
    (r : ℕ) → (Fin r → ℝ) → Set (Fin r → (Fin n → 𝕜))
  | 0, _ => Set.univ
  | r + 1, a =>
    { v | (v ∘ Fin.castSucc) ∈ gsBox 𝕜 n M r (a ∘ Fin.castSucc) ∧
      (∀ j : Fin r, gramSchmidt 𝕜 (fun i : Fin r ↦ toEuc (v i.castSucc)) j ≠ 0) ∧
      (∀ j : Fin r,
        ‖⟪gramSchmidtNormed 𝕜 (fun i : Fin r ↦ toEuc (v i.castSucc)) j,
          toEuc (v (Fin.last r))⟫_𝕜‖ ≤ M * a j.castSucc) ∧
      ‖toEuc (v (Fin.last r)) - ∑ j : Fin r,
        ⟪gramSchmidtNormed 𝕜 (fun i : Fin r ↦ toEuc (v i.castSucc)) j,
          toEuc (v (Fin.last r))⟫_𝕜 •
        gramSchmidtNormed 𝕜 (fun i : Fin r ↦ toEuc (v i.castSucc)) j‖ ≤ a (Fin.last r) }

/-- Base-case unfolding `gsBox 𝕜 n M 0 a = Set.univ` (`\label{def:gs-phb-gsbox}`). -/
@[simp]
theorem gsBox_zero (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) (M : ℝ) (a : Fin 0 → ℝ) :
    gsBox 𝕜 n M 0 a = Set.univ :=
  rfl

/-- Borel measurability of `gsBox 𝕜 n M r a` (`\label{thm:gs-phb-gsbox-vol}`). -/
theorem meas_gsBox {𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜]
    [BorelSpace 𝕜] (n : ℕ) (M : ℝ) :
    ∀ (r : ℕ) (a : Fin r → ℝ), MeasurableSet (gsBox 𝕜 n M r a)
  | 0, _ => MeasurableSet.univ
  | r + 1, a => by
    have hproj : Measurable (fun v : Fin (r + 1) → (Fin n → 𝕜) ↦ v ∘ Fin.castSucc) :=
      Measurable.of_eval fun j : Fin r ↦ measurable_pi_apply j.castSucc
    have hlast : Measurable (fun v : Fin (r + 1) → (Fin n → 𝕜) ↦ toEuc (v (Fin.last r))) :=
      meas_toEuc.comp (measurable_pi_apply (Fin.last r))
    have hgs : ∀ j : Fin r, Measurable (fun v : Fin (r + 1) → (Fin n → 𝕜) ↦
        gramSchmidt 𝕜 (fun i : Fin r ↦ toEuc (v i.castSucc)) j) := fun j ↦
      (meas_gs_coord (𝕜 := 𝕜) (n := n) j).comp hproj
    have hgsn : ∀ j : Fin r, Measurable (fun v : Fin (r + 1) → (Fin n → 𝕜) ↦
        gramSchmidtNormed 𝕜 (fun i : Fin r ↦ toEuc (v i.castSucc)) j) := fun j ↦
      (meas_gs_normed (𝕜 := 𝕜) (n := n) j).comp hproj
    have h1 : MeasurableSet {v : Fin (r + 1) → (Fin n → 𝕜) |
        (v ∘ Fin.castSucc) ∈ gsBox 𝕜 n M r (a ∘ Fin.castSucc)} :=
      (meas_gsBox n M r (a ∘ Fin.castSucc)).preimage hproj
    have h2 : MeasurableSet {v : Fin (r + 1) → (Fin n → 𝕜) |
        ∀ j : Fin r, gramSchmidt 𝕜 (fun i : Fin r ↦ toEuc (v i.castSucc)) j ≠ 0} := by
      rw [Set.ofPred_forall]
      exact MeasurableSet.iInter fun j ↦ (isClosed_singleton.measurableSet.compl).preimage (hgs j)
    have h3 : MeasurableSet {v : Fin (r + 1) → (Fin n → 𝕜) |
        ∀ j : Fin r,
          ‖⟪gramSchmidtNormed 𝕜 (fun i : Fin r ↦ toEuc (v i.castSucc)) j,
            toEuc (v (Fin.last r))⟫_𝕜‖ ≤ M * a j.castSucc} := by
      rw [Set.ofPred_forall]
      refine MeasurableSet.iInter fun j ↦ ?_
      have hfn : Measurable fun v : Fin (r + 1) → (Fin n → 𝕜) ↦
          ‖⟪gramSchmidtNormed 𝕜 (fun i : Fin r ↦ toEuc (v i.castSucc)) j,
            toEuc (v (Fin.last r))⟫_𝕜‖ :=
        continuous_norm.measurable.comp
          ((continuous_inner (𝕜 := 𝕜)).measurable.comp ((hgsn j).prodMk hlast))
      exact measurableSet_le hfn measurable_const
    have h4 : MeasurableSet {v : Fin (r + 1) → (Fin n → 𝕜) |
        ‖toEuc (v (Fin.last r)) - ∑ j : Fin r,
          ⟪gramSchmidtNormed 𝕜 (fun i : Fin r ↦ toEuc (v i.castSucc)) j,
            toEuc (v (Fin.last r))⟫_𝕜 •
          gramSchmidtNormed 𝕜 (fun i : Fin r ↦ toEuc (v i.castSucc)) j‖ ≤
            a (Fin.last r)} := by
      have hsum : Measurable fun v : Fin (r + 1) → (Fin n → 𝕜) ↦
          ∑ j : Fin r,
            ⟪gramSchmidtNormed 𝕜 (fun i : Fin r ↦ toEuc (v i.castSucc)) j,
              toEuc (v (Fin.last r))⟫_𝕜 •
            gramSchmidtNormed 𝕜 (fun i : Fin r ↦ toEuc (v i.castSucc)) j :=
        Finset.measurable_sum _ fun j _ ↦
          ((continuous_inner (𝕜 := 𝕜)).measurable.comp ((hgsn j).prodMk hlast)).smul (hgsn j)
      exact measurableSet_le (continuous_norm.measurable.comp (hlast.sub hsum)) measurable_const
    exact h1.inter (h2.inter (h3.inter h4))

private theorem haar_ortho_repr {𝕜 : Type*} [RCLike 𝕜]
    [MeasurableSpace 𝕜] [BorelSpace 𝕜] {n : ℕ}
    (hd : ∀ f : (Fin n → 𝕜) →ₗ[𝕜] (Fin n → 𝕜),
      |(f.restrictScalars ℝ).det| = ‖f.det‖ ^ Module.finrank ℝ 𝕜)
    (b : OrthonormalBasis (Fin n) 𝕜 (EuclideanSpace 𝕜 (Fin n))) (s : Set (Fin n → 𝕜)) :
    Dynamics.vecAddHaar 𝕜 n ((fun w : Fin n → 𝕜 ↦ (b.repr (toEuc w) : Fin n → 𝕜)) '' s) =
      Dynamics.vecAddHaar 𝕜 n s := by
  let eLp : EuclideanSpace 𝕜 (Fin n) ≃ₗ[𝕜] (Fin n → 𝕜) :=
    WithLp.linearEquiv 2 𝕜 (Fin n → 𝕜)
  let L : (Fin n → 𝕜) →ₗ[𝕜] (Fin n → 𝕜) :=
    eLp.toLinearMap.comp (b.repr.toLinearEquiv.toLinearMap.comp eLp.symm.toLinearMap)
  have hdet_norm : ‖L.det‖ = 1 := by
    have hconj : L.det = b.repr.toLinearEquiv.toLinearMap.det :=
      LinearMap.det_conj b.repr.toLinearEquiv.toLinearMap eLp
    let std := EuclideanSpace.basisFun (Fin n) 𝕜
    let U : Matrix (Fin n) (Fin n) 𝕜 := b.repr.toMatrix std.toBasis std.toBasis
    have hU_mem : U ∈ Matrix.unitaryGroup (Fin n) 𝕜 :=
      b.repr.toMatrix_mem_unitaryGroup std std
    have hdet_eq : b.repr.toLinearEquiv.toLinearMap.det = U.det :=
      (LinearMap.det_toMatrix std.toBasis b.repr.toLinearEquiv.toLinearMap).symm
    have hunit := (Matrix.det_of_mem_unitary hU_mem).2
    rw [RCLike.star_def, RCLike.mul_conj] at hunit
    norm_cast at hunit
    rw [hconj, hdet_eq]
    rwa [pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero] at hunit
  have hEq : (fun w : Fin n → 𝕜 ↦ (b.repr (toEuc w) : Fin n → 𝕜)) '' s =
      (L.restrictScalars ℝ) '' s := rfl
  rw [hEq, Measure.addHaar_image_linearMap, hd L, hdet_norm, one_pow, ENNReal.ofReal_one, one_mul]

private theorem haar_slice_le {𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜]
    [BorelSpace 𝕜] {n r : ℕ} (hr : r < n) (M : ℝ) (hM : 0 ≤ M) (a : Fin (r + 1) → ℝ)
    (ha : ∀ i, 0 < a i)
    (hd : ∀ f : (Fin n → 𝕜) →ₗ[𝕜] (Fin n → 𝕜),
      |(f.restrictScalars ℝ).det| = ‖f.det‖ ^ Module.finrank ℝ 𝕜)
    {v : Fin r → (Fin n → 𝕜)}
    (hv : ∀ j : Fin r, gramSchmidt 𝕜 (fun i : Fin r ↦ toEuc (v i)) j ≠ 0) :
    Dynamics.vecAddHaar 𝕜 n
      { w : Fin n → 𝕜 |
        (∀ j : Fin r,
          ‖⟪gramSchmidtNormed 𝕜 (fun i : Fin r ↦ toEuc (v i)) j, toEuc w⟫_𝕜‖ ≤
            M * a j.castSucc) ∧
        ‖toEuc w - ∑ j : Fin r,
          ⟪gramSchmidtNormed 𝕜 (fun i : Fin r ↦ toEuc (v i)) j, toEuc w⟫_𝕜 •
          gramSchmidtNormed 𝕜 (fun i : Fin r ↦ toEuc (v i)) j‖ ≤ a (Fin.last r) } ≤
      ((Measure.addHaar : Measure 𝕜) (Metric.closedBall 0 1)) ^ n *
        (∏ j : Fin r, ENNReal.ofReal ((M * a j.castSucc) ^ Module.finrank ℝ 𝕜)) *
        ENNReal.ofReal ((a (Fin.last r)) ^ Module.finrank ℝ 𝕜) ^ (n - r) := by
  let e : Fin r → EuclideanSpace 𝕜 (Fin n) :=
    gramSchmidtNormed 𝕜 (fun i : Fin r ↦ toEuc (v i))
  have he_ne : ∀ j : Fin r, e j ≠ 0 := fun j ↦ by
    simp only [e, gramSchmidtNormed]
    exact smul_ne_zero (inv_ne_zero (RCLike.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hv j))))
      (hv j)
  have he_ortho : Orthonormal 𝕜 e := by
    refine ⟨fun j ↦ gramSchmidtNormed_unit_length' (he_ne j), fun i j hij ↦ ?_⟩
    simp [e, gramSchmidtNormed, inner_smul_left, inner_smul_right,
      gramSchmidt_orthogonal 𝕜 _ hij]
  let s : Set (Fin n) := {i : Fin n | i.1 < r}
  let extVec : Fin n → EuclideanSpace 𝕜 (Fin n) := fun i ↦
    if h : i.1 < r then e ⟨i.1, h⟩ else 0
  have hext_ortho : Orthonormal 𝕜 (s.domRestrict extVec) := by
    refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun ⟨i, hi⟩ ⟨j, hj⟩ hij ↦ ?_⟩
    · simp only [Set.domRestrict_apply, extVec, show i.1 < r from hi, ↓reduceDIte]
      exact he_ortho.1 ⟨i.1, hi⟩
    · simp only [Set.domRestrict_apply, extVec, show i.1 < r from hi, show j.1 < r from hj,
        ↓reduceDIte]
      refine he_ortho.2 fun h ↦ hij (Subtype.ext (Fin.ext ?_))
      exact congrArg (Fin.val : Fin r → ℕ) h
  have hfinrank : Module.finrank 𝕜 (EuclideanSpace 𝕜 (Fin n)) = Fintype.card (Fin n) := by simp
  obtain ⟨b, hb⟩ := hext_ortho.exists_orthonormalBasis_extension_of_card_eq hfinrank
  have hb_lt : ∀ j : Fin r, b ⟨j.1, Nat.lt_trans j.2 hr⟩ = e j := fun j ↦ by
    have h := hb ⟨j.1, Nat.lt_trans j.2 hr⟩ j.2
    simpa [extVec, j.2] using h
  let rad : Fin n → ℝ := fun i ↦
    if h : i.1 < r then M * a ⟨i.1, Nat.lt_trans h (Nat.lt_succ_self r)⟩
    else a (Fin.last r)
  set S : Set (Fin n → 𝕜) :=
    { w | (∀ j : Fin r, ‖⟪e j, toEuc w⟫_𝕜‖ ≤ M * a j.castSucc) ∧
      ‖toEuc w - ∑ j : Fin r, ⟪e j, toEuc w⟫_𝕜 • e j‖ ≤ a (Fin.last r) }
  have hsub : (fun w : Fin n → 𝕜 ↦ (b.repr (toEuc w) : Fin n → 𝕜)) '' S ⊆
      Set.univ.pi fun i : Fin n ↦ Metric.closedBall (0 : 𝕜) (rad i) := by
    rintro _ ⟨w, ⟨hw1, hw2⟩, rfl⟩ i _
    simp only [Metric.mem_closedBall, dist_zero_right]
    by_cases hi : i.1 < r
    · simp only [rad, hi, ↓reduceDIte]
      rw [b.repr_apply_apply, hb_lt ⟨i.1, hi⟩]
      exact hw1 ⟨i.1, hi⟩
    · simp only [rad, hi, ↓reduceDIte]
      have horth : ∀ j : Fin r, ⟪b i, e j⟫_𝕜 = 0 := fun j ↦ by
        rw [← hb_lt j]
        refine b.orthonormal.2 fun heq ↦ hi ?_
        have := congrArg Fin.val heq
        dsimp only at this
        omega
      have hinner_eq : ⟪b i, toEuc w - ∑ j : Fin r, ⟪e j, toEuc w⟫_𝕜 • e j⟫_𝕜 =
          b.repr (toEuc w) i := by
        rw [inner_sub_right, inner_sum, Finset.sum_eq_zero (fun j _ ↦ by
          rw [inner_smul_right, horth j, mul_zero]), sub_zero, b.repr_apply_apply]
      calc ‖b.repr (toEuc w) i‖
          = ‖⟪b i, toEuc w - ∑ j : Fin r, ⟪e j, toEuc w⟫_𝕜 • e j⟫_𝕜‖ := by rw [hinner_eq]
        _ ≤ ‖b i‖ * ‖toEuc w - ∑ j : Fin r, ⟪e j, toEuc w⟫_𝕜 • e j‖ := norm_inner_le_norm _ _
        _ = ‖toEuc w - ∑ j : Fin r, ⟪e j, toEuc w⟫_𝕜 • e j‖ := by rw [b.orthonormal.1 i, one_mul]
        _ ≤ a (Fin.last r) := hw2
  have hvol_ball : ∀ R : ℝ, 0 ≤ R →
      (Measure.addHaar : Measure 𝕜) (Metric.closedBall (0 : 𝕜) R) =
        ENNReal.ofReal (R ^ Module.finrank ℝ 𝕜) *
          (Measure.addHaar : Measure 𝕜) (Metric.closedBall (0 : 𝕜) 1) := fun R hR ↦ by
    by_cases hR0 : R = 0
    · subst hR0
      have hd_pos : 0 < Module.finrank ℝ 𝕜 := Module.finrank_pos
      rw [zero_pow hd_pos.ne', ENNReal.ofReal_zero, zero_mul, Metric.closedBall_zero]
      exact measure_singleton (0 : 𝕜)
    · have hR_pos : 0 < R := lt_of_le_of_ne hR (Ne.symm hR0)
      have hEq : Metric.closedBall (0 : 𝕜) R = R • Metric.closedBall (0 : 𝕜) 1 := by
        ext x
        simp only [Metric.mem_closedBall, dist_zero_right,
          Set.mem_smul_set_iff_inv_smul_mem₀ hR_pos.ne', norm_smul, Real.norm_eq_abs, abs_inv,
          abs_of_pos hR_pos, inv_mul_le_iff₀ hR_pos, mul_one]
      rw [hEq, Measure.addHaar_smul_of_nonneg _ hR]
  calc Dynamics.vecAddHaar 𝕜 n S
      = Dynamics.vecAddHaar 𝕜 n ((fun w : Fin n → 𝕜 ↦ (b.repr (toEuc w) : Fin n → 𝕜)) '' S) :=
        (haar_ortho_repr hd b S).symm
    _ ≤ Dynamics.vecAddHaar 𝕜 n (Set.univ.pi fun i : Fin n ↦ Metric.closedBall (0 : 𝕜) (rad i)) :=
        measure_mono hsub
    _ = ∏ i : Fin n, (Measure.addHaar : Measure 𝕜) (Metric.closedBall (0 : 𝕜) (rad i)) := by
        rw [Dynamics.vecAddHaar_def, Measure.pi_pi]
    _ = ∏ i : Fin n, (ENNReal.ofReal ((rad i) ^ Module.finrank ℝ 𝕜) *
          (Measure.addHaar : Measure 𝕜) (Metric.closedBall (0 : 𝕜) 1)) := by
        refine Finset.prod_congr rfl fun i _ ↦ hvol_ball (rad i) ?_
        dsimp only [rad]
        split_ifs
        · exact mul_nonneg hM (ha _).le
        · exact (ha _).le
    _ = ((Measure.addHaar : Measure 𝕜) (Metric.closedBall (0 : 𝕜) 1)) ^ n *
          ∏ i : Fin n, ENNReal.ofReal ((rad i) ^ Module.finrank ℝ 𝕜) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          mul_comm]
    _ = ((Measure.addHaar : Measure 𝕜) (Metric.closedBall 0 1)) ^ n *
          (∏ j : Fin r, ENNReal.ofReal ((M * a j.castSucc) ^ Module.finrank ℝ 𝕜)) *
          ENNReal.ofReal ((a (Fin.last r)) ^ Module.finrank ℝ 𝕜) ^ (n - r) := by
        rw [mul_assoc]
        congr 1
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin n ↦ i.1 < r)]
        congr 1
        · refine Finset.prod_bij (fun i hi ↦ ⟨i.1, (Finset.mem_filter.mp hi).2⟩)
            (fun _ _ ↦ Finset.mem_univ _)
            (fun i₁ _ i₂ _ h ↦ Fin.ext (congrArg (Fin.val : Fin r → ℕ) h))
            (fun j _ ↦ ⟨⟨j.1, Nat.lt_trans j.2 hr⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩)
            fun i hi ↦ ?_
          have hlt : i.1 < r := (Finset.mem_filter.mp hi).2
          simp [rad, hlt]
        · have hcard : (Finset.univ.filter (fun i : Fin n ↦ ¬ i.1 < r)).card = n - r := by
            have hlt_card : (Finset.univ.filter (fun i : Fin n ↦ i.1 < r)).card = r := by
              trans (Finset.univ : Finset (Fin r)).card
              · exact Finset.card_bij (fun i hi ↦ (⟨i.1, (Finset.mem_filter.mp hi).2⟩ : Fin r))
                  (fun _ _ ↦ Finset.mem_univ _)
                  (fun i₁ _ i₂ _ h ↦ Fin.ext (congrArg (Fin.val : Fin r → ℕ) h))
                  (fun j _ ↦ ⟨⟨j.1, Nat.lt_trans j.2 hr⟩,
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩)
              · exact Finset.card_fin r
            have hadd := Finset.card_filter_add_card_filter_not
              (s := (Finset.univ : Finset (Fin n))) (p := fun i : Fin n ↦ i.1 < r)
            rw [hlt_card, Finset.card_univ, Fintype.card_fin] at hadd
            omega
          calc ∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬ i.1 < r),
                ENNReal.ofReal (rad i ^ Module.finrank ℝ 𝕜)
              = ∏ _i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬ i.1 < r),
                  ENNReal.ofReal ((a (Fin.last r)) ^ Module.finrank ℝ 𝕜) := by
                refine Finset.prod_congr rfl fun i hi ↦ ?_
                have hnot : ¬ i.1 < r := (Finset.mem_filter.mp hi).2
                simp [rad, hnot]
            _ = ENNReal.ofReal ((a (Fin.last r)) ^ Module.finrank ℝ 𝕜) ^ (n - r) := by
                rw [Finset.prod_const, hcard]

/-- Iterated Fubini volume bound for `gsBox 𝕜 n M r a` (`\label{thm:gs-phb-gsbox-vol}`). -/
theorem pi_gsBox_le {𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜]
    [BorelSpace 𝕜] {n : ℕ} (M : ℝ) (hM : 0 ≤ M)
    (hd : ∀ f : (Fin n → 𝕜) →ₗ[𝕜] (Fin n → 𝕜),
      |(f.restrictScalars ℝ).det| = ‖f.det‖ ^ Module.finrank ℝ 𝕜) :
    ∀ (r : ℕ), r ≤ n → ∀ (a : Fin r → ℝ), (∀ i, 0 < a i) →
      (Measure.pi fun _ : Fin r ↦ Dynamics.vecAddHaar 𝕜 n) (gsBox 𝕜 n M r a) ≤
        ((Measure.addHaar : Measure 𝕜) (Metric.closedBall 0 1)) ^ (r * n) *
          ENNReal.ofReal (M ^ (Module.finrank ℝ 𝕜 * (r * (r - 1) / 2))) *
          ∏ j : Fin r, ENNReal.ofReal ((a j) ^ (Module.finrank ℝ 𝕜 * (n + r - 1 - 2 * j.1)))
  | 0, _, _, _ => by simp [gsBox]
  | r + 1, hr, a, ha => by
    have hr_lt : r < n := Nat.lt_of_succ_le hr
    let μr : Measure (Fin r → (Fin n → 𝕜)) := Measure.pi fun _ : Fin r ↦ Dynamics.vecAddHaar 𝕜 n
    let μr1 : Measure (Fin (r + 1) → (Fin n → 𝕜)) :=
      Measure.pi fun _ : Fin (r + 1) ↦ Dynamics.vecAddHaar 𝕜 n
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (r + 1) ↦ (Fin n → 𝕜)) (Fin.last r)
    have hmp : MeasurePreserving e μr1 ((Dynamics.vecAddHaar 𝕜 n).prod μr) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (r + 1) ↦ Dynamics.vecAddHaar 𝕜 n) (Fin.last r)
    have hmeas_box : MeasurableSet (gsBox 𝕜 n M (r + 1) a) := meas_gsBox n M (r + 1) a
    have hmeas_img : MeasurableSet (e.symm ⁻¹' gsBox 𝕜 n M (r + 1) a) :=
      hmeas_box.preimage e.symm.measurable
    have hEq_meas : μr1 (gsBox 𝕜 n M (r + 1) a) =
        ((Dynamics.vecAddHaar 𝕜 n).prod μr) (e.symm ⁻¹' gsBox 𝕜 n M (r + 1) a) := by
      rw [← hmp.map_eq, Measure.map_apply e.measurable hmeas_img]
      congr 1
      ext x
      simp
    rw [hEq_meas, Measure.prod_apply_symm hmeas_img]
    set C_slice : ℝ≥0∞ :=
      ((Measure.addHaar : Measure 𝕜) (Metric.closedBall 0 1)) ^ n *
        (∏ j : Fin r, ENNReal.ofReal ((M * a j.castSucc) ^ Module.finrank ℝ 𝕜)) *
        ENNReal.ofReal ((a (Fin.last r)) ^ Module.finrank ℝ 𝕜) ^ (n - r)
    have hcomp_eq : ∀ (w : Fin n → 𝕜) (v : Fin r → (Fin n → 𝕜)),
        (e.symm (w, v)) ∘ Fin.castSucc = v := fun w v ↦ by
      funext i
      simp [e]
    have hslice_le : ∀ v : Fin r → (Fin n → 𝕜),
        Dynamics.vecAddHaar 𝕜 n ((fun w ↦ (w, v)) ⁻¹' (e.symm ⁻¹' gsBox 𝕜 n M (r + 1) a)) ≤
          (gsBox 𝕜 n M r (a ∘ Fin.castSucc)).indicator (fun _ ↦ C_slice) v := by
      intro v
      by_cases hv_box : v ∈ gsBox 𝕜 n M r (a ∘ Fin.castSucc)
      · rw [Set.indicator_of_mem hv_box]
        by_cases hv_ne : ∀ j : Fin r, gramSchmidt 𝕜 (fun i : Fin r ↦ toEuc (v i)) j ≠ 0
        · refine (measure_mono ?_).trans (haar_slice_le hr_lt M hM a ha hd hv_ne)
          intro w hw
          have hw' : e.symm (w, v) ∈ gsBox 𝕜 n M (r + 1) a := hw
          have hlast : e.symm (w, v) (Fin.last r) = w := by simp [e]
          have hfun : (fun i : Fin r ↦ toEuc (e.symm (w, v) i.castSucc)) =
              fun i : Fin r ↦ toEuc (v i) := funext fun i ↦
            congrArg toEuc (congrFun (hcomp_eq w v) i)
          rcases hw' with ⟨_, _, hw3, hw4⟩
          rw [hlast, hfun] at hw3 hw4
          exact ⟨hw3, hw4⟩
        · have hempty :
              (fun w ↦ (w, v)) ⁻¹' (e.symm ⁻¹' gsBox 𝕜 n M (r + 1) a) = ∅ := by
            ext w
            simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
            intro hw
            have hfun : (fun i : Fin r ↦ toEuc (e.symm (w, v) i.castSucc)) =
                fun i : Fin r ↦ toEuc (v i) := funext fun i ↦
              congrArg toEuc (congrFun (hcomp_eq w v) i)
            exact hv_ne (hfun ▸ hw.2.1)
          rw [hempty, measure_empty]
          exact bot_le
      · rw [Set.indicator_of_notMem hv_box]
        have hempty : (fun w ↦ (w, v)) ⁻¹' (e.symm ⁻¹' gsBox 𝕜 n M (r + 1) a) = ∅ := by
          ext w
          simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
          exact fun hw ↦ hv_box (hcomp_eq w v ▸ hw.1)
        rw [hempty, measure_empty]
    have hIH := pi_gsBox_le M hM hd r hr_lt.le (a ∘ Fin.castSucc) (fun i ↦ ha i.castSucc)
    have hlin : ∫⁻ v, Dynamics.vecAddHaar 𝕜 n ((fun w ↦ (w, v)) ⁻¹'
          (e.symm ⁻¹' gsBox 𝕜 n M (r + 1) a)) ∂μr ≤
        C_slice * μr (gsBox 𝕜 n M r (a ∘ Fin.castSucc)) := by
      refine (lintegral_mono hslice_le).trans_eq ?_
      rw [lintegral_indicator (meas_gsBox n M r (a ∘ Fin.castSucc)), setLIntegral_const]
    have hmul : C_slice * μr (gsBox 𝕜 n M r (a ∘ Fin.castSucc)) ≤
        C_slice * (((Measure.addHaar : Measure 𝕜) (Metric.closedBall 0 1)) ^ (r * n) *
          ENNReal.ofReal (M ^ (Module.finrank ℝ 𝕜 * (r * (r - 1) / 2))) *
          ∏ j : Fin r, ENNReal.ofReal
            ((a j.castSucc) ^ (Module.finrank ℝ 𝕜 * (n + r - 1 - 2 * j.1)))) := by
      gcongr
      exact hIH
    refine hlin.trans (hmul.trans (le_of_eq ?_))
    set B₁ : ℝ≥0∞ := (Measure.addHaar : Measure 𝕜) (Metric.closedBall 0 1)
    set d : ℕ := Module.finrank ℝ 𝕜
    have hM_prod : ∏ j : Fin r, ENNReal.ofReal ((M * a j.castSucc) ^ d) =
        ENNReal.ofReal (M ^ (d * r)) * ∏ j : Fin r, ENNReal.ofReal ((a j.castSucc) ^ d) := by
      have h1 : ∀ j : Fin r, ENNReal.ofReal ((M * a j.castSucc) ^ d) =
          ENNReal.ofReal (M ^ d) * ENNReal.ofReal ((a j.castSucc) ^ d) := fun j ↦ by
        rw [mul_pow, ENNReal.ofReal_mul (pow_nonneg hM d)]
      simp_rw [h1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ← ENNReal.ofReal_pow (pow_nonneg hM d), ← pow_mul]
    have hM_comb : ENNReal.ofReal (M ^ (d * r)) * ENNReal.ofReal (M ^ (d * (r * (r - 1) / 2))) =
        ENNReal.ofReal (M ^ (d * ((r + 1) * r / 2))) := by
      rw [← ENNReal.ofReal_mul (pow_nonneg hM _), ← pow_add, ← mul_add]
      congr 3
      cases r with
      | zero => simp
      | succ k =>
        have hEq : (k + 2) * (k + 1) = (k + 1) * k + (k + 1) * 2 := by ring
        have hsucc : k + 1 + 1 = k + 2 := rfl
        rw [hsucc, Nat.add_sub_cancel, hEq, Nat.add_mul_div_right _ _ two_pos]
        omega
    have ha_last : ENNReal.ofReal ((a (Fin.last r)) ^ d) ^ (n - r) =
        ENNReal.ofReal ((a (Fin.last r)) ^ (d * (n + (r + 1) - 1 - 2 * (Fin.last r).1))) := by
      rw [← ENNReal.ofReal_pow (pow_nonneg (ha _).le d), ← pow_mul]
      congr 3
      simp only [Fin.val_last]
      omega
    have ha_init : (∏ j : Fin r, ENNReal.ofReal ((a j.castSucc) ^ d)) *
        (∏ j : Fin r, ENNReal.ofReal ((a j.castSucc) ^ (d * (n + r - 1 - 2 * j.1)))) =
        ∏ j : Fin r, ENNReal.ofReal ((a j.castSucc) ^ (d * (n + (r + 1) - 1 - 2 * j.1))) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [← ENNReal.ofReal_mul (pow_nonneg (ha _).le _), ← pow_add, ← mul_one_add]
      congr 3
      have hj : j.1 < r := j.2
      omega
    have hprod_split :
        ∏ j : Fin (r + 1), ENNReal.ofReal ((a j) ^ (d * (n + (r + 1) - 1 - 2 * j.1))) =
        (∏ j : Fin r, ENNReal.ofReal ((a j.castSucc) ^ (d * (n + (r + 1) - 1 - 2 * j.1)))) *
          ENNReal.ofReal ((a (Fin.last r)) ^ (d * (n + (r + 1) - 1 - 2 * (Fin.last r).1))) :=
      Fin.prod_univ_castSucc _
    have hB_pow : B₁ ^ n * B₁ ^ (r * n) = B₁ ^ ((r + 1) * n) := by
      have hexp : n + r * n = (r + 1) * n := by ring
      rw [← pow_add, hexp]
    dsimp only [C_slice]
    change B₁ ^ n * (∏ j : Fin r, ENNReal.ofReal ((M * a j.castSucc) ^ d)) *
        ENNReal.ofReal (a (Fin.last r) ^ d) ^ (n - r) * _ = _
    rw [hM_prod, ha_last, hprod_split, ← ha_init, Nat.add_sub_cancel r 1, ← hM_comb, ← hB_pow]
    ring

/-- Reverse-row Iwasawa inclusion into `gsBox` (`\label{thm:gs-phb-gsbox-vol}`). -/
theorem rev_mem_gsBox {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} {M : ℝ}
    {u k : GL (Fin n) 𝕜} {d a : Fin n → ℝ}
    (hu : u ∈ TauCeti.upperUnitriangularGroup (Fin n) 𝕜)
    (huM : ∀ i j : Fin n, i < j → ‖(u : Matrix (Fin n) (Fin n) 𝕜) i j‖ ≤ M)
    (hk : k ∈ unitarySubgroup (GL (Fin n) 𝕜))
    (hd_pos : ∀ i, 0 < d i) (hda : ∀ i, d i ≤ a i) :
    (fun i : Fin n ↦
      ((u : Matrix (Fin n) (Fin n) 𝕜) * Matrix.diagonal (fun j ↦ (d j : 𝕜)) *
        (k : Matrix (Fin n) (Fin n) 𝕜)) (Fin.rev i)) ∈
      gsBox 𝕜 n M n (fun i ↦ a (Fin.rev i)) := by
  let X : Matrix (Fin n) (Fin n) 𝕜 :=
    (u : Matrix (Fin n) (Fin n) 𝕜) * Matrix.diagonal (fun j ↦ (d j : 𝕜)) *
      (k : Matrix (Fin n) (Fin n) 𝕜)
  let row : Fin n → EuclideanSpace 𝕜 (Fin n) := fun i ↦ toEuc (X (Fin.rev i))
  let e : Fin n → EuclideanSpace 𝕜 (Fin n) := fun i ↦
    toEuc ((k : Matrix (Fin n) (Fin n) 𝕜) (Fin.rev i))
  have hkU : (k : Matrix (Fin n) (Fin n) 𝕜) ∈ Matrix.unitaryGroup (Fin n) 𝕜 :=
    TauCeti.mem_unitarySubgroup_GL_iff_mem_unitaryGroup.mp hk
  have he_ortho : Orthonormal 𝕜 e := by
    have hkk : (k : Matrix (Fin n) (Fin n) 𝕜) * (k : Matrix (Fin n) (Fin n) 𝕜)ᴴ = 1 :=
      Matrix.mem_unitaryGroup_iff.mp hkU
    have hinner : ∀ i j : Fin n, ⟪e i, e j⟫_𝕜 = if i = j then 1 else 0 := fun i j ↦ by
      have hentry := congrFun (congrFun hkk (Fin.rev j)) (Fin.rev i)
      rw [Matrix.mul_apply, Matrix.one_apply] at hentry
      have hsum : ⟪e i, e j⟫_𝕜 =
          ∑ l : Fin n, (k : Matrix (Fin n) (Fin n) 𝕜) (Fin.rev j) l *
            star ((k : Matrix (Fin n) (Fin n) 𝕜) (Fin.rev i) l) := by
        rw [PiLp.inner_apply]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        simp [e, toEuc_ofLp, RCLike.inner_apply]
      rw [hsum]
      simpa [Matrix.conjTranspose_apply, Fin.rev_inj, eq_comm] using hentry
    refine ⟨fun i ↦ ?_, fun i j hij ↦ by simp [hinner i j, hij]⟩
    have hsq : (‖e i‖ : 𝕜) ^ 2 = 1 := by
      rw [← inner_self_eq_norm_sq_to_K, hinner i i]
      simp
    have hsqR : ‖e i‖ ^ 2 = 1 := by
      have := congrArg RCLike.re hsq
      simpa using this
    nlinarith [norm_nonneg (e i)]
  have hu' := TauCeti.UpperUnitriangularGroup.mem_iff.mp hu
  have hrow_eq : ∀ i : Fin n,
      row i = ((d (Fin.rev i) : 𝕜) • e i) +
        ∑ j ∈ Finset.Iio i,
          ((u : Matrix (Fin n) (Fin n) 𝕜) (Fin.rev i) (Fin.rev j) * (d (Fin.rev j) : 𝕜)) •
            e j := by
    intro i
    ext l
    simp only [WithLp.ofLp_add, WithLp.ofLp_sum, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
      Finset.sum_apply, smul_eq_mul]
    change X (Fin.rev i) l = (d (Fin.rev i) : 𝕜) *
        (k : Matrix (Fin n) (Fin n) 𝕜) (Fin.rev i) l +
      ∑ j ∈ Finset.Iio i,
        ((u : Matrix (Fin n) (Fin n) 𝕜) (Fin.rev i) (Fin.rev j) * (d (Fin.rev j) : 𝕜)) *
          (k : Matrix (Fin n) (Fin n) 𝕜) (Fin.rev j) l
    dsimp only [X]
    rw [Matrix.mul_apply]
    have hmul_diag : ∀ m : Fin n,
        ((u : Matrix (Fin n) (Fin n) 𝕜) * Matrix.diagonal (fun j ↦ (d j : 𝕜))) (Fin.rev i) m *
          (k : Matrix (Fin n) (Fin n) 𝕜) m l =
        ((u : Matrix (Fin n) (Fin n) 𝕜) (Fin.rev i) m * (d m : 𝕜)) *
          (k : Matrix (Fin n) (Fin n) 𝕜) m l := fun m ↦ by
      rw [Matrix.mul_diagonal]
    simp_rw [hmul_diag]
    let eRev : Fin n ≃ Fin n := ⟨Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩
    rw [← Equiv.sum_comp eRev]
    dsimp only [eRev, Equiv.coe_fn_mk]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    rw [hu'.apply_diag _, one_mul]
    congr 1
    symm
    refine Finset.sum_subset
      (fun j hj ↦ Finset.mem_erase.mpr ⟨(Finset.mem_Iio.mp hj).ne, Finset.mem_univ _⟩)
      fun j hj hnot ↦ ?_
    have hne : j ≠ i := (Finset.mem_erase.mp hj).1
    have hlt : i < j := lt_of_le_of_ne (not_lt.mp (by simpa [Finset.mem_Iio] using hnot)) hne.symm
    have hrev_lt : Fin.rev j < Fin.rev i := Fin.rev_lt_rev.mpr hlt
    have hzero : (u : Matrix (Fin n) (Fin n) 𝕜) (Fin.rev i) (Fin.rev j) = 0 :=
      hu'.isUpperTriangular hrev_lt
    rw [hzero, zero_mul, zero_mul]
  have hgs_eq : ∀ (r : ℕ) (hr : r ≤ n) (i : Fin r),
      gramSchmidt 𝕜 (fun j : Fin r ↦ row ⟨j.1, Nat.lt_of_lt_of_le j.2 hr⟩) i =
        (d (Fin.rev ⟨i.1, Nat.lt_of_lt_of_le i.2 hr⟩) : 𝕜) •
          e ⟨i.1, Nat.lt_of_lt_of_le i.2 hr⟩ := by
    intro r hr i
    suffices ∀ (m : ℕ) (hm : m < r),
        gramSchmidt 𝕜 (fun j : Fin r ↦ row ⟨j.1, Nat.lt_of_lt_of_le j.2 hr⟩) ⟨m, hm⟩ =
          (d (Fin.rev ⟨m, Nat.lt_of_lt_of_le hm hr⟩) : 𝕜) •
            e ⟨m, Nat.lt_of_lt_of_le hm hr⟩ from this i.1 i.2
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro hm
      let i : Fin r := ⟨m, hm⟩
      let f : Fin r → EuclideanSpace 𝕜 (Fin n) := fun l ↦ row ⟨l.1, Nat.lt_of_lt_of_le l.2 hr⟩
      have hgs_sub : gramSchmidt 𝕜 f i = f i - ∑ j ∈ Finset.Iio i,
          (⟪gramSchmidt 𝕜 f j, f i⟫_𝕜 / (‖gramSchmidt 𝕜 f j‖ : 𝕜) ^ 2) • gramSchmidt 𝕜 f j :=
        eq_sub_of_add_eq (gramSchmidt_def'' 𝕜 f i).symm
      have hsum_eq : ∑ j ∈ Finset.Iio i,
          (⟪gramSchmidt 𝕜 f j, f i⟫_𝕜 / (‖gramSchmidt 𝕜 f j‖ : 𝕜) ^ 2) • gramSchmidt 𝕜 f j =
          ∑ j ∈ Finset.Iio ⟨i.1, Nat.lt_of_lt_of_le i.2 hr⟩,
            ((u : Matrix (Fin n) (Fin n) 𝕜) (Fin.rev ⟨i.1, Nat.lt_of_lt_of_le i.2 hr⟩)
              (Fin.rev j) * (d (Fin.rev j) : 𝕜)) • e j := by
        refine Finset.sum_bij (fun j _ ↦ ⟨j.1, Nat.lt_of_lt_of_le j.2 hr⟩)
          (fun j hj ↦ Finset.mem_Iio.mpr (Fin.mk_lt_mk.mpr (Fin.lt_def.mp (Finset.mem_Iio.mp hj))))
          (fun j₁ _ j₂ _ h ↦ Fin.ext (congrArg (Fin.val : Fin n → ℕ) h))
          (fun k hk ↦ ⟨⟨k.1, Nat.lt_trans (Fin.lt_def.mp (Finset.mem_Iio.mp hk)) i.2⟩,
            Finset.mem_Iio.mpr (Fin.mk_lt_mk.mpr (Fin.lt_def.mp (Finset.mem_Iio.mp hk))), rfl⟩)
          fun j hj ↦ ?_
        have hjlt : j < i := Finset.mem_Iio.mp hj
        rw [ih j.1 hjlt j.2]
        set dj : ℝ := d (Fin.rev ⟨j.1, Nat.lt_of_lt_of_le j.2 hr⟩)
        have hdj_pos : 0 < dj := hd_pos _
        set ej := e ⟨j.1, Nat.lt_of_lt_of_le j.2 hr⟩
        have hnorm : (‖(dj : 𝕜) • ej‖ : 𝕜) ^ 2 = (dj : 𝕜) ^ 2 := by
          rw [norm_smul, RCLike.norm_ofReal, abs_of_pos hdj_pos, he_ortho.1 _, mul_one]
        rw [inner_smul_left, RCLike.conj_ofReal dj, hnorm, smul_smul]
        have hcoeff : (dj : 𝕜) * ⟪ej, f i⟫_𝕜 / (dj : 𝕜) ^ 2 * (dj : 𝕜) = ⟪ej, f i⟫_𝕜 := by
          have hne : (dj : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr hdj_pos.ne'
          field_simp [hne]
        rw [hcoeff]
        dsimp only [f]
        rw [hrow_eq ⟨i.1, Nat.lt_of_lt_of_le i.2 hr⟩, inner_add_right, inner_smul_right,
          he_ortho.2 (fun h ↦ hjlt.ne (Fin.ext (congrArg (Fin.val : Fin n → ℕ) h))), mul_zero,
          zero_add, inner_sum]
        rw [Finset.sum_eq_single ⟨j.1, Nat.lt_of_lt_of_le j.2 hr⟩]
        · rw [inner_smul_right, inner_self_eq_norm_sq_to_K, he_ortho.1 _, RCLike.ofReal_one,
            one_pow, mul_one]
        · intro b _ hne
          rw [inner_smul_right, he_ortho.2 (Ne.symm hne), mul_zero]
        · intro hnot
          exact absurd (Finset.mem_Iio.mpr (Fin.mk_lt_mk.mpr hjlt)) hnot
      change gramSchmidt 𝕜 f i = _
      rw [hgs_sub, hsum_eq]
      dsimp only [f]
      rw [hrow_eq ⟨i.1, Nat.lt_of_lt_of_le i.2 hr⟩, add_sub_cancel_right]
  have hgsn_eq : ∀ (r : ℕ) (hr : r ≤ n) (i : Fin r),
      gramSchmidtNormed 𝕜 (fun j : Fin r ↦ row ⟨j.1, Nat.lt_of_lt_of_le j.2 hr⟩) i =
        e ⟨i.1, Nat.lt_of_lt_of_le i.2 hr⟩ := fun r hr i ↦ by
    rw [gramSchmidtNormed, hgs_eq r hr i, norm_smul, RCLike.norm_ofReal,
      abs_of_pos (hd_pos _), he_ortho.1 _, mul_one, smul_smul,
      ← RCLike.ofReal_inv, ← RCLike.ofReal_mul, inv_mul_cancel₀ (hd_pos _).ne',
      RCLike.ofReal_one, one_smul]
  have hinner_row : ∀ {r : ℕ} (hr : r + 1 ≤ n) (j : Fin r),
      ⟪gramSchmidtNormed 𝕜
          (fun i : Fin r ↦ row ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_of_succ_le hr)⟩) j,
        row ⟨r, hr⟩⟫_𝕜 =
      (u : Matrix (Fin n) (Fin n) 𝕜) (Fin.rev ⟨r, hr⟩)
        (Fin.rev ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.le_of_succ_le hr)⟩) *
        (d (Fin.rev ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.le_of_succ_le hr)⟩) : 𝕜) := by
    intro r hr j
    rw [hgsn_eq r (Nat.le_of_succ_le hr) j, hrow_eq ⟨r, hr⟩, inner_add_right, inner_smul_right,
      he_ortho.2 (fun h ↦ (j.2).ne (congrArg (Fin.val : Fin n → ℕ) h)), mul_zero, zero_add,
      inner_sum]
    rw [Finset.sum_eq_single ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.le_of_succ_le hr)⟩]
    · rw [inner_smul_right, inner_self_eq_norm_sq_to_K, he_ortho.1 _, RCLike.ofReal_one,
        one_pow, mul_one]
    · intro b _ hne
      rw [inner_smul_right, he_ortho.2 (Ne.symm hne), mul_zero]
    · intro hnot
      exact absurd (Finset.mem_Iio.mpr (Fin.mk_lt_mk.mpr j.2)) hnot
  suffices ∀ (r : ℕ) (hr : r ≤ n),
      (fun i : Fin r ↦ X (Fin.rev ⟨i.1, Nat.lt_of_lt_of_le i.2 hr⟩)) ∈
        gsBox 𝕜 n M r (fun i : Fin r ↦ a (Fin.rev ⟨i.1, Nat.lt_of_lt_of_le i.2 hr⟩)) from
    this n le_rfl
  intro r
  induction r with
  | zero => exact fun _ ↦ trivial
  | succ r ihr =>
    intro hr
    refine ⟨ihr (Nat.le_of_succ_le hr), fun j ↦ ?_, fun j ↦ ?_, ?_⟩
    · change gramSchmidt 𝕜 (fun i : Fin r ↦ row ⟨i.1, _⟩) j ≠ 0
      rw [hgs_eq r (Nat.le_of_succ_le hr) j]
      refine smul_ne_zero (RCLike.ofReal_ne_zero.mpr (hd_pos _).ne') ?_
      intro h0
      have := he_ortho.1 ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.le_of_succ_le hr)⟩
      rw [h0, norm_zero] at this
      exact zero_ne_one this
    · change ‖⟪gramSchmidtNormed 𝕜 (fun i : Fin r ↦ row ⟨i.1, _⟩) j, row ⟨r, hr⟩⟫_𝕜‖ ≤ _
      rw [hinner_row hr j, norm_mul, RCLike.norm_ofReal, abs_of_pos (hd_pos _)]
      have hrev_lt : Fin.rev ⟨r, hr⟩ <
          Fin.rev ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.le_of_succ_le hr)⟩ :=
        Fin.rev_lt_rev.mpr j.2
      exact mul_le_mul (huM _ _ hrev_lt) (hda _) (hd_pos _).le
        ((norm_nonneg _).trans (huM _ _ hrev_lt))
    · change ‖row ⟨r, hr⟩ - ∑ j : Fin r,
          ⟪gramSchmidtNormed 𝕜 (fun i : Fin r ↦ row ⟨i.1, _⟩) j, row ⟨r, hr⟩⟫_𝕜 •
          gramSchmidtNormed 𝕜 (fun i : Fin r ↦ row ⟨i.1, _⟩) j‖ ≤ _
      have hproj_sum : ∑ j : Fin r,
          ⟪gramSchmidtNormed 𝕜
              (fun i : Fin r ↦ row ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_of_succ_le hr)⟩) j,
            row ⟨r, hr⟩⟫_𝕜 •
          gramSchmidtNormed 𝕜
            (fun i : Fin r ↦ row ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_of_succ_le hr)⟩) j =
          ∑ j ∈ Finset.Iio (⟨r, hr⟩ : Fin n),
            ((u : Matrix (Fin n) (Fin n) 𝕜) (Fin.rev ⟨r, hr⟩) (Fin.rev j) *
              (d (Fin.rev j) : 𝕜)) • e j := by
        refine Finset.sum_bij (fun j _ ↦ ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.le_of_succ_le hr)⟩)
          (fun j _ ↦ Finset.mem_Iio.mpr j.2)
          (fun j₁ _ j₂ _ h ↦ Fin.ext (congrArg (Fin.val : Fin n → ℕ) h))
          (fun k hk ↦ ⟨⟨k.1, Fin.lt_def.mp (Finset.mem_Iio.mp hk)⟩, Finset.mem_univ _, rfl⟩)
          fun j _ ↦ by rw [hinner_row hr j, hgsn_eq r (Nat.le_of_succ_le hr) j]
      rw [hproj_sum, hrow_eq ⟨r, hr⟩, add_sub_cancel_right, norm_smul, RCLike.norm_ofReal,
        abs_of_pos (hd_pos _), he_ortho.1 _, mul_one]
      exact hda (Fin.rev ⟨r, hr⟩)

/-! ### 4. Ground Realization at Rank `12` -/

/-- Ground witness exercising `projSL`, `matNorm`, `slEnv`, `siegelSL`, `toEuc`, and `gsBox`
over `ℝ` at rank `12` (`\label{prop:gs-phb-ground}`). -/
theorem ground_haar_box :
    projSL ℝ 12 1 = 1 ∧
      matNorm (1 : Matrix.SpecialLinearGroup (Fin 12) ℝ) = 12 ∧
      slEnv (1 : Matrix.SpecialLinearGroup (Fin 12) ℝ) = 144 ∧
      (1 : Matrix.SpecialLinearGroup (Fin 12) ℝ) ∈ siegelSL ℝ 12 (1 / 2) 1 ∧
      (fun i : Fin 12 ↦ (1 : Matrix (Fin 12) (Fin 12) ℝ) (Fin.rev i)) ∈
        gsBox ℝ 12 1 12 (fun _ ↦ 1) ∧
      toEuc (0 : Fin 12 → ℝ) = 0 := by
  have hu_bound : ∀ i j : Fin 12, i < j →
      ‖((1 : GL (Fin 12) ℝ) : Matrix (Fin 12) (Fin 12) ℝ) i j‖ ≤ 1 := fun i j hij ↦ by
    change ‖(1 : Matrix (Fin 12) (Fin 12) ℝ) i j‖ ≤ 1
    rw [Matrix.one_apply_ne hij.ne, norm_zero]
    exact zero_le_one
  refine ⟨map_one _, ?_, ?_, ?_, ?_, by ext; simp⟩
  · simp
  · unfold slEnv
    rw [inv_one, matNorm_one]
    norm_num
  · rw [mem_siegelSL, Dynamics.siegelSetGL_def]
    exact ⟨1, fun _ ↦ 1, 1, one_mem _, hu_bound, fun _ ↦ zero_lt_one,
      fun _ _ ↦ by norm_num, one_mem _, by simp⟩
  · simpa using rev_mem_gsBox (𝕜 := ℝ) (n := 12) (M := 1) (u := 1) (k := 1)
      (d := fun _ ↦ 1) (a := fun _ ↦ 1) (one_mem _) hu_bound (one_mem _)
      (fun _ ↦ zero_lt_one) (fun _ ↦ le_rfl)

end PaperLib.Algebra.KTheory.GarlandSiegel.ProjectiveHaarBox

end
