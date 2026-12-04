/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.QuantitativeRectifiability.RieszNewtonianPotential
public import TauCeti.Analysis.BoundedVariation.Perimeter
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import TauCeti.Analysis.Distribution.TestFunction.Divergence

/-!
# Caccioppoli Partition and Distributional Gradient for Riesz Potentials

This module establishes the geometric measure theory bridge between the canonical renormalized
Newtonian potential `rieszPotential` and Caccioppoli partitions for the complementary components
of an $n$-AD-regular closed set $E \subset \mathbb{R}^{n+1}$ ($n \ge 1$):

1. **Orthogonal line splitting (`orthoSplit`, `lineSplit`)**: for every unit vector $e$, a
   volume-preserving linear isometry splitting $\mathbb{R}^{n+1} \cong \mathbb{R} \times
   \mathbb{R}^n$ along $e$ and $e^\perp$.
2. **Compact Eilenberg inequality (`exists_measurable_encard_line_inter_bound`,
   `lintegral_encard_line_inter_le`)**: the integrated fiber cardinality of a compact set along
   lines parallel to $e$ is controlled by $3 \mathrm{vol}(B^n(0, 1)) \mathcal{H}^n(S)$.
3. **1D finite-breakpoints integration by parts**:
   - **Distributional gradient (`integral_rieszPotential_fderiv_eq`)**:
     $\int \Psi \, \partial_e \varphi \, dx = -\int \langle V, e \rangle \varphi \, dx$ for all
     $\varphi \in C^1_c$.
   - **Federer Caccioppoli partition bound (`tsum_perimeter_components_le`)**: for any countable
     open partition $\{U_k\}$ of $E^c$,
     $\sum_k P(U_k; B(0, R)) \le C(n) \mathcal{H}^n(E \cap \overline{B}(0, R))$.
-/

public section

noncomputable section

open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology RealInnerProductSpace Distributions

namespace MeasureTheory

section OrthogonalSplitting

variable {n : ℕ}

/-- Orthonormal basis of the orthogonal complement `(ℝ ∙ e)ᗮ` indexed by `Fin n`. -/
def orthoComplBasis (e : EuclideanSpace ℝ (Fin (n + 1))) (he : ‖e‖ = 1) :
    OrthonormalBasis (Fin n) ℝ (Submodule.span ℝ ({e} : Set (EuclideanSpace ℝ (Fin (n + 1)))))ᗮ :=
  have he0 : e ≠ 0 := norm_ne_zero_iff.mp (by rw [he]; exact one_ne_zero)
  have hfin : Module.finrank ℝ
      (Submodule.span ℝ ({e} : Set (EuclideanSpace ℝ (Fin (n + 1)))))ᗮ = n := by
    have hsum := Submodule.finrank_add_finrank_orthogonal
      (Submodule.span ℝ ({e} : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    have hspan : Module.finrank ℝ
        (Submodule.span ℝ ({e} : Set (EuclideanSpace ℝ (Fin (n + 1))))) = 1 :=
      finrank_span_singleton he0
    rw [hspan, finrank_euclideanSpace_fin] at hsum
    omega
  (stdOrthonormalBasis ℝ
    (Submodule.span ℝ ({e} : Set (EuclideanSpace ℝ (Fin (n + 1)))))ᗮ).reindex (finCongr hfin)

/-- Orthogonal linear isometry equivalence splitting `ℝ^{n+1}` into `ℝ × ℝ^n` along a unit vector
`e` and its orthogonal complement. -/
def orthoSplit (e : EuclideanSpace ℝ (Fin (n + 1))) (he : ‖e‖ = 1) :
    WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)) := by
  let S : Submodule ℝ (EuclideanSpace ℝ (Fin (n + 1))) := Submodule.span ℝ {e}
  let b' := orthoComplBasis e he
  have hee : ⟪e, e⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  have horth : ∀ y : EuclideanSpace ℝ (Fin n),
      ⟪((b'.repr.symm y : Sᗮ) : EuclideanSpace ℝ (Fin (n + 1))), e⟫ = 0 := fun y ↦ by
    have hmem : ((b'.repr.symm y : Sᗮ) : EuclideanSpace ℝ (Fin (n + 1))) ∈ Sᗮ :=
      (b'.repr.symm y).2
    rw [Submodule.mem_orthogonal'] at hmem
    exact hmem e (Submodule.subset_span rfl)
  let fwd : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
    { toFun := fun p ↦ (WithLp.ofLp p).1 • e +
        ((b'.repr.symm (WithLp.ofLp p).2 : Sᗮ) : EuclideanSpace ℝ (Fin (n + 1)))
      map_add' := fun p q ↦ by
        simp only [WithLp.ofLp_add, Prod.fst_add, Prod.snd_add, add_smul, map_add,
          Submodule.coe_add]
        abel
      map_smul' := fun c p ↦ by
        simp only [WithLp.ofLp_smul, Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, smul_eq_mul,
          mul_smul, map_smul, Submodule.coe_smul, smul_add] }
  let inv : EuclideanSpace ℝ (Fin (n + 1)) → WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n)) :=
    fun x ↦ WithLp.toLp 2 (⟪x, e⟫, b'.repr (Sᗮ.orthogonalProjectionOnto x))
  have hleft : Function.LeftInverse inv fwd := fun p ↦ by
    apply WithLp.ofLp_injective 2
    ext1
    · change ⟪(WithLp.ofLp p).1 • e +
          ((b'.repr.symm (WithLp.ofLp p).2 : Sᗮ) : EuclideanSpace ℝ (Fin (n + 1))), e⟫ =
        (WithLp.ofLp p).1
      rw [inner_add_left, inner_smul_left, RCLike.conj_to_real, hee, mul_one, horth, add_zero]
    · change b'.repr (Sᗮ.orthogonalProjectionOnto ((WithLp.ofLp p).1 • e +
          ((b'.repr.symm (WithLp.ofLp p).2 : Sᗮ) : EuclideanSpace ℝ (Fin (n + 1))))) =
        (WithLp.ofLp p).2
      have h1 : Sᗮ.orthogonalProjectionOnto ((WithLp.ofLp p).1 • e) = 0 := by
        refine Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal ?_
        rw [Submodule.orthogonal_orthogonal]
        exact Submodule.smul_mem S _ (Submodule.subset_span rfl)
      have h2 : Sᗮ.orthogonalProjectionOnto
          ((b'.repr.symm (WithLp.ofLp p).2 : Sᗮ) : EuclideanSpace ℝ (Fin (n + 1))) =
          b'.repr.symm (WithLp.ofLp p).2 :=
        Submodule.orthogonalProjectionOnto_mem_subspace_eq_self _
      rw [map_add, h1, zero_add, h2, LinearIsometryEquiv.apply_symm_apply]
  have hright : Function.RightInverse inv fwd := fun x ↦ by
    have hmem : x - ⟪x, e⟫ • e ∈ Sᗮ := by
      rw [Submodule.mem_orthogonal]
      intro u hu
      rw [Submodule.mem_span_singleton] at hu
      obtain ⟨c, rfl⟩ := hu
      rw [inner_smul_left, inner_sub_right, inner_smul_right, hee, mul_one,
        real_inner_comm e x, sub_self, mul_zero]
    have hproj_e : Sᗮ.orthogonalProjectionOnto (⟪x, e⟫ • e) = 0 := by
      refine Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal ?_
      rw [Submodule.orthogonal_orthogonal]
      exact Submodule.smul_mem S _ (Submodule.subset_span rfl)
    have hproj_x : (Sᗮ.orthogonalProjectionOnto x : EuclideanSpace ℝ (Fin (n + 1))) =
        x - ⟪x, e⟫ • e := by
      have hdecomp : x = ⟪x, e⟫ • e + (x - ⟪x, e⟫ • e) := by abel
      conv_lhs => rw [hdecomp]
      rw [map_add, hproj_e, zero_add]
      exact congrArg Subtype.val
        (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨x - ⟪x, e⟫ • e, hmem⟩)
    change ⟪x, e⟫ • e +
      ((b'.repr.symm (b'.repr (Sᗮ.orthogonalProjectionOnto x)) : Sᗮ) :
        EuclideanSpace ℝ (Fin (n + 1))) = x
    rw [LinearIsometryEquiv.symm_apply_apply, hproj_x, add_sub_cancel]
  exact
    { toLinearEquiv := LinearEquiv.ofLinearMap fwd
        { toFun := inv
          map_add' := fun x y ↦ by
            apply WithLp.ofLp_injective 2
            simp [inv, inner_add_left]
          map_smul' := fun c x ↦ by
            apply WithLp.ofLp_injective 2
            simp [inv, inner_smul_left] }
        (LinearMap.ext hright) (LinearMap.ext hleft)
      norm_map' := fun p ↦ by
        have hsq : ‖fwd p‖ ^ 2 = ‖p‖ ^ 2 := by
          have h1 : ‖fwd p‖ ^ 2 =
              ‖(WithLp.ofLp p).1 • e‖ ^ 2 +
                2 * ⟪(WithLp.ofLp p).1 • e,
                  ((b'.repr.symm (WithLp.ofLp p).2 : Sᗮ) : EuclideanSpace ℝ (Fin (n + 1)))⟫ +
                ‖((b'.repr.symm (WithLp.ofLp p).2 : Sᗮ) : EuclideanSpace ℝ (Fin (n + 1)))‖ ^ 2 :=
            norm_add_sq_real _ _
          have hinner : ⟪(WithLp.ofLp p).1 • e,
              ((b'.repr.symm (WithLp.ofLp p).2 : Sᗮ) : EuclideanSpace ℝ (Fin (n + 1)))⟫ = 0 := by
            rw [inner_smul_left, RCLike.conj_to_real, real_inner_comm, horth, mul_zero]
          have hnorm_y :
              ‖((b'.repr.symm (WithLp.ofLp p).2 : Sᗮ) : EuclideanSpace ℝ (Fin (n + 1)))‖ =
                ‖(WithLp.ofLp p).2‖ :=
            b'.repr.symm.norm_map (WithLp.ofLp p).2
          rw [h1, hinner, mul_zero, add_zero, norm_smul, he, mul_one, Real.norm_eq_abs, sq_abs,
            hnorm_y, WithLp.prod_norm_sq_eq_of_L2]
          simp [Real.norm_eq_abs]
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq }

/-- Coordinate splitting map `ℝ × ℝ^n → ℝ^{n+1}` along unit vector `e`. -/
def lineSplit (e : EuclideanSpace ℝ (Fin (n + 1))) (he : ‖e‖ = 1) :
    ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)) :=
  fun p ↦ orthoSplit e he (WithLp.toLp 2 p)

@[simp] lemma lineSplit_apply (e : EuclideanSpace ℝ (Fin (n + 1))) (he : ‖e‖ = 1)
    (t : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    lineSplit e he (t, y) = t • e + ((orthoComplBasis e he).repr.symm y :
      EuclideanSpace ℝ (Fin (n + 1))) := by
  simp [lineSplit, orthoSplit]

lemma lineSplit_sub_fst (e : EuclideanSpace ℝ (Fin (n + 1))) (he : ‖e‖ = 1)
    (t₁ t₂ : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    lineSplit e he (t₁, y) - lineSplit e he (t₂, y) = (t₁ - t₂) • e := by
  simp only [lineSplit_apply, sub_smul]
  abel

lemma norm_lineSplit_sq (e : EuclideanSpace ℝ (Fin (n + 1))) (he : ‖e‖ = 1)
    (t : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    ‖lineSplit e he (t, y)‖ ^ 2 = t ^ 2 + ‖y‖ ^ 2 := by
  rw [lineSplit, (orthoSplit e he).norm_map, WithLp.prod_norm_sq_eq_of_L2]
  simp [Real.norm_eq_abs]

lemma norm_lineSplit_sub_sq (e : EuclideanSpace ℝ (Fin (n + 1))) (he : ‖e‖ = 1)
    (p₁ p₂ : ℝ × EuclideanSpace ℝ (Fin n)) :
    ‖lineSplit e he p₁ - lineSplit e he p₂‖ ^ 2 = (p₁.1 - p₂.1) ^ 2 + ‖p₁.2 - p₂.2‖ ^ 2 := by
  rcases p₁ with ⟨t₁, y₁⟩
  rcases p₂ with ⟨t₂, y₂⟩
  have hsub : lineSplit e he (t₁, y₁) - lineSplit e he (t₂, y₂) =
      lineSplit e he (t₁ - t₂, y₁ - y₂) := by
    simp only [lineSplit_apply, sub_smul, map_sub, Submodule.coe_sub]
    abel
  rw [hsub, norm_lineSplit_sq]

lemma abs_fst_sub_le_norm_lineSplit_sub (e : EuclideanSpace ℝ (Fin (n + 1))) (he : ‖e‖ = 1)
    (p₁ p₂ : ℝ × EuclideanSpace ℝ (Fin n)) :
    |p₁.1 - p₂.1| ≤ ‖lineSplit e he p₁ - lineSplit e he p₂‖ := by
  have hsq : |p₁.1 - p₂.1| ^ 2 ≤ ‖lineSplit e he p₁ - lineSplit e he p₂‖ ^ 2 := by
    rw [sq_abs, norm_lineSplit_sub_sq]
    linarith [sq_nonneg ‖p₁.2 - p₂.2‖]
  nlinarith [abs_nonneg (p₁.1 - p₂.1), norm_nonneg (lineSplit e he p₁ - lineSplit e he p₂)]

lemma norm_snd_sub_le_norm_lineSplit_sub (e : EuclideanSpace ℝ (Fin (n + 1))) (he : ‖e‖ = 1)
    (p₁ p₂ : ℝ × EuclideanSpace ℝ (Fin n)) :
    ‖p₁.2 - p₂.2‖ ≤ ‖lineSplit e he p₁ - lineSplit e he p₂‖ := by
  have hsq : ‖p₁.2 - p₂.2‖ ^ 2 ≤ ‖lineSplit e he p₁ - lineSplit e he p₂‖ ^ 2 := by
    rw [norm_lineSplit_sub_sq]
    linarith [sq_nonneg (p₁.1 - p₂.1)]
  nlinarith [norm_nonneg (p₁.2 - p₂.2), norm_nonneg (lineSplit e he p₁ - lineSplit e he p₂)]

lemma measurePreserving_lineSplit (e : EuclideanSpace ℝ (Fin (n + 1))) (he : ‖e‖ = 1) :
    MeasurePreserving (lineSplit e he) (volume.prod volume) volume :=
  (orthoSplit e he).measurePreserving.comp
    (WithLp.volume_preserving_toLp ℝ (EuclideanSpace ℝ (Fin n)))

lemma lineSplit_homeomorph (e : EuclideanSpace ℝ (Fin (n + 1))) (he : ‖e‖ = 1) :
    ∃ Φ : ℝ × EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin (n + 1)),
      (Φ : ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))) = lineSplit e he :=
  ⟨(WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (EuclideanSpace ℝ (Fin n))).symm.toHomeomorph.trans
      (orthoSplit e he).toHomeomorph, rfl⟩

lemma hasDerivAt_lineSplit (e : EuclideanSpace ℝ (Fin (n + 1))) (he : ‖e‖ = 1)
    (y : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ lineSplit e he (s, y)) e t := by
  have h : (fun s : ℝ ↦ lineSplit e he (s, y)) =
      fun s ↦ s • e + ((orthoComplBasis e he).repr.symm y : EuclideanSpace ℝ (Fin (n + 1))) := by
    funext s; exact lineSplit_apply e he s y
  rw [h]
  simpa using ((hasDerivAt_id t).smul_const e).add_const
    ((orthoComplBasis e he).repr.symm y : EuclideanSpace ℝ (Fin (n + 1)))

end OrthogonalSplitting

section CompactEilenberg

variable {n : ℕ}

/-- Measurable compact Eilenberg bound along a unit direction `e`: for any compact set
$S \subset \mathbb{R}^{n+1}$, there is a measurable majorant $g : \mathbb{R}^n \to [0, \infty]$
dominating the fiber cardinality $\#\{t \in \mathbb{R} : \Phi(t, y) \in S\}$ with
$\int g \, dy \le 3 \mathrm{vol}(B^n(0, 1)) \mathcal{H}^n(S)$. -/
lemma exists_measurable_encard_line_inter_bound
    (e : EuclideanSpace ℝ (Fin (n + 1))) (he : ‖e‖ = 1)
    {S : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hS : IsCompact S) :
    ∃ g : EuclideanSpace ℝ (Fin n) → ℝ≥0∞, Measurable g ∧
      (∀ y, {t : ℝ | lineSplit e he (t, y) ∈ S}.encard ≤ g y) ∧
      ∫⁻ y : EuclideanSpace ℝ (Fin n), g y ∂volume ≤
        3 * volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) * μH[n] S := by
  classical
  obtain ⟨Φ, hΦ⟩ := lineSplit_homeomorph e he
  let I : ℕ → ℤ → Set ℝ := fun k j ↦
    Set.Ico ((j : ℝ) / (2 : ℝ) ^ k) (((j + 1 : ℤ) : ℝ) / (2 : ℝ) ^ k)
  let P : ℕ → ℤ → Set (EuclideanSpace ℝ (Fin n)) := fun k j ↦
    {y | ∃ t ∈ I k j, lineSplit e he (t, y) ∈ S}
  have hP_meas : ∀ k j, MeasurableSet (P k j) := fun k j ↦ by
    have hI_eq : I k j = ⋃ m : ℕ,
        Set.Icc ((j : ℝ) / (2 : ℝ) ^ k)
          (((j + 1 : ℤ) : ℝ) / (2 : ℝ) ^ k - 1 / ((m : ℝ) + 1)) := by
      ext t
      simp only [I, Set.mem_Ico, Set.mem_iUnion, Set.mem_Icc]
      constructor
      · rintro ⟨h1, h2⟩
        obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.mpr h2)
        exact ⟨m, h1, by linarith⟩
      · rintro ⟨m, h1, h2⟩
        have hm : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
        exact ⟨h1, by linarith⟩
    have hP_eq : P k j = ⋃ m : ℕ,
        Prod.snd '' ((Set.Icc ((j : ℝ) / (2 : ℝ) ^ k)
          (((j + 1 : ℤ) : ℝ) / (2 : ℝ) ^ k - 1 / ((m : ℝ) + 1)) ×ˢ Set.univ) ∩
          Φ ⁻¹' S) := by
      ext y
      simp only [P, hI_eq, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_image, Set.mem_inter_iff,
        Set.mem_prod, Set.mem_univ, and_true, Set.mem_preimage, hΦ]
      constructor
      · rintro ⟨t, ⟨m, hm⟩, htS⟩
        exact ⟨m, (t, y), ⟨hm, htS⟩, rfl⟩
      · rintro ⟨m, ⟨t, y'⟩, ⟨hm, htS⟩, rfl⟩
        exact ⟨t, ⟨m, hm⟩, htS⟩
    rw [hP_eq]
    refine MeasurableSet.iUnion fun m ↦ ?_
    have hcomp : IsCompact
        ((Set.Icc ((j : ℝ) / (2 : ℝ) ^ k)
          (((j + 1 : ℤ) : ℝ) / (2 : ℝ) ^ k - 1 / ((m : ℝ) + 1)) ×ˢ Set.univ) ∩
          Φ ⁻¹' S) := by
      have h1 : IsCompact (Φ ⁻¹' S) := Φ.isCompact_preimage.mpr hS
      have h2 : IsClosed
          (Set.Icc ((j : ℝ) / (2 : ℝ) ^ k)
            (((j + 1 : ℤ) : ℝ) / (2 : ℝ) ^ k - 1 / ((m : ℝ) + 1)) ×ˢ
            (Set.univ : Set (EuclideanSpace ℝ (Fin n)))) :=
        isClosed_Icc.prod isClosed_univ
      exact h1.inter_left h2
    exact (hcomp.image continuous_snd).isClosed.measurableSet
  let f : ℕ → EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := fun k y ↦
    ∑' j : ℤ, (P k j).indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) y
  have hf_meas : ∀ k, Measurable (f k) := fun k ↦
    Measurable.tsum fun j ↦ measurable_const.indicator (hP_meas k j)
  have hf_mono : Monotone f := monotone_nat_of_le_succ fun k y ↦ by
    have hsplit : ∀ j : ℤ,
        (P k j).indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) y ≤
          (P (k + 1) (2 * j)).indicator 1 y + (P (k + 1) (2 * j + 1)).indicator 1 y := fun j ↦ by
      by_cases hy : y ∈ P k j
      · have ⟨t, ⟨ht1, ht2⟩, htS⟩ := hy
        have hmid : t < ((2 * j + 1 : ℤ) : ℝ) / (2 : ℝ) ^ (k + 1) ∨
            ((2 * j + 1 : ℤ) : ℝ) / (2 : ℝ) ^ (k + 1) ≤ t := lt_or_ge _ _
        rcases hmid with hlt | hge
        · have hy1 : y ∈ P (k + 1) (2 * j) := by
            refine ⟨t, ⟨?_, ?_⟩, htS⟩
            · have : ((2 * j : ℤ) : ℝ) / (2 : ℝ) ^ (k + 1) = (j : ℝ) / (2 : ℝ) ^ k := by
                push_cast; rw [pow_succ]; ring
              linarith
            · exact_mod_cast hlt
          simp [hy, hy1]
        · have hy2 : y ∈ P (k + 1) (2 * j + 1) := by
            refine ⟨t, ⟨?_, ?_⟩, htS⟩
            · exact_mod_cast hge
            · have : (((2 * j + 1 + 1 : ℤ) : ℝ)) / (2 : ℝ) ^ (k + 1) =
                  ((j + 1 : ℤ) : ℝ) / (2 : ℝ) ^ k := by
                push_cast; rw [pow_succ]; ring
              linarith
          simp [hy, hy2]
      · simp [hy]
    calc f k y
        ≤ ∑' j : ℤ, ((P (k + 1) (2 * j)).indicator 1 y +
            (P (k + 1) (2 * j + 1)).indicator 1 y) :=
          tsum_le_tsum hsplit
      _ = (∑' j : ℤ, (P (k + 1) (2 * j)).indicator 1 y) +
            (∑' j : ℤ, (P (k + 1) (2 * j + 1)).indicator 1 y) :=
          tsum_add
      _ ≤ f (k + 1) y := by
          let g : ℤ → ℝ≥0∞ := fun m ↦
            (P (k + 1) m).indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) y
          change (∑' j : ℤ, g (2 * j)) + (∑' j : ℤ, g (2 * j + 1)) ≤ ∑' m : ℤ, g m
          rw [tsum_eq_iSup_sum, tsum_eq_iSup_sum, ENNReal.iSup_add]
          refine iSup_le fun s₁ ↦ ?_
          rw [ENNReal.add_iSup]
          refine iSup_le fun s₂ ↦ ?_
          have h1 : ∑ j ∈ s₁, g (2 * j) = ∑ m ∈ s₁.image (fun j : ℤ ↦ 2 * j), g m :=
            (Finset.sum_image fun a _ b _ (h : 2 * a = 2 * b) ↦ by omega).symm
          have h2 : ∑ j ∈ s₂, g (2 * j + 1) = ∑ m ∈ s₂.image (fun j : ℤ ↦ 2 * j + 1), g m :=
            (Finset.sum_image fun a _ b _ (h : 2 * a + 1 = 2 * b + 1) ↦ by omega).symm
          have hdisj : Disjoint (s₁.image (fun j : ℤ ↦ 2 * j))
              (s₂.image (fun j : ℤ ↦ 2 * j + 1)) := by
            rw [Finset.disjoint_left]
            intro m hm1 hm2
            obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hm1
            obtain ⟨b, _, hb⟩ := Finset.mem_image.mp hm2
            omega
          rw [h1, h2, ← Finset.sum_union hdisj]
          exact sum_le_tsum _
  have hencard_le : ∀ y : EuclideanSpace ℝ (Fin n),
      {t : ℝ | lineSplit e he (t, y) ∈ S}.encard ≤ ⨆ k : ℕ, f k y := fun y ↦ by
    let A : Set ℝ := {t : ℝ | lineSplit e he (t, y) ∈ S}
    have hfin_bound : ∀ F : Finset ℝ, (F : Set ℝ) ⊆ A → (F.card : ℝ≥0∞) ≤ ⨆ k : ℕ, f k y :=
      fun F hFA ↦ by
        by_cases hcard : F.card ≤ 1
        · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard with h0 | h1
          · simp [h0]
          · obtain ⟨t, rfl⟩ := Finset.card_eq_one.mp h1
            have htA : t ∈ A := hFA (by simp)
            let j : ℤ := ⌊t⌋
            have hyP : y ∈ P 0 j := by
              refine ⟨t, ⟨?_, ?_⟩, htA⟩
              · simpa [I, j] using Int.floor_le t
              · simp only [pow_zero, div_one]; exact_mod_cast Int.lt_floor_add_one t
            calc ((({t} : Finset ℝ).card) : ℝ≥0∞)
                = 1 := by simp
              _ = (P 0 j).indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) y := by simp [hyP]
              _ ≤ f 0 y :=
                  le_tsum (fun m : ℤ ↦ (P 0 m).indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) y) j
              _ ≤ ⨆ k : ℕ, f k y := le_iSup (fun k ↦ f k y) 0
        · have hne_off : ((F ×ˢ F).filter (fun p ↦ p.1 ≠ p.2)).Nonempty := by
            obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (Nat.lt_of_not_le hcard)
            exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hab⟩⟩
          let D : Finset ℝ := ((F ×ˢ F).filter (fun p ↦ p.1 ≠ p.2)).image (fun p ↦ |p.1 - p.2|)
          have hD_ne : D.Nonempty := hne_off.image _
          let d : ℝ := D.min' hD_ne
          have hd_pos : 0 < d := by
            obtain ⟨p, hp, hpeq⟩ := Finset.mem_image.mp (Finset.min'_mem D hD_ne)
            have hne := (Finset.mem_filter.mp hp).2
            change 0 < D.min' hD_ne; rw [← hpeq]; exact abs_pos.mpr (sub_ne_zero.mpr hne)
          obtain ⟨k, hk⟩ : ∃ k : ℕ, (1 : ℝ) / (2 : ℝ) ^ k < d := by
            obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hd_pos (by norm_num : (1 / 2 : ℝ) < 1)
            exact ⟨k, by simpa [one_div, inv_pow] using hk⟩
          let g : ℝ → ℤ := fun t ↦ ⌊t * (2 : ℝ) ^ k⌋
          have hginj : Set.InjOn g (F : Set ℝ) := fun t₁ ht₁ t₂ ht₂ hge ↦ by
            by_contra hne
            have hd_le : d ≤ |t₁ - t₂| :=
              Finset.min'_le D _ (Finset.mem_image.mpr ⟨(t₁, t₂),
                Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ht₁, ht₂⟩, hne⟩, rfl⟩)
            have h1a : (g t₁ : ℝ) ≤ t₁ * (2 : ℝ) ^ k := Int.floor_le _
            have h1b : t₁ * (2 : ℝ) ^ k < (g t₁ : ℝ) + 1 := Int.lt_floor_add_one _
            have h2a : (g t₁ : ℝ) ≤ t₂ * (2 : ℝ) ^ k := hge ▸ Int.floor_le _
            have h2b : t₂ * (2 : ℝ) ^ k < (g t₁ : ℝ) + 1 := hge ▸ Int.lt_floor_add_one _
            have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
            have hdiff : |t₁ - t₂| * (2 : ℝ) ^ k < 1 := by
              rw [← abs_of_pos hpow_pos, ← abs_mul, abs_lt]; constructor <;> linarith
            have hlt : |t₁ - t₂| < 1 / (2 : ℝ) ^ k := (lt_div_iff₀ hpow_pos).mpr hdiff
            linarith
          have hcard_eq : F.card = (F.image g).card := (Finset.card_image_of_injOn hginj).symm
          have hmemP : ∀ j ∈ F.image g, y ∈ P k j := fun j hj ↦ by
            obtain ⟨t, htF, rfl⟩ := Finset.mem_image.mp hj
            refine ⟨t, ⟨?_, ?_⟩, hFA htF⟩
            · rw [div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ k)]; exact Int.floor_le _
            · rw [lt_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ k)]; push_cast
              exact Int.lt_floor_add_one _
          have hsum_card :
              ∑ j ∈ F.image g, (P k j).indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) y =
                ((F.image g).card : ℝ≥0∞) := by
            calc ∑ j ∈ F.image g, (P k j).indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) y
                = ∑ _j ∈ F.image g, (1 : ℝ≥0∞) :=
                  Finset.sum_congr rfl fun j hj ↦ by simp [hmemP j hj]
              _ = ((F.image g).card : ℝ≥0∞) := by simp
          calc (F.card : ℝ≥0∞)
              = ((F.image g).card : ℝ≥0∞) := by rw [hcard_eq]
            _ = ∑ j ∈ F.image g, (P k j).indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) y :=
                hsum_card.symm
            _ ≤ f k y := sum_le_tsum (F.image g)
            _ ≤ ⨆ m : ℕ, f m y := le_iSup (fun m ↦ f m y) k
    by_cases hAfin : A.Finite
    · change A.encard ≤ ⨆ k : ℕ, f k y
      rw [← hAfin.coe_toFinset, Set.encard_coe_eq_coe_finsetCard]
      exact hfin_bound hAfin.toFinset (by simp)
    · change A.encard ≤ ⨆ k : ℕ, f k y
      rw [Set.Infinite.encard_eq hAfin]
      refine top_le_iff.mpr ?_
      by_contra hne
      obtain ⟨N, hN⟩ := ENNReal.exists_nat_gt hne
      obtain ⟨F, hFA, hFcard⟩ := Set.Infinite.exists_subset_card_eq hAfin (N + 1)
      have h1 : ((N + 1 : ℕ) : ℝ≥0∞) ≤ ⨆ k : ℕ, f k y := hFcard ▸ hfin_bound F hFA
      have h2 : (N : ℝ≥0∞) < ((N + 1 : ℕ) : ℝ≥0∞) := by exact_mod_cast Nat.lt_succ_self N
      exact not_lt.mpr h1 (hN.trans h2)
  have hfk_bound : ∀ k : ℕ,
      ∫⁻ y : EuclideanSpace ℝ (Fin n), f k y ∂volume ≤
        3 * volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) * μH[n] S := fun k ↦ by
    let δ : ℝ := (2 : ℝ)⁻¹ ^ (k + 1)
    have hδ_pos : 0 < δ := by positivity
    rw [Measure.hausdorffMeasure_apply]
    have hδ_enn : (0 : ℝ≥0∞) < ENNReal.ofReal δ := ENNReal.ofReal_pos.mpr hδ_pos
    refine le_trans ?_ (mul_le_mul_right (le_iSup₂ (f := fun r (_ : 0 < r) ↦
      ⨅ (t : ℕ → Set (EuclideanSpace ℝ (Fin (n + 1)))) (_ : S ⊆ ⋃ i, t i)
        (_ : ∀ i, Metric.ediam (t i) ≤ r),
        ∑' i, ⨆ _ : (t i).Nonempty, Metric.ediam (t i) ^ (n : ℝ))
      (ENNReal.ofReal δ) hδ_enn) _)
    have hvol_ne0 : 3 * volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) ≠ 0 :=
      mul_ne_zero (by norm_num) (Metric.measure_closedBall_pos volume 0 one_pos).ne'
    have hvol_top : 3 * volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) ≠ ⊤ :=
      ENNReal.mul_ne_top (by norm_num) measure_closedBall_lt_top.ne
    rw [mul_comm, ← ENNReal.div_le_iff hvol_ne0 hvol_top]
    refine le_iInf fun t ↦ le_iInf fun hcov ↦ le_iInf fun hdiam ↦ ?_
    rw [ENNReal.div_le_iff hvol_ne0 hvol_top, mul_comm]
    let c_pt : ℕ → EuclideanSpace ℝ (Fin (n + 1)) := fun i ↦
      if h : (t i).Nonempty then h.some else 0
    let p_pt : ℕ → ℝ × EuclideanSpace ℝ (Fin n) := fun i ↦ Φ.symm (c_pt i)
    let j₀ : ℕ → ℤ := fun i ↦ ⌊(p_pt i).1 * (2 : ℝ) ^ k⌋
    let r_i : ℕ → ℝ := fun i ↦ (Metric.ediam (t i)).toReal
    have hri_eq : ∀ i, ENNReal.ofReal (r_i i) = Metric.ediam (t i) := fun i ↦
      ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hdiam i))
    have hri_le : ∀ i, r_i i ≤ δ := fun i ↦ by
      rw [← ENNReal.ofReal_le_ofReal_iff hδ_pos.le, hri_eq i]; exact hdiam i
    have hpt_bound : ∀ y : EuclideanSpace ℝ (Fin n),
        f k y ≤ ∑' i : ℕ, if (t i).Nonempty then
          3 * (Metric.closedBall (p_pt i).2 (r_i i)).indicator 1 y else 0 := fun y ↦ by
      have hterm : ∀ j : ℤ,
          (P k j).indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) y ≤
            ∑' i : ℕ, if (t i).Nonempty ∧
                j ∈ ({j₀ i - 1, j₀ i, j₀ i + 1} : Finset ℤ) then
              (Metric.closedBall (p_pt i).2 (r_i i)).indicator 1 y else 0 := fun j ↦ by
        by_cases hy : y ∈ P k j
        · have ⟨s, ⟨hs1, hs2⟩, hsS⟩ := hy
          obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov hsS)
          have hne : (t i).Nonempty := ⟨lineSplit e he (s, y), hi⟩
          have hc_mem : c_pt i ∈ t i := by simp only [c_pt, hne, ↓reduceDIte]; exact hne.some_mem
          have hdist : ‖lineSplit e he (s, y) - c_pt i‖ ≤ r_i i := by
            have hed : edist (lineSplit e he (s, y)) (c_pt i) ≤ Metric.ediam (t i) :=
              Metric.edist_le_ediam_of_mem hi hc_mem
            rw [eDist_eq_eNorm_sub, ← ofReal_norm, ← hri_eq i] at hed
            exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hed
          have hc_eq : c_pt i = lineSplit e he (p_pt i) := by
            rw [← hΦ]; exact (Φ.apply_symm_apply (c_pt i)).symm
          rw [hc_eq] at hdist
          have hdy : y ∈ Metric.closedBall (p_pt i).2 (r_i i) := by
            rw [Metric.mem_closedBall, dist_eq_norm]
            exact (norm_snd_sub_le_norm_lineSplit_sub e he (s, y) (p_pt i)).trans hdist
          have hds : |s - (p_pt i).1| ≤ r_i i :=
            (abs_fst_sub_le_norm_lineSplit_sub e he (s, y) (p_pt i)).trans hdist
          have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
          have hds_lt : |s - (p_pt i).1| * (2 : ℝ) ^ k < 1 := by
            have h1 : r_i i * (2 : ℝ) ^ k ≤ 1 / 2 := by
              have : δ * (2 : ℝ) ^ k = 1 / 2 := by simp only [δ, inv_pow, pow_succ]; field_simp
              nlinarith [hri_le i]
            nlinarith
          have hj_mem : j ∈ ({j₀ i - 1, j₀ i, j₀ i + 1} : Finset ℤ) := by
            have hfa : (j₀ i : ℝ) ≤ (p_pt i).1 * (2 : ℝ) ^ k := Int.floor_le _
            have hfb : (p_pt i).1 * (2 : ℝ) ^ k < (j₀ i : ℝ) + 1 := Int.lt_floor_add_one _
            have hsa : (j : ℝ) ≤ s * (2 : ℝ) ^ k := (div_le_iff₀ hpow_pos).mp hs1
            have hsb : s * (2 : ℝ) ^ k < (j : ℝ) + 1 := by
              have := (lt_div_iff₀ hpow_pos).mp hs2; exact_mod_cast this
            have habs : -1 < (s - (p_pt i).1) * (2 : ℝ) ^ k ∧
                (s - (p_pt i).1) * (2 : ℝ) ^ k < 1 := by
              rw [← abs_lt, abs_mul, abs_of_pos hpow_pos]; exact hds_lt
            have hlo_z : j₀ i - 1 ≤ j := by
              have : j₀ i - 2 < j := by exact_mod_cast (by linarith : (j₀ i : ℝ) - 2 < (j : ℝ))
              omega
            have hhi_z : j ≤ j₀ i + 1 := by
              have : j < j₀ i + 2 := by exact_mod_cast (by linarith : (j : ℝ) < (j₀ i : ℝ) + 2)
              omega
            simp only [Finset.mem_insert, Finset.mem_singleton]; omega
          calc (P k j).indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) y
              = 1 := by simp [hy]
            _ = (if (t i).Nonempty ∧ j ∈ ({j₀ i - 1, j₀ i, j₀ i + 1} : Finset ℤ) then
                  (Metric.closedBall (p_pt i).2 (r_i i)).indicator 1 y else 0) := by
                simp [hne, hj_mem, hdy]
            _ ≤ _ := le_tsum (fun m : ℕ ↦
                  if (t m).Nonempty ∧ j ∈ ({j₀ m - 1, j₀ m, j₀ m + 1} : Finset ℤ) then
                    (Metric.closedBall (p_pt m).2 (r_i m)).indicator 1 y else 0) i
        · simp [hy]
      calc f k y
          ≤ ∑' j : ℤ, ∑' i : ℕ, if (t i).Nonempty ∧
              j ∈ ({j₀ i - 1, j₀ i, j₀ i + 1} : Finset ℤ) then
                (Metric.closedBall (p_pt i).2 (r_i i)).indicator 1 y else 0 :=
            tsum_le_tsum hterm
        _ = ∑' i : ℕ, ∑' j : ℤ, if (t i).Nonempty ∧
              j ∈ ({j₀ i - 1, j₀ i, j₀ i + 1} : Finset ℤ) then
                (Metric.closedBall (p_pt i).2 (r_i i)).indicator 1 y else 0 := tsum_comm
        _ ≤ ∑' i : ℕ, if (t i).Nonempty then
              3 * (Metric.closedBall (p_pt i).2 (r_i i)).indicator 1 y else 0 := by
            refine tsum_le_tsum fun i ↦ ?_
            by_cases hne : (t i).Nonempty
            · simp only [hne, true_and, ↓reduceIte]
              rw [tsum_eq_sum (s := ({j₀ i - 1, j₀ i, j₀ i + 1} : Finset ℤ))
                fun j hj ↦ by simp [hj]]
              have hcard_le : ({j₀ i - 1, j₀ i, j₀ i + 1} : Finset ℤ).card ≤ 3 :=
                (Finset.card_insert_le _ _).trans
                  (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans (by simp)) 1)
              calc ∑ j ∈ ({j₀ i - 1, j₀ i, j₀ i + 1} : Finset ℤ),
                    (if j ∈ ({j₀ i - 1, j₀ i, j₀ i + 1} : Finset ℤ) then
                      (Metric.closedBall (p_pt i).2 (r_i i)).indicator 1 y else 0)
                  = ∑ _j ∈ ({j₀ i - 1, j₀ i, j₀ i + 1} : Finset ℤ),
                      (Metric.closedBall (p_pt i).2 (r_i i)).indicator 1 y :=
                    Finset.sum_congr rfl fun j hj ↦ by simp [hj]
                _ = (({j₀ i - 1, j₀ i, j₀ i + 1} : Finset ℤ).card : ℝ≥0∞) *
                      (Metric.closedBall (p_pt i).2 (r_i i)).indicator 1 y := by
                    rw [Finset.sum_const, nsmul_eq_mul]
                _ ≤ 3 * (Metric.closedBall (p_pt i).2 (r_i i)).indicator 1 y :=
                    mul_le_mul_left (by exact_mod_cast hcard_le) _
            · simp [hne]
    have hvol_ball : ∀ i : ℕ, (t i).Nonempty →
        volume (Metric.closedBall (p_pt i).2 (r_i i)) =
          volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) *
            Metric.ediam (t i) ^ (n : ℝ) := fun i _ ↦ by
      rw [Measure.addHaar_closedBall (μ := volume) (p_pt i).2 ENNReal.toReal_nonneg,
        Measure.addHaar_closedBall (μ := volume) (0 : EuclideanSpace ℝ (Fin n)) zero_le_one,
        finrank_euclideanSpace_fin, one_pow, ENNReal.ofReal_one, one_mul,
        ENNReal.ofReal_pow ENNReal.toReal_nonneg, hri_eq i, ENNReal.rpow_natCast, mul_comm]
    calc ∫⁻ y : EuclideanSpace ℝ (Fin n), f k y ∂volume
        ≤ ∫⁻ y : EuclideanSpace ℝ (Fin n), (∑' i : ℕ, if (t i).Nonempty then
            3 * (Metric.closedBall (p_pt i).2 (r_i i)).indicator 1 y else 0) ∂volume :=
          lintegral_mono hpt_bound
      _ = ∑' i : ℕ, ∫⁻ y : EuclideanSpace ℝ (Fin n), (if (t i).Nonempty then
            3 * (Metric.closedBall (p_pt i).2 (r_i i)).indicator 1 y else 0) ∂volume := by
          refine lintegral_tsum fun i ↦ ?_
          by_cases hne : (t i).Nonempty
          · simp only [hne, ↓reduceIte]
            exact (measurable_const.indicator measurableSet_closedBall).const_mul 3 |>.aemeasurable
          · simp only [hne, ↓reduceIte]; exact aemeasurable_const
      _ = ∑' i : ℕ, (3 * volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)) *
            (⨆ _ : (t i).Nonempty, Metric.ediam (t i) ^ (n : ℝ)) := by
          refine tsum_congr fun i ↦ ?_
          by_cases hne : (t i).Nonempty
          · simp only [hne, ↓reduceIte, iSup_pos]
            rw [lintegral_const_mul' 3 _ (by norm_num),
              lintegral_indicator_one measurableSet_closedBall, hvol_ball i hne, mul_assoc]
          · simp [hne]
      _ = 3 * volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) *
            ∑' i : ℕ, ⨆ _ : (t i).Nonempty, Metric.ediam (t i) ^ (n : ℝ) := by
          rw [ENNReal.tsum_mul_left]
  refine ⟨fun y ↦ ⨆ k : ℕ, f k y, Measurable.iSup hf_meas, hencard_le, ?_⟩
  rw [lintegral_iSup hf_meas hf_mono]
  exact iSup_le hfk_bound

/-- Compact Eilenberg inequality along a unit direction `e`:
$\int \#\{t \in \mathbb{R} : \Phi(t, y) \in S\} \, dy \le
3 \mathrm{vol}(B^n(0, 1)) \mathcal{H}^n(S)$. -/
lemma lintegral_encard_line_inter_le
    (e : EuclideanSpace ℝ (Fin (n + 1))) (he : ‖e‖ = 1)
    {S : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hS : IsCompact S) :
    ∫⁻ y : EuclideanSpace ℝ (Fin n),
        {t : ℝ | lineSplit e he (t, y) ∈ S}.encard ∂volume ≤
      3 * volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) * μH[n] S := by
  obtain ⟨g, _, hle, hint⟩ := exists_measurable_encard_line_inter_bound e he hS
  exact (lintegral_mono hle).trans hint

/-- Almost every line parallel to `e` meets a compact set of finite $\mathcal{H}^n$-measure in
finitely many points. -/
lemma ae_finite_line_inter_of_hausdorffMeasure_lt_top
    (e : EuclideanSpace ℝ (Fin (n + 1))) (he : ‖e‖ = 1)
    {S : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hS : IsCompact S)
    (hH : μH[n] S < ⊤) :
    ∀ᵐ y : EuclideanSpace ℝ (Fin n) ∂volume, {t : ℝ | lineSplit e he (t, y) ∈ S}.Finite := by
  obtain ⟨g, hg_meas, hle, hint⟩ := exists_measurable_encard_line_inter_bound e he hS
  have htop : ∫⁻ y : EuclideanSpace ℝ (Fin n), g y ∂volume ≠ ⊤ :=
    (hint.trans_lt (ENNReal.mul_lt_top
      (ENNReal.mul_lt_top (by norm_num) measure_closedBall_lt_top) hH)).ne
  filter_upwards [ae_lt_top hg_meas htop] with y hy
  by_contra hinf
  have h1 := hle y
  rw [Set.Infinite.encard_eq hinf] at h1
  exact hy.ne (top_unique (by simpa using h1))

end CompactEilenberg

section OneDimensionalFTC

/-- 1D integration by parts with finitely many exceptional points: if `g` is continuous on `[a, b]`
and has derivative `g'` at every point of `(a, b) \ F` for a finite set `F`, then
`∫_a^b g φ' = (g b φ b - g a φ a) - ∫_a^b g' φ`. -/
lemma intervalIntegral_mul_deriv_of_finite_bad {g g' φ : ℝ → ℝ}
    (hφ : ContDiff ℝ 1 φ) :
    ∀ (m : ℕ) {F : Finset ℝ} (_ : F.card ≤ m) {a b : ℝ} (_ : a ≤ b)
      (_ : ContinuousOn g (Set.Icc a b)) (_ : IntervalIntegrable g' volume a b)
      (_ : ∀ t ∈ Set.Ioo a b, t ∉ F → HasDerivAt g (g' t) t),
      ∫ t in a..b, g t * deriv φ t =
        (g b * φ b - g a * φ a) - ∫ t in a..b, g' t * φ t := by
  intro m
  induction m with
  | zero =>
    intro F hF a b hab hg_cont hg'_int hderiv
    have hF_empty : F = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hF)
    have hprod_cont : ContinuousOn (fun t ↦ g t * φ t) (Set.Icc a b) :=
      hg_cont.mul hφ.continuous.continuousOn
    have hprod_deriv : ∀ t ∈ Set.Ioo a b,
        HasDerivAt (fun s ↦ g s * φ s) (g' t * φ t + g t * deriv φ t) t := fun t ht ↦
      (hderiv t ht (by simp [hF_empty])).mul
        ((hφ.differentiable one_ne_zero).differentiableAt.hasDerivAt)
    have h1 : IntervalIntegrable (fun t ↦ g' t * φ t) volume a b :=
      hg'_int.mul_continuousOn hφ.continuous.continuousOn
    have h2 : IntervalIntegrable (fun t ↦ g t * deriv φ t) volume a b := by
      have hφ' : Continuous (deriv φ) := hφ.continuous_deriv le_rfl
      exact (hg_cont.mul hφ'.continuousOn).intervalIntegrable_of_Icc hab
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hprod_cont
      hprod_deriv (h1.add h2)
    rw [intervalIntegral.integral_add h1 h2] at hftc
    linarith
  | succ m ih =>
    intro F hF a b hab hg_cont hg'_int hderiv
    by_cases hsplit : ∃ c ∈ F, c ∈ Set.Ioo a b
    · obtain ⟨c, hcF, hac, hcb⟩ := hsplit
      have hcard' : (F.erase c).card ≤ m := by
        have hlt : (F.erase c).card < F.card := Finset.card_erase_lt_of_mem hcF
        omega
      have hc_uIcc : c ∈ Set.uIcc a b := Set.Icc_subset_uIcc ⟨hac.le, hcb.le⟩
      have hleft := ih hcard' hac.le
        (hg_cont.mono (Set.Icc_subset_Icc_right hcb.le))
        (hg'_int.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc hc_uIcc))
        (fun t ht htn ↦ hderiv t ⟨ht.1, ht.2.trans hcb⟩ fun htF ↦
          htn (Finset.mem_erase.mpr ⟨ht.2.ne, htF⟩))
      have hright := ih hcard' hcb.le
        (hg_cont.mono (Set.Icc_subset_Icc_left hac.le))
        (hg'_int.mono_set (Set.uIcc_subset_uIcc hc_uIcc Set.right_mem_uIcc))
        (fun t ht htn ↦ hderiv t ⟨hac.trans ht.1, ht.2⟩ fun htF ↦
          htn (Finset.mem_erase.mpr ⟨ht.1.ne', htF⟩))
      have hφ' : Continuous (deriv φ) := hφ.continuous_deriv le_rfl
      have hl1 : IntervalIntegrable (fun t ↦ g t * deriv φ t) volume a c :=
        ((hg_cont.mono (Set.Icc_subset_Icc_right hcb.le)).mul
          hφ'.continuousOn).intervalIntegrable_of_Icc hac.le
      have hr1 : IntervalIntegrable (fun t ↦ g t * deriv φ t) volume c b :=
        ((hg_cont.mono (Set.Icc_subset_Icc_left hac.le)).mul
          hφ'.continuousOn).intervalIntegrable_of_Icc hcb.le
      have hl2 : IntervalIntegrable (fun t ↦ g' t * φ t) volume a c :=
        (hg'_int.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc hc_uIcc)).mul_continuousOn
          hφ.continuous.continuousOn
      have hr2 : IntervalIntegrable (fun t ↦ g' t * φ t) volume c b :=
        (hg'_int.mono_set (Set.uIcc_subset_uIcc hc_uIcc Set.right_mem_uIcc)).mul_continuousOn
          hφ.continuous.continuousOn
      rw [← intervalIntegral.integral_add_adjacent_intervals hl1 hr1,
        ← intervalIntegral.integral_add_adjacent_intervals hl2 hr2, hleft, hright]
      ring
    · push Not at hsplit
      have hprod_cont : ContinuousOn (fun t ↦ g t * φ t) (Set.Icc a b) :=
        hg_cont.mul hφ.continuous.continuousOn
      have hprod_deriv : ∀ t ∈ Set.Ioo a b,
          HasDerivAt (fun s ↦ g s * φ s) (g' t * φ t + g t * deriv φ t) t := fun t ht ↦
        (hderiv t ht (fun htF ↦ hsplit t htF ht)).mul
          ((hφ.differentiable one_ne_zero).differentiableAt.hasDerivAt)
      have h1 : IntervalIntegrable (fun t ↦ g' t * φ t) volume a b :=
        hg'_int.mul_continuousOn hφ.continuous.continuousOn
      have h2 : IntervalIntegrable (fun t ↦ g t * deriv φ t) volume a b := by
        have hφ' : Continuous (deriv φ) := hφ.continuous_deriv le_rfl
        exact (hg_cont.mul hφ'.continuousOn).intervalIntegrable_of_Icc hab
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hprod_cont
        hprod_deriv (h1.add h2)
      rw [intervalIntegral.integral_add h1 h2] at hftc
      linarith

/-- 1D simultaneous perimeter bound across a countable open partition `{V k}` of `(a, b) \ F`:
every breakpoint in `F` contributes at most `2` across all components simultaneously. -/
lemma sum_abs_intervalIntegral_indicator_deriv_le {V : ℕ → Set ℝ}
    (hV_open : ∀ k, IsOpen (V k)) (hV_disj : Pairwise (Function.onFun Disjoint V))
    (s : Finset ℕ) {φ : ℕ → ℝ → ℝ} (hφ : ∀ k, ContDiff ℝ 1 (φ k))
    (hφ_bd : ∀ k t, |φ k t| ≤ 1) :
    ∀ (m : ℕ) {F : Finset ℝ} (_ : F.card ≤ m) {a b : ℝ} (_ : a ≤ b)
      (_ : ∀ t ∈ Set.Ioo a b, t ∉ F → t ∈ ⋃ k, V k),
      ∑ k ∈ s, |∫ t in a..b, (V k).indicator 1 t * deriv (φ k) t| ≤
        (if ∀ k ∈ s, φ k a = 0 then (0 : ℝ) else 1) +
        (if ∀ k ∈ s, φ k b = 0 then (0 : ℝ) else 1) +
        2 * ((F.filter (fun t ↦ t ∈ Set.Ioo a b)).card : ℝ) := by
  let bd : ℝ → ℝ := fun x ↦ if ∀ k ∈ s, φ k x = 0 then 0 else 1
  have hbd_le : ∀ x, bd x ≤ 1 := fun x ↦ by
    dsimp only [bd]; split_ifs <;> norm_num
  have hbd_nonneg : ∀ x, 0 ≤ bd x := fun x ↦ by
    dsimp only [bd]; split_ifs <;> norm_num
  have habs_le_bd : ∀ k ∈ s, ∀ x, |φ k x| ≤ bd x := fun k hk x ↦ by
    dsimp only [bd]
    split_ifs with h0
    · rw [h0 k hk, abs_zero]
    · exact hφ_bd k x
  have hbase : ∀ {a b : ℝ}, a ≤ b → Set.Ioo a b ⊆ ⋃ k, V k →
      ∑ k ∈ s, |∫ t in a..b, (V k).indicator 1 t * deriv (φ k) t| ≤ bd a + bd b := by
    intro a b hab hcov
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp only [intervalIntegral.integral_same, abs_zero, Finset.sum_const_zero]
      linarith [hbd_nonneg a]
    · have hne : (Set.Ioo a b).Nonempty := ⟨(a + b) / 2, by linarith, by linarith⟩
      obtain ⟨t₀, ht₀⟩ := hne
      obtain ⟨k₀, hk₀⟩ := Set.mem_iUnion.mp (hcov ht₀)
      have hsub_k₀ : Set.Ioo a b ⊆ V k₀ := by
        have hconn : IsConnected (Set.Ioo a b) := isConnected_Ioo hlt
        let W : Set ℝ := ⋃ (k : ℕ) (_ : k ≠ k₀), V k
        have hW_open : IsOpen W := isOpen_iUnion fun k ↦ isOpen_iUnion fun _ ↦ hV_open k
        have hdisj : Disjoint (V k₀) W := by
          rw [Set.disjoint_iUnion_right]
          intro k
          rw [Set.disjoint_iUnion_right]
          intro hk
          exact hV_disj hk.symm
        by_contra hnot
        obtain ⟨t₁, ht₁, ht₁_not⟩ := Set.not_subset.mp hnot
        have ht₁_W : t₁ ∈ W := by
          obtain ⟨k₁, hk₁⟩ := Set.mem_iUnion.mp (hcov ht₁)
          have hne_k : k₁ ≠ k₀ := fun heq ↦ ht₁_not (heq ▸ hk₁)
          exact Set.mem_iUnion.mpr ⟨k₁, Set.mem_iUnion.mpr ⟨hne_k, hk₁⟩⟩
        have hcov2 : Set.Ioo a b ⊆ V k₀ ∪ W := fun t ht ↦ by
          obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (hcov ht)
          by_cases heq : k = k₀
          · exact Or.inl (heq ▸ hk)
          · exact Or.inr (Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨heq, hk⟩⟩)
        obtain ⟨t, _, ht1, ht2⟩ := hconn.isPreconnected (V k₀) W (hV_open k₀) hW_open hcov2
          ⟨t₀, ht₀, hk₀⟩ ⟨t₁, ht₁, ht₁_W⟩
        exact Set.disjoint_left.mp hdisj ht1 ht2
      have hzero : ∀ k ∈ s, k ≠ k₀ →
          ∫ t in a..b, (V k).indicator 1 t * deriv (φ k) t = 0 := fun k _ hne_k ↦ by
        rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]
        refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
        have hnot : t ∉ V k := Set.disjoint_left.mp (hV_disj hne_k.symm) (hsub_k₀ ht)
        simp [hnot]
      have hk₀_val :
          ∫ t in a..b, (V k₀).indicator 1 t * deriv (φ k₀) t = φ k₀ b - φ k₀ a := by
        have heq :
            ∫ t in a..b, (V k₀).indicator 1 t * deriv (φ k₀) t =
              ∫ t in a..b, deriv (φ k₀) t := by
          rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
            integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
          refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
          simp [hsub_k₀ ht]
        rw [heq]
        exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
          (hφ k₀).continuous.continuousOn
          (fun t _ ↦ ((hφ k₀).differentiable one_ne_zero).differentiableAt.hasDerivAt)
          (((hφ k₀).continuous_deriv le_rfl).intervalIntegrable a b)
      have hsum_eq :
          ∑ k ∈ s, |∫ t in a..b, (V k).indicator 1 t * deriv (φ k) t| =
            if k₀ ∈ s then |φ k₀ b - φ k₀ a| else 0 := by
        by_cases hk₀s : k₀ ∈ s
        · simp only [hk₀s, ↓reduceIte]
          rw [Finset.sum_eq_single k₀
            (fun k hks hne ↦ by rw [hzero k hks hne, abs_zero])
            (fun h ↦ absurd hk₀s h), hk₀_val]
        · simp only [hk₀s, ↓reduceIte]
          refine Finset.sum_eq_zero fun k hks ↦ ?_
          have hne : k ≠ k₀ := fun heq ↦ hk₀s (heq ▸ hks)
          rw [hzero k hks hne, abs_zero]
      rw [hsum_eq]
      split_ifs with hk₀s
      · calc |φ k₀ b - φ k₀ a|
            ≤ |φ k₀ b| + |φ k₀ a| := abs_sub _ _
          _ ≤ bd b + bd a := add_le_add (habs_le_bd k₀ hk₀s b) (habs_le_bd k₀ hk₀s a)
          _ = bd a + bd b := add_comm _ _
      · linarith [hbd_nonneg a, hbd_nonneg b]
  intro m
  induction m with
  | zero =>
    intro F hF a b hab hcov
    have hF_empty : F = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hF)
    have hcov' : Set.Ioo a b ⊆ ⋃ k, V k := fun t ht ↦ hcov t ht (by simp [hF_empty])
    simpa [hF_empty, bd] using hbase hab hcov'
  | succ m ih =>
    intro F hF a b hab hcov
    by_cases hsplit : ∃ c ∈ F, c ∈ Set.Ioo a b
    · obtain ⟨c, hcF, hac, hcb⟩ := hsplit
      have hcard' : (F.erase c).card ≤ m := by
        have hlt : (F.erase c).card < F.card := Finset.card_erase_lt_of_mem hcF
        omega
      have hleft := ih hcard' hac.le fun t ht htn ↦
        hcov t ⟨ht.1, ht.2.trans hcb⟩ fun htF ↦ htn (Finset.mem_erase.mpr ⟨ht.2.ne, htF⟩)
      have hright := ih hcard' hcb.le fun t ht htn ↦
        hcov t ⟨hac.trans ht.1, ht.2⟩ fun htF ↦ htn (Finset.mem_erase.mpr ⟨ht.1.ne', htF⟩)
      have hint_ab : ∀ k, ∀ u v : ℝ, u ≤ v →
          IntervalIntegrable (fun t ↦ (V k).indicator 1 t * deriv (φ k) t) volume u v :=
        fun k u v huv ↦ by
          have hφ' : Continuous (deriv (φ k)) := (hφ k).continuous_deriv le_rfl
          have hint' : IntervalIntegrable (deriv (φ k)) volume u v :=
            hφ'.intervalIntegrable u v
          refine hint'.norm.mono_fun' ?_ (ae_of_all _ fun t ↦ ?_)
          · exact ((measurable_const.indicator (hV_open k).measurableSet).mul
              hφ'.measurable).aestronglyMeasurable
          · by_cases ht : t ∈ V k <;> simp [ht]
      have hsum_split :
          ∑ k ∈ s, |∫ t in a..b, (V k).indicator 1 t * deriv (φ k) t| ≤
            (∑ k ∈ s, |∫ t in a..c, (V k).indicator 1 t * deriv (φ k) t|) +
            (∑ k ∈ s, |∫ t in c..b, (V k).indicator 1 t * deriv (φ k) t|) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun k _ ↦ ?_
        rw [← intervalIntegral.integral_add_adjacent_intervals
          (hint_ab k a c hac.le) (hint_ab k c b hcb.le)]
        exact abs_add_le _ _
      have hfilt_card :
          ((F.erase c).filter (fun t ↦ t ∈ Set.Ioo a c)).card +
            ((F.erase c).filter (fun t ↦ t ∈ Set.Ioo c b)).card + 1 ≤
          (F.filter (fun t ↦ t ∈ Set.Ioo a b)).card := by
        have hdisj_f : Disjoint ((F.erase c).filter (fun t ↦ t ∈ Set.Ioo a c))
            ((F.erase c).filter (fun t ↦ t ∈ Set.Ioo c b)) := by
          rw [Finset.disjoint_left]
          intro t ht1 ht2
          linarith [(Finset.mem_filter.mp ht1).2.2, (Finset.mem_filter.mp ht2).2.1]
        have hsub_f : ((F.erase c).filter (fun t ↦ t ∈ Set.Ioo a c)) ∪
            ((F.erase c).filter (fun t ↦ t ∈ Set.Ioo c b)) ⊆
            (F.filter (fun t ↦ t ∈ Set.Ioo a b)).erase c := by
          intro t ht
          rcases Finset.mem_union.mp ht with h1 | h2
          · obtain ⟨htF, ht1, ht2⟩ := Finset.mem_filter.mp h1
            exact Finset.mem_erase.mpr ⟨ht2.ne,
              Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase htF, ht1, ht2.trans hcb⟩⟩
          · obtain ⟨htF, ht1, ht2⟩ := Finset.mem_filter.mp h2
            exact Finset.mem_erase.mpr ⟨ht1.ne',
              Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase htF, hac.trans ht1, ht2⟩⟩
        have hc_in : c ∈ F.filter (fun t ↦ t ∈ Set.Ioo a b) :=
          Finset.mem_filter.mpr ⟨hcF, hac, hcb⟩
        have h1 := Finset.card_le_card hsub_f
        rw [Finset.card_union_of_disjoint hdisj_f, Finset.card_erase_of_mem hc_in] at h1
        have hpos : 1 ≤ (F.filter (fun t ↦ t ∈ Set.Ioo a b)).card :=
          Finset.card_pos.mpr ⟨c, hc_in⟩
        omega
      have hfilt_real :
          (((F.erase c).filter (fun t ↦ t ∈ Set.Ioo a c)).card : ℝ) +
            (((F.erase c).filter (fun t ↦ t ∈ Set.Ioo c b)).card : ℝ) + 1 ≤
          ((F.filter (fun t ↦ t ∈ Set.Ioo a b)).card : ℝ) := by
        exact_mod_cast hfilt_card
      have hbc : bd c ≤ 1 := hbd_le c
      dsimp only [bd] at hbc hleft hright ⊢
      linarith
    · push Not at hsplit
      have hcov' : Set.Ioo a b ⊆ ⋃ k, V k := fun t ht ↦ hcov t ht (fun htF ↦ hsplit t htF ht)
      have hnonneg : (0 : ℝ) ≤ 2 * ((F.filter (fun t ↦ t ∈ Set.Ioo a b)).card : ℝ) := by
        positivity
      dsimp only [bd] at hbase
      linarith [hbase hab hcov']

end OneDimensionalFTC

section DistributionalGradientAndPerimeter

variable {n : ℕ}

/-- Auxiliary 1D slice identity for `integral_rieszPotential_fderiv_eq`. -/
private lemma integral_rieszPotential_fderiv_slice_eq {A : ℝ} (hn : 1 ≤ n)
    {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))} (hμ : HasUpperGrowth n A μ)
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hμ_supp : ∀ x ∈ Eᶜ, ∃ δ > 0, μ (Metric.ball x δ) = 0)
    {z₀ : EuclideanSpace ℝ (Fin (n + 1))} {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hz₀ : μ (Metric.ball z₀ δ₀) = 0)
    (e : EuclideanSpace ℝ (Fin (n + 1))) (he : ‖e‖ = 1)
    {φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hφ : ContDiff ℝ 1 φ)
    {R : ℝ} (hR_pos : 0 < R) (hsupp : tsupport φ ⊆ Metric.ball 0 R)
    (hΨ_cont : Continuous (rieszPotential n μ z₀))
    {y : EuclideanSpace ℝ (Fin n)}
    (hy_fin : {t : ℝ | lineSplit e he (t, y) ∈ E ∩ Metric.closedBall 0 R}.Finite)
    (hy_int : Integrable (fun t : ℝ ↦ ⟪rieszDiff n μ (lineSplit e he (t, y)) z₀, e⟫ *
      (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (2 * R)).indicator 1
        (lineSplit e he (t, y))) volume) :
    ∫ t : ℝ, rieszPotential n μ z₀ (lineSplit e he (t, y)) *
        fderiv ℝ φ (lineSplit e he (t, y)) e ∂volume =
      - ∫ t : ℝ, ⟪rieszDiff n μ (lineSplit e he (t, y)) z₀, e⟫ *
          φ (lineSplit e he (t, y)) ∂volume := by
  by_cases hyR : ‖y‖ < R
  · set L : ℝ := √(R ^ 2 - ‖y‖ ^ 2)
    have hL_pos : 0 < L := Real.sqrt_pos.mpr (by nlinarith [norm_nonneg y])
    have hL_sq : L ^ 2 = R ^ 2 - ‖y‖ ^ 2 := Real.sq_sqrt (by nlinarith [norm_nonneg y])
    have hout_ball : ∀ t : ℝ, L ≤ |t| → lineSplit e he (t, y) ∉ Metric.ball 0 R := fun t ht ↦ by
      rw [Metric.mem_ball, dist_zero_right, not_lt]
      have hsq : R ^ 2 ≤ ‖lineSplit e he (t, y)‖ ^ 2 := by
        rw [norm_lineSplit_sq]
        have ht2 : L ^ 2 ≤ t ^ 2 := by
          rw [← sq_abs t]
          exact pow_le_pow_left₀ hL_pos.le ht 2
        linarith
      nlinarith [norm_nonneg (lineSplit e he (t, y))]
    have hφ_out : ∀ t : ℝ, L ≤ |t| → φ (lineSplit e he (t, y)) = 0 := fun t ht ↦
      image_eq_zero_of_notMem_tsupport fun hmem ↦ hout_ball t ht (hsupp hmem)
    have hf'_out : ∀ t : ℝ, L ≤ |t| → fderiv ℝ φ (lineSplit e he (t, y)) e = 0 := fun t ht ↦ by
      have hx_not : lineSplit e he (t, y) ∉ tsupport φ := fun hmem ↦ hout_ball t ht (hsupp hmem)
      rw [fderiv_of_notMem_tsupport ℝ hx_not, zero_apply]
    have hlin_eq : (fun s : ℝ ↦ lineSplit e he (s, y)) =
        fun s ↦ s • e + ((orthoComplBasis e he).repr.symm y :
          EuclideanSpace ℝ (Fin (n + 1))) := by
      funext s; exact lineSplit_apply e he s y
    have hLHS_eq :
        ∫ t : ℝ, rieszPotential n μ z₀ (lineSplit e he (t, y)) *
            fderiv ℝ φ (lineSplit e he (t, y)) e ∂volume =
          ∫ t in (-L)..L, rieszPotential n μ z₀ (lineSplit e he (t, y)) *
            deriv (fun s ↦ φ (lineSplit e he (s, y))) t := by
      have hcompl : ∀ t ∉ Set.Ioc (-L) L,
          rieszPotential n μ z₀ (lineSplit e he (t, y)) *
            fderiv ℝ φ (lineSplit e he (t, y)) e = 0 := fun t ht ↦ by
        have habs : L ≤ |t| := by
          rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at ht
          rcases ht with h1 | h2
          · rw [abs_of_nonpos (by linarith)]; linarith
          · rw [abs_of_pos (by linarith)]; linarith
        rw [hf'_out t habs, mul_zero]
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hcompl,
        ← intervalIntegral.integral_of_le (by linarith : -L ≤ L)]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      have hd : HasDerivAt (fun s ↦ φ (lineSplit e he (s, y)))
          (fderiv ℝ φ (lineSplit e he (t, y)) e) t :=
        ((hφ.differentiable one_ne_zero).differentiableAt.hasFDerivAt.comp_hasDerivAt t
          (hasDerivAt_lineSplit e he y t))
      rw [hd.deriv]
    have hRHS_eq :
        ∫ t : ℝ, ⟪rieszDiff n μ (lineSplit e he (t, y)) z₀, e⟫ *
            φ (lineSplit e he (t, y)) ∂volume =
          ∫ t in (-L)..L, ⟪rieszDiff n μ (lineSplit e he (t, y)) z₀, e⟫ *
            φ (lineSplit e he (t, y)) := by
      have hcompl : ∀ t ∉ Set.Ioc (-L) L,
          ⟪rieszDiff n μ (lineSplit e he (t, y)) z₀, e⟫ *
            φ (lineSplit e he (t, y)) = 0 := fun t ht ↦ by
        have habs : L ≤ |t| := by
          rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at ht
          rcases ht with h1 | h2
          · rw [abs_of_nonpos (by linarith)]; linarith
          · rw [abs_of_pos (by linarith)]; linarith
        rw [hφ_out t habs, mul_zero]
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hcompl,
        ← intervalIntegral.integral_of_le (by linarith : -L ≤ L)]
    rw [hLHS_eq, hRHS_eq]
    have hφ_slice : ContDiff ℝ 1 (fun s : ℝ ↦ φ (lineSplit e he (s, y))) := by
      have hlin : ContDiff ℝ 1 (fun s : ℝ ↦ lineSplit e he (s, y)) := by
        rw [hlin_eq]
        exact (contDiff_id.smul contDiff_const).add contDiff_const
      exact hφ.comp hlin
    have hg_cont : ContinuousOn (fun s : ℝ ↦ rieszPotential n μ z₀ (lineSplit e he (s, y)))
        (Set.Icc (-L) L) := by
      have hlin : Continuous (fun s : ℝ ↦ lineSplit e he (s, y)) := by
        rw [hlin_eq]
        exact (continuous_id.smul continuous_const).add continuous_const
      exact (hΨ_cont.comp hlin).continuousOn
    have hg'_int : IntervalIntegrable
        (fun t : ℝ ↦ ⟪rieszDiff n μ (lineSplit e he (t, y)) z₀, e⟫) volume (-L) L := by
      have hint_Ioc : IntegrableOn
          (fun t : ℝ ↦ ⟪rieszDiff n μ (lineSplit e he (t, y)) z₀, e⟫)
          (Set.Ioc (-L) L) volume := by
        refine (hy_int.integrableOn (s := Set.Ioc (-L) L)).congr_fun (fun t ht ↦ ?_)
          measurableSet_Ioc
        have hmem2R : lineSplit e he (t, y) ∈
            Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (2 * R) := by
          rw [Metric.mem_ball, dist_zero_right]
          have hsq : ‖lineSplit e he (t, y)‖ ^ 2 ≤ R ^ 2 := by
            rw [norm_lineSplit_sq]
            have ht2 : t ^ 2 ≤ L ^ 2 := sq_le_sq' (by linarith [ht.1]) ht.2
            linarith
          nlinarith [norm_nonneg (lineSplit e he (t, y))]
        dsimp only
        rw [Set.indicator_of_mem hmem2R, Pi.one_apply, mul_one]
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith : -L ≤ L)).mpr hint_Ioc
    have hderiv_off : ∀ t ∈ Set.Ioo (-L) L, t ∉ hy_fin.toFinset →
        HasDerivAt (fun s ↦ rieszPotential n μ z₀ (lineSplit e he (s, y)))
          ⟪rieszDiff n μ (lineSplit e he (t, y)) z₀, e⟫ t := fun t ht htn ↦ by
      have hinR : lineSplit e he (t, y) ∈ Metric.closedBall 0 R := by
        rw [Metric.mem_closedBall, dist_zero_right]
        have hsq : ‖lineSplit e he (t, y)‖ ^ 2 ≤ R ^ 2 := by
          rw [norm_lineSplit_sq]
          have ht2 : t ^ 2 ≤ L ^ 2 := sq_le_sq' (by linarith [ht.1]) ht.2.le
          linarith
        nlinarith [norm_nonneg (lineSplit e he (t, y))]
      have hnotE : lineSplit e he (t, y) ∈ Eᶜ := fun hE ↦
        htn (hy_fin.mem_toFinset.mpr ⟨hE, hinR⟩)
      obtain ⟨δ₁, hδ₁, hball₁⟩ := hμ_supp _ hnotE
      set δ : ℝ := min δ₁ δ₀
      have hδ : 0 < δ := lt_min hδ₁ hδ₀
      have hfd := hasFDerivAt_rieszPotential hn hμ hδ
        (measure_mono_null (Metric.ball_subset_ball (min_le_left _ _)) hball₁)
        (measure_mono_null (Metric.ball_subset_ball (min_le_right _ _)) hz₀)
      have hc := hfd.comp_hasDerivAt t (hasDerivAt_lineSplit e he y t)
      rw [innerSL_apply_apply] at hc
      exact hc
    have hftc := intervalIntegral_mul_deriv_of_finite_bad hφ_slice hy_fin.toFinset.card le_rfl
      (by linarith : -L ≤ L) hg_cont hg'_int hderiv_off
    have hbd1 : φ (lineSplit e he (L, y)) = 0 := hφ_out L (by rw [abs_of_pos hL_pos])
    have hbd2 : φ (lineSplit e he (-L, y)) = 0 := hφ_out (-L) (by rw [abs_neg, abs_of_pos hL_pos])
    rw [hbd1, hbd2] at hftc
    linarith
  · push Not at hyR
    have hout : ∀ t : ℝ, lineSplit e he (t, y) ∉ Metric.ball 0 R := fun t ↦ by
      rw [Metric.mem_ball, dist_zero_right, not_lt]
      have hsq : R ^ 2 ≤ ‖lineSplit e he (t, y)‖ ^ 2 := by
        rw [norm_lineSplit_sq]
        have hy2 : R ^ 2 ≤ ‖y‖ ^ 2 := pow_le_pow_left₀ hR_pos.le hyR 2
        linarith [sq_nonneg t]
      nlinarith [norm_nonneg (lineSplit e he (t, y))]
    have h1 : ∀ t : ℝ, rieszPotential n μ z₀ (lineSplit e he (t, y)) *
        fderiv ℝ φ (lineSplit e he (t, y)) e = 0 := fun t ↦ by
      have hx_not : lineSplit e he (t, y) ∉ tsupport φ := fun hmem ↦ hout t (hsupp hmem)
      rw [fderiv_of_notMem_tsupport ℝ hx_not, zero_apply, mul_zero]
    have h2 : ∀ t : ℝ, ⟪rieszDiff n μ (lineSplit e he (t, y)) z₀, e⟫ *
        φ (lineSplit e he (t, y)) = 0 := fun t ↦ by
      have hx_not : lineSplit e he (t, y) ∉ tsupport φ := fun hmem ↦ hout t (hsupp hmem)
      rw [image_eq_zero_of_notMem_tsupport hx_not, mul_zero]
    simp_rw [h1, h2]
    simp

/-- **Distributional gradient of the renormalized Newtonian potential**: for any upper-$n$-regular
measure $\mu$ supported in a closed set $E$ with locally finite $\mathcal{H}^n$-measure,
$\int \Psi \, \partial_e \varphi \, dx = -\int \langle V, e \rangle \varphi \, dx$ for every
unit vector $e$ and every $\varphi \in C^1_c(\mathbb{R}^{n+1})$. -/
lemma integral_rieszPotential_fderiv_eq {A : ℝ} (hn : 1 ≤ n)
    {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))} [SigmaFinite μ] (hμ : HasUpperGrowth n A μ)
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hE_closed : IsClosed E)
    (hE_haus : ∀ R > 0, μH[n] (E ∩ Metric.closedBall 0 R) < ⊤)
    (hμ_supp : ∀ x ∈ Eᶜ, ∃ δ > 0, μ (Metric.ball x δ) = 0)
    {z₀ : EuclideanSpace ℝ (Fin (n + 1))} {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hz₀ : μ (Metric.ball z₀ δ₀) = 0)
    (e : EuclideanSpace ℝ (Fin (n + 1))) (he : ‖e‖ = 1)
    {φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hφc : HasCompactSupport φ) :
    ∫ x, rieszPotential n μ z₀ x * fderiv ℝ φ x e ∂volume =
      - ∫ x, ⟪rieszDiff n μ x z₀, e⟫ * φ x ∂volume := by
  obtain ⟨R, hR_pos, hsupp⟩ : ∃ R > 0, tsupport φ ⊆ Metric.ball 0 R := by
    obtain ⟨R₀, hR₀⟩ := hφc.isBounded.subset_ball 0
    exact ⟨max R₀ 1, lt_of_lt_of_le one_pos (le_max_right _ _),
      hR₀.trans (Metric.ball_subset_ball (le_max_left _ _))⟩
  obtain ⟨Φ, hΦ⟩ := lineSplit_homeomorph e he
  have hmp : MeasurePreserving Φ (volume.prod volume) volume := by
    rw [hΦ]
    exact measurePreserving_lineSplit e he
  have hΨ_cont : Continuous (rieszPotential n μ z₀) := continuous_rieszPotential hn hμ hδ₀ hz₀
  have hf'_cont : Continuous (fun x ↦ fderiv ℝ φ x e) :=
    (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hLHS_supp : HasCompactSupport (fun x ↦ rieszPotential n μ z₀ x * fderiv ℝ φ x e) :=
    HasCompactSupport.of_support_subset_isCompact hφc fun x hx ↦ by
      by_contra hnot
      exact hx (by
        dsimp only
        rw [fderiv_of_notMem_tsupport ℝ hnot, zero_apply, mul_zero])
  have hLHS_int : Integrable (fun x ↦ rieszPotential n μ z₀ x * fderiv ℝ φ x e) volume :=
    (hΨ_cont.mul hf'_cont).integrable_of_hasCompactSupport hLHS_supp
  have hRHS_int : Integrable (fun x ↦ ⟪rieszDiff n μ x z₀, e⟫ * φ x) volume := by
    have hV_int : IntegrableOn (fun x ↦ rieszDiff n μ x z₀) (Metric.ball 0 R) volume :=
      integrableOn_rieszDiff_ball hμ hδ₀ hz₀ 0 hR_pos
    have hinner_int : IntegrableOn (fun x ↦ ⟪rieszDiff n μ x z₀, e⟫) (Metric.ball 0 R) volume :=
      (innerSL ℝ e).integrable_comp hV_int |>.congr
        (ae_of_all _ fun x ↦ by simp [innerSL_apply_apply, real_inner_comm])
    obtain ⟨Mφ, hMφ⟩ :=
      (isCompact_closedBall (x := (0 : EuclideanSpace ℝ (Fin (n + 1))))
        (r := R)).exists_bound_of_continuousOn hφ.continuous.continuousOn
    have hmul_on : IntegrableOn (fun x ↦ ⟪rieszDiff n μ x z₀, e⟫ * φ x) (Metric.ball 0 R) volume :=
      (hinner_int.norm.mul_const Mφ).mono'
        (hinner_int.aestronglyMeasurable.mul hφ.continuous.aestronglyMeasurable)
        (ae_restrict_of_forall_mem measurableSet_ball fun x hx ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_left
            (by simpa [Real.norm_eq_abs] using hMφ x (Metric.ball_subset_closedBall hx))
            (abs_nonneg _))
    have hind : Integrable
        ((Metric.ball 0 R).indicator (fun x ↦ ⟪rieszDiff n μ x z₀, e⟫ * φ x)) volume :=
      (integrable_indicator_iff measurableSet_ball).mpr hmul_on
    refine hind.congr (ae_of_all _ fun x ↦ ?_)
    by_cases hx : x ∈ Metric.ball 0 R
    · simp [hx]
    · have hx_not : x ∉ tsupport φ := fun h ↦ hx (hsupp h)
      simp [hx, image_eq_zero_of_notMem_tsupport hx_not]
  have hLHS_fub :
      ∫ x, rieszPotential n μ z₀ x * fderiv ℝ φ x e ∂volume =
        ∫ y : EuclideanSpace ℝ (Fin n),
          (∫ t : ℝ, rieszPotential n μ z₀ (lineSplit e he (t, y)) *
            fderiv ℝ φ (lineSplit e he (t, y)) e ∂volume) ∂volume := by
    have h1 := (hmp.integral_comp Φ.measurableEmbedding
      (fun x ↦ rieszPotential n μ z₀ x * fderiv ℝ φ x e)).symm
    have h2 : Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
        rieszPotential n μ z₀ (Φ p) * fderiv ℝ φ (Φ p) e) (volume.prod volume) :=
      (hmp.integrable_comp_emb Φ.measurableEmbedding).mpr hLHS_int
    rw [h1, integral_prod_symm _ h2]
    simp only [hΦ]
  have hRHS_fub :
      ∫ x, ⟪rieszDiff n μ x z₀, e⟫ * φ x ∂volume =
        ∫ y : EuclideanSpace ℝ (Fin n),
          (∫ t : ℝ, ⟪rieszDiff n μ (lineSplit e he (t, y)) z₀, e⟫ *
            φ (lineSplit e he (t, y)) ∂volume) ∂volume := by
    have h1 := (hmp.integral_comp Φ.measurableEmbedding
      (fun x ↦ ⟪rieszDiff n μ x z₀, e⟫ * φ x)).symm
    have h2 : Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
        ⟪rieszDiff n μ (Φ p) z₀, e⟫ * φ (Φ p)) (volume.prod volume) :=
      (hmp.integrable_comp_emb Φ.measurableEmbedding).mpr hRHS_int
    rw [h1, integral_prod_symm _ h2]
    simp only [hΦ]
  have hslice_fin : ∀ᵐ y : EuclideanSpace ℝ (Fin n) ∂volume,
      {t : ℝ | lineSplit e he (t, y) ∈ E ∩ Metric.closedBall 0 R}.Finite :=
    ae_finite_line_inter_of_hausdorffMeasure_lt_top e he
      ((isCompact_closedBall 0 R).inter_left hE_closed) (hE_haus R hR_pos)
  have hslice_int : ∀ᵐ y : EuclideanSpace ℝ (Fin n) ∂volume,
      Integrable (fun t : ℝ ↦ ⟪rieszDiff n μ (lineSplit e he (t, y)) z₀, e⟫ *
        (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (2 * R)).indicator 1
          (lineSplit e he (t, y))) volume := by
    have hV_int : IntegrableOn (fun x ↦ rieszDiff n μ x z₀) (Metric.ball 0 (2 * R)) volume :=
      integrableOn_rieszDiff_ball hμ hδ₀ hz₀ 0 (by positivity)
    have hinner_int :
        IntegrableOn (fun x ↦ ⟪rieszDiff n μ x z₀, e⟫) (Metric.ball 0 (2 * R)) volume :=
      (innerSL ℝ e).integrable_comp hV_int |>.congr
        (ae_of_all _ fun x ↦ by simp [innerSL_apply_apply, real_inner_comm])
    have hind : Integrable (fun x ↦ ⟪rieszDiff n μ x z₀, e⟫ *
        (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (2 * R)).indicator 1 x) volume := by
      have h1 := (integrable_indicator_iff measurableSet_ball).mpr hinner_int
      refine h1.congr (ae_of_all _ fun x ↦ ?_)
      by_cases hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (2 * R) <;> simp [hx]
    have hprod : Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
        ⟪rieszDiff n μ (Φ p) z₀, e⟫ *
          (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (2 * R)).indicator 1 (Φ p))
        (volume.prod volume) :=
      (hmp.integrable_comp_emb Φ.measurableEmbedding).mpr hind
    simpa only [hΦ] using hprod.prod_left_ae
  rw [hLHS_fub, hRHS_fub, ← integral_neg]
  refine integral_congr_ae ?_
  filter_upwards [hslice_fin, hslice_int] with y hy_fin hy_int
  exact integral_rieszPotential_fderiv_slice_eq hn hμ hμ_supp hδ₀ hz₀ e he hφ hR_pos hsupp hΨ_cont
    hy_fin hy_int

/-- Auxiliary lemma: a finite sum of suprema over a nonempty index type equals the supremum over
choice functions. -/
private lemma finset_sum_iSup_le {α ι : Type*} [Nonempty ι] (s : Finset α)
    (F : α → ι → ℝ≥0∞) {B : ℝ≥0∞}
    (hB : ∀ Φ : α → ι, ∑ k ∈ s, F k (Φ k) ≤ B) :
    ∑ k ∈ s, ⨆ i : ι, F k i ≤ B := by
  classical
  induction s using Finset.induction_on generalizing B with
  | empty =>
    simp only [Finset.sum_empty]
    exact zero_le
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, ENNReal.iSup_add]
    refine iSup_le fun i₀ ↦ ?_
    rw [add_comm]
    have hle : ∑ k ∈ s, ⨆ i : ι, F k i ≤
        ⨆ (Φ : α → ι), ∑ k ∈ s, F k (Φ k) := by
      refine ih (B := ⨆ (Φ : α → ι), ∑ k ∈ s, F k (Φ k)) fun Φ ↦
        le_iSup (fun Ψ : α → ι ↦ ∑ k ∈ s, F k (Ψ k)) Φ
    calc (∑ k ∈ s, ⨆ i : ι, F k i) + F a i₀
        ≤ (⨆ (Φ : α → ι), ∑ k ∈ s, F k (Φ k)) + F a i₀ := add_le_add_left hle _
      _ = ⨆ (Φ : α → ι), ((∑ k ∈ s, F k (Φ k)) + F a i₀) := ENNReal.iSup_add _
      _ ≤ B := iSup_le fun Φ ↦ by
          let Ψ : α → ι := fun k ↦ if k = a then i₀ else Φ k
          have hsum : ∑ k ∈ insert a s, F k (Ψ k) = (∑ k ∈ s, F k (Φ k)) + F a i₀ := by
            rw [Finset.sum_insert ha, add_comm]
            congr 1
            · refine Finset.sum_congr rfl fun k hk ↦ ?_
              have hne : k ≠ a := fun heq ↦ ha (heq ▸ hk)
              simp [Ψ, hne]
            · simp [Ψ]
          rw [← hsum]
          exact hB Ψ

/-- **Federer Caccioppoli partition bound**: for any closed set $E \subset \mathbb{R}^{n+1}$ and
any countable family $\{U_k\}$ of pairwise disjoint open sets with $\bigcup_k U_k = E^c$,
$$\sum_{k = 0}^\infty P(U_k; B(0, R)) \le
  6 (n + 1) \mathrm{vol}(B^n(0, 1)) \mathcal{H}^n(E \cap \overline{B}(0, R)).$$ -/
lemma tsum_perimeter_components_le
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hE_closed : IsClosed E)
    {U : ℕ → Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hU_open : ∀ k, IsOpen (U k)) (hU_disj : Pairwise (Function.onFun Disjoint U))
    (hU_union : ⋃ k, U k = Eᶜ) {R : ℝ} (hR : 0 < R) :
    ∑' k : ℕ, TauCeti.perimeter volume ⟨Metric.ball 0 R, Metric.isOpen_ball⟩ (U k) ≤
      6 * ((n + 1 : ℕ) : ℝ≥0∞) *
        volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) *
        μH[n] (E ∩ Metric.closedBall 0 R) := by
  set Ω : Opens (EuclideanSpace ℝ (Fin (n + 1))) := ⟨Metric.ball 0 R, Metric.isOpen_ball⟩
  by_cases hH : μH[n] (E ∩ Metric.closedBall 0 R) = ⊤
  · rw [hH]
    have hpos1 : (6 : ℝ≥0∞) * ((n + 1 : ℕ) : ℝ≥0∞) *
        volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) ≠ 0 := by
      have hvol : volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) ≠ 0 :=
        (Metric.measure_closedBall_pos volume 0 one_pos).ne'
      have hn1 : ((n + 1 : ℕ) : ℝ≥0∞) ≠ 0 := by positivity
      exact mul_ne_zero (mul_ne_zero (by norm_num) hn1) hvol
    rw [ENNReal.mul_top hpos1]
    exact le_top
  have hH_lt : μH[n] (E ∩ Metric.closedBall 0 R) < ⊤ := lt_top_iff_ne_top.mpr hH
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun s ↦ ?_
  let P : Set 𝓓(Ω, EuclideanSpace ℝ (Fin (n + 1))) := {φ | ∀ x, ‖φ x‖ ≤ 1}
  have hP_ne : Nonempty P := ⟨⟨0, fun x ↦ by simp⟩⟩
  have hper_eq : ∀ k, TauCeti.perimeter volume Ω (U k) =
      ⨆ φ : P, ENNReal.ofReal (∫ x in U k, TestFunction.divergenceCLM φ.1 x ∂volume) := fun k ↦ by
    rw [TauCeti.perimeter_eq_iSup (hU_open k).measurableSet.nullMeasurableSet, iSup_subtype']
    rfl
  simp_rw [hper_eq]
  refine @finset_sum_iSup_le ℕ P hP_ne s
    (fun k φ ↦ ENNReal.ofReal (∫ x in U k, TestFunction.divergenceCLM φ.1 x ∂volume)) _ fun Φ ↦ ?_
  let b := EuclideanSpace.basisFun (Fin (n + 1)) ℝ
  have hb_norm : ∀ i : Fin (n + 1), ‖b i‖ = 1 := fun i ↦ by simp [b]
  have hinner_smooth : ∀ k i, ContDiff ℝ 1 (fun z ↦ ⟪(Φ k).1 z, b i⟫) := fun k i ↦ by
    have heq : (fun z ↦ ⟪(Φ k).1 z, b i⟫) = (innerSL ℝ (b i)) ∘ (Φ k).1 := by
      funext z; exact real_inner_comm _ _
    rw [heq]
    exact (innerSL ℝ (b i)).contDiff.comp ((Φ k).1.contDiff.of_le (by simp))
  have hinner_supp : ∀ k i,
      HasCompactSupport (fun x ↦ fderiv ℝ (fun z ↦ ⟪(Φ k).1 z, b i⟫) x (b i)) := fun k i ↦
    HasCompactSupport.of_support_subset_isCompact (Φ k).1.hasCompactSupport fun x hx ↦ by
      by_contra hnot
      have hnot' : x ∉ tsupport (fun z ↦ ⟪(Φ k).1 z, b i⟫) := fun hm ↦
        hnot (tsupport_comp_subset (f := (Φ k).1) (g := fun w ↦ ⟪w, b i⟫) (by simp) hm)
      exact hx (by dsimp only; rw [fderiv_of_notMem_tsupport ℝ hnot', zero_apply])
  have hcoord_bound : ∀ i : Fin (n + 1),
      ∑ k ∈ s, ENNReal.ofReal |∫ x in U k,
          fderiv ℝ (fun z ↦ ⟪(Φ k).1 z, b i⟫) x (b i) ∂volume| ≤
        6 * volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) *
          μH[n] (E ∩ Metric.closedBall 0 R) := fun i ↦ by
    obtain ⟨Ψ, hΨ⟩ := lineSplit_homeomorph (b i) (hb_norm i)
    have hmp : MeasurePreserving Ψ (volume.prod volume) volume := by
      rw [hΨ]
      exact measurePreserving_lineSplit (b i) (hb_norm i)
    obtain ⟨g, hg_meas, hgle, hgint⟩ := exists_measurable_encard_line_inter_bound (b i) (hb_norm i)
      ((isCompact_closedBall 0 R).inter_left hE_closed)
    have hg_ne_top : ∫⁻ y : EuclideanSpace ℝ (Fin n), g y ∂volume ≠ ⊤ :=
      (hgint.trans_lt (ENNReal.mul_lt_top
        (ENNReal.mul_lt_top (by norm_num) measure_closedBall_lt_top) hH_lt)).ne
    have hfin_ae : ∀ᵐ y : EuclideanSpace ℝ (Fin n) ∂volume,
        {t : ℝ | lineSplit (b i) (hb_norm i) (t, y) ∈ E ∩ Metric.closedBall 0 R}.Finite ∧
        g y ≠ ⊤ := by
      filter_upwards [ae_lt_top hg_meas hg_ne_top] with y hy
      refine ⟨?_, hy.ne⟩
      by_contra hinf
      have h1 := hgle y
      rw [Set.Infinite.encard_eq hinf] at h1
      exact hy.ne (top_unique (by simpa using h1))
    let ψ : ℕ → EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun k z ↦ ⟪(Φ k).1 z, b i⟫
    have hψ_smooth : ∀ k, ContDiff ℝ 1 (ψ k) := fun k ↦ hinner_smooth k i
    have hψ_supp : ∀ k, tsupport (ψ k) ⊆ Metric.ball 0 R := fun k ↦
      (tsupport_comp_subset (f := (Φ k).1) (g := fun w ↦ ⟪w, b i⟫)
        (by simp)).trans (Φ k).1.tsupport_subset
    have hψ_bd : ∀ k z, |ψ k z| ≤ 1 := fun k z ↦ by
      calc |⟪(Φ k).1 z, b i⟫|
          ≤ ‖(Φ k).1 z‖ * ‖b i‖ := abs_real_inner_le_norm _ _
        _ ≤ 1 * 1 := mul_le_mul ((Φ k).2 z) (hb_norm i).le (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    have hslice_eq : ∀ k,
        ∫ x in U k, fderiv ℝ (ψ k) x (b i) ∂volume =
          ∫ y : EuclideanSpace ℝ (Fin n),
            (∫ t : ℝ, (U k).indicator 1 (lineSplit (b i) (hb_norm i) (t, y)) *
              fderiv ℝ (ψ k) (lineSplit (b i) (hb_norm i) (t, y)) (b i) ∂volume) ∂volume :=
      fun k ↦ by
        have hf'_cont : Continuous (fun x ↦ fderiv ℝ (ψ k) x (b i)) :=
          ((hψ_smooth k).continuous_fderiv one_ne_zero).clm_apply continuous_const
        have hint : Integrable (fun x ↦ (U k).indicator 1 x * fderiv ℝ (ψ k) x (b i)) volume := by
          have h1 := (hf'_cont.integrable_of_hasCompactSupport (μ := volume)
            (hinner_supp k i)).indicator (hU_open k).measurableSet
          refine h1.congr (ae_of_all _ fun x ↦ ?_)
          by_cases hx : x ∈ U k <;> simp [hx]
        have hrew : ∫ x in U k, fderiv ℝ (ψ k) x (b i) ∂volume =
            ∫ x, (U k).indicator 1 x * fderiv ℝ (ψ k) x (b i) ∂volume := by
          rw [← integral_indicator (hU_open k).measurableSet]
          refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
          by_cases hx : x ∈ U k <;> simp [hx]
        have h2 : Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
            (U k).indicator 1 (Ψ p) * fderiv ℝ (ψ k) (Ψ p) (b i)) (volume.prod volume) :=
          (hmp.integrable_comp_emb Ψ.measurableEmbedding).mpr hint
        rw [hrew, ← hmp.integral_comp Ψ.measurableEmbedding
          (fun x ↦ (U k).indicator 1 x * fderiv ℝ (ψ k) x (b i)), integral_prod_symm _ h2]
        simp only [hΨ]
    have hslice_bd : ∀ᵐ y : EuclideanSpace ℝ (Fin n) ∂volume,
        ∑ k ∈ s, ENNReal.ofReal |∫ t : ℝ, (U k).indicator 1 (lineSplit (b i) (hb_norm i) (t, y)) *
            fderiv ℝ (ψ k) (lineSplit (b i) (hb_norm i) (t, y)) (b i) ∂volume| ≤
          2 * g y := by
      filter_upwards [hfin_ae] with y ⟨hy_fin, _⟩
      by_cases hyR : ‖y‖ < R
      · set L : ℝ := √(R ^ 2 - ‖y‖ ^ 2)
        have hL_pos : 0 < L := Real.sqrt_pos.mpr (by nlinarith [norm_nonneg y])
        have hL_sq : L ^ 2 = R ^ 2 - ‖y‖ ^ 2 := Real.sq_sqrt (by nlinarith [norm_nonneg y])
        have hout_ball : ∀ t : ℝ, L ≤ |t| →
            lineSplit (b i) (hb_norm i) (t, y) ∉ Metric.ball 0 R := fun t ht ↦ by
          rw [Metric.mem_ball, dist_zero_right, not_lt]
          have hsq : R ^ 2 ≤ ‖lineSplit (b i) (hb_norm i) (t, y)‖ ^ 2 := by
            rw [norm_lineSplit_sq]
            have ht2 : L ^ 2 ≤ t ^ 2 := by
              rw [← sq_abs t]
              exact pow_le_pow_left₀ hL_pos.le ht 2
            linarith
          nlinarith [norm_nonneg (lineSplit (b i) (hb_norm i) (t, y))]
        let V : ℕ → Set ℝ := fun k ↦ {t : ℝ | lineSplit (b i) (hb_norm i) (t, y) ∈ U k}
        have hV_open : ∀ k, IsOpen (V k) := fun k ↦ by
          have hcont : Continuous (fun t : ℝ ↦ lineSplit (b i) (hb_norm i) (t, y)) := by
            rw [← hΨ]; exact Ψ.continuous.comp (continuous_id.prodMk continuous_const)
          exact (hU_open k).preimage hcont
        have hV_disj : Pairwise (Function.onFun Disjoint V) := fun k₁ k₂ hne ↦ by
          rw [Function.onFun, Set.disjoint_left]
          intro t ht1 ht2
          exact Set.disjoint_left.mp (hU_disj hne) ht1 ht2
        let φ_y : ℕ → ℝ → ℝ := fun k t ↦ ψ k (lineSplit (b i) (hb_norm i) (t, y))
        have hφy_smooth : ∀ k, ContDiff ℝ 1 (φ_y k) := fun k ↦ by
          have hlin : ContDiff ℝ 1 (fun t : ℝ ↦ lineSplit (b i) (hb_norm i) (t, y)) := by
            have h : (fun t : ℝ ↦ lineSplit (b i) (hb_norm i) (t, y)) =
                fun t ↦ t • b i + ((orthoComplBasis (b i) (hb_norm i)).repr.symm y :
                  EuclideanSpace ℝ (Fin (n + 1))) := by
              funext t; exact lineSplit_apply (b i) (hb_norm i) t y
            rw [h]; exact (contDiff_id.smul contDiff_const).add contDiff_const
          exact (hψ_smooth k).comp hlin
        have hcov : ∀ t ∈ Set.Ioo (-L) L, t ∉ hy_fin.toFinset → t ∈ ⋃ k, V k := fun t ht htn ↦ by
          have hinR : lineSplit (b i) (hb_norm i) (t, y) ∈ Metric.closedBall 0 R := by
            rw [Metric.mem_closedBall, dist_zero_right]
            have hsq : ‖lineSplit (b i) (hb_norm i) (t, y)‖ ^ 2 ≤ R ^ 2 := by
              rw [norm_lineSplit_sq]
              have ht2 : t ^ 2 ≤ L ^ 2 := sq_le_sq' (by linarith [ht.1]) ht.2.le
              linarith
            nlinarith [norm_nonneg (lineSplit (b i) (hb_norm i) (t, y))]
          have hnotE : lineSplit (b i) (hb_norm i) (t, y) ∈ Eᶜ := fun hE ↦
            htn (hy_fin.mem_toFinset.mpr ⟨hE, hinR⟩)
          rw [← hU_union] at hnotE
          obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hnotE
          exact Set.mem_iUnion.mpr ⟨k, hk⟩
        have h1d := sum_abs_intervalIntegral_indicator_deriv_le hV_open hV_disj s hφy_smooth
          (fun k t ↦ hψ_bd k _) hy_fin.toFinset.card le_rfl (by linarith : -L ≤ L) hcov
        have hbd_l : ∀ k ∈ s, φ_y k (-L) = 0 := fun k _ ↦ by
          dsimp only [φ_y]
          exact image_eq_zero_of_notMem_tsupport fun hm ↦
            hout_ball (-L) (le_of_eq (by rw [abs_neg, abs_of_pos hL_pos])) (hψ_supp k hm)
        have hbd_r : ∀ k ∈ s, φ_y k L = 0 := fun k _ ↦ by
          dsimp only [φ_y]
          exact image_eq_zero_of_notMem_tsupport fun hm ↦
            hout_ball L (le_of_eq (by rw [abs_of_pos hL_pos])) (hψ_supp k hm)
        rw [ite_eq_left_of_eq_true _ _ (eq_true hbd_l),
          ite_eq_left_of_eq_true _ _ (eq_true hbd_r), zero_add, zero_add] at h1d
        have heq_int : ∀ k,
            ∫ t : ℝ, (U k).indicator 1 (lineSplit (b i) (hb_norm i) (t, y)) *
                fderiv ℝ (ψ k) (lineSplit (b i) (hb_norm i) (t, y)) (b i) ∂volume =
              ∫ t in (-L)..L, (V k).indicator 1 t * deriv (φ_y k) t := fun k ↦ by
          have hcompl : ∀ t ∉ Set.Ioc (-L) L,
              (U k).indicator 1 (lineSplit (b i) (hb_norm i) (t, y)) *
                fderiv ℝ (ψ k) (lineSplit (b i) (hb_norm i) (t, y)) (b i) = 0 := fun t ht ↦ by
            have habs : L ≤ |t| := by
              rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at ht
              rcases ht with h1 | h2
              · rw [abs_of_nonpos (by linarith)]; linarith
              · rw [abs_of_pos (by linarith)]; linarith
            have hx_not : lineSplit (b i) (hb_norm i) (t, y) ∉ tsupport (ψ k) :=
              fun hm ↦ hout_ball t habs (hψ_supp k hm)
            rw [fderiv_of_notMem_tsupport ℝ hx_not, zero_apply, mul_zero]
          rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hcompl,
            ← intervalIntegral.integral_of_le (by linarith : -L ≤ L)]
          refine intervalIntegral.integral_congr fun t _ ↦ ?_
          have hd : HasDerivAt (φ_y k)
              (fderiv ℝ (ψ k) (lineSplit (b i) (hb_norm i) (t, y)) (b i)) t :=
            (((hψ_smooth k).differentiable one_ne_zero).differentiableAt.hasFDerivAt
              ).comp_hasDerivAt t (hasDerivAt_lineSplit (b i) (hb_norm i) y t)
          rw [hd.deriv]
          congr 1
        simp_rw [heq_int]
        have hfilt_le : ((hy_fin.toFinset.filter (fun t ↦ t ∈ Set.Ioo (-L) L)).card : ℝ) ≤
            (hy_fin.toFinset.card : ℝ) := by
          exact_mod_cast Finset.card_filter_le _ _
        have hreal : ∑ k ∈ s, |∫ t in (-L)..L, (V k).indicator 1 t * deriv (φ_y k) t| ≤
            2 * (hy_fin.toFinset.card : ℝ) := by linarith
        have hcard_eq : (hy_fin.toFinset.card : ℕ∞) =
            {t : ℝ | lineSplit (b i) (hb_norm i) (t, y) ∈ E ∩ Metric.closedBall 0 R}.encard := by
          rw [← Set.encard_coe_eq_coe_finsetCard, hy_fin.coe_toFinset]
        calc ∑ k ∈ s, ENNReal.ofReal |∫ t in (-L)..L, (V k).indicator 1 t * deriv (φ_y k) t|
            = ENNReal.ofReal (∑ k ∈ s, |∫ t in (-L)..L, (V k).indicator 1 t * deriv (φ_y k) t|) :=
              (ENNReal.ofReal_sum_of_nonneg fun k _ ↦ abs_nonneg _).symm
          _ ≤ ENNReal.ofReal (2 * (hy_fin.toFinset.card : ℝ)) := ENNReal.ofReal_le_ofReal hreal
          _ = 2 * (hy_fin.toFinset.card : ℝ≥0∞) := by
              rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, ENNReal.ofReal_natCast]
          _ = 2 * {t : ℝ | lineSplit (b i) (hb_norm i) (t, y) ∈ E ∩ Metric.closedBall 0 R}.encard :=
              by congr 1; exact_mod_cast hcard_eq
          _ ≤ 2 * g y := mul_le_mul_right (hgle y) 2
      · push Not at hyR
        have h0 : ∀ k, ∫ t : ℝ, (U k).indicator 1 (lineSplit (b i) (hb_norm i) (t, y)) *
            fderiv ℝ (ψ k) (lineSplit (b i) (hb_norm i) (t, y)) (b i) ∂volume = 0 := fun k ↦ by
          refine integral_eq_zero_of_ae (ae_of_all _ fun t ↦ ?_)
          have hout : lineSplit (b i) (hb_norm i) (t, y) ∉ Metric.ball 0 R := by
            rw [Metric.mem_ball, dist_zero_right, not_lt]
            have hsq : R ^ 2 ≤ ‖lineSplit (b i) (hb_norm i) (t, y)‖ ^ 2 := by
              rw [norm_lineSplit_sq]
              have hy2 : R ^ 2 ≤ ‖y‖ ^ 2 := pow_le_pow_left₀ hR.le hyR 2
              linarith [sq_nonneg t]
            nlinarith [norm_nonneg (lineSplit (b i) (hb_norm i) (t, y))]
          have hx_not : lineSplit (b i) (hb_norm i) (t, y) ∉ tsupport (ψ k) :=
            fun hm ↦ hout (hψ_supp k hm)
          dsimp only
          rw [fderiv_of_notMem_tsupport ℝ hx_not, zero_apply, mul_zero]
          rfl
        simp_rw [h0]
        simp
    have hmeas_term : ∀ k, Measurable fun y : EuclideanSpace ℝ (Fin n) ↦
        ENNReal.ofReal |∫ t : ℝ, (U k).indicator 1 (lineSplit (b i) (hb_norm i) (t, y)) *
          fderiv ℝ (ψ k) (lineSplit (b i) (hb_norm i) (t, y)) (b i) ∂volume| := fun k ↦ by
      have hf'_cont : Continuous (fun x ↦ fderiv ℝ (ψ k) x (b i)) :=
        ((hψ_smooth k).continuous_fderiv one_ne_zero).clm_apply continuous_const
      have hm : Measurable (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
          (U k).indicator 1 (lineSplit (b i) (hb_norm i) (p.2, p.1)) *
            fderiv ℝ (ψ k) (lineSplit (b i) (hb_norm i) (p.2, p.1)) (b i)) := by
        have hswap : Measurable (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
            lineSplit (b i) (hb_norm i) (p.2, p.1)) := by
          rw [← hΨ]; exact Ψ.continuous.measurable.comp (measurable_snd.prodMk measurable_fst)
        exact ((measurable_const.indicator (hU_open k).measurableSet).comp hswap).mul
          (hf'_cont.measurable.comp hswap)
      exact ENNReal.measurable_ofReal.comp
        (continuous_abs.measurable.comp hm.stronglyMeasurable.integral_prod_right.measurable)
    calc ∑ k ∈ s, ENNReal.ofReal |∫ x in U k, fderiv ℝ (ψ k) x (b i) ∂volume|
        ≤ ∑ k ∈ s, ∫⁻ y : EuclideanSpace ℝ (Fin n),
            ENNReal.ofReal |∫ t : ℝ, (U k).indicator 1 (lineSplit (b i) (hb_norm i) (t, y)) *
              fderiv ℝ (ψ k) (lineSplit (b i) (hb_norm i) (t, y)) (b i) ∂volume| ∂volume := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          rw [hslice_eq k]
          simpa only [← Real.eNorm_eq_ofReal_abs] using eNorm_integral_le_lintegral_eNorm _
      _ = ∫⁻ y : EuclideanSpace ℝ (Fin n),
            ∑ k ∈ s, ENNReal.ofReal |∫ t : ℝ,
              (U k).indicator 1 (lineSplit (b i) (hb_norm i) (t, y)) *
                fderiv ℝ (ψ k) (lineSplit (b i) (hb_norm i) (t, y)) (b i) ∂volume| ∂volume :=
          (lintegral_finsetSum s fun k _ ↦ hmeas_term k).symm
      _ ≤ ∫⁻ y : EuclideanSpace ℝ (Fin n), 2 * g y ∂volume := lintegral_mono_ae hslice_bd
      _ = 2 * ∫⁻ y : EuclideanSpace ℝ (Fin n), g y ∂volume := lintegral_const_mul 2 hg_meas
      _ ≤ 2 * (3 * volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) *
            μH[n] (E ∩ Metric.closedBall 0 R)) := mul_le_mul_right hgint 2
      _ = 6 * volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) *
            μH[n] (E ∩ Metric.closedBall 0 R) := by
          rw [← mul_assoc, ← mul_assoc]; congr 2; norm_num
  have hdiv_decomp : ∀ k,
      ENNReal.ofReal (∫ x in U k, TestFunction.divergenceCLM (Φ k).1 x ∂volume) ≤
        ∑ i : Fin (n + 1), ENNReal.ofReal |∫ x in U k,
          fderiv ℝ (fun z ↦ ⟪(Φ k).1 z, b i⟫) x (b i) ∂volume| := fun k ↦ by
    have hpt : ∀ x, TestFunction.divergenceCLM (Φ k).1 x =
        ∑ i : Fin (n + 1), fderiv ℝ (fun z ↦ ⟪(Φ k).1 z, b i⟫) x (b i) := fun x ↦ by
      rw [TestFunction.divergenceCLM_apply_eq_sum b.toBasis]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hrepr : (fun y ↦ b.toBasis.repr ((Φ k).1 y) i) = fun y ↦ ⟪(Φ k).1 y, b i⟫ := by
        funext y
        rw [b.coe_toBasis_repr_apply, b.repr_apply_apply, real_inner_comm]
      rw [hrepr]
      exact ((hinner_smooth k i).differentiable one_ne_zero x).lineDeriv_eq_fderiv
    have hint_i : ∀ i : Fin (n + 1),
        IntegrableOn (fun x ↦ fderiv ℝ (fun z ↦ ⟪(Φ k).1 z, b i⟫) x (b i)) (U k) volume :=
      fun i ↦ by
        have hc : Continuous (fun x ↦ fderiv ℝ (fun z ↦ ⟪(Φ k).1 z, b i⟫) x (b i)) :=
          ((hinner_smooth k i).continuous_fderiv one_ne_zero).clm_apply continuous_const
        exact (hc.integrable_of_hasCompactSupport (hinner_supp k i)).integrableOn
    simp_rw [hpt]
    rw [integral_finsetSum Finset.univ fun i _ ↦ hint_i i]
    calc ENNReal.ofReal (∑ i : Fin (n + 1),
            ∫ x in U k, fderiv ℝ (fun z ↦ ⟪(Φ k).1 z, b i⟫) x (b i) ∂volume)
        ≤ ENNReal.ofReal (∑ i : Fin (n + 1),
            |∫ x in U k, fderiv ℝ (fun z ↦ ⟪(Φ k).1 z, b i⟫) x (b i) ∂volume|) :=
          ENNReal.ofReal_le_ofReal (Finset.sum_le_sum fun i _ ↦ le_abs_self _)
      _ = ∑ i : Fin (n + 1), ENNReal.ofReal
            |∫ x in U k, fderiv ℝ (fun z ↦ ⟪(Φ k).1 z, b i⟫) x (b i) ∂volume| :=
          ENNReal.ofReal_sum_of_nonneg fun i _ ↦ abs_nonneg _
  calc ∑ k ∈ s, ENNReal.ofReal (∫ x in U k, TestFunction.divergenceCLM (Φ k).1 x ∂volume)
      ≤ ∑ k ∈ s, ∑ i : Fin (n + 1), ENNReal.ofReal
          |∫ x in U k, fderiv ℝ (fun z ↦ ⟪(Φ k).1 z, b i⟫) x (b i) ∂volume| :=
        Finset.sum_le_sum fun k _ ↦ hdiv_decomp k
    _ = ∑ i : Fin (n + 1), ∑ k ∈ s, ENNReal.ofReal
          |∫ x in U k, fderiv ℝ (fun z ↦ ⟪(Φ k).1 z, b i⟫) x (b i) ∂volume| := Finset.sum_comm
    _ ≤ ∑ _i : Fin (n + 1),
          (6 * volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) *
            μH[n] (E ∩ Metric.closedBall 0 R)) := Finset.sum_le_sum fun i _ ↦ hcoord_bound i
    _ = 6 * ((n + 1 : ℕ) : ℝ≥0∞) *
          volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) *
          μH[n] (E ∩ Metric.closedBall 0 R) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

end DistributionalGradientAndPerimeter

end MeasureTheory
