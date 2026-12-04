/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.CoulombEigenfunction.SingleParticleBounds
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Convolution
import TauCeti.Analysis.InnerProductSpace.Laplacian.Cutoff
import TauCeti.Analysis.PDE.HeatKernel.ApproximateIdentity
import TauCeti.Analysis.PDE.HeatKernel.Derivatives
import TauCeti.Analysis.PDE.HeatKernel.HeatEquation
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Kato (1957) Lipschitz Regularity and Single-Particle Resolvent Bounds

Under standard Lean axioms, weak-to-pointwise Yukawa resolvent representation, Kato (1957) global
Lipschitz
regularity with exponential decay for $N$-particle Coulomb eigenfunctions on `Config N`, and
single-particle translation invariance and exponentially weighted contraction bounds for
$V_{\hat{i}}$.

## Main declarations

* `integrable_coulombPotential_mul_of_hasExpDecay`: integrability of $V \psi$ for exponentially
  decaying $\psi$.
* `IsWeakCoulombEigenfunction.ae_eq_yukawaConv`: weak-to-pointwise Yukawa resolvent representation
  $\psi =_{\text{a.e.}} G_\lambda \star ((\lambda^2 + E - V) \psi)$ for every $\lambda > 0$.
* `IsWeakCoulombEigenfunction.exists_lipschitz_expDecay`: Kato (1957) global Lipschitz regularity
  with exponential decay and pointwise resolvent identity.
* `coulombPotentialWithout_updateParticle`,
  `yukawaConv_coulombPotentialWithout_translate_particle`,
  `norm_yukawaConv_coulombPotentialWithout_le_exp`: single-particle translation invariance and
  exponentially weighted contraction bounds for $K_{\lambda,\hat{i}}$.

## Source correspondence

standard Lean axioms Layer 3 formalization of Kato (1957) Lipschitz regularity and
single-particle resolvent
commutation/contraction estimates underlying Fournais–Sørensen (2018) single-particle derivative
bounds (cf. Sobolev 2020, Theorem 3.1).
-/

public section
noncomputable section

namespace CoulombEigenfunction

open Filter Gradient InnerProductSpace Laplacian MeasureTheory Metric Real Set TauCeti Topology
open scoped ContDiff Convolution ENNReal Gradient NNReal RealInnerProductSpace

/-! ### Weak-to-Pointwise Resolvent, Kato (1957) Lipschitz Regularity & Single-Particle Bounds -/

section KatoRegularity

private lemma isNegInvariant_volume_config (N : ℕ) :
    (volume : Measure (Config N)).IsNegInvariant :=
  ⟨(LinearIsometryEquiv.neg ℝ).measurePreserving.map_eq⟩

private lemma nontrivial_config_of_fin {N : ℕ} (j : Fin N) : Nontrivial (Config N) :=
  ⟨⟨0, updateParticle 0 j (EuclideanSpace.single 0 1), fun h ↦ by
    have := congrArg (fun z : Config N ↦ z j 0) h; simp at this⟩⟩

private lemma ae_sub_ne_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E] (x : E) :
    ∀ᵐ y : E ∂volume, x - y ≠ 0 := by
  rw [ae_iff, show {y : E | ¬x - y ≠ 0} = {x} by ext y; simp [sub_eq_zero, eq_comm]]
  exact measure_singleton x

private lemma exp_neg_mul_norm_le_tri {E : Type*} [NormedAddCommGroup E] {κ : ℝ}
    (hκ : 0 ≤ κ) (x y : E) :
    Real.exp (-κ * ‖y‖) ≤ Real.exp (-κ * ‖x‖) * Real.exp (κ * ‖x - y‖) := by
  rw [← Real.exp_add]; refine exp_le_exp.mpr ?_
  have := norm_add_le (x - y) y; rw [sub_add_cancel] at this; nlinarith

/-- Orthogonal 45-degree rotation of particles `j` and `k` (`j ≠ k`). -/
private def pairOrthoEquiv {N : ℕ} {j k : Fin N} (hjk : j ≠ k) :
    Config N ≃ₗᵢ[ℝ] Config N where
  toFun x := WithLp.toLp 2 fun i ↦
    if i = j then (√2)⁻¹ • (x j - x k) else if i = k then (√2)⁻¹ • (x j + x k) else x i
  invFun z := WithLp.toLp 2 fun i ↦
    if i = j then (√2)⁻¹ • (z k + z j) else if i = k then (√2)⁻¹ • (z k - z j) else z i
  map_add' _ _ := by ext i a; simp only [WithLp.ofLp_add, Pi.add_apply]; split_ifs <;> simp <;> ring
  map_smul' _ _ := by
    ext i a; simp only [WithLp.ofLp_smul, Pi.smul_apply, RingHom.id_apply]
    split_ifs <;> simp <;> ring
  left_inv x := by
    have hs : (√2 : ℝ) ≠ 0 := (sqrt_pos.mpr zero_lt_two).ne'
    ext i a; by_cases hij : i = j
    · subst hij; simp [hjk.symm]; field_simp [hs]; rw [sq_sqrt zero_le_two]; ring
    · by_cases hik : i = k
      · subst hik; simp [hjk.symm]; field_simp [hs]; rw [sq_sqrt zero_le_two]; ring
      · simp [hij, hik]
  right_inv z := by
    have hs : (√2 : ℝ) ≠ 0 := (sqrt_pos.mpr zero_lt_two).ne'
    ext i a; by_cases hij : i = j
    · subst hij; simp [hjk.symm]; field_simp [hs]; rw [sq_sqrt zero_le_two]; ring
    · by_cases hik : i = k
      · subst hik; simp [hjk.symm]; field_simp [hs]; rw [sq_sqrt zero_le_two]; ring
      · simp [hij, hik]
  norm_map' x := by
    set z : Config N := WithLp.toLp 2 fun i ↦
      if i = j then (√2)⁻¹ • (x j - x k) else if i = k then (√2)⁻¹ • (x j + x k) else x i
    have hsq : ‖z‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2 _ z, PiLp.norm_sq_eq_of_L2 _ x]
      have hpair : ‖z j‖ ^ 2 + ‖z k‖ ^ 2 = ‖x j‖ ^ 2 + ‖x k‖ ^ 2 := by
        have h2 : (‖(√2 : ℝ)⁻¹‖) ^ 2 = 1 / 2 := by
          rw [Real.norm_of_nonneg (by positivity), inv_pow, sq_sqrt zero_le_two, one_div]
        have hzj : ‖z j‖ ^ 2 = (1 / 2 : ℝ) * ‖x j - x k‖ ^ 2 := by
          change ‖(if j = j then _ else _)‖ ^ 2 = _; simp only [↓reduceIte, norm_smul, mul_pow, h2]
        have hzk : ‖z k‖ ^ 2 = (1 / 2 : ℝ) * ‖x j + x k‖ ^ 2 := by
          change ‖(if k = j then _ else if k = k then _ else _)‖ ^ 2 = _
          simp only [hjk.symm, ↓reduceIte, norm_smul, mul_pow, h2]
        rw [hzj, hzk, norm_add_sq_real, norm_sub_sq_real]; ring
      rw [← Finset.add_sum_erase Finset.univ (fun i ↦ ‖z i‖ ^ 2) (Finset.mem_univ j),
        ← Finset.add_sum_erase (Finset.univ.erase j) (fun i ↦ ‖z i‖ ^ 2)
          (Finset.mem_erase.mpr ⟨hjk.symm, Finset.mem_univ k⟩),
        ← Finset.add_sum_erase Finset.univ (fun i ↦ ‖x i‖ ^ 2) (Finset.mem_univ j),
        ← Finset.add_sum_erase (Finset.univ.erase j) (fun i ↦ ‖x i‖ ^ 2)
          (Finset.mem_erase.mpr ⟨hjk.symm, Finset.mem_univ k⟩),
        ← add_assoc, ← add_assoc, hpair]
      congr 1; refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hik : i ≠ k := (Finset.mem_erase.mp hi).1
      have hij : i ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      change ‖(if i = j then _ else if i = k then _ else x i)‖ ^ 2 = ‖x i‖ ^ 2; simp [hij, hik]
    change ‖z‖ = ‖x‖; nlinarith [norm_nonneg z, norm_nonneg x]

private lemma pairOrthoEquiv_apply_fst {N : ℕ} {j k : Fin N} (hjk : j ≠ k) (z : Config N) :
    pairOrthoEquiv hjk z j = (√2)⁻¹ • (z j - z k) := by
  change (if j = j then _ else _) = _; simp


/-- Nonnegative majorant of `|V(y)|` and `|V_{\hat{i}}(y)|`. -/
private def coulombUpper {N M : ℕ} (R : Fin M → EuclideanSpace ℝ (Fin 3)) (Z : Fin M → ℝ)
    (y : Config N) : ℝ :=
  (∑ l : Fin M, ∑ j : Fin N, |Z l| * ‖y j - R l‖⁻¹) +
    ∑ j : Fin N, ∑ k : Fin N, if j < k then ‖y j - y k‖⁻¹ else 0

private lemma abs_coulombPotential_le_upper {N M : ℕ} (R : Fin M → EuclideanSpace ℝ (Fin 3))
    (Z : Fin M → ℝ) (y : Config N) : |coulombPotential R Z y| ≤ coulombUpper R Z y := by
  rw [coulombPotential_def, coulombUpper]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_neg]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ ↦
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ ↦ by
        rw [div_eq_mul_inv, abs_mul, abs_inv, abs_of_nonneg (norm_nonneg _)]))
  · exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ ↦
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ ↦ by
        split_ifs <;> simp [abs_of_nonneg (norm_nonneg _)]))


private lemma measurable_coulombUpper {N M : ℕ} (R : Fin M → EuclideanSpace ℝ (Fin 3))
    (Z : Fin M → ℝ) : Measurable (coulombUpper (N := N) R Z) :=
  (Finset.measurable_sum _ fun _ _ ↦ Finset.measurable_sum _ fun j _ ↦
    measurable_const.mul (((PiLp.continuous_apply 2 _ j).sub
      continuous_const).norm.measurable.inv)).add
    (Finset.measurable_sum _ fun j _ ↦ Finset.measurable_sum _ fun k _ ↦ by
      split_ifs
      · exact ((PiLp.continuous_apply 2 _ j).sub (PiLp.continuous_apply 2 _ k)).norm.measurable.inv
      · exact measurable_const)

private lemma measurable_coulombPotential {N M : ℕ} (R : Fin M → EuclideanSpace ℝ (Fin 3))
    (Z : Fin M → ℝ) : Measurable (coulombPotential (N := N) R Z) := by
  rw [funext (coulombPotential_def R Z)]
  exact (Finset.measurable_sum _ fun _ _ ↦ Finset.measurable_sum _ fun j _ ↦
    measurable_const.div ((PiLp.continuous_apply 2 _ j).sub
      continuous_const).norm.measurable).neg.add
    (Finset.measurable_sum _ fun j _ ↦ Finset.measurable_sum _ fun k _ ↦ by
      split_ifs
      · exact measurable_const.div
          (((PiLp.continuous_apply 2 _ j).sub (PiLp.continuous_apply 2 _ k)).norm.measurable)
      · exact measurable_const)


private lemma coulombUpper_nonneg {N M : ℕ} (R : Fin M → EuclideanSpace ℝ (Fin 3))
    (Z : Fin M → ℝ) (y : Config N) : 0 ≤ coulombUpper R Z y :=
  add_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity)

private lemma integral_kernel_mul_coulombUpper_le {N M : ℕ}
    (R : Fin M → EuclideanSpace ℝ (Fin 3)) (Z : Fin M → ℝ) {K : Config N → ℝ} {B : ℝ}
    (hB : 0 ≤ B)
    (hnuc : ∀ (j : Fin N) (a : EuclideanSpace ℝ (Fin 3)),
      Integrable (fun y : Config N ↦ K y * ‖y j - a‖⁻¹) volume ∧
      (∫ y : Config N, K y * ‖y j - a‖⁻¹) ≤ B)
    (hpair : ∀ {j k : Fin N}, j ≠ k →
      Integrable (fun y : Config N ↦ K y * ‖y j - y k‖⁻¹) volume ∧
      (∫ y : Config N, K y * ‖y j - y k‖⁻¹) ≤ B) :
    Integrable (fun y : Config N ↦ K y * coulombUpper R Z y) volume ∧
    (∫ y : Config N, K y * coulombUpper R Z y) ≤
      ((N : ℝ) * (∑ l : Fin M, |Z l|) + (N : ℝ) ^ 2) * B := by
  have h1i : ∀ l j, Integrable (fun y : Config N ↦ K y * (|Z l| * ‖y j - R l‖⁻¹)) volume :=
    fun l j ↦ by simpa [mul_left_comm, mul_assoc] using (hnuc j (R l)).1.const_mul |Z l|
  have h2i : ∀ j k, Integrable (fun y : Config N ↦
      K y * if j < k then ‖y j - y k‖⁻¹ else 0) volume := fun j k ↦ by
    by_cases hjk : j < k
    · simp only [hjk, ↓reduceIte]; exact (hpair (ne_of_lt hjk)).1
    · simp [hjk]
  have h1_int : Integrable (fun y : Config N ↦ K y *
      ∑ l : Fin M, ∑ j : Fin N, |Z l| * ‖y j - R l‖⁻¹) volume := by
    simp_rw [Finset.mul_sum]; exact integrable_finsetSum _ fun l _ ↦
      integrable_finsetSum _ fun j _ ↦ h1i l j
  have h2_int : Integrable (fun y : Config N ↦ K y *
      ∑ j : Fin N, ∑ k : Fin N, if j < k then ‖y j - y k‖⁻¹ else 0) volume := by
    simp_rw [Finset.mul_sum]; exact integrable_finsetSum _ fun j _ ↦
      integrable_finsetSum _ fun k _ ↦ h2i j k
  refine ⟨by simpa [Pi.add_def, coulombUpper, mul_add] using h1_int.add h2_int, ?_⟩
  simp_rw [coulombUpper, mul_add]; rw [integral_add h1_int h2_int]
  have h1_le : (∫ y : Config N, K y * ∑ l : Fin M, ∑ j : Fin N, |Z l| * ‖y j - R l‖⁻¹) ≤
      ((N : ℝ) * ∑ l : Fin M, |Z l|) * B := by
    simp_rw [Finset.mul_sum]
    rw [integral_finsetSum _ fun l _ ↦ integrable_finsetSum _ fun j _ ↦ h1i l j]
    calc _ = ∑ l : Fin M, ∑ j : Fin N, |Z l| * ∫ y : Config N, K y * ‖y j - R l‖⁻¹ := by
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [integral_finsetSum _ fun j _ ↦ h1i l j]
          exact Finset.sum_congr rfl fun j _ ↦ by
            rw [← integral_const_mul]; exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring)
      _ ≤ ∑ l : Fin M, ∑ _j : Fin N, |Z l| * B :=
          Finset.sum_le_sum fun l _ ↦ Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_left (hnuc j (R l)).2 (abs_nonneg _)
      _ = (∑ l : Fin M, (N : ℝ) * |Z l|) * B := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have h2_le : (∫ y : Config N, K y *
        ∑ j : Fin N, ∑ k : Fin N, if j < k then ‖y j - y k‖⁻¹ else 0) ≤ (N : ℝ) ^ 2 * B := by
    simp_rw [Finset.mul_sum]
    rw [integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦ h2i j k]
    calc _ = ∑ j : Fin N, ∑ k : Fin N,
            ∫ y : Config N, K y * if j < k then ‖y j - y k‖⁻¹ else 0 :=
          Finset.sum_congr rfl fun j _ ↦ integral_finsetSum _ fun k _ ↦ h2i j k
      _ ≤ ∑ _j : Fin N, ∑ _k : Fin N, B :=
          Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦ by
            by_cases hjk : j < k
            · simp only [hjk, ↓reduceIte]; exact (hpair (ne_of_lt hjk)).2
            · simp only [hjk, ↓reduceIte, mul_zero, integral_zero]; exact hB
      _ = _ := by simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, sq]; ring
  calc _ ≤ ((N : ℝ) * ∑ l : Fin M, |Z l|) * B + (N : ℝ) ^ 2 * B := add_le_add h1_le h2_le
    _ = ((N : ℝ) * (∑ l : Fin M, |Z l|) + (N : ℝ) ^ 2) * B := by ring

private theorem integral_heatKernel_config_coulombUpper_le {N M : ℕ}
    (R : Fin M → EuclideanSpace ℝ (Fin 3)) (Z : Fin M → ℝ) {t : ℝ} (ht : 0 < t) (x : Config N) :
    Integrable (fun y : Config N ↦ heatKernel t (x - y) * coulombUpper R Z y) volume ∧
    (∫ y : Config N, heatKernel t (x - y) * coulombUpper R Z y) ≤
      ((N : ℝ) * (∑ l : Fin M, |Z l|) + (N : ℝ) ^ 2) * (π * t) ^ (-1 / 2 : ℝ) :=
  integral_kernel_mul_coulombUpper_le R Z (by positivity)
    (fun j a ↦ ⟨(integral_heatKernel_config_nuclear j a ht x).1,
      (integral_heatKernel_config_nuclear j a ht x).2.2⟩)
    (fun hjk ↦ ⟨(integral_heatKernel_config_pair hjk ht x).1,
      (integral_heatKernel_config_pair hjk ht x).2.2⟩)


private lemma integrable_coulombUpper_mul_exp {N M : ℕ} (R : Fin M → EuclideanSpace ℝ (Fin 3))
    (Z : Fin M → ℝ) {κ : ℝ} (hκ : 0 < κ) :
    Integrable (fun y : Config N ↦ coulombUpper R Z y * Real.exp (-κ * ‖y‖)) volume := by
  have h3_zero : ∀ {c : ℝ}, 0 < c → Integrable
      (fun v : EuclideanSpace ℝ (Fin 3) ↦ ‖v‖⁻¹ * Real.exp (-c * ‖v‖)) volume := fun {c} hc ↦ by
    have hne0 : ∀ᵐ v : EuclideanSpace ℝ (Fin 3) ∂volume, v ≠ 0 := by rw [ae_iff]; simp
    refine ((integrable_yukawaKernel (E := EuclideanSpace ℝ (Fin 3)) hc).const_mul (4 * π)).congr
      (hne0.mono fun v hv ↦ ?_)
    dsimp only; rw [yukawaKernel_three hc hv]; field_simp [pi_pos.ne', (norm_pos_iff.mpr hv).ne']
  have h3_shift : ∀ {c : ℝ}, 0 < c → ∀ a : EuclideanSpace ℝ (Fin 3), Integrable
      (fun u : EuclideanSpace ℝ (Fin 3) ↦ ‖u - a‖⁻¹ * Real.exp (-c * ‖u‖)) volume :=
    fun {c} hc a ↦ (((h3_zero hc).comp_sub_right a).const_mul (Real.exp (c * ‖a‖))).mono'
      ((continuous_id.sub continuous_const).norm.measurable.inv.mul
        (continuous_exp.comp
          (continuous_const.mul continuous_norm)).measurable).aestronglyMeasurable
      (ae_of_all _ fun u ↦ by
        rw [Real.norm_of_nonneg (by positivity)]
        have hex : Real.exp (-c * ‖u‖) ≤ Real.exp (c * ‖a‖) * Real.exp (-c * ‖u - a‖) := by
          rw [← Real.exp_add]; exact exp_le_exp.mpr (by nlinarith [norm_sub_le u a])
        calc ‖u - a‖⁻¹ * Real.exp (-c * ‖u‖)
            ≤ ‖u - a‖⁻¹ * (Real.exp (c * ‖a‖) * Real.exp (-c * ‖u - a‖)) :=
              mul_le_mul_of_nonneg_left hex (by positivity)
          _ = _ := by ring)
  have hnuc : ∀ (j : Fin N) (a : EuclideanSpace ℝ (Fin 3)),
      Integrable (fun y : Config N ↦ ‖y j - a‖⁻¹ * Real.exp (-κ * ‖y‖)) volume := fun j a ↦ by
    let E_j := PiLp 2 fun _ : {i : Fin N // i ≠ j} ↦ EuclideanSpace ℝ (Fin 3)
    let Φ : Config N ≃ₜ EuclideanSpace ℝ (Fin 3) × E_j :=
      (splitParticleEquiv j).toHomeomorph.trans
        (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin 3)) E_j).toHomeomorph
    have hmp : MeasurePreserving Φ volume volume :=
      (WithLp.volume_preserving_ofLp (EuclideanSpace ℝ (Fin 3)) E_j).comp
        (measurePreserving_splitParticleEquiv j)
    set c := κ / √2
    have hc : 0 < c := by positivity
    have hEj : Integrable (fun w : E_j ↦ Real.exp (-c * ‖w‖)) volume :=
      (integrable_exp_neg_mul_norm (volume : Measure E_j) hc).congr
        (ae_of_all _ fun w ↦ by dsimp only; rw [neg_mul])
    refine ((hmp.integrable_comp_emb Φ.toMeasurableEquiv.measurableEmbedding).mpr
        ((h3_shift hc a).mul_prod hEj)).mono'
      ((((PiLp.continuous_apply 2 _ j).sub continuous_const).norm.measurable.inv.mul
        (continuous_exp.comp
          (continuous_const.mul continuous_norm)).measurable).aestronglyMeasurable)
      (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    have hΦ1 : (Φ y).1 = y j := splitParticleEquiv_apply_fst j y
    have hnorm : ‖y‖ ^ 2 = ‖(Φ y).1‖ ^ 2 + ‖(Φ y).2‖ ^ 2 := by
      rw [hΦ1, ← (splitParticleEquiv j).norm_map y, WithLp.prod_norm_sq_eq_of_L2,
        splitParticleEquiv_apply_fst]; rfl
    have hle_sum : ‖(Φ y).1‖ + ‖(Φ y).2‖ ≤ √2 * ‖y‖ := by
      have hsq : (‖(Φ y).1‖ + ‖(Φ y).2‖) ^ 2 ≤ (√2 * ‖y‖) ^ 2 := by
        rw [mul_pow, sq_sqrt zero_le_two, hnorm]; nlinarith [sq_nonneg (‖(Φ y).1‖ - ‖(Φ y).2‖)]
      nlinarith [norm_nonneg (Φ y).1, norm_nonneg (Φ y).2,
        mul_nonneg (sqrt_nonneg 2) (norm_nonneg y)]
    have hex : Real.exp (-κ * ‖y‖) ≤ Real.exp (-c * ‖(Φ y).1‖) * Real.exp (-c * ‖(Φ y).2‖) := by
      rw [← Real.exp_add]; refine exp_le_exp.mpr ?_
      have : -κ * ‖y‖ ≤ -(κ / √2) * (‖(Φ y).1‖ + ‖(Φ y).2‖) := by
        rw [neg_mul, neg_mul, neg_le_neg_iff, div_mul_eq_mul_div,
          div_le_iff₀ (sqrt_pos.mpr zero_lt_two)]; nlinarith
      dsimp only [c]; linarith
    calc ‖y j - a‖⁻¹ * Real.exp (-κ * ‖y‖)
        = ‖(Φ y).1 - a‖⁻¹ * Real.exp (-κ * ‖y‖) := by rw [hΦ1]
      _ ≤ ‖(Φ y).1 - a‖⁻¹ * (Real.exp (-c * ‖(Φ y).1‖) * Real.exp (-c * ‖(Φ y).2‖)) :=
          mul_le_mul_of_nonneg_left hex (by positivity)
      _ = ((fun z : EuclideanSpace ℝ (Fin 3) × E_j ↦
            ‖z.1 - a‖⁻¹ * Real.exp (-c * ‖z.1‖) * Real.exp (-c * ‖z.2‖)) ∘ Φ) y := by
          dsimp only [Function.comp_apply]; ring
  have hpair : ∀ {j k : Fin N}, j ≠ k →
      Integrable (fun y : Config N ↦ ‖y j - y k‖⁻¹ * Real.exp (-κ * ‖y‖)) volume :=
    fun {j k} hjk ↦ by
      let U := pairOrthoEquiv hjk
      have hcomp : ∀ y : Config N, ‖y j - y k‖⁻¹ * Real.exp (-κ * ‖y‖) =
          (√2)⁻¹ * (‖(U y) j - 0‖⁻¹ * Real.exp (-κ * ‖U y‖)) := fun y ↦ by
        rw [U.norm_map, show ‖U y j - 0‖ = (√2)⁻¹ * ‖y j - y k‖ by
          rw [sub_zero, pairOrthoEquiv_apply_fst hjk y, norm_smul,
            Real.norm_of_nonneg (by positivity)], mul_inv, inv_inv]
        field_simp [(sqrt_pos.mpr zero_lt_two).ne']
      simp_rw [hcomp]
      exact (U.measurePreserving.integrable_comp_emb
        U.toHomeomorph.toMeasurableEquiv.measurableEmbedding).mpr ((hnuc j 0).const_mul _)
  have h1 : Integrable (fun y : Config N ↦
      (∑ l : Fin M, ∑ j : Fin N, |Z l| * ‖y j - R l‖⁻¹) * Real.exp (-κ * ‖y‖)) volume := by
    simp_rw [Finset.sum_mul]
    exact integrable_finsetSum _ fun l _ ↦ integrable_finsetSum _ fun j _ ↦ by
      simpa [mul_assoc] using (hnuc j (R l)).const_mul |Z l|
  have h2 : Integrable (fun y : Config N ↦
      (∑ j : Fin N, ∑ k : Fin N, if j < k then ‖y j - y k‖⁻¹ else 0) *
        Real.exp (-κ * ‖y‖)) volume := by
    simp_rw [Finset.sum_mul]
    exact integrable_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦ by
      by_cases hjk : j < k
      · simp only [hjk, ↓reduceIte]; exact hpair (ne_of_lt hjk)
      · simp [hjk]
  exact (h1.add h2).congr (ae_of_all _ fun y ↦ by simp [coulombUpper, add_mul])

/-- Exponentially decaying functions remain integrable after multiplying by `V`. -/
theorem integrable_coulombPotential_mul_of_hasExpDecay {N M : ℕ}
    (R : Fin M → EuclideanSpace ℝ (Fin 3)) (Z : Fin M → ℝ) {κ : ℝ} (hκ : 0 < κ)
    {ψ : Config N → ℂ} (hψm : AEStronglyMeasurable ψ volume) (hdec : HasExpDecay κ ψ) :
    Integrable (fun y : Config N ↦ (coulombPotential R Z y : ℂ) * ψ y) volume := by
  obtain ⟨C, hC⟩ := (hasExpDecay_def κ ψ).mp hdec
  refine ((integrable_coulombUpper_mul_exp (N := N) R Z hκ).const_mul C).mono'
    ((Complex.continuous_ofReal.measurable.comp
      (measurable_coulombPotential R Z)).aestronglyMeasurable.mul hψm) (ae_of_all _ fun y ↦ ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  calc |coulombPotential R Z y| * ‖ψ y‖
      ≤ coulombUpper R Z y * (C * Real.exp (-κ * ‖y‖)) :=
        mul_le_mul (abs_coulombPotential_le_upper R Z y) (hC y) (norm_nonneg _)
          (coulombUpper_nonneg R Z y)
    _ = _ := by ring

/-- **Weak-to-pointwise Yukawa resolvent representation**: any exponentially decaying weak Coulomb
eigenfunction satisfies `ψ =ᵐ G_λ ⋆ ((λ² + E - V) ψ)` for every `λ > 0`. -/
theorem IsWeakCoulombEigenfunction.ae_eq_yukawaConv {N M : ℕ}
    {R : Fin M → EuclideanSpace ℝ (Fin 3)} {Z : Fin M → ℝ} {E κ lam : ℝ}
    {ψ : Config N → ℂ} (hψ : IsWeakCoulombEigenfunction R Z E ψ)
    (hκ : 0 < κ) (hdec : HasExpDecay κ ψ) (hlam : 0 < lam) :
    ψ =ᵐ[volume] yukawaConv lam
      (fun y : Config N ↦ ((lam ^ 2 + E - coulombPotential R Z y : ℝ) : ℂ) * ψ y) := by
  have : (volume : Measure (Config N)).IsNegInvariant := isNegInvariant_volume_config N
  set V := coulombPotential (N := N) R Z
  set f : Config N → ℂ := fun y ↦ ((lam ^ 2 + E - V y : ℝ) : ℂ) * ψ y
  have hψ_int : Integrable ψ volume := hdec.integrable hκ hψ.memLp.aestronglyMeasurable
  have hVψ_int : Integrable (fun y ↦ (V y : ℂ) * ψ y) volume :=
    integrable_coulombPotential_mul_of_hasExpDecay R Z hκ hψ.memLp.aestronglyMeasurable hdec
  have hf_int : Integrable f volume :=
    ((hψ_int.const_mul ((lam ^ 2 + E : ℝ) : ℂ)).sub hVψ_int).congr
      (ae_of_all _ fun y ↦ by dsimp [f]; push_cast; ring)
  have hconv_int : Integrable (yukawaConv lam f) volume := by
    have hceq : yukawaConv lam f =
        yukawaKernel lam ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f := by
      ext x; rw [yukawaConv_eq_sub, convolution_def]; rfl
    rw [hceq]
    exact (integrable_yukawaKernel (E := Config N) hlam).integrable_convolution
      (L := ContinuousLinearMap.lsmul ℝ ℝ) hf_int
  refine ae_eq_of_integral_contDiff_smul_eq hψ_int.locallyIntegrable hconv_int.locallyIntegrable
    fun φ hφ hφc ↦ ?_
  obtain ⟨M₀, hφM0⟩ := hφ.continuous.bounded_above_of_compact_support hφc
  obtain ⟨M₂, hΔφM0⟩ := (hφ.of_le (by simp)).continuous_laplacian.bounded_above_of_compact_support
    hφc.laplacian
  set M₀' := max M₀ 0; set M₂' := max M₂ 0
  have hφM : ∀ x, |φ x| ≤ M₀' := fun x ↦ (Real.norm_eq_abs _ ▸ hφM0 x).trans (le_max_left _ _)
  have hΔφM : ∀ x, |Δ φ x| ≤ M₂' := fun x ↦ (Real.norm_eq_abs _ ▸ hΔφM0 x).trans (le_max_left _ _)
  have hheat_eq : ∀ {t : ℝ}, 0 < t →
      (∫ x, ψ x * (-(((heatKernel t ⋆ Δ φ) x : ℝ) : ℂ))) +
        (∫ x, (V x : ℂ) * ψ x * (((heatKernel t ⋆ φ) x : ℝ) : ℂ)) =
        (E : ℂ) * ∫ x, ψ x * (((heatKernel t ⋆ φ) x : ℝ) : ℂ) := fun {t} ht ↦ by
    let u : Config N → ℝ := heatKernel t ⋆ φ
    have hu_sm : ContDiff ℝ ∞ u :=
      contDiff_heatKernel_convolution ht (ae_of_all _ hφM)
    have hΔu : Δ u = heatKernel t ⋆ Δ φ :=
      hφc.laplacian_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ)
        (integrable_heatKernel ht).locallyIntegrable (hφ.of_le (by simp))
    have hu_le : ∀ x, |u x| ≤ M₀' := fun x ↦
      Real.norm_eq_abs _ ▸ norm_heatKernel_convolution_le ht (ae_of_all _ hφM) x
    have hΔu_le : ∀ x, |Δ u x| ≤ M₂' := fun x ↦ by
      rw [hΔu, ← Real.norm_eq_abs]; exact norm_heatKernel_convolution_le ht (ae_of_all _ hΔφM) x
    obtain ⟨D₁, hD₁⟩ := exists_integral_norm_iteratedFDeriv_heatKernel_le (E := Config N) 1
    set M₁ : ℝ := max D₁ 0 * t ^ (-1 / 2 : ℝ) * M₀'
    have hgradu_le : ∀ x, ‖∇ u x‖ ≤ M₁ := fun x ↦ by
      rw [gradient, LinearIsometryEquiv.norm_map, ← norm_iteratedFDeriv_one]
      have h2 := hD₁ t ht; rw [Nat.cast_one] at h2
      exact (norm_iteratedFDeriv_heatKernel_convolution_le ht (ae_of_all _ hφM) 1 x).trans
        (mul_le_mul_of_nonneg_right
          (h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (rpow_nonneg ht.le _)))
          (le_max_right _ _))
    obtain ⟨Ccut, hcut⟩ := exists_forall_contDiff_cutoff_ball_norm_laplacian_le (E := Config N)
    choose χ hχ_sm hχ_supp hχ_one _ hχ_df hχ_Δ hχ_Icc using
      fun n : ℕ ↦ hcut (n + 1 : ℝ) (by positivity)
    have hweak_n : ∀ n : ℕ,
        (∫ x, ψ x * (-(Δ (fun y ↦ χ n y * u y) x : ℂ))) +
          (∫ x, (V x : ℂ) * ψ x * (((χ n x * u x : ℝ) : ℂ))) =
          (E : ℂ) * ∫ x, ψ x * (((χ n x * u x : ℝ) : ℂ)) := fun n ↦
      ((isWeakCoulombEigenfunction_iff_real R Z E ψ).mp hψ).2 (fun y ↦ χ n y * u y)
        ((hχ_sm n).mul hu_sm) ((hχ_supp n).mul_right)
    have hχ_tend : ∀ x, Tendsto (fun n ↦ χ n x) atTop (𝓝 1) := fun x ↦ by
      obtain ⟨N₀, hN₀⟩ := exists_nat_gt ‖x‖
      exact tendsto_const_nhds.congr' ((eventually_ge_atTop N₀).mono fun n hn ↦
        ((hχ_one n x (by have : (N₀ : ℝ) ≤ n := Nat.cast_le.mpr hn; linarith)).self_of_nhds).symm)
    have hΔχu_tend : ∀ x, Tendsto (fun n ↦ Δ (fun y ↦ χ n y * u y) x) atTop (𝓝 (Δ u x)) :=
      fun x ↦ by
        obtain ⟨N₀, hN₀⟩ := exists_nat_gt ‖x‖
        refine tendsto_const_nhds.congr' ((eventually_ge_atTop N₀).mono fun n hn ↦ ?_)
        have hloc : (fun y ↦ χ n y * u y) =ᶠ[𝓝 x] u :=
          (hχ_one n x (by have : (N₀ : ℝ) ≤ n := Nat.cast_le.mpr hn; linarith)).mono fun y hy ↦ by
            dsimp only at hy ⊢; rw [hy, one_mul]
        exact (laplacian_congr_nhds hloc).self_of_nhds.symm
    have hΔχu_bdd : ∀ n x, |Δ (fun y ↦ χ n y * u y) x| ≤
        M₂' + 2 * max Ccut 0 * M₁ + max Ccut 0 * M₀' := fun n x ↦ by
      rw [((hχ_sm n).contDiffAt.of_le (by simp)).laplacian_fun_mul
        (hu_sm.contDiffAt.of_le (by simp))]
      have h1 : |χ n x * Δ u x| ≤ M₂' := by
        rw [abs_mul, abs_of_nonneg (hχ_Icc n x).1]
        exact (mul_le_mul_of_nonneg_right (hχ_Icc n x).2 (abs_nonneg _)).trans
          (by rw [one_mul]; exact hΔu_le x)
      have h2 : |2 * ⟪∇ (χ n) x, ∇ u x⟫_ℝ| ≤ 2 * max Ccut 0 * M₁ := by
        rw [abs_mul, abs_of_pos zero_lt_two]
        have hg : ‖∇ (χ n) x‖ ≤ max Ccut 0 := by
          rw [gradient, LinearIsometryEquiv.norm_map]
          exact (hχ_df n x).trans
            ((div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)).trans
              (div_le_self (le_max_right Ccut 0) (by linarith [Nat.cast_nonneg (α := ℝ) n])))
        calc 2 * |⟪∇ (χ n) x, ∇ u x⟫_ℝ| ≤ 2 * (‖∇ (χ n) x‖ * ‖∇ u x‖) := by
              gcongr; exact abs_real_inner_le_norm _ _
          _ ≤ 2 * (max Ccut 0 * M₁) := by gcongr; exact hgradu_le x
          _ = _ := by ring
      have h3 : |u x * Δ (χ n) x| ≤ max Ccut 0 * M₀' := by
        rw [abs_mul, mul_comm]
        have hd : |Δ (χ n) x| ≤ max Ccut 0 := by
          rw [← Real.norm_eq_abs]
          exact (hχ_Δ n x).trans
            ((div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)).trans
              (div_le_self (le_max_right Ccut 0) (by nlinarith [Nat.cast_nonneg (α := ℝ) n])))
        exact mul_le_mul hd (hu_le x) (abs_nonneg _) (le_max_right _ _)
      exact ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans (by linarith)
    have hL1 : Tendsto (fun n ↦ ∫ x, ψ x * (-(Δ (fun y ↦ χ n y * u y) x : ℂ))) atTop
        (𝓝 (∫ x, ψ x * (-(Δ u x : ℂ)))) :=
      tendsto_integral_of_dominated_convergence
        (fun x ↦ (M₂' + 2 * max Ccut 0 * M₁ + max Ccut 0 * M₀') * ‖ψ x‖)
        (fun n ↦ hψ.memLp.aestronglyMeasurable.mul
          (Complex.continuous_ofReal.comp (((hχ_sm n).mul hu_sm).of_le
            (by simp)).continuous_laplacian).neg.aestronglyMeasurable)
        (hψ_int.norm.const_mul _)
        (fun n ↦ ae_of_all _ fun x ↦ by
          rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, mul_comm]
          exact mul_le_mul_of_nonneg_right (hΔχu_bdd n x) (norm_nonneg _))
        (ae_of_all _ fun x ↦ tendsto_const_nhds.mul
          (Complex.continuous_ofReal.continuousAt.tendsto.comp (hΔχu_tend x)).neg)
    have htend_mul : ∀ {g : Config N → ℂ}, Integrable g volume →
        Tendsto (fun n ↦ ∫ x, g x * ((χ n x * u x : ℝ) : ℂ)) atTop
          (𝓝 (∫ x, g x * (u x : ℂ))) := fun {g} hg ↦
      tendsto_integral_of_dominated_convergence (fun x ↦ M₀' * ‖g x‖)
        (fun n ↦ hg.aestronglyMeasurable.mul
          (Complex.continuous_ofReal.comp
            ((hχ_sm n).continuous.mul hu_sm.continuous)).aestronglyMeasurable)
        (hg.norm.const_mul M₀')
        (fun n ↦ ae_of_all _ fun x ↦ by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
            abs_of_nonneg (hχ_Icc n x).1, mul_comm]
          exact mul_le_mul_of_nonneg_right
            ((mul_le_mul_of_nonneg_right (hχ_Icc n x).2 (abs_nonneg _)).trans
              (by rw [one_mul]; exact hu_le x)) (norm_nonneg _))
        (ae_of_all _ fun x ↦ tendsto_const_nhds.mul
          (Complex.continuous_ofReal.continuousAt.tendsto.comp
            (by simpa [one_mul] using (hχ_tend x).mul tendsto_const_nhds)))
    simpa only [hΔu] using tendsto_nhds_unique (hL1.add (htend_mul hVψ_int))
      ((tendsto_const_nhds.mul (htend_mul hψ_int)).congr fun n ↦ (hweak_n n).symm)
  have hlap_fub : ∀ {g : Config N → ℂ} {h : Config N → ℝ} {Mh : ℝ},
      Integrable g volume → ContDiff ℝ ∞ h → (∀ x, |h x| ≤ Mh) →
      IntegrableOn (fun t : ℝ ↦ Real.exp (-lam ^ 2 * t) •
        ∫ x, g x * (((heatKernel t ⋆ h) x : ℝ) : ℂ)) (Ioi 0) volume ∧
      (∫ t in Ioi (0 : ℝ), Real.exp (-lam ^ 2 * t) •
          ∫ x, g x * (((heatKernel t ⋆ h) x : ℝ) : ℂ)) =
        ∫ x, g x * ((yukawaConv lam h x : ℝ) : ℂ) := fun {g h Mh} hg hh hMh ↦ by
    have hK_sm : StronglyMeasurable (fun p : ℝ × Config N ↦ (heatKernel p.1 ⋆ h) p.2) := by
      have hm : Measurable (fun q : (ℝ × Config N) × Config N ↦
          heatKernel q.1.1 q.2 * h (q.1.2 - q.2)) :=
        (by simp only [heatKernel_apply]; fun_prop : Measurable fun q : (ℝ × Config N) × Config N ↦
          heatKernel q.1.1 q.2).mul
          (hh.continuous.measurable.comp ((measurable_snd.comp measurable_fst).sub measurable_snd))
      simpa only [convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul] using
        hm.stronglyMeasurable.integral_prod_right'
    have hprod : Integrable (Function.uncurry fun (t : ℝ) (x : Config N) ↦
        Real.exp (-lam ^ 2 * t) • (g x * (((heatKernel t ⋆ h) x : ℝ) : ℂ)))
        ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
      refine ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (sq_pos_of_pos hlam)) 0).mul_prod
          (hg.norm.const_mul Mh)).mono'
        (((measurable_exp.comp (measurable_const.mul measurable_fst)).aestronglyMeasurable).smul
          ((hg.aestronglyMeasurable.comp_quasiMeasurePreserving
            Measure.quasiMeasurePreserving_snd).mul
            (Complex.continuous_ofReal.comp_aestronglyMeasurable hK_sm.aestronglyMeasurable))) ?_
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)]
        with p hp
      have hkh : |(heatKernel p.1 ⋆ h) p.2| ≤ Mh :=
        Real.norm_eq_abs _ ▸ norm_heatKernel_convolution_le hp (ae_of_all _ hMh) p.2
      rw [Function.uncurry_apply_pair, norm_smul, Real.norm_of_nonneg (exp_pos _).le, norm_mul,
        Complex.norm_real, Real.norm_eq_abs]
      calc _ ≤ Real.exp (-lam ^ 2 * p.1) * (‖g p.2‖ * Mh) := by gcongr
        _ = _ := by ring
    refine ⟨hprod.integral_prod_left.congr (ae_of_all _ fun t ↦ by
      dsimp only [Function.uncurry]; exact integral_smul _ _), ?_⟩
    calc (∫ t in Ioi (0 : ℝ), Real.exp (-lam ^ 2 * t) •
            ∫ x, g x * (((heatKernel t ⋆ h) x : ℝ) : ℂ))
        = ∫ t in Ioi (0 : ℝ), ∫ x,
            Real.exp (-lam ^ 2 * t) • (g x * (((heatKernel t ⋆ h) x : ℝ) : ℂ)) :=
          setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ (integral_smul _ _).symm
      _ = ∫ x, ∫ t in Ioi (0 : ℝ),
            Real.exp (-lam ^ 2 * t) • (g x * (((heatKernel t ⋆ h) x : ℝ) : ℂ)) :=
          integral_integral_swap hprod
      _ = ∫ x, g x * ((yukawaConv lam h x : ℝ) : ℂ) := by
          refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
          have hrew : ∀ t : ℝ, Real.exp (-lam ^ 2 * t) • (g x * (((heatKernel t ⋆ h) x : ℝ) : ℂ)) =
              g x * (((Real.exp (-lam ^ 2 * t) • (heatKernel t ⋆ h) x : ℝ) : ℂ)) := fun t ↦ by
            simp only [Complex.real_smul, smul_eq_mul]; push_cast; ring
          simp_rw [hrew, integral_const_mul]
          have hint_tx : IntegrableOn (fun t : ℝ ↦ Real.exp (-lam ^ 2 * t) • (heatKernel t ⋆ h) x)
              (Ioi 0) volume :=
            ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (sq_pos_of_pos hlam)) 0).const_mul Mh).mono'
              ((measurable_exp.comp (measurable_const.mul measurable_id)).aestronglyMeasurable.smul
                (hK_sm.comp_measurable
                  (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
              ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ by
                rw [norm_smul, Real.norm_of_nonneg (exp_pos _).le, mul_comm]
                exact mul_le_mul_of_nonneg_right
                  (norm_heatKernel_convolution_le ht (ae_of_all _ hMh) x) (exp_pos _).le)
          rw [show (∫ t in Ioi (0 : ℝ),
                ((Real.exp (-lam ^ 2 * t) • (heatKernel t ⋆ h) x : ℝ) : ℂ)) =
              ((∫ t in Ioi (0 : ℝ), Real.exp (-lam ^ 2 * t) • (heatKernel t ⋆ h) x : ℝ) : ℂ) from
              Complex.ofRealCLM.integral_comp_comm hint_tx,
            ← yukawaConv_eq_integral_heatKernel_convolution hlam
              hh.continuous.aestronglyMeasurable (ae_of_all _ hMh) x]
  have hΔφ_sm : ContDiff ℝ ∞ (fun x ↦ -Δ φ x) := (hφ.laplacian (m := ∞) (by simp)).neg
  have hnegΔφM : ∀ x, |-Δ φ x| ≤ M₂' := fun x ↦ by rw [abs_neg]; exact hΔφM x
  have hlap_eq :
      (∫ x, ψ x * ((yukawaConv lam (fun y ↦ -Δ φ y) x : ℝ) : ℂ)) +
        (∫ x, (V x : ℂ) * ψ x * ((yukawaConv lam φ x : ℝ) : ℂ)) =
        (E : ℂ) * ∫ x, ψ x * ((yukawaConv lam φ x : ℝ) : ℂ) := by
    obtain ⟨hint1, h1⟩ := hlap_fub hψ_int hΔφ_sm hnegΔφM
    obtain ⟨hint2, h2⟩ := hlap_fub hVψ_int hφ hφM
    obtain ⟨_, h3⟩ := hlap_fub hψ_int hφ hφM
    rw [← h1, ← h2, ← h3, ← integral_add hint1 hint2, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    have hneg : (heatKernel t ⋆ fun y ↦ -Δ φ y) = fun x ↦ -(heatKernel t ⋆ Δ φ) x := by
      ext x; simp [convolution_def, mul_neg, integral_neg]
    simp_rw [hneg, Complex.ofReal_neg, ← smul_add, hheat_eq ht]; simp [Complex.real_smul]; ring
  have hY_int : ∀ {u : Config N → ℝ} {Mu : ℝ}, Continuous u → (∀ x, |u x| ≤ Mu) → ∀ x,
      Integrable (fun y : Config N ↦ yukawaKernel lam (x - y) • u y) volume :=
    fun {u Mu} hu hMu x ↦
      ((integrable_yukawaKernel (E := Config N) hlam).comp_sub_left x |>.mul_const Mu).mono'
        (((integrable_yukawaKernel (E := Config N)
            hlam).aestronglyMeasurable.comp_quasiMeasurePreserving
          (quasiMeasurePreserving_sub_left_of_right_invariant volume x)).smul
          hu.aestronglyMeasurable)
        (ae_of_all _ fun y ↦ by
          rw [norm_smul, Real.norm_of_nonneg (yukawaKernel_nonneg lam _), Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (hMu y) (yukawaKernel_nonneg lam _))
  have hfund : ∀ x, yukawaConv lam (fun y ↦ -Δ φ y) x + lam ^ 2 * yukawaConv lam φ x = φ x :=
    fun x ↦ by
      have hadd : yukawaConv lam (fun y ↦ -Δ φ y) x + lam ^ 2 * yukawaConv lam φ x =
          yukawaConv lam (fun y ↦ -Δ φ y + lam ^ 2 * φ y) x := by
        simp only [yukawaConv_def]
        rw [← integral_const_mul, ← integral_add (hY_int hΔφ_sm.continuous hnegΔφM x)
          ((hY_int hφ.continuous hφM x).const_mul (lam ^ 2))]
        exact integral_congr_ae (ae_of_all _ fun y ↦ by simp only [smul_eq_mul]; ring)
      rw [hadd]
      simpa [smul_eq_mul] using yukawaConv_neg_laplacian_add hlam (hφ.of_le (by simp)) hφc x
  have hmul_Yint : ∀ {g : Config N → ℂ} {u : Config N → ℝ} {Mu : ℝ},
      Integrable g volume → Continuous u → (∀ x, |u x| ≤ Mu) →
      Integrable (fun x ↦ g x * ((yukawaConv lam u x : ℝ) : ℂ)) volume :=
    fun {g u Mu} hg hu hMu ↦ by
    have hYu_sm : AEStronglyMeasurable (yukawaConv lam u) volume := by
      have hceq : yukawaConv lam u =
          yukawaKernel lam ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u := by
        ext x; rw [yukawaConv_eq_sub, convolution_def]; rfl
      rw [hceq]
      exact (integrable_yukawaKernel (E := Config N) hlam).aestronglyMeasurable.convolution
        (ContinuousLinearMap.lsmul ℝ ℝ) hu.aestronglyMeasurable
    refine (hg.norm.const_mul ((lam ^ 2)⁻¹ * Mu)).mono'
      (hg.aestronglyMeasurable.mul (Complex.continuous_ofReal.comp_aestronglyMeasurable hYu_sm))
      (ae_of_all _ fun x ↦ by
        rw [norm_mul, Complex.norm_real, mul_comm]
        exact mul_le_mul_of_nonneg_right
          (norm_yukawaConv_le hlam (ae_of_all _ hMu) x) (norm_nonneg _))
  have hlhs_eq : ∫ x, φ x • ψ x =
      (∫ x, ψ x * ((yukawaConv lam (fun y ↦ -Δ φ y) x : ℝ) : ℂ)) +
        ((lam ^ 2 : ℝ) : ℂ) * ∫ x, ψ x * ((yukawaConv lam φ x : ℝ) : ℂ) := by
    rw [← integral_const_mul, ← integral_add (hmul_Yint hψ_int hΔφ_sm.continuous hnegΔφM)
      ((hmul_Yint hψ_int hφ.continuous hφM).const_mul _)]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by
      dsimp only; rw [Complex.real_smul, ← hfund x]; push_cast; ring)
  have hrhs_eq : ∫ x, φ x • yukawaConv lam f x = ∫ y, f y * ((yukawaConv lam φ y : ℝ) : ℂ) := by
    have hprod : Integrable (fun p : Config N × Config N ↦
        (φ p.1 : ℂ) * (yukawaKernel lam (p.1 - p.2) • f p.2)) (volume.prod volume) := by
      let e : Config N × Config N ≃ᵐ Config N × Config N :=
        { toFun := fun p ↦ (p.1 - p.2, p.2), invFun := fun p ↦ (p.1 + p.2, p.2),
          left_inv := fun ⟨_, _⟩ ↦ Prod.ext (sub_add_cancel _ _) rfl,
          right_inv := fun ⟨_, _⟩ ↦ Prod.ext (add_sub_cancel_right _ _) rfl,
          measurable_toFun := (measurable_fst.sub measurable_snd).prodMk measurable_snd,
          measurable_invFun := (measurable_fst.add measurable_snd).prodMk measurable_snd }
      have hdom : Integrable (fun p : Config N × Config N ↦
          M₀' * (yukawaKernel lam (p.1 - p.2) * ‖f p.2‖)) (volume.prod volume) :=
        ((measurePreserving_sub_prod (volume : Measure (Config N)) volume).integrable_comp_emb
          e.measurableEmbedding).mpr
          (((integrable_yukawaKernel (E := Config N) hlam).mul_prod hf_int.norm).const_mul M₀')
      refine hdom.mono'
        (((Complex.continuous_ofReal.comp
            hφ.continuous).aestronglyMeasurable.comp_quasiMeasurePreserving
          Measure.quasiMeasurePreserving_fst).mul
          (((integrable_yukawaKernel (E := Config N)
              hlam).aestronglyMeasurable.comp_quasiMeasurePreserving
            (quasiMeasurePreserving_sub_of_right_invariant volume volume)).smul
            (hf_int.aestronglyMeasurable.comp_quasiMeasurePreserving
              Measure.quasiMeasurePreserving_snd)))
        (ae_of_all _ fun p ↦ by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_smul,
            Real.norm_of_nonneg (yukawaKernel_nonneg lam _)]
          exact mul_le_mul_of_nonneg_right (hφM p.1)
            (mul_nonneg (yukawaKernel_nonneg lam _) (norm_nonneg _)))
    calc ∫ x, φ x • yukawaConv lam f x
        = ∫ x, ∫ y, (φ x : ℂ) * (yukawaKernel lam (x - y) • f y) :=
          integral_congr_ae (ae_of_all _ fun x ↦ by
            dsimp only; rw [Complex.real_smul, yukawaConv_def, ← integral_const_mul])
      _ = ∫ y, ∫ x, (φ x : ℂ) * (yukawaKernel lam (x - y) • f y) := integral_integral_swap hprod
      _ = ∫ y, f y * ((yukawaConv lam φ y : ℝ) : ℂ) := by
          refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
          have hsym : ∀ x, (φ x : ℂ) * (yukawaKernel lam (x - y) • f y) =
              f y * (((yukawaKernel lam (y - x) • φ x : ℝ) : ℂ)) := fun x ↦ by
            have hY : yukawaKernel lam (x - y) = yukawaKernel lam (y - x) := by
              simp only [yukawaKernel_def, heatKernel_apply, norm_sub_rev]
            rw [hY, Complex.real_smul, smul_eq_mul]; push_cast; ring
          simp_rw [hsym, integral_const_mul, yukawaConv_def]
          exact congrArg (f y * ·)
            (Complex.ofRealCLM.integral_comp_comm (hY_int hφ.continuous hφM y))
  have hf_expand : ∫ y, f y * ((yukawaConv lam φ y : ℝ) : ℂ) =
      ((lam ^ 2 : ℝ) : ℂ) * (∫ y, ψ y * ((yukawaConv lam φ y : ℝ) : ℂ)) +
      (E : ℂ) * (∫ y, ψ y * ((yukawaConv lam φ y : ℝ) : ℂ)) -
      ∫ y, (V y : ℂ) * ψ y * ((yukawaConv lam φ y : ℝ) : ℂ) := by
    have h1 := (hmul_Yint hψ_int hφ.continuous hφM).const_mul ((lam ^ 2 : ℝ) : ℂ)
    have h2 := (hmul_Yint hψ_int hφ.continuous hφM).const_mul (E : ℂ)
    have h3 := hmul_Yint hVψ_int hφ.continuous hφM
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add h1 h2,
      ← integral_sub (f := fun y ↦ ((lam ^ 2 : ℝ) : ℂ) * (ψ y * ((yukawaConv lam φ y : ℝ) : ℂ)) +
        (E : ℂ) * (ψ y * ((yukawaConv lam φ y : ℝ) : ℂ))) (h1.add h2) h3]
    exact integral_congr_ae (ae_of_all _ fun y ↦ by dsimp [f]; push_cast; ring)
  rw [hlhs_eq, hrhs_eq, hf_expand]; linear_combination hlap_eq

/-- Exponentially weighted local Lipschitz bound for the Yukawa convolution `G_λ ⋆ u`. -/
private theorem exists_norm_yukawaConv_sub_le_exp {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    ∃ C > 0, ∀ {lam κ M : ℝ} {u : E → ℂ},
      0 < lam → 0 ≤ κ → 4 * κ ≤ lam → 0 ≤ M → AEStronglyMeasurable u volume →
      (∀ y, ‖u y‖ ≤ M * Real.exp (-κ * ‖y‖)) → ∀ x₁ x₂ : E, ‖x₁ - x₂‖ ≤ 1 →
      ‖yukawaConv lam u x₁ - yukawaConv lam u x₂‖ ≤
        C * M * Real.exp κ * lam⁻¹ * Real.exp (-κ * ‖x₁‖) * ‖x₁ - x₂‖ := by
  set d : ℝ := (Module.finrank ℝ E : ℝ)
  obtain ⟨D₁, _, hD₁⟩ :=
    exists_norm_iteratedFDeriv_heatKernel_le_mul_rpow_mul_heatKernel (E := E) 1
  set I_12 := ∫ s in Ioi (0 : ℝ), s ^ (-1 / 2 : ℝ) * Real.exp (-s)
  have hI12_nn : 0 ≤ I_12 :=
    setIntegral_nonneg measurableSet_Ioi fun s hs ↦ mul_nonneg (rpow_nonneg hs.le _) (exp_pos _).le
  set K_exp : ℝ := (2 : ℝ) ^ (d / 2)
  refine ⟨2 * K_exp * D₁ * (I_12 + 1), by positivity,
    fun {lam κ M u} hlam hκ h4κ hM hu_m hu_le x₁ x₂ h12 ↦ ?_⟩
  have hu_bdd : ∀ y, ‖u y‖ ≤ M := fun y ↦
    (hu_le y).trans (mul_le_of_le_one_right hM (exp_le_one_iff.mpr (by nlinarith [norm_nonneg y])))
  rw [yukawaConv_eq_integral_heatKernel_convolution hlam hu_m (ae_of_all _ hu_bdd) x₁,
    yukawaConv_eq_integral_heatKernel_convolution hlam hu_m (ae_of_all _ hu_bdd) x₂]
  have hint_t : ∀ x, IntegrableOn (fun t : ℝ ↦ Real.exp (-lam ^ 2 * t) • (heatKernel t ⋆ u) x)
      (Ioi 0) volume := fun x ↦ by
    refine ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (sq_pos_of_pos hlam)) 0).const_mul M).mono'
      ((measurable_exp.comp (measurable_const.mul measurable_id)).aestronglyMeasurable.smul
        (by
          have h1 : AEStronglyMeasurable (fun q : ℝ × E ↦ heatKernel q.1 q.2 • u (x - q.2))
              ((volume.restrict (Ioi 0)).prod volume) :=
            (by simp only [heatKernel_apply]; fun_prop : Measurable fun q : ℝ × E ↦
              heatKernel q.1 q.2).aestronglyMeasurable.smul (hu_m.comp_quasiMeasurePreserving
              ((quasiMeasurePreserving_sub_left_of_right_invariant volume x).comp
                Measure.quasiMeasurePreserving_snd))
          simpa only [convolution_def, ContinuousLinearMap.lsmul_apply] using
            h1.integral_prod_right'))
      ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ by
        rw [norm_smul, Real.norm_of_nonneg (exp_pos _).le, mul_comm]
        exact mul_le_mul_of_nonneg_right
          (norm_heatKernel_convolution_le ht (ae_of_all _ hu_bdd) x) (exp_pos _).le)
  rw [← integral_sub (hint_t x₁) (hint_t x₂)]
  set B := K_exp * D₁ * M * Real.exp κ * Real.exp (-κ * ‖x₁‖) * ‖x₁ - x₂‖
  have hint_B : IntegrableOn (fun t : ℝ ↦ B * (t ^ (-1 / 2 : ℝ) * Real.exp (-(lam ^ 2 / 2) * t)))
      (Ioi 0) volume :=
    (integrableOn_rpow_mul_exp_Ioi (a := -1 / 2) (c := lam ^ 2 / 2) (by norm_num)
      (by positivity)).const_mul B
  have hpt_t : ∀ t ∈ Ioi (0 : ℝ),
      ‖Real.exp (-lam ^ 2 * t) • (heatKernel t ⋆ u) x₁ -
        Real.exp (-lam ^ 2 * t) • (heatKernel t ⋆ u) x₂‖ ≤
      B * (t ^ (-1 / 2 : ℝ) * Real.exp (-(lam ^ 2 / 2) * t)) := fun t ht ↦ by
    have ht0 : 0 < t := ht
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (exp_pos _).le]
    let γ : ℝ → E := fun s ↦ x₂ + s • (x₁ - x₂)
    have hKsm : ContDiff ℝ ∞ (heatKernel t ⋆ u) :=
      contDiff_heatKernel_convolution ht0 (ae_of_all _ hu_bdd)
    have hbd_df : ∀ s ∈ Icc (0 : ℝ) 1,
        Real.exp (-lam ^ 2 * t) * ‖fderiv ℝ (heatKernel t ⋆ u) (γ s)‖ ≤
          K_exp * D₁ * M * Real.exp κ * Real.exp (-κ * ‖x₁‖) *
            (t ^ (-1 / 2 : ℝ) * Real.exp (-(lam ^ 2 / 2) * t)) := fun s hs ↦ by
      rw [← norm_iteratedFDeriv_one,
        iteratedFDeriv_heatKernel_convolution ht0 hu_m (ae_of_all _ hu_bdd) 1 (γ s)]
      have hγ1 : ‖x₁ - γ s‖ ≤ 1 := by
        rw [show x₁ - γ s = (1 - s) • (x₁ - x₂) by dsimp [γ]; module, norm_smul,
          Real.norm_of_nonneg (by linarith [hs.2])]
        exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith [hs.1])).trans h12
      calc Real.exp (-lam ^ 2 * t) * ‖∫ z : E,
              (iteratedFDeriv ℝ 1 (heatKernel t) z).smulRight (u (γ s - z))‖
          ≤ Real.exp (-lam ^ 2 * t) * ∫ z : E,
              ‖(iteratedFDeriv ℝ 1 (heatKernel t) z).smulRight (u (γ s - z))‖ :=
            mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (exp_pos _).le
        _ = ∫ z : E, Real.exp (-lam ^ 2 * t) *
              (‖iteratedFDeriv ℝ 1 (heatKernel t) z‖ * ‖u (γ s - z)‖) := by
            rw [← integral_const_mul]
            exact integral_congr_ae (ae_of_all _ fun z ↦ by
              dsimp only; rw [ContinuousMultilinearMap.norm_smulRight])
        _ ≤ ∫ z : E, K_exp * D₁ * M * Real.exp κ * Real.exp (-κ * ‖x₁‖) *
              (t ^ (-1 / 2 : ℝ) * Real.exp (-(lam ^ 2 / 2) * t)) * heatKernel (4 * t) z := by
            refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ by positivity)
              ((integrable_heatKernel (by positivity)).const_mul _) (ae_of_all _ fun z ↦ ?_)
            have htri : ‖x₁‖ ≤ 1 + ‖z‖ + ‖γ s - z‖ := by
              have h1 := norm_add_le (x₁ - γ s + z) (γ s - z)
              have h2 := norm_add_le (x₁ - γ s) z
              rw [show (x₁ - γ s + z) + (γ s - z) = x₁ by abel] at h1; linarith
            have hexp_u : Real.exp (-κ * ‖γ s - z‖) ≤
                Real.exp κ * Real.exp (-κ * ‖x₁‖) * Real.exp (κ * ‖z‖) := by
              rw [← Real.exp_add, ← Real.exp_add]; exact exp_le_exp.mpr (by nlinarith)
            have hD := hD₁ t ht0 z; rw [Nat.cast_one] at hD
            have habs : Real.exp (κ * ‖z‖) * Real.exp (-lam ^ 2 * t) * heatKernel (2 * t) z ≤
                K_exp * Real.exp (-(lam ^ 2 / 2) * t) * heatKernel (4 * t) z := by
              have h4 : 2 * κ ≤ lam / √2 := by
                have : (√2 : ℝ) ≤ 2 := by nlinarith [sq_sqrt zero_le_two, sqrt_nonneg 2]
                rw [le_div_iff₀ (sqrt_pos.mpr zero_lt_two)]; nlinarith
              have h := exp_mul_heatKernel_le (lam := lam / √2) (t := 2 * t) hκ h4 (by positivity) z
              rw [show -(lam / √2) ^ 2 * (2 * t) = -lam ^ 2 * t by
                  rw [div_pow, sq_sqrt zero_le_two]; ring,
                show -(lam / √2 / 2) ^ 2 * (2 * (2 * t)) = -(lam ^ 2 / 2) * t by
                  rw [div_pow, div_pow, sq_sqrt zero_le_two]; ring,
                show 2 * (2 * t) = 4 * t by ring] at h
              simpa [K_exp, mul_assoc] using h
            have hK2nn : 0 ≤ heatKernel (2 * t) z := (heatKernel_pos (by positivity) z).le
            calc Real.exp (-lam ^ 2 * t) * (‖iteratedFDeriv ℝ 1 (heatKernel t) z‖ * ‖u (γ s - z)‖)
                ≤ Real.exp (-lam ^ 2 * t) * ((D₁ * t ^ (-1 / 2 : ℝ) * heatKernel (2 * t) z) *
                    (M * (Real.exp κ * Real.exp (-κ * ‖x₁‖) * Real.exp (κ * ‖z‖)))) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul hD
                    ((hu_le _).trans (mul_le_mul_of_nonneg_left hexp_u hM))
                    (norm_nonneg _) (by positivity)) (exp_pos _).le
              _ = D₁ * M * Real.exp κ * Real.exp (-κ * ‖x₁‖) * t ^ (-1 / 2 : ℝ) *
                    (Real.exp (κ * ‖z‖) * Real.exp (-lam ^ 2 * t) * heatKernel (2 * t) z) := by ring
              _ ≤ D₁ * M * Real.exp κ * Real.exp (-κ * ‖x₁‖) * t ^ (-1 / 2 : ℝ) *
                    (K_exp * Real.exp (-(lam ^ 2 / 2) * t) * heatKernel (4 * t) z) := by gcongr
              _ = _ := by ring
        _ = _ := by rw [integral_const_mul, integral_heatKernel (by positivity), mul_one]
    have hftc : ∫ s in (0 : ℝ)..1, (fderiv ℝ (heatKernel t ⋆ u) (γ s)) (x₁ - x₂) =
        (heatKernel t ⋆ u) x₁ - (heatKernel t ⋆ u) x₂ := by
      simpa only [γ, Function.comp_apply, zero_smul, add_zero, one_smul, add_sub_cancel] using
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun s _ ↦ (hKsm.differentiable (by simp) (γ s)).hasFDerivAt.comp_hasDerivAt s
            (by simpa [γ] using ((hasDerivAt_id s).smul_const (x₁ - x₂)).const_add x₂))
          ((((hKsm.continuous_fderiv (by simp)).comp
            (continuous_const.add (continuous_id.smul continuous_const))).clm_apply
              continuous_const).intervalIntegrable 0 1)
    rw [← hftc, ← Real.norm_of_nonneg (exp_pos (-lam ^ 2 * t)).le, ← norm_smul,
      ← intervalIntegral.integral_smul]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C :=
        B * (t ^ (-1 / 2 : ℝ) * Real.exp (-(lam ^ 2 / 2) * t))) fun s hs ↦ ?_).trans (by simp)
    rw [uIoc_of_le zero_le_one] at hs; rw [norm_smul, Real.norm_of_nonneg (exp_pos _).le]
    calc Real.exp (-lam ^ 2 * t) * ‖(fderiv ℝ (heatKernel t ⋆ u) (γ s)) (x₁ - x₂)‖
        ≤ (Real.exp (-lam ^ 2 * t) * ‖fderiv ℝ (heatKernel t ⋆ u) (γ s)‖) * ‖x₁ - x₂‖ := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left ((fderiv ℝ (heatKernel t ⋆ u) (γ s)).le_opNorm _)
            (exp_pos _).le
      _ ≤ _ := by
          have := mul_le_mul_of_nonneg_right (hbd_df s ⟨hs.1.le, hs.2⟩) (norm_nonneg (x₁ - x₂))
          dsimp only [B]; linarith
  calc ‖∫ t in Ioi (0 : ℝ), Real.exp (-lam ^ 2 * t) • (heatKernel t ⋆ u) x₁ -
          Real.exp (-lam ^ 2 * t) • (heatKernel t ⋆ u) x₂‖
      ≤ ∫ t in Ioi (0 : ℝ), B * (t ^ (-1 / 2 : ℝ) * Real.exp (-(lam ^ 2 / 2) * t)) :=
        norm_integral_le_of_norm_le hint_B ((ae_restrict_mem measurableSet_Ioi).mono hpt_t)
    _ = B * ((lam ^ 2 / 2) ^ (-((-1 / 2 : ℝ) + 1)) * I_12) := by
        rw [integral_const_mul, integral_rpow_mul_exp_Ioi_eq (by positivity : 0 < lam ^ 2 / 2)]
    _ ≤ 2 * K_exp * D₁ * (I_12 + 1) * M * Real.exp κ * lam⁻¹ * Real.exp (-κ * ‖x₁‖) *
          ‖x₁ - x₂‖ := by
        have hpow : (lam ^ 2 / 2) ^ (-((-1 / 2 : ℝ) + 1)) ≤ 2 * lam⁻¹ := by
          rw [show -((-1 / 2 : ℝ) + 1) = -(1 / 2) by norm_num, div_eq_mul_inv,
            mul_rpow (sq_nonneg lam) (by positivity), ← rpow_natCast lam 2, ← rpow_mul hlam.le,
            show ((2 : ℕ) : ℝ) * (-(1 / 2)) = -1 by norm_num, rpow_neg_one, inv_rpow zero_le_two,
            rpow_neg zero_le_two, inv_inv]
          have h2 : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 2 :=
            (rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)).trans_eq (rpow_one 2)
          nlinarith [inv_pos.mpr hlam]
        calc B * ((lam ^ 2 / 2) ^ (-((-1 / 2 : ℝ) + 1)) * I_12)
            ≤ B * (2 * lam⁻¹ * (I_12 + 1)) := by gcongr; linarith
          _ = _ := by dsimp [B]; ring

/-- **Kato (1957) global Lipschitz regularity with exponential decay**: every exponentially decaying
weak eigenfunction `ψ` of `H = -Δ + V` admits a continuous representative `ψ'` (`ψ =ᵐ ψ'`) with the
same exponential decay rate `κ`, satisfying the pointwise Yukawa resolvent identity everywhere,
globally Lipschitz, and obeying the exponentially decaying local Lipschitz and gradient bounds
`‖ψ' x - ψ' y‖ ≤ C e^{-κ ‖x‖} ‖x - y‖` (`‖x - y‖ ≤ 1`) and `‖fderiv ℝ ψ' x‖ ≤ C e^{-κ ‖x‖}`. -/
theorem IsWeakCoulombEigenfunction.exists_lipschitz_expDecay {N M : ℕ}
    {R : Fin M → EuclideanSpace ℝ (Fin 3)} {Z : Fin M → ℝ} {E κ : ℝ}
    {ψ : Config N → ℂ} (hψ : IsWeakCoulombEigenfunction R Z E ψ)
    (hκ : 0 < κ) (hdec : HasExpDecay κ ψ) :
    ∃ (ψ' : Config N → ℂ) (C : ℝ), 0 < C ∧
      ψ =ᵐ[volume] ψ' ∧ Continuous ψ' ∧ HasExpDecay κ ψ' ∧
      (∀ lam : ℝ, 0 < lam → ∀ x : Config N,
        ψ' x = yukawaConv lam
          (fun y ↦ ((lam ^ 2 + E - coulombPotential R Z y : ℝ) : ℂ) * ψ' y) x) ∧
      (∀ x y : Config N, ‖x - y‖ ≤ 1 →
        ‖ψ' x - ψ' y‖ ≤ C * Real.exp (-κ * ‖x‖) * ‖x - y‖) ∧
      (∃ K : ℝ≥0, LipschitzWith K ψ') ∧
      (∀ x : Config N, ‖fderiv ℝ ψ' x‖ ≤ C * Real.exp (-κ * ‖x‖)) := by
  have : (volume : Measure (Config N)).IsNegInvariant := isNegInvariant_volume_config N
  set V := coulombPotential (N := N) R Z
  set lam : ℝ := 4 * κ + 1
  have hlam : 0 < lam := by positivity
  have h4κ : 4 * κ ≤ lam := by dsimp [lam]; linarith
  have h2κ : 2 * κ ≤ lam := by dsimp [lam]; linarith
  have hWnn : 0 ≤ coulombWeight N Z := coulombWeight_nonneg N Z
  set ψ' : Config N → ℂ := fun x ↦ yukawaConv lam (fun y ↦ ((lam ^ 2 + E - V y : ℝ) : ℂ) * ψ y) x
  have hae : ψ =ᵐ[volume] ψ' := hψ.ae_eq_yukawaConv hκ hdec hlam
  obtain ⟨M₀, hM₀_le⟩ := (hasExpDecay_def κ ψ).mp hdec
  have hM₀ : 0 ≤ M₀ := (norm_nonneg _).trans (by simpa using hM₀_le 0)
  -- Step 1: `HasExpDecay κ ψ'` and pointwise resolvent identity at `lam`.
  have hdec_t : ∃ M₁ ≥ 0, ∀ x : Config N, ‖ψ' x‖ ≤ M₁ * Real.exp (-κ * ‖x‖) := by
    have hI1 := integrable_exp_mul_yukawaKernel (E := Config N) hκ.le hlam h2κ
    set d : ℝ := (Module.finrank ℝ (Config N) : ℝ)
    set M₁ : ℝ := M₀ * (|lam ^ 2 + E| * (2 * (2 : ℝ) ^ (d / 2) * (lam ^ 2)⁻¹) +
      (2 : ℝ) ^ (d / 2) * coulombWeight N Z * lam⁻¹)
    refine ⟨M₁, by positivity, fun x ↦ ?_⟩
    obtain ⟨hI2, hI2_le⟩ :=
      integral_yukawaKernel_mul_abs_coulombPotential_exp_le R Z hκ.le hlam h2κ x
    have hI1_x := hI1.comp_sub_left x
    have hI1_val : (∫ y : Config N, Real.exp (κ * ‖x - y‖) * yukawaKernel lam (x - y)) ≤
        2 * (2 : ℝ) ^ (d / 2) * (lam ^ 2)⁻¹ := by
      rw [integral_sub_left_eq_self (fun z : Config N ↦ Real.exp (κ * ‖z‖) * yukawaKernel lam z)]
      by_cases hN : Nontrivial (Config N)
      · have hne0 : ∀ᵐ z : Config N ∂volume, z ≠ 0 := by rw [ae_iff]; simp
        refine (integral_mono_ae hI1
          ((integrable_yukawaKernel (E := Config N) (half_pos hlam)).const_mul
            ((2 : ℝ) ^ (d / 2) / 2))
          (hne0.mono fun z hz ↦ exp_mul_yukawaKernel_le hκ.le hlam h2κ hz)).trans_eq ?_
        rw [integral_const_mul, integral_yukawaKernel (half_pos hlam)]; field_simp [hlam.ne']
      · rw [not_nontrivial_iff_subsingleton] at hN
        rw [show (fun z : Config N ↦ Real.exp (κ * ‖z‖) * yukawaKernel lam z) = yukawaKernel lam
            from funext fun z ↦ by rw [Subsingleton.elim z 0]; simp, integral_yukawaKernel hlam]
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (d / 2) := Real.one_le_rpow one_le_two (by positivity)
        nlinarith [inv_pos.mpr (sq_pos_of_pos hlam)]
    rw [show ψ' x = ∫ y : Config N, yukawaKernel lam (x - y) •
        (((lam ^ 2 + E - V y : ℝ) : ℂ) * ψ y) from yukawaConv_def _ _ _]
    refine (norm_integral_le_of_norm_le (((hI1_x.const_mul |lam ^ 2 + E|).add hI2).const_mul
        (M₀ * Real.exp (-κ * ‖x‖))) (ae_of_all _ fun y ↦ ?_)).trans ?_
    · rw [norm_smul, Real.norm_of_nonneg (yukawaKernel_nonneg lam _), norm_mul, Complex.norm_real,
        Real.norm_eq_abs]
      calc yukawaKernel lam (x - y) * (|lam ^ 2 + E - V y| * ‖ψ y‖)
          ≤ yukawaKernel lam (x - y) * ((|lam ^ 2 + E| + |V y|) *
              (M₀ * (Real.exp (-κ * ‖x‖) * Real.exp (κ * ‖x - y‖)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul (abs_sub _ _)
              ((hM₀_le y).trans (mul_le_mul_of_nonneg_left (exp_neg_mul_norm_le_tri hκ.le x y) hM₀))
              (norm_nonneg _) (by positivity)) (yukawaKernel_nonneg lam _)
        _ = M₀ * Real.exp (-κ * ‖x‖) *
              (|lam ^ 2 + E| * (Real.exp (κ * ‖x - y‖) * yukawaKernel lam (x - y)) +
                Real.exp (κ * ‖x - y‖) * yukawaKernel lam (x - y) * |coulombPotential R Z y|) := by
            dsimp only [V]; ring
    · rw [integral_const_mul]
      have hadd_eq : (∫ a : Config N,
          ((fun x_1 ↦ |lam ^ 2 + E| * (Real.exp (κ * ‖x - x_1‖) * yukawaKernel lam (x - x_1))) +
            fun y ↦ Real.exp (κ * ‖x - y‖) * yukawaKernel lam (x - y) *
              |coulombPotential R Z y|) a) =
          |lam ^ 2 + E| * (∫ y : Config N, Real.exp (κ * ‖x - y‖) * yukawaKernel lam (x - y)) +
            ∫ y : Config N, Real.exp (κ * ‖x - y‖) * yukawaKernel lam (x - y) *
              |coulombPotential R Z y| := by
        simpa only [Pi.add_apply, integral_const_mul] using
          integral_add (hI1_x.const_mul |lam ^ 2 + E|) hI2
      rw [hadd_eq]
      calc _ ≤ M₀ * Real.exp (-κ * ‖x‖) *
              (|lam ^ 2 + E| * (2 * (2 : ℝ) ^ (d / 2) * (lam ^ 2)⁻¹) +
                (2 : ℝ) ^ (d / 2) * coulombWeight N Z * lam⁻¹) := by gcongr
        _ = M₁ * Real.exp (-κ * ‖x‖) := by dsimp [M₁]; ring
  obtain ⟨M₁, hM₁, hψ'_dec⟩ := hdec_t
  have hψ'_meas : AEStronglyMeasurable ψ' volume := hψ.memLp.aestronglyMeasurable.congr hae
  have hψ'_bdd : ∀ y, ‖ψ' y‖ ≤ M₁ := fun y ↦
    (hψ'_dec y).trans
      (mul_le_of_le_one_right hM₁ (exp_le_one_iff.mpr (by nlinarith [norm_nonneg y])))
  have hres_lam : ∀ x : Config N,
      ψ' x = yukawaConv lam (fun y ↦ ((lam ^ 2 + E - V y : ℝ) : ℂ) * ψ' y) x := fun x ↦ by
    dsimp only [ψ']; rw [yukawaConv_def, yukawaConv_def]
    exact integral_congr_ae (hae.mono fun y hy ↦ by dsimp only; rw [hy])
  have hVint : ∀ {lam' : ℝ}, 0 < lam' → ∀ x : Config N,
      Integrable (fun y : Config N ↦ yukawaKernel lam' (x - y) • ((V y : ℂ) * ψ' y)) volume :=
    fun {lam'} hlam' x ↦
      ((integral_yukawaKernel_mul_abs_coulombPotential_le R Z hlam' x).1.mul_const M₁).mono'
        (((integrable_yukawaKernel (E := Config N)
            hlam').aestronglyMeasurable.comp_quasiMeasurePreserving
          (quasiMeasurePreserving_sub_left_of_right_invariant volume x)).smul
          ((Complex.continuous_ofReal.measurable.comp
            (measurable_coulombPotential R Z)).aestronglyMeasurable.mul hψ'_meas))
        (ae_of_all _ fun y ↦ by
          rw [norm_smul, Real.norm_of_nonneg (yukawaKernel_nonneg lam' _), norm_mul,
            Complex.norm_real, Real.norm_eq_abs, ← mul_assoc]
          exact mul_le_mul_of_nonneg_left (hψ'_bdd y)
            (mul_nonneg (yukawaKernel_nonneg lam' _) (abs_nonneg _)))
  have hsplit : ∀ {lam' : ℝ}, 0 < lam' → ∀ x : Config N,
      yukawaConv lam' (fun y ↦ ((lam' ^ 2 + E - V y : ℝ) : ℂ) * ψ' y) x =
        ((lam' ^ 2 + E : ℝ) : ℂ) * yukawaConv lam' ψ' x -
          ∫ y : Config N, yukawaKernel lam' (x - y) • ((V y : ℂ) * ψ' y) := fun {lam'} hlam' x ↦ by
    have h1 : Integrable (fun y : Config N ↦
        ((lam' ^ 2 + E : ℝ) : ℂ) * (yukawaKernel lam' (x - y) • ψ' y)) volume :=
      (((integrable_yukawaKernel (E := Config N) hlam').comp_sub_left x).mul_const
        (|lam' ^ 2 + E| * M₁)).mono'
        ((((integrable_yukawaKernel (E := Config N)
            hlam').aestronglyMeasurable.comp_quasiMeasurePreserving
          (quasiMeasurePreserving_sub_left_of_right_invariant volume x)).smul hψ'_meas).const_mul _)
        (ae_of_all _ fun y ↦ by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_smul,
            Real.norm_of_nonneg (yukawaKernel_nonneg lam' _)]
          calc |lam' ^ 2 + E| * (yukawaKernel lam' (x - y) * ‖ψ' y‖)
              ≤ |lam' ^ 2 + E| * (yukawaKernel lam' (x - y) * M₁) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hψ'_bdd y)
                  (yukawaKernel_nonneg lam' _)) (abs_nonneg _)
            _ = _ := by ring)
    rw [yukawaConv_def, yukawaConv_def, ← integral_const_mul, ← integral_sub h1 (hVint hlam' x)]
    exact integral_congr_ae (ae_of_all _ fun y ↦ by simp only [Complex.real_smul]; push_cast; ring)
  -- Step 2: Exponentially weighted `1/2`-Hölder bound for `ψ'`.
  obtain ⟨C_lin, _, hC_lin⟩ := exists_norm_yukawaConv_sub_le_exp (E := Config N)
  obtain ⟨C_0, hC_0p, hC_0⟩ :=
    exists_integral_exp_abs_yukawaKernel_sub_rpow_mul_weight_le (E := Config N)
      (α := 0) le_rfl (by norm_num)
  obtain ⟨C_12, hC_12p, hC_12⟩ :=
    exists_integral_exp_abs_yukawaKernel_sub_rpow_mul_weight_le (E := Config N)
      (α := 1 / 2) (by norm_num) le_rfl
  set W_up : ℝ := (N : ℝ) * (∑ l : Fin M, |Z l|) + (N : ℝ) ^ 2
  have hW_up : 0 ≤ W_up :=
    add_nonneg (mul_nonneg (Nat.cast_nonneg N) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
      (sq_nonneg _)
  have hV_holder : ∀ {lam' κ' : ℝ}, 0 < lam' → 0 ≤ κ' → 4 * κ' ≤ lam' →
      (∀ y, ‖ψ' y‖ ≤ M₁ * Real.exp (-κ' * ‖y‖)) → ∀ x₁ x₂ : Config N,
      ‖(∫ y : Config N, yukawaKernel lam' (x₁ - y) • ((V y : ℂ) * ψ' y)) -
        (∫ y : Config N, yukawaKernel lam' (x₂ - y) • ((V y : ℂ) * ψ' y))‖ ≤
        M₁ * (C_0 * W_up * Real.exp (κ' * ‖x₁ - x₂‖) * lam' ^ (-1 / 2 : ℝ)) *
          Real.exp (-κ' * ‖x₁‖) * ‖x₁ - x₂‖ ^ (1 / 2 : ℝ) :=
    fun {lam' κ'} hlam' hκ' h4κ' hdec' x₁ x₂ ↦ by
      rw [← integral_sub (hVint hlam' x₁) (hVint hlam' x₂)]; simp_rw [← sub_smul]
      obtain ⟨h0_int, h0_le⟩ := hC_0 (measurable_coulombUpper R Z) (coulombUpper_nonneg R Z) hW_up
        (fun t ht z ↦ integral_heatKernel_config_coulombUpper_le R Z ht z) hlam' hκ' h4κ' x₁ x₂
      refine (norm_integral_le_of_norm_le (h0_int.const_mul (M₁ * Real.exp (-κ' * ‖x₁‖)))
        (ae_of_all _ fun y ↦ ?_)).trans ?_
      · rw [norm_smul, Real.norm_eq_abs, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          rpow_zero, mul_one]
        calc |yukawaKernel lam' (x₁ - y) - yukawaKernel lam' (x₂ - y)| * (|V y| * ‖ψ' y‖)
            ≤ |yukawaKernel lam' (x₁ - y) - yukawaKernel lam' (x₂ - y)| *
                (coulombUpper R Z y * (M₁ * (Real.exp (-κ' * ‖x₁‖) * Real.exp (κ' * ‖x₁ - y‖)))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul (abs_coulombPotential_le_upper R Z y)
                ((hdec' y).trans (mul_le_mul_of_nonneg_left (exp_neg_mul_norm_le_tri hκ' x₁ y) hM₁))
                (norm_nonneg _) (coulombUpper_nonneg R Z y)) (abs_nonneg _)
          _ = _ := by ring
      · rw [integral_const_mul]; rw [zero_add] at h0_le
        calc M₁ * Real.exp (-κ' * ‖x₁‖) * _
            ≤ M₁ * Real.exp (-κ' * ‖x₁‖) *
                (C_0 * W_up * Real.exp (κ' * ‖x₁ - x₂‖) *
                  lam' ^ (-1 / 2 : ℝ) * ‖x₁ - x₂‖ ^ (1 / 2 : ℝ)) := by gcongr
          _ = _ := by ring
  set C_H0 : ℝ := |lam ^ 2 + E| * C_lin * M₁ * Real.exp κ * lam⁻¹ +
    M₁ * (C_0 * W_up * Real.exp κ * lam ^ (-1 / 2 : ℝ))
  have hHolder_local : ∀ x₁ x₂ : Config N, ‖x₁ - x₂‖ ≤ 1 →
      ‖ψ' x₁ - ψ' x₂‖ ≤ C_H0 * Real.exp (-κ * ‖x₁‖) * ‖x₁ - x₂‖ ^ (1 / 2 : ℝ) := fun x₁ x₂ h12 ↦ by
    rw [hres_lam x₁, hres_lam x₂, hsplit hlam x₁, hsplit hlam x₂,
      show ∀ a b c d : ℂ, (a - b) - (c - d) = (a - c) - (b - d) from fun _ _ _ _ ↦ by ring,
      ← mul_sub]
    have hT1 : ‖((lam ^ 2 + E : ℝ) : ℂ) * (yukawaConv lam ψ' x₁ - yukawaConv lam ψ' x₂)‖ ≤
        |lam ^ 2 + E| * C_lin * M₁ * Real.exp κ * lam⁻¹ * Real.exp (-κ * ‖x₁‖) *
          ‖x₁ - x₂‖ ^ (1 / 2 : ℝ) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have h1 := hC_lin hlam hκ.le h4κ hM₁ hψ'_meas hψ'_dec x₁ x₂ h12
      have hsqrt : ‖x₁ - x₂‖ ≤ ‖x₁ - x₂‖ ^ (1 / 2 : ℝ) := by
        conv_lhs => rw [← rpow_one ‖x₁ - x₂‖]
        rcases eq_or_lt_of_le (norm_nonneg (x₁ - x₂)) with h0 | hp
        · simp [← h0]
        · exact rpow_le_rpow_of_exponent_ge hp h12 (by norm_num)
      calc _ ≤ |lam ^ 2 + E| * (C_lin * M₁ * Real.exp κ * lam⁻¹ * Real.exp (-κ * ‖x₁‖) *
              ‖x₁ - x₂‖) := by gcongr
        _ ≤ |lam ^ 2 + E| * (C_lin * M₁ * Real.exp κ * lam⁻¹ * Real.exp (-κ * ‖x₁‖) *
              ‖x₁ - x₂‖ ^ (1 / 2 : ℝ)) := by gcongr
        _ = _ := by ring
    have hT2 : ‖(∫ y : Config N, yukawaKernel lam (x₁ - y) • ((V y : ℂ) * ψ' y)) -
          (∫ y : Config N, yukawaKernel lam (x₂ - y) • ((V y : ℂ) * ψ' y))‖ ≤
        M₁ * (C_0 * W_up * Real.exp κ * lam ^ (-1 / 2 : ℝ)) *
          Real.exp (-κ * ‖x₁‖) * ‖x₁ - x₂‖ ^ (1 / 2 : ℝ) := by
      have hex12 : Real.exp (κ * ‖x₁ - x₂‖) ≤ Real.exp κ := exp_le_exp.mpr (by nlinarith)
      have : 0 ≤ C_0 * W_up := by positivity
      exact (hV_holder hlam hκ.le h4κ hψ'_dec x₁ x₂).trans (by gcongr)
    exact (norm_sub_le _ _).trans ((add_le_add hT1 hT2).trans_eq (by dsimp only [C_H0]; ring))
  set C_H : ℝ := max C_H0 (2 * M₁)
  have hHolder_global : ∀ x₁ y : Config N,
      ‖ψ' y - ψ' x₁‖ ≤ C_H * Real.exp (-κ * ‖x₁‖) * Real.exp (κ * ‖x₁ - y‖) *
        ‖y - x₁‖ ^ (1 / 2 : ℝ) := fun x₁ y ↦ by
    by_cases hle : ‖x₁ - y‖ ≤ 1
    · rw [norm_sub_rev (ψ' y) (ψ' x₁), norm_sub_rev y x₁]
      calc ‖ψ' x₁ - ψ' y‖ ≤ C_H0 * Real.exp (-κ * ‖x₁‖) * ‖x₁ - y‖ ^ (1 / 2 : ℝ) :=
            hHolder_local x₁ y hle
        _ ≤ C_H * Real.exp (-κ * ‖x₁‖) * 1 * ‖x₁ - y‖ ^ (1 / 2 : ℝ) := by
            rw [mul_one]; gcongr; exact le_max_left _ _
        _ ≤ C_H * Real.exp (-κ * ‖x₁‖) * Real.exp (κ * ‖x₁ - y‖) * ‖x₁ - y‖ ^ (1 / 2 : ℝ) := by
            gcongr; exact one_le_exp (by positivity)
    · push Not at hle
      have h1_le : (1 : ℝ) ≤ ‖y - x₁‖ ^ (1 / 2 : ℝ) := by
        rw [norm_sub_rev y x₁]; exact Real.one_le_rpow hle.le (by norm_num)
      have hx1 : ‖ψ' x₁‖ ≤ M₁ * (Real.exp (-κ * ‖x₁‖) * Real.exp (κ * ‖x₁ - y‖)) :=
        (hψ'_dec x₁).trans (by
          rw [← mul_assoc]
          exact le_mul_of_one_le_right (by positivity) (one_le_exp (by positivity)))
      calc ‖ψ' y - ψ' x₁‖ ≤ ‖ψ' y‖ + ‖ψ' x₁‖ := norm_sub_le _ _
        _ ≤ M₁ * (Real.exp (-κ * ‖x₁‖) * Real.exp (κ * ‖x₁ - y‖)) +
              M₁ * (Real.exp (-κ * ‖x₁‖) * Real.exp (κ * ‖x₁ - y‖)) :=
            add_le_add ((hψ'_dec y).trans
              (mul_le_mul_of_nonneg_left (exp_neg_mul_norm_le_tri hκ.le x₁ y) hM₁)) hx1
        _ = 2 * M₁ * Real.exp (-κ * ‖x₁‖) * Real.exp (κ * ‖x₁ - y‖) * 1 := by ring
        _ ≤ C_H * Real.exp (-κ * ‖x₁‖) * Real.exp (κ * ‖x₁ - y‖) * ‖y - x₁‖ ^ (1 / 2 : ℝ) := by
            gcongr; exact le_max_right _ _
  -- Step 3: Frozen-coefficient split -> local exponentially decaying Lipschitz bound.
  set C_lip : ℝ := |lam ^ 2 + E| * C_lin * M₁ * Real.exp κ * lam⁻¹ +
    (1 / 2 : ℝ) * coulombWeight N Z * M₁ +
    C_H * (C_12 * W_up * Real.exp κ * lam ^ (-1 / 2 : ℝ)) + 1
  have hC_lip_pos : 0 < C_lip := by
    have : 0 ≤ C_H := (by positivity : 0 ≤ 2 * M₁).trans (le_max_right _ _)
    dsimp [C_lip]; positivity
  have hLip_local : ∀ x₁ x₂ : Config N, ‖x₁ - x₂‖ ≤ 1 →
      ‖ψ' x₁ - ψ' x₂‖ ≤ C_lip * Real.exp (-κ * ‖x₁‖) * ‖x₁ - x₂‖ := fun x₁ x₂ h12 ↦ by
    rw [hres_lam x₁, hres_lam x₂, hsplit hlam x₁, hsplit hlam x₂]
    have hVreal_int : ∀ x, Integrable (fun y : Config N ↦ yukawaKernel lam (x - y) * V y) volume :=
      fun x ↦ (integral_yukawaKernel_mul_abs_coulombPotential_le R Z hlam x).1.mono'
        (((integrable_yukawaKernel (E := Config N)
            hlam).aestronglyMeasurable.comp_quasiMeasurePreserving
          (quasiMeasurePreserving_sub_left_of_right_invariant volume x)).mul
          (measurable_coulombPotential R Z).aestronglyMeasurable)
        (ae_of_all _ fun y ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (yukawaKernel_nonneg lam _)])
    have hVconst_int : ∀ x, Integrable (fun y : Config N ↦
        yukawaKernel lam (x - y) • ((V y : ℂ) * ψ' x₁)) volume := fun x ↦
      ((Complex.ofRealCLM.integrable_comp (hVreal_int x)).const_mul (ψ' x₁)).congr
        (ae_of_all _ fun y ↦ by
          simp only [Complex.ofRealCLM_apply, Complex.real_smul]; push_cast; ring)
    have hfreeze : (∫ y : Config N, yukawaKernel lam (x₁ - y) • ((V y : ℂ) * ψ' y)) -
        (∫ y : Config N, yukawaKernel lam (x₂ - y) • ((V y : ℂ) * ψ' y)) =
        ψ' x₁ * (((∫ y : Config N, yukawaKernel lam (x₁ - y) * V y) -
          (∫ y : Config N, yukawaKernel lam (x₂ - y) * V y) : ℝ) : ℂ) +
        ∫ y : Config N, (yukawaKernel lam (x₁ - y) - yukawaKernel lam (x₂ - y)) •
          ((V y : ℂ) * (ψ' y - ψ' x₁)) := by
      have hce : ∀ x, ψ' x₁ * ((∫ y : Config N, yukawaKernel lam (x - y) * V y : ℝ) : ℂ) =
          ∫ y : Config N, yukawaKernel lam (x - y) • ((V y : ℂ) * ψ' x₁) := fun x ↦ by
        change ψ' x₁ * Complex.ofRealCLM (∫ y, yukawaKernel lam (x - y) * V y) = _
        rw [← Complex.ofRealCLM.integral_comp_comm (hVreal_int x), ← integral_const_mul]
        exact integral_congr_ae (ae_of_all _ fun y ↦ by
          simp only [Complex.ofRealCLM_apply, Complex.real_smul]; push_cast; ring)
      have hdiff_int : Integrable (fun y : Config N ↦
          (yukawaKernel lam (x₁ - y) - yukawaKernel lam (x₂ - y)) •
            ((V y : ℂ) * (ψ' y - ψ' x₁))) volume :=
        (((hVint hlam x₁).sub (hVint hlam x₂)).sub ((hVconst_int x₁).sub (hVconst_int x₂))).congr
          (ae_of_all _ fun y ↦ by simp only [Pi.sub_apply, Complex.real_smul]; push_cast; ring)
      rw [Complex.ofReal_sub, mul_sub, hce x₁, hce x₂,
        ← integral_sub (hVint hlam x₁) (hVint hlam x₂),
        ← integral_sub (hVconst_int x₁) (hVconst_int x₂),
        ← integral_add (f := fun a ↦ yukawaKernel lam (x₁ - a) • ((V a : ℂ) * ψ' x₁) -
          yukawaKernel lam (x₂ - a) • ((V a : ℂ) * ψ' x₁))
          ((hVconst_int x₁).sub (hVconst_int x₂)) hdiff_int]
      exact integral_congr_ae (ae_of_all _ fun y ↦ by
        simp only [Complex.real_smul]; push_cast; ring)
    rw [show (((lam ^ 2 + E : ℝ) : ℂ) * yukawaConv lam ψ' x₁ -
          ∫ y : Config N, yukawaKernel lam (x₁ - y) • ((V y : ℂ) * ψ' y)) -
        (((lam ^ 2 + E : ℝ) : ℂ) * yukawaConv lam ψ' x₂ -
          ∫ y : Config N, yukawaKernel lam (x₂ - y) • ((V y : ℂ) * ψ' y)) =
        ((lam ^ 2 + E : ℝ) : ℂ) * (yukawaConv lam ψ' x₁ - yukawaConv lam ψ' x₂) -
        ψ' x₁ * (((∫ y : Config N, yukawaKernel lam (x₁ - y) * V y) -
          (∫ y : Config N, yukawaKernel lam (x₂ - y) * V y) : ℝ) : ℂ) -
        ∫ y : Config N, (yukawaKernel lam (x₁ - y) - yukawaKernel lam (x₂ - y)) •
          ((V y : ℂ) * (ψ' y - ψ' x₁)) by linear_combination -hfreeze]
    have hT1 : ‖((lam ^ 2 + E : ℝ) : ℂ) * (yukawaConv lam ψ' x₁ - yukawaConv lam ψ' x₂)‖ ≤
        |lam ^ 2 + E| * C_lin * M₁ * Real.exp κ * lam⁻¹ * Real.exp (-κ * ‖x₁‖) * ‖x₁ - x₂‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc _ ≤ |lam ^ 2 + E| * (C_lin * M₁ * Real.exp κ * lam⁻¹ * Real.exp (-κ * ‖x₁‖) *
              ‖x₁ - x₂‖) := mul_le_mul_of_nonneg_left
            (hC_lin hlam hκ.le h4κ hM₁ hψ'_meas hψ'_dec x₁ x₂ h12) (abs_nonneg _)
        _ = _ := by ring
    have hT2 : ‖ψ' x₁ * (((∫ y : Config N, yukawaKernel lam (x₁ - y) * V y) -
          (∫ y : Config N, yukawaKernel lam (x₂ - y) * V y) : ℝ) : ℂ)‖ ≤
        (1 / 2 : ℝ) * coulombWeight N Z * M₁ * Real.exp (-κ * ‖x₁‖) * ‖x₁ - x₂‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc _ ≤ (M₁ * Real.exp (-κ * ‖x₁‖)) * ((1 / 2 : ℝ) * coulombWeight N Z * ‖x₁ - x₂‖) :=
            mul_le_mul (hψ'_dec x₁)
              (abs_integral_yukawaKernel_mul_coulombPotential_sub_le R Z hlam x₁ x₂)
              (abs_nonneg _) (by positivity)
        _ = _ := by ring
    obtain ⟨h12_int, h12_le⟩ := hC_12 (measurable_coulombUpper R Z) (coulombUpper_nonneg R Z) hW_up
      (fun t ht z ↦ integral_heatKernel_config_coulombUpper_le R Z ht z) hlam hκ.le h4κ x₁ x₂
    have hT3 : ‖∫ y : Config N, (yukawaKernel lam (x₁ - y) - yukawaKernel lam (x₂ - y)) •
          ((V y : ℂ) * (ψ' y - ψ' x₁))‖ ≤
        C_H * (C_12 * W_up * Real.exp κ * lam ^ (-1 / 2 : ℝ)) *
          Real.exp (-κ * ‖x₁‖) * ‖x₁ - x₂‖ := by
      have hCH_nn : 0 ≤ C_H := (by positivity : 0 ≤ 2 * M₁).trans (le_max_right _ _)
      refine (norm_integral_le_of_norm_le (h12_int.const_mul (C_H * Real.exp (-κ * ‖x₁‖)))
        (ae_of_all _ fun y ↦ ?_)).trans ?_
      · rw [norm_smul, Real.norm_eq_abs, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        calc _ ≤ |yukawaKernel lam (x₁ - y) - yukawaKernel lam (x₂ - y)| *
                (coulombUpper R Z y * (C_H * Real.exp (-κ * ‖x₁‖) * Real.exp (κ * ‖x₁ - y‖) *
                  ‖y - x₁‖ ^ (1 / 2 : ℝ))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul (abs_coulombPotential_le_upper R Z y)
                (hHolder_global x₁ y) (norm_nonneg _) (coulombUpper_nonneg R Z y)) (abs_nonneg _)
          _ = _ := by ring
      · rw [integral_const_mul]; rw [show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, rpow_one] at h12_le
        have hex12 : Real.exp (κ * ‖x₁ - x₂‖) ≤ Real.exp κ := exp_le_exp.mpr (by nlinarith)
        have : 0 ≤ C_12 * W_up := by positivity
        calc C_H * Real.exp (-κ * ‖x₁‖) * _
            ≤ C_H * Real.exp (-κ * ‖x₁‖) * (C_12 * W_up * Real.exp (κ * ‖x₁ - x₂‖) *
                lam ^ (-1 / 2 : ℝ) * ‖x₁ - x₂‖) := by gcongr
          _ ≤ C_H * Real.exp (-κ * ‖x₁‖) * (C_12 * W_up * Real.exp κ *
                lam ^ (-1 / 2 : ℝ) * ‖x₁ - x₂‖) := by gcongr
          _ = _ := by ring
    have h1_nn : 0 ≤ Real.exp (-κ * ‖x₁‖) * ‖x₁ - x₂‖ := by positivity
    refine (norm_sub_le _ _).trans ((add_le_add (norm_sub_le _ _) le_rfl).trans ?_)
    have hdiff : C_lip * Real.exp (-κ * ‖x₁‖) * ‖x₁ - x₂‖ -
        (|lam ^ 2 + E| * C_lin * M₁ * Real.exp κ * lam⁻¹ * Real.exp (-κ * ‖x₁‖) * ‖x₁ - x₂‖ +
        (1 / 2 : ℝ) * coulombWeight N Z * M₁ * Real.exp (-κ * ‖x₁‖) * ‖x₁ - x₂‖ +
        C_H * (C_12 * W_up * Real.exp κ * lam ^ (-1 / 2 : ℝ)) *
          Real.exp (-κ * ‖x₁‖) * ‖x₁ - x₂‖) = Real.exp (-κ * ‖x₁‖) * ‖x₁ - x₂‖ := by
      dsimp only [C_lip]; ring
    linarith
  -- Step 4: Global `LipschitzWith`, continuity, pointwise resolvent for all `lam' > 0`, & fderiv.
  set K_lip : ℝ≥0 := ⟨max C_lip (2 * M₁), by positivity⟩
  have hLip_global : LipschitzWith K_lip ψ' := by
    refine LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_
    rw [dist_eq_norm, dist_eq_norm, show (K_lip : ℝ) = max C_lip (2 * M₁) from rfl]
    by_cases h12 : ‖x₁ - x₂‖ ≤ 1
    · calc ‖ψ' x₁ - ψ' x₂‖ ≤ C_lip * Real.exp (-κ * ‖x₁‖) * ‖x₁ - x₂‖ := hLip_local x₁ x₂ h12
        _ ≤ C_lip * 1 * ‖x₁ - x₂‖ := by
            gcongr; exact exp_le_one_iff.mpr (by nlinarith [norm_nonneg x₁])
        _ ≤ max C_lip (2 * M₁) * ‖x₁ - x₂‖ := by rw [mul_one]; gcongr; exact le_max_left _ _
    · push Not at h12
      calc ‖ψ' x₁ - ψ' x₂‖ ≤ ‖ψ' x₁‖ + ‖ψ' x₂‖ := norm_sub_le _ _
        _ ≤ M₁ + M₁ := add_le_add (hψ'_bdd x₁) (hψ'_bdd x₂)
        _ = 2 * M₁ * 1 := by ring
        _ ≤ max C_lip (2 * M₁) * ‖x₁ - x₂‖ :=
            mul_le_mul (le_max_right _ _) h12.le zero_le_one (by positivity)
  have hcont : Continuous ψ' := hLip_global.continuous
  have hres_all : ∀ lam' : ℝ, 0 < lam' → ∀ x : Config N,
      ψ' x = yukawaConv lam' (fun y ↦ ((lam' ^ 2 + E - V y : ℝ) : ℂ) * ψ' y) x :=
    fun lam' hlam' ↦ by
      have hae' : ψ' =ᵐ[volume] yukawaConv lam' (fun y ↦ ((lam' ^ 2 + E - V y : ℝ) : ℂ) * ψ' y) :=
        (hae.symm.trans (hψ.ae_eq_yukawaConv hκ hdec hlam')).trans (ae_of_all _ fun x ↦ by
          rw [yukawaConv_def, yukawaConv_def]
          exact integral_congr_ae (hae.mono fun y hy ↦ by dsimp only; rw [hy]))
      have hcont' :
          Continuous (yukawaConv lam' (fun y ↦ ((lam' ^ 2 + E - V y : ℝ) : ℂ) * ψ' y)) := by
        rw [show yukawaConv lam' (fun y ↦ ((lam' ^ 2 + E - V y : ℝ) : ℂ) * ψ' y) =
            fun x ↦ ((lam' ^ 2 + E : ℝ) : ℂ) * yukawaConv lam' ψ' x -
              ∫ y : Config N, yukawaKernel lam' (x - y) • ((V y : ℂ) * ψ' y)
            from funext (hsplit hlam')]
        have hlip_lin : Continuous (yukawaConv lam' ψ') := by
          let K' : ℝ≥0 := ⟨(lam' ^ 2)⁻¹ * (K_lip : ℝ), by positivity⟩
          refine (LipschitzWith.of_dist_le_mul (K := K') fun x₁ x₂ ↦ ?_).continuous
          rw [dist_eq_norm, dist_eq_norm, show (K' : ℝ) = (lam' ^ 2)⁻¹ * (K_lip : ℝ) from rfl]
          simpa using holderWith_yukawaConv hlam' hψ'_meas (ae_of_all _ hψ'_bdd)
            hLip_global.holderWith x₁ x₂
        refine (continuous_const.mul hlip_lin).sub
          (continuous_iff_continuousAt.mpr fun x₁ ↦ Metric.continuousAt_iff.mpr fun ε hε ↦ ?_)
        set A := M₁ * (C_0 * W_up * lam' ^ (-1 / 2 : ℝ)) + 1
        have hA_pos : 0 < A := by positivity
        refine ⟨(ε / A) ^ 2, by positivity, fun x₂ hx₂ ↦ ?_⟩
        rw [dist_eq_norm] at hx₂ ⊢
        have hbd := hV_holder hlam' le_rfl (by linarith) (by simpa using hψ'_bdd) x₂ x₁
        simp only [zero_mul, neg_zero, Real.exp_zero, mul_one] at hbd
        have hsq_lt : ‖x₂ - x₁‖ ^ (1 / 2 : ℝ) < ε / A := by
          have h1 : ‖x₂ - x₁‖ ^ (1 / 2 : ℝ) < ((ε / A) ^ 2) ^ (1 / 2 : ℝ) :=
            rpow_lt_rpow (norm_nonneg _) hx₂ (by norm_num)
          rwa [← rpow_natCast (ε / A) 2, ← rpow_mul (by positivity),
            show ((2 : ℕ) : ℝ) * (1 / 2) = 1 by norm_num, rpow_one] at h1
        calc _ ≤ A * ‖x₂ - x₁‖ ^ (1 / 2 : ℝ) := hbd.trans (by gcongr; dsimp [A]; linarith)
          _ < A * (ε / A) := mul_lt_mul_of_pos_left hsq_lt hA_pos
          _ = ε := mul_div_cancel₀ ε hA_pos.ne'
      exact congrFun ((hcont.ae_eq_iff_eq volume hcont').mp hae')
  have hfderiv_bd : ∀ x : Config N, ‖fderiv ℝ ψ' x‖ ≤ C_lip * Real.exp (-κ * ‖x‖) := fun x ↦ by
    by_cases hd : DifferentiableAt ℝ ψ' x
    · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
      by_cases hv : v = 0; · simp [hv]
      have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
      have hder : HasDerivAt (fun t : ℝ ↦ ψ' (x + t • v)) (fderiv ℝ ψ' x v) 0 :=
        (by simpa using hd.hasFDerivAt : HasFDerivAt ψ' (fderiv ℝ ψ' x) (x + (0 : ℝ) • v))
          |>.comp_hasDerivAt 0 (by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x)
      refine le_of_tendsto (by simpa [slope_def_module] using hder.tendsto_slope_zero_right.norm) ?_
      filter_upwards [Ioo_mem_nhdsGT (inv_pos.mpr hvn)] with t ht
      have htv : ‖x - (x + t • v)‖ ≤ 1 := by
        rw [sub_add_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg ht.1.le]
        exact (mul_le_mul_of_nonneg_right ht.2.le hvn.le).trans_eq (inv_mul_cancel₀ hvn.ne')
      rw [abs_of_pos ht.1, norm_sub_rev (ψ' (x + t • v)) (ψ' x)]
      calc t⁻¹ * ‖ψ' x - ψ' (x + t • v)‖
          ≤ t⁻¹ * (C_lip * Real.exp (-κ * ‖x‖) * ‖x - (x + t • v)‖) :=
            mul_le_mul_of_nonneg_left (hLip_local x (x + t • v) htv) (inv_pos.mpr ht.1).le
        _ = C_lip * Real.exp (-κ * ‖x‖) * ‖v‖ := by
            rw [sub_add_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg ht.1.le]
            field_simp [ht.1.ne']
    · rw [fderiv_zero_of_not_differentiableAt hd, norm_zero]; positivity
  exact ⟨ψ', C_lip, hC_lip_pos, hae, hcont, (hasExpDecay_def κ ψ').mpr ⟨M₁, hψ'_dec⟩, hres_all,
    hLip_local, ⟨K_lip, hLip_global⟩, hfderiv_bd⟩

/-- Omitting particle `i` makes `coulombPotentialWithout R Z i` invariant under moving `i`. -/
theorem coulombPotentialWithout_updateParticle {N M : ℕ}
    (R : Fin M → EuclideanSpace ℝ (Fin 3)) (Z : Fin M → ℝ) (i : Fin N)
    (x : Config N) (u : EuclideanSpace ℝ (Fin 3)) :
    coulombPotentialWithout R Z i (updateParticle x i u) = coulombPotentialWithout R Z i x := by
  rw [coulombPotentialWithout_def, coulombPotentialWithout_def]; congr 1
  · congr 1; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun j hj ↦ by
      rw [updateParticle_of_ne x (Finset.ne_of_mem_erase hj)]
  · exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by
      by_cases h : j < k ∧ j ≠ i ∧ k ≠ i
      · simp only [h, updateParticle_of_ne x h.2.1, updateParticle_of_ne x h.2.2]
      · simp [h]

/-- Single-particle translations commute with `K_{λ, î} u = G_λ ⋆ (V_{î} u)`. -/
theorem yukawaConv_coulombPotentialWithout_translate_particle {N M : ℕ}
    (R : Fin M → EuclideanSpace ℝ (Fin 3)) (Z : Fin M → ℝ) (i : Fin N)
    (lam : ℝ) (u : Config N → ℂ) (x : Config N) (h : EuclideanSpace ℝ (Fin 3)) :
    yukawaConv lam (fun y ↦ (coulombPotentialWithout R Z i y : ℂ) * u y)
        (x + updateParticle 0 i h) =
      yukawaConv lam (fun y ↦ (coulombPotentialWithout R Z i y : ℂ) *
        u (y + updateParticle 0 i h)) x := by
  set e : Config N := updateParticle 0 i h
  have hadd : ∀ y : Config N, y + e = updateParticle y i (y i + h) := fun y ↦ by
    ext j a; by_cases hj : j = i; · subst hj; simp [e]
    · simp [e, hj]
  rw [yukawaConv_def, yukawaConv_def, ← integral_add_right_eq_self
    (fun y : Config N ↦ yukawaKernel lam ((x + e) - y) •
      ((coulombPotentialWithout R Z i y : ℂ) * u y)) e]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only
  rw [add_sub_add_right_eq_sub, hadd y, coulombPotentialWithout_updateParticle, ← hadd y]

/-- Exponentially weighted operator-norm bound for `K_{λ, î} u = G_λ ⋆ (V_{î} u)` (`2 κ ≤ λ`):
for `λ > 2 · 2^{3N/2} W(N, Z)`, `K_{λ, î}` is a contraction of norm `< 1/2`. -/
theorem norm_yukawaConv_coulombPotentialWithout_le_exp {N M : ℕ}
    (R : Fin M → EuclideanSpace ℝ (Fin 3)) (Z : Fin M → ℝ) (i : Fin N)
    {lam κ C : ℝ} (hκ : 0 ≤ κ) (hlam : 0 < lam) (h2κ : 2 * κ ≤ lam) (hC : 0 ≤ C)
    {u : Config N → ℂ} (hu_le : ∀ y, ‖u y‖ ≤ C * Real.exp (-κ * ‖y‖)) (x : Config N) :
    ‖yukawaConv lam (fun y ↦ (coulombPotentialWithout R Z i y : ℂ) * u y) x‖ ≤
      (2 : ℝ) ^ ((Module.finrank ℝ (Config N) : ℝ) / 2) * coulombWeight N Z * lam⁻¹ *
        (C * Real.exp (-κ * ‖x‖)) := by
  have : Nontrivial (Config N) := nontrivial_config_of_fin i
  obtain ⟨hint_half, hle_half⟩ :=
    integral_yukawaKernel_mul_abs_coulombPotentialWithout_le R Z i (half_pos hlam) x
  set d : ℝ := (Module.finrank ℝ (Config N) : ℝ)
  rw [yukawaConv_def]
  refine (norm_integral_le_of_norm_le
    ((hint_half.const_mul ((2 : ℝ) ^ (d / 2) / 2)).const_mul (C * Real.exp (-κ * ‖x‖)))
    ((ae_sub_ne_zero x).mono fun y hy ↦ ?_)).trans ?_
  · rw [norm_smul, Real.norm_of_nonneg (yukawaKernel_nonneg lam _), norm_mul, Complex.norm_real,
      Real.norm_eq_abs]
    calc yukawaKernel lam (x - y) * (|coulombPotentialWithout R Z i y| * ‖u y‖)
        ≤ yukawaKernel lam (x - y) * (|coulombPotentialWithout R Z i y| *
            (C * (Real.exp (-κ * ‖x‖) * Real.exp (κ * ‖x - y‖)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            ((hu_le y).trans (mul_le_mul_of_nonneg_left (exp_neg_mul_norm_le_tri hκ x y) hC))
            (abs_nonneg _)) (yukawaKernel_nonneg lam _)
      _ = C * Real.exp (-κ * ‖x‖) * ((Real.exp (κ * ‖x - y‖) * yukawaKernel lam (x - y)) *
            |coulombPotentialWithout R Z i y|) := by ring
      _ ≤ C * Real.exp (-κ * ‖x‖) * (((2 : ℝ) ^ (d / 2) / 2 * yukawaKernel (lam / 2) (x - y)) *
            |coulombPotentialWithout R Z i y|) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (exp_mul_yukawaKernel_le hκ hlam h2κ hy) (abs_nonneg _)) (by positivity)
      _ = _ := by ring
  · rw [integral_const_mul, integral_const_mul]
    calc C * Real.exp (-κ * ‖x‖) * ((2 : ℝ) ^ (d / 2) / 2 * _)
        ≤ C * Real.exp (-κ * ‖x‖) *
            ((2 : ℝ) ^ (d / 2) / 2 * (coulombWeight N Z * (lam / 2)⁻¹)) := by gcongr
      _ = _ := by field_simp [hlam.ne']

end KatoRegularity

end CoulombEigenfunction
