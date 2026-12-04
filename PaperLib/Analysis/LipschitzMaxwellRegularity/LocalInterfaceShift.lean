module

public import PaperLib.Analysis.LipschitzMaxwellRegularity.FlatInterfaceShift
public import PaperLib.Analysis.LipschitzMaxwellRegularity.GagliardoExtension
public import PaperLib.Analysis.LipschitzMaxwellRegularity.InterfaceHalfTrace

import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.PDE.Ellipticity.Extension
import TauCeti.Analysis.PDE.Regularity.Basic
import TauCeti.Analysis.PDE.Regularity.Interior
import TauCeti.Analysis.Sobolev.W1p.CompactSupport

/-!
# Localized Flat-Interface Piecewise-$H^2$ Elliptic Transmission Shift

This module establishes the localized flat-interface piecewise-$H^2$ elliptic shift across the
hyperplane $\{y_2 = 0\} \subset \mathbb{R}^3$ on an open chart domain $U \subset \mathbb{R}^3$
for uniformly elliptic piecewise-Lipschitz coefficients $(a_+, a_-)$ on $U \cap \mathbb{R}^3_\pm$
and interface flux jump $\eta \in H^{1/2}(\mathbb{R}^2)$:

* **Coefficient extension & Gagliardo lifting**: extends $(a_+, a_-)$ globally via
  `TauCeti.PDE.UniformlyEllipticOn.exists_lipschitzWith_eqOn_inter` and lifts the localized
  interface flux $\eta \in H^{1/2}(\mathbb{R}^2)$ to $H^1(\mathbb{R}^3_+)$ via
  `exists_gagliardo_halfSpace_extension`.
* **Localized flat-interface shift**: `exists_flatInterface_local_wkp_two_shift` absorbs both
  the interface flux lift and smooth cutoff commutators into bulk divergence-form terms and invokes
  `exists_flatInterface_global_wkp_two_shift` to obtain piecewise $W^{2,2}$ regularity on
  $V \cap \mathbb{R}^3_\pm$ with a uniform quantitative estimate.

## Main declarations

* `MeasureTheory.exists_flatInterface_local_wkp_two_shift`
-/

public section

noncomputable section

open Filter Metric Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal Topology

namespace MeasureTheory

section LocalFlatInterfaceShift

private lemma integral_norm_sq_eq_lp_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {μ : Measure Euclid3} (f : Lp E 2 μ) :
    ∫ x, ‖f x‖ ^ 2 ∂μ = ‖f‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ (real_inner_self_eq_norm_sq _).symm)

private lemma eLpNorm_le_ofReal_mul_of_ae {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {μ : Measure Euclid3} {f : Euclid3 → E}
    {g : Euclid3 → F} {c : ℝ} (hc : 0 ≤ c) (hf : AEStronglyMeasurable f μ)
    (hle : ∀ᵐ x ∂μ, ‖f x‖ ≤ c * ‖g x‖) :
    eLpNorm f 2 μ ≤ ENNReal.ofReal c * eLpNorm g 2 μ := by
  have h1 : eLpNorm f 2 μ ≤ eLpNorm (c • g) 2 μ := by
    refine eLpNorm_mono_ae hf ?_
    filter_upwards [hle] with x hx
    rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg hc]
    exact hx
  rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal hc] at h1
  exact h1

private lemma exists_w1p_lipschitzWith_smul {h : Euclid3 → ℝ} {L : ℝ≥0} {M : ℝ}
    (hM : 0 ≤ M) (hL : LipschitzWith L h) (hb : ∀ x : Euclid3, |h x| ≤ M)
    (u : TauCeti.W1p (volume : Measure Euclid3) ⊤ 2) :
    ∃ w : TauCeti.W1p (volume : Measure Euclid3) ⊤ 2,
      TauCeti.W1p.value w =ᵐ[volume.restrict ((⊤ : Opens Euclid3) : Set Euclid3)]
        (fun x ↦ h x * TauCeti.W1p.value u x) ∧
      ‖w‖ ≤ (4 * M + 3 * (L : ℝ)) * ‖u‖ := by
  have htop : MemLp h ⊤ (volume.restrict ((⊤ : Opens Euclid3) : Set Euclid3)) :=
    memLp_top_of_bound hL.continuous.aestronglyMeasurable M
      (Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hb x)
  have hhu : MemLp (fun x ↦ h x * TauCeti.W1p.value u x) 2
      (volume.restrict ((⊤ : Opens Euclid3) : Set Euclid3)) :=
    htop.smul (r := 2) (Lp.memLp (TauCeti.W1p.value u))
  let hu_lp : Lp ℝ 2 (volume.restrict ((⊤ : Opens Euclid3) : Set Euclid3)) := hhu.toLp _
  have hdir : ∀ i : Fin 3,
      ∃ d : Lp ℝ 2 (volume.restrict ((⊤ : Opens Euclid3) : Set Euclid3)),
        TauCeti.HasWeakLineDerivOn volume ⊤ hu_lp d (EuclideanSpace.single i 1) ∧
        ‖d‖ ≤ (M + (L : ℝ)) * ‖u‖ := fun i ↦ by
    let ei : Euclid3 := EuclideanSpace.single i 1
    have hei : ‖ei‖ = 1 := by simp [ei, PiLp.norm_single]
    let ui' : Lp ℝ 2 (volume.restrict ((⊤ : Opens Euclid3) : Set Euclid3)) :=
      (innerSL ℝ ei).compLp (TauCeti.W1p.gradient u)
    have hui'_wd : TauCeti.HasWeakLineDerivOn volume ⊤ (TauCeti.W1p.value u) ui' ei := by
      refine ((TauCeti.W1p.hasWeakFDerivOn u).hasWeakLineDerivOn ei).congr_ae_deriv ?_
      filter_upwards [(innerSL ℝ ei).coeFn_compLp (TauCeti.W1p.gradient u)] with x hx
      change ⟪TauCeti.W1p.gradient u x, ei⟫_ℝ = ui' x
      rw [hx, innerSL_apply_apply, real_inner_comm]
    obtain ⟨G, hG_wd, hG_norm⟩ :=
      exists_lp_lipschitzOnWith_smul_norm_le hM hui'_wd hL.lipschitzOnWith (fun x _ ↦ hb x)
        (Lp.memLp (TauCeti.W1p.value u)) (Lp.memLp ui')
    have hui'_eq : (Lp.memLp ui').toLp ui' = ui' := Lp.ext (Lp.memLp ui').coeFn_toLp
    have hu_eq : (Lp.memLp (TauCeti.W1p.value u)).toLp (TauCeti.W1p.value u) =
        TauCeti.W1p.value u := Lp.ext (Lp.memLp (TauCeti.W1p.value u)).coeFn_toLp
    have hui'_norm : ‖(Lp.memLp ui').toLp ui'‖ ≤ ‖u‖ := by
      rw [hui'_eq]
      calc ‖ui'‖ ≤ ‖innerSL ℝ ei‖ * ‖TauCeti.W1p.gradient u‖ :=
            ContinuousLinearMap.norm_compLp_le _ _
        _ ≤ 1 * ‖TauCeti.W1p.gradient u‖ := by gcongr; rw [innerSL_apply_norm, hei]
        _ = ‖TauCeti.W1p.gradient u‖ := one_mul _
        _ ≤ ‖u‖ := TauCeti.W1p.norm_gradient_le u
    have hu_norm :
        ‖(Lp.memLp (TauCeti.W1p.value u)).toLp (TauCeti.W1p.value u)‖ ≤ ‖u‖ := by
      rw [hu_eq]
      exact TauCeti.W1p.norm_value_le u
    refine ⟨G, hG_wd.congr_ae hhu.coeFn_toLp.symm, hG_norm.trans ?_⟩
    rw [hei, mul_one]
    have h1 := mul_le_mul_of_nonneg_left hui'_norm hM
    have h2 := mul_le_mul_of_nonneg_left hu_norm L.coe_nonneg
    linarith
  choose d hd_wd hd_norm using hdir
  let b : OrthonormalBasis (Fin 3) ℝ Euclid3 := EuclideanSpace.basisFun (Fin 3) ℝ
  have hb_eq : ∀ i : Fin 3, b i = EuclideanSpace.single i 1 := fun i ↦ by
    ext k; simp [b, PiLp.single_apply, eq_comm]
  obtain ⟨W, hW_val⟩ := TauCeti.Wkp.exists_value_eq_of_forall_hasWeakLineDerivOn b hu_lp 0
    fun i ↦ ⟨d i, by simpa only [TauCeti.Wkp.value_zero, hb_eq] using hd_wd i⟩
  let W₁ : TauCeti.W1p (volume : Measure Euclid3) ⊤ 2 := W
  have hw_val_eq : TauCeti.W1p.value W₁ = hu_lp :=
    (TauCeti.Wkp.value_one W).symm.trans hW_val
  have hval_le : ‖TauCeti.W1p.value W₁‖ ≤ M * ‖u‖ := by
    rw [hw_val_eq, Lp.norm_def, eLpNorm_congr_ae hhu.coeFn_toLp]
    have hle := eLpNorm_le_ofReal_mul_of_ae (g := TauCeti.W1p.value u) hM
      hhu.aestronglyMeasurable (Eventually.of_forall fun x ↦ by
        rw [norm_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hb x) (norm_nonneg _))
    calc (eLpNorm (fun x ↦ h x * TauCeti.W1p.value u x) 2
            (volume.restrict ((⊤ : Opens Euclid3) : Set Euclid3))).toReal
        ≤ (ENNReal.ofReal M * eLpNorm (TauCeti.W1p.value u) 2
            (volume.restrict ((⊤ : Opens Euclid3) : Set Euclid3))).toReal :=
          ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top _)) hle
      _ = M * ‖TauCeti.W1p.value u‖ := by
          rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hM, Lp.norm_def]
      _ ≤ M * ‖u‖ := mul_le_mul_of_nonneg_left (TauCeti.W1p.norm_value_le u) hM
  have hgrad_le : ‖TauCeti.W1p.gradient W₁‖ ≤ ∑ i : Fin 3, ‖d i‖ := by
    have hcoord : ∀ i : Fin 3,
        (fun x ↦ ⟪TauCeti.W1p.gradient W₁ x, EuclideanSpace.single i 1⟫_ℝ) =ᵐ[
          volume.restrict ((⊤ : Opens Euclid3) : Set Euclid3)] d i := fun i ↦ by
      have h1 := ((TauCeti.W1p.hasWeakFDerivOn W₁).hasWeakLineDerivOn
        (EuclideanSpace.single i 1)).congr_ae (by rw [hw_val_eq])
      exact h1.ae_eq (hd_wd i)
    have hsq : ‖TauCeti.W1p.gradient W₁‖ ^ 2 = ∑ i : Fin 3, ‖d i‖ ^ 2 := by
      rw [← integral_norm_sq_eq_lp_norm_sq (TauCeti.W1p.gradient W₁)]
      have hae : ∀ᵐ x ∂volume.restrict ((⊤ : Opens Euclid3) : Set Euclid3),
          ‖TauCeti.W1p.gradient W₁ x‖ ^ 2 = ∑ i : Fin 3, ‖d i x‖ ^ 2 := by
        filter_upwards [ae_all_iff.2 hcoord] with x hx
        rw [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hi : TauCeti.W1p.gradient W₁ x i = d i x := by
          have := hx i
          rw [EuclideanSpace.inner_single_right] at this
          simpa using this
        rw [hi]
      calc ∫ x in ((⊤ : Opens Euclid3) : Set Euclid3), ‖TauCeti.W1p.gradient W₁ x‖ ^ 2
          = ∫ x in ((⊤ : Opens Euclid3) : Set Euclid3), ∑ i : Fin 3, ‖d i x‖ ^ 2 :=
            integral_congr_ae hae
        _ = ∑ i : Fin 3, ∫ x in ((⊤ : Opens Euclid3) : Set Euclid3), ‖d i x‖ ^ 2 :=
            integral_finsetSum _ fun i _ ↦ (Lp.memLp (d i)).norm.integrable_sq
        _ = ∑ i : Fin 3, ‖d i‖ ^ 2 :=
            Finset.sum_congr rfl fun i _ ↦ integral_norm_sq_eq_lp_norm_sq (d i)
    refine le_of_pow_le_pow_left₀ two_ne_zero (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) ?_
    refine hsq.le.trans ?_
    simp only [Fin.sum_univ_three]
    nlinarith [norm_nonneg (d 0), norm_nonneg (d 1), norm_nonneg (d 2)]
  have hW_norm : ‖W₁‖ ≤ ‖TauCeti.W1p.value W₁‖ + ‖TauCeti.W1p.gradient W₁‖ := by
    refine le_of_pow_le_pow_left₀ two_ne_zero
      (add_nonneg (norm_nonneg _) (norm_nonneg _)) ?_
    rw [TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq W₁]
    nlinarith [norm_nonneg (TauCeti.W1p.value W₁), norm_nonneg (TauCeti.W1p.gradient W₁)]
  have hsum_d : ∑ i : Fin 3, ‖d i‖ ≤ 3 * (M + (L : ℝ)) * ‖u‖ := by
    calc ∑ i : Fin 3, ‖d i‖ ≤ ∑ _i : Fin 3, ((M + (L : ℝ)) * ‖u‖) :=
          Finset.sum_le_sum fun i _ ↦ hd_norm i
      _ = 3 * (M + (L : ℝ)) * ‖u‖ := by simp; ring
  refine ⟨W₁, ?_, ?_⟩
  · rw [hw_val_eq]; exact hhu.coeFn_toLp
  · linarith only [hW_norm, hval_le, hgrad_le, hsum_d]

private lemma norm_contDiffSMul_le {Ω : Opens Euclid3} {ψ : Euclid3 → ℝ}
    (hψ : ContDiff ℝ (∞ : ℕ∞ω) ψ) {N : ℝ} (hN : 0 ≤ N)
    (hψN : ∀ x : Euclid3, |ψ x| ≤ N) (hgradN : ∀ x : Euclid3, ‖∇ ψ x‖ ≤ N)
    (u : TauCeti.W1p (volume : Measure Euclid3) Ω 2) :
    ‖TauCeti.W1p.contDiffSMul ψ hψ hN (fun x _ ↦ hψN x) (fun x _ ↦ hgradN x) u‖ ≤
      3 * N * ‖u‖ := by
  let uψ := TauCeti.W1p.contDiffSMul ψ hψ hN (fun x _ ↦ hψN x) (fun x _ ↦ hgradN x) u
  have hval_le : ‖TauCeti.W1p.value uψ‖ ≤ N * ‖u‖ := by
    have h1 := eLpNorm_le_ofReal_mul_of_ae (g := TauCeti.W1p.value u) hN
      (Lp.aestronglyMeasurable _) (by
        filter_upwards [TauCeti.W1p.value_contDiffSMul_ae hψ hN (fun x _ ↦ hψN x)
          (fun x _ ↦ hgradN x) u] with x hx
        rw [hx, smul_eq_mul, norm_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hψN x) (norm_nonneg _))
    rw [Lp.norm_def]
    calc (eLpNorm (TauCeti.W1p.value uψ) 2 (volume.restrict Ω)).toReal
        ≤ (ENNReal.ofReal N * eLpNorm (TauCeti.W1p.value u) 2 (volume.restrict Ω)).toReal :=
          ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top _)) h1
      _ = N * ‖TauCeti.W1p.value u‖ := by
          rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hN, Lp.norm_def]
      _ ≤ N * ‖u‖ := mul_le_mul_of_nonneg_left (TauCeti.W1p.norm_value_le u) hN
  have hgrad_le : ‖TauCeti.W1p.gradient uψ‖ ≤ 2 * N * ‖u‖ := by
    have h1 : eLpNorm (TauCeti.W1p.gradient uψ) 2 (volume.restrict Ω) ≤
        eLpNorm (fun y ↦ N * ‖TauCeti.W1p.gradient u y‖ + N * ‖TauCeti.W1p.value u y‖) 2
          (volume.restrict Ω) := by
      refine eLpNorm_mono_ae (Lp.aestronglyMeasurable _) ?_
      filter_upwards [TauCeti.W1p.gradient_contDiffSMul_ae hψ hN (fun x _ ↦ hψN x)
        (fun x _ ↦ hgradN x) u] with x hx
      rw [hx, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      calc ‖ψ x • TauCeti.W1p.gradient u x + TauCeti.W1p.value u x • ∇ ψ x‖
          ≤ ‖ψ x • TauCeti.W1p.gradient u x‖ + ‖TauCeti.W1p.value u x • ∇ ψ x‖ :=
            norm_add_le _ _
        _ = |ψ x| * ‖TauCeti.W1p.gradient u x‖ +
              ‖TauCeti.W1p.value u x‖ * ‖∇ ψ x‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs]
        _ ≤ N * ‖TauCeti.W1p.gradient u x‖ + ‖TauCeti.W1p.value u x‖ * N :=
            add_le_add (mul_le_mul_of_nonneg_right (hψN x) (norm_nonneg _))
              (mul_le_mul_of_nonneg_left (hgradN x) (norm_nonneg _))
        _ = N * ‖TauCeti.W1p.gradient u x‖ + N * ‖TauCeti.W1p.value u x‖ := by ring
    have ha := eLpNorm_le_ofReal_mul_of_ae (g := TauCeti.W1p.gradient u) hN
      ((Lp.memLp (TauCeti.W1p.gradient u)).norm.const_mul N).aestronglyMeasurable
      (Eventually.of_forall fun _ ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)])
    have hb := eLpNorm_le_ofReal_mul_of_ae (g := TauCeti.W1p.value u) hN
      ((Lp.memLp (TauCeti.W1p.value u)).norm.const_mul N).aestronglyMeasurable
      (Eventually.of_forall fun _ ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)])
    have htri := (h1.trans (eLpNorm_add_le one_le_two)).trans (add_le_add ha hb)
    have hfin : ENNReal.ofReal N * eLpNorm (TauCeti.W1p.gradient u) 2 (volume.restrict Ω) +
        ENNReal.ofReal N * eLpNorm (TauCeti.W1p.value u) 2 (volume.restrict Ω) ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top _),
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top _)⟩
    rw [Lp.norm_def]
    calc (eLpNorm (TauCeti.W1p.gradient uψ) 2 (volume.restrict Ω)).toReal
        ≤ (ENNReal.ofReal N * eLpNorm (TauCeti.W1p.gradient u) 2 (volume.restrict Ω) +
            ENNReal.ofReal N * eLpNorm (TauCeti.W1p.value u) 2 (volume.restrict Ω)).toReal :=
          ENNReal.toReal_mono hfin htri
      _ = N * ‖TauCeti.W1p.gradient u‖ + N * ‖TauCeti.W1p.value u‖ := by
          rw [ENNReal.toReal_add
            (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top _))
            (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top _)),
            ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hN,
            Lp.norm_def, Lp.norm_def]
      _ ≤ N * ‖u‖ + N * ‖u‖ := add_le_add
          (mul_le_mul_of_nonneg_left (TauCeti.W1p.norm_gradient_le u) hN)
          (mul_le_mul_of_nonneg_left (TauCeti.W1p.norm_value_le u) hN)
      _ = 2 * N * ‖u‖ := by ring
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  rw [TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq uψ]
  nlinarith [norm_nonneg (TauCeti.W1p.value uψ), norm_nonneg (TauCeti.W1p.gradient uψ),
    norm_nonneg u]

private lemma exists_extendByZero_contDiffSMul_top {Wopen : Opens Euclid3}
    {ψ : Euclid3 → ℝ} (hψ : ContDiff ℝ (∞ : ℕ∞ω) ψ) (hψc : HasCompactSupport ψ)
    (hψs : tsupport ψ ⊆ (Wopen : Set Euclid3)) {N : ℝ} (hN : 0 ≤ N)
    (hψN : ∀ x : Euclid3, |ψ x| ≤ N) (hgradN : ∀ x : Euclid3, ‖∇ ψ x‖ ≤ N)
    (u : TauCeti.W1p (volume : Measure Euclid3) Wopen 2) :
    ∃ w : TauCeti.W1p (volume : Measure Euclid3) ⊤ 2,
      (∀ᵐ x ∂volume.restrict ((⊤ : Opens Euclid3) : Set Euclid3),
        TauCeti.W1p.value w x =
          (Wopen : Set Euclid3).indicator (fun y ↦ ψ y * TauCeti.W1p.value u y) x) ∧
      (∀ᵐ x ∂volume.restrict ((⊤ : Opens Euclid3) : Set Euclid3),
        TauCeti.W1p.gradient w x = (Wopen : Set Euclid3).indicator
          (fun y ↦ ψ y • TauCeti.W1p.gradient u y + TauCeti.W1p.value u y • ∇ ψ y) x) ∧
      ‖w‖ ≤ 3 * N * ‖u‖ := by
  have hmem := TauCeti.W1p.contDiffSMul_mem_w1p0Submodule_of_hasCompactSupport (p := 2)
    ENNReal.ofNat_ne_top hψ hN (fun x _ ↦ hψN x) (fun x _ ↦ hgradN x) hψc hψs u
  let uψ : TauCeti.W1p (volume : Measure Euclid3) Wopen 2 :=
    TauCeti.W1p.contDiffSMul ψ hψ hN (fun x _ ↦ hψN x) (fun x _ ↦ hgradN x) u
  let w0 : TauCeti.W1p0 (volume : Measure Euclid3) ⊤ 2 :=
    TauCeti.W1p0.extendByZeroL (le_top : Wopen ≤ ⊤) ⟨uψ, hmem⟩
  let w : TauCeti.W1p (volume : Measure Euclid3) ⊤ 2 :=
    (w0 : TauCeti.W1p (volume : Measure Euclid3) ⊤ 2)
  have hwv : ∀ᵐ x ∂volume.restrict ((⊤ : Opens Euclid3) : Set Euclid3),
      TauCeti.W1p.value w x =
        (Wopen : Set Euclid3).indicator (fun y ↦ ψ y * TauCeti.W1p.value u y) x := by
    have h := TauCeti.W1p.value_extendByZeroL_contDiffSMul_ae (le_top : Wopen ≤ ⊤)
      hψ hN (fun x _ ↦ hψN x) (fun x _ ↦ hgradN x) u hmem
    simpa only [Opens.coe_top, Measure.restrict_univ, smul_eq_mul] using h
  have hwg : ∀ᵐ x ∂volume.restrict ((⊤ : Opens Euclid3) : Set Euclid3),
      TauCeti.W1p.gradient w x = (Wopen : Set Euclid3).indicator
        (fun y ↦ ψ y • TauCeti.W1p.gradient u y + TauCeti.W1p.value u y • ∇ ψ y) x := by
    have h := TauCeti.W1p.gradient_extendByZeroL_contDiffSMul_ae (le_top : Wopen ≤ ⊤)
      hψ hN (fun x _ ↦ hψN x) (fun x _ ↦ hgradN x) u hmem
    simpa only [Opens.coe_top, Measure.restrict_univ] using h
  have hnorm_eq : ‖w‖ = ‖uψ‖ := by
    refine le_antisymm ?_ ?_ <;>
    · refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_
      rw [TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq w,
        TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq uψ,
        TauCeti.W1p0.norm_value_extendByZeroL, TauCeti.W1p0.norm_gradient_extendByZeroL]
  exact ⟨w, hwv, hwg, hnorm_eq.le.trans (norm_contDiffSMul_le hψ hN hψN hgradN u)⟩

private lemma continuous_flatInterface_rhs
    (g : Lp ℝ 2 ((volume : Measure Euclid3).restrict ((⊤ : Opens Euclid3) : Set Euclid3)))
    (FP : Fin 3 → TauCeti.W1p (volume : Measure Euclid3) nsUpperHalf3 2)
    (FM : Fin 3 → TauCeti.W1p (volume : Measure Euclid3) nsLowerHalf3 2) :
    Continuous fun v : TauCeti.W1p (volume : Measure Euclid3) ⊤ 2 ↦
      (∫ y in ((⊤ : Opens Euclid3) : Set Euclid3), g y * TauCeti.W1p.value v y) +
      (∑ k : Fin 3, ∫ y in (nsUpperHalf3 : Set Euclid3),
        ⟪EuclideanSpace.single k 1, TauCeti.W1p.gradient
            (TauCeti.W1p.restrictL (le_top : nsUpperHalf3 ≤ ⊤) v) y⟫_ℝ *
          TauCeti.W1p.value (FP k) y) +
      (∑ k : Fin 3, ∫ y in (nsLowerHalf3 : Set Euclid3),
        ⟪EuclideanSpace.single k 1, TauCeti.W1p.gradient
            (TauCeti.W1p.restrictL (le_top : nsLowerHalf3 ≤ ⊤) v) y⟫_ℝ *
          TauCeti.W1p.value (FM k) y) := by
  let vL_top := TauCeti.W1p.valueL (mu := (volume : Measure Euclid3))
    (Omega := (⊤ : Opens Euclid3)) (p := 2)
  let Lg : Lp ℝ 2
      ((volume : Measure Euclid3).restrict ((⊤ : Opens Euclid3) : Set Euclid3)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.mul ℝ ℝ).lpPairing
      (volume.restrict ((⊤ : Opens Euclid3) : Set Euclid3)) 2 2 g
  have h1 : Continuous fun v : TauCeti.W1p (volume : Measure Euclid3) ⊤ 2 ↦
      ∫ y in ((⊤ : Opens Euclid3) : Set Euclid3), g y * TauCeti.W1p.value v y := by
    have heq : (fun v : TauCeti.W1p (volume : Measure Euclid3) ⊤ 2 ↦
        ∫ y in ((⊤ : Opens Euclid3) : Set Euclid3), g y * TauCeti.W1p.value v y) =
        fun v ↦ Lg (vL_top v) := by
      funext v
      simp only [Lg, vL_top, ContinuousLinearMap.lpPairing_eq_integral,
        ContinuousLinearMap.mul_apply', TauCeti.W1p.valueL_apply]
    rw [heq]
    exact Lg.continuous.comp vL_top.continuous
  have hside : ∀ (H : Opens Euclid3) (F : Fin 3 → TauCeti.W1p (volume : Measure Euclid3) H 2),
      Continuous fun v : TauCeti.W1p (volume : Measure Euclid3) ⊤ 2 ↦
        ∑ k : Fin 3, ∫ y in (H : Set Euclid3),
          ⟪EuclideanSpace.single k 1, TauCeti.W1p.gradient
              (TauCeti.W1p.restrictL (le_top : H ≤ ⊤) v) y⟫_ℝ *
            TauCeti.W1p.value (F k) y := fun H F ↦ by
    have hk : ∀ k : Fin 3, Continuous fun v : TauCeti.W1p (volume : Measure Euclid3) ⊤ 2 ↦
        ∫ y in (H : Set Euclid3),
          ⟪EuclideanSpace.single k 1, TauCeti.W1p.gradient
              (TauCeti.W1p.restrictL (le_top : H ≤ ⊤) v) y⟫_ℝ *
            TauCeti.W1p.value (F k) y := fun k ↦ by
      let R := TauCeti.W1p.restrictL (mu := (volume : Measure Euclid3)) (p := 2)
        (le_top : H ≤ ⊤)
      let gL := TauCeti.W1p.gradientL (mu := (volume : Measure Euclid3)) (Omega := H) (p := 2)
      let fk_lp : Lp Euclid3 2 ((volume : Measure Euclid3).restrict (H : Set Euclid3)) :=
        (ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single k (1 : ℝ))).compLpL 2 _
          (TauCeti.W1p.value (F k))
      let Lk : Lp Euclid3 2 ((volume : Measure Euclid3).restrict (H : Set Euclid3)) →L[ℝ] ℝ :=
        (innerSL ℝ : Euclid3 →L[ℝ] Euclid3 →L[ℝ] ℝ).lpPairing
          ((volume : Measure Euclid3).restrict (H : Set Euclid3)) 2 2 fk_lp
      have heq : (fun v : TauCeti.W1p (volume : Measure Euclid3) ⊤ 2 ↦
          ∫ y in (H : Set Euclid3),
            ⟪EuclideanSpace.single k (1 : ℝ), TauCeti.W1p.gradient (R v) y⟫_ℝ *
              TauCeti.W1p.value (F k) y) =
          fun v ↦ Lk (gL (R v)) := by
        funext v
        simp only [Lk, ContinuousLinearMap.lpPairing_eq_integral]
        refine integral_congr_ae ?_
        have hfk := ContinuousLinearMap.coeFn_compLpL (p := 2)
          (μ := (volume : Measure Euclid3).restrict (H : Set Euclid3))
          (ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single k (1 : ℝ)))
          (TauCeti.W1p.value (F k))
        filter_upwards [hfk] with y hy
        rw [innerSL_apply_apply, TauCeti.W1p.gradientL_apply]
        have hfy : fk_lp y = TauCeti.W1p.value (F k) y • EuclideanSpace.single k (1 : ℝ) :=
          hy.trans (ContinuousLinearMap.toSpanSingleton_apply _ _ _)
        rw [hfy, real_inner_smul_left]
        exact mul_comm _ _
      rw [heq]
      exact Lk.continuous.comp (gL.continuous.comp R.continuous)
    simp_rw [Fin.sum_univ_three]
    exact ((hk 0).add (hk 1)).add (hk 2)
  exact (h1.add (hside nsUpperHalf3 FP)).add (hside nsLowerHalf3 FM)

private lemma continuous_flatInterface_lhs
    {aP aM : Euclid3 → Matrix (Fin 3) (Fin 3) ℝ} {lam Lam : ℝ} {KP KM : ℝ≥0}
    (haP : TauCeti.PDE.UniformlyEllipticOn (nsUpperHalf3 : Set Euclid3) aP lam Lam)
    (haM : TauCeti.PDE.UniformlyEllipticOn (nsLowerHalf3 : Set Euclid3) aM lam Lam)
    (hKP : LipschitzOnWith KP (fun x ↦ TauCeti.PDE.matrixBilinearForm (aP x)) nsUpperHalf3)
    (hKM : LipschitzOnWith KM (fun x ↦ TauCeti.PDE.matrixBilinearForm (aM x)) nsLowerHalf3)
    (U : TauCeti.W1p (volume : Measure Euclid3) ⊤ 2) :
    Continuous fun v : TauCeti.W1p (volume : Measure Euclid3) ⊤ 2 ↦
      TauCeti.PDE.energyFormH1 aP 0 0
          (TauCeti.W1p.restrictL (le_top : nsUpperHalf3 ≤ ⊤) U)
          (TauCeti.W1p.restrictL (le_top : nsUpperHalf3 ≤ ⊤) v) +
        TauCeti.PDE.energyFormH1 aM 0 0
          (TauCeti.W1p.restrictL (le_top : nsLowerHalf3 ≤ ⊤) U)
          (TauCeti.W1p.restrictL (le_top : nsLowerHalf3 ≤ ⊤) v) := by
  have hcP := memLp_energyIntegrand_of_elliptic_lipschitz haP hKP
  have hcM := memLp_energyIntegrand_of_elliptic_lipschitz haM hKM
  let RP := TauCeti.W1p.restrictL (mu := (volume : Measure Euclid3)) (p := 2)
    (le_top : nsUpperHalf3 ≤ ⊤)
  let RM := TauCeti.W1p.restrictL (mu := (volume : Measure Euclid3)) (p := 2)
    (le_top : nsLowerHalf3 ≤ ⊤)
  have h1 : Continuous fun v : TauCeti.W1p (volume : Measure Euclid3) ⊤ 2 ↦
      TauCeti.PDE.energyFormH1 aP 0 0 (RP U) (RP v) := by
    have heq : (fun v : TauCeti.W1p (volume : Measure Euclid3) ⊤ 2 ↦
        TauCeti.PDE.energyFormH1 aP 0 0 (RP U) (RP v)) =
        fun v ↦ TauCeti.PDE.energyFormH1L hcP (RP U) (RP v) :=
      funext fun v ↦ (TauCeti.PDE.energyFormH1L_apply hcP (RP U) (RP v)).symm
    rw [heq]
    exact ((TauCeti.PDE.energyFormH1L hcP (RP U)).continuous).comp RP.continuous
  have h2 : Continuous fun v : TauCeti.W1p (volume : Measure Euclid3) ⊤ 2 ↦
      TauCeti.PDE.energyFormH1 aM 0 0 (RM U) (RM v) := by
    have heq : (fun v : TauCeti.W1p (volume : Measure Euclid3) ⊤ 2 ↦
        TauCeti.PDE.energyFormH1 aM 0 0 (RM U) (RM v)) =
        fun v ↦ TauCeti.PDE.energyFormH1L hcM (RM U) (RM v) :=
      funext fun v ↦ (TauCeti.PDE.energyFormH1L_apply hcM (RM U) (RM v)).symm
    rw [heq]
    exact ((TauCeti.PDE.energyFormH1L hcM (RM U)).continuous).comp RM.continuous
  exact h1.add h2

private lemma matrixBilinearForm_eq_sum_inner (A : Matrix (Fin 3) (Fin 3) ℝ) (ξ η : Euclid3) :
    TauCeti.PDE.matrixBilinearForm A ξ η =
      ∑ k : Fin 3,
        ⟪EuclideanSpace.single k 1, ξ⟫_ℝ *
          TauCeti.PDE.matrixBilinearForm A (EuclideanSpace.single k 1) η := by
  have hξ : ξ = ∑ k : Fin 3,
      ⟪EuclideanSpace.single k 1, ξ⟫_ℝ • EuclideanSpace.single k 1 := by
    ext j
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      EuclideanSpace.inner_single_left, starRingEnd_apply, star_trivial, one_mul,
      PiLp.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte]
  conv_lhs => rw [hξ]
  simp only [map_sum, map_smul, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul]

private lemma memLp_indicator_matrixBilinearForm_grad {H : Opens Euclid3}
    {a' : Euclid3 → Matrix (Fin 3) (Fin 3) ℝ} {M' N : ℝ} {K' : ℝ≥0}
    (hM' : ∀ x : Euclid3, ‖TauCeti.PDE.matrixBilinearForm (a' x)‖ ≤ M')
    (hK' : LipschitzWith K' fun x ↦ TauCeti.PDE.matrixBilinearForm (a' x))
    {ψ : Euclid3 → ℝ} (hψ : ContDiff ℝ (∞ : ℕ∞ω) ψ)
    (hN : 0 ≤ N) (hgradN : ∀ x : Euclid3, ‖∇ ψ x‖ ≤ N)
    (u₀ : TauCeti.W1p (volume : Measure Euclid3) ⊤ 2) :
    MemLp ((H : Set Euclid3).indicator (fun x ↦
      TauCeti.PDE.matrixBilinearForm (a' x) (∇ ψ x) (TauCeti.W1p.gradient u₀ x))) 2
      (volume.restrict ((⊤ : Opens Euclid3) : Set Euclid3)) := by
  have hM'0 : 0 ≤ M' := (norm_nonneg _).trans (hM' 0)
  have hB : Continuous fun x ↦ TauCeti.PDE.matrixBilinearForm (a' x) (∇ ψ x) :=
    hK'.continuous.clm_apply (hψ.continuous_gradient (by simp))
  have h1 : AEStronglyMeasurable (TauCeti.W1p.gradient u₀) volume := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using
      Lp.aestronglyMeasurable (TauCeti.W1p.gradient u₀)
  have hmeas : AEStronglyMeasurable
      (fun x ↦ TauCeti.PDE.matrixBilinearForm (a' x) (∇ ψ x) (TauCeti.W1p.gradient u₀ x))
      volume :=
    (ContinuousLinearMap.id ℝ (Euclid3 →L[ℝ] ℝ)).continuous₂.comp_aestronglyMeasurable
      (hB.aestronglyMeasurable.prodMk h1)
  have hu₀g : MemLp (TauCeti.W1p.gradient u₀) 2 volume := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using
      Lp.memLp (TauCeti.W1p.gradient u₀)
  have hlp : MemLp (fun x ↦ TauCeti.PDE.matrixBilinearForm (a' x) (∇ ψ x)
      (TauCeti.W1p.gradient u₀ x)) 2 volume := by
    refine (hu₀g.norm.const_mul (M' * N)).mono hmeas (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hM'0 hN) (norm_nonneg _))]
    calc ‖TauCeti.PDE.matrixBilinearForm (a' x) (∇ ψ x) (TauCeti.W1p.gradient u₀ x)‖
        ≤ ‖TauCeti.PDE.matrixBilinearForm (a' x)‖ * ‖∇ ψ x‖ *
            ‖TauCeti.W1p.gradient u₀ x‖ :=
          (TauCeti.PDE.matrixBilinearForm (a' x)).le_opNorm₂ _ _
      _ ≤ M' * N * ‖TauCeti.W1p.gradient u₀ x‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul (hM' x) (hgradN x) (norm_nonneg _) hM'0) (norm_nonneg _)
  simpa only [Opens.coe_top, Measure.restrict_univ] using
    hlp.indicator H.isOpen.measurableSet.nullMeasurableSet

private lemma norm_toLp_indicator_matrixBilinearForm_grad_le {H : Opens Euclid3}
    {a' : Euclid3 → Matrix (Fin 3) (Fin 3) ℝ} {M' N : ℝ}
    (hM' : ∀ x : Euclid3, ‖TauCeti.PDE.matrixBilinearForm (a' x)‖ ≤ M')
    {ψ : Euclid3 → ℝ} (hN : 0 ≤ N) (hgradN : ∀ x : Euclid3, ‖∇ ψ x‖ ≤ N)
    (u₀ : TauCeti.W1p (volume : Measure Euclid3) ⊤ 2)
    (hlp : MemLp ((H : Set Euclid3).indicator (fun x ↦
      TauCeti.PDE.matrixBilinearForm (a' x) (∇ ψ x) (TauCeti.W1p.gradient u₀ x))) 2
      (volume.restrict ((⊤ : Opens Euclid3) : Set Euclid3))) :
    ‖hlp.toLp _‖ ≤ M' * N * ‖u₀‖ := by
  have hM'0 : 0 ≤ M' := (norm_nonneg _).trans (hM' 0)
  have hMN0 : 0 ≤ M' * N := mul_nonneg hM'0 hN
  rw [Lp.norm_def, eLpNorm_congr_ae hlp.coeFn_toLp]
  have hle := eLpNorm_le_ofReal_mul_of_ae (g := TauCeti.W1p.gradient u₀) hMN0
    hlp.aestronglyMeasurable (Eventually.of_forall fun x ↦ by
      by_cases hx : x ∈ (H : Set Euclid3)
      · simp only [indicator_of_mem hx]
        exact ((TauCeti.PDE.matrixBilinearForm (a' x)).le_opNorm₂ _ _).trans
          (mul_le_mul_of_nonneg_right
            (mul_le_mul (hM' x) (hgradN x) (norm_nonneg _) hM'0) (norm_nonneg _))
      · simp only [indicator_of_notMem hx, norm_zero]
        exact mul_nonneg hMN0 (norm_nonneg _))
  calc (eLpNorm ((H : Set Euclid3).indicator (fun x ↦
          TauCeti.PDE.matrixBilinearForm (a' x) (∇ ψ x) (TauCeti.W1p.gradient u₀ x))) 2
          (volume.restrict ((⊤ : Opens Euclid3) : Set Euclid3))).toReal
      ≤ (ENNReal.ofReal (M' * N) * eLpNorm (TauCeti.W1p.gradient u₀) 2
          (volume.restrict ((⊤ : Opens Euclid3) : Set Euclid3))).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top _)) hle
    _ = M' * N * ‖TauCeti.W1p.gradient u₀‖ := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hMN0, Lp.norm_def]
    _ ≤ M' * N * ‖u₀‖ := mul_le_mul_of_nonneg_left (TauCeti.W1p.norm_gradient_le u₀) hMN0

private lemma gradient_eq_zero_of_notMem_tsupport {f : Euclid3 → ℝ} {x : Euclid3}
    (hx : x ∉ tsupport f) : ∇ f x = 0 := by
  have hev : f =ᶠ[nhds x] fun _ ↦ (0 : ℝ) :=
    Filter.eventually_of_mem ((isClosed_tsupport f).isOpen_compl.mem_nhds hx)
      (fun _ hy ↦ image_eq_zero_of_notMem_tsupport hy)
  simp [gradient, hev.fderiv_eq]

private lemma setIntegral_top_eq_integral (F : Euclid3 → ℝ) :
    ∫ y in ((⊤ : Opens Euclid3) : Set Euclid3), F y = ∫ y, F y := by
  rw [Opens.coe_top, Measure.restrict_univ]

private lemma ae_of_ae_restrict_top {p : Euclid3 → Prop}
    (h : ∀ᵐ x ∂((volume : Measure Euclid3).restrict
      ((⊤ : Opens Euclid3) : Set Euclid3)), p x) :
    ∀ᵐ x ∂(volume : Measure Euclid3), p x := by
  rwa [Opens.coe_top, Measure.restrict_univ] at h

private lemma ae_restrict_top_of_ae {p : Euclid3 → Prop}
    (h : ∀ᵐ x ∂(volume : Measure Euclid3), p x) :
    ∀ᵐ x ∂((volume : Measure Euclid3).restrict
      ((⊤ : Opens Euclid3) : Set Euclid3)), p x := by
  rwa [Opens.coe_top, Measure.restrict_univ]

private lemma localized_test_energyFormH1_eq {U H : Opens Euclid3}
    {a a' : Euclid3 → Matrix (Fin 3) (Fin 3) ℝ} {ψ : Euclid3 → ℝ}
    (hψs : tsupport ψ ⊆ (U : Set Euclid3))
    (haa' : ∀ x ∈ (H : Set Euclid3), x ∈ tsupport ψ → a' x = a x)
    (u : TauCeti.W1p (volume : Measure Euclid3) U 2)
    (u₀ : TauCeti.W1p (volume : Measure Euclid3) ⊤ 2)
    (hu₀_eq : ∀ᵐ x ∂(volume : Measure Euclid3), x ∈ tsupport ψ →
      TauCeti.W1p.gradient u₀ x = TauCeti.W1p.gradient u x)
    (φ : 𝓓((⊤ : Opens Euclid3), ℝ)) (ψφ : 𝓓(U, ℝ))
    (hgrad_ψφ : ∀ x : Euclid3, ∇ (ψφ : Euclid3 → ℝ) x =
      ψ x • ∇ (φ : Euclid3 → ℝ) x + φ x • ∇ ψ x) :
    TauCeti.PDE.energyFormH1 a 0 0
        (TauCeti.W1p.restrictL (inf_le_left : U ⊓ H ≤ U) u)
        (TauCeti.W1p.restrictL (inf_le_left : U ⊓ H ≤ U)
          (TauCeti.W1p.ofTestFunctionₗ volume U 2 ψφ)) =
      ∫ y in (H : Set Euclid3),
        TauCeti.PDE.matrixBilinearForm (a' y)
          (ψ y • ∇ (φ : Euclid3 → ℝ) y + φ y • ∇ ψ y)
          (TauCeti.W1p.gradient u₀ y) := by
  rw [TauCeti.PDE.energyFormH1_zero_zero_eq_setIntegral,
    ← integral_indicator (U ⊓ H).isOpen.measurableSet,
    ← integral_indicator H.isOpen.measurableSet]
  refine integral_congr_ae ?_
  have hgu := (ae_restrict_iff' (U ⊓ H).isOpen.measurableSet).1
    (TauCeti.W1p.gradient_restrictL_ae (inf_le_left : U ⊓ H ≤ U) u)
  have hgψφ_raw := TauCeti.W1p.gradient_restrictL_ae (inf_le_left : U ⊓ H ≤ U)
    (TauCeti.W1p.ofTestFunctionₗ volume U 2 ψφ)
  have hgψφ_of : TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume U 2 ψφ) =
      TauCeti.gradientTestFunctionLp (mu := volume) 2 ψφ :=
    TauCeti.W1p.gradient_ofTestFunctionₗ ψφ
  rw [hgψφ_of] at hgψφ_raw
  have hgψφ := (ae_restrict_iff' (U ⊓ H).isOpen.measurableSet).1 hgψφ_raw
  have hgψφ' := (ae_restrict_iff' U.isOpen.measurableSet).1
    (TauCeti.gradientTestFunctionLp_apply_ae (mu := volume) 2 ψφ)
  filter_upwards [hgu, hgψφ, hgψφ', hu₀_eq] with y h1 h2 h3 h4
  by_cases hyH : y ∈ (H : Set Euclid3)
  · by_cases hyψ : y ∈ tsupport ψ
    · have hyU : y ∈ (U : Set Euclid3) := hψs hyψ
      have hyUH : y ∈ ((U ⊓ H : Opens Euclid3) : Set Euclid3) := ⟨hyU, hyH⟩
      rw [indicator_of_mem hyUH, indicator_of_mem hyH, h1 hyUH, h2 hyUH, h3 hyU,
        hgrad_ψφ, h4 hyψ, haa' y hyH hyψ]
    · have hψ0 : ψ y = 0 := image_eq_zero_of_notMem_tsupport hyψ
      have hgψ0 : ∇ ψ y = 0 := gradient_eq_zero_of_notMem_tsupport hyψ
      have hcomb0 : ψ y • ∇ (φ : Euclid3 → ℝ) y + φ y • ∇ ψ y = 0 := by
        rw [hψ0, hgψ0, zero_smul, smul_zero, add_zero]
      have h0 : ∀ (A : Matrix (Fin 3) (Fin 3) ℝ) (v : Euclid3),
          TauCeti.PDE.matrixBilinearForm A 0 v = 0 := fun A _ ↦ by rw [map_zero]; rfl
      rw [indicator_of_mem hyH, hcomb0, h0]
      by_cases hyU : y ∈ (U : Set Euclid3)
      · have hyUH : y ∈ ((U ⊓ H : Opens Euclid3) : Set Euclid3) := ⟨hyU, hyH⟩
        have hg_eq : TauCeti.W1p.gradient
            (TauCeti.W1p.restrictL (inf_le_left : U ⊓ H ≤ U)
              (TauCeti.W1p.ofTestFunctionₗ volume U 2 ψφ)) y = 0 :=
          ((h2 hyUH).trans (h3 hyU)).trans ((hgrad_ψφ y).trans hcomb0)
        rw [indicator_of_mem hyUH, hg_eq, h0]
      · have hnot : y ∉ ((U ⊓ H : Opens Euclid3) : Set Euclid3) := fun h ↦ hyU h.1
        rw [indicator_of_notMem hnot]
  · have hnot : y ∉ ((U ⊓ H : Opens Euclid3) : Set Euclid3) := fun h ↦ hyH h.2
    rw [indicator_of_notMem hnot, indicator_of_notMem hyH]

private lemma localized_interface_term_eq {ψ : Euclid3 → ℝ}
    (hψ : ContDiff ℝ (∞ : ℕ∞ω) ψ) {N : ℝ} (hN : 0 ≤ N)
    (hψN : ∀ x : Euclid3, |ψ x| ≤ N) (hgradN : ∀ x : Euclid3, ‖∇ ψ x‖ ≤ N)
    {η : NsEuc2 → ℝ} (G_η : TauCeti.W1p (volume : Measure Euclid3) nsUpperHalf3 2)
    (hG_tr : halfSpaceTrace3 G_η =ᵐ[volume] η) (φ : 𝓓((⊤ : Opens Euclid3), ℝ)) :
    let G_loc : TauCeti.W1p (volume : Measure Euclid3) nsUpperHalf3 2 :=
      TauCeti.W1p.contDiffSMul ψ hψ hN (fun x _ ↦ hψN x) (fun x _ ↦ hgradN x) G_η
    let vφ : TauCeti.W1p (volume : Measure Euclid3) ⊤ 2 :=
      TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 φ
    ∫ y' : NsEuc2,
        η y' * (ψ (nsSplit3Equiv.symm (WithLp.toLp 2 (0, y'))) *
          φ (nsSplit3Equiv.symm (WithLp.toLp 2 (0, y')))) =
      -(∫ y in (nsUpperHalf3 : Set Euclid3),
        ⟪e2V, TauCeti.W1p.gradient vφ y⟫_ℝ * TauCeti.W1p.value G_loc y) -
      ∫ y in (nsUpperHalf3 : Set Euclid3),
        TauCeti.W1p.value vφ y * ⟪e2V, TauCeti.W1p.gradient G_loc y⟫_ℝ := by
  intro G_loc vφ
  have hgg := setIntegral_upperHalfSpace3_inner_e2_add G_loc vφ
  have htr :
      ∫ y' : NsEuc2, halfSpaceTrace3 G_loc y' * hyperplaneTrace3 vφ y' =
        ∫ y' : NsEuc2,
          η y' * (ψ (nsSplit3Equiv.symm (WithLp.toLp 2 (0, y'))) *
            φ (nsSplit3Equiv.symm (WithLp.toLp 2 (0, y')))) := by
    refine integral_congr_ae ?_
    filter_upwards [halfSpaceTrace3_contDiffSMul_ae hψ hN (fun x _ ↦ hψN x)
        (fun x _ ↦ hgradN x) G_η, hG_tr, hyperplaneTrace3_ofTestFunction_ae φ]
      with y' h1 h2 h3
    rw [h1, h2, h3]
    ring
  have hi1 : Integrable (fun y ↦ ⟪e2V, TauCeti.W1p.gradient vφ y⟫_ℝ *
      TauCeti.W1p.value G_loc y) (volume.restrict nsUpperHalf3) :=
    ((innerSL ℝ e2V).comp_memLp' ((Lp.memLp (TauCeti.W1p.gradient vφ)).mono_measure
      (Measure.restrict_mono (subset_univ _) le_rfl))).integrable_mul
        (Lp.memLp (TauCeti.W1p.value G_loc))
  have hi2 : Integrable (fun y ↦ TauCeti.W1p.value vφ y *
      ⟪e2V, TauCeti.W1p.gradient G_loc y⟫_ℝ) (volume.restrict nsUpperHalf3) :=
    ((Lp.memLp (TauCeti.W1p.value vφ)).mono_measure
      (Measure.restrict_mono (subset_univ _) le_rfl)).integrable_mul
      ((innerSL ℝ e2V).comp_memLp' (Lp.memLp (TauCeti.W1p.gradient G_loc)))
  rw [htr, integral_add hi1 hi2] at hgg
  linarith

private lemma integrable_clm_apply_of_memLp {H : Opens Euclid3}
    {B : Euclid3 → Euclid3 →L[ℝ] ℝ} {g : Euclid3 → Euclid3}
    (hB : Continuous B) (hBlp : MemLp B 2 (volume.restrict H))
    (hg : MemLp g 2 (volume.restrict H)) :
    Integrable (fun y ↦ B y (g y)) (volume.restrict H) := by
  have hmeas : AEStronglyMeasurable (fun y ↦ B y (g y)) (volume.restrict H) :=
    (ContinuousLinearMap.id ℝ (Euclid3 →L[ℝ] ℝ)).continuous₂.comp_aestronglyMeasurable
      (hB.aestronglyMeasurable.prodMk hg.aestronglyMeasurable)
  exact (hBlp.norm.integrable_mul hg.norm).mono' hmeas
    (Eventually.of_forall fun y ↦ ContinuousLinearMap.le_opNorm _ _)

private lemma pointwise_cutoff_bilinear_split (A : Matrix (Fin 3) (Fin 3) ℝ)
    (ψv φv uv : ℝ) (gφ gψ gu : Euclid3) :
    TauCeti.PDE.matrixBilinearForm A gφ (ψv • gu + uv • gψ) =
      TauCeti.PDE.matrixBilinearForm A (ψv • gφ + φv • gψ) gu -
      TauCeti.PDE.matrixBilinearForm A gψ gu * φv +
      ∑ k : Fin 3, ⟪EuclideanSpace.single k (1 : ℝ), gφ⟫_ℝ *
        (TauCeti.PDE.matrixBilinearForm A (EuclideanSpace.single k (1 : ℝ)) gψ * uv) := by
  have hsum_k :
      (∑ k : Fin 3, ⟪EuclideanSpace.single k (1 : ℝ), gφ⟫_ℝ *
          (TauCeti.PDE.matrixBilinearForm A (EuclideanSpace.single k (1 : ℝ)) gψ * uv)) =
        uv * TauCeti.PDE.matrixBilinearForm A gφ gψ := by
    have hrew : ∀ k : Fin 3,
        ⟪EuclideanSpace.single k (1 : ℝ), gφ⟫_ℝ *
          (TauCeti.PDE.matrixBilinearForm A (EuclideanSpace.single k (1 : ℝ)) gψ * uv) =
        uv * (⟪EuclideanSpace.single k (1 : ℝ), gφ⟫_ℝ *
          TauCeti.PDE.matrixBilinearForm A (EuclideanSpace.single k (1 : ℝ)) gψ) :=
      fun _ ↦ by ring
    simp_rw [hrew, ← Finset.mul_sum, ← matrixBilinearForm_eq_sum_inner]
  rw [hsum_k]
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
  ring

private lemma localized_energyFormH1_integrables {H : Opens Euclid3}
    {ψ : Euclid3 → ℝ} (hψ : ContDiff ℝ (∞ : ℕ∞ω) ψ) (hψc : HasCompactSupport ψ)
    {a' : Euclid3 → Matrix (Fin 3) (Fin 3) ℝ} {K' : ℝ≥0}
    (hK' : LipschitzWith K' fun x ↦ TauCeti.PDE.matrixBilinearForm (a' x))
    (u₀ : TauCeti.W1p (volume : Measure Euclid3) ⊤ 2)
    (vφ_H : TauCeti.W1p (volume : Measure Euclid3) H 2)
    (Fc_H : Fin 3 → TauCeti.W1p (volume : Measure Euclid3) H 2)
    (φ : 𝓓((⊤ : Opens Euclid3), ℝ)) :
    Integrable (fun y ↦ TauCeti.PDE.matrixBilinearForm (a' y)
          (ψ y • ∇ (φ : Euclid3 → ℝ) y + φ y • ∇ ψ y) (TauCeti.W1p.gradient u₀ y))
        (volume.restrict H) ∧
      Integrable (fun y ↦ TauCeti.PDE.matrixBilinearForm (a' y) (∇ ψ y)
          (TauCeti.W1p.gradient u₀ y) * φ y) (volume.restrict H) ∧
      ∀ k : Fin 3, Integrable (fun y ↦
        ⟪EuclideanSpace.single k 1, TauCeti.W1p.gradient vφ_H y⟫_ℝ *
          TauCeti.W1p.value (Fc_H k) y) (volume.restrict H) := by
  have hu₀g_lpH : MemLp (TauCeti.W1p.gradient u₀) 2 (volume.restrict H) :=
    (Lp.memLp (TauCeti.W1p.gradient u₀)).mono_measure
      (Measure.restrict_mono (subset_univ _) le_rfl)
  refine ⟨?_, ?_, ?_⟩
  · have hB : Continuous fun y ↦ TauCeti.PDE.matrixBilinearForm (a' y)
        (ψ y • ∇ (φ : Euclid3 → ℝ) y + φ y • ∇ ψ y) :=
      hK'.continuous.clm_apply
        ((hψ.continuous.smul (φ.contDiff.continuous_gradient (by simp))).add
          (φ.continuous.smul (hψ.continuous_gradient (by simp))))
    have hsupp : HasCompactSupport (fun y ↦ TauCeti.PDE.matrixBilinearForm (a' y)
        (ψ y • ∇ (φ : Euclid3 → ℝ) y + φ y • ∇ ψ y)) :=
      hψc.mono' fun y hy ↦ by_contra fun h ↦ hy (by
        simp [image_eq_zero_of_notMem_tsupport h, gradient_eq_zero_of_notMem_tsupport h])
    exact integrable_clm_apply_of_memLp hB
      ((hB.memLp_of_hasCompactSupport hsupp (p := 2) (μ := volume)).restrict H) hu₀g_lpH
  · have hB : Continuous fun y ↦
        φ y • TauCeti.PDE.matrixBilinearForm (a' y) (∇ ψ y) :=
      φ.continuous.smul (hK'.continuous.clm_apply (hψ.continuous_gradient (by simp)))
    have hBlp := (hB.memLp_of_hasCompactSupport φ.hasCompactSupport.smul_right
      (p := 2) (μ := volume)).restrict H
    exact (integrable_clm_apply_of_memLp hB hBlp hu₀g_lpH).congr
      (Eventually.of_forall fun y ↦ by simp [mul_comm])
  · intro k
    exact ((innerSL ℝ (EuclideanSpace.single k 1)).comp_memLp'
      (Lp.memLp (TauCeti.W1p.gradient vφ_H))).integrable_mul (Lp.memLp _)

private lemma localized_energyFormH1_split_core {H : Opens Euclid3}
    {ψ : Euclid3 → ℝ} (hψ : ContDiff ℝ (∞ : ℕ∞ω) ψ) (hψc : HasCompactSupport ψ)
    {a' : Euclid3 → Matrix (Fin 3) (Fin 3) ℝ} {K' : ℝ≥0}
    (hK' : LipschitzWith K' fun x ↦ TauCeti.PDE.matrixBilinearForm (a' x))
    (u₀ : TauCeti.W1p (volume : Measure Euclid3) ⊤ 2)
    (U_H vφ_H : TauCeti.W1p (volume : Measure Euclid3) H 2)
    (Fc_H : Fin 3 → TauCeti.W1p (volume : Measure Euclid3) H 2)
    (φ : 𝓓((⊤ : Opens Euclid3), ℝ))
    (hU_ae : ∀ᵐ y ∂volume.restrict H,
      TauCeti.W1p.gradient U_H y =
        ψ y • TauCeti.W1p.gradient u₀ y + TauCeti.W1p.value u₀ y • ∇ ψ y)
    (hvφ_ae : ∀ᵐ y ∂volume.restrict H,
      TauCeti.W1p.gradient vφ_H y = ∇ (φ : Euclid3 → ℝ) y)
    (h6 : ∀ᵐ y ∂volume.restrict H, ∀ k : Fin 3,
      TauCeti.W1p.value (Fc_H k) y =
        TauCeti.PDE.matrixBilinearForm (a' y) (EuclideanSpace.single k 1) (∇ ψ y) *
          TauCeti.W1p.value u₀ y) :
    TauCeti.PDE.energyFormH1 a' 0 0 U_H vφ_H =
      (∫ y in (H : Set Euclid3),
        TauCeti.PDE.matrixBilinearForm (a' y)
          (ψ y • ∇ (φ : Euclid3 → ℝ) y + φ y • ∇ ψ y)
          (TauCeti.W1p.gradient u₀ y)) -
      (∫ y in (H : Set Euclid3),
        TauCeti.PDE.matrixBilinearForm (a' y) (∇ ψ y) (TauCeti.W1p.gradient u₀ y) * φ y) +
      ∑ k : Fin 3, ∫ y in (H : Set Euclid3),
        ⟪EuclideanSpace.single k 1, TauCeti.W1p.gradient vφ_H y⟫_ℝ *
          TauCeti.W1p.value (Fc_H k) y := by
  obtain ⟨hI1, hI2, hIk⟩ := localized_energyFormH1_integrables hψ hψc hK' u₀ vφ_H Fc_H φ
  have hpt : ∀ᵐ y ∂volume.restrict H,
      TauCeti.PDE.matrixBilinearForm (a' y)
          (TauCeti.W1p.gradient vφ_H y) (TauCeti.W1p.gradient U_H y) =
        (TauCeti.PDE.matrixBilinearForm (a' y)
            (ψ y • ∇ (φ : Euclid3 → ℝ) y + φ y • ∇ ψ y)
            (TauCeti.W1p.gradient u₀ y) -
          TauCeti.PDE.matrixBilinearForm (a' y) (∇ ψ y) (TauCeti.W1p.gradient u₀ y) * φ y) +
        ∑ k : Fin 3, ⟪EuclideanSpace.single k (1 : ℝ), TauCeti.W1p.gradient vφ_H y⟫_ℝ *
          TauCeti.W1p.value (Fc_H k) y := by
    filter_upwards [hU_ae, hvφ_ae, h6] with y hUy hφy h6y
    have hsum :
        (∑ k : Fin 3, ⟪EuclideanSpace.single k (1 : ℝ), TauCeti.W1p.gradient vφ_H y⟫_ℝ *
            TauCeti.W1p.value (Fc_H k) y) =
          ∑ k : Fin 3, ⟪EuclideanSpace.single k (1 : ℝ), ∇ (φ : Euclid3 → ℝ) y⟫_ℝ *
            (TauCeti.PDE.matrixBilinearForm (a' y) (EuclideanSpace.single k (1 : ℝ)) (∇ ψ y) *
              TauCeti.W1p.value u₀ y) :=
      Finset.sum_congr rfl fun k _ ↦ by rw [hφy, h6y k]
    rw [hsum, hUy, hφy]
    exact pointwise_cutoff_bilinear_split (a' y) (ψ y) (φ y) (TauCeti.W1p.value u₀ y)
      (∇ (φ : Euclid3 → ℝ) y) (∇ ψ y) (TauCeti.W1p.gradient u₀ y)
  have hI12 : Integrable (fun y ↦
      TauCeti.PDE.matrixBilinearForm (a' y)
          (ψ y • ∇ (φ : Euclid3 → ℝ) y + φ y • ∇ ψ y)
          (TauCeti.W1p.gradient u₀ y) -
        TauCeti.PDE.matrixBilinearForm (a' y) (∇ ψ y) (TauCeti.W1p.gradient u₀ y) * φ y)
      (volume.restrict H) := hI1.sub hI2
  have hIsum : Integrable (fun y ↦
      ∑ k : Fin 3, ⟪EuclideanSpace.single k (1 : ℝ), TauCeti.W1p.gradient vφ_H y⟫_ℝ *
        TauCeti.W1p.value (Fc_H k) y) (volume.restrict H) :=
    integrable_finsetSum Finset.univ fun k _ ↦ hIk k
  calc TauCeti.PDE.energyFormH1 a' 0 0 U_H vφ_H
      = ∫ y in (H : Set Euclid3),
          TauCeti.PDE.matrixBilinearForm (a' y)
            (TauCeti.W1p.gradient vφ_H y) (TauCeti.W1p.gradient U_H y) :=
        TauCeti.PDE.energyFormH1_zero_zero_eq_setIntegral a' U_H vφ_H
    _ = ∫ y in (H : Set Euclid3),
          ((TauCeti.PDE.matrixBilinearForm (a' y)
              (ψ y • ∇ (φ : Euclid3 → ℝ) y + φ y • ∇ ψ y)
              (TauCeti.W1p.gradient u₀ y) -
            TauCeti.PDE.matrixBilinearForm (a' y) (∇ ψ y) (TauCeti.W1p.gradient u₀ y) * φ y) +
          ∑ k : Fin 3, ⟪EuclideanSpace.single k (1 : ℝ), TauCeti.W1p.gradient vφ_H y⟫_ℝ *
            TauCeti.W1p.value (Fc_H k) y) := integral_congr_ae hpt
    _ = _ := by
        rw [integral_add hI12 hIsum, integral_sub hI1 hI2,
          integral_finsetSum Finset.univ fun k _ ↦ hIk k]

private lemma localized_global_energyFormH1_split {U Wopen H : Opens Euclid3}
    (hWU : Wopen ≤ U) {ψ : Euclid3 → ℝ} (hψ : ContDiff ℝ (∞ : ℕ∞ω) ψ)
    (hψc : HasCompactSupport ψ) (hψs : tsupport ψ ⊆ (Wopen : Set Euclid3))
    {a' : Euclid3 → Matrix (Fin 3) (Fin 3) ℝ} {K' : ℝ≥0}
    (hK' : LipschitzWith K' fun x ↦ TauCeti.PDE.matrixBilinearForm (a' x))
    (u : TauCeti.W1p (volume : Measure Euclid3) U 2)
    (U_glob u₀ : TauCeti.W1p (volume : Measure Euclid3) ⊤ 2)
    (hU_grad : ∀ᵐ x ∂volume.restrict ((⊤ : Opens Euclid3) : Set Euclid3),
      TauCeti.W1p.gradient U_glob x = (Wopen : Set Euclid3).indicator
        (fun y ↦ ψ y • TauCeti.W1p.gradient (TauCeti.W1p.restrictL hWU u) y +
          TauCeti.W1p.value (TauCeti.W1p.restrictL hWU u) y • ∇ ψ y) x)
    (hu₀_eq : ∀ᵐ x ∂(volume : Measure Euclid3), x ∈ tsupport ψ →
      TauCeti.W1p.value u₀ x = TauCeti.W1p.value u x ∧
      TauCeti.W1p.gradient u₀ x = TauCeti.W1p.gradient u x)
    (Fc : Fin 3 → TauCeti.W1p (volume : Measure Euclid3) ⊤ 2)
    (hFc : ∀ k : Fin 3, TauCeti.W1p.value (Fc k) =ᵐ[
      volume.restrict ((⊤ : Opens Euclid3) : Set Euclid3)]
      fun x ↦ TauCeti.PDE.matrixBilinearForm (a' x) (EuclideanSpace.single k 1)
        (∇ ψ x) * TauCeti.W1p.value u₀ x)
    (φ : 𝓓((⊤ : Opens Euclid3), ℝ)) :
    let vφ : TauCeti.W1p (volume : Measure Euclid3) ⊤ 2 :=
      TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 φ
    TauCeti.PDE.energyFormH1 a' 0 0
        (TauCeti.W1p.restrictL (le_top : H ≤ ⊤) U_glob)
        (TauCeti.W1p.restrictL (le_top : H ≤ ⊤) vφ) =
      (∫ y in (H : Set Euclid3),
        TauCeti.PDE.matrixBilinearForm (a' y)
          (ψ y • ∇ (φ : Euclid3 → ℝ) y + φ y • ∇ ψ y)
          (TauCeti.W1p.gradient u₀ y)) -
      (∫ y in (H : Set Euclid3),
        TauCeti.PDE.matrixBilinearForm (a' y) (∇ ψ y) (TauCeti.W1p.gradient u₀ y) * φ y) +
      ∑ k : Fin 3, ∫ y in (H : Set Euclid3),
        ⟪EuclideanSpace.single k 1,
          TauCeti.W1p.gradient (TauCeti.W1p.restrictL (le_top : H ≤ ⊤) vφ) y⟫_ℝ *
          TauCeti.W1p.value (TauCeti.W1p.restrictL (le_top : H ≤ ⊤) (Fc k)) y := by
  intro vφ
  have hφ_g :
      (TauCeti.gradientTestFunctionLp (mu := volume) 2 φ : Euclid3 → Euclid3) =ᵐ[volume]
        ∇ (φ : Euclid3 → ℝ) :=
    ae_of_ae_restrict_top (TauCeti.gradientTestFunctionLp_apply_ae (mu := volume) 2 φ)
  have h7 : ∀ᵐ y ∂volume.restrict H, y ∈ (Wopen : Set Euclid3) →
      TauCeti.W1p.value (TauCeti.W1p.restrictL hWU u) y = TauCeti.W1p.value u y ∧
      TauCeti.W1p.gradient (TauCeti.W1p.restrictL hWU u) y = TauCeti.W1p.gradient u y :=
    ae_restrict_of_ae ((ae_restrict_iff' Wopen.isOpen.measurableSet).1
      ((TauCeti.W1p.value_restrictL_ae hWU u).and (TauCeti.W1p.gradient_restrictL_ae hWU u)))
  have hU_ae : ∀ᵐ y ∂volume.restrict H,
      TauCeti.W1p.gradient (TauCeti.W1p.restrictL (le_top : H ≤ ⊤) U_glob) y =
        ψ y • TauCeti.W1p.gradient u₀ y + TauCeti.W1p.value u₀ y • ∇ ψ y := by
    filter_upwards [TauCeti.W1p.gradient_restrictL_ae (le_top : H ≤ ⊤) U_glob,
      ae_restrict_of_ae_restrict_of_subset (subset_univ (H : Set Euclid3)) hU_grad,
      ae_restrict_of_ae hu₀_eq (s := (H : Set Euclid3)), h7] with y h1 h2 h5y h7y
    rw [h1, h2]
    by_cases hyψ : y ∈ tsupport ψ
    · have hyW : y ∈ (Wopen : Set Euclid3) := hψs hyψ
      rw [indicator_of_mem hyW, (h7y hyW).1, (h7y hyW).2, (h5y hyψ).1, (h5y hyψ).2]
    · have hψ0 : ψ y = 0 := image_eq_zero_of_notMem_tsupport hyψ
      have hgψ0 : ∇ ψ y = 0 := gradient_eq_zero_of_notMem_tsupport hyψ
      rw [hψ0, hgψ0, zero_smul, smul_zero, add_zero]
      by_cases hyW : y ∈ (Wopen : Set Euclid3)
      · rw [indicator_of_mem hyW, hψ0, hgψ0, zero_smul, smul_zero, add_zero]
      · exact indicator_of_notMem hyW _
  have hvφ_ae : ∀ᵐ y ∂volume.restrict H,
      TauCeti.W1p.gradient (TauCeti.W1p.restrictL (le_top : H ≤ ⊤) vφ) y =
        ∇ (φ : Euclid3 → ℝ) y := by
    have h2 := TauCeti.W1p.gradient_restrictL_ae (le_top : H ≤ ⊤) vφ
    have hvφ_grad : TauCeti.W1p.gradient vφ =
        TauCeti.gradientTestFunctionLp (mu := volume) 2 φ :=
      TauCeti.W1p.gradient_ofTestFunctionₗ φ
    rw [hvφ_grad] at h2
    filter_upwards [h2, ae_restrict_of_ae hφ_g (s := (H : Set Euclid3))] with y ha hb
    exact ha.trans hb
  have h6 : ∀ᵐ y ∂volume.restrict H, ∀ k : Fin 3,
      TauCeti.W1p.value (TauCeti.W1p.restrictL (le_top : H ≤ ⊤) (Fc k)) y =
        TauCeti.PDE.matrixBilinearForm (a' y) (EuclideanSpace.single k 1) (∇ ψ y) *
          TauCeti.W1p.value u₀ y :=
    ae_all_iff.2 fun k ↦ by
      filter_upwards [TauCeti.W1p.value_restrictL_ae (le_top : H ≤ ⊤) (Fc k),
        ae_restrict_of_ae_restrict_of_subset (subset_univ (H : Set Euclid3)) (hFc k)]
        with y ha hb
      exact ha.trans hb
  exact localized_energyFormH1_split_core hψ hψc hK' u₀
    (TauCeti.W1p.restrictL (le_top : H ≤ ⊤) U_glob)
    (TauCeti.W1p.restrictL (le_top : H ≤ ⊤) vφ)
    (fun k ↦ TauCeti.W1p.restrictL (le_top : H ≤ ⊤) (Fc k)) φ hU_ae hvφ_ae h6

private lemma localized_g_integral_split
    {a'P a'M : Euclid3 → Matrix (Fin 3) (Fin 3) ℝ} {ψ : Euclid3 → ℝ}
    (u₀ : TauCeti.W1p (volume : Measure Euclid3) ⊤ 2)
    (G_loc : TauCeti.W1p (volume : Measure Euclid3) nsUpperHalf3 2)
    {g1_fn : Euclid3 → ℝ}
    (hg1_lp : MemLp g1_fn 2 (volume.restrict ((⊤ : Opens Euclid3) : Set Euclid3)))
    (hg2_lp : MemLp ((nsUpperHalf3 : Set Euclid3).indicator (fun x ↦
      TauCeti.PDE.matrixBilinearForm (a'P x) (∇ ψ x) (TauCeti.W1p.gradient u₀ x))) 2
      (volume.restrict ((⊤ : Opens Euclid3) : Set Euclid3)))
    (hg3_lp : MemLp ((nsLowerHalf3 : Set Euclid3).indicator (fun x ↦
      TauCeti.PDE.matrixBilinearForm (a'M x) (∇ ψ x) (TauCeti.W1p.gradient u₀ x))) 2
      (volume.restrict ((⊤ : Opens Euclid3) : Set Euclid3)))
    (hg4_lp : MemLp ((nsUpperHalf3 : Set Euclid3).indicator (fun x ↦
      ⟪e2V, TauCeti.W1p.gradient G_loc x⟫_ℝ)) 2
      (volume.restrict ((⊤ : Opens Euclid3) : Set Euclid3)))
    (φ : 𝓓((⊤ : Opens Euclid3), ℝ)) :
    let g : Lp ℝ 2 (volume.restrict ((⊤ : Opens Euclid3) : Set Euclid3)) :=
      hg1_lp.toLp g1_fn - hg2_lp.toLp _ - hg3_lp.toLp _ - hg4_lp.toLp _
    let vφ : TauCeti.W1p (volume : Measure Euclid3) ⊤ 2 :=
      TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 φ
    ∫ y in ((⊤ : Opens Euclid3) : Set Euclid3), g y * TauCeti.W1p.value vφ y =
      (∫ y in ((⊤ : Opens Euclid3) : Set Euclid3), g1_fn y * φ y) -
      (∫ y in (nsUpperHalf3 : Set Euclid3),
        TauCeti.PDE.matrixBilinearForm (a'P y) (∇ ψ y) (TauCeti.W1p.gradient u₀ y) * φ y) -
      (∫ y in (nsLowerHalf3 : Set Euclid3),
        TauCeti.PDE.matrixBilinearForm (a'M y) (∇ ψ y) (TauCeti.W1p.gradient u₀ y) * φ y) -
      (∫ y in (nsUpperHalf3 : Set Euclid3),
        TauCeti.W1p.value vφ y * ⟪e2V, TauCeti.W1p.gradient G_loc y⟫_ℝ) := by
  intro g vφ
  have hφ_v : (TauCeti.testFunctionLp (mu := volume) 2 φ : Euclid3 → ℝ) =ᵐ[volume]
      (φ : Euclid3 → ℝ) :=
    ae_of_ae_restrict_top (TauCeti.testFunctionLp_apply_ae (mu := volume) 2 φ)
  have hφ_top : MemLp (φ : Euclid3 → ℝ) 2
      (volume.restrict ((⊤ : Opens Euclid3) : Set Euclid3)) := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using
      φ.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport
  let f2 : Euclid3 → ℝ := (nsUpperHalf3 : Set Euclid3).indicator (fun x ↦
    TauCeti.PDE.matrixBilinearForm (a'P x) (∇ ψ x) (TauCeti.W1p.gradient u₀ x))
  let f3 : Euclid3 → ℝ := (nsLowerHalf3 : Set Euclid3).indicator (fun x ↦
    TauCeti.PDE.matrixBilinearForm (a'M x) (∇ ψ x) (TauCeti.W1p.gradient u₀ x))
  let f4 : Euclid3 → ℝ := (nsUpperHalf3 : Set Euclid3).indicator (fun x ↦
    ⟪e2V, TauCeti.W1p.gradient G_loc x⟫_ℝ)
  have hi1 : Integrable (fun y ↦ g1_fn y * φ y)
      (volume.restrict ((⊤ : Opens Euclid3) : Set Euclid3)) := hg1_lp.integrable_mul hφ_top
  have hi2 : Integrable (fun y ↦ f2 y * φ y)
      (volume.restrict ((⊤ : Opens Euclid3) : Set Euclid3)) := hg2_lp.integrable_mul hφ_top
  have hi3 : Integrable (fun y ↦ f3 y * φ y)
      (volume.restrict ((⊤ : Opens Euclid3) : Set Euclid3)) := hg3_lp.integrable_mul hφ_top
  have hi4 : Integrable (fun y ↦ f4 y * φ y)
      (volume.restrict ((⊤ : Opens Euclid3) : Set Euclid3)) := hg4_lp.integrable_mul hφ_top
  have hi12 : Integrable (fun y ↦ g1_fn y * φ y - f2 y * φ y)
      (volume.restrict ((⊤ : Opens Euclid3) : Set Euclid3)) := hi1.sub hi2
  have hi123 : Integrable (fun y ↦ g1_fn y * φ y - f2 y * φ y - f3 y * φ y)
      (volume.restrict ((⊤ : Opens Euclid3) : Set Euclid3)) := hi12.sub hi3
  have hEq1 :
      ∫ y in ((⊤ : Opens Euclid3) : Set Euclid3), g y * TauCeti.W1p.value vφ y =
        (∫ y in ((⊤ : Opens Euclid3) : Set Euclid3), g1_fn y * φ y) -
        (∫ y in ((⊤ : Opens Euclid3) : Set Euclid3), f2 y * φ y) -
        (∫ y in ((⊤ : Opens Euclid3) : Set Euclid3), f3 y * φ y) -
        (∫ y in ((⊤ : Opens Euclid3) : Set Euclid3), f4 y * φ y) := by
    rw [← integral_sub hi1 hi2, ← integral_sub hi12 hi3, ← integral_sub hi123 hi4]
    refine integral_congr_ae ?_
    have hφv' : TauCeti.W1p.value vφ =ᵐ[volume.restrict ((⊤ : Opens Euclid3) : Set Euclid3)]
        (φ : Euclid3 → ℝ) := by
      rw [TauCeti.W1p.value_ofTestFunctionₗ]
      exact ae_restrict_top_of_ae hφ_v
    filter_upwards [
      Lp.coeFn_sub (hg1_lp.toLp g1_fn - hg2_lp.toLp f2 - hg3_lp.toLp f3) (hg4_lp.toLp f4),
      Lp.coeFn_sub (hg1_lp.toLp g1_fn - hg2_lp.toLp f2) (hg3_lp.toLp f3),
      Lp.coeFn_sub (hg1_lp.toLp g1_fn) (hg2_lp.toLp f2),
      hg1_lp.coeFn_toLp, hg2_lp.coeFn_toLp, hg3_lp.coeFn_toLp, hg4_lp.coeFn_toLp, hφv']
      with y hs3 hs2 hs1 h1 h2 h3 h4 hv
    simp only [g, Pi.sub_apply] at hs3 hs2 hs1 ⊢
    rw [hs3, hs2, hs1, h1, h2, h3, h4, hv]
    ring
  have h2 : ∫ y in ((⊤ : Opens Euclid3) : Set Euclid3), f2 y * φ y =
      ∫ y in (nsUpperHalf3 : Set Euclid3),
        TauCeti.PDE.matrixBilinearForm (a'P y) (∇ ψ y) (TauCeti.W1p.gradient u₀ y) * φ y := by
    rw [setIntegral_top_eq_integral, ← integral_indicator nsUpperHalf3.isOpen.measurableSet]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    by_cases hy : y ∈ (nsUpperHalf3 : Set Euclid3) <;> simp [f2, hy]
  have h3 : ∫ y in ((⊤ : Opens Euclid3) : Set Euclid3), f3 y * φ y =
      ∫ y in (nsLowerHalf3 : Set Euclid3),
        TauCeti.PDE.matrixBilinearForm (a'M y) (∇ ψ y) (TauCeti.W1p.gradient u₀ y) * φ y := by
    rw [setIntegral_top_eq_integral, ← integral_indicator nsLowerHalf3.isOpen.measurableSet]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    by_cases hy : y ∈ (nsLowerHalf3 : Set Euclid3) <;> simp [f3, hy]
  have h4 : ∫ y in ((⊤ : Opens Euclid3) : Set Euclid3), f4 y * φ y =
      ∫ y in (nsUpperHalf3 : Set Euclid3),
        TauCeti.W1p.value vφ y * ⟪e2V, TauCeti.W1p.gradient G_loc y⟫_ℝ := by
    rw [setIntegral_top_eq_integral, ← integral_indicator nsUpperHalf3.isOpen.measurableSet]
    refine integral_congr_ae ?_
    filter_upwards [hφ_v] with y hy
    by_cases hyH : y ∈ (nsUpperHalf3 : Set Euclid3)
    · simp only [f4, indicator_of_mem hyH]
      rw [TauCeti.W1p.value_ofTestFunctionₗ, hy, mul_comm]
    · simp only [f4, indicator_of_notMem hyH, zero_mul]
  rw [hEq1, h2, h3, h4]

private lemma localized_FP2_integral_sub
    (v : TauCeti.W1p (volume : Measure Euclid3) nsUpperHalf3 2)
    (w₁ w₂ : TauCeti.W1p (volume : Measure Euclid3) nsUpperHalf3 2) :
    ∫ y in (nsUpperHalf3 : Set Euclid3),
        ⟪EuclideanSpace.single (2 : Fin 3) 1, TauCeti.W1p.gradient v y⟫_ℝ *
          TauCeti.W1p.value (w₁ - w₂) y =
      (∫ y in (nsUpperHalf3 : Set Euclid3),
        ⟪EuclideanSpace.single (2 : Fin 3) 1, TauCeti.W1p.gradient v y⟫_ℝ *
          TauCeti.W1p.value w₁ y) -
      ∫ y in (nsUpperHalf3 : Set Euclid3),
        ⟪EuclideanSpace.single (2 : Fin 3) 1, TauCeti.W1p.gradient v y⟫_ℝ *
          TauCeti.W1p.value w₂ y := by
  have hi1 : Integrable (fun y ↦
        ⟪EuclideanSpace.single (2 : Fin 3) 1, TauCeti.W1p.gradient v y⟫_ℝ *
          TauCeti.W1p.value w₁ y) (volume.restrict (nsUpperHalf3 : Set Euclid3)) :=
    ((innerSL ℝ (EuclideanSpace.single (2 : Fin 3) 1)).comp_memLp'
      (Lp.memLp (TauCeti.W1p.gradient v))).integrable_mul (Lp.memLp (TauCeti.W1p.value w₁))
  have hi2 : Integrable (fun y ↦
        ⟪EuclideanSpace.single (2 : Fin 3) 1, TauCeti.W1p.gradient v y⟫_ℝ *
          TauCeti.W1p.value w₂ y) (volume.restrict (nsUpperHalf3 : Set Euclid3)) :=
    ((innerSL ℝ (EuclideanSpace.single (2 : Fin 3) 1)).comp_memLp'
      (Lp.memLp (TauCeti.W1p.gradient v))).integrable_mul (Lp.memLp (TauCeti.W1p.value w₂))
  rw [← integral_sub hi1 hi2]
  refine integral_congr_ae ?_
  have hval_sub :
      TauCeti.W1p.value (w₁ - w₂) = TauCeti.W1p.value w₁ - TauCeti.W1p.value w₂ := by
    rw [← TauCeti.W1p.valueL_apply, map_sub, TauCeti.W1p.valueL_apply, TauCeti.W1p.valueL_apply]
  have hval_ae : (TauCeti.W1p.value (w₁ - w₂) : Euclid3 → ℝ) =ᵐ[
      volume.restrict (nsUpperHalf3 : Set Euclid3)]
      fun y ↦ TauCeti.W1p.value w₁ y - TauCeti.W1p.value w₂ y := by
    rw [hval_sub]
    exact Lp.coeFn_sub _ _
  filter_upwards [hval_ae] with y hy
  rw [hy, mul_sub]

private lemma localized_FP_sum_split_aux
    (v : TauCeti.W1p (volume : Measure Euclid3) nsUpperHalf3 2)
    (FP FcH : Fin 3 → TauCeti.W1p (volume : Measure Euclid3) nsUpperHalf3 2)
    (G : TauCeti.W1p (volume : Measure Euclid3) nsUpperHalf3 2)
    (h0 : FP 0 = FcH 0) (h1 : FP 1 = FcH 1) (h2 : FP 2 = FcH 2 - G) :
    (∑ k : Fin 3, ∫ y in (nsUpperHalf3 : Set Euclid3),
      ⟪EuclideanSpace.single k 1, TauCeti.W1p.gradient v y⟫_ℝ *
        TauCeti.W1p.value (FP k) y) =
      (∑ k : Fin 3, ∫ y in (nsUpperHalf3 : Set Euclid3),
        ⟪EuclideanSpace.single k 1, TauCeti.W1p.gradient v y⟫_ℝ *
          TauCeti.W1p.value (FcH k) y) -
      ∫ y in (nsUpperHalf3 : Set Euclid3),
        ⟪EuclideanSpace.single (2 : Fin 3) 1, TauCeti.W1p.gradient v y⟫_ℝ *
          TauCeti.W1p.value G y := by
  simp only [Fin.sum_univ_three]
  rw [h0, h1, h2, localized_FP2_integral_sub v (FcH 2) G]
  ring

private lemma localized_FP_sum_split
    (FcP : Fin 3 → TauCeti.W1p (volume : Measure Euclid3) ⊤ 2)
    (G_loc : TauCeti.W1p (volume : Measure Euclid3) nsUpperHalf3 2)
    (vφ : TauCeti.W1p (volume : Measure Euclid3) ⊤ 2) :
    let RP := TauCeti.W1p.restrictL (mu := (volume : Measure Euclid3)) (p := 2)
      (le_top : nsUpperHalf3 ≤ ⊤)
    let FP : Fin 3 → TauCeti.W1p (volume : Measure Euclid3) nsUpperHalf3 2 :=
      fun k ↦ RP (FcP k) - if k = 2 then G_loc else 0
    (∑ k : Fin 3, ∫ y in (nsUpperHalf3 : Set Euclid3),
      ⟪EuclideanSpace.single k 1, TauCeti.W1p.gradient (RP vφ) y⟫_ℝ *
        TauCeti.W1p.value (FP k) y) =
      (∑ k : Fin 3, ∫ y in (nsUpperHalf3 : Set Euclid3),
        ⟪EuclideanSpace.single k 1, TauCeti.W1p.gradient (RP vφ) y⟫_ℝ *
          TauCeti.W1p.value (RP (FcP k)) y) -
      ∫ y in (nsUpperHalf3 : Set Euclid3),
        ⟪e2V, TauCeti.W1p.gradient vφ y⟫_ℝ * TauCeti.W1p.value G_loc y := by
  intro RP FP
  have hmain := localized_FP_sum_split_aux (RP vφ) FP (fun k ↦ RP (FcP k)) G_loc
    (by simp [FP]) (by simp [FP]) (by simp [FP])
  have hgrad_e2 :
      ∫ y in (nsUpperHalf3 : Set Euclid3),
          ⟪EuclideanSpace.single (2 : Fin 3) 1, TauCeti.W1p.gradient (RP vφ) y⟫_ℝ *
            TauCeti.W1p.value G_loc y =
        ∫ y in (nsUpperHalf3 : Set Euclid3),
          ⟪e2V, TauCeti.W1p.gradient vφ y⟫_ℝ * TauCeti.W1p.value G_loc y := by
    refine integral_congr_ae ?_
    filter_upwards [TauCeti.W1p.gradient_restrictL_ae (le_top : nsUpperHalf3 ≤ ⊤) vφ]
      with y hy
    rw [hy, e2Vec_def]
  exact hmain.trans (congrArg _ hgrad_e2)

private lemma local_shift_lowerOrder_eq {U V Wopen H : Opens Euclid3}
    (hWU : Wopen ≤ U) (hVW : closure (V : Set Euclid3) ⊆ (Wopen : Set Euclid3))
    (hVU : closure (V : Set Euclid3) ⊆ (U : Set Euclid3))
    {ψ : Euclid3 → ℝ} (hψ1 : closure (V : Set Euclid3) ⊆ interior {x | ψ x = 1})
    (u : TauCeti.W1p (volume : Measure Euclid3) U 2)
    (U_glob : TauCeti.W1p (volume : Measure Euclid3) ⊤ 2)
    (hU_val : ∀ᵐ x ∂volume.restrict ((⊤ : Opens Euclid3) : Set Euclid3),
      TauCeti.W1p.value U_glob x =
        (Wopen : Set Euclid3).indicator
          (fun y ↦ ψ y * TauCeti.W1p.value (TauCeti.W1p.restrictL hWU u) y) x)
    (W_H : TauCeti.Wkp (volume : Measure Euclid3) H 2 2)
    (hlo : TauCeti.Wkp.lowerOrder 1 W_H = TauCeti.W1p.restrictL (le_top : H ≤ ⊤) U_glob) :
    TauCeti.Wkp.lowerOrder 1 (TauCeti.Wkp.restrictL (inf_le_right : V ⊓ H ≤ H) 2 W_H) =
      TauCeti.W1p.restrictL
        (inf_le_left.trans (SetLike.coe_subset_coe.mp (subset_closure.trans hVU))) u := by
  refine TauCeti.W1p.ext_value (Lp.ext ?_)
  have hVW' : ((V ⊓ H : Opens Euclid3) : Set Euclid3) ⊆ (Wopen : Set Euclid3) :=
    fun x hx ↦ hVW (subset_closure hx.1)
  have hWH_val : TauCeti.Wkp.value 2 W_H =
      TauCeti.W1p.value (TauCeti.W1p.restrictL (le_top : H ≤ ⊤) U_glob) := by
    rw [← TauCeti.Wkp.value_lowerOrder_one W_H, hlo]
  have hlo_val : TauCeti.W1p.value
      (TauCeti.Wkp.lowerOrder 1 (TauCeti.Wkp.restrictL (inf_le_right : V ⊓ H ≤ H) 2 W_H)) =
      TauCeti.Wkp.value 2 (TauCeti.Wkp.restrictL (inf_le_right : V ⊓ H ≤ H) 2 W_H) :=
    TauCeti.Wkp.value_lowerOrder_one _
  filter_upwards [
    TauCeti.Wkp.value_restrictL_ae (inf_le_right : V ⊓ H ≤ H) 2 W_H,
    ae_restrict_of_ae_restrict_of_subset
      (SetLike.coe_subset_coe.mpr (inf_le_right : V ⊓ H ≤ H))
      (TauCeti.W1p.value_restrictL_ae (le_top : H ≤ ⊤) U_glob),
    ae_restrict_of_ae_restrict_of_subset (subset_univ _) hU_val,
    ae_restrict_of_ae_restrict_of_subset hVW' (TauCeti.W1p.value_restrictL_ae hWU u),
    TauCeti.W1p.value_restrictL_ae
      (inf_le_left.trans (SetLike.coe_subset_coe.mp (subset_closure.trans hVU))) u,
    ae_restrict_mem (V ⊓ H).isOpen.measurableSet] with x h1 h2 h3 h4 h5 hx
  have hψx : ψ x = 1 := interior_subset (hψ1 (subset_closure hx.1))
  rw [hlo_val, h1, hWH_val, h2, h3, indicator_of_mem (hVW' hx), hψx, one_mul, h4, h5]

private lemma memLp_indicator_restrict_top {s : Set Euclid3} (hs : MeasurableSet s)
    {g : Euclid3 → ℝ} (hg : MemLp g 2 (volume.restrict s)) :
    MemLp (s.indicator g) 2 (volume.restrict ((⊤ : Opens Euclid3) : Set Euclid3)) := by
  rw [Opens.coe_top, Measure.restrict_univ, memLp_indicator_iff_restrict hs.nullMeasurableSet]
  exact hg

/-- Local flat-interface piecewise-$W^{2,2}$ shift predicate on `V ⊆ U`. -/
private def FlatInterfaceLocalShift {U V : Opens Euclid3}
    (aP aM : Euclid3 → Matrix (Fin 3) (Fin 3) ℝ)
    (hVU : closure (V : Set Euclid3) ⊆ (U : Set Euclid3)) (C : ℝ) : Prop :=
  ∀ (f : Lp ℝ 2 ((volume : Measure Euclid3).restrict U)) (η : NsEuc2 → ℝ),
    MemLp η 2 (volume : Measure NsEuc2) →
    gagliardoSeminorm 2 (1 / 2) 2 univ (volume : Measure NsEuc2) η < (∞ : ℝ≥0∞) →
    ∀ (u : TauCeti.W1p (volume : Measure Euclid3) U 2),
      (∀ φ : 𝓓(U, ℝ),
        TauCeti.PDE.energyFormH1 aP 0 0
            (TauCeti.W1p.restrictL (inf_le_left : U ⊓ nsUpperHalf3 ≤ U) u)
            (TauCeti.W1p.restrictL (inf_le_left : U ⊓ nsUpperHalf3 ≤ U)
              (TauCeti.W1p.ofTestFunctionₗ volume U 2 φ)) +
          TauCeti.PDE.energyFormH1 aM 0 0
            (TauCeti.W1p.restrictL (inf_le_left : U ⊓ nsLowerHalf3 ≤ U) u)
            (TauCeti.W1p.restrictL (inf_le_left : U ⊓ nsLowerHalf3 ≤ U)
              (TauCeti.W1p.ofTestFunctionₗ volume U 2 φ)) =
          (∫ y in (U : Set Euclid3), f y * φ y) +
          ∫ y' : NsEuc2,
            η y' * φ (nsSplit3Equiv.symm (WithLp.toLp 2 (0, y')))) →
      ∃ (WP : TauCeti.Wkp (volume : Measure Euclid3) (V ⊓ nsUpperHalf3) 2 2)
        (WM : TauCeti.Wkp (volume : Measure Euclid3) (V ⊓ nsLowerHalf3) 2 2),
        TauCeti.Wkp.lowerOrder 1 WP =
          TauCeti.W1p.restrictL
            (inf_le_left.trans (SetLike.coe_subset_coe.mp (subset_closure.trans hVU))) u ∧
        TauCeti.Wkp.lowerOrder 1 WM =
          TauCeti.W1p.restrictL
            (inf_le_left.trans (SetLike.coe_subset_coe.mp (subset_closure.trans hVU))) u ∧
        ‖WP‖ + ‖WM‖ ≤
          C * (‖f‖ + ‖u‖ + (eLpNorm η 2 (volume : Measure NsEuc2)).toReal +
            (gagliardoSeminorm 2 (1 / 2) 2 univ (volume : Measure NsEuc2) η).toReal)

/-- **Quantitative local flat-interface piecewise-$H^2$ shift.** On an open neighborhood `U` of
a compact closure `closure V ⊆ U` crossing `{y₂ = 0}`, with uniformly elliptic Lipschitz
coefficients `aP` on `U ∩ ℝ³_+` and `aM` on `U ∩ ℝ³_-`, there exists `C ≥ 0` independent
of `(f, η, u)` such that every weak transmission solution `u ∈ H¹(U)` with volume datum
`f ∈ L²(U)` and interface jump `η ∈ H^{1/2}(ℝ²)` restricts to
`WP ∈ W^{2,2}(V ∩ ℝ³_+)` and `WM ∈ W^{2,2}(V ∩ ℝ³_-)` satisfying
`‖WP‖ + ‖WM‖ ≤ C * (‖f‖ + ‖u‖ + ‖η‖_{L²} + [η]_{H^{1/2}})`. -/
theorem exists_flatInterface_local_wkp_two_shift {U V : Opens Euclid3}
    {aP aM : Euclid3 → Matrix (Fin 3) (Fin 3) ℝ} {lam Lam : ℝ} {KP KM : ℝ≥0}
    (haP : TauCeti.PDE.UniformlyEllipticOn
      ((U : Set Euclid3) ∩ (nsUpperHalf3 : Set Euclid3)) aP lam Lam)
    (haM : TauCeti.PDE.UniformlyEllipticOn
      ((U : Set Euclid3) ∩ (nsLowerHalf3 : Set Euclid3)) aM lam Lam)
    (hKP : LipschitzOnWith KP (fun x ↦ TauCeti.PDE.matrixBilinearForm (aP x))
      ((U : Set Euclid3) ∩ (nsUpperHalf3 : Set Euclid3)))
    (hKM : LipschitzOnWith KM (fun x ↦ TauCeti.PDE.matrixBilinearForm (aM x))
      ((U : Set Euclid3) ∩ (nsLowerHalf3 : Set Euclid3)))
    (hV : IsCompact (closure (V : Set Euclid3)))
    (hVU : closure (V : Set Euclid3) ⊆ (U : Set Euclid3)) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (f : Lp ℝ 2 ((volume : Measure Euclid3).restrict U))
        (η : NsEuc2 → ℝ),
        MemLp η 2 (volume : Measure NsEuc2) →
        gagliardoSeminorm 2 (1 / 2) 2 univ (volume : Measure NsEuc2) η < (∞ : ℝ≥0∞) →
        ∀ (u : TauCeti.W1p (volume : Measure Euclid3) U 2),
          (∀ φ : 𝓓(U, ℝ),
            TauCeti.PDE.energyFormH1 aP 0 0
                (TauCeti.W1p.restrictL (inf_le_left : U ⊓ nsUpperHalf3 ≤ U) u)
                (TauCeti.W1p.restrictL (inf_le_left : U ⊓ nsUpperHalf3 ≤ U)
                  (TauCeti.W1p.ofTestFunctionₗ volume U 2 φ)) +
              TauCeti.PDE.energyFormH1 aM 0 0
                (TauCeti.W1p.restrictL (inf_le_left : U ⊓ nsLowerHalf3 ≤ U) u)
                (TauCeti.W1p.restrictL (inf_le_left : U ⊓ nsLowerHalf3 ≤ U)
                  (TauCeti.W1p.ofTestFunctionₗ volume U 2 φ)) =
              (∫ y in (U : Set Euclid3), f y * φ y) +
              ∫ y' : NsEuc2,
                η y' * φ (nsSplit3Equiv.symm (WithLp.toLp 2 (0, y')))) →
          ∃ (WP : TauCeti.Wkp (volume : Measure Euclid3) (V ⊓ nsUpperHalf3) 2 2)
            (WM : TauCeti.Wkp (volume : Measure Euclid3) (V ⊓ nsLowerHalf3) 2 2),
            TauCeti.Wkp.lowerOrder 1 WP =
              TauCeti.W1p.restrictL
                (inf_le_left.trans (SetLike.coe_subset_coe.mp (subset_closure.trans hVU))) u ∧
            TauCeti.Wkp.lowerOrder 1 WM =
              TauCeti.W1p.restrictL
                (inf_le_left.trans (SetLike.coe_subset_coe.mp (subset_closure.trans hVU))) u ∧
            ‖WP‖ + ‖WM‖ ≤
              C * (‖f‖ + ‖u‖ + (eLpNorm η 2 (volume : Measure NsEuc2)).toReal +
                (gagliardoSeminorm 2 (1 / 2) 2 univ (volume : Measure NsEuc2) η).toReal) := by
  change ∃ C : ℝ, 0 ≤ C ∧ FlatInterfaceLocalShift aP aM hVU C
  choose a'P K'P M'P WP hVWP hWPU ha'P hK'P hM'P haa'P using
    haP.exists_lipschitzWith_eqOn_inter (T := (nsUpperHalf3 : Set Euclid3)) hKP
      (by rw [inter_comm]) hV hVU
  choose a'M K'M M'M WM hVWM hWMU ha'M hK'M hM'M haa'M using
    haM.exists_lipschitzWith_eqOn_inter (T := (nsLowerHalf3 : Set Euclid3)) hKM
      (by rw [inter_comm]) hV hVU
  let Wopen : Opens Euclid3 := WP ⊓ WM
  have hVW : closure (V : Set Euclid3) ⊆ (Wopen : Set Euclid3) :=
    subset_inter hVWP hVWM
  have hWU : Wopen ≤ U := inf_le_left.trans hWPU
  have hWU' : (Wopen : Set Euclid3) ⊆ (U : Set Euclid3) := SetLike.coe_subset_coe.mpr hWU
  choose ψ N hψ _ hψ1 hψc hψs hN hψN hgradN using
    hV.exists_contDiff_cutoff_with_bounds Wopen.isOpen hVW
  choose ψ₀ N₀ hψ₀ _ hψ₀1 hψ₀c hψ₀s hN₀ hψ₀N hgrad₀N using
    hψc.exists_contDiff_cutoff_with_bounds Wopen.isOpen hψs
  have hM'P0 : 0 ≤ M'P := (norm_nonneg _).trans (hM'P 0)
  have hM'M0 : 0 ≤ M'M := (norm_nonneg _).trans (hM'M 0)
  choose LP hLP using fun k : Fin 3 ↦
    TauCeti.PDE.exists_lipschitzWith_matrixBilinearForm_gradient hK'P hψ hψc
      (EuclideanSpace.single k 1)
  choose LM hLM using fun k : Fin 3 ↦
    TauCeti.PDE.exists_lipschitzWith_matrixBilinearForm_gradient hK'M hψ hψc
      (EuclideanSpace.single k 1)
  choose C_ext hCext hG_ext using exists_gagliardo_halfSpace_extension
  choose C_glob hCglob hglob using
    exists_flatInterface_global_wkp_two_shift ha'P ha'M
      hK'P.lipschitzOnWith hK'M.lipschitzOnWith
  let BP : ℝ := M'P * N
  let BM : ℝ := M'M * N
  let K_FP : ℝ := ∑ k : Fin 3, (4 * BP + 3 * (LP k : ℝ))
  let K_FM : ℝ := ∑ k : Fin 3, (4 * BM + 3 * (LM k : ℝ))
  let K_u : ℝ := (M'P + M'M) * N * (3 * N₀) + 3 * N + (K_FP + K_FM) * (3 * N₀)
  let K_η : ℝ := 2 * (3 * N) * C_ext
  let C_tot : ℝ := C_glob * max N (max K_u K_η)
  have hK_FP_nn : 0 ≤ K_FP := Finset.sum_nonneg fun k _ ↦ by positivity
  have hK_FM_nn : 0 ≤ K_FM := Finset.sum_nonneg fun k _ ↦ by positivity
  refine ⟨C_tot, by positivity, fun f η hη hη_gag u hu ↦ ?_⟩
  choose G_η hG_tr hG_norm using hG_ext η hη hη_gag
  let G_loc : TauCeti.W1p (volume : Measure Euclid3) nsUpperHalf3 2 :=
    TauCeti.W1p.contDiffSMul ψ hψ hN (fun x _ ↦ hψN x) (fun x _ ↦ hgradN x) G_η
  have hGloc_norm : ‖G_loc‖ ≤ 3 * N * ‖G_η‖ :=
    norm_contDiffSMul_le hψ hN hψN hgradN G_η
  let uW : TauCeti.W1p (volume : Measure Euclid3) Wopen 2 := TauCeti.W1p.restrictL hWU u
  have huW_norm : ‖uW‖ ≤ ‖u‖ := TauCeti.W1p.norm_restrictL_le hWU u
  choose U_glob hU_val hU_grad hU_norm using
    exists_extendByZero_contDiffSMul_top hψ hψc hψs hN hψN hgradN uW
  choose u₀ hu₀_val hu₀_grad hu₀_norm using
    exists_extendByZero_contDiffSMul_top hψ₀ hψ₀c hψ₀s hN₀ hψ₀N hgrad₀N uW
  have hU_norm_u : ‖U_glob‖ ≤ 3 * N * ‖u‖ :=
    hU_norm.trans (mul_le_mul_of_nonneg_left huW_norm (by positivity))
  have hu₀_norm_u : ‖u₀‖ ≤ 3 * N₀ * ‖u‖ :=
    hu₀_norm.trans (mul_le_mul_of_nonneg_left huW_norm (by positivity))
  have hcomm_build : ∀ (k : Fin 3),
      (∃ w : TauCeti.W1p (volume : Measure Euclid3) ⊤ 2,
        TauCeti.W1p.value w =ᵐ[volume.restrict ((⊤ : Opens Euclid3) : Set Euclid3)]
          (fun x ↦ TauCeti.PDE.matrixBilinearForm (a'P x) (EuclideanSpace.single k 1)
            (∇ ψ x) * TauCeti.W1p.value u₀ x) ∧
        ‖w‖ ≤ (4 * BP + 3 * (LP k : ℝ)) * ‖u₀‖) ∧
      (∃ w : TauCeti.W1p (volume : Measure Euclid3) ⊤ 2,
        TauCeti.W1p.value w =ᵐ[volume.restrict ((⊤ : Opens Euclid3) : Set Euclid3)]
          (fun x ↦ TauCeti.PDE.matrixBilinearForm (a'M x) (EuclideanSpace.single k 1)
            (∇ ψ x) * TauCeti.W1p.value u₀ x) ∧
        ‖w‖ ≤ (4 * BM + 3 * (LM k : ℝ)) * ‖u₀‖) := fun k ↦ by
    have hek : ‖(EuclideanSpace.single k 1 : Euclid3)‖ = 1 := by simp [PiLp.norm_single]
    have hbP : ∀ x : Euclid3,
        |TauCeti.PDE.matrixBilinearForm (a'P x) (EuclideanSpace.single k 1)
          (∇ ψ x)| ≤ BP := fun x ↦ by
      rw [← Real.norm_eq_abs]
      calc ‖TauCeti.PDE.matrixBilinearForm (a'P x) (EuclideanSpace.single k 1) (∇ ψ x)‖
          ≤ ‖TauCeti.PDE.matrixBilinearForm (a'P x)‖ *
              ‖(EuclideanSpace.single k 1 : Euclid3)‖ * ‖∇ ψ x‖ :=
            (TauCeti.PDE.matrixBilinearForm (a'P x)).le_opNorm₂ _ _
        _ ≤ M'P * 1 * N := by
            rw [hek]
            exact mul_le_mul (mul_le_mul_of_nonneg_right (hM'P x) zero_le_one)
              (hgradN x) (norm_nonneg _) (by positivity)
        _ = BP := by simp [BP]
    have hbM : ∀ x : Euclid3,
        |TauCeti.PDE.matrixBilinearForm (a'M x) (EuclideanSpace.single k 1)
          (∇ ψ x)| ≤ BM := fun x ↦ by
      rw [← Real.norm_eq_abs]
      calc ‖TauCeti.PDE.matrixBilinearForm (a'M x) (EuclideanSpace.single k 1) (∇ ψ x)‖
          ≤ ‖TauCeti.PDE.matrixBilinearForm (a'M x)‖ *
              ‖(EuclideanSpace.single k 1 : Euclid3)‖ * ‖∇ ψ x‖ :=
            (TauCeti.PDE.matrixBilinearForm (a'M x)).le_opNorm₂ _ _
        _ ≤ M'M * 1 * N := by
            rw [hek]
            exact mul_le_mul (mul_le_mul_of_nonneg_right (hM'M x) zero_le_one)
              (hgradN x) (norm_nonneg _) (by positivity)
        _ = BM := by simp [BM]
    exact ⟨exists_w1p_lipschitzWith_smul (by positivity) (hLP k) hbP u₀,
      exists_w1p_lipschitzWith_smul (by positivity) (hLM k) hbM u₀⟩
  choose FcP hFcP_val hFcP_norm using fun k ↦ (hcomm_build k).1
  choose FcM hFcM_val hFcM_norm using fun k ↦ (hcomm_build k).2
  let RP := TauCeti.W1p.restrictL (mu := (volume : Measure Euclid3)) (p := 2)
    (le_top : nsUpperHalf3 ≤ ⊤)
  let RM := TauCeti.W1p.restrictL (mu := (volume : Measure Euclid3)) (p := 2)
    (le_top : nsLowerHalf3 ≤ ⊤)
  let FP : Fin 3 → TauCeti.W1p (volume : Measure Euclid3) nsUpperHalf3 2 :=
    fun k ↦ RP (FcP k) - if k = 2 then G_loc else 0
  let FM : Fin 3 → TauCeti.W1p (volume : Measure Euclid3) nsLowerHalf3 2 :=
    fun k ↦ RM (FcM k)
  let g1_fn : Euclid3 → ℝ := (Wopen : Set Euclid3).indicator (fun x ↦ ψ x * f x)
  have hg1_lp : MemLp g1_fn 2 (volume.restrict ((⊤ : Opens Euclid3) : Set Euclid3)) := by
    have h1 : MemLp (fun x ↦ ψ x * f x) 2 (volume.restrict Wopen) :=
      (memLp_top_of_bound hψ.continuous.aestronglyMeasurable N
        (Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hψN x)).smul
        (r := 2) ((Lp.memLp f).mono_measure (Measure.restrict_mono hWU' le_rfl))
    exact memLp_indicator_restrict_top Wopen.isOpen.measurableSet h1
  have hg2_lp := memLp_indicator_matrixBilinearForm_grad (H := nsUpperHalf3)
    hM'P hK'P hψ hN hgradN u₀
  have hg3_lp := memLp_indicator_matrixBilinearForm_grad (H := nsLowerHalf3)
    hM'M hK'M hψ hN hgradN u₀
  have hg4_lp : MemLp ((nsUpperHalf3 : Set Euclid3).indicator (fun x ↦
      ⟪e2V, TauCeti.W1p.gradient G_loc x⟫_ℝ)) 2
      (volume.restrict ((⊤ : Opens Euclid3) : Set Euclid3)) := by
    have h1 : MemLp (fun x ↦ ⟪e2V, TauCeti.W1p.gradient G_loc x⟫_ℝ) 2
        (volume.restrict nsUpperHalf3) :=
      (innerSL ℝ e2V).comp_memLp' (Lp.memLp (TauCeti.W1p.gradient G_loc))
    exact memLp_indicator_restrict_top nsUpperHalf3.isOpen.measurableSet h1
  let g : Lp ℝ 2 (volume.restrict ((⊤ : Opens Euclid3) : Set Euclid3)) :=
    hg1_lp.toLp g1_fn - hg2_lp.toLp _ - hg3_lp.toLp _ - hg4_lp.toLp _
  have hg1_norm : ‖hg1_lp.toLp g1_fn‖ ≤ N * ‖f‖ := by
    rw [Lp.norm_def, eLpNorm_congr_ae hg1_lp.coeFn_toLp, Opens.coe_top, Measure.restrict_univ,
      eLpNorm_indicator_eq_eLpNorm_restrict Wopen.isOpen.measurableSet.nullMeasurableSet]
    have hmeas1 : AEStronglyMeasurable (fun x ↦ ψ x * f x) (volume.restrict Wopen) :=
      hψ.continuous.aestronglyMeasurable.mul
        ((Lp.aestronglyMeasurable f).mono_measure (Measure.restrict_mono hWU' le_rfl))
    have hle := eLpNorm_le_ofReal_mul_of_ae (g := (f : Euclid3 → ℝ)) hN hmeas1
      (Eventually.of_forall fun x ↦ by
        rw [norm_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hψN x) (norm_nonneg _))
    have hm :=
      eLpNorm_mono_measure (f : Euclid3 → ℝ)
        (Measure.restrict_mono hWU' (le_refl (volume : Measure Euclid3))) (p := 2)
    have htot : eLpNorm (fun x ↦ ψ x * f x) 2 (volume.restrict Wopen) ≤
        ENNReal.ofReal N * eLpNorm (f : Euclid3 → ℝ) 2 (volume.restrict U) :=
      hle.trans (by gcongr)
    calc (eLpNorm (fun x ↦ ψ x * f x) 2 (volume.restrict Wopen)).toReal
        ≤ (ENNReal.ofReal N * eLpNorm (f : Euclid3 → ℝ) 2 (volume.restrict U)).toReal :=
          ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top _)) htot
      _ = N * ‖f‖ := by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hN, Lp.norm_def]
  have hg2_norm := norm_toLp_indicator_matrixBilinearForm_grad_le hM'P hN hgradN u₀ hg2_lp
  have hg3_norm := norm_toLp_indicator_matrixBilinearForm_grad_le hM'M hN hgradN u₀ hg3_lp
  have hg4_norm : ‖hg4_lp.toLp _‖ ≤ ‖G_loc‖ := by
    rw [Lp.norm_def, eLpNorm_congr_ae hg4_lp.coeFn_toLp, Opens.coe_top, Measure.restrict_univ,
      eLpNorm_indicator_eq_eLpNorm_restrict nsUpperHalf3.isOpen.measurableSet.nullMeasurableSet]
    have hle : eLpNorm (fun x ↦ ⟪e2V, TauCeti.W1p.gradient G_loc x⟫_ℝ) 2
          (volume.restrict nsUpperHalf3) ≤
        eLpNorm (TauCeti.W1p.gradient G_loc) 2 (volume.restrict nsUpperHalf3) := by
      refine eLpNorm_mono_ae
        ((innerSL ℝ e2V).comp_memLp'
          (Lp.memLp (TauCeti.W1p.gradient G_loc))).aestronglyMeasurable
        (Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_eq_abs]
      exact (abs_real_inner_le_norm e2V _).trans_eq (by rw [norm_e2V, one_mul])
    calc (eLpNorm (fun x ↦ ⟪e2V, TauCeti.W1p.gradient G_loc x⟫_ℝ) 2
            (volume.restrict nsUpperHalf3)).toReal
        ≤ (eLpNorm (TauCeti.W1p.gradient G_loc) 2 (volume.restrict nsUpperHalf3)).toReal :=
          ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) hle
      _ = ‖TauCeti.W1p.gradient G_loc‖ := (Lp.norm_def _).symm
      _ ≤ ‖G_loc‖ := TauCeti.W1p.norm_gradient_le G_loc
  have hg_norm : ‖g‖ ≤ N * ‖f‖ + (M'P + M'M) * N * ‖u₀‖ + ‖G_loc‖ := by
    have h1 := norm_sub_le (hg1_lp.toLp g1_fn - hg2_lp.toLp _ - hg3_lp.toLp _) (hg4_lp.toLp _)
    have h2 := norm_sub_le (hg1_lp.toLp g1_fn - hg2_lp.toLp _) (hg3_lp.toLp _)
    have h3 := norm_sub_le (hg1_lp.toLp g1_fn) (hg2_lp.toLp _)
    linarith only [h1, h2, h3, hg1_norm, hg2_norm, hg3_norm, hg4_norm]
  have hFP_norm : ∑ k : Fin 3, ‖FP k‖ ≤ K_FP * ‖u₀‖ + ‖G_loc‖ := by
    calc ∑ k : Fin 3, ‖FP k‖
        ≤ ∑ k : Fin 3, (‖RP (FcP k)‖ + ‖if k = 2 then G_loc else 0‖) :=
          Finset.sum_le_sum fun k _ ↦ norm_sub_le _ _
      _ = (∑ k : Fin 3, ‖RP (FcP k)‖) + ∑ k : Fin 3, ‖if k = 2 then G_loc else 0‖ :=
          Finset.sum_add_distrib
      _ ≤ (∑ k : Fin 3, (4 * BP + 3 * (LP k : ℝ)) * ‖u₀‖) + ‖G_loc‖ := by
          refine add_le_add ?_ ?_
          · exact Finset.sum_le_sum fun k _ ↦
              (TauCeti.W1p.norm_restrictL_le _ (FcP k)).trans (hFcP_norm k)
          · simp [Fin.sum_univ_three]
      _ = K_FP * ‖u₀‖ + ‖G_loc‖ := by simp only [K_FP, Finset.sum_mul]
  have hFM_norm : ∑ k : Fin 3, ‖FM k‖ ≤ K_FM * ‖u₀‖ := by
    calc ∑ k : Fin 3, ‖FM k‖
        ≤ ∑ k : Fin 3, (4 * BM + 3 * (LM k : ℝ)) * ‖u₀‖ :=
          Finset.sum_le_sum fun k _ ↦
            (TauCeti.W1p.norm_restrictL_le _ (FcM k)).trans (hFcM_norm k)
      _ = K_FM * ‖u₀‖ := by simp only [K_FM, Finset.sum_mul]
  have hu₀_eq_u : ∀ᵐ x ∂(volume : Measure Euclid3),
      x ∈ tsupport ψ →
        TauCeti.W1p.value u₀ x = TauCeti.W1p.value u x ∧
        TauCeti.W1p.gradient u₀ x = TauCeti.W1p.gradient u x := by
    have h1' := (ae_restrict_iff' Wopen.isOpen.measurableSet).1
      ((TauCeti.W1p.value_restrictL_ae hWU u).and (TauCeti.W1p.gradient_restrictL_ae hWU u))
    have hv' : ∀ᵐ x ∂(volume : Measure Euclid3),
        TauCeti.W1p.value u₀ x =
          (Wopen : Set Euclid3).indicator (fun y ↦ ψ₀ y * TauCeti.W1p.value uW y) x := by
      simpa only [Opens.coe_top, Measure.restrict_univ] using hu₀_val
    have hg' : ∀ᵐ x ∂(volume : Measure Euclid3),
        TauCeti.W1p.gradient u₀ x = (Wopen : Set Euclid3).indicator
          (fun y ↦ ψ₀ y • TauCeti.W1p.gradient uW y +
            TauCeti.W1p.value uW y • ∇ ψ₀ y) x := by
      simpa only [Opens.coe_top, Measure.restrict_univ] using hu₀_grad
    filter_upwards [h1', hv', hg'] with x hx1 hxv hxg hxψ
    have hxW : x ∈ (Wopen : Set Euclid3) := hψs hxψ
    have hψ₀x : ψ₀ x = 1 := interior_subset (hψ₀1 hxψ)
    have hgrad₀x : ∇ ψ₀ x = 0 := by
      have hconst : ψ₀ =ᶠ[nhds x] fun _ ↦ (1 : ℝ) :=
        Filter.eventually_of_mem (isOpen_interior.mem_nhds (hψ₀1 hxψ)) fun y hy ↦
          interior_subset hy
      simp [gradient, hconst.fderiv_eq]
    rw [hxv, hxg, indicator_of_mem hxW, indicator_of_mem hxW, hψ₀x, hgrad₀x,
      one_mul, one_smul, smul_zero, add_zero]
    exact hx1 hxW
  have haP_eq : ∀ x ∈ (nsUpperHalf3 : Set Euclid3), x ∈ tsupport ψ → a'P x = aP x :=
    fun x hxH hxψ ↦ haa'P ⟨⟨hWU' (hψs hxψ), hxH⟩, (hψs hxψ).1⟩
  have haM_eq : ∀ x ∈ (nsLowerHalf3 : Set Euclid3), x ∈ tsupport ψ → a'M x = aM x :=
    fun x hxH hxψ ↦ haa'M ⟨⟨hWU' (hψs hxψ), hxH⟩, (hψs hxψ).2⟩
  have hglobal_eq : ∀ v : TauCeti.W1p (volume : Measure Euclid3) ⊤ 2,
      TauCeti.PDE.energyFormH1 a'P 0 0 (RP U_glob) (RP v) +
        TauCeti.PDE.energyFormH1 a'M 0 0 (RM U_glob) (RM v) =
        (∫ y in ((⊤ : Opens Euclid3) : Set Euclid3), g y * TauCeti.W1p.value v y) +
        (∑ k : Fin 3, ∫ y in (nsUpperHalf3 : Set Euclid3),
          ⟪EuclideanSpace.single k 1, TauCeti.W1p.gradient (RP v) y⟫_ℝ *
            TauCeti.W1p.value (FP k) y) +
        (∑ k : Fin 3, ∫ y in (nsLowerHalf3 : Set Euclid3),
          ⟪EuclideanSpace.single k 1, TauCeti.W1p.gradient (RM v) y⟫_ℝ *
            TauCeti.W1p.value (FM k) y) := by
    have hcL := continuous_flatInterface_lhs ha'P ha'M hK'P.lipschitzOnWith
      hK'M.lipschitzOnWith U_glob
    have hcR := continuous_flatInterface_rhs g FP FM
    intro v
    refine (TauCeti.W1p.denseRange_ofTestFunctionₗ_top (mu := (volume : Measure Euclid3)) (p := 2)
      ENNReal.ofNat_ne_top).induction_on v (isClosed_eq hcL hcR) fun φ ↦ ?_
    let vφ : TauCeti.W1p (volume : Measure Euclid3) ⊤ 2 :=
      TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 φ
    let ψφ : 𝓓(U, ℝ) :=
      ⟨ψ * (φ : Euclid3 → ℝ), hψ.mul φ.contDiff, φ.hasCompactSupport.mul_left,
        tsupport_mul_subset_left.trans (hψs.trans hWU')⟩
    have hψφ_coe : (ψφ : Euclid3 → ℝ) = fun x ↦ ψ x * φ x := TestFunction.coe_mk
    have hgrad_ψφ : ∀ x : Euclid3, ∇ (ψφ : Euclid3 → ℝ) x =
        ψ x • ∇ (φ : Euclid3 → ℝ) x + φ x • ∇ ψ x := fun x ↦ by
      rw [hψφ_coe]
      have hfd : fderiv ℝ (fun y ↦ ψ y * φ y) x =
          ψ x • fderiv ℝ (φ : Euclid3 → ℝ) x + φ x • fderiv ℝ ψ x :=
        fderiv_fun_mul (hψ.differentiable (by simp) x) (φ.contDiff.differentiable (by simp) x)
      simp only [gradient, hfd, map_add, map_smul]
    have hLP := localized_test_energyFormH1_eq (hψs.trans hWU') haP_eq u u₀
      (hu₀_eq_u.mono fun _ hx h ↦ (hx h).2) φ ψφ hgrad_ψφ
    have hLM := localized_test_energyFormH1_eq (hψs.trans hWU') haM_eq u u₀
      (hu₀_eq_u.mono fun _ hx h ↦ (hx h).2) φ ψφ hgrad_ψφ
    have hRf : ∫ y in (U : Set Euclid3), f y * ψφ y =
        ∫ y in ((⊤ : Opens Euclid3) : Set Euclid3), g1_fn y * φ y := by
      rw [setIntegral_top_eq_integral, ← integral_indicator U.isOpen.measurableSet]
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      rw [hψφ_coe]
      by_cases hyW : y ∈ (Wopen : Set Euclid3)
      · simp only [g1_fn, indicator_of_mem hyW, indicator_of_mem (hWU' hyW)]; ring
      · have hψ0 : ψ y = 0 := image_eq_zero_of_notMem_tsupport (fun h ↦ hyW (hψs h))
        simp only [g1_fn, indicator_of_notMem hyW, zero_mul]
        by_cases hyU : y ∈ (U : Set Euclid3)
        · simp [indicator_of_mem hyU, hψ0]
        · simp [indicator_of_notMem hyU]
    have htest := hu ψφ
    have htest_int :
        (∫ y in (nsUpperHalf3 : Set Euclid3),
            TauCeti.PDE.matrixBilinearForm (a'P y)
              (ψ y • ∇ (φ : Euclid3 → ℝ) y + φ y • ∇ ψ y)
              (TauCeti.W1p.gradient u₀ y)) +
          (∫ y in (nsLowerHalf3 : Set Euclid3),
            TauCeti.PDE.matrixBilinearForm (a'M y)
              (ψ y • ∇ (φ : Euclid3 → ℝ) y + φ y • ∇ ψ y)
              (TauCeti.W1p.gradient u₀ y)) =
          (∫ y in ((⊤ : Opens Euclid3) : Set Euclid3), g1_fn y * φ y) +
          ∫ y' : NsEuc2,
            η y' * (ψ (nsSplit3Equiv.symm (WithLp.toLp 2 (0, y'))) *
              φ (nsSplit3Equiv.symm (WithLp.toLp 2 (0, y')))) := by
      rw [hLP, hLM, hRf] at htest
      simpa only [hψφ_coe] using htest
    have hint_term := localized_interface_term_eq hψ hN hψN hgradN G_η hG_tr φ
    have hEP := localized_global_energyFormH1_split (H := nsUpperHalf3) hWU hψ hψc hψs
      hK'P u U_glob u₀ hU_grad hu₀_eq_u FcP hFcP_val φ
    have hEM := localized_global_energyFormH1_split (H := nsLowerHalf3) hWU hψ hψc hψs
      hK'M u U_glob u₀ hU_grad hu₀_eq_u FcM hFcM_val φ
    have hg_split := localized_g_integral_split u₀ G_loc hg1_lp hg2_lp hg3_lp hg4_lp φ
    have hFP_split := localized_FP_sum_split FcP G_loc vφ
    linarith only [htest_int, hint_term, hEP, hEM, hg_split, hFP_split]
  choose WP_H WM_H hWP_lo hWM_lo hW_norm using hglob g FP FM U_glob hglobal_eq
  have hVP_le : V ⊓ nsUpperHalf3 ≤ nsUpperHalf3 := inf_le_right
  have hVM_le : V ⊓ nsLowerHalf3 ≤ nsLowerHalf3 := inf_le_right
  let WP_V := TauCeti.Wkp.restrictL hVP_le 2 WP_H
  let WM_V := TauCeti.Wkp.restrictL hVM_le 2 WM_H
  refine ⟨WP_V, WM_V,
    local_shift_lowerOrder_eq hWU hVW hVU hψ1 u U_glob hU_val WP_H hWP_lo,
    local_shift_lowerOrder_eq hWU hVW hVU hψ1 u U_glob hU_val WM_H hWM_lo, ?_⟩
  have hres_le : ‖WP_V‖ + ‖WM_V‖ ≤ ‖WP_H‖ + ‖WM_H‖ :=
    add_le_add (TauCeti.Wkp.norm_restrictL_le hVP_le 2 WP_H)
      (TauCeti.Wkp.norm_restrictL_le hVM_le 2 WM_H)
  let M_rhs : ℝ := ‖f‖ + ‖u‖ + (eLpNorm η 2 (volume : Measure NsEuc2)).toReal +
    (gagliardoSeminorm 2 (1 / 2) 2 univ (volume : Measure NsEuc2) η).toReal
  have hGloc_η : ‖G_loc‖ ≤ 3 * N * C_ext *
      ((eLpNorm η 2 (volume : Measure NsEuc2)).toReal +
        (gagliardoSeminorm 2 (1 / 2) 2 univ (volume : Measure NsEuc2) η).toReal) := by
    simpa only [mul_assoc] using
      hGloc_norm.trans (mul_le_mul_of_nonneg_left hG_norm (by positivity))
  have hsum_le :
      ‖g‖ + ‖U_glob‖ + (∑ k : Fin 3, ‖FP k‖) + (∑ k : Fin 3, ‖FM k‖) ≤
        max N (max K_u K_η) * M_rhs := by
    have hM1 : N * ‖f‖ ≤ max N (max K_u K_η) * ‖f‖ :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg f)
    have hM2 : K_u * ‖u‖ ≤ max N (max K_u K_η) * ‖u‖ :=
      mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (norm_nonneg u)
    have hM3 : K_η * ((eLpNorm η 2 (volume : Measure NsEuc2)).toReal +
          (gagliardoSeminorm 2 (1 / 2) 2 univ (volume : Measure NsEuc2) η).toReal) ≤
        max N (max K_u K_η) * ((eLpNorm η 2 (volume : Measure NsEuc2)).toReal +
          (gagliardoSeminorm 2 (1 / 2) 2 univ (volume : Measure NsEuc2) η).toReal) :=
      mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _))
        (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
    have hu_terms : (M'P + M'M) * N * ‖u₀‖ + ‖U_glob‖ + K_FP * ‖u₀‖ + K_FM * ‖u₀‖ ≤
        K_u * ‖u‖ := by
      have ha : ((M'P + M'M) * N + K_FP + K_FM) * ‖u₀‖ ≤
          ((M'P + M'M) * N + K_FP + K_FM) * (3 * N₀ * ‖u‖) :=
        mul_le_mul_of_nonneg_left hu₀_norm_u (by positivity)
      simp only [K_u]; linarith only [ha, hU_norm_u]
    have hη_terms : 2 * ‖G_loc‖ ≤ K_η * ((eLpNorm η 2 (volume : Measure NsEuc2)).toReal +
        (gagliardoSeminorm 2 (1 / 2) 2 univ (volume : Measure NsEuc2) η).toReal) := by
      simp only [K_η]; linarith only [hGloc_η]
    simp only [M_rhs]
    linarith only [hg_norm, hFP_norm, hFM_norm, hu_terms, hη_terms, hM1, hM2, hM3]
  calc ‖WP_V‖ + ‖WM_V‖ ≤ ‖WP_H‖ + ‖WM_H‖ := hres_le
    _ ≤ C_glob * (‖g‖ + ‖U_glob‖ + (∑ k : Fin 3, ‖FP k‖) + (∑ k : Fin 3, ‖FM k‖)) := hW_norm
    _ ≤ C_glob * (max N (max K_u K_η) * M_rhs) := mul_le_mul_of_nonneg_left hsum_le hCglob
    _ = C_tot * M_rhs := by simp only [C_tot]; ring

end LocalFlatInterfaceShift

end MeasureTheory
