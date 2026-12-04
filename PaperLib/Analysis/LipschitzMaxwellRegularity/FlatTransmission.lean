module

public import PaperLib.Analysis.LipschitzMaxwellRegularity.FlatDifferenceQuotient

import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.Rademacher
import TauCeti.Analysis.Distribution.TestFunction.Integral
import TauCeti.Analysis.PDE.EnergyForm.Restriction
import TauCeti.Analysis.Sobolev.Leibniz
import TauCeti.Analysis.Sobolev.W1p.Symmetry

/-!
# Quantitative Flat-Interface and Interior $H^2$ Regularity

This module combines the localized Nirenberg difference-quotient estimate in
`FlatDifferenceQuotient` with a quantitative Lipschitz Leibniz rule and normal derivative recovery
from the divergence-form elliptic equation to prove local $H^2$ shift regularity both across a
flat interface $\{x_2 = 0\}$ and in the interior of a subdomain.

## Main declarations

* `MeasureTheory.exists_lp_norm_le_lipschitzOnWith_smul`: quantitative $L^2$ Leibniz rule for the
  product of a bounded Lipschitz function and a weakly differentiable $L^2$ function.
* `MeasureTheory.exists_flatTransmission_h2_shift`: quantitative flat-interface $H^2$ shift on
  $B' \cap \{x_2 > 0\}$ and $B' \cap \{x_2 < 0\}$.
* `MeasureTheory.exists_interior_h2_shift`: quantitative interior $H^2$ shift on $B'$.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal Pointwise Topology

namespace MeasureTheory

private abbrev coordProj3' (i : Fin 3) : Euclid3 →L[ℝ] ℝ :=
  EuclideanSpace.proj (𝕜 := ℝ) i

/-! ### Quantitative Lipschitz Leibniz rule and normal derivative recovery -/

/-- Quantitative $L^2$ weak Leibniz rule: multiplying a weakly differentiable function $u \in L^2$
by a bounded $K$-Lipschitz function $\psi$ yields a weak directional derivative in $L^2(\Omega)$
with explicit norm bound $M \|u'\|_{L^2(\Omega)} + K \|v\| \|u\|_{L^2(\Omega)}$. -/
theorem exists_lp_norm_le_lipschitzOnWith_smul {Ω : Opens Euclid3} {ψ u u' : Euclid3 → ℝ}
    {v : Euclid3} {K : ℝ≥0} {M : ℝ} (hM : 0 ≤ M)
    (h : TauCeti.HasWeakLineDerivOn volume Ω u u' v)
    (hψ : LipschitzOnWith K ψ Ω) (hψb : ∀ x ∈ (Ω : Set Euclid3), |ψ x| ≤ M)
    (hu : MemLp u 2 (volume.restrict Ω)) (hu' : MemLp u' 2 (volume.restrict Ω)) :
    ∃ G : Lp ℝ 2 (volume.restrict Ω),
      ‖G‖ ≤ M * (eLpNorm u' 2 (volume.restrict Ω)).toReal +
        K * ‖v‖ * (eLpNorm u 2 (volume.restrict Ω)).toReal ∧
      TauCeti.HasWeakLineDerivOn volume Ω (fun x ↦ ψ x * u x) G v := by
  have hΩm : MeasurableSet (Ω : Set Euclid3) := Ω.isOpen.measurableSet
  have h1 : MemLp (fun x ↦ ψ x • u' x) 2 (volume.restrict Ω) :=
    (memLp_top_of_bound (hψ.continuousOn.aestronglyMeasurable hΩm) M
      ((ae_restrict_mem hΩm).mono fun x hx ↦ by
        simpa only [Real.norm_eq_abs] using hψb x hx)).smul hu'
  have h2 : MemLp (fun x ↦ lineDeriv ℝ ψ x v • u x) 2 (volume.restrict Ω) :=
    (hψ.memLp_lineDeriv Ω.isOpen v).smul hu
  have hm := h1.add h2
  obtain ⟨g, hg, hgψ⟩ := hψ.extend_real
  have hld_le : ∀ x ∈ (Ω : Set Euclid3), |lineDeriv ℝ ψ x v| ≤ K * ‖v‖ := fun x hx ↦ by
    have hnear : g =ᶠ[𝓝 x] ψ :=
      Filter.eventually_of_mem (Ω.isOpen.mem_nhds hx) fun y hy ↦ (hgψ hy).symm
    rw [← hnear.lineDeriv_eq]
    simpa only [Real.norm_eq_abs] using norm_lineDeriv_le_of_lipschitz ℝ hg
  refine ⟨hm.toLp _, ?_, (h.lipschitzOnWith_smul hψ).congr_ae_deriv hm.coeFn_toLp.symm⟩
  rw [Lp.norm_toLp]
  have h1_le : (eLpNorm (fun x ↦ ψ x • u' x) 2 (volume.restrict Ω)).toReal ≤
      M * (eLpNorm u' 2 (volume.restrict Ω)).toReal :=
    norm_mul_le_of_memLp hM h1 hu' ((ae_restrict_mem hΩm).mono fun x hx ↦ by
      rw [smul_eq_mul, abs_mul]; exact mul_le_mul_of_nonneg_right (hψb x hx) (abs_nonneg _))
  have h2_le : (eLpNorm (fun x ↦ lineDeriv ℝ ψ x v • u x) 2 (volume.restrict Ω)).toReal ≤
      K * ‖v‖ * (eLpNorm u 2 (volume.restrict Ω)).toReal :=
    norm_mul_le_of_memLp (by positivity) h2 hu ((ae_restrict_mem hΩm).mono fun x hx ↦ by
      rw [smul_eq_mul, abs_mul]; exact mul_le_mul_of_nonneg_right (hld_le x hx) (abs_nonneg _))
  exact (eLpNorm_toReal_add_le h1 h2).trans (add_le_add h1_le h2_le)

private lemma eLpNorm_toReal_sum_lp_le {μ : Measure Euclid3} {ι : Type} [Fintype ι]
    (f : ι → Lp ℝ 2 μ) :
    (eLpNorm (fun x ↦ ∑ i, f i x) 2 μ).toReal ≤ ∑ i, ‖f i‖ := by
  have h1 : eLpNorm (fun x ↦ ∑ i, f i x) 2 μ ≤ ∑ i, eLpNorm (f i : Euclid3 → ℝ) 2 μ := by
    have heq : (fun x ↦ ∑ i, (f i : Euclid3 → ℝ) x) = ∑ i : ι, (f i : Euclid3 → ℝ) := by
      ext x; simp
    rw [heq]
    exact eLpNorm_sum_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  calc (eLpNorm (fun x ↦ ∑ i, f i x) 2 μ).toReal
      ≤ (∑ i, eLpNorm (f i : Euclid3 → ℝ) 2 μ).toReal :=
        ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun i _ ↦ Lp.eLpNorm_ne_top (f i)) h1
    _ = ∑ i, ‖f i‖ := by
        rw [ENNReal.toReal_sum fun i _ ↦ Lp.eLpNorm_ne_top (f i)]
        simp only [Lp.norm_def]

private lemma exists_normal_second_deriv_bound {U : Opens Euclid3}
    {a : Euclid3 → Matrix (Fin 3) (Fin 3) ℝ} {lam Lam : ℝ} {K : ℝ≥0}
    (ha : TauCeti.PDE.UniformlyEllipticOn (U : Set Euclid3) a lam Lam)
    (hK : LipschitzOnWith K (fun x ↦ TauCeti.PDE.matrixBilinearForm (a x)) U)
    {u : TauCeti.W1p volume U 2} {F : Euclid3 → ℝ} (hF : MemLp F 2 (volume.restrict U))
    (hu : ∀ φ : 𝓓(U, ℝ),
      TauCeti.PDE.energyFormH1 a 0 0 u (TauCeti.W1p.ofTestFunctionₗ volume U 2 φ) =
        ∫ x in (U : Set Euclid3), F x * φ x)
    {Mtan : ℝ}
    (htan : ∀ (k : Fin 2) (j : Fin 3), ∃ H : Lp ℝ 2 (volume.restrict U),
      ‖H‖ ≤ Mtan ∧ TauCeti.HasWeakLineDerivOn volume U
        (fun x ↦ TauCeti.W1p.gradient u x j) H (EuclideanSpace.single k.castSucc 1)) :
    ∃ H₂₂ : Lp ℝ 2 (volume.restrict U),
      ‖H₂₂‖ ≤ lam⁻¹ * ((eLpNorm F 2 (volume.restrict U)).toReal +
          8 * (Lam * Mtan + K * ‖TauCeti.W1p.gradient u‖)) +
        (K / lam ^ 2) * Lam * ‖TauCeti.W1p.gradient u‖ ∧
      TauCeti.HasWeakLineDerivOn volume U
        (fun x ↦ TauCeti.W1p.gradient u x 2) H₂₂ (EuclideanSpace.single 2 1) := by
  have hlam : 0 < lam := ha.pos
  have hLam_nn : 0 ≤ Lam := ha.upper_nonneg
  have hUm : MeasurableSet (U : Set Euclid3) := U.isOpen.measurableSet
  let e : Fin 3 → Euclid3 := fun i ↦ EuclideanSpace.single i 1
  have he_norm : ∀ i : Fin 3, ‖e i‖ = 1 := fun i ↦ by simp [e, PiLp.norm_single]
  have he_nnnorm : ∀ i : Fin 3, ‖e i‖₊ = 1 := fun i ↦ Subtype.ext (he_norm i)
  have hcoord : ∀ (v : Euclid3) (i : Fin 3), ⟪v, e i⟫_ℝ = v i := fun v i ↦ by
    simp [e, EuclideanSpace.inner_single_right]
  have ha_entry : ∀ (x : Euclid3) (i j : Fin 3),
      a x i j = TauCeti.PDE.matrixBilinearForm (a x) (e i) (e j) := fun x i j ↦ by
    simp [TauCeti.PDE.matrixBilinearForm_apply, e, Matrix.mulVec, dotProduct, PiLp.single_apply]
  have ha_lip : ∀ i j : Fin 3, LipschitzOnWith K (fun x ↦ a x i j) U := fun i j ↦ by
    have h := TauCeti.PDE.lipschitzOnWith_matrixBilinearForm_apply_apply hK (e i) (e j)
    simpa only [he_nnnorm, mul_one, ← ha_entry] using h
  have ha_bd : ∀ i j : Fin 3, ∀ x ∈ (U : Set Euclid3), |a x i j| ≤ Lam := fun i j x hx ↦ by
    rw [ha_entry]
    simpa only [he_norm, mul_one, Real.norm_eq_abs] using
      ha.norm_point_matrixBilinearForm_le hx (e i) (e j)
  have hgu_mem : ∀ j : Fin 3, MemLp (fun x ↦ TauCeti.W1p.gradient u x j) 2 (volume.restrict U) :=
    fun j ↦ (coordProj3' j).comp_memLp' (Lp.memLp (TauCeti.W1p.gradient u))
  have hgu_le : ∀ j : Fin 3, (eLpNorm (fun x ↦ TauCeti.W1p.gradient u x j) 2
      (volume.restrict U)).toReal ≤ ‖TauCeti.W1p.gradient u‖ := fun j ↦ by
    rw [Lp.norm_def]
    exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top _)
      (eLpNorm_mono (hgu_mem j).aestronglyMeasurable fun x ↦ PiLp.norm_apply_le _ j)
  -- Tangential derivatives of `a_{ij} ∂_j u` for `i ∈ {0, 1}` and `j ∈ {0, 1, 2}`.
  have hprod_tan : ∀ (k : Fin 2) (j : Fin 3), ∃ G : Lp ℝ 2 (volume.restrict U),
      ‖G‖ ≤ Lam * Mtan + K * ‖TauCeti.W1p.gradient u‖ ∧
      TauCeti.HasWeakLineDerivOn volume U
        (fun x ↦ a x k.castSucc j * TauCeti.W1p.gradient u x j) G (e k.castSucc) := by
    intro k j
    obtain ⟨H, hHn, hH⟩ := htan k j
    obtain ⟨G, hGn, hG⟩ := exists_lp_norm_le_lipschitzOnWith_smul hLam_nn hH
      (ha_lip k.castSucc j) (ha_bd k.castSucc j) (hgu_mem j) (Lp.memLp H)
    refine ⟨G, hGn.trans ?_, hG⟩
    rw [he_norm, mul_one, ← Lp.norm_def]
    have h1 := hgu_le j
    nlinarith [K.coe_nonneg]
  choose Gtan hGtan_n hGtan using hprod_tan
  -- Weak `e_2`-derivative of `W = ∑_j a_{2j} ∂_j u` from the PDE.
  let W : Euclid3 → ℝ := fun x ↦ ∑ j : Fin 3, a x 2 j * TauCeti.W1p.gradient u x j
  let W' : Euclid3 → ℝ := fun x ↦ -(F x + ∑ k : Fin 2, ∑ j : Fin 3, Gtan k j x)
  have hloc_prod : ∀ i j : Fin 3, LocallyIntegrableOn
      (fun x ↦ a x i j * TauCeti.W1p.gradient u x j) (U : Set Euclid3) volume := fun i j ↦
    (locallyIntegrableOn_of_locallyIntegrable_restrict
      ((hgu_mem j).locallyIntegrable (by norm_num))).continuousOn_smul U.isOpen.isLocallyClosed
      (ha_lip i j).continuousOn
  have hW_loc : LocallyIntegrableOn W (U : Set Euclid3) volume :=
    locallyIntegrableOn_finsetSum Finset.univ fun j _ ↦ hloc_prod 2 j
  have hGsum_mem : MemLp (fun x ↦ ∑ k : Fin 2, ∑ j : Fin 3, Gtan k j x) 2 (volume.restrict U) :=
    memLp_finsetSum _ fun k _ ↦ memLp_finsetSum _ fun j _ ↦ Lp.memLp (Gtan k j)
  have hW'_mem : MemLp W' 2 (volume.restrict U) := (hF.add hGsum_mem).neg
  have hW_deriv : TauCeti.HasWeakLineDerivOn volume U W W' (e 2) := by
    rw [TauCeti.hasWeakLineDerivOn_iff_testFunction]
    refine ⟨inferInstance, hW_loc,
      locallyIntegrableOn_of_locallyIntegrable_restrict (hW'_mem.locallyIntegrable (by norm_num)),
      fun φ ↦ ?_⟩
    have hφd : Differentiable ℝ (φ : Euclid3 → ℝ) := φ.contDiff.differentiable (by simp)
    have hI : ∀ i j : Fin 3, Integrable (fun x ↦ lineDeriv ℝ (φ : Euclid3 → ℝ) x (e i) *
        (a x i j * TauCeti.W1p.gradient u x j)) volume := fun i j ↦ by
      simpa only [smul_eq_mul] using
        TauCeti.integrable_lineDeriv_smul_of_locallyIntegrableOn (hloc_prod i j) φ (e i)
    have hIW : Integrable (fun x ↦ lineDeriv ℝ (φ : Euclid3 → ℝ) x (e 2) * W x) volume := by
      simpa only [smul_eq_mul] using
        TauCeti.integrable_lineDeriv_smul_of_locallyIntegrableOn hW_loc φ (e 2)
    have hpt : ∫ x in (U : Set Euclid3), TauCeti.PDE.matrixBilinearForm (a x)
          (TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume U 2 φ) x)
          (TauCeti.W1p.gradient u x) =
        (∫ x, lineDeriv ℝ (φ : Euclid3 → ℝ) x (e 2) * W x) +
        ∑ k : Fin 2, ∑ j : Fin 3,
          ∫ x, lineDeriv ℝ (φ : Euclid3 → ℝ) x (e k.castSucc) *
            (a x k.castSucc j * TauCeti.W1p.gradient u x j) := by
      have h1 : ∫ x in (U : Set Euclid3), TauCeti.PDE.matrixBilinearForm (a x)
            (TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume U 2 φ) x)
            (TauCeti.W1p.gradient u x) =
          ∫ x in (U : Set Euclid3), (lineDeriv ℝ (φ : Euclid3 → ℝ) x (e 2) * W x +
            ∑ k : Fin 2, ∑ j : Fin 3, lineDeriv ℝ (φ : Euclid3 → ℝ) x (e k.castSucc) *
              (a x k.castSucc j * TauCeti.W1p.gradient u x j)) := by
        refine integral_congr_ae ?_
        filter_upwards [TauCeti.gradientTestFunctionLp_apply_ae (mu := volume) (Omega := U) 2 φ]
          with x hx
        rw [TauCeti.W1p.gradient_ofTestFunctionₗ, hx, TauCeti.PDE.matrixBilinearForm_apply]
        have hgrad_coord : ∀ i : Fin 3, (∇ (φ : Euclid3 → ℝ) x) i =
            lineDeriv ℝ (φ : Euclid3 → ℝ) x (e i) := fun i ↦ by
          rw [(hφd x).lineDeriv_eq_fderiv, ← inner_gradient_left, hcoord]
        simp only [dotProduct, Matrix.mulVec, hgrad_coord, W, Fin.sum_univ_three,
          Fin.sum_univ_two, Fin.castSucc_zero, Fin.castSucc_one]
        ring
      rw [h1, integral_add hIW.integrableOn (integrable_finsetSum _ fun (k : Fin 2) _ ↦
        integrable_finsetSum _ fun (j : Fin 3) _ ↦ (hI k.castSucc j).integrableOn),
        integral_finsetSum _ fun (k : Fin 2) _ ↦ integrable_finsetSum _ fun (j : Fin 3) _ ↦
          (hI k.castSucc j).integrableOn]
      have hcutW : ∫ x in (U : Set Euclid3), lineDeriv ℝ (φ : Euclid3 → ℝ) x (e 2) * W x =
          ∫ x, lineDeriv ℝ (φ : Euclid3 → ℝ) x (e 2) * W x := by
        simpa only [smul_eq_mul] using
          TauCeti.setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul φ (e 2) (w := W)
      rw [hcutW]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [integral_finsetSum _ fun j _ ↦ (hI k.castSucc j).integrableOn]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simpa only [smul_eq_mul] using
        TauCeti.setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul φ (e k.castSucc)
          (w := fun x ↦ a x k.castSucc j * TauCeti.W1p.gradient u x j)
    have htan_ibp : ∀ (k : Fin 2) (j : Fin 3),
        ∫ x, lineDeriv ℝ (φ : Euclid3 → ℝ) x (e k.castSucc) *
          (a x k.castSucc j * TauCeti.W1p.gradient u x j) =
        -∫ x, (φ : Euclid3 → ℝ) x * Gtan k j x := fun k j ↦ by
      simpa only [smul_eq_mul] using (hGtan k j).integral_lineDeriv_smul_eq_neg_integral_smul φ
    have hF_eq : ∫ x in (U : Set Euclid3), F x * φ x = ∫ x, (φ : Euclid3 → ℝ) x * F x := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        rw [image_eq_zero_of_notMem_tsupport fun h ↦ hx (φ.tsupport_subset h), mul_zero]]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ mul_comm _ _)
    have hIF : Integrable (fun x ↦ (φ : Euclid3 → ℝ) x * F x) volume := by
      simpa only [smul_eq_mul] using φ.integrable_smul
        (locallyIntegrableOn_of_locallyIntegrable_restrict (hF.locallyIntegrable (by norm_num)))
    have hIG : ∀ (k : Fin 2) (j : Fin 3),
        Integrable (fun x ↦ (φ : Euclid3 → ℝ) x * Gtan k j x) volume := fun k j ↦ by
      simpa only [smul_eq_mul] using
        φ.integrable_smul (Lp.locallyIntegrableOn (Gtan k j) (by norm_num))
    have hW'_int : -∫ x, (φ : Euclid3 → ℝ) x • W' x =
        (∫ x, (φ : Euclid3 → ℝ) x * F x) +
        ∑ k : Fin 2, ∑ j : Fin 3, ∫ x, (φ : Euclid3 → ℝ) x * Gtan k j x := by
      have heq_in : (fun x ↦ (φ : Euclid3 → ℝ) x • W' x) =
          fun x ↦ -((φ : Euclid3 → ℝ) x * F x +
            ∑ k : Fin 2, ∑ j : Fin 3, (φ : Euclid3 → ℝ) x * Gtan k j x) := by
        ext x; simp only [W', smul_eq_mul, mul_neg, mul_add, Finset.mul_sum]
      rw [heq_in, integral_neg, neg_neg,
        integral_add hIF (integrable_finsetSum _ fun k _ ↦
          integrable_finsetSum _ fun j _ ↦ hIG k j),
        integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun j _ ↦ hIG k j]
      congr 1; exact Finset.sum_congr rfl fun k _ ↦ integral_finsetSum _ fun j _ ↦ hIG k j
    have heq := hu φ
    rw [TauCeti.PDE.energyFormH1_zero_zero_eq_setIntegral, hpt, hF_eq] at heq
    simp only [smul_eq_mul] at hW'_int ⊢
    rw [hW'_int]
    simp only [htan_ibp, Finset.sum_neg_distrib] at heq
    linarith
  -- Commute mixed derivatives to get `∂_2 (∂_k u)` for `k ∈ {0, 1}`, hence `∂_2 (a_{2k} ∂_k u)`.
  have hprod_mix : ∀ k : Fin 2, ∃ T : Lp ℝ 2 (volume.restrict U),
      ‖T‖ ≤ Lam * Mtan + K * ‖TauCeti.W1p.gradient u‖ ∧
      TauCeti.HasWeakLineDerivOn volume U
        (fun x ↦ a x 2 k.castSucc * TauCeti.W1p.gradient u x k.castSucc) T (e 2) := by
    intro k
    obtain ⟨H, hHn, hH⟩ := htan k 2
    have hH_inner : TauCeti.HasWeakLineDerivOn volume U
        (fun x ↦ ⟪TauCeti.W1p.gradient u x, e 2⟫_ℝ) H (e k.castSucc) :=
      hH.congr_ae (Eventually.of_forall fun x ↦ (hcoord _ 2).symm)
    have hcomm := (TauCeti.W1p.hasWeakLineDerivOn_inner_gradient_comm hH_inner).congr_ae
      (Eventually.of_forall fun x ↦ hcoord _ k.castSucc)
    obtain ⟨T, hTn, hT⟩ := exists_lp_norm_le_lipschitzOnWith_smul hLam_nn hcomm
      (ha_lip 2 k.castSucc) (ha_bd 2 k.castSucc) (hgu_mem k.castSucc) (Lp.memLp H)
    refine ⟨T, hTn.trans ?_, hT⟩
    rw [he_norm, mul_one, ← Lp.norm_def]
    have h1 := hgu_le k.castSucc
    nlinarith [K.coe_nonneg]
  choose Tmix hTmix_n hTmix using hprod_mix
  -- Subtract `j = 0, 1` from `W` to isolate `a_{22} ∂_2 u`.
  let R' : Euclid3 → ℝ := fun x ↦ W' x - ∑ k : Fin 2, Tmix k x
  have hR_deriv : TauCeti.HasWeakLineDerivOn volume U
      (fun x ↦ a x 2 2 * TauCeti.W1p.gradient u x 2) R' (e 2) := by
    have hsub := hW_deriv.sub (TauCeti.HasWeakLineDerivOn.sum Finset.univ fun k _ ↦ hTmix k)
    refine hsub.congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp only [Pi.sub_apply, W, Fin.sum_univ_three, Fin.sum_univ_two, Fin.castSucc_zero,
      Fin.castSucc_one]
    ring
  have hR_mem : MemLp (fun x ↦ a x 2 2 * TauCeti.W1p.gradient u x 2) 2 (volume.restrict U) :=
    (memLp_top_of_bound ((ha_lip 2 2).continuousOn.aestronglyMeasurable hUm) Lam
      ((ae_restrict_mem hUm).mono fun x hx ↦ by
        simpa only [Real.norm_eq_abs] using ha_bd 2 2 x hx)).mul (hgu_mem 2)
  have hTsum_mem : MemLp (fun x ↦ ∑ k : Fin 2, Tmix k x) 2 (volume.restrict U) :=
    memLp_finsetSum _ fun k _ ↦ Lp.memLp (Tmix k)
  have hR'_mem : MemLp R' 2 (volume.restrict U) := hW'_mem.sub hTsum_mem
  have hR'_norm : (eLpNorm R' 2 (volume.restrict U)).toReal ≤
      (eLpNorm F 2 (volume.restrict U)).toReal +
        8 * (Lam * Mtan + K * ‖TauCeti.W1p.gradient u‖) := by
    have hGsum_eq : (fun x ↦ ∑ k : Fin 2, ∑ j : Fin 3, Gtan k j x) =
        fun x ↦ ∑ p : Fin 2 × Fin 3, Gtan p.1 p.2 x := by
      ext x; exact (Fintype.sum_prod_type (fun p : Fin 2 × Fin 3 ↦ Gtan p.1 p.2 x)).symm
    have hW'_le : (eLpNorm W' 2 (volume.restrict U)).toReal ≤
        (eLpNorm F 2 (volume.restrict U)).toReal +
          6 * (Lam * Mtan + K * ‖TauCeti.W1p.gradient u‖) := by
      have hneg : eLpNorm W' 2 (volume.restrict U) =
          eLpNorm (F + fun x ↦ ∑ k : Fin 2, ∑ j : Fin 3, Gtan k j x) 2 (volume.restrict U) := by
        have heq : W' = -(F + fun x ↦ ∑ k : Fin 2, ∑ j : Fin 3, Gtan k j x) := rfl
        rw [heq, eLpNorm_neg]
      rw [hneg]
      have hGsum : (eLpNorm (fun x ↦ ∑ k : Fin 2, ∑ j : Fin 3, Gtan k j x) 2
          (volume.restrict U)).toReal ≤ ∑ p : Fin 2 × Fin 3, ‖Gtan p.1 p.2‖ := by
        rw [hGsum_eq]; exact eLpNorm_toReal_sum_lp_le fun p : Fin 2 × Fin 3 ↦ Gtan p.1 p.2
      have h6 : ∑ p : Fin 2 × Fin 3, ‖Gtan p.1 p.2‖ ≤
          6 * (Lam * Mtan + K * ‖TauCeti.W1p.gradient u‖) := by
        calc ∑ p : Fin 2 × Fin 3, ‖Gtan p.1 p.2‖
            ≤ ∑ _ : Fin 2 × Fin 3, (Lam * Mtan + K * ‖TauCeti.W1p.gradient u‖) :=
              Finset.sum_le_sum fun p _ ↦ hGtan_n p.1 p.2
          _ = 6 * (Lam * Mtan + K * ‖TauCeti.W1p.gradient u‖) := by simp; ring
      exact (eLpNorm_toReal_add_le hF hGsum_mem).trans (add_le_add le_rfl (hGsum.trans h6))
    have hTsum : (eLpNorm (fun x ↦ ∑ k : Fin 2, Tmix k x) 2 (volume.restrict U)).toReal ≤
        2 * (Lam * Mtan + K * ‖TauCeti.W1p.gradient u‖) := by
      refine (eLpNorm_toReal_sum_lp_le Tmix).trans ?_
      calc ∑ k : Fin 2, ‖Tmix k‖ ≤ ∑ _ : Fin 2, (Lam * Mtan + K * ‖TauCeti.W1p.gradient u‖) :=
            Finset.sum_le_sum fun k _ ↦ hTmix_n k
        _ = 2 * (Lam * Mtan + K * ‖TauCeti.W1p.gradient u‖) := by simp; ring
    have hR'_eq : R' = W' + -(fun x ↦ ∑ k : Fin 2, Tmix k x) := by
      ext x; simp [R', sub_eq_add_neg]
    rw [hR'_eq]
    have h := eLpNorm_toReal_add_le hW'_mem hTsum_mem.neg
    rw [eLpNorm_neg] at h
    linarith
  -- Multiply by `r(x) = (a x 2 2)⁻¹`, bounded by `lam⁻¹` and `(K / lam²)`-Lipschitz on `U`.
  let r : Euclid3 → ℝ := fun x ↦ (a x 2 2)⁻¹
  have ha22_ge : ∀ x ∈ (U : Set Euclid3), lam ≤ a x 2 2 := fun x hx ↦ by
    rw [ha_entry, TauCeti.PDE.matrixBilinearForm_apply]
    simpa only [Matrix.toQuadraticForm'_apply, he_norm, one_pow, mul_one] using
      ha.lower_bound hx (e 2)
  have hr_bd : ∀ x ∈ (U : Set Euclid3), |r x| ≤ lam⁻¹ := fun x hx ↦ by
    have hpos : 0 < a x 2 2 := hlam.trans_le (ha22_ge x hx)
    rw [abs_of_pos (inv_pos.mpr hpos)]
    exact inv_anti₀ hlam (ha22_ge x hx)
  let Kr : ℝ≥0 := ⟨K / lam ^ 2, by positivity⟩
  have hr_lip : LipschitzOnWith Kr r U := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro x hx y hy
    have hxp : 0 < a x 2 2 := hlam.trans_le (ha22_ge x hx)
    have hyp : 0 < a y 2 2 := hlam.trans_le (ha22_ge y hy)
    rw [Real.dist_eq, show r x - r y = (a y 2 2 - a x 2 2) / (a x 2 2 * a y 2 2) by
      simp only [r]; field_simp [hxp.ne', hyp.ne'], abs_div, abs_of_pos (mul_pos hxp hyp)]
    have hlip := (lipschitzOnWith_iff_dist_le_mul.mp (ha_lip 2 2)) y hy x hx
    rw [Real.dist_eq, dist_comm] at hlip
    have hden : lam ^ 2 ≤ a x 2 2 * a y 2 2 := by
      rw [sq]; exact mul_le_mul (ha22_ge x hx) (ha22_ge y hy) hlam.le hxp.le
    calc |a y 2 2 - a x 2 2| / (a x 2 2 * a y 2 2)
        ≤ (K * dist x y) / lam ^ 2 :=
          div_le_div₀ (by positivity) hlip (sq_pos_of_pos hlam) hden
      _ = (Kr : ℝ) * dist x y := by
          change (K * dist x y) / lam ^ 2 = (K / lam ^ 2) * dist x y
          ring
  obtain ⟨H₂₂, hH₂₂_n, hH₂₂⟩ := exists_lp_norm_le_lipschitzOnWith_smul (inv_nonneg.mpr hlam.le)
    hR_deriv hr_lip hr_bd hR_mem hR'_mem
  have hR_norm : (eLpNorm (fun x ↦ a x 2 2 * TauCeti.W1p.gradient u x 2) 2
      (volume.restrict U)).toReal ≤ Lam * ‖TauCeti.W1p.gradient u‖ :=
    (norm_mul_le_of_memLp hLam_nn hR_mem (hgu_mem 2) ((ae_restrict_mem hUm).mono fun x hx ↦ by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right (ha_bd 2 2 x hx) (abs_nonneg _))).trans
      (mul_le_mul_of_nonneg_left (hgu_le 2) hLam_nn)
  refine ⟨H₂₂, ?_, hH₂₂.congr_ae ((ae_restrict_mem hUm).mono fun x hx ↦ ?_)⟩
  · rw [he_norm, mul_one] at hH₂₂_n
    have h1 : lam⁻¹ * (eLpNorm R' 2 (volume.restrict U)).toReal ≤
        lam⁻¹ * ((eLpNorm F 2 (volume.restrict U)).toReal +
          8 * (Lam * Mtan + K * ‖TauCeti.W1p.gradient u‖)) :=
      mul_le_mul_of_nonneg_left hR'_norm (inv_nonneg.mpr hlam.le)
    have h2 : (Kr : ℝ) * (eLpNorm (fun x ↦ a x 2 2 * TauCeti.W1p.gradient u x 2) 2
        (volume.restrict U)).toReal ≤ (K / lam ^ 2) * Lam * ‖TauCeti.W1p.gradient u‖ := by
      have : (Kr : ℝ) = K / lam ^ 2 := rfl
      rw [this, mul_assoc]
      exact mul_le_mul_of_nonneg_left hR_norm (by positivity)
    linarith
  · have hpos : 0 < a x 2 2 := hlam.trans_le (ha22_ge x hx)
    simp only [r, ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]

/-! ### Main quantitative flat-interface and interior $H^2$ shift theorems -/

private lemma flatTransmission_side_h2 {B B' U : Opens Euclid3} (hUB' : U ≤ B') (hB'B : B' ≤ B)
    {a : Euclid3 → Matrix (Fin 3) (Fin 3) ℝ} {lam Lam : ℝ} {K : ℝ≥0}
    (ha : TauCeti.PDE.UniformlyEllipticOn (B : Set Euclid3) a lam Lam)
    (hKU : LipschitzOnWith K (fun x ↦ TauCeti.PDE.matrixBilinearForm (a x)) U)
    {u : TauCeti.W1p volume B 2} {F G : Euclid3 → ℝ} {DG : Euclid3 → Euclid3}
    (hF : MemLp F 2 (volume.restrict B))
    (hu : ∀ φ : 𝓓(B, ℝ),
      TauCeti.PDE.energyFormH1 a 0 0 u (TauCeti.W1p.ofTestFunctionₗ volume B 2 φ) =
        (∫ x in (B : Set Euclid3), F x * φ x) -
        ∫ x in (B : Set Euclid3) ∩ (ifUpprHlf3 : Set Euclid3),
          (DG x 2 * φ x + G x * fderiv ℝ (φ : Euclid3 → ℝ) x (EuclideanSpace.single 2 1)))
    (hU_zero : ∀ φ : 𝓓(U, ℝ), ∫ x in (B : Set Euclid3) ∩ (ifUpprHlf3 : Set Euclid3),
      (DG x 2 * φ x + G x * fderiv ℝ (φ : Euclid3 → ℝ) x (EuclideanSpace.single 2 1)) = 0)
    {Ctan : ℝ}
    (htan_B' : ∀ (k : Fin 2) (j : Fin 3), ∃ H : Lp ℝ 2 (volume.restrict B'),
      ‖H‖ ≤ Ctan * (‖TauCeti.W1p.value u‖ + ‖TauCeti.W1p.gradient u‖ +
          (eLpNorm F 2 (volume.restrict B)).toReal +
          (eLpNorm DG 2 (volume.restrict (ifUpprHlf3 : Set Euclid3))).toReal) ∧
        TauCeti.HasWeakLineDerivOn volume B'
          (fun x ↦ TauCeti.W1p.gradient u x j) H (EuclideanSpace.single k.castSucc 1)) :
    ∀ i j : Fin 3, ∃ H : Lp ℝ 2 (volume.restrict U),
      ‖H‖ ≤ max Ctan (lam⁻¹ * (1 + 8 * (Lam * Ctan + K)) + (K / lam ^ 2) * Lam) *
        (‖TauCeti.W1p.value u‖ + ‖TauCeti.W1p.gradient u‖ +
          (eLpNorm F 2 (volume.restrict B)).toReal +
          (eLpNorm DG 2 (volume.restrict (ifUpprHlf3 : Set Euclid3))).toReal) ∧
      TauCeti.HasWeakLineDerivOn volume U
        (fun x ↦ TauCeti.W1p.gradient u x j) H (EuclideanSpace.single i 1) := by
  have hlam : 0 < lam := ha.pos
  have hLam_nn : 0 ≤ Lam := ha.upper_nonneg
  let Ndata : ℝ := ‖TauCeti.W1p.value u‖ + ‖TauCeti.W1p.gradient u‖ +
    (eLpNorm F 2 (volume.restrict B)).toReal +
    (eLpNorm DG 2 (volume.restrict (ifUpprHlf3 : Set Euclid3))).toReal
  have hNdata_nn : 0 ≤ Ndata := by
    have : 0 ≤ (eLpNorm F 2 (volume.restrict B)).toReal := ENNReal.toReal_nonneg
    have : 0 ≤ (eLpNorm DG 2 (volume.restrict (ifUpprHlf3 : Set Euclid3))).toReal :=
      ENNReal.toReal_nonneg
    linarith [norm_nonneg (TauCeti.W1p.value u), norm_nonneg (TauCeti.W1p.gradient u)]
  have hUB : U ≤ B := hUB'.trans hB'B
  let uU : TauCeti.W1p volume U 2 := TauCeti.W1p.restrictL hUB u
  have hgradU_ae : TauCeti.W1p.gradient uU =ᵐ[volume.restrict U] TauCeti.W1p.gradient u :=
    TauCeti.W1p.gradient_restrictL_ae hUB u
  have hgradU_le : ‖TauCeti.W1p.gradient uU‖ ≤ ‖TauCeti.W1p.gradient u‖ := by
    rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae hgradU_ae]
    exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top _)
      (eLpNorm_mono_measure _ (Measure.restrict_mono (SetLike.coe_subset_coe.mpr hUB) le_rfl))
  have hFU : MemLp F 2 (volume.restrict U) :=
    hF.mono_measure (Measure.restrict_mono (SetLike.coe_subset_coe.mpr hUB) le_rfl)
  have hFU_le : (eLpNorm F 2 (volume.restrict U)).toReal ≤
      (eLpNorm F 2 (volume.restrict B)).toReal :=
    ENNReal.toReal_mono hF.eLpNorm_ne_top
      (eLpNorm_mono_measure _ (Measure.restrict_mono (SetLike.coe_subset_coe.mpr hUB) le_rfl))
  have htan_U : ∀ (k : Fin 2) (j : Fin 3), ∃ H : Lp ℝ 2 (volume.restrict U),
      ‖H‖ ≤ Ctan * Ndata ∧ TauCeti.HasWeakLineDerivOn volume U
        (fun x ↦ TauCeti.W1p.gradient uU x j) H (EuclideanSpace.single k.castSucc 1) := by
    intro k j
    obtain ⟨H, hHn, hH⟩ := htan_B' k j
    have hHU : MemLp (H : Euclid3 → ℝ) 2 (volume.restrict U) :=
      (Lp.memLp H).mono_measure
        (Measure.restrict_mono (SetLike.coe_subset_coe.mpr hUB') le_rfl)
    refine ⟨hHU.toLp _, ?_, ((hH.mono hUB').congr_ae (hgradU_ae.mono fun x hx ↦ by
      dsimp only; rw [hx])).congr_ae_deriv hHU.coeFn_toLp.symm⟩
    rw [Lp.norm_toLp]
    calc (eLpNorm (H : Euclid3 → ℝ) 2 (volume.restrict U)).toReal
        ≤ (eLpNorm (H : Euclid3 → ℝ) 2 (volume.restrict B')).toReal :=
          ENNReal.toReal_mono (Lp.eLpNorm_ne_top H)
            (eLpNorm_mono_measure _
              (Measure.restrict_mono (SetLike.coe_subset_coe.mpr hUB') le_rfl))
      _ = ‖H‖ := (Lp.norm_def H).symm
      _ ≤ Ctan * Ndata := hHn
  have huU : ∀ φ : 𝓓(U, ℝ),
      TauCeti.PDE.energyFormH1 a 0 0 uU (TauCeti.W1p.ofTestFunctionₗ volume U 2 φ) =
        ∫ x in (U : Set Euclid3), F x * φ x := by
    intro φ
    let ψ : 𝓓(B, ℝ) := TestFunction.monoCLM ℝ φ
    have hψ_coe : (ψ : Euclid3 → ℝ) = φ := by
      ext x; simp [ψ, TestFunction.monoCLM_apply, hUB]
    have hext : ((TauCeti.W1p0.extendByZeroL hUB
        (⟨_, TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩ : TauCeti.W1p0 volume U 2) :
          TauCeti.W1p0 volume B 2) : TauCeti.W1p volume B 2) =
        TauCeti.W1p.ofTestFunctionₗ volume B 2 ψ := by
      apply Subtype.ext
      rw [TauCeti.W1p0.coe_extendByZeroL]
      exact TauCeti.Sobolev1JetLp.extendByZeroₗᵢ_ofTestFunctionₗ hUB φ
    have h1 := TauCeti.PDE.energyFormH1_restrictL a 0 0 hUB u
      ⟨_, TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩
    rw [hext, hu ψ, hψ_coe, hU_zero φ, sub_zero] at h1
    rw [h1]
    have hsupp : ∀ x ∉ (U : Set Euclid3), F x * φ x = 0 := fun x hx ↦ by
      rw [image_eq_zero_of_notMem_tsupport fun h ↦ hx (φ.tsupport_subset h), mul_zero]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ hsupp x fun h ↦ hx (hUB h),
      ← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp]
  obtain ⟨H₂₂, hH₂₂_n, hH₂₂⟩ := exists_normal_second_deriv_bound
    (ha.mono_set (SetLike.coe_subset_coe.mpr hUB)) hKU hFU huU htan_U
  have hH₂₂_le : ‖H₂₂‖ ≤
      max Ctan (lam⁻¹ * (1 + 8 * (Lam * Ctan + K)) + (K / lam ^ 2) * Lam) * Ndata := by
    have hF_N : (eLpNorm F 2 (volume.restrict U)).toReal ≤ Ndata := by
      have : 0 ≤ (eLpNorm DG 2 (volume.restrict (ifUpprHlf3 : Set Euclid3))).toReal :=
        ENNReal.toReal_nonneg
      linarith [norm_nonneg (TauCeti.W1p.value u), norm_nonneg (TauCeti.W1p.gradient u)]
    have hG_N : ‖TauCeti.W1p.gradient uU‖ ≤ Ndata := by
      have : 0 ≤ (eLpNorm F 2 (volume.restrict B)).toReal := ENNReal.toReal_nonneg
      have : 0 ≤ (eLpNorm DG 2 (volume.restrict (ifUpprHlf3 : Set Euclid3))).toReal :=
        ENNReal.toReal_nonneg
      linarith [norm_nonneg (TauCeti.W1p.value u)]
    have hA : lam⁻¹ * ((eLpNorm F 2 (volume.restrict U)).toReal +
          8 * (Lam * (Ctan * Ndata) + K * ‖TauCeti.W1p.gradient uU‖)) ≤
        lam⁻¹ * (Ndata + 8 * (Lam * (Ctan * Ndata) + K * Ndata)) := by
      gcongr
    have hB : (K / lam ^ 2) * Lam * ‖TauCeti.W1p.gradient uU‖ ≤
        (K / lam ^ 2) * Lam * Ndata := by
      gcongr
    have hEq : lam⁻¹ * (Ndata + 8 * (Lam * (Ctan * Ndata) + K * Ndata)) +
        (K / lam ^ 2) * Lam * Ndata =
        (lam⁻¹ * (1 + 8 * (Lam * Ctan + K)) + (K / lam ^ 2) * Lam) * Ndata := by ring
    have h1 : lam⁻¹ * ((eLpNorm F 2 (volume.restrict U)).toReal +
          8 * (Lam * (Ctan * Ndata) + K * ‖TauCeti.W1p.gradient uU‖)) +
        (K / lam ^ 2) * Lam * ‖TauCeti.W1p.gradient uU‖ ≤
        (lam⁻¹ * (1 + 8 * (Lam * Ctan + K)) + (K / lam ^ 2) * Lam) * Ndata := by linarith
    exact hH₂₂_n.trans (h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hNdata_nn))
  intro i j
  fin_cases i
  · obtain ⟨H, hHn, hH⟩ := htan_U 0 j
    exact ⟨H, hHn.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hNdata_nn),
      hH.congr_ae (hgradU_ae.mono fun x hx ↦ by dsimp only; rw [hx])⟩
  · obtain ⟨H, hHn, hH⟩ := htan_U 1 j
    exact ⟨H, hHn.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hNdata_nn),
      hH.congr_ae (hgradU_ae.mono fun x hx ↦ by dsimp only; rw [hx])⟩
  · fin_cases j
    · obtain ⟨H, hHn, hH⟩ := htan_U 0 2
      have hH_in : TauCeti.HasWeakLineDerivOn volume U
          (fun x ↦ ⟪TauCeti.W1p.gradient uU x, EuclideanSpace.single 2 1⟫_ℝ)
          H (EuclideanSpace.single (0 : Fin 2).castSucc 1) :=
        hH.congr_ae (Eventually.of_forall fun x ↦ by simp [EuclideanSpace.inner_single_right])
      have hH' := TauCeti.W1p.hasWeakLineDerivOn_inner_gradient_comm hH_in
      exact ⟨H, hHn.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hNdata_nn),
        hH'.congr_ae (hgradU_ae.mono fun x hx ↦ by
          dsimp only; rw [EuclideanSpace.inner_single_right, one_mul, hx]; rfl)⟩
    · obtain ⟨H, hHn, hH⟩ := htan_U 1 2
      have hH_in : TauCeti.HasWeakLineDerivOn volume U
          (fun x ↦ ⟪TauCeti.W1p.gradient uU x, EuclideanSpace.single 2 1⟫_ℝ)
          H (EuclideanSpace.single (1 : Fin 2).castSucc 1) :=
        hH.congr_ae (Eventually.of_forall fun x ↦ by simp [EuclideanSpace.inner_single_right])
      have hH' := TauCeti.W1p.hasWeakLineDerivOn_inner_gradient_comm hH_in
      exact ⟨H, hHn.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hNdata_nn),
        hH'.congr_ae (hgradU_ae.mono fun x hx ↦ by
          dsimp only; rw [EuclideanSpace.inner_single_right, one_mul, hx]; rfl)⟩
    · exact ⟨H₂₂, hH₂₂_le, hH₂₂.congr_ae (hgradU_ae.mono fun x hx ↦ by dsimp only; rw [hx]; rfl)⟩

/-- **Quantitative flat-interface $H^2$ shift theorem.** Let $B' \Subset B \subset \mathbb{R}^3$
be open sets and $0 < \lambda \le \Lambda$, $K \ge 0$. Then there exists $C \ge 0$ (depending only
on $B, B', \lambda, \Lambda, K$) such that for every uniformly elliptic matrix field $a$ on $B$
which is $K$-Lipschitz on $B \cap \{x_2 > 0\}$ and $B \cap \{x_2 < 0\}$ separately, every weak
solution $u \in H^1(B)$ of the lifted flat-interface equation with forcing $F \in L^2(B)$ and
half-space lift $(G, DG) \in H^1(\mathbb{R}^3_+)$ admits all second weak derivatives in $L^2$ on
both $B' \cap \{x_2 > 0\}$ and $B' \cap \{x_2 < 0\}$ bounded by
$C (\|u\|_{L^2(B)} + \|\nabla u\|_{L^2(B)} + \|F\|_{L^2(B)} + \|DG\|_{L^2(\mathbb{R}^3_+)})$. -/
theorem exists_flatTransmission_h2_shift {B B' : Opens Euclid3}
    (hB'_cpt : IsCompact (closure (B' : Set Euclid3)))
    (hB'_sub : closure (B' : Set Euclid3) ⊆ B)
    {lam Lam : ℝ} (hlam : 0 < lam) (hlamLam : lam ≤ Lam) (K : ℝ≥0) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (a : Euclid3 → Matrix (Fin 3) (Fin 3) ℝ) (u : TauCeti.W1p volume B 2)
        (F : Euclid3 → ℝ) (G : Euclid3 → ℝ) (DG : Euclid3 → Euclid3),
        TauCeti.PDE.UniformlyEllipticOn (B : Set Euclid3) a lam Lam →
        AEStronglyMeasurable a (volume.restrict B) →
        LipschitzOnWith K (fun x ↦ TauCeti.PDE.matrixBilinearForm (a x))
          ((B : Set Euclid3) ∩ (ifUpprHlf3 : Set Euclid3)) →
        LipschitzOnWith K (fun x ↦ TauCeti.PDE.matrixBilinearForm (a x))
          ((B : Set Euclid3) ∩ (lowerHalf3 : Set Euclid3)) →
        MemLp F 2 (volume.restrict B) →
        MemLp G 2 (volume.restrict (ifUpprHlf3 : Set Euclid3)) →
        MemLp DG 2 (volume.restrict (ifUpprHlf3 : Set Euclid3)) →
        (∀ (k : Fin 2) (h : ℝ),
          eLpNorm (fun x : Euclid3 ↦ G (x + h • EuclideanSpace.single k.castSucc 1) - G x) 2
            (volume.restrict (ifUpprHlf3 : Set Euclid3)) ≤
          ENNReal.ofReal |h| * eLpNorm DG 2 (volume.restrict (ifUpprHlf3 : Set Euclid3))) →
        (∀ φ : Euclid3 → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
          tsupport φ ⊆ (ifUpprHlf3 : Set Euclid3) →
          ∫ x in (ifUpprHlf3 : Set Euclid3),
            (DG x 2 * φ x + G x * fderiv ℝ φ x (EuclideanSpace.single 2 1)) = 0) →
        (∀ φ : 𝓓(B, ℝ),
          TauCeti.PDE.energyFormH1 a 0 0 u (TauCeti.W1p.ofTestFunctionₗ volume B 2 φ) =
            (∫ x in (B : Set Euclid3), F x * φ x) -
            ∫ x in (B : Set Euclid3) ∩ (ifUpprHlf3 : Set Euclid3),
              (DG x 2 * φ x + G x * fderiv ℝ (φ : Euclid3 → ℝ) x (EuclideanSpace.single 2 1))) →
        (∀ i j : Fin 3, ∃ H : Lp ℝ 2 (volume.restrict (B' ⊓ ifUpprHlf3 : Opens Euclid3)),
          ‖H‖ ≤ C * (‖TauCeti.W1p.value u‖ + ‖TauCeti.W1p.gradient u‖ +
            (eLpNorm F 2 (volume.restrict B)).toReal +
            (eLpNorm DG 2 (volume.restrict (ifUpprHlf3 : Set Euclid3))).toReal) ∧
          TauCeti.HasWeakLineDerivOn volume (B' ⊓ ifUpprHlf3)
            (fun x ↦ TauCeti.W1p.gradient u x j) H (EuclideanSpace.single i 1)) ∧
        (∀ i j : Fin 3, ∃ H : Lp ℝ 2 (volume.restrict (B' ⊓ lowerHalf3 : Opens Euclid3)),
          ‖H‖ ≤ C * (‖TauCeti.W1p.value u‖ + ‖TauCeti.W1p.gradient u‖ +
            (eLpNorm F 2 (volume.restrict B)).toReal +
            (eLpNorm DG 2 (volume.restrict (ifUpprHlf3 : Set Euclid3))).toReal) ∧
          TauCeti.HasWeakLineDerivOn volume (B' ⊓ lowerHalf3)
            (fun x ↦ TauCeti.W1p.gradient u x j) H (EuclideanSpace.single i 1)) := by
  obtain ⟨η, Mη, hη, hη_range, hη_one, hη_cs, hη_ts, hMη, hηM, hgradηM⟩ :=
    hB'_cpt.exists_contDiff_cutoff_with_bounds B.isOpen hB'_sub
  obtain ⟨δ', hδ', hδ'B⟩ := hη_cs.isCompact.exists_cthickening_subset_open B.isOpen hη_ts
  let δ : ℝ := δ' / 4
  have hδ : 0 < δ := by positivity
  let K₁ : Set Euclid3 := closedBall (0 : Euclid3) (2 * δ) + tsupport η
  have hK₁_cpt : IsCompact K₁ := (isCompact_closedBall 0 _).add hη_cs.isCompact
  have hK₁_sub : K₁ ⊆ B := by
    rintro _ ⟨b, hb, y, hy, rfl⟩
    refine hδ'B (Metric.mem_cthickening_of_dist_le (b + y) y δ' (tsupport η) hy ?_)
    rw [mem_closedBall_zero_iff] at hb
    rw [dist_eq_norm, add_sub_cancel_right]
    have h2δ : 2 * δ ≤ δ' := by dsimp [δ]; linarith
    exact hb.trans h2δ
  obtain ⟨ζ, Mζ, hζ, -, hζ_one, hζ_cs, hζ_ts, hMζ, hζM, hgradζM⟩ :=
    hK₁_cpt.exists_contDiff_cutoff_with_bounds B.isOpen hK₁_sub
  have hLam_nn : 0 ≤ Lam := hlam.le.trans hlamLam
  let Ctan : ℝ := ((2 * Lam * Mη + K + 2) / lam + (2 * Mη * (K + 2)) / lam + 1) * (Mζ + 1)
  have hCtan_nn : 0 ≤ Ctan := by positivity
  let C : ℝ := max Ctan (lam⁻¹ * (1 + 8 * (Lam * Ctan + K)) + (K / lam ^ 2) * Lam)
  have hC_nn : 0 ≤ C := hCtan_nn.trans (le_max_left _ _)
  refine ⟨C, hC_nn, fun a u F G DG ha ha_meas ha_lip_up ha_lip_lo hF hG hDG
      hG_shift hG_ibp hu ↦ ?_⟩
  have htan_B' : ∀ (k : Fin 2) (j : Fin 3), ∃ H : Lp ℝ 2 (volume.restrict B'),
      ‖H‖ ≤ Ctan * (‖TauCeti.W1p.value u‖ + ‖TauCeti.W1p.gradient u‖ +
          (eLpNorm F 2 (volume.restrict B)).toReal +
          (eLpNorm DG 2 (volume.restrict (ifUpprHlf3 : Set Euclid3))).toReal) ∧
        TauCeti.HasWeakLineDerivOn volume B'
          (fun x ↦ TauCeti.W1p.gradient u x j) H (EuclideanSpace.single k.castSucc 1) := by
    intro k j
    let w : Euclid3 := EuclideanSpace.single k.castSucc 1
    have hw_norm : ‖w‖ = 1 := by simp [w, PiLp.norm_single]
    have hw2 : w 2 = 0 := by fin_cases k <;> simp [w]
    refine exists_localized_dq_deriv_bound hη hη_range hη_one hη_cs hη_ts hMη hηM hgradηM
      hδ hK₁_sub hζ hζ_one hζ_cs hζ_ts hMζ hζM hgradζM hlamLam ha ha_meas hF hG hDG hu hw_norm
      (fun t htδ ↦ ?_) (fun t ht0 htδ ψ hψ_supp ↦
        abs_integral_G_mul_grad_dq_le (isClosed_tsupport η) hδ hK₁_sub hG hDG k
          (hG_shift k) ht0 htδ ψ hψ_supp) j
    have hae_ne : ∀ᵐ x : Euclid3 ∂volume, x 2 ≠ 0 := by
      rw [ae_iff]; simpa only [not_not] using volume_hyperplane_two_eq_zero
    filter_upwards [hae_ne] with x hx2 hxη
    have hxB : x ∈ (B : Set Euclid3) := hη_ts hxη
    have hxtB : x + t • w ∈ (B : Set Euclid3) := hK₁_sub ⟨t • w, by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, hw_norm, mul_one]; linarith,
      x, hxη, add_comm _ _⟩
    have hxt2 : (x + t • w) 2 = x 2 := by simp [hw2]
    rcases lt_or_gt_of_ne hx2 with hlt | hgt
    · have h1 := ha_lip_lo.norm_sub_le ⟨hxtB, mem_lowerHalf3.mpr (hxt2.symm ▸ hlt)⟩
        ⟨hxB, mem_lowerHalf3.mpr hlt⟩
      simpa only [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, hw_norm, mul_one] using h1
    · have h1 := ha_lip_up.norm_sub_le ⟨hxtB, mem_ifUpprHlf3.mpr (hxt2.symm ▸ hgt)⟩
        ⟨hxB, mem_ifUpprHlf3.mpr hgt⟩
      simpa only [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, hw_norm, mul_one] using h1
  have hB'B : B' ≤ B := fun x hx ↦ hη_ts (subset_tsupport η (by
    have hx1 : η x = 1 := interior_subset (hη_one (subset_closure hx))
    simp [hx1]))
  refine ⟨flatTransmission_side_h2 (U := B' ⊓ ifUpprHlf3) inf_le_left hB'B ha
      (ha_lip_up.mono fun x hx ↦ ⟨hB'B hx.1, hx.2⟩) hF hu (fun φ ↦ ?_) htan_B',
    flatTransmission_side_h2 (U := B' ⊓ lowerHalf3) inf_le_left hB'B ha
      (ha_lip_lo.mono fun x hx ↦ ⟨hB'B hx.1, hx.2⟩) hF hu (fun φ ↦ ?_) htan_B'⟩
  · have hcut : ∫ x in (B : Set Euclid3) ∩ (ifUpprHlf3 : Set Euclid3),
          (DG x 2 * φ x + G x * fderiv ℝ (φ : Euclid3 → ℝ) x (EuclideanSpace.single 2 1)) =
        ∫ x in (ifUpprHlf3 : Set Euclid3),
          (DG x 2 * φ x + G x * fderiv ℝ (φ : Euclid3 → ℝ) x (EuclideanSpace.single 2 1)) := by
      calc ∫ x in (B : Set Euclid3) ∩ (ifUpprHlf3 : Set Euclid3),
            (DG x 2 * φ x + G x * fderiv ℝ (φ : Euclid3 → ℝ) x (EuclideanSpace.single 2 1))
          = ∫ x in (ifUpprHlf3 : Set Euclid3), (B : Set Euclid3).indicator
              (fun x ↦ DG x 2 * φ x +
                G x * fderiv ℝ (φ : Euclid3 → ℝ) x (EuclideanSpace.single 2 1)) x := by
            rw [integral_indicator B.isOpen.measurableSet,
              Measure.restrict_restrict B.isOpen.measurableSet]
        _ = ∫ x in (ifUpprHlf3 : Set Euclid3),
              (DG x 2 * φ x + G x * fderiv ℝ (φ : Euclid3 → ℝ) x (EuclideanSpace.single 2 1)) := by
            refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
            by_cases hxB : x ∈ (B : Set Euclid3)
            · rw [indicator_of_mem hxB]
            · have hnot : x ∉ tsupport (φ : Euclid3 → ℝ) :=
                fun h ↦ hxB (hB'B (φ.tsupport_subset h).1)
              rw [indicator_of_notMem hxB]
              dsimp only
              rw [image_eq_zero_of_notMem_tsupport hnot, fderiv_of_notMem_tsupport ℝ hnot]
              simp
    rw [hcut]
    exact hG_ibp φ (φ.contDiff.of_le (by simp)) φ.hasCompactSupport
      (φ.tsupport_subset.trans inter_subset_right)
  · refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
    have hnot : x ∉ tsupport (φ : Euclid3 → ℝ) := fun h ↦ by
      have hlt : x 2 < 0 := mem_lowerHalf3.mp (φ.tsupport_subset h).2
      have hgt : 0 < x 2 := mem_ifUpprHlf3.mp hx.2
      linarith
    rw [image_eq_zero_of_notMem_tsupport hnot, fderiv_of_notMem_tsupport ℝ hnot]
    simp

/-- **Quantitative interior $H^2$ shift theorem.** Let $B' \Subset B \subset \mathbb{R}^3$ be open
sets and $0 < \lambda \le \Lambda$, $K \ge 0$. Then there exists $C \ge 0$ (depending only on
$B, B', \lambda, \Lambda, K$) such that for every uniformly elliptic $K$-Lipschitz matrix field $a$
on $B$ and every weak solution $u \in H^1(B)$ of $-\mathrm{div}(a \nabla u) = F$ with
$F \in L^2(B)$, all second weak derivatives of $u$ on $B'$ lie in $L^2(B')$ and are bounded by
$C (\|u\|_{L^2(B)} + \|\nabla u\|_{L^2(B)} + \|F\|_{L^2(B)})$. -/
theorem exists_interior_h2_shift {B B' : Opens Euclid3}
    (hB'_cpt : IsCompact (closure (B' : Set Euclid3)))
    (hB'_sub : closure (B' : Set Euclid3) ⊆ B)
    {lam Lam : ℝ} (hlam : 0 < lam) (hlamLam : lam ≤ Lam) (K : ℝ≥0) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (a : Euclid3 → Matrix (Fin 3) (Fin 3) ℝ) (u : TauCeti.W1p volume B 2) (F : Euclid3 → ℝ),
        TauCeti.PDE.UniformlyEllipticOn (B : Set Euclid3) a lam Lam →
        LipschitzOnWith K (fun x ↦ TauCeti.PDE.matrixBilinearForm (a x)) B →
        MemLp F 2 (volume.restrict B) →
        (∀ φ : 𝓓(B, ℝ),
          TauCeti.PDE.energyFormH1 a 0 0 u (TauCeti.W1p.ofTestFunctionₗ volume B 2 φ) =
            ∫ x in (B : Set Euclid3), F x * φ x) →
        ∀ i j : Fin 3, ∃ H : Lp ℝ 2 (volume.restrict B'),
          ‖H‖ ≤ C * (‖TauCeti.W1p.value u‖ + ‖TauCeti.W1p.gradient u‖ +
            (eLpNorm F 2 (volume.restrict B)).toReal) ∧
          TauCeti.HasWeakLineDerivOn volume B'
            (fun x ↦ TauCeti.W1p.gradient u x j) H (EuclideanSpace.single i 1) := by
  obtain ⟨η, Mη, hη, hη_range, hη_one, hη_cs, hη_ts, hMη, hηM, hgradηM⟩ :=
    hB'_cpt.exists_contDiff_cutoff_with_bounds B.isOpen hB'_sub
  obtain ⟨δ', hδ', hδ'B⟩ := hη_cs.isCompact.exists_cthickening_subset_open B.isOpen hη_ts
  let δ : ℝ := δ' / 4
  have hδ : 0 < δ := by positivity
  let K₁ : Set Euclid3 := closedBall (0 : Euclid3) (2 * δ) + tsupport η
  have hK₁_cpt : IsCompact K₁ := (isCompact_closedBall 0 _).add hη_cs.isCompact
  have hK₁_sub : K₁ ⊆ B := by
    rintro _ ⟨b, hb, y, hy, rfl⟩
    refine hδ'B (Metric.mem_cthickening_of_dist_le (b + y) y δ' (tsupport η) hy ?_)
    rw [mem_closedBall_zero_iff] at hb
    rw [dist_eq_norm, add_sub_cancel_right]
    have h2δ : 2 * δ ≤ δ' := by dsimp [δ]; linarith
    exact hb.trans h2δ
  obtain ⟨ζ, Mζ, hζ, -, hζ_one, hζ_cs, hζ_ts, hMζ, hζM, hgradζM⟩ :=
    hK₁_cpt.exists_contDiff_cutoff_with_bounds B.isOpen hK₁_sub
  have hLam_nn : 0 ≤ Lam := hlam.le.trans hlamLam
  let C : ℝ := ((2 * Lam * Mη + K + 2) / lam + (2 * Mη * (K + 2)) / lam + 1) * (Mζ + 1)
  refine ⟨C, by positivity, fun a u F ha ha_lip hF hu i j ↦ ?_⟩
  let : TopologicalSpace.PseudoMetrizableSpace (Matrix (Fin 3) (Fin 3) ℝ) :=
    inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin 3 → Fin 3 → ℝ))
  have ha_meas : AEStronglyMeasurable a (volume.restrict B) :=
    (TauCeti.PDE.continuousOn_of_continuousOn_matrixBilinearForm
      ha_lip.continuousOn).aestronglyMeasurable B.isOpen.measurableSet
  have hres := exists_localized_dq_deriv_bound (G := 0) (DG := 0)
    hη hη_range hη_one hη_cs hη_ts hMη hηM hgradηM hδ hK₁_sub
    hζ hζ_one hζ_cs hζ_ts hMζ hζM hgradζM hlamLam ha ha_meas hF
    MemLp.zero MemLp.zero
    (fun φ ↦ by
      simpa only [Pi.zero_apply, PiLp.zero_apply, zero_mul, add_zero, integral_zero,
        sub_zero] using hu φ)
    (w := EuclideanSpace.single i 1) (by simp [PiLp.norm_single])
    (fun t htδ ↦ Eventually.of_forall fun x hxη ↦ by
      have hxB : x ∈ (B : Set Euclid3) := hη_ts hxη
      have hxtB : x + t • EuclideanSpace.single i 1 ∈ (B : Set Euclid3) := hK₁_sub
        ⟨t • EuclideanSpace.single i 1, by
          rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, PiLp.norm_single, norm_one,
            mul_one]; linarith, x, hxη, add_comm _ _⟩
      have h1 := ha_lip.norm_sub_le hxtB hxB
      simpa only [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, PiLp.norm_single, norm_one,
        mul_one] using h1)
    (fun _ _ _ _ _ ↦ by simp) j
  simpa only [eLpNorm_zero, ENNReal.toReal_zero, add_zero] using hres

end MeasureTheory

end
