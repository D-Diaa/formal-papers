/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.CoulombEigenfunction.GlobalRegularity
import PaperLib.Analysis.PDE.EllipticAnalytic.MorreyNirenberg
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.Analysis.Sobolev.W1p.MeasurePreserving

/-!
# Real-Analytic Structure of Coulomb Potentials and Interior Regularity

Pure-proof under standard Lean axioms of real-analyticity for multi-center Coulomb potentials on
their regular domains
and interior real-analytic regularity on `regularSet N R` for every weak Coulomb eigenfunction
`IsWeakCoulombEigenfunction R Z E ψ`:

1. **Analyticity of Coulomb potentials**: `coulombPotential` is real-analytic on `regularSet N R`
   and `coulombPotentialSmoothPair` is real-analytic on `pairRegularSet R j k`.
2. **Interior real-analyticity on `regularSet N R`**: away from all collisions, every weak Coulomb
   eigenfunction agrees almost everywhere with a real-analytic function (and is real-analytic
   everywhere on `regularSet N R` if continuous).

## Main declarations

* `analyticOnNhd_coulombPotential`, `analyticOnNhd_coulombPotentialSmoothPair`: real-analyticity
  of the Coulomb potential and smooth pair potential on their regular domains.
* `IsWeakCoulombEigenfunction.exists_analyticOnNhd_regularSet`,
  `IsWeakCoulombEigenfunction.analyticOnNhd_regularSet`: real-analyticity on `regularSet N R`.
-/

public section
noncomputable section

namespace CoulombEigenfunction

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set TopologicalSpace Topology
open scoped ContDiff Distributions ENNReal Gradient NNReal RealInnerProductSpace

/-! ### Section 1: Real-Analyticity of Coulomb Potentials -/

section PotentialAnalyticity

private lemma analyticAt_real_sqrt {c : ℝ} (hc : 0 < c) : AnalyticAt ℝ Real.sqrt c := by
  let r : ℝ := Real.sqrt c
  have hr : 0 < r := Real.sqrt_pos.mpr hc
  have hr2 : r ^ 2 = c := Real.sq_sqrt hc.le
  let sqFn : ℝ → ℝ := fun t ↦ t ^ 2
  have hsq_an : AnalyticAt ℝ sqFn r := analyticAt_id.pow 2
  have hder : deriv sqFn r = 2 * r := by
    simp [sqFn, pow_one]
  have hne : deriv sqFn r ≠ 0 := by rw [hder]; exact mul_ne_zero two_ne_zero hr.ne'
  have hinv_an : AnalyticAt ℝ (hsq_an.hasStrictDerivAt.localInverse _ _ _ hne) c := by
    simpa [sqFn, hr2] using hsq_an.analyticAt_localInverse hne
  have hev : Real.sqrt =ᶠ[𝓝 c] hsq_an.hasStrictDerivAt.localInverse _ _ _ hne := by
    have hcont : ContinuousAt Real.sqrt c := Real.continuous_sqrt.continuousAt
    filter_upwards [hcont.preimage_mem_nhds (hsq_an.hasStrictDerivAt.eventually_left_inverse hne),
      Ioi_mem_nhds hc] with y hy hy_pos
    simpa [sqFn, Real.sq_sqrt hy_pos.le] using hy.symm
  exact hinv_an.congr hev.symm

/-- `‖v‖` is real-analytic at every nonzero vector `v : EuclideanSpace ℝ (Fin d)`. -/
private lemma analyticAt_norm_of_ne_zero {d : ℕ} {v : EuclideanSpace ℝ (Fin d)} (hv : v ≠ 0) :
    AnalyticAt ℝ (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖) v := by
  have hsq : AnalyticAt ℝ (fun x : EuclideanSpace ℝ (Fin d) ↦ ∑ i : Fin d, (x i) ^ 2) v :=
    Finset.analyticAt_fun_sum _ fun i _ ↦
      ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d ↦ ℝ) i).analyticAt v).pow 2
  have hpos : 0 < ∑ i : Fin d, (v i) ^ 2 := by
    have heq : (∑ i : Fin d, (v i) ^ 2) = ‖v‖ ^ 2 := by
      simpa only [Real.norm_eq_abs, sq_abs] using (EuclideanSpace.norm_sq_eq v).symm
    rw [heq]; exact sq_pos_of_pos (norm_pos_iff.mpr hv)
  have hcomp : AnalyticAt ℝ (fun x : EuclideanSpace ℝ (Fin d) ↦
      Real.sqrt (∑ i : Fin d, (x i) ^ 2)) v :=
    (analyticAt_real_sqrt hpos).comp_of_eq hsq rfl
  refine hcomp.congr (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  have heq : (∑ i : Fin d, (x i) ^ 2) = ‖x‖ ^ 2 := by
    simpa only [Real.norm_eq_abs, sq_abs] using (EuclideanSpace.norm_sq_eq x).symm
  rw [heq, Real.sqrt_sq (norm_nonneg x)]

/-- `(1 : ℝ) / ‖g y‖` is real-analytic at `x` whenever `g` is real-analytic at `x` and
`g x ≠ 0`. -/
theorem analyticAt_inv_norm_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → EuclideanSpace ℝ (Fin 3)} {x : E} (hg : AnalyticAt ℝ g x) (hne : g x ≠ 0) :
    AnalyticAt ℝ (fun y ↦ (1 : ℝ) / ‖g y‖) x := by
  have hcomp : AnalyticAt ℝ (fun y ↦ ‖g y‖) x := (analyticAt_norm_of_ne_zero hne).comp hg
  have hinv := AnalyticAt.inv (𝕜 := ℝ) (E := E) hcomp (norm_ne_zero_iff.mpr hne)
  exact hinv.congr (Eventually.of_forall fun y ↦ by simp [one_div])

/-- The multi-center Coulomb potential `coulombPotential R Z` is real-analytic on
`regularSet N R`. -/
theorem analyticOnNhd_coulombPotential (N : ℕ) {M : ℕ}
    (R : Fin M → EuclideanSpace ℝ (Fin 3)) (Z : Fin M → ℝ) :
    AnalyticOnNhd ℝ (coulombPotential (N := N) R Z) (regularSet N R) := by
  intro x hx
  rw [mem_regularSet] at hx
  let proj : Fin N → Config N →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    fun i ↦ PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin 3)) i
  have h1 : AnalyticAt ℝ (fun y : Config N ↦ ∑ l : Fin M, ∑ j : Fin N, Z l / ‖y j - R l‖) x :=
    Finset.analyticAt_fun_sum _ fun l _ ↦ Finset.analyticAt_fun_sum _ fun j _ ↦ by
      have ha := analyticAt_const (𝕜 := ℝ) (v := Z l) (x := x) |>.mul
        (analyticAt_inv_norm_sub ((proj j).analyticAt x |>.sub analyticAt_const)
          (sub_ne_zero.mpr (hx.1 j l)))
      exact ha.congr (Eventually.of_forall fun y ↦ by simp [proj, div_eq_mul_inv])
  have h2 : AnalyticAt ℝ (fun y : Config N ↦
      ∑ j : Fin N, ∑ k : Fin N, if j < k then (1 : ℝ) / ‖y j - y k‖ else 0) x :=
    Finset.analyticAt_fun_sum _ fun j _ ↦ Finset.analyticAt_fun_sum _ fun k _ ↦ by
      split_ifs with hjk
      · exact (analyticAt_inv_norm_sub ((proj j).analyticAt x |>.sub ((proj k).analyticAt x))
          (sub_ne_zero.mpr (hx.2 j k hjk.ne))).congr
          (Eventually.of_forall fun y ↦ by simp [proj])
      · exact analyticAt_const
  rw [funext (coulombPotential_def R Z)]
  exact (h1.neg.add h2).congr (Eventually.of_forall fun _ ↦ rfl)

/-- The smooth pair potential `coulombPotentialSmoothPair R Z j k` is real-analytic on
`pairRegularSet R j k`. -/
theorem analyticOnNhd_coulombPotentialSmoothPair {N M : ℕ}
    (R : Fin M → EuclideanSpace ℝ (Fin 3)) (Z : Fin M → ℝ) (j k : Fin N) :
    AnalyticOnNhd ℝ (coulombPotentialSmoothPair R Z j k) (pairRegularSet R j k) := by
  intro x hx
  rw [mem_pairRegularSet] at hx
  let proj : Fin N → Config N →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    fun i ↦ PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin 3)) i
  have h1 : AnalyticAt ℝ (fun y : Config N ↦ ∑ l : Fin M, ∑ i : Fin N, Z l / ‖y i - R l‖) x :=
    Finset.analyticAt_fun_sum _ fun l _ ↦ Finset.analyticAt_fun_sum _ fun i _ ↦ by
      have ha := analyticAt_const (𝕜 := ℝ) (v := Z l) (x := x) |>.mul
        (analyticAt_inv_norm_sub ((proj i).analyticAt x |>.sub analyticAt_const)
          (sub_ne_zero.mpr (hx.1 i l)))
      exact ha.congr (Eventually.of_forall fun y ↦ by simp [proj, div_eq_mul_inv])
  have h2 : AnalyticAt ℝ (fun y : Config N ↦ ∑ a : Fin N, ∑ b : Fin N,
      if a < b ∧ ({a, b} : Set (Fin N)) ≠ {j, k} then (1 : ℝ) / ‖y a - y b‖ else 0) x :=
    Finset.analyticAt_fun_sum _ fun a _ ↦ Finset.analyticAt_fun_sum _ fun b _ ↦ by
      split_ifs with hab
      · exact (analyticAt_inv_norm_sub ((proj a).analyticAt x |>.sub ((proj b).analyticAt x))
          (sub_ne_zero.mpr (hx.2 a b hab.1.ne hab.2))).congr
          (Eventually.of_forall fun y ↦ by simp [proj])
      · exact analyticAt_const
  rw [funext (coulombPotentialSmoothPair_def R Z j k)]
  exact (h1.neg.add h2).congr (Eventually.of_forall fun _ ↦ rfl)

end PotentialAnalyticity

/-! ### Section 3: Interior Real-Analyticity on `regularSet N R` -/

section InteriorAnalyticity

open TauCeti

private lemma energyFormH1_const_one_zero_eq {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {W : EuclideanSpace ℝ (Fin d) → ℝ}
    (hW_an : AnalyticOnNhd ℝ W Ω) (w : W1p (volume : Measure (EuclideanSpace ℝ (Fin d))) Ω 2)
    (φ : 𝓓(Ω, ℝ)) :
    TauCeti.PDE.energyFormH1 (fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ)) 0 W w
        (W1p.ofTestFunctionₗ volume Ω 2 φ) =
      (∫ y in Ω, ⟪W1p.gradient w y, ∇ (φ : _ → ℝ) y⟫_ℝ) +
        ∫ y in Ω, W y * W1p.value w y * φ y := by
  let v := W1p.ofTestFunctionₗ volume Ω 2 φ
  have hv_val : (W1p.value v : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict Ω] φ :=
    W1p.value_ofTestFunctionₗ_ae (p := 2) φ
  have hv_grad : (W1p.gradient v : EuclideanSpace ℝ (Fin d) →
        EuclideanSpace ℝ (Fin d)) =ᵐ[volume.restrict Ω] ∇ (φ : _ → ℝ) := by
    dsimp only [v]; rw [W1p.gradient_ofTestFunctionₗ]
    exact gradientTestFunctionLp_apply_ae (mu := volume) (Omega := Ω) 2 φ
  have hW_cd : ContDiffOn ℝ ∞ W Ω := hW_an.contDiffOn Ω.isOpen.uniqueDiffOn
  have hWφ_lp : MemLp (fun y ↦ W y * φ y) 2 (volume.restrict (Ω : Set _)) := by
    have hK : IsCompact (tsupport (φ : EuclideanSpace ℝ (Fin d) → ℝ)) := φ.hasCompactSupport
    have hcont : ContinuousOn (fun y ↦ W y * φ y)
        (tsupport (φ : EuclideanSpace ℝ (Fin d) → ℝ)) :=
      (hW_cd.continuousOn.mono φ.tsupport_subset).mul φ.contDiff.continuous.continuousOn
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hcont
    have hfin : IsFiniteMeasure ((volume.restrict (Ω : Set _)).restrict
        (tsupport (φ : EuclideanSpace ℝ (Fin d) → ℝ))) := ⟨by
      rw [Measure.restrict_apply_univ]
      exact (Measure.restrict_apply_le _ _).trans_lt hK.measure_lt_top⟩
    refine MemLp.mono' ((memLp_indicator_iff_restrict
      hK.isClosed.measurableSet.nullMeasurableSet).mpr
      (memLp_const C (μ := (volume.restrict (Ω : Set _)).restrict
        (tsupport (φ : EuclideanSpace ℝ (Fin d) → ℝ))) (p := 2)))
      ((hW_cd.continuousOn.mul φ.contDiff.continuous.continuousOn).aestronglyMeasurable
        Ω.isOpen.measurableSet) ?_
    filter_upwards with y
    by_cases hy : y ∈ tsupport (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    · rw [indicator_of_mem hy]; exact hC y hy
    · rw [indicator_of_notMem hy, image_eq_zero_of_notMem_tsupport hy, mul_zero, norm_zero]
  have h1_int : Integrable (fun y ↦ ⟪W1p.gradient w y, ∇ (φ : _ → ℝ) y⟫_ℝ)
      (volume.restrict (Ω : Set _)) :=
    (L2.integrable_inner (𝕜 := ℝ) (W1p.gradient w) (W1p.gradient v)).congr
      (hv_grad.mono fun y hy ↦ by dsimp only; rw [hy])
  have h2_int : Integrable (fun y ↦ W y * W1p.value w y * φ y)
      (volume.restrict (Ω : Set _)) :=
    ((Lp.memLp (W1p.value w)).integrable_mul hWφ_lp).congr (.of_forall fun y ↦ by
      dsimp only [Pi.mul_apply]; ring)
  dsimp only [v] at hv_val hv_grad
  rw [TauCeti.PDE.energyFormH1_def, ← integral_add h1_int h2_int]
  refine integral_congr_ae ?_
  filter_upwards [hv_val, hv_grad] with y hyv hyg
  simp only [TauCeti.PDE.energyIntegrand_apply, TauCeti.PDE.jetField_apply,
    TauCeti.PDE.matrixBilinearForm_one_apply, TauCeti.PDE.driftForm_apply,
    TauCeti.PDE.massForm_apply, Pi.zero_apply, inner_zero_left, zero_mul, add_zero, hyg, hyv]
  rw [show (∇ (φ : _ → ℝ) y).ofLp ⬝ᵥ (W1p.gradient w y).ofLp =
      ⟪W1p.gradient w y, ∇ (φ : _ → ℝ) y⟫_ℝ by
    rw [real_inner_comm, PiLp.inner_apply]
    simp [dotProduct, mul_comm]]

private lemma energyFormH1_regularSet_eq_zero {N M : ℕ}
    {R : Fin M → EuclideanSpace ℝ (Fin 3)} {Z : Fin M → ℝ} {E : ℝ}
    {u1 : W1p (volume : Measure (Config N)) ⊤ 2}
    (hvar : ∀ v : W1p (volume : Measure (Config N)) ⊤ 2,
      (∫ x : Config N, ⟪W1p.gradient u1 x, W1p.gradient v x⟫_ℝ) +
          ∫ x : Config N, coulombPotential R Z x * W1p.value u1 x * W1p.value v x =
        E * ∫ x : Config N, W1p.value u1 x * W1p.value v x)
    {Ureg : Opens (Config N)}
    {Ωreg : Opens (EuclideanSpace ℝ (Fin (3 * N)))}
    (h_pre : (Ωreg : Set (EuclideanSpace ℝ (Fin (3 * N)))) =
      (configEquivEuclidean N).symm ⁻¹' (Ureg : Set _))
    (hW_an : AnalyticOnNhd ℝ
      (fun y : EuclideanSpace ℝ (Fin (3 * N)) ↦
        coulombPotential R Z ((configEquivEuclidean N).symm y) - E) Ωreg)
    (φ : 𝓓(Ωreg, ℝ)) :
    TauCeti.PDE.energyFormH1 (fun _ ↦ (1 : Matrix (Fin (3 * N)) (Fin (3 * N)) ℝ)) 0
        (fun y ↦ coulombPotential R Z ((configEquivEuclidean N).symm y) - E)
        (W1p.compAffineIsometryEquivL (configEquivEuclidean N).symm.toAffineIsometryEquiv h_pre
          (W1p.restrictL (le_top : Ureg ≤ ⊤) u1))
        (W1p.ofTestFunctionₗ volume Ωreg 2 φ) =
      ∫ y in Ωreg, (0 : ℝ) * φ y := by
  let e := configEquivEuclidean N
  let uReg : W1p (volume : Measure (Config N)) Ureg 2 := W1p.restrictL (le_top : Ureg ≤ ⊤) u1
  let w : W1p (volume : Measure (EuclideanSpace ℝ (Fin (3 * N)))) Ωreg 2 :=
    W1p.compAffineIsometryEquivL e.symm.toAffineIsometryEquiv h_pre uReg
  let W : EuclideanSpace ℝ (Fin (3 * N)) → ℝ := fun y ↦ coulombPotential R Z (e.symm y) - E
  simp only [zero_mul, integral_zero]
  rw [energyFormH1_const_one_zero_eq hW_an w φ]
  let ψt : 𝓓(Ureg, ℝ) :=
    e.symm.toContinuousLinearEquiv.transportTestFunction
      (mapsTo_iff_subset_preimage.mpr h_pre.subset) φ
  have hgrad_transport : (∫ y in Ωreg, ⟪W1p.gradient w y, ∇ (φ : _ → ℝ) y⟫_ℝ) =
      ∫ x in Ureg, ⟪W1p.gradient uReg x, ∇ (ψt : Config N → ℝ) x⟫_ℝ :=
    W1p.setIntegral_inner_gradient_compAffineIsometryEquivL e.symm h_pre uReg φ
  have hmass_transport : (∫ y in Ωreg, W y * W1p.value w y * φ y) =
      ∫ x in Ureg, (coulombPotential R Z x - E) * W1p.value uReg x * ψt x := by
    have hval_w := W1p.value_compAffineIsometryEquivL_ae e.symm.toAffineIsometryEquiv h_pre uReg
    have heq1 : (∫ y in Ωreg, W y * W1p.value w y * φ y) =
        ∫ y in Ωreg, (coulombPotential R Z (e.symm y) - E) *
          W1p.value uReg (e.symm y) * ψt (e.symm y) := by
      refine setIntegral_congr_ae Ωreg.isOpen.measurableSet ?_
      filter_upwards [(ae_restrict_iff' Ωreg.isOpen.measurableSet).mp hval_w] with y hy hy_mem
      have hψt_y : ψt (e.symm y) = φ y := by
        simp [ψt, ContinuousLinearEquiv.transportTestFunction_apply]
      rw [hy hy_mem, hψt_y]; rfl
    rw [heq1, h_pre, ← e.symm.measurePreserving.setIntegral_preimage_emb
      e.symm.toHomeomorph.measurableEmbedding
      (fun x ↦ (coulombPotential R Z x - E) * W1p.value uReg x * ψt x) (Ureg : Set _)]
  rw [hgrad_transport, hmass_transport]
  let ψ_top : 𝓓((⊤ : Opens (Config N)), ℝ) :=
    ⟨ψt, ψt.contDiff, ψt.hasCompactSupport, subset_univ _⟩
  let v_top := W1p.ofTestFunctionₗ volume (⊤ : Opens (Config N)) 2 ψ_top
  have hvar_ψ := hvar v_top
  have hv_top_val : (W1p.value v_top : Config N → ℝ) =ᵐ[volume] ψt := by
    change (W1p.value (W1p.ofTestFunctionₗ volume ⊤ 2 ψ_top) : Config N → ℝ) =ᵐ[volume]
      (ψ_top : Config N → ℝ)
    exact W1p.value_ofTestFunctionₗ_top_ae (p := 2) ψ_top
  have hv_top_grad :
      (W1p.gradient v_top : Config N → Config N) =ᵐ[volume] ∇ (ψt : Config N → ℝ) := by
    change (W1p.gradient (W1p.ofTestFunctionₗ volume ⊤ 2 ψ_top) : Config N → Config N) =ᵐ[volume]
      ∇ (ψ_top : Config N → ℝ)
    exact W1p.gradient_ofTestFunctionₗ_top_ae (p := 2) ψ_top
  have huReg_val : (W1p.value uReg : Config N → ℝ) =ᵐ[volume.restrict Ureg] W1p.value u1 :=
    W1p.value_restrictL_ae (le_top : Ureg ≤ ⊤) u1
  have huReg_grad : (W1p.gradient uReg : Config N → Config N) =ᵐ[volume.restrict Ureg]
      W1p.gradient u1 :=
    W1p.gradient_restrictL_ae (le_top : Ureg ≤ ⊤) u1
  have h_univ_grad : (∫ x in Ureg, ⟪W1p.gradient uReg x, ∇ (ψt : Config N → ℝ) x⟫_ℝ) =
      ∫ x : Config N, ⟪W1p.gradient u1 x, W1p.gradient v_top x⟫_ℝ := by
    have h1 : (∫ x in Ureg, ⟪W1p.gradient uReg x, ∇ (ψt : Config N → ℝ) x⟫_ℝ) =
        ∫ x in Ureg, ⟪W1p.gradient u1 x, ∇ (ψt : Config N → ℝ) x⟫_ℝ :=
      setIntegral_congr_ae Ureg.isOpen.measurableSet
        (((ae_restrict_iff' Ureg.isOpen.measurableSet).mp huReg_grad).mono fun x hx hx_mem ↦ by
          rw [hx hx_mem])
    have h2 : (∫ x in Ureg, ⟪W1p.gradient u1 x, ∇ (ψt : Config N → ℝ) x⟫_ℝ) =
        ∫ x : Config N, ⟪W1p.gradient u1 x, ∇ (ψt : Config N → ℝ) x⟫_ℝ := by
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
      have hx_supp : x ∉ tsupport (ψt : Config N → ℝ) := fun hs ↦ hx (ψt.tsupport_subset hs)
      have hgr0 : ∇ (ψt : Config N → ℝ) x = 0 := by
        have hev : (ψt : Config N → ℝ) =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hx_supp
        simp [gradient, hev.fderiv_eq]
      simp [hgr0]
    rw [h1, h2]
    exact integral_congr_ae (hv_top_grad.symm.mono fun x hx ↦ by dsimp only; rw [hx])
  have h_univ_mass : (∫ x in Ureg, (coulombPotential R Z x - E) * W1p.value uReg x * ψt x) =
      (∫ x : Config N, coulombPotential R Z x * W1p.value u1 x * W1p.value v_top x) -
        E * ∫ x : Config N, W1p.value u1 x * W1p.value v_top x := by
    have h1 : (∫ x in Ureg, (coulombPotential R Z x - E) * W1p.value uReg x * ψt x) =
        ∫ x in Ureg, (coulombPotential R Z x - E) * W1p.value u1 x * ψt x :=
      setIntegral_congr_ae Ureg.isOpen.measurableSet
        (((ae_restrict_iff' Ureg.isOpen.measurableSet).mp huReg_val).mono fun x hx hx_mem ↦ by
          rw [hx hx_mem])
    have h2 : (∫ x in Ureg, (coulombPotential R Z x - E) * W1p.value u1 x * ψt x) =
        ∫ x : Config N, (coulombPotential R Z x - E) * W1p.value u1 x * ψt x := by
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
      have hx_supp : x ∉ tsupport (ψt : Config N → ℝ) := fun hs ↦ hx (ψt.tsupport_subset hs)
      rw [image_eq_zero_of_notMem_tsupport hx_supp, mul_zero]
    rw [h1, h2]
    have hVψ_mem : MemLp (fun x : Config N ↦ coulombPotential R Z x * ψt x) 2 volume :=
      (memLp_coulombPotential_mul_w1p R Z v_top).ae_eq
        (hv_top_val.mono fun x hx ↦ by dsimp only; rw [hx])
    have hI_V : Integrable (fun x : Config N ↦ coulombPotential R Z x * W1p.value u1 x * ψt x)
        volume :=
      ((W1p.memLp_value u1).integrable_mul hVψ_mem).congr
        (ae_of_all _ fun _ ↦ by simp only [Pi.mul_apply]; ring)
    have hI_E : Integrable (fun x : Config N ↦ W1p.value u1 x * ψt x) volume :=
      (W1p.memLp_value u1).integrable_mul
        (ψt.contDiff.continuous.memLp_of_hasCompactSupport (p := 2) ψt.hasCompactSupport)
    have hsub : (∫ x : Config N, (coulombPotential R Z x - E) * W1p.value u1 x * ψt x) =
        (∫ x : Config N, coulombPotential R Z x * W1p.value u1 x * ψt x) -
          E * ∫ x : Config N, W1p.value u1 x * ψt x := by
      have his := integral_sub hI_V (hI_E.const_mul E)
      rw [← integral_const_mul, ← his]
      exact integral_congr_ae (ae_of_all _ fun _ ↦ by dsimp only [Pi.sub_apply]; ring)
    have h_eq1 : (∫ x : Config N, coulombPotential R Z x * W1p.value u1 x * ψt x) =
        ∫ x : Config N, coulombPotential R Z x * W1p.value u1 x * W1p.value v_top x :=
      integral_congr_ae (hv_top_val.symm.mono fun x hx ↦ by
        exact congrArg (fun t ↦ coulombPotential R Z x * W1p.value u1 x * t) hx)
    have h_eq2 : (∫ x : Config N, W1p.value u1 x * ψt x) =
        ∫ x : Config N, W1p.value u1 x * W1p.value v_top x :=
      integral_congr_ae (hv_top_val.symm.mono fun x hx ↦ by
        exact congrArg (fun t ↦ W1p.value u1 x * t) hx)
    rw [hsub, h_eq1, h_eq2]
  rw [h_univ_grad, h_univ_mass]
  linarith

private lemma exists_analyticOnNhd_regularSet_real {N M : ℕ}
    {R : Fin M → EuclideanSpace ℝ (Fin 3)} {Z : Fin M → ℝ} {E : ℝ} {ψ : Config N → ℝ}
    (hψ : IsWeakCoulombEigenfunction R Z E (fun x ↦ (ψ x : ℂ))) :
    ∃ φ : Config N → ℝ, AnalyticOnNhd ℝ φ (regularSet N R) ∧ φ =ᵐ[volume] ψ := by
  obtain ⟨u, hu_ae⟩ := hψ.exists_wkp_two_real
  let u1 : W1p (volume : Measure (Config N)) ⊤ 2 := Wkp.lowerOrder 1 u
  have hu1_ae : (W1p.value u1 : Config N → ℝ) =ᵐ[volume] ψ := by
    rw [Wkp.value_lowerOrder_one]; exact hu_ae
  have hu1_eig : IsWeakCoulombEigenfunction R Z E (fun x ↦ (W1p.value u1 x : ℂ)) :=
    hψ.congr_ae (hu1_ae.symm.mono fun x hx ↦ by dsimp only; rw [hx])
  have hvar := (isWeakCoulombEigenfunction_w1p_iff R Z E u1).mp hu1_eig
  let e : Config N ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (3 * N)) := configEquivEuclidean N
  let Ureg : Opens (Config N) := ⟨regularSet N R, isOpen_regularSet N R⟩
  let Ωreg : Opens (EuclideanSpace ℝ (Fin (3 * N))) :=
    ⟨e '' regularSet N R, e.toHomeomorph.isOpenMap _ (isOpen_regularSet N R)⟩
  have h_pre : (Ωreg : Set (EuclideanSpace ℝ (Fin (3 * N)))) = e.symm ⁻¹' (Ureg : Set _) := by
    ext y; simp [Ωreg, Ureg, e.image_eq_preimage_symm]
  let uReg : W1p (volume : Measure (Config N)) Ureg 2 := W1p.restrictL (le_top : Ureg ≤ ⊤) u1
  let w : W1p (volume : Measure (EuclideanSpace ℝ (Fin (3 * N)))) Ωreg 2 :=
    W1p.compAffineIsometryEquivL e.symm.toAffineIsometryEquiv h_pre uReg
  let W : EuclideanSpace ℝ (Fin (3 * N)) → ℝ := fun y ↦ coulombPotential R Z (e.symm y) - E
  have hW_an : AnalyticOnNhd ℝ W Ωreg := by
    intro y hy
    have hy_reg : e.symm y ∈ regularSet N R := by simpa [h_pre, Ureg] using hy
    exact ((analyticOnNhd_coulombPotential N R Z _ hy_reg).comp
      (e.symm.toContinuousLinearMap.analyticAt y)).sub analyticAt_const
  have hw_pde : ∀ φ : 𝓓(Ωreg, ℝ),
      TauCeti.PDE.energyFormH1 (fun _ ↦ (1 : Matrix (Fin (3 * N)) (Fin (3 * N)) ℝ)) 0 W w
          (W1p.ofTestFunctionₗ volume Ωreg 2 φ) =
        ∫ y in Ωreg, (0 : ℝ) * φ y :=
    fun φ ↦ energyFormH1_regularSet_eq_zero hvar h_pre hW_an φ
  obtain ⟨g, hg_an, hwg, -⟩ :=
    TauCeti.PDE.exists_analyticOnNhd_ae_eq_of_forall_energyFormH1_ofTestFunctionₗ
      hW_an analyticOnNhd_const hw_pde
  refine ⟨fun x ↦ g (e x), fun x hx ↦ ?_, ?_⟩
  · exact (hg_an (e x) (mem_image_of_mem e hx)).comp (e.toContinuousLinearMap.analyticAt x)
  · have hw_ae : (W1p.value w : EuclideanSpace ℝ (Fin (3 * N)) → ℝ) =ᵐ[volume.restrict Ωreg]
        fun y ↦ W1p.value uReg (e.symm y) :=
      W1p.value_compAffineIsometryEquivL_ae e.symm.toAffineIsometryEquiv h_pre uReg
    have hg_uReg : (fun x ↦ g (e x)) =ᵐ[volume.restrict Ureg] W1p.value uReg := by
      have h1 : (fun y ↦ g y) =ᵐ[volume.restrict Ωreg] fun y ↦ W1p.value uReg (e.symm y) :=
        hwg.symm.trans hw_ae
      have h1' := (ae_restrict_iff' Ωreg.isOpen.measurableSet).mp h1
      have h2' := e.measurePreserving.quasiMeasurePreserving.tendsto_ae.eventually h1'
      refine (ae_restrict_iff' Ureg.isOpen.measurableSet).mpr (h2'.mono fun x hx hx_mem ↦ ?_)
      have hxe : e x ∈ (Ωreg : Set (EuclideanSpace ℝ (Fin (3 * N)))) :=
        mem_image_of_mem e hx_mem
      simpa using hx hxe
    have h_restrict : (fun x ↦ g (e x)) =ᵐ[volume.restrict (regularSet N R)] ψ :=
      hg_uReg.trans ((W1p.value_restrictL_ae (le_top : Ureg ≤ ⊤) u1).trans
        (ae_restrict_of_ae hu1_ae))
    have h_ae_reg := (ae_restrict_iff' (isOpen_regularSet N R).measurableSet).mp h_restrict
    filter_upwards [h_ae_reg, ae_iff.mpr (volume_compl_regularSet N R)] with x hx1 hx2
    exact hx1 (by simpa using hx2)

/-- **Interior real-analyticity on `regularSet N R` (L² version):** every weak Coulomb
eigenfunction $\psi \in L^2(\mathrm{Config}\,N)$ agrees almost everywhere with a function $\varphi$
that is real-analytic on the collision-free domain `regularSet N R`. -/
theorem IsWeakCoulombEigenfunction.exists_analyticOnNhd_regularSet {N M : ℕ}
    {R : Fin M → EuclideanSpace ℝ (Fin 3)} {Z : Fin M → ℝ} {E : ℝ} {ψ : Config N → ℂ}
    (hψ : IsWeakCoulombEigenfunction R Z E ψ) :
    ∃ φ : Config N → ℂ, AnalyticOnNhd ℝ φ (regularSet N R) ∧ φ =ᵐ[volume] ψ := by
  obtain ⟨φRe, hRe_an, hRe_ae⟩ :=
    exists_analyticOnNhd_regularSet_real (isWeakCoulombEigenfunction_re hψ)
  obtain ⟨φIm, hIm_an, hIm_ae⟩ :=
    exists_analyticOnNhd_regularSet_real (isWeakCoulombEigenfunction_im hψ)
  refine ⟨fun x ↦ (φRe x : ℂ) + Complex.I * (φIm x : ℂ), fun x hx ↦ ?_, ?_⟩
  · have h1 : AnalyticAt ℝ (fun y ↦ (φRe y : ℂ)) x :=
      (Complex.ofRealCLM.analyticAt (φRe x)).comp (hRe_an x hx)
    have h2 : AnalyticAt ℝ (fun y ↦ Complex.I * (φIm y : ℂ)) x :=
      analyticAt_const.mul ((Complex.ofRealCLM.analyticAt (φIm x)).comp (hIm_an x hx))
    exact h1.add h2
  · filter_upwards [hRe_ae, hIm_ae] with x h1 h2
    rw [h1, h2, mul_comm Complex.I, Complex.re_add_im]

/-- **Interior real-analyticity on `regularSet N R` (continuous version):** any continuous weak
Coulomb eigenfunction $\psi$ is real-analytic everywhere on `regularSet N R`. -/
theorem IsWeakCoulombEigenfunction.analyticOnNhd_regularSet {N M : ℕ}
    {R : Fin M → EuclideanSpace ℝ (Fin 3)} {Z : Fin M → ℝ} {E : ℝ} {ψ : Config N → ℂ}
    (hψ : IsWeakCoulombEigenfunction R Z E ψ) (hcont : ContinuousOn ψ (regularSet N R)) :
    AnalyticOnNhd ℝ ψ (regularSet N R) := by
  obtain ⟨φ, hφ_an, hφ_ae⟩ := hψ.exists_analyticOnNhd_regularSet
  have heq : EqOn φ ψ (regularSet N R) :=
    Measure.eqOn_open_of_ae_eq (ae_restrict_of_ae hφ_ae) (isOpen_regularSet N R)
      hφ_an.continuousOn hcont
  intro x hx
  have hev : φ =ᶠ[𝓝 x] ψ :=
    Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨regularSet N R, (isOpen_regularSet N R).mem_nhds hx, heq⟩
  exact (hφ_an x hx).congr hev

end InteriorAnalyticity

end CoulombEigenfunction
