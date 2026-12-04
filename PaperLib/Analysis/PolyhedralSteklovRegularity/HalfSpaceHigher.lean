/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.PolyhedralSteklovRegularity.HalfSpaceRobin
public import TauCeti.Analysis.PDE.Regularity.DifferentiatedEquation
public import TauCeti.Analysis.Sobolev.Wkp.Leibniz
import TauCeti.Analysis.Distribution.TestFunction.Integral
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.Sobolev.W1p.Density
import TauCeti.Analysis.Sobolev.W1p.Symmetry
import TauCeti.Analysis.Sobolev.WeakDeriv.Symmetry
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.Topology.Instances.Matrix

/-!
# Half-Space Robin $H^3$ Regularity

This module upgrades half-space Robin $W^{2,2}$ regularity to global $W^{3,2}$ regularity up to
the flat boundary when the coefficients are smooth with bounded derivatives through order 2 and
satisfy the normal decoupling condition $a_{0, j}(0, y) = \delta_{0, j}$, and the Robin weight
$\beta \in C^\infty_c(E)$.

## Main declarations

* `TauCeti.exists_w32_of_halfSpaceD_robin`: half-space Robin $H^3$ regularity.
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Module Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Matrix NNReal Topology

namespace TauCeti

/-! ### Half-space Robin $H^3$ regularity -/

section HalfSpaceHigherRegularity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Product of a continuous compactly supported function with a directional gradient component is
integrable on `halfSpaceD`. -/
private lemma integrable_mul_inner_gradient
    {g : EuclideanSpace ℝ (Fin (finrank ℝ E + 1)) → ℝ}
    (hg_cont : Continuous g) (hg_cpt : HasCompactSupport g)
    (w : W1p volume (halfSpaceD (E := E)) 2)
    (v : EuclideanSpace ℝ (Fin (finrank ℝ E + 1))) :
    Integrable (fun x ↦ g x * ⟪W1p.gradient w x, v⟫_ℝ)
      (volume.restrict (halfSpaceD (E := E))) :=
  ((hg_cont.memLp_of_hasCompactSupport (p := 2) hg_cpt).restrict _).integrable_mul
    ((Lp.memLp (W1p.gradient w)).inner_const v)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- `L²` membership of the differentiated elliptic RHS along any direction `v`. -/
private lemma memLp_diff_rhs
    {a : EuclideanSpace ℝ (Fin (finrank ℝ E + 1)) →
      Matrix (Fin (finrank ℝ E + 1)) (Fin (finrank ℝ E + 1)) ℝ}
    {Ma : ℝ} (ha_cd : ∀ i j, ContDiff ℝ ∞ (fun x ↦ a x i j))
    (ha_d1 : ∀ i j x v, ‖fderiv ℝ (fun y ↦ a y i j) x v‖ ≤ Ma * ‖v‖)
    (ha_d2 : ∀ i j x v w,
      ‖fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ a z i j) y v) x w‖ ≤ Ma * ‖v‖ * ‖w‖)
    (F u : W1p volume (halfSpaceD (E := E)) 2)
    (D : Fin (finrank ℝ E + 1) → W1p volume (halfSpaceD (E := E)) 2)
    (v : EuclideanSpace ℝ (Fin (finrank ℝ E + 1))) :
    MemLp (fun x ↦ ⟪W1p.gradient F x, v⟫_ℝ +
      ∑ i, ∑ j,
        (fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ a z i j) y v) x
            (EuclideanSpace.basisFun (Fin (finrank ℝ E + 1)) ℝ i) *
            ⟪W1p.gradient u x, EuclideanSpace.basisFun (Fin (finrank ℝ E + 1)) ℝ j⟫_ℝ +
          fderiv ℝ (fun y ↦ a y i j) x v *
            ⟪W1p.gradient (D j) x, EuclideanSpace.basisFun (Fin (finrank ℝ E + 1)) ℝ i⟫_ℝ))
      2 (volume.restrict (halfSpaceD (E := E))) := by
  set b := EuclideanSpace.basisFun (Fin (finrank ℝ E + 1)) ℝ
  refine ((Lp.memLp (W1p.gradient F)).inner_const v).add
    (memLp_finsetSum Finset.univ fun i _ ↦ memLp_finsetSum Finset.univ fun j _ ↦ ?_)
  have h1_cd : Continuous fun x ↦
      fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ a z i j) y v) x (b i) :=
    ((((ha_cd i j).fderiv_right (m := ∞) (by simp)).clm_apply
      (contDiff_const (c := v))).continuous_fderiv (by simp)).clm_apply
      (continuous_const (y := b i))
  have h2_cd : Continuous fun x ↦ fderiv ℝ (fun y ↦ a y i j) x v :=
    ((ha_cd i j).continuous_fderiv (by simp)).clm_apply (continuous_const (y := v))
  have h1 : MemLp (fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ a z i j) y v) x (b i))
      ⊤ (volume.restrict (halfSpaceD (E := E))) :=
    memLp_top_of_bound h1_cd.aestronglyMeasurable (Ma * ‖v‖ * ‖b i‖)
      (.of_forall fun x ↦ ha_d2 i j x v (b i))
  have h2 : MemLp (fun x ↦ fderiv ℝ (fun y ↦ a y i j) x v)
      ⊤ (volume.restrict (halfSpaceD (E := E))) :=
    memLp_top_of_bound h2_cd.aestronglyMeasurable (Ma * ‖v‖)
      (.of_forall fun x ↦ ha_d1 i j x v)
  exact (h1.mul ((Lp.memLp (W1p.gradient u)).inner_const (b j))).add
    (h2.mul ((Lp.memLp (W1p.gradient (D j))).inner_const (b i)))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Entrywise expansion of `energyFormH1 a 0 0 w v` when `∇v =ᵐ ∇ψ` for `ψ ∈ C^∞_c`. -/
private theorem energyFormH1_eq_sum_sum_smooth
    {a : EuclideanSpace ℝ (Fin (finrank ℝ E + 1)) →
      Matrix (Fin (finrank ℝ E + 1)) (Fin (finrank ℝ E + 1)) ℝ}
    (ha_cd : ∀ i j, ContDiff ℝ ∞ (fun x ↦ a x i j))
    (w v : W1p volume (halfSpaceD (E := E)) 2)
    {ψ : EuclideanSpace ℝ (Fin (finrank ℝ E + 1)) → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hgv : W1p.gradient v =ᵐ[volume.restrict (halfSpaceD (E := E))] ∇ ψ) :
    PDE.energyFormH1 a 0 0 w v =
      ∑ i, ∑ j, ∫ x in halfSpaceD (E := E),
        a x i j * fderiv ℝ ψ x (EuclideanSpace.basisFun (Fin (finrank ℝ E + 1)) ℝ i) *
          ⟪W1p.gradient w x, EuclideanSpace.basisFun (Fin (finrank ℝ E + 1)) ℝ j⟫_ℝ := by
  set b := EuclideanSpace.basisFun (Fin (finrank ℝ E + 1)) ℝ
  rw [PDE.energyFormH1_zero_zero_eq_setIntegral]
  have hI : ∀ i j, Integrable (fun x ↦ a x i j * fderiv ℝ ψ x (b i) *
      ⟪W1p.gradient w x, b j⟫_ℝ) (volume.restrict (halfSpaceD (E := E))) := fun i j ↦
    integrable_mul_inner_gradient
      ((ha_cd i j).continuous.mul
        ((hψ.continuous_fderiv (by simp)).clm_apply (continuous_const (y := b i))))
      ((hψc.fderiv_apply (𝕜 := ℝ) (b i)).mul_left) w (b j)
  have hsum_inner : ∀ i, ∑ j, ∫ x in halfSpaceD (E := E),
        a x i j * fderiv ℝ ψ x (b i) * ⟪W1p.gradient w x, b j⟫_ℝ =
      ∫ x in halfSpaceD (E := E),
        ∑ j, a x i j * fderiv ℝ ψ x (b i) * ⟪W1p.gradient w x, b j⟫_ℝ := fun i ↦
    (integral_finsetSum _ fun j _ ↦ hI i j).symm
  simp_rw [hsum_inner]
  rw [← integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hI i j]
  refine integral_congr_ae ?_
  filter_upwards [hgv] with x hx
  rw [hx, PDE.matrixBilinearForm_apply, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hi : (∇ ψ x) i = fderiv ℝ ψ x (b i) := by
    rw [← EuclideanSpace.inner_basisFun_real, inner_gradient_left]
  have hj : (W1p.gradient w x) j = ⟪W1p.gradient w x, b j⟫_ℝ := by
    rw [EuclideanSpace.inner_basisFun_real]
  rw [hi, hj]
  ring

/-- Part (A) of tangential differentiation: integrate the leading elliptic form by parts in
tangential direction `b m.succ`. -/
private theorem robin_tangential_partA
    {a : EuclideanSpace ℝ (Fin (finrank ℝ E + 1)) →
      Matrix (Fin (finrank ℝ E + 1)) (Fin (finrank ℝ E + 1)) ℝ}
    (ha_cd : ∀ i j, ContDiff ℝ ∞ (fun x ↦ a x i j))
    {u : W1p volume (halfSpaceD (E := E)) 2}
    (D : Fin (finrank ℝ E + 1) → W1p volume (halfSpaceD (E := E)) 2)
    (hDu : ∀ j, HasWeakLineDerivOn volume (halfSpaceD (E := E))
      (W1p.value u) (W1p.value (D j)) (EuclideanSpace.basisFun (Fin (finrank ℝ E + 1)) ℝ j))
    (hD_grad : ∀ j, (W1p.value (D j) : EuclideanSpace ℝ (Fin (finrank ℝ E + 1)) → ℝ)
      =ᵐ[volume.restrict (halfSpaceD (E := E))]
      fun x ↦ ⟪W1p.gradient u x, EuclideanSpace.basisFun (Fin (finrank ℝ E + 1)) ℝ j⟫_ℝ)
    (m : Fin (finrank ℝ E))
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (finrank ℝ E + 1)))), ℝ))
    {vφ vφ_k : W1p volume (halfSpaceD (E := E)) 2}
    (hvφ_grad : W1p.gradient vφ =ᵐ[volume.restrict (halfSpaceD (E := E))] ∇ (φ : _ → ℝ))
    (hvφk_grad : W1p.gradient vφ_k =ᵐ[volume.restrict (halfSpaceD (E := E))]
      ∇ ((LineDeriv.lineDerivOp
        (EuclideanSpace.basisFun (Fin (finrank ℝ E + 1)) ℝ m.succ) φ : _ → ℝ))) :
    let b := EuclideanSpace.basisFun (Fin (finrank ℝ E + 1)) ℝ
    PDE.energyFormH1 a 0 0 (D m.succ) vφ =
      -PDE.energyFormH1 a 0 0 u vφ_k -
        ∑ i, ∑ j, ∫ x in halfSpaceD (E := E),
          fderiv ℝ (fun y ↦ a y i j) x (b m.succ) * ⟪W1p.gradient u x, b j⟫_ℝ *
            fderiv ℝ (φ : _ → ℝ) x (b i) := by
  intro b
  let k : Fin (finrank ℝ E + 1) := m.succ
  let bk : EuclideanSpace ℝ (Fin (finrank ℝ E + 1)) := b k
  let φ_k : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (finrank ℝ E + 1)))), ℝ) :=
    LineDeriv.lineDerivOp bk φ
  have hbk0 : bk 0 = 0 := by simp [bk, b, k, EuclideanSpace.basisFun_apply]
  rw [energyFormH1_eq_sum_sum_smooth ha_cd (D k) vφ φ.contDiff φ.hasCompactSupport hvφ_grad,
    energyFormH1_eq_sum_sum_smooth ha_cd u vφ_k φ_k.contDiff φ_k.hasCompactSupport hvφk_grad,
    ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  let χ_ij : EuclideanSpace ℝ (Fin (finrank ℝ E + 1)) → ℝ :=
    fun x ↦ a x i j * fderiv ℝ (φ : _ → ℝ) x (b i)
  have hφ_bi_cd : ContDiff ℝ ∞ (fun x ↦ fderiv ℝ (φ : _ → ℝ) x (b i)) :=
    (φ.contDiff.fderiv_right (m := ∞) (by simp)).clm_apply (contDiff_const (c := b i))
  have hχ_ij_cd : ContDiff ℝ ∞ χ_ij := (ha_cd i j).mul hφ_bi_cd
  have hχ_ij_cpt : HasCompactSupport χ_ij :=
    (φ.hasCompactSupport.fderiv_apply (𝕜 := ℝ) (b i)).mul_left
  have h1 := setIntegral_fderiv_mul_value_add_mul_inner_gradient_halfSpaceD
    (D j) χ_ij (hχ_ij_cd.of_le (by simp)) hχ_ij_cpt bk
  simp only [hbk0, zero_mul, neg_zero] at h1
  have hsymm_grad : (fun x ↦ ⟪bk, W1p.gradient (D j) x⟫_ℝ)
      =ᵐ[volume.restrict (halfSpaceD (E := E))] fun x ↦ ⟪W1p.gradient (D k) x, b j⟫_ℝ := by
    have hcomm_j := (hDu j).comm ((W1p.hasWeakFDerivOn (D j)).hasWeakLineDerivOn bk) (hDu k)
    have hcomm_k := (W1p.hasWeakFDerivOn (D k)).hasWeakLineDerivOn (b j)
    exact (hcomm_j.ae_eq hcomm_k).mono fun x hx ↦ by
      simpa only [innerSL_apply_apply, real_inner_comm] using hx
  have hfderiv_χ : ∀ x, fderiv ℝ χ_ij x bk =
      fderiv ℝ (fun y ↦ a y i j) x bk * fderiv ℝ (φ : _ → ℝ) x (b i) +
      a x i j * fderiv ℝ (φ_k : _ → ℝ) x (b i) := fun x ↦ by
    have hmul := fderiv_fun_mul ((ha_cd i j).differentiable (by simp) x)
      (hφ_bi_cd.differentiable (by simp) x)
    have happ := congrArg (fun L : _ →L[ℝ] ℝ ↦ L bk) hmul
    simp only [add_apply, smul_apply, smul_eq_mul] at happ
    have hsymm_φ : fderiv ℝ (fun y ↦ fderiv ℝ (φ : _ → ℝ) y (b i)) x bk =
        fderiv ℝ (φ_k : _ → ℝ) x (b i) := by
      have hc := TestFunction.lineDeriv_lineDerivOp_comm φ (b i) bk x
      rw [((LineDeriv.lineDerivOp (b i) φ).contDiff.differentiable (by simp)
            x).lineDeriv_eq_fderiv,
          (φ_k.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv] at hc
      have heq_bi : (fun y ↦ fderiv ℝ (φ : _ → ℝ) y (b i)) =
          (LineDeriv.lineDerivOp (b i) φ : _ → ℝ) :=
        funext fun y ↦ (TestFunction.lineDerivOp_apply_eq_fderiv φ (b i) y).symm
      rw [heq_bi]
      exact hc
    change (fderiv ℝ (fun y ↦ a y i j * fderiv ℝ (φ : _ → ℝ) y (b i)) x) bk = _
    rw [happ, hsymm_φ]
    ring
  have hI_1 : Integrable (fun x ↦ fderiv ℝ (fun y ↦ a y i j) x bk *
      fderiv ℝ (φ : _ → ℝ) x (b i) * ⟪W1p.gradient u x, b j⟫_ℝ)
      (volume.restrict (halfSpaceD (E := E))) :=
    integrable_mul_inner_gradient
      ((((ha_cd i j).continuous_fderiv (by simp)).clm_apply (continuous_const (y := bk))).mul
        hφ_bi_cd.continuous)
      ((φ.hasCompactSupport.fderiv_apply (𝕜 := ℝ) (b i)).mul_left) u (b j)
  have hI_2 : Integrable (fun x ↦ a x i j *
      fderiv ℝ (φ_k : _ → ℝ) x (b i) * ⟪W1p.gradient u x, b j⟫_ℝ)
      (volume.restrict (halfSpaceD (E := E))) :=
    integrable_mul_inner_gradient
      ((ha_cd i j).continuous.mul
        ((φ_k.contDiff.continuous_fderiv (by simp)).clm_apply (continuous_const (y := b i))))
      ((φ_k.hasCompactSupport.fderiv_apply (𝕜 := ℝ) (b i)).mul_left) u (b j)
  have hI_3 : Integrable (fun x ↦ a x i j *
      fderiv ℝ (φ : _ → ℝ) x (b i) * ⟪W1p.gradient (D k) x, b j⟫_ℝ)
      (volume.restrict (halfSpaceD (E := E))) :=
    integrable_mul_inner_gradient
      ((ha_cd i j).continuous.mul hφ_bi_cd.continuous)
      ((φ.hasCompactSupport.fderiv_apply (𝕜 := ℝ) (b i)).mul_left) (D k) (b j)
  have h1' : ∫ x in halfSpaceD (E := E),
      ((fderiv ℝ (fun y ↦ a y i j) x bk * fderiv ℝ (φ : _ → ℝ) x (b i) *
          ⟪W1p.gradient u x, b j⟫_ℝ +
        a x i j * fderiv ℝ (φ_k : _ → ℝ) x (b i) * ⟪W1p.gradient u x, b j⟫_ℝ) +
        a x i j * fderiv ℝ (φ : _ → ℝ) x (b i) * ⟪W1p.gradient (D k) x, b j⟫_ℝ) = 0 := by
    rw [← h1]
    refine integral_congr_ae ?_
    filter_upwards [hD_grad j, hsymm_grad] with x hx1 hx2
    rw [hfderiv_χ x, hx1, hx2]
    change _ = _ + a x i j * fderiv ℝ (φ : _ → ℝ) x (b i) * _
    ring
  have hI_12 : Integrable (fun x ↦ fderiv ℝ (fun y ↦ a y i j) x bk *
      fderiv ℝ (φ : _ → ℝ) x (b i) * ⟪W1p.gradient u x, b j⟫_ℝ +
      a x i j * fderiv ℝ (φ_k : _ → ℝ) x (b i) * ⟪W1p.gradient u x, b j⟫_ℝ)
      (volume.restrict (halfSpaceD (E := E))) := hI_1.add hI_2
  rw [integral_add hI_12 hI_3, integral_add hI_1 hI_2] at h1'
  have hreord : ∫ x in halfSpaceD (E := E), fderiv ℝ (fun y ↦ a y i j) x bk *
        ⟪W1p.gradient u x, b j⟫_ℝ * fderiv ℝ (φ : _ → ℝ) x (b i) =
      ∫ x in halfSpaceD (E := E), fderiv ℝ (fun y ↦ a y i j) x bk *
        fderiv ℝ (φ : _ → ℝ) x (b i) * ⟪W1p.gradient u x, b j⟫_ℝ :=
    integral_congr_ae (.of_forall fun x ↦ by ring)
  rw [hreord]
  linarith

/-- Part (B) of tangential differentiation: integrate `-∑ i j ∫ (∂_k a_{ij}) (∂_j u) (∂_i φ)` by
parts using the normal boundary decoupling `a_{0, j}(0, y) = δ_{0, j}`. -/
private theorem robin_tangential_partB
    {a : EuclideanSpace ℝ (Fin (finrank ℝ E + 1)) →
      Matrix (Fin (finrank ℝ E + 1)) (Fin (finrank ℝ E + 1)) ℝ}
    (ha_cd : ∀ i j, ContDiff ℝ ∞ (fun x ↦ a x i j))
    (ha_bdry : ∀ y : E, ∀ j : Fin (finrank ℝ E + 1),
      a (eSplit (WithLp.toLp 2 ((0 : ℝ), y))) 0 j = if j = 0 then 1 else 0)
    {u : W1p volume (halfSpaceD (E := E)) 2}
    (D : Fin (finrank ℝ E + 1) → W1p volume (halfSpaceD (E := E)) 2)
    (hD_grad : ∀ j, (W1p.value (D j) : EuclideanSpace ℝ (Fin (finrank ℝ E + 1)) → ℝ)
      =ᵐ[volume.restrict (halfSpaceD (E := E))]
      fun x ↦ ⟪W1p.gradient u x, EuclideanSpace.basisFun (Fin (finrank ℝ E + 1)) ℝ j⟫_ℝ)
    (m : Fin (finrank ℝ E))
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (finrank ℝ E + 1)))), ℝ)) :
    let b := EuclideanSpace.basisFun (Fin (finrank ℝ E + 1)) ℝ;
    -(∑ i, ∑ j, ∫ x in halfSpaceD (E := E),
        fderiv ℝ (fun y ↦ a y i j) x (b m.succ) * ⟪W1p.gradient u x, b j⟫_ℝ *
          fderiv ℝ (φ : _ → ℝ) x (b i)) =
      ∑ i, ∑ j, ∫ x in halfSpaceD (E := E),
        (fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ a z i j) y (b m.succ)) x (b i) *
            ⟪W1p.gradient u x, b j⟫_ℝ +
          fderiv ℝ (fun y ↦ a y i j) x (b m.succ) * ⟪W1p.gradient (D j) x, b i⟫_ℝ) * φ x := by
  intro b
  set bE := stdOrthonormalBasis ℝ E
  let bk : EuclideanSpace ℝ (Fin (finrank ℝ E + 1)) := b m.succ
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hda_cd : ContDiff ℝ ∞ (fun x ↦ fderiv ℝ (fun y ↦ a y i j) x bk) :=
    ((ha_cd i j).fderiv_right (m := ∞) (by simp)).clm_apply (contDiff_const (c := bk))
  let χ_ij : EuclideanSpace ℝ (Fin (finrank ℝ E + 1)) → ℝ :=
    fun x ↦ fderiv ℝ (fun y ↦ a y i j) x bk * φ x
  have hχ_ij_cd : ContDiff ℝ ∞ χ_ij := hda_cd.mul φ.contDiff
  have hχ_ij_cpt : HasCompactSupport χ_ij := φ.hasCompactSupport.mul_left
  have hibp := setIntegral_fderiv_mul_value_add_mul_inner_gradient_halfSpaceD
    (D j) χ_ij (hχ_ij_cd.of_le (by simp)) hχ_ij_cpt (b i)
  have hbdry0 : (b i) 0 * ∫ y : E, halfSpaceTraceD (D j) y *
      χ_ij (eSplit (WithLp.toLp 2 ((0 : ℝ), y))) = 0 := by
    by_cases hi0 : i = 0
    · subst hi0
      have hda0 : ∀ y : E,
          fderiv ℝ (fun z ↦ a z 0 j) (eSplit (WithLp.toLp 2 ((0 : ℝ), y))) bk = 0 := by
        intro y
        have hconst : ∀ t : ℝ,
            a (eSplit (WithLp.toLp 2 ((0 : ℝ), y)) + t • bk) 0 j =
              if j = 0 then 1 else 0 := fun t ↦ by
          have hpt : eSplit (WithLp.toLp 2 ((0 : ℝ), y)) + t • bk =
              eSplit (WithLp.toLp 2 ((0 : ℝ), y + t • bE m)) := by
            rw [show bk = eSplit (WithLp.toLp 2 ((0 : ℝ), bE m)) from
                (eSplit_basis_succ m).symm,
              ← map_smul, ← map_add]
            congr 1; apply WithLp.ofLp_injective; apply Prod.ext <;> simp
          rw [hpt, ha_bdry]
        have hd : HasDerivAt (fun t : ℝ ↦
            a (eSplit (WithLp.toLp 2 ((0 : ℝ), y)) + t • bk) 0 j)
            (fderiv ℝ (fun z ↦ a z 0 j) (eSplit (WithLp.toLp 2 ((0 : ℝ), y))) bk) 0 := by
          have hpt0 : eSplit (WithLp.toLp 2 ((0 : ℝ), y)) + (0 : ℝ) • bk =
              eSplit (WithLp.toLp 2 ((0 : ℝ), y)) := by simp
          have h1 : HasFDerivAt (fun z ↦ a z 0 j)
              (fderiv ℝ (fun z ↦ a z 0 j) (eSplit (WithLp.toLp 2 ((0 : ℝ), y))))
              (eSplit (WithLp.toLp 2 ((0 : ℝ), y)) + (0 : ℝ) • bk) := by
            rw [hpt0]
            exact ((ha_cd 0 j).differentiable (by simp) _).hasFDerivAt
          have h2 : HasDerivAt (fun t : ℝ ↦ eSplit (WithLp.toLp 2 ((0 : ℝ), y)) + t • bk)
              bk 0 := by
            simpa using ((hasDerivAt_id (0 : ℝ)).smul_const bk).const_add
              (eSplit (WithLp.toLp 2 ((0 : ℝ), y)))
          exact h1.comp_hasDerivAt 0 h2
        have hd0 : HasDerivAt (fun t : ℝ ↦
            a (eSplit (WithLp.toLp 2 ((0 : ℝ), y)) + t • bk) 0 j) 0 0 := by
          simpa only [hconst] using hasDerivAt_const (0 : ℝ) (if j = 0 then (1 : ℝ) else 0)
        exact hd.unique hd0
      simp [χ_ij, hda0]
    · simp [b, EuclideanSpace.basisFun_apply, hi0]
  rw [hbdry0, neg_zero] at hibp
  have hfd_χ : ∀ x, fderiv ℝ χ_ij x (b i) =
      fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ a z i j) y bk) x (b i) * φ x +
      fderiv ℝ (fun y ↦ a y i j) x bk * fderiv ℝ (φ : _ → ℝ) x (b i) := fun x ↦ by
    have hmul := fderiv_fun_mul (hda_cd.differentiable (by simp) x)
      (φ.contDiff.differentiable (by simp) x)
    have happ := congrArg (fun L : _ →L[ℝ] ℝ ↦ L (b i)) hmul
    simp only [add_apply, smul_apply, smul_eq_mul] at happ
    change (fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ a z i j) y bk * φ y) x) (b i) = _
    rw [happ]
    ring
  have hI1 : Integrable (fun x ↦ fderiv ℝ (fun y ↦ a y i j) x bk *
      ⟪W1p.gradient u x, b j⟫_ℝ * fderiv ℝ (φ : _ → ℝ) x (b i))
      (volume.restrict (halfSpaceD (E := E))) :=
    (integrable_mul_inner_gradient
      (hda_cd.continuous.mul
        ((φ.contDiff.continuous_fderiv (by simp)).clm_apply (continuous_const (y := b i))))
      ((φ.hasCompactSupport.fderiv_apply (𝕜 := ℝ) (b i)).mul_left) u (b j)).congr
      (.of_forall fun x ↦ by simp only [Pi.mul_apply]; ring)
  have hI2 : Integrable (fun x ↦
      (fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ a z i j) y bk) x (b i) *
          ⟪W1p.gradient u x, b j⟫_ℝ +
        fderiv ℝ (fun y ↦ a y i j) x bk * ⟪W1p.gradient (D j) x, b i⟫_ℝ) * φ x)
      (volume.restrict (halfSpaceD (E := E))) := by
    have hi1 := integrable_mul_inner_gradient
      (((hda_cd.continuous_fderiv (by simp)).clm_apply (continuous_const (y := b i))).mul
        φ.contDiff.continuous)
      φ.hasCompactSupport.mul_left u (b j)
    have hi2 := integrable_mul_inner_gradient
      (hda_cd.continuous.mul φ.contDiff.continuous)
      φ.hasCompactSupport.mul_left (D j) (b i)
    exact (hi1.add hi2).congr (.of_forall fun x ↦ by simp only [Pi.add_apply, Pi.mul_apply]; ring)
  have hsum0 : ∫ x in halfSpaceD (E := E),
      (fderiv ℝ (fun y ↦ a y i j) x bk * ⟪W1p.gradient u x, b j⟫_ℝ *
          fderiv ℝ (φ : _ → ℝ) x (b i) +
        (fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ a z i j) y bk) x (b i) *
            ⟪W1p.gradient u x, b j⟫_ℝ +
          fderiv ℝ (fun y ↦ a y i j) x bk * ⟪W1p.gradient (D j) x, b i⟫_ℝ) * φ x) = 0 := by
    rw [← hibp]
    refine integral_congr_ae ?_
    filter_upwards [hD_grad j] with x hx
    rw [hfd_χ x, hx, real_inner_comm (b i)]
    change _ = _ + fderiv ℝ (fun y ↦ a y i j) x bk * φ x * _
    ring
  rw [integral_add hI1 hI2] at hsum0
  linarith

/-- Part (D) of tangential differentiation: boundary tangential integration by parts for the Robin
trace term. -/
private theorem robin_tangential_partD
    {β : E → ℝ} (hβ_cd : ContDiff ℝ ∞ β) (hβ_cpt : HasCompactSupport β)
    {u : W1p volume (halfSpaceD (E := E)) 2}
    (D : Fin (finrank ℝ E + 1) → W1p volume (halfSpaceD (E := E)) 2)
    (hD_grad : ∀ j, (W1p.value (D j) : EuclideanSpace ℝ (Fin (finrank ℝ E + 1)) → ℝ)
      =ᵐ[volume.restrict (halfSpaceD (E := E))]
      fun x ↦ ⟪W1p.gradient u x, EuclideanSpace.basisFun (Fin (finrank ℝ E + 1)) ℝ j⟫_ℝ)
    (m : Fin (finrank ℝ E))
    {g_b : Wkp volume (halfSpaceD (E := E)) 2 2}
    (hg_b_tr : (halfSpaceTraceD (Wkp.firstOrder 1 g_b) : E → ℝ) =ᵐ[volume]
      fun y ↦ fderiv ℝ β y (stdOrthonormalBasis ℝ E m) * halfSpaceTraceD u y)
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (finrank ℝ E + 1)))), ℝ))
    {vφ vφ_k : W1p volume (halfSpaceD (E := E)) 2}
    (htr_vφ : (halfSpaceTraceD vφ : E → ℝ) =ᵐ[volume]
      fun y ↦ φ (eSplit (WithLp.toLp 2 ((0 : ℝ), y))))
    (htr_vφk : (halfSpaceTraceD vφ_k : E → ℝ) =ᵐ[volume]
      fun y ↦ fderiv ℝ (fun z : E ↦ φ (eSplit (WithLp.toLp 2 ((0 : ℝ), z)))) y
        (stdOrthonormalBasis ℝ E m)) :
    -(∫ y : E, β y * halfSpaceTraceD u y * halfSpaceTraceD vφ_k y) =
      (∫ y : E, β y * halfSpaceTraceD (D m.succ) y * halfSpaceTraceD vφ y) +
        ∫ y : E, halfSpaceTraceD (Wkp.firstOrder 1 g_b) y * halfSpaceTraceD vφ y := by
  set bE := stdOrthonormalBasis ℝ E
  let k : Fin (finrank ℝ E + 1) := m.succ
  let β'_m : E → ℝ := fun y ↦ fderiv ℝ β y (bE m)
  have hβ'_cd : ContDiff ℝ ∞ β'_m :=
    (hβ_cd.fderiv_right (m := ∞) (by simp)).clm_apply (contDiff_const (c := bE m))
  have hβ'_cpt : HasCompactSupport β'_m := hβ_cpt.fderiv_apply (𝕜 := ℝ) (bE m)
  let φE : E → ℝ := fun y ↦ φ (eSplit (WithLp.toLp 2 ((0 : ℝ), y)))
  have hφE_cd : ContDiff ℝ ∞ φE := by
    let emb : E →L[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ E + 1)) :=
      eSplit.toContinuousLinearMap.comp
        ((WithLp.linearEquiv 2 ℝ (ℝ × E)).symm.toContinuousLinearEquiv.toContinuousLinearMap
          |>.comp (ContinuousLinearMap.inr ℝ ℝ E))
    exact φ.contDiff.comp emb.contDiff
  have hβφE_cd : ContDiff ℝ ∞ (fun y ↦ β y * φE y) := hβ_cd.mul hφE_cd
  have hβφE_cpt : HasCompactSupport (fun y ↦ β y * φE y) := hβ_cpt.mul_right
  have hDu_pull : HasWeakLineDerivOn volume (normalHalfSpace (E := E) 0)
      (W1p.value (pullHalfSpaceD u)) (W1p.value (pullHalfSpaceD (D k)))
      (WithLp.toLp 2 ((0 : ℝ), bE m)) := by
    have hmp := measurePreserving_eSplit_halfSpaceD (E := E)
    have hmaps : Set.MapsTo (eSplit (E := E)).toContinuousLinearEquiv
        (normalHalfSpace (E := E) 0 : Set _) (halfSpaceD (E := E) : Set _) := by
      intro x hx
      change eSplit x ∈ (halfSpaceD (E := E) : Set _)
      rw [SetLike.mem_coe, mem_halfSpaceD]
      simpa [eSplit_apply_zero] using hx
    have h1 := ((W1p.hasWeakFDerivOn u).comp_continuousLinearEquiv
      (eSplit (E := E)).toContinuousLinearEquiv (eSplit (E := E)).measurePreserving
      hmaps).hasWeakLineDerivOn (WithLp.toLp 2 ((0 : ℝ), bE m))
    have h2 : (fun x ↦ innerSL ℝ (W1p.gradient u (eSplit x))
        (eSplit (WithLp.toLp 2 ((0 : ℝ), bE m))))
        =ᵐ[volume.restrict (normalHalfSpace (E := E) 0)]
        W1p.value (pullHalfSpaceD (D k)) := by
      filter_upwards [hmp.quasiMeasurePreserving.ae_eq_comp (hD_grad k),
        value_pullHalfSpaceD_ae (D k)] with x h1 h2
      simp only [Function.comp_apply] at h1
      rw [h2]
      change ⟪W1p.gradient u (eSplit x), eSplit (WithLp.toLp 2 ((0 : ℝ), bE m))⟫_ℝ =
        W1p.value (D k) (eSplit x)
      rw [eSplit_basis_succ, h1]
    exact (h1.congr_ae (value_pullHalfSpaceD_ae u).symm).congr_ae_deriv h2
  have htrace_ibp := setIntegral_halfSpaceTrace_mul_fderiv (pullHalfSpaceD u)
    (pullHalfSpaceD (D k)) (bE m) hDu_pull hβφE_cd hβφE_cpt
  simp only [← halfSpaceTraceD_apply] at htrace_ibp
  have hfd_βφE : ∀ y, fderiv ℝ (fun z ↦ β z * φE z) y (bE m) =
      β'_m y * φE y + β y * fderiv ℝ φE y (bE m) := fun y ↦ by
    have hmul := fderiv_fun_mul (hβ_cd.differentiable (by simp) y)
      (hφE_cd.differentiable (by simp) y)
    have happ := congrArg (fun L : _ →L[ℝ] ℝ ↦ L (bE m)) hmul
    simp only [add_apply, smul_apply, smul_eq_mul] at happ
    rw [happ]
    change β y * fderiv ℝ φE y (bE m) + φE y * β'_m y = _
    ring
  have hI1 : Integrable (fun y ↦ halfSpaceTraceD u y * (β'_m y * φE y)) volume := by
    have hc : Continuous fun y ↦ β'_m y * φE y := hβ'_cd.continuous.mul hφE_cd.continuous
    exact (Lp.memLp _).integrable_mul
      (hc.memLp_of_hasCompactSupport (p := 2) hβ'_cpt.mul_right)
  have hI2 : Integrable
      (fun y ↦ halfSpaceTraceD u y * (β y * fderiv ℝ φE y (bE m))) volume := by
    have hc : Continuous fun y ↦ β y * fderiv ℝ φE y (bE m) :=
      hβ_cd.continuous.mul
        ((hφE_cd.continuous_fderiv (by simp)).clm_apply (continuous_const (y := bE m)))
    exact (Lp.memLp _).integrable_mul
      (hc.memLp_of_hasCompactSupport (p := 2) hβ_cpt.mul_right)
  have hR_split : ∫ y : E, halfSpaceTraceD u y * fderiv ℝ (fun z ↦ β z * φE z) y (bE m) =
      (∫ y : E, halfSpaceTraceD u y * (β'_m y * φE y)) +
      (∫ y : E, halfSpaceTraceD u y * (β y * fderiv ℝ φE y (bE m))) := by
    rw [← integral_add hI1 hI2]
    exact integral_congr_ae (.of_forall fun y ↦ by dsimp only; rw [hfd_βφE y]; ring)
  rw [hR_split] at htrace_ibp
  have hA1 : ∫ y : E, β y * halfSpaceTraceD u y * halfSpaceTraceD vφ_k y =
      ∫ y : E, halfSpaceTraceD u y * (β y * fderiv ℝ φE y (bE m)) := by
    refine integral_congr_ae ?_
    filter_upwards [htr_vφk] with y hy; rw [hy]; ring
  have hA2 : ∫ y : E, β y * halfSpaceTraceD (D k) y * halfSpaceTraceD vφ y =
      ∫ y : E, halfSpaceTraceD (D k) y * (β y * φE y) := by
    refine integral_congr_ae ?_
    filter_upwards [htr_vφ] with y hy; rw [hy]; ring
  have hA3 : ∫ y : E, halfSpaceTraceD (Wkp.firstOrder 1 g_b) y * halfSpaceTraceD vφ y =
      ∫ y : E, halfSpaceTraceD u y * (β'_m y * φE y) := by
    refine integral_congr_ae ?_
    filter_upwards [hg_b_tr, htr_vφ] with y h1 h2; rw [h1, h2]; ring
  rw [hA1, hA2, hA3]
  linarith

/-- Test-function Robin identity for a tangential derivative `D m.succ` of a weak Robin
solution. -/
private theorem robin_tangential_testFun
    {a : EuclideanSpace ℝ (Fin (finrank ℝ E + 1)) →
      Matrix (Fin (finrank ℝ E + 1)) (Fin (finrank ℝ E + 1)) ℝ}
    (ha_cd : ∀ i j, ContDiff ℝ ∞ (fun x ↦ a x i j))
    (ha_bdry : ∀ y : E, ∀ j : Fin (finrank ℝ E + 1),
      a (eSplit (WithLp.toLp 2 ((0 : ℝ), y))) 0 j = if j = 0 then 1 else 0)
    {β : E → ℝ} (hβ_cd : ContDiff ℝ ∞ β) (hβ_cpt : HasCompactSupport β)
    {F u : W1p volume (halfSpaceD (E := E)) 2}
    (hu : ∀ v : W1p volume (halfSpaceD (E := E)) 2,
      PDE.energyFormH1 a 0 0 u v -
        ∫ y : E, β y * halfSpaceTraceD u y * halfSpaceTraceD v y =
        ∫ x in halfSpaceD (E := E), W1p.value F x * W1p.value v x)
    (D : Fin (finrank ℝ E + 1) → W1p volume (halfSpaceD (E := E)) 2)
    (hDu : ∀ j, HasWeakLineDerivOn volume (halfSpaceD (E := E))
      (W1p.value u) (W1p.value (D j)) (EuclideanSpace.basisFun (Fin (finrank ℝ E + 1)) ℝ j))
    (hD_grad : ∀ j, (W1p.value (D j) : EuclideanSpace ℝ (Fin (finrank ℝ E + 1)) → ℝ)
      =ᵐ[volume.restrict (halfSpaceD (E := E))]
      fun x ↦ ⟪W1p.gradient u x, EuclideanSpace.basisFun (Fin (finrank ℝ E + 1)) ℝ j⟫_ℝ)
    (m : Fin (finrank ℝ E))
    {g_b : Wkp volume (halfSpaceD (E := E)) 2 2}
    (hg_b_tr : (halfSpaceTraceD (Wkp.firstOrder 1 g_b) : E → ℝ) =ᵐ[volume]
      fun y ↦ fderiv ℝ β y (stdOrthonormalBasis ℝ E m) * halfSpaceTraceD u y)
    {f_k : Lp ℝ 2 (volume.restrict (halfSpaceD (E := E)))}
    (hf_k_ae : (f_k : EuclideanSpace ℝ (Fin (finrank ℝ E + 1)) → ℝ)
      =ᵐ[volume.restrict (halfSpaceD (E := E))] fun x ↦
        ⟪W1p.gradient F x, EuclideanSpace.basisFun (Fin (finrank ℝ E + 1)) ℝ m.succ⟫_ℝ +
        ∑ i, ∑ j,
          (fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ a z i j) y
              (EuclideanSpace.basisFun (Fin (finrank ℝ E + 1)) ℝ m.succ)) x
              (EuclideanSpace.basisFun (Fin (finrank ℝ E + 1)) ℝ i) *
              ⟪W1p.gradient u x, EuclideanSpace.basisFun (Fin (finrank ℝ E + 1)) ℝ j⟫_ℝ +
            fderiv ℝ (fun y ↦ a y i j) x
              (EuclideanSpace.basisFun (Fin (finrank ℝ E + 1)) ℝ m.succ) *
              ⟪W1p.gradient (D j) x, EuclideanSpace.basisFun (Fin (finrank ℝ E + 1)) ℝ i⟫_ℝ))
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (finrank ℝ E + 1)))), ℝ)) :
    let vφ : W1p volume (halfSpaceD (E := E)) 2 :=
      W1p.restrictL (le_top (a := halfSpaceD (E := E))) (W1p.ofTestFunctionₗ volume ⊤ 2 φ)
    PDE.energyFormH1 a 0 0 (D m.succ) vφ -
      ∫ y : E, β y * halfSpaceTraceD (D m.succ) y * halfSpaceTraceD vφ y =
      (∫ x in halfSpaceD (E := E), f_k x * W1p.value vφ x) +
        ∫ y : E, halfSpaceTraceD (Wkp.firstOrder 1 g_b) y * halfSpaceTraceD vφ y := by
  intro vφ
  set b := EuclideanSpace.basisFun (Fin (finrank ℝ E + 1)) ℝ
  set bE := stdOrthonormalBasis ℝ E
  let bk : EuclideanSpace ℝ (Fin (finrank ℝ E + 1)) := b m.succ
  have hbk0 : bk 0 = 0 := by simp [bk, b, EuclideanSpace.basisFun_apply]
  let R : W1p (volume : Measure (EuclideanSpace ℝ (Fin (finrank ℝ E + 1)))) ⊤ 2 →L[ℝ]
      W1p volume (halfSpaceD (E := E)) 2 := W1p.restrictL (le_top (a := halfSpaceD (E := E)))
  let φ_k : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (finrank ℝ E + 1)))), ℝ) :=
    LineDeriv.lineDerivOp bk φ
  let vφ_k : W1p volume (halfSpaceD (E := E)) 2 := R (W1p.ofTestFunctionₗ volume ⊤ 2 φ_k)
  have hval_R : ∀ ψ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (finrank ℝ E + 1)))), ℝ),
      W1p.value (R (W1p.ofTestFunctionₗ volume ⊤ 2 ψ))
        =ᵐ[volume.restrict (halfSpaceD (E := E))] ψ := fun ψ ↦ by
    refine (W1p.value_restrictL_ae le_top _).trans ?_
    rw [W1p.value_ofTestFunctionₗ]
    have h := testFunctionLp_apply_ae (mu := volume) (Omega := ⊤) 2 ψ
    simp only [Opens.coe_top, Measure.restrict_univ] at h
    exact h.filter_mono (ae_mono Measure.restrict_le_self)
  have hgrad_R : ∀ ψ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (finrank ℝ E + 1)))), ℝ),
      W1p.gradient (R (W1p.ofTestFunctionₗ volume ⊤ 2 ψ))
        =ᵐ[volume.restrict (halfSpaceD (E := E))] ∇ (ψ : _ → ℝ) := fun ψ ↦ by
    refine (W1p.gradient_restrictL_ae le_top _).trans ?_
    rw [W1p.gradient_ofTestFunctionₗ]
    have h := gradientTestFunctionLp_apply_ae (mu := volume) (Omega := ⊤) 2 ψ
    simp only [Opens.coe_top, Measure.restrict_univ] at h
    exact h.filter_mono (ae_mono Measure.restrict_le_self)
  have hvφk_val : W1p.value vφ_k =ᵐ[volume.restrict (halfSpaceD (E := E))]
      fun x ↦ fderiv ℝ (φ : _ → ℝ) x bk :=
    (hval_R φ_k).mono fun x hx ↦ by rw [hx]; exact TestFunction.lineDerivOp_apply_eq_fderiv φ bk x
  have htr_vφ : (halfSpaceTraceD vφ : E → ℝ) =ᵐ[volume]
      fun y ↦ φ (eSplit (WithLp.toLp 2 ((0 : ℝ), y))) :=
    halfSpaceTraceD_ofTestFunction_restrictL_ae φ
  have htr_vφk : (halfSpaceTraceD vφ_k : E → ℝ) =ᵐ[volume]
      fun y ↦ fderiv ℝ (fun z : E ↦ φ (eSplit (WithLp.toLp 2 ((0 : ℝ), z)))) y (bE m) := by
    filter_upwards [halfSpaceTraceD_ofTestFunction_restrictL_ae φ_k] with y hy
    rw [hy, TestFunction.lineDerivOp_apply_eq_fderiv]
    let emb : E →L[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ E + 1)) :=
      eSplit.toContinuousLinearMap.comp
        ((WithLp.linearEquiv 2 ℝ (ℝ × E)).symm.toContinuousLinearEquiv.toContinuousLinearMap
          |>.comp (ContinuousLinearMap.inr ℝ ℝ E))
    have hcomp := (φ.contDiff.differentiable (by simp) (emb y)).hasFDerivAt.comp y emb.hasFDerivAt
    rw [show (fun z : E ↦ φ (eSplit (WithLp.toLp 2 ((0 : ℝ), z)))) = φ ∘ emb from rfl,
      hcomp.fderiv, ContinuousLinearMap.comp_apply]
    change fderiv ℝ (φ : _ → ℝ) (eSplit (WithLp.toLp 2 ((0 : ℝ), y))) bk =
      fderiv ℝ (φ : _ → ℝ) (eSplit (WithLp.toLp 2 ((0 : ℝ), y)))
        (eSplit (WithLp.toLp 2 ((0 : ℝ), bE m)))
    rw [eSplit_basis_succ]
  have hEq_A := robin_tangential_partA ha_cd D hDu hD_grad m φ (hgrad_R φ) (hgrad_R φ_k)
  have hEq_B := robin_tangential_partB ha_cd ha_bdry D hD_grad m φ
  have hEq_C : -(∫ x in halfSpaceD (E := E), W1p.value F x * W1p.value vφ_k x) =
      ∫ x in halfSpaceD (E := E), ⟪W1p.gradient F x, bk⟫_ℝ * φ x := by
    have hibp := setIntegral_fderiv_mul_value_add_mul_inner_gradient_halfSpaceD
      F φ (φ.contDiff.of_le (by simp)) φ.hasCompactSupport bk
    simp only [hbk0, zero_mul, neg_zero] at hibp
    have hI1 : Integrable (fun x ↦ fderiv ℝ (φ : _ → ℝ) x bk * W1p.value F x)
        (volume.restrict (halfSpaceD (E := E))) :=
      ((((φ.contDiff.continuous_fderiv (by simp)).clm_apply
        (continuous_const (y := bk))).memLp_of_hasCompactSupport (p := 2)
          (φ.hasCompactSupport.fderiv_apply (𝕜 := ℝ) bk)).restrict _).integrable_mul
        (Lp.memLp (W1p.value F))
    have hI2 : Integrable (fun x ↦ φ x * ⟪bk, W1p.gradient F x⟫_ℝ)
        (volume.restrict (halfSpaceD (E := E))) :=
      ((φ.contDiff.continuous.memLp_of_hasCompactSupport (p := 2) φ.hasCompactSupport).restrict
        _).integrable_mul ((Lp.memLp (W1p.gradient F)).const_inner bk)
    rw [integral_add hI1 hI2] at hibp
    have hL : ∫ x in halfSpaceD (E := E), W1p.value F x * W1p.value vφ_k x =
        ∫ x in halfSpaceD (E := E), fderiv ℝ (φ : _ → ℝ) x bk * W1p.value F x := by
      refine integral_congr_ae ?_
      filter_upwards [hvφk_val] with x hx; rw [hx]; ring
    have hR : ∫ x in halfSpaceD (E := E), ⟪W1p.gradient F x, bk⟫_ℝ * φ x =
        ∫ x in halfSpaceD (E := E), φ x * ⟪bk, W1p.gradient F x⟫_ℝ :=
      integral_congr_ae (.of_forall fun x ↦ by dsimp only; rw [real_inner_comm]; ring)
    rw [hL, hR]; linarith
  have hEq_D := robin_tangential_partD hβ_cd hβ_cpt D hD_grad m hg_b_tr φ htr_vφ htr_vφk
  have hsol_k := hu vφ_k
  have hfk_eq : ∫ x in halfSpaceD (E := E), f_k x * W1p.value vφ x =
      (∫ x in halfSpaceD (E := E), ⟪W1p.gradient F x, bk⟫_ℝ * φ x) +
      ∑ i, ∑ j, ∫ x in halfSpaceD (E := E),
        (fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ a z i j) y bk) x (b i) *
            ⟪W1p.gradient u x, b j⟫_ℝ +
          fderiv ℝ (fun y ↦ a y i j) x bk * ⟪W1p.gradient (D j) x, b i⟫_ℝ) * φ x := by
    have hI_F : Integrable (fun x ↦ ⟪W1p.gradient F x, bk⟫_ℝ * φ x)
        (volume.restrict (halfSpaceD (E := E))) :=
      ((Lp.memLp (W1p.gradient F)).inner_const bk).integrable_mul
        ((φ.contDiff.continuous.memLp_of_hasCompactSupport (p := 2) φ.hasCompactSupport).restrict
          _)
    have hI_ij : ∀ i j, Integrable (fun x ↦
        (fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ a z i j) y bk) x (b i) *
            ⟪W1p.gradient u x, b j⟫_ℝ +
          fderiv ℝ (fun y ↦ a y i j) x bk * ⟪W1p.gradient (D j) x, b i⟫_ℝ) * φ x)
        (volume.restrict (halfSpaceD (E := E))) := fun i j ↦ by
      have hda_cd : ContDiff ℝ ∞ (fun x ↦ fderiv ℝ (fun y ↦ a y i j) x bk) :=
        ((ha_cd i j).fderiv_right (m := ∞) (by simp)).clm_apply (contDiff_const (c := bk))
      have hi1 := integrable_mul_inner_gradient
        (((hda_cd.continuous_fderiv (by simp)).clm_apply (continuous_const (y := b i))).mul
          φ.contDiff.continuous)
        φ.hasCompactSupport.mul_left u (b j)
      have hi2 := integrable_mul_inner_gradient
        (hda_cd.continuous.mul φ.contDiff.continuous)
        φ.hasCompactSupport.mul_left (D j) (b i)
      exact (hi1.add hi2).congr (.of_forall fun x ↦ by simp only [Pi.add_apply, Pi.mul_apply]; ring)
    have hsum_ij : ∑ i, ∑ j, ∫ x in halfSpaceD (E := E),
        (fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ a z i j) y bk) x (b i) *
            ⟪W1p.gradient u x, b j⟫_ℝ +
          fderiv ℝ (fun y ↦ a y i j) x bk * ⟪W1p.gradient (D j) x, b i⟫_ℝ) * φ x =
        ∫ x in halfSpaceD (E := E), (∑ i, ∑ j,
          (fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ a z i j) y bk) x (b i) *
              ⟪W1p.gradient u x, b j⟫_ℝ +
            fderiv ℝ (fun y ↦ a y i j) x bk * ⟪W1p.gradient (D j) x, b i⟫_ℝ)) * φ x := by
      have h1 : ∀ i, ∑ j, ∫ x in halfSpaceD (E := E),
            (fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ a z i j) y bk) x (b i) *
                ⟪W1p.gradient u x, b j⟫_ℝ +
              fderiv ℝ (fun y ↦ a y i j) x bk * ⟪W1p.gradient (D j) x, b i⟫_ℝ) * φ x =
          ∫ x in halfSpaceD (E := E), ∑ j,
            (fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ a z i j) y bk) x (b i) *
                ⟪W1p.gradient u x, b j⟫_ℝ +
              fderiv ℝ (fun y ↦ a y i j) x bk * ⟪W1p.gradient (D j) x, b i⟫_ℝ) * φ x :=
        fun i ↦ (integral_finsetSum Finset.univ fun j _ ↦ hI_ij i j).symm
      simp_rw [h1]
      rw [← integral_finsetSum Finset.univ fun i _ ↦
        integrable_finsetSum Finset.univ fun j _ ↦ hI_ij i j]
      exact integral_congr_ae (.of_forall fun x ↦ by simp [Finset.sum_mul])
    have hI_sum : Integrable (fun x ↦ (∑ i, ∑ j,
        (fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ a z i j) y bk) x (b i) *
            ⟪W1p.gradient u x, b j⟫_ℝ +
          fderiv ℝ (fun y ↦ a y i j) x bk * ⟪W1p.gradient (D j) x, b i⟫_ℝ)) * φ x)
        (volume.restrict (halfSpaceD (E := E))) :=
      (integrable_finsetSum Finset.univ fun i _ ↦
        integrable_finsetSum Finset.univ fun j _ ↦ hI_ij i j).congr
        (.of_forall fun x ↦ by simp [Finset.sum_mul])
    rw [hsum_ij, ← integral_add hI_F hI_sum]
    refine integral_congr_ae ?_
    filter_upwards [hf_k_ae, hval_R φ] with x hx1 hx2
    rw [hx1, hx2]; ring
  dsimp only at hEq_A hEq_B
  have hEq_A' : PDE.energyFormH1 a 0 0 (D m.succ) vφ =
      -PDE.energyFormH1 a 0 0 u vφ_k -
        ∑ i, ∑ j, ∫ x in halfSpaceD (E := E),
          fderiv ℝ (fun y ↦ a y i j) x bk * ⟪W1p.gradient u x, b j⟫_ℝ *
            fderiv ℝ (φ : _ → ℝ) x (b i) := hEq_A
  linarith

private theorem exists_lp_ae_eq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : MemLp f 2 μ) : ∃ g : Lp ℝ 2 μ, (g : α → ℝ) =ᵐ[μ] f :=
  ⟨hf.toLp f, hf.coeFn_toLp⟩

/-- Every `W^{1,2}(halfSpaceD)` function extends to `W^{1,2}(⊤)`. -/
private theorem exists_extend_halfSpaceD (v : W1p volume (halfSpaceD (E := E)) 2) :
    ∃ w : W1p (volume : Measure (EuclideanSpace ℝ (Fin (finrank ℝ E + 1)))) ⊤ 2,
      W1p.restrictL (le_top (a := halfSpaceD (E := E))) w = v := by
  let w0 : W1p (volume : Measure (WithLp 2 (ℝ × E))) ⊤ 2 :=
    W1p.extendByReflectionL 0 (pullHalfSpaceD v)
  let w : W1p (volume : Measure (EuclideanSpace ℝ (Fin (finrank ℝ E + 1)))) ⊤ 2 :=
    W1p.compAffineIsometryEquivL eSplit.symm.toAffineIsometryEquiv (by simp) w0
  refine ⟨w, W1p.ext_value (Lp.ext ?_)⟩
  have hmp : MeasurePreserving (eSplit (E := E)).symm
      (volume.restrict (halfSpaceD (E := E) :
        Set (EuclideanSpace ℝ (Fin (finrank ℝ E + 1)))))
      (volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E)))) := by
    have heq : (halfSpaceD (E := E) : Set _) =
        (eSplit (E := E)).symm ⁻¹' (normalHalfSpace (E := E) 0 : Set _) :=
      coe_halfSpaceD_eq_preimage_normalHalfSpace
    simpa only [← heq] using
      (eSplit (E := E)).symm.measurePreserving.restrict_preimage
        (normalHalfSpace (E := E) 0).isOpen.measurableSet
  have hmp_top : MeasurePreserving (eSplit (E := E)).symm volume volume :=
    (eSplit (E := E)).symm.measurePreserving
  have hmem := ae_restrict_mem (μ := volume) (halfSpaceD (E := E)).isOpen.measurableSet
  have h2_ae := W1p.value_compAffineIsometryEquivL_ae
    (U := (⊤ : Opens (EuclideanSpace ℝ (Fin (finrank ℝ E + 1)))))
    eSplit.symm.toAffineIsometryEquiv (by simp) w0
  filter_upwards [W1p.value_restrictL_ae (le_top (a := halfSpaceD (E := E))) w,
    ae_restrict_of_ae_restrict_of_subset
      (le_top : halfSpaceD (E := E) ≤ ⊤) h2_ae,
    ae_restrict_of_ae (hmp_top.quasiMeasurePreserving.ae_eq_comp
      (W1p.value_extendByReflectionL_ae 0 (pullHalfSpaceD v))),
    hmp.quasiMeasurePreserving.ae_eq_comp (value_pullHalfSpaceD_ae v), hmem]
    with x h1 h2 h3 h4 hx
  dsimp only [Function.comp_apply] at h3 h4
  rw [h1, h2]
  change (W1p.value w0 : _) (eSplit.symm x) = W1p.value v x
  dsimp only [w0]
  rw [h3]
  have hx0 : 0 < (eSplit.symm x).fst := by
    rw [eSplit_symm_fst]
    exact (mem_halfSpaceD x).1 hx
  have hmem1 : eSplit.symm x ∈ (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))) :=
    (mem_normalHalfSpace 0 _).2 hx0
  have hmem2 : normalReflection E 0 (eSplit.symm x) ∉
      (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))) := by
    rw [SetLike.mem_coe, normalReflection_mem_normalHalfSpace_iff, not_lt]
    linarith
  rw [Set.indicator_of_mem hmem1, Set.indicator_of_notMem hmem2, add_zero, h4,
    eSplit.apply_symm_apply]

/-- Density extension of the tangential Robin equation from `𝓓(⊤, ℝ)` to
all `W^{1,2}(halfSpaceD)`. -/
private theorem robin_tangential_extend
    {a : EuclideanSpace ℝ (Fin (finrank ℝ E + 1)) →
      Matrix (Fin (finrank ℝ E + 1)) (Fin (finrank ℝ E + 1)) ℝ}
    {lam Lam : ℝ} {K : ℝ≥0}
    (ha : PDE.UniformlyEllipticOn (halfSpaceD (E := E) : Set _) a lam Lam)
    (hK : LipschitzOnWith K (fun x ↦ PDE.matrixBilinearForm (a x)) (halfSpaceD (E := E)))
    {β : E → ℝ} {Mβ : ℝ} (hβ_cd : ContDiff ℝ ∞ β) (hβ_bd : ∀ y, |β y| ≤ Mβ)
    (w : W1p volume (halfSpaceD (E := E)) 2)
    (f_k : Lp ℝ 2 (volume.restrict (halfSpaceD (E := E) : Set _)))
    (g_b : Wkp volume (halfSpaceD (E := E)) 2 2)
    (htest : ∀ φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (finrank ℝ E + 1)))), ℝ),
      let vφ := W1p.restrictL (le_top (a := halfSpaceD (E := E)))
        (W1p.ofTestFunctionₗ volume ⊤ 2 φ)
      PDE.energyFormH1 a 0 0 w vφ -
        ∫ y : E, β y * halfSpaceTraceD w y * halfSpaceTraceD vφ y =
        (∫ x in halfSpaceD (E := E), f_k x * W1p.value vφ x) +
          ∫ y : E, halfSpaceTraceD (Wkp.firstOrder 1 g_b) y * halfSpaceTraceD vφ y) :
    ∀ v : W1p volume (halfSpaceD (E := E)) 2,
      PDE.energyFormH1 a 0 0 w v -
        ∫ y : E, β y * halfSpaceTraceD w y * halfSpaceTraceD v y =
        (∫ x in halfSpaceD (E := E), f_k x * W1p.value v x) +
          ∫ y : E, halfSpaceTraceD (Wkp.firstOrder 1 g_b) y * halfSpaceTraceD v y := by
  have hmeas_a : AEStronglyMeasurable a (volume.restrict (halfSpaceD (E := E))) :=
    (PDE.continuousOn_of_continuousOn_matrixBilinearForm hK.continuousOn).aestronglyMeasurable
      (halfSpaceD (E := E)).isOpen.measurableSet
  have hcoeff : MemLp (fun x ↦ PDE.energyIntegrand (a x) 0 0) ⊤
      (volume.restrict (halfSpaceD (E := E))) :=
    PDE.memLp_energyIntegrand_of_bounds (beta := 0) (gamma := 0) ha.upper_nonneg hmeas_a
      aestronglyMeasurable_const aestronglyMeasurable_const
      (fun x hx ↦ ha.upper_bound hx) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
  have hβ_top : MemLp β ⊤ (volume : Measure E) :=
    memLp_top_of_bound hβ_cd.continuous.aestronglyMeasurable Mβ
      (.of_forall fun y ↦ by rw [Real.norm_eq_abs]; exact hβ_bd y)
  have hcL : Continuous fun v : W1p volume (halfSpaceD (E := E)) 2 ↦
      PDE.energyFormH1 a 0 0 w v -
        ∫ y : E, β y * halfSpaceTraceD w y * halfSpaceTraceD v y := by
    have h1 : Continuous fun v : W1p volume (halfSpaceD (E := E)) 2 ↦
        PDE.energyFormH1 a 0 0 w v := by
      have heq : (fun v : W1p volume (halfSpaceD (E := E)) 2 ↦
          PDE.energyFormH1 a 0 0 w v) = ⇑(PDE.energyFormH1L hcoeff w) := by
        funext v; exact (PDE.energyFormH1L_apply hcoeff w v).symm
      rw [heq]; exact (PDE.energyFormH1L hcoeff w).continuous
    have h2 : Continuous fun v : W1p volume (halfSpaceD (E := E)) 2 ↦
        ∫ y : E, β y * halfSpaceTraceD w y * halfSpaceTraceD v y := by
      obtain ⟨g₁, hg₁_ae⟩ := exists_lp_ae_eq (hβ_top.mul (Lp.memLp (halfSpaceTraceD w)))
      have heq : (fun v : W1p volume (halfSpaceD (E := E)) 2 ↦
          ∫ y : E, β y * halfSpaceTraceD w y * halfSpaceTraceD v y) =
          fun v ↦ ⟪g₁, halfSpaceTraceD v⟫_ℝ := by
        funext v; rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hg₁_ae] with y hy
        simp only [RCLike.inner_apply, conj_trivial, hy, Pi.mul_apply]
        ring
      rw [heq]; exact continuous_const.inner continuous_halfSpaceTraceD
    exact h1.sub h2
  have hcR : Continuous fun v : W1p volume (halfSpaceD (E := E)) 2 ↦
      (∫ x in halfSpaceD (E := E), f_k x * W1p.value v x) +
        ∫ y : E, halfSpaceTraceD (Wkp.firstOrder 1 g_b) y * halfSpaceTraceD v y := by
    have h1 : Continuous fun v : W1p volume (halfSpaceD (E := E)) 2 ↦
        ∫ x in halfSpaceD (E := E), f_k x * W1p.value v x := by
      have heq : (fun v : W1p volume (halfSpaceD (E := E)) 2 ↦
          ∫ x in halfSpaceD (E := E), f_k x * W1p.value v x) =
          fun v ↦ ⟪f_k, W1p.valueL v⟫_ℝ := by
        funext v; rw [L2.inner_def]
        exact integral_congr_ae (.of_forall fun x ↦ by
          simp only [RCLike.inner_apply, conj_trivial, W1p.valueL_apply, mul_comm])
      rw [heq]; exact continuous_const.inner W1p.valueL.continuous
    have h2 : Continuous fun v : W1p volume (halfSpaceD (E := E)) 2 ↦
        ∫ y : E, halfSpaceTraceD (Wkp.firstOrder 1 g_b) y * halfSpaceTraceD v y := by
      have heq : (fun v : W1p volume (halfSpaceD (E := E)) 2 ↦
          ∫ y : E, halfSpaceTraceD (Wkp.firstOrder 1 g_b) y * halfSpaceTraceD v y) =
          fun v ↦ ⟪halfSpaceTraceD (Wkp.firstOrder 1 g_b), halfSpaceTraceD v⟫_ℝ := by
        funext v; rw [L2.inner_def]
        exact integral_congr_ae (.of_forall fun y ↦ by
          simp only [RCLike.inner_apply, conj_trivial, mul_comm])
      rw [heq]; exact continuous_const.inner continuous_halfSpaceTraceD
    exact h1.add h2
  let R : W1p (volume : Measure (EuclideanSpace ℝ (Fin (finrank ℝ E + 1)))) ⊤ 2 →L[ℝ]
      W1p volume (halfSpaceD (E := E)) 2 := W1p.restrictL (le_top (a := halfSpaceD (E := E)))
  have hmain : ∀ z : W1p (volume : Measure (EuclideanSpace ℝ (Fin (finrank ℝ E + 1)))) ⊤ 2,
      PDE.energyFormH1 a 0 0 w (R z) -
        ∫ y : E, β y * halfSpaceTraceD w y * halfSpaceTraceD (R z) y =
        (∫ x in halfSpaceD (E := E), f_k x * W1p.value (R z) x) +
          ∫ y : E, halfSpaceTraceD (Wkp.firstOrder 1 g_b) y * halfSpaceTraceD (R z) y :=
    fun z ↦ (W1p.denseRange_ofTestFunctionₗ_top (mu := volume) (p := 2)
      ENNReal.ofNat_ne_top).induction_on z
      (isClosed_eq (hcL.comp R.continuous) (hcR.comp R.continuous)) htest
  intro v
  obtain ⟨w_ext, hRv⟩ := exists_extend_halfSpaceD v
  change R w_ext = v at hRv
  rw [← hRv]
  exact hmain w_ext

/-- Tangential `W^{2,2}` upgrade: every tangential derivative `D m.succ` satisfies a weak Robin
equation and hence lies in `W^{2,2}(halfSpaceD)`. -/
private theorem robin_tangential_w22
    {a : EuclideanSpace ℝ (Fin (finrank ℝ E + 1)) →
      Matrix (Fin (finrank ℝ E + 1)) (Fin (finrank ℝ E + 1)) ℝ}
    {lam Lam Ma : ℝ} {K : ℝ≥0}
    (ha : PDE.UniformlyEllipticOn (halfSpaceD (E := E) : Set _) a lam Lam)
    (hK : LipschitzOnWith K (fun x ↦ PDE.matrixBilinearForm (a x)) (halfSpaceD (E := E)))
    (ha_cd : ∀ i j, ContDiff ℝ ∞ (fun x ↦ a x i j))
    (ha_d1 : ∀ i j x v, ‖fderiv ℝ (fun y ↦ a y i j) x v‖ ≤ Ma * ‖v‖)
    (ha_d2 : ∀ i j x v w,
      ‖fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ a z i j) y v) x w‖ ≤ Ma * ‖v‖ * ‖w‖)
    (ha_bdry : ∀ y : E, ∀ j : Fin (finrank ℝ E + 1),
      a (eSplit (WithLp.toLp 2 ((0 : ℝ), y))) 0 j = if j = 0 then 1 else 0)
    {β : E → ℝ} {Mβ : ℝ} (hMβ0 : 0 ≤ Mβ) (hβ_cd : ContDiff ℝ ∞ β) (hβ_cpt : HasCompactSupport β)
    (hβ_bd : ∀ y, |β y| ≤ Mβ) (hβ_lip : ∀ y₁ y₂, |β y₁ - β y₂| ≤ Mβ * ‖y₁ - y₂‖)
    {F u : W1p volume (halfSpaceD (E := E)) 2}
    (hu : ∀ v : W1p volume (halfSpaceD (E := E)) 2,
      PDE.energyFormH1 a 0 0 u v -
        ∫ y : E, β y * halfSpaceTraceD u y * halfSpaceTraceD v y =
        ∫ x in halfSpaceD (E := E), W1p.value F x * W1p.value v x)
    {U₂ : Wkp volume (halfSpaceD (E := E)) 2 2} (hU₂ : Wkp.firstOrder 1 U₂ = u)
    (D : Fin (finrank ℝ E + 1) → W1p volume (halfSpaceD (E := E)) 2)
    (hDu : ∀ j, HasWeakLineDerivOn volume (halfSpaceD (E := E))
      (W1p.value u) (W1p.value (D j)) (EuclideanSpace.basisFun (Fin (finrank ℝ E + 1)) ℝ j))
    (hD_grad : ∀ j, (W1p.value (D j) : EuclideanSpace ℝ (Fin (finrank ℝ E + 1)) → ℝ)
      =ᵐ[volume.restrict (halfSpaceD (E := E))]
      fun x ↦ ⟪W1p.gradient u x, EuclideanSpace.basisFun (Fin (finrank ℝ E + 1)) ℝ j⟫_ℝ)
    (m : Fin (finrank ℝ E)) :
    ∃ W : Wkp volume (halfSpaceD (E := E)) 2 2, Wkp.firstOrder 1 W = D m.succ := by
  set b := EuclideanSpace.basisFun (Fin (finrank ℝ E + 1)) ℝ
  set bE := stdOrthonormalBasis ℝ E
  let k : Fin (finrank ℝ E + 1) := m.succ
  let bk : EuclideanSpace ℝ (Fin (finrank ℝ E + 1)) := b k
  obtain ⟨η₁, hη₁_cd, -, hη₁1, hη₁c, -⟩ :=
    (isCompact_singleton (x := (0 : ℝ))).exists_contDiff_cutoff isOpen_univ (subset_univ _)
  have hη₁0 : η₁ 0 = 1 := mem_of_mem_nhds (mem_interior_iff_mem_nhds.1 (hη₁1 rfl))
  let β'_m : E → ℝ := fun y ↦ fderiv ℝ β y (bE m)
  have hβ'_cd : ContDiff ℝ ∞ β'_m :=
    (hβ_cd.fderiv_right (m := ∞) (by simp)).clm_apply (contDiff_const (c := bE m))
  have hβ'_cpt : HasCompactSupport β'_m := hβ_cpt.fderiv_apply (𝕜 := ℝ) (bE m)
  let ψ_b : EuclideanSpace ℝ (Fin (finrank ℝ E + 1)) → ℝ :=
    fun x ↦ η₁ (x 0) * β'_m (eSplit.symm x).snd
  have hψ_b_cd : ContDiff ℝ ∞ ψ_b := by
    have h0 : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin (finrank ℝ E + 1)) ↦ x 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (finrank ℝ E + 1))).contDiff
    have hs : ContDiff ℝ ∞
        (fun x : EuclideanSpace ℝ (Fin (finrank ℝ E + 1)) ↦ (eSplit.symm x).snd) :=
      ((ContinuousLinearMap.snd ℝ ℝ E).comp
        ((WithLp.linearEquiv 2 ℝ (ℝ × E)).toContinuousLinearEquiv.toContinuousLinearMap.comp
          eSplit.symm.toContinuousLinearMap)).contDiff
    exact (hη₁_cd.comp h0).mul (hβ'_cd.comp hs)
  have hψ_b_cpt : HasCompactSupport ψ_b := by
    have hKc : IsCompact (eSplit '' ((WithLp.homeomorphProd 2 ℝ E).symm ''
        (tsupport η₁ ×ˢ tsupport β'_m))) :=
      ((hη₁c.isCompact.prod hβ'_cpt.isCompact).image
        (WithLp.homeomorphProd 2 ℝ E).symm.continuous).image eSplit.continuous
    refine HasCompactSupport.of_support_subset_isCompact hKc fun x hx ↦ ?_
    rw [Function.mem_support] at hx
    refine ⟨eSplit.symm x, ⟨((eSplit.symm x).fst, (eSplit.symm x).snd),
      ⟨subset_tsupport η₁ (by simpa [ψ_b, eSplit_symm_fst] using left_ne_zero_of_mul hx),
        subset_tsupport β'_m (right_ne_zero_of_mul hx)⟩,
      by apply WithLp.ofLp_injective; apply Prod.ext <;> rfl⟩,
      eSplit.apply_symm_apply x⟩
  obtain ⟨g_b, hg_b_ae⟩ :=
    Wkp.exists_value_ae_eq_mul_of_hasCompactSupport (mu := volume) (Omega := halfSpaceD (E := E))
      (p := 2) 2 hψ_b_cd hψ_b_cpt U₂
  have hg_b_tr : (halfSpaceTraceD (Wkp.firstOrder 1 g_b) : E → ℝ) =ᵐ[volume]
      fun y ↦ β'_m y * halfSpaceTraceD u y := by
    have hg_val : (W1p.value (Wkp.firstOrder 1 g_b) :
        EuclideanSpace ℝ (Fin (finrank ℝ E + 1)) → ℝ)
          =ᵐ[volume.restrict (halfSpaceD (E := E))] fun x ↦ ψ_b x * W1p.value u x := by
      have hv1 : W1p.value (Wkp.firstOrder 1 g_b) = Wkp.value 2 g_b := Wkp.value_firstOrder 1 g_b
      have hv2 : Wkp.value 2 U₂ = W1p.value u := by rw [← hU₂, Wkp.value_firstOrder 1 U₂]
      rw [hv1]
      exact hg_b_ae.mono fun x hx ↦ by dsimp only; rw [hx, hv2]
    exact (halfSpaceTraceD_eq_mul_of_value_ae_eq hψ_b_cd hψ_b_cpt hg_val).mono fun y hy ↦ by
      simpa [ψ_b, hη₁0] using hy
  obtain ⟨f_k, hf_k_ae⟩ := exists_lp_ae_eq (memLp_diff_rhs ha_cd ha_d1 ha_d2 F u D bk)
  have hDk_robin := robin_tangential_extend ha hK hβ_cd hβ_bd (D k) f_k g_b fun φ ↦
    robin_tangential_testFun ha_cd ha_bdry hβ_cd hβ_cpt hu D hDu hD_grad m hg_b_tr hf_k_ae φ
  exact exists_w22_of_halfSpaceD_robin ha hK hMβ0 hMβ0
    hβ_cd.continuous.aestronglyMeasurable hβ_bd hβ_lip (f := f_k) (g_b := g_b) hDk_robin

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Tangential weak derivatives of `∇(D 0)` from tangential `W^{2,2}` regularity. -/
private theorem robin_normal_tangential_derivs
    {u : W1p volume (halfSpaceD (E := E)) 2}
    (D : Fin (finrank ℝ E + 1) → W1p volume (halfSpaceD (E := E)) 2)
    (hDu : ∀ j, HasWeakLineDerivOn volume (halfSpaceD (E := E))
      (W1p.value u) (W1p.value (D j)) (EuclideanSpace.basisFun (Fin (finrank ℝ E + 1)) ℝ j))
    (htan_w22 : ∀ m : Fin (finrank ℝ E),
      ∃ W : Wkp volume (halfSpaceD (E := E)) 2 2, Wkp.firstOrder 1 W = D m.succ)
    (y τ : EuclideanSpace ℝ (Fin (finrank ℝ E + 1)))
    (hτ0 : ⟪τ, EuclideanSpace.basisFun (Fin (finrank ℝ E + 1)) ℝ 0⟫_ℝ = 0) :
    ∃ G : Lp ℝ 2 (volume.restrict (halfSpaceD (E := E))),
      HasWeakLineDerivOn volume (halfSpaceD (E := E))
        (fun x ↦ ⟪W1p.gradient (D 0) x, y⟫_ℝ) G τ := by
  set b := EuclideanSpace.basisFun (Fin (finrank ℝ E + 1)) ℝ
  choose W_tan hW_tan using htan_w22
  have hswap_eq : ∀ l : Fin (finrank ℝ E),
      (fun x ↦ ⟪W1p.gradient (D 0) x, b l.succ⟫_ℝ)
        =ᵐ[volume.restrict (halfSpaceD (E := E))]
        fun x ↦ ⟪W1p.gradient (D l.succ) x, b 0⟫_ℝ := fun l ↦ by
    have h1 := (hDu l.succ).comm
      ((W1p.hasWeakFDerivOn (D l.succ)).hasWeakLineDerivOn (b 0)) (hDu 0)
    have h2 := (W1p.hasWeakFDerivOn (D 0)).hasWeakLineDerivOn (b l.succ)
    exact (h2.ae_eq h1).mono fun x hx ↦ by simpa only [innerSL_apply_apply] using hx
  have hbasis : ∀ (i : Fin (finrank ℝ E + 1)) (m : Fin (finrank ℝ E)),
      ∃ G : Lp ℝ 2 (volume.restrict (halfSpaceD (E := E))),
        HasWeakLineDerivOn volume (halfSpaceD (E := E))
          (fun x ↦ ⟪W1p.gradient (D 0) x, b i⟫_ℝ) G (b m.succ) := by
    intro i m
    refine Fin.cases ?_ ?_ i
    · obtain ⟨G0, hG0, -⟩ :=
        Wkp.exists_hasWeakLineDerivOn_value_and_inner_gradient_ae_eq (W_tan m) (b 0)
      have hval : (W1p.value G0 : EuclideanSpace ℝ (Fin (finrank ℝ E + 1)) → ℝ)
          =ᵐ[volume.restrict (halfSpaceD (E := E))]
          fun x ↦ ⟪W1p.gradient (D m.succ) x, b 0⟫_ℝ := by
        have hG0' : HasWeakLineDerivOn volume (halfSpaceD (E := E))
            (W1p.value (D m.succ)) (W1p.value G0) (b 0) := by
          rwa [← Wkp.value_firstOrder 1 (W_tan m), hW_tan m] at hG0
        exact (hG0'.ae_eq ((W1p.hasWeakFDerivOn (D m.succ)).hasWeakLineDerivOn (b 0))).mono
          fun x hx ↦ by simpa only [innerSL_apply_apply] using hx
      have hmem : MemLp (fun x ↦ ⟪W1p.gradient G0 x, b 0⟫_ℝ) 2
          (volume.restrict (halfSpaceD (E := E))) :=
        (Lp.memLp (W1p.gradient G0)).inner_const (b 0)
      have h1 : HasWeakLineDerivOn volume (halfSpaceD (E := E))
          (fun x ↦ ⟪W1p.gradient (D m.succ) x, b 0⟫_ℝ) (hmem.toLp _) (b 0) :=
        (((W1p.hasWeakFDerivOn G0).hasWeakLineDerivOn (b 0)).congr_ae hval).congr_ae_deriv
          (hmem.coeFn_toLp.symm.mono fun x hx ↦ by simpa only [innerSL_apply_apply] using hx)
      exact ⟨hmem.toLp _, W1p.hasWeakLineDerivOn_inner_gradient_comm
        (h1.congr_ae (hswap_eq m).symm)⟩
    · intro l
      obtain ⟨G0, hG0, -⟩ :=
        Wkp.exists_hasWeakLineDerivOn_value_and_inner_gradient_ae_eq (W_tan l) (b 0)
      have hval : (W1p.value G0 : EuclideanSpace ℝ (Fin (finrank ℝ E + 1)) → ℝ)
          =ᵐ[volume.restrict (halfSpaceD (E := E))]
          fun x ↦ ⟪W1p.gradient (D l.succ) x, b 0⟫_ℝ := by
        have hG0' : HasWeakLineDerivOn volume (halfSpaceD (E := E))
            (W1p.value (D l.succ)) (W1p.value G0) (b 0) := by
          rwa [← Wkp.value_firstOrder 1 (W_tan l), hW_tan l] at hG0
        exact (hG0'.ae_eq ((W1p.hasWeakFDerivOn (D l.succ)).hasWeakLineDerivOn (b 0))).mono
          fun x hx ↦ by simpa only [innerSL_apply_apply] using hx
      have hmem : MemLp (fun x ↦ ⟪W1p.gradient G0 x, b m.succ⟫_ℝ) 2
          (volume.restrict (halfSpaceD (E := E))) :=
        (Lp.memLp (W1p.gradient G0)).inner_const (b m.succ)
      have h1 : HasWeakLineDerivOn volume (halfSpaceD (E := E))
          (fun x ↦ ⟪W1p.gradient (D l.succ) x, b 0⟫_ℝ) (hmem.toLp _) (b m.succ) :=
        (((W1p.hasWeakFDerivOn G0).hasWeakLineDerivOn (b m.succ)).congr_ae hval).congr_ae_deriv
          (hmem.coeFn_toLp.symm.mono fun x hx ↦ by simpa only [innerSL_apply_apply] using hx)
      exact ⟨hmem.toLp _, h1.congr_ae (hswap_eq l).symm⟩
  have hτ_zero : τ 0 = 0 := by
    simpa only [b, EuclideanSpace.inner_basisFun_real] using hτ0
  choose G_bm hG_bm using hbasis
  have hsum_y : ∀ m : Fin (finrank ℝ E),
      HasWeakLineDerivOn volume (halfSpaceD (E := E))
        (fun x ↦ ⟪W1p.gradient (D 0) x, y⟫_ℝ)
        (∑ i : Fin (finrank ℝ E + 1), y i • G_bm i m : Lp ℝ 2 _) (b m.succ) := by
    intro m
    have h1 := HasWeakLineDerivOn.sum Finset.univ fun i (_ : i ∈ Finset.univ) ↦
      (hG_bm i m).const_smul (y i)
    refine (h1.congr_ae (.of_forall fun x ↦ ?_)).congr_ae_deriv ?_
    · conv_rhs => rw [← b.sum_repr' y, inner_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Pi.smul_apply, smul_eq_mul, real_inner_smul_right]
      congr 1
      rw [real_inner_comm, EuclideanSpace.inner_basisFun_real]
    · filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun i ↦ y i • G_bm i m),
        ae_all_iff.2 fun i ↦ Lp.coeFn_smul (y i) (G_bm i m)] with x h1 h2
      rw [h1]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [h2 i]
  let G_tot :=
    ∑ m : Fin (finrank ℝ E), τ m.succ • (∑ i : Fin (finrank ℝ E + 1), y i • G_bm i m)
  refine ⟨G_tot, ?_⟩
  have hτ_eq : τ = ∑ m : Fin (finrank ℝ E), τ m.succ • b m.succ := by
    conv_lhs => rw [← b.sum_repr' τ]
    rw [Fin.sum_univ_succ]
    have h0 : ⟪b 0, τ⟫_ℝ = 0 := by
      rw [real_inner_comm, EuclideanSpace.inner_basisFun_real, hτ_zero]
    rw [h0, zero_smul, zero_add]
    exact Finset.sum_congr rfl fun m _ ↦ by
      rw [real_inner_comm, EuclideanSpace.inner_basisFun_real]
  have hli_y : LocallyIntegrableOn (fun x ↦ ⟪W1p.gradient (D 0) x, y⟫_ℝ)
      (halfSpaceD (E := E)) volume :=
    ((innerSL ℝ).flip y).locallyIntegrableOn_comp (W1p.locallyIntegrableOn_gradient (D 0))
  have hlin := HasWeakLineDerivOn.sum_direction (Finset.univ : Finset (Fin (finrank ℝ E))) hli_y
    fun m _ ↦ (hsum_y m).smul_direction (τ m.succ)
  rw [← hτ_eq] at hlin
  refine hlin.congr_ae_deriv ?_
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ
      (fun m ↦ τ m.succ • (∑ i : Fin (finrank ℝ E + 1), y i • G_bm i m)),
    ae_all_iff.2 fun m ↦ Lp.coeFn_smul (τ m.succ)
      (∑ i : Fin (finrank ℝ E + 1), y i • G_bm i m)] with x h1 h2
  rw [h1]
  exact Finset.sum_congr rfl fun m _ ↦ by rw [h2 m]

/-- Normal `W^{2,2}` upgrade: recover `D 0 ∈ W^{2,2}(halfSpaceD)` from tangential `W^{2,2}`
regularity and the differentiated interior elliptic equation. -/
private theorem robin_normal_w22
    {a : EuclideanSpace ℝ (Fin (finrank ℝ E + 1)) →
      Matrix (Fin (finrank ℝ E + 1)) (Fin (finrank ℝ E + 1)) ℝ}
    {lam Lam Ma : ℝ} {K : ℝ≥0}
    (ha : PDE.UniformlyEllipticOn (halfSpaceD (E := E) : Set _) a lam Lam)
    (hK : LipschitzOnWith K (fun x ↦ PDE.matrixBilinearForm (a x)) (halfSpaceD (E := E)))
    (ha_cd : ∀ i j, ContDiff ℝ ∞ (fun x ↦ a x i j))
    (ha_d1 : ∀ i j x v, ‖fderiv ℝ (fun y ↦ a y i j) x v‖ ≤ Ma * ‖v‖)
    (ha_d2 : ∀ i j x v w,
      ‖fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ a z i j) y v) x w‖ ≤ Ma * ‖v‖ * ‖w‖)
    {β : E → ℝ} {F u : W1p volume (halfSpaceD (E := E)) 2}
    (hu : ∀ v : W1p volume (halfSpaceD (E := E)) 2,
      PDE.energyFormH1 a 0 0 u v -
        ∫ y : E, β y * halfSpaceTraceD u y * halfSpaceTraceD v y =
        ∫ x in halfSpaceD (E := E), W1p.value F x * W1p.value v x)
    (D : Fin (finrank ℝ E + 1) → W1p volume (halfSpaceD (E := E)) 2)
    (hDu : ∀ j, HasWeakLineDerivOn volume (halfSpaceD (E := E))
      (W1p.value u) (W1p.value (D j)) (EuclideanSpace.basisFun (Fin (finrank ℝ E + 1)) ℝ j))
    (htan_w22 : ∀ m : Fin (finrank ℝ E),
      ∃ W : Wkp volume (halfSpaceD (E := E)) 2 2, Wkp.firstOrder 1 W = D m.succ) :
    ∃ W : Wkp volume (halfSpaceD (E := E)) 2 2, Wkp.firstOrder 1 W = D 0 := by
  set b := EuclideanSpace.basisFun (Fin (finrank ℝ E + 1)) ℝ
  have hU_int : ∀ φ : 𝓓(halfSpaceD (E := E), ℝ),
      PDE.energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume (halfSpaceD (E := E)) 2 φ) =
        ∫ x in halfSpaceD (E := E), W1p.value F x * φ x := by
    intro φ
    let vφ := W1p.ofTestFunctionₗ volume (halfSpaceD (E := E)) 2 φ
    have hEq := hu vφ
    have h0_β : ∫ y : E, β y * halfSpaceTraceD u y * halfSpaceTraceD vφ y = 0 := by
      rw [halfSpaceTraceD_ofTestFunction_eq_zero φ]
      exact integral_mul_zero_lp_eq_zero _
    have hEq' : PDE.energyFormH1 a 0 0 u vφ =
        ∫ x in halfSpaceD (E := E), W1p.value F x * W1p.value vφ x := by linarith
    rw [hEq']
    refine integral_congr_ae ?_
    filter_upwards [testFunctionLp_apply_ae (mu := volume) 2 φ] with x hx
    rw [W1p.value_ofTestFunctionₗ, hx]
  obtain ⟨f₀, hf₀_ae⟩ := exists_lp_ae_eq (memLp_diff_rhs ha_cd ha_d1 ha_d2 F u D (b 0))
  have hD0_int : ∀ φ : 𝓓(halfSpaceD (E := E), ℝ),
      PDE.energyFormH1 a 0 0 (D 0) (W1p.ofTestFunctionₗ volume (halfSpaceD (E := E)) 2 φ) =
        ∫ x in halfSpaceD (E := E), f₀ x * φ x := by
    intro φ
    have hdiff := PDE.energyFormH1_ofTestFunctionₗ_eq_setIntegral_of_hasWeakLineDerivOn
      (fun i j ↦ (ha_cd i j).contDiffOn) hU_int (hDu 0) hDu
      ((W1p.hasWeakFDerivOn F).hasWeakLineDerivOn (b 0)) φ
    rw [hdiff]
    refine integral_congr_ae ?_
    filter_upwards [hf₀_ae] with x hx
    rw [hx, innerSL_apply_apply]
  have hb0_ne : b 0 ≠ 0 := by
    intro h
    have := congrFun (congrArg WithLp.ofLp h) 0
    simp [b, EuclideanSpace.basisFun_apply] at this
  obtain ⟨W, hW⟩ := exists_lowerOrder_eq_of_tangential_derivs hb0_ne ha hK hD0_int
    (robin_normal_tangential_derivs D hDu htan_w22)
  exact ⟨W, (Wkp.firstOrder_one W).trans hW⟩

/-- **Half-space Robin `H³` regularity.** Under smooth coefficients with bounded derivatives
through order 2 satisfying `a (0, y)_{0, j} = δ_{0, j}`, smooth compactly supported Robin weight
`β : E → ℝ`, and `F ∈ W^{1,2}(halfSpaceD)`, every weak Robin solution `u ∈ W^{1,2}(halfSpaceD)`
lies in `W^{3,2}(halfSpaceD)`. -/
theorem exists_w32_of_halfSpaceD_robin
    {a : EuclideanSpace ℝ (Fin (finrank ℝ E + 1)) →
      Matrix (Fin (finrank ℝ E + 1)) (Fin (finrank ℝ E + 1)) ℝ}
    {lam Lam Ma : ℝ} {K : ℝ≥0}
    (ha : PDE.UniformlyEllipticOn (halfSpaceD (E := E) : Set _) a lam Lam)
    (hK : LipschitzOnWith K (fun x ↦ PDE.matrixBilinearForm (a x)) (halfSpaceD (E := E)))
    (ha_cd : ∀ i j, ContDiff ℝ ∞ (fun x ↦ a x i j))
    (ha_d1 : ∀ i j x v, ‖fderiv ℝ (fun y ↦ a y i j) x v‖ ≤ Ma * ‖v‖)
    (ha_d2 : ∀ i j x v w,
      ‖fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ a z i j) y v) x w‖ ≤ Ma * ‖v‖ * ‖w‖)
    (ha_bdry : ∀ y : E, ∀ j : Fin (finrank ℝ E + 1),
      a (eSplit (WithLp.toLp 2 ((0 : ℝ), y))) 0 j = if j = 0 then 1 else 0)
    {β : E → ℝ} (hβ_cd : ContDiff ℝ ∞ β) (hβ_cpt : HasCompactSupport β)
    {F : W1p volume (halfSpaceD (E := E)) 2}
    {u : W1p volume (halfSpaceD (E := E)) 2}
    (hu : ∀ v : W1p volume (halfSpaceD (E := E)) 2,
      PDE.energyFormH1 a 0 0 u v -
        ∫ y : E, β y * halfSpaceTraceD u y * halfSpaceTraceD v y =
        ∫ x in halfSpaceD (E := E), W1p.value F x * W1p.value v x) :
    ∃ U : Wkp volume (halfSpaceD (E := E)) 2 3, Wkp.value 3 U = W1p.value u := by
  set b := EuclideanSpace.basisFun (Fin (finrank ℝ E + 1)) ℝ
  obtain ⟨Mβ, hMβ0, hβ_bd, hβ_grad⟩ :=
    (hβ_cd.of_le (by simp)).exists_abs_le_and_norm_gradient_le hβ_cpt
  have hβ_lip : ∀ y₁ y₂ : E, |β y₁ - β y₂| ≤ Mβ * ‖y₁ - y₂‖ := fun y₁ y₂ ↦ by
    have h := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := β) (s := Set.univ)
      (C := Mβ) (fun x _ ↦ hβ_cd.differentiable (by simp) x)
      (fun x _ ↦ ContinuousLinearMap.opNorm_le_bound _ hMβ0 fun v ↦ by
        rw [Real.norm_eq_abs, ← inner_gradient_left]
        exact (abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_right (hβ_grad x) (norm_nonneg v)))
      convex_univ (mem_univ y₂) (mem_univ y₁)
    simpa only [Real.norm_eq_abs] using h
  obtain ⟨U₂, hU₂⟩ := exists_w22_of_halfSpaceD_robin ha hK hMβ0 hMβ0
    hβ_cd.continuous.aestronglyMeasurable hβ_bd hβ_lip (f := W1p.value F) (g_b := 0) (fun v ↦ by
      rw [hu v, ← Wkp.firstOrderL_apply 1 0, map_zero, halfSpaceTraceD_zero]
      have h0 : ∫ y : E, (0 : Lp ℝ 2 (volume : Measure E)) y * halfSpaceTraceD v y = 0 := by
        calc ∫ y : E, (0 : Lp ℝ 2 (volume : Measure E)) y * halfSpaceTraceD v y
            = ∫ _ : E, (0 : ℝ) := integral_congr_ae <|
                (Lp.coeFn_zero ℝ 2 (volume : Measure E)).mono fun y hy ↦ by
                  dsimp only
                  rw [hy, Pi.zero_apply, zero_mul]
          _ = 0 := integral_zero _ _
      rw [h0, add_zero])
  choose D hD using fun j : Fin (finrank ℝ E + 1) ↦
    Wkp.exists_hasWeakLineDerivOn_value_and_inner_gradient_ae_eq U₂ (b j)
  have hDu : ∀ j, HasWeakLineDerivOn volume (halfSpaceD (E := E))
      (W1p.value u) (W1p.value (D j)) (b j) := fun j ↦ by
    simpa only [← hU₂, Wkp.value_firstOrder 1 U₂] using (hD j).1
  have hD_grad : ∀ j, (W1p.value (D j) : EuclideanSpace ℝ (Fin (finrank ℝ E + 1)) → ℝ)
      =ᵐ[volume.restrict (halfSpaceD (E := E))]
      fun x ↦ ⟪W1p.gradient u x, b j⟫_ℝ := fun j ↦
    ((hDu j).ae_eq ((W1p.hasWeakFDerivOn u).hasWeakLineDerivOn (b j))).mono fun x hx ↦ by
      simpa only [innerSL_apply_apply] using hx
  have htan_w22 : ∀ m : Fin (finrank ℝ E),
      ∃ W : Wkp volume (halfSpaceD (E := E)) 2 2, Wkp.firstOrder 1 W = D m.succ :=
    robin_tangential_w22 ha hK ha_cd ha_d1 ha_d2 ha_bdry hMβ0 hβ_cd hβ_cpt hβ_bd hβ_lip
      hu hU₂ D hDu hD_grad
  have hnorm_w22 : ∃ W : Wkp volume (halfSpaceD (E := E)) 2 2, Wkp.firstOrder 1 W = D 0 :=
    robin_normal_w22 ha hK ha_cd ha_d1 ha_d2 hu D hDu htan_w22
  refine Wkp.exists_value_eq_of_forall_hasWeakLineDerivOn b (W1p.value u) 2 fun i ↦ ?_
  refine Fin.cases ?_ ?_ i
  · obtain ⟨W, hW⟩ := hnorm_w22
    exact ⟨W, by rw [← Wkp.value_firstOrder 1 W, hW]; exact hDu 0⟩
  · intro m
    obtain ⟨W, hW⟩ := htan_w22 m
    exact ⟨W, by rw [← Wkp.value_firstOrder 1 W, hW]; exact hDu m.succ⟩

end HalfSpaceHigherRegularity

end TauCeti
