module

public import PaperLib.Analysis.PDE.MongeAmpere.BoundaryRegularity
public import TauCeti.Analysis.Holder.Normed

import PaperLib.Analysis.FixedPoint.MinkowskiLeraySchauder
import PaperLib.Analysis.PDE.MongeAmpere.AbreuBootstrap
import PaperLib.Analysis.PDE.MongeAmpere.DirichletSolvability
import PaperLib.Meta.Megatheorem
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Fourth-Order Power-Abreu SBVP Leray–Schauder Existence and `∀ q ∈ (n, ∞)` Regularity

Leray–Schauder fixed-point existence theory and `∀ q ∈ (n, ∞)` `W^{4,q}(Ω)` regularity for
fourth-order power-Abreu second boundary value problems (`θ < 1 / n`) on bounded uniformly convex
`C⁵` domains `Ω ⊆ ℝⁿ` (`n ≥ 1`):

* `PaperLib.PDE.holderBoxBall`: closed convex neighborhood in `HolderSpace β (closure Ω) ℝ` with
  interior constant anchors `HolderSpace.const c` (`isClosed_holderBoxBall`,
  `convex_holderBoxBall`, `const_mem_interior_holderBoxBall`).
* `PaperLib.PDE.exists_wkp_const`: constant `c` representative in `W^{2,s}(Ω)` with
  a.e.-vanishing pure second-order strong non-divergence operator.
* `PaperLib.PDE.powerAbreu_sbvp_leraySchauder_exists_w4s`: abstract Leray–Schauder fixed-point
  existence of a convex `C(closure Ω) ∩ C³(Ω) ∩ W^{4,s}(Ω)` solution (`s ∈ (n, ∞)`, `θ < 1 / n`)
  under a priori `C^{0,β}` bounds along the homotopy `t ∈ (0, 1]`.
* `PaperLib.PDE.powerAbreu_sbvp_exists_forall_w4q_of_apriori_linfty`: existence of a single convex
  solution `u ∈ C(closure Ω) ∩ C³(Ω)` belonging to `W^{4,q}(Ω)` simultaneously for all
  `q ∈ (n, ∞)` (`0 ≤ θ < 1 / n`, any `n ≥ 1`), from a uniform `L^∞` homotopy bound and two-sided
  `L^∞` forcing `-M_f ≤ G u ≤ M_plus`.
* `PaperLib.PDE.powerAbreu_sbvp_exists_forall_w4q_of_laplacian_growth`: two-dimensional
  (`n = 2`, `0 ≤ θ < 1 / 2`) counterpart allowing Laplacian-controlled forcing
  `-M_f - A Δu ≤ G u ≤ M_plus` (`A ≥ 0`).

## Main declarations

* `PaperLib.PDE.holderBoxBall`
* `PaperLib.PDE.holderBoxBall_def`
* `PaperLib.PDE.mem_holderBoxBall_iff`
* `PaperLib.PDE.isClosed_holderBoxBall`
* `PaperLib.PDE.convex_holderBoxBall`
* `PaperLib.PDE.const_mem_interior_holderBoxBall`
* `PaperLib.PDE.exists_wkp_const`
* `PaperLib.PDE.powerAbreu_sbvp_leraySchauder_exists_w4s`
* `PaperLib.PDE.powerAbreu_sbvp_exists_forall_w4q_of_apriori_linfty`
* `PaperLib.PDE.powerAbreu_sbvp_exists_forall_w4q_of_laplacian_growth`

## References

* S. K. Donaldson, *Extremal metrics on toric surfaces: a continuity method*,
  J. Differential Geom. **79** (2008), no. 3, 389–432, `doi:10.4310/jdg/1213798183`.
* L. C. Evans, *Partial Differential Equations*, 2nd ed., Graduate Studies in Mathematics,
  vol. 19, American Mathematical Society, 2010, `doi:10.1090/gsm/019`.
* D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Classics in Mathematics, Springer-Verlag, 2001, `doi:10.1007/978-3-642-61798-0`.
* B. Zhou, *The first boundary value problem for Abreu's equation*, Int. Math. Res. Not. IMRN
  **2012** (2012), no. 7, 1439–1484, `doi:10.1093/imrn/rnr076`.
-/

noncomputable section

namespace PaperLib.PDE

open Bornology Filter InnerProductSpace Laplacian Matrix MeasureTheory Metric Set
  TopologicalSpace Topology
open TauCeti (HolderSpace Wkp iteratedGradientChain iteratedGradientChain_succ
  iteratedGradientChain_zero)
open TauCeti.PDE
open scoped BoundedContinuousFunction ContDiff ENNReal Gradient NNReal RealInnerProductSpace

/-! ### Section 1: Hölder box-ball geometry and Sobolev preliminaries -/

section HolderBoxBall

/-- Closed convex box-ball `{w ∈ C^{0,β}(closure Ω) | lam_w ≤ w ≤ Lam_w ∧ ‖w‖ ≤ R_w}` used for
the Minkowski-gauge Leray–Schauder degree / fixed-point argument. -/
@[expose]
public def holderBoxBall {n : ℕ} (β : ℝ≥0) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (lam_w Lam_w R_w : ℝ) : Set (HolderSpace β (closure Ω) ℝ) :=
  {w | (∀ x : closure Ω, lam_w ≤ w x ∧ w x ≤ Lam_w) ∧ ‖w‖ ≤ R_w}

public theorem holderBoxBall_def {n : ℕ} (β : ℝ≥0) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (lam_w Lam_w R_w : ℝ) :
    holderBoxBall β Ω lam_w Lam_w R_w =
      {w | (∀ x : closure Ω, lam_w ≤ w x ∧ w x ≤ Lam_w) ∧ ‖w‖ ≤ R_w} := rfl

@[grind =]
public theorem mem_holderBoxBall_iff {n : ℕ} {β : ℝ≥0} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {lam_w Lam_w R_w : ℝ} {w : HolderSpace β (closure Ω) ℝ} :
    w ∈ holderBoxBall β Ω lam_w Lam_w R_w ↔
      (∀ x : closure Ω, lam_w ≤ w x ∧ w x ≤ Lam_w) ∧ ‖w‖ ≤ R_w := Iff.rfl

/-- `holderBoxBall` is closed in `HolderSpace β (closure Ω) ℝ`. -/
public theorem isClosed_holderBoxBall {n : ℕ} (β : ℝ≥0) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (lam_w Lam_w R_w : ℝ) :
    IsClosed (holderBoxBall β Ω lam_w Lam_w R_w) := by
  have heq : holderBoxBall β Ω lam_w Lam_w R_w =
      (⋂ x : closure Ω, (HolderSpace.evalCLM x) ⁻¹' Icc lam_w Lam_w) ∩
        closedBall (0 : HolderSpace β (closure Ω) ℝ) R_w := by
    ext w; simp [holderBoxBall_def]
  rw [heq]
  exact (isClosed_iInter fun x ↦ isClosed_Icc.preimage (HolderSpace.evalCLM x).continuous).inter
    isClosed_closedBall

/-- `holderBoxBall` is convex in `HolderSpace β (closure Ω) ℝ`. -/
public theorem convex_holderBoxBall {n : ℕ} (β : ℝ≥0) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (lam_w Lam_w R_w : ℝ) :
    Convex ℝ (holderBoxBall β Ω lam_w Lam_w R_w) := by
  intro w₁ hw₁ w₂ hw₂ a b ha hb hab
  refine ⟨fun x ↦ ?_, ?_⟩
  · simp only [HolderSpace.add_apply, HolderSpace.smul_apply, smul_eq_mul]
    have h1 := hw₁.1 x
    have h2 := hw₂.1 x
    refine ⟨?_, ?_⟩
    · calc lam_w = (a + b) * lam_w := by rw [hab, one_mul]
        _ = a * lam_w + b * lam_w := add_mul a b lam_w
        _ ≤ a * w₁ x + b * w₂ x := add_le_add (mul_le_mul_of_nonneg_left h1.1 ha)
            (mul_le_mul_of_nonneg_left h2.1 hb)
    · calc a * w₁ x + b * w₂ x ≤ a * Lam_w + b * Lam_w :=
            add_le_add (mul_le_mul_of_nonneg_left h1.2 ha) (mul_le_mul_of_nonneg_left h2.2 hb)
        _ = (a + b) * Lam_w := (add_mul a b Lam_w).symm
        _ = Lam_w := by rw [hab, one_mul]
  · calc ‖a • w₁ + b • w₂‖ ≤ ‖a • w₁‖ + ‖b • w₂‖ := norm_add_le _ _
      _ = a * ‖w₁‖ + b * ‖w₂‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      _ ≤ a * R_w + b * R_w := add_le_add (mul_le_mul_of_nonneg_left hw₁.2 ha)
          (mul_le_mul_of_nonneg_left hw₂.2 hb)
      _ = R_w := by rw [← add_mul, hab, one_mul]

/-- Pointwise interior criterion for `holderBoxBall`: if `lam_w + δ ≤ w x ≤ Lam_w - δ` for all `x`
and `‖w‖ + δ ≤ R_w` with `δ > 0`, then `w` lies in `interior (holderBoxBall β Ω lam_w Lam_w R_w)`.
-/
private lemma mem_interior_holderBoxBall_of_margin {n : ℕ} {β : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {lam_w Lam_w R_w δ : ℝ}
    {w : HolderSpace β (closure Ω) ℝ} (hδ : 0 < δ)
    (hpt : ∀ x : closure Ω, lam_w + δ ≤ w x ∧ w x ≤ Lam_w - δ)
    (hnorm : ‖w‖ + δ ≤ R_w) :
    w ∈ interior (holderBoxBall β Ω lam_w Lam_w R_w) := by
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
  refine ⟨δ, hδ, fun y hy ↦ ⟨fun x ↦ ?_, ?_⟩⟩
  · have hdiff : |y x - w x| < δ := by
      have hle : ‖(y - w) x‖ ≤ ‖y - w‖ := (y - w).norm_apply_le x
      have hlt : ‖y - w‖ < δ := by simpa [dist_eq_norm] using hy
      simpa only [HolderSpace.sub_apply, Real.norm_eq_abs] using hle.trans_lt hlt
    rw [abs_lt] at hdiff
    have hx := hpt x
    exact ⟨by linarith, by linarith⟩
  · have hlt : ‖y - w‖ < δ := by simpa [dist_eq_norm] using hy
    have htri : ‖y‖ ≤ ‖y - w‖ + ‖w‖ := by simpa [sub_add_cancel] using norm_add_le (y - w) w
    linarith

/-- If `lam_w < c < Lam_w` and `|c| < R_w`, the constant function `c` lies in the topological
interior of `holderBoxBall β Ω lam_w Lam_w R_w`. -/
public theorem const_mem_interior_holderBoxBall {n : ℕ} (β : ℝ≥0)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) {c lam_w Lam_w R_w : ℝ}
    (hlam : lam_w < c) (hLam : c < Lam_w) (hcR : |c| < R_w) :
    HolderSpace.const c ∈ interior (holderBoxBall β Ω lam_w Lam_w R_w) := by
  set δ : ℝ := min (c - lam_w) (min (Lam_w - c) (R_w - |c|)) / 2
  have hδ : 0 < δ := half_pos (lt_min (sub_pos.mpr hlam)
    (lt_min (sub_pos.mpr hLam) (sub_pos.mpr hcR)))
  have h1 : δ ≤ c - lam_w := (half_le_self (by positivity)).trans (min_le_left _ _)
  have h2 : δ ≤ Lam_w - c :=
    (half_le_self (by positivity)).trans ((min_le_right _ _).trans (min_le_left _ _))
  have h3 : δ ≤ R_w - |c| :=
    (half_le_self (by positivity)).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hc : ‖(HolderSpace.const c : HolderSpace β (closure Ω) ℝ)‖ ≤ |c| := by
    simpa [Real.norm_eq_abs] using HolderSpace.norm_const_le (α := β) (X := closure Ω) c
  exact mem_interior_holderBoxBall_of_margin hδ
    (fun x ↦ by simp only [HolderSpace.const_apply]; exact ⟨by linarith, by linarith⟩)
    (by linarith)

/-- Constant `c` Sobolev element in `W^{2,s}(Ω)` (`s < ∞`) on a bounded open set `Ω`, with
a.e.-vanishing pure second-order strong non-divergence operator. -/
public theorem exists_wkp_const {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {s : ℝ≥0∞} [Fact (1 ≤ s)] (hs_top : s ≠ ⊤) (c : ℝ) :
    ∃ cW : Wkp volume ⟨Ω, hΩo⟩ s 2,
      (Wkp.value 2 cW : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict Ω] (fun _ ↦ c) ∧
      ∀ a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ,
        strongNonDivergenceOp a 0 0 cW =ᵐ[volume.restrict Ω] 0 := by
  obtain ⟨cW, hc_val, _⟩ := exists_wkp_of_contDiffOn_three hΩo hΩb hs_top
    (ψ := fun _ ↦ c) (Mψ := |c|) (abs_nonneg c) contDiffOn_const fun m _ x _ ↦ by
      cases m with
      | zero => simp [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
      | succ m =>
        rw [iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero]
        exact abs_nonneg c
  refine ⟨cW, hc_val, fun a ↦ ?_⟩
  have hg_ae := Wkp.iteratedGradient_ae_eq_of_contDiffOn (mu := volume) (Omega := ⟨Ω, hΩo⟩)
    (p := s) 1 cW contDiffOn_const hc_val
  filter_upwards [hg_ae] with x hx
  have hchain0 : iteratedGradientChain (fun _ : EuclideanSpace ℝ (Fin n) ↦ c) 1 x = 0 := by
    rw [iteratedGradientChain_succ, iteratedGradientChain_zero]
    have hgrad0 : (∇ fun _ : EuclideanSpace ℝ (Fin n) ↦ c) = 0 := by
      ext y; simp [gradient]
    rw [hgrad0]; simp
  rw [strongNonDivergenceOp_apply, hx, hchain0]
  simp

private lemma strongNonDivergenceOp_add_zero_ae {n : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin n))} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (u v : Wkp volume Omega p 2) :
    strongNonDivergenceOp a 0 0 (u + v) =ᵐ[volume.restrict Omega]
      fun x ↦ strongNonDivergenceOp a 0 0 u x + strongNonDivergenceOp a 0 0 v x := by
  have h := strongNonDivergenceOp_sub_zero_ae a (u + v) v
  rw [add_sub_cancel_right] at h
  filter_upwards [h] with x hx; linarith

private lemma laplacian_nonneg_of_convexOn {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu_conv : ConvexOn ℝ Ω u) (hu_cd : ContDiffOn ℝ 2 u Ω)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) :
    0 ≤ Δ u x := by
  have hpsd := mongeAmpereHessian_posSemidef_of_convexOn hΩ hu_conv hu_cd hx
  have htr : Δ u x = (mongeAmpereHessian u x).trace := by
    rw [← nonDivergenceOp_one_zero_zero_eq_laplacian, nonDivergenceOp_apply, Matrix.trace]
    simp only [Pi.zero_apply, map_zero, add_zero, zero_mul, Matrix.diag_apply, Matrix.one_apply,
      ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      mongeAmpereHessian_apply]
  rw [htr]
  exact hpsd.trace_nonneg

private lemma tendsto_cofactor_of_tendstoUniformlyOn_d2 {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {C₃ : ℝ}
    {uk : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (huk_d2 : ∀ k, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ 2 (uk k) x‖ ≤ C₃)
    (hu_d2 : ∀ x ∈ Ω, ‖iteratedFDeriv ℝ 2 u x‖ ≤ C₃)
    (hd2_tend : TendstoUniformlyOn (fun k ↦ fderiv ℝ (fderiv ℝ (uk k)))
      (fderiv ℝ (fderiv ℝ u)) atTop Ω) :
    ∀ ε > 0, ∃ N : ℕ, ∀ k ≥ N, ∀ x ∈ Ω, ∀ i j : Fin n,
      |mongeAmpereCofactor (uk k) x i j - mongeAmpereCofactor u x i j| ≤ ε := by
  let M : ℝ := max C₃ 1
  have hM1 : 1 ≤ M := le_max_right C₃ 1
  have hM_pos : 0 < M := zero_lt_one.trans_le hM1
  have hCM : C₃ ≤ M := le_max_left C₃ 1
  have hentry_bdd : ∀ {v : EuclideanSpace ℝ (Fin n) → ℝ},
      (∀ x ∈ Ω, ‖iteratedFDeriv ℝ 2 v x‖ ≤ C₃) →
      ∀ x ∈ Ω, ∀ r s : Fin n, |mongeAmpereHessian v x r s| ≤ C₃ := fun {v} hv x hx r s ↦ by
    rw [mongeAmpereHessian_apply, ← Real.norm_eq_abs]
    have h := ((fderiv ℝ (fderiv ℝ v) x (EuclideanSpace.single r 1)).le_opNorm
      (EuclideanSpace.single s 1)).trans (mul_le_mul_of_nonneg_right
        ((fderiv ℝ (fderiv ℝ v) x).le_opNorm (EuclideanSpace.single r 1)) (norm_nonneg _))
    have hc := TauCeti.continuousMultilinearCurryFin2_iteratedFDeriv_two (𝕜 := ℝ) v x
    have hnorm : ‖fderiv ℝ (fderiv ℝ v) x‖ = ‖iteratedFDeriv ℝ 2 v x‖ := by
      rw [← hc]; exact (TauCeti.continuousMultilinearCurryFin2 ℝ _ ℝ).norm_map _
    simp only [PiLp.norm_single, norm_one, mul_one, hnorm] at h
    exact h.trans (hv x hx)
  set C_lip : ℝ := (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * M ^ (n - 1) * (n : ℝ) ^ 2 + 1
  have hClip_pos : 0 < C_lip := by positivity
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((Metric.tendstoUniformlyOn_iff.mp hd2_tend) (ε / C_lip) (div_pos hε hClip_pos))
  refine ⟨N, fun k hk x hx i j ↦ ?_⟩
  have hd2_lt : ‖fderiv ℝ (fderiv ℝ (uk k)) x - fderiv ℝ (fderiv ℝ u) x‖ ≤ ε / C_lip := by
    rw [← dist_eq_norm, dist_comm]; exact (hN k hk x hx).le
  have hentry_diff : ∀ r s : Fin n,
      |mongeAmpereHessian (uk k) x r s - mongeAmpereHessian u x r s| ≤ ε / C_lip := fun r s ↦ by
    rw [mongeAmpereHessian_apply, mongeAmpereHessian_apply, ← Real.norm_eq_abs]
    have h := (((fderiv ℝ (fderiv ℝ (uk k)) x - fderiv ℝ (fderiv ℝ u) x)
      (EuclideanSpace.single r 1)).le_opNorm (EuclideanSpace.single s 1)).trans
      (mul_le_mul_of_nonneg_right ((fderiv ℝ (fderiv ℝ (uk k)) x -
        fderiv ℝ (fderiv ℝ u) x).le_opNorm (EuclideanSpace.single r 1)) (norm_nonneg _))
    simp only [PiLp.norm_single, norm_one, mul_one] at h
    exact h.trans hd2_lt
  let A' := (mongeAmpereHessian (uk k) x).updateRow j (Pi.single i (1 : ℝ))
  let B' := (mongeAmpereHessian u x).updateRow j (Pi.single i (1 : ℝ))
  have hcolA : ∀ r s, |A' r s| ≤ M := fun r s ↦ by
    by_cases hr : r = j
    · subst hr; simp only [A', Matrix.updateRow_self, Pi.single_apply]
      split_ifs <;> simp [hM1, hM_pos.le]
    · simp only [A', Matrix.updateRow_ne hr]; exact (hentry_bdd (huk_d2 k) x hx r s).trans hCM
  have hcolB : ∀ r s, |B' r s| ≤ M := fun r s ↦ by
    by_cases hr : r = j
    · subst hr; simp only [B', Matrix.updateRow_self, Pi.single_apply]
      split_ifs <;> simp [hM1, hM_pos.le]
    · simp only [B', Matrix.updateRow_ne hr]; exact (hentry_bdd hu_d2 x hx r s).trans hCM
  have hdiffAB : ∀ r s, |A' r s - B' r s| ≤ ε / C_lip := fun r s ↦ by
    by_cases hr : r = j
    · subst hr; simp only [A', B', Matrix.updateRow_self, sub_self, abs_zero]
      exact (div_pos hε hClip_pos).le
    · simp only [A', B', Matrix.updateRow_ne hr]; exact hentry_diff r s
  have hprod_diff : ∀ (f g : Fin n → ℝ), (∀ r, |f r| ≤ M) → (∀ r, |g r| ≤ M) →
      |∏ r, f r - ∏ r, g r| ≤ M ^ (n - 1) * ∑ r, |f r - g r| := by
    intro f g hf hg
    have hgen : ∀ m : ℕ, ∀ (a b : Fin m → ℝ), (∀ r, |a r| ≤ M) → (∀ r, |b r| ≤ M) →
        |∏ r, a r - ∏ r, b r| ≤ M ^ (m - 1) * ∑ r, |a r - b r| := by
      intro m; induction m with
      | zero => simp
      | succ m ih =>
        intro a b ha hb
        cases m with
        | zero => simp
        | succ m =>
          rw [Fin.prod_univ_succ (f := a), Fin.prod_univ_succ (f := b), Fin.sum_univ_succ]
          have hsplit : a 0 * ∏ r : Fin (m + 1), a r.succ - b 0 * ∏ r : Fin (m + 1), b r.succ =
              (a 0 - b 0) * ∏ r : Fin (m + 1), a r.succ +
                b 0 * (∏ r : Fin (m + 1), a r.succ - ∏ r : Fin (m + 1), b r.succ) := by ring
          have hpA : |∏ r : Fin (m + 1), a r.succ| ≤ M ^ (m + 1) := by
            rw [Finset.abs_prod]
            exact (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _)
              (fun r _ ↦ ha r.succ)).trans_eq (by simp)
          have hih := ih (fun r ↦ a r.succ) (fun r ↦ b r.succ)
            (fun r ↦ ha r.succ) (fun r ↦ hb r.succ)
          calc |a 0 * ∏ r : Fin (m + 1), a r.succ - b 0 * ∏ r : Fin (m + 1), b r.succ|
              ≤ |(a 0 - b 0) * ∏ r : Fin (m + 1), a r.succ| +
                  |b 0 * (∏ r : Fin (m + 1), a r.succ - ∏ r : Fin (m + 1), b r.succ)| := by
                rw [hsplit]; exact abs_add_le _ _
            _ = |a 0 - b 0| * |∏ r : Fin (m + 1), a r.succ| +
                  |b 0| * |∏ r : Fin (m + 1), a r.succ - ∏ r : Fin (m + 1), b r.succ| := by
                rw [abs_mul, abs_mul]
            _ ≤ |a 0 - b 0| * M ^ (m + 1) +
                  M * (M ^ m * ∑ r : Fin (m + 1), |a r.succ - b r.succ|) :=
                add_le_add (mul_le_mul_of_nonneg_left hpA (abs_nonneg _))
                  (mul_le_mul (hb 0) (by simpa using hih) (abs_nonneg _) hM_pos.le)
            _ = M ^ (m + 1) * (|a 0 - b 0| + ∑ r : Fin (m + 1), |a r.succ - b r.succ|) := by
                rw [← mul_assoc, ← pow_succ']; ring
    exact hgen n f g hf hg
  rw [mongeAmpereCofactor_apply, mongeAmpereCofactor_apply, Matrix.adjugate_apply,
    Matrix.adjugate_apply, Matrix.det_apply, Matrix.det_apply, ← Finset.sum_sub_distrib]
  have hsum_perm : |∑ σ : Equiv.Perm (Fin n),
      ((Equiv.Perm.sign σ : ℤ) • ∏ r, A' (σ r) r -
        (Equiv.Perm.sign σ : ℤ) • ∏ r, B' (σ r) r)| ≤
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * (M ^ (n - 1) * ((n : ℝ) * (ε / C_lip))) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum (g := fun _ ↦ M ^ (n - 1) * ((n : ℝ) * (ε / C_lip)))
      fun σ _ ↦ ?_).trans_eq (by simp)
    rw [zsmul_eq_mul, zsmul_eq_mul, ← mul_sub, abs_mul]
    have hsign : |((Equiv.Perm.sign σ : ℤ) : ℝ)| = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]
    rw [hsign, one_mul]
    refine (hprod_diff (fun r ↦ A' (σ r) r) (fun r ↦ B' (σ r) r)
      (fun r ↦ hcolA (σ r) r) (fun r ↦ hcolB (σ r) r)).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact (Finset.sum_le_sum (g := fun _ ↦ ε / C_lip) fun r _ ↦ hdiffAB (σ r) r).trans_eq
      (by simp)
  have hle_tot : (Fintype.card (Equiv.Perm (Fin n)) : ℝ) *
      (M ^ (n - 1) * ((n : ℝ) * (ε / C_lip))) ≤ C_lip * (ε / C_lip) := by
    have h1 : (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * (M ^ (n - 1) * ((n : ℝ) * (ε / C_lip))) ≤
        ((Fintype.card (Equiv.Perm (Fin n)) : ℝ) * M ^ (n - 1) * (n : ℝ) ^ 2) * (ε / C_lip) := by
      have hn_le : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
        rcases Nat.eq_zero_or_pos n with rfl | hpos
        · simp
        · have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hpos
          nlinarith
      have hfac : (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * M ^ (n - 1) * (n : ℝ) ≤
          (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * M ^ (n - 1) * (n : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left hn_le (by positivity)
      calc (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * (M ^ (n - 1) * ((n : ℝ) * (ε / C_lip)))
          = ((Fintype.card (Equiv.Perm (Fin n)) : ℝ) * M ^ (n - 1) * (n : ℝ)) * (ε / C_lip) := by
              ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hfac (div_pos hε hClip_pos).le
    exact h1.trans (mul_le_mul_of_nonneg_right (by dsimp only [C_lip]; linarith)
      (div_pos hε hClip_pos).le)
  exact hsum_perm.trans (hle_tot.trans_eq (mul_div_cancel₀ ε hClip_pos.ne'))

private lemma holderOnWith_rpow_of_mem_holderBoxBall {n : ℕ} {β₀ : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} [DecidablePred (· ∈ closure Ω)]
    {lam_w Lam_w R_w r_exp : ℝ}
    (hlam_w : 0 < lam_w) (hRw : 0 ≤ R_w)
    {w : HolderSpace β₀ (closure Ω) ℝ} (hwK : w ∈ holderBoxBall β₀ Ω lam_w Lam_w R_w) :
    HolderOnWith
      ((|r_exp| * max (lam_w ^ (r_exp - 1)) (Lam_w ^ (r_exp - 1))) * R_w).toNNReal β₀
      (fun x ↦ if hx : x ∈ closure Ω then (w ⟨x, hx⟩) ^ r_exp else 1) (closure Ω) := by
  set L_pow : ℝ := |r_exp| * max (lam_w ^ (r_exp - 1)) (Lam_w ^ (r_exp - 1))
  have hLpow_nn : 0 ≤ L_pow := mul_nonneg (abs_nonneg _)
    (le_trans (Real.rpow_nonneg hlam_w.le _) (le_max_left _ _))
  have hw_ext_hol : HolderOnWith R_w.toNNReal β₀
      (fun x ↦ if hx : x ∈ closure Ω then w ⟨x, hx⟩ else 1) (closure Ω) :=
    HolderOnWith.of_dist_le fun x hx y hy ↦ by
      simp only [hx, hy, ↓reduceDIte]
      have hd := w.holderWith_nnnorm.dist_le ⟨x, hx⟩ ⟨y, hy⟩
      rw [Subtype.dist_eq, coe_nnNorm] at hd
      exact hd.trans (by
        rw [Real.coe_toNNReal R_w hRw]
        exact mul_le_mul_of_nonneg_right hwK.2 (by positivity))
  have h1 := holderOnWith_rpow_of_bounds hlam_w r_exp
    (f := fun x ↦ if hx : x ∈ closure Ω then w ⟨x, hx⟩ else 1)
    (fun x hx ↦ by simp only [hx, ↓reduceDIte]; exact hwK.1 ⟨x, hx⟩) hw_ext_hol
  refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
  have hd := h1.dist_le hx hy
  simp only [hx, hy, ↓reduceDIte] at hd
  rw [NNReal.coe_mul, Real.coe_toNNReal L_pow hLpow_nn, Real.coe_toNNReal R_w hRw] at hd
  simpa only [hx, hy, ↓reduceDIte, Real.coe_toNNReal (L_pow * R_w) (mul_nonneg hLpow_nn hRw)]
    using hd

private lemma tendstoUniformlyOn_rpow_of_tendsto_holderBoxBall {n : ℕ} {β₀ : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} [DecidablePred (· ∈ closure Ω)]
    {lam_w Lam_w R_w r_exp : ℝ} (hlam_w : 0 < lam_w)
    {wk : ℕ → holderBoxBall β₀ Ω lam_w Lam_w R_w} {wlim : holderBoxBall β₀ Ω lam_w Lam_w R_w}
    (hwk_tend : Tendsto wk atTop (𝓝 wlim)) :
    TendstoUniformlyOn
      (fun k x ↦ if hx : x ∈ closure Ω then ((wk k).1 ⟨x, hx⟩) ^ r_exp else 1)
      (fun x ↦ if hx : x ∈ closure Ω then (wlim.1 ⟨x, hx⟩) ^ r_exp else 1) atTop Ω := by
  have hwk_val : Tendsto (fun k ↦ (wk k).1) atTop (𝓝 wlim.1) :=
    (continuous_subtype_val.tendsto wlim).comp hwk_tend
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  set L_pow : ℝ := |r_exp| * max (lam_w ^ (r_exp - 1)) (Lam_w ^ (r_exp - 1))
  have hLpow_nn : 0 ≤ L_pow := mul_nonneg (abs_nonneg _)
    (le_trans (Real.rpow_nonneg hlam_w.le _) (le_max_left _ _))
  have hlip := lipschitzOnWith_rpow_Icc hlam_w (b := Lam_w) r_exp
  set L1 : ℝ := L_pow + 1
  have hL1 : 0 < L1 := by positivity
  have hnorm_zero : Tendsto (fun k ↦ ‖(wk k).1 - wlim.1‖) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp hwk_val
  filter_upwards [(Metric.tendsto_nhds.mp hnorm_zero) (ε / L1) (div_pos hε hL1)] with k hk x hx
  have hk' : ‖(wk k).1 - wlim.1‖ < ε / L1 := by
    simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hk
  have hd_pt : dist ((wk k).1 ⟨x, subset_closure hx⟩) (wlim.1 ⟨x, subset_closure hx⟩) ≤
      ‖(wk k).1 - wlim.1‖ := by
    rw [Real.dist_eq, ← Real.norm_eq_abs, ← HolderSpace.sub_apply]
    exact ((wk k).1 - wlim.1).norm_apply_le ⟨x, subset_closure hx⟩
  have hlip_pt := hlip.dist_le_mul ((wk k).1 ⟨x, subset_closure hx⟩)
    ((wk k).2.1 ⟨x, subset_closure hx⟩) (wlim.1 ⟨x, subset_closure hx⟩)
    (wlim.2.1 ⟨x, subset_closure hx⟩)
  rw [Real.coe_toNNReal L_pow hLpow_nn] at hlip_pt
  rw [dist_comm]
  simp only [subset_closure hx, ↓reduceDIte]
  calc dist (((wk k).1 ⟨x, subset_closure hx⟩) ^ r_exp)
          ((wlim.1 ⟨x, subset_closure hx⟩) ^ r_exp)
      ≤ L_pow * ‖(wk k).1 - wlim.1‖ := hlip_pt.trans (mul_le_mul_of_nonneg_left hd_pt hLpow_nn)
    _ ≤ L1 * ‖(wk k).1 - wlim.1‖ :=
        mul_le_mul_of_nonneg_right (by dsimp only [L1]; linarith) (norm_nonneg _)
    _ < L1 * (ε / L1) := mul_lt_mul_of_pos_left hk' hL1
    _ = ε := mul_div_cancel₀ ε hL1.ne'

private lemma wkp_value_linear_comb {n : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin n))}
    {s : ℝ≥0∞} [Fact (1 ≤ s)] (t : ℝ) (u v : Wkp volume Omega s 2) :
    Wkp.value 2 ((1 - t) • u + t • v) = (1 - t) • Wkp.value 2 u + t • Wkp.value 2 v := by
  rw [← Wkp.valueL_apply (mu := volume) (Omega := Omega) (p := s) 2, map_add, map_smul, map_smul,
    Wkp.valueL_apply, Wkp.valueL_apply]

private lemma mem_interior_holderBoxBall_of_apriori {n : ℕ} {β₀ : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} [DecidablePred (· ∈ closure Ω)]
    {c_w M_w K_w lam_w Lam_w R_w : ℝ} (hcw : 0 < c_w) (hcwMw : c_w ≤ M_w) (hKw : 0 ≤ K_w)
    (hlam_lt : lam_w < c_w) (hMw_lt : M_w < Lam_w) (hR_ge : M_w + K_w + 1 ≤ R_w)
    {w : HolderSpace β₀ (closure Ω) ℝ}
    (hbnd : ∀ x ∈ closure Ω, c_w ≤ (if hx : x ∈ closure Ω then w ⟨x, hx⟩ else 0) ∧
      (if hx : x ∈ closure Ω then w ⟨x, hx⟩ else 0) ≤ M_w)
    (hhol : HolderOnWith K_w.toNNReal β₀
      (fun x ↦ if hx : x ∈ closure Ω then w ⟨x, hx⟩ else 0) (closure Ω)) :
    w ∈ interior (holderBoxBall β₀ Ω lam_w Lam_w R_w) := by
  have hw_bnd : ∀ x : closure Ω, c_w ≤ w x ∧ w x ≤ M_w := fun x ↦ by
    simpa only [x.2, ↓reduceDIte] using hbnd x.1 x.2
  have hw_hol : HolderWith K_w.toNNReal β₀ w := fun x y ↦ by
    have h := hhol x.1 x.2 y.1 y.2
    simpa only [x.2, y.2, ↓reduceDIte, Subtype.edist_eq] using h
  have hMw_nn : 0 ≤ M_w := (hcw.trans_le hcwMw).le
  have hnorm_le : ‖w‖ ≤ M_w + K_w :=
    (HolderSpace.norm_le_of_norm_le_of_holderWith hMw_nn
      (fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (hcw.trans_le (hw_bnd x).1)]
        exact (hw_bnd x).2) hw_hol).trans_eq (by rw [Real.coe_toNNReal K_w hKw])
  set δ : ℝ := min (c_w - lam_w) (min (Lam_w - M_w) 1) / 2
  have hδ : 0 < δ := half_pos (lt_min (sub_pos.mpr hlam_lt)
    (lt_min (sub_pos.mpr hMw_lt) zero_lt_one))
  have hd1 : δ ≤ c_w - lam_w := (half_le_self (by positivity)).trans (min_le_left _ _)
  have hd2 : δ ≤ Lam_w - M_w :=
    (half_le_self (by positivity)).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hd3 : δ ≤ 1 :=
    (half_le_self (by positivity)).trans ((min_le_right _ _).trans (min_le_right _ _))
  exact mem_interior_holderBoxBall_of_margin hδ
    (fun x ↦ ⟨by linarith [(hw_bnd x).1], by linarith [(hw_bnd x).2]⟩)
    (by linarith)

end HolderBoxBall

/-! ### Section 2: Leray–Schauder fixed-point existence and `∀ q ∈ (n, ∞)` regularity -/

section LeraySchauderExistence

/-- **Abstract Leray–Schauder existence of `W^{4,s}(Ω)` (`s ∈ (n, ∞)`) solutions for fourth-order
power-Abreu SBVPs (`θ < 1 / n`).**

Let `Ω ⊆ ℝⁿ` be a bounded uniformly convex `C⁵` domain (`IsUniformlyConvexDomainOfClass 5 Ω`,
which entails `n ≥ 1`), `θ < 1 / n`, `n < s < ∞`, `0 < β₀ < 1`, `φ ∈ C(closure Ω) ∩ C⁵(Ω)` with
derivatives bounded by `Mφ`, and `ψ ∈ C(closure Ω) ∩ C³(Ω)` with derivatives bounded by `Mψ`.
Suppose `G` maps bounded convex `C(closure Ω) ∩ C²(Ω)` functions (with `u = φ` on `frontier Ω` and
bounded positive Monge–Ampère determinant) boundedly and `C² → L^s` sequentially continuously into
`L^s(Ω)`. If every homotopy solution `(u, w, wW)` with `u ∈ W^{4,s}(Ω)` and
`det(D²u) ≥ c_det > 0` of `L_u wW = t · G u` in `Ω`, `w = (1 - t) + t · ψ` on `frontier Ω`
(`t ∈ (0, 1]`) satisfies uniform bounds `0 < c_w ≤ w ≤ M_w` and
`HolderOnWith K_w β₀ w (closure Ω)`, then there exists a solution `(u, w, uW, wW)` at `t = 1` with
`u ∈ C(closure Ω) ∩ C³(Ω) ∩ W^{4,s}(Ω)`, `w ∈ C(closure Ω) ∩ W^{2,s}(Ω)`, `c_w ≤ w ≤ M_w`, and
`HolderOnWith K_w β₀ w (closure Ω)`. -/
@[megatheorem_corollary]
public theorem powerAbreu_sbvp_leraySchauder_exists_w4s
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsUniformlyConvexDomainOfClass 5 Ω)
    {θ : ℝ} (hθ1 : θ < 1 / (n : ℝ))
    {s : ℝ≥0∞} [Fact (1 ≤ s)] (hs : (n : ℝ≥0∞) < s) (hs_top : s ≠ ⊤)
    {β₀ : ℝ≥0} (hβ₀ : 0 < β₀) (hβ₀1 : β₀ < 1)
    {φ ψ : EuclideanSpace ℝ (Fin n) → ℝ} {Mφ Mψ c_w M_w K_w : ℝ}
    (hMφ : 0 ≤ Mφ) (hMψ : 0 ≤ Mψ)
    (hcw : 0 < c_w) (hcwMw : c_w ≤ M_w) (hKw : 0 ≤ K_w)
    (hφ_c : ContinuousOn φ (closure Ω)) (hφ_cd : ContDiffOn ℝ 5 φ Ω)
    (hφ_bdd : ∀ m ≤ 5, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ m φ x‖ ≤ Mφ)
    (hψ_c : ContinuousOn ψ (closure Ω)) (hψ_cd : ContDiffOn ℝ 3 ψ Ω)
    (hψ_bdd : ∀ m ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ m ψ x‖ ≤ Mψ)
    (G : (EuclideanSpace ℝ (Fin n) → ℝ) → (EuclideanSpace ℝ (Fin n) → ℝ))
    (hG_bdd : ∀ {lam Lam C₃ : ℝ}, 0 < lam → lam ≤ Lam → 0 < C₃ →
      ∃ M_G : ℝ, 0 ≤ M_G ∧ ∀ {u : EuclideanSpace ℝ (Fin n) → ℝ},
        ContinuousOn u (closure Ω) → ContDiffOn ℝ 2 u Ω → ConvexOn ℝ Ω u →
        Set.EqOn u φ (frontier Ω) →
        (∀ x ∈ Ω, lam ≤ mongeAmpereDet u x ∧ mongeAmpereDet u x ≤ Lam) →
        (∀ x ∈ Ω, |u x| ≤ C₃ ∧ ‖∇ u x‖ ≤ C₃ ∧ ‖iteratedFDeriv ℝ 2 u x‖ ≤ C₃) →
        MemLp (G u) s (volume.restrict Ω) ∧
          (eLpNorm (G u) s (volume.restrict Ω)).toReal ≤ M_G)
    (hG_cont : ∀ {lam Lam C₃ : ℝ}, 0 < lam → lam ≤ Lam → 0 < C₃ →
      ∀ (uk : ℕ → EuclideanSpace ℝ (Fin n) → ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ),
        (∀ k, ContinuousOn (uk k) (closure Ω) ∧ ContDiffOn ℝ 2 (uk k) Ω ∧ ConvexOn ℝ Ω (uk k) ∧
          Set.EqOn (uk k) φ (frontier Ω) ∧
          (∀ x ∈ Ω, lam ≤ mongeAmpereDet (uk k) x ∧ mongeAmpereDet (uk k) x ≤ Lam) ∧
          (∀ x ∈ Ω, |uk k x| ≤ C₃ ∧ ‖∇ (uk k) x‖ ≤ C₃ ∧ ‖iteratedFDeriv ℝ 2 (uk k) x‖ ≤ C₃)) →
        ContinuousOn u (closure Ω) → ContDiffOn ℝ 2 u Ω → ConvexOn ℝ Ω u →
        Set.EqOn u φ (frontier Ω) →
        (∀ x ∈ Ω, lam ≤ mongeAmpereDet u x ∧ mongeAmpereDet u x ≤ Lam) →
        (∀ x ∈ Ω, |u x| ≤ C₃ ∧ ‖∇ u x‖ ≤ C₃ ∧ ‖iteratedFDeriv ℝ 2 u x‖ ≤ C₃) →
        TendstoUniformlyOn uk u atTop (closure Ω) →
        TendstoUniformlyOn (fun k ↦ fderiv ℝ (uk k)) (fderiv ℝ u) atTop Ω →
        TendstoUniformlyOn (fun k ↦ fderiv ℝ (fderiv ℝ (uk k))) (fderiv ℝ (fderiv ℝ u)) atTop Ω →
        Tendsto (fun k ↦ (eLpNorm (fun x ↦ G (uk k) x - G u x) s (volume.restrict Ω)).toReal)
          atTop (𝓝 0))
    (h_apriori : ∀ {t : ℝ}, t ∈ Ioc (0 : ℝ) 1 →
      ∀ {u w : EuclideanSpace ℝ (Fin n) → ℝ} (wW : Wkp volume ⟨Ω, hΩ.isOpen⟩ s 2),
        ContinuousOn u (closure Ω) → ContDiffOn ℝ 2 u Ω → ConvexOn ℝ Ω u →
        Set.EqOn u φ (frontier Ω) →
        (∃ c_det > 0, ∀ x ∈ Ω, c_det ≤ mongeAmpereDet u x) →
        (∃ uW : Wkp volume ⟨Ω, hΩ.isOpen⟩ s 4,
          (Wkp.value 4 uW : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict Ω] u) →
        ContinuousOn w (closure Ω) →
        (∀ x ∈ Ω, w x = (mongeAmpereDet u x) ^ (θ - 1)) →
        (∀ z ∈ frontier Ω, w z = (1 - t) + t * ψ z) →
        (Wkp.value 2 wW : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict Ω] w →
        strongNonDivergenceOp (mongeAmpereCofactor u) 0 0 wW =ᵐ[volume.restrict Ω]
          (fun x ↦ t * G u x) →
        (∀ x ∈ closure Ω, c_w ≤ w x ∧ w x ≤ M_w) ∧
          HolderOnWith K_w.toNNReal β₀ w (closure Ω)) :
    ∃ (u w : EuclideanSpace ℝ (Fin n) → ℝ)
      (uW : Wkp volume ⟨Ω, hΩ.isOpen⟩ s 4) (wW : Wkp volume ⟨Ω, hΩ.isOpen⟩ s 2),
      ContinuousOn u (closure Ω) ∧ ContDiffOn ℝ 3 u Ω ∧ ConvexOn ℝ Ω u ∧
      Set.EqOn u φ (frontier Ω) ∧
      (∀ x ∈ Ω, 0 < mongeAmpereDet u x) ∧
      ContinuousOn w (closure Ω) ∧
      (∀ x ∈ closure Ω, c_w ≤ w x ∧ w x ≤ M_w) ∧
      HolderOnWith K_w.toNNReal β₀ w (closure Ω) ∧
      (∀ x ∈ Ω, w x = (mongeAmpereDet u x) ^ (θ - 1)) ∧
      Set.EqOn w ψ (frontier Ω) ∧
      (Wkp.value 4 uW : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict Ω] u ∧
      (Wkp.value 2 wW : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict Ω] w ∧
      strongNonDivergenceOp (mongeAmpereCofactor u) 0 0 wW =ᵐ[volume.restrict Ω] G u := by
  classical
  have hn : 0 < n := hΩ.dim_pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hs_gt1 : 1 < s := lt_of_le_of_lt (by exact_mod_cast hn) hs
  have hΩ3 : IsUniformlyConvexDomainOfClass 3 Ω := hΩ.of_le (by norm_num)
  have hθ1_neg : θ - 1 < 0 := by
    have hinv : 1 / (n : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hn) hn_pos.le
    linarith
  set r_exp : ℝ := 1 / (θ - 1)
  have hr_neg : r_exp < 0 := one_div_neg.mpr hθ1_neg
  set lam_w : ℝ := min (1 / 2) (c_w / 2)
  set Lam_w : ℝ := max 2 (2 * M_w)
  set R_w : ℝ := max 2 (M_w + K_w + 1)
  have hlam_w_pos : 0 < lam_w := lt_min (by norm_num) (half_pos hcw)
  have hlam_w_lt_cw : lam_w < c_w := (min_le_right _ _).trans_lt (half_lt_self hcw)
  have hMw_lt_Lam_w : M_w < Lam_w := (by linarith : M_w < 2 * M_w).trans_le (le_max_right _ _)
  have hlam_w_lt1 : lam_w < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have h1_lt_Lam_w : 1 < Lam_w := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have h1_lt_R_w : 1 < R_w := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hlam_w_le_Lam_w : lam_w ≤ Lam_w := (hlam_w_lt1.trans h1_lt_Lam_w).le
  set K : Set (HolderSpace β₀ (closure Ω) ℝ) := holderBoxBall β₀ Ω lam_w Lam_w R_w
  let x₀ : HolderSpace β₀ (closure Ω) ℝ := HolderSpace.const 1
  have hK_closed : IsClosed K := isClosed_holderBoxBall β₀ Ω lam_w Lam_w R_w
  have hK_conv : Convex ℝ K := convex_holderBoxBall β₀ Ω lam_w Lam_w R_w
  have hx₀_int : x₀ ∈ interior K :=
    const_mem_interior_holderBoxBall β₀ Ω hlam_w_lt1 h1_lt_Lam_w (by simpa using h1_lt_R_w)
  set lam_K : ℝ := Lam_w ^ r_exp
  set Lam_K : ℝ := lam_w ^ r_exp
  have hlamK_pos : 0 < lam_K := Real.rpow_pos_of_pos (hlam_w_pos.trans_le hlam_w_le_Lam_w) r_exp
  have hlamKLamK : lam_K ≤ Lam_K :=
    Real.rpow_le_rpow_of_nonpos hlam_w_pos hlam_w_le_Lam_w hr_neg.le
  set L_pow : ℝ := |r_exp| * max (lam_w ^ (r_exp - 1)) (Lam_w ^ (r_exp - 1))
  have hLpow_nn : 0 ≤ L_pow := mul_nonneg (abs_nonneg _)
    (le_trans (Real.rpow_nonneg hlam_w_pos.le _) (le_max_left _ _))
  set Kf_K : ℝ := L_pow * R_w
  have hKfK_nn : 0 ≤ Kf_K := mul_nonneg hLpow_nn (zero_lt_one.trans h1_lt_R_w).le
  have hωφ : Filter.Tendsto (fun t : ℝ ↦ Mφ * t) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa using ((continuous_id.tendsto (0 : ℝ)).const_mul Mφ).mono_left nhdsWithin_le_nhds
  obtain ⟨C₃_K, hC₃_pos, hSTW_K⟩ := savinTrudingerWang_mongeAmpere_global_c2alpha hΩ3
    hlamK_pos hlamKLamK hβ₀ hβ₀1 hKfK_nn hMφ hωφ
  obtain ⟨_, _, lamU, LamU, _, _, hlamU, hlamULamU, hEll_K⟩ :=
    savinTrudingerWang_mongeAmpere_uniformlyElliptic hΩ3 hlamK_pos hlamKLamK hβ₀ hβ₀1 hKfK_nn hMφ
      hωφ
  obtain ⟨M_a, K_a, _, hKa_nn, hCof_hol⟩ :=
    mongeAmpereCofactor_holderOnWith_of_hessian_bounds (n := n) (β := β₀) C₃_K hC₃_pos.le
  obtain ⟨C_cz_est, hCcz_pos, _, hCZ_inhom_K⟩ := calderonZygmund_uniform_holder_w2p_estimate hn
    hs_gt1 hs_top (Omega := ⟨Ω, hΩ.isOpen⟩) (hΩ.isC11Domain (by norm_num)) hlamU hlamULamU
    hβ₀ hKa_nn
  obtain ⟨C_cz_stab, hCstab_pos, hCZ_stab_K⟩ := calderonZygmund_uniform_holder_w2p_stability hn
    hs_gt1 hs_top (Omega := ⟨Ω, hΩ.isOpen⟩) (hΩ.isC11Domain (by norm_num)) hlamU hlamULamU
    hβ₀ hKa_nn
  obtain ⟨M_G, hMG_nn, hG_est⟩ := hG_bdd hlamK_pos hlamKLamK hC₃_pos
  obtain ⟨ψW, hψW_val, _⟩ := exists_wkp_of_contDiffOn_three hΩ.isOpen hΩ.isBounded hs_top
    hMψ hψ_cd hψ_bdd
  obtain ⟨oneW, honeW_val, honeW_op⟩ := exists_wkp_const hΩ.isOpen hΩ.isBounded hs_top 1
  obtain ⟨T_morrey, hT_morrey_comp, hT_morrey_ae⟩ := exists_wkp_holderEmbeddingL_of_convex hn
    hΩ.isOpen hΩ.isBounded hΩ.convex hs hs_top hβ₀1
  have hTψ_eq : ∀ z (hz : z ∈ frontier Ω), T_morrey ψW ⟨z, frontier_subset_closure hz⟩ = ψ z :=
    fun z hz ↦ holderSpace_apply_eq_of_ae_eq hΩ.isOpen (T_morrey ψW) hψ_c
      (by filter_upwards [hT_morrey_ae ψW, (ae_restrict_iff' hΩ.isOpen.measurableSet).mp hψW_val]
            with x h1 h2 hx; exact (h1 hx).trans (h2 hx))
      z (frontier_subset_closure hz)
  set B_W : ℝ := C_cz_est * (M_G + ‖ψW‖)
  -- Step 1: Auxiliary solvability for each `w ∈ K`
  have hsolve_K : ∀ w : K,
      ∃ (u : EuclideanSpace ℝ (Fin n) → ℝ) (wW : Wkp volume ⟨Ω, hΩ.isOpen⟩ s 2)
        (fLp : Lp ℝ s (volume.restrict Ω)),
        ContinuousOn u (closure Ω) ∧ ContDiffOn ℝ 2 u Ω ∧ ConvexOn ℝ Ω u ∧
        Set.EqOn u φ (frontier Ω) ∧
        (∀ x (hx : x ∈ Ω), mongeAmpereDet u x = (w.1 ⟨x, subset_closure hx⟩) ^ r_exp) ∧
        (∀ x ∈ Ω, lam_K ≤ mongeAmpereDet u x ∧ mongeAmpereDet u x ≤ Lam_K) ∧
        (∀ x ∈ Ω, |u x| ≤ C₃_K ∧ ‖∇ u x‖ ≤ C₃_K ∧ ‖iteratedFDeriv ℝ 2 u x‖ ≤ C₃_K) ∧
        HolderOnWith C₃_K.toNNReal β₀ (iteratedFDeriv ℝ 2 u) Ω ∧
        UniformlyEllipticOn Ω (extendMatrixClosure Ω (mongeAmpereCofactor u)) lamU LamU ∧
        (∀ i j : Fin n, HolderOnWith K_a.toNNReal β₀
          (fun x ↦ extendMatrixClosure Ω (mongeAmpereCofactor u) x i j) (closure Ω)) ∧
        ContinuousOn (extendMatrixClosure Ω (mongeAmpereCofactor u)) Ω ∧
        (∀ x ∈ Ω, extendMatrixClosure Ω (mongeAmpereCofactor u) x = mongeAmpereCofactor u x) ∧
        (fLp : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict Ω] G u ∧
        HasZeroDirichletTrace (wW - ψW) ∧
        strongNonDivergenceOp (extendMatrixClosure Ω (mongeAmpereCofactor u)) 0 0 wW
          =ᵐ[volume.restrict Ω] fLp ∧
        ‖wW‖ ≤ B_W := fun ⟨w, hwK⟩ ↦ by
    let gw : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦
      if hx : x ∈ closure Ω then (w ⟨x, hx⟩) ^ r_exp else 1
    have hgw_bnd : ∀ x ∈ closure Ω, lam_K ≤ gw x ∧ gw x ≤ Lam_K := fun x hx ↦ by
      simp only [gw, hx, ↓reduceDIte]
      have hwx := hwK.1 ⟨x, hx⟩
      exact ⟨Real.rpow_le_rpow_of_nonpos (hlam_w_pos.trans_le hwx.1) hwx.2 hr_neg.le,
        Real.rpow_le_rpow_of_nonpos hlam_w_pos hwx.1 hr_neg.le⟩
    have hgw_hol : HolderOnWith Kf_K.toNNReal β₀ gw (closure Ω) :=
      holderOnWith_rpow_of_mem_holderBoxBall hlam_w_pos (zero_lt_one.trans h1_lt_R_w).le hwK
    obtain ⟨_, u, _, hu_c, hu_cd, hu_conv, hu_fr, hu_det_gw, _, _, _⟩ :=
      mongeAmpere_dirichlet_c2beta_existsUnique hΩ hβ₀ hβ₀1 hMφ hlamK_pos hlamKLamK hKfK_nn
        hφ_c hφ_cd hφ_bdd hgw_bnd hgw_hol
    have hu_det : ∀ x (hx : x ∈ Ω), mongeAmpereDet u x = (w ⟨x, subset_closure hx⟩) ^ r_exp :=
      fun x hx ↦ by rw [hu_det_gw x hx]; simp only [gw, subset_closure hx, ↓reduceDIte]
    have hu_det_bnd : ∀ x ∈ Ω, lam_K ≤ mongeAmpereDet u x ∧ mongeAmpereDet u x ≤ Lam_K :=
      fun x hx ↦ hu_det_gw x hx ▸ hgw_bnd x (subset_closure hx)
    have hu_det_hol : HolderOnWith Kf_K.toNNReal β₀ (mongeAmpereDet u) Ω :=
      HolderOnWith.of_dist_le fun x hx y hy ↦ by
        rw [hu_det_gw x hx, hu_det_gw y hy]
        exact hgw_hol.dist_le (subset_closure hx) (subset_closure hy)
    have hφ_mod3 : ∀ x ∈ Ω, ∀ y ∈ Ω, x ≠ y →
        ‖iteratedFDeriv ℝ 3 φ x - iteratedFDeriv ℝ 3 φ y‖ ≤ Mφ * ‖x - y‖ := fun x hx y hy _ ↦
      hΩ.convex.norm_image_sub_le_of_norm_fderiv_le
        (fun z hz ↦ ((hφ_cd.contDiffAt (hΩ.isOpen.mem_nhds hz)).iteratedFDeriv_right
          (m := 1) (by norm_num)).differentiableAt (by norm_num))
        (fun z hz ↦ by rw [norm_fderiv_iteratedFDeriv]; exact hφ_bdd 4 (by omega) z hz) hy hx
    have hu_stw := hSTW_K hu_c hu_cd hu_conv hu_det_bnd hu_det_hol hφ_c
      (hφ_cd.of_le (by norm_num)) (fun m hm x hx ↦ hφ_bdd m (by omega) x hx) hφ_mod3 hu_fr
    have hu_ell : UniformlyEllipticOn Ω (mongeAmpereCofactor u) lamU LamU :=
      (hEll_K hu_c hu_cd hu_conv hu_det_bnd hu_det_hol hφ_c (hφ_cd.of_le (by norm_num))
        (fun m hm x hx ↦ hφ_bdd m (by omega) x hx) hφ_mod3 hu_fr).2
    have hcof_h := hCof_hol (fun x hx ↦ (hu_stw.1 x hx).2.2) hu_stw.2
    have ha_ext := extendMatrixClosure_holder_and_continuousOn hΩ.isOpen hβ₀ hKa_nn hcof_h.1
      hcof_h.2
    have ha_ext_ell : UniformlyEllipticOn Ω (extendMatrixClosure Ω (mongeAmpereCofactor u))
        lamU LamU :=
      uniformlyEllipticOn_iff.mpr ⟨hlamU, hlamULamU, fun {x} hx ↦
        ⟨fun ξ ↦ by rw [ha_ext.1 x hx]; exact hu_ell.lower_bound hx ξ,
         fun η ξ ↦ by rw [ha_ext.1 x hx]; exact hu_ell.upper_bound hx η ξ⟩⟩
    obtain ⟨_, _, hCZ_ex, _⟩ := calderonZygmund_dirichlet_w2p_inhomogeneous_existsUnique hn
      (mu := volume) hs_gt1 hs_top (Omega := ⟨Ω, hΩ.isOpen⟩) (hΩ.isC11Domain (by norm_num))
      ha_ext.2.2.2 ha_ext_ell (b := 0) (c := 0) (β := 0) (γ := 0)
      aestronglyMeasurable_const (Eventually.of_forall fun _ ↦ by simp)
      aestronglyMeasurable_const (Eventually.of_forall fun _ ↦ by simp)
      (Eventually.of_forall fun _ ↦ le_rfl)
    have hGu := hG_est hu_c hu_cd hu_conv hu_fr hu_det_bnd hu_stw.1
    let fLp : Lp ℝ s (volume.restrict Ω) := hGu.1.toLp (G u)
    obtain ⟨wW, ⟨hwW_tr, hwW_pde⟩, _⟩ := hCZ_ex fLp ψW
    have hnorm_Gu : ‖fLp‖ ≤ M_G := by rw [Lp.norm_toLp]; exact hGu.2
    have hwW_norm : ‖wW‖ ≤ B_W :=
      (hCZ_inhom_K _ ha_ext_ell ha_ext.2.2.1 wW ψW fLp hwW_tr hwW_pde).trans
        (mul_le_mul_of_nonneg_left (add_le_add hnorm_Gu le_rfl) hCcz_pos.le)
    exact ⟨u, wW, fLp, hu_c, hu_cd, hu_conv, hu_fr, hu_det, hu_det_bnd, hu_stw.1, hu_stw.2,
      ha_ext_ell, ha_ext.2.2.1, ha_ext.2.2.2.mono subset_closure, ha_ext.1,
      hGu.1.coeFn_toLp, hwW_tr, hwW_pde, hwW_norm⟩
  choose u_of wW_of fLp_of hu_c hu_cd hu_conv hu_fr hu_det hu_det_bnd hu_c2_bdd hu_d2_hol
    ha_ell ha_hol ha_cont ha_eq_cof hfLp_ae hwW_tr hwW_pde hwW_norm using hsolve_K
  let T : HolderSpace β₀ (closure Ω) ℝ → HolderSpace β₀ (closure Ω) ℝ := fun w ↦
    if hw : w ∈ K then T_morrey (wW_of ⟨w, hw⟩) else 0
  have hT_eq : ∀ (w : HolderSpace β₀ (closure Ω) ℝ) (hw : w ∈ K),
      T w = T_morrey (wW_of ⟨w, hw⟩) := fun w hw ↦ by simp only [T, hw, ↓reduceDIte]
  -- Step 2: `IsCompact (closure (T '' K))`
  have hT_comp : IsCompact (closure (T '' K)) := by
    have hsub : T '' K ⊆ T_morrey '' closedBall 0 B_W := by
      rintro _ ⟨w, hwK, rfl⟩
      rw [hT_eq w hwK]
      exact ⟨wW_of ⟨w, hwK⟩, mem_closedBall_zero_iff.mpr (hwW_norm ⟨w, hwK⟩), rfl⟩
    exact (hT_morrey_comp.isCompact_closure_image_of_bounded
      isBounded_closedBall).of_isClosed_subset isClosed_closure (closure_mono hsub)
  -- Step 3: `ContinuousOn T K`
  have hT_cont : ContinuousOn T K := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine SeqContinuous.continuous fun wk wlim hwk_tend ↦ ?_
    let gk : ℕ → EuclideanSpace ℝ (Fin n) → ℝ := fun k x ↦
      if hx : x ∈ closure Ω then ((wk k).1 ⟨x, hx⟩) ^ r_exp else 1
    let glim : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦
      if hx : x ∈ closure Ω then (wlim.1 ⟨x, hx⟩) ^ r_exp else 1
    have hgk_bnd : ∀ k, ∀ x ∈ Ω, lam_K ≤ gk k x ∧ gk k x ≤ Lam_K := fun k x hx ↦ by
      simp only [gk, subset_closure hx, ↓reduceDIte]
      have hwx := (wk k).2.1 ⟨x, subset_closure hx⟩
      exact ⟨Real.rpow_le_rpow_of_nonpos (hlam_w_pos.trans_le hwx.1) hwx.2 hr_neg.le,
        Real.rpow_le_rpow_of_nonpos hlam_w_pos hwx.1 hr_neg.le⟩
    have hgk_hol : ∀ k, HolderOnWith Kf_K.toNNReal β₀ (gk k) Ω := fun k ↦
      (holderOnWith_rpow_of_mem_holderBoxBall hlam_w_pos (zero_lt_one.trans h1_lt_R_w).le
        (wk k).2).mono subset_closure
    have hg_tend : TendstoUniformlyOn gk glim atTop Ω :=
      tendstoUniformlyOn_rpow_of_tendsto_holderBoxBall hlam_w_pos hwk_tend
    have hφ_mod3 : ∀ x ∈ Ω, ∀ y ∈ Ω, x ≠ y →
        ‖iteratedFDeriv ℝ 3 φ x - iteratedFDeriv ℝ 3 φ y‖ ≤ Mφ * ‖x - y‖ := fun x hx y hy _ ↦
      hΩ.convex.norm_image_sub_le_of_norm_fderiv_le
        (fun z hz ↦ ((hφ_cd.contDiffAt (hΩ.isOpen.mem_nhds hz)).iteratedFDeriv_right
          (m := 1) (by norm_num)).differentiableAt (by norm_num))
        (fun z hz ↦ by rw [norm_fderiv_iteratedFDeriv]; exact hφ_bdd 4 (by omega) z hz) hy hx
    have hu_conv_c2 := mongeAmpere_dirichlet_c2beta_continuous_dependence hΩ3 hβ₀ hβ₀1 gk
      (fun k ↦ u_of (wk k)) hMφ hlamK_pos hlamKLamK hKfK_nn hφ_c (hφ_cd.of_le (by norm_num))
      (fun m hm x hx ↦ hφ_bdd m (by omega) x hx) hωφ hφ_mod3 hgk_bnd hgk_hol hg_tend
      (fun k ↦ hu_c (wk k)) (fun k ↦ hu_cd (wk k)) (fun k ↦ hu_conv (wk k))
      (fun k ↦ hu_fr (wk k))
      (fun k x hx ↦ by simp only [gk, subset_closure hx, ↓reduceDIte]; exact hu_det (wk k) x hx)
      (hu_c wlim) (hu_cd wlim) (hu_conv wlim) (hu_fr wlim)
      (fun x hx ↦ by simp only [glim, subset_closure hx, ↓reduceDIte]; exact hu_det wlim x hx)
    have hG_lim := hG_cont hlamK_pos hlamKLamK hC₃_pos (fun k ↦ u_of (wk k)) (u_of wlim)
      (fun k ↦ ⟨hu_c (wk k), hu_cd (wk k), hu_conv (wk k), hu_fr (wk k), hu_det_bnd (wk k),
        hu_c2_bdd (wk k)⟩)
      (hu_c wlim) (hu_cd wlim) (hu_conv wlim) (hu_fr wlim) (hu_det_bnd wlim) (hu_c2_bdd wlim)
      hu_conv_c2.1 hu_conv_c2.2.1 hu_conv_c2.2.2
    have hcof_lim := tendsto_cofactor_of_tendstoUniformlyOn_d2
      (fun k x hx ↦ (hu_c2_bdd (wk k) x hx).2.2) (fun x hx ↦ (hu_c2_bdd wlim x hx).2.2)
      hu_conv_c2.2.2
    have hwW_lim : Tendsto (fun k ↦ wW_of (wk k)) atTop (𝓝 (wW_of wlim)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero, Metric.tendsto_atTop]
      intro ε hε
      set A_coeff : ℝ := C_cz_stab * ((n : ℝ) ^ 2 * ‖wW_of wlim‖ + 1)
      have hA_pos : 0 < A_coeff := by positivity
      set δ₁ : ℝ := ε / (2 * C_cz_stab)
      set δ₂ : ℝ := ε / (2 * A_coeff)
      have hδ₂_pos : 0 < δ₂ := div_pos hε (by positivity)
      obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hG_lim) δ₁ (div_pos hε (by positivity))
      obtain ⟨N₂, hN₂⟩ := hcof_lim δ₂ hδ₂_pos
      refine ⟨max N₁ N₂, fun k hk ↦ ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
      have htr_diff : HasZeroDirichletTrace (wW_of (wk k) - wW_of wlim) := by
        have hsub : wW_of (wk k) - wW_of wlim = (wW_of (wk k) - ψW) - (wW_of wlim - ψW) := by abel
        rw [hsub]
        exact (hwW_tr (wk k)).sub (hwW_tr wlim)
      have hstab := hCZ_stab_K
        (extendMatrixClosure Ω (mongeAmpereCofactor (u_of (wk k))))
        (extendMatrixClosure Ω (mongeAmpereCofactor (u_of wlim)))
        hδ₂_pos.le (ha_ell (wk k)) (ha_hol (wk k)) (ha_cont wlim)
        (fun x hx i j ↦ by
          rw [ha_eq_cof (wk k) x hx, ha_eq_cof wlim x hx]
          exact hN₂ k ((le_max_right N₁ N₂).trans hk) x hx i j)
        (wW_of (wk k)) (wW_of wlim) (fLp_of (wk k)) (fLp_of wlim) htr_diff
        (hwW_pde (wk k)) (hwW_pde wlim)
      have hf_norm_lt : ‖fLp_of (wk k) - fLp_of wlim‖ < δ₁ := by
        have hae_sub : ((fLp_of (wk k) - fLp_of wlim : Lp ℝ s (volume.restrict Ω)) :
            EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict Ω]
            fun x ↦ G (u_of (wk k)) x - G (u_of wlim) x := by
          filter_upwards [Lp.coeFn_sub (fLp_of (wk k)) (fLp_of wlim), hfLp_ae (wk k),
            hfLp_ae wlim] with x h1 h2 h3
          rw [h1, Pi.sub_apply, h2, h3]
        have hnorm_eq : ‖fLp_of (wk k) - fLp_of wlim‖ =
            (eLpNorm (fun x ↦ G (u_of (wk k)) x - G (u_of wlim) x) s
              (volume.restrict Ω)).toReal := by
          rw [Lp.norm_def, eLpNorm_congr_ae hae_sub]
        rw [hnorm_eq]
        have hlt := hN₁ k ((le_max_left N₁ N₂).trans hk)
        simpa [Real.dist_eq, abs_of_nonneg ENNReal.toReal_nonneg] using hlt
      have hterm2 : C_cz_stab * ((n : ℝ) ^ 2 * δ₂ * ‖wW_of wlim‖) ≤ ε / 2 := by
        have hle : C_cz_stab * ((n : ℝ) ^ 2 * ‖wW_of wlim‖) ≤ A_coeff := by
          have : 0 ≤ C_cz_stab := hCstab_pos.le
          have h1 : (n : ℝ) ^ 2 * ‖wW_of wlim‖ ≤ (n : ℝ) ^ 2 * ‖wW_of wlim‖ + 1 :=
            le_add_of_nonneg_right zero_le_one
          exact mul_le_mul_of_nonneg_left h1 this
        calc C_cz_stab * ((n : ℝ) ^ 2 * δ₂ * ‖wW_of wlim‖)
            = (C_cz_stab * ((n : ℝ) ^ 2 * ‖wW_of wlim‖)) * (ε / (2 * A_coeff)) := by
                dsimp only [δ₂]; ring
          _ ≤ A_coeff * (ε / (2 * A_coeff)) := mul_le_mul_of_nonneg_right hle hδ₂_pos.le
          _ = ε / 2 := by field_simp [hA_pos.ne']
      have hterm1 : C_cz_stab * ‖fLp_of (wk k) - fLp_of wlim‖ < ε / 2 := by
        calc C_cz_stab * ‖fLp_of (wk k) - fLp_of wlim‖
            < C_cz_stab * (ε / (2 * C_cz_stab)) := mul_lt_mul_of_pos_left hf_norm_lt hCstab_pos
          _ = ε / 2 := by field_simp [hCstab_pos.ne']
      calc ‖wW_of (wk k) - wW_of wlim‖
          ≤ C_cz_stab * (‖fLp_of (wk k) - fLp_of wlim‖ + (n : ℝ) ^ 2 * δ₂ * ‖wW_of wlim‖) := hstab
        _ = C_cz_stab * ‖fLp_of (wk k) - fLp_of wlim‖ +
              C_cz_stab * ((n : ℝ) ^ 2 * δ₂ * ‖wW_of wlim‖) := mul_add _ _ _
        _ < ε / 2 + ε / 2 := add_lt_add_of_lt_of_le hterm1 hterm2
        _ = ε := add_halves ε
    have hTm := (T_morrey.continuous.tendsto (wW_of wlim)).comp hwW_lim
    refine hTm.congr' (Eventually.of_forall fun k ↦ ?_) |>.trans ?_
    · simp only [Set.domRestrict_apply, Function.comp_apply, hT_eq (wk k).1 (wk k).2]
    · rw [Set.domRestrict_apply, hT_eq wlim.1 wlim.2]
  -- Step 4: Homotopy interior check for `t ∈ (0, 1]`
  have h_homotopy_est : ∀ (w : HolderSpace β₀ (closure Ω) ℝ) (hwK : w ∈ K) {t : ℝ},
      t ∈ Ioc (0 : ℝ) 1 → w = (1 - t) • x₀ + t • T w →
      (∀ x ∈ closure Ω, c_w ≤ (if hx : x ∈ closure Ω then w ⟨x, hx⟩ else 0) ∧
        (if hx : x ∈ closure Ω then w ⟨x, hx⟩ else 0) ≤ M_w) ∧
      HolderOnWith K_w.toNNReal β₀ (fun x ↦ if hx : x ∈ closure Ω then w ⟨x, hx⟩ else 0)
        (closure Ω) := fun w hwK {t} ht hw_eq ↦ by
    let u := u_of ⟨w, hwK⟩
    let w_fn : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ if hx : x ∈ closure Ω then w ⟨x, hx⟩ else 0
    let wW_t : Wkp volume ⟨Ω, hΩ.isOpen⟩ s 2 := (1 - t) • oneW + t • wW_of ⟨w, hwK⟩
    have hw_fn_cont : ContinuousOn w_fn (closure Ω) := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hfun : (closure Ω).domRestrict w_fn = (w : closure Ω → ℝ) := by
        funext x; simp only [Set.domRestrict_apply, w_fn, x.2, ↓reduceDIte]
      rw [hfun]; exact w.continuous
    have hu_det_lb : ∃ c_det > 0, ∀ x ∈ Ω, c_det ≤ mongeAmpereDet u x :=
      ⟨lam_K, hlamK_pos, fun x hx ↦ (hu_det_bnd ⟨w, hwK⟩ x hx).1⟩
    have hw_fn_eq : ∀ x ∈ Ω, w_fn x = (mongeAmpereDet u x) ^ (θ - 1) := fun x hx ↦ by
      simp only [w_fn, subset_closure hx, ↓reduceDIte]
      rw [hu_det ⟨w, hwK⟩ x hx,
        ← Real.rpow_mul (hlam_w_pos.trans_le (hwK.1 ⟨x, subset_closure hx⟩).1).le,
        one_div_mul_cancel hθ1_neg.ne, Real.rpow_one]
    have hTw_fr : ∀ z (hz : z ∈ frontier Ω),
        T w ⟨z, frontier_subset_closure hz⟩ = ψ z := fun z hz ↦ by
      rw [hT_eq w hwK]
      have h0 := wkp_holderEmbeddingL_eq_zero_frontier_of_hasZeroDirichletTrace hn hΩ.isOpen
        hΩ.isBounded hΩ.convex hs hs_top T_morrey hT_morrey_ae (hwW_tr ⟨w, hwK⟩) z hz
      rw [map_sub, HolderSpace.sub_apply, sub_eq_zero] at h0
      exact h0.trans (hTψ_eq z hz)
    have hw_fn_fr : ∀ z ∈ frontier Ω, w_fn z = (1 - t) + t * ψ z := fun z hz ↦ by
      have hz_cl := frontier_subset_closure hz
      simp only [w_fn, hz_cl, ↓reduceDIte]
      have h1 := congrArg (fun h : HolderSpace β₀ (closure Ω) ℝ ↦ h ⟨z, hz_cl⟩) hw_eq
      simpa only [HolderSpace.add_apply, HolderSpace.smul_apply, HolderSpace.const_apply, x₀,
        smul_eq_mul, mul_one, hTw_fr z hz] using h1
    have hwW_t_val : (Wkp.value 2 wW_t : EuclideanSpace ℝ (Fin n) → ℝ)
        =ᵐ[volume.restrict Ω] w_fn := by
      have hv_lin : Wkp.value 2 wW_t =
          (1 - t) • Wkp.value 2 oneW + t • Wkp.value 2 (wW_of ⟨w, hwK⟩) :=
        wkp_value_linear_comb t oneW (wW_of ⟨w, hwK⟩)
      have htm_res : ∀ᵐ x ∂volume.restrict Ω,
          ∀ hx : x ∈ Ω, T_morrey (wW_of ⟨w, hwK⟩) ⟨x, subset_closure hx⟩ =
            Wkp.value 2 (wW_of ⟨w, hwK⟩) x :=
        ae_restrict_of_ae (hT_morrey_ae (wW_of ⟨w, hwK⟩))
      filter_upwards [hv_lin ▸ Lp.coeFn_add ((1 - t) • Wkp.value 2 oneW)
          (t • Wkp.value 2 (wW_of ⟨w, hwK⟩)),
        Lp.coeFn_smul (1 - t) (Wkp.value 2 oneW),
        Lp.coeFn_smul t (Wkp.value 2 (wW_of ⟨w, hwK⟩)),
        honeW_val, htm_res,
        ae_restrict_mem hΩ.isOpen.measurableSet] with x hadd hsm1 hsm2 hone htm hxΩ
      rw [hadd, Pi.add_apply, hsm1, hsm2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
        hone, mul_one, ← htm hxΩ]
      have h1 := congrArg (fun h : HolderSpace β₀ (closure Ω) ℝ ↦ h ⟨x, subset_closure hxΩ⟩) hw_eq
      simp only [HolderSpace.add_apply, HolderSpace.smul_apply, HolderSpace.const_apply, x₀,
        smul_eq_mul, mul_one, hT_eq w hwK] at h1
      simp only [w_fn, subset_closure hxΩ, ↓reduceDIte, h1]
    have hwW_t_pde : strongNonDivergenceOp (mongeAmpereCofactor u) 0 0 wW_t
        =ᵐ[volume.restrict Ω] (fun x ↦ t * G u x) := by
      filter_upwards [strongNonDivergenceOp_add_zero_ae (mongeAmpereCofactor u)
          ((1 - t) • oneW) (t • wW_of ⟨w, hwK⟩),
        strongNonDivergenceOp_smul_zero_ae (mongeAmpereCofactor u) (1 - t) oneW,
        strongNonDivergenceOp_smul_zero_ae (mongeAmpereCofactor u) t (wW_of ⟨w, hwK⟩),
        honeW_op (mongeAmpereCofactor u), hwW_pde ⟨w, hwK⟩, hfLp_ae ⟨w, hwK⟩,
        ae_restrict_mem hΩ.isOpen.measurableSet] with x hadd hsm1 hsm2 hone hpde hf hxΩ
      have ha_eq : strongNonDivergenceOp (mongeAmpereCofactor u) 0 0 (wW_of ⟨w, hwK⟩) x =
          strongNonDivergenceOp (extendMatrixClosure Ω (mongeAmpereCofactor u)) 0 0
            (wW_of ⟨w, hwK⟩) x := by
        simp only [strongNonDivergenceOp_apply, u, ha_eq_cof ⟨w, hwK⟩ x hxΩ]
      change strongNonDivergenceOp (mongeAmpereCofactor u) 0 0
        ((1 - t) • oneW + t • wW_of ⟨w, hwK⟩) x = t * G u x
      rw [hadd, hsm1, hsm2, hone, Pi.zero_apply, mul_zero, zero_add, ha_eq, hpde, hf]
    have hu_w4 : ∃ uW : Wkp volume ⟨Ω, hΩ.isOpen⟩ s 4,
        (Wkp.value 4 uW : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict Ω] u := by
      obtain ⟨_, _, hChain_t⟩ := exists_wkp_rpow_of_bounds hn hΩ.isOpen hΩ.isBounded hΩ.convex
        hs hs_top hlam_w_pos (M_w := Lam_w) r_exp
      obtain ⟨gW_t, hgW_t_val, _⟩ := hChain_t wW_t hw_fn_cont
        (fun x hx ↦ by
          simp only [w_fn, subset_closure hx, ↓reduceDIte]
          exact hwK.1 ⟨x, subset_closure hx⟩)
        hwW_t_val
      have hgW_t_det : (Wkp.value 2 gW_t : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict Ω]
          mongeAmpereDet u := by
        filter_upwards [hgW_t_val, ae_restrict_mem hΩ.isOpen.measurableSet] with x hx hxΩ
        rw [hx]; simp only [w_fn, u, subset_closure hxΩ, ↓reduceDIte, hu_det ⟨w, hwK⟩ x hxΩ]
      obtain ⟨_, _, hW4s_t⟩ := mongeAmpere_global_w4p_regularity hΩ hs hs_top hlamK_pos hlamKLamK
        (norm_nonneg gW_t) hMφ
      obtain ⟨_, _, uW_t, huW_t_val, _⟩ := hW4s_t gW_t (hu_c ⟨w, hwK⟩) (hu_cd ⟨w, hwK⟩)
        (hu_conv ⟨w, hwK⟩) (hu_det_bnd ⟨w, hwK⟩) hgW_t_det le_rfl hφ_c hφ_cd hφ_bdd
        (hu_fr ⟨w, hwK⟩)
      exact ⟨uW_t, huW_t_val⟩
    exact h_apriori ht wW_t (hu_c ⟨w, hwK⟩) (hu_cd ⟨w, hwK⟩) (hu_conv ⟨w, hwK⟩) (hu_fr ⟨w, hwK⟩)
      hu_det_lb hu_w4 hw_fn_cont hw_fn_eq hw_fn_fr hwW_t_val hwW_t_pde
  -- Apply Minkowski-gauge Leray–Schauder theorem (`leraySchauderFixedPoint_of_mem_interior`)
  obtain ⟨w_fix, hw_fix_K, hfix⟩ := TauCeti.leraySchauderFixedPoint_of_mem_interior
    hK_closed hK_conv hx₀_int hT_cont hT_comp fun w hwK t ht hw_eq ↦
      have hest := h_homotopy_est w hwK ⟨ht.1, ht.2.le⟩ hw_eq
      mem_interior_holderBoxBall_of_apriori hcw hcwMw hKw hlam_w_lt_cw hMw_lt_Lam_w
        (le_max_right _ _) hest.1 hest.2
  -- Step 5: Extract the fixed point at `t = 1` and upgrade `u` to `C³(Ω) ∩ W^{4,s}(Ω)`
  have hw_eq1 : w_fix = (1 - (1 : ℝ)) • x₀ + (1 : ℝ) • T w_fix := by
    rw [sub_self, zero_smul, zero_add, one_smul]; exact hfix.eq.symm
  have hest1 := h_homotopy_est w_fix hw_fix_K ⟨zero_lt_one, le_rfl⟩ hw_eq1
  let u := u_of ⟨w_fix, hw_fix_K⟩
  let wW := wW_of ⟨w_fix, hw_fix_K⟩
  let w : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦
    if hx : x ∈ closure Ω then w_fix ⟨x, hx⟩ else 0
  have hw_c : ContinuousOn w (closure Ω) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hfun : (closure Ω).domRestrict w = (w_fix : closure Ω → ℝ) := by
      funext x; simp only [Set.domRestrict_apply, w, x.2, ↓reduceDIte]
    rw [hfun]; exact w_fix.continuous
  have hw_eq_det : ∀ x ∈ Ω, w x = (mongeAmpereDet u x) ^ (θ - 1) := fun x hx ↦ by
    simp only [w, subset_closure hx, ↓reduceDIte]
    rw [hu_det ⟨w_fix, hw_fix_K⟩ x hx,
      ← Real.rpow_mul (hlam_w_pos.trans_le (hw_fix_K.1 ⟨x, subset_closure hx⟩).1).le,
      one_div_mul_cancel hθ1_neg.ne, Real.rpow_one]
  have hw_fr : Set.EqOn w ψ (frontier Ω) := fun z hz ↦ by
    have hz_cl := frontier_subset_closure hz
    simp only [w, hz_cl, ↓reduceDIte]
    have h1 : w_fix ⟨z, hz_cl⟩ = T w_fix ⟨z, hz_cl⟩ := congrArg (· ⟨z, hz_cl⟩) hfix.eq.symm
    rw [h1, hT_eq w_fix hw_fix_K]
    have h0 := wkp_holderEmbeddingL_eq_zero_frontier_of_hasZeroDirichletTrace hn hΩ.isOpen
      hΩ.isBounded hΩ.convex hs hs_top T_morrey hT_morrey_ae (hwW_tr ⟨w_fix, hw_fix_K⟩) z hz
    rw [map_sub, HolderSpace.sub_apply, sub_eq_zero] at h0
    exact h0.trans (hTψ_eq z hz)
  have hwW_val : (Wkp.value 2 wW : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict Ω] w := by
    refine (ae_restrict_iff' hΩ.isOpen.measurableSet).mpr ?_
    filter_upwards [hT_morrey_ae wW] with x hx hxΩ
    have h1 : w_fix ⟨x, subset_closure hxΩ⟩ = T_morrey wW ⟨x, subset_closure hxΩ⟩ := by
      have h := congrArg (· ⟨x, subset_closure hxΩ⟩) hfix.eq.symm
      rwa [hT_eq w_fix hw_fix_K] at h
    simp only [w, subset_closure hxΩ, ↓reduceDIte, h1, hx hxΩ]
  have hwW_pde_u : strongNonDivergenceOp (mongeAmpereCofactor u) 0 0 wW
      =ᵐ[volume.restrict Ω] G u := by
    filter_upwards [ae_restrict_mem hΩ.isOpen.measurableSet, hwW_pde ⟨w_fix, hw_fix_K⟩,
      hfLp_ae ⟨w_fix, hw_fix_K⟩] with x hxΩ hpde hf
    have ha_eq : strongNonDivergenceOp (mongeAmpereCofactor u) 0 0 wW x =
        strongNonDivergenceOp (extendMatrixClosure Ω (mongeAmpereCofactor u)) 0 0 wW x := by
      simp only [strongNonDivergenceOp_apply, u, ha_eq_cof ⟨w_fix, hw_fix_K⟩ x hxΩ]
    rw [ha_eq, hpde, hf]
  obtain ⟨_, _, hChain⟩ := exists_wkp_rpow_of_bounds hn hΩ.isOpen hΩ.isBounded hΩ.convex
    hs hs_top hcw (M_w := M_w) r_exp
  obtain ⟨gW, hgW_val, _⟩ := hChain wW hw_c (fun x hx ↦ hest1.1 x (subset_closure hx)) hwW_val
  have hgW_det : (Wkp.value 2 gW : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict Ω]
      mongeAmpereDet u := by
    filter_upwards [hgW_val, ae_restrict_mem hΩ.isOpen.measurableSet] with x hx hxΩ
    rw [hx]; simp only [w, u, subset_closure hxΩ, ↓reduceDIte, hu_det ⟨w_fix, hw_fix_K⟩ x hxΩ]
  obtain ⟨_, _, hW4s⟩ := mongeAmpere_global_w4p_regularity hΩ hs hs_top hlamK_pos hlamKLamK
    (norm_nonneg gW) hMφ
  obtain ⟨hu_cd3, _, uW, huW_val, _⟩ := hW4s gW (hu_c ⟨w_fix, hw_fix_K⟩)
    (hu_cd ⟨w_fix, hw_fix_K⟩) (hu_conv ⟨w_fix, hw_fix_K⟩) (hu_det_bnd ⟨w_fix, hw_fix_K⟩) hgW_det
    le_rfl hφ_c hφ_cd hφ_bdd (hu_fr ⟨w_fix, hw_fix_K⟩)
  exact ⟨u, w, uW, wW, hu_c ⟨w_fix, hw_fix_K⟩, hu_cd3, hu_conv ⟨w_fix, hw_fix_K⟩,
    hu_fr ⟨w_fix, hw_fix_K⟩,
    fun x hx ↦ hlamK_pos.trans_le (hu_det_bnd ⟨w_fix, hw_fix_K⟩ x hx).1,
    hw_c, hest1.1, hest1.2, hw_eq_det, hw_fr, huW_val, hwW_val, hwW_pde_u⟩

@[megatheorem_corollary]
private theorem powerAbreu_sbvp_exists_forall_w4q_aux
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsUniformlyConvexDomainOfClass 5 Ω)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1 / (n : ℝ))
    {φ ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    {Mφ Mψ cψ M_u M_f M_plus A : ℝ}
    (hMφ : 0 ≤ Mφ) (hMψ : 0 ≤ Mψ) (hcψ : 0 < cψ)
    (hMf : 0 ≤ M_f) (hMplus : 0 ≤ M_plus) (hA : 0 ≤ A)
    (hA_case : A = 0 ∨ n = 2)
    (hφ_c : ContinuousOn φ (closure Ω)) (hφ_cd : ContDiffOn ℝ 5 φ Ω)
    (hφ_bdd : ∀ m ≤ 5, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ m φ x‖ ≤ Mφ)
    (hψ_c : ContinuousOn ψ (closure Ω)) (hψ_cd : ContDiffOn ℝ 3 ψ Ω)
    (hψ_bdd : ∀ m ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ m ψ x‖ ≤ Mψ)
    (hψ_pos : ∀ z ∈ frontier Ω, cψ ≤ ψ z)
    (G : (EuclideanSpace ℝ (Fin n) → ℝ) → (EuclideanSpace ℝ (Fin n) → ℝ))
    (hG_linfty : ∀ {C₃ : ℝ}, 0 < C₃ →
      ∃ M_G : ℝ, 0 ≤ M_G ∧ ∀ {u : EuclideanSpace ℝ (Fin n) → ℝ},
        ContinuousOn u (closure Ω) → ContDiffOn ℝ 2 u Ω → ConvexOn ℝ Ω u →
        Set.EqOn u φ (frontier Ω) →
        (∀ x ∈ Ω, |u x| ≤ C₃ ∧ ‖∇ u x‖ ≤ C₃ ∧ ‖iteratedFDeriv ℝ 2 u x‖ ≤ C₃) →
        AEStronglyMeasurable (G u) (volume.restrict Ω) ∧
          ∀ᵐ x ∂volume.restrict Ω, |G u x| ≤ M_G)
    (hG_cont : ∀ {lam Lam C₃ : ℝ}, 0 < lam → lam ≤ Lam → 0 < C₃ →
      ∀ (uk : ℕ → EuclideanSpace ℝ (Fin n) → ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ),
        (∀ k, ContinuousOn (uk k) (closure Ω) ∧ ContDiffOn ℝ 2 (uk k) Ω ∧ ConvexOn ℝ Ω (uk k) ∧
          Set.EqOn (uk k) φ (frontier Ω) ∧
          (∀ x ∈ Ω, lam ≤ mongeAmpereDet (uk k) x ∧ mongeAmpereDet (uk k) x ≤ Lam) ∧
          (∀ x ∈ Ω, |uk k x| ≤ C₃ ∧ ‖∇ (uk k) x‖ ≤ C₃ ∧ ‖iteratedFDeriv ℝ 2 (uk k) x‖ ≤ C₃)) →
        ContinuousOn u (closure Ω) → ContDiffOn ℝ 2 u Ω → ConvexOn ℝ Ω u →
        Set.EqOn u φ (frontier Ω) →
        (∀ x ∈ Ω, lam ≤ mongeAmpereDet u x ∧ mongeAmpereDet u x ≤ Lam) →
        (∀ x ∈ Ω, |u x| ≤ C₃ ∧ ‖∇ u x‖ ≤ C₃ ∧ ‖iteratedFDeriv ℝ 2 u x‖ ≤ C₃) →
        TendstoUniformlyOn uk u atTop (closure Ω) →
        TendstoUniformlyOn (fun k ↦ fderiv ℝ (uk k)) (fderiv ℝ u) atTop Ω →
        TendstoUniformlyOn (fun k ↦ fderiv ℝ (fderiv ℝ (uk k))) (fderiv ℝ (fderiv ℝ u)) atTop Ω →
        Tendsto (fun k ↦
          (eLpNorm (fun x ↦ G (uk k) x - G u x) ((n : ℝ≥0∞) + 1) (volume.restrict Ω)).toReal)
          atTop (𝓝 0))
    (hG_struct : ∀ {u : EuclideanSpace ℝ (Fin n) → ℝ},
      ContinuousOn u (closure Ω) → ContDiffOn ℝ 2 u Ω → ConvexOn ℝ Ω u →
      Set.EqOn u φ (frontier Ω) → (∀ x ∈ Ω, |u x| ≤ M_u) →
      ∀ᵐ x ∂volume.restrict Ω, -M_f - A * Δ u x ≤ G u x ∧ G u x ≤ M_plus)
    (h_linfty_apriori : ∀ {t : ℝ}, t ∈ Ioc (0 : ℝ) 1 →
      ∀ {u w : EuclideanSpace ℝ (Fin n) → ℝ} [Fact (1 ≤ (n : ℝ≥0∞) + 1)]
        (wW : Wkp volume ⟨Ω, hΩ.isOpen⟩ ((n : ℝ≥0∞) + 1) 2),
        ContinuousOn u (closure Ω) → ContDiffOn ℝ 2 u Ω → ConvexOn ℝ Ω u →
        Set.EqOn u φ (frontier Ω) →
        (∃ c_det > 0, ∀ x ∈ Ω, c_det ≤ mongeAmpereDet u x) →
        (∃ uW : Wkp volume ⟨Ω, hΩ.isOpen⟩ ((n : ℝ≥0∞) + 1) 4,
          (Wkp.value 4 uW : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict Ω] u) →
        ContinuousOn w (closure Ω) →
        (∀ x ∈ Ω, w x = (mongeAmpereDet u x) ^ (θ - 1)) →
        (∀ z ∈ frontier Ω, w z = (1 - t) + t * ψ z) →
        (Wkp.value 2 wW : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict Ω] w →
        strongNonDivergenceOp (mongeAmpereCofactor u) 0 0 wW =ᵐ[volume.restrict Ω]
          (fun x ↦ t * G u x) →
        ∀ x ∈ Ω, |u x| ≤ M_u) :
    ∃ (u w : EuclideanSpace ℝ (Fin n) → ℝ) (c_det : ℝ),
      0 < c_det ∧
      ContinuousOn u (closure Ω) ∧ ContDiffOn ℝ 3 u Ω ∧ ConvexOn ℝ Ω u ∧
      Set.EqOn u φ (frontier Ω) ∧
      (∀ x ∈ Ω, c_det ≤ mongeAmpereDet u x) ∧
      ContinuousOn w (closure Ω) ∧
      (∀ x ∈ Ω, w x = (mongeAmpereDet u x) ^ (θ - 1)) ∧
      Set.EqOn w ψ (frontier Ω) ∧
      ∀ (q : ℝ≥0∞) [Fact (1 ≤ q)], (n : ℝ≥0∞) < q → q ≠ ⊤ →
        (∃ uW : Wkp volume ⟨Ω, hΩ.isOpen⟩ q 4,
          (Wkp.value 4 uW : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict Ω] u) ∧
        (∃ wW : Wkp volume ⟨Ω, hΩ.isOpen⟩ q 2,
          (Wkp.value 2 wW : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict Ω] w ∧
          strongNonDivergenceOp (mongeAmpereCofactor u) 0 0 wW =ᵐ[volume.restrict Ω] G u) := by
  have hn : 0 < n := hΩ.dim_pos
  have : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hΩ.isBounded.measure_lt_top⟩
  set s₀ : ℝ≥0∞ := (n : ℝ≥0∞) + 1
  have hs₀_ge1 : (1 : ℝ≥0∞) ≤ s₀ := le_add_self
  have : Fact (1 ≤ s₀) := ⟨hs₀_ge1⟩
  have hs₀_gt_n : (n : ℝ≥0∞) < s₀ := ENNReal.lt_add_right (ENNReal.natCast_ne_top n) one_ne_zero
  have hs₀_top : s₀ ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top n, ENNReal.one_ne_top⟩
  have hs₀_pos : 0 < s₀.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hs₀_ge1).ne' hs₀_top
  -- Homotopy boundary data `(1 - t) + t * ψ` is uniformly bounded in `C³` by `Mψ' := Mψ + 1`
  -- and bounded below on `frontier Ω` by `cψ' := min 1 cψ > 0`
  set Mψ' : ℝ := Mψ + 1
  set cψ' : ℝ := min 1 cψ
  have hMψ'_nn : 0 ≤ Mψ' := by positivity
  have hcψ'_pos : 0 < cψ' := lt_min zero_lt_one hcψ
  obtain ⟨β₀, c_w, M_w, lam, Lam, K_w, C₂, _, _, hβ₀, hβ₀1, hcw, hcwMw, hlam, _, hKw_pos,
    hC₂_pos, _, _, hBoot⟩ :=
    powerAbreu_apriori_bootstrap_c2beta_and_w4s hΩ hθ0 hθ1 hs₀_gt_n hs₀_top
      (M_u := M_u) (M_plus := M_plus) hMφ hMψ'_nn hcψ'_pos hMf hA hA_case
  have hG_bdd_s₀ : ∀ {lam' Lam' C₃ : ℝ}, 0 < lam' → lam' ≤ Lam' → 0 < C₃ →
      ∃ M_G : ℝ, 0 ≤ M_G ∧ ∀ {u : EuclideanSpace ℝ (Fin n) → ℝ},
        ContinuousOn u (closure Ω) → ContDiffOn ℝ 2 u Ω → ConvexOn ℝ Ω u →
        Set.EqOn u φ (frontier Ω) →
        (∀ x ∈ Ω, lam' ≤ mongeAmpereDet u x ∧ mongeAmpereDet u x ≤ Lam') →
        (∀ x ∈ Ω, |u x| ≤ C₃ ∧ ‖∇ u x‖ ≤ C₃ ∧ ‖iteratedFDeriv ℝ 2 u x‖ ≤ C₃) →
        MemLp (G u) s₀ (volume.restrict Ω) ∧
          (eLpNorm (G u) s₀ (volume.restrict Ω)).toReal ≤ M_G :=
    fun {lam' Lam' C₃} _ _ hC₃ ↦ by
      obtain ⟨B_G, hBG_nn, hBG⟩ := hG_linfty hC₃
      set V_s₀ : ℝ := ((volume.restrict Ω) univ ^ (1 / s₀.toReal)).toReal
      refine ⟨B_G * V_s₀, by positivity, fun {u} hu_c hu_cd hu_conv hu_fr _ hu_c2 ↦ ?_⟩
      obtain ⟨hm, hb⟩ := hBG hu_c hu_cd hu_conv hu_fr hu_c2
      have hpt : ∀ᵐ x ∂volume.restrict Ω, ‖G u x‖ ≤ B_G :=
        hb.mono fun x hx ↦ by rwa [Real.norm_eq_abs]
      refine ⟨MemLp.of_bound hm B_G hpt, ?_⟩
      have h1 := eLpNorm_le_of_ae_bound (p := s₀) (μ := volume.restrict Ω) hm hpt
      have h1' : eLpNorm (G u) s₀ (volume.restrict Ω) ≤
          ENNReal.ofReal B_G * (volume.restrict Ω) univ ^ (1 / s₀.toReal) := by
        rw [mul_comm, one_div]; exact h1
      have hfin : ENNReal.ofReal B_G * (volume.restrict Ω) univ ^ (1 / s₀.toReal) ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          (ENNReal.rpow_ne_top_of_nonneg (by positivity) (measure_ne_top _ _))
      exact (ENNReal.toReal_mono hfin h1').trans_eq (by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hBG_nn])
  -- Verify the homotopy `C^{0,β₀}` bound for all `t ∈ (0, 1]` using the `L^∞` bound + bootstrap!
  have h_apriori_s₀ : ∀ {t : ℝ}, t ∈ Ioc (0 : ℝ) 1 →
      ∀ {u w : EuclideanSpace ℝ (Fin n) → ℝ} (wW : Wkp volume ⟨Ω, hΩ.isOpen⟩ s₀ 2),
        ContinuousOn u (closure Ω) → ContDiffOn ℝ 2 u Ω → ConvexOn ℝ Ω u →
        Set.EqOn u φ (frontier Ω) →
        (∃ c_det > 0, ∀ x ∈ Ω, c_det ≤ mongeAmpereDet u x) →
        (∃ uW : Wkp volume ⟨Ω, hΩ.isOpen⟩ s₀ 4,
          (Wkp.value 4 uW : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict Ω] u) →
        ContinuousOn w (closure Ω) →
        (∀ x ∈ Ω, w x = (mongeAmpereDet u x) ^ (θ - 1)) →
        (∀ z ∈ frontier Ω, w z = (1 - t) + t * ψ z) →
        (Wkp.value 2 wW : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict Ω] w →
        strongNonDivergenceOp (mongeAmpereCofactor u) 0 0 wW =ᵐ[volume.restrict Ω]
          (fun x ↦ t * G u x) →
        (∀ x ∈ closure Ω, c_w ≤ w x ∧ w x ≤ M_w) ∧
          HolderOnWith K_w.toNNReal β₀ w (closure Ω) :=
    fun {t} ht {u w} wW hu_c hu_cd hu_conv hu_fr hu_det_lb hu_w4 hw_c hw_eq hw_fr hwW_val
        hwW_pde ↦ by
      obtain ⟨c_det, hc_det, hdet_ge⟩ := hu_det_lb
      have hu_det_pos : ∀ x ∈ Ω, 0 < mongeAmpereDet u x :=
        fun x hx ↦ hc_det.trans_le (hdet_ge x hx)
      have hu_bdd : ∀ x ∈ Ω, |u x| ≤ M_u := h_linfty_apriori ht wW hu_c hu_cd hu_conv hu_fr
        ⟨c_det, hc_det, hdet_ge⟩ hu_w4 hw_c hw_eq hw_fr hwW_val hwW_pde
      let ψ_t : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ (1 - t) + t * ψ x
      have hψt_c : ContinuousOn ψ_t (closure Ω) :=
        continuousOn_const.add (continuousOn_const.mul hψ_c)
      have hψt_cd : ContDiffOn ℝ 3 ψ_t Ω := contDiffOn_const.add (contDiffOn_const.mul hψ_cd)
      have ht_nn : 0 ≤ t := ht.1.le
      have h1t_nn : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
      have hψt_bdd : ∀ m ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ m ψ_t x‖ ≤ Mψ' := fun m hm x hx ↦ by
        cases m with
        | zero =>
          simp only [norm_iteratedFDeriv_zero, ψ_t]
          have h0 := hψ_bdd 0 (by omega) x hx
          rw [norm_iteratedFDeriv_zero] at h0
          calc ‖(1 - t) + t * ψ x‖ ≤ |1 - t| + |t| * ‖ψ x‖ :=
                (norm_add_le _ _).trans (by simp [norm_mul, Real.norm_eq_abs])
            _ = (1 - t) + t * ‖ψ x‖ := by rw [abs_of_nonneg h1t_nn, abs_of_nonneg ht_nn]
            _ ≤ (1 - t) + 1 * Mψ :=
                add_le_add le_rfl (mul_le_mul ht.2 h0 (norm_nonneg _) zero_le_one)
            _ ≤ Mψ' := by dsimp only [Mψ']; linarith
        | succ m =>
          have hconst_zero : iteratedFDeriv ℝ (m + 1) (fun _ : EuclideanSpace ℝ (Fin n) ↦ 1 - t) x
              = 0 := by rw [iteratedFDeriv_succ_const, Pi.zero_apply]
          have hadd : iteratedFDeriv ℝ (m + 1) ψ_t x =
              iteratedFDeriv ℝ (m + 1) (t • ψ) x := by
            have hd1 : ContDiffAt ℝ (m + 1) (fun _ : EuclideanSpace ℝ (Fin n) ↦ 1 - t) x :=
              contDiffAt_const
            have hd2 : ContDiffAt ℝ (m + 1) (t • ψ) x :=
              ((hψ_cd.contDiffAt (hΩ.isOpen.mem_nhds hx)).of_le
                (by exact_mod_cast hm)).const_smul t
            have heq := iteratedFDeriv_add_apply hd1 hd2
            change iteratedFDeriv ℝ (m + 1) ((fun _ ↦ 1 - t) + (t • ψ)) x = _
            rw [heq, hconst_zero, zero_add]
          rw [hadd, iteratedFDeriv_const_smul_apply
            ((hψ_cd.contDiffAt (hΩ.isOpen.mem_nhds hx)).of_le (by exact_mod_cast hm)),
            norm_smul, Real.norm_of_nonneg ht_nn]
          exact (mul_le_mul ht.2 (hψ_bdd (m + 1) hm x hx) (norm_nonneg _) zero_le_one).trans
            (by dsimp only [Mψ']; linarith)
      have hψt_pos : ∀ z ∈ frontier Ω, cψ' ≤ ψ_t z := fun z hz ↦ by
        have h1 : cψ' ≤ 1 := min_le_left 1 cψ
        have h2 : cψ' ≤ ψ z := (min_le_right 1 cψ).trans (hψ_pos z hz)
        dsimp only [ψ_t]
        nlinarith
      have hpde_ineq : ∀ᵐ x ∂volume.restrict Ω,
          -M_f - A * Δ u x ≤ strongNonDivergenceOp (mongeAmpereCofactor u) 0 0 wW x ∧
          strongNonDivergenceOp (mongeAmpereCofactor u) 0 0 wW x ≤ M_plus := by
        filter_upwards [hwW_pde, hG_struct hu_c hu_cd hu_conv hu_fr hu_bdd,
          ae_restrict_mem hΩ.isOpen.measurableSet] with x hpde hst hxΩ
        rw [hpde]
        have hΔ_nn : 0 ≤ Δ u x := laplacian_nonneg_of_convexOn hΩ.isOpen hu_conv hu_cd hxΩ
        refine ⟨?_, ?_⟩
        · have hlo_np : -M_f - A * Δ u x ≤ 0 := by nlinarith
          calc -M_f - A * Δ u x = 1 * (-M_f - A * Δ u x) := (one_mul _).symm
            _ ≤ t * (-M_f - A * Δ u x) := mul_le_mul_of_nonpos_right ht.2 hlo_np
            _ ≤ t * G u x := mul_le_mul_of_nonneg_left hst.1 ht_nn
        · calc t * G u x ≤ t * M_plus := mul_le_mul_of_nonneg_left hst.2 ht_nn
            _ ≤ 1 * M_plus := mul_le_mul_of_nonneg_right ht.2 hMplus
            _ = M_plus := one_mul M_plus
      have hb := hBoot wW hu_c hu_cd hu_conv hu_bdd hu_det_pos hφ_c hφ_cd hφ_bdd hu_fr
        hψt_c hψt_cd hψt_bdd hψt_pos hw_c hw_eq hw_fr hwW_val hpde_ineq
      exact ⟨hb.1, hb.2.2.1⟩
  -- Apply Leray–Schauder at `s₀ = n + 1`!
  obtain ⟨u, w, _, wW₀, hu_c, hu_cd3, hu_conv, hu_fr, hu_det_pos, hw_c, hw_bnd, hw_hol,
    hw_eq, hw_fr, _, hwW₀_val, hwW₀_pde⟩ :=
    powerAbreu_sbvp_leraySchauder_exists_w4s hΩ hθ1 hs₀_gt_n hs₀_top hβ₀ hβ₀1 hMφ hMψ hcw hcwMw
      hKw_pos.le hφ_c hφ_cd hφ_bdd hψ_c hψ_cd hψ_bdd G hG_bdd_s₀ hG_cont h_apriori_s₀
  have hu_cd2 : ContDiffOn ℝ 2 u Ω := hu_cd3.of_le (by norm_num)
  have hθ1_neg : θ - 1 < 0 := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hinv : 1 / (n : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hn) hn_pos.le
    linarith
  set r_exp : ℝ := 1 / (θ - 1)
  have hr_neg : r_exp < 0 := one_div_neg.mpr hθ1_neg
  have hdet_ge_lam : ∀ x ∈ Ω, M_w ^ r_exp ≤ mongeAmpereDet u x := fun x hx ↦ by
    have hdet_eq : mongeAmpereDet u x = (w x) ^ r_exp := by
      rw [hw_eq x hx, ← Real.rpow_mul (hu_det_pos x hx).le, mul_one_div_cancel hθ1_neg.ne,
        Real.rpow_one]
    rw [hdet_eq]
    have hxb := hw_bnd x (subset_closure hx)
    exact Real.rpow_le_rpow_of_nonpos (hcw.trans_le hxb.1) hxb.2 hr_neg.le
  -- Also obtain uniform `C²` bound on `u` to verify `G u ∈ L^∞(Ω) ⊆ L^q(Ω)` for EVERY `q ∈ (n, ∞)`
  set L_pow : ℝ := |r_exp| * max (c_w ^ (r_exp - 1)) (M_w ^ (r_exp - 1))
  have hLpow_nn : 0 ≤ L_pow := mul_nonneg (abs_nonneg _)
    (le_trans (Real.rpow_nonneg hcw.le _) (le_max_left _ _))
  have hdet_bnd_u : ∀ x ∈ Ω, M_w ^ r_exp ≤ mongeAmpereDet u x ∧ mongeAmpereDet u x ≤ c_w ^ r_exp :=
    fun x hx ↦ by
      have hdet_eq : mongeAmpereDet u x = (w x) ^ r_exp := by
        rw [hw_eq x hx, ← Real.rpow_mul (hu_det_pos x hx).le, mul_one_div_cancel hθ1_neg.ne,
          Real.rpow_one]
      have hxb := hw_bnd x (subset_closure hx)
      exact ⟨hdet_ge_lam x hx,
        hdet_eq ▸ Real.rpow_le_rpow_of_nonpos hcw hxb.1 hr_neg.le⟩
  have hdet_hol_u : HolderOnWith (L_pow * K_w).toNNReal β₀ (mongeAmpereDet u) Ω := by
    have h1 := holderOnWith_rpow_of_bounds hcw r_exp hw_bnd hw_hol
    refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
    have hd1 : mongeAmpereDet u x = (w x) ^ r_exp := by
      rw [hw_eq x hx, ← Real.rpow_mul (hu_det_pos x hx).le, mul_one_div_cancel hθ1_neg.ne,
        Real.rpow_one]
    have hd2 : mongeAmpereDet u y = (w y) ^ r_exp := by
      rw [hw_eq y hy, ← Real.rpow_mul (hu_det_pos y hy).le, mul_one_div_cancel hθ1_neg.ne,
        Real.rpow_one]
    rw [hd1, hd2]
    have hd := h1.dist_le (subset_closure hx) (subset_closure hy)
    rw [NNReal.coe_mul, Real.coe_toNNReal L_pow hLpow_nn, Real.coe_toNNReal K_w hKw_pos.le] at hd
    rwa [Real.coe_toNNReal _ (mul_nonneg hLpow_nn hKw_pos.le)]
  have hωφ : Filter.Tendsto (fun t : ℝ ↦ Mφ * t) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa using ((continuous_id.tendsto (0 : ℝ)).const_mul Mφ).mono_left nhdsWithin_le_nhds
  have hφ_mod3 : ∀ x ∈ Ω, ∀ y ∈ Ω, x ≠ y →
      ‖iteratedFDeriv ℝ 3 φ x - iteratedFDeriv ℝ 3 φ y‖ ≤ Mφ * ‖x - y‖ := fun x hx y hy _ ↦
    hΩ.convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z hz ↦ ((hφ_cd.contDiffAt (hΩ.isOpen.mem_nhds hz)).iteratedFDeriv_right
        (m := 1) (by norm_num)).differentiableAt (by norm_num))
      (fun z hz ↦ by rw [norm_fderiv_iteratedFDeriv]; exact hφ_bdd 4 (by omega) z hz) hy hx
  obtain ⟨C₃_u, hC₃_u_pos, hSTW_u⟩ := savinTrudingerWang_mongeAmpere_global_c2alpha
    (hΩ.of_le (by norm_num)) (Real.rpow_pos_of_pos (hcw.trans_le hcwMw) r_exp)
    (Real.rpow_le_rpow_of_nonpos hcw hcwMw hr_neg.le) hβ₀ hβ₀1 (Kf := L_pow * K_w)
    (mul_nonneg hLpow_nn hKw_pos.le) hMφ hωφ
  have hu_c2_u := (hSTW_u hu_c hu_cd2 hu_conv hdet_bnd_u hdet_hol_u hφ_c (hφ_cd.of_le (by norm_num))
    (fun m hm x hx ↦ hφ_bdd m (by omega) x hx) hφ_mod3 hu_fr).1
  obtain ⟨B_Gu, _, hBGu_spec⟩ := hG_linfty hC₃_u_pos
  obtain ⟨hGu_meas, hGu_abs⟩ := hBGu_spec hu_c hu_cd2 hu_conv hu_fr hu_c2_u
  refine ⟨u, w, M_w ^ r_exp, Real.rpow_pos_of_pos (hcw.trans_le hcwMw) r_exp,
    hu_c, hu_cd3, hu_conv, hu_fr, hdet_ge_lam, hw_c, hw_eq, hw_fr,
    fun q _ hq hq_top ↦ ?_⟩
  have hGu_mem_q : MemLp (G u) q (volume.restrict Ω) :=
    MemLp.of_bound hGu_meas B_Gu (hGu_abs.mono fun x hx ↦ by rwa [Real.norm_eq_abs])
  exact powerAbreu_sbvp_upgrade_w4q hΩ hθ1 hs₀_gt_n hq hq_top hβ₀ hβ₀1 hMφ hMψ hcw hcwMw
    hKw_pos.le wW₀ hu_c hu_cd2 hu_conv hφ_c hφ_cd hφ_bdd hu_fr hψ_c hψ_cd hψ_bdd hw_c hw_bnd
    hw_hol hw_eq hu_det_pos hw_fr hwW₀_val hwW₀_pde hGu_mem_q

/-- **Leray–Schauder existence of a single solution `u ∈ W^{4,q}(Ω)` for all `q ∈ (n, ∞)` under
uniform `L^∞` forcing (`0 ≤ θ < 1 / n`, any `n ≥ 1`).**

Let `Ω ⊆ ℝⁿ` be a bounded uniformly convex `C⁵` domain (`IsUniformlyConvexDomainOfClass 5 Ω`,
which entails `n ≥ 1`), `0 ≤ θ < 1 / n`, and suppose `G` is locally `L^∞`-bounded,
`C² → L^{n+1}(Ω)` sequentially continuous, and satisfies the two-sided `L^∞` bound
`-M_f ≤ G u ≤ M_plus` a.e. whenever `|u| ≤ M_u`. If every strong homotopy solution `(u, w, wW)`
for `t ∈ (0, 1]` satisfies `|u| ≤ M_u`, then there exists a single convex solution
`u ∈ C(closure Ω) ∩ C³(Ω)` belonging to `W^{4,q}(Ω)` simultaneously for all `q ∈ (n, ∞)`. -/
@[megatheorem_corollary]
public theorem powerAbreu_sbvp_exists_forall_w4q_of_apriori_linfty
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsUniformlyConvexDomainOfClass 5 Ω)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1 / (n : ℝ))
    {φ ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    {Mφ Mψ cψ M_u M_f M_plus : ℝ}
    (hMφ : 0 ≤ Mφ) (hMψ : 0 ≤ Mψ) (hcψ : 0 < cψ)
    (hMf : 0 ≤ M_f) (hMplus : 0 ≤ M_plus)
    (hφ_c : ContinuousOn φ (closure Ω)) (hφ_cd : ContDiffOn ℝ 5 φ Ω)
    (hφ_bdd : ∀ m ≤ 5, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ m φ x‖ ≤ Mφ)
    (hψ_c : ContinuousOn ψ (closure Ω)) (hψ_cd : ContDiffOn ℝ 3 ψ Ω)
    (hψ_bdd : ∀ m ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ m ψ x‖ ≤ Mψ)
    (hψ_pos : ∀ z ∈ frontier Ω, cψ ≤ ψ z)
    (G : (EuclideanSpace ℝ (Fin n) → ℝ) → (EuclideanSpace ℝ (Fin n) → ℝ))
    (hG_linfty : ∀ {C₃ : ℝ}, 0 < C₃ →
      ∃ M_G : ℝ, 0 ≤ M_G ∧ ∀ {u : EuclideanSpace ℝ (Fin n) → ℝ},
        ContinuousOn u (closure Ω) → ContDiffOn ℝ 2 u Ω → ConvexOn ℝ Ω u →
        Set.EqOn u φ (frontier Ω) →
        (∀ x ∈ Ω, |u x| ≤ C₃ ∧ ‖∇ u x‖ ≤ C₃ ∧ ‖iteratedFDeriv ℝ 2 u x‖ ≤ C₃) →
        AEStronglyMeasurable (G u) (volume.restrict Ω) ∧
          ∀ᵐ x ∂volume.restrict Ω, |G u x| ≤ M_G)
    (hG_cont : ∀ {lam Lam C₃ : ℝ}, 0 < lam → lam ≤ Lam → 0 < C₃ →
      ∀ (uk : ℕ → EuclideanSpace ℝ (Fin n) → ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ),
        (∀ k, ContinuousOn (uk k) (closure Ω) ∧ ContDiffOn ℝ 2 (uk k) Ω ∧ ConvexOn ℝ Ω (uk k) ∧
          Set.EqOn (uk k) φ (frontier Ω) ∧
          (∀ x ∈ Ω, lam ≤ mongeAmpereDet (uk k) x ∧ mongeAmpereDet (uk k) x ≤ Lam) ∧
          (∀ x ∈ Ω, |uk k x| ≤ C₃ ∧ ‖∇ (uk k) x‖ ≤ C₃ ∧ ‖iteratedFDeriv ℝ 2 (uk k) x‖ ≤ C₃)) →
        ContinuousOn u (closure Ω) → ContDiffOn ℝ 2 u Ω → ConvexOn ℝ Ω u →
        Set.EqOn u φ (frontier Ω) →
        (∀ x ∈ Ω, lam ≤ mongeAmpereDet u x ∧ mongeAmpereDet u x ≤ Lam) →
        (∀ x ∈ Ω, |u x| ≤ C₃ ∧ ‖∇ u x‖ ≤ C₃ ∧ ‖iteratedFDeriv ℝ 2 u x‖ ≤ C₃) →
        TendstoUniformlyOn uk u atTop (closure Ω) →
        TendstoUniformlyOn (fun k ↦ fderiv ℝ (uk k)) (fderiv ℝ u) atTop Ω →
        TendstoUniformlyOn (fun k ↦ fderiv ℝ (fderiv ℝ (uk k))) (fderiv ℝ (fderiv ℝ u)) atTop Ω →
        Tendsto (fun k ↦
          (eLpNorm (fun x ↦ G (uk k) x - G u x) ((n : ℝ≥0∞) + 1) (volume.restrict Ω)).toReal)
          atTop (𝓝 0))
    (hG_struct : ∀ {u : EuclideanSpace ℝ (Fin n) → ℝ},
      ContinuousOn u (closure Ω) → ContDiffOn ℝ 2 u Ω → ConvexOn ℝ Ω u →
      Set.EqOn u φ (frontier Ω) → (∀ x ∈ Ω, |u x| ≤ M_u) →
      ∀ᵐ x ∂volume.restrict Ω, -M_f ≤ G u x ∧ G u x ≤ M_plus)
    (h_linfty_apriori : ∀ {t : ℝ}, t ∈ Ioc (0 : ℝ) 1 →
      ∀ {u w : EuclideanSpace ℝ (Fin n) → ℝ} [Fact (1 ≤ (n : ℝ≥0∞) + 1)]
        (wW : Wkp volume ⟨Ω, hΩ.isOpen⟩ ((n : ℝ≥0∞) + 1) 2),
        ContinuousOn u (closure Ω) → ContDiffOn ℝ 2 u Ω → ConvexOn ℝ Ω u →
        Set.EqOn u φ (frontier Ω) →
        (∃ c_det > 0, ∀ x ∈ Ω, c_det ≤ mongeAmpereDet u x) →
        (∃ uW : Wkp volume ⟨Ω, hΩ.isOpen⟩ ((n : ℝ≥0∞) + 1) 4,
          (Wkp.value 4 uW : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict Ω] u) →
        ContinuousOn w (closure Ω) →
        (∀ x ∈ Ω, w x = (mongeAmpereDet u x) ^ (θ - 1)) →
        (∀ z ∈ frontier Ω, w z = (1 - t) + t * ψ z) →
        (Wkp.value 2 wW : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict Ω] w →
        strongNonDivergenceOp (mongeAmpereCofactor u) 0 0 wW =ᵐ[volume.restrict Ω]
          (fun x ↦ t * G u x) →
        ∀ x ∈ Ω, |u x| ≤ M_u) :
    ∃ (u w : EuclideanSpace ℝ (Fin n) → ℝ) (c_det : ℝ),
      0 < c_det ∧
      ContinuousOn u (closure Ω) ∧ ContDiffOn ℝ 3 u Ω ∧ ConvexOn ℝ Ω u ∧
      Set.EqOn u φ (frontier Ω) ∧
      (∀ x ∈ Ω, c_det ≤ mongeAmpereDet u x) ∧
      ContinuousOn w (closure Ω) ∧
      (∀ x ∈ Ω, w x = (mongeAmpereDet u x) ^ (θ - 1)) ∧
      Set.EqOn w ψ (frontier Ω) ∧
      ∀ (q : ℝ≥0∞) [Fact (1 ≤ q)], (n : ℝ≥0∞) < q → q ≠ ⊤ →
        (∃ uW : Wkp volume ⟨Ω, hΩ.isOpen⟩ q 4,
          (Wkp.value 4 uW : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict Ω] u) ∧
        (∃ wW : Wkp volume ⟨Ω, hΩ.isOpen⟩ q 2,
          (Wkp.value 2 wW : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict Ω] w ∧
          strongNonDivergenceOp (mongeAmpereCofactor u) 0 0 wW =ᵐ[volume.restrict Ω] G u) :=
  powerAbreu_sbvp_exists_forall_w4q_aux hΩ hθ0 hθ1 (A := 0) hMφ hMψ hcψ hMf hMplus le_rfl
    (Or.inl rfl) hφ_c hφ_cd hφ_bdd hψ_c hψ_cd hψ_bdd hψ_pos G hG_linfty hG_cont
    (fun hu_c hu_cd hu_conv hu_fr hu_b ↦ by
      simpa only [zero_mul, sub_zero] using hG_struct hu_c hu_cd hu_conv hu_fr hu_b)
    h_linfty_apriori

/-- **Two-dimensional Leray–Schauder existence of a single solution `u ∈ W^{4,q}(Ω)` for all
`q ∈ (2, ∞)` under Laplacian-linearized forcing growth (`0 ≤ θ < 1 / 2`, `A ≥ 0`).**

On a bounded uniformly convex `C⁵` domain `Ω ⊆ ℝ²`, replaces the pure `L^∞` lower bound on `G u`
with the Laplacian-controlled lower bound `-M_f - A Δu ≤ G u ≤ M_plus` a.e. whenever `|u| ≤ M_u`. -/
@[megatheorem_corollary]
public theorem powerAbreu_sbvp_exists_forall_w4q_of_laplacian_growth
    {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    (hΩ : IsUniformlyConvexDomainOfClass 5 Ω)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1 / (2 : ℝ))
    {φ ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {Mφ Mψ cψ M_u M_f M_plus A : ℝ}
    (hMφ : 0 ≤ Mφ) (hMψ : 0 ≤ Mψ) (hcψ : 0 < cψ)
    (hMf : 0 ≤ M_f) (hMplus : 0 ≤ M_plus) (hA : 0 ≤ A)
    (hφ_c : ContinuousOn φ (closure Ω)) (hφ_cd : ContDiffOn ℝ 5 φ Ω)
    (hφ_bdd : ∀ m ≤ 5, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ m φ x‖ ≤ Mφ)
    (hψ_c : ContinuousOn ψ (closure Ω)) (hψ_cd : ContDiffOn ℝ 3 ψ Ω)
    (hψ_bdd : ∀ m ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ m ψ x‖ ≤ Mψ)
    (hψ_pos : ∀ z ∈ frontier Ω, cψ ≤ ψ z)
    (G : (EuclideanSpace ℝ (Fin 2) → ℝ) → (EuclideanSpace ℝ (Fin 2) → ℝ))
    (hG_linfty : ∀ {C₃ : ℝ}, 0 < C₃ →
      ∃ M_G : ℝ, 0 ≤ M_G ∧ ∀ {u : EuclideanSpace ℝ (Fin 2) → ℝ},
        ContinuousOn u (closure Ω) → ContDiffOn ℝ 2 u Ω → ConvexOn ℝ Ω u →
        Set.EqOn u φ (frontier Ω) →
        (∀ x ∈ Ω, |u x| ≤ C₃ ∧ ‖∇ u x‖ ≤ C₃ ∧ ‖iteratedFDeriv ℝ 2 u x‖ ≤ C₃) →
        AEStronglyMeasurable (G u) (volume.restrict Ω) ∧
          ∀ᵐ x ∂volume.restrict Ω, |G u x| ≤ M_G)
    (hG_cont : ∀ {lam Lam C₃ : ℝ}, 0 < lam → lam ≤ Lam → 0 < C₃ →
      ∀ (uk : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ) (u : EuclideanSpace ℝ (Fin 2) → ℝ),
        (∀ k, ContinuousOn (uk k) (closure Ω) ∧ ContDiffOn ℝ 2 (uk k) Ω ∧ ConvexOn ℝ Ω (uk k) ∧
          Set.EqOn (uk k) φ (frontier Ω) ∧
          (∀ x ∈ Ω, lam ≤ mongeAmpereDet (uk k) x ∧ mongeAmpereDet (uk k) x ≤ Lam) ∧
          (∀ x ∈ Ω, |uk k x| ≤ C₃ ∧ ‖∇ (uk k) x‖ ≤ C₃ ∧ ‖iteratedFDeriv ℝ 2 (uk k) x‖ ≤ C₃)) →
        ContinuousOn u (closure Ω) → ContDiffOn ℝ 2 u Ω → ConvexOn ℝ Ω u →
        Set.EqOn u φ (frontier Ω) →
        (∀ x ∈ Ω, lam ≤ mongeAmpereDet u x ∧ mongeAmpereDet u x ≤ Lam) →
        (∀ x ∈ Ω, |u x| ≤ C₃ ∧ ‖∇ u x‖ ≤ C₃ ∧ ‖iteratedFDeriv ℝ 2 u x‖ ≤ C₃) →
        TendstoUniformlyOn uk u atTop (closure Ω) →
        TendstoUniformlyOn (fun k ↦ fderiv ℝ (uk k)) (fderiv ℝ u) atTop Ω →
        TendstoUniformlyOn (fun k ↦ fderiv ℝ (fderiv ℝ (uk k))) (fderiv ℝ (fderiv ℝ u)) atTop Ω →
        Tendsto (fun k ↦
          (eLpNorm (fun x ↦ G (uk k) x - G u x) (((2 : ℕ) : ℝ≥0∞) + 1)
            (volume.restrict Ω)).toReal)
          atTop (𝓝 0))
    (hG_struct : ∀ {u : EuclideanSpace ℝ (Fin 2) → ℝ},
      ContinuousOn u (closure Ω) → ContDiffOn ℝ 2 u Ω → ConvexOn ℝ Ω u →
      Set.EqOn u φ (frontier Ω) → (∀ x ∈ Ω, |u x| ≤ M_u) →
      ∀ᵐ x ∂volume.restrict Ω, -M_f - A * Δ u x ≤ G u x ∧ G u x ≤ M_plus)
    (h_linfty_apriori : ∀ {t : ℝ}, t ∈ Ioc (0 : ℝ) 1 →
      ∀ {u w : EuclideanSpace ℝ (Fin 2) → ℝ} [Fact (1 ≤ ((2 : ℕ) : ℝ≥0∞) + 1)]
        (wW : Wkp volume ⟨Ω, hΩ.isOpen⟩ (((2 : ℕ) : ℝ≥0∞) + 1) 2),
        ContinuousOn u (closure Ω) → ContDiffOn ℝ 2 u Ω → ConvexOn ℝ Ω u →
        Set.EqOn u φ (frontier Ω) →
        (∃ c_det > 0, ∀ x ∈ Ω, c_det ≤ mongeAmpereDet u x) →
        (∃ uW : Wkp volume ⟨Ω, hΩ.isOpen⟩ (((2 : ℕ) : ℝ≥0∞) + 1) 4,
          (Wkp.value 4 uW : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume.restrict Ω] u) →
        ContinuousOn w (closure Ω) →
        (∀ x ∈ Ω, w x = (mongeAmpereDet u x) ^ (θ - 1)) →
        (∀ z ∈ frontier Ω, w z = (1 - t) + t * ψ z) →
        (Wkp.value 2 wW : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume.restrict Ω] w →
        strongNonDivergenceOp (mongeAmpereCofactor u) 0 0 wW =ᵐ[volume.restrict Ω]
          (fun x ↦ t * G u x) →
        ∀ x ∈ Ω, |u x| ≤ M_u) :
    ∃ (u w : EuclideanSpace ℝ (Fin 2) → ℝ) (c_det : ℝ),
      0 < c_det ∧
      ContinuousOn u (closure Ω) ∧ ContDiffOn ℝ 3 u Ω ∧ ConvexOn ℝ Ω u ∧
      Set.EqOn u φ (frontier Ω) ∧
      (∀ x ∈ Ω, c_det ≤ mongeAmpereDet u x) ∧
      ContinuousOn w (closure Ω) ∧
      (∀ x ∈ Ω, w x = (mongeAmpereDet u x) ^ (θ - 1)) ∧
      Set.EqOn w ψ (frontier Ω) ∧
      ∀ (q : ℝ≥0∞) [Fact (1 ≤ q)], ((2 : ℕ) : ℝ≥0∞) < q → q ≠ ⊤ →
        (∃ uW : Wkp volume ⟨Ω, hΩ.isOpen⟩ q 4,
          (Wkp.value 4 uW : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume.restrict Ω] u) ∧
        (∃ wW : Wkp volume ⟨Ω, hΩ.isOpen⟩ q 2,
          (Wkp.value 2 wW : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume.restrict Ω] w ∧
          strongNonDivergenceOp (mongeAmpereCofactor u) 0 0 wW =ᵐ[volume.restrict Ω] G u) :=
  powerAbreu_sbvp_exists_forall_w4q_aux hΩ hθ0 (by simpa using hθ1) hMφ hMψ hcψ hMf hMplus hA
    (Or.inr rfl) hφ_c hφ_cd hφ_bdd hψ_c hψ_cd hψ_bdd hψ_pos G hG_linfty hG_cont hG_struct
    h_linfty_apriori

end LeraySchauderExistence

end PaperLib.PDE
