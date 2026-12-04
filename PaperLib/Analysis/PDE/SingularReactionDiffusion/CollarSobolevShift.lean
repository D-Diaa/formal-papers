/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.SingularReactionDiffusion.DirichletEnergyH2

import PaperLib.Analysis.PDE.SingularReactionDiffusion.CollarPushforward
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Higher-Order Collar Strip Sobolev Shift Estimates

Establishes higher-order curvilinear $H^{d+2}$ Sobolev shift estimates on the inner collar strip
$(0, \rho_0/3) \times [0, L)$ via cutoff localization, periodic-Dirichlet collar box $H^2$
regularity (`exists_collar_box_h2_bound`), and induction on normal derivative order using the
curvilinear Laplacian identity:

* `PaperLib.SingularReactionDiffusion.exists_collar_strip_higher_order_bound`

## References

* J. M. Melenk and C. Schwab, *hp FEM for reaction-diffusion equations I: Robust exponential
  convergence*, SIAM J. Numer. Anal. **35** (1998), no. 4, 1520--1557,
  DOI: `10.1137/S0036142997317602`.
* J. M. Melenk, *hp-Finite Element Methods for Singular Perturbations*, Lecture Notes in
  Mathematics, vol. 1796, Springer, 2002, ISBN: `978-3-540-44201-1`, DOI: `10.1007/b84212`.
-/

public section

noncomputable section

namespace PaperLib.SingularReactionDiffusion

open PaperLib.PDE _root_.MeasureTheory Metric Set Filter
open scoped ContDiff Topology

private lemma nat_le_top_enat_sdb (k : ℕ) : (k : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω) := by simp

private lemma cont_integrableOn_of_isBounded {s : Set (ℝ × ℝ)} (hs : Bornology.IsBounded s)
    {f : ℝ × ℝ → ℝ} (hf : Continuous f) : IntegrableOn f s :=
  (hf.continuousOn.integrableOn_compact hs.isCompact_closure).mono_set subset_closure

private lemma integrableOn_sq_sdb {s : Set (ℝ × ℝ)} (hs : Bornology.IsBounded s)
    {f : ℝ × ℝ → ℝ} (hf : Continuous f) : IntegrableOn (fun p ↦ f p ^ 2) s :=
  cont_integrableOn_of_isBounded hs (hf.pow 2)

private lemma contDiff_deriv_sdb {g : ℝ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    ContDiff ℝ (⊤ : ℕ∞) (deriv g) := by
  have heq : deriv g = fun t ↦ fderiv ℝ g t 1 :=
    funext fun t ↦ (hg.differentiable (by decide) t).hasFDerivAt.hasDerivAt.deriv
  rw [heq]
  exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.comp (hg.fderiv_right (by simp))

private lemma contDiff_planarLaplacian {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    ContDiff ℝ (⊤ : ℕ∞) (planarLaplacian g) := by
  have heq : planarLaplacian g = fun p ↦
      planarIteratedPartial 2 0 g p.1 p.2 + planarIteratedPartial 0 2 g p.1 p.2 :=
    funext fun p ↦ planarLaplacian_def g p
  rw [heq]
  exact (contDiff_planarIteratedPartial hg 2 0).add (contDiff_planarIteratedPartial hg 0 2)


private def safeCollarJac (X Y : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  1 / 4 + (collarJacobian X Y p.1 p.2 - 1 / 4) *
    Real.smoothTransition (8 * collarJacobian X Y p.1 p.2 - 2)

private lemma contDiff_collarCurvature_sdb {X Y : ℝ → ℝ} (hX : ContDiff ℝ (⊤ : ℕ∞) X)
    (hY : ContDiff ℝ (⊤ : ℕ∞) Y) : ContDiff ℝ (⊤ : ℕ∞) (collarCurvature X Y) := by
  have heq : collarCurvature X Y =
      fun θ ↦ deriv X θ * deriv (deriv Y) θ - deriv Y θ * deriv (deriv X) θ := by
    ext θ; rw [collarCurvature_def, iteratedDeriv_succ', iteratedDeriv_one,
      iteratedDeriv_succ', iteratedDeriv_one]
  rw [heq]
  exact ((contDiff_deriv_sdb hX).mul (contDiff_deriv_sdb (contDiff_deriv_sdb hY))).sub
    ((contDiff_deriv_sdb hY).mul (contDiff_deriv_sdb (contDiff_deriv_sdb hX)))

private lemma contDiff_collarJac_uncurry {X Y : ℝ → ℝ} (hX : ContDiff ℝ (⊤ : ℕ∞) X)
    (hY : ContDiff ℝ (⊤ : ℕ∞) Y) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ ↦ collarJacobian X Y p.1 p.2) :=
  (show (fun p : ℝ × ℝ ↦ collarJacobian X Y p.1 p.2) =
      fun p ↦ 1 - p.1 * collarCurvature X Y p.2 from
      funext fun p ↦ collarJacobian_def X Y p.1 p.2) ▸
    contDiff_const.sub (contDiff_fst.mul ((contDiff_collarCurvature_sdb hX hY).comp contDiff_snd))

private lemma safeCollarJac_ge (X Y : ℝ → ℝ) (p : ℝ × ℝ) : 1 / 4 ≤ safeCollarJac X Y p := by
  dsimp only [safeCollarJac]
  rcases le_or_gt (collarJacobian X Y p.1 p.2) (1 / 4) with hle | hgt
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero, add_zero]
  · linarith [mul_nonneg (show 0 ≤ collarJacobian X Y p.1 p.2 - 1 / 4 by linarith)
      (Real.smoothTransition.nonneg (8 * collarJacobian X Y p.1 p.2 - 2))]

private lemma safeCollarJac_eq_of_ge {X Y : ℝ → ℝ} {p : ℝ × ℝ}
    (h : 3 / 8 ≤ collarJacobian X Y p.1 p.2) :
    safeCollarJac X Y p = collarJacobian X Y p.1 p.2 := by
  dsimp only [safeCollarJac]; rw [Real.smoothTransition.one_of_one_le (by linarith)]; ring

private lemma contDiff_safeCollarJac {X Y : ℝ → ℝ} (hX : ContDiff ℝ (⊤ : ℕ∞) X)
    (hY : ContDiff ℝ (⊤ : ℕ∞) Y) : ContDiff ℝ (⊤ : ℕ∞) (safeCollarJac X Y) :=
  have hJ := contDiff_collarJac_uncurry hX hY
  contDiff_const.add ((hJ.sub contDiff_const).mul
    (Real.smoothTransition.contDiff.comp ((contDiff_const.mul hJ).sub contDiff_const)))

private lemma contDiff_inv_safeCollarJac {X Y : ℝ → ℝ} (hX : ContDiff ℝ (⊤ : ℕ∞) X)
    (hY : ContDiff ℝ (⊤ : ℕ∞) Y) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ ↦ (safeCollarJac X Y p)⁻¹) :=
  (contDiff_safeCollarJac hX hY).inv fun p ↦ ne_of_gt (by linarith [safeCollarJac_ge X Y p])


private lemma planarIteratedPartial_const_snd_zero {g : ℝ × ℝ → ℝ} (hg0 : ∀ θ : ℝ, g (0, θ) = 0)
    (q : ℕ) (θ : ℝ) : planarIteratedPartial 0 q g 0 θ = 0 := by
  rw [planarIteratedPartial_def, iteratedDeriv_zero, funext hg0]; simp

private lemma planarIteratedPartial_fst_zero {f : ℝ → ℝ} (i : ℕ) {j : ℕ} (hj : 0 < j)
    (x y : ℝ) : planarIteratedPartial i j (fun z : ℝ × ℝ ↦ f z.1) x y = 0 := by
  obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  rw [planarIteratedPartial_def]
  have h0 : ∀ s : ℝ, iteratedDeriv (j' + 1) (fun _ : ℝ ↦ f s) y = 0 := fun s ↦ by
    rw [iteratedDeriv_succ']
    simp [show (deriv fun _ : ℝ ↦ f s) = 0 from funext fun _ ↦ deriv_const _ _]
  simp [h0]

private lemma planarIteratedPartial_comp_sdb {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (α₁ α₂ β₁ β₂ : ℕ) (x y : ℝ) :
    planarIteratedPartial α₁ α₂ (fun p ↦ planarIteratedPartial β₁ β₂ g p.1 p.2) x y =
      planarIteratedPartial (β₁ + α₁) (β₂ + α₂) g x y := by
  induction α₁ generalizing x y with
  | zero =>
      rw [Nat.add_zero]
      induction α₂ generalizing x y with
      | zero => simp
      | succ α₂ ih₂ =>
          rw [planarIteratedPartial_succ_right (contDiff_planarIteratedPartial hg β₁ β₂) 0 α₂ x y,
            show planarPartialY (fun p ↦ planarIteratedPartial 0 α₂
                (fun q ↦ planarIteratedPartial β₁ β₂ g q.1 q.2) p.1 p.2) x y =
              planarPartialY (fun p ↦ planarIteratedPartial β₁ (β₂ + α₂) g p.1 p.2) x y from
              congrArg (fun h ↦ planarPartialY h x y) (funext fun p ↦ ih₂ p.1 p.2),
            ← planarIteratedPartial_succ_right hg β₁ (β₂ + α₂) x y, Nat.add_assoc]
  | succ α₁ ih₁ =>
      rw [planarIteratedPartial_succ_left (contDiff_planarIteratedPartial hg β₁ β₂) α₁ α₂ x y,
        show planarPartialX (fun p ↦ planarIteratedPartial α₁ α₂
            (fun q ↦ planarIteratedPartial β₁ β₂ g q.1 q.2) p.1 p.2) x y =
          planarPartialX (fun p ↦ planarIteratedPartial (β₁ + α₁) (β₂ + α₂) g p.1 p.2) x y from
          congrArg (fun h ↦ planarPartialX h x y) (funext fun p ↦ ih₁ p.1 p.2),
        ← planarIteratedPartial_succ_left hg (β₁ + α₁) (β₂ + α₂) x y, Nat.add_assoc]

private lemma planarIteratedPartial_planarLaplacian_sdb {g : ℝ × ℝ → ℝ}
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (α₁ α₂ : ℕ) (x y : ℝ) :
    planarIteratedPartial α₁ α₂ (planarLaplacian g) x y =
      planarLaplacian (fun p ↦ planarIteratedPartial α₁ α₂ g p.1 p.2) (x, y) := by
  have h1 : planarLaplacian g = fun p : ℝ × ℝ ↦
      planarIteratedPartial 2 0 g p.1 p.2 + planarIteratedPartial 0 2 g p.1 p.2 :=
    funext fun p ↦ planarLaplacian_def g p
  rw [h1, planarIteratedPartial_fun_add (contDiff_planarIteratedPartial hg 2 0)
    (contDiff_planarIteratedPartial hg 0 2) α₁ α₂ x y, planarLaplacian_def,
    planarIteratedPartial_comp_sdb hg α₁ α₂ 2 0 x y,
    planarIteratedPartial_comp_sdb hg α₁ α₂ 0 2 x y,
    planarIteratedPartial_comp_sdb hg 2 0 α₁ α₂ x y,
    planarIteratedPartial_comp_sdb hg 0 2 α₁ α₂ x y]
  simp only [Nat.add_comm 2 α₁, Nat.add_comm 2 α₂, Nat.zero_add, Nat.add_zero]

private lemma continuous_finsetSum_sdb {ι : Type*} (s : Finset ι) {f : ι → ℝ × ℝ → ℝ}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun p ↦ ∑ i ∈ s, f i p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a t ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a t)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma setIntegral_sq_sum_le_sdb {S : Set (ℝ × ℝ)} {ι : Type*} (t : Finset ι)
    (hS : MeasurableSet S) (hS_bdd : Bornology.IsBounded S) {g : ι → ℝ × ℝ → ℝ}
    (hg_cont : ∀ i ∈ t, Continuous (g i)) :
    ∫ p in S, (∑ i ∈ t, g i p) ^ 2 ≤ (t.card : ℝ) * ∑ i ∈ t, ∫ p in S, g i p ^ 2 := by
  have hmono := setIntegral_mono_on
    (integrableOn_sq_sdb hS_bdd (continuous_finsetSum_sdb t hg_cont))
    (cont_integrableOn_of_isBounded hS_bdd
      (continuous_const.mul (continuous_finsetSum_sdb t fun i hi ↦ (hg_cont i hi).pow 2)))
    hS fun p _ ↦ sq_sum_le_card_mul_sum_sq (s := t) (f := fun i ↦ g i p)
  have hint : ∀ i ∈ t, IntegrableOn (fun p ↦ g i p ^ 2) S := fun i hi ↦
    integrableOn_sq_sdb hS_bdd (hg_cont i hi)
  have hcm : ∫ p in S, ((t.card : ℝ) * ∑ i ∈ t, g i p ^ 2) =
      (t.card : ℝ) * ∑ i ∈ t, ∫ p in S, g i p ^ 2 := by
    rw [integral_const_mul, MeasureTheory.integral_finsetSum t hint]
  exact hmono.trans_eq hcm

private lemma setIntegral_four_sum_sq_le_sdb {S : Set (ℝ × ℝ)} (hS : MeasurableSet S)
    (hS_bdd : Bornology.IsBounded S) {a b c d : ℝ × ℝ → ℝ}
    (ha : Continuous a) (hb : Continuous b) (hc : Continuous c) (hd : Continuous d) :
    ∫ p in S, (a p + b p + c p + d p) ^ 2 ≤
      4 * ((∫ p in S, a p ^ 2) + (∫ p in S, b p ^ 2) +
        (∫ p in S, c p ^ 2) + ∫ p in S, d p ^ 2) := by
  let g : Fin 4 → ℝ × ℝ → ℝ := fun | 0 => a | 1 => b | 2 => c | 3 => d
  have hg : ∀ i ∈ Finset.univ, Continuous (g i) := fun i _ ↦ by
    fin_cases i <;> assumption
  have hsum := setIntegral_sq_sum_le_sdb Finset.univ hS hS_bdd hg
  simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat, Fin.sum_univ_four, g] at hsum
  exact hsum

private lemma setIntegral_six_sum_sq_le_sdb {S : Set (ℝ × ℝ)} (hS : MeasurableSet S)
    (hS_bdd : Bornology.IsBounded S) {a b c d e f : ℝ × ℝ → ℝ}
    (ha : Continuous a) (hb : Continuous b) (hc : Continuous c)
    (hd : Continuous d) (he : Continuous e) (hf : Continuous f) :
    ∫ p in S, (a p + b p + c p + d p + e p + f p) ^ 2 ≤
      6 * ((∫ p in S, a p ^ 2) + (∫ p in S, b p ^ 2) + (∫ p in S, c p ^ 2) +
        (∫ p in S, d p ^ 2) + (∫ p in S, e p ^ 2) + ∫ p in S, f p ^ 2) := by
  let g : Fin 6 → ℝ × ℝ → ℝ :=
    fun | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e | 5 => f
  have hg : ∀ i ∈ Finset.univ, Continuous (g i) := fun i _ ↦ by
    fin_cases i <;> assumption
  have hsum := setIntegral_sq_sum_le_sdb Finset.univ hS hS_bdd hg
  simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat, Fin.sum_univ_six, g] at hsum
  exact hsum

private lemma integral_sq_nonneg_sdb {S : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} :
    0 ≤ ∫ p in S, f p ^ 2 := by
  by_cases h : IntegrableOn (fun p ↦ f p ^ 2) S
  · exact integral_nonneg fun _ ↦ sq_nonneg _
  · rw [integral_undef h]

private lemma collar_mod_period_sdb {L : ℝ} (hL : 0 < L) (θ : ℝ) :
    ∃ k : ℤ, θ - (k : ℝ) * L ∈ Ico 0 L :=
  ⟨⌊θ / L⌋, by
    linarith only [(le_div_iff₀ hL).mp (Int.floor_le (θ / L))],
    by linarith only [(div_lt_iff₀ hL).mp (Int.lt_floor_add_one (θ / L))]⟩

private lemma exists_collar_laplacian_coeffs {X Y : ℝ → ℝ}
    (hX_cd : ContDiff ℝ (⊤ : ℕ∞) X) (hY_cd : ContDiff ℝ (⊤ : ℕ∞) Y) :
    let jInv : ℝ × ℝ → ℝ := fun p ↦ (safeCollarJac X Y p)⁻¹
    let a : ℝ × ℝ → ℝ := fun p ↦ jInv p ^ 2
    let c1 : ℝ × ℝ → ℝ := fun p ↦ collarCurvature X Y p.2 * jInv p
    let c3 : ℝ × ℝ → ℝ := fun p ↦ p.1 * deriv (collarCurvature X Y) p.2 * jInv p ^ 3
    ContDiff ℝ (⊤ : ℕ∞) a ∧ ContDiff ℝ (⊤ : ℕ∞) c1 ∧ ContDiff ℝ (⊤ : ℕ∞) c3 :=
  have hκ_cd := contDiff_collarCurvature_sdb hX_cd hY_cd
  have hjInv_cd := contDiff_inv_safeCollarJac hX_cd hY_cd
  ⟨hjInv_cd.pow 2, (hκ_cd.comp contDiff_snd).mul hjInv_cd,
    (contDiff_fst.mul ((contDiff_deriv_sdb hκ_cd).comp contDiff_snd)).mul (hjInv_cd.pow 3)⟩

private def multiIdxFinset (k : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (k + 1)) ×ˢ (Finset.range (k + 1))).filter (fun p ↦ p.1 + p.2 ≤ k)

private lemma sum_multiIdxFinset_eq (k : ℕ) (f : ℕ → ℕ → ℝ) :
    ∑ p ∈ multiIdxFinset k, f p.1 p.2 =
      ∑ α₁ ∈ Finset.range (k + 1), ∑ α₂ ∈ Finset.range (k + 1 - α₁), f α₁ α₂ := by
  rw [multiIdxFinset, Finset.sum_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun α₁ hα₁ ↦ ?_
  have hα₁_le : α₁ ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hα₁)
  rw [← Finset.sum_filter]
  exact Finset.sum_congr (by ext α₂; simp only [Finset.mem_filter, Finset.mem_range]; omega)
    fun _ _ ↦ rfl

private lemma collar_double_sum_nonneg (d : ℕ) (f : ℕ → ℕ → ℝ) (hf : ∀ m q, 0 ≤ f m q) :
    0 ≤ ∑ m ∈ Finset.range (d + 1), ∑ q ∈ Finset.range (d + 1 - m), f m q :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hf _ _

private lemma collar_single_le_double_sum {d m q : ℕ} (hmq : m + q ≤ d) {f : ℕ → ℕ → ℝ}
    (hf : ∀ a b, 0 ≤ f a b) :
    f m q ≤ ∑ a ∈ Finset.range (d + 1), ∑ b ∈ Finset.range (d + 1 - a), f a b :=
  (Finset.single_le_sum (f := fun b ↦ f m b) (fun b _ ↦ hf m b)
    (Finset.mem_range.mpr (by omega))).trans
    (Finset.single_le_sum (f := fun a ↦ ∑ b ∈ Finset.range (d + 1 - a), f a b)
      (fun a _ ↦ Finset.sum_nonneg fun b _ ↦ hf a b) (Finset.mem_range.mpr (by omega)))

private lemma collar_double_sum_mono {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) {f : ℕ → ℕ → ℝ}
    (hf : ∀ m q, 0 ≤ f m q) :
    ∑ m ∈ Finset.range (d₁ + 1), ∑ q ∈ Finset.range (d₁ + 1 - m), f m q ≤
      ∑ m ∈ Finset.range (d₂ + 1), ∑ q ∈ Finset.range (d₂ + 1 - m), f m q :=
  (Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (by omega)) (fun _ _ _ ↦ hf _ _)).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
      (fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hf _ _))

private lemma setIntegral_sq_le_of_abs_sum_multiIdx {S : Set (ℝ × ℝ)} (hS : MeasurableSet S)
    (hS_bdd : Bornology.IsBounded S) (k : ℕ) {f : ℝ × ℝ → ℝ} (hf : Continuous f)
    {g : ℕ → ℕ → ℝ × ℝ → ℝ} (hg : ∀ a b, Continuous (g a b)) {C : ℝ} (_hC : 0 ≤ C)
    (hpt : ∀ p ∈ S, |f p| ≤
      C * ∑ a ∈ Finset.range (k + 1), ∑ b ∈ Finset.range (k + 1 - a), |g a b p|) :
    ∫ p in S, f p ^ 2 ≤
      C ^ 2 * max ((multiIdxFinset k).card : ℝ) 1 *
        ∑ a ∈ Finset.range (k + 1), ∑ b ∈ Finset.range (k + 1 - a), ∫ p in S, g a b p ^ 2 := by
  let N_c : ℝ := (multiIdxFinset k).card
  have hpt_sq : ∀ p ∈ S, f p ^ 2 ≤
      C ^ 2 * N_c * ∑ α ∈ multiIdxFinset k, g α.1 α.2 p ^ 2 := fun p hp ↦ by
    have habs := hpt p hp
    rw [← sum_multiIdxFinset_eq k] at habs
    have hsq1 : f p ^ 2 ≤ (C * ∑ α ∈ multiIdxFinset k, |g α.1 α.2 p|) ^ 2 := by
      rw [← sq_abs (f p)]; exact sq_le_sq' (by linarith [abs_nonneg (f p)]) habs
    have hcs := sq_sum_le_card_mul_sum_sq (s := multiIdxFinset k) (f := fun α ↦ |g α.1 α.2 p|)
    simp only [sq_abs] at hcs
    calc f p ^ 2 ≤ C ^ 2 * (∑ α ∈ multiIdxFinset k, |g α.1 α.2 p|) ^ 2 := by nlinarith [hsq1]
      _ ≤ C ^ 2 * (N_c * ∑ α ∈ multiIdxFinset k, g α.1 α.2 p ^ 2) :=
          mul_le_mul_of_nonneg_left hcs (sq_nonneg C)
      _ = _ := by ring
  have hR_cont : Continuous (fun p ↦ C ^ 2 * N_c * ∑ α ∈ multiIdxFinset k, g α.1 α.2 p ^ 2) :=
    continuous_const.mul (continuous_finsetSum_sdb _ fun α _ ↦ (hg α.1 α.2).pow 2)
  have hmono := setIntegral_mono_on (integrableOn_sq_sdb hS_bdd hf)
    (cont_integrableOn_of_isBounded hS_bdd hR_cont) hS hpt_sq
  have hint : ∀ α ∈ multiIdxFinset k, IntegrableOn (fun p ↦ g α.1 α.2 p ^ 2) S := fun α _ ↦
    integrableOn_sq_sdb hS_bdd (hg α.1 α.2)
  rw [integral_const_mul, MeasureTheory.integral_finsetSum _ hint,
    sum_multiIdxFinset_eq k (fun a b ↦ ∫ p in S, g a b p ^ 2)] at hmono
  have hsum_nn := collar_double_sum_nonneg k (fun a b ↦ ∫ p in S, g a b p ^ 2)
    (fun _ _ ↦ integral_sq_nonneg_sdb)
  exact hmono.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (le_max_left _ _) (sq_nonneg C)) hsum_nn)

private lemma exists_collar_strip_forward_l2_bound {Ω : Set (ℝ × ℝ)}
    (hΩ_bdd : Bornology.IsBounded Ω) {L ρ₀ : ℝ} {X Y χ : ℝ → ℝ}
    (hcol : IsAnalyticCollarExtension2D Ω L ρ₀ X Y χ) (k : ℕ) :
    ∃ C > 0, ∀ g : ℝ × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) g → ∀ m q : ℕ, m + q ≤ k →
      ∫ p in Ioo 0 (2 * ρ₀ / 3) ×ˢ Ico 0 L,
          planarIteratedPartial m q (g ∘ boundaryCollarMap2D X Y) p.1 p.2 ^ 2 ≤
        C * ∑ α₁ ∈ Finset.range (k + 1), ∑ α₂ ∈ Finset.range (k + 1 - α₁),
          ∫ pt in Ω, planarIteratedPartial α₁ α₂ g pt.1 pt.2 ^ 2 := by
  let ψ := boundaryCollarMap2D X Y
  have hcol' := isAnalyticCollarExtension2D_iff.mp hcol
  have hchart := isBoundaryCollarChart2D_iff.mp hcol'.1
  have hρ₀ : 0 < ρ₀ := hchart.2.1
  have hψ_cd := contDiff_boundaryCollarMap2D hchart.2.2.2.2.1 hchart.2.2.2.2.2.1
  let Q₂ : Set (ℝ × ℝ) := Ioo 0 (2 * ρ₀ / 3) ×ˢ Ico 0 L
  have hQ₂_m : MeasurableSet Q₂ := measurableSet_Ioo.prod measurableSet_Ico
  have hQ₂_bdd : Bornology.IsBounded Q₂ :=
    (isCompact_Icc.prod isCompact_Icc : IsCompact (Icc 0 ρ₀ ×ˢ Icc 0 L)).isBounded.subset
      (Set.prod_mono (fun _ hx ↦ ⟨hx.1.le, hx.2.le.trans (by linarith)⟩) Ico_subset_Icc_self)
  have hQ₂_col : Ioo 0 (2 * ρ₀ / 3) ⊆ Icc (-ρ₀) ρ₀ := fun _ hx ↦
    ⟨by linarith [hx.1, hρ₀], by linarith [hx.2, hρ₀]⟩
  have hψQ₂_sub : ψ '' Q₂ ⊆ Ω := fun _ ⟨p, hp, hpeq⟩ ↦ hpeq ▸
    hchart.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ⟨p, ⟨⟨hp.1.1, hp.1.2.le.trans (by linarith)⟩, hp.2⟩, rfl⟩
  obtain ⟨Cf, hCf, hfwd⟩ := exists_collar_chain_forward_bound hchart.1 hchart.2.2.2.2.1
    hchart.2.2.2.2.2.1 hchart.2.2.2.2.2.2.2.1 hchart.2.2.2.2.2.2.2.2.1 0 (2 * ρ₀ / 3) k
  refine ⟨2 * (Cf ^ 2 * max ((multiIdxFinset k).card : ℝ) 1), by positivity,
    fun g hg m q hmq ↦ ?_⟩
  have h1 := setIntegral_sq_le_of_abs_sum_multiIdx hQ₂_m hQ₂_bdd k
    (contDiff_planarIteratedPartial (hg.comp hψ_cd) m q).continuous
    (fun a b ↦ (contDiff_planarIteratedPartial hg a b).continuous.comp hψ_cd.continuous)
    hCf.le fun p hp ↦ hfwd g hg m q hmq p.1 ⟨hp.1.1.le, hp.1.2.le⟩ p.2
  have hcol_le : ∀ α₁ α₂ : ℕ,
      ∫ p in Q₂, planarIteratedPartial α₁ α₂ g (ψ p).1 (ψ p).2 ^ 2 ≤
        2 * ∫ pt in Ω, planarIteratedPartial α₁ α₂ g pt.1 pt.2 ^ 2 := fun α₁ α₂ ↦ by
    have hge := setIntegral_collar_image_ge
      (hchart.2.2.2.2.1.of_le (by simp)) (hchart.2.2.2.2.2.1.of_le (by simp))
      hchart.2.2.2.2.2.2.2.2.2.1 measurableSet_Ioo measurableSet_Ico
      (hcol'.2.2.2.2.1.mono (Set.prod_mono hQ₂_col Subset.rfl))
      (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (fun p hp ↦ (hcol'.2.2.1 p.1 (hQ₂_col hp.1) p.2).1)
      (fun p hp ↦ (hcol'.2.2.1 p.1 (hQ₂_col hp.1) p.2).2)
      (g := fun pt ↦ planarIteratedPartial α₁ α₂ g pt.1 pt.2 ^ 2)
      (fun _ _ ↦ sq_nonneg _) (integrableOn_sq_sdb hQ₂_bdd
        ((contDiff_planarIteratedPartial hg α₁ α₂).continuous.comp hψ_cd.continuous))
    have hsub := setIntegral_mono_set (integrableOn_sq_sdb hΩ_bdd
        (contDiff_planarIteratedPartial hg α₁ α₂).continuous)
      (ae_of_all _ fun _ ↦ sq_nonneg _) (EventuallySubset.of_subset hψQ₂_sub)
    linarith only [hge, hsub]
  have hge_sum : ∑ α₁ ∈ Finset.range (k + 1), ∑ α₂ ∈ Finset.range (k + 1 - α₁),
        ∫ p in Q₂, planarIteratedPartial α₁ α₂ g (ψ p).1 (ψ p).2 ^ 2 ≤
      2 * ∑ α₁ ∈ Finset.range (k + 1), ∑ α₂ ∈ Finset.range (k + 1 - α₁),
        ∫ pt in Ω, planarIteratedPartial α₁ α₂ g pt.1 pt.2 ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun α₁ _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun α₂ _ ↦ hcol_le α₁ α₂
  exact h1.trans ((mul_le_mul_of_nonneg_left hge_sum (by positivity)).trans_eq (by ring))

private lemma setIntegral_collar_box_le_Q₂ {L ρ₀ : ℝ} (hρ₀ : 0 < ρ₀)
    (f : ℝ × ℝ → ℝ) (hf_zero : ∀ p : ℝ × ℝ, 2 * ρ₀ / 3 ≤ p.1 → f p = 0) :
    ∫ p in Icc 0 ρ₀ ×ˢ Ico 0 L, f p ^ 2 ≤ ∫ p in Ioo 0 (2 * ρ₀ / 3) ×ˢ Ico 0 L, f p ^ 2 := by
  have hprod_eq : (Icc 0 (2 * ρ₀ / 3) ×ˢ Ico 0 L : Set (ℝ × ℝ)) =ᵐ[volume]
      Ioo 0 (2 * ρ₀ / 3) ×ˢ Ico 0 L := by
    rw [Measure.volume_eq_prod ℝ ℝ]
    exact Measure.set_prod_ae_eq Ioo_ae_eq_Icc.symm EventuallyEqSet.rfl
  have hmono1 : ∫ p in Icc 0 ρ₀ ×ˢ Ico 0 L, f p ^ 2 =
      ∫ p in Icc 0 (2 * ρ₀ / 3) ×ˢ Ico 0 L, f p ^ 2 := by
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
      (measurableSet_Icc.prod measurableSet_Ico)
      (Set.prod_mono (Icc_subset_Icc_right (by linarith)) Subset.rfl) fun p hp ↦ ?_
    have hnot : ¬ (p.1 ≤ 2 * ρ₀ / 3) := fun hle ↦ hp.2 ⟨⟨hp.1.1.1, hle⟩, hp.1.2⟩
    rw [hf_zero p (not_le.mp hnot).le, sq, mul_zero]
  rw [hmono1, setIntegral_congr_set hprod_eq]

private lemma exists_planarIteratedPartial_bound_compact {K : Set (ℝ × ℝ)}
    (hK : IsCompact K) (N : ℕ) {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    ∃ B > 0, ∀ i ≤ N, ∀ j ≤ N, ∀ p ∈ K, |planarIteratedPartial i j g p.1 p.2| ≤ B := by
  choose Bij hBij using fun p : Fin (N + 1) × Fin (N + 1) ↦
    hK.exists_bound_of_continuousOn
      (contDiff_planarIteratedPartial hg p.1 p.2).continuous.continuousOn
  refine ⟨max 1 (∑ p : Fin (N + 1) × Fin (N + 1), max (Bij p) 0), by positivity,
    fun i hi j hj p hp ↦ ?_⟩
  let jf : Fin (N + 1) × Fin (N + 1) := (⟨i, by omega⟩, ⟨j, by omega⟩)
  exact ((Real.norm_eq_abs _ ▸ hBij jf p hp).trans (le_max_left _ _)).trans
    ((Finset.single_le_sum (fun _ _ ↦ le_max_right _ _) (Finset.mem_univ jf)).trans
      (le_max_right _ _))

private lemma setIntegral_leibniz_subset_sq_le_sdb {S : Set (ℝ × ℝ)} (hS : MeasurableSet S)
    (hS_bdd : Bornology.IsBounded S) {c u : ℝ × ℝ → ℝ}
    (hc : ContDiff ℝ (⊤ : ℕ∞) c) (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    {B : ℝ} (hB : 0 < B) (d m' q : ℕ) (hmq : m' + q ≤ d + 2) (U : Finset (ℕ × ℕ))
    (hU : U ⊆ Finset.range (m' + 1) ×ˢ Finset.range (q + 1))
    (hc_bd : ∀ i ≤ m', ∀ j ≤ q, ∀ p ∈ S, |planarIteratedPartial i j c p.1 p.2| ≤ B) :
    ∫ p in S, (∑ ij ∈ U, ((m'.choose ij.1 : ℝ) * (q.choose ij.2 : ℝ)) *
        planarIteratedPartial ij.1 ij.2 c p.1 p.2 *
        planarIteratedPartial (m' - ij.1) (q - ij.2) u p.1 p.2) ^ 2 ≤
      ((d + 3 : ℝ) ^ 2 * ((2 : ℝ) ^ (d + 2) * B) ^ 2 + 1) *
        ∑ ij ∈ U, ∫ p in S, planarIteratedPartial (m' - ij.1) (q - ij.2) u p.1 p.2 ^ 2 := by
  let M : ℝ := (2 : ℝ) ^ (m' + q) * B
  let G : ℕ × ℕ → ℝ × ℝ → ℝ := fun ij p ↦
    ((m'.choose ij.1 : ℝ) * (q.choose ij.2 : ℝ)) *
      planarIteratedPartial ij.1 ij.2 c p.1 p.2 *
      planarIteratedPartial (m' - ij.1) (q - ij.2) u p.1 p.2
  have hG_cont : ∀ ij : ℕ × ℕ, Continuous (G ij) := fun ij ↦
    (continuous_const.mul (contDiff_planarIteratedPartial hc ij.1 ij.2).continuous).mul
      (contDiff_planarIteratedPartial hu (m' - ij.1) (q - ij.2)).continuous
  have h1 := setIntegral_sq_sum_le_sdb U hS hS_bdd (g := G) fun ij _ ↦ hG_cont ij
  have hcard : (U.card : ℝ) ≤ ((m' + 1) * (q + 1) : ℝ) := by
    have hcU := Finset.card_le_card hU
    rw [Finset.card_product, Finset.card_range, Finset.card_range] at hcU
    exact_mod_cast hcU
  have hterm : ∀ ij ∈ U, ∫ p in S, G ij p ^ 2 ≤
      M ^ 2 * ∫ p in S, planarIteratedPartial (m' - ij.1) (q - ij.2) u p.1 p.2 ^ 2 :=
    fun ij hij ↦ by
      have hm := Finset.mem_product.mp (hU hij)
      have hi : ij.1 ≤ m' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm.1)
      have hj : ij.2 ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm.2)
      have hch : (m'.choose ij.1 : ℝ) * (q.choose ij.2 : ℝ) ≤ (2 : ℝ) ^ (m' + q) := by
        rw [pow_add]; exact mul_le_mul (by exact_mod_cast Nat.choose_le_two_pow m' ij.1)
          (by exact_mod_cast Nat.choose_le_two_pow q ij.2) (Nat.cast_nonneg _) (by positivity)
      rw [← integral_const_mul]
      refine setIntegral_mono_on (integrableOn_sq_sdb hS_bdd (hG_cont ij))
        (cont_integrableOn_of_isBounded hS_bdd (continuous_const.mul
          ((contDiff_planarIteratedPartial hu (m' - ij.1) (q - ij.2)).continuous.pow 2)))
        hS fun p hp ↦ ?_
      let t_ij : ℝ := (m'.choose ij.1 : ℝ) * (q.choose ij.2 : ℝ) *
        planarIteratedPartial ij.1 ij.2 c p.1 p.2
      have habs : |t_ij| ≤ M := by
        dsimp only [t_ij]
        rw [abs_mul, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
        exact mul_le_mul hch (hc_bd ij.1 hi ij.2 hj p hp) (abs_nonneg _) (by positivity)
      have hsq : t_ij ^ 2 ≤ M ^ 2 :=
        (sq_abs t_ij).symm ▸ sq_le_sq' (by linarith [abs_nonneg t_ij]) habs
      dsimp only [G]; rw [mul_pow]
      exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
  have h2 := (Finset.sum_le_sum hterm).trans_eq (Finset.mul_sum _ _ _).symm
  have hM2 : M ^ 2 ≤ ((2 : ℝ) ^ (d + 2) * B) ^ 2 := pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hmq) hB.le) 2
  have h1' : (m' + 1 : ℝ) ≤ d + 3 := by exact_mod_cast (by omega : m' + 1 ≤ d + 3)
  have h2' : (q + 1 : ℝ) ≤ d + 3 := by exact_mod_cast (by omega : q + 1 ≤ d + 3)
  have hcm : (U.card : ℝ) ≤ (d + 3 : ℝ) ^ 2 :=
    hcard.trans ((mul_le_mul h1' h2' (by positivity) (by positivity)).trans_eq (sq _).symm)
  have hcoeff : (U.card : ℝ) * M ^ 2 ≤ (d + 3 : ℝ) ^ 2 * ((2 : ℝ) ^ (d + 2) * B) ^ 2 + 1 :=
    (mul_le_mul hcm hM2 (sq_nonneg M) (by positivity)).trans (le_add_of_nonneg_right zero_le_one)
  have hsum_u : 0 ≤ ∑ ij ∈ U,
      ∫ p in S, planarIteratedPartial (m' - ij.1) (q - ij.2) u p.1 p.2 ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ integral_sq_nonneg_sdb
  exact (h1.trans ((mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)).trans_eq
    (by ring))).trans (mul_le_mul_of_nonneg_right hcoeff hsum_u)

private lemma setIntegral_leibniz_comp_le_sdb {S : Set (ℝ × ℝ)} (hS : MeasurableSet S)
    (hS_bdd : Bornology.IsBounded S) {c vCol : ℝ × ℝ → ℝ}
    (hc : ContDiff ℝ (⊤ : ℕ∞) c) (hv : ContDiff ℝ (⊤ : ℕ∞) vCol)
    {B Mv : ℝ} (hB : 0 < B) (hMv : 0 ≤ Mv) (d m' q u₁ u₂ : ℕ) (hmq : m' + q ≤ d + 2)
    (hc_bd : ∀ i ≤ m', ∀ j ≤ q, ∀ p ∈ S, |planarIteratedPartial i j c p.1 p.2| ≤ B)
    (hv_bd : ∀ i ≤ m', ∀ j ≤ q,
      ∫ p in S, planarIteratedPartial (u₁ + (m' - i)) (u₂ + (q - j)) vCol p.1 p.2 ^ 2 ≤ Mv) :
    ∫ p in S, planarIteratedPartial m' q
        (fun z ↦ c z * planarIteratedPartial u₁ u₂ vCol z.1 z.2) p.1 p.2 ^ 2 ≤
      ((d + 3 : ℝ) ^ 2 * ((2 : ℝ) ^ (d + 2) * B) ^ 2 + 1) * (d + 3 : ℝ) ^ 2 * Mv := by
  let u : ℝ × ℝ → ℝ := fun z ↦ planarIteratedPartial u₁ u₂ vCol z.1 z.2
  have hu := contDiff_planarIteratedPartial hv u₁ u₂
  let T := Finset.range (m' + 1) ×ˢ Finset.range (q + 1)
  have hfun : ∫ p in S, planarIteratedPartial m' q (fun z ↦ c z * u z) p.1 p.2 ^ 2 =
      ∫ p in S, (∑ ij ∈ T, ((m'.choose ij.1 : ℝ) * (q.choose ij.2 : ℝ)) *
        planarIteratedPartial ij.1 ij.2 c p.1 p.2 *
        planarIteratedPartial (m' - ij.1) (q - ij.2) u p.1 p.2) ^ 2 :=
    setIntegral_congr_fun hS fun p _ ↦ by
      rw [planarIteratedPartial_fun_mul hc hu m' q p.1 p.2, Finset.sum_product]
  have hle := setIntegral_leibniz_subset_sq_le_sdb hS hS_bdd hc hu hB d m' q hmq T
    Subset.rfl hc_bd
  have hsum : ∑ ij ∈ T, ∫ p in S, planarIteratedPartial (m' - ij.1) (q - ij.2) u p.1 p.2 ^ 2 ≤
      (d + 3 : ℝ) ^ 2 * Mv := by
    have hterm : ∀ ij ∈ T,
        ∫ p in S, planarIteratedPartial (m' - ij.1) (q - ij.2) u p.1 p.2 ^ 2 ≤ Mv :=
      fun ij hij ↦ by
        have hp := Finset.mem_product.mp hij
        have heq : ∫ p in S, planarIteratedPartial (m' - ij.1) (q - ij.2) u p.1 p.2 ^ 2 =
            ∫ p in S, planarIteratedPartial
              (u₁ + (m' - ij.1)) (u₂ + (q - ij.2)) vCol p.1 p.2 ^ 2 :=
          setIntegral_congr_fun hS fun p _ ↦ by
            rw [planarIteratedPartial_comp_sdb hv (m' - ij.1) (q - ij.2) u₁ u₂ p.1 p.2]
        exact heq ▸ hv_bd ij.1 (Nat.lt_succ_iff.mp (Finset.mem_range.mp hp.1))
          ij.2 (Nat.lt_succ_iff.mp (Finset.mem_range.mp hp.2))
    have h1' : ((m' + 1 : ℕ) : ℝ) ≤ (d + 3 : ℝ) := by exact_mod_cast (by omega : m' + 1 ≤ d + 3)
    have h2' : ((q + 1 : ℕ) : ℝ) ≤ (d + 3 : ℝ) := by exact_mod_cast (by omega : q + 1 ≤ d + 3)
    have hcard : (T.card : ℝ) ≤ (d + 3 : ℝ) ^ 2 := by
      rw [Finset.card_product, Finset.card_range, Finset.card_range, Nat.cast_mul, sq]
      exact mul_le_mul h1' h2' (by positivity) (by positivity)
    exact (Finset.sum_le_sum hterm).trans (by
      simp only [Finset.sum_const, nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right hcard hMv)
  exact hfun ▸ hle.trans ((mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by ring))

private lemma setIntegral_leibniz_tail_comp_le_sdb {S : Set (ℝ × ℝ)} (hS : MeasurableSet S)
    (hS_bdd : Bornology.IsBounded S) {c vCol : ℝ × ℝ → ℝ}
    (hc : ContDiff ℝ (⊤ : ℕ∞) c) (hv : ContDiff ℝ (⊤ : ℕ∞) vCol)
    {B Mv : ℝ} (hB : 0 < B) (hMv : 0 ≤ Mv) (d m' q u₁ u₂ : ℕ) (hmq : m' + q ≤ d + 2)
    (hc_bd : ∀ i ≤ m', ∀ j ≤ q, ∀ p ∈ S, |planarIteratedPartial i j c p.1 p.2| ≤ B)
    (hv_bd : ∀ i ≤ m', ∀ j ≤ q, ¬ (i = 0 ∧ j = 0) →
      ∫ p in S, planarIteratedPartial (u₁ + (m' - i)) (u₂ + (q - j)) vCol p.1 p.2 ^ 2 ≤ Mv) :
    ∫ p in S, (planarIteratedPartial m' q
          (fun z ↦ c z * planarIteratedPartial u₁ u₂ vCol z.1 z.2) p.1 p.2 -
        c p * planarIteratedPartial (u₁ + m') (u₂ + q) vCol p.1 p.2) ^ 2 ≤
      ((d + 3 : ℝ) ^ 2 * ((2 : ℝ) ^ (d + 2) * B) ^ 2 + 1) * (d + 3 : ℝ) ^ 2 * Mv := by
  let u : ℝ × ℝ → ℝ := fun z ↦ planarIteratedPartial u₁ u₂ vCol z.1 z.2
  have hu := contDiff_planarIteratedPartial hv u₁ u₂
  let T := Finset.range (m' + 1) ×ˢ Finset.range (q + 1)
  let U := T.erase (0, 0)
  have h00 : (0, 0) ∈ T := by simp [T]
  have hfun : ∫ p in S, (planarIteratedPartial m' q (fun z ↦ c z * u z) p.1 p.2 -
        c p * planarIteratedPartial (u₁ + m') (u₂ + q) vCol p.1 p.2) ^ 2 =
      ∫ p in S, (∑ ij ∈ U, ((m'.choose ij.1 : ℝ) * (q.choose ij.2 : ℝ)) *
        planarIteratedPartial ij.1 ij.2 c p.1 p.2 *
        planarIteratedPartial (m' - ij.1) (q - ij.2) u p.1 p.2) ^ 2 :=
    setIntegral_congr_fun hS fun p _ ↦ by
      congr 1
      rw [planarIteratedPartial_fun_mul hc hu m' q p.1 p.2, ← Finset.sum_product',
        ← Finset.add_sum_erase T _ h00, Nat.sub_zero, Nat.sub_zero,
        planarIteratedPartial_comp_sdb hv m' q u₁ u₂ p.1 p.2]
      dsimp only [U, u]
      simp only [planarIteratedPartial_zero_zero, Nat.choose_zero_right, Nat.cast_one, one_mul]
      ring
  have hle := setIntegral_leibniz_subset_sq_le_sdb hS hS_bdd hc hu hB d m' q hmq U
    (Finset.erase_subset _ _) hc_bd
  have hsum : ∑ ij ∈ U, ∫ p in S, planarIteratedPartial (m' - ij.1) (q - ij.2) u p.1 p.2 ^ 2 ≤
      (d + 3 : ℝ) ^ 2 * Mv := by
    have hterm : ∀ ij ∈ U,
        ∫ p in S, planarIteratedPartial (m' - ij.1) (q - ij.2) u p.1 p.2 ^ 2 ≤ Mv :=
      fun ij hij ↦ by
        have hp := Finset.mem_product.mp (Finset.mem_of_mem_erase hij)
        have hne : ¬ (ij.1 = 0 ∧ ij.2 = 0) := fun ⟨h1, h2⟩ ↦
          (Finset.mem_erase.mp hij).1 (Prod.ext h1 h2)
        have heq : ∫ p in S, planarIteratedPartial (m' - ij.1) (q - ij.2) u p.1 p.2 ^ 2 =
            ∫ p in S, planarIteratedPartial
              (u₁ + (m' - ij.1)) (u₂ + (q - ij.2)) vCol p.1 p.2 ^ 2 :=
          setIntegral_congr_fun hS fun p _ ↦ by
            rw [planarIteratedPartial_comp_sdb hv (m' - ij.1) (q - ij.2) u₁ u₂ p.1 p.2]
        exact heq ▸ hv_bd ij.1 (Nat.lt_succ_iff.mp (Finset.mem_range.mp hp.1))
          ij.2 (Nat.lt_succ_iff.mp (Finset.mem_range.mp hp.2)) hne
    have h1' : ((m' + 1 : ℕ) : ℝ) ≤ (d + 3 : ℝ) := by exact_mod_cast (by omega : m' + 1 ≤ d + 3)
    have h2' : ((q + 1 : ℕ) : ℝ) ≤ (d + 3 : ℝ) := by exact_mod_cast (by omega : q + 1 ≤ d + 3)
    have hcard : (U.card : ℝ) ≤ (d + 3 : ℝ) ^ 2 := by
      have hcU := Finset.card_le_card (Finset.erase_subset (0, 0) T)
      rw [Finset.card_product, Finset.card_range, Finset.card_range] at hcU
      exact (Nat.cast_le.mpr hcU).trans (by
        rw [Nat.cast_mul, sq]; exact mul_le_mul h1' h2' (by positivity) (by positivity))
    exact (Finset.sum_le_sum hterm).trans (by
      simp only [Finset.sum_const, nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right hcard hMv)
  exact hfun ▸ hle.trans ((mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by ring))

private lemma setIntegral_cutoff_mul_sq_le_sdb {S : Set (ℝ × ℝ)} (hS : MeasurableSet S)
    (hS_bdd : Bornology.IsBounded S) {χ : ℝ → ℝ} (hχ_cd : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hχ_bd : ∀ r, 0 ≤ χ r ∧ χ r ≤ 1) {g : ℝ × ℝ → ℝ} (hg : Continuous g) :
    ∫ p in S, (χ p.1 * g p) ^ 2 ≤ ∫ p in S, g p ^ 2 := by
  refine setIntegral_mono_on
    (integrableOn_sq_sdb hS_bdd ((hχ_cd.continuous.comp continuous_fst).mul hg))
    (integrableOn_sq_sdb hS_bdd hg) hS fun p _ ↦ ?_
  have h1 := hχ_bd p.1; rw [mul_pow]; exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith)

private lemma setIntegral_cutoff_leibniz_comp_le_sdb {S : Set (ℝ × ℝ)} (hS : MeasurableSet S)
    (hS_bdd : Bornology.IsBounded S) {χ : ℝ → ℝ} (hχ_cd : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hχ_bd : ∀ r, 0 ≤ χ r ∧ χ r ≤ 1) {c vCol : ℝ × ℝ → ℝ}
    (hc : ContDiff ℝ (⊤ : ℕ∞) c) (hv : ContDiff ℝ (⊤ : ℕ∞) vCol)
    {B Mv : ℝ} (hB : 0 < B) (hMv : 0 ≤ Mv) (d m' q u₁ u₂ : ℕ) (hmq : m' + q ≤ d + 2)
    (hc_bd : ∀ i ≤ m', ∀ j ≤ q, ∀ p ∈ S, |planarIteratedPartial i j c p.1 p.2| ≤ B)
    (hv_bd : ∀ i ≤ m', ∀ j ≤ q,
      ∫ p in S, planarIteratedPartial (u₁ + (m' - i)) (u₂ + (q - j)) vCol p.1 p.2 ^ 2 ≤ Mv) :
    ∫ p in S, (χ p.1 * planarIteratedPartial m' q
        (fun z ↦ c z * planarIteratedPartial u₁ u₂ vCol z.1 z.2) p.1 p.2) ^ 2 ≤
      ((d + 3 : ℝ) ^ 2 * ((2 : ℝ) ^ (d + 2) * B) ^ 2 + 1) * (d + 3 : ℝ) ^ 2 * Mv :=
  (setIntegral_cutoff_mul_sq_le_sdb hS hS_bdd hχ_cd hχ_bd
    (contDiff_planarIteratedPartial (hc.mul (contDiff_planarIteratedPartial hv u₁ u₂))
      m' q).continuous).trans
    (setIntegral_leibniz_comp_le_sdb hS hS_bdd hc hv hB hMv d m' q u₁ u₂ hmq hc_bd hv_bd)

private lemma collar_cutoff_iteratedDeriv_zero_of_ge {ρ₀ : ℝ} {χ : ℝ → ℝ}
    (hχ_cd : ContDiff ℝ (⊤ : ℕ∞) χ) (hχ_zero : ∀ r, 2 * ρ₀ / 3 ≤ r → χ r = 0)
    {ρ : ℝ} (hρ : 2 * ρ₀ / 3 ≤ ρ) (k : ℕ) : iteratedDeriv k χ ρ = 0 := by
  by_cases hgt : 2 * ρ₀ / 3 < ρ
  · have hev : χ =ᶠ[𝓝 ρ] fun _ ↦ (0 : ℝ) :=
      Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun r hr ↦ hχ_zero r (le_of_lt hr)
    rw [(hev.iteratedDeriv k).eq_of_nhds]; simp
  · have heq : ρ = 2 * ρ₀ / 3 := le_antisymm (not_lt.mp hgt) hρ
    subst heq
    have hlim1 : Tendsto (iteratedDeriv k χ) (𝓝[>] (2 * ρ₀ / 3))
        (𝓝 (iteratedDeriv k χ (2 * ρ₀ / 3))) :=
      (hχ_cd.continuous_iteratedDeriv k
        (nat_le_top_enat_sdb k)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hlim0 : Tendsto (iteratedDeriv k χ) (𝓝[>] (2 * ρ₀ / 3)) (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with r hr
      have hev : χ =ᶠ[𝓝 r] fun _ ↦ (0 : ℝ) :=
        Filter.eventually_of_mem (Ioi_mem_nhds hr) fun s hs ↦ hχ_zero s (le_of_lt hs)
      rw [(hev.iteratedDeriv k).eq_of_nhds]; simp
    exact tendsto_nhds_unique hlim1 hlim0

private lemma collar_cutoff_mul_partial_zero_of_ge {ρ₀ : ℝ} {χ : ℝ → ℝ}
    (hχ_cd : ContDiff ℝ (⊤ : ℕ∞) χ) (hχ_zero : ∀ r, 2 * ρ₀ / 3 ≤ r → χ r = 0)
    {u : ℝ × ℝ → ℝ} (hu_cd : ContDiff ℝ (⊤ : ℕ∞) u) (m q : ℕ) {p : ℝ × ℝ}
    (hp : 2 * ρ₀ / 3 ≤ p.1) :
    planarIteratedPartial m q (fun z ↦ χ z.1 * u z) p.1 p.2 = 0 := by
  have heq : (fun z : ℝ × ℝ ↦ χ z.1 * u z) = fun z ↦ (χ ∘ Prod.fst) z * u z := rfl
  rw [heq, planarIteratedPartial_fun_mul (hχ_cd.comp contDiff_fst) hu_cd m q p.1 p.2]
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
  have hz : planarIteratedPartial i j (χ ∘ Prod.fst) p.1 p.2 = 0 := by
    cases j with
    | zero =>
        simp only [planarIteratedPartial_def, iteratedDeriv_zero, Function.comp_apply]
        exact collar_cutoff_iteratedDeriv_zero_of_ge hχ_cd hχ_zero hp i
    | succ j' => exact planarIteratedPartial_fst_zero i (Nat.succ_pos j') p.1 p.2
  rw [hz]; ring

private lemma collar_cutoff_mul_partial_eq_of_lt {ρ₀ : ℝ} {χ : ℝ → ℝ}
    (hχ_one : ∀ r, r ≤ ρ₀ / 3 → χ r = 1) {u : ℝ × ℝ → ℝ} (m q : ℕ) {p : ℝ × ℝ}
    (hp : p.1 < ρ₀ / 3) :
    planarIteratedPartial m q (fun z ↦ χ z.1 * u z) p.1 p.2 =
      planarIteratedPartial m q u p.1 p.2 := by
  rw [planarIteratedPartial_def, planarIteratedPartial_def]
  have hev : (fun s ↦ iteratedDeriv q (fun t ↦ χ s * u (s, t)) p.2) =ᶠ[𝓝 p.1]
      fun s ↦ iteratedDeriv q (fun t ↦ u (s, t)) p.2 := by
    filter_upwards [Iio_mem_nhds hp] with s hs; simp [hχ_one s (le_of_lt hs)]
  exact (hev.iteratedDeriv m).eq_of_nhds

private lemma collar_step_const_ineq
    {Cf_lap Cf_v Kl D C_base A_step : ℝ} (m' : ℕ)
    (hCf_lap : 0 < Cf_lap) (hCf_v : 0 < Cf_v) (hKD : 1 ≤ Kl * D)
    (hCbase : 0 ≤ C_base) (hA_ge2 : 2 ≤ A_step)
    (hA_def : A_step = 1 + 4 * (1 + 3 * Kl * D) * (Cf_v + Cf_lap + 1)) :
    let Kbase := A_step ^ m' * (C_base + Cf_v + Cf_lap + 1)
    let M1 := Kbase + Cf_v
    4 * (Cf_lap + Kl * D * M1 + Kl * D * Cf_v + Kl * D * Cf_v) ≤
      A_step ^ (m' + 2) * (C_base + Cf_v + Cf_lap + 1) := by
  intro Kbase M1
  have hAm' : 1 ≤ A_step ^ m' := one_le_pow₀ (by linarith only [hA_ge2])
  have hC1 : 1 ≤ C_base + Cf_v + Cf_lap + 1 := by
    linarith only [hCbase, hCf_v, hCf_lap]
  have hbase : 1 ≤ Kbase := one_le_mul_of_one_le_of_one_le hAm' hC1
  have h1a : Cf_lap ≤ 1 * (Cf_v + Cf_lap + 1) := by linarith only [hCf_v, hCf_lap]
  have h1b : 3 * Kl * D * Cf_v ≤ (3 * Kl * D) * (Cf_v + Cf_lap + 1) :=
    mul_le_mul_of_nonneg_left (by linarith only [hCf_lap]) (by linarith only [hKD])
  have h1 : 4 * (Cf_lap + 3 * Kl * D * Cf_v) ≤
      4 * (1 + 3 * Kl * D) * (Cf_v + Cf_lap + 1) := by linarith only [h1a, h1b]
  have hstep1 : 4 * (Cf_lap + 3 * Kl * D * Cf_v) ≤ A_step * Kbase := by
    have hleA : 4 * (1 + 3 * Kl * D) * (Cf_v + Cf_lap + 1) ≤ A_step := by
      rw [hA_def]; linarith only
    exact h1.trans ((hleA.trans_eq (mul_one A_step).symm).trans
      (mul_le_mul_of_nonneg_left hbase (by linarith only [hA_ge2])))
  have hstep2 : 4 * Kl * D * Kbase ≤ A_step * Kbase := by
    have hKL_le : 4 * Kl * D ≤ A_step := by
      have hle1 : Kl * D ≤ 1 + 3 * Kl * D := by linarith only [hKD]
      have hle2 : 1 ≤ Cf_v + Cf_lap + 1 := by linarith only [hCf_v, hCf_lap]
      have hmul : Kl * D ≤ (1 + 3 * Kl * D) * (Cf_v + Cf_lap + 1) :=
        hle1.trans (le_mul_of_one_le_right (by linarith only [hKD]) hle2)
      rw [hA_def]; linarith only [hmul]
    exact mul_le_mul_of_nonneg_right hKL_le (by positivity)
  have htwo : 2 * (A_step * Kbase) ≤ A_step * (A_step * Kbase) :=
    mul_le_mul_of_nonneg_right hA_ge2 (by positivity)
  have hrhs_eq : A_step ^ (m' + 2) * (C_base + Cf_v + Cf_lap + 1) =
      A_step * (A_step * Kbase) := by
    dsimp only [Kbase]; rw [pow_add]; ring
  have hlhs_eq : 4 * (Cf_lap + Kl * D * M1 + Kl * D * Cf_v + Kl * D * Cf_v) =
      4 * Kl * D * Kbase + 4 * (Cf_lap + 3 * Kl * D * Cf_v) := by
    dsimp only [M1]; ring
  rw [hlhs_eq, hrhs_eq]
  linarith only [hstep1, hstep2, htwo]

/-- **Higher-order collar strip shift estimate**: controls all curvilinear partial derivatives of
$v \circ \psi$ of order $\le d + 2$ on $(0, \rho_0/3) \times [0, L)$ by the $H^{d+1}(\Omega)$
norm of $v$ and the $H^d(\Omega)$ norm of $\Delta v$ whenever $v$ vanishes on $\partial\Omega$. -/
theorem exists_collar_strip_higher_order_bound {Ω : Set (ℝ × ℝ)}
    (hΩ_bdd : Bornology.IsBounded Ω) {L ρ₀ : ℝ} {X Y χ : ℝ → ℝ}
    (hcol : IsAnalyticCollarExtension2D Ω L ρ₀ X Y χ) (d : ℕ) :
    ∃ C > 0, ∀ v : ℝ × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) v → SatisfiesPlanarDirichletBC Ω v →
      ∑ m ∈ Finset.range (d + 3), ∑ q ∈ Finset.range (d + 3 - m),
        ∫ p in Ioo 0 (ρ₀ / 3) ×ˢ Ico 0 L,
          planarIteratedPartial m q (v ∘ boundaryCollarMap2D X Y) p.1 p.2 ^ 2 ≤
      C * ((∑ α₁ ∈ Finset.range (d + 2), ∑ α₂ ∈ Finset.range (d + 2 - α₁),
          ∫ pt in Ω, planarIteratedPartial α₁ α₂ v pt.1 pt.2 ^ 2) +
        ∑ β₁ ∈ Finset.range (d + 1), ∑ β₂ ∈ Finset.range (d + 1 - β₁),
          ∫ pt in Ω, planarIteratedPartial β₁ β₂ (planarLaplacian v) pt.1 pt.2 ^ 2) := by
  classical
  let ψ := boundaryCollarMap2D X Y
  have hcol' := isAnalyticCollarExtension2D_iff.mp hcol
  have hchart := isBoundaryCollarChart2D_iff.mp hcol'.1
  have hL : 0 < L := hchart.1
  have hρ₀ : 0 < ρ₀ := hchart.2.1
  have hX_cd := hchart.2.2.2.2.1
  have hY_cd := hchart.2.2.2.2.2.1
  have hχ_cd := hchart.2.2.2.2.2.2.1
  have hX_per := hchart.2.2.2.2.2.2.2.1
  have hY_per := hchart.2.2.2.2.2.2.2.2.1
  have hunit := hchart.2.2.2.2.2.2.2.2.2.1
  have hfr_eq := hchart.2.2.2.2.2.2.2.2.2.2.2.1
  have hχ_bd := hchart.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hχ_one := hchart.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hχ_zero := hchart.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hψ_cd := contDiff_boundaryCollarMap2D hX_cd hY_cd
  let jInv : ℝ × ℝ → ℝ := fun p ↦ (safeCollarJac X Y p)⁻¹
  let a : ℝ × ℝ → ℝ := fun p ↦ jInv p ^ 2
  let c1 : ℝ × ℝ → ℝ := fun p ↦ collarCurvature X Y p.2 * jInv p
  let c3 : ℝ × ℝ → ℝ := fun p ↦ p.1 * deriv (collarCurvature X Y) p.2 * jInv p ^ 3
  obtain ⟨ha_cd, hc1_cd, hc3_cd⟩ := exists_collar_laplacian_coeffs hX_cd hY_cd
  let Q₁ : Set (ℝ × ℝ) := Ioo 0 (ρ₀ / 3) ×ˢ Ico 0 L
  let Q₂ : Set (ℝ × ℝ) := Ioo 0 (2 * ρ₀ / 3) ×ˢ Ico 0 L
  let Q_box : Set (ℝ × ℝ) := Icc 0 ρ₀ ×ˢ Ico 0 L
  let K_box : Set (ℝ × ℝ) := Icc 0 ρ₀ ×ˢ Icc 0 L
  have hQ₁_m : MeasurableSet Q₁ := measurableSet_Ioo.prod measurableSet_Ico
  have hQ₂_m : MeasurableSet Q₂ := measurableSet_Ioo.prod measurableSet_Ico
  have hQbox_m : MeasurableSet Q_box := measurableSet_Icc.prod measurableSet_Ico
  have hK_cpt : IsCompact K_box := isCompact_Icc.prod isCompact_Icc
  have hQ₁_bdd : Bornology.IsBounded Q₁ := hK_cpt.isBounded.subset
    (Set.prod_mono (fun _ hx ↦ ⟨hx.1.le, hx.2.le.trans (by linarith)⟩) Ico_subset_Icc_self)
  have hQ₂_bdd : Bornology.IsBounded Q₂ := hK_cpt.isBounded.subset
    (Set.prod_mono (fun _ hx ↦ ⟨hx.1.le, hx.2.le.trans (by linarith)⟩) Ico_subset_Icc_self)
  have hQbox_bdd : Bornology.IsBounded Q_box :=
    hK_cpt.isBounded.subset (Set.prod_mono Subset.rfl Ico_subset_Icc_self)
  have hQ₁_sub_Q₂ : Q₁ ⊆ Q₂ := Set.prod_mono (Ioo_subset_Ioo_right (by linarith)) Subset.rfl
  have hQ₂_sub_K : Q₂ ⊆ K_box :=
    Set.prod_mono (fun _ hx ↦ ⟨hx.1.le, hx.2.le.trans (by linarith)⟩) Ico_subset_Icc_self
  obtain ⟨Cbox, hCbox, hbox⟩ := exists_collar_box_h2_bound hcol
  obtain ⟨Cf_v, hCf_v, hfwd_v⟩ := exists_collar_strip_forward_l2_bound hΩ_bdd hcol (d + 1)
  obtain ⟨Cf_lap, hCf_lap, hfwd_lap⟩ := exists_collar_strip_forward_l2_bound hΩ_bdd hcol d
  let χ₂ : ℝ × ℝ → ℝ := fun p ↦ χ p.1
  have hχ₂_cd : ContDiff ℝ (⊤ : ℕ∞) χ₂ := hχ_cd.comp contDiff_fst
  obtain ⟨Bχ, hBχ, hBχ_bd⟩ := exists_planarIteratedPartial_bound_compact hK_cpt (d + 2) hχ₂_cd
  obtain ⟨Ba, _, hBa_bd⟩ := exists_planarIteratedPartial_bound_compact hK_cpt (d + 2) ha_cd
  obtain ⟨Bc1, _, hBc1_bd⟩ := exists_planarIteratedPartial_bound_compact hK_cpt (d + 2) hc1_cd
  obtain ⟨Bc3, _, hBc3_bd⟩ := exists_planarIteratedPartial_bound_compact hK_cpt (d + 2) hc3_cd
  let Bmax : ℝ := max (max Bχ Ba) (max Bc1 Bc3)
  have hBmax_pos : 0 < Bmax := lt_of_lt_of_le hBχ ((le_max_left _ _).trans (le_max_left _ _))
  have hχ_K : ∀ i ≤ d + 2, ∀ j ≤ d + 2, ∀ p ∈ Q₂,
      |planarIteratedPartial i j χ₂ p.1 p.2| ≤ Bmax := fun i hi j hj p hp ↦
    (hBχ_bd i hi j hj p (hQ₂_sub_K hp)).trans ((le_max_left _ _).trans (le_max_left _ _))
  have ha_K : ∀ i ≤ d + 2, ∀ j ≤ d + 2, ∀ p ∈ K_box,
      |planarIteratedPartial i j a p.1 p.2| ≤ Bmax := fun i hi j hj p hp ↦
    (hBa_bd i hi j hj p hp).trans ((le_max_right _ _).trans (le_max_left _ _))
  have hc1_K : ∀ i ≤ d + 2, ∀ j ≤ d + 2, ∀ p ∈ K_box,
      |planarIteratedPartial i j c1 p.1 p.2| ≤ Bmax := fun i hi j hj p hp ↦
    (hBc1_bd i hi j hj p hp).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hc3_K : ∀ i ≤ d + 2, ∀ j ≤ d + 2, ∀ p ∈ K_box,
      |planarIteratedPartial i j c3 p.1 p.2| ≤ Bmax := fun i hi j hj p hp ↦
    (hBc3_bd i hi j hj p hp).trans ((le_max_right _ _).trans (le_max_right _ _))
  let D : ℝ := (d + 3 : ℝ) ^ 2
  let Kl : ℝ := D * ((2 : ℝ) ^ (d + 2) * Bmax) ^ 2 + 1
  have hD_ge1 : 1 ≤ D := by dsimp [D]; nlinarith [show (0 : ℝ) ≤ d by positivity]
  have hKl_ge1 : 1 ≤ Kl := by
    have hnn : 0 ≤ D * ((2 : ℝ) ^ (d + 2) * Bmax) ^ 2 := by positivity
    dsimp only [Kl]; linarith only [hnn]
  have hKD : 1 ≤ Kl * D := one_le_mul_of_one_le_of_one_le hKl_ge1 hD_ge1
  obtain ⟨C_base, hC_base_eq⟩ :
      ∃ x : ℝ, x = Cbox * (8 * (1 + 5 * Kl * D) * (Cf_v + Cf_lap) + 1) := ⟨_, rfl⟩
  have hC_base_pos : 0 < C_base := by rw [hC_base_eq]; positivity
  obtain ⟨A_step, hA_step_eq⟩ :
      ∃ x : ℝ, x = 1 + 4 * (1 + 3 * Kl * D) * (Cf_v + Cf_lap + 1) := ⟨_, rfl⟩
  have hA_ge2 : 2 ≤ A_step := by
    have h1 : 1 ≤ 1 + 3 * Kl * D := by linarith only [hKD]
    have h2 : 1 ≤ Cf_v + Cf_lap + 1 := by linarith only [hCf_v, hCf_lap]
    have h3 : 1 ≤ (1 + 3 * Kl * D) * (Cf_v + Cf_lap + 1) := one_le_mul_of_one_le_of_one_le h1 h2
    rw [hA_step_eq]; linarith only [h3]
  have hA_pos : 0 < A_step := lt_of_lt_of_le (by norm_num) hA_ge2
  obtain ⟨C_high, hC_high_eq⟩ :
      ∃ x : ℝ, x = A_step ^ (d + 3) * (C_base + Cf_v + Cf_lap + 1) := ⟨_, rfl⟩
  have hC_high_pos : 0 < C_high := by rw [hC_high_eq]; positivity
  let N_tot : ℝ := ((multiIdxFinset (d + 2)).card : ℝ) + 1
  refine ⟨N_tot * (C_high + Cf_v + 1), by positivity, fun v hv hbc ↦ ?_⟩
  obtain ⟨E_rhs, hE_rhs_eq⟩ : ∃ x : ℝ, x =
      (∑ α₁ ∈ Finset.range (d + 2), ∑ α₂ ∈ Finset.range (d + 2 - α₁),
        ∫ pt in Ω, planarIteratedPartial α₁ α₂ v pt.1 pt.2 ^ 2) +
      ∑ β₁ ∈ Finset.range (d + 1), ∑ β₂ ∈ Finset.range (d + 1 - β₁),
        ∫ pt in Ω, planarIteratedPartial β₁ β₂ (planarLaplacian v) pt.1 pt.2 ^ 2 := ⟨_, rfl⟩
  have hEv_nn : 0 ≤ ∑ α₁ ∈ Finset.range (d + 2), ∑ α₂ ∈ Finset.range (d + 2 - α₁),
      ∫ pt in Ω, planarIteratedPartial α₁ α₂ v pt.1 pt.2 ^ 2 :=
    collar_double_sum_nonneg (d + 1) _ fun _ _ ↦ integral_sq_nonneg_sdb
  have hElap_nn : 0 ≤ ∑ β₁ ∈ Finset.range (d + 1), ∑ β₂ ∈ Finset.range (d + 1 - β₁),
      ∫ pt in Ω, planarIteratedPartial β₁ β₂ (planarLaplacian v) pt.1 pt.2 ^ 2 :=
    collar_double_sum_nonneg d _ fun _ _ ↦ integral_sq_nonneg_sdb
  have hErhs_nn : 0 ≤ E_rhs := by rw [hE_rhs_eq]; exact add_nonneg hEv_nn hElap_nn
  let vCol : ℝ × ℝ → ℝ := v ∘ ψ
  have hvCol_cd : ContDiff ℝ (⊤ : ℕ∞) vCol := hv.comp hψ_cd
  have hvCol_per : ∀ ρ θ : ℝ, vCol (ρ, θ + L) = vCol (ρ, θ) := fun ρ θ ↦ by
    simp [vCol, ψ, boundaryCollarMap2D_periodic_snd hX_per hY_per ρ θ]
  have hvCol_zero : ∀ θ : ℝ, vCol (0, θ) = 0 := fun θ ↦ by
    obtain ⟨k_per, hk_per⟩ := collar_mod_period_sdb hL θ
    let θ' := θ - (k_per : ℝ) * L
    have hp : Function.Periodic (fun t ↦ vCol (0, t)) L := fun t ↦ hvCol_per 0 t
    have hper_eq : vCol (0, θ') = vCol (0, θ) := by
      simpa [θ', sub_eq_add_neg, neg_mul] using hp.int_mul (-k_per) θ
    rw [← hper_eq]
    have hfr : (X θ', Y θ') ∈ frontier Ω := by rw [← hfr_eq]; exact ⟨θ', hk_per, rfl⟩
    simpa [vCol, ψ, boundaryCollarMap2D_def] using hbc (X θ', Y θ') hfr
  let lapCol : ℝ × ℝ → ℝ := planarLaplacian v ∘ ψ
  have hlapCol_cd : ContDiff ℝ (⊤ : ℕ∞) lapCol := (contDiff_planarLaplacian hv).comp hψ_cd
  have hJ_safe : ∀ ρ ∈ Ioo (-ρ₀) ρ₀, ∀ θ : ℝ, jInv (ρ, θ) = (collarJacobian X Y ρ θ)⁻¹ :=
    fun ρ hρ θ ↦ by
      have hJ := (hcol'.2.2.1 ρ ⟨hρ.1.le, hρ.2.le⟩ θ).1
      dsimp only [jInv]; rw [safeCollarJac_eq_of_ge (p := (ρ, θ)) (by linarith)]
  have hcol_pde_deriv : ∀ (m' q : ℕ) (p : ℝ × ℝ), p.1 ∈ Ioo (-ρ₀) ρ₀ →
      planarIteratedPartial (m' + 2) q vCol p.1 p.2 =
        planarIteratedPartial m' q lapCol p.1 p.2 -
          planarIteratedPartial m' q (fun z ↦ a z * planarIteratedPartial 0 2 vCol z.1 z.2)
            p.1 p.2 +
          planarIteratedPartial m' q (fun z ↦ c1 z * planarIteratedPartial 1 0 vCol z.1 z.2)
            p.1 p.2 -
          planarIteratedPartial m' q (fun z ↦ c3 z * planarIteratedPartial 0 1 vCol z.1 z.2)
            p.1 p.2 := fun m' q p hp ↦ by
    let R_rhs : ℝ × ℝ → ℝ := fun z ↦
      lapCol z - a z * planarIteratedPartial 0 2 vCol z.1 z.2 +
        c1 z * planarIteratedPartial 1 0 vCol z.1 z.2 -
        c3 z * planarIteratedPartial 0 1 vCol z.1 z.2
    have hfun_on : ∀ z : ℝ × ℝ, z.1 ∈ Ioo (-ρ₀) ρ₀ →
        planarIteratedPartial 2 0 vCol z.1 z.2 = R_rhs z := fun z hz ↦ by
      have hJ_ne : collarJacobian X Y z.1 z.2 ≠ 0 := by
        linarith [(hcol'.2.2.1 z.1 ⟨hz.1.le, hz.2.le⟩ z.2).1]
      have hlap := collar_laplacian_eq (hX_cd.of_le (by simp)) (hY_cd.of_le (by simp)) hunit
        (hv.of_le (by simp)) (ρ := z.1) (θ := z.2) hJ_ne
      have hjz : jInv z = (collarJacobian X Y z.1 z.2)⁻¹ := hJ_safe z.1 hz z.2
      dsimp only [R_rhs, vCol, lapCol, a, c1, c3, Function.comp_apply] at hlap ⊢
      rw [← planarIteratedPartial_one_zero, ← planarIteratedPartial_zero_one] at hlap
      rw [hjz]; linarith
    have hpart_eq : planarIteratedPartial m' q
        (fun z ↦ planarIteratedPartial 2 0 vCol z.1 z.2) p.1 p.2 =
        planarIteratedPartial m' q R_rhs p.1 p.2 := by
      rw [planarIteratedPartial_def, planarIteratedPartial_def]
      have hev_s :
          (fun s ↦ iteratedDeriv q (fun t ↦ planarIteratedPartial 2 0 vCol s t) p.2) =ᶠ[𝓝 p.1]
            fun s ↦ iteratedDeriv q (fun t ↦ R_rhs (s, t)) p.2 := by
        filter_upwards [isOpen_Ioo.mem_nhds hp] with s hs
        congr 1; funext t; exact hfun_on (s, t) hs
      exact (hev_s.iteratedDeriv m').eq_of_nhds
    have hcomp_20 : planarIteratedPartial m' q
        (fun z ↦ planarIteratedPartial 2 0 vCol z.1 z.2) p.1 p.2 =
        planarIteratedPartial (m' + 2) q vCol p.1 p.2 := by
      rw [planarIteratedPartial_comp_sdb hvCol_cd m' q 2 0 p.1 p.2,
        Nat.add_comm 2 m', Nat.zero_add]
    rw [← hcomp_20, hpart_eq]
    have ha02_cd := ha_cd.mul (contDiff_planarIteratedPartial hvCol_cd 0 2)
    have hc110_cd := hc1_cd.mul (contDiff_planarIteratedPartial hvCol_cd 1 0)
    have hc301_cd := hc3_cd.mul (contDiff_planarIteratedPartial hvCol_cd 0 1)
    dsimp only [R_rhs]
    rw [planarIteratedPartial_fun_sub ((hlapCol_cd.sub ha02_cd).add hc110_cd)
        hc301_cd m' q p.1 p.2,
      planarIteratedPartial_fun_add (hlapCol_cd.sub ha02_cd) hc110_cd m' q p.1 p.2,
      planarIteratedPartial_fun_sub hlapCol_cd ha02_cd m' q p.1 p.2]
  have hv_Q₂ : ∀ m q : ℕ, m + q ≤ d + 1 →
      ∫ p in Q₂, planarIteratedPartial m q vCol p.1 p.2 ^ 2 ≤ Cf_v * E_rhs := fun m q hmq ↦ by
    rw [hE_rhs_eq]
    exact (hfwd_v v hv m q hmq).trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hElap_nn)
      hCf_v.le)
  have hv_Q₁ : ∀ m q : ℕ, m + q ≤ d + 1 →
      ∫ p in Q₁, planarIteratedPartial m q vCol p.1 p.2 ^ 2 ≤ Cf_v * E_rhs := fun m q hmq ↦
    (setIntegral_mono_set (integrableOn_sq_sdb hQ₂_bdd
        (contDiff_planarIteratedPartial hvCol_cd m q).continuous)
      (ae_of_all _ fun _ ↦ sq_nonneg _) (EventuallySubset.of_subset hQ₁_sub_Q₂)).trans
      (hv_Q₂ m q hmq)
  have hlap_Q₂ : ∀ m q : ℕ, m + q ≤ d →
      ∫ p in Q₂, planarIteratedPartial m q lapCol p.1 p.2 ^ 2 ≤ Cf_lap * E_rhs := fun m q hmq ↦ by
    rw [hE_rhs_eq]
    exact (hfwd_lap (planarLaplacian v) (contDiff_planarLaplacian hv) m q hmq).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hEv_nn) hCf_lap.le)
  have hlap_Q₁ : ∀ m q : ℕ, m + q ≤ d →
      ∫ p in Q₁, planarIteratedPartial m q lapCol p.1 p.2 ^ 2 ≤ Cf_lap * E_rhs := fun m q hmq ↦
    (setIntegral_mono_set (integrableOn_sq_sdb hQ₂_bdd
        (contDiff_planarIteratedPartial hlapCol_cd m q).continuous)
      (ae_of_all _ fun _ ↦ sq_nonneg _) (EventuallySubset.of_subset hQ₁_sub_Q₂)).trans
      (hlap_Q₂ m q hmq)
  let u_d : ℝ × ℝ → ℝ := fun p ↦ planarIteratedPartial 0 d vCol p.1 p.2
  have hud_cd : ContDiff ℝ (⊤ : ℕ∞) u_d := contDiff_planarIteratedPartial hvCol_cd 0 d
  let w : ℝ × ℝ → ℝ := fun p ↦ χ p.1 * u_d p
  have hw_cd : ContDiff ℝ (⊤ : ℕ∞) w := hχ₂_cd.mul hud_cd
  have hw_per : ∀ ρ θ : ℝ, w (ρ, θ + L) = w (ρ, θ) := fun ρ θ ↦ by
    dsimp only [w, u_d]; rw [planarIteratedPartial_periodic_snd hvCol_per 0 d ρ θ]
  have hw_0 : ∀ θ : ℝ, w (0, θ) = 0 := fun θ ↦ by
    dsimp only [w, u_d]; rw [planarIteratedPartial_const_snd_zero hvCol_zero d θ, mul_zero]
  have hw_ρ₀ : ∀ θ : ℝ, w (ρ₀, θ) = 0 := fun θ ↦ by
    dsimp only [w]; rw [hχ_zero ρ₀ (by linarith), zero_mul]
  have hbox_w := hbox w hw_cd hw_per hw_0 hw_ρ₀
  have hQ₁_le_box : (∫ p in Q₁, planarIteratedPartial 2 d vCol p.1 p.2 ^ 2) +
        (∫ p in Q₁, planarIteratedPartial 1 (d + 1) vCol p.1 p.2 ^ 2) +
        (∫ p in Q₁, planarIteratedPartial 0 (d + 2) vCol p.1 p.2 ^ 2) ≤
      ∫ p in Q_box, (planarIteratedPartial 2 0 w p.1 p.2 ^ 2 +
        planarIteratedPartial 1 1 w p.1 p.2 ^ 2 +
        planarIteratedPartial 0 2 w p.1 p.2 ^ 2) := by
    have hQ₁_sub_box : Q₁ ⊆ Q_box :=
      Set.prod_mono (fun _ hx ↦ ⟨hx.1.le, hx.2.le.trans (by linarith)⟩) Subset.rfl
    have heq_on : ∫ p in Q₁, (planarIteratedPartial 2 d vCol p.1 p.2 ^ 2 +
          planarIteratedPartial 1 (d + 1) vCol p.1 p.2 ^ 2 +
          planarIteratedPartial 0 (d + 2) vCol p.1 p.2 ^ 2) =
        ∫ p in Q₁, (planarIteratedPartial 2 0 w p.1 p.2 ^ 2 +
          planarIteratedPartial 1 1 w p.1 p.2 ^ 2 +
          planarIteratedPartial 0 2 w p.1 p.2 ^ 2) :=
      setIntegral_congr_fun hQ₁_m fun p hp ↦ by
        have h20 : planarIteratedPartial 2 0 w p.1 p.2 = planarIteratedPartial 2 d vCol p.1 p.2 :=
          (collar_cutoff_mul_partial_eq_of_lt hχ_one (u := u_d) 2 0 hp.1.2).trans
            (by simpa [u_d] using planarIteratedPartial_comp_sdb hvCol_cd 2 0 0 d p.1 p.2)
        have h11 : planarIteratedPartial 1 1 w p.1 p.2 =
            planarIteratedPartial 1 (d + 1) vCol p.1 p.2 :=
          (collar_cutoff_mul_partial_eq_of_lt hχ_one (u := u_d) 1 1 hp.1.2).trans
            (by simpa [u_d, Nat.add_comm 1 d] using
              planarIteratedPartial_comp_sdb hvCol_cd 1 1 0 d p.1 p.2)
        have h02 : planarIteratedPartial 0 2 w p.1 p.2 =
            planarIteratedPartial 0 (d + 2) vCol p.1 p.2 :=
          (collar_cutoff_mul_partial_eq_of_lt hχ_one (u := u_d) 0 2 hp.1.2).trans
            (by simpa [u_d, Nat.add_comm 2 d] using
              planarIteratedPartial_comp_sdb hvCol_cd 0 2 0 d p.1 p.2)
        rw [h20, h11, h02]
    have hint1 :=
      integrableOn_sq_sdb hQ₁_bdd (contDiff_planarIteratedPartial hvCol_cd 2 d).continuous
    have hint2 :=
      integrableOn_sq_sdb hQ₁_bdd (contDiff_planarIteratedPartial hvCol_cd 1 (d + 1)).continuous
    have hint3 :=
      integrableOn_sq_sdb hQ₁_bdd (contDiff_planarIteratedPartial hvCol_cd 0 (d + 2)).continuous
    have hsplit : ∫ p in Q₁, (planarIteratedPartial 2 d vCol p.1 p.2 ^ 2 +
          planarIteratedPartial 1 (d + 1) vCol p.1 p.2 ^ 2 +
          planarIteratedPartial 0 (d + 2) vCol p.1 p.2 ^ 2) =
        (∫ p in Q₁, planarIteratedPartial 2 d vCol p.1 p.2 ^ 2) +
          (∫ p in Q₁, planarIteratedPartial 1 (d + 1) vCol p.1 p.2 ^ 2) +
          ∫ p in Q₁, planarIteratedPartial 0 (d + 2) vCol p.1 p.2 ^ 2 := by
      have hint12 : IntegrableOn (fun p ↦ planarIteratedPartial 2 d vCol p.1 p.2 ^ 2 +
          planarIteratedPartial 1 (d + 1) vCol p.1 p.2 ^ 2) Q₁ := hint1.add hint2
      rw [integral_add hint12 hint3, integral_add hint1 hint2]
    rw [← hsplit, heq_on]
    exact setIntegral_mono_set (cont_integrableOn_of_isBounded hQbox_bdd
        ((((contDiff_planarIteratedPartial hw_cd 2 0).continuous.pow 2).add
          ((contDiff_planarIteratedPartial hw_cd 1 1).continuous.pow 2)).add
          ((contDiff_planarIteratedPartial hw_cd 0 2).continuous.pow 2)))
      (ae_of_all _ fun _ ↦ add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _))
      (EventuallySubset.of_subset hQ₁_sub_box)
  have hfirst_box : ∀ k₁ k₂ : ℕ, k₁ + k₂ ≤ 1 →
      ∫ p in Q_box, planarIteratedPartial k₁ k₂ w p.1 p.2 ^ 2 ≤ Kl * D * Cf_v * E_rhs :=
    fun k₁ k₂ hk12 ↦ by
      have h1 := setIntegral_collar_box_le_Q₂ (L := L) hρ₀
        (fun p ↦ planarIteratedPartial k₁ k₂ w p.1 p.2)
        fun p hp ↦ collar_cutoff_mul_partial_zero_of_ge hχ_cd hχ_zero hud_cd k₁ k₂ hp
      have h2 := setIntegral_leibniz_comp_le_sdb hQ₂_m hQ₂_bdd hχ₂_cd hvCol_cd hBmax_pos
        (mul_nonneg hCf_v.le hErhs_nn) d k₁ k₂ 0 d (by omega)
        (fun i hi j hj p hp ↦ hχ_K i (by omega) j (by omega) p hp)
        fun i hi j hj ↦ by
          simpa only [Nat.zero_add] using hv_Q₂ (k₁ - i) (d + (k₂ - j)) (by omega)
      exact h1.trans (h2.trans_eq (by dsimp [Kl, D]; ring))
  have hwx_box : ∫ p in Q_box, planarPartialX w p.1 p.2 ^ 2 ≤ Kl * D * Cf_v * E_rhs := by
    simpa only [← planarIteratedPartial_one_zero] using hfirst_box 1 0 (by omega)
  have hwy_box : ∫ p in Q_box, planarPartialY w p.1 p.2 ^ 2 ≤ Kl * D * Cf_v * E_rhs := by
    simpa only [← planarIteratedPartial_zero_one] using hfirst_box 0 1 (by omega)
  let Pw : ℝ × ℝ → ℝ := fun p ↦ planarIteratedPartial 2 0 w p.1 p.2 +
    (collarJacobian X Y p.1 p.2)⁻¹ ^ 2 * planarIteratedPartial 0 2 w p.1 p.2
  have hPw_box : ∫ p in Q_box, Pw p ^ 2 ≤
      6 * (1 + 5 * Kl * D) * (Cf_v + Cf_lap) * E_rhs := by
    have hPw_le_Q₂ := setIntegral_collar_box_le_Q₂ (L := L) hρ₀ Pw fun p hp ↦ by
      dsimp only [Pw]
      rw [collar_cutoff_mul_partial_zero_of_ge hχ_cd hχ_zero hud_cd 2 0 hp,
        collar_cutoff_mul_partial_zero_of_ge hχ_cd hχ_zero hud_cd 0 2 hp]
      ring
    let T0 : ℝ × ℝ → ℝ := fun p ↦ χ p.1 * planarIteratedPartial 0 d lapCol p.1 p.2
    let T1 : ℝ × ℝ → ℝ := fun p ↦ -χ p.1 *
      (planarIteratedPartial 0 d (fun z ↦ a z * planarIteratedPartial 0 2 vCol z.1 z.2)
        p.1 p.2 - a p * planarIteratedPartial 0 (d + 2) vCol p.1 p.2)
    let T2 : ℝ × ℝ → ℝ := fun p ↦ χ p.1 *
      planarIteratedPartial 0 d (fun z ↦ c1 z * planarIteratedPartial 1 0 vCol z.1 z.2) p.1 p.2
    let T3 : ℝ × ℝ → ℝ := fun p ↦ -χ p.1 *
      planarIteratedPartial 0 d (fun z ↦ c3 z * planarIteratedPartial 0 1 vCol z.1 z.2) p.1 p.2
    let T4 : ℝ × ℝ → ℝ := fun p ↦
      2 * planarIteratedPartial 1 0 χ₂ p.1 p.2 * planarIteratedPartial 1 d vCol p.1 p.2
    let T5 : ℝ × ℝ → ℝ := fun p ↦
      planarIteratedPartial 2 0 χ₂ p.1 p.2 * planarIteratedPartial 0 d vCol p.1 p.2
    have hT0_c : Continuous T0 :=
      hχ₂_cd.continuous.mul (contDiff_planarIteratedPartial hlapCol_cd 0 d).continuous
    have hT1_c : Continuous T1 := hχ₂_cd.continuous.neg.mul
      ((contDiff_planarIteratedPartial
        (ha_cd.mul (contDiff_planarIteratedPartial hvCol_cd 0 2)) 0 d).continuous.sub
        (ha_cd.continuous.mul (contDiff_planarIteratedPartial hvCol_cd 0 (d + 2)).continuous))
    have hT2_c : Continuous T2 := hχ₂_cd.continuous.mul
      (contDiff_planarIteratedPartial
        (hc1_cd.mul (contDiff_planarIteratedPartial hvCol_cd 1 0)) 0 d).continuous
    have hT3_c : Continuous T3 := hχ₂_cd.continuous.neg.mul
      (contDiff_planarIteratedPartial
        (hc3_cd.mul (contDiff_planarIteratedPartial hvCol_cd 0 1)) 0 d).continuous
    have hT4_c : Continuous T4 :=
      (continuous_const.mul (contDiff_planarIteratedPartial hχ₂_cd 1 0).continuous).mul
        (contDiff_planarIteratedPartial hvCol_cd 1 d).continuous
    have hT5_c : Continuous T5 := (contDiff_planarIteratedPartial hχ₂_cd 2 0).continuous.mul
      (contDiff_planarIteratedPartial hvCol_cd 0 d).continuous
    have hPw_eq_Q₂ : ∫ p in Q₂, Pw p ^ 2 =
        ∫ p in Q₂, (T0 p + T1 p + T2 p + T3 p + T4 p + T5 p) ^ 2 :=
      setIntegral_congr_fun hQ₂_m fun p hp ↦ by
        congr 1
        have hp_oo : p.1 ∈ Ioo (-ρ₀) ρ₀ := ⟨by linarith [hp.1.1, hρ₀], by linarith [hp.1.2, hρ₀]⟩
        have hw20 : planarIteratedPartial 2 0 w p.1 p.2 =
            χ p.1 * planarIteratedPartial 2 d vCol p.1 p.2 +
              2 * planarIteratedPartial 1 0 χ₂ p.1 p.2 * planarIteratedPartial 1 d vCol p.1 p.2 +
              planarIteratedPartial 2 0 χ₂ p.1 p.2 * planarIteratedPartial 0 d vCol p.1 p.2 := by
          change planarIteratedPartial 2 0 (fun z ↦ χ₂ z * u_d z) p.1 p.2 = _
          rw [planarIteratedPartial_fun_mul hχ₂_cd hud_cd 2 0 p.1 p.2, Finset.sum_range_succ,
            Finset.sum_range_succ, Finset.sum_range_one, Finset.sum_range_one,
            Finset.sum_range_one, Finset.sum_range_one]
          have hc2 : planarIteratedPartial 2 0 u_d p.1 p.2 =
              planarIteratedPartial 2 d vCol p.1 p.2 :=
            (planarIteratedPartial_comp_sdb hvCol_cd 2 0 0 d p.1 p.2).trans (by simp)
          have hc1' : planarIteratedPartial 1 0 u_d p.1 p.2 =
              planarIteratedPartial 1 d vCol p.1 p.2 :=
            (planarIteratedPartial_comp_sdb hvCol_cd 1 0 0 d p.1 p.2).trans (by simp)
          have hc0 : planarIteratedPartial 0 0 u_d p.1 p.2 =
              planarIteratedPartial 0 d vCol p.1 p.2 := by simp [u_d]
          rw [hc2, hc1', hc0]
          simp only [planarIteratedPartial_zero_zero, χ₂, Nat.choose_zero_right,
            Nat.choose_succ_self_right, Nat.choose_self, Nat.cast_one]
          ring
        have hw02 : planarIteratedPartial 0 2 w p.1 p.2 =
            χ p.1 * planarIteratedPartial 0 (d + 2) vCol p.1 p.2 := by
          change planarIteratedPartial 0 2 (fun z ↦ χ₂ z * u_d z) p.1 p.2 = _
          rw [planarIteratedPartial_fun_mul hχ₂_cd hud_cd 0 2 p.1 p.2, Finset.sum_range_one,
            Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
          have hχ01 := planarIteratedPartial_fst_zero 0 (by decide : 0 < 1) p.1 p.2 (f := χ)
          have hχ02 := planarIteratedPartial_fst_zero 0 (by decide : 0 < 2) p.1 p.2 (f := χ)
          have hc02 : planarIteratedPartial 0 2 u_d p.1 p.2 =
              planarIteratedPartial 0 (d + 2) vCol p.1 p.2 :=
            (planarIteratedPartial_comp_sdb hvCol_cd 0 2 0 d p.1 p.2).trans (by simp)
          change _ = χ p.1 * planarIteratedPartial 0 (d + 2) vCol p.1 p.2
          rw [hχ01, hχ02, hc02]
          simp [planarIteratedPartial_zero_zero, χ₂]
        have hpde0 := hcol_pde_deriv 0 d p hp_oo
        simp only [Nat.zero_add] at hpde0
        have ha_p : (collarJacobian X Y p.1 p.2)⁻¹ ^ 2 = a p := by
          dsimp only [a]; rw [hJ_safe p.1 hp_oo p.2]
        dsimp only [Pw, T0, T1, T2, T3, T4, T5]
        rw [hw20, hw02, ha_p, hpde0]; ring
    have h6 := setIntegral_six_sum_sq_le_sdb hQ₂_m hQ₂_bdd hT0_c hT1_c hT2_c hT3_c hT4_c hT5_c
    have hT0_bd : ∫ p in Q₂, T0 p ^ 2 ≤ Cf_lap * E_rhs :=
      (setIntegral_cutoff_mul_sq_le_sdb hQ₂_m hQ₂_bdd hχ_cd hχ_bd
        (contDiff_planarIteratedPartial hlapCol_cd 0 d).continuous).trans (hlap_Q₂ 0 d (by omega))
    have hT1_bd : ∫ p in Q₂, T1 p ^ 2 ≤ Kl * D * Cf_v * E_rhs := by
      have heq1 : ∫ p in Q₂, T1 p ^ 2 = ∫ p in Q₂, (χ p.1 * (planarIteratedPartial 0 d
            (fun z ↦ a z * planarIteratedPartial 0 2 vCol z.1 z.2) p.1 p.2 -
            a p * planarIteratedPartial (0 + 0) (2 + d) vCol p.1 p.2)) ^ 2 :=
        setIntegral_congr_fun hQ₂_m fun p _ ↦ by
          dsimp only [T1]; rw [Nat.zero_add, Nat.add_comm 2 d, neg_mul, neg_sq]
      have hcut := setIntegral_cutoff_mul_sq_le_sdb hQ₂_m hQ₂_bdd hχ_cd hχ_bd
        ((contDiff_planarIteratedPartial
          (ha_cd.mul (contDiff_planarIteratedPartial hvCol_cd 0 2)) 0 d).continuous.sub
          (ha_cd.continuous.mul
            (contDiff_planarIteratedPartial hvCol_cd (0 + 0) (2 + d)).continuous))
      have htail := setIntegral_leibniz_tail_comp_le_sdb hQ₂_m hQ₂_bdd ha_cd hvCol_cd hBmax_pos
        (mul_nonneg hCf_v.le hErhs_nn) d 0 d 0 2 (by omega)
        (fun i hi j hj p hp ↦ ha_K i (by omega) j (by omega) p (hQ₂_sub_K hp))
        (fun i hi j hj _ ↦ hv_Q₂ (0 + (0 - i)) (2 + (d - j)) (by omega))
      exact heq1 ▸ hcut.trans (htail.trans_eq (by dsimp [Kl, D]; ring))
    have hT2_bd : ∫ p in Q₂, T2 p ^ 2 ≤ Kl * D * Cf_v * E_rhs := by
      have hle := setIntegral_cutoff_leibniz_comp_le_sdb hQ₂_m hQ₂_bdd hχ_cd hχ_bd hc1_cd hvCol_cd
        hBmax_pos (mul_nonneg hCf_v.le hErhs_nn) d 0 d 1 0 (by omega)
        (fun i hi j hj p hp ↦ hc1_K i (by omega) j (by omega) p (hQ₂_sub_K hp))
        (fun i hi j hj ↦ hv_Q₂ (1 + (0 - i)) (0 + (d - j)) (by omega))
      exact hle.trans_eq (by dsimp [Kl, D]; ring)
    have hT3_bd : ∫ p in Q₂, T3 p ^ 2 ≤ Kl * D * Cf_v * E_rhs := by
      have heq3 : ∫ p in Q₂, T3 p ^ 2 = ∫ p in Q₂, (χ p.1 * planarIteratedPartial 0 d
            (fun z ↦ c3 z * planarIteratedPartial 0 1 vCol z.1 z.2) p.1 p.2) ^ 2 :=
        setIntegral_congr_fun hQ₂_m fun p _ ↦ by dsimp only [T3]; rw [neg_mul, neg_sq]
      have hle := setIntegral_cutoff_leibniz_comp_le_sdb hQ₂_m hQ₂_bdd hχ_cd hχ_bd hc3_cd hvCol_cd
        hBmax_pos (mul_nonneg hCf_v.le hErhs_nn) d 0 d 0 1 (by omega)
        (fun i hi j hj p hp ↦ hc3_K i (by omega) j (by omega) p (hQ₂_sub_K hp))
        (fun i hi j hj ↦ hv_Q₂ (0 + (0 - i)) (1 + (d - j)) (by omega))
      exact heq3 ▸ hle.trans_eq (by dsimp [Kl, D]; ring)
    have h4B : 4 * Bmax ^ 2 ≤ Kl := by
      have hp2 : (2 : ℝ) ≤ (2 : ℝ) ^ (d + 2) :=
        calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
          _ ≤ (2 : ℝ) ^ (d + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
      have hmul : 2 * Bmax ≤ (2 : ℝ) ^ (d + 2) * Bmax := mul_le_mul_of_nonneg_right hp2 hBmax_pos.le
      have hsq : 4 * Bmax ^ 2 ≤ ((2 : ℝ) ^ (d + 2) * Bmax) ^ 2 := by
        calc 4 * Bmax ^ 2 = (2 * Bmax) ^ 2 := by ring
          _ ≤ ((2 : ℝ) ^ (d + 2) * Bmax) ^ 2 := pow_le_pow_left₀ (by positivity) hmul 2
      have hDsq : ((2 : ℝ) ^ (d + 2) * Bmax) ^ 2 ≤ D * ((2 : ℝ) ^ (d + 2) * Bmax) ^ 2 :=
        le_mul_of_one_le_left (sq_nonneg _) hD_ge1
      dsimp only [Kl]; linarith only [hsq, hDsq]
    have h4B_KD : 4 * Bmax ^ 2 ≤ Kl * D :=
      h4B.trans (le_mul_of_one_le_right (by linarith only [hKl_ge1]) hD_ge1)
    have hT4_bd : ∫ p in Q₂, T4 p ^ 2 ≤ Kl * D * Cf_v * E_rhs := by
      have hmono : ∫ p in Q₂, T4 p ^ 2 ≤
          4 * Bmax ^ 2 * ∫ p in Q₂, planarIteratedPartial 1 d vCol p.1 p.2 ^ 2 := by
        rw [← integral_const_mul]
        refine setIntegral_mono_on (integrableOn_sq_sdb hQ₂_bdd hT4_c)
          (cont_integrableOn_of_isBounded hQ₂_bdd (continuous_const.mul
            ((contDiff_planarIteratedPartial hvCol_cd 1 d).continuous.pow 2))) hQ₂_m fun p hp ↦ ?_
        have hsq : planarIteratedPartial 1 0 χ₂ p.1 p.2 ^ 2 ≤ Bmax ^ 2 :=
          sq_le_sq.mpr (by rw [abs_of_pos hBmax_pos]; exact hχ_K 1 (by omega) 0 (by omega) p hp)
        dsimp only [T4]
        calc (2 * planarIteratedPartial 1 0 χ₂ p.1 p.2 *
              planarIteratedPartial 1 d vCol p.1 p.2) ^ 2
            = 4 * planarIteratedPartial 1 0 χ₂ p.1 p.2 ^ 2 *
                planarIteratedPartial 1 d vCol p.1 p.2 ^ 2 := by ring
          _ ≤ 4 * Bmax ^ 2 * planarIteratedPartial 1 d vCol p.1 p.2 ^ 2 :=
              mul_le_mul_of_nonneg_right (by linarith only [hsq]) (sq_nonneg _)
      exact hmono.trans ((mul_le_mul h4B_KD (hv_Q₂ 1 d (by omega)) integral_sq_nonneg_sdb
        (by positivity)).trans_eq (by ring))
    have hT5_bd : ∫ p in Q₂, T5 p ^ 2 ≤ Kl * D * Cf_v * E_rhs := by
      have hmono : ∫ p in Q₂, T5 p ^ 2 ≤
          Bmax ^ 2 * ∫ p in Q₂, planarIteratedPartial 0 d vCol p.1 p.2 ^ 2 := by
        rw [← integral_const_mul]
        refine setIntegral_mono_on (integrableOn_sq_sdb hQ₂_bdd hT5_c)
          (cont_integrableOn_of_isBounded hQ₂_bdd (continuous_const.mul
            ((contDiff_planarIteratedPartial hvCol_cd 0 d).continuous.pow 2))) hQ₂_m fun p hp ↦ ?_
        have hsq : planarIteratedPartial 2 0 χ₂ p.1 p.2 ^ 2 ≤ Bmax ^ 2 :=
          sq_le_sq.mpr (by rw [abs_of_pos hBmax_pos]; exact hχ_K 2 (by omega) 0 (by omega) p hp)
        dsimp only [T5]; rw [mul_pow]; exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
      have hB_KD : Bmax ^ 2 ≤ Kl * D := by linarith only [h4B_KD, sq_nonneg Bmax]
      exact hmono.trans ((mul_le_mul hB_KD (hv_Q₂ 0 d (by omega)) integral_sq_nonneg_sdb
        (by positivity)).trans_eq (by ring))
    have hsum6 : (∫ p in Q₂, T0 p ^ 2) + (∫ p in Q₂, T1 p ^ 2) + (∫ p in Q₂, T2 p ^ 2) +
          (∫ p in Q₂, T3 p ^ 2) + (∫ p in Q₂, T4 p ^ 2) + (∫ p in Q₂, T5 p ^ 2) ≤
        (1 + 5 * Kl * D) * (Cf_v + Cf_lap) * E_rhs := by
      have h1 : Cf_lap + 5 * Kl * D * Cf_v ≤ (1 + 5 * Kl * D) * (Cf_v + Cf_lap) := by
        have hlap_le : Cf_lap ≤ (1 + 5 * Kl * D) * Cf_lap :=
          le_mul_of_one_le_left hCf_lap.le (by linarith only [hKD])
        have hv_le : 5 * Kl * D * Cf_v ≤ (1 + 5 * Kl * D) * Cf_v :=
          mul_le_mul_of_nonneg_right (by linarith) hCf_v.le
        linarith only [hlap_le, hv_le]
      calc _ ≤ (Cf_lap + 5 * Kl * D * Cf_v) * E_rhs := by
            linarith only [hT0_bd, hT1_bd, hT2_bd, hT3_bd, hT4_bd, hT5_bd]
        _ ≤ (1 + 5 * Kl * D) * (Cf_v + Cf_lap) * E_rhs :=
            mul_le_mul_of_nonneg_right h1 hErhs_nn
    exact hPw_le_Q₂.trans (hPw_eq_Q₂ ▸ h6.trans ((mul_le_mul_of_nonneg_left hsum6
      (by positivity)).trans_eq (by ring)))
  have hbase_012 : (∫ p in Q₁, planarIteratedPartial 2 d vCol p.1 p.2 ^ 2) +
        (∫ p in Q₁, planarIteratedPartial 1 (d + 1) vCol p.1 p.2 ^ 2) +
        (∫ p in Q₁, planarIteratedPartial 0 (d + 2) vCol p.1 p.2 ^ 2) ≤ C_base * E_rhs := by
    have hP_int : IntegrableOn (fun p ↦ Pw p ^ 2) Q_box :=
      (integrableOn_sq_sdb hQbox_bdd ((contDiff_planarIteratedPartial hw_cd 2 0).continuous.add
        (ha_cd.continuous.mul (contDiff_planarIteratedPartial hw_cd 0 2).continuous))).congr_fun
        (fun p hp ↦ by
          have hJ := (hcol'.2.2.1 p.1 ⟨by linarith [hp.1.1, hρ₀], hp.1.2⟩ p.2).1
          have ha_p : a p = (collarJacobian X Y p.1 p.2)⁻¹ ^ 2 := by
            dsimp only [a, jInv]; rw [safeCollarJac_eq_of_ge (p := p) (by linarith)]
          dsimp only [Pi.add_apply, Pi.mul_apply, Pw]
          rw [show (safeCollarJac X Y p)⁻¹ ^ 2 = a p from rfl, ha_p]) hQbox_m
    have hwx_int := integrableOn_sq_sdb hQbox_bdd
      (contDiff_planarIteratedPartial hw_cd 1 0).continuous
    have hwy_int := integrableOn_sq_sdb hQbox_bdd
      (contDiff_planarIteratedPartial hw_cd 0 1).continuous
    have _hwx_eq : ∫ p in Q_box, planarPartialX w p.1 p.2 ^ 2 =
        ∫ p in Q_box, planarIteratedPartial 1 0 w p.1 p.2 ^ 2 :=
      setIntegral_congr_fun hQbox_m fun p _ ↦ by rw [planarIteratedPartial_one_zero]
    have _hwy_eq : ∫ p in Q_box, planarPartialY w p.1 p.2 ^ 2 =
        ∫ p in Q_box, planarIteratedPartial 0 1 w p.1 p.2 ^ 2 :=
      setIntegral_congr_fun hQbox_m fun p _ ↦ by rw [planarIteratedPartial_zero_one]
    have hrhs_box : ∫ p in Q_box, (Pw p ^ 2 +
          planarPartialX w p.1 p.2 ^ 2 + planarPartialY w p.1 p.2 ^ 2) =
        (∫ p in Q_box, Pw p ^ 2) + (∫ p in Q_box, planarPartialX w p.1 p.2 ^ 2) +
          ∫ p in Q_box, planarPartialY w p.1 p.2 ^ 2 := by
      have hwx_i : IntegrableOn (fun p ↦ planarPartialX w p.1 p.2 ^ 2) Q_box :=
        hwx_int.congr_fun (fun p _ ↦ by dsimp only; rw [planarIteratedPartial_one_zero]) hQbox_m
      have hwy_i : IntegrableOn (fun p ↦ planarPartialY w p.1 p.2 ^ 2) Q_box :=
        hwy_int.congr_fun (fun p _ ↦ by dsimp only; rw [planarIteratedPartial_zero_one]) hQbox_m
      have hPw_x_i : IntegrableOn (fun p ↦ Pw p ^ 2 + planarPartialX w p.1 p.2 ^ 2) Q_box :=
        hP_int.add hwx_i
      rw [integral_add hPw_x_i hwy_i, integral_add hP_int hwx_i]
    have hKD_le : 2 * Kl * D * Cf_v ≤ 2 * (1 + 5 * Kl * D) * (Cf_v + Cf_lap) := by
      have h1 : Kl * D ≤ 1 + 5 * Kl * D := by linarith only [hKD]
      exact mul_le_mul (by linarith only [h1]) (by linarith only [hCf_lap]) hCf_v.le
        (by linarith only [hKD])
    have hsum_box : ∫ p in Q_box, (Pw p ^ 2 +
          planarPartialX w p.1 p.2 ^ 2 + planarPartialY w p.1 p.2 ^ 2) ≤
        (8 * (1 + 5 * Kl * D) * (Cf_v + Cf_lap) + 1) * E_rhs := by
      rw [hrhs_box]
      calc (∫ p in Q_box, Pw p ^ 2) + (∫ p in Q_box, planarPartialX w p.1 p.2 ^ 2) +
            ∫ p in Q_box, planarPartialY w p.1 p.2 ^ 2
          ≤ (6 * (1 + 5 * Kl * D) * (Cf_v + Cf_lap) + 2 * Kl * D * Cf_v) * E_rhs := by
            linarith only [hPw_box, hwx_box, hwy_box]
        _ ≤ (8 * (1 + 5 * Kl * D) * (Cf_v + Cf_lap) + 1) * E_rhs :=
            mul_le_mul_of_nonneg_right (by linarith only [hKD_le]) hErhs_nn
    rw [hC_base_eq, mul_assoc]
    exact hQ₁_le_box.trans (hbox_w.trans (mul_le_mul_of_nonneg_left hsum_box hCbox.le))
  have hstep_m : ∀ m : ℕ, m ≤ d + 2 → ∀ q : ℕ, m + q ≤ d + 2 →
      ∫ p in Q₁, planarIteratedPartial m q vCol p.1 p.2 ^ 2 ≤
        A_step ^ m * (C_base + Cf_v + Cf_lap + 1) * E_rhs := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
        intro hm q hmq
        by_cases hlow : m + q ≤ d + 1
        · have hA1 : 1 ≤ A_step ^ m := one_le_pow₀ (one_le_two.trans hA_ge2)
          have hC1 : Cf_v ≤ A_step ^ m * (C_base + Cf_v + Cf_lap + 1) := by
            have : Cf_v ≤ C_base + Cf_v + Cf_lap + 1 := by
              linarith only [hC_base_pos, hCf_lap]
            exact this.trans (le_mul_of_one_le_left (by positivity) hA1)
          exact (hv_Q₁ m q hlow).trans (mul_le_mul_of_nonneg_right hC1 hErhs_nn)
        · have htop : m + q = d + 2 := by omega
          rcases lt_or_ge m 3 with hm3 | hm_ge3
          · have hbd_m : ∫ p in Q₁, planarIteratedPartial m q vCol p.1 p.2 ^ 2 ≤
                C_base * E_rhs := by
              have hnn0 := integral_sq_nonneg_sdb (S := Q₁)
                (f := fun p ↦ planarIteratedPartial 2 d vCol p.1 p.2)
              have hnn1 := integral_sq_nonneg_sdb (S := Q₁)
                (f := fun p ↦ planarIteratedPartial 1 (d + 1) vCol p.1 p.2)
              have hnn2 := integral_sq_nonneg_sdb (S := Q₁)
                (f := fun p ↦ planarIteratedPartial 0 (d + 2) vCol p.1 p.2)
              interval_cases m
              · obtain rfl : q = d + 2 := by omega
                linarith only [hbase_012, hnn0, hnn1]
              · obtain rfl : q = d + 1 := by omega
                linarith only [hbase_012, hnn0, hnn2]
              · obtain rfl : q = d := by omega
                linarith only [hbase_012, hnn1, hnn2]
            have hA1 : 1 ≤ A_step ^ m := one_le_pow₀ (one_le_two.trans hA_ge2)
            have hCB : C_base ≤ A_step ^ m * (C_base + Cf_v + Cf_lap + 1) := by
              have : C_base ≤ C_base + Cf_v + Cf_lap + 1 := by linarith only [hCf_v, hCf_lap]
              exact this.trans (le_mul_of_one_le_left (by positivity) hA1)
            exact hbd_m.trans (mul_le_mul_of_nonneg_right hCB hErhs_nn)
          · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 2 := ⟨m - 2, by omega⟩
            have _hm'q : m' + q = d := by omega
            have hih_m' := ih m' (by omega) (by omega) (q + 2) (by omega)
            let S0 : ℝ × ℝ → ℝ := fun p ↦ planarIteratedPartial m' q lapCol p.1 p.2
            let S1 : ℝ × ℝ → ℝ := fun p ↦ -planarIteratedPartial m' q
              (fun z ↦ a z * planarIteratedPartial 0 2 vCol z.1 z.2) p.1 p.2
            let S2 : ℝ × ℝ → ℝ := fun p ↦ planarIteratedPartial m' q
              (fun z ↦ c1 z * planarIteratedPartial 1 0 vCol z.1 z.2) p.1 p.2
            let S3 : ℝ × ℝ → ℝ := fun p ↦ -planarIteratedPartial m' q
              (fun z ↦ c3 z * planarIteratedPartial 0 1 vCol z.1 z.2) p.1 p.2
            have hS0_c : Continuous S0 :=
              (contDiff_planarIteratedPartial hlapCol_cd m' q).continuous
            have hS1_c : Continuous S1 := (contDiff_planarIteratedPartial
              (ha_cd.mul (contDiff_planarIteratedPartial hvCol_cd 0 2)) m' q).continuous.neg
            have hS2_c : Continuous S2 := (contDiff_planarIteratedPartial
              (hc1_cd.mul (contDiff_planarIteratedPartial hvCol_cd 1 0)) m' q).continuous
            have hS3_c : Continuous S3 := (contDiff_planarIteratedPartial
              (hc3_cd.mul (contDiff_planarIteratedPartial hvCol_cd 0 1)) m' q).continuous.neg
            have heq_Q₁ : ∫ p in Q₁, planarIteratedPartial (m' + 2) q vCol p.1 p.2 ^ 2 =
                ∫ p in Q₁, (S0 p + S1 p + S2 p + S3 p) ^ 2 :=
              setIntegral_congr_fun hQ₁_m fun p hp ↦ by
                congr 1
                have hp_oo : p.1 ∈ Ioo (-ρ₀) ρ₀ :=
                  ⟨by linarith [hp.1.1, hρ₀], by linarith [hp.1.2, hρ₀]⟩
                dsimp only [S0, S1, S2, S3]
                rw [hcol_pde_deriv m' q p hp_oo]; ring
            have h4 := setIntegral_four_sum_sq_le_sdb hQ₁_m hQ₁_bdd hS0_c hS1_c hS2_c hS3_c
            have hS0_bd : ∫ p in Q₁, S0 p ^ 2 ≤ Cf_lap * E_rhs := hlap_Q₁ m' q (by omega)
            let Kbase : ℝ := A_step ^ m' * (C_base + Cf_v + Cf_lap + 1)
            let M1 : ℝ := Kbase + Cf_v
            have hM1_nn : 0 ≤ M1 := by positivity
            have hS1_bd : ∫ p in Q₁, S1 p ^ 2 ≤ Kl * D * M1 * E_rhs := by
              have hneg : ∫ p in Q₁, S1 p ^ 2 = ∫ p in Q₁, planarIteratedPartial m' q
                  (fun z ↦ a z * planarIteratedPartial 0 2 vCol z.1 z.2) p.1 p.2 ^ 2 :=
                setIntegral_congr_fun hQ₁_m fun p _ ↦ neg_sq _
              have hle := setIntegral_leibniz_comp_le_sdb hQ₁_m hQ₁_bdd ha_cd hvCol_cd hBmax_pos
                (mul_nonneg hM1_nn hErhs_nn) d m' q 0 2 (by omega)
                (fun i hi j hj p hp ↦ ha_K i (by omega) j (by omega) p (hQ₂_sub_K (hQ₁_sub_Q₂ hp)))
                fun i hi j hj ↦ by
                  by_cases h00 : i = 0 ∧ j = 0
                  · rw [h00.1, h00.2, Nat.sub_zero, Nat.sub_zero, Nat.zero_add, Nat.add_comm 2 q]
                    refine hih_m'.trans (mul_le_mul_of_nonneg_right ?_ hErhs_nn)
                    dsimp [M1, Kbase]; linarith only [hCf_v]
                  · refine (hv_Q₁ (0 + (m' - i)) (2 + (q - j)) (by omega)).trans
                      (mul_le_mul_of_nonneg_right ?_ hErhs_nn)
                    dsimp [M1, Kbase]; linarith only [show 0 ≤ Kbase by positivity]
              rw [hneg]; exact hle.trans_eq (by dsimp [Kl, D]; ring)
            have hS2_bd : ∫ p in Q₁, S2 p ^ 2 ≤ Kl * D * Cf_v * E_rhs := by
              have hle := setIntegral_leibniz_comp_le_sdb hQ₁_m hQ₁_bdd hc1_cd hvCol_cd hBmax_pos
                (mul_nonneg hCf_v.le hErhs_nn) d m' q 1 0 (by omega)
                (fun i hi j hj p hp ↦ hc1_K i (by omega) j (by omega) p
                  (hQ₂_sub_K (hQ₁_sub_Q₂ hp)))
                (fun i hi j hj ↦ hv_Q₁ (1 + (m' - i)) (0 + (q - j)) (by omega))
              exact hle.trans_eq (by dsimp [Kl, D]; ring)
            have hS3_bd : ∫ p in Q₁, S3 p ^ 2 ≤ Kl * D * Cf_v * E_rhs := by
              have hneg : ∫ p in Q₁, S3 p ^ 2 = ∫ p in Q₁, planarIteratedPartial m' q
                  (fun z ↦ c3 z * planarIteratedPartial 0 1 vCol z.1 z.2) p.1 p.2 ^ 2 :=
                setIntegral_congr_fun hQ₁_m fun p _ ↦ neg_sq _
              have hle := setIntegral_leibniz_comp_le_sdb hQ₁_m hQ₁_bdd hc3_cd hvCol_cd hBmax_pos
                (mul_nonneg hCf_v.le hErhs_nn) d m' q 0 1 (by omega)
                (fun i hi j hj p hp ↦ hc3_K i (by omega) j (by omega) p
                  (hQ₂_sub_K (hQ₁_sub_Q₂ hp)))
                (fun i hi j hj ↦ hv_Q₁ (0 + (m' - i)) (1 + (q - j)) (by omega))
              rw [hneg]; exact hle.trans_eq (by dsimp [Kl, D]; ring)
            have htot : 4 * (Cf_lap + Kl * D * M1 + Kl * D * Cf_v + Kl * D * Cf_v) ≤
                A_step ^ (m' + 2) * (C_base + Cf_v + Cf_lap + 1) :=
              collar_step_const_ineq m' hCf_lap hCf_v hKD hC_base_pos.le hA_ge2 hA_step_eq
            have hsum4 : 4 * ((∫ p in Q₁, S0 p ^ 2) + (∫ p in Q₁, S1 p ^ 2) +
                  (∫ p in Q₁, S2 p ^ 2) + ∫ p in Q₁, S3 p ^ 2) ≤
                4 * (Cf_lap + Kl * D * M1 + Kl * D * Cf_v + Kl * D * Cf_v) * E_rhs := by
              linarith only [hS0_bd, hS1_bd, hS2_bd, hS3_bd]
            rw [heq_Q₁]
            exact h4.trans (hsum4.trans (mul_le_mul_of_nonneg_right htot hErhs_nn))
  rw [← sum_multiIdxFinset_eq (d + 2)]
  have hsum := Finset.sum_le_sum (s := multiIdxFinset (d + 2))
    (f := fun p ↦ ∫ z in Q₁, planarIteratedPartial p.1 p.2 vCol z.1 z.2 ^ 2)
    (g := fun _ ↦ (C_high + Cf_v + 1) * E_rhs) fun p hp ↦ by
      have hmq : p.1 + p.2 ≤ d + 2 := (Finset.mem_filter.mp hp).2
      have h1 := hstep_m p.1 (by omega) p.2 hmq
      have hpow : A_step ^ p.1 ≤ A_step ^ (d + 3) :=
        pow_le_pow_right₀ (one_le_two.trans hA_ge2) (by omega)
      have hC_le : A_step ^ p.1 * (C_base + Cf_v + Cf_lap + 1) ≤ C_high := by
        rw [hC_high_eq]
        exact mul_le_mul_of_nonneg_right hpow (by positivity)
      exact h1.trans (mul_le_mul_of_nonneg_right (by linarith only [hC_le, hCf_v]) hErhs_nn)
  rw [← hE_rhs_eq]
  refine hsum.trans ?_
  simp only [Finset.sum_const, nsmul_eq_mul]
  have hcard : ((multiIdxFinset (d + 2)).card : ℝ) ≤ N_tot := by dsimp [N_tot]; linarith
  calc ((multiIdxFinset (d + 2)).card : ℝ) * ((C_high + Cf_v + 1) * E_rhs)
      ≤ N_tot * ((C_high + Cf_v + 1) * E_rhs) :=
        mul_le_mul_of_nonneg_right hcard (mul_nonneg (by positivity) hErhs_nn)
    _ = N_tot * (C_high + Cf_v + 1) * E_rhs := by ring


end PaperLib.SingularReactionDiffusion

end
