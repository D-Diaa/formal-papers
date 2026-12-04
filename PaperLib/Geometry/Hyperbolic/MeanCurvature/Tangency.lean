/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import TauCeti.Analysis.PDE.Ellipticity.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.PDE.MaximumPrinciple.HopfLemma

/-!
# Quasilinear Elliptic Tangency Principle

Tangency (strong comparison) principle for $C^2$ solutions of quasilinear elliptic equations of the
form
$$\sum_{i,j} a_{ij}(x, u, \nabla u)\, \partial_i \partial_j u + b(x, u, \nabla u) = 0$$
on preconnected open domains $\Omega \subseteq \mathbb{R}^n$, with **no monotonicity requirement**
$\partial_z b \le 0$ on the lower-order term.

Whenever $u \le v$ are two $C^2$ subsolutions/supersolutions on $\Omega$ touching at an interior
point $p \in \Omega$, linearizing the difference along the convex segment $(1 - t)(u, \nabla u) +
t(v, \nabla v)$ inside an open jet domain $G \subseteq \mathbb{R}^n \times \mathbb{R} \times
\mathbb{R}^n$ writes the difference inequality $Q v \le Q u$ as a linear uniformly elliptic
inequality $0 \le \sum_{i,j} \tilde a_{ij} \partial_i \partial_j (u - v) + D(u - v)(\beta) -
(-\gamma)(u - v)$ with locally bounded $\beta$ and $\gamma$, and
`TauCeti.PDE.eqOn_of_sum_mul_fderiv_fderiv_add_fderiv_sub_mul_le_of_le_of_eq` forces $u = v$ on
all of $\Omega$.

## Main declarations

* `TauCeti.PDE.quasilinearEllipticOp`: pointwise quasilinear differential operator
  $\sum_{i,j} a_{ij}(x, u(x), \nabla u(x)) \partial_i \partial_j u(x) + b(x, u(x), \nabla u(x))$.
* `TauCeti.PDE.eqOn_of_quasilinearElliptic_le_of_eq`: strong tangency principle for $C^2$
  functions $u \le v$ satisfying $Q v \le Q u$ on a preconnected open set $\Omega$ and agreeing at
  $p \in \Omega$, requiring no sign condition on $\partial_z b$.
* `TauCeti.PDE.eqOn_of_quasilinearElliptic_eq_of_eq`: symmetric equality form for two solutions.
* `TauCeti.PDE.harmonic_nonneg_eq_zero_of_zero_witness`,
  `TauCeti.PDE.degenerate_elliptic_tangency_fails_witness`: positive Laplacian tangency witness and
  degenerate-ellipticity sharpness counterexample.
-/

@[expose] public section

open Filter Matrix Metric Set RealInnerProductSpace Topology
open scoped ContDiff Gradient Interval

noncomputable section

namespace TauCeti.PDE

section QuasilinearTangency

variable {ι : Type*} [Fintype ι]

/-- Pointwise quasilinear second-order differential operator
`∑ i, ∑ j, a (x, u x, ∇ u x) i j * ∂ᵢ∂ⱼ u(x) + b (x, u x, ∇ u x)` on `EuclideanSpace ℝ ι`. -/
def quasilinearEllipticOp [DecidableEq ι]
    (a : EuclideanSpace ℝ ι × ℝ × EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (b : EuclideanSpace ℝ ι × ℝ × EuclideanSpace ℝ ι → ℝ)
    (u : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι) : ℝ :=
  ∑ i, ∑ j, a (x, u x, ∇ u x) i j *
    fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
    b (x, u x, ∇ u x)

/-- Definitional unfolding for `TauCeti.PDE.quasilinearEllipticOp`. -/
theorem quasilinearEllipticOp_def [DecidableEq ι]
    (a : EuclideanSpace ℝ ι × ℝ × EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (b : EuclideanSpace ℝ ι × ℝ × EuclideanSpace ℝ ι → ℝ)
    (u : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι) :
    quasilinearEllipticOp a b u x =
      ∑ i, ∑ j, a (x, u x, ∇ u x) i j *
        fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
        b (x, u x, ∇ u x) := by
  rfl

/-- Pointwise evaluation formula for `TauCeti.PDE.quasilinearEllipticOp`. -/
@[simp, grind =]
theorem quasilinearEllipticOp_apply [DecidableEq ι]
    (a : EuclideanSpace ℝ ι × ℝ × EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (b : EuclideanSpace ℝ ι × ℝ × EuclideanSpace ℝ ι → ℝ)
    (u : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι) :
    quasilinearEllipticOp a b u x =
      ∑ i, ∑ j, a (x, u x, ∇ u x) i j *
        fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
        b (x, u x, ∇ u x) := by
  rfl

private def jetSegment {u v : EuclideanSpace ℝ ι → ℝ} (z : EuclideanSpace ℝ ι) (t : ℝ) :
    EuclideanSpace ℝ ι × ℝ × EuclideanSpace ℝ ι :=
  (z, (1 - t) * v z + t * u z, (1 - t) • ∇ v z + t • ∇ u z)

private lemma jetSegment_zero {u v : EuclideanSpace ℝ ι → ℝ} (z : EuclideanSpace ℝ ι) :
    jetSegment (u := u) (v := v) z 0 = (z, v z, ∇ v z) := by
  simp [jetSegment]

private lemma jetSegment_one {u v : EuclideanSpace ℝ ι → ℝ} (z : EuclideanSpace ℝ ι) :
    jetSegment (u := u) (v := v) z 1 = (z, u z, ∇ u z) := by
  simp [jetSegment]

private lemma hasDerivAt_jetSegment {u v : EuclideanSpace ℝ ι → ℝ} (z : EuclideanSpace ℝ ι)
    (t : ℝ) :
    HasDerivAt (jetSegment (u := u) (v := v) z)
      ((0 : EuclideanSpace ℝ ι), u z - v z, ∇ u z - ∇ v z) t := by
  have hs : HasDerivAt (fun s : ℝ ↦ (1 - s) * v z + s * u z) (u z - v z) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ (1 - s) * v z) ((-1) * v z) t :=
      ((hasDerivAt_id t).const_sub (1 : ℝ)).mul_const (v z)
    have h2 : HasDerivAt (fun s : ℝ ↦ s * u z) (1 * u z) t := (hasDerivAt_id t).mul_const (u z)
    exact (h1.add h2).congr_deriv (by ring)
  have hq : HasDerivAt (fun s : ℝ ↦ (1 - s) • ∇ v z + s • ∇ u z) (∇ u z - ∇ v z) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ (1 - s) • ∇ v z) ((-1 : ℝ) • ∇ v z) t :=
      ((hasDerivAt_id t).const_sub (1 : ℝ)).smul_const (∇ v z)
    have h2 : HasDerivAt (fun s : ℝ ↦ s • ∇ u z) ((1 : ℝ) • ∇ u z) t :=
      (hasDerivAt_id t).smul_const (∇ u z)
    exact (h1.add h2).congr_deriv (by simp [sub_eq_add_neg, add_comm])
  exact (hasDerivAt_const t z).prodMk (hs.prodMk hq)

private lemma continuousOn_jetSegment_Icc {u v : EuclideanSpace ℝ ι → ℝ}
    (z : EuclideanSpace ℝ ι) :
    ContinuousOn (jetSegment (u := u) (v := v) z) (Set.Icc 0 1) :=
  (continuous_iff_continuousAt.mpr fun t ↦
    (hasDerivAt_jetSegment (u := u) (v := v) z t).continuousAt).continuousOn

private def jetFDerivScalar
    (F : EuclideanSpace ℝ ι × ℝ × EuclideanSpace ℝ ι → ℝ)
    (p : EuclideanSpace ℝ ι × ℝ × EuclideanSpace ℝ ι) : ℝ :=
  fderiv ℝ F p ((0 : EuclideanSpace ℝ ι), (1 : ℝ), (0 : EuclideanSpace ℝ ι))

private def jetFDerivVec [DecidableEq ι]
    (F : EuclideanSpace ℝ ι × ℝ × EuclideanSpace ℝ ι → ℝ)
    (p : EuclideanSpace ℝ ι × ℝ × EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  ∑ k : ι, fderiv ℝ F p ((0 : EuclideanSpace ℝ ι), (0 : ℝ), EuclideanSpace.single k 1) •
    EuclideanSpace.single k (1 : ℝ)

private lemma fderiv_apply_zero_prod [DecidableEq ι]
    (L : (EuclideanSpace ℝ ι × ℝ × EuclideanSpace ℝ ι) →L[ℝ] ℝ)
    (s : ℝ) (q : EuclideanSpace ℝ ι) :
    L ((0 : EuclideanSpace ℝ ι), s, q) =
      s * L ((0 : EuclideanSpace ℝ ι), (1 : ℝ), (0 : EuclideanSpace ℝ ι)) +
        inner ℝ q (∑ k : ι,
          L ((0 : EuclideanSpace ℝ ι), (0 : ℝ), EuclideanSpace.single k 1) •
            EuclideanSpace.single k (1 : ℝ)) := by
  have hq_sum : q = ∑ k : ι, q k • EuclideanSpace.single k (1 : ℝ) := by
    simpa [EuclideanSpace.basisFun_apply] using ((EuclideanSpace.basisFun ι ℝ).sum_repr q).symm
  have hdecomp : ((0 : EuclideanSpace ℝ ι), s, q) =
      s • ((0 : EuclideanSpace ℝ ι), (1 : ℝ), (0 : EuclideanSpace ℝ ι)) +
        ∑ k : ι, q k • ((0 : EuclideanSpace ℝ ι), (0 : ℝ), EuclideanSpace.single k (1 : ℝ)) := by
    apply Prod.ext
    · simp [Prod.fst_sum]
    · apply Prod.ext
      · simp [Prod.snd_sum, Prod.fst_sum]
      · simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_sum, smul_zero, zero_add]
        exact hq_sum
  rw [hdecomp, map_add, map_smul, map_sum, smul_eq_mul, inner_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, smul_eq_mul, real_inner_smul_right]
  have hk : inner ℝ q (EuclideanSpace.single k (1 : ℝ)) = q k := by
    simp [EuclideanSpace.inner_single_right]
  rw [hk, mul_comm]

private lemma norm_jetFDerivVec_le [DecidableEq ι]
    {F : EuclideanSpace ℝ ι × ℝ × EuclideanSpace ℝ ι → ℝ}
    {p : EuclideanSpace ℝ ι × ℝ × EuclideanSpace ℝ ι} {M : ℝ} (hM : ‖fderiv ℝ F p‖ ≤ M) :
    ‖jetFDerivVec F p‖ ≤ (Fintype.card ι : ℝ) * M := by
  calc ‖jetFDerivVec F p‖
      ≤ ∑ k : ι, ‖fderiv ℝ F p ((0 : EuclideanSpace ℝ ι), (0 : ℝ), EuclideanSpace.single k 1) •
          EuclideanSpace.single k (1 : ℝ)‖ := norm_sum_le _ _
    _ ≤ ∑ _k : ι, M := Finset.sum_le_sum fun k _ ↦ by
        have hsing :
            ‖((0 : EuclideanSpace ℝ ι), (0 : ℝ), EuclideanSpace.single k (1 : ℝ))‖ = 1 := by
          simp [Prod.norm_def, PiLp.norm_single]
        rw [norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs]
        exact ((fderiv ℝ F p).le_opNorm _).trans (by rw [hsing, mul_one]; exact hM)
    _ = (Fintype.card ι : ℝ) * M := by simp

private lemma abs_jetFDerivScalar_le
    {F : EuclideanSpace ℝ ι × ℝ × EuclideanSpace ℝ ι → ℝ}
    {p : EuclideanSpace ℝ ι × ℝ × EuclideanSpace ℝ ι} {M : ℝ} (hM : ‖fderiv ℝ F p‖ ≤ M) :
    |jetFDerivScalar F p| ≤ M := by
  have h1 : ‖((0 : EuclideanSpace ℝ ι), (1 : ℝ), (0 : EuclideanSpace ℝ ι))‖ = 1 := by
    simp [Prod.norm_def]
  exact ((fderiv ℝ F p).le_opNorm _).trans (by rw [h1, mul_one]; exact hM)

private lemma jetSegment_sub_eq [DecidableEq ι]
    {F : EuclideanSpace ℝ ι × ℝ × EuclideanSpace ℝ ι → ℝ}
    {G : Set (EuclideanSpace ℝ ι × ℝ × EuclideanSpace ℝ ι)} (hG : IsOpen G)
    (hF : ContDiffOn ℝ 1 F G) {u v : EuclideanSpace ℝ ι → ℝ} {z : EuclideanSpace ℝ ι}
    (huv_diff : DifferentiableAt ℝ u z ∧ DifferentiableAt ℝ v z)
    (hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, jetSegment (u := u) (v := v) z t ∈ G) :
    F (z, u z, ∇ u z) - F (z, v z, ∇ v z) =
      (∫ t in (0 : ℝ)..1, jetFDerivScalar F (jetSegment (u := u) (v := v) z t)) * (u z - v z) +
        fderiv ℝ (u - v) z
          (∫ t in (0 : ℝ)..1, jetFDerivVec F (jetSegment (u := u) (v := v) z t)) := by
  let γ := jetSegment (u := u) (v := v) z
  let cF : ℝ → ℝ := fun t ↦ jetFDerivScalar F (γ t)
  let βF : ℝ → EuclideanSpace ℝ ι := fun t ↦ jetFDerivVec F (γ t)
  have hγ_cont : ContinuousOn γ (Set.Icc 0 1) := continuousOn_jetSegment_Icc z
  have hFd_cont : ContinuousOn (fderiv ℝ F) G := hF.continuousOn_fderiv_of_isOpen hG le_rfl
  have hcomp_cont : ContinuousOn (fun t ↦ fderiv ℝ F (γ t)) (Set.Icc 0 1) :=
    hFd_cont.comp hγ_cont fun t ht ↦ hseg t ht
  have hcF_cont : ContinuousOn cF (Set.Icc 0 1) :=
    (ContinuousLinearMap.apply ℝ ℝ
      ((0 : EuclideanSpace ℝ ι), (1 : ℝ), 0)).continuous.comp_continuousOn hcomp_cont
  have hβF_cont : ContinuousOn βF (Set.Icc 0 1) := by
    have hβF_eq : βF = ∑ k ∈ Finset.univ, fun t ↦
        fderiv ℝ F (γ t) ((0 : EuclideanSpace ℝ ι), (0 : ℝ), EuclideanSpace.single k 1) •
          EuclideanSpace.single k (1 : ℝ) := by
      funext t; simp [βF, jetFDerivVec]
    rw [hβF_eq]
    exact Finset.sum_induction _ (fun g ↦ ContinuousOn g (Set.Icc 0 1))
      (fun _ _ hg₁ hg₂ ↦ hg₁.add hg₂) continuousOn_const fun k _ ↦
      ((ContinuousLinearMap.apply ℝ ℝ
        ((0 : EuclideanSpace ℝ ι), (0 : ℝ),
          EuclideanSpace.single k 1)).continuous.comp_continuousOn
        hcomp_cont).smul continuousOn_const
  have hder : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (F ∘ γ) (cF t * (u z - v z) + inner ℝ (∇ u z - ∇ v z) (βF t)) t := by
    intro t ht
    have hFt := (hF.contDiffAt (hG.mem_nhds (hseg t ht))).differentiableAt one_ne_zero
    have hcomp := hFt.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_jetSegment (u := u) (v := v) z t)
    refine hcomp.congr_deriv ?_
    simpa [cF, βF, γ, jetFDerivScalar, jetFDerivVec, mul_comm] using
      fderiv_apply_zero_prod (fderiv ℝ F (γ t)) (u z - v z) (∇ u z - ∇ v z)
  have hcont_val : ContinuousOn (fun t ↦ cF t * (u z - v z) + inner ℝ (∇ u z - ∇ v z) (βF t))
      (Set.Icc 0 1) :=
    (hcF_cont.mul continuousOn_const).add (continuousOn_const.inner hβF_cont)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    (hF.continuousOn.comp hγ_cont fun t ht ↦ hseg t ht)
    (fun t ht ↦ hder t ⟨ht.1.le, ht.2.le⟩) (hcont_val.intervalIntegrable_of_Icc zero_le_one)
  have h0 : (F ∘ γ) 0 = F (z, v z, ∇ v z) := by simp [γ, jetSegment_zero]
  have h1 : (F ∘ γ) 1 = F (z, u z, ∇ u z) := by simp [γ, jetSegment_one]
  rw [h0, h1] at hftc
  rw [← hftc]
  have hi1 : IntervalIntegrable (fun t ↦ cF t * (u z - v z)) MeasureTheory.volume 0 1 :=
    (hcF_cont.mul continuousOn_const).intervalIntegrable_of_Icc zero_le_one
  have hi2 : IntervalIntegrable (fun t ↦ inner ℝ (∇ u z - ∇ v z) (βF t)) MeasureTheory.volume 0 1 :=
    (continuousOn_const.inner hβF_cont).intervalIntegrable_of_Icc zero_le_one
  have hiβ : IntervalIntegrable βF MeasureTheory.volume 0 1 :=
    hβF_cont.intervalIntegrable_of_Icc zero_le_one
  rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_mul_const]
  congr 1
  have hint_in : (∫ t in (0 : ℝ)..1, inner ℝ (∇ u z - ∇ v z) (βF t)) =
      inner ℝ (∇ u z - ∇ v z) (∫ t in (0 : ℝ)..1, βF t) := by
    have hc := (innerSL ℝ (∇ u z - ∇ v z)).intervalIntegral_comp_comm hiβ
    simpa only [innerSL_apply_apply] using hc
  rw [hint_in, ← TauCeti.gradient_sub huv_diff.1 huv_diff.2, inner_gradient_left]

private lemma dist_jetSegment_le {u v : EuclideanSpace ℝ ι → ℝ} (x z : EuclideanSpace ℝ ι)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) {δ : ℝ}
    (hx : dist z x < δ) (hu : dist (u z) (u x) < δ) (hv : dist (v z) (v x) < δ)
    (hgu : dist (∇ u z) (∇ u x) < δ) (hgv : dist (∇ v z) (∇ v x) < δ) :
    dist (jetSegment (u := u) (v := v) z t) (jetSegment (u := u) (v := v) x t) < δ := by
  have ht0 : 0 ≤ t := ht.1
  have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  have hmid_s : dist ((1 - t) * v z + t * u z) ((1 - t) * v x + t * u x) < δ := by
    rw [Real.dist_eq] at hu hv ⊢
    calc |(1 - t) * v z + t * u z - ((1 - t) * v x + t * u x)|
        = |(1 - t) * (v z - v x) + t * (u z - u x)| := by congr 1; ring
      _ ≤ |(1 - t) * (v z - v x)| + |t * (u z - u x)| := abs_add_le _ _
      _ = (1 - t) * |v z - v x| + t * |u z - u x| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ht1, abs_of_nonneg ht0]
      _ < (1 - t) * δ + t * δ := by
          rcases eq_or_lt_of_le ht0 with rfl | ht0_pos
          · simp only [sub_zero, one_mul, zero_mul, add_zero]; exact hv
          · rcases eq_or_lt_of_le ht1 with h10 | ht1_pos
            · have hteq : t = 1 := by linarith
              subst hteq; simp only [sub_self, zero_mul, one_mul, zero_add]; exact hu
            · exact add_lt_add (mul_lt_mul_of_pos_left hv ht1_pos)
                (mul_lt_mul_of_pos_left hu ht0_pos)
      _ = δ := by linarith
  have hmid_q : dist ((1 - t) • ∇ v z + t • ∇ u z) ((1 - t) • ∇ v x + t • ∇ u x) < δ := by
    rw [dist_eq_norm] at hgu hgv ⊢
    calc ‖(1 - t) • ∇ v z + t • ∇ u z - ((1 - t) • ∇ v x + t • ∇ u x)‖
        = ‖(1 - t) • (∇ v z - ∇ v x) + t • (∇ u z - ∇ u x)‖ := by congr 1; module
      _ ≤ ‖(1 - t) • (∇ v z - ∇ v x)‖ + ‖t • (∇ u z - ∇ u x)‖ := norm_add_le _ _
      _ = (1 - t) * ‖∇ v z - ∇ v x‖ + t * ‖∇ u z - ∇ u x‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ht1, Real.norm_of_nonneg ht0]
      _ < (1 - t) * δ + t * δ := by
          rcases eq_or_lt_of_le ht0 with rfl | ht0_pos
          · simp only [sub_zero, one_mul, zero_mul, add_zero]; exact hgv
          · rcases eq_or_lt_of_le ht1 with h10 | ht1_pos
            · have hteq : t = 1 := by linarith
              subst hteq; simp only [sub_self, zero_mul, one_mul, zero_add]; exact hgu
            · exact add_lt_add (mul_lt_mul_of_pos_left hgv ht1_pos)
                (mul_lt_mul_of_pos_left hgu ht0_pos)
      _ = δ := by linarith
  simp only [jetSegment, Prod.dist_eq, max_lt_iff]
  exact ⟨hx, hmid_s, hmid_q⟩

private lemma locally_bounded_jetSegment_fderiv
    {F : EuclideanSpace ℝ ι × ℝ × EuclideanSpace ℝ ι → ℝ}
    {G : Set (EuclideanSpace ℝ ι × ℝ × EuclideanSpace ℝ ι)} (hG : IsOpen G)
    (hF : ContDiffOn ℝ 1 F G) {U : Set (EuclideanSpace ℝ ι)}
    {u v : EuclideanSpace ℝ ι → ℝ}
    (hucd : ∀ x ∈ U, ContDiffAt ℝ 2 u x) (hvcd : ∀ x ∈ U, ContDiffAt ℝ 2 v x)
    (hseg : ∀ x ∈ U, ∀ t ∈ Set.Icc (0 : ℝ) 1, jetSegment (u := u) (v := v) x t ∈ G)
    {x : EuclideanSpace ℝ ι} (hx : x ∈ U) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ z in 𝓝 x,
      (∀ t ∈ Set.Icc (0 : ℝ) 1, jetSegment (u := u) (v := v) z t ∈ G) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖fderiv ℝ F (jetSegment (u := u) (v := v) z t)‖ ≤ M := by
  let K : Set (EuclideanSpace ℝ ι × ℝ × EuclideanSpace ℝ ι) :=
    jetSegment (u := u) (v := v) x '' Set.Icc 0 1
  have hK_cpct : IsCompact K := isCompact_Icc.image_of_continuousOn (continuousOn_jetSegment_Icc x)
  have hK_sub : K ⊆ G := by rintro _ ⟨t, ht, rfl⟩; exact hseg x hx t ht
  have hK_ne : K.Nonempty := ⟨jetSegment (u := u) (v := v) x 0, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  have hFd_cont : ContinuousOn (fun p ↦ ‖fderiv ℝ F p‖) G :=
    (hF.continuousOn_fderiv_of_isOpen hG le_rfl).norm
  have hball_cov : ∀ p : K, ∃ r > 0, ∃ C ≥ 0,
      Metric.ball p.1 (2 * r) ⊆ G ∧ ∀ q ∈ Metric.ball p.1 (2 * r), ‖fderiv ℝ F q‖ ≤ C := by
    intro ⟨p, hp⟩
    have hpG : p ∈ G := hK_sub hp
    let C := ‖fderiv ℝ F p‖ + 1
    have hV : {q | q ∈ G ∧ ‖fderiv ℝ F q‖ < C} ∈ 𝓝 p := by
      have hc := (hFd_cont p hpG).continuousAt (hG.mem_nhds hpG)
      exact Filter.inter_mem (hG.mem_nhds hpG)
        (hc.eventually (gt_mem_nhds (lt_add_one ‖fderiv ℝ F p‖)))
    obtain ⟨R, hR, hRsub⟩ := Metric.mem_nhds_iff.mp hV
    refine ⟨R / 2, half_pos hR, C, by positivity [norm_nonneg (fderiv ℝ F p)], ?_, ?_⟩
    · intro q hq; exact (hRsub (by simpa [mul_div_cancel₀ R two_ne_zero] using hq)).1
    · intro q hq; exact (hRsub (by simpa [mul_div_cancel₀ R two_ne_zero] using hq)).2.le
  choose r hr C hC hRG hRC using hball_cov
  have hcovK : K ⊆ ⋃ p : K, Metric.ball p.1 (r p) := fun p hp ↦
    Set.mem_iUnion.mpr ⟨⟨p, hp⟩, mem_ball_self (hr ⟨p, hp⟩)⟩
  obtain ⟨S, hScov⟩ := hK_cpct.elim_finite_subcover (fun p : K ↦ Metric.ball p.1 (r p))
    (fun _ ↦ isOpen_ball) hcovK
  have hS_ne : S.Nonempty := by
    obtain ⟨p0, hp0⟩ := hK_ne
    obtain ⟨q, hqS, _⟩ := Set.mem_iUnion₂.mp (hScov hp0)
    exact ⟨q, hqS⟩
  let δ : ℝ := S.inf' hS_ne r
  have hδ : 0 < δ := (Finset.lt_inf'_iff hS_ne).mpr fun p _ ↦ hr p
  let M : ℝ := S.sup' hS_ne C
  have hM : 0 ≤ M := by
    obtain ⟨p0, hp0S⟩ := hS_ne
    exact (hC p0).trans (Finset.le_sup' C hp0S)
  have hnhds : ∀ᶠ z in 𝓝 x,
      dist z x < δ ∧ dist (u z) (u x) < δ ∧ dist (v z) (v x) < δ ∧
      dist (∇ u z) (∇ u x) < δ ∧ dist (∇ v z) (∇ v x) < δ :=
    Filter.inter_mem (Metric.ball_mem_nhds x hδ)
      (Filter.inter_mem
        ((hucd x hx).continuousAt.tendsto.eventually (Metric.ball_mem_nhds (u x) hδ))
      (Filter.inter_mem
        ((hvcd x hx).continuousAt.tendsto.eventually (Metric.ball_mem_nhds (v x) hδ))
      (Filter.inter_mem
        (((hucd x hx).gradient_right (m := 1) le_rfl).continuousAt.tendsto.eventually
          (Metric.ball_mem_nhds (∇ u x) hδ))
        (((hvcd x hx).gradient_right (m := 1) le_rfl).continuousAt.tendsto.eventually
          (Metric.ball_mem_nhds (∇ v x) hδ)))))
  refine ⟨M, hM, hnhds.mono fun z ⟨hzx, hzu, hzv, hzgu, hzgv⟩ ↦ ?_⟩
  have hpt : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      jetSegment (u := u) (v := v) z t ∈ G ∧
        ‖fderiv ℝ F (jetSegment (u := u) (v := v) z t)‖ ≤ M := by
    intro t ht
    obtain ⟨p0, hp0S, hp0ball⟩ := Set.mem_iUnion₂.mp (hScov ⟨t, ht, rfl⟩)
    have hδ_le : δ ≤ r p0 := Finset.inf'_le r hp0S
    have hdist_zx := dist_jetSegment_le x z ht hzx hzu hzv hzgu hzgv
    have hmem2 : jetSegment (u := u) (v := v) z t ∈ Metric.ball p0.1 (2 * r p0) := by
      rw [Metric.mem_ball] at hp0ball ⊢
      linarith [dist_triangle (jetSegment (u := u) (v := v) z t)
        (jetSegment (u := u) (v := v) x t) p0.1]
    exact ⟨hRG p0 hmem2, (hRC p0 _ hmem2).trans (Finset.le_sup' C hp0S)⟩
  exact ⟨fun t ht ↦ (hpt t ht).1, fun t ht ↦ (hpt t ht).2⟩

private lemma intervalIntegrable_jetFDerivVec [DecidableEq ι]
    {F : EuclideanSpace ℝ ι × ℝ × EuclideanSpace ℝ ι → ℝ}
    {G : Set (EuclideanSpace ℝ ι × ℝ × EuclideanSpace ℝ ι)} (hG : IsOpen G)
    (hF : ContDiffOn ℝ 1 F G) {u v : EuclideanSpace ℝ ι → ℝ} {z : EuclideanSpace ℝ ι}
    (hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, jetSegment (u := u) (v := v) z t ∈ G) :
    IntervalIntegrable (fun t ↦ jetFDerivVec F (jetSegment (u := u) (v := v) z t))
      MeasureTheory.volume 0 1 := by
  have hγ_cont : ContinuousOn (jetSegment (u := u) (v := v) z) (Set.Icc 0 1) :=
    continuousOn_jetSegment_Icc z
  have hcomp_cont : ContinuousOn (fun t ↦ fderiv ℝ F (jetSegment (u := u) (v := v) z t))
      (Set.Icc 0 1) :=
    (hF.continuousOn_fderiv_of_isOpen hG le_rfl).comp hγ_cont fun t ht ↦ hseg t ht
  have hβ_cont : ContinuousOn (fun t ↦ jetFDerivVec F (jetSegment (u := u) (v := v) z t))
      (Set.Icc 0 1) := by
    have hβ_eq : (fun t ↦ jetFDerivVec F (jetSegment (u := u) (v := v) z t)) =
        ∑ k ∈ Finset.univ, fun t ↦
          fderiv ℝ F (jetSegment (u := u) (v := v) z t)
              ((0 : EuclideanSpace ℝ ι), (0 : ℝ), EuclideanSpace.single k 1) •
            EuclideanSpace.single k (1 : ℝ) := by
      funext t; simp [jetFDerivVec]
    rw [hβ_eq]
    exact Finset.sum_induction _ (fun g ↦ ContinuousOn g (Set.Icc 0 1))
      (fun _ _ hg₁ hg₂ ↦ hg₁.add hg₂) continuousOn_const fun k _ ↦
      ((ContinuousLinearMap.apply ℝ ℝ
        ((0 : EuclideanSpace ℝ ι), (0 : ℝ),
          EuclideanSpace.single k 1)).continuous.comp_continuousOn
        hcomp_cont).smul continuousOn_const
  exact hβ_cont.intervalIntegrable_of_Icc zero_le_one

private lemma intervalIntegrable_jetFDerivScalar
    {F : EuclideanSpace ℝ ι × ℝ × EuclideanSpace ℝ ι → ℝ}
    {G : Set (EuclideanSpace ℝ ι × ℝ × EuclideanSpace ℝ ι)} (hG : IsOpen G)
    (hF : ContDiffOn ℝ 1 F G) {u v : EuclideanSpace ℝ ι → ℝ} {z : EuclideanSpace ℝ ι}
    (hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, jetSegment (u := u) (v := v) z t ∈ G) :
    IntervalIntegrable (fun t ↦ jetFDerivScalar F (jetSegment (u := u) (v := v) z t))
      MeasureTheory.volume 0 1 := by
  have hγ_cont : ContinuousOn (jetSegment (u := u) (v := v) z) (Set.Icc 0 1) :=
    continuousOn_jetSegment_Icc z
  have hcomp_cont : ContinuousOn (fun t ↦ fderiv ℝ F (jetSegment (u := u) (v := v) z t))
      (Set.Icc 0 1) :=
    (hF.continuousOn_fderiv_of_isOpen hG le_rfl).comp hγ_cont fun t ht ↦ hseg t ht
  have hc_cont : ContinuousOn (fun t ↦ jetFDerivScalar F (jetSegment (u := u) (v := v) z t))
      (Set.Icc 0 1) :=
    (ContinuousLinearMap.apply ℝ ℝ
      ((0 : EuclideanSpace ℝ ι), (1 : ℝ), 0)).continuous.comp_continuousOn hcomp_cont
  exact hc_cont.intervalIntegrable_of_Icc zero_le_one

/-- **Strong tangency principle for quasilinear elliptic equations.**
Let `Ω ⊆ ℝⁿ` be a preconnected open set and let `G ⊆ ℝⁿ × ℝ × ℝⁿ` be an open jet domain on which
each matrix entry `(x, z, q) ↦ a (x, z, q) i j` and the lower-order term `(x, z, q) ↦ b (x, z, q)`
are `C¹`. Suppose `u, v : ℝⁿ → ℝ` are `C²` on `Ω` with `u ≤ v` on `Ω`, `u p = v p` at some
`p ∈ Ω`, the convex jet segment `(x, (1 - t) v x + t u x, (1 - t) ∇ v x + t ∇ u x)` stays in `G`
for all `x ∈ Ω` and `t ∈ [0, 1]`, `a` is locally uniformly elliptic with locally bounded trace along
`(x, u x, ∇ u x)`, and `Q v ≤ Q u` on `Ω`. Then `u = v` on `Ω`. No sign condition on `∂_z b` is
required. -/
theorem eqOn_of_quasilinearElliptic_le_of_eq [DecidableEq ι]
    {Ω : Set (EuclideanSpace ℝ ι)} {p : EuclideanSpace ℝ ι}
    (hΩ : IsOpen Ω) (hp : p ∈ Ω) (hΩconn : IsPreconnected Ω)
    {G : Set (EuclideanSpace ℝ ι × ℝ × EuclideanSpace ℝ ι)} (hG : IsOpen G)
    {a : EuclideanSpace ℝ ι × ℝ × EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {b : EuclideanSpace ℝ ι × ℝ × EuclideanSpace ℝ ι → ℝ}
    (ha_cd : ∀ i j, ContDiffOn ℝ 1 (fun q ↦ a q i j) G)
    (hb_cd : ContDiffOn ℝ 1 b G)
    {u v : EuclideanSpace ℝ ι → ℝ}
    (hucd : ∀ x ∈ Ω, ContDiffAt ℝ 2 u x) (hvcd : ∀ x ∈ Ω, ContDiffAt ℝ 2 v x)
    (hseg : ∀ x ∈ Ω, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (x, (1 - t) * v x + t * u x, (1 - t) • ∇ v x + t • ∇ u x) ∈ G)
    (ha_ell : ∀ x ∈ Ω, ∃ lam > 0, ∀ᶠ z in 𝓝 x,
      ∀ ξ : EuclideanSpace ℝ ι, lam * ‖ξ‖ ^ 2 ≤ (a (z, u z, ∇ u z)).toQuadraticForm' ξ)
    (ha_tr : ∀ x ∈ Ω, (𝓝 x).IsBoundedUnder (· ≤ ·) fun z ↦ (a (z, u z, ∇ u z)).trace)
    (hQ : ∀ x ∈ Ω, quasilinearEllipticOp a b v x ≤ quasilinearEllipticOp a b u x)
    (hle : ∀ x ∈ Ω, u x ≤ v x) (heq : u p = v p) :
    EqOn u v Ω := by
  let A : EuclideanSpace ℝ ι → Matrix ι ι ℝ := fun z ↦ a (z, u z, ∇ u z)
  let cF_op : (EuclideanSpace ℝ ι × ℝ × EuclideanSpace ℝ ι → ℝ) →
      EuclideanSpace ℝ ι → ℝ := fun F z ↦
    ∫ t in (0 : ℝ)..1, jetFDerivScalar F (jetSegment (u := u) (v := v) z t)
  let βF_op : (EuclideanSpace ℝ ι × ℝ × EuclideanSpace ℝ ι → ℝ) →
      EuclideanSpace ℝ ι → EuclideanSpace ℝ ι := fun F z ↦
    ∫ t in (0 : ℝ)..1, jetFDerivVec F (jetSegment (u := u) (v := v) z t)
  let D2v : ι → ι → EuclideanSpace ℝ ι → ℝ := fun i j z ↦
    fderiv ℝ (fderiv ℝ v) z (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
  let β : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι := fun z ↦
    (∑ i : ι, ∑ j : ι, D2v i j z • βF_op (fun q ↦ a q i j) z) + βF_op b z
  let c : EuclideanSpace ℝ ι → ℝ := fun z ↦
    -((∑ i : ι, ∑ j : ι, D2v i j z * cF_op (fun q ↦ a q i j) z) + cF_op b z)
  have hβ_bdd : ∀ x ∈ Ω, (𝓝 x).IsBoundedUnder (· ≤ ·) fun z ↦ ‖β z‖ := by
    intro x hx
    obtain ⟨Mb, hMb0, hMb_ev⟩ := locally_bounded_jetSegment_fderiv hG hb_cd hucd hvcd hseg hx
    have ha_ev : ∀ i j, ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ z in 𝓝 x,
        (∀ t ∈ Set.Icc (0 : ℝ) 1, jetSegment (u := u) (v := v) z t ∈ G) ∧
        ∀ t ∈ Set.Icc (0 : ℝ) 1,
          ‖fderiv ℝ (fun q ↦ a q i j) (jetSegment (u := u) (v := v) z t)‖ ≤ M :=
      fun i j ↦ locally_bounded_jetSegment_fderiv hG (ha_cd i j) hucd hvcd hseg hx
    choose Ma hMa0 hMa_ev using ha_ev
    have hD2_cont : ∀ i j, ContinuousAt (D2v i j) x := fun i j ↦ by
      have h2 := ((hvcd x hx).fderiv_right (m := 1) le_rfl).continuousAt_fderiv one_ne_zero
      exact (h2.clm_apply continuousAt_const).clm_apply continuousAt_const
    have hD2_bdd : ∀ i j, ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ z in 𝓝 x, |D2v i j z| ≤ K := fun i j ↦ by
      refine ⟨‖D2v i j x‖ + 1, by positivity, ?_⟩
      filter_upwards [(hD2_cont i j).norm.eventually
        (gt_mem_nhds (lt_add_one ‖D2v i j x‖))] with z hz
      simpa [Real.norm_eq_abs] using hz.le
    choose K hK0 hK_ev using hD2_bdd
    have hMa_all : ∀ᶠ z in 𝓝 x, ∀ i j,
        (∀ t ∈ Set.Icc (0 : ℝ) 1, jetSegment (u := u) (v := v) z t ∈ G) ∧
        ∀ t ∈ Set.Icc (0 : ℝ) 1,
          ‖fderiv ℝ (fun q ↦ a q i j) (jetSegment (u := u) (v := v) z t)‖ ≤ Ma i j := by
      rw [Filter.eventually_all]; intro i; rw [Filter.eventually_all]; intro j; exact hMa_ev i j
    have hK_all : ∀ᶠ z in 𝓝 x, ∀ i j, |D2v i j z| ≤ K i j := by
      rw [Filter.eventually_all]; intro i; rw [Filter.eventually_all]; intro j; exact hK_ev i j
    refine isBoundedUnder_of_eventually_le (a := (∑ i : ι, ∑ j : ι,
        K i j * ((Fintype.card ι : ℝ) * Ma i j)) + (Fintype.card ι : ℝ) * Mb) ?_
    filter_upwards [hMb_ev, hMa_all, hK_all] with z ⟨hzb_seg, hzb⟩ hza hzK
    have hnorm_βF : ∀ {F : EuclideanSpace ℝ ι × ℝ × EuclideanSpace ℝ ι → ℝ} {M : ℝ},
        ContDiffOn ℝ 1 F G →
        (∀ t ∈ Set.Icc (0 : ℝ) 1, jetSegment (u := u) (v := v) z t ∈ G) →
        0 ≤ M → (∀ t ∈ Set.Icc (0 : ℝ) 1, ‖fderiv ℝ F (jetSegment (u := u) (v := v) z t)‖ ≤ M) →
        ‖βF_op F z‖ ≤ (Fintype.card ι : ℝ) * M := by
      intro F M hFcd hzseg hM0 hzM
      calc ‖βF_op F z‖
          ≤ ∫ t in (0 : ℝ)..1, ‖jetFDerivVec F (jetSegment (u := u) (v := v) z t)‖ :=
            intervalIntegral.norm_integral_le_integral_norm zero_le_one
        _ ≤ ∫ _t in (0 : ℝ)..1, (Fintype.card ι : ℝ) * M := by
            refine intervalIntegral.integral_mono_on zero_le_one
              (intervalIntegrable_jetFDerivVec hG hFcd hzseg).norm intervalIntegrable_const
              fun t ht ↦ norm_jetFDerivVec_le (hzM t ht)
        _ = (Fintype.card ι : ℝ) * M := by simp
    have hβb : ‖βF_op b z‖ ≤ (Fintype.card ι : ℝ) * Mb := hnorm_βF hb_cd hzb_seg hMb0 hzb
    have hβa : ∀ i j, ‖D2v i j z • βF_op (fun q ↦ a q i j) z‖ ≤
        K i j * ((Fintype.card ι : ℝ) * Ma i j) := fun i j ↦ by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (hzK i j) (hnorm_βF (ha_cd i j) (hza i j).1 (hMa0 i j) (hza i j).2)
        (norm_nonneg _) (hK0 i j)
    calc ‖β z‖
        ≤ ‖∑ i : ι, ∑ j : ι, D2v i j z • βF_op (fun q ↦ a q i j) z‖ + ‖βF_op b z‖ :=
          norm_add_le _ _
      _ ≤ (∑ i : ι, ∑ j : ι, ‖D2v i j z • βF_op (fun q ↦ a q i j) z‖) + ‖βF_op b z‖ := by
          gcongr; exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ norm_sum_le _ _)
      _ ≤ (∑ i : ι, ∑ j : ι, K i j * ((Fintype.card ι : ℝ) * Ma i j)) +
            (Fintype.card ι : ℝ) * Mb := by
          gcongr with i _ j _; exact hβa i j
  have hc_bdd : ∀ x ∈ Ω, (𝓝 x).IsBoundedUnder (· ≤ ·) c := by
    intro x hx
    obtain ⟨Mb, hMb0, hMb_ev⟩ := locally_bounded_jetSegment_fderiv hG hb_cd hucd hvcd hseg hx
    have ha_ev : ∀ i j, ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ z in 𝓝 x,
        (∀ t ∈ Set.Icc (0 : ℝ) 1, jetSegment (u := u) (v := v) z t ∈ G) ∧
        ∀ t ∈ Set.Icc (0 : ℝ) 1,
          ‖fderiv ℝ (fun q ↦ a q i j) (jetSegment (u := u) (v := v) z t)‖ ≤ M :=
      fun i j ↦ locally_bounded_jetSegment_fderiv hG (ha_cd i j) hucd hvcd hseg hx
    choose Ma hMa0 hMa_ev using ha_ev
    have hD2_cont : ∀ i j, ContinuousAt (D2v i j) x := fun i j ↦ by
      have h2 := ((hvcd x hx).fderiv_right (m := 1) le_rfl).continuousAt_fderiv one_ne_zero
      exact (h2.clm_apply continuousAt_const).clm_apply continuousAt_const
    have hD2_bdd : ∀ i j, ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ z in 𝓝 x, |D2v i j z| ≤ K := fun i j ↦ by
      refine ⟨‖D2v i j x‖ + 1, by positivity, ?_⟩
      filter_upwards [(hD2_cont i j).norm.eventually
        (gt_mem_nhds (lt_add_one ‖D2v i j x‖))] with z hz
      simpa [Real.norm_eq_abs] using hz.le
    choose K hK0 hK_ev using hD2_bdd
    have hMa_all : ∀ᶠ z in 𝓝 x, ∀ i j,
        (∀ t ∈ Set.Icc (0 : ℝ) 1, jetSegment (u := u) (v := v) z t ∈ G) ∧
        ∀ t ∈ Set.Icc (0 : ℝ) 1,
          ‖fderiv ℝ (fun q ↦ a q i j) (jetSegment (u := u) (v := v) z t)‖ ≤ Ma i j := by
      rw [Filter.eventually_all]; intro i; rw [Filter.eventually_all]; intro j; exact hMa_ev i j
    have hK_all : ∀ᶠ z in 𝓝 x, ∀ i j, |D2v i j z| ≤ K i j := by
      rw [Filter.eventually_all]; intro i; rw [Filter.eventually_all]; intro j; exact hK_ev i j
    refine isBoundedUnder_of_eventually_le (a := (∑ i : ι, ∑ j : ι, K i j * Ma i j) + Mb) ?_
    filter_upwards [hMb_ev, hMa_all, hK_all] with z ⟨hzb_seg, hzb⟩ hza hzK
    have habs_cF : ∀ {F : EuclideanSpace ℝ ι × ℝ × EuclideanSpace ℝ ι → ℝ} {M : ℝ},
        ContDiffOn ℝ 1 F G →
        (∀ t ∈ Set.Icc (0 : ℝ) 1, jetSegment (u := u) (v := v) z t ∈ G) →
        0 ≤ M → (∀ t ∈ Set.Icc (0 : ℝ) 1, ‖fderiv ℝ F (jetSegment (u := u) (v := v) z t)‖ ≤ M) →
        |cF_op F z| ≤ M := by
      intro F M hFcd hzseg hM0 hzM
      rw [← Real.norm_eq_abs]
      calc ‖cF_op F z‖
          ≤ ∫ t in (0 : ℝ)..1, ‖jetFDerivScalar F (jetSegment (u := u) (v := v) z t)‖ :=
            intervalIntegral.norm_integral_le_integral_norm zero_le_one
        _ ≤ ∫ _t in (0 : ℝ)..1, M := by
            refine intervalIntegral.integral_mono_on zero_le_one
              (intervalIntegrable_jetFDerivScalar hG hFcd hzseg).norm intervalIntegrable_const
              fun t ht ↦ by
                simpa [Real.norm_eq_abs] using abs_jetFDerivScalar_le (hzM t ht)
        _ = M := by simp
    have hcb : |cF_op b z| ≤ Mb := habs_cF hb_cd hzb_seg hMb0 hzb
    have hca : ∀ i j, |D2v i j z * cF_op (fun q ↦ a q i j) z| ≤ K i j * Ma i j := fun i j ↦ by
      rw [abs_mul]
      exact mul_le_mul (hzK i j) (habs_cF (ha_cd i j) (hza i j).1 (hMa0 i j) (hza i j).2)
        (abs_nonneg _) (hK0 i j)
    calc c z
        ≤ |c z| := le_abs_self _
      _ = |(∑ i : ι, ∑ j : ι, D2v i j z * cF_op (fun q ↦ a q i j) z) + cF_op b z| := abs_neg _
      _ ≤ |∑ i : ι, ∑ j : ι, D2v i j z * cF_op (fun q ↦ a q i j) z| + |cF_op b z| :=
          abs_add_le _ _
      _ ≤ (∑ i : ι, ∑ j : ι, |D2v i j z * cF_op (fun q ↦ a q i j) z|) + |cF_op b z| := by
          gcongr
          exact (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _)
      _ ≤ (∑ i : ι, ∑ j : ι, K i j * Ma i j) + Mb := by
          gcongr with i _ j _; exact hca i j
  have hL : ∀ z ∈ Ω, 0 ≤
      ∑ i, ∑ j, A z i j * fderiv ℝ (fderiv ℝ (u - v)) z (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) + fderiv ℝ (u - v) z (β z) - c z * (u z - v z) := by
    intro z hz
    have hdiff_u : DifferentiableAt ℝ u z := (hucd z hz).differentiableAt (by simp)
    have hdiff_v : DifferentiableAt ℝ v z := (hvcd z hz).differentiableAt (by simp)
    have hdiff_du : DifferentiableAt ℝ (fderiv ℝ u) z :=
      ((hucd z hz).fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
    have hdiff_dv : DifferentiableAt ℝ (fderiv ℝ v) z :=
      ((hvcd z hz).fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
    have hD2_sub (i j : ι) :
        fderiv ℝ (fderiv ℝ (u - v)) z (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
          fderiv ℝ (fderiv ℝ u) z (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) -
            D2v i j z := by
      have hfsub : fderiv ℝ (u - v) =ᶠ[𝓝 z] fderiv ℝ u - fderiv ℝ v := by
        have hnhds : Ω ∈ 𝓝 z := hΩ.mem_nhds hz
        filter_upwards [hnhds] with y hy
        exact fderiv_sub ((hucd y hy).differentiableAt (by simp))
          ((hvcd y hy).differentiableAt (by simp))
      rw [hfsub.fderiv_eq, fderiv_sub hdiff_du hdiff_dv, sub_apply, sub_apply]
    have ha_sub (i j : ι) :
        a (z, u z, ∇ u z) i j - a (z, v z, ∇ v z) i j =
          cF_op (fun q ↦ a q i j) z * (u z - v z) +
            fderiv ℝ (u - v) z (βF_op (fun q ↦ a q i j) z) :=
      jetSegment_sub_eq hG (ha_cd i j) ⟨hdiff_u, hdiff_v⟩ (hseg z hz)
    have hb_sub :
        b (z, u z, ∇ u z) - b (z, v z, ∇ v z) =
          cF_op b z * (u z - v z) + fderiv ℝ (u - v) z (βF_op b z) :=
      jetSegment_sub_eq hG hb_cd ⟨hdiff_u, hdiff_v⟩ (hseg z hz)
    have hQdiff : 0 ≤ quasilinearEllipticOp a b u z - quasilinearEllipticOp a b v z :=
      sub_nonneg.mpr (hQ z hz)
    have hsum_id :
        quasilinearEllipticOp a b u z - quasilinearEllipticOp a b v z =
          ∑ i, ∑ j, A z i j * fderiv ℝ (fderiv ℝ (u - v)) z (EuclideanSpace.single i 1)
            (EuclideanSpace.single j 1) + fderiv ℝ (u - v) z (β z) - c z * (u z - v z) := by
      simp only [quasilinearEllipticOp_apply, A, β, c, hD2_sub, map_add, map_sum, map_smul,
        smul_eq_mul]
      have hterm :
          (∑ i, ∑ j, a (z, u z, ∇ u z) i j *
              fderiv ℝ (fderiv ℝ u) z (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
            b (z, u z, ∇ u z)) -
          (∑ i, ∑ j, a (z, v z, ∇ v z) i j * D2v i j z + b (z, v z, ∇ v z)) =
          ∑ i, ∑ j, a (z, u z, ∇ u z) i j *
            (fderiv ℝ (fderiv ℝ u) z (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) -
              D2v i j z) +
          ∑ i, ∑ j, (a (z, u z, ∇ u z) i j - a (z, v z, ∇ v z) i j) * D2v i j z +
          (b (z, u z, ∇ u z) - b (z, v z, ∇ v z)) := by
        simp only [mul_sub, sub_mul, Finset.sum_sub_distrib, D2v]
        ring
      rw [hterm]
      simp_rw [ha_sub]
      rw [hb_sub]
      have hfac1 :
          ∑ i : ι, ∑ j : ι,
            (cF_op (fun q ↦ a q i j) z * (u z - v z) +
              (fderiv ℝ (u - v) z) (βF_op (fun q ↦ a q i j) z)) * D2v i j z =
          (∑ i : ι, ∑ j : ι, D2v i j z * cF_op (fun q ↦ a q i j) z) * (u z - v z) +
            ∑ i : ι, ∑ j : ι, D2v i j z * (fderiv ℝ (u - v) z) (βF_op (fun q ↦ a q i j) z) := by
        simp only [add_mul, Finset.sum_add_distrib, Finset.sum_mul]
        congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hfac1]
      ring
    linarith
  have hzero := eqOn_of_sum_mul_fderiv_fderiv_add_fderiv_sub_mul_le_of_le_of_eq
    (u := u - v) (v := 0) hΩ hp hΩconn (fun x hx ↦ (hucd x hx).sub (hvcd x hx))
    (fun _ _ ↦ contDiffAt_const) ha_ell ha_tr hβ_bdd hc_bdd
    (fun z hz ↦ by
      have h0_f : fderiv ℝ (0 : EuclideanSpace ℝ ι → ℝ) z = 0 :=
        (hasFDerivAt_const (0 : ℝ) z).fderiv
      have h0_ff : fderiv ℝ (fderiv ℝ (0 : EuclideanSpace ℝ ι → ℝ)) z = 0 := by
        have h0_fun : fderiv ℝ (0 : EuclideanSpace ℝ ι → ℝ) = fun _ ↦ 0 :=
          funext fun y ↦ (hasFDerivAt_const (0 : ℝ) y).fderiv
        rw [h0_fun]
        exact (hasFDerivAt_const (0 : StrongDual ℝ (EuclideanSpace ℝ ι)) z).fderiv
      simpa only [Pi.zero_apply, h0_f, h0_ff, zero_apply, mul_zero, Finset.sum_const_zero,
        zero_add, add_zero, sub_zero, Pi.sub_apply] using hL z hz)
    (fun z hz ↦ by simpa only [Pi.sub_apply, Pi.zero_apply, sub_nonpos] using hle z hz)
    (by simp [heq])
  intro x hx
  have hx0 := hzero hx
  simp only [Pi.sub_apply, Pi.zero_apply, sub_eq_zero] at hx0
  exact hx0

/-- Symmetric equality form of the strong tangency principle for quasilinear elliptic equations:
if `u ≤ v` are `C²` solutions of `quasilinearEllipticOp a b w = 0` on a preconnected open set `Ω`
agreeing at `p ∈ Ω`, then `u = v` on `Ω`. -/
theorem eqOn_of_quasilinearElliptic_eq_of_eq [DecidableEq ι]
    {Ω : Set (EuclideanSpace ℝ ι)} {p : EuclideanSpace ℝ ι}
    (hΩ : IsOpen Ω) (hp : p ∈ Ω) (hΩconn : IsPreconnected Ω)
    {G : Set (EuclideanSpace ℝ ι × ℝ × EuclideanSpace ℝ ι)} (hG : IsOpen G)
    {a : EuclideanSpace ℝ ι × ℝ × EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {b : EuclideanSpace ℝ ι × ℝ × EuclideanSpace ℝ ι → ℝ}
    (ha_cd : ∀ i j, ContDiffOn ℝ 1 (fun q ↦ a q i j) G)
    (hb_cd : ContDiffOn ℝ 1 b G)
    {u v : EuclideanSpace ℝ ι → ℝ}
    (hucd : ∀ x ∈ Ω, ContDiffAt ℝ 2 u x) (hvcd : ∀ x ∈ Ω, ContDiffAt ℝ 2 v x)
    (hseg : ∀ x ∈ Ω, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (x, (1 - t) * v x + t * u x, (1 - t) • ∇ v x + t • ∇ u x) ∈ G)
    (ha_ell : ∀ x ∈ Ω, ∃ lam > 0, ∀ᶠ z in 𝓝 x,
      ∀ ξ : EuclideanSpace ℝ ι, lam * ‖ξ‖ ^ 2 ≤ (a (z, u z, ∇ u z)).toQuadraticForm' ξ)
    (ha_tr : ∀ x ∈ Ω, (𝓝 x).IsBoundedUnder (· ≤ ·) fun z ↦ (a (z, u z, ∇ u z)).trace)
    (hu_sol : ∀ x ∈ Ω, quasilinearEllipticOp a b u x = 0)
    (hv_sol : ∀ x ∈ Ω, quasilinearEllipticOp a b v x = 0)
    (hle : ∀ x ∈ Ω, u x ≤ v x) (heq : u p = v p) :
    EqOn u v Ω :=
  eqOn_of_quasilinearElliptic_le_of_eq hΩ hp hΩconn hG ha_cd hb_cd hucd hvcd hseg ha_ell ha_tr
    (fun x hx ↦ by rw [hu_sol x hx, hv_sol x hx]) hle heq

end QuasilinearTangency

section Witnesses

private lemma harmonic_eq_quasilinearEllipticOp_zero (u : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    quasilinearEllipticOp (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) (fun _ ↦ (0 : ℝ)) u x =
      fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) +
        fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single 1 1) (EuclideanSpace.single 1 1) := by
  simp [quasilinearEllipticOp_apply, Fin.sum_univ_two]

/-- Positive tangency witness: any nonnegative `C²` harmonic function `v` on the unit disk
`ball 0 1 ⊆ ℝ²` vanishing at the origin vanishes identically on `ball 0 1`. -/
theorem harmonic_nonneg_eq_zero_of_zero_witness
    {v : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hvcd : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1, ContDiffAt ℝ 2 v x)
    (hv_harm : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
      fderiv ℝ (fderiv ℝ v) x (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) +
        fderiv ℝ (fderiv ℝ v) x (EuclideanSpace.single 1 1) (EuclideanSpace.single 1 1) = 0)
    (hv_nonneg : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1, 0 ≤ v x)
    (hv_zero : v 0 = 0) :
    EqOn 0 v (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  let a : EuclideanSpace ℝ (Fin 2) × ℝ × EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ :=
    fun _ ↦ 1
  let b : EuclideanSpace ℝ (Fin 2) × ℝ × EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 0
  refine eqOn_of_quasilinearElliptic_eq_of_eq (a := a) (b := b)
    isOpen_ball (mem_ball_self zero_lt_one)
    (convex_ball 0 1).isPreconnected isOpen_univ
    (fun i j ↦ contDiffOn_const) contDiffOn_const
    (fun _ _ ↦ contDiffAt_const) hvcd (fun _ _ _ _ ↦ mem_univ _)
    (fun x _ ↦ ⟨1, zero_lt_one, Eventually.of_forall fun _ ξ ↦ by
      rw [Matrix.toQuadraticForm'_apply, one_mul, Matrix.one_mulVec, dotProduct,
        EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
      simp [sq]⟩)
    (fun x _ ↦ isBoundedUnder_of_eventually_le (a := 2) (Eventually.of_forall fun _ ↦ by
      simp [a]))
    (fun x _ ↦ by
      rw [harmonic_eq_quasilinearEllipticOp_zero]
      have h0_ff : fderiv ℝ (fderiv ℝ (0 : EuclideanSpace ℝ (Fin 2) → ℝ)) x = 0 := by
        have h0_fun : fderiv ℝ (0 : EuclideanSpace ℝ (Fin 2) → ℝ) = fun _ ↦ 0 :=
          funext fun y ↦ (hasFDerivAt_const (0 : ℝ) y).fderiv
        rw [h0_fun]
        exact (hasFDerivAt_const (0 : StrongDual ℝ (EuclideanSpace ℝ (Fin 2))) x).fderiv
      rw [h0_ff]
      simp)
    (fun x hx ↦ by rw [harmonic_eq_quasilinearEllipticOp_zero]; exact hv_harm x hx)
    hv_nonneg hv_zero.symm

/-- Sharpness witness showing uniform ellipticity cannot be dropped: for the degenerate matrix
`a = diag(1, 0)` on `ℝ²`, `u(x) = 0` and `v(x) = (x 1)²` both solve `aᵢⱼ ∂ᵢ∂ⱼ w = 0`, satisfy
`u ≤ v` everywhere and `u 0 = v 0 = 0`, yet `u (0, 1/2) ≠ v (0, 1/2)`. -/
theorem degenerate_elliptic_tangency_fails_witness :
    let a : EuclideanSpace ℝ (Fin 2) × ℝ × EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ :=
      fun _ ↦ Matrix.diagonal ![1, 0]
    let b : EuclideanSpace ℝ (Fin 2) × ℝ × EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 0
    let u : EuclideanSpace ℝ (Fin 2) → ℝ := 0
    let v : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (x 1) ^ 2
    (∀ x : EuclideanSpace ℝ (Fin 2),
      quasilinearEllipticOp a b u x = 0 ∧ quasilinearEllipticOp a b v x = 0) ∧
      (∀ x, u x ≤ v x) ∧ u 0 = v 0 ∧ ¬ EqOn u v (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  intro a b u v
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  have hv_fderiv : ∀ x : EuclideanSpace ℝ (Fin 2), fderiv ℝ v x = (2 * x 1) • p1 := fun x ↦ by
    have hp : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ p1 y) p1 x := p1.hasFDerivAt
    have hsq : HasFDerivAt v ((2 * x 1) • p1) x := by
      simpa [v, p1, mul_comm] using (hp.pow 2)
    exact hsq.fderiv
  have hv_fderiv2 : fderiv ℝ (fderiv ℝ v) = fun _ ↦ (2 : ℝ) • (p1.smulRight p1) := by
    ext x w
    have hl : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (2 * y 1) • p1)
        ((2 : ℝ) • (p1.smulRight p1)) x := by
      have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (2 : ℝ) * p1 y)
          ((2 : ℝ) • p1) x := p1.hasFDerivAt.const_mul (2 : ℝ)
      refine (h1.smul_const p1).congr_fderiv ?_
      ext y z; simp only [smul_apply, ContinuousLinearMap.smulRight_apply,
        smul_eq_mul]; ring
    have hfe : (fun y : EuclideanSpace ℝ (Fin 2) ↦ fderiv ℝ v y) =
        fun y ↦ (2 * y 1) • p1 := funext hv_fderiv
    rw [show fderiv ℝ v = fun y ↦ (2 * y 1) • p1 from hfe, hl.fderiv]
  refine ⟨fun x ↦ ⟨?_, ?_⟩, fun x ↦ sq_nonneg (x 1), by simp [u, v], fun heq ↦ ?_⟩
  · have h0_ff : fderiv ℝ (fderiv ℝ u) x = 0 := by
      have h0_fun : fderiv ℝ u = fun _ ↦ 0 :=
        funext fun y ↦ (hasFDerivAt_const (0 : ℝ) y).fderiv
      rw [h0_fun]
      exact (hasFDerivAt_const (0 : StrongDual ℝ (EuclideanSpace ℝ (Fin 2))) x).fderiv
    simp [quasilinearEllipticOp_apply, a, b, h0_ff]
  · simp [quasilinearEllipticOp_apply, a, b, Fin.sum_univ_two, hv_fderiv2, p1]
  · let p : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 / 2)
    have hp_mem : p ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
      rw [mem_ball, dist_zero_right, PiLp.norm_single]
      norm_num
    have hp_eq := heq hp_mem
    have hp_v : v p = (1 / 2 : ℝ) ^ 2 := by simp [v, p]
    have hp_u : u p = 0 := rfl
    linarith

end Witnesses

end TauCeti.PDE
