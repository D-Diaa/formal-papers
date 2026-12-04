/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.HessianMassEstimate
import PaperLib.Analysis.NonlinearPotentialPDE.KSubharmonicComparison
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Difference Formula and Smooth Convex Truncation for $k$-Hessian Operators

This module establishes the fundamental $k$-Hessian difference estimate and quantitative smooth
convex truncation estimates for smooth $k$-admissible functions:

1. **Fundamental Difference Formula**
   (`PaperLib.Analysis.NonlinearPotentialPDE.diff_kHessianOp_integral_le`):
   via the directional derivative of $S_k$, Fubini, and two-step Piola integration by parts,
   $$
     \Bigl|\int \varphi\,(F_k[u] - F_k[v])\Bigr|
     \le (N - (k - 1)) N^2 B \int_{\mathrm{tsupport}\,\varphi} |u - v|\, S_{k-1}(D^2(u + v)).
   $$
2. **Smooth Convex Truncation** (`PaperLib.Analysis.NonlinearPotentialPDE.smoothTrunc`,
   `PaperLib.Analysis.NonlinearPotentialPDE.truncation_kHessian_error`): an explicit
   $C^3(\mathbb{R})$ convex truncation $\gamma_M(t)$ preserving smooth $k$-admissibility, together
   with an explicit bound $C B (M - 1)^{-\varepsilon} (\int_{B_R(x_0)} (-u))^{k + \varepsilon}$
   for an existentially quantified dimensional higher-moment exponent $\varepsilon > 0$ (from
   `HessianMassEstimate.higher_moment_bound`) and constant $C = C(N, k, r, R) \ge 0$.

## Main declarations

- `PaperLib.Analysis.NonlinearPotentialPDE.elemSymmMatrix_le_add_all`,
  `PaperLib.Analysis.NonlinearPotentialPDE.elemSymmMatrix_nonneg_of_adm`:
  additivity monotonicity and nonnegativity of $S_m$ on $k$-admissible matrices for all $m \le k$.
- `PaperLib.Analysis.NonlinearPotentialPDE.piecewise3`,
  `PaperLib.Analysis.NonlinearPotentialPDE.piecewise3_of_le`,
  `PaperLib.Analysis.NonlinearPotentialPDE.piecewise3_of_lt_le`,
  `PaperLib.Analysis.NonlinearPotentialPDE.piecewise3_of_gt`,
  `PaperLib.Analysis.NonlinearPotentialPDE.continuous_piecewise3`,
  `PaperLib.Analysis.NonlinearPotentialPDE.hasDerivAt_piecewise3`: three-piece real gluing with
  conditional evaluation identities and global continuity and differentiability criteria.
- `PaperLib.Analysis.NonlinearPotentialPDE.hessianMatrix_comp_real`,
  `PaperLib.Analysis.NonlinearPotentialPDE.isKAdmissibleMatrix_hessianMatrix_comp_real`:
  scalar-composition Hessian chain rule and preservation of $k$-admissibility under nondecreasing
  convex $C^2$ post-composition.
- `PaperLib.Analysis.NonlinearPotentialPDE.diff_kHessianOp_integral_le`: fundamental $k$-Hessian
  difference estimate against $C_c^2$ test functions.
- `PaperLib.Analysis.NonlinearPotentialPDE.smoothTrunc`,
  `PaperLib.Analysis.NonlinearPotentialPDE.smoothTrunc_props`: explicit $C^3(\mathbb{R})$ convex
  truncation $\gamma_M$ with derivative, value, and negativity bounds.
- `PaperLib.Analysis.NonlinearPotentialPDE.truncation_kHessian_error`: quantitative truncation
  error bound between $F_k[u]$ and $F_k[\gamma_M \circ u]$ with existentially quantified
  higher-moment exponent $\varepsilon > 0$ and constant $C = C(N, k, r, R) \ge 0$ yielding
  $C B (M - 1)^{-\varepsilon} (\int_{B_R(x_0)} (-u))^{k + \varepsilon}$.
-/

noncomputable section

open Filter Function MeasureTheory Metric Set TauCeti.PDE TopologicalSpace
open scoped ENNReal Matrix NNReal Topology

namespace PaperLib.Analysis.NonlinearPotentialPDE

section KHessianTruncation

variable {N : ℕ}

/-! ### Auxiliary Continuity, Composition, and Piecewise Calculus Lemmas -/

/-- Continuity on a set of a finite sum of real-valued functions. -/
private lemma continuousOn_finset_sum_aux {X ι : Type*} [TopologicalSpace X]
    {s : Set X} (I : Finset ι) {f : ι → X → ℝ} (hf : ∀ i ∈ I, ContinuousOn (f i) s) :
    ContinuousOn (fun x ↦ ∑ i ∈ I, f i x) s := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a I ha ih =>
    have h1 : ContinuousOn (f a) s := hf a (Finset.mem_insert_self a I)
    have h2 : ContinuousOn (fun x ↦ ∑ i ∈ I, f i x) s :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hadd : ContinuousOn (fun x ↦ f a x + ∑ i ∈ I, f i x) s := h1.add h2
    simpa [Finset.sum_insert ha] using hadd

/-- Joint continuity on a set of $S_m(A(z))$ and $T_m(A(z))_{ij}$ for a matrix family $A(z)$ with
continuous entries. -/
private lemma continuousOn_elemSymm_and_newton {X : Type*} [TopologicalSpace X] {s : Set X}
    {A : X → Matrix (Fin N) (Fin N) ℝ} (hA : ∀ i j, ContinuousOn (fun z ↦ A z i j) s) :
    ∀ m : ℕ, ContinuousOn (fun z ↦ elemSymmMatrix m (A z)) s ∧
      ∀ i j, ContinuousOn (fun z ↦ newtonMatrix m (A z) i j) s := by
  intro m
  induction m with
  | zero =>
    refine ⟨?_, fun i j ↦ ?_⟩
    · simpa [elemSymmMatrix_zero] using continuousOn_const
    · simpa [newtonMatrix_zero] using continuousOn_const
  | succ m ih =>
    have hS : ContinuousOn (fun z ↦ elemSymmMatrix (m + 1) (A z)) s := by
      have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
      have heq : (fun z ↦ elemSymmMatrix (m + 1) (A z)) =
          fun z ↦ (((m + 1 : ℕ) : ℝ)⁻¹) *
            ∑ a : Fin N, ∑ b : Fin N, newtonMatrix m (A z) a b * A z b a := by
        ext z
        have htr := trace_newtonMatrix_mul m (A z)
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply] at htr
        rw [htr, inv_mul_cancel_left₀ hm1]
      rw [heq]
      exact continuousOn_const.mul (continuousOn_finset_sum_aux Finset.univ fun a _ ↦
        continuousOn_finset_sum_aux Finset.univ fun b _ ↦ (ih.2 a b).mul (hA b a))
    refine ⟨hS, fun i j ↦ ?_⟩
    have heq : (fun z ↦ newtonMatrix (m + 1) (A z) i j) =
        fun z ↦ elemSymmMatrix (m + 1) (A z) * (1 : Matrix (Fin N) (Fin N) ℝ) i j -
          ∑ l : Fin N, A z i l * newtonMatrix m (A z) l j := by
      ext z
      simp [newtonMatrix_succ, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul]
    rw [heq]
    exact (hS.mul continuousOn_const).sub
      (continuousOn_finset_sum_aux Finset.univ fun l _ ↦ (hA i l).mul (ih.2 l j))

/-- For any $k$-admissible matrices $A, B$ and $m \le k \le N$, $S_m(A) \le S_m(A + B)$ (including
$m = 0$). -/
public theorem elemSymmMatrix_le_add_all {k m : ℕ} (hmk : m ≤ k) (hkN : k ≤ N)
    {A B : Matrix (Fin N) (Fin N) ℝ}
    (hA : IsKAdmissibleMatrix k A) (hB : IsKAdmissibleMatrix k B) :
    elemSymmMatrix m A ≤ elemSymmMatrix m (A + B) := by
  by_cases hm0 : m = 0
  · subst hm0; simp [elemSymmMatrix_zero]
  · exact elemSymmMatrix_le_add (by omega) hmk hkN hA hB

/-- Nonnegativity of $S_m(A)$ for $k$-admissible $A$ and $m \le k$ (including $m = 0$). -/
public theorem elemSymmMatrix_nonneg_of_adm {k m : ℕ} (hmk : m ≤ k)
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : IsKAdmissibleMatrix k A) :
    0 ≤ elemSymmMatrix m A := by
  by_cases hm0 : m = 0
  · subst hm0; simp [elemSymmMatrix_zero]
  · exact ((isKAdmissibleMatrix_iff k A).mp hA).2 m (by omega) hmk

/-- Three-piece real function glued at breakpoints $a$ and $b$. -/
@[expose] public def piecewise3 (a b : ℝ) (fL fM fR : ℝ → ℝ) (s : ℝ) : ℝ :=
  if s ≤ a then fL s else if s ≤ b then fM s else fR s

/-- Evaluation of `piecewise3` on the left piece $s \le a$. -/
public theorem piecewise3_of_le {a b : ℝ} {fL fM fR : ℝ → ℝ} {s : ℝ} (hs : s ≤ a) :
    piecewise3 a b fL fM fR s = fL s := by
  simp [piecewise3, hs]

/-- Evaluation of `piecewise3` on the middle piece $a < s \le b$. -/
public theorem piecewise3_of_lt_le {a b : ℝ} {fL fM fR : ℝ → ℝ} {s : ℝ}
    (hsa : a < s) (hsb : s ≤ b) : piecewise3 a b fL fM fR s = fM s := by
  simp [piecewise3, hsa.not_ge, hsb]

/-- Evaluation of `piecewise3` on the right piece $s > b$ (when $a \le b$). -/
public theorem piecewise3_of_gt {a b : ℝ} {fL fM fR : ℝ → ℝ} {s : ℝ}
    (hab : a ≤ b) (hsb : b < s) : piecewise3 a b fL fM fR s = fR s := by
  simp [piecewise3, (hab.trans_lt hsb).not_ge, hsb.not_ge]

/-- Continuity of `piecewise3` when the pieces are continuous and match at $a < b$. -/
public theorem continuous_piecewise3 {a b : ℝ} (hab : a < b) {fL fM fR : ℝ → ℝ}
    (hL : Continuous fL) (hM : Continuous fM) (hR : Continuous fR)
    (ha : fL a = fM a) (hb : fM b = fR b) :
    Continuous (piecewise3 a b fL fM fR) := by
  have heq : piecewise3 a b fL fM fR =
      fun s ↦ if s ≤ a then fL s else (if s ≤ b then fM s else fR s) := rfl
  rw [heq]
  have hMR : Continuous (fun s ↦ if s ≤ b then fM s else fR s) :=
    Continuous.if_le hM hR continuous_id continuous_const fun s hs ↦ by rw [hs, hb]
  exact Continuous.if_le hL hMR continuous_id continuous_const fun s hs ↦ by
    rw [hs, ite_eq_left_iff.mpr (fun h ↦ absurd hab.le h), ha]

/-- Global `HasDerivAt` for `piecewise3` when values and left, middle, and right derivatives agree
at $a < b$. -/
public theorem hasDerivAt_piecewise3 {a b : ℝ} (hab : a < b) {fL fM fR g : ℝ → ℝ}
    (hL : ∀ s ≤ a, HasDerivAt fL (g s) s)
    (hM : ∀ s ∈ Set.Icc a b, HasDerivAt fM (g s) s)
    (hR : ∀ s ≥ b, HasDerivAt fR (g s) s)
    (ha : fL a = fM a) (hb : fM b = fR b) (s : ℝ) :
    HasDerivAt (piecewise3 a b fL fM fR) (g s) s := by
  by_cases hs1 : s < a
  · refine (hL s hs1.le).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hs1] with t ht
    simp [piecewise3, le_of_lt ht]
  · by_cases hs2 : s = a
    · rw [hs2]
      have hleft : HasDerivWithinAt (piecewise3 a b fL fM fR) (g a) (Set.Iic a) a := by
        refine (hL a le_rfl).hasDerivWithinAt.congr (fun t ht ↦ ?_) (by simp [piecewise3])
        simp [piecewise3, Set.mem_Iic.mp ht]
      have hright : HasDerivWithinAt (piecewise3 a b fL fM fR) (g a) (Set.Ici a) a := by
        have hIcc : HasDerivWithinAt (piecewise3 a b fL fM fR) (g a) (Set.Icc a b) a := by
          refine (hM a ⟨le_rfl, hab.le⟩).hasDerivWithinAt.congr (fun t ht ↦ ?_)
            (by simp [piecewise3, ha])
          by_cases hta : t ≤ a
          · have hteq : t = a := le_antisymm hta ht.1
            rw [hteq]; simp [piecewise3, ha]
          · simp [piecewise3, hta, ht.2]
        have hnhds : Set.Icc a b ∈ 𝓝[Set.Ici a] a :=
          mem_nhdsWithin.mpr ⟨Set.Iio b, isOpen_Iio, hab, fun t ⟨ht1, ht2⟩ ↦ ⟨ht2, ht1.le⟩⟩
        exact hIcc.mono_of_mem_nhdsWithin hnhds
      have hunion := hleft.union hright
      rwa [Set.Iic_union_Ici, hasDerivWithinAt_univ] at hunion
    · have hsa : a < s := lt_of_le_of_ne (not_lt.mp hs1) (Ne.symm hs2)
      by_cases hs3 : s < b
      · refine (hM s ⟨hsa.le, hs3.le⟩).congr_of_eventuallyEq ?_
        filter_upwards [Ioo_mem_nhds hsa hs3] with t ht
        simp [piecewise3, not_le.mpr ht.1, ht.2.le]
      · by_cases hs4 : s = b
        · rw [hs4]
          have hleft : HasDerivWithinAt (piecewise3 a b fL fM fR) (g b) (Set.Iic b) b := by
            have hIcc : HasDerivWithinAt (piecewise3 a b fL fM fR) (g b) (Set.Icc a b) b := by
              refine (hM b ⟨hab.le, le_rfl⟩).hasDerivWithinAt.congr (fun t ht ↦ ?_)
                (by simp [piecewise3, not_le.mpr hab])
              by_cases hta : t ≤ a
              · have hteq : t = a := le_antisymm hta ht.1
                rw [hteq]; simp [piecewise3, ha]
              · simp [piecewise3, hta, ht.2]
            have hnhds : Set.Icc a b ∈ 𝓝[Set.Iic b] b :=
              mem_nhdsWithin.mpr ⟨Set.Ioi a, isOpen_Ioi, hab, fun t ⟨ht1, ht2⟩ ↦ ⟨ht1.le, ht2⟩⟩
            exact hIcc.mono_of_mem_nhdsWithin hnhds
          have hright : HasDerivWithinAt (piecewise3 a b fL fM fR) (g b) (Set.Ici b) b := by
            refine (hR b le_rfl).hasDerivWithinAt.congr (fun t ht ↦ ?_)
              (by simp [piecewise3, not_le.mpr hab, hb])
            by_cases htb : t ≤ b
            · have hteq : t = b := le_antisymm htb ht
              rw [hteq]; simp [piecewise3, not_le.mpr hab, hb]
            · simp [piecewise3, not_le.mpr (hab.trans (not_le.mp htb)), htb]
          have hunion := hleft.union hright
          rwa [Set.Iic_union_Ici, hasDerivWithinAt_univ] at hunion
        · have hsb : b < s := lt_of_le_of_ne (not_lt.mp hs3) (Ne.symm hs4)
          refine (hR s hsb.le).congr_of_eventuallyEq ?_
          filter_upwards [Ioi_mem_nhds hsb] with t ht
          simp [piecewise3, not_le.mpr (hab.trans ht), not_le.mpr ht]

/-- Chain rule for the Hessian matrix of a scalar composition $g \circ u$. -/
public theorem hessianMatrix_comp_real {g : ℝ → ℝ} {u : EuclideanSpace ℝ (Fin N) → ℝ}
    {x : EuclideanSpace ℝ (Fin N)} (hg : ContDiff ℝ 2 g) (hu : ContDiffAt ℝ 2 u x) :
    euclidHessian (g ∘ u) x =
      deriv g (u x) • euclidHessian u x +
        deriv (deriv g) (u x) • Matrix.vecMulVec (gradVec u x) (gradVec u x) := by
  have hg1 : Differentiable ℝ g := hg.differentiable (by norm_num)
  have hdg1 : Differentiable ℝ (deriv g) :=
    (contDiff_succ_iff_deriv.mp hg).2.2.differentiable one_ne_zero
  have hu_nhds : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 u y := hu.eventually (by norm_num)
  have hpd_comp : ∀ j : Fin N,
      pderiv j (g ∘ u) =ᶠ[𝓝 x] fun y ↦ deriv g (u y) * pderiv j u y := fun j ↦ by
    filter_upwards [hu_nhds] with y hy
    have hgu : HasFDerivAt (g ∘ u)
        ((fderiv ℝ g (u y)).comp (fderiv ℝ u y)) y :=
      (hg1 (u y)).hasFDerivAt.comp y (hy.differentiableAt (by norm_num)).hasFDerivAt
    have hfd : fderiv ℝ (g ∘ u) y = (fderiv ℝ g (u y)).comp (fderiv ℝ u y) := hgu.fderiv
    change fderiv ℝ (g ∘ u) y (EuclideanSpace.single j 1) =
      deriv g (u y) * fderiv ℝ u y (EuclideanSpace.single j 1)
    rw [hfd, ContinuousLinearMap.comp_apply,
      show fderiv ℝ g (u y) (fderiv ℝ u y (EuclideanSpace.single j 1)) =
        fderiv ℝ u y (EuclideanSpace.single j 1) * deriv g (u y) by
        calc fderiv ℝ g (u y) (fderiv ℝ u y (EuclideanSpace.single j 1))
            = fderiv ℝ g (u y) ((fderiv ℝ u y (EuclideanSpace.single j 1)) • (1 : ℝ)) := by
              simp
          _ = fderiv ℝ u y (EuclideanSpace.single j 1) * deriv g (u y) := by
              rw [map_smul, smul_eq_mul]; rfl]
    ring
  ext i j
  rw [← pderiv_pderiv_eq_hessianMatrix i j (g ∘ u) x]
  have heq : pderiv i (pderiv j (g ∘ u)) x =
      pderiv i (fun y ↦ deriv g (u y) * pderiv j u y) x := by
    simp [pderiv_def, (hpd_comp j).fderiv_eq]
  rw [heq]
  have hdu_diff : DifferentiableAt ℝ u x := hu.differentiableAt (by norm_num)
  have hdg_u_diff : DifferentiableAt ℝ (fun y ↦ deriv g (u y)) x :=
    (hdg1 (u x)).comp x hdu_diff
  have hpj_diff : DifferentiableAt ℝ (pderiv j u) x :=
    (contDiffAt_pderiv (m := 1) hu).differentiableAt one_ne_zero
  rw [pderiv_mul hdg_u_diff hpj_diff, pderiv_pderiv_eq_hessianMatrix]
  have hdg_pd : pderiv i (fun y ↦ deriv g (u y)) x = deriv (deriv g) (u x) * pderiv i u x := by
    have hcomp : HasFDerivAt (fun y ↦ deriv g (u y))
        ((fderiv ℝ (deriv g) (u x)).comp (fderiv ℝ u x)) x :=
      (hdg1 (u x)).hasFDerivAt.comp x hdu_diff.hasFDerivAt
    change fderiv ℝ (fun y ↦ deriv g (u y)) x (EuclideanSpace.single i 1) = _
    rw [hcomp.fderiv, ContinuousLinearMap.comp_apply,
      show fderiv ℝ (deriv g) (u x) (fderiv ℝ u x (EuclideanSpace.single i 1)) =
        fderiv ℝ u x (EuclideanSpace.single i 1) * deriv (deriv g) (u x) by
        calc fderiv ℝ (deriv g) (u x) (fderiv ℝ u x (EuclideanSpace.single i 1))
            = fderiv ℝ (deriv g) (u x)
                ((fderiv ℝ u x (EuclideanSpace.single i 1)) • (1 : ℝ)) := by simp
          _ = fderiv ℝ u x (EuclideanSpace.single i 1) * deriv (deriv g) (u x) := by
              rw [map_smul, smul_eq_mul]; rfl]
    change pderiv i u x * deriv (deriv g) (u x) = _
    ring
  rw [hdg_pd]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul, gradVec_def]
  ring

/-- For $1 \le k \le N$, post-composition with a $C^2$ scalar function $g$ satisfying
$g'(u(x)) \ge 0$ and $g''(u(x)) \ge 0$ preserves $k$-admissibility of the Hessian at $x$. -/
public theorem isKAdmissibleMatrix_hessianMatrix_comp_real {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    {g : ℝ → ℝ} {u : EuclideanSpace ℝ (Fin N) → ℝ} {x : EuclideanSpace ℝ (Fin N)}
    (hg : ContDiff ℝ 2 g) (hg' : 0 ≤ deriv g (u x)) (hg'' : 0 ≤ deriv (deriv g) (u x))
    (hu : ContDiffAt ℝ 2 u x) (hu_adm : IsKAdmissibleMatrix k (euclidHessian u x)) :
    IsKAdmissibleMatrix k (euclidHessian (g ∘ u) x) := by
  rw [hessianMatrix_comp_real hg hu]
  exact (hu_adm.smul hg').add hk1 hkN
    ((isKAdmissibleMatrix_vecMulVec_self hk1 hkN (gradVec u x)).smul hg'')

/-! ### 1. Fundamental Difference Formula -/

/-- **Fundamental Difference Formula**: for $1 \le k \le N$, an open set $U \subseteq \mathbb{R}^N$,
$u, v \in C^3(U)$ with $k$-admissible Hessians, $B \ge 0$, and $\varphi \in C_c^2(U)$ with
$|D^2\varphi_{ij}| \le B$,
$$
  \Bigl|\int_{\mathrm{tsupport}\,\varphi} \varphi\,(F_k[u] - F_k[v])\Bigr|
  \le (N - (k - 1)) N^2 B \int_{\mathrm{tsupport}\,\varphi} |u - v|\, S_{k-1}(D^2(u + v)).
$$ -/
public theorem diff_kHessianOp_integral_le {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    {U : Set (EuclideanSpace ℝ (Fin N))} (hU : IsOpen U)
    {u v φ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : ContDiffOn ℝ 3 u U) (hv : ContDiffOn ℝ 3 v U)
    (hu_adm : ∀ x ∈ U, IsKAdmissibleMatrix k (euclidHessian u x))
    (hv_adm : ∀ x ∈ U, IsKAdmissibleMatrix k (euclidHessian v x))
    (hφ : ContDiff ℝ 2 φ) (hφ_supp : HasCompactSupport φ) (hφ_sub : tsupport φ ⊆ U)
    {B : ℝ} (hB : 0 ≤ B) (hhess : ∀ x i j, |euclidHessian φ x i j| ≤ B) :
    |∫ x in tsupport φ, φ x * (kHessianOp k u x - kHessianOp k v x) ∂volume| ≤
      ((N - (k - 1) : ℕ) : ℝ) * (N : ℝ) ^ 2 * B *
        ∫ x in tsupport φ, |u x - v x| *
          elemSymmMatrix (k - 1) (euclidHessian (fun y ↦ u y + v y) x) ∂volume := by
  let w : ℝ → EuclideanSpace ℝ (Fin N) → ℝ := fun t x ↦ v x + t * (u x - v x)
  let A : ℝ → EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ :=
    fun t x ↦ euclidHessian v x + t • (euclidHessian u x - euclidHessian v x)
  have hw_cd : ∀ t : ℝ, ContDiffOn ℝ 3 (w t) U := fun t ↦
    hv.add (contDiffOn_const.mul (hu.sub hv))
  have hw_hess : ∀ t : ℝ, ∀ x ∈ U, euclidHessian (w t) x = A t x := fun t x hx ↦ by
    have hu2 : ContDiffAt ℝ 2 u x := (hu.of_le (by norm_num)).contDiffAt (hU.mem_nhds hx)
    have hv2 : ContDiffAt ℝ 2 v x := (hv.of_le (by norm_num)).contDiffAt (hU.mem_nhds hx)
    have hsub : euclidHessian (fun y ↦ u y - v y) x = euclidHessian u x - euclidHessian v x :=
      hessianMatrix_sub' hu2 hv2
    have hsc : euclidHessian (fun y ↦ t * (u y - v y)) x =
        t • (euclidHessian u x - euclidHessian v x) := by
      rw [hessianMatrix_const_mul t (hu2.sub hv2), hsub]
    dsimp only [w, A]
    rw [hessianMatrix_add hv2 (contDiffAt_const.mul (hu2.sub hv2)), hsc]
  have huv_hess : ∀ x ∈ U,
      euclidHessian (fun y ↦ u y + v y) x = euclidHessian u x + euclidHessian v x := fun x hx ↦
    hessianMatrix_add ((hu.of_le (by norm_num)).contDiffAt (hU.mem_nhds hx))
      ((hv.of_le (by norm_num)).contDiffAt (hU.mem_nhds hx))
  have hw_adm : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ U,
      IsKAdmissibleMatrix k (euclidHessian (w t) x) := fun t ht x hx ↦ by
    rw [hw_hess t x hx]
    have hcomb : A t x = (1 - t) • euclidHessian v x + t • euclidHessian u x := by
      ext i j; simp [A, sub_smul, one_smul]; ring
    rw [hcomb]
    exact ((hv_adm x hx).smul (by linarith [ht.2])).add hk1 hkN ((hu_adm x hx).smul ht.1)
  have hS_le : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ U,
      elemSymmMatrix (k - 1) (euclidHessian (w t) x) ≤
        elemSymmMatrix (k - 1) (euclidHessian (fun y ↦ u y + v y) x) := fun t ht x hx ↦ by
    have hcomp : euclidHessian (fun y ↦ u y + v y) x =
        euclidHessian (w t) x + ((1 - t) • euclidHessian u x + t • euclidHessian v x) := by
      rw [huv_hess x hx, hw_hess t x hx]
      ext i j; simp [A, sub_smul, one_smul]; ring
    have hrest : IsKAdmissibleMatrix k ((1 - t) • euclidHessian u x + t • euclidHessian v x) :=
      ((hu_adm x hx).smul (by linarith [ht.2])).add hk1 hkN ((hv_adm x hx).smul ht.1)
    rw [hcomp]
    exact elemSymmMatrix_le_add_all (by omega) hkN (hw_adm t ht x hx) hrest
  let G : ℝ → EuclideanSpace ℝ (Fin N) → ℝ := fun t x ↦
    φ x * (newtonMatrix (k - 1) (A t x) * (euclidHessian u x - euclidHessian v x)).trace
  have hG_cont : ContinuousOn (uncurry G) (Set.Icc (0 : ℝ) 1 ×ˢ tsupport φ) := by
    have hHu : ∀ i j, ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦
        euclidHessian u p.2 i j) (Set.Icc (0 : ℝ) 1 ×ˢ tsupport φ) := fun i j p hp ↦
      ((contDiffAt_hessianMatrix_apply
        (hu.contDiffAt (hU.mem_nhds (hφ_sub hp.2))) i j).continuousAt.comp
        continuous_snd.continuousAt).continuousWithinAt
    have hHv : ∀ i j, ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦
        euclidHessian v p.2 i j) (Set.Icc (0 : ℝ) 1 ×ˢ tsupport φ) := fun i j p hp ↦
      ((contDiffAt_hessianMatrix_apply
        (hv.contDiffAt (hU.mem_nhds (hφ_sub hp.2))) i j).continuousAt.comp
        continuous_snd.continuousAt).continuousWithinAt
    have hA_cont : ∀ i j, ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦ A p.1 p.2 i j)
        (Set.Icc (0 : ℝ) 1 ×ˢ tsupport φ) := fun i j ↦ by
      have h1 : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦
          euclidHessian v p.2 i j + p.1 * (euclidHessian u p.2 i j - euclidHessian v p.2 i j))
          (Set.Icc (0 : ℝ) 1 ×ˢ tsupport φ) :=
        (hHv i j).add (continuousOn_fst.mul ((hHu i j).sub (hHv i j)))
      simpa [A] using h1
    have hT_cont := (continuousOn_elemSymm_and_newton hA_cont (k - 1)).2
    have hφ_c : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦ φ p.2)
        (Set.Icc (0 : ℝ) 1 ×ˢ tsupport φ) :=
      (hφ.continuous.comp continuous_snd).continuousOn
    have htr_c : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦
        ∑ i : Fin N, ∑ j : Fin N,
          newtonMatrix (k - 1) (A p.1 p.2) i j *
            (euclidHessian u p.2 j i - euclidHessian v p.2 j i))
        (Set.Icc (0 : ℝ) 1 ×ˢ tsupport φ) :=
      continuousOn_finset_sum_aux Finset.univ fun i _ ↦
        continuousOn_finset_sum_aux Finset.univ fun j _ ↦
          (hT_cont i j).mul ((hHu j i).sub (hHv j i))
    have hmul : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦
        φ p.2 * ∑ i : Fin N, ∑ j : Fin N,
          newtonMatrix (k - 1) (A p.1 p.2) i j *
            (euclidHessian u p.2 j i - euclidHessian v p.2 j i))
        (Set.Icc (0 : ℝ) 1 ×ˢ tsupport φ) := hφ_c.mul htr_c
    refine hmul.congr fun p _ ↦ ?_
    simp [uncurry, G, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  have hftc : ∀ x ∈ tsupport φ,
      φ x * (kHessianOp k u x - kHessianOp k v x) = ∫ t in (0 : ℝ)..1, G t x := fun x hx ↦ by
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ φ x * elemSymmMatrix k (A s x)) (G t x) t := fun t _ ↦ by
      have h0 := hasDerivAt_elemSymmMatrix_add_smul (k - 1) (by omega)
        (A t x) (euclidHessian u x - euclidHessian v x)
      rw [Nat.sub_add_cancel hk1] at h0
      have hshift : HasDerivAt (fun s : ℝ ↦ s - t) 1 t := (hasDerivAt_id t).sub_const t
      have h0' : HasDerivAt
          (fun r : ℝ ↦ elemSymmMatrix k (A t x + r • (euclidHessian u x - euclidHessian v x)))
          (newtonMatrix (k - 1) (A t x) * (euclidHessian u x - euclidHessian v x)).trace
          ((fun s : ℝ ↦ s - t) t) := by simpa [sub_self] using h0
      have hcomp := HasDerivAt.comp (h := fun s : ℝ ↦ s - t) t h0' hshift
      have heq : (fun s : ℝ ↦ elemSymmMatrix k (A t x + (s - t) •
            (euclidHessian u x - euclidHessian v x))) =
          fun s : ℝ ↦ elemSymmMatrix k (A s x) := by
        ext s; congr 1; ext i j; simp [A]; ring
      change HasDerivAt (fun s : ℝ ↦ elemSymmMatrix k (A t x + (s - t) •
        (euclidHessian u x - euclidHessian v x))) _ t at hcomp
      rw [heq, mul_one] at hcomp
      simpa [G] using hcomp.const_mul (φ x)
    have hcont_t : ContinuousOn (fun t ↦ G t x) (Set.Icc 0 1) :=
      hG_cont.comp (continuousOn_id.prodMk continuousOn_const) fun t ht ↦ ⟨ht, hx⟩
    have hint_t : IntervalIntegrable (fun t ↦ G t x) volume 0 1 :=
      hcont_t.intervalIntegrable_of_Icc zero_le_one
    have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_t
    have hA1 : A 1 x = euclidHessian u x := by ext i j; simp [A]
    have hA0 : A 0 x = euclidHessian v x := by ext i j; simp [A]
    rw [hA1, hA0] at hi
    simpa [kHessianOp_def, mul_sub] using hi.symm
  have hprod_int : Integrable (uncurry G)
      ((volume.restrict (Set.uIoc (0 : ℝ) 1)).prod (volume.restrict (tsupport φ))) := by
    rw [Measure.prod_restrict]
    have hsub : Set.uIoc (0 : ℝ) 1 ×ˢ tsupport φ ⊆ Set.Icc (0 : ℝ) 1 ×ˢ tsupport φ :=
      Set.prod_mono (by rw [Set.uIoc_of_le zero_le_one]; exact Set.Ioc_subset_Icc_self) Subset.rfl
    exact (hG_cont.integrableOn_compact (isCompact_Icc.prod hφ_supp)).mono_set hsub
  have hswap : ∫ x in tsupport φ, φ x * (kHessianOp k u x - kHessianOp k v x) ∂volume =
      ∫ t in (0 : ℝ)..1, ∫ x in tsupport φ, G t x ∂volume := by
    rw [setIntegral_congr_fun (isClosed_tsupport φ).measurableSet hftc,
      ← intervalIntegral_integral_swap hprod_int]
  set M₀ : ℝ := ((N - (k - 1) : ℕ) : ℝ) * (N : ℝ) ^ 2 * B
  have hM₀_nn : 0 ≤ M₀ := by positivity
  have hbound_t : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |∫ x in tsupport φ, G t x ∂volume| ≤
        M₀ * ∫ x in tsupport φ, |u x - v x| *
          elemSymmMatrix (k - 1) (euclidHessian (fun y ↦ u y + v y) x) ∂volume := fun t ht ↦ by
    have hcongr_x : ∫ x in tsupport φ, G t x ∂volume =
        ∫ x in tsupport φ,
          φ x * (newtonMatrix (k - 1) (euclidHessian (w t) x) *
            euclidHessian (fun y ↦ u y - v y) x).trace ∂volume := by
      refine setIntegral_congr_fun (isClosed_tsupport φ).measurableSet fun x hx ↦ ?_
      have hxU : x ∈ U := hφ_sub hx
      rw [hw_hess t x hxU, hessianMatrix_sub'
        ((hu.of_le (by norm_num)).contDiffAt (hU.mem_nhds hxU))
        ((hv.of_le (by norm_num)).contDiffAt (hU.mem_nhds hxU))]
    rw [hcongr_x, two_ibp_trace_newtonMatrix_hessian hU (hw_cd t)
      ((hu.sub hv).of_le (by norm_num)) hφ hφ_supp hφ_sub (k - 1)]
    have hpt : ∀ x ∈ tsupport φ,
        |(u x - v x) * (newtonMatrix (k - 1) (euclidHessian (w t) x) * euclidHessian φ x).trace| ≤
          M₀ * (|u x - v x| *
            elemSymmMatrix (k - 1) (euclidHessian (fun y ↦ u y + v y) x)) := fun x hx ↦ by
      have hxU : x ∈ U := hφ_sub hx
      have htr_le := abs_trace_mul_le_of_posSemidef
        (newtonMatrix_posSemidef (m := k - 1) (by omega) hkN (hw_adm t ht x hxU))
        (euclidHessian φ x)
      have htr_T : (newtonMatrix (k - 1) (euclidHessian (w t) x)).trace =
          ((N - (k - 1) : ℕ) : ℝ) * elemSymmMatrix (k - 1) (euclidHessian (w t) x) :=
        trace_newtonMatrix (by omega) _
      have hS_nn : 0 ≤ elemSymmMatrix (k - 1) (euclidHessian (w t) x) :=
        elemSymmMatrix_nonneg_of_adm (by omega) (hw_adm t ht x hxU)
      have hsum_H : ∑ i : Fin N, ∑ j : Fin N, |euclidHessian φ x i j| ≤ (N : ℝ) ^ 2 * B := by
        calc ∑ i : Fin N, ∑ j : Fin N, |euclidHessian φ x i j|
            ≤ ∑ _i : Fin N, ∑ _j : Fin N, B :=
              Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hhess x i j
          _ = (N : ℝ) ^ 2 * B := by simp [Finset.sum_const, nsmul_eq_mul]; ring
      have habs_tr : |(newtonMatrix (k - 1) (euclidHessian (w t) x) * euclidHessian φ x).trace| ≤
          M₀ * elemSymmMatrix (k - 1) (euclidHessian (fun y ↦ u y + v y) x) := by
        have htr_nn : 0 ≤ (newtonMatrix (k - 1) (euclidHessian (w t) x)).trace := by
          rw [htr_T]; exact mul_nonneg (Nat.cast_nonneg _) hS_nn
        have h1 := htr_le.trans (mul_le_mul_of_nonneg_left hsum_H htr_nn)
        rw [htr_T] at h1
        have h2 := mul_le_mul_of_nonneg_left (hS_le t ht x hxU) hM₀_nn
        dsimp only [M₀] at h2 ⊢
        linarith
      rw [abs_mul]
      calc |u x - v x| *
            |(newtonMatrix (k - 1) (euclidHessian (w t) x) * euclidHessian φ x).trace|
          ≤ |u x - v x| * (M₀ * elemSymmMatrix (k - 1) (euclidHessian (fun y ↦ u y + v y) x)) :=
            mul_le_mul_of_nonneg_left habs_tr (abs_nonneg _)
        _ = M₀ * (|u x - v x| *
            elemSymmMatrix (k - 1) (euclidHessian (fun y ↦ u y + v y) x)) := by ring
    have hlhs_int : IntegrableOn
        (fun x ↦ |(u x - v x) *
          (newtonMatrix (k - 1) (euclidHessian (w t) x) * euclidHessian φ x).trace|)
        (tsupport φ) volume := by
      refine (((hu.continuousOn.sub hv.continuousOn).mono hφ_sub).mul ?_).abs.integrableOn_compact
        hφ_supp
      intro x hx
      have hwx : ContDiffAt ℝ 3 (w t) x := (hw_cd t).contDiffAt (hU.mem_nhds (hφ_sub hx))
      have hH_c : ∀ i j, ContDiffAt ℝ 0 (fun y ↦ euclidHessian φ y i j) x := fun i j ↦ by
        rw [show (fun y ↦ euclidHessian φ y i j) = pderiv i (pderiv j φ) from
          funext fun y ↦ (pderiv_pderiv_eq_hessianMatrix i j φ y).symm]
        exact contDiffAt_pderiv (m := 0) (contDiffAt_pderiv (m := 1) hφ.contDiffAt)
      have hcd : ContDiffAt ℝ 0 (fun y ↦ ∑ i : Fin N, ∑ j : Fin N,
          newtonMatrix (k - 1) (euclidHessian (w t) y) i j * euclidHessian φ y j i) x :=
        ContDiffAt.sum fun i _ ↦ ContDiffAt.sum fun j _ ↦
          ((contDiffAt_newtonMatrix_hessianMatrix hwx (k - 1) i j).of_le (by norm_num)).mul
            (hH_c j i)
      simpa [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply] using
        hcd.continuousAt.continuousWithinAt
    have hrhs_int : IntegrableOn
        (fun x ↦ |u x - v x| * elemSymmMatrix (k - 1) (euclidHessian (fun y ↦ u y + v y) x))
        (tsupport φ) volume := by
      refine (((hu.continuousOn.sub hv.continuousOn).mono hφ_sub).abs.mul fun x hx ↦ ?_)
        |>.integrableOn_compact hφ_supp
      exact (contDiffAt_elemSymmMatrix_hessianMatrix
        ((hu.add hv).contDiffAt (hU.mem_nhds (hφ_sub hx))) (k - 1)).continuousAt.continuousWithinAt
    calc |∫ x in tsupport φ,
            (u x - v x) *
              (newtonMatrix (k - 1) (euclidHessian (w t) x) * euclidHessian φ x).trace ∂volume|
        ≤ ∫ x in tsupport φ,
            |(u x - v x) *
              (newtonMatrix (k - 1) (euclidHessian (w t) x) * euclidHessian φ x).trace| ∂volume :=
          abs_integral_le_integral_abs
      _ ≤ ∫ x in tsupport φ,
            M₀ * (|u x - v x| *
              elemSymmMatrix (k - 1) (euclidHessian (fun y ↦ u y + v y) x)) ∂volume :=
          setIntegral_mono_on hlhs_int (hrhs_int.const_mul M₀)
            (isClosed_tsupport φ).measurableSet hpt
      _ = M₀ * ∫ x in tsupport φ, |u x - v x| *
            elemSymmMatrix (k - 1) (euclidHessian (fun y ↦ u y + v y) x) ∂volume :=
          integral_const_mul _ _
  rw [hswap, intervalIntegral.integral_of_le zero_le_one]
  set RHS : ℝ := M₀ * ∫ x in tsupport φ, |u x - v x| *
    elemSymmMatrix (k - 1) (euclidHessian (fun y ↦ u y + v y) x) ∂volume
  have houter_int : IntegrableOn (fun t ↦ ∫ x in tsupport φ, G t x ∂volume) (Set.Ioc 0 1) volume :=
    by
      have h1 := hprod_int.integral_prod_left
      rwa [Set.uIoc_of_le zero_le_one] at h1
  calc |∫ t in Set.Ioc (0 : ℝ) 1, ∫ x in tsupport φ, G t x ∂volume|
      ≤ ∫ t in Set.Ioc (0 : ℝ) 1, |∫ x in tsupport φ, G t x ∂volume| ∂volume :=
        abs_integral_le_integral_abs
    _ ≤ ∫ _t in Set.Ioc (0 : ℝ) 1, RHS ∂volume :=
        setIntegral_mono_on houter_int.abs (integrableOn_const (by rw [Real.volume_Ioc]; simp))
          measurableSet_Ioc fun t ht ↦ hbound_t t (Set.Ioc_subset_Icc_self ht)
    _ = RHS := by
        rw [setIntegral_const, measureReal_def, Real.volume_Ioc, sub_zero]
        simp

/-! ### 2. Smooth $C^3(\mathbb{R})$ Convex Truncation and Tail Estimate -/

/-- Auxiliary $C^1$ compactly supported bump $p(s) = \frac{15}{16}(1 - s^2)^2$ on $[-1, 1]$. -/
private def truncP (s : ℝ) : ℝ :=
  piecewise3 (-1) 1 (fun _ ↦ 0) (fun t ↦ (15 / 16 : ℝ) * (1 - t ^ 2) ^ 2) (fun _ ↦ 0) s

/-- Derivative of `truncP`. -/
private def truncP' (s : ℝ) : ℝ :=
  piecewise3 (-1) 1 (fun _ ↦ 0) (fun t ↦ -(15 / 4 : ℝ) * t * (1 - t ^ 2)) (fun _ ↦ 0) s

/-- Primitive $q(s) = \int_{-\infty}^s p(t)\,dt \in [0, 1]$. -/
private def truncQ (s : ℝ) : ℝ :=
  piecewise3 (-1) 1 (fun _ ↦ 0)
    (fun t ↦ (15 / 16 : ℝ) * (t - 2 / 3 * t ^ 3 + 1 / 5 * t ^ 5) + 1 / 2) (fun _ ↦ 1) s

/-- Smooth $C^3$ convex approximation $r(s)$ to $\max(0, s)$ with $r(s) = 0$ for $s \le -1$ and
$r(s) = s$ for $s \ge 1$. -/
private def truncR (s : ℝ) : ℝ :=
  piecewise3 (-1) 1 (fun _ ↦ 0)
    (fun t ↦ (15 / 16 : ℝ) * (1 / 2 * t ^ 2 - 1 / 6 * t ^ 4 + 1 / 30 * t ^ 6) +
      1 / 2 * t + 5 / 32) id s

/-- Smooth $C^3(\mathbb{R})$ convex truncation $\gamma_M(t) = -M + r(t + M)$ agreeing with $t$
for $t \ge -M + 1$ and with $-M$ for $t \le -M - 1$. -/
public def smoothTrunc (M t : ℝ) : ℝ := -M + truncR (t + M)

/-- For $t \ge -M + 1$, the smooth truncation equals the identity: $\gamma_M(t) = t$. -/
@[simp]
public theorem smoothTrunc_of_ge {M t : ℝ} (ht : -M + 1 ≤ t) : smoothTrunc M t = t := by
  have h1 : (1 : ℝ) ≤ t + M := by linarith
  have hnot1 : ¬ t + M ≤ -1 := by linarith
  by_cases heq : t + M = 1
  · have hr1 : truncR 1 = 1 := by simp [truncR, piecewise3]; norm_num
    rw [smoothTrunc, heq, hr1]; linarith
  · have hnot2 : ¬ t + M ≤ 1 := by linarith [lt_of_le_of_ne h1 (Ne.symm heq)]
    simp [smoothTrunc, truncR, piecewise3, hnot1, hnot2]

/-- For $t \le -M - 1$, the smooth truncation saturates at $-M$: $\gamma_M(t) = -M$. -/
@[simp]
public theorem smoothTrunc_of_le {M t : ℝ} (ht : t ≤ -M - 1) : smoothTrunc M t = -M := by
  have h1 : t + M ≤ -1 := by linarith
  simp [smoothTrunc, truncR, piecewise3, h1]

private lemma hasDerivAt_truncR (s : ℝ) : HasDerivAt truncR (truncQ s) s := by
  refine hasDerivAt_piecewise3 (by norm_num : (-1 : ℝ) < 1) ?_ ?_ ?_ (by norm_num) (by norm_num) s
  · intro t ht; simpa [truncQ, piecewise3, ht] using hasDerivAt_const t (0 : ℝ)
  · intro t ht
    have hpoly : HasDerivAt
        (fun x : ℝ ↦ (15 / 16 : ℝ) * (1 / 2 * x ^ 2 - 1 / 6 * x ^ 4 + 1 / 30 * x ^ 6) +
          1 / 2 * x + 5 / 32)
        ((15 / 16 : ℝ) * (t - 2 / 3 * t ^ 3 + 1 / 5 * t ^ 5) + 1 / 2) t := by
      have h2 := ((hasDerivAt_pow 2 t).const_mul (1 / 2 : ℝ))
      have h4 := ((hasDerivAt_pow 4 t).const_mul (1 / 6 : ℝ))
      have h6 := ((hasDerivAt_pow 6 t).const_mul (1 / 30 : ℝ))
      have h1 := ((hasDerivAt_id t).const_mul (1 / 2 : ℝ))
      have hsum := (((h2.sub h4).add h6).const_mul (15 / 16 : ℝ)).add h1 |>.add_const (5 / 32 : ℝ)
      convert hsum using 1
      · ext x; simp [id]
      · norm_num; ring
    by_cases htm : t ≤ -1
    · have hteq : t = -1 := le_antisymm htm ht.1
      subst hteq; convert hpoly using 1; simp [truncQ, piecewise3]; norm_num
    · convert hpoly using 1; simp [truncQ, piecewise3, htm, ht.2]
  · intro t ht
    have hnot : ¬ t ≤ -1 := by linarith
    by_cases hteq : t = 1
    · subst hteq; convert hasDerivAt_id (1 : ℝ) using 1; simp [truncQ, piecewise3]; norm_num
    · have hnot2 : ¬ t ≤ 1 := by linarith [lt_of_le_of_ne ht (Ne.symm hteq)]
      simpa [truncQ, piecewise3, hnot, hnot2] using hasDerivAt_id t

private lemma hasDerivAt_truncQ (s : ℝ) : HasDerivAt truncQ (truncP s) s := by
  refine hasDerivAt_piecewise3 (by norm_num : (-1 : ℝ) < 1) ?_ ?_ ?_ (by norm_num) (by norm_num) s
  · intro t ht; simpa [truncP, piecewise3, ht] using hasDerivAt_const t (0 : ℝ)
  · intro t ht
    have hpoly : HasDerivAt
        (fun x : ℝ ↦ (15 / 16 : ℝ) * (x - 2 / 3 * x ^ 3 + 1 / 5 * x ^ 5) + 1 / 2)
        ((15 / 16 : ℝ) * (1 - t ^ 2) ^ 2) t := by
      have h1 := hasDerivAt_id t
      have h3 := (hasDerivAt_pow 3 t).const_mul (2 / 3 : ℝ)
      have h5 := (hasDerivAt_pow 5 t).const_mul (1 / 5 : ℝ)
      have hsum := (((h1.sub h3).add h5).const_mul (15 / 16 : ℝ)).add_const (1 / 2 : ℝ)
      convert hsum using 1
      · ext x; simp [id]
      · norm_num; ring
    by_cases htm : t ≤ -1
    · have hteq : t = -1 := le_antisymm htm ht.1
      subst hteq; convert hpoly using 1; simp [truncP, piecewise3]
    · convert hpoly using 1; simp [truncP, piecewise3, htm, ht.2]
  · intro t ht
    have hnot : ¬ t ≤ -1 := by linarith
    by_cases hteq : t = 1
    · subst hteq; convert hasDerivAt_const (1 : ℝ) (1 : ℝ) using 1; simp [truncP, piecewise3]
    · have hnot2 : ¬ t ≤ 1 := by linarith [lt_of_le_of_ne ht (Ne.symm hteq)]
      simpa [truncP, piecewise3, hnot, hnot2] using hasDerivAt_const t (1 : ℝ)

private lemma hasDerivAt_truncP (s : ℝ) : HasDerivAt truncP (truncP' s) s := by
  refine hasDerivAt_piecewise3 (by norm_num : (-1 : ℝ) < 1) ?_ ?_ ?_ (by norm_num) (by norm_num) s
  · intro t ht; simpa [truncP', piecewise3, ht] using hasDerivAt_const t (0 : ℝ)
  · intro t ht
    have hpoly : HasDerivAt (fun x : ℝ ↦ (15 / 16 : ℝ) * (1 - x ^ 2) ^ 2)
        (-(15 / 4 : ℝ) * t * (1 - t ^ 2)) t := by
      have h1 : HasDerivAt (fun x : ℝ ↦ 1 - x ^ 2) (-(2 * t)) t := by
        convert (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_pow 2 t) using 1; ring
      convert ((h1.pow 2).const_mul (15 / 16 : ℝ)) using 1; ring
    by_cases htm : t ≤ -1
    · have hteq : t = -1 := le_antisymm htm ht.1
      subst hteq; convert hpoly using 1; simp [truncP', piecewise3]
    · convert hpoly using 1; simp [truncP', piecewise3, htm, ht.2]
  · intro t ht
    have hnot : ¬ t ≤ -1 := by linarith
    by_cases hteq : t = 1
    · subst hteq; convert hasDerivAt_const (1 : ℝ) (0 : ℝ) using 1; simp [truncP', piecewise3]
    · have hnot2 : ¬ t ≤ 1 := by linarith [lt_of_le_of_ne ht (Ne.symm hteq)]
      simpa [truncP', piecewise3, hnot, hnot2] using hasDerivAt_const t (0 : ℝ)

private lemma contDiff_truncR : ContDiff ℝ 3 truncR := by
  have hP'_cont : Continuous truncP' :=
    continuous_piecewise3 (by norm_num) continuous_const
      ((continuous_const.mul continuous_id).mul (continuous_const.sub (continuous_id.pow 2)))
      continuous_const (by norm_num) (by norm_num)
  have hP_cd : ContDiff ℝ 1 truncP :=
    contDiff_one_iff_deriv.mpr ⟨fun s ↦ (hasDerivAt_truncP s).differentiableAt,
      by rwa [show deriv truncP = truncP' from funext fun s ↦ (hasDerivAt_truncP s).deriv]⟩
  have hQ_cd : ContDiff ℝ 2 truncQ := by
    rw [show (2 : WithTop ℕ∞) = (1 : ℕ∞) + 1 from rfl, contDiff_succ_iff_deriv]
    refine ⟨fun s ↦ (hasDerivAt_truncQ s).differentiableAt, by simp, ?_⟩
    rwa [show deriv truncQ = truncP from funext fun s ↦ (hasDerivAt_truncQ s).deriv]
  rw [show (3 : WithTop ℕ∞) = (2 : ℕ∞) + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨fun s ↦ (hasDerivAt_truncR s).differentiableAt, by simp, ?_⟩
  rwa [show deriv truncR = truncQ from funext fun s ↦ (hasDerivAt_truncR s).deriv]

private lemma truncP_nonneg (s : ℝ) : 0 ≤ truncP s := by
  dsimp only [truncP, piecewise3]
  split_ifs <;> positivity

private lemma truncQ_bounds (s : ℝ) : 0 ≤ truncQ s ∧ truncQ s ≤ 1 := by
  have hmono : Monotone truncQ := monotone_of_deriv_nonneg
    (fun t ↦ (hasDerivAt_truncQ t).differentiableAt)
    (fun t ↦ by rw [(hasDerivAt_truncQ t).deriv]; exact truncP_nonneg t)
  have h0 : truncQ (-1) = 0 := by simp [truncQ, piecewise3]
  have h1 : truncQ 1 = 1 := by simp [truncQ, piecewise3]; norm_num
  constructor
  · by_cases hs : s ≤ -1
    · simp [truncQ, piecewise3, hs]
    · rw [← h0]; exact hmono (not_le.mp hs).le
  · by_cases hs : 1 ≤ s
    · by_cases heq : s = 1
      · subst heq; rw [h1]
      · simp [truncQ, piecewise3, show ¬ s ≤ -1 by linarith,
          show ¬ s ≤ 1 by linarith [lt_of_le_of_ne hs (Ne.symm heq)]]
    · rw [← h1]; exact hmono (not_le.mp hs).le

private lemma truncR_bounds (s : ℝ) : 0 ≤ truncR s ∧ s ≤ truncR s := by
  have hmono : Monotone truncR := monotone_of_deriv_nonneg
    (fun t ↦ (hasDerivAt_truncR t).differentiableAt)
    (fun t ↦ by rw [(hasDerivAt_truncR t).deriv]; exact (truncQ_bounds t).1)
  have hanti : Antitone (fun t ↦ truncR t - t) := antitone_of_deriv_nonpos
    (fun t ↦ ((hasDerivAt_truncR t).sub (hasDerivAt_id t)).differentiableAt)
    (fun t ↦ by
      have hsub : HasDerivAt (fun s ↦ truncR s - s) (truncQ t - 1) t :=
        (hasDerivAt_truncR t).sub (hasDerivAt_id t)
      rw [hsub.deriv]
      linarith [(truncQ_bounds t).2])
  constructor
  · by_cases hs : s ≤ -1
    · simp [truncR, piecewise3, hs]
    · rw [← show truncR (-1) = 0 by simp [truncR, piecewise3]]
      exact hmono (not_le.mp hs).le
  · by_cases hs : 1 ≤ s
    · by_cases heq : s = 1
      · subst heq; simp [truncR, piecewise3]; norm_num
      · simp [truncR, piecewise3, show ¬ s ≤ -1 by linarith,
          show ¬ s ≤ 1 by linarith [lt_of_le_of_ne hs (Ne.symm heq)]]
    · have hge := hanti (not_le.mp hs).le
      have h1 : truncR 1 - 1 = 0 := by simp [truncR, piecewise3]; norm_num
      linarith

/-- Smoothness ($C^3$), derivative bounds $0 \le \gamma_M' \le 1$ and $\gamma_M'' \ge 0$, value
bounds $\max(t, -M) \le \gamma_M(t)$, and preservation of strict negativity for `smoothTrunc M`
when $M \ge 2$. -/
public theorem smoothTrunc_props {M : ℝ} (hM : 2 ≤ M) :
    ContDiff ℝ 3 (smoothTrunc M) ∧
    (∀ t, 0 ≤ deriv (smoothTrunc M) t ∧ deriv (smoothTrunc M) t ≤ 1) ∧
    (∀ t, 0 ≤ deriv (deriv (smoothTrunc M)) t) ∧
    (∀ t, -M ≤ smoothTrunc M t ∧ t ≤ smoothTrunc M t) ∧
    (∀ t, t < 0 → smoothTrunc M t < 0) := by
  have hcd : ContDiff ℝ 3 (smoothTrunc M) :=
    contDiff_const.add (contDiff_truncR.comp (contDiff_id.add contDiff_const))
  have hd1 : ∀ t, deriv (smoothTrunc M) t = truncQ (t + M) := fun t ↦ by
    have h1 : HasDerivAt (smoothTrunc M) (truncQ (t + M)) t := by
      have htr : HasDerivAt (fun s ↦ truncR (s + M)) (truncQ (t + M) * 1) t :=
        (hasDerivAt_truncR (t + M)).comp t ((hasDerivAt_id t).add_const M)
      rw [mul_one] at htr
      exact htr.const_add (-M)
    exact h1.deriv
  have hd2 : ∀ t, deriv (deriv (smoothTrunc M)) t = truncP (t + M) := fun t ↦ by
    rw [show deriv (smoothTrunc M) = fun s ↦ truncQ (s + M) from funext hd1]
    have h2 : HasDerivAt (fun s ↦ truncQ (s + M)) (truncP (t + M) * 1) t :=
      (hasDerivAt_truncQ (t + M)).comp t ((hasDerivAt_id t).add_const M)
    rw [mul_one] at h2
    exact h2.deriv
  refine ⟨hcd, fun t ↦ by rw [hd1]; exact truncQ_bounds (t + M),
    fun t ↦ by rw [hd2]; exact truncP_nonneg (t + M),
    fun t ↦ by
      have ⟨h0, hs⟩ := truncR_bounds (t + M)
      dsimp only [smoothTrunc]; constructor <;> linarith,
    fun t ht ↦ ?_⟩
  by_cases hge : -M + 1 ≤ t
  · rwa [smoothTrunc_of_ge hge]
  · have hmono : Monotone truncR := monotone_of_deriv_nonneg
      (fun s ↦ (hasDerivAt_truncR s).differentiableAt)
      (fun s ↦ by rw [(hasDerivAt_truncR s).deriv]; exact (truncQ_bounds s).1)
    have hle1 : truncR (t + M) ≤ truncR 1 := hmono (by linarith)
    have hr1 : truncR 1 = 1 := by simp [truncR, piecewise3]; norm_num
    dsimp only [smoothTrunc]; linarith

/-- **Quantitative Truncation Error Estimate**: for every $1 \le k \le N$ and concentric balls
$B_r(x_0) \Subset B_R(x_0)$, there exist an existentially quantified dimensional higher-moment
exponent $\varepsilon > 0$ (from `HessianMassEstimate.higher_moment_bound`) and a constant
$C = C(N, k, r, R) \ge 0$ such that for every smooth $k$-admissible $u < 0$ on $B_R(x_0)$ with
$-u \in L^1(B_R(x_0))$, every $M \ge 2$, and every $\varphi \in C_c^2(B_r(x_0))$ with
$|D^2\varphi_{ij}| \le B$,
$$
  \Bigl|\int_{\mathrm{tsupport}\,\varphi} \varphi\,(F_k[u] - F_k[\gamma_M \circ u])\Bigr|
  \le C\, B\, (M - 1)^{-\varepsilon} \Bigl(\int_{B_R(x_0)} (-u)\Bigr)^{k + \varepsilon}.
$$ -/
public theorem truncation_kHessian_error {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    (x₀ : EuclideanSpace ℝ (Fin N)) {r R : ℝ} (hr : 0 < r) (hrR : r < R) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ {u φ : EuclideanSpace ℝ (Fin N) → ℝ} {M B : ℝ},
        ContDiffOn ℝ 3 u (Metric.ball x₀ R) →
        (∀ x ∈ Metric.ball x₀ R, IsKAdmissibleMatrix k (euclidHessian u x)) →
        (∀ x ∈ Metric.ball x₀ R, u x < 0) →
        IntegrableOn (fun x ↦ -u x) (Metric.ball x₀ R) volume →
        2 ≤ M →
        ContDiff ℝ 2 φ → HasCompactSupport φ → tsupport φ ⊆ Metric.ball x₀ r →
        0 ≤ B → (∀ x i j, |euclidHessian φ x i j| ≤ B) →
        |∫ x in tsupport φ, φ x * (kHessianOp k u x - kHessianOp k (smoothTrunc M ∘ u) x)
            ∂volume| ≤
          C * B * (M - 1) ^ (-ε) *
            (∫ x in Metric.ball x₀ R, (-u x) ∂volume) ^ ((k : ℝ) + ε) := by
  obtain ⟨ε, hε_pos, CH, hCH_nn, hH⟩ := higher_moment_bound (N := N) hk1 hkN x₀ hr hrR
  set C₀ : ℝ := ((N - (k - 1) : ℕ) : ℝ) * (N : ℝ) ^ 2 * CH * (2 : ℝ) ^ ((k : ℝ) + ε)
  refine ⟨ε, hε_pos, C₀, by positivity,
    fun {u φ M B} hu hu_adm hu_neg hu_int hM hφ hφ_supp hφ_sub hB hhess ↦ ?_⟩
  obtain ⟨hγ_cd, hγ_d1, hγ_d2, hγ_bnd, hγ_neg⟩ := smoothTrunc_props hM
  let v : EuclideanSpace ℝ (Fin N) → ℝ := smoothTrunc M ∘ u
  let W : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ u x + v x
  have hv_cd : ContDiffOn ℝ 3 v (Metric.ball x₀ R) := hγ_cd.comp_contDiffOn hu
  have hv_adm : ∀ x ∈ Metric.ball x₀ R, IsKAdmissibleMatrix k (euclidHessian v x) := fun x hx ↦
    isKAdmissibleMatrix_hessianMatrix_comp_real hk1 hkN (hγ_cd.of_le (by norm_num))
      (hγ_d1 (u x)).1 (hγ_d2 (u x)) ((hu.of_le (by norm_num)).contDiffAt (isOpen_ball.mem_nhds hx))
      (hu_adm x hx)
  have hW_cd : ContDiffOn ℝ 3 W (Metric.ball x₀ R) := hu.add hv_cd
  have hW_adm : ∀ x ∈ Metric.ball x₀ R, IsKAdmissibleMatrix k (euclidHessian W x) := fun x hx ↦ by
    dsimp only [W]
    rw [hessianMatrix_add ((hu.of_le (by norm_num)).contDiffAt (isOpen_ball.mem_nhds hx))
      ((hv_cd.of_le (by norm_num)).contDiffAt (isOpen_ball.mem_nhds hx))]
    exact (hu_adm x hx).add hk1 hkN (hv_adm x hx)
  have hW_neg : ∀ x ∈ Metric.ball x₀ R, W x < 0 := fun x hx ↦ by
    dsimp only [W, v, Function.comp_apply]; linarith [hu_neg x hx, hγ_neg (u x) (hu_neg x hx)]
  have hW_int : IntegrableOn (fun x ↦ -W x) (Metric.ball x₀ R) volume := by
    have hmeas : AEStronglyMeasurable (fun x ↦ -W x) (volume.restrict (Metric.ball x₀ R)) :=
      hW_cd.continuousOn.neg.aestronglyMeasurable measurableSet_ball
    refine (hu_int.const_mul 2).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    have h1 : 0 < -W x := by linarith [hW_neg x hx]
    have h2 : -W x ≤ 2 * (-u x) := by
      dsimp only [W, v, Function.comp_apply]; linarith [(hγ_bnd (u x)).2]
    rw [Real.norm_of_nonneg h1.le]; exact h2
  have hW_L1 : ∫ x in Metric.ball x₀ R, (-W x) ∂volume ≤
      2 * ∫ x in Metric.ball x₀ R, (-u x) ∂volume := by
    rw [← integral_const_mul]
    exact setIntegral_mono_on hW_int (hu_int.const_mul 2) measurableSet_ball fun x hx ↦ by
      dsimp only [W, v, Function.comp_apply]; linarith [(hγ_bnd (u x)).2]
  have hdiff := diff_kHessianOp_integral_le hk1 hkN isOpen_ball hu hv_cd hu_adm hv_adm
    hφ hφ_supp (hφ_sub.trans (Metric.ball_subset_ball hrR.le)) hB hhess
  have hM1_pos : 0 < M - 1 := by linarith
  have hpt : ∀ x ∈ tsupport φ,
      |u x - v x| * elemSymmMatrix (k - 1) (euclidHessian W x) ≤
        (M - 1) ^ (-ε) * ((-W x) ^ (1 + ε) * elemSymmMatrix (k - 1) (euclidHessian W x)) := by
    intro x hx
    have hxR : x ∈ Metric.ball x₀ R := Metric.ball_subset_ball hrR.le (hφ_sub hx)
    have hS_nn : 0 ≤ elemSymmMatrix (k - 1) (euclidHessian W x) :=
      elemSymmMatrix_nonneg_of_adm (by omega) (hW_adm x hxR)
    have huv_le : |u x - v x| ≤ (M - 1) ^ (-ε) * (-W x) ^ (1 + ε) := by
      by_cases hge : -M + 1 ≤ u x
      · have heq : v x = u x := smoothTrunc_of_ge hge
        rw [heq, sub_self, abs_zero]
        exact mul_nonneg (Real.rpow_nonneg hM1_pos.le _)
          (Real.rpow_nonneg (by linarith [hW_neg x hxR]) _)
      · have hlt : u x < -M + 1 := not_le.mp hge
        have hW_ge : M - 1 ≤ -W x := by
          dsimp only [W, v, Function.comp_apply]; linarith [hγ_neg (u x) (hu_neg x hxR)]
        have habs_le : |u x - v x| ≤ -W x := by
          have h1 : u x ≤ v x := (hγ_bnd (u x)).2
          have h2 : v x < 0 := hγ_neg (u x) (hu_neg x hxR)
          rw [abs_of_nonpos (by linarith)]
          dsimp only [W]; linarith
        have hpow_ge : (M - 1) ^ ε ≤ (-W x) ^ ε :=
          Real.rpow_le_rpow hM1_pos.le hW_ge hε_pos.le
        have h1 : 1 ≤ (M - 1) ^ (-ε) * (-W x) ^ ε := by
          have hpos : 0 < (M - 1) ^ ε := Real.rpow_pos_of_pos hM1_pos ε
          rw [Real.rpow_neg hM1_pos.le, inv_mul_eq_div, one_le_div hpos]
          exact hpow_ge
        have hW_pos : 0 < -W x := by linarith
        calc |u x - v x| ≤ (-W x) * 1 := by linarith
          _ ≤ (-W x) * ((M - 1) ^ (-ε) * (-W x) ^ ε) :=
              mul_le_mul_of_nonneg_left h1 hW_pos.le
          _ = (M - 1) ^ (-ε) * ((-W x) ^ (1 : ℝ) * (-W x) ^ ε) := by
              rw [Real.rpow_one]; ring
          _ = (M - 1) ^ (-ε) * (-W x) ^ (1 + ε) := by
              rw [← Real.rpow_add hW_pos]
    calc |u x - v x| * elemSymmMatrix (k - 1) (euclidHessian W x)
        ≤ (M - 1) ^ (-ε) * (-W x) ^ (1 + ε) * elemSymmMatrix (k - 1) (euclidHessian W x) :=
          mul_le_mul_of_nonneg_right huv_le hS_nn
      _ = (M - 1) ^ (-ε) * ((-W x) ^ (1 + ε) * elemSymmMatrix (k - 1) (euclidHessian W x)) :=
          by ring
  have hlhs_int : IntegrableOn
      (fun x ↦ |u x - v x| * elemSymmMatrix (k - 1) (euclidHessian W x)) (tsupport φ) volume := by
    have hsub_R : tsupport φ ⊆ Metric.ball x₀ R := hφ_sub.trans (Metric.ball_subset_ball hrR.le)
    refine (((hu.continuousOn.sub hv_cd.continuousOn).mono hsub_R).abs.mul fun x hx ↦ ?_)
      |>.integrableOn_compact hφ_supp
    exact (contDiffAt_elemSymmMatrix_hessianMatrix
      (hW_cd.contDiffAt (isOpen_ball.mem_nhds (hsub_R hx))) (k - 1)).continuousAt.continuousWithinAt
  have hmom_int_r : IntegrableOn
      (fun x ↦ (-W x) ^ (1 + ε) * elemSymmMatrix (k - 1) (euclidHessian W x))
      (Metric.ball x₀ r) volume := by
    have hcl : Metric.closedBall x₀ r ⊆ Metric.ball x₀ R := Metric.closedBall_subset_ball hrR
    refine (((hW_cd.continuousOn.mono hcl).neg.rpow_const fun _ _ ↦ Or.inr (by positivity)).mul
      fun x hx ↦ (contDiffAt_elemSymmMatrix_hessianMatrix
        (hW_cd.contDiffAt (isOpen_ball.mem_nhds (hcl hx)))
        (k - 1)).continuousAt.continuousWithinAt).integrableOn_compact
      (isCompact_closedBall x₀ r) |>.mono_set Metric.ball_subset_closedBall
  have hmono1 := setIntegral_mono_on hlhs_int ((hmom_int_r.mono_set hφ_sub).const_mul _)
    (isClosed_tsupport φ).measurableSet hpt
  rw [integral_const_mul] at hmono1
  have hmono2 : ∫ x in tsupport φ,
      (-W x) ^ (1 + ε) * elemSymmMatrix (k - 1) (euclidHessian W x) ∂volume ≤
      ∫ x in Metric.ball x₀ r,
        (-W x) ^ (1 + ε) * elemSymmMatrix (k - 1) (euclidHessian W x) ∂volume := by
    refine setIntegral_mono_set hmom_int_r ?_ (Eventually.of_forall hφ_sub)
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    have hxR : x ∈ Metric.ball x₀ R := Metric.ball_subset_ball hrR.le hx
    exact mul_nonneg (Real.rpow_nonneg (by linarith [hW_neg x hxR]) _)
      (elemSymmMatrix_nonneg_of_adm (by omega) (hW_adm x hxR))
  have hhi := hH hW_cd hW_adm hW_neg hW_int
  have hW_int_nn : 0 ≤ ∫ x in Metric.ball x₀ R, (-W x) ∂volume :=
    setIntegral_nonneg measurableSet_ball fun x hx ↦ by linarith [hW_neg x hx]
  have hu_int_nn : 0 ≤ ∫ x in Metric.ball x₀ R, (-u x) ∂volume :=
    setIntegral_nonneg measurableSet_ball fun x hx ↦ by linarith [hu_neg x hx]
  have hpow_W : (∫ x in Metric.ball x₀ R, (-W x) ∂volume) ^ ((k : ℝ) + ε) ≤
      (2 : ℝ) ^ ((k : ℝ) + ε) * (∫ x in Metric.ball x₀ R, (-u x) ∂volume) ^ ((k : ℝ) + ε) := by
    rw [← Real.mul_rpow zero_le_two hu_int_nn]
    exact Real.rpow_le_rpow hW_int_nn hW_L1 (by positivity)
  have hchain : ∫ x in tsupport φ,
      |u x - v x| * elemSymmMatrix (k - 1) (euclidHessian W x) ∂volume ≤
      (M - 1) ^ (-ε) * (CH * ((2 : ℝ) ^ ((k : ℝ) + ε) *
        (∫ x in Metric.ball x₀ R, (-u x) ∂volume) ^ ((k : ℝ) + ε))) :=
    hmono1.trans (mul_le_mul_of_nonneg_left
      ((hmono2.trans hhi).trans (mul_le_mul_of_nonneg_left hpow_W hCH_nn))
      (Real.rpow_nonneg hM1_pos.le _))
  have hfinal := hdiff.trans (mul_le_mul_of_nonneg_left hchain (by positivity))
  have hrew : ((N - (k - 1) : ℕ) : ℝ) * (N : ℝ) ^ 2 * B *
        ((M - 1) ^ (-ε) * (CH * ((2 : ℝ) ^ ((k : ℝ) + ε) *
          (∫ x in Metric.ball x₀ R, (-u x) ∂volume) ^ ((k : ℝ) + ε)))) =
      C₀ * B * (M - 1) ^ (-ε) *
        (∫ x in Metric.ball x₀ R, (-u x) ∂volume) ^ ((k : ℝ) + ε) := by
    dsimp only [C₀]; ring
  rwa [hrew] at hfinal

end KHessianTruncation

end PaperLib.Analysis.NonlinearPotentialPDE
