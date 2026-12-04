/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Abstract Two-Block Alternating Minimization and Block Descent

Coordinate-free convergence theory for exact two-block alternating minimization of Fréchet
differentiable strongly convex functionals with block Lipschitz partial gradients on real normed
spaces `V` and `W`, together with its specialization to symmetric positive semidefinite quadratic
energies and a sharpness counterexample at the first iteration. All results are proved under
standard Lean axioms.

## Main definitions

- `PaperLib.Optimization.IsAltMinStep`, `PaperLib.Optimization.IsAltMinSeq`: exact two-block
  alternating minimization steps and sequences.
- `PaperLib.Optimization.quadEnergy`, `PaperLib.Optimization.quadSeminorm`,
  `PaperLib.Optimization.quadSeminormLeft`, `PaperLib.Optimization.quadSeminormRight`: bounded
  quadratic energy functionals and induced product/block energy seminorms.

## Main results

- `PaperLib.Optimization.IsAltMinStep.energy_le`,
  `PaperLib.Optimization.IsAltMinSeq.min_snd_of_pos`,
  `PaperLib.Optimization.IsAltMinSeq.antitone`: monotone energy decrease and second-block
  optimality along alternating minimization sequences.
- `PaperLib.Optimization.fderiv_fst_eq_zero_of_isMin_fst`,
  `PaperLib.Optimization.fderiv_snd_eq_zero_of_isMin_snd`: block first-order optimality.
- `PaperLib.Optimization.suboptimality_fst_step_le`,
  `PaperLib.Optimization.suboptimality_snd_step_le`,
  `PaperLib.Optimization.mul_le_of_strongConvex_lipschitz_fst`,
  `PaperLib.Optimization.mul_le_of_strongConvex_lipschitz_snd`: single-block contraction bounds
  and strong-convexity / block-smoothness parameter compatibility.
- `PaperLib.Optimization.altMinStep_suboptimality_le_one_factor`,
  `PaperLib.Optimization.altMinStep_suboptimality_le_of_snd_min`,
  `PaperLib.Optimization.altMinSeq_suboptimality_step_le_of_pos`,
  `PaperLib.Optimization.altMinSeq_suboptimality_step_le_of_init_snd_min`: one-factor and
  two-factor linear convergence rates for exact two-block alternating minimization.
- `PaperLib.Optimization.hasFDerivAt_quadEnergy`, `PaperLib.Optimization.quadEnergy_expand`,
  `PaperLib.Optimization.quadEnergy_isMin_iff_forall_eq`,
  `PaperLib.Optimization.quadEnergy_sub_min_eq_half`,
  `PaperLib.Optimization.quadEnergy_altMinSeq_step_le_of_pos`,
  `PaperLib.Optimization.quadEnergy_altMinSeq_step_le_of_init_snd_min`,
  `PaperLib.Optimization.quadEnergy_altMinSeq_step_one_le`: quadratic differential calculus and
  linear convergence in the induced energy seminorm.
- `PaperLib.Optimization.quadratic_altMin_step_one_sharpness`: step-one sharpness counterexample
  on `ℝ × ℝ` showing only the one-factor rate `1 / 4` holds without initial second-block
  optimality.

## References

- A. Beck and L. Tetruashvili, *On the Convergence of Block Coordinate Descent Type Methods*,
  SIAM Journal on Optimization **23** (2013), no. 4, 2037–2060, `doi:10.1137/120887679`.
- Z.-Q. Luo and P. Tseng, *On the convergence of the coordinate descent method for convex
  differentiable minimization*, Journal of Optimization Theory and Applications **72** (1992),
  no. 1, 7–35, `doi:10.1007/bf00939948`.
- A. Beck, *First-Order Methods in Optimization*, SIAM, 2017,
  `doi:10.1137/1.9781611974997`.

## Tags

alternating minimization, block coordinate descent, strong convexity, quadratic energy
-/

public section

namespace PaperLib.Optimization

/-! ### Alternating minimization predicates -/

section Predicates

variable {V W : Type*}

/-- One exact two-block alternating minimization step from `(u₀, v₀)` to `(u₁, v₁)` for
`J : V × W → ℝ`: first minimize over the first block at fixed `v₀`, then minimize over the second
block at fixed `u₁`. -/
@[expose]
def IsAltMinStep (J : V × W → ℝ) (_u₀ : V) (v₀ : W) (u₁ : V) (v₁ : W) : Prop :=
  (∀ u, J (u₁, v₀) ≤ J (u, v₀)) ∧ (∀ v, J (u₁, v₁) ≤ J (u₁, v))

/-- Definitional unfolding of `IsAltMinStep`. -/
theorem isAltMinStep_def (J : V × W → ℝ) (u₀ : V) (v₀ : W) (u₁ : V) (v₁ : W) :
    IsAltMinStep J u₀ v₀ u₁ v₁ =
      ((∀ u, J (u₁, v₀) ≤ J (u, v₀)) ∧ (∀ v, J (u₁, v₁) ≤ J (u₁, v))) :=
  rfl

/-- Logical equivalence unfolding `IsAltMinStep`. -/
theorem isAltMinStep_iff (J : V × W → ℝ) (u₀ : V) (v₀ : W) (u₁ : V) (v₁ : W) :
    IsAltMinStep J u₀ v₀ u₁ v₁ ↔
      (∀ u, J (u₁, v₀) ≤ J (u, v₀)) ∧ (∀ v, J (u₁, v₁) ≤ J (u₁, v)) :=
  Iff.rfl

/-- First-block minimality extracted from `IsAltMinStep`. -/
theorem IsAltMinStep.min_fst {J : V × W → ℝ} {u₀ u₁ : V} {v₀ v₁ : W}
    (h : IsAltMinStep J u₀ v₀ u₁ v₁) (u : V) : J (u₁, v₀) ≤ J (u, v₀) :=
  h.1 u

/-- Second-block minimality extracted from `IsAltMinStep`. -/
theorem IsAltMinStep.min_snd {J : V × W → ℝ} {u₀ u₁ : V} {v₀ v₁ : W}
    (h : IsAltMinStep J u₀ v₀ u₁ v₁) (v : W) : J (u₁, v₁) ≤ J (u₁, v) :=
  h.2 v

/-- Monotone energy decrease across a single alternating minimization step. -/
theorem IsAltMinStep.energy_le {J : V × W → ℝ} {u₀ u₁ : V} {v₀ v₁ : W}
    (h : IsAltMinStep J u₀ v₀ u₁ v₁) : J (u₁, v₁) ≤ J (u₀, v₀) :=
  (h.2 v₀).trans (h.1 u₀)

/-- Exact two-block alternating minimization sequence for `J : V × W → ℝ`: every transition
`(u k, v k) ↦ (u (k + 1), v (k + 1))` is an alternating minimization step. -/
@[expose]
def IsAltMinSeq (J : V × W → ℝ) (u : ℕ → V) (v : ℕ → W) : Prop :=
  ∀ k, IsAltMinStep J (u k) (v k) (u (k + 1)) (v (k + 1))

/-- Definitional unfolding of `IsAltMinSeq`. -/
theorem isAltMinSeq_def (J : V × W → ℝ) (u : ℕ → V) (v : ℕ → W) :
    IsAltMinSeq J u v = ∀ k, IsAltMinStep J (u k) (v k) (u (k + 1)) (v (k + 1)) :=
  rfl

/-- Logical equivalence unfolding `IsAltMinSeq`. -/
theorem isAltMinSeq_iff (J : V × W → ℝ) (u : ℕ → V) (v : ℕ → W) :
    IsAltMinSeq J u v ↔ ∀ k, IsAltMinStep J (u k) (v k) (u (k + 1)) (v (k + 1)) :=
  Iff.rfl

/-- Stepwise alternating minimization property extracted from `IsAltMinSeq`. -/
theorem IsAltMinSeq.step {J : V × W → ℝ} {u : ℕ → V} {v : ℕ → W}
    (h : IsAltMinSeq J u v) (k : ℕ) :
    IsAltMinStep J (u k) (v k) (u (k + 1)) (v (k + 1)) :=
  h k

/-- Second-block optimality at any positive iterate index `k ≥ 1` of an alternating minimization
sequence. -/
theorem IsAltMinSeq.min_snd_of_pos {J : V × W → ℝ} {u : ℕ → V} {v : ℕ → W}
    (h : IsAltMinSeq J u v) {k : ℕ} (hk : 1 ≤ k) (w : W) :
    J (u k, v k) ≤ J (u k, w) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hk)
  exact (h m).2 w

/-- Monotone decrease of objective values along an alternating minimization sequence. -/
theorem IsAltMinSeq.antitone {J : V × W → ℝ} {u : ℕ → V} {v : ℕ → W}
    (h : IsAltMinSeq J u v) : Antitone (fun k ↦ J (u k, v k)) :=
  antitone_nat_of_succ_le fun k ↦ (h k).energy_le

end Predicates

/-! ### First-order optimality and half-step descent -/

section BlockDescent

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- If `J : V × W → ℝ` has Fréchet derivative `D` at `(u, v)` and `u` minimizes `w ↦ J (w, v)`,
then the first partial derivative vanishes: `D (du, 0) = 0` for all `du : V`. -/
theorem fderiv_fst_eq_zero_of_isMin_fst {J : V × W → ℝ} {D : (V × W) →L[ℝ] ℝ} {u : V} {v : W}
    (hD : HasFDerivAt J D (u, v)) (hmin : ∀ w, J (u, v) ≤ J (w, v)) (du : V) :
    D (du, 0) = 0 := by
  have hslice : HasFDerivAt (fun w : V ↦ J (w, v)) (D.comp (ContinuousLinearMap.inl ℝ V W)) u :=
    hD.comp u (hasFDerivAt_prodMk_left u v)
  have hloc : IsLocalMin (fun w : V ↦ J (w, v)) u :=
    Filter.Eventually.of_forall hmin
  have hzero : D.comp (ContinuousLinearMap.inl ℝ V W) = 0 := hloc.hasFDerivAt_eq_zero hslice
  have := DFunLike.congr_fun hzero du
  simpa using this

/-- If `J : V × W → ℝ` has Fréchet derivative `D` at `(u, v)` and `v` minimizes `w ↦ J (u, w)`,
then the second partial derivative vanishes: `D (0, dv) = 0` for all `dv : W`. -/
theorem fderiv_snd_eq_zero_of_isMin_snd {J : V × W → ℝ} {D : (V × W) →L[ℝ] ℝ} {u : V} {v : W}
    (hD : HasFDerivAt J D (u, v)) (hmin : ∀ w, J (u, v) ≤ J (u, w)) (dv : W) :
    D (0, dv) = 0 := by
  have hslice : HasFDerivAt (fun w : W ↦ J (u, w)) (D.comp (ContinuousLinearMap.inr ℝ V W)) v :=
    hD.comp v (hasFDerivAt_prodMk_right u v)
  have hloc : IsLocalMin (fun w : W ↦ J (u, w)) v :=
    Filter.Eventually.of_forall hmin
  have hzero : D.comp (ContinuousLinearMap.inr ℝ V W) = 0 := hloc.hasFDerivAt_eq_zero hslice
  have := DFunLike.congr_fun hzero dv
  simpa using this

private lemma suboptimality_block_step_core {Jnext Jcur Jstar β σ L d n Nerr : ℝ}
    {Jtrial : ℝ → ℝ} (hβ : 0 ≤ β) (hσ : 0 < σ) (hL : 0 < L)
    (hdom : β * n ^ 2 ≤ Nerr ^ 2)
    (hmin_cur : Jnext ≤ Jcur)
    (hmin_trial : ∀ t : ℝ, 0 < t → Jnext ≤ Jtrial t)
    (hsmooth : ∀ t : ℝ, 0 < t → Jtrial t ≤ Jcur + t * d + (L / 2) * (t * n) ^ 2)
    (hconv : Jstar ≥ Jcur + d + (σ / 2) * Nerr ^ 2) :
    Jnext - Jstar ≤ (1 - β * σ / L) * (Jcur - Jstar) := by
  by_cases hβ0 : β = 0
  · subst hβ0
    simp only [zero_mul, zero_div, sub_zero, one_mul]
    linarith
  · have hβ_pos : 0 < β := lt_of_le_of_ne hβ (Ne.symm hβ0)
    set t : ℝ := β * σ / L
    have ht_pos : 0 < t := div_pos (mul_pos hβ_pos hσ) hL
    have h1 : Jnext ≤ Jtrial t := hmin_trial t ht_pos
    have h2 : Jtrial t ≤ Jcur + t * d + (L / 2) * (t * n) ^ 2 := hsmooth t ht_pos
    have hquad_cancel : (L / 2) * (t * n) ^ 2 ≤ t * ((σ / 2) * Nerr ^ 2) := by
      have hcoef : (L / 2) * (t * n) ^ 2 = (t * σ / 2) * (β * n ^ 2) := by
        dsimp only [t]
        field_simp [hL.ne']
      rw [hcoef]
      have hmul := mul_le_mul_of_nonneg_left hdom (by positivity : 0 ≤ t * σ / 2)
      linarith
    have hconv_scaled : t * (d + (σ / 2) * Nerr ^ 2) ≤ t * (Jstar - Jcur) := by
      apply mul_le_mul_of_nonneg_left _ ht_pos.le
      linarith
    linarith

private lemma mul_le_of_strongConvex_lipschitz_core {Jstep Jcur d N0 n β σ L : ℝ}
    (hσ : 0 ≤ σ) (hn : n ≠ 0) (hdom : β * n ^ 2 ≤ N0 ^ 2)
    (hconv : Jstep ≥ Jcur + d + (σ / 2) * N0 ^ 2)
    (hsmooth : Jstep ≤ Jcur + d + (L / 2) * n ^ 2) :
    β * σ ≤ L := by
  have hpos : 0 < n ^ 2 := sq_pos_of_ne_zero hn
  have h1 : (σ / 2) * (β * n ^ 2) ≤ (σ / 2) * N0 ^ 2 :=
    mul_le_mul_of_nonneg_left hdom (by linarith)
  have h2 : (β * σ) * n ^ 2 ≤ L * n ^ 2 := by linarith
  exact le_of_mul_le_mul_right h2 hpos

/-- One-block suboptimality contraction for an exact minimization over the first block `V`.

At `(u, v)` where the second partial derivative vanishes (`∀ dv, D (0, dv) = 0`), combining
seminorm domination `βs * (Ns x.1) ^ 2 ≤ (N x) ^ 2`, strong convexity toward `(uStar, vStar)` with
modulus `σ > 0`, and first-block quadratic upper bound with constant `Ls > 0` yields the linear
contraction factor `1 - βs * σ / Ls`. -/
theorem suboptimality_fst_step_le {J : V × W → ℝ} {D : (V × W) →L[ℝ] ℝ}
    {N : Seminorm ℝ (V × W)} {Ns : Seminorm ℝ V} {βs σ Ls : ℝ}
    {u u' uStar : V} {v vStar : W}
    (hβs : 0 ≤ βs) (hdom : ∀ x : V × W, βs * (Ns x.1) ^ 2 ≤ (N x) ^ 2)
    (hσ : 0 < σ) (hLs : 0 < Ls)
    (hD_snd : ∀ dv : W, D (0, dv) = 0)
    (hconv : J (uStar, vStar) ≥ J (u, v) + D (uStar - u, vStar - v) +
      (σ / 2) * (N (uStar - u, vStar - v)) ^ 2)
    (hsmooth : ∀ du : V, J (u + du, v) ≤ J (u, v) + D (du, 0) + (Ls / 2) * (Ns du) ^ 2)
    (hmin : ∀ w : V, J (u', v) ≤ J (w, v)) :
    J (u', v) - J (uStar, vStar) ≤ (1 - βs * σ / Ls) * (J (u, v) - J (uStar, vStar)) := by
  have hD_eq : D (uStar - u, 0) = D (uStar - u, vStar - v) := by
    have hdecomp : (uStar - u, vStar - v) = (uStar - u, 0) + (0, vStar - v) := by
      ext <;> simp
    rw [hdecomp, map_add, hD_snd (vStar - v), add_zero]
  refine suboptimality_block_step_core hβs hσ hLs (hdom (uStar - u, vStar - v)) (hmin u)
    (fun t _ ↦ hmin (u + t • (uStar - u))) (fun t ht ↦ ?_) hconv
  have hD_smul : D (t • (uStar - u), 0) = t * D (uStar - u, vStar - v) := by
    have hpair : (t • (uStar - u), (0 : W)) = t • (uStar - u, (0 : W)) := by ext <;> simp
    rw [hpair, map_smul, smul_eq_mul, hD_eq]
  have hNs_smul : Ns (t • (uStar - u)) = t * Ns (uStar - u) := by
    rw [map_smul_eq_mul, Real.norm_of_nonneg ht.le]
  simpa only [hD_smul, hNs_smul] using hsmooth (t • (uStar - u))

/-- One-block suboptimality contraction for an exact minimization over the second block `W`.

At `(u, v)` where the first partial derivative vanishes (`∀ du, D (du, 0) = 0`), combining
seminorm domination `βf * (Nf x.2) ^ 2 ≤ (N x) ^ 2`, strong convexity toward `(uStar, vStar)` with
modulus `σ > 0`, and second-block quadratic upper bound with constant `Lf > 0` yields the linear
contraction factor `1 - βf * σ / Lf`. -/
theorem suboptimality_snd_step_le {J : V × W → ℝ} {D : (V × W) →L[ℝ] ℝ}
    {N : Seminorm ℝ (V × W)} {Nf : Seminorm ℝ W} {βf σ Lf : ℝ}
    {u uStar : V} {v v' vStar : W}
    (hβf : 0 ≤ βf) (hdom : ∀ x : V × W, βf * (Nf x.2) ^ 2 ≤ (N x) ^ 2)
    (hσ : 0 < σ) (hLf : 0 < Lf)
    (hD_fst : ∀ du : V, D (du, 0) = 0)
    (hconv : J (uStar, vStar) ≥ J (u, v) + D (uStar - u, vStar - v) +
      (σ / 2) * (N (uStar - u, vStar - v)) ^ 2)
    (hsmooth : ∀ dv : W, J (u, v + dv) ≤ J (u, v) + D (0, dv) + (Lf / 2) * (Nf dv) ^ 2)
    (hmin : ∀ w : W, J (u, v') ≤ J (u, w)) :
    J (u, v') - J (uStar, vStar) ≤ (1 - βf * σ / Lf) * (J (u, v) - J (uStar, vStar)) := by
  have hD_eq : D (0, vStar - v) = D (uStar - u, vStar - v) := by
    have hdecomp : (uStar - u, vStar - v) = (uStar - u, 0) + (0, vStar - v) := by
      ext <;> simp
    rw [hdecomp, map_add, hD_fst (uStar - u), zero_add]
  refine suboptimality_block_step_core hβf hσ hLf (hdom (uStar - u, vStar - v)) (hmin v)
    (fun t _ ↦ hmin (v + t • (vStar - v))) (fun t ht ↦ ?_) hconv
  have hD_smul : D (0, t • (vStar - v)) = t * D (uStar - u, vStar - v) := by
    have hpair : ((0 : V), t • (vStar - v)) = t • ((0 : V), vStar - v) := by ext <;> simp
    rw [hpair, map_smul, smul_eq_mul, hD_eq]
  have hNf_smul : Nf (t • (vStar - v)) = t * Nf (vStar - v) := by
    rw [map_smul_eq_mul, Real.norm_of_nonneg ht.le]
  simpa only [hD_smul, hNf_smul] using hsmooth (t • (vStar - v))

/-- Compatibility bound `βs * σ ≤ Ls`: if strong convexity wrt `N`, first-block smoothness wrt `Ns`,
and seminorm domination `βs * (Ns x.1) ^ 2 ≤ (N x) ^ 2` all hold at `(u, v)` and `Ns` is not
identically zero, then `βs * σ ≤ Ls`. -/
theorem mul_le_of_strongConvex_lipschitz_fst {J : V × W → ℝ} {D : (V × W) →L[ℝ] ℝ}
    {N : Seminorm ℝ (V × W)} {Ns : Seminorm ℝ V} {βs σ Ls : ℝ} {u : V} {v : W}
    (hσ : 0 ≤ σ) (hdom : ∀ x : V × W, βs * (Ns x.1) ^ 2 ≤ (N x) ^ 2)
    (hconv : ∀ du : V, J (u + du, v) ≥ J (u, v) + D (du, 0) + (σ / 2) * (N (du, 0)) ^ 2)
    (hsmooth : ∀ du : V, J (u + du, v) ≤ J (u, v) + D (du, 0) + (Ls / 2) * (Ns du) ^ 2)
    (hNs : ∃ du : V, Ns du ≠ 0) :
    βs * σ ≤ Ls := by
  obtain ⟨du, hdu⟩ := hNs
  exact mul_le_of_strongConvex_lipschitz_core hσ hdu (hdom (du, 0)) (hconv du) (hsmooth du)

/-- Compatibility bound `βf * σ ≤ Lf`: if strong convexity wrt `N`, second-block smoothness wrt
`Nf`, and seminorm domination `βf * (Nf x.2) ^ 2 ≤ (N x) ^ 2` all hold at `(u, v)` and `Nf` is not
identically zero, then `βf * σ ≤ Lf`. -/
theorem mul_le_of_strongConvex_lipschitz_snd {J : V × W → ℝ} {D : (V × W) →L[ℝ] ℝ}
    {N : Seminorm ℝ (V × W)} {Nf : Seminorm ℝ W} {βf σ Lf : ℝ} {u : V} {v : W}
    (hσ : 0 ≤ σ) (hdom : ∀ x : V × W, βf * (Nf x.2) ^ 2 ≤ (N x) ^ 2)
    (hconv : ∀ dv : W, J (u, v + dv) ≥ J (u, v) + D (0, dv) + (σ / 2) * (N (0, dv)) ^ 2)
    (hsmooth : ∀ dv : W, J (u, v + dv) ≤ J (u, v) + D (0, dv) + (Lf / 2) * (Nf dv) ^ 2)
    (hNf : ∃ dv : W, Nf dv ≠ 0) :
    βf * σ ≤ Lf := by
  obtain ⟨dv, hdv⟩ := hNf
  exact mul_le_of_strongConvex_lipschitz_core hσ hdv (hdom (0, dv)) (hconv dv) (hsmooth dv)

/-! ### Full alternating minimization convergence -/

/-- One-factor suboptimality contraction across a single alternating minimization step from an
arbitrary starting point `(u₀, v₀)`. -/
theorem altMinStep_suboptimality_le_one_factor {J : V × W → ℝ} {D₁ : (V × W) →L[ℝ] ℝ}
    {N : Seminorm ℝ (V × W)} {Nf : Seminorm ℝ W} {βf σ Lf : ℝ}
    {u₀ u₁ uStar : V} {v₀ v₁ vStar : W}
    (hstep : IsAltMinStep J u₀ v₀ u₁ v₁)
    (hD₁ : HasFDerivAt J D₁ (u₁, v₀))
    (hβf : 0 ≤ βf) (hdom_f : ∀ x : V × W, βf * (Nf x.2) ^ 2 ≤ (N x) ^ 2)
    (hσ : 0 < σ) (hLf : 0 < Lf) (hcompat_f : βf * σ ≤ Lf)
    (hconv₁ : J (uStar, vStar) ≥ J (u₁, v₀) + D₁ (uStar - u₁, vStar - v₀) +
      (σ / 2) * (N (uStar - u₁, vStar - v₀)) ^ 2)
    (hsmooth_f : ∀ dv : W, J (u₁, v₀ + dv) ≤ J (u₁, v₀) + D₁ (0, dv) + (Lf / 2) * (Nf dv) ^ 2) :
    J (u₁, v₁) - J (uStar, vStar) ≤ (1 - βf * σ / Lf) * (J (u₀, v₀) - J (uStar, vStar)) := by
  have hD₁_fst : ∀ du : V, D₁ (du, 0) = 0 :=
    fderiv_fst_eq_zero_of_isMin_fst hD₁ hstep.1
  have hsnd := suboptimality_snd_step_le hβf hdom_f hσ hLf hD₁_fst hconv₁ hsmooth_f hstep.2
  have hfactor : 0 ≤ 1 - βf * σ / Lf := by
    rw [sub_nonneg, div_le_one hLf]
    exact hcompat_f
  have hfst : J (u₁, v₀) - J (uStar, vStar) ≤ J (u₀, v₀) - J (uStar, vStar) := by
    have := hstep.1 u₀
    linarith
  exact hsnd.trans (mul_le_mul_of_nonneg_left hfst hfactor)

/-- Two-factor suboptimality contraction across a single alternating minimization step when the
starting point `(u₀, v₀)` is optimal in the second block (`∀ w, J (u₀, v₀) ≤ J (u₀, w)`). -/
theorem altMinStep_suboptimality_le_of_snd_min {J : V × W → ℝ} {D₀ D₁ : (V × W) →L[ℝ] ℝ}
    {N : Seminorm ℝ (V × W)} {Ns : Seminorm ℝ V} {Nf : Seminorm ℝ W} {βs βf σ Ls Lf : ℝ}
    {u₀ u₁ uStar : V} {v₀ v₁ vStar : W}
    (hstep : IsAltMinStep J u₀ v₀ u₁ v₁)
    (hD₀ : HasFDerivAt J D₀ (u₀, v₀))
    (hmin₀ : ∀ w : W, J (u₀, v₀) ≤ J (u₀, w))
    (hD₁ : HasFDerivAt J D₁ (u₁, v₀))
    (hβs : 0 ≤ βs) (hdom_s : ∀ x : V × W, βs * (Ns x.1) ^ 2 ≤ (N x) ^ 2)
    (hβf : 0 ≤ βf) (hdom_f : ∀ x : V × W, βf * (Nf x.2) ^ 2 ≤ (N x) ^ 2)
    (hσ : 0 < σ) (hLs : 0 < Ls) (hLf : 0 < Lf) (hcompat_f : βf * σ ≤ Lf)
    (hconv₀ : J (uStar, vStar) ≥ J (u₀, v₀) + D₀ (uStar - u₀, vStar - v₀) +
      (σ / 2) * (N (uStar - u₀, vStar - v₀)) ^ 2)
    (hsmooth_s : ∀ du : V, J (u₀ + du, v₀) ≤ J (u₀, v₀) + D₀ (du, 0) + (Ls / 2) * (Ns du) ^ 2)
    (hconv₁ : J (uStar, vStar) ≥ J (u₁, v₀) + D₁ (uStar - u₁, vStar - v₀) +
      (σ / 2) * (N (uStar - u₁, vStar - v₀)) ^ 2)
    (hsmooth_f : ∀ dv : W, J (u₁, v₀ + dv) ≤ J (u₁, v₀) + D₁ (0, dv) + (Lf / 2) * (Nf dv) ^ 2) :
    J (u₁, v₁) - J (uStar, vStar) ≤
      (1 - βs * σ / Ls) * (1 - βf * σ / Lf) * (J (u₀, v₀) - J (uStar, vStar)) := by
  have hD₀_snd : ∀ dv : W, D₀ (0, dv) = 0 :=
    fderiv_snd_eq_zero_of_isMin_snd hD₀ hmin₀
  have hD₁_fst : ∀ du : V, D₁ (du, 0) = 0 :=
    fderiv_fst_eq_zero_of_isMin_fst hD₁ hstep.1
  have hfst := suboptimality_fst_step_le hβs hdom_s hσ hLs hD₀_snd hconv₀ hsmooth_s hstep.1
  have hsnd := suboptimality_snd_step_le hβf hdom_f hσ hLf hD₁_fst hconv₁ hsmooth_f hstep.2
  have hfactor : 0 ≤ 1 - βf * σ / Lf := by
    rw [sub_nonneg, div_le_one hLf]
    exact hcompat_f
  have hmul := mul_le_mul_of_nonneg_left hfst hfactor
  calc
    J (u₁, v₁) - J (uStar, vStar)
        ≤ (1 - βf * σ / Lf) * (J (u₁, v₀) - J (uStar, vStar)) := hsnd
    _ ≤ (1 - βf * σ / Lf) * ((1 - βs * σ / Ls) * (J (u₀, v₀) - J (uStar, vStar))) := hmul
    _ = (1 - βs * σ / Ls) * (1 - βf * σ / Lf) * (J (u₀, v₀) - J (uStar, vStar)) := by ring

/-- Two-factor linear convergence at every positive index `k ≥ 1` (i.e. iteration `k + 1 ≥ 2`) for
an exact two-block alternating minimization sequence under global Fréchet differentiability,
seminorm domination, strong convexity, and block Lipschitz smoothness. -/
theorem altMinSeq_suboptimality_step_le_of_pos {J : V × W → ℝ} {D : V × W → (V × W) →L[ℝ] ℝ}
    {N : Seminorm ℝ (V × W)} {Ns : Seminorm ℝ V} {Nf : Seminorm ℝ W} {βs βf σ Ls Lf : ℝ}
    {u : ℕ → V} {v : ℕ → W} {uStar : V} {vStar : W}
    (hseq : IsAltMinSeq J u v)
    (hD : ∀ x : V × W, HasFDerivAt J (D x) x)
    (hβs : 0 ≤ βs) (hdom_s : ∀ x : V × W, βs * (Ns x.1) ^ 2 ≤ (N x) ^ 2)
    (hβf : 0 ≤ βf) (hdom_f : ∀ x : V × W, βf * (Nf x.2) ^ 2 ≤ (N x) ^ 2)
    (hσ : 0 < σ) (hLs : 0 < Ls) (hLf : 0 < Lf) (hcompat_f : βf * σ ≤ Lf)
    (hconv : ∀ x y : V × W, J y ≥ J x + D x (y - x) + (σ / 2) * (N (y - x)) ^ 2)
    (hsmooth_s : ∀ (x : V × W) (du : V),
      J (x.1 + du, x.2) ≤ J x + D x (du, 0) + (Ls / 2) * (Ns du) ^ 2)
    (hsmooth_f : ∀ (x : V × W) (dv : W),
      J (x.1, x.2 + dv) ≤ J x + D x (0, dv) + (Lf / 2) * (Nf dv) ^ 2)
    {k : ℕ} (hk : 1 ≤ k) :
    J (u (k + 1), v (k + 1)) - J (uStar, vStar) ≤
      (1 - βs * σ / Ls) * (1 - βf * σ / Lf) * (J (u k, v k) - J (uStar, vStar)) :=
  altMinStep_suboptimality_le_of_snd_min (hseq k) (hD (u k, v k)) (hseq.min_snd_of_pos hk)
    (hD (u (k + 1), v k)) hβs hdom_s hβf hdom_f hσ hLs hLf hcompat_f
    (hconv (u k, v k) (uStar, vStar)) (hsmooth_s (u k, v k))
    (hconv (u (k + 1), v k) (uStar, vStar)) (hsmooth_f (u (k + 1), v k))

/-- Two-factor linear convergence at every index `k : ℕ` (including `k = 0`) for an alternating
minimization sequence whose initialization `(u 0, v 0)` is optimal in the second block. -/
theorem altMinSeq_suboptimality_step_le_of_init_snd_min {J : V × W → ℝ}
    {D : V × W → (V × W) →L[ℝ] ℝ}
    {N : Seminorm ℝ (V × W)} {Ns : Seminorm ℝ V} {Nf : Seminorm ℝ W} {βs βf σ Ls Lf : ℝ}
    {u : ℕ → V} {v : ℕ → W} {uStar : V} {vStar : W}
    (hseq : IsAltMinSeq J u v)
    (hinit : ∀ w : W, J (u 0, v 0) ≤ J (u 0, w))
    (hD : ∀ x : V × W, HasFDerivAt J (D x) x)
    (hβs : 0 ≤ βs) (hdom_s : ∀ x : V × W, βs * (Ns x.1) ^ 2 ≤ (N x) ^ 2)
    (hβf : 0 ≤ βf) (hdom_f : ∀ x : V × W, βf * (Nf x.2) ^ 2 ≤ (N x) ^ 2)
    (hσ : 0 < σ) (hLs : 0 < Ls) (hLf : 0 < Lf) (hcompat_f : βf * σ ≤ Lf)
    (hconv : ∀ x y : V × W, J y ≥ J x + D x (y - x) + (σ / 2) * (N (y - x)) ^ 2)
    (hsmooth_s : ∀ (x : V × W) (du : V),
      J (x.1 + du, x.2) ≤ J x + D x (du, 0) + (Ls / 2) * (Ns du) ^ 2)
    (hsmooth_f : ∀ (x : V × W) (dv : W),
      J (x.1, x.2 + dv) ≤ J x + D x (0, dv) + (Lf / 2) * (Nf dv) ^ 2)
    (k : ℕ) :
    J (u (k + 1), v (k + 1)) - J (uStar, vStar) ≤
      (1 - βs * σ / Ls) * (1 - βf * σ / Lf) * (J (u k, v k) - J (uStar, vStar)) := by
  cases k with
  | zero =>
    exact altMinStep_suboptimality_le_of_snd_min (hseq 0) (hD (u 0, v 0)) hinit
      (hD (u 1, v 0)) hβs hdom_s hβf hdom_f hσ hLs hLf hcompat_f
      (hconv (u 0, v 0) (uStar, vStar)) (hsmooth_s (u 0, v 0))
      (hconv (u 1, v 0) (uStar, vStar)) (hsmooth_f (u 1, v 0))
  | succ m =>
    exact altMinSeq_suboptimality_step_le_of_pos hseq hD hβs hdom_s hβf hdom_f hσ hLs hLf
      hcompat_f hconv hsmooth_s hsmooth_f (Nat.succ_le_succ (Nat.zero_le m))

end BlockDescent

/-! ### Quadratic functional specialization -/

section Quadratic

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Bounded quadratic energy functional `x ↦ (1 / 2) * a x x - ℓ x` associated with a continuous
bilinear form `a : (V × W) →L[ℝ] (V × W) →L[ℝ] ℝ` and continuous linear functional
`ℓ : (V × W) →L[ℝ] ℝ`. -/
@[expose]
noncomputable def quadEnergy (a : (V × W) →L[ℝ] (V × W) →L[ℝ] ℝ) (ℓ : (V × W) →L[ℝ] ℝ)
    (x : V × W) : ℝ :=
  (1 / 2 : ℝ) * a x x - ℓ x

/-- Definitional unfolding of `quadEnergy`. -/
theorem quadEnergy_def (a : (V × W) →L[ℝ] (V × W) →L[ℝ] ℝ) (ℓ : (V × W) →L[ℝ] ℝ) (x : V × W) :
    quadEnergy a ℓ x = (1 / 2 : ℝ) * a x x - ℓ x :=
  rfl

@[simp, grind =]
theorem quadEnergy_zero (a : (V × W) →L[ℝ] (V × W) →L[ℝ] ℝ) (ℓ : (V × W) →L[ℝ] ℝ) :
    quadEnergy a ℓ 0 = 0 := by
  simp [quadEnergy_def]

private lemma quad_cauchy_schwarz {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : E →L[ℝ] E →L[ℝ] ℝ) (ha_symm : ∀ x y, a x y = a y x)
    (ha_nonneg : ∀ x, 0 ≤ a x x) (x y : E) :
    a x y ≤ Real.sqrt (a x x) * Real.sqrt (a y y) := by
  have hdisc : (a x y) ^ 2 ≤ a x x * a y y := by
    by_cases hy : a y y = 0
    · have h0 : ∀ t : ℝ, 0 ≤ a x x + 2 * t * a x y := fun t ↦ by
        have h := ha_nonneg (x + t • y)
        simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, ha_symm y x, hy] at h
        linarith
      have hxy : a x y = 0 := by
        by_contra hne
        have h := h0 (-(a x x + 1) / (2 * a x y))
        have h2 : 2 * (-(a x x + 1) / (2 * a x y)) * a x y = -(a x x + 1) := by
          field_simp [hne]
        linarith
      simp [hy, hxy]
    · have hy_pos : 0 < a y y := lt_of_le_of_ne (ha_nonneg y) (Ne.symm hy)
      have h := ha_nonneg (x + (-(a x y / a y y)) • y)
      simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, ha_symm y x] at h
      have hmul := mul_nonneg h hy_pos.le
      have halg : (a x x + -(a x y / a y y) * a x y +
          -(a x y / a y y) * (a x y + -(a x y / a y y) * a y y)) * a y y =
          a x x * a y y - (a x y) ^ 2 := by
        field_simp [hy_pos.ne']
        ring
      linarith
  have hsqrt : Real.sqrt ((a x y) ^ 2) ≤ Real.sqrt (a x x * a y y) :=
    Real.sqrt_le_sqrt hdisc
  rw [Real.sqrt_mul (ha_nonneg x)] at hsqrt
  exact (le_abs_self (a x y)).trans (by simpa [Real.sqrt_sq_eq_abs] using hsqrt)

/-- Energy seminorm `x ↦ √(a x x)` on `V × W` induced by a symmetric positive semidefinite
continuous bilinear form `a`. -/
noncomputable def quadSeminorm (a : (V × W) →L[ℝ] (V × W) →L[ℝ] ℝ)
    (ha_symm : ∀ x y, a x y = a y x) (ha_nonneg : ∀ x, 0 ≤ a x x) :
    Seminorm ℝ (V × W) :=
  Seminorm.of (fun x ↦ Real.sqrt (a x x))
    (fun x y ↦ by
      have hcs := quad_cauchy_schwarz a ha_symm ha_nonneg x y
      have hsq : a (x + y) (x + y) ≤ (Real.sqrt (a x x) + Real.sqrt (a y y)) ^ 2 := by
        have hexp : a (x + y) (x + y) = a x x + 2 * a x y + a y y := by
          simp only [map_add, add_apply, ha_symm y x]
          ring
        rw [hexp, add_sq, Real.sq_sqrt (ha_nonneg x), Real.sq_sqrt (ha_nonneg y)]
        linarith
      have hnonneg : 0 ≤ Real.sqrt (a x x) + Real.sqrt (a y y) := by positivity
      calc
        Real.sqrt (a (x + y) (x + y))
            ≤ Real.sqrt ((Real.sqrt (a x x) + Real.sqrt (a y y)) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = Real.sqrt (a x x) + Real.sqrt (a y y) := Real.sqrt_sq hnonneg)
    (fun c x ↦ by
      simp only [map_smul, smul_apply, smul_eq_mul]
      rw [show c * (c * a x x) = c ^ 2 * a x x by ring, Real.sqrt_mul (sq_nonneg c),
        Real.sqrt_sq_eq_abs, Real.norm_eq_abs])

/-- Pointwise evaluation of `quadSeminorm`. -/
theorem quadSeminorm_apply (a : (V × W) →L[ℝ] (V × W) →L[ℝ] ℝ)
    (ha_symm : ∀ x y, a x y = a y x) (ha_nonneg : ∀ x, 0 ≤ a x x) (x : V × W) :
    quadSeminorm a ha_symm ha_nonneg x = Real.sqrt (a x x) := by
  rfl

/-- Squaring `quadSeminorm` recovers the quadratic form `a x x`. -/
@[simp, grind =]
theorem quadSeminorm_sq (a : (V × W) →L[ℝ] (V × W) →L[ℝ] ℝ)
    (ha_symm : ∀ x y, a x y = a y x) (ha_nonneg : ∀ x, 0 ≤ a x x) (x : V × W) :
    (quadSeminorm a ha_symm ha_nonneg x) ^ 2 = a x x :=
  Real.sq_sqrt (ha_nonneg x)

/-- First-block energy seminorm `u ↦ √(a (u, 0) (u, 0))` on `V`. -/
noncomputable def quadSeminormLeft (a : (V × W) →L[ℝ] (V × W) →L[ℝ] ℝ)
    (ha_symm : ∀ x y, a x y = a y x) (ha_nonneg : ∀ x, 0 ≤ a x x) :
    Seminorm ℝ V :=
  (quadSeminorm a ha_symm ha_nonneg).comp (LinearMap.inl ℝ V W)

/-- Pointwise evaluation of `quadSeminormLeft`. -/
theorem quadSeminormLeft_apply (a : (V × W) →L[ℝ] (V × W) →L[ℝ] ℝ)
    (ha_symm : ∀ x y, a x y = a y x) (ha_nonneg : ∀ x, 0 ≤ a x x) (u : V) :
    quadSeminormLeft a ha_symm ha_nonneg u = Real.sqrt (a (u, 0) (u, 0)) := by
  rfl

/-- Squaring `quadSeminormLeft` recovers `a (u, 0) (u, 0)`. -/
@[simp, grind =]
theorem quadSeminormLeft_sq (a : (V × W) →L[ℝ] (V × W) →L[ℝ] ℝ)
    (ha_symm : ∀ x y, a x y = a y x) (ha_nonneg : ∀ x, 0 ≤ a x x) (u : V) :
    (quadSeminormLeft a ha_symm ha_nonneg u) ^ 2 = a (u, 0) (u, 0) :=
  Real.sq_sqrt (ha_nonneg (u, 0))

/-- Second-block energy seminorm `v ↦ √(a (0, v) (0, v))` on `W`. -/
noncomputable def quadSeminormRight (a : (V × W) →L[ℝ] (V × W) →L[ℝ] ℝ)
    (ha_symm : ∀ x y, a x y = a y x) (ha_nonneg : ∀ x, 0 ≤ a x x) :
    Seminorm ℝ W :=
  (quadSeminorm a ha_symm ha_nonneg).comp (LinearMap.inr ℝ V W)

/-- Pointwise evaluation of `quadSeminormRight`. -/
theorem quadSeminormRight_apply (a : (V × W) →L[ℝ] (V × W) →L[ℝ] ℝ)
    (ha_symm : ∀ x y, a x y = a y x) (ha_nonneg : ∀ x, 0 ≤ a x x) (v : W) :
    quadSeminormRight a ha_symm ha_nonneg v = Real.sqrt (a (0, v) (0, v)) := by
  rfl

/-- Squaring `quadSeminormRight` recovers `a (0, v) (0, v)`. -/
@[simp, grind =]
theorem quadSeminormRight_sq (a : (V × W) →L[ℝ] (V × W) →L[ℝ] ℝ)
    (ha_symm : ∀ x y, a x y = a y x) (ha_nonneg : ∀ x, 0 ≤ a x x) (v : W) :
    (quadSeminormRight a ha_symm ha_nonneg v) ^ 2 = a (0, v) (0, v) :=
  Real.sq_sqrt (ha_nonneg (0, v))

/-- Exact second-order Taylor expansion of `quadEnergy a ℓ` for a symmetric continuous bilinear
form `a`. -/
theorem quadEnergy_expand (a : (V × W) →L[ℝ] (V × W) →L[ℝ] ℝ)
    (ha_symm : ∀ x y, a x y = a y x) (ℓ : (V × W) →L[ℝ] ℝ) (x h : V × W) :
    quadEnergy a ℓ (x + h) = quadEnergy a ℓ x + (a x h - ℓ h) + (1 / 2 : ℝ) * a h h := by
  simp only [quadEnergy_def, map_add, add_apply, ha_symm h x]
  ring

/-- Fréchet derivative of `quadEnergy a ℓ` at `x` for a symmetric continuous bilinear form `a`:
`D (quadEnergy a ℓ) x = a x - ℓ`. -/
theorem hasFDerivAt_quadEnergy (a : (V × W) →L[ℝ] (V × W) →L[ℝ] ℝ)
    (ha_symm : ∀ x y, a x y = a y x) (ℓ : (V × W) →L[ℝ] ℝ) (x : V × W) :
    HasFDerivAt (quadEnergy a ℓ) (a x - ℓ) x := by
  have hbil : HasFDerivAt (fun y : V × W ↦ a y y)
      (a.precompR (V × W) x (ContinuousLinearMap.id ℝ (V × W)) +
        a.precompL (V × W) (ContinuousLinearMap.id ℝ (V × W)) x) x :=
    a.hasFDerivAt_of_bilinear (hasFDerivAt_id x) (hasFDerivAt_id x)
  have hhalf := hbil.const_mul (1 / 2 : ℝ)
  have hsub := hhalf.sub (ℓ.hasFDerivAt (x := x))
  have hD : (1 / 2 : ℝ) • (a.precompR (V × W) x (ContinuousLinearMap.id ℝ (V × W)) +
      a.precompL (V × W) (ContinuousLinearMap.id ℝ (V × W)) x) - ℓ = a x - ℓ := by
    apply DFunLike.ext
    intro h
    simp only [sub_apply, smul_apply, add_apply, ContinuousLinearMap.precompR_apply,
      ContinuousLinearMap.compL_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.precompL_apply, ContinuousLinearMap.id_apply, smul_eq_mul, ha_symm h x]
    ring
  rw [hD] at hsub
  exact hsub

/-- Global minimality of `xStar` for `quadEnergy a ℓ` (with symmetric positive semidefinite `a`) is
equivalent to the variational equation `∀ h, a xStar h = ℓ h`. -/
theorem quadEnergy_isMin_iff_forall_eq (a : (V × W) →L[ℝ] (V × W) →L[ℝ] ℝ)
    (ha_symm : ∀ x y, a x y = a y x) (ha_nonneg : ∀ x, 0 ≤ a x x)
    (ℓ : (V × W) →L[ℝ] ℝ) (xStar : V × W) :
    (∀ y, quadEnergy a ℓ xStar ≤ quadEnergy a ℓ y) ↔ (∀ h, a xStar h = ℓ h) := by
  constructor
  · intro hmin h
    have hloc : IsLocalMin (quadEnergy a ℓ) xStar := Filter.Eventually.of_forall hmin
    have hzero : a xStar - ℓ = 0 :=
      hloc.hasFDerivAt_eq_zero (hasFDerivAt_quadEnergy a ha_symm ℓ xStar)
    have := DFunLike.congr_fun hzero h
    simp only [sub_apply, zero_apply, sub_eq_zero] at this
    exact this
  · intro heq y
    have hexp := quadEnergy_expand a ha_symm ℓ xStar (y - xStar)
    rw [add_sub_cancel, heq (y - xStar), sub_self, add_zero] at hexp
    have hnn := ha_nonneg (y - xStar)
    linarith

/-- Exact quadratic excess identity at a variational solution `∀ h, a xStar h = ℓ h`:
`quadEnergy a ℓ x - quadEnergy a ℓ xStar = (1 / 2) * a (x - xStar) (x - xStar)`. -/
theorem quadEnergy_sub_min_eq_half (a : (V × W) →L[ℝ] (V × W) →L[ℝ] ℝ)
    (ha_symm : ∀ x y, a x y = a y x) (ℓ : (V × W) →L[ℝ] ℝ) {xStar : V × W}
    (hxStar : ∀ h, a xStar h = ℓ h) (x : V × W) :
    quadEnergy a ℓ x - quadEnergy a ℓ xStar = (1 / 2 : ℝ) * a (x - xStar) (x - xStar) := by
  have hexp := quadEnergy_expand a ha_symm ℓ xStar (x - xStar)
  rw [add_sub_cancel, hxStar (x - xStar), sub_self, add_zero] at hexp
  linarith

private lemma quadEnergy_strongConvex (a : (V × W) →L[ℝ] (V × W) →L[ℝ] ℝ)
    (ha_symm : ∀ x y, a x y = a y x) (ha_nonneg : ∀ x, 0 ≤ a x x)
    (ℓ : (V × W) →L[ℝ] ℝ) (x y : V × W) :
    quadEnergy a ℓ y ≥ quadEnergy a ℓ x + (a x - ℓ) (y - x) +
      ((1 : ℝ) / 2) * (quadSeminorm a ha_symm ha_nonneg (y - x)) ^ 2 := by
  have hexp := quadEnergy_expand a ha_symm ℓ x (y - x)
  rw [add_sub_cancel] at hexp
  simp only [sub_apply, quadSeminorm_sq]
  linarith

private lemma quadEnergy_smooth_fst (a : (V × W) →L[ℝ] (V × W) →L[ℝ] ℝ)
    (ha_symm : ∀ x y, a x y = a y x) (ha_nonneg : ∀ x, 0 ≤ a x x)
    (ℓ : (V × W) →L[ℝ] ℝ) (x : V × W) (du : V) :
    quadEnergy a ℓ (x.1 + du, x.2) ≤ quadEnergy a ℓ x + (a x - ℓ) (du, 0) +
      ((1 : ℝ) / 2) * (quadSeminormLeft a ha_symm ha_nonneg du) ^ 2 := by
  have hexp := quadEnergy_expand a ha_symm ℓ x (du, 0)
  have hadd : x + (du, (0 : W)) = (x.1 + du, x.2) := by ext <;> simp
  rw [hadd] at hexp
  simp only [sub_apply, quadSeminormLeft_sq]
  linarith

private lemma quadEnergy_smooth_snd (a : (V × W) →L[ℝ] (V × W) →L[ℝ] ℝ)
    (ha_symm : ∀ x y, a x y = a y x) (ha_nonneg : ∀ x, 0 ≤ a x x)
    (ℓ : (V × W) →L[ℝ] ℝ) (x : V × W) (dv : W) :
    quadEnergy a ℓ (x.1, x.2 + dv) ≤ quadEnergy a ℓ x + (a x - ℓ) (0, dv) +
      ((1 : ℝ) / 2) * (quadSeminormRight a ha_symm ha_nonneg dv) ^ 2 := by
  have hexp := quadEnergy_expand a ha_symm ℓ x (0, dv)
  have hadd : x + ((0 : V), dv) = (x.1, x.2 + dv) := by ext <;> simp
  rw [hadd] at hexp
  simp only [sub_apply, quadSeminormRight_sq]
  linarith

private lemma quadSeminorm_dom_left (a : (V × W) →L[ℝ] (V × W) →L[ℝ] ℝ)
    (ha_symm : ∀ x y, a x y = a y x) (ha_nonneg : ∀ x, 0 ≤ a x x) {βs : ℝ}
    (hdom_s : ∀ (u : V) (v : W), βs * a (u, 0) (u, 0) ≤ a (u, v) (u, v)) (x : V × W) :
    βs * (quadSeminormLeft a ha_symm ha_nonneg x.1) ^ 2 ≤
      (quadSeminorm a ha_symm ha_nonneg x) ^ 2 := by
  rw [quadSeminormLeft_sq, quadSeminorm_sq]
  exact hdom_s x.1 x.2

private lemma quadSeminorm_dom_right (a : (V × W) →L[ℝ] (V × W) →L[ℝ] ℝ)
    (ha_symm : ∀ x y, a x y = a y x) (ha_nonneg : ∀ x, 0 ≤ a x x) {βf : ℝ}
    (hdom_f : ∀ (u : V) (v : W), βf * a (0, v) (0, v) ≤ a (u, v) (u, v)) (x : V × W) :
    βf * (quadSeminormRight a ha_symm ha_nonneg x.2) ^ 2 ≤
      (quadSeminorm a ha_symm ha_nonneg x) ^ 2 := by
  rw [quadSeminormRight_sq, quadSeminorm_sq]
  exact hdom_f x.1 x.2

/-- Linear convergence in energy seminorm at every positive index `k ≥ 1` for alternating
minimization applied to a symmetric positive semidefinite quadratic functional `quadEnergy a ℓ`. -/
theorem quadEnergy_altMinSeq_step_le_of_pos (a : (V × W) →L[ℝ] (V × W) →L[ℝ] ℝ)
    (ha_symm : ∀ x y, a x y = a y x) (ha_nonneg : ∀ x, 0 ≤ a x x)
    (ℓ : (V × W) →L[ℝ] ℝ) {βs βf : ℝ}
    (hβs0 : 0 ≤ βs) (hβf0 : 0 ≤ βf) (hβf1 : βf ≤ 1)
    (hdom_s : ∀ (u : V) (v : W), βs * a (u, 0) (u, 0) ≤ a (u, v) (u, v))
    (hdom_f : ∀ (u : V) (v : W), βf * a (0, v) (0, v) ≤ a (u, v) (u, v))
    {u : ℕ → V} {v : ℕ → W} {uStar : V} {vStar : W}
    (hseq : IsAltMinSeq (quadEnergy a ℓ) u v)
    (hxStar : ∀ h, a (uStar, vStar) h = ℓ h)
    {k : ℕ} (hk : 1 ≤ k) :
    a (u (k + 1) - uStar, v (k + 1) - vStar) (u (k + 1) - uStar, v (k + 1) - vStar) ≤
      (1 - βs) * (1 - βf) * a (u k - uStar, v k - vStar) (u k - uStar, v k - vStar) := by
  have hsub := altMinSeq_suboptimality_step_le_of_pos
    (D := fun x ↦ a x - ℓ) (N := quadSeminorm a ha_symm ha_nonneg)
    (Ns := quadSeminormLeft a ha_symm ha_nonneg)
    (Nf := quadSeminormRight a ha_symm ha_nonneg)
    (σ := 1) (Ls := 1) (Lf := 1) (uStar := uStar) (vStar := vStar)
    hseq (hasFDerivAt_quadEnergy a ha_symm ℓ)
    hβs0 (quadSeminorm_dom_left a ha_symm ha_nonneg hdom_s)
    hβf0 (quadSeminorm_dom_right a ha_symm ha_nonneg hdom_f)
    zero_lt_one zero_lt_one zero_lt_one (by simpa using hβf1)
    (quadEnergy_strongConvex a ha_symm ha_nonneg ℓ)
    (quadEnergy_smooth_fst a ha_symm ha_nonneg ℓ)
    (quadEnergy_smooth_snd a ha_symm ha_nonneg ℓ) hk
  rw [quadEnergy_sub_min_eq_half a ha_symm ℓ hxStar (u (k + 1), v (k + 1)),
    quadEnergy_sub_min_eq_half a ha_symm ℓ hxStar (u k, v k)] at hsub
  simp only [mul_one, div_one, Prod.mk_sub_mk] at hsub
  linarith

/-- Linear convergence in energy seminorm at every index `k : ℕ` (including `k = 0`) for alternating
minimization applied to `quadEnergy a ℓ` when the initialization `(u 0, v 0)` is optimal in the
second block. -/
theorem quadEnergy_altMinSeq_step_le_of_init_snd_min (a : (V × W) →L[ℝ] (V × W) →L[ℝ] ℝ)
    (ha_symm : ∀ x y, a x y = a y x) (ha_nonneg : ∀ x, 0 ≤ a x x)
    (ℓ : (V × W) →L[ℝ] ℝ) {βs βf : ℝ}
    (hβs0 : 0 ≤ βs) (hβf0 : 0 ≤ βf) (hβf1 : βf ≤ 1)
    (hdom_s : ∀ (u : V) (v : W), βs * a (u, 0) (u, 0) ≤ a (u, v) (u, v))
    (hdom_f : ∀ (u : V) (v : W), βf * a (0, v) (0, v) ≤ a (u, v) (u, v))
    {u : ℕ → V} {v : ℕ → W} {uStar : V} {vStar : W}
    (hseq : IsAltMinSeq (quadEnergy a ℓ) u v)
    (hinit : ∀ w : W, quadEnergy a ℓ (u 0, v 0) ≤ quadEnergy a ℓ (u 0, w))
    (hxStar : ∀ h, a (uStar, vStar) h = ℓ h)
    (k : ℕ) :
    a (u (k + 1) - uStar, v (k + 1) - vStar) (u (k + 1) - uStar, v (k + 1) - vStar) ≤
      (1 - βs) * (1 - βf) * a (u k - uStar, v k - vStar) (u k - uStar, v k - vStar) := by
  have hsub := altMinSeq_suboptimality_step_le_of_init_snd_min
    (D := fun x ↦ a x - ℓ) (N := quadSeminorm a ha_symm ha_nonneg)
    (Ns := quadSeminormLeft a ha_symm ha_nonneg)
    (Nf := quadSeminormRight a ha_symm ha_nonneg)
    (σ := 1) (Ls := 1) (Lf := 1) (uStar := uStar) (vStar := vStar)
    hseq hinit (hasFDerivAt_quadEnergy a ha_symm ℓ)
    hβs0 (quadSeminorm_dom_left a ha_symm ha_nonneg hdom_s)
    hβf0 (quadSeminorm_dom_right a ha_symm ha_nonneg hdom_f)
    zero_lt_one zero_lt_one zero_lt_one (by simpa using hβf1)
    (quadEnergy_strongConvex a ha_symm ha_nonneg ℓ)
    (quadEnergy_smooth_fst a ha_symm ha_nonneg ℓ)
    (quadEnergy_smooth_snd a ha_symm ha_nonneg ℓ) k
  rw [quadEnergy_sub_min_eq_half a ha_symm ℓ hxStar (u (k + 1), v (k + 1)),
    quadEnergy_sub_min_eq_half a ha_symm ℓ hxStar (u k, v k)] at hsub
  simp only [mul_one, div_one, Prod.mk_sub_mk] at hsub
  linarith

/-- One-factor contraction bound at the first iteration `k = 0` for alternating minimization applied
to `quadEnergy a ℓ` from an arbitrary initialization `(u 0, v 0)`. -/
theorem quadEnergy_altMinSeq_step_one_le (a : (V × W) →L[ℝ] (V × W) →L[ℝ] ℝ)
    (ha_symm : ∀ x y, a x y = a y x) (ha_nonneg : ∀ x, 0 ≤ a x x)
    (ℓ : (V × W) →L[ℝ] ℝ) {βf : ℝ}
    (hβf0 : 0 ≤ βf) (hβf1 : βf ≤ 1)
    (hdom_f : ∀ (u : V) (v : W), βf * a (0, v) (0, v) ≤ a (u, v) (u, v))
    {u : ℕ → V} {v : ℕ → W} {uStar : V} {vStar : W}
    (hseq : IsAltMinSeq (quadEnergy a ℓ) u v)
    (hxStar : ∀ h, a (uStar, vStar) h = ℓ h) :
    a (u 1 - uStar, v 1 - vStar) (u 1 - uStar, v 1 - vStar) ≤
      (1 - βf) * a (u 0 - uStar, v 0 - vStar) (u 0 - uStar, v 0 - vStar) := by
  have hsub := altMinStep_suboptimality_le_one_factor
    (D₁ := a (u 1, v 0) - ℓ) (N := quadSeminorm a ha_symm ha_nonneg)
    (Nf := quadSeminormRight a ha_symm ha_nonneg)
    (σ := 1) (Lf := 1) (uStar := uStar) (vStar := vStar)
    (hseq 0) (hasFDerivAt_quadEnergy a ha_symm ℓ (u 1, v 0))
    hβf0 (quadSeminorm_dom_right a ha_symm ha_nonneg hdom_f)
    zero_lt_one zero_lt_one (by simpa using hβf1)
    (quadEnergy_strongConvex a ha_symm ha_nonneg ℓ (u 1, v 0) (uStar, vStar))
    (quadEnergy_smooth_snd a ha_symm ha_nonneg ℓ (u 1, v 0))
  rw [quadEnergy_sub_min_eq_half a ha_symm ℓ hxStar (u 1, v 1),
    quadEnergy_sub_min_eq_half a ha_symm ℓ hxStar (u 0, v 0)] at hsub
  simp only [mul_one, div_one, Prod.mk_sub_mk] at hsub
  linarith

end Quadratic

/-! ### Sharpness counterexample at step 1 -/

section Sharpness

private noncomputable def sharpnessBilin : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ :=
  let B : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ
      (fun p q : ℝ × ℝ ↦ p.1 * q.1 + p.2 * q.2 + (1 / 2 : ℝ) * (p.1 * q.2 + p.2 * q.1))
      (fun _ _ _ ↦ by simp only [Prod.fst_add, Prod.snd_add]; ring)
      (fun _ _ _ ↦ by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)
      (fun _ _ _ ↦ by simp only [Prod.fst_add, Prod.snd_add]; ring)
      (fun _ _ _ ↦ by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)
  B.mkContinuous₂ 3 fun p q ↦ by
    have hp1 : |p.1| ≤ ‖p‖ := norm_fst_le p
    have hp2 : |p.2| ≤ ‖p‖ := norm_snd_le p
    have hq1 : |q.1| ≤ ‖q‖ := norm_fst_le q
    have hq2 : |q.2| ≤ ‖q‖ := norm_snd_le q
    have hp1q1 : |p.1 * q.1| ≤ ‖p‖ * ‖q‖ := by
      rw [abs_mul]; exact mul_le_mul hp1 hq1 (abs_nonneg _) (norm_nonneg _)
    have hp2q2 : |p.2 * q.2| ≤ ‖p‖ * ‖q‖ := by
      rw [abs_mul]; exact mul_le_mul hp2 hq2 (abs_nonneg _) (norm_nonneg _)
    have hp1q2 : |p.1 * q.2| ≤ ‖p‖ * ‖q‖ := by
      rw [abs_mul]; exact mul_le_mul hp1 hq2 (abs_nonneg _) (norm_nonneg _)
    have hp2q1 : |p.2 * q.1| ≤ ‖p‖ * ‖q‖ := by
      rw [abs_mul]; exact mul_le_mul hp2 hq1 (abs_nonneg _) (norm_nonneg _)
    change |p.1 * q.1 + p.2 * q.2 + (1 / 2 : ℝ) * (p.1 * q.2 + p.2 * q.1)| ≤ 3 * ‖p‖ * ‖q‖
    calc
      |p.1 * q.1 + p.2 * q.2 + (1 / 2 : ℝ) * (p.1 * q.2 + p.2 * q.1)|
          ≤ |p.1 * q.1 + p.2 * q.2| + |(1 / 2 : ℝ) * (p.1 * q.2 + p.2 * q.1)| :=
        abs_add_le _ _
      _ ≤ |p.1 * q.1| + |p.2 * q.2| + (1 / 2 : ℝ) * (|p.1 * q.2| + |p.2 * q.1|) := by
        rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        linarith [abs_add_le (p.1 * q.1) (p.2 * q.2), abs_add_le (p.1 * q.2) (p.2 * q.1)]
      _ ≤ 3 * ‖p‖ * ‖q‖ := by linarith

/-- Sharpness counterexample for the first iteration (`k = 0`) of alternating minimization:
on `ℝ × ℝ` with `J (u, v) = (1 / 2) * (u ^ 2 + v ^ 2 + u * v)`, `(0, 0)` is the unique minimizer,
the block-domination, strong convexity, and block smoothness assumptions hold with
`βs = βf = 3 / 4`, `σ = 1`, and `Ls = Lf = 1`, yet starting from `(u₀, v₀) = (-1 / 2, 1)` the
exact alternating minimization step `(u₁, v₁) = (-1 / 2, 1 / 4)` achieves only the one-factor
contraction `1 / 4 = 1 - βf`, strictly larger than the two-factor product
`(1 - βs) * (1 - βf) = 1 / 16`. -/
theorem quadratic_altMin_step_one_sharpness :
    let J : ℝ × ℝ → ℝ := fun p ↦ (1 / 2 : ℝ) * (p.1 ^ 2 + p.2 ^ 2 + p.1 * p.2)
    ∃ (D : ℝ × ℝ → (ℝ × ℝ) →L[ℝ] ℝ)
      (N : Seminorm ℝ (ℝ × ℝ)) (Ns Nf : Seminorm ℝ ℝ),
      (∀ p, J (0, 0) ≤ J p) ∧
      (∀ p, J p = J (0, 0) → p = (0, 0)) ∧
      (∀ x : ℝ × ℝ, HasFDerivAt J (D x) x) ∧
      (∀ x : ℝ × ℝ, (3 / 4 : ℝ) * (Ns x.1) ^ 2 ≤ (N x) ^ 2) ∧
      (∀ x : ℝ × ℝ, (3 / 4 : ℝ) * (Nf x.2) ^ 2 ≤ (N x) ^ 2) ∧
      (∀ x y : ℝ × ℝ, J y ≥ J x + D x (y - x) + ((1 : ℝ) / 2) * (N (y - x)) ^ 2) ∧
      (∀ (x : ℝ × ℝ) (du : ℝ),
        J (x.1 + du, x.2) ≤ J x + D x (du, 0) + ((1 : ℝ) / 2) * (Ns du) ^ 2) ∧
      (∀ (x : ℝ × ℝ) (dv : ℝ),
        J (x.1, x.2 + dv) ≤ J x + D x (0, dv) + ((1 : ℝ) / 2) * (Nf dv) ^ 2) ∧
      IsAltMinStep J (-1 / 2) 1 (-1 / 2) (1 / 4) ∧
      J (-1 / 2, 1 / 4) - J (0, 0) = (1 / 4 : ℝ) * (J (-1 / 2, 1) - J (0, 0)) ∧
      (1 - (3 / 4 : ℝ)) * (1 - (3 / 4 : ℝ)) * (J (-1 / 2, 1) - J (0, 0)) <
        J (-1 / 2, 1 / 4) - J (0, 0) := by
  intro J
  -- Step 1: realize `J` as `quadEnergy sharpnessBilin 0` and verify symmetry and PSD.
  let a := sharpnessBilin
  have ha_apply : ∀ p q : ℝ × ℝ,
      a p q = p.1 * q.1 + p.2 * q.2 + (1 / 2 : ℝ) * (p.1 * q.2 + p.2 * q.1) :=
    fun _ _ ↦ rfl
  have ha_symm : ∀ x y : ℝ × ℝ, a x y = a y x := fun x y ↦ by
    rw [ha_apply, ha_apply]; ring
  have ha_nonneg : ∀ x : ℝ × ℝ, 0 ≤ a x x := fun x ↦ by
    rw [ha_apply]; nlinarith [sq_nonneg (x.1 + x.2 / 2), sq_nonneg x.2]
  have hJ_eq : ∀ p : ℝ × ℝ, J p = quadEnergy a 0 p := fun p ↦ by
    simp only [J, quadEnergy_def, zero_apply, sub_zero, ha_apply]
    ring
  refine ⟨fun x ↦ a x, quadSeminorm a ha_symm ha_nonneg, quadSeminormLeft a ha_symm ha_nonneg,
    quadSeminormRight a ha_symm ha_nonneg, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- Step 2: verify unique global minimality at `(0, 0)`, Fréchet derivative, and block bounds.
  · intro p
    simp only [J]
    nlinarith [sq_nonneg (p.1 + p.2 / 2), sq_nonneg p.2]
  · intro p hp
    simp only [J] at hp
    have hp2 : p.2 = 0 := by nlinarith [sq_nonneg (p.1 + p.2 / 2), sq_nonneg p.2]
    have hp1 : p.1 = 0 := by nlinarith [sq_nonneg (p.1 + p.2 / 2)]
    exact Prod.ext hp1 hp2
  · intro x
    have hf : J = quadEnergy a 0 := funext hJ_eq
    rw [hf]
    simpa using hasFDerivAt_quadEnergy a ha_symm 0 x
  · intro x
    rw [quadSeminormLeft_sq, quadSeminorm_sq, ha_apply, ha_apply]
    nlinarith [sq_nonneg (x.1 / 2 + x.2)]
  · intro x
    rw [quadSeminormRight_sq, quadSeminorm_sq, ha_apply, ha_apply]
    nlinarith [sq_nonneg (x.1 + x.2 / 2)]
  · intro x y
    rw [hJ_eq y, hJ_eq x]
    simpa using quadEnergy_strongConvex a ha_symm ha_nonneg 0 x y
  · intro x du
    rw [hJ_eq (x.1 + du, x.2), hJ_eq x]
    simpa using quadEnergy_smooth_fst a ha_symm ha_nonneg 0 x du
  · intro x dv
    rw [hJ_eq (x.1, x.2 + dv), hJ_eq x]
    simpa using quadEnergy_smooth_snd a ha_symm ha_nonneg 0 x dv
  -- Step 3: verify the exact alternating minimization step and strict one-factor sharpness.
  · rw [isAltMinStep_iff]
    constructor
    · intro u
      simp only [J]
      nlinarith [sq_nonneg (u + 1 / 2)]
    · intro v
      simp only [J]
      nlinarith [sq_nonneg (v - 1 / 4)]
  · simp only [J]
    norm_num
  · simp only [J]
    norm_num

end Sharpness

end PaperLib.Optimization
