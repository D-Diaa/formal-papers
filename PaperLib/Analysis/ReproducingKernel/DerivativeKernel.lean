module

public import PaperLib.Analysis.ReproducingKernel.Derivative

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Derivative Kernel Elements and Inductive Setup for Matrix-Valued Kernels

This module defines the canonical derivative kernel elements
$\partial_2^{\mathbf{r}} K(\cdot, x) e_q \in H$ and $D K(\cdot, x) \in H$ for vector-valued
reproducing kernel Hilbert spaces associated with symmetric positive-semidefinite matrix-valued
kernels $K : \mathbb{R}^d \times \mathbb{R}^d \to \mathbb{R}^{Q \times Q}$ having mixed
$\mathcal{C}^{s, s}$ regularity on a subset $X \subseteq \mathbb{R}^d$, proves continuity of RKHS
functions on $X$, establishes the zero-order base case and difference-quotient Cauchy estimates for
derivative kernel vectors, and provides multivariate calculus bridges on open domains.

## Main declarations

* **Derivative kernel elements (`RKHS`)**:
  `derivKerVec`, `derivKerVec_def`, `VectorDiffOp.kerElem`, `VectorDiffOp.kerElem_def`,
  `derivKerVec_zero`, `continuous_coe_of_isMatrixKernelRepresentation`, `eqOn_of_eqOn_interior`.
-/

@[expose] public section

open Filter Set Topology
open scoped Matrix ContDiff InnerProductSpace

namespace RKHS

noncomputable section

/-! ### 1. Derivative Kernel Elements -/

section KerElemDefs

/-- Canonical derivative kernel vector `\partial_2^r K(\cdot, x) e_q \in H`: the unique element
`v : H` satisfying `(v x') p = mixedPartialDerivWithin X 0 r (fun a b ↦ K a b p q) x'.1 x` for all
`x' : X` and `p : Fin Q` whenever such an element exists, and `0` otherwise. -/
def derivKerVec {d Q : ℕ} (X : Set (EuclideanSpace ℝ (Fin d)))
    (K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin Q) (Fin Q) ℝ)
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [RKHS ℝ H X (EuclideanSpace ℝ (Fin Q))]
    (r : Fin d → ℕ) (q : Fin Q) (x : EuclideanSpace ℝ (Fin d)) : H := by
  classical
  exact if h : ∃ v : H, ∀ (x' : X) (p : Fin Q),
    (v x') p = mixedPartialDerivWithin X 0 r (fun a b ↦ K a b p q) x'.1 x
  then Classical.choose h else 0

/-- Definitional unfolding of `derivKerVec`. -/
theorem derivKerVec_def {d Q : ℕ} (X : Set (EuclideanSpace ℝ (Fin d)))
    (K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin Q) (Fin Q) ℝ)
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [RKHS ℝ H X (EuclideanSpace ℝ (Fin Q))]
    (r : Fin d → ℕ) (q : Fin Q) (x : EuclideanSpace ℝ (Fin d)) :
    derivKerVec X K H r q x =
      @dite H (∃ v : H, ∀ (x' : X) (p : Fin Q),
        (v x') p = mixedPartialDerivWithin X 0 r (fun a b ↦ K a b p q) x'.1 x)
        (Classical.propDecidable _) (fun h ↦ Classical.choose h) (fun _ ↦ 0) :=
  rfl

/-- Kernel representative `D K(\cdot, x) \in H` of a vector differential operator
`D : VectorDiffOp d Q s` at `x : EuclideanSpace ℝ (Fin d)`. -/
def VectorDiffOp.kerElem {d Q s : ℕ} (D : VectorDiffOp d Q s)
    (X : Set (EuclideanSpace ℝ (Fin d)))
    (K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin Q) (Fin Q) ℝ)
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [RKHS ℝ H X (EuclideanSpace ℝ (Fin Q))]
    (x : EuclideanSpace ℝ (Fin d)) : H :=
  ∑ q : Fin Q, D.beta q •
    (D.ops q).coeff.sum fun r c ↦ c • derivKerVec X K H r.1 q x

/-- Definitional unfolding of `VectorDiffOp.kerElem`. -/
theorem VectorDiffOp.kerElem_def {d Q s : ℕ} (D : VectorDiffOp d Q s)
    (X : Set (EuclideanSpace ℝ (Fin d)))
    (K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin Q) (Fin Q) ℝ)
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [RKHS ℝ H X (EuclideanSpace ℝ (Fin Q))]
    (x : EuclideanSpace ℝ (Fin d)) :
    D.kerElem X K H x =
      ∑ q : Fin Q, D.beta q •
        (D.ops q).coeff.sum fun r c ↦ c • derivKerVec X K H r.1 q x :=
  rfl

/-- Extensionality for `RKHS` elements with `EuclideanSpace ℝ (Fin Q)` values via coordinates. -/
lemma rkhs_eq_of_coord_eq {d Q : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [RKHS ℝ H X (EuclideanSpace ℝ (Fin Q))] {u v : H}
    (h : ∀ (x' : X) (p : Fin Q), (u x') p = (v x') p) : u = v := by
  refine RKHS.ext fun x' ↦ ?_
  ext p
  exact h x' p

/-- Characterization identifying `derivKerVec` with any `v : H` having the target evaluations. -/
lemma derivKerVec_eq_of_spec {d Q : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))}
    {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin Q) (Fin Q) ℝ}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [RKHS ℝ H X (EuclideanSpace ℝ (Fin Q))]
    {r : Fin d → ℕ} {q : Fin Q} {x : EuclideanSpace ℝ (Fin d)} {v : H}
    (hv : ∀ (x' : X) (p : Fin Q),
      (v x') p = mixedPartialDerivWithin X 0 r (fun a b ↦ K a b p q) x'.1 x) :
    derivKerVec X K H r q x = v := by
  classical
  have hex : ∃ w : H, ∀ (x' : X) (p : Fin Q),
      (w x') p = mixedPartialDerivWithin X 0 r (fun a b ↦ K a b p q) x'.1 x := ⟨v, hv⟩
  have hdef : derivKerVec X K H r q x = Classical.choose hex := by
    rw [derivKerVec_def]
    split_ifs
    rfl
  rw [hdef]
  exact rkhs_eq_of_coord_eq fun x' p ↦ (Classical.choose_spec hex x' p).trans (hv x' p).symm

end KerElemDefs

/-! ### 2. Multivariate Calculus and Mean Value Theorem Helpers -/

section CalculusHelpers

/-- Standard coordinate projection `v ↦ v p` on `EuclideanSpace ℝ (Fin d)`. -/
def coordProj (d : ℕ) (p : Fin d) : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
  PiLp.proj 2 (fun _ : Fin d ↦ ℝ) p

/-- Evaluation formula for `coordProj`. -/
lemma coordProj_apply (d : ℕ) (p : Fin d) (v : EuclideanSpace ℝ (Fin d)) :
    coordProj d p v = v p :=
  rfl

/-- Iterated within-set partial derivatives on `interior X` coincide on `interior X` with those
taken within `X`. -/
lemma multiPartialDerivWithin_interior_eq_of_mem_interior {d : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin d))} (r : Fin d → ℕ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) :
    EqOn (multiPartialDerivWithin (interior X) r g)
      (multiPartialDerivWithin X r g) (interior X) := by
  have hU_open : IsOpen (interior X) := isOpen_interior
  rw [multiPartialDerivWithin_def, multiPartialDerivWithin_def]
  have hiter : ∀ (p : Fin d) (k : ℕ) {u v : EuclideanSpace ℝ (Fin d) → ℝ},
      EqOn u v (interior X) →
      EqOn ((partialDerivWithin (interior X) p)^[k] u)
        ((partialDerivWithin X p)^[k] v) (interior X) := by
    intro p k u v huv
    induction k generalizing u v with
    | zero => exact huv
    | succ k ih =>
      intro x hx
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      have hev : (partialDerivWithin (interior X) p)^[k] u =ᶠ[𝓝 x]
          (partialDerivWithin X p)^[k] v :=
        eventuallyEq_of_mem (hU_open.mem_nhds hx) (ih huv)
      have hx_int : x ∈ interior (interior X) := by rwa [isOpen_interior.interior_eq]
      rw [partialDerivWithin_of_mem_interior (X := interior X) p
          ((partialDerivWithin (interior X) p)^[k] u) hx_int,
        partialDerivWithin_of_mem_interior (X := X) p
          ((partialDerivWithin X p)^[k] v) hx,
        hev.fderiv_eq]
  have hfold : ∀ (l : List (Fin d)),
      EqOn (l.foldr (fun p h ↦ (partialDerivWithin (interior X) p)^[r p] h) g)
        (l.foldr (fun p h ↦ (partialDerivWithin X p)^[r p] h) g) (interior X) := by
    intro l
    induction l with
    | nil => intro _ _; rfl
    | cons p ps ih => exact hiter p (r p) ih
  exact hfold (List.finRange d)

/-- Directional derivative along `t ↦ x + t • v` at an interior point expressed via
`fderivWithin ℝ g X`. -/
lemma hasDerivAt_line_of_fderivWithin {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {X : Set (EuclideanSpace ℝ (Fin d))} {g : EuclideanSpace ℝ (Fin d) → F}
    {x v : EuclideanSpace ℝ (Fin d)} {t₀ : ℝ}
    (hx : x + t₀ • v ∈ interior X) (hdiff : DifferentiableAt ℝ g (x + t₀ • v)) :
    HasDerivAt (fun t : ℝ ↦ g (x + t • v))
      (fderivWithin ℝ g X (x + t₀ • v) v) t₀ := by
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • v) v t₀ := by
    simpa using ((hasDerivAt_id t₀).smul_const v).const_add x
  have hcomp := hdiff.hasFDerivAt.comp_hasDerivAt t₀ hline
  rw [fderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hx)]
  exact hcomp

private lemma norm_partialSum_le {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) (k : ℕ) (hk : k < d)
    (t : ℝ) (ht : |t| ≤ |v ⟨k, hk⟩|) :
    ‖(∑ p ∈ Finset.univ.filter (fun p : Fin d ↦ p.val < k),
        v p • EuclideanSpace.single p (1 : ℝ)) +
      t • EuclideanSpace.single (⟨k, hk⟩ : Fin d) (1 : ℝ)‖ ≤ ‖v‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
  simp only [Real.norm_eq_abs, sq_abs]
  change ((∑ p ∈ Finset.univ.filter (fun p : Fin d ↦ p.val < k),
      v p • EuclideanSpace.single p (1 : ℝ)) +
    t • EuclideanSpace.single (⟨k, hk⟩ : Fin d) (1 : ℝ)).ofLp i ^ 2 ≤ v.ofLp i ^ 2
  rw [WithLp.ofLp_add, WithLp.ofLp_sum]
  simp only [Pi.add_apply, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
    EuclideanSpace.single, PiLp.ofLp_single, smul_eq_mul, Pi.single_apply,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hik : i.val < k
  · have hne : i ≠ (⟨k, hk⟩ : Fin d) := fun h ↦ by rw [h] at hik; exact Nat.lt_irrefl k hik
    simp [hik, hne]
  · by_cases hiq : i = (⟨k, hk⟩ : Fin d)
    · subst hiq
      simp only [hik, ↓reduceIte, zero_add]
      exact sq_le_sq.mpr (by simpa [abs_abs] using ht)
    · rw [ite_eq_right (fun h ↦ absurd h hik), ite_eq_right (fun h ↦ absurd h hiq),
        zero_add, zero_pow (by decide : 2 ≠ 0)]
      exact sq_nonneg _

private lemma partialSum_eq_self {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    (∑ p ∈ Finset.univ.filter (fun p : Fin d ↦ p.val < d),
      v p • EuclideanSpace.single p (1 : ℝ)) = v := by
  have huniv : Finset.univ.filter (fun p : Fin d ↦ p.val < d) = Finset.univ := by
    ext p
    simp
  rw [huniv]
  exact (eq_sum_single_euclideanSpace v).symm

/-- Mean value theorem step on a symmetric interval `[-|c|, |c|]`. -/
lemma scalar_mvt_step {φ φ' : ℝ → ℝ} {c : ℝ}
    (hderiv : ∀ t₀ : ℝ, |t₀| ≤ |c| → HasDerivAt φ (φ' t₀) t₀) :
    ∃ t : ℝ, |t| ≤ |c| ∧ φ c - φ 0 = c * φ' t := by
  rcases lt_trichotomy c 0 with hc_neg | rfl | hc_pos
  · have hcont : ContinuousOn φ (Icc c 0) :=
      fun t ht ↦ (hderiv t (by
        rw [abs_of_nonpos ht.2, abs_of_neg hc_neg]
        linarith [ht.1])).continuousAt.continuousWithinAt
    have hdiff : ∀ t ∈ Ioo c 0, HasDerivAt φ (φ' t) t :=
      fun t ht ↦ hderiv t (by
        rw [abs_of_neg ht.2, abs_of_neg hc_neg]
        linarith [ht.1])
    obtain ⟨t, ht_mem, ht_eq⟩ := exists_hasDerivAt_eq_slope φ φ' hc_neg hcont hdiff
    refine ⟨t, ?_, ?_⟩
    · rw [abs_of_neg ht_mem.2, abs_of_neg hc_neg]
      linarith [ht_mem.1]
    · rw [zero_sub] at ht_eq
      have hmul := congrArg (fun x : ℝ ↦ x * (-c)) ht_eq
      have hne : -c ≠ 0 := by linarith
      rw [div_mul_cancel₀ _ hne] at hmul
      linarith
  · exact ⟨0, by simp, by simp⟩
  · have hcont : ContinuousOn φ (Icc 0 c) :=
      fun t ht ↦ (hderiv t (by
        rw [abs_of_nonneg ht.1, abs_of_pos hc_pos]
        exact ht.2)).continuousAt.continuousWithinAt
    have hdiff : ∀ t ∈ Ioo 0 c, HasDerivAt φ (φ' t) t :=
      fun t ht ↦ hderiv t (by
        rw [abs_of_nonneg ht.1.le, abs_of_pos hc_pos]
        exact ht.2.le)
    obtain ⟨t, ht_mem, ht_eq⟩ := exists_hasDerivAt_eq_slope φ φ' hc_pos hcont hdiff
    refine ⟨t, ?_, ?_⟩
    · rw [abs_of_pos ht_mem.1, abs_of_pos hc_pos]
      exact ht_mem.2.le
    · rw [sub_zero] at ht_eq
      have hmul := congrArg (fun x : ℝ ↦ x * c) ht_eq
      rw [div_mul_cancel₀ _ hc_pos.ne'] at hmul
      linarith

private lemma coord_mvt_step {d : ℕ} {U : Set (EuclideanSpace ℝ (Fin d))}
    {g : EuclideanSpace ℝ (Fin d) → ℝ} {G : Fin d → EuclideanSpace ℝ (Fin d) → ℝ}
    (hpart : ∀ p : Fin d, ∀ z ∈ U,
      HasDerivAt (fun t : ℝ ↦ g (z + t • EuclideanSpace.single p 1)) (G p z) 0)
    {z : EuclideanSpace ℝ (Fin d)} (p : Fin d) (c : ℝ)
    (hseg : ∀ t : ℝ, |t| ≤ |c| → z + t • EuclideanSpace.single p 1 ∈ U) :
    ∃ t : ℝ, |t| ≤ |c| ∧
      g (z + c • EuclideanSpace.single p 1) - g z =
        c * G p (z + t • EuclideanSpace.single p 1) := by
  have hderiv_on : ∀ t₀ : ℝ, |t₀| ≤ |c| →
      HasDerivAt (fun t : ℝ ↦ g (z + t • EuclideanSpace.single p 1))
        (G p (z + t₀ • EuclideanSpace.single p 1)) t₀ := by
    intro t₀ ht₀
    have h0 : HasDerivAt (fun s : ℝ ↦ g ((z + t₀ • EuclideanSpace.single p 1) +
        s • EuclideanSpace.single p 1))
        (G p (z + t₀ • EuclideanSpace.single p 1)) (t₀ - t₀) := by
      convert hpart p (z + t₀ • EuclideanSpace.single p 1) (hseg t₀ ht₀) using 2
      exact sub_self t₀
    have hshift : HasDerivAt (fun t : ℝ ↦ t - t₀) 1 t₀ := by
      simpa using (hasDerivAt_id t₀).sub_const t₀
    have hcomp := HasDerivAt.comp (h := fun t : ℝ ↦ t - t₀) t₀ h0 hshift
    change HasDerivAt (fun t : ℝ ↦ g ((z + t₀ • EuclideanSpace.single p 1) +
        (t - t₀) • EuclideanSpace.single p 1))
      (G p (z + t₀ • EuclideanSpace.single p 1) * 1) t₀ at hcomp
    have heq : (fun t : ℝ ↦ g ((z + t₀ • EuclideanSpace.single p 1) +
        (t - t₀) • EuclideanSpace.single p 1)) =
        (fun t : ℝ ↦ g (z + t • EuclideanSpace.single p 1)) := by
      ext t
      congr 1
      module
    rw [heq, mul_one] at hcomp
    exact hcomp
  simpa using scalar_mvt_step hderiv_on

/-- Continuous coordinate partial derivatives on an open set `U` imply Fréchet
differentiability on `U`. -/
lemma hasFDerivAt_of_continuousOn_partialDeriv {d : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} {G : Fin d → EuclideanSpace ℝ (Fin d) → ℝ}
    (hpart : ∀ p : Fin d, ∀ x ∈ U,
      HasDerivAt (fun t : ℝ ↦ g (x + t • EuclideanSpace.single p 1)) (G p x) 0)
    (hcont : ∀ p : Fin d, ContinuousOn (G p) U)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ U) :
    HasFDerivAt g (∑ p : Fin d, (coordProj d p).smulRight (G p x)) x := by
  by_cases hd0 : d = 0
  · subst hd0
    rw [hasFDerivAt_iff_tendsto, Metric.tendsto_nhds]
    intro ε hε
    refine Filter.Eventually.of_forall fun y ↦ ?_
    have hyx : y = x := Subsingleton.elim y x
    subst hyx
    simpa using hε
  have hd_pos : 0 < d := Nat.pos_of_ne_zero hd0
  rw [hasFDerivAt_iff_tendsto, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨ρ₀, hρ₀_pos, hball₀⟩ := Metric.isOpen_iff.mp hU x hx
  have hex_δ : ∀ p : Fin d, ∃ δ > 0, ∀ y ∈ U, dist y x < δ → |G p y - G p x| < ε / (d + 1) := by
    intro p
    obtain ⟨δ, hδ_pos, hδ⟩ :=
      Metric.continuousOn_iff.mp (hcont p) x hx (ε / (d + 1)) (by positivity)
    exact ⟨δ, hδ_pos, fun y hy hdist ↦ by simpa [Real.dist_eq] using hδ y hy hdist⟩
  choose δ hδ_pos hδ_bound using hex_δ
  let δmin : ℝ := Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hd_pos⟩⟩) δ
  have hδmin_pos : 0 < δmin :=
    (Finset.lt_inf'_iff _).mpr fun p _ ↦ hδ_pos p
  let r : ℝ := min ρ₀ δmin
  have hr_pos : 0 < r := lt_min hρ₀_pos hδmin_pos
  rw [Metric.eventually_nhds_iff]
  refine ⟨r, hr_pos, fun y hy ↦ ?_⟩
  let v : EuclideanSpace ℝ (Fin d) := y - x
  have hv_lt_r : ‖v‖ < r := by simpa [v, dist_eq_norm] using hy
  have hv_lt_ρ₀ : ‖v‖ < ρ₀ := lt_of_lt_of_le hv_lt_r (min_le_left _ _)
  have hv_lt_δmin : ‖v‖ < δmin := lt_of_lt_of_le hv_lt_r (min_le_right _ _)
  let S : ℕ → EuclideanSpace ℝ (Fin d) := fun k ↦
    x + ∑ p ∈ Finset.univ.filter (fun p : Fin d ↦ p.val < k),
      v p • EuclideanSpace.single p (1 : ℝ)
  have hS0 : S 0 = x := by simp [S]
  have hSd : S d = y := by
    simp only [S, partialSum_eq_self, v, add_sub_cancel]
  have hstep : ∀ k (hk : k < d), ∃ t : ℝ,
      |t| ≤ |v ⟨k, hk⟩| ∧
      S k + t • EuclideanSpace.single ⟨k, hk⟩ (1 : ℝ) ∈ U ∧
      dist (S k + t • EuclideanSpace.single ⟨k, hk⟩ (1 : ℝ)) x ≤ ‖v‖ ∧
      g (S (k + 1)) - g (S k) =
        v ⟨k, hk⟩ * G ⟨k, hk⟩ (S k + t • EuclideanSpace.single ⟨k, hk⟩ (1 : ℝ)) := by
    intro k hk
    let p : Fin d := ⟨k, hk⟩
    have hseg : ∀ t : ℝ, |t| ≤ |v p| →
        S k + t • EuclideanSpace.single p 1 ∈ U ∧
        dist (S k + t • EuclideanSpace.single p 1) x ≤ ‖v‖ := by
      intro t ht
      have hnorm := norm_partialSum_le v k hk t ht
      have hdist : dist (S k + t • EuclideanSpace.single p 1) x ≤ ‖v‖ := by
        have hdiff : (S k + t • EuclideanSpace.single p 1) - x =
            (∑ q ∈ Finset.univ.filter (fun q : Fin d ↦ q.val < k),
              v q • EuclideanSpace.single q (1 : ℝ)) +
            t • EuclideanSpace.single p (1 : ℝ) := by
          dsimp [S]
          abel
        rw [dist_eq_norm, hdiff]
        exact hnorm
      exact ⟨hball₀ (Metric.mem_ball.mpr (lt_of_le_of_lt hdist hv_lt_ρ₀)), hdist⟩
    obtain ⟨t, ht, hmvt⟩ := coord_mvt_step hpart p (v p) fun t ht ↦ (hseg t ht).1
    have hS_succ : S (k + 1) = S k + v p • EuclideanSpace.single p 1 := by
      dsimp [S]
      have hfilt : Finset.univ.filter (fun q : Fin d ↦ q.val < k + 1) =
          insert p (Finset.univ.filter (fun q : Fin d ↦ q.val < k)) := by
        ext q
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, p]
        omega
      have hp_not : p ∉ Finset.univ.filter (fun q : Fin d ↦ q.val < k) := by
        simp [p]
      rw [hfilt, Finset.sum_insert hp_not, add_comm (v p • _), add_assoc]
    rw [hS_succ]
    exact ⟨t, ht, (hseg t ht).1, (hseg t ht).2, hmvt⟩
  choose t ht_abs ht_mem ht_dist ht_eq using fun (k : Fin d) ↦ hstep k.val k.isLt
  have htel : g y - g x = ∑ k : Fin d,
      v k * G k (S k.val + t k • EuclideanSpace.single k 1) := by
    rw [← hSd, ← hS0, ← Finset.sum_range_sub (fun k ↦ g (S k)) d,
      ← Fin.sum_univ_eq_sum_range (fun k ↦ g (S (k + 1)) - g (S k)) d]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    exact ht_eq k
  have hL : (∑ p : Fin d, (coordProj d p).smulRight (G p x)) (y - x) =
      ∑ k : Fin d, v k * G k x := by
    simp [v, coordProj_apply]
  rw [Real.dist_eq, sub_zero, abs_mul, abs_inv, abs_norm, Real.norm_eq_abs, abs_abs]
  change ‖v‖⁻¹ * |g y - g x - (∑ p : Fin d, (coordProj d p).smulRight (G p x)) (y - x)| < ε
  rw [htel, hL, ← Finset.sum_sub_distrib]
  have hsum_le : |∑ k : Fin d,
      (v k * G k (S k.val + t k • EuclideanSpace.single k 1) - v k * G k x)| ≤
      (d : ℝ) * (‖v‖ * (ε / (d + 1))) := by
    calc |∑ k : Fin d, (v k * G k (S k.val + t k • EuclideanSpace.single k 1) - v k * G k x)|
        ≤ ∑ k : Fin d, |v k * G k (S k.val + t k • EuclideanSpace.single k 1) - v k * G k x| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k : Fin d, ‖v‖ * (ε / (d + 1)) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          have hvk : |v k| ≤ ‖v‖ := by
            simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v k
          have hδk : dist (S k.val + t k • EuclideanSpace.single k 1) x < δ k :=
            lt_of_le_of_lt (ht_dist k)
              (lt_of_lt_of_le hv_lt_δmin (Finset.inf'_le δ (Finset.mem_univ k)))
          have hGk : |G k (S k.val + t k • EuclideanSpace.single k 1) - G k x| ≤ ε / (d + 1) :=
            (hδ_bound k _ (ht_mem k) hδk).le
          rw [← mul_sub, abs_mul]
          exact mul_le_mul hvk hGk (abs_nonneg _) (norm_nonneg _)
      _ = (d : ℝ) * (‖v‖ * (ε / (d + 1))) := by
          simp [Finset.sum_const, nsmul_eq_mul]
  by_cases hv0 : ‖v‖ = 0
  · rw [hv0]
    simpa using hε
  · have hv_pos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv0)
    have hmul_le : ‖v‖⁻¹ * |∑ k : Fin d,
        (v k * G k (S k.val + t k • EuclideanSpace.single k 1) - v k * G k x)| ≤
        (d : ℝ) / ((d : ℝ) + 1) * ε := by
      calc ‖v‖⁻¹ * |∑ k : Fin d,
            (v k * G k (S k.val + t k • EuclideanSpace.single k 1) - v k * G k x)|
          ≤ ‖v‖⁻¹ * ((d : ℝ) * (‖v‖ * (ε / (d + 1)))) :=
            mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr (norm_nonneg v))
        _ = (d : ℝ) / ((d : ℝ) + 1) * ε := by
            field_simp [hv_pos.ne']
    have hd_lt : (d : ℝ) / ((d : ℝ) + 1) < 1 := by
      rw [div_lt_one (by positivity)]
      linarith
    linarith [mul_lt_mul_of_pos_right hd_lt hε]

private def openDir {d : ℕ} (p : Fin d) (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  fderiv ℝ g x (EuclideanSpace.single p 1)

private lemma openDir_comm_of_contDiffOn {d : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (p q : Fin d)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : ContDiffOn ℝ 2 g U)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ U) :
    openDir p (openDir q g) x = openDir q (openDir p g) x := by
  have hx_cd := hg.contDiffAt (hU.mem_nhds hx)
  have hd_diff : DifferentiableAt ℝ (fderiv ℝ g) x :=
    (hx_cd.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have h_app : ∀ w, fderiv ℝ (fun y ↦ fderiv ℝ g y w) x =
      (ContinuousLinearMap.apply ℝ ℝ w).comp (fderiv ℝ (fderiv ℝ g) x) :=
    fun w ↦ ((ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp x hd_diff.hasFDerivAt).fderiv
  change fderiv ℝ (fun y ↦ fderiv ℝ g y (EuclideanSpace.single q 1)) x
      (EuclideanSpace.single p 1) =
    fderiv ℝ (fun y ↦ fderiv ℝ g y (EuclideanSpace.single p 1)) x
      (EuclideanSpace.single q 1)
  rw [h_app (EuclideanSpace.single q 1), h_app (EuclideanSpace.single p 1)]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
  exact (hx_cd.isSymmSndFDerivAt (by simp)).eq _ _

private lemma contDiffOn_openDir_iter {d : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (p : Fin d) (m k : ℕ)
    {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : ContDiffOn ℝ (m + k : ℕ) g U) :
    ContDiffOn ℝ m ((openDir p)^[k] g) U := by
  induction k generalizing m g with
  | zero => simpa using hg
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    have hg1 : ContDiffOn ℝ ((m + k) + 1 : ℕ) g U := by
      convert hg using 2
    have hd : ContDiffOn ℝ (m + k : ℕ) (openDir p g) U := by
      have hconst : ContDiffOn ℝ (m + k : ℕ)
          (fun _ : EuclideanSpace ℝ (Fin d) ↦ EuclideanSpace.single p (1 : ℝ)) U :=
        contDiffOn_const
      have hf :=
        (hg1.fderivWithin hU.uniqueDiffOn (m := m + k) (by norm_cast)).clm_apply hconst
      refine hf.congr fun x hx ↦ ?_
      dsimp [openDir]
      rw [fderivWithin_of_mem_nhds (hU.mem_nhds hx)]
    exact ih m hd

private lemma openDir_iter_comm {d : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (p q : Fin d) (k : ℕ)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : ContDiffOn ℝ (1 + k : ℕ) g U) :
    EqOn (openDir p ((openDir q)^[k] g)) ((openDir q)^[k] (openDir p g)) U := by
  induction k generalizing g with
  | zero => intro _ _; rfl
  | succ k ih =>
    intro x hx
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have hcd_k : ContDiffOn ℝ 2 ((openDir q)^[k] g) U :=
      contDiffOn_openDir_iter hU q 2 k (by convert hg using 2; omega)
    have hev : openDir p ((openDir q)^[k] g) =ᶠ[𝓝 x] (openDir q)^[k] (openDir p g) :=
      eventuallyEq_of_mem (hU.mem_nhds hx) (ih (hg.of_le (by norm_cast; omega)))
    calc openDir p (openDir q ((openDir q)^[k] g)) x
        = openDir q (openDir p ((openDir q)^[k] g)) x :=
          openDir_comm_of_contDiffOn hU p q hcd_k hx
      _ = openDir q ((openDir q)^[k] (openDir p g)) x := by
          dsimp [openDir]; rw [hev.fderiv_eq]

private lemma partialDerivWithin_eq_openDir_eventually {d : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (p : Fin d) (k : ℕ)
    {u v : EuclideanSpace ℝ (Fin d) → ℝ} (huv : EqOn u v U) :
    EqOn ((partialDerivWithin U p)^[k] u) ((openDir p)^[k] v) U := by
  induction k generalizing u v with
  | zero => exact huv
  | succ k ih =>
    intro x hx
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have hev : (partialDerivWithin U p)^[k] u =ᶠ[𝓝 x] (openDir p)^[k] v :=
      eventuallyEq_of_mem (hU.mem_nhds hx) (ih huv)
    dsimp [partialDerivWithin, openDir]
    rw [fderivWithin_of_mem_nhds (hU.mem_nhds hx), hev.fderiv_eq]

private lemma multiPartialDerivWithin_eq_openDir_fold {d : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (r : Fin d → ℕ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) :
    EqOn (multiPartialDerivWithin U r g)
      ((List.finRange d).foldr (fun q h ↦ (openDir q)^[r q] h) g) U := by
  rw [multiPartialDerivWithin_def]
  have hfold : ∀ (l : List (Fin d)),
      EqOn (l.foldr (fun q h ↦ (partialDerivWithin U q)^[r q] h) g)
        (l.foldr (fun q h ↦ (openDir q)^[r q] h) g) U := by
    intro l
    induction l with
    | nil => intro _ _; rfl
    | cons q qs ih => exact partialDerivWithin_eq_openDir_eventually hU q (r q) ih
  exact hfold (List.finRange d)

/-- Commutativity of a first-order within-set coordinate partial derivative with an iterated
multi-index partial derivative on an open set `U`. -/
lemma partialDerivWithin_multiPartialDerivWithin_comm_open {d : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (p : Fin d) (r : Fin d → ℕ)
    {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : ContDiffOn ℝ (1 + ∑ i : Fin d, r i : ℕ) g U)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ U) :
    partialDerivWithin U p (multiPartialDerivWithin U r g) x =
      multiPartialDerivWithin U (r + Pi.single p 1 : Fin d → ℕ) g x := by
  have hstep : ∀ (l' : List (Fin d)) (m : ℕ) {f : EuclideanSpace ℝ (Fin d) → ℝ},
      ContDiffOn ℝ (m + (l'.map r).sum : ℕ) f U →
      ContDiffOn ℝ m (l'.foldr (fun i u ↦ (openDir i)^[r i] u) f) U := by
    intro l'
    induction l' with
    | nil => intro m f hf; simpa using hf
    | cons a as ihas =>
      intro m f hf
      simp only [List.foldr_cons, List.map_cons, List.sum_cons] at hf ⊢
      exact contDiffOn_openDir_iter hU a m (r a)
        (ihas (m + r a) (by convert hf using 2; omega))
  have hfold_comm : ∀ (l : List (Fin d)) (hnodup : l.Nodup) (hmem_p : p ∈ l)
      {h : EuclideanSpace ℝ (Fin d) → ℝ},
      ContDiffOn ℝ (1 + (l.map r).sum : ℕ) h U →
      EqOn (openDir p (l.foldr (fun q f ↦ (openDir q)^[r q] f) h))
        (l.foldr (fun q f ↦ (openDir q)^[(r + Pi.single p 1 : Fin d → ℕ) q] f) h) U := by
    intro l
    induction l with
    | nil => intro _ hmem_p; simp at hmem_p
    | cons q qs ih =>
      intro hnodup hmem_p h hh z hz
      rw [List.nodup_cons] at hnodup
      simp only [List.foldr_cons, List.map_cons, List.sum_cons] at hh ⊢
      have hcd_qs : ContDiffOn ℝ (1 + r q : ℕ)
          (qs.foldr (fun i f ↦ (openDir i)^[r i] f) h) U :=
        hstep qs (1 + r q) (by convert hh using 2; omega)
      by_cases hqp : q = p
      · subst hqp
        have hmem_ne : ∀ i ∈ qs, (r + Pi.single q 1 : Fin d → ℕ) i = r i := by
          intro i hi
          have hiq : i ≠ q := fun h_eq ↦ hnodup.1 (h_eq ▸ hi)
          simp [Pi.add_apply, hiq]
        have hfold_congr : ∀ {l' : List (Fin d)}
            (f₁ f₂ : Fin d → (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ)),
            (∀ i ∈ l', f₁ i = f₂ i) → l'.foldr f₁ h = l'.foldr f₂ h := by
          intro l'
          induction l' with
          | nil => intro _ _ _; rfl
          | cons a as ihas =>
            intro f₁ f₂ hfeq
            simp only [List.foldr_cons]
            rw [hfeq a (List.mem_cons_self ..),
              ihas f₁ f₂ fun i hi ↦ hfeq i (List.mem_cons_of_mem a hi)]
        have hqs_eq : qs.foldr (fun i f ↦ (openDir i)^[r i] f) h =
            qs.foldr (fun i f ↦ (openDir i)^[(r + Pi.single q 1 : Fin d → ℕ) i] f) h :=
          hfold_congr _ _ fun i hi ↦ by rw [hmem_ne i hi]
        have hrq : (r + Pi.single q 1 : Fin d → ℕ) q = r q + 1 := by simp
        rw [hqs_eq, ← Function.iterate_succ_apply' (openDir q) (r q), hrq]
      · have hmem_qs : p ∈ qs := (List.mem_cons.mp hmem_p).resolve_left (Ne.symm hqp)
        have hcomm_q := openDir_iter_comm hU p q (r q) hcd_qs hz
        have hfold_q :
            (openDir q)^[r q] (openDir p (qs.foldr (fun i f ↦ (openDir i)^[r i] f) h)) z =
            (openDir q)^[(r + Pi.single p 1 : Fin d → ℕ) q]
              (qs.foldr (fun i f ↦ (openDir i)^[(r + Pi.single p 1 : Fin d → ℕ) i] f) h) z := by
          have hrq : (r + Pi.single p 1 : Fin d → ℕ) q = r q := by
            simp [Pi.add_apply, hqp]
          rw [hrq]
          have hh_qs : ContDiffOn ℝ (1 + (qs.map r).sum : ℕ) h U :=
            hh.of_le (by norm_cast; omega)
          clear hcomm_q
          induction (r q) generalizing z with
          | zero =>
            simpa only [Function.iterate_zero_apply, Pi.add_apply] using
              ih hnodup.2 hmem_qs hh_qs hz
          | succ m ihm =>
            rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
            have hev_m :
                (openDir q)^[m] (openDir p (qs.foldr (fun i f ↦ (openDir i)^[r i] f) h)) =ᶠ[𝓝 z]
                (openDir q)^[m]
                  (qs.foldr (fun i f ↦ (openDir i)^[(r + Pi.single p 1 : Fin d → ℕ) i] f) h) :=
              eventuallyEq_of_mem (hU.mem_nhds hz) ihm
            dsimp [openDir]
            rw [hev_m.fderiv_eq]
            rfl
        exact hcomm_q.trans hfold_q
  have hev_left : multiPartialDerivWithin U r g =ᶠ[𝓝 x]
      ((List.finRange d).foldr (fun q h ↦ (openDir q)^[r q] h) g) :=
    eventuallyEq_of_mem (hU.mem_nhds hx) (multiPartialDerivWithin_eq_openDir_fold hU r g)
  have hsum_len : ((List.finRange d).map r).sum = ∑ i : Fin d, r i := by
    rw [← List.sum_toFinset r (List.nodup_finRange d)]
    congr 1
    ext i
    simp
  have hg' : ContDiffOn ℝ (1 + ((List.finRange d).map r).sum : ℕ) g U := by
    rwa [hsum_len]
  calc partialDerivWithin U p (multiPartialDerivWithin U r g) x
      = openDir p (multiPartialDerivWithin U r g) x := by
        dsimp [partialDerivWithin, openDir]
        rw [fderivWithin_of_mem_nhds (hU.mem_nhds hx)]
    _ = openDir p ((List.finRange d).foldr (fun q h ↦ (openDir q)^[r q] h) g) x := by
        dsimp [openDir]; rw [hev_left.fderiv_eq]
    _ = (List.finRange d).foldr (fun q h ↦ (openDir q)^[(r + Pi.single p 1 : Fin d → ℕ) q] h) g x :=
        hfold_comm (List.finRange d) (List.nodup_finRange d) (List.mem_finRange p) hg' hx
    _ = multiPartialDerivWithin U (r + Pi.single p 1 : Fin d → ℕ) g x :=
        (multiPartialDerivWithin_eq_openDir_fold hU (r + Pi.single p 1 : Fin d → ℕ) g hx).symm

/-- Multi-index associated with a list of coordinate directions. -/
def multiIndexOfList {d : ℕ} (l : List (Fin d)) : Fin d → ℕ :=
  l.foldr (fun p r ↦ r + Pi.single p 1) 0

/-- Sum of entries of `multiIndexOfList l` equals `l.length`. -/
lemma sum_multiIndexOfList {d : ℕ} (l : List (Fin d)) :
    (∑ p : Fin d, multiIndexOfList l p) = l.length := by
  induction l with
  | nil => simp [multiIndexOfList]
  | cons p ps ih =>
    simp only [multiIndexOfList, List.foldr_cons, Pi.add_apply, Finset.sum_add_distrib,
      Finset.sum_pi_single', Finset.mem_univ, ↓reduceIte, List.length_cons] at ih ⊢
    omega

/-- If every iterated coordinate partial derivative of length `≤ n` is `C^1` on an open set `U`,
then `g` is `C^(n + 1)` on `U`. -/
lemma contDiffOn_of_iter_partialDerivWithin_open {d : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (n : ℕ)
    {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hpart : ∀ l : List (Fin d), l.length ≤ n →
      ContDiffOn ℝ 1 (l.foldr (partialDerivWithin U) g) U) :
    ContDiffOn ℝ (n + 1 : ℕ) g U := by
  induction n generalizing g with
  | zero => exact hpart [] (by simp)
  | succ n ih =>
    have hg1 : ContDiffOn ℝ 1 g U := hpart [] (by simp)
    have hfp : ∀ p : Fin d, ContDiffOn ℝ (n + 1 : ℕ) (partialDerivWithin U p g) U := by
      intro p
      refine ih fun l hl ↦ ?_
      have hlen : (l ++ [p]).length ≤ n + 1 := by simp; omega
      simpa [List.foldr_append] using hpart (l ++ [p]) hlen
    rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_fderivWithin hU.uniqueDiffOn]
    refine ⟨hg1.differentiableOn one_ne_zero, fun hω ↦ absurd hω (by simp), ?_⟩
    have hfderiv : EqOn (fderivWithin ℝ g U)
        (fun x ↦ ∑ p : Fin d, (coordProj d p).smulRight (partialDerivWithin U p g x)) U := by
      intro x hx
      rw [fderivWithin_of_mem_nhds (hU.mem_nhds hx)]
      have hfd := hasFDerivAt_of_continuousOn_partialDeriv hU
        (fun p z hz ↦ by
          have hdiff : DifferentiableAt ℝ g z :=
            (hg1.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hz)
          have hl := hasDerivAt_line_of_fderivWithin (X := U) (t₀ := 0)
            (by simpa [hU.interior_eq] using hz) (by simpa using hdiff)
            (v := EuclideanSpace.single p 1)
          simpa [partialDerivWithin_def] using hl)
        (fun p ↦ (hfp p).continuousOn) hx
      exact hfd.fderiv
    refine ContDiffOn.congr ?_ hfderiv
    exact ContDiffOn.sum fun p _ ↦
      ((ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin d)) ℝ
        (coordProj d p)).contDiff.comp_contDiffOn (hfp p))

/-- Agreement of an iterated coordinate partial derivative with `multiPartialDerivWithin` along
`multiIndexOfList l` on an open set `U`. -/
lemma iter_partialDerivWithin_eq_multi_open {d : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) {k : ℕ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : ContDiffOn ℝ k g U)
    (l : List (Fin d)) (hl : l.length ≤ k) :
    EqOn (l.foldr (partialDerivWithin U) g)
      (multiPartialDerivWithin U (multiIndexOfList l) g) U := by
  induction l generalizing k with
  | nil =>
    intro x _
    simp [multiIndexOfList, multiPartialDerivWithin_def]
  | cons p ps ih =>
    simp only [List.length_cons] at hl
    have hps_eq : EqOn (ps.foldr (partialDerivWithin U) g)
        (multiPartialDerivWithin U (multiIndexOfList ps) g) U :=
      ih (k := ps.length) (hg.of_le (by norm_cast; omega)) le_rfl
    intro x hx
    simp only [List.foldr_cons, multiIndexOfList]
    have hev : ps.foldr (partialDerivWithin U) g =ᶠ[𝓝 x]
        multiPartialDerivWithin U (multiIndexOfList ps) g :=
      eventuallyEq_of_mem (hU.mem_nhds hx) hps_eq
    have hx_int : x ∈ interior U := by rwa [hU.interior_eq]
    rw [partialDerivWithin_of_mem_interior (X := U) p _ hx_int, hev.fderiv_eq,
      ← partialDerivWithin_of_mem_interior (X := U) p _ hx_int]
    have hcd_m : ContDiffOn ℝ (1 + ∑ i : Fin d, multiIndexOfList ps i : ℕ) g U := by
      refine hg.of_le ?_
      norm_cast
      rw [sum_multiIndexOfList]
      omega
    have hcomm := partialDerivWithin_multiPartialDerivWithin_comm_open hU p
      (multiIndexOfList ps) hcd_m hx
    change partialDerivWithin U p (multiPartialDerivWithin U (multiIndexOfList ps) g) x =
      multiPartialDerivWithin U (multiIndexOfList ps + Pi.single p 1) g x
    exact hcomm

end CalculusHelpers

/-! ### 3. Difference Quotients, Base Case, and Continuity of RKHS Functions -/

section BaseAndCauchy

/-- Difference quotient `h⁻¹ • (∂_2^r K(·, x + h e_p) e_q - ∂_2^r K(·, x) e_q)` in `H`. -/
def dqVec {d Q : ℕ} (X : Set (EuclideanSpace ℝ (Fin d)))
    (K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin Q) (Fin Q) ℝ)
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [RKHS ℝ H X (EuclideanSpace ℝ (Fin Q))]
    (r : Fin d → ℕ) (q : Fin Q) (p : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) (h : ℝ) : H :=
  h⁻¹ • (derivKerVec X K H r q (x + h • EuclideanSpace.single p 1) -
    derivKerVec X K H r q x)

/-- Definitional unfolding of `dqVec`. -/
theorem dqVec_def {d Q : ℕ} (X : Set (EuclideanSpace ℝ (Fin d)))
    (K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin Q) (Fin Q) ℝ)
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [RKHS ℝ H X (EuclideanSpace ℝ (Fin Q))]
    (r : Fin d → ℕ) (q : Fin Q) (p : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) (h : ℝ) :
    dqVec X K H r q p x h =
      h⁻¹ • (derivKerVec X K H r q (x + h • EuclideanSpace.single p 1) -
        derivKerVec X K H r q x) :=
  rfl

private lemma norm_single_euclideanSpace {d : ℕ} (p : Fin d) :
    ‖EuclideanSpace.single p (1 : ℝ)‖ = 1 := by
  simp

private lemma dqVec_inner_eq_mixed {d Q s : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin d))}
    {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin Q) (Fin Q) ℝ}
    (hK : IsMixedContDiffOn s K X)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [RKHS ℝ H X (EuclideanSpace ℝ (Fin Q))]
    {r : Fin d → ℕ} (p : Fin d) (hr' : ∑ k : Fin d, (r + Pi.single p 1 : Fin d → ℕ) k ≤ s)
    (hInner : ∀ (q₁ q₂ : Fin Q) (x' x : EuclideanSpace ℝ (Fin d)), x' ∈ X → x ∈ X →
      ⟪derivKerVec X K H r q₁ x', derivKerVec X K H r q₂ x⟫_ℝ =
        mixedPartialDerivWithin X r r (fun a b ↦ K a b q₁ q₂) x' x)
    (q : Fin Q) {x₁ x₂ : EuclideanSpace ℝ (Fin d)} {ρ₁ ρ₂ : ℝ}
    (hball₁ : Metric.ball x₁ ρ₁ ⊆ interior X) (hball₂ : Metric.ball x₂ ρ₂ ⊆ interior X)
    {h₁ h₂ : ℝ} (hh₁_lt : |h₁| < ρ₁) (hh₁_ne : h₁ ≠ 0)
    (hh₂_lt : |h₂| < ρ₂) (hh₂_ne : h₂ ≠ 0) :
    ∃ t₁ u₂ : ℝ, |t₁| ≤ |h₁| ∧ |u₂| ≤ |h₂| ∧
      ⟪dqVec X K H r q p x₁ h₁, dqVec X K H r q p x₂ h₂⟫_ℝ =
        mixedPartialDerivWithin X (r + Pi.single p 1) (r + Pi.single p 1)
          (fun a b ↦ K a b q q) (x₁ + t₁ • EuclideanSpace.single p 1)
          (x₂ + u₂ • EuclideanSpace.single p 1) := by
  let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single p 1
  have hr : ∑ k : Fin d, r k ≤ s := by
    simp only [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single',
      Finset.mem_univ, ↓reduceIte] at hr'
    omega
  have hr_succ : ∑ k : Fin d, r k + 1 ≤ s := by
    simp only [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single',
      Finset.mem_univ, ↓reduceIte] at hr'
    exact hr'
  have hseg₁ : ∀ t : ℝ, |t| ≤ |h₁| → x₁ + t • e ∈ interior X := fun t ht ↦ by
    apply hball₁
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      norm_single_euclideanSpace, mul_one]
    exact lt_of_le_of_lt ht hh₁_lt
  have hseg₂ : ∀ u : ℝ, |u| ≤ |h₂| → x₂ + u • e ∈ interior X := fun u hu ↦ by
    apply hball₂
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      norm_single_euclideanSpace, mul_one]
    exact lt_of_le_of_lt hu hh₂_lt
  set G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun a b ↦ mixedPartialDerivWithin X r r (fun u v ↦ K u v q q) a b
  set H₁ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun a b ↦ mixedPartialDerivWithin X (r + Pi.single p 1) r (fun u v ↦ K u v q q) a b
  let φ : ℝ → ℝ := fun t ↦ G (x₁ + t • e) (x₂ + h₂ • e) - G (x₁ + t • e) x₂
  let φ' : ℝ → ℝ := fun t ↦ H₁ (x₁ + t • e) (x₂ + h₂ • e) - H₁ (x₁ + t • e) x₂
  have hφ_deriv : ∀ t₀ : ℝ, |t₀| ≤ |h₁| → HasDerivAt φ (φ' t₀) t₀ := by
    intro t₀ ht₀
    have hline : ∀ y ∈ interior X,
        HasDerivAt (fun t : ℝ ↦ G (x₁ + t • e) y) (H₁ (x₁ + t₀ • e) y) t₀ := by
      intro y hy
      have hcd : ContDiffOn ℝ 1 (fun z ↦ G z y) X :=
        (hK.contDiffOn_fst r r hr hr y (interior_subset hy) q q).of_le (by norm_cast; omega)
      have hz₀ := hseg₁ t₀ ht₀
      have hdiff : DifferentiableAt ℝ (fun z ↦ G z y) (x₁ + t₀ • e) :=
        (hcd.differentiableOn one_ne_zero).differentiableAt (mem_interior_iff_mem_nhds.mp hz₀)
      have hd := hasDerivAt_line_of_fderivWithin hz₀ hdiff (v := e)
      rw [← partialDerivWithin_def, hK.comm_interior_fst r r p hr_succ hr _ hz₀ y hy q q] at hd
      exact hd
    exact (hline (x₂ + h₂ • e) (hseg₂ h₂ le_rfl)).sub (hline x₂ (by simpa using hseg₂ 0 (by simp)))
  obtain ⟨t₁, ht₁, hφ_mvt⟩ := scalar_mvt_step hφ_deriv
  let ψ : ℝ → ℝ := fun u ↦ H₁ (x₁ + t₁ • e) (x₂ + u • e)
  let ψ' : ℝ → ℝ := fun u ↦
    mixedPartialDerivWithin X (r + Pi.single p 1) (r + Pi.single p 1)
      (fun a b ↦ K a b q q) (x₁ + t₁ • e) (x₂ + u • e)
  have hψ_deriv : ∀ u₀ : ℝ, |u₀| ≤ |h₂| → HasDerivAt ψ (ψ' u₀) u₀ := by
    intro u₀ hu₀
    have hz₁ := hseg₁ t₁ ht₁
    have hcd : ContDiffOn ℝ 1 (fun w ↦ H₁ (x₁ + t₁ • e) w) X :=
      (hK.contDiffOn_snd (r + Pi.single p 1) r hr' hr _ (interior_subset hz₁) q q).of_le
        (by norm_cast; omega)
    have hw₀ := hseg₂ u₀ hu₀
    have hdiff : DifferentiableAt ℝ (fun w ↦ H₁ (x₁ + t₁ • e) w) (x₂ + u₀ • e) :=
      (hcd.differentiableOn one_ne_zero).differentiableAt (mem_interior_iff_mem_nhds.mp hw₀)
    have hd := hasDerivAt_line_of_fderivWithin hw₀ hdiff (v := e)
    rw [← partialDerivWithin_def,
      hK.comm_interior_snd (r + Pi.single p 1) r p hr' hr_succ _ hz₁ _ hw₀ q q] at hd
    exact hd
  obtain ⟨u₂, hu₂, hψ_mvt⟩ := scalar_mvt_step hψ_deriv
  refine ⟨t₁, u₂, ht₁, hu₂, ?_⟩
  have hinner_dq : ⟪dqVec X K H r q p x₁ h₁, dqVec X K H r q p x₂ h₂⟫_ℝ =
      h₁⁻¹ * (h₂⁻¹ * (φ h₁ - φ 0)) := by
    dsimp [dqVec, φ, G, e]
    rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real, inner_sub_left, inner_sub_right,
      inner_sub_right,
      hInner q q (x₁ + h₁ • EuclideanSpace.single p 1) (x₂ + h₂ • EuclideanSpace.single p 1)
        (interior_subset (hseg₁ h₁ le_rfl)) (interior_subset (hseg₂ h₂ le_rfl)),
      hInner q q x₁ (x₂ + h₂ • EuclideanSpace.single p 1)
        (by simpa using interior_subset (hseg₁ 0 (by simp))) (interior_subset (hseg₂ h₂ le_rfl)),
      hInner q q (x₁ + h₁ • EuclideanSpace.single p 1) x₂
        (interior_subset (hseg₁ h₁ le_rfl)) (by simpa using interior_subset (hseg₂ 0 (by simp))),
      hInner q q x₁ x₂
        (by simpa using interior_subset (hseg₁ 0 (by simp)))
        (by simpa using interior_subset (hseg₂ 0 (by simp)))]
    simp only [zero_smul, add_zero]
  rw [hinner_dq, hφ_mvt]
  have hψ_diff : φ' t₁ = h₂ * ψ' u₂ := by
    simpa [φ', ψ, ψ'] using hψ_mvt
  rw [hψ_diff]
  dsimp [ψ', e]
  field_simp [hh₁_ne, hh₂_ne]

/-- Uniform Cauchy estimate for derivative difference quotients `dqVec` near `x₀ ∈ X`. -/
lemma dqVec_cauchy_near {d Q s : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin d))}
    {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin Q) (Fin Q) ℝ}
    (hK : IsMixedContDiffOn s K X)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [RKHS ℝ H X (EuclideanSpace ℝ (Fin Q))]
    {r : Fin d → ℕ} (p : Fin d) (hr' : ∑ k : Fin d, (r + Pi.single p 1 : Fin d → ℕ) k ≤ s)
    (hInner : ∀ (q₁ q₂ : Fin Q) (x' x : EuclideanSpace ℝ (Fin d)), x' ∈ X → x ∈ X →
      ⟪derivKerVec X K H r q₁ x', derivKerVec X K H r q₂ x⟫_ℝ =
        mixedPartialDerivWithin X r r (fun a b ↦ K a b q₁ q₂) x' x)
    (q : Fin Q) {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ X) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ {x₁ x₂ : EuclideanSpace ℝ (Fin d)} {ρ₁ ρ₂ h₁ h₂ : ℝ},
      Metric.ball x₁ ρ₁ ⊆ interior X → Metric.ball x₂ ρ₂ ⊆ interior X →
      dist x₁ x₀ < δ / 2 → dist x₂ x₀ < δ / 2 →
      |h₁| < min ρ₁ (δ / 2) → h₁ ≠ 0 →
      |h₂| < min ρ₂ (δ / 2) → h₂ ≠ 0 →
      ‖dqVec X K H r q p x₁ h₁ - dqVec X K H r q p x₂ h₂‖ < ε := by
  let r' : Fin d → ℕ := r + Pi.single p 1
  set M : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ :=
    Function.uncurry (mixedPartialDerivWithin X r' r' (fun a b ↦ K a b q q))
  have hM_cont : ContinuousOn M (X ×ˢ X) := hK.continuousOn_mixed r' r' hr' hr' q q
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.continuousOn_iff.mp hM_cont (x₀, x₀) (Set.mk_mem_prod hx₀ hx₀)
      (ε ^ 2 / 4) (by positivity)
  refine ⟨δ, hδ_pos, fun {x₁ x₂ ρ₁ ρ₂ h₁ h₂} hb₁ hb₂ hx₁ hx₂ hh₁ hh₁_ne hh₂ hh₂_ne ↦ ?_⟩
  have hh₁_ρ : |h₁| < ρ₁ := lt_of_lt_of_le hh₁ (min_le_left _ _)
  have hh₂_ρ : |h₂| < ρ₂ := lt_of_lt_of_le hh₂ (min_le_left _ _)
  have hh₁_δ : |h₁| < δ / 2 := lt_of_lt_of_le hh₁ (min_le_right _ _)
  have hh₂_δ : |h₂| < δ / 2 := lt_of_lt_of_le hh₂ (min_le_right _ _)
  obtain ⟨a₁, b₁, ha₁, hb₁', h11⟩ :=
    dqVec_inner_eq_mixed hK p hr' hInner q hb₁ hb₁ hh₁_ρ hh₁_ne hh₁_ρ hh₁_ne
  obtain ⟨a₂, b₂, ha₂, hb₂', h22⟩ :=
    dqVec_inner_eq_mixed hK p hr' hInner q hb₂ hb₂ hh₂_ρ hh₂_ne hh₂_ρ hh₂_ne
  obtain ⟨c₁₂, d₁₂, hc₁₂, hd₁₂, h12⟩ :=
    dqVec_inner_eq_mixed hK p hr' hInner q hb₁ hb₂ hh₁_ρ hh₁_ne hh₂_ρ hh₂_ne
  have hmem₁ : ∀ t : ℝ, |t| ≤ |h₁| → x₁ + t • EuclideanSpace.single p 1 ∈ X ∧
      dist (x₁ + t • EuclideanSpace.single p 1) x₀ < δ := fun t ht ↦ by
    have hball : x₁ + t • EuclideanSpace.single p 1 ∈ interior X := by
      apply hb₁
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        norm_single_euclideanSpace, mul_one]
      exact lt_of_le_of_lt ht hh₁_ρ
    refine ⟨interior_subset hball, ?_⟩
    calc dist (x₁ + t • EuclideanSpace.single p 1) x₀
        ≤ dist (x₁ + t • EuclideanSpace.single p 1) x₁ + dist x₁ x₀ := dist_triangle _ _ _
      _ < δ / 2 + δ / 2 := by
          rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
            norm_single_euclideanSpace, mul_one]
          exact add_lt_add (lt_of_le_of_lt ht hh₁_δ) hx₁
      _ = δ := add_halves δ
  have hmem₂ : ∀ u : ℝ, |u| ≤ |h₂| → x₂ + u • EuclideanSpace.single p 1 ∈ X ∧
      dist (x₂ + u • EuclideanSpace.single p 1) x₀ < δ := fun u hu ↦ by
    have hball : x₂ + u • EuclideanSpace.single p 1 ∈ interior X := by
      apply hb₂
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        norm_single_euclideanSpace, mul_one]
      exact lt_of_le_of_lt hu hh₂_ρ
    refine ⟨interior_subset hball, ?_⟩
    calc dist (x₂ + u • EuclideanSpace.single p 1) x₀
        ≤ dist (x₂ + u • EuclideanSpace.single p 1) x₂ + dist x₂ x₀ := dist_triangle _ _ _
      _ < δ / 2 + δ / 2 := by
          rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
            norm_single_euclideanSpace, mul_one]
          exact add_lt_add (lt_of_le_of_lt hu hh₂_δ) hx₂
      _ = δ := add_halves δ
  have hM_close : ∀ {u v : EuclideanSpace ℝ (Fin d)},
      u ∈ X → dist u x₀ < δ → v ∈ X → dist v x₀ < δ →
      |M (u, v) - M (x₀, x₀)| < ε ^ 2 / 4 := by
    intro u v hu hdu hv hdv
    have hdist_prod : dist (u, v) (x₀, x₀) < δ := by
      rw [Prod.dist_eq]
      exact max_lt hdu hdv
    simpa [Real.dist_eq] using hδ (u, v) (Set.mk_mem_prod hu hv) hdist_prod
  have h_a₁b₁ := hM_close (hmem₁ a₁ ha₁).1 (hmem₁ a₁ ha₁).2 (hmem₁ b₁ hb₁').1 (hmem₁ b₁ hb₁').2
  have h_a₂b₂ := hM_close (hmem₂ a₂ ha₂).1 (hmem₂ a₂ ha₂).2 (hmem₂ b₂ hb₂').1 (hmem₂ b₂ hb₂').2
  have h_c₁₂d₁₂ :=
    hM_close (hmem₁ c₁₂ hc₁₂).1 (hmem₁ c₁₂ hc₁₂).2 (hmem₂ d₁₂ hd₁₂).1 (hmem₂ d₁₂ hd₁₂).2
  have hnorm_sq : ‖dqVec X K H r q p x₁ h₁ - dqVec X K H r q p x₂ h₂‖ ^ 2 < ε ^ 2 := by
    rw [norm_sub_sq_real, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      h11, h22, h12]
    dsimp [M] at h_a₁b₁ h_a₂b₂ h_c₁₂d₁₂
    rw [abs_sub_lt_iff] at h_a₁b₁ h_a₂b₂ h_c₁₂d₁₂
    linarith [h_a₁b₁.1, h_a₂b₂.1, h_c₁₂d₁₂.2]
  nlinarith [norm_nonneg (dqVec X K H r q p x₁ h₁ - dqVec X K H r q p x₂ h₂)]

/-- If two continuous real-valued functions on `X` agree on `interior X` and
`X ⊆ closure (interior X)`, then they agree on all of `X`. -/
theorem eqOn_of_eqOn_interior {d : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))}
    (hX : X ⊆ closure (interior X)) {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContinuousOn f X) (hg : ContinuousOn g X)
    (heq : EqOn f g (interior X)) : EqOn f g X := by
  intro z hz
  by_contra hne
  have hε : 0 < |f z - g z| / 2 := half_pos (abs_sub_pos.mpr hne)
  obtain ⟨δ₁, hδ₁, h₁⟩ := Metric.continuousOn_iff.mp hf z hz _ hε
  obtain ⟨δ₂, hδ₂, h₂⟩ := Metric.continuousOn_iff.mp hg z hz _ hε
  obtain ⟨y, hy_int, hy_dist⟩ :=
    Metric.mem_closure_iff.mp (hX hz) (min δ₁ δ₂) (lt_min hδ₁ hδ₂)
  rw [dist_comm] at hy_dist
  have hfy : |f y - f z| < |f z - g z| / 2 := by
    simpa [Real.dist_eq] using
      h₁ y (interior_subset hy_int) (lt_of_lt_of_le hy_dist (min_le_left _ _))
  have hgy : |g y - g z| < |f z - g z| / 2 := by
    simpa [Real.dist_eq] using
      h₂ y (interior_subset hy_int) (lt_of_lt_of_le hy_dist (min_le_right _ _))
  have hfg : f y = g y := heq hy_int
  have htri : |f z - g z| ≤ |f y - f z| + |g y - g z| := by
    calc |f z - g z| = |(f z - f y) + (g y - g z)| := by rw [hfg]; ring_nf
      _ ≤ |f z - f y| + |g y - g z| := abs_add_le _ _
      _ = |f y - f z| + |g y - g z| := by rw [abs_sub_comm]
  linarith

/-- Every element `f : H` of an RKHS representing a mixed `C^(s,s)` matrix kernel `K` is
continuous on `X`. -/
theorem continuous_coe_of_isMatrixKernelRepresentation {d Q s : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin d))}
    {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin Q) (Fin Q) ℝ}
    (hK : IsMixedContDiffOn s K X)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H X (EuclideanSpace ℝ (Fin Q))]
    (hRep : IsMatrixKernelRepresentation X K H) (f : H) :
    Continuous (⇑f : X → EuclideanSpace ℝ (Fin Q)) := by
  classical
  refine RKHS.continuous_of_continuous_kernel ?_ f
  rw [Metric.continuous_iff]
  rintro ⟨x₀, y₀⟩ ε hε
  let M : ℝ := (Q : ℝ) * (Q : ℝ) + 1
  have hM_pos : 0 < M := by positivity
  have hex : ∀ pq : Fin Q × Fin Q, ∃ δ > 0, ∀ x y : X,
      dist (x, y) (x₀, y₀) < δ → |K x.1 y.1 pq.1 pq.2 - K x₀.1 y₀.1 pq.1 pq.2| < ε / M := by
    rintro ⟨p, q⟩
    have hc := hK.continuousOn_mixed 0 0 (by simp) (by simp) p q
    obtain ⟨δ, hδ_pos, hδ⟩ :=
      Metric.continuousOn_iff.mp hc (x₀.1, y₀.1) (Set.mk_mem_prod x₀.2 y₀.2)
        (ε / M) (by positivity)
    refine ⟨δ, hδ_pos, fun x y hdist ↦ ?_⟩
    simpa [Real.dist_eq, mixedPartialDerivWithin_def] using
      hδ (x.1, y.1) (Set.mk_mem_prod x.2 y.2) hdist
  choose δ hδ_pos hδ_bound using hex
  let δmin : ℝ := if hQ : Nonempty (Fin Q × Fin Q) then
    Finset.univ.inf' (Finset.univ_nonempty_iff.mpr hQ) δ else 1
  have hδmin_pos : 0 < δmin := by
    dsimp [δmin]
    split_ifs with hQ
    · exact (Finset.lt_inf'_iff _).mpr fun pq _ ↦ hδ_pos pq
    · exact zero_lt_one
  refine ⟨δmin, hδmin_pos, ?_⟩
  rintro ⟨x, y⟩ hdist
  rw [dist_eq_norm]
  have hop : ‖RKHS.kernel H x y - RKHS.kernel H x₀ y₀‖ ≤
      ((Q : ℝ) * (Q : ℝ)) * (ε / M) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_
    have hnorm_sum : ‖(RKHS.kernel H x y - RKHS.kernel H x₀ y₀) u‖ ≤
        ∑ p : Fin Q, |((RKHS.kernel H x y - RKHS.kernel H x₀ y₀) u) p| := by
      set w : EuclideanSpace ℝ (Fin Q) := (RKHS.kernel H x y - RKHS.kernel H x₀ y₀) u
      calc ‖w‖ = ‖∑ p : Fin Q, w p • EuclideanSpace.single p (1 : ℝ)‖ := by
            rw [← eq_sum_single_euclideanSpace w]
        _ ≤ ∑ p : Fin Q, ‖w p • EuclideanSpace.single p (1 : ℝ)‖ := norm_sum_le _ _
        _ = ∑ p : Fin Q, |w p| := by
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            rw [norm_smul, Real.norm_eq_abs, norm_single_euclideanSpace, mul_one]
    have hcoord : ∀ p : Fin Q,
        ((RKHS.kernel H x y - RKHS.kernel H x₀ y₀) u) p =
          ∑ q : Fin Q, u q * (K x.1 y.1 p q - K x₀.1 y₀.1 p q) := by
      intro p
      have hu : u = ∑ q : Fin Q, u q • EuclideanSpace.single q (1 : ℝ) :=
        eq_sum_single_euclideanSpace u
      rw [← EuclideanSpace.inner_basisFun_real (Fin Q) _ p, EuclideanSpace.basisFun_apply]
      conv_lhs => rw [hu]
      simp only [sub_apply, inner_sub_left, map_sum, map_smul,
        sum_inner, inner_smul_left, RCLike.conj_to_real, hRep x y p, hRep x₀ y₀ p]
    calc ‖(RKHS.kernel H x y - RKHS.kernel H x₀ y₀) u‖
        ≤ ∑ p : Fin Q, |∑ q : Fin Q, u q * (K x.1 y.1 p q - K x₀.1 y₀.1 p q)| := by
          simpa only [hcoord] using hnorm_sum
      _ ≤ ∑ p : Fin Q, ∑ q : Fin Q, |u q| * |K x.1 y.1 p q - K x₀.1 y₀.1 p q| := by
          refine Finset.sum_le_sum fun p _ ↦ ?_
          simpa only [abs_mul] using
            Finset.abs_sum_le_sum_abs (fun q : Fin Q ↦ u q * (K x.1 y.1 p q - K x₀.1 y₀.1 p q))
              Finset.univ
      _ ≤ ∑ _p : Fin Q, ∑ _q : Fin Q, ‖u‖ * (ε / M) := by
          refine Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun q _ ↦ ?_
          have huq : |u q| ≤ ‖u‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le u q
          have hne : Nonempty (Fin Q × Fin Q) := ⟨(p, q)⟩
          have hd_pq : dist (x, y) (x₀, y₀) < δ (p, q) := by
            refine lt_of_lt_of_le hdist ?_
            dsimp [δmin]
            rw [dite_eq_left_of_eq_true (eq_true hne)]
            exact Finset.inf'_le δ (Finset.mem_univ (p, q))
          exact mul_le_mul huq (hδ_bound (p, q) x y hd_pq).le (abs_nonneg _) (norm_nonneg _)
      _ = ((Q : ℝ) * (Q : ℝ)) * (ε / M) * ‖u‖ := by
          simp [Finset.sum_const, nsmul_eq_mul]
          ring
  have hlt : ((Q : ℝ) * (Q : ℝ)) * (ε / M) < ε := by
    have h1 : (Q : ℝ) * (Q : ℝ) < M := by dsimp [M]; linarith
    calc ((Q : ℝ) * (Q : ℝ)) * (ε / M)
        < M * (ε / M) := mul_lt_mul_of_pos_right h1 (by positivity)
      _ = ε := mul_div_cancel₀ ε hM_pos.ne'
  exact lt_of_le_of_lt hop hlt

/-- Zeroth-order derivative kernel vector coincides with `RKHS.kerFun`. -/
@[simp]
theorem derivKerVec_zero {d Q : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin d))}
    {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin Q) (Fin Q) ℝ}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H X (EuclideanSpace ℝ (Fin Q))]
    (hRep : IsMatrixKernelRepresentation X K H)
    (q : Fin Q) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ X) :
    derivKerVec X K H 0 q x = RKHS.kerFun H ⟨x, hx⟩ (EuclideanSpace.single q 1) := by
  refine derivKerVec_eq_of_spec fun x' p ↦ ?_
  simpa [mixedPartialDerivWithin_def] using hRep.kerFun_apply_single x' ⟨x, hx⟩ p q

end BaseAndCauchy

end

end RKHS
