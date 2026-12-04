/-
Copyright (c) 2026 The PaperLib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib Authors
-/
module

public import PaperLib.Analysis.NonlinearKineticDecoupling.GuoDuhamel
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Time Differentiation of the Inhomogeneous Duhamel Operator

Proves `hasDerivAt_phasePartialDeriv_guoS` and `hasDerivWithinAt_phasePartialDeriv_guoDuhamel`,
establishing that spatial-velocity multi-derivatives of `guoDuhamel d γ b F t` satisfy the
differentiated inhomogeneous transport-damping equation along `[0, T]`.
-/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal ContDiff RealInnerProductSpace Topology BigOperators

namespace MeasureTheory

section InhomogeneousDuhamelDeriv

variable {d : ℕ}

private lemma dir_deriv_comm_of_contDiff2_gen {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g : E → ℝ} (hg : ContDiff ℝ (2 : ℕ) g)
    (p w₁ w₂ : E) :
    fderiv ℝ (fun q ↦ fderiv ℝ g q w₁) p w₂ =
      fderiv ℝ (fun q ↦ fderiv ℝ g q w₂) p w₁ := by
  have hd1 : DifferentiableAt ℝ (fderiv ℝ g) p :=
    (hg.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero |>.differentiableAt
  have h1 : fderiv ℝ (fun q ↦ fderiv ℝ g q w₁) p w₂ =
      fderiv ℝ (fderiv ℝ g) p w₂ w₁ := by
    rw [fderiv_clm_apply hd1 (differentiableAt_const w₁)]
    simp
  have h2 : fderiv ℝ (fun q ↦ fderiv ℝ g q w₂) p w₁ =
      fderiv ℝ (fderiv ℝ g) p w₁ w₂ := by
    rw [fderiv_clm_apply hd1 (differentiableAt_const w₂)]
    simp
  rw [h1, h2]
  exact ((ContDiffAt.isSymmSndFDerivAt (hg.contDiffAt (x := p)) (by norm_num)).eq w₂ w₁)

private def IsJointSmooth (d : ℕ)
    (G : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∀ x₀ : UnitAddTorus (Fin d), ContDiff ℝ ∞
    (fun q : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
      G q.1 (x₀ + toUnitAddTorus q.2.1) q.2.2)

private lemma IsJointSmooth.slice
    {G : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsJointSmooth d G) (τ : ℝ) : IsPhaseSmooth d ∞ (G τ) := fun x₀ ↦
  (hG x₀).comp (contDiff_const.prodMk contDiff_id)

private lemma IsJointSmooth.hasDerivAt_time
    {G : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsJointSmooth d G) (τ₀ : ℝ) (x : UnitAddTorus (Fin d))
    (v : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun τ ↦ G τ x v)
      (fderiv ℝ (fun q : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
        G q.1 (x + toUnitAddTorus q.2.1) q.2.2) (τ₀, (0, v)) (1, 0)) τ₀ := by
  have hl : HasDerivAt (fun τ : ℝ ↦ (τ, ((0 : EuclideanSpace ℝ (Fin d)), v)))
      (1, 0) τ₀ :=
    (hasDerivAt_id τ₀).prodMk (hasDerivAt_const τ₀ (0, v))
  have hdiff : Differentiable ℝ
      (fun q : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
        G q.1 (x + toUnitAddTorus q.2.1) q.2.2) :=
    (hG x).differentiable (by simp)
  have hcomp := (hdiff (τ₀, (0, v))).hasFDerivAt.comp_hasDerivAt τ₀ hl
  refine hcomp.congr_of_eventuallyEq (.of_forall fun τ ↦ ?_)
  simp [toUnitAddTorus_zero]

private lemma IsJointSmooth.dt
    {G : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsJointSmooth d G) :
    IsJointSmooth d (fun τ x v ↦ deriv (fun r ↦ G r x v) τ) := fun x₀ ↦ by
  let Φ : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) → ℝ :=
    fun q ↦ G q.1 (x₀ + toUnitAddTorus q.2.1) q.2.2
  have hΦ : ContDiff ℝ ∞ Φ := hG x₀
  have hfd : ContDiff ℝ ∞ (fun q ↦ fderiv ℝ Φ q (1, 0)) :=
    (hΦ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have heq : (fun q ↦ fderiv ℝ Φ q (1, 0)) = fun q ↦
      deriv (fun r ↦ G r (x₀ + toUnitAddTorus q.2.1) q.2.2) q.1 := by
    ext q
    have hl : HasDerivAt (fun r : ℝ ↦ (r, q.2)) (1, 0) q.1 :=
      (hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2)
    have hcomp := ((hΦ.differentiable (by simp) (q.1, q.2)).hasFDerivAt).comp_hasDerivAt q.1 hl
    exact hcomp.deriv.symm
  rwa [← heq]

private lemma IsJointSmooth.torusDeriv_joint
    {G : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsJointSmooth d G) (i : Fin d) :
    IsJointSmooth d (fun τ ↦ torusDeriv i (G τ)) := fun x₀ ↦ by
  let Φ : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) → ℝ :=
    fun q ↦ G q.1 (x₀ + toUnitAddTorus q.2.1) q.2.2
  have hΦ : ContDiff ℝ ∞ Φ := hG x₀
  have hfd : ContDiff ℝ ∞
      (fun q ↦ fderiv ℝ Φ q (0, (EuclideanSpace.single i (1 : ℝ), 0))) :=
    (hΦ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have heq : (fun q ↦ fderiv ℝ Φ q (0, (EuclideanSpace.single i (1 : ℝ), 0))) = fun q ↦
      torusDeriv i (G q.1) (x₀ + toUnitAddTorus q.2.1) q.2.2 := by
    ext q
    have hl : HasDerivAt (fun s : ℝ ↦
        (q.1, (q.2.1 + s • EuclideanSpace.single i (1 : ℝ), q.2.2)))
        ((0 : ℝ), (EuclideanSpace.single i (1 : ℝ), (0 : EuclideanSpace ℝ (Fin d)))) 0 := by
      have h1 : HasDerivAt (fun s : ℝ ↦ q.2.1 + s • EuclideanSpace.single i (1 : ℝ))
          (EuclideanSpace.single i (1 : ℝ)) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
          (EuclideanSpace.single i (1 : ℝ))).const_add q.2.1
      exact (hasDerivAt_const (0 : ℝ) q.1).prodMk (h1.prodMk (hasDerivAt_const (0 : ℝ) q.2.2))
    have h0 : q = (q.1, (q.2.1 + (0 : ℝ) • EuclideanSpace.single i 1, q.2.2)) := by simp
    have hcomp := ((hΦ.differentiable (by simp) q).hasFDerivAt.congr_of_eventuallyEq
      (.of_forall fun _ ↦ rfl))
    rw [h0] at hcomp
    have hc := hcomp.comp_hasDerivAt 0 hl
    have hev : (fun s : ℝ ↦ G q.1 (x₀ + toUnitAddTorus q.2.1 +
        toUnitAddTorus (s • EuclideanSpace.single i 1)) q.2.2) =
        Φ ∘ fun s : ℝ ↦ (q.1, (q.2.1 + s • EuclideanSpace.single i (1 : ℝ), q.2.2)) := by
      ext s; dsimp [Φ]; rw [toUnitAddTorus_add, add_assoc]
    rw [torusDeriv_def, hev, hc.deriv, ← h0]
  rwa [← heq]

private lemma IsJointSmooth.velDeriv_joint
    {G : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsJointSmooth d G) (j : Fin d) :
    IsJointSmooth d (fun τ ↦ velDeriv j (G τ)) := fun x₀ ↦ by
  let Φ : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) → ℝ :=
    fun q ↦ G q.1 (x₀ + toUnitAddTorus q.2.1) q.2.2
  have hΦ : ContDiff ℝ ∞ Φ := hG x₀
  have hfd : ContDiff ℝ ∞
      (fun q ↦ fderiv ℝ Φ q (0, (0, EuclideanSpace.single j (1 : ℝ)))) :=
    (hΦ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have heq : (fun q ↦ fderiv ℝ Φ q (0, (0, EuclideanSpace.single j (1 : ℝ)))) = fun q ↦
      velDeriv j (G q.1) (x₀ + toUnitAddTorus q.2.1) q.2.2 := by
    ext q
    have hl : HasDerivAt (fun s : ℝ ↦
        (q.1, (q.2.1, q.2.2 + s • EuclideanSpace.single j (1 : ℝ))))
        ((0 : ℝ), ((0 : EuclideanSpace ℝ (Fin d)), EuclideanSpace.single j (1 : ℝ))) 0 := by
      have h2 : HasDerivAt (fun s : ℝ ↦ q.2.2 + s • EuclideanSpace.single j (1 : ℝ))
          (EuclideanSpace.single j (1 : ℝ)) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
          (EuclideanSpace.single j (1 : ℝ))).const_add q.2.2
      exact (hasDerivAt_const (0 : ℝ) q.1).prodMk ((hasDerivAt_const (0 : ℝ) q.2.1).prodMk h2)
    have h0 : q = (q.1, (q.2.1, q.2.2 + (0 : ℝ) • EuclideanSpace.single j 1)) := by simp
    have hcomp := (hΦ.differentiable (by simp) q).hasFDerivAt
    rw [h0] at hcomp
    have hc := hcomp.comp_hasDerivAt 0 hl
    have hev : (fun s : ℝ ↦ G q.1 (x₀ + toUnitAddTorus q.2.1)
        (q.2.2 + s • EuclideanSpace.single j 1)) =
        Φ ∘ fun s : ℝ ↦
          (q.1, (q.2.1, q.2.2 + s • EuclideanSpace.single j (1 : ℝ))) := rfl
    rw [velDeriv_def, hev, hc.deriv, ← h0]
  rwa [← heq]

private lemma IsJointSmooth.hasDerivAt_torusDeriv
    {G : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsJointSmooth d G) (i : Fin d) (τ₀ : ℝ)
    (x : UnitAddTorus (Fin d)) (v : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun τ ↦ torusDeriv i (G τ) x v)
      (torusDeriv i (fun y w ↦ deriv (fun r ↦ G r y w) τ₀) x v) τ₀ := by
  let Φ : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) → ℝ :=
    fun q ↦ G q.1 (x + toUnitAddTorus q.2.1) q.2.2
  have hΦ : ContDiff ℝ ∞ Φ := hG x
  let w₁ : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) := (1, 0)
  let w₂ : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
    (0, (EuclideanSpace.single i (1 : ℝ), 0))
  have hcomm := dir_deriv_comm_of_contDiff2_gen (hΦ.of_le (by simp)) (τ₀, (0, v)) w₂ w₁
  have hL : HasDerivAt (fun τ ↦ fderiv ℝ Φ (τ, (0, v)) w₂)
      (fderiv ℝ (fun q ↦ fderiv ℝ Φ q w₂) (τ₀, (0, v)) w₁) τ₀ := by
    have hfd_cd : ContDiff ℝ ∞ (fun q ↦ fderiv ℝ Φ q w₂) :=
      (hΦ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
    have hl : HasDerivAt
        (fun τ : ℝ ↦ (τ, ((0 : EuclideanSpace ℝ (Fin d)), v))) w₁ τ₀ :=
      (hasDerivAt_id τ₀).prodMk (hasDerivAt_const τ₀ (0, v))
    exact ((hfd_cd.differentiable (by simp) (τ₀, (0, v))).hasFDerivAt).comp_hasDerivAt
      τ₀ hl
  have hL_eq :
      (fun τ ↦ fderiv ℝ Φ (τ, (0, v)) w₂) = fun τ ↦ torusDeriv i (G τ) x v := by
    ext τ
    have hl : HasDerivAt
        (fun s : ℝ ↦ (τ, (s • EuclideanSpace.single i (1 : ℝ), v))) w₂ 0 := by
      have h1 : HasDerivAt (fun s : ℝ ↦ s • EuclideanSpace.single i (1 : ℝ))
          (EuclideanSpace.single i (1 : ℝ)) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single i (1 : ℝ))
      exact (hasDerivAt_const (0 : ℝ) τ).prodMk (h1.prodMk (hasDerivAt_const (0 : ℝ) v))
    have h0 : (τ, ((0 : EuclideanSpace ℝ (Fin d)), v)) =
        (τ, ((0 : ℝ) • EuclideanSpace.single i 1, v)) := by simp
    have hcomp := (hΦ.differentiable (by simp) (τ, (0, v))).hasFDerivAt
    rw [h0] at hcomp
    have hc := hcomp.comp_hasDerivAt 0 hl
    have hev : (fun s : ℝ ↦ G τ (x + toUnitAddTorus (s • EuclideanSpace.single i 1)) v) =
        Φ ∘ fun s : ℝ ↦ (τ, (s • EuclideanSpace.single i (1 : ℝ), v)) := by
      ext s; rfl
    rw [torusDeriv_def, hev]
    simpa only [zero_smul] using hc.deriv.symm
  have hR_eq : fderiv ℝ (fun q ↦ fderiv ℝ Φ q w₁) (τ₀, (0, v)) w₂ =
      torusDeriv i (fun y w ↦ deriv (fun r ↦ G r y w) τ₀) x v := by
    have hq_eq : (fun q ↦ fderiv ℝ Φ q w₁) =
        fun q ↦ deriv (fun r ↦ G r (x + toUnitAddTorus q.2.1) q.2.2) q.1 := by
      ext q
      have hl : HasDerivAt (fun r : ℝ ↦ (r, q.2)) w₁ q.1 :=
        (hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2)
      exact ((hΦ.differentiable (by simp) q).hasFDerivAt.comp_hasDerivAt q.1 hl).deriv.symm
    rw [hq_eq]
    have hl : HasDerivAt
        (fun s : ℝ ↦ (τ₀, (s • EuclideanSpace.single i (1 : ℝ), v))) w₂ 0 := by
      have h1 : HasDerivAt (fun s : ℝ ↦ s • EuclideanSpace.single i (1 : ℝ))
          (EuclideanSpace.single i (1 : ℝ)) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single i (1 : ℝ))
      exact (hasDerivAt_const (0 : ℝ) τ₀).prodMk (h1.prodMk (hasDerivAt_const (0 : ℝ) v))
    have hd_dt := (hG.dt x).differentiable (by simp) (τ₀, (0, v))
    have hcomp := hd_dt.hasFDerivAt
    have hcomp' : HasFDerivAt
        (fun q : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
          deriv (fun r ↦ G r (x + toUnitAddTorus q.2.1) q.2.2) q.1)
        (fderiv ℝ (fun q ↦ deriv (fun r ↦ G r (x + toUnitAddTorus q.2.1) q.2.2) q.1)
          (τ₀, (0, v))) (τ₀, ((0 : EuclideanSpace ℝ (Fin d)), v)) := hcomp
    have hcomp'' : HasFDerivAt
        (fun q : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
          deriv (fun r ↦ G r (x + toUnitAddTorus q.2.1) q.2.2) q.1)
        (fderiv ℝ (fun q ↦ deriv (fun r ↦ G r (x + toUnitAddTorus q.2.1) q.2.2) q.1)
          (τ₀, (0, v))) (τ₀, ((0 : ℝ) • EuclideanSpace.single i 1, v)) := by
      simpa only [zero_smul] using hcomp'
    have hev : (fun s : ℝ ↦
          deriv (fun r ↦ G r (x + toUnitAddTorus (s • EuclideanSpace.single i 1)) v) τ₀) =
        (fun q ↦ deriv (fun r ↦ G r (x + toUnitAddTorus q.2.1) q.2.2) q.1) ∘
          fun s : ℝ ↦ (τ₀, (s • EuclideanSpace.single i (1 : ℝ), v)) := by
      ext s; rfl
    rw [torusDeriv_def, hev]
    simpa only [zero_smul] using (hcomp''.comp_hasDerivAt 0 hl).deriv.symm
  rw [hL_eq] at hL
  rwa [hcomm, hR_eq] at hL

private lemma IsJointSmooth.hasDerivAt_velDeriv
    {G : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsJointSmooth d G) (j : Fin d) (τ₀ : ℝ)
    (x : UnitAddTorus (Fin d)) (v : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun τ ↦ velDeriv j (G τ) x v)
      (velDeriv j (fun y w ↦ deriv (fun r ↦ G r y w) τ₀) x v) τ₀ := by
  let Φ : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) → ℝ :=
    fun q ↦ G q.1 (x + toUnitAddTorus q.2.1) q.2.2
  have hΦ : ContDiff ℝ ∞ Φ := hG x
  let w₁ : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) := (1, 0)
  let w₂ : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
    (0, (0, EuclideanSpace.single j (1 : ℝ)))
  have hcomm := dir_deriv_comm_of_contDiff2_gen (hΦ.of_le (by simp)) (τ₀, (0, v)) w₂ w₁
  have hL : HasDerivAt (fun τ ↦ fderiv ℝ Φ (τ, (0, v)) w₂)
      (fderiv ℝ (fun q ↦ fderiv ℝ Φ q w₂) (τ₀, (0, v)) w₁) τ₀ := by
    have hfd_cd : ContDiff ℝ ∞ (fun q ↦ fderiv ℝ Φ q w₂) :=
      (hΦ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
    have hl : HasDerivAt
        (fun τ : ℝ ↦ (τ, ((0 : EuclideanSpace ℝ (Fin d)), v))) w₁ τ₀ :=
      (hasDerivAt_id τ₀).prodMk (hasDerivAt_const τ₀ (0, v))
    exact ((hfd_cd.differentiable (by simp) (τ₀, (0, v))).hasFDerivAt).comp_hasDerivAt
      τ₀ hl
  have hL_eq :
      (fun τ ↦ fderiv ℝ Φ (τ, (0, v)) w₂) = fun τ ↦ velDeriv j (G τ) x v := by
    ext τ
    have hl : HasDerivAt (fun s : ℝ ↦
        (τ, ((0 : EuclideanSpace ℝ (Fin d)), v + s • EuclideanSpace.single j (1 : ℝ))))
        w₂ 0 := by
      have h2 : HasDerivAt (fun s : ℝ ↦ v + s • EuclideanSpace.single j (1 : ℝ))
          (EuclideanSpace.single j (1 : ℝ)) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
          (EuclideanSpace.single j (1 : ℝ))).const_add v
      exact (hasDerivAt_const (0 : ℝ) τ).prodMk
        ((hasDerivAt_const (0 : ℝ) (0 : EuclideanSpace ℝ (Fin d))).prodMk h2)
    have h0 : (τ, ((0 : EuclideanSpace ℝ (Fin d)), v)) =
        (τ, ((0 : EuclideanSpace ℝ (Fin d)), v + (0 : ℝ) • EuclideanSpace.single j 1)) := by
      simp
    have hcomp := (hΦ.differentiable (by simp) (τ, (0, v))).hasFDerivAt
    rw [h0] at hcomp
    have hc := hcomp.comp_hasDerivAt 0 hl
    have hev : (fun s : ℝ ↦ G τ x (v + s • EuclideanSpace.single j 1)) =
        Φ ∘ fun s : ℝ ↦
          (τ, ((0 : EuclideanSpace ℝ (Fin d)),
            v + s • EuclideanSpace.single j (1 : ℝ))) := by
      ext s; dsimp [Φ]; simp [toUnitAddTorus_zero]
    rw [velDeriv_def, hev]
    simpa [toUnitAddTorus_zero] using hc.deriv.symm
  have hR_eq : fderiv ℝ (fun q ↦ fderiv ℝ Φ q w₁) (τ₀, (0, v)) w₂ =
      velDeriv j (fun y w ↦ deriv (fun r ↦ G r y w) τ₀) x v := by
    have hq_eq : (fun q ↦ fderiv ℝ Φ q w₁) =
        fun q ↦ deriv (fun r ↦ G r (x + toUnitAddTorus q.2.1) q.2.2) q.1 := by
      ext q
      have hl : HasDerivAt (fun r : ℝ ↦ (r, q.2)) w₁ q.1 :=
        (hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2)
      exact ((hΦ.differentiable (by simp) q).hasFDerivAt.comp_hasDerivAt q.1 hl).deriv.symm
    rw [hq_eq]
    have hl : HasDerivAt (fun s : ℝ ↦
        (τ₀, ((0 : EuclideanSpace ℝ (Fin d)), v + s • EuclideanSpace.single j (1 : ℝ))))
        w₂ 0 := by
      have h2 : HasDerivAt (fun s : ℝ ↦ v + s • EuclideanSpace.single j (1 : ℝ))
          (EuclideanSpace.single j (1 : ℝ)) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
          (EuclideanSpace.single j (1 : ℝ))).const_add v
      exact (hasDerivAt_const (0 : ℝ) τ₀).prodMk
        ((hasDerivAt_const (0 : ℝ) (0 : EuclideanSpace ℝ (Fin d))).prodMk h2)
    have hd_dt := (hG.dt x).differentiable (by simp) (τ₀, (0, v))
    have hcomp' : HasFDerivAt
        (fun q : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
          deriv (fun r ↦ G r (x + toUnitAddTorus q.2.1) q.2.2) q.1)
        (fderiv ℝ (fun q ↦ deriv (fun r ↦ G r (x + toUnitAddTorus q.2.1) q.2.2) q.1)
          (τ₀, (0, v)))
        (τ₀, ((0 : EuclideanSpace ℝ (Fin d)),
          v + (0 : ℝ) • EuclideanSpace.single j 1)) := by
      simpa only [zero_smul, add_zero] using hd_dt.hasFDerivAt
    have hev : (fun s : ℝ ↦
          deriv (fun r ↦ G r x (v + s • EuclideanSpace.single j 1)) τ₀) =
        (fun q ↦ deriv (fun r ↦ G r (x + toUnitAddTorus q.2.1) q.2.2) q.1) ∘
          fun s : ℝ ↦ (τ₀, ((0 : EuclideanSpace ℝ (Fin d)),
            v + s • EuclideanSpace.single j (1 : ℝ))) := by
      ext s; dsimp; simp [toUnitAddTorus_zero]
    rw [velDeriv_def, hev]
    simpa [toUnitAddTorus_zero] using (hcomp'.comp_hasDerivAt 0 hl).deriv.symm
  rw [hL_eq] at hL
  rwa [hcomm, hR_eq] at hL

private lemma IsJointSmooth.phasePartialDeriv_joint :
    ∀ (n : ℕ) (α β : Fin d → ℕ), ∑ i, α i + ∑ i, β i = n →
      ∀ {G : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ},
        IsJointSmooth d G →
        IsJointSmooth d (fun τ ↦ phasePartialDeriv α β (G τ)) := by
  intro n
  induction n with
  | zero =>
    intro α β hsum G hG
    have hα : α = 0 := by
      ext i; exact (Finset.sum_eq_zero_iff.mp (by omega : ∑ i, α i = 0)) i (Finset.mem_univ i)
    have hβ : β = 0 := by
      ext i; exact (Finset.sum_eq_zero_iff.mp (by omega : ∑ i, β i = 0)) i (Finset.mem_univ i)
    subst hα; subst hβ
    intro x₀
    simpa only [phasePartialDeriv_zero_zero] using hG x₀
  | succ n ih =>
    intro α β hsum G hG
    by_cases hα0 : ∑ i, α i = 0
    · have hβ_pos : ∑ i, β i = n + 1 := by omega
      obtain ⟨j, β', hβ_eq, _⟩ := exists_split_multiIndex hβ_pos
      subst hβ_eq
      intro x₀
      have hG' := (ih α β' (by omega) hG).velDeriv_joint j x₀
      have heq : (fun q : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
            velDeriv j (phasePartialDeriv α β' (G q.1))
              (x₀ + toUnitAddTorus q.2.1) q.2.2) =
          fun q ↦ phasePartialDeriv α (β' + Pi.single j 1) (G q.1)
            (x₀ + toUnitAddTorus q.2.1) q.2.2 := by
        ext q
        have hsm : IsPhaseSmooth d (∑ k, α k + ∑ k, β' k + 2 : ℕ) (G q.1) :=
          (hG.slice q.1).of_le (by simp)
        exact (congrFun (congrFun (phasePartialDeriv_add_single_right α β' j hsm)
          (x₀ + toUnitAddTorus q.2.1)) q.2.2).symm
      rwa [← heq]
    · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hα0
      obtain ⟨i, α', hα_eq, _⟩ := exists_split_multiIndex hk
      subst hα_eq
      intro x₀
      have hG' := (ih α' β (by omega) hG).torusDeriv_joint i x₀
      have heq : (fun q : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
            torusDeriv i (phasePartialDeriv α' β (G q.1))
              (x₀ + toUnitAddTorus q.2.1) q.2.2) =
          fun q ↦ phasePartialDeriv (α' + Pi.single i 1) β (G q.1)
            (x₀ + toUnitAddTorus q.2.1) q.2.2 := by
        ext q
        have hsm : IsPhaseSmooth d (∑ k, α' k + ∑ k, β k + 2 : ℕ) (G q.1) :=
          (hG.slice q.1).of_le (by simp)
        exact (congrFun (congrFun (phasePartialDeriv_add_single_left α' β i hsm)
          (x₀ + toUnitAddTorus q.2.1)) q.2.2).symm
      rwa [← heq]

private lemma IsJointSmooth.hasDerivAt_phasePartialDeriv :
    ∀ (n : ℕ) (α β : Fin d → ℕ), ∑ i, α i + ∑ i, β i = n →
      ∀ (G : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ),
        IsJointSmooth d G → ∀ τ₀ x v,
          HasDerivAt (fun τ ↦ phasePartialDeriv α β (G τ) x v)
            (phasePartialDeriv α β (fun y w ↦ deriv (fun r ↦ G r y w) τ₀) x v) τ₀ := by
  intro n
  induction n with
  | zero =>
    intro α β hsum G hG τ₀ x v
    have hα : α = 0 := by
      ext i; exact (Finset.sum_eq_zero_iff.mp (by omega : ∑ i, α i = 0)) i (Finset.mem_univ i)
    have hβ : β = 0 := by
      ext i; exact (Finset.sum_eq_zero_iff.mp (by omega : ∑ i, β i = 0)) i (Finset.mem_univ i)
    subst hα; subst hβ
    simp only [phasePartialDeriv_zero_zero]
    have hd := hG.hasDerivAt_time τ₀ x v
    exact hd.congr_deriv hd.deriv.symm
  | succ n ih =>
    intro α β hsum G hG τ₀ x v
    by_cases hα0 : ∑ i, α i = 0
    · have hβ_pos : ∑ i, β i = n + 1 := by omega
      obtain ⟨j, β', hβ_eq, _⟩ := exists_split_multiIndex hβ_pos
      subst hβ_eq
      have hG' : IsJointSmooth d (fun τ ↦ phasePartialDeriv α β' (G τ)) :=
        IsJointSmooth.phasePartialDeriv_joint n α β' (by omega) hG
      have hder := hG'.hasDerivAt_velDeriv j τ₀ x v
      have hL : (fun τ ↦ velDeriv j (phasePartialDeriv α β' (G τ)) x v) =
          fun τ ↦ phasePartialDeriv α (β' + Pi.single j 1) (G τ) x v := by
        ext τ
        have hsm : IsPhaseSmooth d (∑ k, α k + ∑ k, β' k + 2 : ℕ) (G τ) :=
          (hG.slice τ).of_le (by simp)
        exact (congrFun (congrFun (phasePartialDeriv_add_single_right α β' j hsm) x) v).symm
      have hdt_eq : (fun y w ↦ deriv (fun r ↦ phasePartialDeriv α β' (G r) y w) τ₀) =
          phasePartialDeriv α β' (fun y w ↦ deriv (fun r ↦ G r y w) τ₀) := by
        ext y w; exact (ih α β' (by omega) G hG τ₀ y w).deriv
      have hR : velDeriv j
          (fun y w ↦ deriv (fun r ↦ phasePartialDeriv α β' (G r) y w) τ₀) x v =
          phasePartialDeriv α (β' + Pi.single j 1)
            (fun y w ↦ deriv (fun r ↦ G r y w) τ₀) x v := by
        rw [hdt_eq]
        have hsm : IsPhaseSmooth d (∑ k, α k + ∑ k, β' k + 2 : ℕ)
            (fun y w ↦ deriv (fun r ↦ G r y w) τ₀) :=
          ((hG.dt).slice τ₀).of_le (by simp)
        exact (congrFun (congrFun (phasePartialDeriv_add_single_right α β' j hsm) x) v).symm
      rwa [hL, hR] at hder
    · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hα0
      obtain ⟨i, α', hα_eq, _⟩ := exists_split_multiIndex hk
      subst hα_eq
      have hG' : IsJointSmooth d (fun τ ↦ phasePartialDeriv α' β (G τ)) :=
        IsJointSmooth.phasePartialDeriv_joint n α' β (by omega) hG
      have hder := hG'.hasDerivAt_torusDeriv i τ₀ x v
      have hL : (fun τ ↦ torusDeriv i (phasePartialDeriv α' β (G τ)) x v) =
          fun τ ↦ phasePartialDeriv (α' + Pi.single i 1) β (G τ) x v := by
        ext τ
        have hsm : IsPhaseSmooth d (∑ k, α' k + ∑ k, β k + 2 : ℕ) (G τ) :=
          (hG.slice τ).of_le (by simp)
        exact (congrFun (congrFun (phasePartialDeriv_add_single_left α' β i hsm) x) v).symm
      have hdt_eq : (fun y w ↦ deriv (fun r ↦ phasePartialDeriv α' β (G r) y w) τ₀) =
          phasePartialDeriv α' β (fun y w ↦ deriv (fun r ↦ G r y w) τ₀) := by
        ext y w; exact (ih α' β (by omega) G hG τ₀ y w).deriv
      have hR : torusDeriv i
          (fun y w ↦ deriv (fun r ↦ phasePartialDeriv α' β (G r) y w) τ₀) x v =
          phasePartialDeriv (α' + Pi.single i 1) β
            (fun y w ↦ deriv (fun r ↦ G r y w) τ₀) x v := by
        rw [hdt_eq]
        have hsm : IsPhaseSmooth d (∑ k, α' k + ∑ k, β k + 2 : ℕ)
            (fun y w ↦ deriv (fun r ↦ G r y w) τ₀) :=
          ((hG.dt).slice τ₀).of_le (by simp)
        exact (congrFun (congrFun (phasePartialDeriv_add_single_left α' β i hsm) x) v).symm
      rwa [hL, hR] at hder

private lemma isJointSmooth_guoS {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    (b : ℝ → ℝ) {φ : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : IsPhaseSmooth d ∞ φ) :
    IsJointSmooth d (fun τ ↦ guoS d γ b τ φ) := fun x₀ ↦ by
  have hE : ContDiff ℝ ∞
      (fun q : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
        Real.exp (-q.1 * guoCollisionFreq d γ b q.2.2)) :=
    ((contDiff_fst.neg).mul ((contDiff_guoCollisionFreq hγ₀ hγ₁ b).comp
      (contDiff_snd.comp contDiff_snd))).exp
  have hS : ContDiff ℝ ∞
      (fun q : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
        φ (x₀ + toUnitAddTorus (q.2.1 - q.1 • q.2.2)) q.2.2) := by
    have hm : ContDiff ℝ ∞
        (fun q : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
          (q.2.1 - q.1 • q.2.2, q.2.2)) :=
      ((contDiff_fst.comp contDiff_snd).sub
        (contDiff_fst.smul (contDiff_snd.comp contDiff_snd))).prodMk
        (contDiff_snd.comp contDiff_snd)
    exact (hφ x₀).comp hm
  have hES := hE.mul hS
  have heq : (fun q : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
        Real.exp (-q.1 * guoCollisionFreq d γ b q.2.2) *
          φ (x₀ + toUnitAddTorus (q.2.1 - q.1 • q.2.2)) q.2.2) =
      fun q ↦ guoS d γ b q.1 φ (x₀ + toUnitAddTorus q.2.1) q.2.2 := by
    ext q
    dsimp only [guoS_apply, phaseShiftFlow_apply]
    rw [toUnitAddTorus_sub, add_sub_assoc]
  rwa [← heq]

lemma hasDerivAt_phasePartialDeriv_guoS {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    (b : ℝ → ℝ) {φ : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : IsPhaseSmooth d ∞ φ) (α β : Fin d → ℕ) (τ₀ : ℝ)
    (x : UnitAddTorus (Fin d)) (v : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun τ ↦ phasePartialDeriv α β (guoS d γ b τ φ) x v)
      (phasePartialDeriv α β (fun y w ↦
        -(transportOp (guoS d γ b τ₀ φ) y w) -
          guoCollisionFreq d γ b w * guoS d γ b τ₀ φ y w) x v) τ₀ := by
  have hjs := isJointSmooth_guoS hγ₀ hγ₁ b hφ
  have hder := IsJointSmooth.hasDerivAt_phasePartialDeriv
    (∑ i, α i + ∑ i, β i) α β rfl (fun τ ↦ guoS d γ b τ φ) hjs τ₀ x v
  have hdt : (fun y w ↦ deriv (fun r ↦ guoS d γ b r φ y w) τ₀) =
      fun y w ↦ -(transportOp (guoS d γ b τ₀ φ) y w) -
        guoCollisionFreq d γ b w * guoS d γ b τ₀ φ y w := by
    ext y w
    exact (hasDerivAt_guoS γ b (hφ.of_le (by simp)) τ₀ y w).deriv
  rwa [hdt] at hder

private lemma hasDerivWithinAt_variable_upper_intervalIntegral
    {T : ℝ} (hT : 0 ≤ T) {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc (0 : ℝ) T)
    {G G' : ℝ → ℝ → ℝ}
    (hG_cont : Continuous (fun p : ℝ × Set.Icc (0 : ℝ) T ↦ G p.1 p.2.1))
    (hG'_cont : Continuous (fun p : ℝ × Set.Icc (0 : ℝ) T ↦ G' p.1 p.2.1))
    (hG_deriv : ∀ t : ℝ, ∀ s ∈ Set.Icc (0 : ℝ) T,
      HasDerivAt (fun r ↦ G r s) (G' t s) t) :
    HasDerivWithinAt (fun t ↦ ∫ s in (0 : ℝ)..t, G t s)
      (G t₀ t₀ + ∫ s in (0 : ℝ)..t₀, G' t₀ s) (Set.Icc (0 : ℝ) T) t₀ := by
  let K : Set (ℝ × ℝ) := Metric.closedBall t₀ 1 ×ˢ Set.Icc (0 : ℝ) T
  have hK_cpt : IsCompact K := (isCompact_closedBall t₀ 1).prod isCompact_Icc
  have hK_ne : K.Nonempty := ⟨(t₀, 0), ⟨Metric.mem_closedBall_self zero_le_one,
    Set.left_mem_Icc.mpr hT⟩⟩
  have hG'_on : ContinuousOn (fun p : ℝ × ℝ ↦ ‖G' p.1 p.2‖) K := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hm : Continuous (fun p : { x // x ∈ K } ↦
        (p.1.1, (⟨p.1.2, p.2.2⟩ : Set.Icc (0 : ℝ) T))) :=
      (continuous_fst.comp continuous_subtype_val).prodMk
        (Continuous.subtype_mk (continuous_snd.comp continuous_subtype_val) _)
    exact (hG'_cont.norm).comp hm
  obtain ⟨q0, _, hq0_max⟩ := hK_cpt.exists_isMaxOn hK_ne hG'_on
  let B : ℝ := ‖G' q0.1 q0.2‖
  have hB : ∀ t ∈ Metric.ball t₀ 1, ∀ s ∈ Set.Icc (0 : ℝ) T, ‖G' t s‖ ≤ B :=
    fun t ht s hs ↦ hq0_max (a := (t, s)) ⟨Metric.ball_subset_closedBall ht, hs⟩
  have hG_slice_cont : ∀ t : ℝ, ContinuousOn (G t) (Set.Icc (0 : ℝ) T) := fun t ↦ by
    rw [continuousOn_iff_continuous_domRestrict]
    exact hG_cont.comp (continuous_const.prodMk continuous_id)
  have hG'_slice_cont : ∀ t : ℝ, ContinuousOn (G' t) (Set.Icc (0 : ℝ) T) := fun t ↦ by
    rw [continuousOn_iff_continuous_domRestrict]
    exact hG'_cont.comp (continuous_const.prodMk continuous_id)
  have hF_meas : ∀ᶠ t in 𝓝 t₀,
      AEStronglyMeasurable (fun s ↦ G t s) (volume.restrict (Set.uIoc 0 t₀)) := by
    filter_upwards with t
    rw [Set.uIoc_of_le ht₀.1]
    exact ((hG_slice_cont t).mono (Set.Ioc_subset_Icc_self.trans
      (Set.Icc_subset_Icc_right ht₀.2))).aestronglyMeasurable measurableSet_Ioc
  have hF_int : IntervalIntegrable (fun s ↦ G t₀ s) volume 0 t₀ :=
    ((hG_slice_cont t₀).mono (Set.Icc_subset_Icc_right ht₀.2)).intervalIntegrable_of_Icc ht₀.1
  have hF'_meas :
      AEStronglyMeasurable (fun s ↦ G' t₀ s) (volume.restrict (Set.uIoc 0 t₀)) := by
    rw [Set.uIoc_of_le ht₀.1]
    exact ((hG'_slice_cont t₀).mono (Set.Ioc_subset_Icc_self.trans
      (Set.Icc_subset_Icc_right ht₀.2))).aestronglyMeasurable measurableSet_Ioc
  have h_bound : ∀ᵐ s ∂volume,
      s ∈ Set.uIoc 0 t₀ → ∀ t ∈ Metric.ball t₀ 1, ‖G' t s‖ ≤ B := by
    rw [Set.uIoc_of_le ht₀.1]
    exact .of_forall fun s hs t ht ↦ hB t ht s ⟨hs.1.le, hs.2.trans ht₀.2⟩
  have h_diff : ∀ᵐ s ∂volume, s ∈ Set.uIoc 0 t₀ →
      ∀ t ∈ Metric.ball t₀ 1, HasDerivAt (fun r ↦ G r s) (G' t s) t := by
    rw [Set.uIoc_of_le ht₀.1]
    exact .of_forall fun s hs t _ ↦ hG_deriv t s ⟨hs.1.le, hs.2.trans ht₀.2⟩
  have hd_fixed := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds t₀ zero_lt_one) hF_meas hF_int hF'_meas h_bound
    intervalIntegrable_const h_diff).2.hasDerivWithinAt (s := Set.Icc (0 : ℝ) T)
  have hd_tail : HasDerivWithinAt (fun t ↦ ∫ s in t₀..t, G t s)
      (G t₀ t₀) (Set.Icc (0 : ℝ) T) t₀ := by
    rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro ε hε
    have hcont_at : ContinuousAt (fun p : ℝ × Set.Icc (0 : ℝ) T ↦ G p.1 p.2.1)
        (t₀, ⟨t₀, ht₀⟩) := hG_cont.continuousAt
    rw [Metric.continuousAt_iff] at hcont_at
    obtain ⟨δ, hδ_pos, hδ⟩ := hcont_at ε hε
    refine Filter.mem_inf_iff_superset.mpr
      ⟨Metric.ball t₀ δ, Metric.ball_mem_nhds t₀ hδ_pos,
        Set.Icc 0 T, Filter.mem_principal_self _, ?_⟩
    intro t ⟨ht_ball, ht_Icc⟩
    have hGt_ii : IntervalIntegrable (G t) volume t₀ t :=
      ((hG_slice_cont t).mono (Set.uIcc_subset_Icc ht₀ ht_Icc)).intervalIntegrable
    have hc_ii : IntervalIntegrable (fun _ : ℝ ↦ G t₀ t₀) volume t₀ t :=
      intervalIntegrable_const
    have hdiff_int : ((∫ s in t₀..t, G t s) - ∫ s in t₀..t₀, G t₀ s) -
        (t - t₀) • G t₀ t₀ = ∫ s in t₀..t, (G t s - G t₀ t₀) := by
      rw [intervalIntegral.integral_same, sub_zero, intervalIntegral.integral_sub hGt_ii hc_ii,
        intervalIntegral.integral_const, smul_eq_mul]
    change ‖((∫ s in t₀..t, G t s) - ∫ s in t₀..t₀, G t₀ s) - (t - t₀) • G t₀ t₀‖ ≤
      ε * ‖t - t₀‖
    rw [hdiff_int]
    have hbd_on : ∀ s ∈ Set.uIcc t₀ t, ‖G t s - G t₀ t₀‖ ≤ ε := fun s hs ↦ by
      have hs_Icc : s ∈ Set.Icc (0 : ℝ) T := Set.uIcc_subset_Icc ht₀ ht_Icc hs
      have hdist_ts :
          dist (t, (⟨s, hs_Icc⟩ : Set.Icc (0 : ℝ) T)) (t₀, ⟨t₀, ht₀⟩) < δ := by
        have hst : dist s t₀ ≤ dist t t₀ := by
          rw [Real.dist_eq, Real.dist_eq]
          rcases Set.mem_uIcc.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
            rw [abs_le] <;> constructor <;>
            linarith [le_abs_self (t - t₀), neg_abs_le (t - t₀)]
        have hdt : dist t t₀ < δ := ht_ball
        exact max_lt hdt (hst.trans_lt hdt)
      exact (hδ hdist_ts).le
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
      (fun s hs ↦ hbd_on s (Set.uIoc_subset_uIcc hs))
    simpa only [Real.norm_eq_abs, smul_eq_mul, mul_comm ε |t - t₀|] using hnorm
  have hsum_hd := hd_fixed.add hd_tail
  have hcongr : (fun t ↦ ∫ s in (0 : ℝ)..t, G t s) =ᶠ[𝓝[Set.Icc 0 T] t₀]
      fun t ↦ (∫ s in (0 : ℝ)..t₀, G t s) + ∫ s in t₀..t, G t s := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hi1 : IntervalIntegrable (G t) volume 0 t₀ :=
      ((hG_slice_cont t).mono (Set.Icc_subset_Icc_right ht₀.2)).intervalIntegrable_of_Icc ht₀.1
    have hi2 : IntervalIntegrable (G t) volume t₀ t :=
      ((hG_slice_cont t).mono (Set.uIcc_subset_Icc ht₀ ht)).intervalIntegrable
    exact (intervalIntegral.integral_add_adjacent_intervals hi1 hi2).symm
  refine (hsum_hd.congr_of_eventuallyEq hcongr ?_).congr_deriv (add_comm _ _)
  have hi1 : IntervalIntegrable (G t₀) volume 0 t₀ :=
    ((hG_slice_cont t₀).mono (Set.Icc_subset_Icc_right ht₀.2)).intervalIntegrable_of_Icc ht₀.1
  have hi2 : IntervalIntegrable (G t₀) volume t₀ t₀ :=
    ((hG_slice_cont t₀).mono (by simp [ht₀])).intervalIntegrable
  dsimp only [Pi.add_apply]
  exact (intervalIntegral.integral_add_adjacent_intervals hi1 hi2).symm

private lemma continuous_phasePartialDeriv_guoS_real {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (b : ℝ → ℝ) {T : ℝ}
    {F : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : IsDuhamelForcing d T F) (α β : Fin d → ℕ) :
    Continuous (fun p : (ℝ × Set.Icc (0 : ℝ) T) ×
        (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
      phasePartialDeriv α β (guoS d γ b (p.1.1 - p.1.2.1) (F p.1.2.1)) p.2.1 p.2.2) := by
  obtain ⟨LT, hLT_prop, hLT_eq⟩ := phasePartialDeriv_guoS_split (d := d) hγ₀ hγ₁ b α β
  have hsh_cont : ∀ α' β' : Fin d → ℕ,
      Continuous (fun p : (ℝ × Set.Icc (0 : ℝ) T) ×
          (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
        phaseShiftFlow (p.1.1 - p.1.2.1) (phasePartialDeriv α' β' (F p.1.2.1))
          p.2.1 p.2.2) := fun α' β' ↦ by
    have hmap : Continuous (fun p : (ℝ × Set.Icc (0 : ℝ) T) ×
          (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
        (p.1.2, (p.2.1 - toUnitAddTorus ((p.1.1 - p.1.2.1) • p.2.2), p.2.2))) := by
      refine continuous_fst.snd.prodMk ?_
      refine (continuous_snd.fst.sub (continuous_toUnitAddTorus.comp ?_)).prodMk
        continuous_snd.snd
      exact (continuous_fst.fst.sub
        (continuous_subtype_val.comp continuous_fst.snd)).smul continuous_snd.snd
    have heq_sh : (fun p : (ℝ × Set.Icc (0 : ℝ) T) ×
          (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
        phaseShiftFlow (p.1.1 - p.1.2.1) (phasePartialDeriv α' β' (F p.1.2.1))
          p.2.1 p.2.2) =
        (fun q : Set.Icc (0 : ℝ) T × (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
          phasePartialDeriv α' β' (F q.1.1) q.2.1 q.2.2) ∘
          fun p ↦ (p.1.2, (p.2.1 - toUnitAddTorus ((p.1.1 - p.1.2.1) • p.2.2), p.2.2)) := by
      ext p; rfl
    rw [heq_sh]
    exact (hF.cont_deriv α' β').comp hmap
  have hexp_cont : ∀ q : Fin d → ℕ,
      Continuous (fun p : (ℝ × Set.Icc (0 : ℝ) T) ×
          (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
        velOnlyMultiDeriv q (fun w ↦ Real.exp (-(p.1.1 - p.1.2.1) *
          guoCollisionFreq d γ b w)) p.2.2) := fun q ↦ by
    have hmap : Continuous (fun p : (ℝ × Set.Icc (0 : ℝ) T) ×
          (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
        (p.1.1 - p.1.2.1, p.2.2)) :=
      (continuous_fst.fst.sub (continuous_subtype_val.comp continuous_fst.snd)).prodMk
        continuous_snd.snd
    exact (continuous_velOnlyMultiDeriv_exp_neg_mul_nu hγ₀ hγ₁ b q).comp hmap
  have heq_all : (fun p : (ℝ × Set.Icc (0 : ℝ) T) ×
        (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
      phasePartialDeriv α β (guoS d γ b (p.1.1 - p.1.2.1) (F p.1.2.1))
        p.2.1 p.2.2) =
      fun p ↦ Real.exp (-(p.1.1 - p.1.2.1) * guoCollisionFreq d γ b p.2.2) *
          phaseShiftFlow (p.1.1 - p.1.2.1)
            (phasePartialDeriv α β (F p.1.2.1)) p.2.1 p.2.2 +
        (LT.map fun q ↦ q.2.2.2.2 * (p.1.1 - p.1.2.1) ^ q.2.1 *
          velOnlyMultiDeriv q.1 (fun w ↦ Real.exp (-(p.1.1 - p.1.2.1) *
            guoCollisionFreq d γ b w)) p.2.2 *
          phaseShiftFlow (p.1.1 - p.1.2.1)
            (phasePartialDeriv q.2.2.1 q.2.2.2.1 (F p.1.2.1)) p.2.1 p.2.2).sum := by
    ext p
    exact hLT_eq (p.1.1 - p.1.2.1) (hF.smooth p.1.2.1 p.1.2.2) p.2.1 p.2.2
  rw [heq_all]
  have hE0 := hexp_cont 0
  simp only [velOnlyMultiDeriv_zero] at hE0
  refine (hE0.mul (hsh_cont α β)).add ?_
  clear hLT_prop hLT_eq heq_all
  induction LT with
  | nil => simp [continuous_const]
  | cons q rest ih =>
    simp only [List.map_cons, List.sum_cons]
    refine Continuous.add ?_ ih
    have hτ : Continuous (fun p : (ℝ × Set.Icc (0 : ℝ) T) ×
          (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
        q.2.2.2.2 * (p.1.1 - p.1.2.1) ^ q.2.1) :=
      continuous_const.mul ((continuous_fst.fst.sub
        (continuous_subtype_val.comp continuous_fst.snd)).pow q.2.1)
    exact ((hτ.mul (hexp_cont q.1)).mul (hsh_cont q.2.2.1 q.2.2.2.1))

private lemma IsPhaseSmooth.transportOp_infty
    {h : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hh : IsPhaseSmooth d ∞ h) :
    IsPhaseSmooth d ∞ (transportOp h) := fun x₀ ↦
  contDiff_infty.mpr fun k ↦
    ((hh.of_infty (k := k + 1)).transportOp_smooth) x₀

private lemma intervalIntegrable_Icc_slice {T : ℝ} (hT : 0 ≤ T)
    {K : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hK : IsDuhamelForcing d T K) (y : UnitAddTorus (Fin d))
    (w : EuclideanSpace ℝ (Fin d)) :
    IntervalIntegrable (fun s ↦ K s y w) volume 0 T := by
  have h0 := hK.cont_deriv 0 0
  simp only [phasePartialDeriv_zero_zero] at h0
  have hcp : Continuous (fun s : Set.Icc (0 : ℝ) T ↦ K s.1 y w) :=
    h0.comp (continuous_id.prodMk (continuous_const (y := (y, w))))
  exact (continuousOn_iff_continuous_domRestrict.mpr hcp).intervalIntegrable_of_Icc hT

lemma hasDerivWithinAt_phasePartialDeriv_guoDuhamel {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (b : ℝ → ℝ) {T : ℝ} (hT : 0 ≤ T)
    {F : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : IsDuhamelForcing d T F) (α β : Fin d → ℕ)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc (0 : ℝ) T)
    (x : UnitAddTorus (Fin d)) (v : EuclideanSpace ℝ (Fin d)) :
    HasDerivWithinAt
      (fun t ↦ phasePartialDeriv α β (guoDuhamel d γ b F t) x v)
      (phasePartialDeriv α β (fun y w ↦
        -(transportOp (guoDuhamel d γ b F t₀) y w) -
          guoCollisionFreq d γ b w * guoDuhamel d γ b F t₀ y w + F t₀ y w) x v)
      (Set.Icc (0 : ℝ) T) t₀ := by
  let G : ℝ → ℝ → ℝ := fun t s ↦
    phasePartialDeriv α β (guoS d γ b (t - s) (F s)) x v
  let G' : ℝ → ℝ → ℝ := fun t s ↦
    phasePartialDeriv α β (fun y w ↦
      -(transportOp (guoS d γ b (t - s) (F s)) y w) -
        guoCollisionFreq d γ b w * guoS d γ b (t - s) (F s) y w) x v
  have hG_cont : Continuous (fun p : ℝ × Set.Icc (0 : ℝ) T ↦ G p.1 p.2.1) :=
    (continuous_phasePartialDeriv_guoS_real hγ₀ hγ₁ b hF α β).comp
      (continuous_id.prodMk (continuous_const (y := (x, v))))
  have hG'_cont : Continuous (fun p : ℝ × Set.Icc (0 : ℝ) T ↦ G' p.1 p.2.1) := by
    obtain ⟨S, c, _, hS_eq⟩ := phasePartialDeriv_velFun_mul (d := d) α β
    have hcont_ab : ∀ α' β' : Fin d → ℕ,
        Continuous (fun p : ℝ × Set.Icc (0 : ℝ) T ↦
          phasePartialDeriv α' β' (guoS d γ b (p.1 - p.2.1) (F p.2.1)) x v) := fun α' β' ↦
      (continuous_phasePartialDeriv_guoS_real hγ₀ hγ₁ b hF α' β').comp
        (continuous_id.prodMk (continuous_const (y := (x, v))))
    have heq_p : (fun p : ℝ × Set.Icc (0 : ℝ) T ↦ G' p.1 p.2.1) =
        fun p ↦
          -(∑ i : Fin d, v i * phasePartialDeriv (α + Pi.single i 1) β
              (guoS d γ b (p.1 - p.2.1) (F p.2.1)) x v +
            ∑ i : Fin d, (β i : ℝ) *
              phasePartialDeriv (α + Pi.single i 1)
                (fun k ↦ if k = i then β k - 1 else β k)
                (guoS d γ b (p.1 - p.2.1) (F p.2.1)) x v) -
          (guoCollisionFreq d γ b v *
            phasePartialDeriv α β (guoS d γ b (p.1 - p.2.1) (F p.2.1)) x v +
            ∑ q ∈ S, c q * velOnlyMultiDeriv q.1 (guoCollisionFreq d γ b) v *
              phasePartialDeriv α q.2 (guoS d γ b (p.1 - p.2.1) (F p.2.1)) x v) := by
      ext p
      have hsm := isPhaseSmooth_guoS hγ₀ hγ₁ b (p.1 - p.2.1) (hF.smooth p.2.1 p.2.2)
      have hsm_k : IsPhaseSmooth d (∑ k, α k + ∑ k, β k + 2 : ℕ)
          (guoS d γ b (p.1 - p.2.1) (F p.2.1)) := hsm.of_le (by simp)
      have htr_sm : IsPhaseSmooth d ∞ (transportOp (guoS d γ b (p.1 - p.2.1) (F p.2.1))) :=
        hsm.transportOp_infty
      have hnu_sm : IsPhaseSmooth d ∞
          (fun y w ↦ guoCollisionFreq d γ b w * guoS d γ b (p.1 - p.2.1) (F p.2.1) y w) :=
        IsPhaseSmooth.mul (k := ∞)
          (fun _ ↦ ((contDiff_guoCollisionFreq hγ₀ hγ₁ b).of_le
            (by exact_mod_cast le_top)).comp contDiff_snd) hsm
      dsimp only [G']
      change phasePartialDeriv α β
          ((fun y w ↦ -transportOp (guoS d γ b (p.1 - p.2.1) (F p.2.1)) y w) -
            fun y w ↦ guoCollisionFreq d γ b w * guoS d γ b (p.1 - p.2.1) (F p.2.1) y w)
          x v = _
      rw [phasePartialDeriv_sub α β htr_sm.neg.of_infty hnu_sm.of_infty,
        phasePartialDeriv_neg α β _]
      dsimp only [Pi.sub_apply]
      rw [congrFun (congrFun (phasePartialDeriv_transportOp α β hsm_k) x) v,
        hS_eq (contDiff_guoCollisionFreq hγ₀ hγ₁ b) hsm x v]
      congr 2
      rw [transportOp_def]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hsm_p := congrFun (congrFun (phasePartialDeriv_add_single_left α β i hsm_k) x) v
      rw [hsm_p]
    rw [heq_p]
    refine Continuous.sub (Continuous.neg (Continuous.add ?_ ?_)) (Continuous.add ?_ ?_)
    · exact continuous_finset_sum_diff Finset.univ fun i _ ↦
        continuous_const.mul (hcont_ab (α + Pi.single i 1) β)
    · exact continuous_finset_sum_diff Finset.univ fun i _ ↦
        continuous_const.mul (hcont_ab (α + Pi.single i 1) _)
    · exact continuous_const.mul (hcont_ab α β)
    · exact continuous_finset_sum_diff S fun q _ ↦
        continuous_const.mul (hcont_ab α q.2)
  have hG_deriv : ∀ t : ℝ, ∀ s ∈ Set.Icc (0 : ℝ) T,
      HasDerivAt (fun r ↦ G r s) (G' t s) t := fun t s hs ↦ by
    have hs_der :=
      hasDerivAt_phasePartialDeriv_guoS hγ₀ hγ₁ b (hF.smooth s hs) α β (t - s) x v
    have hl : HasDerivAt (fun r : ℝ ↦ r - s) 1 t :=
      ((hasDerivAt_id t).sub_const s).congr_deriv (by ring)
    exact (hs_der.comp t hl).congr_deriv (mul_one _)
  have hvar := hasDerivWithinAt_variable_upper_intervalIntegral hT ht₀ hG_cont hG'_cont hG_deriv
  have hL_eq :
      (fun t ↦ phasePartialDeriv α β (guoDuhamel d γ b F t) x v) =ᶠ[𝓝[Set.Icc 0 T] t₀]
      fun t ↦ ∫ s in (0 : ℝ)..t, G t s := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact phasePartialDeriv_guoDuhamel_eq hγ₀ hγ₁ b hF ht α β x v
  have hR_eq : G t₀ t₀ + ∫ s in (0 : ℝ)..t₀, G' t₀ s =
      phasePartialDeriv α β (fun y w ↦
        -(transportOp (guoDuhamel d γ b F t₀) y w) -
          guoCollisionFreq d γ b w * guoDuhamel d γ b F t₀ y w + F t₀ y w) x v := by
    have hGt₀ : G t₀ t₀ = phasePartialDeriv α β (F t₀) x v := by
      dsimp only [G]; rw [sub_self, guoS_zero]
    let K : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ := fun s y w ↦
      -(transportOp (guoS d γ b (t₀ - s) (F s)) y w) -
        guoCollisionFreq d γ b w * guoS d γ b (t₀ - s) (F s) y w
    have hS_sl : IsDuhamelForcing d t₀ (fun s ↦ guoS d γ b (t₀ - s) (F s)) :=
      isDuhamelForcing_guoS_slice hγ₀ hγ₁ b hF ht₀
    have hK_df : IsDuhamelForcing d t₀ K :=
      (isDuhamelForcing_transportOp hS_sl).neg.sub
        (hS_sl.velFun_mul (contDiff_guoCollisionFreq hγ₀ hγ₁ b))
    have hK_eq : ∫ s in (0 : ℝ)..t₀, G' t₀ s =
        phasePartialDeriv α β (fun y w ↦ ∫ s in (0 : ℝ)..t₀, K s y w) x v :=
      (phasePartialDeriv_intervalIntegral_eq ht₀.1 hK_df
        (Set.right_mem_Icc.mpr ht₀.1) α β x v).symm
    have hint_K : (fun y w ↦ ∫ s in (0 : ℝ)..t₀, K s y w) =
        fun y w ↦ -(transportOp (guoDuhamel d γ b F t₀) y w) -
          guoCollisionFreq d γ b w * guoDuhamel d γ b F t₀ y w := by
      ext y w
      have htr_ii : IntervalIntegrable
          (fun s ↦ transportOp (guoS d γ b (t₀ - s) (F s)) y w) volume 0 t₀ :=
        intervalIntegrable_Icc_slice ht₀.1 (isDuhamelForcing_transportOp hS_sl) y w
      have htr_neg : IntervalIntegrable
          (fun s ↦ -transportOp (guoS d γ b (t₀ - s) (F s)) y w) volume 0 t₀ :=
        htr_ii.neg
      have hnu_ii : IntervalIntegrable
          (fun s ↦ guoCollisionFreq d γ b w * guoS d γ b (t₀ - s) (F s) y w)
          volume 0 t₀ :=
        intervalIntegrable_Icc_slice ht₀.1
          (hS_sl.velFun_mul (contDiff_guoCollisionFreq hγ₀ hγ₁ b)) y w
      have htr_i_ii : ∀ i : Fin d, IntervalIntegrable
          (fun s ↦ torusDeriv i (guoS d γ b (t₀ - s) (F s)) y w) volume 0 t₀ := fun i ↦
        intervalIntegrable_Icc_slice ht₀.1 (isDuhamelForcing_torusDeriv i hS_sl) y w
      dsimp only [K]
      rw [intervalIntegral.integral_sub htr_neg hnu_ii,
        intervalIntegral.integral_neg,
        intervalIntegral.integral_const_mul]
      congr 2
      rw [transportOp_def]
      simp_rw [transportOp_def]
      rw [intervalIntegral.integral_finsetSum (fun i _ ↦ (htr_i_ii i).const_mul (w i))]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [intervalIntegral.integral_const_mul,
        ← torusDeriv_intervalIntegral_eq ht₀.1 hS_sl (Set.right_mem_Icc.mpr ht₀.1) i y w]
      rfl
    rw [hGt₀, hK_eq, hint_K, add_comm]
    have hsm_d := isPhaseSmooth_guoDuhamel hγ₀ hγ₁ b hF ht₀
    have hsm_k : IsPhaseSmooth d ∞ (fun y w ↦
        -(transportOp (guoDuhamel d γ b F t₀) y w) -
          guoCollisionFreq d γ b w * guoDuhamel d γ b F t₀ y w) :=
      hsm_d.transportOp_infty.neg.sub
        (IsPhaseSmooth.mul (k := ∞)
          (fun _ ↦ ((contDiff_guoCollisionFreq hγ₀ hγ₁ b).of_le
            (by exact_mod_cast le_top)).comp contDiff_snd) hsm_d)
    have hadd := phasePartialDeriv_add α β hsm_k.of_infty (hF.smooth t₀ ht₀).of_infty
    exact (congrFun (congrFun hadd x) v).symm
  refine (hvar.congr_of_eventuallyEq hL_eq ?_).congr_deriv hR_eq
  exact phasePartialDeriv_guoDuhamel_eq hγ₀ hγ₁ b hF ht₀ α β x v

end InhomogeneousDuhamelDeriv

end MeasureTheory
