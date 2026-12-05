module

public import PaperLib.Analysis.NonlinearKineticDecoupling.GuoSpectral

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Phase-Space Coordinate Derivatives and Integration by Parts

Foundational Sobolev calculus on $\mathbb{T}^d \times \mathbb{R}^d$ for `phasePartialDeriv`
and `phaseSobolevENorm`:
1. Coordinate derivatives `torusDeriv` and `velDeriv`, `IsPhaseSmooth` predicate, linearity,
   Leibniz product rules, and second-derivative symmetry (`torusDeriv` and `velDeriv` commute).
2. Unfolding `phasePartialDeriv` step by step along coordinate increments `Pi.single i 1`,
   linearity on $C^N$ functions, and transport commutator
   $\partial_x^\alpha \partial_v^\beta (v \cdot \nabla_x h)$.
3. Integration by parts on $\mathbb{T}^d$ and $\mathbb{R}^d$ for $W^{1,1}$ phase-space functions,
   and skew-symmetry of transport $v \cdot \nabla_x$ in $L^2(\mathbb{T}^d \times \mathbb{R}^d)$.
-/

@[expose] public section

open Real Filter Set
open scoped ENNReal ContDiff RealInnerProductSpace Topology

namespace MeasureTheory

/-! ### Section 1: Coordinate Derivatives and Commutation on $\mathbb{T}^d \times \mathbb{R}^d$ -/

section PhaseDerivCalculus

variable {d : ℕ}

/-- First-order spatial coordinate derivative $\partial_{x_i} h(x, v)$ on
$\mathbb{T}^d \times \mathbb{R}^d$. -/
noncomputable def torusDeriv (i : Fin d)
    (h : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : UnitAddTorus (Fin d)) (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  deriv (fun s : ℝ ↦ h (x + toUnitAddTorus (s • EuclideanSpace.single i 1)) v) 0

/-- First-order velocity coordinate derivative $\partial_{v_i} h(x, v)$ on
$\mathbb{T}^d \times \mathbb{R}^d$. -/
noncomputable def velDeriv (i : Fin d)
    (h : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : UnitAddTorus (Fin d)) (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  deriv (fun s : ℝ ↦ h x (v + s • EuclideanSpace.single i 1)) 0

/-- Local $C^k$ phase-space smoothness of $h : \mathbb{T}^d \times \mathbb{R}^d \to \mathbb{R}$
via lifts $(u, v) \mapsto h(x_0 + u \bmod \mathbb{Z}^d, v)$. -/
def IsPhaseSmooth (d : ℕ) (k : WithTop ℕ∞)
    (h : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∀ x₀ : UnitAddTorus (Fin d), ContDiff ℝ k
    (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      h (x₀ + toUnitAddTorus p.1) p.2)

@[simp]
lemma torusDeriv_def (i : Fin d)
    (h : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : UnitAddTorus (Fin d)) (v : EuclideanSpace ℝ (Fin d)) :
    torusDeriv i h x v =
      deriv (fun s : ℝ ↦ h (x + toUnitAddTorus (s • EuclideanSpace.single i 1)) v) 0 := rfl

@[simp]
lemma velDeriv_def (i : Fin d)
    (h : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : UnitAddTorus (Fin d)) (v : EuclideanSpace ℝ (Fin d)) :
    velDeriv i h x v =
      deriv (fun s : ℝ ↦ h x (v + s • EuclideanSpace.single i 1)) 0 := rfl

lemma isPhaseSmooth_iff (d : ℕ) (k : WithTop ℕ∞)
    (h : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) :
    IsPhaseSmooth d k h ↔
      ∀ x₀ : UnitAddTorus (Fin d), ContDiff ℝ k
        (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          h (x₀ + toUnitAddTorus p.1) p.2) := Iff.rfl

lemma IsPhaseSmooth.of_le {k₁ k₂ : WithTop ℕ∞}
    {h : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hh : IsPhaseSmooth d k₂ h) (hk : k₁ ≤ k₂) : IsPhaseSmooth d k₁ h :=
  fun x₀ ↦ (hh x₀).of_le hk

lemma IsPhaseSmooth.continuous {k : WithTop ℕ∞}
    {h : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} (hh : IsPhaseSmooth d k h) :
    Continuous (Function.uncurry h) := by
  have hg_cont : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      h (toUnitAddTorus p.1) p.2) := by
    have h0 := (hh 0).continuous
    simpa only [zero_add] using h0
  have hsurj : Function.Surjective
      (toUnitAddTorus : EuclideanSpace ℝ (Fin d) → UnitAddTorus (Fin d)) := fun x ↦
    ⟨WithLp.toLp 2 fun i ↦ Quotient.out (x i), by
      ext i; rw [toUnitAddTorus_apply]; exact Quotient.out_eq (x i)⟩
  have hopen : IsOpenMap (toUnitAddTorus : EuclideanSpace ℝ (Fin d) → UnitAddTorus (Fin d)) := by
    have heq : (toUnitAddTorus : EuclideanSpace ℝ (Fin d) → UnitAddTorus (Fin d)) =
        Pi.map (fun _ : Fin d ↦ (QuotientAddGroup.mk : ℝ → UnitAddCircle)) ∘
          (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin d ↦ ℝ) := by
      ext v i; rw [toUnitAddTorus_apply]; rfl
    rw [heq]
    exact (IsOpenMap.piMap (fun _ ↦ QuotientAddGroup.isOpenMap_coe)
      (.of_forall fun _ ↦ QuotientAddGroup.mk_surjective)).comp
      (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin d ↦ ℝ).toHomeomorph.isOpenMap
  have hsurj2 : Function.Surjective
      (Prod.map (toUnitAddTorus : EuclideanSpace ℝ (Fin d) → UnitAddTorus (Fin d))
        (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))) :=
    hsurj.prodMap Function.surjective_id
  have hopen2 : IsOpenMap
      (Prod.map (toUnitAddTorus : EuclideanSpace ℝ (Fin d) → UnitAddTorus (Fin d))
        (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))) :=
    hopen.prodMap IsOpenMap.id
  rw [continuous_def]; intro s hs
  rw [← hsurj2.image_preimage (Function.uncurry h ⁻¹' s)]
  exact hopen2 _ (hg_cont.isOpen_preimage s hs)

lemma IsPhaseSmooth.add {k : WithTop ℕ∞}
    {f g : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsPhaseSmooth d k f) (hg : IsPhaseSmooth d k g) :
    IsPhaseSmooth d k (f + g) := fun x₀ ↦ (hf x₀).add (hg x₀)

lemma IsPhaseSmooth.sub {k : WithTop ℕ∞}
    {f g : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsPhaseSmooth d k f) (hg : IsPhaseSmooth d k g) :
    IsPhaseSmooth d k (f - g) := fun x₀ ↦ (hf x₀).sub (hg x₀)

lemma IsPhaseSmooth.smul {k : WithTop ℕ∞} (c : ℝ)
    {f : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsPhaseSmooth d k f) : IsPhaseSmooth d k (c • f) :=
  fun x₀ ↦ (hf x₀).const_smul c

lemma IsPhaseSmooth.const {k : WithTop ℕ∞} (c : ℝ) :
    IsPhaseSmooth d k (fun (_ : UnitAddTorus (Fin d)) (_ : EuclideanSpace ℝ (Fin d)) ↦ c) :=
  fun _ ↦ contDiff_const

lemma IsPhaseSmooth.const_mul {k : WithTop ℕ∞}
    {f : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsPhaseSmooth d k f) (c : ℝ) :
    IsPhaseSmooth d k (fun x v ↦ c * f x v) :=
  fun x₀ ↦ contDiff_const.mul (hf x₀)

lemma IsPhaseSmooth.sum {ι : Type*} {k : WithTop ℕ∞} (s : Finset ι)
    (f : ι → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (hf : ∀ i ∈ s, IsPhaseSmooth d k (f i)) :
    IsPhaseSmooth d k (fun x v ↦ ∑ i ∈ s, f i x v) := by
  classical
  induction s using Finset.induction with
  | empty => simpa only [Finset.sum_empty] using IsPhaseSmooth.const (d := d) (k := k) 0
  | @insert a s ha ih =>
    have heq : (fun x v ↦ ∑ i ∈ insert a s, f i x v) =
        f a + fun x v ↦ ∑ i ∈ s, f i x v := by
      ext x v; simp [Finset.sum_insert ha]
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

lemma IsPhaseSmooth.mul {k : WithTop ℕ∞}
    {f g : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsPhaseSmooth d k f) (hg : IsPhaseSmooth d k g) :
    IsPhaseSmooth d k (fun x v ↦ f x v * g x v) := fun x₀ ↦ (hf x₀).mul (hg x₀)

lemma IsPhaseSmooth.fderiv_torus_vel {k : ℕ}
    {h : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hh : IsPhaseSmooth d (k + 1 : ℕ) h) (x₀ : UnitAddTorus (Fin d)) :
    ContDiff ℝ k (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      fderiv ℝ (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        h (x₀ + toUnitAddTorus q.1) q.2) p) :=
  (hh x₀).fderiv_right (m := k) le_rfl

private lemma fderiv_lift_shift {h : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (x₀ : UnitAddTorus (Fin d)) (u v : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        h ((x₀ + toUnitAddTorus u) + toUnitAddTorus q.1) q.2) (0, v) =
      fderiv ℝ (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        h (x₀ + toUnitAddTorus q.1) q.2) (u, v) := by
  have heq : (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        h ((x₀ + toUnitAddTorus u) + toUnitAddTorus q.1) q.2) =
      (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        h (x₀ + toUnitAddTorus q.1) q.2) ∘
        fun q ↦ (u, (0 : EuclideanSpace ℝ (Fin d))) + q := by
    ext q
    simp only [Function.comp_apply, Prod.fst_add, Prod.snd_add, zero_add]
    rw [add_assoc, toUnitAddTorus_add]
  rw [heq]
  have hf := fderiv_comp_add_left (𝕜 := ℝ)
      (f := fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        h (x₀ + toUnitAddTorus q.1) q.2)
      (u, (0 : EuclideanSpace ℝ (Fin d))) (x := ((0 : EuclideanSpace ℝ (Fin d)), v))
  simpa only [Function.comp_def, Prod.mk_add_mk, add_zero, zero_add] using hf

lemma torusDeriv_eq_fderiv {h : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hh : IsPhaseSmooth d 1 h) (i : Fin d) (x₀ : UnitAddTorus (Fin d))
    (u v : EuclideanSpace ℝ (Fin d)) :
    torusDeriv i h (x₀ + toUnitAddTorus u) v =
      fderiv ℝ (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        h (x₀ + toUnitAddTorus q.1) q.2) (u, v) (EuclideanSpace.single i 1, 0) := by
  let x := x₀ + toUnitAddTorus u
  let dir : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
    (EuclideanSpace.single i 1, 0)
  have hdiff : HasFDerivAt
      (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        h (x + toUnitAddTorus q.1) q.2)
      (fderiv ℝ (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        h (x + toUnitAddTorus q.1) q.2) (0, v)) ((0, v) + (0 : ℝ) • dir) := by
    simpa only [zero_smul, add_zero] using
      ((hh x).differentiable one_ne_zero).differentiableAt.hasFDerivAt
  have hline : HasDerivAt (fun s : ℝ ↦ ((0 : EuclideanSpace ℝ (Fin d)), v) + s • dir) dir 0 := by
    simpa only [id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const dir).const_add (0, v)
  have hd : HasDerivAt (fun s : ℝ ↦ h (x + toUnitAddTorus (s • EuclideanSpace.single i 1)) v)
      (fderiv ℝ (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        h (x + toUnitAddTorus q.1) q.2) (0, v) dir) 0 :=
    (hdiff.comp_hasDerivAt 0 hline).congr_of_eventuallyEq (.of_forall fun s ↦ by
      simp [dir])
  rw [torusDeriv_def, hd.deriv, ← fderiv_lift_shift x₀ u v]

lemma velDeriv_eq_fderiv {h : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hh : IsPhaseSmooth d 1 h) (i : Fin d) (x₀ : UnitAddTorus (Fin d))
    (u v : EuclideanSpace ℝ (Fin d)) :
    velDeriv i h (x₀ + toUnitAddTorus u) v =
      fderiv ℝ (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        h (x₀ + toUnitAddTorus q.1) q.2) (u, v) (0, EuclideanSpace.single i 1) := by
  let x := x₀ + toUnitAddTorus u
  let dir : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
    (0, EuclideanSpace.single i 1)
  have hdiff : HasFDerivAt
      (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        h (x + toUnitAddTorus q.1) q.2)
      (fderiv ℝ (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        h (x + toUnitAddTorus q.1) q.2) (0, v)) ((0, v) + (0 : ℝ) • dir) := by
    simpa only [zero_smul, add_zero] using
      ((hh x).differentiable one_ne_zero).differentiableAt.hasFDerivAt
  have hline : HasDerivAt (fun s : ℝ ↦ ((0 : EuclideanSpace ℝ (Fin d)), v) + s • dir) dir 0 := by
    simpa only [id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const dir).const_add (0, v)
  have hd : HasDerivAt (fun s : ℝ ↦ h x (v + s • EuclideanSpace.single i 1))
      (fderiv ℝ (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        h (x + toUnitAddTorus q.1) q.2) (0, v) dir) 0 :=
    (hdiff.comp_hasDerivAt 0 hline).congr_of_eventuallyEq (.of_forall fun s ↦ by
      simp [dir])
  rw [velDeriv_def, hd.deriv, ← fderiv_lift_shift x₀ u v]

lemma IsPhaseSmooth.hasDerivAt_torus {h : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hh : IsPhaseSmooth d 1 h) (i : Fin d) (x : UnitAddTorus (Fin d))
    (v : EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    HasDerivAt (fun r : ℝ ↦ h (x + toUnitAddTorus (r • EuclideanSpace.single i 1)) v)
      (torusDeriv i h (x + toUnitAddTorus (s • EuclideanSpace.single i 1)) v) s := by
  let f : ℝ → ℝ := fun r ↦ h (x + toUnitAddTorus (r • EuclideanSpace.single i 1)) v
  have hf_diff : Differentiable ℝ f := by
    have hcont : ContDiff ℝ 1 (fun u : EuclideanSpace ℝ (Fin d) ↦ h (x + toUnitAddTorus u) v) :=
      (hh x).comp (contDiff_id.prodMk contDiff_const)
    have hline : ContDiff ℝ 1 (fun r : ℝ ↦ r • EuclideanSpace.single i (1 : ℝ)) :=
      contDiff_id.smul contDiff_const
    exact (hcont.comp hline).differentiable one_ne_zero
  have hd : HasDerivAt f (deriv f s) s := (hf_diff s).hasDerivAt
  have hshift :
      deriv f s = torusDeriv i h (x + toUnitAddTorus (s • EuclideanSpace.single i 1)) v := by
    have heq : (fun u : ℝ ↦ f (s + u)) = fun u : ℝ ↦
        h ((x + toUnitAddTorus (s • EuclideanSpace.single i 1)) +
          toUnitAddTorus (u • EuclideanSpace.single i 1)) v := by
      ext u
      dsimp only [f]
      rw [add_smul, toUnitAddTorus_add, add_assoc]
    rw [torusDeriv_def, ← heq]
    have hcomp : HasDerivAt (fun u : ℝ ↦ f (s + u)) (deriv f s) 0 := by
      simpa [Function.comp_def, add_zero] using
        (hf_diff (s + 0)).hasDerivAt.comp 0 ((hasDerivAt_id 0).const_add s)
    exact hcomp.deriv.symm
  rwa [← hshift]

lemma IsPhaseSmooth.hasDerivAt_vel {h : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hh : IsPhaseSmooth d 1 h) (i : Fin d) (x : UnitAddTorus (Fin d))
    (v : EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    HasDerivAt (fun r : ℝ ↦ h x (v + r • EuclideanSpace.single i 1))
      (velDeriv i h x (v + s • EuclideanSpace.single i 1)) s := by
  let f : ℝ → ℝ := fun r ↦ h x (v + r • EuclideanSpace.single i 1)
  have hf_diff : Differentiable ℝ f := by
    have hcont : ContDiff ℝ 1 (fun w : EuclideanSpace ℝ (Fin d) ↦ h x w) := by
      have hc0 : ContDiff ℝ 1 (fun _ : EuclideanSpace ℝ (Fin d) ↦ (0 : EuclideanSpace ℝ (Fin d))) :=
        contDiff_const
      have h0 := (hh x).comp (hc0.prodMk contDiff_id)
      simpa [Function.comp_def] using h0
    have hline : ContDiff ℝ 1 (fun r : ℝ ↦ v + r • EuclideanSpace.single i (1 : ℝ)) :=
      contDiff_const.add (contDiff_id.smul contDiff_const)
    exact (hcont.comp hline).differentiable one_ne_zero
  have hd : HasDerivAt f (deriv f s) s := (hf_diff s).hasDerivAt
  have hshift : deriv f s = velDeriv i h x (v + s • EuclideanSpace.single i 1) := by
    have heq : (fun u : ℝ ↦ f (s + u)) = fun u : ℝ ↦
        h x ((v + s • EuclideanSpace.single i 1) + u • EuclideanSpace.single i 1) := by
      ext u
      dsimp only [f]
      rw [add_smul, add_assoc]
    rw [velDeriv_def, ← heq]
    have hcomp : HasDerivAt (fun u : ℝ ↦ f (s + u)) (deriv f s) 0 := by
      simpa [Function.comp_def, add_zero] using
        (hf_diff (s + 0)).hasDerivAt.comp 0 ((hasDerivAt_id 0).const_add s)
    exact hcomp.deriv.symm
  rwa [← hshift]

lemma IsPhaseSmooth.differentiableAt_torus_line
    {h : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} (hh : IsPhaseSmooth d 1 h)
    (i : Fin d) (x : UnitAddTorus (Fin d)) (v : EuclideanSpace ℝ (Fin d)) :
    DifferentiableAt ℝ
      (fun s : ℝ ↦ h (x + toUnitAddTorus (s • EuclideanSpace.single i 1)) v) 0 := by
  simpa using (hh.hasDerivAt_torus i x v 0).differentiableAt

lemma IsPhaseSmooth.differentiableAt_vel_line
    {h : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} (hh : IsPhaseSmooth d 1 h)
    (i : Fin d) (x : UnitAddTorus (Fin d)) (v : EuclideanSpace ℝ (Fin d)) :
    DifferentiableAt ℝ (fun s : ℝ ↦ h x (v + s • EuclideanSpace.single i 1)) 0 := by
  simpa using (hh.hasDerivAt_vel i x v 0).differentiableAt

lemma IsPhaseSmooth.torusDeriv_smooth {k : ℕ}
    {h : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hh : IsPhaseSmooth d (k + 1 : ℕ) h) (i : Fin d) :
    IsPhaseSmooth d k (torusDeriv i h) := by
  intro x₀
  have h1 : IsPhaseSmooth d 1 h :=
    hh.of_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k))
  have heq : (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        torusDeriv i h (x₀ + toUnitAddTorus p.1) p.2) =
      fun p ↦ fderiv ℝ (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        h (x₀ + toUnitAddTorus q.1) q.2) p (EuclideanSpace.single i 1, 0) :=
    funext fun p ↦ torusDeriv_eq_fderiv h1 i x₀ p.1 p.2
  rw [heq]
  exact (hh.fderiv_torus_vel x₀).clm_apply contDiff_const

lemma IsPhaseSmooth.velDeriv_smooth {k : ℕ}
    {h : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hh : IsPhaseSmooth d (k + 1 : ℕ) h) (i : Fin d) :
    IsPhaseSmooth d k (velDeriv i h) := by
  intro x₀
  have h1 : IsPhaseSmooth d 1 h :=
    hh.of_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k))
  have heq : (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        velDeriv i h (x₀ + toUnitAddTorus p.1) p.2) =
      fun p ↦ fderiv ℝ (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        h (x₀ + toUnitAddTorus q.1) q.2) p (0, EuclideanSpace.single i 1) :=
    funext fun p ↦ velDeriv_eq_fderiv h1 i x₀ p.1 p.2
  rw [heq]
  exact (hh.fderiv_torus_vel x₀).clm_apply contDiff_const

lemma torusDeriv_add {f g : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsPhaseSmooth d 1 f) (hg : IsPhaseSmooth d 1 g) (i : Fin d) :
    torusDeriv i (f + g) = torusDeriv i f + torusDeriv i g := by
  ext x v; simp only [torusDeriv_def, Pi.add_apply]
  exact deriv_add (hf.differentiableAt_torus_line i x v) (hg.differentiableAt_torus_line i x v)

lemma torusDeriv_sub {f g : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsPhaseSmooth d 1 f) (hg : IsPhaseSmooth d 1 g) (i : Fin d) :
    torusDeriv i (f - g) = torusDeriv i f - torusDeriv i g := by
  ext x v; simp only [torusDeriv_def, Pi.sub_apply]
  exact deriv_sub (hf.differentiableAt_torus_line i x v) (hg.differentiableAt_torus_line i x v)

lemma torusDeriv_const_mul (c : ℝ)
    (f : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin d) :
    torusDeriv i (fun x v ↦ c * f x v) = fun x v ↦ c * torusDeriv i f x v := by
  ext x v; simp only [torusDeriv_def, deriv_const_mul_field]

lemma torusDeriv_mul {f g : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsPhaseSmooth d 1 f) (hg : IsPhaseSmooth d 1 g) (i : Fin d) :
    torusDeriv i (fun x v ↦ f x v * g x v) =
      fun x v ↦ torusDeriv i f x v * g x v + f x v * torusDeriv i g x v := by
  ext x v; simp only [torusDeriv_def]
  simpa only [zero_smul, toUnitAddTorus_zero, add_zero] using
    deriv_fun_mul (hf.differentiableAt_torus_line i x v) (hg.differentiableAt_torus_line i x v)

lemma velDeriv_add {f g : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsPhaseSmooth d 1 f) (hg : IsPhaseSmooth d 1 g) (i : Fin d) :
    velDeriv i (f + g) = velDeriv i f + velDeriv i g := by
  ext x v; simp only [velDeriv_def, Pi.add_apply]
  exact deriv_add (hf.differentiableAt_vel_line i x v) (hg.differentiableAt_vel_line i x v)

lemma velDeriv_sub {f g : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsPhaseSmooth d 1 f) (hg : IsPhaseSmooth d 1 g) (i : Fin d) :
    velDeriv i (f - g) = velDeriv i f - velDeriv i g := by
  ext x v; simp only [velDeriv_def, Pi.sub_apply]
  exact deriv_sub (hf.differentiableAt_vel_line i x v) (hg.differentiableAt_vel_line i x v)

lemma velDeriv_const_mul (c : ℝ)
    (f : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin d) :
    velDeriv i (fun x v ↦ c * f x v) = fun x v ↦ c * velDeriv i f x v := by
  ext x v; simp only [velDeriv_def, deriv_const_mul_field]

lemma velDeriv_mul {f g : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsPhaseSmooth d 1 f) (hg : IsPhaseSmooth d 1 g) (i : Fin d) :
    velDeriv i (fun x v ↦ f x v * g x v) =
      fun x v ↦ velDeriv i f x v * g x v + f x v * velDeriv i g x v := by
  ext x v; simp only [velDeriv_def]
  simpa only [zero_smul, add_zero] using
    deriv_fun_mul (hf.differentiableAt_vel_line i x v) (hg.differentiableAt_vel_line i x v)

private lemma dir_deriv_comm_of_contDiff2
    {g : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : ContDiff ℝ (2 : ℕ) g) (p w₁ w₂ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fun q ↦ fderiv ℝ g q w₁) p w₂ = fderiv ℝ (fun q ↦ fderiv ℝ g q w₂) p w₁ := by
  have hd1 : DifferentiableAt ℝ (fderiv ℝ g) p :=
    (hg.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero |>.differentiableAt
  have h1 : fderiv ℝ (fun q ↦ fderiv ℝ g q w₁) p w₂ = fderiv ℝ (fderiv ℝ g) p w₂ w₁ := by
    rw [fderiv_clm_apply hd1 (differentiableAt_const w₁)]
    simp
  have h2 : fderiv ℝ (fun q ↦ fderiv ℝ g q w₂) p w₁ = fderiv ℝ (fderiv ℝ g) p w₁ w₂ := by
    rw [fderiv_clm_apply hd1 (differentiableAt_const w₂)]
    simp
  rw [h1, h2]
  exact ((hg.contDiffAt.isSymmSndFDerivAt (by norm_num)).eq w₂ w₁)

lemma torusDeriv_comm {h : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hh : IsPhaseSmooth d (2 : ℕ) h) (i j : Fin d) :
    torusDeriv i (torusDeriv j h) = torusDeriv j (torusDeriv i h) := by
  ext x v
  have hh1 : IsPhaseSmooth d (1 : ℕ) h := hh.of_le (by norm_num)
  have htj : IsPhaseSmooth d (1 : ℕ) (torusDeriv j h) := hh.torusDeriv_smooth (k := 1) j
  have hti : IsPhaseSmooth d (1 : ℕ) (torusDeriv i h) := hh.torusDeriv_smooth (k := 1) i
  have hL := torusDeriv_eq_fderiv htj i x 0 v
  have hR := torusDeriv_eq_fderiv hti j x 0 v
  simp only [toUnitAddTorus_zero, add_zero] at hL hR
  rw [hL, hR]
  have heq_j : (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        torusDeriv j h (x + toUnitAddTorus q.1) q.2) =
      fun q ↦ fderiv ℝ (fun r ↦ h (x + toUnitAddTorus r.1) r.2) q
        (EuclideanSpace.single j 1, 0) :=
    funext fun q ↦ torusDeriv_eq_fderiv hh1 j x q.1 q.2
  have heq_i : (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        torusDeriv i h (x + toUnitAddTorus q.1) q.2) =
      fun q ↦ fderiv ℝ (fun r ↦ h (x + toUnitAddTorus r.1) r.2) q
        (EuclideanSpace.single i 1, 0) :=
    funext fun q ↦ torusDeriv_eq_fderiv hh1 i x q.1 q.2
  rw [heq_j, heq_i]
  exact dir_deriv_comm_of_contDiff2 (hh x) (0, v)
    (EuclideanSpace.single j 1, 0) (EuclideanSpace.single i 1, 0)

lemma velDeriv_comm {h : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hh : IsPhaseSmooth d (2 : ℕ) h) (i j : Fin d) :
    velDeriv i (velDeriv j h) = velDeriv j (velDeriv i h) := by
  ext x v
  have hh1 : IsPhaseSmooth d (1 : ℕ) h := hh.of_le (by norm_num)
  have hvj : IsPhaseSmooth d (1 : ℕ) (velDeriv j h) := hh.velDeriv_smooth (k := 1) j
  have hvi : IsPhaseSmooth d (1 : ℕ) (velDeriv i h) := hh.velDeriv_smooth (k := 1) i
  have hL := velDeriv_eq_fderiv hvj i x 0 v
  have hR := velDeriv_eq_fderiv hvi j x 0 v
  simp only [toUnitAddTorus_zero, add_zero] at hL hR
  rw [hL, hR]
  have heq_j : (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        velDeriv j h (x + toUnitAddTorus q.1) q.2) =
      fun q ↦ fderiv ℝ (fun r ↦ h (x + toUnitAddTorus r.1) r.2) q
        (0, EuclideanSpace.single j 1) :=
    funext fun q ↦ velDeriv_eq_fderiv hh1 j x q.1 q.2
  have heq_i : (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        velDeriv i h (x + toUnitAddTorus q.1) q.2) =
      fun q ↦ fderiv ℝ (fun r ↦ h (x + toUnitAddTorus r.1) r.2) q
        (0, EuclideanSpace.single i 1) :=
    funext fun q ↦ velDeriv_eq_fderiv hh1 i x q.1 q.2
  rw [heq_j, heq_i]
  exact dir_deriv_comm_of_contDiff2 (hh x) (0, v)
    (0, EuclideanSpace.single j 1) (0, EuclideanSpace.single i 1)

lemma torusDeriv_velDeriv_comm {h : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hh : IsPhaseSmooth d (2 : ℕ) h) (i j : Fin d) :
    torusDeriv i (velDeriv j h) = velDeriv j (torusDeriv i h) := by
  ext x v
  have hh1 : IsPhaseSmooth d (1 : ℕ) h := hh.of_le (by norm_num)
  have hvj : IsPhaseSmooth d (1 : ℕ) (velDeriv j h) := hh.velDeriv_smooth (k := 1) j
  have hti : IsPhaseSmooth d (1 : ℕ) (torusDeriv i h) := hh.torusDeriv_smooth (k := 1) i
  have hL := torusDeriv_eq_fderiv hvj i x 0 v
  have hR := velDeriv_eq_fderiv hti j x 0 v
  simp only [toUnitAddTorus_zero, add_zero] at hL hR
  rw [hL, hR]
  have heq_j : (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        velDeriv j h (x + toUnitAddTorus q.1) q.2) =
      fun q ↦ fderiv ℝ (fun r ↦ h (x + toUnitAddTorus r.1) r.2) q
        (0, EuclideanSpace.single j 1) :=
    funext fun q ↦ velDeriv_eq_fderiv hh1 j x q.1 q.2
  have heq_i : (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        torusDeriv i h (x + toUnitAddTorus q.1) q.2) =
      fun q ↦ fderiv ℝ (fun r ↦ h (x + toUnitAddTorus r.1) r.2) q
        (EuclideanSpace.single i 1, 0) :=
    funext fun q ↦ torusDeriv_eq_fderiv hh1 i x q.1 q.2
  rw [heq_j, heq_i]
  exact dir_deriv_comm_of_contDiff2 (hh x) (0, v)
    (0, EuclideanSpace.single j 1) (EuclideanSpace.single i 1, 0)

end PhaseDerivCalculus

/-! ### Section 2: Unfolding `phasePartialDeriv` and the Transport Commutator -/

section PhasePartialDerivUnfolding

variable {d : ℕ}

private lemma iterate_smooth {k : ℕ}
    (T : (UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) →
      UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (hT : ∀ r g, IsPhaseSmooth d (r + 1 : ℕ) g → IsPhaseSmooth d r (T g)) :
    ∀ (a : ℕ) (g : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ),
      IsPhaseSmooth d (k + a : ℕ) g → IsPhaseSmooth d k (T^[a] g)
  | 0, _, hg => by simpa using hg
  | a + 1, g, hg => by
    rw [Function.iterate_succ_apply']
    exact hT k _ (iterate_smooth (k := k + 1) T hT a g
      (hg.of_le (by exact_mod_cast (by omega : (k + 1) + a ≤ k + (a + 1)))))

private lemma foldr_torus_smooth {k : ℕ} :
    ∀ (n : ℕ) (m : Fin n → ℕ)
      (D : Fin n → (UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) →
        UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
      {h : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ},
      (∀ (r : ℕ) (i : Fin n) (g), IsPhaseSmooth d (r + 1 : ℕ) g →
        IsPhaseSmooth d r (D i g)) →
      IsPhaseSmooth d (k + ∑ i : Fin n, m i : ℕ) h →
      IsPhaseSmooth d k (Fin.foldr n (fun i g ↦ (D i)^[m i] g) h)
  | 0, _, _, _, _, hh => by simpa using hh
  | n + 1, m, D, h, hD, hh => by
    rw [Fin.foldr_succ]
    have hsum : ∑ i : Fin (n + 1), m i = m 0 + ∑ i : Fin n, m i.succ := Fin.sum_univ_succ m
    have hh' : IsPhaseSmooth d ((k + m 0) + ∑ i : Fin n, m i.succ : ℕ) h :=
      hh.of_le (by exact_mod_cast by rw [hsum]; omega)
    have ih := foldr_torus_smooth (k := k + m 0) n (fun i ↦ m i.succ) (fun i ↦ D i.succ)
      (fun r i g hg ↦ hD r i.succ g hg) hh'
    exact iterate_smooth (D 0) (fun r g hg ↦ hD r 0 g hg) (m 0) _ ih

lemma phasePartialDeriv_eq_foldr (α β : Fin d → ℕ)
    (h : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) :
    phasePartialDeriv α β h =
      Fin.foldr d (fun i g ↦ (torusDeriv i)^[α i] g)
        (Fin.foldr d (fun i g ↦ (velDeriv i)^[β i] g) h) := rfl

lemma IsPhaseSmooth.phasePartialDeriv_smooth {k : ℕ} (α β : Fin d → ℕ)
    {h : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hh : IsPhaseSmooth d (k + ∑ i, α i + ∑ i, β i : ℕ) h) :
    IsPhaseSmooth d k (phasePartialDeriv α β h) := by
  rw [phasePartialDeriv_eq_foldr]
  have hv := foldr_torus_smooth (k := k + ∑ i, α i) d β velDeriv
    (fun r i g hg ↦ hg.velDeriv_smooth i) (hh.of_le (by exact_mod_cast by omega))
  exact foldr_torus_smooth (k := k) d α torusDeriv
    (fun r i g hg ↦ hg.torusDeriv_smooth i) hv

private lemma torusDeriv_iterate_torusDeriv {i j : Fin d} :
    ∀ (a : ℕ) {h : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ},
      IsPhaseSmooth d (a + 2 : ℕ) h →
      torusDeriv i ((torusDeriv j)^[a] h) = (torusDeriv j)^[a] (torusDeriv i h)
  | 0, _, _ => rfl
  | a + 1, h, hh => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have ha_smooth : IsPhaseSmooth d 2 ((torusDeriv j)^[a] h) :=
      iterate_smooth (torusDeriv j) (fun q g hg ↦ hg.torusDeriv_smooth j) a h
        (hh.of_le (by exact_mod_cast by omega))
    rw [torusDeriv_comm ha_smooth i j]
    congr 1
    exact torusDeriv_iterate_torusDeriv a (hh.of_le (by exact_mod_cast by omega))

private lemma torusDeriv_foldr_torus {i : Fin d} :
    ∀ (n : ℕ) (m : Fin n → ℕ) (idx : Fin n → Fin d)
      {h : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ},
      IsPhaseSmooth d (∑ k : Fin n, m k + 2 : ℕ) h →
      torusDeriv i (Fin.foldr n (fun k g ↦ (torusDeriv (idx k))^[m k] g) h) =
        Fin.foldr n (fun k g ↦ (torusDeriv (idx k))^[m k] g) (torusDeriv i h)
  | 0, _, _, _, _ => rfl
  | n + 1, m, idx, h, hh => by
    rw [Fin.foldr_succ, Fin.foldr_succ]
    have hsum : ∑ k : Fin (n + 1), m k = m 0 + ∑ k : Fin n, m k.succ := Fin.sum_univ_succ m
    have hh1 : IsPhaseSmooth d (∑ k : Fin n, m k.succ + 2 : ℕ) h :=
      hh.of_le (by exact_mod_cast by rw [hsum]; omega)
    have hfold_sm : IsPhaseSmooth d (m 0 + 2 : ℕ)
        (Fin.foldr n (fun k g ↦ (torusDeriv (idx k.succ))^[m k.succ] g) h) := by
      have h' : IsPhaseSmooth d ((m 0 + 2) + ∑ k : Fin n, m k.succ : ℕ) h :=
        hh.of_le (by exact_mod_cast by rw [hsum]; omega)
      exact foldr_torus_smooth (k := m 0 + 2) n (fun k ↦ m k.succ)
        (fun k ↦ torusDeriv (idx k.succ)) (fun r k g hg ↦ hg.torusDeriv_smooth (idx k.succ)) h'
    rw [torusDeriv_iterate_torusDeriv (m 0) hfold_sm,
      torusDeriv_foldr_torus n (fun k ↦ m k.succ) (fun k ↦ idx k.succ) hh1]

private lemma velDeriv_iterate_velDeriv {i j : Fin d} :
    ∀ (a : ℕ) {h : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ},
      IsPhaseSmooth d (a + 2 : ℕ) h →
      velDeriv i ((velDeriv j)^[a] h) = (velDeriv j)^[a] (velDeriv i h)
  | 0, _, _ => rfl
  | a + 1, h, hh => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have ha_smooth : IsPhaseSmooth d 2 ((velDeriv j)^[a] h) :=
      iterate_smooth (velDeriv j) (fun q g hg ↦ hg.velDeriv_smooth j) a h
        (hh.of_le (by exact_mod_cast by omega))
    rw [velDeriv_comm ha_smooth i j]
    congr 1
    exact velDeriv_iterate_velDeriv a (hh.of_le (by exact_mod_cast by omega))

private lemma velDeriv_foldr_vel {i : Fin d} :
    ∀ (n : ℕ) (m : Fin n → ℕ) (idx : Fin n → Fin d)
      {h : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ},
      IsPhaseSmooth d (∑ k : Fin n, m k + 2 : ℕ) h →
      velDeriv i (Fin.foldr n (fun k g ↦ (velDeriv (idx k))^[m k] g) h) =
        Fin.foldr n (fun k g ↦ (velDeriv (idx k))^[m k] g) (velDeriv i h)
  | 0, _, _, _, _ => rfl
  | n + 1, m, idx, h, hh => by
    rw [Fin.foldr_succ, Fin.foldr_succ]
    have hsum : ∑ k : Fin (n + 1), m k = m 0 + ∑ k : Fin n, m k.succ := Fin.sum_univ_succ m
    have hh1 : IsPhaseSmooth d (∑ k : Fin n, m k.succ + 2 : ℕ) h :=
      hh.of_le (by exact_mod_cast by rw [hsum]; omega)
    have hfold_sm : IsPhaseSmooth d (m 0 + 2 : ℕ)
        (Fin.foldr n (fun k g ↦ (velDeriv (idx k.succ))^[m k.succ] g) h) := by
      have h' : IsPhaseSmooth d ((m 0 + 2) + ∑ k : Fin n, m k.succ : ℕ) h :=
        hh.of_le (by exact_mod_cast by rw [hsum]; omega)
      exact foldr_torus_smooth (k := m 0 + 2) n (fun k ↦ m k.succ)
        (fun k ↦ velDeriv (idx k.succ)) (fun r k g hg ↦ hg.velDeriv_smooth (idx k.succ)) h'
    rw [velDeriv_iterate_velDeriv (m 0) hfold_sm,
      velDeriv_foldr_vel n (fun k ↦ m k.succ) (fun k ↦ idx k.succ) hh1]

private lemma velDeriv_iterate_torusDeriv {i j : Fin d} :
    ∀ (a : ℕ) {h : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ},
      IsPhaseSmooth d (a + 2 : ℕ) h →
      velDeriv i ((torusDeriv j)^[a] h) = (torusDeriv j)^[a] (velDeriv i h)
  | 0, _, _ => rfl
  | a + 1, h, hh => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have ha_smooth : IsPhaseSmooth d 2 ((torusDeriv j)^[a] h) :=
      iterate_smooth (torusDeriv j) (fun q g hg ↦ hg.torusDeriv_smooth j) a h
        (hh.of_le (by exact_mod_cast by omega))
    rw [← torusDeriv_velDeriv_comm ha_smooth j i]
    congr 1
    exact velDeriv_iterate_torusDeriv a (hh.of_le (by exact_mod_cast by omega))

private lemma velDeriv_foldr_torus {i : Fin d} :
    ∀ (n : ℕ) (m : Fin n → ℕ) (idx : Fin n → Fin d)
      {h : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ},
      IsPhaseSmooth d (∑ k : Fin n, m k + 2 : ℕ) h →
      velDeriv i (Fin.foldr n (fun k g ↦ (torusDeriv (idx k))^[m k] g) h) =
        Fin.foldr n (fun k g ↦ (torusDeriv (idx k))^[m k] g) (velDeriv i h)
  | 0, _, _, _, _ => rfl
  | n + 1, m, idx, h, hh => by
    rw [Fin.foldr_succ, Fin.foldr_succ]
    have hsum : ∑ k : Fin (n + 1), m k = m 0 + ∑ k : Fin n, m k.succ := Fin.sum_univ_succ m
    have hh1 : IsPhaseSmooth d (∑ k : Fin n, m k.succ + 2 : ℕ) h :=
      hh.of_le (by exact_mod_cast by rw [hsum]; omega)
    have hfold_sm : IsPhaseSmooth d (m 0 + 2 : ℕ)
        (Fin.foldr n (fun k g ↦ (torusDeriv (idx k.succ))^[m k.succ] g) h) := by
      have h' : IsPhaseSmooth d ((m 0 + 2) + ∑ k : Fin n, m k.succ : ℕ) h :=
        hh.of_le (by exact_mod_cast by rw [hsum]; omega)
      exact foldr_torus_smooth (k := m 0 + 2) n (fun k ↦ m k.succ)
        (fun k ↦ torusDeriv (idx k.succ)) (fun r k g hg ↦ hg.torusDeriv_smooth (idx k.succ)) h'
    rw [velDeriv_iterate_torusDeriv (m 0) hfold_sm,
      velDeriv_foldr_torus n (fun k ↦ m k.succ) (fun k ↦ idx k.succ) hh1]

private lemma foldr_congr_fn {A : Type*} :
    ∀ (n : ℕ) (F₁ F₂ : Fin n → A → A) (h : A),
      (∀ k a, F₁ k a = F₂ k a) →
      Fin.foldr n F₁ h = Fin.foldr n F₂ h
  | 0, _, _, _, _ => rfl
  | n + 1, F₁, F₂, h, hF => by
    rw [Fin.foldr_succ, Fin.foldr_succ,
      foldr_congr_fn n (fun k ↦ F₁ k.succ) (fun k ↦ F₂ k.succ) h (fun k ↦ hF k.succ),
      hF 0]

private lemma foldr_add_single_gen
    {D : Fin d → (UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) →
      UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hcomm : ∀ (n : ℕ) (m : Fin n → ℕ) (idx : Fin n → Fin d) (j : Fin d)
      (g : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ),
      IsPhaseSmooth d (∑ k : Fin n, m k + 2 : ℕ) g →
      D j (Fin.foldr n (fun k r ↦ (D (idx k))^[m k] r) g) =
        Fin.foldr n (fun k r ↦ (D (idx k))^[m k] r) (D j g))
    (hsmooth : ∀ (r : ℕ) (j : Fin d) (g), IsPhaseSmooth d (r + 1 : ℕ) g →
      IsPhaseSmooth d r (D j g)) :
    ∀ (n : ℕ) (m : Fin n → ℕ) (idx : Fin n → Fin d) (k₀ : Fin n)
      (g : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ),
      IsPhaseSmooth d (∑ k : Fin n, m k + 2 : ℕ) g →
      Fin.foldr n (fun k r ↦ (D (idx k))^[m k + if k = k₀ then 1 else 0] r) g =
        D (idx k₀) (Fin.foldr n (fun k r ↦ (D (idx k))^[m k] r) g)
  | 0, _, _, k₀, _, _ => k₀.elim0
  | n + 1, m, idx, k₀, g, hg => by
    rw [Fin.foldr_succ, Fin.foldr_succ]
    have hsum : ∑ k : Fin (n + 1), m k = m 0 + ∑ k : Fin n, m k.succ := Fin.sum_univ_succ m
    refine Fin.cases ?_ ?_ k₀
    · simp only [↓reduceIte, Function.iterate_succ_apply']
      have heq0 : Fin.foldr n (fun k r ↦
          (D (idx k.succ))^[m k.succ + if k.succ = 0 then 1 else 0] r) g =
          Fin.foldr n (fun k r ↦ (D (idx k.succ))^[m k.succ] r) g :=
        foldr_congr_fn n _ _ g fun k _ ↦ by simp [Fin.succ_ne_zero]
      rw [heq0]
    · intro k₀'
      simp only [(Fin.succ_ne_zero k₀').symm, ↓reduceIte, add_zero]
      have hg_sub : IsPhaseSmooth d (∑ k : Fin n, m k.succ + 2 : ℕ) g :=
        hg.of_le (by exact_mod_cast by rw [hsum]; omega)
      have ih := foldr_add_single_gen hcomm hsmooth n (fun k ↦ m k.succ)
        (fun k ↦ idx k.succ) k₀' g hg_sub
      have heq_sub : Fin.foldr n (fun k r ↦
          (D (idx k.succ))^[m k.succ + if k.succ = k₀'.succ then 1 else 0] r) g =
          Fin.foldr n (fun k r ↦
          (D (idx k.succ))^[m k.succ + if k = k₀' then 1 else 0] r) g :=
        foldr_congr_fn n _ _ g fun k _ ↦ by simp [Fin.succ_inj]
      rw [heq_sub, ih]
      have hg_fold : IsPhaseSmooth d (m 0 + 2 : ℕ)
          (Fin.foldr n (fun k r ↦ (D (idx k.succ))^[m k.succ] r) g) := by
        have h' : IsPhaseSmooth d ((m 0 + 2) + ∑ k : Fin n, m k.succ : ℕ) g :=
          hg.of_le (by exact_mod_cast by rw [hsum]; omega)
        exact foldr_torus_smooth (k := m 0 + 2) n (fun k ↦ m k.succ)
          (fun k ↦ D (idx k.succ)) (fun r k ↦ hsmooth r (idx k.succ)) h'
      exact (hcomm 1 (fun _ ↦ m 0) (fun _ ↦ idx 0) (idx k₀'.succ) _
        (by simpa using hg_fold)).symm

lemma phasePartialDeriv_add_single_left (α β : Fin d → ℕ) (i : Fin d)
    {h : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hh : IsPhaseSmooth d (∑ k, α k + ∑ k, β k + 2 : ℕ) h) :
    phasePartialDeriv (α + Pi.single i 1) β h = torusDeriv i (phasePartialDeriv α β h) := by
  let α' : Fin d → ℕ := α + Pi.single i 1
  change phasePartialDeriv α' β h = _
  rw [phasePartialDeriv_eq_foldr, phasePartialDeriv_eq_foldr]
  have htor_eq1 : (fun k g ↦ (torusDeriv k)^[α' k] g) =
      fun k g ↦ (torusDeriv k)^[α k + if k = i then 1 else 0] g := by
    ext k g x v
    dsimp only [α']
    rw [Pi.add_apply, Pi.single_apply, eq_comm]
  rw [htor_eq1]
  have hv : IsPhaseSmooth d (∑ k, α k + 2 : ℕ)
      (Fin.foldr d (fun k g ↦ (velDeriv k)^[β k] g) h) :=
    foldr_torus_smooth (k := ∑ k, α k + 2) d β velDeriv (fun r k g hg ↦ hg.velDeriv_smooth k)
      (hh.of_le (by exact_mod_cast by omega))
  exact foldr_add_single_gen
    (D := torusDeriv) (fun n m idx j g hg ↦ torusDeriv_foldr_torus n m idx hg)
    (fun r j g hg ↦ hg.torusDeriv_smooth j) d α id i _ hv

lemma phasePartialDeriv_add_single_right (α β : Fin d → ℕ) (i : Fin d)
    {h : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hh : IsPhaseSmooth d (∑ k, α k + ∑ k, β k + 2 : ℕ) h) :
    phasePartialDeriv α (β + Pi.single i 1) h = velDeriv i (phasePartialDeriv α β h) := by
  let β' : Fin d → ℕ := β + Pi.single i 1
  change phasePartialDeriv α β' h = _
  rw [phasePartialDeriv_eq_foldr, phasePartialDeriv_eq_foldr]
  have hvel_eq1 : (fun k g ↦ (velDeriv k)^[β' k] g) =
      fun k g ↦ (velDeriv k)^[β k + if k = i then 1 else 0] g := by
    ext k g x v
    dsimp only [β']
    rw [Pi.add_apply, Pi.single_apply, eq_comm]
  rw [hvel_eq1]
  have hgen := foldr_add_single_gen
    (D := velDeriv) (fun n m idx j g hg ↦ velDeriv_foldr_vel n m idx hg)
    (fun r j g hg ↦ hg.velDeriv_smooth j) d β id i h
    (hh.of_le (by exact_mod_cast by omega))
  dsimp only [id_eq] at hgen
  rw [hgen]
  have hv : IsPhaseSmooth d (∑ k, α k + 2 : ℕ)
      (Fin.foldr d (fun k g ↦ (velDeriv k)^[β k] g) h) :=
    foldr_torus_smooth (k := ∑ k, α k + 2) d β velDeriv (fun r k g hg ↦ hg.velDeriv_smooth k)
      (hh.of_le (by exact_mod_cast by omega))
  exact (velDeriv_foldr_torus d α id hv).symm

lemma IsPhaseSmooth.coord_proj {k : WithTop ℕ∞} (i : Fin d) :
    IsPhaseSmooth d k (fun _ (v : EuclideanSpace ℝ (Fin d)) ↦ v i) := fun _ ↦
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i).comp
    ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).toContinuousLinearMap.comp
      (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin d))
        (EuclideanSpace ℝ (Fin d))))).contDiff.of_le le_top

private lemma iterate_add {k : ℕ}
    (T : (UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) →
      UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (hT : ∀ r g, IsPhaseSmooth d (r + 1 : ℕ) g → IsPhaseSmooth d r (T g))
    (hT_add : ∀ g₁ g₂, IsPhaseSmooth d 1 g₁ → IsPhaseSmooth d 1 g₂ →
      T (g₁ + g₂) = T g₁ + T g₂) :
    ∀ (a : ℕ) (g₁ g₂ : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ),
      IsPhaseSmooth d (k + a : ℕ) g₁ → IsPhaseSmooth d (k + a : ℕ) g₂ →
      T^[a] (g₁ + g₂) = T^[a] g₁ + T^[a] g₂
  | 0, _, _, _, _ => rfl
  | a + 1, g₁, g₂, hg₁, hg₂ => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply']
    have hg₁' : IsPhaseSmooth d ((k + 1) + a : ℕ) g₁ :=
      hg₁.of_le (by exact_mod_cast by omega)
    have hg₂' : IsPhaseSmooth d ((k + 1) + a : ℕ) g₂ :=
      hg₂.of_le (by exact_mod_cast by omega)
    rw [iterate_add (k := k + 1) T hT hT_add a g₁ g₂ hg₁' hg₂']
    exact hT_add _ _
      ((iterate_smooth (k := k + 1) T hT a g₁ hg₁').of_le (by exact_mod_cast by omega))
      ((iterate_smooth (k := k + 1) T hT a g₂ hg₂').of_le (by exact_mod_cast by omega))

private lemma foldr_add {k : ℕ}
    (D : Fin d → (UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) →
      UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (hD : ∀ r i g, IsPhaseSmooth d (r + 1 : ℕ) g → IsPhaseSmooth d r (D i g))
    (hD_add : ∀ i g₁ g₂, IsPhaseSmooth d 1 g₁ → IsPhaseSmooth d 1 g₂ →
      D i (g₁ + g₂) = D i g₁ + D i g₂) :
    ∀ (n : ℕ) (m : Fin n → ℕ) (idx : Fin n → Fin d)
      (g₁ g₂ : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ),
      IsPhaseSmooth d (k + ∑ i, m i : ℕ) g₁ →
      IsPhaseSmooth d (k + ∑ i, m i : ℕ) g₂ →
      Fin.foldr n (fun i g ↦ (D (idx i))^[m i] g) (g₁ + g₂) =
        Fin.foldr n (fun i g ↦ (D (idx i))^[m i] g) g₁ +
        Fin.foldr n (fun i g ↦ (D (idx i))^[m i] g) g₂
  | 0, _, _, _, _, _, _ => rfl
  | n + 1, m, idx, g₁, g₂, hg₁, hg₂ => by
    rw [Fin.foldr_succ, Fin.foldr_succ, Fin.foldr_succ]
    have hsum : ∑ i : Fin (n + 1), m i = m 0 + ∑ i : Fin n, m i.succ := Fin.sum_univ_succ m
    have hg₁' : IsPhaseSmooth d ((k + m 0) + ∑ i : Fin n, m i.succ : ℕ) g₁ :=
      hg₁.of_le (by exact_mod_cast by rw [hsum]; omega)
    have hg₂' : IsPhaseSmooth d ((k + m 0) + ∑ i : Fin n, m i.succ : ℕ) g₂ :=
      hg₂.of_le (by exact_mod_cast by rw [hsum]; omega)
    rw [foldr_add (k := k + m 0) D hD hD_add n (fun i ↦ m i.succ) (fun i ↦ idx i.succ)
      g₁ g₂ hg₁' hg₂']
    have hf₁ : IsPhaseSmooth d (k + m 0 : ℕ)
        (Fin.foldr n (fun i g ↦ (D (idx i.succ))^[m i.succ] g) g₁) :=
      foldr_torus_smooth (k := k + m 0) n (fun i ↦ m i.succ) (fun i ↦ D (idx i.succ))
        (fun r i g hg ↦ hD r (idx i.succ) g hg) hg₁'
    have hf₂ : IsPhaseSmooth d (k + m 0 : ℕ)
        (Fin.foldr n (fun i g ↦ (D (idx i.succ))^[m i.succ] g) g₂) :=
      foldr_torus_smooth (k := k + m 0) n (fun i ↦ m i.succ) (fun i ↦ D (idx i.succ))
        (fun r i g hg ↦ hD r (idx i.succ) g hg) hg₂'
    exact iterate_add (D (idx 0)) (fun r g hg ↦ hD r (idx 0) g hg) (hD_add (idx 0))
      (m 0) _ _ hf₁ hf₂

private lemma iterate_const_mul
    (T : (UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) →
      UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (hT_mul : ∀ (c : ℝ) g, T (fun x v ↦ c * g x v) = fun x v ↦ c * T g x v) (c : ℝ) :
    ∀ (a : ℕ) (g : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ),
      T^[a] (fun x v ↦ c * g x v) = fun x v ↦ c * T^[a] g x v
  | 0, _ => rfl
  | a + 1, g => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      iterate_const_mul T hT_mul c a g, hT_mul]

private lemma foldr_const_mul
    (D : Fin d → (UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) →
      UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (hD_mul : ∀ (i : Fin d) (c : ℝ) g, D i (fun x v ↦ c * g x v) = fun x v ↦ c * D i g x v)
    (c : ℝ) :
    ∀ (n : ℕ) (m : Fin n → ℕ) (idx : Fin n → Fin d)
      (g : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ),
      Fin.foldr n (fun i g ↦ (D (idx i))^[m i] g) (fun x v ↦ c * g x v) =
        fun x v ↦ c * Fin.foldr n (fun i g ↦ (D (idx i))^[m i] g) g x v
  | 0, _, _, _ => rfl
  | n + 1, m, idx, g => by
    rw [Fin.foldr_succ, Fin.foldr_succ,
      foldr_const_mul D hD_mul c n (fun i ↦ m i.succ) (fun i ↦ idx i.succ) g,
      iterate_const_mul (D (idx 0)) (hD_mul (idx 0)) c (m 0)]

lemma phasePartialDeriv_add (α β : Fin d → ℕ)
    {h₁ h₂ : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hh₁ : IsPhaseSmooth d (∑ k, α k + ∑ k, β k : ℕ) h₁)
    (hh₂ : IsPhaseSmooth d (∑ k, α k + ∑ k, β k : ℕ) h₂) :
    phasePartialDeriv α β (h₁ + h₂) = phasePartialDeriv α β h₁ + phasePartialDeriv α β h₂ := by
  rw [phasePartialDeriv_eq_foldr, phasePartialDeriv_eq_foldr, phasePartialDeriv_eq_foldr]
  have hvel := foldr_add (k := ∑ k, α k) velDeriv (fun r i g hg ↦ hg.velDeriv_smooth i)
    (fun i g₁ g₂ hf hg ↦ velDeriv_add hf hg i) d β id h₁ h₂ hh₁ hh₂
  dsimp only [id_eq] at hvel
  rw [hvel]
  have hv₁ : IsPhaseSmooth d (∑ k, α k : ℕ)
      (Fin.foldr d (fun i g ↦ (velDeriv i)^[β i] g) h₁) :=
    foldr_torus_smooth (k := ∑ k, α k) d β velDeriv (fun r i g hg ↦ hg.velDeriv_smooth i) hh₁
  have hv₂ : IsPhaseSmooth d (∑ k, α k : ℕ)
      (Fin.foldr d (fun i g ↦ (velDeriv i)^[β i] g) h₂) :=
    foldr_torus_smooth (k := ∑ k, α k) d β velDeriv (fun r i g hg ↦ hg.velDeriv_smooth i) hh₂
  simpa only [id_eq] using foldr_add (k := 0) torusDeriv (fun r i g hg ↦ hg.torusDeriv_smooth i)
    (fun i g₁ g₂ hf hg ↦ torusDeriv_add hf hg i) d α id _ _
    (by simpa using hv₁) (by simpa using hv₂)

lemma phasePartialDeriv_sub (α β : Fin d → ℕ)
    {h₁ h₂ : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hh₁ : IsPhaseSmooth d (∑ k, α k + ∑ k, β k : ℕ) h₁)
    (hh₂ : IsPhaseSmooth d (∑ k, α k + ∑ k, β k : ℕ) h₂) :
    phasePartialDeriv α β (h₁ - h₂) = phasePartialDeriv α β h₁ - phasePartialDeriv α β h₂ := by
  have heq : h₁ - h₂ = h₁ + ((-1 : ℝ) • h₂) := by ext x v; simp [sub_eq_add_neg]
  rw [heq, phasePartialDeriv_add α β hh₁ (hh₂.smul (-1)),
    phasePartialDeriv_const_mul (-1) α β h₂]
  ext x v; simp [sub_eq_add_neg]

lemma phasePartialDeriv_sum {ι : Type*} (s : Finset ι) (α β : Fin d → ℕ)
    (f : ι → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (hf : ∀ i ∈ s, IsPhaseSmooth d (∑ k, α k + ∑ k, β k : ℕ) (f i)) :
    phasePartialDeriv α β (fun x v ↦ ∑ i ∈ s, f i x v) =
      fun x v ↦ ∑ i ∈ s, phasePartialDeriv α β (f i) x v := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact phasePartialDeriv_zero α β
  | @insert a s ha ih =>
    have hf_a : IsPhaseSmooth d (∑ k, α k + ∑ k, β k : ℕ) (f a) :=
      hf a (Finset.mem_insert_self a s)
    have hf_s : ∀ i ∈ s, IsPhaseSmooth d (∑ k, α k + ∑ k, β k : ℕ) (f i) :=
      fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsum_sm : IsPhaseSmooth d (∑ k, α k + ∑ k, β k : ℕ) (fun x v ↦ ∑ i ∈ s, f i x v) :=
      IsPhaseSmooth.sum s f hf_s
    have hsplit : (fun x v ↦ ∑ i ∈ insert a s, f i x v) =
        f a + fun x v ↦ ∑ i ∈ s, f i x v := by
      ext x v; simp [Finset.sum_insert ha]
    rw [hsplit, phasePartialDeriv_add α β hf_a hsum_sm, ih hf_s]
    ext x v; simp [Finset.sum_insert ha]

/-- Free-transport operator $v \cdot \nabla_x h(x, v) = \sum_i v_i \partial_{x_i} h$. -/
noncomputable def transportOp
    (h : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : UnitAddTorus (Fin d)) (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin d, v i * torusDeriv i h x v

@[simp]
lemma transportOp_def (h : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : UnitAddTorus (Fin d)) (v : EuclideanSpace ℝ (Fin d)) :
    transportOp h x v = ∑ i : Fin d, v i * torusDeriv i h x v := rfl

lemma IsPhaseSmooth.transportOp_smooth {k : ℕ}
    {h : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hh : IsPhaseSmooth d (k + 1 : ℕ) h) :
    IsPhaseSmooth d k (transportOp h) :=
  IsPhaseSmooth.sum Finset.univ (fun i x v ↦ v i * torusDeriv i h x v) fun i _ ↦
    (IsPhaseSmooth.coord_proj i).mul (hh.torusDeriv_smooth i)

lemma torusFDeriv_eq_transportOp {h : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hh : IsPhaseSmooth d 1 h) (x : UnitAddTorus (Fin d)) (v : EuclideanSpace ℝ (Fin d)) :
    torusFDeriv (fun y ↦ h y v) x v = transportOp h x v := by
  have hv_sum : v = ∑ i : Fin d, v i • EuclideanSpace.single i (1 : ℝ) := by
    ext j; simp [Pi.single_apply]
  rw [torusFDeriv_def]
  conv_lhs => arg 2; rw [hv_sum]
  rw [map_sum, transportOp_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, smul_eq_mul]
  congr 1
  have ht := torusDeriv_eq_fderiv hh i x 0 v
  rw [toUnitAddTorus_zero, add_zero] at ht
  have hcomp : fderiv ℝ (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        h (x + toUnitAddTorus q.1) q.2) (0, v) (EuclideanSpace.single i 1, 0) =
      fderiv ℝ (fun u : EuclideanSpace ℝ (Fin d) ↦ h (x + toUnitAddTorus u) v) 0
        (EuclideanSpace.single i 1) := by
    have hc : HasFDerivAt
        (fun u : EuclideanSpace ℝ (Fin d) ↦ h (x + toUnitAddTorus u) v)
        ((fderiv ℝ (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          h (x + toUnitAddTorus q.1) q.2) (0, v)).comp
          (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)))) 0 :=
      ((hh x).differentiable one_ne_zero).differentiableAt.hasFDerivAt.comp 0
        (hasFDerivAt_prodMk_left (0 : EuclideanSpace ℝ (Fin d)) v)
    rw [hc.fderiv]
    rfl
  rw [← hcomp, ← ht]

private lemma velDeriv_mul_coord {g : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : IsPhaseSmooth d 1 g) (i j : Fin d) :
    velDeriv j (fun x v ↦ v i * g x v) =
      fun x v ↦ (if j = i then 1 else 0) * g x v + v i * velDeriv j g x v := by
  have hc : velDeriv j (fun _ (v : EuclideanSpace ℝ (Fin d)) ↦ v i) =
      fun _ _ ↦ if j = i then 1 else 0 := by
    ext x v
    rw [velDeriv_def]
    have hfun : (fun s : ℝ ↦ (v + s • EuclideanSpace.single j (1 : ℝ)) i) =
        fun s ↦ v i + s * (if i = j then 1 else 0) := by
      ext s; simp
    rw [hfun]
    have hd : HasDerivAt (fun s : ℝ ↦ v i + s * (if i = j then (1 : ℝ) else 0))
        (if i = j then 1 else 0) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (if i = j then (1 : ℝ) else 0)).const_add (v i)
    rw [hd.deriv]
    simp [eq_comm]
  rw [velDeriv_mul (IsPhaseSmooth.coord_proj i) hg j, hc]

private lemma torusDeriv_mul_coord (g : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (i j : Fin d) :
    torusDeriv j (fun x v ↦ v i * g x v) = fun x v ↦ v i * torusDeriv j g x v := by
  ext x v; simp [torusDeriv_def, deriv_const_mul_field]

private lemma iterate_torusDeriv_mul_coord (g : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (i j : Fin d) : ∀ m : ℕ,
    (torusDeriv j)^[m] (fun x v ↦ v i * g x v) = fun x v ↦ v i * (torusDeriv j)^[m] g x v
  | 0 => rfl
  | m + 1 => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      iterate_torusDeriv_mul_coord g i j m, torusDeriv_mul_coord]

private lemma iterate_velDeriv_mul_coord_ne {k : ℕ}
    {g : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {i j : Fin d} (hij : j ≠ i) : ∀ (m : ℕ),
    IsPhaseSmooth d (k + m : ℕ) g →
    (velDeriv j)^[m] (fun x v ↦ v i * g x v) = fun x v ↦ v i * (velDeriv j)^[m] g x v
  | 0, _ => rfl
  | m + 1, hg => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have hg' : IsPhaseSmooth d ((k + 1) + m : ℕ) g := hg.of_le (by exact_mod_cast by omega)
    rw [iterate_velDeriv_mul_coord_ne hij m hg']
    have hsm : IsPhaseSmooth d 1 ((velDeriv j)^[m] g) :=
      (iterate_smooth (k := k + 1) (velDeriv j) (fun r q hq ↦ hq.velDeriv_smooth j) m g hg').of_le
        (by exact_mod_cast by omega)
    rw [velDeriv_mul_coord hsm i j]
    ext x v; simp [hij]

private lemma iterate_velDeriv_mul_coord_eq {k : ℕ}
    {g : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (i : Fin d) : ∀ (m : ℕ),
    IsPhaseSmooth d (k + m : ℕ) g →
    (velDeriv i)^[m] (fun x v ↦ v i * g x v) =
      fun x v ↦ (m : ℝ) * (velDeriv i)^[m - 1] g x v + v i * (velDeriv i)^[m] g x v
  | 0, _ => by ext x v; simp
  | m + 1, hg => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have hg' : IsPhaseSmooth d ((k + 1) + m : ℕ) g := hg.of_le (by exact_mod_cast by omega)
    rw [iterate_velDeriv_mul_coord_eq i m hg']
    have hsm_m : IsPhaseSmooth d 1 ((velDeriv i)^[m] g) :=
      (iterate_smooth (k := k + 1) (velDeriv i) (fun r q hq ↦ hq.velDeriv_smooth i) m g hg').of_le
        (by exact_mod_cast by omega)
    have hsm_m1 : IsPhaseSmooth d 1 ((velDeriv i)^[m - 1] g) :=
      (iterate_smooth (k := k + 1) (velDeriv i) (fun r q hq ↦ hq.velDeriv_smooth i) (m - 1) g
        (hg'.of_le (by exact_mod_cast by omega))).of_le (by exact_mod_cast by omega)
    have hadd_f : (fun x v ↦ (m : ℝ) * (velDeriv i)^[m - 1] g x v +
          v i * (velDeriv i)^[m] g x v) =
        (fun x v ↦ (m : ℝ) * (velDeriv i)^[m - 1] g x v) +
          fun x v ↦ v i * (velDeriv i)^[m] g x v := rfl
    rw [hadd_f, velDeriv_add (hsm_m1.const_mul _) ((IsPhaseSmooth.coord_proj i).mul hsm_m) i,
      velDeriv_const_mul, velDeriv_mul_coord hsm_m i i]
    rcases m with _ | m'
    · ext x v; simp
    · ext x v
      simp only [Nat.add_sub_cancel, Pi.add_apply, Nat.cast_add, Nat.cast_one, ↓reduceIte,
        one_mul]
      rw [← Function.iterate_succ_apply' (velDeriv i) m' g]
      ring

private lemma foldr_velDeriv_mul_coord {k : ℕ} (i : Fin d) :
    ∀ (n : ℕ) (m : Fin n → ℕ) (idx : Fin n → Fin d) (_ : Function.Injective idx)
      {g : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ},
      IsPhaseSmooth d (k + ∑ r, m r : ℕ) g →
      Fin.foldr n (fun r q ↦ (velDeriv (idx r))^[m r] q) (fun x v ↦ v i * g x v) =
        fun x v ↦
          (if hmem : ∃ r₀ : Fin n, idx r₀ = i then
            let r₀ := Classical.choose hmem
            (m r₀ : ℝ) * Fin.foldr n
              (fun r q ↦ (velDeriv (idx r))^[if r = r₀ then m r - 1 else m r] q) g x v
          else 0) +
          v i * Fin.foldr n (fun r q ↦ (velDeriv (idx r))^[m r] q) g x v
  | 0, _, _, _, _, _ => by ext x v; simp
  | n + 1, m, idx, hidx, g, hg => by
    rw [Fin.foldr_succ, Fin.foldr_succ]
    have hsum : ∑ r : Fin (n + 1), m r = m 0 + ∑ r : Fin n, m r.succ := Fin.sum_univ_succ m
    have hg_sub : IsPhaseSmooth d ((k + m 0) + ∑ r : Fin n, m r.succ : ℕ) g :=
      hg.of_le (by exact_mod_cast by rw [hsum]; omega)
    have ih := foldr_velDeriv_mul_coord (k := k + m 0) i n (fun r ↦ m r.succ)
      (fun r ↦ idx r.succ) (hidx.comp (@Fin.succ_injective n)) hg_sub
    rw [ih]
    by_cases h0 : idx 0 = i
    · have hex : ∃ r₀ : Fin (n + 1), idx r₀ = i := ⟨0, h0⟩
      have huniq : Classical.choose hex = 0 := hidx ((Classical.choose_spec hex).trans h0.symm)
      have hno : ¬ ∃ r₀ : Fin n, idx r₀.succ = i := by
        rintro ⟨r₀, hr₀⟩
        exact Fin.succ_ne_zero r₀ (hidx (hr₀.trans h0.symm))
      have hcongr_lhs : (fun x v ↦
            (if h_1 : ∃ r₀, idx r₀.succ = i then
              let r₀ := Classical.choose h_1
              (m r₀.succ : ℝ) * Fin.foldr n (fun r q ↦
                (velDeriv (idx r.succ))^[if r = r₀ then m r.succ - 1 else m r.succ] q) g x v
            else 0) +
            v i * Fin.foldr n (fun r q ↦ (velDeriv (idx r.succ))^[m r.succ] q) g x v) =
          fun x v ↦ v i * Fin.foldr n (fun r q ↦ (velDeriv (idx r.succ))^[m r.succ] q) g x v := by
        ext x v
        split_ifs
        rw [zero_add]
      have hfold_sm : IsPhaseSmooth d (k + m 0 : ℕ)
          (Fin.foldr n (fun r q ↦ (velDeriv (idx r.succ))^[m r.succ] q) g) :=
        foldr_torus_smooth (k := k + m 0) n (fun r ↦ m r.succ)
          (fun r ↦ velDeriv (idx r.succ)) (fun s r q hq ↦ hq.velDeriv_smooth (idx r.succ)) hg_sub
      rw [hcongr_lhs, h0, iterate_velDeriv_mul_coord_eq (k := k) i (m 0) hfold_sm]
      ext x v
      have hsub_eq : Fin.foldr n
          (fun r q ↦ (velDeriv (idx r.succ))^[if r.succ = 0 then m r.succ - 1 else m r.succ] q) g =
          Fin.foldr n (fun r q ↦ (velDeriv (idx r.succ))^[m r.succ] q) g :=
        foldr_congr_fn n _ _ g fun r _ ↦ by simp [Fin.succ_ne_zero]
      have hch : ∀ h_1 : ∃ r₀ : Fin (n + 1), idx r₀ = i, Classical.choose h_1 = 0 :=
        fun h_1 ↦ hidx ((Classical.choose_spec h_1).trans h0.symm)
      split_ifs
      simp only [Fin.foldr_succ, ↓reduceIte, hch, h0, hsub_eq]
    · by_cases hmem : ∃ r₀ : Fin n, idx r₀.succ = i
      · have hex : ∃ r₀ : Fin (n + 1), idx r₀ = i :=
          ⟨(Classical.choose hmem).succ, Classical.choose_spec hmem⟩
        let r₀' := Classical.choose hmem
        have hsm_A : IsPhaseSmooth d (k + m 0 : ℕ)
            (Fin.foldr n (fun r q ↦ (velDeriv (idx r.succ))^[
              if r = r₀' then m r.succ - 1 else m r.succ] q) g) := by
          have hle : (k + m 0) + ∑ r : Fin n, (if r = r₀' then m r.succ - 1 else m r.succ) ≤
              (k + m 0) + ∑ r : Fin n, m r.succ :=
            Nat.add_le_add_left (Finset.sum_le_sum fun r _ ↦ by split_ifs <;> omega) _
          exact foldr_torus_smooth (k := k + m 0) n _
            (fun r ↦ velDeriv (idx r.succ)) (fun s r q hq ↦ hq.velDeriv_smooth (idx r.succ))
            (hg_sub.of_le (by exact_mod_cast hle))
        have hsm_B : IsPhaseSmooth d (k + m 0 : ℕ)
            (Fin.foldr n (fun r q ↦ (velDeriv (idx r.succ))^[m r.succ] q) g) :=
          foldr_torus_smooth (k := k + m 0) n (fun r ↦ m r.succ)
            (fun r ↦ velDeriv (idx r.succ)) (fun s r q hq ↦ hq.velDeriv_smooth (idx r.succ)) hg_sub
        have hcongr_lhs : (fun x v ↦
              (if h_1 : ∃ r₀, idx r₀.succ = i then
                let r₀ := Classical.choose h_1
                (m r₀.succ : ℝ) * Fin.foldr n (fun r q ↦
                  (velDeriv (idx r.succ))^[if r = r₀ then m r.succ - 1 else m r.succ] q) g x v
              else 0) +
              v i * Fin.foldr n (fun r q ↦ (velDeriv (idx r.succ))^[m r.succ] q) g x v) =
            (fun x v ↦ (m r₀'.succ : ℝ) * Fin.foldr n (fun r q ↦
              (velDeriv (idx r.succ))^[if r = r₀' then m r.succ - 1 else m r.succ] q) g x v) +
            (fun x v ↦ v i * Fin.foldr n (fun r q ↦
              (velDeriv (idx r.succ))^[m r.succ] q) g x v) := by
          ext x v
          split_ifs
          rfl
        rw [hcongr_lhs, iterate_add (k := k) (velDeriv (idx 0))
          (fun s q hq ↦ hq.velDeriv_smooth (idx 0)) (fun q₁ q₂ hq₁ hq₂ ↦ velDeriv_add hq₁ hq₂ _)
          (m 0) _ _ (hsm_A.const_mul _) ((IsPhaseSmooth.coord_proj i).mul hsm_B),
          iterate_const_mul (velDeriv (idx 0)) (fun c q ↦ velDeriv_const_mul c q _)
            (m r₀'.succ : ℝ),
          iterate_velDeriv_mul_coord_ne (k := k) h0 (m 0) hsm_B]
        ext x v
        have hch' : ∀ h_1 : ∃ r₀ : Fin (n + 1), idx r₀ = i, Classical.choose h_1 = r₀'.succ :=
          fun h_1 ↦ hidx ((Classical.choose_spec h_1).trans (Classical.choose_spec hmem).symm)
        have hcongr : Fin.foldr n (fun r q ↦ (velDeriv (idx r.succ))^[
              if r.succ = r₀'.succ then m r.succ - 1 else m r.succ] q) g =
            Fin.foldr n (fun r q ↦ (velDeriv (idx r.succ))^[
              if r = r₀' then m r.succ - 1 else m r.succ] q) g :=
          foldr_congr_fn n _ _ g fun r _ ↦ by simp [Fin.succ_inj]
        split_ifs
        simp only [Pi.add_apply, Fin.foldr_succ, hch', (Fin.succ_ne_zero r₀').symm, ↓reduceIte,
          hcongr]
      · have hno : ¬ ∃ r₀ : Fin (n + 1), idx r₀ = i := by
          rintro ⟨r₀, hr₀⟩
          refine Fin.cases (fun h ↦ h0 h) (fun r₀' h ↦ hmem ⟨r₀', h⟩) r₀ hr₀
        have hcongr_lhs : (fun x v ↦
              (if h_1 : ∃ r₀, idx r₀.succ = i then
                let r₀ := Classical.choose h_1
                (m r₀.succ : ℝ) * Fin.foldr n (fun r q ↦
                  (velDeriv (idx r.succ))^[if r = r₀ then m r.succ - 1 else m r.succ] q) g x v
              else 0) +
              v i * Fin.foldr n (fun r q ↦ (velDeriv (idx r.succ))^[m r.succ] q) g x v) =
            fun x v ↦ v i * Fin.foldr n (fun r q ↦ (velDeriv (idx r.succ))^[m r.succ] q) g x v := by
          ext x v
          split_ifs
          rw [zero_add]
        have hsm_B : IsPhaseSmooth d (k + m 0 : ℕ)
            (Fin.foldr n (fun r q ↦ (velDeriv (idx r.succ))^[m r.succ] q) g) :=
          foldr_torus_smooth (k := k + m 0) n (fun r ↦ m r.succ)
            (fun r ↦ velDeriv (idx r.succ)) (fun s r q hq ↦ hq.velDeriv_smooth (idx r.succ)) hg_sub
        rw [hcongr_lhs, iterate_velDeriv_mul_coord_ne (k := k) h0 (m 0) hsm_B]
        ext x v
        split_ifs
        simp

lemma phasePartialDeriv_mul_coord (α β : Fin d → ℕ) (i : Fin d)
    {h : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hh : IsPhaseSmooth d (∑ k, α k + ∑ k, β k : ℕ) h) :
    phasePartialDeriv α β (fun x v ↦ v i * h x v) =
      fun x v ↦ (β i : ℝ) * phasePartialDeriv α (fun k ↦ if k = i then β k - 1 else β k) h x v +
        v i * phasePartialDeriv α β h x v := by
  rw [phasePartialDeriv_eq_foldr, phasePartialDeriv_eq_foldr, phasePartialDeriv_eq_foldr]
  have hv := foldr_velDeriv_mul_coord (k := ∑ k, α k) i d β id Function.injective_id
    (hh.of_le (by exact_mod_cast by omega))
  dsimp only [id_eq] at hv
  have hsm_A : IsPhaseSmooth d (∑ k, α k : ℕ)
      (Fin.foldr d (fun r q ↦ (velDeriv r)^[if r = i then β r - 1 else β r] q) h) := by
    have hle : ∑ k, α k + ∑ r, (if r = i then β r - 1 else β r) ≤ ∑ k, α k + ∑ k, β k :=
      Nat.add_le_add_left (Finset.sum_le_sum fun r _ ↦ by split_ifs <;> omega) _
    exact foldr_torus_smooth (k := ∑ k, α k) d _ velDeriv
      (fun s r q hq ↦ hq.velDeriv_smooth r) (hh.of_le (by exact_mod_cast hle))
  have hsm_B : IsPhaseSmooth d (∑ k, α k : ℕ)
      (Fin.foldr d (fun r q ↦ (velDeriv r)^[β r] q) h) :=
    foldr_torus_smooth (k := ∑ k, α k) d β velDeriv (fun s r q hq ↦ hq.velDeriv_smooth r) hh
  have hv' : Fin.foldr d (fun r q ↦ (velDeriv r)^[β r] q) (fun x v ↦ v i * h x v) =
      (fun x v ↦ (β i : ℝ) * Fin.foldr d (fun r q ↦
          (velDeriv r)^[if r = i then β r - 1 else β r] q) h x v) +
      (fun x v ↦ v i * Fin.foldr d (fun r q ↦ (velDeriv r)^[β r] q) h x v) := by
    rw [hv]
    ext x v
    have hex : ∃ r₀ : Fin d, r₀ = i := ⟨i, rfl⟩
    split_ifs
    simp [Pi.add_apply]
  have hfa := foldr_add (k := 0) torusDeriv (fun r j q hq ↦ hq.torusDeriv_smooth j)
    (fun j q₁ q₂ hq₁ hq₂ ↦ torusDeriv_add hq₁ hq₂ j) d α id
    (fun x v ↦ (β i : ℝ) * Fin.foldr d (fun r q ↦
      (velDeriv r)^[if r = i then β r - 1 else β r] q) h x v)
    (fun x v ↦ v i * Fin.foldr d (fun r q ↦ (velDeriv r)^[β r] q) h x v)
    (by simpa using hsm_A.const_mul _) (by simpa using (IsPhaseSmooth.coord_proj i).mul hsm_B)
  have hfc := foldr_const_mul torusDeriv (fun j c q ↦ torusDeriv_const_mul c q j) (β i : ℝ) d α id
    (Fin.foldr d (fun r q ↦ (velDeriv r)^[if r = i then β r - 1 else β r] q) h)
  dsimp only [id_eq] at hfa hfc
  rw [hv', hfa, hfc]
  have htor_mul : ∀ (n : ℕ) (m : Fin n → ℕ) (idx : Fin n → Fin d)
      (g : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ),
      Fin.foldr n (fun r q ↦ (torusDeriv (idx r))^[m r] q) (fun x v ↦ v i * g x v) =
        fun x v ↦ v i * Fin.foldr n (fun r q ↦ (torusDeriv (idx r))^[m r] q) g x v := by
    intro n m idx g
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Fin.foldr_succ, Fin.foldr_succ, ih, iterate_torusDeriv_mul_coord]
  rw [htor_mul]
  rfl

private lemma torusDeriv_foldr_vel {i : Fin d} :
    ∀ (n : ℕ) (m : Fin n → ℕ) (idx : Fin n → Fin d)
      {g : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ},
      IsPhaseSmooth d (∑ k : Fin n, m k + 2 : ℕ) g →
      torusDeriv i (Fin.foldr n (fun k r ↦ (velDeriv (idx k))^[m k] r) g) =
        Fin.foldr n (fun k r ↦ (velDeriv (idx k))^[m k] r) (torusDeriv i g)
  | 0, _, _, _, _ => rfl
  | n + 1, m, idx, g, hg => by
    rw [Fin.foldr_succ, Fin.foldr_succ]
    have hs : ∑ k : Fin (n + 1), m k = m 0 + ∑ k : Fin n, m k.succ := Fin.sum_univ_succ m
    have hf_sm : IsPhaseSmooth d (m 0 + 2 : ℕ)
        (Fin.foldr n (fun k r ↦ (velDeriv (idx k.succ))^[m k.succ] r) g) :=
      foldr_torus_smooth (k := m 0 + 2) n _ _
        (fun r k q hq ↦ hq.velDeriv_smooth (idx k.succ))
        (hg.of_le (by exact_mod_cast by rw [hs]; omega))
    have ht_it : ∀ (a : ℕ) (q : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ),
        IsPhaseSmooth d (a + 2 : ℕ) q →
        torusDeriv i ((velDeriv (idx 0))^[a] q) = (velDeriv (idx 0))^[a] (torusDeriv i q) := by
      intro a q hq
      induction a with
      | zero => rfl
      | succ a iha =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        have ha2 : IsPhaseSmooth d 2 ((velDeriv (idx 0))^[a] q) :=
          iterate_smooth (velDeriv (idx 0)) (fun r p hp ↦ hp.velDeriv_smooth _) a q
            (hq.of_le (by exact_mod_cast by omega))
        rw [torusDeriv_velDeriv_comm ha2 i (idx 0), iha (hq.of_le (by exact_mod_cast by omega))]
    rw [ht_it (m 0) _ hf_sm,
      torusDeriv_foldr_vel n (fun k ↦ m k.succ) (fun k ↦ idx k.succ)
        (hg.of_le (by exact_mod_cast by rw [hs]; omega))]

lemma torusDeriv_phasePartialDeriv_comm (α β : Fin d → ℕ) (i : Fin d)
    {h : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hh : IsPhaseSmooth d (∑ k, α k + ∑ k, β k + 2 : ℕ) h) :
    torusDeriv i (phasePartialDeriv α β h) = phasePartialDeriv α β (torusDeriv i h) := by
  rw [phasePartialDeriv_eq_foldr, phasePartialDeriv_eq_foldr]
  have hfv : IsPhaseSmooth d (∑ k, α k + 2 : ℕ)
      (Fin.foldr d (fun k g ↦ (velDeriv k)^[β k] g) h) :=
    foldr_torus_smooth (k := ∑ k, α k + 2) d β velDeriv (fun r k g hg ↦ hg.velDeriv_smooth k)
      (hh.of_le (by exact_mod_cast by omega))
  change torusDeriv i
      (Fin.foldr d (fun k g ↦ (torusDeriv (id k))^[α k] g)
        (Fin.foldr d (fun k g ↦ (velDeriv k)^[β k] g) h)) =
    Fin.foldr d (fun k g ↦ (torusDeriv (id k))^[α k] g)
      (Fin.foldr d (fun k g ↦ (velDeriv k)^[β k] g) (torusDeriv i h))
  rw [torusDeriv_foldr_torus d α id hfv]
  congr 1
  exact torusDeriv_foldr_vel d β id (hh.of_le (by exact_mod_cast by omega))


lemma phasePartialDeriv_transportOp (α β : Fin d → ℕ)
    {h : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hh : IsPhaseSmooth d (∑ k, α k + ∑ k, β k + 2 : ℕ) h) :
    phasePartialDeriv α β (transportOp h) =
      fun x v ↦ transportOp (phasePartialDeriv α β h) x v +
        ∑ i : Fin d, (β i : ℝ) *
          phasePartialDeriv (α + Pi.single i 1)
            (fun k ↦ if k = i then β k - 1 else β k) h x v := by
  have hsm_ti : ∀ i ∈ (Finset.univ : Finset (Fin d)),
      IsPhaseSmooth d (∑ k, α k + ∑ k, β k : ℕ) (fun x v ↦ v i * torusDeriv i h x v) :=
    fun i _ ↦ (IsPhaseSmooth.coord_proj i).mul
      ((hh.torusDeriv_smooth i).of_le (by exact_mod_cast by omega))
  rw [show transportOp h = fun x v ↦ ∑ i ∈ Finset.univ, v i * torusDeriv i h x v from rfl,
    phasePartialDeriv_sum Finset.univ α β _ hsm_ti]
  ext x v
  dsimp only
  simp_rw [phasePartialDeriv_mul_coord α β _
    ((hh.torusDeriv_smooth _).of_le (by exact_mod_cast by omega))]
  rw [Finset.sum_add_distrib, add_comm]
  congr 1
  · rw [transportOp_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← torusDeriv_phasePartialDeriv_comm α β i hh]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hbi : β i = 0
    · simp [hbi]
    · congr 1
      let β' : Fin d → ℕ := fun k ↦ if k = i then β k - 1 else β k
      have hsum_le : ∑ k, β' k ≤ ∑ k, β k :=
        Finset.sum_le_sum fun k _ ↦ by dsimp only [β']; split_ifs <;> omega
      have hhh : IsPhaseSmooth d (∑ k, α k + ∑ k, β' k + 2 : ℕ) h :=
        hh.of_le (by exact_mod_cast by omega)
      rw [phasePartialDeriv_add_single_left α β' i hhh,
        torusDeriv_phasePartialDeriv_comm α β' i hhh]

end PhasePartialDerivUnfolding

end MeasureTheory
