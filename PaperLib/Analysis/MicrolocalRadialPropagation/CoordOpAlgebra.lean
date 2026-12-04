module

public import PaperLib.Analysis.MicrolocalRadialPropagation.LocalElliptic
public import PaperLib.Analysis.MicrolocalRadialPropagation.AgmonFourier
import TauCeti.Analysis.Distribution.TemperedDistribution.SmulLeft

/-!
# Algebraic Operations, Boundary Slicing, and Uniform Agmon Ellipticity on `CoordDiffOp`

This module equips coordinate differential operators `CoordDiffOp d k` with algebraic constructors
(`zero`, `add`, `sub`, `smul`, `succLift`, `mulOp`, `mulLeft`, `vfComp`), defines the boundary
slice operator `CoordDiffOp.sliceOp` for $x_0$-independent operators on $\mathbb{R}^{n+1}$, and
proves the uniform-in-$\zeta$ Agmon local elliptic estimate `agmon_local_elliptic_estimate`.

## Main declarations

- `Microlocal.CoordDiffOp.zero`, `Microlocal.CoordDiffOp.add`, `Microlocal.CoordDiffOp.smul`,
  `Microlocal.CoordDiffOp.succLift`, `Microlocal.CoordDiffOp.mulOp`,
  `Microlocal.CoordDiffOp.mulLeft`, `Microlocal.CoordDiffOp.vfComp`
- `Microlocal.CoordDiffOp.sliceOp`, `Microlocal.CoordDiffOp.sliceOp_principalPoly`,
  `Microlocal.CoordDiffOp.sliceOp_applySchwartz_partialFourierX`
- `Microlocal.agmon_local_elliptic_estimate`
-/

public section

noncomputable section

open MeasureTheory Real Filter Set Topology
open scoped ContDiff SchwartzMap RealInnerProductSpace LineDeriv FourierTransform Manifold

namespace Microlocal

/-! ### Section 1: Algebraic Constructors on `CoordDiffOp` -/

section CoordOpAlg

variable {d k : ℕ}

lemma CoordDiffOp.contDiff_applySchwartz (P : CoordDiffOp d k)
    (u : 𝓢(TauCeti.CoordinateSpace d, ℂ)) :
    ContDiff ℝ ∞ (P.applySchwartz u) := by
  have hfun : P.applySchwartz u = fun x ↦ ∑ α : MultiWord d k,
      P.coeff α x * ∂^{fun i : Fin α.1.1 ↦ EuclideanSpace.single (α.2 i) (1 : ℝ)} u x :=
    funext fun x ↦ P.applySchwartz_def u x
  rw [hfun]
  exact ContDiff.sum fun α _ ↦ (P.smooth α).mul
    (∂^{fun i : Fin α.1.1 ↦ EuclideanSpace.single (α.2 i) (1 : ℝ)} u).smooth'

/-- Zero coordinate differential operator of order at most `k`. -/
def CoordDiffOp.zero (d k : ℕ) : CoordDiffOp d k where
  coeff _ _ := 0
  smooth _ := contDiff_const

@[simp]
lemma CoordDiffOp.zero_coeff (α : MultiWord d k) (x : TauCeti.CoordinateSpace d) :
    (CoordDiffOp.zero d k).coeff α x = 0 := by
  simp [CoordDiffOp.zero]

@[simp]
lemma CoordDiffOp.zero_applySchwartz (u : 𝓢(TauCeti.CoordinateSpace d, ℂ))
    (x : TauCeti.CoordinateSpace d) :
    (CoordDiffOp.zero d k).applySchwartz u x = 0 := by
  simp [CoordDiffOp.applySchwartz_def, CoordDiffOp.zero]

@[simp]
lemma CoordDiffOp.zero_principalPoly (x ξ : TauCeti.CoordinateSpace d) :
    (CoordDiffOp.zero d k).principalPoly x ξ = 0 := by
  simp [CoordDiffOp.principalPoly_def, CoordDiffOp.zero]

/-- Sum of two coordinate differential operators of order at most `k`. -/
def CoordDiffOp.add (P Q : CoordDiffOp d k) : CoordDiffOp d k where
  coeff α x := P.coeff α x + Q.coeff α x
  smooth α := (P.smooth α).add (Q.smooth α)

@[simp]
lemma CoordDiffOp.add_coeff (P Q : CoordDiffOp d k) (α : MultiWord d k)
    (x : TauCeti.CoordinateSpace d) :
    (P.add Q).coeff α x = P.coeff α x + Q.coeff α x := by
  simp [CoordDiffOp.add]

lemma CoordDiffOp.add_applySchwartz (P Q : CoordDiffOp d k)
    (u : 𝓢(TauCeti.CoordinateSpace d, ℂ)) (x : TauCeti.CoordinateSpace d) :
    (P.add Q).applySchwartz u x = P.applySchwartz u x + Q.applySchwartz u x := by
  simp [CoordDiffOp.applySchwartz_def, CoordDiffOp.add, add_mul, Finset.sum_add_distrib]

lemma CoordDiffOp.add_principalPoly (P Q : CoordDiffOp d k) (x ξ : TauCeti.CoordinateSpace d) :
    (P.add Q).principalPoly x ξ = P.principalPoly x ξ + Q.principalPoly x ξ := by
  simp [CoordDiffOp.principalPoly_def, CoordDiffOp.add, add_mul, Finset.sum_add_distrib]

/-- Scalar multiple of a coordinate differential operator. -/
def CoordDiffOp.smul (a : ℂ) (P : CoordDiffOp d k) : CoordDiffOp d k where
  coeff α x := a * P.coeff α x
  smooth α := contDiff_const.mul (P.smooth α)

@[simp]
lemma CoordDiffOp.smul_coeff (a : ℂ) (P : CoordDiffOp d k) (α : MultiWord d k)
    (x : TauCeti.CoordinateSpace d) :
    (P.smul a).coeff α x = a * P.coeff α x := by
  simp [CoordDiffOp.smul]

lemma CoordDiffOp.smul_applySchwartz (a : ℂ) (P : CoordDiffOp d k)
    (u : 𝓢(TauCeti.CoordinateSpace d, ℂ)) (x : TauCeti.CoordinateSpace d) :
    (P.smul a).applySchwartz u x = a * P.applySchwartz u x := by
  simp [CoordDiffOp.applySchwartz_def, CoordDiffOp.smul, mul_assoc, Finset.mul_sum]

lemma CoordDiffOp.smul_principalPoly (a : ℂ) (P : CoordDiffOp d k)
    (x ξ : TauCeti.CoordinateSpace d) :
    (P.smul a).principalPoly x ξ = a * P.principalPoly x ξ := by
  simp [CoordDiffOp.principalPoly_def, CoordDiffOp.smul, mul_assoc, Finset.mul_sum]

/-- Difference of two coordinate differential operators of order at most `k`. -/
def CoordDiffOp.sub (P Q : CoordDiffOp d k) : CoordDiffOp d k :=
  P.add (Q.smul (-1))

@[simp]
lemma CoordDiffOp.sub_coeff (P Q : CoordDiffOp d k) (α : MultiWord d k)
    (x : TauCeti.CoordinateSpace d) :
    (P.sub Q).coeff α x = P.coeff α x - Q.coeff α x := by
  simp [CoordDiffOp.sub]; ring

lemma CoordDiffOp.sub_applySchwartz (P Q : CoordDiffOp d k)
    (u : 𝓢(TauCeti.CoordinateSpace d, ℂ)) (x : TauCeti.CoordinateSpace d) :
    (P.sub Q).applySchwartz u x = P.applySchwartz u x - Q.applySchwartz u x := by
  rw [CoordDiffOp.sub, CoordDiffOp.add_applySchwartz, CoordDiffOp.smul_applySchwartz]
  ring

lemma CoordDiffOp.sub_principalPoly (P Q : CoordDiffOp d k) (x ξ : TauCeti.CoordinateSpace d) :
    (P.sub Q).principalPoly x ξ = P.principalPoly x ξ - Q.principalPoly x ξ := by
  rw [CoordDiffOp.sub, CoordDiffOp.add_principalPoly, CoordDiffOp.smul_principalPoly]
  ring

/-- Order-0 multiplication operator `u ↦ g * u`. -/
def CoordDiffOp.mulOp (g : TauCeti.CoordinateSpace d → ℂ) (hg : ContDiff ℝ ∞ g) :
    CoordDiffOp d 0 where
  coeff _ := g
  smooth _ := hg

@[simp]
lemma CoordDiffOp.mulOp_coeff (g : TauCeti.CoordinateSpace d → ℂ) (hg : ContDiff ℝ ∞ g)
    (α : MultiWord d 0) (x : TauCeti.CoordinateSpace d) :
    (CoordDiffOp.mulOp g hg).coeff α x = g x := by
  simp [CoordDiffOp.mulOp]

lemma CoordDiffOp.mulOp_applySchwartz (g : TauCeti.CoordinateSpace d → ℂ) (hg : ContDiff ℝ ∞ g)
    (u : 𝓢(TauCeti.CoordinateSpace d, ℂ)) (x : TauCeti.CoordinateSpace d) :
    (CoordDiffOp.mulOp g hg).applySchwartz u x = g x * u x := by
  rw [CoordDiffOp.applySchwartz_def]
  have huniq : (Finset.univ : Finset (MultiWord d 0)) = {⟨0, Fin.elim0⟩} := by
    ext ⟨j, w⟩
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    have hj : j = 0 := Fin.eq_zero j
    subst hj
    have hw : w = Fin.elim0 := funext fun i ↦ Fin.elim0 i
    subst hw
    rfl
  rw [huniq, Finset.sum_singleton]
  simp [CoordDiffOp.mulOp, LineDeriv.iteratedLineDerivOp_fin_zero]

lemma CoordDiffOp.mulOp_principalPoly (g : TauCeti.CoordinateSpace d → ℂ) (hg : ContDiff ℝ ∞ g)
    (x ξ : TauCeti.CoordinateSpace d) :
    (CoordDiffOp.mulOp g hg).principalPoly x ξ = g x := by
  rw [CoordDiffOp.principalPoly_def]
  have huniq : (Finset.univ : Finset (Fin 0 → Fin d)) = {Fin.elim0} := by
    ext w
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    exact funext fun i ↦ Fin.elim0 i
  rw [huniq, Finset.sum_singleton]
  simp [CoordDiffOp.mulOp]

/-- Left multiplication of an operator `P` by a smooth function `g`. -/
def CoordDiffOp.mulLeft (g : TauCeti.CoordinateSpace d → ℂ) (hg : ContDiff ℝ ∞ g)
    (P : CoordDiffOp d k) : CoordDiffOp d k where
  coeff α x := g x * P.coeff α x
  smooth α := hg.mul (P.smooth α)

@[simp]
lemma CoordDiffOp.mulLeft_coeff (g : TauCeti.CoordinateSpace d → ℂ) (hg : ContDiff ℝ ∞ g)
    (P : CoordDiffOp d k) (α : MultiWord d k) (x : TauCeti.CoordinateSpace d) :
    (P.mulLeft g hg).coeff α x = g x * P.coeff α x := by
  simp [CoordDiffOp.mulLeft]

lemma CoordDiffOp.mulLeft_applySchwartz (g : TauCeti.CoordinateSpace d → ℂ) (hg : ContDiff ℝ ∞ g)
    (P : CoordDiffOp d k) (u : 𝓢(TauCeti.CoordinateSpace d, ℂ)) (x : TauCeti.CoordinateSpace d) :
    (P.mulLeft g hg).applySchwartz u x = g x * P.applySchwartz u x := by
  simp [CoordDiffOp.applySchwartz_def, CoordDiffOp.mulLeft, mul_assoc, Finset.mul_sum]

lemma CoordDiffOp.mulLeft_principalPoly (g : TauCeti.CoordinateSpace d → ℂ) (hg : ContDiff ℝ ∞ g)
    (P : CoordDiffOp d k) (x ξ : TauCeti.CoordinateSpace d) :
    (P.mulLeft g hg).principalPoly x ξ = g x * P.principalPoly x ξ := by
  simp [CoordDiffOp.principalPoly_def, CoordDiffOp.mulLeft, mul_assoc, Finset.mul_sum]

/-- View an order-`k` coordinate differential operator as order `k + 1`. -/
def CoordDiffOp.succLift (P : CoordDiffOp d k) : CoordDiffOp d (k + 1) where
  coeff α x := if h : α.1.1 < k + 1 then P.coeff ⟨⟨α.1.1, h⟩, α.2⟩ x else 0
  smooth α := by
    by_cases h : α.1.1 < k + 1
    · simpa [h] using P.smooth ⟨⟨α.1.1, h⟩, α.2⟩
    · simpa [h] using (contDiff_const : ContDiff ℝ ∞ fun _ : TauCeti.CoordinateSpace d ↦ (0 : ℂ))

@[simp]
lemma CoordDiffOp.succLift_coeff (P : CoordDiffOp d k) (α : MultiWord d (k + 1))
    (x : TauCeti.CoordinateSpace d) :
    P.succLift.coeff α x = if h : α.1.1 < k + 1 then P.coeff ⟨⟨α.1.1, h⟩, α.2⟩ x else 0 := by
  simp [CoordDiffOp.succLift]

lemma CoordDiffOp.succLift_applySchwartz (P : CoordDiffOp d k)
    (u : 𝓢(TauCeti.CoordinateSpace d, ℂ)) (x : TauCeti.CoordinateSpace d) :
    P.succLift.applySchwartz u x = P.applySchwartz u x := by
  rw [CoordDiffOp.applySchwartz_def, CoordDiffOp.applySchwartz_def, Fintype.sum_sigma,
    Fintype.sum_sigma, Fin.sum_univ_castSucc]
  have hlast : ∑ w : Fin (Fin.last (k + 1)).1 → Fin d,
      P.succLift.coeff ⟨Fin.last (k + 1), w⟩ x *
        ∂^{fun i : Fin (Fin.last (k + 1)).1 ↦ EuclideanSpace.single (w i) (1 : ℝ)} u x = 0 := by
    refine Finset.sum_eq_zero fun w _ ↦ ?_
    simp [CoordDiffOp.succLift]
  rw [hlast, add_zero]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun w _ ↦ ?_
  have hj : j.castSucc.1 < k + 1 := j.2
  simp only [CoordDiffOp.succLift, hj, ↓reduceDIte]
  rfl

lemma CoordDiffOp.succLift_principalPoly (P : CoordDiffOp d k)
    (x ξ : TauCeti.CoordinateSpace d) :
    P.succLift.principalPoly x ξ = 0 := by
  rw [CoordDiffOp.principalPoly_def]
  refine Finset.sum_eq_zero fun w _ ↦ ?_
  simp [CoordDiffOp.succLift]

/-- Left composition of `P : CoordDiffOp d k` with the first-order vector field operator
`∑ j, v j x * ∂_{e_j}`. -/
def CoordDiffOp.vfComp (v : Fin d → TauCeti.CoordinateSpace d → ℂ)
    (hv : ∀ j, ContDiff ℝ ∞ (v j)) (P : CoordDiffOp d k) : CoordDiffOp d (k + 1) where
  coeff α x :=
    (if h : α.1.1 < k + 1 then
      ∑ j : Fin d, v j x *
        fderiv ℝ (P.coeff ⟨⟨α.1.1, h⟩, α.2⟩) x (EuclideanSpace.single j (1 : ℝ))
    else 0) +
    (if hm : 0 < α.1.1 then
      v (α.2 ⟨0, hm⟩) x *
        P.coeff ⟨⟨α.1.1 - 1, by have := α.1.2; omega⟩,
          fun t ↦ α.2 ⟨t.1 + 1, by have ht := t.2; dsimp only at ht; omega⟩⟩ x
    else 0)
  smooth α := by
    refine ContDiff.add ?_ ?_
    · by_cases h : α.1.1 < k + 1
      · simp only [h, ↓reduceDIte]
        refine ContDiff.sum fun j _ ↦ (hv j).mul ?_
        have hfd : ContDiff ℝ ∞ (fderiv ℝ (P.coeff ⟨⟨α.1.1, h⟩, α.2⟩)) :=
          (P.smooth ⟨⟨α.1.1, h⟩, α.2⟩).fderiv_right (by simp)
        exact (ContinuousLinearMap.apply ℝ ℂ
          (EuclideanSpace.single j (1 : ℝ))).contDiff.comp hfd
      · simp only [h, ↓reduceDIte]
        exact contDiff_const
    · by_cases hm : 0 < α.1.1
      · simp only [hm, ↓reduceDIte]
        exact (hv _).mul (P.smooth _)
      · simp only [hm, ↓reduceDIte]
        exact contDiff_const

lemma CoordDiffOp.vfComp_coeff (v : Fin d → TauCeti.CoordinateSpace d → ℂ)
    (hv : ∀ j, ContDiff ℝ ∞ (v j)) (P : CoordDiffOp d k)
    (α : MultiWord d (k + 1)) (x : TauCeti.CoordinateSpace d) :
    (P.vfComp v hv).coeff α x =
      (if h : α.1.1 < k + 1 then
        ∑ j : Fin d, v j x *
          fderiv ℝ (P.coeff ⟨⟨α.1.1, h⟩, α.2⟩) x (EuclideanSpace.single j (1 : ℝ))
      else 0) +
      (if hm : 0 < α.1.1 then
        v (α.2 ⟨0, hm⟩) x *
          P.coeff ⟨⟨α.1.1 - 1, by have := α.1.2; omega⟩,
            fun t ↦ α.2 ⟨t.1 + 1, by have ht := t.2; dsimp only at ht; omega⟩⟩ x
      else 0) := by
  simp [CoordDiffOp.vfComp]

lemma CoordDiffOp.vfComp_applySchwartz (v : Fin d → TauCeti.CoordinateSpace d → ℂ)
    (hv : ∀ j, ContDiff ℝ ∞ (v j)) (P : CoordDiffOp d k)
    (u : 𝓢(TauCeti.CoordinateSpace d, ℂ)) (x : TauCeti.CoordinateSpace d) :
    (P.vfComp v hv).applySchwartz u x =
      ∑ j : Fin d, v j x * fderiv ℝ (P.applySchwartz u) x (EuclideanSpace.single j (1 : ℝ)) := by
  have hRHS : ∑ j : Fin d, v j x *
        fderiv ℝ (P.applySchwartz u) x (EuclideanSpace.single j (1 : ℝ)) =
      ∑ α : MultiWord d k,
        ((∑ j : Fin d, v j x * fderiv ℝ (P.coeff α) x (EuclideanSpace.single j (1 : ℝ))) *
          ∂^{fun i : Fin α.1.1 ↦ EuclideanSpace.single (α.2 i) (1 : ℝ)} u x +
        ∑ j : Fin d, v j x * P.coeff α x *
          ∂_{EuclideanSpace.single j (1 : ℝ)}
            (∂^{fun i : Fin α.1.1 ↦ EuclideanSpace.single (α.2 i) (1 : ℝ)} u) x) := by
    have hfd : fderiv ℝ (P.applySchwartz u) x =
        ∑ α : MultiWord d k,
          fderiv ℝ (fun y ↦ P.coeff α y *
            ∂^{fun i : Fin α.1.1 ↦ EuclideanSpace.single (α.2 i) (1 : ℝ)} u y) x := by
      have hfun : P.applySchwartz u = ∑ α : MultiWord d k,
          (fun y ↦ P.coeff α y *
            ∂^{fun i : Fin α.1.1 ↦ EuclideanSpace.single (α.2 i) (1 : ℝ)} u y) := by
        funext y
        rw [P.applySchwartz_def, Finset.sum_apply]
      rw [hfun]
      exact (HasFDerivAt.sum fun α _ ↦
        (((P.smooth α).differentiable (by simp) x).mul
          ((∂^{fun i : Fin α.1.1 ↦ EuclideanSpace.single (α.2 i) (1 : ℝ)} u).smooth'.differentiable
            (by simp) x)).hasFDerivAt).fderiv
    rw [hfd]
    simp only [FunLike.coe_sum, Finset.sum_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    have hprod : ∀ j : Fin d,
        fderiv ℝ (fun y ↦ P.coeff α y *
          ∂^{fun i : Fin α.1.1 ↦ EuclideanSpace.single (α.2 i) (1 : ℝ)} u y) x
          (EuclideanSpace.single j (1 : ℝ)) =
        fderiv ℝ (P.coeff α) x (EuclideanSpace.single j (1 : ℝ)) *
          ∂^{fun i : Fin α.1.1 ↦ EuclideanSpace.single (α.2 i) (1 : ℝ)} u x +
        P.coeff α x * ∂_{EuclideanSpace.single j (1 : ℝ)}
          (∂^{fun i : Fin α.1.1 ↦ EuclideanSpace.single (α.2 i) (1 : ℝ)} u) x := by
      intro j
      let du := ∂^{fun i : Fin α.1.1 ↦ EuclideanSpace.single (α.2 i) (1 : ℝ)} u
      have h1 : HasFDerivAt (P.coeff α) (fderiv ℝ (P.coeff α) x) x :=
        ((P.smooth α).differentiable (by simp) x).hasFDerivAt
      have h2 : HasFDerivAt (du : TauCeti.CoordinateSpace d → ℂ)
          (fderiv ℝ (du : TauCeti.CoordinateSpace d → ℂ) x) x :=
        (du.smooth'.differentiable (by simp) x).hasFDerivAt
      have hm := (h1.mul h2).fderiv
      have hval := congrArg (fun L : TauCeti.CoordinateSpace d →L[ℝ] ℂ ↦
        L (EuclideanSpace.single j (1 : ℝ))) hm
      change fderiv ℝ (P.coeff α * ⇑du) x (EuclideanSpace.single j (1 : ℝ)) = _
      rw [hval]
      simp only [add_apply, smul_apply, smul_eq_mul,
        SchwartzMap.lineDerivOp_apply_eq_fderiv, du]
      ring
    simp_rw [hprod, mul_add, Finset.sum_add_distrib, Finset.sum_mul]
    congr 1 <;> refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hRHS, Finset.sum_add_distrib, CoordDiffOp.applySchwartz_def]
  simp_rw [CoordDiffOp.vfComp, add_mul, Finset.sum_add_distrib]
  congr 1
  · rw [Fintype.sum_sigma, Fintype.sum_sigma, Fin.sum_univ_castSucc]
    have hlast : ∑ w : Fin (Fin.last (k + 1)).1 → Fin d,
        (if h : (Fin.last (k + 1)).1 < k + 1 then
          ∑ j : Fin d, v j x *
            fderiv ℝ (P.coeff ⟨⟨(Fin.last (k + 1)).1, h⟩, w⟩) x (EuclideanSpace.single j (1 : ℝ))
        else 0) * ∂^{fun i : Fin (Fin.last (k + 1)).1 ↦ EuclideanSpace.single (w i) (1 : ℝ)} u x =
        0 := Finset.sum_eq_zero fun w _ ↦ by simp
    rw [hlast, add_zero]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun w _ ↦ ?_
    have hr : r.castSucc.1 < k + 1 := r.2
    simp only [hr, ↓reduceDIte]
    rfl
  · rw [Fintype.sum_sigma, Fintype.sum_sigma, Fin.sum_univ_succ]
    have hzero : ∑ w : Fin (0 : Fin (k + 2)).1 → Fin d,
        (if hm : 0 < (0 : Fin (k + 2)).1 then
          v (w ⟨0, hm⟩) x *
            P.coeff ⟨⟨(0 : Fin (k + 2)).1 - 1, by have := (0 : Fin (k + 2)).2; omega⟩,
              fun t ↦ w ⟨t.1 + 1, by have ht := t.2; dsimp only at ht; omega⟩⟩ x
        else 0) *
          ∂^{fun i : Fin (0 : Fin (k + 2)).1 ↦ EuclideanSpace.single (w i) (1 : ℝ)} u x = 0 :=
      Finset.sum_eq_zero fun w _ ↦ by simp
    rw [hzero, zero_add]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    let e : (Fin d × (Fin r.1 → Fin d)) ≃ (Fin (r.succ.1) → Fin d) :=
      Fin.consEquiv (fun _ : Fin (r.1 + 1) ↦ Fin d)
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hpos : 0 < r.succ.1 := Nat.succ_pos r.1
    have hcons0 : (Fin.cons j w : Fin (r.1 + 1) → Fin d) ⟨0, hpos⟩ = j := rfl
    simp only [hpos, ↓reduceDIte, e, Fin.consEquiv_apply, hcons0]
    have hdir : ∂^{fun i : Fin r.succ.1 ↦ EuclideanSpace.single (Fin.cons j w i) (1 : ℝ)} u x =
        ∂_{EuclideanSpace.single j (1 : ℝ)}
          (∂^{fun i : Fin r.1 ↦ EuclideanSpace.single (w i) (1 : ℝ)} u) x := by
      rw [LineDeriv.iteratedLineDerivOp_succ_left]
      rfl
    have hcoeff : P.coeff ⟨⟨r.succ.1 - 1, by have := r.succ.2; omega⟩,
          fun t ↦ (Fin.cons j w : Fin (r.1 + 1) → Fin d) ⟨t.1 + 1, by
            have ht := t.2
            simp only [Fin.val_mk, Fin.val_succ, Nat.add_sub_cancel] at ht ⊢; omega⟩⟩ x =
        P.coeff ⟨r, w⟩ x := by
      congr 1
    rw [hcoeff, hdir]

lemma CoordDiffOp.vfComp_principalPoly (v : Fin d → TauCeti.CoordinateSpace d → ℂ)
    (hv : ∀ j, ContDiff ℝ ∞ (v j)) (P : CoordDiffOp d k)
    (x ξ : TauCeti.CoordinateSpace d) :
    (P.vfComp v hv).principalPoly x ξ =
      (∑ j : Fin d, v j x * (Complex.I * (ξ j : ℂ))) * P.principalPoly x ξ := by
  rw [CoordDiffOp.principalPoly_def, CoordDiffOp.principalPoly_def, Finset.sum_mul]
  let e : (Fin d × (Fin k → Fin d)) ≃ (Fin (k + 1) → Fin d) :=
    Fin.consEquiv (fun _ : Fin (k + 1) ↦ Fin d)
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  have hnotlt : ¬ (Fin.last (k + 1)).1 < k + 1 := by simp
  have hpos : 0 < (Fin.last (k + 1)).1 := Nat.succ_pos k
  have hcons0 : (Fin.cons j w : Fin (k + 1) → Fin d) ⟨0, hpos⟩ = j := rfl
  simp only [CoordDiffOp.vfComp, hnotlt, ↓reduceDIte, zero_add, hpos, e,
    Fin.consEquiv_apply, hcons0, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
  have hcoeff : P.coeff ⟨⟨(Fin.last (k + 1)).1 - 1, by simp⟩,
      fun t ↦ (Fin.cons j w : Fin (k + 1) → Fin d) ⟨t.1 + 1, by
        have ht := t.2
        simp only [Fin.val_mk, Fin.val_last, Nat.add_sub_cancel] at ht ⊢; omega⟩⟩ x =
      P.coeff ⟨Fin.last k, w⟩ x := by
    congr 1
  rw [hcoeff]
  ring

end CoordOpAlg

/-! ### Section 2: Boundary Slicing of $x_0$-Independent Operators -/

section BoundarySlice

variable {n k : ℕ}

private def consCoordLin (n : ℕ) :
    ℝ × TauCeti.CoordinateSpace n →L[ℝ] TauCeti.CoordinateSpace (n + 1) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun q ↦ consCoord q.1 q.2
      map_add' := fun p q ↦ by
        ext k
        exact Fin.cases (by simp [consCoord_zero]) (fun j ↦ by simp [consCoord_succ]) k
      map_smul' := fun c p ↦ by
        ext k
        exact Fin.cases (by simp [consCoord_zero]) (fun j ↦ by simp [consCoord_succ]) k }

/-- Split a coordinate derivative word in $\mathbb{R}^{n+1}$ into the multiplicity of
$\partial_{x_0}$ and the remaining tangential derivative word in $\mathbb{R}^n$. -/
def splitWord : ∀ {r : ℕ}, (Fin r → Fin (n + 1)) → ℕ × (Σ m : ℕ, Fin m → Fin n)
  | 0, _ => (0, ⟨0, Fin.elim0⟩)
  | _ + 1, w =>
    let rest := splitWord (Fin.tail w)
    Fin.cases (rest.1 + 1, rest.2)
      (fun j ↦ (rest.1, ⟨rest.2.1 + 1, Fin.cons j rest.2.2⟩)) (w 0)

lemma splitWord_sum : ∀ {r : ℕ} (w : Fin r → Fin (n + 1)),
    (splitWord w).1 + (splitWord w).2.1 = r
  | 0, _ => rfl
  | _ + 1, w => by
    have ih := splitWord_sum (Fin.tail w)
    rcases Fin.eq_zero_or_eq_succ (w 0) with h0 | ⟨j, hj⟩
    · simp only [splitWord, h0, Fin.cases_zero]; omega
    · simp only [splitWord, hj, Fin.cases_succ]; omega

lemma splitWord_succ_zero {r : ℕ} (w : Fin (r + 1) → Fin (n + 1)) (h0 : w 0 = 0) :
    splitWord w = ((splitWord (Fin.tail w)).1 + 1, (splitWord (Fin.tail w)).2) := by
  simp [splitWord, h0]

lemma splitWord_succ_succ {r : ℕ} (w : Fin (r + 1) → Fin (n + 1)) {j : Fin n}
    (hj : w 0 = j.succ) :
    splitWord w = ((splitWord (Fin.tail w)).1,
      ⟨(splitWord (Fin.tail w)).2.1 + 1, Fin.cons j (splitWord (Fin.tail w)).2.2⟩) := by
  simp [splitWord, hj]

lemma splitWord_comp_succ : ∀ {r : ℕ} (w : Fin r → Fin n),
    splitWord (fun i : Fin r ↦ (w i).succ) = (0, ⟨r, w⟩)
  | 0, w => by
    have hw : w = Fin.elim0 := funext fun i ↦ Fin.elim0 i
    subst hw; rfl
  | r + 1, w => by
    have htail : Fin.tail (fun i : Fin (r + 1) ↦ (w i).succ) = fun i ↦ (Fin.tail w i).succ := rfl
    rw [splitWord_succ_succ _ (j := w 0) rfl, htail, splitWord_comp_succ (Fin.tail w)]
    simp [Fin.cons_self_tail]

lemma eq_comp_succ_of_splitWord_tan_eq : ∀ {r : ℕ} (w : Fin r → Fin (n + 1)),
    (splitWord w).2.1 = r → ∃ w' : Fin r → Fin n, w = fun i ↦ (w' i).succ
  | 0, w, _ => ⟨Fin.elim0, funext fun i ↦ Fin.elim0 i⟩
  | r + 1, w, h => by
    rcases Fin.eq_zero_or_eq_succ (w 0) with h0 | ⟨j, hj⟩
    · rw [splitWord_succ_zero w h0] at h
      have hsum := splitWord_sum (Fin.tail w)
      dsimp only at h
      omega
    · rw [splitWord_succ_succ w hj] at h
      obtain ⟨w', hw'⟩ := eq_comp_succ_of_splitWord_tan_eq (Fin.tail w) (by simpa using h)
      refine ⟨Fin.cons j w', funext fun i ↦ ?_⟩
      refine Fin.cases ?_ ?_ i
      · simpa using hj
      · intro t
        have := congrFun hw' t
        simpa [Fin.tail] using this

/-- Map a multi-word in $\mathbb{R}^{n+1}$ to its tangential part in $\mathbb{R}^n$. -/
def tanMultiWord (α : MultiWord (n + 1) k) : MultiWord n k :=
  ⟨⟨(splitWord α.2).2.1, by have := splitWord_sum α.2; have := α.1.2; omega⟩, (splitWord α.2).2.2⟩

/-- Partial Fourier transform turns an iterated coordinate derivative word in $\mathbb{R}^{n+1}$
into `(2πiζ)^{m₀}` times the tangential iterated derivative of `partialFourierX u ζ`. -/
lemma partialFourierX_iteratedLineDerivOp (u : 𝓢(TauCeti.CoordinateSpace (n + 1), ℂ)) (ζ : ℝ) :
    ∀ {r : ℕ} (w : Fin r → Fin (n + 1)),
      partialFourierX (∂^{fun i : Fin r ↦ EuclideanSpace.single (w i) (1 : ℝ)} u) ζ =
        ((2 * π * Complex.I * (ζ : ℂ)) ^ (splitWord w).1) •
          ∂^{fun i : Fin (splitWord w).2.1 ↦
            EuclideanSpace.single ((splitWord w).2.2 i) (1 : ℝ)} (partialFourierX u ζ)
  | 0, w => by
    simp [splitWord, LineDeriv.iteratedLineDerivOp_fin_zero]
  | r + 1, w => by
    have ih := partialFourierX_iteratedLineDerivOp u ζ (Fin.tail w)
    rw [LineDeriv.iteratedLineDerivOp_succ_left]
    rcases Fin.eq_zero_or_eq_succ (w 0) with h0 | ⟨j, hj⟩
    · rw [h0, partialFourierX_lineDerivOp_zero,
        show Fin.tail (fun i : Fin (r + 1) ↦ EuclideanSpace.single (w i) (1 : ℝ)) =
          fun i ↦ EuclideanSpace.single (Fin.tail w i) (1 : ℝ) from rfl,
        ih, splitWord_succ_zero w h0, smul_smul, pow_succ']
    · rw [hj, partialFourierX_lineDerivOp_succ,
        show Fin.tail (fun i : Fin (r + 1) ↦ EuclideanSpace.single (w i) (1 : ℝ)) =
          fun i ↦ EuclideanSpace.single (Fin.tail w i) (1 : ℝ) from rfl,
        ih, splitWord_succ_succ w hj, LineDeriv.lineDerivOp_smul]
      congr 1

/-- Tangential boundary slice operator `N.sliceOp ζ : CoordDiffOp n k` obtained from an
$x_0$-independent operator `N : CoordDiffOp (n + 1) k` by replacing $\partial_{x_0}$ with
multiplication by $2\pi i \zeta$. -/
def CoordDiffOp.sliceOp (N : CoordDiffOp (n + 1) k) (ζ : ℝ) : CoordDiffOp n k where
  coeff β z :=
    ∑ α : MultiWord (n + 1) k,
      if tanMultiWord α = β then
        ((2 * π * Complex.I * (ζ : ℂ)) ^ (splitWord α.2).1) * N.coeff α (consCoord 0 z)
      else 0
  smooth β := by
    refine ContDiff.sum fun α _ ↦ ?_
    by_cases h : tanMultiWord α = β
    · simp only [h, ↓reduceIte]
      have hcons : ContDiff ℝ ∞ (fun z : TauCeti.CoordinateSpace n ↦ consCoord 0 z) := by
        have heq : (fun z : TauCeti.CoordinateSpace n ↦ consCoord 0 z) =
            fun z ↦ consCoordLin n (0, z) := rfl
        rw [heq]
        exact (consCoordLin n).contDiff.comp (contDiff_const.prodMk contDiff_id)
      exact contDiff_const.mul ((N.smooth α).comp hcons)
    · simp only [h, ↓reduceIte]
      exact contDiff_const

lemma CoordDiffOp.sliceOp_applySchwartz (N : CoordDiffOp (n + 1) k) (ζ : ℝ)
    (g : 𝓢(TauCeti.CoordinateSpace n, ℂ)) (z : TauCeti.CoordinateSpace n) :
    (N.sliceOp ζ).applySchwartz g z =
      ∑ α : MultiWord (n + 1) k,
        N.coeff α (consCoord 0 z) *
          (((2 * π * Complex.I * (ζ : ℂ)) ^ (splitWord α.2).1) *
            ∂^{fun i : Fin (splitWord α.2).2.1 ↦
              EuclideanSpace.single ((splitWord α.2).2.2 i) (1 : ℝ)} g z) := by
  rw [CoordDiffOp.applySchwartz_def]
  simp only [CoordDiffOp.sliceOp, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  have h1 : ∀ β : MultiWord n k,
      (if tanMultiWord α = β then
        (2 * π * Complex.I * (ζ : ℂ)) ^ (splitWord α.2).1 * N.coeff α (consCoord 0 z)
      else 0) * ∂^{fun i : Fin β.1.1 ↦ EuclideanSpace.single (β.2 i) (1 : ℝ)} g z =
      if tanMultiWord α = β then
        ((2 * π * Complex.I * (ζ : ℂ)) ^ (splitWord α.2).1 * N.coeff α (consCoord 0 z)) *
          ∂^{fun i : Fin β.1.1 ↦ EuclideanSpace.single (β.2 i) (1 : ℝ)} g z
      else 0 := fun β ↦ by split_ifs <;> simp
  simp only [h1, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  change ((2 * π * Complex.I * (ζ : ℂ)) ^ (splitWord α.2).1 * N.coeff α (consCoord 0 z)) *
    ∂^{fun i : Fin (splitWord α.2).2.1 ↦
      EuclideanSpace.single ((splitWord α.2).2.2 i) (1 : ℝ)} g z = _
  ring

private lemma integrable_schwartz_consCoord (v : 𝓢(TauCeti.CoordinateSpace (n + 1), ℂ))
    (z : TauCeti.CoordinateSpace n) :
    Integrable (fun x : ℝ ↦ v (consCoord x z)) volume := by
  have hcont : Continuous (fun x : ℝ ↦ v (consCoord x z)) :=
    v.continuous.comp ((consCoordLin n).continuous.comp (continuous_id.prodMk continuous_const))
  obtain ⟨C₀, hC₀⟩ := v.decay' 0 0
  obtain ⟨C₂, hC₂⟩ := v.decay' 2 0
  have hdom : Integrable (fun x : ℝ ↦ (C₀ + C₂) * (1 + x ^ 2)⁻¹) volume :=
    integrable_inv_one_add_sq.const_mul (C₀ + C₂)
  refine hdom.mono' hcont.aestronglyMeasurable (.of_forall fun x ↦ ?_)
  have h0 : ‖v (consCoord x z)‖ ≤ C₀ := by
    have h := hC₀ (consCoord x z)
    rw [pow_zero, one_mul, norm_iteratedFDeriv_zero] at h
    exact h
  have h2 : ‖consCoord x z‖ ^ 2 * ‖v (consCoord x z)‖ ≤ C₂ := by
    have h := hC₂ (consCoord x z)
    rw [norm_iteratedFDeriv_zero] at h
    exact h
  have hxsq : x ^ 2 ≤ ‖consCoord x z‖ ^ 2 := by
    rw [norm_consCoord_sq]
    nlinarith [sq_nonneg ‖z‖]
  have h1x : 0 < 1 + x ^ 2 := by positivity
  rw [le_mul_inv_iff₀ h1x]
  calc ‖v (consCoord x z)‖ * (1 + x ^ 2)
      = ‖v (consCoord x z)‖ + x ^ 2 * ‖v (consCoord x z)‖ := by ring
    _ ≤ C₀ + ‖consCoord x z‖ ^ 2 * ‖v (consCoord x z)‖ := by
        nlinarith [norm_nonneg (v (consCoord x z))]
    _ ≤ C₀ + C₂ := by linarith

/-- Partial Fourier transform intertwines an $x_0$-independent operator `N` with `N.sliceOp ζ`. -/
lemma CoordDiffOp.sliceOp_applySchwartz_partialFourierX (N : CoordDiffOp (n + 1) k)
    (hN : ∀ α x z, N.coeff α (consCoord x z) = N.coeff α (consCoord 0 z))
    (u : 𝓢(TauCeti.CoordinateSpace (n + 1), ℂ)) (ζ : ℝ) (z : TauCeti.CoordinateSpace n) :
    (N.sliceOp ζ).applySchwartz (partialFourierX u ζ) z =
      ∫ x : ℝ, 𝐞 (-(x * ζ)) • N.applySchwartz u (consCoord x z) := by
  rw [CoordDiffOp.sliceOp_applySchwartz]
  have hterm : ∀ α : MultiWord (n + 1) k,
      N.coeff α (consCoord 0 z) *
        (((2 * π * Complex.I * (ζ : ℂ)) ^ (splitWord α.2).1) *
          ∂^{fun i : Fin (splitWord α.2).2.1 ↦
            EuclideanSpace.single ((splitWord α.2).2.2 i) (1 : ℝ)} (partialFourierX u ζ) z) =
      ∫ x : ℝ, 𝐞 (-(x * ζ)) • (N.coeff α (consCoord x z) *
        ∂^{fun i : Fin α.1.1 ↦ EuclideanSpace.single (α.2 i) (1 : ℝ)} u (consCoord x z)) := by
    intro α
    have hp := congrArg (fun f : 𝓢(TauCeti.CoordinateSpace n, ℂ) ↦ f z)
      (partialFourierX_iteratedLineDerivOp u ζ α.2)
    rw [partialFourierX_apply] at hp
    change N.coeff α (consCoord 0 z) *
      (((2 * π * Complex.I * (ζ : ℂ)) ^ (splitWord α.2).1 •
        ∂^{fun i : Fin (splitWord α.2).2.1 ↦
          EuclideanSpace.single ((splitWord α.2).2.2 i) (1 : ℝ)} (partialFourierX u ζ)) z) = _
    rw [← hp, ← MeasureTheory.integral_const_mul]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    simp only [hN α x z, Circle.smul_def, smul_eq_mul]
    ring
  simp_rw [hterm]
  rw [← integral_finsetSum]
  · refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    rw [CoordDiffOp.applySchwartz_def]
    simp only [Circle.smul_def, smul_eq_mul, Finset.mul_sum]
  · intro α _
    let du := ∂^{fun i : Fin α.1.1 ↦ EuclideanSpace.single (α.2 i) (1 : ℝ)} u
    have hbase : Integrable (fun x : ℝ ↦ du (consCoord x z)) volume :=
      integrable_schwartz_consCoord du z
    have hcont : Continuous (fun x : ℝ ↦
        𝐞 (-(x * ζ)) • (N.coeff α (consCoord x z) * du (consCoord x z))) := by
      have h1 : Continuous (fun x : ℝ ↦ 𝐞 (-(x * ζ))) :=
        Real.continuous_fourierChar.comp (continuous_id.mul continuous_const).neg
      have h2 : Continuous (fun x : ℝ ↦ N.coeff α (consCoord x z)) :=
        (N.smooth α).continuous.comp
          ((consCoordLin n).continuous.comp (continuous_id.prodMk continuous_const))
      have h3 : Continuous (fun x : ℝ ↦ du (consCoord x z)) :=
        du.continuous.comp
          ((consCoordLin n).continuous.comp (continuous_id.prodMk continuous_const))
      exact h1.smul (h2.mul h3)
    refine (hbase.norm.const_mul ‖N.coeff α (consCoord 0 z)‖).mono' hcont.aestronglyMeasurable
      (.of_forall fun x ↦ ?_)
    rw [hN α x z, Circle.smul_def, smul_eq_mul, norm_mul, Circle.norm_coe, one_mul, norm_mul]

/-- The principal symbol of `N.sliceOp ζ` at `(z, η)` equals `N.principalPoly (0, z) (0, η)`. -/
lemma CoordDiffOp.sliceOp_principalPoly (N : CoordDiffOp (n + 1) k) (ζ : ℝ)
    (z η : TauCeti.CoordinateSpace n) :
    (N.sliceOp ζ).principalPoly z η = N.principalPoly (consCoord 0 z) (consCoord 0 η) := by
  rw [CoordDiffOp.principalPoly_def, CoordDiffOp.principalPoly_def]
  have hcoeff : ∀ w' : Fin k → Fin n,
      (N.sliceOp ζ).coeff ⟨Fin.last k, w'⟩ z =
        N.coeff ⟨Fin.last k, fun i ↦ (w' i).succ⟩ (consCoord 0 z) := by
    intro w'
    change ∑ α : MultiWord (n + 1) k,
        (if tanMultiWord α = ⟨Fin.last k, w'⟩ then
          (2 * π * Complex.I * (ζ : ℂ)) ^ (splitWord α.2).1 * N.coeff α (consCoord 0 z)
        else 0) = _
    let α₀ : MultiWord (n + 1) k := ⟨Fin.last k, fun i ↦ (w' i).succ⟩
    have hα₀ : tanMultiWord α₀ = ⟨Fin.last k, w'⟩ := by
      have hsp := splitWord_comp_succ w'
      refine Sigma.ext (Fin.ext ?_) ?_
      · change (splitWord (fun i ↦ (w' i).succ)).2.1 = (Fin.last k).1
        rw [hsp, Fin.val_last]
      · change HEq (splitWord (fun i ↦ (w' i).succ)).2.2 w'
        rw [hsp]
    have huniq : ∀ α : MultiWord (n + 1) k, tanMultiWord α = ⟨Fin.last k, w'⟩ → α = α₀ := by
      intro α hα
      have hlen : (splitWord α.2).2.1 = k := by
        have := congrArg (fun β : MultiWord n k ↦ β.1.1) hα
        simpa [tanMultiWord] using this
      have hsum := splitWord_sum α.2
      have hle : α.1.1 ≤ k := Nat.le_of_lt_succ α.1.2
      have hα1 : α.1 = Fin.last k := Fin.ext (by rw [Fin.val_last]; omega)
      rcases α with ⟨r, w⟩
      dsimp only at hα1 hlen hα
      subst hα1
      obtain ⟨w₁, rfl⟩ := eq_comp_succ_of_splitWord_tan_eq w hlen
      have hsp := splitWord_comp_succ w₁
      have hw₁ : w₁ = w' := by
        have h2 : HEq (splitWord (fun i ↦ (w₁ i).succ)).2.2 w' := (Sigma.mk.inj hα).2
        rw [hsp] at h2
        exact eq_of_heq h2
      subst hw₁
      rfl
    rw [Finset.sum_eq_single α₀]
    · simp only [hα₀, ↓reduceIte, α₀, splitWord_comp_succ, pow_zero, one_mul]
    · intro α _ hne
      have : tanMultiWord α ≠ ⟨Fin.last k, w'⟩ := fun h ↦ hne (huniq α h)
      simp [this]
    · intro h; exact absurd (Finset.mem_univ α₀) h
  simp_rw [hcoeff]
  have hsplit : ∀ w : Fin k → Fin (n + 1),
      (∏ i : Fin k, (Complex.I * (consCoord 0 η (w i) : ℂ))) =
        if ∃ w' : Fin k → Fin n, w = fun i ↦ (w' i).succ then
          ∏ i : Fin k, (Complex.I * (consCoord 0 η (w i) : ℂ))
        else 0 := by
    intro w
    by_cases h : ∃ w' : Fin k → Fin n, w = fun i ↦ (w' i).succ
    · simp [h]
    · simp only [h, ↓reduceIte]
      have hex0 : ∃ i : Fin k, w i = 0 := by
        by_contra hno
        push Not at hno
        refine h ⟨fun i ↦ (w i).pred (hno i), funext fun i ↦ ?_⟩
        exact (Fin.succ_pred (w i) (hno i)).symm
      obtain ⟨i₀, hi₀⟩ := hex0
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀, consCoord_zero])
  symm
  let S : Finset (Fin k → Fin (n + 1)) :=
    Finset.univ.filter (fun w : Fin k → Fin (n + 1) ↦
      ∃ w' : Fin k → Fin n, w = fun i ↦ (w' i).succ)
  calc ∑ w : Fin k → Fin (n + 1),
        N.coeff ⟨Fin.last k, w⟩ (consCoord 0 z) *
          ∏ i : Fin k, (Complex.I * (consCoord 0 η (w i) : ℂ))
      = ∑ w ∈ S,
          N.coeff ⟨Fin.last k, w⟩ (consCoord 0 z) *
            ∏ i : Fin k, (Complex.I * (consCoord 0 η (w i) : ℂ)) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        by_cases h : ∃ w' : Fin k → Fin n, w = fun i ↦ (w' i).succ
        · simp [h]
        · rw [hsplit w]; simp [h]
    _ = ∑ w' : Fin k → Fin n,
          N.coeff ⟨Fin.last k, fun i ↦ (w' i).succ⟩ (consCoord 0 z) *
            ∏ i : Fin k, (Complex.I * (η (w' i) : ℂ)) := by
        refine Finset.sum_bij (fun (w : Fin k → Fin (n + 1)) (hw : w ∈ S) ↦
            (Finset.mem_filter.mp hw).2.choose) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro w₁ hw₁ w₂ hw₂ hEq
          have h1 := (Finset.mem_filter.mp hw₁).2.choose_spec
          have h2 := (Finset.mem_filter.mp hw₂).2.choose_spec
          rw [h1, h2, hEq]
        · intro w' _
          have hmem : (fun i ↦ (w' i).succ) ∈ S :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨w', rfl⟩⟩
          refine ⟨fun i ↦ (w' i).succ, hmem, ?_⟩
          have hs := (Finset.mem_filter.mp hmem).2.choose_spec
          funext i
          exact Fin.succ_injective _ (congrFun hs i).symm
        · intro w hw
          have hs := (Finset.mem_filter.mp hw).2.choose_spec
          conv_lhs => rw [hs]
          simp only [consCoord_succ]
          rfl

end BoundarySlice

/-! ### Section 3: Agmon Product-Wave Calculus and Uniform Parameter Ellipticity -/

section AgmonElliptic

variable {n k : ℕ}

private lemma inner_single_one_coord {d : ℕ} (ξ : TauCeti.CoordinateSpace d) (j : Fin d) :
    ⟪ξ, EuclideanSpace.single j (1 : ℝ)⟫ = ξ j := by
  simp [EuclideanSpace.inner_single_right]

private lemma lineDerivOp_zero_prodWave (ζ : ℝ) (ψ : 𝓢(ℝ, ℂ))
    (g : 𝓢(TauCeti.CoordinateSpace n, ℂ)) :
    ∂_{EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)} (prodWave ζ ψ g) =
      (2 * π * Complex.I * (ζ : ℂ)) • prodWave ζ ψ g + prodWave ζ (∂_{(1 : ℝ)} ψ) g := by
  have hF : 𝓕 (∂_{EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)} (prodWave ζ ψ g)) =
      𝓕 ((2 * π * Complex.I * (ζ : ℂ)) • prodWave ζ ψ g + prodWave ζ (∂_{(1 : ℝ)} ψ) g) := by
    ext p
    rw [← consCoord_head_tail p, SchwartzMap.fourier_lineDerivOp_apply,
      FourierTransform.fourier_add, FourierTransform.fourier_smul,
      add_apply, smul_apply, fourier_prodWave, fourier_prodWave,
      SchwartzMap.fourier_lineDerivOp_apply, inner_single_one_coord, consCoord_zero]
    simp only [RCLike.inner_apply, conj_trivial, one_mul, smul_eq_mul, Complex.ofReal_sub]
    ring
  have h1 : 𝓕⁻ (𝓕 (∂_{EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)} (prodWave ζ ψ g))) =
      ∂_{EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)} (prodWave ζ ψ g) :=
    FourierPair.fourierInv_fourier_eq _
  have h2 : 𝓕⁻ (𝓕 ((2 * π * Complex.I * (ζ : ℂ)) • prodWave ζ ψ g +
        prodWave ζ (∂_{(1 : ℝ)} ψ) g)) =
      (2 * π * Complex.I * (ζ : ℂ)) • prodWave ζ ψ g + prodWave ζ (∂_{(1 : ℝ)} ψ) g :=
    FourierPair.fourierInv_fourier_eq _
  rw [← h1, hF, h2]

private lemma lineDerivOp_succ_prodWave (ζ : ℝ) (ψ : 𝓢(ℝ, ℂ))
    (g : 𝓢(TauCeti.CoordinateSpace n, ℂ)) (j : Fin n) :
    ∂_{EuclideanSpace.single j.succ (1 : ℝ)} (prodWave ζ ψ g) =
      prodWave ζ ψ (∂_{EuclideanSpace.single j (1 : ℝ)} g) := by
  have hF : 𝓕 (∂_{EuclideanSpace.single j.succ (1 : ℝ)} (prodWave ζ ψ g)) =
      𝓕 (prodWave ζ ψ (∂_{EuclideanSpace.single j (1 : ℝ)} g)) := by
    ext p
    rw [← consCoord_head_tail p, SchwartzMap.fourier_lineDerivOp_apply,
      fourier_prodWave, fourier_prodWave, SchwartzMap.fourier_lineDerivOp_apply,
      inner_single_one_coord, inner_single_one_coord, consCoord_succ]
    simp only [smul_eq_mul]
    ring
  have h1 : 𝓕⁻ (𝓕 (∂_{EuclideanSpace.single j.succ (1 : ℝ)} (prodWave ζ ψ g))) =
      ∂_{EuclideanSpace.single j.succ (1 : ℝ)} (prodWave ζ ψ g) :=
    FourierPair.fourierInv_fourier_eq _
  have h2 : 𝓕⁻ (𝓕 (prodWave ζ ψ (∂_{EuclideanSpace.single j (1 : ℝ)} g))) =
      prodWave ζ ψ (∂_{EuclideanSpace.single j (1 : ℝ)} g) :=
    FourierPair.fourierInv_fourier_eq _
  rw [← h1, hF, h2]

private lemma exists_iteratedLineDerivOp_prodWave_decomp :
    ∀ {r : ℕ} (w : Fin r → Fin (n + 1)) (ψ : 𝓢(ℝ, ℂ)),
      ∃ L : List (ℕ × 𝓢(ℝ, ℂ)),
        (∀ p ∈ L, p.1 + (splitWord w).2.1 + 1 ≤ r) ∧
        ∀ (ζ : ℝ) (g : 𝓢(TauCeti.CoordinateSpace n, ℂ)),
          ∂^{fun i : Fin r ↦ EuclideanSpace.single (w i) (1 : ℝ)} (prodWave ζ ψ g) =
            ((2 * π * Complex.I * (ζ : ℂ)) ^ (splitWord w).1) •
              prodWave ζ ψ (∂^{fun i : Fin (splitWord w).2.1 ↦
                EuclideanSpace.single ((splitWord w).2.2 i) (1 : ℝ)} g) +
            (L.map fun p ↦ ((2 * π * Complex.I * (ζ : ℂ)) ^ p.1) •
              prodWave ζ p.2 (∂^{fun i : Fin (splitWord w).2.1 ↦
                EuclideanSpace.single ((splitWord w).2.2 i) (1 : ℝ)} g)).sum
  | 0, w, ψ => by
    refine ⟨[], by simp, fun ζ g ↦ ?_⟩
    simp [splitWord, LineDeriv.iteratedLineDerivOp_fin_zero]
  | r + 1, w, ψ => by
    obtain ⟨L, hL_ord, hL_eq⟩ := exists_iteratedLineDerivOp_prodWave_decomp (Fin.tail w) ψ
    rcases Fin.eq_zero_or_eq_succ (w 0) with h0 | ⟨j, hj⟩
    · let L' : List (ℕ × 𝓢(ℝ, ℂ)) :=
        ((splitWord (Fin.tail w)).1, ∂_{(1 : ℝ)} ψ) ::
          (L.map (fun p ↦ (p.1 + 1, p.2)) ++ L.map (fun p ↦ (p.1, ∂_{(1 : ℝ)} p.2)))
      refine ⟨L', ?_, fun ζ g ↦ ?_⟩
      · intro p hp
        rw [splitWord_succ_zero w h0]
        simp only [L', List.mem_cons, List.mem_append, List.mem_map] at hp
        rcases hp with rfl | ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
        · have := splitWord_sum (Fin.tail w); dsimp only; omega
        · have := hL_ord q hq; dsimp only; omega
        · have := hL_ord q hq; dsimp only; omega
      · let H := ∂^{fun i : Fin (splitWord (Fin.tail w)).2.1 ↦
            EuclideanSpace.single ((splitWord (Fin.tail w)).2.2 i) (1 : ℝ)} g
        rw [LineDeriv.iteratedLineDerivOp_succ_left]
        have htail : Fin.tail (fun i : Fin (r + 1) ↦ EuclideanSpace.single (w i) (1 : ℝ)) =
            fun i ↦ EuclideanSpace.single (Fin.tail w i) (1 : ℝ) := rfl
        rw [htail, h0, hL_eq ζ g, splitWord_succ_zero w h0, LineDeriv.lineDerivOp_add,
          LineDeriv.lineDerivOp_smul, lineDerivOp_zero_prodWave, smul_add, smul_smul, ← pow_succ]
        have hmap : ∀ (M : List (ℕ × 𝓢(ℝ, ℂ))),
            ∂_{EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)}
              ((M.map fun p ↦ ((2 * π * Complex.I * (ζ : ℂ)) ^ p.1) • prodWave ζ p.2 H).sum) =
            ((M.map (fun p ↦ (p.1 + 1, p.2))).map
                fun p ↦ ((2 * π * Complex.I * (ζ : ℂ)) ^ p.1) • prodWave ζ p.2 H).sum +
              ((M.map (fun p ↦ (p.1, ∂_{(1 : ℝ)} p.2))).map
                fun p ↦ ((2 * π * Complex.I * (ζ : ℂ)) ^ p.1) • prodWave ζ p.2 H).sum := by
          intro M
          induction M with
          | nil => simp
          | cons q M ih =>
            simp only [List.map_cons, List.sum_cons, LineDeriv.lineDerivOp_add,
              LineDeriv.lineDerivOp_smul, lineDerivOp_zero_prodWave, smul_add, smul_smul,
              ← pow_succ, ih]
            abel
        change _ + ∂_{EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)}
          ((L.map fun p ↦ ((2 * π * Complex.I * (ζ : ℂ)) ^ p.1) • prodWave ζ p.2 H).sum) = _
        rw [hmap L]
        simp only [L', List.map_cons, List.sum_cons, List.map_append, List.sum_append]
        abel
    · refine ⟨L, ?_, fun ζ g ↦ ?_⟩
      · intro p hp
        rw [splitWord_succ_succ w hj]
        have := hL_ord p hp
        dsimp only
        omega
      · rw [LineDeriv.iteratedLineDerivOp_succ_left]
        have htail : Fin.tail (fun i : Fin (r + 1) ↦ EuclideanSpace.single (w i) (1 : ℝ)) =
            fun i ↦ EuclideanSpace.single (Fin.tail w i) (1 : ℝ) := rfl
        rw [htail, hj, hL_eq ζ g, splitWord_succ_succ w hj, LineDeriv.lineDerivOp_add,
          LineDeriv.lineDerivOp_smul, lineDerivOp_succ_prodWave]
        have hmap : ∀ (M : List (ℕ × 𝓢(ℝ, ℂ))) (H : 𝓢(TauCeti.CoordinateSpace n, ℂ)),
            ∂_{EuclideanSpace.single j.succ (1 : ℝ)}
              ((M.map fun p ↦ ((2 * π * Complex.I * (ζ : ℂ)) ^ p.1) • prodWave ζ p.2 H).sum) =
            (M.map fun p ↦ ((2 * π * Complex.I * (ζ : ℂ)) ^ p.1) •
              prodWave ζ p.2 (∂_{EuclideanSpace.single j (1 : ℝ)} H)).sum := by
          intro M H
          induction M with
          | nil => simp
          | cons q M ih =>
            simp only [List.map_cons, List.sum_cons, LineDeriv.lineDerivOp_add,
              LineDeriv.lineDerivOp_smul, lineDerivOp_succ_prodWave, ih]
        have hH : ∂_{EuclideanSpace.single j (1 : ℝ)}
            (∂^{fun i : Fin (splitWord (Fin.tail w)).2.1 ↦
              EuclideanSpace.single ((splitWord (Fin.tail w)).2.2 i) (1 : ℝ)} g) =
            ∂^{fun i : Fin ((splitWord (Fin.tail w)).2.1 + 1) ↦
              EuclideanSpace.single (Fin.cons j (splitWord (Fin.tail w)).2.2 i) (1 : ℝ)} g := by
          rw [LineDeriv.iteratedLineDerivOp_succ_left]
          rfl
        rw [hmap, hH]

private lemma norm_fourier_iteratedLineDerivOp_sq_le :
    ∀ {r' : ℕ} (w' : Fin r' → Fin n) (g : 𝓢(TauCeti.CoordinateSpace n, ℂ))
      (ζ : ℝ) (η : TauCeti.CoordinateSpace n),
      ‖𝓕 (∂^{fun i : Fin r' ↦ EuclideanSpace.single (w' i) (1 : ℝ)} g) η‖ ^ 2 ≤
        ((2 * π) ^ 2 * (1 + ζ ^ 2 + ‖η‖ ^ 2)) ^ r' * ‖𝓕 g η‖ ^ 2
  | 0, w', g, ζ, η => by
    simp [LineDeriv.iteratedLineDerivOp_fin_zero]
  | r' + 1, w', g, ζ, η => by
    have ih := norm_fourier_iteratedLineDerivOp_sq_le (Fin.tail w') g ζ η
    rw [LineDeriv.iteratedLineDerivOp_succ_left, SchwartzMap.fourier_lineDerivOp_apply,
      inner_single_one_coord, norm_smul, mul_pow]
    have hcoeff : ‖2 * π * Complex.I * (η (w' 0) : ℂ)‖ ^ 2 ≤
        (2 * π) ^ 2 * (1 + ζ ^ 2 + ‖η‖ ^ 2) := by
      have h1 : ‖2 * π * Complex.I * (η (w' 0) : ℂ)‖ = (2 * π) * |η (w' 0)| := by
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
          Complex.norm_real, Complex.norm_ofNat, Real.norm_of_nonneg pi_pos.le, Real.norm_eq_abs]
      rw [h1, mul_pow, sq_abs]
      have hcoord : (η (w' 0)) ^ 2 ≤ ‖η‖ ^ 2 := by
        have hle : ‖η (w' 0)‖ ≤ ‖η‖ := PiLp.norm_apply_le η (w' 0)
        rw [Real.norm_eq_abs] at hle
        nlinarith [sq_abs (η (w' 0)), abs_nonneg (η (w' 0)), norm_nonneg η]
      nlinarith [sq_nonneg (2 * π), sq_nonneg ζ]
    rw [pow_succ' _ r']
    calc ‖2 * π * Complex.I * (η (w' 0) : ℂ)‖ ^ 2 *
          ‖𝓕 (∂^{Fin.tail (fun i : Fin (r' + 1) ↦
              EuclideanSpace.single (w' i) (1 : ℝ))} g) η‖ ^ 2
        ≤ ((2 * π) ^ 2 * (1 + ζ ^ 2 + ‖η‖ ^ 2)) *
          (((2 * π) ^ 2 * (1 + ζ ^ 2 + ‖η‖ ^ 2)) ^ r' * ‖𝓕 g η‖ ^ 2) :=
          mul_le_mul hcoeff ih (sq_nonneg _) (by positivity)
      _ = ((2 * π) ^ 2 * (1 + ζ ^ 2 + ‖η‖ ^ 2)) *
          ((2 * π) ^ 2 * (1 + ζ ^ 2 + ‖η‖ ^ 2)) ^ r' * ‖𝓕 g η‖ ^ 2 := by ring

lemma paramSobolevNormSq_pow_iteratedLineDerivOp_le (s : ℝ) (b : ℕ) {r' : ℕ}
    (w' : Fin r' → Fin n) (ζ : ℝ) (g : 𝓢(TauCeti.CoordinateSpace n, ℂ)) :
    ‖(2 * π * Complex.I * (ζ : ℂ)) ^ b‖ ^ 2 *
        paramSobolevNormSq s ζ (∂^{fun i : Fin r' ↦ EuclideanSpace.single (w' i) (1 : ℝ)} g) ≤
      (2 * π) ^ (2 * (b + r')) * paramSobolevNormSq (s + ((b + r' : ℕ) : ℝ)) ζ g := by
  rw [paramSobolevNormSq_def, paramSobolevNormSq_def, ← integral_const_mul, ← integral_const_mul]
  refine integral_mono
    ((integrable_paramSobolevIntegrand s ζ _).const_mul _)
    ((integrable_paramSobolevIntegrand (s + ((b + r' : ℕ) : ℝ)) ζ g).const_mul _) fun η ↦ ?_
  have hb : ‖(2 * π * Complex.I * (ζ : ℂ)) ^ b‖ ^ 2 ≤
      ((2 * π) ^ 2 * (1 + ζ ^ 2 + ‖η‖ ^ 2)) ^ b := by
    have h1 : ‖2 * π * Complex.I * (ζ : ℂ)‖ = (2 * π) * |ζ| := by
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Complex.norm_real, Complex.norm_ofNat, Real.norm_of_nonneg pi_pos.le, Real.norm_eq_abs]
    rw [norm_pow, ← pow_mul, mul_comm b 2, pow_mul, h1, mul_pow, sq_abs]
    refine pow_le_pow_left₀ (by positivity) ?_ b
    nlinarith [sq_nonneg (2 * π), sq_nonneg ‖η‖]
  have hr := norm_fourier_iteratedLineDerivOp_sq_le w' g ζ η
  have hbase : 0 < 1 + ζ ^ 2 + ‖η‖ ^ 2 := by positivity
  have hrpow : (1 + ζ ^ 2 + ‖η‖ ^ 2) ^ s * (1 + ζ ^ 2 + ‖η‖ ^ 2) ^ (b + r') =
      (1 + ζ ^ 2 + ‖η‖ ^ 2) ^ (s + ((b + r' : ℕ) : ℝ)) := by
    rw [← Real.rpow_natCast (1 + ζ ^ 2 + ‖η‖ ^ 2) (b + r'), ← Real.rpow_add hbase]
  calc ‖(2 * π * Complex.I * (ζ : ℂ)) ^ b‖ ^ 2 *
        ((1 + ζ ^ 2 + ‖η‖ ^ 2) ^ s *
          ‖𝓕 (∂^{fun i : Fin r' ↦ EuclideanSpace.single (w' i) (1 : ℝ)} g) η‖ ^ 2)
      = (1 + ζ ^ 2 + ‖η‖ ^ 2) ^ s *
        (‖(2 * π * Complex.I * (ζ : ℂ)) ^ b‖ ^ 2 *
          ‖𝓕 (∂^{fun i : Fin r' ↦ EuclideanSpace.single (w' i) (1 : ℝ)} g) η‖ ^ 2) := by ring
    _ ≤ (1 + ζ ^ 2 + ‖η‖ ^ 2) ^ s *
        (((2 * π) ^ 2 * (1 + ζ ^ 2 + ‖η‖ ^ 2)) ^ b *
          (((2 * π) ^ 2 * (1 + ζ ^ 2 + ‖η‖ ^ 2)) ^ r' * ‖𝓕 g η‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul hb hr (sq_nonneg _) (by positivity)) (by positivity)
    _ = (2 * π) ^ (2 * (b + r')) *
        (((1 + ζ ^ 2 + ‖η‖ ^ 2) ^ s * (1 + ζ ^ 2 + ‖η‖ ^ 2) ^ (b + r')) * ‖𝓕 g η‖ ^ 2) := by
        have hpb : ((2 * π) ^ 2 * (1 + ζ ^ 2 + ‖η‖ ^ 2)) ^ b =
            (2 * π) ^ (2 * b) * (1 + ζ ^ 2 + ‖η‖ ^ 2) ^ b := by
          rw [mul_pow, ← pow_mul]
        have hpr : ((2 * π) ^ 2 * (1 + ζ ^ 2 + ‖η‖ ^ 2)) ^ r' =
            (2 * π) ^ (2 * r') * (1 + ζ ^ 2 + ‖η‖ ^ 2) ^ r' := by
          rw [mul_pow, ← pow_mul]
        rw [hpb, hpr, mul_add, pow_add, pow_add]
        ring
    _ = (2 * π) ^ (2 * (b + r')) *
        ((1 + ζ ^ 2 + ‖η‖ ^ 2) ^ (s + ((b + r' : ℕ) : ℝ)) * ‖𝓕 g η‖ ^ 2) := by rw [hrpow]

private lemma exists_1d_schwartz_cutoff {a b : ℝ} (_hab : a < b) :
    ∃ ψ : 𝓢(ℝ, ℂ),
      HasCompactSupport (ψ : ℝ → ℂ) ∧
      tsupport (ψ : ℝ → ℂ) ⊆ Ioo (a - 1) (b + 1) ∧
      (∀ᶠ x in 𝓝ˢ (Icc a b), ψ x = 1) := by
  have hsub : Icc a b ⊆ interior (Icc (a - 1 / 2) (b + 1 / 2)) := by
    rw [interior_Icc]
    intro x hx
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  obtain ⟨f, h1, h0, -⟩ :=
    exists_contMDiffMap_one_nhds_of_subset_interior (I := 𝓘(ℝ, ℝ)) (n := (⊤ : ℕ∞))
      isClosed_Icc hsub
  have hf_supp : Function.support (fun x : ℝ ↦ (f x : ℂ)) ⊆ Icc (a - 1 / 2) (b + 1 / 2) := by
    intro x hx
    by_contra hnx
    exact hx (by simp [h0 x hnx])
  have hf_cs : HasCompactSupport (fun x : ℝ ↦ (f x : ℂ)) :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc hf_supp
  have hf_sm : ContDiff ℝ ∞ (fun x : ℝ ↦ (f x : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contMDiff_iff_contDiff.mp (by exact_mod_cast f.contMDiff))
  let ψ : 𝓢(ℝ, ℂ) := hf_cs.toSchwartzMap hf_sm
  have hcoe : (ψ : ℝ → ℂ) = fun x ↦ (f x : ℂ) :=
    funext (HasCompactSupport.toSchwartzMap_toFun hf_cs hf_sm)
  refine ⟨ψ, hcoe ▸ hf_cs, ?_, ?_⟩
  · rw [hcoe]
    refine (closure_minimal hf_supp isClosed_Icc).trans fun x hx ↦ ?_
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  · filter_upwards [h1] with x hx
    rw [hcoe]
    simp [hx]

private lemma tsupport_prodSchwartz_subset (ψ : 𝓢(ℝ, ℂ))
    (φ : 𝓢(TauCeti.CoordinateSpace n, ℂ)) :
    tsupport (prodSchwartz ψ φ : TauCeti.CoordinateSpace (n + 1) → ℂ) ⊆
      {p | p 0 ∈ tsupport (ψ : ℝ → ℂ) ∧
        tailCoord p ∈ tsupport (φ : TauCeti.CoordinateSpace n → ℂ)} := by
  intro p hp
  constructor
  · by_contra h0
    have hev : (ψ : ℝ → ℂ) =ᶠ[𝓝 (p 0)] 0 := notMem_tsupport_iff_eventuallyEq.mp h0
    have hcont : Continuous (fun q : TauCeti.CoordinateSpace (n + 1) ↦ q 0) :=
      PiLp.continuous_apply 2 _ 0
    have hevP : (prodSchwartz ψ φ : TauCeti.CoordinateSpace (n + 1) → ℂ) =ᶠ[𝓝 p] 0 := by
      filter_upwards [hcont.continuousAt.preimage_mem_nhds hev] with q hq
      rw [Pi.zero_apply, prodSchwartz_apply, hq, Pi.zero_apply, zero_mul]
    exact notMem_tsupport_iff_eventuallyEq.mpr hevP hp
  · by_contra h1
    have hev : (φ : TauCeti.CoordinateSpace n → ℂ) =ᶠ[𝓝 (tailCoord p)] 0 :=
      notMem_tsupport_iff_eventuallyEq.mp h1
    have hevP : (prodSchwartz ψ φ : TauCeti.CoordinateSpace (n + 1) → ℂ) =ᶠ[𝓝 p] 0 := by
      filter_upwards [(continuous_tailCoord n).continuousAt.preimage_mem_nhds hev] with q hq
      rw [Pi.zero_apply, prodSchwartz_apply, hq, Pi.zero_apply, mul_zero]
    exact notMem_tsupport_iff_eventuallyEq.mpr hevP hp

private lemma hasCompactSupport_prodSchwartz {ψ : 𝓢(ℝ, ℂ)}
    {φ : 𝓢(TauCeti.CoordinateSpace n, ℂ)}
    (hψ : HasCompactSupport (ψ : ℝ → ℂ))
    (hφ : HasCompactSupport (φ : TauCeti.CoordinateSpace n → ℂ)) :
    HasCompactSupport (prodSchwartz ψ φ : TauCeti.CoordinateSpace (n + 1) → ℂ) := by
  have hcomp : IsCompact
      ((consCoordLin n) ''
        (tsupport (ψ : ℝ → ℂ) ×ˢ tsupport (φ : TauCeti.CoordinateSpace n → ℂ))) :=
    (hψ.prod hφ).image (consCoordLin n).continuous
  refine HasCompactSupport.of_support_subset_isCompact hcomp fun p hp ↦ ?_
  have hmem := tsupport_prodSchwartz_subset ψ φ (subset_tsupport _ hp)
  refine ⟨(p 0, tailCoord p), hmem, ?_⟩
  exact consCoord_head_tail p

private lemma exists_agmon_upper_bound (s : ℝ) (η : 𝓢(ℝ, ℂ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ζ : ℝ) (g : 𝓢(TauCeti.CoordinateSpace n, ℂ)),
      ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 (prodWave ζ η g)‖ ^ 2 ≤
        C * paramSobolevNormSq s ζ g := by
  by_cases hη : η = 0
  · refine ⟨0, le_rfl, fun ζ g ↦ ?_⟩
    have hzero : prodWave ζ η g = 0 := by
      ext p; simp [hη]
    rw [hzero, map_zero, norm_zero, zero_pow two_ne_zero, zero_mul]
  · obtain ⟨_, c₂, _, hc₂, hbd⟩ := exists_agmon_norm_bounds (n := n) s hη
    exact ⟨c₂, hc₂.le, fun ζ g ↦ (hbd ζ g).2⟩

/-- **Uniform-in-$\zeta$ Agmon local elliptic estimate** for an $x_0$-independent elliptic
coordinate differential operator $N$ on $\mathbb{R}^{n+1}$ and its tangential slice $N_\zeta$. -/
theorem agmon_local_elliptic_estimate (N : CoordDiffOp (n + 1) k)
    (hN : ∀ α x z, N.coeff α (consCoord x z) = N.coeff α (consCoord 0 z))
    (φ χ χ' : 𝓢(TauCeti.CoordinateSpace n, ℂ))
    (hφ : HasCompactSupport (φ : TauCeti.CoordinateSpace n → ℂ))
    (hχ : HasCompactSupport (χ : TauCeti.CoordinateSpace n → ℂ))
    (hχ_eq : ∀ᶠ z in 𝓝ˢ (tsupport (φ : TauCeti.CoordinateSpace n → ℂ)), χ z = 1)
    (hχ'_eq : ∀ᶠ z in 𝓝ˢ (tsupport (χ : TauCeti.CoordinateSpace n → ℂ)), χ' z = 1)
    (hell : ∀ z ∈ tsupport (φ : TauCeti.CoordinateSpace n → ℂ),
      ∀ ξ : TauCeti.CoordinateSpace (n + 1), ξ ≠ 0 →
        N.principalPoly (consCoord 0 z) ξ ≠ 0)
    (s : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ζ : ℝ) (g : 𝓢(TauCeti.CoordinateSpace n, ℂ)),
      paramSobolevNormSq s ζ
          (SchwartzMap.smulLeftCLM ℂ (φ : TauCeti.CoordinateSpace n → ℂ) g) ≤
        C * paramSobolevNormSq (s - (k : ℝ)) ζ
          ((hχ.mul_right (f' := (N.sliceOp ζ).applySchwartz g)).toSchwartzMap
            (χ.smooth'.mul ((N.sliceOp ζ).contDiff_applySchwartz g))) +
        C * paramSobolevNormSq (s - 1) ζ
          (SchwartzMap.smulLeftCLM ℂ (χ' : TauCeti.CoordinateSpace n → ℂ) g) := by
  -- 1D nested cutoffs `ψ₀ ≺ ψ₁ ≺ χ₀`
  obtain ⟨ψ₀, hψ₀_cs, hψ₀_supp, hψ₀_1⟩ := exists_1d_schwartz_cutoff (by norm_num : (-1 : ℝ) < 1)
  obtain ⟨ψ₁, hψ₁_cs, hψ₁_supp, hψ₁_1⟩ := exists_1d_schwartz_cutoff (by norm_num : (-2 : ℝ) < 2)
  obtain ⟨χ₀, hχ₀_cs, -, hχ₀_1⟩ := exists_1d_schwartz_cutoff (by norm_num : (-3 : ℝ) < 3)
  have hψ₀_ne : ψ₀ ≠ 0 := by
    intro h0
    have hval : ψ₀ 0 = 1 := mem_of_mem_nhds (mem_nhdsSet_iff_forall.mp hψ₀_1 0 (by norm_num))
    rw [h0] at hval
    norm_num at hval
  have hψ₀ψ₁ : ∀ x, ψ₀ x * ψ₁ x = ψ₀ x := fun x ↦ by
    by_cases hx : x ∈ tsupport (ψ₀ : ℝ → ℂ)
    · have hmem : x ∈ Icc (-2 : ℝ) 2 := by
        have h := hψ₀_supp hx
        exact ⟨by linarith [h.1], by linarith [h.2]⟩
      have h1 : ψ₁ x = 1 := mem_of_mem_nhds (mem_nhdsSet_iff_forall.mp hψ₁_1 x hmem)
      rw [h1, mul_one]
    · rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]
  have hχ₀ψ₁ : ∀ x, χ₀ x * ψ₁ x = ψ₁ x := fun x ↦ by
    by_cases hx : x ∈ tsupport (ψ₁ : ℝ → ℂ)
    · have hmem : x ∈ Icc (-3 : ℝ) 3 := by
        have h := hψ₁_supp hx
        exact ⟨by linarith [h.1], by linarith [h.2]⟩
      have h1 : χ₀ x = 1 := mem_of_mem_nhds (mem_nhdsSet_iff_forall.mp hχ₀_1 x hmem)
      rw [h1, one_mul]
    · rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]
  have hφχ' : ∀ z, φ z * χ' z = φ z := fun z ↦ by
    by_cases hz : z ∈ tsupport (φ : TauCeti.CoordinateSpace n → ℂ)
    · have hχ1 : χ z = 1 := mem_of_mem_nhds (mem_nhdsSet_iff_forall.mp hχ_eq z hz)
      have hmem : z ∈ tsupport (χ : TauCeti.CoordinateSpace n → ℂ) :=
        subset_tsupport _ (by simp [hχ1])
      rw [mem_of_mem_nhds (mem_nhdsSet_iff_forall.mp hχ'_eq z hmem), mul_one]
    · rw [image_eq_zero_of_notMem_tsupport hz, zero_mul]
  -- 2D cutoffs `Φ = prodSchwartz ψ₀ φ`, `Χ = prodSchwartz χ₀ χ`
  let Φ : 𝓢(TauCeti.CoordinateSpace (n + 1), ℂ) := prodSchwartz ψ₀ φ
  let Χ : 𝓢(TauCeti.CoordinateSpace (n + 1), ℂ) := prodSchwartz χ₀ χ
  have hΦ_cs : HasCompactSupport (Φ : TauCeti.CoordinateSpace (n + 1) → ℂ) :=
    hasCompactSupport_prodSchwartz hψ₀_cs hφ
  have hΧ_cs : HasCompactSupport (Χ : TauCeti.CoordinateSpace (n + 1) → ℂ) :=
    hasCompactSupport_prodSchwartz hχ₀_cs hχ
  have hΧ_eq : ∀ᶠ p in 𝓝ˢ (tsupport (Φ : TauCeti.CoordinateSpace (n + 1) → ℂ)), Χ p = 1 := by
    rw [eventually_nhdsSet_iff_forall]
    intro p hp
    have hmem := tsupport_prodSchwartz_subset ψ₀ φ hp
    have hx0 : p 0 ∈ Icc (-3 : ℝ) 3 := by
      have h := hψ₀_supp hmem.1
      exact ⟨by linarith [h.1], by linarith [h.2]⟩
    have h1 : ∀ᶠ q in 𝓝 p, χ₀ (q 0) = 1 :=
      (PiLp.continuous_apply 2 _ 0).continuousAt.preimage_mem_nhds
        (mem_nhdsSet_iff_forall.mp hχ₀_1 (p 0) hx0)
    have h2 : ∀ᶠ q in 𝓝 p, χ (tailCoord q) = 1 :=
      (continuous_tailCoord n).continuousAt.preimage_mem_nhds
        (mem_nhdsSet_iff_forall.mp hχ_eq (tailCoord p) hmem.2)
    filter_upwards [h1, h2] with q hq1 hq2
    simp only [Χ, prodSchwartz_apply, hq1, hq2, mul_one]
  -- Ellipticity of `N` on `tsupport Φ`
  have hellN : ∃ c₀ : ℝ, 0 < c₀ ∧
      ∀ p ∈ tsupport (Φ : TauCeti.CoordinateSpace (n + 1) → ℂ),
        ∀ ξ : TauCeti.CoordinateSpace (n + 1), c₀ * ‖ξ‖ ^ k ≤ ‖N.principalPoly p ξ‖ := by
    refine N.exists_elliptic_bound_on_compact hΦ_cs (fun p hp ξ hξ ↦ ?_)
      (fun h ↦ absurd h (Nat.succ_ne_zero n))
    have hmem := tsupport_prodSchwartz_subset ψ₀ φ hp
    have heq : N.principalPoly p ξ = N.principalPoly (consCoord 0 (tailCoord p)) ξ := by
      rw [CoordDiffOp.principalPoly_def, CoordDiffOp.principalPoly_def]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      have hc := hN ⟨Fin.last k, w⟩ (p 0) (tailCoord p)
      rw [consCoord_head_tail] at hc
      rw [hc]
    rw [heq]
    exact hell (tailCoord p) hmem.2 ξ fun h0 ↦ by simp [h0] at hξ
  -- Apply `local_elliptic_estimate` to `N` with `s' = s - 1`
  obtain ⟨C_loc, hC_loc, hloc⟩ :=
    local_elliptic_estimate N Φ Χ hΦ_cs hΧ_cs hΧ_eq hellN s (s - 1)
  -- Agmon lower/upper bounds for `ψ₀` and `ψ₁`
  obtain ⟨c_lo, _, hc_lo, _, hψ₀_bd⟩ := exists_agmon_norm_bounds (n := n) s hψ₀_ne
  obtain ⟨C_hi1, hC_hi1, hψ₁_bd1⟩ := exists_agmon_upper_bound (n := n) (s - (k : ℝ)) ψ₁
  obtain ⟨C_hi2, hC_hi2, hψ₁_bd2⟩ := exists_agmon_upper_bound (n := n) (s - 1) ψ₁
  -- Hoisted localized coefficient Schwartz functions
  let cα (α : MultiWord (n + 1) k) : 𝓢(TauCeti.CoordinateSpace n, ℂ) :=
    (hχ.mul_right (f' := fun z ↦ N.coeff α (consCoord 0 z))).toSchwartzMap
      (χ.smooth'.mul ((N.smooth α).comp
        ((consCoordLin n).contDiff.comp (contDiff_const.prodMk contDiff_id))))
  let mα (α : MultiWord (n + 1) k) : 𝓢(TauCeti.CoordinateSpace (n + 1), ℂ) :=
    prodSchwartz χ₀ (cα α)
  -- Bound for remainder terms of each multi-word `α`
  have hrem_word : ∀ α : MultiWord (n + 1) k,
      ∃ (L : List (ℕ × 𝓢(ℝ, ℂ))) (C_α : ℝ), 0 ≤ C_α ∧
        (∀ (ζ : ℝ) (h : 𝓢(TauCeti.CoordinateSpace n, ℂ)),
          (∀ p,
            Χ p * (N.coeff α p *
              ∂^{fun i : Fin α.1.1 ↦ EuclideanSpace.single (α.2 i) (1 : ℝ)}
                (prodWave ζ ψ₁ h) p) =
            (𝐞 (ζ * p 0) • ψ₁ (p 0)) * (χ (tailCoord p) * (N.coeff α (consCoord 0 (tailCoord p)) *
              (((2 * π * Complex.I * (ζ : ℂ)) ^ (splitWord α.2).1) *
                ∂^{fun i : Fin (splitWord α.2).2.1 ↦
                  EuclideanSpace.single ((splitWord α.2).2.2 i) (1 : ℝ)} h (tailCoord p)))) +
            (L.map fun q ↦
              SchwartzMap.smulLeftCLM ℂ (mα α : TauCeti.CoordinateSpace (n + 1) → ℂ)
                (((2 * π * Complex.I * (ζ : ℂ)) ^ q.1) •
                  prodWave ζ q.2 (∂^{fun i : Fin (splitWord α.2).2.1 ↦
                    EuclideanSpace.single ((splitWord α.2).2.2 i) (1 : ℝ)} h))).sum p) ∧
          ‖SchwartzMap.toBesselPotentialSpaceCLM (s - (k : ℝ)) 2
              (L.map fun q ↦
                SchwartzMap.smulLeftCLM ℂ (mα α : TauCeti.CoordinateSpace (n + 1) → ℂ)
                  (((2 * π * Complex.I * (ζ : ℂ)) ^ q.1) •
                    prodWave ζ q.2 (∂^{fun i : Fin (splitWord α.2).2.1 ↦
                      EuclideanSpace.single ((splitWord α.2).2.2 i) (1 : ℝ)} h))).sum‖ ≤
            C_α * Real.sqrt (paramSobolevNormSq (s - 1) ζ h)) := by
    intro α
    obtain ⟨L, hL_ord, hL_eq⟩ := exists_iteratedLineDerivOp_prodWave_decomp α.2 ψ₁
    let Mα : ℝ := ‖BesselPotentialSpace.smulLeftCLM (F := ℂ) (s - (k : ℝ)) (mα α)‖
    have hq_bd : ∀ q ∈ L, ∃ Cq : ℝ, 0 ≤ Cq ∧ ∀ (ζ : ℝ) (h : 𝓢(TauCeti.CoordinateSpace n, ℂ)),
        ‖SchwartzMap.toBesselPotentialSpaceCLM (s - (k : ℝ)) 2
          (SchwartzMap.smulLeftCLM ℂ (mα α : TauCeti.CoordinateSpace (n + 1) → ℂ)
            (((2 * π * Complex.I * (ζ : ℂ)) ^ q.1) •
              prodWave ζ q.2 (∂^{fun i : Fin (splitWord α.2).2.1 ↦
                EuclideanSpace.single ((splitWord α.2).2.2 i) (1 : ℝ)} h)))‖ ≤
          Cq * Real.sqrt (paramSobolevNormSq (s - 1) ζ h) := by
      intro q hq
      obtain ⟨Cη, hCη, hη_bd⟩ := exists_agmon_upper_bound (n := n) (s - (k : ℝ)) q.2
      let Cq : ℝ := Mα * Real.sqrt (Cη * (2 * π) ^ (2 * (q.1 + (splitWord α.2).2.1)))
      refine ⟨Cq, by positivity, fun ζ h ↦ ?_⟩
      let H := ∂^{fun i : Fin (splitWord α.2).2.1 ↦
          EuclideanSpace.single ((splitWord α.2).2.2 i) (1 : ℝ)} h
      have hsm : SchwartzMap.toBesselPotentialSpaceCLM (s - (k : ℝ)) 2
            (SchwartzMap.smulLeftCLM ℂ (mα α : TauCeti.CoordinateSpace (n + 1) → ℂ)
              (((2 * π * Complex.I * (ζ : ℂ)) ^ q.1) • prodWave ζ q.2 H)) =
          BesselPotentialSpace.smulLeftCLM (F := ℂ) (s - (k : ℝ)) (mα α)
            (SchwartzMap.toBesselPotentialSpaceCLM (s - (k : ℝ)) 2
              (((2 * π * Complex.I * (ζ : ℂ)) ^ q.1) • prodWave ζ q.2 H)) := by
        apply BesselPotentialSpace.ext
        rw [BesselPotentialSpace.toDistr_smulLeftCLM,
          SchwartzMap.toDistr_toBesselPotentialSpaceCLM,
          SchwartzMap.toDistr_toBesselPotentialSpaceCLM,
          TemperedDistribution.smulLeftCLM_toTemperedDistributionCLM_eq]
      rw [hsm]
      have h1 := (BesselPotentialSpace.smulLeftCLM (F := ℂ) (s - (k : ℝ)) (mα α)).le_opNorm
        (SchwartzMap.toBesselPotentialSpaceCLM (s - (k : ℝ)) 2
          (((2 * π * Complex.I * (ζ : ℂ)) ^ q.1) • prodWave ζ q.2 H))
      have hsq : ‖SchwartzMap.toBesselPotentialSpaceCLM (s - (k : ℝ)) 2
            (((2 * π * Complex.I * (ζ : ℂ)) ^ q.1) • prodWave ζ q.2 H)‖ ^ 2 ≤
          Cη * (2 * π) ^ (2 * (q.1 + (splitWord α.2).2.1)) *
            paramSobolevNormSq (s - 1) ζ h := by
        rw [map_smul, norm_smul, mul_pow]
        have hstep1 := mul_le_mul_of_nonneg_left (hη_bd ζ H)
          (sq_nonneg ‖(2 * π * Complex.I * (ζ : ℂ)) ^ q.1‖)
        have hstep2 := paramSobolevNormSq_pow_iteratedLineDerivOp_le (s - (k : ℝ)) q.1
          (splitWord α.2).2.2 ζ h
        have hord : s - (k : ℝ) + ((q.1 + (splitWord α.2).2.1 : ℕ) : ℝ) ≤ s - 1 := by
          have h1 := hL_ord q hq
          have h2 : α.1.1 ≤ k := Nat.le_of_lt_succ α.1.2
          have h3 : q.1 + (splitWord α.2).2.1 + 1 ≤ k := le_trans h1 h2
          have h3r : ((q.1 + (splitWord α.2).2.1 : ℕ) : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast h3
          linarith
        have hmono : paramSobolevNormSq (s - (k : ℝ) + ((q.1 + (splitWord α.2).2.1 : ℕ) : ℝ)) ζ h ≤
            paramSobolevNormSq (s - 1) ζ h := by
          have hpow : (1 + ζ ^ 2) ^
              (s - (k : ℝ) + ((q.1 + (splitWord α.2).2.1 : ℕ) : ℝ) - (s - 1)) ≤ 1 :=
            Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith [sq_nonneg ζ]) (by linarith)
          calc paramSobolevNormSq (s - (k : ℝ) + ((q.1 + (splitWord α.2).2.1 : ℕ) : ℝ)) ζ h
              ≤ (1 + ζ ^ 2) ^ (s - (k : ℝ) + ((q.1 + (splitWord α.2).2.1 : ℕ) : ℝ) - (s - 1)) *
                  paramSobolevNormSq (s - 1) ζ h := paramSobolevNormSq_le_of_le hord ζ h
            _ ≤ 1 * paramSobolevNormSq (s - 1) ζ h :=
                mul_le_mul_of_nonneg_right hpow (paramSobolevNormSq_nonneg _ _ _)
            _ = paramSobolevNormSq (s - 1) ζ h := one_mul _
        calc ‖(2 * π * Complex.I * (ζ : ℂ)) ^ q.1‖ ^ 2 *
              ‖SchwartzMap.toBesselPotentialSpaceCLM (s - (k : ℝ)) 2 (prodWave ζ q.2 H)‖ ^ 2
            ≤ ‖(2 * π * Complex.I * (ζ : ℂ)) ^ q.1‖ ^ 2 *
              (Cη * paramSobolevNormSq (s - (k : ℝ)) ζ H) := hstep1
          _ = Cη * (‖(2 * π * Complex.I * (ζ : ℂ)) ^ q.1‖ ^ 2 *
              paramSobolevNormSq (s - (k : ℝ)) ζ H) := by ring
          _ ≤ Cη * ((2 * π) ^ (2 * (q.1 + (splitWord α.2).2.1)) *
              paramSobolevNormSq (s - (k : ℝ) + ((q.1 + (splitWord α.2).2.1 : ℕ) : ℝ)) ζ h) :=
              mul_le_mul_of_nonneg_left hstep2 hCη
          _ ≤ Cη * ((2 * π) ^ (2 * (q.1 + (splitWord α.2).2.1)) *
              paramSobolevNormSq (s - 1) ζ h) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hmono (by positivity)) hCη
          _ = Cη * (2 * π) ^ (2 * (q.1 + (splitWord α.2).2.1)) *
              paramSobolevNormSq (s - 1) ζ h := by ring
      have hrt : ‖SchwartzMap.toBesselPotentialSpaceCLM (s - (k : ℝ)) 2
            (((2 * π * Complex.I * (ζ : ℂ)) ^ q.1) • prodWave ζ q.2 H)‖ ≤
          Real.sqrt (Cη * (2 * π) ^ (2 * (q.1 + (splitWord α.2).2.1))) *
            Real.sqrt (paramSobolevNormSq (s - 1) ζ h) := by
        rw [← Real.sqrt_mul (by positivity)]
        exact Real.le_sqrt_of_sq_le hsq
      calc ‖BesselPotentialSpace.smulLeftCLM (F := ℂ) (s - (k : ℝ)) (mα α) _‖
          ≤ Mα * ‖SchwartzMap.toBesselPotentialSpaceCLM (s - (k : ℝ)) 2 _‖ := h1
        _ ≤ Mα * (Real.sqrt (Cη * (2 * π) ^ (2 * (q.1 + (splitWord α.2).2.1))) *
            Real.sqrt (paramSobolevNormSq (s - 1) ζ h)) :=
            mul_le_mul_of_nonneg_left hrt (norm_nonneg _)
        _ = Cq * Real.sqrt (paramSobolevNormSq (s - 1) ζ h) := by ring
    choose Cq hCq_nn hCq_bd using hq_bd
    -- Sum `Cq` over `L`
    have hlist_bd : ∃ C_α : ℝ, 0 ≤ C_α ∧ ∀ (ζ : ℝ) (h : 𝓢(TauCeti.CoordinateSpace n, ℂ)),
        ‖SchwartzMap.toBesselPotentialSpaceCLM (s - (k : ℝ)) 2
            (L.map fun q ↦
              SchwartzMap.smulLeftCLM ℂ (mα α : TauCeti.CoordinateSpace (n + 1) → ℂ)
                (((2 * π * Complex.I * (ζ : ℂ)) ^ q.1) •
                  prodWave ζ q.2 (∂^{fun i : Fin (splitWord α.2).2.1 ↦
                    EuclideanSpace.single ((splitWord α.2).2.2 i) (1 : ℝ)} h))).sum‖ ≤
          C_α * Real.sqrt (paramSobolevNormSq (s - 1) ζ h) := by
      have hgen : ∀ M : List (ℕ × 𝓢(ℝ, ℂ)), (∀ q ∈ M, q ∈ L) →
          ∃ C_M : ℝ, 0 ≤ C_M ∧ ∀ (ζ : ℝ) (h : 𝓢(TauCeti.CoordinateSpace n, ℂ)),
            ‖SchwartzMap.toBesselPotentialSpaceCLM (s - (k : ℝ)) 2
                (M.map fun q ↦
                  SchwartzMap.smulLeftCLM ℂ (mα α : TauCeti.CoordinateSpace (n + 1) → ℂ)
                    (((2 * π * Complex.I * (ζ : ℂ)) ^ q.1) •
                      prodWave ζ q.2 (∂^{fun i : Fin (splitWord α.2).2.1 ↦
                        EuclideanSpace.single ((splitWord α.2).2.2 i) (1 : ℝ)} h))).sum‖ ≤
              C_M * Real.sqrt (paramSobolevNormSq (s - 1) ζ h) := by
        intro M
        induction M with
        | nil =>
          intro _; exact ⟨0, le_rfl, fun _ _ ↦ by simp⟩
        | cons q M ih =>
          intro hsub
          obtain ⟨C_M, hC_M, hM⟩ := ih fun q' hq' ↦ hsub q' (List.mem_cons_of_mem q hq')
          have hqL : q ∈ L := hsub q List.mem_cons_self
          refine ⟨Cq q hqL + C_M, add_nonneg (hCq_nn q hqL) hC_M, fun ζ h ↦ ?_⟩
          simp only [List.map_cons, List.sum_cons, map_add]
          calc ‖_ + _‖ ≤ ‖_‖ + ‖_‖ := norm_add_le _ _
            _ ≤ Cq q hqL * Real.sqrt (paramSobolevNormSq (s - 1) ζ h) +
                C_M * Real.sqrt (paramSobolevNormSq (s - 1) ζ h) :=
                add_le_add (hCq_bd q hqL ζ h) (hM ζ h)
            _ = (Cq q hqL + C_M) * Real.sqrt (paramSobolevNormSq (s - 1) ζ h) := by ring
      exact hgen L fun _ h ↦ h
    obtain ⟨C_α, hC_α, hα_bd⟩ := hlist_bd
    refine ⟨L, C_α, hC_α, fun ζ h ↦ ⟨fun p ↦ ?_, hα_bd ζ h⟩⟩
    have hp := congrArg (fun f : 𝓢(TauCeti.CoordinateSpace (n + 1), ℂ) ↦ f p) (hL_eq ζ h)
    rw [hp]
    have hcoeff_p : N.coeff α p = N.coeff α (consCoord 0 (tailCoord p)) := by
      have hc := hN α (p 0) (tailCoord p)
      rwa [consCoord_head_tail] at hc
    have hlist_eval : ∀ (M : List (ℕ × 𝓢(ℝ, ℂ))) (H : 𝓢(TauCeti.CoordinateSpace n, ℂ)),
        Χ p * (N.coeff α p *
          ((M.map fun q ↦ ((2 * π * Complex.I * (ζ : ℂ)) ^ q.1) • prodWave ζ q.2 H).sum p)) =
        (M.map fun q ↦ SchwartzMap.smulLeftCLM ℂ (mα α : TauCeti.CoordinateSpace (n + 1) → ℂ)
          (((2 * π * Complex.I * (ζ : ℂ)) ^ q.1) • prodWave ζ q.2 H)).sum p := by
      intro M H
      induction M with
      | nil => simp
      | cons q M ih =>
        simp only [List.map_cons, List.sum_cons, add_apply, mul_add, ih]
        congr 1
        rw [SchwartzMap.smulLeftCLM_apply_apply (mα α).hasTemperateGrowth]
        simp only [Χ, mα, cα, prodSchwartz_apply, smul_eq_mul,
          HasCompactSupport.toSchwartzMap_toFun, Pi.mul_apply]
        rw [hcoeff_p]
        ring
    simp only [add_apply, mul_add, hlist_eval]
    congr 1
    simp only [Χ, prodSchwartz_apply, smul_apply, prodWave_apply, smul_eq_mul, Circle.smul_def]
    rw [hcoeff_p]
    have h1 := hχ₀ψ₁ (p 0)
    set H_val : ℂ := ∂^{fun i : Fin (splitWord α.2).2.1 ↦
      EuclideanSpace.single ((splitWord α.2).2.2 i) (1 : ℝ)} h (tailCoord p)
    calc (χ₀ (p 0) * χ (tailCoord p)) *
          (N.coeff α (consCoord 0 (tailCoord p)) *
            ((2 * π * Complex.I * (ζ : ℂ)) ^ (splitWord α.2).1 *
              ((𝐞 (ζ * p 0) : ℂ) * ψ₁ (p 0) * H_val)))
        = (𝐞 (ζ * p 0) : ℂ) * (χ₀ (p 0) * ψ₁ (p 0)) *
          (χ (tailCoord p) * (N.coeff α (consCoord 0 (tailCoord p)) *
            ((2 * π * Complex.I * (ζ : ℂ)) ^ (splitWord α.2).1 * H_val))) := by ring
      _ = (𝐞 (ζ * p 0) : ℂ) * ψ₁ (p 0) *
          (χ (tailCoord p) * (N.coeff α (consCoord 0 (tailCoord p)) *
            ((2 * π * Complex.I * (ζ : ℂ)) ^ (splitWord α.2).1 * H_val))) := by rw [h1]
  choose L_w C_w hC_w hrem_w using hrem_word
  let C_rem : ℝ := ∑ α : MultiWord (n + 1) k, C_w α
  have hC_rem : 0 ≤ C_rem := Finset.sum_nonneg fun α _ ↦ hC_w α
  let MΧ : ℝ := ‖BesselPotentialSpace.smulLeftCLM (F := ℂ) (s - 1) Χ‖
  let K₁ : ℝ := 4 * C_loc ^ 2 * C_hi1
  let K₂ : ℝ := 2 * C_loc ^ 2 * (2 * C_rem ^ 2 + MΧ ^ 2 * C_hi2)
  have hK₁ : 0 ≤ K₁ := by positivity
  refine ⟨c_lo⁻¹ * max K₁ K₂,
    mul_nonneg (inv_nonneg.mpr hc_lo.le) (le_trans hK₁ (le_max_left _ _)), fun ζ g ↦ ?_⟩
  let h : 𝓢(TauCeti.CoordinateSpace n, ℂ) :=
    SchwartzMap.smulLeftCLM ℂ (χ' : TauCeti.CoordinateSpace n → ℂ) g
  let u : 𝓢(TauCeti.CoordinateSpace (n + 1), ℂ) := prodWave ζ ψ₁ h
  have hest := hloc u
  have hΦu : SchwartzMap.smulLeftCLM ℂ (Φ : TauCeti.CoordinateSpace (n + 1) → ℂ) u =
      prodWave ζ ψ₀ (SchwartzMap.smulLeftCLM ℂ (φ : TauCeti.CoordinateSpace n → ℂ) g) := by
    ext p
    rw [SchwartzMap.smulLeftCLM_apply_apply Φ.hasTemperateGrowth, prodWave_apply, prodWave_apply,
      SchwartzMap.smulLeftCLM_apply_apply φ.hasTemperateGrowth,
      SchwartzMap.smulLeftCLM_apply_apply χ'.hasTemperateGrowth]
    simp only [Φ, prodSchwartz_apply, smul_eq_mul, Circle.smul_def]
    calc (ψ₀ (p 0) * φ (tailCoord p)) *
          ((𝐞 (ζ * p 0) : ℂ) * ψ₁ (p 0) * (χ' (tailCoord p) * g (tailCoord p)))
        = (𝐞 (ζ * p 0) : ℂ) * (ψ₀ (p 0) * ψ₁ (p 0)) *
          ((φ (tailCoord p) * χ' (tailCoord p)) * g (tailCoord p)) := by ring
      _ = (𝐞 (ζ * p 0) : ℂ) * ψ₀ (p 0) * (φ (tailCoord p) * g (tailCoord p)) := by
          rw [hψ₀ψ₁, hφχ']
  have hΧu_bd : ‖SchwartzMap.toBesselPotentialSpaceCLM (s - 1) 2
      (SchwartzMap.smulLeftCLM ℂ (Χ : TauCeti.CoordinateSpace (n + 1) → ℂ) u)‖ ^ 2 ≤
      MΧ ^ 2 * (C_hi2 * paramSobolevNormSq (s - 1) ζ h) := by
    have hsm : SchwartzMap.toBesselPotentialSpaceCLM (s - 1) 2
          (SchwartzMap.smulLeftCLM ℂ (Χ : TauCeti.CoordinateSpace (n + 1) → ℂ) u) =
        BesselPotentialSpace.smulLeftCLM (s - 1) Χ
          (SchwartzMap.toBesselPotentialSpaceCLM (s - 1) 2 u) := by
      apply BesselPotentialSpace.ext
      rw [BesselPotentialSpace.toDistr_smulLeftCLM, SchwartzMap.toDistr_toBesselPotentialSpaceCLM,
        SchwartzMap.toDistr_toBesselPotentialSpaceCLM,
        TemperedDistribution.smulLeftCLM_toTemperedDistributionCLM_eq]
    rw [hsm]
    have h1 := (BesselPotentialSpace.smulLeftCLM (s - 1) Χ).le_opNorm
      (SchwartzMap.toBesselPotentialSpaceCLM (s - 1) 2 u)
    have h2 : ‖BesselPotentialSpace.smulLeftCLM (s - 1) Χ
          (SchwartzMap.toBesselPotentialSpaceCLM (s - 1) 2 u)‖ ^ 2 ≤
        MΧ ^ 2 * ‖SchwartzMap.toBesselPotentialSpaceCLM (s - 1) 2 u‖ ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) h1 2
    exact h2.trans (mul_le_mul_of_nonneg_left (hψ₁_bd2 ζ h) (sq_nonneg _))
  let mainG : 𝓢(TauCeti.CoordinateSpace n, ℂ) :=
    (hχ.mul_right (f' := (N.sliceOp ζ).applySchwartz g)).toSchwartzMap
      (χ.smooth'.mul ((N.sliceOp ζ).contDiff_applySchwartz g))
  let remSum : 𝓢(TauCeti.CoordinateSpace (n + 1), ℂ) :=
    ∑ α : MultiWord (n + 1) k,
      ((L_w α).map fun q ↦ SchwartzMap.smulLeftCLM ℂ (mα α : TauCeti.CoordinateSpace (n + 1) → ℂ)
        (((2 * π * Complex.I * (ζ : ℂ)) ^ q.1) •
          prodWave ζ q.2 (∂^{fun i : Fin (splitWord α.2).2.1 ↦
            EuclideanSpace.single ((splitWord α.2).2.2 i) (1 : ℝ)} h))).sum
  have hΧNu_eq : (hΧ_cs.mul_right (f' := N.applySchwartz u)).toSchwartzMap
      (Χ.smooth'.mul (N.contDiff_applySchwartz u)) =
      prodWave ζ ψ₁ mainG + remSum := by
    ext p
    rw [HasCompactSupport.toSchwartzMap_toFun, Pi.mul_apply, add_apply,
      CoordDiffOp.applySchwartz_def, Finset.mul_sum]
    have hsum_eval : ∀ (S : Finset (MultiWord (n + 1) k))
        (f : MultiWord (n + 1) k → 𝓢(TauCeti.CoordinateSpace (n + 1), ℂ)),
        (∑ α ∈ S, f α) p = ∑ α ∈ S, f α p := by
      intro S f
      refine Finset.induction_on S (by simp) fun a S ha ih ↦ ?_
      rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]
    have hsum_rem : remSum p = ∑ α : MultiWord (n + 1) k,
        ((L_w α).map fun q ↦ SchwartzMap.smulLeftCLM ℂ (mα α : TauCeti.CoordinateSpace (n + 1) → ℂ)
          (((2 * π * Complex.I * (ζ : ℂ)) ^ q.1) •
            prodWave ζ q.2 (∂^{fun i : Fin (splitWord α.2).2.1 ↦
              EuclideanSpace.single ((splitWord α.2).2.2 i) (1 : ℝ)} h))).sum p :=
      hsum_eval Finset.univ _
    have hmain_eq : prodWave ζ ψ₁ mainG p = ∑ α : MultiWord (n + 1) k,
        (𝐞 (ζ * p 0) • ψ₁ (p 0)) * (χ (tailCoord p) * (N.coeff α (consCoord 0 (tailCoord p)) *
          (((2 * π * Complex.I * (ζ : ℂ)) ^ (splitWord α.2).1) *
            ∂^{fun i : Fin (splitWord α.2).2.1 ↦
              EuclideanSpace.single ((splitWord α.2).2.2 i) (1 : ℝ)} h (tailCoord p)))) := by
      simp only [prodWave_apply, HasCompactSupport.toSchwartzMap_toFun, Pi.mul_apply, mainG]
      rw [← Finset.mul_sum, ← Finset.mul_sum]
      congr 1
      by_cases hz : tailCoord p ∈ tsupport (χ : TauCeti.CoordinateSpace n → ℂ)
      · have hev : (h : TauCeti.CoordinateSpace n → ℂ) =ᶠ[𝓝 (tailCoord p)] g := by
          filter_upwards [mem_nhdsSet_iff_forall.mp hχ'_eq (tailCoord p) hz] with y hy
          dsimp only [h]
          rw [SchwartzMap.smulLeftCLM_apply_apply χ'.hasTemperateGrowth, smul_eq_mul, hy, one_mul]
        rw [← (N.sliceOp ζ).applySchwartz_congr_of_eventuallyEq hev,
          N.sliceOp_applySchwartz ζ h (tailCoord p)]
      · simp [image_eq_zero_of_notMem_tsupport hz]
    rw [hmain_eq, hsum_rem, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ ↦ (hrem_w α ζ h).1 p
  have hrem_norm : ‖SchwartzMap.toBesselPotentialSpaceCLM (s - (k : ℝ)) 2 remSum‖ ≤
      C_rem * Real.sqrt (paramSobolevNormSq (s - 1) ζ h) := by
    simp only [remSum, map_sum]
    calc ‖∑ α : MultiWord (n + 1) k, _‖
        ≤ ∑ α : MultiWord (n + 1) k, ‖_‖ := norm_sum_le _ _
      _ ≤ ∑ α : MultiWord (n + 1) k, C_w α * Real.sqrt (paramSobolevNormSq (s - 1) ζ h) :=
          Finset.sum_le_sum fun α _ ↦ (hrem_w α ζ h).2
      _ = C_rem * Real.sqrt (paramSobolevNormSq (s - 1) ζ h) := by rw [Finset.sum_mul]
  have hΧNu_sq : ‖SchwartzMap.toBesselPotentialSpaceCLM (s - (k : ℝ)) 2
        ((hΧ_cs.mul_right (f' := N.applySchwartz u)).toSchwartzMap
          (Χ.smooth'.mul (N.contDiff_applySchwartz u)))‖ ^ 2 ≤
      2 * (C_hi1 * paramSobolevNormSq (s - (k : ℝ)) ζ mainG) +
      2 * (C_rem ^ 2 * paramSobolevNormSq (s - 1) ζ h) := by
    rw [hΧNu_eq, map_add]
    have htri := norm_add_le
      (SchwartzMap.toBesselPotentialSpaceCLM (s - (k : ℝ)) 2 (prodWave ζ ψ₁ mainG))
      (SchwartzMap.toBesselPotentialSpaceCLM (s - (k : ℝ)) 2 remSum)
    have hsq1 : ‖SchwartzMap.toBesselPotentialSpaceCLM (s - (k : ℝ)) 2 (prodWave ζ ψ₁ mainG) +
          SchwartzMap.toBesselPotentialSpaceCLM (s - (k : ℝ)) 2 remSum‖ ^ 2 ≤
        2 * ‖SchwartzMap.toBesselPotentialSpaceCLM (s - (k : ℝ)) 2 (prodWave ζ ψ₁ mainG)‖ ^ 2 +
        2 * ‖SchwartzMap.toBesselPotentialSpaceCLM (s - (k : ℝ)) 2 remSum‖ ^ 2 := by
      nlinarith [sq_nonneg (‖SchwartzMap.toBesselPotentialSpaceCLM (s - (k : ℝ)) 2
          (prodWave ζ ψ₁ mainG)‖ -
        ‖SchwartzMap.toBesselPotentialSpaceCLM (s - (k : ℝ)) 2 remSum‖),
        norm_nonneg (SchwartzMap.toBesselPotentialSpaceCLM (s - (k : ℝ)) 2 (prodWave ζ ψ₁ mainG) +
          SchwartzMap.toBesselPotentialSpaceCLM (s - (k : ℝ)) 2 remSum)]
    have hrem_sq : ‖SchwartzMap.toBesselPotentialSpaceCLM (s - (k : ℝ)) 2 remSum‖ ^ 2 ≤
        C_rem ^ 2 * paramSobolevNormSq (s - 1) ζ h := by
      have h1 := pow_le_pow_left₀ (norm_nonneg _) hrem_norm 2
      rw [mul_pow, Real.sq_sqrt (paramSobolevNormSq_nonneg _ _ _)] at h1
      exact h1
    linarith [hψ₁_bd1 ζ mainG]
  have hΦu_lo := (hψ₀_bd ζ (SchwartzMap.smulLeftCLM ℂ (φ : TauCeti.CoordinateSpace n → ℂ) g)).1
  rw [← hΦu] at hΦu_lo
  have hloc_sq : ‖SchwartzMap.toBesselPotentialSpaceCLM s 2
        (SchwartzMap.smulLeftCLM ℂ (Φ : TauCeti.CoordinateSpace (n + 1) → ℂ) u)‖ ^ 2 ≤
      2 * C_loc ^ 2 * ‖SchwartzMap.toBesselPotentialSpaceCLM (s - (k : ℝ)) 2
        ((hΧ_cs.mul_right (f' := N.applySchwartz u)).toSchwartzMap
          (Χ.smooth'.mul (N.contDiff_applySchwartz u)))‖ ^ 2 +
      2 * C_loc ^ 2 * ‖SchwartzMap.toBesselPotentialSpaceCLM (s - 1) 2
        (SchwartzMap.smulLeftCLM ℂ (Χ : TauCeti.CoordinateSpace (n + 1) → ℂ) u)‖ ^ 2 := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) hest 2
    nlinarith [sq_nonneg (C_loc * ‖SchwartzMap.toBesselPotentialSpaceCLM (s - (k : ℝ)) 2
        ((hΧ_cs.mul_right (f' := N.applySchwartz u)).toSchwartzMap
          (Χ.smooth'.mul (N.contDiff_applySchwartz u)))‖ -
      C_loc * ‖SchwartzMap.toBesselPotentialSpaceCLM (s - 1) 2
        (SchwartzMap.smulLeftCLM ℂ (Χ : TauCeti.CoordinateSpace (n + 1) → ℂ) u)‖)]
  have hcomb : c_lo * paramSobolevNormSq s ζ
        (SchwartzMap.smulLeftCLM ℂ (φ : TauCeti.CoordinateSpace n → ℂ) g) ≤
      K₁ * paramSobolevNormSq (s - (k : ℝ)) ζ mainG +
      K₂ * paramSobolevNormSq (s - 1) ζ h := by
    have hc2 : 0 ≤ 2 * C_loc ^ 2 := by positivity
    have hA := mul_le_mul_of_nonneg_left hΧNu_sq hc2
    have hB := mul_le_mul_of_nonneg_left hΧu_bd hc2
    have hcomb1 : c_lo * paramSobolevNormSq s ζ
        (SchwartzMap.smulLeftCLM ℂ (φ : TauCeti.CoordinateSpace n → ℂ) g) ≤
        2 * C_loc ^ 2 * (2 * (C_hi1 * paramSobolevNormSq (s - (k : ℝ)) ζ mainG) +
          2 * (C_rem ^ 2 * paramSobolevNormSq (s - 1) ζ h)) +
        2 * C_loc ^ 2 * (MΧ ^ 2 * (C_hi2 * paramSobolevNormSq (s - 1) ζ h)) := by linarith
    calc c_lo * paramSobolevNormSq s ζ
          (SchwartzMap.smulLeftCLM ℂ (φ : TauCeti.CoordinateSpace n → ℂ) g)
        ≤ _ := hcomb1
      _ = K₁ * paramSobolevNormSq (s - (k : ℝ)) ζ mainG +
          K₂ * paramSobolevNormSq (s - 1) ζ h := by simp only [K₁, K₂]; ring
  have hmax : c_lo * paramSobolevNormSq s ζ
        (SchwartzMap.smulLeftCLM ℂ (φ : TauCeti.CoordinateSpace n → ℂ) g) ≤
      max K₁ K₂ * paramSobolevNormSq (s - (k : ℝ)) ζ mainG +
      max K₁ K₂ * paramSobolevNormSq (s - 1) ζ h := by
    linarith [mul_le_mul_of_nonneg_right (le_max_left K₁ K₂)
        (paramSobolevNormSq_nonneg (s - (k : ℝ)) ζ mainG),
      mul_le_mul_of_nonneg_right (le_max_right K₁ K₂)
        (paramSobolevNormSq_nonneg (s - 1) ζ h)]
  have hdiv := mul_le_mul_of_nonneg_left hmax (inv_nonneg.mpr hc_lo.le)
  rw [← mul_assoc, inv_mul_cancel₀ hc_lo.ne', one_mul, mul_add, ← mul_assoc, ← mul_assoc] at hdiv
  exact hdiv

end AgmonElliptic

end Microlocal
