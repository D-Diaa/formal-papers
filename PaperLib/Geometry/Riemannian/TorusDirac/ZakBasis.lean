/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.TorusDirac.ZakHermite1D
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Multi-dimensional Zak--Hermite orthonormal basis for the theta bundle over a flat torus

This module constructs the `m`-dimensional Zak--Hermite smooth equivariant functions and sections
`PaperLib.TorusDirac.zakHermite` and `PaperLib.TorusDirac.zakHermiteSection` of the Hermitian
theta bundle `PaperLib.TorusDirac.ThetaFiber m γ` over `UnitAddTorus (Fin (2 * m))`, defines the
constant coordinate vector fields `PaperLib.TorusDirac.constCoordVec`, proves the exact
coordinate covariant-derivative ladder identities for `PaperLib.TorusDirac.thetaCovDeriv`, and
proves that `{zakHermiteSection m α ε}` forms a complete orthonormal `HilbertBasis` on
`PaperLib.TorusDirac.L2Cube m γ`.

All results are proved under standard Lean axioms.

## Main definitions

* `PaperLib.TorusDirac.zakHermite`, `PaperLib.TorusDirac.zakHermiteSection`: smooth equivariant
  `m`-dimensional Zak--Hermite functions and sections of `ThetaFiber m γ`.
* `PaperLib.TorusDirac.constCoordVec`: constant coordinate vector fields on
  `UnitAddTorus (Fin n)`.
* `PaperLib.TorusDirac.zakHermiteBasis`: complete orthonormal `HilbertBasis` on `L2Cube m γ`.

## References

* J. Zak, *Finite translations in solid-state physics*, Phys. Rev. Lett. **19** (1967),
  1385–1387.
-/

public section

noncomputable section

open Set Function Filter Topology MeasureTheory
open scoped Manifold ContDiff InnerProductSpace ENNReal

namespace PaperLib.TorusDirac

private local instance instIsFiniteMeasureUnitCubeBasis (n : ℕ) :
    IsFiniteMeasure (volume.restrict (unitCube n)) :=
  isFiniteMeasure_unitCube n

private local instance instIsFiniteMeasureUnitSquareBasis :
    IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1)) :=
  isFiniteMeasure_unitSquare

/-- The `m`-dimensional Zak--Hermite function on `ℝ^{2m}`. -/
def zakHermite (m : ℕ) (α : Fin m → ℕ) (v : Fin (2 * m) → ℝ) : ℂ :=
  ∏ j : Fin m, zakHermite1D (α j) (v ⟨2 * j.1, by omega⟩) (v ⟨2 * j.1 + 1, by omega⟩)

theorem zakHermite_def (m : ℕ) (α : Fin m → ℕ) :
    zakHermite m α = fun v ↦
      ∏ j : Fin m, zakHermite1D (α j) (v ⟨2 * j.1, by omega⟩) (v ⟨2 * j.1 + 1, by omega⟩) :=
  (rfl)

theorem zakHermite_apply (m : ℕ) (α : Fin m → ℕ) (v : Fin (2 * m) → ℝ) :
    zakHermite m α v =
      ∏ j : Fin m, zakHermite1D (α j) (v ⟨2 * j.1, by omega⟩) (v ⟨2 * j.1 + 1, by omega⟩) :=
  (rfl)

theorem contDiff_zakHermite (m : ℕ) (α : Fin m → ℕ) : ContDiff ℝ ∞ (zakHermite m α) := by
  have hfun : zakHermite m α = ∏ j ∈ Finset.univ,
      (fun v : Fin (2 * m) → ℝ ↦
        zakHermite1D (α j) (v ⟨2 * j.1, by omega⟩) (v ⟨2 * j.1 + 1, by omega⟩)) := by
    funext v; simp [zakHermite_apply, Finset.prod_apply]
  rw [hfun]
  refine Finset.prod_induction _ (p := fun f : (Fin (2 * m) → ℝ) → ℂ ↦ ContDiff ℝ ∞ f)
    (fun _ _ hf hg ↦ hf.mul hg) contDiff_const fun j _ ↦ ?_
  exact (contDiff_zakHermite1D (α j)).comp
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (2 * m) ↦ ℝ)
        ⟨2 * j.1, by omega⟩).contDiff.prodMk
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (2 * m) ↦ ℝ)
        ⟨2 * j.1 + 1, by omega⟩).contDiff)

theorem zakHermite_equivariant (m : ℕ) (α : Fin m → ℕ) (v : Fin (2 * m) → ℝ)
    (k : Fin (2 * m) → ℤ) :
    zakHermite m α (v + fun i ↦ (k i : ℝ)) = thetaCocycle m k v * zakHermite m α v := by
  simp only [zakHermite_apply, Pi.add_apply, zakHermite1D_add_int, Finset.prod_mul_distrib,
    ← Complex.exp_sum, thetaCocycle_apply, thetaPhase_apply]
  congr 2
  push_cast
  rw [Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Smooth Zak--Hermite basis section `Z_α ⊗ e_ε` of `ThetaFiber m γ`. -/
def zakHermiteSection (m : ℕ) {γ : Type*} [Fintype γ] [DecidableEq γ]
    (α : Fin m → ℕ) (ε : γ) :
    Cₛ^∞⟮torusModel (2 * m); EuclideanSpace ℂ γ, ThetaFiber m γ⟯ :=
  sectionOfEquivariant
    (fun v ↦ zakHermite m α v • EuclideanSpace.single ε (1 : ℂ))
    ((contDiff_zakHermite m α).smul contDiff_const)
    (fun v k ↦ by rw [zakHermite_equivariant, mul_smul])

@[simp] theorem liftSection_zakHermiteSection (m : ℕ) {γ : Type*} [Fintype γ] [DecidableEq γ]
    (α : Fin m → ℕ) (ε : γ) (v : Fin (2 * m) → ℝ) :
    liftSection (zakHermiteSection m α ε) v = zakHermite m α v • EuclideanSpace.single ε (1 : ℂ) :=
  congr_fun (liftSection_sectionOfEquivariant _ _ _) v

/-- Constant `a`-th coordinate vector field on `UnitAddTorus (Fin n)`. -/
def constCoordVec (n : ℕ) (a : Fin n) :
    (x : UnitAddTorus (Fin n)) → TangentSpace (torusModel n) x :=
  fun _ ↦ Pi.single (M := fun _ ↦ ℝ) a (1 : ℝ)

theorem contMDiff_constCoordVec (n : ℕ) (a : Fin n) :
    ContMDiff (torusModel n) (torusModel n).tangent ∞ (T% (constCoordVec n a)) := by
  intro p₀
  obtain ⟨v₀, hv₀⟩ := surjective_ofPi n p₀
  have hp₀ : p₀ ∈ ofPi n '' Metric.ball v₀ (1 / 4) :=
    ⟨v₀, Metric.mem_ball_self (by norm_num), hv₀⟩
  let sR : (Fin n → ℝ) → TangentBundle 𝓘(ℝ, Fin n → ℝ) (Fin n → ℝ) :=
    fun v ↦ Bundle.TotalSpace.mk' (Fin n → ℝ) (E := TangentSpace 𝓘(ℝ, Fin n → ℝ)) v
      (Pi.single (M := fun _ ↦ ℝ) a (1 : ℝ))
  have hsR : ContMDiff 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin n → ℝ).tangent ∞ sR := fun v ↦
    (Bundle.contMDiffAt_section_iff (IB := 𝓘(ℝ, Fin n → ℝ)) (F := Fin n → ℝ)
      (E := TangentSpace 𝓘(ℝ, Fin n → ℝ))
      (s := fun x : Fin n → ℝ ↦
        (Pi.single (M := fun _ ↦ ℝ) a (1 : ℝ) : TangentSpace 𝓘(ℝ, Fin n → ℝ) x)) v).mpr (by
      have htriv :
          (fun x : Fin n → ℝ ↦
            (trivializationAt (Fin n → ℝ) (TangentSpace 𝓘(ℝ, Fin n → ℝ)) v
              (Bundle.TotalSpace.mk' (Fin n → ℝ) (E := TangentSpace 𝓘(ℝ, Fin n → ℝ)) x
                (Pi.single (M := fun _ ↦ ℝ) a (1 : ℝ)))).2) =
          fun _ ↦ Pi.single (M := fun _ ↦ ℝ) a (1 : ℝ) := funext fun x ↦
        congr_arg Prod.snd (trivializationAt_model_space_apply (I := 𝓘(ℝ, Fin n → ℝ))
          (⟨x, Pi.single (M := fun _ ↦ ℝ) a (1 : ℝ)⟩ :
            TangentBundle 𝓘(ℝ, Fin n → ℝ) (Fin n → ℝ)) v)
      rw [htriv]
      exact contMDiffAt_const)
  have htm : ContMDiff 𝓘(ℝ, Fin n → ℝ).tangent (torusModel n).tangent ∞
      (tangentMap 𝓘(ℝ, Fin n → ℝ) (torusModel n) (ofPi n)) :=
    (contMDiff_ofPi n).contMDiff_tangentMap le_rfl
  have hcomp : ContMDiffAt (torusModel n) (torusModel n).tangent ∞
      (fun p ↦ tangentMap 𝓘(ℝ, Fin n → ℝ) (torusModel n) (ofPi n) (sR (localLift v₀ p))) p₀ :=
    (htm.comp hsR).contMDiffAt.comp p₀
      ((contMDiffOn_localLift v₀).contMDiffAt ((isOpen_ofPi_ball n v₀).mem_nhds hp₀))
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_ofPi_ball n v₀).mem_nhds hp₀] with p hp
  refine Bundle.TotalSpace.ext (ofPi_localLift v₀ hp).symm (heq_of_eq ?_)
  change Pi.single (M := fun _ ↦ ℝ) a (1 : ℝ) =
    mfderiv 𝓘(ℝ, Fin n → ℝ) (torusModel n) (ofPi n) (localLift v₀ p)
      (Pi.single (M := fun _ ↦ ℝ) a (1 : ℝ))
  rw [mfderiv_ofPi]; rfl

private theorem zakHermite_update (m : ℕ) (α : Fin m → ℕ) (j : Fin m) (k : ℕ)
    (v : Fin (2 * m) → ℝ) :
    zakHermite m (Function.update α j k) v =
      zakHermite1D k (v ⟨2 * j.1, by omega⟩) (v ⟨2 * j.1 + 1, by omega⟩) *
        ∏ i ∈ Finset.univ.erase j,
          zakHermite1D (α i) (v ⟨2 * i.1, by omega⟩) (v ⟨2 * i.1 + 1, by omega⟩) := by
  rw [zakHermite_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
    Function.update_self]
  congr 1
  exact Finset.prod_congr rfl fun i hi ↦ by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]

private theorem fderiv_zakHermite_single (m : ℕ) (α : Fin m → ℕ) (v : Fin (2 * m) → ℝ)
    (a : Fin (2 * m)) :
    fderiv ℝ (zakHermite m α) v (Pi.single (M := fun _ ↦ ℝ) a 1) =
      deriv (fun t : ℝ ↦ zakHermite m α (v + t • Pi.single (M := fun _ ↦ ℝ) a (1 : ℝ))) 0 := by
  have h1 : HasFDerivAt (zakHermite m α) (fderiv ℝ (zakHermite m α) v)
      (v + (0 : ℝ) • Pi.single (M := fun _ ↦ ℝ) a (1 : ℝ)) := by
    simpa using ((contDiff_zakHermite m α).differentiable (by simp) v).hasFDerivAt
  have h2 : HasDerivAt (fun t : ℝ ↦ v + t • Pi.single (M := fun _ ↦ ℝ) a (1 : ℝ))
      (Pi.single (M := fun _ ↦ ℝ) a (1 : ℝ)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
      (Pi.single (M := fun _ ↦ ℝ) a (1 : ℝ))).const_add v
  exact (h1.comp_hasDerivAt (0 : ℝ) h2).deriv.symm

/-- Lifted even-coordinate covariant ladder identity for `zakHermiteSection`. -/
theorem liftSection_thetaCovDeriv_zakHermiteSection_even (m : ℕ) {γ : Type*} [Fintype γ]
    [DecidableEq γ] (α : Fin m → ℕ) (ε : γ) (j : Fin m) (v : Fin (2 * m) → ℝ) :
    liftSection (thetaCovDeriv (constCoordVec (2 * m) ⟨2 * j.1, by omega⟩)
        (contMDiff_constCoordVec (2 * m) ⟨2 * j.1, by omega⟩) (zakHermiteSection m α ε)) v =
      (Complex.I * (Real.sqrt (Real.pi * ((α j : ℝ) + 1)) : ℂ)) •
          liftSection (zakHermiteSection m (Function.update α j (α j + 1)) ε) v +
        (Complex.I * (Real.sqrt (Real.pi * (α j : ℝ)) : ℂ)) •
          liftSection (zakHermiteSection m (Function.update α j (α j - 1)) ε) v := by
  let a : Fin (2 * m) := ⟨2 * j.1, by omega⟩
  have hlift : liftSection (zakHermiteSection m α ε) =
      fun u ↦ zakHermite m α u • EuclideanSpace.single ε (1 : ℂ) :=
    funext (liftSection_zakHermiteSection m α ε)
  rw [liftSection_thetaCovDeriv, thetaCovDerivLift_apply, hlift]
  change fderiv ℝ (fun u ↦ zakHermite m α u • EuclideanSpace.single ε (1 : ℂ)) v
        (Pi.single (M := fun _ ↦ ℝ) a 1) +
      thetaConnForm m v (Pi.single (M := fun _ ↦ ℝ) a 1) •
        (zakHermite m α v • EuclideanSpace.single ε (1 : ℂ)) = _
  have hfd : fderiv ℝ (fun u ↦ zakHermite m α u • EuclideanSpace.single ε (1 : ℂ)) v
        (Pi.single (M := fun _ ↦ ℝ) a 1) =
      fderiv ℝ (zakHermite m α) v (Pi.single (M := fun _ ↦ ℝ) a 1) •
        EuclideanSpace.single ε (1 : ℂ) := by
    have hsm := (((contDiff_zakHermite m α).differentiable (by simp) v).hasFDerivAt.smul_const
      (EuclideanSpace.single ε (1 : ℂ))).fderiv
    rw [hsm]; rfl
  rw [hfd, fderiv_zakHermite_single]
  let P : ℂ := ∏ i ∈ Finset.univ.erase j,
    zakHermite1D (α i) (v ⟨2 * i.1, by omega⟩) (v ⟨2 * i.1 + 1, by omega⟩)
  have hline : (fun t : ℝ ↦ zakHermite m α (v + t • Pi.single (M := fun _ ↦ ℝ) a (1 : ℝ))) =
      fun t : ℝ ↦ zakHermite1D (α j) (v a + t) (v ⟨2 * j.1 + 1, by omega⟩) * P := by
    funext t
    rw [zakHermite_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
    congr 1
    · have h1 : (v + t • Pi.single (M := fun _ ↦ ℝ) a (1 : ℝ)) a = v a + t := by simp [a]
      have h2 : (v + t • Pi.single (M := fun _ ↦ ℝ) a (1 : ℝ)) ⟨2 * j.1 + 1, by omega⟩ =
          v ⟨2 * j.1 + 1, by omega⟩ := by
        simp [Pi.single_eq_of_ne (show (⟨2 * j.1 + 1, by omega⟩ : Fin (2 * m)) ≠ a by
          intro h; have := congr_arg Fin.val h; dsimp [a] at this; omega)]
      exact congr_arg₂ (zakHermite1D (α j)) h1 h2
    · refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hij : i ≠ j := Finset.ne_of_mem_erase hi
      have hne1 : (⟨2 * i.1, by omega⟩ : Fin (2 * m)) ≠ a := fun h ↦
        hij (Fin.ext (by have := congr_arg Fin.val h; dsimp [a] at this; omega))
      have hne2 : (⟨2 * i.1 + 1, by omega⟩ : Fin (2 * m)) ≠ a := fun h ↦
        by have := congr_arg Fin.val h; dsimp [a] at this; omega
      simp [Pi.single_eq_of_ne hne1, Pi.single_eq_of_ne hne2]
  have hdt : deriv (fun t : ℝ ↦ zakHermite m α (v + t • Pi.single (M := fun _ ↦ ℝ) a (1 : ℝ))) 0 =
      deriv (fun u ↦ zakHermite1D (α j) u (v ⟨2 * j.1 + 1, by omega⟩)) (v a) * P := by
    rw [hline]
    have hdiff : DifferentiableAt ℝ (fun u ↦ zakHermite1D (α j) u (v ⟨2 * j.1 + 1, by omega⟩))
        (v a) :=
      (((contDiff_zakHermite1D (α j)).comp
        (contDiff_id.prodMk contDiff_const)).differentiable (by simp) (v a))
    have hadd : HasDerivAt (fun t : ℝ ↦ v a + t) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add (v a)
    have hcomp := ((by simpa using hdiff.hasDerivAt :
      HasDerivAt (fun u ↦ zakHermite1D (α j) u (v ⟨2 * j.1 + 1, by omega⟩))
        (deriv (fun u ↦ zakHermite1D (α j) u (v ⟨2 * j.1 + 1, by omega⟩)) (v a))
        (v a + 0)).scomp (0 : ℝ) hadd).mul_const P
    simpa using hcomp.deriv
  have hconn : thetaConnForm m v (Pi.single (M := fun _ ↦ ℝ) a 1) =
      2 * Real.pi * Complex.I * (v ⟨2 * j.1 + 1, by omega⟩ : ℂ) := by
    rw [thetaConnForm_apply]
    have hsum : (∑ i : Fin m, (v ⟨2 * i.1 + 1, by omega⟩ : ℂ) *
        ((Pi.single (M := fun _ ↦ ℝ) a (1 : ℝ) ⟨2 * i.1, by omega⟩ : ℝ) : ℂ)) =
        (v ⟨2 * j.1 + 1, by omega⟩ : ℂ) := by
      rw [Finset.sum_eq_single j]
      · simp [a]
      · intro i _ hij
        have hne : (⟨2 * i.1, by omega⟩ : Fin (2 * m)) ≠ a := fun h ↦
          hij (Fin.ext (by have := congr_arg Fin.val h; dsimp [a] at this; omega))
        simp [Pi.single_eq_of_ne hne]
      · intro hj; exact (hj (Finset.mem_univ j)).elim
    rw [hsum]
  rw [hdt, hconn, ← mul_smul, ← add_smul]
  simp only [liftSection_zakHermiteSection, smul_smul, ← add_smul]
  congr 1
  have hz : zakHermite m α v = zakHermite1D (α j) (v a) (v ⟨2 * j.1 + 1, by omega⟩) * P := by
    rw [zakHermite_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  rw [hz, zakHermite_update, zakHermite_update]
  have hl := deriv_fst_add_zakHermite1D (α j) (v a) (v ⟨2 * j.1 + 1, by omega⟩)
  linear_combination P * hl

/-- Lifted odd-coordinate covariant ladder identity for `zakHermiteSection`. -/
theorem liftSection_thetaCovDeriv_zakHermiteSection_odd (m : ℕ) {γ : Type*} [Fintype γ]
    [DecidableEq γ] (α : Fin m → ℕ) (ε : γ) (j : Fin m) (v : Fin (2 * m) → ℝ) :
    liftSection (thetaCovDeriv (constCoordVec (2 * m) ⟨2 * j.1 + 1, by omega⟩)
        (contMDiff_constCoordVec (2 * m) ⟨2 * j.1 + 1, by omega⟩) (zakHermiteSection m α ε)) v =
      (Real.sqrt (Real.pi * (α j : ℝ)) : ℂ) •
          liftSection (zakHermiteSection m (Function.update α j (α j - 1)) ε) v -
        (Real.sqrt (Real.pi * ((α j : ℝ) + 1)) : ℂ) •
          liftSection (zakHermiteSection m (Function.update α j (α j + 1)) ε) v := by
  let a : Fin (2 * m) := ⟨2 * j.1 + 1, by omega⟩
  have hlift : liftSection (zakHermiteSection m α ε) =
      fun u ↦ zakHermite m α u • EuclideanSpace.single ε (1 : ℂ) :=
    funext (liftSection_zakHermiteSection m α ε)
  rw [liftSection_thetaCovDeriv, thetaCovDerivLift_apply, hlift]
  change fderiv ℝ (fun u ↦ zakHermite m α u • EuclideanSpace.single ε (1 : ℂ)) v
        (Pi.single (M := fun _ ↦ ℝ) a 1) +
      thetaConnForm m v (Pi.single (M := fun _ ↦ ℝ) a 1) •
        (zakHermite m α v • EuclideanSpace.single ε (1 : ℂ)) = _
  have hfd : fderiv ℝ (fun u ↦ zakHermite m α u • EuclideanSpace.single ε (1 : ℂ)) v
        (Pi.single (M := fun _ ↦ ℝ) a 1) =
      fderiv ℝ (zakHermite m α) v (Pi.single (M := fun _ ↦ ℝ) a 1) •
        EuclideanSpace.single ε (1 : ℂ) := by
    have hsm := (((contDiff_zakHermite m α).differentiable (by simp) v).hasFDerivAt.smul_const
      (EuclideanSpace.single ε (1 : ℂ))).fderiv
    rw [hsm]; rfl
  have hconn : thetaConnForm m v (Pi.single (M := fun _ ↦ ℝ) a 1) = 0 := by
    rw [thetaConnForm_apply]
    have hsum : (∑ i : Fin m, (v ⟨2 * i.1 + 1, by omega⟩ : ℂ) *
        ((Pi.single (M := fun _ ↦ ℝ) a (1 : ℝ) ⟨2 * i.1, by omega⟩ : ℝ) : ℂ)) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        have hne : (⟨2 * i.1, by omega⟩ : Fin (2 * m)) ≠ a := fun h ↦ by
          have := congr_arg Fin.val h; dsimp [a] at this; omega
        simp [Pi.single_eq_of_ne hne]
    rw [hsum, mul_zero]
  rw [hfd, hconn, zero_smul, add_zero, fderiv_zakHermite_single]
  let P : ℂ := ∏ i ∈ Finset.univ.erase j,
    zakHermite1D (α i) (v ⟨2 * i.1, by omega⟩) (v ⟨2 * i.1 + 1, by omega⟩)
  have hline : (fun t : ℝ ↦ zakHermite m α (v + t • Pi.single (M := fun _ ↦ ℝ) a (1 : ℝ))) =
      fun t : ℝ ↦ zakHermite1D (α j) (v ⟨2 * j.1, by omega⟩) (v a + t) * P := by
    funext t
    rw [zakHermite_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
    congr 1
    · have h1 : (v + t • Pi.single (M := fun _ ↦ ℝ) a (1 : ℝ)) ⟨2 * j.1, by omega⟩ =
          v ⟨2 * j.1, by omega⟩ := by
        simp [Pi.single_eq_of_ne (show (⟨2 * j.1, by omega⟩ : Fin (2 * m)) ≠ a by
          intro h; have := congr_arg Fin.val h; dsimp [a] at this; omega)]
      have h2 : (v + t • Pi.single (M := fun _ ↦ ℝ) a (1 : ℝ)) a = v a + t := by simp [a]
      exact congr_arg₂ (zakHermite1D (α j)) h1 h2
    · refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hij : i ≠ j := Finset.ne_of_mem_erase hi
      have hne1 : (⟨2 * i.1, by omega⟩ : Fin (2 * m)) ≠ a := fun h ↦ by
        have := congr_arg Fin.val h; dsimp [a] at this; omega
      have hne2 : (⟨2 * i.1 + 1, by omega⟩ : Fin (2 * m)) ≠ a := fun h ↦
        hij (Fin.ext (by have := congr_arg Fin.val h; dsimp [a] at this; omega))
      simp [Pi.single_eq_of_ne hne1, Pi.single_eq_of_ne hne2]
  have hdt : deriv (fun t : ℝ ↦ zakHermite m α (v + t • Pi.single (M := fun _ ↦ ℝ) a (1 : ℝ))) 0 =
      deriv (fun u ↦ zakHermite1D (α j) (v ⟨2 * j.1, by omega⟩) u) (v a) * P := by
    rw [hline]
    have hdiff : DifferentiableAt ℝ (fun u ↦ zakHermite1D (α j) (v ⟨2 * j.1, by omega⟩) u) (v a) :=
      (((contDiff_zakHermite1D (α j)).comp
        (contDiff_const.prodMk contDiff_id)).differentiable (by simp) (v a))
    have hadd : HasDerivAt (fun t : ℝ ↦ v a + t) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add (v a)
    have hcomp := ((by simpa using hdiff.hasDerivAt :
      HasDerivAt (fun u ↦ zakHermite1D (α j) (v ⟨2 * j.1, by omega⟩) u)
        (deriv (fun u ↦ zakHermite1D (α j) (v ⟨2 * j.1, by omega⟩) u) (v a))
        (v a + 0)).scomp (0 : ℝ) hadd).mul_const P
    simpa using hcomp.deriv
  rw [hdt]
  simp only [liftSection_zakHermiteSection, smul_smul, ← sub_smul]
  congr 1
  rw [zakHermite_update, zakHermite_update, deriv_snd_zakHermite1D]
  ring

/-- `L²`-level even-coordinate covariant ladder identity for `zakHermiteSection`. -/
theorem thetaCovDeriv_zakHermiteSection_even (m : ℕ) {γ : Type*} [Fintype γ] [DecidableEq γ]
    (α : Fin m → ℕ) (ε : γ) (j : Fin m) :
    sectionToL2 m (thetaCovDeriv (constCoordVec (2 * m) ⟨2 * j.1, by omega⟩)
        (contMDiff_constCoordVec (2 * m) ⟨2 * j.1, by omega⟩) (zakHermiteSection m α ε)) =
      (Complex.I * (Real.sqrt (Real.pi * ((α j : ℝ) + 1)) : ℂ)) •
          sectionToL2 m (zakHermiteSection m (Function.update α j (α j + 1)) ε) +
        (Complex.I * (Real.sqrt (Real.pi * (α j : ℝ)) : ℂ)) •
          sectionToL2 m (zakHermiteSection m (Function.update α j (α j - 1)) ε) := by
  refine Lp.ext ?_
  filter_upwards [sectionToL2_ae m (thetaCovDeriv (constCoordVec (2 * m) ⟨2 * j.1, by omega⟩)
      (contMDiff_constCoordVec (2 * m) ⟨2 * j.1, by omega⟩) (zakHermiteSection m α ε)),
    Lp.coeFn_add ((Complex.I * (Real.sqrt (Real.pi * ((α j : ℝ) + 1)) : ℂ)) •
      sectionToL2 m (zakHermiteSection m (Function.update α j (α j + 1)) ε))
      ((Complex.I * (Real.sqrt (Real.pi * (α j : ℝ)) : ℂ)) •
      sectionToL2 m (zakHermiteSection m (Function.update α j (α j - 1)) ε)),
    Lp.coeFn_smul (Complex.I * (Real.sqrt (Real.pi * ((α j : ℝ) + 1)) : ℂ))
      (sectionToL2 m (zakHermiteSection m (Function.update α j (α j + 1)) ε)),
    Lp.coeFn_smul (Complex.I * (Real.sqrt (Real.pi * (α j : ℝ)) : ℂ))
      (sectionToL2 m (zakHermiteSection m (Function.update α j (α j - 1)) ε)),
    sectionToL2_ae m (zakHermiteSection m (Function.update α j (α j + 1)) ε),
    sectionToL2_ae m (zakHermiteSection m (Function.update α j (α j - 1)) ε)]
    with v hL hadd hs1 hs2 h1 h2
  rw [hL, hadd, Pi.add_apply, hs1, hs2, Pi.smul_apply, Pi.smul_apply, h1, h2]
  exact liftSection_thetaCovDeriv_zakHermiteSection_even m α ε j v

/-- `L²`-level odd-coordinate covariant ladder identity for `zakHermiteSection`. -/
theorem thetaCovDeriv_zakHermiteSection_odd (m : ℕ) {γ : Type*} [Fintype γ] [DecidableEq γ]
    (α : Fin m → ℕ) (ε : γ) (j : Fin m) :
    sectionToL2 m (thetaCovDeriv (constCoordVec (2 * m) ⟨2 * j.1 + 1, by omega⟩)
        (contMDiff_constCoordVec (2 * m) ⟨2 * j.1 + 1, by omega⟩) (zakHermiteSection m α ε)) =
      (Real.sqrt (Real.pi * (α j : ℝ)) : ℂ) •
          sectionToL2 m (zakHermiteSection m (Function.update α j (α j - 1)) ε) -
        (Real.sqrt (Real.pi * ((α j : ℝ) + 1)) : ℂ) •
          sectionToL2 m (zakHermiteSection m (Function.update α j (α j + 1)) ε) := by
  refine Lp.ext ?_
  filter_upwards [sectionToL2_ae m (thetaCovDeriv (constCoordVec (2 * m) ⟨2 * j.1 + 1, by omega⟩)
      (contMDiff_constCoordVec (2 * m) ⟨2 * j.1 + 1, by omega⟩) (zakHermiteSection m α ε)),
    Lp.coeFn_sub ((Real.sqrt (Real.pi * (α j : ℝ)) : ℂ) •
      sectionToL2 m (zakHermiteSection m (Function.update α j (α j - 1)) ε))
      ((Real.sqrt (Real.pi * ((α j : ℝ) + 1)) : ℂ) •
      sectionToL2 m (zakHermiteSection m (Function.update α j (α j + 1)) ε)),
    Lp.coeFn_smul (Real.sqrt (Real.pi * (α j : ℝ)) : ℂ)
      (sectionToL2 m (zakHermiteSection m (Function.update α j (α j - 1)) ε)),
    Lp.coeFn_smul (Real.sqrt (Real.pi * ((α j : ℝ) + 1)) : ℂ)
      (sectionToL2 m (zakHermiteSection m (Function.update α j (α j + 1)) ε)),
    sectionToL2_ae m (zakHermiteSection m (Function.update α j (α j - 1)) ε),
    sectionToL2_ae m (zakHermiteSection m (Function.update α j (α j + 1)) ε)]
    with v hL hsub hs1 hs2 h1 h2
  rw [hL, hsub, Pi.sub_apply, hs1, hs2, Pi.smul_apply, Pi.smul_apply, h1, h2]
  exact liftSection_thetaCovDeriv_zakHermiteSection_odd m α ε j v

private def pairSplitEquiv (m : ℕ) :
    (Fin (2 * (m + 1)) → ℝ) ≃ᵐ (ℝ × ℝ) × (Fin (2 * m) → ℝ) :=
  ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (2 * m + 2) ↦ ℝ) (Fin.last (2 * m + 1))).trans
    ((MeasurableEquiv.refl ℝ).prodCongr
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (2 * m + 1) ↦ ℝ) (Fin.last (2 * m))))).trans
    ((MeasurableEquiv.prodAssoc.symm).trans
      (MeasurableEquiv.prodComm.prodCongr (MeasurableEquiv.refl _)))

private theorem pairSplitEquiv_apply (m : ℕ) (v : Fin (2 * (m + 1)) → ℝ) :
    pairSplitEquiv m v =
      ((v ⟨2 * m, by omega⟩, v ⟨2 * m +
        1, by omega⟩), fun i : Fin (2 * m) ↦ v ⟨i.1, by omega⟩) := by
  refine Prod.ext (Prod.ext ?_ ?_) (funext fun i ↦ ?_)
  · change v ((Fin.last (2 * m + 1)).succAbove (Fin.last (2 * m))) = v ⟨2 * m, by omega⟩
    rw [Fin.succAbove_last]; rfl
  · rfl
  · change v ((Fin.last (2 * m + 1)).succAbove ((Fin.last (2 * m)).succAbove i)) =
      v ⟨i.1, by omega⟩
    rw [Fin.succAbove_last, Fin.succAbove_last]; rfl

private theorem pairSplitEquiv_measurePreserving (m : ℕ) :
    MeasurePreserving (pairSplitEquiv m) volume volume := by
  have h1 := volume_preserving_piFinSuccAbove (fun _ : Fin (2 * m + 2) ↦ ℝ) (Fin.last (2 * m + 1))
  have h2 := (MeasurePreserving.id (volume : Measure ℝ)).prod
    (volume_preserving_piFinSuccAbove (fun _ : Fin (2 * m + 1) ↦ ℝ) (Fin.last (2 * m)))
  have h3 := (measurePreserving_prodAssoc (volume : Measure ℝ) (volume : Measure ℝ)
    (volume : Measure (Fin (2 * m) → ℝ))).symm
  have h4 := (Measure.measurePreserving_swap (μ := (volume : Measure ℝ))
    (ν := (volume : Measure ℝ))).prod (MeasurePreserving.id (volume : Measure (Fin (2 * m) → ℝ)))
  have hcomp := h4.comp (h3.comp (h2.comp h1))
  have hfun : (pairSplitEquiv m : (Fin (2 * (m + 1)) → ℝ) → (ℝ × ℝ) × (Fin (2 * m) → ℝ)) =
      Prod.map Prod.swap id ∘ MeasurableEquiv.prodAssoc.symm ∘
        Prod.map id (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (2 * m + 1) ↦ ℝ)
          (Fin.last (2 * m))) ∘
        MeasurableEquiv.piFinSuccAbove (fun _ : Fin (2 * m + 2) ↦ ℝ) (Fin.last (2 * m + 1)) := by
    funext v; rfl
  rw [hfun]
  simpa only [Measure.volume_eq_prod] using hcomp

private theorem pairSplitEquiv_preimage_unitCube (m : ℕ) :
    pairSplitEquiv m ⁻¹' ((Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) ×ˢ unitCube (2 * m)) =
      unitCube (2 * (m + 1)) := by
  ext v
  simp only [Set.mem_preimage, Set.mem_prod, pairSplitEquiv_apply, Set.mem_pi,
    Set.mem_univ, forall_true_left]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩ i
    by_cases hi : i.1 < 2 * m
    · exact h3 ⟨i.1, hi⟩
    · by_cases hi2 : i.1 = 2 * m
      · convert h1 using 2; exact Fin.ext hi2
      · have hi3 : i.1 = 2 * m + 1 := by omega
        convert h2 using 2; exact Fin.ext hi3
  · intro hv
    exact ⟨⟨hv _, hv _⟩, fun i ↦ hv _⟩

private theorem pairSplitEquiv_measurePreserving_restrict (m : ℕ) :
    MeasurePreserving (pairSplitEquiv m) (volume.restrict (unitCube (2 * (m + 1))))
      ((volume.restrict (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1)).prod
        (volume.restrict (unitCube (2 * m)))) := by
  have hres := (pairSplitEquiv_measurePreserving m).restrict_preimage_emb
    (pairSplitEquiv m).measurableEmbedding
    ((Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) ×ˢ unitCube (2 * m))
  rw [pairSplitEquiv_preimage_unitCube, Measure.volume_eq_prod, ← Measure.prod_restrict] at hres
  exact hres

private theorem zakHermite_succ (m : ℕ) (α : Fin (m + 1) → ℕ) (v : Fin (2 * (m + 1)) → ℝ) :
    zakHermite (m + 1) α v =
      zakHermite1D (α (Fin.last m)) (pairSplitEquiv m v).1.1 (pairSplitEquiv m v).1.2 *
        zakHermite m (fun j : Fin m ↦ α j.castSucc) (pairSplitEquiv m v).2 := by
  rw [zakHermite_apply, Fin.prod_univ_castSucc, mul_comm, pairSplitEquiv_apply]; rfl

private theorem integral_conj_mul_zakHermite (m : ℕ) (α β : Fin m → ℕ) :
    ∫ v in unitCube (2 * m), starRingEnd ℂ (zakHermite m α v) * zakHermite m β v =
      if α = β then 1 else 0 := by
  induction m with
  | zero =>
    have hαβ : α = β := Subsingleton.elim α β
    simp [hαβ, zakHermite, Measure.real_def, volume_unitCube]
  | succ m ih =>
    let e := pairSplitEquiv m
    have hfn : (fun v : Fin (2 * (m + 1)) → ℝ ↦
        starRingEnd ℂ (zakHermite (m + 1) α v) * zakHermite (m + 1) β v) =
        fun v ↦ (starRingEnd ℂ (zakHermite1D (α (Fin.last m)) (e v).1.1 (e v).1.2) *
            zakHermite1D (β (Fin.last m)) (e v).1.1 (e v).1.2) *
          (starRingEnd ℂ (zakHermite m (fun j ↦ α j.castSucc) (e v).2) *
            zakHermite m (fun j ↦ β j.castSucc) (e v).2) := by
      funext v; simp only [zakHermite_succ, map_mul]; ring
    rw [hfn, (pairSplitEquiv_measurePreserving_restrict m).integral_comp'
      (fun q : (ℝ × ℝ) × (Fin (2 * m) → ℝ) ↦
        (starRingEnd ℂ (zakHermite1D (α (Fin.last m)) q.1.1 q.1.2) *
          zakHermite1D (β (Fin.last m)) q.1.1 q.1.2) *
        (starRingEnd ℂ (zakHermite m (fun j ↦ α j.castSucc) q.2) *
          zakHermite m (fun j ↦ β j.castSucc) q.2)),
      integral_prod_mul
        (f := fun p : ℝ × ℝ ↦ starRingEnd ℂ (zakHermite1D (α (Fin.last m)) p.1 p.2) *
          zakHermite1D (β (Fin.last m)) p.1 p.2)
        (g := fun w : Fin (2 * m) → ℝ ↦ starRingEnd ℂ (zakHermite m (fun j ↦ α j.castSucc) w) *
          zakHermite m (fun j ↦ β j.castSucc) w),
      integral_conj_mul_zakHermite1D, ih]
    by_cases h : α = β
    · subst h; simp
    · simp only [h, ↓reduceIte]
      by_cases hlast : α (Fin.last m) = β (Fin.last m)
      · have hinit : (fun j : Fin m ↦ α j.castSucc) ≠ fun j : Fin m ↦ β j.castSucc := by
          intro heq; apply h; ext i
          refine Fin.lastCases hlast (fun j ↦ congr_fun heq j) i
        simp [hlast, hinit]
      · simp [hlast]

private theorem zakHermite_scalar_complete (m : ℕ)
    (f : Lp ℂ 2 (volume.restrict (unitCube (2 * m))))
    (hf : ∀ α : Fin m → ℕ,
      ∫ v in unitCube (2 * m), starRingEnd ℂ (zakHermite m α v) * (f : (Fin (2 * m) → ℝ) →
        ℂ) v = 0) :
    f = 0 := by
  induction m with
  | zero =>
    have h0 := hf (fun i ↦ Fin.elim0 i)
    have hconst : ∀ v : Fin 0 → ℝ, (f : (Fin 0 → ℝ) → ℂ) v = (f : (Fin 0 → ℝ) → ℂ) 0 :=
      fun v ↦ congr_arg _ (Subsingleton.elim v 0)
    have hint : ∫ v in unitCube 0, (f : (Fin 0 → ℝ) → ℂ) v = (f : (Fin 0 → ℝ) → ℂ) 0 := by
      simp_rw [hconst]; simp [Measure.real_def, volume_unitCube]
    simp only [zakHermite, Finset.univ_eq_empty, Finset.prod_empty, map_one, one_mul] at h0
    rw [hint] at h0
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_zero ℂ 2 (volume.restrict (unitCube 0))] with v hv
    rw [hconst v, h0, hv, Pi.zero_apply]
  | succ m ih =>
    let e := pairSplitEquiv m
    let μ1 : Measure (ℝ × ℝ) := volume.restrict (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1)
    let μ2 : Measure (Fin (2 * m) → ℝ) := volume.restrict (unitCube (2 * m))
    let g : (ℝ × ℝ) × (Fin (2 * m) → ℝ) → ℂ := fun q ↦ (f : (Fin (2 * (m + 1)) → ℝ) → ℂ) (e.symm q)
    have hmp := pairSplitEquiv_measurePreserving_restrict m
    have hg_mem : MemLp g 2 (μ1.prod μ2) :=
      (Lp.memLp f).comp_measurePreserving hmp.symm
    let G : (ℝ × ℝ) × (Fin (2 * m) → ℝ) → ℂ := hg_mem.aestronglyMeasurable.mk g
    have hG_sm : StronglyMeasurable G := hg_mem.aestronglyMeasurable.stronglyMeasurable_mk
    have hG_ae : g =ᵐ[μ1.prod μ2] G := hg_mem.aestronglyMeasurable.ae_eq_mk
    have hG_mem : MemLp G 2 (μ1.prod μ2) := hg_mem.ae_eq hG_ae
    have hG_lint : ∫⁻ q, ‖G q‖ₑ ^ 2 ∂(μ1.prod μ2) < ⊤ := by
      have h := hG_mem.eLpNorm_lt_top
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
        hG_sm.aestronglyMeasurable] at h
      simpa [ENNReal.rpow_two] using
        (ENNReal.rpow_lt_top_iff_of_pos (by norm_num : (0 : ℝ) < 1 / 2)).mp h
    have hslice_ae : ∀ᵐ p ∂μ1, MemLp (fun w ↦ G (p, w)) 2 μ2 := by
      have hton : ∫⁻ p, ∫⁻ w, ‖G (p, w)‖ₑ ^ 2 ∂μ2 ∂μ1 < ⊤ := by
        rw [← lintegral_prod _ (hG_sm.measurable.eNorm.pow_const 2).aemeasurable]; exact hG_lint
      filter_upwards [ae_lt_top (hG_sm.measurable.eNorm.pow_const 2).lintegral_prod_right hton.ne]
        with p hp
      have hsm_p : StronglyMeasurable fun w ↦ G (p, w) :=
        hG_sm.comp_measurable (measurable_const.prodMk measurable_id)
      change eLpNorm (fun w ↦ G (p, w)) 2 μ2 < ⊤
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
        hsm_p.aestronglyMeasurable]
      exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) (by simpa [ENNReal.rpow_two] using hp.ne)
    have horth_β : ∀ β : Fin m → ℕ,
        ∀ᵐ p ∂μ1, ∫ w in unitCube (2 * m), starRingEnd ℂ (zakHermite m β w) * G (p, w) = 0 := by
      intro β
      let hβ : ℝ × ℝ → ℂ := fun p ↦ ∫ w, starRingEnd ℂ (zakHermite m β w) * G (p, w) ∂μ2
      have hβ_sm : StronglyMeasurable hβ :=
        (((Complex.continuous_conj.comp (contDiff_zakHermite m β).continuous).comp
          continuous_snd).stronglyMeasurable.mul hG_sm).integral_prod_right
      have hZβ_mem : MemLp (fun w ↦ starRingEnd ℂ (zakHermite m β w)) 2 μ2 :=
        memLp_two_of_continuous_unitCube
          (Complex.continuous_conj.comp (contDiff_zakHermite m β).continuous)
      have hβ_mem : MemLp hβ 2 μ1 := by
        obtain ⟨C, hC⟩ :=
          (isCompact_univ_pi fun _ : Fin (2 * m) ↦ isCompact_Icc).exists_bound_of_continuousOn
            (contDiff_zakHermite m β).continuous.continuousOn
        have hbd : ∀ᵐ p ∂μ1, ‖hβ p‖ₑ ^ 2 ≤ ENNReal.ofReal (C ^ 2) * ∫⁻ w, ‖G (p, w)‖ₑ ^ 2 ∂μ2 := by
          filter_upwards [hslice_ae] with p hp
          have hint_p : Integrable (fun w ↦ starRingEnd ℂ (zakHermite m β w) * G (p, w)) μ2 :=
            hZβ_mem.integrable_mul hp
          have hcs : ‖hβ p‖ ≤ C * ∫ w, ‖G (p, w)‖ ∂μ2 := by
            calc ‖hβ p‖ ≤ ∫ w, ‖starRingEnd ℂ (zakHermite m β w) * G (p, w)‖ ∂μ2 :=
                  norm_integral_le_integral_norm _
              _ ≤ ∫ w, C * ‖G (p, w)‖ ∂μ2 := by
                  refine integral_mono_ae hint_p.norm
                    ((hp.integrable one_le_two).norm.const_mul C) ?_
                  filter_upwards [ae_restrict_mem (measurableSet_unitCube (2 * m))] with w hw
                  rw [norm_mul, Complex.norm_conj]
                  exact mul_le_mul_of_nonneg_right
                    (hC w fun i _ ↦ Ioo_subset_Icc_self (hw i trivial)) (norm_nonneg _)
              _ = C * ∫ w, ‖G (p, w)‖ ∂μ2 := integral_const_mul _ _
          have hjen : (∫ w, ‖G (p, w)‖ ∂μ2) ^ 2 ≤ ∫ w, ‖G (p, w)‖ ^ 2 ∂μ2 := by
            have h2eq : ENNReal.ofReal (2 : ℝ) = (2 : ℝ≥0∞) := by norm_num
            have hcs2 := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg
              Real.HolderConjugate.two_two
              (Eventually.of_forall fun _ ↦ norm_nonneg _)
                (Eventually.of_forall fun _ ↦ zero_le_one)
              (h2eq.symm ▸ hp.norm) (h2eq.symm ▸ memLp_const (1 : ℝ))
            have hvol : μ2.real Set.univ = 1 := by
              simp [μ2, Measure.real, volume_unitCube]
            simp only [mul_one, one_pow, integral_const, smul_eq_mul, hvol,
              Real.rpow_two, one_div] at hcs2
            have hsq := pow_le_pow_left₀ (integral_nonneg fun _ ↦ norm_nonneg _) hcs2 2
            refine hsq.trans_eq ?_
            rw [Real.one_rpow, mul_one, ← Real.rpow_natCast,
              ← Real.rpow_mul (integral_nonneg fun _ ↦ sq_nonneg _)]
            norm_num
          have hsq : ‖hβ p‖ ^ 2 ≤ C ^ 2 * ∫ w, ‖G (p, w)‖ ^ 2 ∂μ2 := by
            calc ‖hβ p‖ ^ 2 ≤ (C * ∫ w, ‖G (p, w)‖ ∂μ2) ^ 2 :=
                  pow_le_pow_left₀ (norm_nonneg _) hcs 2
              _ = C ^ 2 * (∫ w, ‖G (p, w)‖ ∂μ2) ^ 2 := mul_pow _ _ _
              _ ≤ C ^ 2 * ∫ w, ‖G (p, w)‖ ^ 2 ∂μ2 := mul_le_mul_of_nonneg_left hjen (sq_nonneg C)
          have hof := ENNReal.ofReal_le_ofReal hsq
          rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ENNReal.ofReal_mul (sq_nonneg C),
            ofReal_integral_eq_lintegral_ofReal hp.norm.integrable_sq
              (Eventually.of_forall fun _ ↦ sq_nonneg _)] at hof
          refine hof.trans_eq ?_
          congr 1; refine lintegral_congr fun w ↦ ?_
          rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
        change eLpNorm hβ 2 μ1 < ⊤
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
          hβ_sm.aestronglyMeasurable]
        refine ENNReal.rpow_lt_top_of_nonneg (by norm_num) (ne_of_lt ?_)
        simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
        calc ∫⁻ p, ‖hβ p‖ₑ ^ 2 ∂μ1
            ≤ ∫⁻ p, ENNReal.ofReal (C ^ 2) * ∫⁻ w, ‖G (p, w)‖ₑ ^ 2 ∂μ2 ∂μ1 := lintegral_mono_ae hbd
          _ = ENNReal.ofReal (C ^ 2) * ∫⁻ p, ∫⁻ w, ‖G (p, w)‖ₑ ^ 2 ∂μ2 ∂μ1 :=
              lintegral_const_mul _ (hG_sm.measurable.eNorm.pow_const 2).lintegral_prod_right
          _ < ⊤ := by
              rw [← lintegral_prod _ (hG_sm.measurable.eNorm.pow_const 2).aemeasurable]
              exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hG_lint
      have hβ_zero : hβ_mem.toLp hβ = 0 := by
        refine zakHermite1D_complete (hβ_mem.toLp hβ) fun k ↦ ?_
        let α : Fin (m + 1) → ℕ := Fin.snoc β k
        have h0 := hf α
        have hprod_int : Integrable (fun q : (ℝ × ℝ) × (Fin (2 * m) → ℝ) ↦
            starRingEnd ℂ (zakHermite1D k q.1.1 q.1.2) *
              (starRingEnd ℂ (zakHermite m β q.2) * G q)) (μ1.prod μ2) := by
          have hZ : MemLp (fun q : (ℝ × ℝ) × (Fin (2 * m) → ℝ) ↦
              starRingEnd ℂ (zakHermite1D k q.1.1 q.1.2) * starRingEnd ℂ (zakHermite m β q.2))
              2 (μ1.prod μ2) := by
            have hcont : Continuous fun q : (ℝ × ℝ) × (Fin (2 * m) → ℝ) ↦
                starRingEnd ℂ (zakHermite1D k q.1.1 q.1.2) *
                  starRingEnd ℂ (zakHermite m β q.2) :=
              ((Complex.continuous_conj.comp
                (contDiff_zakHermite1D k).continuous).comp continuous_fst).mul
                ((Complex.continuous_conj.comp
                  (contDiff_zakHermite m β).continuous).comp continuous_snd)
            obtain ⟨C, hC⟩ := ((isCompact_Icc.prod isCompact_Icc).prod
              (isCompact_univ_pi fun _ : Fin (2 * m) ↦ isCompact_Icc)).exists_bound_of_continuousOn
              hcont.continuousOn
            refine MemLp.of_bound hcont.aestronglyMeasurable C ?_
            have hres_prod : μ1.prod μ2 = (volume.prod volume).restrict
                ((Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) ×ˢ unitCube (2 * m)) := by
              rw [Measure.prod_restrict]
            rw [hres_prod]
            filter_upwards [ae_restrict_mem
              ((measurableSet_Ioo.prod measurableSet_Ioo).prod (measurableSet_unitCube (2 * m)))]
              with q hq
            exact hC q ⟨⟨Ioo_subset_Icc_self hq.1.1, Ioo_subset_Icc_self hq.1.2⟩,
              fun i _ ↦ Ioo_subset_Icc_self (hq.2 i trivial)⟩
          have heq : (fun q : (ℝ × ℝ) × (Fin (2 * m) → ℝ) ↦
              starRingEnd ℂ (zakHermite1D k q.1.1 q.1.2) *
                (starRingEnd ℂ (zakHermite m β q.2) * G q)) =
              (fun q ↦ starRingEnd ℂ (zakHermite1D k q.1.1 q.1.2) *
                starRingEnd ℂ (zakHermite m β q.2)) * G :=
            funext fun q ↦ by simp [Pi.mul_apply, mul_assoc]
          rw [heq]; exact hZ.integrable_mul hG_mem
        rw [L2.inner_def]
        have hlhs : ∫ p, ⟪(zakHermite1DLp k : ℝ × ℝ → ℂ) p, (hβ_mem.toLp hβ : ℝ × ℝ → ℂ) p⟫_ℂ ∂μ1 =
            ∫ p, starRingEnd ℂ (zakHermite1D k p.1 p.2) * hβ p ∂μ1 := by
          refine integral_congr_ae ?_
          filter_upwards [zakHermite1DLp_ae k, hβ_mem.coeFn_toLp] with p h1 h2
          rw [h1, h2, RCLike.inner_apply, mul_comm]
        rw [hlhs]
        have hstep : ∫ p, starRingEnd ℂ (zakHermite1D k p.1 p.2) * hβ p ∂μ1 =
            ∫ q, starRingEnd ℂ (zakHermite1D k q.1.1 q.1.2) *
              (starRingEnd ℂ (zakHermite m β q.2) * G q) ∂(μ1.prod μ2) := by
          rw [integral_prod _ hprod_int]
          refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
          simp only [hβ, ← integral_const_mul]
        rw [hstep]
        have hcongrG : ∫ q, starRingEnd ℂ (zakHermite1D k q.1.1 q.1.2) *
              (starRingEnd ℂ (zakHermite m β q.2) * G q) ∂(μ1.prod μ2) =
            ∫ q, starRingEnd ℂ (zakHermite1D k q.1.1 q.1.2) *
              (starRingEnd ℂ (zakHermite m β q.2) * g q) ∂(μ1.prod μ2) := by
          refine integral_congr_ae ?_
          filter_upwards [hG_ae] with q hq; rw [hq]
        rw [hcongrG, ← hmp.integral_comp']
        have hfn : (fun v : Fin (2 * (m + 1)) → ℝ ↦
            starRingEnd ℂ (zakHermite1D k (e v).1.1 (e v).1.2) *
              (starRingEnd ℂ (zakHermite m β (e v).2) * g (e v))) =
            fun v ↦ starRingEnd ℂ (zakHermite (m + 1) α v) * (f : (Fin (2 * (m + 1)) → ℝ) →
              ℂ) v := by
          funext v
          have hα1 : α (Fin.last m) = k := by simp [α]
          have hα2 : (fun j : Fin m ↦ α j.castSucc) = β :=
            funext fun j ↦ by simp [α]
          simp only [g, e.symm_apply_apply, zakHermite_succ, hα1, hα2, map_mul, mul_assoc]
          rfl
        rw [hfn]; exact h0
      filter_upwards [hβ_mem.coeFn_toLp, Lp.coeFn_zero ℂ 2 μ1] with p h1 h2
      change hβ p = 0
      rw [← h1, hβ_zero, h2, Pi.zero_apply]
    have hall : ∀ᵐ p ∂μ1, ∀ β : Fin m → ℕ,
        ∫ w in unitCube (2 * m), starRingEnd ℂ (zakHermite m β w) * G (p, w) = 0 :=
      ae_all_iff.mpr horth_β
    have hslice_zero : ∀ᵐ p ∂μ1, (fun w ↦ G (p, w)) =ᵐ[μ2] 0 := by
      filter_upwards [hslice_ae, hall] with p hp hβ0
      have hlp : hp.toLp (fun w ↦ G (p, w)) = 0 := by
        refine ih (hp.toLp (fun w ↦ G (p, w))) fun β ↦ ?_
        have hc : ∫ w in unitCube (2 * m),
            starRingEnd ℂ (zakHermite m β w) *
              (hp.toLp (fun w ↦ G (p, w)) : (Fin (2 * m) → ℝ) → ℂ) w =
            ∫ w in unitCube (2 * m), starRingEnd ℂ (zakHermite m β w) * G (p, w) := by
          refine integral_congr_ae ?_
          filter_upwards [hp.coeFn_toLp] with w hw; rw [hw]
        rw [hc, hβ0 β]
      filter_upwards [hp.coeFn_toLp, Lp.coeFn_zero ℂ 2 μ2] with w h1 h2
      rw [← h1, hlp, h2]
    have hG_zero : G =ᵐ[μ1.prod μ2] 0 := by
      have hlint0 : ∫⁻ q, ‖G q‖ₑ ^ 2 ∂(μ1.prod μ2) = 0 := by
        rw [lintegral_prod _ (hG_sm.measurable.eNorm.pow_const 2).aemeasurable]
        have h0 : (fun p ↦ ∫⁻ w, ‖G (p, w)‖ₑ ^ 2 ∂μ2) =ᵐ[μ1] fun _ ↦ (0 : ℝ≥0∞) := by
          filter_upwards [hslice_zero] with p hp
          have h0w : (fun w ↦ ‖G (p, w)‖ₑ ^ 2) =ᵐ[μ2] fun _ ↦ (0 : ℝ≥0∞) := by
            filter_upwards [hp] with w hw; simp [hw]
          rw [lintegral_congr_ae h0w, lintegral_zero]
        rw [lintegral_congr_ae h0, lintegral_zero]
      have hsq := (lintegral_eq_zero_iff (hG_sm.measurable.eNorm.pow_const 2)).mp hlint0
      filter_upwards [hsq] with q hq
      exact eNorm_eq_zero.mp (by simpa using hq)
    have hg_zero : g =ᵐ[μ1.prod μ2] 0 := hG_ae.trans hG_zero
    have hf_zero : (f : (Fin (2 * (m + 1)) → ℝ) →
      ℂ) =ᵐ[volume.restrict (unitCube (2 * (m + 1)))] 0 := by
      filter_upwards [hmp.quasiMeasurePreserving.ae hg_zero] with v hv
      simpa [g, e] using hv
    refine Lp.ext ?_
    filter_upwards [hf_zero, Lp.coeFn_zero ℂ 2 (volume.restrict (unitCube (2 * (m + 1))))]
      with v h1 h2
    rw [h1, h2]

private theorem orthonormal_zakHermiteSection (m : ℕ) (γ : Type*) [Fintype γ] [DecidableEq γ] :
    Orthonormal ℂ (fun p : (Fin m → ℕ) × γ ↦ sectionToL2 m (zakHermiteSection m p.1 p.2)) := by
  rw [orthonormal_iff_ite]
  rintro ⟨α, ε⟩ ⟨β, δ⟩
  rw [inner_sectionToL2]
  have hfn : ∀ v : Fin (2 * m) → ℝ,
      ⟪liftSection (zakHermiteSection m α ε) v, liftSection (zakHermiteSection m β δ) v⟫_ℂ =
        (starRingEnd ℂ (zakHermite m α v) * zakHermite m β v) *
          ⟪EuclideanSpace.single ε (1 : ℂ), EuclideanSpace.single δ (1 : ℂ)⟫_ℂ := fun v ↦ by
    simp only [liftSection_zakHermiteSection, inner_smul_left, inner_smul_right]; ring
  simp_rw [hfn]
  rw [integral_mul_const, integral_conj_mul_zakHermite, EuclideanSpace.inner_single_left]
  simp only [PiLp.single_apply, map_one, one_mul]
  by_cases h1 : α = β <;> by_cases h2 : ε = δ <;> simp [h1, h2]

private theorem orthogonal_zakHermiteSection_eq_bot (m : ℕ) (γ : Type*) [Fintype γ] [DecidableEq γ]
    :
    (Submodule.span ℂ (Set.range fun p : (Fin m → ℕ) × γ ↦
      sectionToL2 m (zakHermiteSection m p.1 p.2)))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro f hf
  have hcoord : ∀ ε : γ, (fun v ↦ (f : (Fin (2 * m) → ℝ) → EuclideanSpace ℂ γ) v ε) =ᵐ[
      volume.restrict (unitCube (2 * m))] 0 := by
    intro ε
    let fε : (Fin (2 * m) → ℝ) → ℂ := fun v ↦ (f : (Fin (2 * m) → ℝ) → EuclideanSpace ℂ γ) v ε
    have hfε_mem : MemLp fε 2 (volume.restrict (unitCube (2 * m))) :=
      (EuclideanSpace.proj ε : EuclideanSpace ℂ γ →L[ℂ] ℂ).comp_memLp f
    have hlp : hfε_mem.toLp fε = 0 := by
      refine zakHermite_scalar_complete m (hfε_mem.toLp fε) fun α ↦ ?_
      have hmem : sectionToL2 m (zakHermiteSection m α ε) ∈
          Submodule.span ℂ (Set.range fun p : (Fin m → ℕ) × γ ↦
            sectionToL2 m (zakHermiteSection m p.1 p.2)) :=
        Submodule.subset_span ⟨(α, ε), rfl⟩
      have horth := Submodule.inner_right_of_mem_orthogonal hmem hf
      rw [L2.inner_def] at horth
      have hcongr : ∫ v in unitCube (2 * m),
            starRingEnd ℂ (zakHermite m α v) * (hfε_mem.toLp fε : (Fin (2 * m) → ℝ) → ℂ) v =
          ∫ v in unitCube (2 * m),
            ⟪(sectionToL2 m (zakHermiteSection m α ε) : (Fin (2 * m) → ℝ) → EuclideanSpace ℂ γ) v,
              (f : (Fin (2 * m) → ℝ) → EuclideanSpace ℂ γ) v⟫_ℂ := by
        refine integral_congr_ae ?_
        filter_upwards [hfε_mem.coeFn_toLp, sectionToL2_ae m (zakHermiteSection m α ε)]
          with v h1 h2
        rw [h1, h2, liftSection_zakHermiteSection, inner_smul_left,
          EuclideanSpace.inner_single_left]
        simp [fε]
      rw [hcongr, horth]
    filter_upwards [hfε_mem.coeFn_toLp, Lp.coeFn_zero ℂ 2 (volume.restrict (unitCube (2 * m)))]
      with v h1 h2
    change fε v = 0
    rw [← h1, hlp, h2, Pi.zero_apply]
  have hall : ∀ᵐ v ∂(volume.restrict (unitCube (2 * m))),
      ∀ ε : γ, (f : (Fin (2 * m) → ℝ) → EuclideanSpace ℂ γ) v ε = 0 :=
    ae_all_iff.mpr hcoord
  refine Lp.ext ?_
  filter_upwards [hall, Lp.coeFn_zero (EuclideanSpace ℂ γ) 2 (volume.restrict (unitCube (2 * m)))]
    with v hv h0
  rw [h0, Pi.zero_apply]
  ext ε; exact hv ε

/-- Complete orthonormal Zak--Hermite Hilbert basis `{Z_α ⊗ e_ε}` of `L2Cube m γ`. -/
def zakHermiteBasis (m : ℕ) (γ : Type*) [Fintype γ] [DecidableEq γ] :
    HilbertBasis ((Fin m → ℕ) × γ) ℂ (L2Cube m γ) :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_zakHermiteSection m γ)
    (orthogonal_zakHermiteSection_eq_bot m γ)

@[simp] theorem zakHermiteBasis_apply (m : ℕ) (γ : Type*) [Fintype γ] [DecidableEq γ]
    (α : Fin m → ℕ) (ε : γ) :
    zakHermiteBasis m γ (α, ε) = sectionToL2 m (zakHermiteSection m α ε) :=
  congr_fun (HilbertBasis.coe_mkOfOrthogonalEqBot (orthonormal_zakHermiteSection m γ)
    (orthogonal_zakHermiteSection_eq_bot m γ)) (α, ε)

end PaperLib.TorusDirac
