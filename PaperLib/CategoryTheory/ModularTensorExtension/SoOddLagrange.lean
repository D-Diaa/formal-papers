/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.CategoryTheory.ModularTensorExtension.SoOddExterior
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Regular Lagrange Interpolation and Generic Exterior Decomposition

This file establishes:
1. Functoriality of `soOddLiftHom` and `soOddEvHom` with respect to composition, mates, twists,
   and open Hopf operators, together with multi-operator regular Lagrange interpolation
   `soOddMultiLagrange_reg`.
2. Generic irreducibility of $S^{\otimes 1}$, the exterior decomposition
   $S^{\otimes 2} \cong \bigoplus_{j=0}^r V(\Lambda^j)$ with $\dim V(\Lambda^j) = \binom{2r+1}{j}$,
   and exact zero-angle evaluation of submodule characters.
-/

@[expose] public section

namespace CategoryTheory

open scoped Matrix Kronecker

/-! ### 1. Regular Lift/Eval Helpers and Multi-Operator Lagrange Interpolation -/

section RegularLagrange

lemma soOddLiftHom_toMatrix {r a b : ℕ} {c : ℂ} (hc : c ≠ 0)
    (f : SoOddQHom (SoOddQMod.spinorPow r (SoOddRegAt c) (soOddRegXUnit c hc) a)
      (SoOddQMod.spinorPow r (SoOddRegAt c) (soOddRegXUnit c hc) b)) :
    (soOddLiftHom hc f).toMatrix = f.toMatrix.map (SoOddRegAt c).val.toRingHom := rfl

lemma soOddEvHom_toMatrix {r a b : ℕ} {c : ℂ} (hc : c ≠ 0)
    (f : SoOddQHom (SoOddQMod.spinorPow r (SoOddRegAt c) (soOddRegXUnit c hc) a)
      (SoOddQMod.spinorPow r (SoOddRegAt c) (soOddRegXUnit c hc) b)) :
    (soOddEvHom hc f).toMatrix = f.toMatrix.map (soOddEvAt c) := rfl

lemma soOddLiftHom_injective {r a b : ℕ} {c : ℂ} (hc : c ≠ 0) :
    Function.Injective
      (soOddLiftHom (r := r) (a := a) (b := b) (c := c) hc) := by
  intro f g h
  ext y x
  exact congrArg (fun k : SoOddQHom _ _ ↦ k.toMatrix y x) h

lemma soOddLiftHom_id {r a : ℕ} {c : ℂ} (hc : c ≠ 0) :
    soOddLiftHom hc
      (SoOddQHom.id (SoOddQMod.spinorPow r (SoOddRegAt c) (soOddRegXUnit c hc) a)) =
      SoOddQHom.id (SoOddQMod.spinorPow r (RatFunc ℂ) soOddRatFuncXUnit a) := by
  ext y x
  by_cases h : y = x <;> simp [soOddLiftHom_toMatrix, h]

lemma soOddEvHom_id {r a : ℕ} {c : ℂ} (hc : c ≠ 0) :
    soOddEvHom hc
      (SoOddQHom.id (SoOddQMod.spinorPow r (SoOddRegAt c) (soOddRegXUnit c hc) a)) =
      SoOddQHom.id (SoOddQMod.spinorPow r ℂ (Units.mk0 c hc) a) := by
  ext y x
  by_cases h : y = x <;> simp [soOddEvHom_toMatrix, h]

lemma soOddLiftHom_zero {r a b : ℕ} {c : ℂ} (hc : c ≠ 0) :
    soOddLiftHom hc (SoOddQHom.zero
      (SoOddQMod.spinorPow r (SoOddRegAt c) (soOddRegXUnit c hc) a)
      (SoOddQMod.spinorPow r (SoOddRegAt c) (soOddRegXUnit c hc) b)) =
      SoOddQHom.zero (SoOddQMod.spinorPow r (RatFunc ℂ) soOddRatFuncXUnit a)
        (SoOddQMod.spinorPow r (RatFunc ℂ) soOddRatFuncXUnit b) := by
  ext y x
  simp [soOddLiftHom_toMatrix]

lemma soOddEvHom_zero {r a b : ℕ} {c : ℂ} (hc : c ≠ 0) :
    soOddEvHom hc (SoOddQHom.zero
      (SoOddQMod.spinorPow r (SoOddRegAt c) (soOddRegXUnit c hc) a)
      (SoOddQMod.spinorPow r (SoOddRegAt c) (soOddRegXUnit c hc) b)) =
      SoOddQHom.zero (SoOddQMod.spinorPow r ℂ (Units.mk0 c hc) a)
        (SoOddQMod.spinorPow r ℂ (Units.mk0 c hc) b) := by
  ext y x
  simp [soOddEvHom_toMatrix]

lemma soOddLiftHom_add {r a b : ℕ} {c : ℂ} (hc : c ≠ 0)
    (f g : SoOddQHom (SoOddQMod.spinorPow r (SoOddRegAt c) (soOddRegXUnit c hc) a)
      (SoOddQMod.spinorPow r (SoOddRegAt c) (soOddRegXUnit c hc) b)) :
    soOddLiftHom hc (SoOddQHom.add f g) =
      SoOddQHom.add (soOddLiftHom hc f) (soOddLiftHom hc g) := by
  ext y x
  simp [soOddLiftHom_toMatrix]

lemma soOddEvHom_add {r a b : ℕ} {c : ℂ} (hc : c ≠ 0)
    (f g : SoOddQHom (SoOddQMod.spinorPow r (SoOddRegAt c) (soOddRegXUnit c hc) a)
      (SoOddQMod.spinorPow r (SoOddRegAt c) (soOddRegXUnit c hc) b)) :
    soOddEvHom hc (SoOddQHom.add f g) =
      SoOddQHom.add (soOddEvHom hc f) (soOddEvHom hc g) := by
  ext y x
  simp [soOddEvHom_toMatrix]

lemma soOddLiftHom_neg {r a b : ℕ} {c : ℂ} (hc : c ≠ 0)
    (f : SoOddQHom (SoOddQMod.spinorPow r (SoOddRegAt c) (soOddRegXUnit c hc) a)
      (SoOddQMod.spinorPow r (SoOddRegAt c) (soOddRegXUnit c hc) b)) :
    soOddLiftHom hc (SoOddQHom.neg f) = SoOddQHom.neg (soOddLiftHom hc f) := by
  ext y x
  simp [soOddLiftHom_toMatrix]

lemma soOddEvHom_neg {r a b : ℕ} {c : ℂ} (hc : c ≠ 0)
    (f : SoOddQHom (SoOddQMod.spinorPow r (SoOddRegAt c) (soOddRegXUnit c hc) a)
      (SoOddQMod.spinorPow r (SoOddRegAt c) (soOddRegXUnit c hc) b)) :
    soOddEvHom hc (SoOddQHom.neg f) = SoOddQHom.neg (soOddEvHom hc f) := by
  ext y x
  simp [soOddEvHom_toMatrix]

lemma soOddLiftHom_smul {r a b : ℕ} {c : ℂ} (hc : c ≠ 0) (k : SoOddRegAt c)
    (f : SoOddQHom (SoOddQMod.spinorPow r (SoOddRegAt c) (soOddRegXUnit c hc) a)
      (SoOddQMod.spinorPow r (SoOddRegAt c) (soOddRegXUnit c hc) b)) :
    soOddLiftHom hc (SoOddQHom.smul k f) =
      SoOddQHom.smul (k : RatFunc ℂ) (soOddLiftHom hc f) := by
  ext y x
  simp [soOddLiftHom_toMatrix]

lemma soOddEvHom_smul {r a b : ℕ} {c : ℂ} (hc : c ≠ 0) (k : SoOddRegAt c)
    (f : SoOddQHom (SoOddQMod.spinorPow r (SoOddRegAt c) (soOddRegXUnit c hc) a)
      (SoOddQMod.spinorPow r (SoOddRegAt c) (soOddRegXUnit c hc) b)) :
    soOddEvHom hc (SoOddQHom.smul k f) =
      SoOddQHom.smul (soOddEvAt c k) (soOddEvHom hc f) := by
  ext y x
  simp [soOddEvHom_toMatrix]

lemma soOddLiftHom_comp {r a b d : ℕ} {c : ℂ} (hc : c ≠ 0)
    (g : SoOddQHom (SoOddQMod.spinorPow r (SoOddRegAt c) (soOddRegXUnit c hc) b)
      (SoOddQMod.spinorPow r (SoOddRegAt c) (soOddRegXUnit c hc) d))
    (f : SoOddQHom (SoOddQMod.spinorPow r (SoOddRegAt c) (soOddRegXUnit c hc) a)
      (SoOddQMod.spinorPow r (SoOddRegAt c) (soOddRegXUnit c hc) b)) :
    soOddLiftHom hc (g.comp f) = (soOddLiftHom hc g).comp (soOddLiftHom hc f) := by
  ext y x
  change (g.toMatrix * f.toMatrix).map (SoOddRegAt c).val.toRingHom y x = _
  rw [Matrix.map_mul]; rfl

lemma soOddEvHom_comp {r a b d : ℕ} {c : ℂ} (hc : c ≠ 0)
    (g : SoOddQHom (SoOddQMod.spinorPow r (SoOddRegAt c) (soOddRegXUnit c hc) b)
      (SoOddQMod.spinorPow r (SoOddRegAt c) (soOddRegXUnit c hc) d))
    (f : SoOddQHom (SoOddQMod.spinorPow r (SoOddRegAt c) (soOddRegXUnit c hc) a)
      (SoOddQMod.spinorPow r (SoOddRegAt c) (soOddRegXUnit c hc) b)) :
    soOddEvHom hc (g.comp f) = (soOddEvHom hc g).comp (soOddEvHom hc f) := by
  ext y x
  change (g.toMatrix * f.toMatrix).map (soOddEvAt c).toRingHom y x = _
  rw [Matrix.map_mul]; rfl

private lemma spinorPowOpenHopf_baseChange_unit {r b : ℕ} {R R' : Type*}
    [CommRing R] [CommRing R'] (φ : R →+* R') {s : Rˣ} {s' : R'ˣ}
    (hs : Units.map φ.toMonoidHom s = s')
    (p : SoOddQHom (SoOddQMod.spinorPow r R s b) (SoOddQMod.spinorPow r R s b))
    (p' : SoOddQHom (SoOddQMod.spinorPow r R' s' b) (SoOddQMod.spinorPow r R' s' b))
    (hp : p.toMatrix.map φ = p'.toMatrix) (a : ℕ) :
    (spinorPowOpenHopf p a).toMatrix.map φ = (spinorPowOpenHopf p' a).toMatrix := by
  subst hs
  exact spinorPowOpenHopf_baseChange φ p p' hp a

lemma soOddLiftHom_openHopf {r a b : ℕ} {c : ℂ} (hc : c ≠ 0)
    (p : SoOddQHom (SoOddQMod.spinorPow r (SoOddRegAt c) (soOddRegXUnit c hc) b)
      (SoOddQMod.spinorPow r (SoOddRegAt c) (soOddRegXUnit c hc) b)) :
    soOddLiftHom hc (spinorPowOpenHopf p a) = spinorPowOpenHopf (soOddLiftHom hc p) a := by
  apply SoOddQHom.ext
  exact spinorPowOpenHopf_baseChange_unit (SoOddRegAt c).val.toRingHom
    (soOddRegXUnit_map_subtype c hc) p (soOddLiftHom hc p) rfl a

lemma soOddEvHom_openHopf {r a b : ℕ} {c : ℂ} (hc : c ≠ 0)
    (p : SoOddQHom (SoOddQMod.spinorPow r (SoOddRegAt c) (soOddRegXUnit c hc) b)
      (SoOddQMod.spinorPow r (SoOddRegAt c) (soOddRegXUnit c hc) b)) :
    soOddEvHom hc (spinorPowOpenHopf p a) = spinorPowOpenHopf (soOddEvHom hc p) a := by
  apply SoOddQHom.ext
  exact spinorPowOpenHopf_baseChange_unit (soOddEvAt c).toRingHom
    (soOddRegXUnit_map_evAt c hc) p (soOddEvHom hc p) rfl a

private lemma spinorPowTwist_baseChange_unit {r a : ℕ} {R R' : Type*}
    [CommRing R] [CommRing R'] (φ : R →+* R') {s : Rˣ} {s' : R'ˣ}
    (hs : Units.map φ.toMonoidHom s = s') :
    (spinorPowTwist r R s a).toMatrix.map φ = (spinorPowTwist r R' s' a).toMatrix := by
  subst hs
  exact spinorPowTwist_baseChange φ r s a

lemma soOddLiftHom_twist {r a : ℕ} {c : ℂ} (hc : c ≠ 0) :
    soOddLiftHom hc (spinorPowTwist r (SoOddRegAt c) (soOddRegXUnit c hc) a) =
      spinorPowTwist r (RatFunc ℂ) soOddRatFuncXUnit a := by
  apply SoOddQHom.ext
  exact spinorPowTwist_baseChange_unit (SoOddRegAt c).val.toRingHom
    (soOddRegXUnit_map_subtype c hc)

lemma soOddEvHom_twist {r a : ℕ} {c : ℂ} (hc : c ≠ 0) :
    soOddEvHom hc (spinorPowTwist r (SoOddRegAt c) (soOddRegXUnit c hc) a) =
      spinorPowTwist r ℂ (Units.mk0 c hc) a := by
  apply SoOddQHom.ext
  exact spinorPowTwist_baseChange_unit (soOddEvAt c).toRingHom (soOddRegXUnit_map_evAt c hc)

private lemma spinorPowMate_baseChange_unit {r m n : ℕ} {R R' : Type*}
    [CommRing R] [CommRing R'] (φ : R →+* R') {s : Rˣ} {s' : R'ˣ}
    (hs : Units.map φ.toMonoidHom s = s')
    (f : SoOddQHom (SoOddQMod.spinorPow r R s m) (SoOddQMod.spinorPow r R s n))
    (f' : SoOddQHom (SoOddQMod.spinorPow r R' s' m) (SoOddQMod.spinorPow r R' s' n))
    (hf : f.toMatrix.map φ = f'.toMatrix) :
    (spinorPowMate f).toMatrix.map φ = (spinorPowMate f').toMatrix := by
  subst hs
  ext y x
  rw [Matrix.map_apply, spinorPowMate_toMatrix, spinorPowMate_toMatrix, map_mul, map_mul]
  have h1 : φ (spinorPowDualCoeff r s n x : R) =
      (spinorPowDualCoeff r (Units.map φ.toMonoidHom s) n x : R') := by
    rw [← spinorPowDualCoeff_map]; rfl
  have h2 : φ (((spinorPowDualCoeff r s m y)⁻¹ : Rˣ) : R) =
      (((spinorPowDualCoeff r (Units.map φ.toMonoidHom s) m y)⁻¹ : R'ˣ) : R') := by
    rw [← spinorPowDualCoeff_map, ← map_inv]; rfl
  have h3 := congrArg
    (fun M : Matrix _ _ R' ↦ M (spinorPowRevNot n r x) (spinorPowRevNot m r y)) hf
  rw [Matrix.map_apply] at h3
  rw [h1, h2, h3]

lemma soOddLiftHom_mate {r m n : ℕ} {c : ℂ} (hc : c ≠ 0)
    (f : SoOddQHom (SoOddQMod.spinorPow r (SoOddRegAt c) (soOddRegXUnit c hc) m)
      (SoOddQMod.spinorPow r (SoOddRegAt c) (soOddRegXUnit c hc) n)) :
    soOddLiftHom hc (spinorPowMate f) = spinorPowMate (soOddLiftHom hc f) := by
  apply SoOddQHom.ext
  exact spinorPowMate_baseChange_unit (SoOddRegAt c).val.toRingHom
    (soOddRegXUnit_map_subtype c hc) f (soOddLiftHom hc f) rfl

lemma soOddEvHom_mate {r m n : ℕ} {c : ℂ} (hc : c ≠ 0)
    (f : SoOddQHom (SoOddQMod.spinorPow r (SoOddRegAt c) (soOddRegXUnit c hc) m)
      (SoOddQMod.spinorPow r (SoOddRegAt c) (soOddRegXUnit c hc) n)) :
    soOddEvHom hc (spinorPowMate f) = spinorPowMate (soOddEvHom hc f) := by
  apply SoOddQHom.ext
  exact spinorPowMate_baseChange_unit (soOddEvAt c).toRingHom
    (soOddRegXUnit_map_evAt c hc) f (soOddEvHom hc f) rfl

lemma spinorPowMate_comp {r a b d : ℕ} {R : Type*} [CommRing R] {s : Rˣ}
    (g : SoOddQHom (SoOddQMod.spinorPow r R s b) (SoOddQMod.spinorPow r R s d))
    (f : SoOddQHom (SoOddQMod.spinorPow r R s a) (SoOddQMod.spinorPow r R s b)) :
    spinorPowMate (g.comp f) = (spinorPowMate f).comp (spinorPowMate g) := by
  ext y x
  simp only [spinorPowMate_toMatrix, SoOddQHom.comp_toMatrix, Matrix.mul_apply]
  rw [Finset.mul_sum]
  refine (Fintype.sum_equiv (spinorPowRevNot b r) _ _ fun z ↦ ?_).symm
  have hinv : (spinorPowDualCoeff r s b z : R) *
      (((spinorPowDualCoeff r s b z)⁻¹ : Rˣ) : R) = 1 := by
    simp
  calc (spinorPowDualCoeff r s b z : R) * (((spinorPowDualCoeff r s a y)⁻¹ : Rˣ) : R) *
        f.toMatrix (spinorPowRevNot b r z) (spinorPowRevNot a r y) *
        ((spinorPowDualCoeff r s d x : R) * (((spinorPowDualCoeff r s b z)⁻¹ : Rˣ) : R) *
          g.toMatrix (spinorPowRevNot d r x) (spinorPowRevNot b r z))
      = ((spinorPowDualCoeff r s b z : R) * (((spinorPowDualCoeff r s b z)⁻¹ : Rˣ) : R)) *
          ((spinorPowDualCoeff r s d x : R) * (((spinorPowDualCoeff r s a y)⁻¹ : Rˣ) : R) *
            (g.toMatrix (spinorPowRevNot d r x) (spinorPowRevNot b r z) *
              f.toMatrix (spinorPowRevNot b r z) (spinorPowRevNot a r y))) := by ring
    _ = _ := by rw [hinv, one_mul]

lemma spinorPowMate_trace {r a : ℕ} {R : Type*} [CommRing R] {s : Rˣ}
    (f : SoOddQHom (SoOddQMod.spinorPow r R s a) (SoOddQMod.spinorPow r R s a)) :
    Matrix.trace (spinorPowMate f).toMatrix = Matrix.trace f.toMatrix := by
  simp only [Matrix.trace, Matrix.diag, spinorPowMate_toMatrix]
  have hterm : ∀ x : Fin a → Fin r → Bool,
      (spinorPowDualCoeff r s a x : R) * (((spinorPowDualCoeff r s a x)⁻¹ : Rˣ) : R) *
        f.toMatrix (spinorPowRevNot a r x) (spinorPowRevNot a r x) =
      f.toMatrix (spinorPowRevNot a r x) (spinorPowRevNot a r x) := fun x ↦ by
    have hinv : (spinorPowDualCoeff r s a x : R) *
        (((spinorPowDualCoeff r s a x)⁻¹ : Rˣ) : R) = 1 := by
      simp
    rw [hinv, one_mul]
  simp_rw [hterm]
  exact Fintype.sum_equiv (spinorPowRevNot a r) _ _ fun _ ↦ rfl

lemma soOddCharEvalUnit_map {r : ℕ} {R R' : Type*} [CommRing R] [CommRing R']
    (φ : R →+* R') {s : Rˣ} {s' : R'ˣ} (hs : Units.map φ.toMonoidHom s = s')
    (μ : Fin r → ℤ) (χ : AddMonoidAlgebra ℤ (Fin r → ℤ)) :
    φ (soOddCharEvalUnit s μ χ) = soOddCharEvalUnit s' μ χ := by
  induction χ using AddMonoidAlgebra.induction_on with
  | of ν =>
    rw [AddMonoidAlgebra.of_apply, toAdd_ofAdd]
    simp only [soOddCharEvalUnit_single, Int.cast_one, one_mul]
    have hunit : Units.map φ.toMonoidHom ((s ^ 2) ^ soOddWeightDot r μ ν) =
        (s' ^ 2) ^ soOddWeightDot r μ ν := by
      rw [map_zpow, map_pow, hs]
    exact congrArg Units.val hunit
  | add f g hf hg => rw [map_add, map_add, map_add, hf, hg]
  | smul k f hf =>
    have hsm : k • f = ((k : ℤ) : AddMonoidAlgebra ℤ (Fin r → ℤ)) * f := by
      simp [zsmul_eq_mul]
    rw [hsm, map_mul, map_mul, map_mul, map_intCast, map_intCast, map_intCast, hf]

lemma soOddCharEvalUnit_reg_lift {r : ℕ} {c : ℂ} (hc : c ≠ 0) (μ : Fin r → ℤ)
    (χ : AddMonoidAlgebra ℤ (Fin r → ℤ)) :
    (soOddCharEvalUnit (soOddRegXUnit c hc) μ χ : RatFunc ℂ) =
      soOddCharEvalUnit soOddRatFuncXUnit μ χ :=
  soOddCharEvalUnit_map (SoOddRegAt c).val.toRingHom (soOddRegXUnit_map_subtype c hc) μ χ

lemma soOddCharEvalUnit_reg_ev {r : ℕ} {c : ℂ} (hc : c ≠ 0) (μ : Fin r → ℤ)
    (χ : AddMonoidAlgebra ℤ (Fin r → ℤ)) :
    soOddEvAt c (soOddCharEvalUnit (soOddRegXUnit c hc) μ χ) =
      soOddCharEvalUnit (Units.mk0 c hc) μ χ :=
  soOddCharEvalUnit_map (soOddEvAt c).toRingHom (soOddRegXUnit_map_evAt c hc) μ χ

/-- **Multi-Operator Regular Lagrange Interpolation**: if pairwise-orthogonal generic idempotents
`P i` sum to a regular ambient projector `P_tot_reg`, and a family of regular endomorphisms `Z k`
acts on each `P i` by a regular scalar `ev k i` whose evaluations at `c` separate `i₀` from every
`i ≠ i₀`, then `P i₀` admits a pole-free lift over `SoOddRegAt c`. -/
theorem soOddMultiLagrange_reg {r a : ℕ} {c : ℂ} (hc : c ≠ 0)
    {ι κ : Type*} [Fintype ι] (i₀ : ι)
    (P_tot_reg : SoOddQHom (SoOddQMod.spinorPow r (SoOddRegAt c) (soOddRegXUnit c hc) a)
      (SoOddQMod.spinorPow r (SoOddRegAt c) (soOddRegXUnit c hc) a))
    (P : ι → SoOddQHom (SoOddQMod.spinorPow r (RatFunc ℂ) soOddRatFuncXUnit a)
      (SoOddQMod.spinorPow r (RatFunc ℂ) soOddRatFuncXUnit a))
    (hsum : (soOddLiftHom hc P_tot_reg).toMatrix = ∑ i : ι, (P i).toMatrix)
    (Z : κ → SoOddQHom (SoOddQMod.spinorPow r (SoOddRegAt c) (soOddRegXUnit c hc) a)
      (SoOddQMod.spinorPow r (SoOddRegAt c) (soOddRegXUnit c hc) a))
    (ev : κ → ι → SoOddRegAt c)
    (heig : ∀ k i, (soOddLiftHom hc (Z k)).comp (P i) =
      SoOddQHom.smul (ev k i : RatFunc ℂ) (P i))
    (hsep : ∀ i, i ≠ i₀ → ∃ k : κ, soOddEvAt c (ev k i₀) ≠ soOddEvAt c (ev k i)) :
    ∃ Q_reg : SoOddQHom (SoOddQMod.spinorPow r (SoOddRegAt c) (soOddRegXUnit c hc) a)
      (SoOddQMod.spinorPow r (SoOddRegAt c) (soOddRegXUnit c hc) a),
      soOddLiftHom hc Q_reg = P i₀ := by
  classical
  let M_reg := SoOddQMod.spinorPow r (SoOddRegAt c) (soOddRegXUnit c hc) a
  have hstep : ∀ l : List ι, i₀ ∉ l →
      ∃ Q : SoOddQHom M_reg M_reg,
        ∀ j : ι, ∃ d : RatFunc ℂ,
          (soOddLiftHom hc Q).comp (P j) = SoOddQHom.smul d (P j) ∧
          (j = i₀ → d = 1) ∧ (j ∈ l → d = 0) := by
    intro l hl
    induction l with
    | nil =>
      refine ⟨SoOddQHom.id M_reg, fun j ↦ ⟨1, ?_, fun _ ↦ rfl, fun h ↦ by cases h⟩⟩
      dsimp only [M_reg]
      rw [soOddLiftHom_id]
      ext y x; simp
    | cons i t ih =>
      have hi_ne : i ≠ i₀ := fun h ↦ hl (by rw [h]; exact List.mem_cons_self ..)
      have ht : i₀ ∉ t := fun h ↦ hl (List.mem_cons_of_mem i h)
      obtain ⟨Qt, hQt⟩ := ih ht
      obtain ⟨k, hk⟩ := hsep i hi_ne
      have hdiff_ne : soOddEvAt c (ev k i₀ - ev k i) ≠ 0 := by
        rw [map_sub]; exact sub_ne_zero.mpr hk
      obtain ⟨u, hu⟩ := soOddRegAt_isUnit_of_evAt_ne_zero hdiff_ne
      let F : SoOddQHom M_reg M_reg :=
        SoOddQHom.smul ((u⁻¹ : (SoOddRegAt c)ˣ) : SoOddRegAt c)
          (SoOddQHom.add (Z k)
            (SoOddQHom.neg (SoOddQHom.smul (ev k i) (SoOddQHom.id M_reg))))
      have hF_eig : ∀ j : ι,
          (soOddLiftHom hc F).comp (P j) =
            SoOddQHom.smul ((((u⁻¹ : (SoOddRegAt c)ˣ) : SoOddRegAt c) : RatFunc ℂ) *
              ((ev k j : RatFunc ℂ) - (ev k i : RatFunc ℂ))) (P j) := fun j ↦ by
        have hliftF : soOddLiftHom hc F =
            SoOddQHom.smul ((((u⁻¹ : (SoOddRegAt c)ˣ) : SoOddRegAt c) : RatFunc ℂ))
              (SoOddQHom.add (soOddLiftHom hc (Z k))
                (SoOddQHom.neg (SoOddQHom.smul (ev k i : RatFunc ℂ)
                  (SoOddQHom.id
                    (SoOddQMod.spinorPow r (RatFunc ℂ) soOddRatFuncXUnit a))))) := by
          dsimp only [F, M_reg]
          rw [soOddLiftHom_smul, soOddLiftHom_add, soOddLiftHom_neg, soOddLiftHom_smul,
            soOddLiftHom_id]
        rw [hliftF]
        ext y x
        have hek := congrArg (fun h : SoOddQHom _ _ ↦ h.toMatrix y x) (heig k j)
        simp only [SoOddQHom.comp_toMatrix, SoOddQHom.smul_toMatrix, SoOddQHom.add_toMatrix,
          SoOddQHom.neg_toMatrix, SoOddQHom.id_toMatrix, Matrix.smul_mul, Matrix.add_mul,
          Matrix.neg_mul, Matrix.one_mul, Matrix.smul_apply, Matrix.add_apply, Matrix.neg_apply,
          smul_eq_mul] at hek ⊢
        rw [hek]
        ring
      refine ⟨Qt.comp F, fun j ↦ ?_⟩
      obtain ⟨d, hd_eq, hd0, hdt⟩ := hQt j
      let cj : RatFunc ℂ :=
        (((u⁻¹ : (SoOddRegAt c)ˣ) : SoOddRegAt c) : RatFunc ℂ) *
          ((ev k j : RatFunc ℂ) - (ev k i : RatFunc ℂ))
      refine ⟨cj * d, ?_, ?_, ?_⟩
      · rw [soOddLiftHom_comp]
        ext y x
        have h1 := congrArg (fun h : SoOddQHom _ _ ↦ h.toMatrix) (hF_eig j)
        have h2 := congrArg (fun h : SoOddQHom _ _ ↦ h.toMatrix) hd_eq
        simp only [SoOddQHom.comp_toMatrix, SoOddQHom.smul_toMatrix] at h1 h2 ⊢
        rw [Matrix.mul_assoc, h1, Matrix.mul_smul, h2, smul_smul]
      · intro hj0
        have hmul : (((u⁻¹ : (SoOddRegAt c)ˣ) : SoOddRegAt c) : RatFunc ℂ) *
            ((ev k i₀ : RatFunc ℂ) - (ev k i : RatFunc ℂ)) = 1 := by
          have hsub : ((ev k i₀ : RatFunc ℂ) - (ev k i : RatFunc ℂ)) =
              ((u : SoOddRegAt c) : RatFunc ℂ) := by
            rw [hu]; rfl
          rw [hsub]
          exact congrArg Subtype.val u.inv_mul
        have hcj : cj = 1 := by
          dsimp only [cj]
          rw [hj0]
          exact hmul
        rw [hcj, hd0 hj0, mul_one]
      · intro hj
        rcases List.mem_cons.mp hj with rfl | hjt
        · simp [cj]
        · rw [hdt hjt, mul_zero]
  let l : List ι := (Finset.univ.erase i₀).toList
  have hl : i₀ ∉ l := by
    simp [l]
  obtain ⟨Ql, hQl⟩ := hstep l hl
  refine ⟨Ql.comp P_tot_reg, ?_⟩
  rw [soOddLiftHom_comp]
  ext y x
  simp only [SoOddQHom.comp_toMatrix, hsum, Matrix.mul_sum, Matrix.sum_apply]
  rw [Finset.sum_eq_single i₀]
  · obtain ⟨d, hd_eq, hd0, _⟩ := hQl i₀
    have h1 := congrArg (fun h : SoOddQHom _ _ ↦ h.toMatrix y x) hd_eq
    simpa [SoOddQHom.comp_toMatrix, SoOddQHom.smul_toMatrix, hd0 rfl] using h1
  · intro j _ hj
    obtain ⟨d, hd_eq, _, hdt⟩ := hQl j
    have hmem : j ∈ l := by
      simp [l, hj]
    have h1 := congrArg (fun h : SoOddQHom _ _ ↦ h.toMatrix y x) hd_eq
    simpa [SoOddQHom.comp_toMatrix, SoOddQHom.smul_toMatrix, hdt hmem] using h1
  · intro h; exact (h (Finset.mem_univ _)).elim

end RegularLagrange

/-! ### 2. Generic $S^{\otimes 1}$ Irreducibility and $S^{\otimes 2}$ Exterior Decomposition -/

section ExteriorDecomp

/-- Evaluating the formal character of any $U_q(\mathfrak{so}_{2r+1})$-submodule at $\theta = 0$
yields its vector-space dimension. -/
theorem soOddCharEval_zero_submodChar {r : ℕ} {K : Type*} [Field K] {s : Kˣ}
    {ι : Type} [Fintype ι] [DecidableEq ι] {M : SoOddQMod r K s ι}
    {U : Submodule K (ι → K)} (hU : IsSoOddSubmod M U) :
    soOddCharEval r 0 (soOddSubmodChar M U) = (Module.finrank K U : ℂ) := by
  classical
  have hchar : soOddSubmodChar M U =
      ∑ ν ∈ Finset.univ.image M.wt,
        AddMonoidAlgebra.single ν (Module.finrank K (soOddWeightSubspace M U ν) : ℤ) := by
    ext ν
    rw [coeff_soOddSubmodChar, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    by_cases hν : ν ∈ Finset.univ.image M.wt
    · rw [Finset.sum_eq_single ν]
      · simp
      · intro w _ hw; simp [hw]
      · intro h; exact (h hν).elim
    · rw [Finset.sum_eq_zero]
      · symm
        have hbot : soOddWeightSubspace M U ν = ⊥ := by
          rw [Submodule.eq_bot_iff]
          intro v hv; ext x; apply hv.2 x
          intro hwx; exact hν (Finset.mem_image.mpr ⟨x, Finset.mem_univ x, hwx⟩)
        rw [hbot, finrank_bot, Nat.cast_zero]
      · intro w hw
        have hne : w ≠ ν := fun h ↦ hν (h ▸ hw)
        simp [hne]
  rw [hchar, map_sum]
  have hsingle : ∀ ν : Fin r → ℤ, ∀ n : ℕ,
      soOddCharEval r 0 (AddMonoidAlgebra.single ν (n : ℤ)) = (n : ℂ) := fun ν n ↦ by
    change AddMonoidAlgebra.lift ℤ ℂ (Fin r → ℤ) _
      (AddMonoidAlgebra.single ν (n : ℤ)) = (n : ℂ)
    simp
  simp_rw [hsingle]
  let e : U ≃ₗ[K] (∀ ν : Finset.univ.image M.wt, soOddWeightSubspace M U ν.1) :=
    { toFun := fun u ν ↦ ⟨soOddWeightProj M ν.1 u.1, hU.1 u.1 u.2 ν.1,
        fun x hx ↦ by rw [soOddWeightProj_apply]; simp [hx]⟩
      map_add' := fun u₁ u₂ ↦ by
        ext ν x
        simp only [soOddWeightProj_apply, Submodule.coe_add, Pi.add_apply]
        split_ifs <;> simp
      map_smul' := fun c u ↦ by ext ν x; simp [soOddWeightProj_apply]
      invFun := fun f ↦ ⟨∑ ν : Finset.univ.image M.wt, (f ν).1,
        Submodule.sum_mem _ fun ν _ ↦ (f ν).2.1⟩
      left_inv := fun u ↦ by
        ext x
        simp only [Finset.sum_apply, soOddWeightProj_apply]
        have hmem : M.wt x ∈ Finset.univ.image M.wt :=
          Finset.mem_image_of_mem M.wt (Finset.mem_univ x)
        rw [Finset.sum_eq_single (⟨M.wt x, hmem⟩ : Finset.univ.image M.wt)]
        · simp
        · intro ν _ hν
          have hne : M.wt x ≠ ν.1 := fun h ↦ hν (Subtype.ext h.symm)
          simp [hne]
        · intro h; exact (h (Finset.mem_univ _)).elim
      right_inv := fun f ↦ by
        ext ν x
        simp only [soOddWeightProj_apply, Finset.sum_apply]
        by_cases hx : M.wt x = ν.1
        · simp only [hx, ↓reduceIte]
          rw [Finset.sum_eq_single ν]
          · intro μ _ hμ
            have hne : M.wt x ≠ μ.1 := by
              rw [hx]; exact fun h ↦ hμ (Subtype.ext h.symm)
            exact (f μ).2.2 x hne
          · intro h; exact (h (Finset.mem_univ _)).elim
        · simp only [hx, ↓reduceIte]
          exact ((f ν).2.2 x hx).symm }
  have hfr : Module.finrank K U =
      ∑ ν ∈ Finset.univ.image M.wt, Module.finrank K (soOddWeightSubspace M U ν) := by
    rw [LinearEquiv.finrank_eq e, Module.finrank_pi_fintype]
    exact Finset.sum_attach (Finset.univ.image M.wt)
      (fun ν ↦ Module.finrank K (soOddWeightSubspace M U ν))
  rw [hfr, Nat.cast_sum]

lemma soOddExtWt_injective (r : ℕ) : Function.Injective (soOddExtWt r) := by
  intro j₁ j₂ h
  by_contra hne
  rcases lt_or_gt_of_ne (fun he ↦ hne (Fin.ext he)) with hlt | hgt
  · have ha := congrFun h ⟨j₁.1, by omega⟩
    simp [soOddExtWt_apply, hlt] at ha
  · have ha := congrFun h ⟨j₂.1, by omega⟩
    simp [soOddExtWt_apply, hgt] at ha

private lemma spinorWt_injective (r : ℕ) : Function.Injective (spinorWt r) := by
  intro b₁ b₂ h
  ext a
  have ha := congrFun h a
  simp only [spinorWt_apply] at ha
  cases hb1 : b₁ a <;> cases hb2 : b₂ a <;> simp_all

/-- Generic irreducibility of $S^{\otimes 1}_X$: `⊤` is an irreducible submodule of highest weight
`(1, ..., 1)`. -/
theorem generic_spinor_one_irred {r : ℕ} :
    IsSoOddIrredSubmod (SoOddQMod.spinorPow r (RatFunc ℂ) soOddRatFuncXUnit 1) ⊤ ∧
      ∃ v₁ : (Fin 1 → Fin r → Bool) → RatFunc ℂ,
        v₁ ≠ 0 ∧ IsSoOddHW (SoOddQMod.spinorPow r (RatFunc ℂ) soOddRatFuncXUnit 1)
          (fun _ ↦ 1) v₁ := by
  let M_1 := SoOddQMod.spinorPow r (RatFunc ℂ) soOddRatFuncXUnit 1
  let bTop : Fin 1 → Fin r → Bool := fun _ _ ↦ true
  let v₁ : (Fin 1 → Fin r → Bool) → RatFunc ℂ := Pi.single bTop 1
  have hv₁_ne : v₁ ≠ 0 := by
    intro h0
    have := congrFun h0 bTop
    simp [v₁] at this
  have hM1_eOp : ∀ (i : Fin r) (y x : Fin 1 → Fin r → Bool),
      M_1.eOp i y x = spinorE r (RatFunc ℂ) i (y 0) (x 0) := fun i y x ↦ by
    have h := SoOddQMod.spinorPow_succ_eOp r (RatFunc ℂ) soOddRatFuncXUnit 0 i y x
    have h0 : (SoOddQMod.spinorPow r (RatFunc ℂ) soOddRatFuncXUnit 0).eOp i = 0 :=
      SoOddQMod.spinorPow_zero_eOp r (RatFunc ℂ) soOddRatFuncXUnit i
    have heq : (fun j : Fin 0 ↦ y j.castSucc) = (fun j : Fin 0 ↦ x j.castSucc) :=
      Subsingleton.elim _ _
    simpa [M_1, h0, heq] using h
  have hv₁_hw : IsSoOddHW M_1 (fun _ ↦ 1) v₁ := by
    refine ⟨fun x hx ↦ ?_, fun i ↦ ?_⟩
    · have hxb : x = bTop := by
        by_contra hne
        exact hx (by simp [v₁, hne])
      subst hxb
      ext a
      simp [M_1, SoOddQMod.spinorPow_wt, bTop, spinorWt_apply]
    · ext y
      rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single bTop]
      · rw [hM1_eOp]
        by_cases hi : i.1 + 1 < r
        · simp [spinorE_apply_lt, hi, bTop]
        · simp [spinorE_apply_last, hi, bTop]
      · intro x _ hx; simp [v₁, hx]
      · intro h; exact (h (Finset.mem_univ _)).elim
  have huniq_hw : ∀ (w : Fin r → ℤ) (u : (Fin 1 → Fin r → Bool) → RatFunc ℂ),
      u ≠ 0 → IsSoOddHW M_1 w u → ∃ c : RatFunc ℂ, c ≠ 0 ∧ u = c • v₁ := by
    intro w u hu0 hu
    obtain ⟨x₀, hx₀⟩ : ∃ x₀, u x₀ ≠ 0 := by
      by_contra h; push Not at h; exact hu0 (funext h)
    have hx₀_top : x₀ = bTop := by
      by_contra hne
      have hex_f : ∃ a : Fin r, x₀ 0 a = false := by
        by_contra hall; push Not at hall
        apply hne; ext j a
        rw [Subsingleton.elim j 0]
        cases h : x₀ 0 a
        · exact (hall a h).elim
        · rfl
      let S : Finset (Fin r) := Finset.univ.filter (fun a : Fin r ↦ x₀ 0 a = false)
      have hS : S.Nonempty := by
        obtain ⟨a, ha⟩ := hex_f
        exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩⟩
      let i : Fin r := S.max' hS
      have hi_f : x₀ 0 i = false := (Finset.mem_filter.mp (Finset.max'_mem S hS)).2
      have hu_single : ∀ x, x ≠ x₀ → u x = 0 := fun x hx ↦ by
        by_contra hux
        have hwt : M_1.wt x = M_1.wt x₀ := (hu.1 x hux).trans (hu.1 x₀ hx₀).symm
        simp only [M_1, SoOddQMod.spinorPow_wt, Fin.sum_univ_one] at hwt
        have hb : x 0 = x₀ 0 := spinorWt_injective r hwt
        exact hx (funext fun j ↦ by rw [Subsingleton.elim j 0]; exact hb)
      by_cases hi_lt : i.1 + 1 < r
      · have hi_next : x₀ 0 ⟨i.1 + 1, hi_lt⟩ = true := by
          cases hnext : x₀ 0 ⟨i.1 + 1, hi_lt⟩
          · exfalso
            have hle : (⟨i.1 + 1, hi_lt⟩ : Fin r) ≤ i :=
              Finset.le_max' S _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnext⟩)
            have : i.1 + 1 ≤ i.1 := hle
            omega
          · rfl
        let y : Fin 1 → Fin r → Bool := fun _ ↦ spinorSwap r i hi_lt (x₀ 0)
        have h0 := congrFun (hu.2 i) y
        rw [Pi.zero_apply, Matrix.mulVec, dotProduct, Finset.sum_eq_single x₀] at h0
        · rw [hM1_eOp, spinorE_apply_lt r _ i hi_lt] at h0
          simp only [hi_f, hi_next, y, and_self, ↓reduceIte, one_mul] at h0
          exact hx₀ h0
        · intro x _ hx; simp [hu_single x hx]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · let y : Fin 1 → Fin r → Bool := fun _ ↦ spinorFlip r i (x₀ 0)
        have h0 := congrFun (hu.2 i) y
        rw [Pi.zero_apply, Matrix.mulVec, dotProduct, Finset.sum_eq_single x₀] at h0
        · rw [hM1_eOp, spinorE_apply_last r _ i hi_lt] at h0
          simp only [hi_f, y, and_self, ↓reduceIte, one_mul] at h0
          exact hx₀ h0
        · intro x _ hx; simp [hu_single x hx]
        · intro h; exact (h (Finset.mem_univ _)).elim
    subst hx₀_top
    refine ⟨u bTop, hx₀, ?_⟩
    ext x
    by_cases hx : x = bTop
    · subst hx; simp [v₁]
    · simp only [Pi.smul_apply, smul_eq_mul, v₁, Pi.single_eq_of_ne hx, mul_zero]
      by_contra hux
      have hwt : M_1.wt x = M_1.wt bTop := (hu.1 x hux).trans (hu.1 bTop hx₀).symm
      simp only [M_1, SoOddQMod.spinorPow_wt, Fin.sum_univ_one] at hwt
      have hb : x 0 = bTop 0 := spinorWt_injective r hwt
      exact hx (funext fun j ↦ by rw [Subsingleton.elim j 0]; exact hb)
  have htop_sub : IsSoOddSubmod M_1 ⊤ := ⟨fun _ _ _ ↦ trivial, fun _ _ _ ↦ trivial,
    fun _ _ _ ↦ trivial⟩
  obtain ⟨m, U, hU_irr, hU_sup, _, hU_ind⟩ := generic_exists_irred_decomp r 1 ⊤ htop_sub
  have hm_pos : 0 < m := by
    by_contra hm0
    have hm' : m = 0 := by omega
    subst hm'
    have hbot :
        (⊤ : Submodule (RatFunc ℂ) ((Fin 1 → Fin r → Bool) → RatFunc ℂ)) = ⊥ := by
      rw [← hU_sup]; simp
    have :
        v₁ ∈ (⊥ : Submodule (RatFunc ℂ) ((Fin 1 → Fin r → Bool) → RatFunc ℂ)) := by
      rw [← hbot]; trivial
    exact hv₁_ne this
  have hm_le : m ≤ 1 := by
    by_contra hgt
    let j0 : Fin m := ⟨0, by omega⟩
    let j1 : Fin m := ⟨1, by omega⟩
    have hj_ne : j0 ≠ j1 := by intro h; have := congrArg Fin.val h; simp [j0, j1] at this
    obtain ⟨w0, u0, hu0U, hu0_ne, hu0_hw⟩ :=
      exists_soOddHW_of_ne_bot (hU_irr j0).1 (hU_irr j0).2.1
    obtain ⟨w1, u1, hu1U, hu1_ne, hu1_hw⟩ :=
      exists_soOddHW_of_ne_bot (hU_irr j1).1 (hU_irr j1).2.1
    obtain ⟨c0, hc0, rfl⟩ := huniq_hw w0 u0 hu0_ne hu0_hw
    obtain ⟨c1, hc1, rfl⟩ := huniq_hw w1 u1 hu1_ne hu1_hw
    have hv1_0 : v₁ ∈ U j0 := by
      have := (U j0).smul_mem c0⁻¹ hu0U
      rwa [smul_smul, inv_mul_cancel₀ hc0, one_smul] at this
    have hv1_1 : v₁ ∈ U j1 := by
      have := (U j1).smul_mem c1⁻¹ hu1U
      rwa [smul_smul, inv_mul_cancel₀ hc1, one_smul] at this
    have hdisj : Disjoint (U j0) (U j1) := hU_ind.pairwiseDisjoint hj_ne
    have hbot :
        v₁ ∈ (⊥ : Submodule (RatFunc ℂ) ((Fin 1 → Fin r → Bool) → RatFunc ℂ)) :=
      hdisj.le_bot ⟨hv1_0, hv1_1⟩
    exact hv₁_ne hbot
  have hm1 : m = 1 := by omega
  subst hm1
  have htop_eq : U 0 = ⊤ := by
    rw [← hU_sup]
    apply le_antisymm (le_iSup U 0)
    exact iSup_le fun j ↦ by rw [Subsingleton.elim j 0]
  exact ⟨htop_eq ▸ hU_irr 0, v₁, hv₁_ne, hv₁_hw⟩

private def extBitEquiv (r : ℕ) :
    Fin (r + 1) ≃ {b : Fin r → Bool // IsSoOddDom r ((fun _ ↦ 1) + spinorWt r b)} where
  toFun j :=
    ⟨fun a ↦ decide (a.1 < j.1), by
      have hval : ((fun _ ↦ 1) + spinorWt r (fun a : Fin r ↦ decide (a.1 < j.1))) =
          soOddExtWt r j := by
        ext a
        simp only [Pi.add_apply, spinorWt_apply, soOddExtWt_apply]
        by_cases h : a.1 < j.1 <;> simp [h]
      rw [hval]
      refine ⟨fun a b ↦ ?_, fun a ↦ ?_, fun a b hab ↦ ?_⟩
      · simp only [soOddExtWt_apply]; split_ifs <;> simp
      · simp only [soOddExtWt_apply]; split_ifs <;> omega
      · simp only [soOddExtWt_apply]; split_ifs with h1 h2 <;> omega⟩
  invFun b :=
    ⟨(Finset.univ.filter fun a : Fin r ↦ b.1 a = true).card, by
      have hle : (Finset.univ.filter fun a : Fin r ↦ b.1 a = true).card ≤ r := by
        simpa [Finset.card_fin] using
          Finset.card_le_univ (Finset.univ.filter fun a : Fin r ↦ b.1 a = true)
      omega⟩
  left_inv j := by
    ext
    have hcard : (Finset.univ.filter fun a : Fin r ↦ decide (a.1 < j.1) = true).card = j.1 := by
      have hbij : (Finset.univ.filter fun a : Fin r ↦ decide (a.1 < j.1) = true).card =
          (Finset.range j.1).card := by
        refine Finset.card_bij (fun a _ ↦ a.1) (fun a ha ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext h) ?_
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at ha
          exact Finset.mem_range.mpr ha
        · intro n hn
          rw [Finset.mem_range] at hn
          refine ⟨⟨n, by omega⟩, ?_, rfl⟩
          simp [hn]
      rw [hbij, Finset.card_range]
    exact hcard
  right_inv b := by
    apply Subtype.ext
    ext a
    set S : Finset (Fin r) := Finset.univ.filter fun c : Fin r ↦ b.1 c = true
    have hdown : ∀ c₁ c₂ : Fin r, c₁ ≤ c₂ → b.1 c₂ = true → b.1 c₁ = true :=
        fun c₁ c₂ hle hc2 ↦ by
      have hanti := b.2.2.2 c₁ c₂ hle
      simp only [Pi.add_apply, spinorWt_apply, hc2, ↓reduceIte] at hanti
      cases h1 : b.1 c₁
      · simp [h1] at hanti
      · rfl
    have hiff : b.1 a = true ↔ a.1 < S.card := by
      constructor
      · intro ha
        have hsub : (Finset.univ.filter fun c : Fin r ↦ c ≤ a) ⊆ S := by
          intro c hc
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ c, hdown c a hc ha⟩
        have hcard_le : (Finset.univ.filter fun c : Fin r ↦ c ≤ a).card = a.1 + 1 := by
          have hbij : (Finset.univ.filter fun c : Fin r ↦ c ≤ a).card =
              (Finset.range (a.1 + 1)).card := by
            refine Finset.card_bij (fun c _ ↦ c.1) (fun c hc ↦ ?_)
              (fun _ _ _ _ h ↦ Fin.ext h) ?_
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
              exact Finset.mem_range.mpr (Nat.lt_succ_of_le hc)
            · intro n hn
              rw [Finset.mem_range] at hn
              refine ⟨⟨n, by omega⟩, ?_, rfl⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              exact Nat.le_of_lt_succ hn
          rw [hbij, Finset.card_range]
        have hle := Finset.card_le_card hsub
        omega
      · intro hlt
        by_contra hfalse
        have hba : b.1 a = false := Bool.eq_false_iff.mpr hfalse
        have hsub : S ⊆ Finset.univ.filter fun c : Fin r ↦ c < a := by
          intro c hc
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
          by_contra hge
          have hle : a ≤ c := not_lt.mp hge
          have := hdown a c hle hc
          simp [hba] at this
        have hcard_lt : (Finset.univ.filter fun c : Fin r ↦ c < a).card = a.1 := by
          have hbij : (Finset.univ.filter fun c : Fin r ↦ c < a).card =
              (Finset.range a.1).card := by
            refine Finset.card_bij (fun c _ ↦ c.1) (fun c hc ↦ ?_)
              (fun _ _ _ _ h ↦ Fin.ext h) ?_
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
              exact Finset.mem_range.mpr hc
            · intro n hn
              rw [Finset.mem_range] at hn
              refine ⟨⟨n, by omega⟩, ?_, rfl⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hn
          rw [hbij, Finset.card_range]
        have hle := Finset.card_le_card hsub
        omega
    cases hba : b.1 a
    · simp only [decide_eq_false_iff_not]
      intro hlt; exact Bool.false_ne_true (hba ▸ hiff.mpr hlt)
    · simp only [decide_eq_true_eq]
      exact hiff.mp hba

/-- **Generic Exterior Decomposition of $S^{\otimes 2}$**: for $r \ge 1$, $S^{\otimes 2}_X$
decomposes into pairwise orthogonal generic irreducibles $W_{\mathrm{ext}}(j)$ ($0 \le j \le r$)
of highest weights `soOddExtWt r j`, Weyl characters, dimensions $\binom{2r+1}{j}$, and canonical
orthogonal idempotent projectors summing to $\mathrm{id}$. -/
theorem generic_spinor_two_ext_decomp {r : ℕ} (hr : 1 ≤ r) :
    ∃ (W : Fin (r + 1) → Submodule (RatFunc ℂ) ((Fin 2 → Fin r → Bool) → RatFunc ℂ))
      (P : Fin (r + 1) → SoOddQHom (SoOddQMod.spinorPow r (RatFunc ℂ) soOddRatFuncXUnit 2)
        (SoOddQMod.spinorPow r (RatFunc ℂ) soOddRatFuncXUnit 2)),
      (∀ j,
        IsSoOddIrredSubmod (SoOddQMod.spinorPow r (RatFunc ℂ) soOddRatFuncXUnit 2) (W j)) ∧
      (∀ j, ∃ u ∈ W j, u ≠ 0 ∧
        IsSoOddHW (SoOddQMod.spinorPow r (RatFunc ℂ) soOddRatFuncXUnit 2) (soOddExtWt r j) u) ∧
      (∀ j, soOddSubmodChar (SoOddQMod.spinorPow r (RatFunc ℂ) soOddRatFuncXUnit 2) (W j) *
        soOddWeylDen r = soOddWeylNum r (soOddExtWt r j + soOddTwoRho r)) ∧
      (∀ j, Module.finrank (RatFunc ℂ) (W j) = Nat.choose (2 * r + 1) j.1) ∧
      (∀ j, Matrix.trace (P j).toMatrix = (Nat.choose (2 * r + 1) j.1 : RatFunc ℂ)) ∧
      (∀ j, (P j).comp (P j) = P j) ∧
      (∀ j u, (P j).toMatrix *ᵥ u ∈ W j) ∧
      (∀ j, ∀ u ∈ W j, (P j).toMatrix *ᵥ u = u) ∧
      (∀ j₁ j₂, j₁ ≠ j₂ → (P j₁).comp (P j₂) = SoOddQHom.zero _ _) ∧
      (∑ j : Fin (r + 1), (P j).toMatrix = 1) := by
  let M_2 := SoOddQMod.spinorPow r (RatFunc ℂ) soOddRatFuncXUnit 2
  obtain ⟨hS1_irr, v₁, hv₁_ne, hv₁_hw⟩ := generic_spinor_one_irred (r := r)
  obtain ⟨W₀, P₀, hW₀_irr, hW₀_hw, _, hP₀_idem, hP₀_mem, hP₀_id, hP₀_orth,
    hP₀_sum⟩ := generic_spinor_pieri hr ⊤ hS1_irr (fun _ ↦ 1) v₁ trivial hv₁_ne hv₁_hw
  let e := extBitEquiv r
  let W : Fin (r + 1) → Submodule (RatFunc ℂ) ((Fin 2 → Fin r → Bool) → RatFunc ℂ) :=
    fun j ↦ W₀ (e j)
  let P : Fin (r + 1) → SoOddQHom M_2 M_2 := fun j ↦ P₀ (e j)
  have hewt : ∀ j : Fin (r + 1),
      (fun _ ↦ 1) + spinorWt r (e j).1 = soOddExtWt r j := fun j ↦ by
    ext a
    simp only [e, extBitEquiv, Equiv.coe_fn_mk, Pi.add_apply, spinorWt_apply, soOddExtWt_apply]
    by_cases h : a.1 < j.1 <;> simp [h]
  have hW_hw : ∀ j, ∃ u ∈ W j, u ≠ 0 ∧ IsSoOddHW M_2 (soOddExtWt r j) u := fun j ↦ by
    obtain ⟨u, huW, hu0, hu_hw⟩ := hW₀_hw (e j)
    exact ⟨u, huW, hu0, hewt j ▸ hu_hw⟩
  have hW_char : ∀ j, soOddSubmodChar M_2 (W j) * soOddWeylDen r =
      soOddWeylNum r (soOddExtWt r j + soOddTwoRho r) := fun j ↦ by
    obtain ⟨u, huW, hu0, hu_hw⟩ := hW_hw j
    exact (generic_irred_weyl_char hr (W j) (hW₀_irr (e j)) (soOddExtWt r j) u huW hu0 hu_hw).2
  have hW_fin : ∀ j,
      Module.finrank (RatFunc ℂ) (W j) = Nat.choose (2 * r + 1) j.1 := fun j ↦ by
    have h1 := soOddCharEval_zero_submodChar (hW₀_irr (e j)).1
    have h2 := soOddExt_zero_eval r hW_char j
    have hC : (Module.finrank (RatFunc ℂ) (W j) : ℂ) = (Nat.choose (2 * r + 1) j.1 : ℂ) :=
      h1.symm.trans h2
    exact Nat.cast_injective hC
  have hP_tr : ∀ j, Matrix.trace (P j).toMatrix = (Nat.choose (2 * r + 1) j.1 : RatFunc ℂ) := by
    intro j
    have hwt := soOddProj_weighted_trace (P j) (hP₀_idem (e j)) (hP₀_mem (e j))
      (hP₀_id (e j)) 0
    have hL : Matrix.trace (P j).toMatrix =
        ∑ u : Fin 2 → Fin r → Bool,
          (((soOddRatFuncXUnit ^ 2) ^ soOddWeightDot r 0 (M_2.wt u) : (RatFunc ℂ)ˣ) :
              RatFunc ℂ) * (P j).toMatrix u u := by
      simp only [Matrix.trace, Matrix.diag]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      have hdot : soOddWeightDot r 0 (M_2.wt u) = 0 := by simp [soOddWeightDot_apply]
      simp [hdot]
    rw [hL, hwt, ← hW_fin j]
    have hzero_eval : ∀ (χ : AddMonoidAlgebra ℤ (Fin r → ℤ)),
        soOddCharEvalUnit soOddRatFuncXUnit 0 χ =
          algebraMap ℂ (RatFunc ℂ) (soOddCharEval r 0 χ) := fun χ ↦ by
      induction χ using AddMonoidAlgebra.induction_on with
      | of ν =>
        rw [AddMonoidAlgebra.of_apply, toAdd_ofAdd]
        simp only [soOddCharEvalUnit_single, Int.cast_one, one_mul]
        have hdot : soOddWeightDot r 0 ν = 0 := by simp [soOddWeightDot_apply]
        have hR : soOddCharEval r 0 (AddMonoidAlgebra.single ν (1 : ℤ)) = 1 := by
          change AddMonoidAlgebra.lift ℤ ℂ (Fin r → ℤ) _
            (AddMonoidAlgebra.single ν (1 : ℤ)) = 1
          simp
        simp [hdot, hR]
      | add f g hf hg => rw [map_add, map_add, map_add, hf, hg]
      | smul k f hf =>
        have hsm : k • f = ((k : ℤ) : AddMonoidAlgebra ℤ (Fin r → ℤ)) * f := by
          simp [zsmul_eq_mul]
        rw [hsm, map_mul, map_mul, map_mul, map_intCast, map_intCast, map_intCast, hf]
    rw [hzero_eval, soOddCharEval_zero_submodChar (hW₀_irr (e j)).1, map_natCast]
  have hP_sum : ∑ j : Fin (r + 1), (P j).toMatrix = 1 := by
    have htop_mem : ∀ u : (Fin 2 → Fin r → Bool) → RatFunc ℂ,
        u ∈ tensorSpinorSubmod
          (⊤ : Submodule (RatFunc ℂ) ((Fin 1 → Fin r → Bool) → RatFunc ℂ)) :=
      fun _ _ ↦ trivial
    have hsum0 : ∑ b, (P₀ b).toMatrix = 1 := by
      ext y x
      have h1 := congrFun (hP₀_sum (Pi.single x 1) (htop_mem _)) y
      simpa [Matrix.mulVec_single, Matrix.one_apply, Pi.single_apply, eq_comm] using h1
    rw [← hsum0]
    exact Fintype.sum_equiv e _ _ fun j ↦ rfl
  exact ⟨W, P, fun j ↦ hW₀_irr (e j), hW_hw, hW_char, hW_fin, hP_tr,
    fun j ↦ hP₀_idem (e j), fun j ↦ hP₀_mem (e j), fun j ↦ hP₀_id (e j),
    fun j₁ j₂ hne ↦ hP₀_orth (e j₁) (e j₂) (fun h ↦ hne (e.injective h)), hP_sum⟩

end ExteriorDecomp

end CategoryTheory
