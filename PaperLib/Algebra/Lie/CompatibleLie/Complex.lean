module

public import PaperLib.Algebra.Lie.CompatibleLie.Basic
public import PaperLib.Algebra.Lie.CompatibleLie.Cohomology
public import PaperLib.Algebra.Lie.CompatibleLie.Representation
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import TauCeti.Algebra.Lie.Cohomology.ChevalleyEilenberg

import Mathlib.Tactic.Abel

/-!
# General Cochain Complex of Compatible Lie Algebras

This module constructs the full cochain complex `𝒞•(L, M)` for a compatible Lie algebra `L` over
`R` with coefficients in an arbitrary compatible representation `CompatibleLieModule R L M`, proves
the Chevalley--Eilenberg differential anticommutativity `d₁ ∘ d₂ + d₂ ∘ d₁ = 0`, and defines the
cochain complex `compatibleCochainComplex` and cohomology `compatibleCohomology`.

## Main declarations

* `CompatibleLie.CompatibleLieModule.ceDiff₁`, `CompatibleLie.CompatibleLieModule.ceDiff₂`,
  `CompatibleLie.CompatibleLieModule.ceDiffSum`,
  `CompatibleLie.CompatibleLieModule.ceDiffSum_eq_ceDiff₁_add_ceDiff₂`,
  `CompatibleLie.CompatibleLieModule.ceDiff₁_ceDiff₂_add_ceDiff₂_ceDiff₁`: Chevalley--Eilenberg
  differentials on `L [⋀^Fin n]→ₗ[R] M` and their anticommutativity `d₁ ∘ d₂ + d₂ ∘ d₁ = 0`.
* `CompatibleLie.compatibleZeroCochain`, `CompatibleLie.compatibleZeroAltCochain`,
  `CompatibleLie.compatibleZeroCochainEquiv`, `CompatibleLie.compatibleDiffZero`,
  `CompatibleLie.compatibleDiffSucc`, `CompatibleLie.compatibleCochainComplex`,
  `CompatibleLie.compatibleCohomology`: the general compatible Lie algebra cochain complex
  `𝒞•(L, M)` in `ModuleCat R` and its cohomology.
-/

public section

universe u v w

namespace CompatibleLie

open scoped CompatibleLie

section CochainComplex

open TauCeti.LieModule.Cohomology

variable {R : Type u} {L : Type v} {M : Type w} [CommRing R]
  [AddCommGroup L] [Module R L] [CompatibleLieRing L] [CompatibleLieAlgebra R L]
  [AddCommGroup M] [Module R M]

namespace CompatibleLieModule

variable (ρ : CompatibleLieModule R L M)

/-- Transport alternating `n`-forms along module linear maps `eL : L₂ →ₗ[R] L₁` and
`eM : M₁ →ₗ[R] M₂`. -/
@[expose]
def transportAlt {L₁ M₁ L₂ M₂ : Type*} [AddCommGroup L₁] [Module R L₁]
    [AddCommGroup M₁] [Module R M₁] [AddCommGroup L₂] [Module R L₂]
    [AddCommGroup M₂] [Module R M₂] (eL : L₂ →ₗ[R] L₁) (eM : M₁ →ₗ[R] M₂) (n : ℕ) :
    (L₁ [⋀^Fin n]→ₗ[R] M₁) →ₗ[R] (L₂ [⋀^Fin n]→ₗ[R] M₂) where
  toFun ω := eM.compAlternatingMap (ω.compLinearMap eL)
  map_add' _ _ := by ext v; simp
  map_smul' _ _ := by ext v; simp

@[simp]
theorem transportAlt_apply {L₁ M₁ L₂ M₂ : Type*} [AddCommGroup L₁] [Module R L₁]
    [AddCommGroup M₁] [Module R M₁] [AddCommGroup L₂] [Module R L₂]
    [AddCommGroup M₂] [Module R M₂] (eL : L₂ →ₗ[R] L₁) (eM : M₁ →ₗ[R] M₂) (n : ℕ)
    (ω : L₁ [⋀^Fin n]→ₗ[R] M₁) (v : Fin n → L₂) :
    transportAlt eL eM n ω v = eM (ω (fun i ↦ eL (v i))) := rfl

/-- Chevalley--Eilenberg differential for `FirstLie L` with coefficients in `FirstMod ρ`,
transported to `L [⋀^Fin n]→ₗ[R] M`. -/
@[expose]
def ceDiff₁ (n : ℕ) : (L [⋀^Fin n]→ₗ[R] M) →ₗ[R] (L [⋀^Fin (n + 1)]→ₗ[R] M) :=
  (transportAlt (CompatibleLieAlgebra.FirstLie.linearEquiv.symm :
      L ≃ₗ[R] CompatibleLieAlgebra.FirstLie L).toLinearMap
    (FirstMod.linearEquiv ρ).toLinearMap (n + 1)).comp
    ((d R (CompatibleLieAlgebra.FirstLie L) (FirstMod ρ) n).comp
      (transportAlt (CompatibleLieAlgebra.FirstLie.linearEquiv :
          CompatibleLieAlgebra.FirstLie L ≃ₗ[R] L).toLinearMap
        (FirstMod.linearEquiv ρ).symm.toLinearMap n))

/-- Chevalley--Eilenberg differential for `SecondLie L` with coefficients in `SecondMod ρ`,
transported to `L [⋀^Fin n]→ₗ[R] M`. -/
@[expose]
def ceDiff₂ (n : ℕ) : (L [⋀^Fin n]→ₗ[R] M) →ₗ[R] (L [⋀^Fin (n + 1)]→ₗ[R] M) :=
  (transportAlt (CompatibleLieAlgebra.SecondLie.linearEquiv.symm :
      L ≃ₗ[R] CompatibleLieAlgebra.SecondLie L).toLinearMap
    (SecondMod.linearEquiv ρ).toLinearMap (n + 1)).comp
    ((d R (CompatibleLieAlgebra.SecondLie L) (SecondMod ρ) n).comp
      (transportAlt (CompatibleLieAlgebra.SecondLie.linearEquiv :
          CompatibleLieAlgebra.SecondLie L ≃ₗ[R] L).toLinearMap
        (SecondMod.linearEquiv ρ).symm.toLinearMap n))

/-- Chevalley--Eilenberg differential for `LinearCombLie R L 1 1` with coefficients in `SumMod ρ`,
transported to `L [⋀^Fin n]→ₗ[R] M`. -/
@[expose]
def ceDiffSum (n : ℕ) : (L [⋀^Fin n]→ₗ[R] M) →ₗ[R] (L [⋀^Fin (n + 1)]→ₗ[R] M) :=
  (transportAlt (CompatibleLieAlgebra.LinearCombLie.linearEquiv.symm :
      L ≃ₗ[R] CompatibleLieAlgebra.LinearCombLie R L 1 1).toLinearMap
    (SumMod.linearEquiv ρ).toLinearMap (n + 1)).comp
    ((d R (CompatibleLieAlgebra.LinearCombLie R L 1 1) (SumMod ρ) n).comp
      (transportAlt (CompatibleLieAlgebra.LinearCombLie.linearEquiv :
          CompatibleLieAlgebra.LinearCombLie R L 1 1 ≃ₗ[R] L).toLinearMap
        (SumMod.linearEquiv ρ).symm.toLinearMap n))

theorem ceDiff₁_apply (n : ℕ) (ω : L [⋀^Fin n]→ₗ[R] M) (v : Fin (n + 1) → L) :
    ceDiff₁ ρ n ω v =
      (d R (CompatibleLieAlgebra.FirstLie L) (FirstMod ρ) n
        (transportAlt CompatibleLieAlgebra.FirstLie.linearEquiv.toLinearMap
          (FirstMod.linearEquiv ρ).symm.toLinearMap n ω)
        (fun i ↦ (CompatibleLieAlgebra.FirstLie.linearEquiv (R := R)).symm (v i))).val :=
  rfl

theorem ceDiff₂_apply (n : ℕ) (ω : L [⋀^Fin n]→ₗ[R] M) (v : Fin (n + 1) → L) :
    ceDiff₂ ρ n ω v =
      (d R (CompatibleLieAlgebra.SecondLie L) (SecondMod ρ) n
        (transportAlt CompatibleLieAlgebra.SecondLie.linearEquiv.toLinearMap
          (SecondMod.linearEquiv ρ).symm.toLinearMap n ω)
        (fun i ↦ (CompatibleLieAlgebra.SecondLie.linearEquiv (R := R)).symm (v i))).val :=
  rfl

private theorem transportAlt_comp_cancel {L₁ M₁ L₂ M₂ : Type*} [AddCommGroup L₁] [Module R L₁]
    [AddCommGroup M₁] [Module R M₁] [AddCommGroup L₂] [Module R L₂]
    [AddCommGroup M₂] [Module R M₂] (eL : L₁ ≃ₗ[R] L₂) (eM : M₁ ≃ₗ[R] M₂) (n : ℕ)
    (ω : L₁ [⋀^Fin n]→ₗ[R] M₁) :
    transportAlt eL.toLinearMap eM.symm.toLinearMap n
      (transportAlt eL.symm.toLinearMap eM.toLinearMap n ω) = ω := by
  ext v; simp

@[simp]
theorem ceDiff₁_ceDiff₁ (n : ℕ) (ω : L [⋀^Fin n]→ₗ[R] M) :
    ceDiff₁ ρ (n + 1) (ceDiff₁ ρ n ω) = 0 := by
  dsimp only [ceDiff₁, LinearMap.comp_apply]
  rw [transportAlt_comp_cancel, d_d]
  simp

@[simp]
theorem ceDiff₂_ceDiff₂ (n : ℕ) (ω : L [⋀^Fin n]→ₗ[R] M) :
    ceDiff₂ ρ (n + 1) (ceDiff₂ ρ n ω) = 0 := by
  dsimp only [ceDiff₂, LinearMap.comp_apply]
  rw [transportAlt_comp_cancel, d_d]
  simp

@[simp]
theorem ceDiffSum_ceDiffSum (n : ℕ) (ω : L [⋀^Fin n]→ₗ[R] M) :
    ceDiffSum ρ (n + 1) (ceDiffSum ρ n ω) = 0 := by
  dsimp only [ceDiffSum, LinearMap.comp_apply]
  rw [transportAlt_comp_cancel, d_d]
  simp

theorem ceDiff₁_zero_apply (ω : L [⋀^Fin 0]→ₗ[R] M) (v : Fin 1 → L) :
    ceDiff₁ ρ 0 ω v = ρ.act₁ (v 0) (ω ![]) := by
  change (d R (CompatibleLieAlgebra.FirstLie L) (FirstMod ρ) 0
    (transportAlt CompatibleLieAlgebra.FirstLie.linearEquiv.toLinearMap
      (FirstMod.linearEquiv ρ).symm.toLinearMap 0 ω)
    (fun i ↦ (CompatibleLieAlgebra.FirstLie.linearEquiv (R := R)).symm (v i))).val = _
  rw [d_zero_apply]
  simp only [FirstMod.bracket_val, CompatibleLieAlgebra.FirstLie.linearEquiv_symm_apply,
    transportAlt_apply, LinearEquiv.coe_coe, CompatibleLieAlgebra.FirstLie.linearEquiv_apply]
  congr 1; exact congr_arg ω (Subsingleton.elim _ _)

theorem ceDiff₂_zero_apply (ω : L [⋀^Fin 0]→ₗ[R] M) (v : Fin 1 → L) :
    ceDiff₂ ρ 0 ω v = ρ.act₂ (v 0) (ω ![]) := by
  change (d R (CompatibleLieAlgebra.SecondLie L) (SecondMod ρ) 0
    (transportAlt CompatibleLieAlgebra.SecondLie.linearEquiv.toLinearMap
      (SecondMod.linearEquiv ρ).symm.toLinearMap 0 ω)
    (fun i ↦ (CompatibleLieAlgebra.SecondLie.linearEquiv (R := R)).symm (v i))).val = _
  rw [d_zero_apply]
  simp only [SecondMod.bracket_val, CompatibleLieAlgebra.SecondLie.linearEquiv_symm_apply,
    transportAlt_apply, LinearEquiv.coe_coe, CompatibleLieAlgebra.SecondLie.linearEquiv_apply]
  congr 1; exact congr_arg ω (Subsingleton.elim _ _)

omit [CompatibleLieRing L] [CompatibleLieAlgebra R L] in
private theorem alternating_vecCons_add {n : ℕ} (ω : L [⋀^Fin (n + 1)]→ₗ[R] M)
    (a b : L) (tail : Fin n → L) :
    ω (Matrix.vecCons (a + b) tail) = ω (Matrix.vecCons a tail) + ω (Matrix.vecCons b tail) := by
  have h0 : Matrix.vecCons (a + b) tail = Function.update (Matrix.vecCons 0 tail) 0 (a + b) := by
    ext k; cases k using Fin.cases <;> simp
  have ha : Matrix.vecCons a tail = Function.update (Matrix.vecCons 0 tail) 0 a := by
    ext k; cases k using Fin.cases <;> simp
  have hb : Matrix.vecCons b tail = Function.update (Matrix.vecCons 0 tail) 0 b := by
    ext k; cases k using Fin.cases <;> simp
  rw [h0, ha, hb, AlternatingMap.map_update_add]

theorem ceDiffSum_eq_ceDiff₁_add_ceDiff₂ (n : ℕ) :
    ceDiffSum ρ n = ceDiff₁ ρ n + ceDiff₂ ρ n := by
  ext ω v
  let eS : CompatibleLieAlgebra.LinearCombLie R L 1 1 ≃ₗ[R] L :=
    CompatibleLieAlgebra.LinearCombLie.linearEquiv
  let e1 : CompatibleLieAlgebra.FirstLie L ≃ₗ[R] L :=
    CompatibleLieAlgebra.FirstLie.linearEquiv
  let e2 : CompatibleLieAlgebra.SecondLie L ≃ₗ[R] L :=
    CompatibleLieAlgebra.SecondLie.linearEquiv
  cases n with
  | zero =>
    change (d R (CompatibleLieAlgebra.LinearCombLie R L 1 1) (SumMod ρ) 0
      (transportAlt eS.toLinearMap (SumMod.linearEquiv ρ).symm.toLinearMap 0 ω)
      (fun i ↦ eS.symm (v i))).val = ceDiff₁ ρ 0 ω v + ceDiff₂ ρ 0 ω v
    rw [d_zero_apply, ceDiff₁_zero_apply, ceDiff₂_zero_apply]
    simp only [SumMod.bracket_val, eS, CompatibleLieAlgebra.LinearCombLie.linearEquiv_symm_apply,
      transportAlt_apply, LinearEquiv.coe_coe,
      CompatibleLieAlgebra.LinearCombLie.linearEquiv_apply]
    have h0 : (fun i : Fin 0 ↦ (![] i : CompatibleLieAlgebra.LinearCombLie R L 1 1).val) = ![] :=
      Subsingleton.elim _ _
    rw [h0]; simp
  | succ k =>
    have hlhs :
        ceDiffSum ρ (k + 1) ω v =
          (d R (CompatibleLieAlgebra.LinearCombLie R L 1 1) (SumMod ρ) (k + 1)
            (transportAlt eS.toLinearMap (SumMod.linearEquiv ρ).symm.toLinearMap (k + 1) ω)
            (fun i ↦ eS.symm (v i))).val := rfl
    have h1 :
        ceDiff₁ ρ (k + 1) ω v =
          (d R (CompatibleLieAlgebra.FirstLie L) (FirstMod ρ) (k + 1)
            (transportAlt e1.toLinearMap (FirstMod.linearEquiv ρ).symm.toLinearMap (k + 1) ω)
            (fun i ↦ e1.symm (v i))).val := rfl
    have h2 :
        ceDiff₂ ρ (k + 1) ω v =
          (d R (CompatibleLieAlgebra.SecondLie L) (SecondMod ρ) (k + 1)
            (transportAlt e2.toLinearMap (SecondMod.linearEquiv ρ).symm.toLinearMap (k + 1) ω)
            (fun i ↦ e2.symm (v i))).val := rfl
    change ceDiffSum ρ (k + 1) ω v = ceDiff₁ ρ (k + 1) ω v + ceDiff₂ ρ (k + 1) ω v
    rw [hlhs, h1, h2, d_succ_apply, d_succ_apply, d_succ_apply]
    have hfirst :
        (∑ i : Fin (k + 2), (-1 : ℤ) ^ (i : ℕ) •
          ⁅eS.symm (v i),
            (transportAlt eS.toLinearMap (SumMod.linearEquiv ρ).symm.toLinearMap (k + 1) ω)
              (i.removeNth fun j ↦ eS.symm (v j))⁆).val =
        (∑ i : Fin (k + 2), (-1 : ℤ) ^ (i : ℕ) •
          ⁅e1.symm (v i),
            (transportAlt e1.toLinearMap (FirstMod.linearEquiv ρ).symm.toLinearMap (k + 1) ω)
              (i.removeNth fun j ↦ e1.symm (v j))⁆).val +
        (∑ i : Fin (k + 2), (-1 : ℤ) ^ (i : ℕ) •
          ⁅e2.symm (v i),
            (transportAlt e2.toLinearMap (SecondMod.linearEquiv ρ).symm.toLinearMap (k + 1) ω)
              (i.removeNth fun j ↦ e2.symm (v j))⁆).val := by
      have hterm : ∀ i : Fin (k + 2),
          ((-1 : ℤ) ^ (i : ℕ) •
            ⁅eS.symm (v i),
              (transportAlt eS.toLinearMap (SumMod.linearEquiv ρ).symm.toLinearMap (k + 1) ω)
                (i.removeNth fun j ↦ eS.symm (v j))⁆).val =
          ((-1 : ℤ) ^ (i : ℕ) •
            ⁅e1.symm (v i),
              (transportAlt e1.toLinearMap (FirstMod.linearEquiv ρ).symm.toLinearMap (k + 1) ω)
                (i.removeNth fun j ↦ e1.symm (v j))⁆).val +
          ((-1 : ℤ) ^ (i : ℕ) •
            ⁅e2.symm (v i),
              (transportAlt e2.toLinearMap (SecondMod.linearEquiv ρ).symm.toLinearMap (k + 1) ω)
                (i.removeNth fun j ↦ e2.symm (v j))⁆).val := fun i ↦ by
        change (-1 : ℤ) ^ (i : ℕ) • (ρ.act₁ (v i) (ω (i.removeNth v)) +
            ρ.act₂ (v i) (ω (i.removeNth v))) =
          (-1 : ℤ) ^ (i : ℕ) • ρ.act₁ (v i) (ω (i.removeNth v)) +
          (-1 : ℤ) ^ (i : ℕ) • ρ.act₂ (v i) (ω (i.removeNth v))
        exact smul_add _ _ _
      simp only [← SumMod.linearEquiv_apply ρ, ← FirstMod.linearEquiv_apply ρ,
        ← SecondMod.linearEquiv_apply ρ, map_sum] at *
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ hterm i
    have hcompS : ∀ (a : L) (w : Fin k → L),
        ((transportAlt eS.toLinearMap (SumMod.linearEquiv ρ).symm.toLinearMap (k + 1) ω)
          (Matrix.vecCons (eS.symm a) (fun l ↦ eS.symm (w l)))).val =
        ω (Matrix.vecCons a w) := fun a w ↦ by
      simp only [transportAlt_apply, LinearEquiv.coe_coe, SumMod.linearEquiv_symm_apply]
      congr 1; ext t; cases t using Fin.cases <;> simp
    have hcomp1 : ∀ (a : L) (w : Fin k → L),
        ((transportAlt e1.toLinearMap (FirstMod.linearEquiv ρ).symm.toLinearMap (k + 1) ω)
          (Matrix.vecCons (e1.symm a) (fun l ↦ e1.symm (w l)))).val =
        ω (Matrix.vecCons a w) := fun a w ↦ by
      simp only [transportAlt_apply, LinearEquiv.coe_coe, FirstMod.linearEquiv_symm_apply]
      congr 1; ext t; cases t using Fin.cases <;> simp
    have hcomp2 : ∀ (a : L) (w : Fin k → L),
        ((transportAlt e2.toLinearMap (SecondMod.linearEquiv ρ).symm.toLinearMap (k + 1) ω)
          (Matrix.vecCons (e2.symm a) (fun l ↦ e2.symm (w l)))).val =
        ω (Matrix.vecCons a w) := fun a w ↦ by
      simp only [transportAlt_apply, LinearEquiv.coe_coe, SecondMod.linearEquiv_symm_apply]
      congr 1; ext t; cases t using Fin.cases <;> simp
    have hsecond :
        (∑ i : Fin (k + 1), ∑ j ≥ i, (-1 : ℤ) ^ ((i : ℕ) + (j : ℕ) + 1) •
          (transportAlt eS.toLinearMap (SumMod.linearEquiv ρ).symm.toLinearMap (k + 1) ω)
            (Matrix.vecCons ⁅eS.symm (v i.castSucc), eS.symm (v j.succ)⁆
              (j.removeNth (i.castSucc.removeNth fun l ↦ eS.symm (v l))))).val =
        (∑ i : Fin (k + 1), ∑ j ≥ i, (-1 : ℤ) ^ ((i : ℕ) + (j : ℕ) + 1) •
          (transportAlt e1.toLinearMap (FirstMod.linearEquiv ρ).symm.toLinearMap (k + 1) ω)
            (Matrix.vecCons ⁅e1.symm (v i.castSucc), e1.symm (v j.succ)⁆
              (j.removeNth (i.castSucc.removeNth fun l ↦ e1.symm (v l))))).val +
        (∑ i : Fin (k + 1), ∑ j ≥ i, (-1 : ℤ) ^ ((i : ℕ) + (j : ℕ) + 1) •
          (transportAlt e2.toLinearMap (SecondMod.linearEquiv ρ).symm.toLinearMap (k + 1) ω)
            (Matrix.vecCons ⁅e2.symm (v i.castSucc), e2.symm (v j.succ)⁆
              (j.removeNth (i.castSucc.removeNth fun l ↦ e2.symm (v l))))).val := by
      have hterm : ∀ (i : Fin (k + 1)) (j : Fin (k + 1)),
          ((-1 : ℤ) ^ ((i : ℕ) + (j : ℕ) + 1) •
            (transportAlt eS.toLinearMap (SumMod.linearEquiv ρ).symm.toLinearMap (k + 1) ω)
              (Matrix.vecCons ⁅eS.symm (v i.castSucc), eS.symm (v j.succ)⁆
                (j.removeNth (i.castSucc.removeNth fun l ↦ eS.symm (v l))))).val =
          ((-1 : ℤ) ^ ((i : ℕ) + (j : ℕ) + 1) •
            (transportAlt e1.toLinearMap (FirstMod.linearEquiv ρ).symm.toLinearMap (k + 1) ω)
              (Matrix.vecCons ⁅e1.symm (v i.castSucc), e1.symm (v j.succ)⁆
                (j.removeNth (i.castSucc.removeNth fun l ↦ e1.symm (v l))))).val +
          ((-1 : ℤ) ^ ((i : ℕ) + (j : ℕ) + 1) •
            (transportAlt e2.toLinearMap (SecondMod.linearEquiv ρ).symm.toLinearMap (k + 1) ω)
              (Matrix.vecCons ⁅e2.symm (v i.castSucc), e2.symm (v j.succ)⁆
                (j.removeNth (i.castSucc.removeNth fun l ↦ e2.symm (v l))))).val := fun i j ↦ by
        have hbS : ⁅eS.symm (v i.castSucc), eS.symm (v j.succ)⁆ =
            eS.symm (⁅v i.castSucc, v j.succ⁆₁ + ⁅v i.castSucc, v j.succ⁆₂) := by
          ext
          change (1 : R) • ⁅(eS.symm (v i.castSucc)).val, (eS.symm (v j.succ)).val⁆₁ +
            (1 : R) • ⁅(eS.symm (v i.castSucc)).val, (eS.symm (v j.succ)).val⁆₂ = _
          simp [eS, CompatibleLieAlgebra.LinearCombLie.linearEquiv_symm_apply]
        have hb1 : ⁅e1.symm (v i.castSucc), e1.symm (v j.succ)⁆ =
            e1.symm ⁅v i.castSucc, v j.succ⁆₁ := rfl
        have hb2 : ⁅e2.symm (v i.castSucc), e2.symm (v j.succ)⁆ =
            e2.symm ⁅v i.castSucc, v j.succ⁆₂ := rfl
        have hrS : j.removeNth (i.castSucc.removeNth fun l ↦ eS.symm (v l)) =
            fun l ↦ eS.symm (j.removeNth (i.castSucc.removeNth v) l) := by
          ext l; rfl
        have hr1 : j.removeNth (i.castSucc.removeNth fun l ↦ e1.symm (v l)) =
            fun l ↦ e1.symm (j.removeNth (i.castSucc.removeNth v) l) := by
          ext l; rfl
        have hr2 : j.removeNth (i.castSucc.removeNth fun l ↦ e2.symm (v l)) =
            fun l ↦ e2.symm (j.removeNth (i.castSucc.removeNth v) l) := by
          ext l; rfl
        rw [hbS, hb1, hb2, hrS, hr1, hr2]
        change (-1 : ℤ) ^ ((i : ℕ) + (j : ℕ) + 1) •
          ((transportAlt eS.toLinearMap (SumMod.linearEquiv ρ).symm.toLinearMap (k + 1) ω)
            (Matrix.vecCons (eS.symm (⁅v i.castSucc, v j.succ⁆₁ + ⁅v i.castSucc, v j.succ⁆₂))
              (fun l ↦ eS.symm (j.removeNth (i.castSucc.removeNth v) l)))).val =
          (-1 : ℤ) ^ ((i : ℕ) + (j : ℕ) + 1) •
          ((transportAlt e1.toLinearMap (FirstMod.linearEquiv ρ).symm.toLinearMap (k + 1) ω)
            (Matrix.vecCons (e1.symm ⁅v i.castSucc, v j.succ⁆₁)
              (fun l ↦ e1.symm (j.removeNth (i.castSucc.removeNth v) l)))).val +
          (-1 : ℤ) ^ ((i : ℕ) + (j : ℕ) + 1) •
          ((transportAlt e2.toLinearMap (SecondMod.linearEquiv ρ).symm.toLinearMap (k + 1) ω)
            (Matrix.vecCons (e2.symm ⁅v i.castSucc, v j.succ⁆₂)
              (fun l ↦ e2.symm (j.removeNth (i.castSucc.removeNth v) l)))).val
        rw [hcompS, hcomp1, hcomp2, alternating_vecCons_add, smul_add]
      simp only [← SumMod.linearEquiv_apply ρ, ← FirstMod.linearEquiv_apply ρ,
        ← SecondMod.linearEquiv_apply ρ, map_sum] at *
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ hterm i j
    change (_ : SumMod ρ).val + (_ : SumMod ρ).val =
      ((_ : FirstMod ρ).val + (_ : FirstMod ρ).val) +
      ((_ : SecondMod ρ).val + (_ : SecondMod ρ).val)
    rw [hfirst, hsecond]
    abel

@[simp]
theorem ceDiff₁_ceDiff₂_add_ceDiff₂_ceDiff₁ (n : ℕ) (ω : L [⋀^Fin n]→ₗ[R] M) :
    ceDiff₁ ρ (n + 1) (ceDiff₂ ρ n ω) + ceDiff₂ ρ (n + 1) (ceDiff₁ ρ n ω) = 0 := by
  have hsum := ceDiffSum_ceDiffSum ρ n ω
  rw [ceDiffSum_eq_ceDiff₁_add_ceDiff₂, ceDiffSum_eq_ceDiff₁_add_ceDiff₂] at hsum
  simp only [LinearMap.add_apply, map_add, ceDiff₁_ceDiff₁, ceDiff₂_ceDiff₂, zero_add,
    add_zero] at hsum
  exact (add_comm _ _).trans hsum

end CompatibleLieModule

variable (R L M)

/-- The `0`-th compatible cochain submodule `𝒞⁰(L, M) = {m ∈ M | ∀ x, ρ₁(x)m = ρ₂(x)m}`. -/
def compatibleZeroCochain (ρ : CompatibleLieModule R L M) : Submodule R M where
  carrier := {m : M | ∀ x : L, ρ.act₁ x m = ρ.act₂ x m}
  add_mem' ha hb x := by simp [ha x, hb x]
  zero_mem' x := by simp
  smul_mem' r _ ha x := by simp [ha x]

/-- Alternating `0`-cochain realization of `𝒞⁰(L, M)` in `L [⋀^Fin 0]→ₗ[R] M`. -/
def compatibleZeroAltCochain (ρ : CompatibleLieModule R L M) :
    Submodule R (L [⋀^Fin 0]→ₗ[R] M) where
  carrier := {ω | ∀ x : L, ρ.act₁ x (ω ![]) = ρ.act₂ x (ω ![])}
  add_mem' ha hb x := by simp [ha x, hb x]
  zero_mem' x := by simp
  smul_mem' r _ ha x := by simp [ha x]

/-- Canonical `R`-linear equivalence `compatibleZeroCochain R L M ρ ≃ₗ[R]
compatibleZeroAltCochain R L M ρ`. -/
def compatibleZeroCochainEquiv (ρ : CompatibleLieModule R L M) :
    compatibleZeroCochain R L M ρ ≃ₗ[R] compatibleZeroAltCochain R L M ρ where
  toFun m :=
    ⟨AlternatingMap.constOfIsEmpty R L (Fin 0) m.1, fun x ↦ by
      simpa using m.2 x⟩
  invFun ω := ⟨ω.1 ![], ω.2⟩
  left_inv _ := by ext; rfl
  right_inv ω := by
    ext v
    have hv : v = ![] := Subsingleton.elim v ![]
    subst hv; rfl
  map_add' _ _ := by ext v; simp
  map_smul' _ _ := by ext v; simp

/-- The degree-`0` differential `δ⁰ : 𝒞⁰(L, M) →ₗ[R] 𝒞¹(L, M)`. -/
@[expose]
def compatibleDiffZero (ρ : CompatibleLieModule R L M) :
    compatibleZeroAltCochain R L M ρ →ₗ[R] (Fin 1 → (L [⋀^Fin 1]→ₗ[R] M)) where
  toFun ω _ := CompatibleLieModule.ceDiff₁ ρ 0 ω.1
  map_add' a b := by ext _ v; simp
  map_smul' r a := by ext _ v; simp

/-- The degree-`(n + 1)` differential `δ^{n+1} : 𝒞^{n+1}(L, M) →ₗ[R] 𝒞^{n+2}(L, M)`. -/
@[expose]
def compatibleDiffSucc (ρ : CompatibleLieModule R L M) (n : ℕ) :
    (Fin (n + 1) → (L [⋀^Fin (n + 1)]→ₗ[R] M)) →ₗ[R]
      (Fin (n + 2) → (L [⋀^Fin (n + 2)]→ₗ[R] M)) where
  toFun ω j :=
    (if hj : j.val < n + 1 then CompatibleLieModule.ceDiff₁ ρ (n + 1) (ω ⟨j.val, hj⟩) else 0) +
    (if hj0 : 0 < j.val then
      CompatibleLieModule.ceDiff₂ ρ (n + 1) (ω ⟨j.val - 1, by omega⟩) else 0)
  map_add' ω η := by
    ext j v
    dsimp only [Pi.add_apply]
    split_ifs <;> simp; abel
  map_smul' r ω := by
    ext j v
    dsimp only [Pi.smul_apply, RingHom.id_apply]
    split_ifs <;> simp [smul_add]

@[simp]
theorem compatibleDiffZero_apply (ρ : CompatibleLieModule R L M)
    (ω : compatibleZeroAltCochain R L M ρ) :
    compatibleDiffZero R L M ρ ω 0 = CompatibleLieModule.ceDiff₁ ρ 0 ω.1 := rfl

@[simp]
theorem compatibleDiffSucc_apply (ρ : CompatibleLieModule R L M) (n : ℕ)
    (ω : Fin (n + 1) → (L [⋀^Fin (n + 1)]→ₗ[R] M)) (j : Fin (n + 2)) :
    compatibleDiffSucc R L M ρ n ω j =
      (if hj : j.val < n + 1 then
        CompatibleLieModule.ceDiff₁ ρ (n + 1) (ω ⟨j.val, hj⟩) else 0) +
      (if hj0 : 0 < j.val then
        CompatibleLieModule.ceDiff₂ ρ (n + 1) (ω ⟨j.val - 1, by omega⟩) else 0) := by
  simp [compatibleDiffSucc]

theorem compatibleDiffZero_eq_ceDiff₂ (ρ : CompatibleLieModule R L M)
    (ω : compatibleZeroAltCochain R L M ρ) :
    CompatibleLieModule.ceDiff₁ ρ 0 ω.1 = CompatibleLieModule.ceDiff₂ ρ 0 ω.1 := by
  ext v
  rw [CompatibleLieModule.ceDiff₁_zero_apply, CompatibleLieModule.ceDiff₂_zero_apply]
  exact ω.2 (v 0)

theorem compatibleDiffSucc_comp_compatibleDiffZero (ρ : CompatibleLieModule R L M) :
    (compatibleDiffSucc R L M ρ 0).comp (compatibleDiffZero R L M ρ) = 0 := by
  apply LinearMap.ext; intro ω; ext j v
  fin_cases j
  · simp [compatibleDiffSucc, compatibleDiffZero]
  · have h2 : CompatibleLieModule.ceDiff₁ ρ 0 ω.1 = CompatibleLieModule.ceDiff₂ ρ 0 ω.1 :=
      compatibleDiffZero_eq_ceDiff₂ R L M ρ ω
    change (0 + CompatibleLieModule.ceDiff₂ ρ 1 (CompatibleLieModule.ceDiff₁ ρ 0 ω.1)) v = 0
    rw [h2, CompatibleLieModule.ceDiff₂_ceDiff₂]
    simp

theorem compatibleDiffSucc_comp_compatibleDiffSucc (ρ : CompatibleLieModule R L M) (n : ℕ) :
    (compatibleDiffSucc R L M ρ (n + 1)).comp (compatibleDiffSucc R L M ρ n) = 0 := by
  apply LinearMap.ext; intro ω; ext j v
  dsimp only [LinearMap.comp_apply, LinearMap.zero_apply, Pi.zero_apply, compatibleDiffSucc,
    LinearMap.coe_mk, AddHom.coe_mk]
  have hcross : ∀ a : Fin (n + 1),
      (CompatibleLieModule.ceDiff₁ ρ (n + 2) (CompatibleLieModule.ceDiff₂ ρ (n + 1) (ω a)) +
        CompatibleLieModule.ceDiff₂ ρ (n + 2) (CompatibleLieModule.ceDiff₁ ρ (n + 1) (ω a))) v =
        0 := fun a ↦ by
    rw [CompatibleLieModule.ceDiff₁_ceDiff₂_add_ceDiff₂_ceDiff₁]; rfl
  by_cases hj0 : j.val = 0
  · simp [hj0]
  · by_cases hjtop : j.val = n + 2
    · have hlt2 : ¬ j.val < n + 2 := by omega
      have hpos : 0 < j.val := by omega
      have hlt1 : ¬ j.val - 1 < n + 1 := by omega
      have hpos1 : 0 < j.val - 1 := by omega
      simp [hlt2, hpos, hlt1, hpos1]
    · by_cases hjk : j.val < n + 1
      · have hlt2 : j.val < n + 2 := by omega
        have hpos : 0 < j.val := by omega
        have hlt1 : j.val - 1 < n + 1 := by omega
        by_cases hj1 : j.val = 1
        · have hsub0 : ¬ 0 < j.val - 1 := by omega
          simp only [hlt2, hpos, hjk, hlt1, hsub0, ↓reduceDIte, map_add,
            CompatibleLieModule.ceDiff₁_ceDiff₁, zero_add, add_zero]
          exact hcross ⟨j.val - 1, hlt1⟩
        · have hsubpos : 0 < j.val - 1 := by omega
          simp only [hlt2, hpos, hjk, hlt1, hsubpos, ↓reduceDIte, map_add,
            CompatibleLieModule.ceDiff₁_ceDiff₁, CompatibleLieModule.ceDiff₂_ceDiff₂,
            zero_add, add_zero]
          exact hcross ⟨j.val - 1, hlt1⟩
      · have hjeq : j.val = n + 1 := by omega
        have hlt2 : j.val < n + 2 := by omega
        have hpos : 0 < j.val := by omega
        have hlt1 : j.val - 1 < n + 1 := by omega
        by_cases hj1 : j.val = 1
        · have hsub0 : ¬ 0 < j.val - 1 := by omega
          simp only [hlt2, hpos, hjk, hlt1, hsub0, ↓reduceDIte, zero_add, add_zero]
          exact hcross ⟨j.val - 1, hlt1⟩
        · have hsubpos : 0 < j.val - 1 := by omega
          simp only [hlt2, hpos, hjk, hlt1, hsubpos, ↓reduceDIte, map_add,
            CompatibleLieModule.ceDiff₂_ceDiff₂, zero_add, add_zero]
          exact hcross ⟨j.val - 1, hlt1⟩

/-- The general compatible Lie algebra cochain complex `𝒞•(L, M)` over `R` in `ModuleCat R`. -/
@[expose]
def compatibleCochainComplex (ρ : CompatibleLieModule R L M) :
    CochainComplex (ModuleCat.{max v w} R) ℕ :=
  CochainComplex.of
    (fun | 0 => ModuleCat.of R (compatibleZeroAltCochain R L M ρ)
         | n + 1 => ModuleCat.of R (Fin (n + 1) → (L [⋀^Fin (n + 1)]→ₗ[R] M)))
    (fun | 0 => ModuleCat.ofHom (compatibleDiffZero R L M ρ)
         | n + 1 => ModuleCat.ofHom (compatibleDiffSucc R L M ρ n))
    (fun | 0 => ModuleCat.hom_ext (compatibleDiffSucc_comp_compatibleDiffZero R L M ρ)
         | n + 1 => ModuleCat.hom_ext (compatibleDiffSucc_comp_compatibleDiffSucc R L M ρ n))

/-- The `n`-th compatible Lie algebra cohomology `Hⁿ(L, M)` of `compatibleCochainComplex R L M ρ`.
-/
noncomputable abbrev compatibleCohomology (ρ : CompatibleLieModule R L M) (n : ℕ) :
    ModuleCat.{max v w} R :=
  (compatibleCochainComplex R L M ρ).homology n

@[simp]
theorem compatibleCochainComplex_X_zero (ρ : CompatibleLieModule R L M) :
    (compatibleCochainComplex R L M ρ).X 0 =
      ModuleCat.of R (compatibleZeroAltCochain R L M ρ) := rfl

@[simp]
theorem compatibleCochainComplex_X_succ (ρ : CompatibleLieModule R L M) (n : ℕ) :
    (compatibleCochainComplex R L M ρ).X (n + 1) =
      ModuleCat.of R (Fin (n + 1) → (L [⋀^Fin (n + 1)]→ₗ[R] M)) := rfl

@[simp]
theorem compatibleCochainComplex_d_zero (ρ : CompatibleLieModule R L M) :
    (compatibleCochainComplex R L M ρ).d 0 1 =
      ModuleCat.ofHom (compatibleDiffZero R L M ρ) := by
  dsimp only [compatibleCochainComplex]
  exact CochainComplex.of_d _ _ 0

@[simp]
theorem compatibleCochainComplex_d_succ (ρ : CompatibleLieModule R L M) (n : ℕ) :
    (compatibleCochainComplex R L M ρ).d (n + 1) (n + 2) =
      ModuleCat.ofHom (compatibleDiffSucc R L M ρ n) := by
  dsimp only [compatibleCochainComplex]
  exact CochainComplex.of_d _ _ (n + 1)

end CochainComplex

end CompatibleLie

end
