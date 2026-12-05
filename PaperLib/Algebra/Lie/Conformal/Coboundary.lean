module

public import PaperLib.Algebra.Lie.Conformal.GradedLie
public import PaperLib.Algebra.Lie.Conformal.SquareZeroBracket

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Ring.NegOnePow

/-!
# Bakalov--Kac--Voronov Coboundary Differentials on Lie Conformal Cochains

This module defines the semidirect cochain embedding `f ↦ f̂`, projection, and semidirect
`2`-cochain `π_⋈`, together with the Bakalov--Kac--Voronov (BKV) coboundary differentials
`bkvDiffZero` (`d₀`) and `bkvDiff` (`d_k` for `k ≥ 1`), proves `d² = 0` in positive degrees
(`bkvDiff_comp_bkvDiff`), and establishes the adjoint identification `bkvDiff_eq_nrBracket_self`
and graded Leibniz rule `bkvDiff_nrBracket_leibniz`, over an arbitrary commutative ring `R`,
under standard Lean axioms.

## Main declarations

* `LieConformal.semidirectCochainLift`, `LieConformal.semidirectCochainProj`,
  `LieConformal.semidirectBracketCochain`, `LieConformal.semidirectBracketCochain_nrComp_self`:
  canonical embedding `f ↦ f̂` of `C^k(A, M)` into `C^k(A × M, A × M)`, left-inverse projection
  back to `C^k(A, M)`, and the semidirect product `2`-cochain `π_⋈`.
* `LieConformal.bkvDiffZero`, `LieConformal.bkvDiff`: degree-`0` and positive-degree BKV
  coboundary differentials.
* `LieConformal.inrAMMap`, `LieConformal.snd_rename_inrAMMap`, `LieConformal.bkvActionOuterLin`,
  `LieConformal.bkvBracketOuterLin`, `LieConformal.nrBracket_semidirect_eq_lift`,
  `LieConformal.semidirectCochainLift_bkvDiff`: decomposition of `[π_⋈, f̂]_NR` and lift
  compatibility.
* `LieConformal.bkvDiff_comp_bkvDiff`: characteristic-free `d² = 0` in positive degrees (`1 ≤ k`).
* `LieConformal.bkvDiff_eq_nrBracket_self`, `LieConformal.bkvDiff_nrBracket_leibniz`: adjoint
  identification `d_k f = (-1)^(k - 1) [π, f]_NR` and graded Leibniz rule.
-/

public section

open scoped Polynomial TensorProduct BigOperators
open PaperLib

namespace LieConformal

private lemma lm_units_smul {R V W : Type*} [Semiring R] [AddCommGroup V] [AddCommGroup W]
    [Module R V] [Module R W] (L : V →ₗ[R] W) (u : ℤˣ) (v : V) : L (u • v) = u • L v := by
  rw [Units.smul_def, map_zsmul, Units.smul_def]

private lemma nrBracket_units_smul_cast_right {R A : Type*} [CommRing R] [AddCommGroup A]
    [Module R A] [Module R[X] A] [IsScalarTower R R[X] A] {m n₁ n₂ : ℕ} (h : n₁ = n₂)
    (π : Cochain R A A m) (u : ℤˣ) (g : Cochain R A A n₁) :
    nrBracket π (u • Cochain.cast h g) = u • Cochain.cast (congrArg (fun k ↦ m + k - 1) h)
      (nrBracket π g) := by
  simp only [Units.smul_def, map_zsmul, nrBracket_cast_right]

/-! ### 1. Semidirect cochain embedding, projection, and semidirect `2`-cochain -/

section SemidirectCochain

variable {R A M : Type*} [CommRing R]
  [AddCommGroup A] [Module R A] [Module R[X] A] [IsScalarTower R R[X] A]
  [AddCommGroup M] [Module R M] [Module R[X] M] [IsScalarTower R R[X] M]

/-- Canonical `R`-linear lift `f ↦ f̂` embedding `C^k(A, M)` into `C^k(A × M, A × M)`, defined by
`f̂((a₁, m₁), ..., (aₖ, mₖ)) = (1 ⊗ inr)(f(a₁, ..., aₖ))`. -/
noncomputable def semidirectCochainLift {k : ℕ} :
    Cochain R A M k →ₗ[R] Cochain R (A × M) (A × M) k where
  toFun f :=
    Cochain.mk
      { toFun := fun x ↦
          TensorProduct.map LinearMap.id ((LinearMap.inr R[X] A M).restrictScalars R)
            (f (fun i ↦ (x i).1))
        map_update_add' := fun x i u v ↦ by
          have hu (w : A × M) : (fun j ↦ (Function.update x i w j).1) =
              Function.update (fun j ↦ (x j).1) i w.1 :=
            funext fun j ↦ by by_cases hj : j = i <;> simp [hj]
          simp only [hu, Prod.fst_add, f.map_update_add, map_add]
        map_update_smul' := fun x i r u ↦ by
          have hu (w : A × M) : (fun j ↦ (Function.update x i w j).1) =
              Function.update (fun j ↦ (x j).1) i w.1 :=
            funext fun j ↦ by by_cases hj : j = i <;> simp [hj]
          simp only [hu, Prod.smul_fst, f.map_update_smul, map_smul, RingHom.id_apply] }
      (fun hk ↦ MultilinearMap.ext fun _ ↦ by
        subst hk; simp only [MultilinearMap.coe_mk, Cochain.apply_of_zero, map_zero]; rfl)
      (fun a x ↦ by
        simp only [MultilinearMap.coe_mk]
        have hu : (fun j ↦ (Function.update x a (partialOp R (A × M) (x a)) j).1) =
            Function.update (fun j ↦ (x j).1) a (partialOp R A (x a).1) :=
          funext fun j ↦ by by_cases hj : j = a <;> simp [hj, partialOp_apply]
        rw [hu, f.map_partial a (fun j ↦ (x j).1), actPoly_map_right])
      (fun σ x ↦ by
        simp only [MultilinearMap.coe_mk]
        rw [show (fun j ↦ ((x ∘ ⇑σ) j).1) = (fun j ↦ (x j).1) ∘ ⇑σ from rfl,
          f.map_perm σ (fun j ↦ (x j).1), lm_units_smul]
        congr 1
        exact LinearMap.congr_fun
          (evalSubst_map_right R (permSubstAlgHom R k σ) (LinearMap.inr R[X] A M))
          (f ((fun j ↦ (x j).1) ∘ ⇑σ)))
  map_add' _ _ := by ext x; simp [Cochain.mk_apply, map_add]
  map_smul' _ _ := by ext x; simp [Cochain.mk_apply, map_smul]

/-- Pointwise formula for `LieConformal.semidirectCochainLift`. -/
@[simp] theorem semidirectCochainLift_apply {k : ℕ} (f : Cochain R A M k) (x : Fin k → A × M) :
    semidirectCochainLift f x =
      TensorProduct.map LinearMap.id ((LinearMap.inr R[X] A M).restrictScalars R)
        (f (fun i ↦ (x i).1)) := Cochain.mk_apply _ _ _ _ x

/-- Canonical `R`-linear projection `C^k(A × M, A × M) →ₗ[R] C^k(A, M)` restricting inputs to
`A × {0}` and projecting values to `M`. -/
noncomputable def semidirectCochainProj {k : ℕ} :
    Cochain R (A × M) (A × M) k →ₗ[R] Cochain R A M k where
  toFun F :=
    Cochain.mk
      { toFun := fun a ↦
          TensorProduct.map LinearMap.id ((LinearMap.snd R[X] A M).restrictScalars R)
            (F (fun i ↦ (a i, 0)))
        map_update_add' := fun a i u v ↦ by
          have hu (w : A) : (fun j ↦ (Function.update a i w j, (0 : M))) =
              Function.update (fun j ↦ (a j, (0 : M))) i (w, 0) :=
            funext fun j ↦ by by_cases hj : j = i <;> simp [hj]
          simp only [hu, show (u + v, (0 : M)) = (u, (0 : M)) + (v, (0 : M)) by ext <;> simp,
            F.map_update_add, map_add]
        map_update_smul' := fun a i r u ↦ by
          have hu (w : A) : (fun j ↦ (Function.update a i w j, (0 : M))) =
              Function.update (fun j ↦ (a j, (0 : M))) i (w, 0) :=
            funext fun j ↦ by by_cases hj : j = i <;> simp [hj]
          simp only [hu, show (r • u, (0 : M)) = r • (u, (0 : M)) by ext <;> simp,
            F.map_update_smul, map_smul, RingHom.id_apply] }
      (fun hk ↦ MultilinearMap.ext fun _ ↦ by
        subst hk; simp only [MultilinearMap.coe_mk, Cochain.apply_of_zero, map_zero]; rfl)
      (fun i a ↦ by
        simp only [MultilinearMap.coe_mk]
        have hu : (fun j ↦ (Function.update a i (partialOp R A (a i)) j, (0 : M))) =
            Function.update (fun j ↦ (a j, (0 : M))) i
              (partialOp R (A × M) ((fun j ↦ (a j, (0 : M))) i)) := funext fun j ↦ by
          by_cases hj : j = i <;> simp [hj, partialOp_apply]
        rw [hu, F.map_partial i (fun j ↦ (a j, (0 : M))), actPoly_map_right])
      (fun σ a ↦ by
        simp only [MultilinearMap.coe_mk]
        rw [show (fun j ↦ ((a ∘ ⇑σ) j, (0 : M))) = (fun j ↦ (a j, (0 : M))) ∘ ⇑σ from rfl,
          F.map_perm σ (fun j ↦ (a j, (0 : M))), lm_units_smul]
        congr 1
        exact LinearMap.congr_fun
          (evalSubst_map_right R (permSubstAlgHom R k σ) (LinearMap.snd R[X] A M))
          (F ((fun j ↦ (a j, (0 : M))) ∘ ⇑σ)))
  map_add' _ _ := by ext a; simp [Cochain.mk_apply, map_add]
  map_smul' _ _ := by ext a; simp [Cochain.mk_apply, map_smul]

/-- Pointwise formula for `LieConformal.semidirectCochainProj`. -/
@[simp] theorem semidirectCochainProj_apply {k : ℕ} (F : Cochain R (A × M) (A × M) k)
    (a : Fin k → A) :
    semidirectCochainProj F a =
      TensorProduct.map LinearMap.id ((LinearMap.snd R[X] A M).restrictScalars R)
        (F (fun i ↦ (a i, 0))) := Cochain.mk_apply _ _ _ _ a

/-- Left inverse property: `semidirectCochainProj (semidirectCochainLift f) = f`. -/
@[simp] theorem semidirectCochainProj_lift {k : ℕ} (f : Cochain R A M k) :
    semidirectCochainProj (semidirectCochainLift f) = f := by
  ext a
  rw [semidirectCochainProj_apply, semidirectCochainLift_apply,
    ← LinearMap.comp_apply (TensorProduct.map LinearMap.id _),
    ← TensorProduct.map_comp, LinearMap.id_comp, ← LinearMap.restrictScalars_comp,
    show (LinearMap.snd R[X] A M).comp (LinearMap.inr R[X] A M) = LinearMap.id from
      LinearMap.ext fun _ ↦ rfl,
    LinearMap.restrictScalars_id, TensorProduct.map_id, LinearMap.id_apply]

/-- Injectivity of `LieConformal.semidirectCochainLift`. -/
theorem semidirectCochainLift_injective {k : ℕ} :
    Function.Injective (semidirectCochainLift (R := R) (A := A) (M := M) (k := k)) :=
  fun _ _ h ↦ by simpa [semidirectCochainProj_lift] using congrArg semidirectCochainProj h

/-- Projection commutes with `Cochain.cast`. -/
theorem semidirectCochainProj_cast {k₁ k₂ : ℕ} (h : k₁ = k₂)
    (F : Cochain R (A × M) (A × M) k₁) :
    semidirectCochainProj (Cochain.cast h F) = Cochain.cast h (semidirectCochainProj F) := by
  subst h; rw [Cochain.cast_rfl, Cochain.cast_rfl]

/-- Lift commutes with `Cochain.cast`. -/
theorem semidirectCochainLift_cast {k₁ k₂ : ℕ} (h : k₁ = k₂) (f : Cochain R A M k₁) :
    semidirectCochainLift (Cochain.cast h f) = Cochain.cast h (semidirectCochainLift f) := by
  subst h; rw [Cochain.cast_rfl, Cochain.cast_rfl]

/-- The semidirect product `2`-cochain `π_⋈ ∈ C^2(A × M, A × M)` associated to `semidirectBracket
br ρ` whenever `br` is conformally sesquilinear and skew-symmetric and `ρ` is conformally
sesquilinear. -/
noncomputable def semidirectBracketCochain
    {br : A →ₗ[R] A →ₗ[R] (R[X] ⊗[R] A)} {ρ : A →ₗ[R] M →ₗ[R] (R[X] ⊗[R] M)}
    (hbr_ses : IsConformalSesquilinear br) (hbr_skew : IsConformalSkew br)
    (hρ_ses : IsConformalSesquilinear ρ) :
    Cochain R (A × M) (A × M) 2 :=
  (cochainTwoEquiv R (A × M) (A × M)).symm
    ⟨semidirectBracket br ρ, (mem_sesquiSkewBilinearSubmodule R (A × M) (A × M)).mpr
      ⟨isConformalSesquilinear_semidirectBracket hbr_ses hρ_ses,
        (isConformalSkew_iff _).mp (isConformalSkew_semidirectBracket ρ hbr_skew)⟩⟩

/-- Definitional unfolding of `LieConformal.semidirectBracketCochain`. -/
theorem semidirectBracketCochain_def
    {br : A →ₗ[R] A →ₗ[R] (R[X] ⊗[R] A)} {ρ : A →ₗ[R] M →ₗ[R] (R[X] ⊗[R] M)}
    (hbr_ses : IsConformalSesquilinear br) (hbr_skew : IsConformalSkew br)
    (hρ_ses : IsConformalSesquilinear ρ) :
    semidirectBracketCochain hbr_ses hbr_skew hρ_ses =
      (cochainTwoEquiv R (A × M) (A × M)).symm
        ⟨semidirectBracket br ρ, (mem_sesquiSkewBilinearSubmodule R (A × M) (A × M)).mpr
          ⟨isConformalSesquilinear_semidirectBracket hbr_ses hρ_ses,
            (isConformalSkew_iff _).mp (isConformalSkew_semidirectBracket ρ hbr_skew)⟩⟩ :=
  by unfold semidirectBracketCochain; rfl

/-- When `(A, br)` is a Lie conformal algebra and `(M, ρ)` is a Lie conformal module over `(A, br)`,
`nrComp (semidirectBracketCochain ...) (semidirectBracketCochain ...) = 0`. -/
theorem semidirectBracketCochain_nrComp_self
    {br : A →ₗ[R] A →ₗ[R] (R[X] ⊗[R] A)} {ρ : A →ₗ[R] M →ₗ[R] (R[X] ⊗[R] M)}
    (hbr : IsLieConformalBracket br) (hρ : IsLieConformalModule br ρ) :
    nrComp (semidirectBracketCochain hbr.sesqui hbr.skew hρ.sesqui)
      (semidirectBracketCochain hbr.sesqui hbr.skew hρ.sesqui) = 0 :=
  (nrComp_cochainTwoEquiv_self_eq_zero_iff _).mpr (isLieConformalBracket_semidirectBracket hbr hρ)

end SemidirectCochain

/-- Embedding `1 ⊗ inr` from `MvPolynomial τ R ⊗[R] M` into `MvPolynomial τ R ⊗[R] (A × M)`. -/
noncomputable def inrAMMap (R A M : Type*) [CommRing R]
    [AddCommGroup A] [Module R A] [Module R[X] A] [IsScalarTower R R[X] A]
    [AddCommGroup M] [Module R M] [Module R[X] M] [IsScalarTower R R[X] M] (τ : Type*) :
    (MvPolynomial τ R ⊗[R] M) →ₗ[R] (MvPolynomial τ R ⊗[R] (A × M)) :=
  TensorProduct.map LinearMap.id ((LinearMap.inr R[X] A M).restrictScalars R)

/-- Evaluation of `LieConformal.inrAMMap` on a pure tensor. -/
@[simp] theorem inrAMMap_tmul (R A M : Type*) [CommRing R]
    [AddCommGroup A] [Module R A] [Module R[X] A] [IsScalarTower R R[X] A]
    [AddCommGroup M] [Module R M] [Module R[X] M] [IsScalarTower R R[X] M]
    {τ : Type*} (q : MvPolynomial τ R) (m : M) :
    inrAMMap R A M τ (q ⊗ₜ[R] m) = q ⊗ₜ[R] (0, m) := by rfl

private noncomputable def fstAMMap (R A M : Type*) [CommRing R]
    [AddCommGroup A] [Module R A] [Module R[X] A] [IsScalarTower R R[X] A]
    [AddCommGroup M] [Module R M] [Module R[X] M] [IsScalarTower R R[X] M] (τ : Type*) :
    (MvPolynomial τ R ⊗[R] (A × M)) →ₗ[R] (MvPolynomial τ R ⊗[R] A) :=
  TensorProduct.map LinearMap.id ((LinearMap.fst R[X] A M).restrictScalars R)

/-! ### 3. The BKV differentials `bkvDiffZero`, `bkvDiff`, formulas, and `d² = 0` -/

section BKVDifferentials

variable {R A M : Type*} [CommRing R]
  [AddCommGroup A] [Module R A] [Module R[X] A] [IsScalarTower R R[X] A]
  [AddCommGroup M] [Module R M] [Module R[X] M] [IsScalarTower R R[X] M]

/-- Raw degree-`0` map sending `m : M` to the `R[∂]`-linear map `a ↦ ρ(a)_{-∂} m` (`k = 1`). -/
private noncomputable def bkvDiffZeroRaw (ρ : A →ₗ[R] M →ₗ[R] (R[X] ⊗[R] M))
    (hρ : IsConformalSesquilinear ρ) (m : M) : A →ₗ[R[X]] M where
  toFun a := evalNegPartial R M (ρ a m)
  map_add' a₁ a₂ := by simp [map_add]
  map_smul' p a := by
    simp only [RingHom.id_apply]
    induction p using Polynomial.induction_on with
    | C r => simp [Polynomial.C_eq_algebraMap, algebraMap_smul]
    | add p₁ p₂ h₁ h₂ => simp [add_smul, h₁, h₂]
    | monomial _ _ ih =>
      rw [pow_succ, ← mul_assoc, mul_comm _ Polynomial.X, mul_smul, ← partialOp_apply,
        hρ.map_partial_left, neg_smul, map_neg, evalNegPartial_smul_X, neg_neg, ih,
        partialOp_apply, ← mul_smul]

private lemma bkvDiffZeroRaw_partial (ρ : A →ₗ[R] M →ₗ[R] (R[X] ⊗[R] M))
    (hρ : IsConformalSesquilinear ρ) (m : M) :
    bkvDiffZeroRaw ρ hρ (partialOp R M m) = 0 := by
  ext a
  simp only [bkvDiffZeroRaw, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply]
  rw [hρ.map_partial_right, map_add, evalNegPartial_partial, evalNegPartial_smul_X, add_neg_cancel]

/-- Degree-`0` BKV differential `d₀ : CochainZero R M →ₗ[R] Cochain R A M 1`, sending
`m̄ = CochainZero.mk R M m` to `(cochainOneEquiv R A M).symm (a ↦ ρ(a)_{-∂} m)`. -/
noncomputable def bkvDiffZero {ρ : A →ₗ[R] M →ₗ[R] (R[X] ⊗[R] M)}
    (hρ : IsConformalSesquilinear ρ) :
    CochainZero R M →ₗ[R] Cochain R A M 1 :=
  CochainZero.lift R M
    { toFun := fun m ↦ (cochainOneEquiv R A M).symm (bkvDiffZeroRaw ρ hρ m)
      map_add' := fun m₁ m₂ ↦ by
        rw [← LinearEquiv.map_add]; congr 1; ext a; simp [bkvDiffZeroRaw, map_add]
      map_smul' := fun r m ↦ by
        rw [← LinearEquiv.map_smul]; congr 1; ext a; simp [bkvDiffZeroRaw, map_smul] }
    (fun m ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, bkvDiffZeroRaw_partial ρ hρ m, map_zero])

/-- Definitional characterization of `LieConformal.bkvDiffZero` on `CochainZero.mk R M m`. -/
theorem bkvDiffZero_def {ρ : A →ₗ[R] M →ₗ[R] (R[X] ⊗[R] M)}
    (hρ : IsConformalSesquilinear ρ) (m : M) (a : A) :
    cochainOneEquiv R A M (bkvDiffZero hρ (CochainZero.mk R M m)) a =
      evalNegPartial R M (ρ a m) := by
  unfold bkvDiffZero; rw [CochainZero.lift_mk]; simp [bkvDiffZeroRaw]

/-- Evaluation of `LieConformal.bkvDiffZero` on `CochainZero.mk R M m` at `a : A`. -/
theorem bkvDiffZero_mk {ρ : A →ₗ[R] M →ₗ[R] (R[X] ⊗[R] M)}
    (hρ : IsConformalSesquilinear ρ) (m : M) (a : A) :
    cochainOneEquiv R A M (bkvDiffZero hρ (CochainZero.mk R M m)) a =
      evalNegPartial R M (ρ a m) := bkvDiffZero_def hρ m a

/-- Explicit pointwise evaluation `(bkvDiffZero hρ (CochainZero.mk R M m)) a =
1 ⊗ₜ evalNegPartial R M (ρ (a 0) m)`. -/
@[simp] theorem bkvDiffZero_mk_apply {ρ : A →ₗ[R] M →ₗ[R] (R[X] ⊗[R] M)}
    (hρ : IsConformalSesquilinear ρ) (m : M) (a : Fin 1 → A) :
    bkvDiffZero hρ (CochainZero.mk R M m) a =
      (1 : MvPolynomial (Fin 0) R) ⊗ₜ[R] evalNegPartial R M (ρ (a 0) m) := by
  unfold bkvDiffZero; rw [CochainZero.lift_mk]; simp [cochainOneEquiv_symm_apply, bkvDiffZeroRaw]

/-- Positive-degree BKV differential `d_k : Cochain R A M k →ₗ[R] Cochain R A M (k + 1)` defined
by `d_k f = (-1)^(k - 1) [π_⋈, f̂]_NR` projected back via `semidirectCochainProj` for `k ≥ 1`
(and extended by `0` at `k = 0`). -/
noncomputable def bkvDiff {br : A →ₗ[R] A →ₗ[R] (R[X] ⊗[R] A)}
    {ρ : A →ₗ[R] M →ₗ[R] (R[X] ⊗[R] M)}
    (hbr_ses : IsConformalSesquilinear br) (hbr_skew : IsConformalSkew br)
    (hρ_ses : IsConformalSesquilinear ρ) (k : ℕ) :
    Cochain R A M k →ₗ[R] Cochain R A M (k + 1) :=
  if _hk : 1 ≤ k then
    { toFun := fun f ↦
        ((k : ℤ) - 1).negOnePow • (semidirectCochainProj
          (Cochain.cast (by omega : 2 + k - 1 = k + 1)
            (nrBracket (semidirectBracketCochain hbr_ses hbr_skew hρ_ses)
              (semidirectCochainLift f))) : Cochain R A M (k + 1))
      map_add' := fun _ _ ↦ by simp only [map_add, Units.smul_def, smul_add]
      map_smul' := fun r _ ↦ by
        simp only [RingHom.id_apply, map_smul, Units.smul_def, smul_comm r] }
  else 0

/-- Definitional unfolding of `LieConformal.bkvDiff` for `1 ≤ k`. -/
theorem bkvDiff_def {br : A →ₗ[R] A →ₗ[R] (R[X] ⊗[R] A)}
    {ρ : A →ₗ[R] M →ₗ[R] (R[X] ⊗[R] M)}
    (hbr_ses : IsConformalSesquilinear br) (hbr_skew : IsConformalSkew br)
    (hρ_ses : IsConformalSesquilinear ρ) {k : ℕ} (hk : 1 ≤ k) (f : Cochain R A M k) :
    bkvDiff hbr_ses hbr_skew hρ_ses k f =
      ((k : ℤ) - 1).negOnePow • (semidirectCochainProj
        (Cochain.cast (by omega : 2 + k - 1 = k + 1)
          (nrBracket (semidirectBracketCochain hbr_ses hbr_skew hρ_ses)
            (semidirectCochainLift f))) : Cochain R A M (k + 1)) := by
  simp only [bkvDiff, hk, ↓reduceDIte, LinearMap.coe_mk, AddHom.coe_mk]

/-- At `k = 0`, `LieConformal.bkvDiff` vanishes (as degree-`0` cochains in `Cochain R A M 0` are
zero). -/
@[simp] theorem bkvDiff_of_zero {br : A →ₗ[R] A →ₗ[R] (R[X] ⊗[R] A)}
    {ρ : A →ₗ[R] M →ₗ[R] (R[X] ⊗[R] M)}
    (hbr_ses : IsConformalSesquilinear br) (hbr_skew : IsConformalSkew br)
    (hρ_ses : IsConformalSesquilinear ρ) :
    bkvDiff hbr_ses hbr_skew hρ_ses 0 = 0 := by
  simp only [bkvDiff, show ¬ (1 ≤ 0) by omega, ↓reduceDIte]

private lemma rename_inrAMMap {τ₁ τ₂ : Type*} (e : τ₁ ≃ τ₂) (z : MvPolynomial τ₁ R ⊗[R] M) :
    TensorProduct.map (MvPolynomial.rename e).toLinearMap LinearMap.id (inrAMMap R A M τ₁ z) =
      inrAMMap R A M τ₂ (TensorProduct.map (MvPolynomial.rename e).toLinearMap LinearMap.id z) := by
  induction z using TensorProduct.inductionOn with
  | tmul _ _ => simp [inrAMMap]
  | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]

/-- Applying `1 ⊗ snd` after renaming `inrAMMap` recovers the renamed `MvPolynomial` map. -/
theorem snd_rename_inrAMMap {τ₁ τ₂ : Type*} (e : τ₁ ≃ τ₂) (z : MvPolynomial τ₁ R ⊗[R] M) :
    TensorProduct.map LinearMap.id ((LinearMap.snd R[X] A M).restrictScalars R)
      (TensorProduct.map (MvPolynomial.rename e).toLinearMap LinearMap.id (inrAMMap R A M τ₁ z)) =
      TensorProduct.map (MvPolynomial.rename e).toLinearMap LinearMap.id z := by
  rw [rename_inrAMMap]
  induction z using TensorProduct.inductionOn with
  | tmul _ _ => simp [inrAMMap]
  | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]

private lemma applySubstMulti_inr_left {σ₁ σ₂ τ M₁ M₂ N : Type*}
    [AddCommGroup M₁] [Module R M₁] [Module R[X] M₁] [IsScalarTower R R[X] M₁]
    [AddCommGroup M₂] [Module R M₂] [Module R[X] M₂] [IsScalarTower R R[X] M₂]
    [AddCommGroup N] [Module R N] [Module R[X] N] [IsScalarTower R R[X] N]
    (ψ₁ : MvPolynomial σ₁ R →ₐ[R] MvPolynomial (Option τ) R)
    (ψ₂ : MvPolynomial σ₂ R →ₐ[R] MvPolynomial (Option τ) R)
    (ι : M₁ →ₗ[R[X]] M₂) (j : N →ₗ[R[X]] M₂)
    (G_AM : M₂ →ₗ[R] (MvPolynomial σ₂ R ⊗[R] M₂))
    (G_M : M₁ →ₗ[R] (MvPolynomial σ₂ R ⊗[R] N))
    (hG : G_AM.comp (ι.restrictScalars R) =
      (TensorProduct.map LinearMap.id (j.restrictScalars R)).comp G_M)
    (z : MvPolynomial σ₁ R ⊗[R] M₁) :
    applySubstMulti R ψ₁ ψ₂ G_AM (TensorProduct.map LinearMap.id (ι.restrictScalars R) z) =
      TensorProduct.map LinearMap.id (j.restrictScalars R) (applySubstMulti R ψ₁ ψ₂ G_M z) := by
  induction z using TensorProduct.inductionOn with
  | tmul p m =>
    have hGm : G_AM (ι m) = TensorProduct.map LinearMap.id (j.restrictScalars R) (G_M m) :=
      LinearMap.congr_fun hG m
    rw [TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.restrictScalars_apply,
      applySubstMulti_tmul, applySubstMulti_tmul, hGm,
      ← LinearMap.comp_apply (evalSubst R M₂ ψ₂), ← evalSubst_map_right R ψ₂ j,
      LinearMap.comp_apply, actPoly_map_right]
  | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]

private lemma applySubstMulti_fst_inr {σ₁ σ₂ τ : Type*}
    (ψ₁ : MvPolynomial σ₁ R →ₐ[R] MvPolynomial (Option τ) R)
    (ψ₂ : MvPolynomial σ₂ R →ₐ[R] MvPolynomial (Option τ) R)
    (H_AM : (A × M) →ₗ[R] (MvPolynomial σ₂ R ⊗[R] (A × M)))
    (H_A : A →ₗ[R] (MvPolynomial σ₂ R ⊗[R] M))
    (hH : H_AM = (inrAMMap R A M σ₂).comp (H_A.comp ((LinearMap.fst R[X] A M).restrictScalars R)))
    (z : MvPolynomial σ₁ R ⊗[R] (A × M)) :
    applySubstMulti R ψ₁ ψ₂ H_AM z =
      inrAMMap R A M τ (applySubstMulti R ψ₁ ψ₂ H_A (fstAMMap R A M σ₁ z)) := by
  induction z using TensorProduct.inductionOn with
  | tmul p x =>
    have hHx : H_AM x = inrAMMap R A M σ₂ (H_A x.1) := by rw [hH]; rfl
    rw [applySubstMulti_tmul, hHx, inrAMMap, fstAMMap, TensorProduct.map_tmul,
      LinearMap.id_apply, LinearMap.restrictScalars_apply, LinearMap.fst_apply,
      applySubstMulti_tmul, ← LinearMap.comp_apply (evalSubst R (A × M) ψ₂),
      ← evalSubst_map_right R ψ₂ (LinearMap.inr R[X] A M), LinearMap.comp_apply,
      ← actPoly_map_right]; rfl
  | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]

private lemma prodRight_map_inr (z : R[X] ⊗[R] M) :
    TensorProduct.prodRight R R R[X] A M
      (TensorProduct.map LinearMap.id ((LinearMap.inr R[X] A M).restrictScalars R) z) =
      (0, z) := by
  induction z using TensorProduct.inductionOn with
  | tmul p m =>
    rw [TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.restrictScalars_apply,
      TensorProduct.prodRight_tmul]
    exact Prod.ext (TensorProduct.tmul_zero _ _) rfl
  | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂, Prod.mk_add_mk, add_zero]

/-- Action-term outer linear map `-((polyTensorEquivMvOne R M) ∘ flipLambda ∘ ρ a)`. -/
noncomputable def bkvActionOuterLin
    (ρ : A →ₗ[R] M →ₗ[R] (R[X] ⊗[R] M)) (a : A) :
    M →ₗ[R] (MvPolynomial (Fin 1) R ⊗[R] M) :=
  -((polyTensorEquivMvOne R M).toLinearMap.comp ((flipLambda R M).comp (ρ a)))

omit [Module R[X] A] [IsScalarTower R R[X] A] in
/-- Pointwise evaluation of `LieConformal.bkvActionOuterLin`. -/
@[simp] theorem bkvActionOuterLin_apply
    (ρ : A →ₗ[R] M →ₗ[R] (R[X] ⊗[R] M)) (a : A) (m : M) :
    bkvActionOuterLin ρ a m = -((polyTensorEquivMvOne R M) (flipLambda R M (ρ a m))) := by rfl

private lemma nrOuterLinear_semidirect_inr {k : ℕ} (hk : 1 ≤ k)
    {br : A →ₗ[R] A →ₗ[R] (R[X] ⊗[R] A)} {ρ : A →ₗ[R] M →ₗ[R] (R[X] ⊗[R] M)}
    (hbr_ses : IsConformalSesquilinear br) (hbr_skew : IsConformalSkew br)
    (hρ_ses : IsConformalSesquilinear ρ)
    (σ : Equiv.Perm (Fin (2 + k - 1))) (x : Fin (2 + k - 1) → A × M) :
    (nrOuterLinear (R := R) (by omega : 1 ≤ 2)
      (semidirectBracketCochain hbr_ses hbr_skew hρ_ses) σ x).comp
      ((LinearMap.inr R[X] A M).restrictScalars R) =
      (inrAMMap R A M (Fin 1)).comp (bkvActionOuterLin ρ (x (σ ⟨k, by omega⟩)).1) := by
  ext m
  dsimp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply]
  rw [nrOuterLinear_apply, semidirectBracketCochain, cochainTwoEquiv_symm_apply]
  change (polyTensorEquivMvOne R (A × M))
      (semidirectBracket br ρ
        (nrOuterTuple σ x (LinearMap.inr R[X] A M m) 0)
        (nrOuterTuple σ x (LinearMap.inr R[X] A M m) 1)) = _
  rw [show nrOuterTuple σ x (LinearMap.inr R[X] A M m) (0 : Fin 2) = (0, m) by
      simp [nrOuterTuple_def],
    show nrOuterTuple σ x (LinearMap.inr R[X] A M m) (1 : Fin 2) = x (σ ⟨k, by omega⟩) by
      simp [nrOuterTuple_def],
    semidirectBracket_apply, map_zero, LinearMap.zero_apply, map_zero, LinearMap.zero_apply,
    zero_sub]
  have hprod : (TensorProduct.prodRight R R R[X] A M).symm
      ((0 : R[X] ⊗[R] A), -(flipLambda R M) ((ρ (x (σ ⟨k, by omega⟩)).1) m)) =
      TensorProduct.map LinearMap.id ((LinearMap.inr R[X] A M).restrictScalars R)
        (-flipLambda R M (ρ (x (σ ⟨k, by omega⟩)).1 m)) :=
    (TensorProduct.prodRight R R R[X] A M).injective
      ((LinearEquiv.apply_symm_apply _ _).trans (prodRight_map_inr _).symm)
  rw [hprod]
  have hpoly (z : R[X] ⊗[R] M) :
      (polyTensorEquivMvOne R (A × M))
        (TensorProduct.map LinearMap.id ((LinearMap.inr R[X] A M).restrictScalars R) z) =
        inrAMMap R A M (Fin 1) ((polyTensorEquivMvOne R M) z) := by
    induction z using TensorProduct.inductionOn with
    | tmul _ _ => simp [inrAMMap, polyTensorEquivMvOne_tmul]
    | add _ _ h₁ h₂ => simp [map_add, h₁, h₂]
  rw [hpoly]; simp [bkvActionOuterLin, inrAMMap, map_neg]

/-- Bracket-term outer linear map evaluating `f` in slot `0` with remaining entries in `a`. -/
noncomputable def bkvBracketOuterLin {k : ℕ} (hk : 1 ≤ k)
    (f : Cochain R A M k) (σ : Equiv.Perm (Fin (k + 2 - 1)))
    (a : Fin (k + 2 - 1) → A) : A →ₗ[R] (MvPolynomial (Fin (k - 1)) R ⊗[R] M) where
  toFun u := f (nrOuterTuple (m := k) (n := 2) σ a u)
  map_add' u₁ u₂ := by
    simpa [nrOuterTuple_update_zero hk] using f.map_update_add (nrOuterTuple σ a 0) ⟨0, hk⟩ u₁ u₂
  map_smul' r u := by
    simpa [nrOuterTuple_update_zero hk] using f.map_update_smul (nrOuterTuple σ a 0) ⟨0, hk⟩ r u

omit [IsScalarTower R R[X] A] in
/-- Pointwise evaluation of `LieConformal.bkvBracketOuterLin`. -/
@[simp] theorem bkvBracketOuterLin_apply {k : ℕ} (hk : 1 ≤ k)
    (f : Cochain R A M k) (σ : Equiv.Perm (Fin (k + 2 - 1)))
    (a : Fin (k + 2 - 1) → A) (u : A) :
    bkvBracketOuterLin hk f σ a u = f (nrOuterTuple (m := k) (n := 2) σ a u) := by rfl

private lemma nrOuterLinear_lift {k : ℕ} (hk : 1 ≤ k) (f : Cochain R A M k)
    (σ : Equiv.Perm (Fin (k + 2 - 1))) (x : Fin (k + 2 - 1) → A × M) :
    nrOuterLinear (R := R) hk (semidirectCochainLift f) σ x =
      (inrAMMap R A M (Fin (k - 1))).comp
        ((bkvBracketOuterLin hk f σ (fun i ↦ (x i).1)).comp
          ((LinearMap.fst R[X] A M).restrictScalars R)) := by
  ext u <;>
  · dsimp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply, LinearMap.fst_apply]
    rw [nrOuterLinear_apply, semidirectCochainLift_apply, inrAMMap]; congr 1
    exact congrArg f (funext fun r ↦ by by_cases hr : r.1 = 0 <;> simp [nrOuterTuple_def, hr])

private lemma fst_semidirectBracketCochain
    {br : A →ₗ[R] A →ₗ[R] (R[X] ⊗[R] A)} {ρ : A →ₗ[R] M →ₗ[R] (R[X] ⊗[R] M)}
    (hbr_ses : IsConformalSesquilinear br) (hbr_skew : IsConformalSkew br)
    (hρ_ses : IsConformalSesquilinear ρ) (y : Fin 2 → A × M) :
    fstAMMap R A M (Fin 1) (semidirectBracketCochain hbr_ses hbr_skew hρ_ses y) =
      polyTensorEquivMvOne R A (br (y 0).1 (y 1).1) := by
  rw [semidirectBracketCochain, cochainTwoEquiv_symm_apply]
  change fstAMMap R A M (Fin 1) ((polyTensorEquivMvOne R (A × M))
    (semidirectBracket br ρ (y 0) (y 1))) = _
  rw [semidirectBracket_apply, fstAMMap]
  have hfst : ∀ w : R[X] ⊗[R] (A × M),
      TensorProduct.map LinearMap.id ((LinearMap.fst R[X] A M).restrictScalars R)
        ((polyTensorEquivMvOne R (A × M)) w) =
        polyTensorEquivMvOne R A ((TensorProduct.prodRight R R R[X] A M w).1) := fun w ↦ by
    induction w using TensorProduct.inductionOn with
    | tmul p u =>
      rw [polyTensorEquivMvOne_tmul, TensorProduct.map_tmul, LinearMap.id_apply,
        LinearMap.restrictScalars_apply, LinearMap.fst_apply, TensorProduct.prodRight_tmul,
        polyTensorEquivMvOne_tmul]
    | add _ _ h₁ h₂ => simp only [map_add, Prod.fst_add, h₁, h₂]
  rw [hfst ((TensorProduct.prodRight R R R[X] A M).symm
    (br (y 0).1 (y 1).1, ρ (y 0).1 (y 1).2 - flipLambda R M (ρ (y 1).1 (y 0).2))),
    LinearEquiv.apply_symm_apply]

/-- Decomposition of `[π_⋈, f̂]_NR` into action and bracket unshuffle sums inside `M`. -/
theorem nrBracket_semidirect_eq_lift {br : A →ₗ[R] A →ₗ[R] (R[X] ⊗[R] A)}
    {ρ : A →ₗ[R] M →ₗ[R] (R[X] ⊗[R] M)}
    (hbr_ses : IsConformalSesquilinear br) (hbr_skew : IsConformalSkew br)
    (hρ_ses : IsConformalSesquilinear ρ) {k : ℕ} (hk : 1 ≤ k) (f : Cochain R A M k)
    (x : Fin (2 + k - 1) → A × M) :
    nrBracket (semidirectBracketCochain hbr_ses hbr_skew hρ_ses) (semidirectCochainLift f) x =
      inrAMMap R A M (Fin (2 + k - 1 - 1))
        ((∑ σ ∈ Equiv.Perm.unshuffleFinset k (2 + k - 1), Equiv.Perm.sign σ •
          applySubstMulti R (nrInnerSubst R 2 k σ) (nrOuterSubst R 2 k σ)
            (bkvActionOuterLin ρ (x (σ ⟨k, by omega⟩)).1)
            (f (fun j : Fin k ↦ (x (σ ⟨j.1, by omega⟩)).1))) -
        ((k : ℤ) - 1).negOnePow • TensorProduct.map
          (MvPolynomial.rename (finCongr (congrArg (· - 1)
            (by rw [Nat.add_comm] : k + 2 - 1 = 2 + k - 1)))).toLinearMap
          LinearMap.id
          (∑ σ ∈ Equiv.Perm.unshuffleFinset 2 (k + 2 - 1), Equiv.Perm.sign σ •
            applySubstMulti R (nrInnerSubst R k 2 σ) (nrOuterSubst R k 2 σ)
              (bkvBracketOuterLin hk f σ (fun i ↦
                (x (finCongr (by rw [Nat.add_comm] : k + 2 - 1 = 2 + k - 1) i)).1))
              (polyTensorEquivMvOne R A
                (br (x (finCongr (by rw [Nat.add_comm] : k + 2 - 1 = 2 + k - 1)
                      (σ ⟨0, by omega⟩))).1
                    (x (finCongr (by rw [Nat.add_comm] : k + 2 - 1 = 2 + k - 1)
                      (σ ⟨1, by omega⟩))).1)))) := by
  have hk' : 1 ≤ k + 2 - 1 := by omega
  rw [nrBracket_apply, nrComp_def (by omega) hk, Cochain.cast_apply, nrComp_def hk (by omega)]
  have hs1 : (∑ σ ∈ Equiv.Perm.unshuffleFinset k (2 + k - 1), Equiv.Perm.sign σ •
      nrSummand (by omega : 1 ≤ 2) (semidirectBracketCochain hbr_ses hbr_skew hρ_ses)
        (semidirectCochainLift f) σ x) =
      inrAMMap R A M (Fin (2 + k - 1 - 1))
        (∑ σ ∈ Equiv.Perm.unshuffleFinset k (2 + k - 1), Equiv.Perm.sign σ •
          applySubstMulti R (nrInnerSubst R 2 k σ) (nrOuterSubst R 2 k σ)
            (bkvActionOuterLin ρ (x (σ ⟨k, by omega⟩)).1)
            (f (fun j : Fin k ↦ (x (σ ⟨j.1, by omega⟩)).1))) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [nrSummand_def, semidirectCochainLift_apply,
      applySubstMulti_inr_left _ _ (LinearMap.inr R[X] A M) (LinearMap.inr R[X] A M) _
        (bkvActionOuterLin ρ (x (σ ⟨k, by omega⟩)).1)
        (nrOuterLinear_semidirect_inr hk hbr_ses hbr_skew hρ_ses σ x) _, lm_units_smul]; rfl
  have hs2 : (∑ σ ∈ Equiv.Perm.unshuffleFinset 2 (k + 2 - 1), Equiv.Perm.sign σ •
      nrSummand hk (semidirectCochainLift f) (semidirectBracketCochain hbr_ses hbr_skew hρ_ses) σ
        (x ∘ ⇑(finCongr (by rw [Nat.add_comm] : k + 2 - 1 = 2 + k - 1)))) =
      inrAMMap R A M (Fin (k + 2 - 1 - 1))
        (∑ σ ∈ Equiv.Perm.unshuffleFinset 2 (k + 2 - 1), Equiv.Perm.sign σ •
          applySubstMulti R (nrInnerSubst R k 2 σ) (nrOuterSubst R k 2 σ)
            (bkvBracketOuterLin hk f σ (fun i ↦
              (x (finCongr (by rw [Nat.add_comm] : k + 2 - 1 = 2 + k - 1) i)).1))
            (polyTensorEquivMvOne R A
              (br (x (finCongr (by rw [Nat.add_comm] : k + 2 - 1 = 2 + k - 1)
                    (σ ⟨0, by omega⟩))).1
                  (x (finCongr (by rw [Nat.add_comm] : k + 2 - 1 = 2 + k - 1)
                    (σ ⟨1, by omega⟩))).1))) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [nrSummand_def, applySubstMulti_fst_inr _ _ _ _ (nrOuterLinear_lift hk f σ _),
      fst_semidirectBracketCochain, lm_units_smul]; rfl
  rw [hs1, hs2, rename_inrAMMap, ← lm_units_smul, ← map_sub]
  simp only [show (((2 : ℕ) : ℤ) - 1) * ((k : ℤ) - 1) = (k : ℤ) - 1 by push_cast; ring]

/-- Compatibility of `bkvDiff` with `semidirectCochainLift`:
`semidirectCochainLift (d_k f) = (-1)^(k - 1) [π_⋈, f̂]_NR` for `k ≥ 1`. -/
theorem semidirectCochainLift_bkvDiff {br : A →ₗ[R] A →ₗ[R] (R[X] ⊗[R] A)}
    {ρ : A →ₗ[R] M →ₗ[R] (R[X] ⊗[R] M)}
    (hbr_ses : IsConformalSesquilinear br) (hbr_skew : IsConformalSkew br)
    (hρ_ses : IsConformalSesquilinear ρ) {k : ℕ} (hk : 1 ≤ k) (f : Cochain R A M k) :
    semidirectCochainLift (bkvDiff hbr_ses hbr_skew hρ_ses k f) =
      ((k : ℤ) - 1).negOnePow • (Cochain.cast (by omega : 2 + k - 1 = k + 1)
        (nrBracket (semidirectBracketCochain hbr_ses hbr_skew hρ_ses)
          (semidirectCochainLift f)) : Cochain R (A × M) (A × M) (k + 1)) := by
  ext x
  rw [bkvDiff_def hbr_ses hbr_skew hρ_ses hk, lm_units_smul, Cochain.units_smul_apply,
    Cochain.units_smul_apply]
  congr 1
  rw [semidirectCochainLift_apply, semidirectCochainProj_apply, Cochain.cast_apply,
    Cochain.cast_apply]
  have ⟨z, hz, hdep⟩ : ∃ z : MvPolynomial (Fin (2 + k - 1 - 1)) R ⊗[R] M,
      nrBracket (semidirectBracketCochain hbr_ses hbr_skew hρ_ses) (semidirectCochainLift f)
        (x ∘ ⇑(finCongr (by omega : 2 + k - 1 = k + 1))) =
        inrAMMap R A M (Fin (2 + k - 1 - 1)) z ∧
      nrBracket (semidirectBracketCochain hbr_ses hbr_skew hρ_ses) (semidirectCochainLift f)
        ((fun i ↦ ((x i).1, (0 : M))) ∘ ⇑(finCongr (by omega : 2 + k - 1 = k + 1))) =
        inrAMMap R A M (Fin (2 + k - 1 - 1)) z :=
    ⟨_, nrBracket_semidirect_eq_lift hbr_ses hbr_skew hρ_ses hk f _,
      nrBracket_semidirect_eq_lift hbr_ses hbr_skew hρ_ses hk f _⟩
  rw [hz, hdep, snd_rename_inrAMMap, rename_inrAMMap]; rfl

/-- Characteristic-free `d² = 0` in positive degrees (`1 ≤ k`) over any commutative ring `R`. -/
theorem bkvDiff_comp_bkvDiff {br : A →ₗ[R] A →ₗ[R] (R[X] ⊗[R] A)}
    {ρ : A →ₗ[R] M →ₗ[R] (R[X] ⊗[R] M)} (hbr : IsLieConformalBracket br)
    (hρ : IsLieConformalModule br ρ) (k : ℕ) (f : Cochain R A M k) :
    bkvDiff hbr.sesqui hbr.skew hρ.sesqui (k + 1)
      (bkvDiff hbr.sesqui hbr.skew hρ.sesqui k f) = 0 := by
  by_cases hk : 1 ≤ k
  · apply semidirectCochainLift_injective
    have h1 := semidirectCochainLift_bkvDiff hbr.sesqui hbr.skew hρ.sesqui hk f
    have h2 := semidirectCochainLift_bkvDiff hbr.sesqui hbr.skew hρ.sesqui (by omega : 1 ≤ k + 1)
      (bkvDiff hbr.sesqui hbr.skew hρ.sesqui k f)
    rw [map_zero, h2, h1, nrBracket_units_smul_cast_right, Units.smul_def, Units.smul_def,
      map_zsmul, Cochain.cast_trans,
      nrBracket_two_self_comp_eq_zero (semidirectBracketCochain_nrComp_self hbr hρ), map_zero,
      smul_zero, smul_zero]
  · have hk0 : k = 0 := by omega
    subst hk0; rw [bkvDiff_of_zero, LinearMap.zero_apply, map_zero]


end BKVDifferentials

/-! ### 4. Adjoint coefficients: identification with `[π, f]_NR` and graded Leibniz rule -/

section AdjointBKV

variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A] [Module R[X] A]
  [IsScalarTower R R[X] A]

/-- For adjoint coefficients `(A, br)`, `bkvDiff` agrees with `(-1)^(k - 1) [π, f]_NR`. -/
theorem bkvDiff_eq_nrBracket_self {br : A →ₗ[R] A →ₗ[R] (R[X] ⊗[R] A)}
    (hbr : IsLieConformalBracket br) {k : ℕ} (hk : 1 ≤ k) (f : Cochain R A A k) :
    bkvDiff hbr.sesqui hbr.skew hbr.sesqui k f =
      ((k : ℤ) - 1).negOnePow • (Cochain.cast (by omega : 2 + k - 1 = k + 1)
        (nrBracket ((cochainTwoEquiv R A A).symm
          ⟨br, (mem_sesquiSkewBilinearSubmodule R A A).mpr
            ⟨hbr.sesqui, (isConformalSkew_iff br).mp hbr.skew⟩⟩) f) : Cochain R A A (k + 1)) := by
  let π : Cochain R A A 2 := (cochainTwoEquiv R A A).symm
    ⟨br, (mem_sesquiSkewBilinearSubmodule R A A).mpr
      ⟨hbr.sesqui, (isConformalSkew_iff br).mp hbr.skew⟩⟩
  ext a
  rw [bkvDiff_def hbr.sesqui hbr.skew hbr.sesqui hk, Cochain.units_smul_apply,
    Cochain.units_smul_apply, semidirectCochainProj_apply, Cochain.cast_apply, Cochain.cast_apply]
  congr 1
  rw [nrBracket_semidirect_eq_lift hbr.sesqui hbr.skew hbr.sesqui hk f, snd_rename_inrAMMap,
    nrBracket_apply, nrComp_def (by omega) hk, Cochain.cast_apply, nrComp_def hk (by omega),
    map_sub, map_sub, lm_units_smul, lm_units_smul]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    congr 1
    rw [nrSummand_def]
    congr 2
    ext u
    simp only [bkvActionOuterLin, LinearMap.neg_apply, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap]
    rw [nrOuterLinear_apply (n := k)]
    have h0 : (nrOuterTuple σ (a ∘ ⇑(finCongr (by omega : 2 + k - 1 = k + 1))) u (0 : Fin 2)) =
        u := by simp [nrOuterTuple_def]
    have h1 : (nrOuterTuple σ (a ∘ ⇑(finCongr (by omega : 2 + k - 1 = k + 1))) u (1 : Fin 2)) =
        a (finCongr (by omega : 2 + k - 1 = k + 1) (σ ⟨k, by omega⟩)) := by
      simp [nrOuterTuple_def]
    dsimp [π]
    rw [cochainTwoEquiv_symm_apply, h0, h1, show flipLambda R A (br (a (finCongr
        (by omega : 2 + k - 1 = k + 1) (σ ⟨k, by omega⟩))) u) =
        -br u (a (finCongr (by omega : 2 + k - 1 = k + 1) (σ ⟨k, by omega⟩))) from by
        have hsk := (isConformalSkew_iff br).mp hbr.skew u
          (a (finCongr (by omega : 2 + k - 1 = k + 1) (σ ⟨k, by omega⟩)))
        rw [hsk, neg_neg], map_neg, neg_neg]
  · change (((k : ℤ) - 1).negOnePow • _) = (((2 : ℤ) - 1) * ((k : ℤ) - 1)).negOnePow • _
    rw [show (((2 : ℤ) - 1) * ((k : ℤ) - 1)) = (k : ℤ) - 1 by ring]
    congr 3
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    congr 1
    rw [nrSummand_def]
    congr 2
    · ext u
      rw [bkvBracketOuterLin_apply, nrOuterLinear_apply (n := 2)]
      congr 1
    · dsimp [π]; rw [cochainTwoEquiv_symm_apply]; rfl

/-- Graded Leibniz rule for the adjoint BKV differential on `(C^*(A, A), [-,-]_NR)`:
`d ([f, g]_NR) = (-1)^{n - 1} [d f, g]_NR + [f, d g]_NR` (`m, n ≥ 1`). -/
theorem bkvDiff_nrBracket_leibniz {br : A →ₗ[R] A →ₗ[R] (R[X] ⊗[R] A)}
    (hbr : IsLieConformalBracket br) {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (f : Cochain R A A m) (g : Cochain R A A n) :
    bkvDiff hbr.sesqui hbr.skew hbr.sesqui (m + n - 1) (nrBracket f g) =
      ((n : ℤ) - 1).negOnePow • (Cochain.cast (by omega : (m + 1) + n - 1 = (m + n - 1) + 1)
        (nrBracket (bkvDiff hbr.sesqui hbr.skew hbr.sesqui m f) g) :
          Cochain R A A (m + n - 1 + 1)) +
      Cochain.cast (by omega : m + (n + 1) - 1 = (m + n - 1) + 1)
        (nrBracket f (bkvDiff hbr.sesqui hbr.skew hbr.sesqui n g)) := by
  let π : Cochain R A A 2 := (cochainTwoEquiv R A A).symm
    ⟨br, (mem_sesquiSkewBilinearSubmodule R A A).mpr
      ⟨hbr.sesqui, (isConformalSkew_iff br).mp hbr.skew⟩⟩
  rw [bkvDiff_eq_nrBracket_self hbr (by omega : 1 ≤ m + n - 1),
    bkvDiff_eq_nrBracket_self hbr hm f, bkvDiff_eq_nrBracket_self hbr hn g]
  have hj := nrBracket_jacobi (by omega : 1 ≤ 2) hm hn π f g
  rw [hj]
  simp only [Units.smul_def, map_add, map_zsmul, Cochain.cast_trans, nrBracket_cast_right]
  have hs1 : (↑(((m + n - 1 : ℕ) : ℤ) - 1).negOnePow : ℤ) =
      (↑((n : ℤ) - 1).negOnePow : ℤ) * (↑((m : ℤ) - 1).negOnePow : ℤ) := by
    rw [← Units.val_mul]; congr 1
    rw [show (((m + n - 1 : ℕ) : ℤ) - 1) = ((n : ℤ) - 1) + ((m : ℤ) - 1) by omega,
      Int.negOnePow_add]
  have hs2 : (↑(((m + n - 1 : ℕ) : ℤ) - 1).negOnePow : ℤ) *
      (↑((((2 : ℕ) : ℤ) - 1) * ((m : ℤ) - 1)).negOnePow : ℤ) = (↑((n : ℤ) - 1).negOnePow : ℤ) := by
    rw [← Units.val_mul, show (((2 : ℕ) : ℤ) - 1) * ((m : ℤ) - 1) = (m : ℤ) - 1 by push_cast; ring]
    congr 1
    rw [show (((m + n - 1 : ℕ) : ℤ) - 1) = ((n : ℤ) - 1) + ((m : ℤ) - 1) by omega,
      Int.negOnePow_add, mul_assoc, Int.units_mul_self, mul_one]
  rw [smul_add, ← mul_smul, hs2, hs1, mul_smul]
  simp only [LinearMap.smul_apply, map_zsmul, nrBracket_cast_left, Cochain.cast_trans]
  rfl

end AdjointBKV

end LieConformal
