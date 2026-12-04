module

public import PaperLib.Algebra.Lie.Conformal.Chom
public import Mathlib.LinearAlgebra.TensorProduct.Prod

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Lie Conformal Modules, General Conformal Algebra `gc(M)`, Duals, and Semidirect Products

This module develops the representation theory of Lie conformal algebras over an arbitrary
commutative ring `R`, building on `PaperLib.Algebra.Lie.Conformal.Basic` and
`PaperLib.Algebra.Lie.Conformal.Chom`, following Kac (*Vertex Algebras for Beginners*),
D'Andrea–Kac (1998), and De Sole–Kac (2009).

## Main declarations

* `LieConformal.cendMul`, `LieConformal.isAssocConformalMul_cendMul`, `LieConformal.gcBracket`,
  `LieConformal.isLieConformalBracket_gcBracket`, `LieConformal.evalBivar_gcBracket`:
  the associative conformal composition on `Cend R M` for finitely generated `R[∂]`-modules `M`
  and the general Lie conformal algebra `gc(M)`.
* `LieConformal.IsLieConformalModule`, `LieConformal.IsLieConformalModule.shifted_action`,
  `LieConformal.toChom`, `LieConformal.isConformalHom_toChom_iff`,
  `LieConformal.IsLieConformalModule.comp_conformalHom`,
  `LieConformal.IsLieConformalBracket.isLieConformalModule_adjoint`: modules over Lie conformal
  algebras, the shifted action identity, equivalence with conformal homomorphisms into `gc(M)`,
  pullback along conformal homomorphisms, and the adjoint module.
* `LieConformal.cendDualAction`, `LieConformal.isLieConformalModule_cendDualAction`,
  `LieConformal.dualAction`, `LieConformal.IsLieConformalModule.dualAction`,
  `LieConformal.coadjointAction`,
  `LieConformal.IsLieConformalBracket.isLieConformalModule_coadjointAction`:
  conformal dual (contragredient) and coadjoint modules for finitely generated `R[∂]`-modules.
* `LieConformal.semidirectBracket`, `LieConformal.isLieConformalBracket_semidirectBracket`:
  the semidirect product Lie conformal algebra on `A × M`.
* `LieConformal.isLieConformalModule_virasoroAdjoint`, `LieConformal.virasoroCoadjointAction`,
  `LieConformal.isLieConformalModule_virasoroCoadjoint`,
  `LieConformal.virasoroCoadjointSemidirect`,
  `LieConformal.isLieConformalBracket_virasoroCoadjointSemidirect`,
  `LieConformal.not_isLieConformalModule_virasoro_symmTestBracket`: Virasoro adjoint, coadjoint,
  and semidirect product witnesses alongside a separating negative witness.
-/

public section

open scoped Polynomial TensorProduct

namespace LieConformal

/-! ### 1. Associative multiplication on `Cend R M` and `gc(M)` -/

private lemma actPoly_comm {R τ N : Type*} [CommRing R] [AddCommGroup N] [Module R N]
    [Module R[X] N] [IsScalarTower R R[X] N] (A B : MvPolynomial (Option τ) R)
    (w : MvPolynomial τ R ⊗[R] N) :
    actPoly R τ N A (actPoly R τ N B w) = actPoly R τ N B (actPoly R τ N A w) := by
  change (actPoly R τ N A * actPoly R τ N B) w = (actPoly R τ N B * actPoly R τ N A) w
  rw [← map_mul, mul_comm A B, map_mul]

private lemma aeval_rename_some {R σ τ : Type*} [CommRing R] (f : σ → τ)
    (b : MvPolynomial σ R) (q : R[X]) :
    Polynomial.aeval (MvPolynomial.rename (R := R) f b) q =
      MvPolynomial.rename f (Polynomial.aeval b q) := by
  change (Polynomial.aeval (MvPolynomial.rename f b)) q =
    ((MvPolynomial.rename f).comp (Polynomial.aeval b)) q
  congr 1; exact Polynomial.algHom_ext (by simp)

private lemma aeval_rename_some_sub {R : Type*} [CommRing R] (p : R[X]) :
    Polynomial.aeval (MvPolynomial.X (R := R) (some (1 : Fin 2)) - MvPolynomial.X (some 0)) p =
      MvPolynomial.rename some
        (Polynomial.aeval (MvPolynomial.X (1 : Fin 2) - MvPolynomial.X 0) p) := by
  rw [← aeval_rename_some]; simp

private noncomputable def lsmulCompLift {R Q U P τ : Type*} [CommRing R]
    [AddCommGroup Q] [Module R Q] [AddCommGroup U] [Module R U] [AddCommGroup P] [Module R P]
    (g : Q →ₗ[R] MvPolynomial τ R) (L : U →ₗ[R] (MvPolynomial τ R ⊗[R] P)) :
    (Q ⊗[R] U) →ₗ[R] (MvPolynomial τ R ⊗[R] P) :=
  TensorProduct.lift
    { toFun := fun q ↦ (Algebra.lsmul R R (MvPolynomial τ R ⊗[R] P) (g q)).comp L
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by
        simp only [LinearMap.comp_apply, LinearMap.add_apply, map_add]
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by
        simp only [LinearMap.comp_apply, LinearMap.smul_apply, map_smul, RingHom.id_apply] }

@[simp] private lemma lsmulCompLift_tmul {R Q U P τ : Type*} [CommRing R]
    [AddCommGroup Q] [Module R Q] [AddCommGroup U] [Module R U] [AddCommGroup P] [Module R P]
    (g : Q →ₗ[R] MvPolynomial τ R) (L : U →ₗ[R] (MvPolynomial τ R ⊗[R] P))
    (q : Q) (u : U) : lsmulCompLift g L (q ⊗ₜ[R] u) = g q • L u := by rfl

private lemma lsmulCompLift_id_smul {R P₁ P₂ τ : Type*} [CommRing R]
    [AddCommGroup P₁] [Module R P₁] [AddCommGroup P₂] [Module R P₂]
    (L : P₁ →ₗ[R] (MvPolynomial τ R ⊗[R] P₂))
    (q : MvPolynomial τ R) (x : MvPolynomial τ R ⊗[R] P₁) :
    lsmulCompLift LinearMap.id L (q • x) = q • lsmulCompLift LinearMap.id L x := by
  induction x using TensorProduct.inductionOn with
  | tmul _ _ =>
    rw [TensorProduct.smul_tmul', smul_eq_mul, lsmulCompLift_tmul, lsmulCompLift_tmul,
      LinearMap.id_apply, LinearMap.id_apply, mul_smul]
  | add _ _ h₁ h₂ => rw [smul_add, map_add, h₁, h₂, map_add, smul_add]

private lemma algHom_comp_aeval {R A B : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [CommRing B] [Algebra R B] (φ : A →ₐ[R] B) (a : A) (p : R[X]) :
    φ (Polynomial.aeval a p) = Polynomial.aeval (φ a) p := by
  change (φ.comp (Polynomial.aeval a)) p = _
  congr 1; exact Polynomial.algHom_ext (by simp)

private lemma substLift_comp_aeval {R σ τ : Type*} [CommRing R]
    (α : MvPolynomial σ R →ₐ[R] MvPolynomial (Option τ) R) (c : MvPolynomial (Option σ) R) :
    (substLift R α).comp (Polynomial.aeval c) = Polynomial.aeval (substLift R α c) :=
  Polynomial.algHom_ext (by simp)

private lemma evalSubstPoly_aeval_rename_some_tmul {R τ N : Type*} [CommRing R]
    [AddCommGroup N] [Module R N] [Module R[X] N] [IsScalarTower R R[X] N]
    (c : MvPolynomial τ R) (q : R[X]) (n : N) :
    evalSubstPoly R N (Polynomial.aeval (MvPolynomial.rename some c)) (q ⊗ₜ[R] n) =
      Polynomial.aeval c q ⊗ₜ[R] n := by
  rw [evalSubstPoly_tmul, aeval_rename_some, actPoly_rename_some, TensorProduct.smul_tmul',
    smul_eq_mul, mul_one]

private lemma map_alg_smul {R σ τ P : Type*} [CommRing R] [AddCommGroup P] [Module R P]
    (β : MvPolynomial σ R →ₐ[R] MvPolynomial τ R)
    (q : MvPolynomial σ R) (w : MvPolynomial σ R ⊗[R] P) :
    TensorProduct.map β.toLinearMap LinearMap.id (q • w) =
      β q • TensorProduct.map β.toLinearMap LinearMap.id w := by
  induction w using TensorProduct.inductionOn with
  | tmul _ _ => simp [TensorProduct.smul_tmul', smul_eq_mul]
  | add _ _ h₁ h₂ => rw [smul_add, map_add, h₁, h₂, map_add, smul_add]

private noncomputable def bivarToTrivarAlg {R : Type*} [CommRing R]
    (c₀ c₁ : MvPolynomial (Fin 3) R) : MvPolynomial (Fin 2) R →ₐ[R] MvPolynomial (Fin 3) R :=
  MvPolynomial.aeval (fun i : Fin 2 ↦ if i = 0 then c₀ else c₁)

@[simp] private lemma bivarToTrivarAlg_X_zero {R : Type*} [CommRing R]
    (c₀ c₁ : MvPolynomial (Fin 3) R) :
    bivarToTrivarAlg c₀ c₁ (MvPolynomial.X 0) = c₀ := by simp [bivarToTrivarAlg]

@[simp] private lemma bivarToTrivarAlg_X_one {R : Type*} [CommRing R]
    (c₀ c₁ : MvPolynomial (Fin 3) R) :
    bivarToTrivarAlg c₀ c₁ (MvPolynomial.X 1) = c₁ := by simp [bivarToTrivarAlg]

private lemma bivarToTrivarAlg_aeval_zero {R : Type*} [CommRing R]
    (c₀ c₁ : MvPolynomial (Fin 3) R) (p : R[X]) :
    bivarToTrivarAlg c₀ c₁ (p.toMvPolynomial 0) = Polynomial.aeval c₀ p := by
  change bivarToTrivarAlg c₀ c₁ (Polynomial.aeval (MvPolynomial.X (0 : Fin 2)) p) = _
  rw [algHom_comp_aeval]; simp

private lemma bivarToTrivarAlg_aeval_one {R : Type*} [CommRing R]
    (c₀ c₁ : MvPolynomial (Fin 3) R) (p : R[X]) :
    bivarToTrivarAlg c₀ c₁ (p.toMvPolynomial 1) = Polynomial.aeval c₁ p := by
  change bivarToTrivarAlg c₀ c₁ (Polynomial.aeval (MvPolynomial.X (1 : Fin 2)) p) = _
  rw [algHom_comp_aeval]; simp

private lemma evalTrivar_pure_subst_lsmul {R U M P : Type*} [CommRing R]
    [AddCommGroup U] [Module R U] [AddCommGroup M] [Module R M] [Module R[X] M]
    [IsScalarTower R R[X] M] [AddCommGroup P] [Module R P] [Module R[X] P]
    [IsScalarTower R R[X] P] (a₁ a₂ : MvPolynomial (Fin 2) R)
    (F : U →ₗ[R] (R[X] ⊗[R] Chom R M P)) (x : R[X] ⊗[R] U) (v : M) :
    evalTrivar R M P
        (applySubstTwo R (Polynomial.aeval (MvPolynomial.rename some a₁))
          (Polynomial.aeval (MvPolynomial.rename some a₂)) F x) v =
      lsmulCompLift (Polynomial.aeval (MvPolynomial.rename Fin.castSucc a₁)).toLinearMap
        ((TensorProduct.map (bivarToTrivarAlg (R := R) (MvPolynomial.rename Fin.castSucc a₂)
          (MvPolynomial.X 2)).toLinearMap LinearMap.id).comp
          ((evalBivar R M P).flip v ∘ₗ F)) x := by
  rw [evalTrivar_pure_subst]
  refine LinearMap.congr_fun (TensorProduct.ext' fun p u ↦ ?_) x
  simp only [TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply,
    Algebra.lsmul_coe, lsmulCompLift_tmul, AlgHom.toLinearMap_apply, bivarToTrivarAlg]

private lemma map_alg_pure_subst_lsmul {R M P : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup P] [Module R P] [Module R[X] P]
    [IsScalarTower R R[X] P] (β : MvPolynomial (Fin 2) R →ₐ[R] MvPolynomial (Fin 3) R)
    (b₁ b₂ : MvPolynomial (Fin 2) R) (f : M →ₗ[R] (R[X] ⊗[R] P)) (z : R[X] ⊗[R] M) :
    TensorProduct.map β.toLinearMap LinearMap.id
        (applySubstTwo R (Polynomial.aeval (MvPolynomial.rename some b₁))
          (Polynomial.aeval (MvPolynomial.rename some b₂)) f z) =
      lsmulCompLift (Polynomial.aeval (β b₁)).toLinearMap
        ((evalSubstPoly R P (Polynomial.aeval (MvPolynomial.rename some (β b₂)))).comp f) z := by
  rw [map_alg_pure_subst]
  refine LinearMap.congr_fun (TensorProduct.ext' fun p u ↦ ?_) z
  simp only [TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply,
    Algebra.lsmul_coe, lsmulCompLift_tmul, AlgHom.toLinearMap_apply]

private lemma applySubstTwo_aeval_sub {R N P : Type*} [CommRing R] [AddCommGroup N] [Module R N]
    [AddCommGroup P] [Module R P] [Module R[X] P] [IsScalarTower R R[X] P]
    (f : N →ₗ[R] (R[X] ⊗[R] P)) (z : R[X] ⊗[R] N) :
    applySubstTwo R
        (Polynomial.aeval (MvPolynomial.X (some (1 : Fin 2)) - MvPolynomial.X (some 0)))
        (Polynomial.aeval (MvPolynomial.X (some (0 : Fin 2)))) f z =
      applySubstTwo R
        (Polynomial.aeval (MvPolynomial.rename some (MvPolynomial.X 1 - MvPolynomial.X 0)))
        (Polynomial.aeval (MvPolynomial.rename some (MvPolynomial.X (0 : Fin 2)))) f z := by
  simp [map_sub]

private lemma applySubstTwo_aeval_sub_flip {R N P : Type*} [CommRing R]
    [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P] [Module R[X] P]
    [IsScalarTower R R[X] P] (f : N →ₗ[R] (R[X] ⊗[R] P)) (z : R[X] ⊗[R] N) :
    applySubstTwo R (Polynomial.aeval (MvPolynomial.X (some (0 : Fin 2))))
        (Polynomial.aeval (MvPolynomial.X (some (1 : Fin 2)) - MvPolynomial.X (some 0))) f z =
      applySubstTwo R (Polynomial.aeval (MvPolynomial.rename some (MvPolynomial.X (0 : Fin 2))))
        (Polynomial.aeval
          (MvPolynomial.rename some (MvPolynomial.X 1 - MvPolynomial.X 0))) f z := by
  simp [map_sub]

section FiniteCend
variable (R M : Type*) [CommRing R]
  [AddCommGroup M] [Module R M] [Module R[X] M] [IsScalarTower R R[X] M] [Module.Finite R[X] M]

private noncomputable def cendMulRaw (f g : Cend R M) : R[X] ⊗[R] Cend R M :=
  liftBivarChom R M M
    ((applySubstTwo R
      (Polynomial.aeval (MvPolynomial.X (some (1 : Fin 2)) - MvPolynomial.X (some 0)))
      (Polynomial.aeval (MvPolynomial.X (some (0 : Fin 2)))) f.toLinearMap).comp g.toLinearMap)
    fun v ↦ chom_comp_partial_bivar R M
      (MvPolynomial.X (some (1 : Fin 2)) - MvPolynomial.X (some 0))
      (MvPolynomial.X (some (0 : Fin 2))) (sub_add_cancel _ _) f g v

private lemma evalBivar_cendMulRaw (f g : Cend R M) (v : M) :
    evalBivar R M M (cendMulRaw R M f g) v =
      applySubstTwo R
        (Polynomial.aeval (MvPolynomial.X (some (1 : Fin 2)) - MvPolynomial.X (some 0)))
        (Polynomial.aeval (MvPolynomial.X (some (0 : Fin 2)))) f.toLinearMap (g v) :=
  evalBivar_liftBivarChom R M M _ _ v

/-- Associative conformal multiplication `(f_λ g)_μ v = f_λ (g_{μ - λ} v)` on `Cend R M`
for a finitely generated `R[∂]`-module `M`. -/
noncomputable def cendMul : Cend R M →ₗ[R] Cend R M →ₗ[R] (R[X] ⊗[R] Cend R M) where
  toFun f :=
    { toFun := fun g ↦ cendMulRaw R M f g
      map_add' := fun _ _ ↦ evalBivar_injective R M M <| LinearMap.ext fun _ ↦ by
        simp only [map_add, LinearMap.add_apply, evalBivar_cendMulRaw, Chom.add_apply]
      map_smul' := fun _ _ ↦ evalBivar_injective R M M <| LinearMap.ext fun _ ↦ by
        simp only [RingHom.id_apply, map_smul, LinearMap.smul_apply, evalBivar_cendMulRaw,
          Chom.smul_orig_apply] }
  map_add' f₁ f₂ := LinearMap.ext fun g ↦ evalBivar_injective R M M <| LinearMap.ext fun v ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add,
      evalBivar_cendMulRaw]
    induction g v using TensorProduct.inductionOn with
    | tmul _ _ => simp [applySubstTwo_tmul, map_add]
    | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]; abel
  map_smul' r f := LinearMap.ext fun g ↦ evalBivar_injective R M M <| LinearMap.ext fun v ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply, LinearMap.smul_apply, map_smul,
      evalBivar_cendMulRaw]
    induction g v using TensorProduct.inductionOn with
    | tmul _ _ => simp [applySubstTwo_tmul, map_smul]
    | add _ _ h₁ h₂ => simp [map_add, smul_add, h₁, h₂]

/-- Definitional unfolding of `LieConformal.cendMul`. -/
theorem cendMul_def (f g : Cend R M) : cendMul R M f g = (cendMul R M).toFun f g := by rfl

/-- Characterizing bivariate formula `(f_λ g)_μ v = f_λ (g_{μ - λ} v)` for `cendMul R M`. -/
@[simp] theorem evalBivar_cendMul (f g : Cend R M) (v : M) :
    evalBivar R M M (cendMul R M f g) v =
      applySubstTwo R
        (Polynomial.aeval (MvPolynomial.X (some (1 : Fin 2)) - MvPolynomial.X (some 0)))
        (Polynomial.aeval (MvPolynomial.X (some (0 : Fin 2)))) f.toLinearMap (g v) :=
  evalBivar_cendMulRaw R M f g v

/-- `cendMul R M` is conformally sesquilinear. -/
theorem isConformalSesquilinear_cendMul : IsConformalSesquilinear (cendMul R M) where
  map_partial_left f g := evalBivar_injective R M M <| LinearMap.ext fun v ↦ by
    rw [evalBivar_cendMul, evalBivar_smul_poly, evalBivar_cendMul, map_neg,
      Polynomial.toMvPolynomial_X]
    induction g v using TensorProduct.inductionOn with
    | tmul q n =>
      rw [applySubstTwo_tmul, applySubstTwo_tmul]
      simp only [Chom.toLinearMap_apply, Chom.partialOp_apply_apply]
      rw [evalSubstPoly_smul, map_neg, Polynomial.aeval_X,
        map_neg, LinearMap.neg_apply, neg_smul, ← actPoly_X_some R (Fin 2) M (0 : Fin 2),
        actPoly_comm, map_neg]
    | add _ _ h₁ h₂ => simp only [map_add] at h₁ h₂ ⊢; rw [h₁, h₂, smul_add]
  map_partial_right f g := evalBivar_injective R M M <| LinearMap.ext fun v ↦ by
    rw [evalBivar_cendMul, map_add, LinearMap.add_apply, evalBivar_polyTensorPartial,
      evalBivar_smul_poly, evalBivar_cendMul, Chom.partialOp_apply_apply,
      Polynomial.toMvPolynomial_X]
    induction g v using TensorProduct.inductionOn with
    | tmul q n =>
      rw [TensorProduct.smul_tmul', smul_eq_mul, applySubstTwo_tmul, applySubstTwo_tmul,
        map_mul, Polynomial.aeval_neg, Polynomial.aeval_X, aeval_rename_some_sub,
        show -(MvPolynomial.X (R := R) (some (1 : Fin 2)) - MvPolynomial.X (some 0)) *
            MvPolynomial.rename some
              (Polynomial.aeval (MvPolynomial.X (1 : Fin 2) - MvPolynomial.X 0) q) =
          MvPolynomial.rename some (-(MvPolynomial.X (1 : Fin 2) - MvPolynomial.X 0) *
            Polynomial.aeval (MvPolynomial.X (1 : Fin 2) - MvPolynomial.X 0) q) by simp,
        actPoly_rename_some, actPoly_rename_some, smul_smul, smul_smul, ← add_smul]
      congr 1; ring
    | add _ _ h₁ h₂ => simp only [smul_add, map_add, h₁, h₂]; abel

private lemma cendMul_assoc_lhs (h : Cend R M) (v : M) (Φ : R[X] ⊗[R] Cend R M) :
    evalTrivar R M M (applyLeftAdd R ((cendMul R M).flip h) Φ) v =
      lsmulCompLift
        (Polynomial.aeval
          (MvPolynomial.X (2 : Fin 3) - MvPolynomial.X 0 - MvPolynomial.X 1)).toLinearMap
        ((TensorProduct.map
          (bivarToTrivarAlg (MvPolynomial.X (0 : Fin 3))
            (MvPolynomial.X (0 : Fin 3) + MvPolynomial.X 1)).toLinearMap
          LinearMap.id) ∘ₗ evalBivar R M M Φ) (h v) := by
  have hL : ∀ Φ' : R[X] ⊗[R] Cend R M, applyLeftAdd R ((cendMul R M).flip h) Φ' =
      applySubstTwo R (Polynomial.aeval (MvPolynomial.rename some (MvPolynomial.X (0 : Fin 2))))
        (Polynomial.aeval
          (MvPolynomial.rename some (MvPolynomial.X (0 : Fin 2) + MvPolynomial.X 1)))
        ((cendMul R M).flip h) Φ' := fun Φ' ↦ by rw [applyLeftAdd_def]; simp [map_add]
  rw [hL Φ, evalTrivar_pure_subst_lsmul]
  let βL := bivarToTrivarAlg (R := R)
    (MvPolynomial.rename Fin.castSucc (MvPolynomial.X (0 : Fin 2) + MvPolynomial.X 1))
    (MvPolynomial.X (2 : Fin 3))
  induction Φ using TensorProduct.inductionOn with
  | tmul p k =>
    simp only [lsmulCompLift_tmul, LinearMap.comp_apply, LinearMap.flip_apply,
      evalBivar_cendMul, AlgHom.toLinearMap_apply]
    rw [applySubstTwo_aeval_sub, map_alg_pure_subst_lsmul]
    have hβL1 : βL (MvPolynomial.X 1 - MvPolynomial.X 0) =
        MvPolynomial.X (2 : Fin 3) - MvPolynomial.X 0 - MvPolynomial.X 1 := by
      simp [βL, map_sub, map_add]; ring
    have hβL0 : βL (MvPolynomial.X 0) = MvPolynomial.X (0 : Fin 3) + MvPolynomial.X 1 := by
      simp [βL, map_add]
    rw [hβL1, hβL0]
    induction h v using TensorProduct.inductionOn with
    | tmul r w =>
      rw [lsmulCompLift_tmul, lsmulCompLift_tmul, LinearMap.comp_apply, LinearMap.comp_apply,
        AlgHom.toLinearMap_apply, Chom.toLinearMap_apply, evalBivar_tmul, map_alg_smul, smul_smul,
        mul_comm, MvPolynomial.rename_X Fin.castSucc,
        show (Fin.castSucc (0 : Fin 2) : Fin 3) = 0 from rfl,
        ← bivarToTrivarAlg_aeval_zero (MvPolynomial.X (0 : Fin 3))
          (MvPolynomial.X (0 : Fin 3) + MvPolynomial.X 1)]
      induction k w using TensorProduct.inductionOn with
      | tmul q z =>
        rw [evalSubstPoly_aeval_rename_some_tmul, embedSnd_tmul, TensorProduct.map_tmul,
          LinearMap.id_apply, AlgHom.toLinearMap_apply, TensorProduct.smul_tmul', smul_eq_mul,
          TensorProduct.smul_tmul', smul_eq_mul, TensorProduct.smul_tmul', smul_eq_mul,
          ← mul_assoc, bivarToTrivarAlg_aeval_one]
      | add _ _ h₁ h₂ =>
        rw [map_add, smul_add, h₁, h₂, map_add (embedSnd R M), map_add (TensorProduct.map _ _),
          smul_add, smul_add]
    | add _ _ h₁ h₂ =>
      rw [map_add (lsmulCompLift _ _), map_add (lsmulCompLift _ _), smul_add, h₁, h₂]
  | add _ _ h₁ h₂ =>
    rw [map_add, h₁, h₂, map_add (evalBivar R M M)]
    induction h v using TensorProduct.inductionOn with
    | tmul _ _ =>
      simp only [lsmulCompLift_tmul, LinearMap.comp_apply, LinearMap.add_apply, map_add, smul_add]
    | add _ _ ih₁ ih₂ => rw [map_add, map_add, map_add, ← ih₁, ← ih₂]; abel

private lemma cendMul_assoc_rhs (f : Cend R M) (v : M) (Ψ : R[X] ⊗[R] Cend R M) :
    evalTrivar R M M (applyRight₁ R (cendMul R M f) Ψ) v =
      lsmulCompLift
        (bivarToTrivarAlg (MvPolynomial.X (1 : Fin 3))
          (MvPolynomial.X (2 : Fin 3) - MvPolynomial.X 0)).toLinearMap
        ((evalSubstPoly R M
          (Polynomial.aeval (MvPolynomial.X (some (0 : Fin 3))))).comp f.toLinearMap)
        (evalBivar R M M Ψ v) := by
  have hR : ∀ Ψ' : R[X] ⊗[R] Cend R M, applyRight₁ R (cendMul R M f) Ψ' =
      applySubstTwo R (Polynomial.aeval (MvPolynomial.rename some (MvPolynomial.X (1 : Fin 2))))
        (Polynomial.aeval (MvPolynomial.rename some (MvPolynomial.X (0 : Fin 2))))
        (cendMul R M f) Ψ' := fun Ψ' ↦ by rw [applyRight₁_def]; simp
  rw [hR Ψ, evalTrivar_pure_subst_lsmul]
  let βR := bivarToTrivarAlg (R := R)
    (MvPolynomial.rename Fin.castSucc (MvPolynomial.X (0 : Fin 2))) (MvPolynomial.X (2 : Fin 3))
  induction Ψ using TensorProduct.inductionOn with
  | tmul q k =>
    simp only [lsmulCompLift_tmul, LinearMap.comp_apply, LinearMap.flip_apply,
      evalBivar_cendMul, evalBivar_tmul, AlgHom.toLinearMap_apply]
    rw [applySubstTwo_aeval_sub, map_alg_pure_subst_lsmul]
    have hβR1 : βR (MvPolynomial.X 1 - MvPolynomial.X 0) =
        MvPolynomial.X (2 : Fin 3) - MvPolynomial.X 0 := by simp [βR, map_sub]
    have hβR0 : βR (MvPolynomial.X 0) = MvPolynomial.X (0 : Fin 3) := by simp [βR]
    rw [hβR1, hβR0]
    induction k v using TensorProduct.inductionOn with
    | tmul s u =>
      rw [embedSnd_tmul, TensorProduct.smul_tmul', smul_eq_mul, lsmulCompLift_tmul,
        lsmulCompLift_tmul, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
        AlgHom.toLinearMap_apply, smul_smul, map_mul, MvPolynomial.rename_X some,
        MvPolynomial.rename_X Fin.castSucc,
        show (Fin.castSucc (1 : Fin 2) : Fin 3) = 1 from rfl,
        bivarToTrivarAlg_aeval_zero, bivarToTrivarAlg_aeval_one]; rfl
    | add _ _ h₁ h₂ =>
      rw [map_add (lsmulCompLift _ _), smul_add, h₁, h₂, map_add (embedSnd R M), smul_add,
        map_add (lsmulCompLift _ _)]
  | add _ _ h₁ h₂ => rw [map_add, map_add, LinearMap.add_apply, map_add, h₁, h₂]

/-- `cendMul R M` is an associative conformal multiplication on `Cend R M`. -/
theorem isAssocConformalMul_cendMul : IsAssocConformalMul (cendMul R M) where
  sesqui := isConformalSesquilinear_cendMul R M
  assoc f g h := evalTrivar_injective R M M <| LinearMap.ext fun v ↦ by
    rw [cendMul_assoc_lhs, cendMul_assoc_rhs, evalBivar_cendMul]
    let βM := bivarToTrivarAlg (R := R) (MvPolynomial.X (0 : Fin 3))
      (MvPolynomial.X (0 : Fin 3) + MvPolynomial.X 1)
    let βQ := bivarToTrivarAlg (R := R) (MvPolynomial.X (1 : Fin 3))
      (MvPolynomial.X (2 : Fin 3) - MvPolynomial.X 0)
    induction h v using TensorProduct.inductionOn with
    | tmul r w =>
      rw [lsmulCompLift_tmul, LinearMap.comp_apply, AlgHom.toLinearMap_apply, evalBivar_cendMul,
        applySubstTwo_tmul, applySubstTwo_aeval_sub, aeval_rename_some_sub, actPoly_rename_some,
        map_alg_pure_subst_lsmul]
      have hβM1 : βM (MvPolynomial.X 1 - MvPolynomial.X 0) = MvPolynomial.X (1 : Fin 3) := by
        simp [βM, map_sub]
      have hβM0 : βM (MvPolynomial.X 0) = MvPolynomial.X (0 : Fin 3) := by simp [βM]
      change _ = lsmulCompLift βQ.toLinearMap
        ((evalSubstPoly R M (Polynomial.aeval (MvPolynomial.X (some (0 : Fin 3))))).comp
          f.toLinearMap)
        (Polynomial.aeval (MvPolynomial.X (1 : Fin 2) - MvPolynomial.X 0) r •
          evalSubstPoly R M (Polynomial.aeval (MvPolynomial.X (some (0 : Fin 2)))) (g w))
      rw [hβM1, hβM0]
      induction g w using TensorProduct.inductionOn with
      | tmul q u =>
        rw [lsmulCompLift_tmul, evalSubstPoly_tmul, actPoly_aeval_some, TensorProduct.smul_tmul',
          smul_eq_mul, mul_one, TensorProduct.smul_tmul', smul_eq_mul, lsmulCompLift_tmul,
          LinearMap.comp_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
          AlgHom.toLinearMap_apply, MvPolynomial.rename_X some, map_mul, smul_smul,
          bivarToTrivarAlg_aeval_zero]
        congr 1; rw [algHom_comp_aeval]; simp [βQ, map_sub]
      | add _ _ h₁ h₂ =>
        rw [map_add (lsmulCompLift _ _), smul_add, h₁, h₂, map_add (evalSubstPoly _ _ _),
          smul_add, map_add (lsmulCompLift _ _)]
    | add _ _ h₁ h₂ =>
      rw [map_add (lsmulCompLift _ _), h₁, h₂, map_add (applySubstTwo _ _ _ _),
        map_add (lsmulCompLift _ _)]

/-- The general Lie conformal algebra bracket `[f_λ g] = f_λ g - (g_{-λ - ∂} f)` on `Cend R M`
for a finitely generated `R[∂]`-module `M`. -/
noncomputable def gcBracket : Cend R M →ₗ[R] Cend R M →ₗ[R] (R[X] ⊗[R] Cend R M) :=
  conformalCommutator (cendMul R M)

/-- Definitional unfolding of `LieConformal.gcBracket`. -/
theorem gcBracket_def : gcBracket R M = conformalCommutator (cendMul R M) := by rfl

/-- Evaluation of `LieConformal.gcBracket` as the conformal commutator of `cendMul`. -/
@[simp, grind =] theorem gcBracket_apply (f g : Cend R M) :
    gcBracket R M f g = cendMul R M f g - flipLambda R (Cend R M) (cendMul R M g f) := by
  rw [gcBracket_def, conformalCommutator_apply]

/-- `gcBracket R M` is a Lie conformal bracket on `Cend R M`. -/
theorem isLieConformalBracket_gcBracket : IsLieConformalBracket (gcBracket R M) :=
  IsLieConformalBracket.of_isAssocConformalMul (isAssocConformalMul_cendMul R M)

/-- Bivariate evaluation of `gcBracket R M`:
`([f_λ g])_μ v = f_λ (g_{μ - λ} v) - g_{μ - λ} (f_λ v)`. -/
theorem evalBivar_gcBracket (f g : Cend R M) (v : M) :
    evalBivar R M M (gcBracket R M f g) v =
      applySubstTwo R
        (Polynomial.aeval (MvPolynomial.X (some (1 : Fin 2)) - MvPolynomial.X (some 0)))
        (Polynomial.aeval (MvPolynomial.X (some (0 : Fin 2)))) f.toLinearMap (g v) -
      applySubstTwo R
        (Polynomial.aeval (MvPolynomial.X (some (0 : Fin 2))))
        (Polynomial.aeval (MvPolynomial.X (some (1 : Fin 2)) - MvPolynomial.X (some 0)))
        g.toLinearMap (f v) := by
  rw [gcBracket_apply, map_sub, LinearMap.sub_apply, evalBivar_cendMul, evalBivar_flipLambda,
    evalBivar_cendMul]
  congr 1
  let α : MvPolynomial (Fin 2) R →ₐ[R] MvPolynomial (Fin 2) R :=
    MvPolynomial.aeval (fun i : Fin 2 ↦
      if i = 0 then MvPolynomial.X (1 : Fin 2) - MvPolynomial.X (0 : Fin 2)
      else MvPolynomial.X (1 : Fin 2))
  induction f v using TensorProduct.inductionOn with
  | tmul p u =>
    have hp2 : Polynomial.aeval (MvPolynomial.X (R := R) (some (0 : Fin 2))) p =
        MvPolynomial.rename some (p.toMvPolynomial 0) := by
      rw [MvPolynomial.rename_toMvPolynomial]; rfl
    rw [applySubstTwo_tmul, applySubstTwo_tmul, aeval_rename_some_sub, hp2,
      actPoly_rename_some, actPoly_rename_some]
    induction g u using TensorProduct.inductionOn with
    | tmul q w =>
      rw [evalSubstPoly_tmul, evalSubstPoly_tmul, actPoly_aeval_some, aeval_rename_some_sub,
        actPoly_rename_some]
      simp only [TensorProduct.smul_tmul', smul_eq_mul, mul_one, TensorProduct.map_tmul,
        LinearMap.id_apply, AlgHom.toLinearMap_apply, map_mul]
      congr 2
      · change (α.comp (Polynomial.aeval (MvPolynomial.X (1 : Fin 2) - MvPolynomial.X 0))) p = _
        congr 1; exact Polynomial.algHom_ext (by simp [α])
      · change (α.comp (Polynomial.aeval (MvPolynomial.X (0 : Fin 2)))) q = _
        congr 1; exact Polynomial.algHom_ext (by simp [α])
    | add _ _ h₁ h₂ => simp [map_add, smul_add, h₁, h₂]
  | add _ _ h₁ h₂ => simp [map_add, h₁, h₂]

end FiniteCend

/-! ### 2. Modules over a Lie conformal algebra and equivalence with `gc(M)` -/

section LieConformalModule
variable {R A M : Type*} [CommRing R]
  [AddCommGroup A] [Module R A] [Module R[X] A] [IsScalarTower R R[X] A]
  [AddCommGroup M] [Module R M] [Module R[X] M] [IsScalarTower R R[X] M]

/-- A representation (conformal module) `(M, ρ)` of a Lie conformal algebra `(A, br)` is a
conformally sesquilinear action `ρ : A →ₗ[R] M →ₗ[R] (R[X] ⊗[R] M)` satisfying the conformal
module identity `a_λ (b_μ m) - b_μ (a_λ m) = ([a_λ b])_{λ + μ} m`. -/
structure IsLieConformalModule (br : A →ₗ[R] A →ₗ[R] (R[X] ⊗[R] A))
    (ρ : A →ₗ[R] M →ₗ[R] (R[X] ⊗[R] M)) : Prop where
  /-- Conformal sesquilinearity of `ρ`. -/
  sesqui : IsConformalSesquilinear ρ
  /-- Conformal Leibniz / module Jacobi identity. -/
  leibniz : ∀ a b : A, ∀ m : M,
    applyRight₁ R (ρ a) (ρ b m) - applyLeft₁ R (ρ b) (ρ a m) = applyLeftAdd R (ρ.flip m) (br a b)

omit [IsScalarTower R R[X] A] in
/-- Equivalence unfolding `LieConformal.IsLieConformalModule` into sesquilinearity and
the conformal Leibniz identity. -/
@[simp] theorem isLieConformalModule_iff (br : A →ₗ[R] A →ₗ[R] (R[X] ⊗[R] A))
    (ρ : A →ₗ[R] M →ₗ[R] (R[X] ⊗[R] M)) :
    IsLieConformalModule br ρ ↔
      IsConformalSesquilinear ρ ∧ ∀ a b : A, ∀ m : M,
        applyRight₁ R (ρ a) (ρ b m) - applyLeft₁ R (ρ b) (ρ a m) =
          applyLeftAdd R (ρ.flip m) (br a b) :=
  ⟨fun h ↦ ⟨h.1, h.2⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩⟩

omit [IsScalarTower R R[X] A] in
/-- Shifted conformal module identity `ρ([a_λ b])_{-∂ - μ} m = ρ(a)_λ (ρ(b)_{-∂ - μ} m) -
ρ(b)_{-∂ - λ - μ} (ρ(a)_λ m)` obtained by substituting `(λ, -∂ - λ - μ)` into `leibniz`. -/
theorem IsLieConformalModule.shifted_action {br : A →ₗ[R] A →ₗ[R] (R[X] ⊗[R] A)}
    {ρ : A →ₗ[R] M →ₗ[R] (R[X] ⊗[R] M)} (hρ : IsLieConformalModule br ρ)
    (a b : A) (m : M) :
    applySubstTwo R (Polynomial.aeval (MvPolynomial.X (some (0 : Fin 2))))
        (Polynomial.aeval (-MvPolynomial.X none - MvPolynomial.X (some (1 : Fin 2))))
        (ρ.flip m) (br a b) =
      applySubstTwo R
        (Polynomial.aeval
          (-MvPolynomial.X none - MvPolynomial.X (some (0 : Fin 2)) - MvPolynomial.X (some 1)))
        (Polynomial.aeval (MvPolynomial.X (some (0 : Fin 2)))) (ρ a) (ρ b m) -
      applySubstTwo R (Polynomial.aeval (MvPolynomial.X (some (0 : Fin 2))))
        (Polynomial.aeval
          (-MvPolynomial.X none - MvPolynomial.X (some (0 : Fin 2)) - MvPolynomial.X (some 1)))
        (ρ b) (ρ a m) := by
  let α : MvPolynomial (Fin 2) R →ₐ[R] MvPolynomial (Option (Fin 2)) R :=
    MvPolynomial.aeval (fun i : Fin 2 ↦
      if i = 0 then MvPolynomial.X (some 0)
      else -MvPolynomial.X none - MvPolynomial.X (some 0) - MvPolynomial.X (some 1))
  have h := congrArg (evalSubst R M α) (hρ.leibniz a b m).symm
  rw [applyLeftAdd_def, applyRight₁_def, applyLeft₁_def, map_sub, evalSubst_applySubstTwo,
    evalSubst_applySubstTwo, evalSubst_applySubstTwo] at h
  simp only [substLift_comp_aeval, map_add, substLift_X_some, MvPolynomial.aeval_X, α, ite_true,
    ite_false, eq_false (by decide : (1 : Fin 2) ≠ 0)] at h
  rwa [show MvPolynomial.X (R := R) (some (0 : Fin 2)) +
      (-MvPolynomial.X none - MvPolynomial.X (some 0) - MvPolynomial.X (some 1)) =
    -MvPolynomial.X none - MvPolynomial.X (some 1) by abel] at h

/-- A conformally sesquilinear action `ρ : A →ₗ[R] M →ₗ[R] (R[X] ⊗[R] M)` induces an `R[∂]`-linear
map `toChom hρ : A →ₗ[R[X]] Cend R M`. -/
noncomputable def toChom {ρ : A →ₗ[R] M →ₗ[R] (R[X] ⊗[R] M)} (hρ : IsConformalSesquilinear ρ) :
    A →ₗ[R[X]] Cend R M where
  toFun a := ⟨ρ a, hρ.map_partial_right a⟩
  map_add' a₁ a₂ := Chom.ext fun m ↦ by simp
  map_smul' p a := Chom.ext fun m ↦ by
    simp only [RingHom.id_apply, Chom.mk_apply, Chom.smul_poly_apply, hρ.map_smul_poly_left]

/-- Definitional unfolding of `LieConformal.toChom`. -/
theorem toChom_def {ρ : A →ₗ[R] M →ₗ[R] (R[X] ⊗[R] M)} (hρ : IsConformalSesquilinear ρ) (a : A) :
    toChom hρ a = ⟨ρ a, hρ.map_partial_right a⟩ := by rfl

/-- Evaluating `toChom hρ a` at `m` yields `ρ a m`. -/
@[simp, grind =] theorem toChom_apply_apply {ρ : A →ₗ[R] M →ₗ[R] (R[X] ⊗[R] M)}
    (hρ : IsConformalSesquilinear ρ) (a : A) (m : M) :
    toChom hρ a m = ρ a m := by rfl

/-- The underlying `R`-linear map of `toChom hρ a` is `ρ a`. -/
@[simp] theorem toChom_toLinearMap {ρ : A →ₗ[R] M →ₗ[R] (R[X] ⊗[R] M)}
    (hρ : IsConformalSesquilinear ρ) (a : A) :
    (toChom hρ a).toLinearMap = ρ a := by rfl

/-- For `[Module.Finite R[X] M]` and conformally sesquilinear `ρ`, `(M, ρ)` is a Lie conformal
module over `(A, br)` if and only if `toChom hρ : A →ₗ[R[X]] Cend R M` is a conformal homomorphism
from `br` to `gcBracket R M`. -/
theorem isConformalHom_toChom_iff [Module.Finite R[X] M]
    {br : A →ₗ[R] A →ₗ[R] (R[X] ⊗[R] A)} {ρ : A →ₗ[R] M →ₗ[R] (R[X] ⊗[R] M)}
    (hρ : IsConformalSesquilinear ρ) :
    IsConformalHom br (gcBracket R M) (toChom hρ) ↔ IsLieConformalModule br ρ := by
  rw [isConformalHom_iff]
  have heval_lhs (a b : A) (m : M) :
      evalBivar R M M
          (TensorProduct.map LinearMap.id ((toChom hρ).restrictScalars R) (br a b)) m =
        applySubstTwo R (Polynomial.aeval (MvPolynomial.X (some (0 : Fin 2))))
          (Polynomial.aeval (MvPolynomial.X (some (1 : Fin 2)))) (ρ.flip m) (br a b) := by
    induction br a b using TensorProduct.inductionOn with
    | tmul p c =>
      rw [TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.restrictScalars_apply,
        evalBivar_tmul, applySubstTwo_tmul, actPoly_aeval_some, LinearMap.flip_apply,
        toChom_apply_apply, embedSnd_def]
    | add _ _ h₁ h₂ => simp [map_add, h₁, h₂]
  constructor
  · intro hhom
    refine ⟨hρ, fun a b m ↦ ?_⟩
    let α : MvPolynomial (Fin 2) R →ₐ[R] MvPolynomial (Option (Fin 2)) R :=
      MvPolynomial.aeval (fun i : Fin 2 ↦
        if i = 0 then MvPolynomial.X (some 0)
        else MvPolynomial.X (some 0) + MvPolynomial.X (some 1))
    have hbiv := LinearMap.congr_fun (congrArg (evalBivar R M M) (hhom a b)) m
    rw [heval_lhs, evalBivar_gcBracket] at hbiv
    have hsub := congrArg (evalSubst R M α) hbiv.symm
    rw [map_sub, evalSubst_applySubstTwo, evalSubst_applySubstTwo,
      evalSubst_applySubstTwo] at hsub
    simp only [substLift_comp_aeval, map_sub, substLift_X_some, MvPolynomial.aeval_X, α, ite_true,
      ite_false, eq_false (by decide : (1 : Fin 2) ≠ 0), add_sub_cancel_left] at hsub
    simpa only [applyRight₁_def, applyLeft₁_def, applyLeftAdd_def, toChom_toLinearMap,
      toChom_apply_apply] using hsub
  · intro hmod a b
    refine evalBivar_injective R M M <| LinearMap.ext fun m ↦ ?_
    let α : MvPolynomial (Fin 2) R →ₐ[R] MvPolynomial (Option (Fin 2)) R :=
      MvPolynomial.aeval (fun i : Fin 2 ↦
        if i = 0 then MvPolynomial.X (some 0)
        else MvPolynomial.X (some 1) - MvPolynomial.X (some 0))
    have hsub := congrArg (evalSubst R M α) (hmod.leibniz a b m).symm
    rw [applyLeftAdd_def, applyRight₁_def, applyLeft₁_def, map_sub, evalSubst_applySubstTwo,
      evalSubst_applySubstTwo, evalSubst_applySubstTwo] at hsub
    simp only [substLift_comp_aeval, map_add, substLift_X_some, MvPolynomial.aeval_X, α, ite_true,
      ite_false, eq_false (by decide : (1 : Fin 2) ≠ 0), add_sub_cancel] at hsub
    rw [heval_lhs, evalBivar_gcBracket, toChom_toLinearMap, toChom_toLinearMap]
    exact hsub

/-- Every Lie conformal module over `(A, br)` on a finitely generated `R[∂]`-module `M` induces a
conformal homomorphism `A →ₗ[R[X]] Cend R M` into `gcBracket R M`. -/
theorem IsLieConformalModule.isConformalHom_toChom [Module.Finite R[X] M]
    {br : A →ₗ[R] A →ₗ[R] (R[X] ⊗[R] A)} {ρ : A →ₗ[R] M →ₗ[R] (R[X] ⊗[R] M)}
    (hρ : IsLieConformalModule br ρ) :
    IsConformalHom br (gcBracket R M) (toChom hρ.sesqui) :=
  (isConformalHom_toChom_iff hρ.sesqui).mpr hρ

/-- Pullback of a Lie conformal module along a conformal homomorphism `f : A →ₗ[R[X]] B`. -/
theorem IsLieConformalModule.comp_conformalHom
    {B : Type*} [AddCommGroup B] [Module R B] [Module R[X] B] [IsScalarTower R R[X] B]
    {br₁ : A →ₗ[R] A →ₗ[R] (R[X] ⊗[R] A)} {br₂ : B →ₗ[R] B →ₗ[R] (R[X] ⊗[R] B)}
    {ρ : B →ₗ[R] M →ₗ[R] (R[X] ⊗[R] M)} {f : A →ₗ[R[X]] B}
    (hρ : IsLieConformalModule br₂ ρ) (hf : IsConformalHom br₁ br₂ f) :
    IsLieConformalModule br₁ (ρ.comp (f.restrictScalars R)) where
  sesqui :=
    { map_partial_left := fun a m ↦ by
        simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply, partialOp_apply,
          f.map_smul]
        rw [← partialOp_apply (R := R) (M := B)]
        exact hρ.sesqui.map_partial_left (f a) m
      map_partial_right := fun a m ↦ hρ.sesqui.map_partial_right (f a) m }
  leibniz a b m := by
    rw [isConformalHom_iff] at hf
    have hcomp : applyLeftAdd R ((ρ.comp (f.restrictScalars R)).flip m) =
        (applyLeftAdd R (ρ.flip m)).comp
          (TensorProduct.map LinearMap.id (f.restrictScalars R)) := by
      refine TensorProduct.ext' fun p c ↦ ?_
      simp [applyLeftAdd_tmul, LinearMap.flip_apply]
    simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply]
    rw [hρ.leibniz (f a) (f b) m, ← hf a b]
    exact LinearMap.congr_fun hcomp.symm (br₁ a b)

/-- Adjoint module: every Lie conformal algebra `(A, br)` is a module over itself via `br`. -/
theorem IsLieConformalBracket.isLieConformalModule_adjoint
    {br : A →ₗ[R] A →ₗ[R] (R[X] ⊗[R] A)} (hbr : IsLieConformalBracket br) :
    IsLieConformalModule br br where
  sesqui := hbr.sesqui
  leibniz a b m := by
    have hj := hbr.jacobi; rw [isConformalJacobi_iff] at hj
    exact sub_eq_iff_eq_add.mpr (hj a b m)

end LieConformalModule

/-! ### 3. Conformal dual and coadjoint modules -/

section ConformalDualModule

private noncomputable def trivarDualComp {R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [Module R[X] M] [IsScalarTower R R[X] M]
    (c₁ c₂ : MvPolynomial (Fin 3) R) (φ : ConformalDual R M) :
    (R[X] ⊗[R] M) →ₗ[R] (MvPolynomial (Fin 3) R ⊗[R] Module.AEval' (0 : Module.End R R)) :=
  lsmulCompLift (Polynomial.aeval c₁).toLinearMap
    ((evalSubstPoly R (Module.AEval' (0 : Module.End R R))
      (Polynomial.aeval (MvPolynomial.rename (some : Fin 3 → Option (Fin 3)) c₂))).comp
      φ.toLinearMap)

@[simp] private lemma trivarDualComp_tmul {R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [Module R[X] M] [IsScalarTower R R[X] M]
    (c₁ c₂ : MvPolynomial (Fin 3) R) (φ : ConformalDual R M) (q : R[X]) (w : M) :
    trivarDualComp c₁ c₂ φ (q ⊗ₜ[R] w) =
      Polynomial.aeval c₁ q •
        evalSubstPoly R (Module.AEval' (0 : Module.End R R))
          (Polynomial.aeval (MvPolynomial.rename (some : Fin 3 → Option (Fin 3)) c₂))
          (φ w) := by rfl

private lemma cendDual_lsmul_applySubstTwo {R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [Module R[X] M] [IsScalarTower R R[X] M]
    (δ : MvPolynomial (Fin 2) R →ₐ[R] MvPolynomial (Fin 3) R)
    (b₁ b₂ : MvPolynomial (Fin 2) R) (c : MvPolynomial (Fin 3) R)
    (k : M →ₗ[R] (R[X] ⊗[R] M)) (φ : ConformalDual R M) (z : R[X] ⊗[R] M) :
    lsmulCompLift LinearMap.id
        ((evalSubstPoly R (Module.AEval' (0 : Module.End R R))
          (Polynomial.aeval (MvPolynomial.rename (some : Fin 3 → Option (Fin 3)) c))).comp
          φ.toLinearMap)
        (TensorProduct.map δ.toLinearMap LinearMap.id
          (applySubstTwo R (Polynomial.aeval (MvPolynomial.rename some b₁))
            (Polynomial.aeval (MvPolynomial.rename some b₂)) k z)) =
      lsmulCompLift (Polynomial.aeval (δ b₁)).toLinearMap
        ((trivarDualComp (δ b₂) c φ).comp k) z := by
  rw [map_alg_pure_subst_lsmul]
  induction z using TensorProduct.inductionOn with
  | tmul p u =>
    rw [lsmulCompLift_tmul, lsmulCompLift_tmul, LinearMap.comp_apply, LinearMap.comp_apply,
      AlgHom.toLinearMap_apply, lsmulCompLift_id_smul]
    congr 1
    induction k u using TensorProduct.inductionOn with
    | tmul _ _ =>
      rw [evalSubstPoly_aeval_rename_some_tmul, lsmulCompLift_tmul, LinearMap.id_apply,
        LinearMap.comp_apply, trivarDualComp_tmul]; rfl
    | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
  | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]

section CendDual
variable (R M : Type*) [CommRing R]
  [AddCommGroup M] [Module R M] [Module R[X] M] [IsScalarTower R R[X] M] [Module.Finite R[X] M]

private noncomputable def cendDualActionRaw (f : Cend R M) (φ : ConformalDual R M) :
    R[X] ⊗[R] ConformalDual R M :=
  liftBivarChom R M (Module.AEval' (0 : Module.End R R))
    (-(applySubstTwo R (Polynomial.aeval (MvPolynomial.X (some (0 : Fin 2))))
      (Polynomial.aeval (MvPolynomial.X (some (1 : Fin 2)) - MvPolynomial.X (some 0)))
      φ.toLinearMap).comp f.toLinearMap) fun v ↦ by
    simp only [LinearMap.neg_apply, LinearMap.comp_apply, Chom.toLinearMap_apply]
    rw [chom_comp_partial_bivar R M (MvPolynomial.X (some (0 : Fin 2)))
      (MvPolynomial.X (some (1 : Fin 2)) - MvPolynomial.X (some 0)) (add_sub_cancel _ _) φ f v,
      neg_add, ← map_neg, ← smul_neg]

private lemma evalBivar_cendDualActionRaw (f : Cend R M) (φ : ConformalDual R M) (v : M) :
    evalBivar R M (Module.AEval' (0 : Module.End R R)) (cendDualActionRaw R M f φ) v =
      -applySubstTwo R (Polynomial.aeval (MvPolynomial.X (some (0 : Fin 2))))
        (Polynomial.aeval (MvPolynomial.X (some (1 : Fin 2)) - MvPolynomial.X (some 0)))
        φ.toLinearMap (f v) :=
  evalBivar_liftBivarChom R M _ _ _ v

/-- The canonical action `(f_λ φ)_μ v = -φ_{μ - λ}(f_λ v)` of `Cend R M` on the conformal dual
`ConformalDual R M` for a finitely generated `R[∂]`-module `M`. -/
noncomputable def cendDualAction :
    Cend R M →ₗ[R] ConformalDual R M →ₗ[R] (R[X] ⊗[R] ConformalDual R M) where
  toFun f :=
    { toFun := fun φ ↦ cendDualActionRaw R M f φ
      map_add' := fun φ₁ φ₂ ↦ evalBivar_injective R M _ <| LinearMap.ext fun v ↦ by
        simp only [map_add, LinearMap.add_apply, evalBivar_cendDualActionRaw]
        induction f v using TensorProduct.inductionOn with
        | tmul p u =>
          simp only [applySubstTwo_tmul, Chom.toLinearMap_apply, Chom.add_apply, map_add]; abel
        | add _ _ h₁ h₂ => simp only [map_add] at h₁ h₂ ⊢; rw [neg_add, h₁, h₂]; abel
      map_smul' := fun r φ ↦ evalBivar_injective R M _ <| LinearMap.ext fun v ↦ by
        simp only [RingHom.id_apply, map_smul, LinearMap.smul_apply, evalBivar_cendDualActionRaw]
        induction f v using TensorProduct.inductionOn with
        | tmul p u =>
          simp only [applySubstTwo_tmul, Chom.toLinearMap_apply, Chom.smul_orig_apply, map_smul,
            smul_neg]
        | add _ _ h₁ h₂ =>
          simp only [map_add, neg_add, smul_add, smul_neg] at h₁ h₂ ⊢; rw [h₁, h₂] }
  map_add' f₁ f₂ := LinearMap.ext fun φ ↦ evalBivar_injective R M _ <| LinearMap.ext fun v ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add,
      evalBivar_cendDualActionRaw, Chom.add_apply, neg_add]
  map_smul' r f := LinearMap.ext fun φ ↦ evalBivar_injective R M _ <| LinearMap.ext fun v ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply, LinearMap.smul_apply, map_smul,
      evalBivar_cendDualActionRaw, Chom.smul_orig_apply, smul_neg]

/-- Definitional unfolding of `LieConformal.cendDualAction`. -/
theorem cendDualAction_def (f : Cend R M) (φ : ConformalDual R M) :
    cendDualAction R M f φ = (cendDualAction R M).toFun f φ := by rfl

/-- Characterizing bivariate formula `(f_λ φ)_μ v = -φ_{μ - λ}(f_λ v)` for
`LieConformal.cendDualAction`. -/
@[simp] theorem evalBivar_cendDualAction (f : Cend R M) (φ : ConformalDual R M) (v : M) :
    evalBivar R M (Module.AEval' (0 : Module.End R R)) (cendDualAction R M f φ) v =
      -applySubstTwo R
        (Polynomial.aeval (MvPolynomial.X (some (0 : Fin 2))))
        (Polynomial.aeval (MvPolynomial.X (some (1 : Fin 2)) - MvPolynomial.X (some 0)))
        φ.toLinearMap (f v) :=
  evalBivar_cendDualActionRaw R M f φ v

/-- `cendDualAction R M` is conformally sesquilinear. -/
theorem isConformalSesquilinear_cendDualAction :
    IsConformalSesquilinear (cendDualAction R M) where
  map_partial_left f φ := evalBivar_injective R M _ <| LinearMap.ext fun v ↦ by
    rw [evalBivar_cendDualAction, evalBivar_smul_poly, evalBivar_cendDualAction, map_neg,
      Polynomial.toMvPolynomial_X, Chom.partialOp_apply_apply, neg_smul, map_neg, neg_neg,
      neg_smul, smul_neg, neg_neg]
    induction f v using TensorProduct.inductionOn with
    | tmul q u =>
      rw [TensorProduct.smul_tmul', smul_eq_mul, applySubstTwo_tmul, applySubstTwo_tmul,
        map_mul, Polynomial.aeval_X, map_mul, mul_apply_eq_comp, actPoly_X_some]
    | add _ _ h₁ h₂ => simp only [smul_add, map_add, h₁, h₂]
  map_partial_right f φ := evalBivar_injective R M _ <| LinearMap.ext fun v ↦ by
    rw [evalBivar_cendDualAction, map_add, LinearMap.add_apply, evalBivar_polyTensorPartial,
      evalBivar_smul_poly, evalBivar_cendDualAction, Polynomial.toMvPolynomial_X]
    induction f v using TensorProduct.inductionOn with
    | tmul q u =>
      rw [applySubstTwo_tmul, applySubstTwo_tmul]
      simp only [Chom.toLinearMap_apply, Chom.partialOp_apply_apply]
      rw [evalSubstPoly_smul, map_neg, Polynomial.aeval_X, map_neg, LinearMap.neg_apply, map_neg,
        neg_neg, map_sub, LinearMap.sub_apply, map_sub,
        actPoly_comm (Polynomial.aeval (MvPolynomial.X (some (0 : Fin 2))) q),
        actPoly_comm (Polynomial.aeval (MvPolynomial.X (some (0 : Fin 2))) q),
        actPoly_X_some, actPoly_X_some, neg_smul, smul_neg, neg_neg, smul_neg]; abel
    | add _ _ h₁ h₂ => simp only [map_add, neg_add, smul_add] at h₁ h₂ ⊢; rw [h₁, h₂]; abel

private lemma evalTrivar_cendDualAction_step (a₁ a₂ : MvPolynomial (Fin 2) R)
    (f : Cend R M) (v : M) (Φ : R[X] ⊗[R] ConformalDual R M) :
    lsmulCompLift (Polynomial.aeval (MvPolynomial.rename Fin.castSucc a₁)).toLinearMap
      ((TensorProduct.map (bivarToTrivarAlg (R := R)
          (MvPolynomial.rename (Fin.castSucc : Fin 2 → Fin 3) a₂)
          (MvPolynomial.X (2 : Fin 3))).toLinearMap LinearMap.id).comp
        ((evalBivar R M _).flip v ∘ₗ cendDualAction R M f)) Φ =
      -lsmulCompLift (Polynomial.aeval (MvPolynomial.rename Fin.castSucc a₂)).toLinearMap
        ((TensorProduct.map (bivarToTrivarAlg (R := R)
            (MvPolynomial.rename (Fin.castSucc : Fin 2 → Fin 3) a₁)
            (MvPolynomial.X (2 : Fin 3) -
              MvPolynomial.rename (Fin.castSucc : Fin 2 → Fin 3) a₂)).toLinearMap
          LinearMap.id) ∘ₗ evalBivar R M _ Φ) (f v) := by
  let β := bivarToTrivarAlg (R := R) (MvPolynomial.rename (Fin.castSucc : Fin 2 → Fin 3) a₂)
    (MvPolynomial.X (2 : Fin 3))
  induction Φ using TensorProduct.inductionOn with
  | tmul q ψ =>
    simp only [lsmulCompLift_tmul, LinearMap.comp_apply, LinearMap.flip_apply,
      evalBivar_cendDualAction, AlgHom.toLinearMap_apply]
    rw [map_neg, applySubstTwo_aeval_sub_flip, map_alg_pure_subst_lsmul, smul_neg]
    congr 1
    have hβ0 : β (MvPolynomial.X 0) = MvPolynomial.rename Fin.castSucc a₂ := by simp [β]
    have hβ1 : β (MvPolynomial.X 1 - MvPolynomial.X 0) =
        MvPolynomial.X (2 : Fin 3) - MvPolynomial.rename Fin.castSucc a₂ := by simp [β, map_sub]
    rw [hβ0, hβ1]
    induction f v using TensorProduct.inductionOn with
    | tmul p w =>
      rw [lsmulCompLift_tmul, lsmulCompLift_tmul, LinearMap.comp_apply, LinearMap.comp_apply,
        AlgHom.toLinearMap_apply, evalBivar_tmul, map_alg_smul, smul_smul, mul_comm,
        ← bivarToTrivarAlg_aeval_zero (MvPolynomial.rename (Fin.castSucc : Fin 2 → Fin 3) a₁)
          (MvPolynomial.X (2 : Fin 3) - MvPolynomial.rename (Fin.castSucc : Fin 2 → Fin 3) a₂)]
      induction ψ w using TensorProduct.inductionOn with
      | tmul s y =>
        rw [evalSubstPoly_aeval_rename_some_tmul, embedSnd_tmul, TensorProduct.map_tmul,
          LinearMap.id_apply, AlgHom.toLinearMap_apply, TensorProduct.smul_tmul', smul_eq_mul,
          TensorProduct.smul_tmul', smul_eq_mul, TensorProduct.smul_tmul', smul_eq_mul,
          ← mul_assoc, bivarToTrivarAlg_aeval_one]
      | add _ _ h₁ h₂ =>
        rw [map_add, smul_add, h₁, h₂, map_add (embedSnd R _), map_add (TensorProduct.map _ _),
          smul_add, smul_add]
    | add _ _ h₁ h₂ =>
      rw [map_add (lsmulCompLift _ _), map_add (lsmulCompLift _ _), smul_add, h₁, h₂]
  | add _ _ h₁ h₂ =>
    rw [map_add, h₁, h₂, ← neg_add, map_add (evalBivar R M _)]
    congr 1
    induction f v using TensorProduct.inductionOn with
    | tmul _ _ =>
      simp only [lsmulCompLift_tmul, LinearMap.comp_apply, LinearMap.add_apply, map_add, smul_add]
    | add _ _ ih₁ ih₂ => rw [map_add, map_add, map_add, ← ih₁, ← ih₂]; abel

private lemma evalTrivar_cendDualAction_comp (a₁ a₂ : MvPolynomial (Fin 2) R)
    (f g : Cend R M) (φ : ConformalDual R M) (v : M) :
    evalTrivar R M (Module.AEval' (0 : Module.End R R))
        (applySubstTwo R (Polynomial.aeval (MvPolynomial.rename some a₁))
          (Polynomial.aeval (MvPolynomial.rename some a₂))
          (cendDualAction R M f) (cendDualAction R M g φ)) v =
      lsmulCompLift (Polynomial.aeval (MvPolynomial.rename Fin.castSucc a₂)).toLinearMap
        ((trivarDualComp (MvPolynomial.rename Fin.castSucc a₁)
          (MvPolynomial.X (2 : Fin 3) -
            MvPolynomial.rename (Fin.castSucc : Fin 2 → Fin 3) a₁ -
            MvPolynomial.rename (Fin.castSucc : Fin 2 → Fin 3) a₂)
          φ).comp g.toLinearMap) (f v) := by
  rw [evalTrivar_pure_subst_lsmul, evalTrivar_cendDualAction_step]
  let γ := bivarToTrivarAlg (R := R) (MvPolynomial.rename (Fin.castSucc : Fin 2 → Fin 3) a₁)
    (MvPolynomial.X (2 : Fin 3) - MvPolynomial.rename (Fin.castSucc : Fin 2 → Fin 3) a₂)
  induction f v using TensorProduct.inductionOn with
  | tmul p w =>
    rw [lsmulCompLift_tmul, lsmulCompLift_tmul, LinearMap.comp_apply, LinearMap.comp_apply,
      AlgHom.toLinearMap_apply, evalBivar_cendDualAction, map_neg, applySubstTwo_aeval_sub_flip,
      map_alg_pure_subst_lsmul, smul_neg, neg_neg]
    have hγ0 : γ (MvPolynomial.X 0) = MvPolynomial.rename Fin.castSucc a₁ := by simp [γ]
    have hγ1 : γ (MvPolynomial.X 1 - MvPolynomial.X 0) =
        MvPolynomial.X (2 : Fin 3) - MvPolynomial.rename (Fin.castSucc : Fin 2 → Fin 3) a₁ -
          MvPolynomial.rename (Fin.castSucc : Fin 2 → Fin 3) a₂ := by simp [γ, map_sub]; ring
    rw [hγ0, hγ1]; rfl
  | add _ _ h₁ h₂ =>
    rw [map_add (lsmulCompLift _ _), neg_add, h₁, h₂, map_add (lsmulCompLift _ _)]

private lemma evalTrivar_applyLeftAdd_cendDualAction
    (Φ : R[X] ⊗[R] Cend R M) (φ : ConformalDual R M) (v : M) :
    evalTrivar R M (Module.AEval' (0 : Module.End R R))
        (applyLeftAdd R ((cendDualAction R M).flip φ) Φ) v =
      -lsmulCompLift LinearMap.id
        ((evalSubstPoly R (Module.AEval' (0 : Module.End R R))
          (Polynomial.aeval (MvPolynomial.rename (some : Fin 3 → Option (Fin 3))
            (MvPolynomial.X (2 : Fin 3) - MvPolynomial.X 0 - MvPolynomial.X 1)))).comp
          φ.toLinearMap)
        (TensorProduct.map
          (bivarToTrivarAlg (R := R) (MvPolynomial.X (0 : Fin 3))
            (MvPolynomial.X (0 : Fin 3) + MvPolynomial.X 1)).toLinearMap
          LinearMap.id (evalBivar R M M Φ v)) := by
  have hL : ∀ Φ' : R[X] ⊗[R] Cend R M, applyLeftAdd R ((cendDualAction R M).flip φ) Φ' =
      applySubstTwo R (Polynomial.aeval (MvPolynomial.rename some (MvPolynomial.X (0 : Fin 2))))
        (Polynomial.aeval
          (MvPolynomial.rename some (MvPolynomial.X (0 : Fin 2) + MvPolynomial.X 1)))
        ((cendDualAction R M).flip φ) Φ' := fun Φ' ↦ by rw [applyLeftAdd_def]; simp [map_add]
  rw [hL Φ, evalTrivar_pure_subst_lsmul]
  let βA := bivarToTrivarAlg (R := R)
    (MvPolynomial.rename Fin.castSucc (MvPolynomial.X (0 : Fin 2) + MvPolynomial.X 1))
    (MvPolynomial.X (2 : Fin 3))
  induction Φ using TensorProduct.inductionOn with
  | tmul p h =>
    simp only [lsmulCompLift_tmul, LinearMap.comp_apply, LinearMap.flip_apply,
      evalBivar_cendDualAction, evalBivar_tmul, AlgHom.toLinearMap_apply]
    rw [map_neg, applySubstTwo_aeval_sub_flip, map_alg_pure_subst_lsmul, smul_neg, map_alg_smul,
      lsmulCompLift_id_smul]
    congr 1
    have hβA0 : βA (MvPolynomial.X 0) = MvPolynomial.X (0 : Fin 3) + MvPolynomial.X 1 := by
      simp [βA, map_add]
    have hβA1 : βA (MvPolynomial.X 1 - MvPolynomial.X 0) =
        MvPolynomial.X (2 : Fin 3) - MvPolynomial.X 0 - MvPolynomial.X 1 := by
      simp [βA, map_sub, map_add]; ring
    rw [MvPolynomial.rename_X Fin.castSucc, show (Fin.castSucc (0 : Fin 2) : Fin 3) = 0 from rfl,
      ← bivarToTrivarAlg_aeval_zero (MvPolynomial.X (0 : Fin 3))
        (MvPolynomial.X (0 : Fin 3) + MvPolynomial.X 1), hβA0, hβA1]
    congr 1
    induction h v using TensorProduct.inductionOn with
    | tmul q w =>
      rw [lsmulCompLift_tmul, embedSnd_tmul, TensorProduct.map_tmul, LinearMap.id_apply,
        AlgHom.toLinearMap_apply, lsmulCompLift_tmul, LinearMap.id_apply, LinearMap.comp_apply,
        AlgHom.toLinearMap_apply, bivarToTrivarAlg_aeval_one]
    | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
  | add _ _ h₁ h₂ =>
    rw [map_add (lsmulCompLift _ _), h₁, h₂, map_add (evalBivar R M M), LinearMap.add_apply,
      map_add (TensorProduct.map _ _), map_add (lsmulCompLift _ _), neg_add]

/-- `(ConformalDual R M, cendDualAction R M)` is a Lie conformal module over
`(Cend R M, gcBracket R M)`. -/
theorem isLieConformalModule_cendDualAction :
    IsLieConformalModule (gcBracket R M) (cendDualAction R M) where
  sesqui := isConformalSesquilinear_cendDualAction R M
  leibniz f g φ := evalTrivar_injective R M _ <| LinearMap.ext fun v ↦ by
    have hR : applyRight₁ R (cendDualAction R M f) (cendDualAction R M g φ) =
        applySubstTwo R (Polynomial.aeval (MvPolynomial.rename some (MvPolynomial.X (1 : Fin 2))))
          (Polynomial.aeval (MvPolynomial.rename some (MvPolynomial.X (0 : Fin 2))))
          (cendDualAction R M f) (cendDualAction R M g φ) := by rw [applyRight₁_def]; simp
    have hL : applyLeft₁ R (cendDualAction R M g) (cendDualAction R M f φ) =
        applySubstTwo R (Polynomial.aeval (MvPolynomial.rename some (MvPolynomial.X (0 : Fin 2))))
          (Polynomial.aeval (MvPolynomial.rename some (MvPolynomial.X (1 : Fin 2))))
          (cendDualAction R M g) (cendDualAction R M f φ) := by rw [applyLeft₁_def]; simp
    rw [map_sub, LinearMap.sub_apply, hR, hL, evalTrivar_cendDualAction_comp,
      evalTrivar_cendDualAction_comp, evalTrivar_applyLeftAdd_cendDualAction, evalBivar_gcBracket,
      map_sub (TensorProduct.map _ _), map_sub (lsmulCompLift _ _), neg_sub,
      applySubstTwo_aeval_sub, applySubstTwo_aeval_sub_flip, cendDual_lsmul_applySubstTwo,
      cendDual_lsmul_applySubstTwo]
    simp only [MvPolynomial.rename_X, Fin.castSucc_zero, Fin.castSucc_one,
      bivarToTrivarAlg_X_zero, bivarToTrivarAlg_X_one, map_sub, add_sub_cancel_left]
    rw [sub_right_comm]

end CendDual

section DualAndCoadjoint
variable {R A M : Type*} [CommRing R]
  [AddCommGroup A] [Module R A] [Module R[X] A] [IsScalarTower R R[X] A]
  [AddCommGroup M] [Module R M] [Module R[X] M] [IsScalarTower R R[X] M]

/-- The conformal dual (contragredient) action on `ConformalDual R M` induced by a conformally
sesquilinear action `ρ : A →ₗ[R] M →ₗ[R] (R[X] ⊗[R] M)` when `[Module.Finite R[X] M]`. -/
noncomputable def dualAction [Module.Finite R[X] M]
    {ρ : A →ₗ[R] M →ₗ[R] (R[X] ⊗[R] M)} (hρ : IsConformalSesquilinear ρ) :
    A →ₗ[R] ConformalDual R M →ₗ[R] (R[X] ⊗[R] ConformalDual R M) :=
  (cendDualAction R M).comp ((toChom hρ).restrictScalars R)

/-- Definitional unfolding of `LieConformal.dualAction`. -/
theorem dualAction_def [Module.Finite R[X] M]
    {ρ : A →ₗ[R] M →ₗ[R] (R[X] ⊗[R] M)} (hρ : IsConformalSesquilinear ρ) :
    dualAction hρ = (cendDualAction R M).comp ((toChom hρ).restrictScalars R) := by rfl

/-- Evaluating `LieConformal.dualAction` on `a : A` and `φ : ConformalDual R M`. -/
@[simp, grind =] theorem dualAction_apply [Module.Finite R[X] M]
    {ρ : A →ₗ[R] M →ₗ[R] (R[X] ⊗[R] M)} (hρ : IsConformalSesquilinear ρ)
    (a : A) (φ : ConformalDual R M) :
    dualAction hρ a φ = cendDualAction R M (toChom hρ a) φ := by rfl

/-- Characterizing bivariate formula `(a_λ φ)_μ m = -φ_{μ - λ}(ρ a_λ m)` for `dualAction`. -/
theorem evalBivar_dualAction [Module.Finite R[X] M]
    {ρ : A →ₗ[R] M →ₗ[R] (R[X] ⊗[R] M)} (hρ : IsConformalSesquilinear ρ)
    (a : A) (φ : ConformalDual R M) (m : M) :
    evalBivar R M (Module.AEval' (0 : Module.End R R)) (dualAction hρ a φ) m =
      -applySubstTwo R
        (Polynomial.aeval (MvPolynomial.X (some (0 : Fin 2))))
        (Polynomial.aeval (MvPolynomial.X (some (1 : Fin 2)) - MvPolynomial.X (some 0)))
        φ.toLinearMap (ρ a m) := by
  rw [dualAction_apply, evalBivar_cendDualAction, toChom_apply_apply]

/-- If `(M, ρ)` is a Lie conformal module over `(A, br)` with `[Module.Finite R[X] M]`, then
`(ConformalDual R M, dualAction hρ.sesqui)` is also a Lie conformal module over `(A, br)`. -/
theorem IsLieConformalModule.dualAction [Module.Finite R[X] M]
    {br : A →ₗ[R] A →ₗ[R] (R[X] ⊗[R] A)} {ρ : A →ₗ[R] M →ₗ[R] (R[X] ⊗[R] M)}
    (hρ : IsLieConformalModule br ρ) :
    IsLieConformalModule br (LieConformal.dualAction hρ.sesqui) :=
  (isLieConformalModule_cendDualAction R M).comp_conformalHom hρ.isConformalHom_toChom

/-- The conformal coadjoint action on `ConformalDual R A` associated to a conformally sesquilinear
bracket `br` on a finitely generated `R[∂]`-module `A`. -/
noncomputable def coadjointAction [Module.Finite R[X] A]
    {br : A →ₗ[R] A →ₗ[R] (R[X] ⊗[R] A)} (hbr : IsConformalSesquilinear br) :
    A →ₗ[R] ConformalDual R A →ₗ[R] (R[X] ⊗[R] ConformalDual R A) :=
  LieConformal.dualAction hbr

/-- Definitional unfolding of `LieConformal.coadjointAction`. -/
theorem coadjointAction_def [Module.Finite R[X] A]
    {br : A →ₗ[R] A →ₗ[R] (R[X] ⊗[R] A)} (hbr : IsConformalSesquilinear br) :
    coadjointAction hbr = LieConformal.dualAction hbr := by rfl

/-- Evaluating `LieConformal.coadjointAction` on `a : A` and `φ : ConformalDual R A`. -/
@[simp, grind =] theorem coadjointAction_apply [Module.Finite R[X] A]
    {br : A →ₗ[R] A →ₗ[R] (R[X] ⊗[R] A)} (hbr : IsConformalSesquilinear br)
    (a : A) (φ : ConformalDual R A) :
    coadjointAction hbr a φ = LieConformal.dualAction hbr a φ := by rfl

/-- Characterizing bivariate formula for `coadjointAction`. -/
theorem evalBivar_coadjointAction [Module.Finite R[X] A]
    {br : A →ₗ[R] A →ₗ[R] (R[X] ⊗[R] A)} (hbr : IsConformalSesquilinear br)
    (a : A) (φ : ConformalDual R A) (b : A) :
    evalBivar R A (Module.AEval' (0 : Module.End R R)) (coadjointAction hbr a φ) b =
      -applySubstTwo R
        (Polynomial.aeval (MvPolynomial.X (some (0 : Fin 2))))
        (Polynomial.aeval (MvPolynomial.X (some (1 : Fin 2)) - MvPolynomial.X (some 0)))
        φ.toLinearMap (br a b) :=
  evalBivar_dualAction hbr a φ b

/-- Coadjoint module: if `(A, br)` is a Lie conformal algebra with `[Module.Finite R[X] A]`, then
`(ConformalDual R A, coadjointAction hbr.sesqui)` is a Lie conformal module over `(A, br)`. -/
theorem IsLieConformalBracket.isLieConformalModule_coadjointAction [Module.Finite R[X] A]
    {br : A →ₗ[R] A →ₗ[R] (R[X] ⊗[R] A)} (hbr : IsLieConformalBracket br) :
    IsLieConformalModule br (coadjointAction hbr.sesqui) :=
  hbr.isLieConformalModule_adjoint.dualAction

end DualAndCoadjoint

end ConformalDualModule

/-! ### 4. Semidirect product of a Lie conformal algebra and a module -/

private lemma map_applySubstTwo {R D B C : Type*} [CommRing R] [AddCommGroup D] [Module R D]
    [AddCommGroup B] [Module R B] [Module R[X] B] [IsScalarTower R R[X] B]
    [AddCommGroup C] [Module R C] [Module R[X] C] [IsScalarTower R R[X] C]
    (ψ₁ ψ₂ : R[X] →ₐ[R] MvPolynomial (Option (Fin 2)) R)
    (g : D →ₗ[R] (R[X] ⊗[R] B)) (π : B →ₗ[R[X]] C) (x : R[X] ⊗[R] D) :
    TensorProduct.map LinearMap.id (π.restrictScalars R) (applySubstTwo R ψ₁ ψ₂ g x) =
      applySubstTwo R ψ₁ ψ₂
        ((TensorProduct.map LinearMap.id (π.restrictScalars R)).comp g) x := by
  induction x using TensorProduct.inductionOn with
  | tmul _ d =>
    have h := LinearMap.congr_fun (evalSubstPoly_map_right R ψ₂ π) (g d)
    simp only [LinearMap.comp_apply] at h
    rw [applySubstTwo_tmul, applySubstTwo_tmul, actPoly_map_right, h, LinearMap.comp_apply]
  | add _ _ h₁ h₂ => simp [map_add, h₁, h₂]

private lemma applySubstTwo_sub_fun {R B C : Type*} [CommRing R] [AddCommGroup B] [Module R B]
    [AddCommGroup C] [Module R C] [Module R[X] C] [IsScalarTower R R[X] C]
    (ψ₁ ψ₂ : R[X] →ₐ[R] MvPolynomial (Option (Fin 2)) R)
    (f₁ f₂ : B →ₗ[R] (R[X] ⊗[R] C)) (x : R[X] ⊗[R] B) :
    applySubstTwo R ψ₁ ψ₂ (f₁ - f₂) x =
      applySubstTwo R ψ₁ ψ₂ f₁ x - applySubstTwo R ψ₁ ψ₂ f₂ x := by
  induction x using TensorProduct.inductionOn with
  | tmul _ _ => simp [applySubstTwo_tmul, map_sub]
  | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]; abel

private lemma applySubstTwo_comp_flipLambda {R B C : Type*} [CommRing R]
    [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C] [Module R[X] C]
    [IsScalarTower R R[X] C] (ψ₁ ψ₂ : R[X] →ₐ[R] MvPolynomial (Option (Fin 2)) R)
    (g : B →ₗ[R] (R[X] ⊗[R] C)) (x : R[X] ⊗[R] B) :
    applySubstTwo R ψ₁ ψ₂ ((flipLambda R C).comp g) x =
      applySubstTwo R ψ₁ (Polynomial.aeval (-ψ₂ Polynomial.X - MvPolynomial.X none)) g x := by
  induction x using TensorProduct.inductionOn with
  | tmul _ _ =>
    rw [applySubstTwo_tmul, LinearMap.comp_apply, ← LinearMap.comp_apply (evalSubstPoly R C ψ₂),
      flipLambda_def, evalSubstPoly_comp_evalSubstOne, applySubstTwo_tmul]
    congr 3; exact Polynomial.algHom_ext (by simp)
  | add _ _ h₁ h₂ => simp [map_add, h₁, h₂]

section SemidirectProduct

section SemidirectDef
variable {R A M : Type*} [CommRing R] [AddCommGroup A] [Module R A]
  [AddCommGroup M] [Module R M] [Module R[X] M] [IsScalarTower R R[X] M]

/-- The semidirect product `λ`-bracket on `A × M` associated to `br` and `ρ`:
`[(a, m)_λ (b, n)] = ([a_λ b], ρ(a)_λ n - ρ(b)_{-λ - ∂} m)`. -/
noncomputable def semidirectBracket
    (br : A →ₗ[R] A →ₗ[R] (R[X] ⊗[R] A)) (ρ : A →ₗ[R] M →ₗ[R] (R[X] ⊗[R] M)) :
    (A × M) →ₗ[R] (A × M) →ₗ[R] (R[X] ⊗[R] (A × M)) where
  toFun x :=
    { toFun := fun y ↦
        (TensorProduct.prodRight R R R[X] A M).symm
          (br x.1 y.1, ρ x.1 y.2 - flipLambda R M (ρ y.1 x.2))
      map_add' := fun _ _ ↦ by rw [← map_add]; congr 1; ext <;> simp [map_add]; abel
      map_smul' := fun _ _ ↦ by
        simp only [RingHom.id_apply, ← map_smul]; congr 1; ext <;> simp [map_smul, smul_sub] }
  map_add' _ _ := LinearMap.ext fun _ ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, ← map_add]
    congr 1; ext <;> simp [map_add]; abel
  map_smul' _ _ := LinearMap.ext fun _ ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply, LinearMap.smul_apply,
      ← map_smul]
    congr 1; ext <;> simp [map_smul, smul_sub]

/-- Definitional unfolding of `LieConformal.semidirectBracket`. -/
theorem semidirectBracket_def
    (br : A →ₗ[R] A →ₗ[R] (R[X] ⊗[R] A)) (ρ : A →ₗ[R] M →ₗ[R] (R[X] ⊗[R] M)) :
    semidirectBracket br ρ = (semidirectBracket br ρ).toFun := by rfl

/-- Evaluation of `LieConformal.semidirectBracket` on pairs `x y : A × M`. -/
@[simp, grind =] theorem semidirectBracket_apply
    (br : A →ₗ[R] A →ₗ[R] (R[X] ⊗[R] A)) (ρ : A →ₗ[R] M →ₗ[R] (R[X] ⊗[R] M))
    (x y : A × M) :
    semidirectBracket br ρ x y =
      (TensorProduct.prodRight R R R[X] A M).symm
        (br x.1 y.1, ρ x.1 y.2 - flipLambda R M (ρ y.1 x.2)) := by rfl

omit [Module R[X] M] [IsScalarTower R R[X] M] in
private lemma prodRight_smul_poly (q : R[X]) (z : R[X] ⊗[R] (A × M)) :
    TensorProduct.prodRight R R R[X] A M (q • z) =
      (q • (TensorProduct.prodRight R R R[X] A M z).1,
        q • (TensorProduct.prodRight R R R[X] A M z).2) := by
  induction z using TensorProduct.inductionOn with
  | tmul _ _ => simp [TensorProduct.smul_tmul']
  | add _ _ h₁ h₂ => simp [smul_add, map_add, h₁, h₂]

end SemidirectDef

section SemidirectProps
variable {R A M : Type*} [CommRing R]
  [AddCommGroup A] [Module R A] [Module R[X] A] [IsScalarTower R R[X] A]
  [AddCommGroup M] [Module R M] [Module R[X] M] [IsScalarTower R R[X] M]

private lemma prodRight_fst_eq_map (P₁ : Type*) [AddCommGroup P₁] [Module R P₁]
    (z : P₁ ⊗[R] (A × M)) :
    (TensorProduct.prodRight R R P₁ A M z).1 =
      TensorProduct.map LinearMap.id ((LinearMap.fst R[X] A M).restrictScalars R) z := by
  induction z using TensorProduct.inductionOn with
  | tmul _ _ => simp
  | add _ _ h₁ h₂ => simp [h₁, h₂]

private lemma prodRight_snd_eq_map (P₁ : Type*) [AddCommGroup P₁] [Module R P₁]
    (z : P₁ ⊗[R] (A × M)) :
    (TensorProduct.prodRight R R P₁ A M z).2 =
      TensorProduct.map LinearMap.id ((LinearMap.snd R[X] A M).restrictScalars R) z := by
  induction z using TensorProduct.inductionOn with
  | tmul _ _ => simp
  | add _ _ h₁ h₂ => simp [h₁, h₂]

private lemma prodRight_polyTensorPartial (z : R[X] ⊗[R] (A × M)) :
    TensorProduct.prodRight R R R[X] A M (polyTensorPartial R (A × M) z) =
      (polyTensorPartial R A (TensorProduct.prodRight R R R[X] A M z).1,
        polyTensorPartial R M (TensorProduct.prodRight R R R[X] A M z).2) := by
  induction z using TensorProduct.inductionOn with
  | tmul _ _ =>
    simp only [polyTensorPartial_tmul, TensorProduct.prodRight_tmul, partialOp_apply]; rfl
  | add _ _ h₁ h₂ => simp [map_add, h₁, h₂]

private lemma prodRight_flipLambda (z : R[X] ⊗[R] (A × M)) :
    TensorProduct.prodRight R R R[X] A M (flipLambda R (A × M) z) =
      (flipLambda R A (TensorProduct.prodRight R R R[X] A M z).1,
        flipLambda R M (TensorProduct.prodRight R R R[X] A M z).2) := by
  ext
  · rw [prodRight_fst_eq_map, flipLambda_map_right, ← prodRight_fst_eq_map]
  · rw [prodRight_snd_eq_map, flipLambda_map_right, ← prodRight_snd_eq_map]

/-- The semidirect product bracket is conformally sesquilinear whenever `br` and `ρ` are. -/
theorem isConformalSesquilinear_semidirectBracket
    {br : A →ₗ[R] A →ₗ[R] (R[X] ⊗[R] A)} {ρ : A →ₗ[R] M →ₗ[R] (R[X] ⊗[R] M)}
    (hbr : IsConformalSesquilinear br) (hρ : IsConformalSesquilinear ρ) :
    IsConformalSesquilinear (semidirectBracket br ρ) where
  map_partial_left x y := (TensorProduct.prodRight R R R[X] A M).injective <| by
    have hpx : partialOp R (A × M) x = (partialOp R A x.1, partialOp R M x.2) :=
      Prod.ext (by simp [partialOp_apply]) (by simp [partialOp_apply])
    rw [semidirectBracket_apply, hpx, LinearEquiv.apply_symm_apply, prodRight_smul_poly,
      semidirectBracket_apply, LinearEquiv.apply_symm_apply, hbr.map_partial_left,
      hρ.map_partial_left, hρ.flipLambda_right_sesqui, smul_sub]
  map_partial_right x y := (TensorProduct.prodRight R R R[X] A M).injective <| by
    have hpy : partialOp R (A × M) y = (partialOp R A y.1, partialOp R M y.2) :=
      Prod.ext (by simp [partialOp_apply]) (by simp [partialOp_apply])
    rw [semidirectBracket_apply, hpy, LinearEquiv.apply_symm_apply, map_add,
      prodRight_polyTensorPartial, prodRight_smul_poly, semidirectBracket_apply,
      LinearEquiv.apply_symm_apply, hbr.map_partial_right, hρ.map_partial_right,
      hρ.flipLambda_left_sesqui]
    ext <;> simp only [Prod.fst_add, Prod.snd_add, map_sub, smul_sub]
    abel

/-- The semidirect product bracket is conformally skew-symmetric whenever `br` is. -/
theorem isConformalSkew_semidirectBracket
    {br : A →ₗ[R] A →ₗ[R] (R[X] ⊗[R] A)} (ρ : A →ₗ[R] M →ₗ[R] (R[X] ⊗[R] M))
    (hbr : IsConformalSkew br) :
    IsConformalSkew (semidirectBracket br ρ) := (isConformalSkew_iff _).mpr fun x y ↦
  (TensorProduct.prodRight R R R[X] A M).injective <| by
    rw [semidirectBracket_apply, LinearEquiv.apply_symm_apply, map_neg, prodRight_flipLambda,
      semidirectBracket_apply, LinearEquiv.apply_symm_apply]
    ext
    · rw [isConformalSkew_iff] at hbr; exact hbr x.1 y.1
    · simp only [Prod.snd_neg, map_sub, flipLambda_flipLambda, neg_sub]

private lemma applySubstTwo_comp_fst {C : Type*} [AddCommGroup C] [Module R C]
    [Module R[X] C] [IsScalarTower R R[X] C]
    (ψ₁ ψ₂ : R[X] →ₐ[R] MvPolynomial (Option (Fin 2)) R)
    (h : A →ₗ[R] (R[X] ⊗[R] C)) (x : R[X] ⊗[R] (A × M)) :
    applySubstTwo R ψ₁ ψ₂ (h.comp ((LinearMap.fst R[X] A M).restrictScalars R)) x =
      applySubstTwo R ψ₁ ψ₂ h (TensorProduct.prodRight R R R[X] A M x).1 := by
  induction x using TensorProduct.inductionOn with
  | tmul _ _ => simp [applySubstTwo_tmul]
  | add _ _ h₁ h₂ => simp [map_add, h₁, h₂]

private lemma applySubstTwo_comp_snd {C : Type*} [AddCommGroup C] [Module R C]
    [Module R[X] C] [IsScalarTower R R[X] C]
    (ψ₁ ψ₂ : R[X] →ₐ[R] MvPolynomial (Option (Fin 2)) R)
    (h : M →ₗ[R] (R[X] ⊗[R] C)) (x : R[X] ⊗[R] (A × M)) :
    applySubstTwo R ψ₁ ψ₂ (h.comp ((LinearMap.snd R[X] A M).restrictScalars R)) x =
      applySubstTwo R ψ₁ ψ₂ h (TensorProduct.prodRight R R R[X] A M x).2 := by
  induction x using TensorProduct.inductionOn with
  | tmul _ _ => simp [applySubstTwo_tmul]
  | add _ _ h₁ h₂ => simp [map_add, h₁, h₂]

/-- Semidirect product: `(A × M, semidirectBracket br ρ)` is a Lie conformal algebra whenever
`(A, br)` is a Lie conformal algebra and `(M, ρ)` is a Lie conformal module over `(A, br)`. -/
theorem isLieConformalBracket_semidirectBracket
    {br : A →ₗ[R] A →ₗ[R] (R[X] ⊗[R] A)} {ρ : A →ₗ[R] M →ₗ[R] (R[X] ⊗[R] M)}
    (hbr : IsLieConformalBracket br) (hρ : IsLieConformalModule br ρ) :
    IsLieConformalBracket (semidirectBracket br ρ) := by
  refine ⟨isConformalSesquilinear_semidirectBracket hbr.sesqui hρ.sesqui,
    isConformalSkew_semidirectBracket ρ hbr.skew, (isConformalJacobi_iff _).mpr fun x y z ↦ ?_⟩
  rcases x with ⟨a, m⟩; rcases y with ⟨b, n⟩; rcases z with ⟨c, k⟩
  let s := semidirectBracket br ρ
  apply (TensorProduct.prodRight R R (MvPolynomial (Fin 2) R) A M).injective
  have hfst_comp (u : A × M) :
      (TensorProduct.map LinearMap.id ((LinearMap.fst R[X] A M).restrictScalars R)).comp
        (s u) = (br u.1).comp ((LinearMap.fst R[X] A M).restrictScalars R) := by
    ext v <;> simp [s, ← prodRight_fst_eq_map]
  have hfst_flip (u : A × M) :
      (TensorProduct.map LinearMap.id ((LinearMap.fst R[X] A M).restrictScalars R)).comp
        (s.flip u) = (br.flip u.1).comp ((LinearMap.fst R[X] A M).restrictScalars R) := by
    ext v <;> simp [s, ← prodRight_fst_eq_map]
  have hsnd_comp (u : A × M) :
      (TensorProduct.map LinearMap.id ((LinearMap.snd R[X] A M).restrictScalars R)).comp
        (s u) = (ρ u.1).comp ((LinearMap.snd R[X] A M).restrictScalars R) -
        ((flipLambda R M).comp (ρ.flip u.2)).comp
          ((LinearMap.fst R[X] A M).restrictScalars R) := by
    ext v <;> simp [s, ← prodRight_snd_eq_map]
  have hsnd_flip (u : A × M) :
      (TensorProduct.map LinearMap.id ((LinearMap.snd R[X] A M).restrictScalars R)).comp
        (s.flip u) = (ρ.flip u.2).comp ((LinearMap.fst R[X] A M).restrictScalars R) -
        ((flipLambda R M).comp (ρ u.1)).comp
          ((LinearMap.snd R[X] A M).restrictScalars R) := by
    ext v <;> simp [s, ← prodRight_snd_eq_map]
  ext
  · rw [map_add, Prod.fst_add, prodRight_fst_eq_map, prodRight_fst_eq_map, prodRight_fst_eq_map,
      applyRight₁_def, applyLeftAdd_def, applyLeft₁_def, map_applySubstTwo, map_applySubstTwo,
      map_applySubstTwo, hfst_comp, hfst_flip, hfst_comp, applySubstTwo_comp_fst,
      applySubstTwo_comp_fst, applySubstTwo_comp_fst]
    simp only [semidirectBracket_apply, LinearEquiv.apply_symm_apply]
    have hj := hbr.jacobi; rw [isConformalJacobi_iff] at hj
    simpa only [applyRight₁_def, applyLeftAdd_def, applyLeft₁_def] using hj a b c
  · rw [map_add, Prod.snd_add, prodRight_snd_eq_map, prodRight_snd_eq_map, prodRight_snd_eq_map,
      applyRight₁_def, applyLeftAdd_def, applyLeft₁_def, map_applySubstTwo, map_applySubstTwo,
      map_applySubstTwo, hsnd_comp, hsnd_flip, hsnd_comp, applySubstTwo_sub_fun,
      applySubstTwo_sub_fun, applySubstTwo_sub_fun, applySubstTwo_comp_snd,
      applySubstTwo_comp_fst, applySubstTwo_comp_fst, applySubstTwo_comp_snd,
      applySubstTwo_comp_snd, applySubstTwo_comp_fst]
    simp only [semidirectBracket_apply, LinearEquiv.apply_symm_apply, map_sub]
    let L0 : MvPolynomial (Option (Fin 2)) R := MvPolynomial.X (some (0 : Fin 2))
    let M0 : MvPolynomial (Option (Fin 2)) R := MvPolynomial.X (some (1 : Fin 2))
    let D0 : MvPolynomial (Option (Fin 2)) R := MvPolynomial.X none
    have hk : applySubstTwo R (Polynomial.aeval M0) (Polynomial.aeval L0) (ρ a) (ρ b k) =
        applySubstTwo R (Polynomial.aeval L0) (Polynomial.aeval (L0 + M0)) (ρ.flip k) (br a b) +
        applySubstTwo R (Polynomial.aeval L0) (Polynomial.aeval M0) (ρ b) (ρ a k) := by
      simpa only [applyRight₁_def, applyLeftAdd_def, applyLeft₁_def] using
        sub_eq_iff_eq_add.mp (hρ.leibniz a b k)
    have hn1 : applySubstTwo R (Polynomial.aeval M0) (Polynomial.aeval L0) (ρ a)
        (flipLambda R M (ρ c n)) =
        applySubstTwo R (Polynomial.aeval (-D0 - L0 - M0)) (Polynomial.aeval L0)
          (ρ a) (ρ c n) := by
      rw [flipLambda_def,
        applySubstTwo_evalSubstOne_of_rightSesqui R _ _ _ _ (hρ.sesqui.map_partial_right a)]
      congr 3; exact Polynomial.algHom_ext (by simp [L0, M0, D0]; abel)
    have hn2 : applySubstTwo R (Polynomial.aeval L0) (Polynomial.aeval (L0 + M0))
        ((flipLambda R M).comp (ρ c)) (ρ a n) =
        applySubstTwo R (Polynomial.aeval L0) (Polynomial.aeval (-D0 - L0 - M0))
          (ρ c) (ρ a n) := by
      rw [applySubstTwo_comp_flipLambda]; congr 3; simp [L0, M0, D0]; abel
    have hn3 : applySubstTwo R (Polynomial.aeval L0) (Polynomial.aeval M0)
        ((flipLambda R M).comp (ρ.flip n)) (br a c) =
        applySubstTwo R (Polynomial.aeval L0) (Polynomial.aeval (-D0 - M0))
          (ρ.flip n) (br a c) := by
      rw [applySubstTwo_comp_flipLambda]; congr 3; simp [M0, D0]; abel
    have hm1 : applySubstTwo R (Polynomial.aeval M0) (Polynomial.aeval L0)
        ((flipLambda R M).comp (ρ.flip m)) (br b c) =
        applySubstTwo R (Polynomial.aeval M0) (Polynomial.aeval (-D0 - L0))
          (ρ.flip m) (br b c) := by
      rw [applySubstTwo_comp_flipLambda]; congr 3; simp [L0, D0]; abel
    have hm2 : applySubstTwo R (Polynomial.aeval L0) (Polynomial.aeval (L0 + M0))
        ((flipLambda R M).comp (ρ c)) (flipLambda R M (ρ b m)) =
        applySubstTwo R (Polynomial.aeval M0) (Polynomial.aeval (-D0 - L0 - M0))
          (ρ c) (ρ b m) := by
      rw [applySubstTwo_comp_flipLambda, flipLambda_def,
        applySubstTwo_evalSubstOne_of_rightSesqui R _ _ _ _ (hρ.sesqui.map_partial_right c)]
      congr 3
      · exact Polynomial.algHom_ext (by simp [L0, M0])
      · simp [L0, M0, D0]; abel
    have hm3 : applySubstTwo R (Polynomial.aeval L0) (Polynomial.aeval M0) (ρ b)
        (flipLambda R M (ρ c m)) =
        applySubstTwo R (Polynomial.aeval (-D0 - L0 - M0)) (Polynomial.aeval M0)
          (ρ b) (ρ c m) := by
      rw [flipLambda_def,
        applySubstTwo_evalSubstOne_of_rightSesqui R _ _ _ _ (hρ.sesqui.map_partial_right b)]
      congr 3; exact Polynomial.algHom_ext (by simp [L0, M0, D0]; abel)
    have hm_sh : applySubstTwo R (Polynomial.aeval M0) (Polynomial.aeval (-D0 - L0))
          (ρ.flip m) (br b c) =
        applySubstTwo R (Polynomial.aeval (-D0 - L0 - M0)) (Polynomial.aeval M0)
          (ρ b) (ρ c m) -
        applySubstTwo R (Polynomial.aeval M0) (Polynomial.aeval (-D0 - L0 - M0))
          (ρ c) (ρ b m) := by
      let swap01 : MvPolynomial (Fin 2) R →ₐ[R] MvPolynomial (Option (Fin 2)) R :=
        MvPolynomial.aeval (fun i : Fin 2 ↦ if i = 0 then M0 else L0)
      have hs := congrArg (evalSubst R M swap01) (hρ.shifted_action b c m)
      rw [map_sub, evalSubst_applySubstTwo, evalSubst_applySubstTwo,
        evalSubst_applySubstTwo] at hs
      simp only [substLift_comp_aeval, map_sub, map_neg, substLift_X_some, substLift_X_none,
        MvPolynomial.aeval_X, swap01, L0, M0, ite_true, ite_false,
        eq_false (by decide : (1 : Fin 2) ≠ 0)] at hs
      rwa [sub_right_comm (-MvPolynomial.X (R := R) none) (MvPolynomial.X (some (1 : Fin 2)))
        (MvPolynomial.X (some 0))] at hs
    rw [hk, hn1, hn2, hn3, hm1, hm2, hm3]; change _ = _; rw [hρ.shifted_action a c n, hm_sh]
    abel

end SemidirectProps

end SemidirectProduct

/-! ### 5. Virasoro module, coadjoint semidirect product, and separating witnesses -/

section Witnesses

/-- Adjoint representation of the Virasoro Lie conformal algebra `(R[X], virasoroBracket R)`. -/
theorem isLieConformalModule_virasoroAdjoint (R : Type*) [CommRing R] :
    IsLieConformalModule (virasoroBracket R) (virasoroBracket R) :=
  (isLieConformalBracket_virasoroBracket R).isLieConformalModule_adjoint

/-- The Virasoro coadjoint action on `ConformalDual R R[X]`. -/
noncomputable def virasoroCoadjointAction (R : Type*) [CommRing R] :
    R[X] →ₗ[R] ConformalDual R R[X] →ₗ[R] (R[X] ⊗[R] ConformalDual R R[X]) :=
  coadjointAction (isLieConformalBracket_virasoroBracket R).sesqui

/-- Definitional unfolding of `LieConformal.virasoroCoadjointAction`. -/
theorem virasoroCoadjointAction_def (R : Type*) [CommRing R] :
    virasoroCoadjointAction R =
      coadjointAction (isLieConformalBracket_virasoroBracket R).sesqui := by rfl

/-- The Virasoro coadjoint module `(ConformalDual R R[X], virasoroCoadjointAction R)` is a genuine
Lie conformal module over `(R[X], virasoroBracket R)`. -/
theorem isLieConformalModule_virasoroCoadjoint (R : Type*) [CommRing R] :
    IsLieConformalModule (virasoroBracket R) (virasoroCoadjointAction R) :=
  (isLieConformalBracket_virasoroBracket R).isLieConformalModule_coadjointAction

/-- The semidirect product Lie conformal bracket `virasoroBracket ⋉ virasoroCoadjointAction`
on `R[X] × ConformalDual R R[X]`. -/
noncomputable def virasoroCoadjointSemidirect (R : Type*) [CommRing R] :
    (R[X] × ConformalDual R R[X]) →ₗ[R] (R[X] × ConformalDual R R[X]) →ₗ[R]
      (R[X] ⊗[R] (R[X] × ConformalDual R R[X])) :=
  semidirectBracket (virasoroBracket R) (virasoroCoadjointAction R)

/-- Definitional unfolding of `LieConformal.virasoroCoadjointSemidirect`. -/
theorem virasoroCoadjointSemidirect_def (R : Type*) [CommRing R] :
    virasoroCoadjointSemidirect R =
      semidirectBracket (virasoroBracket R) (virasoroCoadjointAction R) := by rfl

/-- `virasoroCoadjointSemidirect R` is a Lie conformal bracket over any commutative ring `R`. -/
theorem isLieConformalBracket_virasoroCoadjointSemidirect (R : Type*) [CommRing R] :
    IsLieConformalBracket (virasoroCoadjointSemidirect R) :=
  isLieConformalBracket_semidirectBracket (isLieConformalBracket_virasoroBracket R)
    (isLieConformalModule_virasoroCoadjoint R)

/-- Separating negative witness: `symmTestBracket ℤ` fails the conformal Leibniz identity as an
action of `virasoroBracket ℤ` on `ℤ[X]`, even though it is conformally sesquilinear. -/
theorem not_isLieConformalModule_virasoro_symmTestBracket :
    ¬ IsLieConformalModule (virasoroBracket ℤ) (symmTestBracket ℤ) := by
  intro h
  have hleib := h.leibniz 1 1 1
  have hs11 : symmTestBracket ℤ 1 1 = (1 : ℤ[X]) ⊗ₜ[ℤ] (1 : ℤ[X]) := by
    simp [symmTestBracket_def, ← Algebra.TensorProduct.one_def]
  have hsX1 : symmTestBracket ℤ Polynomial.X 1 = -(Polynomial.X ⊗ₜ[ℤ] (1 : ℤ[X])) := by
    simp [symmTestBracket_def]
  rw [hs11, applyRight₁_tmul, applyLeft₁_tmul, virasoroBracket_one_one, map_add, map_smul,
    applyLeftAdd_tmul, applyLeftAdd_tmul, LinearMap.flip_apply, LinearMap.flip_apply, hs11, hsX1,
    map_neg, embedFst_tmul, embedSnd_tmul, embedAdd_tmul, embedAdd_tmul] at hleib
  simp only [map_one, one_smul, Polynomial.toMvPolynomial_X, Polynomial.aeval_X,
    TensorProduct.smul_tmul', smul_eq_mul, mul_one] at hleib
  let evBil : MvPolynomial (Fin 2) ℤ →ₗ[ℤ] ℤ[X] →ₗ[ℤ] ℤ :=
    { toFun := fun Q ↦
        MvPolynomial.aeval (fun i : Fin 2 ↦ if i = 0 then (1 : ℤ) else 0) Q •
          (Polynomial.aeval (0 : ℤ)).toLinearMap
      map_add' := fun _ _ ↦ by rw [map_add, add_smul]
      map_smul' := fun _ _ ↦ by rw [RingHom.id_apply, map_smul, smul_eq_mul, smul_smul] }
  have h0 := congrArg (TensorProduct.lift evBil) hleib
  simp only [map_sub, map_add, TensorProduct.lift.tmul] at h0
  simp [evBil] at h0

end Witnesses

end LieConformal
