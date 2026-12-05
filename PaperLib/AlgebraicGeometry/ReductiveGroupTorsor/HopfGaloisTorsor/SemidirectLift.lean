module

public import PaperLib.AlgebraicGeometry.ReductiveGroupTorsor.HopfGaloisTorsor.CocycleTwist
public import PaperLib.FieldTheory.GaloisCohomology.NonabelianHilbert90
public import Mathlib.RepresentationTheory.Basic

import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Semidirect Cocycle Lifting and Hilbert 90 Linear Twists

Develops the cocycle-lifting interface into the holomorph `HopfAlgebra.AutSemidirect Γ` and the
Hilbert's Theorem 90 triviality of Galois-twisted finite-dimensional linear representations:

1. **Semidirect cocycle lifting**: continuous $1$-cocycles for `HopfAlgebra.TwistedGroup Γ τ` are
   in exact bijection with continuous homomorphisms `G →ₜ* HopfAlgebra.AutSemidirect Γ` lifting `τ`
   along `HopfAlgebra.AutSemidirect.rightHom`, yielding a natural cohomology map
   `HopfAlgebra.nonabelianH1ToConjSemidirect` to conjugacy classes of continuous homomorphisms.
2. **Hilbert 90 linear twist triviality**: for any finite-dimensional representation `ρ` of
   `HopfAlgebra.AutSemidirect Γ` over `F` and continuous homomorphism
   `τ : TauCeti.AbsoluteGaloisGroup F →ₜ* HopfAlgebra.AutGroup Γ`, the Galois-twisted `F`-vector
   space `HopfAlgebra.twistedModule F τ ρ` is `F`-linearly isomorphic to `V` and hence preserves
   dimension.

## Main declarations

- `HopfAlgebra.cocycleToSemidirectHom`, `HopfAlgebra.cocycleEquivSemidirectHomFiber`,
  `HopfAlgebra.mk_eq_mk_iff_exists_inl_conj`, `HopfAlgebra.nonabelianH1ToConjSemidirect`,
  `HopfAlgebra.nonabelianH1ToConjSemidirect_map`: exact fiber bijection and natural cohomology lift
  from twisted cocycles into `HopfAlgebra.AutSemidirect Γ`.
- `HopfAlgebra.twistedModule`, `HopfAlgebra.mem_twistedModule_iff`,
  `HopfAlgebra.nonempty_linearEquiv_twistedModule`, `HopfAlgebra.finrank_twistedModule`:
  Galois-twisted linear representation modules and Hilbert 90 triviality.
-/

public section

open scoped TensorProduct
open TauCeti

namespace HopfAlgebra

/-! ### 1. Semidirect cocycle lifting -/

section SemidirectCocycleLift

variable {G H Γ : Type*} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H] [Group Γ]

/-- Lift a continuous $1$-cocycle `c : NonabelianH1.Cocycle G (TwistedGroup Γ τ)` to the continuous
group homomorphism `σ ↦ ⟨c σ, τ σ⟩ : G →ₜ* AutSemidirect Γ`. -/
def cocycleToSemidirectHom (τ : G →ₜ* AutGroup Γ)
    (c : NonabelianH1.Cocycle G (TwistedGroup Γ τ)) : G →ₜ* AutSemidirect Γ where
  toFun σ := AutSemidirect.mk (TwistedGroup.mulEquiv Γ τ (c σ)) (τ σ)
  map_one' := AutSemidirect.ext (by simp) (by simp)
  map_mul' σ₁ σ₂ := AutSemidirect.ext (by simp [c.apply_mul]) (by simp)
  continuous_toFun :=
    (continuous_of_discreteTopology (α := TwistedGroup Γ τ × AutGroup Γ)
      (f := fun p ↦ AutSemidirect.mk (TwistedGroup.mulEquiv Γ τ p.1) p.2)).comp
        (c.continuous.prodMk τ.continuous)

@[simp, grind =] theorem left_cocycleToSemidirectHom (τ : G →ₜ* AutGroup Γ)
    (c : NonabelianH1.Cocycle G (TwistedGroup Γ τ)) (σ : G) :
    (cocycleToSemidirectHom τ c σ).left = TwistedGroup.mulEquiv Γ τ (c σ) := by
  simp [cocycleToSemidirectHom]

@[simp, grind =] theorem right_cocycleToSemidirectHom (τ : G →ₜ* AutGroup Γ)
    (c : NonabelianH1.Cocycle G (TwistedGroup Γ τ)) (σ : G) :
    (cocycleToSemidirectHom τ c σ).right = τ σ := by
  simp [cocycleToSemidirectHom]

@[simp] theorem rightHom_comp_cocycleToSemidirectHom (τ : G →ₜ* AutGroup Γ)
    (c : NonabelianH1.Cocycle G (TwistedGroup Γ τ)) :
    (AutSemidirect.rightHom Γ).comp (cocycleToSemidirectHom τ c) = τ :=
  ContinuousMonoidHom.ext fun _ ↦ by simp

/-- Exact fiber bijection identifying continuous $1$-cocycles for `TwistedGroup Γ τ` with continuous
homomorphisms `G →ₜ* AutSemidirect Γ` lifting `τ` along `AutSemidirect.rightHom`. -/
def cocycleEquivSemidirectHomFiber (τ : G →ₜ* AutGroup Γ) :
    NonabelianH1.Cocycle G (TwistedGroup Γ τ) ≃
      {φ : G →ₜ* AutSemidirect Γ // (AutSemidirect.rightHom Γ).comp φ = τ} where
  toFun c := ⟨cocycleToSemidirectHom τ c, rightHom_comp_cocycleToSemidirectHom τ c⟩
  invFun φ :=
    { toFun σ := (TwistedGroup.mulEquiv Γ τ).symm (φ.1 σ).left
      continuous_toFun := (continuous_of_discreteTopology (α := AutSemidirect Γ)
        (f := fun x ↦ (TwistedGroup.mulEquiv Γ τ).symm x.left)).comp φ.1.continuous
      map_mul' σ₁ σ₂ := (TwistedGroup.mulEquiv Γ τ).injective <| by
        have hright : (φ.1 σ₁).right = τ σ₁ := by
          simpa using DFunLike.congr_fun φ.2 σ₁
        simp only [MulEquiv.apply_symm_apply, map_mul, TwistedGroup.mulEquiv_smul,
          AutSemidirect.left_mul, hright] }
  left_inv _ := NonabelianH1.Cocycle.ext fun _ ↦ by simp
  right_inv φ := Subtype.ext <| ContinuousMonoidHom.ext fun σ ↦ AutSemidirect.ext
    (by simp) (by simpa using (DFunLike.congr_fun φ.2 σ).symm)

/-- Two cocycles for `TwistedGroup Γ τ` are cohomologous iff their lifts to `AutSemidirect Γ` are
conjugate by an element of `AutSemidirect.inl Γ`. -/
theorem mk_eq_mk_iff_exists_inl_conj (τ : G →ₜ* AutGroup Γ)
    {c₁ c₂ : NonabelianH1.Cocycle G (TwistedGroup Γ τ)} :
    NonabelianH1.mk c₁ = NonabelianH1.mk c₂ ↔
      ∃ γ : Γ, ∀ σ : G,
        cocycleToSemidirectHom τ c₂ σ =
          (AutSemidirect.inl Γ γ)⁻¹ * cocycleToSemidirectHom τ c₁ σ * AutSemidirect.inl Γ γ := by
  rw [NonabelianH1.mk_eq_mk_iff]
  refine ⟨fun ⟨γ, hγ⟩ ↦ ⟨TwistedGroup.mulEquiv Γ τ γ, fun σ ↦ AutSemidirect.ext ?_ (by simp)⟩,
    fun ⟨γ, hγ⟩ ↦ ⟨(TwistedGroup.mulEquiv Γ τ).symm γ,
      fun σ ↦ (TwistedGroup.mulEquiv Γ τ).injective ?_⟩⟩
  · simpa [map_mul, map_inv, TwistedGroup.mulEquiv_smul] using
      congrArg (TwistedGroup.mulEquiv Γ τ) (hγ σ)
  · simpa [map_mul, map_inv, TwistedGroup.mulEquiv_smul] using
      congrArg AutSemidirect.left (hγ σ)

/-- Cohomology map `NonabelianH1 G (TwistedGroup Γ τ) → ConjContinuousHom G (AutSemidirect Γ)`. -/
noncomputable def nonabelianH1ToConjSemidirect (τ : G →ₜ* AutGroup Γ)
    (α : NonabelianH1 G (TwistedGroup Γ τ)) :
    NonabelianH1.ConjContinuousHom G (AutSemidirect Γ) :=
  NonabelianH1.ConjContinuousHom.mk
    (cocycleToSemidirectHom τ (NonabelianH1.mk_surjective α).choose)

@[simp, grind =] theorem nonabelianH1ToConjSemidirect_mk
    (τ : G →ₜ* AutGroup Γ) (c : NonabelianH1.Cocycle G (TwistedGroup Γ τ)) :
    nonabelianH1ToConjSemidirect τ (NonabelianH1.mk c) =
      NonabelianH1.ConjContinuousHom.mk (cocycleToSemidirectHom τ c) := by
  rw [nonabelianH1ToConjSemidirect, NonabelianH1.ConjContinuousHom.mk_eq_mk_iff]
  obtain ⟨γ, hγ⟩ := (mk_eq_mk_iff_exists_inl_conj τ).mp
    (NonabelianH1.mk_surjective (NonabelianH1.mk c)).choose_spec
  exact ⟨AutSemidirect.inl Γ γ, hγ⟩

/-- Naturality of `nonabelianH1ToConjSemidirect` under pullback along `ψ : H →ₜ* G`. -/
theorem nonabelianH1ToConjSemidirect_map
    (τ : G →ₜ* AutGroup Γ) (ψ : H →ₜ* G) (α : NonabelianH1 G (TwistedGroup Γ τ)) :
    let e : TwistedGroup Γ τ →ₜ* TwistedGroup Γ (τ.comp ψ) :=
      ⟨((TwistedGroup.mulEquiv Γ τ).trans (TwistedGroup.mulEquiv Γ (τ.comp ψ)).symm).toMonoidHom,
        continuous_of_discreteTopology⟩
    nonabelianH1ToConjSemidirect (τ.comp ψ)
        (NonabelianH1.map ψ e (fun _ _ ↦ (TwistedGroup.mulEquiv Γ (τ.comp ψ)).injective <| by
          simp [e]) α) =
      Quotient.map (sa := NonabelianH1.conjContinuousHomSetoid G (AutSemidirect Γ))
        (sb := NonabelianH1.conjContinuousHomSetoid H (AutSemidirect Γ))
        (fun φ : G →ₜ* AutSemidirect Γ ↦ φ.comp ψ)
        (fun _ _ h ↦ let ⟨x, hx⟩ := NonabelianH1.isConjContinuousHom_iff.mp h
          NonabelianH1.isConjContinuousHom_iff.mpr ⟨x, fun _ ↦ hx _⟩)
        (nonabelianH1ToConjSemidirect τ α) := by
  induction α using NonabelianH1.induction_on with | mk c =>
  dsimp only
  rw [NonabelianH1.map_mk, nonabelianH1ToConjSemidirect_mk, nonabelianH1ToConjSemidirect_mk]
  change NonabelianH1.ConjContinuousHom.mk _ = NonabelianH1.ConjContinuousHom.mk _
  exact congrArg NonabelianH1.ConjContinuousHom.mk <|
    ContinuousMonoidHom.ext fun _ ↦ AutSemidirect.ext (by simp) (by simp)

end SemidirectCocycleLift

/-! ### 2. Hilbert 90 linear twist -/

section Hilbert90LinearTwist

variable (F : Type*) [Field F] {Γ V : Type*} [Group Γ] [AddCommGroup V] [Module F V]

/-- Galois-twisted `F`-vector space `^τ V` associated to a representation
`ρ : Representation F (AutSemidirect Γ) V` and `τ : AbsoluteGaloisGroup F →ₜ* AutGroup Γ`. -/
noncomputable def twistedModule (τ : AbsoluteGaloisGroup F →ₜ* AutGroup Γ)
    (ρ : Representation F (AutSemidirect Γ) V) :
    Submodule F (SeparableClosure F ⊗[F] V) where
  carrier := {w | ∀ σ : AbsoluteGaloisGroup F,
    TensorProduct.map σ.toLinearMap (ρ (AutSemidirect.inr Γ (τ σ))) w = w}
  add_mem' {w₁ w₂} h₁ h₂ σ := by rw [map_add, h₁ σ, h₂ σ]
  zero_mem' _ := map_zero _
  smul_mem' _ {_} hw σ := by rw [map_smul, hw σ]

@[simp, grind =] theorem mem_twistedModule_iff (τ : AbsoluteGaloisGroup F →ₜ* AutGroup Γ)
    (ρ : Representation F (AutSemidirect Γ) V) (w : SeparableClosure F ⊗[F] V) :
    w ∈ twistedModule F τ ρ ↔ ∀ σ : AbsoluteGaloisGroup F,
      TensorProduct.map σ.toLinearMap (ρ (AutSemidirect.inr Γ (τ σ))) w = w := Iff.rfl

/-- **Hilbert's Theorem 90 triviality of Galois-twisted linear representations**: for any
finite-dimensional representation `ρ` of `AutSemidirect Γ` over `F` and continuous cocycle
`τ : AbsoluteGaloisGroup F →ₜ* AutGroup Γ`, `twistedModule F τ ρ` is `F`-linearly isomorphic to
`V`. -/
theorem nonempty_linearEquiv_twistedModule [FiniteDimensional F V]
    (τ : AbsoluteGaloisGroup F →ₜ* AutGroup Γ) (ρ : Representation F (AutSemidirect Γ) V) :
    Nonempty (V ≃ₗ[F] twistedModule F τ ρ) := by
  classical
  let Ω := SeparableClosure F; let n := Module.finrank F V
  let b : Module.Basis (Fin n) F V := Module.finBasis F V
  let bΩ : Module.Basis (Fin n) Ω (Ω ⊗[F] V) := b.baseChange Ω
  let matF (a : AutGroup Γ) : Matrix (Fin n) (Fin n) F :=
    LinearMap.toMatrix b b (ρ (AutSemidirect.inr Γ a))
  have hmat_mul (a₁ a₂ : AutGroup Γ) : matF (a₁ * a₂) = matF a₁ * matF a₂ := by
    simp only [matF, map_mul, LinearMap.toMatrix_mul]
  have hmat_one : matF 1 = 1 := by simp [matF]
  let M : AutGroup Γ →* GLCoeff (Fin n) F :=
    (GLCoeff.mulEquiv (Fin n) F).symm.toMonoidHom.comp
      { toFun a :=
          { val := matF a, inv := matF a⁻¹
            val_inv := by rw [← hmat_mul, mul_inv_cancel, hmat_one]
            inv_val := by rw [← hmat_mul, inv_mul_cancel, hmat_one] }
        map_one' := Units.ext hmat_one, map_mul' a₁ a₂ := Units.ext (hmat_mul a₁ a₂) }
  let c : NonabelianH1.Cocycle (AbsoluteGaloisGroup F) (GLCoeff (Fin n) Ω) :=
    { toFun σ := glCoeffMap (algebraMap F Ω) (M (τ σ))
      continuous_toFun := (continuous_of_discreteTopology (α := AutGroup Γ)
        (f := fun a ↦ glCoeffMap (algebraMap F Ω) (M a))).comp τ.continuous
      map_mul' _ _ := by
        rw [map_mul, map_mul, map_mul]; congr 1
        ext i j; rw [GLCoeff.mulEquiv_smul_apply, mulEquiv_glCoeffMap_apply, AlgEquiv.commutes] }
  obtain ⟨P, hP⟩ := exists_inv_mul_smul_of_cocycle_glCoeff c
  let Q : Matrix (Fin n) (Fin n) Ω := (GLCoeff.mulEquiv (Fin n) Ω P⁻¹ : Matrix (Fin n) (Fin n) Ω)
  let Pmat : Matrix (Fin n) (Fin n) Ω := (GLCoeff.mulEquiv (Fin n) Ω P : Matrix (Fin n) (Fin n) Ω)
  have hPQ : Pmat * Q = 1 := by simp [Pmat, Q]
  have hQP : Q * Pmat = 1 := by simp [Pmat, Q]
  have hQ_coc (σ : AbsoluteGaloisGroup F) :
      (GLCoeff.mulEquiv (Fin n) Ω (c σ) : Matrix (Fin n) (Fin n) Ω) * Q.map σ = Q := by
    have hσ := congrArg (fun X : GLCoeff (Fin n) Ω ↦
      (GLCoeff.mulEquiv (Fin n) Ω (X * (σ • P)⁻¹) : Matrix (Fin n) (Fin n) Ω)) (hP σ)
    rw [mul_assoc, mul_inv_cancel, mul_one, map_mul, Units.val_mul, ← smul_inv',
      GLCoeff.mulEquiv_smul] at hσ; exact hσ
  have hP_coc (σ : AbsoluteGaloisGroup F) :
      Pmat.map σ = Pmat * (GLCoeff.mulEquiv (Fin n) Ω (c σ) : Matrix (Fin n) (Fin n) Ω) := by
    have hσ := congrArg (fun X : GLCoeff (Fin n) Ω ↦
      (GLCoeff.mulEquiv (Fin n) Ω (P * X) : Matrix (Fin n) (Fin n) Ω)) (hP σ)
    rw [← mul_assoc, mul_inv_cancel, one_mul, map_mul, Units.val_mul, GLCoeff.mulEquiv_smul] at hσ
    exact hσ.symm
  have hrepr_twist (σ : AbsoluteGaloisGroup F) (w : Ω ⊗[F] V) :
      bΩ.equivFun (TensorProduct.map σ.toLinearMap (ρ (AutSemidirect.inr Γ (τ σ))) w) =
        (GLCoeff.mulEquiv (Fin n) Ω (c σ) : Matrix (Fin n) (Fin n) Ω).mulVec
          fun j ↦ σ (bΩ.equivFun w j) := by
    ext i
    have hlin : bΩ.equivFun (TensorProduct.map σ.toLinearMap (ρ (AutSemidirect.inr Γ (τ σ))) w) i =
        ∑ j : Fin n, algebraMap F Ω (matF (τ σ) i j) * σ (bΩ.equivFun w j) := by
      induction w using TensorProduct.inductionOn with
      | tmul a v =>
        change bΩ.repr (σ a ⊗ₜ[F] ρ (AutSemidirect.inr Γ (τ σ)) v) i =
          ∑ j : Fin n, algebraMap F Ω (matF (τ σ) i j) * σ (bΩ.repr (a ⊗ₜ[F] v) j)
        rw [Module.Basis.baseChange_repr_tmul,
          ← congrFun (LinearMap.toMatrix_mulVec_repr b b (ρ (AutSemidirect.inr Γ (τ σ))) v) i]
        simp only [Matrix.mulVec, dotProduct, Algebra.smul_def, map_sum, map_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp only [bΩ, matF]
        rw [Module.Basis.baseChange_repr_tmul, Algebra.smul_def, map_mul, σ.commutes]; ring
      | add _ _ hx hy =>
        simp only [map_add, Pi.add_apply, mul_add, Finset.sum_add_distrib, hx, hy]
    simpa [c, M, Matrix.mulVec, dotProduct, mulEquiv_glCoeffMap_apply] using hlin
  let Φ₀ : V →ₗ[F] Ω ⊗[F] V :=
    (bΩ.equivFun.symm.toLinearMap.restrictScalars F).comp
      (((Matrix.mulVecLin Q).restrictScalars F).comp
        ((LinearMap.compLeft (Algebra.linearMap F Ω) (Fin n)).comp b.equivFun.toLinearMap))
  have hΦ₀_eq (v : V) :
      bΩ.equivFun (Φ₀ v) = Q.mulVec (fun k ↦ algebraMap F Ω (b.equivFun v k)) :=
    bΩ.equivFun.apply_symm_apply _
  have hΦ₀_mem (v : V) : Φ₀ v ∈ twistedModule F τ ρ := fun σ ↦ by
    apply bΩ.equivFun.injective; rw [hrepr_twist, hΦ₀_eq]
    have hσv : (fun j ↦ σ (Q.mulVec (fun k ↦ algebraMap F Ω (b.equivFun v k)) j)) =
        (Q.map σ).mulVec (fun k ↦ algebraMap F Ω (b.equivFun v k)) := by
      funext j; simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, Matrix.map_apply]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [σ.commutes]
    rw [hσv, Matrix.mulVec_mulVec, hQ_coc σ]
  let Φ : V →ₗ[F] twistedModule F τ ρ := Φ₀.codRestrict _ hΦ₀_mem
  have hΦ_inj : Function.Injective Φ := fun v₁ v₂ h ↦ by
    have hval := congrArg (fun u : Ω ⊗[F] V ↦ Pmat.mulVec (bΩ.equivFun u)) (congrArg Subtype.val h)
    change Pmat.mulVec (bΩ.equivFun (Φ₀ v₁)) = Pmat.mulVec (bΩ.equivFun (Φ₀ v₂)) at hval
    rw [hΦ₀_eq, hΦ₀_eq, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hPQ, Matrix.one_mulVec,
      Matrix.one_mulVec] at hval
    exact b.equivFun.injective <| funext fun i ↦ (algebraMap F Ω).injective (congrFun hval i)
  have hΦ_surj : Function.Surjective Φ := fun ⟨w, hw⟩ ↦ by
    have hfix (i : Fin n) (σ : AbsoluteGaloisGroup F) :
        σ ((Pmat.mulVec (bΩ.equivFun w)) i) = (Pmat.mulVec (bΩ.equivFun w)) i := by
      have hstep : σ ((Pmat.mulVec (bΩ.equivFun w)) i) =
          ((Pmat.map σ).mulVec (fun j ↦ σ (bΩ.equivFun w j))) i := by
        simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, Matrix.map_apply]
      rw [hstep, hP_coc σ, ← Matrix.mulVec_mulVec, ← hrepr_twist σ w, hw σ]
    choose r hr using fun i ↦ (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr (hfix i)
    refine ⟨b.equivFun.symm r, Subtype.ext <| bΩ.equivFun.injective ?_⟩
    change bΩ.equivFun (Φ₀ (b.equivFun.symm r)) = bΩ.equivFun w
    rw [hΦ₀_eq, show (fun k ↦ algebraMap F Ω (b.equivFun (b.equivFun.symm r) k)) =
      Pmat.mulVec (bΩ.equivFun w) from funext fun k ↦ by rw [b.equivFun.apply_symm_apply, hr k],
      Matrix.mulVec_mulVec, hQP, Matrix.one_mulVec]
  exact ⟨LinearEquiv.ofBijective Φ ⟨hΦ_inj, hΦ_surj⟩⟩

/-- The twisted `F`-vector space `twistedModule F τ ρ` has the same dimension over `F` as `V`. -/
theorem finrank_twistedModule [FiniteDimensional F V]
    (τ : AbsoluteGaloisGroup F →ₜ* AutGroup Γ) (ρ : Representation F (AutSemidirect Γ) V) :
    Module.finrank F (twistedModule F τ ρ) = Module.finrank F V := by
  obtain ⟨e⟩ := nonempty_linearEquiv_twistedModule F τ ρ; exact e.symm.finrank_eq

end Hilbert90LinearTwist

end HopfAlgebra
