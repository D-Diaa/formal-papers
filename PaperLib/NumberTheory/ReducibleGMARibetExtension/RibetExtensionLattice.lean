/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ReducibleGMARibetExtension.RibetCongruenceClass

/-!
# Ribet Cohomology Transport for Block GMA Adjoint Modules

Functorial transport of algebraic first cohomology `H¹(G, -)` for block generalized matrix
algebra adjoint modules `BlockGMAAdjoint ρ₁ ρ₂`, proved under standard Lean axioms:

1. **Functorial `H¹(G, -)` equivalence**: any `G`-equivariant `R`-linear equivalence `M₁ ≃ₗ[R] M₂`
   induces an `R`-linear isomorphism `FirstCohomology G M₁ ≃ₗ[R] FirstCohomology G M₂`.
2. **`Hom_S(ρ₂, ρ₁)` identification**: identifies `BlockGMAAdjoint ρ₁ ρ₂ S` with
   `(d₂ → S) →ₗ[S] (d₁ → S)` equivariantly with respect to `Representation.linHom`, inducing
   `H¹(G, BlockGMAAdjoint ρ₁ ρ₂ k) ≃ₗ[k] H¹(G, Hom_k(ρ₂, ρ₁))` over a field `k`.
3. **Ribet extension class in `H¹(G, Hom_k(ρbar₂, ρbar₁))`**: transports the nonzero cohomology
   class arising from an irreducible `K[G]`-representation with a `G`-stable full `R`-lattice
   whose residual semisimplification has constituents `ρbar₁` and `ρbar₂` to a nonzero injective
   `k`-linear embedding `k →ₗ[k] H¹(G, Hom_k(ρbar₂, ρbar₁))`.

## Main definitions

* `PaperLib.NumberTheory.GaloisDeformation.firstCohomologyEquivOfLinearEquiv`: functorial
  `R`-linear isomorphism on `FirstCohomology G` induced by a `G`-equivariant `R`-linear
  equivalence.
* `PaperLib.NumberTheory.GaloisDeformation.blockGMAAdjointLinHomEquiv`: `S`-linear equivalence
  `BlockGMAAdjoint ρ₁ ρ₂ S ≃ₗ[S] ((d₂ → S) →ₗ[S] (d₁ → S))`.
* `PaperLib.NumberTheory.GaloisDeformation.firstCohomologyBlockGMAAdjointEquivHom`: canonical
  `k`-linear equivalence `H¹(G, BlockGMAAdjoint ρ₁ ρ₂ k) ≃ₗ[k] H¹(G, Hom_k(ρ₂, ρ₁))`.

## Main results

* `PaperLib.NumberTheory.GaloisDeformation.blockGMAAdjointLinHomEquiv_apply`: evaluation formula
  for `blockGMAAdjointLinHomEquiv`.
* `PaperLib.NumberTheory.GaloisDeformation.blockGMAAdjointLinHomEquiv_linHom`: `G`-equivariance
  of `blockGMAAdjointLinHomEquiv` with respect to `Representation.linHom`.
* `exists_nonzero_firstCohomology_linHom_of_semisimplification` (in
  `PaperLib.NumberTheory.GaloisDeformation`): nonzero injective `k`-linear embedding
  `k →ₗ[k] H¹(G, Hom_k(ρbar₂, ρbar₁))` from Ribet's lemma.

## References

* K. A. Ribet, *A modular construction of unramified `p`-extensions of `ℚ(μ_p)`*,
  Invent. Math. 34 (1976), 151–162, DOI `10.1007/bf01403065`.
* J. Bellaïche and G. Chenevier, *Families of Galois representations and Selmer groups*,
  Astérisque 324 (2009 / 2018), DOI `10.24033/ast.782`.
* G. Cornell, J. H. Silverman, and G. Stevens (eds.), *Modular Forms and Fermat's Last Theorem*,
  Springer, 1997, ISBN `9780387989983`, DOI `10.1007/978-1-4612-1974-3`.
* L. C. Washington, *Introduction to Cyclotomic Fields*, 2nd ed.,
  Springer, 1997, ISBN `9781461273462`, DOI `10.1007/978-1-4612-1934-7`.
-/

namespace PaperLib.NumberTheory.GaloisDeformation

open IsLocalRing _root_.GaloisDeformation
open _root_.NumberTheory (FirstCohomology firstCohomologyLinearMk firstCohomologyLinearMk_apply
  firstCohomologyLinearMk_surjective firstCohomologyMk firstCohomologyMk_eq_zero_iff_exists
  firstCohomologyMk_surjective oneCocycleAddSubgroup oneCocycleSubmodule)
open Representation (ofMatrixGL ofMatrixGL_apply_apply)
open scoped TensorProduct

section RibetHomTransport

private noncomputable def firstCohomologyLinearMap
    {R G M₁ M₂ : Type*} [Ring R] [Monoid G]
    [AddCommGroup M₁] [Module R M₁] [DistribMulAction G M₁] [SMulCommClass G R M₁]
    [AddCommGroup M₂] [Module R M₂] [DistribMulAction G M₂] [SMulCommClass G R M₂]
    (f : M₁ →ₗ[R] M₂) (hf : ∀ (g : G) (x : M₁), f (g • x) = g • f x) :
    FirstCohomology G M₁ →ₗ[R] FirstCohomology G M₂ :=
  let zmap : oneCocycleSubmodule R G M₁ →ₗ[R] oneCocycleSubmodule R G M₂ :=
    { toFun := fun c ↦ ⟨fun g ↦ f (c.1 g), fun g h ↦ by dsimp only; rw [c.2 g h, map_add, hf]⟩
      map_add' := fun c₁ c₂ ↦ Subtype.ext <| funext fun g ↦ map_add f (c₁.1 g) (c₂.1 g)
      map_smul' := fun r c ↦ Subtype.ext <| funext fun g ↦ map_smul f r (c.1 g) }
  let base := (firstCohomologyLinearMk R G M₂).comp zmap
  have hker : LinearMap.ker (firstCohomologyLinearMk R G M₁) ≤ LinearMap.ker base := by
    intro c hc
    rw [LinearMap.mem_ker, firstCohomologyLinearMk_apply,
      firstCohomologyMk_eq_zero_iff_exists] at hc
    obtain ⟨m, hm⟩ := hc
    rw [LinearMap.mem_ker]
    change firstCohomologyLinearMk R G M₂ (zmap c) = 0
    rw [firstCohomologyLinearMk_apply, firstCohomologyMk_eq_zero_iff_exists]
    exact ⟨f m, fun g ↦ by change f (c.1 g) = g • f m - f m; rw [hm g, map_sub, hf]⟩
  let eQ := (firstCohomologyLinearMk R G M₁).quotKerEquivOfSurjective
    (firstCohomologyLinearMk_surjective (R := R) (G := G) (M := M₁))
  (Submodule.liftQ (LinearMap.ker (firstCohomologyLinearMk R G M₁)) base hker).comp
    eQ.symm.toLinearMap

private lemma firstCohomologyLinearMap_apply_mk
    {R G M₁ M₂ : Type*} [Ring R] [Monoid G]
    [AddCommGroup M₁] [Module R M₁] [DistribMulAction G M₁] [SMulCommClass G R M₁]
    [AddCommGroup M₂] [Module R M₂] [DistribMulAction G M₂] [SMulCommClass G R M₂]
    (f : M₁ →ₗ[R] M₂) (hf : ∀ (g : G) (x : M₁), f (g • x) = g • f x)
    (c : oneCocycleAddSubgroup G M₁) :
    firstCohomologyLinearMap f hf (firstCohomologyMk G M₁ c) =
      firstCohomologyMk G M₂
        ⟨fun g ↦ f (c.1 g), fun g h ↦ by dsimp only; rw [c.2 g h, map_add, hf]⟩ := by
  let c' : oneCocycleSubmodule R G M₁ := ⟨c.1, c.2⟩
  have hmk : firstCohomologyMk G M₁ c = firstCohomologyLinearMk R G M₁ c' :=
    (firstCohomologyLinearMk_apply c').symm
  dsimp only [firstCohomologyLinearMap]
  rw [hmk, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearMap.quotKerEquivOfSurjective_symm_apply, Submodule.liftQ_apply, LinearMap.comp_apply,
    firstCohomologyLinearMk_apply]
  rfl

/-- Functorial `R`-linear isomorphism on `FirstCohomology G` induced by a `G`-equivariant
`R`-linear equivalence `M₁ ≃ₗ[R] M₂`. -/
public noncomputable def firstCohomologyEquivOfLinearEquiv
    {R G M₁ M₂ : Type*} [Ring R] [Monoid G]
    [AddCommGroup M₁] [Module R M₁] [DistribMulAction G M₁] [SMulCommClass G R M₁]
    [AddCommGroup M₂] [Module R M₂] [DistribMulAction G M₂] [SMulCommClass G R M₂]
    (e : M₁ ≃ₗ[R] M₂) (heq : ∀ (g : G) (x : M₁), e (g • x) = g • e x) :
    FirstCohomology G M₁ ≃ₗ[R] FirstCohomology G M₂ :=
  let fwd := firstCohomologyLinearMap e.toLinearMap heq
  let bwd := firstCohomologyLinearMap e.symm.toLinearMap fun g y ↦ e.injective (by
    change e (e.symm (g • y)) = e (g • e.symm y)
    rw [LinearEquiv.apply_symm_apply, heq, LinearEquiv.apply_symm_apply])
  LinearEquiv.ofLinearMap fwd bwd
    (LinearMap.ext fun y ↦ by
      obtain ⟨c, rfl⟩ := firstCohomologyMk_surjective (G := G) (M := M₂) y
      rw [LinearMap.comp_apply, LinearMap.id_apply]
      change fwd (bwd (firstCohomologyMk G M₂ c)) = _
      rw [firstCohomologyLinearMap_apply_mk, firstCohomologyLinearMap_apply_mk]
      congr 1; apply Subtype.ext; funext g; exact e.apply_symm_apply (c.1 g))
    (LinearMap.ext fun x ↦ by
      obtain ⟨c, rfl⟩ := firstCohomologyMk_surjective (G := G) (M := M₁) x
      rw [LinearMap.comp_apply, LinearMap.id_apply]
      change bwd (fwd (firstCohomologyMk G M₁ c)) = _
      rw [firstCohomologyLinearMap_apply_mk, firstCohomologyLinearMap_apply_mk]
      congr 1; apply Subtype.ext; funext g; exact e.symm_apply_apply (c.1 g))

/-- Transparent `S`-linear equivalence `BlockGMAAdjoint ρ₁ ρ₂ S ≃ₗ[S] ((d₂ → S) →ₗ[S] (d₁ → S))`
via `blockGMAAdjointEquivHomTensor S`. -/
public noncomputable def blockGMAAdjointLinHomEquiv
    {S G : Type*} [CommRing S] [Group G] {d₁ d₂ : Type*} [Fintype d₁] [Fintype d₂]
    [DecidableEq d₁] [DecidableEq d₂]
    (ρ₁ : G →* Matrix.GeneralLinearGroup d₁ S) (ρ₂ : G →* Matrix.GeneralLinearGroup d₂ S) :
    BlockGMAAdjoint ρ₁ ρ₂ S ≃ₗ[S] ((d₂ → S) →ₗ[S] (d₁ → S)) :=
  (blockGMAAdjointEquivHomTensor (ρ₁ := ρ₁) (ρ₂ := ρ₂) S).trans
    (LinearEquiv.congrRight (M := d₂ → S) (TensorProduct.rid S (d₁ → S)))

/-- Evaluation formula for `blockGMAAdjointLinHomEquiv`. -/
@[simp]
public theorem blockGMAAdjointLinHomEquiv_apply
    {S G : Type*} [CommRing S] [Group G] {d₁ d₂ : Type*} [Fintype d₁] [Fintype d₂]
    [DecidableEq d₁] [DecidableEq d₂]
    (ρ₁ : G →* Matrix.GeneralLinearGroup d₁ S) (ρ₂ : G →* Matrix.GeneralLinearGroup d₂ S)
    (X : BlockGMAAdjoint ρ₁ ρ₂ S) (v : d₂ → S) :
    blockGMAAdjointLinHomEquiv ρ₁ ρ₂ X v =
      TensorProduct.rid S (d₁ → S) (blockGMAAdjointEquivHomTensor S X v) := by
  rfl

/-- Compatibility of `blockGMAAdjointLinHomEquiv` with the conjugation `G`-action on
`Hom_S(ρ₂, ρ₁)` via `Representation.linHom`. -/
public theorem blockGMAAdjointLinHomEquiv_linHom
    {S G : Type*} [CommRing S] [Group G] {d₁ d₂ : Type*} [Fintype d₁] [Fintype d₂]
    [DecidableEq d₁] [DecidableEq d₂]
    (ρ₁ : G →* Matrix.GeneralLinearGroup d₁ S) (ρ₂ : G →* Matrix.GeneralLinearGroup d₂ S)
    (g : G) (X : BlockGMAAdjoint ρ₁ ρ₂ S) :
    blockGMAAdjointLinHomEquiv ρ₁ ρ₂ (g • X) =
      ((ofMatrixGL ρ₂).linHom (ofMatrixGL ρ₁)) g
        (blockGMAAdjointLinHomEquiv ρ₁ ρ₂ X) := by
  apply LinearMap.ext; intro v
  rw [Representation.linHom_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    blockGMAAdjointLinHomEquiv_apply, blockGMAAdjointLinHomEquiv_apply,
    blockGMAAdjointEquivHomTensor_smul_group]
  let φ : ((d₁ → S) ⊗[S] S) →ₗ[S] (d₁ → S) :=
    (TensorProduct.rid S (d₁ → S)).toLinearMap.comp ((matrixRepTensor (M := S) ρ₁).ρ g)
  have hterm : ∀ t : (d₁ → S) ⊗[S] S,
      φ t = ofMatrixGL ρ₁ g (TensorProduct.rid S (d₁ → S) t) := fun t ↦ by
    induction t using TensorProduct.inductionOn with
    | tmul a b =>
      change TensorProduct.rid S (d₁ → S) ((matrixRepTensor (M := S) ρ₁).ρ g (a ⊗ₜ[S] b)) = _
      rw [matrixRepTensor_ρ_apply, TensorProduct.rid_tmul, TensorProduct.rid_tmul, map_smul,
        ofMatrixGL_apply_apply]
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  exact hterm (blockGMAAdjointEquivHomTensor S X (ofMatrixGL ρ₂ g⁻¹ v))

/-- Canonical `k`-linear equivalence `H¹(G, BlockGMAAdjoint ρ₁ ρ₂ k) ≃ₗ[k] H¹(G, Hom_k(ρ₂, ρ₁))`
for any `DistribMulAction G ((d₂ → k) →ₗ[k] (d₁ → k))` agreeing with `Representation.linHom`. -/
public noncomputable def firstCohomologyBlockGMAAdjointEquivHom
    {k G : Type*} [Field k] [Group G] {d₁ d₂ : Type*} [Fintype d₁] [Fintype d₂]
    [DecidableEq d₁] [DecidableEq d₂]
    (ρ₁ : G →* Matrix.GeneralLinearGroup d₁ k) (ρ₂ : G →* Matrix.GeneralLinearGroup d₂ k)
    [DistribMulAction G ((d₂ → k) →ₗ[k] (d₁ → k))]
    [SMulCommClass G k ((d₂ → k) →ₗ[k] (d₁ → k))]
    (hact : ∀ (g : G) (φ : (d₂ → k) →ₗ[k] (d₁ → k)),
      g • φ = ((ofMatrixGL ρ₂).linHom (ofMatrixGL ρ₁)) g φ) :
    FirstCohomology G (BlockGMAAdjoint ρ₁ ρ₂ k) ≃ₗ[k]
      FirstCohomology G ((d₂ → k) →ₗ[k] (d₁ → k)) :=
  firstCohomologyEquivOfLinearEquiv (blockGMAAdjointLinHomEquiv ρ₁ ρ₂) fun g X ↦ by
    rw [blockGMAAdjointLinHomEquiv_linHom, hact]

/-- **Ribet Extension Class in `H¹(G, Hom_k(ρbar₂, ρbar₁))`**: under the hypotheses of
`exists_nonzero_hom_firstCohomology_of_semisimplification`, constructs an injective
`(ResidueField R)`-linear embedding `(ResidueField R) →ₗ[ResidueField R]
H¹(G, Hom_k(ρbar₂, ρbar₁))` (with respect to the canonical conjugation `linHom` `G`-action). -/
public theorem exists_nonzero_firstCohomology_linHom_of_semisimplification
    {R K G V d₁ d₂ : Type*}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [IsAdicComplete (maximalIdeal R) R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    [Group G] [AddCommGroup V] [Module R V] [Module K V] [IsScalarTower R K V]
    [Fintype d₁] [Fintype d₂] [DecidableEq d₁] [DecidableEq d₂] [Nonempty d₁] [Nonempty d₂]
    (ρ : Representation K G V) [Representation.IsIrreducible ρ]
    (Λ : Submodule R V) [Λ.IsFullLattice K] (hΛ : ∀ g : G, ∀ x ∈ Λ, ρ g x ∈ Λ)
    (ρ₁ : G →* Matrix.GeneralLinearGroup d₁ (ResidueField R))
    (ρ₂ : G →* Matrix.GeneralLinearGroup d₂ (ResidueField R))
    (hss :
      (∃ (A₁ : Submodule R V) (hA₁ : ∀ g : G, ∀ x ∈ A₁, ρ g x ∈ A₁)
        (hlo : maximalIdeal R • Λ ≤ A₁) (hup : A₁ ≤ Λ),
        Nonempty ((latticeQuotientRep ρ hup hΛ hA₁).Equiv
          ((ofMatrixGL ρ₁).restrictScalars R)) ∧
        Nonempty ((latticeQuotientRep ρ hlo hA₁ (maximalIdeal_smul_stable ρ hΛ)).Equiv
          ((ofMatrixGL ρ₂).restrictScalars R))) ∨
      Nonempty ((latticeQuotientRep ρ (ideal_pow_smul_le_self (maximalIdeal R) Λ) hΛ
        (maximalIdeal_smul_stable ρ hΛ)).Equiv
        (((ofMatrixGL ρ₁).restrictScalars R).prod
          ((ofMatrixGL ρ₂).restrictScalars R))) ∨
      (∃ (A₁ : Submodule R V) (hA₁ : ∀ g : G, ∀ x ∈ A₁, ρ g x ∈ A₁)
        (hlo : maximalIdeal R • Λ ≤ A₁) (hup : A₁ ≤ Λ),
        Nonempty ((latticeQuotientRep ρ hlo hA₁ (maximalIdeal_smul_stable ρ hΛ)).Equiv
          ((ofMatrixGL ρ₁).restrictScalars R)) ∧
        Nonempty ((latticeQuotientRep ρ hup hΛ hA₁).Equiv
          ((ofMatrixGL ρ₂).restrictScalars R)))) :
    let k := ResidueField R
    let _ : DistribMulAction G ((d₂ → k) →ₗ[k] (d₁ → k)) :=
      DistribMulAction.compHom ((d₂ → k) →ₗ[k] (d₁ → k))
        ((ofMatrixGL ρ₂).linHom (ofMatrixGL ρ₁))
    let _ : SMulCommClass G k ((d₂ → k) →ₗ[k] (d₁ → k)) :=
      { smul_comm := fun g c φ ↦ by
          change ((ofMatrixGL ρ₂).linHom (ofMatrixGL ρ₁)) g (c • φ) =
            c • ((ofMatrixGL ρ₂).linHom (ofMatrixGL ρ₁)) g φ
          exact map_smul _ c φ }
    ∃ f : k →ₗ[k] FirstCohomology G ((d₂ → k) →ₗ[k] (d₁ → k)),
      f ≠ 0 ∧ Function.Injective f := by
  intro k _ _
  obtain ⟨fR, _, hfR_inj⟩ :=
    exists_nonzero_hom_firstCohomology_of_semisimplification ρ Λ hΛ ρ₁ ρ₂ hss
  let eH := firstCohomologyBlockGMAAdjointEquivHom ρ₁ ρ₂ fun _ _ ↦ rfl
  let fBase : k →ₗ[k] FirstCohomology G (BlockGMAAdjoint ρ₁ ρ₂ k) :=
    { toFun := fun c ↦ c • fR 1
      map_add' := fun a b ↦ add_smul a b (fR 1)
      map_smul' := fun a b ↦ mul_smul a b (fR 1) }
  let f : k →ₗ[k] FirstCohomology G ((d₂ → k) →ₗ[k] (d₁ → k)) :=
    eH.toLinearMap.comp fBase
  have hf_inj : Function.Injective f := by
    refine eH.injective.comp ?_
    rw [injective_iff_map_eq_zero]; intro c hc
    by_contra hc0
    have h1 : fR 1 = 0 := by
      calc fR 1 = c⁻¹ • (c • fR 1) := by rw [← mul_smul, inv_mul_cancel₀ hc0, one_smul]
        _ = c⁻¹ • fBase c := rfl
        _ = 0 := by rw [hc, smul_zero]
    exact one_ne_zero (hfR_inj (h1.trans (map_zero fR).symm))
  refine ⟨f, fun hf0 ↦ ?_, hf_inj⟩
  have h1 := congrArg (fun g : k →ₗ[k] _ ↦ g 1) hf0
  exact one_ne_zero (hf_inj (h1.trans (map_zero f).symm))

end RibetHomTransport

end PaperLib.NumberTheory.GaloisDeformation
