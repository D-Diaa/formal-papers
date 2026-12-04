module

public import TauCeti.RingTheory.Affinoid.Basic
public import TauCeti.RingTheory.Huber.BanachModule.CompletedTensor
public import TauCeti.RingTheory.Huber.Basic

import PaperLib.RingTheory.Affinoid.BanachModule.Basic
import TauCeti.RingTheory.Affinoid.Continuity
import TauCeti.Topology.Algebra.Module.ModuleTopology

/-!
# Symmetry and No-Completion Comparison for Completed Module Tensor Products

We construct the canonical symmetry isomorphism
`Huber.BanachModule.CompletedTensor.comm : CompletedTensor A V W ≃L[A] CompletedTensor A W V`
over any commutative topological ring `A`, and prove the no-completion comparison theorem along
any continuous homomorphism `A → B` into a complete Hausdorff Noetherian Tate ring `B`: for a
finite `A`-module `M` and a finite `B`-module `N` carrying their canonical module topologies,
`N ⊗[A] M` is finite over `B` and `toCompletion A N M` induces a topological `A`-linear
isomorphism `N ⊗[A] M ≃L[A] CompletedTensor A N M` (together with symmetric `M ⊗[A] N`
counterparts, same-ring `B = A` and base-change `N = B` specializations, and affinoid
`K`-algebra specializations). All results are proved under standard Lean axioms.

## Main declarations

* `Huber.BanachModule.CompletedTensor.comm`,
  `Huber.BanachModule.CompletedTensor.comm_tmul`,
  `Huber.BanachModule.CompletedTensor.comm_toCompletion`,
  `Huber.BanachModule.CompletedTensor.comm_comm`,
  `Huber.BanachModule.CompletedTensor.comm_symm`,
  `Huber.BanachModule.CompletedTensor.comm_map`,
  `Huber.BanachModule.CompletedTensor.finite_tensorProduct_of_isScalarTower`,
  `Huber.BanachModule.CompletedTensor.symmModuleTopology`,
  `Huber.BanachModule.CompletedTensor.continuous_tmul_of_isModuleTopology`,
  `Huber.BanachModule.CompletedTensor.continuous_toCompletion_of_isModuleTopology`,
  `Huber.BanachModule.CompletedTensor.finiteModuleContinuousLinearEquiv`,
  `Huber.BanachModule.CompletedTensor.finiteModuleContinuousLinearEquiv_apply`,
  `Huber.BanachModule.CompletedTensor.finiteModuleContinuousLinearEquiv_symm_tmul`,
  `Huber.BanachModule.CompletedTensor.finiteModuleContinuousLinearEquiv_symm_toCompletion`,
  `Huber.BanachModule.CompletedTensor.toCompletion_bijective_of_finite_right`,
  `Huber.BanachModule.CompletedTensor.toCompletion_bijective_of_finite_left`,
  `Huber.BanachModule.CompletedTensor.finiteModuleLinearEquivSymm`,
  `Huber.BanachModule.CompletedTensor.finiteModuleLinearEquivSymm_apply`,
  `Huber.BanachModule.CompletedTensor.finiteModuleLinearEquivSymm_symm_tmul`,
  `Huber.BanachModule.CompletedTensor.finiteModuleContinuousLinearEquivSymm`,
  `Huber.BanachModule.CompletedTensor.finiteModuleContinuousLinearEquivSymm_apply`,
  `Huber.BanachModule.CompletedTensor.finiteModuleContinuousLinearEquivSymm_symm_tmul`,
  `Huber.BanachModule.CompletedTensor.toCompletion_bijective_of_finite`,
  `Huber.BanachModule.CompletedTensor.finiteContinuousLinearEquiv`,
  `Huber.BanachModule.CompletedTensor.finiteContinuousLinearEquiv_apply`,
  `Huber.BanachModule.CompletedTensor.finiteContinuousLinearEquiv_symm_tmul`,
  `Huber.BanachModule.CompletedTensor.baseChangeContinuousLinearEquiv`,
  `Huber.BanachModule.CompletedTensor.baseChangeRightLinearEquiv`,
  `Huber.BanachModule.CompletedTensor.baseChangeRightContinuousLinearEquiv`,
  `Huber.BanachModule.CompletedTensor.baseChangeContinuousLinearEquiv_apply`,
  `Huber.BanachModule.CompletedTensor.baseChangeContinuousLinearEquiv_symm_tmul`,
  `Huber.BanachModule.CompletedTensor.baseChangeRightLinearEquiv_apply`,
  `Huber.BanachModule.CompletedTensor.baseChangeRightLinearEquiv_symm_tmul`,
  `Huber.BanachModule.CompletedTensor.baseChangeRightContinuousLinearEquiv_apply`,
  `Huber.BanachModule.CompletedTensor.baseChangeRightContinuousLinearEquiv_symm_tmul`.
* `IsAffinoidAlgebra.continuous_algebraMap`,
  `IsAffinoidAlgebra.finiteModuleCompletedTensorEquiv`,
  `IsAffinoidAlgebra.finiteModuleCompletedTensorEquiv_apply`,
  `IsAffinoidAlgebra.finiteModuleCompletedTensorEquiv_symm_tmul`,
  `IsAffinoidAlgebra.baseChangeCompletedTensorEquiv`,
  `IsAffinoidAlgebra.baseChangeCompletedTensorEquiv_apply`,
  `IsAffinoidAlgebra.baseChangeCompletedTensorEquiv_symm_tmul`,
  `IsAffinoidAlgebra.baseChangeRightCompletedTensorLinearEquiv`,
  `IsAffinoidAlgebra.baseChangeRightCompletedTensorLinearEquiv_apply`,
  `IsAffinoidAlgebra.baseChangeRightCompletedTensorLinearEquiv_symm_tmul`,
  `IsAffinoidAlgebra.baseChangeRightCompletedTensorEquiv`,
  `IsAffinoidAlgebra.baseChangeRightCompletedTensorEquiv_apply`,
  `IsAffinoidAlgebra.baseChangeRightCompletedTensorEquiv_symm_tmul`,
  `IsAffinoidAlgebra.finiteCompletedTensorEquiv`,
  `IsAffinoidAlgebra.finiteCompletedTensorEquiv_apply`,
  `IsAffinoidAlgebra.finiteCompletedTensorEquiv_symm_tmul`.
-/

public section

open TensorProduct
open scoped Uniformity

namespace Huber.BanachModule.CompletedTensor

open TauCeti.Huber
open TauCeti.Huber.BanachModule.CompletedTensor

section Symmetry

variable (A : Type*) [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
  (V : Type*) [AddCommGroup V] [Module A V] [TopologicalSpace V]
  (W : Type*) [AddCommGroup W] [Module A W] [TopologicalSpace W]

private noncomputable def commCLM :
    TauCeti.Huber.BanachModule.CompletedTensor A V W →L[A]
      TauCeti.Huber.BanachModule.CompletedTensor A W V :=
  lift (tmul A W V).flip (((continuous_tmul A W V).comp continuous_swap).congr fun _ ↦ rfl)

private theorem commCLM_comp_commCLM :
    (commCLM A W V).comp (commCLM A V W) =
      ContinuousLinearMap.id A (TauCeti.Huber.BanachModule.CompletedTensor A V W) := by
  ext v w; simp [commCLM]

/-- **Symmetry of the completed module tensor product**: over a commutative topological ring `A`,
exchanging the factors gives `V ⊗̂_A W ≃L[A] W ⊗̂_A V` sending `v ⊗̂ w` to `w ⊗̂ v`. -/
noncomputable def comm :
    TauCeti.Huber.BanachModule.CompletedTensor A V W ≃L[A]
      TauCeti.Huber.BanachModule.CompletedTensor A W V :=
  ContinuousLinearEquiv.equivOfInverse' (commCLM A V W) (commCLM A W V)
    (commCLM_comp_commCLM A W V) (commCLM_comp_commCLM A V W)

/-- `CompletedTensor.comm A V W` maps `tmul A V W v w` to `tmul A W V w v`. -/
@[simp, grind =]
theorem comm_tmul (v : V) (w : W) : comm A V W (tmul A V W v w) = tmul A W V w v := by
  simp [comm, commCLM]

/-- `CompletedTensor.comm A V W` intertwines `toCompletion` with `TensorProduct.comm A V W`. -/
@[simp, grind =]
theorem comm_toCompletion (x : V ⊗[A] W) :
    comm A V W (toCompletion A V W x) = toCompletion A W V (TensorProduct.comm A V W x) := by
  induction x using TensorProduct.inductionOn with
  | tmul v w => simp
  | add x y hx hy => simp only [map_add, hx, hy]

/-- Applying `CompletedTensor.comm` twice yields the identity. -/
@[simp, grind =]
theorem comm_comm (z : TauCeti.Huber.BanachModule.CompletedTensor A V W) :
    comm A W V (comm A V W z) = z :=
  DFunLike.congr_fun (commCLM_comp_commCLM A V W) z

/-- The inverse of `CompletedTensor.comm A V W` is `CompletedTensor.comm A W V`. -/
@[simp, grind =]
theorem comm_symm : (comm A V W).symm = comm A W V := by
  ext z; exact (comm A V W).symm_apply_eq.mpr (comm_comm A W V z).symm

/-- `comm` intertwines `CompletedTensor.map f g` with `CompletedTensor.map g f`. -/
theorem comm_map {V' : Type*} [AddCommGroup V'] [Module A V'] [TopologicalSpace V']
    {W' : Type*} [AddCommGroup W'] [Module A W'] [TopologicalSpace W']
    (f : V →L[A] V') (g : W →L[A] W')
    (z : TauCeti.Huber.BanachModule.CompletedTensor A V W) :
    comm A V' W' (map f g z) = map g f (comm A V W z) := by
  suffices (comm A V' W' :
      TauCeti.Huber.BanachModule.CompletedTensor A V' W' →L[A]
        TauCeti.Huber.BanachModule.CompletedTensor A W' V').comp (map f g) =
      (map g f).comp (comm A V W :
        TauCeti.Huber.BanachModule.CompletedTensor A V W →L[A]
          TauCeti.Huber.BanachModule.CompletedTensor A W V) from
    DFunLike.congr_fun this z
  ext v w; simp

end Symmetry

section FiniteComparison

/-- For an `A`-algebra `B`, a finite `A`-module `M`, and a finite `B`-module `N` forming a scalar
tower over `A`, the algebraic tensor product `N ⊗[A] M` is a finite `B`-module. -/
theorem finite_tensorProduct_of_isScalarTower
    {A B M N : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [AddCommGroup M] [Module A M] [Module.Finite A M]
    [AddCommGroup N] [Module A N] [Module B N] [IsScalarTower A B N] [Module.Finite B N] :
    Module.Finite B (N ⊗[A] M) := by
  obtain ⟨s, q, hq⟩ := Module.Finite.exists_fin' B N
  obtain ⟨r, p, hp⟩ := Module.Finite.exists_fin' A M
  refine Module.Finite.of_surjective
    (Fintype.linearCombination B fun ji : Fin s × Fin r ↦
      q (Pi.single ji.1 1) ⊗ₜ[A] p (Pi.single ji.2 1)) fun z ↦ ?_
  induction z using TensorProduct.inductionOn with
  | tmul y m =>
    obtain ⟨b, rfl⟩ := hq y; obtain ⟨a, rfl⟩ := hp m
    refine ⟨fun ji ↦ b ji.1 * algebraMap A B (a ji.2), ?_⟩
    change ∑ ji : Fin s × Fin r, (b ji.1 * algebraMap A B (a ji.2)) •
      (q (Pi.single ji.1 1) ⊗ₜ[A] p (Pi.single ji.2 1)) = q b ⊗ₜ[A] p a
    rw [Fintype.sum_prod_type]
    conv_rhs => rw [pi_eq_sum_univ' b, pi_eq_sum_univ' a]
    rw [map_sum, map_sum, sum_tmul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [tmul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [q.map_smul, p.map_smul,
      ← TensorProduct.smul_tmul (a i) (b j • q (Pi.single j 1)) (p (Pi.single i 1)),
      ← algebraMap_smul B (a i), smul_smul, mul_comm, smul_tmul']
  | add x y ihx ihy =>
    obtain ⟨cx, hcx⟩ := ihx; obtain ⟨cy, hcy⟩ := ihy
    exact ⟨cx + cy, by rw [map_add, hcx, hcy]⟩

/-- The canonical `B`-module topology on `N ⊗[A] M` transported to `M ⊗[A] N` along
`TensorProduct.comm A M N`. -/
@[expose, instance_reducible]
noncomputable def symmModuleTopology (A B M N : Type*) [CommRing A] [CommRing B] [Algebra A B]
    [TopologicalSpace B] [AddCommGroup M] [Module A M]
    [AddCommGroup N] [Module A N] [Module B N] [IsScalarTower A B N] :
    TopologicalSpace (M ⊗[A] N) :=
  TopologicalSpace.induced (TensorProduct.comm A M N) (moduleTopology B (N ⊗[A] M))

section Continuity

private theorem q_tmul_p_eq_sum {A B M N : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N] [Module B N] [IsScalarTower A B N]
    {s r : ℕ} (q : (Fin s → B) →ₗ[B] N) (p : (Fin r → A) →ₗ[A] M)
    (b : Fin s → B) (a : Fin r → A) :
    q b ⊗ₜ[A] p a =
      ∑ j : Fin s, ∑ i : Fin r,
        (b j * algebraMap A B (a i)) • (q (Pi.single j 1) ⊗ₜ[A] p (Pi.single i 1)) := by
  conv_lhs => rw [pi_eq_sum_univ' b, pi_eq_sum_univ' a]
  rw [map_sum, map_sum, sum_tmul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [tmul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [q.map_smul, p.map_smul,
    ← TensorProduct.smul_tmul (a i) (b j • q (Pi.single j 1)) (p (Pi.single i 1)),
    ← algebraMap_smul B (a i), smul_smul, mul_comm, ← smul_tmul']

variable {A B M N : Type*} [CommRing A] [CommRing B] [Algebra A B]
  [AddCommGroup M] [Module A M] [Module.Finite A M]
  [AddCommGroup N] [Module A N] [Module B N] [IsScalarTower A B N] [Module.Finite B N]
  [TopologicalSpace A] [TopologicalSpace B] [IsTopologicalRing B]
  [TopologicalSpace M] [TopologicalSpace N]
  [TopologicalSpace (N ⊗[A] M)] [IsModuleTopology B (N ⊗[A] M)]

/-- When `N ⊗[A] M` carries `IsModuleTopology B` and `algebraMap A B` is continuous,
`(y, m) ↦ y ⊗ₜ[A] m` is jointly continuous. -/
theorem continuous_tmul_of_isModuleTopology [IsTopologicalRing A]
    [IsModuleTopology A M] [IsModuleTopology B N] (hφ : Continuous (algebraMap A B)) :
    Continuous fun x : N × M ↦ x.1 ⊗ₜ[A] x.2 := by
  have _ : ContinuousAdd (N ⊗[A] M) := IsModuleTopology.toContinuousAdd B (N ⊗[A] M)
  obtain ⟨s, q, hq⟩ := Module.Finite.exists_fin' B N
  obtain ⟨r, p, hp⟩ := Module.Finite.exists_fin' A M
  rw [((IsModuleTopology.isOpenQuotientMap_of_surjective hq).prodMap
    (IsModuleTopology.isOpenQuotientMap_of_surjective hp)).isQuotientMap.continuous_iff]
  have hfn : (fun x : N × M ↦ x.1 ⊗ₜ[A] x.2) ∘ Prod.map q p = fun x ↦
      ∑ j : Fin s, ∑ i : Fin r,
        (x.1 j * algebraMap A B (x.2 i)) • (q (Pi.single j 1) ⊗ₜ[A] p (Pi.single i 1)) :=
    funext fun x ↦ q_tmul_p_eq_sum q p x.1 x.2
  rw [hfn]
  refine continuous_finsetSum _ fun j _ ↦ continuous_finsetSum _ fun i _ ↦ ?_
  have hscalar : Continuous fun x : (Fin s → B) × (Fin r → A) ↦
      x.1 j * algebraMap A B (x.2 i) :=
    ((continuous_apply j).comp continuous_fst).mul
      (hφ.comp ((continuous_apply i).comp continuous_snd))
  exact ContinuousSMul.continuous_smul.comp (hscalar.prodMk continuous_const)

/-- When `N ⊗[A] M` carries `IsModuleTopology B` and `N` has `ContinuousSMul B N`,
`toCompletion A N M : N ⊗[A] M → CompletedTensor A N M` is continuous. -/
theorem continuous_toCompletion_of_isModuleTopology [ContinuousSMul B N] :
    Continuous (toCompletion A N M) := by
  obtain ⟨s, q, hq⟩ := Module.Finite.exists_fin' B N
  obtain ⟨r, p, hp⟩ := Module.Finite.exists_fin' A M
  let v : Fin s × Fin r → N ⊗[A] M := fun ji ↦ q (Pi.single ji.1 1) ⊗ₜ[A] p (Pi.single ji.2 1)
  let Φ : (Fin s × Fin r → B) →ₗ[B] N ⊗[A] M := Fintype.linearCombination B v
  have hΦ_surj : Function.Surjective Φ := fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul y m =>
      obtain ⟨b, rfl⟩ := hq y; obtain ⟨a, rfl⟩ := hp m
      refine ⟨fun ji ↦ b ji.1 * algebraMap A B (a ji.2), ?_⟩
      change ∑ ji : Fin s × Fin r, (b ji.1 * algebraMap A B (a ji.2)) • v ji = q b ⊗ₜ[A] p a
      rw [Fintype.sum_prod_type]; exact (q_tmul_p_eq_sum q p b a).symm
    | add x y ihx ihy =>
      obtain ⟨cx, hcx⟩ := ihx; obtain ⟨cy, hcy⟩ := ihy
      exact ⟨cx + cy, by rw [map_add, hcx, hcy]⟩
  rw [(IsModuleTopology.isOpenQuotientMap_of_surjective hΦ_surj).isQuotientMap.continuous_iff]
  have hcomp : ⇑(toCompletion A N M) ∘ ⇑Φ = fun c : Fin s × Fin r → B ↦
      ∑ ji : Fin s × Fin r, tmul A N M (c ji • q (Pi.single ji.1 1)) (p (Pi.single ji.2 1)) := by
    ext c
    simp only [Function.comp_apply, Φ, Fintype.linearCombination_apply, v, map_sum, smul_tmul',
      toCompletion_tmul]
  rw [hcomp]
  exact continuous_finsetSum _ fun ji _ ↦
    (continuous_tmul A N M).comp
      (((continuous_apply ji).smul continuous_const).prodMk continuous_const)

end Continuity

section TateBase

variable {A : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
  {B : Type*} [CommRing B] [UniformSpace B] [IsUniformAddGroup B] [IsTopologicalRing B]
  [CompleteSpace B] [T0Space B] [IsTateRing B] [IsNoetherianRing B] [Algebra A B]
  {M : Type*} [AddCommGroup M] [Module A M] [Module.Finite A M]
  [TopologicalSpace M] [IsModuleTopology A M]
  {N : Type*} [AddCommGroup N] [Module A N] [Module B N] [IsScalarTower A B N]
  [Module.Finite B N] [TopologicalSpace N] [IsModuleTopology B N]

section WithTensorTopology

variable [TopologicalSpace (N ⊗[A] M)] [IsModuleTopology B (N ⊗[A] M)]

private noncomputable def inverseFromCompletion (hφ : Continuous (algebraMap A B)) :
    TauCeti.Huber.BanachModule.CompletedTensor A N M →L[A] N ⊗[A] M := by
  have : Module.Finite B (N ⊗[A] M) := finite_tensorProduct_of_isScalarTower
  have hτ : ‹TopologicalSpace (N ⊗[A] M)› = moduleTopology B (N ⊗[A] M) :=
    eq_moduleTopology B (N ⊗[A] M)
  let _ : IsTopologicalAddGroup (N ⊗[A] M) := IsModuleTopology.isTopologicalAddGroup B (N ⊗[A] M)
  let _ : UniformSpace (N ⊗[A] M) := IsTopologicalAddGroup.rightUniformSpace (N ⊗[A] M)
  have _ : IsUniformAddGroup (N ⊗[A] M) := isUniformAddGroup_of_addCommGroup
  have _ : FirstCountableTopology B :=
    have : (𝓤 B).IsCountablyGenerated := IsUniformAddGroup.uniformity_countably_generated
    inferInstance
  have _ : CompleteSpace (N ⊗[A] M) := by subst hτ; exact TauCeti.completeSpace_moduleTopology
  have _ : T2Space (N ⊗[A] M) :=
    Huber.IsTateRing.t2Space_of_isModuleTopology (A := B) (M := N ⊗[A] M)
  have _ : NonarchimedeanAddGroup (N ⊗[A] M) :=
    hτ ▸ TauCeti.nonarchimedeanAddGroup_moduleTopology
  have _ : ContinuousSMul A (N ⊗[A] M) :=
    ⟨((hφ.comp continuous_fst).smul continuous_snd).congr fun _ ↦ algebraMap_smul B _ _⟩
  exact lift (TensorProduct.mk A N M) ((continuous_tmul_of_isModuleTopology hφ).congr fun _ ↦ rfl)

/-- **No-completion theorem for finite modules (`N ⊗[A] M ≃L[A] N ⊗̂_A M`).** Along a continuous
homomorphism `A → B` into a complete Hausdorff Noetherian Tate ring `B`, `N ⊗[A] M` with
`IsModuleTopology B` is topologically `A`-linearly isomorphic to `CompletedTensor A N M`. -/
noncomputable def finiteModuleContinuousLinearEquiv (hφ : Continuous (algebraMap A B)) :
    N ⊗[A] M ≃L[A] TauCeti.Huber.BanachModule.CompletedTensor A N M := by
  have hleft (x : N ⊗[A] M) : inverseFromCompletion hφ (toCompletion A N M x) = x := by
    induction x using TensorProduct.inductionOn with
    | tmul y m => simp [inverseFromCompletion]
    | add x y hx hy => simp only [map_add, hx, hy]
  have hright (z : TauCeti.Huber.BanachModule.CompletedTensor A N M) :
      toCompletion A N M (inverseFromCompletion hφ z) = z :=
    (denseRange_toCompletion A N M).induction_on z
      (isClosed_eq ((continuous_toCompletion_of_isModuleTopology (B := B)).comp
        (inverseFromCompletion hφ).continuous) continuous_id)
      fun x ↦ congrArg (toCompletion A N M) (hleft x)
  exact ContinuousLinearEquiv.equivOfInverse
    ⟨toCompletion A N M, continuous_toCompletion_of_isModuleTopology (B := B)⟩
    (inverseFromCompletion hφ) hleft hright

/-- Evaluating `finiteModuleContinuousLinearEquiv hφ` agrees with `toCompletion A N M`. -/
@[simp, grind =]
theorem finiteModuleContinuousLinearEquiv_apply (hφ : Continuous (algebraMap A B))
    (x : N ⊗[A] M) : finiteModuleContinuousLinearEquiv hφ x = toCompletion A N M x := (rfl)

/-- The inverse of `finiteModuleContinuousLinearEquiv hφ` sends `tmul A N M y m` to `y ⊗ₜ[A] m`. -/
@[simp, grind =]
theorem finiteModuleContinuousLinearEquiv_symm_tmul (hφ : Continuous (algebraMap A B))
    (y : N) (m : M) :
    (finiteModuleContinuousLinearEquiv hφ).symm (tmul A N M y m) = y ⊗ₜ[A] m :=
  (finiteModuleContinuousLinearEquiv hφ).symm_apply_eq.mpr (by simp)

/-- The inverse of `finiteModuleContinuousLinearEquiv hφ` is left-inverse to `toCompletion A N M`.
-/
@[simp, grind =]
theorem finiteModuleContinuousLinearEquiv_symm_toCompletion (hφ : Continuous (algebraMap A B))
    (x : N ⊗[A] M) :
    (finiteModuleContinuousLinearEquiv hφ).symm (toCompletion A N M x) = x :=
  (finiteModuleContinuousLinearEquiv hφ).symm_apply_apply x

end WithTensorTopology

/-- **No-completion theorem for finite modules (bijectivity, right `A`-factor).** -/
theorem toCompletion_bijective_of_finite_right (hφ : Continuous (algebraMap A B)) :
    Function.Bijective (toCompletion A N M) := by
  let _ : TopologicalSpace (N ⊗[A] M) := moduleTopology B (N ⊗[A] M)
  have _ : IsModuleTopology B (N ⊗[A] M) := ⟨rfl⟩
  exact (finiteModuleContinuousLinearEquiv (B := B) hφ).bijective

/-- **Symmetric bijectivity (`M ⊗[A] N → M ⊗̂_A N`).** -/
theorem toCompletion_bijective_of_finite_left (hφ : Continuous (algebraMap A B)) :
    Function.Bijective (toCompletion A M N) := by
  have hcomp : ⇑(toCompletion A M N) =
      ⇑(comm A N M) ∘ ⇑(toCompletion A N M) ∘ ⇑(TensorProduct.comm A M N) := by
    ext x; simp [← comm_toCompletion]
  rw [hcomp]
  exact (comm A N M).bijective.comp
    ((toCompletion_bijective_of_finite_right hφ).comp (TensorProduct.comm A M N).bijective)

/-- **Symmetric algebraic `A`-linear isomorphism `M ⊗[A] N ≃ₗ[A] M ⊗̂_A N`.** -/
noncomputable def finiteModuleLinearEquivSymm (hφ : Continuous (algebraMap A B)) :
    M ⊗[A] N ≃ₗ[A] TauCeti.Huber.BanachModule.CompletedTensor A M N :=
  LinearEquiv.ofBijective (toCompletion A M N) (toCompletion_bijective_of_finite_left hφ)

/-- Evaluating `finiteModuleLinearEquivSymm hφ` agrees with `toCompletion A M N`. -/
@[simp, grind =]
theorem finiteModuleLinearEquivSymm_apply (hφ : Continuous (algebraMap A B)) (x : M ⊗[A] N) :
    finiteModuleLinearEquivSymm hφ x = toCompletion A M N x := (rfl)

/-- The inverse of `finiteModuleLinearEquivSymm hφ` sends `tmul A M N m y` to `m ⊗ₜ[A] y`. -/
@[simp, grind =]
theorem finiteModuleLinearEquivSymm_symm_tmul (hφ : Continuous (algebraMap A B)) (m : M) (y : N) :
    (finiteModuleLinearEquivSymm hφ).symm (tmul A M N m y) = m ⊗ₜ[A] y :=
  (finiteModuleLinearEquivSymm hφ).symm_apply_eq.mpr (by simp)

/-- **Symmetric topological `A`-linear isomorphism `M ⊗[A] N ≃L[A] M ⊗̂_A N`** for
`symmModuleTopology A B M N`. -/
noncomputable def finiteModuleContinuousLinearEquivSymm (hφ : Continuous (algebraMap A B)) :
    @ContinuousLinearEquiv A A _ _ (RingHom.id A) (RingHom.id A) _ _
      (M ⊗[A] N) (symmModuleTopology A B M N) _
      (TauCeti.Huber.BanachModule.CompletedTensor A M N) _ _ _ _ := by
  let _ : TopologicalSpace (N ⊗[A] M) := moduleTopology B (N ⊗[A] M)
  have _ : IsModuleTopology B (N ⊗[A] M) := ⟨rfl⟩
  let _ : TopologicalSpace (M ⊗[A] N) := symmModuleTopology A B M N
  have hc₂ : Continuous (TensorProduct.comm A M N).symm := by
    refine continuous_induced_rng.mpr ?_
    have hid : ⇑(TensorProduct.comm A M N) ∘ ⇑(TensorProduct.comm A M N).symm = id :=
      funext fun z ↦ (TensorProduct.comm A M N).apply_symm_apply z
    rw [hid]; exact continuous_id
  let eComm : M ⊗[A] N ≃L[A] N ⊗[A] M :=
    { TensorProduct.comm A M N with
      continuous_toFun := continuous_induced_dom
      continuous_invFun := hc₂ }
  exact (eComm.trans (finiteModuleContinuousLinearEquiv (B := B) hφ)).trans (comm A N M)

/-- Evaluating `finiteModuleContinuousLinearEquivSymm hφ` agrees with `toCompletion A M N`. -/
@[simp, grind =]
theorem finiteModuleContinuousLinearEquivSymm_apply (hφ : Continuous (algebraMap A B))
    (x : M ⊗[A] N) : finiteModuleContinuousLinearEquivSymm hφ x = toCompletion A M N x := by
  simp [finiteModuleContinuousLinearEquivSymm, comm_toCompletion]

/-- The inverse of `finiteModuleContinuousLinearEquivSymm hφ` sends `tmul A M N m y` to
`m ⊗ₜ[A] y`. -/
theorem finiteModuleContinuousLinearEquivSymm_symm_tmul (hφ : Continuous (algebraMap A B))
    (m : M) (y : N) :
    @ContinuousLinearEquiv.symm A A _ _ (RingHom.id A) (RingHom.id A) _ _
      (M ⊗[A] N) (symmModuleTopology A B M N) _
      (TauCeti.Huber.BanachModule.CompletedTensor A M N) _ _ _ _
      (finiteModuleContinuousLinearEquivSymm hφ) (tmul A M N m y) = m ⊗ₜ[A] y := by
  let _ : TopologicalSpace (M ⊗[A] N) := symmModuleTopology A B M N
  exact (finiteModuleContinuousLinearEquivSymm hφ).symm_apply_eq.mpr (by simp)

end TateBase

end FiniteComparison

section SameRing

variable (A : Type*) [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
  [CompleteSpace A] [T0Space A] [IsTateRing A] [IsNoetherianRing A]
  (M : Type*) [AddCommGroup M] [Module A M] [Module.Finite A M]
  [TopologicalSpace M] [IsModuleTopology A M]
  (N : Type*) [AddCommGroup N] [Module A N] [Module.Finite A N]
  [TopologicalSpace N] [IsModuleTopology A N]

/-- **Same-ring specialization (`B = A`).** Over a complete Hausdorff Noetherian Tate ring `A`,
`toCompletion A M N` is bijective for finite `M, N`. -/
theorem toCompletion_bijective_of_finite : Function.Bijective (toCompletion A M N) :=
  toCompletion_bijective_of_finite_right (B := A) continuous_id

variable [TopologicalSpace (M ⊗[A] N)] [IsModuleTopology A (M ⊗[A] N)]

/-- **Same-ring specialization (`M ⊗[A] N ≃L[A] M ⊗̂_A N`).** -/
noncomputable def finiteContinuousLinearEquiv :
    M ⊗[A] N ≃L[A] TauCeti.Huber.BanachModule.CompletedTensor A M N :=
  finiteModuleContinuousLinearEquiv (B := A) continuous_id

variable {A M N}

/-- Evaluating `finiteContinuousLinearEquiv A M N` agrees with `toCompletion A M N`. -/
@[simp, grind =]
theorem finiteContinuousLinearEquiv_apply (x : M ⊗[A] N) :
    finiteContinuousLinearEquiv A M N x = toCompletion A M N x := (rfl)

/-- The inverse of `finiteContinuousLinearEquiv A M N` sends `tmul A M N m n` to `m ⊗ₜ[A] n`. -/
@[simp, grind =]
theorem finiteContinuousLinearEquiv_symm_tmul (m : M) (n : N) :
    (finiteContinuousLinearEquiv A M N).symm (tmul A M N m n) = m ⊗ₜ[A] n :=
  finiteModuleContinuousLinearEquiv_symm_tmul (B := A) continuous_id m n

end SameRing

section BaseChange

variable {A : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
  {B : Type*} [CommRing B] [UniformSpace B] [IsUniformAddGroup B] [IsTopologicalRing B]
  [CompleteSpace B] [T0Space B] [IsTateRing B] [IsNoetherianRing B] [Algebra A B]
  (M : Type*) [AddCommGroup M] [Module A M] [Module.Finite A M]
  [TopologicalSpace M] [IsModuleTopology A M]

/-- **Scalar-extension specialization (`B ⊗[A] M ≃L[A] B ⊗̂_A M`).** -/
noncomputable def baseChangeContinuousLinearEquiv (hφ : Continuous (algebraMap A B))
    [TopologicalSpace (B ⊗[A] M)] [IsModuleTopology B (B ⊗[A] M)] :
    B ⊗[A] M ≃L[A] TauCeti.Huber.BanachModule.CompletedTensor A B M :=
  finiteModuleContinuousLinearEquiv (N := B) hφ

/-- **Right scalar-extension specialization (`M ⊗[A] B ≃ₗ[A] M ⊗̂_A B`).** -/
noncomputable def baseChangeRightLinearEquiv (hφ : Continuous (algebraMap A B)) :
    M ⊗[A] B ≃ₗ[A] TauCeti.Huber.BanachModule.CompletedTensor A M B :=
  finiteModuleLinearEquivSymm (N := B) hφ

/-- **Right scalar-extension topological `A`-linear isomorphism (`M ⊗[A] B ≃L[A] M ⊗̂_A B`)** for
`symmModuleTopology A B M B`. -/
noncomputable def baseChangeRightContinuousLinearEquiv (hφ : Continuous (algebraMap A B)) :
    @ContinuousLinearEquiv A A _ _ (RingHom.id A) (RingHom.id A) _ _
      (M ⊗[A] B) (symmModuleTopology A B M B) _
      (TauCeti.Huber.BanachModule.CompletedTensor A M B) _ _ _ _ :=
  finiteModuleContinuousLinearEquivSymm (N := B) hφ

variable {M}

/-- Evaluating `baseChangeContinuousLinearEquiv M hφ` agrees with `toCompletion A B M`. -/
@[simp, grind =]
theorem baseChangeContinuousLinearEquiv_apply (hφ : Continuous (algebraMap A B))
    [TopologicalSpace (B ⊗[A] M)] [IsModuleTopology B (B ⊗[A] M)] (x : B ⊗[A] M) :
    baseChangeContinuousLinearEquiv M hφ x = toCompletion A B M x := (rfl)

/-- The inverse of `baseChangeContinuousLinearEquiv M hφ` sends `tmul A B M b m` to `b ⊗ₜ[A] m`.
-/
@[simp, grind =]
theorem baseChangeContinuousLinearEquiv_symm_tmul (hφ : Continuous (algebraMap A B))
    [TopologicalSpace (B ⊗[A] M)] [IsModuleTopology B (B ⊗[A] M)] (b : B) (m : M) :
    (baseChangeContinuousLinearEquiv M hφ).symm (tmul A B M b m) = b ⊗ₜ[A] m :=
  finiteModuleContinuousLinearEquiv_symm_tmul (N := B) hφ b m

/-- Evaluating `baseChangeRightLinearEquiv M hφ` agrees with `toCompletion A M B`. -/
@[simp, grind =]
theorem baseChangeRightLinearEquiv_apply (hφ : Continuous (algebraMap A B)) (x : M ⊗[A] B) :
    baseChangeRightLinearEquiv M hφ x = toCompletion A M B x := (rfl)

/-- The inverse of `baseChangeRightLinearEquiv M hφ` sends `tmul A M B m b` to `m ⊗ₜ[A] b`. -/
@[simp, grind =]
theorem baseChangeRightLinearEquiv_symm_tmul (hφ : Continuous (algebraMap A B)) (m : M) (b : B) :
    (baseChangeRightLinearEquiv M hφ).symm (tmul A M B m b) = m ⊗ₜ[A] b :=
  finiteModuleLinearEquivSymm_symm_tmul (N := B) hφ m b

/-- Evaluating `baseChangeRightContinuousLinearEquiv M hφ` agrees with `toCompletion A M B`. -/
@[simp, grind =]
theorem baseChangeRightContinuousLinearEquiv_apply (hφ : Continuous (algebraMap A B))
    (x : M ⊗[A] B) : baseChangeRightContinuousLinearEquiv M hφ x = toCompletion A M B x :=
  finiteModuleContinuousLinearEquivSymm_apply (N := B) hφ x

/-- The inverse of `baseChangeRightContinuousLinearEquiv M hφ` sends `tmul A M B m b` to
`m ⊗ₜ[A] b`. -/
theorem baseChangeRightContinuousLinearEquiv_symm_tmul (hφ : Continuous (algebraMap A B))
    (m : M) (b : B) :
    @ContinuousLinearEquiv.symm A A _ _ (RingHom.id A) (RingHom.id A) _ _
      (M ⊗[A] B) (symmModuleTopology A B M B) _
      (TauCeti.Huber.BanachModule.CompletedTensor A M B) _ _ _ _
      (baseChangeRightContinuousLinearEquiv M hφ) (tmul A M B m b) = m ⊗ₜ[A] b :=
  finiteModuleContinuousLinearEquivSymm_symm_tmul (N := B) hφ m b

end BaseChange

end Huber.BanachModule.CompletedTensor

namespace IsAffinoidAlgebra

open TauCeti (IsAffinoidAlgebra)

section CompletedTensorComparison

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {A : Type*} [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A] [CompleteSpace A]
  {B : Type*} [NormedCommRing B] [NormedAlgebra K B] [IsUltrametricDist B] [CompleteSpace B]
  [Algebra A B] [IsScalarTower K A B]
  {M : Type*} [AddCommGroup M] [Module A M] [Module.Finite A M]
  [TopologicalSpace M] [IsModuleTopology A M]
  {N : Type*} [AddCommGroup N] [Module A N] [Module B N] [IsScalarTower A B N]
  [Module.Finite B N] [TopologicalSpace N] [IsModuleTopology B N]

/-- Every `K`-algebra structure map `algebraMap A B` between completely normed affinoid
`K`-algebras is automatically continuous. -/
theorem continuous_algebraMap (hA : IsAffinoidAlgebra K A) (hB : IsAffinoidAlgebra K B) :
    Continuous (algebraMap A B) :=
  have := hA.isNoetherianRing
  hB.continuous_algHom (IsScalarTower.toAlgHom K A B)

/-- **Affinoid no-completion theorem (`N ⊗[A] M ≃L[A] N ⊗̂_A M`).** -/
noncomputable def finiteModuleCompletedTensorEquiv
    (hA : IsAffinoidAlgebra K A) (hB : IsAffinoidAlgebra K B)
    [TopologicalSpace (N ⊗[A] M)] [IsModuleTopology B (N ⊗[A] M)] :
    N ⊗[A] M ≃L[A] TauCeti.Huber.BanachModule.CompletedTensor A N M :=
  have := hB.isNoetherianRing
  have := TauCeti.Huber.IsTateRing.of_normedAlgebra K B
  Huber.BanachModule.CompletedTensor.finiteModuleContinuousLinearEquiv
    (continuous_algebraMap hA hB)

/-- Evaluating `IsAffinoidAlgebra.finiteModuleCompletedTensorEquiv hA hB` agrees with
`toCompletion A N M`. -/
@[simp, grind =]
theorem finiteModuleCompletedTensorEquiv_apply
    (hA : IsAffinoidAlgebra K A) (hB : IsAffinoidAlgebra K B)
    [TopologicalSpace (N ⊗[A] M)] [IsModuleTopology B (N ⊗[A] M)] (x : N ⊗[A] M) :
    finiteModuleCompletedTensorEquiv hA hB x =
      TauCeti.Huber.BanachModule.CompletedTensor.toCompletion A N M x := (rfl)

/-- The inverse of `IsAffinoidAlgebra.finiteModuleCompletedTensorEquiv hA hB` sends
`tmul A N M y m` to `y ⊗ₜ[A] m`. -/
@[simp, grind =]
theorem finiteModuleCompletedTensorEquiv_symm_tmul
    (hA : IsAffinoidAlgebra K A) (hB : IsAffinoidAlgebra K B)
    [TopologicalSpace (N ⊗[A] M)] [IsModuleTopology B (N ⊗[A] M)] (y : N) (m : M) :
    (finiteModuleCompletedTensorEquiv hA hB).symm
        (TauCeti.Huber.BanachModule.CompletedTensor.tmul A N M y m) = y ⊗ₜ[A] m := by
  have := hB.isNoetherianRing
  have := TauCeti.Huber.IsTateRing.of_normedAlgebra K B
  exact Huber.BanachModule.CompletedTensor.finiteModuleContinuousLinearEquiv_symm_tmul
    (continuous_algebraMap hA hB) y m

variable (M) in
/-- **Affinoid scalar-extension comparison (`B ⊗[A] M ≃L[A] B ⊗̂_A M`).** -/
noncomputable def baseChangeCompletedTensorEquiv
    (hA : IsAffinoidAlgebra K A) (hB : IsAffinoidAlgebra K B)
    [TopologicalSpace (B ⊗[A] M)] [IsModuleTopology B (B ⊗[A] M)] :
    B ⊗[A] M ≃L[A] TauCeti.Huber.BanachModule.CompletedTensor A B M :=
  finiteModuleCompletedTensorEquiv hA hB (M := M) (N := B)

/-- Evaluating `IsAffinoidAlgebra.baseChangeCompletedTensorEquiv M hA hB` agrees with
`toCompletion A B M`. -/
@[simp, grind =]
theorem baseChangeCompletedTensorEquiv_apply
    (hA : IsAffinoidAlgebra K A) (hB : IsAffinoidAlgebra K B)
    [TopologicalSpace (B ⊗[A] M)] [IsModuleTopology B (B ⊗[A] M)] (x : B ⊗[A] M) :
    baseChangeCompletedTensorEquiv M hA hB x =
      TauCeti.Huber.BanachModule.CompletedTensor.toCompletion A B M x := (rfl)

/-- The inverse of `IsAffinoidAlgebra.baseChangeCompletedTensorEquiv M hA hB` sends
`tmul A B M b m` to `b ⊗ₜ[A] m`. -/
@[simp, grind =]
theorem baseChangeCompletedTensorEquiv_symm_tmul
    (hA : IsAffinoidAlgebra K A) (hB : IsAffinoidAlgebra K B)
    [TopologicalSpace (B ⊗[A] M)] [IsModuleTopology B (B ⊗[A] M)] (b : B) (m : M) :
    (baseChangeCompletedTensorEquiv M hA hB).symm
        (TauCeti.Huber.BanachModule.CompletedTensor.tmul A B M b m) = b ⊗ₜ[A] m :=
  finiteModuleCompletedTensorEquiv_symm_tmul hA hB b m

variable (M) in
/-- **Affinoid right scalar-extension comparison (`M ⊗[A] B ≃ₗ[A] M ⊗̂_A B`).** -/
noncomputable def baseChangeRightCompletedTensorLinearEquiv
    (hA : IsAffinoidAlgebra K A) (hB : IsAffinoidAlgebra K B) :
    M ⊗[A] B ≃ₗ[A] TauCeti.Huber.BanachModule.CompletedTensor A M B :=
  have := hB.isNoetherianRing
  have := TauCeti.Huber.IsTateRing.of_normedAlgebra K B
  Huber.BanachModule.CompletedTensor.baseChangeRightLinearEquiv M (continuous_algebraMap hA hB)

/-- Evaluating `IsAffinoidAlgebra.baseChangeRightCompletedTensorLinearEquiv M hA hB` agrees with
`toCompletion A M B`. -/
@[simp, grind =]
theorem baseChangeRightCompletedTensorLinearEquiv_apply
    (hA : IsAffinoidAlgebra K A) (hB : IsAffinoidAlgebra K B) (x : M ⊗[A] B) :
    baseChangeRightCompletedTensorLinearEquiv M hA hB x =
      TauCeti.Huber.BanachModule.CompletedTensor.toCompletion A M B x := (rfl)

/-- The inverse of `IsAffinoidAlgebra.baseChangeRightCompletedTensorLinearEquiv M hA hB` sends
`tmul A M B m b` to `m ⊗ₜ[A] b`. -/
@[simp, grind =]
theorem baseChangeRightCompletedTensorLinearEquiv_symm_tmul
    (hA : IsAffinoidAlgebra K A) (hB : IsAffinoidAlgebra K B) (m : M) (b : B) :
    (baseChangeRightCompletedTensorLinearEquiv M hA hB).symm
        (TauCeti.Huber.BanachModule.CompletedTensor.tmul A M B m b) = m ⊗ₜ[A] b := by
  have := hB.isNoetherianRing
  have := TauCeti.Huber.IsTateRing.of_normedAlgebra K B
  exact Huber.BanachModule.CompletedTensor.baseChangeRightLinearEquiv_symm_tmul
    (continuous_algebraMap hA hB) m b

variable (M) in
/-- **Affinoid right scalar-extension topological `A`-linear isomorphism
(`M ⊗[A] B ≃L[A] M ⊗̂_A B`)** for `symmModuleTopology A B M B`. -/
noncomputable def baseChangeRightCompletedTensorEquiv
    (hA : IsAffinoidAlgebra K A) (hB : IsAffinoidAlgebra K B) :
    @ContinuousLinearEquiv A A _ _ (RingHom.id A) (RingHom.id A) _ _
      (M ⊗[A] B) (Huber.BanachModule.CompletedTensor.symmModuleTopology A B M B) _
      (TauCeti.Huber.BanachModule.CompletedTensor A M B) _ _ _ _ :=
  have := hB.isNoetherianRing
  have := TauCeti.Huber.IsTateRing.of_normedAlgebra K B
  Huber.BanachModule.CompletedTensor.baseChangeRightContinuousLinearEquiv M
    (continuous_algebraMap hA hB)

/-- Evaluating `IsAffinoidAlgebra.baseChangeRightCompletedTensorEquiv M hA hB` agrees with
`toCompletion A M B`. -/
@[simp, grind =]
theorem baseChangeRightCompletedTensorEquiv_apply
    (hA : IsAffinoidAlgebra K A) (hB : IsAffinoidAlgebra K B) (x : M ⊗[A] B) :
    baseChangeRightCompletedTensorEquiv M hA hB x =
      TauCeti.Huber.BanachModule.CompletedTensor.toCompletion A M B x := by
  have := hB.isNoetherianRing
  have := TauCeti.Huber.IsTateRing.of_normedAlgebra K B
  exact Huber.BanachModule.CompletedTensor.baseChangeRightContinuousLinearEquiv_apply
    (continuous_algebraMap hA hB) x

/-- The inverse of `IsAffinoidAlgebra.baseChangeRightCompletedTensorEquiv M hA hB` sends
`tmul A M B m b` to `m ⊗ₜ[A] b`. -/
theorem baseChangeRightCompletedTensorEquiv_symm_tmul
    (hA : IsAffinoidAlgebra K A) (hB : IsAffinoidAlgebra K B) (m : M) (b : B) :
    @ContinuousLinearEquiv.symm A A _ _ (RingHom.id A) (RingHom.id A) _ _
      (M ⊗[A] B) (Huber.BanachModule.CompletedTensor.symmModuleTopology A B M B) _
      (TauCeti.Huber.BanachModule.CompletedTensor A M B) _ _ _ _
      (baseChangeRightCompletedTensorEquiv M hA hB)
      (TauCeti.Huber.BanachModule.CompletedTensor.tmul A M B m b) = m ⊗ₜ[A] b := by
  have := hB.isNoetherianRing
  have := TauCeti.Huber.IsTateRing.of_normedAlgebra K B
  exact Huber.BanachModule.CompletedTensor.baseChangeRightContinuousLinearEquiv_symm_tmul
    (continuous_algebraMap hA hB) m b

end CompletedTensorComparison

section SameAffinoidAlgebra

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {A : Type*} [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A] [CompleteSpace A]
  (M : Type*) [AddCommGroup M] [Module A M] [Module.Finite A M]
  [TopologicalSpace M] [IsModuleTopology A M]
  (N : Type*) [AddCommGroup N] [Module A N] [Module.Finite A N]
  [TopologicalSpace N] [IsModuleTopology A N]
  [TopologicalSpace (M ⊗[A] N)] [IsModuleTopology A (M ⊗[A] N)]

/-- **Same-algebra affinoid tensor comparison (`M ⊗[A] N ≃L[A] M ⊗̂_A N`).** -/
noncomputable def finiteCompletedTensorEquiv (hA : IsAffinoidAlgebra K A) :
    M ⊗[A] N ≃L[A] TauCeti.Huber.BanachModule.CompletedTensor A M N :=
  have := hA.isNoetherianRing
  have := TauCeti.Huber.IsTateRing.of_normedAlgebra K A
  Huber.BanachModule.CompletedTensor.finiteContinuousLinearEquiv A M N

variable {M N}

/-- Evaluating `IsAffinoidAlgebra.finiteCompletedTensorEquiv M N hA` agrees with
`toCompletion A M N`. -/
@[simp, grind =]
theorem finiteCompletedTensorEquiv_apply (hA : IsAffinoidAlgebra K A) (x : M ⊗[A] N) :
    finiteCompletedTensorEquiv M N hA x =
      TauCeti.Huber.BanachModule.CompletedTensor.toCompletion A M N x := (rfl)

/-- The inverse of `IsAffinoidAlgebra.finiteCompletedTensorEquiv M N hA` sends `tmul A M N m n` to
`m ⊗ₜ[A] n`. -/
@[simp, grind =]
theorem finiteCompletedTensorEquiv_symm_tmul (hA : IsAffinoidAlgebra K A) (m : M) (n : N) :
    (finiteCompletedTensorEquiv M N hA).symm
        (TauCeti.Huber.BanachModule.CompletedTensor.tmul A M N m n) = m ⊗ₜ[A] n := by
  have := hA.isNoetherianRing
  have := TauCeti.Huber.IsTateRing.of_normedAlgebra K A
  exact Huber.BanachModule.CompletedTensor.finiteContinuousLinearEquiv_symm_tmul m n

end SameAffinoidAlgebra

end IsAffinoidAlgebra

end
