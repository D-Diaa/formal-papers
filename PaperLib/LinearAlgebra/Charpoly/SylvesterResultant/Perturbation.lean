module

public import PaperLib.LinearAlgebra.Charpoly.SylvesterResultant.Operator
public import Mathlib.FieldTheory.IsAlgClosed.Basic

import Mathlib.LinearAlgebra.Charpoly.BaseChange
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# Nilpotent-Perturbed Invertibility and Formal-Neighborhood Sylvester Equivalences

Reusable Layer 3 extension of `PaperLib.LinearAlgebra.Charpoly.SylvesterResultant.Operator`
establishing explicit finite Neumann-series invertibility under nilpotent perturbations and
formal-neighborhood invertibility for Sylvester commutator operators:

1. **Neumann series invertibility**:
   - `LinearEquiv.addNilpotentPerturbation` for any `R`-linear equivalence `L₀ : M ≃ₗ[R] M` and
     perturbation `Δ : M →ₗ[R] M` with `(L₀⁻¹ ∘ₗ Δ) ^ N = 0`, together with explicit evaluation and
     Neumann-series inverse formulas.
   - `LinearEquiv.addNilpotentIdealPerturbation` specializing to perturbations taking values in
     `I • ⊤` for a nilpotent ideal `I ^ N = ⊥`.
2. **Formal-neighborhood Sylvester equivalences**:
   - `LinearMap.homSylvesterLinearEquiv` for endomorphisms with coprime characteristic polynomials
     on finite free `R`-modules.
   - `LinearMap.homSylvesterAddNilpotent` and `LinearMap.homSylvesterBaseChangeAddNilpotent`
     for `I`-valued nilpotent perturbations and base changes to commutative `k`-algebras.
3. **`[Nontrivial]` `2 × 2` witnesses over `ℚ`**:
   - `LinearMap.exists_sylvester_coprime_and_shared_eigenvalue_witnesses` contrasting coprime
     spectrum invertibility (`diag(0, 0)`, `diag(1, 1)`) against shared-eigenvalue non-bijectivity
     (`diag(0, 1)`, `diag(0, 2)`).

## Main declarations

* `LinearEquiv.addNilpotentPerturbation`, `LinearEquiv.addNilpotentPerturbation_apply`,
  `LinearEquiv.addNilpotentPerturbation_symm_apply`,
  `LinearEquiv.addNilpotentIdealPerturbation`,
  `LinearEquiv.addNilpotentIdealPerturbation_apply`.
* `LinearMap.homSylvesterLinearEquiv`, `LinearMap.homSylvesterLinearEquiv_apply`,
  `LinearMap.homSylvesterAddNilpotent`, `LinearMap.homSylvesterAddNilpotent_apply`,
  `LinearMap.homSylvesterBaseChangeAddNilpotent`,
  `LinearMap.homSylvesterBaseChangeAddNilpotent_apply`,
  `LinearMap.exists_sylvester_coprime_and_shared_eigenvalue_witnesses`.
-/

@[expose] public section

namespace LinearEquiv

section NilpotentPerturbation

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

private theorem add_comp_neumann_left (T : Module.End R M) {N : ℕ} (hT : T ^ N = 0) :
    (LinearMap.id + T) ∘ₗ (∑ m ∈ Finset.range N, (-1 : R) ^ m • (T ^ m)) = LinearMap.id := by
  change (1 + T) * ∑ m ∈ Finset.range N, (-1 : R) ^ m • (T ^ m) = 1
  have h1 : (∑ m ∈ Finset.range N, (1 : Module.End R M) * ((-1 : R) ^ m • T ^ m)) =
      ∑ m ∈ Finset.range N, (-1 : R) ^ m • T ^ m :=
    Finset.sum_congr rfl fun m _ ↦ one_mul _
  have h2 : (∑ m ∈ Finset.range N, T * ((-1 : R) ^ m • T ^ m)) =
      ∑ m ∈ Finset.range N, (-1 : R) ^ m • T ^ (m + 1) :=
    Finset.sum_congr rfl fun m _ ↦ by rw [Algebra.mul_smul_comm, ← pow_succ']
  rw [add_mul, Finset.mul_sum, Finset.mul_sum, h1, h2]
  cases N with
  | zero => rw [pow_zero] at hT; simpa using hT.symm
  | succ N =>
      rw [Finset.sum_range_succ', pow_zero, one_smul, pow_zero, Finset.sum_range_succ, hT,
        smul_zero, add_zero]
      have hshift : (∑ k ∈ Finset.range N, (-1 : R) ^ (k + 1) • T ^ (k + 1)) +
          ∑ m ∈ Finset.range N, (-1 : R) ^ m • T ^ (m + 1) = 0 := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_eq_zero fun m _ ↦ by rw [pow_succ, mul_neg_one, neg_smul, neg_add_cancel]
      calc (∑ x ∈ Finset.range N, (-1 : R) ^ (x + 1) • T ^ (x + 1)) + 1 +
            ∑ m ∈ Finset.range N, (-1 : R) ^ m • T ^ (m + 1)
        _ = 1 + ((∑ k ∈ Finset.range N, (-1 : R) ^ (k + 1) • T ^ (k + 1)) +
            ∑ m ∈ Finset.range N, (-1 : R) ^ m • T ^ (m + 1)) := by abel
        _ = 1 := by rw [hshift, add_zero]

private theorem add_comp_neumann_right (T : Module.End R M) {N : ℕ} (hT : T ^ N = 0) :
    (∑ m ∈ Finset.range N, (-1 : R) ^ m • (T ^ m)) ∘ₗ (LinearMap.id + T) = LinearMap.id := by
  have hcomm : (1 + T) * (∑ m ∈ Finset.range N, (-1 : R) ^ m • (T ^ m)) =
      (∑ m ∈ Finset.range N, (-1 : R) ^ m • (T ^ m)) * (1 + T) := by
    rw [add_mul, mul_add, one_mul, mul_one, Finset.mul_sum, Finset.sum_mul]; congr 1
    exact Finset.sum_congr rfl fun m _ ↦ by
      rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, ← pow_succ', ← pow_succ]
  exact hcomm.symm.trans (add_comp_neumann_left T hT)

/-- **Neumann series invertibility under nilpotent perturbation**: given an `R`-linear
equivalence `L₀ : M ≃ₗ[R] M` and a linear perturbation `Δ : M →ₗ[R] M` satisfying
`(L₀.symm.toLinearMap ∘ₗ Δ) ^ N = 0`, `L₀.toLinearMap + Δ` is an `R`-linear equivalence with
explicit finite Neumann inverse `∑ m ∈ Finset.range N, (-1 : R) ^ m • (L₀⁻¹ ∘ Δ) ^ m ∘ L₀⁻¹`. -/
def addNilpotentPerturbation (L₀ : M ≃ₗ[R] M) (Δ : M →ₗ[R] M) {N : ℕ}
    (hN : (L₀.symm.toLinearMap ∘ₗ Δ) ^ N = 0) : M ≃ₗ[R] M :=
  LinearEquiv.ofLinearMap (L₀.toLinearMap + Δ)
    ((∑ m ∈ Finset.range N, (-1 : R) ^ m • ((L₀.symm.toLinearMap ∘ₗ Δ) ^ m)) ∘ₗ
      L₀.symm.toLinearMap)
    (LinearMap.ext fun x ↦ by
      let T : Module.End R M := L₀.symm.toLinearMap ∘ₗ Δ
      let S : Module.End R M := ∑ m ∈ Finset.range N, (-1 : R) ^ m • (T ^ m)
      have hS := LinearMap.congr_fun (add_comp_neumann_left T hN) (L₀.symm x)
      change (LinearMap.id (R := R) (M := M) + T) (S (L₀.symm x)) = L₀.symm x at hS
      calc ((L₀.toLinearMap + Δ) ∘ₗ (S ∘ₗ L₀.symm.toLinearMap)) x
        _ = L₀ (S (L₀.symm x)) + L₀ (L₀.symm (Δ (S (L₀.symm x)))) := by
            change L₀ (S (L₀.symm x)) + Δ (S (L₀.symm x)) = _; rw [apply_symm_apply]
        _ = L₀ ((LinearMap.id (R := R) (M := M) + T) (S (L₀.symm x))) := (map_add L₀ _ _).symm
        _ = x := by rw [hS, apply_symm_apply])
    (LinearMap.ext fun x ↦ by
      let T : Module.End R M := L₀.symm.toLinearMap ∘ₗ Δ
      let S : Module.End R M := ∑ m ∈ Finset.range N, (-1 : R) ^ m • (T ^ m)
      have hL : L₀.symm ((L₀.toLinearMap + Δ) x) = (LinearMap.id (R := R) (M := M) + T) x := by
        rw [LinearMap.add_apply, LinearEquiv.coe_toLinearMap, map_add, symm_apply_apply]; rfl
      calc ((S ∘ₗ L₀.symm.toLinearMap) ∘ₗ (L₀.toLinearMap + Δ)) x
        _ = S ((LinearMap.id (R := R) (M := M) + T) x) := by
            change S (L₀.symm ((L₀.toLinearMap + Δ) x)) = _; rw [hL]
        _ = x := LinearMap.congr_fun (add_comp_neumann_right T hN) x)

/-- Forward evaluation of `LinearEquiv.addNilpotentPerturbation`. -/
@[simp, grind =]
theorem addNilpotentPerturbation_apply (L₀ : M ≃ₗ[R] M) (Δ : M →ₗ[R] M) {N : ℕ}
    (hN : (L₀.symm.toLinearMap ∘ₗ Δ) ^ N = 0) (x : M) :
    L₀.addNilpotentPerturbation Δ hN x = L₀ x + Δ x := rfl

/-- Explicit Neumann-series formula for the inverse of `LinearEquiv.addNilpotentPerturbation`. -/
@[simp, grind =]
theorem addNilpotentPerturbation_symm_apply (L₀ : M ≃ₗ[R] M) (Δ : M →ₗ[R] M) {N : ℕ}
    (hN : (L₀.symm.toLinearMap ∘ₗ Δ) ^ N = 0) (x : M) :
    (L₀.addNilpotentPerturbation Δ hN).symm x =
      ∑ m ∈ Finset.range N, (-1 : R) ^ m • ((L₀.symm.toLinearMap ∘ₗ Δ) ^ m) (L₀.symm x) := by
  change (∑ m ∈ Finset.range N, (-1 : R) ^ m • ((L₀.symm.toLinearMap ∘ₗ Δ) ^ m)) (L₀.symm x) = _
  simp [LinearMap.sum_apply]

private theorem map_mem_ideal_smul_top {I : Ideal R} (f : M →ₗ[R] M) {y : M}
    (hy : y ∈ I • (⊤ : Submodule R M)) : f y ∈ I • (⊤ : Submodule R M) :=
  Submodule.smul_induction_on hy
    (fun r hr m _ ↦ by rw [LinearMap.map_smul]; exact Submodule.smul_mem_smul hr trivial)
    (fun x₁ x₂ hx₁ hx₂ ↦ by rw [LinearMap.map_add]; exact add_mem hx₁ hx₂)

private theorem map_ideal_smul_pow {I : Ideal R} (f : M →ₗ[R] M)
    (hf : ∀ x : M, f x ∈ I • (⊤ : Submodule R M)) (m : ℕ) (x : M) :
    (f ^ m) x ∈ (I ^ m) • (⊤ : Submodule R M) := by
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
      rw [pow_succ' f, mul_apply_eq_comp]
      refine Submodule.smul_induction_on (ih x) (fun r hr y _ ↦ ?_)
        (fun y₁ y₂ h₁ h₂ ↦ by rw [LinearMap.map_add]; exact add_mem h₁ h₂)
      rw [LinearMap.map_smul, pow_succ I m, ← smul_smul]
      exact Submodule.smul_mem_smul hr (hf y)

/-- **Nilpotent-ideal Neumann invertibility**: if `I : Ideal R` is nilpotent (`I ^ N = ⊥`) and `Δ`
maps `M` into `I • ⊤`, then `L₀ + Δ` is an `R`-linear equivalence. -/
def addNilpotentIdealPerturbation (L₀ : M ≃ₗ[R] M) (Δ : M →ₗ[R] M)
    (I : Ideal R) {N : ℕ} (hI : I ^ N = ⊥) (hΔ : ∀ x : M, Δ x ∈ I • (⊤ : Submodule R M)) :
    M ≃ₗ[R] M :=
  L₀.addNilpotentPerturbation Δ (N := N) <| LinearMap.ext fun x ↦ by
    have hmem : ((L₀.symm.toLinearMap ∘ₗ Δ) ^ N) x ∈ (I ^ N) • (⊤ : Submodule R M) :=
      map_ideal_smul_pow (L₀.symm.toLinearMap ∘ₗ Δ)
        (fun y ↦ map_mem_ideal_smul_top L₀.symm.toLinearMap (hΔ y)) N x
    rwa [hI, Submodule.bot_smul, Submodule.mem_bot] at hmem

/-- Forward evaluation of `LinearEquiv.addNilpotentIdealPerturbation`. -/
@[simp, grind =]
theorem addNilpotentIdealPerturbation_apply (L₀ : M ≃ₗ[R] M) (Δ : M →ₗ[R] M)
    (I : Ideal R) {N : ℕ} (hI : I ^ N = ⊥) (hΔ : ∀ x : M, Δ x ∈ I • (⊤ : Submodule R M))
    (x : M) : L₀.addNilpotentIdealPerturbation Δ I hI hΔ x = L₀ x + Δ x := rfl

end NilpotentPerturbation

end LinearEquiv

namespace LinearMap

open Polynomial

section HomSylvesterEquiv

variable {R V₁ V₂ : Type*} [CommRing R]
  [AddCommGroup V₁] [Module R V₁] [Module.Free R V₁] [Module.Finite R V₁]
  [AddCommGroup V₂] [Module R V₂] [Module.Free R V₂] [Module.Finite R V₂]

/-- **Sylvester-Rosenblum linear equivalence**: on finite free `R`-modules `V₁, V₂`, whenever
`IsCoprime u₁.charpoly u₂.charpoly`, the Sylvester operator `X ↦ u₂ ∘ₗ X - X ∘ₗ u₁` is an
`R`-linear equivalence `(V₁ →ₗ[R] V₂) ≃ₗ[R] (V₁ →ₗ[R] V₂)`. -/
noncomputable def homSylvesterLinearEquiv
    (u₁ : Module.End R V₁) (u₂ : Module.End R V₂)
    (hu : IsCoprime u₁.charpoly u₂.charpoly) :
    (V₁ →ₗ[R] V₂) ≃ₗ[R] (V₁ →ₗ[R] V₂) :=
  LinearEquiv.ofBijective (homSylvester u₂ u₁)
    ((bijective_homSylvester_iff_isCoprime_charpoly u₂ u₁).mpr hu.symm)

/-- Pointwise evaluation of `LinearMap.homSylvesterLinearEquiv`. -/
@[simp, grind =]
theorem homSylvesterLinearEquiv_apply
    (u₁ : Module.End R V₁) (u₂ : Module.End R V₂)
    (hu : IsCoprime u₁.charpoly u₂.charpoly) (X : V₁ →ₗ[R] V₂) :
    homSylvesterLinearEquiv u₁ u₂ hu X = u₂ ∘ₗ X - X ∘ₗ u₁ :=
  homSylvester_apply u₂ u₁ X

omit [Module.Free R V₂] [Module.Finite R V₂] in
private theorem hom_mem_ideal_smul_top_of_forall_mem {I : Ideal R}
    (Y : V₁ →ₗ[R] V₂) (hY : ∀ w : V₁, Y w ∈ I • (⊤ : Submodule R V₂)) :
    Y ∈ I • (⊤ : Submodule R (V₁ →ₗ[R] V₂)) := by
  classical
  let b := Module.Free.chooseBasis R V₁
  have hYeq : Y = ∑ i, (b.coord i).smulRight (Y (b i)) := by
    ext w
    conv_lhs => rw [← b.sum_repr w, map_sum]
    rw [LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [LinearMap.smulRight_apply, Module.Basis.coord_apply, map_smul]
  rw [hYeq]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  let L : V₂ →ₗ[R] (V₁ →ₗ[R] V₂) :=
    { toFun := fun v ↦ (b.coord i).smulRight v
      map_add' := fun v₁ v₂ ↦ by
        ext x; simp only [LinearMap.add_apply, LinearMap.smulRight_apply, smul_add]
      map_smul' := fun r v ↦ by
        ext x
        rw [LinearMap.smul_apply, LinearMap.smulRight_apply, LinearMap.smulRight_apply,
          RingHom.id_apply, smul_comm] }
  change L (Y (b i)) ∈ I • (⊤ : Submodule R (V₁ →ₗ[R] V₂))
  refine Submodule.smul_induction_on (hY (b i))
    (fun r hr v _ ↦ by rw [map_smul L r v]; exact Submodule.smul_mem_smul hr trivial)
    (fun v₁ v₂ h₁ h₂ ↦ by rw [map_add L v₁ v₂]; exact add_mem h₁ h₂)

omit [Module.Free R V₂] [Module.Finite R V₂] in
private theorem homSylvester_mem_ideal_smul_top {I : Ideal R}
    (γ₁ : Module.End R V₁) (γ₂ : Module.End R V₂)
    (hγ₁ : ∀ v₁ : V₁, γ₁ v₁ ∈ I • (⊤ : Submodule R V₁))
    (hγ₂ : ∀ v₂ : V₂, γ₂ v₂ ∈ I • (⊤ : Submodule R V₂))
    (X : V₁ →ₗ[R] V₂) :
    homSylvester γ₂ γ₁ X ∈ I • (⊤ : Submodule R (V₁ →ₗ[R] V₂)) := by
  refine hom_mem_ideal_smul_top_of_forall_mem (homSylvester γ₂ γ₁ X) fun w ↦ ?_
  rw [homSylvester_apply, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.comp_apply]
  refine Submodule.sub_mem _ (hγ₂ (X w)) ?_
  exact Submodule.smul_induction_on (hγ₁ w)
    (fun r hr v _ ↦ by rw [map_smul X r v]; exact Submodule.smul_mem_smul hr trivial)
    (fun v₁ v₂ h₁ h₂ ↦ by rw [map_add X v₁ v₂]; exact add_mem h₁ h₂)

/-- **Formal-neighborhood Sylvester equivalence**: if `u₁, u₂` have coprime
characteristic polynomials over `R` and `γ₁, γ₂` take values in `I • ⊤` for a nilpotent ideal
`I ^ N = ⊥`, then the perturbed Sylvester operator `X ↦ (u₂ + γ₂) ∘ₗ X - X ∘ₗ (u₁ + γ₁)` is an
`R`-linear equivalence `(V₁ →ₗ[R] V₂) ≃ₗ[R] (V₁ →ₗ[R] V₂)`. -/
noncomputable def homSylvesterAddNilpotent
    (u₁ : Module.End R V₁) (u₂ : Module.End R V₂)
    (hu : IsCoprime u₁.charpoly u₂.charpoly)
    (I : Ideal R) {N : ℕ} (hI : I ^ N = ⊥)
    (γ₁ : Module.End R V₁) (γ₂ : Module.End R V₂)
    (hγ₁ : ∀ v₁ : V₁, γ₁ v₁ ∈ I • (⊤ : Submodule R V₁))
    (hγ₂ : ∀ v₂ : V₂, γ₂ v₂ ∈ I • (⊤ : Submodule R V₂)) :
    (V₁ →ₗ[R] V₂) ≃ₗ[R] (V₁ →ₗ[R] V₂) :=
  (homSylvesterLinearEquiv u₁ u₂ hu).addNilpotentIdealPerturbation (homSylvester γ₂ γ₁) I hI
    (by exact homSylvester_mem_ideal_smul_top γ₁ γ₂ hγ₁ hγ₂)

/-- Evaluation of `LinearMap.homSylvesterAddNilpotent` as the perturbed Sylvester operator
`X ↦ (u₂ + γ₂) ∘ₗ X - X ∘ₗ (u₁ + γ₁)`. -/
@[simp, grind =]
theorem homSylvesterAddNilpotent_apply
    (u₁ : Module.End R V₁) (u₂ : Module.End R V₂)
    (hu : IsCoprime u₁.charpoly u₂.charpoly)
    (I : Ideal R) {N : ℕ} (hI : I ^ N = ⊥)
    (γ₁ : Module.End R V₁) (γ₂ : Module.End R V₂)
    (hγ₁ : ∀ v₁ : V₁, γ₁ v₁ ∈ I • (⊤ : Submodule R V₁))
    (hγ₂ : ∀ v₂ : V₂, γ₂ v₂ ∈ I • (⊤ : Submodule R V₂))
    (X : V₁ →ₗ[R] V₂) :
    homSylvesterAddNilpotent u₁ u₂ hu I hI γ₁ γ₂ hγ₁ hγ₂ X =
      (u₂ + γ₂) ∘ₗ X - X ∘ₗ (u₁ + γ₁) := by
  rw [homSylvesterAddNilpotent, LinearEquiv.addNilpotentIdealPerturbation_apply,
    homSylvesterLinearEquiv_apply, homSylvester_apply]
  ext v; simp; abel

end HomSylvesterEquiv

section BaseChangeSylvester

open scoped TensorProduct

/-- **Base-changed formal-neighborhood Sylvester equivalence**: over any commutative `k`-algebra
`R` with a nilpotent ideal `I ^ N = ⊥`, if `u₁ : Module.End k V₁` and `u₂ : Module.End k V₂` have
coprime characteristic polynomials over `k` and `γ₁, γ₂` take values in `I • ⊤` on `R ⊗[k] V₁`
and `R ⊗[k] V₂`, then `X ↦ (u₂.baseChange R + γ₂) ∘ₗ X - X ∘ₗ (u₁.baseChange R + γ₁)` is an
`R`-linear equivalence. -/
noncomputable def homSylvesterBaseChangeAddNilpotent
    {k R V₁ V₂ : Type*} [Field k] [CommRing R] [Algebra k R]
    [AddCommGroup V₁] [Module k V₁] [Module.Finite k V₁]
    [AddCommGroup V₂] [Module k V₂] [Module.Finite k V₂]
    (u₁ : Module.End k V₁) (u₂ : Module.End k V₂)
    (hu : IsCoprime u₁.charpoly u₂.charpoly)
    (I : Ideal R) {N : ℕ} (hI : I ^ N = ⊥)
    (γ₁ : Module.End R (R ⊗[k] V₁)) (γ₂ : Module.End R (R ⊗[k] V₂))
    (hγ₁ : ∀ v₁ : R ⊗[k] V₁, γ₁ v₁ ∈ I • (⊤ : Submodule R (R ⊗[k] V₁)))
    (hγ₂ : ∀ v₂ : R ⊗[k] V₂, γ₂ v₂ ∈ I • (⊤ : Submodule R (R ⊗[k] V₂))) :
    ((R ⊗[k] V₁) →ₗ[R] (R ⊗[k] V₂)) ≃ₗ[R] ((R ⊗[k] V₁) →ₗ[R] (R ⊗[k] V₂)) :=
  have huR : IsCoprime (u₁.baseChange R).charpoly (u₂.baseChange R).charpoly := by
    rw [LinearMap.charpoly_baseChange, LinearMap.charpoly_baseChange]
    exact hu.map (Polynomial.mapRingHom (algebraMap k R))
  homSylvesterAddNilpotent (u₁.baseChange R) (u₂.baseChange R) huR I hI γ₁ γ₂ hγ₁ hγ₂

/-- Evaluation of `LinearMap.homSylvesterBaseChangeAddNilpotent`. -/
@[simp, grind =]
theorem homSylvesterBaseChangeAddNilpotent_apply
    {k R V₁ V₂ : Type*} [Field k] [CommRing R] [Algebra k R]
    [AddCommGroup V₁] [Module k V₁] [Module.Finite k V₁]
    [AddCommGroup V₂] [Module k V₂] [Module.Finite k V₂]
    (u₁ : Module.End k V₁) (u₂ : Module.End k V₂)
    (hu : IsCoprime u₁.charpoly u₂.charpoly)
    (I : Ideal R) {N : ℕ} (hI : I ^ N = ⊥)
    (γ₁ : Module.End R (R ⊗[k] V₁)) (γ₂ : Module.End R (R ⊗[k] V₂))
    (hγ₁ : ∀ v₁ : R ⊗[k] V₁, γ₁ v₁ ∈ I • (⊤ : Submodule R (R ⊗[k] V₁)))
    (hγ₂ : ∀ v₂ : R ⊗[k] V₂, γ₂ v₂ ∈ I • (⊤ : Submodule R (R ⊗[k] V₂)))
    (X : (R ⊗[k] V₁) →ₗ[R] (R ⊗[k] V₂)) :
    homSylvesterBaseChangeAddNilpotent u₁ u₂ hu I hI γ₁ γ₂ hγ₁ hγ₂ X =
      (u₂.baseChange R + γ₂) ∘ₗ X - X ∘ₗ (u₁.baseChange R + γ₁) :=
  homSylvesterAddNilpotent_apply _ _ _ I hI γ₁ γ₂ hγ₁ hγ₂ X

end BaseChangeSylvester

section SylvesterWitnesses

private def diagEndRat (a b : ℚ) : Module.End ℚ (Fin 2 → ℚ) where
  toFun v i := if i = 0 then a * v 0 else b * v 1
  map_add' u v := by ext i; fin_cases i <;> simp [mul_add]
  map_smul' c v := by ext i; fin_cases i <;> simp [mul_left_comm]

private theorem charpoly_diagEndRat (a b : ℚ) :
    (diagEndRat a b).charpoly = (X - C a) * (X - C b) := by
  let b2 := Pi.basisFun ℚ (Fin 2)
  rw [← LinearMap.charpoly_toMatrix (diagEndRat a b) b2, Matrix.charpoly_fin_two]
  have hmat : LinearMap.toMatrix b2 b2 (diagEndRat a b) =
      Matrix.of fun i j : Fin 2 ↦ if i = j then (if i = 0 then a else b) else 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [b2, diagEndRat]
  rw [hmat]
  simp only [Matrix.trace, Fin.sum_univ_two, Matrix.det_fin_two, Matrix.of_apply]
  norm_num; ring

/-- **Positive and negative `[Nontrivial]` `2 × 2` Sylvester operator witnesses over `ℚ`**:
coprime endomorphisms `(0, I)` give an equivalence `homSylvesterLinearEquiv`, while
`diag(0, 1)` and `diag(0, 2)` share eigenvalue `0` so their characteristic polynomials are not
coprime and their Sylvester operator is not bijective. -/
theorem exists_sylvester_coprime_and_shared_eigenvalue_witnesses :
    Nontrivial ((Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ)) ∧
    (∃ (u₁ u₂ : Module.End ℚ (Fin 2 → ℚ)) (hu : IsCoprime u₁.charpoly u₂.charpoly),
      Function.Bijective (homSylvesterLinearEquiv u₁ u₂ hu)) ∧
    (∃ (u₁ u₂ : Module.End ℚ (Fin 2 → ℚ)),
      ¬ IsCoprime u₁.charpoly u₂.charpoly ∧ ¬ Function.Bijective (homSylvester u₂ u₁)) := by
  have hnt : Nontrivial ((Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ)) :=
    ⟨⟨0, LinearMap.id, fun h ↦ one_ne_zero (congrFun (LinearMap.congr_fun h 1) 0).symm⟩⟩
  have hcop : IsCoprime (diagEndRat 0 0).charpoly (diagEndRat 1 1).charpoly := by
    rw [charpoly_diagEndRat, charpoly_diagEndRat]
    refine ⟨C (-2) * X + C 3, C 2 * X + C 1, ?_⟩
    simp only [map_zero, sub_zero, map_one, map_neg, map_ofNat]; ring
  refine ⟨hnt, ⟨diagEndRat 0 0, diagEndRat 1 1, hcop,
    (homSylvesterLinearEquiv (diagEndRat 0 0) (diagEndRat 1 1) hcop).bijective⟩,
    ⟨diagEndRat 0 1, diagEndRat 0 2, ?_, ?_⟩⟩
  · intro h
    rw [charpoly_diagEndRat, charpoly_diagEndRat] at h
    rcases h with ⟨p, q, hpq⟩
    have hev := congrArg (eval (0 : ℚ)) hpq; simp at hev
  · intro hbij
    let E00 : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) :=
      { toFun := fun v i ↦ if i = 0 then v 0 else 0
        map_add' := fun u v ↦ by ext i; fin_cases i <;> simp
        map_smul' := fun c v ↦ by ext i; fin_cases i <;> simp }
    have hker : homSylvester (diagEndRat 0 2) (diagEndRat 0 1) E00 = 0 := by
      ext v i; fin_cases i <;> simp [homSylvester_apply, diagEndRat, E00]
    exact one_ne_zero (congrFun (LinearMap.congr_fun (hbij.1 (hker.trans (map_zero _).symm)) 1) 0)

end SylvesterWitnesses

end LinearMap
