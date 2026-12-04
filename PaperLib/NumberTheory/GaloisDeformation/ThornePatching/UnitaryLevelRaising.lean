/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Data.ZMod.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Noetherian.Defs
public import PaperLib.NumberTheory.Automorphic.CongruenceIdeal.CongruenceModuleTower
public import PaperLib.NumberTheory.Automorphic.CongruenceIdeal.HidaCongruenceIdeal
public import PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.AlgebraicModularForms
public import PaperLib.NumberTheory.GaloisDeformation.PseudocharReducibility.ReducibilityIdealGma
public import PaperLib.NumberTheory.GaloisDeformation.PseudocharReducibility.TaylorPseudochar

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.Ideal.MinimalPrime.Localization
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.RingTheory.Localization.Algebra
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Localization.Module
import Mathlib.RingTheory.Noetherian.Nilpotent
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Level-Raising and Ihara-Avoidance Congruences for Definite Unitary `U(3)` Forms
Level-raising and Ihara-avoidance congruences for definite unitary `U(3)` algebraic modular forms:
1. Degeneracy maps, Petersson adjointness, old/new exact sequences, and DVR congruence colength.
2. `U(3)` level-raising resultant, `K₀(q)` Gram determinant (`q = ±1`, Steinberg), and Iwahori
   `U_ϖ` Lagrange orthogonal idempotents.
3. Congruence-ideal level-raising criteria under Ihara saturation and subdirect Hecke fiber
   products (`oldAnn_sup_newAnn_le_congAnn`, `newAnnIdeal_le_of_parahoric_gram_singularity`).
4. Characteristic-free Deligne–Serre lifting to characteristic-0 newforms at level `K₀(q)`.
5. Ihara-avoidance special-fiber congruences, closed ground realizations, and sharpness examples.
## References
* L. Clozel, M. Harris, and R. Taylor, Publ. Math. IHÉS **108** (2008), 1–181.
* R. Taylor, Publ. Math. IHÉS **108** (2008), 183–239; J. Thorne, J. Inst. Math. Jussieu **11**.
* K. A. Ribet, Progr. Math. **81** (1990); P. Deligne & J.-P. Serre, ASENS **7** (1974).
* B. H. Gross, Israel J. Math. **113** (1999); J. Bellaïche & G. Chenevier, Astérisque **324**.
-/

public section

open scoped BigOperators InnerProductSpace TensorProduct
open Polynomial IsDiscreteValuationRing
open PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange
open PaperLib.NumberTheory.Automorphic.CongruenceIdeal
open PaperLib.NumberTheory.GaloisDeformation.PseudocharReducibility

namespace PaperLib.NumberTheory.GaloisDeformation.ThornePatching

/-! ### Section 1: Parahoric/Iwahori Degeneracy Maps, Petersson Adjoint, and Exact Sequences -/
section AlgModFormDegeneracy
variable {I₀ I₁ : Type*} {Γ₀ : I₀ → Type*} {Γ₁ : I₁ → Type*}
variable [∀ i, Group (Γ₀ i)] [∀ j, Group (Γ₁ j)] {V : Type*} [AddCommGroup V] [Module ℂ V]
private theorem finiteStabAvg_apply_form [∀ i, Fintype (Γ₀ i)] {ρ₀ : ∀ i, Γ₀ i →* (V →ₗ[ℂ] V)}
    (f : AlgModFormSpace I₀ Γ₀ ρ₀) (i : I₀) : finiteStabAvg (Γ₀ i) (ρ₀ i) (f i) = f i := by
  have hinv : ∀ γ : Γ₀ i, ρ₀ i γ (f i) = f i := fun γ ↦ f.invariant i γ
  rw [finiteStabAvg_apply]; simp_rw [hinv]
  have : Nonempty (Γ₀ i) := ⟨1⟩; simp [← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
/-- Covering degeneracy pullback `f ↦ f ∘ π` between spaces of definite algebraic modular forms. -/
@[expose] def levelPullback (π : I₁ → I₀) (ι : ∀ j : I₁, Γ₁ j →* Γ₀ (π j))
    (ρ₀ : ∀ i, Γ₀ i →* (V →ₗ[ℂ] V)) (ρ₁ : ∀ j, Γ₁ j →* (V →ₗ[ℂ] V))
    (hcompat : ∀ (j : I₁) (γ : Γ₁ j), ρ₁ j γ = ρ₀ (π j) (ι j γ)) :
    AlgModFormSpace I₀ Γ₀ ρ₀ →ₗ[ℂ] AlgModFormSpace I₁ Γ₁ ρ₁ where
  toFun f := ⟨fun j ↦ f (π j), fun j γ ↦ by rw [hcompat j γ]; exact f.invariant (π j) (ι j γ)⟩
  map_add' _ _ := AlgModFormSpace.ext rfl
  map_smul' _ _ := AlgModFormSpace.ext rfl
/-- Pointwise evaluation formula for `levelPullback`. -/
@[simp] theorem levelPullback_apply (π : I₁ → I₀) (ι : ∀ j : I₁, Γ₁ j →* Γ₀ (π j))
    (ρ₀ : ∀ i, Γ₀ i →* (V →ₗ[ℂ] V)) (ρ₁ : ∀ j, Γ₁ j →* (V →ₗ[ℂ] V))
    (hcompat : ∀ (j : I₁) (γ : Γ₁ j), ρ₁ j γ = ρ₀ (π j) (ι j γ))
    (f : AlgModFormSpace I₀ Γ₀ ρ₀) (j : I₁) : levelPullback π ι ρ₀ ρ₁ hcompat f j = f (π j) := rfl
/-- Stabilizer-weighted fiber degree `∑_{π j = i} |Γ₀ i| / |Γ₁ j|` of a class-set covering `π`. -/
@[expose] noncomputable def coveringFiberDegree [Fintype I₁] [DecidableEq I₀] (π : I₁ → I₀)
    (Γ₀ : I₀ → Type*) [∀ i, Fintype (Γ₀ i)] (Γ₁ : I₁ → Type*) [∀ j, Fintype (Γ₁ j)] (i : I₀) :
    ℂ :=
  ∑ j ∈ Finset.univ.filter (fun j ↦ π j = i),
    ((Fintype.card (Γ₀ i) : ℂ) / (Fintype.card (Γ₁ j) : ℂ))
/-- Stabilizer-weighted Petersson trace (covariant pushforward) from level `I₁` to level `I₀`. -/
@[expose] noncomputable def levelTrace [Fintype I₁] [DecidableEq I₀] [∀ i, Fintype (Γ₀ i)]
    [∀ j, Fintype (Γ₁ j)] (π : I₁ → I₀) (ρ₀ : ∀ i, Γ₀ i →* (V →ₗ[ℂ] V))
    (ρ₁ : ∀ j, Γ₁ j →* (V →ₗ[ℂ] V)) : AlgModFormSpace I₁ Γ₁ ρ₁ →ₗ[ℂ] AlgModFormSpace I₀ Γ₀ ρ₀ where
  toFun g := ⟨fun i ↦ finiteStabAvg (Γ₀ i) (ρ₀ i) (∑ j ∈ Finset.univ.filter (fun j ↦ π j = i),
    ((Fintype.card (Γ₀ i) : ℂ) / (Fintype.card (Γ₁ j) : ℂ)) • g j),
    fun i γ ↦ finiteStabAvg_map_invariant (ρ₀ i) γ _⟩
  map_add' _ _ := AlgModFormSpace.ext <| funext fun i ↦ by
    change finiteStabAvg (Γ₀ i) (ρ₀ i) (∑ j ∈ Finset.univ.filter (fun j ↦ π j = i), _ • (_ + _)) = _
    simp_rw [smul_add, Finset.sum_add_distrib, map_add]; rfl
  map_smul' c _ := AlgModFormSpace.ext <| funext fun i ↦ by
    change finiteStabAvg (Γ₀ i) (ρ₀ i) (∑ j ∈ Finset.univ.filter (fun j ↦ π j = i), _ • (c • _)) = _
    simp_rw [smul_comm _ c, ← Finset.smul_sum, map_smul]; rfl
/-- Pointwise evaluation formula for `levelTrace`. -/
@[simp] theorem levelTrace_apply [Fintype I₁] [DecidableEq I₀] [∀ i, Fintype (Γ₀ i)]
    [∀ j, Fintype (Γ₁ j)] (π : I₁ → I₀) (ρ₀ : ∀ i, Γ₀ i →* (V →ₗ[ℂ] V))
    (ρ₁ : ∀ j, Γ₁ j →* (V →ₗ[ℂ] V)) (g : AlgModFormSpace I₁ Γ₁ ρ₁) (i : I₀) :
    levelTrace π ρ₀ ρ₁ g i = finiteStabAvg (Γ₀ i) (ρ₀ i)
      (∑ j ∈ Finset.univ.filter (fun j ↦ π j = i),
        ((Fintype.card (Γ₀ i) : ℂ) / (Fintype.card (Γ₁ j) : ℂ)) • g j) := rfl
section ConstDegree
variable [Fintype I₁] [DecidableEq I₀] [∀ i, Fintype (Γ₀ i)] [∀ j, Fintype (Γ₁ j)]
variable (π : I₁ → I₀) (ι : ∀ j : I₁, Γ₁ j →* Γ₀ (π j)) (ρ₀ : ∀ i, Γ₀ i →* (V →ₗ[ℂ] V))
variable (ρ₁ : ∀ j, Γ₁ j →* (V →ₗ[ℂ] V))
variable (hcompat : ∀ (j : I₁) (γ : Γ₁ j), ρ₁ j γ = ρ₀ (π j) (ι j γ))
/-- `levelTrace ∘ levelPullback` multiplies each fiber `f i` by `coveringFiberDegree`. -/
theorem levelTrace_comp_levelPullback_apply (f : AlgModFormSpace I₀ Γ₀ ρ₀) (i : I₀) :
    levelTrace π ρ₀ ρ₁ (levelPullback π ι ρ₀ ρ₁ hcompat f) i =
      coveringFiberDegree π Γ₀ Γ₁ i • f i := by
  rw [levelTrace_apply, show (∑ j ∈ Finset.univ.filter (fun j ↦ π j = i),
      ((Fintype.card (Γ₀ i) : ℂ) / (Fintype.card (Γ₁ j) : ℂ)) •
        levelPullback π ι ρ₀ ρ₁ hcompat f j) = coveringFiberDegree π Γ₀ Γ₁ i • f i by
    rw [coveringFiberDegree, Finset.sum_smul]
    exact Finset.sum_congr rfl fun j hj ↦ by rw [levelPullback_apply, (Finset.mem_filter.mp hj).2],
    map_smul, finiteStabAvg_apply_form f i]
/-- For constant fiber degree `d`, `levelTrace ∘ levelPullback = d • LinearMap.id`. -/
theorem levelTrace_comp_levelPullback_eq_smul (d : ℂ)
    (hdeg : ∀ i : I₀, coveringFiberDegree π Γ₀ Γ₁ i = d) :
    (levelTrace π ρ₀ ρ₁).comp (levelPullback π ι ρ₀ ρ₁ hcompat) = d • LinearMap.id := by
  ext f i; change levelTrace π ρ₀ ρ₁ (levelPullback π ι ρ₀ ρ₁ hcompat f) i = d • f i
  rw [levelTrace_comp_levelPullback_apply, hdeg i]
/-- Constant nonzero degree yields injectivity, surjectivity, and `M₁ = range α ⊕ ker β`. -/
theorem isCompl_old_new_algModFormSpace {d : ℂ} (hd : d ≠ 0)
    (hdeg : ∀ i : I₀, coveringFiberDegree π Γ₀ Γ₁ i = d) :
    Function.Injective (levelPullback π ι ρ₀ ρ₁ hcompat) ∧
      Function.Surjective (levelTrace π ρ₀ ρ₁) ∧
      IsCompl (LinearMap.range (levelPullback π ι ρ₀ ρ₁ hcompat))
        (LinearMap.ker (levelTrace π ρ₀ ρ₁)) := by
  have hid : ∀ f, levelTrace π ρ₀ ρ₁ (levelPullback π ι ρ₀ ρ₁ hcompat f) = d • f :=
    LinearMap.congr_fun (levelTrace_comp_levelPullback_eq_smul π ι ρ₀ ρ₁ hcompat d hdeg)
  refine ⟨fun f₁ f₂ h ↦ sub_eq_zero.mp ((smul_eq_zero.mp (by
      rw [← hid, map_sub, h, sub_self, map_zero])).resolve_left hd),
    fun f ↦ ⟨d⁻¹ • levelPullback π ι ρ₀ ρ₁ hcompat f, by
      rw [map_smul, hid, smul_smul, inv_mul_cancel₀ hd, one_smul]⟩,
    ⟨Submodule.disjoint_def.mpr fun _ ⟨f, hf⟩ hk ↦ by
      subst hf; have h1 := hid f; rw [LinearMap.mem_ker.mp hk] at h1
      simp [(smul_eq_zero.mp h1.symm).resolve_left hd],
    codisjoint_iff.mpr (eq_top_iff.mpr fun g _ ↦ by
      let u := d⁻¹ • levelPullback π ι ρ₀ ρ₁ hcompat (levelTrace π ρ₀ ρ₁ g)
      have hv : g - u ∈ LinearMap.ker (levelTrace π ρ₀ ρ₁) := by
        rw [LinearMap.mem_ker, map_sub, map_smul, hid, smul_smul, inv_mul_cancel₀ hd, one_smul,
          sub_self]
      have hu : u ∈ LinearMap.range (levelPullback π ι ρ₀ ρ₁ hcompat) :=
        Submodule.smul_mem _ _ ⟨levelTrace π ρ₀ ρ₁ g, rfl⟩
      simpa [u] using Submodule.add_mem_sup hu hv)⟩⟩
include ι hcompat in
/-- Dimension splitting `dim M₁ = dim M₀ + dim (ker levelTrace)` for constant nonzero degree. -/
theorem finrank_algModFormSpace_eq_old_add_new [FiniteDimensional ℂ V]
    {d : ℂ} (hd : d ≠ 0) (hdeg : ∀ i : I₀, coveringFiberDegree π Γ₀ Γ₁ i = d) :
    Module.finrank ℂ (AlgModFormSpace I₁ Γ₁ ρ₁) =
      Module.finrank ℂ (AlgModFormSpace I₀ Γ₀ ρ₀) +
        Module.finrank ℂ (LinearMap.ker (levelTrace π ρ₀ ρ₁)) := by
  obtain ⟨hinj, _, hcompl⟩ := isCompl_old_new_algModFormSpace π ι ρ₀ ρ₁ hcompat hd hdeg
  have hsum := Submodule.finrank_add_eq_of_isCompl hcompl
  rw [LinearMap.finrank_range_of_inj hinj] at hsum; exact hsum.symm
/-- Hecke trace additivity across the old/new splitting: `Tr(T₁) = Tr(T₀) + Tr(T₁|_new)`. -/
theorem trace_eq_old_add_new_of_intertwine [Finite I₀] [FiniteDimensional ℂ V]
    {d : ℂ} (hd : d ≠ 0) (hdeg : ∀ i : I₀, coveringFiberDegree π Γ₀ Γ₁ i = d)
    (T₀ : AlgModFormSpace I₀ Γ₀ ρ₀ →ₗ[ℂ] AlgModFormSpace I₀ Γ₀ ρ₀)
    (T₁ : AlgModFormSpace I₁ Γ₁ ρ₁ →ₗ[ℂ] AlgModFormSpace I₁ Γ₁ ρ₁)
    (hα : T₁.comp (levelPullback π ι ρ₀ ρ₁ hcompat) = (levelPullback π ι ρ₀ ρ₁ hcompat).comp T₀)
    (hβ : (levelTrace π ρ₀ ρ₁).comp T₁ = T₀.comp (levelTrace π ρ₀ ρ₁)) :
    ∃ hnew : ∀ g ∈ LinearMap.ker (levelTrace π ρ₀ ρ₁), T₁ g ∈ LinearMap.ker (levelTrace π ρ₀ ρ₁),
      LinearMap.trace ℂ (AlgModFormSpace I₁ Γ₁ ρ₁) T₁ =
        LinearMap.trace ℂ (AlgModFormSpace I₀ Γ₀ ρ₀) T₀ +
          LinearMap.trace ℂ (LinearMap.ker (levelTrace π ρ₀ ρ₁)) (T₁.restrict hnew) := by
  let α := levelPullback π ι ρ₀ ρ₁ hcompat; let β := levelTrace π ρ₀ ρ₁
  have hnew : ∀ g ∈ LinearMap.ker β, T₁ g ∈ LinearMap.ker β := fun g hg ↦ by
    rw [LinearMap.mem_ker, ← LinearMap.comp_apply, hβ, LinearMap.comp_apply,
      LinearMap.mem_ker.mp hg, map_zero]
  obtain ⟨hinj, _, hcompl⟩ := isCompl_old_new_algModFormSpace π ι ρ₀ ρ₁ hcompat hd hdeg
  let e := ((LinearEquiv.ofInjective α hinj).prodCongr (LinearEquiv.refl ℂ (LinearMap.ker β))).trans
    (Submodule.prodEquivOfIsCompl (LinearMap.range α) (LinearMap.ker β) hcompl)
  refine ⟨hnew, by rw [← LinearMap.trace_conj' T₁ e.symm, show e.symm.conj T₁ =
      LinearMap.prodMap T₀ (T₁.restrict hnew) by
    apply LinearMap.ext; rintro ⟨f₀, g⟩; apply e.injective
    simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.apply_symm_apply, LinearMap.prodMap_apply]
    change T₁ (α f₀ + g.1) = α (T₀ f₀) + T₁ g.1
    rw [map_add, ← LinearMap.comp_apply, hα, LinearMap.comp_apply], LinearMap.trace_prodMap']⟩
end ConstDegree
end AlgModFormDegeneracy
section AlgModFormPeterssonAdjoint
private theorem algModFormSpace_inner_eq_sum {I : Type*} [Fintype I] {Γ : I → Type*}
    [∀ i, Group (Γ i)] [∀ i, Fintype (Γ i)] {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] {ρ : ∀ i, Γ i →* (V →ₗ[ℂ] V)} (f g : AlgModFormSpace I Γ ρ) :
    ⟪f, g⟫_ℂ = ∑ i : I, ((Fintype.card (Γ i) : ℂ)⁻¹) * ⟪f i, g i⟫_ℂ := by
  have hsq : ∀ u : AlgModFormSpace I Γ ρ, (RCLike.ofReal (K := ℂ) ‖u‖) ^ 2 =
      ∑ i : I, ((Fintype.card (Γ i) : ℂ)⁻¹) * (RCLike.ofReal (K := ℂ) ‖u i‖) ^ 2 := fun u ↦ by
    simpa only [map_pow, map_sum, map_mul, map_inv₀, map_natCast] using
      congrArg (algebraMap ℝ ℂ) (algModFormSpace_norm_sq_eq u)
  have ha : ∀ (u v : AlgModFormSpace I Γ ρ) (i : I), (u + v) i = u i + v i := fun _ _ _ ↦ rfl
  have hs : ∀ (u v : AlgModFormSpace I Γ ρ) (i : I), (u - v) i = u i - v i := fun _ _ _ ↦ rfl
  have hsm : ∀ (c : ℂ) (u : AlgModFormSpace I Γ ρ) (i : I), (c • u) i = c • u i := fun _ _ _ ↦ rfl
  rw [inner_eq_sum_norm_sq_div_four, hsq, hsq, hsq, hsq]
  simp_rw [← Finset.sum_sub_distrib, Finset.sum_mul, ← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_eq_sum_norm_sq_div_four (f i) (g i), ha, hs, hs, ha, hsm]; ring
variable {I₀ I₁ : Type*} {Γ₀ : I₀ → Type*} {Γ₁ : I₁ → Type*} [∀ i, Group (Γ₀ i)]
variable [∀ i, Fintype (Γ₀ i)] [∀ j, Group (Γ₁ j)] [∀ j, Fintype (Γ₁ j)] {V : Type*}
variable [NormedAddCommGroup V] [InnerProductSpace ℂ V] [Fintype I₁] [DecidableEq I₀]
variable (π : I₁ → I₀) (ι : ∀ j : I₁, Γ₁ j →* Γ₀ (π j)) (ρ₀ : ∀ i, Γ₀ i →* (V →ₗ[ℂ] V))
variable (ρ₁ : ∀ j, Γ₁ j →* (V →ₗ[ℂ] V))
variable (hcompat : ∀ (j : I₁) (γ : Γ₁ j), ρ₁ j γ = ρ₀ (π j) (ι j γ))
/-- **Exact Petersson Adjointness**: `⟪levelPullback f, g⟫ = ⟪f, levelTrace g⟫`. -/
theorem peterssonInner_levelPullback_adjoint [Fintype I₀]
    (hsym₀ : ∀ i, (finiteStabAvg (Γ₀ i) (ρ₀ i)).IsSymmetric)
    (f : AlgModFormSpace I₀ Γ₀ ρ₀) (g : AlgModFormSpace I₁ Γ₁ ρ₁) :
    ⟪levelPullback π ι ρ₀ ρ₁ hcompat f, g⟫_ℂ = ⟪f, levelTrace π ρ₀ ρ₁ g⟫_ℂ := by
  rw [algModFormSpace_inner_eq_sum, algModFormSpace_inner_eq_sum]
  have hrhs : ∀ i : I₀, ((Fintype.card (Γ₀ i) : ℂ)⁻¹) * ⟪f i, levelTrace π ρ₀ ρ₁ g i⟫_ℂ =
      ∑ j ∈ Finset.univ.filter (fun j ↦ π j = i),
        ((Fintype.card (Γ₁ j) : ℂ)⁻¹) * ⟪f (π j), g j⟫_ℂ := fun i ↦ by
    rw [levelTrace_apply, ← hsym₀ i (f i), finiteStabAvg_apply_form f i, inner_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have : Nonempty (Γ₀ i) := ⟨1⟩
    have hne : (Fintype.card (Γ₀ i) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [inner_smul_right, (Finset.mem_filter.mp hj).2]; field_simp [hne]
  simp_rw [hrhs, levelPullback_apply]
  rw [Finset.sum_fiberwise_of_maps_to (g := π) (fun _ _ ↦ Finset.mem_univ _)]
/-- Unitary-representation specialization of `peterssonInner_levelPullback_adjoint`. -/
theorem peterssonInner_levelPullback_adjoint_of_unitary [Fintype I₀]
    (hρ₀ : ∀ i, IsUnitaryRep (Γ₀ i) (ρ₀ i)) (f : AlgModFormSpace I₀ Γ₀ ρ₀)
    (g : AlgModFormSpace I₁ Γ₁ ρ₁) :
    ⟪levelPullback π ι ρ₀ ρ₁ hcompat f, g⟫_ℂ = ⟪f, levelTrace π ρ₀ ρ₁ g⟫_ℂ :=
  peterssonInner_levelPullback_adjoint π ι ρ₀ ρ₁ hcompat
    (fun i ↦ (hρ₀ i).finiteStabAvg_isSymmetric) f g
/-- Every pulled-back (old) algebraic modular form is Petersson-orthogonal to `ker levelTrace`. -/
theorem old_orthogonal_new_algModFormSpace [Finite I₀]
    (hsym₀ : ∀ i, (finiteStabAvg (Γ₀ i) (ρ₀ i)).IsSymmetric)
    {f : AlgModFormSpace I₁ Γ₁ ρ₁} (hf : f ∈ LinearMap.range (levelPullback π ι ρ₀ ρ₁ hcompat))
    {g : AlgModFormSpace I₁ Γ₁ ρ₁} (hg : g ∈ LinearMap.ker (levelTrace π ρ₀ ρ₁)) :
    ⟪f, g⟫_ℂ = 0 := by
  have : Fintype I₀ := Fintype.ofFinite I₀; obtain ⟨f₀, rfl⟩ := hf
  rw [peterssonInner_levelPullback_adjoint π ι ρ₀ ρ₁ hcompat hsym₀, LinearMap.mem_ker.mp hg,
    inner_zero_right]
/-- The newspace `ker levelTrace` equals the Petersson orthogonal complement of the oldspace. -/
theorem ker_levelTrace_eq_orthogonal_range_levelPullback [Finite I₀]
    (hsym₀ : ∀ i, (finiteStabAvg (Γ₀ i) (ρ₀ i)).IsSymmetric) :
    LinearMap.ker (levelTrace π ρ₀ ρ₁) = (LinearMap.range (levelPullback π ι ρ₀ ρ₁ hcompat))ᗮ := by
  have : Fintype I₀ := Fintype.ofFinite I₀; ext g; rw [LinearMap.mem_ker, Submodule.mem_orthogonal]
  refine ⟨fun hg _ hf ↦ old_orthogonal_new_algModFormSpace π ι ρ₀ ρ₁ hcompat hsym₀ hf hg,
    fun horth ↦ inner_self_eq_zero (𝕜 := ℂ).mp ?_⟩
  rw [← peterssonInner_levelPullback_adjoint π ι ρ₀ ρ₁ hcompat hsym₀]
  exact horth _ ⟨levelTrace π ρ₀ ρ₁ g, rfl⟩
end AlgModFormPeterssonAdjoint
section GeneralDegeneracyExactness
variable {R M₀ M₁ : Type*} [CommRing R] [AddCommGroup M₀] [Module R M₀]
  [AddCommGroup M₁] [Module R M₁]
/-- The old submodule `M₁^old = range α` attached to a degeneracy map `α : M₀ →ₗ[R] M₁`. -/
@[expose] def oldSubmodule (α : M₀ →ₗ[R] M₁) : Submodule R M₁ := LinearMap.range α
/-- The new submodule `M₁^new = ker β` attached to a dual trace map `β : M₁ →ₗ[R] M₀`. -/
@[expose] def newSubmodule (β : M₁ →ₗ[R] M₀) : Submodule R M₁ := LinearMap.ker β
/-- The degeneracy Gram endomorphism `β ∘ α ∈ End_R(M₀)` of a degeneracy pair `(α, β)`. -/
@[expose] def degeneracyEndo (α : M₀ →ₗ[R] M₁) (β : M₁ →ₗ[R] M₀) : M₀ →ₗ[R] M₀ := β.comp α
/-- The old–new congruence module `M₁ ⧸ (M₁^old ⊔ M₁^new)` of a degeneracy pair `(α, β)`. -/
abbrev OldNewCongruence (α : M₀ →ₗ[R] M₁) (β : M₁ →ₗ[R] M₀) : Type _ :=
  M₁ ⧸ (oldSubmodule α ⊔ newSubmodule β)
/-- `ker α ≤ ker (β ∘ α)` for every degeneracy pair `(α, β)`. -/
theorem ker_le_ker_degeneracyEndo (α : M₀ →ₗ[R] M₁) (β : M₁ →ₗ[R] M₀) :
    LinearMap.ker α ≤ LinearMap.ker (degeneracyEndo α β) := fun _ hx ↦ by
  rw [LinearMap.mem_ker, degeneracyEndo, LinearMap.comp_apply, LinearMap.mem_ker.mp hx, map_zero]
/-- Canonical map `ker (β ∘ α) →ₗ[R] (M₁^old ⊓ M₁^new)` sending `x ↦ α x`. -/
@[expose] def degeneracyKerToOldInterNew (α : M₀ →ₗ[R] M₁) (β : M₁ →ₗ[R] M₀) :
    LinearMap.ker (degeneracyEndo α β) →ₗ[R] ↥(oldSubmodule α ⊓ newSubmodule β) where
  toFun x := ⟨α x.1, ⟨⟨x.1, rfl⟩, LinearMap.mem_ker.mp x.2⟩⟩
  map_add' x y := Subtype.ext (map_add α x.1 y.1)
  map_smul' r x := Subtype.ext (map_smul α r x.1)
/-- **Degeneracy Kernel Exact Sequence**: `0 → ker α → ker (β ∘ α) → M₁^old ⊓ M₁^new → 0`. -/
theorem exact_degeneracy_ker (α : M₀ →ₗ[R] M₁) (β : M₁ →ₗ[R] M₀) :
    Function.Injective (Submodule.inclusion (ker_le_ker_degeneracyEndo α β)) ∧
      Function.Exact (Submodule.inclusion (ker_le_ker_degeneracyEndo α β))
        (degeneracyKerToOldInterNew α β) ∧
      Function.Surjective (degeneracyKerToOldInterNew α β) :=
  ⟨Submodule.inclusion_injective _, fun x ↦
      ⟨fun hx ↦ ⟨⟨x.1, LinearMap.mem_ker.mpr (congrArg Subtype.val hx)⟩, Subtype.ext rfl⟩,
        fun ⟨y, hy⟩ ↦ hy ▸ Subtype.ext (LinearMap.mem_ker.mp y.2)⟩,
    fun ⟨_, ⟨⟨x, hx⟩, hβ⟩⟩ ↦
      ⟨⟨x, by rw [LinearMap.mem_ker, degeneracyEndo, LinearMap.comp_apply, hx]; exact hβ⟩,
        Subtype.ext hx⟩⟩
/-- Canonical `R`-linear projection `M₁ ⧸ M₁^old →ₗ[R] range β ⧸ range (β ∘ α)`. -/
@[expose] def degeneracyQuotMap (α : M₀ →ₗ[R] M₁) (β : M₁ →ₗ[R] M₀) :
    (M₁ ⧸ oldSubmodule α) →ₗ[R] (LinearMap.range β ⧸
      (LinearMap.range (degeneracyEndo α β)).comap (LinearMap.range β).subtype) :=
  Submodule.liftQ (oldSubmodule α)
    (((LinearMap.range (degeneracyEndo α β)).comap (LinearMap.range β).subtype).mkQ.comp
      (LinearMap.rangeRestrict β))
    (by rintro _ ⟨x, rfl⟩; rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]; exact ⟨x, rfl⟩)
/-- **Degeneracy Cokernel Exact Sequence**: `M₁^new → M₁ ⧸ M₁^old → range β ⧸ range (β ∘ α) → 0`. -/
theorem exact_degeneracy_coker (α : M₀ →ₗ[R] M₁) (β : M₁ →ₗ[R] M₀) :
    Function.Exact ((oldSubmodule α).mkQ.comp (newSubmodule β).subtype)
        (degeneracyQuotMap α β) ∧ Function.Surjective (degeneracyQuotMap α β) := by
  refine ⟨fun q ↦ ?_, fun q ↦ by
    obtain ⟨⟨_, ⟨x, rfl⟩⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    exact ⟨Submodule.Quotient.mk x, rfl⟩⟩
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q; rw [Set.mem_range]
  change (Submodule.Quotient.mk ⟨β x, ⟨x, rfl⟩⟩ : LinearMap.range β ⧸
      (LinearMap.range (degeneracyEndo α β)).comap (LinearMap.range β).subtype) = 0 ↔
    ∃ y : newSubmodule β, Submodule.Quotient.mk y.1 = Submodule.Quotient.mk x
  rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.subtype_apply,
    LinearMap.mem_range]
  refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun ⟨⟨y, hy⟩, hxy⟩ ↦ ?_⟩
  · have hmem : x - α u ∈ newSubmodule β := by
      rw [newSubmodule, LinearMap.mem_ker, map_sub]; exact sub_eq_zero.mpr hu.symm
    refine ⟨⟨x - α u, hmem⟩, ?_⟩
    rw [Submodule.Quotient.eq]; change x - α u - x ∈ oldSubmodule α
    rw [show x - α u - x = α (-u) by rw [map_neg]; abel]; exact ⟨-u, rfl⟩
  · rw [Submodule.Quotient.eq] at hxy; obtain ⟨u, hu⟩ := hxy; refine ⟨-u, ?_⟩
    change β (α (-u)) = β x
    rw [map_neg, map_neg, hu, map_sub, LinearMap.mem_ker.mp hy, zero_sub, neg_neg]
/-- **Old–New Congruence Isomorphism**: `M₁ ⧸ (M₁^old ⊔ M₁^new) ≃ₗ[R] range β ⧸ range (β ∘ α)`. -/
@[expose] noncomputable def oldNewCongruenceEquiv (α : M₀ →ₗ[R] M₁) (β : M₁ →ₗ[R] M₀) :
    OldNewCongruence α β ≃ₗ[R] (LinearMap.range β ⧸
      (LinearMap.range (degeneracyEndo α β)).comap (LinearMap.range β).subtype) := by
  let ψ := (degeneracyQuotMap α β).comp (oldSubmodule α).mkQ
  have hker : LinearMap.ker ψ = oldSubmodule α ⊔ newSubmodule β := by
    ext x; rw [LinearMap.mem_ker]
    change degeneracyQuotMap α β (Submodule.Quotient.mk x) = 0 ↔ x ∈ oldSubmodule α ⊔ newSubmodule β
    rw [(exact_degeneracy_coker α β).1 (Submodule.Quotient.mk x), Set.mem_range]
    refine ⟨fun ⟨⟨y, hy⟩, hxy⟩ ↦ by
      change Submodule.Quotient.mk y = Submodule.Quotient.mk x at hxy
      rw [Submodule.Quotient.eq] at hxy; rw [show x = (x - y) + y by abel]
      exact Submodule.add_mem_sup (neg_sub y x ▸ Submodule.neg_mem _ hxy) hy, fun hx ↦ by
      obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hx; refine ⟨⟨v, hv⟩, ?_⟩
      change Submodule.Quotient.mk v = Submodule.Quotient.mk (u + v)
      rw [Submodule.Quotient.eq]; simpa using Submodule.neg_mem _ hu⟩
  exact (Submodule.quotEquivOfEq _ _ hker.symm).trans (LinearMap.quotKerEquivOfSurjective ψ
    ((exact_degeneracy_coker α β).2.comp (Submodule.mkQ_surjective _)))
/-- When `β : M₁ →ₗ[R] M₀` is surjective, `M₁ ⧸ (M₁^old ⊔ M₁^new) ≃ₗ[R] M₀ ⧸ range (β ∘ α)`. -/
@[expose] noncomputable def oldNewCongruenceEquivOfSurj (α : M₀ →ₗ[R] M₁) (β : M₁ →ₗ[R] M₀)
    (hβ : Function.Surjective β) :
    OldNewCongruence α β ≃ₗ[R] (M₀ ⧸ LinearMap.range (degeneracyEndo α β)) := by
  let ψ := (LinearMap.range (degeneracyEndo α β)).mkQ.comp β
  have hker : LinearMap.ker ψ = oldSubmodule α ⊔ newSubmodule β := by
    ext x; rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, LinearMap.mem_range]
    refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun hx ↦ ?_⟩
    · rw [show x = α u + (x - α u) by abel]; exact Submodule.add_mem_sup ⟨u, rfl⟩
        (by rw [newSubmodule, LinearMap.mem_ker, map_sub]; exact sub_eq_zero.mpr hu.symm)
    · obtain ⟨_, ⟨u, rfl⟩, v, hv, rfl⟩ := Submodule.mem_sup.mp hx
      exact ⟨u, by rw [map_add, LinearMap.mem_ker.mp hv, add_zero]; rfl⟩
  exact (Submodule.quotEquivOfEq _ _ hker.symm).trans
    (LinearMap.quotKerEquivOfSurjective ψ ((Submodule.mkQ_surjective _).comp hβ))
/-- Evaluation of `oldNewCongruenceEquivOfSurj` on `[x]` yields `[β x]`. -/
@[simp] theorem oldNewCongruenceEquivOfSurj_mk (α : M₀ →ₗ[R] M₁) (β : M₁ →ₗ[R] M₀)
    (hβ : Function.Surjective β) (x : M₁) :
    oldNewCongruenceEquivOfSurj α β hβ (Submodule.Quotient.mk x) = Submodule.Quotient.mk (β x) :=
  rfl
/-- **DVR Old–New Congruence Colength**: `length 𝒪 (OldNewCongruence α β) = addVal 𝒪 det`. -/
theorem length_oldNewCongruence_eq_addVal_det {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] {N₀ N₁ ι : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup N₀]
    [Module 𝒪 N₀] [AddCommGroup N₁] [Module 𝒪 N₁] (α : N₀ →ₗ[𝒪] N₁) (β : N₁ →ₗ[𝒪] N₀)
    (hβ : Function.Surjective β) (b : Module.Basis ι 𝒪 N₀) :
    Module.length 𝒪 (OldNewCongruence α β) =
      addVal 𝒪 (LinearMap.toMatrix b b (degeneracyEndo α β)).det := by
  let P := LinearMap.toMatrix b b (degeneracyEndo α β)
  have hrange : (LinearMap.range (degeneracyEndo α β)).map b.equivFun.toLinearMap =
      LinearMap.range P.mulVecLin := by
    ext v; simp only [Submodule.mem_map, LinearMap.mem_range]
    exact ⟨fun ⟨_, ⟨u, rfl⟩, hu⟩ ↦ ⟨b.equivFun u,
        hu ▸ LinearMap.toMatrix_mulVec_repr b b (degeneracyEndo α β) u⟩,
      fun ⟨w, hw⟩ ↦ ⟨degeneracyEndo α β (b.equivFun.symm w), ⟨b.equivFun.symm w, rfl⟩,
        hw ▸ (LinearMap.toMatrix_mulVec_repr b b (degeneracyEndo α β)
          (b.equivFun.symm w)).symm.trans (congrArg P.mulVec (b.equivFun.apply_symm_apply w))⟩⟩
  rw [(oldNewCongruenceEquivOfSurj α β hβ).length_eq,
    (Submodule.Quotient.equiv _ _ b.equivFun hrange).length_eq]; exact length_coker_eq_addVal_det P
end GeneralDegeneracyExactness

/-! ### Section 2: `U(3)` Parahoric/Iwahori Gram Determinants and `q ≡ ±1 (mod ℓ)` Criteria -/
section U3ParahoricResultant
variable {R : Type*} [CommRing R]
/-- **Universal `U(3)` Level-Raising Resultant** `L_q(e₁, e₂, e₃) = ∏_{i ≠ j} (α_i - q α_j)`. -/
@[expose] def u3LevelRaisingResultant (q e₁ e₂ e₃ : R) : R :=
  (q ^ 2 + 2 * q ^ 3 + q ^ 4) * e₁ ^ 3 * e₃ - q ^ 3 * e₁ ^ 2 * e₂ ^ 2 -
    (q + 5 * q ^ 2 + 6 * q ^ 3 + 5 * q ^ 4 + q ^ 5) * e₁ * e₂ * e₃ +
    (q ^ 2 + 2 * q ^ 3 + q ^ 4) * e₂ ^ 3 +
    (1 + 3 * q + 6 * q ^ 2 + 7 * q ^ 3 + 6 * q ^ 4 + 3 * q ^ 5 + q ^ 6) * e₃ ^ 2
/-- **Exact Root Factorization**: `L_q(e₁, e₂, e₃) = ∏_{i ≠ j} (α_i - q α_j)`. -/
theorem u3LevelRaisingResultant_eq_prod (q α₀ α₁ α₂ : R) :
    u3LevelRaisingResultant q (α₀ + α₁ + α₂) (α₀ * α₁ + α₀ * α₂ + α₁ * α₂) (α₀ * α₁ * α₂) =
      (α₀ - q * α₁) * (α₁ - q * α₀) * (α₀ - q * α₂) * (α₂ - q * α₀) *
        (α₁ - q * α₂) * (α₂ - q * α₁) := by unfold u3LevelRaisingResultant; ring
/-- At `q = 1`, `u3LevelRaisingResultant` equals minus the cubic discriminant `-Δ(e₁, e₂, e₃)`. -/
theorem u3LevelRaisingResultant_one (e₁ e₂ e₃ : R) : u3LevelRaisingResultant 1 e₁ e₂ e₃ =
    -(e₁ ^ 2 * e₂ ^ 2 - 4 * e₂ ^ 3 - 4 * e₁ ^ 3 * e₃ - 27 * e₃ ^ 2 + 18 * e₁ * e₂ * e₃) := by
  unfold u3LevelRaisingResultant; ring
/-- At `q = -1`, `u3LevelRaisingResultant` equals `(e₁ e₂ - e₃)²`. -/
theorem u3LevelRaisingResultant_neg_one (e₁ e₂ e₃ : R) :
    u3LevelRaisingResultant (-1) e₁ e₂ e₃ = (e₁ * e₂ - e₃) ^ 2 := by
  unfold u3LevelRaisingResultant; ring
/-- Over a domain `R`, `u3LevelRaisingResultant = 0` iff some ordered pair obeys `α_i = q α_j`. -/
theorem u3LevelRaisingResultant_eq_zero_iff [IsDomain R] (q α₀ α₁ α₂ : R) :
    u3LevelRaisingResultant q (α₀ + α₁ + α₂) (α₀ * α₁ + α₀ * α₂ + α₁ * α₂) (α₀ * α₁ * α₂) = 0 ↔
      α₀ = q * α₁ ∨ α₁ = q * α₀ ∨ α₀ = q * α₂ ∨ α₂ = q * α₀ ∨ α₁ = q * α₂ ∨ α₂ = q * α₁ := by
  rw [u3LevelRaisingResultant_eq_prod]; simp only [mul_eq_zero, sub_eq_zero, or_assoc]
/-- At `q = 1` over a domain, pairwise distinct eigenvalues force `u3LevelRaisingResultant ≠ 0`. -/
theorem u3LevelRaisingResultant_one_ne_zero_of_distinct [IsDomain R] {α₀ α₁ α₂ : R}
    (h01 : α₀ ≠ α₁) (h02 : α₀ ≠ α₂) (h12 : α₁ ≠ α₂) :
    u3LevelRaisingResultant 1 (α₀ + α₁ + α₂) (α₀ * α₁ + α₀ * α₂ + α₁ * α₂) (α₀ * α₁ * α₂) ≠ 0 := by
  rw [ne_eq, u3LevelRaisingResultant_eq_zero_iff]; simp only [one_mul, not_or]
  exact ⟨h01, h01.symm, h02, h02.symm, h12, h12.symm⟩
/-- The `2 × 2` `K₀(q)`-parahoric Gram matrix `[[q² + q + 1, T₁], [T₁†, q² + q + 1]]`. -/
@[expose] def parahoricGramMat (q T₁ T₁Star : R) : Matrix (Fin 2) (Fin 2) R :=
  !![q ^ 2 + q + 1, T₁; T₁Star, q ^ 2 + q + 1]
/-- Explicit determinant `(parahoricGramMat q T₁ T₁Star).det = (q² + q + 1)² - T₁ T₁†`. -/
theorem parahoricGramMat_det (q T₁ T₁Star : R) :
    (parahoricGramMat q T₁ T₁Star).det = (q ^ 2 + q + 1) ^ 2 - T₁ * T₁Star := by
  rw [parahoricGramMat, Matrix.det_fin_two_of]; ring
/-- Cleared `K₀(q)`-parahoric Gram determinant `(q² + q + 1)² e₃ - q² e₁ e₂`. -/
@[expose] def parahoricGramDet (q e₁ e₂ e₃ : R) : R := (q ^ 2 + q + 1) ^ 2 * e₃ - q ^ 2 * e₁ * e₂
/-- Exact link between `parahoricGramDet` and `parahoricGramMat.det` under `T₃ T₁† = T₂`. -/
theorem parahoricGramDet_eq_e3_mul_det (q T₁ T₂ T₃ T₁Star : R) (hstar : T₃ * T₁Star = T₂) :
    parahoricGramDet q T₁ (q * T₂) (q ^ 3 * T₃) =
      (q ^ 3 * T₃) * (parahoricGramMat q T₁ T₁Star).det := by
  rw [parahoricGramDet, parahoricGramMat_det]; linear_combination q ^ 3 * T₁ * hstar
/-- Specialization at `q = -1`: `parahoricGramDet (-1) e₁ e₂ e₃ = -(e₁ e₂ - e₃)`. -/
theorem parahoricGramDet_neg_one (e₁ e₂ e₃ : R) :
    parahoricGramDet (-1) e₁ e₂ e₃ = -(e₁ * e₂ - e₃) := by unfold parahoricGramDet; ring
/-- Specialization at `q = 1`: `parahoricGramDet 1 e₁ e₂ e₃ = 9 e₃ - e₁ e₂`. -/
theorem parahoricGramDet_one (e₁ e₂ e₃ : R) :
    parahoricGramDet 1 e₁ e₂ e₃ = 9 * e₃ - e₁ * e₂ := by unfold parahoricGramDet; ring
/-- **`q ≡ -1 (mod ℓ)` Opposite-Eigenvalue Criterion**: `q = -1` and `α₀ + α₁ = 0` kill both. -/
theorem parahoricGramDet_eq_zero_of_q_neg_one_opposite {q α₀ α₁ α₂ : R}
    (hq : q = -1) (hopp : α₀ + α₁ = 0) :
    parahoricGramDet q (α₀ + α₁ + α₂) (α₀ * α₁ + α₀ * α₂ + α₁ * α₂) (α₀ * α₁ * α₂) = 0 ∧
      u3LevelRaisingResultant q (α₀ + α₁ + α₂) (α₀ * α₁ + α₀ * α₂ + α₁ * α₂)
        (α₀ * α₁ * α₂) = 0 := by
  subst hq; rw [parahoricGramDet_neg_one, u3LevelRaisingResultant_neg_one,
    show (α₀ + α₁ + α₂) * (α₀ * α₁ + α₀ * α₂ + α₁ * α₂) - α₀ * α₁ * α₂ =
      (α₀ + α₁) * (α₀ + α₂) * (α₁ + α₂) by ring, hopp]; simp
/-- Exact `(2, 1)`-Steinberg specialization on `(α, q α, β)`. -/
theorem parahoricGramDet_of_steinbergTwoOne (q α β : R) :
    parahoricGramDet q (α + q * α + β) (α * (q * α) + α * β + (q * α) * β) (α * (q * α) * β) =
      -q * (q + 1) * α * (q ^ 2 * α - β) * (α - q * β) := by unfold parahoricGramDet; ring
/-- Exact full-Steinberg `(3)` specialization: `parahoricGramDet = 0` on `(α, q α, q² α)`. -/
theorem parahoricGramDet_of_fullSteinberg (q α : R) :
    parahoricGramDet q (α + q * α + q ^ 2 * α)
      (α * (q * α) + α * (q ^ 2 * α) + (q * α) * (q ^ 2 * α))
      (α * (q * α) * (q ^ 2 * α)) = 0 := by unfold parahoricGramDet; ring
end U3ParahoricResultant
section IwahoriLagrangeSplitting
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
/-- Lagrange interpolation polynomial `L_i(X) = ∏_{j ≠ i} (α_i - α_j)⁻¹ (X - α_j)` over `R`. -/
@[expose] noncomputable def iwahoriLagrangePoly {n : ℕ} (α : Fin n → R)
    (hsep : ∀ i j : Fin n, i ≠ j → IsUnit (α i - α j)) (i : Fin n) : R[X] :=
  ∏ j : { j : Fin n // j ≠ i }, C (((hsep i j.1 j.2.symm).unit⁻¹ : Rˣ) : R) * (X - C (α j.1))
/-- Evaluation of `iwahoriLagrangePoly` at `α i` equals `1`. -/
theorem eval_iwahoriLagrangePoly_self {n : ℕ} (α : Fin n → R)
    (hsep : ∀ i j : Fin n, i ≠ j → IsUnit (α i - α j)) (i : Fin n) :
    (iwahoriLagrangePoly α hsep i).eval (α i) = 1 := by
  unfold iwahoriLagrangePoly; rw [eval_prod]
  exact Finset.prod_eq_one fun j _ ↦ by
    rw [eval_mul, eval_C, eval_sub, eval_X, eval_C]; exact (hsep i j.1 j.2.symm).unit.inv_mul
/-- Evaluation of `iwahoriLagrangePoly` at `α k` (`k ≠ i`) equals `0`. -/
theorem eval_iwahoriLagrangePoly_of_ne {n : ℕ} (α : Fin n → R)
    (hsep : ∀ i j : Fin n, i ≠ j → IsUnit (α i - α j)) {i k : Fin n} (hki : k ≠ i) :
    (iwahoriLagrangePoly α hsep i).eval (α k) = 0 := by
  unfold iwahoriLagrangePoly; rw [eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ ⟨k, hki⟩) (by simp)
private theorem prod_linear_dvd_of_eval_zero {n : ℕ} (α : Fin n → R)
    (hsep : ∀ i j : Fin n, i ≠ j → IsUnit (α i - α j)) (s : Finset (Fin n)) (P : R[X])
    (hP : ∀ i ∈ s, P.eval (α i) = 0) : (∏ i ∈ s, (X - C (α i))) ∣ P := by
  classical
  induction s using Finset.induction_on generalizing P with
  | empty => simp
  | insert a s ha ih =>
    obtain ⟨Q, hQ⟩ := Polynomial.dvd_iff_isRoot.mpr (hP a (Finset.mem_insert_self a s))
    obtain ⟨W, hW⟩ := ih Q fun i hi ↦ by
      have hPi := hP i (Finset.mem_insert_of_mem hi)
      rw [hQ, eval_mul, eval_sub, eval_X, eval_C] at hPi
      let u := (hsep i a fun h ↦ ha (h ▸ hi)).unit
      rw [← one_mul (Q.eval (α i)), ← u.inv_mul, mul_assoc, show (u : R) = α i - α a from rfl,
        hPi, mul_zero]
    exact ⟨W, by rw [Finset.prod_insert ha, hQ, hW, mul_assoc]⟩
/-- **Partition of Unity for Lagrange Polynomials**: `∑ i, iwahoriLagrangePoly α hsep i = 1`. -/
theorem sum_iwahoriLagrangePoly {n : ℕ} (hn : 0 < n) (α : Fin n → R)
    (hsep : ∀ i j : Fin n, i ≠ j → IsUnit (α i - α j)) :
    ∑ i : Fin n, iwahoriLagrangePoly α hsep i = 1 := by
  by_cases hnt : Nontrivial R
  · set P : R[X] := (∑ i : Fin n, iwahoriLagrangePoly α hsep i) - 1
    obtain ⟨W, hW⟩ := prod_linear_dvd_of_eval_zero α hsep Finset.univ P fun k _ ↦ by
      change evalRingHom (α k) P = 0; simp only [P, map_sub, map_sum, map_one, coe_evalRingHom]
      rw [Finset.sum_eq_single k (fun i _ hik ↦ eval_iwahoriLagrangePoly_of_ne α hsep hik.symm)
        (fun hk ↦ absurd (Finset.mem_univ k) hk), eval_iwahoriLagrangePoly_self, sub_self]
    have hlt_i : ∀ i : Fin n, (iwahoriLagrangePoly α hsep i).natDegree < n := fun i ↦ by
      have hle : (iwahoriLagrangePoly α hsep i).natDegree ≤ ∑ _j : { j : Fin n // j ≠ i }, 1 :=
        (natDegree_prod_le _ _).trans (Finset.sum_le_sum fun j _ ↦
          natDegree_mul_le.trans (by rw [natDegree_C, zero_add]; exact natDegree_X_sub_C_le _))
      exact hle.trans_lt
        (by simpa [Fintype.card_subtype_compl] using Nat.sub_lt (Fin.pos i) Nat.one_pos)
    have hsum_deg : ∀ s : Finset (Fin n),
        (∑ i ∈ s, iwahoriLagrangePoly α hsep i).natDegree < n := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simpa using hn
      | insert a s has ih =>
        rw [Finset.sum_insert has]; exact (natDegree_add_le _ _).trans_lt (max_lt (hlt_i a) ih)
    have hdegP : P.natDegree < n := (natDegree_sub_le _ _).trans_lt <| by
      rw [natDegree_one]; exact max_lt (hsum_deg Finset.univ) hn
    have hP0 : P = 0 := by_contra fun hne ↦ by
      have hWne : W ≠ 0 := fun h0 ↦ hne (by rw [hW, h0, mul_zero])
      have hmon : (∏ i : Fin n, (X - C (α i))).Monic :=
        Polynomial.monic_prod_of_monic _ _ fun i _ ↦ Polynomial.monic_X_sub_C (α i)
      have hpd : (∏ i : Fin n, (X - C (α i))).natDegree = n := by
        rw [Polynomial.natDegree_prod_of_monic _ _ fun i _ ↦ Polynomial.monic_X_sub_C (α i)]; simp
      exact not_lt_of_ge (by rw [hW, hmon.natDegree_mul' hWne, hpd]; exact Nat.le_add_right _ _)
        hdegP
    exact sub_eq_zero.mp hP0
  · rw [not_nontrivial_iff_subsingleton] at hnt; exact Subsingleton.elim _ _
/-- Explicit Iwahori `U_ϖ`-eigenspace projector `e_i = L_i(U)` on an `R`-module `M`. -/
@[expose] noncomputable def iwahoriEigenProj {n : ℕ} (U : M →ₗ[R] M) (α : Fin n → R)
    (hsep : ∀ i j : Fin n, i ≠ j → IsUnit (α i - α j)) (i : Fin n) : M →ₗ[R] M :=
  Polynomial.aeval U (iwahoriLagrangePoly α hsep i)
/-- **Iwahori `U_ϖ` Orthogonal Idempotent Decomposition**: complete orthogonal idempotents
cutting out `ker (U - α_i)`, commuting with Hecke operators, and giving `M = ⨁_i ker (U - α_i)`. -/
theorem iwahoriEigenProj_properties {n : ℕ} (hn : 0 < n) (U : M →ₗ[R] M) (α : Fin n → R)
    (hsep : ∀ i j : Fin n, i ≠ j → IsUnit (α i - α j))
    (hann : Polynomial.aeval U (∏ i : Fin n, (X - C (α i))) = 0) :
    (∑ i : Fin n, iwahoriEigenProj U α hsep i = LinearMap.id) ∧
      (∀ i : Fin n, (U - α i • LinearMap.id).comp (iwahoriEigenProj U α hsep i) = 0) ∧
      (∀ i j : Fin n, i ≠ j →
        (iwahoriEigenProj U α hsep i).comp (iwahoriEigenProj U α hsep j) = 0) ∧
      (∀ i : Fin n,
        (iwahoriEigenProj U α hsep i).comp (iwahoriEigenProj U α hsep i) =
          iwahoriEigenProj U α hsep i) ∧
      (∀ i : Fin n,
        LinearMap.range (iwahoriEigenProj U α hsep i) = LinearMap.ker (U - α i • LinearMap.id)) ∧
      (∀ T : M →ₗ[R] M, Commute T U → ∀ i : Fin n, Commute T (iwahoriEigenProj U α hsep i)) ∧
      DirectSum.IsInternal (fun i : Fin n ↦ LinearMap.ker (U - α i • LinearMap.id)) := by
  have hsum : ∑ i, iwahoriEigenProj U α hsep i = LinearMap.id := by
    simp only [iwahoriEigenProj, ← map_sum, sum_iwahoriLagrangePoly hn α hsep, map_one]; rfl
  have heig : ∀ i, (U - α i • LinearMap.id).comp (iwahoriEigenProj U α hsep i) = 0 := fun i ↦ by
    have hpoly : (X - C (α i)) * iwahoriLagrangePoly α hsep i =
        C (∏ j : { j : Fin n // j ≠ i }, (((hsep i j.1 j.2.symm).unit⁻¹ : Rˣ) : R)) *
          ∏ k : Fin n, (X - C (α k)) := by
      unfold iwahoriLagrangePoly; rw [Finset.prod_mul_distrib, ← map_prod,
        ← Finset.mul_prod_erase Finset.univ (fun k ↦ X - C (α k)) (Finset.mem_univ i),
        show (∏ k ∈ Finset.univ.erase i, (X - C (α k))) =
            ∏ j : { j : Fin n // j ≠ i }, (X - C (α j.1)) from
          Finset.prod_bij (fun k hk ↦ ⟨k, (Finset.mem_erase.mp hk).1⟩) (fun _ _ ↦ Finset.mem_univ _)
            (fun _ _ _ _ h ↦ congrArg Subtype.val h)
            (fun j _ ↦ ⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩, Subtype.ext rfl⟩)
            (fun _ _ ↦ rfl)]; ring
    have h1 := congrArg (Polynomial.aeval U) hpoly; rw [map_mul, map_mul, hann, mul_zero] at h1
    rwa [show Polynomial.aeval U (X - C (α i)) = U - α i • LinearMap.id by
      rw [map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one]; rfl] at h1
  have horth : ∀ i j, i ≠ j →
      (iwahoriEigenProj U α hsep i).comp (iwahoriEigenProj U α hsep j) = 0 := fun i j hij ↦ by
    obtain ⟨_, hQ⟩ := prod_linear_dvd_of_eval_zero α hsep Finset.univ
      (iwahoriLagrangePoly α hsep i * iwahoriLagrangePoly α hsep j) fun k _ ↦ by
        rw [eval_mul]; by_cases hki : k = i
        · subst hki; rw [eval_iwahoriLagrangePoly_of_ne α hsep hij, mul_zero]
        · rw [eval_iwahoriLagrangePoly_of_ne α hsep hki, zero_mul]
    have h1 := congrArg (Polynomial.aeval U) hQ; rw [map_mul, map_mul, hann, zero_mul] at h1
    exact h1
  have hidem : ∀ i, (iwahoriEigenProj U α hsep i).comp (iwahoriEigenProj U α hsep i) =
      iwahoriEigenProj U α hsep i := fun i ↦ LinearMap.ext fun x ↦ by
    have h1 : iwahoriEigenProj U α hsep i ((∑ j, iwahoriEigenProj U α hsep j) x) =
        iwahoriEigenProj U α hsep i x := by rw [hsum, LinearMap.id_apply]
    rwa [LinearMap.sum_apply, map_sum, Finset.sum_eq_single i
      (fun j _ hji ↦ by rw [← LinearMap.comp_apply, horth i j hji.symm, LinearMap.zero_apply])
      (fun hi ↦ absurd (Finset.mem_univ i) hi)] at h1
  have hrange : ∀ i,
      LinearMap.range (iwahoriEigenProj U α hsep i) = LinearMap.ker (U - α i • LinearMap.id) :=
    fun i ↦ le_antisymm (fun _ ⟨x, hx⟩ ↦ by
      rw [← hx, LinearMap.mem_ker, ← LinearMap.comp_apply, heig i, LinearMap.zero_apply])
      fun x hx ↦ ⟨x, by
        have hUx : U x = α i • x := sub_eq_zero.mp (LinearMap.mem_ker.mp hx)
        have hact : ∀ P : R[X], Polynomial.aeval U P x = P.eval (α i) • x := fun P ↦ by
          induction P using Polynomial.induction_on' with
          | add _ _ hp hq => simp only [map_add, LinearMap.add_apply, eval_add, add_smul, hp, hq]
          | monomial k c =>
            have hpow : (U ^ k) x = (α i ^ k) • x := by
              induction k with
              | zero => simp
              | succ k ih =>
                rw [pow_succ', mul_apply_eq_comp, ih, map_smul, hUx, smul_smul, pow_succ]
            rw [aeval_monomial, eval_monomial, mul_apply_eq_comp, Module.algebraMap_end_apply,
              hpow, smul_smul]
        rw [iwahoriEigenProj, hact, eval_iwahoriLagrangePoly_self, one_smul]⟩
  have hcomm : ∀ T : M →ₗ[R] M, Commute T U → ∀ i, Commute T (iwahoriEigenProj U α hsep i) :=
    fun T hTU i ↦ by
      change Commute T (Polynomial.aeval U (iwahoriLagrangePoly α hsep i))
      induction (iwahoriLagrangePoly α hsep i) using Polynomial.induction_on' with
      | add _ _ hp hq => rw [map_add]; exact hp.add_right hq
      | monomial k c => rw [aeval_monomial]; exact (show Commute T (algebraMap R (Module.End R M)
          c) from (Algebra.commutes c T).symm).mul_right (hTU.pow_right k)
  refine ⟨hsum, heig, horth, hidem, hrange, hcomm,
    (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mpr
      ⟨iSupIndep_def.mpr fun i ↦ Submodule.disjoint_def.mpr fun x hxi hxs ↦ by
        have hle : (⨆ j ≠ i, LinearMap.ker (U - α j • LinearMap.id)) ≤
            LinearMap.ker (iwahoriEigenProj U α hsep i) := iSup₂_le fun j hji _ hy ↦ by
          rw [← hrange j] at hy; obtain ⟨z, rfl⟩ := hy
          rw [LinearMap.mem_ker, ← LinearMap.comp_apply, horth i j hji.symm, LinearMap.zero_apply]
        rw [← hrange i] at hxi; obtain ⟨z, rfl⟩ := hxi
        have h0 := LinearMap.mem_ker.mp (hle hxs); rwa [← LinearMap.comp_apply, hidem i] at h0,
      eq_top_iff.mpr fun x _ ↦ by
        rw [show x = ∑ i, iwahoriEigenProj U α hsep i x by
          simpa [LinearMap.sum_apply] using (LinearMap.congr_fun hsum x).symm]
        exact Submodule.sum_mem _ fun i _ ↦ Submodule.mem_iSup_of_mem i (hrange i ▸ ⟨x, rfl⟩)⟩⟩
end IwahoriLagrangeSplitting

/-! ### Section 3: Congruence-Ideal Level-Raising Criterion and Subdirect Hecke Fiber Product -/
section CongruenceLevelRaising
private theorem exists_mul_add_eq_one_of_notMem_maximal {A : Type*} [CommRing A]
    {𝔪 : Ideal A} [𝔪.IsMaximal] {r : A} (hr : r ∉ 𝔪) : ∃ u : A, ∃ m ∈ 𝔪, u * r + m = 1 := by
  have hlt : 𝔪 < Ideal.span {r} ⊔ 𝔪 := lt_of_le_of_ne le_sup_right fun heq ↦
    hr (heq ▸ (le_sup_left : Ideal.span {r} ≤ Ideal.span {r} ⊔ 𝔪) (Ideal.mem_span_singleton_self r))
  have htop : Ideal.span {r} ⊔ 𝔪 = ⊤ :=
    by_contra fun hne ↦ (ne_of_lt hlt) (‹𝔪.IsMaximal›.eq_of_le hne le_sup_right)
  obtain ⟨a, ha, m, hm, ham⟩ := Submodule.mem_sup.mp (htop ▸ (Submodule.mem_top : (1 : A) ∈ ⊤))
  obtain ⟨u, rfl⟩ := Ideal.mem_span_singleton'.mp ha; exact ⟨u, m, hm, ham⟩
/-- Old Hecke annihilator ideal `I_old = Ann_𝕋(M₁^old)` inside `𝕋`. -/
@[expose] def oldAnnIdeal {𝕋 M₀ M₁ : Type*} [CommRing 𝕋] [AddCommGroup M₀] [Module 𝕋 M₀]
    [AddCommGroup M₁] [Module 𝕋 M₁] (α : M₀ →ₗ[𝕋] M₁) : Ideal 𝕋 :=
  Module.annihilator 𝕋 (oldSubmodule α)
/-- New Hecke annihilator ideal `I_new = Ann_𝕋(M₁^new)` inside `𝕋`. -/
@[expose] def newAnnIdeal {𝕋 M₀ M₁ : Type*} [CommRing 𝕋] [AddCommGroup M₀] [Module 𝕋 M₀]
    [AddCommGroup M₁] [Module 𝕋 M₁] (β : M₁ →ₗ[𝕋] M₀) : Ideal 𝕋 :=
  Module.annihilator 𝕋 (newSubmodule β)
/-- Congruence-module Hecke annihilator ideal `Ann_𝕋(M₁ ⧸ (M₁^old ⊔ M₁^new))` inside `𝕋`. -/
@[expose] def congAnnIdeal {𝕋 M₀ M₁ : Type*} [CommRing 𝕋] [AddCommGroup M₀] [Module 𝕋 M₀]
    [AddCommGroup M₁] [Module 𝕋 M₁] (α : M₀ →ₗ[𝕋] M₁) (β : M₁ →ₗ[𝕋] M₀) : Ideal 𝕋 :=
  Module.annihilator 𝕋 (OldNewCongruence α β)
/-- Over a domain `𝒪`, `det(β ∘ α) ≠ 0` gives `ker(β ∘ α) = ⊥`, `α` injective, `old ⊓ new = ⊥`. -/
theorem old_inf_new_eq_bot_of_det_ne_zero {𝒪 𝕋 M₀ M₁ ι : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [CommRing 𝕋] [Algebra 𝒪 𝕋] [Fintype ι] [DecidableEq ι] [AddCommGroup M₀] [Module 𝒪 M₀]
    [Module 𝕋 M₀] [IsScalarTower 𝒪 𝕋 M₀] [AddCommGroup M₁] [Module 𝕋 M₁] (α : M₀ →ₗ[𝕋] M₁)
    (β : M₁ →ₗ[𝕋] M₀) (b : Module.Basis ι 𝒪 M₀)
    (hdet : (LinearMap.toMatrix b b ((degeneracyEndo α β).restrictScalars 𝒪)).det ≠ 0) :
    LinearMap.ker (degeneracyEndo α β) = ⊥ ∧
      Function.Injective α ∧ oldSubmodule α ⊓ newSubmodule β = ⊥ := by
  let G := LinearMap.toMatrix b b ((degeneracyEndo α β).restrictScalars 𝒪)
  have hker : LinearMap.ker (degeneracyEndo α β) = ⊥ := (Submodule.eq_bot_iff _).mpr fun u hu ↦ by
    have hGu : G.mulVec (b.equivFun u) = 0 := by
      have h := LinearMap.toMatrix_mulVec_repr b b ((degeneracyEndo α β).restrictScalars 𝒪) u
      change G.mulVec (b.equivFun u) = b.equivFun (degeneracyEndo α β u) at h
      rw [h, LinearMap.mem_ker.mp hu, map_zero]
    exact b.equivFun.injective ((by_contra fun hne ↦
      hdet (Matrix.exists_mulVec_eq_zero_iff.mp ⟨b.equivFun u, hne, hGu⟩)).trans
      (map_zero b.equivFun).symm)
  refine ⟨hker, LinearMap.ker_eq_bot.mp (le_bot_iff.mp ((ker_le_ker_degeneracyEndo α β).trans
      (le_of_eq hker))), (Submodule.eq_bot_iff _).mpr fun _ ⟨⟨u, hu⟩, hβ⟩ ↦ ?_⟩
  have hmem : u ∈ LinearMap.ker (degeneracyEndo α β) := by
    rw [LinearMap.mem_ker, degeneracyEndo, LinearMap.comp_apply, hu]; exact hβ
  rw [hker, Submodule.mem_bot] at hmem; simp [← hu, hmem]
variable {𝒪 𝕋 M₀ M₁ : Type*} [CommRing 𝒪] [CommRing 𝕋] [Algebra 𝒪 𝕋] [AddCommGroup M₀] [Module 𝒪 M₀]
variable [Module 𝕋 M₀] [IsScalarTower 𝒪 𝕋 M₀] [AddCommGroup M₁] [Module 𝒪 M₁] [Module 𝕋 M₁]
variable [IsScalarTower 𝒪 𝕋 M₁]
/-- **Adjugate Annihilation**: `det(β ∘ α) • x ∈ M₁^old ⊔ M₁^new` for every `x : M₁`. -/
theorem det_smul_mem_old_sup_new {ι : Type*} [Fintype ι] [DecidableEq ι]
    (α : M₀ →ₗ[𝕋] M₁) (β : M₁ →ₗ[𝕋] M₀) (b : Module.Basis ι 𝒪 M₀) (x : M₁) :
    (LinearMap.toMatrix b b ((degeneracyEndo α β).restrictScalars 𝒪)).det • x ∈
      oldSubmodule α ⊔ newSubmodule β := by
  let G := LinearMap.toMatrix b b ((degeneracyEndo α β).restrictScalars 𝒪)
  let adjLin : M₀ →ₗ[𝒪] M₀ := (LinearMap.toMatrix b b).symm G.adjugate
  have hcomp : ((degeneracyEndo α β).restrictScalars 𝒪).comp adjLin = G.det • LinearMap.id :=
    (LinearMap.toMatrix b b).injective <| by rw [LinearMap.toMatrix_comp b b b,
      LinearEquiv.apply_symm_apply, Matrix.mul_adjugate, map_smul, LinearMap.toMatrix_id]
  rw [show G.det • x = α (adjLin (β x)) + (G.det • x - α (adjLin (β x))) by abel]
  exact Submodule.add_mem_sup ⟨adjLin (β x), rfl⟩ (LinearMap.mem_ker.mpr <| by
    rw [map_sub, ← algebraMap_smul 𝕋 G.det x, map_smul, algebraMap_smul,
      show β (α (adjLin (β x))) = G.det • β x from LinearMap.congr_fun hcomp (β x), sub_self])
/-- **Congruence-Ideal Containment under Ihara Saturation**: `I_old ⊔ I_new ≤ congAnnIdeal`. -/
theorem oldAnn_sup_newAnn_le_congAnn [IsDomain 𝒪] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (α : M₀ →ₗ[𝕋] M₁) (β : M₁ →ₗ[𝕋] M₀) (b : Module.Basis ι 𝒪 M₀)
    (hdet : (LinearMap.toMatrix b b ((degeneracyEndo α β).restrictScalars 𝒪)).det ≠ 0)
    (hsat : NoZeroSMulDivisors 𝒪 (M₁ ⧸ (oldSubmodule α).restrictScalars 𝒪)) :
    oldAnnIdeal α ⊔ newAnnIdeal β ≤ congAnnIdeal α β ∧ NoZeroSMulDivisors 𝒪 M₁ := by
  let d : 𝒪 := (LinearMap.toMatrix b b ((degeneracyEndo α β).restrictScalars 𝒪)).det
  have htf₀ : NoZeroSMulDivisors 𝒪 M₀ := ⟨fun {r u} hru ↦ (eq_or_ne r 0).imp_right fun hr0 ↦
    b.equivFun.injective <| by rw [map_zero]; ext i; exact (mul_eq_zero.mp (congrFun
      (show r • b.equivFun u = 0 by rw [← map_smul, hru, map_zero]) i)).resolve_left hr0⟩
  have hinj := (old_inf_new_eq_bot_of_det_ne_zero α β b hdet).2.1
  have htf₁ : NoZeroSMulDivisors 𝒪 M₁ := ⟨fun {r x} hrx ↦ (eq_or_ne r 0).imp_right fun hr0 ↦ by
    have hq : r • (Submodule.Quotient.mk x : M₁ ⧸ (oldSubmodule α).restrictScalars 𝒪) = 0 := by
      rw [← Submodule.Quotient.mk_smul, hrx, Submodule.Quotient.mk_zero]
    obtain ⟨u, rfl⟩ := (Submodule.Quotient.mk_eq_zero _).mp ((smul_eq_zero.mp hq).resolve_left hr0)
    simp [(smul_eq_zero.mp (hinj (by
      rw [← algebraMap_smul 𝕋 r u, map_smul, algebraMap_smul, hrx, map_zero]))).resolve_left hr0]⟩
  refine ⟨sup_le (fun t ht ↦ Module.mem_annihilator.mpr fun q ↦ by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    obtain ⟨u, hu, v, hv, hdx⟩ := Submodule.mem_sup.mp (det_smul_mem_old_sup_new α β b x)
    have htu : t • u = 0 := congrArg Subtype.val (Module.mem_annihilator.mp ht ⟨u, hu⟩)
    exact Submodule.mem_sup_right (LinearMap.mem_ker.mpr ((smul_eq_zero.mp (show d • β (t • x) = 0
      by rw [← algebraMap_smul 𝕋 d, ← map_smul, algebraMap_smul, smul_comm, ← hdx, smul_add,
        htu, zero_add, map_smul, LinearMap.mem_ker.mp hv, smul_zero])).resolve_left hdet)))
    (fun t ht ↦ Module.mem_annihilator.mpr fun q ↦ by
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
      obtain ⟨u, hu, v, hv, hdx⟩ := Submodule.mem_sup.mp (det_smul_mem_old_sup_new α β b x)
      have htv : t • v = 0 := congrArg Subtype.val (Module.mem_annihilator.mp ht ⟨v, hv⟩)
      have hq : d • (Submodule.Quotient.mk (t • x) : M₁ ⧸ (oldSubmodule α).restrictScalars 𝒪) = 0 :=
        by rw [← Submodule.Quotient.mk_smul, smul_comm, ← hdx, smul_add, htv, add_zero,
             Submodule.Quotient.mk_eq_zero]; exact (oldSubmodule α).smul_mem t hu
      exact Submodule.mem_sup_left
        ((Submodule.Quotient.mk_eq_zero _).mp ((smul_eq_zero.mp hq).resolve_left hdet))), htf₁⟩
/-- Under faithfulness, Ihara saturation, and `det(β ∘ α) ≠ 0`, `oldAnnIdeal α ⊓ newAnnIdeal β = ⊥`.
-/
theorem oldAnn_inf_newAnn_eq_bot [IsDomain 𝒪] {ι : Type*} [Fintype ι] [DecidableEq ι]
    [FaithfulSMul 𝕋 M₁] (α : M₀ →ₗ[𝕋] M₁) (β : M₁ →ₗ[𝕋] M₀) (b : Module.Basis ι 𝒪 M₀)
    (hdet : (LinearMap.toMatrix b b ((degeneracyEndo α β).restrictScalars 𝒪)).det ≠ 0)
    (hsat : NoZeroSMulDivisors 𝒪 (M₁ ⧸ (oldSubmodule α).restrictScalars 𝒪)) :
    oldAnnIdeal α ⊓ newAnnIdeal β = ⊥ := by
  have : NoZeroSMulDivisors 𝒪 M₁ := (oldAnn_sup_newAnn_le_congAnn α β b hdet hsat).2
  refine (Submodule.eq_bot_iff _).mpr fun t ⟨htold, htnew⟩ ↦ eq_of_smul_eq_smul (α := M₁) fun x ↦ ?_
  obtain ⟨u, hu, v, hv, hdx⟩ := Submodule.mem_sup.mp (det_smul_mem_old_sup_new α β b x)
  have htu : t • u = 0 := congrArg Subtype.val (Module.mem_annihilator.mp htold ⟨u, hu⟩)
  have htv : t • v = 0 := congrArg Subtype.val (Module.mem_annihilator.mp htnew ⟨v, hv⟩)
  rw [zero_smul]; exact (smul_eq_zero.mp (show (LinearMap.toMatrix b b
    ((degeneracyEndo α β).restrictScalars 𝒪)).det • (t • x) = 0 by
    rw [smul_comm, ← hdx, smul_add, htu, htv, add_zero])).resolve_left hdet
/-- **Subdirect Hecke Fiber Product**: `I ⊓ J = ⊥` gives `𝕋 ≃ₐ[𝒪] (𝕋 ⧸ I) ×_{𝕋 ⧸ (I ⊔ J)} (𝕋 ⧸ J)`.
-/
@[expose] noncomputable def oldNewHeckeFiberProductEquiv (I J : Ideal 𝕋) (hIJ : I ⊓ J = ⊥) :
    𝕋 ≃ₐ[𝒪] CongruenceModule.heckeFiberProduct
        (Ideal.Quotient.factorₐ 𝒪 (le_sup_left : I ≤ I ⊔ J))
        (Ideal.Quotient.factorₐ 𝒪 (le_sup_right : J ≤ I ⊔ J)) :=
  AlgEquiv.ofBijective (CongruenceModule.heckeFiberProductLift
      (Ideal.Quotient.factorₐ 𝒪 (le_sup_left : I ≤ I ⊔ J))
      (Ideal.Quotient.factorₐ 𝒪 (le_sup_right : J ≤ I ⊔ J))
      (Ideal.Quotient.mkₐ 𝒪 I) (Ideal.Quotient.mkₐ 𝒪 J) (by ext t; rfl))
    ⟨fun t₁ t₂ h ↦ sub_eq_zero.mp <| (Submodule.mem_bot 𝕋).mp <| hIJ ▸
      (⟨Ideal.Quotient.eq.mp (congrArg (fun x ↦ x.1.1) h),
        Ideal.Quotient.eq.mp (congrArg (fun x ↦ x.1.2) h)⟩ : t₁ - t₂ ∈ I ⊓ J),
    fun ⟨⟨q₁, q₂⟩, hq⟩ ↦ by
      obtain ⟨t₁, rfl⟩ := Ideal.Quotient.mk_surjective q₁
      obtain ⟨t₂, rfl⟩ := Ideal.Quotient.mk_surjective q₂
      obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp (Ideal.Quotient.eq.mp hq)
      exact ⟨t₁ - a, Subtype.ext (Prod.ext
        (by change Ideal.Quotient.mk I (t₁ - a) = Ideal.Quotient.mk I t₁
            rw [Ideal.Quotient.eq]; simpa using I.neg_mem ha)
        (by change Ideal.Quotient.mk J (t₁ - a) = Ideal.Quotient.mk J t₂
            rw [Ideal.Quotient.eq, show t₁ - a - t₂ = b by linear_combination -hab]; exact hb))⟩⟩
/-- **Support Criterion**: a nonzero `𝕋`-map `OldNewCongruence α β → W` killed by `𝔪` forces
`congAnnIdeal α β ≤ 𝔪`. -/
theorem congAnnIdeal_le_of_nonzero_mod_map (α : M₀ →ₗ[𝕋] M₁) (β : M₁ →ₗ[𝕋] M₀)
    {𝔪 : Ideal 𝕋} [𝔪.IsMaximal] {W : Type*} [AddCommGroup W] [Module 𝕋 W]
    (hW : ∀ m ∈ 𝔪, ∀ w : W, m • w = 0)
    (ψ : OldNewCongruence α β →ₗ[𝕋] W) (hψ : ψ ≠ 0) : congAnnIdeal α β ≤ 𝔪 := by
  by_contra hnot; obtain ⟨c, hc, hc_not⟩ := IsConcreteLE.not_le_iff_exists.mp hnot
  obtain ⟨u, m, hm, hsum⟩ := exists_mul_add_eq_one_of_notMem_maximal hc_not
  refine hψ (LinearMap.ext fun q ↦ ?_)
  rw [← one_smul 𝕋 (ψ q), ← hsum, add_smul, mul_smul, ← map_smul, Module.mem_annihilator.mp hc q,
    map_zero, smul_zero, hW m hm (ψ q), add_zero]; rfl
section ParahoricLevelRaising
variable [IsDomain 𝒪] {N₀ ι : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup N₀] [Module 𝒪 N₀]
variable [Module 𝕋 N₀] [IsScalarTower 𝒪 𝕋 N₀] (α : (N₀ × N₀) →ₗ[𝕋] M₁) (β : M₁ →ₗ[𝕋] (N₀ × N₀))
variable (hβ : Function.Surjective β) (b₀ : Module.Basis ι 𝒪 N₀) (q : 𝒪) (T₁ T₁Star : 𝕋)
variable (hgram : ∀ u v : N₀, degeneracyEndo α β (u, v) =
  ((algebraMap 𝒪 𝕋 (q ^ 2 + q + 1)) • u + T₁ • v,
    T₁Star • u + (algebraMap 𝒪 𝕋 (q ^ 2 + q + 1)) • v))
variable (hdet : (LinearMap.toMatrix (b₀.prod b₀) (b₀.prod b₀)
  ((degeneracyEndo α β).restrictScalars 𝒪)).det ≠ 0)
variable (hsat : NoZeroSMulDivisors 𝒪 (M₁ ⧸ (oldSubmodule α).restrictScalars 𝒪))
include hβ b₀ hgram hdet hsat in
/-- **Parahoric Level-Raising Criterion**: Gram singularity `(q² + q + 1)² - T₁ T₁† ∈ 𝔪` forces
`oldAnnIdeal α ≤ 𝔪 ∧ newAnnIdeal β ≤ 𝔪`. -/
theorem newAnnIdeal_le_of_parahoric_gram_singularity {𝔪 : Ideal 𝕋} [𝔪.IsMaximal]
    (hsupp : (𝔪 • (⊤ : Submodule 𝕋 N₀)) ≠ ⊤)
    (hsing : (algebraMap 𝒪 𝕋 (q ^ 2 + q + 1)) ^ 2 - T₁ * T₁Star ∈ 𝔪) :
    oldAnnIdeal α ≤ 𝔪 ∧ newAnnIdeal β ≤ 𝔪 := by
  let W := N₀ ⧸ (𝔪 • (⊤ : Submodule 𝕋 N₀))
  obtain ⟨u₀, hu₀⟩ : ∃ u₀ : N₀, (Submodule.Quotient.mk u₀ : W) ≠ 0 := by
    by_contra hall; push Not at hall
    exact hsupp (eq_top_iff.mpr fun x _ ↦ (Submodule.Quotient.mk_eq_zero _).mp (hall x))
  have hW_ann : ∀ m ∈ 𝔪, ∀ w : W, m • w = 0 := fun m hm w ↦ by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ w
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    exact Submodule.smul_mem_smul hm Submodule.mem_top
  let c : 𝕋 := algebraMap 𝒪 𝕋 (q ^ 2 + q + 1)
  have h1not : (1 : 𝕋) ∉ 𝔪 := fun h1 ↦ ‹𝔪.IsMaximal›.ne_top ((Ideal.eq_top_iff_one 𝔪).mpr h1)
  obtain ⟨r₁, r₂, hr_unit, hr_c1, hr_c2⟩ : ∃ r₁ r₂ : 𝕋, (r₁ ∉ 𝔪 ∨ r₂ ∉ 𝔪) ∧
      r₁ * c + r₂ * T₁Star ∈ 𝔪 ∧ r₁ * T₁ + r₂ * c ∈ 𝔪 := by
    by_cases hc : c ∈ 𝔪
    · by_cases hT₁ : T₁ ∈ 𝔪
      · exact ⟨1, 0, Or.inl h1not, by simpa using hc, by simpa using hT₁⟩
      · have hprod : T₁ * T₁Star ∈ 𝔪 := by
          rw [show T₁ * T₁Star = c ^ 2 - (c ^ 2 - T₁ * T₁Star) by ring]
          exact 𝔪.sub_mem (by rw [sq]; exact Ideal.mul_mem_left 𝔪 c hc) hsing
        exact ⟨0, 1, Or.inr h1not, by simpa using
          (‹𝔪.IsMaximal›.isPrime.mem_or_mem hprod).resolve_left hT₁, by simpa using hc⟩
    · exact ⟨c, -T₁, Or.inl hc, by rwa [show c * c + -T₁ * T₁Star = c ^ 2 - T₁ * T₁Star by ring],
        by rw [show c * T₁ + -T₁ * c = 0 by ring]; exact 𝔪.zero_mem⟩
  let φ : (N₀ × N₀) →ₗ[𝕋] W :=
    { toFun := fun p ↦ r₁ • Submodule.Quotient.mk p.1 + r₂ • Submodule.Quotient.mk p.2,
      map_add' := fun _ _ ↦ by
        simp only [Prod.fst_add, Prod.snd_add, Submodule.Quotient.mk_add, smul_add]; abel
      map_smul' := fun t _ ↦ by
        simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, Submodule.Quotient.mk_smul,
          smul_add, smul_comm r₁ t, smul_comm r₂ t] }
  have hker_le : LinearMap.range (degeneracyEndo α β) ≤ LinearMap.ker φ := by
    rintro _ ⟨⟨u, v⟩, rfl⟩; rw [LinearMap.mem_ker, hgram u v]
    simp only [φ, LinearMap.coe_mk, AddHom.coe_mk]
    rw [show r₁ • (Submodule.Quotient.mk (c • u + T₁ • v) : W) +
        r₂ • (Submodule.Quotient.mk (T₁Star • u + c • v) : W) =
      (r₁ * c + r₂ * T₁Star) • (Submodule.Quotient.mk u : W) +
        (r₁ * T₁ + r₂ * c) • (Submodule.Quotient.mk v : W) by
      simp only [Submodule.Quotient.mk_add, Submodule.Quotient.mk_smul, smul_add, add_smul,
        mul_smul]; abel, hW_ann _ hr_c1, hW_ann _ hr_c2, add_zero]
  let ψ := (Submodule.liftQ (LinearMap.range (degeneracyEndo α β)) φ hker_le).comp
    (oldNewCongruenceEquivOfSurj α β hβ).toLinearMap
  have hψ_ne : ψ ≠ 0 := fun h0 ↦ by
    have hφ0 : ∀ p, φ p = 0 := fun p ↦ by
      obtain ⟨x, hx⟩ := hβ p; simpa [ψ, hx] using LinearMap.congr_fun h0 (Submodule.Quotient.mk x)
    have hkill : ∀ r ∉ 𝔪, r • (Submodule.Quotient.mk u₀ : W) = 0 → False := fun r hr hru ↦ by
      obtain ⟨u, m, hm, hum⟩ := exists_mul_add_eq_one_of_notMem_maximal hr
      exact hu₀ <| by rw [← one_smul 𝕋 (Submodule.Quotient.mk u₀ : W), ← hum, add_smul, mul_smul,
        hru, smul_zero, hW_ann m hm, add_zero]
    rcases hr_unit with hr₁ | hr₂
    · exact hkill r₁ hr₁ (by simpa [φ] using hφ0 (u₀, 0))
    · exact hkill r₂ hr₂ (by simpa [φ] using hφ0 (0, u₀))
  have hle := (oldAnn_sup_newAnn_le_congAnn α β (b₀.prod b₀) hdet hsat).1.trans
    (congAnnIdeal_le_of_nonzero_mod_map α β hW_ann ψ hψ_ne)
  exact ⟨le_sup_left.trans hle, le_sup_right.trans hle⟩
include hβ b₀ hgram hdet hsat in
/-- **Parahoric `q ≡ -1 (mod ℓ)` Opposite-Eigenvalue Level-Raising**: `α₀ + α₁ = 0` forces
`oldAnnIdeal α ≤ 𝔪 ∧ newAnnIdeal β ≤ 𝔪`. -/
theorem newAnnIdeal_le_of_q_neg_one_eigenpair (T₂ T₃ : 𝕋) {𝔪 : Ideal 𝕋} [𝔪.IsMaximal]
    (hsupp : (𝔪 • (⊤ : Submodule 𝕋 N₀)) ≠ ⊤) (hq : Ideal.Quotient.mk 𝔪 (algebraMap 𝒪 𝕋 q) = -1)
    (hstar : T₃ * T₁Star - T₂ ∈ 𝔪) (hT₃ : T₃ ∉ 𝔪) (α₀ α₁ α₂ : 𝕋 ⧸ 𝔪)
    (he₁ : Ideal.Quotient.mk 𝔪 T₁ = α₀ + α₁ + α₂)
    (he₂ : Ideal.Quotient.mk 𝔪 (algebraMap 𝒪 𝕋 q * T₂) = α₀ * α₁ + α₀ * α₂ + α₁ * α₂)
    (he₃ : Ideal.Quotient.mk 𝔪 (algebraMap 𝒪 𝕋 q ^ 3 * T₃) = α₀ * α₁ * α₂)
    (hopp : α₀ + α₁ = 0) : oldAnnIdeal α ≤ 𝔪 ∧ newAnnIdeal β ≤ 𝔪 := by
  let π := Ideal.Quotient.mk 𝔪
  have hpar := parahoricGramDet_eq_e3_mul_det (π (algebraMap 𝒪 𝕋 q)) (π T₁) (π T₂) (π T₃)
    (π T₁Star) (by rw [← map_mul, ← sub_eq_zero, ← map_sub]; exact
      Ideal.Quotient.eq_zero_iff_mem.mpr hstar)
  rw [show parahoricGramDet (π (algebraMap 𝒪 𝕋 q)) (π T₁) (π (algebraMap 𝒪 𝕋 q) * π T₂)
      (π (algebraMap 𝒪 𝕋 q) ^ 3 * π T₃) = 0 by
    rw [← map_mul, ← map_pow, ← map_mul, he₁, he₂, he₃]
    exact (parahoricGramDet_eq_zero_of_q_neg_one_opposite hq hopp).1] at hpar
  have hdet_q := (mul_eq_zero.mp hpar.symm).resolve_left (by
    rw [hq]; simpa using fun h ↦ hT₃ (Ideal.Quotient.eq_zero_iff_mem.mp h))
  rw [parahoricGramMat_det] at hdet_q
  exact newAnnIdeal_le_of_parahoric_gram_singularity α β hβ b₀ q T₁ T₁Star hgram hdet hsat hsupp
    (Ideal.Quotient.eq_zero_iff_mem.mp <| by
      change π ((algebraMap 𝒪 𝕋 (q ^ 2 + q + 1)) ^ 2 - T₁ * T₁Star) = 0
      simpa [map_sub, map_pow, map_add, map_mul, map_one] using hdet_q)
end ParahoricLevelRaising
end CongruenceLevelRaising

/-! ### Section 4: Deligne–Serre Characteristic-0 Lifting to Newforms at Level `K₀(q)` -/
section DeligneSerreLifting
/-- Over a domain `𝒪`, every minimal prime of an `𝒪`-torsion-free algebra contracts to `⊥`. -/
theorem minimalPrime_comap_eq_bot_of_torsionFree {𝒪 T : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [CommRing T] [Algebra 𝒪 T] [NoZeroSMulDivisors 𝒪 T]
    {p : Ideal T} (hp : p ∈ minimalPrimes T) : p.comap (algebraMap 𝒪 T) = ⊥ :=
  (Submodule.eq_bot_iff _).mpr fun r hr ↦ by_contra fun hr0 ↦
    notMem_nonZeroDivisors_of_mem_mem_minimalPrimes (q := p) hr hp <| mem_nonZeroDivisors_iff.mpr
      ⟨fun _ ht ↦ by rw [← Algebra.smul_def] at ht; exact (smul_eq_zero.mp ht).resolve_left hr0,
        fun _ ht ↦ by
          rw [mul_comm, ← Algebra.smul_def] at ht; exact (smul_eq_zero.mp ht).resolve_left hr0⟩
/-- Every prime ideal of an `𝒪`-torsion-free algebra contains a minimal prime contracting to `⊥`. -/
theorem exists_minimalPrime_le_comap_eq_bot {𝒪 T : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [CommRing T] [Algebra 𝒪 T] [NoZeroSMulDivisors 𝒪 T] (𝔪 : Ideal T) [𝔪.IsPrime] :
    ∃ p ∈ minimalPrimes T, p ≤ 𝔪 ∧ p.comap (algebraMap 𝒪 T) = ⊥ := by
  obtain ⟨p, hp, hple⟩ := Ideal.exists_minimalPrimes_le (I := (⊥ : Ideal T)) (J := 𝔪) bot_le
  exact ⟨p, hp, hple, minimalPrime_comap_eq_bot_of_torsionFree hp⟩
/-- **Minimal-Prime Annihilator**: every minimal prime of a Noetherian ring kills a nonzero element.
-/
theorem exists_nonzero_annihilated_by_minimalPrime {A : Type*} [CommRing A] [IsNoetherianRing A]
    {p : Ideal A} (hp : p ∈ minimalPrimes A) : ∃ a : A, a ≠ 0 ∧ ∀ x ∈ p, x * a = 0 := by
  classical
  have hfin : (minimalPrimes A).Finite := minimalPrimes.finite_of_isNoetherianRing A
  let S : Finset (Ideal A) := hfin.toFinset.erase p
  choose y hy_mem hy_notp using fun q : { q : Ideal A // q ∈ S } ↦
    IsConcreteLE.not_le_iff_exists.mp fun hle ↦ Finset.ne_of_mem_erase q.2
      (le_antisymm hle
        (hp.2 ⟨(hfin.mem_toFinset.mp (Finset.mem_of_mem_erase q.2)).1.1, bot_le⟩ hle))
  let prodY : A := ∏ q : { q : Ideal A // q ∈ S }, y q
  have hprodY_notp : prodY ∉ p := by
    have hp' : p.IsPrime := hp.isPrime
    have hsub : ∀ t : Finset { q : Ideal A // q ∈ S }, (∏ q ∈ t, y q) ∉ p := fun t ↦ by
      induction t using Finset.induction_on with
      | empty => simpa using hp'.one_notMem
      | insert q t hqt ih =>
        rw [Finset.prod_insert hqt]; exact fun hm ↦ (hp'.mem_or_mem hm).elim (hy_notp q) ih
    exact hsub Finset.univ
  have hmul_nil : p * Ideal.span {prodY} ≤ nilradical A := Ideal.mul_le.mpr fun x hx z hz ↦ by
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hz
    have hnil_eq : sInf (minimalPrimes A) = nilradical A := by
      rw [show minimalPrimes A = (⊥ : Ideal A).minimalPrimes from rfl, Ideal.sInf_minimalPrimes]
      ext w; simp [mem_nilradical, Ideal.mem_radical_iff, IsNilpotent]
    rw [← hnil_eq, Submodule.mem_sInf]; intro q hq
    by_cases hqp : q = p
    · subst hqp; exact Ideal.mul_mem_right _ q hx
    · have hqS : q ∈ S := Finset.mem_erase.mpr ⟨hqp, hfin.mem_toFinset.mpr hq⟩
      obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem y (Finset.mem_univ (⟨q, hqS⟩ : { q // q ∈ S }))
      exact Ideal.mul_mem_left q x (Ideal.mul_mem_left q r <| by
        change (∏ q : { q : Ideal A // q ∈ S }, y q) ∈ q
        rw [hc]; exact Ideal.mul_mem_right c q (hy_mem ⟨q, hqS⟩))
  obtain ⟨N, hN⟩ := IsNoetherianRing.isNilpotent_nilradical A
  have hex : ∃ m : ℕ, p ^ m * Ideal.span {prodY ^ N} = ⊥ := ⟨N, le_bot_iff.mp <| by
    rw [← Ideal.span_singleton_pow, ← mul_pow]
    exact (Ideal.pow_right_mono hmul_nil N).trans (le_of_eq hN)⟩
  set k := Nat.find hex; have hk_spec : p ^ k * Ideal.span {prodY ^ N} = ⊥ := Nat.find_spec hex
  have hk_ne : k ≠ 0 := fun h0 ↦ by
    have hmem : prodY ^ N ∈ (⊥ : Ideal A) := (h0 ▸ hk_spec) ▸ (by
      rw [pow_zero, Ideal.one_eq_top, Ideal.top_mul]; exact Ideal.mem_span_singleton_self _)
    exact hprodY_notp (hp.isPrime.mem_of_pow_mem N ((Ideal.mem_bot.mp hmem) ▸ p.zero_mem))
  obtain ⟨a, ha_mem, ha_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (Nat.find_min hex (Nat.sub_one_lt hk_ne))
  refine ⟨a, ha_ne, fun x hx ↦ Ideal.mem_bot.mp ?_⟩
  rw [← hk_spec, ← Nat.succ_pred_eq_of_ne_zero hk_ne, pow_succ', mul_assoc]
  exact Ideal.mul_mem_mul hx ha_mem
/-- On any faithful module `V` over a Noetherian ring `A`, every minimal prime kills a nonzero `v₀`.
-/
theorem exists_nonzero_vector_killed_by_minimalPrime {A V : Type*} [CommRing A] [IsNoetherianRing A]
    [AddCommGroup V] [Module A V] [FaithfulSMul A V] {p : Ideal A} (hp : p ∈ minimalPrimes A) :
    ∃ v₀ : V, v₀ ≠ 0 ∧ ∀ x ∈ p, x • v₀ = 0 := by
  obtain ⟨a, ha0, hpa⟩ := exists_nonzero_annihilated_by_minimalPrime hp
  obtain ⟨v, hv⟩ : ∃ v : V, a • v ≠ 0 := by
    by_contra hall; push Not at hall
    exact ha0 (eq_of_smul_eq_smul (α := V) fun v ↦ by rw [zero_smul]; exact hall v)
  exact ⟨a • v, hv, fun x hx ↦ by rw [← mul_smul, hpa x hx, zero_smul]⟩
/-- **Frobenius-Pairing Simultaneous Eigenvector Construction**: `L := A ⧸ p` is a field admitting
a nonzero joint `A`-eigenvector in `L ⊗[K] V`. -/
theorem exists_nonzero_joint_eigenvector_baseChange {K A V : Type*} [Field K]
    [CommRing A] [Algebra K A] [FiniteDimensional K A]
    [AddCommGroup V] [Module K V] [Module A V] [IsScalarTower K A V] [FaithfulSMul A V]
    {p : Ideal A} (hp : p ∈ minimalPrimes A) :
    IsField (A ⧸ p) ∧ ∃ f : (A ⧸ p) ⊗[K] V, f ≠ 0 ∧
      ∀ a : A, LinearMap.lTensor (A ⧸ p) (Algebra.lsmul K K V a) f =
        (Ideal.Quotient.mk p a) • f := by
  classical
  have : p.IsPrime := hp.isPrime
  have hfield : IsField (A ⧸ p) :=
    isField_of_isIntegral_of_isField' (R := K) (S := A ⧸ p) (Field.toIsField K)
  refine ⟨hfield, ?_⟩
  let : Field (A ⧸ p) := hfield.toField; let L := A ⧸ p
  have : IsNoetherianRing A := (isNoetherianRing_iff (R := A)).mpr
    (isNoetherian_of_tower K (isNoetherian_of_isNoetherianRing_of_finite K A))
  obtain ⟨v₀, hv₀_ne, hv₀_kill⟩ := exists_nonzero_vector_killed_by_minimalPrime (V := V) hp
  let φ : L →ₗ[K] V := Submodule.liftQ (p.restrictScalars K)
    { toFun := fun a ↦ a • v₀, map_add' := fun _ _ ↦ add_smul _ _ v₀,
      map_smul' := fun _ _ ↦ by simp only [RingHom.id_apply, smul_assoc] }
    fun a ha ↦ LinearMap.mem_ker.mpr (hv₀_kill a ha)
  have hφ_act : ∀ (a : A) (x : L), a • φ x = φ (Ideal.Quotient.mk p a * x) := fun a x ↦ by
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x; change a • (b • v₀) = (a * b) • v₀
    rw [mul_smul]
  have : FiniteDimensional K L := Module.Finite.of_surjective
    (Ideal.Quotient.mkₐ K p).toLinearMap Ideal.Quotient.mk_surjective
  let b := Module.finBasis K L; let n := Module.finrank K L
  obtain ⟨i₀, hi₀⟩ : ∃ i : Fin n, b.repr 1 i ≠ 0 := by
    by_contra hall; push Not at hall
    exact one_ne_zero (b.repr.injective (Finsupp.ext fun i ↦ by simpa using hall i))
  let lam : Module.Dual K L := (b.repr 1 i₀)⁻¹ • b.coord i₀
  have hlam_one : lam 1 = 1 := by
    simp only [lam, LinearMap.smul_apply, Module.Basis.coord_apply, smul_eq_mul]
    exact inv_mul_cancel₀ hi₀
  let Ψ : L →ₗ[K] Module.Dual K L :=
    { toFun := fun x ↦
        { toFun := fun y ↦ lam (x * y), map_add' := fun _ _ ↦ by rw [mul_add, map_add],
          map_smul' := fun _ _ ↦ by rw [mul_smul_comm, map_smul]; rfl },
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp [add_mul, map_add],
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp [map_smul] }
  have hΨ_inj : Function.Injective Ψ := (injective_iff_map_eq_zero Ψ).mpr fun x hx ↦
    by_contra fun hx0 ↦ by
      have h0 := LinearMap.congr_fun hx x⁻¹; simp [Ψ, mul_inv_cancel₀ hx0, hlam_one] at h0
  let eΨ : L ≃ₗ[K] Module.Dual K L := LinearEquiv.ofBijective Ψ
    ⟨hΨ_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (Subspace.dual_finrank_eq (K := K) (V := L)).symm).mp hΨ_inj⟩
  let c : Fin n → L := fun i ↦ eΨ.symm (b.coord i)
  have hc_pair : ∀ (i : Fin n) (y : L), lam (c i * y) = b.repr y i := fun i y ↦
    LinearMap.congr_fun (eΨ.apply_symm_apply (b.coord i)) y
  have hdecomp : ∀ y : L, ∑ i : Fin n, lam (c i * y) • b i = y := fun y ↦ by
    simp_rw [hc_pair]; exact b.sum_repr y
  let f : L ⊗[K] V := ∑ i : Fin n, c i ⊗ₜ[K] φ (b i)
  refine ⟨f, fun hf0 ↦ hv₀_ne <| Eq.trans (by
    let ev : L ⊗[K] V →ₗ[K] V := TensorProduct.lift (LinearMap.mk₂ K (fun x v ↦ lam x • v)
      (fun _ _ _ ↦ by rw [map_add, add_smul]) (fun _ _ _ ↦ by rw [map_smul, smul_eq_mul, mul_smul])
      (fun _ _ _ ↦ smul_add _ _ _) (fun _ _ _ ↦ smul_comm _ _ _))
    have hev : ev f = v₀ := by
      simp only [f, map_sum, ev, TensorProduct.lift.tmul, LinearMap.mk₂_apply]
      have h1 : (∑ i : Fin n, lam (c i) • b i) = 1 := by simpa [mul_one] using hdecomp 1
      simp_rw [← map_smul, ← map_sum, h1]; exact one_smul A v₀
    exact hev.symm) (by rw [hf0, map_zero]), fun a ↦ ?_⟩
  let θa : L := Ideal.Quotient.mk p a
  have hdual : ∀ j : Fin n, θa * c j = ∑ i : Fin n, lam (c j * (θa * b i)) • c i := fun j ↦ by
    apply eΨ.injective; apply b.ext; intro k
    change lam ((θa * c j) * b k) = (eΨ (∑ i : Fin n, lam (c j * (θa * b i)) • c i)) (b k)
    rw [map_sum, LinearMap.sum_apply, Finset.sum_congr rfl fun i _ ↦ by
      rw [map_smul, LinearMap.smul_apply, smul_eq_mul,
        show eΨ (c i) (b k) = b.repr (b k) i from hc_pair i (b k), b.repr_self,
        Finsupp.single_apply]]
    simp [congrArg lam (show θa * c j * b k = c j * (θa * b k) by ring)]
  calc LinearMap.lTensor L (Algebra.lsmul K K V a) f
      = ∑ i, c i ⊗ₜ[K] φ (θa * b i) := by
          simp only [f, map_sum, LinearMap.lTensor_tmul, Algebra.lsmul_apply, hφ_act]; rfl
    _ = ∑ i, ∑ j, (lam (c j * (θa * b i)) • c i) ⊗ₜ[K] φ (b j) := Finset.sum_congr rfl fun i _ ↦ by
          conv_lhs => rw [← hdecomp (θa * b i)]
          rw [map_sum, TensorProduct.tmul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by
            rw [map_smul, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
    _ = ∑ j, (θa * c j) ⊗ₜ[K] φ (b j) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ ↦ by rw [← TensorProduct.sum_tmul, ← hdual j]
    _ = θa • f := by simp only [f, Finset.smul_sum, TensorProduct.smul_tmul', smul_eq_mul]
/-- Existence of a characteristic-0 newform lift of a mod-`𝔪` Hecke eigensystem to `L ⊗[𝒪] M₁^new`.
-/
@[expose] def HasCharZeroNewformLift.{u₁, u₂, u₃, u₄} {𝒪 : Type u₁} {𝕋 : Type u₂}
    {M₀ : Type u₃} {M₁ : Type u₄} [CommRing 𝒪] [CommRing 𝕋] [Algebra 𝒪 𝕋] [AddCommGroup M₀]
    [Module 𝕋 M₀] [AddCommGroup M₁] [Module 𝒪 M₁] [Module 𝕋 M₁] [IsScalarTower 𝒪 𝕋 M₁]
    (β : M₁ →ₗ[𝕋] M₀) (𝔪 : Ideal 𝕋) : Prop :=
  ∃ (p : Ideal (𝕋 ⧸ newAnnIdeal β)),
    p.IsPrime ∧ Function.Injective (algebraMap 𝒪 ((𝕋 ⧸ newAnnIdeal β) ⧸ p)) ∧
    (∃ 𝔓 : Ideal ((𝕋 ⧸ newAnnIdeal β) ⧸ p), 𝔓.IsMaximal ∧
      𝔓.comap ((Ideal.Quotient.mkₐ 𝒪 p).comp (Ideal.Quotient.mkₐ 𝒪 (newAnnIdeal β))).toRingHom =
        𝔪) ∧
    ∃ (L : Type (max u₁ u₂)) (_ : Field L) (_ : Algebra 𝒪 L)
      (ιA : ((𝕋 ⧸ newAnnIdeal β) ⧸ p) →ₐ[𝒪] L), Function.Injective ιA ∧
      ∃ f : L ⊗[𝒪] newSubmodule β, f ≠ 0 ∧
        ∀ t : 𝕋, LinearMap.lTensor L (Algebra.lsmul 𝒪 𝒪 (newSubmodule β) t) f =
          ιA (Ideal.Quotient.mk p (Ideal.Quotient.mk (newAnnIdeal β) t)) • f
private noncomputable def baseChangeActK {𝒪 Tnew N : Type*} [CommRing 𝒪]
    [CommRing Tnew] [Algebra 𝒪 Tnew] [AddCommGroup N] [Module 𝒪 N]
    (actAlg : Tnew →ₐ[𝒪] Module.End 𝒪 N) : (FractionRing 𝒪 ⊗[𝒪] Tnew) →ₐ[FractionRing 𝒪]
      Module.End (FractionRing 𝒪) (FractionRing 𝒪 ⊗[𝒪] N) :=
  let K := FractionRing 𝒪
  let actRight : Tnew →ₐ[𝒪] Module.End K (K ⊗[𝒪] N) :=
    { toFun := fun t ↦ LinearMap.baseChange K (actAlg t), map_one' := by ext x; simp,
      map_mul' := fun _ _ ↦ by ext x; simp [map_mul, Module.End.mul_eq_comp],
      map_zero' := by ext x; simp, map_add' := fun _ _ ↦ by ext x; simp [map_add],
      commutes' := fun r ↦ LinearMap.ext fun x ↦ x.inductionOn (fun c v ↦ by
          rw [LinearMap.baseChange_tmul, IsScalarTower.algebraMap_apply 𝒪 K
            (Module.End K (K ⊗[𝒪] N)) r, Module.algebraMap_end_apply, TensorProduct.smul_tmul',
            algebraMap_smul K r c, TensorProduct.smul_tmul]
          exact congrArg (c ⊗ₜ[𝒪] ·) (by rw [AlgHom.commutes, Module.algebraMap_end_apply]))
        (fun _ _ hx hy ↦ by rw [map_add, map_add, hx, hy]) }
  Algebra.TensorProduct.lift (Algebra.ofId K (Module.End K (K ⊗[𝒪] N))) actRight
    fun c t ↦ show Commute (Algebra.ofId K (Module.End K (K ⊗[𝒪] N)) c) (actRight t) from
      Algebra.commutes c (actRight t)
private theorem baseChangeActK_tmul {𝒪 Tnew N : Type*} [CommRing 𝒪]
    [CommRing Tnew] [Algebra 𝒪 Tnew] [AddCommGroup N] [Module 𝒪 N]
    (actAlg : Tnew →ₐ[𝒪] Module.End 𝒪 N) (t : Tnew) :
    baseChangeActK actAlg ((1 : FractionRing 𝒪) ⊗ₜ[𝒪] t) =
      LinearMap.baseChange (FractionRing 𝒪) (actAlg t) := by
  unfold baseChangeActK; rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]; rfl
private theorem baseChangeActK_faithful {𝒪 Tnew N : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [CommRing Tnew] [Algebra 𝒪 Tnew] [AddCommGroup N] [Module 𝒪 N] [NoZeroSMulDivisors 𝒪 N]
    (actAlg : Tnew →ₐ[𝒪] Module.End 𝒪 N) (hactAlg_inj : Function.Injective actAlg) :
    let K := FractionRing 𝒪
    let : Module (K ⊗[𝒪] Tnew) (K ⊗[𝒪] N) :=
      Module.compHom (K ⊗[𝒪] N) (baseChangeActK actAlg).toRingHom
    FaithfulSMul (K ⊗[𝒪] Tnew) (K ⊗[𝒪] N) := by
  classical
  intro K _; let TK := K ⊗[𝒪] Tnew; let VK := K ⊗[𝒪] N
  let : Algebra Tnew TK := Algebra.TensorProduct.rightAlgebra
  have : IsScalarTower 𝒪 Tnew TK :=
    IsScalarTower.of_algebraMap_eq fun r ↦ (Algebra.TensorProduct.includeRight.commutes r).symm
  let S : Submonoid Tnew := Algebra.algebraMapSubmonoid Tnew (nonZeroDivisors 𝒪)
  have hlocTK : IsLocalization S TK := isLocalizedModule_iff_isLocalization.mp <|
    (isLocalizedModule_iff_isBaseChange (nonZeroDivisors 𝒪) K _).mpr <|
      TensorProduct.isBaseChange 𝒪 Tnew K
  refine ⟨fun {x y} hxy ↦ sub_eq_zero.mp ?_⟩
  have h0 : ∀ v : VK, baseChangeActK actAlg (x - y) v = 0 := fun v ↦ by
    rw [map_sub, LinearMap.sub_apply, sub_eq_zero]; exact hxy v
  obtain ⟨⟨t, s⟩, hts⟩ := IsLocalization.surj S (x - y)
  have ht0 : t = 0 := hactAlg_inj <| by
    rw [map_zero]; apply LinearMap.ext; intro v
    have hact_t : (1 : K) ⊗ₜ[𝒪] (actAlg t v) = 0 := by
      have h2 := congrArg (fun a ↦ baseChangeActK actAlg a (1 ⊗ₜ[𝒪] v)) hts
      rw [show baseChangeActK actAlg ((x - y) * algebraMap Tnew TK s.1) (1 ⊗ₜ[𝒪] v) = 0 by
            rw [map_mul, mul_apply_eq_comp, h0],
          show baseChangeActK actAlg (algebraMap Tnew TK t) (1 ⊗ₜ[𝒪] v) = (1 : K) ⊗ₜ[𝒪] actAlg t v
            by change baseChangeActK actAlg ((1 : K) ⊗ₜ[𝒪] t) (1 ⊗ₜ[𝒪] v) = _
               rw [baseChangeActK_tmul, LinearMap.baseChange_tmul]] at h2; exact h2.symm
    have : IsLocalizedModule (nonZeroDivisors 𝒪) (TensorProduct.mk 𝒪 K N 1) :=
      IsLocalization.tensorProduct_isLocalizedModule (nonZeroDivisors 𝒪) K
    obtain ⟨s', hs'⟩ := (IsLocalizedModule.eq_iff_exists (nonZeroDivisors 𝒪)
      (TensorProduct.mk 𝒪 K N 1)).mp
        (hact_t.trans (TensorProduct.tmul_zero (R := 𝒪) (N := N) (1 : K)).symm)
    rw [smul_zero] at hs'
    exact (smul_eq_zero.mp hs').resolve_left (mem_nonZeroDivisors_iff_ne_zero.mp s'.2)
  rw [ht0, map_zero] at hts; exact (IsLocalization.map_units TK s).mul_left_eq_zero.mp hts
private theorem deligne_serre_baseChange_lift.{u₁, u₂, u₄} {𝒪 : Type u₁} {Tnew : Type u₂}
    {N : Type u₄} [CommRing 𝒪] [IsDomain 𝒪] [CommRing Tnew] [Algebra 𝒪 Tnew] [Module.Finite 𝒪 Tnew]
    [AddCommGroup N] [Module 𝒪 N] [NoZeroSMulDivisors 𝒪 N]
    (actAlg : Tnew →ₐ[𝒪] Module.End 𝒪 N) (hactAlg_inj : Function.Injective actAlg)
    {p : Ideal Tnew} (hp_min : p ∈ minimalPrimes Tnew)
    (hp_bot : p.comap (algebraMap 𝒪 Tnew) = ⊥) :
    ∃ (L : Type (max u₁ u₂)) (_ : Field L) (_ : Algebra 𝒪 L)
      (ιA : (Tnew ⧸ p) →ₐ[𝒪] L), Function.Injective ιA ∧ ∃ f : L ⊗[𝒪] N, f ≠ 0 ∧
        ∀ q : Tnew, LinearMap.lTensor L (actAlg q) f = ιA (Ideal.Quotient.mk p q) • f := by
  classical
  let K := FractionRing 𝒪; let TK := K ⊗[𝒪] Tnew; let VK := K ⊗[𝒪] N
  let : Module TK VK := Module.compHom VK (baseChangeActK actAlg).toRingHom
  have : IsScalarTower K TK VK := ⟨fun c x v ↦ by
    change baseChangeActK actAlg (c • x) v = c • baseChangeActK actAlg x v; rw [map_smul]; rfl⟩
  have : FaithfulSMul TK VK := baseChangeActK_faithful actAlg hactAlg_inj
  let : Algebra Tnew TK := Algebra.TensorProduct.rightAlgebra
  have : IsScalarTower 𝒪 Tnew TK :=
    IsScalarTower.of_algebraMap_eq fun r ↦ (Algebra.TensorProduct.includeRight.commutes r).symm
  let S : Submonoid Tnew := Algebra.algebraMapSubmonoid Tnew (nonZeroDivisors 𝒪)
  have hlocTK : IsLocalization S TK := isLocalizedModule_iff_isLocalization.mp <|
    (isLocalizedModule_iff_isBaseChange (nonZeroDivisors 𝒪) K _).mpr <|
      TensorProduct.isBaseChange 𝒪 Tnew K
  have hdisj : Disjoint (S : Set Tnew) (p : Set Tnew) := Set.disjoint_left.mpr fun _ ⟨r, hr, h⟩ hp ↦
    mem_nonZeroDivisors_iff_ne_zero.mp hr
      ((Submodule.mem_bot _).mp (hp_bot ▸ Ideal.mem_comap.mpr (h ▸ hp)))
  let pK : Ideal TK := p.map (algebraMap Tnew TK)
  have hcomap : Ideal.under Tnew pK = p :=
    IsLocalization.under_map_of_isPrime_disjoint S TK hp_min.isPrime hdisj
  have hpK_min : pK ∈ minimalPrimes TK := by
    have hmap := IsLocalization.minimalPrimes_map S TK (⊥ : Ideal Tnew)
    rw [Ideal.map_bot] at hmap
    change pK ∈ (⊥ : Ideal TK).minimalPrimes; rw [hmap, Set.mem_preimage, hcomap]; exact hp_min
  have : FiniteDimensional K TK := by
    obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := 𝒪) (M := Tnew)
    exact ⟨⟨s.image (fun t ↦ (1 : K) ⊗ₜ[𝒪] t), eq_top_iff.mpr fun x _ ↦ x.inductionOn
      (fun c t ↦ Submodule.span_induction (p := fun y _ ↦ c ⊗ₜ[𝒪] y ∈ _)
        (fun y hy ↦ by rw [← mul_one c, ← smul_eq_mul, ← TensorProduct.smul_tmul']
                       exact Submodule.smul_mem _ c (Submodule.subset_span
                         (Finset.mem_image_of_mem _ hy)))
        (by rw [TensorProduct.tmul_zero]; exact Submodule.zero_mem _)
        (fun _ _ _ _ ha hb ↦ by rw [TensorProduct.tmul_add]; exact Submodule.add_mem _ ha hb)
        (fun r _ _ hy ↦ by rw [← TensorProduct.smul_tmul, ← algebraMap_smul K r]
                           exact Submodule.smul_mem _ _ hy) (hs.symm ▸ Submodule.mem_top))
      (fun _ _ hx hy ↦ Submodule.add_mem _ hx hy)⟩⟩
  obtain ⟨hfieldL, f', hf'_ne, hf'_eig⟩ :=
    exists_nonzero_joint_eigenvector_baseChange (K := K) (A := TK) (V := VK) hpK_min
  let : Field (TK ⧸ pK) := hfieldL.toField; let L := TK ⧸ pK
  let ιA : (Tnew ⧸ p) →ₐ[𝒪] L := Ideal.Quotient.liftₐ p
    ((Ideal.Quotient.mkₐ 𝒪 pK).comp (Algebra.TensorProduct.includeRight : Tnew →ₐ[𝒪] TK))
    fun t ht ↦ Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ ht)
  have hιA_inj : Function.Injective ιA := (RingHom.injective_iff_ker_eq_bot ιA.toRingHom).mpr <|
    (Submodule.eq_bot_iff _).mpr fun q hq ↦ by
      obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective q
      exact Ideal.Quotient.eq_zero_iff_mem.mpr
        (hcomap ▸ Ideal.mem_comap.mpr (Ideal.Quotient.eq_zero_iff_mem.mp hq))
  let e : L ⊗[K] VK ≃ₗ[L] L ⊗[𝒪] N := TensorProduct.AlgebraTensorModule.cancelBaseChange 𝒪 K L L N
  refine ⟨L, inferInstance, inferInstance, ιA, hιA_inj, e f',
    fun h0 ↦ hf'_ne (e.injective (h0.trans (map_zero e).symm)), fun q ↦ ?_⟩
  have heig := hf'_eig ((1 : K) ⊗ₜ[𝒪] q)
  rw [show Algebra.lsmul K K VK ((1 : K) ⊗ₜ[𝒪] q) = LinearMap.baseChange K (actAlg q) from
    LinearMap.ext fun x ↦ congrArg (· x) (baseChangeActK_tmul actAlg q)] at heig
  have hcomm : ∀ z : L ⊗[K] VK, LinearMap.lTensor L (actAlg q) (e z) =
      e (LinearMap.lTensor L (LinearMap.baseChange K (actAlg q)) z) := fun z ↦
    z.inductionOn (fun a w ↦ w.inductionOn
      (fun c v ↦ by dsimp only [e]; rw [TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul,
        LinearMap.lTensor_tmul, LinearMap.lTensor_tmul, LinearMap.baseChange_tmul,
        TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul])
      (fun _ _ h₁ h₂ ↦ by simp only [TensorProduct.tmul_add, map_add, h₁, h₂]))
      (fun _ _ h₁ h₂ ↦ by simp only [map_add, h₁, h₂])
  rw [hcomm f', heig, map_smul]; exact congrArg (· • e f')
    (show Ideal.Quotient.mk pK ((1 : K) ⊗ₜ[𝒪] q) = ιA (Ideal.Quotient.mk p q) from rfl)
/-- **Deligne–Serre Newform Lifting**: `newAnnIdeal β ≤ 𝔪` implies `HasCharZeroNewformLift β 𝔪`. -/
theorem deligne_serre_newform_lift {𝒪 𝕋 M₀ M₁ : Type*}
    [CommRing 𝒪] [IsDomain 𝒪] [CommRing 𝕋] [Algebra 𝒪 𝕋] [Module.Finite 𝒪 𝕋]
    [AddCommGroup M₀] [Module 𝕋 M₀] [AddCommGroup M₁] [Module 𝒪 M₁] [Module 𝕋 M₁]
    [IsScalarTower 𝒪 𝕋 M₁] [NoZeroSMulDivisors 𝒪 M₁]
    (β : M₁ →ₗ[𝕋] M₀) {𝔪 : Ideal 𝕋} [𝔪.IsMaximal] (hnew : newAnnIdeal β ≤ 𝔪) :
    HasCharZeroNewformLift (𝒪 := 𝒪) β 𝔪 := by
  classical
  let I := newAnnIdeal β; let Tnew := 𝕋 ⧸ I; let N := newSubmodule β
  have htfN : NoZeroSMulDivisors 𝒪 N := ⟨fun {r v} hrv ↦
    (smul_eq_zero.mp (congrArg Subtype.val hrv)).imp_right Subtype.ext⟩
  have htfTnew : NoZeroSMulDivisors 𝒪 Tnew := ⟨fun {r q} hrq ↦ (eq_or_ne r 0).imp_right fun hr0 ↦ by
    obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective q
    have hmem : r • t ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp <| by
      rw [Algebra.smul_def, map_mul]; exact (Algebra.smul_def r _).symm.trans hrq
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Module.mem_annihilator.mpr fun v ↦
      (smul_eq_zero.mp (by rw [← smul_assoc]; exact Module.mem_annihilator.mp hmem v)).resolve_left
        hr0)⟩
  let 𝔪new : Ideal Tnew := 𝔪.map (Ideal.Quotient.mk I)
  have h𝔪new_comap : 𝔪new.comap (Ideal.Quotient.mk I) = 𝔪 := by
    rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective]
    change 𝔪 ⊔ RingHom.ker (Ideal.Quotient.mk I) = 𝔪; rw [Ideal.mk_ker, sup_eq_left.mpr hnew]
  have h𝔪new_max : 𝔪new.IsMaximal := (Ideal.Quotient.maximal_ideal_iff_isField_quotient _).mpr
    ((DoubleQuot.quotQuotEquivQuotOfLE hnew).toMulEquiv.isField
      ((Ideal.Quotient.maximal_ideal_iff_isField_quotient 𝔪).mp ‹𝔪.IsMaximal›))
  have : 𝔪new.IsPrime := h𝔪new_max.isPrime
  obtain ⟨p, hp_min, hp_le, hp_bot⟩ := exists_minimalPrime_le_comap_eq_bot (𝒪 := 𝒪) 𝔪new
  have : p.IsPrime := hp_min.isPrime
  have hinjO : Function.Injective (algebraMap 𝒪 (Tnew ⧸ p)) :=
    (RingHom.injective_iff_ker_eq_bot _).mpr <| by
      ext r; simp only [RingHom.mem_ker, Submodule.mem_bot]
      change Ideal.Quotient.mk p (algebraMap 𝒪 Tnew r) = 0 ↔ r = 0
      rw [Ideal.Quotient.eq_zero_iff_mem]
      exact ⟨fun hr ↦ (Submodule.mem_bot _).mp (hp_bot ▸ Ideal.mem_comap.mpr hr),
        fun hr ↦ by rw [hr, map_zero]; exact p.zero_mem⟩
  let 𝔓 : Ideal (Tnew ⧸ p) := 𝔪new.map (Ideal.Quotient.mk p)
  have h𝔓_max : 𝔓.IsMaximal := (Ideal.Quotient.maximal_ideal_iff_isField_quotient _).mpr
    ((DoubleQuot.quotQuotEquivQuotOfLE hp_le).toMulEquiv.isField
      ((Ideal.Quotient.maximal_ideal_iff_isField_quotient 𝔪new).mp h𝔪new_max))
  have h𝔓_comap :
      𝔓.comap ((Ideal.Quotient.mkₐ 𝒪 p).comp (Ideal.Quotient.mkₐ 𝒪 I)).toRingHom = 𝔪 := by
    change (𝔪new.map (Ideal.Quotient.mk p)).comap ((Ideal.Quotient.mk p).comp
      (Ideal.Quotient.mk I)) = 𝔪
    rw [← Ideal.comap_comap, Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective]
    change (𝔪new ⊔ RingHom.ker (Ideal.Quotient.mk p)).comap (Ideal.Quotient.mk I) = 𝔪
    rw [Ideal.mk_ker, sup_eq_left.mpr hp_le, h𝔪new_comap]
  have : Module.Finite 𝒪 Tnew := Module.Finite.of_surjective
    (Ideal.Quotient.mkₐ 𝒪 I).toLinearMap Ideal.Quotient.mk_surjective
  let actAlg : Tnew →ₐ[𝒪] Module.End 𝒪 N := Ideal.Quotient.liftₐ I (Algebra.lsmul 𝒪 𝒪 N)
    fun t ht ↦ LinearMap.ext fun v ↦ Module.mem_annihilator.mp ht v
  have hactAlg_inj : Function.Injective actAlg := (RingHom.injective_iff_ker_eq_bot _).mpr <|
    (Submodule.eq_bot_iff _).mpr fun q hq ↦ by
      obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective q
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Module.mem_annihilator.mpr (LinearMap.congr_fun hq))
  obtain ⟨L, hFL, hAL, ιA, hιA, f, hf_ne, hf_eig⟩ :=
    deligne_serre_baseChange_lift actAlg hactAlg_inj hp_min hp_bot
  exact ⟨p, hp_min.isPrime, hinjO, ⟨𝔓, h𝔓_max, h𝔓_comap⟩, L, hFL, hAL, ιA, hιA, f, hf_ne,
    fun t ↦ hf_eig (Ideal.Quotient.mk I t)⟩
/-- **End-to-End `U(3)` Parahoric Level-Raising & Characteristic-0 Newform Lifting Theorem**. -/
theorem unitary_u3_level_raising_newform_lift {𝒪 𝕋 N₀ M₁ ι : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [CommRing 𝕋] [Algebra 𝒪 𝕋] [Module.Finite 𝒪 𝕋] [Fintype ι] [DecidableEq ι]
    [AddCommGroup N₀] [Module 𝒪 N₀] [Module 𝕋 N₀] [IsScalarTower 𝒪 𝕋 N₀] [AddCommGroup M₁]
    [Module 𝒪 M₁] [Module 𝕋 M₁] [IsScalarTower 𝒪 𝕋 M₁] (α : (N₀ × N₀) →ₗ[𝕋] M₁)
    (β : M₁ →ₗ[𝕋] (N₀ × N₀)) (hβ : Function.Surjective β) (b₀ : Module.Basis ι 𝒪 N₀) (q : 𝒪)
    (T₁ T₁Star : 𝕋) (hgram : ∀ u v : N₀, degeneracyEndo α β (u, v) =
      ((algebraMap 𝒪 𝕋 (q ^ 2 + q + 1)) • u + T₁ • v,
        T₁Star • u + (algebraMap 𝒪 𝕋 (q ^ 2 + q + 1)) • v))
    (hdet : (LinearMap.toMatrix (b₀.prod b₀) (b₀.prod b₀)
      ((degeneracyEndo α β).restrictScalars 𝒪)).det ≠ 0)
    (hsat : NoZeroSMulDivisors 𝒪 (M₁ ⧸ (oldSubmodule α).restrictScalars 𝒪))
    {𝔪 : Ideal 𝕋} [𝔪.IsMaximal] (hsupp : (𝔪 • (⊤ : Submodule 𝕋 N₀)) ≠ ⊤)
    (hsing : (algebraMap 𝒪 𝕋 (q ^ 2 + q + 1)) ^ 2 - T₁ * T₁Star ∈ 𝔪) :
    HasCharZeroNewformLift (𝒪 := 𝒪) β 𝔪 := by
  have : NoZeroSMulDivisors 𝒪 M₁ := (oldAnn_sup_newAnn_le_congAnn α β (b₀.prod b₀) hdet hsat).2
  exact deligne_serre_newform_lift β (newAnnIdeal_le_of_parahoric_gram_singularity α β hβ b₀ q
    T₁ T₁Star hgram hdet hsat hsupp hsing).2
end DeligneSerreLifting

/-! ### Section 5: Ihara-Avoidance Special-Fiber Congruence, Realizations, and Sharpness -/
section IharaAvoidanceSpecialFiber
/-- **Special-Fiber Cubic Characteristic Polynomial Congruence** for `TaylorPseudochar G A 3`. -/
theorem charpolyThree_mod_eq_of_trace_mod_eq {G A B : Type*} [Monoid G] [CommRing A] [CommRing B]
    [Invertible (2 : A)] [Invertible (3 : A)] [Invertible (2 : B)] [Invertible (3 : B)]
    (π : A →+* B) (T₁ T₂ : TaylorPseudochar G A 3) (hcong : ∀ g : G, π (T₁ g) = π (T₂ g))
    (g : G) : (charpolyThree T₁ g).map π = (charpolyThree T₂ g).map π := by
  have heq : T₁.map π = T₂.map π := TaylorPseudochar.ext hcong
  rw [← charpolyThree_map T₁ π g, ← charpolyThree_map T₂ π g, heq]
/-- **Ihara-Avoidance Tame Inertia Specialization**: `(X - χ g)(X - 1)² ≡ (X - 1)³ (mod π)`. -/
theorem tameInertia_charpoly_specializes_unipotent {G A B : Type*} [Monoid G] [CommRing A]
    [CommRing B] [Invertible (2 : A)] [Invertible (3 : A)]
    (π : A →+* B) (χ : G →* A) (htriv : ∀ g : G, π (χ g) = 1) (g : G) :
    (charpolyThree (TaylorPseudochar.ofThreeChars χ (1 : G →* A) (1 : G →* A)) g).map π =
      (X - 1 : B[X]) ^ 3 := by
  rw [charpolyThree_ofThreeChars]
  simp only [MonoidHom.one_apply, map_one, Polynomial.map_mul, Polynomial.map_sub,
    Polynomial.map_X, Polynomial.map_C, Polynomial.map_one, htriv g]; ring
/-- **Iwahori `3 × 3` GMA Special-Fiber Trace Splitting** modulo `totalReducibilityIdeal = (ϖ)`. -/
theorem iharaAvoidance_iwahoriGma_special_fiber {G 𝒪 : Type*} [Monoid G] [CommRing 𝒪] (ϖ : 𝒪)
    (ρ : G →* GmaElem (iwahoriGma 𝒪 3 ϖ)) (g : G) :
    (iwahoriGma 𝒪 3 ϖ).totalReducibilityIdeal = Ideal.span {ϖ} ∧
      Ideal.Quotient.mk (Ideal.span {ϖ}) (iwahoriTracePseudochar 3 ϖ ρ g) =
        ∑ i : Fin 3, (iwahoriGma 𝒪 3 ϖ).diagModHom (Ideal.span {ϖ})
          (le_of_eq (iwahoriGma_totalReducibilityIdeal (by decide : 2 ≤ 3) ϖ)) i (ρ g) := by
  refine ⟨iwahoriGma_totalReducibilityIdeal (by decide : 2 ≤ 3) ϖ, ?_⟩
  rw [iwahoriTracePseudochar_apply]
  change Ideal.Quotient.mk (Ideal.span {ϖ}) (∑ i : Fin 3, (ρ g).entry i i) = _
  rw [map_sum]; rfl
end IharaAvoidanceSpecialFiber
section ConcreteGroundRealizations
/-- **Closed Ground Realization 1 (`AlgModFormSpace` 2-to-6 Covering Degeneracy)** with `2 + 4 = 6`
old/new splitting and Petersson-orthogonal nonzero forms. -/
theorem ground_algModForm_two_to_six_degeneracy :
    let π : Fin 6 → Bool := fun j ↦ decide (j.val < 3)
    let Γ₀ : Bool → Type := fun _ ↦ Unit; let Γ₁ : Fin 6 → Type := fun _ ↦ Unit
    let ι : ∀ j : Fin 6, Γ₁ j →* Γ₀ (π j) := fun _ ↦ 1
    let ρ₀ : ∀ i : Bool, Γ₀ i →* (ℂ →ₗ[ℂ] ℂ) := fun _ ↦ 1
    let ρ₁ : ∀ j : Fin 6, Γ₁ j →* (ℂ →ₗ[ℂ] ℂ) := fun _ ↦ 1
    let α := levelPullback π ι ρ₀ ρ₁ (fun _ _ ↦ rfl); let β := levelTrace π ρ₀ ρ₁
    (∀ i : Bool, coveringFiberDegree π Γ₀ Γ₁ i = 3) ∧ β.comp α = (3 : ℂ) • LinearMap.id ∧
      IsCompl (LinearMap.range α) (LinearMap.ker β) ∧
      Module.finrank ℂ (AlgModFormSpace (Fin 6) Γ₁ ρ₁) = 6 ∧
      Module.finrank ℂ (AlgModFormSpace Bool Γ₀ ρ₀) = 2 ∧
      Module.finrank ℂ (LinearMap.ker β) = 4 ∧
      ∃ f ∈ LinearMap.range α, ∃ g ∈ LinearMap.ker β, f ≠ 0 ∧ g ≠ 0 ∧ ⟪f, g⟫_ℂ = 0 := by
  intro π Γ₀ Γ₁ ι ρ₀ ρ₁ α β
  have hfib_f : Finset.univ.filter (fun j : Fin 6 ↦ π j = false) = {3, 4, 5} := by decide
  have hfib_t : Finset.univ.filter (fun j : Fin 6 ↦ π j = true) = {0, 1, 2} := by decide
  have hdeg : ∀ i : Bool, coveringFiberDegree π Γ₀ Γ₁ i = 3 := fun i ↦ by
    unfold coveringFiberDegree; cases i <;> [rw [hfib_f]; rw [hfib_t]] <;> simp
  have hdim1 : Module.finrank ℂ (AlgModFormSpace (Fin 6) Γ₁ ρ₁) = 6 := by
    rw [finrank_algModFormSpace_of_neat (isNeatStabilizer_iff_subsingleton.mpr fun _ ↦
      inferInstance)]; simp
  have hdim0 : Module.finrank ℂ (AlgModFormSpace Bool Γ₀ ρ₀) = 2 := by
    rw [finrank_algModFormSpace_of_neat (isNeatStabilizer_iff_subsingleton.mpr fun _ ↦
      inferInstance)]; simp
  have hdim_new : Module.finrank ℂ (LinearMap.ker β) = 4 := by
    have hsum := finrank_algModFormSpace_eq_old_add_new π ι ρ₀ ρ₁ (fun _ _ ↦ rfl)
      (by norm_num : (3 : ℂ) ≠ 0) hdeg
    rw [hdim1, hdim0] at hsum; dsimp only [β]; omega
  let f₀ : AlgModFormSpace Bool Γ₀ ρ₀ := ⟨fun _ ↦ (1 : ℂ), fun _ _ ↦ rfl⟩
  let g : AlgModFormSpace (Fin 6) Γ₁ ρ₁ :=
    ⟨fun j ↦ if j = 0 then (1 : ℂ) else if j = 1 then (-1 : ℂ) else 0, fun _ _ ↦ rfl⟩
  have hg_ker : g ∈ LinearMap.ker β := LinearMap.mem_ker.mpr <| AlgModFormSpace.ext <|
    funext fun i ↦ by
      change β g i = 0; rw [levelTrace_apply, finiteStabAvg_apply]
      have hsum : (∑ j ∈ Finset.univ.filter (fun j : Fin 6 ↦ π j = i),
          ((Fintype.card Unit : ℂ) / (Fintype.card Unit : ℂ)) • g j) = 0 := by
        cases i <;> [rw [hfib_f]; rw [hfib_t]] <;> simp only [Fintype.card_unit, Nat.cast_one,
          div_one, one_smul, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
          Fin.reduceEq, or_self, not_false_eq_true, Finset.sum_singleton]
        · change (0 : ℂ) + (0 + 0) = 0; ring
        · change (1 : ℂ) + (-1 + 0) = 0; ring
      rw [hsum]; simp
  have hsym₀ : ∀ i : Bool, (finiteStabAvg (Γ₀ i) (ρ₀ i)).IsSymmetric := fun i x y ↦ by
    rw [finiteStabAvg_apply, finiteStabAvg_apply]; simp [ρ₀]
  exact ⟨hdeg, levelTrace_comp_levelPullback_eq_smul π ι ρ₀ ρ₁ (fun _ _ ↦ rfl) 3 hdeg,
    (isCompl_old_new_algModFormSpace π ι ρ₀ ρ₁ (fun _ _ ↦ rfl)
      (by norm_num : (3 : ℂ) ≠ 0) hdeg).2.2, hdim1, hdim0, hdim_new, α f₀, ⟨f₀, rfl⟩, g, hg_ker,
    fun h ↦ one_ne_zero (congrArg (fun x : AlgModFormSpace (Fin 6) Γ₁ ρ₁ ↦ x 0) h),
    fun h ↦ one_ne_zero (congrArg (fun x : AlgModFormSpace (Fin 6) Γ₁ ρ₁ ↦ x 0) h),
    old_orthogonal_new_algModFormSpace π ι ρ₀ ρ₁ (fun _ _ ↦ rfl) hsym₀ ⟨f₀, rfl⟩ hg_ker⟩
private instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩
private lemma z5_irred_five : Irreducible (5 : ℤ_[5]) := by
  simpa using PadicInt.irreducible_p (p := 5)
private lemma z5_isUnit_of_not_dvd {n : ℕ} (hn : ¬ (5 ∣ n)) : IsUnit (n : ℤ_[5]) := by
  have hbez : (5 : ℤ) * Nat.gcdA 5 n + (n : ℤ) * Nat.gcdB 5 n = 1 := by
    simpa [Nat.Coprime.gcd_eq_one ((Nat.Prime.coprime_iff_not_dvd (by decide)).mpr hn)] using
      (Nat.gcd_eq_gcd_ab 5 n).symm
  have hcast : (5 : ℤ_[5]) * (Nat.gcdA 5 n : ℤ_[5]) + (n : ℤ_[5]) * (Nat.gcdB 5 n : ℤ_[5]) = 1 := by
    exact_mod_cast hbez
  by_contra hnu; exact (IsLocalRing.maximalIdeal.isMaximal ℤ_[5]).ne_top <|
    (Ideal.eq_top_iff_one _).mpr <| hcast ▸ (IsLocalRing.maximalIdeal ℤ_[5]).add_mem
      (Ideal.mul_mem_right _ _ ((IsLocalRing.mem_maximalIdeal _).mpr z5_irred_five.not_isUnit))
      (Ideal.mul_mem_right _ _ ((IsLocalRing.mem_maximalIdeal _).mpr hnu))
/-- **Closed Ground Realization 2 (`ℤ_[5]` Parahoric `q = 4 ≡ -1 (mod 5)` Level-Raising Lift)**
with `parahoricGramMat 4 4 4 = !![21, 4; 4, 21]`, congruence length `2`, and char-0 newform lift. -/
theorem ground_z5_parahoric_q4_level_raising_lift :
    ∃ (𝕋 : Type) (_ : CommRing 𝕋) (_ : Algebra ℤ_[5] 𝕋) (_ : Module.Finite ℤ_[5] 𝕋)
      (M₀ M₁ : Type) (_ : AddCommGroup M₀) (_ : Module ℤ_[5] M₀) (_ : Module 𝕋 M₀)
      (_ : IsScalarTower ℤ_[5] 𝕋 M₀) (_ : AddCommGroup M₁) (_ : Module ℤ_[5] M₁) (_ : Module 𝕋 M₁)
      (_ : IsScalarTower ℤ_[5] 𝕋 M₁) (α : (M₀ × M₀) →ₗ[𝕋] M₁) (β : M₁ →ₗ[𝕋] (M₀ × M₀))
      (𝔪 : Ideal 𝕋) (_ : 𝔪.IsMaximal),
      Module.length ℤ_[5]
        (OldNewCongruence (α.restrictScalars ℤ_[5]) (β.restrictScalars ℤ_[5])) = 2 ∧
      oldAnnIdeal α ⊔ newAnnIdeal β ≤ congAnnIdeal α β ∧
      newAnnIdeal β ≤ 𝔪 ∧ HasCharZeroNewformLift (𝒪 := ℤ_[5]) β 𝔪 := by
  have hu17_u : IsUnit (17 : ℤ_[5]) := by simpa using z5_isUnit_of_not_dvd (n := 17) (by decide)
  let u4 : ℤ_[5]ˣ := (z5_isUnit_of_not_dvd (n := 4) (by decide)).unit
  let u4i : ℤ_[5] := (u4⁻¹ : ℤ_[5]ˣ); have hu4 : (4 : ℤ_[5]) * u4i = 1 := u4.val_inv
  let α : (ℤ_[5] × ℤ_[5]) →ₗ[ℤ_[5]] (ℤ_[5] × ℤ_[5] × ℤ_[5]) :=
    { toFun := fun p ↦ (p.1, p.2, 0),
      map_add' := fun _ _ ↦ Prod.ext rfl (Prod.ext rfl (add_zero 0).symm),
      map_smul' := fun r _ ↦ Prod.ext rfl (Prod.ext rfl (mul_zero r).symm) }
  let β : (ℤ_[5] × ℤ_[5] × ℤ_[5]) →ₗ[ℤ_[5]] (ℤ_[5] × ℤ_[5]) :=
    { toFun := fun w ↦ (21 * w.1 + 4 * w.2.1 + w.2.2, 4 * w.1 + 21 * w.2.1),
      map_add' := fun u v ↦ Prod.ext
        (by change 21 * (u.1 + v.1) + 4 * (u.2.1 + v.2.1) + (u.2.2 + v.2.2) =
          (21 * u.1 + 4 * u.2.1 + u.2.2) + (21 * v.1 + 4 * v.2.1 + v.2.2); ring)
        (by change 4 * (u.1 + v.1) + 21 * (u.2.1 + v.2.1) =
          (4 * u.1 + 21 * u.2.1) + (4 * v.1 + 21 * v.2.1); ring),
      map_smul' := fun r w ↦ Prod.ext
        (by change 21 * (r * w.1) + 4 * (r * w.2.1) + (r * w.2.2) =
          r * (21 * w.1 + 4 * w.2.1 + w.2.2); ring)
        (by change 4 * (r * w.1) + 21 * (r * w.2.1) = r * (4 * w.1 + 21 * w.2.1); ring) }
  have hβ : Function.Surjective β := fun ⟨a, b⟩ ↦
    ⟨(u4i * b, 0, a - 21 * (u4i * b)), Prod.ext
      (by change 21 * (u4i * b) + 4 * 0 + (a - 21 * (u4i * b)) = a; ring)
      (by change 4 * (u4i * b) + 21 * 0 = b; linear_combination b * hu4)⟩
  let b₀ : Module.Basis (Fin 1) ℤ_[5] ℤ_[5] := Module.Basis.singleton (Fin 1) ℤ_[5]
  have hgram : ∀ u v : ℤ_[5], degeneracyEndo α β (u, v) =
      ((algebraMap ℤ_[5] ℤ_[5] ((4 : ℤ_[5]) ^ 2 + 4 + 1)) • u + (4 : ℤ_[5]) • v,
        (4 : ℤ_[5]) • u + (algebraMap ℤ_[5] ℤ_[5] ((4 : ℤ_[5]) ^ 2 + 4 + 1)) • v) := fun u v ↦
    Prod.ext (by change 21 * u + 4 * v + 0 = (4 ^ 2 + 4 + 1) * u + 4 * v; ring)
      (by change 4 * u + 21 * v = 4 * u + (4 ^ 2 + 4 + 1) * v; ring)
  have hdet_eq : (LinearMap.toMatrix (b₀.prod b₀) (b₀.prod b₀)
      ((degeneracyEndo α β).restrictScalars ℤ_[5])).det = 425 := by
    have hb0 : b₀ 0 = 1 := Module.Basis.singleton_apply (Fin 1) ℤ_[5] 0
    have hr0 : ∀ u : ℤ_[5], b₀.repr u 0 = u := fun u ↦ Module.Basis.singleton_repr (Fin 1) ℤ_[5] u 0
    let e2 : (Fin 1 ⊕ Fin 1) ≃ Fin 2 :=
      { toFun := Sum.elim (fun _ ↦ 0) (fun _ ↦ 1),
        invFun := fun i ↦ if i = 0 then Sum.inl 0 else Sum.inr 0,
        left_inv := fun s ↦ by rcases s with i | i <;> fin_cases i <;> rfl,
        right_inv := fun i ↦ by fin_cases i <;> rfl }
    have he0 : e2.symm 0 = Sum.inl 0 := rfl; have he1 : e2.symm 1 = Sum.inr 0 := rfl
    rw [← Matrix.det_reindex_self e2, Matrix.det_fin_two]
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, he0, he1, LinearMap.toMatrix_apply,
      LinearMap.restrictScalars_apply, Module.Basis.prod_apply, Sum.elim_inl, Sum.elim_inr,
      Function.comp_apply, LinearMap.inl_apply, LinearMap.inr_apply, Module.Basis.prod_repr_inl,
      Module.Basis.prod_repr_inr, degeneracyEndo, LinearMap.comp_apply, α, β,
      LinearMap.coe_mk, AddHom.coe_mk, hb0, hr0]; norm_num
  have hdet : (LinearMap.toMatrix (b₀.prod b₀) (b₀.prod b₀)
      ((degeneracyEndo α β).restrictScalars ℤ_[5])).det ≠ 0 := by
    rw [hdet_eq]; intro h; have h1 := congrArg (algebraMap ℤ_[5] ℚ_[5]) h; norm_num at h1
  have hsat : NoZeroSMulDivisors ℤ_[5]
      ((ℤ_[5] × ℤ_[5] × ℤ_[5]) ⧸ (oldSubmodule α).restrictScalars ℤ_[5]) := by
    let proj2 : (ℤ_[5] × ℤ_[5] × ℤ_[5]) →ₗ[ℤ_[5]] ℤ_[5] :=
      { toFun := fun w ↦ w.2.2, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    have hker : LinearMap.ker proj2 = (oldSubmodule α).restrictScalars ℤ_[5] := by
      ext w; change w.2.2 = 0 ↔ ∃ p : ℤ_[5] × ℤ_[5], α p = w
      exact ⟨fun hc ↦ ⟨(w.1, w.2.1), Prod.ext rfl (Prod.ext rfl hc.symm)⟩,
        fun ⟨_, hp⟩ ↦ by rw [← hp]; rfl⟩
    let eqv := (Submodule.quotEquivOfEq _ _ hker.symm).trans
      (LinearMap.quotKerEquivOfSurjective proj2 fun z ↦ ⟨(0, 0, z), rfl⟩)
    exact ⟨fun {r q} hrq ↦ (smul_eq_zero.mp (by rw [← map_smul, hrq, map_zero] :
      r • eqv q = 0)).imp_right fun h ↦ eqv.injective (h.trans (map_zero eqv).symm)⟩
  let 𝔪 : Ideal ℤ_[5] := IsLocalRing.maximalIdeal ℤ_[5]
  have hsupp : (𝔪 • (⊤ : Submodule ℤ_[5] ℤ_[5])) ≠ ⊤ := fun htop ↦
    (IsLocalRing.maximalIdeal.isMaximal ℤ_[5]).ne_top <| (Ideal.eq_top_iff_one _).mpr <|
      Submodule.smul_induction_on (p := fun x ↦ x ∈ 𝔪) (htop.symm ▸ Submodule.mem_top)
        (fun _ hr n _ ↦ Ideal.mul_mem_right n 𝔪 hr) (fun _ _ ha hb ↦ 𝔪.add_mem ha hb)
  have hsing : (algebraMap ℤ_[5] ℤ_[5] ((4 : ℤ_[5]) ^ 2 + 4 + 1)) ^ 2 - (4 : ℤ_[5]) * 4 ∈ 𝔪 := by
    rw [show (algebraMap ℤ_[5] ℤ_[5] ((4 : ℤ_[5]) ^ 2 + 4 + 1)) ^ 2 - (4 : ℤ_[5]) * 4 =
      (5 : ℤ_[5]) * 85 by norm_num]
    exact Ideal.mul_mem_right 85 𝔪 ((IsLocalRing.mem_maximalIdeal _).mpr z5_irred_five.not_isUnit)
  have hlen : Module.length ℤ_[5]
      (OldNewCongruence (α.restrictScalars ℤ_[5]) (β.restrictScalars ℤ_[5])) = 2 := by
    rw [length_oldNewCongruence_eq_addVal_det (α.restrictScalars ℤ_[5]) (β.restrictScalars ℤ_[5])
      hβ (b₀.prod b₀)]
    change addVal ℤ_[5] (LinearMap.toMatrix (b₀.prod b₀) (b₀.prod b₀)
      ((degeneracyEndo α β).restrictScalars ℤ_[5])).det = 2
    rw [hdet_eq, show (425 : ℤ_[5]) = (5 : ℤ_[5]) ^ 2 * 17 by norm_num, addVal_mul, addVal_pow,
      addVal_uniformizer z5_irred_five, addVal_eq_zero_iff.mpr hu17_u]; simp
  exact ⟨ℤ_[5], inferInstance, inferInstance, inferInstance, ℤ_[5], ℤ_[5] × ℤ_[5] × ℤ_[5],
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, α, β, 𝔪, IsLocalRing.maximalIdeal.isMaximal ℤ_[5], hlen,
    (oldAnn_sup_newAnn_le_congAnn α β (b₀.prod b₀) hdet hsat).1,
    (newAnnIdeal_le_of_parahoric_gram_singularity α β hβ b₀ 4 4 4 hgram hdet hsat hsupp hsing).2,
    unitary_u3_level_raising_newform_lift α β hβ b₀ 4 4 4 hgram hdet hsat hsupp hsing⟩
end ConcreteGroundRealizations
section SharpnessCounterexamples
/-- **Sharpness Counterexample 1**: at `q = 6 ≡ 1 (mod 5)` with distinct Frobenius eigenvalues,
both resultant and Gram determinant are nonzero mod `5` and `parahoricGramMat 6 6 6` is a unit. -/
theorem sharpness_q_equiv_one_distinct_roots_no_congruence :
    u3LevelRaisingResultant (6 : ZMod 5) (1 + 2 + 3) (1 * 2 + 1 * 3 + 2 * 3) (1 * 2 * 3) ≠ 0 ∧
      parahoricGramDet (6 : ZMod 5) (1 + 2 + 3) (1 * 2 + 1 * 3 + 2 * 3) (1 * 2 * 3) ≠ 0 ∧
      (parahoricGramMat (6 : ℤ_[5]) 6 6).det = 1813 ∧
      IsUnit (parahoricGramMat (6 : ℤ_[5]) 6 6).det ∧ Module.length ℤ_[5]
        ((Fin 2 → ℤ_[5]) ⧸ LinearMap.range (parahoricGramMat (6 : ℤ_[5]) 6 6).mulVecLin) = 0 := by
  have hdet : (parahoricGramMat (6 : ℤ_[5]) 6 6).det = 1813 := by
    rw [parahoricGramMat_det]; norm_num
  have hunit : IsUnit (parahoricGramMat (6 : ℤ_[5]) 6 6).det :=
    hdet ▸ z5_isUnit_of_not_dvd (n := 1813) (by decide)
  exact ⟨by decide, by decide, hdet, hunit, by
    rw [length_coker_eq_addVal_det, addVal_eq_zero_iff.mpr hunit]⟩
/-- **Sharpness Counterexample 2 (Necessity of Ihara Saturation)**: `α(u) = (5 u, 0)` with
`β(x, y) = x` has congruence length `1` yet `newAnnIdeal β ≰ congAnnIdeal α β`. -/
theorem sharpness_ihara_saturation_necessary :
    let : Module (ℤ_[5] × ℤ_[5]) ℤ_[5] := Module.compHom ℤ_[5] (RingHom.fst ℤ_[5] ℤ_[5])
    let : IsScalarTower ℤ_[5] (ℤ_[5] × ℤ_[5]) ℤ_[5] := ⟨fun _ _ _ ↦ mul_assoc _ _ _⟩
    let α : ℤ_[5] →ₗ[ℤ_[5] × ℤ_[5]] (ℤ_[5] × ℤ_[5]) :=
      { toFun := fun u ↦ (5 * u, 0),
        map_add' := fun _ _ ↦ Prod.ext (mul_add 5 _ _) (add_zero 0).symm,
        map_smul' := fun t u ↦ Prod.ext (by change 5 * (t.1 * u) = t.1 * (5 * u); ring) (by simp) }
    let β : (ℤ_[5] × ℤ_[5]) →ₗ[ℤ_[5] × ℤ_[5]] ℤ_[5] :=
      { toFun := Prod.fst, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    Function.Surjective β ∧ Module.length ℤ_[5]
        (OldNewCongruence (α.restrictScalars ℤ_[5]) (β.restrictScalars ℤ_[5])) = 1 ∧
      ¬ (newAnnIdeal β ≤ congAnnIdeal α β) := by
  intro _ _ α β; have hsurj : Function.Surjective β := fun x ↦ ⟨(x, 0), rfl⟩
  have hlen : Module.length ℤ_[5]
      (OldNewCongruence (α.restrictScalars ℤ_[5]) (β.restrictScalars ℤ_[5])) = 1 := by
    let b := Module.Basis.singleton (Fin 1) ℤ_[5]
    rw [length_oldNewCongruence_eq_addVal_det (α.restrictScalars ℤ_[5]) (β.restrictScalars ℤ_[5])
      hsurj b, show (LinearMap.toMatrix b b (degeneracyEndo (α.restrictScalars ℤ_[5])
      (β.restrictScalars ℤ_[5]))).det = 5 by
      simp [Matrix.det_unique, LinearMap.toMatrix_apply, b, degeneracyEndo, α, β]; rfl,
      addVal_uniformizer z5_irred_five]
  refine ⟨hsurj, hlen, fun hle ↦ ?_⟩
  have hmem_new : ((1, 0) : ℤ_[5] × ℤ_[5]) ∈ newAnnIdeal β := Module.mem_annihilator.mpr
    fun ⟨⟨x, _⟩, hxy⟩ ↦ Subtype.ext <| Prod.ext (by have hx : x = 0 := hxy; simp [hx]) (by simp)
  have hq : ((1, 0) : ℤ_[5] × ℤ_[5]) • (Submodule.Quotient.mk ((1, 0) : ℤ_[5] × ℤ_[5]) :
      OldNewCongruence α β) = 0 := Module.mem_annihilator.mp (hle hmem_new) _
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hq
  obtain ⟨_, ⟨u, hu⟩, ⟨x, _⟩, hxy, hsum⟩ := Submodule.mem_sup.mp hq
  refine z5_irred_five.not_isUnit (isUnit_iff_exists_inv.mpr ⟨u, ?_⟩)
  have hfst := congrArg Prod.fst hsum; rw [← hu] at hfst; simpa [α, show x = 0 from hxy] using hfst
end SharpnessCounterexamples

end PaperLib.NumberTheory.GaloisDeformation.ThornePatching
