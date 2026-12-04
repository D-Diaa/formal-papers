/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.ProjectiveSpace.VanishingOrder

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Zariski-Open Density and Hyperplane Multiplicity Bounds for Projective Vanishing Orders

Over an infinite field $K$, this module establishes Zariski-open density of projective vanishing
order along linear subspaces $W \le K^\sigma$. Over an arbitrary field $K$, it derives Bézout and
inductive hyperplane multiplicity interpolation bounds for homogeneous polynomials, together with
explicit rational sharpness witnesses. All results are proved under standard Lean axioms.

## Main results

- **Zariski-open density over infinite fields**:
  - `MvPolynomial.exists_mem_compl_proper_subspaces`
  - `MvPolynomial.le_vanishingOrderSubspace_of_compl_proper_subspaces`
  - `MvPolynomial.le_vanishingOrderSubspace_iff_forall_projOrderAt`
  - `MvPolynomial.le_vanishingOrderSubspace_iff_forall_mem_projectivization`
- **Hyperplane multiplicity interpolation bounds**:
  - `MvPolynomial.eq_zero_of_lt_sum_hyperplane_vanishingOrder`
  - `MvPolynomial.eq_zero_of_sum_hyperplane_vanishingOrder_gt`
  - `MvPolynomial.le_vanishingOrderSubspace_of_sum_hyperplane_sub_gt`
  - `MvPolynomial.le_vanishingOrderSubspace_hyperplane_of_sum_sub_gt`
- **Concrete rational witnesses**:
  - `MvPolynomial.projOrderAt_nodalCubic_rat`
  - `MvPolynomial.sum_hyperplane_vanishingOrder_sharpness_rat`
  - `MvPolynomial.sum_hyperplane_sub_sharpness_rat`

## References

- C. Bocci and B. Harbourne, *Comparing powers and symbolic powers of ideals*,
  J. Algebraic Geom. **19** (2010), no. 3, 399–417, doi:10.1090/S1056-3911-09-00530-X.
- D. Eisenbud, *Commutative Algebra with a View Toward Algebraic Geometry*,
  Graduate Texts in Mathematics **150**, Springer, 1995, doi:10.1007/978-1-4612-5350-1.
- W. Fulton, *Intersection Theory*, 2nd ed., Ergebnisse der Mathematik und ihrer Grenzgebiete,
  Springer, 1998, doi:10.1007/978-1-4612-1700-8.
- J. Harris, *Algebraic Geometry: A First Course*, Graduate Texts in Mathematics **133**,
  Springer, 1992, doi:10.1007/978-1-4757-2189-8.

## Tags

projective space, vanishing order, hyperplane multiplicity, Zariski density, homogeneous polynomial
-/

public section

namespace MvPolynomial

open scoped LinearAlgebra.Projectivization
open PaperLib.Projectivization (hyperplane hyperplane_mk)

section SplitHelpers

variable {K σ τ : Type*} [Field K]

private theorem linearFormOfDual_proj [Fintype σ] (i : σ) :
    linearFormOfDual (LinearMap.proj i : Module.Dual K (σ → K)) = X i := by
  classical
  rw [linearFormOfDual_def, Finset.sum_eq_single i] <;> simp [Pi.single_apply, eq_comm]

private noncomputable def pullbackAlgHom [Fintype τ] (L : (τ → K) →ₗ[K] (σ → K)) :
    MvPolynomial σ K →ₐ[K] MvPolynomial τ K :=
  aeval fun i ↦ linearFormOfDual ((LinearMap.proj i).comp L)

private theorem pullbackAlgHom_X [Fintype τ] (L : (τ → K) →ₗ[K] (σ → K)) (i : σ) :
    pullbackAlgHom L (X i) = linearFormOfDual ((LinearMap.proj i).comp L) := aeval_X _ i

private theorem pullbackAlgHom_linearFormOfDual [Fintype σ] [Fintype τ]
    (L : (τ → K) →ₗ[K] (σ → K)) (φ : Module.Dual K (σ → K)) :
    pullbackAlgHom L (linearFormOfDual φ) = linearFormOfDual (φ.comp L) := by
  classical
  have hlin : (∑ i, φ (Pi.single i 1) • ((LinearMap.proj i).comp L)) = φ.comp L :=
    LinearMap.ext fun c ↦ by
      have hc : L c = ∑ i, L c i • Pi.single i 1 := by ext i; simp [Pi.single_apply]
      conv_rhs => rw [LinearMap.comp_apply, hc, map_sum]
      simp [mul_comm]
  have hsum : ∀ s : Finset σ,
      linearFormOfDual (∑ i ∈ s, φ (Pi.single i 1) • ((LinearMap.proj i).comp L)) =
        ∑ i ∈ s, C (φ (Pi.single i 1)) *
          linearFormOfDual ((LinearMap.proj i).comp L) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a t hat ih =>
      rw [Finset.sum_insert hat, linearFormOfDual_add, linearFormOfDual_smul, ih,
        Finset.sum_insert hat]
  rw [← hlin, linearFormOfDual_def, map_sum, hsum]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [pullbackAlgHom_X]

private theorem pullbackAlgHom_id [Fintype σ] :
    pullbackAlgHom (LinearMap.id : (σ → K) →ₗ[K] (σ → K)) = AlgHom.id K _ :=
  algHom_ext fun i ↦ by rw [pullbackAlgHom_X, LinearMap.comp_id, linearFormOfDual_proj]; rfl

private theorem pullbackAlgHom_comp {υ : Type*} [Fintype τ] [Fintype υ]
    (L₁ : (τ → K) →ₗ[K] (σ → K)) (L₂ : (υ → K) →ₗ[K] (τ → K)) :
    pullbackAlgHom (L₁.comp L₂) = (pullbackAlgHom L₂).comp (pullbackAlgHom L₁) :=
  algHom_ext fun i ↦ by
    simp only [AlgHom.comp_apply, pullbackAlgHom_X, pullbackAlgHom_linearFormOfDual,
      LinearMap.comp_assoc]

private noncomputable def pullbackAlgEquiv [Fintype σ] [Fintype τ]
    (e : (τ → K) ≃ₗ[K] (σ → K)) : MvPolynomial σ K ≃ₐ[K] MvPolynomial τ K :=
  AlgEquiv.ofAlgHom (pullbackAlgHom e.toLinearMap) (pullbackAlgHom e.symm.toLinearMap)
    (by rw [← pullbackAlgHom_comp, e.symm_comp, pullbackAlgHom_id])
    (by rw [← pullbackAlgHom_comp, e.comp_symm, pullbackAlgHom_id])

private theorem isHomogeneous_pullbackAlgHom [Fintype τ] (L : (τ → K) →ₗ[K] (σ → K))
    {f : MvPolynomial σ K} {d : ℕ} (hf : f.IsHomogeneous d) :
    (pullbackAlgHom L f).IsHomogeneous d := by
  rw [pullbackAlgHom, ← one_mul d]; exact hf.aeval _ fun i ↦ isHomogeneous_linearFormOfDual _

private theorem mem_map_ringEquiv_iff {R₁ R₂ : Type*} [CommSemiring R₁] [CommSemiring R₂]
    (e : R₁ ≃+* R₂) (I : Ideal R₁) (x : R₁) : e x ∈ I.map e.toRingHom ↔ x ∈ I := by
  change x ∈ Ideal.comap e.toRingHom (Ideal.map e.toRingHom I) ↔ x ∈ I
  rw [I.comap_map_of_bijective e.toRingHom e.bijective]

private theorem map_pullbackAlgEquiv_subspaceVanishingIdeal [Fintype σ] [Fintype τ]
    (e : (τ → K) ≃ₗ[K] (σ → K)) (W : Submodule K (σ → K)) :
    (subspaceVanishingIdeal W).map (pullbackAlgEquiv e).toRingHom =
      subspaceVanishingIdeal (W.comap e.toLinearMap) := by
  rw [subspaceVanishingIdeal_def, subspaceVanishingIdeal_def, Ideal.map_span]
  congr 1; ext p; constructor
  · rintro ⟨_, ⟨φ, hφ, rfl⟩, rfl⟩
    exact ⟨φ.comp e.toLinearMap, fun c hc ↦ hφ (e c) hc,
      (pullbackAlgHom_linearFormOfDual e.toLinearMap φ).symm⟩
  · rintro ⟨ψ, hψ, rfl⟩
    refine ⟨linearFormOfDual (ψ.comp e.symm.toLinearMap),
      ⟨ψ.comp e.symm.toLinearMap, fun w hw ↦ hψ (e.symm w) (by simpa using hw), rfl⟩, ?_⟩
    change pullbackAlgHom e.toLinearMap _ = _
    rw [pullbackAlgHom_linearFormOfDual, LinearMap.comp_assoc, e.symm_comp, LinearMap.comp_id]

private theorem mem_pow_subspaceVanishingIdeal_pullbackAlgEquiv_iff [Fintype σ] [Fintype τ]
    (e : (τ → K) ≃ₗ[K] (σ → K)) (W : Submodule K (σ → K)) (f : MvPolynomial σ K) (k : ℕ) :
    pullbackAlgEquiv e f ∈ subspaceVanishingIdeal (W.comap e.toLinearMap) ^ k ↔
      f ∈ subspaceVanishingIdeal W ^ k := by
  rw [← map_pullbackAlgEquiv_subspaceVanishingIdeal, ← Ideal.map_pow]
  exact mem_map_ringEquiv_iff (pullbackAlgEquiv e).toRingEquiv _ f

variable (K) in
private def fstSubspace (ι₁ ι₂ : Type*) : Submodule K ((ι₁ ⊕ ι₂) → K) :=
  ⨅ j : ι₂, LinearMap.ker (LinearMap.proj (R := K) (Sum.inr j))

private theorem mem_fstSubspace_iff {ι₁ ι₂ : Type*} {c : (ι₁ ⊕ ι₂) → K} :
    c ∈ fstSubspace K ι₁ ι₂ ↔ ∀ j : ι₂, c (Sum.inr j) = 0 := by
  simp [fstSubspace, Submodule.mem_iInf]

private theorem subspaceVanishingIdeal_fst {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] :
    subspaceVanishingIdeal (fstSubspace K ι₁ ι₂) =
      Ideal.span (Set.range fun j : ι₂ ↦ (X (Sum.inr j) : MvPolynomial (ι₁ ⊕ ι₂) K)) := by
  classical
  refine le_antisymm ?_ (Ideal.span_le.mpr (Set.range_subset_iff.mpr fun j ↦
    linearFormOfDual_proj (K := K) (Sum.inr j : ι₁ ⊕ ι₂) ▸
      linearFormOfDual_mem_subspaceVanishingIdeal fun _ hc ↦ mem_fstSubspace_iff.mp hc j))
  rw [subspaceVanishingIdeal_def, Ideal.span_le]
  rintro _ ⟨φ, hφ, rfl⟩; rw [linearFormOfDual_def, Fintype.sum_sum_type]
  have hinl : ∑ i : ι₁, C (φ (Pi.single (Sum.inl i : ι₁ ⊕ ι₂) 1)) *
      X (Sum.inl i : ι₁ ⊕ ι₂) = 0 := Finset.sum_eq_zero fun i _ ↦ by
    rw [hφ _ (mem_fstSubspace_iff.mpr fun j ↦ by simp), C_0, zero_mul]
  rw [hinl, zero_add]
  exact Ideal.sum_mem _ fun j _ ↦
    Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_range_self j))

private noncomputable def splitAlgEquiv (ι₁ ι₂ : Type*) :
    MvPolynomial (ι₁ ⊕ ι₂) K ≃ₐ[K] MvPolynomial ι₂ (MvPolynomial ι₁ K) :=
  (renameEquiv K (Equiv.sumComm ι₁ ι₂)).trans (sumAlgEquiv K ι₂ ι₁)

private theorem splitAlgEquiv_C {ι₁ ι₂ : Type*} (a : K) :
    splitAlgEquiv (K := K) ι₁ ι₂ (C a) = C (C a) := by simp [splitAlgEquiv]

private theorem splitAlgEquiv_X_inl {ι₁ ι₂ : Type*} (i : ι₁) :
    splitAlgEquiv (K := K) ι₁ ι₂ (X (Sum.inl i)) = C (X i) := by simp [splitAlgEquiv]

private theorem splitAlgEquiv_X_inr {ι₁ ι₂ : Type*} (j : ι₂) :
    splitAlgEquiv (K := K) ι₁ ι₂ (X (Sum.inr j)) = X j := by simp [splitAlgEquiv]

private theorem splitAlgEquiv_rename_inl {ι₁ ι₂ : Type*} (q : MvPolynomial ι₁ K) :
    splitAlgEquiv (K := K) ι₁ ι₂ (rename Sum.inl q) = C q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp [splitAlgEquiv_C]
  | add q₁ q₂ h₁ h₂ => simp [h₁, h₂]
  | mul_X q i hq => simp [hq, splitAlgEquiv_X_inl]

private theorem splitAlgEquiv_rename_mul_prod {ι₁ ι₂ : Type*}
    (q : MvPolynomial ι₁ K) (α' : ι₂ →₀ ℕ) :
    splitAlgEquiv (K := K) ι₁ ι₂
      (rename Sum.inl q *
        (α'.prod fun j k ↦ (X (Sum.inr j) : MvPolynomial (ι₁ ⊕ ι₂) K) ^ k)) =
      monomial α' q := by
  rw [map_mul, splitAlgEquiv_rename_inl, Finsupp.prod, map_prod]
  simp only [map_pow, splitAlgEquiv_X_inr]
  have hα' : (∏ x ∈ α'.support, (X x : MvPolynomial ι₂ (MvPolynomial ι₁ K)) ^ α' x) =
      monomial α' 1 := by simp [monomial_eq]
  rw [hα', C_mul_monomial, mul_one]

private theorem monomial_sumElim_eq {ι₁ ι₂ : Type*} (u' : ι₁ →₀ ℕ) (α' : ι₂ →₀ ℕ) (a : K) :
    monomial (Finsupp.sumElim u' α') a =
      rename Sum.inl (monomial u' a) *
        (α'.prod fun j k ↦ (X (Sum.inr j) : MvPolynomial (ι₁ ⊕ ι₂) K) ^ k) := by
  classical
  rw [monomial_eq, monomial_eq, map_mul, rename_C, mul_assoc]; congr 1
  have hsupp : (u'.sumElim α').support =
      u'.support.map ⟨Sum.inl, Sum.inl_injective⟩ ∪
        α'.support.map ⟨Sum.inr, Sum.inr_injective⟩ := by ext x; cases x <;> simp
  rw [Finsupp.prod, hsupp, Finset.prod_union (by simp [Finset.disjoint_left]),
    Finset.prod_map, Finset.prod_map, Finsupp.prod, Finsupp.prod, map_prod]; simp

private theorem coeff_coeff_splitAlgEquiv {ι₁ ι₂ : Type*}
    (p : MvPolynomial (ι₁ ⊕ ι₂) K) (u : ι₁ →₀ ℕ) (α : ι₂ →₀ ℕ) :
    ((splitAlgEquiv (K := K) ι₁ ι₂ p).coeff α).coeff u = p.coeff (Finsupp.sumElim u α) := by
  classical
  induction p using MvPolynomial.induction_on' with
  | add p₁ p₂ hp₁ hp₂ => simp [hp₁, hp₂]
  | monomial s a =>
    obtain ⟨u', α', rfl⟩ : ∃ u' α', Finsupp.sumElim u' α' = s :=
      ⟨s.comapDomain Sum.inl Sum.inl_injective.injOn,
        s.comapDomain Sum.inr Sum.inr_injective.injOn, by ext x; cases x <;> simp⟩
    have hmon : splitAlgEquiv (K := K) ι₁ ι₂ (monomial (Finsupp.sumElim u' α') a) =
        monomial α' (monomial u' a) := by rw [monomial_sumElim_eq, splitAlgEquiv_rename_mul_prod]
    have hinj : Finsupp.sumElim u' α' = Finsupp.sumElim u α ↔ u' = u ∧ α' = α :=
      ⟨fun h ↦ ⟨Finsupp.ext fun i ↦ by simpa using DFunLike.congr_fun h (Sum.inl i),
        Finsupp.ext fun j ↦ by simpa using DFunLike.congr_fun h (Sum.inr j)⟩,
        fun ⟨h1, h2⟩ ↦ by rw [h1, h2]⟩
    rw [hmon, coeff_monomial]; split_ifs with h1
    · subst h1; simp [coeff_monomial, hinj]
    · simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, coeff_monomial]
      split_ifs with h2
      · exact absurd (hinj.mp h2).2 h1
      · rfl

private theorem mem_pow_span_X_inr_iff_orderAt {ι₁ ι₂ : Type*}
    (p : MvPolynomial (ι₁ ⊕ ι₂) K) (k : ℕ) :
    p ∈ Ideal.span (Set.range fun j : ι₂ ↦ (X (Sum.inr j) : MvPolynomial (ι₁ ⊕ ι₂) K)) ^ k ↔
      (k : ℕ∞) ≤ (splitAlgEquiv (K := K) ι₁ ι₂ p).orderAt 0 := by
  have hspan :
      (Ideal.span (Set.range fun j : ι₂ ↦ (X (Sum.inr j) : MvPolynomial (ι₁ ⊕ ι₂) K))).map
          (splitAlgEquiv (K := K) ι₁ ι₂).toRingHom =
        idealOfVars ι₂ (MvPolynomial ι₁ K) := by
    rw [Ideal.map_span, idealOfVars]; congr 1; ext q; simp [splitAlgEquiv_X_inr]
  have hmap :
      p ∈ Ideal.span (Set.range fun j : ι₂ ↦ (X (Sum.inr j) : MvPolynomial (ι₁ ⊕ ι₂) K)) ^ k ↔
        splitAlgEquiv (K := K) ι₁ ι₂ p ∈ idealOfVars ι₂ (MvPolynomial ι₁ K) ^ k := by
    rw [← hspan, ← Ideal.map_pow]
    exact (mem_map_ringEquiv_iff (splitAlgEquiv (K := K) ι₁ ι₂).toRingEquiv _ p).symm
  rw [hmap, mem_pow_idealOfVars_iff', le_orderAt_iff, taylor_zero]
  exact forall_congr' fun d ↦ by rw [Nat.cast_lt]

private theorem exists_adaptedLinearEquiv [Finite σ] (W : Submodule K (σ → K)) :
    ∃ (ι₁ ι₂ : Type) (_ : Fintype ι₁) (_ : Fintype ι₂) (e : ((ι₁ ⊕ ι₂) → K) ≃ₗ[K] (σ → K)),
      W.comap e.toLinearMap = fstSubspace K ι₁ ι₂ := by
  classical
  let _ := Fintype.ofFinite σ
  obtain ⟨W', hWW'⟩ := Submodule.exists_isCompl W
  let b₁ := Module.finBasis K W; let b₂ := Module.finBasis K W'
  let esum := LinearEquiv.sumArrowLequivProdArrow
    (Fin (Module.finrank K W)) (Fin (Module.finrank K W')) K K
  let eprod : ((Fin (Module.finrank K W) → K) × (Fin (Module.finrank K W') → K)) ≃ₗ[K]
      (σ → K) :=
    (b₁.equivFun.symm.prodCongr b₂.equivFun.symm).trans (Submodule.prodEquivOfIsCompl W W' hWW')
  refine ⟨Fin (Module.finrank K W), Fin (Module.finrank K W'), inferInstance, inferInstance,
    esum.trans eprod, ?_⟩
  ext c; rw [Submodule.mem_comap, mem_fstSubspace_iff]
  change (b₁.equivFun.symm (esum c).1 : σ → K) + (b₂.equivFun.symm (esum c).2 : σ → K) ∈ W ↔ _
  refine ⟨fun hmem j ↦ ?_, fun hj ↦ ?_⟩
  · have hbot : (b₂.equivFun.symm (esum c).2 : σ → K) ∈ W ⊓ W' :=
      ⟨by simpa using W.sub_mem hmem (b₁.equivFun.symm (esum c).1).2,
        (b₂.equivFun.symm (esum c).2).2⟩
    rw [hWW'.inf_eq_bot, Submodule.mem_bot] at hbot
    exact congrFun (b₂.equivFun.symm.map_eq_zero_iff.mp (Subtype.ext hbot)) j
  · have hz : (esum c).2 = 0 := by ext j; exact hj j
    rw [hz, map_zero, ZeroMemClass.coe_zero, add_zero]; exact (b₁.equivFun.symm (esum c).1).2

private theorem le_vanishingOrderSubspace_split_iff [Fintype σ] {ι₁ ι₂ : Type*}
    [Fintype ι₁] [Fintype ι₂] {W : Submodule K (σ → K)}
    (e : ((ι₁ ⊕ ι₂) → K) ≃ₗ[K] (σ → K)) (he : W.comap e.toLinearMap = fstSubspace K ι₁ ι₂)
    (f : MvPolynomial σ K) (k : ℕ) :
    (k : ℕ∞) ≤ vanishingOrderSubspace W f ↔
      (k : ℕ∞) ≤ (splitAlgEquiv (K := K) ι₁ ι₂ (pullbackAlgEquiv e f)).orderAt 0 := by
  rw [le_vanishingOrderSubspace_iff, ← mem_pow_subspaceVanishingIdeal_pullbackAlgEquiv_iff e,
    he, subspaceVanishingIdeal_fst, mem_pow_span_X_inr_iff_orderAt]

private theorem orderAt_le_pullbackAlgHom [Fintype τ]
    (L : (τ → K) →ₗ[K] (σ → K)) (x : τ → K) (p : MvPolynomial σ K) :
    p.orderAt (L x) ≤ (pullbackAlgHom L p).orderAt x := by
  have hcenter : (fun i ↦ eval x (linearFormOfDual ((LinearMap.proj i).comp L))) = L x := by
    ext i; simp
  have h := orderAt_le_orderAt_aeval (fun i ↦ linearFormOfDual ((LinearMap.proj i).comp L)) x p
  rwa [hcenter] at h

private theorem orderAt_pullbackAlgEquiv [Fintype σ] [Fintype τ]
    (e : (τ → K) ≃ₗ[K] (σ → K)) (c : τ → K) (f : MvPolynomial σ K) :
    (pullbackAlgEquiv e f).orderAt c = f.orderAt (e c) := by
  refine le_antisymm ?_ (orderAt_le_pullbackAlgHom e.toLinearMap c f)
  have h := orderAt_le_pullbackAlgHom e.symm.toLinearMap (e c) (pullbackAlgEquiv e f)
  have hsymm : pullbackAlgHom e.symm.toLinearMap (pullbackAlgEquiv e f) = f :=
    (pullbackAlgEquiv e).symm_apply_apply f
  simpa [hsymm] using h

private theorem sumElim_symm_inl_eq {ι₁ ι₂ : Type*} {W : Submodule K (σ → K)}
    {e : ((ι₁ ⊕ ι₂) → K) ≃ₗ[K] (σ → K)} (he : W.comap e.toLinearMap = fstSubspace K ι₁ ι₂)
    {w : σ → K} (hw : w ∈ W) :
    Sum.elim (fun i ↦ e.symm w (Sum.inl i)) 0 = e.symm w := by
  have hwin : e.symm w ∈ fstSubspace K ι₁ ι₂ := by rw [← he, Submodule.mem_comap]; simpa using hw
  ext x; cases x with
  | inl i => simp
  | inr j => exact (mem_fstSubspace_iff.mp hwin j).symm

end SplitHelpers

section HyperplaneMultiplicity

variable {K σ : Type*} [Field K]

/-! ### Zariski-open density and generic-point characterization over infinite fields -/

private theorem subsingleton_add_smul_mem {V : Type*} [AddCommGroup V] [Module K V]
    (B : Submodule K V) (v : V) {u : V} (hu : u ∉ B) :
    ({t : K | v + t • u ∈ B} : Set K).Subsingleton := by
  intro t₁ ht₁ t₂ ht₂; by_contra hne
  have hsub : (t₁ - t₂) • u ∈ B := by
    simpa [add_sub_add_left_eq_sub, sub_smul] using B.sub_mem ht₁ ht₂
  exact hu (by simpa [inv_smul_smul₀ (sub_ne_zero.mpr hne)] using B.smul_mem (t₁ - t₂)⁻¹ hsub)

private theorem exists_mem_compl_proper_subspaces_aux [Infinite K] {V : Type*}
    [AddCommGroup V] [Module K V] {W : Submodule K V} (hW : W ≠ ⊥)
    (bad : Finset (Submodule K V)) (hbad : ∀ B ∈ bad, B ⊓ W < W) :
    ∃ v ∈ W, ∀ B ∈ bad, v ∉ B := by
  classical
  induction bad using Finset.induction_on with
  | empty =>
    obtain ⟨v, hvW, -⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW; exact ⟨v, hvW, by simp⟩
  | insert B₀ s _ ih =>
    obtain ⟨u, huW, hus⟩ := ih fun B hB ↦ hbad B (Finset.mem_insert_of_mem hB)
    by_cases huB₀ : u ∈ B₀
    · obtain ⟨w, hwW, hwB₀⟩ := IsConcreteLE.not_le_iff_exists.mp
        (fun hle ↦ (hbad B₀ (Finset.mem_insert_self B₀ s)).ne (inf_of_le_right hle))
      have hfin₀ : ({t : K | u + t • w ∈ B₀} : Set K).Finite :=
        (subsingleton_add_smul_mem B₀ u hwB₀).finite
      have hfin_s : (⋃ B ∈ s, ({t : K | u + t • w ∈ B} : Set K)).Finite :=
        s.finite_toSet.biUnion fun B hB ↦ by
          by_cases hwB : w ∈ B
          · exact Set.finite_empty.subset fun t ht ↦
              absurd (by simpa using B.sub_mem ht (B.smul_mem t hwB)) (hus B hB)
          · exact (subsingleton_add_smul_mem B u hwB).finite
      obtain ⟨t, -, ht⟩ := (Set.infinite_univ.sdiff (hfin₀.union hfin_s)).nonempty
      refine ⟨u + t • w, W.add_mem huW (W.smul_mem t hwW), fun B hB htB ↦ ht ?_⟩
      exact (Finset.mem_insert.mp hB).elim (· ▸ Set.mem_union_left _ htB)
        fun hBs ↦ Set.mem_union_right _ (Set.mem_biUnion hBs htB)
    · exact ⟨u, huW, fun B hB ↦ (Finset.mem_insert.mp hB).elim (· ▸ huB₀) (hus B)⟩

private theorem projectivization_mk_rep_eq_smul {V : Type*} [AddCommGroup V] [Module K V]
    {v : V} (hv0 : v ≠ 0) :
    ∃ c : K, c ≠ 0 ∧ c • v = (Projectivization.mk K v hv0).rep := by
  have hmem : (Projectivization.mk K v hv0).rep ∈ (Projectivization.mk K v hv0).submodule := by
    rw [Projectivization.submodule_eq]; exact Submodule.mem_span_singleton_self _
  rw [Projectivization.submodule_mk, Submodule.mem_span_singleton] at hmem
  obtain ⟨c, hc⟩ := hmem
  exact ⟨c, fun hz ↦ (Projectivization.mk K v hv0).rep_ne_zero (by rw [← hc, hz, zero_smul]), hc⟩

/-- Over an infinite field `K`, given a nonzero subspace `W` and finitely many subspaces `B ∈ bad`
such that `B ⊓ W < W` for each `B ∈ bad`, there exists a projective point `p` with `p.rep ∈ W`
avoiding every `B ∈ bad`. -/
theorem exists_mem_compl_proper_subspaces [Infinite K] {V : Type*} [AddCommGroup V] [Module K V]
    {W : Submodule K V} (hW : W ≠ ⊥) (bad : Finset (Submodule K V))
    (hbad : ∀ B ∈ bad, B ⊓ W < W) :
    ∃ p : ℙ K V, p.rep ∈ W ∧ ∀ B ∈ bad, p.rep ∉ B := by
  classical
  have hbad' : ∀ B ∈ insert (⊥ : Submodule K V) bad, B ⊓ W < W := fun B hB ↦
    (Finset.mem_insert.mp hB).elim (fun h ↦ by simpa [h, bot_lt_iff_ne_bot] using hW) (hbad B)
  obtain ⟨v, hvW, hvbad⟩ := exists_mem_compl_proper_subspaces_aux hW _ hbad'
  have hv0 : v ≠ 0 := by
    simpa [Submodule.mem_bot] using hvbad ⊥ (Finset.mem_insert_self ⊥ bad)
  obtain ⟨c, hc0, hc⟩ := projectivization_mk_rep_eq_smul (K := K) hv0
  refine ⟨Projectivization.mk K v hv0, hc ▸ W.smul_mem c hvW, fun B hB hmem ↦ ?_⟩
  exact hvbad B (Finset.mem_insert_of_mem hB) (by
    have hsm := B.smul_mem c⁻¹ hmem
    rwa [← hc, inv_smul_smul₀ hc0] at hsm)

private theorem degree_sumElim {ι₁ ι₂ : Type*} (u : ι₁ →₀ ℕ) (α : ι₂ →₀ ℕ) :
    (Finsupp.sumElim u α).degree = u.degree + α.degree := by
  classical
  have hsupp : (Finsupp.sumElim u α).support =
      u.support.map ⟨Sum.inl, Sum.inl_injective⟩ ∪
        α.support.map ⟨Sum.inr, Sum.inr_injective⟩ := by
    ext x; cases x <;> simp
  change (Finsupp.sumElim u α).sum (fun _ n ↦ n) = u.sum (fun _ n ↦ n) + α.sum (fun _ n ↦ n)
  rw [Finsupp.sum, hsupp, Finset.sum_union (by simp [Finset.disjoint_left]),
    Finset.sum_map, Finset.sum_map]
  simp [Finsupp.sum]

private theorem isHomogeneous_coeff_splitAlgEquiv {ι₁ ι₂ : Type*}
    {p : MvPolynomial (ι₁ ⊕ ι₂) K} {d : ℕ} (hp : p.IsHomogeneous d) (α : ι₂ →₀ ℕ) :
    ((splitAlgEquiv (K := K) ι₁ ι₂ p).coeff α).IsHomogeneous (d - α.degree) := by
  intro u hu
  have hcoeff : p.coeff (Finsupp.sumElim u α) ≠ 0 := by rwa [← coeff_coeff_splitAlgEquiv]
  have hpdeg : (Finsupp.sumElim u α).degree = d := by
    rw [Finsupp.degree_eq_weight_one]; exact hp hcoeff
  have hsum := degree_sumElim u α
  change (Finsupp.weight fun _ ↦ 1) u = d - α.degree
  rw [← Finsupp.degree_eq_weight_one]; omega

private theorem coeff_splitAlgEquiv_eq_zero_of_lt_degree {ι₁ ι₂ : Type*}
    {p : MvPolynomial (ι₁ ⊕ ι₂) K} {d : ℕ} (hp : p.IsHomogeneous d) {α : ι₂ →₀ ℕ}
    (hdeg : d < α.degree) :
    (splitAlgEquiv (K := K) ι₁ ι₂ p).coeff α = 0 := by
  ext u
  rw [coeff_coeff_splitAlgEquiv, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  by_contra hne
  have hpdeg : (Finsupp.sumElim u α).degree = d := by
    rw [Finsupp.degree_eq_weight_one]; exact hp hne
  have hsum := degree_sumElim u α
  omega

private theorem coeff_splitAlgEquiv_taylor_zero_mem {ι₁ ι₂ : Type*}
    (p : MvPolynomial (ι₁ ⊕ ι₂) K) (c₁ : ι₁ → K) (α : ι₂ →₀ ℕ) :
    ((taylor (Sum.elim c₁ 0) p).coeff (Finsupp.sumElim 0 α)) =
      eval c₁ ((splitAlgEquiv (K := K) ι₁ ι₂ p).coeff α) := by
  classical
  induction p using MvPolynomial.induction_on' with
  | add p₁ p₂ hp₁ hp₂ => simp [hp₁, hp₂]
  | monomial s a =>
    obtain ⟨u', α', rfl⟩ : ∃ u' α', Finsupp.sumElim u' α' = s :=
      ⟨s.comapDomain Sum.inl Sum.inl_injective.injOn,
        s.comapDomain Sum.inr Sum.inr_injective.injOn, by ext x; cases x <;> simp⟩
    have hmon : splitAlgEquiv (K := K) ι₁ ι₂ (monomial (Finsupp.sumElim u' α') a) =
        monomial α' (monomial u' a) := by rw [monomial_sumElim_eq, splitAlgEquiv_rename_mul_prod]
    have htay : taylor (Sum.elim c₁ 0) (monomial (Finsupp.sumElim u' α') a) =
        rename Sum.inl (taylor c₁ (monomial u' a)) *
          (α'.prod fun j k ↦ (X (Sum.inr j) : MvPolynomial (ι₁ ⊕ ι₂) K) ^ k) := by
      rw [monomial_sumElim_eq, map_mul, taylor_rename]
      have hcomp : Sum.elim c₁ (0 : ι₂ → K) ∘ Sum.inl = c₁ := by ext i; simp
      rw [hcomp, Finsupp.prod, map_prod]
      congr 1; exact Finset.prod_congr rfl fun j _ ↦ by simp [taylor_X]
    rw [htay, hmon, ← coeff_coeff_splitAlgEquiv, splitAlgEquiv_rename_mul_prod,
      coeff_monomial, coeff_monomial]
    split_ifs with hα
    · subst hα; have hcc := constantCoeff_taylor c₁ (monomial u' a); rwa [constantCoeff_eq] at hcc
    · simp

private theorem nonzero_linearForm_on_hyperplane {ι₁ : Type*} [Finite ι₁]
    (B : Submodule K (ι₁ → K)) (hB : B < ⊤) :
    ∃ L : MvPolynomial ι₁ K, L ≠ 0 ∧ ∀ x ∈ B, eval x L = 0 := by
  classical
  let _ := Fintype.ofFinite ι₁
  obtain ⟨φ, hφmem, hφ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (fun hbot ↦ hB.ne (Submodule.dualAnnihilator_eq_bot_iff.mp hbot))
  refine ⟨linearFormOfDual φ, linearFormOfDual_eq_zero_iff.not.mpr hφ0, fun x hx ↦ ?_⟩
  rw [eval_linearFormOfDual]; exact (Submodule.mem_dualAnnihilator φ).mp hφmem x hx

private theorem eval_eq_zero_of_eval_compl_subspaces {ι₁ : Type*} [Finite ι₁] [Infinite K]
    (bad : Finset (Submodule K (ι₁ → K))) (hbad : ∀ B ∈ bad, B < ⊤)
    (g : MvPolynomial ι₁ K) (hg : ∀ x : ι₁ → K, (∀ B ∈ bad, x ∉ B) → eval x g = 0) :
    g = 0 := by
  classical
  have hex : ∀ B : Submodule K (ι₁ → K),
      ∃ L : MvPolynomial ι₁ K, (B < ⊤ → L ≠ 0 ∧ ∀ x ∈ B, eval x L = 0) := fun B ↦
    if hB : B < ⊤ then let ⟨L, hL0, hLB⟩ := nonzero_linearForm_on_hyperplane B hB
      ⟨L, fun _ ↦ ⟨hL0, hLB⟩⟩ else ⟨1, fun h ↦ absurd h hB⟩
  choose L hL using hex
  let P : MvPolynomial ι₁ K := ∏ B ∈ bad, L B
  have hP0 : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun B hB ↦ (hL B (hbad B hB)).1
  have hPg : P * g = 0 := MvPolynomial.funext fun x ↦ by
    rw [map_zero, map_mul]
    by_cases hx : ∀ B ∈ bad, x ∉ B
    · rw [hg x hx, mul_zero]
    · push Not at hx; obtain ⟨B, hB, hxB⟩ := hx
      have hxP : eval x P = 0 := by
        rw [map_prod]; exact Finset.prod_eq_zero hB ((hL B (hbad B hB)).2 x hxB)
      rw [hxP, zero_mul]
  exact (mul_eq_zero.mp hPg).resolve_left hP0

variable (K) in
private noncomputable def sumElimZeroMap (ι₁ ι₂ : Type*) :
    (ι₁ → K) →ₗ[K] ((ι₁ ⊕ ι₂) → K) where
  toFun c₁ := Sum.elim c₁ 0
  map_add' _ _ := by ext x; cases x <;> simp
  map_smul' _ _ := by ext x; cases x <;> simp

/-- Over an infinite field, a homogeneous polynomial `f` vanishes to order at least `k` along
a nonzero subspace `W` whenever `projOrderAt p f ≥ k` at every point `p` with `p.rep ∈ W` outside
finitely many proper subspaces `bad` of `W`. -/
theorem le_vanishingOrderSubspace_of_compl_proper_subspaces [Fintype σ] [Infinite K]
    {f : MvPolynomial σ K} {d : ℕ} (hf : f.IsHomogeneous d) {W : Submodule K (σ → K)}
    (hW : W ≠ ⊥) (bad : Finset (Submodule K (σ → K))) (hbad : ∀ B ∈ bad, B ⊓ W < W) {k : ℕ}
    (h : ∀ p : ℙ K (σ → K),
      p.rep ∈ W → (∀ B ∈ bad, p.rep ∉ B) → (k : ℕ∞) ≤ projOrderAt p f) :
    (k : ℕ∞) ≤ vanishingOrderSubspace W f := by
  classical
  -- Step 1: Adapt coordinates to `W` and pull back `bad ∪ {0}` to proper subspaces of `ι₁ → K`.
  obtain ⟨ι₁, ι₂, _, _, e, he⟩ := exists_adaptedLinearEquiv W
  rw [le_vanishingOrderSubspace_split_iff e he, le_orderAt_iff, taylor_zero]
  let restrictInl := sumElimZeroMap K ι₁ ι₂
  let bad' : Finset (Submodule K (ι₁ → K)) :=
    insert ⊥ (bad.image fun B ↦ (B.comap e.toLinearMap).comap restrictInl)
  have hbad' : ∀ B' ∈ bad', B' < ⊤ := by
    rintro B' hB'; rcases Finset.mem_insert.mp hB' with rfl | hBimg
    · obtain ⟨w, hwW, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW
      let c₀ : ι₁ → K := fun i ↦ e.symm w (Sum.inl i)
      have hc₀ : c₀ ≠ 0 := fun h0 ↦ hw0 (e.symm.injective (by
        change (fun i ↦ e.symm w (Sum.inl i)) = 0 at h0
        rw [← sumElim_symm_inl_eq he hwW, h0]; ext x; cases x <;> simp))
      exact lt_top_iff_ne_top.mpr fun htop ↦ hc₀ (by
        have hmem : c₀ ∈ (⊤ : Submodule K (ι₁ → K)) := trivial
        rwa [← htop, Submodule.mem_bot] at hmem)
    · obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hBimg
      obtain ⟨w, hwW, hwB⟩ := IsConcreteLE.not_le_iff_exists.mp
        (fun hle ↦ (hbad B hB).ne (inf_of_le_right hle))
      let c₁ : ι₁ → K := fun i ↦ e.symm w (Sum.inl i)
      have hsum := sumElim_symm_inl_eq he hwW
      have hc₁_not : c₁ ∉ (B.comap e.toLinearMap).comap restrictInl := fun hmem ↦
        hwB (by change e (Sum.elim c₁ 0) ∈ B at hmem; rwa [hsum, e.apply_symm_apply] at hmem)
      exact lt_top_iff_ne_top.mpr fun htop ↦ hc₁_not (by rw [htop]; trivial)
  -- Step 2: Each split `α`-coefficient (`|α| < k`) vanishes off `bad'`, hence identically.
  intro α hα
  refine eval_eq_zero_of_eval_compl_subspaces bad' hbad' _ fun c₁ hc₁ ↦ ?_
  have hc₁_ne : c₁ ≠ 0 := fun hz ↦ hc₁ ⊥ (Finset.mem_insert_self ⊥ _) (by simp [hz])
  have he_ne : e (Sum.elim c₁ 0) ≠ 0 := fun hz ↦ hc₁_ne (by
    have h0 : Sum.elim c₁ (0 : ι₂ → K) = 0 := e.injective (by simpa using hz)
    ext i; exact congrFun h0 (Sum.inl i))
  let p := Projectivization.mk K (e (Sum.elim c₁ 0)) he_ne
  obtain ⟨u, hu0, hu⟩ := projectivization_mk_rep_eq_smul (K := K) he_ne
  have hpW : p.rep ∈ W := by
    have hw : e (Sum.elim c₁ 0) ∈ W := by
      change Sum.elim c₁ 0 ∈ W.comap e.toLinearMap; rw [he, mem_fstSubspace_iff]; simp
    exact hu ▸ W.smul_mem u hw
  have hpbad : ∀ B ∈ bad, p.rep ∉ B := fun B hB hpB ↦
    hc₁ _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨B, hB, rfl⟩)) (by
      change e (Sum.elim c₁ 0) ∈ B
      have hmem := B.smul_mem u⁻¹ hpB; rwa [← hu, inv_smul_smul₀ hu0] at hmem)
  have hord : (k : ℕ∞) ≤ f.orderAt (e (Sum.elim c₁ 0)) := by
    have hpord := h p hpW hpbad; rwa [projOrderAt_mk_eq_orderAt hf he_ne] at hpord
  rw [← orderAt_pullbackAlgEquiv e (Sum.elim c₁ 0) f, le_orderAt_iff] at hord
  have hcoef := hord (Finsupp.sumElim 0 α) (by
    simpa [degree_sumElim, Finsupp.degree_apply] using hα)
  rwa [coeff_splitAlgEquiv_taylor_zero_mem] at hcoef

/-- Over an infinite field, a homogeneous polynomial `f` vanishes to order at least `k` along
a nonzero subspace `W` if and only if `projOrderAt p f ≥ k` for every `p` with `p.rep ∈ W`. -/
theorem le_vanishingOrderSubspace_iff_forall_projOrderAt [Fintype σ] [Infinite K]
    {f : MvPolynomial σ K} {d : ℕ} (hf : f.IsHomogeneous d) {W : Submodule K (σ → K)}
    (hW : W ≠ ⊥) {k : ℕ} :
    (k : ℕ∞) ≤ vanishingOrderSubspace W f ↔
      ∀ p : ℙ K (σ → K), p.rep ∈ W → (k : ℕ∞) ≤ projOrderAt p f :=
  ⟨fun h _ hpW ↦ h.trans (vanishingOrderSubspace_le_projOrderAt hpW f),
    fun h ↦ le_vanishingOrderSubspace_of_compl_proper_subspaces hf hW ∅ (by simp)
      (fun p hpW _ ↦ h p hpW)⟩

/-- Over an infinite field, a homogeneous polynomial `f` vanishes to order at least `k` along
a nonzero subspace `W` if and only if `projOrderAt p f ≥ k` for every projective point
`p ∈ W.projectivization`. -/
theorem le_vanishingOrderSubspace_iff_forall_mem_projectivization [Fintype σ] [Infinite K]
    {f : MvPolynomial σ K} {d : ℕ} (hf : f.IsHomogeneous d) {W : Submodule K (σ → K)}
    (hW : W ≠ ⊥) {k : ℕ} :
    (k : ℕ∞) ≤ vanishingOrderSubspace W f ↔
      ∀ p ∈ W.projectivization, (k : ℕ∞) ≤ projOrderAt p f := by
  rw [le_vanishingOrderSubspace_iff_forall_projOrderAt hf hW]
  refine ⟨fun h p hp ↦ h p ?_, fun h p hp ↦ h p ?_⟩
  · rw [Submodule.mem_projectivization_iff_submodule_le, p.submodule_eq,
      Submodule.span_singleton_le_iff_mem] at hp; exact hp
  · rw [Submodule.mem_projectivization_iff_submodule_le, p.submodule_eq,
      Submodule.span_singleton_le_iff_mem]; exact hp

/-! ### Hyperplane multiplicity interpolation bounds -/

private theorem not_associated_linearFormOfDual_of_ne [Fintype σ]
    {H₁ H₂ : ℙ K (Module.Dual K (σ → K))} (hne : H₁ ≠ H₂) :
    ¬ Associated (linearFormOfDual H₁.rep) (linearFormOfDual H₂.rep) := by
  intro ⟨u, hu⟩
  have h1 : linearFormOfDual H₁.rep ≠ 0 := linearFormOfDual_eq_zero_iff.not.mpr H₁.rep_ne_zero
  have hu0 : (u : MvPolynomial σ K) ≠ 0 := u.ne_zero
  have hsum := congrArg totalDegree hu
  rw [totalDegree_mul_of_isDomain h1 hu0, totalDegree_linearFormOfDual H₁.rep_ne_zero,
    totalDegree_linearFormOfDual H₂.rep_ne_zero] at hsum
  have huc := totalDegree_eq_zero_iff_eq_C.mp (by omega : (u : MvPolynomial σ K).totalDegree = 0)
  have hc0 : (u : MvPolynomial σ K).coeff 0 ≠ 0 := fun hc ↦ hu0 (by rw [huc, hc, C_0])
  have hsmul : (u : MvPolynomial σ K).coeff 0 • H₁.rep = H₂.rep :=
    linearFormOfDual_injective (by rw [linearFormOfDual_smul, mul_comm, ← huc, hu])
  have hmk := (Projectivization.mk_eq_mk_iff K H₂.rep H₁.rep H₂.rep_ne_zero H₁.rep_ne_zero).mpr
    ⟨Units.mk0 _ hc0, hsmul⟩
  rw [H₁.mk_rep, H₂.mk_rep] at hmk; exact hne hmk.symm

private theorem isRelPrime_linearFormOfDual_pow [Fintype σ]
    {H₁ H₂ : ℙ K (Module.Dual K (σ → K))} (hne : H₁ ≠ H₂) (m₁ m₂ : ℕ) :
    IsRelPrime (linearFormOfDual H₁.rep ^ m₁) (linearFormOfDual H₂.rep ^ m₂) := by
  refine IsRelPrime.pow ?_
  have hirr1 := irreducible_linearFormOfDual H₁.rep_ne_zero
  have hirr2 := irreducible_linearFormOfDual H₂.rep_ne_zero
  exact hirr1.isRelPrime_iff_not_dvd.mpr fun hdvd ↦
    not_associated_linearFormOfDual_of_ne hne (hirr1.associated_of_dvd hirr2 hdvd)

/-- If a homogeneous polynomial `f` of degree `D` vanishes along a finite set `S` of distinct
hyperplanes to orders summing to more than `D`, then `f = 0`. -/
theorem eq_zero_of_lt_sum_hyperplane_vanishingOrder [Fintype σ]
    {f : MvPolynomial σ K} {D : ℕ} (hf : f.IsHomogeneous D)
    (S : Finset (ℙ K (Module.Dual K (σ → K)))) (m : ℙ K (Module.Dual K (σ → K)) → ℕ)
    (hm : ∀ H ∈ S, (m H : ℕ∞) ≤ vanishingOrderSubspace (hyperplane H) f)
    (hlt : D < ∑ H ∈ S, m H) : f = 0 := by
  by_contra hf0
  obtain ⟨q, hq⟩ : (∏ H ∈ S, linearFormOfDual H.rep ^ m H) ∣ f :=
    Finset.prod_dvd_of_isRelPrime (fun _ _ _ _ hne ↦ isRelPrime_linearFormOfDual_pow hne _ _)
      fun H hH ↦
        (pow_linearFormOfDual_dvd_iff_le_vanishingOrder_hyperplane H f (m H)).mpr (hm H hH)
  have hprod_ne : (∏ H ∈ S, linearFormOfDual H.rep ^ m H) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun H _ ↦
      pow_ne_zero _ (linearFormOfDual_eq_zero_iff.not.mpr H.rep_ne_zero)
  have hq0 : q ≠ 0 := by rintro rfl; rw [mul_zero] at hq; exact hf0 hq
  have hhom_prod : (∏ H ∈ S, linearFormOfDual H.rep ^ m H).IsHomogeneous (∑ H ∈ S, m H) :=
    IsHomogeneous.prod S (fun H ↦ linearFormOfDual H.rep ^ m H) m
      fun H _ ↦ by simpa using (isHomogeneous_linearFormOfDual H.rep).pow (m H)
  have hdeg := congrArg totalDegree hq
  rw [hf.totalDegree hf0, totalDegree_mul_of_isDomain hprod_ne hq0,
    hhom_prod.totalDegree hprod_ne] at hdeg; omega

/-- `ℕ∞`-sum form of `MvPolynomial.eq_zero_of_lt_sum_hyperplane_vanishingOrder`. -/
theorem eq_zero_of_sum_hyperplane_vanishingOrder_gt [Fintype σ]
    {f : MvPolynomial σ K} {D : ℕ} (hf : f.IsHomogeneous D)
    (S : Finset (ℙ K (Module.Dual K (σ → K))))
    (hlt : (D : ℕ∞) < ∑ H ∈ S, vanishingOrderSubspace (hyperplane H) f) : f = 0 := by
  by_contra hf0
  have hne_top : ∀ H ∈ S, vanishingOrderSubspace (hyperplane H) f ≠ ⊤ := fun H _ htop ↦
    hf0 (vanishingOrderSubspace_eq_top_iff.mp htop)
  let m : ℙ K (Module.Dual K (σ → K)) → ℕ :=
    fun H ↦ (vanishingOrderSubspace (hyperplane H) f).toNat
  have hm : ∀ H ∈ S, (m H : ℕ∞) ≤ vanishingOrderSubspace (hyperplane H) f := fun H hH ↦ by
    simp only [m, ENat.natCast_toNat (hne_top H hH), le_rfl]
  have hsum_eq :
      ((∑ H ∈ S, m H : ℕ) : ℕ∞) = ∑ H ∈ S, vanishingOrderSubspace (hyperplane H) f := by
    rw [Nat.cast_sum]
    exact Finset.sum_congr rfl fun H hH ↦ by simp [m, ENat.natCast_toNat (hne_top H hH)]
  rw [← hsum_eq, Nat.cast_lt] at hlt
  exact hf0 (eq_zero_of_lt_sum_hyperplane_vanishingOrder hf S m hm hlt)

private theorem exists_dual_hyperplane_of_codim_one {ι₁ : Type*}
    {K' : Submodule K (ι₁ → K)} (hcodim : Module.finrank K ((ι₁ → K) ⧸ K') = 1) :
    ∃ H' : ℙ K (Module.Dual K (ι₁ → K)), hyperplane H' = K' := by
  classical
  have hfin_quot : Module.Finite K ((ι₁ → K) ⧸ K') := Module.finite_of_finrank_pos (by omega)
  let e : Module.Dual K ((ι₁ → K) ⧸ K') ≃ₗ[K] K'.dualAnnihilator :=
    Submodule.dualQuotEquivDualAnnihilator K'
  have hfin_ann : Module.finrank K K'.dualAnnihilator = 1 := by
    rw [← e.finrank_eq, Subspace.dual_finrank_eq, hcodim]
  have hfin_mod : Module.Finite K K'.dualAnnihilator := Module.Finite.equiv e
  obtain ⟨φ, hφmem, hφ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (fun (hbot : K'.dualAnnihilator = ⊥) ↦ by rw [hbot, finrank_bot] at hfin_ann; omega)
  refine ⟨Projectivization.mk K φ hφ0, ?_⟩
  rw [hyperplane_mk hφ0]
  have hspan : K'.dualAnnihilator = K ∙ φ :=
    (Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem _ _).mpr hφmem)
      (by rw [finrank_span_singleton hφ0, hfin_ann])).symm
  have hco := Subspace.dualAnnihilator_dualCoannihilator_eq (W := K')
  rw [hspan] at hco; conv_rhs => rw [← hco]
  ext x
  simp only [LinearMap.mem_ker, Submodule.mem_dualCoannihilator,
    Submodule.mem_span_singleton]
  exact ⟨fun h _ ⟨c, hc⟩ ↦ by rw [← hc, LinearMap.smul_apply, h, smul_zero],
    fun h ↦ h φ ⟨1, one_smul K φ⟩⟩

private theorem codim_one_comap_fst_of_sub_codim_one {ι₁ ι₂ : Type*} {W H : Submodule K (σ → K)}
    (e : ((ι₁ ⊕ ι₂) → K) ≃ₗ[K] (σ → K)) (he : W.comap e.toLinearMap = fstSubspace K ι₁ ι₂)
    (hcodim : Module.finrank K (W ⧸ H.comap W.subtype) = 1) :
    Module.finrank K
      ((ι₁ → K) ⧸ (H.comap e.toLinearMap).comap (sumElimZeroMap K ι₁ ι₂)) = 1 := by
  let ι₀ : (ι₁ → K) →ₗ[K] W :=
    { toFun := fun c₁ ↦ ⟨e (Sum.elim c₁ 0), by
        change Sum.elim c₁ 0 ∈ W.comap e.toLinearMap; rw [he, mem_fstSubspace_iff]; simp⟩
      map_add' := fun a b ↦ Subtype.ext (by
        have h := (sumElimZeroMap K ι₁ ι₂).map_add a b
        exact (congrArg e h).trans (map_add e _ _))
      map_smul' := fun r a ↦ Subtype.ext (by
        have h := (sumElimZeroMap K ι₁ ι₂).map_smul r a
        exact (congrArg e h).trans (map_smul e _ _)) }
  have hbij : Function.Bijective ι₀ := by
    refine ⟨fun a b hab ↦ ?_, fun w ↦ ?_⟩
    · have hsum : Sum.elim a (0 : ι₂ → K) = Sum.elim b 0 := e.injective (congrArg Subtype.val hab)
      ext i; simpa using congrFun hsum (Sum.inl i)
    · refine ⟨fun i ↦ e.symm (w : σ → K) (Sum.inl i), Subtype.ext ?_⟩
      change e (Sum.elim _ 0) = w
      rw [sumElim_symm_inl_eq he w.2, e.apply_symm_apply]
  let eW : (ι₁ → K) ≃ₗ[K] W := LinearEquiv.ofBijective ι₀ hbij
  have hcomap : (H.comap e.toLinearMap).comap (sumElimZeroMap K ι₁ ι₂) =
      (H.comap W.subtype).comap eW.toLinearMap := by ext c₁; rfl
  rw [hcomap, (Submodule.Quotient.equiv _ _ eW
    (Submodule.map_comap_eq_of_surjective eW.surjective _)).finrank_eq, hcodim]

private theorem coeff_mul_X_eq_of_ne_zero {ι₁ ι₂ : Type*}
    {a : MvPolynomial ι₂ (MvPolynomial ι₁ K)} {j : ι₂} {α : ι₂ →₀ ℕ} :
    (α j = 0 → (X j * a).coeff α = 0) ∧
      (α j ≠ 0 → ∃ α' : ι₂ →₀ ℕ, Finsupp.single j 1 + α' = α ∧
        α.degree = α'.degree + 1 ∧ (X j * a).coeff α = a.coeff α') := by
  classical
  refine ⟨fun hj0 ↦ ?_, fun hjne ↦ ?_⟩
  · rw [coeff_mul]; refine Finset.sum_eq_zero fun x hx ↦ ?_
    rw [Finset.mem_antidiagonal] at hx; rw [coeff_X]; split_ifs with h1
    · have hadd : x.1 j + x.2 j = α j := congrFun (congrArg DFunLike.coe hx) j
      have hx1 : x.1 j = 1 := by simp [← h1]
      omega
    · rw [zero_mul]
  · let α' := α - Finsupp.single j 1
    have hadd : Finsupp.single j 1 + α' = α := by
      ext i; simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.coe_tsub, Pi.sub_apply,
        Finsupp.single_apply, α']
      split_ifs with hji
      · subst hji; exact Nat.add_sub_of_le (Nat.pos_of_ne_zero hjne)
      · omega
    refine ⟨α', hadd, ?_, by rw [← hadd, coeff_X_mul]⟩
    have h := congrArg Finsupp.degree hadd; rw [map_add, Finsupp.degree_single] at h; omega

private theorem coeff_mem_pow_of_mem_sup_pow {ι₁ ι₂ : Type*}
    (I₁ : Ideal (MvPolynomial ι₁ K)) {p : MvPolynomial ι₂ (MvPolynomial ι₁ K)} {c : ℕ}
    (hp : p ∈ (I₁.map (C : MvPolynomial ι₁ K →+* MvPolynomial ι₂ (MvPolynomial ι₁ K)) ⊔
      idealOfVars ι₂ (MvPolynomial ι₁ K)) ^ c) :
    ∀ α : ι₂ →₀ ℕ, p.coeff α ∈ I₁ ^ (c - α.degree) := by
  classical
  let IC : Ideal (MvPolynomial ι₂ (MvPolynomial ι₁ K)) :=
    I₁.map (C : MvPolynomial ι₁ K →+* MvPolynomial ι₂ (MvPolynomial ι₁ K))
  let J : Ideal (MvPolynomial ι₂ (MvPolynomial ι₁ K)) := idealOfVars ι₂ (MvPolynomial ι₁ K)
  let P (n : ℕ) (q : MvPolynomial ι₂ (MvPolynomial ι₁ K)) : Prop :=
    ∀ α : ι₂ →₀ ℕ, q.coeff α ∈ I₁ ^ (n - α.degree)
  have hP_add : ∀ n a b, P n a → P n b → P n (a + b) := fun n a b ha hb α ↦ by
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]; exact Ideal.add_mem _ (ha α) (hb α)
  have hP_mul_poly : ∀ n r a, P n a → P n (r * a) := fun n r a ha ↦ by
    induction r using MvPolynomial.induction_on with
    | C t => intro α; rw [coeff_C_mul]; exact Ideal.mul_mem_left _ _ (ha α)
    | add r₁ r₂ h₁ h₂ =>
      intro α; rw [add_mul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
      exact Ideal.add_mem _ (h₁ α) (h₂ α)
    | mul_X r j hr =>
      intro α; rw [mul_assoc, mul_comm (X j), ← mul_assoc, mul_comm (r * a) (X j)]
      by_cases hj : α j = 0
      · rw [(coeff_mul_X_eq_of_ne_zero (a := r * a) (j := j) (α := α)).1 hj]
        exact Ideal.zero_mem _
      · obtain ⟨α', -, hdeg, hcoeff⟩ :=
          (coeff_mul_X_eq_of_ne_zero (a := r * a) (j := j) (α := α)).2 hj
        rw [hcoeff]; exact Ideal.pow_le_pow_right (by omega) (hr α')
  have hP_mul_C : ∀ n a t, t ∈ I₁ → P n a → P (n + 1) (C t * a) := fun n a t ht ha α ↦ by
    rw [coeff_C_mul]
    refine Ideal.pow_le_pow_right (by omega : (n + 1) - α.degree ≤ 1 + (n - α.degree)) ?_
    rw [pow_add, pow_one]; exact Ideal.mul_mem_mul ht (ha α)
  have hP_mul_X : ∀ n a (j : ι₂), P n a → P (n + 1) (X j * a) := fun n a j ha α ↦ by
    by_cases hj : α j = 0
    · rw [(coeff_mul_X_eq_of_ne_zero (a := a) (j := j) (α := α)).1 hj]; exact Ideal.zero_mem _
    · obtain ⟨α', -, hdeg, hcoeff⟩ := (coeff_mul_X_eq_of_ne_zero (a := a) (j := j) (α := α)).2 hj
      rw [hcoeff, show (n + 1) - α.degree = n - α'.degree from by omega]; exact ha α'
  have hP_span (n : ℕ) (s r : MvPolynomial ι₂ (MvPolynomial ι₁ K))
      (S : Set (MvPolynomial ι₂ (MvPolynomial ι₁ K)))
      (hr : r ∈ Ideal.span S) (hS : ∀ g ∈ S, P (n + 1) (s * g)) : P (n + 1) (s * r) :=
    Submodule.span_induction (fun g hg ↦ hS g hg)
      (by simp only [mul_zero]; intro _; exact Ideal.zero_mem _)
      (fun _ _ _ _ ha hb ↦ by rw [mul_add]; exact hP_add (n + 1) _ _ ha hb)
      (fun c a _ ha ↦ by
        rw [mul_comm s (c • a), smul_mul_assoc, mul_comm a s, smul_eq_mul]
        exact hP_mul_poly (n + 1) c (s * a) ha) hr
  have hP : ∀ n q, q ∈ (IC ⊔ J) ^ n → P n q := by
    intro n; induction n with
    | zero => intro q _ α; simp
    | succ n ih =>
      intro q hq; rw [Submodule.pow_succ] at hq
      refine Submodule.mul_induction_on hq
        (fun s hs r hr ↦ ?_) (fun _ _ ha hb ↦ hP_add _ _ _ ha hb)
      have hs' : P n s := ih s hs
      rw [Submodule.mem_sup] at hr; obtain ⟨r₁, hr₁, r₂, hr₂, rfl⟩ := hr
      rw [mul_add]; refine hP_add (n + 1) _ _ ?_ ?_
      · exact hP_span n s r₁ _ hr₁ fun _ ⟨t, ht, htx⟩ ↦ by
          rw [← htx, mul_comm]; exact hP_mul_C n s t ht hs'
      · exact hP_span n s r₂ _ hr₂ fun _ ⟨j, hjx⟩ ↦ by
          rw [← hjx, mul_comm]; exact hP_mul_X n s j hs'
  exact hP c p hp

private theorem le_vanishingOrderSubspace_coeff_split [Fintype σ] {ι₁ ι₂ : Type*}
    [Fintype ι₁] [Fintype ι₂] {e : ((ι₁ ⊕ ι₂) → K) ≃ₗ[K] (σ → K)}
    {H : Submodule K (σ → K)} {f : MvPolynomial σ K} {c : ℕ}
    (hc : (c : ℕ∞) ≤ vanishingOrderSubspace H f) (α : ι₂ →₀ ℕ) :
    ((c - α.degree : ℕ) : ℕ∞) ≤
      vanishingOrderSubspace ((H.comap e.toLinearMap).comap (sumElimZeroMap K ι₁ ι₂))
        ((splitAlgEquiv (K := K) ι₁ ι₂ (pullbackAlgEquiv e f)).coeff α) := by
  classical
  let restrictInl := sumElimZeroMap K ι₁ ι₂
  let H₁ : Submodule K (ι₁ → K) := (H.comap e.toLinearMap).comap restrictInl
  have hmem_H : pullbackAlgEquiv e f ∈ subspaceVanishingIdeal (H.comap e.toLinearMap) ^ c :=
    (mem_pow_subspaceVanishingIdeal_pullbackAlgEquiv_iff e H f c).mpr
      (le_vanishingOrderSubspace_iff.mp hc)
  have hsub :
      (subspaceVanishingIdeal (H.comap e.toLinearMap)).map
          (splitAlgEquiv (K := K) ι₁ ι₂).toRingHom ≤
        (subspaceVanishingIdeal H₁).map C ⊔ idealOfVars ι₂ (MvPolynomial ι₁ K) := by
    rw [subspaceVanishingIdeal_def, Ideal.map_span, Ideal.span_le]
    rintro _ ⟨_, ⟨φ, hφ, rfl⟩, rfl⟩
    let φ₁ : Module.Dual K (ι₁ → K) := φ.comp restrictInl
    have hφ₁ : ∀ c₁ ∈ H₁, φ₁ c₁ = 0 := fun c₁ hc₁ ↦ hφ (restrictInl c₁) hc₁
    have hsplit_φ :
        splitAlgEquiv (K := K) ι₁ ι₂ (linearFormOfDual φ) =
          C (linearFormOfDual φ₁) +
            ∑ j : ι₂, C (C (φ (Pi.single (Sum.inr j) 1))) * X j := by
      rw [linearFormOfDual_def, Fintype.sum_sum_type, map_add, map_sum, map_sum]
      congr 1
      · rw [linearFormOfDual_def, map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_mul, splitAlgEquiv_C, splitAlgEquiv_X_inl, ← map_mul]; congr 2
        have hp : restrictInl (Pi.single i (1 : K)) = Pi.single (Sum.inl i : ι₁ ⊕ ι₂) 1 := by
          ext x; cases x with
          | inl i' => simp [restrictInl, sumElimZeroMap, Pi.single_apply]
          | inr j => simp [restrictInl, sumElimZeroMap]
        simp [φ₁, hp]
      · exact Finset.sum_congr rfl fun j _ ↦ by simp [splitAlgEquiv_C, splitAlgEquiv_X_inr]
    change splitAlgEquiv (K := K) ι₁ ι₂ (linearFormOfDual φ) ∈ _
    rw [hsplit_φ]
    refine Submodule.add_mem_sup
      (Ideal.mem_map_of_mem C (linearFormOfDual_mem_subspaceVanishingIdeal hφ₁))
      (Ideal.sum_mem _ fun j _ ↦
        Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_range_self j)))
  have hmem_split :
      splitAlgEquiv (K := K) ι₁ ι₂ (pullbackAlgEquiv e f) ∈
        ((subspaceVanishingIdeal H₁).map C ⊔ idealOfVars ι₂ (MvPolynomial ι₁ K)) ^ c := by
    have hm := Ideal.mem_map_of_mem (splitAlgEquiv (K := K) ι₁ ι₂).toRingHom hmem_H
    rw [Ideal.map_pow] at hm
    exact Ideal.pow_right_mono hsub c hm
  rw [le_vanishingOrderSubspace_iff]
  exact coeff_mem_pow_of_mem_sup_pow (subspaceVanishingIdeal H₁) hmem_split α

/-- General subspace hyperplane-multiplicity bound: if `f` is homogeneous of degree `D`, `W` is a
linear subspace, `S` is a finite set of codimension-`1` subspaces `H ≤ W` with
`vanishingOrderSubspace H f ≥ c H`, `1 ≤ m`, and `D - (m - 1) < ∑ H ∈ S, (c H - (m - 1))`,
then `(m : ℕ∞) ≤ vanishingOrderSubspace W f`. -/
theorem le_vanishingOrderSubspace_of_sum_hyperplane_sub_gt [Fintype σ]
    {f : MvPolynomial σ K} {D : ℕ} (hf : f.IsHomogeneous D) {W : Submodule K (σ → K)}
    (S : Finset (Submodule K (σ → K)))
    (hS : ∀ H ∈ S, H ≤ W ∧ Module.finrank K (W ⧸ H.comap W.subtype) = 1)
    (c : Submodule K (σ → K) → ℕ)
    (hc : ∀ H ∈ S, (c H : ℕ∞) ≤ vanishingOrderSubspace H f)
    {m : ℕ} (hm : 1 ≤ m) (hlt : D - (m - 1) < ∑ H ∈ S, (c H - (m - 1))) :
    (m : ℕ∞) ≤ vanishingOrderSubspace W f := by
  classical
  rcases eq_or_ne f 0 with rfl | hf0
  · simp
  -- Step 1: Extract a witness subspace `H₀ ∈ S` with `m - 1 < c H₀ ≤ D`.
  have hsum_pos : 0 < ∑ H ∈ S, (c H - (m - 1)) := lt_of_le_of_lt (Nat.zero_le _) hlt
  obtain ⟨H₀, hH₀S, hH₀pos⟩ := Finset.sum_pos_iff.mp hsum_pos
  have hcm0 : m - 1 < c H₀ := by omega
  have hcD0' : c H₀ ≤ D := by
    have h1 := hc H₀ hH₀S
    have h2 := vanishingOrderSubspace_le_totalDegree (W := H₀) hf0
    rw [hf.totalDegree hf0] at h2
    exact Nat.cast_le.mp (h1.trans h2)
  have hmD : m - 1 < D := lt_of_lt_of_le hcm0 hcD0'
  -- Step 2: Adapt coordinates to `W` and map codimension-1 subspaces `H ∈ S` to distinct
  -- hyperplanes `S'` in `ℙ((ι₁ → K)*)`.
  obtain ⟨ι₁, ι₂, _, _, e, he⟩ := exists_adaptedLinearEquiv W
  let projSub (H : Submodule K (σ → K)) : Submodule K (ι₁ → K) :=
    (H.comap e.toLinearMap).comap (sumElimZeroMap K ι₁ ι₂)
  have hproj_inj : Set.InjOn projSub S := by
    intro H₁ h₁ H₂ h₂ heq
    ext v
    have h_iff (H : Submodule K (σ → K)) (hHW : H ≤ W) :
        v ∈ H ↔ v ∈ W ∧ (fun i ↦ e.symm v (Sum.inl i)) ∈ projSub H := by
      refine ⟨fun hvH ↦ ⟨hHW hvH, ?_⟩, fun ⟨hvW, hmem⟩ ↦ ?_⟩
      · change e (Sum.elim (fun i ↦ e.symm v (Sum.inl i)) 0) ∈ H
        rwa [sumElim_symm_inl_eq he (hHW hvH), e.apply_symm_apply]
      · change e (Sum.elim (fun i ↦ e.symm v (Sum.inl i)) 0) ∈ H at hmem
        rwa [sumElim_symm_inl_eq he hvW, e.apply_symm_apply] at hmem
    rw [h_iff H₁ (hS H₁ h₁).1, h_iff H₂ (hS H₂ h₂).1, heq]
  have hex_H : ∀ H ∈ S, ∃ H' : ℙ K (Module.Dual K (ι₁ → K)), hyperplane H' = projSub H :=
    fun H hH ↦ exists_dual_hyperplane_of_codim_one
      (codim_one_comap_fst_of_sub_codim_one e he (hS H hH).2)
  choose fH hfH using fun x : {H // H ∈ S} ↦ hex_H x.1 x.2
  have hfH_inj : Function.Injective fH := fun x y hxy ↦
    Subtype.ext (hproj_inj x.2 y.2 (by rw [← hfH x, ← hfH y, hxy]))
  let S' : Finset (ℙ K (Module.Dual K (ι₁ → K))) := S.attach.image fH
  let m' : ℙ K (Module.Dual K (ι₁ → K)) → ℕ := fun H' ↦
    if h : ∃ x : {H // H ∈ S}, fH x = H' then c h.choose.1 else 0
  have hm'_eq (x : {H // H ∈ S}) : m' (fH x) = c x.1 := by
    have hex' : ∃ y : {H // H ∈ S}, fH y = fH x := ⟨x, rfl⟩
    change (if h : ∃ y : {H // H ∈ S}, fH y = fH x then c h.choose.1 else 0) = c x.1
    rw [dite_eq_left hex', hfH_inj hex'.choose_spec]
  have hS'_mem : ∀ H' ∈ S', ∃ H ∈ S, hyperplane H' = projSub H ∧ m' H' = c H := by
    intro H' hH'
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hH'
    exact ⟨x.1, x.2, hfH x, hm'_eq x⟩
  have hS'_sum : ∑ H' ∈ S', (m' H' - (m - 1)) = ∑ H ∈ S, (c H - (m - 1)) := by
    rw [Finset.sum_image fun x _ y _ h ↦ hfH_inj h]
    exact (Finset.sum_congr rfl fun x _ ↦ by rw [hm'_eq x]).trans
      (Finset.sum_attach S fun H ↦ c H - (m - 1))
  let H'₀ := fH ⟨H₀, hH₀S⟩
  have hH'₀ : H'₀ ∈ S' := Finset.mem_image.mpr ⟨⟨H₀, hH₀S⟩, Finset.mem_attach _ _, rfl⟩
  have hm'₀ : m - 1 < m' H'₀ := by rwa [hm'_eq ⟨H₀, hH₀S⟩]
  -- Step 3: Show each split `α`-coefficient of degree `|α| < m` vanishes by the hyperplane bound.
  rw [le_vanishingOrderSubspace_split_iff e he, le_orderAt_iff, taylor_zero]
  intro α hα
  have hα_lt : α.degree < m := Nat.cast_lt.mp hα
  by_cases hDr : D < α.degree
  · exact coeff_splitAlgEquiv_eq_zero_of_lt_degree
      (isHomogeneous_pullbackAlgHom e.toLinearMap hf) hDr
  have hhom_α :
      ((splitAlgEquiv (K := K) ι₁ ι₂ (pullbackAlgEquiv e f)).coeff α).IsHomogeneous
        (D - α.degree) :=
    isHomogeneous_coeff_splitAlgEquiv (isHomogeneous_pullbackAlgHom e.toLinearMap hf) α
  have hm_coeff : ∀ H' ∈ S',
      ((m' H' - α.degree : ℕ) : ℕ∞) ≤
        vanishingOrderSubspace (hyperplane H')
          ((splitAlgEquiv (K := K) ι₁ ι₂ (pullbackAlgEquiv e f)).coeff α) := by
    intro H' hH'
    obtain ⟨H, hH, hH'_eq, hm'_eq⟩ := hS'_mem H' hH'
    rw [hH'_eq, hm'_eq]; exact le_vanishingOrderSubspace_coeff_split (hc H hH) α
  have hlt_r : D - α.degree < ∑ H' ∈ S', (m' H' - α.degree) := by
    have hterm : ∀ H' ∈ S', m' H' - (m - 1) ≤ m' H' - α.degree := fun H' _ ↦ by omega
    have hsplit₁ := Finset.add_sum_erase S' (fun H' ↦ m' H' - (m - 1)) hH'₀
    have hsplit₂ := Finset.add_sum_erase S' (fun H' ↦ m' H' - α.degree) hH'₀
    have hsum_erase : ∑ x ∈ S'.erase H'₀, (m' x - (m - 1)) ≤
        ∑ x ∈ S'.erase H'₀, (m' x - α.degree) :=
      Finset.sum_le_sum fun x hx ↦ hterm x (Finset.erase_subset _ _ hx)
    rw [← hsplit₂]
    have hlt' : D - (m - 1) < ∑ H' ∈ S', (m' H' - (m - 1)) := hS'_sum ▸ hlt
    rw [← hsplit₁] at hlt'; omega
  exact eq_zero_of_lt_sum_hyperplane_vanishingOrder hhom_α S' (fun H' ↦ m' H' - α.degree)
    hm_coeff hlt_r

/-- Hyperplane specialization of `le_vanishingOrderSubspace_of_sum_hyperplane_sub_gt` along
`W = hyperplane L`. -/
theorem le_vanishingOrderSubspace_hyperplane_of_sum_sub_gt [Fintype σ]
    {f : MvPolynomial σ K} {D : ℕ} (hf : f.IsHomogeneous D)
    (L : ℙ K (Module.Dual K (σ → K))) (S : Finset (Submodule K (σ → K)))
    (hS : ∀ H ∈ S, H ≤ hyperplane L ∧
      Module.finrank K (hyperplane L ⧸ H.comap (hyperplane L).subtype) = 1)
    (c : Submodule K (σ → K) → ℕ)
    (hc : ∀ H ∈ S, (c H : ℕ∞) ≤ vanishingOrderSubspace H f)
    {m : ℕ} (hm : 1 ≤ m) (hlt : D - (m - 1) < ∑ H ∈ S, (c H - (m - 1))) :
    (m : ℕ∞) ≤ vanishingOrderSubspace (hyperplane L) f :=
  le_vanishingOrderSubspace_of_sum_hyperplane_sub_gt hf S hS c hc hm hlt

/-! ### Concrete rational witnesses -/

private theorem coeff_X0_mul_X1_sq_eq_zero {d : Fin 3 →₀ ℕ} (hd : d ≠ Finsupp.single 0 1 +
    Finsupp.single 1 2) :
    (X (0 : Fin 3) * X 1 ^ 2 : MvPolynomial (Fin 3) ℚ).coeff d = 0 := by
  rw [coeff_mul]; refine Finset.sum_eq_zero fun x hx ↦ ?_
  rw [Finset.mem_antidiagonal] at hx; rw [coeff_X, coeff_X_pow]
  split_ifs with h0 h1
  · exact absurd (by rw [← hx, h0, h1]) hd
  · rw [mul_zero]
  · rw [zero_mul]
  · rw [zero_mul]

/-- The nodal cubic `X₀ X₁² - X₂³ ∈ ℚ[X₀, X₁, X₂]` has projective vanishing orders `2` at
`[1:0:0]`, `1` at `[1:1:1]`, and `0` at `[1:1:0]`. -/
theorem projOrderAt_nodalCubic_rat :
    let f : MvPolynomial (Fin 3) ℚ := X 0 * X 1 ^ 2 - X 2 ^ 3
    projOrderAt (Projectivization.mk ℚ ![1, 0, 0] (by decide)) f = 2 ∧
      projOrderAt (Projectivization.mk ℚ ![1, 1, 1] (by decide)) f = 1 ∧
      projOrderAt (Projectivization.mk ℚ ![1, 1, 0] (by decide)) f = 0 := by
  intro f
  have hf : f.IsHomogeneous 3 := IsHomogeneous.sub
    (by simpa using (isHomogeneous_X ℚ (0 : Fin 3)).mul ((isHomogeneous_X ℚ (1 : Fin 3)).pow 2))
    (by simpa using (isHomogeneous_X ℚ (2 : Fin 3)).pow 3)
  rw [projOrderAt_mk_eq_orderAt hf, projOrderAt_mk_eq_orderAt hf, projOrderAt_mk_eq_orderAt hf]
  refine ⟨?_, ?_, ?_⟩
  · have htay : taylor ![1, 0, 0] f = (X 0 + 1) * X 1 ^ 2 - X 2 ^ 3 := by
      simp [f, map_sub, map_mul, map_pow, taylor_X]
    refine le_antisymm ?_ ?_
    · refine (orderAt_le (d := Finsupp.single 1 2) ?_).trans (by simp)
      have hc0 : (X (0 : Fin 3) * X 1 ^ 2 : MvPolynomial (Fin 3) ℚ).coeff
          (Finsupp.single 1 2) = 0 :=
        coeff_X0_mul_X1_sq_eq_zero fun h ↦ by
          have h0 := congrFun (congrArg DFunLike.coe h) 0; simp at h0
      have hc1 : ((X 0 + 1 : MvPolynomial (Fin 3) ℚ) * X 1 ^ 2).coeff
          (Finsupp.single 1 2) = 1 := by
        rw [add_mul, one_mul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hc0, zero_add,
          coeff_X_pow]
        exact ite_eq_left rfl
      have hc3 : (X (2 : Fin 3) ^ 3 : MvPolynomial (Fin 3) ℚ).coeff
          (Finsupp.single 1 2) = 0 := by
        rw [coeff_X_pow, ite_eq_right]
        intro heq; simpa using congrFun (congrArg DFunLike.coe heq) 1
      rw [htay, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, hc1, hc3, sub_zero]
      exact one_ne_zero
    · rw [le_orderAt_iff]
      intro d hd
      have hd2 : d.degree < 2 := Nat.cast_lt.mp hd
      have hc1 : (X (1 : Fin 3) ^ 2 : MvPolynomial (Fin 3) ℚ).coeff d = 0 := by
        rw [coeff_X_pow, ite_eq_right]; intro h; subst h; simp at hd2
      have hc2 : (X (0 : Fin 3) * X 1 ^ 2 : MvPolynomial (Fin 3) ℚ).coeff d = 0 :=
        coeff_X0_mul_X1_sq_eq_zero fun h ↦ by subst h; simp at hd2
      have hc3 : (X (2 : Fin 3) ^ 3 : MvPolynomial (Fin 3) ℚ).coeff d = 0 := by
        rw [coeff_X_pow, ite_eq_right]; intro h; subst h; simp at hd2
      rw [htay, add_mul, one_mul, AddMonoidAlgebra.coeff_sub, AddMonoidAlgebra.coeff_add,
        Finsupp.sub_apply, Finsupp.add_apply, hc1, hc2, hc3, add_zero, sub_zero]
  · refine orderAt_eq_one_of_eval_pderiv_ne_zero (i := 0) (by simp [f]) ?_
    simp only [f, map_sub, pderiv_mul, pderiv_X, Pi.single_eq_same, one_mul,
      show pderiv (0 : Fin 3) (X 1 ^ 2 : MvPolynomial (Fin 3) ℚ) = 0 from by simp [pderiv_X],
      mul_zero, add_zero, pderiv_pow, pderiv_X, ne_eq]
    norm_num
  · rw [orderAt_eq_zero_iff]; simp [f]

/-- Sharpness witness for `eq_zero_of_lt_sum_hyperplane_vanishingOrder`: the nonzero degree-`2`
polynomial `X₀ * X₁ ∈ ℚ[X₀, X₁, X₂]` vanishes to order `1` on each of the two distinct coordinate
hyperplanes `{X₀ = 0}` and `{X₁ = 0}`, achieving equality `1 + 1 = 2`. -/
theorem sum_hyperplane_vanishingOrder_sharpness_rat :
    ∃ (f : MvPolynomial (Fin 3) ℚ) (S : Finset (ℙ ℚ (Module.Dual ℚ (Fin 3 → ℚ)))),
      f.IsHomogeneous 2 ∧ f ≠ 0 ∧ S.card = 2 ∧
        ∑ H ∈ S, vanishingOrderSubspace (hyperplane H) f = (2 : ℕ∞) := by
  classical
  let φ₀ : Module.Dual ℚ (Fin 3 → ℚ) := LinearMap.proj 0
  let φ₁ : Module.Dual ℚ (Fin 3 → ℚ) := LinearMap.proj 1
  have hφ₀ : φ₀ ≠ 0 := fun h ↦ by simpa [φ₀] using LinearMap.congr_fun h ![1, 0, 0]
  have hφ₁ : φ₁ ≠ 0 := fun h ↦ by simpa [φ₁] using LinearMap.congr_fun h ![0, 1, 0]
  let H₀ := Projectivization.mk ℚ φ₀ hφ₀
  let H₁ := Projectivization.mk ℚ φ₁ hφ₁
  have hne : H₀ ≠ H₁ := fun h ↦ by
    rw [Projectivization.mk_eq_mk_iff] at h
    obtain ⟨a, ha⟩ := h
    simpa [φ₀, φ₁] using LinearMap.congr_fun ha ![1, 0, 0]
  let f : MvPolynomial (Fin 3) ℚ := X 0 * X 1
  have hf : f.IsHomogeneous 2 := by
    simpa [f] using (isHomogeneous_X ℚ (0 : Fin 3)).mul (isHomogeneous_X ℚ (1 : Fin 3))
  have hf0 : f ≠ 0 := mul_ne_zero (X_ne_zero 0) (X_ne_zero 1)
  have hord (i : Fin 3) (hi : i = 0 ∨ i = 1) (H : ℙ ℚ (Module.Dual ℚ (Fin 3 → ℚ)))
      (hH : hyperplane H = LinearMap.ker (LinearMap.proj i)) :
      vanishingOrderSubspace (hyperplane H) f = 1 := by
    rw [hH]
    refine le_antisymm ?_ ?_
    · by_contra! hgt
      have h2 :
          ((2 : ℕ) : ℕ∞) ≤ vanishingOrderSubspace (LinearMap.ker (LinearMap.proj i)) f :=
        Order.succ_le_of_lt hgt
      rw [← pow_linearFormOfDual_dvd_iff_le_vanishingOrder_ker, linearFormOfDual_proj] at h2
      obtain ⟨q, hq⟩ := h2
      have hcoef := congrArg
        (AddMonoidAlgebra.coeff · (Finsupp.single (0 : Fin 3) 1 + Finsupp.single 1 1)) hq
      have hL :
          AddMonoidAlgebra.coeff f (Finsupp.single (0 : Fin 3) 1 + Finsupp.single 1 1) = 1 := by
        rw [show f = X 0 * X 1 from rfl, coeff_X_mul, coeff_X]; simp
      have hR : AddMonoidAlgebra.coeff ((X i ^ 2 : MvPolynomial (Fin 3) ℚ) * q)
          (Finsupp.single (0 : Fin 3) 1 + Finsupp.single 1 1) = 0 := by
        rw [coeff_mul]
        refine Finset.sum_eq_zero fun x hx ↦ ?_
        rw [Finset.mem_antidiagonal] at hx; rw [coeff_X_pow]
        split_ifs with hxi
        · have hx1 := congrFun (congrArg DFunLike.coe hx) i
          have hxi1 := congrFun (congrArg DFunLike.coe hxi) i
          simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply] at hx1 hxi1
          rcases hi with rfl | rfl <;>
            simp only [Fin.reduceEq, ite_true, ite_false] at hx1 hxi1 <;> omega
        · rw [zero_mul]
      rw [hL, hR] at hcoef; exact one_ne_zero hcoef
    · change ((1 : ℕ) : ℕ∞) ≤ vanishingOrderSubspace (LinearMap.ker (LinearMap.proj i)) f
      rw [← pow_linearFormOfDual_dvd_iff_le_vanishingOrder_ker, pow_one, linearFormOfDual_proj]
      rcases hi with rfl | rfl <;> [exact ⟨X 1, rfl⟩; exact ⟨X 0, mul_comm _ _⟩]
  refine ⟨f, {H₀, H₁}, hf, hf0, Finset.card_pair hne, ?_⟩
  rw [Finset.sum_pair hne, hord 0 (Or.inl rfl) H₀ (hyperplane_mk hφ₀),
    hord 1 (Or.inr rfl) H₁ (hyperplane_mk hφ₁)]
  rfl

/-- Sharpness witness when `>` is weakened to `=` in
`le_vanishingOrderSubspace_of_sum_hyperplane_sub_gt`: for `f = X₀ * X₁ ∈ ℚ[X₀, X₁, X₂]` of
degree `D = 2`, along `W = {X₂ = 0}` and `S = {{X₀ = X₂ = 0}, {X₁ = X₂ = 0}}` with `m = 1`
and `c H = 1`, equality `D - 0 = 2 = 1 + 1` holds yet `vanishingOrderSubspace W f = 0 < 1`. -/
theorem sum_hyperplane_sub_sharpness_rat :
    ∃ (f : MvPolynomial (Fin 3) ℚ) (W : Submodule ℚ (Fin 3 → ℚ))
      (S : Finset (Submodule ℚ (Fin 3 → ℚ))),
      f.IsHomogeneous 2 ∧
        (∀ H ∈ S, H ≤ W ∧ Module.finrank ℚ (W ⧸ H.comap W.subtype) = 1) ∧
        (∀ H ∈ S, (1 : ℕ∞) ≤ vanishingOrderSubspace H f) ∧
        S.card = 2 ∧ vanishingOrderSubspace W f < (1 : ℕ∞) := by
  classical
  let f : MvPolynomial (Fin 3) ℚ := X 0 * X 1
  have hf : f.IsHomogeneous 2 := by
    simpa [f] using (isHomogeneous_X ℚ (0 : Fin 3)).mul (isHomogeneous_X ℚ (1 : Fin 3))
  let W : Submodule ℚ (Fin 3 → ℚ) := LinearMap.ker (LinearMap.proj 2)
  let H₀ : Submodule ℚ (Fin 3 → ℚ) := LinearMap.ker (LinearMap.proj 0) ⊓ W
  let H₁ : Submodule ℚ (Fin 3 → ℚ) := LinearMap.ker (LinearMap.proj 1) ⊓ W
  have hne : H₀ ≠ H₁ := fun heq ↦ by
    have hmem : (![0, 1, 0] : Fin 3 → ℚ) ∈ H₀ := by simp [H₀, W]
    rw [heq] at hmem; simp [H₁] at hmem
  have hcodim (i : Fin 3) (hi : i = 0 ∨ i = 1) :
      Module.finrank ℚ (W ⧸ (LinearMap.ker (LinearMap.proj i) ⊓ W).comap W.subtype) = 1 := by
    let ψ : Module.Dual ℚ W := (LinearMap.proj i).comp W.subtype
    have hker : (LinearMap.ker (LinearMap.proj i) ⊓ W).comap W.subtype = LinearMap.ker ψ := by
      ext x; simp [ψ]
    rw [hker]
    have hsurj : Function.Surjective ψ := fun a ↦
      ⟨⟨Pi.single i a, by rcases hi with rfl | rfl <;> simp [W]⟩, by simp [ψ]⟩
    rw [(ψ.quotKerEquivOfSurjective hsurj).finrank_eq, Module.finrank_self]
  have hvan (i : Fin 3) (hi : i = 0 ∨ i = 1) :
      (1 : ℕ∞) ≤ vanishingOrderSubspace (LinearMap.ker (LinearMap.proj i) ⊓ W) f := by
    refine le_trans ?_ (vanishingOrderSubspace_anti (inf_le_left :
      LinearMap.ker (LinearMap.proj i) ⊓ W ≤ LinearMap.ker (LinearMap.proj i)) f)
    change ((1 : ℕ) : ℕ∞) ≤ vanishingOrderSubspace (LinearMap.ker (LinearMap.proj i)) f
    rw [← pow_linearFormOfDual_dvd_iff_le_vanishingOrder_ker, pow_one, linearFormOfDual_proj]
    rcases hi with rfl | rfl <;> [exact ⟨X 1, rfl⟩; exact ⟨X 0, mul_comm _ _⟩]
  refine ⟨f, W, {H₀, H₁}, hf, ?_, ?_, Finset.card_pair hne, ?_⟩
  · intro H hH
    rcases Finset.mem_insert.mp hH with rfl | hH1
    · exact ⟨inf_le_right, hcodim 0 (Or.inl rfl)⟩
    · rw [Finset.mem_singleton] at hH1; subst hH1; exact ⟨inf_le_right, hcodim 1 (Or.inr rfl)⟩
  · intro H hH
    rcases Finset.mem_insert.mp hH with rfl | hH1
    · exact hvan 0 (Or.inl rfl)
    · rw [Finset.mem_singleton] at hH1; subst hH1; exact hvan 1 (Or.inr rfl)
  · by_contra! hle
    have h1 : ((1 : ℕ) : ℕ∞) ≤ vanishingOrderSubspace W f := hle
    rw [le_vanishingOrderSubspace_iff, pow_one] at h1
    have hev := eval_eq_zero_of_mem_subspaceVanishingIdeal h1 (v := ![1, 1, 0]) (by simp [W])
    simp [f] at hev

end HyperplaneMultiplicity

end MvPolynomial
