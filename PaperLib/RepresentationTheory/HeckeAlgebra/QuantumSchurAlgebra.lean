/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.HeckeAlgebra.ParabolicFixedHom
public import PaperLib.RepresentationTheory.HeckeAlgebra.TensorSpacePermutation

/-!
# Quantum Schur Algebras of Type-A Hecke Algebras and the Dipper–James Double-Coset Basis

This module defines the quantum Schur algebra `QuantumSchurAlgebra F q n r` as the endomorphism
algebra `Module.End (TypeAHeckeAlgebra F q r)ᵐᵒᵖ (⨁ lam, rightPermutationModule F q lam)`,
proves Dipper–James's explicit free `F`-basis `quantumSchurBasis` indexed by triples `(lam, mu, d)`
with `d : DoubleCosetRep lam mu` (`quantumSchurBasis_apply`), and establishes the weight-support
and tensor-rank vanishing theorems `schurDoubleCosetElem_conj_tensorSpace_apply_of_ne` and
`schurDoubleCosetElem_conj_tensorSpace_apply_of_mem_tensorRankSubspace`.
-/

public section

namespace HeckeAlgebra

open scoped DirectSum
open CoxeterSystem MulOpposite TauCeti TauCeti.TypeAHeckeAlgebra

section DoubleCosetBasis

/-- The quantum Schur algebra `S_q(n, r) = End_H(⨁_{lam ∈ Λ(n,r)} M^lam)`. -/
abbrev QuantumSchurAlgebra (F : Type*) [CommRing F] (q : Fˣ) (n r : ℕ) : Type _ :=
  Module.End (TypeAHeckeAlgebra F q r)ᵐᵒᵖ
    (⨁ lam : WeakComposition n r, rightPermutationModule F q lam)

/-- The canonical basis element `φ_{lam, mu}^d ∈ QuantumSchurAlgebra F q n r` projecting onto the
`mu`-summand, mapping `x_mu * h ↦ T_{S_lam d S_mu} * h`, and injecting into the `lam`-summand. -/
noncomputable def schurDoubleCosetElem (F : Type*) [CommRing F] (q : Fˣ) {n r : ℕ}
    (lam mu : WeakComposition n r) (d : DoubleCosetRep lam mu) : QuantumSchurAlgebra F q n r :=
  (DirectSum.lof (TypeAHeckeAlgebra F q r)ᵐᵒᵖ (WeakComposition n r)
    (fun nu ↦ rightPermutationModule F q nu) lam).comp
    (((rightModuleHomEquivFixedPoints F q lam mu).symm (doubleCosetFixedBasis F q lam mu d)).comp
      (DirectSum.component (TypeAHeckeAlgebra F q r)ᵐᵒᵖ (WeakComposition n r)
        (fun nu ↦ rightPermutationModule F q nu) mu))

theorem schurDoubleCosetElem_apply_of (F : Type*) [CommRing F] (q : Fˣ) {n r : ℕ}
    (lam mu : WeakComposition n r) (d : DoubleCosetRep lam mu) (nu : WeakComposition n r)
    (u : rightPermutationModule F q nu) :
    schurDoubleCosetElem F q lam mu d
      (DirectSum.of (fun nu ↦ rightPermutationModule F q nu) nu u) =
      if h : nu = mu then
        DirectSum.of (fun nu ↦ rightPermutationModule F q nu) lam
          ((rightModuleHomEquivFixedPoints F q lam mu).symm
            (doubleCosetFixedBasis F q lam mu d) (h ▸ u))
      else 0 := by
  classical
  rw [schurDoubleCosetElem]
  simp only [LinearMap.comp_apply, DirectSum.lof_eq_of]
  change DirectSum.of (fun nu ↦ rightPermutationModule F q nu) lam
      (((rightModuleHomEquivFixedPoints F q lam mu).symm (doubleCosetFixedBasis F q lam mu d))
        (DirectSum.component (TypeAHeckeAlgebra F q r)ᵐᵒᵖ (WeakComposition n r)
          (fun nu ↦ rightPermutationModule F q nu) mu
          (DirectSum.lof (TypeAHeckeAlgebra F q r)ᵐᵒᵖ (WeakComposition n r)
            (fun nu ↦ rightPermutationModule F q nu) nu u))) = _
  by_cases h : nu = mu
  · subst h
    rw [dite_eq_left rfl, DirectSum.component.lof_self]
  · rw [dite_eq_right h, DirectSum.component.of, dite_eq_right h, map_zero, map_zero]

theorem schurDoubleCosetElem_apply_of_ne (F : Type*) [CommRing F] (q : Fˣ) {n r : ℕ}
    {lam mu nu : WeakComposition n r} (d : DoubleCosetRep lam mu) (hne : nu ≠ mu)
    (u : rightPermutationModule F q nu) :
    schurDoubleCosetElem F q lam mu d
      (DirectSum.of (fun nu ↦ rightPermutationModule F q nu) nu u) = 0 := by
  rw [schurDoubleCosetElem_apply_of, dite_eq_right hne]

@[simp]
theorem schurDoubleCosetElem_apply_of_self (F : Type*) [CommRing F] (q : Fˣ) {n r : ℕ}
    (lam mu : WeakComposition n r) (d : DoubleCosetRep lam mu) :
    schurDoubleCosetElem F q lam mu d
      (DirectSum.of (fun nu ↦ rightPermutationModule F q nu) mu
        ⟨youngSymmetrizer q mu, Submodule.subset_span (Set.mem_singleton _)⟩) =
      DirectSum.of (fun nu ↦ rightPermutationModule F q nu) lam
        ⟨doubleCosetEigenSum q d, doubleCosetEigenSum_mem_rightPermutationModule q d⟩ := by
  rw [schurDoubleCosetElem_apply_of, dite_eq_left rfl]
  congr 1
  apply Subtype.ext
  have h := congrArg (fun t : rightParabolicFixedSubmodule F q lam mu ↦
      (t.1.1 : TypeAHeckeAlgebra F q r))
    ((rightModuleHomEquivFixedPoints F q lam mu).apply_symm_apply
      (doubleCosetFixedBasis F q lam mu d))
  rw [rightModuleHomEquivFixedPoints_apply, coe_doubleCosetFixedBasis] at h
  exact h

private noncomputable def quantumSchurEquivPiHom (F : Type*) [CommRing F] (q : Fˣ) (n r : ℕ) :
    QuantumSchurAlgebra F q n r ≃ₗ[F]
      ((p : WeakComposition n r × WeakComposition n r) →
        (rightPermutationModule F q p.2 →ₗ[(TypeAHeckeAlgebra F q r)ᵐᵒᵖ]
          rightPermutationModule F q p.1)) where
  toFun Φ p :=
    (DirectSum.component (TypeAHeckeAlgebra F q r)ᵐᵒᵖ (WeakComposition n r)
      (fun nu ↦ rightPermutationModule F q nu) p.1).comp
      (Φ.comp (DirectSum.lof (TypeAHeckeAlgebra F q r)ᵐᵒᵖ (WeakComposition n r)
        (fun nu ↦ rightPermutationModule F q nu) p.2))
  invFun f :=
    DirectSum.toModule (TypeAHeckeAlgebra F q r)ᵐᵒᵖ (WeakComposition n r)
      (⨁ nu : WeakComposition n r, rightPermutationModule F q nu) fun mu ↦
        ∑ lam : WeakComposition n r,
          (DirectSum.lof (TypeAHeckeAlgebra F q r)ᵐᵒᵖ (WeakComposition n r)
            (fun nu ↦ rightPermutationModule F q nu) lam).comp (f (lam, mu))
  left_inv Φ := by
    apply DirectSum.linearMap_ext (TypeAHeckeAlgebra F q r)ᵐᵒᵖ
    intro mu
    ext1 u
    apply DirectSum.ext_component (TypeAHeckeAlgebra F q r)ᵐᵒᵖ
      (M := fun nu ↦ ↥(rightPermutationModule F q nu))
    intro lam
    simp only [LinearMap.comp_apply, DirectSum.toModule_lof, LinearMap.coe_sum, Finset.sum_apply,
      map_sum]
    rw [Finset.sum_eq_single lam]
    · simp [DirectSum.component.lof_self]
    · intro nu _ hne
      simp [DirectSum.component.of, hne]
    · intro hlam
      exact absurd (Finset.mem_univ lam) hlam
  right_inv f := by
    ext p u
    rcases p with ⟨lam, mu⟩
    simp only [LinearMap.comp_apply, DirectSum.toModule_lof, LinearMap.coe_sum, Finset.sum_apply,
      map_sum]
    rw [Finset.sum_eq_single lam]
    · simp [DirectSum.component.lof_self]
    · intro nu _ hne
      simp [DirectSum.component.of, hne]
    · intro hlam
      exact absurd (Finset.mem_univ lam) hlam
  map_add' Φ₁ Φ₂ := by
    ext p u
    simp
  map_smul' c Φ := by
    ext p u
    simp

/-- **Dipper–James (1989) double-coset basis theorem**: the elements
`schurDoubleCosetElem F q lam mu d` form a free `F`-basis of `QuantumSchurAlgebra F q n r`. -/
noncomputable def quantumSchurBasis (F : Type*) [CommRing F] (q : Fˣ) (n r : ℕ) :
    Module.Basis
      (Σ p : WeakComposition n r × WeakComposition n r, DoubleCosetRep p.1 p.2)
      F (QuantumSchurAlgebra F q n r) :=
  (Pi.basis (Ms := fun p : WeakComposition n r × WeakComposition n r ↦
    ↥(rightPermutationModule F q p.2) →ₗ[(TypeAHeckeAlgebra F q r)ᵐᵒᵖ]
      ↥(rightPermutationModule F q p.1)) fun p ↦
    (doubleCosetFixedBasis F q p.1 p.2).map
      (rightModuleHomEquivFixedPoints F q p.1 p.2).symm).map
    (quantumSchurEquivPiHom F q n r).symm

@[simp]
theorem quantumSchurBasis_apply (F : Type*) [CommRing F] (q : Fˣ) (n r : ℕ)
    (lam mu : WeakComposition n r) (d : DoubleCosetRep lam mu) :
    quantumSchurBasis F q n r ⟨(lam, mu), d⟩ = schurDoubleCosetElem F q lam mu d := by
  classical
  apply DirectSum.linearMap_ext (TypeAHeckeAlgebra F q r)ᵐᵒᵖ
  intro nu
  ext1 u
  let HomTy : WeakComposition n r × WeakComposition n r → Type _ :=
    fun p ↦ ↥(rightPermutationModule F q p.2) →ₗ[(TypeAHeckeAlgebra F q r)ᵐᵒᵖ]
      ↥(rightPermutationModule F q p.1)
  have hpi : quantumSchurBasis F q n r ⟨(lam, mu), d⟩ =
      (quantumSchurEquivPiHom F q n r).symm
        (Pi.single (M := HomTy) (lam, mu)
          ((rightModuleHomEquivFixedPoints F q lam mu).symm
            (doubleCosetFixedBasis F q lam mu d))) := by
    rw [quantumSchurBasis, Module.Basis.map_apply, Pi.basis_apply]
    rfl
  rw [hpi]
  simp only [LinearMap.comp_apply]
  have hlhs : (quantumSchurEquivPiHom F q n r).symm
      (Pi.single (M := HomTy) (lam, mu)
        ((rightModuleHomEquivFixedPoints F q lam mu).symm
          (doubleCosetFixedBasis F q lam mu d)))
      (DirectSum.lof (TypeAHeckeAlgebra F q r)ᵐᵒᵖ (WeakComposition n r)
        (fun i ↦ ↥(rightPermutationModule F q i)) nu u) =
      ∑ lam' : WeakComposition n r,
        DirectSum.lof (TypeAHeckeAlgebra F q r)ᵐᵒᵖ (WeakComposition n r)
          (fun nu ↦ ↥(rightPermutationModule F q nu)) lam'
          (Pi.single (M := HomTy) (lam, mu)
            ((rightModuleHomEquivFixedPoints F q lam mu).symm
              (doubleCosetFixedBasis F q lam mu d)) (lam', nu) u) := by
    change DirectSum.toModule (TypeAHeckeAlgebra F q r)ᵐᵒᵖ (WeakComposition n r)
        (⨁ nu : WeakComposition n r, rightPermutationModule F q nu) (fun mu' ↦
          ∑ lam' : WeakComposition n r,
            (DirectSum.lof (TypeAHeckeAlgebra F q r)ᵐᵒᵖ (WeakComposition n r)
              (fun nu ↦ rightPermutationModule F q nu) lam').comp
              (Pi.single (M := HomTy) (lam, mu)
                ((rightModuleHomEquivFixedPoints F q lam mu).symm
                  (doubleCosetFixedBasis F q lam mu d)) (lam', mu')))
        (DirectSum.lof (TypeAHeckeAlgebra F q r)ᵐᵒᵖ (WeakComposition n r)
          (fun i ↦ ↥(rightPermutationModule F q i)) nu u) = _
    rw [DirectSum.toModule_lof]
    simp only [LinearMap.coe_sum, Finset.sum_apply, LinearMap.comp_apply]
  rw [hlhs, DirectSum.lof_eq_of]
  by_cases hnu : nu = mu
  · subst hnu
    rw [Finset.sum_eq_single lam]
    · simp [schurDoubleCosetElem_apply_of, DirectSum.lof_eq_of]
    · intro lam' _ hne
      have hp : (lam', nu) ≠ (lam, nu) := fun h ↦ hne (congrArg Prod.fst h)
      rw [Pi.single_eq_of_ne hp, LinearMap.zero_apply, map_zero]
    · intro hlam
      exact absurd (Finset.mem_univ lam) hlam
  · rw [schurDoubleCosetElem_apply_of_ne F q d hnu u]
    refine Finset.sum_eq_zero fun lam' _ ↦ ?_
    have hp : (lam', nu) ≠ (lam, mu) := fun h ↦ hnu (congrArg Prod.snd h)
    rw [Pi.single_eq_of_ne hp, LinearMap.zero_apply, map_zero]

/-! ### Tensor-rank subspaces for `n + 1` and rank-support vanishing -/

/-- The `F`-subspace of `((Fin r → Fin (n + 1)) →₀ F)` spanned by basis words `w` containing the
last letter `Fin.last n` exactly `r - k` times (equivalently, `k` entries lie in `Fin n`). -/
def tensorRankSubspace (F : Type*) [CommRing F] (n r k : ℕ) :
    Submodule F ((Fin r → Fin (n + 1)) →₀ F) :=
  Finsupp.supported F F {w : Fin r → Fin (n + 1) |
    (wordWeight w).1 (Fin.last n) = r - k}

theorem single_mem_tensorRankSubspace_iff (F : Type*) [CommRing F] [Nontrivial F]
    {n r k : ℕ} (w : Fin r → Fin (n + 1)) :
    Finsupp.single w (1 : F) ∈ tensorRankSubspace F n r k ↔
      (wordWeight w).1 (Fin.last n) = r - k := by
  simp [tensorRankSubspace, Finsupp.mem_supported, Finsupp.support_single]

/-- Conjugating `schurDoubleCosetElem F q lam mu d` by `tensorSpaceEquivDirectSumPermutation`
annihilates every `Finsupp.single w 1` whose `wordWeight w` differs from `mu`. -/
theorem schurDoubleCosetElem_conj_tensorSpace_apply_of_ne (F : Type*) [CommRing F] (q : Fˣ)
    {n r : ℕ} {lam mu : WeakComposition n r} (d : DoubleCosetRep lam mu)
    {w : Fin r → Fin n} (hne : wordWeight w ≠ mu) :
    (tensorSpaceEquivDirectSumPermutation F q n r).symm
      (schurDoubleCosetElem F q lam mu d
        (tensorSpaceEquivDirectSumPermutation F q n r (Finsupp.single w 1))) = 0 := by
  obtain ⟨u, hu⟩ := tensorSpaceEquivDirectSumPermutation_single_mem_summand F q w
  rw [hu, schurDoubleCosetElem_apply_of_ne F q d hne u, map_zero]

/-- For `n + 1`, conjugating `schurDoubleCosetElem F q lam mu d` by
`tensorSpaceEquivDirectSumPermutation` annihilates every vector `v ∈ tensorRankSubspace F n r k`
whenever `k ≠ r - mu.1 (Fin.last n)` (with `k ≤ r`). -/
theorem schurDoubleCosetElem_conj_tensorSpace_apply_of_mem_tensorRankSubspace
    (F : Type*) [CommRing F] (q : Fˣ) {n r k : ℕ}
    {lam mu : WeakComposition (n + 1) r} (d : DoubleCosetRep lam mu)
    (hk : k ≤ r) (hne : k ≠ r - mu.1 (Fin.last n))
    {v : (Fin r → Fin (n + 1)) →₀ F} (hv : v ∈ tensorRankSubspace F n r k) :
    (tensorSpaceEquivDirectSumPermutation F q (n + 1) r).symm
      (schurDoubleCosetElem F q lam mu d
        (tensorSpaceEquivDirectSumPermutation F q (n + 1) r v)) = 0 := by
  have hwt : ∀ w : Fin r → Fin (n + 1),
      (wordWeight w).1 (Fin.last n) = r - k → wordWeight w ≠ mu := by
    intro w hw heq
    have hmu : mu.1 (Fin.last n) = r - k := heq ▸ hw
    have hle : mu.1 (Fin.last n) ≤ r := mu.apply_le (Fin.last n)
    apply hne
    omega
  let e := (tensorSpaceEquivDirectSumPermutation F q (n + 1) r).restrictScalars F
  let φ := (schurDoubleCosetElem F q lam mu d).restrictScalars F
  have hsum : e.symm (φ (e (∑ w ∈ v.support, v w • Finsupp.single w (1 : F)))) = 0 := by
    rw [map_sum, map_sum, map_sum]
    refine Finset.sum_eq_zero fun w hw ↦ ?_
    have hw' : (wordWeight w).1 (Fin.last n) = r - k := (Finsupp.mem_supported F v).mp hv hw
    rw [map_smul, map_smul, map_smul]
    change v w • (tensorSpaceEquivDirectSumPermutation F q (n + 1) r).symm
      (schurDoubleCosetElem F q lam mu d
        (tensorSpaceEquivDirectSumPermutation F q (n + 1) r (Finsupp.single w 1))) = 0
    rw [schurDoubleCosetElem_conj_tensorSpace_apply_of_ne F q d (hwt w hw'), smul_zero]
  have hv_eq : ∑ w ∈ v.support, v w • Finsupp.single w (1 : F) = v := by
    conv_rhs => rw [← v.sum_single]
    rw [Finsupp.sum]
    refine Finset.sum_congr rfl fun w _ ↦ Finsupp.smul_single_one w (v w)
  change e.symm (φ (e v)) = 0
  rwa [hv_eq] at hsum

end DoubleCosetBasis

end HeckeAlgebra
