/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.SphericalFlagVariety.PopovReduction
public import PaperLib.AlgebraicGeometry.SphericalFlagVariety.PopovTable
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.Reduced

/-!
# Type $G_2$ Maximal-Parabolic Generic Multi-Transitivity Classification

This module completely classifies generic $n$-transitivity of a Chevalley group of type $G_2$ on
maximal-parabolic flag varieties $G_2 / P_{\{i\}^c}$ (`i : Fin DynkinType.G2.rank`, Bourbaki node
`i.1 + 1 ∈ {1, 2}`) over an algebraically closed field $K$ of characteristic zero:
`IsGenericallyTransitiveOnFlag D K ({i}ᶜ) n ↔`
`n ≤ 2 ∨ DynkinType.G2.InPopovMaximalParabolicTable n (i.1 + 1)`.

Since $\dim G_2 = 14$ and $|\Phi(G_2)| = 12$, reducedness of the root system forces at most two
roots (`±α_j`) to have vanishing coordinate at simple root `i`, leaving at least `5` negative roots
outside `parabolicRoots {i}ᶜ`. Thus `n * 5 ≤ 14` forces `n ≤ 2` via
`dim_bound_of_isGenericallyTransitiveOnFlag`.

## Main declarations

- `TauCeti.PopovProof.popov_typeG2_iff`: type $G_2$ maximal-parabolic generic $n$-transitivity
  classification equivalence (`n ≤ 2 ∨ DynkinType.G2.InPopovMaximalParabolicTable n (i.1 + 1)`).
-/

public section

namespace TauCeti.PopovProof

universe u

open TauCeti TauCeti.DynkinType
open PaperLib.AlgebraicGeometry.SphericalFlagVariety.ChevalleyParabolic

section TypeG2

private lemma g2_card_not_mem_parabolicRoots_ge_five (ht : DynkinType.G2.Valid)
    (i : Fin DynkinType.G2.rank) :
    5 ≤ Nat.card {γ : Fin DynkinType.G2.numRoots // γ ∉ parabolicRoots .G2 ht ({i}ᶜ)} := by
  classical
  let R := DynkinType.G2.simplyConnectedRootDatum ht
  have hred : R.IsReduced := DynkinType.isReduced_simplyConnectedRootDatum .G2 ht
  let j : Fin DynkinType.G2.rank := ⟨1 - i.1, by simp only [rank_G2]; omega⟩
  have hij : i ≠ j := fun h ↦ by
    have := congrArg Fin.val h
    change i.1 = 1 - i.1 at this
    omega
  have hall_fin2 : ∀ k : Fin DynkinType.G2.rank, k = i ∨ k = j := fun k ↦ by
    have hi : i.1 < 2 := i.2
    have hk : k.1 < 2 := k.2
    rcases (by omega : k.1 = i.1 ∨ k.1 = 1 - i.1) with h1 | h2
    · exact Or.inl (Fin.ext h1)
    · exact Or.inr (Fin.ext h2)
  let sNeg : Finset (Fin DynkinType.G2.numRoots) :=
    Finset.univ.filter fun γ ↦ rootCoord .G2 ht γ i < 0
  let sPos : Finset (Fin DynkinType.G2.numRoots) :=
    Finset.univ.filter fun γ ↦ 0 < rootCoord .G2 ht γ i
  let sZero : Finset (Fin DynkinType.G2.numRoots) :=
    Finset.univ.filter fun γ ↦ rootCoord .G2 ht γ i = 0
  have hzero_sub : sZero ⊆ {DynkinType.G2.simpleIndex ht j, DynkinType.G2.negSimpleIndex ht j} := by
    intro γ hγ
    have hγ0 : rootCoord .G2 ht γ i = 0 := (Finset.mem_filter.mp hγ).2
    have hrat := root_eq_sum_rootCoord .G2 ht γ
    have hsum : (DynkinType.G2.rationalRootSystem ht).root γ =
        (rootCoord .G2 ht γ j : ℚ) •
          (DynkinType.G2.rationalRootSystem ht).root (DynkinType.G2.simpleIndex ht j) := by
      rw [hrat, Finset.sum_eq_single j]
      · intro k _ hkj
        rcases hall_fin2 k with rfl | rfl
        · rw [hγ0, Int.cast_zero, zero_smul]
        · exact absurd rfl hkj
      · intro h; exact absurd (Finset.mem_univ j) h
    have hint : R.root γ = rootCoord .G2 ht γ j • R.root (DynkinType.G2.simpleIndex ht j) := by
      ext k
      have hk := congrFun hsum k
      simp only [root_rationalRootSystem, Pi.smul_apply, smul_eq_mul] at hk
      have hk' : ((R.root γ k : ℤ) : ℚ) =
          (((rootCoord .G2 ht γ j * R.root (DynkinType.G2.simpleIndex ht j) k : ℤ)) : ℚ) := by
        simpa [R] using hk
      exact_mod_cast hk'
    have hdep : ¬ LinearIndependent ℤ ![R.root γ, R.root (DynkinType.G2.simpleIndex ht j)] := by
      intro hli
      rw [LinearIndependent.pair_iff] at hli
      have h10 := (hli 1 (-rootCoord .G2 ht γ j)
        (by rw [one_smul, neg_smul, hint, add_neg_cancel])).1
      exact one_ne_zero h10
    rcases hred.eq_or_eq_neg γ (DynkinType.G2.simpleIndex ht j) hdep with heq | hneg
    · have hγeq : γ = DynkinType.G2.simpleIndex ht j := R.root.injective heq
      simp only [hγeq, Finset.mem_insert, Finset.mem_singleton, true_or]
    · have hneg' : R.root γ = R.root (DynkinType.G2.negSimpleIndex ht j) := by
        rw [hneg, DynkinType.negSimpleIndex_def, RootPairing.root_reflectionPerm,
          RootPairing.reflection_apply_self]
      have hγeq : γ = DynkinType.G2.negSimpleIndex ht j := R.root.injective hneg'
      simp only [hγeq, Finset.mem_insert, Finset.mem_singleton, or_true]
  have hzero_le : sZero.card ≤ 2 :=
    (Finset.card_le_card hzero_sub).trans (Finset.card_le_two)
  have hneg_eq_pos : sNeg.card = sPos.card := by
    refine Finset.card_bij (fun γ _ ↦ R.reflectionPerm γ γ)
      (fun γ hγ ↦ ?_) (fun γ₁ _ γ₂ _ heq ↦ ?_) (fun γ hγ ↦ ?_)
    · simp only [sNeg, sPos, Finset.mem_filter, Finset.mem_univ, true_and] at hγ ⊢
      rw [rootCoord_reflectionPerm_self]
      omega
    · have hr := congrArg R.root heq
      simp only [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self, neg_inj] at hr
      exact R.root.injective hr
    · refine ⟨R.reflectionPerm γ γ, ?_, ?_⟩
      · simp only [sNeg, sPos, Finset.mem_filter, Finset.mem_univ, true_and] at hγ ⊢
        rw [rootCoord_reflectionPerm_self]
        omega
      · apply R.root.injective
        rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self,
          RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self, neg_neg]
  have hunion : sNeg ∪ sZero ∪ sPos = Finset.univ := by
    ext γ
    simp only [sNeg, sZero, sPos, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      iff_true]
    omega
  have hdisj1 : Disjoint sNeg sZero :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
  have hdisj2 : Disjoint (sNeg ∪ sZero) sPos :=
    Finset.disjoint_left.mpr fun γ h1 h2 ↦ by
      simp only [sNeg, sZero, sPos, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and] at h1 h2
      omega
  have htot : sNeg.card + sZero.card + sPos.card = 12 := by
    rw [← Finset.card_union_of_disjoint hdisj1, ← Finset.card_union_of_disjoint hdisj2, hunion,
      Finset.card_univ, Fintype.card_fin, numRoots_G2]
  have hcard_eq : Nat.card {γ : Fin DynkinType.G2.numRoots // γ ∉ parabolicRoots .G2 ht ({i}ᶜ)} =
      sNeg.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1
    ext γ
    simp only [sNeg, Finset.mem_filter, Finset.mem_univ, true_and, mem_parabolicRoots,
      Set.mem_compl_iff, Set.mem_singleton_iff, not_not, not_forall, not_le]
    exact ⟨fun ⟨k, hk, hlt⟩ ↦ hk ▸ hlt, fun hlt ↦ ⟨i, rfl, hlt⟩⟩
  rw [hcard_eq]
  omega

/-- **Type $G_2$ Popov classification**: for a Chevalley datum `D` of type $G_2$, an algebraically
closed field $K$ of characteristic zero, a simple-root index `i : Fin DynkinType.G2.rank`, and
`n : ℕ`, the equivalence `IsGenericallyTransitiveOnFlag D K ({i}ᶜ) n ↔`
`n ≤ 2 ∨ DynkinType.G2.InPopovMaximalParabolicTable n (i.1 + 1)` holds (which simplifies to
`n ≤ 2` since the Popov maximal-parabolic table is empty for $G_2$). -/
theorem popov_typeG2_iff {ht : DynkinType.G2.Valid} (D : DynkinType.ChevalleyDatum .G2 ht)
    (K : Type u) [Field K] [IsAlgClosed K] [CharZero K]
    (i : Fin DynkinType.G2.rank) (n : ℕ) :
    IsGenericallyTransitiveOnFlag D K ({i}ᶜ) n ↔
      n ≤ 2 ∨ DynkinType.G2.InPopovMaximalParabolicTable n (i.1 + 1) := by
  simp only [not_inPopovMaximalParabolicTable_G2, or_false]
  constructor
  · intro hgen
    have hdim := dim_bound_of_isGenericallyTransitiveOnFlag D K ({i}ᶜ) n hgen
    have hcard := g2_card_not_mem_parabolicRoots_ge_five ht i
    simp only [rank_G2, numRoots_G2] at hdim
    have hle : n * 5 ≤ 14 := (Nat.mul_le_mul_left n hcard).trans hdim
    omega
  · intro hn
    exact isGenericallyTransitiveOnFlag_le_two D K ({i}ᶜ) hn

end TypeG2

end TauCeti.PopovProof
